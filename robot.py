"""Robot du catalogue Écran Libre.

Une fois par jour, il récupère les vidéos des chaînes listées dans chaines.json,
garde seulement les films utilisables par l'appli, et écrit catalogue.json.

Un film est gardé s'il :
- dure au moins DUREE_MIN_MINUTES minutes ;
- est public et peut être intégré dans une autre appli ;
- est autorisé en France ;
- n'est pas réservé aux adultes (ces vidéos ne se lisent pas hors de YouTube) ;
- n'a pas « VOSTFR », « bande-annonce »… dans son titre (VF uniquement) ;
- n'est pas dans exclus.txt ;
- pour les chaînes marquées « vf_seulement », a un titre qui dit qu'il est en français.

Chaînes de documentaires (option « documentaires » dans chaines.json, ex. ARTE) :
- « duree_min » remplace DUREE_MIN_MINUTES (50 min pour ARTE) ;
- « titre_finit_par » : seuls les titres qui finissent par « | ARTE » sont gardés
  (les émissions, jeux et directs d'ARTE ne finissent pas comme ça) ;
- le titre est nettoyé (« | Documentaire | ARTE » enlevés, « 2/3 » gardé) et le
  genre est celui de la chaîne seulement ;
- pas de recherche de bande-annonce, ni de vrai titre sur Wikidata ;
- « import_discret » : au premier passage, les vidéos gardent leur date YouTube
  (elles n'envahissent pas les Nouveautés) ;
- « lecture_rapide » : les passages rapides ne lisent que les nouvelles vidéos et
  les vidéos déjà gardées (videos_ecartees.json retient celles déjà écartées) ;
  le grand passage du matin relit toute la chaîne. (Marche aussi pour les
  chaînes de films.)

Option « accroche_apres_tiret » (chaînes de films, ex. Ciné Comédie) : la chaîne
écrit « Titre – Phrase d'accroche » ; seul ce qui est avant le tiret est gardé.

Les genres viennent du titre YouTube (ce qui suit « Film Complet en Français | »),
complétés par le genre de la chaîne (sauf « Animation », voir fiche_film).

Quand une chaîne remplace le nom du film par une phrase d'accroche, le robot
retrouve le vrai titre sur Wikidata grâce au réalisateur et aux acteurs
indiqués dans la description (voir vrais_titres). Si la chaîne a retiré le
film puis l'a remis en ligne sous une phrase (Ciné Movies, Ciné Nanar), il
reprend le titre de l'ancienne vidéo : même chaîne, même durée à 1 minute près
(voir titres_des_films_remis_en_ligne). Les phrases restantes vont dans
a_corriger.txt, avec les films de la même chaîne et de la même durée en piste.

Les vidéos de plus de 3 h 30 sont écartées (saisons de séries publiées comme un
seul film), sauf les trilogies et les films dont le titre est corrigé dans
corrections.txt (voir sans_les_trop_longs).

Il cherche aussi la bande-annonce de chaque film (70 films par jour au plus,
à cause du quota de l'API YouTube), puis ajoute les « classiques » du domaine public listés dans classiques.json,
hébergés sur Wikimedia Commons (réutilisation commerciale permise).

La clé API est lue dans la variable d'environnement YOUTUBE_API_KEY
(un « secret » GitHub), jamais écrite dans ce fichier.
"""

import difflib
import html
import json
import os
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from datetime import date, datetime, timedelta, timezone

API = "https://www.googleapis.com/youtube/v3/"
PAYS = "FR"
DUREE_MIN_MINUTES = 60

DOSSIER = os.path.dirname(os.path.abspath(__file__))
FICHIER_CHAINES = os.path.join(DOSSIER, "chaines.json")
FICHIER_EXCLUS = os.path.join(DOSSIER, "exclus.txt")
# Bandes-annonces vérifiées à la main : gardées même sans preuve.
FICHIER_VALIDES = os.path.join(DOSSIER, "valides.txt")
FICHIER_CATALOGUE = os.path.join(DOSSIER, "catalogue.json")
FICHIER_ECARTEES = os.path.join(DOSSIER, "videos_ecartees.json")
FICHIER_CLASSIQUES = os.path.join(DOSSIER, "classiques.json")


def appel_api(methode, parametres, cle, fatal=True):
    """Appelle l'API YouTube et renvoie la réponse JSON.

    Si fatal=False, une erreur (par exemple quota du jour épuisé) ne stoppe
    pas le robot : elle lève RuntimeError, que l'appelant peut rattraper.
    """
    parametres = dict(parametres, key=cle)
    url = API + methode + "?" + urllib.parse.urlencode(parametres)
    # Un « hoquet » passager des serveurs de YouTube (erreur 500, 503, coupure) :
    # on réessaie 2 fois avant d'abandonner. Le quota épuisé (403) n'est pas réessayé.
    for essai in range(3):
        try:
            with urllib.request.urlopen(url, timeout=30) as reponse:
                return json.load(reponse)
        except urllib.error.HTTPError as erreur:
            if erreur.code >= 500 and essai < 2:
                time.sleep(3 * (essai + 1))
                continue
            detail = erreur.read().decode("utf-8", "replace")
            message = f"Erreur de l'API YouTube ({erreur.code}) sur {methode} : {detail[:300]}"
            if fatal:
                sys.exit(message)
            raise RuntimeError(message)
        except (urllib.error.URLError, TimeoutError) as erreur:
            if essai < 2:
                time.sleep(3 * (essai + 1))
                continue
            if fatal:
                sys.exit(f"Connexion impossible à l'API YouTube sur {methode} : {erreur}")
            raise RuntimeError(str(erreur))


def duree_en_minutes(iso):
    """Convertit une durée YouTube (ex. PT1H26M39S) en minutes."""
    m = re.fullmatch(r"P(?:(\d+)D)?T?(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?", iso or "")
    if not m:
        return 0
    jours, heures, minutes, secondes = (int(x) if x else 0 for x in m.groups())
    return jours * 1440 + heures * 60 + minutes + round(secondes / 60)


# « | Film Complet en Français », « - Film COMPLET en VF »,
# « 🐎| Film Western Complet en Français », « - Film Western Complet - Acteur (1973) »,
# et aussi sans séparateur (« Guéri par l'Amour Film Complet en Français »),
# « – Téléfilm complet HD », « - Drame Complet en Français ».
FIN_DE_TITRE = re.compile(
    r"\s*(?:[|\-–—•]\s*)?\b(?:t[ée]l[ée])?(?:films?|dessins?\s+anim[ée]s?|drame|com[ée]die)\b"
    r"(?:\s+[\w'’]+){0,3}?\s+(?:complets?|entiers?(?=\s+en\b))\b",
    flags=re.IGNORECASE,
)
# « Traque dans la Jungle 🌀 4K » : la qualité n'est pas dans le nom du film.
QUALITE_EN_FIN = re.compile(r"\s+(?:4K|UHD|HD|ᴴᴰ)\s*$", flags=re.IGNORECASE)
# « Killer Kid 1967 », « Risen (2021) » -> l'année n'est pas dans le nom du film.
# Mais « Belfast, 1941 » (virgule) et « 2012 » (le titre entier) restent.
ANNEE_EN_FIN = re.compile(r"(?<![,\d])\s+\(?(?:19[2-9]\d|20[0-2]\d)\)?\s*$")
# « Horizons lointains | Partie 1 | Film Complet » : on garde « Partie 1 ».
PARTIE = re.compile(r"\b(partie|volume|vol\.)\s*(\d+)\b", flags=re.IGNORECASE)


def sans_emojis(texte):
    """Enlève les emojis et pictogrammes (🐎, 🥷, 😲…) d'un titre."""
    propre = "".join(c for c in texte
                     if unicodedata.category(c) not in ("So", "Sk", "Cs", "Co")
                     and c not in "‍️")
    return re.sub(r"\s+", " ", propre).strip()


def titre_propre(titre):
    """Garde seulement le nom du film, sans « Film complet… », emojis, « 4K »
    ni année à la fin."""
    morceau = FIN_DE_TITRE.split(titre)[0]
    morceau = re.split(r"\s*\|\s*", morceau)[0]
    morceau = sans_emojis(morceau).strip(" |-–—•")
    # « (Nanar) Un chalutier spatial… » : petite étiquette au début, pas dans le nom.
    morceau = re.sub(r"^[\(\[][^\)\]]{1,25}[\)\]]\s*", "", morceau)
    for _ in range(2):   # « Titre 2017 4K », « Titre 4K 2017 »
        morceau = QUALITE_EN_FIN.sub("", morceau)
        sans_annee = ANNEE_EN_FIN.sub("", morceau)
        if len(re.sub(r"\W", "", sans_annee)) >= 3:
            morceau = sans_annee
        morceau = morceau.strip(" |-–—•").rstrip(" (")
    if not morceau:
        return titre.strip()
    partie = PARTIE.search(titre)
    if partie and not PARTIE.search(morceau):
        morceau += f" – {partie.group(1).capitalize()} {partie.group(2)}"
    return morceau


SANS_NOM = []   # titres YouTube écartés faute de nom de film (affichés dans le journal)


def sans_nom_de_film(titre):
    """Vrai si le titre YouTube ne contient pas le nom du film :
    « 💥 Film d'Action Complet en Français (Jean Claude Van Damme) »,
    « Film Complet en Français - Action, SF ». Ces vidéos sont écartées."""
    debut = sans_emojis(FIN_DE_TITRE.split(titre)[0]).strip(" |-–—•")
    return not re.sub(r"\W", "", debut) and bool(FIN_DE_TITRE.search(titre))


# Titres écrits tout en majuscules (« SATANIC », « UNE SECONDE POUR MOURIR… ») :
# remis en minuscules, avec une majuscule à chaque mot important, comme les
# autres titres du catalogue. Les sigles (FBI…) et chiffres romains (II…) restent.
PETITS_MOTS = {
    "de", "du", "des", "la", "le", "les", "un", "une", "et", "à", "a", "au", "aux", "en",
    "pour", "par", "sur", "sous", "dans", "avec", "sans", "ou", "ni", "chez", "contre", "vers",
    "of", "the", "and", "in", "on", "at", "to", "for", "an",
}
SIGLES = {"FBI", "CIA", "KGB", "NYPD", "SWAT", "CSI", "USA", "UK", "URSS", "ADN", "OVNI",
          "VIP", "DJ", "NSA", "MI5", "MI6", "SOS", "TV", "NY", "SS", "OK"}
CHIFFRE_ROMAIN = re.compile(r"^(?=[IVX]{2,}$)X{0,3}(?:IX|IV|V?I{0,3})$")
ELISIONS = {"l", "d", "j", "m", "n", "s", "t", "c", "qu"}


def _mot_en_minuscules(mot, debut):
    """Un mot (sans ponctuation autour) : « L'ENTRAÎNEMENT » -> « L'Entraînement »."""
    if mot in SIGLES or CHIFFRE_ROMAIN.match(mot):
        return mot
    parties = []
    for i, partie in enumerate(mot.lower().split("-")):   # « SAINT-TROPEZ » -> « Saint-Tropez »
        m = re.match(r"^(\w+)(['’])(.+)$", partie)
        if m and m.group(1) in ELISIONS:                  # l', d', qu'…
            avant = m.group(1).capitalize() if (debut and i == 0) else m.group(1)
            parties.append(avant + m.group(2) + m.group(3)[:1].upper() + m.group(3)[1:])
        elif partie in PETITS_MOTS and not (debut and i == 0):
            parties.append(partie)
        else:
            parties.append(partie[:1].upper() + partie[1:])
    return "-".join(parties)


def _debut_en_majuscules(titre):
    """« LES CONTES DE MAUPASSANT Le Père Amable » -> « Les Contes de Maupassant –
    Le Père Amable ». Seulement quand le titre COMMENCE par au moins 3 mots tout
    en majuscules (« FBI : Mission » ou « SOS Fantômes » ne changent pas)."""
    mots = titre.split(" ")
    n = 0
    for mot in mots:
        coeur = re.sub(r"\W", "", mot)
        if len(coeur) >= 2 and coeur.isupper() and any(c.isalpha() for c in coeur):
            n += 1
        elif coeur in ("A", "À", "Y", "D", "L"):   # « À », « Y » seuls
            n += 1
        else:
            break
    if n < 3 or n == len(mots):
        return titre
    debut = sans_majuscules(" ".join(mots[:n]))
    reste = " ".join(mots[n:])
    if not re.search(r"[:–—\-|]\s*$", debut) and not re.match(r"^\s*[:–—\-|(]", reste):
        debut += " –"   # un tiret, pas « : » (sinon la règle des deux-points couperait le titre)
    return debut + " " + reste


def sans_majuscules(titre):
    """« UNE SECONDE POUR MOURIR » -> « Une Seconde pour Mourir ». Les titres qui
    ont déjà des minuscules, ou trop courts (« DJ »), ne changent pas."""
    lettres = [c for c in titre if c.isalpha()]
    if len(lettres) < 4:
        return titre
    if any(c.islower() for c in lettres):
        return _debut_en_majuscules(titre)
    resultat = []
    debut = True
    for morceau in re.split(r"(\s+)", titre):
        if not morceau or morceau.isspace():
            resultat.append(morceau)
            continue
        m = re.match(r"^(\W*)(.*?)(\W*)$", morceau)
        avant, coeur, apres = m.groups()
        resultat.append(avant + (_mot_en_minuscules(coeur, debut) if coeur else "") + apres)
        if coeur:
            debut = False
        if re.search(r"[:–—]$", morceau) or morceau in ("-", "–", "—", ":"):
            debut = True   # « FBI : MISSION » -> « FBI : Mission »
    return "".join(resultat)


MOTS_INTERDITS = re.compile(
    r"\bvost(?:fr)?\b|\bvo\b|version originale|sous[- ]titr|bande[- ]annonce|\btrailer\b|\bteaser\b"
    # Séries (« Saison 1 », « Série Complète », « Série … en entier ») : pas des films.
    r"|\bsaison\s*\d|\bs[ée]rie\s+(?:hd|tv|compl[eè]te)\b|\bs[ée]rie\b[^|]*\ben\s+entier\b"
    # Compilations de plusieurs films dans une seule vidéo.
    r"|\bcompil",
    flags=re.IGNORECASE,
)

# Pour les chaînes qui mélangent français et anglais (option "vf_seulement"
# dans chaines.json) : on ne garde que les vidéos dont le titre dit qu'elles
# sont en français.
SIGNES_ANGLAIS = re.compile(
    r"full[\s-]+(?:length\s+)?movie|\benglish\b|free\s+movie",
    flags=re.IGNORECASE,
)
SIGNES_FRANCAIS = re.compile(
    r"fran[cç]ais|\bVF\b|films?\s+complets?|version\s+fran[cç]aise",
    flags=re.IGNORECASE,
)


def est_en_francais(video):
    """Vrai si la vidéo est clairement en français (titre ou langue indiquée)."""
    snippet = video.get("snippet", {})
    titre = snippet.get("title", "")
    if SIGNES_ANGLAIS.search(titre):
        return False
    if SIGNES_FRANCAIS.search(titre):
        return True
    if re.search(r"\bmovie\b", titre, flags=re.IGNORECASE):
        return False
    audio = (snippet.get("defaultAudioLanguage") or "").lower()
    langue = (snippet.get("defaultLanguage") or "").lower()
    return audio.startswith("fr") and langue.startswith("fr")


# Les catégories affichées dans l'appli. Tout genre lu dans un titre est
# ramené à l'une d'elles ; un genre inconnu est ignoré (et noté dans le journal
# du robot pour qu'on puisse l'ajouter ici plus tard).
GENRES_CONNUS = [
    "Action", "Ados", "Animation", "Arts martiaux", "Aventure", "Biopic", "Catastrophe",
    "Comédie", "Comédie dramatique", "Comédie romantique", "Documentaire", "Drame", "Famille",
    "Fantastique", "Guerre", "Historique", "Horreur", "Musical", "Nanar", "Noël",
    "Policier", "Romance", "Science-fiction", "Sport", "Thriller", "Western",
]

# Variantes et sous-genres (écrits sans accents ni majuscules) -> catégorie.
GENRES_RENOMMES = {
    # Nanar (séries B volontairement kitsch)
    "nanars": "Nanar", "film nanar": "Nanar", "cinema nanar": "Nanar",
    # Ados
    "teen": "Ados", "teen movie": "Ados", "teen movies": "Ados", "ado": "Ados",
    "adolescent": "Ados", "adolescents": "Ados", "drame adolescent": "Ados",
    # Famille / enfants
    "kids": "Famille", "kid": "Famille", "enfant": "Famille", "enfants": "Famille",
    "enfance": "Famille", "jeunesse": "Famille", "familial": "Famille", "family": "Famille",
    "equitation": "Famille", "cheval": "Famille", "chevaux": "Famille",
    "animal": "Famille", "animaux": "Famille", "chien": "Famille", "chiens": "Famille",
    # Animation
    "dessin anime": "Animation", "dessins animes": "Animation", "stop motion": "Animation",
    "animated": "Animation",
    # Science-fiction
    "sf": "Science-fiction", "sci-fi": "Science-fiction", "sci fi": "Science-fiction",
    "science fiction": "Science-fiction", "anticipation": "Science-fiction",
    "extraterrestre": "Science-fiction", "extraterrestres": "Science-fiction",
    "robot": "Science-fiction", "robots": "Science-fiction",
    # Fantastique
    "fantasy": "Fantastique", "magie": "Fantastique", "dragon": "Fantastique",
    "dragons": "Fantastique", "conte": "Fantastique", "contes": "Fantastique",
    "super heros": "Fantastique", "super-heros": "Fantastique", "superheros": "Fantastique",
    # Horreur
    "horror": "Horreur", "epouvante": "Horreur", "monstre": "Horreur", "monstres": "Horreur",
    "zombie": "Horreur", "zombies": "Horreur", "vampire": "Horreur", "vampires": "Horreur",
    "slasher": "Horreur", "gore": "Horreur", "halloween": "Horreur", "requin": "Horreur",
    "requins": "Horreur", "creature": "Horreur", "creatures": "Horreur",
    # Aventure
    "aventures": "Aventure", "adventure": "Aventure", "pirate": "Aventure",
    "pirates": "Aventure", "dinosaure": "Aventure", "dinosaures": "Aventure",
    "survie": "Aventure", "jungle": "Aventure",
    # Thriller
    "suspense": "Thriller", "mystere": "Thriller", "enquete": "Thriller",
    "psychologique": "Thriller", "espionnage": "Thriller", "espion": "Thriller",
    # Policier
    "crime": "Policier", "criminel": "Policier", "gangster": "Policier",
    "gangsters": "Policier", "mafia": "Policier", "braquage": "Policier", "polar": "Policier",
    # Comédie / drame / romance
    "comedy": "Comédie", "humour": "Comédie", "parodie": "Comédie",
    "drama": "Drame", "romantique": "Romance", "amour": "Romance", "romance": "Romance",
    "comedie dramatique": "Comédie dramatique", "comedie romantique": "Comédie romantique",
    # Autres
    "noel": "Noël", "christmas": "Noël", "fetes": "Noël",
    "kung fu": "Arts martiaux", "karate": "Arts martiaux", "martial": "Arts martiaux",
    "biographie": "Biopic", "biographique": "Biopic", "histoire vraie": "Biopic",
    "histoire": "Historique", "peplum": "Historique", "medieval": "Historique",
    "militaire": "Guerre", "war": "Guerre",
    "musique": "Musical", "comedie musicale": "Musical", "opera": "Musical", "danse": "Musical",
    "football": "Sport", "boxe": "Sport", "surf": "Sport",
    "documentary": "Documentaire",
    # Vus dans le journal du robot du 16/11/2026
    "frissons": "Horreur", "frisson": "Horreur",
    "combat": "Action", "combats": "Action", "bagarre": "Action",
    "emotion": "Drame", "emotions": "Drame",
    "survival": "Aventure", "road trip": "Aventure", "road movie": "Aventure",
    "ballet": "Musical",
    "seduction": "Romance",
    "anime": "Animation", "manga": "Animation",
    "formula 1": "Sport", "formule 1": "Sport", "f1": "Sport", "skate": "Sport",
    "course": "Sport", "courses": "Sport", "voiture": "Action", "voitures": "Action",
    # Vus le 21/11/2026 (chaînes Romances, 4K, Films TV)
    "moyen-age": "Historique", "moyen age": "Historique", "epoque": "Historique",
    "film d'epoque": "Historique", "cape et d'epee": "Aventure", "cape et epee": "Aventure",
    "dystopique": "Science-fiction", "dystopie": "Science-fiction",
    "apocalypse": "Science-fiction", "apocalyptique": "Science-fiction",
    "post-apocalyptique": "Science-fiction", "burlesque": "Comédie", "mma": "Sport",
}

# Mots qui ne sont pas des genres, à ignorer sans les noter dans le journal :
# « Thriller, Téléfilm », « Genre : Cinéma, Film en 4K, Nouveauté, Drame ».
MOTS_NEUTRES = {
    "telefilm", "telefilms", "film", "films", "cinema", "nouveaute", "nouveautes",
    "film complet", "films complets", "film entier", "film entier gratuit", "film en 4k",
    "4k", "hd", "uhd", "film en francais", "film en francais complet",
    "film cinema complet", "bonne qualite", "inedit", "exclusivite", "gratuit",
}


def est_neutre(mot):
    return sans_accents(nettoie_genre(mot)) in MOTS_NEUTRES

GENRES_IGNORES = {}  # genre inconnu -> nombre de fois vu (affiché dans le journal)


def sans_accents(texte):
    return unicodedata.normalize("NFKD", texte).encode("ascii", "ignore").decode().lower()


def nettoie_genre(genre):
    """Enlève les emojis et symboles (💎, ⏫…) et les espaces en trop."""
    propre = "".join(c for c in genre if c.isalnum() or c in " -'’")
    return re.sub(r"\s+", " ", propre).strip(" -'’")


def genre_normalise(genre, strict=False):
    """Ramène un genre à une catégorie de GENRES_CONNUS, ou None s'il est inconnu.
    strict=True : seulement un genre exact (ou une faute de frappe), sans
    chercher un mot connu dans une expression plus longue, et sans le noter."""
    propre = nettoie_genre(genre)
    cle = sans_accents(propre)
    if not cle:
        return None
    connus = {sans_accents(g): g for g in GENRES_CONNUS}
    if cle in GENRES_RENOMMES:
        return GENRES_RENOMMES[cle]
    if cle in connus:
        return connus[cle]
    proche = difflib.get_close_matches(cle, connus, n=1, cutoff=0.9)
    if proche:  # fautes de frappe : « Thriler », « Comedie »
        return connus[proche[0]]
    if strict:
        return None
    # Un mot connu dans une expression plus longue : on garde le plus long.
    trouves = {}
    for k, nom in list(connus.items()) + list(GENRES_RENOMMES.items()):
        if re.search(r"\b" + re.escape(k) + r"\b", cle):
            trouves[k] = nom
    if trouves:
        return trouves[max(trouves, key=len)]
    GENRES_IGNORES[propre] = GENRES_IGNORES.get(propre, 0) + 1
    return None


def genres_d_une_liste(texte, strict=False):
    """« Thriller, Polar / Téléfilm » -> ["Thriller", "Policier"] (mots neutres ignorés)."""
    genres = []
    for partie in re.split(r"[,/&;]|\bet\b|\s[-–]\s", texte):
        if not nettoie_genre(partie) or est_neutre(partie):
            continue
        genre = genre_normalise(partie, strict=strict)
        if genre and genre not in genres:
            genres.append(genre)
    return genres


# « Film Thriller Complet », « Film d'Action complet », « Film de Sci-Fi complet »
GENRE_DANS_FILM_COMPLET = re.compile(
    r"\b(?:t[ée]l[ée])?films?\s+(?:d['’]\s*|de\s+)?([^\W\d][\w\s'’-]{1,25}?)\s+complets?\b",
    flags=re.IGNORECASE)


def genres_du_titre(titre):
    """Lit les genres du titre YouTube : après « Film Complet en Français | »,
    entre parenthèses (« - Film complet HD (Thriller, Polar) »), ou dans
    « Film Horreur Complet »."""
    morceaux = [m.strip() for m in titre.split("|")]
    for i, morceau in enumerate(morceaux):
        if not FIN_DE_TITRE.search(morceau) and not re.search(
                r"(?:films?|dessins?\s+anim[ée]s?)\s+complets?", morceau, flags=re.IGNORECASE):
            continue
        genres = []
        dans = GENRE_DANS_FILM_COMPLET.search(morceau)
        if dans and not est_neutre(dans.group(1)):
            genres += genres_d_une_liste(dans.group(1), strict=True)
        fin = FIN_DE_TITRE.search(morceau)
        apres = morceau[fin.end():] if fin else ""
        for entre in re.findall(r"\(([^()]*)\)", apres):
            genres += genres_d_une_liste(entre)
        if i + 1 < len(morceaux):
            genres += genres_d_une_liste(morceaux[i + 1])
            for suite in morceaux[i + 2:]:          # « … | Film Complet | Action | Thriller | ACE »
                purs = genres_purs(suite)
                if not purs:
                    break
                genres += purs
        genres = list(dict.fromkeys(genres))
        if genres:
            return genres
        break
    # Genres placés ailleurs (« Accroche | Sci-Fi, Action », « Titre | Thriller, Téléfilm |
    # Film Complet », ou un genre par morceau comme CINE PRIME : « Titre | Policier |
    # Drame | Film complet | ACE ») : on prend chaque morceau qui ne contient QUE des
    # genres connus (et des mots neutres comme « Téléfilm »).
    trouves = []
    for morceau in morceaux[1:]:
        trouves += genres_purs(morceau)
    return list(dict.fromkeys(trouves))


def genres_purs(morceau):
    """Les genres d'un morceau de titre qui ne contient QUE des genres connus
    (« Action, Thriller », « Comédie & Famille »), sinon []."""
    parties = [p for p in re.split(r"[,/&]|\bet\b", morceau)
               if nettoie_genre(p) and not est_neutre(p)]
    genres = [genre_normalise(p, strict=True) for p in parties]
    return genres if parties and all(genres) else []


def genres_de_la_description(description):
    """La ligne « Genre : Cinéma, Drame, Histoire Vraie » de la description."""
    m = re.search(r"^[^\w\n]*genres?\s*:\s*(.+)$", description or "",
                  flags=re.IGNORECASE | re.MULTILINE)
    return genres_d_une_liste(m.group(1)) if m else []


# Pays francophones où l'appli pourrait être publiée. Pour chaque film, le robot
# note ceux où YouTube le bloque (« pays_bloques ») : l'appli le cache là-bas.
# La France reste obligatoire (un film bloqué en France n'est jamais gardé).
PAYS_FRANCOPHONES = {
    # Europe et Amérique du Nord
    "BE": "Belgique", "CH": "Suisse", "LU": "Luxembourg", "MC": "Monaco", "CA": "Canada",
    # Outre-mer
    "RE": "Réunion", "GP": "Guadeloupe", "MQ": "Martinique", "GF": "Guyane", "YT": "Mayotte",
    "NC": "Nouvelle-Calédonie", "PF": "Polynésie française", "PM": "Saint-Pierre-et-Miquelon",
    "BL": "Saint-Barthélemy", "MF": "Saint-Martin", "WF": "Wallis-et-Futuna",
    # Afrique et océan Indien
    "CI": "Côte d'Ivoire", "SN": "Sénégal", "CM": "Cameroun", "CD": "RD Congo", "CG": "Congo",
    "ML": "Mali", "BF": "Burkina Faso", "NE": "Niger", "BJ": "Bénin", "TG": "Togo",
    "GN": "Guinée", "GA": "Gabon", "TD": "Tchad", "CF": "Centrafrique", "BI": "Burundi",
    "RW": "Rwanda", "DJ": "Djibouti", "KM": "Comores", "MG": "Madagascar", "MU": "Maurice",
    "SC": "Seychelles", "MR": "Mauritanie", "MA": "Maroc", "DZ": "Algérie", "TN": "Tunisie",
    # Caraïbes
    "HT": "Haïti",
}


# Pays où l'appli est publiée (choisis le 23/11/2026 : presque tout le catalogue
# y est visible). Seuls ceux-là sont écrits dans le catalogue ; le journal du
# robot continue d'afficher les chiffres de tous les pays francophones.
PAYS_PUBLIES = {
    "BE", "CH", "LU", "MC",
    "GP", "MQ", "GF", "RE", "NC", "PF", "MF", "BL", "PM",
    "CI", "SN", "CM", "CD", "CG", "BJ", "TG", "GA", "GN", "CF", "RW", "BI", "MG", "MU",
    "MA", "DZ", "TN", "HT",
}
BLOQUES_TOUS = {}   # id du film -> tous les pays francophones où il est bloqué (journal)


def pays_bloques(video):
    """Pays francophones où YouTube bloque la vidéo (liste triée, vide si aucun)."""
    restriction = video.get("contentDetails", {}).get("regionRestriction", {}) or {}
    bloques = set()
    if "allowed" in restriction:
        bloques |= set(PAYS_FRANCOPHONES) - set(restriction["allowed"])
    bloques |= set(PAYS_FRANCOPHONES) & set(restriction.get("blocked", []))
    return sorted(bloques)


# --- Description courte -------------------------------------------------------------
#
# L'appli n'affiche que le résumé : on retire les liens, « Genre : … », « © … »,
# hashtags, appels à s'abonner, et on coupe proprement vers 400 caractères.
# (Le robot garde la description complète pour ses propres recherches.)
LIGNE_INUTILE = re.compile(
    r"https?://|www\.|^\W*#|©|copyright|tous droits|^\W*genres?\s*:|abonne|subscribe|"
    r"\b(?:sur|on)\s+(?:snapchat|instagram|facebook|tiktok|twitter)\b|plus de films|playlist|"
    r"^\W*(?:titre original|synopsis|r[ée]alisation|r[ée]alisateur|acteurs?|casting|avec|sc[ée]nario)\W*$|"
    r"envie de d[ée]couvrir|nous avons ce qu|^\W*films? (?:complets?|entiers?)\b[\w\s,]*$|"
    r"n'h[ée]sitez pas|commentaires|^\W*titre original\s*:|\||disponible\s+jusqu|"
    r"^\W*cat[ée]gor(?:ie|y)s?\s*:",
    flags=re.IGNORECASE)
LIMITE_DESCRIPTION = 400
FICHE_TECHNIQUE = re.compile(
    r"^\W*(?:(?i:acteurs?|casting|distribution|r[ée]alisation|r[ée]alisateur|sc[ée]nario|titre original|genres?)\b"
    r"|(?i:r[ée]alis[ée] par)\b|(?i:avec)\s*(?::|$|[A-ZÉ][\w'-]+\s+[A-ZÉ]))")


def description_courte(description):
    texte = description or ""
    bloc = re.search(r"►\s*synopsis\s*:?\s*\n(.+?)(?:\n\s*►|\Z)", texte, flags=re.IGNORECASE | re.DOTALL)
    if bloc and len(bloc.group(1).strip()) >= 60:
        texte = bloc.group(1)
    # My Digital Channel : la 1re ligne est publicitaire (« NOUVEAUTÉ FILM … film entier 2026 HD et VF :
    # Avec … »), le vrai résumé vient après. On essaie sans elle, et on la garde si rien d'autre ne reste.
    premiere, _, reste = texte.strip().partition("\n")
    if reste.strip() and re.match(r"^[^:]{0,130}\bfilms? (?:entiers?|complets?)\b[^:]{0,40}:(?!//)", premiere, re.IGNORECASE):
        sans_pub = _resume_propre(reste)
        if len(sans_pub) >= 40:
            return sans_pub
    return _resume_propre(texte)


def _resume_propre(texte):
    garde = []
    for ligne in texte.splitlines():
        ligne = sans_emojis(ligne).strip(" -–—•►*")
        # La fiche technique (acteurs, réalisation…) arrive après le résumé : on s'arrête là.
        if FICHE_TECHNIQUE.match(ligne) and sum(len(l) for l in garde) >= 60:
            break
        if len(ligne) > 1 and not LIGNE_INUTILE.search(ligne):
            garde.append(ligne)
    texte = re.sub(r"\s+", " ", " ".join(garde)).strip()
    texte = re.sub(r"\.{2,}(?=\s|$)", ".", texte)
    # « NOUVEAUTÉ FILM ÉMOTION – film entier 2026 HD et VF : … » / « … Film Complet en Français »
    texte = re.sub(r"^[^:.!?]{0,90}\bfilms? (?:entiers?|complets?)\b[^:.!?]{0,40}:\s*", "", texte, flags=re.IGNORECASE)
    texte = re.sub(r"\s*\bfilms? (?:complets?|entiers?) en fran[çc]ais\W*$", "", texte, flags=re.IGNORECASE).strip()
    # Crédits collés au résumé : « … Avec Paul Sloan, Jake Weber… Réalisé par … »
    credits = re.search(r"\s(?:Avec|AVEC)\s*:?\s+[A-ZÉ][\w'-]+\s+[A-ZÉ]|\s(?i:r[ée]alis[ée] par)\s", texte)
    if credits and credits.start() >= 60:
        texte = texte[:credits.start()]
    categorie = re.search(r"\s(?i:cat[ée]gor(?:ie|y)s?)\s*:", texte)
    if categorie and categorie.start() >= 60:
        texte = texte[:categorie.start()].rstrip(" -–—,;")
    texte = re.sub(r"\s*(?:\benjoy\b\s*!?|@\w+)", "", texte, flags=re.IGNORECASE).strip()
    if len(texte) <= LIMITE_DESCRIPTION:
        return texte
    coupe = texte[:LIMITE_DESCRIPTION]
    fin = max(coupe.rfind(". "), coupe.rfind("! "), coupe.rfind("? "))
    if fin >= 150:
        return coupe[:fin + 1]
    return coupe[:coupe.rfind(" ")].rstrip(" ,;:") + "…"


def autorise_en_france(details):
    restriction = details.get("contentDetails", {}).get("regionRestriction", {})
    if "allowed" in restriction and PAYS not in restriction["allowed"]:
        return False
    if PAYS in restriction.get("blocked", []):
        return False
    return True


def est_utilisable(video, exclus, duree_min=DUREE_MIN_MINUTES):
    statut = video.get("status", {})
    contenu = video.get("contentDetails", {})
    if video["id"] in exclus:
        return False
    if MOTS_INTERDITS.search(video.get("snippet", {}).get("title", "")):
        return False
    if video.get("snippet", {}).get("liveBroadcastContent") in ("live", "upcoming"):
        return False
    if statut.get("privacyStatus") != "public" or not statut.get("embeddable", False):
        return False
    if contenu.get("contentRating", {}).get("ytRating") == "ytAgeRestricted":
        return False
    if duree_en_minutes(contenu.get("duration")) < duree_min:
        return False
    return autorise_en_france(video)


def miniature(snippet):
    vignettes = snippet.get("thumbnails", {})
    for taille in ("maxres", "standard", "high", "medium", "default"):
        if taille in vignettes:
            return vignettes[taille]["url"]
    return ""


def videos_de_la_chaine(chaine, cle):
    """Renvoie les identifiants de toutes les vidéos mises en ligne par la chaîne.
    La chaîne est donnée par son identifiant (« id » : UC…) ou par son nom
    YouTube (« handle » : @…)."""
    if chaine.get("id"):
        parametres = {"part": "contentDetails", "id": chaine["id"]}
    else:
        parametres = {"part": "contentDetails", "forHandle": chaine.get("handle", "")}
    reponse = appel_api("channels", parametres, cle)
    if not reponse.get("items"):
        print(f"Chaîne introuvable : {chaine.get('id') or chaine.get('handle')}")
        return []
    if not chaine.get("id"):
        print(f"{chaine['nom']} : identifiant {reponse['items'][0].get('id')}")
    liste = reponse["items"][0]["contentDetails"]["relatedPlaylists"]["uploads"]
    ids, page = [], None
    while True:
        parametres = {"part": "contentDetails", "playlistId": liste, "maxResults": 50}
        if page:
            parametres["pageToken"] = page
        reponse = appel_api("playlistItems", parametres, cle)
        ids += [item["contentDetails"]["videoId"] for item in reponse.get("items", [])]
        page = reponse.get("nextPageToken")
        if not page:
            return ids


def uploads_de_la_chaine(chaine, cle):
    if chaine.get("id"):
        parametres = {"part": "contentDetails", "id": chaine["id"]}
    else:
        parametres = {"part": "contentDetails", "forHandle": chaine.get("handle", "")}
    reponse = appel_api("channels", parametres, cle)
    if not reponse.get("items"):
        return None
    return reponse["items"][0]["contentDetails"]["relatedPlaylists"]["uploads"]


def chaines_partenaires(chaines, films, cle, ancien):
    """Les chaînes d'où viennent les films, pour la page « Chaînes partenaires »
    de l'appli : nom, nombre de films, genres principaux, photo de profil et
    lien pour s'abonner. Coûte 1 point pour toutes les chaînes à identifiant,
    plus 1 par chaîne connue seulement par son @nom."""
    avant = {c.get("nom"): c for c in ancien.get("chaines", []) if isinstance(c, dict)}
    infos = {}
    try:
        ids = [c["id"] for c in chaines if c.get("id")]
        for i in range(0, len(ids), 50):
            reponse = appel_api("channels", {"part": "snippet", "id": ",".join(ids[i:i + 50]),
                                             "maxResults": 50}, cle, fatal=False)
            for item in reponse.get("items", []):
                if item.get("id"):
                    infos[item["id"]] = item
        for c in chaines:
            if not c.get("id") and c.get("handle"):
                reponse = appel_api("channels", {"part": "snippet", "forHandle": c["handle"]}, cle, fatal=False)
                if reponse.get("items"):
                    infos[c["handle"]] = reponse["items"][0]
    except Exception as erreur:   # jamais bloquant : on garde les photos d'avant
        print(f"Chaînes partenaires : photos non mises à jour ({erreur}).")
    par_chaine = {}
    for film in films.values():
        par_chaine.setdefault(film.get("chaine", ""), []).append(film)
    liste = []
    for c in chaines:
        ses_films = par_chaine.get(c["nom"], [])
        if not ses_films:
            continue
        item = infos.get(c.get("id") or c.get("handle", ""))
        ancienne = avant.get(c["nom"], {})
        if item:
            miniatures = item.get("snippet", {}).get("thumbnails", {})
            avatar = (miniatures.get("medium") or miniatures.get("high") or miniatures.get("default") or {}).get("url", "")
            id_chaine = item.get("id", "")
        else:
            avatar, id_chaine = ancienne.get("avatar", ""), ancienne.get("id", c.get("id", ""))
        genres = {}
        for film in ses_films:
            for g in film.get("genres", []):
                genres[g] = genres.get(g, 0) + 1
        principaux = [g for g, _ in sorted(genres.items(), key=lambda x: -x[1])[:2]]
        lien = (f"https://www.youtube.com/channel/{id_chaine}" if id_chaine
                else f"https://www.youtube.com/{c.get('handle', '')}")
        liste.append({
            "nom": c["nom"],
            "id": id_chaine,
            "lien": lien,
            "lien_abonnement": lien + "?sub_confirmation=1",
            "avatar": avatar,
            "films": len(ses_films),
            "genres": principaux,
            "documentaires": bool(c.get("documentaires")),
        })
    liste.sort(key=lambda x: -x["films"])
    print(f"Chaînes partenaires : {len(liste)} chaînes, "
          f"{sum(1 for x in liste if x['avatar'])} avec leur photo de profil.")
    return liste


def nouvelles_videos(chaine, cle, connues, pages_max=10):
    """Lecture rapide : les vidéos les plus récentes d'abord, jusqu'à la
    première page qui contient une vidéo déjà connue (le reste est plus ancien)."""
    liste = uploads_de_la_chaine(chaine, cle)
    if not liste:
        return []
    nouvelles, page = [], None
    for _ in range(pages_max):
        parametres = {"part": "contentDetails", "playlistId": liste, "maxResults": 50}
        if page:
            parametres["pageToken"] = page
        reponse = appel_api("playlistItems", parametres, cle)
        ids = [item["contentDetails"]["videoId"] for item in reponse.get("items", [])]
        nouvelles += [i for i in ids if i not in connues]
        page = reponse.get("nextPageToken")
        if not page or any(i in connues for i in ids):
            break
    return nouvelles


def lire_ecartees():
    try:
        with open(FICHIER_ECARTEES, encoding="utf-8") as f:
            return {nom: set(ids) for nom, ids in json.load(f).items()}
    except (OSError, ValueError):
        return {}


def ecrire_ecartees(ecartees):
    lignes = [f"{json.dumps(nom, ensure_ascii=False)}:{json.dumps(sorted(ids))}"
              for nom, ids in sorted(ecartees.items())]
    with open(FICHIER_ECARTEES, "w", encoding="utf-8") as f:
        f.write("{\n" + ",\n".join(lignes) + "\n}\n")


# --- Documentaires (ARTE…) --------------------------------------------------------
DOCUMENTAIRES = set()   # identifiants des vidéos venues d'une chaîne « documentaires »
ETIQUETTE_DOC = re.compile(
    r"^(?:arte|documentaire|docu-?fiction|s[ée]rie documentaire|scope|reportage|arte reportage|"
    r"arte regards|doc)$", flags=re.IGNORECASE)
NUMERO_DE_PARTIE = re.compile(r"^\(?\s*(\d+)\s*/\s*(\d+)\s*\)?$")


def titre_documentaire(titre):
    """« USA, la révolution conservatrice | Nixonland (1968-1974) | 2/3 | Documentaire | ARTE »
    -> « USA, la révolution conservatrice – Nixonland (1968-1974) (2/3) »."""
    morceaux = [m.strip() for m in re.split(r"\s*\|\s*", sans_emojis(titre)) if m.strip()]
    gardes, parties = [], []
    for morceau in morceaux:
        if ETIQUETTE_DOC.match(morceau):
            continue
        numero = NUMERO_DE_PARTIE.match(morceau)
        if numero:
            parties.append(f"({numero.group(1)}/{numero.group(2)})")
            continue
        gardes.append(morceau)
    propre = " – ".join(gardes) or titre.strip()
    return " ".join([propre] + parties)


def finit_par(titre, fin):
    return bool(re.search(r"\|\s*" + re.escape(fin) + r"\s*$", titre or ""))


# Certaines chaînes (CINE PRIME) séparent les parties du titre avec un caractère qui
# ressemble à « | » mais n'en est pas un (⎪, ｜, │…). On le remplace par un vrai « | ».
SEPARATEURS_SPECIAUX = str.maketrans({"⎪": " | ", "｜": " | ", "│": " | ", "∣": " | ", "┃": " | "})


def separateurs_normaux(titre):
    return re.sub(r"\s*\|\s*", " | ", titre.translate(SEPARATEURS_SPECIAUX)).strip(" |") if titre else titre


def details_des_videos(ids, cle):
    details = []
    for debut in range(0, len(ids), 50):
        paquet = ids[debut:debut + 50]
        # « statistics » (j'aime, vues) ne coûte rien de plus : 1 unité par appel.
        reponse = appel_api(
            "videos",
            {"part": "snippet,contentDetails,status,statistics", "id": ",".join(paquet)},
            cle,
        )
        for item in reponse.get("items", []):
            snippet = item.get("snippet")
            if snippet and snippet.get("title") and any(c in snippet["title"] for c in "⎪｜│∣┃"):
                snippet["title"] = separateurs_normaux(snippet["title"])
            details.append(item)
    return details


def titre_principal(titre):
    """« Rouge Rubis : voyageuse du temps malgré elle » -> « rouge rubis ».
    None si le titre n'a pas de sous-titre."""
    morceaux = re.split(r"\s+[:–—-]\s+", titre, maxsplit=1)
    if len(morceaux) < 2:
        return None
    principal = normalise(morceaux[0])
    return principal if len(principal) >= 4 else None


# Doublons au même résumé : certaines chaînes republient le même film sous un
# autre titre (« Danny le Génie » = « Monsters Academy »). Même durée (2 minutes
# d'écart au plus) et résumé presque identique (80 % des mots en commun) = même
# film. Les « Partie 1 / Partie 2 » et les suites numérotées restent séparées, et
# un résumé passe-partout (le même texte sur plus de 4 films) n'est pas utilisé.
MOTS_IGNORES_RESUME = set("""dans pour avec elle elles leur leurs mais plus tout tous toute toutes cette entre vers sont
    sera etre faire fait font avoir avait aussi comme quand alors dont meme sans sous chez apres avant depuis encore
    jamais toujours tres bien film films complet complets francais version gratuit""".split())
PARTIE_OU_EPISODE = re.compile(r"\b(?:partie|part|episode|épisode|chapitre|volume|vol\.?|saison|tome)\b", re.IGNORECASE)


def partie_ou_episode(titre):
    """« … – Partie 2 », « Épisode 3 », « L'oligarque et le marchand d'art (2/3) »."""
    return bool(PARTIE_OU_EPISODE.search(titre) or re.search(r"\(\s*\d+\s*/\s*\d+\s*\)", titre))


# Paires écrites « id1 + id2 => pas un doublon » dans corrections.txt : deux films
# différents que le robot ne doit ni fusionner ni proposer comme doublons possibles.
PAS_DOUBLONS = set()
# Lignes « id => copie à garder » : quand ce film a des doublons, c'est cette copie-là
# qui reste dans l'appli (par exemple celle qui a 27 millions de vues), même si une
# autre chaîne vient avant dans chaines.json.
COPIES_A_GARDER = set()
# Copie retirée -> copie gardée, rempli par sans_doublons (pour reporter les avis
# donnés sur une copie qui a été fusionnée).
FUSIONNES = {}


def mots_du_resume(texte):
    texte = "".join(ch for ch in unicodedata.normalize("NFD", (texte or "").lower()) if unicodedata.category(ch) != "Mn")
    return frozenset(m for m in re.findall(r"[a-z]{4,}", texte) if m not in MOTS_IGNORES_RESUME)


def meme_histoire(a, b, mots, chiffres):
    if abs(a["duree_minutes"] - b["duree_minutes"]) > 2:
        return False
    ma, mb = mots.get(a["id"]), mots.get(b["id"])
    if not ma or not mb:
        return False
    if partie_ou_episode(a["titre"]) or partie_ou_episode(b["titre"]):
        return False
    ca, cb = chiffres[a["id"]], chiffres[b["id"]]
    if ca and cb and ca != cb:
        return False
    return len(ma & mb) / len(ma | mb) >= 0.8


def sans_doublons(films):
    """Un même film peut être publié par plusieurs chaînes. On garde la copie
    de la chaîne qui vient en premier dans chaines.json (ou la plus ancienne),
    et on lui ajoute les genres des autres copies. Deux films de même titre
    mais de durées très différentes (un remake…) sont gardés tous les deux.
    « Rouge rubis » et « Rouge Rubis : voyageuse du temps malgré elle » sont le
    même film s'ils durent presque pareil (2 minutes d'écart au plus) ; mais
    « Harry Potter : A » et « Harry Potter : B » restent deux films."""
    gardes = {}           # titre normalisé -> fiches gardées
    par_principal = {}    # titre sans sous-titre -> fiches gardées qui ont un sous-titre
    resultat = {}
    retires = []
    textes = Counter(" ".join((f.get("description") or "").split()).lower() for f in films.values())
    mots, chiffres, exacts = {}, {}, {}
    for f in films.values():
        texte = " ".join((f.get("description") or "").split()).lower()
        m = mots_du_resume(f.get("description"))
        if len(texte) >= 80 and len(m) >= 10 and textes[texte] <= 4 and not f["chaine"].startswith("ARTE"):
            mots[f["id"]] = m
        # Résumé recopié mot pour mot (Boxoffice republie un film sous 3 à 5 titres
        # avec le même résumé) : même court, c'est un indice très sûr à durée égale.
        if (len(texte) >= 50 and len(m) >= 5 and textes[texte] <= 8 and not f["chaine"].startswith("ARTE")
                and f["id"] not in DOCUMENTAIRES and not est_documentaire(f) and not partie_ou_episode(f["titre"])):
            exacts[f["id"]] = texte
        chiffres[f["id"]] = frozenset(re.findall(r"\d+", f["titre"]))
    par_duree = {}        # durée -> fiches gardées (pour les doublons au même résumé)
    meme_resume = []

    def proche(a, b, ecart):
        return abs(a["duree_minutes"] - b["duree_minutes"]) <= ecart

    # dans l'ordre des chaînes, mais les « copies à garder » passent en premier
    for fid, film in sorted(films.items(), key=lambda e: e[0] not in COPIES_A_GARDER):
        cle_titre = normalise(film["titre"])
        principal = titre_principal(film["titre"])
        double = next((a for a in gardes.get(cle_titre, []) if proche(film, a, 5)), None)
        if double is None and fid in TITRES_CORRIGES:
            # Même titre écrit à la main dans corrections.txt pour les deux copies :
            # c'est le même film même si une copie est un peu plus courte (jusqu'à
            # 15 minutes d'écart), sauf si les années corrigées sont différentes.
            double = next((a for a in gardes.get(cle_titre, []) if a["id"] in TITRES_CORRIGES
                           and proche(film, a, 15)
                           and not (film.get("annee_corrigee") and a.get("annee_corrigee")
                                    and film["annee_corrigee"] != a["annee_corrigee"])), None)
        if double is None and principal:      # « Rouge Rubis : … » après « Rouge rubis »
            double = next((a for a in gardes.get(principal, []) if proche(film, a, 2)), None)
        if double is None:                    # « Rouge rubis » après « Rouge Rubis : … »
            double = next((a for a in par_principal.get(cle_titre, []) if proche(film, a, 2)), None)
        if double is None and (fid in mots or fid in exacts):   # même résumé sous un autre titre
            double = next((a for d in range(film["duree_minutes"] - 2, film["duree_minutes"] + 3)
                           for a in par_duree.get(d, [])
                           if (fid in exacts and exacts.get(a["id"]) == exacts[fid]
                               and not (chiffres[fid] and chiffres[a["id"]] and chiffres[fid] != chiffres[a["id"]])
                               and frozenset((fid, a["id"])) not in PAS_DOUBLONS)
                           or (meme_histoire(film, a, mots, chiffres)
                               and frozenset((fid, a["id"])) not in PAS_DOUBLONS)), None)
            if double is not None:
                meme_resume.append(f"{film['titre']} = {double['titre']}")
        if double is None:
            par_duree.setdefault(film["duree_minutes"], []).append(film)
            gardes.setdefault(cle_titre, []).append(film)
            if principal:
                par_principal.setdefault(principal, []).append(film)
            resultat[fid] = film
            continue
        if film["id"] in TITRES_CORRIGES and double["id"] not in TITRES_CORRIGES:
            # Le titre corrigé à la main l'emporte sur le titre de la copie gardée
            # (« Aux Portes de l'Enfer » devient « Jeruzalem »).
            double["titre"] = film["titre"]
            TITRES_CORRIGES.add(double["id"])
            gardes.setdefault(normalise(double["titre"]), []).append(double)
        if film.get("annee_corrigee") and not double.get("annee_corrigee"):
            double["annee_corrigee"] = film["annee_corrigee"]
        for genre in film["genres"]:
            if genre not in double["genres"]:
                double["genres"].append(genre)
        double["genre"] = double["genre"] or (double["genres"][0] if double["genres"] else "")
        FUSIONNES[fid] = double["id"]
        retires.append(f"{film['titre']} ({film['chaine']})")
    if retires:
        print(f"Doublons retirés : {len(retires)} (ex. : {', '.join(retires[:5])})")
    if meme_resume:
        print(f"  dont {len(meme_resume)} repérés grâce au même résumé sous un autre titre (ex. : {' ; '.join(meme_resume[:5])})")
    return resultat


# « Titre : Exeter » dans la description (pas « Titre original : … »).
TITRE_DESCRIPTION = re.compile(
    r"^[^\w\n]*titre(?:\s+(?:du\s+film|fran[cç]ais|vf))?\s*:\s*(.+?)\s*$",
    flags=re.IGNORECASE | re.MULTILINE,
)


def titre_dans_description(description):
    """Vrai titre écrit par la chaîne dans sa description, ou None."""
    m = TITRE_DESCRIPTION.search(description or "")
    if not m:
        return None
    titre = sans_emojis(m.group(1)).strip(" «»\"'“”.-–—|")
    if not titre or len(titre) > 80 or len(titre.split()) > 12:
        return None
    return titre


# « Naufragé dans l'espace, il refuse d'être sauvé (Solis) » : une accroche,
# puis le vrai nom du film entre parenthèses.
TITRE_ENTRE_PARENTHESES = re.compile(r"^(.+?)\s*[(\[]\s*([^()\[\]]{2,40}?)\s*[)\]]\s*$")
PHRASE_AVEC_PRONOM = re.compile(r",\s*(?:il|elle|ils|elles|on)\b", flags=re.IGNORECASE)
PAS_UN_TITRE = re.compile(
    r"\b(?:vf|vostfr|version|fran[cç]ais|complet|int[ée]gral|in[ée]dit|hd|4k|"
    r"remaster|restaur|colori|director|cut|partie|[ée]pisode|saison|part)\b|^\d+$|\b(?:19|20)\d\d\b",
    flags=re.IGNORECASE,
)


def titre_entre_parentheses(titre):
    """« Naufragé dans l'espace, il refuse d'être sauvé (Solis) » -> « Solis ».
    Seulement si ce qui est avant est une vraie phrase d'accroche : « Il était
    une fois dans l'Ouest (C'era una volta il West) » garde son titre français."""
    m = TITRE_ENTRE_PARENTHESES.match(titre)
    if not m:
        return None
    avant, dedans = m.group(1).strip(" -–—,"), m.group(2).strip()
    if not 1 <= len(dedans.split()) <= 6 or PAS_UN_TITRE.search(dedans):
        return None
    phrase = (PHRASE_AVEC_PRONOM.search(avant) or VERBE_ACCROCHE.search(avant)
              or len(avant.split()) >= 9)
    if len(avant.split()) < 4 or not phrase:
        return None
    return dedans


# « Comète (Emmy Rossum, Justin Long) » : la chaîne a mis les acteurs entre
# parenthèses à la fin du titre. On les retire : « Comète ».
PARTICULES_NOMS = {"de", "du", "des", "da", "di", "van", "von", "der", "den", "le", "la",
                   "el", "al", "bin", "ben", "mc", "st", "jr", "jr."}
NOM_DE_PERSONNE = re.compile(r"^[A-ZÀ-ÖØ-Þ][\w'’.\-]*$")


def est_un_nom(texte):
    """« Emmy Rossum », « Jean-Claude Van Damme » : 2 à 4 mots à majuscule."""
    mots = texte.split()
    if not 2 <= len(mots) <= 4 or any(c.isdigit() for c in texte):
        return False
    return all(NOM_DE_PERSONNE.match(m) or m.lower() in PARTICULES_NOMS for m in mots) \
        and bool(NOM_DE_PERSONNE.match(mots[0])) and bool(NOM_DE_PERSONNE.match(mots[-1]))


def sans_acteurs_entre_parentheses(titre):
    """« Comète (Emmy Rossum, Justin Long) » -> « Comète » ; « Lettres à Clara
    (Al Pacino) » -> « Lettres à Clara ». Chaque nom doit faire 2 à 4 mots à
    majuscule : « Le Bon, la Brute et le Truand (Il buono, il brutto, il cattivo) »
    et « Le Bourgeois Gentilhomme (Molière) » ne bougent pas."""
    m = re.match(r"^(.{2,}?)\s*[(\[]\s*([^()\[\]]+?)\s*[)\]]\s*$", titre)
    if not m:
        return titre
    avant, dedans = m.group(1).strip(" -–—,"), m.group(2)
    avec = re.match(r"^(?:avec|with)\s+(.+)$", dedans, flags=re.IGNORECASE)
    noms_trouves = [n.strip(" .") for n in re.split(r",|&|\set\s|\sand\s", avec.group(1) if avec else dedans)]
    noms_trouves = [n for n in noms_trouves if n]
    if not noms_trouves or not all(est_un_nom(n) for n in noms_trouves):
        return titre
    return avant or titre


# « Le Blob (Remake) », « Zombie (Version restaurée) », « Jade (Fantasy, Aventures) » :
# la chaîne ajoute une mention ou des genres entre parenthèses à la fin du titre.
MENTION_INUTILE = re.compile(
    r"^(?:remake|nouvelle\s+version|version\s+(?:longue|courte|restaur[ée]e|remasteris[ée]e|"
    r"remast[ée]ris[ée]e|int[ée]grale|cin[ée]ma|fran[cç]aise|originale\s+fran[cç]aise)|"
    r"director'?s\s+cut|in[ée]dit|restaur[ée]|remasteris[ée]|remast[ée]ris[ée]|"
    r"hd|full\s+hd|4k|uhd|vf|vff|film\s+complet|film\s+entier)$",
    flags=re.IGNORECASE,
)


def sans_mention_entre_parentheses(titre):
    """« Le Blob (Remake) » -> « Le Blob » ; « Jade (Fantasy, Aventures) » -> « Jade ».
    Les vraies parenthèses du titre restent : « Une Relation (Presque) Parfaite »,
    « Les Feux de l'Amour (ou Presque !) »."""
    m = re.match(r"^(.{2,}?)\s*[(\[]\s*([^()\[\]]+?)\s*[)\]]\s*$", titre)
    if not m:
        return titre
    avant, dedans = m.group(1).strip(" -–—,"), m.group(2).strip()
    if not avant:
        return titre
    if MENTION_INUTILE.match(dedans):
        return avant
    morceaux = [x.strip() for x in re.split(r",|/|&|\set\s", dedans) if x.strip()]
    if morceaux and all(genre_normalise(x, strict=True) for x in morceaux):
        return avant
    return titre


# Titres qui ont peut-être encore quelque chose en trop : listés dans
# a_corriger.txt pour qu'on les vérifie une fois (voir ecrire_a_corriger).
SIGNES_A_VERIFIER = re.compile(
    r"[()\[\]|#]|\b(?:films?|documentaire|complets?|vf|vostfr|remake|4k|hd|version\s+fran[cç]aise)\b",
    flags=re.IGNORECASE,
)


def titre_a_verifier(titre):
    return bool(SIGNES_A_VERIFIER.search(titre))


# « (Nanar) Un chalutier spatial harponne… » : la chaîne met le genre entre
# parenthèses au début du titre. On le retire (le genre est déjà dans la fiche).
ETIQUETTE_DEBUT = re.compile(r"^\s*[(\[]\s*([^()\[\]]{2,25}?)\s*[)\]]\s*[-–—:|]?\s*(.+)$")


def sans_etiquette_de_genre(titre):
    """« (Nanar) Un chalutier spatial… » -> « Un chalutier spatial… ».
    Seulement si ce qui est entre parenthèses est un genre connu."""
    m = ETIQUETTE_DEBUT.match(titre)
    if m and len(m.group(2)) >= 2 and genre_normalise(m.group(1), strict=True):
        return m.group(2).strip()
    return titre


# « Titre original : Space Whale » dans la description : dernier recours quand
# le titre YouTube est une phrase d'accroche et que Wikidata ne connaît pas le film.
TITRE_ORIGINAL = re.compile(r"^[^\w\n]*titre\s+original\s*:\s*(.+?)\s*$",
                            flags=re.IGNORECASE | re.MULTILINE)


def titre_original(texte):
    m = TITRE_ORIGINAL.search(texte or "")
    if not m:
        return None
    titre = sans_emojis(m.group(1)).strip(" «»\"'“”.-–—|")
    if not titre or len(titre) > 80 or len(titre.split()) > 12:
        return None
    return titre


def genres_des_hashtags(description):
    """« #Horreur #ScienceFiction » -> ["Horreur", "Science-fiction"]
    (seulement des genres connus, les autres hashtags sont ignorés)."""
    genres = []
    for tag in re.findall(r"#([^\W\d_][\w-]*)", description or ""):
        tag = re.sub(r"(?<=[a-zà-ÿ])(?=[A-Z])", " ", tag).replace("_", " ")
        genre = genre_normalise(tag, strict=True)
        if genre and genre not in genres:
            genres.append(genre)
    return genres


def titre_avant_tiret(titre):
    """« L'Auberge de Noël – Cinq jours pour s'aimer » -> « L'Auberge de Noël »
    (seulement pour les chaînes marquées « accroche_apres_tiret »)."""
    # Tous les tirets : -, ‐, ‑, ‒, –, —, ―, − (la chaîne n'utilise pas toujours le même).
    m = re.match(r"^(.{2,70}?)\s*[\-\u2010-\u2015\u2212\uFE58\uFE63\uFF0D]\s+(.+)$", titre)
    if m and 1 <= len(m.group(1).split()) <= 10 and len(m.group(2).split()) >= 2:
        return m.group(1).strip()
    return None


def fiche_film(video, chaine):
    snippet = video["snippet"]
    description = snippet.get("description", "")
    # Les genres du titre sont les plus précis. Sinon, ceux des hashtags de la
    # description (#Horreur). Le genre de la chaîne est ajouté en plus, sauf
    # « Animation » : la chaîne Animation publie aussi des films avec de vrais
    # acteurs (ex. « Le Monstre des Sables »).
    genres = (genres_du_titre(snippet.get("title", "")) or genres_de_la_description(description)
              or genres_des_hashtags(description))
    genre_chaine = chaine.get("genre", "")
    if genre_chaine and genre_chaine not in genres:
        if not genres:
            genres.append(genre_chaine)
        elif genre_chaine != "Animation":
            genres.append(genre_chaine)
    fiche_titre = {}
    if chaine.get("documentaires"):
        # Documentaires : le titre YouTube est le bon, une fois nettoyé ; le genre
        # est celui de la chaîne (« Documentaire »), pas « Guerre » ou « Historique ».
        genres = [genre_chaine] if genre_chaine else []
        titre = titre_documentaire(snippet.get("title", ""))
        vrai_titre = entre_parentheses = None
    else:
        titre = sans_etiquette_de_genre(titre_propre(snippet.get("title", "")))
        vrai_titre = titre_dans_description(description)
        entre_parentheses = titre_entre_parentheses(titre)
    if vrai_titre and normalise(vrai_titre) != normalise(titre):
        # La chaîne a mis une accroche dans le titre YouTube, mais le vrai nom
        # du film dans la description : « Titre : Exeter ».
        fiche_titre = {"titre_accroche": titre}
        titre = vrai_titre
    else:
        if entre_parentheses:
            STATS_TITRES["parentheses"] += 1
            fiche_titre = {"titre_accroche": titre}
            titre = entre_parentheses
    if not chaine.get("documentaires"):
        titre = sans_mention_entre_parentheses(sans_acteurs_entre_parentheses(titre))
    if chaine.get("accroche_apres_tiret"):
        # Aussi quand le titre vient de la description (« Titre : … – accroche »).
        avant = titre_avant_tiret(titre)
        if avant:
            fiche_titre = fiche_titre or {"titre_accroche": titre}
            titre = avant
    titre = sans_majuscules(titre)
    if chaine.get("accroche_apres_tiret"):
        # La chaîne sépare parfois le titre de l'accroche par un emoji
        # (« UN MARIAGE CHAOTIQUE 💍 Tout les oppose… ») : le tiret n'apparaît
        # qu'une fois les majuscules remises (« Un Mariage Chaotique – Tout… »).
        avant = titre_avant_tiret(titre)
        if avant:
            fiche_titre = fiche_titre or {"titre_accroche": titre}
            titre = avant
    BLOQUES_TOUS[video["id"]] = pays_bloques(video)
    return {
        **fiche_titre,
        "id": video["id"],
        "titre": titre,
        "titre_youtube": snippet.get("title", ""),
        "description": description_courte(snippet.get("description", "")),
        "duree_minutes": duree_en_minutes(video["contentDetails"].get("duration")),
        "date": snippet.get("publishedAt", ""),
        "miniature": miniature(snippet),
        "genre": genres[0] if genres else "",
        "genres": genres,
        "chaine": chaine["nom"],
        # Statut « conçu pour les enfants » de YouTube : l'appli doit couper tout
        # suivi pour ces vidéos (règles des API YouTube, III.E.4.j).
        "pour_enfants": bool(video.get("status", {}).get("madeForKids", False)),
        **statistiques(video),
        **({"pays_bloques": [c for c in pays_bloques(video) if c in PAYS_PUBLIES]}
           if any(c in PAYS_PUBLIES for c in pays_bloques(video)) else {}),
    }


def statistiques(video):
    """Nombre de vues et de « j'aime » sur YouTube. « jaime » est absent quand
    la chaîne cache ses j'aime."""
    stats = video.get("statistics", {})
    resultat = {}
    for cle_youtube, cle_catalogue in (("viewCount", "vues"), ("likeCount", "jaime")):
        valeur = str(stats.get(cle_youtube, ""))
        if valeur.isdigit():
            resultat[cle_catalogue] = int(valeur)
    return resultat


def stats_du_jour(films, ancien):
    """Les j'aime et les vues ne sont mis à jour qu'une fois par jour (premier
    passage de la journée) : sinon le catalogue changerait à chaque passage et
    l'appli le retéléchargerait pour rien. Les nouveaux films ont tout de suite
    leurs chiffres. Renvoie la date des chiffres (« statistiques_du »)."""
    aujourd_hui = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    if ancien.get("statistiques_du") != aujourd_hui:
        return aujourd_hui
    anciens = {film.get("id"): film for film in ancien.get("films", [])}
    for film in films.values():
        avant = anciens.get(film["id"])
        if avant is None or "vues" not in avant:
            continue
        for cle in ("vues", "jaime"):
            film.pop(cle, None)
            if cle in avant:
                film[cle] = avant[cle]
    return aujourd_hui


# --- Vrais titres (Wikidata) -------------------------------------------------
#
# Certaines chaînes (Ciné Nanar…) remplacent le nom du film par une phrase
# d'accroche : « Pour sauver sa fille, il va devoir traverser une planète
# condamnée ». Leur description donne alors le réalisateur et les acteurs
# (« ►Réalisation », « ►ACTEURS »). Le robot demande à Wikidata (gratuit, sans
# clé, sans quota YouTube) quel film les réunit, et prend son titre français.
# Le résultat est retenu dans catalogue.json (« titres_trouves »).

WIKIDATA_SPARQL = "https://query.wikidata.org/sparql"
MAX_DEMANDES_WIKIDATA = 150   # par jour
REESSAI_TITRE_JOURS = 30      # film non trouvé : on redemande après 30 jours
REGLE_TITRES = 2              # changer ce numéro fait tout redemander à Wikidata
TOLERANCE_DUREE_MINUTES = 15  # durée Wikidata trop différente : ce n'est pas le même film
STATS_TITRES = {"trouves": [], "pas_trouves": 0, "sans_equipe": 0, "sans_reponse": 0,
                "deux_points": 0, "parentheses": 0, "titre_original": 0}

VERBE_ACCROCHE = re.compile(
    r"\b(?:il|elle|ils|elles|on)\s+(?:va|vont|doit|doivent|devra|devront|veut|veulent|"
    r"est|sont|a|ont|se|s'|s’|ne|n'|n’|d[ée]couvre|d[ée]couvrent|devient|deviennent|"
    r"pense|pensait|croit|croyait|tente|tentent)\b",
    flags=re.IGNORECASE,
)


# « Réapprendre à vivre sur le dos d'une jument », « Briser le bonheur d'une
# rock star… » : une phrase qui commence par un verbe à l'infinitif suivi d'un
# petit mot français (Ciné Movies et Ciné Nanar remettent ainsi leurs films en ligne).
INFINITIF_EN_TETE = re.compile(
    r"^\W*([a-zà-ÿœ]{3,}(?:er|ir|re|oir))\s+(?:à|au|aux|le|la|les|l['’]|un|une|des|du|de|d['’]|"
    r"sa|son|ses|mon|ma|mes|ton|ta|tes|leur|leurs|dans|sur|pour|avec|en|sans|chez|par|ce|cette|ces)(?=\s|['’]|\w)",
    flags=re.IGNORECASE,
)
PAS_DES_VERBES = set("""dernier dernière premier première hiver mer fer enfer amer soir espoir miroir
terre guerre pierre père mère frère ombre chambre histoire mémoire victoire gloire monstre maître
autre notre votre contre entre outre cher super hier fier tigre livre libre lettre titre spectre
centre théâtre lumière rivière frontière prière sorcière croisière carrière manière matière cuir
désir plaisir loisir avenir sourire empire vampire navire martyr ordre noir""".split())


def commence_par_un_infinitif(titre):
    m = INFINITIF_EN_TETE.match(titre)
    return bool(m) and m.group(1).lower() not in PAS_DES_VERBES


def est_une_accroche(titre):
    """Vrai si le « titre » ressemble à une phrase plutôt qu'à un nom de film.
    Une virgule ne suffit pas : « Creuse ta fosse, j'aurai ta peau » est un
    vrai titre. Il faut une phrase longue, ou « il va… », « elle doit… »,
    ou une phrase de 7 mots ou plus qui commence par un infinitif."""
    mots = titre.split()
    if len(mots) >= 10:
        return True
    if len(mots) >= 7 and commence_par_un_infinitif(titre):
        return True
    return len(mots) >= 6 and bool(VERBE_ACCROCHE.search(titre))


def titre_avant_deux_points(titre):
    """« Ice Road Terror : la créature rôde sur la route » -> « Ice Road Terror »."""
    m = re.match(r"^(.{2,60}?)\s+:\s+(.+)$", titre)
    if m and 1 <= len(m.group(1).split()) <= 6 and len(m.group(2).split()) >= 4:
        return m.group(1).strip()
    return None


def suite_en_minuscule(titre):
    """« Evasive Action : un convoi de détenus pris d'assaut » : après « : », une
    phrase qui commence par une minuscule décrit le film (un vrai sous-titre
    commence par une majuscule : « Astérix et Obélix : Mission Cléopâtre »)."""
    m = re.match(r"^(.{2,60}?)\s+:\s+(.+)$", titre)
    return bool(m) and m.group(2)[:1].islower()


def deja_le_bon_titre(titre_youtube, titre_wikidata):
    """Vrai si Wikidata renvoie en fait le même titre (« Ciakmull, le bâtard
    de Dodge City » / « Ciak Mull ») : la chaîne avait déjà le vrai nom."""
    a = normalise(titre_youtube).replace(" ", "")
    b = normalise(titre_wikidata).replace(" ", "")
    return bool(a and b) and (a in b or b in a or difflib.SequenceMatcher(None, a, b).ratio() >= 0.6)


def noms(ligne):
    """« Kellan Lutz, Daniel MacPherson et Isabel Lucas » -> liste de noms."""
    resultat = []
    for nom in re.split(r"[,/&;]|\set\s|\sand\s", ligne):
        nom = re.sub(r"\s+", " ", nom).strip(" .-–—:")
        if 2 <= len(nom.split()) <= 5 and len(nom) <= 60 and nom not in resultat:
            resultat.append(nom)
    return resultat


def equipe_du_film(description):
    """Lit le réalisateur et les acteurs dans la description YouTube."""
    def section(motif):
        m = re.search(r"(?:^|\n)[^\w\n]*(?:" + motif + r")\s*:?[ \t]*(?:\n\s*)?([^\n]+)",
                      description, flags=re.IGNORECASE)
        return noms(m.group(1)) if m else []
    realisateurs = section(r"r[ée]alisation|r[ée]alisateurs?|r[ée]alisatrices?|r[ée]alis[ée] par")
    acteurs = section(r"acteurs?|casting|distribution")
    return realisateurs[:2], acteurs[:5]


def requete_wikidata(realisateurs, acteurs):
    def valeurs(liste):
        liste = [n.replace("\\", "").replace('"', "") for n in liste]
        return " ".join(f'"{n}"@{langue}' for n in liste for langue in ("mul", "en", "fr"))
    lien_realisateur = ""
    if realisateurs:
        lien_realisateur = (f"VALUES ?nomReal {{ {valeurs(realisateurs)} }} "
                            "?real rdfs:label ?nomReal . ?film wdt:P57 ?real .")
    return f"""SELECT ?film (SAMPLE(?fr) AS ?titreFr) (SAMPLE(?en) AS ?titreEn)
       (SAMPLE(?d) AS ?duree) (MIN(?an) AS ?annee) (COUNT(DISTINCT ?acteur) AS ?n) WHERE {{
  {lien_realisateur}
  VALUES ?nomActeur {{ {valeurs(acteurs)} }}
  ?acteur rdfs:label ?nomActeur .
  ?film wdt:P161 ?acteur .
  OPTIONAL {{ ?film rdfs:label ?fr . FILTER(LANG(?fr) = "fr") }}
  OPTIONAL {{ ?film rdfs:label ?en . FILTER(LANG(?en) = "en") }}
  OPTIONAL {{ ?film wdt:P2047 ?d }}
  OPTIONAL {{ ?film wdt:P577 ?sortie . BIND(YEAR(?sortie) AS ?an) }}
}} GROUP BY ?film ORDER BY DESC(?n) LIMIT 5"""


def appel_wikidata(requete):
    requete_http = urllib.request.Request(
        WIKIDATA_SPARQL + "?" + urllib.parse.urlencode({"query": requete}),
        headers={"User-Agent": USER_AGENT, "Accept": "application/sparql-results+json"},
    )
    with urllib.request.urlopen(requete_http, timeout=60) as reponse:
        return json.load(reponse)


def chercher_vrai_titre(realisateurs, acteurs, duree_youtube=None):
    """Renvoie le titre du seul film qui réunit ce réalisateur et ces acteurs,
    ou None (rien trouvé, ou plusieurs films possibles)."""
    film = chercher_film(realisateurs, acteurs, duree_youtube)
    return film["titre"] if film else None


def chercher_film(realisateurs, acteurs, duree_youtube=None):
    """Le seul film Wikidata qui réunit ce réalisateur et ces acteurs :
    {"titre", "annee"}, ou None (rien trouvé, ou plusieurs films possibles)."""
    lignes = appel_wikidata(requete_wikidata(realisateurs, acteurs))["results"]["bindings"]
    films = []
    for ligne in lignes:
        titre = (ligne.get("titreFr") or ligne.get("titreEn") or {}).get("value", "").strip()
        n = int(ligne.get("n", {}).get("value", 0))
        try:
            duree = float(ligne.get("duree", {}).get("value", ""))
            if duree > 400:          # parfois donnée en secondes
                duree = duree / 60
        except ValueError:
            duree = None
        annee = ligne.get("annee", {}).get("value", "")
        annee = int(annee) if annee.lstrip("-").isdigit() else None
        if titre:
            films.append((n, titre, duree, annee))
    # Il faut deux acteurs en commun (un seul ne suffit pas : un réalisateur
    # tourne souvent plusieurs films avec le même acteur). Exception : la
    # description ne cite qu'un acteur, et le réalisateur est connu.
    minimum = 1 if (realisateurs and len(acteurs) == 1) else 2
    if not films or films[0][0] < minimum:
        return None
    if len(films) > 1 and films[1][0] == films[0][0]:
        return None  # deux films aussi probables : on ne devine pas
    n, titre, duree, annee = films[0]
    if duree and duree_youtube and abs(duree - duree_youtube) > TOLERANCE_DUREE_MINUTES:
        return None  # pas la même durée : pas le même film
    return {"titre": titre, "annee": annee}


def vrais_titres(films, textes_films, ancien_catalogue):
    """Remplace les phrases d'accroche par le vrai titre quand Wikidata le connaît.
    Renvoie la mémoire des recherches."""
    aujourd_hui = datetime.now(timezone.utc).date()
    ancienne = ancien_catalogue.get("titres_trouves", {})
    memoire = {}
    deja_demande = {}   # même équipe (film publié sur plusieurs chaînes) : une seule demande
    demandes = 0
    pannes = 0
    panne = False

    def demander(realisateurs, acteurs, duree):
        """Demande à Wikidata, avec un second essai si le serveur hoquette."""
        nonlocal demandes, pannes, panne
        cle = (tuple(realisateurs), tuple(acteurs), duree)
        if cle in deja_demande:
            return deja_demande[cle]
        for essai in (1, 2):
            try:
                demandes += 1
                titre = chercher_vrai_titre(realisateurs, acteurs, duree)
                time.sleep(1)  # Wikidata demande de ne pas aller trop vite
                deja_demande[cle] = titre
                return titre
            except Exception as erreur:
                if essai == 1:
                    time.sleep(5)
                    continue
                pannes += 1
                if pannes >= 3:  # Wikidata vraiment en panne : on réessaiera demain
                    print(f"Wikidata indisponible ({erreur}) : vrais titres remis à demain.")
                    panne = True
                raise

    for fid, film in films.items():
        if fid in DOCUMENTAIRES:   # le titre d'un documentaire est déjà le bon
            continue
        accroche = est_une_accroche(film["titre"])
        avant = titre_avant_deux_points(film["titre"])
        if avant and (accroche or suite_en_minuscule(film["titre"])):
            # le vrai titre est déjà là, avant « : »
            STATS_TITRES["deux_points"] += 1
            film["titre_accroche"] = film["titre"]
            film["titre"] = sans_majuscules(avant)
            continue
        if not accroche:
            continue
        r = ancienne.get(fid)
        if r is not None and r.get("regle") != REGLE_TITRES:
            r = None  # trouvé avec une ancienne règle : on redemande
        if r is not None:
            memoire[fid] = r
        a_demander = r is None
        if r and not r.get("titre"):
            try:
                a_demander = (aujourd_hui - date.fromisoformat(r.get("date", ""))).days \
                    >= REESSAI_TITRE_JOURS
            except ValueError:
                a_demander = True
        if a_demander and not panne and demandes < MAX_DEMANDES_WIKIDATA:
            realisateurs, acteurs = equipe_du_film(textes_films.get(fid, ""))
            titre = None
            if not acteurs:
                STATS_TITRES["sans_equipe"] += 1
            else:
                try:
                    titre = demander(realisateurs, acteurs, film.get("duree_minutes"))
                except Exception:
                    STATS_TITRES["sans_reponse"] += 1
                    continue  # pas de réponse : on redemandera au prochain passage
                if titre and deja_le_bon_titre(film["titre"], titre):
                    titre = None
                if titre:
                    STATS_TITRES["trouves"].append(f"{film['titre']} → {titre}")
                else:
                    STATS_TITRES["pas_trouves"] += 1
            r = memoire[fid] = {"titre": titre, "date": aujourd_hui.isoformat(),
                                "regle": REGLE_TITRES}
        if r and r.get("titre"):
            film["titre_accroche"] = film["titre"]
            film["titre"] = r["titre"]
        elif not film.get("titre_accroche"):
            original = titre_original(textes_films.get(fid, ""))
            if original:
                STATS_TITRES["titre_original"] += 1
                film["titre_accroche"] = film["titre"]
                film["titre"] = sans_majuscules(original)
    gardes = sum(1 for f in films.values() if f.get("titre_accroche"))
    print(f"Vrais titres : {gardes} films avec une phrase d'accroche corrigée "
          f"({STATS_TITRES['deux_points']} grâce au titre écrit avant « : », "
          f"{STATS_TITRES['parentheses']} grâce au titre écrit entre parenthèses, "
          f"{STATS_TITRES['titre_original']} grâce au « Titre original » de la description, "
          f"{len(STATS_TITRES['trouves'])} trouvés aujourd'hui sur Wikidata, "
          f"{STATS_TITRES['pas_trouves']} inconnus de Wikidata, "
          f"{STATS_TITRES['sans_equipe']} sans acteurs dans la description, "
          f"{STATS_TITRES['sans_reponse']} sans réponse de Wikidata).")
    for ligne in STATS_TITRES["trouves"][:20]:
        print("  ✓ " + ligne)
    return memoire


# Films remis en ligne sous une phrase d'accroche : Ciné Movies et Ciné Nanar
# suppriment un film puis le republient avec une phrase pour titre
# (« La Guérison au Galop » -> « Réapprendre à vivre sur le dos d'une jument »).
# On redonne au nouveau film le titre de l'ancien : même chaîne, durée à 1 minute
# près, ancien film retiré de YouTube depuis 14 jours au plus. Seulement s'il n'y a
# qu'un seul ancien film possible (sinon, il reste dans a_corriger.txt).
JOURS_REMISE_EN_LIGNE = 14
TITRES_REPRIS = {}   # id du film remis en ligne -> id de l'ancienne vidéo


# Saisons de séries publiées comme un seul « film » (3 h 30, 6 h, 10 h…) : au-delà
# de DUREE_MAX_MINUTES, une vidéo est écartée, sauf une trilogie (le mot est dans le
# titre) ou un film dont le titre a été corrigé dans corrections.txt (donc vérifié).
# Les copies d'une même série sont ainsi écartées ensemble, et les prochaines aussi.
DUREE_MAX_MINUTES = 210


def sans_les_trop_longs(films):
    garde, ecartes = {}, []
    for fid, film in films.items():
        trop_long = (film.get("duree_minutes") or 0) > DUREE_MAX_MINUTES
        if trop_long and fid not in DOCUMENTAIRES and not est_documentaire(film) \
                and not film.get("chaine", "").startswith("ARTE") \
                and "trilogie" not in normalise(film["titre"]) and fid not in TITRES_CORRIGES:
            ecartes.append(film)
        else:
            garde[fid] = film
    print(f"Vidéos de plus de {DUREE_MAX_MINUTES // 60} h {DUREE_MAX_MINUTES % 60:02d} écartées"
          f" (saisons de séries) : {len(ecartes)}.")
    for film in sorted(ecartes, key=lambda f: -f["duree_minutes"])[:20]:
        m = film["duree_minutes"]
        print(f"  ✗ {film['titre']} ({m // 60} h {m % 60:02d}, {film.get('chaine', '')})")
    return garde


def anciens_films_retires(ancien, films, vus_youtube, jours=JOURS_REMISE_EN_LIGNE):
    """Films retirés de YouTube récemment (déjà suivis, ou disparus à ce passage)."""
    aujourd_hui = datetime.now(timezone.utc).date()
    retires = {}
    for entree in ancien.get("films_retires", []):
        try:
            age = (aujourd_hui - datetime.strptime(entree["retire_le"], "%Y-%m-%d").date()).days
        except (KeyError, ValueError, TypeError):
            continue
        if age <= jours and entree.get("id") and entree["id"] not in films and entree.get("titre"):
            retires[entree["id"]] = entree
    for film in ancien.get("films", []):
        fid = film.get("id")
        if fid and fid not in films and fid not in vus_youtube and film.get("titre"):
            retires.setdefault(fid, film)
    return retires


def titres_des_films_remis_en_ligne(films, ancien, vus_youtube):
    retires = anciens_films_retires(ancien, films, vus_youtube)
    choix = {}
    for fid, film in films.items():
        # les documentaires (ARTE…) ont souvent de longs titres : jamais concernés
        if fid in DOCUMENTAIRES or est_documentaire(film) or film.get("chaine", "").startswith("ARTE") \
                or not est_une_accroche(film["titre"]):
            continue
        duree = film.get("duree_minutes")
        possibles = [rid for rid, r in retires.items()
                     if r.get("chaine") == film.get("chaine") and duree and r.get("duree_minutes")
                     and abs(r["duree_minutes"] - duree) <= 1 and not est_une_accroche(r["titre"])
                     and not est_documentaire(r)]
        if len(possibles) == 1:
            choix[fid] = possibles[0]
    pris = Counter(choix.values())
    repris = []
    for fid, rid in choix.items():
        if pris[rid] > 1:   # deux nouvelles vidéos pour un seul ancien film : on ne devine pas
            continue
        film = films[fid]
        film["titre_accroche"] = film["titre"]
        film["titre"] = retires[rid]["titre"]
        TITRES_REPRIS[fid] = rid
        repris.append(f"{film['titre_accroche']} → {film['titre']}")
    print(f"Films remis en ligne sous une phrase d'accroche : {len(repris)} ont retrouvé leur titre"
          f" (même chaîne et même durée qu'un film retiré depuis {JOURS_REMISE_EN_LIGNE} jours au plus).")
    for ligne in repris[:20]:
        print("  ✓ " + ligne)
    return repris


# --- Bandes-annonces ---------------------------------------------------------
#
# Google limite les recherches YouTube (search.list) à 100 par jour et par
# projet, à part du quota de 10 000 points (remise à zéro à 9 h, heure de Paris).
# Le robot en fait donc au plus MAX_RECHERCHES par jour, pendant le grand passage
# qui suit la remise à zéro, en commençant par les films les plus vus, et retient
# le résultat dans catalogue.json (« recherches_bandes_annonces ») pour ne pas
# chercher deux fois. L'année de sortie trouvée (« annee ») sert aussi de preuve.
# Chaque jour, les bandes-annonces déjà trouvées sont revérifiées (1 point
# par paquet de 50) : une vidéo supprimée ou bloquée disparaît de l'appli.

MAX_RECHERCHES = int(os.environ.get("MAX_RECHERCHES", "90"))
# Les passages rapides de la journée (toutes les 2 heures) et les lancements à la
# main mettent 0 : ils ajoutent les nouveaux films sans toucher aux recherches,
# gardées pour le grand passage.
# Version de la règle de choix. 2 = titre exact ; 3 = + VF écrite dans le titre
# + preuve que c'est le même film (acteurs, réalisateur ou année) ;
# 4 = comme 3, mais la VOSTFR est aussi acceptée quand il n'y a pas de VF ;
# 5 = la preuve n'est plus obligatoire (les descriptions des films en ont
# rarement), mais une année différente fait refuser la vidéo, et les vidéos
# avec une preuve passent en premier ;
# 6 = dans la description du film, on ignore les années égales ou postérieures
# à sa mise en ligne sur YouTube (« © 2026 »…) : ce n'est pas l'année du film.
# Changer ce numéro efface toutes les recherches faites avec l'ancienne règle
# (trouvées ou non) : elles sont refaites avec la nouvelle.
REGLE_BA = 6   # (règle 7 « preuve obligatoire » : appliquée sans tout effacer, voir bandes_annonces)
REESSAI_JOURS = 90          # film sans bande-annonce : on recherche après 90 jours
DUREE_MAX_BA_MINUTES = 6

MOTS_BA = re.compile(r"bande[- ]?annonce|\btrailer\b|\bteaser\b", flags=re.IGNORECASE)
# Les films gratuits sur YouTube ne sont pas des films Netflix, Prime Video ou
# Disney+ : une bande-annonce de ces plateformes parle d'un autre film.
MOTS_BA_REFUSES = re.compile(
    r"netflix|prime\s*video|disney\s*\+|disney\s*plus|"
    r"english|anglais|r[ée]action|critique|review|analyse|"
    r"explication|fan[- ]?made|parodie|r[ée]sum[ée]|making[- ]of|interview|extrait",
    flags=re.IGNORECASE,
)
# « Bande-annonce » seul ne dit pas la langue : le titre doit dire VF, FR,
# français… ou VOSTFR (version originale sous-titrée en français).
SIGNES_VOSTFR = re.compile(
    r"\bvost(?:fr|f)?\b|\bvo\s*st\s*fr?\b|\bvo\b.*sous[- ]?titr|sous[- ]?titr\w*\s+(?:en\s+)?fran[cç]ais",
    flags=re.IGNORECASE,
)
SIGNES_VF = re.compile(r"\bVFF?\b|\bFR\b|fran[cç]ais|version\s+fran[cç]aise", flags=re.IGNORECASE)


def langue_du_titre(titre):
    """« VF », « VOSTFR », ou None si le titre ne dit pas que c'est en français."""
    if SIGNES_VOSTFR.search(titre):
        return "VOSTFR"
    if SIGNES_VF.search(titre):
        return "VF"
    return None

# Mots qui commencent souvent par une majuscule sans être un nom de personne :
# ils ne comptent pas comme preuve que deux vidéos parlent du même film.
MOTS_PAS_DES_NOMS = set("""
a à au aux avec avant apres alors au aussi bande annonce annonces bientot blu bonus ca car ce ces
cette chaine cinema cine complet complete dans de des decouvrez disponible distribution du dvd d elle
elles en entre et exclusif exclusive facebook film films francais francaise france hd il ils instagram
je jamais la le les leur lui mais meme nous on ou official officiel officielle par pendant plus pour
quand qui que regardez retrouvez sa sans se ses si son sortie sous suivez sur synopsis teaser tiktok
toujours tous tout trailer twitter un une vf vff video videos vod vous youtube abonnez abonne
prime amazon netflix disney canal plus apple tv allocine filmsactu bande-annonce genre duree date
lundi mardi mercredi jeudi vendredi samedi dimanche janvier fevrier mars avril mai juin juillet aout
septembre octobre novembre decembre realise realisateur realisatrice casting avec acteurs actrices
nationalite americain americaine francais anglais britannique version originale long metrage
vost vostfr vostf vo st fr titre titres titree titrees
""".split())
# Les genres non plus : « Comédie Romantique » ou « Science Fiction » dans deux
# vidéos ne prouvent pas que c'est le même film.
MOTS_PAS_DES_NOMS |= {mot for g in GENRES_CONNUS for mot in re.split(r"[\s-]+", sans_accents(g).lower())} | set("""
science fiction romantique dramatique epouvante suspense fantasy horror comedy romance drama
thriller action adventure animated animation family christmas teen movie kids enfants
""".split())


def preuves(texte, mots_titre):
    """Années et noms propres (deux mots à majuscule qui se suivent : « Bruce
    Willis ») d'un texte. Sert à vérifier qu'une bande-annonce et un film qui
    portent le même titre sont bien le même film."""
    texte = html.unescape(texte or "")
    annees = set(re.findall(r"\b(?:19[2-9]\d|20[0-4]\d)\b", texte))
    noms = set()
    for phrase in re.split(r"[\n.,;:!?()\[\]{}|/«»\"“”•–—]+", texte):
        mots = re.findall(r"[A-Za-zÀ-ÖØ-öø-ÿ-]+", phrase)
        for a, b in zip(mots, mots[1:]):
            if not (a[0].isupper() and b[0].isupper()):
                continue
            na, nb = normalise(a), normalise(b)
            if len(na) < 2 or len(nb) < 2:
                continue
            if any(m in MOTS_PAS_DES_NOMS or m in mots_titre for m in (na + " " + nb).split()):
                continue
            noms.add(f"{na} {nb}")
    return annees, noms


def meme_film(texte_film, texte_ba, titre_film, annee_mise_en_ligne=None):
    """Compare un film et une bande-annonce qui portent le même titre.
    annee_mise_en_ligne : année où le film complet a été publié sur YouTube.
    Les années égales ou postérieures dans sa description (« © 2026 »,
    « nouveauté 2026 »…) ne sont pas l'année du film : on les ignore.
    Renvoie (verdict, détail) :
      ("preuve", …)  un même nom (acteur, réalisateur…) ou la même année ;
      ("conflit", …) les deux donnent une année, et elles sont différentes ;
      ("neutre", "")  rien pour confirmer ni pour contredire."""
    mots_titre = set(normalise(titre_film).split())
    annees_f, noms_f = preuves(texte_film, mots_titre)
    annees_b, noms_b = preuves(texte_ba, mots_titre)
    if annee_mise_en_ligne:
        annees_f = {a for a in annees_f if int(a) < annee_mise_en_ligne}
    communs = sorted(noms_f & noms_b)
    if communs:
        return "preuve", ", ".join(communs[:2])
    proches = sorted(a for a in annees_f for b in annees_b if abs(int(a) - int(b)) <= 1)
    if proches:
        return "preuve", "année " + proches[0]
    if annees_f and annees_b:
        return "conflit", f"film {min(annees_f)} / vidéo {min(annees_b)}"
    return "neutre", ""


STATS_BA = {"pas_francais": 0, "autre_langue": 0, "conflit": 0, "avec_preuve": 0,
            "sans_preuve": 0, "sans_indice": 0, "retirees": []}
EXEMPLES_REFUSES = []


def normalise(texte):
    return re.sub(r"[^a-z0-9]+", " ", sans_accents(html.unescape(texte or ""))).strip()


# Mots qu'on accepte autour du titre du film dans le titre d'une bande-annonce.
# Les articles (le, la, the…) et les chiffres n'en font pas partie : « The Head
# Hunter » ou « Rage 2 » ne sont pas « Head Hunter » ou « Rage ».
MOTS_AUTOUR_BA = {
    "bande", "annonce", "annonces", "bandeannonce", "trailer", "teaser", "vf", "vff",
    "officielle", "officiel", "official", "francais", "francaise", "french", "hd", "4k",
    "uhd", "nouvelle", "nouveau", "exclusive", "exclusif", "film", "en", "version",
    "de", "du", "d", "fr", "et", "vost", "vostfr", "vostf", "vo", "st", "stfr", "sous",
    "titre", "titres", "titree", "titrees",
} | {mot for g in GENRES_CONNUS for mot in normalise(g).split()}
SEPARATEURS_BA = re.compile(r"\s?\|\s?")  # « Titre | Bande-annonce VF | Chaîne »


def titre_correspond(titre_film, titre_video):
    """Vrai si la vidéo porte le titre exact du film, entouré seulement de mots
    comme « bande-annonce », « VF », l'année ou le genre."""
    cible = normalise(titre_film).split()
    if not cible:
        return False
    for morceau in [titre_video] + SEPARATEURS_BA.split(titre_video):
        mots = normalise(morceau).split()
        for debut in range(len(mots) - len(cible) + 1):
            if mots[debut:debut + len(cible)] != cible:
                continue
            autour = mots[:debut] + mots[debut + len(cible):]
            if all(m in MOTS_AUTOUR_BA or re.fullmatch(r"(19|20)\d\d", m) for m in autour):
                return True
    return False


def chercher_bande_annonce(film, cle, exclus):
    """Renvoie les vidéos candidates (id, titre, langue), les VF en premier,
    puis les VOSTFR."""
    cible = normalise(film["titre"])
    if len(cible) < 2:
        return []
    # 10 résultats coûtent autant de quota que 5 (100 points par recherche).
    reponse = appel_api("search", {
        "part": "snippet", "q": f'{film["titre"]} bande annonce', "type": "video",
        "maxResults": 10, "regionCode": PAYS, "relevanceLanguage": "fr",
        "videoEmbeddable": "true", "videoDuration": "short",
    }, cle, fatal=False)
    candidats = []
    for item in reponse.get("items", []):
        id_video = item.get("id", {}).get("videoId")
        titre = html.unescape(item.get("snippet", {}).get("title", ""))
        if not id_video or id_video in exclus or id_video == film["id"]:
            continue
        if not MOTS_BA.search(titre) or MOTS_BA_REFUSES.search(titre):
            continue
        if not titre_correspond(film["titre"], titre):
            continue  # la vidéo doit porter exactement le titre du film
        langue = langue_du_titre(titre)
        if langue is None:
            STATS_BA["pas_francais"] += 1
            continue  # « bande-annonce » seul ne veut pas dire « en français »
        candidats.append((id_video, titre, langue))
    candidats.sort(key=lambda c: 0 if c[2] == "VF" else 1)
    return candidats


def bandes_annonces_lisibles(ids, cle, exclus):
    """Parmi ces vidéos, garde celles qu'on peut lire dans l'appli en France.
    Renvoie {id: détails de la vidéo} (titre et description compris)."""
    bonnes = {}
    ids = list(dict.fromkeys(ids))
    for debut in range(0, len(ids), 50):
        reponse = appel_api("videos", {
            "part": "snippet,contentDetails,status", "id": ",".join(ids[debut:debut + 50]),
        }, cle, fatal=False)
        for video in reponse.get("items", []):
            statut = video.get("status", {})
            contenu = video.get("contentDetails", {})
            if video["id"] in exclus:
                continue
            if statut.get("privacyStatus") != "public" or not statut.get("embeddable", False):
                continue
            if contenu.get("contentRating", {}).get("ytRating") == "ytAgeRestricted":
                continue
            if duree_en_minutes(contenu.get("duration")) > DUREE_MAX_BA_MINUTES:
                continue
            if autorise_en_france(video):
                bonnes[video["id"]] = video
    return bonnes


def langue_pas_francaise(video):
    """Vrai si YouTube indique une langue audio autre que le français."""
    audio = (video.get("snippet", {}).get("defaultAudioLanguage") or "").lower()
    return bool(audio) and not audio.startswith("fr")


def a_des_indices(texte_film, titre_film, annee_mise_en_ligne):
    """Vrai si la description du film donne de quoi prouver qu'une
    bande-annonce est la bonne : un nom (acteur, réalisateur) ou une année."""
    annees, noms = preuves(texte_film, set(normalise(titre_film).split()))
    if annee_mise_en_ligne:
        annees = {a for a in annees if int(a) < annee_mise_en_ligne}
    return bool(annees or noms)


# --- Bandes-annonces des chaînes officielles (sans recherche YouTube) -------
#
# FilmsActu publie presque toutes les bandes-annonces françaises, avec des titres
# comme « CLEAN Bande Annonce VF (2023) Adrien Brody ». Lire la liste de ses
# vidéos coûte 1 point par paquet de 50 (environ 200 points en tout), au lieu de
# 100 points par recherche. Beaucoup de films portent le même titre : chaque
# bande-annonce passe donc une DOUBLE VÉRIFICATION, et les deux doivent réussir.
#   1. Même époque : la bande-annonce a été publiée avant la mise en ligne du
#      film sur YouTube (à 2 mois près). Une bande-annonce plus récente parle
#      forcément d'un autre film qui porte le même nom. Et si l'année du film
#      est connue, c'est celle écrite dans le titre de la bande-annonce (à 1 an près).
#   2. Même film : un même nom (acteur, réalisateur…) est cité dans la
#      bande-annonce et dans la description complète du film ; ou, pour un
#      titre d'au moins 3 mots, la même année (à 1 an près), si l'un des deux ne
#      cite aucun acteur. S'ils citent tous les deux des acteurs, mais aucun en
#      commun, la bande-annonce est refusée.
# Une bande-annonce qui ne réussit qu'une des deux est listée « à vérifier à la
# main » : pour l'accepter, ajouter son id dans valides.txt.
CHAINES_BA = [{"nom": "FilmsActu", "handle": "@FilmsActu"}]
MOTS_TITRE_LONG = 3
# Bandes-annonces retirées le 4 décembre 2026, quand la double vérification a été
# mise en place : elles sont revérifiées avec la règle du titre long. Les
# bandes-annonces retirées ensuite sont retenues dans « retiree » (catalogue.json).
RETIREES_4_DECEMBRE = {
    "4AcnGt2VA3k": "sShEeFDrNjc", "glxqtAZbYWk": "NVYX8udkRrU", "KMYSdPsopQY": "ieQxWhArSSA",
    "dx6wI7YcTKk": "J5VvzJmiqJc", "caVRp2MEfrk": "4enNqjx1hn4", "57eVWGo9Ohk": "BAcr2kSCClk",
    "16MqimHhNkc": "tNgETIdENDY", "zi9OuxgUJko": "aCiyYlMf9n8", "LAbFzO1NlCk": "2jf6hPO8i4U",
    "oCvsPQCWqkQ": "W_dx9aj_xHA", "DiJhe6IwYHs": "uSmkc0q9afI", "8E7jYH7UMTc": "RsofB6bkj2o",
    "KicUigoiek0": "5iTS_50I4ZM", "bV1LPayBgSw": "HVhtI7Ee9uk", "3A6OspZ12hA": "KMqynQuZBBQ",
    "S9k1QvFbLZ8": "3JNfipzUjs0", "V90tF4EbERc": "QG2OpeLq-CU", "9LElM-2fNe0": "XW8V_LBNdBM",
    "1kS7oZbZzCU": "JYpxa06OwKA", "O5MHZh-kqoE": "ho7ZwyK0tME", "CzjEn2xUdck": "BXuI-E8Xlvs",
    "UKdmZs_Cw6k": "3k_l6vDggko", "GB8WSzwZXlU": "j6thII1hbbM", "XEhACANTKsA": "5fpZFyuex60",
    "A7gqjcqrl9I": "d1p7aM8YQUg", "1OhRFUYkBCU": "Ed0quvT0wHs", "8mHOCuhKUSc": "KD3SxprtXuk",
    "X15ErYEqYyA": "UZ4lPoac14c",
}
MAX_PAGES_CHAINE_BA = 400        # au plus 20 000 vidéos lues par chaîne
MARGE_CHRONOLOGIE_JOURS = 60
ANNEE_ENTRE_PARENTHESES = re.compile(r"\((19[2-9]\d|20[0-4]\d)\)")


def videos_des_chaines_ba(cle):
    """Vidéos des chaînes de bandes-annonces : [(id, titre)]. Une erreur arrête
    la lecture de la chaîne sans bloquer le robot (on garde ce qui a été lu)."""
    videos = []
    for source in CHAINES_BA:
        lues = 0
        try:
            reponse = appel_api("channels", {"part": "contentDetails", "forHandle": source["handle"]},
                                cle, fatal=False)
            items = reponse.get("items") or []
            if not items:
                print(f"{source['nom']} : chaîne introuvable, ignorée.")
                continue
            playlist = items[0]["contentDetails"]["relatedPlaylists"]["uploads"]
            page = None
            for _ in range(MAX_PAGES_CHAINE_BA):
                parametres = {"part": "snippet", "playlistId": playlist, "maxResults": 50}
                if page:
                    parametres["pageToken"] = page
                r = appel_api("playlistItems", parametres, cle, fatal=False)
                for item in r.get("items", []):
                    sn = item.get("snippet", {})
                    vid = sn.get("resourceId", {}).get("videoId")
                    if vid:
                        videos.append((vid, html.unescape(sn.get("title", ""))))
                        lues += 1
                page = r.get("nextPageToken")
                if not page:
                    break
        except (RuntimeError, KeyError, IndexError) as erreur:
            print(f"{source['nom']} : lecture arrêtée en route ({str(erreur)[:150]}).")
        print(f"{source['nom']} : {lues} vidéos lues.")
    return videos


def titres_possibles_ba(partie):
    """Les morceaux d'un titre de bande-annonce qui peuvent être le nom du film,
    entourés seulement de mots comme « bande annonce », « VF » ou une année."""
    mots = normalise(partie).split()
    autour = [m in MOTS_AUTOUR_BA or bool(re.fullmatch(r"(19|20)\d\d", m)) for m in mots]
    cles = set()
    for debut in range(len(mots)):
        if not all(autour[:debut]):
            break
        for fin in range(len(mots), debut, -1):
            if not all(autour[fin:]):
                break
            cles.add(" ".join(mots[debut:fin]))
    return cles


def double_verification(film, texte_film, annee_film, titre_ba, video):
    """Renvoie (verdict, détail) : « ok » (les deux vérifications réussies),
    « une_seule » (à vérifier à la main) ou « refus » (autre film)."""
    # 1. Même époque.
    publie = (video.get("snippet", {}).get("publishedAt") or "")[:10]
    try:
        retard = (date.fromisoformat(publie) - date.fromisoformat(film["date"][:10])).days
    except ValueError:
        return "refus", "date inconnue"
    if retard > MARGE_CHRONOLOGIE_JOURS:
        return "refus", f"bande-annonce publiée en {publie[:4]}, après le film (mis en ligne en {film['date'][:4]})"
    mots_titre = set(normalise(film["titre"]).split())
    annees_film, noms_film = preuves(texte_film, mots_titre)
    if annee_film:   # « © 2026 » dans la description n'est pas l'année du film
        annees_film = {a for a in annees_film if int(a) < annee_film}
    if film.get("annee"):
        annees_film.add(str(film["annee"]))
    m = ANNEE_ENTRE_PARENTHESES.search(titre_ba)
    if annees_film and m and not any(abs(int(a) - int(m.group(1))) <= 1 for a in annees_film):
        return "refus", f"film {min(annees_film)} / bande-annonce {m.group(1)}"
    # 2. Même film.
    snippet = video.get("snippet", {})
    _, noms_ba = preuves(snippet.get("title", "") + "\n" + snippet.get("description", ""), mots_titre)
    communs = sorted(noms_film & noms_ba)
    if communs:
        return "ok", ", ".join(communs[:2])
    # Les deux citent des acteurs, mais aucun en commun : ce sont deux films
    # différents (ex. « Trahison d'État » avec Michael Dudikoff, et celui de 2018
    # avec Ben Kingsley).
    if noms_film and noms_ba:
        return "refus", (f"aucun acteur en commun : film {sorted(noms_film)[0].title()}"
                         f" / bande-annonce {sorted(noms_ba)[0].title()}")
    # Sans nom en commun : un titre d'au moins 3 mots ET la même année (à 1 an
    # près) suffisent. Deux films différents avec un titre long et la même année,
    # c'est très rare. Un titre court (« Retribution », « The Boy ») demande un nom.
    annees_ba, _ = preuves(snippet.get("title", "") + "\n" + snippet.get("description", ""), mots_titre)
    if len(normalise(film["titre"]).split()) >= MOTS_TITRE_LONG:
        proches = sorted(a for a in annees_film for b in annees_ba if abs(int(a) - int(b)) <= 1)
        if proches:
            return "ok", f"titre long et même année {proches[0]}"
    return "une_seule", "même époque, mais aucun nom en commun"


def bandes_annonces_des_chaines(films, memoire, cle, exclus, texte_et_annee, valides, aujourd_hui):
    """Ajoute à la mémoire les bandes-annonces des chaînes officielles qui
    passent la double vérification. Renvoie (ajoutées, à vérifier, {id: pour enfants})."""
    index = {}
    for f in films.values():
        r = memoire.get(f["id"])
        if (r and r.get("id")) or f["id"] in DOCUMENTAIRES or "Documentaire" in f.get("genres", []):
            continue
        cle_titre = normalise(f["titre"])
        if len(cle_titre) >= 2:
            index.setdefault(cle_titre, []).append(f)
    videos = videos_des_chaines_ba(cle)
    candidats = {}   # id du film -> [(id vidéo, titre, langue)]
    for vid, titre in videos:
        if vid in exclus or not MOTS_BA.search(titre) or MOTS_BA_REFUSES.search(titre):
            continue
        langue = langue_du_titre(titre)
        if langue is None:
            continue
        # Le titre du film est ce qui précède « (2023) » : « TOW : LE PRIX À PAYER »
        # n'est pas « Le Prix à Payer », ni « PINOCCHIO : DÉCHAÎNÉ » « Pinocchio ».
        m = ANNEE_ENTRE_PARENTHESES.search(titre)
        partie = titre[:m.start()] if m else titre
        for cle_titre in titres_possibles_ba(partie):
            for film in index.get(cle_titre, []):
                if vid != film["id"] and titre_correspond(film["titre"], partie):
                    candidats.setdefault(film["id"], []).append((vid, titre, langue))
    ajoutees, a_verifier, refusees, pour_enfants = [], [], 0, {}
    if not candidats:
        return ajoutees, a_verifier, pour_enfants
    try:
        lisibles = bandes_annonces_lisibles([c[0] for l in candidats.values() for c in l], cle, exclus)
    except RuntimeError as erreur:
        print(f"Bandes-annonces des chaînes : vérification impossible aujourd'hui ({erreur}).")
        return ajoutees, a_verifier, pour_enfants
    for fid, liste in candidats.items():
        film = films[fid]
        texte_film, annee_film = texte_et_annee(film)
        gardees = []
        for vid, titre, langue in liste:
            video = lisibles.get(vid)
            if video is None or (langue == "VF" and langue_pas_francaise(video)):
                continue
            verdict, detail = double_verification(film, texte_film, annee_film, titre, video)
            if vid in valides and verdict != "refus":
                verdict, detail = "ok", "vérifiée à la main"
            if verdict == "ok":
                teaser = "teaser" in normalise(titre).split()
                gardees.append(((0 if langue == "VF" else 1, teaser), vid, titre, langue, detail,
                                bool(video.get("status", {}).get("madeForKids", False))))
            elif verdict == "une_seule":
                a_verifier.append(f"{film['titre']} → {titre} (id : {vid})")
            else:
                refusees += 1
                if len(EXEMPLES_REFUSES) < 10:
                    EXEMPLES_REFUSES.append(f"{film['titre']} → {titre} ({detail})")
        if gardees:
            _, vid, titre, langue, detail, enfants = min(gardees)
            pour_enfants[vid] = enfants
            memoire[fid] = {"id": vid, "langue": langue, "titre": film["titre"],
                            "date": aujourd_hui.isoformat(), "regle": REGLE_BA, "source": "FilmsActu"}
            ajoutees.append(f"{film['titre']} → {titre} [{langue} · {detail}] (id : {vid})")
    STATS_BA["chaines_refusees"] = refusees
    return ajoutees, a_verifier, pour_enfants


def bandes_annonces(films, ancien_catalogue, cle, exclus, textes_films, valides=frozenset(),
                    lire_chaines=False):
    """Ajoute « bande_annonce » aux films et renvoie la mémoire des recherches.
    textes_films : {id du film: titre + description complète sur YouTube}.
    Règle 7 : une bande-annonce n'est choisie qu'avec une preuve (même acteur
    ou même année que le film), sauf si elle figure dans valides.txt."""
    aujourd_hui = datetime.now(timezone.utc).date()
    titres_valides = {normalise(v) for v in valides}

    def texte_et_annee(film):
        texte = textes_films.get(film["id"]) or (film["titre_youtube"] + "\n" + film["description"])
        if film.get("annee"):   # année de sortie trouvée par le robot : une preuve de plus
            texte += f"\n({film['annee']})"
        annee = int(film["date"][:4]) if str(film.get("date", ""))[:4].isdigit() else None
        return texte, annee

    def est_valide(film, id_ba):
        return id_ba in valides or normalise(film["titre"]) in titres_valides
    memoire = {fid: r for fid, r in ancien_catalogue.get("recherches_bandes_annonces", {}).items()
               if fid in films and r.get("regle") == REGLE_BA}
    # Titre corrigé depuis la dernière recherche (phrase d'accroche) : la
    # bande-annonce trouvée avec l'ancien titre ne compte plus.
    for fid in list(memoire):
        if films[fid].get("titre_accroche") and memoire[fid].get("titre") != films[fid]["titre"]:
            del memoire[fid]

    # 1. Revérifier les bandes-annonces déjà trouvées, et celles retirées autrefois
    #    (« retiree ») : une règle assouplie peut les faire revenir.
    for fid, id_ba in RETIREES_4_DECEMBRE.items():
        r = memoire.get(fid)
        if r and not r.get("id") and "retiree" not in r and not r.get("revue_4_decembre"):
            r["retiree"] = id_ba
            r["revue_4_decembre"] = True   # une seule fois : ensuite « retiree » suffit
    deja = {fid: r["id"] for fid, r in memoire.items() if r.get("id")}
    retirees = {fid: r["retiree"] for fid, r in memoire.items() if not r.get("id") and r.get("retiree")}
    pour_enfants = {}  # id de bande-annonce -> statut « conçu pour les enfants »
    revenues = []
    try:
        encore_bonnes = bandes_annonces_lisibles(list(deja.values()) + list(retirees.values()), cle, exclus)
        for id_ba, video in encore_bonnes.items():
            pour_enfants[id_ba] = bool(video.get("status", {}).get("madeForKids", False))

        def verifier(fid, id_ba):
            """Renvoie (verdict, détail, titre de la bande-annonce)."""
            film = films[fid]
            video = encore_bonnes[id_ba]
            titre_ba = html.unescape(video.get("snippet", {}).get("title", ""))
            if est_valide(film, id_ba):
                return "ok", "vérifiée à la main", titre_ba
            texte_film, annee_film = texte_et_annee(film)
            verdict, detail = double_verification(film, texte_film, annee_film, titre_ba, video)
            return verdict, detail, titre_ba

        for fid, id_ba in deja.items():
            if id_ba not in encore_bonnes:
                del memoire[fid]  # supprimée ou bloquée : on cherchera une autre
                continue
            # Chaque bande-annonce doit réussir la double vérification (même
            # époque ET même film), sauf si elle a été vérifiée à la main
            # (valides.txt). Sinon on la retire, en retenant son id.
            verdict, detail, titre_ba = verifier(fid, id_ba)
            if verdict != "ok":
                STATS_BA["retirees"].append(f"{films[fid]['titre']} → {titre_ba} ({detail}) (id : {id_ba})")
                memoire[fid] = {"id": None, "titre": films[fid]["titre"], "date": aujourd_hui.isoformat(),
                                "regle": REGLE_BA, "retiree": id_ba,
                                "langue_retiree": memoire[fid].get("langue") or "VF"}
        for fid, id_ba in retirees.items():
            r = memoire[fid]
            if id_ba not in encore_bonnes:
                r.pop("retiree", None)   # supprimée, bloquée ou mise dans exclus.txt
                r.pop("langue_retiree", None)
                continue
            verdict, detail, titre_ba = verifier(fid, id_ba)
            if verdict == "ok":
                langue = r.get("langue_retiree") or langue_du_titre(titre_ba) or "VF"
                memoire[fid] = {"id": id_ba, "langue": langue, "titre": films[fid]["titre"],
                                "date": aujourd_hui.isoformat(), "regle": REGLE_BA}
                revenues.append(f"{films[fid]['titre']} → {titre_ba} [{langue} · {detail}] (id : {id_ba})")
    except RuntimeError as erreur:
        print(f"Vérification des bandes-annonces impossible aujourd'hui : {erreur}")

    # 1 bis. Les chaînes officielles de bandes-annonces (FilmsActu), sans recherche,
    #    avant les recherches : un film trouvé ici n'utilise pas de recherche.
    ajoutees_chaines, a_verifier_chaines = [], []
    if lire_chaines:
        ajoutees_chaines, a_verifier_chaines, enfants = bandes_annonces_des_chaines(
            films, memoire, cle, exclus, texte_et_annee, valides, aujourd_hui)
        pour_enfants.update(enfants)

    # 2. Chercher pour les films jamais cherchés (ou sans résultat depuis longtemps).
    def a_chercher(fid):
        r = memoire.get(fid)
        if r is None:
            return True
        if r.get("id"):
            return False
        try:
            return (aujourd_hui - date.fromisoformat(r.get("date", ""))).days >= REESSAI_JOURS
        except ValueError:
            return True

    # Inutile de chercher (et de dépenser du quota) pour un film dont la
    # description ne donne ni acteur ni année : on ne pourrait rien prouver.
    file_attente = []
    # Les films les plus vus d'abord : ce sont ceux qu'on voit le plus dans l'appli,
    # et les plus connus ont plus souvent une bande-annonce sur YouTube.
    for f in sorted(films.values(), key=lambda f: (f.get("vues") or 0, f["date"]), reverse=True):
        if f["id"] in DOCUMENTAIRES or not a_chercher(f["id"]):
            continue
        texte_film, annee_film = texte_et_annee(f)
        # La double vérification demande un nom (acteur, réalisateur) dans la
        # description du film : sans nom, une recherche ne servirait à rien.
        if preuves(texte_film, set(normalise(f["titre"]).split()))[1] or normalise(f["titre"]) in titres_valides:
            file_attente.append(f)
        else:
            STATS_BA["sans_indice"] += 1
    candidats = {}
    for film in file_attente[:MAX_RECHERCHES]:
        try:
            candidats[film["id"]] = chercher_bande_annonce(film, cle, exclus)
        except RuntimeError as erreur:
            print(f"Recherche de bandes-annonces arrêtée (quota du jour ?) : {erreur}")
            break

    # 3. Parmi les candidates lisibles en France et en français, refuser celles
    #    d'une autre année, puis choisir dans cet ordre : VF avec preuve,
    #    VF sans preuve, VOSTFR avec preuve, VOSTFR sans preuve.
    trouvees = []
    try:
        lisibles = bandes_annonces_lisibles(
            [c[0] for liste in candidats.values() for c in liste], cle, exclus)
        for id_ba, video in lisibles.items():
            pour_enfants[id_ba] = bool(video.get("status", {}).get("madeForKids", False))
        for fid, liste in candidats.items():
            film = films[fid]
            texte_film, annee_film = texte_et_annee(film)
            gardees = []
            for id_ba, titre_ba, langue in liste:
                video = lisibles.get(id_ba)
                if video is None:
                    continue
                # Une VF annoncée doit avoir un son en français. Une VOSTFR a
                # forcément un son dans une autre langue : on ne vérifie pas.
                if langue == "VF" and langue_pas_francaise(video):
                    STATS_BA["autre_langue"] += 1
                    continue
                # Double vérification (même époque ET même film), comme pour FilmsActu.
                titre_video = html.unescape(video.get("snippet", {}).get("title", "")) or titre_ba
                verdict, detail = double_verification(film, texte_film, annee_film, titre_video, video)
                if verdict == "refus":
                    STATS_BA["conflit"] += 1
                    if len(EXEMPLES_REFUSES) < 10:
                        EXEMPLES_REFUSES.append(f"{film['titre']} → {titre_ba} ({detail})")
                    continue
                if verdict != "ok":
                    if not est_valide(film, id_ba):
                        STATS_BA["sans_preuve"] += 1  # une seule vérification réussie
                        continue
                    detail = "vérifiée à la main"
                rang = (0 if langue == "VF" else 1, 0)
                gardees.append((rang, id_ba, titre_ba, langue, detail or "vérifiée à la main"))
            choix, langue_choisie = None, None
            if gardees:
                rang, choix, titre_ba, langue_choisie, detail = min(gardees)
                STATS_BA["avec_preuve"] += 1
                trouvees.append(f"{film['titre']} → {titre_ba} [{langue_choisie} · {detail}] "
                                f"(id : {choix})")
            memoire[fid] = {"id": choix, "langue": langue_choisie, "titre": film["titre"],
                            "date": aujourd_hui.isoformat(), "regle": REGLE_BA}
    except RuntimeError as erreur:
        print(f"Vérification des nouvelles bandes-annonces impossible : {erreur}")

    # 4. Inscrire la bande-annonce dans la fiche de chaque film.
    for fid, film in films.items():
        r = memoire.get(fid)
        if r and r.get("id"):
            film["bande_annonce"] = r["id"]
            film["bande_annonce_langue"] = r.get("langue") or "VF"  # « VF » ou « VOSTFR »
            film["bande_annonce_pour_enfants"] = pour_enfants.get(r["id"], False)
    avec = sum(1 for r in memoire.values() if r.get("id"))
    vostfr = sum(1 for r in memoire.values() if r.get("id") and r.get("langue") == "VOSTFR")
    reste = len(file_attente) - len(candidats)
    print(f"Bandes-annonces : {len(candidats)} recherches aujourd'hui, "
          f"{avec} films en ont une (dont {vostfr} en VOSTFR), {reste} films restent à chercher.")
    print(f"Refusées : {STATS_BA['pas_francais']} ni VF ni VOSTFR, {STATS_BA['autre_langue']} "
          f"« VF » mais son dans une autre langue, {STATS_BA['conflit']} d'une autre année, "
          f"{STATS_BA['sans_preuve']} n'ont réussi qu'une des deux vérifications.")
    print(f"Choisies aujourd'hui : {STATS_BA['avec_preuve']} (double vérification réussie). "
          f"Films non cherchés faute de nom d'acteur dans la description : {STATS_BA['sans_indice']}.")
    if STATS_BA["retirees"]:
        print(f"Retirées car la double vérification a échoué : {len(STATS_BA['retirees'])}."
              " Pour en garder une, ajouter son id dans valides.txt, seulement si c'est sûr :")
        for ligne in STATS_BA["retirees"][:60]:
            print("  ✗ " + ligne)
    if revenues:
        print(f"Revenues (elles réussissent maintenant la double vérification) : {len(revenues)}")
        for ligne in revenues:
            print("  ✓ " + ligne)
    if lire_chaines:
        print(f"Chaînes de bandes-annonces (FilmsActu) : {len(ajoutees_chaines)} ajoutées aujourd'hui "
              f"(double vérification réussie), {len(a_verifier_chaines)} à vérifier à la main, "
              f"{STATS_BA.get('chaines_refusees', 0)} refusées (autre film du même nom).")
        for ligne in ajoutees_chaines:
            print("  ✓ " + ligne)
        if a_verifier_chaines:
            print("À vérifier à la main (une seule vérification réussie). Pour en accepter une,"
                  " ajouter son id dans valides.txt, seulement si c'est sûr :")
            for ligne in a_verifier_chaines[:60]:
                print("  ? " + ligne)
    if trouvees:
        print("Nouvelles bandes-annonces (pour en bloquer une, ajouter son id dans exclus.txt) :")
        for ligne in trouvees:
            print("  ✓ " + ligne)
    if EXEMPLES_REFUSES:
        print("Exemples refusés (même titre, mais un autre film : autre année ou bande-annonce plus récente que le film) :")
        for ligne in EXEMPLES_REFUSES:
            print("  ✗ " + ligne)
    return memoire


# --- Classiques du domaine public (Wikimedia Commons) -----------------------

COMMONS_API = "https://commons.wikimedia.org/w/api.php"
# Wikimedia demande que chaque robot se présente avec un nom et un contact.
USER_AGENT = "EcranLibreBot/1.0 (https://github.com/whitelion206-sudo/ecran-libre-catalogue)"


def sans_html(texte):
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", texte or "")).strip()


def infos_commons(fichiers):
    """Demande à Commons les adresses, la durée, l'image et la licence de chaque fichier."""
    infos = {}
    for debut in range(0, len(fichiers), 50):
        paquet = fichiers[debut:debut + 50]
        parametres = {
            "action": "query",
            "format": "json",
            "formatversion": "2",
            "prop": "videoinfo",
            "viprop": "url|size|mime|derivatives|extmetadata",
            "viurlwidth": "640",
            "titles": "|".join("File:" + f for f in paquet),
        }
        requete = urllib.request.Request(
            COMMONS_API + "?" + urllib.parse.urlencode(parametres),
            headers={"User-Agent": USER_AGENT},
        )
        with urllib.request.urlopen(requete, timeout=60) as reponse:
            donnees = json.load(reponse)
        requete_q = donnees.get("query", {})
        # Commons peut réécrire un nom (ex. « _ » en espace) : on garde la correspondance.
        renomme = {n["to"]: n["from"] for n in requete_q.get("normalized", [])}
        for page in requete_q.get("pages", []):
            nom = renomme.get(page["title"], page["title"])
            nom = nom[len("File:"):] if nom.startswith("File:") else nom
            if page.get("missing") or not page.get("videoinfo"):
                print(f"Classique introuvable sur Commons : {nom}")
                continue
            infos[nom.replace("_", " ")] = page["videoinfo"][0]
    return infos


def choisir_video(info):
    """Choisit une version légère pour le téléphone (environ 480p), et une de secours."""
    versions = []
    for d in info.get("derivatives", []):
        # Seules les versions réencodées par Commons (« /transcoded/ ») sont légères.
        if "webm" not in d.get("type", "") or "/transcoded/" not in d.get("src", ""):
            continue
        versions.append((int(d.get("height") or 0), "vp9" in d.get("type", ""), d["src"]))
    if not versions:
        return info.get("url", ""), info.get("url", "")
    moyennes = [v for v in versions if 300 <= v[0] <= 480]
    principale = max(moyennes or versions, key=lambda v: (v[1], v[0]))
    secours = [v for v in versions if not v[1]] or versions
    return principale[2], min(secours, key=lambda v: v[0])[2]


def fiche_classique(entree, info):
    meta = info.get("extmetadata", {})
    video, video_secours = choisir_video(info)
    duree = info.get("duration")
    return {
        "id": "commons:" + entree["fichier"],
        "titre": entree["titre"],
        "annee": entree.get("annee"),
        "realisation": entree.get("realisation", ""),
        "genre": entree.get("genre", ""),
        "genres": [entree["genre"]] if entree.get("genre") else [],
        "description": entree.get("description", ""),
        "texte_a_l_ecran": entree.get("texte_a_l_ecran", ""),
        "duree_minutes": max(1, round(duree / 60)) if duree else None,
        "video": video,
        "video_secours": video_secours,
        "miniature": info.get("thumburl", ""),
        "licence": sans_html(meta.get("LicenseShortName", {}).get("value", "")),
        "credit": sans_html(meta.get("Artist", {}).get("value", "")),
        "page_source": info.get("descriptionurl", ""),
        "source": "Wikimedia Commons",
    }


def classiques(ancien_catalogue):
    """Construit la liste des classiques. En cas de panne de Commons, garde l'ancienne liste."""
    if not os.path.exists(FICHIER_CLASSIQUES):
        return []
    with open(FICHIER_CLASSIQUES, encoding="utf-8") as f:
        entrees = json.load(f)
    try:
        infos = infos_commons([e["fichier"] for e in entrees])
    except Exception as erreur:  # Commons en panne : on ne casse pas le catalogue YouTube
        print(f"Commons indisponible ({erreur}) : je garde les classiques d'hier.")
        return ancien_catalogue.get("classiques", [])
    liste = []
    for entree in entrees:
        info = infos.get(entree["fichier"].replace("_", " "))
        if info:
            liste.append(fiche_classique(entree, info))
    print(f"Classiques : {len(liste)} sur {len(entrees)} trouvés sur Commons.")
    return liste


def lire_liste(chemin):
    """Une valeur par ligne ; ce qui suit « # » est un commentaire."""
    if not os.path.exists(chemin):
        return set()
    with open(chemin, encoding="utf-8") as f:
        lignes = (ligne.split("#")[0].strip() for ligne in f)
        return {ligne for ligne in lignes if ligne}


def lire_exclus():
    return lire_liste(FICHIER_EXCLUS)


def lire_valides():
    """valides.txt : titres de films (comme dans l'appli) ou ids de
    bandes-annonces vérifiées à la main."""
    return lire_liste(FICHIER_VALIDES)


# --- Date d'arrivée dans l'appli ----------------------------------------------
#
# « date » est la date de mise en ligne sur YouTube. « ajoute_le » est le jour
# où le film est entré dans Écran Libre : c'est elle que l'appli utilise pour
# la rangée « Nouveautés ». Un vieux film d'une chaîne qu'on vient d'ajouter
# apparaît ainsi comme nouveau.
#
# Premier passage avec cette règle : les films déjà présents reçoivent leur date
# YouTube (rien ne bouge), sauf ceux des chaînes ajoutées le 20 novembre 2026,
# qui comptent comme arrivés ce soir-là.
CHAINES_AJOUTEES_LE_20_NOVEMBRE = {
    "Boxoffice | ROMANCES | Films Complets",
    "Boxoffice | 4K | Films Complets",
    "Boxoffice | Films TV",
}
SOIREE_DU_20_NOVEMBRE = "2026-11-20T19:20:00Z"


def dates_d_ajout(films, ancien, discretes=()):
    """Donne à chaque film sa date « ajoute_le ». Renvoie le nombre de films
    arrivés à ce passage. Chaîne « import_discret » qui arrive pour la première
    fois (aucun de ses films dans l'ancien catalogue) : ses vidéos gardent leur
    date YouTube, pour ne pas envahir les Nouveautés."""
    maintenant = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:00Z")
    anciens = {film.get("id"): film for film in ancien.get("films", [])}
    chaines_connues = {film.get("chaine") for film in anciens.values()}
    premiere_fois = {c for c in discretes if c not in chaines_connues} if anciens else set()
    # Même film gardé sous une autre copie (doublon) : on le retrouve par son titre.
    par_titre = {}
    for film in anciens.values():
        if film.get("ajoute_le"):
            par_titre.setdefault(normalise(film.get("titre", "")), []).append(film)
    nouveaux = 0
    for film in films.values():
        avant = anciens.get(film["id"])
        if avant is not None:
            if avant.get("ajoute_le"):
                film["ajoute_le"] = avant["ajoute_le"]
            elif avant.get("chaine") in CHAINES_AJOUTEES_LE_20_NOVEMBRE:
                film["ajoute_le"] = SOIREE_DU_20_NOVEMBRE
            else:
                film["ajoute_le"] = film.get("date") or maintenant
            continue
        meme = next((a for a in par_titre.get(normalise(film["titre"]), [])
                     if abs((a.get("duree_minutes") or 0) - film["duree_minutes"]) <= 5), None)
        if meme is not None:
            film["ajoute_le"] = meme["ajoute_le"]
            continue
        if film.get("chaine") in premiere_fois:
            film["ajoute_le"] = film.get("date") or maintenant
            continue
        film["ajoute_le"] = maintenant
        nouveaux += 1
    return nouveaux


# --- Tendances ---------------------------------------------------------------------
#
# Règles de YouTube (Developer Policies III.E.4) : interdit de calculer de nouvelles
# statistiques à partir des chiffres YouTube (ex. « vues gagnées en 7 jours ») et de
# garder un historique des statistiques. Les tendances utilisent donc le nombre de vues
# YouTube tel quel : parmi les films publiés sur YouTube depuis 7 jours (hors documentaires),
# les 20 plus vus reçoivent « tendance » (rang 1 à 20). Aucun historique n'est gardé : l'ancien fichier
# historique_vues.json est supprimé.
FICHIER_HISTORIQUE = os.path.join(DOSSIER, "historique_vues.json")
JOURS_TENDANCE = 7
TAILLE_TENDANCES = 20


def est_documentaire(film):
    """Vrai si le film a le genre « Documentaire » (les documentaires ne vont pas dans les tendances)."""
    genres = list(film.get("genres") or []) + [film.get("genre") or ""]
    return any("documentaire" in str(g).lower() for g in genres)


def tendances(films, aujourd_hui):
    """Classe les 20 films les plus vus parmi ceux publiés sur YouTube depuis 7 jours,
    documentaires exclus.
    Renvoie le nombre de films classés."""
    try:
        os.remove(FICHIER_HISTORIQUE)
    except OSError:
        pass
    for film in films.values():
        film.pop("tendance", None)
        film.pop("vues_7j", None)
    jour = datetime.strptime(aujourd_hui, "%Y-%m-%d")
    depuis = (jour - timedelta(days=JOURS_TENDANCE)).strftime("%Y-%m-%d")
    recents = [f for f in films.values()
               if isinstance(f.get("vues"), int) and f["vues"] > 0
               and f.get("date", "")[:10] >= depuis and not est_documentaire(f)]
    recents.sort(key=lambda f: (-f["vues"], f["id"]))
    for rang, film in enumerate(recents[:TAILLE_TENDANCES], 1):
        film["tendance"] = rang
    return min(len(recents), TAILLE_TENDANCES)


# --- Films similaires ---------------------------------------------------------------
#
# Pour chaque film, les 10 films les plus proches, d'après le genre et les mots du
# résumé (« shérif », « hors-la-loi »… pour un western). Rien ne vient d'un site
# extérieur : tout est calculé à partir du catalogue. Le résultat va dans un fichier à
# part, similaires.json, pour ne pas alourdir catalogue.json.

FICHIER_SIMILAIRES = os.path.join(DOSSIER, "similaires.json")
NB_SIMILAIRES = 10
SCORE_MINI_SIMILAIRE = 0.05
MOTS_VIDES = set("""
le la les un une des de du d l et en a au aux pour par sur dans avec son sa ses leur leurs qui que quoi dont ou il
elle ils elles on se s ce cet cette ces est sont etre ete va vont plus ne pas n y lui eux nous vous je tu mais donc or
ni car tout tous toute toutes tres bien aussi comme quand alors apres avant entre sans sous chez vers film films
complet complete francais francaise version integrale gratuit gratuitement regarder youtube abonnez abonne abonner
chaine video videos lien liens suivez retrouvez nos notre votre vos meme fait faire peut doit deux trois mais
""".split())


def mots_pour_similaires(texte):
    texte = unicodedata.normalize("NFKD", (texte or "").lower()).encode("ascii", "ignore").decode()
    return [m for m in re.findall(r"[a-z]{3,}", texte) if m not in MOTS_VIDES]


def base_de_saga(titre):
    """« Dark Rising : Les Gardiens » et « Dark Rising 2 » → « dark rising »."""
    t = unicodedata.normalize("NFKD", (titre or "").lower()).encode("ascii", "ignore").decode()
    t = re.split(r"\s*:\s*|\s+[-–]\s+|\s*\(|\s+\d", t)[0].strip(" .!,'")
    return t if len(t) >= 5 and len(t.split()) <= 4 else ""


def films_similaires(films):
    """Calcule les films similaires et écrit similaires.json. Renvoie le nombre de films
    qui ont au moins une suggestion."""
    import math
    ids = sorted(films)
    n = len(ids)
    if n < 2:
        with open(FICHIER_SIMILAIRES, "w", encoding="utf-8") as f:
            json.dump({}, f)
        return 0
    sacs, genres_de = {}, {}
    for fid in ids:
        film = films[fid]
        sacs[fid] = Counter(mots_pour_similaires(film.get("description")))
        genres_de[fid] = {"g:" + "".join(mots_pour_similaires(g)) for g in (film.get("genres") or []) if mots_pour_similaires(g)}
    df = Counter()
    for fid in ids:
        df.update(set(sacs[fid]) | genres_de[fid])
    plafond = 0.3 * n
    vecteurs = {}
    for fid in ids:
        v = {}
        for mot, tf in sacs[fid].items():
            if 2 <= df[mot] <= plafond:
                v[mot] = (1 + math.log(tf)) * math.log(n / df[mot])
        for g in genres_de[fid]:          # le genre compte beaucoup (comme 3 mots importants)
            v[g] = 3 * math.log(n / df[g]) if df[g] < n else 0.5
        norme = math.sqrt(sum(x * x for x in v.values())) or 1.0
        vecteurs[fid] = {k: x / norme for k, x in v.items() if x > 0}
    index = {}
    for fid, v in vecteurs.items():
        for mot, x in v.items():
            index.setdefault(mot, []).append((fid, x))
    docu = {fid: est_documentaire(films[fid]) for fid in ids}
    saga = {fid: base_de_saga(films[fid].get("titre")) for fid in ids}
    sagas = {}
    for fid, base in saga.items():
        if base:
            sagas.setdefault(base, []).append(fid)
    resultat = {}
    for fid in ids:
        scores = Counter()
        for mot, x in vecteurs[fid].items():
            for autre, y in index[mot]:
                scores[autre] += x * y
        scores.pop(fid, None)
        if saga[fid] and len(sagas[saga[fid]]) <= 12:     # même saga : proposée en premier
            for autre in sagas[saga[fid]]:
                if autre != fid:
                    scores[autre] += 0.25
        # D'abord les films qui ont au moins un genre en commun (ou de la même saga) :
        # un thriller ne propose une comédie que s'il n'y a pas assez de thrillers proches.
        mes_genres = genres_de[fid]
        def rang(e):
            autre, sc = e
            proche = (not mes_genres) or bool(mes_genres & genres_de[autre]) or (saga[fid] and saga[autre] == saga[fid])
            return (0 if proche else 1, -sc, autre)
        choix = [autre for autre, sc in sorted(scores.items(), key=rang)
                 if sc >= SCORE_MINI_SIMILAIRE and docu[autre] == docu[fid]][:NB_SIMILAIRES]
        if choix:
            resultat[fid] = choix
    with open(FICHIER_SIMILAIRES, "w", encoding="utf-8") as f:
        json.dump(resultat, f, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
    return len(resultat)


# --- « J'aime » Écran Libre ---------------------------------------------------------
#
# compter_avis.py lit les votes dans Firebase et écrit avis.json ([oui, non] par film) ;
# ici on ajoute à chaque film du catalogue son nombre de « J'aime » (avis_oui). Les
# « non » (anciens pouces baissés, ou « J'aime » retirés) ne sont plus publiés : l'appli
# n'affiche que des « J'aime ». Ce sont les avis des utilisateurs d'Écran Libre, pas des
# chiffres de YouTube (« jaime » est le nombre de j'aime YouTube, à ne pas confondre).

FICHIER_AVIS = os.path.join(DOSSIER, "avis.json")


def appliquer_avis(films):
    """Ajoute avis_oui (nombre de « J'aime » Écran Libre) aux films.
    Renvoie (films aimés, « J'aime » comptés)."""
    for film in films.values():
        film.pop("avis_oui", None)
        film.pop("avis_non", None)
    try:
        with open(FICHIER_AVIS, encoding="utf-8") as f:
            par_film = json.load(f).get("films", {})
    except (OSError, ValueError, AttributeError):
        return 0, 0
    aimes = total = 0
    for fid, compte in par_film.items():
        cible = fid
        for _ in range(5):                       # copie fusionnée -> copie gardée
            if cible in films or cible not in FUSIONNES:
                break
            cible = FUSIONNES[cible]
        film = films.get(cible)
        if not film or not isinstance(compte, list) or len(compte) != 2:
            continue
        oui = compte[0]
        oui = max(0, int(oui)) if isinstance(oui, (int, float)) else 0
        if oui == 0:
            continue
        if "avis_oui" not in film:
            aimes += 1
        film["avis_oui"] = film.get("avis_oui", 0) + oui
        total += oui
    return aimes, total


# --- Corrections à la main --------------------------------------------------------
#
# corrections.txt (à la racine du dépôt), une correction par ligne :
#     titre actuel dans l'appli => bon titre
#     titre actuel dans l'appli => bon titre | Genre1, Genre2
# Les lignes qui commencent par # sont ignorées. On peut aussi mettre
# l'identifiant YouTube du film à gauche. Majuscules et accents ne comptent pas.
FICHIER_CORRECTIONS = os.path.join(DOSSIER, "corrections.txt")


CORRIGES = set()   # films touchés par corrections.txt (pas besoin de les relister)
TITRES_CORRIGES = set()   # films dont le titre vient de corrections.txt (prioritaires lors d'une fusion de doublons)


def lire_corrections():
    corrections = []
    try:
        with open(FICHIER_CORRECTIONS, encoding="utf-8") as f:
            lignes = f.read().splitlines()
    except OSError:
        return corrections
    for ligne in lignes:
        ligne = ligne.strip()
        if not ligne or ligne.startswith("#") or "=>" not in ligne:
            continue
        gauche, droite = (x.strip() for x in ligne.split("=>", 1))
        titre, _, genres = (x.strip() for x in droite.partition("|"))
        if "+" in gauche and titre.lower().strip(" .!") in ("pas un doublon", "pas doublon"):
            a, _, b = (x.strip() for x in gauche.partition("+"))
            if a and b:
                PAS_DOUBLONS.add(frozenset((a, b)))
            continue
        if "+" not in gauche and not genres and titre.lower().strip(" .!") in ("copie à garder", "copie a garder", "garder"):
            COPIES_A_GARDER.add(gauche)
            continue
        if gauche and (titre or genres):
            corrections.append((gauche, titre, genres))
    return corrections


def appliquer_corrections(films, corrections=None):
    """Applique corrections.txt. Renvoie (nombre de films corrigés, lignes sans film).
    Les identifiants des films corrigés sont ajoutés à CORRIGES."""
    if corrections is None:
        corrections = lire_corrections()
    index = {}
    for film in films.values():
        for cle in (film["id"], normalise(film["titre"]), normalise(film.get("titre_youtube", ""))):
            if cle:
                index.setdefault(cle, []).append(film)
    corriges, sans_film = 0, []
    for gauche, titre, genres in corrections:
        cibles = index.get(gauche) or index.get(normalise(gauche)) or []
        if not cibles:
            sans_film.append(gauche)
            continue
        liste = []
        annee = None
        for g in re.split(r"[,/]", genres):
            if re.fullmatch(r"\s*(?:1[89]|20)\d\d\s*", g):   # « | 1988 » : l'année de sortie
                annee = int(g)
                continue
            g = genre_normalise(g, strict=True) if nettoie_genre(g) else None
            if g and g not in liste:
                liste.append(g)
        for film in cibles:
            CORRIGES.add(film["id"])
            if titre:
                film["titre"] = titre
                TITRES_CORRIGES.add(film["id"])
            if liste:
                film["genres"] = liste
                film["genre"] = liste[0]
            if annee:
                film["annee_corrigee"] = annee
            corriges += 1
    return corriges, sans_film


# --- Année de sortie des films ------------------------------------------------------
#
# Affichée sur la fiche du film (« 1 h 37 · 2019 »). Le robot la cherche :
#   1) dans corrections.txt (« titre => | 1988 ») ;
#   2) dans le nom du film sur YouTube : « Risen (2021) », « Killer Kid 1967 » ;
#   3) dans une ligne de la description : « Année : 2015 », « Date de sortie : … 2015 » ;
#   4) sinon sur Wikidata : avec le réalisateur et les acteurs de la description
#      (comme pour les vrais titres), puis avec le titre exact du film. Dans les
#      deux cas, la durée doit correspondre (à 10 min près pour le titre).
# Pas d'année sûre : rien n'est affiché. Les réponses de Wikidata sont gardées
# dans annees.json, pour ne pas redemander chaque fois.

FICHIER_ANNEES = os.path.join(DOSSIER, "annees.json")
MAX_DEMANDES_ANNEES = 80      # films demandés à Wikidata par passage
REESSAI_ANNEE_JOURS = 60      # film non trouvé : on redemande après 60 jours
REGLE_ANNEES = 1              # changer ce numéro fait tout redemander à Wikidata
STATS_ANNEES = {"corrections": 0, "titre": 0, "description": 0, "wikidata": 0,
                "deja_connues": 0, "pas_trouvees": 0, "sans_equipe": 0, "sans_reponse": 0}

ANNEE_DESCRIPTION = re.compile(
    r"(?:^|\n)[^\w\n]*(?:ann[ée]e(?:\s+de\s+(?:sortie|production|r[ée]alisation))?|"
    r"date\s+de\s+sortie|sortie(?:\s+(?:en\s+salles?|au\s+cin[ée]ma|cin[ée]ma))?|sorti\s+en)"
    r"\s*:?[^\n]{0,30}?\b((?:19|20)\d\d)\b"
    r"|titre\s+original\s*:[^\n]*?\(\s*((?:19|20)\d\d)\s*\)",
    flags=re.IGNORECASE,
)
# « The Musketeer (2001) » : une ligne seule avec le titre original et l'année
# (chaînes Ciné Western, Ciné Classics, Ciné Movies…).
LIGNE_TITRE_ANNEE = re.compile(r"^[^\S\n]*([^\n()]{2,80}?)\s*\(\s*((?:19|20)\d\d)\s*\)[^\S\n]*$",
                               flags=re.MULTILINE)


WIKIDATA_API = "https://www.wikidata.org/w/api.php"
TOLERANCE_DUREE_TITRE = 10    # recherche par titre : durée à 10 min près
# Ce qui compte comme un film sur Wikidata (« nature de l'élément »).
CLASSES_FILM = {
    "Q11424",     # film
    "Q24869",     # long métrage
    "Q506240",    # téléfilm
    "Q202866",    # film d'animation
    "Q29168811",  # long métrage d'animation
    "Q20650540",  # film d'animation japonais
    "Q226730",    # film muet
    "Q229390",    # film en 3D
}
UNITES_MINUTES = {"Q7727": 1, "Q11574": 1 / 60, "Q25235": 60}   # minute, seconde, heure


def appel_api_wikidata(parametres):
    requete = urllib.request.Request(
        WIKIDATA_API + "?" + urllib.parse.urlencode({**parametres, "format": "json"}),
        headers={"User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(requete, timeout=30) as reponse:
        return json.load(reponse)


def valeurs_wikidata(entite, propriete):
    return [c.get("mainsnak", {}).get("datavalue", {}).get("value")
            for c in entite.get("claims", {}).get(propriete, [])
            if c.get("mainsnak", {}).get("datavalue")]


def annee_par_le_titre(titre, duree, limite):
    """Cherche sur Wikidata un film qui porte exactement ce titre et qui a la
    même durée (à 10 min près). Renvoie son année de sortie, ou None (rien
    trouvé, durée inconnue, ou plusieurs films possibles d'années différentes)."""
    if not duree:
        return None
    cible = normalise(titre)
    resultats = appel_api_wikidata({"action": "wbsearchentities", "search": titre, "language": "fr",
                                    "uselang": "fr", "type": "item", "limit": 10}).get("search", [])
    ids = [r["id"] for r in resultats
           if cible in (normalise(r.get("label", "")), normalise(r.get("match", {}).get("text", "")))]
    if not ids:
        return None
    time.sleep(0.5)
    entites = appel_api_wikidata({"action": "wbgetentities", "ids": "|".join(ids[:10]),
                                  "props": "claims"}).get("entities", {})
    annees = set()
    for entite in entites.values():
        classes = {(v or {}).get("id") for v in valeurs_wikidata(entite, "P31")}
        if not classes & CLASSES_FILM:
            continue
        durees = []
        for v in valeurs_wikidata(entite, "P2047"):
            unite = str(v.get("unit", "")).rsplit("/", 1)[-1]
            try:
                durees.append(float(v.get("amount", "")) * UNITES_MINUTES[unite])
            except (KeyError, ValueError):
                pass
        if not any(abs(d - duree) <= TOLERANCE_DUREE_TITRE for d in durees):
            continue
        sorties = [int(v["time"][1:5]) for v in valeurs_wikidata(entite, "P577")
                   if isinstance(v, dict) and str(v.get("time", ""))[1:5].isdigit()]
        sorties = [a for a in sorties if 1900 <= a <= limite]
        if sorties:
            annees.add(min(sorties))
    return annees.pop() if len(annees) == 1 else None


def annee_plausible(annee, film):
    """Un film ne peut pas sortir après sa mise en ligne sur YouTube."""
    if not annee:
        return False
    date_yt = str(film.get("date", ""))[:4]
    limite = int(date_yt) if date_yt.isdigit() else datetime.now(timezone.utc).year
    return 1900 <= annee <= limite


def annee_dans_le_titre(titre_youtube, titre_film):
    """« Risen (2021) | Film complet » -> 2021. Seulement dans le nom du film,
    avant « Film complet » ou « | » (« Film d'action complet 2024 » est la date
    de mise en ligne), et jamais une année qui fait partie du nom (« 1917 »)."""
    nom = re.split(r"\s*\|\s*", FIN_DE_TITRE.split(titre_youtube or "")[0])[0]
    dans_le_nom = set(normalise(titre_film).split())
    annees = {int(a) for a in re.findall(r"(?<![\d,])\b((?:19|20)\d\d)\b", nom)
              if a not in dans_le_nom}
    return annees.pop() if len(annees) == 1 else None


def annee_dans_la_description(texte):
    m = ANNEE_DESCRIPTION.search(texte or "")
    if m:
        return int(m.group(1) or m.group(2))
    # La 1re ligne est le titre YouTube : on ne la compte pas ici.
    lignes = [m for m in LIGNE_TITRE_ANNEE.finditer((texte or "").split("\n", 1)[-1])
              if len(m.group(1).split()) <= 12]
    annees = {int(m.group(2)) for m in lignes}
    return annees.pop() if len(annees) == 1 else None


def annees_de_sortie(films, textes_films, ancienne):
    """Ajoute « annee » aux films. Renvoie la mémoire des demandes à Wikidata."""
    aujourd_hui = datetime.now(timezone.utc).date()
    memoire = {}
    deja_demande = {}
    demandes = pannes = 0
    for fid, film in films.items():
        corrigee = film.pop("annee_corrigee", None)
        film.pop("annee", None)
        if corrigee:
            film["annee"] = corrigee
            STATS_ANNEES["corrections"] += 1
            continue
        if fid in DOCUMENTAIRES:
            continue
        texte = textes_films.get(fid, "")
        annee = annee_dans_le_titre(film.get("titre_youtube", ""), film["titre"])
        source = "titre"
        if not annee_plausible(annee, film):
            annee, source = annee_dans_la_description(texte), "description"
        if annee_plausible(annee, film):
            film["annee"] = annee
            STATS_ANNEES[source] += 1
            continue
        r = ancienne.get(fid)
        if r is not None and r.get("regle") != REGLE_ANNEES:
            r = None
        if r is not None:
            memoire[fid] = r
        a_demander = r is None
        if r and not r.get("annee"):
            try:
                a_demander = (aujourd_hui - date.fromisoformat(r.get("date", ""))).days \
                    >= REESSAI_ANNEE_JOURS
            except ValueError:
                a_demander = True
        if a_demander and pannes < 3 and demandes < MAX_DEMANDES_ANNEES:
            realisateurs, acteurs = equipe_du_film(texte)
            duree = film.get("duree_minutes")
            limite = int(str(film.get("date", ""))[:4] or 0) if str(film.get("date", ""))[:4].isdigit() \
                else aujourd_hui.year
            cle = (tuple(realisateurs), tuple(acteurs), normalise(film["titre"]), duree)
            if cle in deja_demande:
                annee = deja_demande[cle]
            else:
                try:
                    demandes += 1
                    annee = None
                    if acteurs:
                        annee = (chercher_film(realisateurs, acteurs, duree) or {}).get("annee")
                        time.sleep(1)  # Wikidata demande de ne pas aller trop vite
                    if not annee and not est_une_accroche(film["titre"]):
                        annee = annee_par_le_titre(film["titre"], duree, limite)
                        time.sleep(0.5)
                except Exception as erreur:
                    pannes += 1
                    STATS_ANNEES["sans_reponse"] += 1
                    if pannes >= 3:
                        print(f"Wikidata indisponible ({erreur}) : années remises au prochain passage.")
                    time.sleep(5)
                    continue
                deja_demande[cle] = annee
                if not acteurs:
                    STATS_ANNEES["sans_equipe"] += 1
            if not annee_plausible(annee, film):
                annee = None
            r = memoire[fid] = {"annee": annee, "date": aujourd_hui.isoformat(), "regle": REGLE_ANNEES}
            STATS_ANNEES["wikidata" if annee else "pas_trouvees"] += 1
        elif r and r.get("annee"):
            STATS_ANNEES["deja_connues"] += 1
        if r and annee_plausible(r.get("annee"), film):
            film["annee"] = r["annee"]
    return memoire


def lire_annees():
    try:
        with open(FICHIER_ANNEES, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def ecrire_annees(memoire):
    lignes = [f"{json.dumps(fid)}:{json.dumps(memoire[fid], ensure_ascii=False, separators=(',', ':'))}"
              for fid in sorted(memoire)]
    with open(FICHIER_ANNEES, "w", encoding="utf-8") as f:
        f.write("{\n" + ",\n".join(lignes) + "\n}\n")


# --- Liste des titres à corriger ---------------------------------------------------
#
# a_corriger.txt : les films dont le titre est encore une phrase d'accroche (le
# robot n'a pas trouvé le vrai titre), déjà au format de corrections.txt. Il suffit
# de copier la ligne dans corrections.txt et d'écrire le vrai titre après « => ».
FICHIER_A_CORRIGER = os.path.join(DOSSIER, "a_corriger.txt")


# Doublons possibles : deux films de titres différents, de même durée (2 minutes
# d'écart au plus), dont les résumés citent le même personnage rare (« Jack Barnes »,
# « Paul Weaver »…). Ce n'est pas assez sûr pour les fusionner tout seul (« Gao Feng »
# ou « Blanche Neige » peuvent être dans deux films différents) : le robot les liste
# dans a_corriger.txt pour qu'on tranche une fois.
NOM_DANS_RESUME = re.compile(r"\b([A-ZÀ-ÖØ-Þ][a-zà-öø-ÿ'’\-]+)\s([A-ZÀ-ÖØ-Þ][a-zà-öø-ÿ'’\-]+)\b")
NOMS_PAS_PERSONNAGES = {"new york", "los angeles", "las vegas", "san francisco", "hong kong", "far west",
                        "père noël", "nouvel an", "saint valentin", "seconde guerre", "première guerre",
                        "royaume uni", "grande bretagne", "moyen âge", "nouvelle orléans", "wall street",
                        "maison blanche", "silicon valley", "etats unis", "états unis", "union soviétique",
                        "film complet", "films complets", "tai chi", "kung fu", "san andreas", "big one"}


def noms_du_resume(texte):
    """« Jack Barnes », « Paul Weaver » : deux mots à majuscule qui ne commencent pas une phrase."""
    noms = set()
    texte = texte or ""
    for m in NOM_DANS_RESUME.finditer(texte):
        avant = texte[:m.start()].rstrip()
        if not avant or avant[-1] in ".!?:«\"–—(":
            continue
        if m.group(0).lower() not in NOMS_PAS_PERSONNAGES:
            noms.add(m.group(0))
    return noms


def doublons_possibles(films):
    candidats = [f for f in films.values()
                 if not f["chaine"].startswith("ARTE") and f["id"] not in DOCUMENTAIRES
                 and not est_documentaire(f) and not partie_ou_episode(f["titre"])]
    noms = {f["id"]: noms_du_resume(f.get("description")) for f in candidats}
    frequence = Counter(n for v in noms.values() for n in v)
    par_duree = {}
    for f in candidats:
        par_duree.setdefault(f["duree_minutes"], []).append(f)
    paires = []
    for a in candidats:
        for d in range(a["duree_minutes"] - 2, a["duree_minutes"] + 3):
            for b in par_duree.get(d, []):
                if b["id"] <= a["id"] or normalise(a["titre"]) == normalise(b["titre"]):
                    continue
                if frozenset((a["id"], b["id"])) in PAS_DOUBLONS:
                    continue
                communs = {n for n in noms[a["id"]] & noms[b["id"]] if frequence[n] <= 3}
                if communs:
                    paires.append((a, b, sorted(communs)))
    return sorted(paires, key=lambda p: (p[0]["titre"].lower(), p[1]["titre"].lower()))


def ecrire_a_corriger(films, memoire_titres):
    liste = [f for fid, f in films.items()
             if fid in memoire_titres and not (memoire_titres[fid] or {}).get("titre")
             and fid not in CORRIGES and fid not in TITRES_REPRIS]
    lignes = [
        "# Films dont le titre est encore une phrase d'accroche (mis à jour par le robot).",
        "# Pour en corriger un : copie sa ligne dans corrections.txt et écris le vrai titre après « => ».",
        "# Si le titre est déjà le bon, recopie-le après « => » : il ne sera plus listé ici.",
        f"# {len(liste)} film(s).",
        "",
    ]
    def pistes(f):
        """Films de la même chaîne avec la même durée (à 1 minute près) : souvent le
        même film, déjà publié sous son vrai titre."""
        m = f.get("duree_minutes")
        mots = mots_du_resume(f.get("description"))
        autres = []
        for a in films.values():
            if a["id"] != f["id"] and a.get("chaine") == f.get("chaine") and m \
                    and a.get("duree_minutes") and abs(a["duree_minutes"] - m) <= 1 \
                    and not est_une_accroche(a["titre"]):
                communs = len(mots & mots_du_resume(a.get("description")))
                if communs:   # au moins un mot du résumé en commun
                    autres.append((-communs, -(a.get("vues") or 0), a["titre"]))
        return [t for _, _, t in sorted(autres)[:3]]

    def ajouter(liste_films, avec_pistes=False):
        for f in sorted(liste_films, key=lambda f: (f.get("chaine", ""), f["titre"].lower())):
            m = f.get("duree_minutes") or 0
            duree = f"{m // 60} h {m % 60:02d}" if m >= 60 else f"{m} min"
            lignes.append(f"# {f.get('chaine', '')} · {duree} · https://www.youtube.com/watch?v={f['id']}")
            if avec_pistes and pistes(f):
                lignes.append(f"# Peut-être (même chaîne, même durée) : {' · '.join(pistes(f))}")
            lignes.append(f"{f['titre']} => ")
            lignes.append("")
    ajouter(liste, avec_pistes=True)
    # Deuxième liste : titres avec des parenthèses ou des mots en trop
    # (« (Al Pacino) », « Documentaire en Français »…). À vérifier une seule fois.
    deja = {f["id"] for f in liste}
    douteux = [f for fid, f in films.items()
               if fid not in deja and fid not in CORRIGES and fid not in DOCUMENTAIRES
               and titre_a_verifier(f["titre"])]
    lignes += [
        "",
        "# ------------------------------------------------------------------",
        "# Titres à vérifier : parenthèses ou mots en trop (« (Al Pacino) », « Film complet »…).",
        "# S'il faut le corriger : copie sa ligne dans corrections.txt et écris le bon titre après « => ».",
        "# S'il est déjà bon : copie sa ligne dans corrections.txt et recopie le même titre après « => ».",
        f"# {len(douteux)} film(s).",
        "",
    ]
    ajouter(douteux)
    paires = doublons_possibles(films)
    lignes += [
        "",
        "# ------------------------------------------------------------------",
        "# Doublons possibles : même durée et même personnage dans le résumé, mais deux titres différents.",
        "# Si c'est le même film : copie ses deux lignes « … => » dans corrections.txt et écris le même titre aux deux.",
        "# Si ce sont deux films différents : copie la ligne « … => pas un doublon » dans corrections.txt.",
        f"# {len(paires)} paire(s).",
        "",
    ]
    for a, b, communs in paires:
        m = a.get("duree_minutes") or 0
        duree = f"{m // 60} h {m % 60:02d}" if m >= 60 else f"{m} min"
        lignes.append(f"# {', '.join(communs)} · {duree}")
        for f in (a, b):
            lignes.append(f"# {f['titre']} · {f.get('chaine', '')} · https://www.youtube.com/watch?v={f['id']}")
        lignes += [f"{a['id']} => ", f"{b['id']} => ", f"{a['id']} + {b['id']} => pas un doublon", ""]
    with open(FICHIER_A_CORRIGER, "w", encoding="utf-8") as fichier:
        fichier.write("\n".join(lignes))
    return len(liste)


# Suivi des films qui disparaissent du catalogue (mesure, avant l'idée « Le film
# retrouvé »). Chaque film disparu est classé : retiré de YouTube (supprimé ou
# privé : YouTube ne le renvoie plus), écarté par le robot (encore sur YouTube,
# mais plus utilisable : bloqué en France, plus intégrable, plus en VF…),
# doublon fusionné, ou chaîne enlevée de chaines.json. Seuls les films retirés
# de YouTube sont gardés dans « films_retires » (30 jours au plus : règle YouTube
# III.E.4, pas de données d'une vidéo supprimée au-delà de 30 jours), avec, s'il existe,
# le même film sur une autre chaîne (même titre, durée à 5 minutes près).
JOURS_SUIVI_RETIRES = 30


def suivre_disparus(ancien, films, vus_youtube, avant_doublons, noms_chaines):
    aujourd_hui = datetime.now(timezone.utc).date()
    par_titre = {}
    for film in films.values():
        par_titre.setdefault(normalise(film["titre"]), []).append(film)

    def ailleurs(titre, duree):
        for autre in par_titre.get(normalise(titre), []):
            if duree and autre.get("duree_minutes") and abs(autre["duree_minutes"] - duree) <= 5:
                return autre["id"]
        return None

    raisons = {"youtube": 0, "robot": 0, "doublon": 0, "chaine": 0}
    retires = {}
    for entree in ancien.get("films_retires", []):
        try:
            age = (aujourd_hui - datetime.strptime(entree["retire_le"], "%Y-%m-%d").date()).days
        except (KeyError, ValueError):
            continue
        if age <= JOURS_SUIVI_RETIRES and entree.get("id") not in films:
            retires[entree["id"]] = dict(entree)
    for film in ancien.get("films", []):
        fid = film.get("id")
        if not fid or fid in films:
            continue
        if film.get("chaine") not in noms_chaines:
            raisons["chaine"] += 1
        elif fid in avant_doublons:
            raisons["doublon"] += 1
        elif fid in vus_youtube:
            raisons["robot"] += 1
        else:
            raisons["youtube"] += 1
            retires.setdefault(fid, {
                "id": fid, "titre": film.get("titre", ""), "duree_minutes": film.get("duree_minutes"),
                "chaine": film.get("chaine", ""), "retire_le": aujourd_hui.isoformat()})
    # Retrouvé ailleurs ? (vérifié à chaque passage : le film peut revenir plus tard)
    for entree in retires.values():
        autre = ailleurs(entree["titre"], entree.get("duree_minutes"))
        if autre:
            entree["retrouve"] = autre
        else:
            entree.pop("retrouve", None)
    liste = sorted(retires.values(), key=lambda e: (e["retire_le"], e["id"]), reverse=True)

    disparus = sum(raisons.values())
    nouveaux = [e for e in liste if e["retire_le"] == aujourd_hui.isoformat()]
    print(f"Films disparus à ce passage : {disparus} (retirés de YouTube : {raisons['youtube']}"
          f"{', dont ' + str(sum(1 for e in nouveaux if e.get('retrouve'))) + ' retrouvés sur une autre chaîne' if raisons['youtube'] else ''}"
          f" ; écartés par le robot : {raisons['robot']} ; doublons fusionnés : {raisons['doublon']}"
          f" ; chaîne enlevée : {raisons['chaine']}).")
    semaine = [e for e in liste if (aujourd_hui - datetime.strptime(e["retire_le"], "%Y-%m-%d").date()).days < 7]
    print(f"Films retirés de YouTube ces 7 derniers jours : {len(semaine)} "
          f"({sum(1 for e in semaine if e.get('retrouve'))} retrouvés ailleurs) ; "
          f"suivis depuis le début : {len(liste)} ({sum(1 for e in liste if e.get('retrouve'))} retrouvés ailleurs).")
    for e in nouveaux[:15]:
        print(f"  - retiré : {e['titre']} ({e['chaine']})" + (" -> retrouvé ailleurs" if e.get("retrouve") else ""))
    return liste


def main():
    cle = os.environ.get("YOUTUBE_API_KEY")
    if not cle:
        sys.exit("Il manque le secret YOUTUBE_API_KEY.")
    with open(FICHIER_CHAINES, encoding="utf-8") as f:
        chaines = json.load(f)
    exclus = lire_exclus()

    ancien = {}
    if os.path.exists(FICHIER_CATALOGUE):
        try:
            with open(FICHIER_CATALOGUE, encoding="utf-8") as f:
                ancien = json.load(f)
        except ValueError:
            ancien = {}
    ecartees_avant = lire_ecartees()
    ecartees = {}
    lecture_complete = MAX_RECHERCHES > 0   # grand passage du matin et lancements à la main

    films = {}
    textes_films = {}  # titre + description complète, pour vérifier les bandes-annonces
    vus_youtube = set()  # vidéos que YouTube renvoie encore (même écartées)
    for chaine in chaines:
        nom = chaine["nom"]
        rapide = chaine.get("lecture_rapide") and not lecture_complete and nom in ecartees_avant
        if rapide:
            deja_gardes = [f["id"] for f in ancien.get("films", []) if f.get("chaine") == nom]
            connues = set(deja_gardes) | ecartees_avant[nom]
            ids = list(dict.fromkeys(nouvelles_videos(chaine, cle, connues) + deja_gardes))
            ecartees[nom] = set(ecartees_avant[nom])
        else:
            ids = videos_de_la_chaine(chaine, cle)
            if chaine.get("lecture_rapide"):
                ecartees[nom] = set()
        duree_min = chaine.get("duree_min", DUREE_MIN_MINUTES)
        gardes = 0
        for video in details_des_videos(ids, cle):
            vus_youtube.add(video["id"])
            snippet = video.get("snippet", {})
            titre_yt = snippet.get("title", "")
            ok = est_utilisable(video, exclus, duree_min)
            if ok and chaine.get("vf_seulement") and not est_en_francais(video):
                ok = False
            if ok and chaine.get("titre_finit_par") and not finit_par(titre_yt, chaine["titre_finit_par"]):
                ok = False
            if ok and sans_nom_de_film(titre_yt):
                SANS_NOM.append(titre_yt)
                ok = False
            if not ok:
                if nom in ecartees:
                    ecartees[nom].add(video["id"])
                continue
            if nom in ecartees:
                ecartees[nom].discard(video["id"])
            if chaine.get("documentaires"):
                DOCUMENTAIRES.add(video["id"])
            textes_films[video["id"]] = titre_yt + "\n" + snippet.get("description", "")
            fiche = fiche_film(video, chaine)
            deja = films.get(video["id"])
            if deja is None or (not deja["genre"] and fiche["genre"]):
                films[video["id"]] = fiche
            gardes += 1
        print(f"{nom} : {len(ids)} vidéos lues{' (lecture rapide)' if rapide else ''}, {gardes} films gardés")
    if ecartees:
        ecrire_ecartees(ecartees)

    memoire_titres = vrais_titres(films, textes_films, ancien)
    titres_des_films_remis_en_ligne(films, ancien, vus_youtube)
    corriges, sans_film = appliquer_corrections(films)
    if corriges or sans_film:
        print(f"Corrections à la main : {corriges} films corrigés"
              + (f" ; introuvables : {' ; '.join(sans_film)}" if sans_film else "."))
    films = sans_les_trop_longs(films)
    avant_doublons = set(films)
    films = sans_doublons(films)
    print(f"Titres encore à corriger (voir a_corriger.txt) : {ecrire_a_corriger(films, memoire_titres)}"
          f" ; doublons possibles à vérifier : {len(doublons_possibles(films))}.")
    ecrire_annees(annees_de_sortie(films, textes_films, lire_annees()))
    avec_annee = sum(1 for f in films.values() if f.get("annee"))
    print(f"Années de sortie : {avec_annee} films sur {len(films)} ("
          + ", ".join(f"{k} {v}" for k, v in STATS_ANNEES.items() if v) + ").")

    # FilmsActu (environ 200 points) : au grand passage du matin et aux lancements à la main.
    lire_chaines_ba = MAX_RECHERCHES > 0 or os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
    memoire_ba = bandes_annonces(films, ancien, cle, exclus, textes_films, lire_valides(), lire_chaines_ba)
    date_stats = stats_du_jour(films, ancien)
    arrives = dates_d_ajout(films, ancien, {c["nom"] for c in chaines if c.get("import_discret")})
    print(f"Arrivés dans l'appli à ce passage : {arrives} films.")
    nb_tendances = tendances(films, date_stats)
    print(f"Tendances : {nb_tendances} films classés (les plus vus parmi ceux publiés"
          f" sur YouTube depuis {JOURS_TENDANCE} jours, sans les documentaires).")
    print(f"Films similaires : calculés pour {films_similaires(films)} films (voir similaires.json).")
    aimes, comptes = appliquer_avis(films)
    print(f"« J'aime » Écran Libre : {comptes} « J'aime » sur {aimes} films ajoutés au catalogue.")
    # Sécurité : un film absent de la lecture des chaînes n'est déclaré « retiré » qu'après
    # une vérification directe auprès de YouTube (si la lecture d'une chaîne s'est arrêtée
    # en route, ses films ne doivent pas être comptés comme retirés).
    noms_chaines = {c["nom"] for c in chaines}
    a_verifier = [f["id"] for f in ancien.get("films", [])
                  if f.get("id") and f["id"] not in films and f["id"] not in vus_youtube
                  and f.get("chaine") in noms_chaines and f["id"] not in avant_doublons]
    if a_verifier:
        try:
            for video in details_des_videos(a_verifier, cle):
                if video.get("status", {}).get("privacyStatus") in ("public", "unlisted"):
                    vus_youtube.add(video["id"])
        except (Exception, SystemExit) as erreur:   # jamais bloquant : dans le doute, rien n'est déclaré retiré
            print(f"Vérification des films disparus impossible ({erreur}) : rien n'est compté comme retiré.")
            vus_youtube.update(a_verifier)
    liste_classiques = classiques(ancien)
    catalogue = {
        "mis_a_jour": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "nombre_de_films": len(films),
        "films": sorted(films.values(), key=lambda film: film["date"], reverse=True),
        "nombre_de_classiques": len(liste_classiques),
        "classiques": liste_classiques,
        "recherches_bandes_annonces": memoire_ba,
        "titres_trouves": memoire_titres,
        "statistiques_du": date_stats,
        "chaines": chaines_partenaires(chaines, films, cle, ancien),
        "films_retires": suivre_disparus(ancien, films, vus_youtube, avant_doublons, noms_chaines),
    }
    # Rien de nouveau depuis le dernier passage : on garde l'ancienne date, pour
    # que le fichier ne change pas. L'appli voit alors qu'il n'y a rien à
    # retélécharger (pas de données mobiles gaspillées).
    sans_date = lambda c: {k: v for k, v in c.items() if k != "mis_a_jour"}
    if ancien.get("mis_a_jour") and sans_date(ancien) == json.loads(json.dumps(sans_date(catalogue))):
        catalogue["mis_a_jour"] = ancien["mis_a_jour"]
        print("Aucun changement depuis le dernier passage : catalogue identique.")
    with open(FICHIER_CATALOGUE, "w", encoding="utf-8") as f:
        json.dump(catalogue, f, ensure_ascii=False, separators=(",", ":"))
    print(f"Catalogue écrit : {len(films)} films YouTube et {len(liste_classiques)} classiques.")
    if SANS_NOM:
        print(f"Écartés car le titre YouTube ne donne pas le nom du film : {len(SANS_NOM)} "
              f"(ex. : {' ; '.join(SANS_NOM[:3])})")
    if films:
        bloques = {fid: BLOQUES_TOUS.get(fid, f.get("pays_bloques", [])) for fid, f in films.items()}
        par_pays = sorted(((sum(1 for fid in films if code not in bloques[fid]), code)
                           for code in PAYS_FRANCOPHONES), key=lambda x: (-x[0], x[1]))
        bloques_partout = sum(1 for fid in films if bloques[fid])
        print(f"Films visibles par pays (sur {len(films)}, dont {bloques_partout} bloqués dans au moins un pays) :")
        print("  " + " · ".join(f"{PAYS_FRANCOPHONES[c]} {n}" for n, c in par_pays))
    toutes = sorted({g for film in films.values() for g in film["genres"]})
    print(f"Catégories ({len(toutes)}) : {', '.join(toutes)}")
    if GENRES_IGNORES:
        ignores = sorted(GENRES_IGNORES.items(), key=lambda x: -x[1])
        print("Genres ignorés : " + ", ".join(f"{g} ({n})" for g, n in ignores))


if __name__ == "__main__":
    main()
