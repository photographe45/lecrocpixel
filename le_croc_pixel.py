# -*- coding: utf-8 -*-
"""
Le Croc Pixel — par Asso la 8e compagnie
Trie des milliers de photos (nettes / floues / sombres), cherche par IA
(« oiseau », « renard »…), et supprime par lot après validation
(les fichiers partent dans la Corbeille Windows).
"""
import os
import io
import re
import csv
import hashlib
import random
import sys
import json
import math
import queue
import shutil
import glob
import shlex
import struct
import sqlite3
import urllib.request
import subprocess
import tempfile
import threading
import unicodedata
import multiprocessing as mp
from collections import OrderedDict, Counter
from datetime import datetime
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path

import numpy as np
from PIL import Image, ImageOps, ImageEnhance, ImageFilter, ImageDraw

try:
    import cv2
except Exception:
    cv2 = None

try:
    import pillow_heif
    pillow_heif.register_heif_opener()
except Exception:
    pass

try:
    import rawpy  # lecture des RAW (NEF, DNG, CR2, ARW...)
except Exception:
    rawpy = None

NOM_APP = "Le Croc Pixel"
AUTEUR = "Asso la 8e compagnie"
VERSION = "1.6.3.1"

RAW_EXTS = {".nef", ".nrw", ".dng", ".cr2", ".cr3", ".arw", ".raf", ".orf",
            ".rw2", ".pef", ".srw"}
EXTENSIONS = {".jpg", ".jpeg", ".png", ".webp", ".bmp", ".tif", ".tiff",
              ".heic", ".heif"} | RAW_EXTS

# On garde le même dossier de données que la version 1 : vos analyses sont conservées.
DOSSIER_APP = Path.home() / "TrieurPhotos"
DOSSIER_MODELES = DOSSIER_APP / "modeles_ia"
DOSSIER_VIGN = DOSSIER_APP / "miniatures"
TAILLE_CACHE = 448
DB_PATH = DOSSIER_APP / "analyse.sqlite"
CONFIG_PATH = DOSSIER_APP / "config.json"
DOSSIER_QUARANTAINE = "_A_SUPPRIMER"

MODELE_IMAGE = "Qdrant/clip-ViT-B-32-vision"
MODELE_TEXTE = "Qdrant/clip-ViT-B-32-text"

SEUILS_DEFAUT = {"floue": 40, "nette": 100, "sombre": 70, "irrec": 60}

# clé, nom, emoji, couleur
CATEGORIES = [
    ("nette", "Nettes", "😍", "#2DBE7E"),
    ("peu_nette", "Peu nettes", "🙂", "#8BC34A"),
    ("floue", "Floues", "🌫️", "#FF8A3D"),
    ("sombre", "Sombres", "🌙", "#8B5CF6"),
    ("irrecuperable", "Irrécupérables", "🕳️", "#6B7280"),
    ("surexposee", "Surexposées", "☀️", "#F5B700"),
    ("erreur", "Illisibles / erreurs", "⚠️", "#FF5C8A"),
    ("doublons", "Doublons / similaires", "🧬", "#00A6A6"),
    ("tri", "Tri intelligent", "🗂️", "#6C5CE7"),
    ("assiste", "Tri assisté", "🎯", "#E8590C"),
    ("rejetees", "SÉLECTION à supprimer", "🗑️", "#E63946"),
    ("recherche", "Résultats IA", "🔎", "#3A86FF"),
]
NOMS = {k: n for k, n, _, _ in CATEGORIES}

C = dict(bg="#FFF6E5", vert="#2DBE7E", vert_f="#1E8F5E", orange="#FF8A3D",
         jaune="#FFD93D", rose="#FF5C8A", bleu="#3A86FF", violet="#8B5CF6",
         carte="#FFFFFF", texte="#2B2B2B", gris="#8A8578", cadre="#E8DFC9",
         vignette="#EFE8D6")


# --------------------------------------------------------------------------
# Logo, mascotte et icône (déposez logo.png et mascotte.png à côté du programme)
# --------------------------------------------------------------------------
EXT_IMG = (".png", ".jpg", ".jpeg")


def dossiers_ressources():
    liste = []
    if getattr(sys, "frozen", False):
        liste.append(Path(sys.executable).parent)
    else:
        liste.append(Path(__file__).resolve().parent)
    m = getattr(sys, "_MEIPASS", None)
    if m:
        liste.append(Path(m))
    liste.append(DOSSIER_APP)
    return liste


def trouver_ressource(base):
    """Cherche base.png / base.jpg / base.jpeg (ou un nom exact comme icone.ico)."""
    noms = [base] if "." in base else [base + e for e in EXT_IMG]
    for d in dossiers_ressources():
        for n in noms:
            f = d / n
            if f.is_file():
                return f
    return None


def _contenir(im, cote):
    """Réduit l'image pour tenir dans un carré, sans la déformer (fond transparent)."""
    im = im.convert("RGBA")
    im.thumbnail((cote, cote), Image.LANCZOS)
    fond = Image.new("RGBA", (cote, cote), (0, 0, 0, 0))
    fond.paste(im, ((cote - im.width) // 2, (cote - im.height) // 2), im)
    return fond


def icone_par_defaut(t=256):
    """Petit crocodile en pixel art (icône de secours, en attendant votre logo)."""
    g = 32
    im = Image.new("RGBA", (g, g), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    d.rounded_rectangle((0, 0, g - 1, g - 1), radius=6, fill=(45, 190, 126, 255))
    vert, clair = (24, 120, 80, 255), (120, 214, 160, 255)
    d.rectangle((3, 12, 29, 22), fill=vert)
    d.rectangle((3, 9, 12, 12), fill=vert)
    d.rectangle((3, 19, 29, 22), fill=clair)
    for x in range(8, 29, 3):
        d.polygon([(x, 19), (x + 2, 19), (x + 1, 22)], fill=(255, 255, 255, 255))
    d.rectangle((6, 10, 8, 12), fill=(255, 217, 61, 255))
    d.point((7, 11), fill=(0, 0, 0, 255))
    d.rectangle((27, 14, 28, 15), fill=(10, 60, 40, 255))
    return im.resize((t, t), Image.NEAREST)


def composer_icone(t=256):
    """Mascotte au centre + logo de l'association en médaillon (selon les fichiers présents)."""
    perso = trouver_ressource("icone_croc")
    if perso:
        try:
            with Image.open(perso) as im:
                return im.convert("RGBA").resize((t, t), Image.LANCZOS)
        except Exception:
            pass
    masc, logo = trouver_ressource("mascotte"), trouver_ressource("logo")
    if not masc and not logo:
        return icone_par_defaut(t)
    base = Image.new("RGBA", (t, t), (0, 0, 0, 0))
    d = ImageDraw.Draw(base)
    d.rounded_rectangle((0, 0, t - 1, t - 1), radius=t // 5, fill=(45, 190, 126, 255))
    principal = masc or logo
    with Image.open(principal) as im:
        fig = _contenir(im, int(t * 0.84))
    base.paste(fig, ((t - fig.width) // 2, (t - fig.height) // 2), fig)
    if masc and logo:
        r = int(t * 0.17)
        cx, cy = t - r - 6, t - r - 6
        d.ellipse((cx - r, cy - r, cx + r, cy + r), fill=(255, 255, 255, 255))
        with Image.open(logo) as lg:
            med = _contenir(lg, int(r * 1.7))
        base.paste(med, (cx - med.width // 2, cy - med.height // 2), med)
    return base


def creer_icone(dossier=None):
    """Écrit icone.ico (et icone_apercu.png) dans le dossier du programme."""
    dest = Path(dossier) if dossier else dossiers_ressources()[0]
    im = composer_icone(256)
    im.save(dest / "icone_apercu.png")
    im.save(dest / "icone.ico", format="ICO",
            sizes=[(16, 16), (24, 24), (32, 32), (48, 48), (64, 64), (128, 128), (256, 256)])
    return dest / "icone.ico"


# --------------------------------------------------------------------------
# Ouverture d'une image (JPEG, PNG... et RAW)
# --------------------------------------------------------------------------
def _ouvrir_raw(chemin):
    """RAW : aperçu JPEG intégré (rapide) ; sinon développement en demi-taille."""
    if rawpy is None:
        raise RuntimeError("Le module rawpy n'est pas installé (relancez 1_INSTALLER.bat)")
    with rawpy.imread(chemin) as raw:
        flip = raw.sizes.flip
        raw_paysage = raw.sizes.raw_width >= raw.sizes.raw_height
        try:
            th = raw.extract_thumb()
            if th.format == rawpy.ThumbFormat.JPEG:
                im = Image.open(io.BytesIO(th.data))
                im.load()
            elif th.format == rawpy.ThumbFormat.BITMAP:
                im = Image.fromarray(th.data)
            else:
                raise ValueError("aperçu inconnu")
            if max(im.size) < 800:
                raise ValueError("aperçu trop petit")
        except Exception:
            rgb = raw.postprocess(half_size=True, use_camera_wb=True, output_bps=8)
            return Image.fromarray(rgb)
    orient = im.getexif().get(274)
    if orient and orient != 1:
        im = ImageOps.exif_transpose(im)
    elif flip in (5, 6) and (im.width >= im.height) == raw_paysage:
        im = im.rotate(90 if flip == 5 else -90, expand=True)
    elif flip == 3:
        im = im.rotate(180)
    return im


def ouvrir_image(chemin, max_cote, mode="RGB"):
    """Ouvre n'importe quelle photo, orientée, réduite à max_cote pixels."""
    if os.path.splitext(chemin)[1].lower() in RAW_EXTS:
        im = _ouvrir_raw(chemin).convert(mode)
    else:
        with Image.open(chemin) as src:
            try:
                src.draft("RGB", (int(max_cote * 1.2), int(max_cote * 1.2)))
            except Exception:
                pass
            im = ImageOps.exif_transpose(src).convert(mode)
    im.thumbnail((max_cote, max_cote))
    return im


# --------------------------------------------------------------------------
# Analyse netteté / exposition (processus séparés)
# --------------------------------------------------------------------------
def _laplacien(g):
    if cv2 is not None:
        return cv2.Laplacian(g, cv2.CV_32F)
    p = np.pad(g, 1, mode="edge")
    return (p[:-2, 1:-1] + p[2:, 1:-1] + p[1:-1, :-2] + p[1:-1, 2:] - 4 * g)


def analyser(chemin):
    res = {"path": chemin, "size": 0, "mtime": 0.0, "nettete": 0.0,
           "lum": 0.0, "p1": 0.0, "p99": 0.0, "std": 0.0, "err": 0}
    try:
        st = os.stat(chemin)
        res["size"], res["mtime"] = st.st_size, st.st_mtime
        im = ouvrir_image(chemin, 1024, "L")
        g = np.asarray(im, dtype=np.float32)
        h, w = g.shape
        if h < 32 or w < 32:
            res["err"] = 1
            return res
        lap = _laplacien(g)
        # moyenne des meilleures tuiles : sujet net + fond flou = photo nette
        th, tw = h // 4, w // 4
        scores = sorted(float(lap[i*th:(i+1)*th, j*tw:(j+1)*tw].var())
                        for i in range(4) for j in range(4))
        res["nettete"] = float(np.mean(scores[-4:]))
        res["lum"] = float(g.mean())
        res["std"] = float(g.std())
        p1, p99 = np.percentile(g, [1, 99])
        res["p1"], res["p99"] = float(p1), float(p99)
    except Exception:
        res["err"] = 1
    return res


def classer(r, s):
    if r["err"]:
        return "erreur"
    if r["p99"] < s["irrec"] or r["lum"] < 22:
        return "irrecuperable"
    if r["lum"] < s["sombre"]:
        return "sombre"
    if r["lum"] > 215 and r["p1"] > 140:
        return "surexposee"
    if r["nettete"] < s["floue"]:
        return "floue"
    if r["nettete"] < s["nette"]:
        return "peu_nette"
    return "nette"


# --------------------------------------------------------------------------
# Base de données (cache)
# --------------------------------------------------------------------------
COLS = ["path", "size", "mtime", "nettete", "lum", "p1", "p99", "std", "err"]


def ouvrir_db():
    DOSSIER_APP.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(DB_PATH), timeout=30)
    conn.execute("""CREATE TABLE IF NOT EXISTS photos(
        path TEXT PRIMARY KEY, size INTEGER, mtime REAL, nettete REAL,
        lum REAL, p1 REAL, p99 REAL, std REAL, err INTEGER)""")
    conn.execute("CREATE TABLE IF NOT EXISTS rejets(path TEXT PRIMARY KEY)")
    conn.execute("CREATE TABLE IF NOT EXISTS embeds(path TEXT PRIMARY KEY, vec BLOB)")
    conn.execute("CREATE TABLE IF NOT EXISTS hashes(path TEXT PRIMARY KEY, dh BLOB)")
    conn.execute("""CREATE TABLE IF NOT EXISTS avance(path TEXT PRIMARY KEY, ok INTEGER, bruit REAL,
        clip_haut REAL, clip_bas REAL, horizon REAL, horizon_conf REAL, lum_centre REAL, lum_bord REAL,
        bokeh REAL, fond REAL, bord REAL, chaleur REAL, nb_visages INTEGER, visage_max REAL,
        yeux_evalues INTEGER, yeux_fermes INTEGER, sourires INTEGER, visage_coupe INTEGER)""")
    _cols = {r[1] for r in conn.execute("PRAGMA table_info(avance)")}
    for _c, _t in (("sujet", "REAL"), ("sujet_x", "REAL"), ("sujet_y", "REAL"), ("oeil_net", "REAL"),
                   ("nb_yeux", "INTEGER"), ("plat", "REAL"), ("ver", "INTEGER"),
                   ("af_x", "REAL"), ("af_y", "REAL"), ("sujet_af", "REAL")):
        if _c not in _cols:
            conn.execute(f"ALTER TABLE avance ADD COLUMN {_c} {_t}")
    conn.execute("""CREATE TABLE IF NOT EXISTS meta(path TEXT PRIMARY KEY, date TEXT, marque TEXT, modele TEXT,
        objectif TEXT, iso INTEGER, focale REAL, ouverture REAL, vitesse REAL, source TEXT)""")
    conn.execute("CREATE TABLE IF NOT EXISTS textes(label TEXT PRIMARY KEY, vec BLOB)")
    conn.execute("CREATE TABLE IF NOT EXISTS as_force(path TEXT PRIMARY KEY, etat TEXT)")
    conn.execute("CREATE TABLE IF NOT EXISTS corbeille_log(date TEXT, path TEXT, taille INTEGER)")
    conn.commit()
    return conn


def lancer_analyse(dossier, q, stop):
    try:
        conn = ouvrir_db()
        connus = {p: (s, m, e) for p, s, m, e in
                  conn.execute("SELECT path,size,mtime,err FROM photos")}
        fichiers = []
        q.put(("msg", "Recherche des photos…"))
        for racine, dirs, files in os.walk(dossier):
            dirs[:] = [d for d in dirs if d != DOSSIER_QUARANTAINE]
            for f in files:
                if os.path.splitext(f)[1].lower() in EXTENSIONS:
                    fichiers.append(os.path.join(racine, f))
        a_faire = []
        for p in fichiers:
            try:
                st = os.stat(p)
            except OSError:
                continue
            k = connus.get(p)
            if not k or k[2] or k[0] != st.st_size or abs(k[1] - st.st_mtime) > 1:
                a_faire.append(p)
        total = len(a_faire)
        q.put(("msg", f"{len(fichiers)} photos trouvées, {total} à analyser…"))
        fait = 0
        if total:
            nb = max(1, (os.cpu_count() or 2) - 1)
            with ProcessPoolExecutor(max_workers=nb) as ex:
                for debut in range(0, total, 400):
                    if stop.is_set():
                        break
                    lot = a_faire[debut:debut + 400]
                    rows = [tuple(r[c] for c in COLS)
                            for r in ex.map(analyser, lot, chunksize=8)]
                    conn.executemany(
                        "INSERT OR REPLACE INTO photos VALUES(?,?,?,?,?,?,?,?,?)", rows)
                    conn.commit()
                    fait += len(lot)
                    q.put(("prog", fait, total, "Analyse"))
        conn.close()
        q.put(("fin", "Analyse interrompue." if stop.is_set() else "Analyse terminée. 🎉"))
    except Exception as e:
        q.put(("fin", f"Erreur pendant l'analyse : {e}"))


# --------------------------------------------------------------------------
# Recherche par IA (CLIP : compare le texte et les photos)
# --------------------------------------------------------------------------
def _sans_accents(s):
    return "".join(c for c in unicodedata.normalize("NFD", s.lower())
                   if unicodedata.category(c) != "Mn")


TRAD = {
    # oiseaux
    "oiseau": "bird", "mesange": "tit bird", "mesange bleue": "blue tit",
    "merle": "blackbird", "rouge gorge": "robin bird", "rougegorge": "robin bird",
    "moineau": "sparrow", "pigeon": "pigeon", "canard": "duck", "cygne": "swan",
    "oie": "goose", "mouette": "seagull", "goeland": "seagull", "hibou": "owl",
    "chouette": "owl", "aigle": "eagle", "rapace": "bird of prey", "buse": "buzzard",
    "heron": "heron", "cigogne": "stork", "flamant": "flamingo", "flamant rose": "flamingo",
    "perroquet": "parrot", "colibri": "hummingbird", "paon": "peacock", "coq": "rooster",
    "poule": "hen", "corbeau": "crow", "corneille": "crow", "pie": "magpie", "geai": "jay",
    "pic vert": "green woodpecker", "pivert": "green woodpecker", "pic": "woodpecker",
    "hirondelle": "swallow", "martin pecheur": "kingfisher", "faucon": "falcon",
    "pinson": "finch", "cardinal": "cardinal bird", "perdrix": "partridge",
    "faisan": "pheasant", "manchot": "penguin", "pingouin": "penguin",
    # mammifères
    "mammifere": "mammal", "chien": "dog", "chat": "cat", "cheval": "horse",
    "vache": "cow", "mouton": "sheep", "chevre": "goat", "cochon": "pig", "ane": "donkey",
    "lapin": "rabbit", "lievre": "hare", "ecureuil": "squirrel", "renard": "fox",
    "loup": "wolf", "ours": "bear", "cerf": "deer", "biche": "deer", "chevreuil": "roe deer",
    "sanglier": "wild boar", "herisson": "hedgehog", "blaireau": "badger", "lion": "lion",
    "tigre": "tiger", "elephant": "elephant", "girafe": "giraffe", "zebre": "zebra",
    "singe": "monkey", "gorille": "gorilla", "panda": "panda", "koala": "koala",
    "kangourou": "kangaroo", "dauphin": "dolphin", "baleine": "whale", "phoque": "seal",
    "loutre": "otter", "chauve souris": "bat", "souris": "mouse", "rat": "rat",
    "chamois": "chamois", "bouquetin": "ibex", "marmotte": "marmot", "lynx": "lynx",
    "castor": "beaver", "taureau": "bull", "veau": "calf", "poney": "pony",
    # autres animaux
    "animal": "animal", "papillon": "butterfly", "abeille": "bee", "libellule": "dragonfly",
    "insecte": "insect", "araignee": "spider", "grenouille": "frog", "serpent": "snake",
    "lezard": "lizard", "tortue": "turtle", "crocodile": "crocodile", "poisson": "fish",
    "requin": "shark", "escargot": "snail", "coccinelle": "ladybug", "guepe": "wasp",
    # divers
    "fleur": "flower", "arbre": "tree", "foret": "forest", "montagne": "mountain",
    "plage": "beach", "mer": "sea", "lac": "lake", "riviere": "river", "cascade": "waterfall",
    "coucher de soleil": "sunset", "lever de soleil": "sunrise", "voiture": "car",
    "bateau": "boat", "maison": "house", "portrait": "portrait", "personne": "person",
    "enfant": "child", "bebe": "baby", "visage": "face", "nourriture": "food",
    "paysage": "landscape", "ville": "city", "neige": "snow", "ciel": "sky", "nuit": "night",
    "avion": "airplane", "velo": "bicycle", "moto": "motorcycle", "mariage": "wedding",
    "fete": "party", "concert": "concert", "nuage": "cloud", "orage": "storm",
    "voiture ancienne": "vintage car", "train": "train", "pont": "bridge", "eglise": "church",
    "chateau": "castle", "jardin": "garden", "champ": "field", "route": "road",
    "feu": "fire", "feu d artifice": "fireworks", "gateau": "cake", "groupe": "group of people",
    "homme": "man", "femme": "woman", "fille": "girl", "garcon": "boy", "foule": "crowd",
    "ecran": "computer screen", "document": "document", "texte": "text",
    "capture d ecran": "screenshot",
}
TRAD.update({
    "bleu": "blue", "roux": "red", "rousse": "red", "rouge": "red", "vert": "green",
    "jaune": "yellow", "blanc": "white", "blanche": "white", "noir": "black",
    "noire": "black", "gris": "grey", "grise": "grey", "brun": "brown", "marron": "brown",
    "rose": "pink", "petit": "small", "grand": "big", "perche": "perched",
    "vol": "flying", "en vol": "flying", "bebe animal": "baby animal",
})
MOTS_VIDES = {"le", "la", "les", "un", "une", "des", "du", "de", "l", "d",
              "sur", "dans", "avec", "au", "aux", "et", "a"}


def traduire(requete):
    """Traduit les mots courants français en anglais (CLIP comprend surtout l'anglais)."""
    t = _sans_accents(requete).replace("'", " ").replace("’", " ").replace("-", " ")
    t = " ".join(t.split())
    for cle in sorted((k for k in TRAD if " " in k), key=len, reverse=True):
        if cle in t:
            t = t.replace(cle, TRAD[cle])
    mots = []
    for m in t.replace("-", " ").split():
        if m in TRAD:
            mots.append(TRAD[m])
        elif m.endswith(("s", "x")) and m[:-1] in TRAD:
            mots.append(TRAD[m[:-1]])
        elif m not in MOTS_VIDES:
            mots.append(m)
    return " ".join(mots) if mots else requete.strip()


def _norme(v):
    v = np.asarray(v, dtype=np.float32)
    return v / (np.linalg.norm(v) + 1e-9)


def choisir_providers(utiliser_gpu=True):
    """Choisit où faire tourner l'IA : carte graphique (CUDA / DirectML) sinon processeur."""
    cpu = (["CPUExecutionProvider"], "processeur (CPU)")
    if not utiliser_gpu:
        return cpu
    try:
        import onnxruntime as ort
        dispo = ort.get_available_providers()
    except Exception:
        return cpu
    for prov, nom in (("CUDAExecutionProvider", "carte graphique NVIDIA (CUDA)"),
                      ("DmlExecutionProvider", "carte graphique (DirectML)")):
        if prov in dispo:
            return [prov, "CPUExecutionProvider"], nom
    return cpu


def vignette_cache(chemin, taille):
    """Miniature avec cache disque : la 2e fois, l'affichage est instantané."""
    f = None
    try:
        st = os.stat(chemin)
        cle = hashlib.md5(f"{chemin}|{st.st_size}|{int(st.st_mtime)}".encode("utf-8", "ignore")).hexdigest()
        f = DOSSIER_VIGN / cle[:2] / (cle + ".jpg")
        if f.exists():
            with Image.open(f) as src:
                im = src.convert("RGB")
            im.thumbnail((taille, taille))
            return im
    except Exception:
        pass
    im = ouvrir_image(chemin, TAILLE_CACHE, "RGB")
    if f is not None:
        try:
            f.parent.mkdir(parents=True, exist_ok=True)
            im.save(f, quality=85)
        except Exception:
            pass
    out = im.copy()
    out.thumbnail((taille, taille))
    return out


def lancer_indexation(dossier, q, stop, utiliser_gpu=True):
    """Calcule l'« empreinte IA » de chaque photo (une seule fois, mise en cache)."""
    tmp = None
    try:
        try:
            from fastembed import ImageEmbedding
        except Exception:
            q.put(("fin", "Le module IA (fastembed) n'est pas installé. "
                          "Relancez 1_INSTALLER.bat avec internet."))
            return
        conn = ouvrir_db()
        prefixe = dossier.rstrip("\\/") + os.sep
        deja = {p for (p,) in conn.execute("SELECT path FROM embeds")}
        todo = [p for (p,) in conn.execute("SELECT path FROM photos WHERE err=0")
                if p.startswith(prefixe) and p not in deja and os.path.exists(p)]
        if not todo:
            conn.close()
            q.put(("fin", "Toutes les photos sont déjà prêtes pour la recherche IA. ✔"))
            return
        providers, nom_calcul = choisir_providers(utiliser_gpu)
        q.put(("msg", f"Chargement de l'IA sur : {nom_calcul}… (au tout premier lancement : "
                      "téléchargement d'environ 350 Mo, patientez)"))
        DOSSIER_MODELES.mkdir(parents=True, exist_ok=True)

        def creer(prov):
            return ImageEmbedding(model_name=MODELE_IMAGE, cache_dir=str(DOSSIER_MODELES),
                                  providers=prov)
        try:
            modele = creer(providers)
        except Exception:
            providers, nom_calcul = ["CPUExecutionProvider"], "processeur (CPU)"
            modele = creer(providers)
        tmp = tempfile.mkdtemp(prefix="croc_")
        total, fait = len(todo), 0
        taille_lot = 64 if providers[0] != "CPUExecutionProvider" else 32
        court = "GPU" if providers[0] != "CPUExecutionProvider" else "CPU"

        def preparer(arg):
            i, p = arg
            try:
                out = os.path.join(tmp, f"{i}.jpg")
                vignette_cache(p, 256).save(out, quality=90)
                return p, out
            except Exception:
                return p, None

        def lot_pret(debut, ex):
            lot = todo[debut:debut + taille_lot]
            return lot, [x for x in ex.map(preparer, enumerate(lot, start=debut)) if x[1]]

        with ThreadPoolExecutor(max_workers=8) as ex, ThreadPoolExecutor(max_workers=1) as pre:
            futur = pre.submit(lot_pret, 0, ex)  # préparation du lot suivant pendant le calcul
            for debut in range(0, total, taille_lot):
                if stop.is_set():
                    break
                lot, prep = futur.result()
                if debut + taille_lot < total:
                    futur = pre.submit(lot_pret, debut + taille_lot, ex)
                if prep:
                    fichiers = [o for _, o in prep]
                    try:
                        vecs = list(modele.embed(fichiers, batch_size=taille_lot))
                    except Exception:
                        if providers[0] == "CPUExecutionProvider":
                            raise
                        q.put(("msg", "Carte graphique indisponible : bascule sur le processeur…"))
                        providers, court = ["CPUExecutionProvider"], "CPU"
                        modele = creer(providers)
                        vecs = list(modele.embed(fichiers))
                    rows = [(p, _norme(v).tobytes()) for (p, _), v in zip(prep, vecs)]
                    conn.executemany("INSERT OR REPLACE INTO embeds VALUES(?,?)", rows)
                    conn.commit()
                for _, o in prep:
                    try:
                        os.remove(o)
                    except OSError:
                        pass
                fait += len(lot)
                q.put(("prog", fait, total, f"IA ({court})"))
        conn.close()
        q.put(("fin", "Indexation IA interrompue (reprise possible)." if stop.is_set()
               else "L'IA a regardé toutes vos photos : vous pouvez chercher ! 🎉"))
    except Exception as e:
        q.put(("fin", f"Erreur IA : {e}"))
    finally:
        if tmp:
            shutil.rmtree(tmp, ignore_errors=True)


def lancer_recherche(requete, dossier, n, q):
    try:
        try:
            from fastembed import TextEmbedding
        except Exception:
            q.put(("fin", "Le module IA (fastembed) n'est pas installé. "
                          "Relancez 1_INSTALLER.bat avec internet."))
            return
        en = traduire(requete)
        q.put(("msg", f"Recherche IA de « {en} »… (chargement du modèle)"))
        DOSSIER_MODELES.mkdir(parents=True, exist_ok=True)
        modele = TextEmbedding(model_name=MODELE_TEXTE, cache_dir=str(DOSSIER_MODELES))
        v = _norme(list(modele.embed(["a photo of " + en]))[0])
        conn = ouvrir_db()
        prefixe = dossier.rstrip("\\/") + os.sep
        chemins, mats = [], []
        for p, blob in conn.execute("SELECT path, vec FROM embeds"):
            if p.startswith(prefixe):
                chemins.append(p)
                mats.append(np.frombuffer(blob, dtype=np.float32))
        conn.close()
        if not chemins:
            q.put(("fin", "Aucune photo n'est encore prête pour l'IA : "
                          "cliquez d'abord sur « Préparer l'IA »."))
            return
        sc = np.vstack(mats) @ v
        idx = np.argsort(-sc)[:n]
        q.put(("res", en, [(chemins[i], float(sc[i])) for i in idx]))
    except Exception as e:
        q.put(("fin", f"Erreur de recherche : {e}"))


# --------------------------------------------------------------------------
# Doublons / photos similaires (empreinte perceptuelle dHash)
# --------------------------------------------------------------------------
SENSIBILITES = {"Strict — quasi identiques": 2, "Normal — rafales de photos": 6,
                "Large — très ressemblantes": 10}


def empreinte(chemin):
    """Empreinte 64 bits de l'image (dHash). Retourne (chemin, 8 octets ou None)."""
    try:
        im = vignette_cache(chemin, 256).convert("L").resize((9, 8), Image.LANCZOS)
        a = np.asarray(im, dtype=np.int16)
        bits = (a[:, 1:] > a[:, :-1]).flatten()
        v = 0
        for b in bits:
            v = (v << 1) | int(b)
        return chemin, v.to_bytes(8, "big")
    except Exception:
        return chemin, None


def _popcount64(x):
    x = np.asarray(x, dtype=np.uint64)
    x = x - ((x >> np.uint64(1)) & np.uint64(0x5555555555555555))
    x = (x & np.uint64(0x3333333333333333)) + ((x >> np.uint64(2)) & np.uint64(0x3333333333333333))
    x = (x + (x >> np.uint64(4))) & np.uint64(0x0F0F0F0F0F0F0F0F)
    return ((x * np.uint64(0x0101010101010101)) >> np.uint64(56)).astype(np.int32)


def _meme_prise(a, b):
    """Même dossier + même nom (ex. IMG_01.NEF et IMG_01.JPG) : ce n'est pas un doublon."""
    da, na = os.path.split(a)
    db, nb = os.path.split(b)
    return da == db and os.path.splitext(na)[0].lower() == os.path.splitext(nb)[0].lower()


def grouper_similaires(items, seuil):
    """items : liste de (chemin, entier 64 bits). Retourne les groupes (listes de chemins)."""
    items = sorted(items, key=lambda t: t[0])
    n = len(items)
    if n < 2:
        return []
    chemins = [c for c, _ in items]
    h = np.array([v for _, v in items], dtype=np.uint64)
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def union(i, j):
        if _meme_prise(chemins[i], chemins[j]):
            return
        ri, rj = find(i), find(j)
        if ri != rj:
            parent[ri] = rj

    # 1) photos voisines par nom de fichier (rafales)
    for k in range(1, min(40, n - 1) + 1):
        d = _popcount64(h[:-k] ^ h[k:])
        for i in np.nonzero(d <= seuil)[0]:
            union(int(i), int(i) + k)
    # 2) copies éloignées (autre dossier) : mêmes 16 bits sur l'une des 4 tranches
    sg = min(seuil, 3)
    for b in range(4):
        cle = ((h >> np.uint64(16 * b)) & np.uint64(0xFFFF)).astype(np.int64)
        ordre = np.argsort(cle, kind="stable")
        cs = cle[ordre]
        debut = 0
        while debut < n:
            fin = debut + 1
            while fin < n and cs[fin] == cs[debut]:
                fin += 1
            if 1 < fin - debut <= 300:
                idx = ordre[debut:fin]
                for a in range(len(idx) - 1):
                    d = _popcount64(h[idx[a]] ^ h[idx[a + 1:]])
                    for t in np.nonzero(d <= sg)[0]:
                        union(int(idx[a]), int(idx[a + 1 + t]))
            debut = fin
    groupes = {}
    for i in range(n):
        groupes.setdefault(find(i), []).append(chemins[i])
    return [g for g in groupes.values() if len(g) > 1]


def groupe_identique(groupe):
    """True si tous les fichiers du groupe sont strictement identiques (même contenu)."""
    try:
        if len({os.path.getsize(p) for p in groupe}) != 1:
            return False
        empreintes = set()
        for p in groupe:
            h = hashlib.blake2b(digest_size=16)
            with open(p, "rb") as f:
                for bloc in iter(lambda: f.read(1 << 20), b""):
                    h.update(bloc)
            empreintes.add(h.digest())
        return len(empreintes) == 1
    except Exception:
        return False


def lancer_doublons(dossier, seuil, q, stop):
    try:
        conn = ouvrir_db()
        prefixe = dossier.rstrip("\\/") + os.sep
        chemins = [p for (p,) in conn.execute("SELECT path FROM photos WHERE err=0")
                   if p.startswith(prefixe) and os.path.exists(p)]
        connus = {p: bytes(b) for p, b in conn.execute("SELECT path, dh FROM hashes")}
        todo = [p for p in chemins if p not in connus]
        q.put(("msg", f"Doublons : {len(todo)} photos à examiner…"))
        fait = 0
        if todo:
            nb = max(1, (os.cpu_count() or 2) - 1)
            with ProcessPoolExecutor(max_workers=nb) as ex:
                for debut in range(0, len(todo), 400):
                    if stop.is_set():
                        break
                    lot = todo[debut:debut + 400]
                    rows = []
                    for p, dh in ex.map(empreinte, lot, chunksize=8):
                        if dh is not None:
                            rows.append((p, dh))
                            connus[p] = dh
                    conn.executemany("INSERT OR REPLACE INTO hashes VALUES(?,?)", rows)
                    conn.commit()
                    fait += len(lot)
                    q.put(("prog", fait, len(todo), "Doublons"))
        conn.close()
        if stop.is_set():
            q.put(("fin", "Recherche de doublons interrompue (elle reprendra là où elle s'est arrêtée)."))
            return
        q.put(("msg", "Comparaison des photos…"))
        items = [(p, int.from_bytes(connus[p], "big")) for p in chemins if p in connus]
        groupes = grouper_similaires(items, seuil)
        q.put(("msg", "Vérification des copies strictement identiques…"))
        res = [(g, groupe_identique(g)) for g in groupes]
        res.sort(key=lambda t: (-len(t[0]), t[0][0]))
        q.put(("dup", res))
    except Exception as e:
        q.put(("fin", f"Erreur pendant la recherche de doublons : {e}"))


# --------------------------------------------------------------------------
# Retouche (non destructive : une copie JPEG est créée dans « Retouchees »)
# --------------------------------------------------------------------------
RETOUCHE_DEFAUT = {"niveaux": False, "ev": 0.0, "ombres": 0.0, "contraste": 0.0,
                   "saturation": 0.0, "nettete": 0.0, "rotation": 0}


def appliquer_retouche(im, p):
    im = im.convert("RGB")
    if p.get("niveaux"):
        im = ImageOps.autocontrast(im, cutoff=0.5)
    ev, om, ct = float(p.get("ev", 0)), float(p.get("ombres", 0)), float(p.get("contraste", 0))
    if ev or om or ct:
        a = np.asarray(im, dtype=np.float32) / 255.0
        if ev:
            a = a * (2.0 ** ev)
        a = np.clip(a, 0.0, 1.0)
        if om:
            a = a ** (2.0 ** (-om))
        if ct:
            a = np.clip((a - 0.5) * (1.0 + ct) + 0.5, 0.0, 1.0)
        im = Image.fromarray((a * 255.0 + 0.5).astype("uint8"))
    s = float(p.get("saturation", 0))
    if s:
        im = ImageEnhance.Color(im).enhance(max(0.0, 1.0 + s))
    n = float(p.get("nettete", 0))
    if n > 0:
        r = max(1.0, min(im.size) / 700.0 * 1.5)
        im = im.filter(ImageFilter.UnsharpMask(radius=r, percent=int(120 * n), threshold=2))
    rot = int(p.get("rotation", 0)) % 360
    if rot:
        im = im.rotate(-rot, expand=True)
    return im


def retouche_auto(im):
    """Réglages automatiques : exposition, ombres, contraste, couleurs, netteté."""
    pet = ImageOps.autocontrast(im.convert("RGB"), cutoff=0.5)
    pet.thumbnail((256, 256))
    moy = max(float(np.asarray(pet.convert("L"), dtype=np.float32).mean()), 1.0)
    ev = float(np.clip(math.log2(118.0 / moy) * 0.6, -1.0, 2.0))
    return {**RETOUCHE_DEFAUT, "niveaux": True, "ev": round(ev, 2),
            "ombres": 0.25 if moy < 100 else 0.0, "contraste": 0.08,
            "saturation": 0.08, "nettete": 0.5}


def charger_pleine_resolution(chemin):
    if os.path.splitext(chemin)[1].lower() in RAW_EXTS:
        if rawpy is None:
            raise RuntimeError("Le module rawpy n'est pas installé")
        with rawpy.imread(chemin) as raw:
            rgb = raw.postprocess(use_camera_wb=True, output_bps=8)
        return Image.fromarray(rgb), None
    exif = None
    with Image.open(chemin) as src:
        try:
            exif = src.getexif()
        except Exception:
            exif = None
        im = ImageOps.exif_transpose(src).convert("RGB")
    if exif is not None:
        try:
            exif[274] = 1  # orientation déjà appliquée
        except Exception:
            exif = None
    return im, exif


def chemin_retouche(chemin):
    dossier = os.path.join(os.path.dirname(chemin), "Retouchees")
    os.makedirs(dossier, exist_ok=True)
    base = os.path.splitext(os.path.basename(chemin))[0] + "_retouche"
    sortie = os.path.join(dossier, base + ".jpg")
    k = 2
    while os.path.exists(sortie):
        sortie = os.path.join(dossier, f"{base}_{k}.jpg")
        k += 1
    return sortie


def retoucher_fichier(arg):
    """arg = (chemin, réglages ou None pour automatique). Retourne (chemin, sortie, erreur)."""
    chemin, params = arg
    try:
        im, exif = charger_pleine_resolution(chemin)
        p = params if params is not None else retouche_auto(im)
        im = appliquer_retouche(im, p)
        sortie = chemin_retouche(chemin)
        try:
            if exif is not None:
                im.save(sortie, "JPEG", quality=95, exif=exif)
            else:
                im.save(sortie, "JPEG", quality=95)
        except Exception:
            im.save(sortie, "JPEG", quality=95)
        return chemin, sortie, ""
    except Exception as e:
        return chemin, "", str(e)


def lancer_retouche_lot(chemins, params, q, stop):
    try:
        total, fait, ok, erreurs = len(chemins), 0, 0, 0
        nb = max(1, min(3, (os.cpu_count() or 2) - 1))  # prudent : les grosses photos pèsent en mémoire
        with ProcessPoolExecutor(max_workers=nb) as ex:
            for debut in range(0, total, 12):
                if stop.is_set():
                    break
                lot = chemins[debut:debut + 12]
                for _, sortie, _ in ex.map(retoucher_fichier, [(c, params) for c in lot]):
                    if sortie:
                        ok += 1
                    else:
                        erreurs += 1
                fait += len(lot)
                q.put(("prog", fait, total, "Retouche"))
        q.put(("fin", f"Retouche terminée : {ok} copie(s) créée(s) dans le sous-dossier « Retouchees »"
                      + (f", {erreurs} erreur(s)" if erreurs else "")
                      + ". Cliquez sur ▶ Analyser pour les ajouter au tri. 🎨"))
    except Exception as e:
        q.put(("fin", f"Erreur de retouche : {e}"))


# --------------------------------------------------------------------------
# TRI INTELLIGENT — analyse avancée (qualité, composition, lumière, visages)
# --------------------------------------------------------------------------
AV_COLS = ["path", "ok", "bruit", "clip_haut", "clip_bas", "horizon", "horizon_conf", "lum_centre",
           "lum_bord", "bokeh", "fond", "bord", "chaleur", "nb_visages", "visage_max", "yeux_evalues",
           "yeux_fermes", "sourires", "visage_coupe", "sujet", "sujet_x", "sujet_y", "oeil_net", "nb_yeux",
           "plat", "ver", "af_x", "af_y", "sujet_af"]
VERSION_AVANCE = 3          # 3 = point AF de l'appareil + visages améliorés (les analyses v2 restent utilisables)
VERSION_MIN = 2


def estimer_bruit(g):
    """Écart-type du bruit (méthode d'Immerkaer, médiane pour ignorer les contours)."""
    if min(g.shape) < 8:
        return 0.0
    c = (g[:-2, :-2] - 2 * g[:-2, 1:-1] + g[:-2, 2:] - 2 * g[1:-1, :-2] + 4 * g[1:-1, 1:-1]
         - 2 * g[1:-1, 2:] + g[2:, :-2] - 2 * g[2:, 1:-1] + g[2:, 2:])
    return float(np.median(np.abs(c)) / (0.6745 * 6.0))


def _gradient(g, cible=512):
    pas = max(1, int(max(g.shape) // cible))
    gs = g[::pas, ::pas]
    if min(gs.shape) > 8:                       # léger flou : évite l'effet d'escalier des bords
        for _ in range(2):
            p = np.pad(gs, 1, mode="edge")
            gs = (p[:-2, :-2] + p[:-2, 1:-1] + p[:-2, 2:] + p[1:-1, :-2] + p[1:-1, 1:-1] + p[1:-1, 2:]
                  + p[2:, :-2] + p[2:, 1:-1] + p[2:, 2:]) / 9.0
    gx = gs[1:-1, 2:] - gs[1:-1, :-2]
    gy = gs[2:, 1:-1] - gs[:-2, 1:-1]
    return gx, gy, np.hypot(gx, gy)


def _boite(a, k):
    """Moyenne glissante k×k (image intégrale)."""
    p = np.pad(a, k // 2, mode="edge")
    c = np.cumsum(np.cumsum(p, axis=0), axis=1)
    c = np.pad(c, ((1, 0), (1, 0)))
    h, w = a.shape
    return (c[k:k + h, k:k + w] - c[:h, k:k + w] - c[k:k + h, :w] + c[:h, :w]) / float(k * k)


def estimer_horizon(g):
    """Inclinaison dominante des lignes presque horizontales : (degrés, confiance 0..1).
    Orientation locale (tenseur de structure) lissée, puis vote pondéré."""
    gx, gy, mag = _gradient(g)
    if float(mag.max()) < 20.0:
        return 0.0, 0.0
    k = 15
    jxx, jyy, jxy = _boite(gx * gx, k), _boite(gy * gy, k), _boite(gx * gy, k)
    theta = 0.5 * np.degrees(np.arctan2(2 * jxy, jxx - jyy))     # direction du gradient dominant
    force = np.sqrt((jxx - jyy) ** 2 + 4 * jxy ** 2)
    total = jxx + jyy
    ok = (force > 0.5 * total) & (total > 400.0)                   # zones nettement orientées
    dev = theta[ok]
    poids = force[ok]
    if dev.size < 30:
        return 0.0, 0.0
    # gradient vertical (theta ≈ ±90°) = ligne horizontale ; on passe à l'écart par rapport à l'horizontale
    dev = np.where(dev >= 0, dev - 90.0, dev + 90.0)
    sel = np.abs(dev) <= 20
    if sel.sum() < 30:
        return 0.0, 0.0
    hist, bords = np.histogram(dev[sel], bins=80, range=(-20, 20), weights=poids[sel])
    hs = np.convolve(hist, np.ones(5) / 5.0, mode="same")
    i = int(np.argmax(hs))
    centre = float((bords[i] + bords[i + 1]) / 2)
    conf = float(hs[max(0, i - 2):i + 3].sum() * 5 / max(float(poids.sum()), 1e-6))
    return centre, min(1.0, conf)


def zones_lumi(g):
    h, w = g.shape
    centre = float(g[int(h * .3):int(h * .7), int(w * .3):int(w * .7)].mean())
    y = np.arange(h)[:, None]
    x = np.arange(w)[None, :]
    df = np.minimum(np.minimum(y, h - 1 - y) / h, np.minimum(x, w - 1 - x) / w)
    return centre, float(g[df < 0.15].mean())


def estimer_bokeh(g):
    """log2(netteté du sujet / netteté du fond) : > 2 = fond nettement flou."""
    lap = _laplacien(np.ascontiguousarray(g, dtype=np.float32))
    n = 6
    th, tw = lap.shape[0] // n, lap.shape[1] // n
    if th < 4 or tw < 4:
        return 0.0
    t = np.array([[lap[i * th:(i + 1) * th, j * tw:(j + 1) * tw].var() for j in range(n)] for i in range(n)])
    sujet = float(np.sort(t[1:5, 1:5].ravel())[-4:].mean())
    fond = float(np.concatenate([t[0, :], t[-1, :], t[1:-1, 0], t[1:-1, -1]]).mean())
    return float(np.log2((sujet + 1.0) / (fond + 1.0)))


def estimer_fond_bord(g):
    """(densité de détails en périphérie, rapport d'énergie bord extrême / bord proche)."""
    _, _, mag = _gradient(g)
    h, w = mag.shape
    y = np.arange(h)[:, None]
    x = np.arange(w)[None, :]
    df = np.minimum(np.minimum(y, h - 1 - y) / h, np.minimum(x, w - 1 - x) / w)
    ring = df < 0.20
    outer = df < 0.06
    inner = (df >= 0.06) & (df < 0.20)
    fond = float((mag[ring] > 25).mean()) if ring.any() else 0.0
    bord = float((mag[outer].mean() + 1.0) / (mag[inner].mean() + 1.0)) if outer.any() and inner.any() else 1.0
    return fond, bord


_CASC = {}


def _cascades():
    if cv2 is None:
        return None
    if not _CASC:
        try:
            base = cv2.data.haarcascades
            for nom, f in (("face", "haarcascade_frontalface_default.xml"), ("oeil", "haarcascade_eye.xml"),
                           ("lunettes", "haarcascade_eye_tree_eyeglasses.xml"), ("sourire", "haarcascade_smile.xml")):
                c = cv2.CascadeClassifier(base + f)
                _CASC[nom] = None if c.empty() else c
        except Exception:
            _CASC["face"] = None
    return _CASC if _CASC.get("face") is not None else None


def _lap_lisse(g):
    """Laplacien d'une image légèrement lissée (le grain ne fausse plus la mesure de netteté)."""
    g = np.ascontiguousarray(g, dtype=np.float32)
    if cv2 is not None:
        g = cv2.GaussianBlur(g, (0, 0), 1.2)
    else:
        for _ in range(2):
            p = np.pad(g, 1, mode="edge")
            g = (p[:-2, :-2] + p[:-2, 1:-1] + p[:-2, 2:] + p[1:-1, :-2] + p[1:-1, 1:-1] + p[1:-1, 2:]
                 + p[2:, :-2] + p[2:, 1:-1] + p[2:, 2:]) / 9.0
    return _laplacien(g)


# ---- point d'autofocus enregistré par le boîtier (Nikon, MakerNote « AFInfo2 »)
_TAILLES_TIFF = {1: 1, 2: 1, 3: 2, 4: 4, 5: 8, 6: 1, 7: 1, 8: 2, 9: 4, 10: 8, 11: 4, 12: 8, 13: 4}
# version -> (largeur image, hauteur image, x, y, largeur zone, hauteur zone) ; décalages en octets (ExifTool)
AF_DISPOSITIONS = {"0100": (16, 18, 20, 22, 24, 26), "0101": (70, 72, 74, 76, 78, 80),
                   "0300": (42, 44, 46, 48, 50, 52), "0400": (62, 64, 66, 68, 70, 72)}


def _ifd(donnees, base, off, ordre):
    """Entrées d'un IFD TIFF contenu dans « donnees » : {tag: (type, nombre, champ_valeur_offset)}."""
    out = {}
    try:
        n = struct.unpack(ordre + "H", donnees[base + off:base + off + 2])[0]
        for k in range(min(n, 500)):
            e = base + off + 2 + 12 * k
            tag, typ, cnt = struct.unpack(ordre + "HHI", donnees[e:e + 8])
            out[tag] = (typ, cnt, e + 8)
    except Exception:
        pass
    return out


def _donnees_tag(donnees, base, entree, ordre):
    typ, cnt, pos = entree
    taille = _TAILLES_TIFF.get(typ, 1) * cnt
    if taille <= 4:
        return donnees[pos:pos + taille]
    off = struct.unpack(ordre + "I", donnees[pos:pos + 4])[0]
    return donnees[base + off:base + off + taille]


def decoder_af_nikon(bloc, ordre):
    """AFInfo2 -> (cx, cy, largeur, hauteur) en fractions de l'image, ou None."""
    if len(bloc) < 20:
        return None
    version = bloc[:4].decode("ascii", "ignore")
    disp = AF_DISPOSITIONS.get(version)
    if not disp or len(bloc) < max(disp) + 2:
        return None
    iw, ih, x, y, aw, ah = (struct.unpack(ordre + "H", bloc[o:o + 2])[0] for o in disp)
    if iw < 100 or ih < 100 or not (0 < x < iw and 0 < y < ih):
        return None
    return (x / iw, y / ih, max(aw, 0) / iw, max(ah, 0) / ih)


def _makernote_nikon(donnees, mn_off, mn_taille, ordre_ext):
    mn = donnees[mn_off:mn_off + mn_taille]
    if mn[:6] != b"Nikon\x00" or len(mn) < 20:
        return None
    base = 10
    ordre = "<" if mn[base:base + 2] == b"II" else ">"
    ifd_off = struct.unpack(ordre + "I", mn[base + 4:base + 8])[0]
    ent = _ifd(mn, base, ifd_off, ordre)
    if 0x00B7 not in ent:
        return None
    return decoder_af_nikon(_donnees_tag(mn, base, ent[0x00B7], ordre), ordre)


def lire_af(chemin):
    """Point d'autofocus utilisé par l'appareil (Nikon NEF ou JPEG) : (cx, cy, largeur, hauteur) ou None.
    Ne lit que l'en-tête du fichier ; renvoie None si le format n'est pas reconnu."""
    try:
        with open(chemin, "rb") as f:
            tete = f.read(12)
            f.seek(0)
            if tete[:2] in (b"II", b"MM"):                       # NEF / DNG / TIFF
                ordre = "<" if tete[:2] == b"II" else ">"
                donnees = f.read(4 * 1024 * 1024)                # les IFD sont dans les premiers Mo
                ifd0 = struct.unpack(ordre + "I", donnees[4:8])[0]
                e0 = _ifd(donnees, 0, ifd0, ordre)
                if 0x8769 not in e0:
                    return None
                exif_off = struct.unpack(ordre + "I", donnees[e0[0x8769][2]:e0[0x8769][2] + 4])[0]
                ee = _ifd(donnees, 0, exif_off, ordre)
                if 0x927C not in ee:
                    return None
                typ, cnt, pos = ee[0x927C]
                off = struct.unpack(ordre + "I", donnees[pos:pos + 4])[0]
                if off + cnt > len(donnees):
                    f.seek(off)
                    return _makernote_nikon(f.read(cnt), 0, cnt, ordre)
                return _makernote_nikon(donnees, off, cnt, ordre)
            if tete[:2] == b"\xff\xd8":                           # JPEG : via l'EXIF de Pillow
                with Image.open(chemin) as im:
                    ex = im.getexif()
                    mn = ex.get_ifd(0x8769).get(0x927C)
                if isinstance(mn, (bytes, bytearray)):
                    return _makernote_nikon(bytes(mn), 0, len(mn), ">")
    except Exception:
        return None
    return None


def sujet_au_point_af(g, af, plancher):
    """Netteté (corrigée) dans la zone autofocus de l'appareil."""
    g = np.ascontiguousarray(g, dtype=np.float32)
    h, w = g.shape
    cx, cy, aw, ah = af
    demi_w = max(0.04, min(0.15, aw * 0.75 if aw else 0.07)) * w
    demi_h = max(0.04, min(0.15, ah * 0.75 if ah else 0.07)) * h
    x0, x1 = int(max(0, cx * w - demi_w)), int(min(w, cx * w + demi_w))
    y0, y1 = int(max(0, cy * h - demi_h)), int(min(h, cy * h + demi_h))
    if x1 - x0 < 12 or y1 - y0 < 12:
        return None
    bloc = g[y0:y1, x0:x1]
    return float(_comp(_lap_lisse(g)[y0:y1, x0:x1].var(), bloc.mean(), plancher))


# ---- détection de visages améliorée (YuNet, modèle OpenCV téléchargé une fois)
URL_MODELE_VISAGE = ("https://huggingface.co/opencv/opencv_zoo/resolve/main/models/face_detection_yunet/"
                     "face_detection_yunet_2023mar.onnx?download=true")
CHEMIN_MODELE_VISAGE = Path.home() / "TrieurPhotos" / "modeles" / "face_detection_yunet_2023mar.onnx"
_YUNET = {}


def telecharger_modele_visage(q=None):
    """Télécharge le modèle (≈ 230 Ko) si absent. Retourne True si disponible."""
    if CHEMIN_MODELE_VISAGE.exists() and CHEMIN_MODELE_VISAGE.stat().st_size > 100000:
        return True
    try:
        CHEMIN_MODELE_VISAGE.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(URL_MODELE_VISAGE, timeout=30) as r:
            data = r.read()
        if len(data) < 100000:
            return False
        CHEMIN_MODELE_VISAGE.write_bytes(data)
        return True
    except Exception:
        return False


def _yunet():
    if cv2 is None or not hasattr(cv2, "FaceDetectorYN"):
        return None
    if "d" not in _YUNET:
        try:
            ok = CHEMIN_MODELE_VISAGE.exists() and CHEMIN_MODELE_VISAGE.stat().st_size > 100000
            _YUNET["d"] = cv2.FaceDetectorYN.create(str(CHEMIN_MODELE_VISAGE), "", (320, 320), 0.6, 0.3, 500) if ok else None
        except Exception:
            _YUNET["d"] = None
    return _YUNET["d"]


def _oeil_ouvert(gris8, cx, cy, cote, cas):
    """Heuristique : œil ouvert si un œil est détecté autour du repère, ou si la tache sombre est assez haute."""
    h, w = gris8.shape
    r = int(cote * 0.6)
    x0, y0, x1, y1 = max(0, int(cx) - r), max(0, int(cy) - r), min(w, int(cx) + r), min(h, int(cy) + r)
    roi = gris8[y0:y1, x0:x1]
    if roi.shape[0] < 12 or roi.shape[1] < 12:
        return None
    for nom in ("oeil", "lunettes"):
        c = cas.get(nom) if cas else None
        if c is not None and len(c.detectMultiScale(roi, 1.1, 3, minSize=(max(8, int(cote * 0.3)),) * 2)) > 0:
            return True
    seuil, masque = cv2.threshold(roi, 0, 255, cv2.THRESH_BINARY_INV + cv2.THRESH_OTSU)
    n, lab, stats, _ = cv2.connectedComponentsWithStats(masque)
    if n <= 1:
        return False
    k = 1 + int(np.argmax(stats[1:, cv2.CC_STAT_AREA]))
    bw, bh = stats[k, cv2.CC_STAT_WIDTH], stats[k, cv2.CC_STAT_HEIGHT]
    return bool(bw > 0 and bh / float(bw) >= 0.38)


def analyser_visages_yunet(im, plancher, det):
    gris = np.asarray(im.convert("L"))
    h, w = gris.shape
    bgr = cv2.cvtColor(np.asarray(im.convert("RGB")), cv2.COLOR_RGB2BGR)
    det.setInputSize((w, h))
    _, faces = det.detect(bgr)
    res = {"nb_visages": 0, "visage_max": 0.0, "yeux_evalues": 0, "yeux_fermes": 0, "sourires": 0,
           "visage_coupe": 0, "oeil_net": -1.0, "nb_yeux": 0}
    if faces is None:
        return res
    g8 = cv2.equalizeHist(gris)
    gf = gris.astype(np.float32)
    cas = _cascades() or {}
    res["nb_visages"] = len(faces)
    for f in faces:
        x, y, fw, fh = [float(v) for v in f[:4]]
        res["visage_max"] = max(res["visage_max"], fw / w)
        if x <= 0.01 * w or y <= 0.01 * h or x + fw >= 0.99 * w or y + fh >= 0.99 * h:
            res["visage_coupe"] += 1
        if fw < 40:
            continue
        yeux = [(float(f[4]), float(f[5])), (float(f[6]), float(f[7]))]
        ouverts = 0
        for ex, ey in yeux:
            etat = _oeil_ouvert(g8, ex, ey, fw * 0.28, cas)
            if etat:
                ouverts += 1
            r = int(fw * 0.14)
            bloc = gf[max(0, int(ey) - r):int(ey) + r, max(0, int(ex) - r):int(ex) + r]
            if bloc.shape[0] >= 8 and bloc.shape[1] >= 8:
                res["oeil_net"] = max(res["oeil_net"], float(_comp(_lap_lisse(bloc).var(), bloc.mean(), plancher)))
        res["yeux_evalues"] += 1
        res["nb_yeux"] = max(res["nb_yeux"], ouverts)
        if ouverts == 0:
            res["yeux_fermes"] += 1
        sc = cas.get("sourire")
        if sc is not None:
            bx, by = int(max(0, x)), int(y + 0.62 * fh)
            roi = g8[by:int(min(h, y + fh)), bx:int(min(w, x + fw))]
            if roi.size and len(sc.detectMultiScale(roi, 1.7, 22, minSize=(max(10, int(fw // 4)), max(6, int(fw // 8))))) > 0:
                res["sourires"] += 1
    return res


def calibrer(echantillon):
    """echantillon : [(score, 'nette' | 'passable' | 'ratee')]. Retourne (seuil_selection, seuil_rate) ou None."""
    pts = [(float(sc), l) for sc, l in echantillon if l in ("nette", "passable", "ratee")]
    if len(pts) < 6 or not any(l == "nette" for _, l in pts) or not any(l == "ratee" for _, l in pts):
        return None
    vals = sorted({round(sc, 1) for sc, _ in pts})
    cand = [vals[0] - 1] + [(a + b) / 2.0 for a, b in zip(vals, vals[1:])] + [vals[-1] + 1]

    def meilleur(pred_pos):
        best, bt = -1, cand[0]
        for t in cand:
            ok = sum(1 for sc, l in pts if pred_pos(sc, t, l))
            if ok > best or (ok == best and abs(t - 50) < abs(bt - 50)):
                best, bt = ok, t
        return bt
    keep = meilleur(lambda sc, t, l: (sc >= t) == (l == "nette"))
    rate = meilleur(lambda sc, t, l: (sc < t) == (l == "ratee"))
    keep = int(round(min(max(keep, 5), 95)))
    rate = int(round(min(max(rate, 2), keep - 1)))
    return keep, rate


def _comp(v, moyenne, plancher):
    """Netteté locale corrigée : retire le plancher de bruit de l'image et compense l'exposition."""
    v = max(float(v), 0.0)
    v -= min(0.9 * plancher, 0.5 * v)
    gain = min(1.5, max(0.2, max(float(moyenne), 25.0) / 128.0))
    return v / (gain * gain)


def nettete_sujet(g, sigma=0.0):
    """Netteté du SUJET : meilleur bloc de l'image (grille 12×12), corrigé du bruit et de l'exposition.
    Retourne (valeur, x, y, plancher de bruit) ; x, y = centre du sujet en fraction de l'image."""
    g = np.ascontiguousarray(g, dtype=np.float32)
    h, w = g.shape
    n = 12
    th, tw = h // n, w // n
    if th < 6 or tw < 6:
        return 0.0, 0.5, 0.5, 0.0
    lap = _lap_lisse(g)
    V = np.zeros((n, n))
    M = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            sl = (slice(i * th, (i + 1) * th), slice(j * tw, (j + 1) * tw))
            V[i, j], M[i, j] = lap[sl].var(), g[sl].mean()
    plancher = float(np.percentile(V, 10))
    t = np.vectorize(lambda v, m: _comp(v, m, plancher))(V, M)
    b = (t[:-1, :-1] + t[1:, :-1] + t[:-1, 1:] + t[1:, 1:]) / 4.0
    i, j = np.unravel_index(int(np.argmax(b)), b.shape)
    return float(b[i, j]), float((j + 1) * tw / w), float((i + 1) * th / h), plancher


def zones_plates(g):
    """Part de l'image faite de zones parfaitement unies (documents, captures d'écran, fonds blancs)."""
    h, w = g.shape
    n = 16
    th, tw = h // n, w // n
    if th < 4 or tw < 4:
        return 0.0
    plat = sum(1 for i in range(n) for j in range(n)
               if g[i * th:(i + 1) * th, j * tw:(j + 1) * tw].std() < 1.5)
    return plat / float(n * n)


def analyser_visages(im, sigma=0.0):
    det = _yunet()
    if det is not None:
        try:
            return analyser_visages_yunet(im, sigma, det)
        except Exception:
            pass
    return analyser_visages_haar(im, sigma)


def analyser_visages_haar(im, sigma=0.0):
    """Visages, yeux (probablement fermés si non détectés), sourires. nb_visages = -1 si non évalué."""
    vide = {"nb_visages": -1, "visage_max": 0.0, "yeux_evalues": 0, "yeux_fermes": 0, "sourires": 0,
            "visage_coupe": 0, "oeil_net": -1.0, "nb_yeux": 0}
    cas = _cascades()
    if cas is None:
        return vide
    gris = np.asarray(im.convert("L"))
    g8 = cv2.equalizeHist(gris)
    gf = gris.astype(np.float32)
    h, w = g8.shape
    mini = max(30, w // 18)
    faces = cas["face"].detectMultiScale(g8, scaleFactor=1.1, minNeighbors=6, minSize=(mini, mini))
    res = dict(vide, nb_visages=len(faces))
    for (x, y, fw, fh) in faces:
        res["visage_max"] = max(res["visage_max"], float(fw) / w)
        if x <= 0.01 * w or y <= 0.01 * h or x + fw >= 0.99 * w or y + fh >= 0.99 * h:
            res["visage_coupe"] += 1
        if fw < 60:
            continue
        roi = g8[y + int(.15 * fh):y + int(.55 * fh), x:x + fw]
        petit = (max(8, fw // 12),) * 2
        yeux = cas["oeil"].detectMultiScale(roi, 1.1, 5, minSize=petit) if cas.get("oeil") is not None else []
        if len(yeux) == 0 and cas.get("lunettes") is not None:
            yeux = cas["lunettes"].detectMultiScale(roi, 1.1, 5, minSize=petit)
        res["yeux_evalues"] += 1
        if len(yeux) == 0:
            res["yeux_fermes"] += 1
        res["nb_yeux"] = max(res["nb_yeux"], len(yeux))
        for (ex_, ey_, ew_, eh_) in list(yeux)[:2]:
            X0, Y0 = x + ex_, y + int(.15 * fh) + ey_
            bloc = gf[Y0:Y0 + eh_, X0:X0 + ew_]
            if bloc.shape[0] >= 6 and bloc.shape[1] >= 6:
                v = _comp(_lap_lisse(bloc).var(), bloc.mean(), sigma)
                res["oeil_net"] = max(res["oeil_net"], float(v))
        if cas.get("sourire") is not None:
            roi2 = g8[y + int(.6 * fh):y + fh, x:x + fw]
            sm = cas["sourire"].detectMultiScale(roi2, 1.7, 22, minSize=(max(10, fw // 4), max(6, fw // 8)))
            if len(sm) > 0:
                res["sourires"] += 1
    return res


def analyse_avancee(chemin):
    res = dict.fromkeys(AV_COLS, 0)
    res["path"] = chemin
    res["nb_visages"] = -1
    res["af_x"] = res["af_y"] = res["sujet_af"] = None
    try:
        im = ouvrir_image(chemin, 1024, "RGB")
        a = np.asarray(im, dtype=np.float32)
        g = 0.299 * a[..., 0] + 0.587 * a[..., 1] + 0.114 * a[..., 2]
        if min(g.shape) >= 32:
            res["bruit"] = estimer_bruit(g)
            res["clip_haut"] = float((g >= 250).mean() * 100)
            res["clip_bas"] = float((g <= 5).mean() * 100)
            res["horizon"], res["horizon_conf"] = estimer_horizon(g)
            res["lum_centre"], res["lum_bord"] = zones_lumi(g)
            res["bokeh"] = estimer_bokeh(g)
            res["fond"], res["bord"] = estimer_fond_bord(g)
            res["chaleur"] = float(np.log2((a[..., 0].mean() + 1.0) / (a[..., 2].mean() + 1.0)))
            res["sujet"], res["sujet_x"], res["sujet_y"], plancher = nettete_sujet(g, res["bruit"])
            res["plat"] = zones_plates(g)
            res.update(analyser_visages(im, plancher))
            af = lire_af(chemin)
            if af:
                res["af_x"], res["af_y"] = af[0], af[1]
                res["sujet_af"] = sujet_au_point_af(g, af, plancher)
            res["ver"] = VERSION_AVANCE
            res["ok"] = 1
    except Exception:
        res["ok"] = 0
    res["ver"] = VERSION_AVANCE          # même en cas d'échec : photo traitée, on ne la réanalyse pas sans fin
    return tuple(res[c] for c in AV_COLS)


def lancer_avance(dossier, q, stop):
    try:
        conn = ouvrir_db()
        prefixe = dossier.rstrip("\\/") + os.sep
        deja = {p for (p,) in conn.execute("SELECT path FROM avance WHERE ver>=?", (VERSION_AVANCE,))}
        todo = [p for (p,) in conn.execute("SELECT path FROM photos WHERE err=0")
                if p.startswith(prefixe) and p not in deja and os.path.exists(p)]
        if todo and cv2 is not None and hasattr(cv2, "FaceDetectorYN") and not CHEMIN_MODELE_VISAGE.exists():
            q.put(("msg", "Téléchargement du détecteur de visages (une seule fois, ≈ 230 Ko)…"))
            telecharger_modele_visage()
        q.put(("msg", f"Analyse avancée : {len(todo)} photos à examiner…"))
        fait = 0
        if todo:
            nb = max(1, (os.cpu_count() or 2) - 1)
            marques = ",".join("?" * len(AV_COLS))
            noms_cols = ",".join(AV_COLS)
            with ProcessPoolExecutor(max_workers=nb) as ex:
                for debut in range(0, len(todo), 200):
                    if stop.is_set():
                        break
                    lot = todo[debut:debut + 200]
                    rows = list(ex.map(analyse_avancee, lot, chunksize=4))
                    conn.executemany(f"INSERT OR REPLACE INTO avance({noms_cols}) VALUES({marques})", rows)
                    conn.commit()
                    fait += len(lot)
                    q.put(("prog", fait, len(todo), "Analyse avancée"))
        conn.close()
        q.put(("fin", "Analyse avancée interrompue (reprise possible)." if stop.is_set()
               else "Analyse avancée terminée. 🔬"))
    except Exception as e:
        q.put(("fin", f"Erreur pendant l'analyse avancée : {e}"))


# --------------------------------------------------------------------------
# TRI INTELLIGENT — métadonnées (date de prise de vue, boîtier, objectif)
# --------------------------------------------------------------------------
def _num(v, defaut=0.0):
    try:
        if isinstance(v, (tuple, list)):
            v = v[0]
        return float(v)
    except Exception:
        return defaut


def nom_boitier(marque, modele):
    marque, modele = (marque or "").strip(), (modele or "").strip()
    mq = marque.split()[0] if marque else ""
    if modele and mq and not modele.upper().startswith(mq.upper()):
        return f"{mq} {modele}".strip()
    return modele or marque


def lire_meta(chemin):
    """(date ISO, marque, modèle, objectif, iso, focale, ouverture, vitesse, source de la date)."""
    ex, ifd = {}, {}
    try:
        with Image.open(chemin) as im:
            ex = im.getexif()
            try:
                ifd = ex.get_ifd(0x8769)
            except Exception:
                ifd = {}
    except Exception:
        pass

    def val(tag):
        v = ifd.get(tag) if ifd else None
        return v if v is not None else (ex.get(tag) if ex else None)

    date, source = "", ""
    brut = val(0x9003) or val(0x9004) or val(0x0132)
    if brut:
        try:
            date = datetime.strptime(str(brut).replace("\x00", "").strip()[:19],
                                     "%Y:%m:%d %H:%M:%S").strftime("%Y-%m-%d %H:%M:%S")
            source = "exif"
        except Exception:
            date = ""
    if not date:
        try:
            date = datetime.fromtimestamp(os.path.getmtime(chemin)).strftime("%Y-%m-%d %H:%M:%S")
            source = "fichier"
        except Exception:
            date, source = "", "aucune"
    clean = lambda v: str(v or "").replace("\x00", "").strip()
    return (chemin, date, clean(val(0x010F)), clean(val(0x0110)), clean(val(0xA434)),
            int(_num(val(0x8827))), _num(val(0x920A)), _num(val(0x829D)), _num(val(0x829A)), source)


def lancer_meta(dossier, q, stop):
    try:
        conn = ouvrir_db()
        prefixe = dossier.rstrip("\\/") + os.sep
        deja = {p for (p,) in conn.execute("SELECT path FROM meta")}
        todo = [p for (p,) in conn.execute("SELECT path FROM photos")
                if p.startswith(prefixe) and p not in deja and os.path.exists(p)]
        q.put(("msg", f"Lecture des métadonnées : {len(todo)} photos…"))
        fait = 0
        with ThreadPoolExecutor(max_workers=8) as ex:
            for debut in range(0, len(todo), 500):
                if stop.is_set():
                    break
                lot = todo[debut:debut + 500]
                conn.executemany("INSERT OR REPLACE INTO meta VALUES(?,?,?,?,?,?,?,?,?,?)",
                                 list(ex.map(lire_meta, lot)))
                conn.commit()
                fait += len(lot)
                q.put(("prog", fait, max(1, len(todo)), "Métadonnées"))
        conn.close()
        q.put(("fin", "Lecture des métadonnées interrompue." if stop.is_set()
               else "Métadonnées lues (dates, boîtiers, objectifs). 📷"))
    except Exception as e:
        q.put(("fin", f"Erreur de lecture des métadonnées : {e}"))


def resumer_meta(meta):
    """Listes (valeur, nombre) des boîtiers, objectifs et années, de la plus fréquente à la plus rare."""
    b, o, a = Counter(), Counter(), Counter()
    for m in meta.values():
        bt = nom_boitier(m["marque"], m["modele"])
        if bt:
            b[bt] += 1
        if m["objectif"]:
            o[m["objectif"]] += 1
        if m["date"]:
            a[m["date"][:4]] += 1
    return b.most_common(), o.most_common(), sorted(a.items())


# --------------------------------------------------------------------------
# TRI INTELLIGENT — reconnaissance par IA (CLIP « zero-shot »)
# --------------------------------------------------------------------------
SUJETS = OrderedDict([
    ("portrait", ("Portraits", ["a portrait photo of a person", "a close-up photo of a person's face"])),
    ("groupe", ("Groupes de personnes", ["a photo of a group of people", "a group photo of several people"])),
    ("cosplay", ("Cosplay / costumes", ["a photo of a person wearing a cosplay costume",
                                         "a person in a fantasy costume or a disguise"])),
    ("evenement", ("Événements / foule", ["a photo of a crowd at an event", "a photo of a concert or a party",
                                           "a photo of a public event or a festival"])),
    ("animal", ("Animaux (mammifères)", ["a photo of a mammal animal", "a photo of a dog", "a photo of a cat",
                                         "a photo of a horse", "a photo of a wild animal"])),
    ("oiseau", ("Oiseaux", ["a photo of a bird", "a photo of a bird in flight"])),
    ("paysage", ("Paysages", ["a landscape photo of nature", "a photo of mountains, a lake or a forest",
                               "a scenic view"])),
    ("architecture", ("Architecture / ville", ["a photo of a building or architecture", "a street photo in a city"])),
    ("nuit", ("Photos de nuit", ["a night photo of city lights", "a photo taken at night"])),
    ("fleur", ("Fleurs / macro / insectes", ["a macro photo of a flower", "a close-up photo of a plant or an insect"])),
    ("nourriture", ("Nourriture", ["a photo of food on a plate"])),
    ("vehicule", ("Véhicules", ["a photo of a car or a vehicle"])),
    ("sport", ("Sport / action", ["a photo of a sports action", "a photo of a person running or jumping"])),
    ("autre", ("Autre (documents, captures…)", ["a screenshot or a document", "an abstract picture"])),
])
CATS_SUJETS = {k: v[1] for k, v in SUJETS.items()}
CATS_ESTH = {"beau": ["a beautiful, professional, award-winning photograph",
                      "a stunning photograph with great lighting and composition"],
             "banal": ["a boring snapshot with poor composition", "a blurry, badly exposed low quality photo"]}
CATS_PERSONNE = {"personne": ["a photo of a person", "a portrait of a person"],
                 "sans": ["a photo of a landscape or an object with no people", "a photo of an animal"]}
CATS_YEUX = {"fermes": ["a close-up portrait of a person with closed eyes", "a person with eyes shut"],
             "ouverts": ["a close-up portrait of a person with open eyes looking at the camera",
                         "a person with eyes wide open"]}
CATS_EXPR = {"rire": ["a person laughing", "a person with a big smile"],
             "neutre": ["a person with a serious neutral face"],
             "triste": ["a sad person", "a person crying"]}
GROUPES_PROMPTS = {"sujets": CATS_SUJETS, "esth": CATS_ESTH, "personne": CATS_PERSONNE,
                   "yeux": CATS_YEUX, "expr": CATS_EXPR}


def obtenir_textes(prompts):
    """Vecteurs IA des phrases (calculés une fois, gardés en cache dans la base)."""
    conn = ouvrir_db()
    connus = {l: np.frombuffer(b, dtype=np.float32) for l, b in conn.execute("SELECT label, vec FROM textes")}
    manquants = [p for p in dict.fromkeys(prompts) if p not in connus]
    if manquants:
        from fastembed import TextEmbedding
        DOSSIER_MODELES.mkdir(parents=True, exist_ok=True)
        modele = TextEmbedding(model_name=MODELE_TEXTE, cache_dir=str(DOSSIER_MODELES))
        vecs = list(modele.embed(manquants))
        rows = [(p, _norme(v).tobytes()) for p, v in zip(manquants, vecs)]
        conn.executemany("INSERT OR REPLACE INTO textes VALUES(?,?)", rows)
        conn.commit()
        for p, b in rows:
            connus[p] = np.frombuffer(b, dtype=np.float32)
    conn.close()
    return {p: connus[p] for p in prompts}


def probas_categories(M, textes, cats):
    """Probabilité (0..1) de chaque catégorie pour chaque photo (softmax sur les catégories)."""
    noms = list(cats)
    logits = np.empty((M.shape[0], len(noms)), dtype=np.float32)
    for k, n in enumerate(noms):
        T = np.stack([textes[p] for p in cats[n]])
        logits[:, k] = (M @ T.T).max(axis=1) * 100.0
    logits -= logits.max(axis=1, keepdims=True)
    P = np.exp(logits)
    P /= P.sum(axis=1, keepdims=True)
    return noms, P


# --------------------------------------------------------------------------
# TRI INTELLIGENT — catalogue des filtres (7 sections) et calcul
# --------------------------------------------------------------------------
SECTIONS_TRI = [
    ("qualite", "1 · Qualité technique", "Flou, netteté, exposition, bruit et récupérabilité."),
    ("visages", "2 · Visages", "Yeux fermés, clignements, visages cachés, expressions et sourires."),
    ("doublons", "3 · Doublons et rafales", "Comparaison, regroupement et sélection de la meilleure image."),
    ("composition", "4 · Composition", "Cadrage, horizon, arrière-plan et éléments parasites."),
    ("esthetique", "5 · Esthétique", "Lumière, bokeh, contre-jour et potentiel artistique."),
    ("sujets", "6 · Reconnaissance des sujets", "Portraits, animaux, oiseaux, paysages, cosplay et événements."),
    ("organisation", "7 · Organisation", "Classement chronologique et identification du matériel utilisé."),
]

# id, section, titre, aide, besoins ("avance", "ia", "meta", "dup")
FILTRES_LISTE = [
    ("q_floue", "qualite", "Floues", "Netteté très faible (seuils réglables dans ⚙ Réglages).", ()),
    ("q_peu", "qualite", "Peu nettes", "Netteté moyenne : à vérifier.", ()),
    ("q_nette", "qualite", "Nettes", "Les plus nettes en premier.", ()),
    ("q_sombre", "qualite", "Sous-exposées", "Photos sombres mais encore exploitables.", ()),
    ("q_sur", "qualite", "Surexposées", "Photos très claires.", ()),
    ("q_clip", "qualite", "Hautes lumières brûlées", "Plus de 3 % de blanc pur (détails perdus).", ("avance",)),
    ("q_bouchees", "qualite", "Ombres bouchées", "Plus de 25 % de noir pur.", ("avance",)),
    ("q_bruit", "qualite", "Bruitées", "Grain / bruit numérique élevé (haut ISO).", ("avance",)),
    ("q_plate", "qualite", "Contraste faible", "Photos plates, voilées ou brumeuses.", ()),
    ("q_recup", "qualite", "Récupérables", "Sombres ou claires mais récupérables en retouche (bruit acceptable).", ("avance",)),
    ("q_irrec", "qualite", "Irrécupérables", "Trop sombres pour être sauvées.", ()),
    ("v_avec", "visages", "Avec visage(s)", "Au moins un visage de face détecté.", ("avance",)),
    ("v_sans", "visages", "Sans visage", "Aucun visage de face détecté.", ("avance",)),
    ("v_portrait", "visages", "Portraits (1 visage)", "Un seul visage de taille notable.", ("avance",)),
    ("v_groupe", "visages", "Groupes (3 visages ou +)", "Photos de groupe.", ("avance",)),
    ("v_yeux", "visages", "Yeux fermés probables", "Visage sans yeux détectés (clignement, yeux clos… ou visage de trois quarts).", ("avance",)),
    ("v_yeux_ia", "visages", "Yeux fermés (IA)", "Estimation par l'IA sur les portraits.", ("avance", "ia")),
    ("v_sourire", "visages", "Sourires détectés", "Au moins un visage qui sourit.", ("avance",)),
    ("v_serieux", "visages", "Visages sérieux", "Visage(s) sans sourire détecté.", ("avance",)),
    ("v_rire_ia", "visages", "Rires / grands sourires (IA)", "Expression joyeuse estimée par l'IA.", ("avance", "ia")),
    ("v_cache", "visages", "Visages cachés / de dos (IA)", "Personnes sur la photo mais aucun visage de face.", ("avance", "ia")),
    ("d_groupes", "doublons", "Tous les groupes", "Copies et rafales regroupées.", ("dup",)),
    ("d_exacts", "doublons", "Copies identiques", "Fichiers strictement identiques.", ("dup",)),
    ("d_meilleures", "doublons", "Les meilleures de chaque groupe", "La plus nette de chaque groupe (RAW préféré à égalité).", ("dup",)),
    ("d_moins", "doublons", "Les moins bonnes de chaque groupe", "Candidates à la suppression.", ("dup",)),
    ("c_horizon", "composition", "Horizon penché", "Ligne d'horizon inclinée d'au moins 1,5° (probable).", ("avance",)),
    ("c_fond", "composition", "Arrière-plan chargé", "Beaucoup de détails en périphérie, fond non flou.", ("avance",)),
    ("c_parasites", "composition", "Éléments parasites en bordure", "Objets ou lignes marqués sur les bords (probable).", ("avance",)),
    ("c_coupe", "composition", "Visage coupé par le cadre", "Un visage touche le bord de l'image.", ("avance",)),
    ("c_propre", "composition", "Compositions propres", "Nettes, horizon droit, fond calme, rien ne dépasse.", ("avance",)),
    ("e_contrejour", "esthetique", "Contre-jour", "Bords plus lumineux que le centre.", ("avance",)),
    ("e_silhouette", "esthetique", "Silhouettes", "Sujet sombre devant un fond lumineux.", ("avance",)),
    ("e_bokeh", "esthetique", "Bokeh / fond flou", "Sujet net, arrière-plan nettement flou.", ("avance",)),
    ("e_doree", "esthetique", "Lumière chaude (heure dorée)", "Tons chauds avec un bon contraste.", ("avance",)),
    ("e_potentiel", "esthetique", "Potentiel artistique (IA)", "Les photos que l'IA juge les plus réussies.", ("ia",)),
    ("e_faible", "esthetique", "Faible intérêt (IA)", "Photos que l'IA juge banales ou ratées.", ("ia",)),
] + [(f"s_{k}", "sujets", v[0], "Reconnu par l'IA (probabilité d'au moins 40 %).", ("ia",)) for k, v in SUJETS.items()] + [
    ("o_chrono", "organisation", "Ordre chronologique", "Toutes les photos de la plus ancienne à la plus récente.", ("meta",)),
    ("o_sansdate", "organisation", "Sans date de prise de vue", "Date issue du fichier et non de l'appareil.", ("meta",)),
]
FILTRES = OrderedDict((f[0], {"section": f[1], "titre": f[2], "aide": f[3], "besoins": f[4]}) for f in FILTRES_LISTE)
FILTRES["o_boitier"] = {"section": "organisation", "titre": "Un boîtier", "aide": "", "besoins": ("meta",)}
FILTRES["o_objectif"] = {"section": "organisation", "titre": "Un objectif", "aide": "", "besoins": ("meta",)}
FILTRES["o_annee"] = {"section": "organisation", "titre": "Une année", "aide": "", "besoins": ("meta",)}
SEUIL_BRUIT, SEUIL_CLIP, SEUIL_BOUCHEES = 4.0, 3.0, 25.0


def choisir_meilleur(membres):
    """Parmi des lignes de la table photos, celle à garder : la plus nette (RAW puis taille à égalité)."""
    def cle(r):
        return (round(r["nettete"] / 10.0), os.path.splitext(r["path"])[1].lower() in RAW_EXTS, r["size"])
    return max(membres, key=cle)


def calculer_filtre(fid, d, param=None):
    """Retourne une liste [(chemin, texte d'info)] déjà triée pour la grille."""
    rows, seuils = d["rows"], d["seuils"]
    av, meta, groupes = d.get("avance", {}), d.get("meta", {}), d.get("groupes", [])
    rowmap = {r["path"]: r for r in rows}
    out = []   # (clé de tri, chemin, info)

    def fin(reverse=False, limite=None):
        out.sort(key=lambda t: t[0], reverse=reverse)
        res = [(p, i) for _, p, i in out]
        return res[:limite] if limite else res

    # ---------- 1. qualité technique
    cats_q = {"q_floue": "floue", "q_peu": "peu_nette", "q_nette": "nette", "q_sombre": "sombre",
              "q_sur": "surexposee", "q_irrec": "irrecuperable"}
    if fid in cats_q:
        for r in rows:
            if classer(r, seuils) == cats_q[fid]:
                cle = -r["nettete"] if fid == "q_nette" else (r["lum"] if fid in ("q_sombre", "q_irrec") else r["nettete"])
                if fid == "q_sur":
                    cle = -r["lum"]
                out.append((cle, r["path"], f"Netteté {r['nettete']:.0f} · Lum. {r['lum']:.0f}"))
        return fin()
    if fid == "q_plate":
        for r in rows:
            if not r["err"] and r["std"] < 28 and 60 <= r["lum"] <= 190:
                out.append((r["std"], r["path"], f"Contraste {r['std']:.0f}"))
        return fin()
    if fid in ("q_clip", "q_bouchees", "q_bruit", "q_recup"):
        for p, a in av.items():
            if p not in rowmap or not a["ok"]:
                continue
            r = rowmap[p]
            if fid == "q_clip" and a["clip_haut"] >= SEUIL_CLIP:
                out.append((a["clip_haut"], p, f"{a['clip_haut']:.1f} % de blanc brûlé"))
            elif fid == "q_bouchees" and a["clip_bas"] >= SEUIL_BOUCHEES:
                out.append((a["clip_bas"], p, f"{a['clip_bas']:.0f} % de noir pur"))
            elif fid == "q_bruit" and a["bruit"] >= SEUIL_BRUIT:
                out.append((a["bruit"], p, f"Bruit {a['bruit']:.1f}"))
            elif fid == "q_recup" and classer(r, seuils) in ("sombre", "surexposee") and a["bruit"] < 8:
                out.append((a["bruit"], p, f"Lum. {r['lum']:.0f} · bruit {a['bruit']:.1f}"))
        return fin(reverse=fid != "q_recup")

    # ---------- 2. visages
    if fid.startswith("v_") and fid not in ("v_yeux_ia", "v_rire_ia", "v_cache"):
        for p, a in av.items():
            if p not in rowmap or not a["ok"] or a["nb_visages"] < 0:
                continue
            nb = a["nb_visages"]
            if fid == "v_avec" and nb >= 1:
                out.append((a["visage_max"], p, f"{nb} visage(s)"))
            elif fid == "v_sans" and nb == 0:
                out.append((p, p, "Aucun visage"))
            elif fid == "v_portrait" and nb == 1 and a["visage_max"] >= 0.12:
                out.append((a["visage_max"], p, f"Portrait ({a['visage_max'] * 100:.0f} % de la largeur)"))
            elif fid == "v_groupe" and nb >= 3:
                out.append((nb, p, f"{nb} visages"))
            elif fid == "v_yeux" and a["yeux_fermes"] >= 1:
                out.append((a["yeux_fermes"], p, f"{a['yeux_fermes']}/{a['yeux_evalues']} visage(s) sans yeux détectés"))
            elif fid == "v_sourire" and a["sourires"] >= 1:
                out.append((a["sourires"], p, f"{a['sourires']}/{nb} sourire(s)"))
            elif fid == "v_serieux" and nb >= 1 and a["yeux_evalues"] >= 1 and a["sourires"] == 0:
                out.append((a["visage_max"], p, f"{nb} visage(s) sans sourire"))
        return fin(reverse=fid not in ("v_sans",))

    # ---------- 3. doublons
    if fid.startswith("d_"):
        for gid, (g, ident) in enumerate(groupes, start=1):
            membres = [rowmap[p] for p in g if p in rowmap]
            if len(membres) < 2:
                continue
            if fid == "d_exacts" and not ident:
                continue
            best = choisir_meilleur(membres)
            for k, r in enumerate(membres, start=1):
                est_best = r is best
                if fid == "d_meilleures" and not est_best:
                    continue
                if fid == "d_moins" and (est_best or _meme_prise(r["path"], best["path"])):
                    continue
                etiquette = "identique" if ident else "similaire"
                info = f"Groupe {gid} · {k}/{len(membres)} · {etiquette}" + (" · ⭐ meilleure" if est_best else "")
                out.append(((gid, k), r["path"], info))
        return fin()

    # ---------- 4. composition
    if fid.startswith("c_"):
        for p, a in av.items():
            if p not in rowmap or not a["ok"]:
                continue
            r = rowmap[p]
            tilt, conf = abs(a["horizon"]), a["horizon_conf"]
            penche = 1.5 <= tilt <= 20 and conf >= SEUIL_HORIZON_CONF
            if fid == "c_horizon" and penche:
                out.append((tilt, p, f"Penché d'environ {tilt:.1f}°"))
            elif fid == "c_fond" and a["fond"] >= 0.30 and a["bokeh"] < 1.0:
                out.append((a["fond"], p, f"Fond chargé ({a['fond'] * 100:.0f} %)"))
            elif fid == "c_parasites" and a["bord"] >= 1.7:
                out.append((a["bord"], p, f"Bords chargés ×{a['bord']:.1f}"))
            elif fid == "c_coupe" and a["visage_coupe"] >= 1:
                out.append((a["visage_coupe"], p, "Visage coupé par le cadre"))
            elif fid == "c_propre" and classer(r, seuils) == "nette" and not penche and a["fond"] < 0.20 \
                    and a["bord"] < 1.4 and a["visage_coupe"] == 0:
                out.append((r["nettete"], p, f"Propre · netteté {r['nettete']:.0f}"))
        return fin(reverse=True)

    # ---------- 5. esthétique (mesures)
    if fid in ("e_contrejour", "e_silhouette", "e_bokeh", "e_doree"):
        for p, a in av.items():
            if p not in rowmap or not a["ok"]:
                continue
            r = rowmap[p]
            ecart = a["lum_bord"] - a["lum_centre"]
            if fid == "e_contrejour" and ecart / 255.0 >= 0.18 and 55 <= a["lum_centre"] < 120:
                out.append((ecart, p, f"Contre-jour (bords +{ecart:.0f})"))
            elif fid == "e_silhouette" and a["lum_centre"] < 60 and ecart >= 70:
                out.append((ecart, p, f"Silhouette (bords +{ecart:.0f})"))
            elif fid == "e_bokeh" and a["bokeh"] >= 1.8 and r["nettete"] >= seuils["floue"]:
                out.append((a["bokeh"], p, f"Fond {2 ** a['bokeh']:.0f}× plus flou"))
            elif fid == "e_doree" and a["chaleur"] >= 0.30 and 70 <= r["lum"] <= 200 and r["std"] >= 35:
                out.append((a["chaleur"], p, f"Lumière chaude ({a['chaleur']:.2f})"))
        return fin(reverse=True)

    # ---------- IA : esthétique, visages, sujets
    ia = d.get("ia")
    if ia is None:
        return []
    chemins, M, textes = ia["chemins"], ia["M"], ia["textes"]
    cache = d.setdefault("_cache", {})

    def probas(cle):
        if cle not in cache:
            cache[cle] = probas_categories(M, textes, GROUPES_PROMPTS[cle])
        return cache[cle]

    if fid in ("e_potentiel", "e_faible"):
        _, P = probas("esth")
        for i in np.argsort(-P[:, 0] if fid == "e_potentiel" else P[:, 0])[:3000]:
            if chemins[i] in rowmap:
                out.append((0, chemins[i], f"Potentiel {P[i, 0] * 100:.0f} %"))
        return fin()
    if fid in ("v_cache", "v_yeux_ia", "v_rire_ia"):
        _, PP = probas("personne")
        _, PY = probas("yeux")
        noms_e, PE = probas("expr")
        for i, p in enumerate(chemins):
            if p not in rowmap or PP[i, 0] < 0.70:
                continue
            a = av.get(p)
            if fid == "v_cache" and a and a["ok"] and a["nb_visages"] == 0:
                out.append((PP[i, 0], p, f"Personne détectée ({PP[i, 0] * 100:.0f} %), visage non visible"))
            elif fid == "v_yeux_ia" and PY[i, 0] >= 0.75:
                out.append((PY[i, 0], p, f"Yeux fermés {PY[i, 0] * 100:.0f} %"))
            elif fid == "v_rire_ia" and PE[i, 0] >= 0.50:
                out.append((PE[i, 0], p, f"Joyeux {PE[i, 0] * 100:.0f} %"))
        return fin(reverse=True)
    if fid.startswith("s_"):
        cle_s = fid[2:]
        noms, P = probas("sujets")
        if cle_s not in noms:
            return []
        k = noms.index(cle_s)
        haut = P.argmax(axis=1)
        for i in np.nonzero((haut == k) & (P[:, k] >= 0.40))[0]:
            if chemins[i] in rowmap:
                out.append((float(P[i, k]), chemins[i], f"{SUJETS[cle_s][0]} {P[i, k] * 100:.0f} %"))
        return fin(reverse=True)

    # ---------- 7. organisation (métadonnées)
    if fid in ("o_chrono", "o_sansdate", "o_boitier", "o_objectif", "o_annee"):
        for p, m in meta.items():
            if p not in rowmap:
                continue
            bt = nom_boitier(m["marque"], m["modele"])
            if fid == "o_sansdate" and m["source"] == "exif":
                continue
            if fid == "o_boitier" and bt != param:
                continue
            if fid == "o_objectif" and m["objectif"] != param:
                continue
            if fid == "o_annee" and not m["date"].startswith(str(param)):
                continue
            detail = " · ".join(x for x in (m["date"][:16], bt, m["objectif"]) if x)
            out.append((m["date"] or "9999", p, detail))
        return fin()
    return []


SEUIL_HORIZON_CONF = 0.15


def charger_avance(conn, prefixe):
    cols = ",".join(AV_COLS)
    return {t[0]: dict(zip(AV_COLS, t)) for t in conn.execute(f"SELECT {cols} FROM avance") if t[0].startswith(prefixe)}


def charger_meta(conn, prefixe):
    noms = ["path", "date", "marque", "modele", "objectif", "iso", "focale", "ouverture", "vitesse", "source"]
    return {t[0]: dict(zip(noms, t)) for t in conn.execute(f"SELECT {','.join(noms)} FROM meta")
            if t[0].startswith(prefixe)}


def charger_embeddings(conn, prefixe):
    chemins, mats = [], []
    for p, blob in conn.execute("SELECT path, vec FROM embeds"):
        if p.startswith(prefixe):
            chemins.append(p)
            mats.append(np.frombuffer(blob, dtype=np.float32))
    return chemins, (np.vstack(mats) if mats else np.zeros((0, 512), dtype=np.float32))


def titre_filtre(fid, param=None):
    t = FILTRES[fid]["titre"]
    return f"{t} : {param}" if param else t


def combiner_resultats(listes, mode):
    """listes : [[(chemin, info)]]. « et » = photos présentes dans toutes ; « ou » = dans au moins une."""
    if len(listes) == 1:
        return listes[0]
    infos = {}
    for lst in listes:
        for p, i in lst:
            infos.setdefault(p, []).append(i)
    if mode == "et":
        communs = set(infos)
        for lst in listes:
            communs &= {p for p, _ in lst}
        ordre = [p for p, _ in listes[0] if p in communs]
    else:
        ordre, vus = [], set()
        for lst in listes:
            for p, _ in lst:
                if p not in vus:
                    vus.add(p)
                    ordre.append(p)
    return [(p, " | ".join(dict.fromkeys(infos[p]))) for p in ordre]


def lancer_filtres(filtres, mode, dossier, seuils, groupes, q):
    """filtres : [(fid, param)]. Calcule chaque tri coché en arrière-plan et les combine (ET / OU)."""
    try:
        besoins = set()
        for fid, _ in filtres:
            besoins |= set(FILTRES[fid]["besoins"])
        conn = ouvrir_db()
        prefixe = dossier.rstrip("\\/") + os.sep
        rows = [dict(zip(COLS, t)) for t in conn.execute("SELECT * FROM photos") if t[0].startswith(prefixe)]
        d = {"rows": rows, "seuils": seuils, "groupes": groupes, "avance": {}, "meta": {}, "ia": None}
        if "avance" in besoins:
            d["avance"] = charger_avance(conn, prefixe)
        if "meta" in besoins:
            d["meta"] = charger_meta(conn, prefixe)
        if "ia" in besoins:
            q.put(("msg", "Chargement de l'IA…"))
            chemins, M = charger_embeddings(conn, prefixe)
            if not len(chemins):
                conn.close()
                q.put(("fin", "L'IA n'a pas encore regardé les photos : cliquez d'abord sur « Préparer l'IA »."))
                return
            prompts = [p for cats in GROUPES_PROMPTS.values() for v in cats.values() for p in v]
            d["ia"] = {"chemins": chemins, "M": M, "textes": obtenir_textes(prompts)}
        conn.close()
        q.put(("msg", "Calcul du tri…"))
        listes = [calculer_filtre(fid, d, param) for fid, param in filtres]
        sep = " ET " if mode == "et" else " OU "
        titre = sep.join(titre_filtre(f, p) for f, p in filtres)
        q.put(("tri", titre, combiner_resultats(listes, mode)))
    except ImportError:
        q.put(("fin", "Le module IA (fastembed) n'est pas installé : relancez 1_INSTALLER.bat."))
    except Exception as e:
        q.put(("fin", f"Erreur du tri intelligent : {e}"))


# --------------------------------------------------------------------------
# TRI ASSISTÉ (à la manière de Lightroom) : sélectionner / refuser / empiler
# --------------------------------------------------------------------------
K_SUJET = 12.0        # netteté (corrigée) qui donne un score de 50
SEUIL_RATE = 25.0     # score de netteté du sujet sous lequel une photo est « ratée »
COULEURS_ETAT = {"garde": ("#1E9E5A", "✔ SÉLECTIONNÉE"), "rejet": ("#E8590C", "✖ REJETÉE"),
                 "neutre": ("#6B6B6B", "• non retenue")}
PARAMS_ASSISTE = {"sujet": True, "seuil": 50, "yeux_nets": False, "yeux_ouverts": False,
                  "expo": False, "rates": True, "docs": False, "af": True, "rate": 25,
                  "auto": True, "garde_pct": 50, "rate_pct": 15,
                  "heure": False, "secondes": 5, "simil": False, "refuser_piles": False, "vue": "tout"}


def score_sujet(v):
    v = max(float(v or 0.0), 0.0)
    return 100.0 * v / (v + K_SUJET)


def _ts(date):
    try:
        return datetime.strptime(date, "%Y-%m-%d %H:%M:%S").timestamp()
    except Exception:
        return None


def calcul_assiste(rows, seuils, av, meta, groupes, prm):
    """Retourne {chemin: infos}. etat : « garde » (sélectionnée), « rejet » ou « neutre »."""
    rowmap = {r["path"]: r for r in rows}
    res = {}
    for p, a in av.items():
        r = rowmap.get(p)
        if r is None or not a or (a.get("ver") or 0) < VERSION_MIN or not a.get("ok"):
            continue
        utilise_af = bool(prm.get("af", True) and a.get("sujet_af") is not None and a.get("af_x") is not None)
        S = score_sujet(a["sujet_af"] if utilise_af else a["sujet"])
        nb_yeux = a["nb_yeux"] or 0
        oeil = a["oeil_net"]
        Se = score_sujet(oeil) if (oeil is not None and oeil >= 0 and nb_yeux > 0) else None
        raisons, rejet = [], False
        if prm["rates"] and S < prm.get("rate", SEUIL_RATE):
            rejet = True
            raisons.append("Raté (sujet flou ou bougé)")
        if prm["expo"]:
            cl = classer(r, seuils)
            if cl in ("irrecuperable", "surexposee") or (a["clip_haut"] or 0) >= 10:
                rejet = True
                raisons.append("Problème d'exposition")
        if prm["docs"] and (a["plat"] or 0) >= 0.55 and r["lum"] > 25:
            rejet = True
            raisons.append("Document / capture d'écran")
        etat = "rejet" if rejet else "neutre"
        if not rejet:
            ok = True
            if prm["sujet"]:
                ok = ok and S >= prm["seuil"]
            if prm["yeux_nets"] and Se is not None:
                ok = ok and Se >= prm["seuil"]
            if prm["yeux_ouverts"] and (a["yeux_evalues"] or 0) > 0:
                ok = ok and (a["yeux_fermes"] or 0) == 0
            if ok and (prm["sujet"] or prm["yeux_nets"] or prm["yeux_ouverts"]):
                etat = "garde"
        res[p] = {"etat": etat, "S": S, "Se": Se, "af": utilise_af, "ech": (a["sujet_x"], a["sujet_y"]), "nb_visages": a["nb_visages"], "nb_yeux": nb_yeux,
                  "yeux_eval": a["yeux_evalues"] or 0, "yeux_fermes": a["yeux_fermes"] or 0,
                  "raisons": raisons, "pile": None, "rang": None, "taille_pile": 1}
    # ---- piles
    if (prm["heure"] or prm["simil"]) and res:
        parent = {p: p for p in res}

        def trouver(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def unir(x, y):
            parent[trouver(x)] = trouver(y)
        if prm["heure"]:
            datees = sorted((t, p) for p in res for t in [_ts((meta.get(p) or {}).get("date", ""))
                                                          if (meta.get(p) or {}).get("source") == "exif" else None]
                            if t is not None)
            for (t1, p1), (t2, p2) in zip(datees, datees[1:]):
                if t2 - t1 <= prm["secondes"]:
                    unir(p1, p2)
        if prm["simil"]:
            for g, _ in groupes:
                ms = [p for p in g if p in res]
                for p in ms[1:]:
                    unir(ms[0], p)
        comps = {}
        for p in res:
            comps.setdefault(trouver(p), []).append(p)
        n = 0
        for membres in comps.values():
            if len(membres) < 2:
                continue
            n += 1
            best = max(membres, key=lambda q: (round(res[q]["S"]), os.path.splitext(q)[1].lower() in RAW_EXTS,
                                               rowmap[q]["size"]))
            for p in membres:
                inf = res[p]
                inf["pile"], inf["taille_pile"] = n, len(membres)
                if p == best:
                    inf["raisons"].append(f"⭐ Meilleure de la pile {n} ({len(membres)} photos)")
                elif _meme_prise(p, best):
                    inf["raisons"].append(f"Pile {n} (jumeau RAW/JPG de la meilleure)")
                else:
                    inf["raisons"].append(f"Pile {n} : moins bonne que la meilleure")
                    if inf["etat"] == "garde":
                        inf["etat"] = "neutre"
                    if prm["refuser_piles"]:
                        inf["etat"] = "rejet"
    return res


def scores_sujets(rowmap, av, prm):
    out = []
    for p, a in av.items():
        if p in rowmap and a and (a.get("ver") or 0) >= VERSION_MIN and a.get("ok"):
            ut = bool(prm.get("af", True) and a.get("sujet_af") is not None and a.get("af_x") is not None)
            out.append(score_sujet(a["sujet_af"] if ut else a["sujet"]))
    return out


def seuils_automatiques(scores, garde_pct, rate_pct):
    """Seuils adaptés à la collection : les « garde_pct » % meilleures sont sélectionnées, les « rate_pct » % pires refusées."""
    if len(scores) < 10:
        return None
    keep = int(round(float(np.percentile(scores, 100 - garde_pct))))
    rate = int(round(float(np.percentile(scores, rate_pct))))
    keep = min(max(keep, 1), 99)
    rate = min(max(rate, 1), min(60, keep))
    return keep, rate


def vue_assiste(res, vue, meta):
    """Liste de chemins pour « Sélections », « Rejets » ou « Tout »."""
    if vue == "garde":
        l = [p for p, i in res.items() if i["etat"] == "garde"]
        l.sort(key=lambda p: -res[p]["S"])
    elif vue == "rejet":
        l = [p for p, i in res.items() if i["etat"] == "rejet"]
        l.sort(key=lambda p: res[p]["S"])
    else:
        l = sorted(res, key=lambda p: ((meta.get(p) or {}).get("date") or "9999", p))
    return l


def texte_assiste(inf):
    pic = {"garde": "✔ Sélectionnée", "rejet": "✖ Rejetée", "neutre": "• Non retenue"}[inf["etat"]]
    t = f"{pic} · Sujet {inf['S']:.0f}"
    if inf["raisons"]:
        t += " · " + " ; ".join(inf["raisons"])
    return t


def lancer_assiste_donnees(dossier, q):
    try:
        conn = ouvrir_db()
        prefixe = dossier.rstrip("\\/") + os.sep
        av = charger_avance(conn, prefixe)
        meta = charger_meta(conn, prefixe)
        forces = {p: e for p, e in conn.execute("SELECT path, etat FROM as_force") if p.startswith(prefixe)}
        conn.close()
        q.put(("assiste", av, meta, forces))
    except Exception as e:
        q.put(("fin", f"Erreur du tri assisté : {e}"))


# --------------------------------------------------------------------------
# TRI INTELLIGENT — organisation automatique (par date et/ou matériel)
# --------------------------------------------------------------------------
def _nom_sur(txt):
    t = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", str(txt)).strip(" .")
    return t or "Inconnu"


def plan_organisation(items, mode, dest):
    """items : [{path, date, boitier, objectif}]. Retourne [(source, destination)] sans collision."""
    plan, pris = [], set()

    def unique(chemin):
        base, ext = os.path.splitext(chemin)
        k, c = 2, chemin
        while c.lower() in pris or os.path.exists(c):
            c = f"{base}_{k}{ext}"
            k += 1
        pris.add(c.lower())
        return c

    for it in items:
        date = it.get("date") or ""
        annee = date[:4] if date[:4].isdigit() else "Sans date"
        mois = date[:7] if len(date) >= 7 else "Sans date"
        bt = _nom_sur(it.get("boitier") or "Matériel inconnu")
        if mode == "date":
            sous = os.path.join(annee, mois)
        elif mode == "materiel":
            sous = bt
        else:
            sous = os.path.join(annee, bt)
        src = it["path"]
        dossier_dest = os.path.join(dest, sous)
        plan.append((src, unique(os.path.join(dossier_dest, os.path.basename(src)))))
        base, _ = os.path.splitext(src)
        for ext in (".xmp", ".XMP"):
            if os.path.exists(base + ext):
                plan.append((base + ext, unique(os.path.join(dossier_dest, os.path.basename(base + ext)))))
                break
    return plan


def lancer_organisation(plan, action, dest, q, stop):
    """action : « copier » ou « deplacer ». Met à jour la base si les fichiers sont déplacés."""
    try:
        os.makedirs(dest, exist_ok=True)
        total, ok, erreurs, deplaces = len(plan), 0, 0, []
        with open(os.path.join(dest, "journal_organisation.csv"), "a", newline="", encoding="utf-8") as jf:
            ecr = csv.writer(jf, delimiter=";")
            for i, (src, dst) in enumerate(plan, start=1):
                if stop.is_set():
                    break
                try:
                    os.makedirs(os.path.dirname(dst), exist_ok=True)
                    if action == "deplacer":
                        shutil.move(src, dst)
                        deplaces.append((src, dst))
                    else:
                        shutil.copy2(src, dst)
                    ecr.writerow([datetime.now().isoformat(timespec="seconds"), action, src, dst])
                    ok += 1
                except Exception as e:
                    erreurs += 1
                    ecr.writerow([datetime.now().isoformat(timespec="seconds"), "ERREUR", src, str(e)])
                if i % 50 == 0 or i == total:
                    q.put(("prog", i, total, "Organisation"))
        if deplaces:
            conn = ouvrir_db()
            for table in ("photos", "embeds", "hashes", "avance", "meta", "rejets"):
                conn.executemany(f"UPDATE OR REPLACE {table} SET path=? WHERE path=?",
                                 [(dst, src) for src, dst in deplaces])
            conn.commit()
            conn.close()
        verbe = "déplacés" if action == "deplacer" else "copiés"
        q.put(("fin", f"Organisation : {ok} fichier(s) {verbe} vers {dest}"
                      + (f", {erreurs} erreur(s)" if erreurs else "")
                      + ". Journal : journal_organisation.csv 🗂"))
    except Exception as e:
        q.put(("fin", f"Erreur d'organisation : {e}"))


# --------------------------------------------------------------------------
# Apparence (thèmes), zone de netteté, programmes externes
# --------------------------------------------------------------------------
THEMES = {
    "clair": dict(bg="#FFF6E5", carte="#FFFFFF", texte="#2B2B2B", gris="#8A8578", cadre="#E8DFC9",
                  vignette="#EFE8D6", bande="#FFEFC2", panneau="#EAF2FF", trough="#FFD9A8",
                  rejet_bg="#FFD6DE", barre_off="#EDE6D3", barre_txt="#6B6558", dup_alt="#DDF3F0",
                  entete="#2DBE7E"),
    "sombre": dict(bg="#262626", carte="#333333", texte="#E2E2E2", gris="#A3A3A3", cadre="#4A4A4A",
                   vignette="#2E2E2E", bande="#1D1D1D", panneau="#303030", trough="#4A4A4A",
                   rejet_bg="#5E2733", barre_off="#3E3E3E", barre_txt="#C4C4C4", dup_alt="#2B3D3B",
                   entete="#1F6F4D"),
    "gris": dict(bg="#4B4B4B", carte="#5C5C5C", texte="#F2F2F2", gris="#CFCFCF", cadre="#6E6E6E",
                 vignette="#555555", bande="#3F3F3F", panneau="#545454", trough="#707070",
                 rejet_bg="#80404B", barre_off="#666666", barre_txt="#EDEDED", dup_alt="#4E6866",
                 entete="#2F7F5F"),
}
THEMES["clair"].update(as_ok="#C9F2DA", as_ko="#FFD3A8")
THEMES["sombre"].update(as_ok="#2F6B47", as_ko="#8A5A1E")
THEMES["gris"].update(as_ok="#5E9A74", as_ko="#A8743A")
C.update(THEMES["sombre"])
NOMS_THEMES = {"sombre": "Sombre (type Lightroom)", "gris": "Gris moyen", "clair": "Clair et joyeux",
               "perso": "Personnalisé (vos couleurs)"}


def _hex_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def _rgb_hex(c):
    return "#%02X%02X%02X" % tuple(max(0, min(255, int(round(v)))) for v in c)


def _melange(a, b, t):
    ra, rb = _hex_rgb(a), _hex_rgb(b)
    return _rgb_hex([x + (y - x) * t for x, y in zip(ra, rb)])


def _lum_hex(h):
    r, g, b = _hex_rgb(h)
    return 0.299 * r + 0.587 * g + 0.114 * b


def appliquer_theme(nom, perso=None):
    """Met à jour la palette globale C. nom : sombre, gris, clair ou perso (fond + couleur d'accent)."""
    if nom == "perso":
        p = perso or {}
        try:
            bg, acc = str(p.get("bg", "#262626")), str(p.get("accent", "#1F6F4D"))
            _hex_rgb(bg), _hex_rgb(acc)
        except Exception:
            bg, acc = "#262626", "#1F6F4D"
        fonce = _lum_hex(bg) < 128
        base = dict(THEMES["sombre" if fonce else "clair"])
        pole, anti = ("#FFFFFF", "#000000") if fonce else ("#000000", "#FFFFFF")
        base.update(bg=bg, carte=_melange(bg, pole, 0.10) if fonce else _melange(bg, anti, 0.65),
                    cadre=_melange(bg, pole, 0.18), vignette=_melange(bg, pole, 0.06),
                    bande=_melange(bg, anti, 0.25), panneau=_melange(bg, pole, 0.07),
                    trough=_melange(bg, pole, 0.16), barre_off=_melange(bg, pole, 0.12),
                    dup_alt=_melange(bg, acc, 0.22), entete=acc,
                    as_ok=_melange(bg, "#2DBE7E", 0.40), as_ko=_melange(bg, "#FF8A3D", 0.45),
                    texte="#E2E2E2" if fonce else "#2B2B2B", gris="#A3A3A3" if fonce else "#6F6A5E",
                    barre_txt="#C4C4C4" if fonce else "#4B473F")
    else:
        base = THEMES.get(nom, THEMES["sombre"])
    C.update(base)
    return C


def zone_nette(g):
    """Carré de la zone la plus nette : (x0, y0, x1, y1) en fractions de l'image, ou None.
    Estimation (pas le vrai collimateur d'autofocus) : là où les détails fins sont les plus marqués."""
    g = np.ascontiguousarray(g, dtype=np.float32)
    h, w = g.shape
    if min(h, w) < 96:
        return None
    lap = _laplacien(g)
    n = 14
    th, tw = h // n, w // n
    t = np.array([[lap[i * th:(i + 1) * th, j * tw:(j + 1) * tw].var() for j in range(n)] for i in range(n)])
    blocs = t[:-1, :-1] + t[1:, :-1] + t[:-1, 1:] + t[1:, 1:]
    i, j = np.unravel_index(int(np.argmax(blocs)), blocs.shape)
    if blocs[i, j] < 20.0 or blocs[i, j] < 2.0 * float(blocs.mean()):
        return None
    cx, cy = (j + 1) * tw, (i + 1) * th
    cote = 0.16 * min(h, w)
    x0 = min(max(cx - cote / 2, 0), w - cote)
    y0 = min(max(cy - cote / 2, 0), h - cote)
    return (x0 / w, y0 / h, (x0 + cote) / w, (y0 + cote) / h)


def histogrammes_rgb(im):
    a = np.asarray(im.convert("RGB"))
    return [np.histogram(a[..., k], bins=64, range=(0, 256))[0].astype(float).tolist() for k in range(3)]


MOTIFS_PROGRAMMES = [
    ("Adobe Photoshop", "Adobe/Adobe Photoshop*/Photoshop.exe"),
    ("Adobe Lightroom Classic", "Adobe/Adobe Lightroom Classic/Lightroom.exe"),
    ("Nikon NX Studio", "Nikon/NX Studio/NXStudio.exe"),
    ("GIMP", "GIMP */bin/gimp-[0-9]*.exe"),
    ("darktable", "darktable/bin/darktable.exe"),
    ("RawTherapee", "RawTherapee*/rawtherapee.exe"),
    ("XnView MP", "XnViewMP/xnviewmp.exe"),
    ("IrfanView", "IrfanView/i_view64.exe"),
    ("Paint.NET", "paint.net/paintdotnet.exe"),
    ("Affinity Photo", "Affinity/Photo*/Photo.exe"),
    ("FastStone Image Viewer", "FastStone Image Viewer/FSViewer.exe"),
]


def programmes_detectes():
    bases = [os.environ.get(v) for v in ("ProgramFiles", "ProgramFiles(x86)", "LOCALAPPDATA")]
    bases += [os.path.join(os.environ["LOCALAPPDATA"], "Programs")] if os.environ.get("LOCALAPPDATA") else []
    trouves = []
    for nom, motif in MOTIFS_PROGRAMMES:
        for b in filter(None, bases):
            m = sorted(glob.glob(os.path.join(b, motif)))
            if m:
                trouves.append({"nom": nom, "chemin": m[-1], "args": "{fichier}"})
                break
    return trouves


def commande_externe(prog, chemins):
    """Ligne de commande d'un programme externe. « {fichier} » = les photos (un argument chacune)."""
    jetons = shlex.split(prog.get("args") or "{fichier}", posix=False)
    cmd, mis = [prog["chemin"]], False
    for t in jetons:
        t = t.strip('"')
        if t == "{fichier}":
            cmd += [os.path.normpath(c) for c in chemins]
            mis = True
        else:
            cmd.append(t)
    if not mis:
        cmd += [os.path.normpath(c) for c in chemins]
    return cmd


def ouvrir_avec(prog, chemins):
    if not os.path.isfile(prog["chemin"]):
        raise FileNotFoundError(f"Programme introuvable : {prog['chemin']}")
    flags = 0x00000008 if os.name == "nt" else 0          # DETACHED_PROCESS
    subprocess.Popen(commande_externe(prog, chemins), creationflags=flags, close_fds=True,
                     cwd=os.path.dirname(prog["chemin"]) or None)


def ouvrir_par_defaut(chemin):
    if os.name == "nt":
        os.startfile(os.path.normpath(chemin))
    else:
        subprocess.Popen(["xdg-open", chemin])


# --------------------------------------------------------------------------
# Corbeille Windows
# --------------------------------------------------------------------------
def vers_corbeille(chemins):
    echecs = []
    if os.name == "nt":
        import ctypes
        from ctypes import wintypes

        class SHFILEOPSTRUCTW(ctypes.Structure):
            _fields_ = [("hwnd", wintypes.HWND), ("wFunc", wintypes.UINT),
                        ("pFrom", ctypes.c_void_p), ("pTo", ctypes.c_void_p),
                        ("fFlags", ctypes.c_ushort),
                        ("fAnyOperationsAborted", wintypes.BOOL),
                        ("hNameMappings", ctypes.c_void_p),
                        ("lpszProgressTitle", wintypes.LPCWSTR)]
        for i in range(0, len(chemins), 100):
            lot = [os.path.abspath(p) for p in chemins[i:i + 100]]
            buf = ctypes.create_unicode_buffer("\0".join(lot) + "\0\0")
            op = SHFILEOPSTRUCTW()
            op.wFunc = 3  # FO_DELETE
            op.pFrom = ctypes.addressof(buf)
            op.fFlags = 0x40 | 0x10 | 0x4 | 0x400  # corbeille, sans confirmation, silencieux
            ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op))
            echecs += [p for p in lot if os.path.exists(p)]
    else:
        for p in chemins:
            try:
                dest = Path(p).parent / DOSSIER_QUARANTAINE
                dest.mkdir(exist_ok=True)
                shutil.move(p, str(dest / Path(p).name))
            except Exception:
                echecs.append(p)
    return echecs


# --------------------------------------------------------------------------
# Interface graphique
# --------------------------------------------------------------------------
def assombrir(hexa, f=0.85):
    h = hexa.lstrip("#")
    r, g, b = (int(h[i:i + 2], 16) for i in (0, 2, 4))
    return "#%02x%02x%02x" % (int(r * f), int(g * f), int(b * f))


def main():
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox, simpledialog, colorchooser
    from PIL import ImageTk

    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)  # texte net sur écrans HD
        except Exception:
            pass

    def bouton(parent, texte, cmd, couleur, fg="white", **kw):
        b = tk.Button(parent, text=texte, command=cmd, bg=couleur, fg=fg,
                      activebackground=assombrir(couleur), activeforeground=fg,
                      relief="flat", bd=0, padx=12, pady=6, cursor="hand2",
                      font=("Segoe UI", 10, "bold"), **kw)
        b.bind("<Enter>", lambda e: b.config(bg=assombrir(couleur, 0.92)))
        b.bind("<Leave>", lambda e: b.config(bg=couleur))
        return b

    # ======================================================================
    # Visionneuse plein écran avec zoom
    # ======================================================================
    class Visionneuse:
        def __init__(self, app, index):
            self.app, self.i = app, index
            self.img = None
            self.s, self.cx, self.cy = 1.0, 0.0, 0.0
            self.fit = 1.0
            self.ph = None
            self.focus = None
            self.af = None
            self.top = top = tk.Toplevel(app.root)
            top.title(f"{NOM_APP} — visionneuse")
            top.geometry("1240x820")
            top.configure(bg="#1f1f1f")
            top.transient(app.root)
            self.canvas = tk.Canvas(top, bg="#1f1f1f", highlightthickness=0)
            self.canvas.pack(fill="both", expand=True)
            barre = tk.Frame(top, bg="#2b2b2b")
            barre.pack(fill="x")
            for texte, cmd, col in [
                ("◀ Précédente", lambda: self.aller(-1), C["bleu"]),
                ("Suivante ▶", lambda: self.aller(1), C["bleu"]),
                ("☑ Cocher + suivante (Espace)", self.rejeter, C["rose"]),
                ("🗑 Supprimer + suivante (Suppr)", self.supprimer, "#E63946"),
                ("▣ Zone nette (F)", self.basculer_focus, C["violet"]),
                ("↗ Ouvrir avec… (E)", self.externe, C["bleu"]),
                ("🎨 Retoucher (R)", self.retoucher, C["orange"]),
                ("🔍 +", lambda: self.zoomer(1.4), C["orange"]),
                ("🔍 −", lambda: self.zoomer(1 / 1.4), C["orange"]),
                ("Ajuster", self.ajuster, C["vert"]),
                ("100 %", self.cent, C["vert"]),
            ]:
                bouton(barre, texte, cmd, col).pack(side="left", padx=3, pady=5)
            self.info = tk.Label(barre, bg="#2b2b2b", fg="white", font=("Segoe UI", 9),
                                 justify="left")
            self.info.pack(side="left", padx=12)
            c = self.canvas
            c.bind("<Configure>", lambda e: self.dessiner())
            c.bind("<MouseWheel>", self._molette)
            c.bind("<Button-4>", lambda e: self.zoom_en(1.25, e.x, e.y))
            c.bind("<Button-5>", lambda e: self.zoom_en(0.8, e.x, e.y))
            c.bind("<ButtonPress-1>", self._debut_glisse)
            c.bind("<B1-Motion>", self._glisse)
            c.bind("<Double-Button-1>", lambda e: self.basculer_zoom(e))
            for k, f in [("<Left>", lambda e: self.aller(-1)), ("<Right>", lambda e: self.aller(1)),
                         ("<Prior>", lambda e: self.aller(-1)), ("<Next>", lambda e: self.aller(1)),
                         ("<space>", lambda e: self.rejeter()), ("<Delete>", lambda e: self.supprimer()),
                         ("<Key-x>", lambda e: self.rejeter()), ("<Key-f>", lambda e: self.basculer_focus()),
                         ("<Key-e>", lambda e: self.externe(premier=True)), ("<Key-E>", lambda e: self.externe()),
                         ("<Key-r>", lambda e: self.retoucher()),
                         ("<Escape>", lambda e: self.fermer()),
                         ("<plus>", lambda e: self.zoomer(1.4)), ("<minus>", lambda e: self.zoomer(1 / 1.4)),
                         ("<KP_Add>", lambda e: self.zoomer(1.4)), ("<KP_Subtract>", lambda e: self.zoomer(1 / 1.4)),
                         ("<Key-0>", lambda e: self.ajuster()), ("<Key-1>", lambda e: self.cent())]:
                top.bind(k, f)
            top.protocol("WM_DELETE_WINDOW", self.fermer)
            top.focus_force()
            top.after(60, self.charger)

        # --- chargement / affichage
        def charger(self):
            r = self.app.vue[self.i]
            self.canvas.delete("all")
            self.canvas.create_text(self.canvas.winfo_width() // 2, self.canvas.winfo_height() // 2,
                                    text="Chargement…", fill="white", font=("Segoe UI", 16))
            self.top.update_idletasks()
            try:
                self.img = ouvrir_image(r["path"], 3400, "RGB")
            except Exception:
                self.img = None
            self.focus = None
            try:
                self.af = lire_af(r["path"])
            except Exception:
                self.af = None
            if self.img is not None:
                try:
                    pt = self.img.copy()
                    pt.thumbnail((1024, 1024))
                    self.focus = zone_nette(np.asarray(pt.convert("L"), dtype=np.float32))
                except Exception:
                    self.focus = None
            self.ajuster()

        def _taille_canvas(self):
            return max(self.canvas.winfo_width(), 50), max(self.canvas.winfo_height(), 50)

        def ajuster(self):
            if self.img is None:
                self.dessiner()
                return
            cw, ch = self._taille_canvas()
            iw, ih = self.img.size
            self.fit = min(cw / iw, ch / ih, 4.0)
            self.s = self.fit
            self.cx, self.cy = iw / 2, ih / 2
            self.dessiner()

        def cent(self):
            if self.img is not None:
                self.s = 1.0
                self.dessiner()

        def basculer_zoom(self, e):
            if self.img is None:
                return
            if self.s <= self.fit * 1.05:
                self.zoom_en(1.0 / self.s, e.x, e.y)
            else:
                self.ajuster()

        def dessiner(self):
            c = self.canvas
            c.delete("all")
            r = self.app.vue[self.i]
            cw, ch = self._taille_canvas()
            if self.img is None:
                c.create_text(cw // 2, ch // 2, fill="white", font=("Segoe UI", 14),
                              text="Impossible d'afficher cette photo.")
            else:
                iw, ih = self.img.size
                s = self.s
                vw, vh = cw / s, ch / s
                self.cx = min(max(self.cx, 0), iw)
                self.cy = min(max(self.cy, 0), ih)
                x0, y0 = self.cx - vw / 2, self.cy - vh / 2
                ix0, iy0 = max(0, int(math.floor(x0))), max(0, int(math.floor(y0)))
                ix1, iy1 = min(iw, int(math.ceil(x0 + vw))), min(ih, int(math.ceil(y0 + vh)))
                if ix1 > ix0 and iy1 > iy0:
                    crop = self.img.crop((ix0, iy0, ix1, iy1))
                    ow, oh = max(1, round((ix1 - ix0) * s)), max(1, round((iy1 - iy0) * s))
                    meth = Image.BILINEAR if s < 1 else Image.BICUBIC
                    self.ph = ImageTk.PhotoImage(crop.resize((ow, oh), meth))
                    c.create_image(round((ix0 - x0) * s), round((iy0 - y0) * s),
                                   anchor="nw", image=self.ph)
                if self.focus and self.app.var_focus.get():
                    fx0, fy0, fx1, fy1 = self.focus
                    bx0, by0 = (fx0 * iw - x0) * s, (fy0 * ih - y0) * s
                    bx1, by1 = (fx1 * iw - x0) * s, (fy1 * ih - y0) * s
                    c.create_rectangle(bx0, by0, bx1, by1, outline=C["jaune"], width=3)
                    L = max(6, (bx1 - bx0) * 0.18)
                    for ax, ay, dx, dy in ((bx0, by0, 1, 1), (bx1, by0, -1, 1), (bx0, by1, 1, -1), (bx1, by1, -1, -1)):
                        c.create_line(ax, ay, ax + dx * L, ay, fill="white", width=3)
                        c.create_line(ax, ay, ax, ay + dy * L, fill="white", width=3)
                    c.create_text((bx0 + bx1) / 2, by1 + 12, text="zone la plus nette (estimée)", fill=C["jaune"],
                                  font=("Segoe UI", 9, "bold"))
                if self.af and self.app.var_focus.get():
                    ax, ay, aw_, ah_ = self.af
                    dx, dy = max(aw_, 0.04) * iw / 2, max(ah_, 0.04) * ih / 2
                    ax0, ay0 = ((ax * iw - dx) - x0) * s, ((ay * ih - dy) - y0) * s
                    ax1, ay1 = ((ax * iw + dx) - x0) * s, ((ay * ih + dy) - y0) * s
                    c.create_rectangle(ax0, ay0, ax1, ay1, outline="#3CBEFF", width=3)
                    c.create_text((ax0 + ax1) / 2, ay0 - 12, text="point AF de l'appareil", fill="#3CBEFF",
                                  font=("Segoe UI", 9, "bold"))
            rej = r["path"] in self.app.rejets
            if rej:
                c.create_rectangle(3, 3, cw - 3, ch - 3, outline=C["rose"], width=6)
                c.create_text(cw - 20, 24, anchor="e", fill=C["rose"],
                              font=("Segoe UI", 18, "bold"), text="☑ À SUPPRIMER")
            sc = self.app.scores.get(r["path"])
            ia = f"   ·   🎯 Score IA {sc * 100:.0f}" if sc is not None else ""
            self.info.config(text=(
                f"{os.path.basename(r['path'])}   ({self.i + 1}/{len(self.app.vue)})   ·   "
                f"Zoom {self.s * 100:.0f} %   ·   Netteté {r['nettete']:.0f}   ·   "
                f"Lum. {r['lum']:.0f}{ia}\n"
                "Molette = zoom · glisser = déplacer · ◀ ▶ = photo suivante · Espace = cocher · Suppr = supprimer · F = zone nette · E = ouvrir avec"))
            self.top.title(f"{NOM_APP} — {os.path.basename(r['path'])}")

        # --- zoom / déplacement
        def zoom_en(self, facteur, mx, my):
            if self.img is None:
                return
            cw, ch = self._taille_canvas()
            ix = self.cx + (mx - cw / 2) / self.s
            iy = self.cy + (my - ch / 2) / self.s
            self.s = min(max(self.s * facteur, 0.05), 16.0)
            self.cx = ix - (mx - cw / 2) / self.s
            self.cy = iy - (my - ch / 2) / self.s
            self.dessiner()

        def zoomer(self, facteur):
            cw, ch = self._taille_canvas()
            self.zoom_en(facteur, cw / 2, ch / 2)

        def _molette(self, e):
            self.zoom_en(1.25 if e.delta > 0 else 0.8, e.x, e.y)

        def _debut_glisse(self, e):
            self._dx, self._dy = e.x, e.y

        def _glisse(self, e):
            if self.img is None:
                return
            self.cx -= (e.x - self._dx) / self.s
            self.cy -= (e.y - self._dy) / self.s
            self._dx, self._dy = e.x, e.y
            self.dessiner()

        # --- actions
        def aller(self, d):
            n = len(self.app.vue)
            if not n:
                return
            self.i = (self.i + d) % n
            self.charger()

        def rejeter(self):
            p = self.app.vue[self.i]["path"]
            self.app.basculer(p)
            if self.app.var_auto.get() and p in self.app.rejets:
                self.aller(1)
            else:
                self.dessiner()

        def basculer_focus(self):
            self.app.var_focus.set(not self.app.var_focus.get())
            self.dessiner()

        def externe(self, premier=False):
            p = self.app.vue[self.i]["path"]
            if premier:
                self.app.ouvrir_premier([p])
            else:
                self.app.popup_externe([p])

        def retoucher(self):
            FenetreRetouche(self.app, self.app.vue[self.i]["path"])

        def supprimer(self):
            if self.app.supprimer_une(self.app.vue[self.i]["path"], parent=self.top):
                if not self.app.vue:
                    self.top.destroy()
                    return
                self.i = min(self.i, len(self.app.vue) - 1)
                self.charger()

        def fermer(self):
            self.app.page = self.i // max(1, self.app.par_page)
            self.top.destroy()
            self.app.afficher_page()

    # ======================================================================
    # Fenêtre de retouche (aperçu en direct, enregistre une COPIE)
    # ======================================================================
    class FenetreRetouche:
        CURSEURS = [("ev", "Exposition (plus clair / plus sombre)", -2.0, 2.0),
                    ("ombres", "Ombres (éclaircir / assombrir)", -1.0, 1.0),
                    ("contraste", "Contraste", -1.0, 1.0),
                    ("saturation", "Saturation (intensité des couleurs)", -1.0, 1.0),
                    ("nettete", "Netteté (accentuation)", 0.0, 2.0)]

        def __init__(self, app, chemin):
            self.app, self.chemin = app, chemin
            self.src, self.ph = None, None
            self.rotation = 0
            self.montrer_original = False
            self._id = None
            self.echelles = {}
            self.top = top = tk.Toplevel(app.root)
            top.title(f"{NOM_APP} — retouche : {os.path.basename(chemin)}")
            top.geometry("1240x800")
            top.configure(bg=C["bg"])
            panneau = tk.Frame(top, bg=C["bg"], width=340)
            panneau.pack(side="right", fill="y")
            panneau.pack_propagate(False)
            self.canvas = tk.Canvas(top, bg="#1f1f1f", highlightthickness=0)
            self.canvas.pack(side="left", fill="both", expand=True)
            self.canvas.bind("<Configure>", lambda e: self._planifier())
            tk.Label(panneau, text="🎨 Retouche", bg=C["bg"], font=("Segoe UI", 15, "bold")).pack(
                anchor="w", padx=12, pady=(10, 0))
            tk.Label(panneau, text="L'original n'est jamais modifié : une copie JPEG est créée dans "
                                   "le sous-dossier « Retouchees ».", wraplength=310, justify="left",
                     bg=C["bg"], fg=C["gris"], font=("Segoe UI", 9)).pack(anchor="w", padx=12, pady=(0, 6))
            for cle, titre, mini, maxi in self.CURSEURS:
                tk.Label(panneau, text=titre, bg=C["bg"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=12)
                sc = tk.Scale(panneau, from_=mini, to=maxi, resolution=0.05, orient="horizontal",
                              length=310, bg=C["bg"], highlightthickness=0, troughcolor=C["trough"],
                              command=lambda v: self._planifier())
                sc.set(0)
                sc.pack(padx=12)
                self.echelles[cle] = sc
            self.var_niv = tk.BooleanVar(value=False)
            tk.Checkbutton(panneau, text="Niveaux automatiques (étire l'histogramme)", variable=self.var_niv,
                           command=self._planifier, bg=C["bg"], activebackground=C["bg"],
                           anchor="w").pack(fill="x", padx=12, pady=4)
            l1 = tk.Frame(panneau, bg=C["bg"])
            l1.pack(fill="x", padx=12, pady=2)
            bouton(l1, "✨ Auto", self.auto, C["vert"]).pack(side="left", padx=2)
            bouton(l1, "↺ Réinitialiser", self.reinit, C["orange"]).pack(side="left", padx=2)
            l2 = tk.Frame(panneau, bg=C["bg"])
            l2.pack(fill="x", padx=12, pady=2)
            bouton(l2, "⟲ 90°", lambda: self.tourner(-90), C["bleu"]).pack(side="left", padx=2)
            bouton(l2, "⟳ 90°", lambda: self.tourner(90), C["bleu"]).pack(side="left", padx=2)
            b = bouton(panneau, "👁 Maintenir pour voir l'original", lambda: None, C["violet"])
            b.pack(fill="x", padx=14, pady=4)
            b.bind("<ButtonPress-1>", lambda e: self._original(True))
            b.bind("<ButtonRelease-1>", lambda e: self._original(False))
            self.btn_save = bouton(panneau, "💾 Enregistrer une copie", self.enregistrer, C["vert_f"])
            self.btn_save.pack(fill="x", padx=14, pady=(8, 2))
            bouton(panneau, "Fermer", top.destroy, C["gris"]).pack(fill="x", padx=14, pady=2)
            top.after(80, self.charger)

        def charger(self):
            try:
                self.src = ouvrir_image(self.chemin, 1200, "RGB")
            except Exception:
                self.src = None
                self.canvas.create_text(300, 200, fill="white", font=("Segoe UI", 14),
                                        text="Impossible d'ouvrir cette photo.")
                return
            self.rendre()

        def lire_params(self):
            p = {c: float(sc.get()) for c, sc in self.echelles.items()}
            p["niveaux"] = bool(self.var_niv.get())
            p["rotation"] = self.rotation
            return p

        def _planifier(self):
            try:
                if self._id:
                    self.top.after_cancel(self._id)
                self._id = self.top.after(130, self.rendre)
            except Exception:
                pass

        def rendre(self):
            self._id = None
            if self.src is None:
                return
            cw, ch = max(self.canvas.winfo_width(), 100), max(self.canvas.winfo_height(), 100)
            if self.montrer_original:
                im = self.src.copy()
            else:
                im = appliquer_retouche(self.src, self.lire_params())
            im.thumbnail((cw, ch))
            self.ph = ImageTk.PhotoImage(im)
            self.canvas.delete("all")
            self.canvas.create_image(cw // 2, ch // 2, image=self.ph)
            if self.montrer_original:
                self.canvas.create_text(14, 14, anchor="nw", fill="white", font=("Segoe UI", 14, "bold"),
                                        text="ORIGINAL")

        def _original(self, oui):
            self.montrer_original = oui
            self.rendre()

        def auto(self):
            if self.src is None:
                return
            p = retouche_auto(self.src)
            for c, sc in self.echelles.items():
                sc.set(p[c])
            self.var_niv.set(p["niveaux"])
            self.rendre()

        def reinit(self):
            for sc in self.echelles.values():
                sc.set(0)
            self.var_niv.set(False)
            self.rotation = 0
            self.rendre()

        def tourner(self, deg):
            self.rotation = (self.rotation + deg) % 360
            self.rendre()

        def enregistrer(self):
            p = self.lire_params()
            self.btn_save.config(state="disabled", text="Enregistrement…")
            res = {}

            def tache():
                res["r"] = retoucher_fichier((self.chemin, p))
            th = threading.Thread(target=tache, daemon=True)
            th.start()

            def verif():
                if th.is_alive():
                    self.top.after(200, verif)
                    return
                self.btn_save.config(state="normal", text="💾 Enregistrer une copie")
                _, sortie, err = res.get("r", (None, "", "erreur inconnue"))
                if sortie:
                    messagebox.showinfo("Copie enregistrée",
                                        f"{sortie}\n\nCliquez sur ▶ Analyser pour l'ajouter au tri.",
                                        parent=self.top)
                else:
                    messagebox.showerror("Retouche", f"Échec : {err}", parent=self.top)
            verif()

    # ======================================================================
    # Application principale
    # ======================================================================
    class App:
        def __init__(self, root):
            self.root = root
            root.title(f"{NOM_APP} — par {AUTEUR}")
            self._imgs = []
            self._icone_fenetre()
            root.geometry("1400x880")
            root.minsize(1000, 640)
            root.configure(bg=C["bg"])
            self.dossier = ""
            self.taille = 170
            self.rows = []
            self.seuils = dict(SEUILS_DEFAUT)
            self.cats = {}
            self.cat = "floue"
            self.vue = []
            self.page = 0
            self.par_page = 18
            self.cols = 6
            self.rejets = set()
            self.set_rows = set()
            self.gpu = True
            self.pp = None
            self.ch_mesure = None
            self._blancs = {}
            self.sens = list(SENSIBILITES)[1]
            self.groupes, self.dup_paths, self.dup_info = [], [], {}
            self.scores = {}
            self.res_paths = []
            self.tri_paths, self.tri_info, self.tri_titre = [], {}, ""
            self.theme, self.perso = "sombre", {"bg": "#262626", "accent": "#1F6F4D"}
            self.programmes = []
            self.opt_focus, self.opt_auto, self.opt_confirm, self.opt_info = True, True, True, True
            self.info_path, self.info_im, self.info_box, self.info_meta = None, None, None, None
            self.dlg_prog = None
            self.as_params = dict(PARAMS_ASSISTE)
            self.as_data, self.as_res, self.as_paths, self.n_avance2, self.dlg_as = None, {}, [], 0, None
            self.as_force = {}
            self.racine, self.undo, self.verif_faite, self.refus_maj, self.wizard_vu = "", [], False, False, False
            self.n_avance_old, self.dlg_wiz, self.dernier_autosave = 0, None, -1
            self.perim_chemins = []
            self.suppression_faite = False
            self.n_avance, self.n_meta, self.suite = 0, 0, None
            self.centre = None
            self.aq = queue.Queue()
            self.stop = threading.Event()
            self.tache = None
            self.tq = queue.Queue()
            self.gen = 0
            self.cache = OrderedDict()
            self.labels = {}
            self.cellules = {}
            self.dlg_reglages = None
            self._redim_id = None
            self.n_index = 0
            self._charger_config()
            self.var_gpu = tk.BooleanVar(value=self.gpu)
            self.var_focus = tk.BooleanVar(value=self.opt_focus)
            self.var_auto = tk.BooleanVar(value=self.opt_auto)
            self.var_confirm = tk.BooleanVar(value=self.opt_confirm)
            self.var_info_on = tk.BooleanVar(value=self.opt_info)
            appliquer_theme(self.theme, self.perso)
            self.vars = {k: tk.IntVar(value=self.seuils[k]) for k in SEUILS_DEFAUT}
            self.compte_vars = {}
            self._style()
            self._construire()
            try:  # la sélection repart de zéro à chaque lancement (évite les sélections « fantômes »)
                _c = ouvrir_db()
                _c.execute("DELETE FROM rejets")
                _c.commit()
                _c.close()
            except Exception:
                pass
            root.bind("<Key>", self._touche)
            root.protocol("WM_DELETE_WINDOW", self.quitter)
            self.root.after(120000, self._autosave)
            if not self.wizard_vu:
                self.root.after(900, self.assistant_demarrage)
            self.root.after(80, self._boucle)
            self.root.after(700, self.maj_gpu_info)
            if self.dossier and os.path.isdir(self.dossier):
                self.var_dossier.set(self.dossier)
                self._sauver_config()
                self.recharger()
            if rawpy is None:
                self.var_msg.set("⚠ Lecture des RAW (NEF, DNG…) indisponible : "
                                 "relancez 1_INSTALLER.bat pour l'activer.")

        # ---------- logo / icône ----------
        def _icone_fenetre(self):
            try:
                ico = trouver_ressource("icone.ico")
                if ico and os.name == "nt":
                    self.root.iconbitmap(str(ico))
                    return
                im = composer_icone(64)
                ph = ImageTk.PhotoImage(im)
                self._imgs.append(ph)
                self.root.iconphoto(True, ph)
            except Exception:
                pass

        def _label_image(self, parent, base, hauteur, fond, repli=None):
            """Affiche l'image base.png/jpg si elle existe, sinon le texte de repli."""
            f = trouver_ressource(base)
            if f:
                try:
                    with Image.open(f) as im:
                        im = im.convert("RGBA")
                        im.thumbnail((hauteur * 3, hauteur), Image.LANCZOS)
                    ph = ImageTk.PhotoImage(im)
                    self._imgs.append(ph)
                    return tk.Label(parent, image=ph, bg=fond)
                except Exception:
                    pass
            if repli:
                return tk.Label(parent, text=repli, bg=fond, font=("Segoe UI Emoji", 28))
            return None

        # ---------- config ----------
        def _charger_config(self):
            try:
                c = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
                self.dossier = c.get("dossier", "")
                self.racine = c.get("racine", self.dossier)
                self.wizard_vu = bool(c.get("wizard_vu", False))
                self.taille = int(c.get("taille", 170))
                self.gpu = bool(c.get("gpu", True))
                _pp = str(c.get("par_page", "auto"))
                self.pp = int(_pp) if _pp.isdigit() else None
                self.sens = c.get("sens", self.sens)
                self.seuils.update(c.get("seuils", {}))
                self.theme = c.get("theme", self.theme)
                self.perso = dict(self.perso, **c.get("perso", {}))
                self.programmes = [p for p in c.get("programmes", []) if isinstance(p, dict) and p.get("chemin")]
                self.opt_focus = bool(c.get("opt_focus", True))
                self.opt_auto = bool(c.get("opt_auto", True))
                self.opt_confirm = bool(c.get("opt_confirm", True))
                self.opt_info = bool(c.get("opt_info", True))
                self.as_params.update({k: v for k, v in c.get("assiste", {}).items() if k in PARAMS_ASSISTE and k != "vue"})
            except Exception:
                pass

        def _sauver_config(self):
            try:
                DOSSIER_APP.mkdir(parents=True, exist_ok=True)
                CONFIG_PATH.write_text(json.dumps(
                    {"dossier": self.dossier, "racine": self.racine, "wizard_vu": self.wizard_vu, "taille": self.taille, "seuils": self.seuils,
                     "par_page": str(self.pp) if self.pp else "auto",
                     "gpu": bool(self.var_gpu.get()) if getattr(self, "var_gpu", None) else self.gpu,
                     "sens": self.var_sens.get() if getattr(self, "var_sens", None) else self.sens,
                     "assiste": self.as_params, "theme": self.theme, "perso": self.perso, "programmes": self.programmes,
                     "opt_focus": bool(self.var_focus.get()), "opt_auto": bool(self.var_auto.get()),
                     "opt_confirm": bool(self.var_confirm.get()), "opt_info": bool(self.var_info_on.get())}),
                    encoding="utf-8")
            except Exception:
                pass

        def _style(self):
            st = ttk.Style()
            try:
                st.theme_use("clam")
            except Exception:
                pass
            r = self.root
            for motif, val in [("*Label.background", C["bg"]), ("*Label.foreground", C["texte"]),
                               ("*Checkbutton.background", C["bg"]), ("*Checkbutton.foreground", C["texte"]),
                               ("*Checkbutton.activeBackground", C["bg"]), ("*Checkbutton.activeForeground", C["texte"]),
                               ("*Checkbutton.selectColor", C["carte"]),
                               ("*Radiobutton.background", C["bg"]), ("*Radiobutton.foreground", C["texte"]),
                               ("*Radiobutton.activeBackground", C["bg"]), ("*Radiobutton.activeForeground", C["texte"]),
                               ("*Radiobutton.selectColor", C["carte"]),
                               ("*Entry.background", C["carte"]), ("*Entry.foreground", C["texte"]),
                               ("*Entry.insertBackground", C["texte"]),
                               ("*Spinbox.background", C["carte"]), ("*Spinbox.foreground", C["texte"]),
                               ("*Listbox.background", C["carte"]), ("*Listbox.foreground", C["texte"]),
                               ("*LabelFrame.background", C["bg"]), ("*Frame.background", C["bg"]),
                               ("*Scale.background", C["bg"]), ("*Scale.foreground", C["texte"]),
                               ("*Scale.troughColor", C["trough"]),
                               ("*Menu.background", C["carte"]), ("*Menu.foreground", C["texte"]),
                               ("*TCombobox*Listbox.background", C["carte"]),
                               ("*TCombobox*Listbox.foreground", C["texte"])]:
                r.option_add(motif, val)
            st.configure("Croc.Horizontal.TProgressbar", troughcolor=C["trough"],
                         background=C["vert"], bordercolor=C["trough"],
                         lightcolor=C["vert"], darkcolor=C["vert"])
            st.configure("TCheckbutton", background=C["bg"], foreground=C["texte"], font=("Segoe UI", 9))
            st.map("TCheckbutton", background=[("active", C["bg"])])
            st.configure("TFrame", background=C["bg"])
            st.configure("TLabel", background=C["bg"], foreground=C["texte"])
            st.configure("TNotebook", background=C["bg"], borderwidth=0)
            st.configure("TNotebook.Tab", background=C["carte"], foreground=C["texte"])
            st.map("TNotebook.Tab", background=[("selected", C["panneau"])], foreground=[("selected", C["texte"])])
            st.configure("TCombobox", fieldbackground=C["carte"], background=C["carte"],
                         foreground=C["texte"], arrowcolor=C["texte"], bordercolor=C["cadre"])
            st.map("TCombobox", fieldbackground=[("readonly", C["carte"])], foreground=[("readonly", C["texte"])],
                   selectbackground=[("readonly", C["carte"])], selectforeground=[("readonly", C["texte"])])
            for o in ("Vertical", "Horizontal"):
                st.configure(f"{o}.TScrollbar", background=C["cadre"], troughcolor=C["bg"],
                             arrowcolor=C["texte"], bordercolor=C["bg"])

        # ---------- construction ----------
        def _construire(self):
            r = self.root
            # bandeau
            haut = tk.Frame(r, bg=C["entete"])
            haut.pack(fill="x")
            logo = tk.Frame(haut, bg=C["entete"])
            logo.pack(side="left", padx=14, pady=6)
            (self._label_image(logo, "icone_croc", 64, C["entete"])
             or self._label_image(logo, "mascotte", 64, C["entete"], repli="🐊")).pack(side="left")
            tt = tk.Frame(logo, bg=C["entete"])
            tt.pack(side="left", padx=8)
            tk.Label(tt, text=NOM_APP, bg=C["entete"], fg="white",
                     font=("Segoe UI", 22, "bold")).pack(anchor="w")
            tk.Label(tt, text=f"par {AUTEUR} · il croque les photos floues !", bg=C["entete"],
                     fg="#E9FFF3", font=("Segoe UI", 9)).pack(anchor="w")
            lg = self._label_image(logo, "logo", 56, C["entete"])
            if lg is not None:
                lg.pack(side="left", padx=14)
            bt = tk.Frame(haut, bg=C["entete"])
            bt.pack(side="right", padx=12)
            mb = tk.Menubutton(bt, text="🎛 Options ▾", bg=C["vert_f"], fg="white", activebackground=C["vert"],
                               activeforeground="white", relief="flat", font=("Segoe UI", 10, "bold"),
                               padx=10, pady=4, cursor="hand2")
            mo = tk.Menu(mb, tearoff=0)
            mo.add_command(label="🎯 Tri assisté (sélectionner / refuser / empiler)…  (Ctrl+L)", command=self.ouvrir_assiste)
            mo.add_command(label="🧭 Assistant de démarrage…", command=self.assistant_demarrage)
            mo.add_command(label="🎯 Calibrer le tri assisté sur mes photos…", command=self.ouvrir_calibration)
            mo.add_separator()
            mo.add_command(label="↶ Annuler la dernière sélection  (Ctrl+Z)", command=self.annuler)
            mo.add_command(label="💾 Enregistrer ma sélection", command=self.sauver_selection)
            mo.add_command(label="📂 Restaurer une sélection…", command=self.restaurer_selection)
            mo.add_command(label="📜 Historique des suppressions…", command=self.historique_suppressions)
            mo.add_separator()
            mo.add_command(label="🎨 Apparence (sombre / gris / clair / couleurs)…", command=self.apparence)
            mo.add_command(label="🧰 Programmes externes…  (Ctrl+E)", command=self.gerer_programmes)
            mo.add_command(label="⌨ Raccourcis clavier…  (Ctrl+K)", command=self.dialogue_raccourcis)
            mb.config(menu=mo)
            mb.pack(side="right", padx=3)
            bouton(bt, "ℹ À propos", self.a_propos, C["vert_f"]).pack(side="right", padx=3)
            bouton(bt, "🗂 Tri intelligent", self.ouvrir_centre, "#6C5CE7").pack(side="right", padx=3)
            bouton(bt, "🎯 Tri assisté", self.ouvrir_assiste, "#E8590C").pack(side="right", padx=3)
            bouton(bt, "❓ Aide", self.aide, C["vert_f"]).pack(side="right", padx=3)
            bouton(bt, "⚙ Réglages de tri", self.reglages, C["violet"]).pack(side="right", padx=3)
            self.btn_analyse = bouton(bt, "▶ Analyser", self.analyser_clic, C["orange"])
            self.btn_analyse.pack(side="right", padx=3)
            bouton(bt, "📁 Choisir le dossier…", self.choisir, C["bleu"]).pack(side="right", padx=3)

            # barre d'état
            etat = tk.Frame(r, bg=C["bande"])
            etat.pack(fill="x")
            self.var_dossier = tk.StringVar(value="Aucun dossier choisi")
            tk.Label(etat, textvariable=self.var_dossier, bg=C["bande"], fg=C["gris"],
                     font=("Segoe UI", 9)).pack(anchor="w", padx=10)
            self.barre = ttk.Progressbar(etat, mode="determinate", style="Croc.Horizontal.TProgressbar")
            self.barre.pack(fill="x", padx=10, pady=2)
            self.var_msg = tk.StringVar(value="Choisissez le dossier qui contient vos photos 📸")
            tk.Label(etat, textvariable=self.var_msg, bg=C["bande"], fg=C["texte"],
                     font=("Segoe UI", 10, "bold")).pack(anchor="w", padx=10, pady=(0, 3))

            corps = tk.Frame(r, bg=C["bg"])
            corps.pack(fill="both", expand=True, padx=8, pady=6)

            # ---- colonne de gauche
            g = tk.Frame(corps, bg=C["bg"], width=340)
            g.pack(side="left", fill="y")
            g.pack_propagate(False)
            tk.Label(g, text="📍 Périmètre (sous-dossier)", bg=C["bg"], fg=C["texte"],
                     font=("Segoe UI", 10, "bold")).pack(anchor="w")
            self.cb_perim = ttk.Combobox(g, state="readonly")
            self.cb_perim.pack(fill="x", pady=(0, 6))
            self.cb_perim.bind("<<ComboboxSelected>>", self._perimetre_choisi)
            tk.Label(g, text="📂 Catégories", bg=C["bg"], fg=C["texte"],
                     font=("Segoe UI", 12, "bold")).pack(anchor="w")
            self.btn_cat = {}
            for cle, nom, emoji, couleur in CATEGORIES:
                b = tk.Button(g, anchor="w", relief="flat", bd=0, cursor="hand2",
                              font=("Segoe UI", 10, "bold"), padx=10, pady=3,
                              command=lambda k=cle: self.choisir_cat(k))
                b.pack(fill="x", pady=2)
                self.btn_cat[cle] = b

            ttk.Style().configure("TNotebook.Tab", font=("Segoe UI", 9, "bold"), padding=(8, 4))
            nb = ttk.Notebook(g)
            nb.pack(fill="x", pady=(8, 0))
            ia = tk.Frame(nb, bg=C["panneau"], padx=8, pady=6)
            nb.add(ia, text="🧠 Recherche IA")
            tk.Label(ia, text="Que cherchez-vous ?  (ex. : oiseau, renard,\nmésange bleue, chat, coucher de soleil)",
                     bg=C["panneau"], fg=C["texte"], justify="left", font=("Segoe UI", 8)).pack(anchor="w")
            self.var_requete = tk.StringVar()
            e = tk.Entry(ia, textvariable=self.var_requete, font=("Segoe UI", 11),
                         relief="solid", bd=1)
            e.pack(fill="x", pady=4)
            self.entry_req = e
            e.bind("<Return>", lambda ev: self.chercher())
            ligne = tk.Frame(ia, bg=C["panneau"])
            ligne.pack(fill="x")
            tk.Label(ligne, text="Nombre de résultats :", bg=C["panneau"], font=("Segoe UI", 8)).pack(side="left")
            self.var_nres = tk.IntVar(value=200)
            tk.Spinbox(ligne, from_=20, to=5000, increment=50, width=6, textvariable=self.var_nres).pack(side="left", padx=4)
            bouton(ia, "🔎 Chercher", self.chercher, C["bleu"]).pack(fill="x", pady=(6, 2))
            self.btn_ia = bouton(ia, "🧠 Préparer l'IA (à faire une fois)", self.indexer, C["violet"])
            self.btn_ia.pack(fill="x", pady=2)
            self.var_index = tk.StringVar(value="")
            tk.Label(ia, textvariable=self.var_index, bg=C["panneau"], fg=C["bleu"],
                     font=("Segoe UI", 8, "bold"), wraplength=300, justify="left").pack(anchor="w")
            self.var_gpu_info = tk.StringVar(value="")
            tk.Checkbutton(ia, text="⚡ Utiliser la carte graphique (GPU) si possible", variable=self.var_gpu,
                           command=self.maj_gpu_info, bg=C["panneau"], activebackground=C["panneau"],
                           anchor="w", font=("Segoe UI", 9)).pack(fill="x", pady=(6, 0))
            tk.Label(ia, textvariable=self.var_gpu_info, bg=C["panneau"], fg=C["gris"],
                     font=("Segoe UI", 8), wraplength=300, justify="left").pack(anchor="w")

            dup = tk.Frame(nb, bg=C["panneau"], padx=8, pady=6)
            nb.add(dup, text="🧬 Doublons")
            tk.Label(dup, text="Repère les photos identiques ou presque identiques (copies, rafales).",
                     bg=C["panneau"], wraplength=300, justify="left", font=("Segoe UI", 9)).pack(anchor="w")
            tk.Label(dup, text="Sensibilité :", bg=C["panneau"], font=("Segoe UI", 9, "bold")).pack(anchor="w", pady=(8, 0))
            self.var_sens = tk.StringVar(value=self.sens if self.sens in SENSIBILITES else list(SENSIBILITES)[1])
            ttk.Combobox(dup, textvariable=self.var_sens, values=list(SENSIBILITES),
                         state="readonly").pack(fill="x", pady=4)
            bouton(dup, "🧬 Chercher les doublons", self.chercher_doublons, C["vert_f"]).pack(fill="x", pady=2)
            bouton(dup, "☑ Cocher les doublons (garde la meilleure)", self.cocher_doublons_auto,
                   C["rose"]).pack(fill="x", pady=2)
            tk.Label(dup, bg=C["panneau"], fg=C["gris"], wraplength=300, justify="left", font=("Segoe UI", 8),
                     text="Dans chaque groupe, la photo la plus nette est gardée (le RAW est préféré à égalité). "
                          "Les paires RAW + JPG de même nom ne sont pas des doublons. "
                          "Vous pouvez décocher à la main avant de supprimer.").pack(anchor="w", pady=4)

            ret = tk.Frame(nb, bg=C["panneau"], padx=8, pady=6)
            nb.add(ret, text="🎨 Retouche")
            tk.Label(ret, bg=C["panneau"], wraplength=300, justify="left", font=("Segoe UI", 9),
                     text="Retouche manuelle : double-clic sur une photo, puis bouton « 🎨 Retoucher » "
                          "(ou clic droit > Retoucher).\n\nRetouche automatique : exposition, ombres, "
                          "contraste, couleurs et netteté, sur un lot entier. Les originaux ne sont jamais "
                          "modifiés : des copies JPEG sont créées dans un sous-dossier « Retouchees ».").pack(anchor="w")
            bouton(ret, "✨ Retouche auto de cette page", self.retouche_page, C["orange"]).pack(fill="x", pady=(8, 2))
            bouton(ret, "✨ Retouche auto de tout le lot", self.retouche_lot, C["orange"]).pack(fill="x", pady=2)

            # ---- panneau d'infos (à la Lightroom) : aperçu, histogramme, détails, point de netteté
            fi = self.f_info = tk.Frame(corps, bg=C["panneau"], width=300)
            fi.pack_propagate(False)
            if self.var_info_on.get():
                fi.pack(side="right", fill="y", padx=(8, 0))
            tk.Label(fi, text="📋 Photo sélectionnée", bg=C["panneau"], fg=C["texte"],
                     font=("Segoe UI", 11, "bold")).pack(anchor="w", padx=8, pady=(8, 2))
            self.lab_apercu = tk.Label(fi, bg=C["vignette"], fg=C["gris"], text="Cliquez sur une photo\npour voir ses détails",
                                       width=34, height=12)
            self.lab_apercu.pack(padx=8, pady=4)
            self.cv_hist = tk.Canvas(fi, width=280, height=64, bg=C["carte"], highlightthickness=0)
            self.cv_hist.pack(padx=8, pady=2)
            self.var_info_txt = tk.StringVar(value="")
            tk.Label(fi, textvariable=self.var_info_txt, bg=C["panneau"], fg=C["texte"], justify="left", anchor="nw",
                     wraplength=280, font=("Segoe UI", 9)).pack(fill="x", padx=8, pady=4)
            tk.Checkbutton(fi, text="▣ Carré sur la zone la plus nette (F)", variable=self.var_focus,
                           command=self._rendre_apercu, bg=C["panneau"], activebackground=C["panneau"],
                           anchor="w").pack(fill="x", padx=8)
            tk.Label(fi, text="Estimation : zone où les détails sont les plus marqués\n(pas le vrai point d'autofocus).",
                     bg=C["panneau"], fg=C["gris"], justify="left", font=("Segoe UI", 8)).pack(anchor="w", padx=8)
            bouton(fi, "↗ Ouvrir avec…  (E)", lambda: self.popup_externe(None), C["orange"]).pack(fill="x", padx=8, pady=(8, 2))
            bouton(fi, "📂 Afficher dans l'Explorateur", self.explorateur_info, C["bleu"]).pack(fill="x", padx=8, pady=2)

            # ---- zone de droite
            d = self.zone_d = tk.Frame(corps, bg=C["bg"])
            d.pack(side="left", fill="both", expand=True, padx=(10, 0))
            ligne1 = tk.Frame(d, bg=C["bg"])
            ligne1.pack(fill="x")
            self.titre = tk.StringVar()
            tk.Label(ligne1, textvariable=self.titre, bg=C["bg"], fg=C["texte"],
                     font=("Segoe UI", 14, "bold")).pack(side="left")
            tk.Label(ligne1, text="  🔍 Taille des miniatures", bg=C["bg"], fg=C["gris"],
                     font=("Segoe UI", 9)).pack(side="right")
            # curseur placé avant l'étiquette dans l'ordre visuel (droite -> gauche)
            self.var_taille = tk.IntVar(value=self.taille)
            sc = tk.Scale(ligne1, from_=90, to=420, orient="horizontal", variable=self.var_taille,
                          showvalue=False, length=190, bg=C["bg"], highlightthickness=0,
                          troughcolor=C["trough"], activebackground=C["orange"])
            sc.pack(side="right")
            sc.bind("<ButtonRelease-1>", lambda ev: self._taille_changee())

            zone_f = tk.Frame(d, bg=C["bg"])
            zone_f.pack(fill="both", expand=True, pady=4)
            self.defil = tk.Scrollbar(zone_f, orient="vertical")
            self.defil.pack(side="right", fill="y")
            self.zone = tk.Canvas(zone_f, bg=C["bg"], highlightthickness=0, yscrollincrement=40,
                                  yscrollcommand=self.defil.set)
            self.zone.pack(side="left", fill="both", expand=True)
            self.defil.config(command=self.zone.yview)
            self.grille = tk.Frame(self.zone, bg=C["bg"])
            self.zone.create_window((0, 0), window=self.grille, anchor="nw")
            self.grille.bind("<Configure>", lambda e: self.zone.configure(scrollregion=self.zone.bbox("all")))
            self.zone.bind("<Configure>", self._redim)
            self.root.bind_all("<MouseWheel>", self._molette_grille)
            self.root.bind_all("<Button-4>", self._molette_grille)
            self.root.bind_all("<Button-5>", self._molette_grille)

            nav = tk.Frame(d, bg=C["bg"])
            nav.pack(fill="x", pady=2)
            bouton(nav, "« Début", lambda: self.aller_page(0), C["bleu"]).pack(side="left", padx=2)
            bouton(nav, "‹ Précédente", lambda: self.aller(-1), C["bleu"]).pack(side="left", padx=2)
            self.var_page = tk.StringVar()
            tk.Label(nav, textvariable=self.var_page, width=18, bg=C["bg"],
                     font=("Segoe UI", 10, "bold")).pack(side="left")
            bouton(nav, "Suivante ›", lambda: self.aller(1), C["bleu"]).pack(side="left", padx=2)
            bouton(nav, "Fin »", lambda: self.aller_page(10 ** 9), C["bleu"]).pack(side="left", padx=2)
            tk.Label(nav, text="  Aller à la page :", bg=C["bg"], font=("Segoe UI", 9)).pack(side="left")
            self.var_goto = tk.StringVar()
            e_p = tk.Entry(nav, textvariable=self.var_goto, width=6, relief="solid", bd=1)
            e_p.pack(side="left", padx=3)
            e_p.bind("<Return>", lambda ev: self.aller_saisie())
            self.var_pp = tk.StringVar(value=str(self.pp) if self.pp else "Auto (fenêtre)")
            cb = ttk.Combobox(nav, textvariable=self.var_pp, width=14, state="readonly",
                              values=["Auto (fenêtre)", "24", "48", "100", "200", "500"])
            cb.pack(side="right", padx=4)
            cb.bind("<<ComboboxSelected>>", lambda ev: self._pp_changee())
            tk.Label(nav, text="Photos par page :", bg=C["bg"], font=("Segoe UI", 9, "bold")).pack(side="right")
            tk.Label(d, bg=C["bg"], fg=C["gris"], font=("Segoe UI", 9), anchor="w",
                     text="Clic = cocher / décocher · Maj+clic = série · Double-clic = agrandir · Clic droit = menu · "
                          "Suppr = supprimer la sélection · Ctrl+K = tous les raccourcis"
                     ).pack(fill="x")

            lot = tk.LabelFrame(d, text=" Décision sur un lot ", bg=C["bg"], fg=C["rose"],
                                font=("Segoe UI", 10, "bold"), padx=6, pady=6, bd=2)
            lot.pack(fill="x", pady=4)
            bouton(lot, "☑ Tout sélectionner (ce lot)", self.rejeter_categorie, C["rose"]).pack(side="left", padx=3)
            bouton(lot, "☑ Sélectionner cette page", self.rejeter_page, C["rose"]).pack(side="left", padx=3)
            bouton(lot, "☐ Désélectionner cette page", self.garder_page, C["vert"]).pack(side="left", padx=3)
            bouton(lot, "☐ Tout désélectionner (ce lot)", self.garder_categorie, C["vert"]).pack(side="left", padx=3)

            bas = tk.Frame(r, bg=C["bande"])
            bas.pack(fill="x", side="bottom")
            self.var_rej = tk.StringVar(value="Photos sélectionnées pour suppression : 0")
            tk.Label(bas, textvariable=self.var_rej, bg=C["bande"], fg=C["rose"],
                     font=("Segoe UI", 12, "bold")).pack(side="left", padx=10, pady=6)
            self.btn_suppr = bouton(bas, "🗑 Supprimer les photos sélectionnées…", self.supprimer, "#E63946")
            self.btn_suppr.pack(side="right", padx=10, pady=6)
            self.var_jumeaux = tk.BooleanVar(value=False)
            ttk.Checkbutton(bas, variable=self.var_jumeaux,
                            text="Supprimer aussi les fichiers jumeaux (même nom : NEF+JPG, .xmp)"
                            ).pack(side="right", padx=8)

        # ---------- dossier / tâches ----------
        def choisir(self):
            d = filedialog.askdirectory(title="Dossier de photos")
            if d:
                self.dossier = self.racine = os.path.normpath(d)
                self.var_dossier.set(self.dossier)
                self.scores, self.res_paths = {}, []
                self._sauver_config()
                self.recharger()
                self.analyser_clic()

        def _demarrer(self, nom, cible, args):
            self.stop.clear()
            self.tache = nom
            self.btn_analyse.config(text="■ Arrêter", bg=C["rose"])
            threading.Thread(target=cible, args=args, daemon=True).start()

        def _verif_dossier(self):
            if not self.dossier:
                messagebox.showinfo(NOM_APP, "Choisissez d'abord un dossier de photos.")
                return False
            return True

        def analyser_clic(self):
            if self.tache:
                self.stop.set()
                return
            if self._verif_dossier():
                self._demarrer("analyse", lancer_analyse, (self.dossier, self.aq, self.stop))

        def indexer(self):
            if self.tache or not self._verif_dossier():
                if self.tache:
                    messagebox.showinfo(NOM_APP, "Une tâche est déjà en cours.")
                return
            if not self.rows:
                messagebox.showinfo(NOM_APP, "Lancez d'abord l'analyse des photos (bouton ▶ Analyser).")
                return
            if self.n_index == 0 and not messagebox.askyesno(
                    "Préparer l'IA",
                    "L'IA va regarder chacune de vos photos (une seule fois, résultat conservé).\n\n"
                    "• Au premier lancement, elle télécharge ses modèles (environ 350 Mo) : internet requis.\n"
                    "• Pour des dizaines de milliers de photos, comptez de 30 minutes à quelques heures.\n"
                    "• Vous pouvez arrêter et reprendre plus tard.\n\nCommencer ?"):
                return
            self._demarrer("ia", lancer_indexation, (self.dossier, self.aq, self.stop, bool(self.var_gpu.get())))

        def chercher(self):
            if self.tache:
                messagebox.showinfo(NOM_APP, "Une tâche est en cours : attendez la fin ou arrêtez-la.")
                return
            if not self._verif_dossier():
                return
            req = self.var_requete.get().strip()
            if not req:
                messagebox.showinfo(NOM_APP, "Tapez ce que vous cherchez (ex. : oiseau, renard, chat…).")
                return
            try:
                n = max(1, int(self.var_nres.get()))
            except Exception:
                n = 200
            self.tache = "recherche"
            self.btn_analyse.config(text="■ Arrêter", bg=C["rose"])
            threading.Thread(target=lancer_recherche, args=(req, self.dossier, n, self.aq),
                             daemon=True).start()

        def _boucle(self):
            try:
                while True:
                    m = self.aq.get_nowait()
                    if m[0] == "msg":
                        self.var_msg.set(m[1])
                    elif m[0] == "prog":
                        self.barre["maximum"] = m[2]
                        self.barre["value"] = m[1]
                        self.var_msg.set(f"{m[3]} : {m[1]} / {m[2]} photos")
                    elif m[0] == "fin":
                        self._fin_tache(m[1])
                    elif m[0] == "dup":
                        self._fin_dup(m[1])
                    elif m[0] == "assiste":
                        self._fin_assiste(m[1], m[2], m[3])
                    elif m[0] == "info":
                        self._maj_info(*m[1:])
                    elif m[0] == "tri":
                        self._fin_tri(m[1], m[2])
                    elif m[0] == "res":
                        self._fin_tache(f"Recherche IA « {m[1]} » : {len(m[2])} photos proposées, "
                                        "les plus ressemblantes en premier. 🎯", recharger=False)
                        self.res_paths = [p for p, _ in m[2]]
                        self.scores = dict(m[2])
                        self.cat = "recherche"
                        self.page = 0
                        self.reclasser()
            except queue.Empty:
                pass
            try:
                for _ in range(60):
                    gen, chemin, im = self.tq.get_nowait()
                    if gen == self.gen and chemin in self.labels:
                        lab = self.labels[chemin]
                        if im is None:
                            lab.config(text="(illisible)", compound="center")
                        else:
                            ph = ImageTk.PhotoImage(im)
                            self.cache[(chemin, self.taille)] = ph
                            while len(self.cache) > 2500:
                                self.cache.popitem(last=False)
                            lab.config(image=ph, text="")
            except queue.Empty:
                pass
            self.root.after(80, self._boucle)

        def _fin_tache(self, texte, recharger=True, suite=True):
            self.tache = None
            self.btn_analyse.config(text="▶ Analyser", bg=C["orange"])
            self.barre["value"] = 0
            self.var_msg.set(texte)
            if recharger:
                self.recharger()
            if suite:
                self._lancer_suite(texte)

        def _lancer_suite(self, texte=""):
            f, self.suite = self.suite, None
            if f is None:
                return
            if self.stop.is_set() or "rreur" in texte or "interrompue" in texte or "pas encore" in texte:
                return
            self.root.after(150, f)

        # ---------- données ----------
        def recharger(self):
            if not self.dossier:
                return
            conn = ouvrir_db()
            prefixe = self.dossier.rstrip("\\/") + os.sep
            self.rows = []
            if not self.racine or not self.dossier.startswith(self.racine):
                self.racine = self.dossier
            pref_r = self.racine.rstrip("\\/") + os.sep
            sous = Counter()
            for t in conn.execute("SELECT * FROM photos"):
                p0 = t[0]
                if p0.startswith(pref_r):
                    rel = p0[len(pref_r):]
                    sous[rel.split(os.sep)[0] if os.sep in rel else ""] += 1
                if p0.startswith(prefixe):
                    self.rows.append(dict(zip(COLS, t)))
            self.rejets = {p for (p,) in conn.execute("SELECT path FROM rejets")}
            self.n_index = sum(1 for (p,) in conn.execute("SELECT path FROM embeds")
                               if p.startswith(prefixe))
            self.n_avance = sum(1 for (p,) in conn.execute("SELECT path FROM avance") if p.startswith(prefixe))
            self.n_meta = sum(1 for (p,) in conn.execute("SELECT path FROM meta") if p.startswith(prefixe))
            self.n_avance2 = sum(1 for (p,) in conn.execute("SELECT path FROM avance WHERE ver>=?", (VERSION_AVANCE,))
                                 if p.startswith(prefixe))
            self.n_avance_old = sum(1 for (p,) in conn.execute("SELECT path FROM avance WHERE ver>=?", (VERSION_MIN,))
                                    if p.startswith(prefixe))
            conn.close()
            ok = len([r for r in self.rows if not r["err"]])
            self._maj_perimetre(sous)
            self.var_index.set(f"IA : {self.n_index} / {ok} photos prêtes pour la recherche"
                               + ("  ✔" if ok and self.n_index >= ok else ""))
            self.reclasser()

        def _maj_perimetre(self, sous):
            if getattr(self, "cb_perim", None) is None:
                return
            racine = self.racine
            total = sum(sous.values())
            noms = sorted(k for k in sous if k)
            self.perim_chemins = [racine] + [os.path.join(racine, n) for n in noms]
            vals = [f"📁 Tout le dossier ({total})"] + [f"   {n}  ({sous[n]})" for n in noms]
            self.cb_perim["values"] = vals
            try:
                self.cb_perim.current(self.perim_chemins.index(self.dossier))
            except ValueError:
                self.cb_perim.set(f"📁 {os.path.basename(self.dossier)}")

        def _perimetre_choisi(self, e=None):
            k = self.cb_perim.current()
            if k < 0 or k >= len(self.perim_chemins) or self.tache:
                return
            self.dossier = self.perim_chemins[k]
            self.var_dossier.set(self.dossier)
            self.scores, self.res_paths = {}, []
            self.as_data, self.as_res, self.as_paths, self.tri_paths = None, {}, [], []
            self.groupes, self.dup_paths, self.dup_info = [], [], {}
            self._sauver_config()
            self.recharger()
            self.var_msg.set("Périmètre : " + (os.path.relpath(self.dossier, self.racine) if self.dossier != self.racine
                                               else "tout le dossier") + ". Les tris ne portent que sur ces photos.")

        def reclasser(self):
            self.cats = {k: [] for k, *_ in CATEGORIES}
            rowmap = {}
            for r in self.rows:
                rowmap[r["path"]] = r
                self.cats[classer(r, self.seuils)].append(r)
            self.cats["recherche"] = [rowmap[p] for p in self.res_paths if p in rowmap]
            self.set_rows = set(rowmap)
            self.cats["rejetees"] = [r for r in self.rows if r["path"] in self.rejets]
            self.cats["doublons"] = [rowmap[p] for p in self.dup_paths if p in rowmap]
            self.cats["tri"] = [rowmap[p] for p in self.tri_paths if p in rowmap]
            self.cats["assiste"] = [rowmap[p] for p in self.as_paths if p in rowmap]
            for cle, nom, emoji, couleur in CATEGORIES:
                sel = cle == self.cat
                self.btn_cat[cle].config(
                    text=f"{emoji}  {nom}  ({len(self.cats[cle])})",
                    bg=couleur if sel else C["carte"], fg="white" if sel else C["texte"],
                    activebackground=couleur, activeforeground="white",
                    highlightthickness=2, highlightbackground=couleur)
            for cv, cat in self.compte_vars.values():
                cv.set(f"→ {len(self.cats[cat])} photos « {NOMS[cat]} »")
            self._maj_vue()

        def choisir_cat(self, cle):
            self.cat = cle
            self.page = 0
            self.reclasser()

        def _maj_vue(self):
            rows = list(self.cats.get(self.cat, []))
            if self.cat in ("recherche", "doublons", "tri", "assiste"):
                pass  # ordre déjà voulu (ressemblance / groupes)
            elif self.cat == "nette":
                rows.sort(key=lambda r: -r["nettete"])
            elif self.cat in ("sombre", "irrecuperable"):
                rows.sort(key=lambda r: r["lum"])
            else:
                rows.sort(key=lambda r: r["nettete"])
            self.vue = rows
            emoji = next(e for k, _, e, _ in CATEGORIES if k == self.cat)
            nom_cat = self.tri_titre if (self.cat == "tri" and self.tri_titre) else NOMS[self.cat]
            self.titre.set(f"{emoji} {nom_cat} — {len(rows)} photos")
            self.afficher_page()
            self._maj_compteur()

        def _maj_compteur(self):
            n = sum(1 for p in self.rejets if p in self.set_rows)
            self.var_rej.set(f"Photos sélectionnées pour suppression : {n}")
            if getattr(self, "btn_suppr", None) is not None:
                self.btn_suppr.config(text=f"🗑 Supprimer les {n} photos sélectionnées…" if n
                                      else "🗑 Supprimer les photos sélectionnées…")
            b = self.btn_cat.get("rejetees")
            if b is not None:
                emoji = next(e for k, _, e, _ in CATEGORIES if k == "rejetees")
                b.config(text=f"{emoji}  {NOMS['rejetees']}  ({n})")

        # ---------- grille ----------
        def _molette_grille(self, e):
            try:
                z, w = str(self.zone), str(e.widget)
                if w != z and not w.startswith(z + "."):
                    return
                bas = getattr(e, "num", 0) == 5 or getattr(e, "delta", 0) < 0
                self.zone.yview_scroll(3 if bas else -3, "units")
            except Exception:
                pass

        def _mise_en_page(self):
            """Retourne (colonnes, photos par page)."""
            w = max(self.zone.winfo_width() - 4, 500)
            h = max(self.zone.winfo_height(), 300)
            sf = max(1.0, self.root.winfo_fpixels("1i") / 96.0)
            cw = self.taille + int(26 * sf)
            ch = self.ch_mesure or (self.taille + int(110 * sf))
            cols = max(1, w // cw)
            if self.pp:
                return cols, self.pp
            return cols, cols * max(1, h // ch)

        def _redim(self, _e=None):
            if self._redim_id:
                self.root.after_cancel(self._redim_id)
            self._redim_id = self.root.after(250, self._redim_fin)

        def _redim_fin(self):
            self._redim_id = None
            cols, pp = self._mise_en_page()
            if cols != self.cols or pp != self.par_page:
                self.afficher_page()

        def _taille_changee(self):
            self.taille = int(self.var_taille.get())
            self.ch_mesure = None
            self._sauver_config()
            self.afficher_page()

        def _pp_changee(self):
            v = self.var_pp.get()
            self.pp = int(v) if v.isdigit() else None
            self._sauver_config()
            self.page = 0
            self.afficher_page()

        def aller(self, d):
            self.aller_page(self.page + d)

        def aller_page(self, n):
            nb = max(1, (len(self.vue) + self.par_page - 1) // self.par_page)
            self.page = max(0, min(nb - 1, n))
            self.afficher_page()

        def aller_saisie(self):
            try:
                self.aller_page(int(self.var_goto.get().strip()) - 1)
            except ValueError:
                pass

        def _blanc(self):
            ph = self._blancs.get(self.taille)
            if ph is None:
                ph = tk.PhotoImage(width=self.taille, height=self.taille)
                self._blancs[self.taille] = ph
            return ph

        def _creer_cellule(self, i, cols, texte):
            cell = tk.Frame(self.grille, bg=C["carte"], highlightthickness=3, highlightbackground=C["cadre"])
            cell.grid(row=i // cols, column=i % cols, padx=4, pady=4, sticky="n")
            lab = tk.Label(cell, image=self._blanc(), width=self.taille, height=self.taille,
                           bg=C["vignette"], fg=C["gris"], bd=0)
            lab.pack(padx=3, pady=3)
            txt = tk.Label(cell, text=texte, font=("Segoe UI", 8), justify="center",
                           wraplength=self.taille, bg=C["carte"], fg="#444")
            txt.pack()
            bar = tk.Label(cell, font=("Segoe UI", 9, "bold"), cursor="hand2", pady=3)
            bar.pack(fill="x", padx=3, pady=(0, 3))
            return cell, lab, txt, bar

        def _mesurer_cellule(self):
            """Mesure la vraie hauteur d'une cellule (dépend de l'écran) pour remplir la fenêtre."""
            cell, _, _, bar = self._creer_cellule(0, 1, "nom\ninfo\nligne")
            bar.config(text="☐ Sélectionner pour supprimer")
            self.root.update_idletasks()
            self.ch_mesure = cell.winfo_reqheight() + 8
            cell.destroy()

        def _info_texte(self, r):
            p = r["path"]
            if self.cat == "recherche" and p in self.scores:
                t = f"🎯 Score IA {self.scores[p] * 100:.0f}"
            elif self.cat == "assiste" and p in self.as_res:
                t = texte_assiste(self.as_res[p])
            elif self.cat == "tri" and p in self.tri_info:
                t = self.tri_info[p]
            elif self.cat == "doublons" and p in self.dup_info:
                gid, k, nn, ident = self.dup_info[p]
                t = f"Groupe {gid} ({k}/{nn}) · {'identique' if ident else 'similaire'} · Net. {r['nettete']:.0f}"
            else:
                t = f"Netteté {r['nettete']:.0f} · Lum. {r['lum']:.0f}"
            return t

        def afficher_page(self):
            if self.ch_mesure is None:
                self._mesurer_cellule()
            for w in self.grille.winfo_children():
                w.destroy()
            cols, nouveau = self._mise_en_page()
            if nouveau != self.par_page:
                self.page = (self.page * self.par_page) // nouveau
                self.par_page = nouveau
            self.cols = cols
            n = max(1, (len(self.vue) + self.par_page - 1) // self.par_page)
            self.page = min(self.page, n - 1)
            self.var_page.set(f"Page {self.page + 1} / {n}")
            self.labels, self.cellules = {}, {}
            self.gen += 1
            self.zone.yview_moveto(0)
            debut = self.page * self.par_page
            page = self.vue[debut:debut + self.par_page]
            a_charger = []
            for i, r in enumerate(page):
                p = r["path"]
                nom = os.path.basename(p)
                if len(nom) > max(14, self.taille // 7):
                    nom = nom[:max(13, self.taille // 7 - 1)] + "…"
                cell, lab, txt, bar = self._creer_cellule(i, cols, nom + "\n" + self._info_texte(r))
                self.labels[p] = lab
                self.cellules[p] = (cell, [lab, txt], bar)
                idx = debut + i
                for w in (cell, lab, txt, bar):
                    w.bind("<Button-1>", lambda e, pp=p: self.clic(pp, e))
                    w.bind("<Button-3>", lambda e, pp=p: self.menu_contextuel(e, pp))
                for w in (cell, lab, txt):
                    w.bind("<Double-Button-1>", lambda e, pp=p, ii=idx: self.double_clic(pp, ii))
                ph = self.cache.get((p, self.taille))
                if ph is not None:
                    lab.config(image=ph, text="")
                else:
                    a_charger.append(p)
                self._colorier(p)
            if a_charger:
                threading.Thread(target=self._charger_vignettes,
                                 args=(self.gen, a_charger, self.taille), daemon=True).start()

        def _charger_vignettes(self, gen, chemins, taille):
            def un(p):
                if gen != self.gen:
                    return
                try:
                    im = vignette_cache(p, taille)
                except Exception:
                    im = None
                self.tq.put((gen, p, im))
            with ThreadPoolExecutor(max_workers=6) as ex:
                list(ex.map(un, chemins))

        def _colorier(self, p):
            if p not in self.cellules:
                return
            cell, widgets, bar = self.cellules[p]
            rej = p in self.rejets
            bg = C["rejet_bg"] if rej else C["carte"]
            if not rej and self.cat == "assiste" and p in self.as_res:
                et = self.as_res[p]["etat"]
                bg = C["as_ok"] if et == "garde" else (C["as_ko"] if et == "rejet" else bg)
            if not rej and self.cat == "doublons":
                inf = self.dup_info.get(p)
                if inf and inf[0] % 2 == 0:
                    bg = C["dup_alt"]
            bord, epais = ("#E63946" if rej else C["cadre"]), 3
            badge = getattr(cell, "_badge", None)
            if self.cat == "assiste" and p in self.as_res:
                coul, txt_b = COULEURS_ETAT[self.as_res[p]["etat"]]
                bord, epais = coul, 6
                if badge is None:
                    badge = cell._badge = tk.Label(cell, font=("Segoe UI", 10, "bold"), fg="white", padx=8, pady=2)
                badge.config(text=txt_b, bg=coul)
                badge.place(x=8, y=8)
                badge.lift()
            elif badge is not None:
                badge.place_forget()
            cell.config(bg=bg, highlightbackground=bord, highlightthickness=epais)
            for w in widgets[1:]:
                w.config(bg=bg)
            bar.config(text="☑ À SUPPRIMER" if rej else "☐ Sélectionner pour supprimer",
                       bg="#E63946" if rej else C["barre_off"], fg="white" if rej else C["barre_txt"])

        # ---------- sélection pour suppression ----------
        def clic(self, p, e=None):
            """Clic = cocher/décocher. Maj+clic = cocher tout entre la dernière photo et celle-ci."""
            if e is not None and (e.state & 0x1) and getattr(self, "dernier", None):
                chemins = [r["path"] for r in self.vue]
                try:
                    a, b = chemins.index(self.dernier), chemins.index(p)
                except ValueError:
                    a = None
                if a is not None:
                    lo, hi = sorted((a, b))
                    self._definir_rejets(chemins[lo:hi + 1], p not in self.rejets)
                    self.dernier = p
                    return
            self.basculer(p)
            self.dernier = p
            self.afficher_info(p)

        def double_clic(self, p, index):
            self.basculer(p)  # le 1er clic du double-clic avait coché : on annule
            self.agrandir(index)

        def _pousser_undo(self):
            self.undo.append(frozenset(self.rejets))
            del self.undo[:-40]

        def annuler(self):
            if not self.undo:
                self.var_msg.set("Rien à annuler.")
                return
            self._restaurer_rejets(set(self.undo.pop()))
            self.var_msg.set("Dernière action annulée (↶).")

        def _restaurer_rejets(self, cible):
            avant = set(self.rejets)
            conn = ouvrir_db()
            conn.execute("DELETE FROM rejets")
            conn.executemany("INSERT OR IGNORE INTO rejets VALUES(?)", [(p,) for p in cible])
            conn.commit()
            conn.close()
            self.rejets = set(cible)
            for p in avant ^ self.rejets:
                self._colorier(p)
            self._maj_compteur()
            if self.cat == "rejetees":
                self.reclasser()

        def dossier_selections(self):
            d = DOSSIER_APP / "selections"
            d.mkdir(parents=True, exist_ok=True)
            return d

        def sauver_selection(self, auto=False):
            sel = sorted(p for p in self.rejets if p in getattr(self, "set_rows", set()))
            if not sel:
                if not auto:
                    messagebox.showinfo(NOM_APP, "Aucune photo n'est cochée pour suppression : rien à enregistrer.")
                return None
            d = self.dossier_selections()
            f = d / (datetime.now().strftime("%Y%m%d_%H%M%S") + ("_auto" if auto else "") + ".json")
            f.write_text(json.dumps({"date": datetime.now().isoformat(timespec="seconds"), "dossier": self.dossier,
                                     "auto": auto, "fichiers": sel}), encoding="utf-8")
            autos = sorted(d.glob("*_auto.json"))
            for vieux in autos[:-15]:
                try:
                    vieux.unlink()
                except OSError:
                    pass
            if not auto:
                self.var_msg.set(f"Sélection enregistrée ({len(sel)} photos).")
            return f

        def _autosave(self):
            try:
                cle = hash(frozenset(self.rejets))
                if self.rejets and cle != self.dernier_autosave:
                    self.sauver_selection(auto=True)
                    self.dernier_autosave = cle
            except Exception:
                pass
            self.root.after(120000, self._autosave)

        def quitter(self):
            try:
                self.sauver_selection(auto=True)
            except Exception:
                pass
            self.root.destroy()

        def restaurer_selection(self):
            fichiers = sorted(self.dossier_selections().glob("*.json"), reverse=True)
            if not fichiers:
                messagebox.showinfo(NOM_APP, "Aucune sélection enregistrée pour l'instant.\n"
                                             "Elles sont créées automatiquement avant chaque suppression et à la fermeture.")
                return
            top = tk.Toplevel(self.root)
            top.title("Restaurer une sélection")
            top.configure(bg=C["bg"])
            top.transient(self.root)
            tk.Label(top, text="💾 Sélections enregistrées", font=("Segoe UI", 13, "bold")).pack(anchor="w", padx=12, pady=(10, 2))
            lb = tk.Listbox(top, width=70, height=12, activestyle="none")
            lb.pack(padx=12, pady=6, fill="both", expand=True)
            infos = []
            for f in fichiers:
                try:
                    d = json.loads(f.read_text(encoding="utf-8"))
                    infos.append((f, d))
                    lb.insert("end", f"{d.get('date', '?').replace('T', ' ')}  —  {len(d.get('fichiers', []))} photos  —  "
                                     f"{'automatique' if d.get('auto') else 'manuelle'}  —  {os.path.basename(d.get('dossier', ''))}")
                except Exception:
                    pass

            def charger(remplacer):
                k = lb.curselection()
                if not k:
                    return
                d = infos[k[0]][1]
                existants = [p for p in d.get("fichiers", []) if p in self.set_rows]
                self._pousser_undo()
                self._restaurer_rejets((set() if remplacer else set(self.rejets)) | set(existants))
                manque = len(d.get("fichiers", [])) - len(existants)
                self.var_msg.set(f"{len(existants)} photos recochées" + (f" ({manque} introuvables dans le périmètre actuel)" if manque else "") + ".")
                top.destroy()

            def effacer():
                k = lb.curselection()
                if k:
                    try:
                        infos[k[0]][0].unlink()
                    except OSError:
                        pass
                    lb.delete(k[0])
                    del infos[k[0]]
            lig = tk.Frame(top)
            lig.pack(pady=8)
            bouton(lig, "➕ Ajouter à ma sélection", lambda: charger(False), C["vert"]).pack(side="left", padx=3)
            bouton(lig, "↺ Remplacer ma sélection", lambda: charger(True), C["orange"]).pack(side="left", padx=3)
            bouton(lig, "🗑 Supprimer cette sauvegarde", effacer, "#E63946").pack(side="left", padx=3)

        def basculer(self, p):
            self._pousser_undo()
            conn = ouvrir_db()
            if p in self.rejets:
                self.rejets.discard(p)
                conn.execute("DELETE FROM rejets WHERE path=?", (p,))
            else:
                self.rejets.add(p)
                conn.execute("INSERT OR IGNORE INTO rejets VALUES(?)", (p,))
            conn.commit()
            conn.close()
            self._colorier(p)
            self._maj_compteur()

        def _definir_rejets(self, chemins, rejeter):
            self._pousser_undo()
            conn = ouvrir_db()
            if rejeter:
                self.rejets.update(chemins)
                conn.executemany("INSERT OR IGNORE INTO rejets VALUES(?)", [(p,) for p in chemins])
            else:
                self.rejets.difference_update(chemins)
                conn.executemany("DELETE FROM rejets WHERE path=?", [(p,) for p in chemins])
            conn.commit()
            conn.close()
            for p in chemins:
                self._colorier(p)
            self._maj_compteur()

        def rejeter_page(self):
            debut = self.page * self.par_page
            self._definir_rejets([r["path"] for r in self.vue[debut:debut + self.par_page]], True)

        def garder_page(self):
            debut = self.page * self.par_page
            self._definir_rejets([r["path"] for r in self.vue[debut:debut + self.par_page]], False)

        def rejeter_categorie(self):
            if not self.vue:
                return
            if messagebox.askyesno(
                    "Tout sélectionner",
                    f"Cocher les {len(self.vue)} photos de « {NOMS[self.cat]} » pour suppression ?\n\n"
                    "Rien n'est supprimé maintenant : vous pourrez ensuite décocher une à une "
                    "les photos à garder, puis valider."):
                self._definir_rejets([r["path"] for r in self.vue], True)

        def garder_categorie(self):
            self._definir_rejets([r["path"] for r in self.vue], False)

        # ---------- divers ----------
        def agrandir(self, index):
            if 0 <= index < len(self.vue):
                Visionneuse(self, index)

        def menu_contextuel(self, event, p):
            m = tk.Menu(self.root, tearoff=0)
            m.add_command(label="🔍 Agrandir", command=lambda: self.agrandir(
                next((i for i, r in enumerate(self.vue) if r["path"] == p), 0)))
            m.add_command(label="🎨 Retoucher cette photo…", command=lambda: FenetreRetouche(self, p))
            sous = tk.Menu(m, tearoff=0)
            self.construire_menu_externe(sous, [p])
            m.add_cascade(label="↗ Ouvrir avec…", menu=sous)
            m.add_command(label="Afficher dans l'Explorateur",
                          command=lambda: os.name == "nt" and os.system(
                              f'explorer /select,"{os.path.normpath(p)}"'))
            m.add_command(label="☑ Cocher / décocher pour suppression", command=lambda: self.basculer(p))
            if self.cat == "assiste" and p in self.as_res:
                m.add_separator()
                m.add_command(label="✔ Tri assisté : forcer « sélectionnée »", command=lambda: self.as_forcer(p, "garde"))
                m.add_command(label="✖ Tri assisté : forcer « rejetée »", command=lambda: self.as_forcer(p, "rejet"))
                if p in self.as_force:
                    m.add_command(label="↺ Tri assisté : annuler mon choix", command=lambda: self.as_forcer(p, None))
            m.add_separator()
            m.add_command(label="🗑 Supprimer cette photo seulement…", command=lambda: self.supprimer_une(p))
            m.tk_popup(event.x_root, event.y_root)

        # ---------- GPU ----------
        def maj_gpu_info(self):
            try:
                import onnxruntime  # noqa: F401
            except Exception:
                self.var_gpu_info.set("Module IA non installé (voir 1_INSTALLER.bat).")
                return
            veut = bool(self.var_gpu.get())
            prov, nom = choisir_providers(veut)
            if veut and prov[0] == "CPUExecutionProvider":
                self.var_gpu_info.set("Calcul IA : processeur (CPU). Pour utiliser votre carte graphique, "
                                      "lancez 4_ACTIVER_GPU.bat.")
            else:
                self.var_gpu_info.set(f"Calcul IA : {nom}")
            self._sauver_config()

        # ---------- doublons ----------
        def chercher_doublons(self):
            if self.tache:
                messagebox.showinfo(NOM_APP, "Une tâche est déjà en cours.")
                return
            if not self._verif_dossier():
                return
            if not self.rows:
                messagebox.showinfo(NOM_APP, "Lancez d'abord l'analyse des photos (bouton ▶ Analyser).")
                return
            self._sauver_config()
            self._demarrer("doublons", lancer_doublons,
                           (self.dossier, SENSIBILITES.get(self.var_sens.get(), 6), self.aq, self.stop))

        def _fin_dup(self, res):
            self._fin_tache("", recharger=False, suite=False)
            self.groupes = res
            self.dup_paths, self.dup_info = [], {}
            for gid, (g, ident) in enumerate(res, start=1):
                for k, p in enumerate(g, start=1):
                    self.dup_paths.append(p)
                    self.dup_info[p] = (gid, k, len(g), ident)
            nb_ident = sum(1 for _, i in res if i)
            if res:
                self.var_msg.set(f"{len(res)} groupes trouvés (dont {nb_ident} de copies strictement identiques), "
                                 f"{len(self.dup_paths)} photos concernées. « Cocher les doublons » garde la "
                                 "meilleure de chaque groupe. 🧬")
            else:
                self.var_msg.set("Aucun doublon ni photo similaire trouvé. ✔")
            self.cat = "doublons"
            self.page = 0
            self.reclasser()
            self._lancer_suite()

        def cocher_doublons_auto(self):
            if not self.groupes:
                messagebox.showinfo(NOM_APP, "Cherchez d'abord les doublons (bouton « Chercher les doublons »).")
                return
            rowmap = {r["path"]: r for r in self.rows}
            a_cocher = []

            def cle(r):
                return (round(r["nettete"] / 10.0), os.path.splitext(r["path"])[1].lower() in RAW_EXTS, r["size"])
            for g, _ in self.groupes:
                membres = [rowmap[p] for p in g if p in rowmap]
                if len(membres) < 2:
                    continue
                meilleur = max(membres, key=cle)
                a_cocher += [r["path"] for r in membres
                             if r is not meilleur and not _meme_prise(r["path"], meilleur["path"])]
            if not a_cocher:
                messagebox.showinfo(NOM_APP, "Rien à cocher.")
                return
            if messagebox.askyesno(
                    "Cocher les doublons",
                    f"{len(a_cocher)} photos vont être cochées « À SUPPRIMER » : toutes sauf la meilleure "
                    "de chaque groupe (la plus nette ; le RAW est préféré à égalité).\n\n"
                    "Rien n'est supprimé maintenant : vous pourrez vérifier et décocher dans la catégorie "
                    "« SÉLECTION à supprimer ».\n\nContinuer ?"):
                self._definir_rejets(a_cocher, True)
                self.var_msg.set(f"{len(a_cocher)} doublons cochés. Vérifiez dans « SÉLECTION à supprimer », "
                                 "puis validez la suppression.")

        # ---------- retouche automatique ----------
        def retouche_page(self):
            debut = self.page * self.par_page
            self._retouche_auto([r["path"] for r in self.vue[debut:debut + self.par_page]], "de cette page")

        def retouche_lot(self):
            self._retouche_auto([r["path"] for r in self.vue], f"du lot « {NOMS[self.cat]} »")

        def _retouche_auto(self, chemins, quoi):
            if self.tache:
                messagebox.showinfo(NOM_APP, "Une tâche est déjà en cours.")
                return
            if not chemins:
                messagebox.showinfo(NOM_APP, "Aucune photo à retoucher ici.")
                return
            if not messagebox.askyesno(
                    "Retouche automatique",
                    f"Créer une version retouchée automatiquement (exposition, ombres, contraste, couleurs, "
                    f"netteté) de {len(chemins)} photo(s) {quoi} ?\n\n"
                    "• Les originaux ne sont PAS modifiés.\n"
                    "• Les copies JPEG sont enregistrées dans un sous-dossier « Retouchees ».\n"
                    "• Les RAW sont développés en pleine résolution : c'est plus lent.\n\nContinuer ?"):
                return
            self._demarrer("retouche", lancer_retouche_lot, (list(chemins), None, self.aq, self.stop))

        # ---------- réglages ----------
        # ---------- TRI ASSISTÉ (comme Lightroom) ----------
        def _as_lire(self):
            p = self.as_params
            for k, v in self.as_vars.items():
                p[k] = v.get()
            return p

        def ouvrir_assiste(self):
            if self.dlg_as is not None:
                try:
                    self.dlg_as.lift()
                    self._as_maj_compte()
                    return
                except Exception:
                    self.dlg_as = None
            top = self.dlg_as = tk.Toplevel(self.root)
            top.title("Tri assisté")
            top.configure(bg=C["bg"])
            top.geometry("430x900")
            top.protocol("WM_DELETE_WINDOW", lambda: (setattr(self, "dlg_as", None), top.destroy()))
            _cv = tk.Canvas(top, bg=C["bg"], highlightthickness=0)
            _sb = ttk.Scrollbar(top, orient="vertical", command=_cv.yview)
            cont = tk.Frame(_cv, bg=C["bg"])
            cont.bind("<Configure>", lambda e: _cv.configure(scrollregion=_cv.bbox("all")))
            _fen = _cv.create_window((0, 0), window=cont, anchor="nw")
            _cv.bind("<Configure>", lambda e: _cv.itemconfigure(_fen, width=e.width))
            _cv.configure(yscrollcommand=_sb.set)
            _sb.pack(side="right", fill="y")
            _cv.pack(side="left", fill="both", expand=True)
            _cv.bind_all("<MouseWheel>", lambda e: _cv.yview_scroll(int(-e.delta / 120), "units") if self.dlg_as is not None else None)
            P = self.as_params
            self.as_vars = {
                "sujet": tk.BooleanVar(value=P["sujet"]), "seuil": tk.IntVar(value=P["seuil"]),
                "yeux_nets": tk.BooleanVar(value=P["yeux_nets"]), "yeux_ouverts": tk.BooleanVar(value=P["yeux_ouverts"]),
                "expo": tk.BooleanVar(value=P["expo"]), "rates": tk.BooleanVar(value=P["rates"]),
                "docs": tk.BooleanVar(value=P["docs"]), "heure": tk.BooleanVar(value=P["heure"]),
                "secondes": tk.IntVar(value=P["secondes"]), "simil": tk.BooleanVar(value=P["simil"]),
                "refuser_piles": tk.BooleanVar(value=P["refuser_piles"]), "vue": tk.StringVar(value=P["vue"]),
                "af": tk.BooleanVar(value=P["af"]), "rate": tk.IntVar(value=P["rate"]),
                "auto": tk.BooleanVar(value=P["auto"]), "garde_pct": tk.IntVar(value=P["garde_pct"]),
                "rate_pct": tk.IntVar(value=P["rate_pct"])}
            V = self.as_vars
            tk.Label(cont, text="🎯 Tri assisté", font=("Segoe UI", 15, "bold"), fg="#E8590C").pack(anchor="w", padx=12, pady=(10, 0))
            tk.Label(cont, text="Le programme sélectionne les meilleures photos et refuse les ratées, puis empile les rafales. "
                               "Rien n'est supprimé : vous vérifiez avant.", fg=C["gris"], wraplength=370,
                     justify="left", font=("Segoe UI", 9)).pack(anchor="w", padx=12, pady=(0, 6))

            def bloc(titre):
                f = tk.Frame(cont, bg=C["panneau"], padx=10, pady=6)
                f.pack(fill="x", padx=10, pady=4)
                tk.Label(f, text=titre, bg=C["panneau"], font=("Segoe UI", 10, "bold")).pack(anchor="w")
                return f

            def case(f, cle, texte):
                tk.Checkbutton(f, text=texte, variable=V[cle], command=self.as_recalculer, bg=C["panneau"],
                               activebackground=C["panneau"], anchor="w", font=("Segoe UI", 10)).pack(fill="x")
            lg0 = tk.Frame(cont, bg=C["bg"])
            lg0.pack(fill="x", padx=12)
            for coul, txt in (("#1E9E5A", "Verte = sélectionnée"), ("#E8590C", "Orange = rejetée"), ("#6B6B6B", "Grise = non retenue")):
                tk.Label(lg0, text=txt, bg=coul, fg="white", padx=6, font=("Segoe UI", 8, "bold")).pack(side="left", padx=2)
            f = bloc("Sélection")
            lp = tk.Frame(f, bg=C["panneau"])
            lp.pack(fill="x")
            tk.Label(lp, text="Préréglage :", bg=C["panneau"], font=("Segoe UI", 9)).pack(side="left")
            self.var_as_preset = tk.StringVar(value="Équilibré (50)")
            cbp = ttk.Combobox(lp, textvariable=self.var_as_preset, state="readonly", width=16,
                               values=["Prudent (35)", "Équilibré (50)", "Strict (65)"])
            cbp.pack(side="left", padx=6)
            cbp.bind("<<ComboboxSelected>>", self.as_preset)
            case(f, "auto", "⚖ Seuils automatiques (adaptés à MA collection)")
            for cle_, txt_ in (("garde_pct", "garder les meilleures (%) → vertes"), ("rate_pct", "refuser les pires (%) → orange")):
                sp = tk.Scale(f, from_=0, to=90 if cle_ == "garde_pct" else 50, orient="horizontal", variable=V[cle_],
                              bg=C["panneau"], highlightthickness=0, troughcolor=C["trough"], length=330, label=txt_)
                sp.pack(fill="x", padx=8)
                sp.bind("<ButtonRelease-1>", lambda e: (V["auto"].set(True), self.as_recalculer()))
            case(f, "sujet", "Mise au point du sujet")
            case(f, "af", "Mesurer au point d'autofocus de l'appareil (si connu)")
            sc = tk.Scale(f, from_=0, to=100, orient="horizontal", variable=V["seuil"], bg=C["panneau"],
                          highlightthickness=0, troughcolor=C["trough"], showvalue=True, length=330)
            sc.pack(fill="x", padx=8)
            sc.bind("<ButtonRelease-1>", lambda e: self.as_manuel())
            li = tk.Frame(f, bg=C["panneau"])
            li.pack(fill="x", padx=8)
            tk.Label(li, text="Moins nette", bg=C["panneau"], fg=C["gris"], font=("Segoe UI", 8)).pack(side="left")
            tk.Label(li, text="Nette", bg=C["panneau"], fg=C["gris"], font=("Segoe UI", 8)).pack(side="right")
            case(f, "yeux_nets", "Mise au point des yeux")
            case(f, "yeux_ouverts", "Yeux ouverts")
            f = bloc("Refuser")
            case(f, "expo", "Problèmes d'exposition")
            case(f, "rates", "Ratés (sujet flou ou bougé)")
            sc3 = tk.Scale(f, from_=1, to=60, orient="horizontal", variable=V["rate"], bg=C["panneau"], highlightthickness=0,
                           troughcolor=C["trough"], length=330, label="« raté » = score du sujet sous…")
            sc3.pack(fill="x", padx=8)
            sc3.bind("<ButtonRelease-1>", lambda e: self.as_manuel())
            case(f, "docs", "Documents / captures d'écran")
            f = bloc("Empiler automatiquement")
            case(f, "heure", "Heure de la capture")
            sc2 = tk.Scale(f, from_=1, to=60, orient="horizontal", variable=V["secondes"], bg=C["panneau"],
                           highlightthickness=0, troughcolor=C["trough"], length=330, label="écart maximal (secondes)")
            sc2.pack(fill="x", padx=8)
            sc2.bind("<ButtonRelease-1>", lambda e: self.as_recalculer())
            case(f, "simil", "Similitude visuelle (doublons / rafales)")
            case(f, "refuser_piles", "Refuser aussi les moins bonnes de chaque pile")
            bouton(cont, "▶ Lancer / mettre à jour le tri assisté", self.lancer_assiste, "#E8590C").pack(fill="x", padx=12, pady=8)
            f = bloc("Consulter")
            lg = tk.Frame(f, bg=C["panneau"])
            lg.pack()
            for val, txt in (("tout", "Tout (vert + orange)"), ("garde", "✔ Sélections"), ("rejet", "✖ Rejets")):
                tk.Radiobutton(lg, text=txt, value=val, variable=V["vue"], command=self.as_afficher, indicatoron=False,
                               bg=C["carte"], selectcolor="#E8590C", padx=12, pady=3, font=("Segoe UI", 10, "bold")
                               ).pack(side="left", padx=3)
            self.var_as_compte = tk.StringVar(value="Pas encore lancé")
            tk.Label(f, textvariable=self.var_as_compte, bg=C["panneau"], fg=C["gris"], font=("Segoe UI", 10)).pack(pady=4)
            bouton(cont, "☑ Cocher les rejetées pour suppression", self.as_cocher_rejets, C["rose"]).pack(fill="x", padx=12, pady=(6, 2))
            bouton(cont, "📁 Copier les sélectionnées dans un dossier…", self.as_copier_selection, C["vert"]).pack(fill="x", padx=12, pady=2)
            bouton(cont, "📄 Exporter le résultat (CSV)", self.as_exporter, C["bleu"]).pack(fill="x", padx=12, pady=2)
            tk.Label(cont, text="Astuce : clic droit sur une photo > forcer « sélectionnée » ou « rejetée » pour corriger le programme.",
                     fg=C["gris"], wraplength=370, justify="left", font=("Segoe UI", 8)).pack(anchor="w", padx=12)
            tk.Label(cont, text="Le score « sujet » va de 0 (flou) à 100 (très net). Ajustez le curseur : le décompte se met à jour "
                               "tout de suite. L'échelle est générale (non calibrée sur vos photos) : réglez le curseur "
                               "en regardant les résultats.", fg=C["gris"], wraplength=370, justify="left",
                     font=("Segoe UI", 8)).pack(anchor="w", padx=12, pady=4)
            self._as_maj_compte()

        def _as_maj_compte(self):
            if self.dlg_as is None or not self.as_res:
                return
            g = sum(1 for i in self.as_res.values() if i["etat"] == "garde")
            r = sum(1 for i in self.as_res.values() if i["etat"] == "rejet")
            self.var_as_compte.set(f"{g} sélectionnée(s), {r} rejetée(s)  —  sur {len(self.as_res)} photos")

        def lancer_assiste(self, tentes=frozenset()):
            if not self._libre():
                return
            if not self.rows:
                messagebox.showinfo(NOM_APP, "Lancez d'abord l'analyse des photos (bouton ▶ Analyser).")
                return
            prm = self._as_lire()
            self._sauver_config()
            ok = len([r for r in self.rows if not r["err"]])
            def relance_apres(etape):
                return lambda: self.lancer_assiste(tentes | {etape})
            if self.n_avance2 < ok and "avance" not in tentes:
                lancer = True
                if self.n_avance_old == 0:
                    lancer = messagebox.askyesno(
                        NOM_APP, "Le tri assisté a besoin d'une analyse fine de chaque photo (netteté du sujet, yeux…).\n"
                                 "C'est long la première fois (plusieurs minutes pour des milliers de photos), "
                                 "mais l'analyse reprend là où elle s'est arrêtée.\n\nLancer maintenant ?")
                    if not lancer:
                        return
                elif not self.refus_maj:
                    lancer = messagebox.askyesno(
                        NOM_APP, f"Une analyse plus précise est disponible (point d'autofocus de l'appareil, visages et yeux "
                                 f"améliorés) : {ok - self.n_avance2} photo(s) à mettre à jour.\n\n"
                                 "Oui = la lancer maintenant (reprise possible)\nNon = utiliser l'analyse actuelle")
                    self.refus_maj = not lancer
                else:
                    lancer = False
                if lancer:
                    self.var_msg.set("Analyse fine nécessaire : lancement automatique…")
                    self.preparer_avance(relance_apres("avance"))
                    return
            if prm["heure"] and self.n_meta < len(self.rows) and "meta" not in tentes:
                self.preparer_meta(relance_apres("meta"))
                return
            if prm["simil"] and not self.groupes and "dup" not in tentes:
                self.var_msg.set("Recherche des doublons nécessaire : lancement automatique…")
                self.suite = relance_apres("dup")
                self.chercher_doublons()
                return
            self._demarrer("assiste", lancer_assiste_donnees, (self.dossier, self.aq))

        def _fin_assiste(self, av, meta, forces=None):
            self._fin_tache("", recharger=False, suite=False)
            self.as_data = (av, meta)
            self.as_force = dict(forces or {})
            self.as_recalculer(afficher=True)

        def as_recalculer(self, afficher=False, garder=False):
            if self.as_data is None:
                return
            prm = self._as_lire()
            av, meta = self.as_data
            if prm.get("auto"):
                sc = scores_sujets({r["path"]: r for r in self.rows}, av, prm)
                th = seuils_automatiques(sc, prm["garde_pct"], prm["rate_pct"])
                if th:
                    prm["seuil"], prm["rate"] = th
                    if self.dlg_as is not None:
                        try:
                            self.as_vars["seuil"].set(th[0])
                            self.as_vars["rate"].set(th[1])
                        except Exception:
                            pass
            self._sauver_config()
            self.as_res = calcul_assiste(self.rows, self.seuils, av, meta, self.groupes, prm)
            for p, e in self.as_force.items():
                if p in self.as_res:
                    self.as_res[p]["etat"] = e
                    self.as_res[p]["raisons"].append("Choix manuel")
            self._as_maj_compte()
            self.as_afficher(afficher, garder)

        def as_forcer(self, p, etat):
            """Corrige à la main le verdict d'une photo (etat : garde / rejet / neutre, ou None pour annuler)."""
            conn = ouvrir_db()
            if etat is None:
                self.as_force.pop(p, None)
                conn.execute("DELETE FROM as_force WHERE path=?", (p,))
            else:
                self.as_force[p] = etat
                conn.execute("INSERT OR REPLACE INTO as_force VALUES(?,?)", (p, etat))
            conn.commit()
            conn.close()
            self.as_recalculer(afficher=True, garder=True)

        def as_preset(self, e=None):
            """Préréglages : part des photos gardées (Prudent = on garde beaucoup, Strict = on garde peu)."""
            v = {"Prudent": 70, "Équilibré": 50, "Strict": 30}.get(self.var_as_preset.get().split(" ")[0])
            if v is not None:
                self.as_vars["auto"].set(True)
                self.as_vars["garde_pct"].set(v)
                self.as_recalculer()

        def as_manuel(self):
            """Un curseur de seuil a été déplacé à la main : on quitte les seuils automatiques."""
            self.as_vars["auto"].set(False)
            self.as_recalculer()

        def as_exporter(self):
            if not self.as_res:
                messagebox.showinfo(NOM_APP, "Lancez d'abord le tri assisté.")
                return
            f = filedialog.asksaveasfilename(title="Exporter le résultat", defaultextension=".csv",
                                             initialfile="tri_assiste.csv", filetypes=[("Tableur CSV", "*.csv")])
            if not f:
                return
            with open(f, "w", newline="", encoding="utf-8-sig") as fh:
                w = csv.writer(fh, delimiter=";")
                w.writerow(["Fichier", "Verdict", "Score sujet", "Score yeux", "Pile", "Raisons"])
                for p, i in sorted(self.as_res.items()):
                    w.writerow([p, {"garde": "Sélectionnée", "rejet": "Rejetée", "neutre": "Non retenue"}[i["etat"]],
                                f"{i['S']:.0f}", "" if i["Se"] is None else f"{i['Se']:.0f}", i["pile"] or "",
                                " ; ".join(i["raisons"])])
            self.var_msg.set(f"Résultat exporté : {f}")

        def as_copier_selection(self):
            sel = [p for p, i in self.as_res.items() if i["etat"] == "garde"]
            if not sel:
                messagebox.showinfo(NOM_APP, "Aucune photo sélectionnée pour l'instant.")
                return
            dest = filedialog.askdirectory(title="Dossier où COPIER les photos sélectionnées")
            if not dest:
                return
            if not messagebox.askyesno(NOM_APP, f"{len(sel)} photos sélectionnées vont être COPIÉES (les originaux ne bougent pas) vers :\n"
                                                f"{dest}\n\nContinuer ?"):
                return
            pris, plan = set(), []
            for p in sel:
                base, ext = os.path.splitext(os.path.basename(p))
                c, k = os.path.join(dest, base + ext), 2
                while c.lower() in pris or os.path.exists(c):
                    c = os.path.join(dest, f"{base}_{k}{ext}")
                    k += 1
                pris.add(c.lower())
                plan.append((p, c))
            if not self.tache:
                self._demarrer("organisation", lancer_organisation, (plan, "copier", dest, self.aq, self.stop))

        def as_afficher(self, force=True, garder=False):
            if not self.as_res:
                return
            prm = self._as_lire()
            self.as_paths = vue_assiste(self.as_res, prm["vue"], self.as_data[1])
            g = sum(1 for i in self.as_res.values() if i["etat"] == "garde")
            r = sum(1 for i in self.as_res.values() if i["etat"] == "rejet")
            ign = len([x for x in self.rows if not x["err"]]) - len(self.as_res)
            self.var_msg.set(f"Tri assisté : {g} sélectionnée(s), {r} rejetée(s) sur {len(self.as_res)} photos analysées. 🎯  Vert = sélectionnée · Orange = rejetée · Gris = non retenue"
                             + (f" ({ign} photo(s) illisibles ou absentes ignorées)" if ign > 0 else ""))
            self.cat = "assiste"
            if not garder:
                self.page = 0
            self.reclasser()

        def as_cocher_rejets(self):
            rej = [p for p, i in self.as_res.items() if i["etat"] == "rejet"]
            if not rej:
                messagebox.showinfo(NOM_APP, "Aucune photo rejetée pour l'instant : lancez le tri assisté.")
                return
            if messagebox.askyesno(NOM_APP, f"{len(rej)} photos rejetées vont être cochées « À SUPPRIMER ».\n"
                                            "Rien n'est supprimé maintenant : vous pourrez vérifier dans "
                                            "« SÉLECTION à supprimer » avant de valider.\n\nContinuer ?"):
                self._definir_rejets(rej, True)
                self.var_msg.set(f"{len(rej)} photos rejetées cochées. Vérifiez dans « SÉLECTION à supprimer ».")

        # ---------- calibration du tri assisté ----------
        def ouvrir_calibration(self):
            if self.as_data is None:
                messagebox.showinfo(NOM_APP, "Lancez d'abord le tri assisté (🎯) pour que les photos soient analysées, "
                                             "puis revenez ici.")
                return
            av, meta = self.as_data
            prm = dict(self.as_params)
            cand = []
            for p, a in av.items():
                if p in self.set_rows and a and (a.get("ver") or 0) >= VERSION_MIN and a.get("ok"):
                    ut = bool(prm.get("af", True) and a.get("sujet_af") is not None and a.get("af_x") is not None)
                    cand.append((score_sujet(a["sujet_af"] if ut else a["sujet"]), p, a, ut))
            if len(cand) < 12:
                messagebox.showinfo(NOM_APP, "Pas assez de photos analysées pour calibrer (minimum 12).")
                return
            cand.sort(key=lambda t: t[0])
            n = min(40, len(cand))
            idx = sorted({int(i * (len(cand) - 1) / (n - 1)) for i in range(n)})
            ech = [cand[i] for i in idx]
            random.shuffle(ech)
            etat = {"i": 0, "labels": [], "ph": None}
            top = tk.Toplevel(self.root)
            top.title("Calibrer le tri assisté")
            top.configure(bg=C["bg"])
            top.geometry("900x760")
            tk.Label(top, text="Jugez la netteté du SUJET (le carré marque la zone mesurée). Le programme en déduit les bons seuils.",
                     wraplength=860, justify="left").pack(anchor="w", padx=12, pady=6)
            cv = tk.Canvas(top, bg="#1f1f1f", highlightthickness=0, width=860, height=560)
            cv.pack(padx=12)
            var_n = tk.StringVar()
            tk.Label(top, textvariable=var_n, font=("Segoe UI", 10, "bold")).pack(pady=4)

            def montrer():
                if etat["i"] >= len(ech):
                    finir()
                    return
                sc, p, a, ut = ech[etat["i"]]
                var_n.set(f"Photo {etat['i'] + 1} / {len(ech)}  —  {os.path.basename(p)}   (touches : 1 = nette, 2 = passable, 3 = ratée, Espace = passer)")
                cv.delete("all")
                cv.create_text(430, 280, text="Chargement…", fill="white", font=("Segoe UI", 14))
                top.update_idletasks()
                try:
                    im = ouvrir_image(p, 1400, "RGB")
                    w0, h0 = im.size
                    k = min(860 / w0, 560 / h0)
                    vue = im.resize((max(1, int(w0 * k)), max(1, int(h0 * k))), Image.LANCZOS)
                    d = ImageDraw.Draw(vue)
                    if ut and a.get("af_x") is not None:
                        cx, cy = a["af_x"], a["af_y"]
                    else:
                        cx, cy = a["sujet_x"] or 0.5, a["sujet_y"] or 0.5
                    r0 = 0.08 * min(vue.size)
                    d.rectangle((cx * vue.size[0] - r0, cy * vue.size[1] - r0, cx * vue.size[0] + r0, cy * vue.size[1] + r0),
                                outline=(60, 190, 255) if ut else (255, 217, 61), width=3)
                    etat["ph"] = ImageTk.PhotoImage(vue)
                    cv.delete("all")
                    cv.create_image(430, 280, image=etat["ph"])
                except Exception:
                    cv.delete("all")
                    cv.create_text(430, 280, text="Photo illisible", fill="white")

            def juger(l):
                if etat["i"] < len(ech):
                    if l:
                        etat["labels"].append((ech[etat["i"]][0], l))
                    etat["i"] += 1
                    montrer()

            def finir():
                res = calibrer(etat["labels"])
                if res is None:
                    messagebox.showinfo(NOM_APP, "Il faut au moins 6 photos jugées, dont une « nette » et une « ratée ».", parent=top)
                    return
                keep, rate = res
                if messagebox.askyesno(NOM_APP, f"D'après vos {len(etat['labels'])} jugements :\n\n"
                                                f"• seuil « sélectionnée » (curseur Moins nette ↔ Nette) : {keep}\n"
                                                f"• seuil « raté » : {rate}\n\nAppliquer ces réglages ?", parent=top):
                    self.as_params["seuil"], self.as_params["rate"], self.as_params["auto"] = keep, rate, False
                    if self.dlg_as is not None:
                        try:
                            self.as_vars["seuil"].set(keep)
                            self.as_vars["rate"].set(rate)
                            self.as_vars["auto"].set(False)
                        except Exception:
                            pass
                    self._sauver_config()
                    self.as_recalculer(afficher=True)
                top.destroy()
            lig = tk.Frame(top)
            lig.pack(pady=8)
            bouton(lig, "✔ Nette (1)", lambda: juger("nette"), C["vert"]).pack(side="left", padx=4)
            bouton(lig, "~ Passable (2)", lambda: juger("passable"), C["orange"]).pack(side="left", padx=4)
            bouton(lig, "✖ Ratée (3)", lambda: juger("ratee"), "#E63946").pack(side="left", padx=4)
            bouton(lig, "↷ Passer (Espace)", lambda: juger(None), C["gris"]).pack(side="left", padx=4)
            bouton(lig, "✔ Terminer et calculer", finir, C["bleu"]).pack(side="left", padx=12)
            for k_, l_ in (("1", "nette"), ("2", "passable"), ("3", "ratee"), ("space", None)):
                top.bind(f"<Key-{k_}>", lambda e, l=l_: juger(l))
            top.focus_force()
            montrer()

        # ---------- assistant de démarrage ----------
        def assistant_demarrage(self):
            if self.dlg_wiz is not None:
                try:
                    self.dlg_wiz.lift()
                    return
                except Exception:
                    self.dlg_wiz = None
            top = self.dlg_wiz = tk.Toplevel(self.root)
            top.title("Assistant de démarrage")
            top.configure(bg=C["bg"])
            top.geometry("560x560")

            def fermer():
                self.wizard_vu = True
                self._sauver_config()
                self.dlg_wiz = None
                top.destroy()
            top.protocol("WM_DELETE_WINDOW", fermer)
            tk.Label(top, text="🧭 Par où commencer ?", font=("Segoe UI", 15, "bold"), fg=C["vert"]).pack(anchor="w", padx=14, pady=(12, 0))
            tk.Label(top, text="Suivez ces 5 étapes dans l'ordre. Les ✔ se cochent tout seuls.", fg=C["gris"]).pack(anchor="w", padx=14)
            marques = []

            def etape(titre, aide, boutons):
                f = tk.Frame(top, bg=C["panneau"], padx=10, pady=6)
                f.pack(fill="x", padx=12, pady=5)
                m = tk.Label(f, text="○", bg=C["panneau"], font=("Segoe UI", 16, "bold"), fg=C["gris"], width=2)
                m.pack(side="left")
                marques.append(m)
                c = tk.Frame(f, bg=C["panneau"])
                c.pack(side="left", fill="x", expand=True)
                tk.Label(c, text=titre, bg=C["panneau"], font=("Segoe UI", 11, "bold")).pack(anchor="w")
                tk.Label(c, text=aide, bg=C["panneau"], fg=C["gris"], wraplength=400, justify="left", font=("Segoe UI", 9)).pack(anchor="w")
                lg = tk.Frame(c, bg=C["panneau"])
                lg.pack(anchor="w", pady=3)
                for t, cmd, col in boutons:
                    bouton(lg, t, cmd, col).pack(side="left", padx=2)

            def voir_rejets():
                if not self.as_res:
                    messagebox.showinfo(NOM_APP, "Lancez d'abord le tri assisté (étape 3).", parent=top)
                    return
                self.as_vars["vue"].set("rejet") if self.dlg_as is not None else self.as_params.__setitem__("vue", "rejet")
                self.verif_faite = True
                self.as_afficher()
            etape("1 · Choisir le dossier de photos", "Le programme analyse tout le dossier et ses sous-dossiers.",
                  [("📁 Choisir le dossier…", self.choisir, C["bleu"])])
            etape("2 · Analyser les photos", "Netteté, luminosité… (quelques minutes, reprise possible).",
                  [("▶ Analyser", self.analyser_clic, C["orange"])])
            etape("3 · Lancer le tri assisté", "Sélectionne les meilleures, refuse les ratées, empile les rafales.",
                  [("🎯 Ouvrir le tri assisté", self.ouvrir_assiste, "#E8590C"),
                   ("🎚 Calibrer sur mes photos", self.ouvrir_calibration, C["violet"])])
            etape("4 · Vérifier les photos rejetées", "Vert = sélectionnée, orange = rejetée. Corrigez par clic droit si besoin.",
                  [("👀 Voir les rejetées", voir_rejets, C["bleu"])])
            etape("5 · Supprimer (Corbeille)", "Rien n'est effacé définitivement : tout part à la Corbeille Windows.",
                  [("☑ Cocher les rejetées", self.as_cocher_rejets, C["rose"]),
                   ("🗑 Supprimer…", self.supprimer, "#E63946")])

            def maj():
                if self.dlg_wiz is None:
                    return
                try:
                    etats = [bool(self.dossier), len(self.rows) > 0, bool(self.as_res), self.verif_faite,
                             self.suppression_faite]
                    for m, ok_ in zip(marques, etats):
                        m.config(text="✔" if ok_ else "○", fg=C["vert"] if ok_ else C["gris"])
                    top.after(1500, maj)
                except Exception:
                    pass
            maj()
            bouton(top, "Fermer (rouvrir : menu Options)", fermer, C["gris"]).pack(pady=10)

        # ---------- apparence ----------
        def appliquer_apparence(self):
            self._sauver_config()
            msg = self.var_msg.get()
            cat_txt = self.btn_analyse.cget("text")
            for w in self.root.winfo_children():
                w.destroy()
            self.centre, self.dlg_reglages, self.dlg_prog = None, None, None
            self.root.configure(bg=C["bg"])
            self.labels, self.cellules, self._blancs, self.ch_mesure = {}, {}, {}, None
            self._style()
            self._construire()
            self.var_msg.set(msg)
            if self.tache:
                self.btn_analyse.config(text=cat_txt, bg=C["rose"])
            if self.dossier:
                self.var_dossier.set(self.dossier)
            self.recharger()
            self.maj_gpu_info()
            if self.info_path:
                self.afficher_info(self.info_path)

        def apparence(self):
            top = tk.Toplevel(self.root)
            top.title("Apparence")
            top.configure(bg=C["bg"])
            top.transient(self.root)
            tk.Label(top, text="🎨 Apparence", font=("Segoe UI", 14, "bold")).pack(anchor="w", padx=14, pady=(10, 4))
            v = tk.StringVar(value=self.theme)
            for k, nom in NOMS_THEMES.items():
                tk.Radiobutton(top, text=nom, value=k, variable=v, anchor="w", font=("Segoe UI", 10)).pack(fill="x", padx=24)
            perso = dict(self.perso)
            ap = tk.Frame(top)
            ap.pack(fill="x", padx=24, pady=6)
            tk.Label(ap, text="Personnalisé :").pack(side="left")
            sw = {}

            def choisir_couleur(cle, titre):
                c = colorchooser.askcolor(color=perso.get(cle), title=titre, parent=top)[1]
                if c:
                    perso[cle] = c
                    sw[cle].config(bg=c)
                    v.set("perso")
            for cle, titre in (("bg", "Couleur de fond"), ("accent", "Couleur d'accent (bandeau)")):
                b = tk.Button(ap, text=titre, command=lambda k=cle, t=titre: choisir_couleur(k, t), relief="groove")
                b.pack(side="left", padx=4)
                sw[cle] = tk.Label(ap, width=3, bg=perso.get(cle, "#888888"), relief="solid", bd=1)
                sw[cle].pack(side="left")
            tk.Label(top, text="Options", font=("Segoe UI", 11, "bold")).pack(anchor="w", padx=14, pady=(10, 0))
            for var, txt in ((self.var_auto, "Passer automatiquement à la photo suivante après « Cocher » (Espace) dans la visionneuse"),
                             (self.var_confirm, "Demander confirmation avant de supprimer UNE photo (Suppr dans la visionneuse)"),
                             (self.var_focus, "Afficher le carré de la zone la plus nette"),
                             (self.var_info_on, "Afficher le panneau d'infos à droite (touche I)")):
                tk.Checkbutton(top, text=txt, variable=var, anchor="w", command=self._appliquer_options).pack(fill="x", padx=24)

            def ok():
                self.theme, self.perso = v.get(), perso
                appliquer_theme(self.theme, self.perso)
                top.destroy()
                self.appliquer_apparence()
            bouton(top, "✔ Appliquer l'apparence", ok, C["vert"]).pack(pady=12)

        def _appliquer_options(self):
            self._sauver_config()
            self._rendre_apercu()
            if self.var_info_on.get():
                if not self.f_info.winfo_ismapped():
                    self.f_info.pack(side="right", fill="y", padx=(8, 0), before=self.zone_d)
            else:
                self.f_info.pack_forget()
            self.root.after(50, self._redim_fin)

        def cycler_theme(self):
            ordre = ["sombre", "gris", "clair"]
            self.theme = ordre[(ordre.index(self.theme) + 1) % 3] if self.theme in ordre else "sombre"
            appliquer_theme(self.theme, self.perso)
            self.appliquer_apparence()

        # ---------- panneau d'infos ----------
        def afficher_info(self, p):
            self.info_path = p
            if not self.var_info_on.get():
                return

            def calc():
                try:
                    im = ouvrir_image(p, 640, "RGB")
                    g = np.asarray(im.convert("L"), dtype=np.float32)
                    box = zone_nette(g)
                    hist = histogrammes_rgb(im)
                    meta = lire_meta(p)
                    taille = os.path.getsize(p)
                    self.aq.put(("info", p, im, hist, box, meta, taille, lire_af(p)))
                except Exception:
                    self.aq.put(("info", p, None, None, None, None, 0, None))
            threading.Thread(target=calc, daemon=True).start()

        def _maj_info(self, p, im, hist, box, meta, taille, af=None):
            if p != self.info_path:
                return
            self.info_im, self.info_box, self.info_af = im, box, af
            self._rendre_apercu()
            self.cv_hist.delete("all")
            if hist:
                mx = max(max(h) for h in hist) or 1.0
                for h, col in zip(hist, ("#E5484D", "#3DB46D", "#4C8DFF")):
                    pts = []
                    for k, val in enumerate(h):
                        pts += [k * 280 / 63.0, 62 - 60 * val / mx]
                    self.cv_hist.create_line(*pts, fill=col, width=1.5)
            r = next((x for x in self.rows if x["path"] == p), None)
            lignes = [os.path.basename(p)]
            if im is not None and meta:
                _, date, marque, modele, objectif, iso, focale, ouv, vit, src = meta
                bt = nom_boitier(marque, modele)
                if date:
                    lignes.append(f"📅 {date[:16]}" + ("" if src == "exif" else " (date du fichier)"))
                if bt:
                    lignes.append(f"📷 {bt}")
                if objectif:
                    lignes.append(f"🔭 {objectif}")
                reglages = []
                if focale:
                    reglages.append(f"{focale:.0f} mm")
                if ouv:
                    reglages.append(f"f/{ouv:.1f}")
                if vit:
                    reglages.append(f"1/{1 / vit:.0f} s" if vit < 1 else f"{vit:.1f} s")
                if iso:
                    reglages.append(f"ISO {iso}")
                if reglages:
                    lignes.append("⚙ " + " · ".join(reglages))
            lignes.append(f"💾 {taille / 1048576:.1f} Mo")
            if af:
                lignes.append("🎯 Point d'autofocus de l'appareil trouvé (carré bleu)")
            if r:
                lignes.append(f"Netteté {r['nettete']:.0f} · Luminosité {r['lum']:.0f}")
                lignes.append("Catégorie : " + NOMS[classer(r, self.seuils)])
            inf = self.as_res.get(p)
            if inf:
                lignes += ["", "── Info du Tri assisté ──",
                           f"{'✖' if inf['S'] < self.as_params.get('rate', SEUIL_RATE) else '✔' if inf['S'] >= self.as_params['seuil'] else '•'} "
                           f"Mise au point du sujet : score {inf['S']:.0f}",
                           "Mise au point des yeux : " + (f"score {inf['Se']:.0f}" if inf["Se"] is not None else "aucun œil trouvé")]
                if inf["yeux_eval"]:
                    lignes.append(f"Yeux ouverts : {inf['yeux_eval'] - inf['yeux_fermes']}/{inf['yeux_eval']} visage(s)")
                else:
                    lignes.append("Yeux ouverts : aucun œil trouvé")
                lignes.append("Visages : " + ("non évalués" if inf["nb_visages"] in (None, -1) else
                                               f"{inf['nb_visages']} trouvé(s)" if inf["nb_visages"] else "aucun visage trouvé"))
                lignes.append("Mesure faite : " + ("au point d'autofocus de l'appareil" if inf.get("af") else "sur la zone la plus nette"))
                lignes.append(texte_assiste(inf))
            self.var_info_txt.set("\n".join(lignes))

        def _rendre_apercu(self):
            im = getattr(self, "info_im", None)
            if im is None:
                return
            vue = im.copy()
            vue.thumbnail((280, 220), Image.LANCZOS)
            if self.var_focus.get() and self.info_box:
                d = ImageDraw.Draw(vue)
                x0, y0, x1, y1 = self.info_box
                w, h = vue.size
                d.rectangle((x0 * w, y0 * h, x1 * w, y1 * h), outline=(255, 217, 61), width=3)
            af = getattr(self, "info_af", None)
            if self.var_focus.get() and af:
                w, h = vue.size
                cx, cy, aw, ah = af
                dx, dy = max(aw, 0.05) * w / 2, max(ah, 0.05) * h / 2
                ImageDraw.Draw(vue).rectangle((cx * w - dx, cy * h - dy, cx * w + dx, cy * h + dy), outline=(60, 190, 255), width=3)
            ph = ImageTk.PhotoImage(vue)
            self._imgs = self._imgs[-30:] + [ph]
            self.lab_apercu.config(image=ph, text="", width=0, height=0)

        def explorateur_info(self):
            p = self.info_path
            if p and os.name == "nt":
                subprocess.Popen(f'explorer /select,"{os.path.normpath(p)}"')

        # ---------- programmes externes ----------
        def construire_menu_externe(self, m, chemins):
            for prog in self.programmes:
                m.add_command(label=prog["nom"], command=lambda pr=prog: self.ouvrir_externe(pr, chemins))
            if self.programmes:
                m.add_separator()
            m.add_command(label="Programme par défaut de Windows", command=lambda: self._defaut(chemins))
            m.add_command(label="🧰 Gérer les programmes…", command=self.gerer_programmes)

        def popup_externe(self, chemins, x=None, y=None):
            chemins = chemins or ([self.info_path] if self.info_path else [])
            if not chemins:
                messagebox.showinfo(NOM_APP, "Cliquez d'abord sur une photo.")
                return
            m = tk.Menu(self.root, tearoff=0)
            self.construire_menu_externe(m, chemins)
            m.tk_popup(x if x is not None else self.root.winfo_pointerx(),
                       y if y is not None else self.root.winfo_pointery())

        def ouvrir_externe(self, prog, chemins):
            try:
                ouvrir_avec(prog, chemins)
                self.var_msg.set(f"Ouverture avec {prog['nom']}…")
            except Exception as e:
                messagebox.showerror(NOM_APP, f"Impossible de lancer {prog['nom']} :\n{e}")

        def _defaut(self, chemins):
            try:
                for c in chemins[:5]:
                    ouvrir_par_defaut(c)
            except Exception as e:
                messagebox.showerror(NOM_APP, f"Impossible d'ouvrir le fichier :\n{e}")

        def ouvrir_premier(self, chemins=None):
            chemins = chemins or ([self.info_path] if self.info_path else [])
            if not chemins:
                messagebox.showinfo(NOM_APP, "Cliquez d'abord sur une photo.")
            elif not self.programmes:
                messagebox.showinfo(NOM_APP, "Aucun programme externe configuré : ajoutez-en un dans la fenêtre suivante.")
                self.gerer_programmes()
            else:
                self.ouvrir_externe(self.programmes[0], chemins)

        def gerer_programmes(self):
            if self.dlg_prog is not None:
                try:
                    self.dlg_prog.lift()
                    return
                except Exception:
                    self.dlg_prog = None
            top = self.dlg_prog = tk.Toplevel(self.root)
            top.title("Programmes externes")
            top.configure(bg=C["bg"])
            top.transient(self.root)
            top.protocol("WM_DELETE_WINDOW", lambda: (setattr(self, "dlg_prog", None), top.destroy()))
            tk.Label(top, text="🧰 Programmes externes", font=("Segoe UI", 14, "bold")).pack(anchor="w", padx=12, pady=(10, 0))
            tk.Label(top, justify="left", fg=C["gris"], wraplength=560,
                     text="Ajoutez vos logiciels (Photoshop, Lightroom, NX Studio, GIMP…). Ils apparaissent dans le clic droit, "
                          "le panneau d'infos et la visionneuse (« Ouvrir avec »). Le 1er de la liste s'ouvre avec la touche E."
                     ).pack(anchor="w", padx=12)
            lb = tk.Listbox(top, width=80, height=10, activestyle="none")
            lb.pack(padx=12, pady=6, fill="both", expand=True)

            def rafraichir():
                lb.delete(0, "end")
                for p in self.programmes:
                    lb.insert("end", f"{p['nom']}   —   {p['chemin']}   [{p.get('args') or '{fichier}'}]")
                self._sauver_config()

            def ajouter():
                f = filedialog.askopenfilename(parent=top, title="Choisir le programme",
                                               filetypes=[("Programmes", "*.exe *.bat *.cmd"), ("Tous", "*.*")])
                if f:
                    nom = simpledialog.askstring(NOM_APP, "Nom affiché dans le menu :", parent=top,
                                                 initialvalue=os.path.splitext(os.path.basename(f))[0])
                    if nom:
                        self.programmes.append({"nom": nom, "chemin": os.path.normpath(f), "args": "{fichier}"})
                        rafraichir()

            def sel():
                k = lb.curselection()
                return k[0] if k else None

            def retirer():
                k = sel()
                if k is not None:
                    del self.programmes[k]
                    rafraichir()

            def deplacer(d):
                k = sel()
                if k is not None and 0 <= k + d < len(self.programmes):
                    self.programmes[k], self.programmes[k + d] = self.programmes[k + d], self.programmes[k]
                    rafraichir()
                    lb.selection_set(k + d)

            def arguments():
                k = sel()
                if k is not None:
                    a = simpledialog.askstring(NOM_APP, "Arguments (« {fichier} » = la photo). Ex. : {fichier}  ou  --open {fichier}",
                                               parent=top, initialvalue=self.programmes[k].get("args") or "{fichier}")
                    if a is not None:
                        self.programmes[k]["args"] = a.strip() or "{fichier}"
                        rafraichir()

            def detecter():
                connus = {p["chemin"].lower() for p in self.programmes}
                nouveaux = [p for p in programmes_detectes() if p["chemin"].lower() not in connus]
                self.programmes += nouveaux
                rafraichir()
                messagebox.showinfo(NOM_APP, f"{len(nouveaux)} programme(s) trouvé(s) et ajouté(s)." if nouveaux
                                    else "Aucun nouveau programme connu trouvé. Utilisez « Ajouter… ».", parent=top)
            lig = tk.Frame(top)
            lig.pack(fill="x", padx=12, pady=(0, 10))
            for t, f, col in (("➕ Ajouter…", ajouter, C["vert"]), ("🔎 Détecter", detecter, C["bleu"]),
                              ("⚙ Arguments…", arguments, C["orange"]), ("▲", lambda: deplacer(-1), C["gris"]),
                              ("▼", lambda: deplacer(1), C["gris"]), ("🗑 Retirer", retirer, "#E63946")):
                bouton(lig, t, f, col).pack(side="left", padx=3)
            rafraichir()

        # ---------- raccourcis clavier ----------
        RACCOURCIS = [
            ("Navigation", [("← / →  ou  PgUp / PgDn", "Page précédente / suivante"), ("Début / Fin", "Première / dernière page"),
                            ("Ctrl + 1…9, 0", "Aller à la catégorie 1…10"), ("Ctrl + + / Ctrl + −", "Miniatures plus grandes / plus petites")]),
            ("Sélection et suppression", [("Ctrl + A", "Cocher toute la page"), ("Ctrl + Maj + A", "Cocher tout le lot"),
                                          ("Ctrl + D", "Décocher la page"), ("Ctrl + Maj + D", "Décocher tout le lot"),
                                          ("Suppr", "Supprimer les photos cochées (Corbeille, avec validation)")]),
            ("Visionneuse (double-clic)", [("← / →", "Photo précédente / suivante"), ("Espace ou X", "Cocher puis passer à la suivante"),
                                           ("Suppr", "Supprimer la photo puis passer à la suivante"), ("F", "Carré sur la zone la plus nette"),
                                           ("E / Maj + E", "Ouvrir avec le 1er programme / choisir le programme"),
                                           ("R", "Retoucher"), ("+ / − / 0 / 1", "Zoom / ajuster / 100 %"), ("Échap", "Fermer")]),
            ("Fenêtre principale", [("I", "Afficher / masquer le panneau d'infos"), ("F", "Carré de netteté dans l'aperçu"),
                                    ("E / Maj + E", "Ouvrir la photo sélectionnée avec un programme externe"),
                                    ("Ctrl + O", "Choisir le dossier"), ("F5", "Analyser"), ("Ctrl + F", "Recherche IA"),
                                    ("Ctrl + T", "Tri intelligent"), ("Ctrl + L", "Tri assisté"), ("Ctrl + E", "Programmes externes"),
                                    ("F11", "Changer de thème (sombre / gris / clair)"), ("F1", "Aide"), ("Ctrl + Z", "Annuler la dernière sélection"), ("Ctrl + K", "Cette liste")]),
        ]

        def dialogue_raccourcis(self):
            top = tk.Toplevel(self.root)
            top.title("Raccourcis clavier")
            top.configure(bg=C["bg"])
            top.transient(self.root)
            tk.Label(top, text="⌨ Raccourcis clavier", font=("Segoe UI", 14, "bold")).pack(anchor="w", padx=14, pady=(10, 4))
            for titre, lst in self.RACCOURCIS:
                tk.Label(top, text=titre, fg=C["vert"], font=("Segoe UI", 10, "bold")).pack(anchor="w", padx=14, pady=(6, 0))
                g = tk.Frame(top)
                g.pack(fill="x", padx=24)
                for k, (touche, txt) in enumerate(lst):
                    tk.Label(g, text=touche, width=26, anchor="w", font=("Consolas", 9, "bold")).grid(row=k, column=0, sticky="w")
                    tk.Label(g, text=txt, anchor="w", font=("Segoe UI", 9)).grid(row=k, column=1, sticky="w")
            tk.Label(top, text="").pack()

        def _touche(self, e):
            try:
                if e.widget.winfo_toplevel() is not self.root:
                    return
                if isinstance(e.widget, (tk.Entry, tk.Spinbox, ttk.Combobox, tk.Text)):
                    return
            except Exception:
                return
            k, ctrl, maj = e.keysym, bool(e.state & 0x4), bool(e.state & 0x1)
            kl = k.lower()
            if ctrl:
                if kl == "a":
                    (self.rejeter_categorie if maj else self.rejeter_page)()
                elif kl == "d":
                    (self.garder_categorie if maj else self.garder_page)()
                elif kl == "o":
                    self.choisir()
                elif kl == "t":
                    self.ouvrir_centre()
                elif kl == "l":
                    self.ouvrir_assiste()
                elif kl == "e":
                    self.gerer_programmes()
                elif kl == "k":
                    self.dialogue_raccourcis()
                elif kl == "z":
                    self.annuler()
                elif kl == "f":
                    self.entry_req.focus_set()
                elif k in ("plus", "equal", "KP_Add", "minus", "KP_Subtract"):
                    delta = 20 if k in ("plus", "equal", "KP_Add") else -20
                    self.var_taille.set(max(90, min(420, self.var_taille.get() + delta)))
                    self._taille_changee()
                elif k.isdigit():
                    idx = 9 if k == "0" else int(k) - 1
                    if 0 <= idx < len(CATEGORIES):
                        self.choisir_cat(CATEGORIES[idx][0])
                return
            if k in ("Left", "Prior"):
                self.aller(-1)
            elif k in ("Right", "Next"):
                self.aller(1)
            elif k == "Home":
                self.aller_page(0)
            elif k == "End":
                self.aller_page(10 ** 9)
            elif k == "Delete":
                self.supprimer()
            elif k == "F1":
                self.aide()
            elif k == "F5":
                self.analyser_clic()
            elif k == "F11":
                self.cycler_theme()
            elif kl == "i":
                self.var_info_on.set(not self.var_info_on.get())
                self._appliquer_options()
            elif kl == "f":
                self.var_focus.set(not self.var_focus.get())
                self._appliquer_options()
            elif kl == "e":
                if maj:
                    self.popup_externe(None)
                else:
                    self.ouvrir_premier()

        # ---------- TRI INTELLIGENT ----------
        def _libre(self):
            if self.tache:
                messagebox.showinfo(NOM_APP, "Une tâche est en cours : attendez la fin ou arrêtez-la.")
                return False
            return self._verif_dossier()

        def _etat_prereq(self):
            ok = len([r for r in self.rows if not r["err"]])
            return (f"Analyse avancée : {self.n_avance}/{ok}   ·   Métadonnées : {self.n_meta}/{len(self.rows)}   ·   "
                    f"IA : {self.n_index}/{ok}   ·   Groupes de doublons : {len(self.groupes)}")

        def ouvrir_centre(self):
            if self.centre is not None and self.centre.winfo_exists():
                self.centre.lift()
                self._maj_centre()
                return
            top = tk.Toplevel(self.root)
            self.centre = top
            top.title("Tri intelligent — Le Croc Pixel")
            top.configure(bg=C["bg"])
            top.geometry("940x720")
            tk.Label(top, text="🗂 Tri intelligent", bg=C["bg"], fg="#6C5CE7",
                     font=("Segoe UI", 16, "bold")).pack(anchor="w", padx=14, pady=(10, 0))
            tk.Label(top, text="Cochez les tris qui vous intéressent (dans n'importe quelle section) et combinez-les, ou cliquez « Voir » pour un seul. "
                               "Le résultat s'affiche dans la fenêtre principale ; une préparation nécessaire se lance seule.",
                     bg=C["bg"], fg=C["gris"], font=("Segoe UI", 9), wraplength=860, justify="left").pack(anchor="w", padx=14)
            self.var_prereq = tk.StringVar()
            tk.Label(top, textvariable=self.var_prereq, bg=C["bande"], fg=C["texte"], font=("Segoe UI", 9, "bold"),
                     anchor="w", padx=8).pack(fill="x", padx=14, pady=6)
            pre = tk.Frame(top, bg=C["bg"])
            pre.pack(fill="x", padx=14)
            bouton(pre, "🔬 Analyse avancée", self.preparer_avance, C["bleu"]).pack(side="left", padx=2)
            bouton(pre, "📷 Lire les métadonnées", self.preparer_meta, C["bleu"]).pack(side="left", padx=2)
            bouton(pre, "🧠 Préparer l'IA", self.indexer, C["violet"]).pack(side="left", padx=2)
            bouton(pre, "🧬 Chercher les doublons", self.chercher_doublons, "#00A6A6").pack(side="left", padx=2)
            nb = ttk.Notebook(top)
            nb.pack(fill="both", expand=True, padx=14, pady=8)
            self.combos = {}
            self.vars_tri = {}
            self.var_mode_tri = tk.StringVar(value="et")
            bas = tk.Frame(top, bg=C["panneau"])
            bas.pack(side="bottom", fill="x", padx=14, pady=(0, 10))
            tk.Label(bas, text="Cochez les tris voulus, puis :", bg=C["panneau"], font=("Segoe UI", 10, "bold")).pack(side="left", padx=6)
            tk.Radiobutton(bas, text="ET (photos qui remplissent TOUS les critères)", value="et", variable=self.var_mode_tri,
                           bg=C["panneau"], activebackground=C["panneau"]).pack(side="left", padx=4)
            tk.Radiobutton(bas, text="OU (au moins un critère)", value="ou", variable=self.var_mode_tri,
                           bg=C["panneau"], activebackground=C["panneau"]).pack(side="left", padx=4)
            bouton(bas, "▶ Appliquer les cases cochées", self.appliquer_cases, C["vert"]).pack(side="right", padx=4, pady=4)
            bouton(bas, "☐ Tout décocher", self.decocher_tout, C["gris"]).pack(side="right", padx=4)
            for sid, titre, desc in SECTIONS_TRI:
                f = tk.Frame(nb, bg=C["bg"])
                nb.add(f, text=titre)
                tk.Label(f, text=desc, bg=C["bg"], fg=C["gris"], font=("Segoe UI", 10, "italic")).pack(anchor="w", padx=10, pady=6)
                zone = tk.Frame(f, bg=C["bg"])
                zone.pack(fill="both", expand=True, padx=10)
                cv = tk.Canvas(zone, bg=C["bg"], highlightthickness=0)
                sb = ttk.Scrollbar(zone, orient="vertical", command=cv.yview)
                inner = tk.Frame(cv, bg=C["bg"])
                inner.bind("<Configure>", lambda e, c=cv: c.configure(scrollregion=c.bbox("all")))
                cv.create_window((0, 0), window=inner, anchor="nw")
                cv.configure(yscrollcommand=sb.set)
                cv.pack(side="left", fill="both", expand=True)
                sb.pack(side="right", fill="y")
                for fid, d in FILTRES.items():
                    if d["section"] != sid or fid in ("o_boitier", "o_objectif", "o_annee"):
                        continue
                    ligne = tk.Frame(inner, bg=C["bg"])
                    ligne.pack(fill="x", pady=1)
                    v = self.vars_tri.setdefault(fid, tk.BooleanVar(value=False))
                    tk.Checkbutton(ligne, text=d["titre"], variable=v, bg=C["bg"], activebackground=C["bg"],
                                   font=("Segoe UI", 10, "bold"), width=30, anchor="w").pack(side="left")
                    besoin = {"avance": "🔬", "ia": "🧠", "meta": "📷", "dup": "🧬"}
                    tk.Label(ligne, text=" ".join(besoin[b] for b in d["besoins"]) + "  " + d["aide"], bg=C["bg"],
                             fg=C["gris"], font=("Segoe UI", 9), wraplength=430, justify="left").pack(side="left", padx=6)
                    bouton(ligne, "Voir", lambda k=fid: self.lancer_tri(k), "#6C5CE7").pack(side="right", padx=2)
                if sid == "doublons":
                    ligne = tk.Frame(inner, bg=C["bg"])
                    ligne.pack(fill="x", pady=8)
                    bouton(ligne, "☑ Cocher tout sauf la meilleure de chaque groupe", self.cocher_doublons_auto,
                           C["rose"]).pack(side="left")
                if sid == "organisation":
                    for fid, lib in (("o_boitier", "Boîtier"), ("o_objectif", "Objectif"), ("o_annee", "Année")):
                        ligne = tk.Frame(inner, bg=C["bg"])
                        ligne.pack(fill="x", pady=3)
                        tk.Label(ligne, text=lib + " :", bg=C["bg"], width=10, anchor="w",
                                 font=("Segoe UI", 10, "bold")).pack(side="left")
                        cb = ttk.Combobox(ligne, state="readonly", width=44)
                        cb.pack(side="left", padx=4)
                        self.combos[fid] = cb
                        v = self.vars_tri.setdefault(fid, tk.BooleanVar(value=False))
                        tk.Checkbutton(ligne, text="cocher", variable=v, bg=C["bg"], activebackground=C["bg"]).pack(side="left")
                        bouton(ligne, "Voir", lambda k=fid: self.tri_par_materiel(k), "#6C5CE7").pack(side="left", padx=2)
                    ligne = tk.Frame(inner, bg=C["bg"])
                    ligne.pack(fill="x", pady=12)
                    bouton(ligne, "🗂 Organiser en dossiers (par date et/ou matériel)…", self.dialogue_organisation,
                           C["vert"]).pack(side="left")
            self._maj_centre()

        def _maj_centre(self):
            if self.centre is None or not self.centre.winfo_exists():
                return
            self.var_prereq.set(self._etat_prereq())
            if self.n_meta:
                try:
                    conn = ouvrir_db()
                    pref = self.dossier.rstrip("\\/") + os.sep
                    b, o, a = resumer_meta(charger_meta(conn, pref))
                    conn.close()
                    self.val_combos = {"o_boitier": b, "o_objectif": o, "o_annee": a}
                    for fid, cb in self.combos.items():
                        cb["values"] = [f"{v}  ({n})" for v, n in self.val_combos[fid]]
                except Exception:
                    pass

        def preparer_avance(self, suite=None):
            if not self._libre():
                return
            if not self.rows:
                messagebox.showinfo(NOM_APP, "Lancez d'abord l'analyse des photos (bouton ▶ Analyser).")
                return
            self.suite = suite if callable(suite) else None
            self._demarrer("avance", lancer_avance, (self.dossier, self.aq, self.stop))

        def preparer_meta(self, suite=None):
            if not self._libre():
                return
            if not self.rows:
                messagebox.showinfo(NOM_APP, "Lancez d'abord l'analyse des photos (bouton ▶ Analyser).")
                return
            self.suite = suite if callable(suite) else None
            self._demarrer("meta", lancer_meta, (self.dossier, self.aq, self.stop))

        def _fin_tri(self, titre, liste):
            self._fin_tache("", recharger=False, suite=False)
            self.tri_paths = [p for p, _ in liste]
            self.tri_info = dict(liste)
            self.tri_titre = f"Tri intelligent · {titre}"
            self.var_msg.set(f"{len(liste)} photos pour « {titre} ». " +
                             ("Aucune photo ne correspond." if not liste else
                              "Ces tris sont des estimations : vérifiez avant de cocher. ✔"))
            self.cat = "tri"
            self.page = 0
            self._maj_centre()
            self.reclasser()

        def appliquer_cases(self):
            choix = [(fid, None) for fid, v in self.vars_tri.items() if v.get() and fid not in self.combos]
            for fid, v in self.vars_tri.items():
                if v.get() and fid in self.combos:
                    cb, vals = self.combos[fid], getattr(self, "val_combos", {}).get(fid, [])
                    if not vals or cb.current() < 0:
                        messagebox.showinfo(NOM_APP, f"Pour « {FILTRES[fid]['titre']} », lisez d'abord les métadonnées (📷) "
                                                     "puis choisissez une valeur dans la liste.", parent=self.centre)
                        return
                    choix.append((fid, vals[cb.current()][0]))
            if not choix:
                messagebox.showinfo(NOM_APP, "Cochez au moins une case.", parent=self.centre)
                return
            self.lancer_tris(choix, self.var_mode_tri.get())

        def decocher_tout(self):
            for v in self.vars_tri.values():
                v.set(False)

        def lancer_tri(self, fid, param=None):
            self.lancer_tris([(fid, param)], "et")

        def lancer_tris(self, filtres, mode="et", tentes=frozenset()):
            if not self._libre():
                return
            if not self.rows:
                messagebox.showinfo(NOM_APP, "Lancez d'abord l'analyse des photos (bouton ▶ Analyser).")
                return
            besoins = set()
            for fid, _ in filtres:
                besoins |= set(FILTRES[fid]["besoins"])
            ok = len([r for r in self.rows if not r["err"]])
            def relance_apres(etape):
                return lambda: self.lancer_tris(filtres, mode, tentes | {etape})
            if "avance" in besoins and self.n_avance < ok and "avance" not in tentes:
                if self.n_avance == 0 or messagebox.askyesno(
                        NOM_APP, f"L'analyse avancée n'a été faite que sur {self.n_avance} photos sur {ok}.\n"
                                 "La compléter maintenant ? (« Non » = utiliser ce qui existe)"):
                    self.var_msg.set("Analyse avancée nécessaire : lancement automatique…")
                    self.preparer_avance(relance_apres("avance"))
                    return
            if "meta" in besoins and self.n_meta < len(self.rows) and "meta" not in tentes:
                self.preparer_meta(relance_apres("meta"))
                return
            if "ia" in besoins and self.n_index == 0:
                messagebox.showinfo(NOM_APP, "Un des tris choisis utilise l'IA : cliquez d'abord sur « Préparer l'IA » "
                                             "(une seule fois, la durée dépend de votre carte graphique).")
                return
            if "dup" in besoins and not self.groupes and "dup" not in tentes:
                self.var_msg.set("Recherche des doublons nécessaire : lancement automatique…")
                self.suite = relance_apres("dup")
                self.chercher_doublons()
                return
            self._demarrer("tri", lancer_filtres, (filtres, mode, self.dossier, dict(self.seuils),
                                                    list(self.groupes), self.aq))

        def tri_par_materiel(self, fid):
            cb = self.combos.get(fid)
            vals = getattr(self, "val_combos", {}).get(fid, [])
            if cb is None or not vals or cb.current() < 0:
                messagebox.showinfo(NOM_APP, "Lisez d'abord les métadonnées (📷), puis choisissez une valeur dans la liste.")
                return
            self.lancer_tri(fid, vals[cb.current()][0])

        def dialogue_organisation(self):
            if not self._libre():
                return
            if self.n_meta < len(self.rows):
                self.preparer_meta(self.dialogue_organisation)
                return
            top = tk.Toplevel(self.root)
            top.title("Organiser les photos en dossiers")
            top.configure(bg=C["bg"])
            top.transient(self.root)
            mode = tk.StringVar(value="date")
            action = tk.StringVar(value="copier")
            parent = os.path.dirname(self.dossier.rstrip("\\/")) or self.dossier
            dest = tk.StringVar(value=os.path.join(parent, "Photos organisees"))
            tk.Label(top, text="Organisation automatique", bg=C["bg"], font=("Segoe UI", 14, "bold")).pack(anchor="w", padx=14, pady=8)
            for v, t in (("date", "Par date : Année / Mois"), ("materiel", "Par matériel : un dossier par boîtier"),
                         ("date_materiel", "Date puis matériel : Année / Boîtier")):
                tk.Radiobutton(top, text=t, value=v, variable=mode, bg=C["bg"], anchor="w").pack(fill="x", padx=24)
            tk.Label(top, text="Action :", bg=C["bg"], font=("Segoe UI", 10, "bold")).pack(anchor="w", padx=14, pady=(8, 0))
            tk.Radiobutton(top, text="Copier (les originaux ne bougent pas — recommandé)", value="copier", variable=action,
                           bg=C["bg"], anchor="w").pack(fill="x", padx=24)
            tk.Radiobutton(top, text="Déplacer (les originaux sont rangés dans les nouveaux dossiers)", value="deplacer",
                           variable=action, bg=C["bg"], anchor="w").pack(fill="x", padx=24)
            ligne = tk.Frame(top, bg=C["bg"])
            ligne.pack(fill="x", padx=14, pady=8)
            tk.Label(ligne, text="Destination :", bg=C["bg"]).pack(side="left")
            tk.Entry(ligne, textvariable=dest, width=50).pack(side="left", padx=4)
            bouton(ligne, "…", lambda: dest.set(filedialog.askdirectory(parent=top) or dest.get()), C["bleu"]).pack(side="left")

            def preparer():
                m = {p: x for p, x in self._meta_courante().items()}
                items = [{"path": r["path"], "date": m.get(r["path"], {}).get("date", ""),
                          "boitier": nom_boitier(m.get(r["path"], {}).get("marque", ""), m.get(r["path"], {}).get("modele", ""))}
                         for r in self.rows]
                return plan_organisation(items, mode.get(), dest.get().strip())

            def lancer():
                if not dest.get().strip():
                    return
                plan = preparer()
                ex = "\n".join(f"  {os.path.basename(a)}  →  {os.path.relpath(b, dest.get())}" for a, b in plan[:6])
                verbe = "COPIÉES" if action.get() == "copier" else "DÉPLACÉES"
                if not messagebox.askyesno(NOM_APP, f"{len(plan)} fichiers vont être {verbe} vers :\n{dest.get()}\n\n"
                                           f"Exemples :\n{ex}\n\nUn journal CSV est écrit dans ce dossier. Continuer ?", parent=top):
                    return
                top.destroy()
                self._demarrer("organisation", lancer_organisation, (plan, action.get(), dest.get().strip(), self.aq, self.stop))
            bouton(top, "▶ Lancer l'organisation", lancer, C["vert"]).pack(pady=12)

        def _meta_courante(self):
            conn = ouvrir_db()
            m = charger_meta(conn, self.dossier.rstrip("\\/") + os.sep)
            conn.close()
            return m

        def reglages(self):
            if self.dlg_reglages is not None:
                try:
                    self.dlg_reglages.lift()
                    return
                except Exception:
                    self.dlg_reglages = None
            top = self.dlg_reglages = tk.Toplevel(self.root)
            top.title("Réglages de tri")
            top.configure(bg=C["bg"])
            top.transient(self.root)
            top.protocol("WM_DELETE_WINDOW", lambda: (setattr(self, "dlg_reglages", None), top.destroy()))
            tk.Label(top, text="⚙ Réglages de tri — effet immédiat", bg=C["bg"],
                     font=("Segoe UI", 13, "bold")).pack(anchor="w", padx=12, pady=(10, 2))
            defs = [
                ("floue", "Seuil « floue »", 5, 200, "floue",
                 "Indice de netteté INFÉRIEUR à ce seuil = photo floue."),
                ("nette", "Seuil « nette »", 20, 400, "nette",
                 "Indice de netteté À PARTIR de ce seuil = photo nette. Entre les deux seuils = « peu nette »."),
                ("sombre", "Seuil « sombre »", 20, 120, "sombre",
                 "Luminosité moyenne (0 = noir, 255 = blanc) INFÉRIEURE à ce seuil = photo sombre."),
                ("irrec", "Seuil « irrécupérable »", 20, 120, "irrecuperable",
                 "Si même les zones les plus claires de la photo sont sous ce niveau (sur 255), "
                 "il n'y a plus rien à récupérer."),
            ]
            self.compte_vars = {}
            for cle, titre, mini, maxi, cat, aide in defs:
                cadre = tk.Frame(top, bg=C["carte"], highlightthickness=2, highlightbackground=C["cadre"])
                cadre.pack(fill="x", padx=12, pady=5)
                tk.Label(cadre, text=titre, bg=C["carte"], font=("Segoe UI", 10, "bold")).pack(anchor="w", padx=8, pady=(6, 0))
                tk.Label(cadre, text=aide, bg=C["carte"], fg="#555", wraplength=420, justify="left",
                         font=("Segoe UI", 9)).pack(anchor="w", padx=8)
                s = tk.Scale(cadre, from_=mini, to=maxi, orient="horizontal", variable=self.vars[cle],
                             length=420, bg=C["carte"], highlightthickness=0, troughcolor=C["trough"])
                s.pack(padx=8)
                s.bind("<ButtonRelease-1>", lambda e: self._seuils_changes())
                cv = tk.StringVar(value=f"→ {len(self.cats.get(cat, []))} photos « {NOMS[cat]} »")
                self.compte_vars[cle] = (cv, cat)
                tk.Label(cadre, textvariable=cv, bg=C["carte"], fg=C["bleu"],
                         font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=8, pady=(0, 6))
            ligne = tk.Frame(top, bg=C["bg"])
            ligne.pack(fill="x", padx=12, pady=8)
            bouton(ligne, "❓ Comment ça marche ?", self.aide, C["vert"]).pack(side="left")
            bouton(ligne, "Valeurs par défaut", self.reinit_seuils, C["orange"]).pack(side="right")

        def reinit_seuils(self):
            for k, v in SEUILS_DEFAUT.items():
                self.vars[k].set(v)
            self._seuils_changes()

        def _seuils_changes(self):
            for k, v in self.vars.items():
                self.seuils[k] = v.get()
            self._sauver_config()
            self.reclasser()

        # ---------- aide / à propos ----------
        def aide(self):
            top = tk.Toplevel(self.root)
            top.title("Comment ça marche ?")
            top.configure(bg=C["bg"])
            texte = (
                "TRI AUTOMATIQUE — l'application mesure 3 choses sur chaque photo :\n\n"
                "1) INDICE DE NETTETÉ (sous chaque miniature : « Netteté 123 »)\n"
                "   Quantité de détails fins et de contours bien marqués.\n"
                "   Repères : moins de 40 = clairement flou · 40 à 100 = peu nette ·\n"
                "   plus de 100 = nette · plus de 300 = très nette.\n"
                "   (Un ciel uni, de la brume ou un mur lisse donnent un indice bas même s'ils sont nets.)\n\n"
                "2) LUMINOSITÉ MOYENNE (« Lum. 80 »), de 0 (noir) à 255 (blanc)\n"
                "   Normale : environ 90 à 160. Sous le seuil « sombre » = photo sombre (récupérable).\n\n"
                "3) NIVEAU DES ZONES LES PLUS CLAIRES\n"
                "   Si même les parties les plus claires sont quasi noires = irrécupérable.\n\n"
                "Ordre de décision : irrécupérable → sombre → surexposée → floue → peu nette → nette.\n"
                "Pour les RAW (NEF, DNG…), l'analyse porte sur l'aperçu JPEG intégré au fichier.\n\n"
                "RECHERCHE PAR IA\n"
                "1. Cliquez une fois sur « Préparer l'IA » : elle regarde toutes vos photos (long, mais une seule fois).\n"
                "2. Tapez ensuite ce que vous cherchez : oiseau, renard, chat, mésange bleue, coucher de soleil…\n"
                "3. Les photos les plus ressemblantes arrivent en premier avec un « Score IA » :\n"
                "   en général 24 et plus = probable, 28 et plus = très probable.\n"
                "   Le français courant est traduit automatiquement ; pour une espèce précise, l'anglais\n"
                "   donne souvent de meilleurs résultats (ex. « european robin », « red fox »).\n"
                "4. Vérifiez toujours les résultats avant de cocher un lot : l'IA peut se tromper.\n\n"
                "DOUBLONS ET PHOTOS SIMILAIRES (onglet 🧬)\n"
                "   « Chercher les doublons » regroupe les copies et les rafales quasi identiques (la 1re fois, la\n"
                "   comparaison lit toutes les photos ; ensuite c'est rapide). « Cocher les doublons » garde la meilleure\n"
                "   de chaque groupe et coche les autres ; vérifiez dans « SÉLECTION à supprimer » avant de valider.\n"
                "   Les paires RAW + JPG de même nom ne sont pas des doublons.\n\n"
                "RETOUCHE (onglet 🎨, ou bouton 🎨 de la visionneuse)\n"
                "   Réglages en direct : exposition, ombres, contraste, saturation, netteté, niveaux auto, rotation.\n"
                "   L'original n'est jamais modifié : une copie JPEG est créée dans le sous-dossier « Retouchees ».\n"
                "   La retouche auto s'applique aussi à une page ou à un lot entier (ex. les photos « Sombres »).\n\n"
                "APPARENCE, RACCOURCIS, PROGRAMMES EXTERNES (menu 🎛 Options)\n"
                "   Thèmes sombre (type Lightroom), gris, clair ou vos couleurs (F11 change de thème). Le panneau de droite\n"
                "   montre la photo cliquée : histogramme, boîtier, objectif, réglages, et un carré jaune sur la zone la plus\n"
                "   nette (une estimation, pas le vrai collimateur AF). Ctrl+K liste tous les raccourcis. Vos logiciels\n"
                "   (Photoshop, Lightroom, NX Studio…) s'ajoutent dans « Programmes externes » puis « Ouvrir avec… ».\n"
                "   Dans la visionneuse : Suppr = supprimer la photo et passer à la suivante.\n\n"
                "NOUVEAUTÉS 1.6.3 (menu 🎛 Options)\n"
                "   Calibrer le tri assisté sur vos photos, point d'autofocus Nikon (carré bleu), détecteur de visages amélioré,\n"
                "   historique des suppressions, sauvegarde/restauration de la sélection + Ctrl+Z, périmètre par sous-dossier\n"
                "   (colonne de gauche), assistant de démarrage.\n\n"
                "TRI ASSISTÉ (bouton 🎯, comme le « Tri assisté » de Lightroom)\n"
                "   Sélection : garde les photos dont le sujet est net (curseur Moins nette ↔ Nette), yeux nets, yeux ouverts.\n"
                "   Refuser : ratées, problèmes d'exposition, documents. Empiler : regroupe les rafales (même heure ou\n"
                "   photos similaires) et garde la meilleure. « Consulter » affiche les sélections, les rejets ou tout.\n"
                "   ✔ = sélectionnée, ✖ = rejetée ; « Cocher les rejetées » les prépare pour la suppression (à vérifier).\n\n"
                "TRI INTELLIGENT (bouton 🗂 en haut)\n"
                "   7 sections : qualité technique, visages, doublons, composition, esthétique, sujets, organisation.\n"
                "   Cliquez un tri : si une préparation est nécessaire (🔬 analyse avancée, 📷 métadonnées, 🧠 IA, 🧬 doublons),\n"
                "   elle se lance seule puis le résultat s'affiche. Les visages, yeux fermés, horizon, fond chargé, etc. sont\n"
                "   des ESTIMATIONS : vérifiez toujours avant de cocher. Les tris 🧠 demandent d'avoir « Préparé l'IA ».\n"
                "   « Organiser en dossiers » copie (ou déplace) vos photos par année/mois et/ou boîtier, avec un journal CSV.\n\n"
                "PUISSANCE (GPU)\n"
                "   La carte graphique accélère la préparation de la recherche IA. Pour l'activer, lancez une fois\n"
                "   4_ACTIVER_GPU.bat puis cochez « Utiliser la carte graphique ». Les miniatures sont mises en cache\n"
                "   sur le disque : elles s'affichent instantanément la 2e fois.\n\n"
                "VISIONNEUSE (double-clic sur une photo)\n"
                "   Molette = zoom · glisser = déplacer · ◀ ▶ ou PageUp/PageDown = photo suivante ·\n"
                "   Espace = cocher/décocher · 0 = ajuster · 1 = taille réelle · Échap = fermer.\n"
                "   Pour un RAW, le zoom est limité par l'aperçu JPEG intégré au fichier.\n\n"
                "CHOISIR PRÉCISÉMENT CE QUI EST SUPPRIMÉ\n"
                "   • Cliquez sur une photo (ou sur son bandeau) pour la COCHER : elle devient rouge « À SUPPRIMER ».\n"
                "     Un 2e clic la décoche. Maj+clic coche toute une série d'un coup.\n"
                "   • « Tout sélectionner (ce lot) » coche tout, puis décochez celles à garder.\n"
                "   • La catégorie « 🗑 SÉLECTION à supprimer » liste exactement ce qui sera effacé.\n"
                "   • La sélection est vidée à chaque lancement du programme.\n"
                "   • Clic droit sur une photo (ou bouton 🗑 de la visionneuse) = supprimer CETTE photo seulement.\n\n"
                "SUPPRESSION — rien n'est supprimé avant votre validation, puis tout part dans la Corbeille Windows."
            )
            tk.Label(top, text=texte, justify="left", bg=C["bg"], padx=16, pady=12,
                     font=("Segoe UI", 10)).pack()

        def a_propos(self):
            messagebox.showinfo(
                f"À propos de {NOM_APP}",
                f"🐊 {NOM_APP} — version {VERSION}\n\nCréé pour {AUTEUR}.\n\n"
                "Trie les photos nettes, floues ou trop sombres, cherche par IA\n"
                "et supprime par lot après validation (Corbeille Windows).")

        # ---------- suppression ----------
        def _avec_jumeaux(self, existants):
            deja = set(existants)
            sortie = list(existants)
            caches = {}
            for p in existants:
                dossier, nom = os.path.split(p)
                base = os.path.splitext(nom)[0].lower()
                if dossier not in caches:
                    try:
                        caches[dossier] = os.listdir(dossier)
                    except OSError:
                        caches[dossier] = []
                for f in caches[dossier]:
                    b, e = os.path.splitext(f)
                    if b.lower() == base and (e.lower() in EXTENSIONS or e.lower() == ".xmp"):
                        q = os.path.join(dossier, f)
                        if q not in deja:
                            deja.add(q)
                            sortie.append(q)
            return sortie

        def _effacer(self, chemins, question, parent=None, bilan=True, confirmer=True):
            """Confirme puis envoie les fichiers à la Corbeille. Retourne True si effectué."""
            existants = [p for p in chemins if os.path.exists(p)]
            if not existants:
                messagebox.showinfo("Suppression", "Aucune photo à supprimer.", parent=parent)
                return False
            if self.var_jumeaux.get():
                existants = self._avec_jumeaux(existants)
            if confirmer and not messagebox.askyesno(
                    "Valider la suppression",
                    f"{question}\n\n{len(existants)} fichier(s)"
                    f"{' (jumeaux compris)' if self.var_jumeaux.get() else ''} "
                    "seront envoyés à la Corbeille Windows.\n"
                    "Vous pourrez les restaurer depuis la Corbeille si besoin.\n\nConfirmer ?",
                    icon="warning", parent=parent):
                return False
            self.var_msg.set("Suppression en cours…")
            self.root.update_idletasks()
            tailles = {}
            for p in existants:
                try:
                    tailles[p] = os.path.getsize(p)
                except OSError:
                    tailles[p] = 0
            echecs = set(vers_corbeille(existants))
            supprimes = [p for p in existants if p not in echecs]
            conn = ouvrir_db()
            self.suppression_faite = self.suppression_faite or bool(supprimes)
            conn.executemany("INSERT INTO corbeille_log VALUES(?,?,?)",
                             [(datetime.now().strftime("%Y-%m-%d %H:%M:%S"), p, tailles.get(p, 0)) for p in supprimes])
            for table in ("photos", "rejets", "embeds", "hashes"):
                conn.executemany(f"DELETE FROM {table} WHERE path=?", [(p,) for p in supprimes])
            conn.commit()
            conn.close()
            self.recharger()
            msg = f"{len(supprimes)} fichier(s) envoyé(s) à la Corbeille."
            if echecs:
                msg += f" {len(echecs)} n'ont pas pu être supprimés."
            self.var_msg.set(msg)
            if bilan or echecs:
                messagebox.showinfo("Terminé", msg, parent=parent)
            return len(supprimes) > 0

        def supprimer(self):
            """Supprime toutes les photos rejetées (après avoir proposé de les revoir)."""
            existants = [p for p in self.rejets if os.path.exists(p)]
            if existants:
                self.sauver_selection(auto=True)
            if not existants:
                messagebox.showinfo("Suppression", "Aucune photo sélectionnée.\n\nCochez d'abord les photos à supprimer (clic sur la photo).")
                return
            if self.cat != "rejetees":
                rep = messagebox.askyesnocancel(
                    "Avant de supprimer",
                    f"{len(existants)} photos sont sélectionnées pour suppression.\n\n"
                    "Voulez-vous d'abord les REVOIR une par une ?\n"
                    "(cliquez sur une photo pour la décocher)\n\n"
                    "Oui = afficher la sélection\n"
                    "Non = passer directement à la suppression\n"
                    "Annuler = ne rien faire")
                if rep is None:
                    return
                if rep:
                    self.choisir_cat("rejetees")
                    return
            self._effacer(existants, f"{len(existants)} photos sélectionnées vont être supprimées.")

        def historique_suppressions(self):
            conn = ouvrir_db()
            lignes = conn.execute("SELECT date, path, taille FROM corbeille_log ORDER BY date DESC").fetchall()
            conn.close()
            top = tk.Toplevel(self.root)
            top.title("Historique des suppressions")
            top.configure(bg=C["bg"])
            top.geometry("900x520")
            top.transient(self.root)
            tk.Label(top, text="📜 Photos envoyées à la Corbeille par Le Croc Pixel", font=("Segoe UI", 13, "bold")).pack(anchor="w", padx=12, pady=(10, 0))
            tk.Label(top, text="Pour récupérer une photo : ouvrez la Corbeille Windows, clic droit sur le fichier > Restaurer.",
                     fg=C["gris"]).pack(anchor="w", padx=12)
            fr = tk.Frame(top)
            fr.pack(fill="both", expand=True, padx=12, pady=6)
            tv = ttk.Treeview(fr, columns=("date", "nom", "dossier", "taille"), show="headings")
            for col, titre, larg in (("date", "Date", 140), ("nom", "Fichier", 220), ("dossier", "Dossier d'origine", 400), ("taille", "Taille", 80)):
                tv.heading(col, text=titre)
                tv.column(col, width=larg, anchor="w")
            sb = ttk.Scrollbar(fr, orient="vertical", command=tv.yview)
            tv.configure(yscrollcommand=sb.set)
            tv.pack(side="left", fill="both", expand=True)
            sb.pack(side="right", fill="y")
            for d, p, t in lignes[:20000]:
                tv.insert("", "end", values=(d, os.path.basename(p), os.path.dirname(p), f"{t / 1048576:.1f} Mo"))
            tk.Label(top, text=f"{len(lignes)} suppression(s) enregistrée(s) — {sum(t for _, _, t in lignes) / 1073741824:.2f} Go libérés au total").pack()

            def corbeille():
                if os.name == "nt":
                    subprocess.Popen("explorer shell:RecycleBinFolder")

            def copier():
                k = tv.selection()
                if k:
                    v = tv.item(k[0])["values"]
                    self.root.clipboard_clear()
                    self.root.clipboard_append(os.path.join(str(v[2]), str(v[1])))
                    self.var_msg.set("Chemin copié.")

            def exporter():
                f = filedialog.asksaveasfilename(defaultextension=".csv", initialfile="suppressions.csv", filetypes=[("CSV", "*.csv")])
                if f:
                    with open(f, "w", newline="", encoding="utf-8-sig") as fh:
                        w = csv.writer(fh, delimiter=";")
                        w.writerow(["Date", "Fichier", "Taille (octets)"])
                        w.writerows(lignes)
            lig = tk.Frame(top)
            lig.pack(pady=8)
            bouton(lig, "🗑 Ouvrir la Corbeille", corbeille, C["orange"]).pack(side="left", padx=3)
            bouton(lig, "📋 Copier le chemin", copier, C["bleu"]).pack(side="left", padx=3)
            bouton(lig, "📄 Exporter (CSV)", exporter, C["vert"]).pack(side="left", padx=3)

        def supprimer_une(self, p, parent=None):
            """Supprime UNE seule photo (clic droit ou visionneuse)."""
            return self._effacer([p], f"Supprimer cette photo ?\n{os.path.basename(p)}",
                                 parent=parent, bilan=False, confirmer=self.var_confirm.get())

    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    mp.freeze_support()
    if "--icone" in sys.argv:
        print("Icône créée :", creer_icone())
        sys.exit(0)
    main()
