#!/usr/bin/env python3
"""Check document structure, source references and the built PDF offline.

This program is an artifact check. It never runs the mathematical verification
scripts or follows links to remote services. Requires pypdf and Poppler.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from subprocess import check_output
from urllib.parse import urlsplit
import xml.etree.ElementTree as ET

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "manuscript"
MAIN = TEX / "kdv-mainline.tex"
PDF = MAIN.with_suffix(".pdf")
DISCLOSURE = 'OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.'


def require(test, message):
    if not test:
        raise ValueError(message)


def expanded_source():
    paths = []

    def expand(path):
        require(path not in paths and path.parent in (TEX, TEX / "figures"), f"Unexpected input {path}")
        paths.append(path)
        return re.sub(r"\\input\{([^}]+)\}",
                      lambda m: expand(TEX / (m[1] + ".tex")), path.read_text())

    source = expand(MAIN)
    require(set(TEX.rglob("*.tex")) == set(paths), "Unreferenced TeX source")
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source)
    bib = re.findall(r"\\bibitem\{([^}]+)\}", source)
    cites = set()
    for group in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", source):
        cites.update(group.split(","))
    require(len(labels) == len(set(labels)), "Duplicate label")
    require(set(refs) <= set(labels), f"Undefined labels {set(refs)-set(labels)}")
    require(len(bib) == len(set(bib)) and cites == set(bib),
            f"Bibliography mismatch {cites ^ set(bib)}")
    figures = [p.name for p in paths if p.parent == TEX / "figures"]
    require(figures == ["periods.tex", "radii.tex"] and source.count(r"\begin{tikzpicture}") == 2,
            "Unexpected schematic inventory")
    require(source.count(DISCLOSURE) == 1, "Incorrect disclosure text")
    require(r"\texttt{OAI.NumberTheory.Transcendence.schanuel}" in source,
            "Missing external theorem declaration")
    require(len(labels) == 168 and sum(k.startswith("eq:") for k in labels) == 122,
            "Label inventory")
    tags = re.findall(r"\\tag\{([^}]+)\}\\label\{([^}]+)\}", source)
    require(tags == [("3.10a", "eq:residual"), ("4.3a", "eq:phases"),
                     ("4.3b", "eq:det-terms"), ("5.4a", "eq:exact-step"),
                     ("8.7a", "eq:scaled-XY")], "Unexpected equation tags")
    abstract = source.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    require(len(abstract.split()) <= 150, "Abstract length")
    require("a4paper,left=28mm,right=28mm,top=25mm,bottom=25mm" in source, "Geometry")
    print(f"TeX inputs including main {len(paths)}. Abstract words {len(abstract.split())}.")
    print(f"Unique labels {len(labels)}. Resolved source references {len(refs)}.")
    print(f"Cited bibliography entries {len(bib)}. Included vector figures {len(figures)}.")
    print("Body margins in mm, left/right/top/bottom = 28/28/25/25.")
    return [(tag, refs.count(key)) for tag, key in tags]


def check_pdf(tags, pages):
    pdf = PdfReader(PDF, strict=True)
    require(pdf.metadata.author == "Haibo Lu", "Author metadata")
    title = re.search(r"\\title\[[^]]+\]\{([^}]+)\}", MAIN.read_text())[1]
    require(pdf.metadata.title == title.replace("--", "–"), "Title metadata")
    require(not pdf.is_encrypted, "Encrypted PDF")
    dests = pdf.named_destinations
    internal, external = 0, []
    links = Counter()
    for n, page in enumerate(pdf.pages, 1):
        for box in (page.mediabox, page.cropbox):
            require(all(abs(float(x)-v) < .1 for x, v in zip(box, (0, 0, 595.276, 841.89))),
                    f"Unexpected page box on page {n}")
        require(page.rotation == 0, f"Page rotation on {n}")
        for ref in page.get("/Annots", []):
            link = ref.get_object()
            x0, y0, x1, y1 = map(float, link["/Rect"])
            require(0 <= x0 < x1 <= 596 and 0 <= y0 < y1 <= 842, f"Link area {n}")
            target = link["/A"]
            if target["/S"] == "/GoTo":
                require(target["/D"] in dests, f"Missing destination on {n}")
                internal += 1
                links[str(target["/D"])] += 1
            else:
                require(target["/S"] == "/URI", f"Unexpected link type {n}")
                url = str(target["/URI"])
                parts = urlsplit(url)
                require(parts.scheme == "https" and parts.hostname and " " not in url,
                        f"Invalid URI in PDF on {n}")
                external.append(url)
    for key, dest in dests.items():
        page = pdf.get_destination_page_number(dest)
        require(page is not None and 0 <= page < len(pdf.pages), f"Bad destination {key}")
    rev = "0a7d702ba75db81ba09de7600adeefcd637588c1"
    repo = f"https://github.com/openai/math/blob/{rev}/"
    required = {
        repo + "preprints/Schanuels-conjecture-December-11-2026/build/main.tex",
        repo + "lean/OAI/NumberTheory/Transcendence/Schanuel.lean",
        "https://math.mit.edu/~drew/schanuel/",
        "https://clopen.solutions/OP-00784/",
        "https://github.com/yuiyuiui/AIM/blob/0ca93304d829a56ae9970fde75c210f29f92e9f9/"
        "research/solutions/kdv-14pi-polynomial-decay/paper/manuscript.tex",
    }
    require(required <= set(external), "External source pointers")
    require(len(pages) == len(pdf.pages), "Text extraction page count")
    # Match custom tags to visible numbers on the right margin. AMS destination
    # names can change when a preceding tagged equation is added.
    def position(key):
        dest = dests[key]
        return pdf.get_destination_page_number(dest), 841.89 - float(dest.top)

    custom = sorted((k for k in dests if k.startswith("AMS.")), key=position)
    require(len(custom) == len(tags), "Unexpected custom tag count")
    for (tag, expected_links), key in zip(tags, custom):
        page, y = position(key)
        before = tag[:-1]
        section, n = before.split(".")
        after = f"{section}.{int(n)+1}"
        require(position("equation."+before) < (page, y) < position("equation."+after),
                f"Misplaced destination {key}")
        visible = [w for w in pages[page].findall(".//{*}word")
                   if w.text == f"({tag})" and float(w.get("xMin")) > 470
                   and 0 <= float(w.get("yMin")) - y < 10]
        require(len(visible) == 1 and links[key] == expected_links >= 1, (tag, key, page+1))
    for key in ("figure.1", "figure.2", "table.1"):
        require(links[key] and key in dests, f"Missing link to {key}")

    def bookmarks(items):
        for obj in items:
            if isinstance(obj, list):
                yield from bookmarks(obj)
            else:
                yield obj

    toc = list(bookmarks(pdf.outline))
    targets = [pdf.get_destination_page_number(d) for d in toc]
    require(targets == sorted(targets) and targets[0] == 0 and targets[-1] < len(pdf.pages),
            "Bookmark order")
    # The AMS bibliography adds a bookmark to the source headings.
    headings = sum(len(re.findall(r"\\(?:sub)?section\*?\{", p.read_text()))
                   for p in TEX.glob("*.tex"))
    require(len(toc) == headings + 1 and toc[-1].title == "References",
            "Outline and manuscript headings differ")
    print(f"PDF SHA-256 {sha256(PDF.read_bytes()).hexdigest()}")
    print(f"Title and author match. {len(pdf.pages)} unrotated A4 pages, 595.276 x 841.89 bp.")
    print(f"Bookmarks {len(toc)}. Named destinations {len(dests)}. Internal links {internal}.")
    print(f"HTTPS annotations {len(external)} for {len(set(external))} URLs (syntax only).")
    print("Pinned Jin, Schanuel and Lean URLs, the posted record and the Jin index are present.")
    print("Tag targets, adjacent numbers and source reference counts match the printed PDF.")
    for (tag, count), key in zip(tags, custom):
        print(f"({tag}) page {position(key)[0]+1}, destination {key}, links {count}.")
    print("Linked floats:", ", ".join(f"{k} p. {position(k)[0]+1}"
                                      for k in ("figure.1", "figure.2", "table.1")))


def check_rendered_text(pages):
    all_words = []
    for n, page in enumerate(pages, 1):
        words = page.findall(".//{*}word")
        require(len(words) > 50, f"Possibly blank page {n}")
        all_words.extend(words)
        numbers = [w.text for w in words if (float(w.get("yMin")) < 63 if n > 1
                                             else float(w.get("yMax")) > 780)]
        require(str(n) in numbers, f"Printed page number on {n}")
    bounds = [(min if k.endswith("Min") else max)(float(w.get(k)) for w in all_words)
              for k in ("xMin", "xMax", "yMin", "yMax")]
    # These limits include running heads and the first-page footer. Inter-glyph
    # spacing, tall formula pieces and microtype protrusion affect ink bounds.
    require(bounds[0] >= 73 and bounds[1] <= 522 and bounds[2] >= 47 and bounds[3] <= 789,
            f"Unexpected bounding extent {bounds}")
    txt = check_output(["pdftotext", "-layout", str(PDF), "-"]).decode()
    illegal = Counter(ord(c) for c in txt if ord(c) < 32 and c not in "\t\r\n\f")
    require(not illegal and "??" not in txt, f"Text extraction issues {illegal}")
    normalized = " ".join(txt.split()).lower()
    require(".." not in normalized, "Duplicate stop in extracted text")
    for part in ("haibo lu", "shanghai institute of technology, shanghai, china",
                 "declaration of generative ai use", "openai codex (gpt-6.3 astra) was used",
                 "theorem 1.1.", "corollary 1.2.", "appendix b.", "references"):
        require(part in normalized, f"Missing {part}")
    flat = check_output(["pdftotext", str(PDF), "-"]).decode()
    flat = re.sub(r"(?<=[a-z])-\n(?=[a-z])", "", flat)
    require(DISCLOSURE in " ".join(flat.split()), "Full disclosure after text extraction")
    print("Full declaration matches the supplied text in both source and PDF.")
    print("Printed page numbers checked on all pages. No blank pages or unresolved marks.")
    print("Word extents in bp from top left (x_min, x_max, y_min, y_max) = "
          + ", ".join(f"{v:.3f}" for v in bounds) + ".")
    print("Affiliation and AI disclosure present. No disallowed text control codes.")
    fonts = check_output(["pdffonts", str(PDF)]).decode().splitlines()[2:]
    for line in fonts:
        require("Type 3" not in line and line.split()[-5:-2] == ["yes"] * 3, line)
    images = check_output(["pdfimages", "-list", str(PDF)]).decode().splitlines()[2:]
    require(fonts and not images, "Font or image inventory")
    print(f"{len(fonts)} embedded subset fonts with Unicode tables. No Type 3 or bitmap images.")


def main():
    tags = expanded_source()
    bbox = check_output(["pdftotext", "-bbox", str(PDF), "-"])
    pages = ET.fromstring(bbox).findall(".//{*}page")
    check_pdf(tags, pages)
    check_rendered_text(pages)
    print("Document structure and layout diagnostics complete.")


if __name__ == "__main__":
    main()
