"""Check a freshly built reader copy. Requires PyMuPDF and the pinned Lean project."""

import argparse
import csv
import re
import subprocess
import unicodedata
from collections import Counter
from itertools import product

import pymupdf

from build import ALIASES, COMPANIONS, FORMAL, MAIN, OUT, VERSION, main, pdf_path, typeset


def require(condition, message):
    if not condition:
        raise ValueError(message)


def examples():
    # Use the forward definition for edges in the two drawings.
    def step(x):
        return x // 2 if x % 2 == 0 else (3*x + 1) // 2

    for a, expected in [(7, {74, 224}), (20, {640, 212, 70, 23, 208, 68, 22, 7})]:
        nodes = {a}
        for _ in range(5):
            nodes = {x for x in range(1, 2 * max(nodes) + 1) if x % 3 and step(x) in nodes}
        require(nodes == expected, f"depth-five leaves at {a}")
    # Section 10.1. Since |T(x)| >= |x|/2, this interval contains every
    # preimage of a target with |a| <= 20, including paths around cycles.
    counts = {a: [] for a in range(-20, 21) if a % 3}
    for k in range(9):
        full, pruned = Counter(), Counter()
        radius = 20 * 2**k
        for x in range(-radius, radius + 1):
            y = x
            for _ in range(k):
                y = step(y)
            full[y] += 1
            if x % 3:
                pruned[y] += 1
        for a, levels in counts.items():
            levels.append(pruned[a])
            require(pruned[a] <= full[a] <= sum(levels) <= 8 * pruned[a], (a, k))
            if k >= 4:
                require(pruned[a] >= 2 * levels[k-4], (a, k))

    path = [20, 40, 80, 53, 35, 70]
    require(list(map(step, path[1:])) == path[:-1], "inverse edges")
    require([x % 2 for x in path[1:]] == [0, 0, 1, 1, 0], "edge weights")
    table = [((pow(2, -g, 9) + 3*pow(2, -g-h, 9)) % 9)
             for g, h in product(range(1, 5), (1, 2))]
    require(table == [8, 2, 4, 1, 2, 5, 1, 7], "word table")


def lean_names(rows):
    names = {name for row in rows for name in row["Lean"].split()}
    names.update("TreeStatement." + n for n in
                 "level_eq finite_level sizes sizes_eq by_weight moving".split())
    names.add("InverseTree.Signed.card")
    source = "import Collatz\nopen Collatz\n" + "".join(f"#check {n}\n" for n in sorted(names))
    subprocess.run(["lake", "env", "lean", "--stdin"], input=source, cwd=FORMAL,
                   check=True, text=True)
    print(len(names), "Lean names resolved")


def check_links(rows):
    aux = (OUT / (MAIN + ".aux")).read_text(encoding="utf-8")
    targets = {key: (int(page), name) for key, page, name in re.findall(
        r"\\newlabel{d:([^}]+)}{{[^}]*}{(\d+)}{.*?}{(section\*\.\d+)}", aux)}
    require(set(targets) == {row["label"] for row in rows}, "definition labels")
    expected = Counter(row["label"] for row in rows)
    expected.update(ALIASES.values())
    expected.update(row["label"] for row in rows if row["symbol"])
    terms = {row["term"]: row["label"] for row in rows}
    terms.update(ALIASES)
    symbols = [row["label"] for row in rows if row["symbol"]]
    pdf = pymupdf.open(pdf_path(MAIN))
    destinations = pdf.resolve_names()
    contact = "mailto:bolek@bobcik.com"
    repository = "https://github.com/bbobcik/math"
    require(any(link.get("uri") == contact for link in pdf[0].get_links()), "author email")
    require(any(link.get("uri") == repository for page in pdf for link in page.get_links()),
            "source repository")
    start = int(re.search(r"\\newlabel{index}{{[^}]*}{(\d+)}", aux)[1])
    count = 0
    for page in pdf:
        body = page.get_text()
        require(body.strip() and "??" not in body and "\ufffd" not in body, page.number)
        for link in page.get_links():
            if "uri" in link:
                require(link["uri"].startswith("https://") or link["uri"] == contact, link)
                continue
            count += 1
            name = link["nameddest"]
            require(name in destinations and 0 <= link["page"] < len(pdf), link)
            if page.number + 1 < start:
                continue
            box = link["from"]
            words = [word[4] for word in page.get_text("words")
                     if box.contains(pymupdf.Point((word[0]+word[2])/2, (word[1]+word[3])/2))]
            printed = unicodedata.normalize("NFKC", " ".join(words)).strip()
            if page.number + 1 == start:
                term = re.sub(r"\s+\d+$", "", printed)
                key = terms[term]
            else:
                key = symbols.pop(0)
            number, dest = targets[key]
            require(name == dest and link["page"] + 1 == number, (printed, dest, link))
            require(int(re.search(r"(\d+)$", printed)[1]) == number, (printed, number))
            expected[key] -= 1
    require(not symbols and not any(expected.values()), expected)
    print(len(pdf), "pages,", count, "internal links,", len(terms), "term lookups,",
          sum(bool(row["symbol"]) for row in rows), "notation lookups")


def check_version(name):
    with pymupdf.open(pdf_path(name)) as pdf:
        require(pdf.metadata["author"] == "Boleslav Bobčík", "byline")
        require(pdf.metadata["title"].endswith(f" (v{VERSION})"), name)
        require(pdf.metadata["subject"].endswith(f"version {VERSION}"), name)
        if name == MAIN:
            require(f"Version {VERSION}" in pdf[0].get_text(), name)
        else:
            require(all(f"v{VERSION}" in page.get_text() for page in pdf), name)
        print(pdf_path(name).name, len(pdf), "pages, version verified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="Also build and check both companions")
    args = parser.parse_args()
    main()
    check_version(MAIN)
    with (OUT / "register.tsv").open(encoding="utf-8") as register:
        records = list(csv.DictReader(register, delimiter="\t"))
    examples()
    check_links(records)
    lean_names(records)
    if args.all:
        for name in COMPANIONS:
            typeset(name)
            check_version(name)
