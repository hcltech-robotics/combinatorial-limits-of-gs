"""Audit the public tree, the project subpath and all 8,192 browser records."""

import collections
from fractions import Fraction
import hashlib
from html.parser import HTMLParser
import json
import math
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit
from zipfile import ZipFile

DOCS = Path(__file__).resolve().parents[1] / "docs"
URL = "https://hcltech-robotics.github.io/combinatorial-limits-of-gs/"
REPO = "https://github.com/hcltech-robotics/combinatorial-limits-of-gs"
TITLE = "On the Combinatorial Limits of Ordered Layers as Representations of Gaussian Volumes"


class Inventory(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.urls, self.links = set(), [], {}
        self.checked = 0
        self.metadata = {}
        self.authors = collections.defaultdict(list)

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "id" in a:
            assert a["id"] not in self.ids, a["id"]
            self.ids.add(a["id"])
        for key in ("href", "src", "poster", "srcset"):
            if key in a:
                self.urls.append(a[key])
        if tag == "meta":
            key = a.get("property") or a.get("name", "")
            if key in ("author", "citation_author", "citation_author_institution"):
                self.authors[key].append(a["content"])
            if key.startswith(("og:", "twitter:")):
                assert key not in self.metadata, key
                self.metadata[key] = a["content"]
        if tag == "link":
            self.links[a.get("rel")] = a.get("href")
        if tag == "img":
            assert a.get("alt") and a.get("width"), a

    def validate(self):
        for value in self.urls:
            u = urlsplit(value)
            if u.scheme:
                assert u.scheme in ("https", "mailto"), value
                if value.startswith(URL):
                    assert (DOCS / unquote(value[len(URL) :])).exists()
                continue
            assert not u.netloc and not u.path.startswith("/"), value
            if u.path:
                f = (DOCS / unquote(u.path)).resolve()
                assert f.is_relative_to(DOCS) and f.is_file(), f
            if u.fragment:
                assert unquote(u.fragment) in self.ids, u.fragment
            self.checked += 1
        assert self.links["canonical"] == URL
        assert self.links["sitemap"] == URL + "sitemap.xml"


def web():
    page = (DOCS / "index.html").read_text()
    assert page.startswith("<!doctype html>") and f"<title>{TITLE}</title>" in page
    assert "{{" not in page.split("</head>")[0] and "noindex" not in page
    p = Inventory()
    p.feed(page)
    p.validate()
    assert (DOCS / ".nojekyll").exists()
    assert "<loc>" + URL + "</loc>" in (DOCS / "sitemap.xml").read_text()
    assert "Sitemap: " + URL + "sitemap.xml" in (DOCS / "robots.txt").read_text()
    ld = json.loads(
        re.search(r'<script type="application/ld\+json">(.*?)</script>', page)[1]
    )
    assert (
        ld["url"] == URL
        and ld["name"] == TITLE
        and ld["image"]["url"] == URL + "preview.jpg"
    )
    meta = p.metadata
    assert meta["og:url"] == ld["url"]
    assert meta["og:title"] == meta["twitter:title"] == TITLE
    assert meta["og:image"] == meta["twitter:image"] == ld["image"]["url"]
    assert meta["og:image:alt"] == meta["twitter:image:alt"] == ld["image"]["caption"]
    assert meta["twitter:card"] == "summary_large_image"
    assert meta["og:image:type"] == "image/jpeg"
    assert int(meta["og:image:width"]) == ld["image"]["width"] == 1200
    assert int(meta["og:image:height"]) == ld["image"]["height"] == 630
    assert (DOCS / "preview.jpg").read_bytes().startswith(b"\xff\xd8\xff")
    assert ld["isBasedOn"]["codeRepository"] == REPO
    for section in ("formal", "renderer"):
        assert f"{REPO}/tree/main/{section}" in p.urls
    bib = (DOCS / "ordered-layers.bib").read_text().strip()
    assert URL in bib and f'<pre id="citeText"><code>{bib}</code></pre>' in page
    authors = [
        ("Chris", "von Csefalvay"),
        ("Pranav", "Doma"),
        ("Achyuthan", "Unni Krishnan"),
        ("Tamás", "Földi"),
    ]
    names = [f"{given} {family}" for given, family in authors]
    citations = [f"{family}, {given}" for given, family in authors]
    assert [a["name"] for a in ld["author"]] == p.authors["author"] == names
    assert p.authors["citation_author"] == citations
    assert p.authors["citation_author_institution"] == ["HCLTech"] * len(authors)
    assert all(a["affiliation"]["name"] == "HCLTech" for a in ld["author"])
    assert "author = {" + " and ".join(citations) + "}" in " ".join(bib.split())
    for name in re.findall(r"url\(([^)]+)\)", (DOCS / "style.css").read_text()):
        assert (DOCS / name.strip("'\"")).is_file(), name
    for v in ("wide", "tall"):
        for ext in ("mp4", "webm"):
            assert (DOCS / f"flight-{v}.{ext}").stat().st_size > 100000
    assert len({u for u in p.urls if "/blob/" in u and ".lean#L" in u}) >= 15
    for f in DOCS.rglob("*"):
        assert not f.is_symlink() and f.suffix not in {
            ".pdf",
            ".tex",
            ".log",
            ".splat",
            ".ply",
            ".key",
            ".env",
        }, f
        if f.is_file():
            assert f.stat().st_size < 100 * 1024 * 1024
        if f.suffix in {".html", ".css", ".js", ".xml", ".txt", ".py", ".bib", ".json"}:
            body = f.read_text()
            for key in (
                "/Users/",
                "/home/",
                "localhost:",
                "127.0.0.1",
                "BEGIN PRIVATE KEY",
                "chatgpt.site",
            ):
                assert key not in body, (f, key)
    print(
        "Validated metadata, project-relative files and anchors.",
        p.checked,
        "local references.",
    )


def recorded():
    by_view = {}
    with ZipFile(DOCS / "rays/captured-rays.zip") as z:
        assert z.testzip() is None
        names = set()
        for line in z.read("MANIFEST.sha256").decode().splitlines():
            digest, f = line.split("  ", 1)
            assert not f.startswith("/") and ".." not in Path(f).parts
            assert hashlib.sha256(z.read(f)).hexdigest() == digest, f
            names.add(f)
        assert names | {"MANIFEST.sha256"} == set(z.namelist())
        for v in "AB":
            js = (DOCS / f"rays/{v}.js").read_text().strip()
            prefix = f'window.orderedRayData("{v}",'
            assert js.startswith(prefix) and js.endswith(");")
            data = json.loads(js[len(prefix) : -2])
            proof = json.loads(z.read(f"reports/verified-{v}.json"))["rows"]
            exact = json.loads(z.read(f"reports/minima-{v}.json"))
            assert len(data) == len(proof) == len(exact) == 4096
            for j, (r, row, recipe) in enumerate(zip(data, proof, exact)):
                assert [r["k"], r["b"]] == row[:2] and r["proof"] == row[4:6], (v, j)
                assert r["error"] == row[2:4] + [row[6]]
                assert max(r["error"][:2]) < 0.01 and (
                    not r["k"] or r["error"][2] > 0.01
                )
                assert (math.ceil(max(r["error"][:2]) * 1e9) + 1) < 10**7
                if r["k"]:
                    assert (math.floor(r["error"][2] * 1e9) - 1) > 10**7
                assert (
                    recipe["stack"] == r["stack"] and len(r["stack"]) == r["n"] + r["k"]
                )
                assert len(set(r["stack"])) == len(r["alpha"]) == r["n"]
                assert all(0 < a < 1 for a in r["alpha"])
                assert r.get("f", {}) == {
                    k: float(Fraction(a)) for k, a in recipe.get("front", {}).items()
                }
                if r["k"]:
                    assert (
                        len(r["z"]) == r["b"]
                        and abs(sum(q[1] for q in r["z"]) - 1) < 1e-12
                    )
                    if r["k"] == 1:
                        moving = int(next(iter(r["f"])))
                        stack = r["stack"]
                        first = stack.index(moving)
                        last = stack.index(moving, first + 1)
                        assert r["z"][0][0] == stack[:last] + stack[last + 1 :]
                        assert r["z"][1][0] == stack[:first] + stack[first + 1 :]
                        weight = (
                            r["f"][str(moving)]
                            / r["alpha"][list(dict.fromkeys(stack)).index(moving)]
                        )
                        assert abs(weight - r["z"][0][1]) < 1e-14
                    else:
                        for (seq, w, _), (ids, q) in zip(r["z"], recipe["blend"]):
                            assert seq == ids and w == float(Fraction(q))
                    mix = [sum(w * c[k] for _, w, c in r["z"]) for k in range(3)]
                    assert (
                        max(abs(a - b) for a, b in zip(mix, r["t"]))
                        <= r["error"][1] + 2e-11
                    )
                assert (
                    max(abs(a - b) for a, b in zip(r["y"], r["t"]))
                    <= r["error"][0] + 2e-11
                )
                assert max(abs(a - b) for a, b in zip(r["g"], r["t"])) < 0.00908
            by_view[v] = [(r["k"], r["b"]) for r in data]
            c = collections.Counter(by_view[v])
            assert c == {
                (0, 1): 2256 - (v == "B"),
                (1, 2): 1687 + (v == "B"),
                (2, 2): 92,
                (2, 3): 61,
            }
            print(v, dict(sorted(c.items())))
    assert [
        j for j, (a, b) in enumerate(zip(by_view["A"], by_view["B"])) if a != b
    ] == [76]
    print(
        "All 8,192 page records match their proof files. Only (170, 209) changes class."
    )


def comparison():
    """Recompute the displayed timing and error table from the downloadable run."""
    from summarise_run import LABELS, RECORDED, cells, summarise, markdown

    page = (DOCS / "index.html").read_text()
    section = page.split('id="rtx-results"', 1)[1].split("</table>", 1)[0]
    run = json.loads(RECORDED.read_text())
    assert run["views_requested"] == list("ABC")
    assert run["repeats"] == 36 and run["warmup"] == 6
    assert run["environment"]["resolution"] == [768, 480]
    assert "RTX PRO 6000 Blackwell" in run["environment"]["device"]
    assert set(run["method_order"]) == set(LABELS)
    assert 'href="rays/rtx-pro-6000.json"' in page
    for view in run["views"].values():
        report = view["verification"]
        assert report["passed"] and report["replay"]["mismatch"] == 0
        assert report["tolerance"] == 0.01
        assert len(view["samples"]) == len(LABELS) * run["repeats"]
        for name in LABELS:
            records = [x for x in view["samples"] if x["method"] == name]
            assert sorted(x["iteration"] for x in records) == list(
                range(run["repeats"])
            )
            assert all(x["wall_ms"] > 0 and x["stream_ms"] > 0 for x in records)
            row = report["rgb"][name]
            assert row["pixels"] == 768 * 480
            assert (
                row["pixels_over_tolerance"] / row["pixels"]
                == row["fraction_over_tolerance"]
            )
            if name in ("selective", "hybrid", "search", "direct"):
                assert row["pixels_over_tolerance"] == row["unresolved"] == 0
                assert row["max_channel_error"] <= row["max_upper"] < 0.01
    summary = summarise(run)
    for name, label in LABELS.items():
        row = "<td>" + "</td><td>".join(cells(summary[name])) + "</td>"
        assert f'<th scope="row">{label}</th>{row}' in section, label
    guide = DOCS.parent / "renderer" / "README.md"
    assert markdown(run) in guide.read_text()
    print(
        "Verified all 648 timing samples and the six rows in the site and benchmark guide."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    web()
    comparison()
    recorded()
