"""Produce a separate, portable HTML review copy of the project page."""

from base64 import b64encode
from pathlib import Path
import argparse
import json
import mimetypes
import re

DOCS = Path(__file__).resolve().parents[1] / "docs"
TYPES = {
    ".bib": "application/x-bibtex",
    ".py": "text/plain",
    ".woff2": "font/woff2",
    ".svg": "image/svg+xml",
    ".webp": "image/webp",
    ".zip": "application/zip",
    ".mp4": "video/mp4",
    ".webm": "video/webm",
}


def url(name):
    f = DOCS / name
    mime = (
        TYPES.get(f.suffix)
        or mimetypes.guess_type(str(f))[0]
        or "application/octet-stream"
    )
    return "data:" + mime + ";base64," + b64encode(f.read_bytes()).decode("ascii")


def script(tag):
    name = tag[1]
    t = (DOCS / name).read_text()
    if name == "flight.js":
        clips = {
            v: {ext: url(f"flight-{v}.{ext}") for ext in ("mp4", "webm")}
            for v in ("wide", "tall")
        }
        posters = {v: url(f"open-{v}.webp") for v in clips}
        old = "const path='flight-'+view+(mp4?'.mp4':'.webm');"
        assert t.count(old) == 1
        t = t.replace(
            old, "const path=" + json.dumps(clips) + "[view][mp4?'mp4':'webm'];"
        )
        t = t.replace(
            "film.poster='open-'+view+'.webp';",
            "film.poster=" + json.dumps(posters) + "[view];",
        )
    elif name == "rays/study.js":
        start = t.index("    const script=document.createElement('script');")
        end = t.index("    document.head.appendChild(script);", start) + len(
            "    document.head.appendChild(script);"
        )
        t = (
            t[:start]
            + """    queueMicrotask(()=> {
      const blob=document.getElementById('record'+key);
      window.orderedRayData(key,JSON.parse(blob.textContent));
    });"""
            + t[end:]
        )
        maps = {v: url(f"rays/{v}-map.png") for v in "AB"}
        t = t.replace(
            "image.src='rays/'+v+'-map.png';", "image.src=" + json.dumps(maps) + "[v];"
        )
        t += """\n(()=>{
const src=document.querySelector('#capture a[download="captured-rays.zip"]');
const dst=document.getElementById('offlineRecordLink');
dst.href=src.href;dst.download=src.download;
})();"""
    assert "</script" not in t.lower()
    return "<script>\n" + t + "\n</script>"


def stylesheet(tag):
    css = (DOCS / tag[1]).read_text()
    css = re.sub(r"url\(([\w./-]+)\)", lambda m: "url(" + url(m[1]) + ")", css)
    return "<style>" + css + "</style>"


def build(path):
    s = (DOCS / "index.html").read_text()
    s = s.replace(
        '<meta name="robots" content="index,follow,max-image-preview:large">',
        '<meta name="robots" content="noindex,nofollow">',
    )
    s = re.sub(r'<link rel="preload"[^>]*>\n', "", s)
    s = s.replace('href="mark.svg"', 'href="' + url("mark.svg") + '"')
    s = re.sub(r'<link rel="stylesheet" href="([^"]+)">', stylesheet, s)
    s = re.sub(
        r' (src|srcset)="([\w./-]+\.(?:png|webp|svg))"',
        lambda m: " " + m[1] + '="' + url(m[2]) + '"',
        s,
    )
    s = re.sub(
        r'<a href="(examples.json|ordered-layers.bib|check_examples.py|rays/rtx-pro-6000.json)" download=',
        lambda m: '<a href="' + url(m[1]) + '" download=',
        s,
    )
    s = re.sub(
        '<a href="rays/captured-rays.zip" download(?:="captured-rays.zip")?>captured-ray supplement',
        r'<a id="offlineRecordLink" href="#raySupplement">captured-ray supplement',
        s,
    )
    s = re.sub(
        '<a href="rays/captured-rays.zip" download(?:="captured-rays.zip")?>',
        lambda m: '<a id="raySupplement" href="'
        + url("rays/captured-rays.zip")
        + '" download="captured-rays.zip">',
        s,
    )
    assert s.count("data:application/zip;base64,") == 1
    data = []
    for v in "AB":
        raw = (DOCS / f"rays/{v}.js").read_text().strip()
        head = f'window.orderedRayData("{v}",'
        assert raw.startswith(head) and raw.endswith(");")
        payload = raw[len(head) : -2]
        assert len(json.loads(payload)) == 4096 and "<" not in payload
        data.append(
            f'<script id="record{v}" type="application/json">' + payload + "</script>"
        )
    pos = s.index('<script src="rays/study.js">')
    s = s[:pos] + "\n".join(data) + "\n" + s[pos:]
    s = re.sub(r'<script src="([\w./-]+)"></script>', script, s)
    assert "<script src=" not in s and 'href="rays/' not in s
    if path.resolve().is_relative_to(DOCS):
        raise ValueError("Use a destination outside the served site")
    with path.open("x", encoding="utf-8") as f:
        f.write(s)
    print(path, path.stat().st_size, "bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    build(parser.parse_args().output)
