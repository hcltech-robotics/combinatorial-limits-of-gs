"""Compare every displayed RGB record and study image with the archived arrays."""

from fractions import Fraction as F
from io import BytesIO
import json
from pathlib import Path
from zipfile import ZipFile
import numpy as np
from PIL import Image

ROOT = Path(__file__).resolve().parents[1] / "docs" / "rays"


def composite(seq, alpha, palette, front=None):
    front = front or {}
    y = np.zeros(3)
    trans = 1.0
    seen = set()
    for i in seq:
        a = alpha[i]
        if i in front:
            a = front[i] if i not in seen else (a - front[i]) / (1 - front[i])
        y += trans * a * palette[i]
        trans *= 1 - a
        seen.add(i)
    return y


def display(c):
    x = np.clip(c, 0, 1)
    return np.rint(
        255 * np.where(x <= 0.0031308, 12.92 * x, 1.055 * x ** (1 / 2.4) - 0.055)
    ).astype("uint8")


def compare(filename, pixels):
    with Image.open(ROOT / filename) as im:
        assert np.array_equal(pixels, np.asarray(im.convert("RGB"))), filename


def audit(z, v):
    raw = (ROOT / f"{v}.js").read_text().strip()
    displayed = json.loads(raw[len(f'window.orderedRayData("{v}",') : -2])

    def file(label, suffix="npz"):
        return BytesIO(z.read(f"reports/{label}-{v}.{suffix}"))

    with np.load(file("rays"), allow_pickle=False) as d:
        rays = dict(d)
    with np.load(file("outputs"), allow_pickle=False) as d:
        outputs = dict(d)
    target = np.load(file("enclosures", "npy"), allow_pickle=False).mean(axis=-1)
    proof = json.loads(file("minima", "json").read())
    verified = json.loads(file("verified", "json").read())["rows"]
    lookup = {int(i): c.astype("f8") for i, c in zip(rays["ids"], rays["rgb"])}
    assert len(proof) == len(displayed) == len(verified) == len(target) == 4096
    mask = []
    for j, (r, data, claim) in enumerate(zip(displayed, proof, verified)):
        h = rays["hits"][slice(*rays["start"][j : j + 2])]
        a = {int(i): float(x) for i, x in zip(h["id"], h["a"])}
        op = {int(i): float(F(x)) for i, x in data.get("front", {}).items()}
        assert len(a) == r["n"] == len(h)
        assert r["alpha"] == [a[i] for i in dict.fromkeys(data["stack"])]
        assert np.max(np.abs(target[j] - r["t"])) < 5.2e-12
        assert (
            np.max(np.abs(composite(data["stack"], a, lookup, op) - r["y"])) < 5.2e-12
        )
        for ids, weight, values in r.get("z", []):
            assert np.max(np.abs(composite(ids, a, lookup) - values)) < 5.2e-12
        for key, title in [
            ("d", "stock"),
            ("m", "matched"),
            ("s", "selective"),
            ("g", "hybrid"),
        ]:
            assert (
                np.max(np.abs(outputs[title][j // 64, j % 64].astype(float) - r[key]))
                < 5.2e-9
            )
        mask.append({(0, 1): 0, (1, 2): 1, (2, 2): 2, (2, 3): 3}[tuple(claim[:2])])
    colours = np.array(
        [[222, 223, 235], [94, 56, 166], [231, 146, 52], [0, 102, 105]], dtype=np.uint8
    )
    compare(v + "-map.png", colours[np.array(mask).reshape(64, 64)])
    for name in ["stock", "hybrid", "reference"]:
        compare(f"{v}-{name}.png", display(outputs[name]))
    compare(v + "-reference.png", display(target.reshape(64, 64, 3)))
    if v == "A":
        with Image.open(ROOT / "tree.png") as source:
            assert source.size == (768, 480)
            compare("A-stock.png", np.asarray(source.convert("RGB"))[208:272, 158:222])
    print(
        f"{v} passed. Display samples, RGB fields, stack colours and endpoint colours agree."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with ZipFile(ROOT / "captured-rays.zip") as data:
        for view in "AB":
            audit(data, view)
