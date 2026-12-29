"""Download or check the fixed benchmark scene. No Python packages are required."""

import argparse
import hashlib
import os
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.error import URLError
from urllib.request import Request, urlopen

SCENE = Path(__file__).resolve().parent / "inputs" / "ChristmasTree.splat"
URL = "https://huggingface.co/keijiro-tk/splat-data/resolve/8eadd6b3319172ce3e1bc5f299e47f4ee9be3434/ChristmasTree.splat"
SHA256 = "b302f4caf087b9a382783fb7a34709ef275e42c939c6a8023fdae0480de1c6c1"
BYTES = 56_798_144


def check(path):
    if not path.is_file():
        raise FileNotFoundError(f"{path} is missing. Run python fetch_scene.py first.")
    if path.stat().st_size != BYTES:
        raise ValueError(f"Wrong file size for {path}. Expected {BYTES:,} bytes.")
    with path.open("rb") as src:
        actual = hashlib.file_digest(src, "sha256").hexdigest()
    if actual != SHA256:
        raise ValueError(
            f"SHA-256 mismatch for {path}. Expected {SHA256}, got {actual}."
        )


def fetch(path=SCENE):
    if path.exists() or path.is_symlink():
        check(path)
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    req = Request(URL, headers={"User-Agent": "ordered-layers-benchmark/1"})
    with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp_path = Path(tmp.name)
    try:
        with urlopen(req, timeout=90) as src, tmp_path.open("wb") as dest:
            while chunk := src.read(1 << 20):
                if dest.tell() + len(chunk) > BYTES:
                    raise ValueError("Scene download exceeds the pinned file size.")
                dest.write(chunk)
        check(tmp_path)
        # Expose only the verified file. Never replace an existing scene.
        try:
            os.link(tmp_path, path)
        except FileExistsError:
            check(path)
    finally:
        tmp_path.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="check the local file without using the network",
    )
    args = parser.parse_args()
    try:
        if args.check:
            check(SCENE)
        else:
            fetch()
    except (URLError, OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\nSource: {URL}\nDestination: {SCENE}\n")
    print(f"Verified {SCENE.name} ({BYTES:,} bytes, SHA-256 {SHA256}).")
