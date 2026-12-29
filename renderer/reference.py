"""Pinned stock reference. Source digests are independent of capture digests."""

VERSION = "1.5.3"
COMMIT = "937e29912570c372bed6747a5c9bf85fed877bae"
SOURCE_SHA256 = {
    "rendering.py": "6b5e4101035031afbb26bed7e496382c7502f9d8bc7cc9a432f290674a4d9133",
    "cuda/_wrapper.py": "b710953ca19e47ac93583e67cb44ea4bb92b97d06ba67ae5d950a71c878dc4e4",
    "cuda/csrc/RasterizeToPixelsFromWorld3DGSFwd.cu": "d747fcd08d8d57d5a28dc7babe1ecf1d831791c816d394347a7e4680e50ae637",
    "cuda/csrc/ProjectionUT3DGSFused.cu": "1e565082e7314a3bb25c780435cd61399c3c11ca805eb6ac7e25480be2055400",
    "cuda/csrc/IntersectTile.cu": "ca321d5e1f2e7b48372bf428d1f2fe92a2115bccdb186b83c0725bc84095b015",
}
GIT_BLOBS = {
    "rendering.py": "2054fed2e33fdffa8965beef0871a52a2227965c",
    "cuda/_wrapper.py": "286685ff9fc3f195168bda4158fb4bff674d7498",
    "cuda/csrc/RasterizeToPixelsFromWorld3DGSFwd.cu": "b4d138866fc7a1edef6c8bb1608fe340d49fc088",
    "cuda/csrc/ProjectionUT3DGSFused.cu": "d292a03fc022febfb0c8c80ec5270772455319f8",
    "cuda/csrc/IntersectTile.cu": "85ab99450b9cfb7dcee7e3b5b7023391fbc02c1d",
}
OPTIONS = {
    "with_eval3d": True,
    "with_ut": True,
    "packed": False,
    "tile_size": 16,
    "camera_model": "pinhole",
    "rasterize_mode": "classic",
    "eps2d": 0.3,
    "render_mode": "RGB",
}


def validate_reference(meta):
    required = {
        "gsplat": VERSION,
        "upstream_commit": COMMIT,
        "upstream_tag": "v" + VERSION,
        "files": SOURCE_SHA256,
        "options": OPTIONS,
    }
    for key, expected in required.items():
        if meta.get(key) != expected:
            raise ValueError(f"Capture does not match pinned reference field {key}")
