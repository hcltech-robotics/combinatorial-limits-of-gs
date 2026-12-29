"""Stock package verification, reused from the comparator capture module."""

import hashlib
from importlib.metadata import distribution
from pathlib import Path
from reference import (
    COMMIT,
    GIT_BLOBS,
    OPTIONS,
    SOURCE_SHA256,
    VERSION,
    validate_reference,
)


def provenance():
    import gsplat
    import torch

    if gsplat.__version__ != VERSION:
        raise RuntimeError("Reference is pinned to gsplat 1.5.3")
    dist = distribution("gsplat")
    hashes = {}
    for k in SOURCE_SHA256:
        data = Path(dist.locate_file("gsplat/" + k)).read_bytes()
        hashes[k] = hashlib.sha256(data).hexdigest()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if blob != GIT_BLOBS[k]:
            raise ValueError(f"Different source at {k}")
    meta = {
        "gsplat": gsplat.__version__,
        "upstream_tag": "v" + VERSION,
        "upstream_commit": COMMIT,
        "torch": str(torch.__version__),
        "device": torch.cuda.get_device_name(),
        "cuda": torch.version.cuda,
        "files": hashes,
        "options": OPTIONS.copy(),
    }
    validate_reference(meta)
    return meta
