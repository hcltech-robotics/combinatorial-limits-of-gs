"""A reproducible interval check for the binary32 normal CDF approximation."""

from flint import arb, ctx
from pathlib import Path
import re, json

ctx.prec = 128


def proof(steps=4096):
    src = Path("phi8.cuh").read_text()
    coef = [arb(float.fromhex(x)) for x in re.findall(r"(-?0x[0-9.abcdef]+p[-+]?[0-9]+)f", src)]
    assert len(coef) == 9 and 4096 <= steps and steps & (steps - 1) == 0
    u = arb(2) ** (-24)
    tiny = arb(2) ** (-110)
    q = (arb(2) * arb.pi()).sqrt()
    width = arb(3) / steps
    clip_at = arb(6)

    def poly(x):
        t = x - 3
        p = coef[0]
        p1 = p2 = arb(0)
        et = 3 * u
        e = arb(0)
        for c in coef[1:]:
            top = p.abs_upper()
            p2 = p2 * t + 2 * p1
            p1 = p1 * t + p
            p = p * t + c
            e = (t.abs_upper() + et) * e + top * et
            e += u * (p.abs_upper() + e) + tiny
        p8 = p
        for _ in range(3):
            e = e * (2 * p8.abs_upper() + e)
            p8 = p8 * p8
            e += u * (p8.abs_upper() + e) + tiny
        f = (-x * x / 2).exp() / q
        return p8, 8 * p**7 * p1 + f, 56 * p**6 * p1 * p1 + 8 * p**7 * p2 - x * f, e + u

    dmax = [arb(0) for _ in range(3)]
    for i in range(steps):
        x = (2 * i + 1) * width
        y, e1, _, _ = poly(x)
        _, _, e2, rounding = poly(arb(x, width))
        approx = (
            (y - (x / arb(2).sqrt()).erfc() / 2).abs_upper()
            + width * e1.abs_upper()
            + width**2 / 2 * e2.abs_upper()
        )
        total = approx + rounding
        assert total < arb("1.2e-6"), (i, total)
        for k, v in enumerate([approx, rounding, total]):
            if v.upper() > dmax[k]:
                dmax[k] = v.upper()
    tail = poly(clip_at)
    assert tail[0].abs_upper() + tail[3] + arb("1e-9") < arb("1.2e-6")
    return dict(
        cells=steps,
        upper_bound=1.2e-6,
        rounded_for_display=list(map(float, dmax)),
        tail_rounded_for_display=float(tail[0].abs_upper() + tail[3] + arb("1e-9")),
    )


if __name__ == "__main__":
    result = proof()
    print(result)
    Path("reports").mkdir(exist_ok=True)
    Path("reports/normal-polynomial.json").write_text(json.dumps(result, indent=2) + "\n")
