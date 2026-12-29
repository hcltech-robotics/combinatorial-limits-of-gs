"""Run from renderer with python -m unittest discover -s tests. No CUDA or network."""

from contextlib import redirect_stderr
import hashlib
from io import BytesIO, StringIO
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import numpy as np

import benchmark
from build_piece import table
import fetch_scene


class TestDriver(unittest.TestCase):
    def test_defaults(self):
        args = benchmark.parse_args([])
        self.assertEqual(args.views, ["A", "B", "C"])
        self.assertEqual(args.methods, ["stock", "selective", "hybrid"])
        self.assertEqual((args.warmup, args.repeats), (3, 15))
        self.assertFalse(args.verify)
        self.assertIsNone(args.out)

    def test_invalid_arguments_do_not_start_a_run(self):
        with TemporaryDirectory() as d, redirect_stderr(StringIO()):
            for argv in (
                ["--repeats", "0"],
                ["--warmup", "-1"],
                ["--views", "A", "A"],
                ["--views", "D"],
                ["--methods", "hybrid", "hybrid"],
                ["--out", d],
            ):
                with self.subTest(argv=argv), self.assertRaises(SystemExit) as exc:
                    benchmark.parse_args(argv)
                self.assertEqual(exc.exception.code, 2)
            self.assertEqual(list(Path(d).iterdir()), [])

    def test_order_is_balanced_over_a_cycle(self):
        for n in range(1, len(benchmark.METHODS) + 1):
            selected = benchmark.METHODS[:n]
            orders = benchmark.schedule(selected)
            self.assertEqual(len(set(map(tuple, orders))), len(orders))
            for order in orders:
                self.assertCountEqual(order, selected)
            for position in zip(*orders):
                self.assertCountEqual(position, selected * (len(orders) // n))

    def test_quantiles_from_raw_samples(self):
        self.assertEqual(
            benchmark.stats([10, 0, 5]), {"p10": 1.0, "median": 5.0, "p90": 9.0}
        )

    def test_quality_takes_maximum_across_channels_before_averaging(self):
        rgb = np.array([[[0.01, 0, 0], [0, 0.005, 0.02], [0, 0, 0]]])
        row = benchmark.quality(rgb, np.zeros_like(rgb))
        self.assertEqual(row["pixels"], 3)
        self.assertEqual(row["pixels_over_tolerance"], 1)
        self.assertEqual(row["fraction_over_tolerance"], 1 / 3)
        self.assertAlmostEqual(row["mean_max_channel_error"], 0.01)
        self.assertAlmostEqual(row["max_channel_error"], 0.02)
        self.assertAlmostEqual(row["p95_max_channel_error"], 0.019)

    def test_quality_rejects_incomplete_or_nonfinite_images(self):
        rgb = np.zeros((1, 2, 3))
        for invalid in (rgb[0], rgb[:, :1], np.full_like(rgb, np.nan)):
            with self.assertRaises(ValueError):
                benchmark.quality(rgb, invalid)

    def test_empty_whole_split_and_blend_are_disjoint(self):
        mark = np.array([[0, 1, 2, 2], [3, 4, 5, 5]], dtype=np.int32)
        self.assertEqual(
            benchmark.describe_marks(mark, True),
            {
                "whole_or_empty": 2,
                "one_split": 2,
                "blend_2": 2,
                "blend_3": 1,
                "blend_4": 1,
            },
        )
        for token, hybrid in ((-2, True), (-1, False), (5, False), (6, True)):
            with self.assertRaises(RuntimeError):
                benchmark.describe_marks(np.array([token]), hybrid)

    def test_split_kernel_insertion_table(self):
        source = table()
        offsets, codes = [
            list(map(int, block.split(",")))
            for block in re.findall(r"\{([0-9,]+)\}", source)
        ]
        self.assertEqual(len(offsets), 10)
        self.assertEqual(offsets[-1], len(codes))
        for n in range(2, 9):
            group = codes[offsets[n] : offsets[n + 1]]
            self.assertEqual(len(group), n * (n - 1) * (n + 1) // 3)
            self.assertEqual(len(set(group)), len(group))
            for code in group:
                rev, slot, front, back = (
                    code >> 9,
                    (code >> 6) & 7,
                    (code >> 3) & 7,
                    code & 7,
                )
                self.assertIn(rev, (0, 1))
                self.assertTrue(0 <= front <= slot < back < n)

    def test_recorded_sources(self):
        root = Path(benchmark.__file__).parent
        for row in (root / "reports/frozen.sha256").read_text().splitlines():
            digest, name = row.split()
            self.assertEqual(
                hashlib.sha256((root / name).read_bytes()).hexdigest(), digest, name
            )


class TestScene(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.scene = Path(d.name) / "inputs/test.splat"
        self.data = b"sample"
        self.enterContext(
            patch.multiple(
                fetch_scene,
                BYTES=len(self.data),
                SHA256=hashlib.sha256(self.data).hexdigest(),
            )
        )
        self.network = self.enterContext(patch.object(fetch_scene, "urlopen"))

    def test_fetch_once_and_reuse(self):
        self.network.return_value = BytesIO(self.data)
        fetch_scene.fetch(self.scene)
        fetch_scene.fetch(self.scene)
        self.network.assert_called_once()
        self.assertEqual(self.scene.read_bytes(), self.data)

    def test_corrupt_existing_file_is_never_replaced(self):
        self.scene.parent.mkdir(parents=True)
        self.scene.write_bytes(b"broken")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            fetch_scene.fetch(self.scene)
        self.network.assert_not_called()
        self.assertEqual(self.scene.read_bytes(), b"broken")

    def test_reject_incomplete_wrong_or_oversized_download(self):
        for content in (b"short", b"broken", b"too large"):
            self.network.return_value = BytesIO(content)
            with self.assertRaises(ValueError):
                fetch_scene.fetch(self.scene)
            self.assertEqual(list(self.scene.parent.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
