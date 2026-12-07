import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class MarkdownHeaderTests(unittest.TestCase):
    def test_separator_is_added_on_insert_and_replace(self):
        tool = Path(__file__).resolve().parents[1] / "licenseheaders.py"
        heading = "# Heading\n\nThe body stays unchanged.\n"
        notice = "Copyright (C) 2026 Example\nSPDX-License-Identifier: MIT\n"
        header = f"<!--\n{notice}-->\n"
        comment = "<!-- An unrelated comment -->\n"
        inputs = {
            "new.md": heading,
            "leading-blank.md": "\n" + heading,
            "existing.md": header + heading,
            "already-separated.md": header + "\n" + heading,
            "extra-blank.md": header + "\n\n" + heading,
            "unrelated-comment.md": comment + heading,
        }
        expected = {
            **dict.fromkeys(inputs, header + "\n" + heading),
            "extra-blank.md": header + "\n\n" + heading,
            "unrelated-comment.md": header + "\n" + comment + heading,
        }

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            template = root / "notice.tmpl"
            template.write_text(notice, encoding="utf8")
            for filename, content in inputs.items():
                (root / filename).write_text(content, encoding="utf8")

            for run in range(2):
                subprocess.run([sys.executable, str(tool), "--dir", directory, "--tmpl", str(template)], check=True)
                for filename, content in expected.items():
                    with self.subTest(filename=filename, run=run):
                        self.assertEqual((root / filename).read_text(encoding="utf8"), content)
