"""Run the standalone checks and, when supplied, compare the manuscript table."""
from pathlib import Path
import re
import sys

if sys.version_info < (3, 10):
    raise SystemExit("Python 3.10 or newer is required")
sys.dont_write_bytecode = True

import arithmetic
import certificates
import marks
import paths
from trees import require


def compare_table(rows, source):
    pattern = re.compile(
        r"\\texttt\{([()]+)\}&(\d+)&(\d+)&\$\((\d+),(\d+)\)\$"
        r"&\$([,\d]+)\$&\$([,\d]+)\$\\\\")
    article = {}
    for line in source.read_text(encoding="utf-8").splitlines():
        match = pattern.fullmatch("".join(line.split()))
        if match:
            name, degree, lead, i, j, left, right = match.groups()
            require(name not in article, f"duplicate certificate {name}")
            article[name] = (int(degree), int(lead), (int(i), int(j)),
                             list(map(int, left.split(","))), list(map(int, right.split(","))))
    require(article == rows, f"article certificate table differs: {article}")
    print("Article table: every printed entry agrees with the recomputation")


def main():
    rows = certificates.verify()
    source = Path(__file__).resolve().parent.parent / "sections" / "03_homogeneous_factors.tex"
    if source.is_file():
        compare_table(rows, source)
    else:
        print("Standalone mode: embedded reference rows checked, no article supplied")
    paths.verify()
    marks.verify()
    arithmetic.verify()
    print("All checks passed.")


if __name__ == "__main__":
    main()
