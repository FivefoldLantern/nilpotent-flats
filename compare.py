"""Compare the complete count tables emitted by the two C++ programs."""
from pathlib import Path
import re
import sys


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    text = Path(path).read_text(encoding="utf-8-sig").replace("\r", "")
    check(text.strip().endswith("PASS: no common lift"), "incomplete run")
    check("Admissible matrices in block coordinates: 214200\n" in text, "local table")
    # The two bit encodings give the same Jordan types different numeric IDs.
    counts = [list(map(int, s.split())) for s in
              re.findall(r"^Through anchor \d+, cumulative projections: ([\d ]+)$", text, re.M)]
    check(len(counts) == 3 and all(len(x) == 9 for x in counts), "anchor count")
    rows = {}
    for line in re.findall(r"^d=.*$", text, re.M):
        m = re.fullmatch(r"d=(\d+) u=(\d+) tuples=(\d+) zero-only=(\d+) full=(\d+)", line)
        check(m is not None, "bad data line")
        d, u, n, z, a = map(int, m.groups())
        check((d, u) not in rows and n >= z >= a, "repeated or inconsistent entry")
        rows[d, u] = (n, z, a)
    check(set(rows) == {(d, u) for d in range(4, 9) for u in range(4)}, "index set")
    return counts, rows


def main(first, second):
    counts, rows = read(first)
    check((counts, rows) == read(second), "runs disagree")
    expected = [[6667, 336, 4, 0, 0], [11343, 424, 4, 0, 0], [20210, 1488, 24, 0, 0]]
    prev = [0] * 9
    for current, delta in zip(counts, expected):
        check([x-y for x, y in zip(current, prev)][4:] == delta, "Section 4")
        prev = current
    table = {(4, 2): (488, 40), (4, 3): (96, 84), (5, 0): (148, 0),
             (5, 1): (48, 0), (5, 2): (96, 48), (5, 3): (388, 388),
             (6, 0): (32, 0), (6, 2): (32, 32)}
    for key, entry in rows.items():
        check(entry == table.get(key, (0, 0)) + (0,), "Section 5")
    print("Agreement on 27 cumulative counts and 20 triples.")
    print("Totals:", *map(sum, zip(*rows.values())))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("Usage: python compare.py search.txt crosscheck.txt")
    main(*sys.argv[1:])
