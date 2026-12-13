#!/usr/bin/env python3
"""Require a fresh kernel dependency report for every named theorem."""
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Run without -O; assertions implement the checks.")
root = Path(__file__).resolve().parents[1] / "lean"
sources = sorted((root / "SquareSQ").glob("*.lean"))
assert len(sources) == 8
proofs = set()
for p in sources:
    text = p.read_text()
    forbidden = r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|opaque|set_option)\b"
    assert not re.search(forbidden, text), p
    stack = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            stack.extend(line.split()[1].split("."))
        if line.startswith("end "):
            suffix = line.split()[1].split(".")
            assert stack[-len(suffix):] == suffix
            del stack[-len(suffix):]
        m = re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) ([.\w]+)", line)
        if m:
            name = ".".join(stack + [m.group(1)])
            assert name not in proofs
            proofs.add(name)
    assert not stack
assert len(proofs) == 102
driver = (root / "SquareSQ.lean").read_text()
assert set(re.findall(r"^#print axioms (\S+)$", driver, re.M)) == proofs
assert not re.search(forbidden, driver)
seen = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    hit = re.fullmatch(r"'([.\w]+)' depends on axioms: \[([^\]]*)\]", line)
    if hit:
        name, deps = hit.groups()
        actual = {x.strip() for x in deps.split(",") if x.strip()}
    else:
        hit = re.fullmatch(r"'([.\w]+)' does not depend on any axioms", line)
        assert hit, line
        name, actual = hit.group(1), set()
    assert name not in seen
    assert actual <= {"propext", "Classical.choice", "Quot.sound"}, (name, actual)
    seen[name] = actual
assert set(seen) == proofs, sorted(proofs ^ set(seen))
for name in ('SquareSQ.label_injective', 'SquareSQ.symmetric', 'SquareSQ.separated', 'SquareSQ.uniform_SQ', 'SquareSQ.coupled_radius', 'SquareSQ.exact_recovery', 'SquareSQ.stream_length', 'SquareSQ.run_correct', 'SquareSQ.store_card', 'SquareSQ.one_pass', 'SquareSQ.sample_bound', 'SquareSQ.bit_bound', 'SquareSQ.separation', 'SquareSQ.violates_coupled', 'SquareSQ.upper_neighborhood'):
    print(name, sorted(seen[name]))
print(f"{len(seen)} theorems checked; only standard axioms.")
