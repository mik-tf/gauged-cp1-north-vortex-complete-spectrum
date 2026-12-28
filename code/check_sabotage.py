#!/usr/bin/env python3
"""
Targeted Paired Control + Sabotage Bitmask Verifier (MT-424 Gate) for Candidate 5.

Parses results/sabotage_O2.txt and verifies with explicit Python `assert` statements
that all 7 paired tests show CTRL=PASS, SAB=REJECTED, and the exact single-target
7-bit failure mask ('0' = failed bit, '1' = passed bit):
  Test 1 (Origin majorant)    : 0111111
  Test 2 (Tail contraction)   : 1011111
  Test 3 (Krawczyk box)       : 1101111
  Test 4 (Counterexample 2.4) : 1110111
  Test 5 (Sturm E_lo)         : 1111011
  Test 6 (Sturm E_hi)         : 1111101
  Test 7 (Riccati tail E=3/4) : 1111110
"""
import os
import re
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
PKG_DIR = os.path.dirname(SCRIPT_DIR)
SAB_PATH = os.path.join(PKG_DIR, "results", "sabotage_O2.txt")

EXPECTED_MASKS = {
    1: "0111111",
    2: "1011111",
    3: "1101111",
    4: "1110111",
    5: "1111011",
    6: "1111101",
    7: "1111110",
}

LINE_RE = re.compile(
    r"^\s+Test\s+(\d+)\s+\((.+?)\):\s+CTRL=(PASS|FAIL)\s+SAB=(REJECTED|ACCEPTED|PASS)\s+mask=([01]{7})\s+\(OK\)$"
)


def main():
    assert os.path.exists(SAB_PATH), f"Missing sabotage output: {SAB_PATH}"
    with open(SAB_PATH, "r", encoding="utf-8") as fh:
        text = fh.read()

    seen = {}
    for line in text.splitlines():
        m = LINE_RE.match(line)
        if m:
            idx = int(m.group(1))
            ctrl = m.group(3)
            sab = m.group(4)
            mask = m.group(5)
            assert ctrl == "PASS", f"Test {idx} control did not pass: {ctrl}"
            assert sab == "REJECTED", f"Test {idx} mutant was not rejected: {sab}"
            assert idx in EXPECTED_MASKS, f"Unexpected test index {idx}"
            assert mask == EXPECTED_MASKS[idx], (
                f"Test {idx} bitmask mismatch: got {mask}, expected {EXPECTED_MASKS[idx]}"
            )
            seen[idx] = mask

    assert set(seen.keys()) == set(EXPECTED_MASKS.keys()), (
        f"Missing sabotage test(s): expected {sorted(EXPECTED_MASKS)}, got {sorted(seen)}"
    )
    assert "SABOTAGE SUMMARY: 7/7 PAIRED TESTS PASSED" in text, "Missing 7/7 summary line"
    print("MT-424 SABOTAGE BITMASK ASSERTIONS PASSED (7/7 single-target masks verified)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
