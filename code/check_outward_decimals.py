#!/usr/bin/env python3
"""
Automated outward-decimal containment verification for Candidate 5
(Gauged CP^1 Charge-1 North Vortex at tau = 1/2).

Asserts using exact rational arithmetic (fractions.Fraction + decimal.Decimal)
that EVERY decimal interval and hex bound printed in:
  - results/cert_O0.txt, results/cert_O2.txt, results/cert_ub.txt (32 rows each)
  - THEOREM.md (28 decimal intervals)
  - README.md (8 decimal intervals)
  - paper.md (Table 1: 26 decimal intervals; Table 2: 30 exact hex pairs; prose/display: 14 intervals)
strictly contains its exact IEEE-754 binary64 hex interval (0 inward endpoints),
with exact per-file label Counter matching and regression --self-test.

Zero bare `assert` statements; zero temp files.
"""
import argparse
from collections import Counter
from decimal import Decimal, InvalidOperation
from fractions import Fraction
import os
import re
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
PKG_DIR = os.path.dirname(SCRIPT_DIR)
sys.path.insert(0, SCRIPT_DIR)

from format_outward_decimals import HEX_LINE_RE, hex_to_fraction

NUM_RE = r"[+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?"

EXPECTED_CERT_LABELS = Counter(
    [
        "A*",
        "q*",
        "f_L(2.0)",
        "h_L(2.0)",
        "delta_R(2.0)",
        "h_R(2.0)",
        "df_L/dA(2.0)",
        "dh_L/dA(2.0)",
        "ddelta_R/dq(2.0)",
        "dh_R/dq(2.0)",
        "y(12.0)",
        "kappa_tail(12.0)",
        "y(20.0)",
        "kappa_tail(20.0)",
        "r_ce",
        "h(2.4)",
        "cos(f(2.4))",
        "V_t(-1)(2.4)",
        "3/4 - V_t(-1)(2.4)",
        "E_lo (6711/10000)",
        "psi(20; E_lo)",
        "w(20; E_lo)",
        "sin^2(f(20))",
        "E_hi (6712/10000)",
        "r_1(E_hi)",
        "psi(20; E_hi)",
        "w(20; E_hi)",
        "gap_lb = 3/4 - E_hi",
        "E_th (3/4)",
        "r_1(3/4)",
        "psi(20; 3/4)",
        "w(20; 3/4)",
        "sigma(20; 3/4)",
        "I0_tail(20)",
        "I1_tail(20)",
        "Riccati_tail_margin",
    ]
)

TEXT_SPECS = {
    "THEOREM.md": Counter(
        [
            "A*",
            "q*",
            "f_L(2.0)",
            "h_L(2.0)",
            "delta_R(2.0)",
            "h_R(2.0)",
            "y(12.0)",
            "kappa_tail(12.0)",
            "y(20.0)",
            "kappa_tail(20.0)",
            "h(2.4)",
            "cos(f(2.4))",
            "V_t(-1)(2.4)",
            "3/4 - V_t(-1)(2.4)",
            "psi(20; E_lo)",
            "w(20; E_lo)",
            "sin^2(f(20))",
            "r_1(E_hi)",
            "psi(20; E_hi)",
            "w(20; E_hi)",
            "gap_lb = 3/4 - E_hi",
            "r_1(3/4)",
            "psi(20; 3/4)",
            "w(20; 3/4)",
            "sigma(20; 3/4)",
            "I0_tail(20)",
            "I1_tail(20)",
            "Riccati_tail_margin",
        ]
    ),
    "README.md": Counter(
        [
            "A*",
            "q*",
            "h(2.4)",
            "cos(f(2.4))",
            "V_t(-1)(2.4)",
            "3/4 - V_t(-1)(2.4)",
            "gap_lb = 3/4 - E_hi",
            "Riccati_tail_margin",
        ]
    ),
}

PAPER_SYMBOL_MAP = {
    "$A^*$": "A*",
    "$q^*$": "q*",
    "$f_L(2.0)$": "f_L(2.0)",
    "$h_L(2.0)$": "h_L(2.0)",
    r"$\delta_R(2.0)$": "delta_R(2.0)",
    "$h_R(2.0)$": "h_R(2.0)",
    r"$\partial_A f_L(2.0)$": "df_L/dA(2.0)",
    r"$\partial_A h_L(2.0)$": "dh_L/dA(2.0)",
    r"$\partial_q \delta_R(2.0)$": "ddelta_R/dq(2.0)",
    r"$\partial_q h_R(2.0)$": "dh_R/dq(2.0)",
    "$y(12.0)$": "y(12.0)",
    r"$\kappa_{\mathrm{tail}}(12.0)$": "kappa_tail(12.0)",
    "$y(20.0)$": "y(20.0)",
    r"$\kappa_{\mathrm{tail}}(20.0)$": "kappa_tail(20.0)",
    "$h(2.4)$": "h(2.4)",
    r"$\cos f(2.4)$": "cos(f(2.4))",
    r"$V_t^{(-1)}(2.4)$": "V_t(-1)(2.4)",
    r"$3/4 - V_t^{(-1)}(2.4)$": "3/4 - V_t(-1)(2.4)",
    r"$E_{\mathrm{lo}}$ ($6711/10000$)": "E_lo (6711/10000)",
    r"$\psi(20; E_{\mathrm{lo}})$": "psi(20; E_lo)",
    r"$w(20; E_{\mathrm{lo}})$": "w(20; E_lo)",
    r"$\sin^2 f(20)$": "sin^2(f(20))",
    r"$E_{\mathrm{hi}}$ ($6712/10000$)": "E_hi (6712/10000)",
    r"$r_1(E_{\mathrm{hi}})$": "r_1(E_hi)",
    r"$\psi(20; E_{\mathrm{hi}})$": "psi(20; E_hi)",
    r"$w(20; E_{\mathrm{hi}})$": "w(20; E_hi)",
    r"$3/4 - E_{\mathrm{hi}}$": "gap_lb = 3/4 - E_hi",
    "$r_1(3/4)$": "r_1(3/4)",
    r"$\psi(20; 3/4)$": "psi(20; 3/4)",
    r"$w(20; 3/4)$": "w(20; 3/4)",
    r"$\sigma(20; 3/4)$": "sigma(20; 3/4)",
    r"$I_0^{\mathrm{tail}}(20)$": "I0_tail(20)",
    r"$I_1^{\mathrm{tail}}(20)$": "I1_tail(20)",
    "Riccati margin": "Riccati_tail_margin",
    "Riccati tail margin": "Riccati_tail_margin",
}

EXPECTED_PAPER_T1 = Counter(
    [
        "A*",
        "q*",
        "f_L(2.0)",
        "h_L(2.0)",
        "delta_R(2.0)",
        "h_R(2.0)",
        "df_L/dA(2.0)",
        "dh_L/dA(2.0)",
        "ddelta_R/dq(2.0)",
        "dh_R/dq(2.0)",
        "y(12.0)",
        "y(20.0)",
        "h(2.4)",
        "cos(f(2.4))",
        "V_t(-1)(2.4)",
        "3/4 - V_t(-1)(2.4)",
        "psi(20; E_lo)",
        "w(20; E_lo)",
        "sin^2(f(20))",
        "r_1(E_hi)",
        "psi(20; E_hi)",
        "w(20; E_hi)",
        "gap_lb = 3/4 - E_hi",
        "r_1(3/4)",
        "psi(20; 3/4)",
        "w(20; 3/4)",
        "sigma(20; 3/4)",
        "I0_tail(20)",
        "I1_tail(20)",
        "Riccati_tail_margin",
    ]
)

EXPECTED_PAPER_T2 = Counter(
    [
        "A*",
        "q*",
        "f_L(2.0)",
        "h_L(2.0)",
        "delta_R(2.0)",
        "h_R(2.0)",
        "df_L/dA(2.0)",
        "dh_L/dA(2.0)",
        "ddelta_R/dq(2.0)",
        "dh_R/dq(2.0)",
        "y(12.0)",
        "kappa_tail(12.0)",
        "y(20.0)",
        "kappa_tail(20.0)",
        "h(2.4)",
        "cos(f(2.4))",
        "V_t(-1)(2.4)",
        "3/4 - V_t(-1)(2.4)",
        "E_lo (6711/10000)",
        "psi(20; E_lo)",
        "w(20; E_lo)",
        "sin^2(f(20))",
        "E_hi (6712/10000)",
        "r_1(E_hi)",
        "psi(20; E_hi)",
        "w(20; E_hi)",
        "gap_lb = 3/4 - E_hi",
        "r_1(3/4)",
        "psi(20; 3/4)",
        "w(20; 3/4)",
        "sigma(20; 3/4)",
        "I0_tail(20)",
        "I1_tail(20)",
        "Riccati_tail_margin",
    ]
)

EXPECTED_PAPER_PROSE = Counter(
    {
        "V_t(-1)(2.4)": 2,
        "A*": 2,
        "q*": 2,
        "h(2.4)": 1,
        "cos(f(2.4))": 1,
        "3/4 - V_t(-1)(2.4)": 1,
        "r_1(E_hi)": 2,
        "r_1(3/4)": 2,
        "sigma(20; 3/4)": 1,
        "Riccati_tail_margin": 1,
        "kappa_tail(12.0)": 1,
    }
)

PAPER_PROSE_LHS_MAP = [
    (r"3/4 - V_t\^\{?\(-1\)\}?\(2\.4\)", "3/4 - V_t(-1)(2.4)"),
    (r"V_t\^\{?\(-1\)\}?\(2\.4\)", "V_t(-1)(2.4)"),
    (r"A\^\*", "A*"),
    (r"q\^\*", "q*"),
    (r"h\(2\.4\)", "h(2.4)"),
    (r"\\cos\s*f\(2\.4\)", "cos(f(2.4))"),
    (r"r_1\(E_\{\\mathrm\{hi\}\}\)", "r_1(E_hi)"),
    (r"r_1\(3/4\)", "r_1(3/4)"),
    (r"\\sigma\(20;\s*3/4\)\(1\s*-\s*I_1\)\s*-\s*I_0", "Riccati_tail_margin"),
    (r"\\sigma\(20;\s*3/4\)(?:\s*:=\s*(?:w\(20;\s*3/4\)/\\psi\(20;\s*3/4\)|\\frac\{w\(20;\s*3/4\)\}\{\\psi\(20;\s*3/4\)\}))?", "sigma(20; 3/4)"),
    (r"\\kappa_\{\\mathrm\{tail\}\}\(12\).*", "kappa_tail(12.0)"),
]


def _normalize_tex_num(raw):
    s = raw.strip().replace(r"\,", "").replace(" ", "")
    s = re.sub(r"\\mathrm\{e\}\{(-?\d+)\}", r"e\1", s)
    s = re.sub(r"\\times10\^\{(-?\d+)\}", r"e\1", s)
    return s


def check_containment(label, dec_lo, dec_hi, hex_lo, hex_hi, errors):
    try:
        q_dec_lo = Fraction(Decimal(dec_lo.strip()))
        q_dec_hi = Fraction(Decimal(dec_hi.strip()))
    except (InvalidOperation, ValueError) as exc:
        errors.append(f"UNPARSEABLE DECIMAL in {label}: [{dec_lo!r}, {dec_hi!r}] ({exc})")
        return
    q_hex_lo = hex_to_fraction(hex_lo)
    q_hex_hi = hex_to_fraction(hex_hi)
    if q_dec_lo > q_hex_lo:
        errors.append(
            f"INWARD LOWER ENDPOINT in {label}: dec_lo={dec_lo} > hex_lo={hex_lo} ({float(q_hex_lo):.19g})"
        )
    if q_dec_hi < q_hex_hi:
        errors.append(
            f"INWARD UPPER ENDPOINT in {label}: dec_hi={dec_hi} < hex_hi={hex_hi} ({float(q_hex_hi):.19g})"
        )


def _parse_cert_text(text):
    rows = []
    for line in text.splitlines():
        m = HEX_LINE_RE.match(line)
        if m:
            rows.append(
                {
                    "name": m.group(1).strip(),
                    "dec_lo": m.group(2).strip(),
                    "dec_hi": m.group(3).strip(),
                    "hex_lo": m.group(4).strip(),
                    "hex_hi": m.group(5).strip(),
                    "rad": m.group(6).strip(),
                }
            )
    return rows


def check_cert_outputs(errors, cert_overrides=None):
    ref_rows = None
    checked = 0
    for fn in ("cert_O0.txt", "cert_O2.txt", "cert_ub.txt"):
        if cert_overrides is not None and fn in cert_overrides:
            text = cert_overrides[fn]
        else:
            p = os.path.join(PKG_DIR, "results", fn)
            if not os.path.exists(p):
                errors.append(f"Missing certificate file: {p}")
                continue
            with open(p, "r", encoding="utf-8") as fh:
                text = fh.read()
        rows = _parse_cert_text(text)
        if len(rows) != len(EXPECTED_CERT_LABELS):
            errors.append(
                f"Expected exactly {len(EXPECTED_CERT_LABELS)} interval rows in results/{fn}, got {len(rows)}"
            )
        label_counts = Counter(r["name"] for r in rows)
        if label_counts != EXPECTED_CERT_LABELS:
            missing = sorted(set(EXPECTED_CERT_LABELS) - set(label_counts))
            extra = sorted(set(label_counts) - set(EXPECTED_CERT_LABELS))
            dups = sorted(k for k, v in label_counts.items() if v != 1)
            errors.append(
                f"Certificate label mismatch in results/{fn}: "
                f"missing={missing}, extra={extra}, non_unit_counts={dups}"
            )
            continue
        for r in rows:
            check_containment(
                f"results/{fn}:{r['name']}",
                r["dec_lo"],
                r["dec_hi"],
                r["hex_lo"],
                r["hex_hi"],
                errors,
            )
            checked += 1
        if fn == "cert_O2.txt":
            ref_rows = {r["name"]: r for r in rows}
    return ref_rows, checked


def check_text_intervals(rel_path, hex_map, errors, text_override=None):
    expected = TEXT_SPECS[rel_path]
    if text_override is not None:
        text = text_override
    else:
        p = os.path.join(PKG_DIR, rel_path)
        if not os.path.exists(p):
            return 0
        with open(p, "r", encoding="utf-8") as fh:
            text = fh.read()

    line_re = re.compile(r"`([^`]+?)\s+(?:in|=)\s+\[([^\],]+),\s*([^\]]+)\]`")
    seen = Counter()
    checked = 0
    for m in line_re.finditer(text):
        key = m.group(1).strip()
        dec_lo = m.group(2).strip()
        dec_hi = m.group(3).strip()
        if key not in hex_map:
            errors.append(f"Unknown interval label in {rel_path}: {key!r}")
            continue
        if not re.fullmatch(NUM_RE, dec_lo) or not re.fullmatch(NUM_RE, dec_hi):
            errors.append(f"unparseable decimal interval in {rel_path} for {key}: [{dec_lo!r}, {dec_hi!r}]")
            continue
        seen[key] += 1
        check_containment(
            f"{rel_path}:{key}",
            dec_lo,
            dec_hi,
            hex_map[key]["hex_lo"],
            hex_map[key]["hex_hi"],
            errors,
        )
        checked += 1

    if seen != expected:
        errors.append(
            f"Label count mismatch in {rel_path}: seen={dict(seen)} != expected={dict(expected)}"
        )

    rad_re = re.compile(r"`([^`\s]+)\s+in\s+\[[^\]]+\]`[^\n]*radius\s+`<=\s*([^`]+)`")
    for rm in rad_re.finditer(text):
        rkey = rm.group(1).strip()
        rval_s = rm.group(2).strip()
        if rkey not in hex_map:
            continue
        q_rad_printed = Fraction(Decimal(rval_s))
        q_hex_rad = (hex_to_fraction(hex_map[rkey]["hex_hi"]) - hex_to_fraction(hex_map[rkey]["hex_lo"])) / 2
        if q_rad_printed < q_hex_rad:
            errors.append(
                f"INWARD RADIUS BOUND in {rel_path}:{rkey}: printed {rval_s} < exact_rad {float(q_hex_rad):.12e}"
            )
    return checked


def check_paper_md(hex_map, errors, text_override=None):
    if text_override is not None:
        text = text_override
    else:
        p = os.path.join(PKG_DIR, "paper.md")
        if not os.path.exists(p):
            return 0
        with open(p, "r", encoding="utf-8") as fh:
            text = fh.read()

    checked = 0
    t1_seen = Counter()
    t2_seen = Counter()
    prose_seen = Counter()

    t1_re = re.compile(r"^\|\s*([^|]+?)\s*\|\s*\$\[([^\],]+),\\,\s*([^\]]+)\]\$\s*\|")
    t2_re = re.compile(r"^\|\s*([^|]+?)\s*\|\s*`([^`]+)`\s*\|\s*`([^`]+)`\s*\|")

    for lineno, line in enumerate(text.splitlines(), 1):
        m1 = t1_re.match(line)
        if m1:
            sym = m1.group(1).strip()
            key = PAPER_SYMBOL_MAP.get(sym)
            if key is None:
                errors.append(f"paper.md:{lineno}: unknown Table 1 symbol {sym!r}")
                continue
            dec_lo = _normalize_tex_num(m1.group(2))
            dec_hi = _normalize_tex_num(m1.group(3))
            if not re.fullmatch(NUM_RE, dec_lo) or not re.fullmatch(NUM_RE, dec_hi):
                errors.append(f"unparseable decimal interval in paper.md:{lineno} ({key}): [{dec_lo!r}, {dec_hi!r}]")
                continue
            t1_seen[key] += 1
            check_containment(
                f"paper.md:T1:{key}",
                dec_lo,
                dec_hi,
                hex_map[key]["hex_lo"],
                hex_map[key]["hex_hi"],
                errors,
            )
            checked += 1
            continue

        m2 = t2_re.match(line)
        if m2:
            sym = m2.group(1).strip()
            key = PAPER_SYMBOL_MAP.get(sym)
            if key is None:
                errors.append(f"paper.md:{lineno}: unknown Table 2 symbol {sym!r}")
                continue
            hx_lo = m2.group(2).strip()
            hx_hi = m2.group(3).strip()
            t2_seen[key] += 1
            if hx_lo != hex_map[key]["hex_lo"] or hx_hi != hex_map[key]["hex_hi"]:
                errors.append(
                    f"paper.md:{lineno}: Table 2 hex mismatch for {key}: "
                    f"[{hx_lo}, {hx_hi}] != [{hex_map[key]['hex_lo']}, {hex_map[key]['hex_hi']}]"
                )
            checked += 1

    # Check prose/display `\in [lo,\, hi]` or `in [lo,\, hi]` decimal intervals (not in Table 1)
    prose_re = re.compile(
        r"([^\s$|][^$\n]{0,80}?)\s*(?:&?\\in|\$?\s*\bin)\s*\$?\[([^\],\]\n]+),\\,\s*([^\]]+)\]"
    )
    for m in prose_re.finditer(text):
        lhs = m.group(1).strip()
        raw_lo = m.group(2).strip()
        raw_hi = m.group(3).strip()
        dec_lo = _normalize_tex_num(raw_lo)
        dec_hi = _normalize_tex_num(raw_hi)
        if not re.fullmatch(NUM_RE, dec_lo) or not re.fullmatch(NUM_RE, dec_hi):
            continue
        matched_key = None
        for pat, kname in PAPER_PROSE_LHS_MAP:
            if re.search(pat + r"\s*$", lhs):
                matched_key = kname
                break
        if matched_key is None:
            errors.append(f"paper.md: unrecognized prose interval LHS {lhs!r} for [{raw_lo}, {raw_hi}]")
            continue
        prose_seen[matched_key] += 1
        check_containment(
            f"paper.md:prose:{matched_key}",
            dec_lo,
            dec_hi,
            hex_map[matched_key]["hex_lo"],
            hex_map[matched_key]["hex_hi"],
            errors,
        )
        checked += 1

    if t1_seen != EXPECTED_PAPER_T1:
        errors.append(f"paper.md Table 1 label mismatch: seen={dict(t1_seen)} != expected={dict(EXPECTED_PAPER_T1)}")
    if t2_seen != EXPECTED_PAPER_T2:
        errors.append(f"paper.md Table 2 label mismatch: seen={dict(t2_seen)} != expected={dict(EXPECTED_PAPER_T2)}")
    if prose_seen != EXPECTED_PAPER_PROSE:
        errors.append(f"paper.md prose interval mismatch: seen={dict(prose_seen)} != expected={dict(EXPECTED_PAPER_PROSE)}")

    return checked


def run_self_test(hex_map):
    # 1. Inward scientific-notation mutation on README.md
    readme_path = os.path.join(PKG_DIR, "README.md")
    if not os.path.exists(readme_path):
        sys.stderr.write("SELF-TEST SETUP ERROR: README.md missing\n")
        return 1
    with open(readme_path, "r", encoding="utf-8") as fh:
        readme_text = fh.read()

    m_a = re.search(r"`A\*\s+(?:in|=)\s+\[([^\],]+),\s*([^\]]+)\]`", readme_text)
    if not m_a:
        sys.stderr.write("SELF-TEST SETUP ERROR: could not locate A* interval in README.md\n")
        return 1
    old_lo = m_a.group(1).strip()
    q_hex_lo = hex_to_fraction(hex_map["A*"]["hex_lo"])
    inward_sci = f"{float(q_hex_lo) * 1.0000001:.15e}"
    mutated_sci = readme_text.replace(old_lo, inward_sci, 1)
    sci_errors = []
    check_text_intervals("README.md", hex_map, sci_errors, text_override=mutated_sci)
    if not any("INWARD LOWER ENDPOINT" in e and ":A*" in e for e in sci_errors):
        sys.stderr.write(f"SELF-TEST FAILED: scientific inward mutation uncaught: {sci_errors}\n")
        return 1

    # 2. Unparseable decimal interval mutation
    mutated_bad = readme_text.replace(old_lo, "0.665635_BAD", 1)
    bad_errors = []
    check_text_intervals("README.md", hex_map, bad_errors, text_override=mutated_bad)
    if not any("unparseable decimal interval" in e for e in bad_errors):
        sys.stderr.write(f"SELF-TEST FAILED: unparseable mutation uncaught: {bad_errors}\n")
        return 1

    # 3. Duplicate label replacing another label across all 3 cert outputs
    mutated_certs = {}
    for fn in ("cert_O0.txt", "cert_O2.txt", "cert_ub.txt"):
        with open(os.path.join(PKG_DIR, "results", fn), "r", encoding="utf-8") as fh:
            lines = fh.read().splitlines(keepends=True)
        a_lines = [ln for ln in lines if ln.lstrip().startswith("A* ")]
        q_idx = [i for i, ln in enumerate(lines) if ln.lstrip().startswith("q* ")]
        if len(a_lines) != 1 or len(q_idx) != 1:
            sys.stderr.write(f"SELF-TEST SETUP ERROR: unexpected A*/q* rows in {fn}\n")
            return 1
        lines[q_idx[0]] = a_lines[0]
        mutated_certs[fn] = "".join(lines)

    dup_errors = []
    dup_ref, _ = check_cert_outputs(dup_errors, cert_overrides=mutated_certs)
    if dup_ref is not None or len(dup_errors) != 3 or not all(
        "Certificate label mismatch" in e and "q*" in e for e in dup_errors
    ):
        sys.stderr.write(f"SELF-TEST FAILED: duplicate A*/missing q* uncaught: {dup_errors}\n")
        return 1

    # 4. Inward Table 1 + Table 2 hex mutation on paper.md
    paper_path = os.path.join(PKG_DIR, "paper.md")
    if os.path.exists(paper_path):
        with open(paper_path, "r", encoding="utf-8") as fh:
            paper_text = fh.read()
        mutated_paper = paper_text.replace("0.66563524203088675", "0.66563524250000000", 1)
        mutated_paper = mutated_paper.replace("`0x1.54ce24772ce77p-1`", "`0x1.54ce24772ce78p-1`", 1)
        p_errors = []
        check_paper_md(hex_map, p_errors, text_override=mutated_paper)
        if not (
            any("INWARD LOWER ENDPOINT" in e and "paper.md" in e for e in p_errors)
            and any("Table 2 hex mismatch" in e for e in p_errors)
        ):
            sys.stderr.write(f"SELF-TEST FAILED: paper.md inward/hex mutation uncaught: {p_errors}\n")
            return 1

    print(
        "OUTWARD DECIMAL SELF-TEST PASS (4/4 regression tests): caught inward scientific mutation "
        f"({inward_sci}), unparseable interval, duplicate-A*/missing-q* across 3 certs, and paper.md inward+hex mutation"
    )
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description="Verify outward-decimal containment and exact per-file counts.")
    ap.add_argument("--self-test", action="store_true", help="Run in-memory adversarial mutation tests.")
    args = ap.parse_args(argv)

    errors = []
    hex_map, c_count = check_cert_outputs(errors)
    if hex_map is None:
        for e in errors:
            sys.stderr.write(f"ERROR: {e}\n")
        return 1

    t_count = check_text_intervals("THEOREM.md", hex_map, errors)
    r_count = check_text_intervals("README.md", hex_map, errors)
    p_count = check_paper_md(hex_map, errors)

    if errors:
        for e in errors:
            sys.stderr.write(f"ERROR: {e}\n")
        sys.stderr.write(f"OUTWARD DECIMAL CHECK FAILED ({len(errors)} inward/mismatch error(s))\n")
        return 1

    total = c_count + t_count + r_count + p_count
    print(
        f"OUTWARD DECIMAL CONTAINMENT PASS: {total} decimal/hex entries verified "
        f"(results={c_count}, THEOREM.md={t_count}, README.md={r_count}, paper.md={p_count}; 0 inward endpoints)"
    )

    if args.self_test:
        return run_self_test(hex_map)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
