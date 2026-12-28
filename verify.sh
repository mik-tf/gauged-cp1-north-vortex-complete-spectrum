#!/usr/bin/env bash
set -euo pipefail

PKG_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$PKG_DIR"

export PATH="$HOME/.elan/bin:$PATH"

CC="${CC:-gcc}"
PYTHON="${PYTHON:-python3}"
CFLAGS_BASE="-std=c99 -pedantic-errors -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -frounding-math -mno-fma -mno-80387 -fno-builtin -fno-math-errno -fno-trapping-math"

grep_must_not_match() {
  local msg="$1"; shift
  local rc=0
  grep "$@" && rc=0 || rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "ERROR: $msg" >&2
    return 1
  elif [ "$rc" -ne 1 ]; then
    echo "ERROR: grep failed with status $rc while checking: $msg" >&2
    return 1
  fi
}

echo "=== [1/7] Hygiene & dash check ==="
grep_must_not_match "em/en dash found in package files" \
  -rnIP '[\x{2013}\x{2014}]' "$PKG_DIR" --exclude-dir=.lake --exclude-dir=build_verify
shopt -s nullglob
pdf_files=("$PKG_DIR"/*.pdf "$PKG_DIR"/intro/*.pdf)
shopt -u nullglob
if [ "${#pdf_files[@]}" -gt 0 ]; then
  if ! command -v pdftotext >/dev/null 2>&1; then
    echo "ERROR: pdftotext is required when PDFs are present" >&2
    exit 1
  fi
  for pdf in "${pdf_files[@]}"; do
    if ! pdf_txt="$(pdftotext "$pdf" -)"; then
      echo "ERROR: pdftotext failed on $pdf" >&2
      exit 1
    fi
    txt_rc=0
    printf '%s' "$pdf_txt" | grep -qP '[\x{2013}\x{2014}]' && txt_rc=0 || txt_rc=$?
    if [ "$txt_rc" -eq 0 ]; then
      echo "ERROR: em/en dash found in extracted text of $pdf" >&2
      exit 1
    elif [ "$txt_rc" -ne 1 ]; then
      echo "ERROR: grep failed with status $txt_rc checking $pdf" >&2
      exit 1
    fi
  done
fi
echo "HYGIENE: zero em/en dashes"

echo "=== [2/7] Build zero-libm C99 certifiers (-O0, -O2, UBSan+ASan) ==="
$CC $CFLAGS_BASE -O0 -o code/cert_O0 code/cert_cp1_vortex.c
$CC $CFLAGS_BASE -O2 -o code/cert_O2 code/cert_cp1_vortex.c
$CC $CFLAGS_BASE -O1 -fsanitize=undefined,address -fno-sanitize-recover=all -o code/cert_ub code/cert_cp1_vortex.c

count_matches() {
  local pat="$1"
  local input="$2"
  local out=""
  local rc=0
  out=$(printf '%s\n' "$input" | grep -cE "$pat") && rc=0 || rc=$?
  if [ "$rc" -ne 0 ] && [ "$rc" -ne 1 ]; then
    echo "ERROR: grep -cE failed with status $rc for pattern: $pat" >&2
    return 1
  fi
  printf '%s' "$out"
}

echo "=== [3/7] Binary disassembly, symbol, & libm audit ==="
{
  for b in code/cert_O0 code/cert_O2 code/cert_ub; do
    mnem=$(objdump -d "$b" | awk -F '\t' 'NF >= 3 { split($3, a, /[[:space:]]+/); print a[1] }')
    elf=$(readelf -d "$b")
    ldout=$(ldd "$b")
    fma=$(count_matches '^v?(fmadd|fmsub|fnmadd|fnmsub|fmaddsub|fmsubadd)' "$mnem")
    hws=$(count_matches '^v?sqrt(sd|ss|pd|ps)' "$mnem")
    x87=$(count_matches '^f(ld|st|add|sub|mul|div|sqrt|sin|cos|yl2x|2xm1|ptan|patan)' "$mnem")
    libm_elf=$(count_matches 'libm' "$elf")
    libm_ldd=$(count_matches 'libm' "$ldout")
    bad_sym=$(nm -u "$b" | awk '{print $NF}' | sed 's/@.*//' | awk '!/^(__|_|(printf|fprintf|sprintf|snprintf|puts|putchar|fwrite|fflush|strcmp|strncmp|strlen|atoi|strtol|exit|abort|malloc|free|calloc|realloc|memcpy|memset|memmove)$)/ {print}')
    m=0
    if [ -n "$bad_sym" ] && [ "$b" != "code/cert_ub" ]; then
      m=$(printf '%s\n' "$bad_sym" | wc -l)
      echo "ERROR: unexpected external symbols in $b: $bad_sym" >&2
    fi
    echo "$b: FMA=$fma hwsqrt=$hws x87=$x87 libm_elf=$libm_elf libm_ldd=$libm_ldd bad_math_sym=$m"
    test "$fma" -eq 0
    test "$hws" -eq 0
    test "$x87" -eq 0
    test "$libm_elf" -eq 0
    if [ "$b" != "code/cert_ub" ]; then
      test "$libm_ldd" -eq 0
      test "$m" -eq 0
    fi
  done
} | tee results/binary_audit.txt

echo "=== [4/7] Run C99 certifier & sabotage suite + 3-way parity + MT-424 ==="
./code/cert_O0 > results/cert_O0.txt
./code/cert_O2 > results/cert_O2.txt
./code/cert_ub > results/cert_ub.txt
cmp results/cert_O0.txt results/cert_O2.txt
cmp results/cert_O2.txt results/cert_ub.txt

./code/cert_O0 --sabotage > results/sabotage_O0.txt
./code/cert_O2 --sabotage > results/sabotage_O2.txt
./code/cert_ub --sabotage > results/sabotage_ub.txt
cmp results/sabotage_O0.txt results/sabotage_O2.txt
cmp results/sabotage_O2.txt results/sabotage_ub.txt

./code/cert_O0 --regression > results/regression_O0.txt
./code/cert_O2 --regression > results/regression_O2.txt
./code/cert_ub --regression > results/regression_ub.txt
cmp results/regression_O0.txt results/regression_O2.txt
cmp results/regression_O2.txt results/regression_ub.txt
grep -qx "REGRESSION CHECKS PASSED: ALIASING REJECTED (3/3), PICARD EXHAUSTION REJECTED (1/1)" results/regression_O2.txt
rm -f results/regression_O0.txt results/regression_O2.txt results/regression_ub.txt

grep -qx "C5 CP1 VORTEX RIGOROUS ZERO-LIBM CERTIFICATE: PASS" <(head -n 1 results/cert_O2.txt)
grep -q "Krawczyk strict iters=3)" <(sed -n '2p' results/cert_O2.txt)
grep -qx "CONCLUSION: ALL-CHANNEL SPECTRUM & GAP > 0.0788 CERTIFIED (g_cp1_bad=0)" <(tail -n 1 results/cert_O2.txt)
$PYTHON code/check_sabotage.py

{
  echo "FMA=0 hwsqrt=0 x87=0 libm_elf=0 (all 3), libm_ldd=0 bad_math_sym=0 (cert_O0, cert_O2)"
  echo "PARITY_OK: -O0 == -O2 == UBSan+ASan byte-identical (--cert), SHA-256 $(sha256sum results/cert_O2.txt | awk '{print $1}')"
  echo "PARITY_OK: -O0 == -O2 == UBSan+ASan byte-identical (--sabotage, 7/7 paired tests), SHA-256 $(sha256sum results/sabotage_O2.txt | awk '{print $1}')"
  echo "REGRESSION_OK: aliasing rejected (3/3) and Picard exhaustion rejected (1/1) across -O0/-O2/UBSan+ASan"
} | tee results/parity_summary.txt

echo "=== [5/7] Outward-decimal containment & 60-digit mpmath cross-checks ==="
$PYTHON code/check_outward_decimals.py --self-test | tee results/outward_decimals.txt
$PYTHON code/check_mpmath.py | tee results/mpmath_verification.txt
grep -qx "ALL MPMATH CROSS-CHECKS PASSED" <(tail -n 1 results/mpmath_verification.txt)

echo "=== [6/7] Lean 4.36.0 build, leanchecker, and axioms whitelist audit ==="
$PYTHON - << 'PY'
import glob, re, sys
bad = []
for p in sorted(glob.glob("lean/GaugedCp1Spectrum/*.lean") + ["lean/GaugedCp1Spectrum.lean", "lean/AxiomsCheck.lean"]):
    txt = open(p, encoding="utf-8").read()
    txt = re.sub(r"/-.*?-/", " ", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", " ", txt)
    for kw in ("sorry", "native_decide", "axiom"):
        if re.search(rf"\b{kw}\b", txt):
            bad.append((p, kw))
if bad:
    sys.stderr.write(f"ERROR: Forbidden Lean construct found: {bad}\n")
    sys.exit(1)
print("Lean source scan: 0 sorry, 0 native_decide, 0 axiom declarations")
PY

if [ "${SKIP_LEAN:-0}" != "1" ]; then
  (
    cd lean
    LEAN_NUM_THREADS=2 lake build
    lake env leanchecker GaugedCp1Spectrum
    lake env lean AxiomsCheck.lean > ../results/axioms_check_live.txt
  )
  grep_must_not_match "sorryAx or Lean.ofReduceBool found in axioms_check_live.txt" \
    -qE 'sorryAx|Lean\.ofReduceBool' results/axioms_check_live.txt
  cmp results/axioms_check_live.txt results/axioms_check.txt
  rm -f results/axioms_check_live.txt
  $PYTHON - << 'PY'
import re, sys
ax_text = open("results/axioms_check.txt", encoding="utf-8").read()
src_text = open("lean/AxiomsCheck.lean", encoding="utf-8").read()
expected = re.findall(r"^#print axioms (GaugedCp1Spectrum\.[A-Za-z0-9_.']+)", src_text, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
blocks = re.findall(
    r"^'(GaugedCp1Spectrum\.[^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
    ax_text,
    re.M,
)
if len(blocks) != len(expected) or len(blocks) != 44:
    sys.stderr.write(f"ERROR: expected 44 axiom reports ({len(expected)} in AxiomsCheck.lean), got {len(blocks)}\n")
    sys.exit(1)
seen = []
for name, _, ax_list in blocks:
    seen.append(name)
    if ax_list:
        axioms = {x.strip() for x in ax_list.split(",") if x.strip()}
        bad = axioms - allowed
        if bad:
            sys.stderr.write(f"ERROR: disallowed axioms on {name}: {sorted(bad)}\n")
            sys.exit(1)
if seen != expected:
    sys.stderr.write("ERROR: axiom report declarations do not match AxiomsCheck.lean\n")
    sys.exit(1)
print(f"LEAN AXIOM AUDIT PASS: {len(blocks)}/44 selected declarations verified (standard axioms only)")
PY
  {
    echo "LEAN_TOOLCHAIN: $(cat lean/lean-toolchain)"
    echo "LAKE_BUILD: PASS (0 sorry, 0 native_decide, 0 axiom declarations)"
    echo "LEANCHECKER_EXIT: 0 (lake env leanchecker GaugedCp1Spectrum)"
    echo "AXIOMS_CHECK: 44/44 selected declarations depend ONLY on {propext, Classical.choice, Quot.sound}"
  } | tee results/lean_verification.txt
else
  echo "ERROR: SKIP_LEAN=1 is forbidden for full verification (requires fresh Lean 4 build, leanchecker, and AxiomsCheck)" >&2
  exit 1
fi

echo "=== [7/7] Verify SHA256SUMS ==="
if [ -f results/SHA256SUMS ]; then
  (cd results && sha256sum -c SHA256SUMS)
else
  echo "ERROR: results/SHA256SUMS missing" >&2
  exit 1
fi

echo "ALL PHASE 1 VERIFICATION GATES PASSED"
