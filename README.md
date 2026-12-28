# Complete All-Channel Linear Spectrum and Certified Internal-Mode Gap for the Charge-1 Gauged CP^1 North Vortex

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-28. (DOI: [10.5281/zenodo.25730387](https://doi.org/10.5281/zenodo.25730387))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25730387.svg)](https://doi.org/10.5281/zenodo.25730387)

This repository contains the manuscript, plain-language companion introduction, Okabe-Ito publication figures, standalone zero-`libm` strict-C99 MXCSR interval certifier, 60-digit `mpmath` cross-check, and standalone Lean 4.36.0 formalization proving the complete all-channel (`k in Z`) linear spectral classification and certified internal-mode gap `3/4 - lambda^2 > 0.0788` for the charge-1 north vortex of the gauged `CP^1` model at `tau = 1/2`.

## Main results

- **Certified vortex profile `(A*, q*)`:** Matching an origin Taylor majorant chart on `[0, 0.2]` and `90` forward Lohner-QR steps against an infinity Banach contraction chart on `[12, infinity)` (`kappa_tail(12) < 1.78e-5 < 1`) and `460` backward Lohner-QR steps from `R = 20` via a 2D interval Krawczyk operator at `R_match = 2.0` encloses `A* in [0.66563524203088675, 0.66563524301220256]` and `q* in [7.6872913595325078, 7.687291405194519]`.
- **Purely analytic all-channel count (`k in Z`) and `V_t(-1)(2.4)` counterexample:** An exact Bogomolny factorization rules out bound states and threshold eigenvectors on the partner operator (4.14) for every `k in Z` (repairing pointwise potential arguments, which fail at `r = 2.4` where `V_t(-1)(2.4) in [0.72223433555595528, 0.72223433692916861] < 3/4`). On the scalar operator (4.15), completing the square excludes `|k| >= 1`, and a codimension-1 logarithmic moment bound at `R = 11/5` proves exact simple multiplicity `1` below `3/4` and `0` at threshold for `k = 0`.
- **Certified internal-mode enclosure and gap:** Sturm oscillation at `E_lo = 6711/10000` (`0` zeros) and `E_hi = 6712/10000` (`1` zero near `r_1 ~ 17.606`) encloses `lambda^2 in (0.6711, 0.6712)` with `gap_lb = 3/4 - E_hi in [0.078799999999999759, 0.078800000000000204]` (exact rational `788/10000 = 0.0788`, hence `3/4 - lambda^2 > 0.0788` in C99 and Lean `SpectralGapAssembly.lean`), and Riccati concavity at `E_th = 3/4` (`Riccati_tail_margin in [0.68421128454796353, 0.6842112951842484] > 0`) excludes any second mode at or below threshold.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `gauged-cp1-north-vortex-complete-spectrum.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | plain-language companion introduction |
| `code/` | standalone zero-`libm` strict-C99 MXCSR interval certifier (`cert_cp1_vortex.c`, `cp1_interval.h`), outward-decimal verifier, and 60-digit `mpmath` cross-check (`check_mpmath.py`) |
| `lean/` | standalone Lean 4.36.0 structural formalization (`OrderedField`, `PartnerChannel`, `ScalarChannels`, `SpectralGapAssembly`, `AxiomsCheck` covering 44 audited declarations) |
| `figures/` | three Okabe-Ito publication figures (PDF and PNG) and `make_figures.py` |
| `results/` | archived `%a` certificates (`cert_O2.txt`), binary/parity/sabotage audits, `mpmath` and Lean verification logs, and `SHA256SUMS` |
| `PROVENANCE.md` | authorship, verification receipts, and unformalized-prose lemma inventory |
| `verify.sh`, `Makefile` | end-to-end build, audit, parity, sabotage, `mpmath`, and Lean 4 replay scripts |

## Verification

```text
./verify.sh
```

Or via `Makefile`:

```text
make build audit    # build -O0/-O2/UBSan+ASan and verify 0 FMA/hwsqrt/x87/libm
make parity         # verify byte-identical -O0 == -O2 == UBSan+ASan (--cert & --sabotage)
make sabotage       # run paired 7/7 negative-control rejection suite
make verify-mpmath  # run 60-digit mpmath cross-check
make verify-lean    # run Lean 4.36.0 build, leanchecker, and 44/44 #print axioms
make check-sums     # verify SHA-256 checksums in results/SHA256SUMS
```

## Cite as

Michaël Perreault, *Complete All-Channel Linear Spectrum and Certified Internal-Mode Gap for the Charge-1 Gauged CP^1 North Vortex*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The manuscripts, archived certificates, and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The C99 code, Python scripts, and Lean 4 formalization are licensed under the MIT License (`LICENSE`).
