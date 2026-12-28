# Provenance and Verification Ledger

Author model families: Gemini (Google)
Priority auditor model family: ChatGPT (OpenAI)
Referee model families: ChatGPT (OpenAI), Grok (xAI)
Writing reviewer model family: Qwen (Alibaba)

## Gauged CP^1 Charge-1 North Vortex at tau = 1/2: Complete All-Channel Spectrum

- **Repository Slug:** `mik-tf/gauged-cp1-north-vortex-complete-spectrum`
- **Branch:** `wp_gauged_cp1_vortex_spectrum`
- **Date:** 2026-12-28

## Milestone Log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-28 | `d554ea2b` | Phase 1 complete: zero-libm strict-C99 MXCSR certifier (`cert_cp1_vortex.c`, `cp1_interval.h`), binary audit (`FMA=0`, `hwsqrt=0`, `x87=0`, `libm=0`), `-O0 == -O2 == UBSan+ASan` parity, `7/7` single-target sabotage bitmasks (`MT-424`), aliasing/Picard regression suite, `60`-digit `mpmath` cross-check, and zero-`sorry` Lean 4.36.0 library (`44` selected declarations audited in `AxiomsCheck.lean`, `leanchecker` exit `0`) |
| 2026-12-28 | Phase 2 | Complete Phase 2 manuscript package and Round-2 delta repairs: `paper.md`, companion `intro/intro.md`, three Okabe-Ito publication figures (`figures/make_figures.py`), compiled PDFs, extended `code/check_outward_decimals.py`, `CITATION.cff`, and verified `results/SHA256SUMS` |

## Primary Literature & Claim Attribution

1. **N. Gavrea, D. Harland, and M. Speight (2026)**, *Shape modes of CP^1 vortices*, Lett. Math. Phys. 116, 126 (`https://arxiv.org/abs/2603.21343v4`, `https://doi.org/10.1007/s11005-026-02156-7`):
   - Establishes the scalar lift (Theorem 3.2), spectral comparison (Proposition 3.3), and existence of a scalar bound state (Theorem 3.4) for the `tau = 1/2`, `N = 1` north vortex, plus numerical shooting for profile parameters (including `q`) and the numerical estimate `lambda^2 approx 0.67116` (binding energy `approx -0.0788`).
2. **J. Han (2000)**, *Existence of topological multivortex solutions in the self-dual gauge theories*, Proc. Roy. Soc. Edinburgh Sect. A 130, no. 6, 1293-1309 (`https://doi.org/10.1017/S030821050000069X`):
   - Establishes qualitative existence and fixed-divisor uniqueness of the normalized profile modulo gauge (attributed and relied upon via [GHS26]).
3. **New Contributions:**
   - Explicit certified IEEE-754 boxes for `(A*, q*)` via 2D interval Krawczyk at `R_match = 2.0`, origin Taylor chart `[0, 0.2]`, `[12, inf)` Banach contraction chart, and backward/forward Lohner-QR integration.
   - Complete all-channel analytic proof (`k in Z`) for both Partner (4.14) and Scalar (4.15), including threshold exclusion and exact simple multiplicity 1 below `3/4` on Scalar (4.15).
   - Certified counterexample `V_t(-1)(2.4) < 3/4` (`h(2.4) < 0.37`, `cos f(2.4) > 0.59`).
   - Certified internal mode bracket `lambda^2 in (0.6711, 0.6712)` and spectral gap `3/4 - lambda^2 > 0.0788` with Riccati concavity tail exclusion on `[20, inf)`.

## Unformalized-Prose Lemma Inventory

Within the layered verification boundary, Lean 4.36.0 (`lean/GaugedCp1Spectrum/`, `44` selected declarations audited in `lean/AxiomsCheck.lean` out of `114` public theorems across the library, `0 sorry`, `0 native_decide`, `lake env leanchecker` exit `0`, standard axioms `{propext, Classical.choice, Quot.sound}` only) formalizes the ordered-field foundation and `ExactRat.Q` model (`OrderedField.lean`, `93` public theorems, `23` audited), Partner (4.14) all-`k` Bogomolny identity and integrand positivity plus `V_t(-1)(12/5) < 3/4` (`PartnerChannel.lean`, `8` theorems), Scalar (4.15) `|k| >= 1` coercivity and `k = 0` codimension-1 moment bounds at `R = 11/5` (`ScalarChannels.lean`, `8` theorems), and certified rational checks, Riccati concavity tail sign, conditional Sturm spectral-gap assembly (`> 788/10000 = 0.0788`), and a non-vacuous `ExactRat.Q` consistency witness (`SpectralGapAssembly.lean`, `5` public theorems).

The following analytic continuum bridges are proved in prose in `paper.md` (Theorem 1 and Propositions 2 through 6, Sections 2 through 4) and are not formalized in Lean 4 or C99:

| Lemma / Result | Exact Proof Location in `paper.md` | Status (new deduction vs cited ingredient) | Why not in Lean/C99 | Independent referee status |
|---|---|---|---|---|
| Friedrichs form-domain closure on `L^2((0, inf), r dr)`, positive-energy correspondence, `k = -2` boundary vanishing `[B_{-2}|u|^2]_0^inf = 0`, and integration by parts for (7) | Section 2.1-2.2 (Prop. 2) | new deduction (uses [GHS26] Theorems 3.2/3.4 and Friedrichs extension) | Infinite-dimensional Sobolev/Friedrichs spaces outside standalone Lean kernel | Audited in Round 1-2 by `ChatGPT (OpenAI)` |
| Variable change `t = log r` and endpoint integration for `2|k| sup |u|^2 <= Q_k[u]` and `int r U |u|^2 <= (3/(4|k|)) Q_k` | Section 2.3 (Prop. 3) | new deduction (algebraic core in `ScalarChannels.lean`) | Lebesgue integration and `H^1` embedding outside standalone Lean kernel | Audited in Round 1-2 by `ChatGPT (OpenAI)` |
| Codimension-1 Cauchy-Schwarz evaluation, integration by parts `M_out <= (3/2) y(11/5)`, and concavity `y'' > F(y) => 1/R^2 > y(R) F(y(R))` | Section 2.3 (Prop. 4) | new deduction (moment arithmetic in `ScalarChannels.lean`) | Real integration by parts and `exp` Taylor bounds outside standalone Lean kernel | Audited in Round 1-2 by `ChatGPT (OpenAI)` |
| Origin Taylor majorant induction (`U=1`, `M_psi=6/5`), `[12, inf)` Banach contraction + Bessel Olver remainder, Lohner-QR integration, and 2D Krawczyk uniqueness | Section 3 (Prop. 5) | new deduction (uses [Loh87; Moo66; Tuc11]; base checks in C99) | Analytic ODE parameter dependence and multivariable contraction outside Lean kernel | Audited in Round 1-2 by `ChatGPT (OpenAI)` |
| Sturm oscillation count, Taubes decay `y(r) <= y(20) exp(-mu_t(r-20))` via maximum principle, and Riccati concavity first-exit contradiction on `[20, inf)` | Section 4 (Prop. 6, Proof of Thm. 1) | new deduction (uses [RS78]; endpoint sign in `SpectralGapAssembly.lean`) | Classical ODE comparison, maximum principle, and Sturm-Liouville theory outside Lean kernel | Audited in Round 1-2 by `ChatGPT (OpenAI)` |
