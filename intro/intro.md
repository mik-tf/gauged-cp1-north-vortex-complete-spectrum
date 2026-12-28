---
title: "Why a vortex potential dip cannot hide a shape mode: complete spectrum of the gauged CP1 vortex"
description: "A plain-language introduction to our all-channel spectral proof and certified gap > 0.0788 for the charge-1 gauged CP1 north vortex at tau = 1/2: why a partner potential dips below 3/4 near r = 2.4, how a Bogomolny factorization closes every channel analytically, and how zero-libm C99, mpmath, and Lean 4 certify the gap."
author: "Michaël Perreault"
date: "2026-12-28"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Gauged CP1 north vortex complete spectrum"
---

**Abstract.** Self-dual vortices in the gauged $\mathbb{C}P^1$ model can vibrate in discrete internal *shape modes* just below the continuum edge $3/4$, influencing how vortices scatter and exchange energy. For the unit-charge north vortex at symmetric coupling $\tau = 1/2$, prior work established uniqueness of the vortex profile, lifted the linear stability problem into two infinite ladders of radial channels indexed by integer angular momentum $k$, proved that at least one bound state exists, and estimated its squared frequency numerically near $0.67116$. Yet dismissing the partner ladder relied on numerical sampling, leaving open whether hidden bound states, radial overtones, or threshold modes lurked in any channel. This plain-language introduction explains why a naive potential check actually fails on the partner channel at radius $r = 2.4$, how an exact Bogomolny factorization and a codimension-$1$ moment bound settle every integer channel analytically, and how a zero-`libm` C99 interval certifier, $60$-digit `mpmath`, and Lean 4 certify the unique internal mode inside $(0.6711, 0.6712)$ with gap above $0.0788$. It accompanies the research paper *Complete All-Channel Linear Spectrum and Certified Internal-Mode Gap for the Charge-1 Gauged CP^1 North Vortex*.

**Keywords.** gauged CP1 model; self-dual vortex; shape mode; spectral gap; Bogomolny factorization; Sturm oscillation; interval arithmetic; Lean 4.

**MSC 2020.** 35Q51 (primary); 35P15, 58E15, 65G40, 81T13 (secondary).

*Version 1.0.1, 2026-12-28. DOI: [10.5281/zenodo.25730387](https://doi.org/10.5281/zenodo.25730387). This text is licensed under CC BY 4.0.*

# A breathing vortex and a missing guarantee {#sec.vortex}

Think of a gauged $\mathbb{C}P^1$ vortex as a smooth topological knot in a magnetic film on the plane: at the center ($r = 0$) its field points to the north pole ($f = 0$), and far away ($r \to \infty$) it settles at a symmetric tilt $f = \pi/3$ set by the coupling $\tau = 1/2$. Qualitative uniqueness of this normalized vortex profile goes back to Jongmin Han in 2000 [Han00] (as credited in [GHS26]). In 2026, Gavrea, Harland, and Speight [GHS26] showed that small vibrations around this vortex decouple into two infinite families of one-dimensional Schrodinger problems labeled by integer angular momentum $k \in \mathbb{Z}$: a *partner* operator (eq. (4.14)) and a *scalar* operator (eq. (4.15)), both sharing the continuous spectrum starting at $E_{\mathrm{th}} = 3/4$.

Using an elegant comparison argument, [GHS26] proved that at least one discrete shape mode exists strictly below $3/4$, and numerical shooting computed profile parameters (including $q$) and placed the squared frequency near the numerical estimate $\lambda^2 \approx 0.67116$ (a binding gap near $0.0788$) on the circularly symmetric $k = 0$ scalar channel. However, dismissing the partner operator (4.14) in their Section 4.6 leaned on numerical inspection of the potential, and neither radial overtones nor threshold eigenfunctions at $3/4$ were counted across every integer $k$.

# Why the partner potential dips below threshold {#sec.dip}

Checking whether an effective potential stays above the continuum edge $3/4$ everywhere is a tempting shortcut, because a potential everywhere above $3/4$ immediately forbids bound states. On the scalar $|k| = 1$ channel, $1/r^2 + \sin^2 f(r)$ indeed stays above $3/4$. On the partner channel $k = -1$, however, the effective potential is
$$V_t^{(-1)}(r) = \frac{h(r)^2}{r^2} + 1 - \frac{1}{2}\cos f(r),$$
where $h(r) = 1 - a(r)$ decays exponentially fast as $r \to \infty$. Because $h(r)^2$ decays twice as fast as $\cos f(r) - 1/2$, the negative term eventually wins: at $r = 2.4$, our certifier proves $h(2.4) < 0.37$ and $\cos f(2.4) > 0.59$, forcing $V_t^{(-1)}(2.4)$ strictly below $0.722235 < 3/4$ (Figure 1). Pointwise potential positivity therefore cannot save the partner operator.

![Charge-1 gauged CP1 north vortex profile at coupling 1/2 and certified counterexample where the partner potential dips below 3/4 near radius 2.4 while the scalar channel stays above.](../figures/fig1_vortex_and_potential_dip.png){width=90%}

<!-- audio-description
Two-panel figure of the charge-1 gauged CP1 north vortex and the partner potential dip. Panel (a) displays the angle profile f(r) rising to pi/3 and the magnetic factor h(r) = 1 - a(r) decaying toward zero. Panel (b) displays the partner k = -1 potential dipping into the shaded orange pocket below 3/4 around r = 2.4 while the scalar k = 1 potential stays strictly above 3/4.
-->

Instead of pointwise potentials, three clean analytic identities settle every integer channel on $(0, \infty)$ without touching a grid:

1. **Bogomolny factorization on Partner (4.14).** Writing $m = k + 1$ and shifting by $B_k(r) = m + h(r)$ for $m \le 0$ or $h(r)$ for $m > 0$ turns the shifted quadratic form into a sum of three nonnegative terms, the last being $\frac{1}{2} \int r(\cos f - \frac{1}{2})|u|^2\,dr > 0$. Even a shallow dip cannot create a bound state or threshold eigenfunction for any $k \in \mathbb{Z}$.
2. **Completing the square on Scalar $|k| \ge 1$.** In logarithmic radius $t = \log r$, the kinetic-plus-centrifugal form controls the maximum amplitude via $2|k| \sup |u|^2 \le Q_k$, which caps the attractive well below $\frac{3}{4|k|} Q_k < Q_k$ for all $|k| \ge 1$.
3. **One constraint at $R = 11/5$ on Scalar $k = 0$.** Requiring $u(11/5) = 0$ splits $(0, \infty)$ into inner and outer pieces whose logarithmic moments are strictly below $1$ ($363/400 < 1$ inside and $\frac{3}{2} y(11/5) < 1$ outside). Thus at most one bound state can exist at or below $3/4$; combined with [GHS26], the $k = 0$ scalar channel holds a single simple eigenvalue below $3/4$ and none at the threshold.

Together, these three analytic arguments classify every channel across all integers $k \in \mathbb{Z}$ before a single numerical bracket is computed.

# Enclosing the shape mode and sealing the threshold {#sec.bracket}

With exact multiplicity $1$ proved analytically, we enclose the vortex shooting parameters $(A^*, q^*)$ by patching a degree-$36$ origin Taylor majorant chart on $[0, 0.2]$ and an asymptotic Banach contraction chart on $[12, \infty)$ via Lohner-QR integration and 2D interval Krawczyk contraction at $R_{\mathrm{match}} = 2$. Along the certified profile, integrating the radial $k = 0$ mode $\psi(r; E)$ at $E_{\mathrm{lo}} = 0.6711$ gives zero crossings on $(0, 20]$ with $\sin^2 f(20) > 0.6711$, while $E_{\mathrm{hi}} = 0.6712$ produces one simple zero near $r_1 \approx 17.61$ (Figure 2). That places $\lambda^2 \in (0.6711, 0.6712)$ with certified gap $3/4 - \lambda^2 > 0.0788$. At the continuum threshold $E_{\mathrm{th}} = 3/4$, $\psi$ crosses zero once near $4.664$, and an explicit Riccati concavity bound from $r = 20$ onward seals off $[20, \infty)$ against any second crossing.

![Scalar k = 0 Sturm oscillation bracket between 0.6711 and 0.6712 together with the threshold Riccati positivity tail past radius 20.](../figures/fig2_sturm_bracket_and_spectrum.png){width=90%}

<!-- audio-description
Two-panel figure of the scalar k = 0 Sturm bracket and threshold Riccati tail. Panel (a) shows psi at 0.6711 staying positive, psi at 0.6712 crossing zero once near 17.61 (magnified in the inset), and psi at 3/4 crossing zero once near 4.664. Panel (b) shows the threshold Riccati ratio sigma(r; 3/4) remaining positive at r = 20 near 0.68421 with a concavity margin forbidding zeros on [20, infinity).
-->

Every interval calculation is verified by a zero-`libm` strict-C99 MXCSR certifier (`cert_cp1_vortex.c`) with zero FMA, hardware `sqrt`, or x87 instructions, byte-identical parity across `-O0`, `-O2`, and UBSan+ASan builds, $7/7$ paired single-target sabotage rejections plus aliasing and Picard-exhaustion regression checks [Moo66; Loh87; Tuc11], $60$-digit `mpmath` cross-checks, outward-decimal containment verification, and a zero-`sorry` Lean 4.36.0 formalization ($44$ selected declarations audited, certifying the exact rational gap $> 788/10000 = 0.0788$).

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

This introduction accompanies the research paper *Complete All-Channel Linear Spectrum and Certified Internal-Mode Gap for the Charge-1 Gauged CP^1 North Vortex* by Michaël Perreault (version 1.0, December 2026), which contains all formal proofs, exact hexadecimal tables, the zero-`libm` C99 certifier, the `mpmath` cross-check, the Lean 4.36.0 library, and the verification archive (target public repository: https://github.com/mik-tf/gauged-cp1-north-vortex-complete-spectrum).

# References {#sec.refs .unnumbered}

- **[GHS26]** N. Gavrea, D. Harland, M. Speight, *Shape modes of $\mathbb{C}P^1$ vortices*, Lett. Math. Phys. **116** (2026), 126, doi:10.1007/s11005-026-02156-7, arXiv:2603.21343v4.
- **[Han00]** J. Han, *Existence of topological multivortex solutions in the self-dual gauge theories*, Proc. Roy. Soc. Edinburgh Sect. A **130** (2000), no. 6, 1293-1309, doi:10.1017/S030821050000069X.
- **[Loh87]** R. J. Lohner, *Enclosing the solutions of ordinary initial and boundary value problems*, in *Computerarithmetic: Scientific Computation and Programming Languages* (E. Kaucher, U. Kulisch, C. Ullrich, eds.), Teubner, Stuttgart, 1987, pp. 255-286.
- **[Moo66]** R. E. Moore, *Interval Analysis*, Prentice-Hall, Englewood Cliffs, NJ, 1966.
- **[Tuc11]** W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton University Press, Princeton, NJ, 2011.
