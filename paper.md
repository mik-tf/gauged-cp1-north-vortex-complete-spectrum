---
title: "Complete All-Channel Linear Spectrum and Certified Internal-Mode Gap for the Charge-1 Gauged CP^1 North Vortex"
description: "We prove a complete all-channel (k in Z) linear spectral classification for the charge-1 gauged CP^1 north vortex at tau = 1/2, enclose (A*, q*) and lambda^2 in (0.6711, 0.6712) with gap > 0.0788, certify V_t(-1)(2.4) < 3/4, and back the proof with zero-libm C99, 60-digit mpmath, and Lean 4.36.0."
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

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We establish the complete all-channel ($k \in \mathbb{Z}$) linear spectral classification below and at the continuum threshold $3/4$ for the charge-$1$ north vortex of the gauged $\mathbb{C}P^1$ model at coupling $\tau = 1/2$, together with certified enclosures for the vortex profile and its internal shape mode. Purely analytically and independently of numerical shooting, an exact Bogomolny factorization rules out bound states and threshold eigenfunctions on the partner operator (4.14) for every $k \in \mathbb{Z}$, repairing a published numerical dismissal; on the scalar operator (4.15), a completing-the-square inequality excludes $|k| \ge 1$, while a codimension-$1$ logarithmic moment bound at $R = 11/5$ proves exact simple multiplicity $1$ below $3/4$ and $0$ at threshold for $k = 0$. We certify the counterexample $V_t^{(-1)}(2.4) \in [0.72223433555595528,\, 0.72223433692916861] < 3/4$, showing why naive pointwise potential positivity fails on (4.14). Combining an origin Taylor majorant chart on $[0, 0.2]$, a Banach contraction infinity chart on $[12, \infty)$, Lohner-QR integration, 2D Krawczyk contraction at $R_{\mathrm{match}} = 2$, and Sturm-Riccati bracketing yields $A^* \in [0.66563524203088675,\, 0.66563524301220256]$, $q^* \in [7.6872913595325078,\, 7.687291405194519]$, $\lambda^2 \in (0.6711, 0.6712)$, and gap $3/4 - \lambda^2 > 0.0788$, backed by a zero-`libm` C99 certifier (`7/7` sabotage controls), $60$-digit `mpmath`, and a zero-`sorry` Lean 4.36.0 formalization (`44` audited declarations).

**Keywords.** gauged CP1 model, self-dual vortex, shape mode, spectral gap, Bogomolny factorization, Sturm oscillation, Riccati concavity, Krawczyk operator, interval arithmetic, Lean 4.

**MSC 2020.** 35Q51 (primary); 35P15, 58E15, 65G40, 81T13 (secondary).

*Version 1.0.1, 2026-12-28. DOI: [10.5281/zenodo.25730387](https://doi.org/10.5281/zenodo.25730387). Research paper. The text and figures are licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}{Remark}
```

# Introduction {#sec.intro}

## Background and prior work {#sec.background}

Self-dual vortices in the gauged $\mathbb{C}P^1$ (gauged $O(3)$) sigma model on $\mathbb{R}^2$ admit radially symmetric Bogomolny solutions labeled by topological charge $N \ge 1$ and asymptotic symmetry-breaking parameter $\tau \in (-1, 1)$. Following Gavrea, Harland, and Speight [GHS26], at the symmetric north-vortex coupling $\tau = 1/2$ and charge $N = 1$, writing $h(r) := 1 - a(r)$ for the gauge profile factor and $f(r)$ for the polar angle reduces the Bogomolny system (their eqs. (4.3)-(4.4)) to the coupled first-order ODE on $r \in (0, \infty)$:
$$f'(r) = \frac{h(r) \sin f(r)}{r}, \qquad h'(r) = -r\left(\cos f(r) - \frac{1}{2}\right), \tag{1}$$
with boundary conditions $f(0) = 0$, $h(0) = 1$ ($a(0) = 0$), and $\lim_{r \to \infty} f(r) = \arccos(1/2) = \pi/3$, $\lim_{r \to \infty} h(r) = 0$ ($a(\infty) = 1$). Near the origin and at infinity, regular normalized solutions are parameterized by the positive initial slope $A^* = f'(0)$ and the asymptotic Bessel coefficient $q^* = 2\pi \lim_{r \to \infty} (\pi/3 - f(r)) / K_0(\sqrt{3}\,r / 2)$, where the continuum threshold of the linearized fluctuation spectrum is $E_{\mathrm{th}} = 1 - \tau^2 = 3/4$.

Introducing the Taubes variable $y(r) := \log\bigl(\tan(\pi/6) / \tan(f(r)/2)\bigr)$ transforms (1) into $-r y'(r) = h(r)$ and the semilinear elliptic equation
$$\Delta y = y'' + \frac{1}{r} y' = F(y) := \frac{3(1 - e^{-2y})}{6 + 2 e^{-2y}} = \cos f(r) - \frac{1}{2} =: D(r) \qquad (r > 0), \tag{2}$$
with $y(r) \sim -\log r$ as $r \to 0^+$ and $y(r) \to 0$ as $r \to \infty$. By the maximum principle on $(0, \infty)$, $y(r) > 0$, hence $0 < f(r) < \pi/3$, $D(r) = \cos f(r) - 1/2 \in (0, 1/2)$, and $0 < h(r) < 1$ everywhere on $(0, \infty)$.

In the literature on gauged $\mathbb{C}P^1$ vortices and their internal shape modes, the foundational results are:

1. **Qualitative profile existence and uniqueness.** As credited in [GHS26], Han [Han00] established qualitative existence and fixed-divisor uniqueness modulo gauge for self-dual gauged $\mathbb{C}P^1$ vortices via the Taubes equation (we rely on [GHS26] for this attribution rather than re-verifying Han's full proof independently); that uniqueness theorem does not provide explicit certified enclosures for $(A^*, q^*)$.
2. **Scalar lift, spectral comparison, and existence of a bound state.** Gavrea, Harland, and Speight [GHS26, Theorem 3.2, Proposition 3.3, Theorem 3.4] proved the scalar lift from the gauge-fixed Hessian to a pair of radial Schrodinger-type channels in Fourier angular momentum $k \in \mathbb{Z}$, namely the partner operator (their eq. (4.14)) and the scalar operator (their eq. (4.15)), established spectral comparison, and proved existence of at least one bound state strictly below $3/4$ for $\tau = 1/2$, $N = 1$.
3. **Numerical vortex parameters, internal-mode shooting, and dismissal of (4.14).** In [GHS26, Section 4.5 and Figure 2], numerical shooting computes profile parameters (including the asymptotic tail coefficient $q$) and yields the numerical estimate $\lambda^2 \approx 0.67116$ (binding energy $\lambda^2 - 3/4 \approx -0.0788$) on the scalar $k = 0$ channel, while [GHS26, Section 4.6] relies explicitly on numerical evaluation to dismiss bound states on the partner operator (4.14) and neither proves absence of radial overtones nor rules out threshold eigenvectors at $3/4$.

To position our contribution cleanly: we do **not** claim qualitative fixed-divisor profile uniqueness [Han00] or qualitative existence of a scalar bound state [GHS26] as new. Our new contributions are: (i) a complete **purely analytic all-channel spectral proof** for every $k \in \mathbb{Z}$ on both Partner (4.14) (via an exact Bogomolny factorization, replacing [GHS26, Section 4.6]'s numerical step) and Scalar (4.15) (excluding $|k| \ge 1$ via completing the square and proving exact simple multiplicity $1$ below $3/4$ and $0$ at threshold for $k = 0$ via a codimension-$1$ subspace bound at $R = 11/5$); (ii) the certified counterexample $V_t^{(-1)}(2.4) < 3/4$ proving why naive pointwise potential positivity fails on (4.14); and (iii) explicit zero-`libm` C99 interval enclosures of $(A^*, q^*)$ and $\lambda^2 \in (0.6711, 0.6712)$ with certified gap $3/4 - \lambda^2 > 0.0788$ and Riccati concavity tail exclusion at $3/4$, accompanied by $60$-digit `mpmath` and zero-`sorry` Lean 4.36.0 verification.

## Main result {#sec.main-result}

All numerical enclosures below are outward-rounded decimal representations of lossless IEEE-754 binary64 hexadecimal (`%a`) intervals certified in `results/cert_O2.txt`.

```{=latex}
\begin{theorem}[Complete all-channel spectrum and certified gap at $\tau = 1/2$, $N = 1$]\label{thm:main}
```

Consider the charge-$1$ north vortex $(f, h)$ solving (1) at $\tau = 1/2$ and the Fourier-decomposed linear stability operators on $L^2((0, \infty), r\,dr)$: the partner operator (4.14)
$$L_t^{(k)} := -\frac{d^2}{dr^2} - \frac{1}{r}\frac{d}{dr} + V_t^{(k)}(r), \qquad V_t^{(k)}(r) := \frac{P_k(r)}{r^2} + 1 - \frac{1}{2}\cos f(r), \tag{3}$$
with $m := k + 1$ and $P_k(r) := m^2 + 2 m h(r) \cos f(r) + h(r)^2$, and the scalar operator (4.15)
$$L_\psi^{(k)} := -\frac{d^2}{dr^2} - \frac{1}{r}\frac{d}{dr} + V_\psi^{(k)}(r), \qquad V_\psi^{(k)}(r) := \frac{k^2}{r^2} + \sin^2 f(r), \tag{4}$$
both having essential spectrum $[3/4, \infty)$. Then:

1. **Certified profile enclosures $(A^*, q^*)$.** Matching an origin degree-$36$ Taylor majorant chart on $[0, 0.2]$ (disk $R_d = 0.6$) and $90$ forward Lohner-QR steps against an infinity Banach contraction chart on $[12, \infty)$ ($\kappa_{\mathrm{tail}}(12) < 1.78 \times 10^{-5} < 1$) and $460$ backward Lohner-QR steps from $R = 20$ via 2D interval Krawczyk contraction at $R_{\mathrm{match}} = 2.0$ yields the certified enclosures
   $$\begin{aligned}
   A^* &\in [0.66563524203088675,\, 0.66563524301220256], \\
   q^* &\in [7.6872913595325078,\, 7.687291405194519],
   \end{aligned}$$
   with $0 < f(r) < \pi/3$ and $0 < h(r) < 1$ certified along the entire trajectory.
2. **Partner operator (4.14) for every $k \in \mathbb{Z}$, and $V_t^{(-1)}(2.4)$ counterexample.** For every integer $k \in \mathbb{Z}$, the shifted quadratic form of $L_t^{(k)} - 3/4$ is strictly positive on every nonzero state in its Friedrichs form domain, excluding all discrete eigenvalues in $(-\infty, 3/4)$ and all threshold eigenfunctions at $3/4$. Nevertheless, pointwise potential positivity $V_t^{(k)}(r) \ge 3/4$ fails: at $r = 2.4 = 12/5$ on channel $k = -1$ ($m = 0$),
   $$\begin{aligned}
   h(2.4) &\in [0.35639312697591141,\, 0.35639313122780531] < 0.37, \\
   \cos f(2.4) &\in [0.59963412613692668,\, 0.59963412783102943] > 0.59, \\
   V_t^{(-1)}(2.4) &\in [0.72223433555595528,\, 0.72223433692916861] < \frac{3}{4},
   \end{aligned}$$
   with gap $3/4 - V_t^{(-1)}(2.4) \in [0.027765663070831392,\, 0.027765664444044714] > 0$.
3. **Scalar operator (4.15) for every $k \in \mathbb{Z}$.** For every nonzero harmonic $|k| \ge 1$, the shifted form of $L_\psi^{(k)} - 3/4$ is strictly coercive ($\ge \frac{1}{4} Q$), excluding all bound states and threshold eigenvectors. For $k = 0$, the shifted form is strictly positive on the codimension-$1$ subspace $\{u(11/5) = 0\}$, proving together with [GHS26, Theorem 3.4] that $L_\psi^{(0)}$ has **exact simple multiplicity $1$** below $3/4$ and **zero** threshold eigenfunctions at $3/4$.
4. **Certified internal-mode bracket and gap.** For $k = 0$ on $L_\psi^{(0)}$, enclosing the rational spectral parameters $E_{\mathrm{lo}} = 6711/10000$, $E_{\mathrm{hi}} = 6712/10000$, and $E_{\mathrm{th}} = 3/4$ proves:
   - at $E_{\mathrm{lo}}$, the regular mode $\psi(r; E_{\mathrm{lo}})$ ($\psi(0) = 1$) has $0$ zeros on $(0, 20]$ with $\psi(20; E_{\mathrm{lo}}) > 0$, $w(20; E_{\mathrm{lo}}) := 20\,\psi'(20; E_{\mathrm{lo}}) > 0$, and $\sin^2 f(20) > E_{\mathrm{lo}}$ (hence $0$ zeros on $(0, \infty)$);
   - at $E_{\mathrm{hi}}$, $\psi(r; E_{\mathrm{hi}})$ has $1$ strict simple zero $r_1(E_{\mathrm{hi}})$ in $[17.605624999999996,\, 17.605937500000004]$ with $\psi(20; E_{\mathrm{hi}}) < 0$ and $w(20; E_{\mathrm{hi}}) < 0$;
   - at $E_{\mathrm{th}} = 3/4$, $\psi(r; 3/4)$ has $1$ simple zero $r_1(3/4)$ in $[4.6643261718750004,\, 4.6643359375000105]$ with
     $$\begin{aligned}
     \sigma(20; 3/4) := \frac{w(20; 3/4)}{\psi(20; 3/4)} &\in [0.68421152679349972,\, 0.68421153742978214], \\
     \sigma(20; 3/4)(1 - I_1) - I_0 &\in [0.68421128454796353,\, 0.6842112951842484] > 0,
     \end{aligned}$$
     excluding any second zero on $[20, \infty)$.

   Consequently the unique physical internal mode $\lambda^2$ satisfies
   $$\lambda^2 \in \left(\frac{6711}{10000},\, \frac{6712}{10000}\right) = (0.6711, 0.6712), \qquad \frac{3}{4} - \lambda^2 > \frac{3}{4} - \frac{6712}{10000} = 0.0788.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
certificate: results/cert_O2.txt
-->

\begin{remark}[60-digit mpmath reference eigenvalue and threshold resonances]\label{rem:lam2-ref}
An independent $60$-digit \texttt{mpmath} shooting computation (normalized Wronskian residual $W_{\mathrm{norm}} = -3.28 \times 10^{-31}$ at $R_{\mathrm{match}} = 2$) places the internal-mode squared frequency near $\lambda^2 \approx 0.67116434993044910231$ (consistent with the numerical estimate $\lambda^2 \approx 0.67116$ reported in [GHS26, Section 4.5]), with gap $3/4 - \lambda^2 \approx 0.07883565$. Only the certified interval $(0.6711, 0.6712)$ and gap $> 0.0788$ are claimed as proved. Furthermore, our threshold proof rules out $L^2$ threshold eigenfunctions at $E_{\mathrm{th}} = 3/4$; no assertion about non-$L^2$ threshold resonances is claimed beyond the $L^2$ spectrum.
\end{remark}

Figure 1 shows the certified vortex profile $(f, h)$ alongside the potential dip $V_t^{(-1)}(2.4) < 3/4$ contrasting with the scalar $|k| = 1$ potential.

![Charge-1 gauged CP1 north vortex profile at coupling 1/2 and certified counterexample to pointwise potential positivity on the partner operator. Left: vortex angle profile approaching pi/3 and gauge factor h = 1 - a decaying exponentially past the Krawczyk matching radius 2 and counterexample radius 2.4. Right: partner k = -1 effective potential dipping strictly below the continuum edge 3/4 near r = 2.4, contrasted with the scalar |k| = 1 potential.](figures/fig1_vortex_and_potential_dip.pdf){width=98%}

<!-- audio-description
Two-panel figure of the charge-1 gauged CP1 north vortex at tau = 1/2 and the partner potential counterexample. Panel (a) plots f(r) rising monotonically from 0 toward pi/3 and h(r) = 1 - a(r) decaying from 1 toward 0, marking R_match = 2 and r = 2.4 where h is near 0.356. Panel (b) plots V_t(-1)(r) dipping into the shaded orange region below the dashed 3/4 threshold with minimum near r = 2.4 at 0.722234, while the scalar |k| = 1 potential 1/r^2 + sin^2 f(r) stays strictly above 3/4.
-->

The remainder of the paper is organized as follows. Section \ref{sec.all-channel} proves the purely analytic all-channel ($k \in \mathbb{Z}$) exclusion and multiplicity theorems on (3) and (4) (Propositions 2-4) and establishes the algebraic counterexample criteria at $r = 2.4$. Section \ref{sec.profile} constructs the origin Taylor chart, infinity Banach contraction chart, Lohner-QR integration, and 2D Krawczyk contraction (Proposition 5). Section \ref{sec.sturm} proves the Sturm bracket, Riccati concavity tail exclusion at threshold $3/4$, and Theorem \ref{thm:main} (Proposition 6). Section \ref{sec.results} tabulates all $36$ certified hex and outward-decimal enclosures, and Section \ref{sec.verification} documents the zero-`libm` C99 binary audits, $7/7$ sabotage bitmasks, `mpmath` cross-check, and zero-`sorry` Lean 4.36.0 formalization (`44` audited declarations).

# Purely analytic all-channel spectral proof {#sec.all-channel}

## Self-adjoint setting and physical mode correspondence {#sec.sa}

On $L^2((0, \infty), r\,dr)$, both $L_t^{(k)}$ in (3) and $L_\psi^{(k)}$ in (4) are defined via the Friedrichs extension of their symmetric quadratic forms starting on $C_c^\infty((0, \infty))$ and extending to the regular energy space (the $H^1$ closure in measure $r\,dr$, excluding logarithmic singular branches at $r = 0$). Explicitly, under the unitary map $(U u)(r) := r^{1/2} u(r)$ into $L^2((0, \infty), dr)$, $L_t^{(k)}$ and $L_\psi^{(k)}$ become $-d^2/dr^2 + V_{\mathrm{eff}}(r)$ with
$$\begin{aligned}
V_{\mathrm{eff}}(r) &= \begin{cases} \dfrac{(k+2)^2 - 1/4}{r^2} + O(1), & r \to 0^+ \text{ for } L_t^{(k)}, \\[6pt] \dfrac{k^2 - 1/4}{r^2} + O(1), & r \to 0^+ \text{ for } L_\psi^{(k)}, \end{cases} \\[6pt]
V_{\mathrm{eff}}(r) &= \begin{cases} \dfrac{3}{4} + \dfrac{(k+1)^2 - 1/4}{r^2} + O(e^{-\sqrt{3}\,r/2}), & r \to \infty \text{ for } L_t^{(k)}, \\[6pt] \dfrac{3}{4} + \dfrac{k^2 - 1/4}{r^2} + O(e^{-\sqrt{3}\,r/2}), & r \to \infty \text{ for } L_\psi^{(k)}. \end{cases}
\end{aligned}$$
At $r = 0$, the regular physical branch satisfies $u(r) = O(r^{|k|})$ for (4) and $u(r) = O(r^{|k+2|})$ for (3) (in particular constant $O(1)$ at $k = -2$, where $m = -1$ and $P_{-2}(0) = (-1)^2 + 2(-1)(1)(1) + 1 = 0$). For the scalar $k = 0$ channel, the effective potential $-\frac{1}{4 r^2} + O(1)$ is limit-circle at $r = 0$, where the regular Friedrichs condition $u(r) = O(1)$ (equivalently $\lim_{r \to 0^+} r u'(r) = 0$) selects the self-adjoint Friedrichs extension, and limit-point at $r = \infty$. Because both transformed inverse-square tails $\bigl((k+1)^2 - 1/4\bigr)/r^2$ and $(k^2 - 1/4)/r^2$ decay to $0$ as $r \to \infty$, $V_{\mathrm{eff}}(r) \to 3/4$ still suffices for Weyl's essential-spectrum theorem to place $\sigma_{\mathrm{ess}}(L_t^{(k)}) = \sigma_{\mathrm{ess}}(L_\psi^{(k)}) = [3/4, \infty)$ for every $k \in \mathbb{Z}$.

For the physical linearized operator of the gauged $\mathbb{C}P^1$ model in background gauge [GHS26, Theorems 3.2 and 3.4], we distinguish the augmented first-order operator $B_G$ from the infinitesimal gauge generator $G$: the gauge-fixed Hessian factorizes as $B_G^* B_G$ alongside its reversed supersymmetric partner $B_G B_G^*$, with bounded inverse/isometry between positive eigenspaces ($\lambda^2 > 0$) given by $B_G^* / \lambda$ (and $B_G / \lambda$). On positive eigenspaces of $L_\psi^{(k)}$, each scalar eigenstate $\psi$ gives a pure-gauge mode $G\psi$ and a physical fluctuation $S_1 G\psi \in \ker G^*$, leaving one physical mode per scalar eigenstate after quotienting out gauge, alongside the partner channel $L_t^{(k)}$. Independently, zero modes in the kernel correspond to vortex translations [GHS26] and sit outside the positive-energy binding count. By Fourier completeness across $k \in \mathbb{Z}$, classifying the discrete spectrum and threshold eigenvectors of $L_t^{(k)}$ and $L_\psi^{(k)}$ on $(-\infty, 3/4]$ for every $k \in \mathbb{Z}$ gives the complete physical internal-mode spectrum.

Using $\sin^2 f = 1 - c^2$ where $c := \cos f$ and $D = c - 1/2$, the shifted potentials relative to the continuum edge $3/4$ read
$$V_t^{(k)}(r) - \frac{3}{4} = \frac{P_k(r)}{r^2} - \frac{D(r)}{2}, \qquad V_\psi^{(k)}(r) - \frac{3}{4} = \frac{k^2}{r^2} - U(r), \tag{5}$$
where $U(r) := \frac{3}{4} - \sin^2 f(r) = (c(r) + \frac{1}{2}) D(r) > 0$. Integrating $h'(r) = -r D(r)$ from $0$ to $\infty$ with $h(0) = 1$ and $h(\infty) = 0$ yields the exact conservation identities
$$\begin{aligned}
\int_0^\infty r D(r)\,dr &= 1, \\
\int_0^\infty r U(r)\,dr &= \int_0^\infty r\left(c(r) + \frac{1}{2}\right) D(r)\,dr \le \frac{3}{2} \int_0^\infty r D(r)\,dr = \frac{3}{2},
\end{aligned} \tag{6}$$
since $c(r) \le 1$ implies $c(r) + 1/2 \le 3/2$.

## Partner operator (4.14) for every $k \in \mathbb{Z}$ and the $r = 2.4$ counterexample {#sec.partner}

In [GHS26, Section 4.6], potential bound states on $L_t^{(k)}$ were dismissed by checking $V_t^{(k)}(r)$ numerically on sampled radii. That pointwise hypothesis is false: for $k = -1$ ($m = 0$), $V_t^{(-1)}(r) - 3/4 = h(r)^2/r^2 - D(r)/2$ decays like $O(r^{-2} e^{-\sqrt{3} r}) - O(e^{-\sqrt{3} r / 2})$ and therefore becomes strictly negative at intermediate and large radii. Our Bogomolny factorization bypasses pointwise potential bounds completely.

```{=latex}
\begin{proposition}[All-$k$ Bogomolny positivity on Partner (4.14) and $r = 2.4$ counterexample]\label{prop:partner}
```

For the charge-$1$ north vortex $(f, h)$ solving (1):

1. **Exact Bogomolny factorization for every $k \in \mathbb{Z}$.** Set $m := k + 1$ and define
   $$B_k(r) := \begin{cases} m + h(r), & m \le 0, \\ h(r), & m > 0. \end{cases}$$
   Then $B_k'(r) = h'(r) = -r D(r)$ for all $r > 0$, $P_k(r) \ge B_k(r)^2$ pointwise on $(0, \infty)$, and for every nonzero $u$ in the Friedrichs form domain of $L_t^{(k)}$,
   $$\begin{aligned}
   Q_t^{(k)}[u] &:= \int_0^\infty \left[r |u'|^2 + \left(\frac{P_k}{r} - \frac{r D}{2}\right)|u|^2\right] dr \\
   &= \int_0^\infty \left[r\left|u' - \frac{B_k}{r}u\right|^2 + \frac{P_k - B_k^2}{r}|u|^2 + \frac{r D}{2}|u|^2\right] dr > 0.
   \end{aligned} \tag{7}$$
   Hence $\sigma_d(L_t^{(k)}) = \emptyset$ and $3/4$ is not an eigenvalue of $L_t^{(k)}$ for any $k \in \mathbb{Z}$.
2. **Certified pointwise counterexample at $r = 2.4$.** On channel $k = -1$ ($m = 0$), whenever $0 \le h(2.4) < 37/100$ and $\cos f(2.4) > 59/100$,
   $$V_t^{(-1)}(2.4) = \frac{h(2.4)^2}{(12/5)^2} + 1 - \frac{\cos f(2.4)}{2} < \frac{(37/100)^2}{144/25} + 1 - \frac{59}{200} = \frac{41977}{57600} < \frac{3}{4}.$$

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.partner
label: PROVED
certificate: results/cert_O2.txt
-->

*Proof.* For part (1), by the maximum principle on (2), $0 < h(r) < 1$ and $1/2 < c(r) = \cos f(r) < 1$ for all $r > 0$, with $D(r) = c(r) - 1/2 > 0$. If $m \le 0$, then $P_k - B_k^2 = P_k - (m + h)^2 = 2 m h (c - 1) \ge 0$ since $m \le 0$, $h > 0$, and $c - 1 < 0$. If $m > 0$, then $P_k - B_k^2 = P_k - h^2 = m^2 + 2 m h c \ge m^2 > 0$. (Both identities and inequalities are verified in Lean `partner_all_k_diff_nonneg`.)

Now take any test function $u \in C_c^\infty((0, \infty))$. Expanding $r|u' - (B_k/r)u|^2 = r|u'|^2 - 2 B_k \mathrm{Re}(\bar{u} u') + (B_k^2/r)|u|^2$ and integrating $-2 B_k \mathrm{Re}(\bar{u} u') = -(B_k |u|^2)' + B_k' |u|^2$ by parts on $(0, \infty)$ (with $B_k' = -r D$, formalized pointwise in Lean `bogomolny_integrand_identity`) yields (7). By density of $C_c^\infty((0, \infty))$ in the Friedrichs form domain for $k \ne -2$, and for $k = -2$ (where $m = -1$, $B_{-2}(0) = -1 + 1 = 0$, so $B_{-2}(r) = O(r^2)$ vanishes to second order at $r = 0$ and the boundary term $[B_{-2}|u|^2]_0^\infty = 0$ vanishes even for regular functions with $u(0) \ne 0$), (7) extends by form closure to the full Friedrichs domain $\mathcal{D}(Q_t^{(k)})$: every $u \in \mathcal{D}(Q_t^{(k)})$ satisfies $(u' - B_k u/r) \in L^2(r\,dr)$, $(P_k - B_k^2)^{1/2} r^{-1/2} u \in L^2(dr)$, and $(r D)^{1/2} u \in L^2(dr)$. Because $r D(r) > 0$ everywhere on $(0, \infty)$, any nonzero $u \in \mathcal{D}(Q_t^{(k)})$ yields $Q_t^{(k)}[u] > 0$ strictly (Lean `partner_all_k_integrand_pos`). In particular, no nonzero $u$ can satisfy $(L_t^{(k)} - E)u = 0$ for any $E \le 3/4$, ruling out both discrete eigenvalues below $3/4$ and threshold $L^2$ eigenvectors at $E = 3/4$.

For part (2), Lean (`vt_counterexample_lt_three_quarters`) verifies the algebraic implication: $0 \le h < 37/100$ and $c > 59/100$ at $r = 12/5$ imply $V_t^{(-1)}(12/5) < \frac{1369}{57600} + \frac{141}{200} = \frac{41977}{57600} < \frac{43200}{57600} = \frac{3}{4}$. $\square$

## Scalar operator (4.15) for $|k| \ge 1$ and $k = 0$ {#sec.scalar}

We now classify every scalar channel $L_\psi^{(k)}$ in (4) purely analytically.

```{=latex}
\begin{proposition}[All-channel scalar coercivity for $|k| \ge 1$]\label{prop:scalar-nz}
```

For every nonzero integer $k \in \mathbb{Z} \setminus \{0\}$ and every nonzero $u$ in the Friedrichs form domain of $L_\psi^{(k)}$, writing $Q_k[u] := \int_0^\infty (r|u'|^2 + \frac{k^2}{r}|u|^2)\,dr > 0$,
$$2|k| \sup_{r > 0} |u(r)|^2 \le Q_k[u], \qquad \int_0^\infty r U(r) |u(r)|^2\,dr \le \frac{3}{4|k|} Q_k[u], \tag{8}$$
and therefore the shifted quadratic form satisfies
$$Q_\psi^{(k)}[u] := Q_k[u] - \int_0^\infty r U(r)|u(r)|^2\,dr \ge \left(1 - \frac{3}{4|k|}\right) Q_k[u] \ge \frac{1}{4} Q_k[u] > 0.$$
Hence $\sigma_d(L_\psi^{(k)}) = \emptyset$ and $3/4$ is not an eigenvalue of $L_\psi^{(k)}$ for any $|k| \ge 1$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.scalar_nz
label: PROVED
certificate: results/cert_O2.txt
-->

*Proof.* For any $u \in C_c^\infty((0, \infty))$, change variables to $t := \log r \in (-\infty, \infty)$, so $r\,dr$ and $d/dr$ transform $Q_k[u]$ into $\int_{-\infty}^\infty (|u_t|^2 + k^2 |u|^2)\,dt$. For any fixed $t_0 \in \mathbb{R}$, integrating $\pm(|u|^2)_t = \pm 2\mathrm{Re}(\bar{u} u_t)$ over $(-\infty, t_0]$ and $[t_0, \infty)$ and applying the completing-the-square inequality $2|k||u||u_t| \le |u_t|^2 + k^2 |u|^2$ (Lean `completing_square_two_mul_le`) yields
$$|u(t_0)|^2 \le \frac{1}{|k|} \int_{-\infty}^{t_0} (|u_t|^2 + k^2 |u|^2)\,dt \quad \text{and} \quad |u(t_0)|^2 \le \frac{1}{|k|} \int_{t_0}^\infty (|u_t|^2 + k^2 |u|^2)\,dt.$$
Adding the two inequalities gives $2|u(t_0)|^2 \le \frac{1}{|k|} Q_k[u]$, hence $2|k|\,|u(r_0)|^2 \le Q_k[u]$ for every $r_0 > 0$, proving the first bound in (8) (and by form closure for every $u$ in the Friedrichs domain). Combining with $\int_0^\infty r U(r)\,dr \le 3/2$ from (6) yields
$$\int_0^\infty r U(r) |u(r)|^2\,dr \le \left(\sup_{r > 0} |u(r)|^2\right) \int_0^\infty r U(r)\,dr \le \frac{Q_k[u]}{2|k|} \cdot \frac{3}{2} = \frac{3}{4|k|} Q_k[u],$$
so $Q_\psi^{(k)}[u] \ge (1 - \frac{3}{4|k|}) Q_k[u] \ge \frac{1}{4} Q_k[u] > 0$ (Lean `scalar_nonzero_k_coercive`). Thus no bound state or threshold eigenfunction exists for any $|k| \ge 1$. $\square$

For the remaining channel $k = 0$, positivity cannot hold on the full space because [GHS26, Theorem 3.4] proves at least one bound state exists below $3/4$. We isolate a single codimension-$1$ boundary condition at $R = 11/5$ on which the shifted form is strictly positive.

```{=latex}
\begin{proposition}[Codimension-$1$ positivity and exact multiplicity $1$ for scalar $k = 0$]\label{prop:scalar-zero}
```

Set $R := 11/5$ and consider the codimension-$1$ closed subspace $\mathcal{H}_0 := \{u \in \mathcal{D}(Q_\psi^{(0)}) : u(R) = 0\}$ of the Friedrichs form domain of $L_\psi^{(0)}$. Write $Q_{\mathrm{in}}[u] := \int_0^R r |u'(r)|^2\,dr$ and $Q_{\mathrm{out}}[u] := \int_R^\infty r |u'(r)|^2\,dr$. Then:

1. For every $u \in \mathcal{H}_0$, point evaluation satisfies $|u(r)|^2 \le |\log(r/R)|\,Q_{\mathrm{in}}[u]$ on $(0, R]$ and $|u(r)|^2 \le \log(r/R)\,Q_{\mathrm{out}}[u]$ on $[R, \infty)$.
2. The inner and outer logarithmic moments satisfy
   $$\begin{aligned}
   M_{\mathrm{in}} &:= \int_0^R r U(r) \log\frac{R}{r}\,dr \le \frac{3 R^2}{16} = \frac{363}{400} < 1, \\
   M_{\mathrm{out}} &:= \int_R^\infty r U(r) \log\frac{r}{R}\,dr \le \frac{3}{2} y(R) < 1.
   \end{aligned}$$
3. Consequently $Q_\psi^{(0)}[u] \ge (1 - \frac{363}{400}) Q_{\mathrm{in}}[u] + (1 - M_{\mathrm{out}}) Q_{\mathrm{out}}[u] > 0$ for every nonzero $u \in \mathcal{H}_0$. Combining with [GHS26, Theorem 3.4], $L_\psi^{(0)}$ has **exact simple multiplicity $1$** below $3/4$ and **zero** threshold eigenfunctions at $3/4$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.scalar_zero
label: PROVED
certificate: results/cert_O2.txt
-->

*Proof.* For part (1), any $u \in \mathcal{H}_0$ is locally absolutely continuous on $(0, \infty)$ with $u(R) = 0$. For $0 < r < R$, Cauchy-Schwarz gives
$$|u(r)|^2 = \left|\int_r^R u'(s)\,ds\right|^2 \le \left(\int_r^R \frac{ds}{s}\right) \left(\int_r^R s |u'(s)|^2\,ds\right) \le \log\frac{R}{r}\,Q_{\mathrm{in}}[u],$$
and identically $|u(r)|^2 \le \log(r/R)\,Q_{\mathrm{out}}[u]$ for $r > R$.

For part (2), since $U(r) = (c(r) + 1/2)(c(r) - 1/2) \le (3/2)(1/2) = 3/4$ pointwise on $(0, R]$, integrating by parts yields
$$M_{\mathrm{in}} \le \frac{3}{4} \int_0^R r \log\frac{R}{r}\,dr = \frac{3}{4} \cdot \frac{R^2}{4} = \frac{3 R^2}{16} = \frac{3 \cdot 121}{16 \cdot 25} = \frac{363}{400} < 1$$
(Lean `codim1_inner_moment_lt_one`). For the outer moment, using $U(r) \le (3/2) D(r)$ and $r D(r) = -h'(r)$ with $h'(r) = -(r y'(r))'$, integrating by parts on $[R, \infty)$ (where $y(r)$ and $r y'(r) \log(r/R)$ vanish as $r \to \infty$ by exponential decay of $y$) gives
$$M_{\mathrm{out}} \le \frac{3}{2} \int_R^\infty (-h'(r)) \log\frac{r}{R}\,dr = \frac{3}{2} \int_R^\infty \frac{h(r)}{r}\,dr = \frac{3}{2} \int_R^\infty (-y'(r))\,dr = \frac{3}{2} y(R).$$
To prove $y(R) < 2/3$ purely analytically, observe from (2) that $y'(r) = -h(r)/r < 0$ and $h(r) \in (0, 1)$, so $|y'(R)| < 1/R$ and $y''(r) = F(y(r)) - y'(r)/r > F(y(r))$ on $(0, \infty)$. Multiplying $y''(r) > F(y(r))$ by $-y'(r) > 0$ and integrating from $R$ to $\infty$ (where $y(\infty) = y'(\infty) = 0$) gives
$$\frac{1}{R^2} > y'(R)^2 > 2 \int_0^{y(R)} F(s)\,ds.$$
Since $F(0) = 0$ and $F''(s) < 0$ ($F$ is strictly concave on $[0, \infty)$: $F(s) = \frac{1}{2} - \frac{2}{3 e^{2s} + 1}$ has $F'(s) = \frac{12 e^{2s}}{(3 e^{2s} + 1)^2} > 0$ and $F''(s) = \frac{24 e^{2s}(1 - 3 e^{2s})}{(3 e^{2s} + 1)^3} < 0$), concavity implies $2 \int_0^Y F(s)\,ds \ge Y F(Y)$ for every $Y \ge 0$. Furthermore, truncating the Taylor series of $e^{4/3}$ at degree $3$ gives
$$e^{4/3} > 1 + \frac{4}{3} + \frac{16}{18} + \frac{64}{162} = \frac{293}{81} > \frac{7}{2}$$
(Lean `exp_four_thirds_taylor_gt_seven_halves`), so $e^{-4/3} < 2/7$ and by antitonicity of $u \mapsto 3(1 - u)/(6 + 2u)$ (Lean `F_taubes_u_antitone` and `codim1_outer_moment_lt_one`),
$$\frac{2}{3} F\left(\frac{2}{3}\right) > \frac{2}{3} \cdot \frac{3(1 - 2/7)}{6 + 4/7} = \frac{2}{3} \cdot \frac{15}{46} = \frac{5}{23} > \frac{25}{121} = \frac{1}{R^2}.$$
Because $Y \mapsto Y F(Y)$ is strictly increasing on $[0, \infty)$ and $y(R) F(y(R)) < 1/R^2 = 25/121$, we must have $y(R) < 2/3$, hence $M_{\mathrm{out}} \le \frac{3}{2} y(R) < 1$.

For part (3), $Q_\psi^{(0)}[u] \ge (1 - \frac{363}{400}) Q_{\mathrm{in}}[u] + (1 - M_{\mathrm{out}}) Q_{\mathrm{out}}[u] > 0$ for every nonzero $u \in \mathcal{H}_0$ (Lean `codim1_shifted_form_pos`). If $L_\psi^{(0)}$ had two linearly independent eigenfunctions $u_1, u_2$ with eigenvalues $\le 3/4$ (whether two bound states below $3/4$, a multiplicity-$2$ eigenvalue, or one bound state below $3/4$ and one threshold eigenfunction at $3/4$), a nontrivial linear combination $u = c_1 u_1 + c_2 u_2 \ne 0$ would satisfy $u(R) = 0$ (hence $u \in \mathcal{H}_0$) and $Q_\psi^{(0)}[u] \le 0$ (note that a pure threshold vector also gives equality; nonpositivity $Q_\psi^{(0)}[u] \le 0$ suffices), contradicting $Q_\psi^{(0)}[u] > 0$. By [GHS26, Theorem 3.4], at least one eigenvalue lies strictly below $3/4$; hence $L_\psi^{(0)}$ has exact simple multiplicity $1$ below $3/4$ and $0$ threshold eigenfunctions at $3/4$. $\square$

# Certified profile enclosure $(A^*, q^*)$ {#sec.profile}

To pass from qualitative existence to tight verified numerical enclosures of $(A^*, q^*)$ and the counterexample $V_t^{(-1)}(2.4) < 3/4$, our zero-`libm` C99 certifier (`code/cert_cp1_vortex.c`, `code/cp1_interval.h`) patches four rigorous charts at $R_{\mathrm{match}} = 2.0$:

1. **Origin Taylor majorant chart $[0, r_0]$ ($r_0 = 0.2$, $R_d = 0.6$, degree $36$).** Writing $f(r) = \sum_{n=1}^\infty c_n r^n$ and $h(r) = \sum_{n=0}^\infty h_n r^n$ ($h_0 = 1$, $c_1 = A$), the Cauchy-product recurrences for $\sin f, \cos f$ yield $n h_n = -(\cos f)_{n-2} + \frac{1}{2}\delta_{n,2}$ ($n \ge 2$) and $(n - 1)c_n = (\sin f)_{n,\mathrm{known}} + \sum_{j=1}^n h_j (\sin f)_{n-j}$ ($n \ge 2$), along with their exact $A$-derivatives $\partial_A c_n, \partial_A h_n$. With $U = 1$, $z = U R_d = R_d$, and $V = \frac{1}{4} + \frac{1}{2}(\cosh z - 1)$, we close the recurrences by a weighted absolute coefficient induction on the complex disk $|A' - A| \le 0.05$: assuming $\sum_{k=1}^{n-1} |c_k| R_d^{k-1} < U$ and $\sum_{k=2}^{n-1} |h_k| R_d^{k-2} \le V$ for a finite prefix, absolute Cauchy-product bounds on $\sin f - f$ and $\cos f - 1$ give $\sum_{m=1}^{n-1} |(\cos f)_m| R_d^m \le \cosh z - 1$, $\sum_{m=1}^{n-1} |(\sin f)_m| R_d^m \le \sinh z$, and $\sum_{m=2}^{n} |(\sin f)_{m,\mathrm{known}}| R_d^m \le \sinh z - z$. Because $h_2 = -1/4$ and $1/n \le 1/2$ for $n \ge 3$, $\sum_{k=2}^n |h_k| R_d^{k-2} \le \frac{1}{4} + \frac{1}{2}(\cosh z - 1) = V$, and dividing the $c_k$ recurrence by $k - 1 \ge 1$ yields
   $$\sum_{k=1}^n |c_k(A')| R_d^{k-1} \le |A| + 0.05 + R_d\left(V\sinh z + \frac{\sinh z - z}{R_d^2}\right).$$
   Verifying that the right-hand side is strictly $< 1 = U$ in `origin_taylor_bogo` closes the induction for all $n \ge 1$, giving $\sum_{n=1}^\infty |c_n| R_d^{n-1} < 1$ and $\sum_{n=2}^\infty |h_n| R_d^{n-2} \le V$ on $|A' - A| \le 0.05$. In particular, $|c_n| \le R_d^{1-n}$ and $|h_n| \le V R_d^{2-n}$ for every $n$, so the truncation remainders beyond degree $N = 36$ at $r_0 = 0.2$ are bounded geometrically by $R_d (r_0/R_d)^{37}/(1 - r_0/R_d)$ for $f$ and $V R_d^2 (r_0/R_d)^{37}/(1 - r_0/R_d)$ for $h$, while Cauchy's integral formula on $|A' - A| = 0.05$ bounds the $A$-derivative remainders by $20\times$ these tails. Similarly, for $\psi(r; E) = \sum_{n=0}^\infty p_n r^n$ ($p_0 = 1$, $p_1 = 0$, $n^2 p_n = \sum_{j=0}^{n-2} (\sin^2 f)_j p_{n-2-j} - E p_{n-2}$), since $\sum_{j \ge 0} |(\sin^2 f)_j| R_d^j \le \sinh^2 R_d$ and $n^2 \ge 4$ for $n \ge 2$, verifying $1 + (\sinh^2 R_d + |E|) M_\psi R_d^2 / 4 < M_\psi$ with $M_\psi = 6/5$ closes the induction $\sum_{n=0}^\infty |p_n| R_d^n < M_\psi$, bounding $|p_n| \le M_\psi R_d^{-n}$, the tail of $\psi$ and $w = r \psi'$, and certifying $\psi(r; E) > 0$ throughout $[0, 0.2]$.
2. **Infinity Banach contraction chart $[12, \infty)$ and anchor $R_{\mathrm{tail}} = 20$.** Linearizing (2) around $y = 0$ gives $\Delta y - \mu^2 y = g(y) := F(y) - \frac{3}{4} y$ ($\mu := \sqrt{3}/2$), where $F''(y) = 24 u(u - 3)/(3 + u)^3$ ($u := e^{-2y} \in (0, 1]$, strictly negative on $(0, 1]$) achieves $\max_{u \in (0, 1]} |F''| = \frac{4\sqrt{3}}{9} < \frac{4}{5}$ at $u = 6 - 3\sqrt{3}$, so $g(y) \le 0$, $|g'(y)| \le \frac{4}{5} y$, and $|g(y)| \le \frac{2}{5} y^2$ for all $y \ge 0$. Set the linear tail profiles
   $$y_{\mathrm{lin}}(r; q) := \frac{q}{2\pi \mu} K_0(\mu r), \qquad h_{\mathrm{lin}}(r; q) := -r y_{\mathrm{lin}}'(r; q) = \mu r \cdot \frac{q}{2\pi \mu} K_1(\mu r) = \frac{q}{2\pi} r K_1(\mu r).$$
   Using the Wronskian $I_0(z) K_1(z) + I_1(z) K_0(z) = 1/z$, variation of parameters casts any decaying solution $y(r) \sim y_{\mathrm{lin}}(r; q)$ on $[R, \infty)$ as the fixed point of
   $$\begin{aligned}
   T_q(y)(r) &:= y_{\mathrm{lin}}(r; q) + \mathcal{K}(y)(r), \\
   \mathcal{K}(y)(r) &:= \int_r^\infty s \bigl[K_0(\mu r) I_0(\mu s) - I_0(\mu r) K_0(\mu s)\bigr] g(y(s))\,ds.
   \end{aligned}$$
   Endow $C([R, \infty))$ with the weighted norm $\|u\|_w := \sup_{r \ge R} |u(r)| / K_0(\mu r)$ and consider the closed invariant set $\mathcal{S}_R := \{y \in C([R, \infty)) : 0 \le y(r) \le y_{\mathrm{lin}}(r; q)\}$. For $z = \mu r \ge 10$, four elementary kernel bounds hold: (a) from the Riccati ODE $(I_1/I_0)' = 1 - \frac{1}{z}(I_1/I_0) - (I_1/I_0)^2$ (staying above $1 - 1/z$ for $z \ge 1$) and $K_1(z) > K_0(z)$ inserted into the Wronskian, $z I_0(z) K_0(z) \le \frac{z}{2z - 1} =: C_{\mathrm{ik}}(z) < 1$ (decreasing in $z$); (b) from the Riccati ODE $(K_1/K_0)' = (K_1/K_0)^2 - \frac{1}{z}(K_1/K_0) - 1$, the upper ratio barrier $b(z) := 1 + \frac{1}{2z}$ satisfies $(K_1/K_0)' - b'(z) = \frac{1}{4z^2} > 0$ at $K_1/K_0 = b(z)$ while the asymptotic expansion $K_1(z)/K_0(z) = 1 + \frac{1}{2z} - \frac{1}{8z^2} + O(z^{-3})$ places the ratio below $b(z)$ at infinity, so it cannot cross back down and $K_1(z)/K_0(z) \le 1 + \frac{1}{2z} =: C_{k10}(z)$; (c) $-K_0' = K_1 > K_0$ gives $\int_{z_0}^\infty K_0(z)\,dz \le K_0(z_0)$; and (d) $0 \le K_0(\mu r) I_0(\mu s) - I_0(\mu r) K_0(\mu s) \le K_0(\mu r) I_0(\mu s)$ for $s \ge r$. Since $g \le 0$ and the kernel is nonnegative, every $y \in \mathcal{S}_R$ satisfies $T_q(y)(r) \le y_{\mathrm{lin}}(r; q)$ and
   $$|T_q(y)(r) - y_{\mathrm{lin}}(r; q)| \le \frac{2}{5} \frac{C_{\mathrm{ik}}(\mu r)}{\mu^2} y_{\mathrm{lin}}(r; q)^2 =: D_y(r) < y_{\mathrm{lin}}(r; q),$$
   so $T_q(\mathcal{S}_R) \subset \mathcal{S}_R$. For $y_1, y_2 \in \mathcal{S}_R$, $|g(y_1) - g(y_2)| \le \frac{4}{5} y_{\mathrm{lin}} |y_1 - y_2|$ yields $\|T_q(y_1) - T_q(y_2)\|_w \le \kappa_{\mathrm{tail}}(R) \|y_1 - y_2\|_w$ with contraction constant $\kappa_{\mathrm{tail}}(R) := \frac{16}{15} \frac{q}{2\pi\mu} K_0(\mu R)$ (using $\frac{4}{5\mu^2} = \frac{16}{15}$ and $C_{\mathrm{ik}}(\mu R) < 1$). At $R = 12$ ($\mu R = 6\sqrt{3} > 10$),
   $$\kappa_{\mathrm{tail}}(12) \in [1.7761303243336208 \times 10^{-5},\, 1.7761765352401096 \times 10^{-5}] < 1,$$
   establishing existence and uniqueness of the decaying tail solution on $[12, \infty)$. Differentiating $y = T_q(y)$ with respect to $r$ gives $h(r) = h_{\mathrm{lin}}(r; q) + \mu r \int_r^\infty s [I_1(\mu r) K_0(\mu s) + K_1(\mu r) I_0(\mu s)] g(y(s))\,ds \le h_{\mathrm{lin}}(r; q)$ (as the kernel is positive and $g \le 0$); using $I_1(z) < I_0(z)$ and monotonicity of $I_0, K_0$ gives $I_1(z) K_0(\mu s) + K_1(z) I_0(\mu s) \le (1 + C_{k10}(z)) K_0(z) I_0(\mu s)$, whence $0 \le h_{\mathrm{lin}}(r; q) - h(r) \le D_h(r) := \mu r \cdot \frac{2}{5} \frac{C_{\mathrm{ik}}(\mu r)}{\mu^2}(C_{k10}(\mu r) + 1) y_{\mathrm{lin}}(r; q)^2$. At $R_{\mathrm{tail}} = 20$, we evaluate $K_0, K_1$ via their $n = 28$ asymptotic series (`ibesselk01_asymp`) with exact Olver alternating remainder, enclosing $y \in [y_{\mathrm{lin}} - D_y, y_{\mathrm{lin}}]$, $h \in [h_{\mathrm{lin}} - D_h, h_{\mathrm{lin}}]$, and $\delta = 2\arctan(\sqrt{3}(1 - e^{-y})/(3 + e^{-y}))$. Finally, differentiating the fixed-point equation with respect to $q$ gives $v := \partial_q y = v_{\mathrm{lin}} + D\mathcal{K}(y) v$ ($v_{\mathrm{lin}} = K_0(\mu r)/(2\pi\mu)$) with $\|D\mathcal{K}(y)\|_{w\to w} \le \kappa_{\mathrm{tail}}(R)$, so $\|v - v_{\mathrm{lin}}\|_w \le \mathrm{rel}(R) \|v_{\mathrm{lin}}\|_w$ where $\mathrm{rel}(R) := \kappa_{\mathrm{tail}}(R)/(1 - \kappa_{\mathrm{tail}}(R))$; hence $\partial_q \delta = \sin(\pi/3 - \delta)\,\partial_q y$ with $\partial_q y(20; q) \in \frac{K_0(20\mu)}{2\pi\mu}(1 \pm \mathrm{rel}(20))$ ($\mathrm{rel}(20) \approx 1.354 \times 10^{-8}$), while differentiating in $r$ gives $|\partial_q h(20; q) - h_{\mathrm{lin},q}(20)| / h_{\mathrm{lin},q}(20) \le \frac{K_0(20\mu)}{K_1(20\mu)}(1 + C_{k10}(20\mu)) C_{\mathrm{ik}}(20\mu)\,\mathrm{rel}(20) < 3\,\mathrm{rel}(20) \approx 4.062 \times 10^{-8}$ (since $K_0 < K_1$, $1 + C_{k10} \le 2.05$, and $C_{\mathrm{ik}} < 1$), matching `cert_cp1_vortex.c` lines 982-989.
3. **Zero-cancellation Lohner-QR integration.** From $r = 20$ backward to $r = 2$ ($440$ steps on $[20, 2.4]$ plus $20$ steps on $[2.4, 2]$) we integrate (1) in zero-cancellation coordinates $(\delta, h)$ using a degree-$18$ Lohner parallelepiped Taylor method [Loh87] with Picard coarse enclosures and degree-$19$ Lagrange remainders, and forward from $r_0 = 0.2$ to $r = 2$ in $90$ steps, verifying $0 < f(r) < \pi/3$ and $0 < h(r) < 1$ on every step box.

Combining these three charts at $R_{\mathrm{match}} = 2.0$ yields the 2D Krawczyk localization and counterexample bounds stated below.

```{=latex}
\begin{proposition}[2D Krawczyk profile certification and $r = 2.4$ counterexample]\label{prop:krawczyk}
```

Starting from the candidate box $(A_0, q_0) = [0.66563524 \pm 10^{-5}] \times [7.6872914 \pm 10^{-4}]$, the 2D interval Krawczyk operator for
$$F(A, q) := \bigl(\pi/3 - f_L(2; A) - \delta_R(2; q),\, h_L(2; A) - h_R(2; q)\bigr)^T$$
contracts strictly into itself for $3$ iterations, proving existence and local uniqueness of a solution $(A^*, q^*)$ inside the boxes of Theorem \ref{thm:main}, and certifying at $r = 2.4$ that $h(2.4) < 0.37$, $\cos f(2.4) > 0.59$, and $V_t^{(-1)}(2.4) < 3/4$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.krawczyk
label: PROVED
certificate: results/cert_O2.txt
-->

*Proof.* At each Krawczyk pass on $X = [A] \times [q]$, the certifier encloses $F(\mathrm{mid}(X))$ and the interval Jacobian $DF(X)$ via coupled variational Lohner integration of $(\partial_A f_L, \partial_A h_L)$ and $(\partial_q \delta_R, \partial_q h_R)$, preconditions with $Y \approx DF(\mathrm{mid}(X))^{-1}$, and verifies strict interior inclusion $K(X) \subset \mathrm{int}(X)$ (`icontained_strict` on $3$ successive iterations) [Moo66; Tuc11]. Recording the backward Lohner trajectory $(B_\delta, B_h)$ across $[2, 20]$ yields the step-boundary enclosure at $r = 2.4 = 12/5$, where $h(2.4) \le 0.35639313122780531 < 0.37$, $\cos f(2.4) \ge 0.59963412613692668 > 0.59$, and $V_t^{(-1)}(2.4) \le 0.72223433692916861 < 3/4$. $\square$

# Sturm oscillation bracket and threshold Riccati tail {#sec.sturm}

To pin down the unique internal-mode eigenvalue $\lambda^2$ of $L_\psi^{(0)}$ inside $(0.6711, 0.6712)$ and certify that no second mode enters at or below threshold $3/4$, we integrate the coupled $(\psi, w := r \psi')$ system $\psi' = w/r$, $w' = r(\sin^2 f(r) - E)\psi$ over $[0.2, 20]$ along the certified Krawczyk profile box $(A^*, q^*)$ using the recorded Lohner background trajectory.

```{=latex}
\begin{proposition}[Scalar $k = 0$ Sturm oscillation and Riccati concavity tail at $E_{\mathrm{th}} = 3/4$]\label{prop:sturm-riccati}
```

For the regular solution $\psi(r; E)$ ($\psi(0) = 1$, $\psi'(0) = 0$) of $(L_\psi^{(0)} - E)\psi = 0$ propagated over the certified $(A^*, q^*)$ enclosure:

1. **Lower bracket $E_{\mathrm{lo}} = 6711/10000$.** $\psi(r; E_{\mathrm{lo}}) > 0$ on $[0, 20]$, $w(20; E_{\mathrm{lo}}) > 0$, and $\sin^2 f(20) > E_{\mathrm{lo}}$; since $f$ increases to $\pi/3$ on $[20, \infty)$, $\sin^2 f(r) - E_{\mathrm{lo}} > 0$ on $[20, \infty)$, forcing $(r \psi')' > 0$ and $\psi(r; E_{\mathrm{lo}}) \ge \psi(20; E_{\mathrm{lo}}) > 0$ for all $r \ge 20$ (hence $0$ zeros on $(0, \infty)$ and $\psi(\cdot; E_{\mathrm{lo}}) \notin L^2(r\,dr)$).
2. **Upper bracket $E_{\mathrm{hi}} = 6712/10000$.** $\psi(r; E_{\mathrm{hi}})$ has **exactly $1$** simple zero $r_1(E_{\mathrm{hi}}) \in [17.605624999999996,\, 17.605937500000004]$ on $(0, 20]$, with $\psi(20; E_{\mathrm{hi}}) < 0$ and $w(20; E_{\mathrm{hi}}) < 0$.
3. **Threshold $E_{\mathrm{th}} = 3/4$ Riccati concavity tail.** $\psi(r; 3/4)$ has $1$ simple zero $r_1(3/4) \in [4.6643261718750004,\, 4.6643359375000105]$ on $(0, 20]$ with $\psi(20; 3/4) < 0$, $w(20; 3/4) < 0$, and $\sigma_* := w(20; 3/4)/\psi(20; 3/4) > 0.68421$. Setting $\mu_t := \sqrt{3/4 - \frac{4}{5} y(20)}$ and $C_{\mathrm{pot}} := \frac{3}{4}(1 + \frac{3}{4} y(20)) y(20)$, define
   $$I_0 := C_{\mathrm{pot}}\left(\frac{20}{\mu_t} + \frac{1}{\mu_t^2}\right), \qquad I_1 := C_{\mathrm{pot}}\left(\frac{1}{\mu_t^2} + \frac{2}{20\,\mu_t^3}\right).$$
   Then $\sigma_*(1 - I_1) - I_0 > 0.68421 > 0$, so $\psi'(r; 3/4) < 0$ and $\psi(r; 3/4) \le \psi(20; 3/4) < 0$ for all $r \ge 20$. Thus $\psi(\cdot; 3/4)$ has exact zero count $N(3/4) = 1$ on $(0, \infty)$ and is not in $L^2((0, \infty), r\,dr)$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.sturm_riccati
label: PROVED
certificate: results/cert_O2.txt
-->

*Proof.* Parts (1) and (2) follow directly from the degree-$18$ Lohner-QR integration and root-isolation checks in `cert_cp1_vortex.c`: on every non-crossing step, the step enclosure stays bounded away from $0$, and on the unique zero step for $E_{\mathrm{hi}}$ (and $E_{\mathrm{th}}$), opposite signs at endpoints plus a sign-definite derivative $w(r)$ guarantee a unique simple root refined by up to $48$ interval bisections with early exit once the midpoint enclosure straddles zero (terminating after $7$ halvings of the $0.04$ step width for $E_{\mathrm{hi}}$ and $12$ halvings for $E_{\mathrm{th}}$). On $[20, \infty)$ at $E_{\mathrm{lo}}$, $f'(r) > 0$ implies $\sin^2 f(r) \ge \sin^2 f(20) > E_{\mathrm{lo}}$, so $w'(r) = r(\sin^2 f(r) - E_{\mathrm{lo}})\psi > 0$ as long as $\psi > 0$, keeping $w(r) > w(20) > 0$ and $\psi(r) > \psi(20) > 0$ for all $r \ge 20$.

For part (3), write $\phi(r) := -\psi(r; 3/4)$, so $\phi(20) > 0$, $20 \phi'(20)/\phi(20) = \sigma_* > 0$, and $(r \phi')' = -r U(r) \phi$. In the Taubes variable $y(r)$ from (2), $4(1 - e^{-2y}) \le y(6 + 2e^{-2y})$ for all $y \ge 0$ (as $g(y) = 4 - 6y - (4 + 2y)e^{-2y}$ has $g(0) = 0$ and $g'(y) = -6 + (6 + 4y)e^{-2y} < 0$), hence $F(y) \le \frac{3}{4} y$ and $c + \frac{1}{2} = 1 + F(y) \le 1 + \frac{3}{4} y$. Meanwhile, $1 - e^{-2y} \ge 2y - 2y^2$ and $6 + 2e^{-2y} \le 8$ give $F(y) \ge \frac{3}{4}(1 - y)y \ge \mu_t^2 y$ on $[20, \infty)$ (where $y(r) \le y(20)$). Since $y'(r) = -h(r)/r < 0$, (2) yields $y''(r) > F(y(r)) \ge \mu_t^2 y(r)$ on $[20, \infty)$ with $y(\infty) = 0$. Comparing with $z(r) := y(20) e^{-\mu_t(r - 20)}$ via the maximum principle on $[20, \infty)$ gives $y(r) \le y(20) e^{-\mu_t(r - 20)}$, whence $U(r) = (1 + F(y)) F(y) \le C_{\mathrm{pot}} e^{-\mu_t(r - 20)}$ for all $r \ge 20$.

Now suppose for contradiction that $\phi'$ first vanishes at some $r_* > 20$. On $[20, r_*)$, $\phi(r) > 0$ and $(r \phi')' = -r U(r) \phi(r) < 0$, so $r \phi'(r)$ decreases strictly from $20\phi'(20)$ to $0$. In log-radius $t = \log(r/20)$, $\phi_{tt} = r(r\phi')' < 0$ (concavity), hence $\phi(r) \le \phi(20)\bigl(1 + \sigma_*\log(r/20)\bigr) \le \phi(20)\bigl(1 + \sigma_*(r - 20)/20\bigr)$ on $[20, r_*]$. Integrating $(r\phi')'$ from $20$ to $r_*$ and substituting $x = s - 20 \ge 0$ gives
$$0 = r_* \phi'(r_*) = 20 \phi'(20) - \int_{20}^{r_*} s U(s) \phi(s)\,ds > \phi(20)\bigl[\sigma_*(1 - I_1) - I_0\bigr] > 0,$$
contradicting the certified inequality $\sigma_*(1 - I_1) - I_0 > 0$ (formalized in Lean `concavity_tail_deriv_pos`). Thus $\phi'(r) > 0$ and $\phi(r) \ge \phi(20) > 0$ for all $r \ge 20$, so $\psi(r; 3/4) = -\phi(r) < 0$ never vanishes again on $[20, \infty)$ and is non-$L^2$. $\square$

*Proof of Theorem \ref{thm:main}.* Part (1) is proved in Proposition \ref{prop:krawczyk}, part (2) in Proposition \ref{prop:partner}, and part (3) in Propositions \ref{prop:scalar-nz} and \ref{prop:scalar-zero}. For part (4), on $L_\psi^{(0)}$ (which is limit-circle at $r = 0$, selected by the regular Friedrichs condition $u(r) = O(1)$, and limit-point at $r = \infty$, with exact simple multiplicity $1$ below $3/4$ and $0$ threshold eigenfunctions by Proposition \ref{prop:scalar-zero}), Sturm oscillation theory [RS78] gives $\lambda^2 > E_{\mathrm{lo}}$ because $\psi(\cdot; E_{\mathrm{lo}})$ has $0$ zeros on $(0, \infty)$ and is non-$L^2$, and $\lambda^2 < E_{\mathrm{hi}}$ because $\psi(\cdot; E_{\mathrm{hi}})$ has $1$ zero on $(0, 20]$ (Proposition \ref{prop:sturm-riccati}; formalized in Lean `scalar_k0_bracket_and_gap` and `gauged_cp1_all_channel_assembly`). Hence $\lambda^2 \in (6711/10000, 6712/10000)$ and $3/4 - \lambda^2 > 788/10000 = 0.0788$. $\square$

Figure 2 illustrates the Sturm oscillation separation between $E_{\mathrm{lo}} = 0.6711$ and $E_{\mathrm{hi}} = 0.6712$ alongside the threshold $E_{\mathrm{th}} = 3/4$ Riccati positivity tail.

![Scalar k = 0 Sturm oscillation bracket and threshold Riccati positivity tail. Left: normalized radial modes at E_lo = 0.6711 (0 zeros, positive at r = 20), E_hi = 0.6712 (1 simple zero near 17.61, magnified in the inset), and E_th = 3/4 (1 simple zero near 4.664). Right: threshold Riccati ratio sigma(r; 3/4) = r psi'(r)/psi(r) staying strictly positive past r = 20 with certified concavity margin > 0.68421.](figures/fig2_sturm_bracket_and_spectrum.pdf){width=98%}

<!-- audio-description
Two-panel figure of the scalar k = 0 Sturm bracket and threshold Riccati tail. Panel (a) shows psi(r; E) on [0, 20]: the blue E_lo = 0.6711 curve stays strictly positive, the dashed orange E_hi = 0.6712 curve crosses zero once at r_1 near 17.61 (magnified in an inset for [12, 20]), and the green dash-dot E_th = 3/4 curve crosses zero once at r_1 near 4.664. Panel (b) shows sigma(r; 3/4) decreasing smoothly toward 0.68421 at r = 20 with the concavity tail annotation indicating zero crossings on [20, infinity).
-->

Having closed the entire all-channel spectrum and Sturm-Riccati bracket, we tabulate all $36$ certified quantities alongside the $60$-digit `mpmath` reference run.

# Certified bounds and multi-verifier concordance {#sec.results}

Table 1 collects the main outward-rounded decimal enclosures from `results/cert_O2.txt` (verified to contain every exact binary64 hex bound by `code/check_outward_decimals.py`), together with the independent $60$-digit `mpmath` cross-check values from `code/check_mpmath.py` (`match diff = (1.264e-33, 3.969e-33)` at $R_{\mathrm{match}} = 2$).

```{=latex}
\begingroup\footnotesize\setlength{\tabcolsep}{4pt}
```

| Quantity | Certified decimal interval (outward) | `mpmath` (60-digit ref.) |
|:-------------------|:---------------------------------------------------------------:|:-------------------------:|
| $A^*$ | $[0.66563524203088675,\, 0.66563524301220256]$ | $0.665635242521544804$ |
| $q^*$ | $[7.6872913595325078,\, 7.687291405194519]$ | $7.687291386023618354$ |
| $f_L(2.0)$ | $[0.86938544307416343,\, 0.86938544452835521]$ | $0.8693854438012593$ |
| $h_L(2.0)$ | $[0.46238583160458346,\, 0.46238583295640956]$ | $0.4623858322804965$ |
| $\delta_R(2.0)$ | $[0.17781210639246572,\, 0.17781210839821452]$ | $0.1778121077109038$ |
| $h_R(2.0)$ | $[0.46238582957688001,\, 0.46238583498411052]$ | $0.4623858322804965$ |
| $\partial_A f_L(2.0)$ | $[1.4536544895286751,\, 1.4536545056938786]$ | $1.453654497611275$ |
| $\partial_A h_L(2.0)$ | $[1.3512409938024478,\, 1.3512410115961529]$ | $1.351241002699298$ |
| $\partial_q \delta_R(2.0)$ | $[0.021003753685284762,\, 0.021003755888022426]$ | $0.02100375465680565$ |
| $\partial_q h_R(2.0)$ | $[0.056625460363619227,\, 0.05662546620148766]$ | $0.05662546293248745$ |
| $y(12.0)$ | $[1.6651144112646807\mathrm{e}{-05},\, 1.6651655017876023\mathrm{e}{-05}]$ | $1.6651387009\mathrm{e}{-05}$ |
| $y(20.0)$ | $[1.2693827995872616\mathrm{e}{-08},\, 1.2693828115519777\mathrm{e}{-08}]$ | $1.2693828061\mathrm{e}{-08}$ |
| $h(2.4)$ | $[0.35639312697591141,\, 0.35639313122780531]$ | $0.3563931291018584$ |
| $\cos f(2.4)$ | $[0.59963412613692668,\, 0.59963412783102943]$ | $0.5996341269839781$ |
| $V_t^{(-1)}(2.4)$ | $[0.72223433555595528,\, 0.72223433692916861]$ | $0.7222343362425620$ |
| $3/4 - V_t^{(-1)}(2.4)$ | $[0.027765663070831392,\, 0.027765664444044714]$ | $0.0277656637574380$ |
| $\psi(20; E_{\mathrm{lo}})$ | $[0.012380862084377428,\, 0.012381188559246751]$ | $0.0123810253218$ |
| $w(20; E_{\mathrm{lo}})$ | $[0.04552207262779262,\, 0.045523733871036254]$ | $0.0455229032494$ |
| $\sin^2 f(20)$ | $[0.74999999047962762,\, 0.7499999904796304]$ | $0.7499999904796290$ |
| $r_1(E_{\mathrm{hi}})$ | $[17.605624999999996,\, 17.605937500000004]$ | $17.605766$ |
| $\psi(20; E_{\mathrm{hi}})$ | $[-0.0044091172336459938,\, -0.0044087918244564419]$ | $-0.0044089545290$ |
| $w(20; E_{\mathrm{hi}})$ | $[-0.039968076915564893,\, -0.039966422263928241]$ | $-0.0399672495897$ |
| $3/4 - E_{\mathrm{hi}}$ | $[0.078799999999999759,\, 0.078800000000000204]$ | $0.0788$ |
| $r_1(3/4)$ | $[4.6643261718750004,\, 4.6643359375000105]$ | $4.664331$ |
| $\psi(20; 3/4)$ | $[-1.0038119918054161,\, -1.0038119837739896]$ | $-1.0038119877897$ |
| $w(20; 3/4)$ | $[-0.68681974070844088,\, -0.68681973552680775]$ | $-0.6868197381176$ |
| $\sigma(20; 3/4)$ | $[0.68421152679349972,\, 0.68421153742978214]$ | $0.6842115321116$ |
| $I_0^{\mathrm{tail}}(20)$ | $[2.3255738218418158\mathrm{e}{-07},\, 2.3255738437617912\mathrm{e}{-07}]$ | $< 2.33 \times 10^{-7}$ |
| $I_1^{\mathrm{tail}}(20)$ | $[1.4159585334415083\mathrm{e}{-08},\, 1.4159585467877931\mathrm{e}{-08}]$ | $< 1.42 \times 10^{-8}$ |
| Riccati margin | $[0.68421128454796353,\, 0.6842112951842484]$ | $> 0.68421$ |

: Certified outward-rounded decimal enclosures from `results/cert_O2.txt` compared with $60$-digit `mpmath` reference values.

```{=latex}
\endgroup
```

For bit-exact reproducibility, Table 2 archives the lossless IEEE-754 binary64 hexadecimal (`%a`) intervals emitted by `cert_O2` in `results/cert_O2.txt`.

```{=latex}
\begingroup\footnotesize\setlength{\tabcolsep}{4pt}
```

| Quantity | Exact hex lower bound | Exact hex upper bound |
|:---------------------|:---------------------------------:|:---------------------------------:|
| $A^*$ | `0x1.54ce24772ce77p-1` | `0x1.54ce247f9ad72p-1` |
| $q^*$ | `0x1.ebfc94e600fdfp+2` | `0x1.ebfc951708785p+2` |
| $f_L(2.0)$ | `0x1.bd2016bb3e77p-1` | `0x1.bd2016c7bc443p-1` |
| $h_L(2.0)$ | `0x1.d97babe38075cp-2` | `0x1.d97babfab9daap-2` |
| $\delta_R(2.0)$ | `0x1.6c28c0ee4edfdp-3` | `0x1.6c28c13339a09p-3` |
| $h_R(2.0)$ | `0x1.d97babc0aa86ap-2` | `0x1.d97bac1d8fc6fp-2` |
| $\partial_A f_L(2.0)$ | `0x1.7422b35c35906p+0` | `0x1.7422b3a1a364ap+0` |
| $\partial_A h_L(2.0)$ | `0x1.59eaee056563bp+0` | `0x1.59eaee51d1c66p+0` |
| $\partial_q \delta_R(2.0)$ | `0x1.582020cafa789p-6` | `0x1.58202328765aap-6` |
| $\partial_q h_R(2.0)$ | `0x1.cfe0328c3efcbp-5` | `0x1.cfe035ae98b8ep-5` |
| $y(12.0)$ | `0x1.175c1e9150233p-16` | `0x1.175e505059bc7p-16` |
| $\kappa_{\mathrm{tail}}(12.0)$ | `0x1.29fc3770c4da7p-16` | `0x1.29fe3388e8409p-16` |
| $y(20.0)$ | `0x1.b42817841c69ap-27` | `0x1.b42817c915379p-27` |
| $\kappa_{\mathrm{tail}}(20.0)$ | `0x1.d13bd4ec6441fp-27` | `0x1.d13bd51ac14c7p-27` |
| $h(2.4)$ | `0x1.6cf251e385da2p-2` | `0x1.6cf2522c91e11p-2` |
| $\cos f(2.4)$ | `0x1.33033e82a5b4p-1` | `0x1.33033e9133131p-1` |
| $V_t^{(-1)}(2.4)$ | `0x1.71c8b2e685b14p-1` | `0x1.71c8b2f2516bap-1` |
| $3/4 - V_t^{(-1)}(2.4)$ | `0x1.c6e9a1b5d28cp-6` | `0x1.c6e9a32f49d8p-6` |
| $E_{\mathrm{lo}}$ ($6711/10000$) | `0x1.579a6b50b0f27p-1` | `0x1.579a6b50b0f29p-1` |
| $\psi(20; E_{\mathrm{lo}})$ | `0x1.95b232dfd4fd8p-7` | `0x1.95b4eff94a1c2p-7` |
| $w(20; E_{\mathrm{lo}})$ | `0x1.74eab4a5d717p-5` | `0x1.74ee30855f81p-5` |
| $\sin^2 f(20)$ | `0x1.7fffffae387adp-1` | `0x1.7fffffae387c6p-1` |
| $E_{\mathrm{hi}}$ ($6712/10000$) | `0x1.57a786c226809p-1` | `0x1.57a786c22680bp-1` |
| $r_1(E_{\mathrm{hi}})$ | `0x1.19b0a3d70a3d6p+4` | `0x1.19b1eb851eb86p+4` |
| $\psi(20; E_{\mathrm{hi}})$ | `-0x1.20f4b6529f0eep-8` | `-0x1.20ef40b36f01fp-8` |
| $w(20; E_{\mathrm{hi}})$ | `-0x1.476b21e7904acp-5` | `-0x1.4767a991f96e4p-5` |
| $3/4 - E_{\mathrm{hi}}$ | `0x1.42c3c9eecbfap-4` | `0x1.42c3c9eecbfcp-4` |
| $r_1(3/4)$ | `0x1.2a8451eb851ecp+2` | `0x1.2a847ae147aedp+2` |
| $\psi(20; 3/4)$ | `-0x1.00f9d29c230abp+0` | `-0x1.00f9d279a4652p+0` |
| $w(20; 3/4)$ | `-0x1.5fa6d6492e0e6p-1` | `-0x1.5fa6d61cab864p-1` |
| $\sigma(20; 3/4)$ | `0x1.5e50f9263fa57p-1` | `0x1.5e50f9819d142p-1` |
| $I_0^{\mathrm{tail}}(20)$ | `0x1.f369c5ddf9bacp-23` | `0x1.f369c62cf3569p-23` |
| $I_1^{\mathrm{tail}}(20)$ | `0x1.e685079e2e72fp-27` | `0x1.e68507eb1e16cp-27` |
| Riccati tail margin | `0x1.5e50f10560142p-1` | `0x1.5e50f160bd843p-1` |

: Lossless IEEE-754 binary64 hexadecimal (`%a`) certificates from `results/cert_O2.txt`.

```{=latex}
\endgroup
```

Figure 3 shows the normalized position of all $16$ tracked quantities inside their C99 hexadecimal intervals together with the three verification pillars.

![Multi-verifier concordance and verification architecture. Left: normalized position of 16 certified profile, counterexample, and Sturm-Riccati evaluations from 60-digit mpmath inside their C99 IEEE-754 hex enclosures. Right: summary of the zero-libm C99 binary audit, 7/7 paired sabotage bitmasks, 60-digit mpmath check, and zero-sorry Lean 4.36.0 kernel (44 audited declarations).](figures/fig3_verification_architecture.pdf){width=98%}

<!-- audio-description
Two-panel verification concordance figure. Panel (a) displays 16 horizontal C99 intervals normalized to [-1, +1] from A* to sigma(20; 3/4), with every 60-digit mpmath orange diamond lying cleanly inside [-1, +1] and interval radii printed on the right. Panel (b) summarizes the zero-libm C99 directed-rounding binary audit, the 7/7 paired sabotage bitmask tests, and the 60-digit mpmath plus zero-sorry Lean 4.36.0 kernel audits (44 audited declarations).
-->

The concordance across all C99, `mpmath`, and Lean layers rests on the independent verification gates described below.

# Verification architecture, Lean 4 formalization, and trust boundary {#sec.verification}

## Zero-`libm` C99 directed rounding, 3-way parity, and paired sabotage controls {#sec.c99}

The standalone C99 certifier (`code/cert_cp1_vortex.c`, `code/cp1_interval.h`) compiles strictly under `gcc -std=c99 -pedantic-errors -Wall -Wextra -Werror` with `-fno-fast-math -ffp-contract=off -frounding-math -mno-fma -mno-80387` and `-fno-builtin -fno-math-errno -fno-trapping-math`, with zero `<math.h>` or `libm` calls, x86-64 `__asm__ volatile` MXCSR rounding control (`RC = +inf`, `FTZ = 0`, `DAZ = 0`, encoding `[a, b]` as `I { -a, b }`), software `isqrt`, `iexp`, `i1mexpm`, `isincos`, `iatan_small`, asymptotic `ibesselk01_asymp`, and integer-bignum outward decimal formatting (`cp1_format_outward_dec`).

Three archived audit files in `results/` document deterministic execution:

1. **Binary instruction and symbol audit (`results/binary_audit.txt`):** `objdump -d`, `readelf -d`, `ldd`, and `nm -u` confirm `FMA=0`, `hwsqrt=0`, `x87=0`, `libm_elf=0` across all three builds (`cert_O0`, `cert_O2`, `cert_ub`), plus `libm_ldd=0` and `bad_math_sym=0` on `cert_O0` and `cert_O2`.
2. **Three-way byte-identical parity (`results/parity_summary.txt`):** `-O0 == -O2 == UBSan+ASan` agree byte-for-byte on `--cert`, `--sabotage`, and `--regression` (rejecting aliased Taylor outputs `3/3` and sensitivity Picard exhaustion `1/1`) with `g_cp1_bad = 0` and zero sanitizer alerts.
3. **Paired 7-test sabotage bitmasks (`results/sabotage_O2.txt`):** Verified by `code/check_sabotage.py`, all $7$ negative-control perturbations share a passing baseline (`CTRL=PASS`) and flip a distinct single bit (`SAB=REJECTED`): Test 1 (`Rd = 0.15 < r0`, mask `0111111`), Test 2 (`kappa(12) += 1.0`, mask `1011111`), Test 3 (`A_init + 1e-3`, mask `1101111`), Test 4 (`r_ce = 0.5`, mask `1110111`), Test 5 (`E_lo = 0.672`, mask `1111011`), Test 6 (`E_hi = 0.670`, mask `1111101`), and Test 7 (`riccati_pert = 1.0`, mask `1111110`).

Independent outward-decimal containment (`code/check_outward_decimals.py` with `--self-test`) verifies $0$ inward endpoints across all certificate outputs and markdown tables.

## Lean 4.36.0 structural formalization and trust boundary {#sec.lean}

The standalone zero-dependency Lean 4.36.0 project (`lean/`, `results/lean_verification.txt`, `results/axioms_check.txt`) builds cleanly (`lake build`), passes `lake env leanchecker` on `GaugedCp1Spectrum` with exit `0`, and passes `AxiomsCheck.lean` across $44$ selected declarations (`0 sorry`, `0 native_decide`, `0` custom axioms, depending only on `{propext, Classical.choice, Quot.sound}`; `GaugedCp1Spectrum` contains `114` public theorems in total, including `93` in `OrderedField.lean`):

```text
GaugedCp1Spectrum.OrderedField (23 audited of 93 public theorems):
  add_zero, add_right_neg, mul_one, right_distrib,
  mul_zero, zero_mul, neg_neg, neg_add, sub_self,
  neg_mul, mul_neg, div_self, mul_div_cancel,
  div_mul_cancel, add_le_add, lt_trans, sq_nonneg,
  sq_pos_of_ne_zero, zero_lt_one, inv_pos, div_pos,
  ofNatF_pos, rat_lt_rat

GaugedCp1Spectrum.PartnerChannel (8 theorems):
  partner_diff_nonpos_id, partner_diff_pos_id,
  partner_diff_nonpos_nonneg, partner_diff_pos_ge_sq,
  partner_all_k_diff_nonneg,
  bogomolny_integrand_identity,
  partner_all_k_integrand_pos,
  vt_counterexample_lt_three_quarters

GaugedCp1Spectrum.ScalarChannels (8 theorems):
  completing_square_two_mul_le,
  scalar_nonzero_k_coercive,
  codim1_inner_moment_lt_one,
  exp_four_thirds_taylor_gt_seven_halves,
  F_taubes_u_two_sevenths, F_taubes_u_antitone,
  codim1_outer_moment_lt_one,
  codim1_shifted_form_pos

GaugedCp1Spectrum.SpectralGapAssembly (5 theorems):
  certified_rational_enclosures,
  concavity_tail_deriv_pos,
  scalar_k0_bracket_and_gap,
  gauged_cp1_all_channel_assembly,
  consistency_witness_nonempty
```

Within this layered trust boundary: Lean 4 formalizes the ordered-field foundation and `ExactRat.Q` model, the all-`k` Bogomolny identity and integrand positivity for (3), the `r = 2.4` algebraic counterexample implication, the scalar `|k| >= 1` coercivity and `k = 0` codimension-1 moment bounds (`363/400 < 1`, `293/81 > 7/2`, `5/23 > 25/121`), rational checks (`decide`), conditional spectral-gap assembly, and a non-vacuous `ExactRat.Q` witness; the zero-`libm` C99 certifier verifies all finite-domain Taylor majorants, `[12, inf)` contraction, Lohner-QR integration, 2D Krawczyk contraction, and Sturm-Riccati inequalities; `code/check_mpmath.py` cross-checks at $60$-digit precision; and the analytic continuum bridges (Friedrichs form closure, Sturm oscillation, maximum principles, and ODE/Krawczyk theorems) are proved in Sections \ref{sec.all-channel} through \ref{sec.sturm} and inventoried in `PROVENANCE.md`.

# Scope and consequences {#sec.concluding}

Theorem \ref{thm:main} establishes the complete all-channel ($k \in \mathbb{Z}$) linear spectral classification below and at threshold $3/4$ for the $\tau = 1/2$, $N = 1$ gauged $\mathbb{C}P^1$ north vortex, certifies $(A^*, q^*)$ and the $V_t^{(-1)}(2.4) < 3/4$ counterexample, and proves $\lambda^2 \in (0.6711, 0.6712)$ with gap $3/4 - \lambda^2 > 0.0788$.

Two boundaries delimit the theorem. First, the quantitative enclosures are certified for the parameter pair $\tau = 1/2$ and topological charge $N = 1$; higher topological charges $N \ge 2$ and other couplings $\tau \in (-1, 1)$ lie outside this certificate. Second, the spectral exclusion applies to $L^2$ eigenvalues in $(-\infty, 3/4]$ of the linearized operators (3) and (4); non-$L^2$ threshold resonances and nonlinear orbital/asymptotic stability of the internal mode lie outside the scope of this linear spectral theorem.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/gauged-cp1-north-vortex-complete-spectrum (DOI: 10.5281/zenodo.25730387). Running `./verify.sh` builds `-O0`, `-O2`, and UBSan+ASan certifiers, verifies zero FMA/hwsqrt/x87/`libm`, confirms 3-way parity on `--cert`, `--sabotage` (`7/7` bitmasks), and `--regression`, checks outward decimals and $60$-digit `mpmath`, runs Lean 4.36.0 (`lake build`, `leanchecker`, and `44` selected declarations in `AxiomsCheck.lean`), and verifies `results/SHA256SUMS`.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[GHS26]** N. Gavrea, D. Harland, M. Speight, *Shape modes of $\mathbb{C}P^1$ vortices*, Lett. Math. Phys. **116** (2026), 126, doi:10.1007/s11005-026-02156-7, arXiv:2603.21343v4.
- **[Han00]** J. Han, *Existence of topological multivortex solutions in the self-dual gauge theories*, Proc. Roy. Soc. Edinburgh Sect. A **130** (2000), no. 6, 1293-1309, doi:10.1017/S030821050000069X.
- **[Loh87]** R. J. Lohner, *Enclosing the solutions of ordinary initial and boundary value problems*, in *Computerarithmetic: Scientific Computation and Programming Languages* (E. Kaucher, U. Kulisch, C. Ullrich, eds.), Teubner, Stuttgart, 1987, pp. 255-286.
- **[Moo66]** R. E. Moore, *Interval Analysis*, Prentice-Hall, Englewood Cliffs, NJ, 1966.
- **[RS78]** M. Reed, B. Simon, *Methods of Modern Mathematical Physics. IV: Analysis of Operators*, Academic Press, New York, 1978.
- **[Tuc11]** W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton University Press, Princeton, NJ, 2011.
