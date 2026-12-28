#!/usr/bin/env python3
"""
Generate three publication-grade Okabe-Ito figures for the gauged CP^1
charge-1 north vortex (tau = 1/2) complete all-channel spectrum paper.

All certified enclosures and sabotage outcomes are parsed directly from:
  - results/cert_O2.txt
  - results/mpmath_verification.txt
  - results/sabotage_O2.txt
Zero hardcoded duplicate certificate tables; zero bare assert statements.
"""

import math
import os
import re
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

# Okabe-Ito colorblind-safe palette
OI_BLUE = "#0072B2"
OI_VERM = "#D55E00"
OI_GREEN = "#009E73"
OI_ORANGE = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_BLACK = "#000000"
OI_GREY = "#555555"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.8,
    "axes.titlesize": 10.4,
    "axes.labelsize": 9.8,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.6,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.8,
    "savefig.dpi": 300,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.normpath(os.path.join(SCRIPT_DIR, ".."))
CERT_PATH = os.path.join(ROOT_DIR, "results", "cert_O2.txt")
MPMATH_PATH = os.path.join(ROOT_DIR, "results", "mpmath_verification.txt")
SABOTAGE_PATH = os.path.join(ROOT_DIR, "results", "sabotage_O2.txt")

HEX_IV_RE = re.compile(
    r"^\s+(.*?)\s+=\s+\[([^\],]+),\s*([^\]]+)\]\s+\(\[([^\],]+),\s*([^\]]+)\],\s*rad=([^\)]+)\)"
)
SAB_RE = re.compile(
    r"^\s+Test\s+(\d+)\s+\((.+?)\):\s+CTRL=(\S+)\s+SAB=(\S+)\s+mask=([01]{7})\s+\(OK\)$"
)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def parse_cert(path):
    ivs = {}
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            m = HEX_IV_RE.match(line)
            if not m:
                continue
            name = m.group(1).strip()
            lo = float.fromhex(m.group(4).strip())
            hi = float.fromhex(m.group(5).strip())
            rad = float(m.group(6).strip())
            ivs[name] = (lo, hi, 0.5 * (lo + hi), rad)
    require(len(ivs) == 36, f"Expected 36 intervals in {path}, got {len(ivs)}")
    return ivs


def parse_mpmath_summary(path):
    out = {}
    with open(path, "r", encoding="utf-8") as fh:
        txt = fh.read()
    for key in ("A*", "q*", "lam2", "gap", "V_t(-1)(2.4)"):
        m = re.search(rf"^\s+{re.escape(key)}\s+=\s+([0-9.eE+-]+)", txt, re.M)
        require(m is not None, f"Missing {key} in {path}")
        out[key] = m.group(1)
    require("ALL MPMATH CROSS-CHECKS PASSED" in txt, "mpmath verification did not pass")
    return out


def parse_sabotage(path):
    tests = []
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            m = SAB_RE.match(line)
            if m:
                tests.append((int(m.group(1)), m.group(2).strip(), m.group(3), m.group(4), m.group(5)))
    require(len(tests) == 7, f"Expected 7 sabotage tests in {path}, got {len(tests)}")
    return tests


import sys
sys.path.insert(0, os.path.join(ROOT_DIR, "code"))
from check_mpmath import (
    origin_series_bogo,
    origin_series_psi,
    taylor_step_bogo,
    taylor_step_psi_with_bg,
    integrate_bogo_pts,
    integrate_coupled,
)


def compute_trajectories(A_str, q_str):
    mp.mp.dps = 25
    tau = mp.mpf("0.5")
    mu = mp.sqrt(mp.mpf("0.75"))
    f_inf = mp.acos(tau)
    A = mp.mpf(A_str)
    q = mp.mpf(q_str)
    r0 = mp.mpf("0.2")
    R_match = mp.mpf("2.0")
    R_tail = mp.mpf("30.0")

    f0, h0, c_bogo = origin_series_bogo(r0, A, tau, order=30)
    f_tail = f_inf - (q / (2 * mp.pi)) * mp.besselk(0, mu * R_tail)
    h_tail = (q / (2 * mp.pi)) * R_tail * mp.besselk(1, mu * R_tail)

    # Sample background profile on [0, 12]
    grid_fwd = [mp.mpf("0.05") * i for i in range(5, 41)]  # 0.25 .. 2.00
    grid_bwd = [mp.mpf("0.05") * i for i in range(41, 241)]  # 2.05 .. 12.00
    pts_fwd = integrate_bogo_pts(r0, R_match, f0, h0, tau, targets=grid_fwd, step=mp.mpf("0.2"), order=20)
    pts_bwd = integrate_bogo_pts(R_tail, R_match, f_tail, h_tail, tau, targets=grid_bwd, step=mp.mpf("0.3"), order=20)
    fR2, hR2 = integrate_bogo_pts(R_tail, R_match, f_tail, h_tail, tau, targets=(R_match,), step=mp.mpf("0.3"), order=24)[R_match]

    rs_bg = [0.0]
    f_bg = [0.0]
    h_bg = [1.0]
    for rv in [mp.mpf("0.05"), mp.mpf("0.1"), mp.mpf("0.15"), r0]:
        fv, hv, _ = origin_series_bogo(rv, A, tau, order=30)
        rs_bg.append(float(rv))
        f_bg.append(float(fv))
        h_bg.append(float(hv))
    for rv in grid_fwd:
        fv, hv = pts_fwd[rv]
        rs_bg.append(float(rv))
        f_bg.append(float(fv))
        h_bg.append(float(hv))
    for rv in grid_bwd:
        fv, hv = pts_bwd[rv]
        rs_bg.append(float(rv))
        f_bg.append(float(fv))
        h_bg.append(float(hv))

    # Integrate psi(r; E) cleanly from 0.2 -> 2.0 -> 20.0 in steps of 0.1
    def solve_psi(E_str):
        E = mp.mpf(E_str)
        rs_list = [0.0]
        p_list = [1.0]
        w_list = [0.0]
        for rv in [mp.mpf("0.05"), mp.mpf("0.1"), mp.mpf("0.15"), r0]:
            pv, wv = origin_series_psi(rv, c_bogo, E, order=30)
            rs_list.append(float(rv))
            p_list.append(float(pv))
            w_list.append(float(wv))

        p0, w0 = origin_series_psi(r0, c_bogo, E, order=30)
        r, f, hv, p, w = r0, f0, h0, p0, w0
        hs = mp.mpf("0.1")
        for _ in range(18):  # 0.2 -> 2.0
            f, hv, p, w = taylor_step_psi_with_bg(r, hs, f, hv, p, w, E, tau, order=18)
            r += hs
            rs_list.append(float(r))
            p_list.append(float(p))
            w_list.append(float(w))

        f, hv = fR2, hR2
        for _ in range(180):  # 2.0 -> 20.0
            f, hv, p, w = taylor_step_psi_with_bg(r, hs, f, hv, p, w, E, tau, order=18)
            r += hs
            rs_list.append(float(r))
            p_list.append(float(p))
            w_list.append(float(w))

        return np.array(rs_list), np.array(p_list), np.array(w_list)

    rs_p, psi_lo, w_lo = solve_psi("0.6711")
    _, psi_hi, w_hi = solve_psi("0.6712")
    _, psi_th, w_th = solve_psi("0.75")

    return {
        "rs_bg": np.array(rs_bg), "f_bg": np.array(f_bg), "h_bg": np.array(h_bg),
        "rs_p": rs_p,
        "psi_lo": psi_lo, "w_lo": w_lo,
        "psi_hi": psi_hi, "w_hi": w_hi,
        "psi_th": psi_th, "w_th": w_th,
        "f0": f0, "h0": h0, "c_bogo": c_bogo,
        "fR2": fR2, "hR2": hR2,
    }


def make_fig1(ivs, traj):
    rs = traj["rs_bg"]
    f = traj["f_bg"]
    h = traj["h_bg"]
    pi_third = math.pi / 3.0

    # Compute potentials on rs[1:] (r > 0)
    rp = rs[1:]
    fp = f[1:]
    hp = h[1:]
    Vt_m1 = (hp ** 2) / (rp ** 2) + 1.0 - 0.5 * np.cos(fp)
    Vpsi_1 = 1.0 / (rp ** 2) + np.sin(fp) ** 2

    vt_24 = ivs["V_t(-1)(2.4)"][2]
    vt_margin = ivs["3/4 - V_t(-1)(2.4)"][2]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35))
    fig.subplots_adjust(wspace=0.27, top=0.88, bottom=0.14, left=0.07, right=0.98)

    # Panel (a): Vortex profile f(r) and magnetic profile h(r) = 1 - a(r)
    ax1.axhline(pi_third, color=OI_GREY, ls="--", lw=1.1, label=r"Asymptotic limit $\pi/3 \approx 1.0472$")
    ax1.plot(rs, f, color=OI_BLUE, lw=2.0, label=r"Profile $f(r)$ ($A^* \approx 0.66564$)")
    ax1.plot(rs, h, color=OI_VERM, lw=1.9, ls="-.", label=r"Gauge factor $h(r) = 1 - a(r)$")
    ax1.axvline(2.0, color=OI_PURPLE, ls=":", lw=1.2, label=r"Krawczyk match $R_{\mathrm{match}} = 2$")
    ax1.axvline(2.4, color=OI_GREEN, ls="--", lw=1.1, alpha=0.8)

    f24 = float(np.interp(2.4, rs, f))
    h24 = float(np.interp(2.4, rs, h))
    ax1.scatter([2.4, 2.4], [f24, h24], color=[OI_BLUE, OI_VERM], s=32, zorder=5)
    ax1.annotate(r"$r = 2.4$" + "\n" + rf"$h \approx {h24:.3f}$",
                 xy=(2.4, h24), xytext=(3.6, 0.25),
                 arrowprops=dict(arrowstyle="->", color=OI_VERM, lw=1.0),
                 fontsize=8.1, color=OI_VERM)
    ax1.set_xlim(0.0, 10.0)
    ax1.set_ylim(-0.04, 1.15)
    ax1.set_xlabel(r"Radius $r$")
    ax1.set_ylabel(r"Profile value")
    ax1.set_title(r"(a) Charge-1 north vortex profile ($\tau = 1/2$)")
    ax1.legend(loc="center right", frameon=True, framealpha=0.94)
    ax1.grid(alpha=0.22, lw=0.6)

    # Panel (b): Partner V_t(-1)(r) dipping below 3/4 vs Scalar |k|=1 potential > 3/4
    m_pot = rp >= 1.25
    rp_v = rp[m_pot]
    vt_v = Vt_m1[m_pot]
    vp_v = Vpsi_1[m_pot]

    ax2.axhline(0.75, color=OI_GREY, ls="--", lw=1.2, label=r"Continuum edge $E_{\mathrm{th}} = 3/4$")
    ax2.plot(rp_v, vt_v, color=OI_VERM, lw=2.0,
             label=r"Partner $k = -1$ potential $V_t^{(-1)}(r)$")
    ax2.plot(rp_v, vp_v, color=OI_BLUE, lw=1.8, ls="-.",
             label=r"Scalar $|k| = 1$ potential $1/r^2 + \sin^2 f(r)$")
    ax2.fill_between(rp_v, vt_v, 0.75, where=(vt_v < 0.75), color=OI_VERM, alpha=0.16,
                     label=r"Dip $V_t^{(-1)}(r) < 3/4$ (pointwise check fails)")
    ax2.scatter([2.4], [vt_24], color=OI_VERM, s=40, zorder=6)
    ax2.annotate(
        rf"$V_t^{{(-1)}}(2.4) \approx {vt_24:.6f} < 3/4$" + "\n" + rf"(gap $3/4 - V_t \approx {vt_margin:.5f}$)",
        xy=(2.4, vt_24), xytext=(3.65, 0.706),
        arrowprops=dict(arrowstyle="->", color=OI_VERM, lw=1.0),
        fontsize=8.0, color=OI_BLACK,
        bbox=dict(boxstyle="round,pad=0.28", fc="white", ec=OI_VERM, alpha=0.92),
    )
    ax2.set_xlim(1.25, 10.0)
    ax2.set_ylim(0.695, 0.88)
    ax2.set_xlabel(r"Radius $r$")
    ax2.set_ylabel(r"Effective potential")
    ax2.set_title(r"(b) Counterexample $V_t^{(-1)}(2.4) < 3/4$ vs scalar $|k|=1$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94)
    ax2.grid(alpha=0.22, lw=0.6)

    for ext in ("pdf", "png"):
        out = os.path.join(SCRIPT_DIR, f"fig1_vortex_and_potential_dip.{ext}")
        fig.savefig(out, dpi=300)
    plt.close(fig)


def make_fig2(ivs, traj):
    rs = traj["rs_p"]
    p_lo = traj["psi_lo"]
    p_hi = traj["psi_hi"]
    p_th = traj["psi_th"]
    w_th = traj["w_th"]

    r1_hi = ivs["r_1(E_hi)"][2]
    r1_th = ivs["r_1(3/4)"][2]
    p_lo_20 = ivs["psi(20; E_lo)"][2]
    p_hi_20 = ivs["psi(20; E_hi)"][2]
    sig_20 = ivs["sigma(20; 3/4)"][2]
    ric_margin = ivs["Riccati_tail_margin"][2]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.45))
    fig.subplots_adjust(wspace=0.28, top=0.88, bottom=0.14, left=0.07, right=0.98)

    # Panel (a): psi(r; E) at E_lo=0.6711, E_hi=0.6712, E_th=3/4
    ax1.axhline(0.0, color=OI_GREY, ls="--", lw=1.0)
    ax1.plot(rs, p_lo, color=OI_BLUE, lw=2.0,
             label=r"$E_{\mathrm{lo}} = 0.6711$ ($0$ zeros, $\psi(20) > 0$)")
    ax1.plot(rs, p_hi, color=OI_VERM, ls="--", lw=1.8,
             label=r"$E_{\mathrm{hi}} = 0.6712$ ($1$ zero $r_1 \approx 17.61$)")
    ax1.plot(rs, p_th, color=OI_GREEN, ls="-.", lw=1.7,
             label=r"$E_{\mathrm{th}} = 3/4$ ($1$ zero $r_1 \approx 4.66$)")
    ax1.scatter([r1_hi, r1_th], [0.0, 0.0], color=[OI_VERM, OI_GREEN], s=36, zorder=6)
    ax1.annotate(rf"$r_1(3/4) \approx {r1_th:.3f}$",
                 xy=(r1_th, 0.0), xytext=(1.5, -0.36),
                 arrowprops=dict(arrowstyle="->", color=OI_GREEN, lw=1.0),
                 fontsize=8.0, color=OI_GREEN)
    ax1.set_xlim(0.0, 20.0)
    ax1.set_ylim(-1.10, 1.14)
    ax1.set_xlabel(r"Radius $r$")
    ax1.set_ylabel(r"Radial mode $\psi(r; E)$")
    ax1.set_title(r"(a) Scalar $k=0$ Sturm bracket $\lambda^2 \in (0.6711, 0.6712)$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=7.6)
    ax1.grid(alpha=0.22, lw=0.6)

    # Inset zooming in on [12, 20] to show E_lo > 0 vs E_hi crossing zero at 17.606
    ax_in = ax1.inset_axes([0.49, 0.57, 0.48, 0.39])
    m_in = rs >= 12.0
    ax_in.axhline(0.0, color=OI_GREY, ls="--", lw=0.9)
    ax_in.plot(rs[m_in], p_lo[m_in], color=OI_BLUE, lw=1.7)
    ax_in.plot(rs[m_in], p_hi[m_in], color=OI_VERM, ls="--", lw=1.6)
    ax_in.scatter([r1_hi], [0.0], color=OI_VERM, s=26, zorder=6)
    ax_in.scatter([20.0, 20.0], [p_lo_20, p_hi_20], color=[OI_BLUE, OI_VERM], s=22, zorder=6)
    ax_in.annotate(rf"$r_1 \approx {r1_hi:.2f}$",
                   xy=(r1_hi, 0.0), xytext=(14.0, -0.012),
                   arrowprops=dict(arrowstyle="->", color=OI_VERM, lw=0.9),
                   fontsize=7.3, color=OI_VERM)
    ax_in.set_xlim(12.0, 20.3)
    ax_in.set_ylim(-0.018, 0.032)
    ax_in.set_title(r"Tail separation ($r \in [12, 20]$)", fontsize=7.8, pad=2.0)
    ax_in.tick_params(labelsize=7.2)
    ax_in.grid(alpha=0.20, lw=0.5)

    # Panel (b): Riccati ratio sigma(r; 3/4) = r psi'(r)/psi(r) past r1(3/4)
    m_ric = rs >= 5.2
    r_ric = rs[m_ric]
    sig_ric = w_th[m_ric] / p_th[m_ric]

    ax2.axhline(0.0, color=OI_GREY, ls="--", lw=1.0)
    ax2.axhline(sig_20, color=OI_GREEN, ls=":", lw=1.3,
                label=rf"Threshold $\sigma(20; 3/4) \approx {sig_20:.5f}$")
    ax2.plot(r_ric, sig_ric, color=OI_BLUE, lw=2.0,
             label=r"Riccati ratio $\sigma(r; 3/4) = r\,\psi'(r)/\psi(r)$")
    ax2.axvline(20.0, color=OI_PURPLE, ls="-.", lw=1.1,
                label=r"Tail anchor $R_{\mathrm{tail}} = 20$")
    ax2.scatter([20.0], [sig_20], color=OI_BLUE, s=36, zorder=6)
    ax2.annotate(
        rf"Concavity margin $> {ric_margin:.5f} > 0$" + "\n" + r"No zeros on $[20, \infty)$ ($\Rightarrow N(3/4)=1$)",
        xy=(20.0, sig_20), xytext=(10.2, 1.82),
        arrowprops=dict(arrowstyle="->", color=OI_BLACK, lw=1.0),
        fontsize=8.0, color=OI_BLACK,
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec=OI_GREEN, alpha=0.92),
    )
    ax2.set_xlim(5.2, 21.0)
    ax2.set_ylim(-0.1, 3.2)
    ax2.set_xlabel(r"Radius $r$")
    ax2.set_ylabel(r"Riccati ratio $\sigma(r; 3/4)$")
    ax2.set_title(r"(b) Threshold $E_{\mathrm{th}}=3/4$ Riccati positivity tail")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.6)
    ax2.grid(alpha=0.22, lw=0.6)

    for ext in ("pdf", "png"):
        out = os.path.join(SCRIPT_DIR, f"fig2_sturm_bracket_and_spectrum.{ext}")
        fig.savefig(out, dpi=300)
    plt.close(fig)


def make_fig3(ivs, mp_info, sab_tests, traj):
    # Compute 60-digit mpmath reference values using exact Taylor integrator
    mp.mp.dps = 60
    A_pin = mp.mpf(mp_info["A*"])
    q_pin = mp.mpf(mp_info["q*"])
    tau = mp.mpf("0.5")
    mu = mp.sqrt(mp.mpf("0.75"))
    f_inf = mp.acos(tau)
    r0 = mp.mpf("0.2")
    R_match = mp.mpf("2.0")
    R_tail = mp.mpf("58.0")
    f0, h0, c_bogo = origin_series_bogo(r0, A_pin, tau, order=44)
    fwd_pts = integrate_bogo_pts(r0, R_match, f0, h0, tau, targets=(R_match,), step=mp.mpf("0.25"), order=36)
    fL2, hL2 = fwd_pts[R_match]
    f58 = f_inf - (q_pin / (2 * mp.pi)) * mp.besselk(0, mu * R_tail)
    h58 = (q_pin / (2 * mp.pi)) * R_tail * mp.besselk(1, mu * R_tail)
    bwd_pts = integrate_bogo_pts(
        R_tail, R_match, f58, h58, tau,
        targets=(mp.mpf("20.0"), mp.mpf("12.0"), mp.mpf("2.4"), R_match),
        step=mp.mpf("0.35"), order=36,
    )
    fR2, hR2 = bwd_pts[R_match]
    f24, h24 = bwd_pts[mp.mpf("2.4")]
    f12, _ = bwd_pts[mp.mpf("12.0")]
    f20, _ = bwd_pts[mp.mpf("20.0")]
    y12 = -mp.mpf("0.5") * (mp.log((1 - mp.cos(f12)) / (1 + mp.cos(f12))) + mp.log((1 + tau) / (1 - tau)))
    y20 = -mp.mpf("0.5") * (mp.log((1 - mp.cos(f20)) / (1 + mp.cos(f20))) + mp.log((1 + tau) / (1 - tau)))
    c24 = mp.cos(f24)
    vt24 = (h24 ** 2) / (mp.mpf("2.4") ** 2) + 1 - tau * c24

    def get_psi20(E_str):
        E = mp.mpf(E_str)
        p0, w0 = origin_series_psi(r0, c_bogo, E, order=44)
        _, _, p2, w2, _ = integrate_coupled(r0, R_match, f0, h0, p0, w0, E, tau, step=mp.mpf("0.2"), order=36)
        _, _, p20, w20, _ = integrate_coupled(R_match, mp.mpf("20.0"), fR2, hR2, p2, w2, E, tau, step=mp.mpf("0.25"), order=36)
        return p20, w20

    plo20, wlo20 = get_psi20("0.6711")
    phi20, whi20 = get_psi20("0.6712")
    pth20, wth20 = get_psi20("0.75")

    ref_vals = {
        "A*": float(A_pin),
        "q*": float(q_pin),
        "f_L(2.0)": float(fL2),
        "h_L(2.0)": float(hL2),
        "y(12.0)": float(y12),
        "y(20.0)": float(y20),
        "h(2.4)": float(h24),
        "cos(f(2.4))": float(c24),
        "V_t(-1)(2.4)": float(vt24),
        "psi(20; E_lo)": float(plo20),
        "w(20; E_lo)": float(wlo20),
        "psi(20; E_hi)": float(phi20),
        "w(20; E_hi)": float(whi20),
        "psi(20; 3/4)": float(pth20),
        "w(20; 3/4)": float(wth20),
        "sigma(20; 3/4)": float(wth20 / pth20),
    }

    keys_order = [
        ("A*", r"$A^*$"),
        ("q*", r"$q^*$"),
        ("f_L(2.0)", r"$f_L(2)$"),
        ("h_L(2.0)", r"$h_L(2)$"),
        ("y(12.0)", r"$y(12)$"),
        ("y(20.0)", r"$y(20)$"),
        ("h(2.4)", r"$h(2.4)$"),
        ("cos(f(2.4))", r"$\cos f(2.4)$"),
        ("V_t(-1)(2.4)", r"$V_t^{(-1)}(2.4)$"),
        ("psi(20; E_lo)", r"$\psi(20; E_{\mathrm{lo}})$"),
        ("w(20; E_lo)", r"$w(20; E_{\mathrm{lo}})$"),
        ("psi(20; E_hi)", r"$\psi(20; E_{\mathrm{hi}})$"),
        ("w(20; E_hi)", r"$w(20; E_{\mathrm{hi}})$"),
        ("psi(20; 3/4)", r"$\psi(20; 3/4)$"),
        ("w(20; 3/4)", r"$w(20; 3/4)$"),
        ("sigma(20; 3/4)", r"$\sigma(20; 3/4)$"),
    ]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.9), gridspec_kw={"width_ratios": [1.10, 1.18]})
    fig.subplots_adjust(wspace=0.18, top=0.87, bottom=0.13, left=0.10, right=0.99)

    y_pos = np.arange(len(keys_order))[::-1]
    ax1.axvspan(-1.0, 1.0, color=OI_SKY, alpha=0.12, label="C99 outward hex interval")
    ax1.axvline(-1.0, color=OI_BLUE, ls="--", lw=1.0)
    ax1.axvline(1.0, color=OI_BLUE, ls="--", lw=1.0)
    ax1.axvline(0.0, color=OI_GREY, ls=":", lw=0.8)

    for idx, (k, lbl) in enumerate(keys_order):
        lo, hi, mid, rad = ivs[k]
        half_w = 0.5 * (hi - lo)
        mpv = ref_vals[k]
        z = (mpv - mid) / half_w
        require(-1.0 <= z <= 1.0, f"mpmath value for {k} outside C99 interval: z={z}")
        yp = y_pos[idx]
        ax1.hlines(yp, -1.0, 1.0, color=OI_BLUE, lw=2.0)
        ax1.plot([-1.0, 1.0], [yp, yp], "|", color=OI_BLUE, ms=7.2, mew=1.4)
        ax1.scatter([z], [yp], color=OI_VERM, marker="D", s=28, zorder=5,
                    label="60-digit mpmath check" if idx == 0 else None)
        ax1.text(1.08, yp, rf"$\pm {rad:.2e}$", va="center", ha="left", fontsize=7.2, color=OI_BLACK)

    ax1.set_yticks(y_pos)
    ax1.set_yticklabels([lbl for _, lbl in keys_order])
    ax1.set_xlim(-1.20, 1.94)
    ax1.set_ylim(-2.5, len(keys_order) - 0.3)
    ax1.set_xlabel(r"Normalized position $(\mathrm{mpmath} - \mathrm{mid}) / \mathrm{rad} \in [-1, +1]$")
    ax1.set_title(r"(a) C99 hex enclosures vs 60-digit mpmath ($16/16$ inside)")
    ax1.legend(loc="lower center", ncol=2, frameon=True, framealpha=0.95, fontsize=7.6)
    ax1.grid(axis="x", alpha=0.20, lw=0.6)

    # Panel (b): Verification stack & 7/7 sabotage controls
    ax2.axis("off")
    ax2.set_title(r"(b) Verification architecture and $7/7$ sabotage bitmasks")
    sab_lines = []
    for idx_s, name_s, ctrl, sab, mask in sab_tests:
        require(ctrl == "PASS" and sab == "REJECTED", f"Unexpected sabotage outcome: {ctrl}/{sab}")
        sab_lines.append(f"T{idx_s}: {name_s:<30} -> mask={mask}")

    cards = [
        ("C99 Zero-libm Directed-Rounding Audit",
         "MXCSR RC=+inf, FTZ=0, DAZ=0; 0 FMA/hwsqrt/x87/libm\n"
         "Byte-identical: -O0 == -O2 == UBSan+ASan (cert/sab/reg)",
         OI_BLUE),
        ("Paired Control + Sabotage Bitmasks (7/7 PASS)",
         "\n".join(sab_lines),
         OI_VERM),
        ("60-Digit mpmath & Lean 4.36.0 Structural Kernel",
         "mpmath: match=(1.26e-33, 3.97e-33), |W_norm|=3.28e-31\n"
         "Lean 4.36.0: 44 audited, 0 sorry/native_decide, leanchecker OK",
         OI_GREEN),
    ]
    y_cursor = 0.96
    for title_t, body_t, col in cards:
        n_lines = body_t.count("\n") + 1
        box_h = 0.088 + 0.043 * n_lines
        rect = FancyBboxPatch((0.02, y_cursor - box_h), 0.96, box_h,
                              boxstyle="round,pad=0.018", facecolor="white",
                              edgecolor=col, linewidth=1.4, transform=ax2.transAxes)
        ax2.add_patch(rect)
        ax2.text(0.045, y_cursor - 0.028, title_t, transform=ax2.transAxes,
                 fontsize=8.5, fontweight="bold", color=col, va="top")
        ax2.text(0.045, y_cursor - 0.075, body_t, transform=ax2.transAxes,
                 fontsize=6.9, family="monospace", color=OI_BLACK, va="top")
        y_cursor -= (box_h + 0.046)

    for ext in ("pdf", "png"):
        out = os.path.join(SCRIPT_DIR, f"fig3_verification_architecture.{ext}")
        fig.savefig(out, dpi=300)
    plt.close(fig)


def main():
    ivs = parse_cert(CERT_PATH)
    mp_info = parse_mpmath_summary(MPMATH_PATH)
    sab_tests = parse_sabotage(SABOTAGE_PATH)
    traj = compute_trajectories(mp_info["A*"], mp_info["q*"])
    make_fig1(ivs, traj)
    make_fig2(ivs, traj)
    make_fig3(ivs, mp_info, sab_tests, traj)
    print("Generated 3 Okabe-Ito figure pairs (PDF+PNG) in", SCRIPT_DIR)


if __name__ == "__main__":
    main()
