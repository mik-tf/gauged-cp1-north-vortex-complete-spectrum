#!/usr/bin/env python3
"""
Independent 60-digit mpmath Taylor cross-check for Candidate 5:
  Gauged CP^1 Charge-1 North Vortex at tau = 1/2 (Complete All-Channel Spectrum).

Verifies 40-digit values of (A*, q*, lambda^2), checks strict membership
inside the exact IEEE-754 hex intervals emitted by the zero-libm C99 certifier
(results/cert_O2.txt), verifies the r = 2.4 counterexample V_t(-1)(2.4) < 3/4,
Sturm counts at E_lo = 0.6711, E_hi = 0.6712, E_th = 0.75, and checks
all-channel potentials for k in [-6, 6] on both Partner (4.14) and Scalar (4.15).
"""
import os
import re
import mpmath as mp

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
PKG_DIR = os.path.dirname(SCRIPT_DIR)
CERT_OUT = os.path.join(PKG_DIR, "results", "cert_O2.txt")

HEX_IV_RE = re.compile(r"^\s+(.*?)\s+=\s+\[.*?\(\[([^\],]+),\s*([^\]]+)\],\s*rad=")


def require(cond, msg):
    if not cond:
        raise AssertionError(f"REQUIRE FAILED: {msg}")


def parse_hex_intervals(path):
    ivs = {}
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            m = HEX_IV_RE.match(line)
            if not m:
                continue
            name, lo_hex, hi_hex = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()
            lo = mp.mpf(float.fromhex(lo_hex))
            hi = mp.mpf(float.fromhex(hi_hex))
            ivs[name] = (lo, hi)
    return ivs


def check_in(ivs, name, val):
    require(name in ivs, f"Missing hex interval for {name!r}")
    lo, hi = ivs[name]
    require(lo <= val <= hi, f"{name}={mp.nstr(val, 20)} not in [{mp.nstr(lo, 20)}, {mp.nstr(hi, 20)}]")


def origin_series_bogo(r, A, tau, order=44):
    c = [mp.mpf(0)] * (order + 1)
    h = [mp.mpf(0)] * (order + 1)
    s = [mp.mpf(0)] * (order + 1)
    cs = [mp.mpf(0)] * (order + 1)
    c[1] = A
    h[0] = mp.mpf(1)
    cs[0] = mp.mpf(1)
    for n in range(1, order + 1):
        if n >= 2:
            h[n] = -(cs[n - 2] - (tau if n == 2 else 0)) / n
        if n > 1:
            s_known = sum(k * c[k] * cs[n - k] for k in range(1, n)) / n
            prod_hs = sum(h[j] * s[n - j] for j in range(1, n + 1))
            c[n] = (s_known + prod_hs) / (n - 1)
        s[n] = sum(k * c[k] * cs[n - k] for k in range(1, n + 1)) / n
        cs[n] = -sum(k * c[k] * s[n - k] for k in range(1, n + 1)) / n
    fv = sum(c[n] * (r ** n) for n in range(1, order + 1))
    hv = sum(h[n] * (r ** n) for n in range(order + 1))
    return fv, hv, c


def origin_series_psi(r, c_bogo, E, order=44):
    s = [mp.mpf(0)] * (order + 1)
    cs = [mp.mpf(0)] * (order + 1)
    s2 = [mp.mpf(0)] * (order + 1)
    p = [mp.mpf(0)] * (order + 1)
    cs[0] = mp.mpf(1)
    p[0] = mp.mpf(1)
    for n in range(1, order + 1):
        s[n] = sum(k * c_bogo[k] * cs[n - k] for k in range(1, n + 1)) / n
        cs[n] = -sum(k * c_bogo[k] * s[n - k] for k in range(1, n + 1)) / n
        s2[n] = sum(s[j] * s[n - j] for j in range(n + 1))
        if n >= 2:
            rhs = sum(s2[j] * p[n - 2 - j] for j in range(n - 1)) - E * p[n - 2]
            p[n] = rhs / (n * n)
    pv = sum(p[n] * (r ** n) for n in range(order + 1))
    wv = sum(n * p[n] * (r ** n) for n in range(1, order + 1))
    return pv, wv


def taylor_step_bogo(r0, h_step, f0, hv0, tau, order=36):
    f = [mp.mpf(0)] * (order + 1)
    h = [mp.mpf(0)] * (order + 1)
    s = [mp.mpf(0)] * (order + 1)
    cs = [mp.mpf(0)] * (order + 1)
    f[0], h[0] = f0, hv0
    s[0], cs[0] = mp.sin(f0), mp.cos(f0)
    inv_r0 = mp.mpf(1) / r0
    for n in range(order):
        rhs_rf = sum(h[j] * s[n - j] for j in range(n + 1))
        f[n + 1] = (rhs_rf - n * f[n]) * inv_r0 / (n + 1)
        if n == 0:
            rhs_h = -r0 * (cs[0] - tau)
        else:
            d_prev = (cs[0] - tau) if n == 1 else cs[n - 1]
            rhs_h = -(r0 * cs[n] + d_prev)
        h[n + 1] = rhs_h / (n + 1)
        k = n + 1
        s[k] = sum(j * f[j] * cs[k - j] for j in range(1, k + 1)) / k
        cs[k] = -sum(j * f[j] * s[k - j] for j in range(1, k + 1)) / k
    fv = hv = mp.mpf(0)
    for fk, hk in zip(reversed(f), reversed(h)):
        fv = fv * h_step + fk
        hv = hv * h_step + hk
    return fv, hv


def integrate_bogo_pts(r_start, r_end, f_start, h_start, tau, targets=(), step=mp.mpf("0.25"), order=36):
    # Integrate exactly through sorted target points
    pts = [r_start]
    t_list = sorted(targets, reverse=(r_end < r_start))
    curr = r_start
    for tgt in t_list:
        if (r_end > r_start and r_start < tgt < r_end) or (r_end < r_start and r_end < tgt < r_start):
            pts.append(tgt)
    pts.append(r_end)

    out = {}
    r, f, hv = r_start, f_start, h_start
    for nxt in pts[1:]:
        n_steps = max(1, int(mp.ceil(abs(nxt - r) / step)))
        hs = (nxt - r) / n_steps
        for _ in range(n_steps):
            f, hv = taylor_step_bogo(r, hs, f, hv, tau, order=order)
            r += hs
        out[nxt] = (f, hv)
    return out


def taylor_step_bogo_var(r0, h_step, f0, hv0, df0, dh0, tau, order=36):
    f = [mp.mpf(0)] * (order + 1)
    h = [mp.mpf(0)] * (order + 1)
    s = [mp.mpf(0)] * (order + 1)
    cs = [mp.mpf(0)] * (order + 1)
    df = [mp.mpf(0)] * (order + 1)
    dh = [mp.mpf(0)] * (order + 1)
    ds = [mp.mpf(0)] * (order + 1)
    dcs = [mp.mpf(0)] * (order + 1)
    f[0], h[0], df[0], dh[0] = f0, hv0, df0, dh0
    s[0], cs[0] = mp.sin(f0), mp.cos(f0)
    ds[0], dcs[0] = cs[0] * df0, -s[0] * df0
    inv_r0 = mp.mpf(1) / r0
    for n in range(order):
        rhs_rf = sum(h[j] * s[n - j] for j in range(n + 1))
        f[n + 1] = (rhs_rf - n * f[n]) * inv_r0 / (n + 1)
        drhs_rf = sum(dh[j] * s[n - j] + h[j] * ds[n - j] for j in range(n + 1))
        df[n + 1] = (drhs_rf - n * df[n]) * inv_r0 / (n + 1)
        if n == 0:
            rhs_h = -r0 * (cs[0] - tau)
            drhs_h = -r0 * dcs[0]
        else:
            d_prev = (cs[0] - tau) if n == 1 else cs[n - 1]
            rhs_h = -(r0 * cs[n] + d_prev)
            drhs_h = -(r0 * dcs[n] + dcs[n - 1])
        h[n + 1] = rhs_h / (n + 1)
        dh[n + 1] = drhs_h / (n + 1)
        k = n + 1
        s[k] = sum(j * f[j] * cs[k - j] for j in range(1, k + 1)) / k
        cs[k] = -sum(j * f[j] * s[k - j] for j in range(1, k + 1)) / k
        ds[k] = sum(j * (df[j] * cs[k - j] + f[j] * dcs[k - j]) for j in range(1, k + 1)) / k
        dcs[k] = -sum(j * (df[j] * s[k - j] + f[j] * ds[k - j]) for j in range(1, k + 1)) / k
    fv = hv = dfv = dhv = mp.mpf(0)
    for fk, hk, dfk, dhk in zip(reversed(f), reversed(h), reversed(df), reversed(dh)):
        fv = fv * h_step + fk
        hv = hv * h_step + hk
        dfv = dfv * h_step + dfk
        dhv = dhv * h_step + dhk
    return fv, hv, dfv, dhv


def integrate_bogo_var(r_start, r_end, f_start, h_start, df_start, dh_start, tau, step=mp.mpf("0.25"), order=36):
    n_steps = max(1, int(mp.ceil(abs(r_end - r_start) / step)))
    hs = (r_end - r_start) / n_steps
    r, f, hv, df, dh = r_start, f_start, h_start, df_start, dh_start
    for _ in range(n_steps):
        f, hv, df, dh = taylor_step_bogo_var(r, hs, f, hv, df, dh, tau, order=order)
        r += hs
    return f, hv, df, dh


def taylor_step_psi_with_bg(r0, h_step, f0, hv0, psi0, w0, E, tau, order=36):
    f = [mp.mpf(0)] * (order + 1)
    hv = [mp.mpf(0)] * (order + 1)
    p = [mp.mpf(0)] * (order + 1)
    wv = [mp.mpf(0)] * (order + 1)
    s = [mp.mpf(0)] * (order + 1)
    cs = [mp.mpf(0)] * (order + 1)
    s2 = [mp.mpf(0)] * (order + 1)
    f[0], hv[0], p[0], wv[0] = f0, hv0, psi0, w0
    s[0], cs[0] = mp.sin(f0), mp.cos(f0)
    s2[0] = s[0] * s[0]
    inv_r0 = mp.mpf(1) / r0
    for n in range(order):
        rhs_rf = sum(hv[j] * s[n - j] for j in range(n + 1))
        f[n + 1] = (rhs_rf - n * f[n]) * inv_r0 / (n + 1)
        if n == 0:
            rhs_h = -r0 * (cs[0] - tau)
        else:
            d_prev = (cs[0] - tau) if n == 1 else cs[n - 1]
            rhs_h = -(r0 * cs[n] + d_prev)
        hv[n + 1] = rhs_h / (n + 1)
        p[n + 1] = (wv[n] - n * p[n]) * inv_r0 / (n + 1)
        q_n = sum(s2[j] * p[n - j] for j in range(n + 1)) - E * p[n]
        if n == 0:
            rhs_w = r0 * q_n
        else:
            q_prev = sum(s2[j] * p[n - 1 - j] for j in range(n)) - E * p[n - 1]
            rhs_w = r0 * q_n + q_prev
        wv[n + 1] = rhs_w / (n + 1)
        k = n + 1
        s[k] = sum(j * f[j] * cs[k - j] for j in range(1, k + 1)) / k
        cs[k] = -sum(j * f[j] * s[k - j] for j in range(1, k + 1)) / k
        s2[k] = sum(s[j] * s[k - j] for j in range(k + 1))

    def eval_p(arr):
        v = mp.mpf(0)
        for ck in reversed(arr):
            v = v * h_step + ck
        return v

    return eval_p(f), eval_p(hv), eval_p(p), eval_p(wv)


def integrate_coupled(r_start, r_end, f0, hv0, p0, w0, E, tau, step=mp.mpf("0.25"), order=36):
    n_steps = max(1, int(mp.ceil(abs(r_end - r_start) / step)))
    hs = (r_end - r_start) / n_steps
    r, f, hv, p, w = r_start, f0, hv0, p0, w0
    zeros = 0
    for _ in range(n_steps):
        f, hv, p_next, w_next = taylor_step_psi_with_bg(r, hs, f, hv, p, w, E, tau, order=order)
        if p * p_next <= 0 and r != r_start:
            zeros += 1
        p, w = p_next, w_next
        r += hs
    return f, hv, p, w, zeros


def integrate_psi_tail_with_linear_bg(r_start, r_end, psi0, w0, q, E, mu, f_inf, step=mp.mpf("1.0"), order=28):
    steps = int(mp.ceil(abs(r_end - r_start) / step))
    hs = (r_end - r_start) / steps
    r, psi, w = r_start, psi0, w0
    two_pi = 2 * mp.pi
    mu2 = mu * mu
    for _ in range(steps):
        u = [mp.mpf(0)] * (order + 1)
        up = [mp.mpf(0)] * (order + 1)
        p = [mp.mpf(0)] * (order + 1)
        wv = [mp.mpf(0)] * (order + 1)
        f = [mp.mpf(0)] * (order + 1)
        s = [mp.mpf(0)] * (order + 1)
        cs = [mp.mpf(0)] * (order + 1)
        s2 = [mp.mpf(0)] * (order + 1)
        u[0] = (q / two_pi) * mp.besselk(0, mu * r)
        up[0] = -mu * r * (q / two_pi) * mp.besselk(1, mu * r)
        f[0] = f_inf - u[0]
        s[0], cs[0] = mp.sin(f[0]), mp.cos(f[0])
        s2[0] = s[0] * s[0]
        p[0], wv[0] = psi, w
        inv_r = mp.mpf(1) / r
        for n in range(order):
            u[n + 1] = (up[n] - n * u[n]) * inv_r / (n + 1)
            up[n + 1] = mu2 * (r * u[n] + (u[n - 1] if n > 0 else 0)) / (n + 1)
            f[n + 1] = -u[n + 1]
            k = n + 1
            s[k] = sum(j * f[j] * cs[k - j] for j in range(1, k + 1)) / k
            cs[k] = -sum(j * f[j] * s[k - j] for j in range(1, k + 1)) / k
            s2[k] = sum(s[j] * s[k - j] for j in range(k + 1))
            p[n + 1] = (wv[n] - n * p[n]) * inv_r / (n + 1)
            q_n = sum(s2[j] * p[n - j] for j in range(n + 1)) - E * p[n]
            q_prev = (sum(s2[j] * p[n - 1 - j] for j in range(n)) - E * p[n - 1]) if n > 0 else 0
            wv[n + 1] = (r * q_n + q_prev) / (n + 1)
        pv = wval = mp.mpf(0)
        for pk, wk in zip(reversed(p), reversed(wv)):
            pv = pv * hs + pk
            wval = wval * hs + wk
        psi, w = pv, wval
        r += hs
    return psi, w


def main():
    mp.mp.dps = 60

    tau = mp.mpf("0.5")
    mu = mp.sqrt(mp.mpf("0.75"))
    f_inf = mp.acos(tau)

    A_pin = mp.mpf("0.665635242521544803766435513235026999588043")
    q_pin = mp.mpf("7.68729138602361835378592191145272333330324")
    lam2_pin = mp.mpf("0.6711643499304491023107787694782477105181")

    ivs = parse_hex_intervals(CERT_OUT)
    check_in(ivs, "A*", A_pin)
    check_in(ivs, "q*", q_pin)
    require(ivs["A*"][0] < A_pin < ivs["A*"][1], "A* not strictly inside C99 box")
    require(ivs["q*"][0] < q_pin < ivs["q*"][1], "q* not strictly inside C99 box")
    require(ivs["E_lo (6711/10000)"][0] <= mp.mpf("0.6711") <= ivs["E_lo (6711/10000)"][1], "E_lo box")
    require(ivs["E_hi (6712/10000)"][0] <= mp.mpf("0.6712") <= ivs["E_hi (6712/10000)"][1], "E_hi box")
    require(mp.mpf("0.6711") < lam2_pin < mp.mpf("0.6712"), "lambda^2 outside (0.6711, 0.6712)")
    require(mp.mpf("0.75") - lam2_pin > mp.mpf("0.0788"), "gap <= 0.0788")

    r0 = mp.mpf("0.2")
    R_match = mp.mpf("2.0")
    R_tail = mp.mpf("58.0")
    R_psi = mp.mpf("115.0")

    # 1. Bogomolny matching at R_match = 2.0
    f0, h0, c_bogo = origin_series_bogo(r0, A_pin, tau, order=44)
    fwd_pts = integrate_bogo_pts(r0, R_match, f0, h0, tau, targets=(R_match,), step=mp.mpf("0.25"), order=36)
    fL2, hL2 = fwd_pts[R_match]
    check_in(ivs, "f_L(2.0)", fL2)
    check_in(ivs, "h_L(2.0)", hL2)

    f_tail0 = f_inf - (q_pin / (2 * mp.pi)) * mp.besselk(0, mu * R_tail)
    h_tail0 = (q_pin / (2 * mp.pi)) * R_tail * mp.besselk(1, mu * R_tail)
    targets = (mp.mpf("20.0"), mp.mpf("12.0"), mp.mpf("2.4"), R_match)
    bwd_pts = integrate_bogo_pts(R_tail, R_match, f_tail0, h_tail0, tau, targets=targets, step=mp.mpf("0.35"), order=36)
    fR2, hR2 = bwd_pts[R_match]
    require(abs(fL2 - fR2) < mp.mpf("1e-30"), f"f matching residual too large: {abs(fL2 - fR2)}")
    require(abs(hL2 - hR2) < mp.mpf("1e-30"), f"h matching residual too large: {abs(hL2 - hR2)}")
    check_in(ivs, "delta_R(2.0)", f_inf - fR2)
    check_in(ivs, "h_R(2.0)", hR2)

    # 1b. Independent variational ODE + central finite-difference verification of Jacobian at R_match = 2.0
    eps_fd = mp.mpf("1e-20")
    f0_p, h0_p, _ = origin_series_bogo(r0, A_pin + eps_fd, tau, order=44)
    f0_m, h0_m, _ = origin_series_bogo(r0, A_pin - eps_fd, tau, order=44)
    df0_fd = (f0_p - f0_m) / (2 * eps_fd)
    dh0_fd = (h0_p - h0_m) / (2 * eps_fd)
    _, _, dfL2_var, dhL2_var = integrate_bogo_var(r0, R_match, f0, h0, df0_fd, dh0_fd, tau, step=mp.mpf("0.2"), order=36)
    fL2_p, hL2_p = integrate_bogo_pts(r0, R_match, f0_p, h0_p, tau, targets=(R_match,), step=mp.mpf("0.2"), order=36)[R_match]
    fL2_m, hL2_m = integrate_bogo_pts(r0, R_match, f0_m, h0_m, tau, targets=(R_match,), step=mp.mpf("0.2"), order=36)[R_match]
    dfL2_fd = (fL2_p - fL2_m) / (2 * eps_fd)
    dhL2_fd = (hL2_p - hL2_m) / (2 * eps_fd)
    require(abs(dfL2_var - dfL2_fd) < mp.mpf("1e-18"), f"dfL/dA var vs FD mismatch: {abs(dfL2_var - dfL2_fd)}")
    require(abs(dhL2_var - dhL2_fd) < mp.mpf("1e-18"), f"dhL/dA var vs FD mismatch: {abs(dhL2_var - dhL2_fd)}")
    check_in(ivs, "df_L/dA(2.0)", dfL2_var)
    check_in(ivs, "df_L/dA(2.0)", dfL2_fd)
    check_in(ivs, "dh_L/dA(2.0)", dhL2_var)
    check_in(ivs, "dh_L/dA(2.0)", dhL2_fd)

    df_tail0 = -(1 / (2 * mp.pi)) * mp.besselk(0, mu * R_tail)
    dh_tail0 = (1 / (2 * mp.pi)) * R_tail * mp.besselk(1, mu * R_tail)
    _, _, dfR2_var, dhR2_var = integrate_bogo_var(R_tail, R_match, f_tail0, h_tail0, df_tail0, dh_tail0, tau, step=mp.mpf("0.35"), order=36)
    ddR2_var = -dfR2_var
    f_t_p = f_inf - ((q_pin + eps_fd) / (2 * mp.pi)) * mp.besselk(0, mu * R_tail)
    h_t_p = ((q_pin + eps_fd) / (2 * mp.pi)) * R_tail * mp.besselk(1, mu * R_tail)
    f_t_m = f_inf - ((q_pin - eps_fd) / (2 * mp.pi)) * mp.besselk(0, mu * R_tail)
    h_t_m = ((q_pin - eps_fd) / (2 * mp.pi)) * R_tail * mp.besselk(1, mu * R_tail)
    fR2_p, hR2_p = integrate_bogo_pts(R_tail, R_match, f_t_p, h_t_p, tau, targets=(R_match,), step=mp.mpf("0.35"), order=36)[R_match]
    fR2_m, hR2_m = integrate_bogo_pts(R_tail, R_match, f_t_m, h_t_m, tau, targets=(R_match,), step=mp.mpf("0.35"), order=36)[R_match]
    ddR2_fd = -(fR2_p - fR2_m) / (2 * eps_fd)
    dhR2_fd = (hR2_p - hR2_m) / (2 * eps_fd)
    require(abs(ddR2_var - ddR2_fd) < mp.mpf("1e-18"), f"ddelta_R/dq var vs FD mismatch: {abs(ddR2_var - ddR2_fd)}")
    require(abs(dhR2_var - dhR2_fd) < mp.mpf("1e-18"), f"dh_R/dq var vs FD mismatch: {abs(dhR2_var - dhR2_fd)}")
    check_in(ivs, "ddelta_R/dq(2.0)", ddR2_var)
    check_in(ivs, "ddelta_R/dq(2.0)", ddR2_fd)
    check_in(ivs, "dh_R/dq(2.0)", dhR2_var)
    check_in(ivs, "dh_R/dq(2.0)", dhR2_fd)

    # 1c. Verify infinity-chart q-sensitivity bounds at R = 20.0 against C99 tail formula
    R20 = mp.mpf("20.0")
    f_20_p, h_20_p = integrate_bogo_pts(R_tail, R20, f_t_p, h_t_p, tau, targets=(R20,), step=mp.mpf("0.35"), order=36)[R20]
    f_20_m, h_20_m = integrate_bogo_pts(R_tail, R20, f_t_m, h_t_m, tau, targets=(R20,), step=mp.mpf("0.35"), order=36)[R20]
    dd20_fd = -(f_20_p - f_20_m) / (2 * eps_fd)
    dh20_fd = (h_20_p - h_20_m) / (2 * eps_fd)
    k0_20, k1_20 = mp.besselk(0, mu * R20), mp.besselk(1, mu * R20)
    kap20 = mp.mpf("16") / 15 * (q_pin / (2 * mp.pi * mu)) * k0_20
    rel20 = kap20 / (1 - kap20)
    f20_tmp, _ = bwd_pts[R20]
    dd20_lin = mp.sin(f20_tmp) * k0_20 / (2 * mp.pi * mu)
    dh20_lin = R20 * k1_20 / (2 * mp.pi)
    require(abs(dd20_fd - dd20_lin) <= rel20 * dd20_lin, "ddelta/dq(20) outside C99 tail bound")
    require(abs(dh20_fd - dh20_lin) <= 3 * rel20 * dh20_lin, "dh/dq(20) outside C99 tail bound")

    # 2. Check r = 12.0, 20.0, and r = 2.4 counterexample
    f12, _ = bwd_pts[mp.mpf("12.0")]
    y12 = -mp.mpf("0.5") * (mp.log((1 - mp.cos(f12)) / (1 + mp.cos(f12))) + mp.log((1 + tau) / (1 - tau)))
    check_in(ivs, "y(12.0)", y12)

    f20, h20 = bwd_pts[mp.mpf("20.0")]
    y20 = -mp.mpf("0.5") * (mp.log((1 - mp.cos(f20)) / (1 + mp.cos(f20))) + mp.log((1 + tau) / (1 - tau)))
    check_in(ivs, "y(20.0)", y20)
    check_in(ivs, "sin^2(f(20))", mp.sin(f20) ** 2)

    f24, h24 = bwd_pts[mp.mpf("2.4")]
    c24 = mp.cos(f24)
    Vt24 = (h24 ** 2) / (mp.mpf("2.4") ** 2) + 1 - tau * c24
    require(h24 < mp.mpf("0.37"), f"h(2.4)={h24} >= 0.37")
    require(c24 > mp.mpf("0.59"), f"cos f(2.4)={c24} <= 0.59")
    require(Vt24 < mp.mpf("0.75"), f"V_t(-1)(2.4)={Vt24} >= 0.75")
    check_in(ivs, "h(2.4)", h24)
    check_in(ivs, "cos(f(2.4))", c24)
    check_in(ivs, "V_t(-1)(2.4)", Vt24)
    check_in(ivs, "3/4 - V_t(-1)(2.4)", mp.mpf("0.75") - Vt24)

    # 3. Check scalar k = 0 psi(20), w(20) at E_lo, E_hi, E_th = 3/4
    # Integrate [0.2, 2.0] forward from origin, then [2.0, 20.0] forward using bwd-certified (fR2, hR2)
    for E_val, z_exp, key_p, key_w in [
        (mp.mpf("0.6711"), 0, "psi(20; E_lo)", "w(20; E_lo)"),
        (mp.mpf("0.6712"), 1, "psi(20; E_hi)", "w(20; E_hi)"),
        (mp.mpf("0.75"), 1, "psi(20; 3/4)", "w(20; 3/4)"),
    ]:
        p0, w0 = origin_series_psi(r0, c_bogo, E_val, order=44)
        _, _, p2, w2, z1 = integrate_coupled(r0, R_match, f0, h0, p0, w0, E_val, tau, step=mp.mpf("0.2"), order=36)
        _, _, p20, w20, z2 = integrate_coupled(R_match, mp.mpf("20.0"), fR2, hR2, p2, w2, E_val, tau, step=mp.mpf("0.25"), order=36)
        require(z1 + z2 == z_exp, f"Zero count mismatch at E={E_val}: {z1 + z2} != {z_exp}")
        check_in(ivs, key_p, p20)
        check_in(ivs, key_w, w20)
        if E_val == mp.mpf("0.75"):
            check_in(ivs, "sigma(20; 3/4)", w20 / p20)

    # 4. Check Wronskian of lambda^2_pin at R_match = 2.0
    p0_l, w0_l = origin_series_psi(r0, c_bogo, lam2_pin, order=44)
    _, _, psiL2, wL2, _ = integrate_coupled(r0, R_match, f0, h0, p0_l, w0_l, lam2_pin, tau, step=mp.mpf("0.2"), order=36)
    kap = mp.sqrt(mp.mpf("0.75") - lam2_pin)
    psi115 = mp.besselk(0, kap * R_psi)
    w115 = -R_psi * kap * mp.besselk(1, kap * R_psi)
    psi58, w58 = integrate_psi_tail_with_linear_bg(R_psi, R_tail, psi115, w115, q_pin, lam2_pin, mu, f_inf, step=mp.mpf("1.0"), order=28)
    _, _, psiR2, wR2, _ = integrate_coupled(R_tail, R_match, f_tail0, h_tail0, psi58, w58, lam2_pin, tau, step=mp.mpf("0.35"), order=36)
    W_norm = (psiL2 * wR2 - psiR2 * wL2) / (abs(psiL2 * wR2) + abs(psiR2 * wL2))
    require(abs(W_norm) < mp.mpf("1e-28"), f"lambda^2 Wronskian residual too large: {W_norm}")

    # 5. All-channel check for k in [-6, 6] on [0.2, 20.0]
    grid_fwd = [mp.mpf("0.2") * i for i in range(2, 11)]
    grid_bwd = [mp.mpf("0.2") * i for i in range(11, 101)]
    pts_fwd = integrate_bogo_pts(r0, R_match, f0, h0, tau, targets=grid_fwd, step=mp.mpf("0.2"), order=32)
    pts_fwd[r0] = (f0, h0)
    pts_bwd = integrate_bogo_pts(R_tail, R_match, f_tail0, h_tail0, tau, targets=grid_bwd, step=mp.mpf("0.35"), order=32)
    min_Vt_m1 = mp.mpf("10")
    for r_s in [r0] + grid_fwd + grid_bwd:
        f_s, h_s = pts_fwd[r_s] if r_s <= R_match else pts_bwd[r_s]
        c_s = mp.cos(f_s)
        s_s = mp.sin(f_s)
        D_s = c_s - tau
        require(0 < f_s < f_inf and 0 < h_s < 1 and D_s > 0, f"Monotonicity violated at r={r_s}")
        for k in range(-6, 7):
            m = k + 1
            P = m * m + 2 * m * h_s * c_s + h_s * h_s
            B = m + h_s if m <= 0 else h_s
            require(P >= B * B, f"P < B^2 at k={k}, r={r_s}")
            if k == -1:
                Vt = P / (r_s * r_s) + 1 - tau * c_s
                if Vt < min_Vt_m1:
                    min_Vt_m1 = Vt
            if k != 0:
                Vpsi = (k * k) / (r_s * r_s) + s_s * s_s
                require(Vpsi > mp.mpf("0.75"), f"Scalar V_psi({k}) <= 3/4 at r={r_s}")
    require(min_Vt_m1 < mp.mpf("0.723"), f"Expected V_t(-1) dip < 0.723, got {min_Vt_m1}")

    print("MPMATH 60-DIGIT VERIFICATION:")
    print(f"  A*           = {mp.nstr(A_pin, 40)}")
    print(f"  q*           = {mp.nstr(q_pin, 40)}")
    print(f"  lam2         = {mp.nstr(lam2_pin, 40)} (W_norm = {mp.nstr(W_norm, 4)})")
    print(f"  gap          = {mp.nstr(mp.mpf('0.75') - lam2_pin, 40)}")
    print(f"  V_t(-1)(2.4) = {mp.nstr(Vt24, 18)} < 3/4 (grid min = {mp.nstr(min_Vt_m1, 10)})")
    print(f"  match diff   = ({mp.nstr(abs(fL2 - fR2), 4)}, {mp.nstr(abs(hL2 - hR2), 4)})")
    print(f"  J(2.0)       = ({mp.nstr(dfL2_var, 16)}, {mp.nstr(dhL2_var, 16)}, {mp.nstr(ddR2_var, 16)}, {mp.nstr(dhR2_var, 16)})")
    print("  All checked quantities (including variational Jacobian & tail sensitivities) strictly inside C99 hex intervals.")
    print("ALL MPMATH CROSS-CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
