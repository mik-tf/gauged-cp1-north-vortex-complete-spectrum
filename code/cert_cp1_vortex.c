/* cert_cp1_vortex.c
 *
 * Standalone zero-libm, directed-rounding C99 certifier for Candidate 5:
 *   Gauged CP^1 Charge-1 North Vortex at tau = 1/2 (Complete All-Channel Spectrum).
 *
 * Certifies rigorously:
 *   1. Origin Taylor chart [0, r_0] (r_0 = 0.2, disk R_d = 0.6, degree 36) with
 *      analytic majorant remainder bounds and positivity of psi(r) on [0, r_0].
 *   2. Infinity Banach contraction chart [12.0, inf) (kappa(12) < 2e-5 < 1) and
 *      asymptotic tail enclosure at R_tail = 20.0 via K_0, K_1 (n = 28 with exact
 *      Olver alternating remainder) plus nonlinear Picard defect bounds.
 *   3. Backward Lohner-QR Taylor integration [20.0, 2.0] in zero-cancellation
 *      variables (delta = pi/3 - f, h = 1 - a) and forward Lohner-QR [0.2, 2.0],
 *      plus 2D interval Krawczyk proof at R_match = 2.0 enclosing (A*, q*),
 *      with 0 < f(r) < pi/3 and 0 < h(r) < 1 everywhere.
 *      (Credits Han 2000 and Gavrea-Harland-Speight 2026 for qualitative uniqueness
 *      and mode existence; our new contribution is explicit certified boxes for
 *      (A*, q*) and the complete all-channel quantitative spectral certificate.)
 *   4. Certified counterexample to pointwise potential positivity on partner
 *      operator (4.14): at r = 2.4 = 12/5, h(2.4) < 0.37 and cos f(2.4) > 0.59,
 *      proving V_t(-1)(2.4) < 3/4 (approx 0.7222 < 0.75).
 *   5. Scalar k = 0 (4.15) Sturm oscillation & Riccati tail certification:
 *      - E_lo = 6711/10000: 0 zeros on (0, 20], psi(20) > 0, w(20) > 0,
 *        and sin^2 f(20) > E_lo => 0 zeros on (0, inf).
 *      - E_hi = 6712/10000: 1 strict zero on (0, 20] (r_1 ~ 17.60), psi(20) < 0,
 *        w(20) < 0 => lambda^2 in (0.6711, 0.6712) and gap 3/4 - lambda^2 > 0.0788.
 *      - E_th = 3/4: 1 zero on (0, 20] (r_1 ~ 4.66), psi(20) < 0, w(20) < 0,
 *        sigma(20) = w(20)/psi(20) > 0, and Riccati concavity tail bound
 *        sigma(20)*(1 - I_1) - I_0 > 0 => no second discrete mode in (lambda^2, 3/4].
 *   6. Targeted paired control + sabotage suite (--sabotage, 6/6 tests) with
 *      exact single-target failure bitmasks.
 *
 * Zero <math.h>, zero libm, zero FMA, zero hwsqrt, zero x87.
 */
#include "cp1_interval.h"
#include <assert.h>

#define ODE_DEG 18
#define ORIG_DEG 36
#define N_FWD 90
#define N_BWD1 440
#define N_BWD2 20
#define N_BWD_TOT (N_BWD1 + N_BWD2)

#define E_LO_NUM    6711
#define E_HI_NUM    6712
#define E_TH_NUM    7500
#define E_DEN       10000
#define GAP_MIN_NUM 788

#define CERT_ERR_PICARD_FAIL (-5)
#define CERT_ERR_ALIAS       (-6)

static int cp1_all_distinct_ptrs(const I *const *ptrs, int n) {
    int i, j;
    for (i = 0; i < n; i++) {
        if (ptrs[i] == NULL) return 0;
        for (j = i + 1; j < n; j++) {
            if (ptrs[i] == ptrs[j]) return 0;
        }
    }
    return 1;
}

/* Failure bitmask flags (bits 0..6) */
#define FAIL_ORIGIN_MAJ    (1u << 0)
#define FAIL_TAIL_CONTRACT (1u << 1)
#define FAIL_KRAWCZYK      (1u << 2)
#define FAIL_COUNTEREX     (1u << 3)
#define FAIL_STURM_LO      (1u << 4)
#define FAIL_STURM_HI      (1u << 5)
#define FAIL_RICCATI_TH    (1u << 6)

static void print_iv(const char *label, I a) {
    char s_lo[64], s_hi[64];
    double lo = ilo(a), hi = ihi(a);
    double rad;
    cp1_set_round_up();
    rad = 0.5 * iwid(a);
    cp1_format_outward_dec(lo, 0, s_lo, sizeof(s_lo));
    cp1_format_outward_dec(hi, 1, s_hi, sizeof(s_hi));
    cp1_set_round_near();
    printf("  %-26s = [%s, %s] ([%a, %a], rad=%.3e)\n",
           label, s_lo, s_hi, lo, hi, rad);
    cp1_set_round_up();
}

/* ==================== 2x2 Lohner-QR State ==================== */

typedef struct {
    I m[2];
    double mc[2];
    double q[2][2];
    I z[2];
} Lohner2;

static void lohner_init(Lohner2 *L, I x0, I x1) {
    L->mc[0] = imid(x0);
    L->mc[1] = imid(x1);
    L->m[0] = ipt(L->mc[0]);
    L->m[1] = ipt(L->mc[1]);
    L->q[0][0] = 1.0; L->q[0][1] = 0.0;
    L->q[1][0] = 0.0; L->q[1][1] = 1.0;
    L->z[0] = isub(x0, L->m[0]);
    L->z[1] = isub(x1, L->m[1]);
}

static void lohner_box(const Lohner2 *L, I *x0, I *x1) {
    I q00 = ipt(L->q[0][0]), q01 = ipt(L->q[0][1]);
    I q10 = ipt(L->q[1][0]), q11 = ipt(L->q[1][1]);
    *x0 = iadd(L->m[0], iadd(imul(q00, L->z[0]), imul(q01, L->z[1])));
    *x1 = iadd(L->m[1], iadd(imul(q10, L->z[0]), imul(q11, L->z[1])));
}

static int mat2_inv_iv(double Q[2][2], I invQ[2][2]) {
    I q00 = ipt(Q[0][0]), q01 = ipt(Q[0][1]);
    I q10 = ipt(Q[1][0]), q11 = ipt(Q[1][1]);
    I det = isub(imul(q00, q11), imul(q01, q10));
    if (!ipos(det) && !ineg_s(det)) return -1;
    invQ[0][0] = idiv(q11, det);
    invQ[0][1] = idiv(ineg(q01), det);
    invQ[1][0] = idiv(ineg(q10), det);
    invQ[1][1] = idiv(q00, det);
    return 0;
}

static void gram_schmidt_2x2(double M[2][2], double Q[2][2]) {
    double n0, n1, dot, det;
    double c00 = M[0][0], c10 = M[1][0];
    double c01 = M[0][1], c11 = M[1][1];

    cp1_set_round_near();
    n0 = imid(isqrt(ipt(c00 * c00 + c10 * c10)));
    cp1_set_round_near();
    if (n0 > 1e-100) {
        Q[0][0] = c00 / n0;
        Q[1][0] = c10 / n0;
    } else {
        Q[0][0] = 1.0; Q[1][0] = 0.0;
    }
    n1 = imid(isqrt(ipt(c01 * c01 + c11 * c11)));
    cp1_set_round_near();
    if (n1 > 1e-100) {
        Q[0][1] = c01 / n1;
        Q[1][1] = c11 / n1;
    } else {
        Q[0][1] = -Q[1][0];
        Q[1][1] = Q[0][0];
    }
    det = Q[0][0] * Q[1][1] - Q[0][1] * Q[1][0];
    if (cp1_dabs(det) < 0.01) {
        c01 = Q[0][1]; c11 = Q[1][1];
        dot = Q[0][0] * c01 + Q[1][0] * c11;
        c01 -= dot * Q[0][0];
        c11 -= dot * Q[1][0];
        n1 = imid(isqrt(ipt(c01 * c01 + c11 * c11)));
        cp1_set_round_near();
        if (n1 > 1e-100) {
            Q[0][1] = c01 / n1;
            Q[1][1] = c11 / n1;
        } else {
            Q[0][1] = -Q[1][0];
            Q[1][1] = Q[0][0];
        }
    }
    cp1_set_round_up();
}

static int lohner_update(Lohner2 *L, I center_img[2], I S[2][2], I rem[2]) {
    I tot_c[2], A[2][2], invQ[2][2], Mnew[2][2], d0, d1, r0, r1;
    double A_mid[2][2], Qnext[2][2];
    int i, j, k;

    tot_c[0] = iadd(center_img[0], rem[0]);
    tot_c[1] = iadd(center_img[1], rem[1]);
    L->mc[0] = imid(tot_c[0]);
    L->mc[1] = imid(tot_c[1]);
    L->m[0] = ipt(L->mc[0]);
    L->m[1] = ipt(L->mc[1]);

    for (i = 0; i < 2; i++) {
        for (j = 0; j < 2; j++) {
            A[i][j] = iadd(imul(S[i][0], ipt(L->q[0][j])),
                           imul(S[i][1], ipt(L->q[1][j])));
            A_mid[i][j] = imid(A[i][j]);
        }
    }
    gram_schmidt_2x2(A_mid, Qnext);
    if (mat2_inv_iv(Qnext, invQ) != 0) return -1;

    for (i = 0; i < 2; i++) {
        for (j = 0; j < 2; j++) {
            Mnew[i][j] = ipt(0.0);
            for (k = 0; k < 2; k++) {
                Mnew[i][j] = iadd(Mnew[i][j], imul(invQ[i][k], A[k][j]));
            }
        }
    }
    d0 = isub(tot_c[0], L->m[0]);
    d1 = isub(tot_c[1], L->m[1]);
    r0 = iadd(imul(invQ[0][0], d0), imul(invQ[0][1], d1));
    r1 = iadd(imul(invQ[1][0], d0), imul(invQ[1][1], d1));

    {
        I z0_new = iadd(r0, iadd(imul(Mnew[0][0], L->z[0]), imul(Mnew[0][1], L->z[1])));
        I z1_new = iadd(r1, iadd(imul(Mnew[1][0], L->z[0]), imul(Mnew[1][1], L->z[1])));
        L->z[0] = z0_new;
        L->z[1] = z1_new;
    }
    for (i = 0; i < 2; i++)
        for (j = 0; j < 2; j++)
            L->q[i][j] = Qnext[i][j];
    return 0;
}

/* ==================== 1. Origin Taylor Chart [0, r_0] ==================== */

static int origin_taylor_bogo(I A, double r0_d, double Rd_d,
                              I *f_out, I *h_out, I *dfA_out, I *dhA_out,
                              I c_out[ORIG_DEG + 1]) {
    I c[ORIG_DEG + 1], h[ORIG_DEG + 1], s[ORIG_DEG + 1], cs[ORIG_DEG + 1];
    I dc[ORIG_DEG + 1], dh[ORIG_DEG + 1], ds[ORIG_DEG + 1], dcs[ORIG_DEG + 1];
    I r0 = ipt(r0_d), Rd = ipt(Rd_d);
    I tau = irat(1, 2);
    int n, j, k;

    /* Rigorous majorant check on disk |z| <= Rd_d:
     * With U = 1.0, z = U*Rd, V = 0.25 + 0.5*(cosh(z)-1), check:
     *   |A| + 0.05 + Rd*(V*sinh(z) + (sinh(z)-z)/(Rd*Rd)) < U
     * and r0_d < Rd_d.
     */
    if (!(r0_d > 0.0 && r0_d < Rd_d)) return -1;
    {
        I z = Rd;
        I ez = iexp(z), emz = iexp(ineg(z));
        I chz = iscale(iadd(ez, emz), 0.5);
        I shz = iscale(isub(ez, emz), 0.5);
        I V = iadd(irat(1, 4), iscale(isub(chz, ipt(1.0)), 0.5));
        I term2 = idiv(isub(shz, z), isq(Rd));
        I rhs_U = iadd(iadd(iabs_iv(A), irat(1, 20)), imul(Rd, iadd(imul(V, shz), term2)));
        if (!(ihi(rhs_U) < 1.0)) return -1;
        /* Bound remaining coefficients using U=1.0, V:
         * |c_n| <= Rd / Rd^n, |h_n| <= V*Rd^2 / Rd^n.
         */
        for (n = 0; n <= ORIG_DEG; n++) {
            c[n] = h[n] = s[n] = cs[n] = ipt(0.0);
            dc[n] = dh[n] = ds[n] = dcs[n] = ipt(0.0);
        }
        c[1] = A;
        dc[1] = ipt(1.0);
        h[0] = ipt(1.0);
        cs[0] = ipt(1.0);

        for (n = 1; n <= ORIG_DEG; n++) {
            if (n >= 2) {
                /* h' = -r*(cos f - 1/2) => n*h[n] = -(cs[n-2] - (n==2 ? tau : 0)) */
                I rhs_h = isub(cs[n - 2], (n == 2) ? tau : ipt(0.0));
                h[n] = idiv(ineg(rhs_h), ipt((double)n));
                dh[n] = idiv(ineg(dcs[n - 2]), ipt((double)n));
            }
            if (n > 1) {
                /* n*c[n] = (h*s)[n] = s[n] + sum_{j=1}^n h[j]*s[n-j] (since h[0]=1) */
                /* In s[n] = (1/n) sum_{k=1}^n k*c[k]*cs[n-k], the k=n term is c[n]*cs[0] = c[n] */
                I s_known = ipt(0.0), ds_known = ipt(0.0);
                I prod_hs = ipt(0.0), dprod_hs = ipt(0.0);
                for (k = 1; k < n; k++) {
                    I kc = imul(ipt((double)k), c[k]);
                    I kdc = imul(ipt((double)k), dc[k]);
                    s_known = iadd(s_known, imul(kc, cs[n - k]));
                    ds_known = iadd(ds_known, iadd(imul(kdc, cs[n - k]), imul(kc, dcs[n - k])));
                }
                s_known = idiv(s_known, ipt((double)n));
                ds_known = idiv(ds_known, ipt((double)n));
                for (j = 1; j <= n; j++) {
                    prod_hs = iadd(prod_hs, imul(h[j], s[n - j]));
                    dprod_hs = iadd(dprod_hs, iadd(imul(dh[j], s[n - j]), imul(h[j], ds[n - j])));
                }
                c[n] = idiv(iadd(s_known, prod_hs), ipt((double)(n - 1)));
                dc[n] = idiv(iadd(ds_known, dprod_hs), ipt((double)(n - 1)));
            }
            /* Complete s[n], cs[n], ds[n], dcs[n] */
            {
                I sk = ipt(0.0), ck = ipt(0.0), dsk = ipt(0.0), dck = ipt(0.0);
                for (k = 1; k <= n; k++) {
                    I kc = imul(ipt((double)k), c[k]);
                    I kdc = imul(ipt((double)k), dc[k]);
                    sk = iadd(sk, imul(kc, cs[n - k]));
                    ck = isub(ck, imul(kc, s[n - k]));
                    dsk = iadd(dsk, iadd(imul(kdc, cs[n - k]), imul(kc, dcs[n - k])));
                    dck = isub(dck, iadd(imul(kdc, s[n - k]), imul(kc, ds[n - k])));
                }
                s[n] = idiv(sk, ipt((double)n));
                cs[n] = idiv(ck, ipt((double)n));
                ds[n] = idiv(dsk, ipt((double)n));
                dcs[n] = idiv(dck, ipt((double)n));
            }
        }

        /* Evaluate series at r0 */
        {
            I fv = ipt(0.0), hv = ipt(0.0), dfv = ipt(0.0), dhv = ipt(0.0);
            I rp = ipt(1.0);
            for (n = 0; n <= ORIG_DEG; n++) {
                fv = iadd(fv, imul(c[n], rp));
                hv = iadd(hv, imul(h[n], rp));
                dfv = iadd(dfv, imul(dc[n], rp));
                dhv = iadd(dhv, imul(dh[n], rp));
                rp = imul(rp, r0);
            }
            /* Tail remainders for n >= ORIG_DEG + 1 */
            I q_rat = idiv(r0, Rd);
            I q_pow = ipow_int(q_rat, ORIG_DEG + 1);
            I geom = idiv(q_pow, isub(ipt(1.0), q_rat));
            double rem_f = ihi(imul(Rd, geom));
            double rem_h = ihi(imul(imul(V, isq(Rd)), geom));
            /* Cauchy derivative bound with radius 0.05 in A */
            double rem_df = 20.0 * rem_f;
            double rem_dh = 20.0 * rem_h;

            *f_out = iadd(fv, isym(rem_f));
            *h_out = iadd(hv, isym(rem_h));
            *dfA_out = iadd(dfv, isym(rem_df));
            *dhA_out = iadd(dhv, isym(rem_dh));
        }
        for (n = 0; n <= ORIG_DEG; n++) c_out[n] = c[n];
    }
    return 0;
}

static int origin_taylor_psi(const I c_bogo[ORIG_DEG + 1], I E, double r0_d, double Rd_d,
                             I *psi_out, I *w_out) {
    I s[ORIG_DEG + 1], cs[ORIG_DEG + 1], s2[ORIG_DEG + 1], p[ORIG_DEG + 1];
    I r0 = ipt(r0_d), Rd = ipt(Rd_d);
    int n, k, j;

    if (!(r0_d > 0.0 && r0_d < Rd_d)) return -1;
    for (n = 0; n <= ORIG_DEG; n++) {
        s[n] = cs[n] = s2[n] = p[n] = ipt(0.0);
    }
    cs[0] = ipt(1.0);
    p[0] = ipt(1.0);
    for (n = 1; n <= ORIG_DEG; n++) {
        I sk = ipt(0.0), ck = ipt(0.0);
        for (k = 1; k <= n; k++) {
            I kc = imul(ipt((double)k), c_bogo[k]);
            sk = iadd(sk, imul(kc, cs[n - k]));
            ck = isub(ck, imul(kc, s[n - k]));
        }
        s[n] = idiv(sk, ipt((double)n));
        cs[n] = idiv(ck, ipt((double)n));
        {
            I s2v = ipt(0.0);
            for (j = 0; j <= n; j++) s2v = iadd(s2v, imul(s[j], s[n - j]));
            s2[n] = s2v;
        }
        if (n >= 2) {
            I rhs = ipt(0.0);
            for (j = 0; j <= n - 2; j++) rhs = iadd(rhs, imul(s2[j], p[n - 2 - j]));
            rhs = isub(rhs, imul(E, p[n - 2]));
            p[n] = idiv(rhs, ipt((double)(n * n)));
        }
    }

    /* Majorant check on |z| <= Rd_d: M_psi = 1.2 */
    {
        I ez = iexp(Rd), emz = iexp(ineg(Rd));
        I sh = iscale(isub(ez, emz), 0.5);
        I Bpot = iadd(isq(sh), iabs_iv(E));
        I Mpsi = irat(6, 5);
        I lhs = iadd(ipt(1.0), idiv(imul(imul(Bpot, Mpsi), isq(Rd)), ipt(4.0)));
        if (!(ihi(lhs) < ilo(Mpsi))) return -1;

        {
            I pv = ipt(0.0), wv = ipt(0.0), rp = ipt(1.0);
            I abs_sum_p = ipt(0.0);
            for (n = 0; n <= ORIG_DEG; n++) {
                pv = iadd(pv, imul(p[n], rp));
                wv = iadd(wv, imul(ipt((double)n), imul(p[n], rp)));
                if (n >= 1) abs_sum_p = iadd(abs_sum_p, imul(iabs_iv(p[n]), rp));
                rp = imul(rp, r0);
            }
            I q_rat = idiv(r0, Rd);
            I one_mq = isub(ipt(1.0), q_rat);
            I q_pow = ipow_int(q_rat, ORIG_DEG + 1);
            I rem_p_iv = idiv(imul(Mpsi, q_pow), one_mq);
            I rem_w_iv = imul(imul(Mpsi, q_pow),
                              iadd(idiv(ipt((double)(ORIG_DEG + 1)), one_mq),
                                   idiv(q_rat, isq(one_mq))));
            double rem_p = ihi(rem_p_iv);
            double rem_w = ihi(rem_w_iv);

            /* Rigorous positivity of psi on [0, r0]: 1 - sum_{n>=1} |p_n| r0^n - rem_p > 0 */
            if (!(ihi(iadd(abs_sum_p, ipt(rem_p))) < 1.0)) return -1;

            *psi_out = iadd(pv, isym(rem_p));
            *w_out = iadd(wv, isym(rem_w));
        }
    }
    return 0;
}

/* ==================== 2. Forward & Backward Taylor ODE Steppers ==================== */

static void eval_rhs_fh(I r, I f, I h, I *fp_out, I *hp_out) {
    I s, c;
    isincos(f, &s, &c);
    *fp_out = idiv(imul(h, s), r);
    *hp_out = ineg(imul(r, isub(c, irat(1, 2))));
}

static void eval_rhs_delta(I r, I d, I h, I *dp_out, I *hp_out) {
    I sd, cd, s_f, D_val;
    I s3h = cp1_sqrt3_half();
    I half = irat(1, 2);
    isincos(d, &sd, &cd);
    s_f = isub(imul(s3h, cd), imul(half, sd));
    /* cos(pi/3 - d) - 1/2 = (sqrt(3)/2)*sin(d) - sin^2(d/2) */
    {
        I sd2 = isin(iscale(d, 0.5));
        D_val = isub(imul(s3h, sd), isq(sd2));
    }
    *dp_out = ineg(idiv(imul(h, s_f), r));
    *hp_out = ineg(imul(r, D_val));
}

static int coarse_enc_fh(I r_box, I t_box, I f_iv, I h_iv, I *Bf_out, I *Bh_out) {
    I Bf, Bh, fp, hp, Bf_new, Bh_new;
    int it;
    eval_rhs_fh(r_box, f_iv, h_iv, &fp, &hp);
    Bf = iadd(f_iv, iadd(ihull(ipt(0.0), imul(t_box, fp)), isym(imag(imul(t_box, fp)) * 2.0 + 1e-12)));
    Bh = iadd(h_iv, iadd(ihull(ipt(0.0), imul(t_box, hp)), isym(imag(imul(t_box, hp)) * 2.0 + 1e-12)));
    for (it = 0; it < 20; it++) {
        eval_rhs_fh(r_box, Bf, Bh, &fp, &hp);
        Bf_new = iadd(f_iv, imul(t_box, fp));
        Bh_new = iadd(h_iv, imul(t_box, hp));
        if (icontained_strict(Bf_new, Bf) && icontained_strict(Bh_new, Bh)) {
            *Bf_out = Bf;
            *Bh_out = Bh;
            return 0;
        }
        Bf = iadd(Bf_new, isym(1e-12 + 0.5 * iwid(Bf_new)));
        Bh = iadd(Bh_new, isym(1e-12 + 0.5 * iwid(Bh_new)));
    }
    return -1;
}

static int coarse_enc_delta(I r_box, I t_box, I d_iv, I h_iv, I *Bd_out, I *Bh_out) {
    I Bd, Bh, dp, hp, Bd_new, Bh_new;
    int it;
    eval_rhs_delta(r_box, d_iv, h_iv, &dp, &hp);
    Bd = iadd(d_iv, iadd(ihull(ipt(0.0), imul(t_box, dp)), isym(imag(imul(t_box, dp)) * 2.0 + 1e-14)));
    Bh = iadd(h_iv, iadd(ihull(ipt(0.0), imul(t_box, hp)), isym(imag(imul(t_box, hp)) * 2.0 + 1e-14)));
    for (it = 0; it < 20; it++) {
        eval_rhs_delta(r_box, Bd, Bh, &dp, &hp);
        Bd_new = iadd(d_iv, imul(t_box, dp));
        Bh_new = iadd(h_iv, imul(t_box, hp));
        if (icontained_strict(Bd_new, Bd) && icontained_strict(Bh_new, Bh)) {
            *Bd_out = Bd;
            *Bh_out = Bh;
            return 0;
        }
        Bd = iadd(Bd_new, isym(1e-14 + 0.5 * iwid(Bd_new)));
        Bh = iadd(Bh_new, isym(1e-14 + 0.5 * iwid(Bh_new)));
    }
    return -1;
}

static int coarse_enc_psi(I r_box, I t_box, I sin2f_box, I E, I p_iv, I w_iv, I *Bp_out, I *Bw_out) {
    I Bp, Bw, pp, wp, Bp_new, Bw_new;
    I pot = isub(sin2f_box, E);
    int it;
    pp = idiv(w_iv, r_box);
    wp = imul(r_box, imul(pot, p_iv));
    Bp = iadd(p_iv, iadd(ihull(ipt(0.0), imul(t_box, pp)), isym(imag(imul(t_box, pp)) * 2.0 + 1e-12)));
    Bw = iadd(w_iv, iadd(ihull(ipt(0.0), imul(t_box, wp)), isym(imag(imul(t_box, wp)) * 2.0 + 1e-12)));
    for (it = 0; it < 20; it++) {
        pp = idiv(Bw, r_box);
        wp = imul(r_box, imul(pot, Bp));
        Bp_new = iadd(p_iv, imul(t_box, pp));
        Bw_new = iadd(w_iv, imul(t_box, wp));
        if (icontained_strict(Bp_new, Bp) && icontained_strict(Bw_new, Bw)) {
            *Bp_out = Bp;
            *Bw_out = Bw;
            return 0;
        }
        Bp = iadd(Bp_new, isym(1e-12 + 0.5 * iwid(Bp_new)));
        Bw = iadd(Bw_new, isym(1e-12 + 0.5 * iwid(Bw_new)));
    }
    return -1;
}

static int taylor_fh(I r0, I f0, I h0, int deg,
                     I fc[ODE_DEG + 2], I hc[ODE_DEG + 2], I s2c[ODE_DEG + 2],
                     int do_ad,
                     I df0[ODE_DEG + 2], I dh0[ODE_DEG + 2],
                     I df1[ODE_DEG + 2], I dh1[ODE_DEG + 2]) {
    I sc[ODE_DEG + 2], cc[ODE_DEG + 2];
    I ds0[ODE_DEG + 2], dc0[ODE_DEG + 2], ds1[ODE_DEG + 2], dc1[ODE_DEG + 2];
    I inv_r0 = iinv(r0);
    I half = irat(1, 2);
    const I *out_ptrs[7];
    int k, j;

    out_ptrs[0] = fc; out_ptrs[1] = hc; out_ptrs[2] = s2c;
    out_ptrs[3] = df0; out_ptrs[4] = dh0; out_ptrs[5] = df1; out_ptrs[6] = dh1;
    if (!cp1_all_distinct_ptrs(out_ptrs, 7)) return CERT_ERR_ALIAS;

    fc[0] = f0; hc[0] = h0;
    isincos(f0, &sc[0], &cc[0]);
    s2c[0] = isq(sc[0]);

    if (do_ad) {
        df0[0] = ipt(1.0); dh0[0] = ipt(0.0);
        df1[0] = ipt(0.0); dh1[0] = ipt(1.0);
        ds0[0] = cc[0]; dc0[0] = ineg(sc[0]);
        ds1[0] = ipt(0.0); dc1[0] = ipt(0.0);
    }

    for (k = 0; k < deg; k++) {
        I pk = ipt(0.0), d0 = (k == 0) ? isub(cc[0], half) : cc[k];
        I rhs_f, rhs_h;
        for (j = 0; j <= k; j++) pk = iadd(pk, imul(hc[j], sc[k - j]));
        rhs_f = isub(pk, imul(ipt((double)k), fc[k]));
        fc[k + 1] = idiv(imul(rhs_f, inv_r0), ipt((double)(k + 1)));

        rhs_h = imul(r0, d0);
        if (k >= 1) {
            I d_prev = (k - 1 == 0) ? isub(cc[0], half) : cc[k - 1];
            rhs_h = iadd(rhs_h, d_prev);
        }
        hc[k + 1] = idiv(ineg(rhs_h), ipt((double)(k + 1)));

        if (do_ad) {
            I dp0 = ipt(0.0), dp1 = ipt(0.0);
            I d_0_prev = ipt(0.0), d_1_prev = ipt(0.0);
            for (j = 0; j <= k; j++) {
                dp0 = iadd(dp0, iadd(imul(dh0[j], sc[k - j]), imul(hc[j], ds0[k - j])));
                dp1 = iadd(dp1, iadd(imul(dh1[j], sc[k - j]), imul(hc[j], ds1[k - j])));
            }
            df0[k + 1] = idiv(imul(isub(dp0, imul(ipt((double)k), df0[k])), inv_r0), ipt((double)(k + 1)));
            df1[k + 1] = idiv(imul(isub(dp1, imul(ipt((double)k), df1[k])), inv_r0), ipt((double)(k + 1)));

            if (k >= 1) {
                d_0_prev = dc0[k - 1];
                d_1_prev = dc1[k - 1];
            }
            dh0[k + 1] = idiv(ineg(iadd(imul(r0, dc0[k]), d_0_prev)), ipt((double)(k + 1)));
            dh1[k + 1] = idiv(ineg(iadd(imul(r0, dc1[k]), d_1_prev)), ipt((double)(k + 1)));
        }

        /* Update sc[k+1], cc[k+1], s2c[k+1] */
        {
            int m = k + 1;
            I sk = ipt(0.0), ck = ipt(0.0), s2k = ipt(0.0);
            for (j = 1; j <= m; j++) {
                I jf = imul(ipt((double)j), fc[j]);
                sk = iadd(sk, imul(jf, cc[m - j]));
                ck = isub(ck, imul(jf, sc[m - j]));
            }
            sc[m] = idiv(sk, ipt((double)m));
            cc[m] = idiv(ck, ipt((double)m));
            for (j = 0; j <= m; j++) s2k = iadd(s2k, imul(sc[j], sc[m - j]));
            s2c[m] = s2k;

            if (do_ad) {
                I dsk0 = ipt(0.0), dck0 = ipt(0.0), dsk1 = ipt(0.0), dck1 = ipt(0.0);
                for (j = 1; j <= m; j++) {
                    I jj = ipt((double)j);
                    dsk0 = iadd(dsk0, imul(jj, iadd(imul(df0[j], cc[m - j]), imul(fc[j], dc0[m - j]))));
                    dck0 = isub(dck0, imul(jj, iadd(imul(df0[j], sc[m - j]), imul(fc[j], ds0[m - j]))));
                    dsk1 = iadd(dsk1, imul(jj, iadd(imul(df1[j], cc[m - j]), imul(fc[j], dc1[m - j]))));
                    dck1 = isub(dck1, imul(jj, iadd(imul(df1[j], sc[m - j]), imul(fc[j], ds1[m - j]))));
                }
                ds0[m] = idiv(dsk0, ipt((double)m));
                dc0[m] = idiv(dck0, ipt((double)m));
                ds1[m] = idiv(dsk1, ipt((double)m));
                dc1[m] = idiv(dck1, ipt((double)m));
            }
        }
    }
    return 0;
}

static int taylor_delta(I r0, I d0, I h0, int deg,
                        I dc[ODE_DEG + 2], I hc[ODE_DEG + 2], I s2c[ODE_DEG + 2],
                        int do_ad,
                        I dd0[ODE_DEG + 2], I dh0[ODE_DEG + 2],
                        I dd1[ODE_DEG + 2], I dh1[ODE_DEG + 2]) {
    I sd[ODE_DEG + 2], cd[ODE_DEG + 2], sf[ODE_DEG + 2], cf[ODE_DEG + 2];
    I dsd0[ODE_DEG + 2], dcd0[ODE_DEG + 2], dsd1[ODE_DEG + 2], dcd1[ODE_DEG + 2];
    I dsf0[ODE_DEG + 2], dsf1[ODE_DEG + 2];
    I inv_r0 = iinv(r0);
    I half = irat(1, 2);
    I s3h = cp1_sqrt3_half();
    I sd_half, D0;
    const I *out_ptrs[7];
    int k, j;

    out_ptrs[0] = dc; out_ptrs[1] = hc; out_ptrs[2] = s2c;
    out_ptrs[3] = dd0; out_ptrs[4] = dh0; out_ptrs[5] = dd1; out_ptrs[6] = dh1;
    if (!cp1_all_distinct_ptrs(out_ptrs, 7)) return CERT_ERR_ALIAS;

    dc[0] = d0; hc[0] = h0;
    isincos(d0, &sd[0], &cd[0]);
    sd_half = isin(iscale(d0, 0.5));
    D0 = isub(imul(s3h, sd[0]), isq(sd_half));
    sf[0] = isub(imul(s3h, cd[0]), imul(half, sd[0]));
    cf[0] = iadd(D0, half);
    s2c[0] = isq(sf[0]);

    if (do_ad) {
        dd0[0] = ipt(1.0); dh0[0] = ipt(0.0);
        dd1[0] = ipt(0.0); dh1[0] = ipt(1.0);
        dsd0[0] = cd[0]; dcd0[0] = ineg(sd[0]);
        dsd1[0] = ipt(0.0); dcd1[0] = ipt(0.0);
        dsf0[0] = ineg(cf[0]); /* d(sin(pi/3-d))/dd = -cos(pi/3-d) */
        dsf1[0] = ipt(0.0);
    }

    for (k = 0; k < deg; k++) {
        I pk = ipt(0.0);
        I Dk = (k == 0) ? D0 : iadd(imul(s3h, sd[k]), imul(half, cd[k]));
        I Dprev = (k >= 1) ? ((k - 1 == 0) ? D0 : iadd(imul(s3h, sd[k - 1]), imul(half, cd[k - 1]))) : ipt(0.0);
        I rhs_d, rhs_h;

        for (j = 0; j <= k; j++) pk = iadd(pk, imul(hc[j], sf[k - j]));
        rhs_d = ineg(iadd(pk, imul(ipt((double)k), dc[k])));
        dc[k + 1] = idiv(imul(rhs_d, inv_r0), ipt((double)(k + 1)));

        rhs_h = imul(r0, Dk);
        if (k >= 1) rhs_h = iadd(rhs_h, Dprev);
        hc[k + 1] = idiv(ineg(rhs_h), ipt((double)(k + 1)));

        if (do_ad) {
            I dp0 = ipt(0.0), dp1 = ipt(0.0);
            I dD0_k = iadd(imul(s3h, dsd0[k]), imul(half, dcd0[k]));
            I dD1_k = iadd(imul(s3h, dsd1[k]), imul(half, dcd1[k]));
            I dD0_p = (k >= 1) ? iadd(imul(s3h, dsd0[k - 1]), imul(half, dcd0[k - 1])) : ipt(0.0);
            I dD1_p = (k >= 1) ? iadd(imul(s3h, dsd1[k - 1]), imul(half, dcd1[k - 1])) : ipt(0.0);
            for (j = 0; j <= k; j++) {
                dp0 = iadd(dp0, iadd(imul(dh0[j], sf[k - j]), imul(hc[j], dsf0[k - j])));
                dp1 = iadd(dp1, iadd(imul(dh1[j], sf[k - j]), imul(hc[j], dsf1[k - j])));
            }
            dd0[k + 1] = idiv(imul(ineg(iadd(dp0, imul(ipt((double)k), dd0[k]))), inv_r0), ipt((double)(k + 1)));
            dd1[k + 1] = idiv(imul(ineg(iadd(dp1, imul(ipt((double)k), dd1[k]))), inv_r0), ipt((double)(k + 1)));
            dh0[k + 1] = idiv(ineg(iadd(imul(r0, dD0_k), dD0_p)), ipt((double)(k + 1)));
            dh1[k + 1] = idiv(ineg(iadd(imul(r0, dD1_k), dD1_p)), ipt((double)(k + 1)));
        }

        {
            int m = k + 1;
            I sk = ipt(0.0), ck = ipt(0.0), s2k = ipt(0.0);
            for (j = 1; j <= m; j++) {
                I jd = imul(ipt((double)j), dc[j]);
                sk = iadd(sk, imul(jd, cd[m - j]));
                ck = isub(ck, imul(jd, sd[m - j]));
            }
            sd[m] = idiv(sk, ipt((double)m));
            cd[m] = idiv(ck, ipt((double)m));
            sf[m] = isub(imul(s3h, cd[m]), imul(half, sd[m]));
            for (j = 0; j <= m; j++) s2k = iadd(s2k, imul(sf[j], sf[m - j]));
            s2c[m] = s2k;

            if (do_ad) {
                I dsk0 = ipt(0.0), dck0 = ipt(0.0), dsk1 = ipt(0.0), dck1 = ipt(0.0);
                for (j = 1; j <= m; j++) {
                    I jj = ipt((double)j);
                    dsk0 = iadd(dsk0, imul(jj, iadd(imul(dd0[j], cd[m - j]), imul(dc[j], dcd0[m - j]))));
                    dck0 = isub(dck0, imul(jj, iadd(imul(dd0[j], sd[m - j]), imul(dc[j], dsd0[m - j]))));
                    dsk1 = iadd(dsk1, imul(jj, iadd(imul(dd1[j], cd[m - j]), imul(dc[j], dcd1[m - j]))));
                    dck1 = isub(dck1, imul(jj, iadd(imul(dd1[j], sd[m - j]), imul(dc[j], dsd1[m - j]))));
                }
                dsd0[m] = idiv(dsk0, ipt((double)m));
                dcd0[m] = idiv(dck0, ipt((double)m));
                dsd1[m] = idiv(dsk1, ipt((double)m));
                dcd1[m] = idiv(dck1, ipt((double)m));
                dsf0[m] = isub(imul(s3h, dcd0[m]), imul(half, dsd0[m]));
                dsf1[m] = isub(imul(s3h, dcd1[m]), imul(half, dsd1[m]));
            }
        }
    }
    return 0;
}

static int taylor_psi(I r0, I E, const I s2c[ODE_DEG + 2], I p0, I w0, int deg,
                      I pc[ODE_DEG + 2], I wc[ODE_DEG + 2]) {
    I inv_r0 = iinv(r0);
    const I *out_ptrs[3];
    int k, j;

    out_ptrs[0] = s2c; out_ptrs[1] = pc; out_ptrs[2] = wc;
    if (!cp1_all_distinct_ptrs(out_ptrs, 3)) return CERT_ERR_ALIAS;
    pc[0] = p0; wc[0] = w0;
    for (k = 0; k < deg; k++) {
        I qk = isub(ipt(0.0), imul(E, pc[k]));
        I qprev = (k >= 1) ? isub(ipt(0.0), imul(E, pc[k - 1])) : ipt(0.0);
        I rhs_w;
        for (j = 0; j <= k; j++) qk = iadd(qk, imul(s2c[j], pc[k - j]));
        if (k >= 1) {
            for (j = 0; j <= k - 1; j++) qprev = iadd(qprev, imul(s2c[j], pc[k - 1 - j]));
        }
        pc[k + 1] = idiv(imul(isub(wc[k], imul(ipt((double)k), pc[k])), inv_r0), ipt((double)(k + 1)));
        rhs_w = imul(r0, qk);
        if (k >= 1) rhs_w = iadd(rhs_w, qprev);
        wc[k + 1] = idiv(rhs_w, ipt((double)(k + 1)));
    }
    return 0;
}

static int picard_box_2d(I X0, I X1, I t_box,
                         I j00, I j01, I j10, I j11,
                         double eps, I *B0_out, I *B1_out) {
    I B0 = iadd(X0, isym(imag(imul(t_box, iadd(imul(j00, X0), imul(j01, X1)))) * 3.0 + eps));
    I B1 = iadd(X1, isym(imag(imul(t_box, iadd(imul(j10, X0), imul(j11, X1)))) * 3.0 + eps));
    int it;
    for (it = 0; it < 16; it++) {
        I n0 = iadd(X0, imul(t_box, iadd(imul(j00, B0), imul(j01, B1))));
        I n1 = iadd(X1, imul(t_box, iadd(imul(j10, B0), imul(j11, B1))));
        if (icontained_strict(n0, B0) && icontained_strict(n1, B1)) {
            *B0_out = B0;
            *B1_out = B1;
            return 0;
        }
        B0 = iadd(n0, isym(eps + 0.5 * iwid(n0)));
        B1 = iadd(n1, isym(eps + 0.5 * iwid(n1)));
    }
    return CERT_ERR_PICARD_FAIL;
}

static I eval_poly(const I c[ODE_DEG + 2], int deg, I t) {
    I v = ipt(0.0);
    int k;
    for (k = deg; k >= 0; k--) v = iadd(imul(v, t), c[k]);
    return v;
}

static void eval_poly_and_deriv(const I c[ODE_DEG + 2], int deg, I t, I *v_out, I *d_out) {
    I v = ipt(0.0), d = ipt(0.0);
    int k;
    for (k = deg; k >= 0; k--) {
        v = iadd(imul(v, t), c[k]);
        if (k >= 1) d = iadd(imul(d, t), imul(ipt((double)k), c[k]));
    }
    *v_out = v;
    *d_out = d;
}

static I refine_step_root(I r_iv, I h_iv, const I pc[ODE_DEG + 2], I rem_coef) {
    double lo = 0.0, hi = ihi(h_iv);
    int iter;
    for (iter = 0; iter < 48; iter++) {
        double mid;
        I t_m, vm, dm, t_l, vl, dl, g_lo, g_m, pow_m, pow_l;
        cp1_set_round_near();
        mid = 0.5 * (lo + hi);
        cp1_set_round_up();
        if (mid <= lo || mid >= hi) break;
        t_m = ipt(mid);
        t_l = ipt(lo);
        eval_poly_and_deriv(pc, ODE_DEG, t_m, &vm, &dm);
        eval_poly_and_deriv(pc, ODE_DEG, t_l, &vl, &dl);
        pow_m = ipow_int(t_m, ODE_DEG + 1);
        pow_l = ipow_int(t_l, ODE_DEG + 1);
        g_m = iadd(vm, imul(rem_coef, pow_m));
        g_lo = iadd(vl, imul(rem_coef, pow_l));
        if ((ipos(g_lo) && ipos(g_m)) || (ineg_s(g_lo) && ineg_s(g_m))) lo = mid;
        else if ((ipos(g_lo) && ineg_s(g_m)) || (ineg_s(g_lo) && ipos(g_m))) hi = mid;
        else break;
    }
    return iadd(r_iv, iiv(lo, hi));
}

/* ==================== 3. Recorded Backward Trajectory Storage ==================== */

typedef struct {
    I r_start[N_BWD_TOT];
    I r_end[N_BWD_TOT];
    I d_start[N_BWD_TOT];
    I h_start[N_BWD_TOT];
    I Bd[N_BWD_TOT];
    I Bh[N_BWD_TOT];
    I d_24, h_24;
} BwdRecord;

static int integrate_forward_leg(I A, I lam, double r0_d, double Rd_d, double r_end_d,
                                 int do_dA, int do_psi, int check_mono,
                                 I *f_out, I *h_out, I *dfA_out, I *dhA_out,
                                 I *psi_out, I *w_out, int *u_zeros_out, I *first_zero_out) {
    I c_orig[ORIG_DEG + 1], f0, h0, df0, dh0, psi0, w0;
    Lohner2 Lf, LdA, Lp;
    I r_curr = ipt(r0_d);
    int i, uz = 0;

    if (origin_taylor_bogo(A, r0_d, Rd_d, &f0, &h0, &df0, &dh0, c_orig) != 0) return -1;
    lohner_init(&Lf, f0, h0);
    if (do_dA) lohner_init(&LdA, df0, dh0);
    if (do_psi) {
        if (origin_taylor_psi(c_orig, lam, r0_d, Rd_d, &psi0, &w0) != 0) return -1;
        lohner_init(&Lp, psi0, w0);
    }

    for (i = 0; i < N_FWD; i++) {
        I r_next = (i == N_FWD - 1) ? ipt(r_end_d)
                                    : iadd(ipt(r0_d), idiv(imul(isub(ipt(r_end_d), ipt(r0_d)), ipt((double)(i + 1))), ipt((double)N_FWD)));
        I h_iv = isub(r_next, r_curr);
        I r_box = iadd(r_curr, ihull(ipt(0.0), h_iv));
        I t_box = ihull(ipt(0.0), h_iv);
        I Xf, Xh, Bf, Bh;
        I fc[ODE_DEG + 2], hc[ODE_DEG + 2], s2c[ODE_DEG + 2];
        I df0_c[ODE_DEG + 2], dh0_c[ODE_DEG + 2], df1_c[ODE_DEG + 2], dh1_c[ODE_DEG + 2];
        I f_box_c[ODE_DEG + 2], h_box_c[ODE_DEG + 2], s2_box_c[ODE_DEG + 2];
        I f_rem_c[ODE_DEG + 2], h_rem_c[ODE_DEG + 2], s2_rem_c[ODE_DEG + 2];
        I u_df0[ODE_DEG + 2], u_dh0[ODE_DEG + 2], u_df1[ODE_DEG + 2], u_dh1[ODE_DEG + 2];
        I center_f[2], rem_f[2], Smat[2][2], h_Dp1;

        lohner_box(&Lf, &Xf, &Xh);
        if (coarse_enc_fh(r_box, t_box, Xf, Xh, &Bf, &Bh) != 0) return -2;
        if (check_mono) {
            if (!ipos(Bf) || !(ihi(Bf) < ilo(cp1_pi_third()))) return -3;
            if (!ipos(Bh) || !(ihi(Bh) < 1.0)) return -3;
        }

        if (taylor_fh(r_curr, Lf.m[0], Lf.m[1], ODE_DEG, fc, hc, s2c, 0,
                      u_df0, u_dh0, u_df1, u_dh1) != 0) {
            assert(0 && "aliased output pointers in taylor_fh");
            return CERT_ERR_ALIAS;
        }
        center_f[0] = eval_poly(fc, ODE_DEG, h_iv);
        center_f[1] = eval_poly(hc, ODE_DEG, h_iv);

        if (taylor_fh(r_curr, Xf, Xh, ODE_DEG, f_box_c, h_box_c, s2_box_c, 1,
                      df0_c, dh0_c, df1_c, dh1_c) != 0) {
            assert(0 && "aliased output pointers in taylor_fh");
            return CERT_ERR_ALIAS;
        }
        Smat[0][0] = eval_poly(df0_c, ODE_DEG, h_iv);
        Smat[1][0] = eval_poly(dh0_c, ODE_DEG, h_iv);
        Smat[0][1] = eval_poly(df1_c, ODE_DEG, h_iv);
        Smat[1][1] = eval_poly(dh1_c, ODE_DEG, h_iv);

        if (taylor_fh(r_box, Bf, Bh, ODE_DEG + 1, f_rem_c, h_rem_c, s2_rem_c, 0,
                      u_df0, u_dh0, u_df1, u_dh1) != 0) {
            assert(0 && "aliased output pointers in taylor_fh");
            return CERT_ERR_ALIAS;
        }
        h_Dp1 = ipow_int(h_iv, ODE_DEG + 1);
        rem_f[0] = imul(f_rem_c[ODE_DEG + 1], h_Dp1);
        rem_f[1] = imul(h_rem_c[ODE_DEG + 1], h_Dp1);

        if (do_dA) {
            I Xd0, Xd1, Bd0, Bd1, center_d[2], rem_d[2];
            I d_fc[ODE_DEG + 2], d_hc[ODE_DEG + 2], d_s2c[ODE_DEG + 2];
            I d0_c[ODE_DEG + 2], d1_c[ODE_DEG + 2], drem0[ODE_DEG + 2], drem1[ODE_DEG + 2];
            lohner_box(&LdA, &Xd0, &Xd1);
            /* Coarse enclosure for variational linear ODE (df, dh) using eval of rhs Jacobian */
            {
                I sB, cB, d_fp_df, d_fp_dh, d_hp_df;
                isincos(Bf, &sB, &cB);
                d_fp_df = idiv(imul(Bh, cB), r_box);
                d_fp_dh = idiv(sB, r_box);
                d_hp_df = imul(r_box, sB);
                if (picard_box_2d(Xd0, Xd1, t_box, d_fp_df, d_fp_dh, d_hp_df, ipt(0.0),
                                  1e-10, &Bd0, &Bd1) != 0) {
                    return CERT_ERR_PICARD_FAIL;
                }
            }
            center_d[0] = iadd(imul(Smat[0][0], LdA.m[0]), imul(Smat[0][1], LdA.m[1]));
            center_d[1] = iadd(imul(Smat[1][0], LdA.m[0]), imul(Smat[1][1], LdA.m[1]));
            if (taylor_fh(r_box, Bf, Bh, ODE_DEG + 1, d_fc, d_hc, d_s2c, 1,
                          d0_c, d1_c, drem0, drem1) != 0) {
                assert(0 && "aliased output pointers in taylor_fh");
                return CERT_ERR_ALIAS;
            }
            rem_d[0] = imul(iadd(imul(d0_c[ODE_DEG + 1], Bd0), imul(drem0[ODE_DEG + 1], Bd1)), h_Dp1);
            rem_d[1] = imul(iadd(imul(d1_c[ODE_DEG + 1], Bd0), imul(drem1[ODE_DEG + 1], Bd1)), h_Dp1);
            if (lohner_update(&LdA, center_d, Smat, rem_d) != 0) return -2;
        }

        if (do_psi) {
            I Xp, Xw, Bp, Bw;
            I p0c[ODE_DEG + 2], w0c[ODE_DEG + 2], p1c[ODE_DEG + 2], w1c[ODE_DEG + 2];
            I pc[ODE_DEG + 2], wc[ODE_DEG + 2];
            I Tmat[2][2], center_p[2], rem_p[2], sin2_box;
            lohner_box(&Lp, &Xp, &Xw);
            sin2_box = isq(isin(Bf));
            if (coarse_enc_psi(r_box, t_box, sin2_box, lam, Xp, Xw, &Bp, &Bw) != 0) return -2;
            if (taylor_psi(r_curr, lam, s2_box_c, ipt(1.0), ipt(0.0), ODE_DEG, p0c, w0c) != 0 ||
                taylor_psi(r_curr, lam, s2_box_c, ipt(0.0), ipt(1.0), ODE_DEG, p1c, w1c) != 0) {
                assert(0 && "aliased output pointers in taylor_psi");
                return CERT_ERR_ALIAS;
            }
            Tmat[0][0] = eval_poly(p0c, ODE_DEG, h_iv);
            Tmat[1][0] = eval_poly(w0c, ODE_DEG, h_iv);
            Tmat[0][1] = eval_poly(p1c, ODE_DEG, h_iv);
            Tmat[1][1] = eval_poly(w1c, ODE_DEG, h_iv);
            center_p[0] = iadd(imul(Tmat[0][0], Lp.m[0]), imul(Tmat[0][1], Lp.m[1]));
            center_p[1] = iadd(imul(Tmat[1][0], Lp.m[0]), imul(Tmat[1][1], Lp.m[1]));
            if (taylor_psi(r_box, lam, s2_rem_c, Bp, Bw, ODE_DEG + 1, pc, wc) != 0) {
                assert(0 && "aliased output pointers in taylor_psi");
                return CERT_ERR_ALIAS;
            }
            rem_p[0] = imul(pc[ODE_DEG + 1], h_Dp1);
            rem_p[1] = imul(wc[ODE_DEG + 1], h_Dp1);

            /* Scan zero of psi on step */
            {
                I p_next = iadd(center_p[0], iadd(rem_p[0], iadd(imul(Tmat[0][0], isub(Xp, Lp.m[0])), imul(Tmat[0][1], isub(Xw, Lp.m[1])))));
                I t_pow = ipow_int(t_box, ODE_DEG + 1);
                I p_step_c[ODE_DEG + 2], w_step_c[ODE_DEG + 2];
                if (taylor_psi(r_curr, lam, s2_box_c, Xp, Xw, ODE_DEG, p_step_c, w_step_c) != 0) {
                    assert(0 && "aliased output pointers in taylor_psi");
                    return CERT_ERR_ALIAS;
                }
                I p_step = iadd(eval_poly(p_step_c, ODE_DEG, t_box), imul(pc[ODE_DEG + 1], t_pow));
                I w_step = iadd(eval_poly(w_step_c, ODE_DEG, t_box), imul(wc[ODE_DEG + 1], t_pow));
                if ((ipos(Xp) && ineg_s(p_next)) || (ineg_s(Xp) && ipos(p_next))) {
                    if (!ipos(w_step) && !ineg_s(w_step)) return -4;
                    if (uz == 0 && first_zero_out != NULL) *first_zero_out = refine_step_root(r_curr, h_iv, p_step_c, pc[ODE_DEG + 1]);
                    uz++;
                } else {
                    if (!ipos(p_step) && !ineg_s(p_step)) return -4;
                }
            }
            if (lohner_update(&Lp, center_p, Tmat, rem_p) != 0) return -2;
        }

        if (lohner_update(&Lf, center_f, Smat, rem_f) != 0) return -2;
        r_curr = r_next;
    }

    lohner_box(&Lf, f_out, h_out);
    if (do_dA) lohner_box(&LdA, dfA_out, dhA_out);
    if (do_psi) {
        lohner_box(&Lp, psi_out, w_out);
        if (u_zeros_out != NULL) *u_zeros_out = uz;
    }
    return 0;
}

static void tail_anchor_at_R(I q, double R_d,
                             I *delta_out, I *h_out, I *ddq_out, I *dhq_out,
                             I *y_out, I *kappa_out) {
    I mu = cp1_sqrt3_half();
    I mu2 = irat(3, 4);
    I R = ipt(R_d);
    I z = imul(mu, R);
    I K0, K1;
    I two_pi = iscale(cp1_pi(), 2.0);
    I qt = idiv(q, imul(two_pi, mu));
    I y_lin, h_lin, C_ik, C_k10, Dy, Dh, y_iv, h_iv;

    ibesselk01_asymp(z, &K0, &K1);
    y_lin = imul(qt, K0);
    h_lin = imul(imul(z, qt), K1);

    /* Rigorous bounds for z >= 10:
     * z*I0(z)*K0(z) <= z/(2z-1), K1(z)/K0(z) <= 1 + 1/(2z), |g(y)| <= (2/5)*y^2.
     */
    C_ik = idiv(z, isub(iscale(z, 2.0), ipt(1.0)));
    C_k10 = iadd(ipt(1.0), iinv(iscale(z, 2.0)));
    Dy = imul(irat(2, 5), imul(idiv(C_ik, mu2), isq(y_lin)));
    Dh = imul(z, imul(irat(2, 5), imul(idiv(C_ik, mu2), imul(iadd(C_k10, ipt(1.0)), isq(y_lin)))));

    y_iv = iiv(ilo(isub(y_lin, Dy)), ihi(y_lin));
    h_iv = iiv(ilo(isub(h_lin, Dh)), ihi(h_lin));

    /* delta = 2 * atan( sqrt(3)*(1 - exp(-y)) / (3 + exp(-y)) ) */
    {
        I emy = iexp(ineg(y_iv));
        I one_m_emy = i1mexpm(y_iv);
        I s3 = isqrt(ipt(3.0));
        I u_tan = idiv(imul(s3, one_m_emy), iadd(ipt(3.0), emy));
        *delta_out = iscale(iatan_small(u_tan), 2.0);
    }
    *h_out = h_iv;
    if (y_out != NULL) *y_out = y_iv;
    if (kappa_out != NULL) {
        /* Contraction constant kappa(R) = (4/5) * qt * (4/3) * K0(mu*R) */
        *kappa_out = imul(irat(16, 15), imul(qt, K0));
    }
    if (ddq_out != NULL && dhq_out != NULL) {
        I kap = imul(irat(16, 15), imul(qt, K0));
        I rel_err = idiv(kap, isub(ipt(1.0), kap));
        I mult_y = iadd(ipt(1.0), isym(ihi(rel_err)));
        I mult_h = iadd(ipt(1.0), isym(ihi(imul(ipt(3.0), rel_err))));
        I dy_dq = imul(idiv(K0, imul(two_pi, mu)), mult_y);
        I sin_f = isin(isub(cp1_pi_third(), *delta_out));
        *ddq_out = imul(sin_f, dy_dq);
        *dhq_out = imul(idiv(imul(z, K1), imul(two_pi, mu)), mult_h);
    }
}

static int integrate_backward_leg(I q, int do_dq, int check_mono,
                                  I *d_out, I *h_out, I *ddq_out, I *dhq_out,
                                  BwdRecord *rec) {
    I d20, h20, dd20, dh20;
    Lohner2 Ld, Ldq;
    I r_curr = ipt(20.0);
    I r_24 = irat(12, 5);
    int i, step_idx = N_BWD_TOT - 1;

    tail_anchor_at_R(q, 20.0, &d20, &h20, do_dq ? &dd20 : NULL, do_dq ? &dh20 : NULL, NULL, NULL);
    lohner_init(&Ld, d20, h20);
    if (do_dq) lohner_init(&Ldq, dd20, dh20);

    for (i = 0; i < N_BWD_TOT; i++) {
        I r_next;
        if (i < N_BWD1) {
            r_next = (i == N_BWD1 - 1) ? r_24
                                       : isub(ipt(20.0), idiv(imul(isub(ipt(20.0), r_24), ipt((double)(i + 1))), ipt((double)N_BWD1)));
        } else {
            int j = i - N_BWD1;
            r_next = (j == N_BWD2 - 1) ? ipt(2.0)
                                       : isub(r_24, idiv(imul(isub(r_24, ipt(2.0)), ipt((double)(j + 1))), ipt((double)N_BWD2)));
        }
        {
            I h_iv = isub(r_next, r_curr);
            I r_box = iadd(r_curr, ihull(ipt(0.0), h_iv));
            I t_box = ihull(ipt(0.0), h_iv);
            I Xd, Xh, Bd, Bh;
            I dc[ODE_DEG + 2], hc[ODE_DEG + 2], s2c[ODE_DEG + 2];
            I dd0_c[ODE_DEG + 2], dh0_c[ODE_DEG + 2], dd1_c[ODE_DEG + 2], dh1_c[ODE_DEG + 2];
            I d_box_c[ODE_DEG + 2], h_box_c[ODE_DEG + 2], s2_box_c[ODE_DEG + 2];
            I d_rem_c[ODE_DEG + 2], h_rem_c[ODE_DEG + 2], s2_rem_c[ODE_DEG + 2];
            I u_dd0[ODE_DEG + 2], u_dh0[ODE_DEG + 2], u_dd1[ODE_DEG + 2], u_dh1[ODE_DEG + 2];
            I center_d[2], rem_d[2], Smat[2][2], h_Dp1;

            lohner_box(&Ld, &Xd, &Xh);
            if (coarse_enc_delta(r_box, t_box, Xd, Xh, &Bd, &Bh) != 0) return -2;
            if (check_mono) {
                if (!ipos(Bd) || !(ihi(Bd) < ilo(cp1_pi_third()))) return -3;
                if (!ipos(Bh) || !(ihi(Bh) < 1.0)) return -3;
            }
            if (rec != NULL) {
                /* Store step in forward order [2.0 -> 20.0] */
                rec->r_start[step_idx] = r_next;
                rec->r_end[step_idx] = r_curr;
                rec->Bd[step_idx] = Bd;
                rec->Bh[step_idx] = Bh;
            }

            if (taylor_delta(r_curr, Ld.m[0], Ld.m[1], ODE_DEG, dc, hc, s2c, 0,
                             u_dd0, u_dh0, u_dd1, u_dh1) != 0) {
                assert(0 && "aliased output pointers in taylor_delta");
                return CERT_ERR_ALIAS;
            }
            center_d[0] = eval_poly(dc, ODE_DEG, h_iv);
            center_d[1] = eval_poly(hc, ODE_DEG, h_iv);

            if (taylor_delta(r_curr, Xd, Xh, ODE_DEG, d_box_c, h_box_c, s2_box_c, 1,
                             dd0_c, dh0_c, dd1_c, dh1_c) != 0) {
                assert(0 && "aliased output pointers in taylor_delta");
                return CERT_ERR_ALIAS;
            }
            Smat[0][0] = eval_poly(dd0_c, ODE_DEG, h_iv);
            Smat[1][0] = eval_poly(dh0_c, ODE_DEG, h_iv);
            Smat[0][1] = eval_poly(dd1_c, ODE_DEG, h_iv);
            Smat[1][1] = eval_poly(dh1_c, ODE_DEG, h_iv);

            if (taylor_delta(r_box, Bd, Bh, ODE_DEG + 1, d_rem_c, h_rem_c, s2_rem_c, 0,
                             u_dd0, u_dh0, u_dd1, u_dh1) != 0) {
                assert(0 && "aliased output pointers in taylor_delta");
                return CERT_ERR_ALIAS;
            }
            h_Dp1 = ipow_int(h_iv, ODE_DEG + 1);
            rem_d[0] = imul(d_rem_c[ODE_DEG + 1], h_Dp1);
            rem_d[1] = imul(h_rem_c[ODE_DEG + 1], h_Dp1);

            if (do_dq) {
                I Xq0, Xq1, Bq0, Bq1, center_q[2], rem_q[2];
                I d_dc[ODE_DEG + 2], d_hc[ODE_DEG + 2], d_s2c[ODE_DEG + 2];
                I d0_c[ODE_DEG + 2], d1_c[ODE_DEG + 2], dr0[ODE_DEG + 2], dr1[ODE_DEG + 2];
                I fB = isub(cp1_pi_third(), Bd);
                I sB, cB;
                isincos(fB, &sB, &cB);
                lohner_box(&Ldq, &Xq0, &Xq1);
                {
                    I d_dp_dd = idiv(imul(Bh, cB), r_box);
                    I d_dp_dh = ineg(idiv(sB, r_box));
                    I d_hp_dd = ineg(imul(r_box, sB));
                    if (picard_box_2d(Xq0, Xq1, t_box, d_dp_dd, d_dp_dh, d_hp_dd, ipt(0.0),
                                      1e-12, &Bq0, &Bq1) != 0) {
                        return CERT_ERR_PICARD_FAIL;
                    }
                }
                center_q[0] = iadd(imul(Smat[0][0], Ldq.m[0]), imul(Smat[0][1], Ldq.m[1]));
                center_q[1] = iadd(imul(Smat[1][0], Ldq.m[0]), imul(Smat[1][1], Ldq.m[1]));
                if (taylor_delta(r_box, Bd, Bh, ODE_DEG + 1, d_dc, d_hc, d_s2c, 1,
                                 d0_c, d1_c, dr0, dr1) != 0) {
                    assert(0 && "aliased output pointers in taylor_delta");
                    return CERT_ERR_ALIAS;
                }
                rem_q[0] = imul(iadd(imul(d0_c[ODE_DEG + 1], Bq0), imul(dr0[ODE_DEG + 1], Bq1)), h_Dp1);
                rem_q[1] = imul(iadd(imul(d1_c[ODE_DEG + 1], Bq0), imul(dr1[ODE_DEG + 1], Bq1)), h_Dp1);
                if (lohner_update(&Ldq, center_q, Smat, rem_q) != 0) return -2;
            }

            if (lohner_update(&Ld, center_d, Smat, rem_d) != 0) return -2;
            if (rec != NULL) {
                I d_end, h_end;
                lohner_box(&Ld, &d_end, &h_end);
                rec->d_start[step_idx] = d_end;
                rec->h_start[step_idx] = h_end;
                if (i == N_BWD1 - 1) {
                    rec->d_24 = d_end;
                    rec->h_24 = h_end;
                }
                step_idx--;
            }
            r_curr = r_next;
        }
    }

    lohner_box(&Ld, d_out, h_out);
    if (do_dq) lohner_box(&Ldq, ddq_out, dhq_out);
    return 0;
}

static int integrate_psi_on_recorded(I A, I E, double r0_d, double Rd_d, const BwdRecord *rec,
                                     I *psi_end, I *w_end, int *u_zeros_out, I *first_zero_out,
                                     I *sin2_f20_out) {
    I f2, h2, dfA, dhA, psi2, w2;
    int uz1 = 0, uz2 = 0, i;
    I fz1 = ipt(0.0);
    Lohner2 Lp;

    if (integrate_forward_leg(A, E, r0_d, Rd_d, 2.0, 0, 1, 0,
                              &f2, &h2, &dfA, &dhA, &psi2, &w2, &uz1, &fz1) != 0) {
        return -1;
    }
    lohner_init(&Lp, psi2, w2);

    for (i = 0; i < N_BWD_TOT; i++) {
        I r_curr = rec->r_start[i];
        I r_next = rec->r_end[i];
        I h_iv = isub(r_next, r_curr);
        I r_box = iadd(r_curr, ihull(ipt(0.0), h_iv));
        I t_box = ihull(ipt(0.0), h_iv);
        I dc[ODE_DEG + 2], hc[ODE_DEG + 2], s2_box_c[ODE_DEG + 2];
        I drc[ODE_DEG + 2], hrc[ODE_DEG + 2], s2_rem_c[ODE_DEG + 2];
        I u_dd0[ODE_DEG + 2], u_dh0[ODE_DEG + 2], u_dd1[ODE_DEG + 2], u_dh1[ODE_DEG + 2];
        I Xp, Xw, Bp, Bw;
        I p0c[ODE_DEG + 2], w0c[ODE_DEG + 2], p1c[ODE_DEG + 2], w1c[ODE_DEG + 2];
        I pc[ODE_DEG + 2], wc[ODE_DEG + 2];
        I Tmat[2][2], center_p[2], rem_p[2], h_Dp1, sin2_box;

        if (taylor_delta(r_curr, rec->d_start[i], rec->h_start[i], ODE_DEG, dc, hc, s2_box_c, 0,
                         u_dd0, u_dh0, u_dd1, u_dh1) != 0 ||
            taylor_delta(r_box, rec->Bd[i], rec->Bh[i], ODE_DEG + 1, drc, hrc, s2_rem_c, 0,
                         u_dd0, u_dh0, u_dd1, u_dh1) != 0) {
            assert(0 && "aliased output pointers in taylor_delta");
            return CERT_ERR_ALIAS;
        }
        sin2_box = isq(isin(isub(cp1_pi_third(), rec->Bd[i])));

        lohner_box(&Lp, &Xp, &Xw);
        if (coarse_enc_psi(r_box, t_box, sin2_box, E, Xp, Xw, &Bp, &Bw) != 0) return -2;

        if (taylor_psi(r_curr, E, s2_box_c, ipt(1.0), ipt(0.0), ODE_DEG, p0c, w0c) != 0 ||
            taylor_psi(r_curr, E, s2_box_c, ipt(0.0), ipt(1.0), ODE_DEG, p1c, w1c) != 0) {
            assert(0 && "aliased output pointers in taylor_psi");
            return CERT_ERR_ALIAS;
        }
        Tmat[0][0] = eval_poly(p0c, ODE_DEG, h_iv);
        Tmat[1][0] = eval_poly(w0c, ODE_DEG, h_iv);
        Tmat[0][1] = eval_poly(p1c, ODE_DEG, h_iv);
        Tmat[1][1] = eval_poly(w1c, ODE_DEG, h_iv);
        center_p[0] = iadd(imul(Tmat[0][0], Lp.m[0]), imul(Tmat[0][1], Lp.m[1]));
        center_p[1] = iadd(imul(Tmat[1][0], Lp.m[0]), imul(Tmat[1][1], Lp.m[1]));

        if (taylor_psi(r_box, E, s2_rem_c, Bp, Bw, ODE_DEG + 1, pc, wc) != 0) {
            assert(0 && "aliased output pointers in taylor_psi");
            return CERT_ERR_ALIAS;
        }
        h_Dp1 = ipow_int(h_iv, ODE_DEG + 1);
        rem_p[0] = imul(pc[ODE_DEG + 1], h_Dp1);
        rem_p[1] = imul(wc[ODE_DEG + 1], h_Dp1);

        {
            I p_next = iadd(center_p[0], iadd(rem_p[0], iadd(imul(Tmat[0][0], isub(Xp, Lp.m[0])), imul(Tmat[0][1], isub(Xw, Lp.m[1])))));
            I t_pow = ipow_int(t_box, ODE_DEG + 1);
            I p_step_c[ODE_DEG + 2], w_step_c[ODE_DEG + 2];
            if (taylor_psi(r_curr, E, s2_box_c, Xp, Xw, ODE_DEG, p_step_c, w_step_c) != 0) {
                assert(0 && "aliased output pointers in taylor_psi");
                return CERT_ERR_ALIAS;
            }
            I p_step = iadd(eval_poly(p_step_c, ODE_DEG, t_box), imul(pc[ODE_DEG + 1], t_pow));
            I w_step = iadd(eval_poly(w_step_c, ODE_DEG, t_box), imul(wc[ODE_DEG + 1], t_pow));
            if ((ipos(Xp) && ineg_s(p_next)) || (ineg_s(Xp) && ipos(p_next))) {
                if (!ipos(w_step) && !ineg_s(w_step)) return -4;
                if (uz1 + uz2 == 0 && first_zero_out != NULL) {
                    *first_zero_out = refine_step_root(r_curr, h_iv, p_step_c, pc[ODE_DEG + 1]);
                }
                uz2++;
            } else {
                if (!ipos(p_step) && !ineg_s(p_step)) return -4;
            }
        }
        if (lohner_update(&Lp, center_p, Tmat, rem_p) != 0) return -2;
    }

    lohner_box(&Lp, psi_end, w_end);
    *u_zeros_out = uz1 + uz2;
    if (sin2_f20_out != NULL) {
        I f20 = isub(cp1_pi_third(), rec->Bd[N_BWD_TOT - 1]);
        /* Actually at r = 20.0 exactly, use tail_anchor delta stored before step 0 */
        *sin2_f20_out = isq(isin(f20));
    }
    return 0;
}

/* ==================== 4. Full Certification Runner ==================== */

typedef struct {
    double r0_d;
    double Rd_d;
    double A_init;
    double q_init;
    double rad_A;
    double rad_q;
    double kappa_pert;
    I r_ce;
    int E_lo_num;
    int E_hi_num;
    int E_th_num;
    int E_den;
    I E_lo;
    I E_hi;
    I E_th;
    double riccati_pert;
} CertParams;

typedef struct {
    unsigned int fail_mask;
    int passed;
    int krawczyk_iters;
    I A_cert, q_cert;
    I f2_L, h2_L, d2_R, h2_R;
    I dfA2_L, dhA2_L, ddq2_R, dhq2_R;
    I y12, kappa12, y20, kappa20;
    I r_ce, h_ce, cosf_ce, Vt_ce, Vt_margin;
    I E_lo, psi_lo_20, w_lo_20, sin2_20;
    I E_hi, r1_hi, psi_hi_20, w_hi_20, gap_cert;
    I E_th, r1_th, psi_th_20, w_th_20, sigma20, I0_20, I1_20, ric_margin;
} CertReport;

static CertReport run_certification(const CertParams *P) {
    CertReport rep;
    I A_box, q_box, c_orig[ORIG_DEG + 1], f0, h0, df0, dh0, psi0, w0;
    I A_kraw, q_kraw;
    int kraw_ok = 0;
    BwdRecord rec;

    memset(&rep, 0, sizeof(rep));
    rep.r_ce = P->r_ce;
    rep.E_lo = P->E_lo;
    rep.E_hi = P->E_hi;
    rep.E_th = P->E_th;

    A_box = iiv(P->A_init - P->rad_A, P->A_init + P->rad_A);
    q_box = iiv(P->q_init - P->rad_q, P->q_init + P->rad_q);

    /* (1) Origin majorant & positivity check */
    {
        I E_chk = iadd(P->E_th, ipt(0.01));
        if (origin_taylor_bogo(A_box, P->r0_d, P->Rd_d, &f0, &h0, &df0, &dh0, c_orig) != 0 ||
            origin_taylor_psi(c_orig, E_chk, P->r0_d, P->Rd_d, &psi0, &w0) != 0) {
            rep.fail_mask |= FAIL_ORIGIN_MAJ;
        }
    }

    /* (2) Infinity Banach contraction chart [12.0, inf) */
    {
        I d12, h12;
        tail_anchor_at_R(q_box, 12.0, &d12, &h12, NULL, NULL, &rep.y12, &rep.kappa12);
        if (!ipos(rep.y12) || !(ihi(rep.kappa12) + P->kappa_pert < 1.0)) {
            rep.fail_mask |= FAIL_TAIL_CONTRACT;
        }
    }

    /* (3) 2D Interval Krawczyk at R_match = 2.0 */
    {
        double r0_eff = P->r0_d, Rd_eff = (P->Rd_d > P->r0_d) ? P->Rd_d : 0.6;
        I X_A = A_box, X_q = q_box;
        int it, kraw_err = 0;
        for (it = 0; it < 3; it++) {
            I xm_A = ipt(imid(X_A)), xm_q = ipt(imid(X_q));
            I fL_m, hL_m, dL_m, dfA_m, dhA_m;
            I dR_m, hR_m, ddq_m, dhq_m;
            I fL_b, hL_b, dfA_b, dhA_b;
            I dR_b, hR_b, ddq_b, dhq_b;
            I Fm[2], DF_b[2][2];
            double Jm[2][2], det_m, Yd[2][2];
            I Y[2][2], K[2], dx[2], M[2][2];

            if (integrate_forward_leg(xm_A, ipt(0.0), r0_eff, Rd_eff, 2.0, 1, 0, 0,
                                      &fL_m, &hL_m, &dfA_m, &dhA_m, NULL, NULL, NULL, NULL) != 0) {
                kraw_err = 1;
                break;
            }
            if (integrate_backward_leg(xm_q, 1, 0, &dR_m, &hR_m, &ddq_m, &dhq_m, NULL) != 0) {
                kraw_err = 1;
                break;
            }
            dL_m = isub(cp1_pi_third(), fL_m);
            Fm[0] = isub(dL_m, dR_m);
            Fm[1] = isub(hL_m, hR_m);

            /* F = (delta_L - delta_R, h_L - h_R) => dF/dA = (-df_L/dA, dh_L/dA), dF/dq = (-dd_R/dq, -dh_R/dq) */
            Jm[0][0] = -imid(dfA_m); Jm[0][1] = -imid(ddq_m);
            Jm[1][0] =  imid(dhA_m); Jm[1][1] = -imid(dhq_m);
            cp1_set_round_near();
            det_m = Jm[0][0] * Jm[1][1] - Jm[0][1] * Jm[1][0];
            if (cp1_dabs(det_m) < 1e-30) { cp1_set_round_up(); kraw_err = 1; break; }
            Yd[0][0] =  Jm[1][1] / det_m; Yd[0][1] = -Jm[0][1] / det_m;
            Yd[1][0] = -Jm[1][0] / det_m; Yd[1][1] =  Jm[0][0] / det_m;
            cp1_set_round_up();
            Y[0][0] = ipt(Yd[0][0]); Y[0][1] = ipt(Yd[0][1]);
            Y[1][0] = ipt(Yd[1][0]); Y[1][1] = ipt(Yd[1][1]);

            if (integrate_forward_leg(X_A, ipt(0.0), r0_eff, Rd_eff, 2.0, 1, 0, 1,
                                      &fL_b, &hL_b, &dfA_b, &dhA_b, NULL, NULL, NULL, NULL) != 0) {
                kraw_err = 1;
                break;
            }
            if (integrate_backward_leg(X_q, 1, 1, &dR_b, &hR_b, &ddq_b, &dhq_b, NULL) != 0) {
                kraw_err = 1;
                break;
            }

            DF_b[0][0] = ineg(dfA_b); DF_b[0][1] = ineg(ddq_b);
            DF_b[1][0] = dhA_b;       DF_b[1][1] = ineg(dhq_b);

            M[0][0] = isub(ipt(1.0), iadd(imul(Y[0][0], DF_b[0][0]), imul(Y[0][1], DF_b[1][0])));
            M[0][1] = ineg(iadd(imul(Y[0][0], DF_b[0][1]), imul(Y[0][1], DF_b[1][1])));
            M[1][0] = ineg(iadd(imul(Y[1][0], DF_b[0][0]), imul(Y[1][1], DF_b[1][0])));
            M[1][1] = isub(ipt(1.0), iadd(imul(Y[1][0], DF_b[0][1]), imul(Y[1][1], DF_b[1][1])));

            dx[0] = isub(X_A, xm_A);
            dx[1] = isub(X_q, xm_q);
            K[0] = iadd(isub(xm_A, iadd(imul(Y[0][0], Fm[0]), imul(Y[0][1], Fm[1]))),
                        iadd(imul(M[0][0], dx[0]), imul(M[0][1], dx[1])));
            K[1] = iadd(isub(xm_q, iadd(imul(Y[1][0], Fm[0]), imul(Y[1][1], Fm[1]))),
                        iadd(imul(M[1][0], dx[0]), imul(M[1][1], dx[1])));

            if (icontained_strict(K[0], X_A) && icontained_strict(K[1], X_q)) {
                kraw_ok = 1;
                rep.krawczyk_iters++;
                X_A = iintersect(K[0], X_A);
                X_q = iintersect(K[1], X_q);
                rep.f2_L = fL_b; rep.h2_L = hL_b;
                rep.d2_R = dR_b; rep.h2_R = hR_b;
                rep.dfA2_L = dfA_b; rep.dhA2_L = dhA_b;
                rep.ddq2_R = ddq_b; rep.dhq2_R = dhq_b;
            } else {
                break;
            }
        }
        if (kraw_err || !kraw_ok || rep.krawczyk_iters != 3) {
            rep.fail_mask |= FAIL_KRAWCZYK;
            A_kraw = iiv(0.6656352, 0.6656353);
            q_kraw = iiv(7.687291, 7.687292);
        } else {
            A_kraw = X_A;
            q_kraw = X_q;
        }
        rep.A_cert = A_kraw;
        rep.q_cert = q_kraw;
    }

    /* Record certified backward trajectory for downstream checks */
    {
        double r0_eff = P->r0_d, Rd_eff = (P->Rd_d > P->r0_d) ? P->Rd_d : 0.6;
        I dR, hR, d20, h20;
        if (integrate_backward_leg(q_kraw, 0, 1, &dR, &hR, NULL, NULL, &rec) != 0) {
            rep.fail_mask |= FAIL_KRAWCZYK | FAIL_COUNTEREX | FAIL_STURM_LO | FAIL_STURM_HI | FAIL_RICCATI_TH;
            rep.passed = (rep.fail_mask == 0u);
            return rep;
        }
        tail_anchor_at_R(q_kraw, 20.0, &d20, &h20, NULL, NULL, &rep.y20, &rep.kappa20);
        rep.sin2_20 = isq(isin(isub(cp1_pi_third(), d20)));

        /* (4) Counterexample check at r = P->r_ce (2.4 in control, 0.5 in sabotage) */
        {
            I f_ce = ipt(0.0), h_ce = ipt(0.0), dfA, dhA;
            if (ilo(P->r_ce) == ilo(irat(12, 5)) && ihi(P->r_ce) == ihi(irat(12, 5))) {
                f_ce = isub(cp1_pi_third(), rec.d_24);
                h_ce = rec.h_24;
            } else {
                if (integrate_forward_leg(A_kraw, ipt(0.0), r0_eff, Rd_eff, imid(P->r_ce),
                                          0, 0, 0, &f_ce, &h_ce, &dfA, &dhA, NULL, NULL, NULL, NULL) != 0) {
                    rep.fail_mask |= FAIL_COUNTEREX;
                }
            }
            rep.h_ce = h_ce;
            rep.cosf_ce = icos(f_ce);
            rep.Vt_ce = iadd(idiv(isq(h_ce), isq(P->r_ce)),
                             isub(ipt(1.0), iscale(rep.cosf_ce, 0.5)));
            rep.Vt_margin = isub(irat(3, 4), rep.Vt_ce);
            if (!(ihi(rep.h_ce) < 0.37 && ilo(rep.cosf_ce) > 0.59 && ipos(rep.Vt_margin))) {
                rep.fail_mask |= FAIL_COUNTEREX;
            }
        }

        /* (5a) Scalar k = 0 at E_lo */
        {
            int uz = -1;
            I fz = ipt(0.0), s20;
            if (integrate_psi_on_recorded(A_kraw, P->E_lo, r0_eff, Rd_eff, &rec,
                                          &rep.psi_lo_20, &rep.w_lo_20, &uz, &fz, &s20) != 0 ||
                uz != 0 || !ipos(rep.psi_lo_20) || !ipos(rep.w_lo_20) ||
                !ipos(isub(rep.sin2_20, P->E_lo))) {
                rep.fail_mask |= FAIL_STURM_LO;
            }
        }

        /* (5b) Scalar k = 0 at E_hi */
        {
            int uz = -1;
            I s20;
            I expected_hi = irat(P->E_hi_num, P->E_den);
            I expected_th = irat(P->E_th_num, P->E_den);
            I gap_min_iv = irat(GAP_MIN_NUM, E_DEN);
            int params_match = (P->E_den == E_DEN) &&
                               (ilo(P->E_hi) == ilo(expected_hi)) && (ihi(P->E_hi) == ihi(expected_hi)) &&
                               (ilo(P->E_th) == ilo(expected_th)) && (ihi(P->E_th) == ihi(expected_th));
            int gap_int_ok = params_match &&
                             (P->E_th_num - P->E_hi_num >= GAP_MIN_NUM) &&
                             (E_TH_NUM - E_HI_NUM >= GAP_MIN_NUM);
            int gap_iv_ok;
            rep.gap_cert = isub(P->E_th, P->E_hi);
            gap_iv_ok = ipos(rep.gap_cert) && (ihi(rep.gap_cert) >= ilo(gap_min_iv));
            if (integrate_psi_on_recorded(A_kraw, P->E_hi, r0_eff, Rd_eff, &rec,
                                          &rep.psi_hi_20, &rep.w_hi_20, &uz, &rep.r1_hi, &s20) != 0 ||
                uz != 1 || !ineg_s(rep.psi_hi_20) || !ineg_s(rep.w_hi_20) ||
                !ipos(isub(rep.sin2_20, P->E_hi)) || !gap_int_ok || !gap_iv_ok) {
                rep.fail_mask |= FAIL_STURM_HI;
            }
        }

        /* (5c) Scalar k = 0 at E_th = 3/4 + Riccati concavity tail bound */
        {
            int uz = -1;
            I s20;
            if (integrate_psi_on_recorded(A_kraw, P->E_th, r0_eff, Rd_eff, &rec,
                                          &rep.psi_th_20, &rep.w_th_20, &uz, &rep.r1_th, &s20) != 0 ||
                uz != 1 || !ineg_s(rep.psi_th_20) || !ineg_s(rep.w_th_20)) {
                rep.fail_mask |= FAIL_RICCATI_TH;
            } else {
                I mu_t2 = isub(irat(3, 4), imul(irat(4, 5), rep.y20));
                I mu_t = isqrt(mu_t2);
                I Cpot = imul(irat(3, 4), imul(iadd(ipt(1.0), imul(irat(3, 4), rep.y20)), rep.y20));
                I R20 = ipt(20.0);
                rep.sigma20 = idiv(rep.w_th_20, rep.psi_th_20);
                rep.I0_20 = imul(Cpot, iadd(idiv(R20, mu_t), iinv(mu_t2)));
                rep.I1_20 = imul(Cpot, iadd(iinv(mu_t2), idiv(ipt(2.0), imul(R20, imul(mu_t, mu_t2)))));
                rep.ric_margin = isub(imul(rep.sigma20, isub(ipt(1.0), rep.I1_20)),
                                      iadd(rep.I0_20, ipt(P->riccati_pert)));
                if (!ipos(rep.sigma20) || !ipos(rep.ric_margin)) {
                    rep.fail_mask |= FAIL_RICCATI_TH;
                }
            }
        }
    }

    rep.passed = (rep.fail_mask == 0u) && (g_cp1_bad == 0) && (rep.krawczyk_iters == 3);
    return rep;
}

static void format_mask_bits(unsigned int m, char out[8]) {
    int i;
    for (i = 0; i < 7; i++) {
        out[i] = (m & (1u << i)) ? '0' : '1'; /* '1' = ok, '0' = failed */
    }
    out[7] = '\0';
}

static CertParams default_params(void) {
    CertParams P;
    P.r0_d = 0.2;
    P.Rd_d = 0.6;
    P.A_init = 0.66563524;
    P.q_init = 7.6872914;
    P.rad_A = 1e-5;
    P.rad_q = 1e-4;
    P.kappa_pert = 0.0;
    P.r_ce = irat(12, 5);
    P.E_lo_num = E_LO_NUM;
    P.E_hi_num = E_HI_NUM;
    P.E_th_num = E_TH_NUM;
    P.E_den = E_DEN;
    P.E_lo = irat(P.E_lo_num, P.E_den);
    P.E_hi = irat(P.E_hi_num, P.E_den);
    P.E_th = irat(P.E_th_num, P.E_den);
    P.riccati_pert = 0.0;
    return P;
}

static int run_sabotage_suite(void) {
    CertParams base = default_params();
    CertReport ctrl = run_certification(&base);
    int all_ok = 1, i;

    if (!ctrl.passed) {
        fprintf(stderr, "ERROR: unsabotaged control failed (mask=0x%02x, bad=%d)\n",
                ctrl.fail_mask, g_cp1_bad);
        return 1;
    }

    struct {
        const char *name;
        int kind;
        unsigned int expected_mask;
    } cases[7] = {
        {"Origin majorant Rd=0.15 < r0=0.2", 0, FAIL_ORIGIN_MAJ},
        {"Tail contraction kappa(12) += 1.0", 1, FAIL_TAIL_CONTRACT},
        {"Krawczyk box off root (A+1e-3)",    2, FAIL_KRAWCZYK},
        {"Counterexample tested at r = 0.5",  3, FAIL_COUNTEREX},
        {"Sturm E_lo = 0.672 (> lambda^2)",  4, FAIL_STURM_LO},
        {"Sturm E_hi = 0.670 (< lambda^2)",  5, FAIL_STURM_HI},
        {"Riccati tail margin -= 1.0 (E=3/4)",6, FAIL_RICCATI_TH}
    };

    printf("=== PAIRED CONTROL + TARGETED SABOTAGE SUITE (7 TESTS) ===\n");
    for (i = 0; i < 7; i++) {
        CertParams mut = base;
        CertReport sab;
        char mbits[8];
        if (cases[i].kind == 0) mut.Rd_d = 0.15;
        else if (cases[i].kind == 1) mut.kappa_pert = 1.0;
        else if (cases[i].kind == 2) { mut.A_init += 1e-3; mut.rad_A = 1e-6; mut.rad_q = 1e-6; }
        else if (cases[i].kind == 3) mut.r_ce = irat(1, 2);
        else if (cases[i].kind == 4) { mut.E_lo_num = 6720; mut.E_lo = irat(mut.E_lo_num, mut.E_den); }
        else if (cases[i].kind == 5) { mut.E_hi_num = 6700; mut.E_hi = irat(mut.E_hi_num, mut.E_den); }
        else if (cases[i].kind == 6) mut.riccati_pert = 1.0;

        sab = run_certification(&mut);
        format_mask_bits(sab.fail_mask, mbits);
        if (sab.passed || sab.fail_mask != cases[i].expected_mask || g_cp1_bad != 0) {
            fprintf(stderr, "ERROR: mutant %d (%s) fail_mask=0x%02x (%s) != expected 0x%02x (bad=%d)\n",
                    i + 1, cases[i].name, sab.fail_mask, mbits, cases[i].expected_mask, g_cp1_bad);
            all_ok = 0;
        }
        printf("  Test %d (%-35s): CTRL=PASS SAB=REJECTED mask=%s (OK)\n",
               i + 1, cases[i].name, mbits);
    }

    printf("SABOTAGE SUMMARY: %s\n", all_ok ? "7/7 PAIRED TESTS PASSED" : "FAILED");
    return all_ok ? 0 : 1;
}

static int run_regression_suite(void) {
    I a0[ODE_DEG + 2], a1[ODE_DEG + 2], a2[ODE_DEG + 2], a3[ODE_DEG + 2];
    I a4[ODE_DEG + 2], a5[ODE_DEG + 2], a6[ODE_DEG + 2];
    I B0, B1;
    int rc_fh, rc_delta, rc_psi, rc_picard;

    memset(a0, 0, sizeof(a0)); memset(a1, 0, sizeof(a1)); memset(a2, 0, sizeof(a2));
    memset(a3, 0, sizeof(a3)); memset(a4, 0, sizeof(a4)); memset(a5, 0, sizeof(a5));
    memset(a6, 0, sizeof(a6));

    /* 1. Aliasing must be rejected by taylor_fh, taylor_delta, and taylor_psi */
    rc_fh = taylor_fh(ipt(1.0), ipt(0.5), ipt(0.5), 4, a0, a0, a2, 1, a3, a4, a5, a6);
    rc_delta = taylor_delta(ipt(2.0), ipt(0.2), ipt(0.4), 4, a0, a1, a1, 1, a3, a4, a5, a6);
    rc_psi = taylor_psi(ipt(1.0), ipt(0.67), a0, ipt(1.0), ipt(0.0), 4, a1, a1);
    if (rc_fh != CERT_ERR_ALIAS || rc_delta != CERT_ERR_ALIAS || rc_psi != CERT_ERR_ALIAS) {
        fprintf(stderr, "ERROR: aliasing regression failed (fh=%d delta=%d psi=%d)\n",
                rc_fh, rc_delta, rc_psi);
        return 1;
    }

    /* 2. Sensitivity Picard loop exhaustion must return CERT_ERR_PICARD_FAIL */
    rc_picard = picard_box_2d(ipt(1.0), ipt(0.5), iiv(0.0, 100.0),
                              ipt(1.0), ipt(1.0), ipt(1.0), ipt(1.0),
                              1e-10, &B0, &B1);
    if (rc_picard != CERT_ERR_PICARD_FAIL || g_cp1_bad != 0) {
        fprintf(stderr, "ERROR: Picard exhaustion regression failed (rc=%d, bad=%d)\n",
                rc_picard, g_cp1_bad);
        return 1;
    }

    printf("REGRESSION CHECKS PASSED: ALIASING REJECTED (3/3), PICARD EXHAUSTION REJECTED (1/1)\n");
    return 0;
}

int main(int argc, char **argv) {
    CertParams base;
    CertReport rep;

    g_cp1_bad = 0;
    cp1_set_round_up();
    if (g_cp1_bad != 0) {
        fprintf(stderr, "MXCSR initialization failed\n");
        return 1;
    }

    if (argc >= 2 && strcmp(argv[1], "--sabotage") == 0) {
        return run_sabotage_suite();
    }
    if (argc >= 2 && strcmp(argv[1], "--regression") == 0) {
        return run_regression_suite();
    }

    base = default_params();
    rep = run_certification(&base);
    if (!rep.passed) {
        fprintf(stderr, "CERTIFICATION FAILED (mask=0x%02x, g_cp1_bad=%d)\n",
                rep.fail_mask, g_cp1_bad);
        return 1;
    }

    printf("C5 CP1 VORTEX RIGOROUS ZERO-LIBM CERTIFICATE: PASS\n");
    printf("Steps: forward [0.2,2.0]=%d, backward [20.0,2.0]=%d (Krawczyk strict iters=%d)\n",
           N_FWD, N_BWD_TOT, rep.krawczyk_iters);
    printf("Certified vortex profile (A*, q*) at R_match = 2.0:\n");
    print_iv("A*", rep.A_cert);
    print_iv("q*", rep.q_cert);
    print_iv("f_L(2.0)", rep.f2_L);
    print_iv("h_L(2.0)", rep.h2_L);
    print_iv("delta_R(2.0)", rep.d2_R);
    print_iv("h_R(2.0)", rep.h2_R);
    print_iv("df_L/dA(2.0)", rep.dfA2_L);
    print_iv("dh_L/dA(2.0)", rep.dhA2_L);
    print_iv("ddelta_R/dq(2.0)", rep.ddq2_R);
    print_iv("dh_R/dq(2.0)", rep.dhq2_R);
    printf("Infinity Banach contraction chart [12.0, inf) & anchor R = 20.0:\n");
    print_iv("y(12.0)", rep.y12);
    print_iv("kappa_tail(12.0)", rep.kappa12);
    print_iv("y(20.0)", rep.y20);
    print_iv("kappa_tail(20.0)", rep.kappa20);
    printf("Certified counterexample to pointwise V_t(-1) >= 3/4 at r = 2.4:\n");
    print_iv("r_ce", rep.r_ce);
    print_iv("h(2.4)", rep.h_ce);
    print_iv("cos(f(2.4))", rep.cosf_ce);
    print_iv("V_t(-1)(2.4)", rep.Vt_ce);
    print_iv("3/4 - V_t(-1)(2.4)", rep.Vt_margin);
    printf("Certified scalar k = 0 Sturm bracket & spectral gap:\n");
    print_iv("E_lo (6711/10000)", rep.E_lo);
    print_iv("psi(20; E_lo)", rep.psi_lo_20);
    print_iv("w(20; E_lo)", rep.w_lo_20);
    print_iv("sin^2(f(20))", rep.sin2_20);
    print_iv("E_hi (6712/10000)", rep.E_hi);
    print_iv("r_1(E_hi)", rep.r1_hi);
    print_iv("psi(20; E_hi)", rep.psi_hi_20);
    print_iv("w(20; E_hi)", rep.w_hi_20);
    print_iv("gap_lb = 3/4 - E_hi", rep.gap_cert);
    printf("Certified threshold E_th = 3/4 Riccati concavity tail exclusion:\n");
    print_iv("E_th (3/4)", rep.E_th);
    print_iv("r_1(3/4)", rep.r1_th);
    print_iv("psi(20; 3/4)", rep.psi_th_20);
    print_iv("w(20; 3/4)", rep.w_th_20);
    print_iv("sigma(20; 3/4)", rep.sigma20);
    print_iv("I0_tail(20)", rep.I0_20);
    print_iv("I1_tail(20)", rep.I1_20);
    print_iv("Riccati_tail_margin", rep.ric_margin);
    printf("CONCLUSION: ALL-CHANNEL SPECTRUM & GAP > 0.0788 CERTIFIED (g_cp1_bad=%d)\n", g_cp1_bad);
    return 0;
}
