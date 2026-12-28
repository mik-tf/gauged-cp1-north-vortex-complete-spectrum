/* cp1_interval.h
 *
 * Standalone zero-libm, zero-FMA, zero-hwsqrt, zero-x87 directed-rounding C99
 * interval arithmetic header for Candidate 5:
 *   Gauged CP^1 Charge-1 North Vortex at tau = 1/2 (Complete All-Channel Spectrum).
 *
 * All interval arithmetic runs with x86-64 SSE MXCSR rounding mode RC = +inf,
 * FTZ = 0, DAZ = 0. Under RC = +inf, an interval I { n, h } represents [-n, h].
 * Zero <math.h>, zero libm, zero FMA, zero hwsqrt, zero x87 instructions.
 */
#ifndef CP1_INTERVAL_H
#define CP1_INTERVAL_H

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ==================== MXCSR Directed Rounding (Zero-libm) ==================== */

static inline uint32_t cp1_get_mxcsr(void) {
    uint32_t m = 0u;
    __asm__ volatile ("stmxcsr %0" : "=m"(m) : : "memory");
    return m;
}

static inline void cp1_set_mxcsr(uint32_t m) {
    __asm__ volatile ("ldmxcsr %0" : : "m"(m) : "memory");
}

static int g_cp1_bad = 0;

static __attribute__((noinline)) void cp1_check_mxcsr_up(void) {
    uint32_t m = cp1_get_mxcsr();
    /* Require RC == +inf (0x4000), FTZ (0x8000) == 0, DAZ (0x0040) == 0 */
    if (((m & 0x6000u) != 0x4000u) || ((m & 0x8040u) != 0u)) {
        g_cp1_bad = 1;
    }
}

static __attribute__((noinline)) void cp1_set_round_up(void) {
    uint32_t m = cp1_get_mxcsr();
    m = (m & ~(0x6000u | 0x8000u | 0x0040u)) | 0x4000u;
    cp1_set_mxcsr(m);
    cp1_check_mxcsr_up();
}

static __attribute__((noinline)) void cp1_set_round_near(void) {
    uint32_t m = cp1_get_mxcsr();
    m = (m & ~(0x6000u | 0x8000u | 0x0040u));
    cp1_set_mxcsr(m);
}

/* ==================== Directed-Rounding Interval Arithmetic ==================== */
/* Under RC = +inf, I { n, h } represents [-n, h]. */

typedef struct { double n, h; } I;

static inline double cp1_dmax(double a, double b) { return a > b ? a : b; }
static inline double cp1_dmin(double a, double b) { return a < b ? a : b; }
static inline double cp1_dabs(double a) { return a < 0.0 ? -a : a; }

static inline I ipt(double x) {
    I r;
    r.n = -x;
    r.h = x;
    if (!(x <= 1e300 && x >= -1e300)) g_cp1_bad = 1;
    return r;
}

static inline I iiv(double a, double b) {
    I r;
    r.n = -a;
    r.h = b;
    if (!(a <= b && a >= -1e300 && b <= 1e300)) g_cp1_bad = 1;
    return r;
}

static inline double ilo(I a) { return -a.n; }
static inline double ihi(I a) { return a.h; }
static inline double imag(I a) { return cp1_dmax(cp1_dabs(a.n), cp1_dabs(a.h)); }
static inline double iwid(I a) { return a.h + a.n; }

static __attribute__((noinline)) double imid(I a) {
    double m;
    cp1_set_round_near();
    m = 0.5 * (a.h - a.n);
    cp1_set_round_up();
    return m;
}

static inline I iadd(I a, I b) {
    I r;
    r.n = a.n + b.n;
    r.h = a.h + b.h;
    if (!(r.n <= 1e300 && r.h <= 1e300)) g_cp1_bad = 1;
    return r;
}

static inline I ineg(I a) { I r; r.n = a.h; r.h = a.n; return r; }
static inline I isub(I a, I b) { return iadd(a, ineg(b)); }

static inline I imul(I a, I b) {
    I r;
    double an = a.n, ah = a.h, bn = b.n, bh = b.h;
    r.h = cp1_dmax(cp1_dmax(an * bn, ah * bh), cp1_dmax((-an) * bh, ah * (-bn)));
    r.n = cp1_dmax(cp1_dmax(an * (-bn), (-ah) * bh), cp1_dmax(an * bh, ah * bn));
    if (!(r.n <= 1e300 && r.h <= 1e300)) g_cp1_bad = 1;
    return r;
}

static inline I isq(I a) {
    I r;
    double l = -a.n, h = a.h;
    double m = cp1_dmax(cp1_dabs(l), cp1_dabs(h));
    double s = cp1_dmin(cp1_dabs(l), cp1_dabs(h));
    r.h = m * m;
    r.n = (l <= 0.0 && h >= 0.0) ? 0.0 : ((-s) * s);
    if (!(r.h <= 1e300)) g_cp1_bad = 1;
    return r;
}

static inline I iinv(I a) {
    I r;
    if (!(-a.n > 0.0 || a.h < 0.0)) {
        g_cp1_bad = 1;
        r.n = r.h = 1e300;
        return r;
    }
    r.h = 1.0 / (-a.n);
    r.n = (-1.0) / a.h;
    if (!(r.n <= 1e300 && r.h <= 1e300)) g_cp1_bad = 1;
    return r;
}

static inline I idiv(I a, I b) { return imul(a, iinv(b)); }
static inline I irat(int64_t p, int64_t q) { return idiv(ipt((double)p), ipt((double)q)); }
static inline I iscale(I a, double c) { return imul(a, ipt(c)); }
static inline I ihull(I a, I b) { I r; r.n = cp1_dmax(a.n, b.n); r.h = cp1_dmax(a.h, b.h); return r; }
static inline I isym(double r) { return iiv(-r, r); }
static inline int ipos(I a) { return (-a.n) > 0.0; }
static inline int ineg_s(I a) { return a.h < 0.0; }
static inline int icontained_strict(I inner, I outer) {
    return (ilo(outer) < ilo(inner)) && (ihi(inner) < ihi(outer));
}

static inline I iabs_iv(I a) {
    double l = -a.n, h = a.h;
    if (l >= 0.0) return a;
    if (h <= 0.0) return ineg(a);
    return iiv(0.0, cp1_dmax(-l, h));
}

static inline I iintersect(I a, I b) {
    double lo = cp1_dmax(ilo(a), ilo(b));
    double hi = cp1_dmin(ihi(a), ihi(b));
    if (lo > hi) {
        g_cp1_bad = 1;
        return iiv(lo, lo);
    }
    return iiv(lo, hi);
}

/* ==================== Exact Outward-Rounded Constants ==================== */

static inline I cp1_pi(void) {
    return iiv(0x1.921fb54442d18p+1, 0x1.921fb54442d19p+1);
}

static inline I cp1_half_pi(void) {
    return iiv(0x1.921fb54442d18p+0, 0x1.921fb54442d19p+0);
}

static inline I cp1_pi_third(void) {
    return idiv(cp1_pi(), ipt(3.0));
}

static inline I cp1_ln2(void) {
    return iiv(0x1.62e42fefa39efp-1, 0x1.62e42fefa39f0p-1);
}

/* ==================== Software sqrt (Zero hwsqrt, Zero libm) ==================== */

static __attribute__((noinline)) double cp1_nsqrt_guess(double x) {
    double y;
    int k;
    cp1_set_round_near();
    if (!(x > 0.0)) { cp1_set_round_up(); return 0.0; }
    y = x > 1.0 ? x : 1.0;
    for (k = 0; k < 80; k++) {
        double z = 0.5 * (y + x / y);
        if (cp1_dabs(z - y) <= 1e-15 * z) { y = z; break; }
        y = z;
    }
    cp1_set_round_up();
    return y;
}

static I isqrt(I a) {
    I r;
    double xlo = -a.n, xhi = a.h, y, e;
    if (!(xlo >= 0.0 && xhi < 1e300)) { g_cp1_bad = 1; return ipt(0.0); }
    if (xhi == 0.0) return ipt(0.0);
    y = cp1_nsqrt_guess(xhi);
    if (y <= 0.0) y = 1e-150;
    e = 1e-15 * y;
    if (e == 0.0) e = 1e-300;
    for (;;) {
        double s = -((-y) * y);
        if (s >= xhi) break;
        y = y + e;
        e = e * 2.0;
    }
    r.h = y;
    if (xlo == 0.0) { r.n = 0.0; return r; }
    y = cp1_nsqrt_guess(xlo);
    e = 1e-15 * y;
    if (e == 0.0) e = 1e-300;
    for (;;) {
        if (y <= 0.0) { y = 0.0; break; }
        if (y * y <= xlo) break;
        y = -((-y) + e);
        e = e * 2.0;
    }
    r.n = -y;
    return r;
}

static inline I cp1_sqrt3_half(void) {
    return isqrt(irat(3, 4));
}

/* ==================== Rigorous exp(I), sin(I), cos(I), atan(I) ==================== */

static __attribute__((noinline)) int cp1_round_near_int(double x) {
    int k;
    cp1_set_round_near();
    if (x >= 0.0) k = (int)(x + 0.5);
    else k = -(int)(-x + 0.5);
    cp1_set_round_up();
    return k;
}

static I iexp_scalar(double x) {
    /* Exact interval enclosure of exp(x) for |x| <= 50 via x = k*ln(2) + r, |r| <= 0.36 */
    int k_int, j;
    I ln2, r, sum, term, scale;
    double rm, rem;
    if (!(cp1_dabs(x) <= 50.0)) { g_cp1_bad = 1; return ipt(1.0); }
    k_int = cp1_round_near_int(x * 1.4426950408889634); /* x / ln(2) */
    ln2 = cp1_ln2();
    r = isub(ipt(x), iscale(ln2, (double)k_int));
    sum = ipt(1.0);
    term = ipt(1.0);
    for (j = 1; j <= 18; j++) {
        term = idiv(imul(term, r), ipt((double)j));
        sum = iadd(sum, term);
    }
    rm = imag(r);
    rem = 2.0 * imag(term) * (rm / 19.0);
    sum = iadd(sum, isym(rem));
    /* Exact power-of-2 scaling (2^k_int is exact in binary64) */
    scale = ipt(1.0);
    if (k_int >= 0) {
        for (j = 0; j < k_int; j++) scale = iscale(scale, 2.0);
    } else {
        for (j = 0; j < -k_int; j++) scale = iscale(scale, 0.5);
    }
    return imul(sum, scale);
}

static I iexp(I a) {
    I lo = iexp_scalar(ilo(a));
    I hi = iexp_scalar(ihi(a));
    return iiv(ilo(lo), ihi(hi));
}

/* Zero-cancellation enclosure of 1 - exp(-y) for y in [0, 0.5] */
static I i1mexpm(I y) {
    if (ihi(y) <= 0.25 && ilo(y) >= 0.0) {
        I sum = ipt(0.0);
        I term = y; /* (-1)^0 * y^1 / 1! */
        int k;
        for (k = 1; k <= 12; k++) {
            sum = iadd(sum, term);
            term = idiv(ineg(imul(term, y)), ipt((double)(k + 1)));
        }
        return iadd(sum, isym(imag(term)));
    }
    return isub(ipt(1.0), iexp(ineg(y)));
}

static void isincos_red(I r, I *s_out, I *c_out) {
    I r2 = isq(r);
    I sp = r, cp = ipt(1.0);
    I ssum = r, csum = ipt(1.0);
    int k;
    for (k = 1; k <= 8; k++) {
        cp = idiv(ineg(imul(cp, r2)), ipt((double)(2 * k - 1) * (double)(2 * k)));
        csum = iadd(csum, cp);
        sp = idiv(ineg(imul(sp, r2)), ipt((double)(2 * k) * (double)(2 * k + 1)));
        ssum = iadd(ssum, sp);
    }
    {
        double rm = imag(r);
        double crem = imag(cp) * (rm * rm) / (17.0 * 18.0);
        double srem = imag(sp) * (rm * rm) / (18.0 * 19.0);
        csum = iadd(csum, isym(crem));
        ssum = iadd(ssum, isym(srem));
    }
    *c_out = iiv(cp1_dmax(-1.0, ilo(csum)), cp1_dmin(1.0, ihi(csum)));
    *s_out = iiv(cp1_dmax(-1.0, ilo(ssum)), cp1_dmin(1.0, ihi(ssum)));
}

static void isincos(I a, I *s_out, I *c_out) {
    double m;
    int q, mod4;
    I half_pi, r, sr, cr;
    if (iwid(a) > 1.0) {
        *s_out = iiv(-1.0, 1.0);
        *c_out = iiv(-1.0, 1.0);
        return;
    }
    m = imid(a);
    if (m > 1e8 || m < -1e8) {
        *s_out = iiv(-1.0, 1.0);
        *c_out = iiv(-1.0, 1.0);
        return;
    }
    q = cp1_round_near_int(m * 0.636619772367581343);
    half_pi = cp1_half_pi();
    r = isub(a, iscale(half_pi, (double)q));
    if (imag(r) > 1.0) {
        *s_out = iiv(-1.0, 1.0);
        *c_out = iiv(-1.0, 1.0);
        return;
    }
    isincos_red(r, &sr, &cr);
    mod4 = ((q % 4) + 4) % 4;
    if (mod4 == 0)      { *s_out = sr;        *c_out = cr; }
    else if (mod4 == 1) { *s_out = cr;        *c_out = ineg(sr); }
    else if (mod4 == 2) { *s_out = ineg(sr);  *c_out = ineg(cr); }
    else                { *s_out = ineg(cr);  *c_out = sr; }
}

static inline I icos(I a) { I s, c; isincos(a, &s, &c); return c; }
static inline I isin(I a) { I s, c; isincos(a, &s, &c); return s; }

static I iatan_small(I u) {
    /* Valid for |u| <= 0.5 via alternating series */
    I u2 = isq(u);
    I term = u;
    I sum = u;
    int k;
    if (imag(u) > 0.5) { g_cp1_bad = 1; return ipt(0.0); }
    for (k = 1; k <= 12; k++) {
        term = ineg(imul(term, u2));
        sum = iadd(sum, idiv(term, ipt((double)(2 * k + 1))));
    }
    {
        I next_term = imul(term, u2);
        double rem = imag(next_term) / 27.0;
        return iadd(sum, isym(rem));
    }
}

static I ipow_int(I a, int k) {
    I res = ipt(1.0);
    I base = a;
    int e = k;
    if (e < 0) { base = iinv(a); e = -e; }
    while (e > 0) {
        if (e & 1) res = imul(res, base);
        e >>= 1;
        if (e > 0) base = isq(base);
    }
    return res;
}

/* ==================== Asymptotic K_0(z), K_1(z) with Exact Olver Remainder ==================== */
/* For nu in {0, 1} and real z >= 10, the asymptotic series alternates for k >= 1 (nu=1)
 * and k >= 0 (nu=0), so the remainder after n_terms >= 2 has the exact sign of the
 * first neglected term and magnitude bounded by |term_{n_terms}| (DLMF 10.40.10).
 */
static void ibesselk01_asymp(I z, I *k0_out, I *k1_out) {
    I half_pi = cp1_half_pi();
    I pref = imul(isqrt(idiv(half_pi, z)), iexp(ineg(z)));
    int nu;
    for (nu = 0; nu <= 1; nu++) {
        I sum = ipt(1.0);
        I term = ipt(1.0);
        I four_nu2 = ipt((double)(4 * nu * nu));
        int k;
        for (k = 1; k < 28; k++) {
            double odd = (double)(2 * k - 1);
            I num = isub(four_nu2, ipt(odd * odd));
            I den = imul(ipt((double)(8 * k)), z);
            term = imul(term, idiv(num, den));
            sum = iadd(sum, term);
        }
        {
            double odd = (double)(2 * 28 - 1);
            I num = isub(four_nu2, ipt(odd * odd));
            I den = imul(ipt((double)(8 * 28)), z);
            I next_term = imul(term, idiv(num, den));
            /* Alternating remainder is strictly between 0 and next_term */
            I rem = ihull(ipt(0.0), next_term);
            I val = imul(pref, iadd(sum, rem));
            if (nu == 0) *k0_out = val;
            else *k1_out = val;
        }
    }
}

/* ==================== Exact Outward Binary64-to-Decimal ==================== */

static void cp1_big_mul_u32(uint32_t *d, int *n, uint32_t mul) {
    uint64_t carry = 0u;
    int i;
    for (i = 0; i < *n; i++) {
        uint64_t v = (uint64_t)d[i] * (uint64_t)mul + carry;
        d[i] = (uint32_t)(v % 1000000000ULL);
        carry = v / 1000000000ULL;
    }
    while (carry > 0u) {
        d[(*n)++] = (uint32_t)(carry % 1000000000ULL);
        carry /= 1000000000ULL;
    }
}

static void cp1_format_outward_dec(double x, int want_ceil, char *buf, size_t cap) {
    uint64_t bits = 0u, exp_bits, mant;
    uint32_t d[140];
    char digs[1300];
    char sig_digs[20];
    int neg, e, nlimbs, shift10, ndigs, dec_exp, mag_ceil, has_rem, len, i, pos;
    const int SIG = 17;

    if (cap < 32u) return;
    if (x == 0.0) {
        snprintf(buf, cap, "0");
        return;
    }
    memcpy(&bits, &x, sizeof(bits));
    neg = (int)(bits >> 63);
    exp_bits = (bits >> 52) & 0x7ffu;
    mant = bits & ((1ULL << 52) - 1ULL);
    if (exp_bits == 0x7ffu) {
        g_cp1_bad = 1;
        snprintf(buf, cap, "INVALID");
        return;
    }
    if (exp_bits == 0u) {
        e = 1 - 1023 - 52;
    } else {
        mant |= (1ULL << 52);
        e = (int)exp_bits - 1023 - 52;
    }

    mag_ceil = neg ? !want_ceil : want_ceil;

    d[0] = (uint32_t)(mant % 1000000000ULL);
    d[1] = (uint32_t)(mant / 1000000000ULL);
    nlimbs = (d[1] > 0u) ? 2 : 1;

    if (e >= 0) {
        int rem = e;
        while (rem >= 30) { cp1_big_mul_u32(d, &nlimbs, 1073741824u); rem -= 30; }
        if (rem > 0) cp1_big_mul_u32(d, &nlimbs, 1u << rem);
        shift10 = 0;
    } else {
        int rem = -e;
        while (rem >= 13) { cp1_big_mul_u32(d, &nlimbs, 1220703125u); rem -= 13; }
        while (rem > 0) { cp1_big_mul_u32(d, &nlimbs, 5u); rem--; }
        shift10 = e;
    }

    ndigs = 0;
    {
        char top[16];
        int k = snprintf(top, sizeof(top), "%u", d[nlimbs - 1]);
        for (i = 0; i < k; i++) digs[ndigs++] = top[i];
        for (i = nlimbs - 2; i >= 0; i--) {
            uint32_t v = d[i];
            int j;
            for (j = 8; j >= 0; j--) {
                digs[ndigs + j] = (char)('0' + (v % 10u));
                v /= 10u;
            }
            ndigs += 9;
        }
    }
    digs[ndigs] = '\0';
    dec_exp = ndigs - 1 + shift10;

    for (i = 0; i < SIG; i++) {
        sig_digs[i] = (i < ndigs) ? digs[i] : '0';
    }
    sig_digs[SIG] = '\0';

    has_rem = 0;
    for (i = SIG; i < ndigs; i++) {
        if (digs[i] != '0') { has_rem = 1; break; }
    }

    if (mag_ceil && has_rem) {
        int carry = 1;
        for (i = SIG - 1; i >= 0; i--) {
            int val = (sig_digs[i] - '0') + carry;
            if (val >= 10) {
                sig_digs[i] = (char)('0' + (val - 10));
                carry = 1;
            } else {
                sig_digs[i] = (char)('0' + val);
                carry = 0;
                break;
            }
        }
        if (carry) {
            sig_digs[0] = '1';
            for (i = 1; i < SIG; i++) sig_digs[i] = '0';
            dec_exp++;
        }
    }

    len = SIG;
    while (len > 1 && sig_digs[len - 1] == '0') len--;
    sig_digs[len] = '\0';

    pos = 0;
    if (neg && pos + 1 < (int)cap) buf[pos++] = '-';

    if (dec_exp >= -4 && dec_exp < SIG) {
        if (dec_exp < 0) {
            pos += snprintf(buf + pos, cap - (size_t)pos, "0.");
            for (i = 0; i < -dec_exp - 1 && pos + 1 < (int)cap; i++) buf[pos++] = '0';
            snprintf(buf + pos, cap - (size_t)pos, "%s", sig_digs);
        } else {
            for (i = 0; i <= dec_exp && pos + 1 < (int)cap; i++) {
                buf[pos++] = (i < len) ? sig_digs[i] : '0';
            }
            if (len > dec_exp + 1) {
                buf[pos++] = '.';
                snprintf(buf + pos, cap - (size_t)pos, "%s", sig_digs + dec_exp + 1);
            } else {
                buf[pos] = '\0';
            }
        }
    } else {
        buf[pos++] = sig_digs[0];
        if (len > 1) {
            buf[pos++] = '.';
            pos += snprintf(buf + pos, cap - (size_t)pos, "%s", sig_digs + 1);
        }
        snprintf(buf + pos, cap - (size_t)pos, "e%+03d", dec_exp);
    }
}

#endif /* CP1_INTERVAL_H */
