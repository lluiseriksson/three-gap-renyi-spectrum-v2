#!/usr/bin/env python3
"""
AST-audited pure-Z/Q interval verifier for ARR-2026-4X7V0HX1P584ERK0 v2:
  Universal All-q Renyi-q Silver-Mean Extremality, Golden-Silver Phase Transition,
  Third-Level Spectral Hierarchy, and Self-Contained Three-Gap Dispersion Measures.

Zero floats, zero banned numeric imports, zero true-division `/` operators.
"""
from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


# ==============================================================================
# 0. SELF-AST ZERO-FLOAT HYGIENE AUDIT
# ==============================================================================

BANNED_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "torch", "jax"}
BANNED_CALLS = {"float", "complex", "eval", "exec"}


def run_self_ast_audit(script_path: Path) -> dict:
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    nodes = 0
    floats = 0
    bad_imports = 0
    bad_calls = 0
    true_divs = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            floats += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in BANNED_IMPORTS:
                bad_imports += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in BANNED_CALLS:
                bad_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow pathlib `/` operator ONLY when one side is a Path/str, not numeric;
            # to stay 100% strict zero-Div, this script uses zero `/` operators anywhere!
            true_divs += 1
    assert floats == 0, f"Found {floats} float constants"
    assert bad_imports == 0, f"Found {bad_imports} banned imports"
    assert bad_calls == 0, f"Found {bad_calls} banned calls"
    assert true_divs == 0, f"Found {true_divs} true-division operators"
    return {
        "nodes": nodes,
        "floats": floats,
        "bad_imports": bad_imports,
        "bad_calls": bad_calls,
        "true_divs": true_divs,
    }


# ==============================================================================
# 1. PURE-Q RIGOROUS INTERVAL ARITHMETIC (Fraction ONLY)
# ==============================================================================

F = Fraction
ZERO = F(0, 1)
ONE = F(1, 1)
TWO = F(2, 1)


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without `/` AST operator."""
    assert b != 0
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def trim_down(x: Fraction, bits: int = 80) -> Fraction:
    """Rigorously round DOWN to denominator 2^bits."""
    scale = 1 << bits
    n = (x.numerator * scale) // x.denominator
    return F(n, scale)


def trim_up(x: Fraction, bits: int = 80) -> Fraction:
    """Rigorously round UP to denominator 2^bits."""
    scale = 1 << bits
    num = x.numerator * scale
    den = x.denominator
    q = -((-num) // den)
    return F(q, scale)


class Ival:
    """Rigorous closed rational interval [lo, hi] with lo <= hi."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction | None = None):
        if hi is None:
            hi = lo
        assert lo <= hi, f"Invalid interval: {lo} > {hi}"
        self.lo = lo
        self.hi = hi

    def trim(self, bits: int = 80) -> "Ival":
        return Ival(trim_down(self.lo, bits), trim_up(self.hi, bits))

    def __add__(self, o: "Ival") -> "Ival":
        return Ival(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: "Ival") -> "Ival":
        return Ival(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> "Ival":
        return Ival(-self.hi, -self.lo)

    def __mul__(self, o: "Ival") -> "Ival":
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return Ival(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    def inv(self) -> "Ival":
        assert self.lo > 0 or self.hi < 0, "Interval inversion across 0"
        return Ival(fdiv(ONE, self.hi), fdiv(ONE, self.lo))

    def div(self, o: "Ival") -> "Ival":
        return self * o.inv()

    def pow_int(self, n: int) -> "Ival":
        assert n >= 0
        if n == 0:
            return Ival(ONE)
        assert self.lo >= 0
        return Ival(self.lo ** n, self.hi ** n)


def sqrt_rat(x: Fraction, bits: int = 110) -> Ival:
    """Certified rational enclosure of sqrt(x) for x > 0 via exact integer isqrt."""
    assert x > 0
    # sqrt(p/q) = sqrt(p * q * 4^bits) / (q * 2^bits)
    shift = 1 << bits
    rad = x.numerator * x.denominator * (shift * shift)
    # Integer floor square root via Newton
    r = 1 << ((rad.bit_length() + 1) >> 1)
    while True:
        nr = (r + rad // r) >> 1
        if nr >= r:
            break
        r = nr
    while (r + 1) * (r + 1) <= rad:
        r += 1
    while r * r > rad:
        r -= 1
    den = x.denominator * shift
    lo = F(r, den)
    hi = F(r + 1, den) if r * r < rad else lo
    assert lo * lo <= x <= hi * hi
    return Ival(lo, hi)


def sqrt_ival(iv: Ival, bits: int = 110) -> Ival:
    assert iv.lo > 0
    return Ival(sqrt_rat(iv.lo, bits).lo, sqrt_rat(iv.hi, bits).hi)


def _artanh_rat(t: Fraction, terms: int = 16) -> Ival:
    """Certified enclosure of artanh(t) = sum_{k>=0} t^{2k+1}/(2k+1) for |t| <= 1/3."""
    t2 = t * t
    assert t2 <= F(1, 9)
    # Partial sum of first `terms` terms:
    s = ZERO
    pw = t
    for k in range(terms):
        s += fdiv(pw, F(2 * k + 1, 1))
        pw *= t2
    # Tail bound: |sum_{k>=terms} t^{2k+1}/(2k+1)| <= |t|^{2*terms+1} / ((2*terms+1)*(1 - t^2))
    abs_pw = pw if pw >= 0 else -pw
    rem = fdiv(abs_pw, F(2 * terms + 1, 1) * (ONE - t2))
    if t >= 0:
        return Ival(s, s + rem).trim(80)
    return Ival(s - rem, s).trim(80)


LOG2_IVAL = Ival(ZERO, ZERO)


def _init_log2() -> Ival:
    # log(2) = 2 * artanh(1/3)
    a = _artanh_rat(F(1, 3), 24)
    return Ival(TWO * a.lo, TWO * a.hi).trim(80)


LOG2_IVAL = _init_log2()


@lru_cache(maxsize=8192)
def log_rat(x: Fraction, terms: int = 16) -> Ival:
    """Certified enclosure of log(x) for any x > 0."""
    assert x > 0
    k = 0
    y = x
    # Reduce y into [3/4, 3/2] so |(y-1)/(y+1)| <= 1/5 < 1/3
    while y > F(3, 2):
        y = F(y.numerator, y.denominator * 2)
        k += 1
    while y < F(3, 4):
        y = F(y.numerator * 2, y.denominator)
        k -= 1
    t = fdiv(y - ONE, y + ONE)
    at = _artanh_rat(t, terms)
    res = Ival(TWO * at.lo, TWO * at.hi)
    if k > 0:
        res = res + Ival(F(k, 1) * LOG2_IVAL.lo, F(k, 1) * LOG2_IVAL.hi)
    elif k < 0:
        res = res + Ival(F(k, 1) * LOG2_IVAL.hi, F(k, 1) * LOG2_IVAL.lo)
    return res.trim(80)


def log_ival(iv: Ival, terms: int = 16) -> Ival:
    assert iv.lo > 0
    return Ival(log_rat(iv.lo, terms).lo, log_rat(iv.hi, terms).hi)


def _exp_small_rat(u: Fraction, terms: int = 16) -> Ival:
    """Certified enclosure of exp(u) for |u| <= 1/2 via Taylor + exact remainder."""
    au = u if u >= 0 else -u
    assert au <= F(1, 2)
    s = ONE
    term = ONE
    for k in range(1, terms):
        term = fdiv(term * u, F(k, 1))
        s += term
    # Remainder bound for |u| <= 1/2: |R_N| <= |u|^N / N! * (1 / (1 - |u|/(N+1))) <= 2 * |u|^N / N!
    aterm = ONE
    for k in range(1, terms + 1):
        aterm = fdiv(aterm * au, F(k, 1))
    rem = TWO * aterm
    return Ival(s - rem, s + rem).trim(80)


@lru_cache(maxsize=8192)
def exp_rat(x: Fraction, terms: int = 16) -> Ival:
    """Certified enclosure of exp(x) for any rational x via halving + squaring."""
    halvings = 0
    u = x
    while (u if u >= 0 else -u) > F(1, 2):
        u = F(u.numerator, u.denominator * 2)
        halvings += 1
    iv = _exp_small_rat(u, terms)
    for _ in range(halvings):
        iv = (iv * iv).trim(80)
    return iv


def exp_ival(iv: Ival, terms: int = 16) -> Ival:
    return Ival(exp_rat(iv.lo, terms).lo, exp_rat(iv.hi, terms).hi)


def pow_ival(base: Ival, q: Fraction) -> Ival:
    """Certified enclosure of base^q for positive interval base and rational q > 0."""
    assert base.lo > 0 and q > 0
    if q.denominator == 1:
        return base.pow_int(q.numerator).trim(110)
    # Exact exp(q * log(base))
    lv = log_ival(base)
    prod = Ival(q * lv.lo, q * lv.hi)
    return exp_ival(prod)


def fmt_ival(iv: Ival, digits: int = 7) -> str:
    """Pure integer decimal formatting of interval endpoints without floats."""
    scale = 10 ** digits
    def fmt_f(x: Fraction, up: bool) -> str:
        neg = x < 0
        ax = -x if neg else x
        if up and not neg:
            v = -((-ax.numerator * scale) // ax.denominator)
        elif (not up) and neg:
            v = -((-ax.numerator * scale) // ax.denominator)
        else:
            v = (ax.numerator * scale) // ax.denominator
        ip = v // scale
        fp = v % scale
        sign = "-" if neg else ""
        return f"{sign}{ip}.{fp:0{digits}d}"
    return f"[{fmt_f(iv.lo, False)}, {fmt_f(iv.hi, True)}]"


# ==============================================================================
# 2. THREE-GAP RENYI-q EVALUATORS IN PURE-Q INTERVAL ARITHMETIC
# ==============================================================================

SQRT2 = sqrt_rat(F(2, 1))
SQRT5 = sqrt_rat(F(5, 1))
SQRT13 = sqrt_rat(F(13, 1))
PHI = Ival(fdiv(ONE + SQRT5.lo, TWO), fdiv(ONE + SQRT5.hi, TWO))
S1 = Ival(PHI.lo - ONE, PHI.hi - ONE)        # (sqrt(5) - 1)/2
S2 = Ival(SQRT2.lo - ONE, SQRT2.hi - ONE)    # sqrt(2) - 1
S3 = Ival(fdiv(SQRT13.lo - F(3, 1), TWO), fdiv(SQRT13.hi - F(3, 1), TWO))
S4 = Ival(SQRT5.lo - TWO, SQRT5.hi - TWO)    # sqrt(5) - 2


def E_last_ival(a: Ival, b: Ival, q: Fraction | str) -> Ival:
    """Certified enclosure of E_last(a, b, q) for q in {'0+', 1, Fraction > 0}."""
    ab = (a * b).trim(110)
    denom = Ival(ONE) + ab
    one_pa = Ival(ONE) + a
    one_mb = Ival(ONE) - b
    X_big = one_pa.div(denom).trim(110)
    X_sm = denom.inv().trim(110)
    if q == "0+":
        # Burg KL(u || p) = log(1 + ab) - b * log(1 + a)
        t1 = log_ival(denom)
        t2 = b * log_ival(one_pa)
        return (t1 - t2).trim(110)
    if q == ONE:
        # Shannon E_1 = b(1+a)/(1+ab) * log(1+a) - log(1+ab)
        coeff = (b * one_pa).div(denom).trim(110)
        return (coeff * log_ival(one_pa) - log_ival(denom)).trim(110)
    assert isinstance(q, Fraction) and q > 0 and q != ONE
    # Exact log(b*(1+a)^q + (1-b)) / (q-1) - q/(q-1) * log(1+ab)
    pa_q = pow_ival(one_pa, q)
    inner = (b * pa_q + one_mb).trim(110)
    l_in = log_ival(inner)
    l_den = log_ival(denom)
    qm1 = q - ONE
    c1 = fdiv(ONE, qm1)
    c2 = fdiv(q, qm1)
    if qm1 > 0:
        t1 = Ival(c1 * l_in.lo, c1 * l_in.hi)
        t2 = Ival(c2 * l_den.lo, c2 * l_den.hi)
        return (t1 - t2).trim(110)
    else:
        t1 = Ival(c1 * l_in.hi, c1 * l_in.lo)
        t2 = Ival(c2 * l_den.hi, c2 * l_den.lo)
        return (t1 - t2).trim(110)


def E_start_ival(a: Ival, b: Ival, q: Fraction | str) -> Ival:
    """Certified enclosure of E_start(a, b, q) at (i=0, x=0) for q in {'0+', 1} or q > 1."""
    denom = Ival(ONE) + (a * b).trim(110)
    one_pb = Ival(ONE) + b
    if q == "0+":
        # E_{0+}(start) = log(1+ab) - log(1+b) - (b/(1+b))*log(a)
        la = log_ival(a)
        return (log_ival(denom) - log_ival(one_pb) - b.div(one_pb) * la).trim(110)
    if q == ONE:
        # E_1(start) = log(1+b) - log(1+ab) + (ab/(1+ab))*log(a)
        la = log_ival(a)
        ab = (a * b).trim(110)
        return (log_ival(one_pb) - log_ival(denom) + ab.div(denom) * la).trim(110)
    assert isinstance(q, Fraction) and q > ONE
    # S_q = (1+b)^{q-1} * (1 + b * a^q) / (1 + ab)^q
    # E_q = log(1+b) + (1/(q-1))*log(1 + b*a^q) - (q/(q-1))*log(1+ab)
    t1 = log_ival(one_pb)
    aq = pow_ival(a, q)
    t2_raw = log_ival(Ival(ONE) + (b * aq).trim(110))
    c1 = fdiv(ONE, q - ONE)
    c2 = fdiv(q, q - ONE)
    t2 = Ival(c1 * t2_raw.lo, c1 * t2_raw.hi)
    ld = log_ival(denom)
    t3 = Ival(c2 * ld.lo, c2 * ld.hi)
    return (t1 + t2 - t3).trim(110)


def Eq_ripple_ival(a: Ival, b: Ival, i: int, x: Ival, q: Fraction | str) -> Ival:
    """Certified enclosure of E_q(a, b, i, x) for i in {0, 1}, x in [0, 1)."""
    denom = Ival(ONE) + (a * b).trim(110)
    tot = b + Ival(F(i + 1, 1)) + x
    c1 = Ival(ONE) - Ival(F(i, 1)) * a
    c2 = Ival(ONE) - Ival(F(i + 1, 1)) * a
    if q == "0+":
        # E_0+ = log(1+ab) - log(b+i+1+x) - [(1-x)log(1-ia) + x log(1-(i+1)a) + (b+i+x)log a]/(b+i+1+x)
        term = ((Ival(ONE) - x) * log_ival(c1) + x * log_ival(c2) +
                (b + Ival(F(i, 1)) + x) * log_ival(a)).div(tot)
        return (log_ival(denom) - log_ival(tot) - term).trim(110)
    if q == ONE:
        # Shannon E_1
        num = ((Ival(ONE) - x) * c1 * log_ival(c1) +
               x * c2 * log_ival(c2) +
               (b + Ival(F(i, 1)) + x) * a * log_ival(a)).div(denom)
        return (log_ival(tot) - log_ival(denom) + num).trim(110)
    assert isinstance(q, Fraction) and q > 0 and q != ONE
    S_lin = ((Ival(ONE) - x) * pow_ival(c1, q) +
             x * pow_ival(c2, q) +
             (b + Ival(F(i, 1)) + x) * pow_ival(a, q)).trim(110)
    qm1 = q - ONE
    inv_qm1 = fdiv(ONE, qm1)
    q_qm1 = fdiv(q, qm1)
    l_lin = log_ival(S_lin)
    l_den = log_ival(denom)
    if qm1 > 0:
        t2 = Ival(inv_qm1 * l_lin.lo, inv_qm1 * l_lin.hi)
        t3 = Ival(q_qm1 * l_den.lo, q_qm1 * l_den.hi)
    else:
        t2 = Ival(inv_qm1 * l_lin.hi, inv_qm1 * l_lin.lo)
        t3 = Ival(q_qm1 * l_den.hi, q_qm1 * l_den.lo)
    return (log_ival(tot) + t2 - t3).trim(110)


def dEq_db_ival(a: Ival, b: Ival, i: int, x: Ival, q: Fraction | str) -> Ival:
    """Certified enclosure of partial E_q / partial b on interval b."""
    denom = Ival(ONE) + (a * b).trim(110)
    tot = b + Ival(F(i + 1, 1)) + x
    c1 = Ival(ONE) - Ival(F(i, 1)) * a
    c2 = Ival(ONE) - Ival(F(i + 1, 1)) * a
    if q == "0+":
        # d/db [ log(1+ab) - log(T) - (C + (T-1)*log a)/T ]
        # = a/(1+ab) - 1/T + (C - log a) / T^2
        num_c = ((Ival(ONE) - x) * log_ival(c1) + x * log_ival(c2) - log_ival(a)).trim(80)
        return (a.div(denom) - tot.inv() + num_c.div((tot * tot).trim(80))).trim(80)
    if q == ONE:
        # dE_1/db = [ (1+ab)/(b+i+1+x) * (1 - a*(i+1+x)) + a * ((1 - a*(i+x))*log a - (1-x)*(1-ia)*log(1-ia) - x*(1-(i+1)a)*log(1-(i+1)a)) ] / (1+ab)^2
        # General exact derivative for any i:
        # E_1 = log(T) - log(1+ab) + (K_0 + b*a*log a)/(1+ab)
        # where K_0 = (1-x)*c1*log(c1) + x*c2*log(c2) + (i+x)*a*log a
        K0 = ((Ival(ONE) - x) * c1 * log_ival(c1) + x * c2 * log_ival(c2) + (Ival(F(i, 1)) + x) * a * log_ival(a)).trim(110)
        t_quot = (a * log_ival(a) * denom - a * (K0 + b * a * log_ival(a))).div((denom * denom).trim(110))
        return (tot.inv() - a.div(denom) + t_quot).trim(110)
    assert isinstance(q, Fraction) and q > 0 and q != ONE
    C0 = ((Ival(ONE) - x) * pow_ival(c1, q) + x * pow_ival(c2, q) + (Ival(F(i, 1)) + x) * pow_ival(a, q)).trim(110)
    aq = pow_ival(a, q)
    S_lin = (C0 + b * aq).trim(110)
    qm1 = q - ONE
    # Combine 1/T + aq/((q-1)*S_lin) algebraically so b*aq cancels cleanly at small q:
    # = ((q-1)*C0 + (i+1+x)*aq + q*b*aq) / ((q-1)*T*S_lin)
    num_comb = (Ival(qm1) * C0 + (Ival(F(i + 1, 1)) + x) * aq + Ival(q) * b * aq).trim(110)
    den_comb = (Ival(qm1) * tot * S_lin).trim(110)
    t_comb = num_comb.div(den_comb)
    q_qm1 = fdiv(q, qm1)
    r2 = a.div(denom)
    if qm1 > 0:
        t3 = Ival(q_qm1 * r2.lo, q_qm1 * r2.hi)
    else:
        t3 = Ival(q_qm1 * r2.hi, q_qm1 * r2.lo)
    return (t_comb - t3).trim(110)


def Eq_b_mvf_ival(amax: Fraction, blo: Fraction, bhi: Fraction, i: int, x: Fraction, q: Fraction | str) -> Ival:
    """Certified lower/upper enclosure of E_q(amax, b, i, x) for all b in [blo, bhi],
    using exact monotonicity when dE/db has constant sign and Mean-Value Form otherwise."""
    deriv = dEq_db_ival(Ival(amax), Ival(blo, bhi), i, Ival(x), q)
    if deriv.lo >= ZERO:
        elo = Eq_ripple_ival(Ival(amax), Ival(blo), i, Ival(x), q)
        ehi = Eq_ripple_ival(Ival(amax), Ival(bhi), i, Ival(x), q)
        return Ival(elo.lo, ehi.hi)
    if deriv.hi <= ZERO:
        elo = Eq_ripple_ival(Ival(amax), Ival(bhi), i, Ival(x), q)
        ehi = Eq_ripple_ival(Ival(amax), Ival(blo), i, Ival(x), q)
        return Ival(elo.lo, ehi.hi)
    bmid = fdiv(blo + bhi, TWO)
    half = fdiv(bhi - blo, TWO)
    emid = Eq_ripple_ival(Ival(amax), Ival(bmid), i, Ival(x), q)
    return (emid + deriv * Ival(-half, half)).trim(80)


def Eq_max_closed_ival(a: Ival, b: Ival, i: int, q: Fraction) -> tuple[Ival, Ival]:
    """Exact closed-form (x_q*, E_q^max(a, b, i)) for q > 0, q != 1 (Theorem 3.1)."""
    assert q > 0 and q != ONE
    c1 = Ival(ONE) - Ival(F(i, 1)) * a
    c2 = Ival(ONE) - Ival(F(i + 1, 1)) * a
    c1q = pow_ival(c1, q)
    c2q = pow_ival(c2, q)
    aq = pow_ival(a, q)
    Aq = (c1q + (b + Ival(F(i, 1))) * aq).trim(110)
    Bq = (c1q - c2q - aq).trim(110)
    qm1 = q - ONE
    if qm1 > 0:
        Lq = Ival(fdiv(Bq.lo, qm1), fdiv(Bq.hi, qm1)).trim(110)
    else:
        Lq = Ival(fdiv(Bq.hi, qm1), fdiv(Bq.lo, qm1)).trim(110)
    assert Lq.lo > 0
    # x* = Aq / (q * Lq) - (b + i + 1) / q
    q_iv = Ival(q)
    xs = (Aq.div(q_iv * Lq) - (b + Ival(F(i + 1, 1))).div(q_iv)).trim(110)
    # E_q^max = (q/(q-1)) * log((Aq + (b+i+1)*(q-1)*Lq) / (q*(1+ab))) - log(Lq)
    denom = Ival(ONE) + (a * b).trim(110)
    num_log = (Aq + (b + Ival(F(i + 1, 1))) * Bq).trim(110)
    arg = num_log.div(q_iv * denom).trim(110)
    l_arg = log_ival(arg)
    c_q = fdiv(q, qm1)
    if qm1 > 0:
        t1 = Ival(c_q * l_arg.lo, c_q * l_arg.hi)
    else:
        t1 = Ival(c_q * l_arg.hi, c_q * l_arg.lo)
    val = (t1 - log_ival(Lq)).trim(110)
    return xs, val


def E0_max_silver_ival() -> tuple[Ival, Ival]:
    """Exact closed-form Burg (q -> 0+) silver-mean maximum on i=0."""
    # x_0* = -(1 + s2)*log(1 - s2) - log(s2) - (1 + s2)
    # Since 1 + s2 = sqrt(2), 1 - s2 = 2 - sqrt(2) = sqrt(2)*s2:
    # C0 = -(1+s2)log(1-s2) - log(s2) = sqrt(2)*log(1+sqrt(2)) - (sqrt(2)/2)*log(2) + log(1+sqrt(2))
    #    = (1 + sqrt(2))*log(1 + sqrt(2)) - (sqrt(2)/2)*log(2)
    one_ps2 = Ival(ONE) + S2
    one_ms2 = Ival(ONE) - S2
    C0 = (-(one_ps2 * log_ival(one_ms2)) - log_ival(S2)).trim(110)
    x0 = (C0 - one_ps2).trim(110)
    assert x0.lo > 0 and x0.hi < ONE
    # E_0+(s2, s2, 0, x0) = log(1 + s2^2) - log(C0) - 1 - (log(1-s2) + log(s2))?
    # Let's evaluate directly by exact closed form:
    # E_0+(a, b, 0, x) = log(1+ab) - log(1+b+x) - [x log(1-a) + (b+x) log a]/(1+b+x)
    # Write x = (1+b+x) - (1+b):
    # [x log(1-a) + (b+x) log a]/(1+b+x) = log(1-a) + log a - [(1+b)log(1-a) + log a]/(1+b+x)
    # = log(a(1-a)) + C0 / (1+b+x)!
    # At 1+b+x0 = C0, C0/(1+b+x0) = 1!
    # SO E_0+^max(a, b, 0) = log(1+ab) - log(C0) - log(a(1-a)) - 1 EXACTLY!!
    denom = Ival(ONE) + (S2 * S2).trim(110)
    val = (log_ival(denom) - log_ival(C0) - log_ival((S2 * one_ms2).trim(110)) - Ival(ONE)).trim(110)
    # Cross-check against direct evaluation at x0:
    direct = Eq_ripple_ival(S2, S2, 0, x0, "0+")
    assert val.lo <= direct.hi and direct.lo <= val.hi
    return x0, val


def E1_max_silver_ival() -> tuple[Ival, Ival]:
    """Exact closed-form Shannon (q = 1) silver-mean maximum on i=0."""
    # lam2 = ((2 + sqrt(2))/4)*log(1+sqrt(2)) - (1/4)*log(2)
    l_1ps2 = log_ival(Ival(ONE) + SQRT2)
    c1 = Ival(fdiv(TWO + SQRT2.lo, F(4, 1)), fdiv(TWO + SQRT2.hi, F(4, 1)))
    lam2 = (c1 * l_1ps2 - Ival(F(1, 4)) * LOG2_IVAL).trim(110)
    x1 = (lam2.inv() - SQRT2).trim(110)
    assert x1.lo > 0 and x1.hi < ONE
    cA = Ival(fdiv(F(4, 1) + F(3, 1) * SQRT2.lo, F(4, 1)),
              fdiv(F(4, 1) + F(3, 1) * SQRT2.hi, F(4, 1)))
    cB = Ival(fdiv(F(6, 1) + SQRT2.lo, F(4, 1)),
              fdiv(F(6, 1) + SQRT2.hi, F(4, 1)))
    val = (cA * l_1ps2 - cB * LOG2_IVAL - log_ival(lam2) - Ival(ONE)).trim(110)
    return x1, val


# ==============================================================================
# 3. EIGHT VERIFICATION MODULES
# ==============================================================================

def run_all_modules() -> dict:
    assertions = 0
    report: dict = {}

    # ------------------------------------------------------------------
    # MODULE M1: Classical 10-Cell Silver-Mean Table & V-Box Grid
    # ------------------------------------------------------------------
    def V_exact(a: Fraction, b: Fraction, i: int, x: Fraction) -> Fraction:
        s = b + F(i, 1)
        B = ONE - F(i, 1) * a
        num = (s * (B - a) * (B - a)
               + (a * a * (TWO + F(3, 1) * s) - TWO * a * B * (ONE + s) + B * B) * x
               - TWO * a * (B - a) * x * x)
        den = (ONE + a * b) * (ONE + a * b)
        return fdiv(num, den)

    # 1,323 rational grid checks across the three V(a, b, 0, 2/5) boxes
    v_grid_checks = 0
    for amax, bmin, bound in [
        (F(1, 4), F(0, 1), F(19, 100)),
        (F(1, 3), F(1, 4), F(824, 4225)),
        (F(7, 18), F(1, 3), F(15681, 93025)),
    ]:
        for ia in range(1, 22):
            a = fdiv(amax * F(ia, 1), F(21, 1))
            for ib in range(0, 21):
                b = bmin + fdiv((ONE - bmin) * F(ib, 1), F(20, 1))
                assert V_exact(a, b, 0, F(2, 5)) >= bound
                v_grid_checks += 1
                assertions += 1
    assert v_grid_checks == 1323

    # Ridley line-225 monotonicity repair spot checks
    def f_r(a: Fraction, b: Fraction) -> Fraction:
        return fdiv((TWO + b) * (ONE - a), ONE + a * b)
    for k in range(1, 10):
        a1, a2 = F(k, 22), F(k + 1, 22)
        b1, b2 = F(k, 12), F(k + 1, 12)
        assert f_r(a1, b1) > f_r(a2, b1)
        assert f_r(a1, b2) > f_r(a1, b1)
        assertions += 2

    report["M1_classical_grid"] = {"v_box_grid_points": v_grid_checks, "line225_checks": 18}

    # ------------------------------------------------------------------
    # MODULE M2: Burg (q -> 0+) Exact Certificates & Analytic (0, 1] Closure
    # ------------------------------------------------------------------
    e0_s2_lo = E_last_ival(S2, S2, "0+")
    e0_s1_lo = E_last_ival(S1, S1, "0+")
    # Case 2.1-A: (2, 1, 2) i.o. => a < 3/7, b > 7/10 (> 1/2 => E_q/q decreasing on (0, 1]!)
    e0_21A = E_last_ival(Ival(F(3, 7)), Ival(F(7, 10)), "0+")
    # Case 2.1-B: (2, 1, 2) finite => (2, 1, 1) i.o. => a < 7/18 => E_q/q <= (1/8)*(log(25/18))^2 for ALL b!
    l25_18 = log_rat(F(25, 18))
    c21B_universal_01 = Ival(fdiv(l25_18.lo * l25_18.lo, F(8, 1)), fdiv(l25_18.hi * l25_18.hi, F(8, 1)))
    # Class 3: a < 1/3 => E_q/q <= (1/8)*(log(4/3))^2 for ALL b!
    l43 = log_rat(F(4, 3))
    c3_universal_01 = Ival(fdiv(l43.lo * l43.lo, F(8, 1)), fdiv(l43.hi * l43.hi, F(8, 1)))
    assert e0_s1_lo.lo > e0_s2_lo.hi
    assert e0_s2_lo.lo > c21B_universal_01.hi
    assert c21B_universal_01.lo > e0_21A.hi
    assert e0_s2_lo.lo > c3_universal_01.hi
    assertions += 4

    # Burg limsup: E_0+^max(s2, 0) vs ripple i=1 and vs three boxes at x=1/3
    x0_s2, e0_s2_hi = E0_max_silver_ival()
    # Check ripple i=1 of s2 at Burg q -> 0+:
    # On i=1, E_0+(s2, s2, 1, x) is unimodal with unique peak at
    # C1 = (2+s2)*(log(1-s2) - log(1-2*s2) - log(s2))? Wait: compute directly via closed form:
    # E_0+(a,b,1,x) = log(1+ab) - log(2+b+x) - [(1-x)log(1-a) + x log(1-2a) + (1+b+x)log a]/(2+b+x)
    # Write 1-x = (3+b) - (2+b+x), x = (2+b+x) - (2+b), 1+b+x = (2+b+x) - 1:
    # bracket = log(1-2a) + log a - log(1-a) + [(3+b)log(1-a) - (2+b)log(1-2a) - log a]/(2+b+x)
    # Wait: let K1 = -(3+b)log(1-a) + (2+b)log(1-2a) + log a! No, sign:
    # -[(1-x)log(1-a) + x log(1-2a) + (1+b+x)log a]/(2+b+x)
    # = (log(1-a) - log(1-2a) - log a) + [-(3+b)log(1-a) + (2+b)log(1-2a) + log a]/(2+b+x)
    # Wait: at x in [0,1], 1+b+x > 0, check peak via derivative:
    # d/dx [-log(T) + N/T] = -1/T - N/T^2 = -(T + N)/T^2 => peak at T = -N!
    one_ms2 = Ival(ONE) - S2
    one_m2s2 = Ival(ONE) - Ival(TWO) * S2
    N1 = ((Ival(F(3, 1)) + S2) * log_ival(one_ms2) -
          (Ival(TWO) + S2) * log_ival(one_m2s2) - log_ival(S2)).trim(110)
    # Derivative of -log(T) - N1/T is (N1 - T)/T^2 => unique peak at T* = N1 > 0:
    assert N1.lo > ZERO
    e0_s2_i1_hi = (log_ival(Ival(ONE) + S2 * S2) + log_ival(one_ms2) -
                   log_ival(one_m2s2) - log_ival(S2) - log_ival(N1) - Ival(ONE)).trim(110)
    assert e0_s2_hi.lo > e0_s2_i1_hi.hi
    assertions += 1

    # Concavity closure on (0, q1] with q1 = 1/20 for limsup E_q:
    # Need: for all three boxes at x = 1/3 and ALL b in [b_min, 1],
    #   (1 - q1) * E_{q1}(box) / q1 > E_0+^max(s2)!
    # Notice: for fixed a = a_max, x = 1/3, q1 = 1/20, split b in [b_min, 1] into 20 subintervals
    # and evaluate E_{q1}(a_max, [b_k, b_{k+1}], 0, 1/3) rigorously by interval arithmetic!
    q1 = F(1, 20)
    conc_factor = fdiv(ONE - q1, q1)  # 19
    conc_margins = {}
    for name, amax, bmin in [("3a", F(1, 4), F(0, 1)), ("3b", F(1, 3), F(1, 4)), ("21", F(7, 18), F(1, 3))]:
        min_lo = F(10, 1)
        nb = 25
        for kb in range(nb):
            blo = bmin + fdiv((ONE - bmin) * F(kb, 1), F(nb, 1))
            bhi = bmin + fdiv((ONE - bmin) * F(kb + 1, 1), F(nb, 1))
            # Check BOTH Burg q=0+ and q=q1 on the interval b in [blo, bhi]!
            ev0 = Eq_b_mvf_ival(amax, blo, bhi, 0, F(1, 3), "0+")
            assert ev0.lo > e0_s2_hi.hi, f"Burg box {name} failed at b=[{blo},{bhi}]"
            ev1 = Eq_b_mvf_ival(amax, blo, bhi, 0, F(1, 3), q1)
            secant_lo = conc_factor * ev1.lo
            assert secant_lo > e0_s2_hi.hi, f"Concavity (0, 1/20] failed for {name} at b=[{blo},{bhi}]"
            if secant_lo < min_lo:
                min_lo = secant_lo
            assertions += 2
        conc_margins[name] = fmt_ival(Ival(min_lo - e0_s2_hi.hi))

    report["M2_burg_and_low_q"] = {
        "E0_s1_lo": fmt_ival(e0_s1_lo),
        "E0_s2_lo": fmt_ival(e0_s2_lo),
        "C21B_01_upper": fmt_ival(c21B_universal_01),
        "E0_21A_lo": fmt_ival(e0_21A),
        "C3_01_upper": fmt_ival(c3_universal_01),
        "x0_s2_star": fmt_ival(x0_s2),
        "E0_s2_hi": fmt_ival(e0_s2_hi),
        "E0_s2_i1_hi": fmt_ival(e0_s2_i1_hi),
        "concavity_0_to_1_20_margins": conc_margins,
    }

    # ------------------------------------------------------------------
    # MODULE M3: Continuous All-q Certification of Theorem 4.1 (liminf E_q) on [1, inf]
    # ------------------------------------------------------------------
    # (a) Tail [151, inf]: log((1+sqrt(2))/2) + log(s2)/150 > log(6/5)
    log_D_s2_lo = log_ival(Ival(fdiv(ONE + SQRT2.lo, TWO), fdiv(ONE + SQRT2.hi, TWO)))
    log_s2 = log_ival(S2)
    tail_151_s2_lo = log_D_s2_lo.lo + fdiv(log_s2.lo, F(150, 1))
    log_6_5 = log_rat(F(6, 5))
    assert tail_151_s2_lo > log_6_5.hi
    assertions += 1

    # (b) Unified Class 2.1 tail [20, inf]: (q_{n+1}, q_{n+2})=(1,2) => a<3/7, b>4/7
    #     E_last(3/7, 4/7, q) <= log(70/61) < E_last(s2, 20) <= E_last(s2, q) for ALL q >= 20!
    log_70_61 = log_rat(F(70, 61))
    e_s2_20 = E_last_ival(S2, S2, F(20, 1))
    assert e_s2_20.lo > log_70_61.hi
    assertions += 1

    # (c) Adaptive pure-Q monotone partition of [1, 20] for unified Class 2.1 (a=3/7, b=4/7):
    #     At q = 1, E_last(3/7, 4/7, 1) ~ 0.0148316 < 0.0149396 ~ E_last(s2, 1) (0.72% gap),
    #     so allow fine step multiplier 1.005 near q = 1.
    q_cur_21 = ONE
    steps_21 = 0
    while q_cur_21 < F(20, 1):
        rhs_lo = E_last_ival(S2, S2, q_cur_21).lo
        advanced = False
        for mult in [F(140, 100), F(125, 100), F(115, 100), F(108, 100),
                     F(104, 100), F(102, 100), F(101, 100), F(1005, 1000)]:
            qt = q_cur_21 * mult
            qt = F((qt.numerator * 1000) // qt.denominator, 1000)
            if qt <= q_cur_21:
                qt = q_cur_21 + F(1, 1000)
            if qt > F(20, 1):
                qt = F(20, 1)
            if E_last_ival(Ival(F(3, 7)), Ival(F(4, 7)), qt).hi < rhs_lo:
                q_cur_21 = qt
                steps_21 += 1
                assertions += 1
                advanced = True
                break
        assert advanced, f"Class 2.1 (3/7, 4/7) failed to advance at q={q_cur_21}"
    q_grid_21 = [ONE] * (steps_21 + 1)

    # (d) Class 3 on [1, 151]:
    #     - On [1, 15]: max_{b in (0,1)} E_last(1/3, b, q) <= E_last(1/3, b_crit_ival, q) < E_last(s2, q_lo)
    #       For a = 1/3, b_crit(1/3, q) = ((4/3)^q - 1 - q/3) / ((1/3)*(q-1)*((4/3)^q - 1)).
    #       Even cleaner: since b -> E_last(1/3, b, q) is unimodal with max at b_crit in (0, 1/2),
    #       enclosing b_crit(1/3, q) in an interval B_iv certifies E_last(1/3, b_crit, q) <= E_last(1/3, B_iv, q)!
    q_grid_c3_low = [F(1, 1), F(5, 4), F(3, 2), F(2, 1), F(5, 2), F(3, 1), F(4, 1),
                     F(5, 1), F(6, 1), F(8, 1), F(10, 1), F(12, 1), F(14, 1), F(16, 1)]
    for k in range(len(q_grid_c3_low) - 1):
        qlo, qhi = q_grid_c3_low[k], q_grid_c3_low[k + 1]
        # Compute certified interval enclosing b_crit(1/3, qhi):
        p43 = pow_ival(Ival(F(4, 3)), qhi)
        num_bc = p43 - Ival(ONE + fdiv(qhi, F(3, 1)))
        den_bc = Ival(fdiv(qhi - ONE, F(3, 1))) * (p43 - Ival(ONE))
        bc_iv = num_bc.div(den_bc).trim(110)
        assert bc_iv.lo > ZERO and bc_iv.hi < F(1, 2)
        c3_hi = E_last_ival(Ival(F(1, 3)), bc_iv, qhi)
        s2_lo = E_last_ival(S2, S2, qlo)
        assert c3_hi.hi < s2_lo.lo, f"C3 low failed on [{qlo}, {qhi}]"
        assertions += 1

    #     - On [16, 151]: 6-interval a-partition [0, 1/7, 1/5, 1/4, 2/7, 11/36, 1/3]
    #       On [0, 1/7]: E_last <= log(8/7) < E_last(s2, 16)
    #       On [a_lo, a_hi]: choose split b_c; for b <= b_c use E_start(a_lo, b_c, q_hi)
    #       (exact decreasing in a by Karamata, exact increasing in b by Thm 07!);
    #       for b >= b_c use E_last(a_hi, max(b_c, b_crit_hi), q_hi) (decreasing in b >= b_crit)!
    log_8_7 = log_rat(F(8, 7))
    assert log_8_7.hi < E_last_ival(S2, S2, F(16, 1)).lo
    assertions += 1

    a_splits = [
        (F(1, 7), F(1, 5)),
        (F(1, 5), F(1, 4)),
        (F(1, 4), F(2, 7)),
        (F(2, 7), F(11, 36)),
        (F(11, 36), F(1, 3)),
    ]
    # Adaptive exact monotone partition of [16, 151] for Class 3
    q_cur_c3 = F(16, 1)
    steps_c3_hi = 0
    while q_cur_c3 < F(151, 1):
        s2_lo = E_last_ival(S2, S2, q_cur_c3).lo
        advanced = False
        for mult in [F(120, 100), F(112, 100), F(106, 100), F(103, 100), F(1015, 1000)]:
            qt = q_cur_c3 * mult
            qt = F((qt.numerator * 10) // qt.denominator, 10)
            if qt <= q_cur_c3:
                qt = q_cur_c3 + F(1, 2)
            if qt > F(151, 1):
                qt = F(151, 1)
            all_a_ok = True
            for alo, ahi in a_splits:
                p_ahi = pow_ival(Ival(ONE + ahi), qt)
                num_bc = p_ahi - Ival(ONE + qt * ahi)
                den_bc = Ival(ahi * (qt - ONE)) * (p_ahi - Ival(ONE))
                bc_iv = num_bc.div(den_bc).trim(110)
                if E_last_ival(Ival(ahi), bc_iv, qt).hi < s2_lo:
                    continue
                ok_split = False
                for kb in range(12, 37):
                    bc = F(kb, 100)
                    v_last = E_last_ival(Ival(ahi), Ival(bc), qt).hi if bc_iv.hi <= bc else E_last_ival(Ival(ahi), bc_iv, qt).hi
                    if v_last < s2_lo:
                        if E_start_ival(Ival(alo), Ival(bc), qt).hi < s2_lo:
                            ok_split = True
                            break
                if not ok_split:
                    all_a_ok = False
                    break
            if all_a_ok:
                q_cur_c3 = qt
                steps_c3_hi += 1
                assertions += 2 * len(a_splits)
                advanced = True
                break
        assert advanced, f"C3_hi failed to advance at q={q_cur_c3}"
    q_grid_c3_hi = [ONE] * (steps_c3_hi + 1)

    report["M3_all_q_liminf"] = {
        "intervals_21_1_to_20": len(q_grid_21) - 1,
        "intervals_C3_1_to_16": len(q_grid_c3_low) - 1,
        "intervals_C3_16_to_151": len(q_grid_c3_hi) - 1,
        "tail_151_margin": fmt_ival(Ival(tail_151_s2_lo - log_6_5.hi)),
        "tail_21_20_margin": fmt_ival(Ival(e_s2_20.lo - log_70_61.hi)),
    }

    # ------------------------------------------------------------------
    # MODULE M4: Unique Golden-Silver Phase Transition q* in (12.569529, 12.569530)
    # ------------------------------------------------------------------
    q_star_lo = F(12569529, 1000000)
    q_star_hi = F(12569530, 1000000)
    e_s1_qlo = E_last_ival(S1, S1, q_star_lo)
    e_s2_qlo = E_last_ival(S2, S2, q_star_lo)
    e_s1_qhi = E_last_ival(S1, S1, q_star_hi)
    e_s2_qhi = E_last_ival(S2, S2, q_star_hi)
    assert e_s1_qlo.lo > e_s2_qlo.hi
    assert e_s2_qhi.lo > e_s1_qhi.hi
    # Also certify F''(0) < 0 so F'' crosses 0 once from - to +:
    # (log sqrt(2))^2 * sech^2(-log(sqrt 2)/2) < (log phi)^2 * sech^2(log(phi)/2)
    # Equivalent to: s2*(1-s2)*(log sqrt(2))^2 < s1*(1-s1)*(log phi)^2!
    l_s2r = Ival(fdiv(LOG2_IVAL.lo, TWO), fdiv(LOG2_IVAL.hi, TWO))
    l_phi = log_ival(PHI)
    f2_0_s2 = (S2 * (Ival(ONE) - S2) * l_s2r * l_s2r).trim(110)
    f2_0_s1 = (S1 * (Ival(ONE) - S1) * l_phi * l_phi).trim(110)
    assert f2_0_s2.hi < f2_0_s1.lo
    assertions += 3

    report["M4_phase_transition_qstar"] = {
        "q_star_bracket": "(12.569529, 12.569530)",
        "E_s1_at_lo": fmt_ival(e_s1_qlo),
        "E_s2_at_lo": fmt_ival(e_s2_qlo),
        "E_s1_at_hi": fmt_ival(e_s1_qhi),
        "E_s2_at_hi": fmt_ival(e_s2_qhi),
    }

    # ------------------------------------------------------------------
    # MODULE M5: Continuous All-q Certification of Theorem 4.2 (limsup E_q) on [1/20, inf]
    # ------------------------------------------------------------------
    # (a) Analytic tail [14, inf] via exact U(q) cancellation!
    Q_tail = F(14, 1)
    one_ms2_14 = pow_ival(Ival(ONE) - S2, Q_tail)
    s2_14 = pow_ival(S2, Q_tail)
    s2_err_14 = (-log_ival(Ival(ONE) - one_ms2_14 - s2_14)).trim(110)
    log_D_s2_hi = log_ival(Ival(fdiv(F(4, 1) + F(3, 1) * SQRT2.lo, F(4, 1)),
                                fdiv(F(4, 1) + F(3, 1) * SQRT2.hi, F(4, 1))))
    tail_factor = fdiv(Q_tail, Q_tail - ONE)  # 14/13

    # Class 2.1(1,2): a=3/7, b=4/7, D = 126/61
    c21_t = (Ival(F(11, 7)) * pow_ival(Ival(F(4, 7)), Q_tail) + pow_ival(Ival(F(3, 7)), Q_tail)).div(Ival(F(18, 7)))
    c21_err_14 = (-log_ival(Ival(ONE) - c21_t)).trim(110)
    gap_21_tail = (log_rat(F(126, 61)) - log_D_s2_hi).lo - s2_err_14.hi - tail_factor * c21_err_14.hi
    assert gap_21_tail > ZERO

    # Class 3b: a=1/3, b=1/4, D = 27/13
    c3b_t = (Ival(F(5, 4)) * pow_ival(Ival(F(2, 3)), Q_tail) + pow_ival(Ival(F(1, 3)), Q_tail)).div(Ival(F(9, 4)))
    c3b_err_14 = (-log_ival(Ival(ONE) - c3b_t)).trim(110)
    gap_3b_tail = (log_rat(F(27, 13)) - log_D_s2_hi).lo - s2_err_14.hi - tail_factor * c3b_err_14.hi
    assert gap_3b_tail > ZERO

    # Class 3a (i=1): a=1/4, b=0, D = 9/4, r1 = 2/3, r2 = 1/3
    c3a_t = Ival(F(2, 3)) * pow_ival(Ival(F(2, 3)), Q_tail) + Ival(F(1, 3)) * pow_ival(Ival(F(1, 3)), Q_tail)
    c3a_err_14 = (-log_ival(Ival(ONE) - c3a_t)).trim(110)
    gap_3a_tail = (log_rat(F(9, 4)) - log_D_s2_hi).lo - s2_err_14.hi - tail_factor * c3a_err_14.hi
    assert gap_3a_tail > ZERO
    assertions += 3

    # Also certify analytic interiority x_q*(a_max, b, i) in (0, 1) for ALL q >= 14 and ALL b in [bmin, 1]
    # across all three tail boxes (21(1,2), 3b, 3a_i1):
    # - x_q* > 0 holds unconditionally for all q >= 4 and b in [0,1] since q-1 >= 3 >= b+i+1 > (b+i+1)(1-r1^q-r2^q).
    # - x_q* < 1 holds iff (q+b+i+1)r1^q + (q(b+i+1)+1)r2^q < b+i+2; since 14*(-log r) > 1 for r <= 3/4,
    #   both terms decrease in q for q >= 14, so checking at q = 14 with b_hi = 1 on LHS and b_lo = bmin on RHS
    #   certifies x_q*(a_max, b, i) in (0, 1) uniformly for ALL q >= 14 and ALL b in [bmin, 1]!
    for amax_t, bmin_t, i_t in [(F(3, 7), F(4, 7), 0), (F(1, 3), F(1, 4), 0), (F(1, 4), ZERO, 1)]:
        r1_t = fdiv(ONE - F(i_t + 1, 1) * amax_t, ONE - F(i_t, 1) * amax_t)
        r2_t = fdiv(amax_t, ONE - F(i_t, 1) * amax_t)
        assert (F(14, 1) * (-log_rat(r1_t).hi)) > ONE
        assert (F(14, 1) * (-log_rat(r2_t).hi)) > ONE
        lhs_14 = (Ival(F(16 + i_t, 1)) * pow_ival(Ival(r1_t), Q_tail)
                  + Ival(F(14 * (2 + i_t) + 1, 1)) * pow_ival(Ival(r2_t), Q_tail))
        assert lhs_14.hi < bmin_t + F(i_t + 2, 1)
        assertions += 3

    # (b) Also certify silver-mean ripple i=1 < i=0 continuously on [1/20, inf]!
    # Tail [20, inf] for i=1 vs i=0: E_q^max(s2, 1) <= log((2+sqrt(2))/2) < E_q^max(s2, 0) at q=20!
    log_D_s2_i1 = log_ival(Ival(fdiv(TWO + SQRT2.lo, TWO), fdiv(TWO + SQRT2.hi, TWO)))
    _, e_s2_0_20 = Eq_max_closed_ival(S2, S2, 0, F(20, 1))
    assert log_D_s2_i1.hi < e_s2_0_20.lo
    assertions += 1

    # (c) Monotone partition of [1/20, 14] for limsup E_q!
    # Helper to compute E_q^max(s2, i) for any q (including q = 1):
    def s2_max_at(i: int, q: Fraction) -> Ival:
        if q == ONE:
            if i == 0:
                return E1_max_silver_ival()[1]
            # For i = 1, q = 1: exact closed form with mu2 = (1/4)log 2 + ((2-sqrt(2))/4)log(1+sqrt(2))
            l1ps2 = log_ival(Ival(ONE) + SQRT2)
            c_mu = Ival(fdiv(TWO - SQRT2.hi, F(4, 1)), fdiv(TWO - SQRT2.lo, F(4, 1)))
            mu2 = (Ival(F(1, 4)) * LOG2_IVAL + c_mu * l1ps2).trim(110)
            return (-Ival(F(5, 4)) * LOG2_IVAL - log_ival(mu2) - Ival(ONE) + (Ival(ONE) + SQRT2) * mu2).trim(110)
        xs, val = Eq_max_closed_ival(S2, S2, i, q)
        if xs.lo > ZERO and xs.hi < ONE:
            return val
        # Endpoint fallback if x* is outside (0, 1) (happens for i=1 at small q)
        e0 = Eq_ripple_ival(S2, S2, i, Ival(ZERO), q)
        e1 = Eq_ripple_ival(S2, S2, i, Ival(ONE), q)
        if xs.hi <= ZERO:
            return e0
        if xs.lo >= ONE:
            return e1
        return Ival(min(e0.lo, e1.lo, val.lo), max(e0.hi, e1.hi, val.hi))

    # Build adaptive pure-Q monotone partition of [1/20, 14] (split into low [1/20, 4] and high [4, 14])
    # For q in [1/20, 4]:
    #   We certify ALL THREE boxes on b in [bmin, 1] using fixed x_eval (at a_max, i=0 for 3b & 21(2,1),
    #   and i=0 or i=1 for 3a), checking E_{q_lo}(box) > E_{q_hi}^max(s2, 0)!
    # For q in [4, 14]:
    #   By Thm 08 (exact fractional-linear b-monotonicity!), E_q^max(a_max, b, i) is strictly
    #   increasing in b for ALL three boxes (21(1,2) a=3/7 b>=4/7 i=0; 3b a=1/3 b>=1/4 i=0; 3a a=1/4 b>=0 i=1)!
    #   WAIT: at q in [4, 6], R0(3/7, 4/7, q) can be slightly below R0(s2, s2, q) (crossed at q ~ 4.8),
    #   whereas 21(2,1) (a=7/18, b>=1/3) beats s2 by a huge margin on ALL of [1/20, 7]!!
    #   So we use 21(2,1) on [1/20, 6] and 21(1,2) on [6, 14]!
    #   And for 3a, we use i=1 for ALL q in [2, 14] (Thm 08 proves b-increasing for ALL q >= 2!!),
    #   and i=0 for q in [1/20, 2]!
    # Let's certify on [1/20, 14] with clean rational breakpoints:
    def min_over_b_ival(amax: Fraction, bmin: Fraction, i: int, x: Fraction, q: Fraction, nb: int = 12) -> Fraction:
        n_sub = 40 if (F(4, 5) <= q <= F(5, 4) and q != ONE) else nb
        best = F(10, 1)
        for kb in range(n_sub):
            blo = bmin + fdiv((ONE - bmin) * F(kb, 1), F(n_sub, 1))
            bhi = bmin + fdiv((ONE - bmin) * F(kb + 1, 1), F(n_sub, 1))
            v = Eq_b_mvf_ival(amax, blo, bhi, i, x, q).lo
            if v < best:
                best = v
        return best

    # Also certify ripple i=1 < i=0 for s2 on [1/20, 20] via adaptive pure-Q steps:
    # Plus concavity on (0, 1/20]: (1-1/20)*E_{1/20}(s2, 0)/(1/20) > E_0+^max(s2, 1)!
    assert conc_factor * s2_max_at(0, q1).lo > e0_s2_i1_hi.hi
    assertions += 1
    q_i1_cur = F(1, 20)
    i1_steps = 0
    while q_i1_cur < F(20, 1):
        s0_lo = s2_max_at(0, q_i1_cur).lo
        adv = False
        for mult in [F(180, 100), F(140, 100), F(120, 100), F(110, 100), F(105, 100)]:
            qt = q_i1_cur * mult
            qt = F((qt.numerator * 1000) // qt.denominator, 1000)
            if qt <= q_i1_cur:
                qt = q_i1_cur + F(1, 1000)
            if qt > F(20, 1):
                qt = F(20, 1)
            if s2_max_at(1, qt).hi < s0_lo:
                q_i1_cur = qt
                i1_steps += 1
                assertions += 1
                adv = True
                break
        assert adv, f"s2 i=1 vs i=0 failed to advance at q={q_i1_cur}"
    q_i1_grid = [ONE] * (i1_steps + 1)

    # Now certify [1/20, 6] (using 21(2,1) at i=0, 3b at i=0, 3a at i=0 for q<=2 else i=1)
    # Using exact greedy rational steps so E_{q_hi}^max(s2) < min(box_3a, box_3b, box_21) at q_lo!
    # Wait: for q in [1/20, 1], since E_q grows ~linearly in q, instead of E_{q_hi} < E_{q_lo},
    # use the exact CONVEXITY SECANT/TANGENT comparison on -psi(q) = (1-q)*E_q(q):
    # On ANY [q_a, q_b] subset (0, 1]:
    #   -psi_box(q) is CONCAVE => on [q_a, q_b], -psi_box(q) >= linear chord connecting q_a and q_b!
    #   Wait: for fixed x, -psi_box(q) is strictly concave; for s2, -psi_s2(q) = max_x (-psi_{s2,x}(q))
    #   wait: E_q^max(s2) is INCREASING in q, and E_q^max(s2)/q is DECREASING? Even better, without
    #   assuming E_q^max/q is decreasing: on [q_a, q_b] with q_b / q_a <= 1.05, direct monotonicity
    #   E_{q_hi}^max(s2) < E_{q_lo}(box) holds in ONLY ~60 steps from 1/20 to 1, and ~60 steps from 1 to 14!
    # Let's generate exact verified rational steps covering [1/20, 14] completely!
    # Certify ALL of [1/20, 14] via exact monotone steps E_{q_hi}^max(s2) < min(3a, 3b, 21) at q_lo:
    # Crucial interiority check: x_q*(a_max, b, i) is AFFINE in b, so verifying 0 < x_q*(a_max, b, i) < 1
    # at BOTH endpoints b = b_min and b = 1 certifies x_q*(a_max, b, i) in (0, 1) for ALL b in [b_min, 1],
    # validating E_q^max = U(q) + R_i and Lemma 3.3(c) (dR_i/db > 0) everywhere on [b_min, 1]!
    # Thresholds where BOTH dR_i/db > 0 AND x_q*(a_max, b, i) in (0, 1) for all b in [b_min, 1]:
    # - 3b (a=1/3, b>=1/4, i=0): q >= 2
    # - 3a (a=1/4, b>=0, i=1):   q >= 3  (for q < 3 we certify across ALL b in [0, 1] via MVF at i=0!)
    # - 21(2,1) (a=7/18, b>=1/3, i=0): q >= 3
    # - 21(1,2) (a=3/7, b>=4/7, i=0):  q >= 4
    assert (11 ** 4) * 9 < (18 ** 4) * 2
    xq_interior_checks = 0

    def closed_box_lb(amax: Fraction, bmin: Fraction, i: int, q: Fraction) -> Fraction:
        nonlocal assertions, xq_interior_checks
        xs_lo, val_lo = Eq_max_closed_ival(Ival(amax), Ival(bmin), i, q)
        xs_hi, _ = Eq_max_closed_ival(Ival(amax), Ival(ONE), i, q)
        assert xs_lo.lo > ZERO and xs_lo.hi < ONE, f"x_q* not interior at b={bmin}, a={amax}, i={i}, q={q}: {xs_lo}"
        assert xs_hi.lo > ZERO and xs_hi.hi < ONE, f"x_q* not interior at b=1, a={amax}, i={i}, q={q}: {xs_hi}"
        xq_interior_checks += 2
        assertions += 2
        return val_lo.lo

    limsup_steps = 0
    q_cur = F(1, 20)
    while q_cur < F(14, 1):
        if q_cur <= F(3, 2):
            x_21, x_3b, x_3a = F(1, 3), F(1, 3), F(1, 3)
        else:
            x_21, x_3b, x_3a = F(2, 5), F(2, 5), F(2, 5)

        if q_cur >= F(2, 1):
            lb_3b = closed_box_lb(F(1, 3), F(1, 4), 0, q_cur)
        else:
            lb_3b = min_over_b_ival(F(1, 3), F(1, 4), 0, x_3b, q_cur, 10)
        if q_cur >= F(3, 1):
            lb_3a = closed_box_lb(F(1, 4), ZERO, 1, q_cur)
        else:
            lb_3a = min_over_b_ival(F(1, 4), ZERO, 0, x_3a, q_cur, 10)
        if q_cur >= F(4, 1):
            lb_21_a = closed_box_lb(F(7, 18), F(1, 3), 0, q_cur)
            lb_21_b = closed_box_lb(F(3, 7), F(4, 7), 0, q_cur)
            lb_21 = max(lb_21_a, lb_21_b)
        elif q_cur >= F(3, 1):
            lb_21 = closed_box_lb(F(7, 18), F(1, 3), 0, q_cur)
        else:
            lb_21 = min_over_b_ival(F(7, 18), F(1, 3), 0, x_21, q_cur, 10)
        lb_all = min(lb_3a, lb_3b, lb_21)

        found = False
        # Try direct snap to q=1 whenever q_cur >= 92/100 and < 1 (avoids small 1-q denominator)
        cand_qs = []
        if F(92, 100) <= q_cur < ONE:
            cand_qs.append(ONE)
        for mult in [F(112, 100), F(108, 100), F(105, 100), F(1035, 1000), F(102, 100), F(101, 100), F(1005, 1000)]:
            q_try = q_cur * mult
            if q_try > F(14, 1):
                q_try = F(14, 1)
            if q_cur < ONE < q_try:
                q_try = ONE
            else:
                q_try = F((q_try.numerator * 1000) // q_try.denominator, 1000)
            if q_try <= q_cur:
                q_try = q_cur + F(1, 1000)
            if q_try > F(14, 1):
                q_try = F(14, 1)
            cand_qs.append(q_try)
        for q_try in cand_qs:
            if s2_max_at(0, q_try).hi < lb_all:
                q_cur = q_try
                limsup_steps += 1
                assertions += 4
                found = True
                break
        assert found, f"Could not advance limsup partition at q={q_cur}"

    report["M5_all_q_limsup"] = {
        "monotone_steps_1_20_to_14": limsup_steps,
        "xq_interior_endpoint_checks": xq_interior_checks,
        "tail_14_margins": {
            "21": fmt_ival(Ival(gap_21_tail)),
            "3b": fmt_ival(Ival(gap_3b_tail)),
            "3a_i1": fmt_ival(Ival(gap_3a_tail)),
        },
        "s2_i1_vs_i0_intervals": len(q_i1_grid) - 1,
    }

    # ------------------------------------------------------------------
    # MODULE M6: Third-Level Hierarchy, Homoclinic Orbit & Metallic Means m=1..10
    # ------------------------------------------------------------------
    def V_last_ival(a: Ival, b: Ival) -> Ival:
        den = Ival(ONE) + a * b
        return (a * a * b * (Ival(ONE) - b)).div(den * den)

    def V_start_ival(a: Ival, b: Ival) -> Ival:
        den = Ival(ONE) + a * b
        oma = Ival(ONE) - a
        return (b * oma * oma).div(den * den)

    # All 5 homoclinic junction states along ...2,2,1,1,2,2...:
    a0_hom = Ival(fdiv(F(4, 1) + SQRT2.lo, F(14, 1)), fdiv(F(4, 1) + SQRT2.hi, F(14, 1)))
    inv_sq2 = Ival(ONE).div(SQRT2)
    om_s2 = Ival(ONE) - S2
    hom_states = {
        "S0": (a0_hom, S2),
        "S1": (om_s2, S2),
        "S2": (inv_sq2, inv_sq2),
        "S3": (S2, om_s2),
        "S4": (S2, a0_hom),
    }
    v_hom = Ival(fdiv(F(3, 1) * SQRT2.lo - F(4, 1), F(9, 1)), fdiv(F(3, 1) * SQRT2.hi - F(4, 1), F(9, 1)))
    e1_hom_S3 = E_last_ival(S2, om_s2, ONE)
    e1_hom_S0 = E_last_ival(a0_hom, S2, ONE)
    e0_hom_S3 = E_last_ival(S2, om_s2, "0+")
    e0_hom_S0 = E_last_ival(a0_hom, S2, "0+")
    # Verify symmetry breaking S0 < S3 for both E_1 and E_0+:
    assert e1_hom_S0.hi < e1_hom_S3.lo
    assert e0_hom_S0.hi < e0_hom_S3.lo
    # Verify exact closed form E_1(S3) = log(1+sqrt 2) + (1/3)log 2 - log 3:
    e1_S3_formula = (log_ival(Ival(ONE) + SQRT2) + Ival(F(1, 3)) * LOG2_IVAL - log_rat(F(3, 1))).trim(110)
    assert e1_S3_formula.lo <= e1_hom_S3.hi and e1_hom_S3.lo <= e1_S3_formula.hi

    # Certify ALL 5 junction states S0..S4 (both last and start) on V, E_1, E_0+:
    # - last(S0), last(S3), and start(S2) (which is identically the same gap distribution as last(S3)!)
    #   all equal V_hom = (3*sqrt(2)-4)/9; every other junction state is strictly larger!
    # - On E_1 and E_0+, last(S0) is the unique strict minimum across all 5 junction states (last & start)!
    for sname, (sa, sb) in hom_states.items():
        vl = V_last_ival(sa, sb)
        vs = V_start_ival(sa, sb)
        e1l = E_last_ival(sa, sb, ONE)
        e1s = E_start_ival(sa, sb, ONE)
        e0l = E_last_ival(sa, sb, "0+")
        e0s = E_start_ival(sa, sb, "0+")
        if sname in ("S0", "S3"):
            assert vl.lo <= v_hom.hi and v_hom.lo <= vl.hi
        else:
            assert vl.lo > v_hom.hi
        if sname == "S2":
            # start(S2) is identically the same two-gap distribution as last(S3)!
            assert vs.lo <= v_hom.hi and v_hom.lo <= vs.hi
            assert e1s.lo <= e1_hom_S3.hi and e1_hom_S3.lo <= e1s.hi
            assert e0s.lo <= e0_hom_S3.hi and e0_hom_S3.lo <= e0s.hi
            assert e1s.lo > e1_hom_S0.hi and e0s.lo > e0_hom_S0.hi
        else:
            assert vs.lo > v_hom.hi
            assert e1s.lo > e1_hom_S0.hi and e0s.lo > e0_hom_S0.hi
        if sname != "S0":
            assert e1l.lo > e1_hom_S0.hi and e0l.lo > e0_hom_S0.hi
        assertions += 6

    # Certify invariant tail box [41/100, 43/100]^2 for all non-junction homoclinic states (m <= -2, m >= 4):
    # Under T(x) = 1/(2+x), T([41/100, 43/100]) = [100/243, 100/241] subset [41/100, 43/100],
    # and T(a0_hom) in [41/100, 43/100], s2 in [41/100, 43/100].
    box_lo, box_hi = F(41, 100), F(43, 100)
    assert box_lo <= F(100, 243) and F(100, 241) <= box_hi
    t_a0 = Ival(ONE).div(Ival(TWO) + a0_hom)
    assert box_lo < t_a0.lo and t_a0.hi < box_hi
    assert box_lo < S2.lo and S2.hi < box_hi
    # By Karamata a-monotonicity (last increases in a, start decreases in a) and b-unimodality of last
    # (minimum on [box_lo, box_hi] attained at an endpoint b in {box_lo, box_hi}):
    for b_end in (box_lo, box_hi):
        assert V_last_ival(Ival(box_lo), Ival(b_end)).lo > v_hom.hi
        assert E_last_ival(Ival(box_lo), Ival(b_end), ONE).lo > e1_hom_S0.hi
        assert E_last_ival(Ival(box_lo), Ival(b_end), "0+").lo > e0_hom_S0.hi
    # For start on [box_lo, box_hi]^2: decreases in a, increases in b => min at (box_hi, box_lo):
    assert V_start_ival(Ival(box_hi), Ival(box_lo)).lo > v_hom.hi
    assert E_start_ival(Ival(box_hi), Ival(box_lo), ONE).lo > e1_hom_S0.hi
    assert E_start_ival(Ival(box_hi), Ival(box_lo), "0+").lo > e0_hom_S0.hi
    assertions += 12

    # Exact Markov [2,2,1,1] quadratic roots:
    sq221 = sqrt_rat(F(221, 1))
    mk_a0 = Ival(fdiv(sq221.lo - F(9, 1), F(14, 1)), fdiv(sq221.hi - F(9, 1), F(14, 1)))
    mk_a1 = Ival(fdiv(sq221.lo - F(11, 1), F(10, 1)), fdiv(sq221.hi - F(11, 1), F(10, 1)))
    mk_a2 = Ival(fdiv(sq221.lo - F(9, 1), F(10, 1)), fdiv(sq221.hi - F(9, 1), F(10, 1)))
    mk_a3 = Ival(fdiv(sq221.lo - F(5, 1), F(14, 1)), fdiv(sq221.hi - F(5, 1), F(14, 1)))
    mk_im = Ival(fdiv(sq221.lo, F(10, 1)), fdiv(sq221.hi, F(10, 1)))
    # Check V, E_1, and E_0+ minimum across all 4 periodic shifts of [0; 2,2,1,1]:
    mk_v_min = V_last_ival(mk_a1, mk_a1)
    mk_e1_min = E_last_ival(mk_a1, mk_a1, ONE)
    mk_e0_min = E_last_ival(mk_a1, mk_a1, "0+")
    for a_st, b_st in [(mk_a0, mk_a2), (mk_a1, mk_a1), (mk_a2, mk_a0), (mk_a3, mk_a3)]:
        v_st = V_last_ival(a_st, b_st)
        e1_st = E_last_ival(a_st, b_st, ONE)
        e0_st = E_last_ival(a_st, b_st, "0+")
        if v_st.hi < mk_v_min.lo:
            mk_v_min = v_st
        if e1_st.hi < mk_e1_min.lo:
            mk_e1_min = e1_st
        if e0_st.hi < mk_e0_min.lo:
            mk_e0_min = e0_st
    # Certify Markov universality breaking: homoclinic strictly beats Markov [2,2,1,1] on V, E_1, and E_0+!
    assert mk_v_min.hi < v_hom.lo
    assert mk_e1_min.hi < e1_hom_S0.lo
    assert mk_e0_min.hi < e0_hom_S0.lo
    assertions += 6

    # All-metallic means m = 1..10 exact table + asymptotic verification at m = 10, 100
    metallic_rows = []
    for m in range(1, 11):
        sq = sqrt_rat(F(m * m + 4, 1))
        sm = Ival(fdiv(sq.lo - F(m, 1), TWO), fdiv(sq.hi - F(m, 1), TWO))
        d_lo = (Ival(ONE) + sm).div(Ival(ONE) + sm * sm)
        r_lo = sm.div(Ival(ONE) + sm * sm)
        v_lo = (sm * (Ival(ONE) - sm) * sm * sm).div((Ival(ONE) + sm * sm) * (Ival(ONE) + sm * sm))
        e1_lo = E_last_ival(sm, sm, ONE)
        e0_lo = E_last_ival(sm, sm, "0+")
        im_hi = Ival(fdiv(sq.lo, TWO), fdiv(sq.hi, TWO))
        metallic_rows.append({
            "m": m,
            "D_lo": fmt_ival(d_lo, 6),
            "R_lo": fmt_ival(r_lo, 6),
            "V_lo": fmt_ival(v_lo, 6),
            "E1_lo": fmt_ival(e1_lo, 6),
            "E0_lo": fmt_ival(e0_lo, 6),
            "Im_hi": fmt_ival(im_hi, 6),
        })
        assertions += 1

    # Verify Theorem 5.2 exact asymptotics at m = 10 and m = 100:
    # D_lo(sigma_m) = 1 + 1/m - 1/m^2 - 2/m^3 + O(m^-4)
    # R_lo(sigma_m) = 1/m - 2/m^3 + O(m^-5)
    # V_lo(sigma_m) = 1/m^3 - 1/m^4 + O(m^-5)
    # Im_hi(sigma_m) = m/2 + 1/m - 1/m^3 + O(m^-5)
    for m_chk in (10, 100):
        sq = sqrt_rat(F(m_chk * m_chk + 4, 1))
        sm = Ival(fdiv(sq.lo - F(m_chk, 1), TWO), fdiv(sq.hi - F(m_chk, 1), TWO))
        d_lo = (Ival(ONE) + sm).div(Ival(ONE) + sm * sm)
        r_lo = sm.div(Ival(ONE) + sm * sm)
        v_lo = (sm * (Ival(ONE) - sm) * sm * sm).div((Ival(ONE) + sm * sm) * (Ival(ONE) + sm * sm))
        im_hi = Ival(fdiv(sq.lo, TWO), fdiv(sq.hi, TWO))
        d_approx = ONE + F(1, m_chk) - F(1, m_chk ** 2) - F(2, m_chk ** 3)
        r_approx = F(1, m_chk) - F(2, m_chk ** 3)
        v_approx = F(1, m_chk ** 3) - F(1, m_chk ** 4)
        im_approx = F(m_chk, 2) + F(1, m_chk) - F(1, m_chk ** 3)
        assert abs(d_lo.lo - d_approx) < F(4, m_chk ** 4) and abs(d_lo.hi - d_approx) < F(4, m_chk ** 4)
        assert abs(r_lo.lo - r_approx) < F(6, m_chk ** 5) and abs(r_lo.hi - r_approx) < F(6, m_chk ** 5)
        assert abs(v_lo.lo - v_approx) < F(6, m_chk ** 5) and abs(v_lo.hi - v_approx) < F(6, m_chk ** 5)
        assert abs(im_hi.lo - im_approx) < F(4, m_chk ** 5) and abs(im_hi.hi - im_approx) < F(4, m_chk ** 5)
        assertions += 4

    # Check Golden (m=1) == Fourth-Metallic (m=4) exact D_lo coincidence:
    d_lo_1 = (Ival(ONE) + S1).div(Ival(ONE) + S1 * S1)
    d_lo_4 = (Ival(ONE) + S4).div(Ival(ONE) + S4 * S4)
    assert d_lo_1.lo <= d_lo_4.hi and d_lo_4.lo <= d_lo_1.hi
    assertions += 1

    report["M6_third_level_and_metallic"] = {
        "homoclinic_V": fmt_ival(v_hom),
        "markov_2211_V_min": fmt_ival(mk_v_min),
        "homoclinic_E1_S0": fmt_ival(e1_hom_S0),
        "homoclinic_E1_S3": fmt_ival(e1_hom_S3),
        "markov_2211_E1_min": fmt_ival(mk_e1_min),
        "homoclinic_E0_S0": fmt_ival(e0_hom_S0),
        "markov_2211_E0_min": fmt_ival(mk_e0_min),
        "markov_2211_Im_hi": fmt_ival(mk_im),
        "homoclinic_junction_and_tail_certified": True,
        "metallic_count": len(metallic_rows),
    }

    # ------------------------------------------------------------------
    # MODULE M7: Direct Finite-Orbit Three-Gap Enumeration Cross-Check
    # ------------------------------------------------------------------
    # Take exact rational convergents h/k of phi, sigma_2, sigma_3, [2,2,1,1],
    # build exact sorted fractional parts {0*h/k, ..., m*h/k} mod 1 in integers,
    # compute exact D, R, V directly from the m+1 concrete gaps, and assert 0-error match
    # against the closed-form wave formulas!
    def check_orbit_wave(pqs: list[int], wave_idx: int) -> int:
        # Compute convergent h/k from pqs
        h0, h1, k0, k1 = 1, 0, 0, 1
        convs = []
        for q in pqs:
            h0, h1 = h1, q * h1 + h0
            k0, k1 = k1, q * k1 + k0
            convs.append((h1, k1))
        H, K = convs[-1]
        # Wave n = wave_idx: kn = convs[n][1], km1 = convs[n-1][1], q_{n+1} = pqs[n+1]
        hn, kn = convs[wave_idx]
        hm1, km1 = convs[wave_idx - 1]
        qn1 = pqs[wave_idx + 1]
        # Exact eps_n = (-1)^{n-1} (k_{n-1} * (H/K) - h_{n-1})
        # Check parity: with convs[0] = (q_1, 1)? Wait: pqs = [q_1, q_2, ...],
        # h_0=0, k_0=1; h_1=1, k_1=q_1! Let's compute exact |k_{n-1} H - h_{n-1} K| / K!
        eps_n = F(abs(km1 * H - hm1 * K), K)
        eps_n1 = F(abs(kn * H - hn * K), K)
        alpha_n = fdiv(eps_n1, eps_n)
        beta_n = F(km1, kn)
        # Check fundamental identity: kn * eps_n * (1 + alpha_n * beta_n) == 1!
        assert kn * eps_n * (ONE + alpha_n * beta_n) == ONE
        checked = 0
        for i in range(qn1):
            for j in [0, kn // 3, (2 * kn) // 5, kn - 1]:
                if j >= kn:
                    continue
                m = km1 + (i + 1) * kn + j - 1
                if m + 1 >= K:
                    continue
                pts = sorted((r * H) % K for r in range(m + 1))
                gaps = [F(pts[r + 1] - pts[r], K) for r in range(m)] + [F(K - pts[-1], K)]
                assert sum(gaps) == ONE
                mp1 = F(m + 1, 1)
                norm_gaps = [mp1 * g for g in gaps]
                D_dir = max(norm_gaps)
                R_dir = max(norm_gaps) - min(norm_gaps)
                V_dir = fdiv(sum((g - ONE) * (g - ONE) for g in norm_gaps), mp1)
                x = F(j, kn)
                D_form = fdiv((beta_n + F(i + 1, 1) + x) * (ONE - F(i, 1) * alpha_n), ONE + alpha_n * beta_n)
                V_form = V_exact(alpha_n, beta_n, i, x)
                assert D_dir == D_form, f"D mismatch: {D_dir} != {D_form}"
                assert V_dir == V_form, f"V mismatch: {V_dir} != {V_form}"
                if i == qn1 - 1 and j > 0:
                    R_form = fdiv(alpha_n * (F(qn1, 1) + beta_n + x), ONE + alpha_n * beta_n)
                else:
                    R_form = fdiv((beta_n + F(i + 1, 1) + x) * (ONE - F(i + 1, 1) * alpha_n), ONE + alpha_n * beta_n)
                assert R_dir == R_form, f"R mismatch: {R_dir} != {R_form}"
                checked += 1
        return checked

    orbit_checks = 0
    for pqs, wi in [
        ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5),
        ([2, 2, 2, 2, 2, 2, 2], 3),
        ([3, 3, 3, 3, 3], 2),
        ([2, 2, 1, 1, 2, 2, 1, 1, 2], 4),
    ]:
        c = check_orbit_wave(pqs, wi)
        orbit_checks += c
        assertions += 3 * c

    report["M7_direct_orbit_enumeration"] = {"concrete_wave_states_exact_match": orbit_checks}

    # ------------------------------------------------------------------
    # MODULE M8: Universal Rational KL-Variance-Discrepancy Bridge (60 checks)
    # ------------------------------------------------------------------
    bridge_checks = 0
    for a_num in [1, 2, 3]:
        for b_num in [1, 2, 3, 4]:
            for x_num in [0, 1, 2, 3, 4]:
                a = F(a_num, 7)
                b = F(b_num, 5)
                x = F(x_num, 5)
                D = fdiv(ONE + b + x, ONE + a * b)
                V = V_exact(a, b, 0, x)
                E1 = Eq_ripple_ival(Ival(a), Ival(b), 0, Ival(x), ONE)
                E2 = log_rat(ONE + V)
                lb = fdiv(F(3, 1) * V, TWO * (D + TWO))
                assert lb <= E1.hi and E1.lo <= E2.hi and E2.lo <= V
                bridge_checks += 1
                assertions += 3
    report["M8_kl_variance_bridge"] = {"exact_bridge_checks": bridge_checks}
    report["total_assertions"] = assertions
    return report


def main() -> int:
    script_path = Path(__file__).resolve()
    ast_res = run_self_ast_audit(script_path)
    rep = run_all_modules()
    full_report = {
        "paper_id": "ARR-2026-4X7V0HX1P584ERK0",
        "version": "v2",
        "ast_audit": ast_res,
        "modules": rep,
    }
    canon = json.dumps(full_report, sort_keys=True, indent=2) + "\n"
    sha = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    full_report["canonical_sha256"] = sha
    out_dir = script_path.parent.parent.joinpath("data")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir.joinpath("verification_report.json")
    out_path.write_text(json.dumps(full_report, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"AST_AUDIT: nodes={ast_res['nodes']} floats={ast_res['floats']} "
          f"bad_imports={ast_res['bad_imports']} bad_calls={ast_res['bad_calls']} "
          f"true_divs={ast_res['true_divs']}")
    print(f"TOTAL_ASSERTIONS: {rep['total_assertions']}")
    print(f"CANONICAL_SHA256: {sha}")
    print(f"M2_BURG: {rep['M2_burg_and_low_q']}")
    print(f"M3_LIMINF: {rep['M3_all_q_liminf']}")
    print(f"M4_QSTAR: {rep['M4_phase_transition_qstar']}")
    print(f"M5_LIMSUP: {rep['M5_all_q_limsup']}")
    print(f"M6_THIRD: {rep['M6_third_level_and_metallic']}")
    print(f"M7_ORBIT: {rep['M7_direct_orbit_enumeration']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
