# -*- coding: utf-8 -*-
"""stats — what counts of repeated runs say, with a stated confidence, in exact arithmetic (2026-11-29, queue item S).

THE CURATOR'S RULE (2026-11-29): two modes - "нет точного, делаем вероятностный". Where the document settles a state
and declares its questions the judge's answer is exact. Where it carries COUNTS - k times out of n the statement was
seen to hold - no exact value can be earned from them (a device never shows probability 0 or 1; MEASURED on ibm_fez,
28.11: Hardy's three zeros came out 0.003-0.015), but a BOUND can: with confidence 1 − δ the true frequency lies
within ±ε of the observed one. This module computes that ε, and nothing else.

Hoeffding's inequality, for n independent runs of a quantity with values in [lo, hi]:
    P(|mean − E| ≥ ε) ≤ 2·exp(−2·n·ε² / (hi − lo)²)   so   ε = (hi − lo)·sqrt(ln(2/δ) / (2n))   holds with confidence 1 − δ.
It assumes the runs are independent and alike - an assumption about the apparatus, said in every report that uses it.
Several quantities at once: the confidences add (the union bound): m intervals at 1 − δ/m each hold together at 1 − δ.

EVERYTHING IS ROUNDED OUTWARD, in rationals: the logarithm by a series with its remainder bounded above, the square
root by the integer square root. So an interval reported here is never narrower than Hoeffding's, and "above the
bound" is never a rounding artefact.
"""
from fractions import Fraction as Fr
from math import isqrt

LN2_UP = Fr(6931471806, 10 ** 10)          # ln 2 = 0.693147180559945...: a rational above it


def ln_upper(y):
    """a rational not below ln(y), for a rational y ≥ 1 (within 1e-12 of it)"""
    y = Fr(y)
    if y < 1: raise ValueError("ln_upper: y must be at least 1")
    k = 0
    while y >= 2: y /= 2; k += 1
    z = (y - 1) / (y + 1); z2 = z * z; s = Fr(0); t = z; j = 0      # ln y = 2·(z + z³/3 + z⁵/5 + ...), 0 ≤ z ≤ 1/3
    while True:
        s += t / (2 * j + 1); t *= z2; j += 1
        rem = t / ((2 * j + 1) * (1 - z2))                           # what is left of the series is below this
        if rem < Fr(1, 10 ** 13): break
    return k * LN2_UP + 2 * (s + rem)


def sqrt_upper(x, digits=12):
    """a rational not below sqrt(x), x ≥ 0"""
    x = Fr(x); s = 10 ** digits
    n = x.numerator * s * s; d = x.denominator
    r = isqrt(n // d) + 1                                            # r/s > sqrt(x)
    return Fr(r, s)


def confidence(text):
    """ "0.99", "99%", "99/100" -> δ = 1 − confidence, a rational in (0, 1)"""
    t = str(text).strip()
    try: c = Fr(t[:-1]) / 100 if t.endswith("%") else Fr(t)
    except (ValueError, ZeroDivisionError):          # "1/0" raised ZeroDivisionError out of the judge (a probe, 2026-11-29)
        raise ValueError(f"a confidence is a number strictly between 0 and 1, written 0.99, 99% or 99/100: {text!r}")
    if not (0 < c < 1): raise ValueError(f"a confidence must lie strictly between 0 and 1: {text!r}")
    return 1 - c


def half_width(n, delta, span=1):
    """ε with P(|mean − E| ≥ ε) ≤ δ for n runs of a quantity whose values span `span` (1 for a frequency, 2 for a ±1 average)"""
    if n <= 0: raise ValueError("no runs")
    return Fr(span) * sqrt_upper(ln_upper(Fr(2) / Fr(delta)) / (2 * n))


def interval(k, n, delta):
    """the frequency k/n with its interval at confidence 1 − δ, cut to [0, 1]"""
    e = half_width(n, delta); p = Fr(k, n)
    return max(Fr(0), p - e), min(Fr(1), p + e)
