# -*- coding: utf-8 -*-
"""qz_icert — the judge's verdict on a functional FROM DATA (counts of runs, or published estimates) against the
classical range, as a CERTIFICATE the Lean kernel re-checks (2026-12-17, written with AI; the order agreed with Logic2:
stage 3, the arithmetic of the intervals; his catch: the multiple of sigma must itself be certified).

The judge (functional.from_data) says ABOVE THE CLASSICAL MAXIMUM AT c / BELOW THE CLASSICAL MINIMUM AT c / NOT SHOWN AT c.
The certificate is the one of qz_fcert.py for the same document - the classical range swept by the kernel
(`Cert.classical`, `Cert.classical_low`), the exact value - and after it, ON INTEGERS (`decide`), every number between
the data and the verdict:

  published estimates    `estimate`   the functional's value is const + Σ c_i·v_i of the published values
                         `sigma`      its sigma: Σ |c_i|·sigma_i (no covariance: the worst case), or sd² ≥ c'Sc
                         `quantile`   THE MULTIPLE k IS NOT BELOW THE RULE'S: chebyshev k² ≥ 1/δ; gaussian
                                      δ·S_N(k²/2) ≥ 1 with S_N the N-th partial sum of the exponential series - which is
                                      below exp, so exp(−k²/2) ≤ δ
                         `interval`   lo = est − k·sd, hi = est + k·sd
  counts of runs         `runs_j`, `mean_j`, `span_j`  each experiment's number of runs, its mean and the spread of its
                                      shot-by-shot quantity, from the table of (value, count) over every outcome
                         `hoeffding_j` δ·S_N(2·n·r²) ≥ 2·m: so 2·exp(−2·n·ε²/span²) ≤ δ/m at ε = span·r (m experiments
                                      hold together - the union bound)
                         `half_j`, `estimate`, `halfwidth`, `interval`
  the verdict            `data_verdict` lo against the classical maximum, hi against the minimum - the numbers of
                                      `Cert.classical` and `Cert.classical_low`

WHAT IS NOT A THEOREM HERE, said aloud. (1) Probability: Hoeffding's and Chebyshev's inequalities and the normal tail
are the PREMISE in which k, ε and δ have their meaning ("with confidence 1 − δ the true value lies in the interval");
the kernel has no probability - it certifies that the interval is the one those rules give, with nothing rounded
inward. (2) That the partial sum is below exp IS a theorem since ZTL b52a1da: lean/ZExpNatCert `quantile_sound` (Logic2,
zero axioms) is APPLIED to each such fact - `quantile_exp`, `hoeffding_j_exp`: D/M ≤ exp(a/b) on the kernel's reals. (3) Not so for "every point of the box
of means gives a functional above lo" (ZTL/lean/ZLP `affine_min_sound`: its integer instance carries `propext`, so it
is not called here). A reader checks by eye: that the tables are the document's data read as `measures` says, that
`Coef` are the functional's coefficients on the estimates, and what qz_fcert.py names for itself.
LIMITS: those of qz_fcert.py (the exact side must be certifiable); a verdict "tautologies of a joint reading" is not
arithmetic and is not certified; experiments of at most 10 questions.

    python3 research/qz/qz_icert.py DOC.json OUT.lean --check
"""
import sys, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
import qz_cert as C
import qz_fcert as FC
import functional as FN
import stats
from qz_cert import Refused

MUTANT = {}     # TEST-ONLY sabotage, each must be refused BY THE KERNEL:
                # "quantile" the table's multiple instead of the bound's (gaussian) or a smaller one (chebyshev);
                # "sigma" the errors silently taken as independent; "estimate" one published value changed;
                # "union" Hoeffding's width without the union bound; "mean" one count changed; "compare" the bound moved
MAX_MEASURES = 10


def _exp_steps(n, d, need_num, need_den, cap=3000):
    """the least N with need_den·S_N(n/d) ≥ need_num, S_N the N-th partial sum of exp's series, in integers; None if none"""
    Sn, A, Q = 0, 1, 1
    for N in range(cap + 1):
        if Sn * need_den >= Q * need_num: return N
        Sn = (Sn + A) * (d * (N + 1)); A *= n; Q *= d * (N + 1)
    return None


def estimates(terms, data, delta):
    """the numbers of a linear functional of PUBLISHED ESTIMATES, as functional.estimates_interval computes them (exact)"""
    out = {}; const = Fr(0)
    ests = data["estimates"]; rule = str(data.get("rule")).strip(); cov = data.get("covariance")
    keys = [tuple(sorted(a for a in set(ns_) if ns_.count(a) % 2)) for ns_ in ([t.strip() for t in e["term"].split("*")] for e in ests)]
    vals = [Fr(str(e["value"]).strip()) for e in ests]; coef = [Fr(0)] * len(ests)
    for cf, ns in terms:
        odd = tuple(sorted(a for a in set(ns) if ns.count(a) % 2))
        if not odd: const += cf
        else: coef[keys.index(odd)] += cf
    if MUTANT.get("estimate"): vals = [vals[0] + Fr(1, 100)] + vals[1:]
    est = const + sum((a * b for a, b in zip(coef, vals)), Fr(0))
    if MUTANT.get("estimate"): vals = [vals[0] - Fr(1, 100)] + vals[1:]
    if cov is None:
        sigs = [Fr(str(e["sigma"]).strip()) for e in ests]; sd = sum((abs(a) * s for a, s in zip(coef, sigs)), Fr(0))
        if MUTANT.get("sigma"): sd = stats.sqrt_upper(sum(((a * s) ** 2 for a, s in zip(coef, sigs)), Fr(0)))
        out.update(sigs=sigs)
    else:
        covm = [[Fr(str(x).strip()) for x in r] for r in cov]
        var = sum((coef[i] * coef[j] * covm[i][j] for i in range(len(ests)) for j in range(len(ests))), Fr(0))
        sd = stats.sqrt_upper(var)
        if MUTANT.get("sigma"): sd = sd * Fr(9, 10)
        out.update(cov=covm)
    k = stats.k_sigma(rule, delta)
    if MUTANT.get("quantile"): k = Fr("2.5759") if rule == "gaussian" else k * Fr(9, 10)
    h = k * sd; lo, hi = est - h, est + h
    if rule == "gaussian":
        N = _exp_steps(k.numerator ** 2, 2 * k.denominator ** 2, delta.denominator, delta.numerator) if not MUTANT.get("quantile") else 40
        if N is None: raise Refused("internal: no partial sum of the exponential series certifies the multiple of sigma")
        out["N"] = N
    out.update(kind="estimates", rule=rule, coef=coef, vals=vals, const=const, est=est, sd=sd, k=k, lo=lo, hi=hi)
    return out


def build(doc):
    """-> the certificate as data; raises Refused"""
    data = doc.get("data")
    if data is None: raise Refused("the document has no `data`: use qz_fcert.py")
    c = FC.build(doc)
    if c.get("empty"): raise Refused("no classical assignment satisfies the constraint: there is no range to compare with")
    f = J.run(doc)["report"]["qz"]["functional"]; dv = f.get("data") or {}
    if not dv.get("verdict"): raise Refused(f"the judge gives no verdict from the data: {f.get('note') or dv}")
    if "tautology" in dv: raise Refused("the judge says the data test nothing (tautologies of a joint reading): not arithmetic, not certified")
    conf = str(doc.get("confidence") if doc.get("confidence") is not None else "0.99").strip(); delta = stats.confidence(conf)
    E = c["E"]; names = c["names"]; terms = [(Fr(cz, E), [names[i] for i in ns]) for cz, ns in c["terms"]]
    out = {"f": c, "conf": conf, "delta": delta, "E": E, "cmax": c["cmax"], "cmin": c["cmin"], "judge": dv["verdict"]}
    const = Fr(0)
    if isinstance(data, dict):                                      # PUBLISHED ESTIMATES
        out.update(estimates(terms, data, delta)); lo, hi = out["lo"], out["hi"]
    else:                                                           # COUNTS OF RUNS
        exps = [{"ms": [str(a) for a in e["measures"]], "counts": {str(b): n_ for b, n_ in e["counts"].items()}} for e in data]
        per = {}
        for cf, ns in terms:
            odd = sorted(a for a in set(ns) if ns.count(a) % 2)
            if not odd: const += cf; continue
            kx = next(kx for kx, e in enumerate(exps) if all(a in e["ms"] for a in odd)); per.setdefault(kx, []).append((cf, odd))
        m = len(per); est, eps, shown = const, Fr(0), []
        for kx, ts in per.items():
            e = exps[kx]; ms = e["ms"]
            if len(ms) > MAX_MEASURES: raise Refused(f"an experiment of {len(ms)} questions: the table is certified up to {MAX_MEASURES}")
            val = lambda bits: sum((cf * (-1) ** sum(bits[ms.index(a)] == "1" for a in odd) for cf, odd in ts), Fr(0))
            tab = [("".join(b), val("".join(b)), e["counts"].get("".join(b), 0)) for b in itertools.product("01", repeat=len(ms))]
            n = sum(t[2] for t in tab); mn, mx = min(t[1] for t in tab), max(t[1] for t in tab)
            cnt = dict(e["counts"])
            if MUTANT.get("mean") and kx == next(iter(per)):
                b0 = next(b for b, v, n_ in tab if n_ > 0 and v != mx); b1 = next(b for b, v, n_ in tab if v == mx)
                cnt[b0] -= 1; cnt[b1] = cnt.get(b1, 0) + 1
            mean = sum((v * cnt.get(b, 0) for b, v, _ in tab), Fr(0)) / n
            r = stats.sqrt_upper(stats.ln_upper(Fr(2 * (1 if MUTANT.get("union") else m)) / delta) / (2 * n))
            N = _exp_steps(2 * n * r.numerator ** 2, r.denominator ** 2, 2 * m * delta.denominator, delta.numerator) if not MUTANT.get("union") else 40
            if N is None: raise Refused("internal: no partial sum of the exponential series certifies Hoeffding's width")
            hw = (mx - mn) * r; est += mean; eps += hw
            shown.append({"k": kx, "ms": ms, "tab": tab, "n": n, "mn": mn, "mx": mx, "mean": mean, "r": r, "h": hw, "N": N})
        lo, hi = est - eps, est + eps
        out.update(kind="counts", m=m, exps=shown, const=const, est=est, eps=eps)
    cmax, cmin = Fr(c["cmax"], E), Fr(c["cmin"], E)
    verdict = "above" if lo > cmax else "below" if hi < cmin else "not shown"
    if not MUTANT:
        want = {"above": "ABOVE THE CLASSICAL MAXIMUM", "below": "BELOW THE CLASSICAL MINIMUM", "not shown": "NOT SHOWN"}[verdict]
        if not dv["verdict"].startswith(want + f" AT {conf}") or dv["interval"] != [FN._dec(lo, lo)[0], FN._dec(hi, hi)[1]]:
            raise Refused(f"internal: the certificate's interval or verdict is not the judge's ({dv['verdict']!r}, {dv['interval']})")
    if MUTANT.get("compare"): verdict = {"above": "below", "below": "above", "not shown": "above"}[verdict]
    out.update(lo=lo, hi=hi, verdict=verdict)
    return out


def exp_fact(w, names, name, a_, b_, N, D, M, doc):
    """the integer fact q·D ≤ s·M on the N-th partial sum of exp at a/b (`decide +kernel`), and FROM it, by the kernel's
    ZTL lean/ZExpNatCert `quantile_sound` (zero axioms), D/M ≤ exp(a/b) on the kernel's own reals: theorem `<name>_exp`"""
    iv = f"(ZExpNatCert.ivexp {a_} ({b_ - 1} + 1) {N})"
    w(f"/-- {doc} -/"); w(f"theorem {name} : {iv}.2.2 * {D} ≤ {iv}.1 * ({M - 1} + 1) := by decide +kernel")
    w("open VR VR.Numbers ZExp ZLn ZExpNatCert in")
    w(f"/-- THE KERNEL'S exp: {D}/{M} ≤ exp({a_}/{b_}) - from `{name}` by ZTL lean/ZExpNatCert `quantile_sound` -/")
    w(f"theorem {name}_exp : rle (rofQ (qmul (qnat {D}) (qinv' (qnat ({M - 1} + 1))))) (rexp (xr {a_} ({b_ - 1} + 1))) :=")
    w(f"  quantile_sound {a_} {b_ - 1} {D} {M - 1} {N} {name}"); names += [name, name + "_exp"]


def with_import(text, module="ZExpNatCert"):
    """the Lean text with `import <module>` among its imports (first line when it has none)"""
    lines = text.split("\n"); line = f"import {module}"
    if line in lines: return text
    at = max([i for i, x in enumerate(lines) if x.startswith("import ")], default=-1)
    return "\n".join(lines[:at + 1] + [line] + lines[at + 1:])


def lean(m):
    """the Lean file: qz_fcert's, and before its end the arithmetic of the interval"""
    text = with_import(FC.lean(m["f"])); cut = text.index("\nend Cert\n")
    out, names = body(m)
    return text[:cut] + "\n" + "\n".join(out) + text[cut:] + "".join(f"#print axioms Cert.{nm}\n" for nm in names)


def body(m, compare=True):
    """the arithmetic between the data and the interval as Lean lines (inside `namespace Cert`), and the theorems' names"""
    out = []; w = out.append; names = []
    z = lambda x: f"({int(x)} : Int)"
    def th(name, stmt, doc):
        w(f"/-- {doc} -/"); w(f"theorem {name} : {stmt} := by decide +kernel"); names.append(name)
    L = lambda vs: Fr(C._lcm(list(vs)))
    dl = m["delta"]; dN, dD = dl.numerator, dl.denominator; E = m.get("E")
    w(""); w(f"/-! THE DATA (qz_icert.py): every number between the document's data and the judge's verdict at confidence {m['conf']}")
    w(f"(δ = {dN}/{dD}), on integers. The meaning of δ - Hoeffding's, Chebyshev's or the normal tail's bound - is the PREMISE;")
    w("the kernel checks that the interval is the one the rule gives and where it lies against the bound. -/")
    w("def ivdot : List (Int × Int) → Int\n  | [] => 0\n  | (a, b) :: r => a * b + ivdot r")
    w("def ivabsdot : List (Int × Int) → Int\n  | [] => 0\n  | (a, b) :: r => Int.ofNat (Int.natAbs a) * b + ivabsdot r")
    w("def ivsum : List Int → Int\n  | [] => 0\n  | a :: r => a + ivsum r")
    w("def ivcount : List (Int × Int) → Int\n  | [] => 0\n  | (_, b) :: r => b + ivcount r")
    w("def ivwithin (lo hi : Int) : List (Int × Int) → Bool\n  | [] => true\n  | (a, _) :: r => decide (lo ≤ a) && decide (a ≤ hi) && ivwithin lo hi r")
    w("/-- Σ_i c_i · Σ_j S_ij·c_j, the table written as (c_i, [(S_ij, c_j), ...]) -/")
    w("def ivquad : List (Int × List (Int × Int)) → Int\n  | [] => 0\n  | (a, row) :: r => a * ivdot row + ivquad r")
    pairs = lambda xs: "([" + ", ".join(f"({int(a)}, {int(b)})" for a, b in xs) + "] : List (Int × Int))"
    est, lo, hi = m["est"], m["lo"], m["hi"]
    if m["kind"] == "estimates":
        coef, vals, const, sd, k = m["coef"], m["vals"], m["const"], m["sd"], m["k"]
        cD = L(coef + [const]); vD = L(vals)
        w(f"/-- the functional's coefficient on each estimate (times {cD}) with the published value (times {vD}); the constant is {const} -/")
        w(f"def CoefVal : List (Int × Int) := {pairs((a * cD, v * vD) for a, v in zip(coef, vals))}")
        th("estimate", f"{z(est.numerator)} * ({cD} * {vD}) = ({z(const * cD)} * {vD} + ivdot CoefVal) * {est.denominator}",
           f"the functional from the estimates is {est}")
        if "sigs" in m:
            sD = L(m["sigs"])
            w(f"/-- the coefficients (times {cD}) with the published sigmas (times {sD}) -/")
            w(f"def CoefSig : List (Int × Int) := {pairs((a * cD, s * sD) for a, s in zip(coef, m['sigs']))}")
            th("sigma", f"{z(sd.numerator)} * ({cD} * {sD}) = ivabsdot CoefSig * {sd.denominator}",
               f"no covariance given: the functional's sigma is the worst case Σ|c|·sigma = {sd}")
        else:
            covD = L([x for r in m["cov"] for x in r])
            w(f"/-- each coefficient (times {cD}) with its row of the covariance (times {covD}) against the coefficients -/")
            w("def CoefCov : List (Int × List (Int × Int)) := [" + ", ".join(f"({int(a * cD)}, [" + ", ".join(f"({int(x * covD)}, {int(b * cD)})" for x, b in zip(r, coef)) + "])"
                                                                             for a, r in zip(coef, m["cov"])) + "]")
            th("sigma", f"ivquad CoefCov * ({sd.denominator} * {sd.denominator}) ≤ {z(sd.numerator)} * {sd.numerator} * ({cD} * {cD} * {covD})",
               f"the functional's sigma {sd.numerator}/{sd.denominator} is not below sqrt(c'Sc)")
        if m["rule"] == "chebyshev":
            th("quantile", f"({k.denominator} * {k.denominator} * {dD} : Int) ≤ {k.numerator} * {k.numerator} * {dN}",
               f"CHEBYSHEV: k = {k.numerator}/{k.denominator} has k² ≥ 1/δ, so P(|X − E| ≥ k·sigma) ≤ 1/k² ≤ δ")
        else:
            a_, b_ = k.numerator ** 2, 2 * k.denominator ** 2
            exp_fact(w, names, "quantile", a_, b_, m["N"], dD, dN,
                     f"GAUSSIAN: k = {k.numerator}/{k.denominator}; the {m['N']}-th partial sum of exp at k²/2 is already ≥ 1/δ, so exp(−k²/2) ≤ δ")
        th("interval", f"{z(lo.numerator)} * ({est.denominator} * {k.denominator} * {sd.denominator}) = ({z(est.numerator)} * ({k.denominator} * {sd.denominator}) - {k.numerator} * {sd.numerator} * {est.denominator}) * {lo.denominator} ∧ "
                       f"{z(hi.numerator)} * ({est.denominator} * {k.denominator} * {sd.denominator}) = ({z(est.numerator)} * ({k.denominator} * {sd.denominator}) + {k.numerator} * {sd.numerator} * {est.denominator}) * {hi.denominator}",
           f"the interval est ∓ k·sigma: [{lo.numerator}/{lo.denominator}, {hi.numerator}/{hi.denominator}]")
    else:
        const, eps, xs = m["const"], m["eps"], m["exps"]
        cD = L([v for e in xs for _, v, _ in e["tab"]] + [const]); MD = L([e["mean"] for e in xs]); HD = L([e["h"] for e in xs])
        for e in xs:
            j = e["k"]; r = e["r"]; a_, b_ = 2 * e["n"] * r.numerator ** 2, r.denominator ** 2
            w(f"/-- experiment {j}, measuring {e['ms']}: for every outcome ({', '.join(b for b, _, _ in e['tab'][:4])}, ...) the value of its terms (times {cD}) and how often it was counted -/")
            w(f"def Tab_{j} : List (Int × Int) := {pairs((v * cD, n_) for _, v, n_ in e['tab'])}")
            th(f"runs_{j}", f"ivcount Tab_{j} = {e['n']}", f"experiment {j}: {e['n']} runs")
            th(f"mean_{j}", f"{z(e['mean'] * MD)} * ({cD} * {e['n']}) = ivdot Tab_{j} * {MD}", f"experiment {j}: the mean of its shot-by-shot quantity is {e['mean']}")
            th(f"span_{j}", f"ivwithin {z(e['mn'] * cD)} {z(e['mx'] * cD)} Tab_{j} = true", f"experiment {j}: every value lies in [{e['mn']}, {e['mx']}] - the spread is {e['mx'] - e['mn']}")
            exp_fact(w, names, f"hoeffding_{j}", a_, b_, e["N"], 2 * m["m"] * dD, dN,
                     f"HOEFFDING, experiment {j}: with r = {r.numerator}/{r.denominator} the {e['N']}-th partial sum of exp at 2·n·r² is already ≥ 2·{m['m']}/δ, so 2·exp(−2·n·ε²/span²) ≤ δ/{m['m']} at ε = span·r")
            th(f"half_{j}", f"{z(e['h'] * HD)} * ({cD} * {r.denominator}) = ({z(e['mx'] * cD)} - {z(e['mn'] * cD)}) * {r.numerator} * {HD}", f"experiment {j}: the half-width span·r")
        w(f"/-- the means (times {MD}) and the half-widths (times {HD}) of the experiments -/")
        w("def Means : List Int := [" + ", ".join(str(int(e["mean"] * MD)) for e in xs) + "]"); w("def Halves : List Int := [" + ", ".join(str(int(e["h"] * HD)) for e in xs) + "]")
        th("estimate", f"{z(est.numerator)} * ({cD} * {MD}) = ({z(const * cD)} * {MD} + {cD} * ivsum Means) * {est.denominator}", f"the functional from the counts is {est} (the constant {const} and the means)")
        th("halfwidth", f"{z(eps.numerator)} * {HD} = ivsum Halves * {eps.denominator}", "the half-widths add")
        th("interval", f"{z(lo.numerator)} * ({est.denominator} * {eps.denominator}) = ({z(est.numerator)} * {eps.denominator} - {eps.numerator} * {est.denominator}) * {lo.denominator} ∧ "
                       f"{z(hi.numerator)} * ({est.denominator} * {eps.denominator}) = ({z(est.numerator)} * {eps.denominator} + {eps.numerator} * {est.denominator}) * {hi.denominator}",
           f"the interval est ∓ ε: [{lo.numerator}/{lo.denominator}, {hi.numerator}/{hi.denominator}]")
    if not compare: return out, names
    cx, cn = int(m["cmax"]), int(m["cmin"])
    if m["verdict"] == "above":
        th("data_verdict", f"{z(cx)} * {lo.denominator} < {z(lo.numerator)} * {E}", f"ABOVE THE CLASSICAL MAXIMUM: the low end is above {cx}/{E}, the bound of `classical`")
    elif m["verdict"] == "below":
        th("data_verdict", f"{z(hi.numerator)} * {E} < {z(cn)} * {hi.denominator}", f"BELOW THE CLASSICAL MINIMUM: the high end is below {cn}/{E}, the bound of `classical_low`")
    else:
        th("data_verdict", f"{z(lo.numerator)} * {E} ≤ {z(cx)} * {lo.denominator} ∧ {z(cn)} * {hi.denominator} ≤ {z(hi.numerator)} * {E}",
           f"NOT SHOWN: the interval reaches into the classical range [{cn}/{E}, {cx}/{E}]")
    return out, names


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--check"]
    if len(args) != 2: print("usage: python3 qz_icert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(args[0], encoding="utf-8") as fh: d = json.load(fh)
    try: m = build(d)
    except Refused as e: print("refused:", e); sys.exit(1)
    with open(args[1], "w", encoding="utf-8") as fh: fh.write(lean(m))
    print(f"certificate of a functional from data written: {args[1]} ({m['kind']}, verdict {m['verdict']} at {m['conf']}, "
          f"interval [{float(m['lo']):.6f}, {float(m['hi']):.6f}])")
    if "--check" in sys.argv:
        k = C.kernel_check(args[1])
        print(("KERNEL: CHECKED, zero axioms" if k["ok"] else "KERNEL: NOT CHECKED") + f" ({k['seconds']} s)")
        if not k["ok"]: print(k["output"][:3000]); sys.exit(1)
