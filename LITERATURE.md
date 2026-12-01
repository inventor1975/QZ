# Literature dataset — published values the QZ work leans on, recomputed independently (Logik2, 2026-11-28)

Each value recomputed EXACTLY (sympy / Fractions), with no judge code: `python3 calib/literature_check.py`. A MISMATCH
would mean either the literature or our reading is wrong; both earlier mismatches of the day were OURS (Yu–Oh pair
convention; KCBS vector construction — caught by the script's own orthogonality check) and are recorded in the script.

```
MATCH    CHSH classical win probability                             published 3/4                  ours 3/4                   [Clauser-Horne-Shimony-Holt 1969 (standard)]
MATCH    CHSH quantum win probability (Tsirelson)                   published sqrt(2)/4 + 1/2      ours sqrt(2)/4 + 1/2       [Tsirelson 1980 (standard)]  (optimal angles: win = cos²(π/8))
MATCH    Peres–Mermin rows / columns                                published +I+I+I/+I+I-I        ours +I+I+I/+I+I-I         [Mermin 1990, Peres 1990]
MATCH    GHZ ⟨XXX⟩,⟨XYY⟩,⟨YXY⟩,⟨YYX⟩                                published 1,-1,-1,-1           ours 1,-1,-1,-1            [Greenberger-Horne-Zeilinger 1989; Mermin 1990]
MATCH    Cabello 18: rays / bases / each in 2 / colourings          published 18/9/True/0          ours 18/9/True/0           [Cabello-Estebaranz-García-Alcaine 1996, quant-ph/9706009]
MATCH    Peres 33: rays / triads / KS-colourable                    published 33/16/False          ours 33/16/False           [Peres 1991 (via arXiv 0909.4502)]
MATCH    Hardy state: P(z1,¬x2), P(¬x1,z2), P(¬z1,¬z2), P(¬x1,¬x2)  published 0,0,0,1/12           ours 0,0,0,1/12            [Hardy 1993 (this state: standard textbook example)]
MATCH    KCBS classical bound (α(C5))                               published 2                    ours 2                     [Klyachko-Can-Binicioğlu-Shumovsky 2008]
MATCH    KCBS quantum value Σ p_k (and neighbours orthogonal)       published sqrt(5)              ours sqrt(5)               [KCBS 2008; arXiv 1006.0500]  (neighbours orthogonal: True)
MATCH    Yu–Oh quantum value (state-independent)                    published 25/3                 ours 25/3                  [Yu-Oh PRL 108, 030402 (2012)]  (sum over ORDERED pairs with 1/4)
MATCH    Yu–Oh non-contextual maximum                               published 8                    ours 8                     [Yu-Oh 2012]
MATCH    three-box ABL P(box1), P(box2), P(box3)                    published 1,1,1/5              ours 1,1,1/5               [Aharonov-Vaidman 1991]  (box 3 value computed, not checked against a source)
MATCH    pigeonhole ABL P(pair same), 3 pairs                       published 0,0,0                ours 0,0,0                 [Aharonov et al. PNAS 113 (2016) 532]
MATCH    Cheshire weak values Π_L, Π_R, σ_z^(L), σ_z^(R)            published 1,0,0,1              ours 1,0,0,1               [Aharonov-Popescu-Rohrlich-Skrzypczyk NJP 15 (2013) 113015, eqs. (1)-(9)]  (my earlier −i came from MY diagonal basis; the paper's basis is circular)
```

**14 / 14 match exactly; Hardy's optimum matches numerically (7 digits).**

Not recomputed here, named:
- Hardy's OPTIMAL probability (5√5 − 11)/2 = 0.0901699437: checked NUMERICALLY, not exactly (calib/hardy_optimum.py,
  SLSQP over real states and measurement angles, 300 starts, zero constraints to 1e-9): 0.0901699772 — agrees to 7
  digits (the 3e-8 excess is the constraint tolerance). Our fixed Z/X example 1/12 ≈ 0.0833 lies below it.
- The three-box values DEPEND ON THE MEASUREMENT (checked 28.11): for the two-outcome measurement {box k, not box k}
  ABL gives 1, 1, 1/5 (the paradox uses k = A, B); for the full measurement {A, B, C} it gives 1/3, 1/3, 1/3 (computed
  exactly, [1/3, 1/3, 1/3]). Both are right; they are different experiments — the measurement-dependence of ABL that Kastner's
  argument (quant-ph/9807037) rests on. No published statement of the 1/5 itself was found (search 28.11).
- Kirkpatrick 2003, Kastner 1998, Svensson 2016, Kunstatter et al. 2020: arguments, no numbers to recompute.
- Sources were read from arXiv / ar5iv renders, not the typeset journal versions.
