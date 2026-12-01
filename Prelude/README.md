# Prelude

Our own minimal base, no stdlib: Nat, Bool, Eq, Empty, Unit, Sum, Sigma, Dec, List.

Our own tactics (26.11). Each one only BUILDS a proof term, and Agda's type checker checks it. A wrong claim fails to
check; it is never accepted. Regression tests: `Tests/Tactics.agda`.
- `NatRing`: ℕ as a commutative semiring (`*-comm`, `*-assoc`, `*-distribˡ/ʳ`, `interchange`), plus `+-mono` / `*-mono`.
- `Decide`: `decide` / `refute`. Dec instances are assembled by instance search, and the implicit `So (isYes d)` is ⊤
  exactly when the decision says yes. Connectives, ≡ and ≤ on Bool and ℕ, ∀ / ∃ over Bool. `ZTL.Decide` adds ≡ and
  ∀ / ∃ over V. This is the twin of Lean's `by decide`.
- `Ring`: a canonical Horner normal form for ℕ-polynomials, with soundness proved once. `solve` gives equations,
  `solve≤` gives monotone inequalities (the right side minus the left has natural coefficients).
- `RingTactic`: the macros `ring` and `ring≤`, by reflection (allowed under `--safe`). They read the goal, take
  non-arithmetic subterms as atoms, and call `solve` / `solve≤` with `refl`.
Not built: an `omega` (linear arithmetic WITH hypotheses). No proof here needed it beyond what `+-mono` and `ring≤`
give. It is a large job (Presburger with a soundness proof), so it waits until a real case asks for it.
