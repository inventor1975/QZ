-- ZTL.ZRuntimeGate — a runtime gate that admits in linear time: one pass computes the reading; the gate is sound
-- (incomplete: non-contradiction on a mark is earned but not admitted), costs exactly the size, and after a change of ONE
-- atom re-evaluates only the touched spine (at most the size) and agrees with a fresh gate.
-- Twin of ../ZTL/lean/ZRuntimeGate.lean (Logik2, 2026-11-28). Nat.beq is eqb. CHANGED (same values): size, the step
-- counts, touched and the re-evaluation cost are written with suc (Lean: … + 1; Agda's + recurses on its first argument).
module ZTL.ZRuntimeGate where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-+-r; ≤-+-l)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-refl)
open import ZTL.ZRead using (Pair; rd; atomR; comb; earnedR)
open import ZTL.ZTopology using (earned; forced-sub-earned; blank; nonContradiction; not-a-and-not-a-earned)

PV : Set
PV = Pair

atomP : V → PV
atomP = atomR

pneg : PV → PV
pneg p = snd p , fst p

pand : PV → PV → PV
pand = comb _&&_

por : PV → PV → PV
por = comb _||_

pimp : PV → PV → PV
pimp = comb (λ a b → not a || b)

pxor : PV → PV → PV
pxor = comb _!=B_

pxnor : PV → PV → PV
pxnor = comb _==B_

isT : PV → Bool
isT p = not (snd p)

gate : (ℕ → V) → Fm → Bool
gate v φ = isT (rd v φ)

not-true : (b : Bool) → not b ≡ true → b ≡ false
not-true false _ = refl
not-true true ()

gate-sound : {v : ℕ → V} {φ : Fm} → gate v φ ≡ true → earned φ v
gate-sound {v} {φ} h = forced-sub-earned {φ} {v} (not-true (snd (rd v φ)) h)

size : Fm → ℕ
size (atom _) = 1
size top = 1
size bot = 1
size (neg φ) = suc (size φ)
size (conj φ ψ) = suc (size φ + size ψ)
size (disj φ ψ) = suc (size φ + size ψ)
size (imp φ ψ) = suc (size φ + size ψ)
size (xor φ ψ) = suc (size φ + size ψ)
size (xnor φ ψ) = suc (size φ + size ψ)

rdC : (ℕ → V) → Fm → PV × ℕ
rdC v (atom n) = atomP (v n) , 1
rdC v top = (true , false) , 1
rdC v bot = (false , true) , 1
rdC v (neg φ) = pneg (fst (rdC v φ)) , suc (snd (rdC v φ))
rdC v (conj φ ψ) = pand (fst (rdC v φ)) (fst (rdC v ψ)) , suc (snd (rdC v φ) + snd (rdC v ψ))
rdC v (disj φ ψ) = por (fst (rdC v φ)) (fst (rdC v ψ)) , suc (snd (rdC v φ) + snd (rdC v ψ))
rdC v (imp φ ψ) = pimp (fst (rdC v φ)) (fst (rdC v ψ)) , suc (snd (rdC v φ) + snd (rdC v ψ))
rdC v (xor φ ψ) = pxor (fst (rdC v φ)) (fst (rdC v ψ)) , suc (snd (rdC v φ) + snd (rdC v ψ))
rdC v (xnor φ ψ) = pxnor (fst (rdC v φ)) (fst (rdC v ψ)) , suc (snd (rdC v φ) + snd (rdC v ψ))

rdC-value : (v : ℕ → V) (φ : Fm) → fst (rdC v φ) ≡ rd v φ
rdC-value v (atom n) = refl
rdC-value v top = refl
rdC-value v bot = refl
rdC-value v (neg φ) = cong pneg (rdC-value v φ)
rdC-value v (conj φ ψ) = cong₂ pand (rdC-value v φ) (rdC-value v ψ)
rdC-value v (disj φ ψ) = cong₂ por (rdC-value v φ) (rdC-value v ψ)
rdC-value v (imp φ ψ) = cong₂ pimp (rdC-value v φ) (rdC-value v ψ)
rdC-value v (xor φ ψ) = cong₂ pxor (rdC-value v φ) (rdC-value v ψ)
rdC-value v (xnor φ ψ) = cong₂ pxnor (rdC-value v φ) (rdC-value v ψ)

rdC-steps : (v : ℕ → V) (φ : Fm) → snd (rdC v φ) ≡ size φ
rdC-steps v (atom n) = refl
rdC-steps v top = refl
rdC-steps v bot = refl
rdC-steps v (neg φ) = cong suc (rdC-steps v φ)
rdC-steps v (conj φ ψ) = cong suc (cong₂ _+_ (rdC-steps v φ) (rdC-steps v ψ))
rdC-steps v (disj φ ψ) = cong suc (cong₂ _+_ (rdC-steps v φ) (rdC-steps v ψ))
rdC-steps v (imp φ ψ) = cong suc (cong₂ _+_ (rdC-steps v φ) (rdC-steps v ψ))
rdC-steps v (xor φ ψ) = cong suc (cong₂ _+_ (rdC-steps v φ) (rdC-steps v ψ))
rdC-steps v (xnor φ ψ) = cong suc (cong₂ _+_ (rdC-steps v φ) (rdC-steps v ψ))

gateC : (ℕ → V) → Fm → Bool × ℕ
gateC v φ = isT (fst (rdC v φ)) , snd (rdC v φ)

gateC-steps : (v : ℕ → V) (φ : Fm) → gateC v φ ≡ (gate v φ , size φ)
gateC-steps v φ = cong₂ _,_ (cong isT (rdC-value v φ)) (rdC-steps v φ)

gate-incomplete : (gate blank nonContradiction ≡ false) × earned nonContradiction blank
gate-incomplete = refl , not-a-and-not-a-earned

occ : ℕ → Fm → Bool
occ a (atom n) = eqb n a
occ a top = false
occ a bot = false
occ a (neg φ) = occ a φ
occ a (conj φ ψ) = occ a φ || occ a ψ
occ a (disj φ ψ) = occ a φ || occ a ψ
occ a (imp φ ψ) = occ a φ || occ a ψ
occ a (xor φ ψ) = occ a φ || occ a ψ
occ a (xnor φ ψ) = occ a φ || occ a ψ

beq-self : (n : ℕ) → eqb n n ≡ true
beq-self = eqb-refl

or-false-left : {x y : Bool} → (x || y) ≡ false → x ≡ false
or-false-left {false} _ = refl
or-false-left {true} ()

or-false-right : {x y : Bool} → (x || y) ≡ false → y ≡ false
or-false-right {false} h = h
or-false-right {true} ()

ne-of-nocc : (a n : ℕ) → eqb n a ≡ false → ¬ (n ≡ a)
ne-of-nocc a n ho e = true≢false (trans (sym (eqb-refl a)) (trans (cong (λ j → eqb j a) (sym e)) ho))

rd-frozen : (a : ℕ) (v w : ℕ → V) → ((n : ℕ) → ¬ (n ≡ a) → v n ≡ w n) → (φ : Fm) → occ a φ ≡ false → rd v φ ≡ rd w φ
rd-frozen a v w h (atom n) ho = cong atomR (h n (ne-of-nocc a n ho))
rd-frozen a v w h top ho = refl
rd-frozen a v w h bot ho = refl
rd-frozen a v w h (neg φ) ho = cong pneg (rd-frozen a v w h φ ho)
rd-frozen a v w h (conj φ ψ) ho = cong₂ pand (rd-frozen a v w h φ (or-false-left ho)) (rd-frozen a v w h ψ (or-false-right {occ a φ} ho))
rd-frozen a v w h (disj φ ψ) ho = cong₂ por (rd-frozen a v w h φ (or-false-left ho)) (rd-frozen a v w h ψ (or-false-right {occ a φ} ho))
rd-frozen a v w h (imp φ ψ) ho = cong₂ pimp (rd-frozen a v w h φ (or-false-left ho)) (rd-frozen a v w h ψ (or-false-right {occ a φ} ho))
rd-frozen a v w h (xor φ ψ) ho = cong₂ pxor (rd-frozen a v w h φ (or-false-left ho)) (rd-frozen a v w h ψ (or-false-right {occ a φ} ho))
rd-frozen a v w h (xnor φ ψ) ho = cong₂ pxnor (rd-frozen a v w h φ (or-false-left ho)) (rd-frozen a v w h ψ (or-false-right {occ a φ} ho))

data CT : Set where
  leaf : PV → CT
  un : PV → CT → CT
  bin : PV → CT → CT → CT

val : CT → PV
val (leaf x) = x
val (un x _) = x
val (bin x _ _) = x

left right : CT → CT
left (leaf x) = leaf x
left (un _ c) = c
left (bin _ l _) = l
right (leaf x) = leaf x
right (un _ c) = c
right (bin _ _ r) = r

build : (ℕ → V) → Fm → CT
build v (atom n) = leaf (atomP (v n))
build v top = leaf (true , false)
build v bot = leaf (false , true)
build v (neg φ) = un (pneg (val (build v φ))) (build v φ)
build v (conj φ ψ) = bin (pand (val (build v φ)) (val (build v ψ))) (build v φ) (build v ψ)
build v (disj φ ψ) = bin (por (val (build v φ)) (val (build v ψ))) (build v φ) (build v ψ)
build v (imp φ ψ) = bin (pimp (val (build v φ)) (val (build v ψ))) (build v φ) (build v ψ)
build v (xor φ ψ) = bin (pxor (val (build v φ)) (val (build v ψ))) (build v φ) (build v ψ)
build v (xnor φ ψ) = bin (pxnor (val (build v φ)) (val (build v ψ))) (build v φ) (build v ψ)

build-val : (v : ℕ → V) (φ : Fm) → val (build v φ) ≡ rd v φ
build-val v (atom n) = refl
build-val v top = refl
build-val v bot = refl
build-val v (neg φ) = cong pneg (build-val v φ)
build-val v (conj φ ψ) = cong₂ pand (build-val v φ) (build-val v ψ)
build-val v (disj φ ψ) = cong₂ por (build-val v φ) (build-val v ψ)
build-val v (imp φ ψ) = cong₂ pimp (build-val v φ) (build-val v ψ)
build-val v (xor φ ψ) = cong₂ pxor (build-val v φ) (build-val v ψ)
build-val v (xnor φ ψ) = cong₂ pxnor (build-val v φ) (build-val v ψ)

touched : ℕ → Fm → ℕ
touched a (atom n) = if eqb n a then 1 else 0
touched a top = 0
touched a bot = 0
touched a (neg φ) = if occ a φ then suc (touched a φ) else 0
touched a (conj φ ψ) = if (occ a φ || occ a ψ) then suc (touched a φ + touched a ψ) else 0
touched a (disj φ ψ) = if (occ a φ || occ a ψ) then suc (touched a φ + touched a ψ) else 0
touched a (imp φ ψ) = if (occ a φ || occ a ψ) then suc (touched a φ + touched a ψ) else 0
touched a (xor φ ψ) = if (occ a φ || occ a ψ) then suc (touched a φ + touched a ψ) else 0
touched a (xnor φ ψ) = if (occ a φ || occ a ψ) then suc (touched a φ + touched a ψ) else 0

reval : ℕ → (ℕ → V) → Fm → CT → CT × ℕ
reval a w (atom n) c = if eqb n a then (leaf (atomP (w n)) , 1) else (c , 0)
reval a w top c = c , 0
reval a w bot c = c , 0
reval a w (neg φ) c = if occ a φ then (un (pneg (val (fst (reval a w φ (left c))))) (fst (reval a w φ (left c))) , suc (snd (reval a w φ (left c)))) else (c , 0)
reval a w (conj φ ψ) c = if (occ a φ || occ a ψ)
  then (bin (pand (val (fst (reval a w φ (left c)))) (val (fst (reval a w ψ (right c))))) (fst (reval a w φ (left c))) (fst (reval a w ψ (right c))) ,
        suc (snd (reval a w φ (left c)) + snd (reval a w ψ (right c))))
  else (c , 0)
reval a w (disj φ ψ) c = if (occ a φ || occ a ψ)
  then (bin (por (val (fst (reval a w φ (left c)))) (val (fst (reval a w ψ (right c))))) (fst (reval a w φ (left c))) (fst (reval a w ψ (right c))) ,
        suc (snd (reval a w φ (left c)) + snd (reval a w ψ (right c))))
  else (c , 0)
reval a w (imp φ ψ) c = if (occ a φ || occ a ψ)
  then (bin (pimp (val (fst (reval a w φ (left c)))) (val (fst (reval a w ψ (right c))))) (fst (reval a w φ (left c))) (fst (reval a w ψ (right c))) ,
        suc (snd (reval a w φ (left c)) + snd (reval a w ψ (right c))))
  else (c , 0)
reval a w (xor φ ψ) c = if (occ a φ || occ a ψ)
  then (bin (pxor (val (fst (reval a w φ (left c)))) (val (fst (reval a w ψ (right c))))) (fst (reval a w φ (left c))) (fst (reval a w ψ (right c))) ,
        suc (snd (reval a w φ (left c)) + snd (reval a w ψ (right c))))
  else (c , 0)
reval a w (xnor φ ψ) c = if (occ a φ || occ a ψ)
  then (bin (pxnor (val (fst (reval a w φ (left c)))) (val (fst (reval a w ψ (right c))))) (fst (reval a w φ (left c))) (fst (reval a w ψ (right c))) ,
        suc (snd (reval a w φ (left c)) + snd (reval a w ψ (right c))))
  else (c , 0)

build-frozen : (a : ℕ) (v w : ℕ → V) → ((n : ℕ) → ¬ (n ≡ a) → v n ≡ w n) → (φ : Fm) → occ a φ ≡ false → build v φ ≡ build w φ
build-frozen a v w h (atom n) ho = cong (λ x → leaf (atomP x)) (h n (ne-of-nocc a n ho))
build-frozen a v w h top ho = refl
build-frozen a v w h bot ho = refl
build-frozen a v w h (neg φ) ho = cong (λ t → un (pneg (val t)) t) (build-frozen a v w h φ ho)
build-frozen a v w h (conj φ ψ) ho = cong₂ (λ s t → bin (pand (val s) (val t)) s t) (build-frozen a v w h φ (or-false-left ho)) (build-frozen a v w h ψ (or-false-right {occ a φ} ho))
build-frozen a v w h (disj φ ψ) ho = cong₂ (λ s t → bin (por (val s) (val t)) s t) (build-frozen a v w h φ (or-false-left ho)) (build-frozen a v w h ψ (or-false-right {occ a φ} ho))
build-frozen a v w h (imp φ ψ) ho = cong₂ (λ s t → bin (pimp (val s) (val t)) s t) (build-frozen a v w h φ (or-false-left ho)) (build-frozen a v w h ψ (or-false-right {occ a φ} ho))
build-frozen a v w h (xor φ ψ) ho = cong₂ (λ s t → bin (pxor (val s) (val t)) s t) (build-frozen a v w h φ (or-false-left ho)) (build-frozen a v w h ψ (or-false-right {occ a φ} ho))
build-frozen a v w h (xnor φ ψ) ho = cong₂ (λ s t → bin (pxnor (val s) (val t)) s t) (build-frozen a v w h φ (or-false-left ho)) (build-frozen a v w h ψ (or-false-right {occ a φ} ho))

reval-correct : (a : ℕ) (v w : ℕ → V) → ((n : ℕ) → ¬ (n ≡ a) → v n ≡ w n) → (φ : Fm) → fst (reval a w φ (build v φ)) ≡ build w φ
reval-correct a v w h (atom n) with eqb n a in e
... | true = refl
... | false = cong (λ x → leaf (atomP x)) (h n (ne-of-nocc a n e))
reval-correct a v w h top = refl
reval-correct a v w h bot = refl
reval-correct a v w h (neg φ) with occ a φ in ho
... | true = cong (λ t → un (pneg (val t)) t) (reval-correct a v w h φ)
... | false = build-frozen a v w h (neg φ) ho
reval-correct a v w h (conj φ ψ) with (occ a φ || occ a ψ) in ho
... | true = cong₂ (λ s t → bin (pand (val s) (val t)) s t) (reval-correct a v w h φ) (reval-correct a v w h ψ)
... | false = build-frozen a v w h (conj φ ψ) ho
reval-correct a v w h (disj φ ψ) with (occ a φ || occ a ψ) in ho
... | true = cong₂ (λ s t → bin (por (val s) (val t)) s t) (reval-correct a v w h φ) (reval-correct a v w h ψ)
... | false = build-frozen a v w h (disj φ ψ) ho
reval-correct a v w h (imp φ ψ) with (occ a φ || occ a ψ) in ho
... | true = cong₂ (λ s t → bin (pimp (val s) (val t)) s t) (reval-correct a v w h φ) (reval-correct a v w h ψ)
... | false = build-frozen a v w h (imp φ ψ) ho
reval-correct a v w h (xor φ ψ) with (occ a φ || occ a ψ) in ho
... | true = cong₂ (λ s t → bin (pxor (val s) (val t)) s t) (reval-correct a v w h φ) (reval-correct a v w h ψ)
... | false = build-frozen a v w h (xor φ ψ) ho
reval-correct a v w h (xnor φ ψ) with (occ a φ || occ a ψ) in ho
... | true = cong₂ (λ s t → bin (pxnor (val s) (val t)) s t) (reval-correct a v w h φ) (reval-correct a v w h ψ)
... | false = build-frozen a v w h (xnor φ ψ) ho

reval-cost : (a : ℕ) (w : ℕ → V) (φ : Fm) (c : CT) → snd (reval a w φ c) ≡ touched a φ
reval-cost a w (atom n) c with eqb n a
... | true = refl
... | false = refl
reval-cost a w top c = refl
reval-cost a w bot c = refl
reval-cost a w (neg φ) c with occ a φ
... | true = cong suc (reval-cost a w φ (left c))
... | false = refl
reval-cost a w (conj φ ψ) c with (occ a φ || occ a ψ)
... | true = cong suc (cong₂ _+_ (reval-cost a w φ (left c)) (reval-cost a w ψ (right c)))
... | false = refl
reval-cost a w (disj φ ψ) c with (occ a φ || occ a ψ)
... | true = cong suc (cong₂ _+_ (reval-cost a w φ (left c)) (reval-cost a w ψ (right c)))
... | false = refl
reval-cost a w (imp φ ψ) c with (occ a φ || occ a ψ)
... | true = cong suc (cong₂ _+_ (reval-cost a w φ (left c)) (reval-cost a w ψ (right c)))
... | false = refl
reval-cost a w (xor φ ψ) c with (occ a φ || occ a ψ)
... | true = cong suc (cong₂ _+_ (reval-cost a w φ (left c)) (reval-cost a w ψ (right c)))
... | false = refl
reval-cost a w (xnor φ ψ) c with (occ a φ || occ a ψ)
... | true = cong suc (cong₂ _+_ (reval-cost a w φ (left c)) (reval-cost a w ψ (right c)))
... | false = refl

+-mono : {a b c d : ℕ} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono {b = b} {c = c} {d = d} z≤n h2 = ≤-trans h2 (≤-+-l b d)
+-mono (s≤s h1) h2 = s≤s (+-mono h1 h2)

touched-le-size : (a : ℕ) (φ : Fm) → touched a φ ≤ size φ
touched-le-size a (atom n) with eqb n a
... | true = ≤-refl
... | false = z≤n
touched-le-size a top = z≤n
touched-le-size a bot = z≤n
touched-le-size a (neg φ) with occ a φ
... | true = s≤s (touched-le-size a φ)
... | false = z≤n
touched-le-size a (conj φ ψ) with (occ a φ || occ a ψ)
... | true = s≤s (+-mono (touched-le-size a φ) (touched-le-size a ψ))
... | false = z≤n
touched-le-size a (disj φ ψ) with (occ a φ || occ a ψ)
... | true = s≤s (+-mono (touched-le-size a φ) (touched-le-size a ψ))
... | false = z≤n
touched-le-size a (imp φ ψ) with (occ a φ || occ a ψ)
... | true = s≤s (+-mono (touched-le-size a φ) (touched-le-size a ψ))
... | false = z≤n
touched-le-size a (xor φ ψ) with (occ a φ || occ a ψ)
... | true = s≤s (+-mono (touched-le-size a φ) (touched-le-size a ψ))
... | false = z≤n
touched-le-size a (xnor φ ψ) with (occ a φ || occ a ψ)
... | true = s≤s (+-mono (touched-le-size a φ) (touched-le-size a ψ))
... | false = z≤n

gate-after-change : (a : ℕ) (v w : ℕ → V) → ((n : ℕ) → ¬ (n ≡ a) → v n ≡ w n) → (φ : Fm) →
                    isT (val (fst (reval a w φ (build v φ)))) ≡ gate w φ
gate-after-change a v w h φ = trans (cong (λ t → isT (val t)) (reval-correct a v w h φ)) (cong isT (build-val w φ))
