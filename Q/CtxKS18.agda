-- Q.CtxKS18 — the 18-vector instance of Q.Ctx (twin of QZCtx.ks18_*). Logik2, 2026-11-28. Written with AI.
module Q.CtxKS18 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import ZTL.Values
open import ZTL.ZRead using (stableF; refutedR)
import Q.Ctx
open Q.Ctx using (allOne; ctx)

ks18 : List (List ℕ)
ks18 = ((0 ∷ 1 ∷ 15 ∷ 8 ∷ []) ∷ (0 ∷ 5 ∷ 13 ∷ 10 ∷ []) ∷ (9 ∷ 7 ∷ 15 ∷ 2 ∷ []) ∷ (9 ∷ 17 ∷ 10 ∷ 4 ∷ []) ∷ (1 ∷ 5 ∷ 12 ∷ 11 ∷ []) ∷ (7 ∷ 17 ∷ 11 ∷ 3 ∷ []) ∷ (14 ∷ 16 ∷ 8 ∷ 2 ∷ []) ∷ (14 ∷ 6 ∷ 13 ∷ 4 ∷ []) ∷ (16 ∷ 6 ∷ 12 ∷ 3 ∷ []) ∷ [])

nthB : List Bool → ℕ → Bool
nthB [] _ = false
nthB (b ∷ _) zero = b
nthB (_ ∷ l) (suc n) = nthB l n

fromBits : List Bool → ℕ → Bool
fromBits l n = nthB l n

go : ℕ → List Bool → Bool
go zero acc = not (allOne (fromBits acc) ks18)
go (suc k) acc = go k (acc ++ (true ∷ [])) && go k (acc ++ (false ∷ []))

app-nil : (l : List Bool) → (l ++ []) ≡ l
app-nil [] = refl
app-nil (a ∷ l) = cong (a ∷_) (app-nil l)

app-assoc : (a b c : List Bool) → ((a ++ b) ++ c) ≡ (a ++ (b ++ c))
app-assoc [] b c = refl
app-assoc (x ∷ a) b c = cong (x ∷_) (app-assoc a b c)

and-l : (x y : Bool) → (x && y) ≡ true → x ≡ true
and-l true _ h = refl
and-l false _ ()

and-r : (x y : Bool) → (x && y) ≡ true → y ≡ true
and-r true _ h = h
and-r false _ ()

not-t : (x : Bool) → not x ≡ true → x ≡ false
not-t false _ = refl
not-t true ()

go-step : (k : ℕ) (acc : List Bool) → go (suc k) acc ≡ true → (b : Bool) → go k (acc ++ (b ∷ [])) ≡ true
go-step k acc h true = and-l (go k (acc ++ (true ∷ []))) (go k (acc ++ (false ∷ []))) h
go-step k acc h false = and-r (go k (acc ++ (true ∷ []))) (go k (acc ++ (false ∷ []))) h

go-sound : (k : ℕ) (acc : List Bool) → go k acc ≡ true → (l : List Bool) → length l ≡ k →
  allOne (fromBits (acc ++ l)) ks18 ≡ false
go-sound zero acc h [] _ = subst (λ m → allOne (fromBits m) ks18 ≡ false) (sym (app-nil acc)) (not-t _ h)
go-sound zero acc h (_ ∷ _) ()
go-sound (suc k) acc h [] ()
go-sound (suc k) acc h (b ∷ l) e = subst (λ m → allOne (fromBits m) ks18 ≡ false) (app-assoc acc (b ∷ []) l)
  (go-sound k (acc ++ (b ∷ [])) (go-step k acc h b) l (suc-inj e))

-- THE ENUMERATION: all 2^18 assignments of the 18 rays
go18 : go 18 [] ≡ true
go18 = refl

-- THE 18 RAYS ARE KOCHEN–SPECKER UNCOLOURABLE
ks18-uncolourable : (c : ℕ → Bool) → allOne c ks18 ≡ false
ks18-uncolourable c = go-sound 18 [] go18
  (c 0 ∷ c 1 ∷ c 2 ∷ c 3 ∷ c 4 ∷ c 5 ∷ c 6 ∷ c 7 ∷ c 8 ∷ c 9 ∷ c 10 ∷ c 11 ∷ c 12 ∷ c 13 ∷ c 14 ∷ c 15 ∷ c 16 ∷ c 17 ∷ []) refl

-- THE KERNEL'S READING OF THE KOCHEN–SPECKER THEOREM: REFUTED IF STABLE, and not REFUTED
-- (v is passed explicitly: inferred from hv it comes out as λ z → v z, and the mismatch made Agda normalise rd over the
-- whole formula, where comb duplicates subterms — MEASURED > 900 s; explicit {v}: seconds)
ks18-refuted-if-stable : {v : ℕ → V} (hv : (n : ℕ) → v n ≡ Z) → stableF v (ctx ks18) × ¬ refutedR v (ctx ks18)
ks18-refuted-if-stable {v} hv = from (Q.Ctx.Dirty.stableF-ctx-iff {v} hv ks18) ks18-uncolourable ,
  Q.Ctx.Dirty.ctx-not-refuted {v} hv ks18
    ((λ ()) , (λ ()) , (λ ()) , (λ ()) , (λ ()) , (λ ()) , (λ ()) , (λ ()) , (λ ()) , tt)
