-- ZTL.ZStipulate — the passport's stipulation theorem. Twin of ../ZTL/lean/ZStipulate.lean (2026-11-27).
-- --safe --without-K, no postulates.
--
-- A stipulation σ replaces the definition of name i by the constant σ i (top / bot) where σ i = just b. If a phase list
-- M above lfp d holds the stipulated values in the stipulated names' OWN definitions (evalS M (d i) = ph b), then
--   (a) nothing grounded is disturbed: lfp d ≤ lfp (stip d σ);
--   (b) the component is grounded at the model: lfp (stip d σ) i = ph b.
module ZTL.ZStipulate where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; subst)
open import Prelude.List
open import ZTL.Formula
open import ZTL.ZRead using (clEval)
open import ZTL.ZGround

ph : Bool → Ph
ph true = t
ph false = f

getF : Sys → ℕ → Fm
getF [] _ = top
getF (φ ∷ _) zero = φ
getF (_ ∷ d) (suc k) = getF d k

getO : List (Maybe Bool) → ℕ → Maybe Bool
getO [] _ = nothing
getO (x ∷ _) zero = x
getO (_ ∷ σ) (suc k) = getO σ k

constF : Bool → Fm
constF true = top
constF false = bot

stip : Sys → List (Maybe Bool) → Sys
stip [] _ = []
stip (φ ∷ d) [] = φ ∷ stip d []
stip (φ ∷ d) (nothing ∷ σ) = φ ∷ stip d σ
stip (_ ∷ d) (just b ∷ σ) = constF b ∷ stip d σ

stip-length : (d : Sys) (σ : List (Maybe Bool)) → length (stip d σ) ≡ length d
stip-length [] _ = refl
stip-length (_ ∷ d) [] = cong suc (stip-length d [])
stip-length (_ ∷ d) (nothing ∷ σ) = cong suc (stip-length d σ)
stip-length (_ ∷ d) (just _ ∷ σ) = cong suc (stip-length d σ)

getF-stip-none : (d : Sys) (σ : List (Maybe Bool)) (i : ℕ) → getO σ i ≡ nothing → getF (stip d σ) i ≡ getF d i
getF-stip-none [] _ _ _ = refl
getF-stip-none (_ ∷ d) [] zero _ = refl
getF-stip-none (_ ∷ d) [] (suc i) h = getF-stip-none d [] i h
getF-stip-none (_ ∷ d) (nothing ∷ σ) zero _ = refl
getF-stip-none (_ ∷ d) (nothing ∷ σ) (suc i) h = getF-stip-none d σ i h
getF-stip-none (_ ∷ d) (just _ ∷ σ) zero ()
getF-stip-none (_ ∷ d) (just _ ∷ σ) (suc i) h = getF-stip-none d σ i h

data _<ℕ_ : ℕ → ℕ → Set where
  lt-z : {k : ℕ} → zero <ℕ suc k
  lt-s : {a b : ℕ} → a <ℕ b → suc a <ℕ suc b

getF-stip-some : (d : Sys) (σ : List (Maybe Bool)) (i : ℕ) (b : Bool) → getO σ i ≡ just b → i <ℕ length d →
  getF (stip d σ) i ≡ constF b
getF-stip-some [] _ _ _ _ ()
getF-stip-some (_ ∷ d) [] zero _ () _
getF-stip-some (_ ∷ d) [] (suc i) b h (lt-s hl) = getF-stip-some d [] i b h hl
getF-stip-some (_ ∷ d) (nothing ∷ σ) zero _ () _
getF-stip-some (_ ∷ d) (nothing ∷ σ) (suc i) b h (lt-s hl) = getF-stip-some d σ i b h hl
getF-stip-some (_ ∷ d) (just c ∷ σ) zero b h _ = cong constF (just-inj h)
getF-stip-some (_ ∷ d) (just _ ∷ σ) (suc i) b h (lt-s hl) = getF-stip-some d σ i b h hl

getP-jumpS : (d : Sys) (v : PVal) (i : ℕ) → i <ℕ length d → getP (jumpS d v) i ≡ evalS v (getF d i)
getP-jumpS [] _ _ ()
getP-jumpS (_ ∷ _) _ zero _ = refl
getP-jumpS (_ ∷ d) v (suc i) (lt-s hl) = getP-jumpS d v i hl

-- i < k or k ≤ i
lt-or-ge : (i k : ℕ) → (i <ℕ k) ⊎ (k ≤ i)
lt-or-ge i zero = inr z≤n
lt-or-ge zero (suc k) = inl lt-z
lt-or-ge (suc i) (suc k) with lt-or-ge i k
... | inl a = inl (lt-s a)
... | inr b = inr (s≤s b)

getP-ge : (v : PVal) (i : ℕ) → length v ≤ i → getP v i ≡ n
getP-ge [] _ _ = refl
getP-ge (_ ∷ v) (suc i) (s≤s h) = getP-ge v i h

pvLeq-of-getP : (v w : PVal) → length v ≡ length w → ((i : ℕ) → phLeq (getP v i) (getP w i) ≡ true) → pvLeq v w ≡ true
pvLeq-of-getP [] [] _ _ = refl
pvLeq-of-getP [] (_ ∷ _) () _
pvLeq-of-getP (_ ∷ _) [] () _
pvLeq-of-getP (a ∷ v) (b ∷ w) hl h = and-mk (h zero) (pvLeq-of-getP v w (suc-inj hl) (λ i → h (suc i)))

phLeq-trans : (a b c : Ph) → phLeq a b ≡ true → phLeq b c ≡ true → phLeq a c ≡ true
phLeq-trans t t t _ _ = refl
phLeq-trans f f f _ _ = refl
phLeq-trans n _ c _ _ = leqN c
phLeq-trans t t n _ ()
phLeq-trans t t f _ ()
phLeq-trans t f _ () _
phLeq-trans t n _ () _
phLeq-trans f t _ () _
phLeq-trans f n _ () _
phLeq-trans f f t _ ()
phLeq-trans f f n _ ()

pvLeq-trans : (u v w : PVal) → pvLeq u v ≡ true → pvLeq v w ≡ true → pvLeq u w ≡ true
pvLeq-trans [] [] [] _ _ = refl
pvLeq-trans (a ∷ u) (b ∷ v) (c ∷ w) h1 h2 with &&-split' {phLeq a b} h1 | &&-split' {phLeq b c} h2
  where
  &&-split' : {x y : Bool} → (x && y) ≡ true → (x ≡ true) × (y ≡ true)
  &&-split' {true} {true} _ = refl , refl
  &&-split' {true} {false} ()
  &&-split' {false} ()
... | (p1 , q1) | (p2 , q2) = and-mk (phLeq-trans a b c p1 p2) (pvLeq-trans u v w q1 q2)
pvLeq-trans [] [] (_ ∷ _) _ ()
pvLeq-trans [] (_ ∷ _) _ () _
pvLeq-trans (_ ∷ _) [] _ () _
pvLeq-trans (_ ∷ _) (_ ∷ _) [] _ ()

allL-const : (cs : List (List Bool)) (p : List Bool → Bool) → ((c : List Bool) → p c ≡ true) → allL cs p ≡ true
allL-const [] _ _ = refl
allL-const (c ∷ cs) p h = and-mk (h c) (allL-const cs p h)

evalS-const : (v : PVal) (b : Bool) → evalS v (constF b) ≡ ph b
evalS-const v true rewrite allL-const (comps (pad v (suc (maxAtom top)))) (PT top) (λ _ → refl) = refl
evalS-const v false with allL (comps (pad v (suc (maxAtom bot)))) (PT bot) in hT
... | true = ⊥-elim (true≢false (sym (allL-first (pad v (suc (maxAtom bot))) (PT bot) hT)))
... | false rewrite allL-const (comps (pad v (suc (maxAtom bot)))) (PF bot) (λ _ → refl) = refl

iter-le-lfp : (d : Sys) (k : ℕ) → pvLeq (iter d k) (lfp d) ≡ true
iter-le-lfp d zero = bot-leq (iter-length d (suc (length d)))
iter-le-lfp d (suc k) = subst (λ w → pvLeq (jumpS d (iter d k)) w ≡ true) (kt-fixed d)
                          (jumpS-mono d {iter d k} {lfp d} (iter-le-lfp d k))

-- THE STIPULATION THEOREM
stipulation : (d : Sys) (σ : List (Maybe Bool)) (M : PVal) → pvLeq (lfp d) M ≡ true →
  ((i : ℕ) (b : Bool) → getO σ i ≡ just b → i <ℕ length d → evalS M (getF d i) ≡ ph b) →
  (pvLeq (lfp d) (lfp (stip d σ)) ≡ true) ×
  ((i : ℕ) (b : Bool) → getO σ i ≡ just b → i <ℕ length d → getP (lfp (stip d σ)) i ≡ ph b)
stipulation d σ M hle hmodel = partA , partB
  where
  hlen : length (stip d σ) ≡ length d
  hlen = stip-length d σ
  step : (k : ℕ) → pvLeq (iter d k) (iter (stip d σ) k) ≡ true
  step zero rewrite hlen = pvLeq-refl (botV (length d))
  step (suc k) = pvLeq-of-getP _ _ (trans (jumpS-length d (iter d k)) (trans (sym hlen) (sym (jumpS-length (stip d σ) (iter (stip d σ) k))))) coord
    where
    coord : (i : ℕ) → phLeq (getP (jumpS d (iter d k)) i) (getP (jumpS (stip d σ) (iter (stip d σ) k)) i) ≡ true
    coord i with lt-or-ge i (length d)
    ... | inr hge rewrite getP-ge (jumpS d (iter d k)) i (subst (λ x → x ≤ i) (sym (jumpS-length d (iter d k))) hge)
                        | getP-ge (jumpS (stip d σ) (iter (stip d σ) k)) i
                            (subst (λ x → x ≤ i) (sym (trans (jumpS-length (stip d σ) (iter (stip d σ) k)) hlen)) hge) = refl
    ... | inl hlt rewrite getP-jumpS d (iter d k) i hlt
                        | getP-jumpS (stip d σ) (iter (stip d σ) k) i (subst (λ x → i <ℕ x) (sym hlen) hlt)
                        with getO σ i in hs
    ...   | nothing rewrite getF-stip-none d σ i hs = evalS-mono {iter d k} {iter (stip d σ) k} (step k) (getF d i)
    ...   | just b rewrite getF-stip-some d σ i b hs hlt | evalS-const (iter (stip d σ) k) b
                         | sym (hmodel i b hs hlt) =
              evalS-mono {iter d k} {M} (pvLeq-trans (iter d k) (lfp d) M (iter-le-lfp d k) hle) (getF d i)
  partA : pvLeq (lfp d) (lfp (stip d σ)) ≡ true
  partA = subst (λ x → pvLeq (lfp d) (iter (stip d σ) (suc x)) ≡ true) (sym hlen) (step (suc (length d)))
  partB : (i : ℕ) (b : Bool) → getO σ i ≡ just b → i <ℕ length d → getP (lfp (stip d σ)) i ≡ ph b
  partB i b hs hlt = trans (cong (λ w → getP w i) (sym (kt-fixed (stip d σ))))
                       (trans (getP-jumpS (stip d σ) (lfp (stip d σ)) i (subst (λ x → i <ℕ x) (sym hlen) hlt))
                         (trans (cong (evalS (lfp (stip d σ))) (getF-stip-some d σ i b hs hlt))
                           (evalS-const (lfp (stip d σ)) b)))
