-- ZTL.ZCeiling — EARNED is the ceiling of every verdict that gives no credit. Twin of ../ZTL/lean/ZCeiling.lean
-- (2026-12-13). A verdict J : (ℕ → V) → Fm → Bool is anything at all; two conditions on it:
--   NoCreditT J — J says true only when no cleaning of the dirty atoms makes φ false (no credit on a VALUE);
--   Blind J     — J sees an atom only through its mark: merging names with one mark changes nothing
--                 (no credit on IDENTITY: two occurrences of one unchecked atom are not assumed to agree).
-- earned-ceiling: such a J says true only of what is EARNED; refuted-ceiling dually; earned-attains: EARNED is
-- such a J; stable-takes-credit: IF STABLE is not blind (p ∨ ¬p vs p ∨ ¬q). Proof: every occurrence gets its own
-- name (ap, back); a blind J cannot see it; on the renamed formula a cleaning is a reading of the occurrences.
-- Blind is a premise (the reading of "the owner may change Z between two reads"), not a theorem.
module ZTL.ZCeiling where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead

-- Renaming atoms

rn : (ℕ → ℕ) → Fm → Fm
rn σ (atom n) = atom (σ n)
rn σ top = top
rn σ bot = bot
rn σ (neg φ) = neg (rn σ φ)
rn σ (conj φ ψ) = conj (rn σ φ) (rn σ ψ)
rn σ (disj φ ψ) = disj (rn σ φ) (rn σ ψ)
rn σ (imp φ ψ) = imp (rn σ φ) (rn σ ψ)
rn σ (xor φ ψ) = xor (rn σ φ) (rn σ ψ)
rn σ (xnor φ ψ) = xnor (rn σ φ) (rn σ ψ)

rd-rn : (v : ℕ → V) (σ : ℕ → ℕ) (φ : Fm) → rd v (rn σ φ) ≡ rd (λ n → v (σ n)) φ
rd-rn v σ (atom n) = refl
rd-rn v σ top = refl
rd-rn v σ bot = refl
rd-rn v σ (neg φ) rewrite rd-rn v σ φ = refl
rd-rn v σ (conj φ ψ) rewrite rd-rn v σ φ | rd-rn v σ ψ = refl
rd-rn v σ (disj φ ψ) rewrite rd-rn v σ φ | rd-rn v σ ψ = refl
rd-rn v σ (imp φ ψ) rewrite rd-rn v σ φ | rd-rn v σ ψ = refl
rd-rn v σ (xor φ ψ) rewrite rd-rn v σ φ | rd-rn v σ ψ = refl
rd-rn v σ (xnor φ ψ) rewrite rd-rn v σ φ | rd-rn v σ ψ = refl

clEval-rn : (c : ℕ → Bool) (σ : ℕ → ℕ) (φ : Fm) → clEval c (rn σ φ) ≡ clEval (λ n → c (σ n)) φ
clEval-rn c σ (atom n) = refl
clEval-rn c σ top = refl
clEval-rn c σ bot = refl
clEval-rn c σ (neg φ) rewrite clEval-rn c σ φ = refl
clEval-rn c σ (conj φ ψ) rewrite clEval-rn c σ φ | clEval-rn c σ ψ = refl
clEval-rn c σ (disj φ ψ) rewrite clEval-rn c σ φ | clEval-rn c σ ψ = refl
clEval-rn c σ (imp φ ψ) rewrite clEval-rn c σ φ | clEval-rn c σ ψ = refl
clEval-rn c σ (xor φ ψ) rewrite clEval-rn c σ φ | clEval-rn c σ ψ = refl
clEval-rn c σ (xnor φ ψ) rewrite clEval-rn c σ φ | clEval-rn c σ ψ = refl

clEval-congr : {c d : ℕ → Bool} → ((n : ℕ) → c n ≡ d n) → (φ : Fm) → clEval c φ ≡ clEval d φ
clEval-congr h (atom n) = h n
clEval-congr h top = refl
clEval-congr h bot = refl
clEval-congr h (neg φ) = cong not (clEval-congr h φ)
clEval-congr h (conj φ ψ) = cong₂ _&&_ (clEval-congr h φ) (clEval-congr h ψ)
clEval-congr h (disj φ ψ) = cong₂ _||_ (clEval-congr h φ) (clEval-congr h ψ)
clEval-congr h (imp φ ψ) = cong₂ (λ a b → not a || b) (clEval-congr h φ) (clEval-congr h ψ)
clEval-congr h (xor φ ψ) = cong₂ _!=B_ (clEval-congr h φ) (clEval-congr h ψ)
clEval-congr h (xnor φ ψ) = cong₂ _==B_ (clEval-congr h φ) (clEval-congr h ψ)

rn-congr : {σ τ : ℕ → ℕ} → ((n : ℕ) → σ n ≡ τ n) → (φ : Fm) → rn σ φ ≡ rn τ φ
rn-congr h (atom n) = cong atom (h n)
rn-congr h top = refl
rn-congr h bot = refl
rn-congr h (neg φ) = cong neg (rn-congr h φ)
rn-congr h (conj φ ψ) = cong₂ conj (rn-congr h φ) (rn-congr h ψ)
rn-congr h (disj φ ψ) = cong₂ disj (rn-congr h φ) (rn-congr h ψ)
rn-congr h (imp φ ψ) = cong₂ imp (rn-congr h φ) (rn-congr h ψ)
rn-congr h (xor φ ψ) = cong₂ xor (rn-congr h φ) (rn-congr h ψ)
rn-congr h (xnor φ ψ) = cong₂ xnor (rn-congr h φ) (rn-congr h ψ)

rn-rn : (σ τ : ℕ → ℕ) (φ : Fm) → rn σ (rn τ φ) ≡ rn (λ n → σ (τ n)) φ
rn-rn σ τ (atom n) = refl
rn-rn σ τ top = refl
rn-rn σ τ bot = refl
rn-rn σ τ (neg φ) = cong neg (rn-rn σ τ φ)
rn-rn σ τ (conj φ ψ) = cong₂ conj (rn-rn σ τ φ) (rn-rn σ τ ψ)
rn-rn σ τ (disj φ ψ) = cong₂ disj (rn-rn σ τ φ) (rn-rn σ τ ψ)
rn-rn σ τ (imp φ ψ) = cong₂ imp (rn-rn σ τ φ) (rn-rn σ τ ψ)
rn-rn σ τ (xor φ ψ) = cong₂ xor (rn-rn σ τ φ) (rn-rn σ τ ψ)
rn-rn σ τ (xnor φ ψ) = cong₂ xnor (rn-rn σ τ φ) (rn-rn σ τ ψ)

-- Two disjoint name spaces: even names for the left, odd for the right

dbl : ℕ → ℕ
dbl zero = zero
dbl (suc k) = suc (suc (dbl k))

dbl1 : ℕ → ℕ
dbl1 k = suc (dbl k)

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc k)) = suc (half k)

par : ℕ → Bool
par zero = false
par (suc zero) = true
par (suc (suc k)) = par k

half-dbl : (k : ℕ) → half (dbl k) ≡ k
half-dbl zero = refl
half-dbl (suc k) = cong suc (half-dbl k)

half-dbl1 : (k : ℕ) → half (dbl1 k) ≡ k
half-dbl1 zero = refl
half-dbl1 (suc k) = cong suc (half-dbl1 k)

par-dbl : (k : ℕ) → par (dbl k) ≡ false
par-dbl zero = refl
par-dbl (suc k) = par-dbl k

par-dbl1 : (k : ℕ) → par (dbl1 k) ≡ true
par-dbl1 zero = refl
par-dbl1 (suc k) = par-dbl1 k

sel : {A : Set} → Bool → A → A → A
sel true x y = y
sel false x y = x

mix : {A : Set} → (ℕ → A) → (ℕ → A) → ℕ → A
mix f g k = sel (par k) (f (half k)) (g (half k))

mix-l : {A : Set} (f g : ℕ → A) (k : ℕ) → mix f g (dbl k) ≡ f k
mix-l f g k rewrite par-dbl k | half-dbl k = refl

mix-r : {A : Set} (f g : ℕ → A) (k : ℕ) → mix f g (dbl1 k) ≡ g k
mix-r f g k rewrite par-dbl1 k | half-dbl1 k = refl

-- Every occurrence apart

ap : Fm → Fm
ap (atom n) = atom zero
ap top = top
ap bot = bot
ap (neg φ) = neg (ap φ)
ap (conj φ ψ) = conj (rn dbl (ap φ)) (rn dbl1 (ap ψ))
ap (disj φ ψ) = disj (rn dbl (ap φ)) (rn dbl1 (ap ψ))
ap (imp φ ψ) = imp (rn dbl (ap φ)) (rn dbl1 (ap ψ))
ap (xor φ ψ) = xor (rn dbl (ap φ)) (rn dbl1 (ap ψ))
ap (xnor φ ψ) = xnor (rn dbl (ap φ)) (rn dbl1 (ap ψ))

back : Fm → ℕ → ℕ
back (atom n) = λ _ → n
back top = λ _ → zero
back bot = λ _ → zero
back (neg φ) = back φ
back (conj φ ψ) = mix (back φ) (back ψ)
back (disj φ ψ) = mix (back φ) (back ψ)
back (imp φ ψ) = mix (back φ) (back ψ)
back (xor φ ψ) = mix (back φ) (back ψ)
back (xnor φ ψ) = mix (back φ) (back ψ)

back-l : (f g : ℕ → ℕ) (x y : Fm) → rn f x ≡ y → rn (mix f g) (rn dbl x) ≡ y
back-l f g x y ih = trans (rn-rn (mix f g) dbl x) (trans (rn-congr (mix-l f g) x) ih)

back-r : (f g : ℕ → ℕ) (x y : Fm) → rn g x ≡ y → rn (mix f g) (rn dbl1 x) ≡ y
back-r f g x y ih = trans (rn-rn (mix f g) dbl1 x) (trans (rn-congr (mix-r f g) x) ih)

rn-ap : (φ : Fm) → rn (back φ) (ap φ) ≡ φ
rn-ap (atom n) = refl
rn-ap top = refl
rn-ap bot = refl
rn-ap (neg φ) = cong neg (rn-ap φ)
rn-ap (conj φ ψ) = cong₂ conj (back-l (back φ) (back ψ) (ap φ) φ (rn-ap φ)) (back-r (back φ) (back ψ) (ap ψ) ψ (rn-ap ψ))
rn-ap (disj φ ψ) = cong₂ disj (back-l (back φ) (back ψ) (ap φ) φ (rn-ap φ)) (back-r (back φ) (back ψ) (ap ψ) ψ (rn-ap ψ))
rn-ap (imp φ ψ) = cong₂ imp (back-l (back φ) (back ψ) (ap φ) φ (rn-ap φ)) (back-r (back φ) (back ψ) (ap ψ) ψ (rn-ap ψ))
rn-ap (xor φ ψ) = cong₂ xor (back-l (back φ) (back ψ) (ap φ) φ (rn-ap φ)) (back-r (back φ) (back ψ) (ap ψ) ψ (rn-ap ψ))
rn-ap (xnor φ ψ) = cong₂ xnor (back-l (back φ) (back ψ) (ap φ) φ (rn-ap φ)) (back-r (back φ) (back ψ) (ap ψ) ψ (rn-ap ψ))

-- On the renamed formula, every reading is a cleaning

or-split : {x y : Bool} → (x || y) ≡ true → (x ≡ true) ⊎ (y ≡ true)
or-split {true} h = inl refl
or-split {false} h = inr h

and-split : {x y : Bool} → (x && y) ≡ true → (x ≡ true) × (y ≡ true)
and-split {true} h = refl , h
and-split {false} ()

not-t : {x : Bool} → not x ≡ true → x ≡ false
not-t {false} h = refl
not-t {true} ()

Reads : Pair → Pair → (Bool → Bool → Bool) → Bool → Set
Reads p q g b = Σ Bool (λ a → Σ Bool (λ e → (ok a p ≡ true) × ((ok e q ≡ true) × (g a e ≡ b))))

comb-ok : (g : Bool → Bool → Bool) (p q : Pair) (b : Bool) → ok b (comb g p q) ≡ true → Reads p q g b
comb-ok g p q true h with or-split {anyTF (λ c → ok true p && ok c q && g true c)} h
... | inl h1 with or-split {ok true p && ok true q && g true true} h1
...   | inl h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in true , true , x , y , z
...   | inr h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in true , false , x , y , z
comb-ok g p q true h | inr h1 with or-split {ok false p && ok true q && g false true} h1
...   | inl h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in false , true , x , y , z
...   | inr h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in false , false , x , y , z
comb-ok g p q false h with or-split {anyTF (λ c → ok true p && ok c q && not (g true c))} h
... | inl h1 with or-split {ok true p && ok true q && not (g true true)} h1
...   | inl h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in true , true , x , y , not-t z
...   | inr h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in true , false , x , y , not-t z
comb-ok g p q false h | inr h1 with or-split {ok false p && ok true q && not (g false true)} h1
...   | inl h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in false , true , x , y , not-t z
...   | inr h2 = let (x , yz) = and-split h2 ; (y , z) = and-split yz in false , false , x , y , not-t z

pickV : V → Bool
pickV T = true
pickV F = false
pickV Z = true

pick-ok : (x : V) → containsB (pickV x) (subs x) ≡ true
pick-ok T = refl
pick-ok F = refl
pick-ok Z = refl

atom-ok : (x : V) (b : Bool) → ok b (atomR x) ≡ true → containsB b (subs x) ≡ true
atom-ok T true _ = refl
atom-ok T false ()
atom-ok F true ()
atom-ok F false _ = refl
atom-ok Z true _ = refl
atom-ok Z false _ = refl

Real : (ℕ → V) → Fm → Bool → Set
Real v φ b = Σ (ℕ → Bool) (λ c → cleans (λ k → v (back φ k)) c × (clEval c (ap φ) ≡ b))

cl-at : (v : ℕ → V) (f g : ℕ → ℕ) (c1 c2 : ℕ → Bool) → cleans (λ k → v (f k)) c1 → cleans (λ k → v (g k)) c2 →
  (t : Bool) (h : ℕ) → containsB (sel t (c1 h) (c2 h)) (subs (v (sel t (f h) (g h)))) ≡ true
cl-at v f g c1 c2 h1 h2 true h = h2 h
cl-at v f g c1 c2 h1 h2 false h = h1 h

realize-bin : (v : ℕ → V) (g : Bool → Bool → Bool) (φ ψ : Fm) (b : Bool) →
  ((b : Bool) → ok b (rd v φ) ≡ true → Real v φ b) → ((b : Bool) → ok b (rd v ψ) ≡ true → Real v ψ b) →
  ok b (comb g (rd v φ) (rd v ψ)) ≡ true →
  Σ (ℕ → Bool) (λ c → cleans (λ k → v (mix (back φ) (back ψ) k)) c ×
    (g (clEval c (rn dbl (ap φ))) (clEval c (rn dbl1 (ap ψ))) ≡ b))
realize-bin v g φ ψ b ih1 ih2 h =
  let (a , e , ha , he , hg) = comb-ok g (rd v φ) (rd v ψ) b h
      (c1 , hc1 , hv1) = ih1 a ha
      (c2 , hc2 , hv2) = ih2 e he
  in mix c1 c2
   , (λ k → cl-at v (back φ) (back ψ) c1 c2 hc1 hc2 (par k) (half k))
   , trans (cong₂ g (trans (clEval-rn (mix c1 c2) dbl (ap φ)) (trans (clEval-congr (mix-l c1 c2) (ap φ)) hv1))
                    (trans (clEval-rn (mix c1 c2) dbl1 (ap ψ)) (trans (clEval-congr (mix-r c1 c2) (ap ψ)) hv2)))
           hg

top-b : (b : Bool) → ok b (true , false) ≡ true → true ≡ b
top-b true _ = refl
top-b false ()

bot-b : (b : Bool) → ok b (false , true) ≡ true → false ≡ b
bot-b true ()
bot-b false _ = refl

not-not : (b : Bool) → not (not b) ≡ b
not-not true = refl
not-not false = refl

realize : (v : ℕ → V) (φ : Fm) (b : Bool) → ok b (rd v φ) ≡ true → Real v φ b
realize v (atom n) b h = (λ _ → b) , (λ _ → atom-ok (v n) b h) , refl
realize v top b h = (λ k → pickV (v zero)) , (λ k → pick-ok (v zero)) , top-b b h
realize v bot b h = (λ k → pickV (v zero)) , (λ k → pick-ok (v zero)) , bot-b b h
realize v (neg φ) b h =
  let (c , hc , hv) = realize v φ (not b) (ok-neg b (snd (rd v φ) , fst (rd v φ)) h)
  in c , hc , trans (cong not hv) (not-not b)
realize v (conj φ ψ) b h = realize-bin v _&&_ φ ψ b (realize v φ) (realize v ψ) h
realize v (disj φ ψ) b h = realize-bin v _||_ φ ψ b (realize v φ) (realize v ψ) h
realize v (imp φ ψ) b h = realize-bin v (λ a c → not a || c) φ ψ b (realize v φ) (realize v ψ) h
realize v (xor φ ψ) b h = realize-bin v _!=B_ φ ψ b (realize v φ) (realize v ψ) h
realize v (xnor φ ψ) b h = realize-bin v _==B_ φ ψ b (realize v φ) (realize v ψ) h

-- The ceiling

Blind NoCreditT NoCreditF : ((ℕ → V) → Fm → Bool) → Set
Blind J = (v : ℕ → V) (σ : ℕ → ℕ) (ψ : Fm) → J v (rn σ ψ) ≡ J (λ n → v (σ n)) ψ
NoCreditT J = (v : ℕ → V) (φ : Fm) → J v φ ≡ true → stableT v φ
NoCreditF J = (v : ℕ → V) (φ : Fm) → J v φ ≡ true → stableF v φ

to-apart : {J : (ℕ → V) → Fm → Bool} → Blind J → {v : ℕ → V} {φ : Fm} → J v φ ≡ true →
  J (λ k → v (back φ k)) (ap φ) ≡ true
to-apart {J} hb {v} {φ} h = trans (sym (hb v (back φ) (ap φ))) (trans (cong (J v) (rn-ap φ)) h)

false-of : {b : Bool} → (b ≡ true → ⊥) → b ≡ false
false-of {true} f = ⊥-elim (f refl)
false-of {false} _ = refl

earned-ceiling : (J : (ℕ → V) → Fm → Bool) → Blind J → NoCreditT J →
  (v : ℕ → V) (φ : Fm) → J v φ ≡ true → earnedR v φ
earned-ceiling J hb hs v φ h = false-of (λ e →
  let (c , hc , hv) = realize v φ false e
  in true≢false (trans (sym (hs (λ k → v (back φ k)) (ap φ) (to-apart {J} hb {v} {φ} h) c hc)) hv))

refuted-ceiling : (J : (ℕ → V) → Fm → Bool) → Blind J → NoCreditF J →
  (v : ℕ → V) (φ : Fm) → J v φ ≡ true → refutedR v φ
refuted-ceiling J hb hs v φ h = false-of (λ e →
  let (c , hc , hv) = realize v φ true e
  in true≢false (trans (sym hv) (hs (λ k → v (back φ k)) (ap φ) (to-apart {J} hb {v} {φ} h) c hc)))

earnedJ : (ℕ → V) → Fm → Bool
earnedJ v φ = not (snd (rd v φ))

earned-attains : Blind earnedJ × NoCreditT earnedJ
earned-attains = (λ v σ ψ → cong (λ p → not (snd p)) (rd-rn v σ ψ))
               , (λ v φ h → earnedR-stable {v} {φ} (not-t h))

c01 : ℕ → Bool
c01 zero = false
c01 (suc _) = true

lem-em : (x : Bool) → (x || not x) ≡ true
lem-em true = refl
lem-em false = refl

stable-takes-credit :
  stableT (λ _ → Z) (disj (atom zero) (neg (atom zero))) ×
  ((stableT (λ _ → Z) (disj (atom zero) (neg (atom (suc zero)))) → ⊥) ×
   (rn (λ _ → zero) (disj (atom zero) (neg (atom (suc zero)))) ≡ disj (atom zero) (neg (atom zero))))
stable-takes-credit = (λ c _ → lem-em (c zero))
                    , (λ h → true≢false (sym (h c01 cl01)))
                    , refl
  where
  cl01 : cleans (λ _ → Z) c01
  cl01 zero = refl
  cl01 (suc _) = refl
