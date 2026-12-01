-- ZTL.ZComposition — NO PROMOTION WITHOUT A COMPOSITION WITNESS: grounds that hold each in their own context are not
-- promoted together into a settled (hereditary T) conclusion across an atom no act can verify; Hardy as a corollary.
-- Twin of ../ZTL/lean/ZComposition.lean (Logik2, 2026-11-28). Lean's file carries its own V (identified with
-- ZTL.Values: the same lift tables) and its own five-constructor formula language, kept here as CFm.
-- CHANGED DEFINITIONS (same behaviour): contested and setHoles by patterns on n (Lean: if n = k); the completion c of
-- the proof by a fill on the value (Lean: if m' n = Z).
module ZTL.ZComposition where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values using (V; T; F; Z; znot; zand; zor; zimp)

data CFm : Set where
  atom : ℕ → CFm
  neg : CFm → CFm
  conj disj imp : CFm → CFm → CFm

Marking : Set
Marking = ℕ → V

evalF : Marking → CFm → V
evalF m (atom n) = m n
evalF m (neg φ) = znot (evalF m φ)
evalF m (conj φ ψ) = zand (evalF m φ) (evalF m ψ)
evalF m (disj φ ψ) = zor (evalF m φ) (evalF m ψ)
evalF m (imp φ ψ) = zimp (evalF m φ) (evalF m ψ)

evalB : (ℕ → Bool) → CFm → Bool
evalB b (atom n) = b n
evalB b (neg φ) = not (evalB b φ)
evalB b (conj φ ψ) = evalB b φ && evalB b ψ
evalB b (disj φ ψ) = evalB b φ || evalB b ψ
evalB b (imp φ ψ) = not (evalB b φ) || evalB b ψ

Refines : Marking → Marking → Set
Refines m' m = (n : ℕ) → ¬ (m n ≡ Z) → m' n ≡ m n

Hereditary : CFm → Marking → Set
Hereditary φ m = (m' : Marking) → Refines m' m → evalF m' φ ≡ evalF m φ

Earned : CFm → Marking → Set
Earned φ m = (evalF m φ ≡ T) × Hereditary φ m

Reachable : (ℕ → Bool) → Marking → Marking → Set
Reachable R m m' = Refines m' m × ((n : ℕ) → R n ≡ false → m' n ≡ m n)

ofBool : Bool → V
ofBool true = T
ofBool false = F

toBool : V → Bool
toBool T = true
toBool F = false
toBool Z = true

TZ : ¬ (T ≡ Z)
TZ ()
FZ : ¬ (F ≡ Z)
FZ ()
FT : ¬ (F ≡ T)
FT ()

toBool-ofBool : (a : Bool) → toBool (ofBool a) ≡ a
toBool-ofBool true = refl
toBool-ofBool false = refl

ofBool-ne-Z : (a : Bool) → ¬ (ofBool a ≡ Z)
ofBool-ne-Z true = TZ
ofBool-ne-Z false = FZ

znot-ofBool : (a : Bool) → znot (ofBool a) ≡ ofBool (not a)
znot-ofBool true = refl
znot-ofBool false = refl

zand-ofBool : (a b : Bool) → zand (ofBool a) (ofBool b) ≡ ofBool (a && b)
zand-ofBool true true = refl
zand-ofBool true false = refl
zand-ofBool false true = refl
zand-ofBool false false = refl

zor-ofBool : (a b : Bool) → zor (ofBool a) (ofBool b) ≡ ofBool (a || b)
zor-ofBool true true = refl
zor-ofBool true false = refl
zor-ofBool false true = refl
zor-ofBool false false = refl

zimp-ofBool : (a b : Bool) → zimp (ofBool a) (ofBool b) ≡ ofBool (not a || b)
zimp-ofBool true true = refl
zimp-ofBool true false = refl
zimp-ofBool false true = refl
zimp-ofBool false false = refl

evalF-classical-of-noZ : (c : Marking) → ((n : ℕ) → ¬ (c n ≡ Z)) → (φ : CFm) → evalF c φ ≡ ofBool (evalB (λ n → toBool (c n)) φ)
evalF-classical-of-noZ c hc (atom n) with c n | hc n
... | T | _ = refl
... | F | _ = refl
... | Z | h = ⊥-elim (h refl)
evalF-classical-of-noZ c hc (neg φ) =
  trans (cong znot (evalF-classical-of-noZ c hc φ)) (znot-ofBool (evalB (λ n → toBool (c n)) φ))
evalF-classical-of-noZ c hc (conj φ ψ) =
  trans (cong₂ zand (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ))
        (zand-ofBool (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))
evalF-classical-of-noZ c hc (disj φ ψ) =
  trans (cong₂ zor (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ))
        (zor-ofBool (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))
evalF-classical-of-noZ c hc (imp φ ψ) =
  trans (cong₂ zimp (evalF-classical-of-noZ c hc φ) (evalF-classical-of-noZ c hc ψ))
        (zimp-ofBool (evalB (λ n → toBool (c n)) φ) (evalB (λ n → toBool (c n)) ψ))

evalB-congr : (f g : ℕ → Bool) → ((n : ℕ) → f n ≡ g n) → (φ : CFm) → evalB f φ ≡ evalB g φ
evalB-congr f g h (atom n) = h n
evalB-congr f g h (neg φ) = cong not (evalB-congr f g h φ)
evalB-congr f g h (conj φ ψ) = cong₂ _&&_ (evalB-congr f g h φ) (evalB-congr f g h ψ)
evalB-congr f g h (disj φ ψ) = cong₂ _||_ (evalB-congr f g h φ) (evalB-congr f g h ψ)
evalB-congr f g h (imp φ ψ) = cong₂ (λ x y → not x || y) (evalB-congr f g h φ) (evalB-congr f g h ψ)

NoWitness : (ℕ → Bool) → Marking → CFm → Set
NoWitness R m φ = (b : ℕ → Bool) → ((n : ℕ) → m n ≡ T → b n ≡ true) → ((n : ℕ) → m n ≡ F → b n ≡ false) →
  Σ (ℕ → Bool) (λ p → ((n : ℕ) → ¬ ((m n ≡ Z) × (R n ≡ false)) → p n ≡ b n) × (evalB p φ ≡ false))

-- the completion of the proof: a hole is filled with the witness's value, everything else is kept
fill : V → Bool → V
fill T q = T
fill F q = F
fill Z q = ofBool q

fill-keep : (x : V) (q : Bool) → ¬ (x ≡ Z) → fill x q ≡ x
fill-keep T q _ = refl
fill-keep F q _ = refl
fill-keep Z q h = ⊥-elim (h refl)

fill-noZ : (x : V) (q : Bool) → ¬ (fill x q ≡ Z)
fill-noZ T q = TZ
fill-noZ F q = FZ
fill-noZ Z q = ofBool-ne-Z q

fill-tb : (x : V) (q : Bool) → (¬ (x ≡ Z) → q ≡ toBool x) → toBool (fill x q) ≡ q
fill-tb T q h = sym (h TZ)
fill-tb F q h = sym (h FZ)
fill-tb Z q h = toBool-ofBool q

no-promotion-without-witness : (R : ℕ → Bool) (m : Marking) (φ : CFm) → NoWitness R m φ →
                               (m' : Marking) → Reachable R m m' → ¬ Earned φ m'
no-promotion-without-witness R m φ hnw m' hreach hearn with hnw (λ n → toBool (m' n)) agreeT agreeF
  where
  agreeT : (n : ℕ) → m n ≡ T → toBool (m' n) ≡ true
  agreeT n hn = trans (cong toBool (fst hreach n (λ e → TZ (trans (sym hn) e)))) (cong toBool hn)
  agreeF : (n : ℕ) → m n ≡ F → toBool (m' n) ≡ false
  agreeF n hn = trans (cong toBool (fst hreach n (λ e → FZ (trans (sym hn) e)))) (cong toBool hn)
... | p , hp , hfalse = FT (trans (sym hcF) (trans (snd hearn c hcref) (fst hearn)))
  where
  c : Marking
  c n = fill (m' n) (p n)
  hcref : Refines c m'
  hcref n hn = fill-keep (m' n) (p n) hn
  hnoZ : (n : ℕ) → ¬ (c n ≡ Z)
  hnoZ n = fill-noZ (m' n) (p n)
  hpt : (n : ℕ) → toBool (c n) ≡ p n
  hpt n = fill-tb (m' n) (p n) (λ hnz → hp n (λ hh → hnz (trans (snd hreach n (snd hh)) (fst hh))))
  hcF : evalF c φ ≡ F
  hcF = trans (evalF-classical-of-noZ c hnoZ φ) (cong ofBool (trans (evalB-congr (λ n → toBool (c n)) p hpt φ) hfalse))

allZ : Marking
allZ _ = Z

none : ℕ → Bool
none _ = false

lem : CFm
lem = disj (atom 0) (neg (atom 0))

or-not' : (a : Bool) → (a || not a) ≡ true
or-not' true = refl
or-not' false = refl

witness-not-sufficient : ((b : ℕ → Bool) → evalB b lem ≡ true) × ((m' : Marking) → Reachable none allZ m' → evalF m' lem ≡ F)
witness-not-sufficient = (λ b → or-not' (b 0)) , (λ m' hreach → cong (λ x → zor x (znot x)) (snd hreach 0 refl))

xa xb za zb : CFm
xa = atom 0
xb = atom 1
za = atom 2
zb = atom 3

hardyChain : CFm
hardyChain = conj xa (conj xb (conj (imp xa zb) (conj (imp xb za) (neg (conj za zb)))))

contested : Marking
contested zero = T
contested (suc zero) = T
contested (suc (suc _)) = Z

chainB : (x y u w : Bool) → x ≡ true → y ≡ true → (x && (y && ((not x || w) && ((not y || u) && not (u && w))))) ≡ false
chainB true true true true _ _ = refl
chainB true true true false _ _ = refl
chainB true true false true _ _ = refl
chainB true true false false _ _ = refl

hardy-no-witness : NoWitness none contested hardyChain
hardy-no-witness b hT _ = b , (λ _ _ → refl) , chainB (b 0) (b 1) (b 2) (b 3) (hT 0 refl) (hT 1 refl)

hardy-never-promoted : (m' : Marking) → Reachable none contested m' → ¬ Earned hardyChain m'
hardy-never-promoted = no-promotion-without-witness none contested hardyChain hardy-no-witness

FullyEarned : List CFm → Marking → Set
FullyEarned A m = (φ : CFm) → φ ∈ A → Earned φ m

economy : (R : ℕ → Bool) (m : Marking) (A B : List CFm) → FullyEarned A m → (ψ : CFm) → ψ ∈ B → NoWitness R m ψ →
          FullyEarned A m × ((m' : Marking) → Reachable R m m' → ¬ FullyEarned B m')
economy R m A B hA ψ hψ hnw = hA , (λ m' hr hB → no-promotion-without-witness R m ψ hnw m' hr (hB ψ hψ))

witnessed : List CFm
witnessed = xa ∷ xb ∷ []

witnessed-earned : FullyEarned witnessed contested
witnessed-earned _ here = refl , (λ m' h → h 0 TZ)
witnessed-earned _ (there here) = refl , (λ m' h → h 1 TZ)
witnessed-earned _ (there (there ()))

setHoles : (ℕ → Bool) → Bool → Bool → ℕ → Bool
setHoles b v2 v3 zero = b 0
setHoles b v2 v3 (suc zero) = b 1
setHoles b v2 v3 (suc (suc zero)) = v2
setHoles b v2 v3 (suc (suc (suc zero))) = v3
setHoles b v2 v3 (suc (suc (suc (suc k)))) = b (suc (suc (suc (suc k))))

setHoles-agrees : (b : ℕ → Bool) (v2 v3 : Bool) (n : ℕ) → ¬ ((contested n ≡ Z) × (none n ≡ false)) → setHoles b v2 v3 n ≡ b n
setHoles-agrees b v2 v3 zero _ = refl
setHoles-agrees b v2 v3 (suc zero) _ = refl
setHoles-agrees b v2 v3 (suc (suc zero)) hn = ⊥-elim (hn (refl , refl))
setHoles-agrees b v2 v3 (suc (suc (suc zero))) hn = ⊥-elim (hn (refl , refl))
setHoles-agrees b v2 v3 (suc (suc (suc (suc k)))) _ = refl

setHoles-0 : (b : ℕ → Bool) (v2 v3 : Bool) → setHoles b v2 v3 0 ≡ b 0
setHoles-0 b v2 v3 = refl
setHoles-1 : (b : ℕ → Bool) (v2 v3 : Bool) → setHoles b v2 v3 1 ≡ b 1
setHoles-1 b v2 v3 = refl
setHoles-2 : (b : ℕ → Bool) (v2 v3 : Bool) → setHoles b v2 v3 2 ≡ v2
setHoles-2 b v2 v3 = refl
setHoles-3 : (b : ℕ → Bool) (v2 v3 : Bool) → setHoles b v2 v3 3 ≡ v3
setHoles-3 b v2 v3 = refl

holeNoWitness : (φ : CFm) (v2 v3 : Bool) → ((b : ℕ → Bool) → b 0 ≡ true → b 1 ≡ true → evalB (setHoles b v2 v3) φ ≡ false) →
                NoWitness none contested φ
holeNoWitness φ v2 v3 hf b hT _ = setHoles b v2 v3 , setHoles-agrees b v2 v3 , hf b (hT 0 refl) (hT 1 refl)

impf : (x : Bool) → x ≡ true → (not x || false) ≡ false
impf true _ = refl

counterfactual-claims-no-witness :
  NoWitness none contested za × NoWitness none contested zb × NoWitness none contested (neg za) ×
  NoWitness none contested (neg zb) × NoWitness none contested (imp xa zb) × NoWitness none contested (imp xb za) ×
  NoWitness none contested (neg (conj za zb))
counterfactual-claims-no-witness =
  holeNoWitness za false false (λ b _ _ → refl) ,
  holeNoWitness zb false false (λ b _ _ → refl) ,
  holeNoWitness (neg za) true true (λ b _ _ → refl) ,
  holeNoWitness (neg zb) true true (λ b _ _ → refl) ,
  holeNoWitness (imp xa zb) false false (λ b h0 _ → impf (b 0) h0) ,
  holeNoWitness (imp xb za) false false (λ b _ h1 → impf (b 1) h1) ,
  holeNoWitness (neg (conj za zb)) true true (λ b _ _ → refl)

hardy-economy : (B : List CFm) →
  (za ∈ B) ⊎ ((zb ∈ B) ⊎ ((neg za ∈ B) ⊎ ((neg zb ∈ B) ⊎ ((imp xa zb ∈ B) ⊎ ((imp xb za ∈ B) ⊎ (neg (conj za zb) ∈ B)))))) →
  FullyEarned witnessed contested × ((m' : Marking) → Reachable none contested m' → ¬ FullyEarned B m')
hardy-economy B hB = witnessed-earned , go hB
  where
  cf = counterfactual-claims-no-witness
  kill : (ψ : CFm) → ψ ∈ B → NoWitness none contested ψ → (m' : Marking) → Reachable none contested m' → ¬ FullyEarned B m'
  kill ψ h n = snd (economy none contested witnessed B witnessed-earned ψ h n)
  go : (za ∈ B) ⊎ ((zb ∈ B) ⊎ ((neg za ∈ B) ⊎ ((neg zb ∈ B) ⊎ ((imp xa zb ∈ B) ⊎ ((imp xb za ∈ B) ⊎ (neg (conj za zb) ∈ B)))))) →
       (m' : Marking) → Reachable none contested m' → ¬ FullyEarned B m'
  go (inl h) = kill za h (fst cf)
  go (inr (inl h)) = kill zb h (fst (snd cf))
  go (inr (inr (inl h))) = kill (neg za) h (fst (snd (snd cf)))
  go (inr (inr (inr (inl h)))) = kill (neg zb) h (fst (snd (snd (snd cf))))
  go (inr (inr (inr (inr (inl h))))) = kill (imp xa zb) h (fst (snd (snd (snd (snd cf)))))
  go (inr (inr (inr (inr (inr (inl h)))))) = kill (imp xb za) h (fst (snd (snd (snd (snd (snd cf))))))
  go (inr (inr (inr (inr (inr (inr h)))))) = kill (neg (conj za zb)) h (snd (snd (snd (snd (snd (snd cf))))))
