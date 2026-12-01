-- ZTL.ZLegion — grounds with an expiry, and agents merged: an expired or a never-checked link is never promoted, and
-- facts earned locally by different agents do not compose into a global conclusion across an unchecked link.
-- Twin of ../ZTL/lean/ZLegion.lean (Logik2, 2026-11-28). Nat.beq is eqb; t < expiry is a Boolean ltB (ZTL.ZBackward);
-- Option is Maybe. CHANGED DEFINITIONS (same behaviour): gX, agentA, agentB and the witness of joined-no-witness by
-- patterns on n (Lean: if n = k); the completion k of earned-congr is read through two Boolean helpers.
module ZTL.ZLegion where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values using (V; T; F; Z; znot; zand; zor; zimp)
open import ZTL.ContextClosure using (eqb; eqb-refl)
open import ZTL.ZBackward using (ltB)
open import ZTL.ZComposition using (CFm; atom; neg; conj; disj; imp; Marking; evalF; evalB; Refines; Hereditary; Earned;
  Reachable; NoWitness; no-promotion-without-witness)

occ : ℕ → CFm → Bool
occ a (atom n) = eqb n a
occ a (neg φ) = occ a φ
occ a (conj φ ψ) = occ a φ || occ a ψ
occ a (disj φ ψ) = occ a φ || occ a ψ
occ a (imp φ ψ) = occ a φ || occ a ψ

beq-self : (n : ℕ) → eqb n n ≡ true
beq-self = eqb-refl

or-true-left : {x : Bool} (y : Bool) → x ≡ true → (x || y) ≡ true
or-true-left y refl = refl

or-true-right : (x : Bool) {y : Bool} → y ≡ true → (x || y) ≡ true
or-true-right true _ = refl
or-true-right false h = h

evalF-congr : (m m' : Marking) (φ : CFm) → ((n : ℕ) → occ n φ ≡ true → m n ≡ m' n) → evalF m φ ≡ evalF m' φ
evalF-congr m m' (atom n) h = h n (beq-self n)
evalF-congr m m' (neg φ) h = cong znot (evalF-congr m m' φ h)
evalF-congr m m' (conj φ ψ) h = cong₂ zand (evalF-congr m m' φ (λ n hn → h n (or-true-left (occ n ψ) hn)))
                                            (evalF-congr m m' ψ (λ n hn → h n (or-true-right (occ n φ) hn)))
evalF-congr m m' (disj φ ψ) h = cong₂ zor (evalF-congr m m' φ (λ n hn → h n (or-true-left (occ n ψ) hn)))
                                           (evalF-congr m m' ψ (λ n hn → h n (or-true-right (occ n φ) hn)))
evalF-congr m m' (imp φ ψ) h = cong₂ zimp (evalF-congr m m' φ (λ n hn → h n (or-true-left (occ n ψ) hn)))
                                           (evalF-congr m m' ψ (λ n hn → h n (or-true-right (occ n φ) hn)))

earned-congr : (φ : CFm) (m m' : Marking) → ((n : ℕ) → occ n φ ≡ true → m' n ≡ m n) → Earned φ m → Earned φ m'
earned-congr φ m m' hag he = trans (evalF-congr m' m φ hag) (fst he) , her
  where
  her : Hereditary φ m'
  her m'' href = trans (evalF-congr m'' k φ hk-ag) (trans (snd he k hk-ref) (sym (evalF-congr m' m φ hag)))
    where
    k : Marking
    k n = if occ n φ then m'' n else m n
    keep : (n : ℕ) → ¬ (m n ≡ Z) → (o : Bool) → (o ≡ true → m' n ≡ m n) → (if o then m'' n else m n) ≡ m n
    keep n hn true hg = trans (href n (λ e → hn (trans (sym (hg refl)) e))) (hg refl)
    keep n hn false _ = refl
    hk-ref : Refines k m
    hk-ref n hn = keep n hn (occ n φ) (hag n)
    pick : (n : ℕ) (o : Bool) → o ≡ true → m'' n ≡ (if o then m'' n else m n)
    pick n true _ = refl
    pick n false ()
    hk-ag : (n : ℕ) → occ n φ ≡ true → m'' n ≡ k n
    hk-ag n ho = pick n (occ n φ) ho

record Ground : Set where
  field
    val : V
    expiry : ℕ

markAt : (ℕ → Maybe Ground) → ℕ → Marking
markAt g t n with g n
... | nothing = Z
... | just r = if ltB t (Ground.expiry r) then Ground.val r else Z

expired-link-never-promoted : (g : ℕ → Maybe Ground) (t : ℕ) (R : ℕ → Bool) (φ : CFm) → NoWitness R (markAt g t) φ →
                              (m' : Marking) → Reachable R (markAt g t) m' → ¬ Earned φ m'
expired-link-never-promoted g t R φ hnw = no-promotion-without-witness R (markAt g t) φ hnw

gX : ℕ → Maybe Ground
gX zero = just (record { val = T ; expiry = 1 })
gX (suc _) = nothing

TZ : ¬ (T ≡ Z)
TZ ()
ZT : ¬ (Z ≡ T)
ZT ()

earned-not-persistent : Earned (atom 0) (markAt gX 0) × ¬ Earned (atom 0) (markAt gX 1)
earned-not-persistent = (refl , (λ m' h → h 0 TZ)) , (λ he → ZT (fst he))

earned-persists-if-no-expiry : (g : ℕ → Maybe Ground) (t t' : ℕ) (φ : CFm) →
  ((n : ℕ) → occ n φ ≡ true → markAt g t' n ≡ markAt g t n) → Earned φ (markAt g t) → Earned φ (markAt g t')
earned-persists-if-no-expiry g t t' φ hsame he = earned-congr φ (markAt g t) (markAt g t') hsame he

comb : V → V → V
comb Z b = b
comb T Z = T
comb T T = T
comb T F = Z
comb F Z = F
comb F F = F
comb F T = Z

merge : List Marking → Marking
merge [] _ = Z
merge (m ∷ ms) n = comb (m n) (merge ms n)

comb-ZZ : comb Z Z ≡ Z
comb-ZZ = refl

merge-invents-nothing : (ms : List Marking) (n : ℕ) → ((m : Marking) → m ∈ ms → m n ≡ Z) → merge ms n ≡ Z
merge-invents-nothing [] n _ = refl
merge-invents-nothing (m ∷ ms) n h =
  cong₂ comb (h m here) (merge-invents-nothing ms n (λ m' hm' → h m' (there hm')))

distributed-no-promotion : (ms : List Marking) (R : ℕ → Bool) (φ : CFm) → NoWitness R (merge ms) φ →
                           (m' : Marking) → Reachable R (merge ms) m' → ¬ Earned φ m'
distributed-no-promotion ms R φ hnw = no-promotion-without-witness R (merge ms) φ hnw

agentA agentB : Marking
agentA zero = T
agentA (suc _) = Z
agentB zero = Z
agentB (suc zero) = T
agentB (suc (suc _)) = Z

noRecheck : ℕ → Bool
noRecheck _ = false

joined : CFm
joined = conj (atom 0) (conj (atom 1) (atom 2))

local-earned : Earned (atom 0) agentA × Earned (atom 1) agentB
local-earned = (refl , (λ m' h → h 0 TZ)) , (refl , (λ m' h → h 1 TZ))

merged-link-unchecked : merge (agentA ∷ agentB ∷ []) 2 ≡ Z
merged-link-unchecked = refl

and3f : (x y : Bool) → (x && (y && false)) ≡ false
and3f true true = refl
and3f true false = refl
and3f false y = refl

joined-no-witness : NoWitness noRecheck (merge (agentA ∷ agentB ∷ [])) joined
joined-no-witness b _ _ = p , agree , and3f (b 0) (b 1)
  where
  p : ℕ → Bool
  p zero = b 0
  p (suc zero) = b 1
  p (suc (suc zero)) = false
  p (suc (suc (suc k))) = b (suc (suc (suc k)))
  agree : (n : ℕ) → ¬ ((merge (agentA ∷ agentB ∷ []) n ≡ Z) × (noRecheck n ≡ false)) → p n ≡ b n
  agree zero _ = refl
  agree (suc zero) _ = refl
  agree (suc (suc zero)) hn = ⊥-elim (hn (refl , refl))
  agree (suc (suc (suc k))) _ = refl

local-facts-global-link : (Earned (atom 0) agentA × Earned (atom 1) agentB) ×
  ((m' : Marking) → Reachable noRecheck (merge (agentA ∷ agentB ∷ [])) m' → ¬ Earned joined m')
local-facts-global-link = local-earned , distributed-no-promotion (agentA ∷ agentB ∷ []) noRecheck joined joined-no-witness
