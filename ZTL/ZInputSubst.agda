-- ZTL.ZInputSubst — substituting INPUTS never revokes grounding (zfl.cyclic_stable). Twin of
-- ../ZTL/lean/ZInputSubst.lean (2026-11-27). --safe --without-K, no postulates.
--
-- For a system d (own names 0 … |d|−1) and a substitution τ that keeps every own name, lfp d ≤ lfp (map (substF τ) d):
-- what the per-occurrence reading grounds, identification (copies sent back to one input) and every completion
-- (an input sent to top / bot) ground the same way. Key lemma: one stable step (evalS-subst-mono).
module ZTL.ZInputSubst where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; subst; +-zero; +-suc)
open import Prelude.List
open import ZTL.Formula
open import ZTL.ZRead using (clEval)
open import ZTL.ZGround
open import ZTL.ZBackward using (∈-map; ∈-++ˡ; ∈-++ʳ; &&-split)
open import ZTL.ZDiagnose using (∈-map⁻; ∈-++⁻)
open import ZTL.ZStipulate using (_<ℕ_; lt-z; lt-s; lt-or-ge; getP-ge; pvLeq-of-getP; phLeq-trans; getF; getP-jumpS)

-- ── classical evaluation: substitution and congruence ─────────────────────
clEval-subst : (g : ℕ → Bool) (τ : ℕ → Fm) (φ : Fm) → clEval g (substF τ φ) ≡ clEval (λ k → clEval g (τ k)) φ
clEval-subst g τ (atom _) = refl
clEval-subst g τ top = refl
clEval-subst g τ bot = refl
clEval-subst g τ (neg φ) = cong not (clEval-subst g τ φ)
clEval-subst g τ (conj φ ψ) rewrite clEval-subst g τ φ | clEval-subst g τ ψ = refl
clEval-subst g τ (disj φ ψ) rewrite clEval-subst g τ φ | clEval-subst g τ ψ = refl
clEval-subst g τ (imp φ ψ) rewrite clEval-subst g τ φ | clEval-subst g τ ψ = refl
clEval-subst g τ (xor φ ψ) rewrite clEval-subst g τ φ | clEval-subst g τ ψ = refl
clEval-subst g τ (xnor φ ψ) rewrite clEval-subst g τ φ | clEval-subst g τ ψ = refl

le-max-l : (a b : ℕ) → a ≤ max a b
le-max-l zero b = z≤n
le-max-l (suc a) zero = ≤-refl
le-max-l (suc a) (suc b) = s≤s (le-max-l a b)

le-max-r : (a b : ℕ) → b ≤ max a b
le-max-r zero b = ≤-refl
le-max-r (suc a) zero = z≤n
le-max-r (suc a) (suc b) = s≤s (le-max-r a b)

clEval-congr : (g h : ℕ → Bool) (φ : Fm) → ((k : ℕ) → k ≤ maxAtom φ → g k ≡ h k) → clEval g φ ≡ clEval h φ
clEval-congr g h (atom k) e = e k ≤-refl
clEval-congr g h top _ = refl
clEval-congr g h bot _ = refl
clEval-congr g h (neg φ) e = cong not (clEval-congr g h φ e)
clEval-congr g h (conj φ ψ) e
  rewrite clEval-congr g h φ (λ k hk → e k (≤-trans hk (le-max-l _ _)))
        | clEval-congr g h ψ (λ k hk → e k (≤-trans hk (le-max-r _ _))) = refl
clEval-congr g h (disj φ ψ) e
  rewrite clEval-congr g h φ (λ k hk → e k (≤-trans hk (le-max-l _ _)))
        | clEval-congr g h ψ (λ k hk → e k (≤-trans hk (le-max-r _ _))) = refl
clEval-congr g h (imp φ ψ) e
  rewrite clEval-congr g h φ (λ k hk → e k (≤-trans hk (le-max-l _ _)))
        | clEval-congr g h ψ (λ k hk → e k (≤-trans hk (le-max-r _ _))) = refl
clEval-congr g h (xor φ ψ) e
  rewrite clEval-congr g h φ (λ k hk → e k (≤-trans hk (le-max-l _ _)))
        | clEval-congr g h ψ (λ k hk → e k (≤-trans hk (le-max-r _ _))) = refl
clEval-congr g h (xnor φ ψ) e
  rewrite clEval-congr g h φ (λ k hk → e k (≤-trans hk (le-max-l _ _)))
        | clEval-congr g h ψ (λ k hk → e k (≤-trans hk (le-max-r _ _))) = refl

-- ── completions, position by position ──────────────────────────────────────
okAt : Ph → Bool → Bool
okAt t b = b
okAt f b = not b
okAt n _ = true

consOk : PVal → List Bool → Bool
consOk [] [] = true
consOk (p ∷ w) (b ∷ c) = okAt p b && consOk w c
consOk [] (_ ∷ _) = false
consOk (_ ∷ _) [] = false

mem-comps : (w : PVal) (c : List Bool) → c ∈ comps w → consOk w c ≡ true
mem-comps [] .[] here = refl
mem-comps [] _ (there ())
mem-comps (n ∷ w) c m with ∈-++⁻ (map (true ∷_) (comps w)) _ m
... | inl m1 with ∈-map⁻ _ (comps w) m1
...   | u , (mu , refl) = mem-comps w u mu
mem-comps (n ∷ w) c m | inr m2 with ∈-map⁻ _ (comps w) m2
...   | u , (mu , refl) = mem-comps w u mu
mem-comps (t ∷ w) c m with ∈-map⁻ _ (comps w) m
... | u , (mu , refl) = mem-comps w u mu
mem-comps (f ∷ w) c m with ∈-map⁻ _ (comps w) m
... | u , (mu , refl) = mem-comps w u mu

comps-of-cons : (w : PVal) (c : List Bool) → consOk w c ≡ true → c ∈ comps w
comps-of-cons [] [] _ = here
comps-of-cons [] (_ ∷ _) ()
comps-of-cons (_ ∷ _) [] ()
comps-of-cons (n ∷ w) (true ∷ c) h = ∈-++ˡ _ (∈-map _ (comps-of-cons w c h))
comps-of-cons (n ∷ w) (false ∷ c) h = ∈-++ʳ (map (true ∷_) (comps w)) (∈-map _ (comps-of-cons w c h))
comps-of-cons (t ∷ w) (true ∷ c) h = ∈-map _ (comps-of-cons w c h)
comps-of-cons (t ∷ w) (false ∷ c) ()
comps-of-cons (f ∷ w) (false ∷ c) h = ∈-map _ (comps-of-cons w c h)
comps-of-cons (f ∷ w) (true ∷ c) ()

allL-mem : (cs : List (List Bool)) (p : List Bool → Bool) (c : List Bool) → allL cs p ≡ true → c ∈ cs → p c ≡ true
allL-mem (c ∷ cs) p .c h here = fst (&&-split {p c} h)
allL-mem (d ∷ cs) p c h (there m) = allL-mem cs p c (snd (&&-split {p d} h)) m

allL-of : (cs : List (List Bool)) (p : List Bool → Bool) → ((c : List Bool) → c ∈ cs → p c ≡ true) → allL cs p ≡ true
allL-of [] p _ = refl
allL-of (c ∷ cs) p h = and-mk (h c here) (allL-of cs p (λ d m → h d (there m)))

consOk-pos : (w : PVal) (c : List Bool) → consOk w c ≡ true →
  (length w ≡ length c) × ((i : ℕ) → i <ℕ length w → okAt (getP w i) (bget c i) ≡ true)
consOk-pos [] [] _ = refl , (λ _ ())
consOk-pos [] (_ ∷ _) ()
consOk-pos (_ ∷ _) [] ()
consOk-pos (p ∷ w) (b ∷ c) h with &&-split {okAt p b} h
... | (h1 , h2) with consOk-pos w c h2
...   | (hl , hp) = cong suc hl , pos
  where
  pos : (i : ℕ) → i <ℕ suc (length w) → okAt (getP (p ∷ w) i) (bget (b ∷ c) i) ≡ true
  pos zero _ = h1
  pos (suc i) (lt-s hi) = hp i hi

consOk-of-pos : (w : PVal) (c : List Bool) → length w ≡ length c →
  ((i : ℕ) → i <ℕ length w → okAt (getP w i) (bget c i) ≡ true) → consOk w c ≡ true
consOk-of-pos [] [] _ _ = refl
consOk-of-pos [] (_ ∷ _) () _
consOk-of-pos (_ ∷ _) [] () _
consOk-of-pos (p ∷ w) (b ∷ c) hl hp = and-mk (hp zero lt-z) (consOk-of-pos w c (suc-inj hl) (λ i hi → hp (suc i) (lt-s hi)))

-- ── a tabulated valuation ──────────────────────────────────────────────────
tab : (ℕ → Bool) → ℕ → ℕ → List Bool
tab g i zero = []
tab g i (suc k) = g i ∷ tab g (suc i) k

tab-length : (g : ℕ → Bool) (i k : ℕ) → length (tab g i k) ≡ k
tab-length g i zero = refl
tab-length g i (suc k) = cong suc (tab-length g (suc i) k)

bget-tab : (g : ℕ → Bool) (i k j : ℕ) → j <ℕ k → bget (tab g i k) j ≡ g (i + j)
bget-tab g i (suc k) zero _ rewrite +-zero i = refl
bget-tab g i (suc k) (suc j) (lt-s h) rewrite bget-tab g (suc i) k j h | +-suc i j = refl

-- ── pad, position by position ──────────────────────────────────────────────
getP-++ˡ : (v r : PVal) (i : ℕ) → i <ℕ length v → getP (v ++ r) i ≡ getP v i
getP-++ˡ (_ ∷ _) r zero _ = refl
getP-++ˡ (_ ∷ v) r (suc i) (lt-s h) = getP-++ˡ v r i h

getP-rep : (k i : ℕ) → getP (replicate k n) i ≡ n
getP-rep zero _ = refl
getP-rep (suc k) zero = refl
getP-rep (suc k) (suc i) = getP-rep k i

getP-++ʳ : (v : PVal) (k i : ℕ) → length v ≤ i → getP (v ++ replicate k n) i ≡ n
getP-++ʳ [] k i _ = getP-rep k i
getP-++ʳ (_ ∷ v) k (suc i) (s≤s h) = getP-++ʳ v k i h

length-++' : (a b : PVal) → length (a ++ b) ≡ length a + length b
length-++' [] b = refl
length-++' (_ ∷ a) b = cong suc (length-++' a b)

le-+-r : (a b : ℕ) → a ≤ a + b
le-+-r zero b = z≤n
le-+-r (suc a) b = s≤s (le-+-r a b)

-- k ≤ a + (k ∸ a)
le-add-sub : (a k : ℕ) → k ≤ a + (k ∸ a)
le-add-sub zero zero = z≤n
le-add-sub zero (suc k) = ≤-refl
le-add-sub (suc a) zero = z≤n
le-add-sub (suc a) (suc k) = s≤s (le-add-sub a k)

pad-length-ge : (v : PVal) (k : ℕ) → k ≤ length (pad v k)
pad-length-ge v k rewrite length-++' v (replicate (k ∸ length v) n) | length-replicate (k ∸ length v) n =
  le-add-sub (length v) k

pad-length-own : (v : PVal) (k : ℕ) → length v ≤ length (pad v k)
pad-length-own v k rewrite length-++' v (replicate (k ∸ length v) n) = le-+-r _ _

lt-le-trans : {a b c : ℕ} → a <ℕ b → b ≤ c → a <ℕ c
lt-le-trans lt-z (s≤s _) = lt-z
lt-le-trans (lt-s h) (s≤s h') = lt-s (lt-le-trans h h')

le-lt-suc : {a b : ℕ} → a ≤ b → a <ℕ suc b
le-lt-suc z≤n = lt-z
le-lt-suc (s≤s h) = lt-s (le-lt-suc h)

-- ── the key lemma: one stable step ─────────────────────────────────────────
consts-ok : (g : Bool → Bool) (v : PVal) (φ : Fm) (τ : ℕ → Fm) → ((i : ℕ) → i <ℕ length v → τ i ≡ atom i) →
  allL (comps (pad v (suc (maxAtom φ)))) (λ c → g (clEval (bget c) φ)) ≡ true →
  allL (comps (pad v (suc (maxAtom (substF τ φ))))) (λ c → g (clEval (bget c) (substF τ φ))) ≡ true
consts-ok g v φ τ hk h = allL-of _ _ go
  where
  go : (c' : List Bool) → c' ∈ comps (pad v (suc (maxAtom (substF τ φ)))) → g (clEval (bget c') (substF τ φ)) ≡ true
  go c' hc' with consOk-pos (pad v (suc (maxAtom (substF τ φ)))) c' (mem-comps (pad v (suc (maxAtom (substF τ φ)))) c' hc')
  ... | (hl' , hp') = subst (λ x → g x ≡ true) (sym (trans (clEval-subst (bget c') τ φ) e)) hφ
    where
    L = length (pad v (suc (maxAtom φ)))
    gg : ℕ → Bool
    gg i = clEval (bget c') (τ i)
    c = tab gg zero L
    okc : (i : ℕ) → i <ℕ length (pad v (suc (maxAtom φ))) → okAt (getP (pad v (suc (maxAtom φ))) i) (bget c i) ≡ true
    okc i hi rewrite bget-tab gg zero L i hi with lt-or-ge i (length v)
    ... | inl hown rewrite getP-++ˡ v (replicate (suc (maxAtom φ) ∸ length v) n) i hown | hk i hown =
            subst (λ x → okAt x (bget c' i) ≡ true) (getP-++ˡ v _ i hown)
              (hp' i (lt-le-trans hown (pad-length-own v (suc (maxAtom (substF τ φ))))))
    ... | inr hinp rewrite getP-++ʳ v (suc (maxAtom φ) ∸ length v) i hinp = refl
    hc : c ∈ comps (pad v (suc (maxAtom φ)))
    hc = comps-of-cons (pad v (suc (maxAtom φ))) c (consOk-of-pos (pad v (suc (maxAtom φ))) c (sym (tab-length gg zero L)) okc)
    hφ : g (clEval (bget c) φ) ≡ true
    hφ = allL-mem (comps (pad v (suc (maxAtom φ)))) (λ c → g (clEval (bget c) φ)) c h hc
    e : clEval (λ k → clEval (bget c') (τ k)) φ ≡ clEval (bget c) φ
    e = clEval-congr _ _ φ (λ k hk' → sym (bget-tab gg zero L k
          (lt-le-trans (le-lt-suc hk') (pad-length-ge v (suc (maxAtom φ))))))

evalS-subst-mono : (v : PVal) (φ : Fm) (τ : ℕ → Fm) → ((i : ℕ) → i <ℕ length v → τ i ≡ atom i) →
  phLeq (evalS v φ) (evalS v (substF τ φ)) ≡ true
evalS-subst-mono v φ τ hk with allL (comps (pad v (suc (maxAtom φ)))) (PT φ) in hT
... | true rewrite consts-ok (λ b → b) v φ τ hk hT = refl
... | false with allL (comps (pad v (suc (maxAtom φ)))) (PF φ) in hF
...   | false = leqN _
...   | true with allL (comps (pad v (suc (maxAtom (substF τ φ))))) (PT (substF τ φ)) in hT'
...     | true = ⊥-elim (not-both _ (allL-first (pad v (suc (maxAtom (substF τ φ)))) (PT (substF τ φ)) hT')
                    (allL-first (pad v (suc (maxAtom (substF τ φ)))) (PF (substF τ φ)) (consts-ok not v φ τ hk hF)))
...     | false rewrite consts-ok not v φ τ hk hF = refl

-- ── the system ─────────────────────────────────────────────────────────────
getF-map : (g : Fm → Fm) (d : Sys) (i : ℕ) → i <ℕ length d → getF (map g d) i ≡ g (getF d i)
getF-map g (_ ∷ _) zero _ = refl
getF-map g (_ ∷ d) (suc i) (lt-s h) = getF-map g d i h

length-map' : (g : Fm → Fm) (d : Sys) → length (map g d) ≡ length d
length-map' g [] = refl
length-map' g (_ ∷ d) = cong suc (length-map' g d)

-- THE THEOREM
lfp-subst-mono : (d : Sys) (τ : ℕ → Fm) → ((i : ℕ) → i <ℕ length d → τ i ≡ atom i) →
  pvLeq (lfp d) (lfp (map (substF τ) d)) ≡ true
lfp-subst-mono d τ hk = subst (λ x → pvLeq (lfp d) (iter (map (substF τ) d) (suc x)) ≡ true) (sym hlen) (step (suc (length d)))
  where
  d' = map (substF τ) d
  hlen : length d' ≡ length d
  hlen = length-map' (substF τ) d
  step : (k : ℕ) → pvLeq (iter d k) (iter d' k) ≡ true
  step zero rewrite hlen = pvLeq-refl (botV (length d))
  step (suc k) = pvLeq-of-getP _ _ (trans (jumpS-length d (iter d k)) (trans (sym hlen) (sym (jumpS-length d' (iter d' k))))) coord
    where
    coord : (i : ℕ) → phLeq (getP (jumpS d (iter d k)) i) (getP (jumpS d' (iter d' k)) i) ≡ true
    coord i with lt-or-ge i (length d)
    ... | inr hge rewrite getP-ge (jumpS d (iter d k)) i (subst (λ x → x ≤ i) (sym (jumpS-length d (iter d k))) hge)
                        | getP-ge (jumpS d' (iter d' k)) i
                            (subst (λ x → x ≤ i) (sym (trans (jumpS-length d' (iter d' k)) hlen)) hge) = refl
    ... | inl hlt rewrite getP-jumpS d (iter d k) i hlt
                        | getP-jumpS d' (iter d' k) i (subst (λ x → i <ℕ x) (sym hlen) hlt)
                        | getF-map (substF τ) d i hlt =
            phLeq-trans _ _ _
              (evalS-subst-mono (iter d k) (getF d i) τ (λ j hj → hk j (subst (λ x → j <ℕ x) (iter-length d k) hj)))
              (evalS-mono {iter d k} {iter d' k} (step k) (substF τ (getF d i)))
