-- ZTL.TableauCert — the trade certificate: soundness AND completeness of the ZTL tableau engine.
-- Twin of ../ZTL/lean/TableauCert.lean. Signs are functions V → Bool, the engine is structural recursion on fuel,
-- closes-iff: the tableau closes ⇔ the signed branch is unsatisfiable; tproves-iff: the engine decides ZTL
-- consequence (⊬ p→p, ⊬ LEM, ¬¬-elimination falls; MP and contraposition-as-rule hold).
-- Agda: `size` is written out recursively (same values as Lean's), so each rewrite step visibly decreases it.
module ZTL.TableauCert where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-+-r; ≤-+-l; +-assoc; subst)
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Cover
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)

↔t : {A B C : Set} → A ↔ B → B ↔ C → A ↔ C
↔t f g = mk↔ (λ x → to g (to f x)) (λ x → from f (from g x))

↔s : {A B : Set} → A ↔ B → B ↔ A
↔s f = mk↔ (from f) (to f)

notCongr : {A B : Set} → A ↔ B → (¬ A) ↔ (¬ B)
notCongr h = mk↔ (λ na hb → na (from h hb)) (λ nb ha → nb (to h ha))

andCongr : {A B C D : Set} → A ↔ C → B ↔ D → (A × B) ↔ (C × D)
andCongr h1 h2 = mk↔ (λ { (x , y) → to h1 x , to h2 y }) (λ { (x , y) → from h1 x , from h2 y })

orCongr : {A B C D : Set} → A ↔ C → B ↔ D → (A ⊎ B) ↔ (C ⊎ D)
orCongr h1 h2 = mk↔ (λ { (inl x) → inl (to h1 x) ; (inr y) → inr (to h2 y) }) (λ { (inl x) → inl (from h1 x) ; (inr y) → inr (from h2 y) })

notOr : {A B : Set} → (¬ (A ⊎ B)) ↔ ((¬ A) × (¬ B))
notOr = mk↔ (λ h → (λ a → h (inl a)) , (λ b → h (inr b))) (λ { (na , nb) (inl a) → na a ; (na , nb) (inr b) → nb b })

andEqTrue : (a b : Bool) → ((a && b) ≡ true) ↔ ((a ≡ true) × (b ≡ true))
andEqTrue true true = mk↔ (λ _ → refl , refl) (λ _ → refl)
andEqTrue true false = mk↔ (λ ()) (λ ())
andEqTrue false b = mk↔ (λ ()) (λ ())

bNotTrue : (b : Bool) → ¬ (b ≡ true) → b ≡ false
bNotTrue true h = ⊥-elim (h refl)
bNotTrue false _ = refl

------------------------------------------------------------------------
-- Signs

Sign : Set
Sign = V → Bool

SignT SignF SignP SignN : Sign
SignT T = true
SignT F = false
SignT Z = false
SignF T = false
SignF F = true
SignF Z = false
SignP T = true
SignP F = false
SignP Z = true
SignN T = false
SignN F = true
SignN Z = true

vT : (x : V) → (SignT x ≡ true) ↔ (x ≡ T)
vT T = mk↔ (λ _ → refl) (λ _ → refl)
vT F = mk↔ (λ ()) (λ ())
vT Z = mk↔ (λ ()) (λ ())

vF : (x : V) → (SignF x ≡ true) ↔ (x ≡ F)
vF T = mk↔ (λ ()) (λ ())
vF F = mk↔ (λ _ → refl) (λ _ → refl)
vF Z = mk↔ (λ ()) (λ ())

vP : (x : V) → (SignP x ≡ true) ↔ ((x ≡ T) ⊎ (x ≡ Z))
vP T = mk↔ (λ _ → inl refl) (λ _ → refl)
vP F = mk↔ (λ ()) (λ { (inl ()) ; (inr ()) })
vP Z = mk↔ (λ _ → inr refl) (λ _ → refl)

vN : (x : V) → (SignN x ≡ true) ↔ FZ x
vN T = mk↔ (λ ()) (λ { (inl ()) ; (inr ()) })
vN F = mk↔ (λ _ → inl refl) (λ _ → refl)
vN Z = mk↔ (λ _ → inr refl) (λ _ → refl)

vN-neq : (x : V) → FZ x ↔ ¬ (x ≡ T)
vN-neq T = mk↔ (λ h → ⊥-elim (noFZT h)) (λ h → ⊥-elim (h refl))
vN-neq F = mk↔ (λ _ ()) (λ _ → inl refl)
vN-neq Z = mk↔ (λ _ ()) (λ _ → inr refl)

inter : Sign → Sign → Sign
inter a b x = a x && b x

sIsEmpty : Sign → Bool
sIsEmpty s = not (s T || s F || s Z)

sNonempty-of-mem : {s : Sign} (x : V) → s x ≡ true → sIsEmpty s ≡ false
sNonempty-of-mem {s} T h rewrite h = refl
sNonempty-of-mem {s} F h with s T
... | true = refl
... | false rewrite h = refl
sNonempty-of-mem {s} Z h with s T | s F
... | true | _ = refl
... | false | true = refl
... | false | false rewrite h = refl

sPick : Sign → V
sPick s = if s T then T else (if s F then F else Z)

sPick-mem : (s : Sign) → sIsEmpty s ≡ false → s (sPick s) ≡ true
sPick-mem s h with s T in eT | s F in eF | s Z in eZ
... | true | _ | _ = eT
... | false | true | _ = eF
... | false | false | true = eZ
... | false | false | false = ⊥-elim (tf h)
  where
  tf : ¬ (true ≡ false)
  tf ()

------------------------------------------------------------------------
-- Nodes, environments, satisfiability

Node : Set
Node = Sign × Fm

satN : (ℕ → V) → Node → Set
satN v (s , φ) = s (evalF v φ) ≡ true

satL : (ℕ → V) → List Node → Set
satL v [] = ⊤
satL v (nd ∷ ns) = satN v nd × satL v ns

Env : Set
Env = ℕ → Sign

envOK : (ℕ → V) → Env → Set
envOK v e = (n : ℕ) → e n (v n) ≡ true

SAT : Env → List Node → Set
SAT e ws = Σ (ℕ → V) (λ v → envOK v e × satL v ws)

upd : Env → ℕ → Sign → Env
upd e n s m = if eqb m n then s else e m

upd-hit : (e : Env) (n : ℕ) (s : Sign) → upd e n s n ≡ s
upd-hit e n s rewrite eqb-refl n = refl

upd-miss : (e : Env) (n : ℕ) (s : Sign) (m : ℕ) → eqb m n ≡ false → upd e n s m ≡ e m
upd-miss e n s m h rewrite h = refl

-- The size measure (Lean's values, written so that each engine step visibly shrinks it).
size : Fm → ℕ
size (atom _) = 1
size top = 1
size bot = 1
size (neg φ) = suc (size φ)
size (conj φ ψ) = suc (size φ + size ψ)
size (disj φ ψ) = suc (size φ + size ψ)
size (imp φ ψ) = suc (suc (suc (suc (size φ) + size ψ)))
size (xor φ ψ) = suc (suc (suc (suc (size φ + suc (size ψ)) + suc (suc (size φ) + size ψ))))
size (xnor φ ψ) = suc (suc (suc (suc (size φ + size ψ) + suc (suc (size φ) + suc (size ψ)))))

size-pos : (φ : Fm) → 1 ≤ size φ
size-pos (atom _) = s≤s z≤n
size-pos top = s≤s z≤n
size-pos bot = s≤s z≤n
size-pos (neg φ) = s≤s z≤n
size-pos (conj φ ψ) = s≤s z≤n
size-pos (disj φ ψ) = s≤s z≤n
size-pos (imp φ ψ) = s≤s z≤n
size-pos (xor φ ψ) = s≤s z≤n
size-pos (xnor φ ψ) = s≤s z≤n

wsize : List Node → ℕ
wsize [] = 0
wsize ((_ , φ) ∷ rest) = size φ + wsize rest

------------------------------------------------------------------------
-- The engine

closes : ℕ → Env → List Node → Bool
closes zero _ _ = false
closes (suc f) e [] = false
closes (suc f) e ((s , atom n) ∷ rest) = if sIsEmpty (inter (e n) s) then true else closes f (upd e n (inter (e n) s)) rest
closes (suc f) e ((s , top) ∷ rest) = if s T then closes f e rest else true
closes (suc f) e ((s , bot) ∷ rest) = if s F then closes f e rest else true
closes (suc f) e ((s , neg φ) ∷ rest) =
  if s T then (if s F then closes f e rest else closes f e ((SignF , φ) ∷ rest))
  else (if s F then closes f e ((SignP , φ) ∷ rest) else true)
closes (suc f) e ((s , conj φ ψ) ∷ rest) =
  if s T then (if s F then closes f e rest else closes f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest))
  else (if s F then (closes f e ((SignN , φ) ∷ rest) && closes f e ((SignN , ψ) ∷ rest)) else true)
closes (suc f) e ((s , disj φ ψ) ∷ rest) =
  if s T then (if s F then closes f e rest else (closes f e ((SignT , φ) ∷ rest) && closes f e ((SignT , ψ) ∷ rest)))
  else (if s F then closes f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest) else true)
closes (suc f) e ((s , imp φ ψ) ∷ rest) = closes f e ((s , disj (neg φ) ψ) ∷ rest)
closes (suc f) e ((s , xor φ ψ) ∷ rest) = closes f e ((s , disj (conj φ (neg ψ)) (conj (neg φ) ψ)) ∷ rest)
closes (suc f) e ((s , xnor φ ψ) ∷ rest) = closes f e ((s , disj (conj φ ψ) (conj (neg φ) (neg ψ))) ∷ rest)

------------------------------------------------------------------------
-- Branch lemmas

mem-cls-T : {x : V} {s : Sign} → (x ≡ T) ⊎ (x ≡ F) → s T ≡ true → s F ≡ false → (s x ≡ true) ↔ (x ≡ T)
mem-cls-T (inl refl) hT hF = mk↔ (λ _ → refl) (λ _ → hT)
mem-cls-T (inr refl) hT hF = mk↔ (λ h → ⊥-elim (tf (trans (sym hF) h))) (λ ())
  where
  tf : ¬ (false ≡ true)
  tf ()

mem-cls-F : {x : V} {s : Sign} → (x ≡ T) ⊎ (x ≡ F) → s T ≡ false → s F ≡ true → (s x ≡ true) ↔ (x ≡ F)
mem-cls-F (inl refl) hT hF = mk↔ (λ h → ⊥-elim (tf (trans (sym hT) h))) (λ ())
  where
  tf : ¬ (false ≡ true)
  tf ()
mem-cls-F (inr refl) hT hF = mk↔ (λ _ → refl) (λ _ → hF)

mem-cls-both : {x : V} {s : Sign} → (x ≡ T) ⊎ (x ≡ F) → s T ≡ true → s F ≡ true → s x ≡ true
mem-cls-both (inl refl) hT hF = hT
mem-cls-both (inr refl) hT hF = hF

not-mem-cls : {x : V} {s : Sign} → (x ≡ T) ⊎ (x ≡ F) → s T ≡ false → s F ≡ false → ¬ (s x ≡ true)
not-mem-cls (inl refl) hT hF h = tf (trans (sym hT) h)
  where
  tf : ¬ (false ≡ true)
  tf ()
not-mem-cls (inr refl) hT hF h = tf (trans (sym hF) h)
  where
  tf : ¬ (false ≡ true)
  tf ()

SAT-head-congr : {e : Env} {nd nd' : Node} {ws : List Node} → ((v : ℕ → V) → satN v nd ↔ satN v nd') → SAT e (nd ∷ ws) ↔ SAT e (nd' ∷ ws)
SAT-head-congr h = mk↔ (λ { (v , ok , h1 , h2) → v , ok , to (h v) h1 , h2 }) (λ { (v , ok , h1 , h2) → v , ok , from (h v) h1 , h2 })

SAT-head-split2 : {e : Env} {nd a b : Node} {ws : List Node} → ((v : ℕ → V) → satN v nd ↔ (satN v a × satN v b)) → SAT e (nd ∷ ws) ↔ SAT e (a ∷ b ∷ ws)
SAT-head-split2 h = mk↔ (λ { (v , ok , h1 , h2) → v , ok , fst (to (h v) h1) , snd (to (h v) h1) , h2 })
                         (λ { (v , ok , ha , hb , h2) → v , ok , from (h v) (ha , hb) , h2 })

SAT-head-or : {e : Env} {nd a b : Node} {ws : List Node} → ((v : ℕ → V) → satN v nd ↔ (satN v a ⊎ satN v b)) → SAT e (nd ∷ ws) ↔ (SAT e (a ∷ ws) ⊎ SAT e (b ∷ ws))
SAT-head-or {e} {nd} {a} {b} {ws} h = mk↔ fwd bwd
  where
  fwd : SAT e (nd ∷ ws) → SAT e (a ∷ ws) ⊎ SAT e (b ∷ ws)
  fwd (v , ok , h1 , h2) with to (h v) h1
  ... | inl ha = inl (v , ok , ha , h2)
  ... | inr hb = inr (v , ok , hb , h2)
  bwd : SAT e (a ∷ ws) ⊎ SAT e (b ∷ ws) → SAT e (nd ∷ ws)
  bwd (inl (v , ok , h1 , h2)) = v , ok , from (h v) (inl h1) , h2
  bwd (inr (v , ok , h1 , h2)) = v , ok , from (h v) (inr h1) , h2

SAT-head-true : {e : Env} {nd : Node} {ws : List Node} → ((v : ℕ → V) → satN v nd) → SAT e (nd ∷ ws) ↔ SAT e ws
SAT-head-true h = mk↔ (λ { (v , ok , _ , h2) → v , ok , h2 }) (λ { (v , ok , h2) → v , ok , h v , h2 })

SAT-head-false : {e : Env} {nd : Node} {ws : List Node} → ((v : ℕ → V) → ¬ satN v nd) → ¬ SAT e (nd ∷ ws)
SAT-head-false h (v , _ , h1 , _) = h v h1

SAT-atom : {e : Env} {s : Sign} {n : ℕ} {ws : List Node} → SAT e ((s , atom n) ∷ ws) ↔ SAT (upd e n (inter (e n) s)) ws
SAT-atom {e} {s} {n} {ws} = mk↔ fwd bwd
  where
  fwd : SAT e ((s , atom n) ∷ ws) → SAT (upd e n (inter (e n) s)) ws
  fwd (v , ok , h1 , h2) = v , ok' , h2
    where
    ok' : envOK v (upd e n (inter (e n) s))
    ok' m with eqb m n in eqm
    ... | true rewrite eqb-true m n eqm = from (andEqTrue (e n (v n)) (s (v n))) (ok n , h1)
    ... | false = ok m
  bwd : SAT (upd e n (inter (e n) s)) ws → SAT e ((s , atom n) ∷ ws)
  bwd (v , ok , hs) = v , ok' , snd hpair , hs
    where
    hpair : (e n (v n) ≡ true) × (s (v n) ≡ true)
    hpair = to (andEqTrue (e n (v n)) (s (v n))) (subst (λ q → q (v n) ≡ true) (upd-hit e n (inter (e n) s)) (ok n))
    ok' : envOK v e
    ok' m with eqb m n in eqm
    ... | true rewrite eqb-true m n eqm = fst hpair
    ... | false = subst (λ q → q (v m) ≡ true) (upd-miss e n (inter (e n) s) m eqm) (ok m)

------------------------------------------------------------------------
-- Bounds

+-mono-l : {a b : ℕ} (c : ℕ) → a ≤ b → a + c ≤ b + c
+-mono-l c z≤n = ≤-+-l _ c
+-mono-l c (s≤s h) = s≤s (+-mono-l c h)

unsuc : {x y : ℕ} → suc x ≤ suc y → x ≤ y
unsuc (s≤s p) = p

≤-≡ : {a b : ℕ} → a ≡ b → a ≤ b
≤-≡ refl = ≤-refl

step : {w w' f : ℕ} → suc w' ≤ w → suc w ≤ suc f → suc w' ≤ f
step d h = ≤-trans d (unsuc h)

dropN : (φ : Fm) (w : ℕ) → suc w ≤ suc (size φ) + w
dropN φ w = s≤s (≤-+-l (size φ) w)

drop2 : (φ ψ : Fm) (w : ℕ) → suc w ≤ suc (size φ + size ψ) + w
drop2 φ ψ w = s≤s (≤-+-l (size φ + size ψ) w)

split2 : (φ ψ : Fm) (w : ℕ) → suc (size φ + (size ψ + w)) ≤ suc (size φ + size ψ) + w
split2 φ ψ w = s≤s (≤-≡ (sym (+-assoc (size φ) (size ψ) w)))

leftB : (φ ψ : Fm) (w : ℕ) → suc (size φ + w) ≤ suc (size φ + size ψ) + w
leftB φ ψ w = s≤s (+-mono-l w (≤-+-r (size φ) (size ψ)))

rightB : (φ ψ : Fm) (w : ℕ) → suc (size ψ + w) ≤ suc (size φ + size ψ) + w
rightB φ ψ w = s≤s (+-mono-l w (≤-+-l (size φ) (size ψ)))

------------------------------------------------------------------------
-- SOUNDNESS AND COMPLETENESS OF THE ENGINE: it closes ⇔ the branch is unsatisfiable.

closes-iff : (fuel : ℕ) (e : Env) (ws : List Node) → suc (wsize ws) ≤ fuel → ((n : ℕ) → sIsEmpty (e n) ≡ false) →
  (closes fuel e ws ≡ true) ↔ ¬ SAT e ws
closes-iff zero e ws () he
closes-iff (suc f) e [] hle he = mk↔ (λ ()) (λ h → ⊥-elim (h ((λ n → sPick (e n)) , (λ n → sPick-mem (e n) (he n)) , tt)))
closes-iff (suc f) e ((s , atom n) ∷ rest) hle he with sIsEmpty (inter (e n) s) in hemp
... | true = mk↔ (λ _ (v , ok , h1 , _) → tf (trans (sym (sNonempty-of-mem {inter (e n) s} (v n) (from (andEqTrue (e n (v n)) (s (v n))) (ok n , h1)))) hemp)) (λ _ → refl)
  where
  tf : ¬ (false ≡ true)
  tf ()
... | false = ↔t (closes-iff f (upd e n (inter (e n) s)) rest (step ≤-refl hle) he') (notCongr (↔s (SAT-atom {e} {s} {n} {rest})))
  where
  he' : (m : ℕ) → sIsEmpty (upd e n (inter (e n) s) m) ≡ false
  he' m with eqb m n
  ... | true = hemp
  ... | false = he m
closes-iff (suc f) e ((s , top) ∷ rest) hle he = aux (s T) refl
  where
  tf : ¬ (false ≡ true)
  tf ()
  aux : (b : Bool) → s T ≡ b → ((if b then closes f e rest else true) ≡ true) ↔ ¬ SAT e ((s , top) ∷ rest)
  aux true hT = ↔t (closes-iff f e rest (step ≤-refl hle) he) (notCongr (↔s (SAT-head-true {e} {s , top} {rest} (λ _ → hT))))
  aux false hT = mk↔ (λ _ → SAT-head-false {e} {s , top} {rest} (λ _ h1 → tf (trans (sym hT) h1))) (λ _ → refl)
closes-iff (suc f) e ((s , bot) ∷ rest) hle he = aux (s F) refl
  where
  tf : ¬ (false ≡ true)
  tf ()
  aux : (b : Bool) → s F ≡ b → ((if b then closes f e rest else true) ≡ true) ↔ ¬ SAT e ((s , bot) ∷ rest)
  aux true hF = ↔t (closes-iff f e rest (step ≤-refl hle) he) (notCongr (↔s (SAT-head-true {e} {s , bot} {rest} (λ _ → hF))))
  aux false hF = mk↔ (λ _ → SAT-head-false {e} {s , bot} {rest} (λ _ h1 → tf (trans (sym hF) h1))) (λ _ → refl)
closes-iff (suc f) e ((s , neg φ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closes-iff f e rest (step (dropN φ (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , neg φ} {rest} (λ v → mem-cls-both {s = s} (hcls v) hT hF))))
  where
  hcls : (v : ℕ → V) → (znot (evalF v φ) ≡ T) ⊎ (znot (evalF v φ) ≡ F)
  hcls v = lift1-classical not (evalF v φ)
... | true | false = ↔t (closes-iff f e ((SignF , φ) ∷ rest) (step ≤-refl hle) he) (notCongr (↔s (SAT-head-congr {e} {s , neg φ} {SignF , φ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , neg φ) ↔ satN v (SignF , φ)
  hpt v = ↔t (mem-cls-T {s = s} (lift1-classical not (evalF v φ)) hT hF) (↔t (not-T (evalF v φ)) (↔s (vF (evalF v φ))))
... | false | true = ↔t (closes-iff f e ((SignP , φ) ∷ rest) (step ≤-refl hle) he) (notCongr (↔s (SAT-head-congr {e} {s , neg φ} {SignP , φ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , neg φ) ↔ satN v (SignP , φ)
  hpt v = ↔t (mem-cls-F {s = s} (lift1-classical not (evalF v φ)) hT hF) (↔t (not-F (evalF v φ)) (↔s (vP (evalF v φ))))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , neg φ} {rest} (λ v → not-mem-cls {s = s} (lift1-classical not (evalF v φ)) hT hF)) (λ _ → refl)
closes-iff (suc f) e ((s , conj φ ψ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closes-iff f e rest (step (drop2 φ ψ (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , conj φ ψ} {rest} (λ v → mem-cls-both {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF))))
... | true | false = ↔t (closes-iff f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest) (step (split2 φ ψ (wsize rest)) hle) he) (notCongr (↔s (SAT-head-split2 {e} {s , conj φ ψ} {SignT , φ} {SignT , ψ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , conj φ ψ) ↔ (satN v (SignT , φ) × satN v (SignT , ψ))
  hpt v = ↔t (mem-cls-T {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (and-T (evalF v φ) (evalF v ψ)) (andCongr (↔s (vT (evalF v φ))) (↔s (vT (evalF v ψ)))))
... | false | true =
  ↔t (andEqTrue (closes f e ((SignN , φ) ∷ rest)) (closes f e ((SignN , ψ) ∷ rest)))
    (↔t (andCongr (closes-iff f e ((SignN , φ) ∷ rest) (step (leftB φ ψ (wsize rest)) hle) he)
                  (closes-iff f e ((SignN , ψ) ∷ rest) (step (rightB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or {e} {s , conj φ ψ} {SignN , φ} {SignN , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , conj φ ψ) ↔ (satN v (SignN , φ) ⊎ satN v (SignN , ψ))
  hpt v = ↔t (mem-cls-F {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (and-F (evalF v φ) (evalF v ψ)) (orCongr (↔s (vN (evalF v φ))) (↔s (vN (evalF v ψ)))))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , conj φ ψ} {rest} (λ v → not-mem-cls {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF)) (λ _ → refl)
closes-iff (suc f) e ((s , disj φ ψ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closes-iff f e rest (step (drop2 φ ψ (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , disj φ ψ} {rest} (λ v → mem-cls-both {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF))))
... | true | false =
  ↔t (andEqTrue (closes f e ((SignT , φ) ∷ rest)) (closes f e ((SignT , ψ) ∷ rest)))
    (↔t (andCongr (closes-iff f e ((SignT , φ) ∷ rest) (step (leftB φ ψ (wsize rest)) hle) he)
                  (closes-iff f e ((SignT , ψ) ∷ rest) (step (rightB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or {e} {s , disj φ ψ} {SignT , φ} {SignT , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , disj φ ψ) ↔ (satN v (SignT , φ) ⊎ satN v (SignT , ψ))
  hpt v = ↔t (mem-cls-T {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (or-T (evalF v φ) (evalF v ψ)) (orCongr (↔s (vT (evalF v φ))) (↔s (vT (evalF v ψ)))))
... | false | true = ↔t (closes-iff f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest) (step (split2 φ ψ (wsize rest)) hle) he) (notCongr (↔s (SAT-head-split2 {e} {s , disj φ ψ} {SignN , φ} {SignN , ψ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , disj φ ψ) ↔ (satN v (SignN , φ) × satN v (SignN , ψ))
  hpt v = ↔t (mem-cls-F {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (or-F (evalF v φ) (evalF v ψ)) (andCongr (↔s (vN (evalF v φ))) (↔s (vN (evalF v ψ)))))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , disj φ ψ} {rest} (λ v → not-mem-cls {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF)) (λ _ → refl)
closes-iff (suc f) e ((s , imp φ ψ) ∷ rest) hle he =
  ↔t (closes-iff f e ((s , disj (neg φ) ψ) ∷ rest) (step (s≤s ≤-suc) hle) he) (notCongr (↔s (SAT-head-congr {e} {s , imp φ ψ} {s , disj (neg φ) ψ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , imp φ ψ) ↔ satN v (s , disj (neg φ) ψ)
  hpt v = mk↔ (subst (λ x → s x ≡ true) (imp-def (evalF v φ) (evalF v ψ))) (subst (λ x → s x ≡ true) (sym (imp-def (evalF v φ) (evalF v ψ))))
closes-iff (suc f) e ((s , xor φ ψ) ∷ rest) hle he =
  ↔t (closes-iff f e ((s , disj (conj φ (neg ψ)) (conj (neg φ) ψ)) ∷ rest) (step (s≤s ≤-suc) hle) he) (notCongr (↔s (SAT-head-congr {e} {s , xor φ ψ} {s , disj (conj φ (neg ψ)) (conj (neg φ) ψ)} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , xor φ ψ) ↔ satN v (s , disj (conj φ (neg ψ)) (conj (neg φ) ψ))
  hpt v = mk↔ (subst (λ x → s x ≡ true) (xor-def (evalF v φ) (evalF v ψ))) (subst (λ x → s x ≡ true) (sym (xor-def (evalF v φ) (evalF v ψ))))
closes-iff (suc f) e ((s , xnor φ ψ) ∷ rest) hle he =
  ↔t (closes-iff f e ((s , disj (conj φ ψ) (conj (neg φ) (neg ψ))) ∷ rest) (step (s≤s ≤-suc) hle) he) (notCongr (↔s (SAT-head-congr {e} {s , xnor φ ψ} {s , disj (conj φ ψ) (conj (neg φ) (neg ψ))} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , xnor φ ψ) ↔ satN v (s , disj (conj φ ψ) (conj (neg φ) (neg ψ)))
  hpt v = mk↔ (subst (λ x → s x ≡ true) (xnor-def (evalF v φ) (evalF v ψ))) (subst (λ x → s x ≡ true) (sym (xnor-def (evalF v φ) (evalF v ψ))))

------------------------------------------------------------------------
-- The prover

e0 : Env
e0 _ _ = true

branch : List Fm → Fm → List Node
branch ps c = map (λ p → SignT , p) ps ++ ((SignN , c) ∷ [])

tproves : List Fm → Fm → Bool
tproves ps c = closes (suc (wsize (branch ps c))) e0 (branch ps c)

satL-bridge : {v : ℕ → V} (c : Fm) (ps : List Fm) → satL v (branch ps c) ↔ (((p : Fm) → p ∈ ps → evalF v p ≡ T) × (SignN (evalF v c) ≡ true))
satL-bridge {v} c [] = mk↔ (λ { (h1 , _) → (λ p ()) , h1 }) (λ { (_ , h2) → h2 , tt })
satL-bridge {v} c (q ∷ ps) = mk↔ fwd bwd
  where
  ih = satL-bridge {v} c ps
  fwd : satL v (branch (q ∷ ps) c) → ((p : Fm) → p ∈ (q ∷ ps) → evalF v p ≡ T) × (SignN (evalF v c) ≡ true)
  fwd (h1 , h2) = all' , snd (to ih h2)
    where
    all' : (p : Fm) → p ∈ (q ∷ ps) → evalF v p ≡ T
    all' p here = to (vT (evalF v q)) h1
    all' p (there hp) = fst (to ih h2) p hp
  bwd : ((p : Fm) → p ∈ (q ∷ ps) → evalF v p ≡ T) × (SignN (evalF v c) ≡ true) → satL v (branch (q ∷ ps) c)
  bwd (hall , hc) = from (vT (evalF v q)) (hall q here) , from ih ((λ p hp → hall p (there hp)) , hc)

decT : (x : V) → (x ≡ T) ⊎ FZ x
decT T = inl refl
decT F = inr (inl refl)
decT Z = inr (inr refl)

-- THE ENGINE DECIDES ZTL CONSEQUENCE.
tproves-iff : (ps : List Fm) (c : Fm) → (tproves ps c ≡ true) ↔ ((v : ℕ → V) → ((p : Fm) → p ∈ ps → evalF v p ≡ T) → evalF v c ≡ T)
tproves-iff ps c = ↔t (closes-iff (suc (wsize (branch ps c))) e0 (branch ps c) ≤-refl (λ _ → refl)) (mk↔ fwd bwd)
  where
  fwd : ¬ SAT e0 (branch ps c) → (v : ℕ → V) → ((p : Fm) → p ∈ ps → evalF v p ≡ T) → evalF v c ≡ T
  fwd h v hp with decT (evalF v c)
  ... | inl hc = hc
  ... | inr hc = ⊥-elim (h (v , (λ _ → refl) , from (satL-bridge c ps) (hp , from (vN (evalF v c)) hc)))
  bwd : ((v : ℕ → V) → ((p : Fm) → p ∈ ps → evalF v p ≡ T) → evalF v c ≡ T) → ¬ SAT e0 (branch ps c)
  bwd h (v , _ , hs) = to (vN-neq (evalF v c)) (to (vN (evalF v c)) (snd (to (satL-bridge c ps) hs))) (h v (fst (to (satL-bridge c ps) hs)))

-- The Lean #eval checks, as theorems.
no-imp-refl : tproves [] (imp (atom 0) (atom 0)) ≡ false
no-imp-refl = refl
mp-proved : tproves (atom 0 ∷ imp (atom 0) (atom 1) ∷ []) (atom 1) ≡ true
mp-proved = refl
non-contradiction-proved : tproves [] (neg (conj (atom 0) (neg (atom 0)))) ≡ true
non-contradiction-proved = refl
no-lem : tproves [] (disj (atom 0) (neg (atom 0))) ≡ false
no-lem = refl
contraposition-rule : tproves (imp (atom 0) (atom 1) ∷ []) (imp (neg (atom 1)) (neg (atom 0))) ≡ true
contraposition-rule = refl
no-dne : tproves (neg (neg (atom 0)) ∷ []) (atom 0) ≡ false
no-dne = refl
