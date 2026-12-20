-- Q.QZLoop — a loop of any length rests on a superposition; its oscillation moves into a k-th root of unity.
-- Twin of ../ZTL/lean/QZLoop.lean (2026-12-14). A paradox's step permutes its classical configurations in a cycle;
-- on amplitudes that is the cyclic shift rot. For any ω with ω^k = 1 (only a product and a unit are assumed) the
-- superposition Σ ωʲ|cⱼ⟩ rests with the phase ω; with ω = 1 the even superposition rests outright; over ℤ no
-- classical configuration rests (k ≥ 2); instances: the liar (k = 2, ω = −1) and the carousel (k = 4, ω = i).
-- Not proved: that every eigen-phase is a k-th root of unity; that primitive roots exist for every k.
module Q.QZLoop where

open import Prelude.Base
open import Prelude.Nat using (_+_; +-suc; +-comm; subst)
open import Prelude.List
open import Prelude.Int
open import Q.QZCarousel using (gmul; g1; gi)

rot : {α : Set} → List α → List α
rot [] = []
rot (a ∷ l) = l ++ (a ∷ [])

module Gen {α : Set} (mul : α → α → α) (one : α) where

  pw : α → ℕ → α
  pw ω zero = one
  pw ω (suc n) = mul ω (pw ω n)

  geo : α → ℕ → ℕ → List α
  geo ω s zero = []
  geo ω s (suc n) = pw ω s ∷ geo ω (suc s) n

  map-geo : (ω : α) (n s : ℕ) → map (mul ω) (geo ω s n) ≡ geo ω (suc s) n
  map-geo ω zero s = refl
  map-geo ω (suc n) s = cong (pw ω (suc s) ∷_) (map-geo ω n (suc s))

  geo-snoc : (ω : α) (n s : ℕ) → geo ω s (suc n) ≡ geo ω s n ++ (pw ω (s + n) ∷ [])
  geo-snoc ω zero s rewrite +-comm s zero = refl
  geo-snoc ω (suc n) s rewrite geo-snoc ω n (suc s) | +-suc s n = refl

  loop-rests : (ω : α) (k : ℕ) → pw ω (suc k) ≡ one →
    rot (geo ω zero (suc k)) ≡ map (mul ω) (geo ω zero (suc k))
  loop-rests ω k h =
    trans (cong (λ x → geo ω 1 k ++ (x ∷ [])) (sym h))
          (sym (trans (map-geo ω (suc k) zero) (geo-snoc ω k 1)))

  loop-rests-one : mul one one ≡ one → (k : ℕ) →
    rot (geo one zero (suc k)) ≡ map (mul one) (geo one zero (suc k))
  loop-rests-one h1 k = loop-rests one k (pw1 k)
    where
    pw1 : (k : ℕ) → pw one (suc k) ≡ one
    pw1 zero = h1
    pw1 (suc k) = trans (cong (mul one) (pw1 k)) h1

open Gen

rep : ℕ → ℤ → List ℤ
rep zero x = []
rep (suc n) x = x ∷ rep n x

basis0 : ℕ → List ℤ
basis0 zero = []
basis0 (suc n) = pos 1 ∷ rep n (pos 0)

head-ne : (k : ℕ) (t : List ℤ) → ¬ (pos 0 ∷ t ≡ pos 1 ∷ rep (suc k) (pos 0))
head-ne k t ()

classical-moves : (k : ℕ) → ¬ (rot (basis0 (suc (suc k))) ≡ basis0 (suc (suc k)))
classical-moves k h = head-ne k _ h

liar-instance : (rot (geo _*ℤ_ (pos 1) (negsuc 0) zero 2) ≡ map (negsuc 0 *ℤ_) (geo _*ℤ_ (pos 1) (negsuc 0) zero 2))
  × (geo _*ℤ_ (pos 1) (negsuc 0) zero 2 ≡ pos 1 ∷ negsuc 0 ∷ [])
liar-instance = loop-rests _*ℤ_ (pos 1) (negsuc 0) 1 refl , refl

carousel-instance : (rot (geo gmul g1 gi zero 4) ≡ map (gmul gi) (geo gmul g1 gi zero 4))
  × (geo gmul g1 gi zero 4 ≡ (pos 1 , pos 0) ∷ (pos 0 , pos 1) ∷ (negsuc 0 , pos 0) ∷ (pos 0 , negsuc 0) ∷ [])
carousel-instance = loop-rests gmul g1 gi 3 refl , refl

-- The converse: every resting phase is a k-th root of unity (2026-12-14, the curator's "1.")

iterL : {α : Set} → (List α → List α) → ℕ → List α → List α
iterL f zero l = l
iterL f (suc n) l = iterL f n (f l)

app-nil : {α : Set} (l : List α) → l ++ [] ≡ l
app-nil [] = refl
app-nil (a ∷ l) = cong (a ∷_) (app-nil l)

app-assoc : {α : Set} (l1 l2 l3 : List α) → (l1 ++ l2) ++ l3 ≡ l1 ++ (l2 ++ l3)
app-assoc = ++-assoc

rot-shift : {α : Set} (l1 l2 : List α) → iterL rot (length l1) (l1 ++ l2) ≡ l2 ++ l1
rot-shift [] l2 = sym (app-nil l2)
rot-shift (a ∷ l1) l2 =
  trans (cong (iterL rot (length l1)) (app-assoc l1 l2 (a ∷ [])))
        (trans (rot-shift l1 (l2 ++ (a ∷ []))) (app-assoc l2 (a ∷ []) l1))

rot-full : {α : Set} (l : List α) → iterL rot (length l) l ≡ l
rot-full l = trans (cong (iterL rot (length l)) (sym (app-nil l))) (rot-shift l [])

map-app : {α : Set} (h : α → α) (l1 l2 : List α) → map h (l1 ++ l2) ≡ map h l1 ++ map h l2
map-app h [] l2 = refl
map-app h (a ∷ l1) l2 = cong (h a ∷_) (map-app h l1 l2)

map-rot : {α : Set} (h : α → α) (l : List α) → rot (map h l) ≡ map h (rot l)
map-rot h [] = refl
map-rot h (a ∷ l) = sym (map-app h l (a ∷ []))

map-congr' : {α : Set} {h h' : α → α} → ((x : α) → h x ≡ h' x) → (l : List α) → map h l ≡ map h' l
map-congr' e [] = refl
map-congr' {h = h} {h'} e (a ∷ l) = trans (cong (_∷ map h l) (e a)) (cong (h' a ∷_) (map-congr' e l))

map-map' : {α : Set} (h h' : α → α) (l : List α) → map h (map h' l) ≡ map (λ x → h (h' x)) l
map-map' h h' [] = refl
map-map' h h' (a ∷ l) = cong (h (h' a) ∷_) (map-map' h h' l)

map-id : {α : Set} (l : List α) → map (λ x → x) l ≡ l
map-id [] = refl
map-id (a ∷ l) = cong (a ∷_) (map-id l)

iter-eq : {α : Set} (f g : List α → List α) → ((w : List α) → f (g w) ≡ g (f w)) →
  (n : ℕ) (w : List α) → f w ≡ g w → iterL f n w ≡ iterL g n w
iter-eq f g comm zero w hw = refl
iter-eq f g comm (suc n) w hw =
  trans (cong (iterL f n) hw) (iter-eq f g comm n (g w) (trans (comm w) (cong g hw)))

module Conv {α : Set} (mul : α → α → α) (one : α) where

  pwR : α → ℕ → α
  pwR c zero = one
  pwR c (suc n) = mul (pwR c n) c

  iter-scale : ((x : α) → mul one x ≡ x) → ((a b x : α) → mul a (mul b x) ≡ mul (mul a b) x) → (c : α) →
    (n : ℕ) (l : List α) → iterL (map (mul c)) n l ≡ map (mul (pwR c n)) l
  iter-scale hone hassoc c zero l = sym (trans (map-congr' hone l) (map-id l))
  iter-scale hone hassoc c (suc n) l =
    trans (iter-scale hone hassoc c n (map (mul c) l))
          (trans (map-map' (mul (pwR c n)) (mul c) l) (map-congr' (λ x → hassoc (pwR c n) c x) l))

  phase-is-root : ((x : α) → mul one x ≡ x) → ((a b x : α) → mul a (mul b x) ≡ mul (mul a b) x) →
    (c : α) (v : List α) → rot v ≡ map (mul c) v → map (mul (pwR c (length v))) v ≡ v
  phase-is-root hone hassoc c v h =
    sym (trans (sym (rot-full v))
               (trans (iter-eq rot (map (mul c)) (λ w → map-rot (mul c) w) (length v) v h)
                      (iter-scale hone hassoc c (length v) v)))

  phase-is-root-cancel : ((x : α) → mul one x ≡ x) → ((a b x : α) → mul a (mul b x) ≡ mul (mul a b) x) →
    (c x : α) (rest : List α) → ((p : α) → mul p x ≡ x → p ≡ one) →
    rot (x ∷ rest) ≡ map (mul c) (x ∷ rest) → pwR c (suc (length rest)) ≡ one
  phase-is-root-cancel hone hassoc c x rest hcancel h =
    hcancel _ (∷-injˡ (phase-is-root hone hassoc c (x ∷ rest) h))

open Conv

-- the four phases 1, i, −1, −i
data P4 : Set where
  e1 ei em emi : P4

p4mul : P4 → P4 → P4
p4mul e1 e1 = e1
p4mul e1 ei = ei
p4mul e1 em = em
p4mul e1 emi = emi
p4mul ei e1 = ei
p4mul ei ei = em
p4mul ei em = emi
p4mul ei emi = e1
p4mul em e1 = em
p4mul em ei = emi
p4mul em em = e1
p4mul em emi = ei
p4mul emi e1 = emi
p4mul emi ei = e1
p4mul emi em = ei
p4mul emi emi = em

p4-one : (x : P4) → p4mul e1 x ≡ x
p4-one e1 = refl
p4-one ei = refl
p4-one em = refl
p4-one emi = refl

p4-assoc : (a b x : P4) → p4mul a (p4mul b x) ≡ p4mul (p4mul a b) x
p4-assoc e1 e1 e1 = refl
p4-assoc e1 e1 ei = refl
p4-assoc e1 e1 em = refl
p4-assoc e1 e1 emi = refl
p4-assoc e1 ei e1 = refl
p4-assoc e1 ei ei = refl
p4-assoc e1 ei em = refl
p4-assoc e1 ei emi = refl
p4-assoc e1 em e1 = refl
p4-assoc e1 em ei = refl
p4-assoc e1 em em = refl
p4-assoc e1 em emi = refl
p4-assoc e1 emi e1 = refl
p4-assoc e1 emi ei = refl
p4-assoc e1 emi em = refl
p4-assoc e1 emi emi = refl
p4-assoc ei e1 e1 = refl
p4-assoc ei e1 ei = refl
p4-assoc ei e1 em = refl
p4-assoc ei e1 emi = refl
p4-assoc ei ei e1 = refl
p4-assoc ei ei ei = refl
p4-assoc ei ei em = refl
p4-assoc ei ei emi = refl
p4-assoc ei em e1 = refl
p4-assoc ei em ei = refl
p4-assoc ei em em = refl
p4-assoc ei em emi = refl
p4-assoc ei emi e1 = refl
p4-assoc ei emi ei = refl
p4-assoc ei emi em = refl
p4-assoc ei emi emi = refl
p4-assoc em e1 e1 = refl
p4-assoc em e1 ei = refl
p4-assoc em e1 em = refl
p4-assoc em e1 emi = refl
p4-assoc em ei e1 = refl
p4-assoc em ei ei = refl
p4-assoc em ei em = refl
p4-assoc em ei emi = refl
p4-assoc em em e1 = refl
p4-assoc em em ei = refl
p4-assoc em em em = refl
p4-assoc em em emi = refl
p4-assoc em emi e1 = refl
p4-assoc em emi ei = refl
p4-assoc em emi em = refl
p4-assoc em emi emi = refl
p4-assoc emi e1 e1 = refl
p4-assoc emi e1 ei = refl
p4-assoc emi e1 em = refl
p4-assoc emi e1 emi = refl
p4-assoc emi ei e1 = refl
p4-assoc emi ei ei = refl
p4-assoc emi ei em = refl
p4-assoc emi ei emi = refl
p4-assoc emi em e1 = refl
p4-assoc emi em ei = refl
p4-assoc emi em em = refl
p4-assoc emi em emi = refl
p4-assoc emi emi e1 = refl
p4-assoc emi emi ei = refl
p4-assoc emi emi em = refl
p4-assoc emi emi emi = refl

p4-cancel : (x p : P4) → p4mul p x ≡ x → p ≡ e1
p4-cancel e1 e1 h = refl
p4-cancel e1 ei ()
p4-cancel e1 em ()
p4-cancel e1 emi ()
p4-cancel ei e1 h = refl
p4-cancel ei ei ()
p4-cancel ei em ()
p4-cancel ei emi ()
p4-cancel em e1 h = refl
p4-cancel em ei ()
p4-cancel em em ()
p4-cancel em emi ()
p4-cancel emi e1 h = refl
p4-cancel emi ei ()
p4-cancel emi em ()
p4-cancel emi emi ()

cube-root-one : (c : P4) → pwR p4mul e1 c 3 ≡ e1 → c ≡ e1
cube-root-one e1 h = refl
cube-root-one ei ()
cube-root-one em ()
cube-root-one emi ()

p4-three-loop : (c x : P4) (rest : List P4) → length rest ≡ 2 → rot (x ∷ rest) ≡ map (p4mul c) (x ∷ rest) → c ≡ e1
p4-three-loop c x rest hl h =
  cube-root-one c (subst (λ n → pwR p4mul e1 c (suc n) ≡ e1) hl
    (phase-is-root-cancel p4mul e1 p4-one p4-assoc c x rest (λ p hp → p4-cancel x p hp) h))

-- k = 3 and k = 6 over the Eisenstein integers a + bω, ω² = −1 − ω (2026-12-14, the curator's "2.")

E : Set
E = ℤ × ℤ

emul : E → E → E
emul (a , b) (c , d) = (a *ℤ c) -ℤ (b *ℤ d) , ((a *ℤ d) +ℤ (b *ℤ c)) -ℤ (b *ℤ d)

eone ew ez6 : E
eone = pos 1 , pos 0
ew = pos 0 , pos 1
ez6 = pos 1 , pos 1

w-primitive3 : (pw emul eone ew 3 ≡ eone) × (¬ (pw emul eone ew 1 ≡ eone) × ¬ (pw emul eone ew 2 ≡ eone))
w-primitive3 = refl , (λ ()) , (λ ())

z6-primitive6 : (pw emul eone ez6 6 ≡ eone) × (¬ (pw emul eone ez6 1 ≡ eone) × (¬ (pw emul eone ez6 2 ≡ eone)
  × ¬ (pw emul eone ez6 3 ≡ eone)))
z6-primitive6 = refl , (λ ()) , (λ ()) , (λ ())

loop3-instance : (rot (geo emul eone ew zero 3) ≡ map (emul ew) (geo emul eone ew zero 3))
  × (geo emul eone ew zero 3 ≡ (pos 1 , pos 0) ∷ (pos 0 , pos 1) ∷ (negsuc 0 , negsuc 0) ∷ [])
loop3-instance = loop-rests emul eone ew 2 refl , refl

loop6-instance : rot (geo emul eone ez6 zero 6) ≡ map (emul ez6) (geo emul eone ez6 zero 6)
loop6-instance = loop-rests emul eone ez6 5 refl

step3 : Bool × (Bool × Bool) → Bool × (Bool × Bool)
step3 (a , b , c) = not b , not c , not a

odd-no-fixed : (a b c : Bool) → ¬ (step3 (a , b , c) ≡ (a , b , c))
odd-no-fixed true true true ()
odd-no-fixed true true false ()
odd-no-fixed true false true ()
odd-no-fixed true false false ()
odd-no-fixed false true true ()
odd-no-fixed false true false ()
odd-no-fixed false false true ()
odd-no-fixed false false false ()

orb6 : List (Bool × (Bool × Bool))
orb6 = (false , false , true) ∷ (true , false , true) ∷ (true , false , false)
     ∷ (true , true , false) ∷ (false , true , false) ∷ (false , true , true) ∷ []

orb6-cycle : map step3 orb6 ≡ rot orb6
orb6-cycle = refl

orb6-double : map step3 (map step3 orb6) ≡ rot (rot orb6)
orb6-double = refl

orb6-no-shorter : ¬ (rot orb6 ≡ orb6) × (¬ (rot (rot orb6) ≡ orb6) × ¬ (rot (rot (rot orb6)) ≡ orb6))
orb6-no-shorter = (λ ()) , (λ ()) , (λ ())
