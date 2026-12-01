-- ZTL.ZContract — contractors: a sound contractor never loses a solution (composition and iteration keep it), an empty
-- contracted box excludes every solution (the HC4 FAILS leaf), and the projection rules for +, −, monotone and
-- antitone inverses and two-argument corners, over any ordered ring / order given by their laws.
-- Twin of ../ZTL/lean/ZContract.lean (Logik2, 2026-11-28). Lean's O.trans / V.refl are ZCertify's le-trans / le-refl.
module ZTL.ZContract where

open import Prelude.Base
open import ZTL.ZCertify using (Ord; Point; Box; InBox)
open import ZTL.ZMin using (Problem)
open Problem
open import ZTL.ZLP using (ORing)

module _ {α : Set} where
  Sound : Ord α → (Point α → Set) → (Box α → Box α) → Set
  Sound O Sol N = (B : Box α) (p : Point α) → InBox O B p → Sol p → InBox O (N B) p

  sound-comp : (O : Ord α) (Sol : Point α → Set) (N1 N2 : Box α → Box α) → Sound O Sol N1 → Sound O Sol N2 → Sound O Sol (λ B → N2 (N1 B))
  sound-comp O Sol N1 N2 h1 h2 B p hp hs = h2 (N1 B) p (h1 B p hp hs) hs

  iter : (Box α → Box α) → ℕ → Box α → Box α
  iter N zero B = B
  iter N (suc k) B = N (iter N k B)

  sound-iter : (O : Ord α) (Sol : Point α → Set) (N : Box α → Box α) → Sound O Sol N → (k : ℕ) → Sound O Sol (iter N k)
  sound-iter O Sol N h zero B p hp _ = hp
  sound-iter O Sol N h (suc k) B p hp hs = h (iter N k B) p (sound-iter O Sol N h k B p hp hs) hs

  empty-no-point : (O : Ord α) {B : Box α} {j : ℕ} → ¬ Ord.le O (fst (B j)) (snd (B j)) → (p : Point α) → ¬ InBox O B p
  empty-no-point O {B} {j} he p hp = he (Ord.le-trans O (fst (hp j)) (snd (hp j)))

  contract-empty-sound : (O : Ord α) (Sol : Point α → Set) (N : Box α → Box α) → Sound O Sol N → {B : Box α} {j : ℕ} →
                         ¬ Ord.le O (fst (N B j)) (snd (N B j)) → (p : Point α) → InBox O B p → ¬ Sol p
  contract-empty-sound O Sol N hN {B} {j} he p hp hs = empty-no-point O {N B} {j} he p (hN B p hp hs)

  hc4-fails : {β δ : Set} (O : Ord α) (P : Problem α β δ) (i : ℕ) (d : δ) (N : Box α → Box α) → Sound O (λ x → meets P i x d) N →
              {B : Box α} {j : ℕ} → ¬ Ord.le O (fst (N B j)) (snd (N B j)) → (x : Point α) → InBox O B x → ¬ meets P i x d
  hc4-fails O P i d N hN {B} {j} he = contract-empty-sound O (λ x → meets P i x d) N hN {B} {j} he

transp : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
transp P refl p = p

module _ {α : Set} (R : ORing α) where
  open ORing R

  transp2 : (P : α → α → Set) {a b c d : α} → a ≡ b → c ≡ d → P a c → P b d
  transp2 P refl refl p = p

  In : α → α → α → Set
  In lo hi a = le lo a × le a hi

  add-le-add' : {a b c d : α} → le a b → le c d → le (add a c) (add b d)
  add-le-add' {a} {b} {c} {d} h1 h2 = le-trans (add-le-add-left a h2) (transp2 le (add-comm d a) (add-comm d b) (add-le-add-left d h1))

  zero-add' : (a : α) → add zr a ≡ a
  zero-add' a = trans (add-comm zr a) (add-zero a)

  neg-anti : {a b : α} → le a b → le (neg b) (neg a)
  neg-anti {a} {b} h = transp2 le e1 e2 (add-le-add-left (add (neg a) (neg b)) h)
    where
    e1 : add (add (neg a) (neg b)) a ≡ neg b
    e1 = trans (add-comm (add (neg a) (neg b)) a) (trans (sym (add-assoc a (neg a) (neg b))) (trans (cong (λ q → add q (neg b)) (add-neg a)) (zero-add' (neg b))))
    e2 : add (add (neg a) (neg b)) b ≡ neg a
    e2 = trans (add-assoc (neg a) (neg b) b) (trans (cong (add (neg a)) (add-comm (neg b) b)) (trans (cong (add (neg a)) (add-neg b)) (add-zero (neg a))))

  cancel-add : (a b : α) → add (add a b) (neg b) ≡ a
  cancel-add a b = trans (add-assoc a b (neg b)) (trans (cong (add a) (add-neg b)) (add-zero a))

  cancel-sub : (a b : α) → add (add a (neg b)) b ≡ a
  cancel-sub a b = trans (add-assoc a (neg b) b) (trans (cong (add a) (add-comm (neg b) b)) (trans (cong (add a) (add-neg b)) (add-zero a)))

  add-proj : {a b z zl zh bl bh : α} → z ≡ add a b → In zl zh z → In bl bh b → In (add zl (neg bh)) (add zh (neg bl)) a
  add-proj {a} {b} {z} {zl} {zh} {bl} {bh} hz hzi hbi =
    transp (In (add zl (neg bh)) (add zh (neg bl))) (trans (cong (λ q → add q (neg b)) hz) (cancel-add a b))
      (add-le-add' (fst hzi) (neg-anti (snd hbi)) , add-le-add' (snd hzi) (neg-anti (fst hbi)))

  sub-proj-left : {a b z zl zh bl bh : α} → z ≡ add a (neg b) → In zl zh z → In bl bh b → In (add zl bl) (add zh bh) a
  sub-proj-left {a} {b} {z} {zl} {zh} {bl} {bh} hz hzi hbi =
    transp (In (add zl bl) (add zh bh)) (trans (cong (λ q → add q b) hz) (cancel-sub a b))
      (add-le-add' (fst hzi) (fst hbi) , add-le-add' (snd hzi) (snd hbi))

  sub-proj-right : {a b z al ah zl zh : α} → z ≡ add a (neg b) → In al ah a → In zl zh z → In (add al (neg zh)) (add ah (neg zl)) b
  sub-proj-right {a} {b} {z} {al} {ah} {zl} {zh} hz hai hzi =
    add-proj {b} {z} {a} (sym (trans (cong (add b) hz) (trans (add-comm b (add a (neg b))) (cancel-sub a b)))) hai hzi

module _ {α β γ : Set} where
  inv-proj : (O : Ord α) (W : Ord β) (g : β → α) {zl zh z : β} {lo hi a : α} →
    ((u v : β) → Ord.le W zl u → Ord.le W u v → Ord.le W v zh → Ord.le O (g u) (g v)) →
    a ≡ g z → Ord.le W zl z → Ord.le W z zh → Ord.le O lo (g zl) → Ord.le O (g zh) hi → Ord.le O lo a × Ord.le O a hi
  inv-proj O W g {zl} {zh} {z} {lo} {hi} mono ha hz1 hz2 hlo hhi =
    transp (λ q → Ord.le O lo q × Ord.le O q hi) (sym ha)
      (Ord.le-trans O hlo (mono zl z (Ord.le-refl W zl) hz1 hz2) , Ord.le-trans O (mono z zh hz1 hz2 (Ord.le-refl W zh)) hhi)

  inv-proj-anti : (O : Ord α) (W : Ord β) (g : β → α) {zl zh z : β} {lo hi a : α} →
    ((u v : β) → Ord.le W zl u → Ord.le W u v → Ord.le W v zh → Ord.le O (g v) (g u)) →
    a ≡ g z → Ord.le W zl z → Ord.le W z zh → Ord.le O lo (g zh) → Ord.le O (g zl) hi → Ord.le O lo a × Ord.le O a hi
  inv-proj-anti O W g {zl} {zh} {z} {lo} {hi} anti ha hz1 hz2 hlo hhi =
    transp (λ q → Ord.le O lo q × Ord.le O q hi) (sym ha)
      (Ord.le-trans O hlo (anti z zh hz1 hz2 (Ord.le-refl W zh)) , Ord.le-trans O (anti zl z (Ord.le-refl W zl) hz1 hz2) hhi)

  corner2 : (O : Ord α) (W : Ord β) (U : Ord γ) (g : β → γ → α) {zl zh z : β} {bl bh b bmin bmax : γ} {lo hi a : α} →
    ((c : γ) → Ord.le U bl c → Ord.le U c bh → (u v : β) → Ord.le W zl u → Ord.le W u v → Ord.le W v zh → Ord.le O (g u c) (g v c)) →
    ((u : β) → Ord.le W zl u → Ord.le W u zh → (c : γ) → Ord.le U bl c → Ord.le U c bh → Ord.le O (g u bmin) (g u c)) →
    ((u : β) → Ord.le W zl u → Ord.le W u zh → (c : γ) → Ord.le U bl c → Ord.le U c bh → Ord.le O (g u c) (g u bmax)) →
    Ord.le U bl bmin × Ord.le U bmin bh → Ord.le U bl bmax × Ord.le U bmax bh →
    a ≡ g z b → Ord.le W zl z → Ord.le W z zh → Ord.le U bl b → Ord.le U b bh →
    Ord.le O lo (g zl bmin) → Ord.le O (g zh bmax) hi → Ord.le O lo a × Ord.le O a hi
  corner2 O W U g {zl} {zh} {z} {bl} {bh} {b} {bmin} {bmax} {lo} {hi} monoZ minB maxB hmin hmax ha hz1 hz2 hb1 hb2 hlo hhi =
    transp (λ q → Ord.le O lo q × Ord.le O q hi) (sym ha)
      (Ord.le-trans O hlo (Ord.le-trans O l1 l2) , Ord.le-trans O (Ord.le-trans O u1 u2) hhi)
    where
    l1 = monoZ bmin (fst hmin) (snd hmin) zl z (Ord.le-refl W zl) hz1 hz2
    l2 = minB z hz1 hz2 b hb1 hb2
    u1 = maxB z hz1 hz2 b hb1 hb2
    u2 = monoZ bmax (fst hmax) (snd hmax) z zh hz1 hz2 (Ord.le-refl W zh)
