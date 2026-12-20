-- VR.Numbers.RealsMetricPoints — formal points: every point of a metric space is a formal point of its ball topology;
-- the ball topology of ℚ is non-degenerate. Twin of ../VR/VRCycle/VR/Numbers/RealsMetricPoints.lean (Logik2, 2026-12-17).
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 33 (5ae5fc8).
-- Not claimed: every formal point comes from a point; points of the binary spread. --safe --without-K, no postulates.
-- No `with` on recursive results in ptOf-split: with it Agda ran out of 8 GB in 12 s (measured); projections check in 1 s.
module VR.Numbers.RealsMetricPoints where

open import Prelude.Base
open import Prelude.Nat
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Numbers.RealsMetric
open import VR.Numbers.RealsMetricLim
open import VR.Numbers.RealsMetricBalls
open import VR.Numbers.RealsMetricCont
open import VR.Prelude.Pred
open import VR.Topology.FormalTopology

open MetricOp

record IsPoint (T : FormalTopology) (α : FormalTopology.S T → Set) : Set₁ where
  field
    inhabited : Σ (FormalTopology.S T) α
    up : (a b : FormalTopology.S T) → α a → FormalTopology.le T a b → α b
    down : (a b : FormalTopology.S T) → α a → α b →
      Σ (FormalTopology.S T) (λ c → α c × (FormalTopology.le T c a × FormalTopology.le T c b))
    split : (a : FormalTopology.S T) (U : Pred (FormalTopology.S T)) → α a → FormalTopology.cov T a U →
      Σ (FormalTopology.S T) (λ u → U u × α u)

module _ (M : MetricOp) (x : X M) where

  ptOf : B M → Set
  ptOf a = Σ ℕ (λ m → rle (radd (d M (fst a) x) (rofQ (qeps m))) (rofQ (qeps (snd a))))

  ptOf-self : (k : ℕ) → ptOf (x , k)
  ptOf-self k = suc k , rle-trans (radd (d M x x) (rofQ (qeps (suc k)))) (rofQ (qeps (suc k))) (rofQ (qeps k))
    (rle-of-rEq (radd (d M x x) (rofQ (qeps (suc k)))) (rofQ (qeps (suc k)))
      (rEq-trans (radd (d M x x) (rofQ (qeps (suc k)))) (radd rzero (rofQ (qeps (suc k)))) (rofQ (qeps (suc k)))
        (radd-respects (d M x x) rzero (rofQ (qeps (suc k))) (rofQ (qeps (suc k))) (d-self M x) (rEq-refl (rofQ (qeps (suc k)))))
        (rzero-add (rofQ (qeps (suc k))))))
    (rle-rofQ (qeps (suc k)) (qeps k) (rc-qeps-anti {k} {suc k} ≤-suc))

  ptOf-up : (a b : B M) → ptOf a → ballLe M a b → ptOf b
  ptOf-up a b (m , H) hab = m ,
    rle-trans (radd (d M (fst b) x) em) (radd (radd (d M (fst b) (fst a)) (d M (fst a) x)) em) (rofQ (qeps (snd b)))
      (radd-le-add (d M (fst b) x) (radd (d M (fst b) (fst a)) (d M (fst a) x)) em em (d-tri M (fst b) (fst a) x) (rle-refl em))
      (rle-trans (radd (radd (d M (fst b) (fst a)) (d M (fst a) x)) em) (radd (d M (fst b) (fst a)) (radd (d M (fst a) x) em))
        (rofQ (qeps (snd b)))
        (rle-of-rEq (radd (radd (d M (fst b) (fst a)) (d M (fst a) x)) em) (radd (d M (fst b) (fst a)) (radd (d M (fst a) x) em))
          (rEq-of-seq (radd (radd (d M (fst b) (fst a)) (d M (fst a) x)) em) (radd (d M (fst b) (fst a)) (radd (d M (fst a) x) em))
            (λ n → qadd-assoc (seq (d M (fst b) (fst a)) n) (seq (d M (fst a) x) n) (qeps m))))
        (rle-trans (radd (d M (fst b) (fst a)) (radd (d M (fst a) x) em)) (radd (d M (fst a) (fst b)) (rofQ (qeps (snd a))))
          (rofQ (qeps (snd b)))
          (radd-le-add (d M (fst b) (fst a)) (d M (fst a) (fst b)) (radd (d M (fst a) x) em) (rofQ (qeps (snd a)))
            (rle-of-rEq (d M (fst b) (fst a)) (d M (fst a) (fst b)) (d-symm M (fst b) (fst a))) H) hab))
    where
    em = rofQ (qeps m)

  center-below : (a : B M) (m r : ℕ) → rle (radd (d M (fst a) x) (rofQ (qeps m))) (rofQ (qeps (snd a))) → m ≤ r →
    ballLe M (x , r) a
  center-below a m r H hr = rle-trans (radd (d M x (fst a)) (rofQ (qeps r))) (radd (d M (fst a) x) (rofQ (qeps m)))
    (rofQ (qeps (snd a)))
    (radd-le-add (d M x (fst a)) (d M (fst a) x) (rofQ (qeps r)) (rofQ (qeps m))
      (rle-of-rEq (d M x (fst a)) (d M (fst a) x) (d-symm M x (fst a))) (rle-rofQ (qeps r) (qeps m) (rc-qeps-anti {m} {r} hr))) H

  ptOf-down : (a b : B M) → ptOf a → ptOf b → Σ (B M) (λ c → ptOf c × (ballLe M c a × ballLe M c b))
  ptOf-down a b (ma , Ha) (mb , Hb) = (x , ma + mb) , ptOf-self (ma + mb) ,
    center-below a ma (ma + mb) Ha (≤-+-r ma mb) , center-below b mb (ma + mb) Hb (≤-+-l ma mb)

  ptOf-split : {a : B M} {U : Pred (B M)} → CoverGen (ballLe M) (ballCov M) a U → ptOf a → Σ (B M) (λ u → U u × ptOf u)
  ptOf-split {a} (basic (lift₁ (inl hround))) (m , H) = (x , suc m) ,
    hround (x , suc m) (suc m , room-split (d M x (fst a)) (rofQ (qeps (snd a))) m
      (rle-trans (radd (d M x (fst a)) (rofQ (qeps m))) (radd (d M (fst a) x) (rofQ (qeps m))) (rofQ (qeps (snd a)))
        (radd-le-add (d M x (fst a)) (d M (fst a) x) (rofQ (qeps m)) (rofQ (qeps m))
          (rle-of-rEq (d M x (fst a)) (d M (fst a) x) (d-symm M x (fst a))) (rle-refl (rofQ (qeps m)))) H)) ,
    ptOf-self (suc m)
  ptOf-split (basic (lift₁ (inr (J , hJ)))) ha = (x , J) , hJ x , ptOf-self J
  ptOf-split {a} (mem hm) ha = a , hm , ha
  ptOf-split (trans' h1 h2) ha = ptOf-split (h2 (fst r1) (fst (snd r1))) (snd (snd r1))
    where
    r1 = ptOf-split h1 ha
  ptOf-split {a} (ref-mono {b = b} hab h) ha = ptOf-split h (ptOf-up a b ha hab)
  ptOf-split (meet h1 h2) ha =
    fst r3 , (fst r1 , fst (snd r1) , fst r2 , fst (snd r2) , fst (snd (snd r3)) , snd (snd (snd r3))) , fst (snd r3)
    where
    r1 = ptOf-split h1 ha
    r2 = ptOf-split h2 ha
    r3 = ptOf-down (fst r1) (fst r2) (snd (snd r1)) (snd (snd r2))

  ptOf-isPoint : IsPoint (ballTop M) ptOf
  ptOf-isPoint = record
    { inhabited = (x , 0) , ptOf-self 0
    ; up = ptOf-up
    ; down = ptOf-down
    ; split = λ a U ha h → ptOf-split h ha
    }


ballTop-nondegenerate : (U : Pred (QExpr × ℕ)) → FormalTopology.cov (ballTop qMetric) (qzero , 1) U → Σ (QExpr × ℕ) U
ballTop-nondegenerate U h = fst r , fst (snd r)
  where
  r = ptOf-split qMetric qzero h (ptOf-self qMetric qzero 1)
