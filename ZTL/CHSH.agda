-- ZTL.CHSH — the CHSH game (Clauser, Horne, Shimony, Holt 1969; game form: Cleve, Høyer, Toner, Watrous 2004) through
-- the ZTL lens. (2026-11-26, the curator, after the cake-and-drinks case: «Беремся».)
--
-- THE GAME. Alice gets a question x ∈ {0,1}, Bob a question y ∈ {0,1}; they answer a, b ∈ {0,1} without talking. They win
-- iff a ⊕ b = x ∧ y: the same answer unless both were asked question 1, then different answers.
--
-- WHAT IS PROVED HERE (all by computation, refl / decide, plus one induction):
-- (1) classical. A deterministic strategy is four pre-written answers a0 a1 b0 b1 (sealed envelopes). Every one of the 16
--     wins 1 or 3 of the 4 rounds, never 0, 2 or 4 (wins-odd); at most 3 (wins≤3), and 3 is reached. A shared-randomness
--     strategy is a weighted list of deterministic ones; its total score is at most 3/4 of its total weight
--     (mixture≤3/4). So envelopes, socks and coins tossed at the meeting win at most 3/4.
-- (2) quantum, exact, in integers. Φ⁺ unnormalised (|00⟩+|11⟩, ⟨Φ|Φ⟩ = 2). Alice: A0 = Z, A1 = X. Bob: B'0 = Z+X,
--     B'1 = Z−X, integer matrices with B'² = 2I, so Bob's real observables are B'/√2. The four correlators
--     c'_xy = ⟨Φ|A_x⊗B'_y|Φ⟩ are 2, 2, 2, −2; S' = c'00 + c'01 + c'10 − c'11 = 8; the real CHSH value is
--     S = S'/(⟨Φ|Φ⟩·√2) = 2√2, i.e. S² = S'²/(⟨Φ|Φ⟩²·2) = 64/8 = 8 > 4 = 2², the classical bound squared. With
--     P(win) = 1/2 + S/8 (a ±1 observable product equals (−1)^{xy} with probability (1 + (−1)^{xy}E)/2), quantum wins
--     with probability (2+√2)/4 ≈ 0.854. And every marginal correlator is 0: each side alone is a fair coin, whatever
--     the other side was asked — no signalling.
-- (3) THE JUDGE (zfl.run; documents and output: research/chsh/). Pre-written answers as four unverified atoms:
--     "win all four rounds" is REFUTED IF STABLE, "not all four" is EARNED IF STABLE. A played round (x=0, y=1, both
--     answers measured): "this round won" EARNED. So the CHSH bound for envelopes IS the judge's stability condition:
--     each pre-written answer one value at every place it is mentioned (in both rounds it plays in) — that is locality
--     plus pre-existing values. Proved below as chsh-stable. And it is NOT REFUTED (chsh-not-refuted): read occurrence
--     by occurrence — an answer allowed to depend on which question the partner got — all four can be won.
--
-- WHAT THIS ADDS TO ../ZTL/dilemmas/bell.py (2026-10-02). There, B4 recorded a LIMIT: "(PI ∧ OI ∧ MI) → CHSH ≤ 2 is only on
-- credit, because a propositional kernel sees PI, OI, MI as independent atoms". Written with the ANSWERS as atoms instead
-- of the premises, the kernel does see the bound: it is REFUTED IF STABLE of "win all four", and the mixture lemma carries
-- it to shared randomness. bell.py's 2√2 was a Monte-Carlo float; here it is exact.
--
-- WHERE THE QUANTUM VALUE IS FOUND. The judge's two PROPOSITIONAL readings bracket the game: stable ⇒ at most 3/4;
-- occurrence by occurrence ⇒ 4/4 (the level of a Popescu–Rohrlich box, 1994). Quantum, (2+√2)/4, lies strictly between,
-- and neither propositional reading locates it. The judge's NUMERIC FLOOR does (measured 26.11, research/chsh/): with
-- E = cos(α−β), at the CHSH angles "2.8284 ≤ S ≤ 2.8285" is EARNED (zfl.run); over ALL angles S ≤ 2.83 is checked by the
-- certificate kernel zcertify (rule proved in lean/ZCertify.lean), 2 767 237 pieces, all True; S ≤ 2√2 exactly cannot close
-- by bisection (the bound is attained). Scope: one state (Φ⁺) and coplanar measurements — not Tsirelson's theorem for
-- every state and observable; a0 = 0 by rotation invariance is an argument, not checked by the kernel.
-- NOT CLAIMED: new physics. Every physical number here is textbook.
-- Lean twin: ../ZTL/lean/CHSH.lean (18 names, zero axioms).
module ZTL.CHSH where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; z≤n; s≤s; subst)
open import Prelude.NatRing using (*-comm; *-distribˡ; +-mono; *-mono-l)
open import Prelude.Int
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide; refute)
open import ZTL.ZRead using (refutedR; stableT; stableF)
open import ZTL.ZTopology using (earned; forced-sub-earned)

------------------------------------------------------------------------
-- (1) Classical strategies

record Strat : Set where
  constructor strat
  field
    a0 a1 b0 b1 : Bool
open Strat

ans : Bool → Bool → Bool → Bool
ans false p _ = p
ans true _ q = q

-- Round (x, y) is won iff a_x ⊕ b_y = x ∧ y.
won : Strat → Bool → Bool → Bool
won s x y = (ans x (a0 s) (a1 s) !=B ans y (b0 s) (b1 s)) ==B (x && y)

one : Bool → ℕ
one true = 1
one false = 0

wins : Strat → ℕ
wins s = one (won s false false) + one (won s false true) + one (won s true false) + one (won s true true)

private
  oddW : ℕ → Bool
  oddW zero = false
  oddW (suc zero) = true
  oddW (suc (suc zero)) = false
  oddW (suc (suc (suc zero))) = true
  oddW (suc (suc (suc (suc _)))) = false

-- Every deterministic strategy wins 1 or 3 rounds: never 0, 2, or 4.
wins-odd : (p q r t : Bool) → oddW (wins (strat p q r t)) ≡ true
wins-odd = decide

-- At most 3…
wins≤3 : (p q r t : Bool) → wins (strat p q r t) ≤ 3
wins≤3 = decide

-- …and 3 is reached (always answer 0).
three-reached : wins (strat false false false false) ≡ 3
three-reached = refl

wins≤3' : (s : Strat) → wins s ≤ 3
wins≤3' (strat p q r t) = wins≤3 p q r t

-- Shared randomness: a weighted list of deterministic strategies.
weight score : List (ℕ × Strat) → ℕ
weight [] = 0
weight ((w , _) ∷ m) = w + weight m
score [] = 0
score ((w , s) ∷ m) = w * wins s + score m

-- Total score ≤ 3 · total weight: shared randomness wins at most 3/4 of the rounds.
mixture≤3/4 : (m : List (ℕ × Strat)) → score m ≤ 3 * weight m
mixture≤3/4 [] = z≤n
mixture≤3/4 ((w , s) ∷ m) =
  subst (λ k → w * wins s + score m ≤ k) (sym (*-distribˡ 3 w (weight m)))
    (+-mono (subst (λ k → w * wins s ≤ k) (*-comm w 3) (*-mono-l w (wins≤3' s))) (mixture≤3/4 m))

------------------------------------------------------------------------
-- (2) Quantum, exact

-- 2×2 integer matrices, indexed by Bool (false = 0, true = 1).
M : Set
M = Bool → Bool → ℤ

z1 m1 z0 : ℤ
z1 = pos 1
m1 = negsuc 0
z0 = pos 0

Id Zm Xm : M
Id false false = z1
Id false true = z0
Id true false = z0
Id true true = z1
Zm false false = z1
Zm false true = z0
Zm true false = z0
Zm true true = m1
Xm false false = z0
Xm false true = z1
Xm true false = z1
Xm true true = z0

_⊞_ _⊟_ _⊠_ : M → M → M
(A ⊞ B) i j = A i j +ℤ B i j
(A ⊟ B) i j = A i j -ℤ B i j
(A ⊠ B) i j = A i false *ℤ B false j +ℤ A i true *ℤ B true j

-- Bob's integer observables: √2 times the real ones.
B0' B1' : M
B0' = Zm ⊞ Xm
B1' = Zm ⊟ Xm

two : M → M
two A i j = A i j +ℤ A i j

private
  sumB : (Bool → ℤ) → ℤ
  sumB f = f false +ℤ f true

  -- Φ⁺ unnormalised.
  phi : Bool → Bool → ℤ
  phi false false = z1
  phi false true = z0
  phi true false = z0
  phi true true = z1

-- ⟨Φ|A⊗B|Φ⟩.
corr : M → M → ℤ
corr A B = sumB λ i → sumB λ j → sumB λ k → sumB λ l → phi i j *ℤ A i k *ℤ B j l *ℤ phi k l

-- ⟨Φ|Φ⟩ = 2.
norm-phi : corr Id Id ≡ pos 2
norm-phi = refl

-- B'² = 2I: Bob's real observables are B'/√2, with eigenvalues ±1.
B0'-sq : (i j : Bool) → (B0' ⊠ B0') i j ≡ two Id i j
B0'-sq false false = refl
B0'-sq false true = refl
B0'-sq true false = refl
B0'-sq true true = refl
B1'-sq : (i j : Bool) → (B1' ⊠ B1') i j ≡ two Id i j
B1'-sq false false = refl
B1'-sq false true = refl
B1'-sq true false = refl
B1'-sq true true = refl

-- The four correlators.
corr-00 : corr Zm B0' ≡ pos 2
corr-00 = refl
corr-01 : corr Zm B1' ≡ pos 2
corr-01 = refl
corr-10 : corr Xm B0' ≡ pos 2
corr-10 = refl
corr-11 : corr Xm B1' ≡ negsuc 1
corr-11 = refl

S' : ℤ
S' = corr Zm B0' +ℤ corr Zm B1' +ℤ corr Xm B0' -ℤ corr Xm B1'

-- S' = 8, and S² = S'²/(⟨Φ|Φ⟩²·2) = 64/8 = 8: S = 2√2.
S'-is-8 : S' ≡ pos 8
S'-is-8 = refl

tsirelson : S' *ℤ S' ≡ pos 8 *ℤ (corr Id Id *ℤ corr Id Id *ℤ pos 2)
tsirelson = refl

-- No signalling: every one-sided correlator is 0 — each side alone is a fair coin.
marginals : (corr Zm Id ≡ z0) × (corr Xm Id ≡ z0) × (corr Id B0' ≡ z0) × (corr Id B1' ≡ z0)
marginals = refl , (refl , (refl , refl))

------------------------------------------------------------------------
-- (3) The ZTL reading (measured with zfl.run, 26.11: research/chsh/judge_output.txt)

-- Atoms: 0 = a0, 1 = a1, 2 = b0, 3 = b1 (pre-written answers).
allFour : Fm
allFour = conj (conj (conj (neg (xor (atom 0) (atom 2))) (neg (xor (atom 0) (atom 3))))
                     (neg (xor (atom 1) (atom 2))))
               (xor (atom 1) (atom 3))

unverified : ℕ → V
unverified _ = Z

private
  four : (p q r t : Bool) →
    ((not (p !=B r) && not (p !=B t)) && not (q !=B r)) && (q !=B t) ≡ false
  four = decide

-- REFUTED IF STABLE: false in every cleaning — each pre-written answer one value in both rounds it plays in.
chsh-stable : stableF unverified allFour
chsh-stable c _ = four (c 0) (c 1) (c 2) (c 3)

-- "Not all four": EARNED IF STABLE — the CHSH bound for envelopes, as the judge's disposition.
chsh-bound-stable : stableT unverified (neg allFour)
chsh-bound-stable c h = cong not (chsh-stable c h)

-- …and NOT refuted: occurrence by occurrence (an answer may depend on the partner's question) all four can be won.
chsh-not-refuted : ¬ refutedR unverified allFour
chsh-not-refuted ()

-- A played round, x = 0, y = 1: a0 and b1 measured (both 1), a1 and b0 never asked.
played : ℕ → V
played zero = T
played (suc zero) = Z
played (suc (suc zero)) = Z
played (suc (suc (suc _))) = T

-- "This round was won" (a0 ⊕ b1 = 0 = 0 ∧ 1): EARNED.
round-earned : earned (neg (xor (atom 0) (atom 3))) played
round-earned = forced-sub-earned {neg (xor (atom 0) (atom 3))} {played} refl

-- THE THEOREM. Envelopes win at most 3/4 (every strategy 1 or 3 rounds; mixtures ≤ 3/4); the singlet with the CHSH
-- settings has S² = 8, so S = 2√2 > 2 and quantum wins with (2+√2)/4, with no signalling; and the judge reads the
-- envelope bound exactly as stability: "all four" is REFUTED IF STABLE, not REFUTED, and a played round is EARNED.
chsh-verdict :
  -- classical
  ((p q r t : Bool) → wins (strat p q r t) ≤ 3) × ((m : List (ℕ × Strat)) → score m ≤ 3 * weight m) ×
  -- quantum
  (S' ≡ pos 8) × (S' *ℤ S' ≡ pos 8 *ℤ (corr Id Id *ℤ corr Id Id *ℤ pos 2)) ×
  (corr Zm Id ≡ z0) × (corr Id B0' ≡ z0) × (corr Id B1' ≡ z0) ×
  -- the judge
  stableF unverified allFour × stableT unverified (neg allFour) × ¬ refutedR unverified allFour ×
  earned (neg (xor (atom 0) (atom 3))) played
chsh-verdict =
  wins≤3 , (mixture≤3/4 , (S'-is-8 , (tsirelson , (refl , (refl , (refl ,
  (chsh-stable , (chsh-bound-stable , (chsh-not-refuted , round-earned)))))))))
