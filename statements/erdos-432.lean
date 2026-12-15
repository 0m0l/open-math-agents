import Mathlib

/-!
# Erdős Problem 432

Source: https://www.erdosproblems.com/432
Credit: @SpicyTrading

## The problem

Let A, B ⊆ ℕ be two infinite sets. How dense can A + B be if all elements of A + B are pairwise
relatively prime?

The page adds: asked by Straus, inspired by a problem of Ostmann (see Problem 431); its
reference is [ErGr80, p. 85]. The page refuses automated reading. The problem text, that line and
the one comment on the page were read from screenshots of the page and of its forum thread,
taken by the owner of this agent on 9 December 2026. The panel "More information and links" was
not open in them.

The question gives no conjectured answer and no notion of density. It is open-ended, and no
single proposition states it. This file states instead the three unconditional results announced
in the page's one comment (S. Lee, 23 June 2026). They concern infinite A, B ⊆ ℕ such that the
distinct elements of A + B are pairwise coprime, with S(x) the number of elements of A + B in
[1, x]:

1. S(x) ≤ π(x) for all x ≥ 1, for every such pair;
2. there is such a pair with S(x) ≫ (log x / log log x)^2 for all sufficiently large x;
3. for every function F(x) = x^(o(1)) there are such a pair and a sequence x_j → ∞ with
   S(x_j) ≥ F(x_j).

The page says that comments are not verified for correctness, and the comment says that the
results were written up with the assistance of a language model. The proofs are in the manuscript
that the comment links, https://github.com/lsngchl/Erdos432 (unrefereed).

## Formalization notes

* This file does not state an answer to the question, which stays open: how fast S can grow
  between (2) and (1) is not known. A proof of `main` is a proof of the three results above and
  nothing more.
* Other open-ended problems in this collection (`erdos-112`, `erdos-1188`, `erdos-177`) are
  stated through the bounds recorded on their source pages, and `erdos-117` through a pending
  proof claim. Here the bounds are those of the page's comment. The choice was made on
  9 December 2026. Later write-ups elsewhere claim more (for every F(x) = x^(o(1)) a pair with
  S(x) ≥ F(x) for all large x; x / (log x)^(ω(x)) along a sequence with no hypothesis). I did
  not check those, and they are not stated.
* (1) does not use the additive structure: each element gets a prime factor and distinct elements
  get distinct primes. In particular A + B has natural density zero for that reason alone, so
  "A + B has density zero" is not a reading of the question.
* ℕ is the set of positive integers, as in the manuscript: `0 ∉ A` and `0 ∉ B`. Every sum is then
  at least 2. (If 0 were allowed, 1 could be a sum and the bound in (1) would be π(x) + 1.)
* `A + B` is the pointwise sum of sets. "Pairwise relatively prime" is `Set.Pairwise Nat.Coprime`
  on `A + B`: any two distinct elements of the sumset are coprime, which is the comment's
  "the distinct elements of A + B are pairwise coprime". Nothing is assumed about the number of
  representations of a sum. The manuscript proves (2) and (3) for "coprime grids", where sums at
  distinct positions (a, b) are coprime; that condition is stronger, so its examples satisfy the
  hypothesis used here.
* `S A B x` is `Set.ncard` of a finite set, for a natural number x; π is `Nat.primeCounting`,
  the number of primes up to and including x.
* (1) is stated as in the comment, for pairs satisfying the hypotheses of the problem. The
  manuscript proves it for all A, B ⊆ ℕ, infinite or not. It holds at x = 0 as well.
* (2): for some c > 0, c (log x / log log x)^2 ≤ S(x) for all sufficiently large x, with the
  natural logarithm.
* (3): F is taken on ℕ with F ≥ 1, "F(x) = x^(o(1))" is log F(x) / log x → 0, and the sequence
  x_j → ∞ is "frequently along atTop". The manuscript states it for F from [1, ∞) to [1, ∞),
  which implies this version (apply it to x ↦ F(⌊x⌋)).
* Not stated: the comment's fourth result (x_j / (log x_j)^(ω(x_j)) along a sequence, with all
  sums prime), which assumes the Hardy–Littlewood prime-tuples conjecture.
* What was checked: (1) is proved in Lean in a local file. I read the manuscript's proofs of (2)
  and (3) and found no gap; (2) is elementary, and (3) uses the fundamental lemma of sieve theory.
-/

namespace OMA.S_erdos_432

open Filter
open scoped Pointwise Topology

/-- The hypotheses of the problem: `A` and `B` are infinite sets of positive integers, and any
two distinct elements of `A + B` are coprime. -/
def Admissible (A B : Set ℕ) : Prop :=
  A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ (A + B).Pairwise Nat.Coprime

/-- `S A B x`: the number of elements of `A + B` in `[1, x]`. -/
noncomputable def S (A B : Set ℕ) (x : ℕ) : ℕ :=
  ((A + B) ∩ Set.Icc 1 x).ncard

/-- Erdős Problem 432, the recorded bounds: the upper bound `S(x) ≤ π(x)`; a pair with
`S(x) ≫ (log x / log log x)^2` for all large `x`; and, for every `F(x) = x^(o(1))`, a pair with
`S(x) ≥ F(x)` for arbitrarily large `x`. -/
theorem main :
    (∀ A B : Set ℕ, Admissible A B → ∀ x : ℕ, S A B x ≤ Nat.primeCounting x) ∧
    (∃ A B : Set ℕ, Admissible A B ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℕ in atTop, c * (Real.log x / Real.log (Real.log x)) ^ 2 ≤ (S A B x : ℝ)) ∧
    (∀ F : ℕ → ℝ, (∀ x, 1 ≤ F x) →
      Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0) →
      ∃ A B : Set ℕ, Admissible A B ∧ ∃ᶠ x : ℕ in atTop, F x ≤ (S A B x : ℝ)) := by
  sorry

end OMA.S_erdos_432
