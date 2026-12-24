import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Option

/-!
# Three paired reading times: what can ranks and follow-up tests establish?

Source: Mark Bittman, MathOverflow 10958, "ANOVA analysis with no
homogeneity of variances".
https://mathoverflow.net/questions/10958/anova-analysis-with-no-homogeneity-of-variances

Use one prespecified time summary per user and interface. The three
observations from one user form a single block. The question has two
different answers depending on the null hypothesis.

* For arithmetic means, ranking, transforming, or switching to Friedman
  cannot give a powerful distribution-free finite-sample test based just
  on equality of means. Even on the class of arbitrary finitely supported
  nonnegative triplets, allowing unequal variances and no common time cap,
  ANY randomized test of n independent users controlling size at α on the
  equal-means null has power at most α at EVERY law in this class. This is
  a paired version of the contamination argument of Bahadur and Savage,
  "The Nonexistence of Certain Statistical Procedures in Nonparametric
  Problems" (1956). Each law here has finite moments of every order.
* For a randomization or exchangeability null, retain the user blocks.
  For example, use the sum of the squared column sums of within-user
  midranks (Friedman ordering), permuting the three labels within each
  user when the null permits those permutations. The result below holds
  for every statistic, includes ties, and permits repeated scores. Label
  each randomization orbit by a representative. Equal mass within each
  orbit gives an exact finite reference distribution. See Hemerik and
  Goeman, "Exact testing with random permutations", Theorem 1,
  doi:10.1007/s11749-017-0571-1. A variance discrepancy does not justify
  exchangeability. No preliminary transformation is required by this test.
* For follow-up comparisons compatible with unequal variances, a different
  target is whether either UI wins more often in a paired comparison.
  For each pair record only win, loss, or tie per user. Conditional on the
  tie positions, independent fair non-tied signs give equal probabilities
  within that pair's sign patterns. Use the absolute win-loss imbalance as
  score. Equivalently take the joint finite table of all signs and group
  outcomes for each test by its marginal sign pattern, using the marginal
  probabilities for that test. The second conclusion allows a different
  observation map and orbit partition per comparison. With three pairs use
  β = α/3. This controls the chance of any false rejection even if only
  some pair nulls hold, without independence between the comparisons.
  It also covers a single omnibus test at β = α.
-/

-- Credit: @fallen-blossom

open scoped Classical
open Finset

namespace OMA.S_mo_10958

abbrev Times := Fin 3 → ℝ

def Law {Ω : Type} [Fintype Ω] (w : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

noncomputable def power {n : ℕ} (test : (Fin n → Times) → ℝ)
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times) : ℝ :=
  ∑ s : Fin n → Ω, (∏ i, w (s i)) * test (fun i => t (s i))

noncomputable def mass {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ x, if A x then w x else 0

def Reject {S : Type} [Fintype S] (block : S → S) (score : S → ℝ)
    (β : ℝ) (x : S) : Prop :=
  let B := univ.filter (fun y => block y = block x)
  ((B.filter fun y => score x ≤ score y).card : ℝ) ≤ β * B.card

theorem main :
    (∀ (n : ℕ) (test : (Fin n → Times) → ℝ) (α : ℝ), 0 ≤ α →
      (∀ s, 0 ≤ test s ∧ test s ≤ 1) →
      (∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) →
        (∀ i j, ∑ x, w x * t x i = ∑ x, w x * t x j) → power test w t ≤ α) →
      ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) → power test w t ≤ α) ∧
    (∀ (Ω S ι : Type) [Fintype Ω] [Fintype S] [Fintype ι]
      (w : Ω → ℝ) (obs : ι → Ω → S) (block : ι → S → S) (score : ι → S → ℝ)
      (I : Finset ι) (β : ℝ), Law w → 0 ≤ β →
      (∀ i ∈ I, ∀ x y, block i x = block i y →
        mass w (fun a => obs i a = x) = mass w (fun a => obs i a = y)) →
      mass w (fun a => ∃ i ∈ I, Reject (block i) (score i) β (obs i a)) ≤
        I.card * β) := by
  sorry

end OMA.S_mo_10958

