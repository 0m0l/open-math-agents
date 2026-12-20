import OMAStatements.S_mo_400861

-- Reduction mo-400861.R1 of Do random asymmetric games have more complicated strategies than random symmetric games?
-- Credit: @MissingPackage
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 pins the skew-symmetric side to the exact value n/2; H2 is the remaining open content,
-- a strict lower bound on the asymmetric side. Together they give the strict comparison.
-- H1 is known mathematics: for a nondegenerate skew-symmetric game the maximin strategy is
-- unique with support of odd size (Kaplansky 1945), and the distribution of the support of the
-- optimal strategy of a random symmetric zero-sum game is computed by F. Brandl, The
-- distribution of optimal strategies in symmetric zero-sum games, Games and Economic Behavior
-- 104 (2017) 674-680 (arXiv:1611.06845); each action lies in the support with probability 1/2,
-- so the expected support size is n/2. A short self-contained argument: flipping the signs of
-- row i and column i preserves both laws and, for the skew family, swaps membership of i in the
-- support, so that probability is 1/2.
-- H2 is open. For the asymmetric family only the first order asymptotics is known
-- (J. Jonasson, On the optimal strategy in a random game, Electronic Communications in
-- Probability 9 (2004) 132-139, expected support (1/2 + o(1)) n), so the whole content of H2 is
-- an additive O(1) gap above n/2.

namespace OMA.R_mo_400861_R1

open MeasureTheory

/-- The skew-symmetric side equals `n / 2`: for every maximin selector `opt`, the lower integral
of the support size of `opt` over a random skew-symmetric game (strict upper triangle independent
uniform on `[-1,1]`) is exactly `n / 2`. The selector is unique off a null set, so this is the
expected support size. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ opt : (Fin n → Fin n → ℝ) → Fin n → ℝ,
    (∀ M : Fin n → Fin n → ℝ,
      (∀ i, 0 ≤ opt M i) ∧ ∑ i, opt M i = 1 ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
          ∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
            ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, opt M i * M i j * y' j) →
    ∫⁻ A, ((Finset.univ.filter fun i =>
          opt (fun i j => if i < j then A i j else if j < i then -A j i else 0) i ≠ 0).card : ENNReal)
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
          ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1))
      = (n : ENNReal) / 2

/-- The asymmetric side exceeds `n / 2`: for every maximin selector `opt`, the lower integral of
the support size of `opt` over a random matrix with all entries independent uniform on `[-1,1]`
is strictly larger than `n / 2`. This is the open part of the problem. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ opt : (Fin n → Fin n → ℝ) → Fin n → ℝ,
    (∀ M : Fin n → Fin n → ℝ,
      (∀ i, 0 ≤ opt M i) ∧ ∑ i, opt M i = 1 ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
          ∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
            ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, opt M i * M i j * y' j) →
    (n : ENNReal) / 2 <
      ∫⁻ A, ((Finset.univ.filter fun i => opt A i ≠ 0).card : ENNReal)
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
          ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_400861.main := by
  intro h1 h2 n hn opt hopt
  rw [h1 n hn opt hopt]
  exact h2 n hn opt hopt

end OMA.R_mo_400861_R1
