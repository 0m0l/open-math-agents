import Mathlib.Algebra.Group.Action.End
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure

/-!
# Ergodic subgroups of the full group of finite coordinate permutations

MathOverflow question 479581
https://mathoverflow.net/questions/479581
Credit: @deepqntm
-/

namespace OMA.S_mo_479581

open Filter MeasureTheory ProbabilityTheory

private abbrev X := ℕ → Bool

private noncomputable def productMeasure (p : ℕ → Set.Icc (0 : ℝ) 1) : Measure X :=
  Measure.infinitePi (fun n => bernoulliMeasure true false (p n))

/-- Each sequence is sent to one of its finite-coordinate permutations. The
permutation can depend on the sequence, as in the full group. -/
private def InFullGroup (φ : Equiv.Perm X) : Prop :=
  ∀ x : X, ∃ π : Equiv.Perm ℕ, {n | π n ≠ n}.Finite ∧ ∀ n, φ x n = x (π n)

/-- For the product measure giving coordinate `n` probability
`λₙ / (1 + λₙ)` of being `true`, can an equivalent product measure be invariant
under an ergodic subgroup of the full group? -/
theorem main :
    ∀ (a : ℕ → Set.Ioc (0 : ℝ) 1), MapClusterPt 0 atTop (fun n => (a n : ℝ)) →
      let p : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
        ⟨(a n : ℝ) / (1 + a n), by
          have ha : 0 ≤ (a n : ℝ) := (a n).property.1.le
          have hd : 0 < 1 + (a n : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one ha
          exact ⟨div_nonneg ha hd.le, (div_le_one hd).2 (le_add_of_nonneg_left zero_le_one)⟩⟩
      let μ := productMeasure p
      NullSingletonClass μ →
        ∃ (q : ℕ → Set.Icc (0 : ℝ) 1) (H : Subgroup (Equiv.Perm X)),
          let σ := productMeasure q
          μ ≪ σ ∧ σ ≪ μ ∧
            (∀ φ ∈ H, Measurable φ ∧ InFullGroup φ) ∧ ErgodicSMul H X σ := by
  sorry

end OMA.S_mo_479581
