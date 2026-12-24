import OMAStatements.S_mo_29099
import Mathlib
-- Credit: @pankajarm

open Real
open scoped ContDiff

namespace OMA.X283w1P29099

open OMA.S_mo_29099 MeasureTheory

theorem part1 : ¬ ∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g (-(2*π)) := by
  rintro ⟨f, g, ⟨hf, hf1, hf2⟩, ⟨hg, hg1, hg2⟩, hc⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have key := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 0 1 1
    hfd.continuous.continuousOn hgd.continuous.continuousOn
    (fun x _ => (hfd x).hasFDerivAt) (fun x _ => (hgd x).hasFDerivAt)
    (by
      have : (fun x => fderiv ℝ f x (1, 0) + fderiv ℝ g x (0, 1)) = fun _ => -(2*π) := funext hc
      rw [this]
      exact continuous_const.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have e1 : (fun x : ℝ => g (x, 1)) = fun x => g (x, 0) := by
    funext x; have := hg2 x 0; simpa using this
  have e2 : (fun y : ℝ => f (1, y)) = fun y => f (0, y) := by
    funext y; have := hf1 0 y; simpa using this
  have hc2 : ∀ p : ℝ × ℝ, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = -(2*π) := hc
  simp only [hc2] at key
  rw [e1, e2] at key
  simp at key

theorem part2 : ∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g 0 ∧
      holonomy f g = Complex.exp (-(2 * (π : ℂ)) * Complex.I) := by
  refine ⟨fun _ => 0, fun _ => 0, ⟨contDiff_const, by simp, by simp⟩,
    ⟨contDiff_const, by simp, by simp⟩, by intro p; simp, ?_⟩
  simp only [holonomy, neg_zero, zero_mul, add_zero, intervalIntegral.integral_zero,
    Complex.ofReal_zero, Complex.exp_zero]
  rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem solve : (¬ ∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g (-(2*π))) ∧
    (∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g 0 ∧
      holonomy f g = Complex.exp (-(2 * (π : ℂ)) * Complex.I)) := ⟨part1, part2⟩

end OMA.X283w1P29099

theorem OMA.solution : type_of% @OMA.S_mo_29099.main := OMA.X283w1P29099.solve
