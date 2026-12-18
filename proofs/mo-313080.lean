import OMAStatements.S_mo_313080
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_313080 MeasureTheory

private lemma ibp_langevin (U f g : ℝ → ℝ)
    (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    ∫ x, langevinGen U f x * g x * Real.exp (-U x) =
      -(∫ x, deriv f x * deriv g x * Real.exp (-U x)) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp hf
    exact h.2.2
  have hf_d1 : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hf_d2 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x =>
    (hf1.differentiable (by norm_num) x).hasDerivAt
  have hg_d1 : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.differentiable (by norm_num) x).hasDerivAt
  have hU_d1 : ∀ x, HasDerivAt U (deriv U x) x := fun x =>
    (hU.differentiable (by norm_num) x).hasDerivAt
  have hderiv : ∀ x,
      HasDerivAt (fun t => deriv f t * g t * Real.exp (-U t))
        (langevinGen U f x * g x * Real.exp (-U x) +
          deriv f x * deriv g x * Real.exp (-U x)) x := by
    intro x
    have hexp : HasDerivAt (fun t => Real.exp (-U t))
        (Real.exp (-U x) * (-deriv U x)) x :=
      ((hU_d1 x).neg).exp
    have hprod := ((hf_d2 x).mul (hg_d1 x)).mul hexp
    have hval :
        (deriv (deriv f) x * g x + deriv f x * deriv g x) * Real.exp (-U x) +
          deriv f x * g x * (Real.exp (-U x) * -deriv U x) =
        langevinGen U f x * g x * Real.exp (-U x) +
          deriv f x * deriv g x * Real.exp (-U x) := by
      unfold langevinGen
      ring
    exact hval ▸ hprod
  have hcont_f' : Continuous (deriv f) := hf1.continuous
  have hcont_f'' : Continuous (deriv (deriv f)) := hf1.continuous_deriv (by norm_num)
  have hcont_g : Continuous g := hg.continuous
  have hcont_g' : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hcont_U' : Continuous (deriv U) := hU.continuous_deriv (by norm_num)
  have hcont_exp : Continuous (fun x => Real.exp (-U x)) :=
    Real.continuous_exp.comp hU.continuous.neg
  have hcont_L : Continuous (langevinGen U f) :=
    hcont_f''.sub (hcont_U'.mul hcont_f')
  have hint_F : Integrable (fun x => deriv f x * g x * Real.exp (-U x)) :=
    ((hcont_f'.mul hcont_g).mul hcont_exp).integrable_of_hasCompactSupport
      ((hcf.deriv.mul_right).mul_right)
  have hint_1 : Integrable (fun x => langevinGen U f x * g x * Real.exp (-U x)) :=
    ((hcont_L.mul hcont_g).mul hcont_exp).integrable_of_hasCompactSupport
      ((hcg.mul_left).mul_right)
  have hint_2 : Integrable (fun x => deriv f x * deriv g x * Real.exp (-U x)) :=
    ((hcont_f'.mul hcont_g').mul hcont_exp).integrable_of_hasCompactSupport
      ((hcf.deriv.mul_right).mul_right)
  have hzero :
      ∫ x, (langevinGen U f x * g x * Real.exp (-U x) +
        deriv f x * deriv g x * Real.exp (-U x)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hint_1.add hint_2) hint_F
  rw [integral_add hint_1 hint_2] at hzero
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_313080.main := by
  intro U f g hU hf hg hcf hcg
  have h1 := ibp_langevin U f g hU hf hg hcf hcg
  have h2 : ∫ x, langevinGen U f x * g x * Real.exp (-U x) =
      ∫ x, f x * langevinGen U g x * Real.exp (-U x) := by
    have hsym := ibp_langevin U g f hU hg hf hcg hcf
    have hcomm1 : (fun x => deriv g x * deriv f x * Real.exp (-U x)) =
        fun x => deriv f x * deriv g x * Real.exp (-U x) := by
      funext x; ring
    have hcomm2 : (fun x => langevinGen U g x * f x * Real.exp (-U x)) =
        fun x => f x * langevinGen U g x * Real.exp (-U x) := by
      funext x; ring
    rw [hcomm1, hcomm2] at hsym
    linarith
  have h3 : ∫ x, langevinGen U f x * Real.exp (-U x) = 0 := by
    have hf1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
    have hf_d2 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x =>
      (hf1.differentiable (by norm_num) x).hasDerivAt
    have hU_d1 : ∀ x, HasDerivAt U (deriv U x) x := fun x =>
      (hU.differentiable (by norm_num) x).hasDerivAt
    have hderiv : ∀ x,
        HasDerivAt (fun t => deriv f t * Real.exp (-U t))
          (langevinGen U f x * Real.exp (-U x)) x := by
      intro x
      have hexp : HasDerivAt (fun t => Real.exp (-U t))
          (Real.exp (-U x) * (-deriv U x)) x := ((hU_d1 x).neg).exp
      have hprod := (hf_d2 x).mul hexp
      have hval :
          deriv (deriv f) x * Real.exp (-U x) +
            deriv f x * (Real.exp (-U x) * -deriv U x) =
          langevinGen U f x * Real.exp (-U x) := by
        unfold langevinGen
        ring
      exact hval ▸ hprod
    have hcont_f' : Continuous (deriv f) := hf1.continuous
    have hcont_f'' : Continuous (deriv (deriv f)) := hf1.continuous_deriv (by norm_num)
    have hcont_U' : Continuous (deriv U) := hU.continuous_deriv (by norm_num)
    have hcont_exp : Continuous (fun x => Real.exp (-U x)) :=
      Real.continuous_exp.comp hU.continuous.neg
    have hcont_L : Continuous (langevinGen U f) :=
      hcont_f''.sub (hcont_U'.mul hcont_f')
    have hcs_L : HasCompactSupport (langevinGen U f) :=
      hcf.deriv.deriv.sub (hcf.deriv.mul_left)
    have hint_F : Integrable (fun x => deriv f x * Real.exp (-U x)) :=
      (hcont_f'.mul hcont_exp).integrable_of_hasCompactSupport hcf.deriv.mul_right
    have hint_F' : Integrable (fun x => langevinGen U f x * Real.exp (-U x)) :=
      (hcont_L.mul hcont_exp).integrable_of_hasCompactSupport hcs_L.mul_right
    exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint_F' hint_F
  exact ⟨h1, h2, h3⟩
