import OMAStatements.S_mo_486565
import Mathlib.Analysis.InnerProductSpace.LinearMap

open OMA.S_mo_486565 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_486565.main := by
  intro G _ _ _ μ _
  let T (g : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun x => g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹)
  have hcoe (g : G) (f : Lp ℂ 2 μ) :
      (leftReg μ g f : G → ℂ) =ᵐ[μ] fun x => f (g⁻¹ * x) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)
  have hone (f : Lp ℂ 2 μ) : leftReg μ 1 f = f := by
    apply Lp.ext
    simpa only [inv_one, one_mul] using hcoe 1 f
  have hmul (g h : G) (f : Lp ℂ 2 μ) :
      leftReg μ (g * h) f = leftReg μ g (leftReg μ h f) := by
    apply Lp.ext
    have hp := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving
    filter_upwards [hcoe (g * h) f, hcoe g (leftReg μ h f),
      hp.ae_eq_comp (hcoe h f)] with x hx hy hz
    rw [hx, hy]
    simpa only [mul_inv_rev, mul_assoc, Function.comp_apply] using hz.symm
  refine ⟨hone, hmul, ?_, ?_, ?_, ?_⟩
  · intro g c f
    exact (T g).map_smul c f
  · intro g f₁ f₂
    exact (T g).map_add f₁ f₂
  · intro g f₁ f₂
    exact (T g).inner_map_map f₁ f₂
  · intro g
    refine ⟨(T g).isometry.injective, ?_⟩
    intro f
    refine ⟨leftReg μ g⁻¹ f, ?_⟩
    rw [← hmul, mul_inv_cancel, hone]
