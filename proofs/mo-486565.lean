import OMAStatements.S_mo_486565
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure

open MeasureTheory OMA.S_mo_486565

private lemma leftReg_coeFn {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) (f : Lp ℂ 2 μ) :
    (leftReg μ g f : G → ℂ) =ᵐ[μ] fun x => f (g⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)

private lemma leftReg_one {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (f : Lp ℂ 2 μ) :
    leftReg μ 1 f = f := by
  apply Lp.ext
  filter_upwards [leftReg_coeFn μ 1 f] with x hx
  simpa using hx

private lemma leftReg_mul {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g h : G) (f : Lp ℂ 2 μ) :
    leftReg μ (g * h) f = leftReg μ g (leftReg μ h f) := by
  apply Lp.ext
  have h1 := leftReg_coeFn μ (g * h) f
  have h2 := leftReg_coeFn μ g (leftReg μ h f)
  have h3 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
    (leftReg_coeFn μ h f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx3
  rw [hx1, hx2, hx3]
  simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_486565.main := by
  intro G _ _ _ μ _
  refine ⟨leftReg_one μ, leftReg_mul μ, ?_, ?_, ?_, ?_⟩
  · intro g c f
    apply Lp.ext
    have h1 := leftReg_coeFn μ g (c • f)
    have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_smul c f)
    have h3 := Lp.coeFn_smul c (leftReg μ g f)
    have h4 := leftReg_coeFn μ g f
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    simp only [Function.comp_apply, Pi.smul_apply] at hx2 hx3
    rw [hx1, hx3, hx2, hx4]
  · intro g f₁ f₂
    apply Lp.ext
    have h1 := leftReg_coeFn μ g (f₁ + f₂)
    have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_add f₁ f₂)
    have h3 := Lp.coeFn_add (leftReg μ g f₁) (leftReg μ g f₂)
    have h4 := leftReg_coeFn μ g f₁
    have h5 := leftReg_coeFn μ g f₂
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    simp only [Function.comp_apply, Pi.add_apply] at hx2 hx3
    rw [hx1, hx3, hx2, hx4, hx5]
  · intro g f₁ f₂
    rw [L2.inner_def, L2.inner_def]
    have hcongr : (fun x => @inner ℂ ℂ _ (leftReg μ g f₁ x) (leftReg μ g f₂ x)) =ᵐ[μ]
        (fun x => @inner ℂ ℂ _ (f₁ (g⁻¹ * x)) (f₂ (g⁻¹ * x))) := by
      filter_upwards [leftReg_coeFn μ g f₁, leftReg_coeFn μ g f₂] with x hx1 hx2
      rw [hx1, hx2]
    rw [integral_congr_ae hcongr]
    exact (measurePreserving_mul_left μ g⁻¹).integral_comp'
      (f := MeasurableEquiv.mulLeft g⁻¹)
      (g := fun x => @inner ℂ ℂ _ (f₁ x) (f₂ x))
  · intro g
    refine Function.bijective_iff_has_inverse.mpr ⟨leftReg μ g⁻¹, ?_, ?_⟩
    · intro f
      rw [← leftReg_mul, inv_mul_cancel, leftReg_one]
    · intro f
      rw [← leftReg_mul, mul_inv_cancel, leftReg_one]
