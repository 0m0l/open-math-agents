import OMAStatements.S_mo_321684
import Mathlib

open OMA.S_mo_321684

namespace OMA.P_mo_321684

private noncomputable def shear (x : U) : V ≃ₗ[ℂ] V :=
  { toFun := fun v => (v.1 + x.val⁻¹ * v.2, v.2)
    invFun := fun v => (v.1 - x.val⁻¹ * v.2, v.2)
    map_add' := fun u v => by
      ext <;> simp [mul_add] <;> ring
    map_smul' := fun c v => by
      ext <;> simp [mul_left_comm] <;> ring
    left_inv := fun v => by
      ext <;> simp
    right_inv := fun v => by
      ext <;> simp }

private lemma main_disproof : ¬ (∀ T : U → (V ≃ₗ[ℂ] V),
    Continuous (fun p : U × V => T p.1 p.2) →
    Continuous (fun p : U × V => (T p.1).symm p.2) →
    (∀ x z, T x (z, 0) = (z, 0)) → (∀ x v, (T x v).2 = v.2) →
    ∃ a b : ℂ → (ℂ →ₗ[ℂ] V),
      Continuous (fun p : ℂ × ℂ => a p.1 p.2) ∧
      Continuous (fun p : ℂ × ℂ => b p.1 p.2) ∧
      (∀ x z, (a x z).2 = z ∧ (b x z).2 = z) ∧
      ∀ (x : U) z, T x (a x.val z) = b x.val z) := by
  intro hmain
  have hinv_cont : Continuous (fun p : U × V => p.1.val⁻¹) :=
    (continuous_subtype_val.comp continuous_fst).inv₀ (fun p => p.1.property)
  have hT_cont : Continuous (fun p : U × V => shear p.1 p.2) := by
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
    exact (continuous_fst.comp continuous_snd).add
      (hinv_cont.mul (continuous_snd.comp continuous_snd))
  have hTinv_cont : Continuous (fun p : U × V => (shear p.1).symm p.2) := by
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
    exact (continuous_fst.comp continuous_snd).sub
      (hinv_cont.mul (continuous_snd.comp continuous_snd))
  have hT_zero : ∀ (x : U) (z : ℂ), shear x (z, 0) = (z, 0) := by
    intro x z
    simp [shear]
  have hT_snd : ∀ (x : U) (v : V), (shear x v).2 = v.2 := by
    intro x v
    rfl
  rcases hmain shear hT_cont hTinv_cont hT_zero hT_snd with
    ⟨a, b, ha_cont, hb_cont, hab_snd, hglue⟩
  let g : ℂ → ℂ := fun x => (b x 1).1 - (a x 1).1
  have hg_cont : Continuous g := by
    have hb1 : Continuous (fun x : ℂ => (b x 1).1) :=
      continuous_fst.comp (hb_cont.comp (continuous_id.prodMk continuous_const))
    have ha1 : Continuous (fun x : ℂ => (a x 1).1) :=
      continuous_fst.comp (ha_cont.comp (continuous_id.prodMk continuous_const))
    exact hb1.sub ha1
  have hg_eq : ∀ x : U, g x.val = x.val⁻¹ := by
    intro x
    have h1 := congrArg Prod.fst (hglue x 1)
    simp only [shear, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [(hab_snd x.val 1).1, mul_one] at h1
    simp only [g]
    linear_combination -h1
  rcases Metric.continuousAt_iff.mp hg_cont.continuousAt 1 zero_lt_one with ⟨δ, hδ, hball⟩
  let r : ℝ := min (δ / 2) (1 / (‖g 0‖ + 2))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_le : r ≤ 1 / (‖g 0‖ + 2) := min_le_right _ _
  let x : U := ⟨(r : ℂ), Complex.ofReal_ne_zero.mpr hr_pos.ne'⟩
  have hdist_x : dist x.val 0 < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt_δ
  have hdist_g : dist (g x.val) (g 0) < 1 := hball hdist_x
  have hnorm_gx : ‖g x.val‖ = r⁻¹ := by
    rw [hg_eq x, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hnorm_ge : ‖g 0‖ + 2 ≤ r⁻¹ := by
    have h1 : ‖g 0‖ + 2 = (1 / (‖g 0‖ + 2))⁻¹ := by simp
    rw [h1]
    exact inv_anti₀ hr_pos hr_le
  have htri : ‖g x.val‖ - ‖g 0‖ ≤ dist (g x.val) (g 0) := by
    rw [dist_eq_norm]
    exact norm_sub_norm_le (g x.val) (g 0)
  linarith

end OMA.P_mo_321684

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) :=
  OMA.P_mo_321684.main_disproof
