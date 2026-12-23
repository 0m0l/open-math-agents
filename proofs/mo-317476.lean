import OMAStatements.S_mo_317476
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
open OMA.S_mo_317476

theorem OMA.solution : type_of% @OMA.S_mo_317476.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ ρ _ hρ hu μ _ _ hm c hc γ v w
  classical
  let F : CenterQuot G → V →L[ℂ] V := fun x ↦ asContinuous (ρ (conjugate γ x))
  have hF : Continuous F := by
    apply (QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous_iff.mpr
    change Continuous fun u : G ↦ asContinuous (ρ (u⁻¹ * γ * u))
    exact hρ.comp (continuous_inv.mul continuous_const |>.mul continuous_id)
  have hFi : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A := ∫ x, F x ∂μ
  let B : G → V →L[ℂ] V := fun g ↦ asContinuous (ρ g)
  have hconj (g : G) (x : CenterQuot G) :
      B g * F (x * QuotientGroup.mk g) = F x * B g := by
    induction x using Quotient.inductionOn with
    | _ u =>
      ext z
      change ρ g (ρ ((u * g)⁻¹ * γ * (u * g)) z) = ρ (u⁻¹ * γ * u) (ρ g z)
      have he : g * ((u * g)⁻¹ * γ * (u * g)) = (u⁻¹ * γ * u) * g := by group
      simpa only [map_mul, Module.End.mul_apply] using congrArg (fun k : G ↦ ρ k z) he
  have hcomm (g : G) : A * B g = B g * A := by
    have hshift : Integrable (fun x ↦ F (x * QuotientGroup.mk g)) μ :=
      (hF.comp (continuous_mul_const (QuotientGroup.mk g))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      A * B g = ∫ x, F x * B g ∂μ := (integral_mul_const_of_integrable hFi).symm
      _ = ∫ x, B g * F (x * QuotientGroup.mk g) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ (hconj g x).symm
      _ = B g * A := (integral_const_mul_of_integrable hshift).trans
        (congrArg (B g * ·) (integral_mul_right_eq_self F (QuotientGroup.mk g)))
  let I : Representation.IntertwiningMap ρ ρ :=
    A.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ
      (fun g z ↦ congrArg (fun L : V →L[ℂ] V ↦ L z) (hcomm g))
  obtain ⟨a, ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 I
  have hA : A = a • (1 : V →L[ℂ] V) := by
    ext z
    change I z = a • z
    exact congrArg (fun J : Representation.IntertwiningMap ρ ρ ↦ J z) ha.symm
  let tr : (V →L[ℂ] V) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ V).comp (LinearMap.toContinuousLinearMap
        (𝕜 := ℂ) (E := V) (F' := V)).symm.toLinearMap)
  have htr (u : CenterQuot G) : tr (F u) = ρ.character γ := by
    induction u using Quotient.inductionOn with
    | _ g => simpa [F, tr, conjugate, asContinuous, Representation.character] using ρ.char_conj γ g⁻¹
  have ht : tr A = (μ.real Set.univ : ℝ) • ρ.character γ := by
    rw [← tr.integral_comp_comm hFi]
    simp_rw [htr]
    exact integral_const _
  have hn : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast Module.finrank_pos
  have hscalar : a = (((degree (V := V) μ)⁻¹ : ℝ) : ℂ) * ρ.character γ := by
    rw [hA, map_smul] at ht
    change a * (LinearMap.trace ℂ V (1 : V →ₗ[ℂ] V)) =
      (μ.real Set.univ : ℝ) • ρ.character γ at ht
    rw [LinearMap.trace_one, Complex.real_smul] at ht
    unfold degree
    rw [inv_div]
    push_cast
    rw [mul_comm (↑(μ.real Set.univ) / (Module.finrank ℂ V : ℂ)), ← mul_div_assoc]
    exact (eq_div_iff (show (Module.finrank ℂ V : ℂ) ≠ 0 by exact_mod_cast hn.ne')).2
      (ht.trans (mul_comm _ _))
  let L : (V →L[ℂ] V) →L[ℂ] ℂ :=
    (innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ V v)
  have hformula : orbital ρ μ c γ v w =
        ((c / μ.real Set.univ * (degree (V := V) μ)⁻¹ : ℝ) : ℂ) *
          ρ.character γ * ⟪w, v⟫_ℂ := by
    change (c / μ.real Set.univ : ℝ) • (∫ x, L (F x) ∂μ) = _
    rw [L.integral_comp_comm hFi]
    change (c / μ.real Set.univ : ℝ) • L A = _
    rw [hA, map_smul]
    change (c / μ.real Set.univ : ℝ) • (a * ⟪w, v⟫_ℂ) = _
    rw [hscalar, Complex.real_smul, Complex.ofReal_mul]
    ring
  refine ⟨hformula, ?_, ?_⟩
  · have hpos : 0 ≤ c / μ.real Set.univ * (degree (V := V) μ)⁻¹ := by
      unfold degree
      positivity
    rw [hformula, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    calc
      _ ≤ (c / μ.real Set.univ * (degree (V := V) μ)⁻¹ * ‖ρ.character γ‖) *
          (‖w‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) w v)
          (mul_nonneg hpos (norm_nonneg _))
      _ = _ := by ring
  · have hbound : ‖∫ x, L (F x) ∂μ‖ ≤ μ.real Set.univ * (‖w‖ * ‖v‖) := by
      rw [mul_comm (μ.real Set.univ)]
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall fun x ↦ by
        change ‖⟪w, ρ (conjugate γ x) v⟫_ℂ‖ ≤ _
        simpa only [hu] using norm_inner_le_norm (𝕜 := ℂ) w (ρ (conjugate γ x) v)
    change ‖(c / μ.real Set.univ : ℝ) • (∫ x, L (F x) ∂μ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc hm.le)]
    calc
      _ ≤ c / μ.real Set.univ * (μ.real Set.univ * (‖w‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg hc hm.le)
      _ = _ := by field_simp [hm.ne']
