import OMAStatements.S_mo_359590
import Mathlib

open OMA.S_mo_359590

theorem OMA.solution : type_of% @OMA.S_mo_359590.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Minimal surface Gauss equation and uniform curvature pinching
    intro κ₁ κ₂ K_amb K₀ C₀ hmin hA hK
    dsimp only
    have hκ2 : κ₂ = -κ₁ := by linarith
    have habs := abs_le.mp hK
    subst hκ2
    refine ⟨by ring, by ring, by linarith, by nlinarith [sq_nonneg κ₁]⟩
  · -- (2) Minimal surface monotonicity formula
    intro A R C₁ hR hAR hhyp r₁ r₂ hr1 hr12 hr2
    let φ : ℝ → ℝ := fun r => A r / (Real.pi * r ^ 2)
    have hmono : MonotoneOn φ (Set.Ioc 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 R) ?_ ?_ ?_
      · intro r hr
        have hden : Real.pi * r ^ 2 ≠ 0 := by have := hr.1; positivity
        exact ((hhyp r hr).1.div (by
          have := ((hasDerivAt_pow 2 r).const_mul Real.pi)
          exact this) hden).continuousAt.continuousWithinAt
      · intro r hr
        have hr' := interior_subset hr
        have hden : Real.pi * r ^ 2 ≠ 0 := by have := hr'.1; positivity
        exact ((hhyp r hr').1.div ((hasDerivAt_pow 2 r).const_mul Real.pi) hden).differentiableAt.differentiableWithinAt
      · intro r hr
        have hr' := interior_subset hr
        have hrpos : 0 < r := hr'.1
        have hden : Real.pi * r ^ 2 ≠ 0 := by positivity
        have hd := (hhyp r hr').1.fun_div ((hasDerivAt_pow 2 r).const_mul Real.pi) hden
        rw [show φ = fun s => A s / (Real.pi * s ^ 2) from rfl, hd.deriv]
        apply div_nonneg _ (sq_nonneg _)
        have hineq := (hhyp r hr').2
        have hval : deriv A r * (Real.pi * r ^ 2) - A r * (Real.pi * ((2 : ℕ) * r ^ (2 - 1))) =
            Real.pi * r * (r * deriv A r - 2 * A r) := by norm_num; ring
        rw [hval]
        exact mul_nonneg (by positivity) (by linarith)
    have h12 : φ r₁ ≤ φ r₂ := hmono ⟨hr1, le_trans hr12 hr2⟩ ⟨lt_of_lt_of_le hr1 hr12, hr2⟩ hr12
    have h1R : φ r₁ ≤ φ R := hmono ⟨hr1, le_trans hr12 hr2⟩ ⟨hR, le_refl R⟩ (le_trans hr12 hr2)
    have hRC : φ R ≤ C₁ / (Real.pi * R ^ 2) := div_le_div_of_nonneg_right hAR (by positivity)
    exact ⟨h12, le_trans h1R hRC⟩
  · -- (3) Equatorial disk free-boundary minimal model in B^3
    intro θ
    have hunit : ip3 (eqBdry θ) (eqBdry θ) = 1 := by
      unfold ip3 eqBdry; dsimp only; nlinarith [Real.cos_sq_add_sin_sq θ]
    have horth : ip3 (0, 0, 1) (eqBdry θ) = 0 := by unfold ip3 eqBdry; simp
    have harea_r : ∀ r : ℝ, (∫ s in (0 : ℝ)..r, 2 * Real.pi * s) = Real.pi * r ^ 2 := fun r => by
      have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (2 * Real.pi * s) s := fun s => by
        have h := (hasDerivAt_pow 2 s).const_mul Real.pi
        have hval : Real.pi * ((2 : ℕ) * s ^ (2 - 1)) = 2 * Real.pi * s := by norm_num; ring
        rwa [hval] at h
      have hc : Continuous (fun s : ℝ => 2 * Real.pi * s) := continuous_const.mul continuous_id
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
      ring
    have harea1 : (∫ r in (0 : ℝ)..1, 2 * Real.pi * r) = Real.pi := by
      rw [harea_r 1]; ring
    have hratio : ∀ r : ℝ, 0 < r → (∫ s in (0 : ℝ)..r, 2 * Real.pi * s) / (Real.pi * r ^ 2) = 1 :=
      fun r hr => by rw [harea_r r, div_self (by positivity)]
    exact ⟨hunit, horth, harea1, hratio⟩
  · -- (4) Critical catenoid free-boundary orthogonality condition
    intro c z hc
    dsimp only
    constructor
    · unfold ip3; dsimp only
      constructor <;> intro h <;> linarith
    · have hch : 0 < Real.cosh (z / c) := Real.cosh_pos _
      rw [Real.tanh_eq_sinh_div_cosh]
      constructor
      · intro h
        have h1 : c * Real.cosh (z / c) = z * Real.sinh (z / c) := h
        field_simp [hc.ne', hch.ne'] at h1 ⊢
        linarith
      · intro h
        field_simp [hc.ne', hch.ne'] at h
        linarith
