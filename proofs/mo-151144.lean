import OMAStatements.S_mo_151144
import Mathlib

open MeasureTheory
open scoped ContDiff

theorem Yhardy_bd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) (r : ℝ) (hr : ∀ x, f x ≠ 0 → ‖x‖ ≤ r) (t : ℝ) (ht : 0 < t)
    (a : EuclideanSpace ℝ (Fin d)) (ha : r + t ≤ ‖a‖) :
    (∫ x, f (x + a) ^ 2 / ‖x‖ ^ 2) ≤ (∫ x, f x ^ 2) / t ^ 2 := by
  have hcs : HasCompactSupport (fun x => f x ^ 2) :=
    hs.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hc2 : Continuous (fun x => f x ^ 2) := hc.pow 2
  have hint : Integrable (fun x => f x ^ 2) := hc2.integrable_of_hasCompactSupport hcs
  have hint2 : Integrable (fun x => f (x + a) ^ 2 / t ^ 2) :=
    (hint.comp_add_right a).div_const _
  calc (∫ x, f (x + a) ^ 2 / ‖x‖ ^ 2) ≤ ∫ x, f (x + a) ^ 2 / t ^ 2 := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun x => by positivity)
        · exact hint2
        · refine Filter.Eventually.of_forall (fun x => ?_)
          by_cases h0 : f (x + a) = 0
          · simp [h0]
          · have h1 := hr _ h0
            have h2 : ‖a‖ ≤ ‖x + a‖ + ‖x‖ := by
              have := norm_sub_le (x + a) x
              simp only [add_sub_cancel_left] at this
              linarith
            have h3 : t ≤ ‖x‖ := by linarith
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_left₀ ht.le h3 2
    _ = (∫ x, f x ^ 2) / t ^ 2 := by
        rw [integral_div]
        congr 1
        exact integral_add_right_eq_self (fun x => f x ^ 2) a

theorem OMA.solution : type_of% @OMA.S_mo_151144.main := by
  intro d hd f hf hs hne
  have hc : Continuous f := hf.continuous
  have hp : (0 : ℝ) < (2 * d : ℝ) / (d - 2) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    apply div_pos <;> linarith
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_151144.sob
    apply Real.rpow_pos_of_pos
    obtain ⟨x0, hx0⟩ : ∃ x0, f x0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hcont : Continuous (fun x => |f x| ^ ((2 * d : ℝ) / (d - 2))) :=
      (hc.abs).rpow_const (fun _ => Or.inr hp.le)
    apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x0)
    · exact hs.comp_left (g := fun y : ℝ => |y| ^ ((2 * d : ℝ) / (d - 2)))
        (by simp [Real.zero_rpow hp.ne'])
    · intro x; positivity
    · exact (Real.rpow_pos_of_pos (abs_pos.2 hx0) _).ne'
  · intro ε hε
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 hs.isCompact.isBounded
    have hr : ∀ x, f x ≠ 0 → ‖x‖ ≤ C := fun x hx => hC x (subset_tsupport f hx)
    set K := ∫ x, f x ^ 2 with hK
    have hK0 : 0 ≤ K := integral_nonneg (fun x => by positivity)
    refine ⟨C + (K / ε + 1), fun a ha => ⟨?_, ?_, ?_⟩⟩
    · unfold OMA.S_mo_151144.energy
      simp only [fderiv_comp_add_right]
      exact integral_add_right_eq_self (fun x => ‖fderiv ℝ f x‖ ^ 2) a
    · unfold OMA.S_mo_151144.sob
      congr 1
      exact integral_add_right_eq_self (fun x => |f x| ^ ((2 * d : ℝ) / (d - 2))) a
    · unfold OMA.S_mo_151144.hardy
      have ht : 0 < K / ε + 1 := by positivity
      have hb := Yhardy_bd f hc hs C hr (K / ε + 1) ht a ha
      refine lt_of_le_of_lt hb ?_
      rw [div_lt_iff₀ (by positivity)]
      have h1 : K < ε * (K / ε + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hε.ne']; linarith
      have h2 : K / ε + 1 ≤ (K / ε + 1) ^ 2 := by
        have : 1 ≤ K / ε + 1 := by have := div_nonneg hK0 hε.le; linarith
        nlinarith
      nlinarith
