import OMAStatements.S_mo_331014
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_331014

lemma reps : repCurves2.map (fun c ↦ (wPts2 c, wAut2 c)) =
      [(3, 2), (5, 4), (1, 4), (4, 2), (2, 2)] := by decide +kernel

lemma mapq (f : ℕ × ℕ → ℚ) : repCurves2.map (fun c ↦ f (wPts2 c, wAut2 c)) =
      [f (3, 2), f (5, 4), f (1, 4), f (4, 2), f (2, 2)] := by
  have h := congrArg (List.map f) reps
  rw [List.map_map] at h
  exact h

lemma cover_bool : ∀ c : WCurve2, wDisc2 c ≠ 0 →
    (repCurves2.any fun r ↦ decide (∃ g : ZMod 2 × ZMod 2 × ZMod 2, wAct2 g r = c)) = true := by
  decide +kernel

lemma cover (c : WCurve2) (hc : wDisc2 c ≠ 0) :
    ∃ r ∈ repCurves2, ∃ g : ZMod 2 × ZMod 2 × ZMod 2, wAct2 g r = c := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 (cover_bool c hc)
  exact ⟨r, hr, of_decide_eq_true h⟩

lemma cube_bound (p : ℕ) (hp : 2 ≤ p) : (p : ℝ) + 1 ≤ (p : ℝ) ^ 3 - p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)) (sub_nonneg.2 h)]

lemma summ (p : ℕ) (t : ℕ → ℝ) (hp : 2 ≤ p)
    (ht : ∀ k : ℕ, |t k| ≤ ((k + 2 : ℕ) : ℝ) * 2 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) :
    Summable (fun k : ℕ ↦ t k / (p : ℝ) ^ (k + 1)) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0 : ℝ) ≤ p := by linarith
  have hs1 : 1 < √(p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hs0 : 0 < √(p : ℝ) := by linarith
  have hr : ‖(√(p : ℝ))⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hs1
  have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have s0 := summable_geometric_of_norm_lt_one hr
  have s := ((s1.add (s0.mul_left 2)).mul_left (2 * (√(p : ℝ))⁻¹))
  refine Summable.of_norm_bounded s fun k ↦ ?_
  have e1 : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) = √(p : ℝ) ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    congr 1; ring
  have e2 : (p : ℝ) ^ (k + 1) = √(p : ℝ) ^ (k + 1) * √(p : ℝ) ^ (k + 1) := by
    rw [← mul_pow, Real.mul_self_sqrt h0]
  have h := ht k
  rw [e1] at h
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg h0 _), e2]
  have hq : 0 < √(p : ℝ) ^ (k + 1) := by positivity
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [inv_pow]
  field_simp
  exact (pow_succ' _ _).symm

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_331014.main := by
  refine ⟨by decide +kernel, reps, cover, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_,
    fun p t hp ht ↦ summ p t hp ht⟩
  · rw [mapq (fun x ↦ (1 : ℚ) / (x.2 : ℚ))]; norm_num
  · rw [mapq (fun x ↦ (x.1 : ℚ) / (x.2 : ℚ))]; norm_num
  · rw [mapq (fun x ↦ (1 : ℚ) / ((x.1 : ℚ) * (x.2 : ℚ)))]; norm_num
  · rw [mapq (fun x ↦ (1 : ℚ) / ((x.1 : ℚ) * (x.2 : ℚ)))]; norm_num
  · intro p hp
    have h := cube_bound p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h3 : (1 : ℝ) < (p : ℝ) ^ 3 - p := by linarith
    refine ⟨by ring, ?_, ?_⟩
    · have := (div_lt_one (by linarith)).2 h3
      linarith
    · have : 0 < 1 / ((p : ℝ) ^ 3 - p) := one_div_pos.2 (by linarith)
      linarith
  · have h : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ 3 - (p : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [Filter.eventually_ge_atTop 2] with p hp
      linarith [cube_bound p hp]
    have h' := (tendsto_inv_atTop_zero.comp h).const_sub (1 : ℝ)
    simpa [Function.comp_def] using h'
