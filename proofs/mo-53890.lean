import OMAStatements.S_mo_53890
import Mathlib
open Real

open MeasureTheory Set OMA.S_mo_53890

private theorem tilt {n : ℕ} (f : Space n → ℝ) (w : Space n) (hw : ‖w‖ = 1)
    (a b t : ℝ) : profile (fun x => exp (a * inner ℝ w x + b) * f x) w t =
    exp (a * t + b) * profile f w t := by
  have hy (y : normalSpace w) : inner ℝ w (y : Space n) = 0 := by
    exact (Submodule.mem_orthogonal _ _).mp y.property w (Submodule.mem_span_singleton_self w)
  have ht : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  unfold profile
  simp_rw [inner_add_right, real_inner_smul_right, hy, add_zero, ht, mul_one]
  rw [integral_const_mul]

private theorem level (g : ℝ → ℝ) (a b t : ℝ) :
    1 ≤ exp (a * t + b) * g t ↔ 0 < g t ∧ 0 ≤ a * t + b + log (g t) := by
  have he := exp_pos (a * t + b)
  by_cases h : 0 < g t
  · rw [and_iff_right h]
    have hh := exp_le_exp (x := 0) (y := a * t + b + log (g t))
    simpa only [exp_zero, exp_add, exp_log h] using hh
  · simp only [h, false_and, iff_false]
    have := mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_gt h)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_53890.main := by
  intro n f hf hi
  constructor
  · intro h w hw a b
    intro x hx y hy u v hu hv huv
    change 1 ≤ profile _ _ _ at hx hy ⊢
    rw [tilt f w hw, level] at hx hy ⊢
    have h' := h w hw
    refine ⟨h'.1 hx.1 hy.1 hu hv huv, ?_⟩
    have hlog := h'.2 hx.1 hy.1 hu hv huv
    change u * log (profile f w x) + v * log (profile f w y) ≤
      log (profile f w (u * x + v * y)) at hlog
    change 0 ≤ a * (u * x + v * y) + b + log (profile f w (u * x + v * y))
    nlinarith [mul_nonneg hu hx.2, mul_nonneg hv hy.2, congrArg (fun z : ℝ => z * b) huv]
  · intro h w hw
    let g := profile f w
    have hc (a b : ℝ) : Convex ℝ {t : ℝ | 0 < g t ∧ 0 ≤ a * t + b + log (g t)} := by
      convert h w hw a b using 1
      ext t
      change (0 < g t ∧ 0 ≤ a * t + b + log (g t)) ↔ 1 ≤ profile _ w t
      rw [tilt f w hw, level]
    have key (x y : ℝ) (hx : 0 < g x) (hy : 0 < g y) (u v : ℝ)
        (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
        0 < g (u * x + v * y) ∧
          u * log (g x) + v * log (g y) ≤ log (g (u * x + v * y)) := by
      by_cases e : x = y
      · subst y
        rw [← add_mul, huv, one_mul, ← add_mul, huv, one_mul]
        exact ⟨hx, le_rfl⟩
      · let a := (log (g x) - log (g y)) / (y - x)
        let b := -log (g x) - a * x
        have ha : a * (y - x) = log (g x) - log (g y) :=
          div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm e))
        have hx' : 0 ≤ a * x + b + log (g x) := by dsimp [b]; linarith
        have hy' : 0 ≤ a * y + b + log (g y) := by dsimp [b]; nlinarith
        have hz := hc a b (show x ∈ _ from ⟨hx, hx'⟩) (show y ∈ _ from ⟨hy, hy'⟩) hu hv huv
        change 0 < g (u * x + v * y) ∧ 0 ≤ a * (u * x + v * y) + b + log (g (u * x + v * y)) at hz
        have ex : a * x + b + log (g x) = 0 := by dsimp [b]; ring
        have ey : a * y + b + log (g y) = 0 := by dsimp [b]; nlinarith
        refine ⟨hz.1, ?_⟩
        nlinarith [congrArg (fun z : ℝ => u * z) ex, congrArg (fun z : ℝ => v * z) ey,
          congrArg (fun z : ℝ => z * b) huv, hz.2]
    constructor <;> intro x hx y hy u v hu hv huv
    · exact (key _ _ hx hy _ _ hu hv huv).1
    · exact (key _ _ hx hy _ _ hu hv huv).2
