import OMAStatements.S_mo_290324
/- References:
John, Nested trigonometric integral, 2018, https://mathoverflow.net/questions/290324
Mathlib contributors, integral_cos_pow and integral_cos, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.html
-/

open Real MeasureTheory OMA.S_mo_290324
theorem mo290324_integral_cos_pow (d : ℕ) :
    (∫ t in (0 : ℝ)..2 * π, cos t ^ d) = cosineMoment d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [cosineMoment]
  | one => simp [cosineMoment, integral_cos]
  | more n h₀ _ =>
    rw [integral_cos_pow, h₀]
    simp only [sin_two_pi, sin_zero, mul_zero, sub_self, zero_div, zero_add]
    unfold cosineMoment
    rw [show (n + 2) % 2 = n % 2 by omega, show (n + 2) / 2 = n / 2 + 1 by omega]
    split_ifs with h
    · rw [Finset.prod_range_succ]
      have hn : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show n = 2 * (n / 2) by omega)
      rw [hn]
      ring
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_290324.main := by
  intro a b hb hb'
  let c (x : ℝ) (n : ℕ) := (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)
  let g (x : ℝ) (n : ℕ) := x ^ n
  let F (ij : ℕ × ℕ) (t : ℝ) :=
    (c a ij.1 * g (-b) ij.2) * cos t ^ (2 * ij.1 + 1 + ij.2)
  have hsin (x : ℝ) : HasSum (c x) (sin x) := Real.hasSum_sin x
  have hb₁ : ‖-b‖ < 1 := by rw [norm_neg, Real.norm_eq_abs, abs_of_neg hb']; linarith
  have hgeo {x : ℝ} (hx : ‖x‖ < 1) : HasSum (g x) (1 - x)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hx
  have hbound := (hsin a).summable.norm.mul_norm (hgeo hb₁).summable.norm
  have hcos (t : ℝ) : ‖cos t‖ ≤ 1 := abs_cos_le_one t
  have hsum (t : ℝ) : HasSum (fun ij => F ij t) (sin (a * cos t) / (1 + b * cos t)) := by
    have hx : ‖-b * cos t‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hcos t)).trans_lt hb₁
    have hs := hsin (a * cos t)
    have hg := hgeo hx
    have hp := hs.mul hg (hs.summable.norm.mul_norm hg.summable.norm).of_norm
    rw [neg_mul, sub_neg_eq_add] at hp
    rw [div_eq_mul_inv]
    apply hp.congr_fun
    intro ij
    dsimp [F, c, g]
    rw [pow_add, mul_pow, ← neg_mul, mul_pow]
    ring
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2 * π) (F := F)
    (fun ij _ => ‖c a ij.1 * g (-b) ij.2‖)
    (fun ij => (show Continuous (F ij) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun ij => Filter.Eventually.of_forall (fun t _ => by
      dsimp [F]
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hcos t))))
    (Filter.Eventually.of_forall (fun _ _ => hbound))
    intervalIntegrable_const (Filter.Eventually.of_forall (fun t _ => hsum t))
  apply hi.congr_fun
  intro ij
  dsimp [F, c, g]
  rw [intervalIntegral.integral_const_mul, mo290324_integral_cos_pow]
