import OMAStatements.S_mo_371626
import Mathlib

open OMA.S_mo_371626 in
theorem OMA.solution : type_of% @OMA.S_mo_371626.main := by
  have key : ∀ (a b : ℂ), a * b = 1 →
      symTrace 4 a b + 3 * symTrace 2 a b + 2 = (a + b) ^ 4 := by
    intro a b h
    simp [symTrace, Finset.sum_range_succ]
    linear_combination (-3*a^2-3*b^2-5*a*b-2) * h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have h1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])]; exact hx
    nlinarith [pow_pos (by linarith : (0:ℝ) < Real.log x) 2]
  · have h : Filter.Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) Filter.atTop (nhds 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    apply h.congr'
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
    have h1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])]; exact hx
    field_simp
  · intro S φ hS
    apply Finset.prod_le_prod
    · intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hS p hp
      unfold sym2InvLocal
      apply inv_nonneg.mpr
      have : 1 / (p:ℝ) ≤ 1/2 := by gcongr
      have hc := Real.cos_le_one (φ p)
      have : 0 < 1 / (p:ℝ) := by positivity
      apply mul_nonneg <;> nlinarith [show 2 * Real.cos (φ p) / p = 2 * Real.cos (φ p) * (1/p) by ring,
        show 1 / (p:ℝ)^2 = (1/p)^2 by ring]
    · intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hS p hp
      unfold sym2InvLocal
      have : 1 / (p:ℝ) ≤ 1/2 := by gcongr
      have hc := Real.cos_le_one (φ p)
      have : 0 < 1 / (p:ℝ) := by positivity
      have e1 : 2 * Real.cos (φ p) / p = 2 * Real.cos (φ p) * (1/p) := by ring
      have e2 : 1 / (p:ℝ)^2 = (1/p)^2 := by ring
      rw [e1, e2, inv_pow]
      generalize 1 / (p:ℝ) = u at *
      rw [show (1 - u)^3 = (1-u)^2 * (1-u) by ring]
      apply inv_anti₀
      · have : 0 < 1 - u := by linarith
        positivity
      · apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  · intro S hS
    apply Finset.prod_congr rfl
    intro p hp
    unfold sym2InvLocal
    rw [inv_pow]; congr 1; simp; ring
  · intro θ
    have : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
      rw [Real.cos_two_mul]; ring
    exact ⟨this, by rw [this]; positivity⟩
  · intro c σ t hc ha
    set a := fun n : ℕ ↦ c n * (n : ℝ) ^ (-σ) with ha_def
    have anon : ∀ n, 0 ≤ a n := fun n => mul_nonneg (hc n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hb : Summable (fun n : ℕ ↦ c n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) := by
      refine Summable.of_norm_bounded ha (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (anon n)]
      exact mul_le_of_le_one_right (anon n) (Real.abs_cos_le_one _)
    have hd : Summable (fun n : ℕ ↦ c n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)) := by
      refine Summable.of_norm_bounded ha (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (anon n)]
      exact mul_le_of_le_one_right (anon n) (Real.abs_cos_le_one _)
    set A := ∑' n : ℕ, c n * (n : ℝ) ^ (-σ)
    set B := ∑' n : ℕ, c n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)
    set C := ∑' n : ℕ, c n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
    have hsum : 3 * A + 4 * B + C = ∑' n : ℕ, (3 * (c n * (n : ℝ) ^ (-σ)) +
        4 * (c n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) +
        c n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)) := by
      rw [Summable.tsum_add ((ha.mul_left 3).add (hb.mul_left 4)) hd,
        Summable.tsum_add (ha.mul_left 3) (hb.mul_left 4), tsum_mul_left, tsum_mul_left]
    have hnn : 0 ≤ 3 * A + 4 * B + C := by
      rw [hsum]
      apply tsum_nonneg
      intro n
      have h := anon n
      simp only [ha_def] at h
      have e : Real.cos (2 * t * Real.log n) = 2 * Real.cos (t * Real.log n) ^ 2 - 1 := by
        rw [mul_assoc, Real.cos_two_mul]
      rw [e]
      nlinarith [mul_nonneg h (sq_nonneg (1 + Real.cos (t * Real.log n)))]
    have : Real.exp A ^ 3 * Real.exp B ^ 4 * Real.exp C = Real.exp (3 * A + 4 * B + C) := by
      rw [show 3 * A + 4 * B + C = A + A + A + (B + B + B + B) + C by ring]
      simp only [Real.exp_add]; ring
    rw [this]; exact Real.one_le_exp hnn
  · intro α β m h
    refine ⟨key _ _ (by rw [← mul_pow, h, one_pow]), fun θ => ?_⟩
    have hm : Complex.exp ((m : ℂ) * θ * Complex.I) * Complex.exp (-(m : ℂ) * θ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    rw [key _ _ hm]
    have e : Complex.exp ((m : ℂ) * θ * Complex.I) + Complex.exp (-(m : ℂ) * θ * Complex.I)
        = ((2 * Real.cos (m * θ) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.cos]; ring_nf
    rw [e, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  · intro β M hβ hβ1 hM H
    have h := H (1 + 4 * (1 - β)) (by linarith)
    have hd : 0 < 1 - β := by linarith
    rw [show 1 + 4 * (1 - β) - β = 5 * (1 - β) by ring,
      show 1 + 4 * (1 - β) - 1 = 4 * (1 - β) by ring] at h
    have h2 : 1 / (10 * (1 - β)) ≤ M := by
      have : 3 / (5 * (1 - β)) - 2 / (4 * (1 - β)) = 1 / (10 * (1 - β)) := by
        field_simp; ring
      linarith
    rw [div_le_iff₀ (by positivity)] at h2 ⊢
    nlinarith
