import OMAStatements.S_mo_402335
import Mathlib

namespace OMA_H_S
open Filter Asymptotics Real

lemma part1 (A C ε : ℝ) (hA : 0 < A) (hC : 0 < C) (hε : 0 < ε) :
    Tendsto (fun q : ℝ ↦ (Real.log q) ^ A / OMA.S_mo_402335.xiannanLiBound C q) atTop (nhds 0) ∧
    Tendsto (fun q : ℝ ↦ OMA.S_mo_402335.xiannanLiBound C q / q ^ ε) atTop (nhds 0) := by
  unfold OMA.S_mo_402335.xiannanLiBound
  have hL : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hLL : Tendsto (fun q => Real.log (Real.log q)) atTop atTop := hL.comp hL
  constructor
  · have key : Tendsto (fun q => A * Real.log (Real.log q) - C * (Real.log q) ^ ((1:ℝ)/2) * (Real.log (Real.log q)) ^ ((1:ℝ)/4)) atTop atBot := by
      have h1 : Tendsto (fun x : ℝ => A * Real.log x - C * x ^ ((1:ℝ)/2)) atTop atBot := by
        have ho : Tendsto (fun x : ℝ => Real.log x / x ^ ((1:ℝ)/2)) atTop (nhds 0) :=
          (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
        have h2 : Tendsto (fun x : ℝ => A * (Real.log x / x ^ ((1:ℝ)/2)) - C) atTop (nhds (A * 0 - C)) :=
          (ho.const_mul A).sub_const C
        have h3 := h2.neg_mul_atTop (by linarith) (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2))
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        have : x ^ ((1:ℝ)/2) ≠ 0 := (rpow_pos_of_pos hx _).ne'
        field_simp
      refine tendsto_atBot_mono' atTop ?_ (h1.comp hL)
      filter_upwards [hLL.eventually_ge_atTop 1, hL.eventually_ge_atTop 0] with q hq hq0
      have h4 : (1:ℝ) ≤ (Real.log (Real.log q)) ^ ((1:ℝ)/4) := Real.one_le_rpow hq (by norm_num)
      have h5 : 0 ≤ C * (Real.log q) ^ ((1:ℝ)/2) := mul_nonneg hC.le (rpow_nonneg hq0 _)
      have := le_mul_of_one_le_right h5 h4
      simp only [Function.comp]
      linarith
    refine (Real.tendsto_exp_atBot.comp key).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with q hq
    simp only [Function.comp]
    rw [Real.exp_sub, mul_comm A, ← rpow_def_of_pos hq]
  · have key : Tendsto (fun q => C * (Real.log q) ^ ((1:ℝ)/2) * (Real.log (Real.log q)) ^ ((1:ℝ)/4) - ε * Real.log q) atTop atBot := by
      have h1 : Tendsto (fun x : ℝ => C * x ^ ((1:ℝ)/2) * (Real.log x) ^ ((1:ℝ)/4) - ε * x) atTop atBot := by
        have ho : Tendsto (fun x : ℝ => Real.log x / x ^ ((1:ℝ)/1)) atTop (nhds 0) :=
          (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
        have ho2 := ho.rpow_const (p := (1:ℝ)/4) (Or.inr (by norm_num))
        rw [zero_rpow (by norm_num)] at ho2
        have ho3 : Tendsto (fun x : ℝ => (x ^ ((1:ℝ)/4))⁻¹) atTop (nhds 0) :=
          (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).inv_tendsto_atTop
        have h2 := ((ho2.mul ho3).const_mul C).sub_const ε
        have h3 := h2.neg_mul_atTop (C := C * (0 * 0) - ε) (by linarith) tendsto_id
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop 1] with x hx
        have hx0 : 0 < x := by linarith
        have hl : 0 ≤ Real.log x := Real.log_nonneg hx.le
        have a : x ^ ((1:ℝ)/4) ≠ 0 := (rpow_pos_of_pos hx0 _).ne'
        have b : x ^ ((1:ℝ)/2) = x ^ ((1:ℝ)/4) * x ^ ((1:ℝ)/4) := by
          rw [← rpow_add hx0]; norm_num
        have c : x = x ^ ((1:ℝ)/2) * x ^ ((1:ℝ)/2) := by
          rw [← rpow_add hx0]; norm_num
        simp only [id]
        rw [div_one, rpow_one, div_rpow hl hx0.le]
        generalize (Real.log x) ^ ((1:ℝ)/4) = m
        rw [b] at c ⊢
        generalize x ^ ((1:ℝ)/4) = y at a c ⊢
        subst c
        field_simp
      exact h1.comp hL
    refine (Real.tendsto_exp_atBot.comp key).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    simp only [Function.comp]
    rw [Real.exp_sub, mul_comm ε, ← rpow_def_of_pos hq]

lemma ne1 (z : ℂ) (h : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  rw [← h0] at h; simp at h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_402335.main := by
  refine ⟨fun A C ε hA hC hε => OMA_H_S.part1 A C ε hA hC hε, ?_, ?_, ?_⟩
  · intro α β X ha hb
    constructor
    · unfold OMA.S_mo_402335.sym2Coeff
      refine (norm_add₃_le).trans ?_
      simp [ha, hb]; norm_num
    · intro hX
      unfold OMA.S_mo_402335.sym2Euler
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> apply OMA_H_S.ne1 <;> simpa [ha, hb] using hX
  · intro p θ α β s hp hθ ha hb
    have hp0 : 0 < p := by linarith
    have h2 : p ^ (2*θ) = (p ^ θ)^2 := by
      rw [sq, ← Real.rpow_add hp0, two_mul]
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_mo_402335.sym2Coeff
      refine (norm_add₃_le).trans ?_
      rw [norm_pow, norm_pow, norm_one, h2]
      have := pow_le_pow_left₀ (norm_nonneg α) ha 2
      have := pow_le_pow_left₀ (norm_nonneg β) hb 2
      linarith
    · intro hs
      unfold OMA.S_mo_402335.sym2Euler
      have hn : ‖(p:ℂ) ^ (-s)‖ = p ^ (-s.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
      have key : ∀ γ : ℂ, ‖γ‖ ≤ p^θ → 1 - γ^2 * (p:ℂ)^(-s) ≠ 0 := by
        intro γ hγ
        apply OMA_H_S.ne1
        rw [norm_mul, norm_pow, hn]
        have h3 := pow_le_pow_left₀ (norm_nonneg γ) hγ 2
        rw [← h2] at h3
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hp0.le _)) ?_
        rw [← Real.rpow_add hp0]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      refine mul_ne_zero (mul_ne_zero (key α ha) ?_) (key β hb)
      apply OMA_H_S.ne1
      rw [hn]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    · unfold OMA.S_mo_402335.sym2Euler
      have : (1:ℂ) - ((p ^ θ : ℝ) : ℂ)^2 * (p:ℂ) ^ (-((2 * θ : ℝ) : ℂ)) = 0 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hp0.le, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          ← h2, ← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero]
        simp
      rw [this, zero_mul, zero_mul]
  · intro S φ hS
    have key : ∀ p ∈ S, 0 < (1:ℝ) - 1/p ∧ (1:ℝ)/p ≤ 1/2 ∧ (0:ℝ) < 1/p := by
      intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast hS p hp
      have h1 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
      exact ⟨by linarith, h1, by positivity⟩
    have mid : ∀ p ∈ S, ∀ t : ℝ, (1 - 1/(p:ℝ))^2 ≤ 1 - 2 * Real.cos t / p + 1/(p:ℝ)^2 ∧
        1 - 2 * Real.cos t / p + 1/(p:ℝ)^2 ≤ (1 + 1/(p:ℝ))^2 := by
      intro p hp t
      obtain ⟨_, _, h3⟩ := key p hp
      have c1 := mul_le_mul_of_nonneg_right (Real.cos_le_one t) h3.le
      have c2 := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos t) h3.le
      have e : 2 * Real.cos t / (p:ℝ) = 2 * (Real.cos t * (1/p)) := by ring
      have e2 : 1/(p:ℝ)^2 = (1/p)^2 := by ring
      rw [e, e2]
      constructor <;> nlinarith
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨h1, _, h3⟩ := key p hp
        exact inv_nonneg.2 (mul_nonneg (sq_nonneg _) h1.le)
      · obtain ⟨h1, _, h3⟩ := key p hp
        obtain ⟨m1, m2⟩ := mid p hp (φ p)
        unfold OMA.S_mo_402335.sym2InvLocal
        have : 0 < 1 - 2 * Real.cos (φ p) / p + 1/(p:ℝ)^2 := lt_of_lt_of_le (pow_pos h1 2) m1
        exact inv_anti₀ (mul_pos this h1) (mul_le_mul_of_nonneg_right m2 h1.le)
    · refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      all_goals
        obtain ⟨h1, _, h3⟩ := key p hp
        obtain ⟨m1, m2⟩ := mid p hp (φ p)
        unfold OMA.S_mo_402335.sym2InvLocal
        have : 0 < 1 - 2 * Real.cos (φ p) / p + 1/(p:ℝ)^2 := lt_of_lt_of_le (pow_pos h1 2) m1
      · exact inv_nonneg.2 (mul_nonneg this.le h1.le)
      · rw [inv_pow]
        refine inv_anti₀ (pow_pos h1 3) ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right m1 h1.le
    · rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨h1, _, _⟩ := key p hp
        exact pow_nonneg (inv_nonneg.2 h1.le) _
      · obtain ⟨h1, h2, h3⟩ := key p hp
        have h4 : (1 - 1/(p:ℝ))⁻¹ ≤ Real.exp (2 * (1/p)) := by
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [inv_le_iff_one_le_mul₀ h1]
          nlinarith
        refine (pow_le_pow_left₀ (inv_nonneg.2 h1.le) h4 3).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
