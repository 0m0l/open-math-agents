import OMAReductions.R_arxiv_2210_00027_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

private theorem signed_sum (N : ℕ) (hN : 0 < N) (z : ℂ)
    (hu : z * conj z = 1) (hp : z^N = -1) :
    (∑ r ∈ range N, ∑ s ∈ range N,
      (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2 =
      -2 / ((N:ℂ) * (z - 1)) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h,one_pow] at hp; norm_num at hp)
  have hc : (conj z)^N = -1 := by rw [← map_pow,hp,map_neg,map_one]
  have row (r : ℕ) (hr : r ∈ range N) :
      (∑ s ∈ range N, (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) * (z-1) = -2 := by
    have e : (∑ s ∈ range N, (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) =
        z^r * (2 * (∑ s ∈ range (r+1), (conj z)^s) - ∑ s ∈ range N, (conj z)^s) := by
      have g : (range N).filter (fun s => s ≤ r) = range (r+1) := by
        ext s
        simp only [mem_filter,mem_range]
        have := mem_range.mp hr
        omega
      rw [← g,sum_filter,mul_sum,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro s _
      split_ifs <;> ring
    rw [e,show z-1 = (1-conj z)*z by rw [sub_mul,one_mul,mul_comm (conj z),hu]]
    rw [← mul_assoc,mul_assoc (z^r),sub_mul,mul_assoc (2:ℂ),geom_sum_mul_neg,
      geom_sum_mul_neg,hc,pow_succ]
    have h : z^r * (conj z)^r = 1 := by rw [← mul_pow,hu,one_pow]
    calc
      _ = -2 * (z^r * (conj z)^r) * (z * conj z) := by ring
      _ = _ := by rw [h,hu]; norm_num
  rw [div_eq_div_iff (pow_ne_zero _ hn) (mul_ne_zero hn hz),mul_comm (N:ℂ),
    ← mul_assoc,sum_mul,sum_congr rfl row,sum_const,card_range,nsmul_eq_mul]
  ring

private theorem lim_exp (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun N : ℕ => (N:ℂ) * (Complex.exp (c / N) - 1)) atTop (𝓝 c) := by
  have ht : Tendsto (fun N : ℕ => c / (N:ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [mul_zero,mul_one_div] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul c
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact div_ne_zero hc (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)
  have he := ((Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp ht).const_mul c
  simp only [Function.comp_def,zero_add,Complex.exp_zero,mul_one,smul_eq_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1.H2 := by
  intro n j
  let d : ℝ := n - (j:ℝ) + 1/2
  have hd : d ≠ 0 := by
    intro h
    have e : (2:ℝ) * n - 2 * j + 1 = 0 := by unfold d at h; linarith
    have : 2 * n - 2 * j + 1 = 0 := by exact_mod_cast e
    omega
  let c : ℂ := 2 * Real.pi * d * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr hd)) Complex.I_ne_zero
  have h := Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_const_nhds.div (lim_exp c hc) hc (a := (-2:ℂ)))
  have e : ((-2:ℂ) / c).im = 1 / Real.pi * (1 / d) := by
    have eq : (-2:ℂ)/c = Complex.I / ((Real.pi * d:ℝ):ℂ) := by
      rw [div_eq_div_iff hc (Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hd))]
      unfold c
      push_cast
      linear_combination -(2 * Real.pi * d : ℂ) * Complex.I_mul_I
    rw [eq,Complex.div_ofReal_im,Complex.I_im,div_mul_eq_div_div]
    ring
  change Tendsto _ _ (𝓝 (1 / Real.pi * (1 / d)))
  rw [← e]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only [Function.comp_def]
  have ez : Complex.exp (2 * Real.pi * Complex.I * ((n:ℂ) + ((1/2:ℝ):ℂ)) / N) *
      conj (Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + ((0:ℝ):ℂ)) / N)) =
      Complex.exp (c / N) := by
    rw [← Complex.exp_conj,← Complex.exp_add]
    unfold c d
    push_cast
    simp only [map_div₀,map_ofNat,map_mul,map_add,map_natCast,map_intCast,
      Complex.conj_ofReal,Complex.conj_I,map_zero]
    congr 1
    ring
  rw [ez,signed_sum N hN]
  · rfl
  · rw [← Complex.exp_conj,← Complex.exp_add]
    have cc : conj c = -c := by simp [c,map_ofNat]
    rw [map_div₀,map_natCast,cc,neg_div,add_neg_cancel,Complex.exp_zero]
  · rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ hn]
    have ec : c = ((n-j:ℤ):ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      unfold c d
      push_cast
      ring
    rw [ec,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]
