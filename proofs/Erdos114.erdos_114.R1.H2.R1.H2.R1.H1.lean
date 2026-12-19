import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos114.erdos_114.R1.H2.R1.H2.R1.H1`

Sampled-derivative bound relating the real-slice Crofton deficit of a centered monic polynomial
`G : ℂ[X]` of degree `n ≥ 256` to the planar root-triangle energy of its normalized `k`-th
derivative `G_k = (n.descFactorial k)⁻¹ * G^(k)` for `k ≥ 2`, `k + 2 ≤ n`, `4 * n ≤ k ^ 2`
(Teng Zhang, arXiv:2611.12830, Section 4, Lemma 4.2 and Theorem 5.1 Step 1).

Reuses the kernel-checked `slice_rolle` and `sampling_const` lemmas from desk notes
#690413, #690426, #690849, #690877, #690892 by @matebenyovszky.
-/

namespace Erdos114H1Proof

open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal
open OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1

/- ### Section 1: Pointwise Rolle Bound and Numerical Sampling Constant -/

private noncomputable def sr_imP (Q : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i).im * Polynomial.X ^ i

private lemma sr_coeff_imP (Q : ℂ[X]) (i : ℕ) : (sr_imP Q).coeff i = (Q.coeff i).im := by
  unfold sr_imP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  · rfl
  · have h2 : Q.natDegree < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2]
    simp

private lemma sr_eval_imP (Q : ℂ[X]) (x : ℝ) : (sr_imP Q).eval x = (Q.eval (x : ℂ)).im := by
  unfold sr_imP
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range (p := Q), Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : ((x : ℂ)) ^ i = ((x ^ i : ℝ) : ℂ) := (Complex.ofReal_pow x i).symm
  rw [h, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma sr_derivative_imP (Q : ℂ[X]) : derivative (sr_imP Q) = sr_imP (derivative Q) := by
  ext i
  rw [Polynomial.coeff_derivative, sr_coeff_imP, sr_coeff_imP, Polynomial.coeff_derivative]
  simp [Complex.mul_im]

private lemma sr_iterate_derivative_imP (Q : ℂ[X]) (k : ℕ) :
    derivative^[k] (sr_imP Q) = sr_imP (derivative^[k] Q) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sr_derivative_imP]

private lemma sr_roots_iter (p : ℝ[X]) (k : ℕ) :
    p.roots.toFinset.card ≤ (derivative^[k] p).roots.toFinset.card + k := by
  induction k generalizing p with
  | zero => simp
  | succ n ih =>
    have h1 := Polynomial.card_roots_toFinset_le_derivative p
    have h2 := ih (derivative p)
    rw [Function.iterate_succ_apply]
    omega

private lemma sr_ncard_zero_set (p : ℝ[X]) :
    {x : ℝ | p.eval x = 0}.ncard = p.roots.toFinset.card := by
  by_cases hp : p = 0
  · subst hp
    have h : {x : ℝ | (0 : ℝ[X]).eval x = 0} = Set.univ := by
      ext x; simp
    rw [h, Set.Infinite.ncard Set.infinite_univ]
    simp
  · have h : {x : ℝ | p.eval x = 0} = ↑p.roots.toFinset := by
      ext x; simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    rw [h, Set.ncard_coe_finset]

private lemma sr_iter_comp_affine (G : ℂ[X]) (a b : ℂ) (k : ℕ) :
    derivative^[k] (G.comp (C a * (X + C b))) =
      C (a ^ k) * (derivative^[k] G).comp (C a * (X + C b)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Polynomial.derivative_C_mul, Polynomial.derivative_comp]
    have hL : derivative (C a * (X + C b) : ℂ[X]) = C a := by
      simp [derivative_mul]
    rw [hL, pow_succ, C_mul]
    ring

private lemma sr_slice_core (Q : ℂ[X]) (k : ℕ) :
    {x : ℝ | (Q.eval (x : ℂ)).im = 0}.ncard ≤
      {x : ℝ | ((derivative^[k] Q).eval (x : ℂ)).im = 0}.ncard + k := by
  have eqL : {x : ℝ | (Q.eval (x : ℂ)).im = 0} = {x : ℝ | (sr_imP Q).eval x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq]; rw [sr_eval_imP]
  have eqR : {x : ℝ | ((derivative^[k] Q).eval (x : ℂ)).im = 0} =
      {x : ℝ | (derivative^[k] (sr_imP Q)).eval x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq]; rw [sr_iterate_derivative_imP, sr_eval_imP]
  rw [eqL, eqR, sr_ncard_zero_set, sr_ncard_zero_set]
  exact sr_roots_iter (sr_imP Q) k

private lemma sr_slice_gen (G : ℂ[X]) (a b : ℂ) (k : ℕ) :
    {x : ℝ | (G.eval (a * ((x : ℂ) + b))).im = 0}.ncard ≤
      {x : ℝ | (a ^ k * (derivative^[k] G).eval (a * ((x : ℂ) + b))).im = 0}.ncard + k := by
  have h1 : ∀ x : ℝ, (G.comp (C a * (X + C b))).eval (x : ℂ) = G.eval (a * ((x : ℂ) + b)) := by
    intro x; simp [eval_comp]
  have h2 : ∀ x : ℝ, ((derivative^[k] (G.comp (C a * (X + C b)))).eval (x : ℂ)) =
      a ^ k * (derivative^[k] G).eval (a * ((x : ℂ) + b)) := by
    intro x; rw [sr_iter_comp_affine, eval_mul, eval_C, eval_comp]; simp
  have e1 : {x : ℝ | (G.eval (a * ((x : ℂ) + b))).im = 0} =
      {x : ℝ | ((G.comp (C a * (X + C b))).eval (x : ℂ)).im = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, h1]
  have e2 : {x : ℝ | (a ^ k * (derivative^[k] G).eval (a * ((x : ℂ) + b))).im = 0} =
      {x : ℝ | ((derivative^[k] (G.comp (C a * (X + C b)))).eval (x : ℂ)).im = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, h2]
  rw [e1, e2]
  exact sr_slice_core _ k

private lemma slice_rolle (G : ℂ[X]) (θ h : ℝ) (k : ℕ) :
    {x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}.ncard ≤
    {x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        ((Polynomial.derivative^[k] G).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)))).im = 0}.ncard + k := by
  have hexp : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hexp]
  exact sr_slice_gen G (Complex.exp ((θ : ℂ) * Complex.I)) ((h : ℂ) * Complex.I) k

set_option maxHeartbeats 1000000 in
private lemma sampling_const (n k : ℕ) (hn : 256 ≤ n) (hk : 2 ≤ k) (_hkn : k + 2 ≤ n) (hsq : 4 * n ≤ k ^ 2) :
    2 * Real.pi * ((n - k : ℕ) : ℝ) *
      ((1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * k)))⁻¹ - 2 / Real.pi +
        4 * (2 / Real.pi - (1 / (k : ℝ)) * Real.cot (Real.pi / (2 * k))) / (2 * n - 1) *
          (95 / 117 : ℝ) ^ n) ≤ 423 / 1000 := by
  have hk32 : 32 ≤ k := by
    by_contra h
    push Not at h
    have h31 : k ^ 2 ≤ 31 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : 4 * n ≤ 31 ^ 2 := le_trans hsq h31
    norm_num at h4
    omega
  have hKR : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk32
  have hNR : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqR : 4 * (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hsq
  have hMN : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hM0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpp : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hpne
  have hKpos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.pi / (2 * (k : ℝ)) := ⟨_, rfl⟩
  rw [← hx]
  have hx2K : x * (2 * (k : ℝ)) = Real.pi := by rw [hx]; field_simp
  have hxpos : 0 < x := by rw [hx]; exact div_pos hpi0 (by linarith)
  have hxne : x ≠ 0 := hxpos.ne'
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hxne
  have hxle : x ≤ 1 / 20 := by nlinarith [hx2K, hpi2, hKR]
  have hx2 : x ^ 2 ≤ 1 / 400 := by nlinarith
  have hx3 : 0 < x ^ 3 := by positivity
  have hsin := Real.sin_bound (x := x) (by rw [abs_of_pos hxpos]; linarith)
  rw [abs_of_pos hxpos] at hsin
  have hlow := (abs_le.mp hsin).1
  have hsinlow : x - 17 / 100 * x ^ 3 ≤ Real.sin x := by
    have h5 : x ^ 5 ≤ x ^ 3 * (1 / 400) := by
      rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hx2 hx3.le
    linarith
  have hspos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith)
  have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcot : 0 ≤ Real.cot x := by
    rw [Real.cot_eq_cos_div_sin]; exact div_nonneg hcos hspos.le
  have hkey : x ≤ Real.sin x * (1 + 1001 / 1000 * (17 / 100 * x ^ 2)) := by
    have hp : 0 ≤ 1 + 1001 / 1000 * (17 / 100 * x ^ 2) := by positivity
    linarith [mul_le_mul_of_nonneg_right hsinlow hp,
      mul_nonneg hx3.le (by linarith : (0 : ℝ) ≤ 1 / 400 - x ^ 2)]
  have hinv : (Real.sin x)⁻¹ ≤ (1 + 1001 / 1000 * (17 / 100 * x ^ 2)) / x := by
    rw [inv_eq_one_div, div_le_div_iff₀ hspos hxpos]
    linarith [hkey]
  have hK1 : 1 / (k : ℝ) = 2 * x / Real.pi := by
    rw [div_eq_div_iff (ne_of_gt hKpos) hpne]
    nlinarith [hx2K]
  have hA : 1 / (k : ℝ) * (Real.sin x)⁻¹ - 2 / Real.pi
      ≤ 2 / Real.pi * (1001 / 1000 * (17 / 100 * x ^ 2)) := by
    have h2 : 2 * x / Real.pi * (Real.sin x)⁻¹
        ≤ 2 * x / Real.pi * ((1 + 1001 / 1000 * (17 / 100 * x ^ 2)) / x) :=
      mul_le_mul_of_nonneg_left hinv (div_nonneg (mul_nonneg (by norm_num) hxpos.le) hpi0.le)
    have h3 : 2 * x / Real.pi * ((1 + 1001 / 1000 * (17 / 100 * x ^ 2)) / x)
        = 2 / Real.pi * (1 + 1001 / 1000 * (17 / 100 * x ^ 2)) := by
      linear_combination (2 * Real.pi⁻¹ * (1 + 1001 / 1000 * (17 / 100 * x ^ 2))) * hxx
    rw [hK1]
    linarith [h2, h3]
  have hxsq : x ^ 2 * (4 * (k : ℝ) ^ 2) = Real.pi ^ 2 := by
    linear_combination (x * (2 * (k : ℝ)) + Real.pi) * hx2K
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (95 / 117 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ1 : Q ≤ 1 / 100000 := by
    rw [hQ]
    calc (95 / 117 : ℝ) ^ n ≤ (95 / 117 : ℝ) ^ 64 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 100000 := by norm_num
  generalize hMg : ((n - k : ℕ) : ℝ) = M at hMN hM0 ⊢
  have hMpos : 0 ≤ 2 * Real.pi * M := mul_nonneg (by positivity) hM0
  have hMu : M * x ^ 2 ≤ Real.pi ^ 2 / 16 := by
    have hK2 : 0 < (k : ℝ) ^ 2 := pow_pos hKpos 2
    have e1 : M * x ^ 2 * (4 * (k : ℝ) ^ 2) = M * Real.pi ^ 2 := by
      linear_combination M * hxsq
    have h1 : M * Real.pi ^ 2 ≤ (k : ℝ) ^ 2 / 4 * Real.pi ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hMN (sq_nonneg Real.pi),
        mul_le_mul_of_nonneg_right hsqR (sq_nonneg Real.pi)]
    have h2 : M * x ^ 2 * (4 * (k : ℝ) ^ 2) ≤ Real.pi ^ 2 / 16 * (4 * (k : ℝ) ^ 2) := by
      rw [e1]; linarith [h1]
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hpi_sq : Real.pi ^ 2 ≤ 99225 / 10000 := by
    rw [sq]; linarith [mul_le_mul hpi2.le hpi2.le hpi0.le (by norm_num : (0 : ℝ) ≤ 3.15)]
  have hfirst : 2 * Real.pi * M * (1 / (k : ℝ) * (Real.sin x)⁻¹ - 2 / Real.pi)
      ≤ 2 * Real.pi * M * (2 / Real.pi * (1001 / 1000 * (17 / 100 * x ^ 2))) :=
    mul_le_mul_of_nonneg_left hA hMpos
  have hfirst2 : 2 * Real.pi * M * (2 / Real.pi * (1001 / 1000 * (17 / 100 * x ^ 2)))
      = 4 * (1001 / 1000 * (17 / 100)) * (M * x ^ 2) := by
    linear_combination (4 * (1001 / 1000 * (17 / 100)) * (M * x ^ 2)) * hpp
  have hfin : 4 * (1001 / 1000 * (17 / 100)) * (M * x ^ 2)
      ≤ 4 * (1001 / 1000 * (17 / 100)) * (Real.pi ^ 2 / 16) :=
    mul_le_mul_of_nonneg_left hMu (by norm_num)
  have hB : 2 / Real.pi - 1 / (k : ℝ) * Real.cot x ≤ 2 / Real.pi := by
    have : 0 ≤ 1 / (k : ℝ) * Real.cot x := mul_nonneg (by positivity) hcot
    linarith
  have hC : 0 ≤ 4 / (2 * (n : ℝ) - 1) * Q :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) hQ0
  have hY : 4 * (2 / Real.pi - 1 / (k : ℝ) * Real.cot x) / (2 * (n : ℝ) - 1) * Q
      ≤ 4 / (2 * (n : ℝ) - 1) * Q * (2 / Real.pi) := by
    have e : 4 * (2 / Real.pi - 1 / (k : ℝ) * Real.cot x) / (2 * (n : ℝ) - 1) * Q
        = 4 / (2 * (n : ℝ) - 1) * Q * (2 / Real.pi - 1 / (k : ℝ) * Real.cot x) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hB hC
  have hM2 : M / (2 * (n : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hYfin : 2 * Real.pi * M * (4 * (2 / Real.pi - 1 / (k : ℝ) * Real.cot x) / (2 * (n : ℝ) - 1) * Q)
      ≤ 16 * (1 / 100000) := by
    have hD : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
      exact ne_of_gt this
    calc 2 * Real.pi * M * (4 * (2 / Real.pi - 1 / (k : ℝ) * Real.cot x) / (2 * (n : ℝ) - 1) * Q)
        ≤ 2 * Real.pi * M * (4 / (2 * (n : ℝ) - 1) * Q * (2 / Real.pi)) :=
          mul_le_mul_of_nonneg_left hY hMpos
      _ = 16 * (M / (2 * (n : ℝ) - 1)) * Q := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          linear_combination (16 * M * (2 * (n : ℝ) - 1)⁻¹ * Q) * hpp
      _ ≤ 16 * 1 * Q := mul_le_mul_of_nonneg_right (by linarith [hM2]) hQ0
      _ ≤ 16 * (1 / 100000) := by linarith [hQ1]
  have hsplit : 2 * Real.pi * M * ((1 / (k : ℝ)) * (Real.sin x)⁻¹ - 2 / Real.pi +
      4 * (2 / Real.pi - (1 / (k : ℝ)) * Real.cot x) / (2 * (n : ℝ) - 1) * Q)
      = 2 * Real.pi * M * (1 / (k : ℝ) * (Real.sin x)⁻¹ - 2 / Real.pi)
        + 2 * Real.pi * M * (4 * (2 / Real.pi - 1 / (k : ℝ) * Real.cot x) / (2 * (n : ℝ) - 1) * Q) := by
    ring
  rw [hsplit]
  linarith [hfirst, hfirst2, hfin, hYfin, hpi_sq, hQ1]

/- ### Section 2: Planar Root Energy Finiteness and Circular Rearrangement -/

private noncomputable def energyIntegrand {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, (1 / (z - ξ j))‖

private lemma energyIntegrand_nonneg {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    0 ≤ energyIntegrand ξ z := by
  unfold energyIntegrand
  linarith [norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => (1 : ℂ) / (z - ξ j))]

private lemma measurable_energyIntegrand {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (energyIntegrand ξ) := by
  unfold energyIntegrand
  refine Measurable.sub ?_ ?_
  · refine Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_const.div (measurable_id.sub measurable_const)).norm
  · exact (Finset.measurable_sum _ fun j _ =>
      measurable_const.div (measurable_id.sub measurable_const)).norm

/-- Exact polar integral of `‖z‖⁻¹` on `closedBall 0 T`. -/
private lemma lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (‖z‖⁻¹) =
      ENNReal.ofReal (2 * Real.pi * T) := by
  rw [← MeasureTheory.lintegral_indicator measurableSet_closedBall,
      ← Complex.lintegral_comp_polarCoord_symm]
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl]
  have hfun : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi →
      ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => ENNReal.ofReal (‖z‖⁻¹))
          (Complex.polarCoord.symm p) =
        (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) p := by
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    have hp1' : 0 < p.1 := hp1
    simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
      abs_of_pos hp1', Set.mem_prod, Set.mem_Ioc, hp1', true_and, hp2, and_true, smul_eq_mul]
    split_ifs with hle
    · rw [← ENNReal.ofReal_mul hp1'.le, mul_inv_cancel₀ hp1'.ne', ENNReal.ofReal_one]
    · simp
  rw [setLIntegral_congr_fun hmeas hfun]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    intro p hp; exact ⟨hp.1.1, hp.2⟩
  rw [MeasureTheory.lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
      Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioo),
      Set.inter_eq_left.mpr hsub, setLIntegral_one, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
  rw [sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul hT, mul_comm T]

/-- Exact polar integral of `‖z‖⁻³` on `{z : ℂ | T ≤ ‖z‖}` for `0 < T`. -/
private lemma lintegral_inv_norm_cube_exterior {T : ℝ} (hT : 0 < T) :
    ∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (‖z‖⁻¹ ^ 3) =
      ENNReal.ofReal (2 * Real.pi / T) := by
  have hset_meas : MeasurableSet {z : ℂ | T ≤ ‖z‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  rw [← MeasureTheory.lintegral_indicator hset_meas,
      ← Complex.lintegral_comp_polarCoord_symm]
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl]
  have hfun : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi →
      ENNReal.ofReal p.1 •
        ({z : ℂ | T ≤ ‖z‖}).indicator (fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 3))
          (Complex.polarCoord.symm p) =
        (Set.Ici T ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q => ENNReal.ofReal (q.1 ^ (-(2 : ℝ)))) p := by
    intro p hp
    rcases hp with ⟨hp1, hp2⟩
    have hp1' : 0 < p.1 := hp1
    simp only [Set.indicator, Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hp1',
      Set.mem_prod, Set.mem_Ici, hp2, and_true, smul_eq_mul]
    split_ifs with hge
    · rw [← ENNReal.ofReal_mul hp1'.le]
      congr 1
      rw [Real.rpow_neg hp1'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hp1'.ne']
    · simp
  rw [setLIntegral_congr_fun hmeas hfun]
  have hsub : Set.Ici T ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    intro p hp; exact ⟨lt_of_lt_of_le hT hp.1, hp.2⟩
  rw [MeasureTheory.lintegral_indicator (measurableSet_Ici.prod measurableSet_Ioo),
      Measure.restrict_restrict (measurableSet_Ici.prod measurableSet_Ioo),
      Set.inter_eq_left.mpr hsub, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [MeasureTheory.lintegral_prod (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ (-(2 : ℝ))))
        (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_neg_eq_add, ← two_mul]
  rw [MeasureTheory.lintegral_mul_const _ (by fun_prop)]
  have hint_rpow : ∫⁻ r in Set.Ici T, ENNReal.ofReal (r ^ (-(2 : ℝ))) = ENNReal.ofReal (T⁻¹) := by
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici.symm]
    have hderiv : ∀ r ∈ Set.Ici T, HasDerivAt (fun x : ℝ => -x⁻¹) (r ^ (-(2 : ℝ))) r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hT hr
      have hd1 : HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(r ^ 2)⁻¹)) r :=
        (hasDerivAt_inv hr0.ne').neg
      convert hd1 using 1
      rw [neg_neg, Real.rpow_neg hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnn : ∀ r ∈ Set.Ioi T, 0 ≤ r ^ (-(2 : ℝ)) := fun r hr =>
      Real.rpow_nonneg (lt_trans hT hr).le _
    have htend : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have hint_eq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
    have hint : IntegrableOn (fun r : ℝ => r ^ (-(2 : ℝ))) (Set.Ioi T) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi hnn), hint_eq, zero_sub, neg_neg]
  rw [hint_rpow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Circular rearrangement on a disk: centering at `0` maximizes `∫_{B(0,T)} ‖z - ξ₀‖⁻¹`. -/
private lemma lintegral_inv_norm_sub_closedBall_le (ξ₀ : ℂ) {T : ℝ} (hT : 0 < T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (‖z - ξ₀‖⁻¹) ≤
      ENNReal.ofReal (2 * Real.pi * T) := by
  let B0 : Set ℂ := Metric.closedBall 0 T
  let B1 : Set ℂ := Metric.closedBall ξ₀ T
  have hB0 : MeasurableSet B0 := measurableSet_closedBall
  have hB1 : MeasurableSet B1 := measurableSet_closedBall
  have htrans : ∫⁻ z in B1, ENNReal.ofReal (‖z - ξ₀‖⁻¹) = ENNReal.ofReal (2 * Real.pi * T) := by
    have h1 : B1 = (fun z : ℂ => z - ξ₀) ⁻¹' B0 := by
      ext z; simp [B0, B1, dist_eq_norm]
    rw [h1]
    have hmp : MeasurePreserving (fun z : ℂ => z - ξ₀) volume volume :=
      measurePreserving_sub_right volume ξ₀
    have hEq := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight ξ₀)
      (fun w : ℂ => ENNReal.ofReal (‖w‖⁻¹)) B0
    simpa [hEq] using lintegral_inv_norm_closedBall hT.le
  rw [← htrans]
  have hsplit0 : ∫⁻ z in B0, ENNReal.ofReal (‖z - ξ₀‖⁻¹) =
      (∫⁻ z in B0 ∩ B1, ENNReal.ofReal (‖z - ξ₀‖⁻¹)) +
      (∫⁻ z in B0 \ B1, ENNReal.ofReal (‖z - ξ₀‖⁻¹)) := by
    rw [← MeasureTheory.lintegral_union (hB0.diff hB1) (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)]
    congr 2
    exact (Set.inter_union_sdiff B0 B1).symm
  have hsplit1 : ∫⁻ z in B1, ENNReal.ofReal (‖z - ξ₀‖⁻¹) =
      (∫⁻ z in B0 ∩ B1, ENNReal.ofReal (‖z - ξ₀‖⁻¹)) +
      (∫⁻ z in B1 \ B0, ENNReal.ofReal (‖z - ξ₀‖⁻¹)) := by
    rw [← MeasureTheory.lintegral_union (hB1.diff hB0) (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1)]
    congr 2
    rw [Set.inter_comm]
    exact (Set.inter_union_sdiff B1 B0).symm
  rw [hsplit0, hsplit1]
  refine add_le_add le_rfl ?_
  have hvol_eq : volume (B0 \ B1) = volume (B1 \ B0) := by
    have hvolB : volume B0 = volume B1 := by simp [B0, B1]
    have hfin : volume (B0 ∩ B1) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top)
    have h0 : volume B0 = volume (B0 ∩ B1) + volume (B0 \ B1) := by
      rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2) (hB0.diff hB1),
        Set.inter_union_sdiff]
    have h1 : volume B1 = volume (B0 ∩ B1) + volume (B1 \ B0) := by
      rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1) (hB1.diff hB0),
        Set.inter_comm B0 B1, Set.inter_union_sdiff]
    rw [h0, h1] at hvolB
    exact (ENNReal.add_right_inj hfin).mp hvolB
  calc ∫⁻ z in B0 \ B1, ENNReal.ofReal (‖z - ξ₀‖⁻¹)
      ≤ ∫⁻ _ in B0 \ B1, ENNReal.ofReal (T⁻¹) := by
        refine setLIntegral_mono' (hB0.diff hB1) fun z hz => ?_
        apply ENNReal.ofReal_le_ofReal
        have hgt : T < ‖z - ξ₀‖ := by
          have := hz.2
          simpa [B1, Metric.mem_closedBall, dist_eq_norm] using this
        exact inv_anti₀ hT hgt.le
    _ = ENNReal.ofReal (T⁻¹) * volume (B0 \ B1) := by simp
    _ = ENNReal.ofReal (T⁻¹) * volume (B1 \ B0) := by rw [hvol_eq]
    _ = ∫⁻ _ in B1 \ B0, ENNReal.ofReal (T⁻¹) := by simp
    _ ≤ ∫⁻ z in B1 \ B0, ENNReal.ofReal (‖z - ξ₀‖⁻¹) := by
        refine setLIntegral_mono_ae' (hB1.diff hB0) ?_
        have hne : ∀ᵐ z : ℂ ∂volume, z ≠ ξ₀ := by
          rw [ae_iff]
          simp
        filter_upwards [hne] with z hz_ne hz
        apply ENNReal.ofReal_le_ofReal
        have hle : ‖z - ξ₀‖ ≤ T := by
          simpa [B1, Metric.mem_closedBall, dist_eq_norm] using hz.1
        have hpos : 0 < ‖z - ξ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
        exact inv_anti₀ hpos hle

/-- Pointwise `O(‖z‖⁻³)` decay of the planar root energy integrand for `‖z‖ ≥ 2R + 1`. -/
private lemma energyIntegrand_le_exterior {m : ℕ} (ξ : Fin m → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hξ : ∀ j, ‖ξ j‖ ≤ R) {z : ℂ} (hz : 2 * R + 1 ≤ ‖z‖) :
    energyIntegrand ξ z ≤ 4 * (m : ℝ) * R ^ 2 * (‖z‖⁻¹ ^ 3) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp [u, hz_pos.ne']
  have hsum_re : (∑ j : Fin m, (u / (z - ξ j)).re) ≤ ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖ := by
    have hmul : ∑ j : Fin m, u / (z - ξ j) = u * ∑ j : Fin m, (1 : ℂ) / (z - ξ j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    calc (∑ j : Fin m, (u / (z - ξ j)).re)
        = (∑ j : Fin m, u / (z - ξ j)).re := (Complex.re_sum _ _).symm
      _ ≤ ‖∑ j : Fin m, u / (z - ξ j)‖ := Complex.re_le_norm _
      _ = ‖u‖ * ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖ := by rw [hmul, norm_mul]
      _ = ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖ := by rw [hu_norm, one_mul]
  have hterm : ∀ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ - (u / (z - ξ j)).re ≤
      4 * R ^ 2 * (‖z‖⁻¹ ^ 3) := by
    intro j
    set w : ℂ := z - ξ j
    have hw_ge : ‖z‖ / 2 ≤ ‖w‖ := by
      have h1 : ‖z‖ - ‖ξ j‖ ≤ ‖z - ξ j‖ := norm_sub_norm_le z (ξ j)
      have h2 := hξ j
      linarith
    have hw_pos : 0 < ‖w‖ := by linarith
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
    have huw_eq : starRingEnd ℂ u * w = (‖z‖ : ℂ) - starRingEnd ℂ u * ξ j := by
      have hzu : starRingEnd ℂ u * z = (‖z‖ : ℂ) := by
        have h1 : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [u, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, h1, pow_two]
        have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        push_cast
        exact mul_div_cancel_right₀ (‖z‖ : ℂ) hzC
      calc starRingEnd ℂ u * (z - ξ j)
          = starRingEnd ℂ u * z - starRingEnd ℂ u * ξ j := mul_sub _ _ _
        _ = (‖z‖ : ℂ) - starRingEnd ℂ u * ξ j := by rw [hzu]
    have hre_eq : (u / w).re = (starRingEnd ℂ u * w).re / ‖w‖ ^ 2 := by
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.ofReal_inv, ← div_eq_mul_inv,
        Complex.div_ofReal_re, Complex.normSq_eq_norm_sq]
      congr 1
      have h1 : u * starRingEnd ℂ w = starRingEnd ℂ (starRingEnd ℂ u * w) := by
        simp [mul_comm]
      calc (u * starRingEnd ℂ w).re = (starRingEnd ℂ (starRingEnd ℂ u * w)).re := by rw [h1]
        _ = (starRingEnd ℂ u * w).re := Complex.conj_re _
    have hnorm_uw : ‖starRingEnd ℂ u * w‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_conj, hu_norm, one_mul]
    have hre_uw_ge : ‖z‖ / 2 ≤ (starRingEnd ℂ u * w).re := by
      rw [huw_eq, Complex.sub_re, Complex.ofReal_re]
      have hle : (starRingEnd ℂ u * ξ j).re ≤ ‖starRingEnd ℂ u * ξ j‖ := Complex.re_le_norm _
      rw [norm_mul, Complex.norm_conj, hu_norm, one_mul] at hle
      linarith [hξ j]
    have him_uw_le : |(starRingEnd ℂ u * w).im| ≤ R := by
      rw [huw_eq, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
      have hle : |(starRingEnd ℂ u * ξ j).im| ≤ ‖starRingEnd ℂ u * ξ j‖ := Complex.abs_im_le_norm _
      rw [norm_mul, Complex.norm_conj, hu_norm, one_mul] at hle
      linarith [hξ j]
    have hpyth : (starRingEnd ℂ u * w).re ^ 2 + (starRingEnd ℂ u * w).im ^ 2 = ‖w‖ ^ 2 := by
      rw [← hnorm_uw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hden_pos : 0 < ‖w‖ + (starRingEnd ℂ u * w).re := by linarith
    have halg : ‖(1 : ℂ) / w‖ - (u / w).re =
        (starRingEnd ℂ u * w).im ^ 2 / (‖w‖ ^ 2 * (‖w‖ + (starRingEnd ℂ u * w).re)) := by
      rw [hre_eq, norm_div, norm_one]
      have hnum : ‖w‖ - (starRingEnd ℂ u * w).re =
          (starRingEnd ℂ u * w).im ^ 2 / (‖w‖ + (starRingEnd ℂ u * w).re) := by
        rw [eq_div_iff hden_pos.ne']
        nlinarith [hpyth]
      calc 1 / ‖w‖ - (starRingEnd ℂ u * w).re / ‖w‖ ^ 2
          = (‖w‖ - (starRingEnd ℂ u * w).re) / ‖w‖ ^ 2 := by field_simp [hw_pos.ne']
        _ = (starRingEnd ℂ u * w).im ^ 2 / (‖w‖ ^ 2 * (‖w‖ + (starRingEnd ℂ u * w).re)) := by
            rw [hnum, div_div]; ring
    rw [halg]
    have hnum_le : (starRingEnd ℂ u * w).im ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) him_uw_le 2
    have hden_ge : ‖z‖ ^ 3 / 4 ≤ ‖w‖ ^ 2 * (‖w‖ + (starRingEnd ℂ u * w).re) := by
      have h1 : (‖z‖ / 2) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by linarith) hw_ge 2
      have h2 : ‖z‖ ≤ ‖w‖ + (starRingEnd ℂ u * w).re := by linarith
      nlinarith
    have hden_pos2 : 0 < ‖z‖ ^ 3 / 4 := by positivity
    calc (starRingEnd ℂ u * w).im ^ 2 / (‖w‖ ^ 2 * (‖w‖ + (starRingEnd ℂ u * w).re))
        ≤ R ^ 2 / (‖z‖ ^ 3 / 4) :=
          div_le_div₀ (sq_nonneg R) hnum_le hden_pos2 hden_ge
      _ = 4 * R ^ 2 * (‖z‖⁻¹ ^ 3) := by field_simp [hz_pos.ne']
  unfold energyIntegrand
  calc (∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) - ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖
      ≤ (∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) - ∑ j : Fin m, (u / (z - ξ j)).re := by linarith
    _ = ∑ j : Fin m, (‖(1 : ℂ) / (z - ξ j)‖ - (u / (z - ξ j)).re) := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ _ : Fin m, (4 * R ^ 2 * (‖z‖⁻¹ ^ 3)) := Finset.sum_le_sum fun j _ => hterm j
    _ = 4 * (m : ℝ) * R ^ 2 * (‖z‖⁻¹ ^ 3) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Conjunct 1: the planar root energy is finite for any tuple `ξ : Fin m → ℂ`. -/
private lemma energy_lintegral_lt_top {m : ℕ} (ξ : Fin m → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hξ : ∀ j, ‖ξ j‖ ≤ R) :
    ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)) < ⊤ := by
  let T : ℝ := 2 * R + 1
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hB : MeasurableSet (Metric.closedBall (0 : ℂ) T) := measurableSet_closedBall
  have hE : MeasurableSet {z : ℂ | T ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hsplit : ∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z) ≤
      (∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z)) +
      (∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (energyIntegrand ξ z)) := by
    have huniv : Set.univ ⊆ Metric.closedBall (0 : ℂ) T ∪ {z : ℂ | T ≤ ‖z‖} := by
      intro z _
      simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
      exact le_total ‖z‖ T
    calc ∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)
        = ∫⁻ z in Set.univ, ENNReal.ofReal (energyIntegrand ξ z) := by simp
      _ ≤ ∫⁻ z in Metric.closedBall (0 : ℂ) T ∪ {z : ℂ | T ≤ ‖z‖},
            ENNReal.ofReal (energyIntegrand ξ z) := lintegral_mono_set huniv
      _ ≤ (∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z)) +
          (∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (energyIntegrand ξ z)) :=
            MeasureTheory.lintegral_union_le _ _ _
  have h1 : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z) < ⊤ := by
    have hle : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z) ≤
        ∑ j : Fin m, ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (‖z - ξ j‖⁻¹) := by
      rw [← MeasureTheory.lintegral_finsetSum (s := Finset.univ)
        (f := fun j (z : ℂ) => ENNReal.ofReal (‖z - ξ j‖⁻¹))
        (fun j _ => by fun_prop)]
      refine setLIntegral_mono' hB fun z _ => ?_
      have hpt : energyIntegrand ξ z ≤ ∑ j : Fin m, ‖z - ξ j‖⁻¹ := by
        unfold energyIntegrand
        have hnn : 0 ≤ ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖ := norm_nonneg _
        have hEq : ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ = ∑ j : Fin m, ‖z - ξ j‖⁻¹ := by
          refine Finset.sum_congr rfl fun j _ => by simp
        linarith
      calc ENNReal.ofReal (energyIntegrand ξ z)
          ≤ ENNReal.ofReal (∑ j : Fin m, ‖z - ξ j‖⁻¹) := ENNReal.ofReal_le_ofReal hpt
        _ = ∑ j : Fin m, ENNReal.ofReal (‖z - ξ j‖⁻¹) :=
            ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity
    calc ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z)
        ≤ ∑ j : Fin m, ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (‖z - ξ j‖⁻¹) := hle
      _ ≤ ∑ _ : Fin m, ENNReal.ofReal (2 * Real.pi * T) :=
          Finset.sum_le_sum fun j _ => lintegral_inv_norm_sub_closedBall_le (ξ j) hT_pos
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  have h2 : ∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (energyIntegrand ξ z) < ⊤ := by
    have hle : ∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (energyIntegrand ξ z) ≤
        ENNReal.ofReal (4 * (m : ℝ) * R ^ 2) *
          ∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (‖z‖⁻¹ ^ 3) := by
      rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono' hE fun z hz => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (energyIntegrand_le_exterior ξ hR hξ hz)
    calc ∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (energyIntegrand ξ z)
        ≤ ENNReal.ofReal (4 * (m : ℝ) * R ^ 2) *
            ∫⁻ z in {z : ℂ | T ≤ ‖z‖}, ENNReal.ofReal (‖z‖⁻¹ ^ 3) := hle
      _ = ENNReal.ofReal (4 * (m : ℝ) * R ^ 2) * ENNReal.ofReal (2 * Real.pi / T) := by
          rw [lintegral_inv_norm_cube_exterior hT_pos]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hsum_lt : ∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z) < ⊤ :=
    lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  have hpi_inv_lt : (ENNReal.ofReal Real.pi)⁻¹ < ⊤ := by
    rw [ENNReal.inv_lt_top]
    exact ENNReal.ofReal_pos.mpr Real.pi_pos
  exact ENNReal.mul_lt_top hpi_inv_lt hsum_lt


/- ### Section 3: Slice Count Boundedness, Compact Support, Measurability, and Rolle Comparison -/

private noncomputable def sliceRealPoly (P : ℂ[X]) (θ h φ : ℝ) : ℝ[X] :=
  sr_imP (C (Complex.exp ((φ : ℂ) * Complex.I)) *
    P.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I))))

private lemma sliceRealPoly_eval (P : ℂ[X]) (θ h φ x : ℝ) :
    (sliceRealPoly P θ h φ).eval x =
      (Complex.exp ((φ : ℂ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  unfold sliceRealPoly
  rw [sr_eval_imP, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_C]

private lemma sliceRealPoly_natDegree_le (P : ℂ[X]) (θ h φ : ℝ) :
    (sliceRealPoly P θ h φ).natDegree ≤ P.natDegree := by
  have hQ_deg : (C (Complex.exp ((φ : ℂ) * Complex.I)) *
      P.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I)))).natDegree ≤
      P.natDegree := by
    have hlin : (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I))).natDegree ≤ 1 := by
      have ha : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_add_C]
    calc (C (Complex.exp ((φ : ℂ) * Complex.I)) *
            P.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I)))).natDegree
        ≤ (C (Complex.exp ((φ : ℂ) * Complex.I))).natDegree +
            (P.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I)))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + P.natDegree * 1 := by
          rw [natDegree_C]
          exact Nat.add_le_add_left ((Polynomial.natDegree_comp_le).trans (Nat.mul_le_mul_left _ hlin)) 0
      _ = P.natDegree := by simp
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  unfold sliceRealPoly
  rw [sr_coeff_imP, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hj)]
  simp

private lemma sliceRealPoly_coeff_top {P : ℂ[X]} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d)
    (θ h φ : ℝ) :
    (sliceRealPoly P θ h φ).coeff d = Real.sin (φ + (d : ℝ) * θ) := by
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let b : ℂ := (h : ℂ) * Complex.I
  let L : ℂ[X] := C a * (X + C b)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hL_deg : L.natDegree = 1 := by
    simp only [L]
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_add_C]
  have hL_lc : L.leadingCoeff = a := by
    simp only [L]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_add_C, mul_one]
  have hcomp_deg : (P.comp L).natDegree = d := by
    rw [Polynomial.natDegree_comp, hd, hL_deg, mul_one]
  have hcomp_lc : (P.comp L).leadingCoeff = a ^ d := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hP.leadingCoeff, hd, hL_lc, one_mul]
  have hcoeff : (C (Complex.exp ((φ : ℂ) * Complex.I)) * P.comp L).coeff d =
      Complex.exp (((φ + (d : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [Polynomial.coeff_C_mul, ← hcomp_deg, Polynomial.coeff_natDegree, hcomp_lc, hcomp_deg]
    have ha_pow : a ^ d = Complex.exp (((d : ℝ) * θ : ℝ) * Complex.I) := by
      simp only [a, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [ha_pow, ← Complex.exp_add]
    congr 1; push_cast; ring
  unfold sliceRealPoly
  rw [sr_coeff_imP]
  change ((C (Complex.exp ((φ : ℂ) * Complex.I)) * P.comp L).coeff d).im = _
  rw [hcoeff, Complex.exp_ofReal_mul_I_im]

private lemma sliceSet_ncard_le {P : ℂ[X]} {d : ℕ} (_hP : P.Monic) (hd : P.natDegree = d)
    (θ h φ : ℝ) :
    {x : ℝ | (Complex.exp ((φ : ℂ) * Complex.I) *
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}.ncard ≤ d := by
  have heq : {x : ℝ | (Complex.exp ((φ : ℂ) * Complex.I) *
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | (sliceRealPoly P θ h φ).eval x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, sliceRealPoly_eval]
  rw [heq, sr_ncard_zero_set]
  calc (sliceRealPoly P θ h φ).roots.toFinset.card
      ≤ (sliceRealPoly P θ h φ).roots.card := Multiset.toFinset_card_le _
    _ ≤ (sliceRealPoly P θ h φ).natDegree := Polynomial.card_roots' _
    _ ≤ P.natDegree := sliceRealPoly_natDegree_le P θ h φ
    _ = d := hd

private lemma monic_div_pow_sub_one_le {P : ℂ[X]} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖P.eval z / z ^ d - 1‖ ≤ (∑ j ∈ Finset.range d, ‖P.coeff j‖) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d hz_ne
  have hasum : P.eval z = z ^ d + ∑ j ∈ Finset.range d, P.coeff j * z ^ j := by
    rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hP.coeff_natDegree, one_mul, add_comm]
  have hsub : P.eval z / z ^ d - 1 = ∑ j ∈ Finset.range d, P.coeff j * z ^ j / z ^ d := by
    rw [hasum, add_div, div_self hzd_ne, add_sub_cancel_left, Finset.sum_div]
  rw [hsub, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjd : j < d := Finset.mem_range.mp hj
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have hpow : ‖z‖ ^ j / ‖z‖ ^ d ≤ 1 / ‖z‖ := by
    rw [div_le_div_iff₀ (pow_pos hz_pos d) hz_pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hz (by omega)
  calc ‖P.coeff j‖ * ‖z‖ ^ j / ‖z‖ ^ d
      = ‖P.coeff j‖ * (‖z‖ ^ j / ‖z‖ ^ d) := by ring
    _ ≤ ‖P.coeff j‖ * (1 / ‖z‖) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖P.coeff j‖ / ‖z‖ := by ring

set_option maxHeartbeats 800000 in
private lemma sliceSet_ncard_eq_of_large_pos_h {P : ℂ[X]} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d)
    (hd1 : 1 ≤ d) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ θ h φ : ℝ, Real.sin (φ + (d : ℝ) * θ) ≠ 0 → R₁ ≤ h →
      {x : ℝ | (Complex.exp ((φ : ℂ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}.ncard = d := by
  let M : ℝ := ∑ j ∈ Finset.range d, ‖P.coeff j‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (4 * M + 4), by positivity, fun θ h φ hsin hh => ?_⟩
  have h1_le : 1 ≤ h := le_trans (le_max_left _ _) hh
  have h4M : 4 * M + 4 ≤ h := le_trans (le_max_right _ _) hh
  have hh_pos : 0 < h := by linarith
  have hle := sliceSet_ncard_le hP hd θ h φ
  refine le_antisymm hle ?_
  let f : ℝ → ℝ := fun x =>
    (Complex.exp ((φ : ℂ) * Complex.I) *
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im
  have hf_cont : Continuous f := by
    have hev : Continuous (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) :=
      P.continuous.comp (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))
    exact Complex.continuous_im.comp (continuous_const.mul hev)
  let α : ℝ := φ + (d : ℝ) * θ
  let K : ℤ := ⌊α / Real.pi⌋
  have hK_le : (K : ℝ) * Real.pi ≤ α := by
    have := Int.floor_le (α / Real.pi)
    exact (le_div_iff₀ Real.pi_pos).mp this
  have hK_lt : α < ((K : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one (α / Real.pi)
    exact (div_lt_iff₀ Real.pi_pos).mp this
  have hK_strict : (K : ℝ) * Real.pi < α := by
    refine lt_of_le_of_ne hK_le fun heq => hsin ?_
    change Real.sin α = 0
    rw [← heq, Real.sin_int_mul_pi]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne0 : d ≠ 0 := by omega
  have hsin_pos : 0 < |Real.sin α| := abs_pos.mpr hsin
  have hsin_sign : 0 < ((-1 : ℝ) ^ K) * Real.sin α := by
    have h0 : 0 < α - (K : ℝ) * Real.pi := by linarith
    have h1 : α - (K : ℝ) * Real.pi < Real.pi := by linarith
    have hsp : 0 < Real.sin (α - (K : ℝ) * Real.pi) := Real.sin_pos_of_pos_of_lt_pi h0 h1
    have hrel : Real.sin (α - (K : ℝ) * Real.pi) = ((-1 : ℝ) ^ K) * Real.sin α := by
      have h2 := Real.sin_add_int_mul_pi (α - (K : ℝ) * Real.pi) K
      have h3 : α - (K : ℝ) * Real.pi + (K : ℝ) * Real.pi = α := by ring
      rw [h3] at h2
      have hsq : ((-1 : ℝ) ^ K) * ((-1 : ℝ) ^ K) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
        simp [zpow_mul]
      calc Real.sin (α - (K : ℝ) * Real.pi)
          = ((-1 : ℝ) ^ K) * (((-1 : ℝ) ^ K) * Real.sin (α - (K : ℝ) * Real.pi)) := by
              rw [← mul_assoc, hsq, one_mul]
        _ = ((-1 : ℝ) ^ K) * Real.sin α := by rw [← h2]
    linarith
  have hcot_eval : ∀ t : ℝ, 0 < t → t < Real.pi →
      ∃ ε : ℂ, ‖ε‖ ≤ M * Real.sin t / h ∧
        f (h * Real.cot t) = (h / Real.sin t) ^ d *
          (Real.sin (α + (d : ℝ) * t) + (Complex.exp (((α + (d : ℝ) * t : ℝ) : ℂ) * Complex.I) * ε).im) := by
    intro t ht0 htpi
    have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * (((h * Real.cot t : ℝ) : ℂ) + (h : ℂ) * Complex.I)
    have hz_eq : z = ((h / Real.sin t : ℝ) : ℂ) * Complex.exp (((θ + t : ℝ) : ℂ) * Complex.I) := by
      have h1 : (((h * Real.cot t : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
          ((h / Real.sin t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
            Complex.I_im, mul_zero, Complex.exp_ofReal_mul_I_re, Real.cot_eq_cos_div_sin]
          ring
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.exp_ofReal_mul_I_im]
          field_simp [hst.ne']; ring
      calc z = Complex.exp ((θ : ℂ) * Complex.I) * (((h / Real.sin t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
              rw [← h1]
        _ = ((h / Real.sin t : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)) := by ring
        _ = ((h / Real.sin t : ℝ) : ℂ) * Complex.exp (((θ + t : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hz_norm : ‖z‖ = h / Real.sin t := by
      rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hh_pos hst),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hst_le1 : Real.sin t ≤ 1 := Real.sin_le_one t
    have hz_ge1 : 1 ≤ ‖z‖ := by
      rw [hz_norm, le_div_iff₀ hst]; nlinarith
    set ε : ℂ := P.eval z / z ^ d - 1
    have hε : ‖ε‖ ≤ M * Real.sin t / h := by
      calc ‖ε‖ ≤ M / ‖z‖ := monic_div_pow_sub_one_le hP hd hz_ge1
        _ = M * Real.sin t / h := by rw [hz_norm]; field_simp [hst.ne', hh_pos.ne']
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d hz_ne
    have hPz : P.eval z = z ^ d * (1 + ε) := by
      simp only [ε]; field_simp [hzd_ne]; ring
    have hzd : Complex.exp ((φ : ℂ) * Complex.I) * z ^ d =
        (((h / Real.sin t) ^ d : ℝ) : ℂ) * Complex.exp (((α + (d : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [hz_eq, mul_pow, ← Complex.exp_nat_mul]
      have hcast : (((h / Real.sin t : ℝ) : ℂ) ^ d) = (((h / Real.sin t) ^ d : ℝ) : ℂ) := by norm_cast
      rw [hcast]
      calc Complex.exp ((φ : ℂ) * Complex.I) *
            ((((h / Real.sin t) ^ d : ℝ) : ℂ) * Complex.exp ((d : ℂ) * (((θ + t : ℝ) : ℂ) * Complex.I)))
          = (((h / Real.sin t) ^ d : ℝ) : ℂ) *
              (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((d : ℂ) * (((θ + t : ℝ) : ℂ) * Complex.I))) := by ring
        _ = (((h / Real.sin t) ^ d : ℝ) : ℂ) *
              Complex.exp (((α + (d : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; simp only [α]; push_cast; ring
    refine ⟨ε, hε, ?_⟩
    change (Complex.exp ((φ : ℂ) * Complex.I) * P.eval z).im = _
    rw [hPz, ← mul_assoc, hzd, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, mul_add, mul_one, Complex.add_im, Complex.exp_ofReal_mul_I_im]
  have hδ0_exists : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < (((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ)) ∧
      s₀ < Real.pi / (2 * (d : ℝ)) ∧
      0 < ((-1 : ℝ) ^ K) * f (h * Real.cot s₀) := by
    have hgap0 : 0 < (((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ)) :=
      div_pos (by linarith) (by positivity)
    let δ : ℝ := min (min ((((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ))))
      (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt1 : δ < (((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ)) := by
      have : δ * 2 ≤ (((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ)) := by
        dsimp [δ]; linarith [min_le_left (min ((((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_left ((((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ)))]
      linarith
    have hδ_lt2 : δ < Real.pi / (2 * (d : ℝ)) := by
      have : δ * 2 ≤ Real.pi / (2 * (d : ℝ)) := by
        dsimp [δ]; linarith [min_le_left (min ((((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_right ((((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ)))]
      linarith
    have hδ_lt3 : δ ≤ |Real.sin α| / (4 * (d : ℝ)) := by
      have : δ * 2 ≤ |Real.sin α| / (4 * (d : ℝ)) := by
        dsimp [δ]; linarith [min_le_right (min ((((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_left (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))]
      linarith
    have hδ_lt4 : δ ≤ |Real.sin α| / (4 * (M + 1)) := by
      have : δ * 2 ≤ |Real.sin α| / (4 * (M + 1)) := by
        dsimp [δ]; linarith [min_le_right (min ((((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_right (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))]
      linarith
    have hδ_pi : δ < Real.pi := by
      have : Real.pi / (2 * (d : ℝ)) ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith [Real.pi_pos]
      linarith
    obtain ⟨ε, hε, heval⟩ := hcot_eval δ hδ_pos hδ_pi
    refine ⟨δ, hδ_pos, hδ_lt1, hδ_lt2, ?_⟩
    rw [heval]
    have hpow_pos : 0 < (h / Real.sin δ) ^ d :=
      pow_pos (div_pos hh_pos (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_pi)) d
    have hsin_diff : |Real.sin (α + (d : ℝ) * δ) - Real.sin α| ≤ |Real.sin α| / 4 := by
      have hlip := Real.abs_sin_sub_sin_le (α + (d : ℝ) * δ) α
      rw [add_sub_cancel_left, abs_of_pos (mul_pos hd_pos hδ_pos)] at hlip
      have h1 : (d : ℝ) * δ ≤ |Real.sin α| / 4 := by
        have := mul_le_mul_of_nonneg_left hδ_lt3 hd_pos.le
        have h2 : (d : ℝ) * (|Real.sin α| / (4 * (d : ℝ))) = |Real.sin α| / 4 := by
          field_simp [hd_pos.ne']
        linarith
      linarith
    have hε_bd : |(Complex.exp (((α + (d : ℝ) * δ : ℝ) : ℂ) * Complex.I) * ε).im| ≤ |Real.sin α| / 4 := by
      calc |(Complex.exp (((α + (d : ℝ) * δ : ℝ) : ℂ) * Complex.I) * ε).im|
          ≤ ‖Complex.exp (((α + (d : ℝ) * δ : ℝ) : ℂ) * Complex.I) * ε‖ := Complex.abs_im_le_norm _
        _ = ‖ε‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ M * Real.sin δ / h := hε
        _ ≤ (M + 1) * δ / 1 := by
            have hs_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
            have hnum : M * Real.sin δ ≤ (M + 1) * δ := by
              nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le hδ_pi.le]
            exact div_le_div₀ (by positivity) hnum (by norm_num) h1_le
        _ ≤ |Real.sin α| / 4 := by
            rw [div_one]
            have := mul_le_mul_of_nonneg_left hδ_lt4 (by linarith : (0 : ℝ) ≤ M + 1)
            have h2 : (M + 1) * (|Real.sin α| / (4 * (M + 1))) = |Real.sin α| / 4 := by
              field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
            linarith
    have habs_sign : ((-1 : ℝ) ^ K) * Real.sin α = |Real.sin α| := by
      have h1 : |((-1 : ℝ) ^ K) * Real.sin α| = |Real.sin α| := by
        rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [← h1, abs_of_pos hsin_sign]
    have hsign_abs : |((-1 : ℝ) ^ K)| = 1 := by simp [abs_zpow]
    have hinner : 0 < ((-1 : ℝ) ^ K) * (Real.sin (α + (d : ℝ) * δ) +
        (Complex.exp (((α + (d : ℝ) * δ : ℝ) : ℂ) * Complex.I) * ε).im) := by
      have h1 : |((-1 : ℝ) ^ K) * (Real.sin (α + (d : ℝ) * δ) - Real.sin α)| ≤ |Real.sin α| / 4 := by
        rw [abs_mul, hsign_abs, one_mul]; exact hsin_diff
      have h2 : |((-1 : ℝ) ^ K) * (Complex.exp (((α + (d : ℝ) * δ : ℝ) : ℂ) * Complex.I) * ε).im| ≤ |Real.sin α| / 4 := by
        rw [abs_mul, hsign_abs, one_mul]; exact hε_bd
      have h1' := (abs_le.mp h1).1
      have h2' := (abs_le.mp h2).1
      linarith [habs_sign]
    calc 0 < (h / Real.sin δ) ^ d * (((-1 : ℝ) ^ K) * (Real.sin (α + (d : ℝ) * δ) +
              (Complex.exp (((α + (d : ℝ) * δ : ℝ) : ℂ) * Complex.I) * ε).im)) :=
            mul_pos hpow_pos hinner
      _ = ((-1 : ℝ) ^ K) * ((h / Real.sin δ) ^ d * (Real.sin (α + (d : ℝ) * δ) +
              (Complex.exp (((α + (d : ℝ) * δ : ℝ) : ℂ) * Complex.I) * ε).im)) := by ring
  have hδd_exists : ∃ sd : ℝ, (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ) < sd ∧
      Real.pi - Real.pi / (2 * (d : ℝ)) < sd ∧ sd < Real.pi ∧
      0 < ((-1 : ℝ) ^ (K + (d : ℤ))) * f (h * Real.cot sd) := by
    have hgapd : 0 < Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ) := by
      have : (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ) = Real.pi - (α - (K : ℝ) * Real.pi) / (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      rw [this]; linarith [div_pos (sub_pos.mpr hK_strict) hd_pos]
    let δ : ℝ := min (min (Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ)) (Real.pi / (2 * (d : ℝ))))
      (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt1 : δ < Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ) := by
      have : δ * 2 ≤ Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ) := by
        dsimp [δ]; linarith [min_le_left (min (Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ)) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_left (Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ)) (Real.pi / (2 * (d : ℝ)))]
      linarith
    have hδ_lt2 : δ < Real.pi / (2 * (d : ℝ)) := by
      have : δ * 2 ≤ Real.pi / (2 * (d : ℝ)) := by
        dsimp [δ]; linarith [min_le_left (min (Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ)) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_right (Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ)) (Real.pi / (2 * (d : ℝ)))]
      linarith
    have hδ_lt3 : δ ≤ |Real.sin α| / (4 * (d : ℝ)) := by
      have : δ * 2 ≤ |Real.sin α| / (4 * (d : ℝ)) := by
        dsimp [δ]; linarith [min_le_right (min (Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ)) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_left (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))]
      linarith
    have hδ_lt4 : δ ≤ |Real.sin α| / (4 * (M + 1)) := by
      have : δ * 2 ≤ |Real.sin α| / (4 * (M + 1)) := by
        dsimp [δ]; linarith [min_le_right (min (Real.pi - (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ)) (Real.pi / (2 * (d : ℝ)))) (min (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))),
          min_le_right (|Real.sin α| / (4 * (d : ℝ))) (|Real.sin α| / (4 * (M + 1)))]
      linarith
    let sd : ℝ := Real.pi - δ
    have hsd_pos : 0 < sd := by
      have : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 2 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      dsimp [sd]; linarith [Real.pi_pos]
    have hsd_pi : sd < Real.pi := by dsimp [sd]; linarith
    obtain ⟨ε, hε, heval⟩ := hcot_eval sd hsd_pos hsd_pi
    refine ⟨sd, by dsimp [sd]; linarith, by dsimp [sd]; linarith, hsd_pi, ?_⟩
    rw [heval]
    have hpow_pos : 0 < (h / Real.sin sd) ^ d :=
      pow_pos (div_pos hh_pos (Real.sin_pos_of_pos_of_lt_pi hsd_pos hsd_pi)) d
    have hsin_sd : Real.sin sd = Real.sin δ := by dsimp [sd]; exact Real.sin_pi_sub δ
    have hsin_ad : Real.sin (α + (d : ℝ) * Real.pi) = ((-1 : ℝ) ^ (d : ℤ)) * Real.sin α := by
      simpa using Real.sin_add_int_mul_pi α (d : ℤ)
    have hsin_diff : |Real.sin (α + (d : ℝ) * sd) - ((-1 : ℝ) ^ (d : ℤ)) * Real.sin α| ≤ |Real.sin α| / 4 := by
      rw [← hsin_ad]
      have hlip := Real.abs_sin_sub_sin_le (α + (d : ℝ) * sd) (α + (d : ℝ) * Real.pi)
      have hsub : α + (d : ℝ) * sd - (α + (d : ℝ) * Real.pi) = -((d : ℝ) * δ) := by dsimp [sd]; ring
      rw [hsub, abs_neg, abs_of_pos (mul_pos hd_pos hδ_pos)] at hlip
      have h1 : (d : ℝ) * δ ≤ |Real.sin α| / 4 := by
        have := mul_le_mul_of_nonneg_left hδ_lt3 hd_pos.le
        have h2 : (d : ℝ) * (|Real.sin α| / (4 * (d : ℝ))) = |Real.sin α| / 4 := by
          field_simp [hd_pos.ne']
        linarith
      linarith
    have hε_bd : |(Complex.exp (((α + (d : ℝ) * sd : ℝ) : ℂ) * Complex.I) * ε).im| ≤ |Real.sin α| / 4 := by
      calc |(Complex.exp (((α + (d : ℝ) * sd : ℝ) : ℂ) * Complex.I) * ε).im|
          ≤ ‖Complex.exp (((α + (d : ℝ) * sd : ℝ) : ℂ) * Complex.I) * ε‖ := Complex.abs_im_le_norm _
        _ = ‖ε‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ M * Real.sin sd / h := hε
        _ = M * Real.sin δ / h := by rw [hsin_sd]
        _ ≤ (M + 1) * δ / 1 := by
            have hs_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
            have hnum : M * Real.sin δ ≤ (M + 1) * δ := by
              nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le (by linarith [hsd_pos] : δ ≤ Real.pi)]
            exact div_le_div₀ (by positivity) hnum (by norm_num) h1_le
        _ ≤ |Real.sin α| / 4 := by
            rw [div_one]
            have := mul_le_mul_of_nonneg_left hδ_lt4 (by linarith : (0 : ℝ) ≤ M + 1)
            have h2 : (M + 1) * (|Real.sin α| / (4 * (M + 1))) = |Real.sin α| / 4 := by
              field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
            linarith
    have habs_sign : ((-1 : ℝ) ^ (K + (d : ℤ))) * (((-1 : ℝ) ^ (d : ℤ)) * Real.sin α) = |Real.sin α| := by
      have hsq : ((-1 : ℝ) ^ (d : ℤ)) * ((-1 : ℝ) ^ (d : ℤ)) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]; simp [zpow_mul]
      have h1 : ((-1 : ℝ) ^ (K + (d : ℤ))) * (((-1 : ℝ) ^ (d : ℤ)) * Real.sin α) =
          ((-1 : ℝ) ^ K) * Real.sin α := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_assoc, ← mul_assoc ((-1 : ℝ) ^ (d : ℤ)), hsq, one_mul]
      rw [h1]
      have h2 : |((-1 : ℝ) ^ K) * Real.sin α| = |Real.sin α| := by
        rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rw [← h2, abs_of_pos hsin_sign]
    have hsign_abs : |((-1 : ℝ) ^ (K + (d : ℤ)))| = 1 := by simp [abs_zpow]
    have hinner : 0 < ((-1 : ℝ) ^ (K + (d : ℤ))) * (Real.sin (α + (d : ℝ) * sd) +
        (Complex.exp (((α + (d : ℝ) * sd : ℝ) : ℂ) * Complex.I) * ε).im) := by
      have h1 : |((-1 : ℝ) ^ (K + (d : ℤ))) * (Real.sin (α + (d : ℝ) * sd) - ((-1 : ℝ) ^ (d : ℤ)) * Real.sin α)| ≤ |Real.sin α| / 4 := by
        rw [abs_mul, hsign_abs, one_mul]; exact hsin_diff
      have h2 : |((-1 : ℝ) ^ (K + (d : ℤ))) * (Complex.exp (((α + (d : ℝ) * sd : ℝ) : ℂ) * Complex.I) * ε).im| ≤ |Real.sin α| / 4 := by
        rw [abs_mul, hsign_abs, one_mul]; exact hε_bd
      have h1' := (abs_le.mp h1).1
      have h2' := (abs_le.mp h2).1
      linarith [habs_sign]
    calc 0 < (h / Real.sin sd) ^ d * (((-1 : ℝ) ^ (K + (d : ℤ))) * (Real.sin (α + (d : ℝ) * sd) +
              (Complex.exp (((α + (d : ℝ) * sd : ℝ) : ℂ) * Complex.I) * ε).im)) :=
            mul_pos hpow_pos hinner
      _ = ((-1 : ℝ) ^ (K + (d : ℤ))) * ((h / Real.sin sd) ^ d * (Real.sin (α + (d : ℝ) * sd) +
              (Complex.exp (((α + (d : ℝ) * sd : ℝ) : ℂ) * Complex.I) * ε).im)) := by ring
  obtain ⟨s₀, hs₀_pos, hs₀_lt1, hs₀_lt2, hs₀_sign⟩ := hδ0_exists
  obtain ⟨sd, hsd_gt1, hsd_gt2, hsd_pi, hsd_sign⟩ := hδd_exists
  let s : Fin (d + 1) → ℝ := fun j =>
    if j.1 = 0 then s₀
    else if j.1 = d then sd
    else (((K : ℝ) + (j.1 : ℝ) + 1 / 2) * Real.pi - α) / (d : ℝ)
  have hs_zero : ∀ j : Fin (d + 1), j.1 = 0 → s j = s₀ := fun j hj => by
    dsimp only [s]; rw [if_pos hj]
  have hs_top : ∀ j : Fin (d + 1), j.1 = d → s j = sd := fun j hj => by
    dsimp only [s]; rw [if_neg (by omega), if_pos hj]
  have hs_mid : ∀ j : Fin (d + 1), j.1 ≠ 0 → j.1 ≠ d →
      s j = (((K : ℝ) + (j.1 : ℝ) + 1 / 2) * Real.pi - α) / (d : ℝ) := fun j h0 hd' => by
    dsimp only [s]; rw [if_neg h0, if_neg hd']
  have hs_range : ∀ j : Fin (d + 1), 0 < s j ∧ s j < Real.pi := by
    intro j
    by_cases h0 : j.1 = 0
    · rw [hs_zero j h0]
      have : Real.pi / (2 * (d : ℝ)) ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith [Real.pi_pos]
      exact ⟨hs₀_pos, lt_of_lt_of_le hs₀_lt2 this⟩
    · by_cases htop : j.1 = d
      · rw [hs_top j htop]
        have : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 2 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
        exact ⟨by linarith [Real.pi_pos], hsd_pi⟩
      · rw [hs_mid j h0 htop]
        have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (show 1 ≤ j.1 by omega)
        have hjd : (j.1 : ℝ) ≤ (d : ℝ) - 1 := by
          have : j.1 + 1 ≤ d := by omega
          have : (j.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
          linarith
        constructor
        · apply div_pos _ hd_pos
          nlinarith [Real.pi_pos]
        · rw [div_lt_iff₀ hd_pos]
          nlinarith [Real.pi_pos]
  have hs_mono : ∀ j : Fin d, s j.castSucc < s j.succ := by
    intro j
    by_cases h0 : j.1 = 0
    · rw [hs_zero j.castSucc (by simp [h0])]
      by_cases hd_eq : d = 1
      · rw [hs_top j.succ (by simp [h0, hd_eq])]
        have hmid : (((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ)) < (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ) := by
          have hdR : (d : ℝ) = 1 := by exact_mod_cast hd_eq
          rw [hdR]; linarith [sub_pos.mpr hK_lt]
        linarith
      · rw [hs_mid j.succ (by simp) (by simp; omega)]
        have hj1 : ((j.succ.1 : ℕ) : ℝ) = 1 := by simp [h0]
        rw [hj1]
        have h1 : (((K : ℝ) + 1) * Real.pi - α) / (2 * (d : ℝ)) <
            (((K : ℝ) + 1 + 1 / 2) * Real.pi - α) / (d : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hd_pos]
          nlinarith [Real.pi_pos, hK_lt]
        linarith
    · rw [hs_mid j.castSucc (by simp [h0]) (by simp; omega)]
      by_cases htop : j.1 + 1 = d
      · rw [hs_top j.succ (by simp [htop])]
        have h1 : (((K : ℝ) + (j.castSucc.1 : ℝ) + 1 / 2) * Real.pi - α) / (d : ℝ) <
            (((K : ℝ) + (d : ℝ)) * Real.pi - α) / (d : ℝ) := by
          apply div_lt_div_of_pos_right _ hd_pos
          have hjR : (j.castSucc.1 : ℝ) + 1 = (d : ℝ) := by simp; exact_mod_cast htop
          nlinarith [Real.pi_pos]
        linarith
      · rw [hs_mid j.succ (by simp) (by simp; omega)]
        apply div_lt_div_of_pos_right _ hd_pos
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        nlinarith [Real.pi_pos]
  have hs_sign : ∀ j : Fin (d + 1), 0 < ((-1 : ℝ) ^ (K + (j.1 : ℤ))) * f (h * Real.cot (s j)) := by
    intro j
    by_cases h0 : j.1 = 0
    · rw [hs_zero j h0, h0]; simpa using hs₀_sign
    · by_cases htop : j.1 = d
      · rw [hs_top j htop, htop]; exact hsd_sign
      · have hsr := hs_range j
        obtain ⟨ε, hε, heval⟩ := hcot_eval (s j) hsr.1 hsr.2
        rw [heval]
        have hpow_pos : 0 < (h / Real.sin (s j)) ^ d :=
          pow_pos (div_pos hh_pos (Real.sin_pos_of_pos_of_lt_pi hsr.1 hsr.2)) d
        have hang : α + (d : ℝ) * s j = ((K + (j.1 : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
          rw [hs_mid j h0 htop]
          field_simp [hd_pos.ne']
          push_cast; ring
        have hsin_val : Real.sin (α + (d : ℝ) * s j) = (-1 : ℝ) ^ (K + (j.1 : ℤ)) := by
          rw [hang, add_comm, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
        have hε_lt : |(Complex.exp (((α + (d : ℝ) * s j : ℝ) : ℂ) * Complex.I) * ε).im| ≤ 1 / 4 := by
          calc |(Complex.exp (((α + (d : ℝ) * s j : ℝ) : ℂ) * Complex.I) * ε).im|
              ≤ ‖Complex.exp (((α + (d : ℝ) * s j : ℝ) : ℂ) * Complex.I) * ε‖ := Complex.abs_im_le_norm _
            _ = ‖ε‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            _ ≤ M * Real.sin (s j) / h := hε
            _ ≤ M / h := div_le_div_of_nonneg_right (mul_le_of_le_one_right hM (Real.sin_le_one _)) hh_pos.le
            _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hh_pos (by norm_num)]; linarith
        have hsq : ((-1 : ℝ) ^ (K + (j.1 : ℤ))) * ((-1 : ℝ) ^ (K + (j.1 : ℤ))) = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]; simp [zpow_mul]
        have hsign_abs : |((-1 : ℝ) ^ (K + (j.1 : ℤ)))| = 1 := by simp [abs_zpow]
        have hinner : 0 < ((-1 : ℝ) ^ (K + (j.1 : ℤ))) * (Real.sin (α + (d : ℝ) * s j) +
            (Complex.exp (((α + (d : ℝ) * s j : ℝ) : ℂ) * Complex.I) * ε).im) := by
          rw [hsin_val, mul_add, hsq]
          have h2 : |((-1 : ℝ) ^ (K + (j.1 : ℤ))) * (Complex.exp (((α + (d : ℝ) * s j : ℝ) : ℂ) * Complex.I) * ε).im| ≤ 1 / 4 := by
            rw [abs_mul, hsign_abs, one_mul]; exact hε_lt
          linarith [(abs_le.mp h2).1]
        calc 0 < (h / Real.sin (s j)) ^ d * (((-1 : ℝ) ^ (K + (j.1 : ℤ))) * (Real.sin (α + (d : ℝ) * s j) +
                  (Complex.exp (((α + (d : ℝ) * s j : ℝ) : ℂ) * Complex.I) * ε).im)) :=
                mul_pos hpow_pos hinner
          _ = ((-1 : ℝ) ^ (K + (j.1 : ℤ))) * ((h / Real.sin (s j)) ^ d * (Real.sin (α + (d : ℝ) * s j) +
                  (Complex.exp (((α + (d : ℝ) * s j : ℝ) : ℂ) * Complex.I) * ε).im)) := by ring
  let x : Fin (d + 1) → ℝ := fun j => h * Real.cot (s j)
  have hx_anti : ∀ j : Fin d, x j.succ < x j.castSucc := by
    intro j
    dsimp [x]
    refine mul_lt_mul_of_pos_left ?_ hh_pos
    have ha := hs_range j.castSucc
    have hb := hs_range j.succ
    have hab := hs_mono j
    have hsa : 0 < Real.sin (s j.castSucc) := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
    have hsb : 0 < Real.sin (s j.succ) := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsb hsa]
    have hdiff : 0 < Real.sin (s j.succ - s j.castSucc) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hdiff
    linarith
  have hx_root : ∀ j : Fin d, ∃ r : ℝ, x j.succ < r ∧ r < x j.castSucc ∧ f r = 0 := by
    intro j
    have h1 := hs_sign j.castSucc
    have h2 := hs_sign j.succ
    have hneg : ((-1 : ℝ) ^ (K + (j.succ.1 : ℤ))) = -((-1 : ℝ) ^ (K + (j.castSucc.1 : ℤ))) := by
      have hval : K + (j.succ.1 : ℤ) = (K + (j.castSucc.1 : ℤ)) + 1 := by simp; omega
      rw [hval, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
    rw [hneg] at h2
    have hprod : f (x j.succ) * f (x j.castSucc) < 0 := by
      have hmul : (((-1 : ℝ) ^ (K + (j.castSucc.1 : ℤ))) * f (x j.castSucc)) *
          (-((-1 : ℝ) ^ (K + (j.castSucc.1 : ℤ))) * f (x j.succ)) > 0 := mul_pos h1 (by simpa [x] using h2)
      have hsq : ((-1 : ℝ) ^ (K + (j.castSucc.1 : ℤ))) ^ 2 = 1 := by
        rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]; simp [zpow_mul]
      have hid : (((-1 : ℝ) ^ (K + (j.castSucc.1 : ℤ))) * f (x j.castSucc)) *
          (-((-1 : ℝ) ^ (K + (j.castSucc.1 : ℤ))) * f (x j.succ)) =
          -(((-1 : ℝ) ^ (K + (j.castSucc.1 : ℤ))) ^ 2) * (f (x j.succ) * f (x j.castSucc)) := by ring
      rw [hid, hsq] at hmul
      linarith
    have hlt := hx_anti j
    rcases lt_or_gt_of_ne (show f (x j.succ) ≠ 0 by intro h0; rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod) with hlt0 | hgt0
    · have hgt1 : 0 < f (x j.castSucc) := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (f (x j.succ)) (f (x j.castSucc)) := ⟨hlt0, hgt1⟩
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo hlt.le hf_cont.continuousOn h0mem
      exact ⟨r, hr.1, hr.2, hfr⟩
    · have hlt1 : f (x j.castSucc) < 0 := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (f (x j.castSucc)) (f (x j.succ)) := ⟨hlt1, hgt0⟩
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo' hlt.le hf_cont.continuousOn h0mem
      exact ⟨r, hr.1, hr.2, hfr⟩
  choose r hr_gt hr_lt hr_zero using hx_root
  have hx_le : ∀ a b : Fin (d + 1), a.1 ≤ b.1 → x b ≤ x a := by
    intro a b hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
    induction k generalizing b with
    | zero =>
      have hEq : a = b := Fin.ext (by omega)
      rw [hEq]
    | succ m ih =>
      have hbm : a.1 ≤ b.1 - 1 := by omega
      have hprev : b.1 - 1 < d := by omega
      have h1 : x b < x ⟨b.1 - 1, by omega⟩ := by
        have hbEq : (⟨b.1 - 1, hprev⟩ : Fin d).succ = b := Fin.ext (by simp; omega)
        have hstep := hx_anti ⟨b.1 - 1, hprev⟩
        rwa [hbEq] at hstep
      have h2 : x ⟨b.1 - 1, by omega⟩ ≤ x a := ih ⟨b.1 - 1, by omega⟩ hbm (by simp; omega)
      exact le_trans h1.le h2
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 : x j.castSucc ≤ x i.succ := hx_le i.succ j.castSucc (by simp; omega)
      linarith [hr_lt j, hr_gt i]
    · have h1 : x i.castSucc ≤ x j.succ := hx_le j.succ i.castSucc (by simp; omega)
      linarith [hr_lt i, hr_gt j]
  have hsub : ((Finset.univ.image r : Finset ℝ) : Set ℝ) ⊆ {x : ℝ | f x = 0} := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, rfl⟩
    exact hr_zero j
  have hfin : {x : ℝ | f x = 0}.Finite := by
    have heq : {x : ℝ | f x = 0} = {x : ℝ | (sliceRealPoly P θ h φ).eval x = 0} := by
      ext y; simp only [Set.mem_ofPred_eq, f, sliceRealPoly_eval]
    rw [heq]
    have hne : sliceRealPoly P θ h φ ≠ 0 := by
      intro h0
      have := sliceRealPoly_coeff_top hP hd θ h φ
      rw [h0, Polynomial.coeff_zero] at this
      exact hsin this.symm
    have hset : {x : ℝ | (sliceRealPoly P θ h φ).eval x = 0} = ↑(sliceRealPoly P θ h φ).roots.toFinset := by
      ext y; simp [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    rw [hset]
    exact Finset.finite_toSet _
  calc d = (Finset.univ : Finset (Fin d)).card := by simp
    _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hr_inj).symm
    _ = ((Finset.univ.image r : Finset ℝ) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {x : ℝ | f x = 0}.ncard := Set.ncard_le_ncard hsub hfin

private lemma sliceSet_ncard_eq_of_large_abs_h {P : ℂ[X]} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d)
    (hd1 : 1 ≤ d) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ θ h φ : ℝ, Real.sin (φ + (d : ℝ) * θ) ≠ 0 → R₁ ≤ |h| →
      {x : ℝ | (Complex.exp ((φ : ℂ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}.ncard = d := by
  obtain ⟨R₁, hR₁, hpos⟩ := sliceSet_ncard_eq_of_large_pos_h hP hd hd1
  refine ⟨R₁, hR₁, fun θ h φ hsin habs => ?_⟩
  rcases le_or_gt 0 h with h0 | h0
  · rw [abs_of_nonneg h0] at habs
    exact hpos θ h φ hsin habs
  · rw [abs_of_neg h0] at habs
    have hsin' : Real.sin (φ + (d : ℝ) * (θ + Real.pi)) ≠ 0 := by
      have heq : φ + (d : ℝ) * (θ + Real.pi) = (φ + (d : ℝ) * θ) + (d : ℤ) * Real.pi := by
        push_cast; ring
      rw [heq, Real.sin_add_int_mul_pi]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hsin
    have hneg_eq := hpos (θ + Real.pi) (-h) φ hsin' habs
    have hbij : {x : ℝ | (Complex.exp ((φ : ℂ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
        Neg.neg '' {x : ℝ | (Complex.exp ((φ : ℂ) * Complex.I) *
        P.eval (Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I))).im = 0} := by
      have hexp : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [show ((θ + Real.pi : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro hy
        refine ⟨-y, ?_, neg_neg y⟩
        have harg : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) * ((y : ℂ) + (h : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
        rw [harg]; exact hy
      · rintro ⟨x, hx, rfl⟩
        have harg : Complex.exp ((θ : ℂ) * Complex.I) * (((-x : ℝ) : ℂ) + (h : ℂ) * Complex.I) =
            Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; ring
        rw [harg]; exact hx
    rw [hbij, Set.ncard_image_of_injective _ neg_injective, hneg_eq]

/- ### Section 3b: Sign-Change Count, 1D Sard Nullity, Integrability, and Rolle Comparison -/

private noncomputable def signChangeCount (d : ℕ) (f : ℝ → ℝ) : ℕ :=
  sSup {r : ℕ | r ≤ d ∧ ∃ q : Fin (r + 1) → ℚ, StrictMono q ∧
    ∀ j : Fin r, f (q j.castSucc) * f (q j.succ) < 0}

private lemma signChangeCount_le_bound (d : ℕ) (f : ℝ → ℝ) : signChangeCount d f ≤ d := by
  unfold signChangeCount
  refine csSup_le ⟨0, Nat.zero_le d, fun _ => 0, fun a b hab => by omega, fun j => Fin.elim0 j⟩ ?_
  intro r hr; exact hr.1

private lemma signChangeCount_eq_of_simple_roots {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ d) (hsimp : ∀ x : ℝ, p.eval x = 0 → p.derivative.eval x ≠ 0) :
    signChangeCount d (fun x => p.eval x) = {x : ℝ | p.eval x = 0}.ncard := by
  have hfin : {x : ℝ | p.eval x = 0}.Finite := by
    have hset : {x : ℝ | p.eval x = 0} = ↑p.roots.toFinset := by
      ext y; simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    rw [hset]; exact Finset.finite_toSet _
  have hle : signChangeCount d (fun x => p.eval x) ≤ {x : ℝ | p.eval x = 0}.ncard := by
    have hne : {r : ℕ | r ≤ d ∧ ∃ q : Fin (r + 1) → ℚ, StrictMono q ∧
        ∀ j : Fin r, p.eval ((q j.castSucc : ℚ) : ℝ) * p.eval ((q j.succ : ℚ) : ℝ) < 0}.Nonempty :=
      ⟨0, Nat.zero_le d, fun _ => 0, fun a b hab => by omega, fun j => Fin.elim0 j⟩
    have hbdd : BddAbove {r : ℕ | r ≤ d ∧ ∃ q : Fin (r + 1) → ℚ, StrictMono q ∧
        ∀ j : Fin r, p.eval ((q j.castSucc : ℚ) : ℝ) * p.eval ((q j.succ : ℚ) : ℝ) < 0} := ⟨d, fun _ hr => hr.1⟩
    obtain ⟨_, q, hq_mono, hq_sign⟩ := Nat.sSup_mem hne hbdd
    set m := signChangeCount d (fun x => p.eval x)
    have hroot : ∀ j : Fin m, ∃ x : ℝ, (q j.castSucc : ℝ) < x ∧ x < (q j.succ : ℝ) ∧ p.eval x = 0 := by
      intro j
      have hlt : (q j.castSucc : ℝ) < (q j.succ : ℝ) := by exact_mod_cast hq_mono j.castSucc_lt_succ
      have hprod : p.eval ((q j.castSucc : ℚ) : ℝ) * p.eval ((q j.succ : ℚ) : ℝ) < 0 := hq_sign j
      rcases lt_or_gt_of_ne (show p.eval ((q j.castSucc : ℚ) : ℝ) ≠ 0 by
        intro h0; rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod) with hlt0 | hgt0
      · have hgt1 : 0 < p.eval ((q j.succ : ℚ) : ℝ) := by nlinarith
        obtain ⟨x, hx, hpx⟩ := intermediate_value_Ioo hlt.le p.continuous.continuousOn ⟨hlt0, hgt1⟩
        exact ⟨x, hx.1, hx.2, hpx⟩
      · have hlt1 : p.eval ((q j.succ : ℚ) : ℝ) < 0 := by nlinarith
        obtain ⟨x, hx, hpx⟩ := intermediate_value_Ioo' hlt.le p.continuous.continuousOn ⟨hlt1, hgt0⟩
        exact ⟨x, hx.1, hx.2, hpx⟩
    choose r hr_gt hr_lt hr_zero using hroot
    have hr_inj : Function.Injective r := by
      intro i j hij
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have h1 : (q i.succ : ℝ) ≤ (q j.castSucc : ℝ) := by
          exact_mod_cast hq_mono.monotone (show i.succ ≤ j.castSucc by simp [Fin.le_def]; omega)
        linarith [hr_lt i, hr_gt j]
      · have h1 : (q j.succ : ℝ) ≤ (q i.castSucc : ℝ) := by
          exact_mod_cast hq_mono.monotone (show j.succ ≤ i.castSucc by simp [Fin.le_def]; omega)
        linarith [hr_lt j, hr_gt i]
    have hsub : ((Finset.univ.image r : Finset ℝ) : Set ℝ) ⊆ {x : ℝ | p.eval x = 0} := by
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨j, rfl⟩; exact hr_zero j
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hr_inj).symm
      _ = ((Finset.univ.image r : Finset ℝ) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ {x : ℝ | p.eval x = 0}.ncard := Set.ncard_le_ncard hsub hfin
  refine le_antisymm hle ?_
  rw [sr_ncard_zero_set]
  set S : Finset ℝ := p.roots.toFinset
  set r : ℕ := S.card
  have hr_le : r ≤ d := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg)
  by_cases hr0 : r = 0
  · omega
  let e : Fin r ↪o ℝ := S.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin r, p.eval (e j) = 0 := fun j => by
    have hmem : e j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    exact (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hmem)
  have he_no_other : ∀ x : ℝ, p.eval x = 0 → ∃ j : Fin r, e j = x := fun x hx => by
    have hmem : x ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)
    have hrg : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hmem
    exact hrg
  have hq_ex : ∀ k : Fin (r + 1), ∃ qk : ℚ,
      (∀ (hk : 0 < k.1), e ⟨k.1 - 1, by omega⟩ < (qk : ℝ)) ∧
      (∀ (hk : k.1 < r), (qk : ℝ) < e ⟨k.1, hk⟩) := by
    intro k
    by_cases h0 : k.1 = 0
    · obtain ⟨q0, hq0⟩ := exists_rat_lt (e ⟨0, by omega⟩)
      exact ⟨q0, fun hk => by omega, fun hk => by simpa [h0] using hq0⟩
    · by_cases htop : k.1 = r
      · obtain ⟨qr, hqr⟩ := exists_rat_gt (e ⟨r - 1, by omega⟩)
        exact ⟨qr, fun _ => by simpa [htop] using hqr, fun hk => by omega⟩
      · have hlt : e ⟨k.1 - 1, by omega⟩ < e ⟨k.1, by omega⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨qm, hqm1, hqm2⟩ := exists_rat_btwn hlt
        exact ⟨qm, fun _ => hqm1, fun _ => hqm2⟩
  choose q hq_gt hq_lt using hq_ex
  have hq_mono : StrictMono q := by
    intro a b hab
    have h1 : (q a : ℝ) < e ⟨a.1, by omega⟩ := hq_lt a (by omega)
    have h2 : e ⟨b.1 - 1, by omega⟩ < (q b : ℝ) := hq_gt b (by omega)
    have h3 : e ⟨a.1, by omega⟩ ≤ e ⟨b.1 - 1, by omega⟩ :=
      e.monotone (Fin.mk_le_mk.mpr (by omega))
    exact_mod_cast (lt_of_lt_of_le h1 h3).trans h2
  have hq_sign : ∀ j : Fin r, p.eval ((q j.castSucc : ℚ) : ℝ) * p.eval ((q j.succ : ℚ) : ℝ) < 0 := by
    intro j
    have ha_lt : (q j.castSucc : ℝ) < e j := hq_lt j.castSucc j.2
    have hb_gt : e j < (q j.succ : ℝ) := by
      have := hq_gt j.succ (by simp)
      simpa using this
    have hno_left : ∀ y ∈ Set.Ico (q j.castSucc : ℝ) (e j), p.eval y ≠ 0 := by
      intro y hy hpy
      obtain ⟨i, hi⟩ := he_no_other y hpy
      have hij : i < j := e.lt_iff_lt.mp (hi.symm ▸ hy.2)
      by_cases hj0 : j.1 = 0
      · omega
      · have hgt : e ⟨j.1 - 1, by omega⟩ < (q j.castSucc : ℝ) := by
          simpa using hq_gt j.castSucc (by simp; omega)
        have hle' : e i ≤ e ⟨j.1 - 1, by omega⟩ := e.monotone (show i ≤ ⟨j.1 - 1, by omega⟩ from by rw [Fin.le_def]; change i.1 ≤ j.1 - 1; have : i.1 < j.1 := hij; omega)
        linarith [hy.1, hi]
    have hno_right : ∀ y ∈ Set.Ioc (e j) (q j.succ : ℝ), p.eval y ≠ 0 := by
      intro y hy hpy
      obtain ⟨i, hi⟩ := he_no_other y hpy
      have hji : j < i := e.lt_iff_lt.mp (hi.symm ▸ hy.1)
      have hlt' : (q j.succ : ℝ) < e ⟨j.1 + 1, by omega⟩ := by
        simpa using hq_lt j.succ (by simp; omega)
      have hle' : e ⟨j.1 + 1, by omega⟩ ≤ e i := e.monotone (show ⟨j.1 + 1, by omega⟩ ≤ i from by rw [Fin.le_def]; change j.1 + 1 ≤ i.1; have : j.1 < i.1 := hji; omega)
      linarith [hy.2, hi]
    -- Local sign change across simple root e j using HasDerivAt
    have hd_at : HasDerivAt (fun x => p.eval x) (p.derivative.eval (e j)) (e j) := p.hasDerivAt (e j)
    have hd_ne : p.derivative.eval (e j) ≠ 0 := hsimp (e j) (he_mem j)
    have hslope := hd_at.tendsto_slope_zero
    have hev_nhds := Metric.tendsto_nhds.mp hslope (|p.derivative.eval (e j)| / 2) (by positivity)
    rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev_nhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_nhds
    let t : ℝ := min (min (e j - (q j.castSucc : ℝ)) ((q j.succ : ℝ) - e j)) δ / 2
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt_δ : t < δ := by
      have : t * 2 ≤ δ := by dsimp [t]; linarith [min_le_right (min (e j - (q j.castSucc : ℝ)) ((q j.succ : ℝ) - e j)) δ]
      linarith
    have ht_left : (q j.castSucc : ℝ) < e j - t := by
      have : t * 2 ≤ e j - (q j.castSucc : ℝ) := by
        dsimp [t]; linarith [min_le_left (min (e j - (q j.castSucc : ℝ)) ((q j.succ : ℝ) - e j)) δ,
          min_le_left (e j - (q j.castSucc : ℝ)) ((q j.succ : ℝ) - e j)]
      linarith
    have ht_right : e j + t < (q j.succ : ℝ) := by
      have : t * 2 ≤ (q j.succ : ℝ) - e j := by
        dsimp [t]; linarith [min_le_left (min (e j - (q j.castSucc : ℝ)) ((q j.succ : ℝ) - e j)) δ,
          min_le_right (e j - (q j.castSucc : ℝ)) ((q j.succ : ℝ) - e j)]
      linarith
    have hpos_t := hδ (y := t) (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ) (by simp [ht_pos.ne'])
    have hneg_t := hδ (y := -t) (by simpa [Real.dist_eq, abs_neg, abs_of_pos ht_pos] using ht_lt_δ) (by simp [ht_pos.ne'])
    simp only [Real.dist_eq, smul_eq_mul, he_mem j, sub_zero] at hpos_t hneg_t
    have hsign_ab : p.eval (e j - t) * p.eval (e j + t) < 0 := by
      have hp1 : |t⁻¹ * p.eval (e j + t) - p.derivative.eval (e j)| < |p.derivative.eval (e j)| / 2 := hpos_t
      have hp2 : |(-t)⁻¹ * p.eval (e j - t) - p.derivative.eval (e j)| < |p.derivative.eval (e j)| / 2 := by
        simpa [sub_eq_add_neg] using hneg_t
      rcases lt_or_gt_of_ne hd_ne with hd_lt | hd_gt
      · rw [abs_of_neg hd_lt] at hp1 hp2
        have h1 : t⁻¹ * p.eval (e j + t) < 0 := by linarith [(abs_lt.mp hp1).2]
        have h2 : (-t)⁻¹ * p.eval (e j - t) < 0 := by linarith [(abs_lt.mp hp2).2]
        have hpe1 : p.eval (e j + t) < 0 := by nlinarith [inv_pos.mpr ht_pos]
        have hpe2 : 0 < p.eval (e j - t) := by
          have : -(t⁻¹ * p.eval (e j - t)) < 0 := by simpa [inv_neg, neg_mul] using h2
          nlinarith [inv_pos.mpr ht_pos]
        nlinarith
      · rw [abs_of_pos hd_gt] at hp1 hp2
        have h1 : 0 < t⁻¹ * p.eval (e j + t) := by linarith [(abs_lt.mp hp1).1]
        have h2 : 0 < (-t)⁻¹ * p.eval (e j - t) := by linarith [(abs_lt.mp hp2).1]
        have hpe1 : 0 < p.eval (e j + t) := by nlinarith [inv_pos.mpr ht_pos]
        have hpe2 : p.eval (e j - t) < 0 := by
          have : 0 < -(t⁻¹ * p.eval (e j - t)) := by simpa [inv_neg, neg_mul] using h2
          nlinarith [inv_pos.mpr ht_pos]
        nlinarith
    have hsame_sign : ∀ a b : ℝ, a ≤ b → (∀ y ∈ Set.Icc a b, p.eval y ≠ 0) → 0 < p.eval a * p.eval b := by
      intro a b hab hnz
      by_contra hle0
      push Not at hle0
      have ha0 : p.eval a ≠ 0 := hnz a ⟨le_rfl, hab⟩
      have hb0 : p.eval b ≠ 0 := hnz b ⟨hab, le_rfl⟩
      have hlt0 : p.eval a * p.eval b < 0 := lt_of_le_of_ne hle0 (mul_ne_zero ha0 hb0)
      rcases lt_or_gt_of_ne ha0 with ha_lt | ha_gt
      · have hb_gt : 0 < p.eval b := by nlinarith
        obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc hab p.continuous.continuousOn ⟨ha_lt.le, hb_gt.le⟩
        exact hnz c hc hpc
      · have hb_lt : p.eval b < 0 := by nlinarith
        obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc' hab p.continuous.continuousOn ⟨hb_lt.le, ha_gt.le⟩
        exact hnz c hc hpc
    have hL := hsame_sign (q j.castSucc : ℝ) (e j - t) ht_left.le fun y hy =>
      hno_left y ⟨hy.1, lt_of_le_of_lt hy.2 (by linarith)⟩
    have hR := hsame_sign (e j + t) (q j.succ : ℝ) ht_right.le fun y hy =>
      hno_right y ⟨lt_of_lt_of_le (by linarith) hy.1, hy.2⟩
    have hmul : (p.eval ((q j.castSucc : ℚ) : ℝ) * p.eval (e j - t)) *
        (p.eval (e j + t) * p.eval ((q j.succ : ℚ) : ℝ)) > 0 := mul_pos hL hR
    have hpos_sq : 0 < (- (p.eval (e j - t) * p.eval (e j + t))) := by linarith
    nlinarith
  exact le_csSup ⟨d, fun _ h => h.1⟩ ⟨hr_le, q, hq_mono, hq_sign⟩

private lemma measurable_signChangeCount_slice (P : ℂ[X]) (d : ℕ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Measurable (fun z : ℝ × ℝ =>
      signChangeCount d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun r _ => ?_
  have hge_open : ∀ m : ℕ, IsOpen {z : ℝ × ℝ | m ≤ signChangeCount d
      (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)} := by
    intro m
    by_cases hm : m ≤ d
    · have heq : {z : ℝ × ℝ | m ≤ signChangeCount d
          (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)} =
          ⋃ (k : {k : ℕ // m ≤ k ∧ k ≤ d}),
          ⋃ (q : {q : Fin (k.1 + 1) → ℚ // StrictMono q}),
          ⋂ (j : Fin k.1), {z : ℝ × ℝ |
            (sliceRealPoly P z.1 z.2 (φ z.1)).eval ((q.1 j.castSucc : ℚ) : ℝ) *
            (sliceRealPoly P z.1 z.2 (φ z.1)).eval ((q.1 j.succ : ℚ) : ℝ) < 0} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
        constructor
        · intro hle
          have hne : {r : ℕ | r ≤ d ∧ ∃ q : Fin (r + 1) → ℚ, StrictMono q ∧
              ∀ j : Fin r, (sliceRealPoly P z.1 z.2 (φ z.1)).eval ((q j.castSucc : ℚ) : ℝ) *
                (sliceRealPoly P z.1 z.2 (φ z.1)).eval ((q j.succ : ℚ) : ℝ) < 0}.Nonempty :=
            ⟨0, Nat.zero_le d, fun _ => 0, fun a b hab => by omega, fun j => Fin.elim0 j⟩
          have hbdd : BddAbove {r : ℕ | r ≤ d ∧ ∃ q : Fin (r + 1) → ℚ, StrictMono q ∧
              ∀ j : Fin r, (sliceRealPoly P z.1 z.2 (φ z.1)).eval ((q j.castSucc : ℚ) : ℝ) *
                (sliceRealPoly P z.1 z.2 (φ z.1)).eval ((q j.succ : ℚ) : ℝ) < 0} := ⟨d, fun _ h => h.1⟩
          obtain ⟨hkd, q, hqm, hqs⟩ := Nat.sSup_mem hne hbdd
          exact ⟨_, ⟨hle, hkd⟩, q, hqm, hqs⟩
        · rintro ⟨k, ⟨hmk, hkd⟩, q, hqm, hqs⟩
          exact le_trans hmk (le_csSup ⟨d, fun _ h => h.1⟩ ⟨hkd, q, hqm, hqs⟩)
      rw [heq]
      refine isOpen_iUnion fun k => isOpen_iUnion fun q => isOpen_iInter_of_finite fun j => ?_
      have hcont_at : ∀ x : ℝ, Continuous (fun z : ℝ × ℝ => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x) := by
        intro x
        simp_rw [sliceRealPoly_eval]
        have h1 : Continuous (fun z : ℝ × ℝ => Complex.exp (((φ z.1 : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hφ.comp continuous_fst)).mul continuous_const)
        have h2 : Continuous (fun z : ℝ × ℝ => Complex.exp ((z.1 : ℂ) * Complex.I) * ((x : ℂ) + (z.2 : ℂ) * Complex.I)) :=
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).mul
            (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
        exact Complex.continuous_im.comp (h1.mul (P.continuous.comp h2))
      exact isOpen_lt ((hcont_at _).mul (hcont_at _)) continuous_const
    · have hempty : {z : ℝ × ℝ | m ≤ signChangeCount d
          (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (signChangeCount_le_bound d _) (by omega)
      rw [hempty]; exact isOpen_empty
  have hpre : (fun z : ℝ × ℝ => signChangeCount d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)) ⁻¹' ({r} : Set ℕ) =
      {z : ℝ × ℝ | r ≤ signChangeCount d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)} \
      {z : ℝ × ℝ | r + 1 ≤ signChangeCount d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [hpre]
  exact (hge_open r).measurableSet.diff (hge_open (r + 1)).measurableSet

/-- 1D Sard nullity: for a monic polynomial of positive degree and fixed `θ, φ`, the set of
heights `h` where the real slice polynomial has a multiple real root has Lebesgue measure zero. -/
private lemma bad_h_volume_zero {P : ℂ[X]} {d : ℕ} (_hP : P.Monic) (hd : P.natDegree = d)
    (hd1 : 1 ≤ d) (θ φ : ℝ) :
    volume {h : ℝ | ∃ x : ℝ, (sliceRealPoly P θ h φ).eval x = 0 ∧
      (sliceRealPoly P θ h φ).derivative.eval x = 0} = 0 := by
  let Q : ℂ[X] := C (Complex.exp ((φ : ℂ) * Complex.I)) *
    P.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)
  have hQ_eval : ∀ x h : ℝ, (sliceRealPoly P θ h φ).eval x = (Q.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im := by
    intro x h
    rw [sliceRealPoly_eval]
    simp [Q, eval_comp]
  have hQ_deriv : ∀ x h : ℝ,
      (sliceRealPoly P θ h φ).derivative.eval x = (Q.derivative.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im := by
    intro x h
    have h1 : sliceRealPoly P θ h φ = sr_imP (Q.comp (X + C ((h : ℂ) * Complex.I))) := by
      unfold sliceRealPoly
      congr 1
      simp only [Q, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
        Polynomial.mul_comp, Polynomial.X_comp]
    rw [h1, sr_derivative_imP, sr_eval_imP, Polynomial.derivative_comp]
    have hdX : derivative (X + C ((h : ℂ) * Complex.I) : ℂ[X]) = 1 := by simp
    rw [hdX, one_mul, eval_comp, eval_add, eval_X, eval_C]
  have hQ_deg : Q.natDegree = d := by
    have ha : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hL : (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
    simp only [Q]
    rw [Polynomial.natDegree_C_mul hφ, Polynomial.natDegree_comp, hd, hL, mul_one]
  have hQ'0 : Q.derivative ≠ 0 := by
    intro h0
    have hlc := Polynomial.coeff_derivative Q (d - 1)
    rw [h0, Polynomial.coeff_zero, show d - 1 + 1 = d by omega, ← hQ_deg, Polynomial.coeff_natDegree] at hlc
    have hQne : Q ≠ 0 := by
      intro hQ0; rw [hQ0, Polynomial.natDegree_zero] at hQ_deg; omega
    have hmul : Q.leadingCoeff * ((d : ℂ)) ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQne) (Nat.cast_ne_zero.mpr (by omega))
    have hcast : ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) := by
      have : (d - 1 : ℕ) + 1 = d := by omega
      exact_mod_cast this
    rw [hQ_deg, hcast] at hlc
    exact hmul hlc.symm
  let critSet : Set ℝ := Complex.im '' (Q.derivative.roots.toFinset : Set ℂ)
  have hcrit_zero : volume critSet = 0 :=
    ((Finset.finite_toSet _).image Complex.im).measure_zero volume
  let reg : Set ℂ := {w : ℂ | Q.derivative.eval w ≠ 0}
  have hreg_open : IsOpen reg := isOpen_ne_fun Q.derivative.continuous continuous_const
  let GoodBall (p : ℚ × ℚ × ℚ) : Prop :=
    ∃ g : ℂ → ℂ, ∀ z ∈ Metric.ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ),
      g (Q.eval z) = z ∧ Q.derivative.eval z ≠ 0 ∧
      ((Q.eval z).im = 0 →
        HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) ((Q.derivative.eval z)⁻¹).im (Q.eval z).re)
  have hgood_cover : ∀ w ∈ reg, ∃ p : ℚ × ℚ × ℚ, GoodBall p ∧
      w ∈ Metric.ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ) := by
    intro w hw
    have hsd : HasStrictDerivAt (fun z => Q.eval z) (Q.derivative.eval w) w := Q.hasStrictDerivAt w
    let e := (hsd.hasStrictFDerivAt_equiv hw).toOpenPartialHomeomorph (fun z => Q.eval z)
    have hw_src : w ∈ e.source := (hsd.hasStrictFDerivAt_equiv hw).mem_toOpenPartialHomeomorph_source
    have hopen : IsOpen (e.source ∩ reg) := e.open_source.inter hreg_open
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen w ⟨hw_src, hw⟩
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show w.re - ε / 8 < w.re + ε / 8 by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show w.im - ε / 8 < w.im + ε / 8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
    let c : ℂ := ⟨(qx : ℝ), (qy : ℝ)⟩
    have hwc : dist w c < (r : ℝ) := by
      rw [Complex.dist_eq]
      have hre : |w.re - (qx : ℝ)| < ε / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have him : |w.im - (qy : ℝ)| < ε / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc ‖w - c‖ ≤ |(w - c).re| + |(w - c).im| := Complex.norm_le_abs_re_add_abs_im (w - c)
        _ = |w.re - (qx : ℝ)| + |w.im - (qy : ℝ)| := by simp [c]
        _ < ε / 8 + ε / 8 := add_lt_add hre him
        _ < (r : ℝ) := by linarith
    have hsub : Metric.ball c (r : ℝ) ⊆ e.source ∩ reg := by
      intro z hz
      refine hball ?_
      calc dist z w ≤ dist z c + dist c w := dist_triangle z c w
        _ < (r : ℝ) + (r : ℝ) := add_lt_add hz (by rwa [dist_comm])
        _ < ε := by linarith
    refine ⟨(qx, qy, r), ⟨e.symm, fun z hz => ?_⟩, hwc⟩
    have hzs : z ∈ e.source := (hsub hz).1
    have hzr : Q.derivative.eval z ≠ 0 := (hsub hz).2
    have hleft : e.symm (Q.eval z) = z := e.left_inv hzs
    refine ⟨hleft, hzr, fun him0 => ?_⟩
    have hsdz : HasStrictDerivAt (fun u => Q.eval u) (Q.derivative.eval z) z := Q.hasStrictDerivAt z
    have hev_left : ∀ᶠ u in 𝓝 z, e.symm (Q.eval u) = u :=
      Filter.eventually_of_mem (e.open_source.mem_nhds hzs) fun u hu => e.left_inv hu
    have hderiv_g : HasDerivAt e.symm (Q.derivative.eval z)⁻¹ (Q.eval z) :=
      (hsdz.to_local_left_inverse hzr hev_left).hasDerivAt
    have hQz_real : ((Q.eval z).re : ℂ) = Q.eval z := by
      apply Complex.ext <;> simp [him0]
    have hcomp1 : HasDerivAt (fun t : ℝ => e.symm (t : ℂ)) (Q.derivative.eval z)⁻¹ (Q.eval z).re := by
      have h1 : HasDerivAt e.symm (Q.derivative.eval z)⁻¹ ((Q.eval z).re : ℂ) := by
        rwa [hQz_real]
      exact h1.comp_ofReal
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (Q.eval z).re hcomp1
  have hball_null : ∀ p : {p : ℚ × ℚ × ℚ // GoodBall p},
      volume {h : ℝ | ∃ x : ℝ,
        ((x : ℂ) + (h : ℂ) * Complex.I) ∈ Metric.ball (⟨(p.1.1 : ℝ), (p.1.2.1 : ℝ)⟩ : ℂ) (p.1.2.2 : ℝ) ∧
        (Q.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im = 0 ∧
        (Q.derivative.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im = 0} = 0 := by
    intro p
    obtain ⟨g, hg⟩ := p.2
    let f : ℝ → ℝ := fun t => (g (t : ℂ)).im
    let S : Set ℝ := {t : ℝ | ∃ z ∈ Metric.ball (⟨(p.1.1 : ℝ), (p.1.2.1 : ℝ)⟩ : ℂ) (p.1.2.2 : ℝ),
      Q.eval z = (t : ℂ) ∧ (Q.derivative.eval z).im = 0}
    have hsub : {h : ℝ | ∃ x : ℝ,
        ((x : ℂ) + (h : ℂ) * Complex.I) ∈ Metric.ball (⟨(p.1.1 : ℝ), (p.1.2.1 : ℝ)⟩ : ℂ) (p.1.2.2 : ℝ) ∧
        (Q.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im = 0 ∧
        (Q.derivative.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im = 0} ⊆ f '' S := by
      intro h ⟨x, hmem, hQim, hQ'im⟩
      set z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
      have hQz : Q.eval z = ((Q.eval z).re : ℂ) := by apply Complex.ext <;> simp [hQim]
      refine ⟨(Q.eval z).re, ⟨z, hmem, hQz, hQ'im⟩, ?_⟩
      dsimp [f]
      rw [← hQz, (hg z hmem).1]
      simp [z]
    have hzero : volume (f '' S) = 0 := by
      refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) ?_ (fun _ _ => by simp)
      intro t ⟨z, hmem, hQz, hQ'im⟩
      have hre : (Q.eval z).re = t := by rw [hQz]; simp
      have him0 : (Q.eval z).im = 0 := by rw [hQz]; simp
      have hd := (hg z hmem).2.2 him0
      rw [hre] at hd
      have hinv0 : ((Q.derivative.eval z)⁻¹).im = 0 := by
        rw [Complex.inv_im, hQ'im]; simp
      rw [hinv0] at hd
      have hfd : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) t := by
        simpa [ContinuousLinearMap.smulRight_zero] using hd.hasFDerivAt
      exact hfd.hasFDerivWithinAt
    exact measure_mono_null hsub hzero
  have hcover_all : {h : ℝ | ∃ x : ℝ, (sliceRealPoly P θ h φ).eval x = 0 ∧
      (sliceRealPoly P θ h φ).derivative.eval x = 0} ⊆
      critSet ∪ ⋃ (p : {p : ℚ × ℚ × ℚ // GoodBall p}),
        {h : ℝ | ∃ x : ℝ,
          ((x : ℂ) + (h : ℂ) * Complex.I) ∈ Metric.ball (⟨(p.1.1 : ℝ), (p.1.2.1 : ℝ)⟩ : ℂ) (p.1.2.2 : ℝ) ∧
          (Q.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im = 0 ∧
          (Q.derivative.eval ((x : ℂ) + (h : ℂ) * Complex.I)).im = 0} := by
    intro h ⟨x, h0, h1⟩
    rw [hQ_eval] at h0
    rw [hQ_deriv] at h1
    set z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
    by_cases hz : Q.derivative.eval z = 0
    · left
      refine ⟨z, ?_, by simp [z]⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ'0]
      exact hz
    · right
      obtain ⟨p, hgp, hmem⟩ := hgood_cover z hz
      exact Set.mem_iUnion.mpr ⟨⟨p, hgp⟩, x, hmem, h0, h1⟩
  refine measure_mono_null hcover_all ?_
  exact measure_union_null hcrit_zero (measure_iUnion_null hball_null)

/-- For a monic polynomial `P` of degree `d ≥ 1` and continuous phase `φ : ℝ → ℝ` with
`sin (φ θ + d * θ) ≠ 0` for a.e. `θ ∈ Ioo 0 π`, the real-slice deficit is integrable in `h`
for a.e. `θ` and its `h`-integral is integrable on `Ioo 0 π`. -/
private lemma slice_deficit_integrable {P : ℂ[X]} {d : ℕ} (hP : P.Monic) (hd : P.natDegree = d)
    (hd1 : 1 ≤ d) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hsin_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Real.sin (φ θ + (d : ℝ) * θ) ≠ 0) :
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => (d : ℝ) -
        (({x : ℝ | (Complex.exp (((φ θ : ℝ) : ℂ) * Complex.I) *
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((d : ℝ) -
      (({x : ℝ | (Complex.exp (((φ θ : ℝ) : ℂ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))
      (Set.Ioo (0 : ℝ) Real.pi) := by
  obtain ⟨R₁, hR₁, hlarge⟩ := sliceSet_ncard_eq_of_large_abs_h hP hd hd1
  let sc : ℝ × ℝ → ℝ := fun z =>
    if |z.2| < R₁ then (d : ℝ) - (signChangeCount d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x) : ℝ)
    else 0
  have hsc_meas : Measurable sc := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_const
    · exact measurable_const.sub ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_signChangeCount_slice P d φ hφ))
  have hsc_bound : ∀ z : ℝ × ℝ, ‖sc z‖ ≤ (Set.Ioo (-R₁) R₁).indicator (fun _ => (d : ℝ)) z.2 := by
    intro z
    dsimp [sc]
    split_ifs with hlt
    · have hmem : z.2 ∈ Set.Ioo (-R₁) R₁ := abs_lt.mp hlt
      rw [Set.indicator_of_mem hmem]
      have hle := signChangeCount_le_bound d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x)
      have hleR : (signChangeCount d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]
      linarith [Nat.cast_nonneg (α := ℝ) (signChangeCount d (fun x => (sliceRealPoly P z.1 z.2 (φ z.1)).eval x))]
    · rw [abs_zero]
      exact Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg d) _
  have hdom_int : Integrable (fun h : ℝ => (Set.Ioo (-R₁) R₁).indicator (fun _ => (d : ℝ)) h) :=
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Ioo
  have hsc_int_h : ∀ θ : ℝ, Integrable (fun h : ℝ => sc (θ, h)) := fun θ =>
    hdom_int.mono' (hsc_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => hsc_bound (θ, h))
  have hae_eq_h : ∀ θ : ℝ, Real.sin (φ θ + (d : ℝ) * θ) ≠ 0 →
      (fun h : ℝ => (d : ℝ) -
        (({x : ℝ | (Complex.exp (((φ θ : ℝ) : ℂ) * Complex.I) *
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))
      =ᵐ[volume] (fun h : ℝ => sc (θ, h)) := by
    intro θ hsin
    have hnull := bad_h_volume_zero hP hd hd1 θ (φ θ)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
    dsimp [sc]
    split_ifs with hlt
    · have hp_ne : sliceRealPoly P θ h (φ θ) ≠ 0 := by
        intro h0
        have := sliceRealPoly_coeff_top hP hd θ h (φ θ)
        rw [h0, Polynomial.coeff_zero] at this
        exact hsin this.symm
      have hsimp : ∀ x : ℝ, (sliceRealPoly P θ h (φ θ)).eval x = 0 →
          (sliceRealPoly P θ h (φ θ)).derivative.eval x ≠ 0 := by
        intro x hx hdx
        exact hh ⟨x, hx, hdx⟩
      have heq_set : {x : ℝ | (Complex.exp (((φ θ : ℝ) : ℂ) * Complex.I) *
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
          {x : ℝ | (sliceRealPoly P θ h (φ θ)).eval x = 0} := by
        ext x; simp only [Set.mem_ofPred_eq, sliceRealPoly_eval]
      rw [heq_set, ← signChangeCount_eq_of_simple_roots hp_ne (hd ▸ sliceRealPoly_natDegree_le P θ h (φ θ)) hsimp]
    · push Not at hlt
      rw [hlarge θ h (φ θ) hsin hlt, sub_self]
  have hint_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => (d : ℝ) -
        (({x : ℝ | (Complex.exp (((φ θ : ℝ) : ℂ) * Complex.I) *
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
    filter_upwards [hsin_ae] with θ hsin
    exact (hsc_int_h θ).congr (hae_eq_h θ hsin).symm
  refine ⟨hint_ae, ?_⟩
  have houter_sc : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, sc (θ, h)) (Set.Ioo (0 : ℝ) Real.pi) := by
    have hmeas_outer : StronglyMeasurable (fun θ : ℝ => ∫ h : ℝ, sc (θ, h)) :=
      hsc_meas.stronglyMeasurable.integral_prod_right
    have hbound_outer : ∀ θ : ℝ, ‖∫ h : ℝ, sc (θ, h)‖ ≤ ∫ h : ℝ, (Set.Ioo (-R₁) R₁).indicator (fun _ => (d : ℝ)) h := by
      intro θ
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono (hsc_int_h θ).norm hdom_int fun h => hsc_bound (θ, h))
    exact (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).mono'
      hmeas_outer.aestronglyMeasurable (Filter.Eventually.of_forall hbound_outer)
  refine houter_sc.congr_fun_ae ?_
  filter_upwards [hsin_ae] with θ hsin
  exact integral_congr_ae (hae_eq_h θ hsin).symm

/-- For `n ≥ 1`, `Real.sin (n * θ) ≠ 0` for a.e. `θ ∈ Ioo 0 π`. -/
private lemma sin_nat_mul_ae_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), Real.sin ((n : ℝ) * θ) ≠ 0 := by
  have hfin : ({θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.sin ((n : ℝ) * θ) = 0}).Finite := by
    have hsub : {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.sin ((n : ℝ) * θ) = 0} ⊆
        (fun j : Fin n => ((j.1 : ℝ) * Real.pi / (n : ℝ))) '' Set.univ := by
      intro θ ⟨⟨hθ0, hθpi⟩, hsin⟩
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨j, hj⟩ := hsin
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_pos : 0 < j := by
        by_contra hle; push Not at hle
        have : (j : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) Real.pi_pos.le
        nlinarith
      have hj_lt : j < (n : ℤ) := by
        by_contra hge; push Not at hge
        have : (n : ℝ) * Real.pi ≤ (j : ℝ) * Real.pi :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
        nlinarith
      refine ⟨⟨j.toNat, by omega⟩, Set.mem_univ _, ?_⟩
      have hcast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      dsimp only
      rw [hcast, hj, mul_div_cancel_left₀ _ hn_pos.ne']
    exact (Set.finite_univ.image _).subset hsub
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  have hset_eq : {a : ℝ | ¬Real.sin ((n : ℝ) * a) ≠ 0} ∩ Set.Ioo (0 : ℝ) Real.pi =
      {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.sin ((n : ℝ) * θ) = 0} := by
    ext θ; simp [and_comm]
  rw [hset_eq]
  exact hfin.measure_zero volume

/-- Integrated Rolle bound: `Λ_k(0) ≤ Δ(G, ℝ)`. -/
private lemma lambda_k_le_delta {n k : ℕ} (hn : 256 ≤ n) (_hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n) (hcG : G.coeff (n - 1) = 0) :
    let Gk : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (((n - k : ℕ) : ℝ) -
      (({x : ℝ | (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
    (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
  intro Gk
  have hGk_props := monicIteratedDerivative_props (by omega : k < n) G hG hdG hcG
  have hGk_monic : Gk.Monic := hGk_props.1
  have hGk_deg : Gk.natDegree = n - k := hGk_props.2.1
  have hsin_G : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Real.sin ((0 : ℝ) + (n : ℝ) * θ) ≠ 0 := by
    simpa using sin_nat_mul_ae_ne_zero n (by omega)
  have hsin_Gk : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Real.sin ((k : ℝ) * θ + ((n - k : ℕ) : ℝ) * θ) ≠ 0 := by
    have hsum : ∀ θ : ℝ, (k : ℝ) * θ + ((n - k : ℕ) : ℝ) * θ = (n : ℝ) * θ := by
      intro θ
      have hnk : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le (by omega)
      linear_combination θ * hnk
    simpa [hsum] using sin_nat_mul_ae_ne_zero n (by omega)
  have hint_G := slice_deficit_integrable hG hdG (by omega) (fun _ => 0) continuous_const hsin_G
  have hint_Gk := slice_deficit_integrable hGk_monic hGk_deg (by omega) (fun θ => (k : ℝ) * θ)
    (continuous_const.mul continuous_id) hsin_Gk
  have hscale_set : ∀ θ h : ℝ,
      {x : ℝ | (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        ((Polynomial.derivative^[k] G).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)))).im = 0} := by
    intro θ h
    have hpos : (0 : ℝ) < (n.descFactorial k : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))
    ext x
    simp only [Set.mem_ofPred_eq, Gk, eval_mul, eval_C]
    have hcast : (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
    have hmul : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        ((n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) =
        (((n.descFactorial k : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * (Polynomial.derivative^[k] G).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) := by
      rw [hcast]; push_cast; ring
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_eq_zero, or_iff_right hpos.ne']
  have hG_simp : ∀ θ h : ℝ,
      {x : ℝ | (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) *
        G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} := by
    intro θ h; ext x; simp
  have hint_G1 : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => (n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
    simpa [hG_simp] using hint_G.1
  have hint_G2 : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))
      (Set.Ioo (0 : ℝ) Real.pi) := by
    simpa [hG_simp] using hint_G.2
  have hGk_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (((n - k : ℕ) : ℝ) -
      (({x : ℝ | (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))
      (Set.Ioo (0 : ℝ) Real.pi) := hint_Gk.2
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine integral_mono_ae hGk_int hint_G2 ?_
  filter_upwards [hint_Gk.1, hint_G1] with θ hGk_i hG_i
  refine integral_mono hGk_i hG_i fun h => ?_
  have hrolle := slice_rolle G θ h k
  rw [← hscale_set θ h] at hrolle
  have hrolleR : (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) ≤
      (({x : ℝ | (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) + (k : ℝ) := by
    exact_mod_cast hrolle
  have hsub_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  linarith

/- ### Section 4: 2D Multiplicity-Counting Area Formula on `|z| ≤ T` -/

/-- General 2D multiplicity-counting area formula on `ℂ → ℂ` via Mathlib's inverse function
theorem, fixed-dimension Sard lemma, and change of variables. -/
private lemma area_formula_multiplicity (f : ℂ → ℂ) (f' : ℂ → (ℂ →L[ℝ] ℂ))
    (U : Set ℂ) (hU : IsOpen U) (hfd : ∀ z ∈ U, HasStrictFDerivAt f (f' z) z)
    (hdet_cont : ContinuousOn (fun z => (f' z).det) U)
    (S : Set ℂ) (hSm : MeasurableSet S) (hSU : S ⊆ U) :
    AEMeasurable (fun y : ℂ => Measure.count (S ∩ f ⁻¹' {y})) volume ∧
    ∫⁻ y : ℂ, Measure.count (S ∩ f ⁻¹' {y}) = ∫⁻ z in S, ENNReal.ofReal |(f' z).det| := by
  classical
  let U_reg : Set ℂ := U ∩ {z : ℂ | (f' z).det ≠ 0}
  have hU_reg_open : IsOpen U_reg := hdet_cont.isOpen_inter_preimage hU isOpen_ne
  let S_reg : Set ℂ := S ∩ U_reg
  let S_crit : Set ℂ := S \ U_reg
  have hS_reg_meas : MeasurableSet S_reg := hSm.inter hU_reg_open.measurableSet
  have hS_crit_meas : MeasurableSet S_crit := hSm.diff hU_reg_open.measurableSet
  have hS_crit_det : ∀ z ∈ S_crit, (f' z).det = 0 := by
    intro z hz
    by_contra hne
    exact hz.2 ⟨hSU hz.1, hne⟩
  have hcrit_img_zero : volume (f '' S_crit) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := f') (fun z hz => (hfd z (hSU hz.1)).hasFDerivAt.hasFDerivWithinAt) hS_crit_det
  have hlhs_ae : (fun y : ℂ => Measure.count (S ∩ f ⁻¹' {y})) =ᵐ[volume]
      (fun y : ℂ => Measure.count (S_reg ∩ f ⁻¹' {y})) := by
    filter_upwards [compl_mem_ae_iff.mpr hcrit_img_zero] with y hy
    congr 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, S_reg]
    constructor
    · rintro ⟨hzS, hfz⟩
      refine ⟨⟨hzS, ?_⟩, hfz⟩
      by_contra hnot
      exact hy ⟨z, ⟨hzS, hnot⟩, hfz⟩
    · rintro ⟨⟨hzS, _⟩, hfz⟩
      exact ⟨hzS, hfz⟩
  have hrhs_split : ∫⁻ z in S, ENNReal.ofReal |(f' z).det| =
      ∫⁻ z in S_reg, ENNReal.ofReal |(f' z).det| := by
    have hunion : S = S_reg ∪ S_crit := (Set.inter_union_sdiff S U_reg).symm
    have hdisj : Disjoint S_reg S_crit := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    rw [hunion, MeasureTheory.lintegral_union hS_crit_meas hdisj]
    have hzero : ∫⁻ z in S_crit, ENNReal.ofReal |(f' z).det| = 0 := by
      have h0 : ∀ z ∈ S_crit, ENNReal.ofReal |(f' z).det| = 0 := fun z hz => by
        rw [hS_crit_det z hz, abs_zero, ENNReal.ofReal_zero]
      rw [MeasureTheory.setLIntegral_congr_fun hS_crit_meas h0]
      simp
    rw [hzero, add_zero]
  suffices hreg : AEMeasurable (fun y : ℂ => Measure.count (S_reg ∩ f ⁻¹' {y})) volume ∧
      ∫⁻ y : ℂ, Measure.count (S_reg ∩ f ⁻¹' {y}) = ∫⁻ z in S_reg, ENNReal.ofReal |(f' z).det| by
    exact ⟨hreg.1.congr hlhs_ae.symm, by rw [MeasureTheory.lintegral_congr_ae hlhs_ae, hrhs_split, hreg.2]⟩
  let GoodBall (p : ℚ × ℚ × ℚ) : Prop :=
    Metric.ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ) ⊆ U_reg ∧
    Set.InjOn f (Metric.ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ))
  have hcover : ∀ z ∈ U_reg, ∃ p : ℚ × ℚ × ℚ, GoodBall p ∧
      z ∈ Metric.ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ) := by
    intro z hz
    have hdet : (f' z).det ≠ 0 := hz.2
    let eL : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero (f' z).toLinearMap hdet).toContinuousLinearEquiv
    have hfd_eL : HasStrictFDerivAt f (eL : ℂ →L[ℝ] ℂ) z := by
      have heq : (eL : ℂ →L[ℝ] ℂ) = f' z := by
        ext w; rfl
      rw [heq]; exact hfd z hz.1
    let e := hfd_eL.toOpenPartialHomeomorph f
    have hz_src : z ∈ e.source := hfd_eL.mem_toOpenPartialHomeomorph_source
    have hopen : IsOpen (e.source ∩ U_reg) := e.open_source.inter hU_reg_open
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen z ⟨hz_src, hz⟩
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
    let c : ℂ := ⟨(qx : ℝ), (qy : ℝ)⟩
    have hzc : dist z c < (r : ℝ) := by
      rw [Complex.dist_eq]
      have hre : |z.re - (qx : ℝ)| < ε / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have him : |z.im - (qy : ℝ)| < ε / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc ‖z - c‖ ≤ |(z - c).re| + |(z - c).im| := Complex.norm_le_abs_re_add_abs_im (z - c)
        _ = |z.re - (qx : ℝ)| + |z.im - (qy : ℝ)| := by simp [c]
        _ < ε / 8 + ε / 8 := add_lt_add hre him
        _ < (r : ℝ) := by linarith
    have hsub : Metric.ball c (r : ℝ) ⊆ e.source ∩ U_reg := by
      intro w hw
      refine hball ?_
      calc dist w z ≤ dist w c + dist c z := dist_triangle w c z
        _ < (r : ℝ) + (r : ℝ) := add_lt_add hw (by rwa [dist_comm])
        _ < ε := by linarith
    refine ⟨(qx, qy, r), ⟨fun w hw => (hsub hw).2, ?_⟩, hzc⟩
    have hcoe : (e : ℂ → ℂ) = f := hfd_eL.toOpenPartialHomeomorph_coe
    have hinj := e.injOn.mono (fun w hw => (hsub hw).1)
    rwa [hcoe] at hinj
  by_cases hU_empty : U_reg = ∅
  · have hS0 : S_reg = ∅ := by simp [S_reg, hU_empty]
    exact ⟨by simp [hS0], by simp [hS0]⟩
  · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hU_empty
    obtain ⟨p₀, hp₀, _⟩ := hcover z₀ hz₀
    have : Nonempty {p : ℚ × ℚ × ℚ // GoodBall p} := ⟨⟨p₀, hp₀⟩⟩
    obtain ⟨enum, henum⟩ := exists_surjective_nat {p : ℚ × ℚ × ℚ // GoodBall p}
    let B : ℕ → Set ℂ := fun n =>
      Metric.ball (⟨((enum n).1.1 : ℝ), ((enum n).1.2.1 : ℝ)⟩ : ℂ) ((enum n).1.2.2 : ℝ)
    let E : ℕ → Set ℂ := fun n => S_reg ∩ (B n \ ⋃ i < n, B i)
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
      hS_reg_meas.inter (Metric.isOpen_ball.measurableSet.diff
        (MeasurableSet.biUnion (Set.to_countable _) fun _ _ => Metric.isOpen_ball.measurableSet))
    have hE_disj : Pairwise (Function.onFun Disjoint E) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hzi hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hzj.2.2 (Set.mem_biUnion hlt hzi.2.1)
      · exact hzi.2.2 (Set.mem_biUnion hgt hzj.2.1)
    have hE_union : (⋃ n : ℕ, E n) = S_reg := by
      ext z
      simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨_, hzS, _⟩; exact hzS
      · intro hzS
        obtain ⟨p, hp, hzp⟩ := hcover z hzS.2
        obtain ⟨n₀, hn₀⟩ := henum ⟨p, hp⟩
        have hex : ∃ n : ℕ, z ∈ B n := ⟨n₀, by simpa [B, hn₀] using hzp⟩
        let n := Nat.find hex
        refine ⟨n, hzS, Nat.find_spec hex, ?_⟩
        intro hmem
        rcases hmem with ⟨i, hi, hzi⟩
        exact Nat.find_min hex hi hzi
    have hE_inj : ∀ n, Set.InjOn f (E n) := fun n =>
      (enum n).2.2.mono fun _ hz => hz.2.1
    have hE_sub : ∀ n, E n ⊆ U := fun n z hz => (enum n).2.1 hz.2.1 |>.1
    have hE_img_meas : ∀ n, MeasurableSet (f '' E n) := fun n =>
      MeasureTheory.measurable_image_of_fderivWithin (hE_meas n)
        (fun z hz => (hfd z (hE_sub n hz)).hasFDerivAt.hasFDerivWithinAt) (hE_inj n)
    have hE_vol : ∀ n, volume (f '' E n) = ∫⁻ z in E n, ENNReal.ofReal |(f' z).det| := fun n =>
      (MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume (hE_meas n)
        (fun z hz => (hfd z (hE_sub n hz)).hasFDerivAt.hasFDerivWithinAt) (hE_inj n)).symm
    have hcount_pt : ∀ y : ℂ, Measure.count (S_reg ∩ f ⁻¹' {y}) =
        ∑' n : ℕ, (f '' E n).indicator (1 : ℂ → ℝ≥0∞) y := by
      intro y
      have hdecomp : S_reg ∩ f ⁻¹' {y} = ⋃ n : ℕ, (E n ∩ f ⁻¹' {y}) := by
        rw [← hE_union, Set.iUnion_inter]
      have hdisj_y : Pairwise (Function.onFun Disjoint (fun n => E n ∩ f ⁻¹' {y})) := by
        intro i j hij
        exact (hE_disj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hpiece_meas : ∀ n, MeasurableSet (E n ∩ f ⁻¹' {y}) := by
        intro n
        by_cases hy : y ∈ f '' E n
        · obtain ⟨z, hzE, hfz⟩ := hy
          have hsing : E n ∩ f ⁻¹' {y} = {z} := by
            ext w
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hwE, hfw⟩; exact hE_inj n hwE hzE (hfw.trans hfz.symm)
            · rintro rfl; exact ⟨hzE, hfz⟩
          rw [hsing]; exact measurableSet_singleton z
        · have hemp : E n ∩ f ⁻¹' {y} = ∅ := by
            ext w
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hwE, hfw⟩; exact hy ⟨w, hwE, hfw⟩
          rw [hemp]; exact MeasurableSet.empty
      rw [hdecomp, MeasureTheory.measure_iUnion hdisj_y hpiece_meas]
      refine tsum_congr fun n => ?_
      by_cases hy : y ∈ f '' E n
      · rw [Set.indicator_of_mem hy]
        obtain ⟨z, hzE, hfz⟩ := hy
        have hsing : E n ∩ f ⁻¹' {y} = {z} := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hwE, hfw⟩; exact hE_inj n hwE hzE (hfw.trans hfz.symm)
          · rintro rfl; exact ⟨hzE, hfz⟩
        rw [hsing, Measure.count_singleton]; rfl
      · rw [Set.indicator_of_notMem hy]
        have hemp : E n ∩ f ⁻¹' {y} = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hwE, hfw⟩
          exact hy ⟨w, hwE, hfw⟩
        rw [hemp, measure_empty]
    refine ⟨?_, ?_⟩
    · have hmeas_sum : Measurable (fun y : ℂ => ∑' n : ℕ, (f '' E n).indicator (1 : ℂ → ℝ≥0∞) y) :=
        Measurable.tsum fun n => measurable_const.indicator (hE_img_meas n)
      have heq_fn : (fun y : ℂ => Measure.count (S_reg ∩ f ⁻¹' {y})) =
          (fun y : ℂ => ∑' n : ℕ, (f '' E n).indicator (1 : ℂ → ℝ≥0∞) y) := funext hcount_pt
      rw [heq_fn]
      exact hmeas_sum.aemeasurable
    calc ∫⁻ y : ℂ, Measure.count (S_reg ∩ f ⁻¹' {y})
        = ∫⁻ y : ℂ, ∑' n : ℕ, (f '' E n).indicator (1 : ℂ → ℝ≥0∞) y := by
            simp_rw [hcount_pt]
      _ = ∑' n : ℕ, ∫⁻ y : ℂ, (f '' E n).indicator (1 : ℂ → ℝ≥0∞) y :=
            MeasureTheory.lintegral_tsum fun n => (measurable_const.indicator (hE_img_meas n)).aemeasurable
      _ = ∑' n : ℕ, volume (f '' E n) := by
            refine tsum_congr fun n => ?_
            rw [MeasureTheory.lintegral_indicator_one (hE_img_meas n)]
      _ = ∑' n : ℕ, ∫⁻ z in E n, ENNReal.ofReal |(f' z).det| := by
            simp_rw [hE_vol]
      _ = ∫⁻ z in ⋃ n : ℕ, E n, ENNReal.ofReal |(f' z).det| :=
            (MeasureTheory.lintegral_iUnion hE_meas hE_disj _).symm
      _ = ∫⁻ z in S_reg, ENNReal.ofReal |(f' z).det| := by rw [hE_union]

/-- The zero locus `{z : ℂ | (P.eval z).im = 0}` of a nonconstant monic polynomial has 2D
Lebesgue measure zero. -/
private lemma poly_im_eq_zero_volume_zero {P : ℂ[X]} {m : ℕ} (hP : P.Monic) (hd : P.natDegree = m)
    (hm : 1 ≤ m) :
    volume {z : ℂ | (P.eval z).im = 0} = 0 := by
  let θ : ℝ := Real.pi / (2 * (m : ℝ))
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hsin_ne : Real.sin ((0 : ℝ) + (m : ℝ) * θ) ≠ 0 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (0 : ℝ) + (m : ℝ) * θ = Real.pi / 2 := by dsimp [θ]; field_simp [hm_ne]; ring
    rw [heq, Real.sin_pi_div_two]
    norm_num
  have hrot_mp : MeasurePreserving (fun z : ℂ => a * z) volume volume := by
    let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun z => a * z
        invFun := fun z => a⁻¹ * z
        map_add' := fun x y => mul_add a x y
        map_smul' := fun r x => by simp [Complex.real_smul]; ring
        left_inv := fun z => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
        right_inv := fun z => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
        norm_map' := fun z => by dsimp; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] }
    exact rot.measurePreserving
  have hmeas_set : MeasurableSet {z : ℂ | (P.eval z).im = 0} :=
    (isClosed_eq (Complex.continuous_im.comp P.continuous) continuous_const).measurableSet
  have hpre : volume {z : ℂ | (P.eval z).im = 0} = volume {z : ℂ | (P.eval (a * z)).im = 0} := by
    have := hrot_mp.measure_preimage hmeas_set.nullMeasurableSet
    simpa [Set.preimage] using this.symm
  rw [hpre]
  let S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (P.eval (a * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0}
  have hS2_meas : MeasurableSet S2 := by
    refine (isClosed_eq ?_ continuous_const).measurableSet
    exact Complex.continuous_im.comp (P.continuous.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))))
  have hvol_eq : volume {z : ℂ | (P.eval (a * z)).im = 0} = (volume.prod volume) S2 := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have h1 := hmp.measure_preimage hS2_meas.nullMeasurableSet
    rw [← Measure.volume_eq_prod, ← h1]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S2, Complex.measurableEquivRealProd_apply]
    have hz : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
    rw [hz]
  rw [hvol_eq, Measure.prod_apply_symm hS2_meas]
  have hslice_zero : ∀ h : ℝ, volume ((fun x : ℝ => (x, h)) ⁻¹' S2) = 0 := by
    intro h
    have hfin : ((fun x : ℝ => (x, h)) ⁻¹' S2).Finite := by
      have heq : ((fun x : ℝ => (x, h)) ⁻¹' S2) = {x : ℝ | (sliceRealPoly P θ h 0).eval x = 0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S2, sliceRealPoly_eval, a]
        simp
      rw [heq]
      have hne : sliceRealPoly P θ h 0 ≠ 0 := by
        intro h0
        have := sliceRealPoly_coeff_top hP hd θ h 0
        rw [h0, Polynomial.coeff_zero] at this
        exact hsin_ne this.symm
      have hset : {x : ℝ | (sliceRealPoly P θ h 0).eval x = 0} = ↑(sliceRealPoly P θ h 0).roots.toFinset := by
        ext x; simp [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      rw [hset]
      exact Finset.finite_toSet _
    exact hfin.measure_zero volume
  simp [hslice_zero]

/-- The `π`-periodic angular sampling kernel `P_k(v) = k⁻¹ ∑_{j=0}^{k-1} |sin((v + j π) / k)|`. -/
private noncomputable def P_k (k : ℕ) (v : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j : Fin k, |Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ))|

private lemma P_k_nonneg (k : ℕ) (v : ℝ) : 0 ≤ P_k k v := by
  unfold P_k
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma P_k_add_pi {k : ℕ} (hk : 1 ≤ k) (v : ℝ) : P_k k (v + Real.pi) = P_k k v := by
  unfold P_k
  congr 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : Fin k ≃ Fin k :=
    { toFun := fun j => ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun j => ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j => by
        ext; dsimp
        by_cases hj : j.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hj, show j.1 + 1 + k - 1 = j.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        · have hjEq : j.1 + 1 = k := by omega
          have hkm1 : k - 1 < k := by omega
          rw [hjEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hkm1]; omega
      right_inv := fun j => by
        ext; dsimp
        by_cases hj : j.1 = 0
        · have hkm1 : k - 1 < k := by omega
          rw [hj, zero_add, Nat.mod_eq_of_lt hkm1, show k - 1 + 1 = k by omega, Nat.mod_self]
        · have hjm1 : j.1 - 1 < k := by omega
          rw [show j.1 + k - 1 = (j.1 - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hjm1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2] }
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [e]
  by_cases hj : j.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hj]
    congr 2; push_cast; ring
  · have hjEq : j.1 + 1 = k := by omega
    rw [hjEq, Nat.mod_self]
    have hshift : (v + Real.pi + (j.1 : ℝ) * Real.pi) / (k : ℝ) =
        (v + ((0 : ℕ) : ℝ) * Real.pi) / (k : ℝ) + Real.pi := by
      have hjR : (j.1 : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hjEq
      field_simp [hk_ne]
      linear_combination Real.pi * hjR
    rw [hshift, Real.sin_add_pi, abs_neg]

private lemma P_k_add_int_mul_pi {k : ℕ} (hk : 1 ≤ k) (v : ℝ) (n : ℤ) :
    P_k k (v + (n : ℝ) * Real.pi) = P_k k v := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢
    rw [show v + ((m : ℝ) + 1) * Real.pi = (v + (m : ℝ) * Real.pi) + Real.pi by ring,
      P_k_add_pi hk, ih]
  | pred m ih =>
    push_cast at ih ⊢
    have h1 := P_k_add_pi hk (v + (-(m : ℝ) - 1) * Real.pi)
    rw [show v + (-(m : ℝ) - 1) * Real.pi + Real.pi = v + -(m : ℝ) * Real.pi by ring] at h1
    simpa [sub_eq_add_neg, neg_add] using h1.symm.trans ih

/-- The `j`-th local source-angle branch `θ_j(z) ∈ (jπ/k, (j+1)π/k)` on `U_cut = {Im(Gk z) ≠ 0}`. -/
private noncomputable def thetaBranch (Gk : ℂ[X]) (k : ℕ) (j : Fin k) (z : ℂ) : ℝ :=
  ((if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg) +
    (j.1 : ℝ) * Real.pi) / (k : ℝ)

private noncomputable def phiBranch (Gk : ℂ[X]) (k : ℕ) (j : Fin k) (z : ℂ) : ℂ :=
  ⟨thetaBranch Gk k j z, (Complex.exp (-(thetaBranch Gk k j z : ℂ) * Complex.I) * z).im⟩

private noncomputable def phiBranchDeriv (Gk : ℂ[X]) (k : ℕ) (j : Fin k) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let θ := thetaBranch Gk k j z
  let v := Gk.derivative.eval z / Gk.eval z
  let dθ : ℂ →L[ℝ] ℝ := (-(k : ℝ)⁻¹) • (Complex.imCLM.comp ((v • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))
  let dh : ℂ →L[ℝ] ℝ :=
    (Complex.imCLM.comp (((Complex.exp (-(θ : ℂ) * Complex.I)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) -
    ((Complex.exp (-(θ : ℂ) * Complex.I) * z).re) • dθ
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (dθ.prod dh)

private lemma hasStrictFDerivAt_thetaBranch (Gk : ℂ[X]) {k : ℕ} (_hk : 1 ≤ k) (j : Fin k)
    {z : ℂ} (hz : (Gk.eval z).im ≠ 0) :
    HasStrictFDerivAt (thetaBranch Gk k j)
      ((-(k : ℝ)⁻¹) • (Complex.imCLM.comp
        (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) z := by
  have hslit : Gk.eval z ∈ Complex.slitPlane := Or.inr hz
  have hlog : HasStrictDerivAt (fun w => Complex.log (Gk.eval w)) (Gk.derivative.eval z / Gk.eval z) z := by
    have h1 := (Complex.hasStrictDerivAt_log hslit).comp z (Gk.hasStrictDerivAt z)
    rwa [inv_mul_eq_div] at h1
  have harg : HasStrictFDerivAt (fun w => (Gk.eval w).arg)
      (Complex.imCLM.comp (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z := by
    have heq : (fun w => (Gk.eval w).arg) = (fun w => (Complex.log (Gk.eval w)).im) := by
      ext w; exact (Complex.log_im _).symm
    rw [heq]
    have hfd := Complex.imCLM.hasStrictFDerivAt.comp z (hlog.hasStrictFDerivAt.restrictScalars ℝ)
    have hder : Complex.imCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (Gk.derivative.eval z / Gk.eval z)).restrictScalars ℝ) =
        Complex.imCLM.comp (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) := by
      ext w; simp [mul_comm]
    rwa [hder] at hfd
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hev : (fun w => (-(Gk.eval w).arg + (j.1 : ℝ) * Real.pi) / (k : ℝ)) =ᶠ[𝓝 z]
        thetaBranch Gk k j := by
      have hopen : IsOpen {w : ℂ | (Gk.eval w).im < 0} :=
        isOpen_lt (Complex.continuous_im.comp Gk.continuous) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with w hw
      simp [thetaBranch, not_lt.mpr hw.le]
    have h1 : HasStrictFDerivAt (fun w => (-(Gk.eval w).arg + (j.1 : ℝ) * Real.pi) / (k : ℝ))
        ((-(k : ℝ)⁻¹) • (Complex.imCLM.comp
          (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) z := by
      have hsub := (harg.neg.add_const ((j.1 : ℝ) * Real.pi)).const_mul (k : ℝ)⁻¹
      have hfn : (fun y => (k : ℝ)⁻¹ * ((-fun w => (Gk.eval w).arg) y + (j.1 : ℝ) * Real.pi)) =
          (fun w => (-(Gk.eval w).arg + (j.1 : ℝ) * Real.pi) / (k : ℝ)) :=
        funext fun w => by simp; ring
      have hder : (k : ℝ)⁻¹ • (-(Complex.imCLM.comp
            (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) =
          (-(k : ℝ)⁻¹) • (Complex.imCLM.comp
            (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) := by
        ext w; simp [smul_neg]
      rw [hfn, hder] at hsub
      exact hsub
    exact h1.congr_of_eventuallyEq hev
  · have hev : (fun w => (Real.pi - (Gk.eval w).arg + (j.1 : ℝ) * Real.pi) / (k : ℝ)) =ᶠ[𝓝 z]
        thetaBranch Gk k j := by
      have hopen : IsOpen {w : ℂ | 0 < (Gk.eval w).im} :=
        isOpen_lt continuous_const (Complex.continuous_im.comp Gk.continuous)
      filter_upwards [hopen.mem_nhds hgt] with w hw
      simp [thetaBranch, hw]
    have h1 : HasStrictFDerivAt (fun w => (Real.pi - (Gk.eval w).arg + (j.1 : ℝ) * Real.pi) / (k : ℝ))
        ((-(k : ℝ)⁻¹) • (Complex.imCLM.comp
          (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) z := by
      have hsub := ((hasStrictFDerivAt_const Real.pi z).sub harg |>.add_const ((j.1 : ℝ) * Real.pi)).const_mul (k : ℝ)⁻¹
      have hfn : (fun y : ℂ => (k : ℝ)⁻¹ * (((fun _ : ℂ => Real.pi) - fun w => (Gk.eval w).arg) y + (j.1 : ℝ) * Real.pi)) =
          (fun w => (Real.pi - (Gk.eval w).arg + (j.1 : ℝ) * Real.pi) / (k : ℝ)) :=
        funext fun w => by simp; ring
      have hder : (k : ℝ)⁻¹ • ((0 : ℂ →L[ℝ] ℝ) - (Complex.imCLM.comp
            (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) =
          (-(k : ℝ)⁻¹) • (Complex.imCLM.comp
            (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) := by
        ext w; simp
      rw [hfn, hder] at hsub
      exact hsub
    exact h1.congr_of_eventuallyEq hev

private lemma hasStrictFDerivAt_phiBranch (Gk : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) (j : Fin k)
    {z : ℂ} (hz : (Gk.eval z).im ≠ 0) :
    HasStrictFDerivAt (phiBranch Gk k j) (phiBranchDeriv Gk k j z) z := by
  let θ := thetaBranch Gk k j z
  let dθ : ℂ →L[ℝ] ℝ := (-(k : ℝ)⁻¹) • (Complex.imCLM.comp
    (((Gk.derivative.eval z / Gk.eval z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))
  have hdθ : HasStrictFDerivAt (thetaBranch Gk k j) dθ z := hasStrictFDerivAt_thetaBranch Gk hk j hz
  let mulC (c : ℂ) : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have harg_d : HasStrictFDerivAt (fun w => -(thetaBranch Gk k j w : ℂ) * Complex.I)
      ((mulC (-Complex.I)).comp (Complex.ofRealCLM.comp dθ)) z := by
    have h1 := (mulC (-Complex.I)).hasStrictFDerivAt.comp z (Complex.ofRealCLM.hasStrictFDerivAt.comp z hdθ)
    have hfn : (fun w => (mulC (-Complex.I)) (Complex.ofRealCLM (thetaBranch Gk k j w))) =
        (fun w => -(thetaBranch Gk k j w : ℂ) * Complex.I) := funext fun w => by
      change (-Complex.I) * (thetaBranch Gk k j w : ℂ) = _
      ring
    rwa [hfn] at h1
  have hexp_d : HasStrictFDerivAt (fun w => Complex.exp (-(thetaBranch Gk k j w : ℂ) * Complex.I))
      ((mulC (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I))).comp (Complex.ofRealCLM.comp dθ)) z := by
    have h2 := ((Complex.hasStrictDerivAt_exp (-(θ : ℂ) * Complex.I)).hasStrictFDerivAt.restrictScalars ℝ).comp z harg_d
    have hder : ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-(θ : ℂ) * Complex.I))).restrictScalars ℝ).comp
        ((mulC (-Complex.I)).comp (Complex.ofRealCLM.comp dθ)) =
        (mulC (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I))).comp (Complex.ofRealCLM.comp dθ) := by
      ext w
      simp [mulC]; ring
    rwa [hder] at h2
  have hprod_d : HasStrictFDerivAt (fun w => Complex.exp (-(thetaBranch Gk k j w : ℂ) * Complex.I) * w)
      (mulC (Complex.exp (-(θ : ℂ) * Complex.I)) +
       (mulC (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) * z)).comp (Complex.ofRealCLM.comp dθ)) z := by
    have hm := hexp_d.mul (hasStrictFDerivAt_id z)
    have hfn : ((fun w => Complex.exp (-(thetaBranch Gk k j w : ℂ) * Complex.I)) * id) =
        (fun w => Complex.exp (-(thetaBranch Gk k j w : ℂ) * Complex.I) * w) := rfl
    rw [hfn] at hm
    have hder : Complex.exp (-(thetaBranch Gk k j z : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ +
        id z • ((mulC (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I))).comp (Complex.ofRealCLM.comp dθ)) =
        mulC (Complex.exp (-(θ : ℂ) * Complex.I)) +
        (mulC (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) * z)).comp (Complex.ofRealCLM.comp dθ) := by
      ext w
      simp [mulC, θ]; ring
    rwa [hder] at hm
  have hdh : HasStrictFDerivAt (fun w => (Complex.exp (-(thetaBranch Gk k j w : ℂ) * Complex.I) * w).im)
      ((Complex.imCLM.comp (mulC (Complex.exp (-(θ : ℂ) * Complex.I)))) -
       ((Complex.exp (-(θ : ℂ) * Complex.I) * z).re) • dθ) z := by
    have h1 := Complex.imCLM.hasStrictFDerivAt.comp z hprod_d
    have hder : Complex.imCLM.comp (mulC (Complex.exp (-(θ : ℂ) * Complex.I)) +
          (mulC (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) * z)).comp (Complex.ofRealCLM.comp dθ)) =
        (Complex.imCLM.comp (mulC (Complex.exp (-(θ : ℂ) * Complex.I)))) -
          ((Complex.exp (-(θ : ℂ) * Complex.I) * z).re) • dθ := by
      ext w
      change (Complex.exp (-(θ : ℂ) * Complex.I) * w +
          (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) * z) * (dθ w : ℂ)).im =
        (Complex.exp (-(θ : ℂ) * Complex.I) * w).im -
          (Complex.exp (-(θ : ℂ) * Complex.I) * z).re * dθ w
      rw [Complex.add_im]
      have him : ((-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) * z) * (dθ w : ℂ)).im =
          -(Complex.exp (-(θ : ℂ) * Complex.I) * z).re * dθ w := by
        have hEq : (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) * z) * (dθ w : ℂ) =
            -(Complex.I * (Complex.exp (-(θ : ℂ) * Complex.I) * z) * (dθ w : ℂ)) := by ring
        rw [hEq, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
          Complex.I_mul_im]
        ring
      linarith
    rwa [hder] at h1
  have hpair := hdθ.prodMk hdh
  have hcomp := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasStrictFDerivAt.comp z hpair
  have hfn : (fun x => (Complex.equivRealProdCLM.symm.toContinuousLinearMap)
      (thetaBranch Gk k j x, (Complex.exp (-(thetaBranch Gk k j x : ℂ) * Complex.I) * x).im)) =
      phiBranch Gk k j := by
    funext x
    apply Complex.ext <;> simp [phiBranch, Complex.equivRealProdCLM_symm_apply]
  rwa [hfn] at hcomp

private lemma det_phiBranchDeriv (Gk : ℂ[X]) (k : ℕ) (j : Fin k) (z : ℂ) :
    (phiBranchDeriv Gk k j z).det =
      -(k : ℝ)⁻¹ * (Complex.exp ((thetaBranch Gk k j z : ℂ) * Complex.I) *
        (Gk.derivative.eval z / Gk.eval z)).im := by
  change LinearMap.det ((phiBranchDeriv Gk k j z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  set θ := thetaBranch Gk k j z
  set v := Gk.derivative.eval z / Gk.eval z
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((phiBranchDeriv Gk k j z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) 0 0 = -(k : ℝ)⁻¹ * v.im := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, phiBranchDeriv, v]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((phiBranchDeriv Gk k j z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) 0 1 = -(k : ℝ)⁻¹ * v.re := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, phiBranchDeriv, v]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((phiBranchDeriv Gk k j z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) 1 0 =
      -Real.sin θ - (Complex.exp (-(θ : ℂ) * Complex.I) * z).re * (-(k : ℝ)⁻¹ * v.im) := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, phiBranchDeriv, θ, v]
    rw [show -((thetaBranch Gk k j z : ℂ) * Complex.I) = ((-thetaBranch Gk k j z : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      ((phiBranchDeriv Gk k j z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) 1 1 =
      Real.cos θ - (Complex.exp (-(θ : ℂ) * Complex.I) * z).re * (-(k : ℝ)⁻¹ * v.re) := by
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, phiBranchDeriv, θ, v]
    rw [show -((thetaBranch Gk k j z : ℂ) * Complex.I) = ((-thetaBranch Gk k j z : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [h00, h01, h10, h11]
  have hprod_im : (Complex.exp ((θ : ℂ) * Complex.I) * v).im = Real.cos θ * v.im + Real.sin θ * v.re := by
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hprod_im]
  ring

private lemma sum_abs_det_phiBranchDeriv (Gk : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (_hz : (Gk.eval z).im ≠ 0) :
    (∑ j : Fin k, |(phiBranchDeriv Gk k j z).det|) =
      ‖Gk.derivative.eval z / Gk.eval z‖ *
        P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) := by
  set v : ℂ := Gk.derivative.eval z / Gk.eval z
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hv : v = 0
  · simp [det_phiBranchDeriv, hv, v]
  · have hv_polar : v = (‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I) := by
      exact (Complex.norm_mul_exp_arg_mul_I v).symm
    have hterm : ∀ j : Fin k, |(phiBranchDeriv Gk k j z).det| =
        (k : ℝ)⁻¹ * ‖v‖ * |Real.sin (thetaBranch Gk k j z + v.arg)| := by
      intro j
      rw [det_phiBranchDeriv, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hk_pos)]
      have him : (Complex.exp ((thetaBranch Gk k j z : ℂ) * Complex.I) * v).im =
          ‖v‖ * Real.sin (thetaBranch Gk k j z + v.arg) := by
        conv_lhs => rw [hv_polar]
        have hmul : Complex.exp ((thetaBranch Gk k j z : ℂ) * Complex.I) *
            ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) =
            (‖v‖ : ℂ) * Complex.exp (((thetaBranch Gk k j z + v.arg : ℝ) : ℂ) * Complex.I) := by
          rw [← mul_assoc, mul_comm (Complex.exp _) (‖v‖ : ℂ), mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
      rw [him, abs_mul, abs_of_nonneg (norm_nonneg v)]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    set α : ℝ := if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg
    have hPk_eq : (∑ j : Fin k, |Real.sin (thetaBranch Gk k j z + v.arg)|) =
        (k : ℝ) * P_k k (α + (k : ℝ) * v.arg) := by
      unfold P_k
      rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      simp only [thetaBranch, α]
      field_simp [hk_pos.ne']
      ring
    have hshift : P_k k (α + (k : ℝ) * v.arg) = P_k k (-(Gk.eval z).arg + (k : ℝ) * v.arg) := by
      dsimp only [α]
      split_ifs with hpos
      · rw [show Real.pi - (Gk.eval z).arg + (k : ℝ) * v.arg =
            (-(Gk.eval z).arg + (k : ℝ) * v.arg) + Real.pi by ring]
        exact P_k_add_pi hk _
      · rfl
    rw [hPk_eq, hshift]
    field_simp [hk_pos.ne']

/-- Exact 2D area formula on `|z| ≤ T`: the integrated slice zero count inside `closedBall 0 T`
equals the planar integral of `‖Gk'(z)/Gk(z)‖ * P_k(-arg Gk(z) + k * arg(Gk'(z)/Gk(z)))`. -/
private lemma disk_slice_count_eq_area_integral {Gk : ℂ[X]} {m k : ℕ}
    (hGk : Gk.Monic) (hdGk : Gk.natDegree = m) (hm : 1 ≤ m) (hk : 2 ≤ k) {T : ℝ} (_hT : 0 < T) :
    (∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      AEMeasurable (fun h : ℝ =>
        (({x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
          (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
            Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ≥0∞)) volume) ∧
    AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
      (({x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
        (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ≥0∞))
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)) ∧
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (({x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
        (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ≥0∞) =
    ∫⁻ z in Metric.closedBall (0 : ℂ) T,
      ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
        P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)) := by
  let U_cut : Set ℂ := {z : ℂ | (Gk.eval z).im ≠ 0}
  have hU_open : IsOpen U_cut := isOpen_ne_fun (Complex.continuous_im.comp Gk.continuous) continuous_const
  let S : Set ℂ := U_cut ∩ Metric.closedBall (0 : ℂ) T
  have hS_meas : MeasurableSet S := hU_open.measurableSet.inter measurableSet_closedBall
  have hS_sub : S ⊆ U_cut := Set.inter_subset_left
  have hk1 : 1 ≤ k := by omega
  have hcont_det : ∀ j : Fin k, ContinuousOn (fun z => (phiBranchDeriv Gk k j z).det) U_cut := by
    intro j
    have heq : (fun z => (phiBranchDeriv Gk k j z).det) =
        (fun z => -(k : ℝ)⁻¹ * (Complex.exp ((thetaBranch Gk k j z : ℂ) * Complex.I) *
          (Gk.derivative.eval z / Gk.eval z)).im) := by
      ext z; exact det_phiBranchDeriv Gk k j z
    rw [heq]
    have hθ_cont : ContinuousOn (thetaBranch Gk k j) U_cut := fun z hz =>
      (hasStrictFDerivAt_thetaBranch Gk hk1 j hz).continuousAt.continuousWithinAt
    have hV_cont : ContinuousOn (fun z => Gk.derivative.eval z / Gk.eval z) U_cut :=
      Gk.derivative.continuous.continuousOn.div Gk.continuous.continuousOn fun z hz h0 =>
        hz (by rw [h0]; simp)
    exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hθ_cont).mul continuousOn_const)).mul hV_cont))
  have harea : ∀ j : Fin k,
      AEMeasurable (fun y : ℂ => Measure.count (S ∩ (phiBranch Gk k j) ⁻¹' {y})) volume ∧
      ∫⁻ y : ℂ, Measure.count (S ∩ (phiBranch Gk k j) ⁻¹' {y}) =
        ∫⁻ z in S, ENNReal.ofReal |(phiBranchDeriv Gk k j z).det| := fun j =>
    area_formula_multiplicity (phiBranch Gk k j) (phiBranchDeriv Gk k j) U_cut hU_open
      (fun z hz => hasStrictFDerivAt_phiBranch Gk hk1 j hz) (hcont_det j) S hS_meas hS_sub
  have hsum_eq :
      ∫⁻ y : ℂ, ∑ j : Fin k, Measure.count (S ∩ (phiBranch Gk k j) ⁻¹' {y}) =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T,
        ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
          P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)) := by
    have hdet_meas : ∀ j : Fin k, AEMeasurable (fun z : ℂ => ENNReal.ofReal |(phiBranchDeriv Gk k j z).det|)
        (volume.restrict S) := fun j =>
      ((hcont_det j).mono hS_sub |>.abs.aemeasurable hS_meas).ennreal_ofReal
    have hrhs_S : ∫⁻ z in S, ∑ j : Fin k, ENNReal.ofReal |(phiBranchDeriv Gk k j z).det| =
        ∫⁻ z in Metric.closedBall (0 : ℂ) T,
          ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
            P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)) := by
      have hcongr_S : ∫⁻ z in S, ∑ j : Fin k, ENNReal.ofReal |(phiBranchDeriv Gk k j z).det| =
          ∫⁻ z in S, ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
            P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)) := by
        refine setLIntegral_congr_fun hS_meas fun z hz => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _),
          sum_abs_det_phiBranchDeriv Gk hk1 hz.1]
      rw [hcongr_S]
      refine setLIntegral_congr ?_
      have hnull : volume (Metric.closedBall (0 : ℂ) T \ S) = 0 := by
        refine measure_mono_null (fun z hz => ?_) (poly_im_eq_zero_volume_zero hGk hdGk hm)
        by_contra hne
        exact hz.2 ⟨hne, hz.1⟩
      have hsub0 : S \ Metric.closedBall (0 : ℂ) T = ∅ := by
        ext z; simp [S]
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [hsub0, measure_empty], hnull⟩
    calc ∫⁻ y : ℂ, ∑ j : Fin k, Measure.count (S ∩ (phiBranch Gk k j) ⁻¹' {y})
        = ∑ j : Fin k, ∫⁻ y : ℂ, Measure.count (S ∩ (phiBranch Gk k j) ⁻¹' {y}) :=
            MeasureTheory.lintegral_finsetSum' _ fun j _ => (harea j).1
      _ = ∑ j : Fin k, ∫⁻ z in S, ENNReal.ofReal |(phiBranchDeriv Gk k j z).det| :=
            Finset.sum_congr rfl fun j _ => (harea j).2
      _ = ∫⁻ z in S, ∑ j : Fin k, ENNReal.ofReal |(phiBranchDeriv Gk k j z).det| :=
            (MeasureTheory.lintegral_finsetSum' _ fun j _ => hdet_meas j).symm
      _ = ∫⁻ z in Metric.closedBall (0 : ℂ) T,
            ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
              P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)) := hrhs_S
  let F : ℂ → ℝ≥0∞ := fun y => ∑ j : Fin k, Measure.count (S ∩ (phiBranch Gk k j) ⁻¹' {y})
  have hF_meas : AEMeasurable F volume :=
    Finset.aemeasurable_fun_sum _ fun j _ => (harea j).1
  have hF_zero_out : ∀ y : ℂ, y.re ∉ Set.Ioo (0 : ℝ) Real.pi → F y = 0 := by
    intro y hy
    dsimp [F]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hemp : S ∩ (phiBranch Gk k j) ⁻¹' {y} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hzS, hφ⟩
      have hre : thetaBranch Gk k j z = y.re := by
        have := congrArg Complex.re hφ
        simpa [phiBranch] using this
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hα_pos : 0 < (if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg) ∧
          (if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg) < Real.pi := by
        rcases lt_or_gt_of_ne hzS.1 with hlt | hgt
        · rw [if_neg (not_lt.mpr hlt.le)]
          have ha1 := Complex.arg_neg_iff.mpr hlt
          have ha2 := Complex.neg_pi_lt_arg (Gk.eval z)
          exact ⟨by linarith, by linarith⟩
        · rw [if_pos hgt]
          have ha1 : 0 < (Gk.eval z).arg := by
            have hsin : 0 < Real.sin (Gk.eval z).arg := by
              rw [Complex.sin_arg]
              exact div_pos hgt (norm_pos_iff.mpr fun h0 => by simp [h0] at hgt)
            by_contra hle
            push Not at hle
            have hneg_pi := Complex.neg_pi_lt_arg (Gk.eval z)
            have hsin_le : Real.sin (Gk.eval z).arg ≤ 0 :=
              Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hneg_pi.le
            linarith
          have ha2 := Complex.arg_le_pi (Gk.eval z)
          have hne_pi : (Gk.eval z).arg ≠ Real.pi := by
            intro hpi
            have h0 := (Complex.arg_eq_pi_iff.mp hpi).2
            linarith
          exact ⟨by linarith [lt_of_le_of_ne ha2 hne_pi], by linarith⟩
      have hθ_mem : thetaBranch Gk k j z ∈ Set.Ioo (0 : ℝ) Real.pi := by
        unfold thetaBranch
        have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
        have hj1 : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
        constructor
        · apply div_pos _ hk_pos
          nlinarith [Real.pi_pos]
        · rw [div_lt_iff₀ hk_pos]
          nlinarith [Real.pi_pos]
      exact hy (hre ▸ hθ_mem)
    rw [hemp, measure_empty]
  have hF_prod : ∫⁻ y : ℂ, F y = ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, F ⟨θ, h⟩ := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have h1 := hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding F
    have h2 : ∫⁻ y : ℂ, F y = ∫⁻ p : ℝ × ℝ, F ⟨p.1, p.2⟩ := by
      simpa [Complex.measurableEquivRealProd_symm_apply] using h1.symm
    rw [h2, Measure.volume_eq_prod]
    have hF2_meas : AEMeasurable (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have hcomp := AEMeasurable.comp_quasiMeasurePreserving hF_meas hmp.quasiMeasurePreserving
      simpa [Function.comp_def, Complex.measurableEquivRealProd_symm_apply] using hcomp
    rw [MeasureTheory.lintegral_prod _ hF2_meas]
    have hsupp : ∀ θ : ℝ, θ ∉ Set.Ioo (0 : ℝ) Real.pi → (∫⁻ h : ℝ, F ⟨θ, h⟩) = 0 := by
      intro θ hθ
      simp [hF_zero_out ⟨θ, _⟩ hθ]
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
    congr 1; ext θ
    by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hθ]
    · rw [Set.indicator_of_notMem hθ, hsupp θ hθ]
  have hF2_meas' : AEMeasurable (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) (volume.prod volume) := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← Measure.volume_eq_prod]
    have hcomp := AEMeasurable.comp_quasiMeasurePreserving hF_meas hmp.quasiMeasurePreserving
    simpa [Function.comp_def, Complex.measurableEquivRealProd_symm_apply] using hcomp
  have hsin_k_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Real.sin ((k : ℝ) * θ) ≠ 0 := sin_nat_mul_ae_ne_zero k hk1
  have hsin_n_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Real.sin ((k : ℝ) * θ + (m : ℝ) * θ) ≠ 0 := by
    have hsum : ∀ θ : ℝ, (k : ℝ) * θ + (m : ℝ) * θ = ((k + m : ℕ) : ℝ) * θ := by
      intro θ; push_cast; ring
    simpa [hsum] using sin_nat_mul_ae_ne_zero (k + m) (by omega)
  have hfiber_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      (fun h : ℝ =>
        (({x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
          (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
            Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ≥0∞))
      =ᵐ[volume] (fun h : ℝ => F ⟨θ, h⟩) := by
    filter_upwards [hsin_k_ae.and hsin_n_ae, ae_restrict_mem measurableSet_Ioo] with θ ⟨hsink, hsinn⟩ hθ_mem
    let badH : Set ℝ := (fun w : ℂ => (Complex.exp (-(θ : ℂ) * Complex.I) * w).im) ''
      (Gk.roots.toFinset : Set ℂ)
    have hbadH_zero : volume badH = 0 :=
      ((Finset.finite_toSet _).image _).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero] with h hh
    let Xset : Set ℝ := {x : ℝ |
      ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
      (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
    have hX_fin : Xset.Finite := by
      have hsub : Xset ⊆ {x : ℝ | (sliceRealPoly Gk θ h ((k : ℝ) * θ)).eval x = 0} := by
        intro x hx; simp only [Set.mem_ofPred_eq, sliceRealPoly_eval]; exact hx.2
      have hne : sliceRealPoly Gk θ h ((k : ℝ) * θ) ≠ 0 := by
        intro h0
        have := sliceRealPoly_coeff_top hGk hdGk θ h ((k : ℝ) * θ)
        rw [h0, Polynomial.coeff_zero] at this
        exact hsinn this.symm
      have hset : {x : ℝ | (sliceRealPoly Gk θ h ((k : ℝ) * θ)).eval x = 0} =
          ↑(sliceRealPoly Gk θ h ((k : ℝ) * θ)).roots.toFinset := by
        ext x; simp [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact (hset ▸ Finset.finite_toSet _).subset hsub
    have hGk_ne0_on_line : ∀ x : ℝ, Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ≠ 0 := by
      intro x h0
      have hGk_ne : Gk ≠ 0 := hGk.ne_zero
      set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
      have hmem : w ∈ (Gk.roots.toFinset : Set ℂ) := by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hGk_ne]; exact h0
      apply hh
      refine ⟨w, hmem, ?_⟩
      have hmul : Complex.exp (-(θ : ℂ) * Complex.I) * w = (x : ℂ) + (h : ℂ) * Complex.I := by
        dsimp [w]
        rw [← mul_assoc, ← Complex.exp_add]
        simp
      dsimp only
      rw [hmul]; simp
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let j₀Nat : ℕ := Int.toNat ⌊(k : ℝ) * θ / Real.pi⌋
    have hfl_nonneg : 0 ≤ ⌊(k : ℝ) * θ / Real.pi⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (mul_nonneg hk_pos.le hθ_mem.1.le) Real.pi_pos.le)
    have hfl_lt : ⌊(k : ℝ) * θ / Real.pi⌋ < (k : ℤ) := by
      rw [Int.floor_lt, div_lt_iff₀ Real.pi_pos]
      push_cast
      nlinarith [hθ_mem.2]
    have hj₀_lt : j₀Nat < k := by dsimp [j₀Nat]; omega
    let j₀ : Fin k := ⟨j₀Nat, hj₀_lt⟩
    have hj₀_cast : (j₀.1 : ℝ) = (⌊(k : ℝ) * θ / Real.pi⌋ : ℝ) := by
      dsimp [j₀, j₀Nat]; exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
    have hθ_lo : (j₀.1 : ℝ) * Real.pi < (k : ℝ) * θ := by
      have hle : (j₀.1 : ℝ) * Real.pi ≤ (k : ℝ) * θ := by
        rw [hj₀_cast, ← le_div_iff₀ Real.pi_pos]
        exact Int.floor_le _
      refine lt_of_le_of_ne hle fun heq => hsink ?_
      rw [← heq, Real.sin_nat_mul_pi]
    have hθ_hi : (k : ℝ) * θ < ((j₀.1 : ℝ) + 1) * Real.pi := by
      rw [hj₀_cast, ← div_lt_iff₀ Real.pi_pos]
      exact Int.lt_floor_add_one _
    have hother_empty : ∀ j : Fin k, j ≠ j₀ → S ∩ (phiBranch Gk k j) ⁻¹' {⟨θ, h⟩} = ∅ := by
      intro j hj_ne
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hzS, hφ⟩
      have hre : thetaBranch Gk k j z = θ := by
        have := congrArg Complex.re hφ; simpa [phiBranch] using this
      have hα_pos : 0 < (if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg) ∧
          (if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg) < Real.pi := by
        rcases lt_or_gt_of_ne hzS.1 with hlt | hgt
        · rw [if_neg (not_lt.mpr hlt.le)]
          exact ⟨by linarith [Complex.arg_neg_iff.mpr hlt], by linarith [Complex.neg_pi_lt_arg (Gk.eval z)]⟩
        · rw [if_pos hgt]
          have ha1 : 0 < (Gk.eval z).arg := by
            have hsin : 0 < Real.sin (Gk.eval z).arg := by
              rw [Complex.sin_arg]
              exact div_pos hgt (norm_pos_iff.mpr fun h0 => by simp [h0] at hgt)
            by_contra hle
            push Not at hle
            have hsin_le := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg (Gk.eval z)).le
            linarith
          have hne_pi : (Gk.eval z).arg ≠ Real.pi := fun hpi => by
            have h0 := (Complex.arg_eq_pi_iff.mp hpi).2; linarith
          exact ⟨by linarith [lt_of_le_of_ne (Complex.arg_le_pi (Gk.eval z)) hne_pi], by linarith⟩
      have hmul : (k : ℝ) * θ =
          (if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg) + (j.1 : ℝ) * Real.pi := by
        rw [← hre, thetaBranch, mul_div_cancel₀ _ hk_pos.ne']
      have hj_lo : (j.1 : ℝ) * Real.pi < (k : ℝ) * θ := by linarith
      have hj_hi : (k : ℝ) * θ < ((j.1 : ℝ) + 1) * Real.pi := by linarith
      have hnat_eq : j.1 = j₀.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (j.1 : ℝ) + 1 ≤ (j₀.1 : ℝ) := by exact_mod_cast hlt
          nlinarith [Real.pi_pos]
        · have hle : (j₀.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
          nlinarith [Real.pi_pos]
      exact hj_ne (Fin.ext hnat_eq)
    have hF_single : F ⟨θ, h⟩ = Measure.count (S ∩ (phiBranch Gk k j₀) ⁻¹' {⟨θ, h⟩}) := by
      dsimp [F]
      rw [Finset.sum_eq_single j₀]
      · intro j _ hjne
        rw [hother_empty j hjne, measure_empty]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    rw [hF_single]
    let ψ : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hψ_inj : Function.Injective ψ := by
      intro x₁ x₂ heq
      have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) heq
      have hre := congrArg Complex.re h1
      simpa using hre
    have himg_eq : ψ '' Xset = S ∩ (phiBranch Gk k j₀) ⁻¹' {⟨θ, h⟩} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hne0 : Gk.eval (ψ x) ≠ 0 := hGk_ne0_on_line x
        have harg_im : (Gk.eval (ψ x)).im ≠ 0 := by
          intro him0
          have hsin : Real.sin ((k : ℝ) * θ) * (Gk.eval (ψ x)).re = 0 := by
            have h := hx.2
            rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, him0,
              mul_zero, zero_add] at h
            exact h
          rcases mul_eq_zero.mp hsin with h0 | hre0
          · exact hsink h0
          · exact hne0 (Complex.ext hre0 him0)
        have hS : ψ x ∈ S := ⟨harg_im, by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1⟩
        have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * ψ x = (x : ℂ) + (h : ℂ) * Complex.I := by
          dsimp [ψ]
          rw [← mul_assoc, ← Complex.exp_add]
          simp
        have hθ_eq : thetaBranch Gk k j₀ (ψ x) = θ := by
          have hsin_eq : Real.sin ((k : ℝ) * θ + (Gk.eval (ψ x)).arg) = 0 := by
            have hpol : Gk.eval (ψ x) = (‖Gk.eval (ψ x)‖ : ℂ) * Complex.exp (((Gk.eval (ψ x)).arg : ℂ) * Complex.I) :=
              (Complex.norm_mul_exp_arg_mul_I _).symm
            have h := hx.2
            conv_lhs at h => rw [hpol]
            have hmul : Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
                ((‖Gk.eval (ψ x)‖ : ℂ) * Complex.exp (((Gk.eval (ψ x)).arg : ℂ) * Complex.I)) =
                (‖Gk.eval (ψ x)‖ : ℂ) * Complex.exp ((((k : ℝ) * θ + (Gk.eval (ψ x)).arg : ℝ) : ℂ) * Complex.I) := by
              rw [← mul_assoc, mul_comm (Complex.exp _) (‖_‖ : ℂ), mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
            rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.exp_ofReal_mul_I_im] at h
            exact (mul_eq_zero.mp h).resolve_left (norm_ne_zero_iff.mpr hne0)
          obtain ⟨mZ, hmZ⟩ := Real.sin_eq_zero_iff.mp hsin_eq
          rcases lt_or_gt_of_ne harg_im with hlt | hgt
          · have ha_neg := Complex.arg_neg_iff.mpr hlt
            have ha_lo := Complex.neg_pi_lt_arg (Gk.eval (ψ x))
            have hmZ_lo : ((j₀.1 : ℤ) - 1 : ℝ) * Real.pi < (mZ : ℝ) * Real.pi := by
              push_cast; linarith
            have hmZ_hi : (mZ : ℝ) * Real.pi < ((j₀.1 : ℤ) + 1 : ℝ) * Real.pi := by
              push_cast; linarith
            have hmZ_int : mZ = (j₀.1 : ℤ) := by
              have h1 : ((j₀.1 : ℤ) - 1 : ℝ) < (mZ : ℝ) := by nlinarith [Real.pi_pos]
              have h2 : (mZ : ℝ) < ((j₀.1 : ℤ) + 1 : ℝ) := by nlinarith [Real.pi_pos]
              have h1' : (j₀.1 : ℤ) - 1 < mZ := by exact_mod_cast h1
              have h2' : mZ < (j₀.1 : ℤ) + 1 := by exact_mod_cast h2
              omega
            unfold thetaBranch
            rw [if_neg (not_lt.mpr hlt.le)]
            rw [hmZ_int] at hmZ
            push_cast at hmZ
            field_simp [hk_pos.ne']
            linarith
          · have ha_pos : 0 < (Gk.eval (ψ x)).arg := by
              have hsin : 0 < Real.sin (Gk.eval (ψ x)).arg := by
                rw [Complex.sin_arg]
                exact div_pos hgt (norm_pos_iff.mpr hne0)
              by_contra hle
              push Not at hle
              have hsin_le := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg (Gk.eval (ψ x))).le
              linarith
            have ha_hi : (Gk.eval (ψ x)).arg < Real.pi := by
              refine lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi => ?_
              have h0 := (Complex.arg_eq_pi_iff.mp hpi).2; linarith
            have hmZ_lo : (j₀.1 : ℝ) * Real.pi < (mZ : ℝ) * Real.pi := by linarith
            have hmZ_hi : (mZ : ℝ) * Real.pi < ((j₀.1 : ℤ) + 2 : ℝ) * Real.pi := by
              push_cast; linarith
            have hmZ_int : mZ = (j₀.1 : ℤ) + 1 := by
              have h1 : ((j₀.1 : ℤ) : ℝ) < (mZ : ℝ) := by push_cast; nlinarith [Real.pi_pos]
              have h2 : (mZ : ℝ) < ((j₀.1 : ℤ) + 2 : ℝ) := by nlinarith [Real.pi_pos]
              have h1' : (j₀.1 : ℤ) < mZ := by exact_mod_cast h1
              have h2' : mZ < (j₀.1 : ℤ) + 2 := by exact_mod_cast h2
              omega
            unfold thetaBranch
            rw [if_pos hgt]
            rw [hmZ_int] at hmZ
            push_cast at hmZ
            field_simp [hk_pos.ne']
            linarith
        refine ⟨hS, ?_⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        apply Complex.ext
        · simpa [phiBranch] using hθ_eq
        · simp only [phiBranch, hθ_eq]
          rw [hrot]; simp
      · rintro ⟨hzS, hφ⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hφ
        have hθ_eq : thetaBranch Gk k j₀ z = θ := by
          have := congrArg Complex.re hφ; simpa [phiBranch] using this
        have hh_eq : (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h := by
          have := congrArg Complex.im hφ; simpa [phiBranch, hθ_eq] using this
        let x : ℝ := (Complex.exp (-(θ : ℂ) * Complex.I) * z).re
        have hψx : ψ x = z := by
          dsimp [ψ]
          have hw : (x : ℂ) + (h : ℂ) * Complex.I = Complex.exp (-(θ : ℂ) * Complex.I) * z := by
            rw [← hh_eq]; exact Complex.re_add_im _
          rw [hw, ← mul_assoc, ← Complex.exp_add]
          simp
        refine ⟨x, ⟨?_, ?_⟩, hψx⟩
        · change ‖ψ x‖ ≤ T
          rw [hψx]; simpa [Metric.mem_closedBall, dist_zero_right] using hzS.2
        · change (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) * Gk.eval (ψ x)).im = 0
          rw [hψx]
          have hpol : Gk.eval z = (‖Gk.eval z‖ : ℂ) * Complex.exp (((Gk.eval z).arg : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I _).symm
          conv_lhs => rw [hpol]
          have hmul : Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
              ((‖Gk.eval z‖ : ℂ) * Complex.exp (((Gk.eval z).arg : ℂ) * Complex.I)) =
              (‖Gk.eval z‖ : ℂ) * Complex.exp ((((k : ℝ) * θ + (Gk.eval z).arg : ℝ) : ℂ) * Complex.I) := by
            rw [← mul_assoc, mul_comm (Complex.exp _) (‖_‖ : ℂ), mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im]
          have hsum_pi : (k : ℝ) * θ + (Gk.eval z).arg =
              ((if 0 < (Gk.eval z).im then j₀.1 + 1 else j₀.1 : ℕ) : ℝ) * Real.pi := by
            have hkθ : (k : ℝ) * θ =
                (if 0 < (Gk.eval z).im then Real.pi - (Gk.eval z).arg else -(Gk.eval z).arg) +
                (j₀.1 : ℝ) * Real.pi := by
              rw [← hθ_eq, thetaBranch, mul_div_cancel₀ _ hk_pos.ne']
            rw [hkθ]
            split_ifs <;> push_cast <;> ring
          rw [hsum_pi, Real.sin_nat_mul_pi, mul_zero]
    rw [← himg_eq, Measure.count_apply_finite _ (hX_fin.image ψ)]
    have hcard_eq : (hX_fin.image ψ).toFinset.card = Xset.ncard := by
      rw [Set.ncard_eq_toFinset_card Xset hX_fin]
      have htf : (hX_fin.image ψ).toFinset = hX_fin.toFinset.image ψ := by
        ext z; simp
      rw [htf, Finset.card_image_of_injective _ hψ_inj]
    exact_mod_cast hcard_eq.symm
  -- Extract slice AEMeasurable, outer AEMeasurable, and exact integral equality
  obtain ⟨g, hg_meas, hFg⟩ := hF2_meas'
  have hFg_ae : ∀ᵐ (θ : ℝ) ∂volume, (fun h : ℝ => F ⟨θ, h⟩) =ᵐ[volume] (fun h : ℝ => g (θ, h)) :=
    MeasureTheory.Measure.ae_ae_of_ae_prod hFg
  have hFg_ae_res : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      (fun h : ℝ => F ⟨θ, h⟩) =ᵐ[volume] (fun h : ℝ => g (θ, h)) :=
    ae_restrict_of_ae hFg_ae
  have hslice_meas : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      AEMeasurable (fun h : ℝ =>
        (({x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
          (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
            Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ≥0∞)) volume := by
    filter_upwards [hfiber_ae, hFg_ae_res] with θ h1 h2
    exact (hg_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr (h1.trans h2).symm
  have houter_ae : (fun θ : ℝ => ∫⁻ h : ℝ,
      (({x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
        (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ≥0∞))
      =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)]
      (fun θ : ℝ => ∫⁻ h : ℝ, F ⟨θ, h⟩) := by
    filter_upwards [hfiber_ae] with θ h1
    exact MeasureTheory.lintegral_congr_ae h1
  have houter_meas : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
      (({x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
        (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ≥0∞))
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    have hg_int_meas : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, g (θ, h)) := hg_meas.lintegral_prod_right'
    have hFg_int : (fun θ : ℝ => ∫⁻ h : ℝ, F ⟨θ, h⟩) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)]
        (fun θ : ℝ => ∫⁻ h : ℝ, g (θ, h)) := by
      filter_upwards [hFg_ae_res] with θ h2
      exact MeasureTheory.lintegral_congr_ae h2
    exact hg_int_meas.aemeasurable.congr (houter_ae.trans hFg_int).symm
  refine ⟨hslice_meas, houter_meas, ?_⟩
  rw [← hsum_eq, hF_prod]
  exact MeasureTheory.lintegral_congr_ae houter_ae

/- ### Section 5: Asymptotic End Analysis as `T → ∞` (No Implicit Function Theorem) -/

/-- Logarithmic derivative of a monic polynomial equals the sum of reciprocals of `(z - ξ_j)`. -/
private lemma monic_logDeriv_eq_sum_roots {P : ℂ[X]} {m : ℕ} (hP : P.Monic) (hdP : P.natDegree = m)
    {ξ : Fin m → ℂ} (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) {z : ℂ} (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = ∑ j : Fin m, (1 : ℂ) / (z - ξ j) := by
  classical
  have hcard : P.roots.card = P.natDegree := by
    rw [← hξ, Multiset.coe_card, List.length_ofFn, hdP]
  have hprod_ms : (P.roots.map fun a => X - C a).prod = P :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard
  have hP_eq : P = ∏ j : Fin m, (X - C (ξ j)) := by
    rw [← hprod_ms, ← hξ]
    have hmap : ((List.ofFn ξ : Multiset ℂ).map (fun a => X - C a)).prod =
        (List.ofFn (fun j : Fin m => X - C (ξ j))).prod := by
      rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
      rfl
    rw [hmap, List.prod_ofFn]
  have hderiv_finset : ∀ s : Finset (Fin m),
      (∏ j ∈ s, (X - C (ξ j))).derivative = ∑ j ∈ s, ∏ i ∈ s.erase j, (X - C (ξ i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
        Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun hm => ha (Finset.mem_of_mem_erase hm))]
  have hderiv : P.derivative = ∑ j : Fin m, ∏ i ∈ Finset.univ.erase j, (X - C (ξ i)) := by
    conv_lhs => rw [hP_eq]
    exact hderiv_finset Finset.univ
  have hevalP : P.eval z = ∏ j : Fin m, (z - ξ j) := by
    conv_lhs => rw [hP_eq]
    simp [Polynomial.eval_prod]
  have hevalD : P.derivative.eval z = ∑ j : Fin m, ∏ i ∈ Finset.univ.erase j, (z - ξ i) := by
    rw [hderiv]
    simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]
  rw [hevalD, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : P.eval z = (z - ξ j) * ∏ i ∈ Finset.univ.erase j, (z - ξ i) := by
    rw [hevalP, ← Finset.mul_prod_erase Finset.univ (fun i => z - ξ i) (Finset.mem_univ j)]
  have hne_j : z - ξ j ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsplit; exact hz hsplit
  have hne_er : (∏ i ∈ Finset.univ.erase j, (z - ξ i)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsplit; exact hz hsplit
  rw [hsplit]
  field_simp [hne_j, hne_er]

/-- Normalized tail term `ε(θ, r, φ)` for a centered monic polynomial `Gk` of degree `m ≥ 2`. -/
private noncomputable def epsFn (Gk : ℂ[X]) (k : ℕ) (θ : ℝ) (m : ℕ) (r φ : ℝ) : ℝ :=
  -∑ j ∈ Finset.range (m - 1),
    (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im *
      (r⁻¹) ^ (m - j)

private noncomputable def tailCoeffBound (Gk : ℂ[X]) (m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m - 1), ‖Gk.coeff j‖

private lemma tailCoeffBound_ge_one (Gk : ℂ[X]) (m : ℕ) : 1 ≤ tailCoeffBound Gk m := by
  unfold tailCoeffBound
  linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (m - 1)) => norm_nonneg (Gk.coeff j))]

private lemma im_exp_mul_Gk_polar {Gk : ℂ[X]} {m : ℕ} (hGk : Gk.Monic) (hdGk : Gk.natDegree = m)
    (hcGk : Gk.coeff (m - 1) = 0) (hm : 2 ≤ m) (k : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
      Gk.eval ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).im =
      r ^ m * (Real.sin ((k : ℝ) * θ + (m : ℝ) * φ) - epsFn Gk k θ m r φ) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hGk_eval : Gk.eval z = z ^ m + ∑ j ∈ Finset.range (m - 1), Gk.coeff j * z ^ j := by
    rw [Gk.eval_eq_sum_range, hdGk]
    have hsplit : m + 1 = (m - 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, hcGk, zero_mul, add_zero]
    have hmon : Gk.coeff m = 1 := by rw [← hdGk]; exact hGk.coeff_natDegree
    rw [hmon, one_mul, add_comm]
  have hz_pow : ∀ j : ℕ, z ^ j = ((r ^ j : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    intro j
    dsimp [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  rw [hGk_eval, mul_add, Complex.add_im]
  have hlead : (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) * z ^ m).im =
      r ^ m * Real.sin ((k : ℝ) * θ + (m : ℝ) * φ) := by
    rw [hz_pow m]
    have hmul : Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        (((r ^ m : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * φ : ℝ) : ℂ) * Complex.I)) =
        ((r ^ m : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ + (m : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
      rw [← mul_assoc, mul_comm (Complex.exp _) ((r ^ m : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have htail : (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
      ∑ j ∈ Finset.range (m - 1), Gk.coeff j * z ^ j).im = -(r ^ m * epsFn Gk k θ m r φ) := by
    rw [Finset.mul_sum, Complex.im_sum]
    unfold epsFn
    rw [mul_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hz_pow j]
    have hrpow : r ^ j = r ^ m * (r⁻¹) ^ (m - j) := by
      have h1 : r ^ m = r ^ j * r ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one]
    have hmul : Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        (Gk.coeff j * (((r ^ j : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * φ : ℝ) : ℂ) * Complex.I))) =
        ((r ^ j : ℝ) : ℂ) * (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)) := by
      have hexp : Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((j : ℝ) * φ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
            (Gk.coeff j * (((r ^ j : ℝ) : ℂ) * Complex.exp ((((j : ℝ) * φ : ℝ) : ℂ) * Complex.I)))
          = ((r ^ j : ℝ) : ℂ) * (Gk.coeff j * (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((((j : ℝ) * φ : ℝ) : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [hexp]
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hrpow]
    ring
  rw [hlead, htail]; ring

private lemma abs_epsFn_le (Gk : ℂ[X]) (k : ℕ) (θ : ℝ) {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 1 ≤ r) (φ : ℝ) :
    |epsFn Gk k θ m r φ| ≤ tailCoeffBound Gk m / r ^ 2 := by
  unfold epsFn tailCoeffBound
  rw [abs_neg]
  have hr_pos : 0 < r := by linarith
  have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  calc |∑ j ∈ Finset.range (m - 1),
          (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im *
            (r⁻¹) ^ (m - j)|
      ≤ ∑ j ∈ Finset.range (m - 1),
          |(Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im *
            (r⁻¹) ^ (m - j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (m - 1), ‖Gk.coeff j‖ * (r⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [abs_mul, abs_of_nonneg (pow_nonneg hinv_nn _)]
        have h1 : |(Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im| ≤
            ‖Gk.coeff j‖ := by
          calc _ ≤ ‖Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)‖ :=
                Complex.abs_im_le_norm _
            _ = ‖Gk.coeff j‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        have h2 : (r⁻¹) ^ (m - j) ≤ (r⁻¹) ^ 2 :=
          pow_le_pow_of_le_one hinv_nn hinv_le (by omega)
        exact mul_le_mul h1 h2 (pow_nonneg hinv_nn _) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (m - 1), ‖Gk.coeff j‖) / r ^ 2 := by
        rw [← Finset.sum_mul, inv_pow, div_eq_mul_inv]
    _ ≤ (1 + ∑ j ∈ Finset.range (m - 1), ‖Gk.coeff j‖) / r ^ 2 := by
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)

private lemma epsFn_lip_r (Gk : ℂ[X]) (k : ℕ) (θ : ℝ) {m : ℕ} (hm : 2 ≤ m)
    {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) (φ : ℝ) :
    |epsFn Gk k θ m r₂ φ - epsFn Gk k θ m r₁ φ| ≤
      ((m : ℝ) * tailCoeffBound Gk m / r₁ ^ 3) * (r₂ - r₁) := by
  by_cases heq : r₁ = r₂
  · subst heq; simp
  have hlt : r₁ < r₂ := lt_of_le_of_ne hle heq
  let g : ℝ → ℝ := fun r => epsFn Gk k θ m r φ
  let g' : ℝ → ℝ := fun r =>
    ∑ j ∈ Finset.range (m - 1),
      (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im *
        (((m - j : ℕ) : ℝ) * (r⁻¹) ^ (m - j + 1))
  have hderiv : ∀ r ∈ Set.Icc r₁ r₂, HasDerivAt g (g' r) r := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hterm : ∀ j ∈ Finset.range (m - 1),
        HasDerivAt (fun x : ℝ =>
          (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im * (x⁻¹) ^ (m - j))
          ((Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im *
            (-(((m - j : ℕ) : ℝ) * (r⁻¹) ^ (m - j + 1)))) r := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hp : HasDerivAt (fun x : ℝ => (x⁻¹) ^ (m - j))
          (-(((m - j : ℕ) : ℝ) * (r⁻¹) ^ (m - j + 1))) r := by
        have h1 : HasDerivAt (fun x : ℝ => (x⁻¹) ^ (m - j))
            (((m - j : ℕ) : ℝ) * (r⁻¹) ^ (m - j - 1) * (-(r ^ 2)⁻¹)) r :=
          (hasDerivAt_inv hr_pos.ne').pow (m - j)
        refine h1.congr_deriv ?_
        have hsub : m - j - 1 + 2 = m - j + 1 := by omega
        rw [mul_neg, ← inv_pow,
          show ((m - j : ℕ) : ℝ) * (r⁻¹) ^ (m - j - 1) * (r⁻¹) ^ 2 =
            ((m - j : ℕ) : ℝ) * ((r⁻¹) ^ (m - j - 1) * (r⁻¹) ^ 2) by ring,
          ← pow_add, hsub]
      exact hp.const_mul _
    have hneg := (HasDerivAt.fun_sum hterm).neg
    have hfn : (-fun y : ℝ => ∑ j ∈ Finset.range (m - 1),
        (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im *
          (y⁻¹) ^ (m - j)) = g := funext fun _ => rfl
    rw [hfn] at hneg
    refine hneg.congr_deriv ?_
    simp only [g', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcont : ContinuousOn g (Set.Icc r₁ r₂) := fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont
    (fun r hr => hderiv r (Set.Ioo_subset_Icc_self hr))
  have hdiff : g r₂ - g r₁ = g' c * (r₂ - r₁) := by
    have hne : r₂ - r₁ ≠ 0 := by linarith
    rw [eq_div_iff hne] at hslope
    exact hslope.symm
  rw [show epsFn Gk k θ m r₂ φ - epsFn Gk k θ m r₁ φ = g r₂ - g r₁ from rfl, hdiff, abs_mul,
    abs_of_pos (sub_pos.mpr hlt)]
  refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hlt).le
  have hc1 : 1 ≤ c := by linarith [hc.1]
  have hc_pos : 0 < c := by linarith
  have hinv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hinv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc_pos.le
  calc |g' c| ≤ ∑ j ∈ Finset.range (m - 1),
          |(Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im *
            (((m - j : ℕ) : ℝ) * (c⁻¹) ^ (m - j + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (m - 1), ‖Gk.coeff j‖ * ((m : ℝ) * (r₁⁻¹) ^ 3) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hinv_nn _))]
        have h1 : |(Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).im| ≤
            ‖Gk.coeff j‖ := by
          calc _ ≤ ‖Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)‖ :=
                Complex.abs_im_le_norm _
            _ = ‖Gk.coeff j‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        have h2 : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m j
        have h3 : (c⁻¹) ^ (m - j + 1) ≤ (r₁⁻¹) ^ 3 := by
          calc (c⁻¹) ^ (m - j + 1) ≤ (c⁻¹) ^ 3 := pow_le_pow_of_le_one hinv_nn hinv_le (by omega)
            _ ≤ (r₁⁻¹) ^ 3 := pow_le_pow_left₀ hinv_nn (inv_anti₀ (by linarith) hc.1.le) 3
        exact mul_le_mul h1 (mul_le_mul h2 h3 (pow_nonneg hinv_nn _) (Nat.cast_nonneg m))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hinv_nn _)) (norm_nonneg _)
    _ = (m : ℝ) * (∑ j ∈ Finset.range (m - 1), ‖Gk.coeff j‖) / r₁ ^ 3 := by
        rw [← Finset.sum_mul, inv_pow, div_eq_mul_inv]; ring
    _ ≤ (m : ℝ) * tailCoeffBound Gk m / r₁ ^ 3 := by
        unfold tailCoeffBound
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith) 3)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma hasDerivAt_epsFn_phi (Gk : ℂ[X]) (k : ℕ) (θ : ℝ) {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : 1 ≤ r) (φ : ℝ) :
    ∃ D : ℝ, HasDerivAt (fun ψ => epsFn Gk k θ m r ψ) D φ ∧
      |D| ≤ (m : ℝ) * tailCoeffBound Gk m / r ^ 2 := by
  let D : ℝ := -∑ j ∈ Finset.range (m - 1),
    ((j : ℝ) * (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re) *
      (r⁻¹) ^ (m - j)
  refine ⟨D, ?_, ?_⟩
  · have hterm : ∀ j ∈ Finset.range (m - 1),
        HasDerivAt (fun ψ : ℝ =>
          (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * ψ : ℝ) : ℂ) * Complex.I)).im * (r⁻¹) ^ (m - j))
          (((j : ℝ) * (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re) *
            (r⁻¹) ^ (m - j)) φ := by
      intro j _
      have him_eq : ∀ ψ : ℝ,
          (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * ψ : ℝ) : ℂ) * Complex.I)).im =
          (Gk.coeff j).re * Real.sin ((k : ℝ) * θ + (j : ℝ) * ψ) +
          (Gk.coeff j).im * Real.cos ((k : ℝ) * θ + (j : ℝ) * ψ) := by
        intro ψ
        rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hre_eq :
          (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re =
          (Gk.coeff j).re * Real.cos ((k : ℝ) * θ + (j : ℝ) * φ) -
          (Gk.coeff j).im * Real.sin ((k : ℝ) * θ + (j : ℝ) * φ) := by
        rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hlin : HasDerivAt (fun ψ : ℝ => (k : ℝ) * θ + (j : ℝ) * ψ) (j : ℝ) φ := by
        simpa using ((hasDerivAt_id φ).const_mul (j : ℝ)).const_add ((k : ℝ) * θ)
      have hsin : HasDerivAt (fun ψ : ℝ => Real.sin ((k : ℝ) * θ + (j : ℝ) * ψ))
          (Real.cos ((k : ℝ) * θ + (j : ℝ) * φ) * (j : ℝ)) φ :=
        (Real.hasDerivAt_sin _).comp φ hlin
      have hcos : HasDerivAt (fun ψ : ℝ => Real.cos ((k : ℝ) * θ + (j : ℝ) * ψ))
          (-Real.sin ((k : ℝ) * θ + (j : ℝ) * φ) * (j : ℝ)) φ :=
        (Real.hasDerivAt_cos _).comp φ hlin
      have hcomb := ((hsin.const_mul (Gk.coeff j).re).add (hcos.const_mul (Gk.coeff j).im)).mul_const ((r⁻¹) ^ (m - j))
      have hfn : (fun y : ℝ => ((fun ψ => (Gk.coeff j).re * Real.sin ((k : ℝ) * θ + (j : ℝ) * ψ)) +
            fun ψ => (Gk.coeff j).im * Real.cos ((k : ℝ) * θ + (j : ℝ) * ψ)) y * (r⁻¹) ^ (m - j)) =
          (fun ψ : ℝ => (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * ψ : ℝ) : ℂ) * Complex.I)).im *
            (r⁻¹) ^ (m - j)) := funext fun ψ => by dsimp only [Pi.add_apply]; rw [him_eq ψ]
      rw [hfn] at hcomb
      refine hcomb.congr_deriv ?_
      rw [hre_eq]; ring
    have hneg := (HasDerivAt.fun_sum hterm).neg
    have hfn : (-fun y : ℝ => ∑ j ∈ Finset.range (m - 1),
        (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * y : ℝ) : ℂ) * Complex.I)).im * (r⁻¹) ^ (m - j)) =
        (fun ψ : ℝ => epsFn Gk k θ m r ψ) := funext fun _ => rfl
    rwa [hfn] at hneg
  · dsimp only [D]
    rw [abs_neg]
    have hr_pos : 0 < r := by linarith
    have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
    calc |∑ j ∈ Finset.range (m - 1),
            ((j : ℝ) * (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re) *
              (r⁻¹) ^ (m - j)|
        ≤ ∑ j ∈ Finset.range (m - 1),
            |((j : ℝ) * (Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re) *
              (r⁻¹) ^ (m - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (m - 1), (m : ℝ) * ‖Gk.coeff j‖ * (r⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_nonneg (pow_nonneg hinv_nn _)]
          have h1 : |(Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re| ≤
              ‖Gk.coeff j‖ := by
            calc _ ≤ ‖Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)‖ :=
                  Complex.abs_re_le_norm _
              _ = ‖Gk.coeff j‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          have h2 : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j ≤ m by omega)
          have h3 : (r⁻¹) ^ (m - j) ≤ (r⁻¹) ^ 2 := pow_le_pow_of_le_one hinv_nn hinv_le (by omega)
          have h12 : (j : ℝ) * |(Gk.coeff j * Complex.exp ((((k : ℝ) * θ + (j : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re| ≤
              (m : ℝ) * ‖Gk.coeff j‖ :=
            mul_le_mul h2 h1 (abs_nonneg _) (Nat.cast_nonneg m)
          exact mul_le_mul h12 h3 (pow_nonneg hinv_nn _) (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg _))
      _ = (m : ℝ) * (∑ j ∈ Finset.range (m - 1), ‖Gk.coeff j‖) / r ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, inv_pow, div_eq_mul_inv]
      _ ≤ (m : ℝ) * tailCoeffBound Gk m / r ^ 2 := by
          unfold tailCoeffBound
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
          nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma abs_le_two_mul_abs_sin {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    |t| ≤ 2 * |Real.sin t| := by
  have h1 : 2 / Real.pi * |t| ≤ Real.sin |t| := Real.mul_le_sin (abs_nonneg t) ht
  have hsin_eq : Real.sin |t| = |Real.sin t| := by
    rcases le_or_gt 0 t with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [abs_of_nonneg hge, Real.pi_pos])
    · rw [abs_of_neg hlt, Real.sin_neg]
      have hneg_le : Real.sin t ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le hlt.le (by linarith [(abs_le.mp ht).1, Real.pi_pos])
      rw [abs_of_nonpos hneg_le]
  rw [hsin_eq] at h1
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2 : |t| ≤ (Real.pi / 2) * |Real.sin t| := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi / 2 by positivity)
    have hcancel : Real.pi / 2 * (2 / Real.pi * |t|) = |t| := by field_simp [hpi_pos.ne']
    linarith
  nlinarith [abs_nonneg (Real.sin t)]

private lemma cos_ge_three_fourths {u : ℝ} (hu : |u| ≤ 1 / 8) :
    (3 / 4 : ℝ) ≤ Real.cos u := by
  have hcos : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    have h3 : 2 * (u / 2) = u := by ring
    rw [h3] at h1
    linarith
  have hsin : |Real.sin (u / 2)| ≤ 1 / 16 := by
    calc |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
      _ = |u| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 / 16 := by linarith
  have hsq : (Real.sin (u / 2)) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul x y

/-- Every outer zero `‖z‖ > T ≥ max 4 (16 m M₀)` belongs to one of the `2m` asymptotic sectors. -/
private lemma exists_sector_of_outer_zero {Gk : ℂ[X]} {m k : ℕ}
    (hGk : Gk.Monic) (hdGk : Gk.natDegree = m) (hcGk : Gk.coeff (m - 1) = 0) (hm : 2 ≤ m)
    (θ : ℝ) {T : ℝ} (hT : max 4 (16 * (m : ℝ) * tailCoeffBound Gk m) ≤ T)
    {z : ℂ} (hz_norm : T < ‖z‖)
    (hz_im : (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) * Gk.eval z).im = 0) :
    ∃ (j : Fin (2 * m)) (φ : ℝ),
      z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∧
      |φ - (((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ))| ≤
        2 * tailCoeffBound Gk m / ((m : ℝ) * ‖z‖ ^ 2) ∧
      Real.sin ((k : ℝ) * θ + (m : ℝ) * φ) = epsFn Gk k θ m ‖z‖ φ := by
  set M₀ := tailCoeffBound Gk m
  have hM₀ : 1 ≤ M₀ := tailCoeffBound_ge_one Gk m
  have hT4 : 4 ≤ T := le_trans (le_max_left _ _) hT
  have hr_gt1 : 1 ≤ ‖z‖ := by linarith
  have hr_pos : 0 < ‖z‖ := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ₀ : ℝ := z.arg
  have hz_pol : z = (‖z‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  have hsin_eq : Real.sin ((k : ℝ) * θ + (m : ℝ) * φ₀) = epsFn Gk k θ m ‖z‖ φ₀ := by
    have h := im_exp_mul_Gk_polar hGk hdGk hcGk hm k θ hr_pos φ₀
    rw [← hz_pol, hz_im] at h
    have hpow_ne : ‖z‖ ^ m ≠ 0 := pow_ne_zero m hr_pos.ne'
    have hsub0 : Real.sin ((k : ℝ) * θ + (m : ℝ) * φ₀) - epsFn Gk k θ m ‖z‖ φ₀ = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left hpow_ne
    linarith
  have hsin_bd : |Real.sin ((k : ℝ) * θ + (m : ℝ) * φ₀)| ≤ M₀ / ‖z‖ ^ 2 := by
    rw [hsin_eq]; exact abs_epsFn_le Gk k θ hm hr_gt1 φ₀
  let M : ℤ := round (((k : ℝ) * θ + (m : ℝ) * φ₀) / Real.pi)
  let t : ℝ := (k : ℝ) * θ + (m : ℝ) * φ₀ - (M : ℝ) * Real.pi
  have ht_half : |t| ≤ Real.pi / 2 := by
    have h1 := abs_sub_round (((k : ℝ) * θ + (m : ℝ) * φ₀) / Real.pi)
    have h2 : t = (((k : ℝ) * θ + (m : ℝ) * φ₀) / Real.pi - (M : ℝ)) * Real.pi := by
      dsimp [t, M]; field_simp [Real.pi_pos.ne']
    rw [h2, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin_t : |Real.sin t| = |Real.sin ((k : ℝ) * θ + (m : ℝ) * φ₀)| := by
    have hEq : (k : ℝ) * θ + (m : ℝ) * φ₀ = t + (M : ℝ) * Real.pi := by dsimp [t]; ring
    rw [hEq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have ht_bd : |t| ≤ 2 * M₀ / ‖z‖ ^ 2 := by
    calc |t| ≤ 2 * |Real.sin t| := abs_le_two_mul_abs_sin ht_half
      _ = 2 * |Real.sin ((k : ℝ) * θ + (m : ℝ) * φ₀)| := by rw [hsin_t]
      _ ≤ 2 * (M₀ / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hsin_bd (by norm_num)
      _ = 2 * M₀ / ‖z‖ ^ 2 := by ring
  let q : ℤ := M / (2 * m : ℤ)
  let rInt : ℤ := M % (2 * m : ℤ)
  have h2m_pos : (0 : ℤ) < (2 * m : ℤ) := by omega
  have hrInt_nn : 0 ≤ rInt := Int.emod_nonneg M h2m_pos.ne'
  have hrInt_lt : rInt < (2 * m : ℤ) := Int.emod_lt_of_pos M h2m_pos
  let jNat : ℕ := rInt.toNat
  have hj_lt : jNat < 2 * m := by dsimp [jNat]; omega
  let j : Fin (2 * m) := ⟨jNat, hj_lt⟩
  have hM_eq : M = (2 * m : ℤ) * q + (j.1 : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod M (2 * m : ℤ)
    have hr_cast : (j.1 : ℤ) = rInt := Int.toNat_of_nonneg hrInt_nn
    linarith
  let φ : ℝ := φ₀ - (q : ℝ) * (2 * Real.pi)
  have hexp_eq : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((φ₀ : ℂ) * Complex.I) := by
    have h1 : (φ : ℂ) * Complex.I = (φ₀ : ℂ) * Complex.I + ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [φ]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨j, φ, by rw [hexp_eq]; exact hz_pol, ?_, ?_⟩
  · have hdiff : φ - (((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ)) = t / (m : ℝ) := by
      have hMR : (M : ℝ) = 2 * (m : ℝ) * (q : ℝ) + (j.1 : ℝ) := by exact_mod_cast hM_eq
      dsimp [φ, t]
      field_simp [hm_pos.ne']
      linear_combination Real.pi * hMR
    rw [hdiff, abs_div, abs_of_pos hm_pos]
    calc |t| / (m : ℝ) ≤ (2 * M₀ / ‖z‖ ^ 2) / (m : ℝ) := div_le_div_of_nonneg_right ht_bd hm_pos.le
      _ = 2 * M₀ / ((m : ℝ) * ‖z‖ ^ 2) := by rw [div_div, mul_comm (‖z‖ ^ 2)]
  · have h := im_exp_mul_Gk_polar hGk hdGk hcGk hm k θ hr_pos φ
    rw [hexp_eq, ← hz_pol, hz_im] at h
    have hpow_ne : ‖z‖ ^ m ≠ 0 := pow_ne_zero m hr_pos.ne'
    have hsub0 : Real.sin ((k : ℝ) * θ + (m : ℝ) * φ) - epsFn Gk k θ m ‖z‖ φ = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left hpow_ne
    linarith

/-- Inside sector `j`, if `|a_j(θ)| > 4 M₀ / T²`, two outer zeros cannot share the same height `h`. -/
private lemma sector_unique_height {Gk : ℂ[X]} {m k : ℕ} (hm : 2 ≤ m)
    (θ : ℝ) {T : ℝ} (hT : max 4 (16 * (m : ℝ) * tailCoeffBound Gk m) ≤ T)
    (j : Fin (2 * m))
    (haj : 4 * tailCoeffBound Gk m / T ^ 2 <
      |Real.sin (((j.1 : ℝ) * Real.pi - ((k + m : ℕ) : ℝ) * θ) / (m : ℝ))|)
    {r₁ r₂ φ₁ φ₂ : ℝ} (hr₁ : T < r₁) (hle : r₁ ≤ r₂)
    (hφ₁ : |φ₁ - (((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ))| ≤
      2 * tailCoeffBound Gk m / ((m : ℝ) * r₁ ^ 2))
    (hφ₂ : |φ₂ - (((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ))| ≤
      2 * tailCoeffBound Gk m / ((m : ℝ) * r₂ ^ 2))
    (hF₁ : Real.sin ((k : ℝ) * θ + (m : ℝ) * φ₁) = epsFn Gk k θ m r₁ φ₁)
    (hF₂ : Real.sin ((k : ℝ) * θ + (m : ℝ) * φ₂) = epsFn Gk k θ m r₂ φ₂)
    (hh_eq : r₁ * Real.sin (φ₁ - θ) = r₂ * Real.sin (φ₂ - θ)) :
    r₁ = r₂ ∧ φ₁ = φ₂ := by
  set M₀ := tailCoeffBound Gk m
  have hM₀ : 1 ≤ M₀ := tailCoeffBound_ge_one Gk m
  have hT4 : 4 ≤ T := le_trans (le_max_left _ _) hT
  have hT16 : 16 * (m : ℝ) * M₀ ≤ T := le_trans (le_max_right _ _) hT
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr₁_ge1 : 1 ≤ r₁ := by linarith
  have hr₂_ge1 : 1 ≤ r₂ := by linarith
  set φ_j : ℝ := ((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ)
  have hlip_φ : |φ₂ - φ₁| ≤ (2 * M₀ / r₁ ^ 3) * (r₂ - r₁) := by
    by_cases hφ_eq : φ₁ = φ₂
    · rw [hφ_eq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (by linarith)
    let F : ℝ → ℝ := fun ψ => Real.sin ((k : ℝ) * θ + (m : ℝ) * ψ) - epsFn Gk k θ m r₂ ψ
    have hF_deriv : ∀ ψ : ℝ, ∃ D : ℝ, HasDerivAt F D ψ ∧
        (|ψ - φ_j| ≤ 2 * M₀ / ((m : ℝ) * T ^ 2) → (m : ℝ) / 2 ≤ |D|) := by
      intro ψ
      obtain ⟨Dε, hDε, hDε_bd⟩ := hasDerivAt_epsFn_phi Gk k θ hm hr₂_ge1 ψ
      have hlin : HasDerivAt (fun t : ℝ => (k : ℝ) * θ + (m : ℝ) * t) (m : ℝ) ψ := by
        simpa using ((hasDerivAt_id ψ).const_mul (m : ℝ)).const_add ((k : ℝ) * θ)
      have hsin : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * θ + (m : ℝ) * t))
          (Real.cos ((k : ℝ) * θ + (m : ℝ) * ψ) * (m : ℝ)) ψ :=
        (Real.hasDerivAt_sin _).comp ψ hlin
      refine ⟨Real.cos ((k : ℝ) * θ + (m : ℝ) * ψ) * (m : ℝ) - Dε, hsin.sub hDε, ?_⟩
      intro hψ_close
      have hu_eq : (k : ℝ) * θ + (m : ℝ) * ψ = (j.1 : ℝ) * Real.pi + (m : ℝ) * (ψ - φ_j) := by
        dsimp [φ_j]; field_simp [hm_pos.ne']; ring
      have hcos_abs : |Real.cos ((k : ℝ) * θ + (m : ℝ) * ψ)| = |Real.cos ((m : ℝ) * (ψ - φ_j))| := by
        rw [hu_eq, add_comm, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hu_small : |(m : ℝ) * (ψ - φ_j)| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hm_pos]
        have h1 : (m : ℝ) * |ψ - φ_j| ≤ 2 * M₀ / T ^ 2 := by
          calc (m : ℝ) * |ψ - φ_j| ≤ (m : ℝ) * (2 * M₀ / ((m : ℝ) * T ^ 2)) :=
                mul_le_mul_of_nonneg_left hψ_close hm_pos.le
            _ = 2 * M₀ / T ^ 2 := by field_simp [hm_pos.ne']
        have h2 : 2 * M₀ / T ^ 2 ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have hcos_ge : (3 / 4 : ℝ) ≤ |Real.cos ((k : ℝ) * θ + (m : ℝ) * ψ)| := by
        rw [hcos_abs]
        exact le_trans (cos_ge_three_fourths hu_small) (le_abs_self _)
      have hDε_small : |Dε| ≤ (m : ℝ) / 4 := by
        have hr₂T : T ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h1 : (m : ℝ) * M₀ / r₂ ^ 2 ≤ (m : ℝ) * M₀ / T ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hr₂T
        have h2 : (m : ℝ) * M₀ / T ^ 2 ≤ (m : ℝ) / 4 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have htri := abs_sub_abs_le_abs_sub (Real.cos ((k : ℝ) * θ + (m : ℝ) * ψ) * (m : ℝ)) Dε
      rw [abs_mul, abs_of_pos hm_pos] at htri
      nlinarith
    have hφ₁_T : |φ₁ - φ_j| ≤ 2 * M₀ / ((m : ℝ) * T ^ 2) :=
      hφ₁.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr₁.le 2) hm_pos.le))
    have hφ₂_T : |φ₂ - φ_j| ≤ 2 * M₀ / ((m : ℝ) * T ^ 2) :=
      hφ₂.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hm_pos.le))
    have hF_val : |F φ₂ - F φ₁| ≤ ((m : ℝ) * M₀ / r₁ ^ 3) * (r₂ - r₁) := by
      have hF20 : F φ₂ = 0 := by dsimp [F]; linarith
      have hF1 : F φ₁ = epsFn Gk k θ m r₁ φ₁ - epsFn Gk k θ m r₂ φ₁ := by dsimp [F]; linarith
      rw [hF20, zero_sub, abs_neg, hF1, abs_sub_comm]
      exact epsFn_lip_r Gk k θ hm hr₁_ge1 hle φ₁
    set a := min φ₁ φ₂
    set b := max φ₁ φ₂
    have hab : a < b := by
      rcases lt_or_gt_of_ne hφ_eq with h | h
      · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
      · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
    let f' : ℝ → ℝ := fun ψ => (hF_deriv ψ).choose
    have hf'_d : ∀ ψ, HasDerivAt F (f' ψ) ψ := fun ψ => (hF_deriv ψ).choose_spec.1
    have hcont : ContinuousOn F (Set.Icc a b) := fun ψ _ => (hf'_d ψ).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f' hab hcont (fun ψ _ => hf'_d ψ)
    have hc_close : |c - φ_j| ≤ 2 * M₀ / ((m : ℝ) * T ^ 2) := by
      rw [abs_le] at hφ₁_T hφ₂_T ⊢
      have hc1 : a ≤ c := hc.1.le
      have hc2 : c ≤ b := hc.2.le
      rcases le_total φ₁ φ₂ with h12 | h21
      · simp only [a, b, min_eq_left h12, max_eq_right h12] at hc1 hc2
        constructor <;> linarith
      · simp only [a, b, min_eq_right h21, max_eq_left h21] at hc1 hc2
        constructor <;> linarith
    have hfc_ge : (m : ℝ) / 2 ≤ |f' c| := (hF_deriv c).choose_spec.2 hc_close
    have hab_abs : b - a = |φ₂ - φ₁| := by
      rcases lt_or_gt_of_ne hφ_eq with h | h
      · simp [a, b, min_eq_left h.le, max_eq_right h.le, abs_of_pos (sub_pos.mpr h)]
      · simp [a, b, min_eq_right h.le, max_eq_left h.le, abs_of_neg (sub_neg.mpr h)]
    have hFab : |F b - F a| = |F φ₂ - F φ₁| := by
      rcases lt_or_gt_of_ne hφ_eq with h | h
      · simp [a, b, min_eq_left h.le, max_eq_right h.le]
      · simp [a, b, min_eq_right h.le, max_eq_left h.le, abs_sub_comm]
    have hmul_eq : |F φ₂ - F φ₁| = |f' c| * |φ₂ - φ₁| := by
      rw [← hFab, ← hab_abs, ← abs_of_pos (sub_pos.mpr hab), ← abs_mul, hslope]
      congr 1; field_simp [(sub_pos.mpr hab).ne']
    have hlower : ((m : ℝ) / 2) * |φ₂ - φ₁| ≤ ((m : ℝ) * M₀ / r₁ ^ 3) * (r₂ - r₁) := by
      calc ((m : ℝ) / 2) * |φ₂ - φ₁| ≤ |f' c| * |φ₂ - φ₁| :=
            mul_le_mul_of_nonneg_right hfc_ge (abs_nonneg _)
        _ = |F φ₂ - F φ₁| := hmul_eq.symm
        _ ≤ ((m : ℝ) * M₀ / r₁ ^ 3) * (r₂ - r₁) := hF_val
    calc |φ₂ - φ₁| = ((m : ℝ) / 2)⁻¹ * (((m : ℝ) / 2) * |φ₂ - φ₁|) := by field_simp [hm_pos.ne']
      _ ≤ ((m : ℝ) / 2)⁻¹ * (((m : ℝ) * M₀ / r₁ ^ 3) * (r₂ - r₁)) :=
            mul_le_mul_of_nonneg_left hlower (by positivity)
      _ = (2 * M₀ / r₁ ^ 3) * (r₂ - r₁) := by field_simp [hm_pos.ne']
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    have hlt : r₁ < r₂ := lt_of_le_of_ne hle hne
    set aj : ℝ := Real.sin (((j.1 : ℝ) * Real.pi - ((k + m : ℕ) : ℝ) * θ) / (m : ℝ))
    have hφj_sub : φ_j - θ = ((j.1 : ℝ) * Real.pi - ((k + m : ℕ) : ℝ) * θ) / (m : ℝ) := by
      dsimp [φ_j]; push_cast; field_simp [hm_pos.ne']; ring
    have hsin2 : |aj| - 2 * M₀ / T ^ 2 ≤ |Real.sin (φ₂ - θ)| := by
      have hdiff : |Real.sin (φ₂ - θ) - aj| ≤ 2 * M₀ / T ^ 2 := by
        calc |Real.sin (φ₂ - θ) - aj|
            = |Real.sin (φ₂ - θ) - Real.sin (φ_j - θ)| := by dsimp [aj]; rw [← hφj_sub]
          _ ≤ |(φ₂ - θ) - (φ_j - θ)| := abs_sin_sub_sin_le _ _
          _ = |φ₂ - φ_j| := by ring_nf
          _ ≤ 2 * M₀ / ((m : ℝ) * r₂ ^ 2) := hφ₂
          _ ≤ 2 * M₀ / T ^ 2 := by
              have hden : T ^ 2 ≤ (m : ℝ) * r₂ ^ 2 := by
                have h1 : T ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
                nlinarith
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have htri := abs_sub_abs_le_abs_sub aj (Real.sin (φ₂ - θ))
      rw [abs_sub_comm] at htri
      linarith
    have hterm2 : r₁ * |Real.sin (φ₂ - θ) - Real.sin (φ₁ - θ)| ≤ (2 * M₀ / T ^ 2) * (r₂ - r₁) := by
      calc r₁ * |Real.sin (φ₂ - θ) - Real.sin (φ₁ - θ)|
          ≤ r₁ * |(φ₂ - θ) - (φ₁ - θ)| := mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (by linarith)
        _ = r₁ * |φ₂ - φ₁| := by ring_nf
        _ ≤ r₁ * ((2 * M₀ / r₁ ^ 3) * (r₂ - r₁)) := mul_le_mul_of_nonneg_left hlip_φ (by linarith)
        _ = (2 * M₀ / r₁ ^ 2) * (r₂ - r₁) := by
            have hr1_ne : r₁ ≠ 0 := by linarith
            field_simp [hr1_ne]
        _ ≤ (2 * M₀ / T ^ 2) * (r₂ - r₁) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by linarith) hr₁.le 2)
    have hzero : (r₂ - r₁) * Real.sin (φ₂ - θ) + r₁ * (Real.sin (φ₂ - θ) - Real.sin (φ₁ - θ)) = 0 := by
      linarith
    have hcontra : (r₂ - r₁) * |Real.sin (φ₂ - θ)| ≤ r₁ * |Real.sin (φ₂ - θ) - Real.sin (φ₁ - θ)| := by
      have h1 : (r₂ - r₁) * Real.sin (φ₂ - θ) = -(r₁ * (Real.sin (φ₂ - θ) - Real.sin (φ₁ - θ))) := by linarith
      have h2 := congrArg abs h1
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hlt), abs_of_pos (by linarith : 0 < r₁)] at h2
      linarith
    have hgap : (r₂ - r₁) * (|aj| - 2 * M₀ / T ^ 2) ≤ (2 * M₀ / T ^ 2) * (r₂ - r₁) :=
      (mul_le_mul_of_nonneg_left hsin2 (by linarith)).trans (hcontra.trans hterm2)
    have hpos_gap : 0 < (r₂ - r₁) * (|aj| - 4 * M₀ / T ^ 2) := mul_pos (sub_pos.mpr hlt) (by linarith)
    have hsub_eq : (r₂ - r₁) * (|aj| - 4 * M₀ / T ^ 2) =
        (r₂ - r₁) * (|aj| - 2 * M₀ / T ^ 2) - 2 * M₀ / T ^ 2 * (r₂ - r₁) := by ring
    linarith
  refine ⟨hr_eq, ?_⟩
  rw [hr_eq, sub_self, mul_zero] at hlip_φ
  linarith [abs_eq_zero.mp (le_antisymm hlip_φ (abs_nonneg _))]

/-- Exact integral `∫₀^π ∑_{j : Fin (2m)} |sin((j π - n θ) / m)| dθ = 4 m`. -/
private lemma integral_sum_abs_aj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) =
      4 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∀ u : ℝ,
      (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - u) / (m : ℝ))|) =
      2 * (m : ℝ) * P_k m (-u) := by
    intro u
    have hPk_mul : 2 * (m : ℝ) * P_k m (-u) =
        2 * ∑ j : Fin m, |Real.sin ((-u + (j.1 : ℝ) * Real.pi) / (m : ℝ))| := by
      unfold P_k
      rw [mul_assoc, ← mul_assoc (m : ℝ), mul_inv_cancel₀ hm_pos.ne', one_mul]
    let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
    have hrew : (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - u) / (m : ℝ))|) =
        ∑ j : Fin (m + m), |Real.sin ((((e j).1 : ℝ) * Real.pi - u) / (m : ℝ))| :=
      (Equiv.sum_comp e (fun j : Fin (2 * m) => |Real.sin (((j.1 : ℝ) * Real.pi - u) / (m : ℝ))|)).symm
    refine hrew.trans ?_
    rw [hPk_mul, two_mul (∑ j : Fin m, |Real.sin ((-u + (j.1 : ℝ) * Real.pi) / (m : ℝ))|), Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; simp [e, finCongr_apply, Fin.castAdd]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have harg : ((((e (Fin.natAdd m j)).1 : ℝ) * Real.pi - u) / (m : ℝ)) =
          ((-u + (j.1 : ℝ) * Real.pi) / (m : ℝ)) + Real.pi := by
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Nat.cast_add]
        field_simp [hm_pos.ne']; ring
      rw [harg, Real.sin_add_pi, abs_neg]
  have hint_Pm : ∫ v in (0 : ℝ)..Real.pi, P_k m v = 2 := by
    unfold P_k
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hterm : ∀ j : Fin m,
          ∫ v in (0 : ℝ)..Real.pi, |Real.sin ((v + (j.1 : ℝ) * Real.pi) / (m : ℝ))| =
          (m : ℝ) * (Real.cos ((j.1 : ℝ) * Real.pi / (m : ℝ)) -
            Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ))) := by
        intro j
        have hpos_on : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
            |Real.sin ((v + (j.1 : ℝ) * Real.pi) / (m : ℝ))| =
            Real.sin ((v + (j.1 : ℝ) * Real.pi) / (m : ℝ)) := by
          intro v hv
          rw [Set.uIcc_of_le Real.pi_pos.le] at hv
          apply abs_of_nonneg
          apply Real.sin_nonneg_of_nonneg_of_le_pi
          · exact div_nonneg (by nlinarith [hv.1, Real.pi_pos, Nat.cast_nonneg (α := ℝ) j.1]) hm_pos.le
          · rw [div_le_iff₀ hm_pos]
            have hj1 : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
            nlinarith [hv.2, Real.pi_pos]
        rw [intervalIntegral.integral_congr hpos_on]
        let F : ℝ → ℝ := fun v => -(m : ℝ) * Real.cos ((v + (j.1 : ℝ) * Real.pi) / (m : ℝ))
        have hF : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt F (Real.sin ((v + (j.1 : ℝ) * Real.pi) / (m : ℝ))) v := by
          intro v _
          have hlin : HasDerivAt (fun x : ℝ => (x + (j.1 : ℝ) * Real.pi) / (m : ℝ)) (m : ℝ)⁻¹ v := by
            simpa [div_eq_mul_inv] using ((hasDerivAt_id v).add_const ((j.1 : ℝ) * Real.pi)).div_const (m : ℝ)
          have h1 := ((Real.hasDerivAt_cos _).comp v hlin).const_mul (-(m : ℝ))
          refine h1.congr_deriv ?_
          field_simp [hm_pos.ne']
        have hcont : Continuous (fun v : ℝ => Real.sin ((v + (j.1 : ℝ) * Real.pi) / (m : ℝ))) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
        dsimp [F]
        have h1 : (Real.pi + (j.1 : ℝ) * Real.pi) / (m : ℝ) = ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
          push_cast; ring
        have h2 : (0 + (j.1 : ℝ) * Real.pi) / (m : ℝ) = (j.1 : ℝ) * Real.pi / (m : ℝ) := by ring
        rw [h1, h2]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have htele : (∑ j : Fin m, (Real.cos ((j.1 : ℝ) * Real.pi / (m : ℝ)) -
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)))) = 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
          Real.cos ((i : ℝ) * Real.pi / (m : ℝ)) - Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)))]
        rw [Finset.sum_range_sub' (fun i : ℕ => Real.cos ((i : ℝ) * Real.pi / (m : ℝ))) m]
        have hm_div : (m : ℝ) * Real.pi / (m : ℝ) = Real.pi := mul_div_cancel_left₀ Real.pi hm_pos.ne'
        simp [hm_div]
        norm_num
      rw [htele, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    · intro j _
      exact (Continuous.abs (by fun_prop)).intervalIntegrable _ _
  have hP_cont : Continuous (P_k m) := by
    unfold P_k
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => Continuous.abs (by fun_prop))
  have hint_n_periods : ∀ r : ℕ, ∫ v in (-(r : ℝ) * Real.pi)..(0 : ℝ), P_k m v = (r : ℝ) * 2 := by
    intro r
    induction r with
    | zero => simp
    | succ s ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hP_cont.intervalIntegrable (μ := volume) (-((s + 1 : ℕ) : ℝ) * Real.pi) (-(s : ℝ) * Real.pi))
        (hP_cont.intervalIntegrable (μ := volume) (-(s : ℝ) * Real.pi) 0)
      rw [← hsplit, ih]
      have hshift : ∫ v in (-((s + 1 : ℕ) : ℝ) * Real.pi)..(-(s : ℝ) * Real.pi), P_k m v =
          ∫ v in (0 : ℝ)..Real.pi, P_k m v := by
        have hcomp := intervalIntegral.integral_comp_add_right (f := P_k m)
          (a := 0) (b := Real.pi) (-((s + 1 : ℕ) : ℝ) * Real.pi)
        have ha : (0 : ℝ) + -((s + 1 : ℕ) : ℝ) * Real.pi = -((s + 1 : ℕ) : ℝ) * Real.pi := by ring
        have hb : Real.pi + -((s + 1 : ℕ) : ℝ) * Real.pi = -(s : ℝ) * Real.pi := by push_cast; ring
        rw [ha, hb] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun v _ => ?_
        have hper := P_k_add_int_mul_pi hm v (-(s + 1 : ℤ))
        convert hper using 2
        push_cast; ring
      rw [hshift, hint_Pm]
      push_cast; ring
  have hIoo_eq : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) =
      ∫ θ in (0 : ℝ)..Real.pi, 2 * (m : ℝ) * P_k m (-(n : ℝ) * θ) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simpa [neg_mul] using hsum_eq ((n : ℝ) * θ)
  rw [hIoo_eq, intervalIntegral.integral_const_mul]
  have hne : (-(n : ℝ)) ≠ 0 := neg_ne_zero.mpr hn_pos.ne'
  have hsub := intervalIntegral.integral_comp_mul_left (f := P_k m) (a := (0 : ℝ)) (b := Real.pi)
    (c := -(n : ℝ)) hne
  have h0 : -(n : ℝ) * (0 : ℝ) = 0 := by ring
  rw [h0, smul_eq_mul, intervalIntegral.integral_symm (-(n : ℝ) * Real.pi) 0, hint_n_periods n] at hsub
  have hmain : ∫ θ in (0 : ℝ)..Real.pi, P_k m (-(n : ℝ) * θ) = 2 := by
    have h2 : (-(n : ℝ))⁻¹ * -((n : ℝ) * 2) = 2 := by field_simp [hn_pos.ne']
    linarith
  rw [hmain]; ring

/-- Measure bound for the bad set of angles `θ ∈ (0, π)` where some ray is nearly horizontal. -/
private lemma bad_theta_volume_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2) :
    volume {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      ∃ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))| ≤ δ} ≤
      ENNReal.ofReal (48 * (m : ℝ) ^ 2 * δ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let S_j (j : Fin (2 * m)) : Set ℝ :=
    {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))| ≤ δ}
  have hsub_u : {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      ∃ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))| ≤ δ} ⊆
      ⋃ j : Fin (2 * m), S_j j := by
    intro θ ⟨hθ, j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, hθ, hj⟩
  have hvol_j : ∀ j : Fin (2 * m), volume (S_j j) ≤ ENNReal.ofReal (24 * (m : ℝ) * δ) := by
    intro j
    let I_M (M : ℤ) : Set ℝ :=
      Set.Icc ((((j.1 : ℝ) - (M : ℝ) * (m : ℝ)) * Real.pi - 2 * (m : ℝ) * δ) / (n : ℝ))
              ((((j.1 : ℝ) - (M : ℝ) * (m : ℝ)) * Real.pi + 2 * (m : ℝ) * δ) / (n : ℝ))
    have hcov : S_j j ⊆ ⋃ M ∈ Finset.Icc (-(n : ℤ) - 1) 3, I_M M := by
      intro θ ⟨hθ, hsin⟩
      set u : ℝ := ((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ)
      let M : ℤ := round (u / Real.pi)
      have ht_half : |u - (M : ℝ) * Real.pi| ≤ Real.pi / 2 := by
        have h1 := abs_sub_round (u / Real.pi)
        have h2 : u - (M : ℝ) * Real.pi = (u / Real.pi - (M : ℝ)) * Real.pi := by
          field_simp [Real.pi_pos.ne']
        rw [h2, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      have hsin_t : |Real.sin (u - (M : ℝ) * Real.pi)| = |Real.sin u| := by
        have hEq : u = (u - (M : ℝ) * Real.pi) + (M : ℝ) * Real.pi := by ring
        conv_rhs => rw [hEq]
        rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have hu_close : |u - (M : ℝ) * Real.pi| ≤ 2 * δ := by
        calc |u - (M : ℝ) * Real.pi| ≤ 2 * |Real.sin (u - (M : ℝ) * Real.pi)| :=
              abs_le_two_mul_abs_sin ht_half
          _ = 2 * |Real.sin u| := by rw [hsin_t]
          _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hsin (by norm_num)
      have hM_mem : M ∈ Finset.Icc (-(n : ℤ) - 1) 3 := by
        rw [Finset.mem_Icc]
        have hj_lt : (j.1 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast j.2
        have hu_hi : u < 2 * Real.pi := by
          dsimp [u]; rw [div_lt_iff₀ hm_pos]; nlinarith [hθ.1, Real.pi_pos, hn_pos]
        have hu_lo : -(n : ℝ) * Real.pi < u := by
          dsimp [u]; rw [lt_div_iff₀ hm_pos]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have h1 : (n : ℝ) * θ < (n : ℝ) * Real.pi := mul_lt_mul_of_pos_left hθ.2 hn_pos
          have h2 : (n : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi * (m : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg hn_pos.le Real.pi_pos.le) hm1
          have h3 : (0 : ℝ) ≤ (j.1 : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
          linarith
        have hM_hi : (M : ℝ) < 3 := by
          have := (abs_le.mp ht_half).1
          nlinarith [Real.pi_pos]
        have hM_lo : -(n : ℝ) - 1 < (M : ℝ) := by
          have := (abs_le.mp ht_half).2
          nlinarith [Real.pi_pos]
        have h1 : M < 3 := by exact_mod_cast hM_hi
        have h2 : -(n : ℤ) - 1 < M := by exact_mod_cast hM_lo
        omega
      refine Set.mem_iUnion₂.mpr ⟨M, hM_mem, ?_⟩
      rw [Set.mem_Icc]
      have hmul := (abs_le.mp hu_close)
      have hm_eq : (m : ℝ) * (u - (M : ℝ) * Real.pi) = ((j.1 : ℝ) - (M : ℝ) * (m : ℝ)) * Real.pi - (n : ℝ) * θ := by
        dsimp [u]; field_simp [hm_pos.ne']; ring
      have hlo : -2 * (m : ℝ) * δ ≤ ((j.1 : ℝ) - (M : ℝ) * (m : ℝ)) * Real.pi - (n : ℝ) * θ := by
        nlinarith [hmul.1, hm_pos]
      have hhi : ((j.1 : ℝ) - (M : ℝ) * (m : ℝ)) * Real.pi - (n : ℝ) * θ ≤ 2 * (m : ℝ) * δ := by
        nlinarith [hmul.2, hm_pos]
      constructor
      · rw [div_le_iff₀ hn_pos]; linarith
      · rw [le_div_iff₀ hn_pos]; linarith
    calc volume (S_j j)
        ≤ volume (⋃ M ∈ Finset.Icc (-(n : ℤ) - 1) 3, I_M M) := measure_mono hcov
      _ ≤ ∑ M ∈ Finset.Icc (-(n : ℤ) - 1) 3, volume (I_M M) := measure_biUnion_finset_le _ _
      _ = ∑ _M ∈ Finset.Icc (-(n : ℤ) - 1) 3, ENNReal.ofReal (4 * (m : ℝ) * δ / (n : ℝ)) := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [Real.volume_Icc]
          congr 1; field_simp [hn_pos.ne']; ring
      _ = ((Finset.Icc (-(n : ℤ) - 1) 3).card : ℝ≥0∞) * ENNReal.ofReal (4 * (m : ℝ) * δ / (n : ℝ)) := by
          simp
      _ ≤ ENNReal.ofReal (24 * (m : ℝ) * δ) := by
          have hcard : (Finset.Icc (-(n : ℤ) - 1) 3).card ≤ 6 * n := by
            rw [Int.card_Icc]; omega
          have hcast : ((Finset.Icc (-(n : ℤ) - 1) 3).card : ℝ≥0∞) =
              ENNReal.ofReal ((Finset.Icc (-(n : ℤ) - 1) 3).card : ℝ) := by
            rw [ENNReal.ofReal_natCast]
          rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcardR : ((Finset.Icc (-(n : ℤ) - 1) 3).card : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast hcard
          calc ((Finset.Icc (-(n : ℤ) - 1) 3).card : ℝ) * (4 * (m : ℝ) * δ / (n : ℝ))
              ≤ (6 * (n : ℝ)) * (4 * (m : ℝ) * δ / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hcardR (by positivity)
            _ = 24 * (m : ℝ) * δ := by field_simp [hn_pos.ne']; ring
  calc volume _ ≤ volume (⋃ j : Fin (2 * m), S_j j) := measure_mono hsub_u
    _ ≤ ∑ j : Fin (2 * m), volume (S_j j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin (2 * m), ENNReal.ofReal (24 * (m : ℝ) * δ) := Finset.sum_le_sum fun j _ => hvol_j j
    _ = ((2 * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (24 * (m : ℝ) * δ) := by simp
    _ = ENNReal.ofReal (48 * (m : ℝ) ^ 2 * δ) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring

set_option maxHeartbeats 1200000 in
/-- Key truncated energy bound for large `T`: relates the truncated planar root-triangle energy on
`|z| ≤ T` to `Λ_k(0)` plus the `P_k - 2/π` oscillatory integral on `|z| ≤ T`, up to `O(1/T)`. -/
private lemma disk_energy_bound_of_large_T {n k : ℕ} (hn : 256 ≤ n) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n) (hcG : G.coeff (n - 1) = 0)
    (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots) :
    let Gk : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    ∃ T₀ C : ℝ, 0 < T₀ ∧ 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T →
      (Real.pi)⁻¹ * (∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z)).toReal -
        C / T ≤
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (((n - k : ℕ) : ℝ) -
        (({x : ℝ | (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
          Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
      ((1 / 2 : ℝ) * ∫ z in Metric.closedBall (0 : ℂ) T,
        ‖Gk.derivative.eval z / Gk.eval z‖ *
          (P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi)) := by
  intro Gk
  let m : ℕ := n - k
  have hm : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hGk_props := monicIteratedDerivative_props (by omega : k < n) G hG hdG hcG
  have hGk : Gk.Monic := hGk_props.1
  have hdGk : Gk.natDegree = m := hGk_props.2.1
  have hcGk : Gk.coeff (m - 1) = 0 := hGk_props.2.2.1
  set M₀ : ℝ := tailCoeffBound Gk m
  have hM₀ : 1 ≤ M₀ := tailCoeffBound_ge_one Gk m
  let T₀ : ℝ := max 4 (16 * (m : ℝ) * M₀)
  let C : ℝ := 2 * Real.pi * (m : ℝ) * M₀ + 192 * (m : ℝ) ^ 3 * M₀
  refine ⟨T₀, C, by positivity, by positivity, ?_⟩
  intro T hT
  have hT4 : 4 ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := by linarith
  let S_all (θ h : ℝ) : Set ℝ :=
    {x : ℝ | (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
      Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
  let S_le (θ h : ℝ) : Set ℝ :=
    {x : ℝ | ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ T ∧
      (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
  let S_gt (θ h : ℝ) : Set ℝ :=
    {x : ℝ | T < ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ∧
      (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}
  have hS_all_fin : ∀ θ h : ℝ, Real.sin ((k : ℝ) * θ + (m : ℝ) * θ) ≠ 0 → (S_all θ h).Finite := by
    intro θ h hsin
    have hne : sliceRealPoly Gk θ h ((k : ℝ) * θ) ≠ 0 := by
      intro h0; have := sliceRealPoly_coeff_top hGk hdGk θ h ((k : ℝ) * θ)
      rw [h0, Polynomial.coeff_zero] at this; exact hsin this.symm
    have hset : S_all θ h = ↑(sliceRealPoly Gk θ h ((k : ℝ) * θ)).roots.toFinset := by
      ext x
      simp only [S_all, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hne, Polynomial.IsRoot.def, sliceRealPoly_eval]
    rw [hset]; exact Finset.finite_toSet _
  have hsin_n_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Real.sin ((k : ℝ) * θ + (m : ℝ) * θ) ≠ 0 := by
    have hsum : ∀ θ : ℝ, (k : ℝ) * θ + (m : ℝ) * θ = (n : ℝ) * θ := by
      intro θ
      have hkm : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le (by omega)
      linear_combination θ * hkm
    simpa [hsum] using sin_nat_mul_ae_ne_zero n (by omega)
  have hint_Gk := slice_deficit_integrable hGk hdGk hm1 (fun θ => (k : ℝ) * θ)
    (continuous_const.mul continuous_id) hsin_n_ae
  have harea := disk_slice_count_eq_area_integral hGk hdGk hm1 hk hT_pos
  have hSle_slice_meas : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      AEMeasurable (fun h : ℝ => ((S_le θ h).ncard : ℝ≥0∞)) volume := harea.1
  have hSle_outer_meas : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, ((S_le θ h).ncard : ℝ≥0∞))
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)) := harea.2.1
  have harea_eq : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, ((S_le θ h).ncard : ℝ≥0∞) =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T,
        ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
          P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)) := harea.2.2
  have hSle_supp : ∀ θ h : ℝ, T < |h| → S_le θ h = ∅ := by
    intro θ h hh
    ext x
    simp only [S_le, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle
    exfalso
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ =
        ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have him : |h| ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + (h : ℂ) * Complex.I)
      simpa using this
    linarith
  have hSle_le_m : ∀ θ : ℝ, Real.sin ((k : ℝ) * θ + (m : ℝ) * θ) ≠ 0 →
      ∀ h : ℝ, (S_le θ h).ncard ≤ m := by
    intro θ hsin h
    have hsub : S_le θ h ⊆ S_all θ h := fun x hx => hx.2
    exact (Set.ncard_le_ncard hsub (hS_all_fin θ h hsin)).trans (sliceSet_ncard_le hGk hdGk θ h ((k : ℝ) * θ))
  have hIcc_T_ind_int : Integrable ((Set.Icc (-T) T).indicator (fun _ => (m : ℝ))) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (C := (m : ℝ)) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hSle_int_h : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => ((S_le θ h).ncard : ℝ)) volume ∧
      (∫ h : ℝ, ((S_le θ h).ncard : ℝ)) = (∫⁻ h : ℝ, ((S_le θ h).ncard : ℝ≥0∞)).toReal := by
    filter_upwards [hsin_n_ae, hSle_slice_meas] with θ hsin hmeas
    have hmeas_R : AEStronglyMeasurable (fun h : ℝ => ((S_le θ h).ncard : ℝ)) volume := by
      have h1 : AEMeasurable (fun h : ℝ => ((S_le θ h).ncard : ℝ≥0∞).toReal) volume :=
        ENNReal.measurable_toReal.comp_aemeasurable hmeas
      have heq : (fun h : ℝ => ((S_le θ h).ncard : ℝ≥0∞).toReal) = (fun h : ℝ => ((S_le θ h).ncard : ℝ)) :=
        funext fun h => by simp
      rw [heq] at h1
      exact h1.aestronglyMeasurable
    have hdom : ∀ h : ℝ, ‖((S_le θ h).ncard : ℝ)‖ ≤ (Set.Icc (-T) T).indicator (fun _ => (m : ℝ)) h := by
      intro h
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      by_cases hh : h ∈ Set.Icc (-T) T
      · rw [Set.indicator_of_mem hh]; exact_mod_cast hSle_le_m θ hsin h
      · rw [Set.indicator_of_notMem hh]
        have habs : T < |h| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hSle_supp θ h habs, Set.ncard_empty, Nat.cast_zero]
    have hint : Integrable (fun h : ℝ => ((S_le θ h).ncard : ℝ)) volume :=
      hIcc_T_ind_int.mono' hmeas_R (Filter.Eventually.of_forall hdom)
    refine ⟨hint, ?_⟩
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _) hmeas_R]
    congr 1
    refine MeasureTheory.lintegral_congr fun h => ?_
    simp
  have hSle_int_θ : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((S_le θ h).ncard : ℝ)) (Set.Ioo (0 : ℝ) Real.pi) ∧
      (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((S_le θ h).ncard : ℝ)) =
      (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, ((S_le θ h).ncard : ℝ≥0∞)).toReal := by
    have hmeas_outer_R : AEStronglyMeasurable (fun θ : ℝ => ∫ h : ℝ, ((S_le θ h).ncard : ℝ))
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
      have h1 : AEMeasurable (fun θ : ℝ => (∫⁻ h : ℝ, ((S_le θ h).ncard : ℝ≥0∞)).toReal)
          ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
        ENNReal.measurable_toReal.comp_aemeasurable hSle_outer_meas
      exact h1.aestronglyMeasurable.congr (by filter_upwards [hSle_int_h] with θ hθ; exact hθ.2.symm)
    have hbd_outer : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
        ‖∫ h : ℝ, ((S_le θ h).ncard : ℝ)‖ ≤ 2 * (m : ℝ) * T := by
      filter_upwards [hsin_n_ae, hSle_int_h] with θ hsin ⟨hint, _⟩
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => Nat.cast_nonneg _)]
      have h1 : (∫ h : ℝ, ((S_le θ h).ncard : ℝ)) ≤
          ∫ h : ℝ, (Set.Icc (-T) T).indicator (fun _ => (m : ℝ)) h := by
        refine MeasureTheory.integral_mono hint hIcc_T_ind_int fun h => ?_
        by_cases hh : h ∈ Set.Icc (-T) T
        · rw [Set.indicator_of_mem hh]; exact Nat.cast_le.mpr (hSle_le_m θ hsin h)
        · rw [Set.indicator_of_notMem hh]
          have habs : T < |h| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
            rcases hh with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hSle_supp θ h habs, Set.ncard_empty, Nat.cast_zero]
      have h2 : (∫ h : ℝ, (Set.Icc (-T) T).indicator (fun _ => (m : ℝ)) h) = 2 * (m : ℝ) * T := by
        rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
          Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
      linarith
    have hint_θ : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((S_le θ h).ncard : ℝ)) (Set.Ioo (0 : ℝ) Real.pi) := by
      have hfin_Ioo : volume (Set.Ioo (0 : ℝ) Real.pi) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const (C := 2 * (m : ℝ) * T) (hs := hfin_Ioo.ne)).mono' hmeas_outer_R hbd_outer
    refine ⟨hint_θ, ?_⟩
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => MeasureTheory.integral_nonneg fun _ => Nat.cast_nonneg _) hmeas_outer_R]
    congr 1
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hsin_n_ae, hSle_int_h] with θ hsin ⟨_, heq⟩
    rw [heq, ENNReal.ofReal_toReal]
    have hlt : (∫⁻ h : ℝ, ((S_le θ h).ncard : ℝ≥0∞)) ≤ ENNReal.ofReal (2 * (m : ℝ) * T) := by
      calc (∫⁻ h : ℝ, ((S_le θ h).ncard : ℝ≥0∞))
          ≤ ∫⁻ h : ℝ, (Set.Icc (-T) T).indicator (fun _ => (m : ℝ≥0∞)) h := by
            refine MeasureTheory.lintegral_mono fun h => ?_
            by_cases hh : h ∈ Set.Icc (-T) T
            · rw [Set.indicator_of_mem hh]; exact Nat.cast_le.mpr (hSle_le_m θ hsin h)
            · rw [Set.indicator_of_notMem hh]
              have habs : T < |h| := by
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
                rcases hh with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              rw [hSle_supp θ h habs, Set.ncard_empty, Nat.cast_zero]
        _ = (m : ℝ≥0∞) * volume (Set.Icc (-T) T) := by
            rw [MeasureTheory.lintegral_indicator measurableSet_Icc, MeasureTheory.setLIntegral_const]
        _ = ENNReal.ofReal (2 * (m : ℝ) * T) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
  let B_T : Set ℝ := {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧
    ∃ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))| ≤ 4 * M₀ / T ^ 2}
  have hB_meas : MeasurableSet B_T := by
    have h1 : B_T = Set.Ioo (0 : ℝ) Real.pi ∩ ⋃ j : Fin (2 * m),
        {θ : ℝ | |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))| ≤ 4 * M₀ / T ^ 2} := by
      ext θ; simp [B_T]
    rw [h1]
    refine measurableSet_Ioo.inter (MeasurableSet.iUnion fun j => ?_)
    exact (isClosed_le (Continuous.abs (by fun_prop)) continuous_const).measurableSet
  have hB_vol : volume B_T ≤ ENNReal.ofReal (192 * (m : ℝ) ^ 2 * M₀ / T ^ 2) := by
    have hδ0 : 0 < 4 * M₀ / T ^ 2 := by positivity
    have hδ1 : 4 * M₀ / T ^ 2 ≤ 1 / 2 := by
      have hT16 : 16 * (m : ℝ) * M₀ ≤ T := le_trans (le_max_right _ _) hT
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hT16, hT4, hM₀, hm1R]
    have hb := bad_theta_volume_le hm1 (by omega : 1 ≤ n) hδ0 hδ1
    convert hb using 2
    ring
  have hslice_lb : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) Real.pi)),
      T * (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) -
        4 * (m : ℝ) * M₀ / T - B_T.indicator (fun _ => 2 * (m : ℝ) * T) θ ≤
      (∫ h : ℝ, ((m : ℝ) - ((S_all θ h).ncard : ℝ))) + (∫ h : ℝ, ((S_le θ h).ncard : ℝ)) := by
    filter_upwards [hsin_n_ae, hint_Gk.1, hSle_int_h, ae_restrict_mem measurableSet_Ioo] with
      θ hsin hGk_i ⟨hSle_i, _⟩ hθ_mem
    have hpt_add : ∀ h : ℝ, ((m : ℝ) - ((S_all θ h).ncard : ℝ)) + ((S_le θ h).ncard : ℝ) =
        (m : ℝ) - ((S_gt θ h).ncard : ℝ) := by
      intro h
      have hfin := hS_all_fin θ h hsin
      have hunion : S_all θ h = S_le θ h ∪ S_gt θ h := by
        ext x; simp only [S_all, S_le, S_gt, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hx; rcases le_or_gt _ T with hle | hgt
          · exact Or.inl ⟨hle, hx⟩
          · exact Or.inr ⟨hgt, hx⟩
        · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
      have hdisj : Disjoint (S_le θ h) (S_gt θ h) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.1 h2.1
      have hcard : (S_all θ h).ncard = (S_le θ h).ncard + (S_gt θ h).ncard := by
        rw [hunion, Set.ncard_union_eq hdisj (hfin.subset fun _ hx => hx.2) (hfin.subset fun _ hx => hx.2)]
      have hcardR : ((S_all θ h).ncard : ℝ) = ((S_le θ h).ncard : ℝ) + ((S_gt θ h).ncard : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hsum_int : (∫ h : ℝ, ((m : ℝ) - ((S_all θ h).ncard : ℝ))) + (∫ h : ℝ, ((S_le θ h).ncard : ℝ)) =
        ∫ h : ℝ, ((m : ℝ) - ((S_gt θ h).ncard : ℝ)) := by
      rw [← MeasureTheory.integral_add hGk_i hSle_i]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt_add)
    rw [hsum_int]
    have hgt_le_m : ∀ h : ℝ, (S_gt θ h).ncard ≤ m := by
      intro h
      have hsub : S_gt θ h ⊆ S_all θ h := fun x hx => hx.2
      exact (Set.ncard_le_ncard hsub (hS_all_fin θ h hsin)).trans (sliceSet_ncard_le hGk hdGk θ h ((k : ℝ) * θ))
    have hnonneg : 0 ≤ ∫ h : ℝ, ((m : ℝ) - ((S_gt θ h).ncard : ℝ)) :=
      MeasureTheory.integral_nonneg fun h => sub_nonneg.mpr (Nat.cast_le.mpr (hgt_le_m h))
    by_cases hθ_bad : θ ∈ B_T
    · rw [Set.indicator_of_mem hθ_bad]
      have hsum_le : (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) ≤ 2 * (m : ℝ) := by
        calc _ ≤ ∑ _j : Fin (2 * m), (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_sin_le_one _
          _ = 2 * (m : ℝ) := by simp
      have h1 : T * (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) ≤
          2 * (m : ℝ) * T := by nlinarith
      have h2 : 0 ≤ 4 * (m : ℝ) * M₀ / T := by positivity
      linarith
    · rw [Set.indicator_of_notMem hθ_bad, sub_zero]
      have hall_good : ∀ j : Fin (2 * m),
          4 * M₀ / T ^ 2 < |Real.sin (((j.1 : ℝ) * Real.pi - ((k + m : ℕ) : ℝ) * θ) / (m : ℝ))| := by
        intro j
        by_contra hle
        push Not at hle
        apply hθ_bad
        refine ⟨hθ_mem, j, ?_⟩
        have hkm : k + m = n := Nat.add_sub_of_le (by omega)
        rwa [hkm] at hle
      obtain ⟨H₀, hH₀_pos, hH₀_all⟩ := sliceSet_ncard_eq_of_large_abs_h hGk hdGk hm1
      have hH₀_eq : ∀ h : ℝ, H₀ ≤ |h| → (S_all θ h).ncard = m := fun h hh =>
        hH₀_all θ h ((k : ℝ) * θ) hsin hh
      let H : ℝ := max (T + 2 * M₀ + 1) (H₀ + 1)
      have hH_gt_T : T + 2 * M₀ < H := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hH_gt_H₀ : H₀ < H := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hH_pos : 0 < H := by linarith
      have hzero_out : ∀ h : ℝ, h ∉ Set.Icc (-H) H → ((m : ℝ) - ((S_gt θ h).ncard : ℝ)) = 0 := by
        intro h hh
        have habs : H < |h| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [← hpt_add h]
        have h1 : (S_all θ h).ncard = m := hH₀_eq h (by linarith)
        have h2 : S_le θ h = ∅ := hSle_supp θ h (by linarith)
        rw [h1, h2, Set.ncard_empty, Nat.cast_zero, sub_self, add_zero]
      have hint_eq_Icc : (∫ h : ℝ, ((m : ℝ) - ((S_gt θ h).ncard : ℝ))) =
          ∫ h in Set.Icc (-H) H, ((m : ℝ) - ((S_gt θ h).ncard : ℝ)) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Icc]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        by_cases hh : h ∈ Set.Icc (-H) H
        · rw [Set.indicator_of_mem hh]
        · rw [Set.indicator_of_notMem hh]; dsimp only; rw [hzero_out h hh]
      rw [hint_eq_Icc]
      let aj (j : Fin (2 * m)) : ℝ := Real.sin (((j.1 : ℝ) * Real.pi - ((k + m : ℕ) : ℝ) * θ) / (m : ℝ))
      let Ij (j : Fin (2 * m)) : Set ℝ :=
        if 0 < aj j then Set.Icc (aj j * T - 2 * M₀ / T) H
        else Set.Icc (-H) (aj j * T + 2 * M₀ / T)
      have hgt_bound : ∀ h ∈ Set.Icc (-H) H,
          ((S_gt θ h).ncard : ℝ) ≤ ∑ j : Fin (2 * m), (Ij j).indicator (fun _ => (1 : ℝ)) h := by
        intro h hh
        have hfin_gt : (S_gt θ h).Finite := (hS_all_fin θ h hsin).subset fun x hx => hx.2
        let ψ (x : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
        have hsec : ∀ x ∈ S_gt θ h, ∃ (j : Fin (2 * m)) (φ : ℝ),
            ψ x = (‖ψ x‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∧
            |φ - (((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ))| ≤ 2 * M₀ / ((m : ℝ) * ‖ψ x‖ ^ 2) ∧
            Real.sin ((k : ℝ) * θ + (m : ℝ) * φ) = epsFn Gk k θ m ‖ψ x‖ φ := fun x hx =>
          exists_sector_of_outer_zero hGk hdGk hcGk hm θ hT hx.1 hx.2
        classical
        let pickJ (x : ℝ) : Fin (2 * m) := if hx : x ∈ S_gt θ h then (hsec x hx).choose else ⟨0, by omega⟩
        let goodJ : Finset (Fin (2 * m)) := Finset.univ.filter fun j => h ∈ Ij j
        have hmaps : ∀ x ∈ hfin_gt.toFinset, pickJ x ∈ goodJ := by
          intro x hx
          have hx' : x ∈ S_gt θ h := hfin_gt.mem_toFinset.mp hx
          have hspec := (hsec x hx').choose_spec
          set j := pickJ x
          have hj_eq : j = (hsec x hx').choose := dif_pos hx'
          obtain ⟨φ, hpol, hφ_close, _⟩ := hspec
          rw [← hj_eq] at hφ_close
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j, ?_⟩
          have hh_polar : h = ‖ψ x‖ * Real.sin (φ - θ) := by
            have h1 : (x : ℂ) + (h : ℂ) * Complex.I = Complex.exp (-(θ : ℂ) * Complex.I) * ψ x := by
              dsimp [ψ]; rw [← mul_assoc, ← Complex.exp_add]; simp
            rw [hpol] at h1
            have h2 : Complex.exp (-(θ : ℂ) * Complex.I) * ((‖ψ x‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
                (‖ψ x‖ : ℂ) * Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) := by
              rw [← mul_assoc, mul_comm (Complex.exp _) (‖ψ x‖ : ℂ), mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
            rw [h2] at h1
            have him := congrArg Complex.im h1
            rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.exp_ofReal_mul_I_im] at him
            exact him
          have hr_gt : T < ‖ψ x‖ := hx'.1
          have hφj_sub : (((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ)) - θ =
              ((j.1 : ℝ) * Real.pi - ((k + m : ℕ) : ℝ) * θ) / (m : ℝ) := by
            push_cast; field_simp [hm_pos.ne']; ring
          have herr : |h - ‖ψ x‖ * aj j| ≤ 2 * M₀ / T := by
            rw [hh_polar, ← mul_sub, abs_mul, abs_of_pos (by linarith)]
            calc ‖ψ x‖ * |Real.sin (φ - θ) - aj j|
                ≤ ‖ψ x‖ * |(φ - θ) - ((((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ)) - θ)| := by
                  rw [hφj_sub]; exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (by linarith)
              _ = ‖ψ x‖ * |φ - (((j.1 : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ))| := by ring_nf
              _ ≤ ‖ψ x‖ * (2 * M₀ / ((m : ℝ) * ‖ψ x‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hφ_close (by linarith)
              _ = 2 * M₀ / ((m : ℝ) * ‖ψ x‖) := by
                  have hne : ‖ψ x‖ ≠ 0 := by linarith
                  field_simp [hne, hm_pos.ne']
              _ ≤ 2 * M₀ / T := by
                  refine div_le_div_of_nonneg_left (by positivity) hT_pos ?_
                  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
                  nlinarith
          dsimp [Ij]
          split_ifs with haj_pos
          · refine ⟨?_, hh.2⟩
            have := (abs_le.mp herr).1
            nlinarith
          · refine ⟨hh.1, ?_⟩
            have haj_neg : aj j < 0 := by
              have hne0 : aj j ≠ 0 := by
                intro h0; have := hall_good j; rw [show Real.sin _ = aj j from rfl, h0, abs_zero] at this
                linarith [show 0 < 4 * M₀ / T ^ 2 by positivity]
              exact lt_of_le_of_ne (not_lt.mp haj_pos) hne0
            have := (abs_le.mp herr).2
            nlinarith
        have hinj : Set.InjOn pickJ (hfin_gt.toFinset : Set ℝ) := by
          intro x₁ hx₁ x₂ hx₂ hjeq
          have hx₁' : x₁ ∈ S_gt θ h := hfin_gt.mem_toFinset.mp hx₁
          have hx₂' : x₂ ∈ S_gt θ h := hfin_gt.mem_toFinset.mp hx₂
          set j := pickJ x₁
          have hj1 : j = (hsec x₁ hx₁').choose := dif_pos hx₁'
          have hj2 : j = (hsec x₂ hx₂').choose := hjeq.trans (dif_pos hx₂')
          obtain ⟨φ₁, hpol₁, hφ₁, hF₁⟩ := (hsec x₁ hx₁').choose_spec
          obtain ⟨φ₂, hpol₂, hφ₂, hF₂⟩ := (hsec x₂ hx₂').choose_spec
          rw [← hj1] at hφ₁
          rw [← hj2] at hφ₂
          have hh_of : ∀ (x : ℝ) (φ : ℝ), ψ x = (‖ψ x‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) →
              h = ‖ψ x‖ * Real.sin (φ - θ) := by
            intro x φ hpol
            have h1 : (x : ℂ) + (h : ℂ) * Complex.I = Complex.exp (-(θ : ℂ) * Complex.I) * ψ x := by
              dsimp [ψ]; rw [← mul_assoc, ← Complex.exp_add]; simp
            rw [hpol] at h1
            have h2 : Complex.exp (-(θ : ℂ) * Complex.I) * ((‖ψ x‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
                (‖ψ x‖ : ℂ) * Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) := by
              rw [← mul_assoc, mul_comm (Complex.exp _) (‖ψ x‖ : ℂ), mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
            rw [h2] at h1
            have him := congrArg Complex.im h1
            rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.exp_ofReal_mul_I_im] at him
            exact him
          have hh12 : ‖ψ x₁‖ * Real.sin (φ₁ - θ) = ‖ψ x₂‖ * Real.sin (φ₂ - θ) :=
            (hh_of x₁ φ₁ hpol₁).symm.trans (hh_of x₂ φ₂ hpol₂)
          have hpair : ‖ψ x₁‖ = ‖ψ x₂‖ ∧ φ₁ = φ₂ := by
            rcases le_total ‖ψ x₁‖ ‖ψ x₂‖ with hle | hle
            · exact sector_unique_height hm θ hT j (hall_good j) hx₁'.1 hle hφ₁ hφ₂ hF₁ hF₂ hh12
            · have hrev := sector_unique_height hm θ hT j (hall_good j) hx₂'.1 hle hφ₂ hφ₁ hF₂ hF₁ hh12.symm
              exact ⟨hrev.1.symm, hrev.2.symm⟩
          have hψ_eq : ψ x₁ = ψ x₂ := by rw [hpol₁, hpol₂, hpair.1, hpair.2]
          have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) hψ_eq
          have hre := congrArg Complex.re h1
          simpa using hre
        have hcard_le : (S_gt θ h).ncard ≤ goodJ.card := by
          rw [Set.ncard_eq_toFinset_card _ hfin_gt]
          exact Finset.card_le_card_of_injOn pickJ hmaps hinj
        have hsum_ind : (∑ j : Fin (2 * m), (Ij j).indicator (fun _ => (1 : ℝ)) h) = (goodJ.card : ℝ) := by
          simp only [goodJ, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : h ∈ Ij j
          · simp [hj]
          · simp [hj]
        rw [hsum_ind]
        exact_mod_cast hcard_le
      have hIj_meas : ∀ j : Fin (2 * m), MeasurableSet (Ij j) := fun j => by
        dsimp [Ij]; split_ifs <;> exact measurableSet_Icc
      have hfin_Icc : volume (Set.Icc (-H) H) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hsum_ind_int : IntegrableOn
          (fun h : ℝ => ∑ j : Fin (2 * m), (Ij j).indicator (fun _ => (1 : ℝ)) h)
          (Set.Icc (-H) H) :=
        integrable_finsetSum _ fun j _ =>
          (integrableOn_const (C := (1 : ℝ)) (hs := hfin_Icc.ne)).indicator (hIj_meas j)
      have hgt_int_Icc : IntegrableOn (fun h : ℝ => ((m : ℝ) - ((S_gt θ h).ncard : ℝ))) (Set.Icc (-H) H) := by
        have h1 : Integrable (fun h : ℝ => ((m : ℝ) - ((S_all θ h).ncard : ℝ)) + ((S_le θ h).ncard : ℝ)) volume :=
          hGk_i.add hSle_i
        exact (h1.congr (Filter.Eventually.of_forall hpt_add)).integrableOn
      have hrhs_int_Icc : IntegrableOn
          (fun h : ℝ => (m : ℝ) - ∑ j : Fin (2 * m), (Ij j).indicator (fun _ => (1 : ℝ)) h)
          (Set.Icc (-H) H) :=
        (integrableOn_const (C := (m : ℝ)) (hs := hfin_Icc.ne)).sub hsum_ind_int
      have hmono : (∫ h in Set.Icc (-H) H,
            ((m : ℝ) - ∑ j : Fin (2 * m), (Ij j).indicator (fun _ => (1 : ℝ)) h)) ≤
          ∫ h in Set.Icc (-H) H, ((m : ℝ) - ((S_gt θ h).ncard : ℝ)) := by
        refine MeasureTheory.setIntegral_mono_on hrhs_int_Icc hgt_int_Icc measurableSet_Icc fun h hh => ?_
        linarith [hgt_bound h hh]
      have hlhs_eval : (∫ h in Set.Icc (-H) H,
            ((m : ℝ) - ∑ j : Fin (2 * m), (Ij j).indicator (fun _ => (1 : ℝ)) h)) =
          T * (∑ j : Fin (2 * m), |aj j|) - 4 * (m : ℝ) * M₀ / T := by
        rw [MeasureTheory.integral_sub (integrableOn_const (C := (m : ℝ)) (hs := hfin_Icc.ne)) hsum_ind_int,
          MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
          MeasureTheory.integral_finsetSum _ fun j _ =>
            (integrableOn_const (C := (1 : ℝ)) (hs := hfin_Icc.ne)).indicator (hIj_meas j)]
        have hterm_j : ∀ j : Fin (2 * m),
            (∫ h in Set.Icc (-H) H, (Ij j).indicator (fun _ => (1 : ℝ)) h) =
            H - |aj j| * T + 2 * M₀ / T := by
          intro j
          have haj_le1 : |aj j| ≤ 1 := Real.abs_sin_le_one _
          have h2M : 2 * M₀ / T ≤ 2 * M₀ := div_le_self (by positivity) (by linarith)
          have h2M0 : 0 ≤ 2 * M₀ / T := by positivity
          have hsub_Icc : Ij j ⊆ Set.Icc (-H) H := by
            dsimp [Ij]
            split_ifs with hp
            · intro x hx
              have hprod : 0 < aj j * T := mul_pos hp hT_pos
              exact ⟨by linarith [hx.1, hH_gt_T, h2M, hprod], hx.2⟩
            · intro x hx
              have haj_le : aj j ≤ 0 := not_lt.mp hp
              exact ⟨hx.1, by linarith [hx.2, mul_nonpos_of_nonpos_of_nonneg haj_le hT_pos.le, hH_gt_T, h2M]⟩
          rw [MeasureTheory.setIntegral_indicator (hIj_meas j), Set.inter_eq_right.mpr hsub_Icc,
            MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
          dsimp [Ij]
          split_ifs with hp
          · rw [Real.volume_Icc, ENNReal.toReal_ofReal, abs_of_pos hp]
            · ring
            · have haj1 : aj j ≤ 1 := (abs_le.mp haj_le1).2
              nlinarith [hH_gt_T, h2M0, haj1, hT_pos]
          · have haj_le : aj j ≤ 0 := not_lt.mp hp
            rw [Real.volume_Icc, ENNReal.toReal_ofReal, abs_of_nonpos haj_le]
            · ring
            · have haj_m1 : -1 ≤ aj j := (abs_le.mp haj_le1).1
              nlinarith [hH_gt_T, h2M0, haj_m1, hT_pos]
        simp_rw [hterm_j, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
        push_cast; ring
      have hkm : k + m = n := Nat.add_sub_of_le (by omega)
      have haj_eq : (∑ j : Fin (2 * m), |aj j|) =
          ∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))| := by
        refine Finset.sum_congr rfl fun j _ => by simp [aj, hkm]
      rw [hlhs_eval, haj_eq] at hmono
      exact hmono
  have hfin_Ioo : volume (Set.Ioo (0 : ℝ) Real.pi) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hsum_aj_int : IntegrableOn
      (fun θ : ℝ => T * ∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|)
      (Set.Ioo (0 : ℝ) Real.pi) :=
    (Continuous.integrableOn_Icc (continuous_const.mul
      (continuous_finsetSum _ fun j _ => Continuous.abs (by fun_prop)))).mono_set
      Set.Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ => 4 * (m : ℝ) * M₀ / T) (Set.Ioo (0 : ℝ) Real.pi) :=
    integrableOn_const (hs := hfin_Ioo.ne)
  have hsub1_int : IntegrableOn (fun θ : ℝ =>
      T * (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) -
        4 * (m : ℝ) * M₀ / T) (Set.Ioo (0 : ℝ) Real.pi) := hsum_aj_int.sub hconst_int
  have hB_ind_int : IntegrableOn (B_T.indicator (fun _ => 2 * (m : ℝ) * T)) (Set.Ioo (0 : ℝ) Real.pi) :=
    (integrableOn_const (C := 2 * (m : ℝ) * T) (hs := hfin_Ioo.ne)).indicator hB_meas
  have hLHS_int : IntegrableOn (fun θ : ℝ =>
      T * (∑ j : Fin (2 * m), |Real.sin (((j.1 : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) -
        4 * (m : ℝ) * M₀ / T - B_T.indicator (fun _ => 2 * (m : ℝ) * T) θ) (Set.Ioo (0 : ℝ) Real.pi) :=
    hsub1_int.sub hB_ind_int
  have hRHS_int : IntegrableOn (fun θ : ℝ =>
      (∫ h : ℝ, ((m : ℝ) - ((S_all θ h).ncard : ℝ))) + (∫ h : ℝ, ((S_le θ h).ncard : ℝ)))
      (Set.Ioo (0 : ℝ) Real.pi) := hint_Gk.2.add hSle_int_θ.1
  have hint_ineq := MeasureTheory.integral_mono_ae hLHS_int hRHS_int hslice_lb
  rw [MeasureTheory.integral_sub hsub1_int hB_ind_int,
    MeasureTheory.integral_sub hsum_aj_int hconst_int,
    MeasureTheory.integral_const_mul, integral_sum_abs_aj hm1 (by omega : 1 ≤ n),
    MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul,
    MeasureTheory.setIntegral_indicator hB_meas,
    Set.inter_eq_right.mpr (fun _ h => h.1), MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul,
    MeasureTheory.integral_add hint_Gk.2 hSle_int_θ.1, hSle_int_θ.2, harea_eq] at hint_ineq
  have hB_toReal : (volume B_T).toReal ≤ 192 * (m : ℝ) ^ 2 * M₀ / T ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_vol
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have h2mT_lb : 2 * (m : ℝ) * T - C / T ≤
      (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((m : ℝ) - ((S_all θ h).ncard : ℝ))) +
      (1 / 2 : ℝ) * (∫⁻ z in Metric.closedBall (0 : ℂ) T,
        ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
          P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg))).toReal := by
    have hB_term : (volume B_T).toReal * (2 * (m : ℝ) * T) ≤ 384 * (m : ℝ) ^ 3 * M₀ / T := by
      calc (volume B_T).toReal * (2 * (m : ℝ) * T)
          ≤ (192 * (m : ℝ) ^ 2 * M₀ / T ^ 2) * (2 * (m : ℝ) * T) :=
            mul_le_mul_of_nonneg_right hB_toReal (by positivity)
        _ = 384 * (m : ℝ) ^ 3 * M₀ / T := by field_simp [hT_pos.ne']; ring
    have hC_eq : C / T = 2 * Real.pi * (m : ℝ) * M₀ / T + 192 * (m : ℝ) ^ 3 * M₀ / T := by
      dsimp [C]; ring
    have hpi_eq : (1 / 2 : ℝ) * (Real.pi * (4 * (m : ℝ) * M₀ / T)) = 2 * Real.pi * (m : ℝ) * M₀ / T := by ring
    have h4mT : (1 / 2 : ℝ) * (T * (4 * (m : ℝ))) = 2 * (m : ℝ) * T := by ring
    have h192 : (1 / 2 : ℝ) * (384 * (m : ℝ) ^ 3 * M₀ / T) = 192 * (m : ℝ) ^ 3 * M₀ / T := by ring
    change _ ≤ (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((m : ℝ) - ((S_all θ h).ncard : ℝ))) + _ at hint_ineq
    linarith
  have hroots_zero : volume (Gk.roots.toFinset : Set ℂ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hV_ae : ∀ᵐ z ∂((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)),
      Gk.derivative.eval z / Gk.eval z = ∑ j : Fin m, (1 : ℂ) / (z - ξ j) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hroots_zero] with z hz
    have hne : Gk.eval z ≠ 0 := by
      intro h0; apply hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hGk.ne_zero]; exact h0
    exact monic_logDeriv_eq_sum_roots hGk hdGk hξ hne
  have hsum_inv_int : IntegrableOn (fun z : ℂ => ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖)
      (Metric.closedBall (0 : ℂ) T) ∧
      (∫ z in Metric.closedBall (0 : ℂ) T, ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) ≤
      2 * Real.pi * (m : ℝ) * T := by
    have hterm_int : ∀ j : Fin m, IntegrableOn (fun z : ℂ => ‖(1 : ℂ) / (z - ξ j)‖)
        (Metric.closedBall (0 : ℂ) T) ∧
        (∫ z in Metric.closedBall (0 : ℂ) T, ‖(1 : ℂ) / (z - ξ j)‖) ≤ 2 * Real.pi * T := by
      intro j
      have heq_fn : (fun z : ℂ => ‖(1 : ℂ) / (z - ξ j)‖) = (fun z : ℂ => ‖z - ξ j‖⁻¹) := by
        ext z; simp
      rw [heq_fn]
      have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖z - ξ j‖⁻¹)
          ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)) :=
        (((measurable_id.sub measurable_const).norm).inv).aestronglyMeasurable
      have hlint_le : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z - ξ j‖⁻¹ ≤
          ENNReal.ofReal (2 * Real.pi * T) := lintegral_inv_norm_sub_closedBall_le (ξ j) hT_pos
      have hfin : HasFiniteIntegral (fun z : ℂ => ‖z - ξ j‖⁻¹)
          ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)) := by
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _))]
        exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
      have hint : IntegrableOn (fun z : ℂ => ‖z - ξ j‖⁻¹) (Metric.closedBall (0 : ℂ) T) :=
        ⟨hmeas, hfin⟩
      refine ⟨hint, ?_⟩
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _)) hmeas]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    refine ⟨integrable_finsetSum _ fun j _ => (hterm_int j).1, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hterm_int j).1]
    calc (∑ j : Fin m, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(1 : ℂ) / (z - ξ j)‖)
        ≤ ∑ _j : Fin m, (2 * Real.pi * T) := Finset.sum_le_sum fun j _ => (hterm_int j).2
      _ = 2 * Real.pi * (m : ℝ) * T := by simp; ring
  have hV_int : IntegrableOn (fun z : ℂ => ‖Gk.derivative.eval z / Gk.eval z‖)
      (Metric.closedBall (0 : ℂ) T) := by
    have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖Gk.derivative.eval z / Gk.eval z‖)
        ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)) :=
      ((Gk.derivative.continuous.measurable.div Gk.continuous.measurable).norm).aestronglyMeasurable
    refine hsum_inv_int.1.mono' hmeas ?_
    filter_upwards [hV_ae] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _), hz]
    exact norm_sum_le _ _
  have hPk_le_one : ∀ v : ℝ, P_k k v ≤ 1 := by
    intro v
    unfold P_k
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (k : ℝ)⁻¹ * ∑ j : Fin k, |Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ))|
        ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Real.abs_sin_le_one _) (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hk_pos.ne']
  have hVPk_meas : AEStronglyMeasurable
      (fun z : ℂ => ‖Gk.derivative.eval z / Gk.eval z‖ *
        P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg))
      ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)) := by
    have hP_cont : Continuous (P_k k) := by
      unfold P_k
      exact continuous_const.mul (continuous_finsetSum _ fun j _ => Continuous.abs (by fun_prop))
    have hV_m : Measurable (fun z : ℂ => Gk.derivative.eval z / Gk.eval z) :=
      Gk.derivative.continuous.measurable.div Gk.continuous.measurable
    have harg1 : Measurable (fun z : ℂ => -(Gk.eval z).arg) :=
      (Complex.measurable_arg.comp Gk.continuous.measurable).neg
    have harg2 : Measurable (fun z : ℂ => (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) :=
      measurable_const.mul (Complex.measurable_arg.comp hV_m)
    exact (hV_m.norm.mul (hP_cont.measurable.comp (harg1.add harg2))).aestronglyMeasurable
  have hVPk_int : IntegrableOn
      (fun z : ℂ => ‖Gk.derivative.eval z / Gk.eval z‖ *
        P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg))
      (Metric.closedBall (0 : ℂ) T) := by
    refine hV_int.mono' hVPk_meas (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (P_k_nonneg k _))]
    calc _ ≤ ‖Gk.derivative.eval z / Gk.eval z‖ * 1 :=
          mul_le_mul_of_nonneg_left (hPk_le_one _) (norm_nonneg _)
      _ = ‖Gk.derivative.eval z / Gk.eval z‖ := mul_one _
  have hVPk_toReal :
      (∫⁻ z in Metric.closedBall (0 : ℂ) T,
        ENNReal.ofReal (‖Gk.derivative.eval z / Gk.eval z‖ *
          P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg))).toReal =
      ∫ z in Metric.closedBall (0 : ℂ) T,
        ‖Gk.derivative.eval z / Gk.eval z‖ *
          P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (P_k_nonneg k _)) hVPk_meas]
  have hen_int : IntegrableOn (energyIntegrand ξ) (Metric.closedBall (0 : ℂ) T) := by
    refine hsum_inv_int.1.mono' (measurable_energyIntegrand ξ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (energyIntegrand_nonneg ξ z)]
    unfold energyIntegrand
    linarith [norm_nonneg (∑ j : Fin m, (1 : ℂ) / (z - ξ j))]
  have hen_eq : (∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z)).toReal =
      (∫ z in Metric.closedBall (0 : ℂ) T, ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) -
      (∫ z in Metric.closedBall (0 : ℂ) T, ‖Gk.derivative.eval z / Gk.eval z‖) := by
    rw [← MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => energyIntegrand_nonneg ξ z)
      (measurable_energyIntegrand ξ).aestronglyMeasurable]
    rw [← MeasureTheory.integral_sub hsum_inv_int.1 hV_int]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hV_ae] with z hz
    unfold energyIntegrand
    rw [hz]
  have hen_le : (Real.pi)⁻¹ * (∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (energyIntegrand ξ z)).toReal ≤
      2 * (m : ℝ) * T - (Real.pi)⁻¹ * (∫ z in Metric.closedBall (0 : ℂ) T, ‖Gk.derivative.eval z / Gk.eval z‖) := by
    rw [hen_eq, mul_sub]
    have h1 : (Real.pi)⁻¹ * (∫ z in Metric.closedBall (0 : ℂ) T, ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) ≤
        2 * (m : ℝ) * T := by
      calc _ ≤ (Real.pi)⁻¹ * (2 * Real.pi * (m : ℝ) * T) :=
            mul_le_mul_of_nonneg_left hsum_inv_int.2 (inv_nonneg.mpr Real.pi_pos.le)
        _ = 2 * (m : ℝ) * T := by field_simp [Real.pi_pos.ne']
    linarith
  have hosc_split :
      (∫ z in Metric.closedBall (0 : ℂ) T,
        ‖Gk.derivative.eval z / Gk.eval z‖ *
          (P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi)) =
      (∫ z in Metric.closedBall (0 : ℂ) T,
        ‖Gk.derivative.eval z / Gk.eval z‖ *
          P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)) -
      (2 / Real.pi) * (∫ z in Metric.closedBall (0 : ℂ) T, ‖Gk.derivative.eval z / Gk.eval z‖) := by
    have heq : (fun z : ℂ => ‖Gk.derivative.eval z / Gk.eval z‖ *
          (P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi)) =
        (fun z : ℂ => ‖Gk.derivative.eval z / Gk.eval z‖ *
          P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) -
          (2 / Real.pi) * ‖Gk.derivative.eval z / Gk.eval z‖) := funext fun z => by ring
    rw [heq, MeasureTheory.integral_sub hVPk_int (hV_int.const_mul (2 / Real.pi)),
      MeasureTheory.integral_const_mul]
  rw [hVPk_toReal] at h2mT_lb
  rw [hosc_split]
  have hhalf_pi : (1 / 2 : ℝ) * (2 / Real.pi) = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
  have hhalf_V : (1 / 2 : ℝ) * ((2 / Real.pi) * (∫ z in Metric.closedBall (0 : ℂ) T, ‖Gk.derivative.eval z / Gk.eval z‖)) =
      (Real.pi)⁻¹ * (∫ z in Metric.closedBall (0 : ℂ) T, ‖Gk.derivative.eval z / Gk.eval z‖) := by
    rw [← mul_assoc, hhalf_pi]
  change _ ≤ ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((m : ℝ) - ((S_all θ h).ncard : ℝ))) + _
  linarith

/- ### Section 6: Fourier Series of `P_k`, Annulus Cauchy Bound, and Final Assembly -/

/-- Closed form of `P_k(v)` on `[0, π]`: `P_k(v) = cos((v - π/2)/k) / (k * sin(π/(2k)))`. -/
private lemma P_k_eq_cos_div {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) Real.pi) :
    P_k k v = Real.cos ((v - Real.pi / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  unfold P_k
  have hsum_abs : (∑ j : Fin k, |Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ))|) =
      ∑ j : Fin k, Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ => abs_of_nonneg ?_
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (by nlinarith [hv.1, Real.pi_pos, Nat.cast_nonneg (α := ℝ) j.1]) hk_pos.le
    · rw [div_le_iff₀ hk_pos]
      have hj1 : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
      nlinarith [hv.2, Real.pi_pos]
  rw [hsum_abs]
  have htele : 2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
      (∑ j : Fin k, Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ))) =
      2 * Real.cos ((v - Real.pi / 2) / (k : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin k,
        2 * Real.sin (Real.pi / (2 * (k : ℝ))) * Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ)) =
        Real.cos ((v + ((j.1 : ℝ) - 1 / 2) * Real.pi) / (k : ℝ)) -
        Real.cos ((v + (((j.1 + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi) / (k : ℝ)) := by
      intro j
      set A := (v + (j.1 : ℝ) * Real.pi) / (k : ℝ)
      set B := Real.pi / (2 * (k : ℝ))
      have h1 : (v + ((j.1 : ℝ) - 1 / 2) * Real.pi) / (k : ℝ) = A - B := by
        dsimp [A, B]; field_simp [hk_pos.ne']; ring
      have h2 : (v + (((j.1 + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi) / (k : ℝ) = A + B := by
        dsimp [A, B]; push_cast; field_simp [hk_pos.ne']; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      Real.cos ((v + ((i : ℝ) - 1 / 2) * Real.pi) / (k : ℝ)) -
      Real.cos ((v + (((i + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi) / (k : ℝ)))]
    rw [Finset.sum_range_sub' (fun i : ℕ => Real.cos ((v + ((i : ℝ) - 1 / 2) * Real.pi) / (k : ℝ))) k]
    have h0 : (v + (((0 : ℕ) : ℝ) - 1 / 2) * Real.pi) / (k : ℝ) = (v - Real.pi / 2) / (k : ℝ) := by
      push_cast; ring
    have hk_arg : (v + ((k : ℝ) - 1 / 2) * Real.pi) / (k : ℝ) = (v - Real.pi / 2) / (k : ℝ) + Real.pi := by
      field_simp [hk_pos.ne']; ring
    rw [h0, hk_arg, Real.cos_add_pi]
    ring
  have hden_ne : (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) ≠ 0 := mul_ne_zero hk_pos.ne' hsin_pos.ne'
  rw [eq_div_iff hden_ne]
  have hmul : (k : ℝ)⁻¹ * (∑ j : Fin k, Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ))) *
      ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) =
      (1 / 2 : ℝ) * (2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
        (∑ j : Fin k, Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ)))) := by
    calc (k : ℝ)⁻¹ * (∑ j : Fin k, Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ))) *
          ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))))
        = ((k : ℝ)⁻¹ * (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))) *
            (∑ j : Fin k, Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ)))) := by ring
      _ = (1 / 2 : ℝ) * (2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
            (∑ j : Fin k, Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ)))) := by
          rw [inv_mul_cancel₀ hk_pos.ne']; ring
  rw [hmul, htele]; ring

private lemma P_k_le_inv_sin {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    P_k k v ≤ (1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  let nZ : ℤ := ⌊v / Real.pi⌋
  let v₀ : ℝ := v + ((-nZ : ℤ) : ℝ) * Real.pi
  have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) Real.pi := by
    dsimp [v₀, nZ]
    push_cast
    constructor
    · have h1 := Int.floor_le (v / Real.pi)
      rw [le_div_iff₀ Real.pi_pos] at h1
      linarith
    · have h2 := Int.lt_floor_add_one (v / Real.pi)
      rw [div_lt_iff₀ Real.pi_pos] at h2
      linarith
  have hper : P_k k v = P_k k v₀ := (P_k_add_int_mul_pi hk v (-nZ)).symm
  rw [hper, P_k_eq_cos_div hk hv₀]
  calc Real.cos ((v₀ - Real.pi / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))))
      ≤ 1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) :=
        div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)
    _ = (1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))))⁻¹ := by
        field_simp [hk_pos.ne', hsin_pos.ne']

private lemma P_k_zero {k : ℕ} (hk : 1 ≤ k) :
    P_k k 0 = (1 / (k : ℝ)) * Real.cot (Real.pi / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [P_k_eq_cos_div hk ⟨le_rfl, Real.pi_pos.le⟩]
  have harg : ((0 : ℝ) - Real.pi / 2) / (k : ℝ) = -(Real.pi / (2 * (k : ℝ))) := by
    field_simp [hk_pos.ne']; ring
  rw [harg, Real.cos_neg, Real.cot_eq_cos_div_sin]
  field_simp [hk_pos.ne']

private lemma hasSum_int_pair {g : ℤ → ℂ} {S : ℂ} (hS : HasSum g S) :
    HasSum (fun q : ℕ => g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))) (S - g 0) := by
  have hsumm : Summable g := hS.summable
  have hpos : Summable (fun q : ℕ => g ((q + 1 : ℕ) : ℤ)) :=
    hsumm.comp_injective fun a b h => by omega
  have hneg : Summable (fun q : ℕ => g (-((q + 1 : ℕ) : ℤ))) :=
    hsumm.comp_injective fun a b h => by omega
  have hpair_summ : Summable (fun q : ℕ => g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))) :=
    hpos.add hneg
  have hpart : ∀ N : ℕ, (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) =
      g 0 + ∑ q ∈ Finset.range N, (g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))) := by
    intro N
    induction N with
    | zero => simp
    | succ r ih =>
      have hset : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          insert ((r + 1 : ℕ) : ℤ) (insert (-((r + 1 : ℕ) : ℤ)) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : ((r + 1 : ℕ) : ℤ) ∉ insert (-((r + 1 : ℕ) : ℤ)) (Finset.Icc (-(r : ℤ)) (r : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : -((r + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
      ring
  have htend_Icc : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun m : ℤ => m.natAbs), fun N hN m hm => ?_⟩
    rw [Finset.mem_Icc]
    have hle : m.natAbs ≤ N := le_trans (Finset.le_sup hm) hN
    omega
  have hlim1 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m) atTop (𝓝 S) :=
    hS.comp htend_Icc
  have hlim2 : Tendsto (fun N : ℕ => g 0 + ∑ q ∈ Finset.range N,
      (g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ)))) atTop
      (𝓝 (g 0 + ∑' q : ℕ, (g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))))) :=
    tendsto_const_nhds.add hpair_summ.hasSum.tendsto_sum_nat
  have heq_lim : S = g 0 + ∑' q : ℕ, (g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))) :=
    tendsto_nhds_unique hlim1 (by simpa only [← hpart] using hlim2)
  have htsum_eq : ∑' q : ℕ, (g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))) = S - g 0 := by
    rw [heq_lim]; ring
  rw [← htsum_eq]
  exact hpair_summ.hasSum

/-- Uniformly convergent Fourier cosine series of `P_k(v) - 2/π` for `k ≥ 2`. -/
private lemma P_k_sub_two_div_pi_hasSum {k : ℕ} (hk : 2 ≤ k) (v : ℝ) :
    HasSum (fun q : ℕ =>
      -(4 / (Real.pi * (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) *
        Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v))
      (P_k k v - 2 / Real.pi) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hPk_cont : Continuous (P_k k) := by
    unfold P_k
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => Continuous.abs (by fun_prop))
  have hper : Function.Periodic (fun x : ℝ => (P_k k x : ℂ)) Real.pi := fun x => by
    simp [P_k_add_pi hk1]
  let f : C(AddCircle Real.pi, ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hPk_cont)⟩
  have hf_coe : ∀ x : ℝ, f (x : AddCircle Real.pi) = (P_k k x : ℂ) := fun x => hper.lift_coe x
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith [Real.pi_pos]
  -- Exact computation of every Fourier coefficient `fourierCoeff f m`
  have hcoeff : ∀ m : ℤ, fourierCoeff f m =
      ((2 / (Real.pi * (1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2)) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral f m 0, zero_add]
    have h_int_congr : (∫ x in (0 : ℝ)..Real.pi, @fourier Real.pi (-m) (x : AddCircle Real.pi) • f x) =
        ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..Real.pi,
          ((Real.cos ((x - Real.pi / 2) / (k : ℝ)) : ℂ) *
            Complex.exp (((-2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      rw [hf_coe x, P_k_eq_cos_div hk1 hx, fourier_coe_apply]
      have harg : 2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (Real.pi : ℂ) =
          (((-2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        push_cast; field_simp [hpi_ne]
      rw [harg, smul_eq_mul]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv]
      ring
    -- Evaluate ∫₀^π cos((x - π/2)/k) * exp(-2 m x I) dx via two exponential antiderivatives
    have hdenom_ne : ∀ s : ℝ, (s = 1 ∨ s = -1) → ((s / (k : ℝ) - 2 * (m : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro s hs h0
      have hre := (mul_eq_zero.mp h0).resolve_right Complex.I_ne_zero
      have hr : s / (k : ℝ) - 2 * (m : ℝ) = 0 := Complex.ofReal_eq_zero.mp hre
      have hm_eq : s = 2 * (k : ℝ) * (m : ℝ) := by
        have := (sub_eq_zero.mp hr)
        rw [div_eq_iff hk_pos.ne'] at this
        linarith
      rcases hs with rfl | rfl
      · have h1 : (1 : ℤ) = 2 * (k : ℤ) * m := by exact_mod_cast hm_eq
        have h2 : (2 : ℤ) ∣ 1 := ⟨(k : ℤ) * m, by linarith⟩
        norm_num at h2
      · have h1 : (-1 : ℤ) = 2 * (k : ℤ) * m := by exact_mod_cast hm_eq
        have h2 : (2 : ℤ) ∣ (-1 : ℤ) := ⟨(k : ℤ) * m, by linarith⟩
        norm_num at h2
    have hexp_int : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        (∫ x in (0 : ℝ)..Real.pi,
          Complex.exp (((s * (x - Real.pi / 2) / (k : ℝ) - 2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
        (2 * Complex.I * (Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ) * (k : ℂ)) /
          (Complex.I * ((1 - s * 2 * (k : ℝ) * (m : ℝ) : ℝ) : ℂ)) := by
      intro s hs
      set α : ℝ := s / (k : ℝ) - 2 * (m : ℝ)
      set β : ℝ := -s * Real.pi / (2 * (k : ℝ))
      have hα_ne : (α : ℂ) * Complex.I ≠ 0 := hdenom_ne s hs
      have hαR_ne : α ≠ 0 := fun h => hα_ne (by simp [h])
      let F : ℝ → ℂ := fun x =>
        ((α : ℂ) * Complex.I)⁻¹ * Complex.exp ((((α * x + β : ℝ) : ℂ) * Complex.I))
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt F (Complex.exp (((s * (x - Real.pi / 2) / (k : ℝ) - 2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => (((α * t + β : ℝ) : ℂ) * Complex.I)) ((α : ℂ) * Complex.I) x := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have h2 := ((h1.const_mul (α : ℂ)).add_const (β : ℂ)).mul_const Complex.I
          have hfn : (fun t : ℝ => ((α : ℂ) * (t : ℂ) + (β : ℂ)) * Complex.I) =
              (fun t : ℝ => (((α * t + β : ℝ) : ℂ) * Complex.I)) := funext fun t => by push_cast; ring
          rw [hfn] at h2
          exact h2.congr_deriv (by ring)
        have hcomp := ((Complex.hasDerivAt_exp _).comp x hlin).const_mul ((α : ℂ) * Complex.I)⁻¹
        have hfn : (fun y : ℝ => ((α : ℂ) * Complex.I)⁻¹ *
            (Complex.exp ∘ fun t : ℝ => (((α * t + β : ℝ) : ℂ) * Complex.I)) y) = F :=
          funext fun _ => rfl
        rw [hfn] at hcomp
        refine hcomp.congr_deriv ?_
        have harg_x : (((α * x + β : ℝ) : ℂ) * Complex.I) =
            (((s * (x - Real.pi / 2) / (k : ℝ) - 2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
          congr 2; dsimp [α, β]; field_simp [hk_pos.ne']; ring
        rw [harg_x, mul_left_comm, inv_mul_cancel₀ hα_ne, mul_one]
      have hcont : Continuous (fun x : ℝ =>
          Complex.exp (((s * (x - Real.pi / 2) / (k : ℝ) - 2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
      dsimp [F]
      rw [← mul_sub]
      have hπ_arg : Complex.exp ((((α * Real.pi + β : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((s * Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        have h1 : ((((α * Real.pi + β : ℝ) : ℂ) * Complex.I)) =
            (((s * Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [α, β]; push_cast; field_simp [hk_pos.ne']; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have h0_arg : Complex.exp ((((α * 0 + β : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((-(s * Real.pi / (2 * (k : ℝ))) : ℝ) : ℂ) * Complex.I) := by
        congr 2; dsimp [β]; ring
      rw [hπ_arg, h0_arg]
      have hdiff_sin : Complex.exp (((s * Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(s * Real.pi / (2 * (k : ℝ))) : ℝ) : ℂ) * Complex.I) =
          2 * Complex.I * ((s : ℂ) * (Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ)) := by
        rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
        have hcs : Real.cos (-(s * Real.pi / (2 * (k : ℝ)))) = Real.cos (s * Real.pi / (2 * (k : ℝ))) :=
          Real.cos_neg _
        have hsn : Real.sin (-(s * Real.pi / (2 * (k : ℝ)))) = -Real.sin (s * Real.pi / (2 * (k : ℝ))) :=
          Real.sin_neg _
        have hs_sin : Real.sin (s * Real.pi / (2 * (k : ℝ))) = s * Real.sin (Real.pi / (2 * (k : ℝ))) := by
          rcases hs with rfl | rfl <;> simp [neg_div, Real.sin_neg]
        rw [hcs, hsn, hs_sin]; push_cast; ring
      rw [hdiff_sin]
      have hα_s : (α : ℂ) = (s : ℂ) * ((1 - s * 2 * (k : ℝ) * (m : ℝ) : ℝ) : ℂ) / (k : ℂ) := by
        have h1 : α = s * (1 - s * 2 * (k : ℝ) * (m : ℝ)) / (k : ℝ) := by
          dsimp [α]; field_simp [hk_pos.ne']; rcases hs with rfl | rfl <;> ring
        exact_mod_cast h1
      have hs_ne : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hden2 : ((1 - s * 2 * (k : ℝ) * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
        intro h0; rw [h0, mul_zero, zero_div] at hα_s; exact hα_ne (by rw [hα_s, zero_mul])
      have hkC_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hα_s]
      field_simp [hs_ne, hden2, hkC_ne, Complex.I_ne_zero]
    have hcos_split : (∫ x in (0 : ℝ)..Real.pi,
          ((Real.cos ((x - Real.pi / 2) / (k : ℝ)) : ℂ) *
            Complex.exp (((-2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))) =
        (1 / 2 : ℂ) *
          ((∫ x in (0 : ℝ)..Real.pi,
            Complex.exp (((1 * (x - Real.pi / 2) / (k : ℝ) - 2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)) +
           (∫ x in (0 : ℝ)..Real.pi,
            Complex.exp ((((-1 : ℝ) * (x - Real.pi / 2) / (k : ℝ) - 2 * (m : ℝ) * x : ℝ) : ℂ) * Complex.I))) := by
      rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hcos_e : (Real.cos ((x - Real.pi / 2) / (k : ℝ)) : ℂ) =
          (1 / 2 : ℂ) * (Complex.exp ((((x - Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-((x - Real.pi / 2) / (k : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hcos_e, mul_assoc, add_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; congr 1 <;> (congr 1; push_cast; ring)
    rw [h_int_congr, hcos_split, hexp_int 1 (Or.inl rfl), hexp_int (-1) (Or.inr rfl)]
    have hne1 : ((1 - 1 * 2 * (k : ℝ) * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hr : 1 - 1 * 2 * (k : ℝ) * (m : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0
      have h1 : (1 : ℤ) = 2 * (k : ℤ) * m := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ) * (m : ℝ))
      have h2 : (2 : ℤ) ∣ 1 := ⟨(k : ℤ) * m, by linarith⟩
      norm_num at h2
    have hne2 : ((1 - (-1 : ℝ) * 2 * (k : ℝ) * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hr : 1 - (-1 : ℝ) * 2 * (k : ℝ) * (m : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0
      have h1 : (-1 : ℤ) = 2 * (k : ℤ) * m := by exact_mod_cast (by linarith : (-1 : ℝ) = 2 * (k : ℝ) * (m : ℝ))
      have h2 : (2 : ℤ) ∣ (-1 : ℤ) := ⟨(k : ℤ) * m, by linarith⟩
      norm_num at h2
    have hne_prod : ((1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hfac : ((1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 : ℝ) : ℂ) =
          ((1 - 1 * 2 * (k : ℝ) * (m : ℝ) : ℝ) : ℂ) * ((1 - (-1 : ℝ) * 2 * (k : ℝ) * (m : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hfac]; exact mul_ne_zero hne1 hne2
    have hsinC : (Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.real_smul]
    set S_c : ℂ := (Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ)
    have hS_ne : S_c ≠ 0 := hsinC
    push_cast at hne1 hne2 hne_prod ⊢
    have hne1' : (1 : ℂ) - (k : ℂ) * (m : ℂ) * 2 ≠ 0 := by convert hne1 using 1; ring
    have hne2' : (1 : ℂ) + (k : ℂ) * (m : ℂ) * 2 ≠ 0 := by convert hne2 using 1; ring
    have hne_prod' : (1 : ℂ) - (k : ℂ) ^ 2 * (m : ℂ) ^ 2 * 4 ≠ 0 := by convert hne_prod using 1; ring
    field_simp [hpiC, hkC, hS_ne, Complex.I_ne_zero, hne1, hne2, hne_prod, hne1', hne2', hne_prod']
    have ha : (1 : ℂ) - (k : ℂ) * 2 * (m : ℂ) ≠ 0 := by convert hne1 using 1; ring
    have hb : (1 : ℂ) - -((k : ℂ) * 2 * (m : ℂ)) ≠ 0 := by convert hne2 using 1; ring
    have hfac2 : (1 : ℂ) - (k : ℂ) ^ 2 * (m : ℂ) ^ 2 * 4 =
        (1 - (k : ℂ) * 2 * (m : ℂ)) * (1 - -((k : ℂ) * 2 * (m : ℂ))) := by ring
    rw [hfac2, add_mul, one_div, one_div, ← mul_assoc, inv_mul_cancel₀ ha, one_mul,
      mul_comm (1 - (k : ℂ) * 2 * (m : ℂ)), ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    ring
  -- Summability of Fourier coefficients
  have hsumm : Summable (fourierCoeff f) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun q : ℕ => fourierCoeff f (q : ℤ)) := by
      rw [← summable_nat_add_iff 1]
      have hdom : Summable (fun q : ℕ => (2 / Real.pi) * (((q + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
          (fun a b h => by omega)).mul_left _
      refine Summable.of_norm_bounded hdom fun q => ?_
      rw [hcoeff ((q + 1 : ℕ) : ℤ), Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul, abs_of_pos Real.pi_pos]
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden_ge : ((q + 1 : ℕ) : ℝ) ^ 2 ≤ |1 - 4 * (k : ℝ) ^ 2 * (((q + 1 : ℕ) : ℤ) : ℝ) ^ 2| := by
        have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hq1sq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hlt : 1 - 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 < 0 := by nlinarith
        rw [Int.cast_natCast, abs_of_neg hlt]
        nlinarith
      have hden_pos : 0 < Real.pi * (((q + 1 : ℕ) : ℝ) ^ 2) := by positivity
      calc 2 / (Real.pi * |1 - 4 * (k : ℝ) ^ 2 * (((q + 1 : ℕ) : ℤ) : ℝ) ^ 2|)
          ≤ 2 / (Real.pi * ((q + 1 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos (mul_le_mul_of_nonneg_left hden_ge Real.pi_pos.le)
        _ = (2 / Real.pi) * (((q + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    refine ⟨hnat, ?_⟩
    have heven : ∀ q : ℕ, fourierCoeff f (-(q : ℤ)) = fourierCoeff f (q : ℤ) := by
      intro q; rw [hcoeff, hcoeff]; push_cast; ring_nf
    simpa [heven] using hnat
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm (v : AddCircle Real.pi)
  rw [hf_coe v] at hpt
  have hpair := hasSum_int_pair hpt
  have hre := Complex.reCLM.hasSum hpair
  have h0_eq : ((P_k k v : ℂ) - fourierCoeff f 0 • @fourier Real.pi 0 (v : AddCircle Real.pi)).re =
      P_k k v - 2 / Real.pi := by
    rw [hcoeff 0, fourier_zero, smul_eq_mul, mul_one]
    simp
  rw [Complex.reCLM_apply, h0_eq] at hre
  convert hre using 1
  ext q
  simp only [Complex.reCLM_apply, Complex.add_re, smul_eq_mul,
    hcoeff, fourier_coe_apply]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ha1 : 2 * Real.pi * Complex.I * (((q + 1 : ℕ) : ℤ) : ℂ) * (v : ℂ) / (Real.pi : ℂ) =
      (((2 * ((q + 1 : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I) := by
    push_cast; field_simp [hpiC]
  have ha2 : 2 * Real.pi * Complex.I * ((-((q + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (v : ℂ) / (Real.pi : ℂ) =
      (((-(2 * ((q + 1 : ℕ) : ℝ) * v) : ℝ) : ℂ) * Complex.I) := by
    push_cast; field_simp [hpiC]
  rw [ha1, ha2, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [Int.cast_neg, Int.cast_natCast]
  have hden_ne : 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hq1sq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hden_ne' : 1 - 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
    intro h0; exact hden_ne (by linarith)
  field_simp [Real.pi_pos.ne', hden_ne, hden_ne']
  ring

private lemma beta_k_hasSum {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun q : ℕ => 4 / (Real.pi * (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
      (2 / Real.pi - (1 / (k : ℝ)) * Real.cot (Real.pi / (2 * (k : ℝ)))) := by
  have h0 := (P_k_sub_two_div_pi_hasSum hk 0).neg
  rw [P_k_zero (by omega)] at h0
  have hfn : (fun q : ℕ => -(-(4 / (Real.pi * (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) *
      Real.cos (2 * ((q + 1 : ℕ) : ℝ) * 0))) =
      (fun q : ℕ => 4 / (Real.pi * (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) :=
    funext fun q => by simp
  have hs : -((1 / (k : ℝ)) * Real.cot (Real.pi / (2 * (k : ℝ))) - 2 / Real.pi) =
      2 / Real.pi - (1 / (k : ℝ)) * Real.cot (Real.pi / (2 * (k : ℝ))) := by ring
  rwa [hfn, hs] at h0

/-- 20-line Annulus Cauchy Theorem: circular integral of a holomorphic function on an open annulus
is independent of the radius `s`. -/
private lemma annulus_cauchy_invariance {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr12 : r₁ < r₂)
    (H H' : ℂ → ℂ)
    (hH : ∀ w : ℂ, r₁ < ‖w‖ → ‖w‖ < r₂ → HasDerivAt H (H' w) w)
    (hH'_cont : ContinuousOn H' {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    {s₁ s₂ : ℝ} (hs₁ : r₁ < s₁) (hs12 : s₁ ≤ s₂) (hs₂ : s₂ < r₂) :
    (∫ t in (-Real.pi)..Real.pi, H ((s₁ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
    (∫ t in (-Real.pi)..Real.pi, H ((s₂ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) := by
  by_cases hseq : s₁ = s₂
  · rw [hseq]
  have hslt : s₁ < s₂ := lt_of_le_of_ne hs12 hseq
  let I : ℝ → ℂ := fun s => ∫ t in (-Real.pi)..Real.pi, H ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
  have hH_cont : ContinuousOn H {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun w hw =>
    (hH w hw.1 hw.2).continuousAt.continuousWithinAt
  have hI_deriv : ∀ s ∈ Set.Icc s₁ s₂, HasDerivAt I 0 s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    set a := (r₁ + s₁) / 2
    set b := (s₂ + r₂) / 2
    have ha1 : r₁ < a := by dsimp [a]; linarith
    have ha2 : a < s₁ := by dsimp [a]; linarith
    have hb1 : s₂ < b := by dsimp [b]; linarith
    have hb2 : b < r₂ := by dsimp [b]; linarith
    let K : Set ℂ := {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}
    have hK_sub : K ⊆ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun w hw =>
      ⟨lt_of_lt_of_le ha1 hw.1, lt_of_le_of_lt hw.2 hb2⟩
    have hK_comp : IsCompact K := by
      have hsub : K ⊆ Metric.closedBall (0 : ℂ) b := fun w hw => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
      have hclosed : IsClosed K :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset hclosed hsub
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
    let F : ℝ → ℝ → ℂ := fun x t => H ((x : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    let F' : ℝ → ℝ → ℂ := fun x t =>
      H' ((x : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) * Complex.exp ((t : ℂ) * Complex.I)
    have hmem_Ioo : Set.Ioo a b ∈ 𝓝 s := Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
    have hF_cont_x : ∀ x ∈ Set.Ioo a b, Continuous (F x) := by
      intro x hx
      refine hH_cont.comp_continuous (by fun_prop) fun t => ?_
      have hx_pos : 0 < x := by linarith [hx.1]
      change r₁ < ‖(x : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ∧ ‖(x : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < r₂
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
      filter_upwards [hmem_Ioo] with x hx
      exact (hF_cont_x x hx).aestronglyMeasurable
    have hF_int : IntervalIntegrable (F s) volume (-Real.pi) Real.pi :=
      (hF_cont_x s ⟨by linarith [hs.1], by linarith [hs.2]⟩).intervalIntegrable _ _
    have hF'_cont_s : Continuous (F' s) := by
      refine (hH'_cont.comp_continuous (by fun_prop) fun t => ?_).mul (by fun_prop)
      change r₁ < ‖(s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ∧ ‖(s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < r₂
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
      hF'_cont_s.aestronglyMeasurable
    have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-Real.pi) Real.pi → ∀ x ∈ Set.Ioo a b, ‖F' x t‖ ≤ M := by
      refine Filter.Eventually.of_forall fun t _ x hx => ?_
      have hx_pos : 0 < x := by linarith [hx.1]
      have hwK : (x : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ K := by
        change a ≤ ‖(x : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ∧ ‖(x : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ b
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hx.1.le, hx.2.le⟩
      dsimp [F']
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hM _ hwK
    have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-Real.pi) Real.pi → ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun y => F y t) (F' x t) x := by
      refine Filter.Eventually.of_forall fun t _ x hx => ?_
      have hx_pos : 0 < x := by linarith [hx.1]
      have hw_norm : ‖(x : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hH_d := hH ((x : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        (by rw [hw_norm]; linarith [hx.1]) (by rw [hw_norm]; linarith [hx.2])
      have harg_d : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (Complex.exp ((t : ℂ) * Complex.I))
      exact (hH_d.scomp x harg_d).congr_deriv (by dsimp [F']; ring)
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hmem_Ioo hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    -- Show ∫_{-π}^π F' s t dt = 0 via exact antiderivative G(t) = (s * I)⁻¹ * H(s * exp(t * I))!
    have hzero : ∫ t in (-Real.pi)..Real.pi, F' s t = 0 := by
      let G : ℝ → ℂ := fun t => ((s : ℂ) * Complex.I)⁻¹ * H ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      have hG : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt G (F' s t) t := by
        intro t _
        have hw_norm : ‖(s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = s := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hH_d := hH ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          (by rw [hw_norm]; linarith [hs.1]) (by rw [hw_norm]; linarith [hs.2])
        have harg_d : HasDerivAt (fun u : ℝ => (s : ℂ) * Complex.exp ((u : ℂ) * Complex.I))
            ((s : ℂ) * Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
          have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
          have h2 := ((Complex.hasDerivAt_exp _).comp t h1).const_mul (s : ℂ)
          exact h2.congr_deriv (by ring)
        have hcomp := (hH_d.scomp t harg_d).const_mul ((s : ℂ) * Complex.I)⁻¹
        refine hcomp.congr_deriv ?_
        dsimp [F']
        field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne', Complex.I_ne_zero]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hF'_cont_s.intervalIntegrable _ _)]
      dsimp [G]
      have hexp_eq : Complex.exp ((Real.pi : ℂ) * Complex.I) = Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
          Real.sin_pi, neg_zero]
      rw [hexp_eq, sub_self]
    rw [hzero] at hleib
    exact hleib
  -- Both real and imaginary parts of `I` have derivative 0 on `[s₁, s₂]`, hence `I s₁ = I s₂`
  have hre_d : ∀ s ∈ Set.Icc s₁ s₂, HasDerivAt (fun x => (I x).re) 0 s := fun s hs => by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 := (Complex.continuous_re.continuousAt.tendsto).comp (hI_deriv s hs).tendsto_slope_zero
    simpa [Function.comp_def, Complex.real_smul, Complex.mul_re, Complex.sub_re] using h1
  have him_d : ∀ s ∈ Set.Icc s₁ s₂, HasDerivAt (fun x => (I x).im) 0 s := fun s hs => by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 := (Complex.continuous_im.continuousAt.tendsto).comp (hI_deriv s hs).tendsto_slope_zero
    simpa [Function.comp_def, Complex.real_smul, Complex.mul_im, Complex.sub_im] using h1
  obtain ⟨c₁, _, hc₁⟩ := exists_hasDerivAt_eq_slope (fun x => (I x).re) (fun _ => 0) hslt
    (fun s hs => (hre_d s hs).continuousAt.continuousWithinAt) (fun s hs => hre_d s (Set.Ioo_subset_Icc_self hs))
  obtain ⟨c₂, _, hc₂⟩ := exists_hasDerivAt_eq_slope (fun x => (I x).im) (fun _ => 0) hslt
    (fun s hs => (him_d s hs).continuousAt.continuousWithinAt) (fun s hs => him_d s (Set.Ioo_subset_Icc_self hs))
  have hne : s₂ - s₁ ≠ 0 := (sub_pos.mpr hslt).ne'
  have hre_eq : (I s₁).re = (I s₂).re := by
    have := (div_eq_zero_iff.mp hc₁.symm).resolve_right hne; linarith
  have him_eq : (I s₁).im = (I s₂).im := by
    have := (div_eq_zero_iff.mp hc₂.symm).resolve_right hne; linarith
  exact Complex.ext hre_eq him_eq

/-- Disk bounds (`eq:derivative-disk`) for `A(u) = m⁻¹ ∑ (1 - ξ_j u)⁻¹` and `B(u) = ∏ (1 - ξ_j u)`. -/
private lemma A_disk_bounds {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) {R : ℝ} (hR : 0 < R)
    (hξR : ∀ j : Fin m, ‖ξ j‖ ≤ R) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℂ} (hu : ‖u‖ ≤ p / R) :
    (∀ j : Fin m, 1 - ξ j * u ∈ Complex.slitPlane ∧ 1 - p ≤ ‖1 - ξ j * u‖ ∧ ‖1 - ξ j * u‖ ≤ 1 + p) ∧
    ((1 - p) ^ m ≤ ‖∏ j : Fin m, (1 - ξ j * u)‖ ∧ ‖∏ j : Fin m, (1 - ξ j * u)‖ ≤ (1 + p) ^ m) ∧
    (0 < ((m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹).re ∧
      (1 + p)⁻¹ ≤ ‖(m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹‖ ∧
      ‖(m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹‖ ≤ (1 - p)⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j : Fin m, ‖ξ j * u‖ ≤ p := fun j => by
    rw [norm_mul]
    calc ‖ξ j‖ * ‖u‖ ≤ R * (p / R) := mul_le_mul (hξR j) hu (norm_nonneg _) hR.le
      _ = p := mul_div_cancel₀ p hR.ne'
  have h1 : ∀ j : Fin m, 1 - ξ j * u ∈ Complex.slitPlane ∧ 1 - p ≤ ‖1 - ξ j * u‖ ∧ ‖1 - ξ j * u‖ ≤ 1 + p := by
    intro j
    have hv := hterm j
    have hre : 0 < (1 - ξ j * u).re := by
      have habs : (ξ j * u).re ≤ p := le_trans (le_abs_self _) (le_trans (Complex.abs_re_le_norm _) hv)
      simp only [Complex.sub_re, Complex.one_re]; linarith
    refine ⟨Or.inl hre, ?_, ?_⟩
    · have := norm_sub_norm_le (1 : ℂ) (ξ j * u)
      simp only [norm_one] at this; linarith
    · calc ‖1 - ξ j * u‖ ≤ ‖(1 : ℂ)‖ + ‖ξ j * u‖ := norm_sub_le _ _
        _ ≤ 1 + p := by simp only [norm_one]; linarith
  have hB : (1 - p) ^ m ≤ ‖∏ j : Fin m, (1 - ξ j * u)‖ ∧ ‖∏ j : Fin m, (1 - ξ j * u)‖ ≤ (1 + p) ^ m := by
    rw [norm_prod]
    constructor
    · calc (1 - p) ^ m = ∏ _j : Fin m, (1 - p) := by simp
        _ ≤ ∏ j : Fin m, ‖1 - ξ j * u‖ := Finset.prod_le_prod (fun _ _ => by linarith) fun j _ => (h1 j).2.1
    · calc ∏ j : Fin m, ‖1 - ξ j * u‖ ≤ ∏ _j : Fin m, (1 + p) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => (h1 j).2.2
        _ = (1 + p) ^ m := by simp
  -- Disk containment for `(1 - v)⁻¹`: `‖(1 - v)⁻¹ - (1 - p²)⁻¹‖ ≤ p / (1 - p²)`
  have h1mp2 : 0 < 1 - p ^ 2 := by nlinarith
  have hdisk_j : ∀ j : Fin m, ‖(1 - ξ j * u)⁻¹ - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ p / (1 - p ^ 2) := by
    intro j
    set v : ℂ := ξ j * u
    have hv : ‖v‖ ≤ p := hterm j
    have h1mv_ne : 1 - v ≠ 0 := Complex.slitPlane_ne_zero (h1 j).1
    have h1mp2_C : (((1 - p ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mp2.ne'
    have hdiff_eq : (1 - v)⁻¹ - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ) =
        (v - ((p ^ 2 : ℝ) : ℂ)) / ((1 - v) * ((1 - p ^ 2 : ℝ) : ℂ)) := by
      push_cast at h1mp2_C ⊢; field_simp [h1mv_ne, h1mp2_C]; ring
    rw [hdiff_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mp2.le]
    have hsq_ineq : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ (p * ‖1 - v‖) ^ 2 := by
      have hn1 : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 = (v.re - p ^ 2) ^ 2 + v.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hn2 : ‖1 - v‖ ^ 2 = (1 - v.re) ^ 2 + v.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hnv : v.re ^ 2 + v.im ^ 2 ≤ p ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg v) hv 2
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        linarith
      rw [mul_pow, hn1, hn2]
      nlinarith
    have hlin_ineq : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ≤ p * ‖1 - v‖ := by
      nlinarith [norm_nonneg (v - ((p ^ 2 : ℝ) : ℂ)), mul_nonneg hp0.le (norm_nonneg (1 - v))]
    rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h1mv_ne) h1mp2) h1mp2]
    nlinarith [h1mp2]
  have hA_disk : ‖((m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹) - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ p / (1 - p ^ 2) := by
    have havg : ((m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹) - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ) =
        (m : ℂ)⁻¹ * ∑ j : Fin m, ((1 - ξ j * u)⁻¹ - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ)) := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hmC, one_mul]
    rw [havg, norm_mul, norm_inv, Complex.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, ((1 - ξ j * u)⁻¹ - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ))‖
        ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖(1 - ξ j * u)⁻¹ - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (p / (1 - p ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdisk_j j) (by positivity)
      _ = p / (1 - p ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  set A := (m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹
  have hA_re_ge : (1 + p)⁻¹ ≤ A.re := by
    have h1 : (1 - p ^ 2)⁻¹ - A.re ≤ p / (1 - p ^ 2) := by
      have hre := le_trans (le_abs_self _) (le_trans (Complex.abs_re_le_norm _) hA_disk)
      have hsub : (A - (((1 - p ^ 2)⁻¹ : ℝ) : ℂ)).re = A.re - (1 - p ^ 2)⁻¹ := by
        rw [Complex.sub_re, Complex.ofReal_re]
      have hre' := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hA_disk)).1
      rw [hsub] at hre'
      linarith
    have hid : (1 - p ^ 2)⁻¹ - p / (1 - p ^ 2) = (1 + p)⁻¹ := by
      have hne1 : 1 + p ≠ 0 := by linarith
      have hne2 : 1 - p ≠ 0 := by linarith
      field_simp [h1mp2.ne', hne1, hne2]; ring
    linarith
  have hA_norm_ge : (1 + p)⁻¹ ≤ ‖A‖ := le_trans hA_re_ge (le_trans (le_abs_self _) (Complex.abs_re_le_norm A))
  have hA_norm_le : ‖A‖ ≤ (1 - p)⁻¹ := by
    have htri := norm_sub_norm_le A (((1 - p ^ 2)⁻¹ : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr h1mp2).le] at htri
    have hid : (1 - p ^ 2)⁻¹ + p / (1 - p ^ 2) = (1 - p)⁻¹ := by
      have hne1 : 1 - p ≠ 0 := by linarith
      field_simp [h1mp2.ne', hne1]; ring
    linarith
  exact ⟨h1, hB, lt_of_lt_of_le (by positivity) hA_re_ge, hA_norm_ge, hA_norm_le⟩

set_option maxHeartbeats 1200000 in
/-- Exterior Fourier mode decay bound (`eq:angular-exterior-mode`) via `annulus_cauchy_invariance`. -/
private lemma outer_mode_bound {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {Gk : ℂ[X]} (hGk : Gk.Monic) (hdGk : Gk.natDegree = m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = Gk.roots)
    {R : ℝ} (hR : 0 < R) (hξR : ∀ j : Fin m, ‖ξ j‖ ≤ R)
    {r : ℝ} (hr : 2 * R ≤ r) {q : ℕ} (hq : 1 ≤ q) :
    |∫ t in (-Real.pi)..Real.pi,
      r * ‖Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ *
      Real.cos (2 * (q : ℝ) * (-(Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg +
        (k : ℝ) * (Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
          Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg))| ≤
      8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ ((k + m) * q) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := by linarith
  let n : ℕ := k + m
  let A : ℂ → ℂ := fun u => (m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹
  let A_conj : ℂ → ℂ := fun u => (m : ℂ)⁻¹ * ∑ j : Fin m, (1 - star (ξ j) * u)⁻¹
  let L_B : ℂ → ℂ := fun u => ∑ j : Fin m, Complex.log (1 - ξ j * u)
  let L_B_conj : ℂ → ℂ := fun u => ∑ j : Fin m, Complex.log (1 - star (ξ j) * u)
  let c1 : ℂ := ((k : ℝ) * (q : ℝ) + 1 / 2 : ℝ)
  let c2 : ℂ := (-(k : ℝ) * (q : ℝ) + 1 / 2 : ℝ)
  let H : ℂ → ℂ := fun w =>
    (w ^ (2 * n * q))⁻¹ *
      Complex.exp (c1 * Complex.log (A ((r : ℂ)⁻¹ * w⁻¹)) - (q : ℂ) * L_B ((r : ℂ)⁻¹ * w⁻¹) +
        c2 * Complex.log (A_conj ((r : ℂ)⁻¹ * w)) + (q : ℂ) * L_B_conj ((r : ℂ)⁻¹ * w))
  -- Factorization of Gk and V on |z| = r ≥ 2R
  have hcard : Gk.roots.card = Gk.natDegree := by
    rw [← hξ, Multiset.coe_card, List.length_ofFn, hdGk]
  have hGk_prod : ∀ z : ℂ, Gk.eval z = ∏ j : Fin m, (z - ξ j) := by
    intro z
    have hprod_ms : (Gk.roots.map fun a => X - C a).prod = Gk :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGk hcard
    have hP_eq : Gk = ∏ j : Fin m, (X - C (ξ j)) := by
      rw [← hprod_ms, ← hξ]
      have hmap : ((List.ofFn ξ : Multiset ℂ).map (fun a => X - C a)).prod =
          (List.ofFn (fun j : Fin m => X - C (ξ j))).prod := by
        rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]; rfl
      rw [hmap, List.prod_ofFn]
    conv_lhs => rw [hP_eq]
    simp [Polynomial.eval_prod]
  -- Match the real integrand with `(m * H (exp (t * I))).re` on |w| = 1!
  have hmatch : ∀ t : ℝ,
      r * ‖Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ *
      Real.cos (2 * (q : ℝ) * (-(Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg +
        (k : ℝ) * (Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
          Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg)) =
      ((m : ℂ) * H (Complex.exp ((t : ℂ) * Complex.I))).re := by
    intro t
    set w : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    set z : ℂ := (r : ℂ) * w
    set u : ℂ := (r : ℂ)⁻¹ * w⁻¹
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') hw_ne
    have hu_norm : ‖u‖ ≤ (1 / 2 : ℝ) / R := by
      dsimp [u]
      rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw_norm, inv_one, mul_one]
      rw [inv_eq_one_div, div_le_div_iff₀ hr_pos hR]
      linarith
    have hbd := A_disk_bounds hm1 ξ hR hξR (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hu_norm
    have hGk_ne : Gk.eval z ≠ 0 := by
      rw [hGk_prod z]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      intro h0
      have h1 : ‖z‖ = ‖ξ j‖ := by rw [sub_eq_zero.mp h0]
      have h2 : ‖z‖ = r := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw_norm, mul_one]
      linarith [hξR j]
    have hGk_fac : Gk.eval z = z ^ m * Complex.exp (L_B u) := by
      rw [hGk_prod z]; dsimp [L_B]; rw [Complex.exp_sum]
      have hzm : z ^ m = ∏ _j : Fin m, z := by simp
      rw [hzm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hbd.1 j).1)]
      have hzu : z * u = 1 := by
        dsimp [z, u]; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', hw_ne]
      calc z - ξ j = z - ξ j * (z * u) := by rw [hzu, mul_one]
        _ = z * (1 - ξ j * u) := by ring
    have hV_fac : Gk.derivative.eval z / Gk.eval z = ((m : ℂ) / z) * Complex.exp (Complex.log (A u)) := by
      rw [monic_logDeriv_eq_sum_roots hGk hdGk hξ hGk_ne, Complex.exp_log (Complex.slitPlane_ne_zero (Or.inl hbd.2.2.1))]
      change (∑ j : Fin m, (1 : ℂ) / (z - ξ j)) = ((m : ℂ) / z) * ((m : ℂ)⁻¹ * ∑ j : Fin m, (1 - ξ j * u)⁻¹)
      have hzu : z * u = 1 := by
        dsimp [z, u]; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', hw_ne]
      have hterm_eq : ∀ j : Fin m, (1 : ℂ) / (z - ξ j) = z⁻¹ * (1 - ξ j * u)⁻¹ := by
        intro j
        have h1 : z - ξ j = z * (1 - ξ j * u) := by
          calc z - ξ j = z - ξ j * (z * u) := by rw [hzu, mul_one]
            _ = z * (1 - ξ j * u) := by ring
        rw [h1, one_div, mul_inv]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_mul_inv, mul_assoc, mul_left_comm z⁻¹, ← mul_assoc (m : ℂ), mul_inv_cancel₀ hmC, one_mul]
    -- Show `star u = r⁻¹ * w`, so `A_conj (r⁻¹ * w) = star (A u)` and `L_B_conj (r⁻¹ * w) = star (L_B u)`!
    have hstar_u : star u = (r : ℂ)⁻¹ * w := by
      dsimp [u, w]
      have hw_inv : w⁻¹ = Complex.exp (-(t : ℂ) * Complex.I) := by rw [← Complex.exp_neg]; simp
      have hstar_w : (starRingEnd ℂ) (Complex.exp (-(t : ℂ) * Complex.I)) = Complex.exp ((t : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj]; simp
      rw [hw_inv, map_mul, map_inv₀, Complex.conj_ofReal, hstar_w]
    have hLA_conj : Complex.log (A_conj ((r : ℂ)⁻¹ * w)) = star (Complex.log (A u)) := by
      have hA_eq : A_conj ((r : ℂ)⁻¹ * w) = star (A u) := by
        rw [← hstar_u]
        dsimp [A_conj, A]
        simp only [map_mul, map_inv₀, map_natCast, map_sum, map_sub, map_one]
      rw [hA_eq]
      exact Complex.log_conj (A u) (by
        intro hpi
        have := (Complex.arg_eq_pi_iff.mp hpi).1
        linarith [hbd.2.2.1])
    have hLB_conj : L_B_conj ((r : ℂ)⁻¹ * w) = star (L_B u) := by
      rw [← hstar_u]
      dsimp [L_B_conj, L_B]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : 1 - (starRingEnd ℂ) (ξ j) * (starRingEnd ℂ) u = (starRingEnd ℂ) (1 - ξ j * u) := by simp
      rw [h1, Complex.log_conj]
      intro hpi
      have hre := (Complex.arg_eq_pi_iff.mp hpi).1
      rcases (hbd.1 j).1 with hp | hi
      · linarith
      · exact hi (Complex.arg_eq_pi_iff.mp hpi).2
    -- Express `‖V z‖` and `exp (2 q (k arg V - arg Gk) I)` in terms of `L_A` and `L_B`!
    let Vz : ℂ := Gk.derivative.eval z / Gk.eval z
    have hVz_ne : Vz ≠ 0 := by
      dsimp [Vz]; rw [hV_fac]
      exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hz_ne) (Complex.exp_ne_zero _)
    have hVz_norm : ‖Vz‖ = (m : ℝ) / r * Real.exp (Complex.log (A u)).re := by
      dsimp [Vz]; rw [hV_fac, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw_norm, mul_one]
    have hexp_arg_Gk : Complex.exp (((Gk.eval z).arg : ℂ) * Complex.I) =
        w ^ m * Complex.exp (((L_B u).im : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (Gk.eval z)
      have h2 : ‖Gk.eval z‖ = r ^ m * Real.exp (L_B u).re := by
        rw [hGk_fac, norm_mul, norm_pow, Complex.norm_exp,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw_norm, mul_one]
      have h3 : Gk.eval z = ((r ^ m * Real.exp (L_B u).re : ℝ) : ℂ) *
          (w ^ m * Complex.exp (((L_B u).im : ℂ) * Complex.I)) := by
        rw [hGk_fac, show z ^ m = ((r ^ m : ℝ) : ℂ) * w ^ m by dsimp [z]; rw [mul_pow, Complex.ofReal_pow]]
        have hexp_split : Complex.exp (L_B u) = ((Real.exp (L_B u).re : ℝ) : ℂ) *
            Complex.exp (((L_B u).im : ℂ) * Complex.I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
        rw [hexp_split]; push_cast; ring
      have hne_pos : ((r ^ m * Real.exp (L_B u).re : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos (pow_pos hr_pos m) (Real.exp_pos _)).ne'
      rw [h2] at h1
      exact mul_left_cancel₀ hne_pos (h1.trans h3)
    have hexp_arg_V : Complex.exp ((Vz.arg : ℂ) * Complex.I) =
        w⁻¹ * Complex.exp (((Complex.log (A u)).im : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I Vz
      have h3 : Vz = (((m : ℝ) / r * Real.exp (Complex.log (A u)).re : ℝ) : ℂ) *
          (w⁻¹ * Complex.exp (((Complex.log (A u)).im : ℂ) * Complex.I)) := by
        dsimp [Vz]; rw [hV_fac]
        have hexp_split : Complex.exp (Complex.log (A u)) = ((Real.exp (Complex.log (A u)).re : ℝ) : ℂ) *
            Complex.exp (((Complex.log (A u)).im : ℂ) * Complex.I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
        rw [hexp_split]; dsimp [z]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', hw_ne]
      have hne_pos : (((m : ℝ) / r * Real.exp (Complex.log (A u)).re : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [hVz_norm] at h1
      exact mul_left_cancel₀ hne_pos (h1.trans h3)
    -- Combine into exact identity: `r * ‖Vz‖ * exp(2q (k arg V - arg Gk) I) = m * H w`!
    have hfull : ((r * ‖Vz‖ : ℝ) : ℂ) *
        Complex.exp ((((2 * (q : ℝ) * (-(Gk.eval z).arg + (k : ℝ) * Vz.arg) : ℝ) : ℂ) * Complex.I)) =
        (m : ℂ) * H w := by
      have hLHS_exp : Complex.exp ((((2 * (q : ℝ) * (-(Gk.eval z).arg + (k : ℝ) * Vz.arg) : ℝ) : ℂ) * Complex.I)) =
          (Complex.exp (((Gk.eval z).arg : ℂ) * Complex.I) ^ (2 * q))⁻¹ *
          (Complex.exp ((Vz.arg : ℂ) * Complex.I)) ^ (2 * k * q) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hLHS_exp, hexp_arg_Gk, hexp_arg_V, hVz_norm]
      have hr_cancel : ((r * ((m : ℝ) / r * Real.exp (Complex.log (A u)).re) : ℝ) : ℂ) =
          (m : ℂ) * Complex.exp (((Complex.log (A u)).re : ℂ)) := by
        rw [show r * ((m : ℝ) / r * Real.exp (Complex.log (A u)).re) = (m : ℝ) * Real.exp (Complex.log (A u)).re by
          field_simp [hr_pos.ne'], Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_exp]
      rw [hr_cancel, mul_pow, mul_pow, mul_inv, inv_pow, ← pow_mul]
      dsimp [H]
      rw [hLA_conj, hLB_conj]
      have hw_pow : ((w ^ (m * (2 * q)))⁻¹ * (w ^ (2 * k * q))⁻¹) = (w ^ (2 * n * q))⁻¹ := by
        rw [← mul_inv, ← pow_add]
        congr 2; dsimp [n]; ring
      have hre_LA : ((Complex.log (A u)).re : ℂ) = (1 / 2 : ℂ) * (Complex.log (A u) + star (Complex.log (A u))) := by
        rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      have him_LA : (((Complex.log (A u)).im : ℂ) * Complex.I) =
          (1 / 2 : ℂ) * (Complex.log (A u) - star (Complex.log (A u))) := by
        rw [Complex.star_def, Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      have him_LB : (((L_B u).im : ℂ) * Complex.I) =
          (1 / 2 : ℂ) * (L_B u - star (L_B u)) := by
        rw [Complex.star_def, Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      calc (m : ℂ) * Complex.exp ((Complex.log (A u)).re : ℂ) *
            ((w ^ (m * (2 * q)))⁻¹ * (Complex.exp (((L_B u).im : ℂ) * Complex.I) ^ (2 * q))⁻¹ *
              ((w ^ (2 * k * q))⁻¹ * Complex.exp (((Complex.log (A u)).im : ℂ) * Complex.I) ^ (2 * k * q)))
          = (m : ℂ) * ((w ^ (m * (2 * q)))⁻¹ * (w ^ (2 * k * q))⁻¹) *
            (Complex.exp ((Complex.log (A u)).re : ℂ) *
              (Complex.exp (((L_B u).im : ℂ) * Complex.I) ^ (2 * q))⁻¹ *
              Complex.exp (((Complex.log (A u)).im : ℂ) * Complex.I) ^ (2 * k * q)) := by ring
        _ = (m : ℂ) * (w ^ (2 * n * q))⁻¹ *
            Complex.exp (((Complex.log (A u)).re : ℂ) -
              ((2 * q : ℕ) : ℂ) * (((L_B u).im : ℂ) * Complex.I) +
              ((2 * k * q : ℕ) : ℂ) * (((Complex.log (A u)).im : ℂ) * Complex.I)) := by
              rw [hw_pow]
              congr 1
              rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
                ← Complex.exp_add, ← Complex.exp_add]
              congr 1
        _ = (m : ℂ) * ((w ^ (2 * n * q))⁻¹ *
              Complex.exp (c1 * Complex.log (A u) - (q : ℂ) * L_B u +
                c2 * star (Complex.log (A u)) + (q : ℂ) * star (L_B u))) := by
              rw [mul_assoc]; congr 2; congr 1
              rw [hre_LA, him_LA, him_LB]
              dsimp [c1, c2]; push_cast; ring
    have hre := congrArg Complex.re hfull
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re] at hre
    exact hre
  -- Rewrite the real integral as `Re (m * ∫_{-π}^π H (1 * exp (t * I)) dt)`
  have hre_int : (∫ t in (-Real.pi)..Real.pi,
        r * ‖Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
          Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ *
        Real.cos (2 * (q : ℝ) * (-(Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg +
          (k : ℝ) * (Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
            Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg))) =
      ((m : ℂ) * ∫ t in (-Real.pi)..Real.pi, H ((1 : ℝ) * Complex.exp ((t : ℂ) * Complex.I))).re := by
    -- Holomorphicity of H on the open annulus `R / r < ‖w‖ < r / R`
    have hH_cont_1 : Continuous (fun t : ℝ => (m : ℂ) * H ((1 : ℝ) * Complex.exp ((t : ℂ) * Complex.I))) := by
      have h1 : ∀ t : ℝ, ‖((r : ℂ)⁻¹ * (Complex.exp ((t : ℂ) * Complex.I))⁻¹)‖ ≤ (1 / 2 : ℝ) / R ∧
          ‖((r : ℂ)⁻¹ * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ (1 / 2 : ℝ) / R := by
        intro t
        have hnr : ‖(r : ℂ)⁻¹‖ = r⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have hle : r⁻¹ ≤ (1 / 2 : ℝ) / R := by
          rw [inv_eq_one_div, div_le_div_iff₀ hr_pos hR]; linarith
        refine ⟨?_, ?_⟩
        · rw [norm_mul, hnr, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, mul_one]; exact hle
        · rw [norm_mul, hnr, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hle
      have hA_cont : Continuous (fun t : ℝ => A ((r : ℂ)⁻¹ * (Complex.exp ((t : ℂ) * Complex.I))⁻¹)) := by
        refine continuous_const.mul (continuous_finsetSum _ fun j _ => Continuous.inv₀
          (continuous_const.sub (continuous_const.mul (continuous_const.mul
            (Continuous.inv₀ (by fun_prop) fun t => Complex.exp_ne_zero _)))) fun t => ?_)
        exact Complex.slitPlane_ne_zero ((A_disk_bounds hm1 ξ hR hξR (by norm_num) (by norm_num) (h1 t).1).1 j).1
      have hAc_cont : Continuous (fun t : ℝ => A_conj ((r : ℂ)⁻¹ * Complex.exp ((t : ℂ) * Complex.I))) := by
        refine continuous_const.mul (continuous_finsetSum _ fun j _ => Continuous.inv₀ (by fun_prop) fun t => ?_)
        have hξs : ∀ i, ‖star (ξ i)‖ ≤ R := fun i => by simpa using hξR i
        exact Complex.slitPlane_ne_zero ((A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs (by norm_num) (by norm_num) (h1 t).2).1 j).1
      have hLA_cont : Continuous (fun t : ℝ => Complex.log (A ((r : ℂ)⁻¹ * (Complex.exp ((t : ℂ) * Complex.I))⁻¹))) :=
        Continuous.clog hA_cont fun t => Or.inl (A_disk_bounds hm1 ξ hR hξR (by norm_num) (by norm_num) (h1 t).1).2.2.1
      have hLAc_cont : Continuous (fun t : ℝ => Complex.log (A_conj ((r : ℂ)⁻¹ * Complex.exp ((t : ℂ) * Complex.I)))) := by
        have hξs : ∀ i, ‖star (ξ i)‖ ≤ R := fun i => by simpa using hξR i
        exact Continuous.clog hAc_cont fun t => Or.inl (A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs (by norm_num) (by norm_num) (h1 t).2).2.2.1
      have hLB_cont : Continuous (fun t : ℝ => L_B ((r : ℂ)⁻¹ * (Complex.exp ((t : ℂ) * Complex.I))⁻¹)) :=
        continuous_finsetSum _ fun j _ => Continuous.clog
          (continuous_const.sub (continuous_const.mul (continuous_const.mul
            (Continuous.inv₀ (by fun_prop) fun t => Complex.exp_ne_zero _)))) fun t =>
          (A_disk_bounds hm1 ξ hR hξR (by norm_num) (by norm_num) (h1 t).1).1 j |>.1
      have hLBc_cont : Continuous (fun t : ℝ => L_B_conj ((r : ℂ)⁻¹ * Complex.exp ((t : ℂ) * Complex.I))) := by
        have hξs : ∀ i, ‖star (ξ i)‖ ≤ R := fun i => by simpa using hξR i
        exact continuous_finsetSum _ fun j _ => Continuous.clog (by fun_prop) fun t =>
          (A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs (by norm_num) (by norm_num) (h1 t).2).1 j |>.1
      have hH_c : Continuous (fun t : ℝ => H ((1 : ℝ) * Complex.exp ((t : ℂ) * Complex.I))) := by
        simp only [Complex.ofReal_one, one_mul]
        refine (Continuous.inv₀ (by fun_prop) fun t => pow_ne_zero _ (Complex.exp_ne_zero _)).mul ?_
        exact Complex.continuous_exp.comp
          ((((continuous_const.mul hLA_cont).sub (continuous_const.mul hLB_cont)).add
            (continuous_const.mul hLAc_cont)).add (continuous_const.mul hLBc_cont))
      exact continuous_const.mul hH_c
    simp_rw [hmatch]
    have h1 : (∫ t in (-Real.pi)..Real.pi, ((m : ℂ) * H (Complex.exp ((t : ℂ) * Complex.I))).re) =
        (∫ t in (-Real.pi)..Real.pi, (m : ℂ) * H ((1 : ℝ) * Complex.exp ((t : ℂ) * Complex.I))).re := by
      have hEq : (fun t : ℝ => ((m : ℂ) * H (Complex.exp ((t : ℂ) * Complex.I))).re) =
          (fun t : ℝ => Complex.reCLM ((m : ℂ) * H ((1 : ℝ) * Complex.exp ((t : ℂ) * Complex.I)))) := by
        ext t; simp
      rw [hEq, Complex.reCLM.intervalIntegral_comp_comm (hH_cont_1.intervalIntegrable _ _)]
      rfl
    rw [h1, intervalIntegral.integral_const_mul]
  -- Now prove H is holomorphic on the open annulus `R / r < ‖w‖ < r / R` and shift contour to `s = (9/10) * (r / R)`!
  have hAnn_hol : ∃ H' : ℂ → ℂ,
      (∀ w : ℂ, R / r < ‖w‖ → ‖w‖ < r / R → HasDerivAt H (H' w) w) ∧
      ContinuousOn H' {w : ℂ | R / r < ‖w‖ ∧ ‖w‖ < r / R} := by
    let A' : ℂ → ℂ := fun u => (m : ℂ)⁻¹ * ∑ j : Fin m, ξ j * ((1 - ξ j * u) ^ 2)⁻¹
    let Ac' : ℂ → ℂ := fun u => (m : ℂ)⁻¹ * ∑ j : Fin m, star (ξ j) * ((1 - star (ξ j) * u) ^ 2)⁻¹
    let LB' : ℂ → ℂ := fun u => ∑ j : Fin m, (-ξ j) / (1 - ξ j * u)
    let LBc' : ℂ → ℂ := fun u => ∑ j : Fin m, (-star (ξ j)) / (1 - star (ξ j) * u)
    let E : ℂ → ℂ := fun w =>
      c1 * Complex.log (A ((r : ℂ)⁻¹ * w⁻¹)) - (q : ℂ) * L_B ((r : ℂ)⁻¹ * w⁻¹) +
      c2 * Complex.log (A_conj ((r : ℂ)⁻¹ * w)) + (q : ℂ) * L_B_conj ((r : ℂ)⁻¹ * w)
    let E' : ℂ → ℂ := fun w =>
      (c1 * (A' ((r : ℂ)⁻¹ * w⁻¹) / A ((r : ℂ)⁻¹ * w⁻¹)) - (q : ℂ) * LB' ((r : ℂ)⁻¹ * w⁻¹)) *
        (-((r : ℂ)⁻¹ * (w ^ 2)⁻¹)) +
      (c2 * (Ac' ((r : ℂ)⁻¹ * w) / A_conj ((r : ℂ)⁻¹ * w)) + (q : ℂ) * LBc' ((r : ℂ)⁻¹ * w)) * (r : ℂ)⁻¹
    let H' : ℂ → ℂ := fun w =>
      (-(2 * n * q : ℕ) * w ^ (2 * n * q - 1) / (w ^ (2 * n * q)) ^ 2) * Complex.exp (E w) +
      (w ^ (2 * n * q))⁻¹ * (Complex.exp (E w) * E' w)
    have hbd_ann : ∀ w : ℂ, R / r < ‖w‖ → ‖w‖ < r / R →
        (∃ p₁ : ℝ, 0 < p₁ ∧ p₁ < 1 ∧ ‖(r : ℂ)⁻¹ * w⁻¹‖ ≤ p₁ / R) ∧
        (∃ p₂ : ℝ, 0 < p₂ ∧ p₂ < 1 ∧ ‖(r : ℂ)⁻¹ * w‖ ≤ p₂ / R) := by
      intro w hw1 hw2
      have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hw1
      have h1 : ‖(r : ℂ)⁻¹ * w⁻¹‖ * R < 1 := by
        rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have : R / r < ‖w‖ := hw1
        rw [div_lt_iff₀ hr_pos] at this
        have hprod : 0 < r * ‖w‖ := mul_pos hr_pos hw_pos
        calc r⁻¹ * ‖w‖⁻¹ * R = R / (r * ‖w‖) := by field_simp [hr_pos.ne', hw_pos.ne']
          _ < 1 := (div_lt_one hprod).mpr (by linarith)
      have h2 : ‖(r : ℂ)⁻¹ * w‖ * R < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        rw [lt_div_iff₀ hR] at hw2
        calc r⁻¹ * ‖w‖ * R = ‖w‖ * R / r := by ring
          _ < 1 := (div_lt_one hr_pos).mpr hw2
      refine ⟨⟨(‖(r : ℂ)⁻¹ * w⁻¹‖ * R + 1) / 2, by positivity, by linarith, ?_⟩,
        ⟨(‖(r : ℂ)⁻¹ * w‖ * R + 1) / 2, by positivity, by linarith, ?_⟩⟩
      · rw [le_div_iff₀ hR]; linarith
      · rw [le_div_iff₀ hR]; linarith
    have hξs : ∀ i, ‖star (ξ i)‖ ≤ R := fun i => by simpa using hξR i
    refine ⟨H', ?_, ?_⟩
    · intro w hw1 hw2
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hw1)
      obtain ⟨⟨p₁, hp₁0, hp₁1, hu₁⟩, ⟨p₂, hp₂0, hp₂1, hu₂⟩⟩ := hbd_ann w hw1 hw2
      have hbd1 := A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁
      have hbd2 := A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs hp₂0 hp₂1 hu₂
      have hd_u1 : HasDerivAt (fun z : ℂ => (r : ℂ)⁻¹ * z⁻¹) (-((r : ℂ)⁻¹ * (w ^ 2)⁻¹)) w := by
        have := (hasDerivAt_inv hw_ne).const_mul (r : ℂ)⁻¹
        exact this.congr_deriv (by ring)
      have hd_u2 : HasDerivAt (fun z : ℂ => (r : ℂ)⁻¹ * z) (r : ℂ)⁻¹ w := by
        simpa using (hasDerivAt_id w).const_mul (r : ℂ)⁻¹
      have hd_A : HasDerivAt A (A' ((r : ℂ)⁻¹ * w⁻¹)) ((r : ℂ)⁻¹ * w⁻¹) := by
        have hterm : ∀ j ∈ Finset.univ, HasDerivAt (fun u : ℂ => (1 - ξ j * u)⁻¹)
            (ξ j * ((1 - ξ j * ((r : ℂ)⁻¹ * w⁻¹)) ^ 2)⁻¹) ((r : ℂ)⁻¹ * w⁻¹) := by
          intro j _
          have hlin : HasDerivAt (fun u : ℂ => 1 - ξ j * u) (-ξ j) ((r : ℂ)⁻¹ * w⁻¹) := by
            have h1 := ((hasDerivAt_id ((r : ℂ)⁻¹ * w⁻¹)).const_mul (ξ j)).const_sub (1 : ℂ)
            exact h1.congr_deriv (by ring)
          have hinv := (hasDerivAt_inv (Complex.slitPlane_ne_zero (hbd1.1 j).1)).comp ((r : ℂ)⁻¹ * w⁻¹) hlin
          exact hinv.congr_deriv (by ring)
        exact (HasDerivAt.fun_sum hterm).const_mul (m : ℂ)⁻¹
      have hd_Ac : HasDerivAt A_conj (Ac' ((r : ℂ)⁻¹ * w)) ((r : ℂ)⁻¹ * w) := by
        have hterm : ∀ j ∈ Finset.univ, HasDerivAt (fun u : ℂ => (1 - star (ξ j) * u)⁻¹)
            (star (ξ j) * ((1 - star (ξ j) * ((r : ℂ)⁻¹ * w)) ^ 2)⁻¹) ((r : ℂ)⁻¹ * w) := by
          intro j _
          have hlin : HasDerivAt (fun u : ℂ => 1 - star (ξ j) * u) (-star (ξ j)) ((r : ℂ)⁻¹ * w) := by
            have h1 := ((hasDerivAt_id ((r : ℂ)⁻¹ * w)).const_mul (star (ξ j))).const_sub (1 : ℂ)
            exact h1.congr_deriv (by ring)
          have hinv := (hasDerivAt_inv (Complex.slitPlane_ne_zero (hbd2.1 j).1)).comp ((r : ℂ)⁻¹ * w) hlin
          exact hinv.congr_deriv (by ring)
        exact (HasDerivAt.fun_sum hterm).const_mul (m : ℂ)⁻¹
      have hd_LA : HasDerivAt (fun u : ℂ => Complex.log (A u))
          (A' ((r : ℂ)⁻¹ * w⁻¹) / A ((r : ℂ)⁻¹ * w⁻¹)) ((r : ℂ)⁻¹ * w⁻¹) := by
        have h1 := (Complex.hasDerivAt_log (Or.inl hbd1.2.2.1)).comp ((r : ℂ)⁻¹ * w⁻¹) hd_A
        exact h1.congr_deriv (by rw [div_eq_mul_inv, mul_comm])
      have hd_LAc : HasDerivAt (fun u : ℂ => Complex.log (A_conj u))
          (Ac' ((r : ℂ)⁻¹ * w) / A_conj ((r : ℂ)⁻¹ * w)) ((r : ℂ)⁻¹ * w) := by
        have h1 := (Complex.hasDerivAt_log (Or.inl hbd2.2.2.1)).comp ((r : ℂ)⁻¹ * w) hd_Ac
        exact h1.congr_deriv (by rw [div_eq_mul_inv, mul_comm])
      have hd_LB : HasDerivAt L_B (LB' ((r : ℂ)⁻¹ * w⁻¹)) ((r : ℂ)⁻¹ * w⁻¹) := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hlin : HasDerivAt (fun u : ℂ => 1 - ξ j * u) (-ξ j) ((r : ℂ)⁻¹ * w⁻¹) := by
          have h1 := ((hasDerivAt_id ((r : ℂ)⁻¹ * w⁻¹)).const_mul (ξ j)).const_sub (1 : ℂ)
          exact h1.congr_deriv (by ring)
        have h1 := (Complex.hasDerivAt_log (hbd1.1 j).1).comp ((r : ℂ)⁻¹ * w⁻¹) hlin
        exact h1.congr_deriv (by rw [div_eq_mul_inv, mul_comm])
      have hd_LBc : HasDerivAt L_B_conj (LBc' ((r : ℂ)⁻¹ * w)) ((r : ℂ)⁻¹ * w) := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hlin : HasDerivAt (fun u : ℂ => 1 - star (ξ j) * u) (-star (ξ j)) ((r : ℂ)⁻¹ * w) := by
          have h1 := ((hasDerivAt_id ((r : ℂ)⁻¹ * w)).const_mul (star (ξ j))).const_sub (1 : ℂ)
          exact h1.congr_deriv (by ring)
        have h1 := (Complex.hasDerivAt_log (hbd2.1 j).1).comp ((r : ℂ)⁻¹ * w) hlin
        exact h1.congr_deriv (by rw [div_eq_mul_inv, mul_comm])
      have hd_E : HasDerivAt E (E' w) w := by
        have h1 := ((hd_LA.const_mul c1).sub (hd_LB.const_mul (q : ℂ))).comp w hd_u1
        have h2 := ((hd_LAc.const_mul c2).add (hd_LBc.const_mul (q : ℂ))).comp w hd_u2
        have hsum := h1.add h2
        refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv (by dsimp [E'])
        dsimp [E]; ring
      have hd_pow : HasDerivAt (fun z : ℂ => (z ^ (2 * n * q))⁻¹)
          (-(2 * n * q : ℕ) * w ^ (2 * n * q - 1) / (w ^ (2 * n * q)) ^ 2) w := by
        have h1 := (hasDerivAt_pow (2 * n * q) w).inv (pow_ne_zero _ hw_ne)
        exact h1.congr_deriv (by ring)
      have hd_exp := (Complex.hasDerivAt_exp (E w)).comp w hd_E
      have hd_prod := hd_pow.mul hd_exp
      exact hd_prod.congr_deriv (by dsimp [H'])
    · -- Continuity of H' on the open annulus
      let Ann : Set ℂ := {w : ℂ | R / r < ‖w‖ ∧ ‖w‖ < r / R}
      have hw_ne_on : ∀ w ∈ Ann, w ≠ 0 := fun w hw => norm_pos_iff.mp (lt_trans (by positivity) hw.1)
      have hA_c : ContinuousOn (fun w : ℂ => A ((r : ℂ)⁻¹ * w⁻¹)) Ann := by
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
        refine ContinuousOn.inv₀ ?_ fun w hw => ?_
        · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => hw_ne_on z hz)))
        · obtain ⟨⟨p₁, hp₁0, hp₁1, hu₁⟩, _⟩ := hbd_ann w hw.1 hw.2
          exact Complex.slitPlane_ne_zero ((A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁).1 j).1
      have hAc_c : ContinuousOn (fun w : ℂ => A_conj ((r : ℂ)⁻¹ * w)) Ann := by
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
        refine ContinuousOn.inv₀ (by fun_prop) fun w hw => ?_
        obtain ⟨_, ⟨p₂, hp₂0, hp₂1, hu₂⟩⟩ := hbd_ann w hw.1 hw.2
        exact Complex.slitPlane_ne_zero ((A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs hp₂0 hp₂1 hu₂).1 j).1
      have hA'_c : ContinuousOn (fun w : ℂ => A' ((r : ℂ)⁻¹ * w⁻¹)) Ann := by
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_)
        refine ContinuousOn.inv₀ (ContinuousOn.pow ?_ 2) fun w hw => ?_
        · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => hw_ne_on z hz)))
        · obtain ⟨⟨p₁, hp₁0, hp₁1, hu₁⟩, _⟩ := hbd_ann w hw.1 hw.2
          exact pow_ne_zero 2 (Complex.slitPlane_ne_zero ((A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁).1 j).1)
      have hAc'_c : ContinuousOn (fun w : ℂ => Ac' ((r : ℂ)⁻¹ * w)) Ann := by
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_)
        refine ContinuousOn.inv₀ (by fun_prop) fun w hw => ?_
        obtain ⟨_, ⟨p₂, hp₂0, hp₂1, hu₂⟩⟩ := hbd_ann w hw.1 hw.2
        exact pow_ne_zero 2 (Complex.slitPlane_ne_zero ((A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs hp₂0 hp₂1 hu₂).1 j).1)
      have hLB'_c : ContinuousOn (fun w : ℂ => LB' ((r : ℂ)⁻¹ * w⁻¹)) Ann := by
        refine continuousOn_finsetSum _ fun j _ => continuousOn_const.div ?_ fun w hw => ?_
        · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => hw_ne_on z hz)))
        · obtain ⟨⟨p₁, hp₁0, hp₁1, hu₁⟩, _⟩ := hbd_ann w hw.1 hw.2
          exact Complex.slitPlane_ne_zero ((A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁).1 j).1
      have hLBc'_c : ContinuousOn (fun w : ℂ => LBc' ((r : ℂ)⁻¹ * w)) Ann := by
        refine continuousOn_finsetSum _ fun j _ => continuousOn_const.div (by fun_prop) fun w hw => ?_
        obtain ⟨_, ⟨p₂, hp₂0, hp₂1, hu₂⟩⟩ := hbd_ann w hw.1 hw.2
        exact Complex.slitPlane_ne_zero ((A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs hp₂0 hp₂1 hu₂).1 j).1
      have hLA_c : ContinuousOn (fun w : ℂ => Complex.log (A ((r : ℂ)⁻¹ * w⁻¹))) Ann :=
        hA_c.clog fun w hw => by
          obtain ⟨⟨p₁, hp₁0, hp₁1, hu₁⟩, _⟩ := hbd_ann w hw.1 hw.2
          exact Or.inl (A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁).2.2.1
      have hLAc_c : ContinuousOn (fun w : ℂ => Complex.log (A_conj ((r : ℂ)⁻¹ * w))) Ann :=
        hAc_c.clog fun w hw => by
          obtain ⟨_, ⟨p₂, hp₂0, hp₂1, hu₂⟩⟩ := hbd_ann w hw.1 hw.2
          exact Or.inl (A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs hp₂0 hp₂1 hu₂).2.2.1
      have hLB_c : ContinuousOn (fun w : ℂ => L_B ((r : ℂ)⁻¹ * w⁻¹)) Ann := by
        refine continuousOn_finsetSum _ fun j _ => ContinuousOn.clog ?_ fun w hw => ?_
        · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => hw_ne_on z hz)))
        · obtain ⟨⟨p₁, hp₁0, hp₁1, hu₁⟩, _⟩ := hbd_ann w hw.1 hw.2
          exact ((A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁).1 j).1
      have hLBc_c : ContinuousOn (fun w : ℂ => L_B_conj ((r : ℂ)⁻¹ * w)) Ann := by
        refine continuousOn_finsetSum _ fun j _ => ContinuousOn.clog (by fun_prop) fun w hw => ?_
        obtain ⟨_, ⟨p₂, hp₂0, hp₂1, hu₂⟩⟩ := hbd_ann w hw.1 hw.2
        exact ((A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs hp₂0 hp₂1 hu₂).1 j).1
      have hE_c : ContinuousOn E Ann :=
        (((continuousOn_const.mul hLA_c).sub (continuousOn_const.mul hLB_c)).add
          (continuousOn_const.mul hLAc_c)).add (continuousOn_const.mul hLBc_c)
      have hE'_c : ContinuousOn E' Ann := by
        have hA_ne : ∀ w ∈ Ann, A ((r : ℂ)⁻¹ * w⁻¹) ≠ 0 := fun w hw => by
          obtain ⟨⟨p₁, hp₁0, hp₁1, hu₁⟩, _⟩ := hbd_ann w hw.1 hw.2
          exact Complex.slitPlane_ne_zero (Or.inl (A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁).2.2.1)
        have hAc_ne : ∀ w ∈ Ann, A_conj ((r : ℂ)⁻¹ * w) ≠ 0 := fun w hw => by
          obtain ⟨_, ⟨p₂, hp₂0, hp₂1, hu₂⟩⟩ := hbd_ann w hw.1 hw.2
          exact Complex.slitPlane_ne_zero (Or.inl (A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs hp₂0 hp₂1 hu₂).2.2.1)
        refine ContinuousOn.add ?_ ?_
        · exact ((continuousOn_const.mul (hA'_c.div hA_c hA_ne)).sub (continuousOn_const.mul hLB'_c)).mul
            ((continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun w hw => pow_ne_zero 2 (hw_ne_on w hw))).neg)
        · exact ((continuousOn_const.mul (hAc'_c.div hAc_c hAc_ne)).add (continuousOn_const.mul hLBc'_c)).mul
            continuousOn_const
      have hpow_ne : ∀ w ∈ Ann, w ^ (2 * n * q) ≠ 0 := fun w hw => pow_ne_zero _ (hw_ne_on w hw)
      refine ContinuousOn.add ?_ ?_
      · exact ((continuousOn_const.mul (continuousOn_id.pow _)).div ((continuousOn_id.pow _).pow 2)
          fun w hw => pow_ne_zero 2 (hpow_ne w hw)).mul (Complex.continuous_exp.comp_continuousOn hE_c)
      · exact ((continuousOn_id.pow _).inv₀ hpow_ne).mul
          ((Complex.continuous_exp.comp_continuousOn hE_c).mul hE'_c)
  obtain ⟨H', hH_d, hH'_cont⟩ := hAnn_hol
  -- Shift contour from s₁ = 1 to s₂ = (9 / 10) * (r / R)!
  let c : ℝ := 9 / 10
  let s : ℝ := c * (r / R)
  have hrR_ge2 : 2 ≤ r / R := (le_div_iff₀ hR).mpr (by linarith)
  have hs_gt1 : 1 ≤ s := by dsimp [s, c]; nlinarith
  have hs_lt : s < r / R := by dsimp [s, c]; nlinarith
  have hRr_lt1 : R / r < 1 := (div_lt_one hr_pos).mpr (by linarith)
  have hshift := annulus_cauchy_invariance (by positivity : 0 < R / r) (by linarith) H H' hH_d hH'_cont
    hRr_lt1 hs_gt1 hs_lt
  rw [hre_int, hshift]
  -- Pointwise bound on `‖H (s * exp (t * I))‖` on the shifted circle!
  have hpt_bd : ∀ t : ℝ, ‖H ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ≤
      4 * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * q) := by
    intro t
    set w : ℂ := (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
    have hs_pos : 0 < s := by linarith
    have hw_norm : ‖w‖ = s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    set p₁ : ℝ := 1 / (c * (r / R) ^ 2)
    have hp₁0 : 0 < p₁ := by dsimp [p₁, c]; positivity
    have hp₁_le : p₁ ≤ 1 / (4 * c) := by
      dsimp [p₁]
      refine one_div_le_one_div_of_le (by dsimp [c]; positivity) ?_
      have hsq : 4 ≤ (r / R) ^ 2 := by nlinarith
      dsimp [c]; nlinarith
    have hp₁1 : p₁ < 1 := by
      have : 1 / (4 * c) < 1 := by dsimp [c]; norm_num
      linarith
    have hu₁_norm : ‖(r : ℂ)⁻¹ * w⁻¹‖ ≤ p₁ / R := by
      rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw_norm]
      have heq : r⁻¹ * s⁻¹ = p₁ / R := by
        dsimp [s, p₁, c]; field_simp [hr_pos.ne', hR.ne']
      rw [heq]
    have hu₂_norm : ‖(r : ℂ)⁻¹ * w‖ ≤ c / R := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw_norm]
      have heq : r⁻¹ * s = c / R := by dsimp [s, c]; field_simp [hr_pos.ne', hR.ne']
      rw [heq]
    have hbd1 := A_disk_bounds hm1 ξ hR hξR hp₁0 hp₁1 hu₁_norm
    have hξs : ∀ i, ‖star (ξ i)‖ ≤ R := fun i => by simpa using hξR i
    have hbd2 := A_disk_bounds hm1 (fun i => star (ξ i)) hR hξs (by dsimp [c]; norm_num) (by dsimp [c]; norm_num) hu₂_norm
    set u₁ : ℂ := (r : ℂ)⁻¹ * w⁻¹
    set u₂ : ℂ := (r : ℂ)⁻¹ * w
    have hA1_pos : 0 < ‖A u₁‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (Or.inl hbd1.2.2.1))
    have hA2_pos : 0 < ‖A_conj u₂‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (Or.inl hbd2.2.2.1))
    have hB1_pos : 0 < ‖∏ j : Fin m, (1 - ξ j * u₁)‖ := lt_of_lt_of_le (by positivity) hbd1.2.1.1
    have hB2_pos : 0 < ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖ := lt_of_lt_of_le (by positivity) hbd2.2.1.1
    have hLB1_re : (L_B u₁).re = Real.log ‖∏ j : Fin m, (1 - ξ j * u₁)‖ := by
      dsimp [L_B]
      rw [Complex.re_sum, norm_prod, Real.log_prod fun j _ => norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (hbd1.1 j).1)]
      refine Finset.sum_congr rfl fun j _ => Complex.log_re _
    have hLB2_re : (L_B_conj u₂).re = Real.log ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖ := by
      change (∑ j : Fin m, Complex.log (1 - star (ξ j) * u₂)).re = Real.log ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖
      rw [Complex.re_sum, norm_prod, Real.log_prod fun j _ => norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (hbd2.1 j).1)]
      refine Finset.sum_congr rfl fun j _ => Complex.log_re _
    -- Compute `‖H w‖` via `Complex.norm_exp` and `Real.exp_log`!
    dsimp [H]
    rw [norm_mul, norm_inv, norm_pow, hw_norm, Complex.norm_exp]
    have hexp_re :
        (c1 * Complex.log (A u₁) - (q : ℂ) * L_B u₁ + c2 * Complex.log (A_conj u₂) + (q : ℂ) * L_B_conj u₂).re =
        ((k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A u₁‖ - (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - ξ j * u₁)‖ +
        (-(k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A_conj u₂‖ + (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖ := by
      dsimp only [c1, c2]
      rw [Complex.add_re, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, zero_mul, sub_zero, zero_mul, sub_zero, zero_mul, sub_zero,
        Complex.log_re, Complex.log_re, hLB1_re, hLB2_re]
    rw [hexp_re]
    -- Bound each of the four log terms using `hbd1` and `hbd2`!
    have hl1 : ((k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A u₁‖ ≤ ((k : ℝ) * (q : ℝ) + 1 / 2) * Real.log (1 - p₁)⁻¹ :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hA1_pos hbd1.2.2.2.2) (by positivity)
    have hl2 : -((q : ℝ) * Real.log ‖∏ j : Fin m, (1 - ξ j * u₁)‖) ≤ -((q : ℝ) * Real.log ((1 - p₁) ^ m)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hbd1.2.1.1) (Nat.cast_nonneg q))
    have hl3 : (-(k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A_conj u₂‖ ≤
        (1 / 2 : ℝ) * Real.log (1 - c)⁻¹ + ((k : ℝ) * (q : ℝ)) * Real.log (1 + c) := by
      have hsplit : (-(k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A_conj u₂‖ =
          (1 / 2 : ℝ) * Real.log ‖A_conj u₂‖ + ((k : ℝ) * (q : ℝ)) * (-Real.log ‖A_conj u₂‖) := by ring
      rw [hsplit]
      have ha : (1 / 2 : ℝ) * Real.log ‖A_conj u₂‖ ≤ (1 / 2 : ℝ) * Real.log (1 - c)⁻¹ :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hA2_pos hbd2.2.2.2.2) (by norm_num)
      have hb : -Real.log ‖A_conj u₂‖ ≤ Real.log (1 + c) := by
        have hlo := Real.log_le_log (by dsimp [c]; norm_num) hbd2.2.2.2.1
        rw [Real.log_inv] at hlo
        change -Real.log (1 + c) ≤ Real.log ‖A_conj u₂‖ at hlo
        linarith
      have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k : ℝ) * (q : ℝ))
      exact add_le_add ha hb'
    have hl4 : (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖ ≤ (q : ℝ) * Real.log ((1 + c) ^ m) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hB2_pos hbd2.2.1.2) (Nat.cast_nonneg q)
    have hlog_sum :
        ((k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A u₁‖ - (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - ξ j * u₁)‖ +
        (-(k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A_conj u₂‖ + (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖ ≤
        (1 / 2 : ℝ) * Real.log (((1 - c) * (1 - p₁))⁻¹) + ((n * q : ℕ) : ℝ) * Real.log ((1 + c) / (1 - p₁)) := by
      have h1mc : 0 < 1 - c := by dsimp [c]; norm_num
      have h1pc : 0 < 1 + c := by dsimp [c]; norm_num
      have h1mp1 : 0 < 1 - p₁ := by linarith
      rw [Real.log_inv, Real.log_mul h1mc.ne' h1mp1.ne', Real.log_div h1pc.ne' h1mp1.ne']
      rw [Real.log_inv] at hl1 hl3
      rw [Real.log_pow] at hl2 hl4
      have hn_cast : ((n * q : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) + (m : ℝ) * (q : ℝ) := by
        dsimp [n]; push_cast; ring
      rw [hn_cast]
      have hrhs_eq : (1 / 2 : ℝ) * -(Real.log (1 - c) + Real.log (1 - p₁)) +
            ((k : ℝ) * (q : ℝ) + (m : ℝ) * (q : ℝ)) * (Real.log (1 + c) - Real.log (1 - p₁)) =
          ((k : ℝ) * (q : ℝ) + 1 / 2) * -Real.log (1 - p₁) + -(q : ℝ) * ((m : ℝ) * Real.log (1 - p₁)) +
          ((1 / 2 : ℝ) * -Real.log (1 - c) + (k : ℝ) * (q : ℝ) * Real.log (1 + c)) +
          (q : ℝ) * ((m : ℝ) * Real.log (1 + c)) := by ring
      rw [hrhs_eq]
      have hl2' : -(q : ℝ) * Real.log ‖∏ j : Fin m, (1 - ξ j * u₁)‖ ≤
          -(q : ℝ) * ((m : ℝ) * Real.log (1 - p₁)) := by linarith [hl2]
      calc ((k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A u₁‖ - (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - ξ j * u₁)‖ +
            (-(k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A_conj u₂‖ + (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖
          = ((k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A u₁‖ + (-(q : ℝ) * Real.log ‖∏ j : Fin m, (1 - ξ j * u₁)‖) +
            (-(k : ℝ) * (q : ℝ) + 1 / 2) * Real.log ‖A_conj u₂‖ + (q : ℝ) * Real.log ‖∏ j : Fin m, (1 - star (ξ j) * u₂)‖ := by ring
        _ ≤ _ := add_le_add (add_le_add (add_le_add hl1 hl2') hl3) hl4
    have h1mc : 0 < 1 - c := by dsimp [c]; norm_num
    have h1pc : 0 < 1 + c := by dsimp [c]; norm_num
    have h1mp1 : 0 < 1 - p₁ := by linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_sum
    have hRHS_exp : Real.exp ((1 / 2 : ℝ) * Real.log (((1 - c) * (1 - p₁))⁻¹) +
          ((n * q : ℕ) : ℝ) * Real.log ((1 + c) / (1 - p₁))) =
        (((1 - c) * (1 - p₁))⁻¹) ^ (1 / 2 : ℝ) * ((1 + c) / (1 - p₁)) ^ (n * q) := by
      rw [Real.exp_add, mul_comm (1 / 2 : ℝ), mul_comm ((n * q : ℕ) : ℝ),
        ← Real.rpow_def_of_pos (by positivity), ← Real.rpow_def_of_pos (by positivity),
        Real.rpow_natCast]
    rw [hRHS_exp] at hexp_le
    -- Bound the square root factor by 4, and the ratio factor by `((95/117) * (2R/r)^2)^(nq)`!
    have hsqrt_le4 : (((1 - c) * (1 - p₁))⁻¹) ^ (1 / 2 : ℝ) ≤ 4 := by
      have hprod_ge : (1 / 16 : ℝ) ≤ (1 - c) * (1 - p₁) := by
        have h1 : 1 - 1 / (4 * c) ≤ 1 - p₁ := by linarith
        have h2 : (1 / 16 : ℝ) ≤ (1 - c) * (1 - 1 / (4 * c)) := by dsimp [c]; norm_num
        nlinarith
      have hinv_le : ((1 - c) * (1 - p₁))⁻¹ ≤ 16 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      have hrp := Real.rpow_le_rpow (by positivity) hinv_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hratio_le : (s ^ 2)⁻¹ * ((1 + c) / (1 - p₁)) ≤ (95 / 117 : ℝ) * (2 * R / r) ^ 2 := by
      have heq1 : (s ^ 2)⁻¹ * ((1 + c) / (1 - p₁)) = (1 + c) / (c ^ 2 * (r / R) ^ 2 - c) := by
        dsimp [s, p₁]
        have hden : c ^ 2 * (r / R) ^ 2 - c ≠ 0 := by dsimp [c]; nlinarith
        have hrR_ne : r / R ≠ 0 := (by linarith : 0 < r / R).ne'
        have hc_ne : c ≠ 0 := by dsimp [c]; norm_num
        field_simp [hden, hrR_ne, hc_ne, h1mp1.ne']
      rw [heq1]
      have hden_pos : 0 < c ^ 2 * (r / R) ^ 2 - c := by dsimp [c]; nlinarith
      have hden_ge : (117 / 200 : ℝ) * (r / R) ^ 2 ≤ c ^ 2 * (r / R) ^ 2 - c := by
        have hsq : 4 ≤ (r / R) ^ 2 := by nlinarith
        dsimp [c]; nlinarith
      calc (1 + c) / (c ^ 2 * (r / R) ^ 2 - c)
          ≤ (1 + c) / ((117 / 200 : ℝ) * (r / R) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (95 / 117 : ℝ) * (2 * R / r) ^ 2 := by
            dsimp [c]; field_simp [hr_pos.ne', hR.ne']; ring
    have hs_split : (s ^ (2 * n * q))⁻¹ = ((s ^ 2)⁻¹) ^ (n * q) := by
      rw [inv_pow, ← pow_mul]; congr 2; ring
    calc (s ^ (2 * n * q))⁻¹ * Real.exp _
        ≤ (s ^ (2 * n * q))⁻¹ * ((((1 - c) * (1 - p₁))⁻¹) ^ (1 / 2 : ℝ) * ((1 + c) / (1 - p₁)) ^ (n * q)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (((1 - c) * (1 - p₁))⁻¹) ^ (1 / 2 : ℝ) * ((s ^ (2 * n * q))⁻¹ * ((1 + c) / (1 - p₁)) ^ (n * q)) := by
          ring
      _ = (((1 - c) * (1 - p₁))⁻¹) ^ (1 / 2 : ℝ) * ((s ^ 2)⁻¹ * ((1 + c) / (1 - p₁))) ^ (n * q) := by
          rw [hs_split, ← mul_pow]
      _ ≤ 4 * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * q) :=
          mul_le_mul hsqrt_le4 (pow_le_pow_left₀ (by positivity) hratio_le _) (by positivity) (by norm_num)
  -- Final norm estimate on the shifted circle integral!
  calc |((m : ℂ) * ∫ t in (-Real.pi)..Real.pi, H ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re|
      ≤ ‖(m : ℂ) * ∫ t in (-Real.pi)..Real.pi, H ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ :=
        Complex.abs_re_le_norm _
    _ = (m : ℝ) * ‖∫ t in (-Real.pi)..Real.pi, H ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ := by
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ (m : ℝ) * (4 * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * q) * |Real.pi - (-Real.pi)|) := by
        refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hpt_bd t
    _ = 8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * q) := by
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]; ring

set_option maxHeartbeats 1200000 in
/-- Complete bound on the oscillatory disk integral `(1/2) ∫_{|z| ≤ T} ‖V‖ (P_k - 2/π) dA ≤ (423/1000) R`. -/
private lemma oscillatory_disk_integral_le {n k : ℕ} (hn : 256 ≤ n) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hsq : 4 * n ≤ k ^ 2) {Gk : ℂ[X]} (hGk : Gk.Monic) (hdGk : Gk.natDegree = n - k)
    (ξ : Fin (n - k) → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = Gk.roots)
    {R : ℝ} (hR : 0 < R) (hξR : ∀ j : Fin (n - k), ‖ξ j‖ ≤ R)
    {T : ℝ} (hT : 2 * R < T) :
    (1 / 2 : ℝ) * ∫ z in Metric.closedBall (0 : ℂ) T,
      ‖Gk.derivative.eval z / Gk.eval z‖ *
        (P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi) ≤
      (423 / 1000 : ℝ) * R := by
  let m : ℕ := n - k
  have hm : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ k := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : 0 < T := by linarith
  let f : ℂ → ℝ := fun z =>
    ‖Gk.derivative.eval z / Gk.eval z‖ *
      (P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi)
  have hP_cont : Continuous (P_k k) := by
    unfold P_k
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => Continuous.abs (by fun_prop))
  have hPk_le_one : ∀ v : ℝ, P_k k v ≤ 1 := fun v => by
    unfold P_k
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (k : ℝ)⁻¹ * ∑ j : Fin k, |Real.sin ((v + (j.1 : ℝ) * Real.pi) / (k : ℝ))|
        ≤ (k : ℝ)⁻¹ * ∑ _j : Fin k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Real.abs_sin_le_one _) (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hk_pos.ne']
  have hroots_zero : volume (Gk.roots.toFinset : Set ℂ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hV_ae : ∀ᵐ z : ℂ ∂volume, Gk.derivative.eval z / Gk.eval z = ∑ j : Fin m, (1 : ℂ) / (z - ξ j) := by
    filter_upwards [compl_mem_ae_iff.mpr hroots_zero] with z hz
    have hne : Gk.eval z ≠ 0 := by
      intro h0; apply hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hGk.ne_zero]; exact h0
    exact monic_logDeriv_eq_sum_roots hGk hdGk hξ hne
  have hinv_int_ball : ∀ r > 0, IntegrableOn (fun z : ℂ => ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖)
      (Metric.closedBall (0 : ℂ) r) ∧
      (∫ z in Metric.closedBall (0 : ℂ) r, ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) ≤ 2 * Real.pi * (m : ℝ) * r := by
    intro r hr
    have hterm : ∀ j : Fin m, IntegrableOn (fun z : ℂ => ‖(1 : ℂ) / (z - ξ j)‖) (Metric.closedBall (0 : ℂ) r) ∧
        (∫ z in Metric.closedBall (0 : ℂ) r, ‖(1 : ℂ) / (z - ξ j)‖) ≤ 2 * Real.pi * r := by
      intro j
      have heq : (fun z : ℂ => ‖(1 : ℂ) / (z - ξ j)‖) = (fun z : ℂ => ‖z - ξ j‖⁻¹) := by ext z; simp
      rw [heq]
      have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖z - ξ j‖⁻¹) ((volume : Measure ℂ).restrict (Metric.closedBall 0 r)) :=
        (((measurable_id.sub measurable_const).norm).inv).aestronglyMeasurable
      have hlint := lintegral_inv_norm_sub_closedBall_le (ξ j) hr
      have hfin : HasFiniteIntegral (fun z : ℂ => ‖z - ξ j‖⁻¹) ((volume : Measure ℂ).restrict (Metric.closedBall 0 r)) := by
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _))]
        exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
      refine ⟨⟨hmeas, hfin⟩, ?_⟩
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _)) hmeas]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    refine ⟨integrable_finsetSum _ fun j _ => (hterm j).1, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hterm j).1]
    calc _ ≤ ∑ _j : Fin m, (2 * Real.pi * r) := Finset.sum_le_sum fun j _ => (hterm j).2
      _ = 2 * Real.pi * (m : ℝ) * r := by simp; ring
  have hf_meas : Measurable f := by
    have hV_m : Measurable (fun z : ℂ => Gk.derivative.eval z / Gk.eval z) :=
      Gk.derivative.continuous.measurable.div Gk.continuous.measurable
    exact hV_m.norm.mul ((hP_cont.measurable.comp
      ((Complex.measurable_arg.comp Gk.continuous.measurable).neg.add
        (measurable_const.mul (Complex.measurable_arg.comp hV_m)))).sub measurable_const)
  have hf_int_ball : ∀ r > 0, IntegrableOn f (Metric.closedBall (0 : ℂ) r) := by
    intro r hr
    refine ((hinv_int_ball r hr).1.const_mul 2).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hV_ae] with z hz
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hP_bd : |P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi| ≤ 2 := by
      have h1 := P_k_nonneg k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)
      have h2 := hPk_le_one (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)
      have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
      have h3 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi.le
      have hpi0 : 0 ≤ 2 / Real.pi := by positivity
      rw [abs_le]; constructor <;> linarith
    have hV_le : ‖Gk.derivative.eval z / Gk.eval z‖ ≤ ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := by
      rw [hz]; exact norm_sum_le _ _
    calc ‖Gk.derivative.eval z / Gk.eval z‖ * |P_k k _ - 2 / Real.pi|
        ≤ (∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) * 2 := mul_le_mul hV_le hP_bd (abs_nonneg _) (by positivity)
      _ = 2 * ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := by ring
  -- Split `closedBall 0 T` into `closedBall 0 (2*R)` and `closedBall 0 T \ closedBall 0 (2*R)`
  let D_in : Set ℂ := Metric.closedBall (0 : ℂ) (2 * R)
  let D_out : Set ℂ := Metric.closedBall (0 : ℂ) T \ Metric.closedBall (0 : ℂ) (2 * R)
  have hsplit : (∫ z in Metric.closedBall (0 : ℂ) T, f z) = (∫ z in D_in, f z) + (∫ z in D_out, f z) := by
    have hu : Metric.closedBall (0 : ℂ) T = D_in ∪ D_out :=
      (Set.union_sdiff_cancel (Metric.closedBall_subset_closedBall hT.le)).symm
    have hd : Disjoint D_in D_out := disjoint_sdiff_self_right
    rw [hu, MeasureTheory.setIntegral_union hd (measurableSet_closedBall.diff measurableSet_closedBall)
      (hf_int_ball (2 * R) (by positivity)) ((hf_int_ball T hT_pos).mono_set Set.sdiff_subset)]
  -- Inner bound on `|z| ≤ 2 R`
  set α_k : ℝ := (1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))))⁻¹ - 2 / Real.pi
  have hα_nn : 0 ≤ α_k := by
    have h1 : P_k k (Real.pi / 2) ≤ (1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))))⁻¹ := P_k_le_inv_sin hk1 _
    have h2 : 2 / Real.pi ≤ (1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))))⁻¹ := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsin_le : Real.sin (Real.pi / (2 * (k : ℝ))) ≤ Real.pi / (2 * (k : ℝ)) :=
        Real.sin_le (by positivity)
      have hsin_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        rw [div_lt_iff₀ (by positivity)]
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [Real.pi_pos]
      have hinv := (inv_le_inv₀ (by positivity) hsin_pos).mpr hsin_le
      calc 2 / Real.pi = (1 / (k : ℝ)) * (Real.pi / (2 * (k : ℝ)))⁻¹ := by field_simp [hk_pos.ne', Real.pi_pos.ne']
        _ ≤ (1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
    linarith
  have hin_le : (1 / 2 : ℝ) * (∫ z in D_in, f z) ≤ 2 * Real.pi * (m : ℝ) * R * α_k := by
    have h1 : (∫ z in D_in, f z) ≤ ∫ z in D_in, α_k * ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := by
      refine MeasureTheory.integral_mono_ae (hf_int_ball (2 * R) (by positivity))
        ((hinv_int_ball (2 * R) (by positivity)).1.const_mul α_k) ?_
      filter_upwards [ae_restrict_of_ae hV_ae] with z hz
      dsimp [f]
      have hP_le : P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi ≤ α_k := by
        dsimp [α_k]; linarith [P_k_le_inv_sin hk1 (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)]
      have hV_le : ‖Gk.derivative.eval z / Gk.eval z‖ ≤ ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := by
        rw [hz]; exact norm_sum_le _ _
      calc ‖Gk.derivative.eval z / Gk.eval z‖ * (P_k k _ - 2 / Real.pi)
          ≤ ‖Gk.derivative.eval z / Gk.eval z‖ * α_k := mul_le_mul_of_nonneg_left hP_le (norm_nonneg _)
        _ ≤ (∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖) * α_k := mul_le_mul_of_nonneg_right hV_le hα_nn
        _ = α_k * ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := mul_comm _ _
    rw [MeasureTheory.integral_const_mul] at h1
    have h2 := (hinv_int_ball (2 * R) (by positivity)).2
    nlinarith [hα_nn]
  -- Outer bound on `2R < |z| ≤ T` using polar coordinates + Fourier series + `outer_mode_bound`!
  set β_k : ℝ := 2 / Real.pi - (1 / (k : ℝ)) * Real.cot (Real.pi / (2 * (k : ℝ)))
  have hout_le : (1 / 2 : ℝ) * (∫ z in D_out, f z) ≤
      2 * Real.pi * (m : ℝ) * R * (4 * β_k / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
    -- Express `∫ z in D_out, f z` in polar coordinates as `∫ r in (2R)..T, ∫ t in (-π)..π, r * f(r e^{it})`
    have hpolar : (∫ z in D_out, f z) =
        ∫ r in (2 * R)..T, ∫ t in (-Real.pi)..Real.pi,
          r * f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      have h1 := (Complex.integral_comp_polarCoord_symm (D_out.indicator f)).symm
      rw [MeasureTheory.integral_indicator (measurableSet_closedBall.diff measurableSet_closedBall)] at h1
      rw [h1]
      have hind_eq : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
          p.1 • D_out.indicator f (Complex.polarCoord.symm p) =
          (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun q : ℝ × ℝ => q.1 * f ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))) p := by
        intro p hp
        have hp1_pos : 0 < p.1 := hp.1
        have hp_symm : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
          simp [Complex.polarCoord_symm_apply, Complex.exp_ofReal_mul_I]
        have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [hp_symm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hmem_iff : Complex.polarCoord.symm p ∈ D_out ↔
            p ∈ Set.Ioc (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi := by
          have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
          simp only [D_out, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le,
            Set.mem_prod, Set.mem_Ioc, hp2, and_true]
          tauto
        by_cases hm_p : Complex.polarCoord.symm p ∈ D_out
        · rw [Set.indicator_of_mem hm_p, Set.indicator_of_mem (hmem_iff.mp hm_p), hp_symm, smul_eq_mul]
        · rw [Set.indicator_of_notMem hm_p, Set.indicator_of_notMem (mt hmem_iff.mpr hm_p), smul_zero]
      rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet hind_eq]
      have hsub_t : Set.Ioc (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
        intro p hp; exact ⟨lt_trans (by positivity) hp.1.1, hp.2⟩
      rw [MeasureTheory.setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
        Set.inter_eq_right.mpr hsub_t]
      -- Apply Fubini (`setIntegral_prod`) on `Ioc (2R) T ×ˢ Ioo (-π) π`
      have hint_prod : IntegrableOn
          (fun q : ℝ × ℝ => q.1 * f ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
          (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        have hfin_box : volume (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        have hmeas_q : AEStronglyMeasurable
            (fun q : ℝ × ℝ => q.1 * f ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
            ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
          (measurable_fst.mul (hf_meas.comp
            ((Complex.measurable_ofReal.comp measurable_fst).mul
              (Complex.continuous_exp.measurable.comp
                ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const))))).aestronglyMeasurable
        refine (integrableOn_const (C := 4 * (m : ℝ)) (hs := hfin_box.ne)).mono' hmeas_q ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with q hq
        have hq1 : 2 * R < q.1 := hq.1.1
        set z : ℂ := (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)
        have hz_norm : ‖z‖ = q.1 := by
          dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hGk_ne : Gk.eval z ≠ 0 := by
          have hcard : Gk.roots.card = Gk.natDegree := by
            rw [← hξ, Multiset.coe_card, List.length_ofFn, hdGk]
          have hprod_ms := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGk hcard
          have hP_eq : Gk = ∏ j : Fin m, (X - C (ξ j)) := by
            rw [← hprod_ms, ← hξ]
            have hmap : ((List.ofFn ξ : Multiset ℂ).map (fun a => X - C a)).prod =
                (List.ofFn (fun j : Fin m => X - C (ξ j))).prod := by
              rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]; rfl
            rw [hmap, List.prod_ofFn]
          rw [hP_eq, Polynomial.eval_prod]
          refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
          have := norm_sub_norm_le z (ξ j)
          rw [h0, norm_zero, hz_norm] at this; linarith [hξR j]
        have hV_le : ‖Gk.derivative.eval z / Gk.eval z‖ ≤ 2 * (m : ℝ) / q.1 := by
          rw [monic_logDeriv_eq_sum_roots hGk hdGk hξ hGk_ne]
          calc ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖
              ≤ ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin m, (2 / q.1) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_div, norm_one]
                have hdist : q.1 / 2 ≤ ‖z - ξ j‖ := by
                  have := norm_sub_norm_le z (ξ j); rw [hz_norm] at this; linarith [hξR j]
                rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
            _ = 2 * (m : ℝ) / q.1 := by simp; ring
        have hP_bd : |P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi| ≤ 2 := by
          have h1 := P_k_nonneg k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)
          have h2 := hPk_le_one (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)
          have h3 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
          have hpi0 : 0 ≤ 2 / Real.pi := by positivity
          rw [abs_le]; constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < q.1)]
        dsimp [f]
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        calc q.1 * (‖Gk.derivative.eval z / Gk.eval z‖ * |P_k k _ - 2 / Real.pi|)
            ≤ q.1 * ((2 * (m : ℝ) / q.1) * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hV_le hP_bd (abs_nonneg _) (div_nonneg (by positivity) (by linarith))) (by linarith)
          _ = 4 * (m : ℝ) := by field_simp [(by linarith : q.1 ≠ 0)]; ring
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
      rw [intervalIntegral.integral_of_le hT.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    -- For each `r ∈ [2R, T]`, swap `∫ t` and `∑' q` and apply `outer_mode_bound`!
    let c_coeff (q : ℕ) : ℝ := 4 / (Real.pi * (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))
    have hc_pos : ∀ q : ℕ, 0 < c_coeff q := fun q => by
      dsimp [c_coeff]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hq1sq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have hslice_r : ∀ r ∈ Set.Icc (2 * R) T,
        |∫ t in (-Real.pi)..Real.pi, r * f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))| ≤
        8 * Real.pi * (m : ℝ) * β_k * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      -- Pointwise HasSum on `t ∈ [-π, π]`
      let g_q (q : ℕ) (t : ℝ) : ℝ :=
        -c_coeff q * (r * ‖Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
          Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ *
          Real.cos (2 * ((q + 1 : ℕ) : ℝ) * (-(Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg +
            (k : ℝ) * (Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
              Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg)))
      have hg_sum : ∀ t : ℝ, HasSum (fun q : ℕ => g_q q t)
          (r * f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) := by
        intro t
        set z : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
        have h1 := (P_k_sub_two_div_pi_hasSum hk
          (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)).mul_left
          (r * ‖Gk.derivative.eval z / Gk.eval z‖)
        have hfn : (fun q : ℕ => r * ‖Gk.derivative.eval z / Gk.eval z‖ *
            (-(4 / (Real.pi * (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) *
              Real.cos (2 * ((q + 1 : ℕ) : ℝ) * (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)))) =
            (fun q : ℕ => g_q q t) := funext fun q => by dsimp [g_q, c_coeff, z]; ring
        have hs : r * ‖Gk.derivative.eval z / Gk.eval z‖ *
            (P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi) =
            r * f z := by dsimp [f]; ring
        rwa [hfn, hs] at h1
      -- Bound `‖g_q q t‖ ≤ c_coeff q * (2 * m)` uniformly in `t`!
      have hg_bd : ∀ q : ℕ, ∀ t : ℝ, ‖g_q q t‖ ≤ 2 * (m : ℝ) * c_coeff q := by
        intro q t
        set z : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
        have hz_norm : ‖z‖ = r := by
          dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hGk_ne : Gk.eval z ≠ 0 := by
          have hcard : Gk.roots.card = Gk.natDegree := by
            rw [← hξ, Multiset.coe_card, List.length_ofFn, hdGk]
          have hprod_ms := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGk hcard
          have hP_eq : Gk = ∏ j : Fin m, (X - C (ξ j)) := by
            rw [← hprod_ms, ← hξ]
            have hmap : ((List.ofFn ξ : Multiset ℂ).map (fun a => X - C a)).prod =
                (List.ofFn (fun j : Fin m => X - C (ξ j))).prod := by
              rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]; rfl
            rw [hmap, List.prod_ofFn]
          rw [hP_eq, Polynomial.eval_prod]
          refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
          have := norm_sub_norm_le z (ξ j)
          rw [h0, norm_zero, hz_norm] at this; linarith [hξR j, hr.1]
        have hrV_le : r * ‖Gk.derivative.eval z / Gk.eval z‖ ≤ 2 * (m : ℝ) := by
          rw [monic_logDeriv_eq_sum_roots hGk hdGk hξ hGk_ne]
          have h1 : ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖ ≤ 2 * (m : ℝ) / r := by
            calc _ ≤ ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := norm_sum_le _ _
              _ ≤ ∑ _j : Fin m, (2 / r) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [norm_div, norm_one]
                  have hdist : r / 2 ≤ ‖z - ξ j‖ := by
                    have := norm_sub_norm_le z (ξ j); rw [hz_norm] at this; linarith [hξR j, hr.1]
                  rw [div_le_div_iff₀ (by linarith) hr_pos]; linarith
              _ = 2 * (m : ℝ) / r := by simp; ring
          calc r * ‖∑ j : Fin m, (1 : ℂ) / (z - ξ j)‖ ≤ r * (2 * (m : ℝ) / r) :=
                mul_le_mul_of_nonneg_left h1 hr_pos.le
            _ = 2 * (m : ℝ) := by field_simp [hr_pos.ne']
        dsimp [g_q]
        rw [abs_mul, abs_neg, abs_of_pos (hc_pos q), abs_mul,
          abs_of_nonneg (mul_nonneg hr_pos.le (norm_nonneg _))]
        calc c_coeff q * (r * ‖Gk.derivative.eval z / Gk.eval z‖ * |Real.cos _|)
            ≤ c_coeff q * (2 * (m : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hrV_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
                (hc_pos q).le
          _ = 2 * (m : ℝ) * c_coeff q := by ring
      have hg_meas : ∀ q : ℕ, AEStronglyMeasurable (g_q q) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
        intro q
        have hV_m : Measurable (fun t : ℝ => Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
            Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
          (Gk.derivative.continuous.measurable.comp (by fun_prop)).div
            (Gk.continuous.measurable.comp (by fun_prop))
        have hG_m : Measurable (fun t : ℝ => Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :=
          Gk.continuous.measurable.comp (by fun_prop)
        exact (measurable_const.mul ((measurable_const.mul hV_m.norm).mul
          (Real.continuous_cos.measurable.comp (measurable_const.mul
            ((Complex.measurable_arg.comp hG_m).neg.add
              (measurable_const.mul (Complex.measurable_arg.comp hV_m))))))).aestronglyMeasurable
      have htsum_eq : (∫ t in (-Real.pi)..Real.pi, r * f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
          ∑' q : ℕ, ∫ t in (-Real.pi)..Real.pi, g_q q t := by
        have heq : (fun t : ℝ => r * f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
            (fun t : ℝ => ∑' q : ℕ, g_q q t) := funext fun t => (hg_sum t).tsum_eq.symm
        have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
        rw [heq, intervalIntegral.integral_of_le hpi_le]
        simp_rw [intervalIntegral.integral_of_le hpi_le]
        refine MeasureTheory.integral_tsum hg_meas ?_
        have hbound_int : ∀ q : ℕ, (∫⁻ t in Set.Ioc (-Real.pi) Real.pi, ‖g_q q t‖ₑ) ≤
            ENNReal.ofReal (4 * Real.pi * (m : ℝ) * c_coeff q) := by
          intro q
          calc (∫⁻ t in Set.Ioc (-Real.pi) Real.pi, ‖g_q q t‖ₑ)
              ≤ ∫⁻ _t in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (2 * (m : ℝ) * c_coeff q) := by
                refine MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hg_bd q t)
            _ = ENNReal.ofReal (2 * (m : ℝ) * c_coeff q) * volume (Set.Ioc (-Real.pi) Real.pi) :=
                MeasureTheory.setLIntegral_const _ _
            _ = ENNReal.ofReal (4 * Real.pi * (m : ℝ) * c_coeff q) := by
                rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hc_pos q).le)]
                congr 1; ring
        have htsum_le : (∑' q : ℕ, ∫⁻ t in Set.Ioc (-Real.pi) Real.pi, ‖g_q q t‖ₑ) ≤
            ENNReal.ofReal (4 * Real.pi * (m : ℝ) * β_k) := by
          calc _ ≤ ∑' q : ℕ, ENNReal.ofReal (4 * Real.pi * (m : ℝ) * c_coeff q) := ENNReal.tsum_le_tsum hbound_int
            _ = ENNReal.ofReal (∑' q : ℕ, 4 * Real.pi * (m : ℝ) * c_coeff q) :=
                (ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (by positivity) (hc_pos q).le)
                  ((beta_k_hasSum hk).summable.mul_left _)).symm
            _ = ENNReal.ofReal (4 * Real.pi * (m : ℝ) * β_k) := by
                rw [tsum_mul_left, (beta_k_hasSum hk).tsum_eq]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
      -- Bound each mode `q` via `outer_mode_bound`!
      have hmode_q : ∀ q : ℕ, |∫ t in (-Real.pi)..Real.pi, g_q q t| ≤
          c_coeff q * (8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n) := by
        intro q
        have hpull : (∫ t in (-Real.pi)..Real.pi, g_q q t) =
            -c_coeff q * ∫ t in (-Real.pi)..Real.pi,
              r * ‖Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
                Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ *
              Real.cos (2 * ((q + 1 : ℕ) : ℝ) * (-(Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg +
                (k : ℝ) * (Gk.derivative.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
                  Gk.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).arg)) :=
          intervalIntegral.integral_const_mul _ _
        rw [hpull, abs_mul, abs_neg, abs_of_pos (hc_pos q)]
        refine mul_le_mul_of_nonneg_left ?_ (hc_pos q).le
        have hmb := outer_mode_bound hm hk hGk hdGk ξ hξ hR hξR hr.1 (Nat.succ_pos q)
        have hkm : k + m = n := Nat.add_sub_of_le (by omega)
        rw [hkm] at hmb
        have hratio_le1 : (95 / 117 : ℝ) * (2 * R / r) ^ 2 ≤ 1 := by
          have h2Rr : 2 * R / r ≤ 1 := (div_le_one hr_pos).mpr hr.1
          have hsq1 : (2 * R / r) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ 2 * R / r by positivity]
          nlinarith
        have hpow_le : ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) ≤
            ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n :=
          pow_le_pow_of_le_one (by positivity) hratio_le1 (Nat.le_mul_of_pos_right n (Nat.succ_pos q))
        calc _ ≤ 8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) := hmb
          _ ≤ 8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      rw [htsum_eq]
      have hsumm_g : Summable (fun q : ℕ => ‖∫ t in (-Real.pi)..Real.pi, g_q q t‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun q => by simpa only [c_coeff, Real.norm_eq_abs] using hmode_q q)
          ((beta_k_hasSum hk).summable.mul_right _)
      calc |∑' q : ℕ, ∫ t in (-Real.pi)..Real.pi, g_q q t|
          = ‖∑' q : ℕ, ∫ t in (-Real.pi)..Real.pi, g_q q t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' q : ℕ, ‖∫ t in (-Real.pi)..Real.pi, g_q q t‖ := norm_tsum_le_tsum_norm hsumm_g
        _ ≤ ∑' q : ℕ, c_coeff q * (8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n) :=
            Summable.tsum_le_tsum (fun q => by simpa only [c_coeff, Real.norm_eq_abs] using hmode_q q)
              hsumm_g ((beta_k_hasSum hk).summable.mul_right _)
        _ = β_k * (8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n) := by
            rw [tsum_mul_right, (beta_k_hasSum hk).tsum_eq]
        _ = 8 * Real.pi * (m : ℝ) * β_k * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n := by ring
    -- Integrate `hslice_r` over `r ∈ [2R, T]`!
    have hβ_nn : 0 ≤ β_k := by
      dsimp [β_k]
      rw [← (beta_k_hasSum hk).tsum_eq]
      exact tsum_nonneg fun q => (hc_pos q).le
    have hrad_int : ∫ r in (2 * R)..T, ((2 * R / r) ^ 2) ^ n ≤ (2 * R) / (2 * (n : ℝ) - 1) := by
      have hpow_eq : ∀ r : ℝ, ((2 * R / r) ^ 2) ^ n = (2 * R) ^ (2 * n) * (r⁻¹) ^ (2 * n) := by
        intro r; rw [← pow_mul, div_pow, inv_pow, div_eq_mul_inv]
      simp_rw [hpow_eq, intervalIntegral.integral_const_mul]
      let F : ℝ → ℝ := fun r => -(2 * (n : ℝ) - 1)⁻¹ * (r⁻¹) ^ (2 * n - 1)
      have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by
        have h256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hF : ∀ r ∈ Set.uIcc (2 * R) T, HasDerivAt F ((r⁻¹) ^ (2 * n)) r := by
        intro r hr
        rw [Set.uIcc_of_le hT.le] at hr
        have hr_pos : 0 < r := by linarith [hr.1]
        have h1 : HasDerivAt (fun x : ℝ => (x⁻¹) ^ (2 * n - 1))
            (((2 * n - 1 : ℕ) : ℝ) * (r⁻¹) ^ (2 * n - 1 - 1) * (-(r ^ 2)⁻¹)) r :=
          (hasDerivAt_inv hr_pos.ne').pow (2 * n - 1)
        have h2 := h1.const_mul (-(2 * (n : ℝ) - 1)⁻¹)
        refine h2.congr_deriv ?_
        have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          have : 1 ≤ 2 * n := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        have hsub : 2 * n - 1 - 1 + 2 = 2 * n := by omega
        rw [hcast, mul_neg, ← inv_pow,
          show (-(2 * (n : ℝ) - 1)⁻¹) * -((2 * (n : ℝ) - 1) * (r⁻¹) ^ (2 * n - 1 - 1) * (r⁻¹) ^ 2) =
            ((2 * (n : ℝ) - 1)⁻¹ * (2 * (n : ℝ) - 1)) * ((r⁻¹) ^ (2 * n - 1 - 1) * (r⁻¹) ^ 2) by ring,
          inv_mul_cancel₀ h2n1_pos.ne', one_mul, ← pow_add, hsub]
      have hcont : ContinuousOn (fun r : ℝ => (r⁻¹) ^ (2 * n)) (Set.uIcc (2 * R) T) := by
        rw [Set.uIcc_of_le hT.le]
        exact ((continuousOn_inv₀ (G₀ := ℝ)).mono fun (r : ℝ) hr => (by linarith [hr.1] : r ≠ 0)).pow _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
      dsimp [F]
      have hT_nn : 0 ≤ (2 * (n : ℝ) - 1)⁻¹ * (T⁻¹) ^ (2 * n - 1) := by positivity
      have h2R_eq : (2 * R) ^ (2 * n) * ((2 * (n : ℝ) - 1)⁻¹ * ((2 * R)⁻¹) ^ (2 * n - 1)) =
          (2 * R) / (2 * (n : ℝ) - 1) := by
        have h2R_ne : 2 * R ≠ 0 := by positivity
        have hsplit_pow : (2 * R) ^ (2 * n) = (2 * R) * (2 * R) ^ (2 * n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hsplit_pow, inv_pow]
        field_simp [h2R_ne, h2n1_pos.ne']
      calc (2 * R) ^ (2 * n) * (-(2 * (n : ℝ) - 1)⁻¹ * (T⁻¹) ^ (2 * n - 1) -
              -(2 * (n : ℝ) - 1)⁻¹ * ((2 * R)⁻¹) ^ (2 * n - 1))
          ≤ (2 * R) ^ (2 * n) * ((2 * (n : ℝ) - 1)⁻¹ * ((2 * R)⁻¹) ^ (2 * n - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * R) / (2 * (n : ℝ) - 1) := h2R_eq
    have hRHS_int : IntervalIntegrable
        (fun r : ℝ => 8 * Real.pi * (m : ℝ) * β_k * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n)
        volume (2 * R) T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT.le]
      exact continuousOn_const.mul ((continuousOn_const.mul ((continuousOn_const.div (continuousOn_id (α := ℝ))
        fun (r : ℝ) hr => (by linarith [hr.1] : r ≠ 0)).pow 2)).pow n)
    have hLHS_int : IntervalIntegrable
        (fun r : ℝ => ∫ t in (-Real.pi)..Real.pi, r * f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        volume (2 * R) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      -- Directly from `hint_prod` via `Integrable.integral_prod_left`!
      have hfin_box : volume (Set.Ioc (2 * R) T ×ˢ Set.Ioc (-Real.pi) Real.pi) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hmeas_q : AEStronglyMeasurable
          (fun q : ℝ × ℝ => q.1 * f ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
          ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioc (2 * R) T ×ˢ Set.Ioc (-Real.pi) Real.pi)) :=
        (measurable_fst.mul (hf_meas.comp
          ((Complex.measurable_ofReal.comp measurable_fst).mul
            (Complex.continuous_exp.measurable.comp
              ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const))))).aestronglyMeasurable
      have hint_p : IntegrableOn
          (fun q : ℝ × ℝ => q.1 * f ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
          (Set.Ioc (2 * R) T ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
        refine (integrableOn_const (C := 4 * (m : ℝ)) (hs := hfin_box.ne)).mono' hmeas_q ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
        have hq1 : 2 * R < q.1 := hq.1.1
        set z : ℂ := (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)
        have hz_norm : ‖z‖ = q.1 := by
          dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hGk_ne : Gk.eval z ≠ 0 := by
          have hcard : Gk.roots.card = Gk.natDegree := by
            rw [← hξ, Multiset.coe_card, List.length_ofFn, hdGk]
          have hprod_ms := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGk hcard
          have hP_eq : Gk = ∏ j : Fin m, (X - C (ξ j)) := by
            rw [← hprod_ms, ← hξ]
            have hmap : ((List.ofFn ξ : Multiset ℂ).map (fun a => X - C a)).prod =
                (List.ofFn (fun j : Fin m => X - C (ξ j))).prod := by
              rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]; rfl
            rw [hmap, List.prod_ofFn]
          rw [hP_eq, Polynomial.eval_prod]
          refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
          have := norm_sub_norm_le z (ξ j)
          rw [h0, norm_zero, hz_norm] at this; linarith [hξR j]
        have hV_le : ‖Gk.derivative.eval z / Gk.eval z‖ ≤ 2 * (m : ℝ) / q.1 := by
          rw [monic_logDeriv_eq_sum_roots hGk hdGk hξ hGk_ne]
          calc _ ≤ ∑ j : Fin m, ‖(1 : ℂ) / (z - ξ j)‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin m, (2 / q.1) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_div, norm_one]
                have hdist : q.1 / 2 ≤ ‖z - ξ j‖ := by
                  have := norm_sub_norm_le z (ξ j); rw [hz_norm] at this; linarith [hξR j]
                rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
            _ = 2 * (m : ℝ) / q.1 := by simp; ring
        have hP_bd : |P_k k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg) - 2 / Real.pi| ≤ 2 := by
          have h1 := P_k_nonneg k (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)
          have h2 := hPk_le_one (-(Gk.eval z).arg + (k : ℝ) * (Gk.derivative.eval z / Gk.eval z).arg)
          have h3 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
          have hpi0 : 0 ≤ 2 / Real.pi := by positivity
          rw [abs_le]; constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < q.1)]
        dsimp [f]; rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        calc q.1 * (‖Gk.derivative.eval z / Gk.eval z‖ * |P_k k _ - 2 / Real.pi|)
            ≤ q.1 * ((2 * (m : ℝ) / q.1) * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hV_le hP_bd (abs_nonneg _) (div_nonneg (by positivity) (by linarith))) (by linarith)
          _ = 4 * (m : ℝ) := by field_simp [(by linarith : q.1 ≠ 0)]; ring
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_p
      simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      exact hint_p.integral_prod_left
    rw [hpolar]
    have hmono := intervalIntegral.integral_mono_on hT.le hLHS_int hRHS_int fun r hr =>
      le_trans (le_abs_self _) (hslice_r r hr)
    have hRHS_eval : (∫ r in (2 * R)..T, 8 * Real.pi * (m : ℝ) * β_k * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n) ≤
        8 * Real.pi * (m : ℝ) * β_k * (95 / 117 : ℝ) ^ n * ((2 * R) / (2 * (n : ℝ) - 1)) := by
      have heq : (fun r : ℝ => 8 * Real.pi * (m : ℝ) * β_k * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ n) =
          (fun r : ℝ => (8 * Real.pi * (m : ℝ) * β_k * (95 / 117 : ℝ) ^ n) * ((2 * R / r) ^ 2) ^ n) :=
        funext fun r => by rw [mul_pow]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hrad_int (by positivity)
    calc (1 / 2 : ℝ) * ∫ r in (2 * R)..T, ∫ t in (-Real.pi)..Real.pi, r * f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        ≤ (1 / 2 : ℝ) * (8 * Real.pi * (m : ℝ) * β_k * (95 / 117 : ℝ) ^ n * ((2 * R) / (2 * (n : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (hmono.trans hRHS_eval) (by norm_num)
      _ = 2 * Real.pi * (m : ℝ) * R * (4 * β_k / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by ring
  -- Combine inner + outer with `sampling_const`!
  rw [hsplit, mul_add]
  have hsc := sampling_const n k hn hk hkn hsq
  have hcomb : 2 * Real.pi * (m : ℝ) * R * α_k +
      2 * Real.pi * (m : ℝ) * R * (4 * β_k / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) =
      (2 * Real.pi * ((n - k : ℕ) : ℝ) *
        ((1 / (k : ℝ)) * (Real.sin (Real.pi / (2 * (k : ℝ))))⁻¹ - 2 / Real.pi +
          4 * (2 / Real.pi - (1 / (k : ℝ)) * Real.cot (Real.pi / (2 * (k : ℝ)))) / (2 * (n : ℝ) - 1) *
            (95 / 117 : ℝ) ^ n)) * R := by
    dsimp [m, α_k, β_k]; ring
  calc (1 / 2 : ℝ) * (∫ z in D_in, f z) + (1 / 2 : ℝ) * (∫ z in D_out, f z)
      ≤ 2 * Real.pi * (m : ℝ) * R * α_k +
        2 * Real.pi * (m : ℝ) * R * (4 * β_k / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := add_le_add hin_le hout_le
    _ = _ := hcomb
    _ ≤ (423 / 1000 : ℝ) * R := mul_le_mul_of_nonneg_right hsc hR.le

end Erdos114H1Proof

open Polynomial MeasureTheory Filter Set Complex Finset Erdos114H1Proof OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1
open scoped Topology ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.H1 := by
  intro n k hn hk hkn hsq G hG hdG hcG hDelta ξ hξ R hR hξR
  have hfin : ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j : Fin (n - k), ‖1 / (z - ξ j)‖) - ‖∑ j : Fin (n - k), (1 / (z - ξ j))‖)) < ⊤ :=
    energy_lintegral_lt_top ξ hR hξR
  refine ⟨hfin, ?_⟩
  -- Rewrite the LHS in terms of `energyIntegrand ξ`
  have hpi_toReal : ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)).toReal =
      (Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]
  change ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)).toReal ≤ _
  rw [hpi_toReal]
  -- Case 1: `R = 0` (all roots are `0`, energy integrand is identically `0`)
  by_cases hR0 : R = 0
  · subst hR0
    have hξ0 : ∀ j : Fin (n - k), ξ j = 0 := fun j =>
      norm_le_zero_iff.mp (hξR j)
    have hen0 : ∀ z : ℂ, energyIntegrand ξ z = 0 := by
      intro z
      unfold energyIntegrand
      simp only [hξ0, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [norm_mul, Complex.norm_natCast, sub_self]
    simp [hen0]
    norm_num
  -- Case 2: `0 < R` — pass to the limit `T = (N : ℝ) → ∞`!
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let Gk : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
  have hGk_props := monicIteratedDerivative_props (by omega : k < n) G hG hdG hcG
  have hGk : Gk.Monic := hGk_props.1
  have hdGk : Gk.natDegree = n - k := hGk_props.2.1
  obtain ⟨T₀, C, hT₀, hC, hbound_T⟩ := disk_energy_bound_of_large_T hn hk hkn hG hdG hcG ξ hξ
  have hΛ_le : ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (((n - k : ℕ) : ℝ) -
      (({x : ℝ | (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
        Gk.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) ≤
      (4 : ℝ) / 5 :=
    (lambda_k_le_delta hn hk hkn hG hdG hcG).trans hDelta
  have hbound_N : ∀ᶠ N : ℕ in atTop,
      (Real.pi)⁻¹ * (∫⁻ z in Metric.closedBall (0 : ℂ) (N : ℝ), ENNReal.ofReal (energyIntegrand ξ z)).toReal -
        C / (N : ℝ) ≤ (4 : ℝ) / 5 + (423 / 1000 : ℝ) * R := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max T₀ (2 * R + 1))
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hNR : max T₀ (2 * R + 1) < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
    have h1 := hbound_T (N : ℝ) (le_trans (le_max_left _ _) hNR.le)
    have h2 := oscillatory_disk_integral_le hn hk hkn hsq hGk hdGk ξ hξ hR_pos hξR (T := (N : ℝ))
      (by linarith [le_max_right T₀ (2 * R + 1)])
    linarith
  -- Monotone convergence of truncated disk integrals to the full planar integral as `N → ∞`!
  let F_seq : ℕ → ℂ → ℝ≥0∞ := fun N z =>
    (Metric.closedBall (0 : ℂ) (N : ℝ)).indicator (fun w => ENNReal.ofReal (energyIntegrand ξ w)) z
  have hF_meas : ∀ N : ℕ, Measurable (F_seq N) := fun N =>
    ((measurable_energyIntegrand ξ).ennreal_ofReal).indicator measurableSet_closedBall
  have hF_mono : Monotone F_seq := fun a b hab z => by
    dsimp [F_seq]
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (a : ℝ)
    · have hz' : z ∈ Metric.closedBall (0 : ℂ) (b : ℝ) :=
        Metric.closedBall_subset_closedBall (by exact_mod_cast hab) hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  have hmono_tend : Tendsto (fun N : ℕ => ∫⁻ z in Metric.closedBall (0 : ℂ) (N : ℝ),
      ENNReal.ofReal (energyIntegrand ξ z)) atTop
      (𝓝 (∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z))) := by
    have hrew : ∀ N : ℕ, (∫⁻ z in Metric.closedBall (0 : ℂ) (N : ℝ), ENNReal.ofReal (energyIntegrand ξ z)) =
        ∫⁻ z : ℂ, F_seq N z :=
      fun N => (MeasureTheory.lintegral_indicator measurableSet_closedBall _).symm
    simp_rw [hrew]
    have hsup : (∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)) = ⨆ N : ℕ, ∫⁻ z : ℂ, F_seq N z := by
      have hpt : (fun z : ℂ => ENNReal.ofReal (energyIntegrand ξ z)) = fun z => ⨆ N : ℕ, F_seq N z := by
        ext z
        refine le_antisymm ?_ (iSup_le fun N => by
          dsimp [F_seq]
          by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (N : ℝ)
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]; exact bot_le)
        obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
        have hz : z ∈ Metric.closedBall (0 : ℂ) (N : ℝ) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hN
        calc ENNReal.ofReal (energyIntegrand ξ z)
            = F_seq N z := by dsimp [F_seq]; rw [Set.indicator_of_mem hz]
          _ ≤ ⨆ M : ℕ, F_seq M z := le_iSup (fun M : ℕ => F_seq M z) N
      rw [hpt, MeasureTheory.lintegral_iSup hF_meas hF_mono]
    rw [hsup]
    exact tendsto_atTop_iSup fun a b hab => MeasureTheory.lintegral_mono (hF_mono hab)
  have hlt_top : (∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have h1 : (ENNReal.ofReal Real.pi)⁻¹ * ⊤ = ⊤ :=
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    have hfin' : (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z) < ⊤ := hfin
    rw [htop, h1] at hfin'
    exact lt_irrefl ⊤ hfin'
  have htend_toReal : Tendsto (fun N : ℕ =>
      (Real.pi)⁻¹ * (∫⁻ z in Metric.closedBall (0 : ℂ) (N : ℝ), ENNReal.ofReal (energyIntegrand ξ z)).toReal -
        C / (N : ℝ)) atTop
      (𝓝 ((Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal (energyIntegrand ξ z)).toReal - 0)) := by
    have h1 := (ENNReal.continuousAt_toReal hlt_top.ne).tendsto.comp hmono_tend
    have h2 : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) := by
      have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using hinv.const_mul C
    exact (h1.const_mul (Real.pi)⁻¹).sub h2
  rw [sub_zero] at htend_toReal
  exact le_of_tendsto htend_toReal hbound_N
