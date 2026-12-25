import OMAReductions.R_mo_473805_R1
import Mathlib

-- Credit: @pankajarm
-- Classical upper bound in Vaughan's question, https://mathoverflow.net/questions/473805.
-- Statement by Sudharsan Rajendiran, reduction by @green1052 (PR #295378).
-- Integrating over a full period kills every off-diagonal term in the square.
-- The diagonal costs at most log N times Chebyshev's psi function.

open ArithmeticFunction MeasureTheory
open scoped ComplexConjugate

private noncomputable def wave (n : ℕ) (x : ℝ) : ℂ :=
  (vonMangoldt n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))

private lemma wave_cont (n : ℕ) : Continuous (wave n) := by
  unfold wave
  fun_prop

private lemma pair_integral (n m : ℕ) :
    (∫ x in (0 : ℝ)..1, wave n x * conj (wave m x)) =
      if m = n then (vonMangoldt n : ℂ) ^ 2 else 0 := by
  let c : ℂ := ((n : ℂ) - m) * (2 * Real.pi * Complex.I)
  have eq (x : ℝ) : wave n x * conj (wave m x) =
      ((vonMangoldt n : ℂ) * vonMangoldt m) * Complex.exp (c * x) := by
    simp only [wave, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, map_natCast, map_ofNat]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    dsimp [c]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst m
    simp [c, intervalIntegral.integral_const, sq]
  · have hc : c ≠ 0 := by
      have hnm : (n : ℂ) ≠ m := by exact_mod_cast Ne.symm h
      exact mul_ne_zero (sub_ne_zero.mpr hnm)
        (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have he : Complex.exp c = 1 := by
      simpa [c] using Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - m)
    rw [integral_exp_mul_complex hc]
    simp [he]

private lemma diagonal (s : Finset ℕ) :
    (∫ x in (0 : ℝ)..1, ‖∑ n ∈ s, wave n x‖ ^ 2) = ∑ n ∈ s, vonMangoldt n ^ 2 := by
  have cont (n m : ℕ) : Continuous (fun x => wave n x * conj (wave m x)) :=
    (wave_cont n).mul (wave_cont m).star
  have expand (x : ℝ) : ((‖∑ n ∈ s, wave n x‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, wave n x * conj (wave m x) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous_finsetSum s (fun m _ => cont n m)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ => (cont n m).intervalIntegrable _ _)]
  simp [pair_integral, hn]

-- Variance on an interval of length one is nonnegative.
private lemma mean_sq (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, f x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  let a := ∫ x in (0 : ℝ)..1, f x
  have h : (∫ x in (0 : ℝ)..1, (2 * a) * f x) ≤
      ∫ x in (0 : ℝ)..1, f x ^ 2 + a ^ 2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul hf).intervalIntegrable _ _)
      (((hf.pow 2).add continuous_const).intervalIntegrable _ _)
    intro x _
    change 2 * a * f x ≤ f x ^ 2 + a ^ 2
    nlinarith [sq_nonneg (f x - a)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (f := fun x => f x ^ 2) (g := fun _ => a ^ 2)
    ((hf.pow 2).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul] at h
  change 2 * a * a ≤ _ + a ^ 2 at h
  change a ^ 2 ≤ _
  linarith

private lemma weights (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, vonMangoldt n ^ 2) ≤
      (Real.log 4 + 4) * (N * Real.log N) := by
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpsi : (∑ n ∈ Finset.Icc 1 N, vonMangoldt n) = Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    have hset : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hset]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, vonMangoldt n * Real.log N := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast h2)))
        vonMangoldt_nonneg
    _ = Chebyshev.psi N * Real.log N := by rw [← Finset.sum_mul, hpsi]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (by positivity)) hlog

theorem OMA.solution : OMA.R_mo_473805_R1.H1 := by
  have hp : 0 < Real.log 4 + 4 := by positivity
  refine ⟨Real.sqrt (Real.log 4 + 4), Real.sqrt_pos.mpr hp, 1, fun N hN => ?_⟩
  rw [← Real.sqrt_mul hp.le]
  apply Real.le_sqrt_of_sq_le
  let s := Finset.Icc 1 N
  exact (mean_sq (fun x => ‖∑ n ∈ s, wave n x‖)
    (continuous_finsetSum s (fun n _ => wave_cont n)).norm).trans
      ((diagonal s).le.trans (weights N hN))
