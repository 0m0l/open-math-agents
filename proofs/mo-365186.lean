import OMAStatements.S_mo_365186
import Mathlib

namespace OMA_H_S
open OMA.S_mo_365186 Real

lemma d1 (c x : ℝ) (t : ℝ) : deriv (fun s => Real.sin (π * s) * x) t = π * Real.cos (π * t) * x := by
  have h : HasDerivAt (fun s => Real.sin (π * s) * x) (Real.cos (π * t) * (π * 1) * x) t :=
    (((hasDerivAt_id t).const_mul π).sin).mul_const x
  rw [h.deriv]; ring

lemma d2 (t : ℝ) : deriv (fun s => Real.cos (π * s)) t = -(π * Real.sin (π * t)) := by
  have h : HasDerivAt (fun s => Real.cos (π * s)) (-Real.sin (π * t) * (π * 1)) t :=
    ((hasDerivAt_id t).const_mul π).cos
  rw [h.deriv]; ring

lemma sq_mul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : sqNorm (fun i => c * v i) = c^2 * sqNorm v := by
  unfold sqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma intcos (j : ℕ) (hj : 1 ≤ j) : (∫ t in (0:ℝ)..1, Real.cos (2 * ((j:ℝ) * π * t))) = 0 := by
  have hc : (2 * ((j:ℝ) * π)) ≠ 0 := by
    have : (0:ℝ) < j := by exact_mod_cast hj
    positivity
  have : (fun t : ℝ => Real.cos (2 * ((j:ℝ) * π * t))) = fun t => Real.cos ((2 * ((j:ℝ) * π)) * t) := by
    funext t; ring_nf
  rw [this, intervalIntegral.integral_comp_mul_left (f := Real.cos) hc, integral_cos]
  have : Real.sin (2 * ((j:ℝ) * π) * 1) = 0 := by
    have h := Real.sin_nat_mul_pi (2*j)
    push_cast at h
    rw [← h]; ring_nf
  rw [this]; simp

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_365186.main := by
  open OMA.S_mo_365186 OMA_H_S Real in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n v w hv
    have speed : ∀ t : ℝ, sqNorm (fun i => deriv (fun s => (greatSemi v s).1 i) t) + (deriv (fun s => (greatSemi v s).2) t) ^ 2 = π ^ 2 := by
      intro t
      simp only [greatSemi]
      simp only [d1 0, d2]
      rw [sq_mul, hv]
      linear_combination π^2 * Real.sin_sq_add_cos_sq (π * t)
    refine ⟨?_, ?_, ?_, speed, ?_, ?_⟩
    · intro t
      simp only [greatSemi]
      rw [sq_mul, hv]
      linear_combination Real.sin_sq_add_cos_sq (π * t)
    · unfold greatSemi
      refine Prod.ext ?_ ?_
      · funext i; simp
      · simp
    · unfold greatSemi
      refine Prod.ext ?_ ?_
      · funext i; simp
      · simp
    · simp only [speed]
      simp
      try ring
    · intro h
      funext i
      have := congrArg (fun p => p.1 i) (congrFun h (1/2))
      simpa [greatSemi, ← div_eq_mul_inv] using this
  · intro n α v hα hv hαc hvc hn h0 h1
    have orth : ∀ t, ∑ i, v t i * deriv (fun s => v s i) t = 0 := by
      intro t
      have h : HasDerivAt (fun s => ∑ i, (v s i)^2) (∑ i, 2 * v t i * deriv (fun s => v s i) t) t := by
        apply HasDerivAt.fun_sum
        intro i _
        have := ((hv i t).hasDerivAt).fun_pow 2
        simpa using this
      have e : (fun s => ∑ i, (v s i)^2) = fun _ => (1:ℝ) := by
        funext s; exact hn s
      rw [e] at h
      have := h.unique (hasDerivAt_const t (1:ℝ))
      simp only [mul_assoc, ← Finset.mul_sum] at this
      linarith
    refine ⟨?_, ?_⟩
    · intro t
      have a : ∀ i, deriv (fun s => Real.sin (α s) * v s i) t = Real.cos (α t) * deriv α t * v t i + Real.sin (α t) * deriv (fun s => v s i) t := by
        intro i
        exact ((hα t).hasDerivAt.sin.mul (hv i t).hasDerivAt).deriv
      have b : deriv (fun s => Real.cos (α s)) t = -Real.sin (α t) * deriv α t :=
        (hα t).hasDerivAt.cos.deriv
      have c : sqNorm (fun i => deriv (fun s => Real.sin (α s) * v s i) t)
          = (Real.cos (α t) * deriv α t)^2 * sqNorm (v t) + (Real.sin (α t))^2 * sqNorm (fun i => deriv (fun s => v s i) t)
            + 2 * (Real.cos (α t) * deriv α t) * Real.sin (α t) * ∑ i, v t i * deriv (fun s => v s i) t := by
        unfold sqNorm
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [a i]; ring
      rw [c, b, hn, orth]
      linear_combination (deriv α t)^2 * Real.sin_sq_add_cos_sq (α t)
    · have c1 : Continuous (fun t => sqNorm (fun i => deriv (fun s => v s i) t)) := by
        unfold sqNorm
        exact continuous_finset_sum _ (fun i _ => (hvc i).pow 2)
      have cα := hα.continuous
      have ftc : (∫ t in (0:ℝ)..1, deriv α t) = π := by
        rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hα x) (hαc.intervalIntegrable _ _), h0, h1, sub_zero]
      have low : (∫ t in (0:ℝ)..1, (π * deriv α t - π^2/2)) = π^2/2 := by
        rw [intervalIntegral.integral_sub ((hαc.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, ftc]
        simp; ring
      refine low.symm.le.trans (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_)
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro t _
        have : 0 ≤ (Real.sin (α t))^2 * sqNorm (fun i => deriv (fun s => v s i) t) :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        nlinarith [sq_nonneg (deriv α t - π)]
  · intro k m hk hm
    have key : (∫ t in (0 : ℝ)..1, (((m : ℝ) * π * Real.cos ((m : ℝ) * π * t)) ^ 2 - ((k : ℝ) * π) ^ 2 * (Real.sin ((m : ℝ) * π * t)) ^ 2)) = π ^ 2 / 2 * ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
      have e : (fun t : ℝ => ((m : ℝ) * π * Real.cos ((m : ℝ) * π * t)) ^ 2 - ((k : ℝ) * π) ^ 2 * (Real.sin ((m : ℝ) * π * t)) ^ 2)
          = fun t => π ^ 2 / 2 * ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) + (π^2/2 * ((m:ℝ)^2 + (k:ℝ)^2)) * Real.cos (2 * ((m:ℝ) * π * t)) := by
        funext t
        rw [mul_pow _ (Real.cos _), Real.sin_sq, Real.cos_two_mul]
        ring
      rw [e, intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul (π^2/2 * ((m:ℝ)^2 + (k:ℝ)^2)), intcos m hm]
      simp
    refine ⟨key, ?_⟩
    rw [key]
    have p : (0:ℝ) < π^2/2 := by positivity
    constructor
    · intro h
      have : (m:ℝ)^2 < (k:ℝ)^2 := by
        by_contra hc
        have := mul_nonneg p.le (sub_nonneg.2 (not_lt.1 hc))
        linarith
      have := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg k) this
      exact_mod_cast this
    · intro h
      have h' : (m:ℝ) < k := by exact_mod_cast h
      have : (m:ℝ)^2 < (k:ℝ)^2 := pow_lt_pow_left₀ h' (Nat.cast_nonneg m) two_ne_zero
      exact mul_neg_of_pos_of_neg p (by linarith)
  · intro n k hn hk
    refine ⟨by simp, ?_⟩
    exact Nat.le_mul_of_pos_left _ (by omega)
