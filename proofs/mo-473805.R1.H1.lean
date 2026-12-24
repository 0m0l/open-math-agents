import OMAReductions.R_mo_473805_R1

/-!
# Upper bound for the L¹ mean of the von Mangoldt exponential sum

Let `S(α) = ∑_{n=1}^{N} Λ(n) e(nα)` and `t = √(N log N)` (`N ≥ 2`).

* Pointwise, `|S| ≤ t/2 + |S|²/(2t)`, since `(|S| - t)² ≥ 0`.
* Orthogonality: `∫₀¹ e(kα) dα = [k = 0]` for `k ∈ ℤ`, so `∫₀¹ |S|² = ∑ Λ(n)²` (Parseval).
* `∑ Λ(n)² ≤ log N · ψ(N) ≤ (log 4 + 4) N log N` (`Chebyshev.psi_le_const_mul_self`).

So `∫₀¹ |S| ≤ t/2 + (log 4 + 4) t / 2 = ((5 + log 4)/2) · √(N log N)`.
-/

namespace OMA.Mo473805H1

open Complex Finset

/-- `∫₀¹ e(kα) dα = [k = 0]`. -/
lemma integral_e (k : ℤ) :
    (∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    calc (∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (k : ℂ)))
        = ∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
          congr 1; ext α; congr 1; ring
      _ = 0 := by rw [h, h1]; simp

lemma cont_e (c : ℂ) (m : ℕ) :
    Continuous fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (m : ℂ)) * c := by
  fun_prop

/-- Parseval for a finite exponential sum. -/
lemma l2 (a : ℕ → ℂ) (s : Finset ℕ) :
    (∫ α in (0 : ℝ)..1,
      ‖∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))‖ ^ 2) =
      ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have key : ∀ α : ℝ,
      ((‖∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) := by
    intro α
    rw [show ((‖∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))‖ ^ 2 : ℝ) : ℂ)
        = (∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))) *
          (starRingEnd ℂ) (∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ)))
        by rw [RCLike.mul_conj]; push_cast; rfl]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ)) =
        -(2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ)) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [this]
    have e : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (m : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]; ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [key]
  have hint : ∀ m n : ℕ, IntervalIntegrable (fun α : ℝ => (a m * (starRingEnd ℂ) (a n)) *
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)))
      MeasureTheory.volume 0 1 := by
    intro m n
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun m _ => by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun n _ => by fun_prop)]
  simp_rw [intervalIntegral.integral_finsetSum (fun n _ => hint _ n),
    intervalIntegral.integral_const_mul, integral_e]
  push_cast
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single m]
  · simp [RCLike.mul_conj]
  · intro n _ hnm
    have : ((m : ℤ) - (n : ℤ)) ≠ 0 := by
      intro h; apply hnm; omega
    simp [this]
  · intro h; exact absurd hm h

lemma sum_vonMangoldt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  have e : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    all_goals (try congr 1)
  linarith

lemma sum_sq_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ^ 2 ≤
      (Real.log 4 + 4) * (N * Real.log N) := by
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.log N := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
          refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
          have hn' := (Finset.mem_Icc.mp hn)
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn'.1
          exact Real.log_le_log (by linarith) (by exact_mod_cast hn'.2)
        rw [Complex.norm_real, Real.norm_of_nonneg h0, sq]
        exact mul_le_mul_of_nonneg_left h1 h0
    _ = (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) * Real.log N := by
        rw [Finset.sum_mul]
    _ ≤ ((Real.log 4 + 4) * N) * Real.log N :=
        mul_le_mul_of_nonneg_right (sum_vonMangoldt_le N) hlogN
    _ = (Real.log 4 + 4) * (N * Real.log N) := by ring

theorem upper : OMA.R_mo_473805_R1.H1 := by
  set K : ℝ := Real.log 4 + 4 with hK
  have hKpos : 0 < K := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  refine ⟨(1 + K) / 2, by linarith, 2, fun N hN => ?_⟩
  set t : ℝ := Real.sqrt (N * Real.log N) with ht
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hprod : 0 < (N : ℝ) * Real.log N := mul_pos (by linarith) hlog
  have htpos : 0 < t := Real.sqrt_pos.mpr hprod
  have ht2 : t ^ 2 = N * Real.log N := Real.sq_sqrt hprod.le
  set S : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (n : ℂ)) with hS
  have hSc : Continuous S := continuous_finsetSum _ fun n _ => by fun_prop
  have hpt : ∀ α : ℝ, ‖S α‖ ≤ t / 2 + ‖S α‖ ^ 2 / (2 * t) := by
    intro α
    have h := sq_nonneg (‖S α‖ - t)
    rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have hI2 : (∫ α in (0 : ℝ)..1, ‖S α‖ ^ 2) ≤ K * t ^ 2 := by
    rw [hS, l2, ht2]
    exact sum_sq_le N
  have hmono : OMA.S_mo_473805.L1Mean N ≤ ∫ α in (0 : ℝ)..1, (t / 2 + ‖S α‖ ^ 2 / (2 * t)) := by
    unfold OMA.S_mo_473805.L1Mean
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (continuous_norm.comp hSc).intervalIntegrable _ _
    · exact (continuous_const.add (((continuous_norm.comp hSc).pow 2).div_const _)).intervalIntegrable _ _
    · intro α _; exact hpt α
  have hcalc : (∫ α in (0 : ℝ)..1, (t / 2 + ‖S α‖ ^ 2 / (2 * t))) =
      t / 2 + (∫ α in (0 : ℝ)..1, ‖S α‖ ^ 2) / (2 * t) := by
    have hi : IntervalIntegrable (fun α => ‖S α‖ ^ 2 / (2 * t)) MeasureTheory.volume 0 1 :=
      (((continuous_norm.comp hSc).pow 2).div_const _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_div]
    simp
  rw [hcalc] at hmono
  have : (∫ α in (0 : ℝ)..1, ‖S α‖ ^ 2) / (2 * t) ≤ K * t / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc OMA.S_mo_473805.L1Mean N ≤ t / 2 + (∫ α in (0 : ℝ)..1, ‖S α‖ ^ 2) / (2 * t) := hmono
    _ ≤ t / 2 + K * t / 2 := by linarith
    _ = (1 + K) / 2 * t := by ring

end OMA.Mo473805H1

theorem OMA.solution : OMA.R_mo_473805_R1.H1 := OMA.Mo473805H1.upper
