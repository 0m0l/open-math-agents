import OMAStatements.S_mo_415025
import Mathlib

private lemma sum_mul_fact :
    ∀ N : ℕ, 1 ≤ N → (∑ n ∈ Finset.range N, n * n.factorial) + 1 = N.factorial := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    linarith

private lemma sum_fact_mul_sq_add_one :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.range N, n.factorial * (n ^ 2 + 1) = (N - 1) * N.factorial + 1 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
    rw [hsub]
    have hsubN : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    zify [hN]
    ring

private lemma pow_dvd_factorial_mul (p : ℕ) (hp0 : p ≠ 0) : ∀ k : ℕ, p ^ k ∣ (p * k).factorial := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < p * (k + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos k)
    have hle : p * k ≤ p * (k + 1) - 1 := by
      have : p * (k + 1) = p * k + p := by ring
      omega
    have hd1 : p ^ k ∣ (p * (k + 1) - 1).factorial :=
      dvd_trans ih (Nat.factorial_dvd_factorial hle)
    have hd2 : p ∣ p * (k + 1) := dvd_mul_right p (k + 1)
    have hfac : (p * (k + 1)).factorial = (p * (k + 1)) * (p * (k + 1) - 1).factorial :=
      (Nat.mul_factorial_pred hpos.ne').symm
    rw [hfac, pow_succ']
    exact mul_dvd_mul hd2 hd1

private lemma padic_norm_nat_le_one (p : ℕ) [Fact p.Prime] (q : ℕ) :
    ‖(q : ℚ_[p])‖ ≤ 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

private lemma tendsto_factorial_padic (p : ℕ) [hp : Fact p.Prime] :
    Filter.Tendsto (fun N : ℕ => (N.factorial : ℚ_[p])) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hinv_nn : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have htend : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨k, hk⟩ := htend ε hε
  refine ⟨p * k, fun N hN => ?_⟩
  have hdvd : p ^ k ∣ N.factorial :=
    dvd_trans (pow_dvd_factorial_mul p hp.out.ne_zero k) (Nat.factorial_dvd_factorial hN)
  obtain ⟨q, hq⟩ := hdvd
  rw [dist_zero_right, hq, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p]
  have hq1 : ‖(q : ℚ_[p])‖ ≤ 1 := padic_norm_nat_le_one p q
  have hle : ((p : ℝ)⁻¹) ^ k * ‖(q : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    calc ((p : ℝ)⁻¹) ^ k * ‖(q : ℚ_[p])‖
        ≤ ((p : ℝ)⁻¹) ^ k * 1 := mul_le_mul_of_nonneg_left hq1 (pow_nonneg hinv_nn k)
      _ = ((p : ℝ)⁻¹) ^ k := mul_one _
  have hlt := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hinv_nn k)] at hlt
  exact lt_of_le_of_lt hle hlt

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p hp
  have hfac := tendsto_factorial_padic p
  constructor
  · have heq : (fun N : ℕ => ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])) =ᶠ[Filter.atTop]
        (fun N : ℕ => (N.factorial : ℚ_[p]) - 1) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have h := congrArg (fun m : ℕ => (m : ℚ_[p])) (sum_mul_fact N hN)
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at h
      exact eq_sub_of_add_eq h
    have hlim : Filter.Tendsto (fun N : ℕ => (N.factorial : ℚ_[p]) - 1) Filter.atTop (nhds (-1)) := by
      simpa using hfac.sub tendsto_const_nhds
    exact hlim.congr' heq.symm
  · have hmul : Filter.Tendsto (fun N : ℕ => (((N - 1 : ℕ) : ℚ_[p]) * (N.factorial : ℚ_[p])))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hfac ⊢
      intro ε hε
      obtain ⟨M, hM⟩ := hfac ε hε
      refine ⟨M, fun N hN => ?_⟩
      rw [dist_zero_right, norm_mul]
      have h1 : ‖((N - 1 : ℕ) : ℚ_[p])‖ ≤ 1 := padic_norm_nat_le_one p (N - 1)
      have h2 := hM N hN
      rw [dist_zero_right] at h2
      calc ‖((N - 1 : ℕ) : ℚ_[p])‖ * ‖(N.factorial : ℚ_[p])‖
          ≤ 1 * ‖(N.factorial : ℚ_[p])‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖(N.factorial : ℚ_[p])‖ := one_mul _
        _ < ε := h2
    have heq : (fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])) =ᶠ[Filter.atTop]
        (fun N : ℕ => ((N - 1 : ℕ) : ℚ_[p]) * (N.factorial : ℚ_[p]) + 1) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have h := congrArg (fun m : ℕ => (m : ℚ_[p])) (sum_fact_mul_sq_add_one N hN)
      simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
    have hlim : Filter.Tendsto
        (fun N : ℕ => ((N - 1 : ℕ) : ℚ_[p]) * (N.factorial : ℚ_[p]) + 1)
        Filter.atTop (nhds 1) := by
      simpa using hmul.add tendsto_const_nhds
    exact hlim.congr' heq.symm
