import OMAStatements.S_oeis_a016054
import Mathlib

open Filter Topology OMA.S_oeis_a016054

private lemma four_pow_form (k : ℕ) : ∃ m : ℕ, 4 ^ k = 3 * m + 1 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨4 * m + 1, by rw [pow_succ, hm]; ring⟩

private lemma only_five (v p : ℕ) (hvp : v.Prime) (hp : p.Prime)
    (hv : (v : ℤ) = repunit 4 p) : v = 5 := by
  by_cases h2 : p = 2
  · subst h2
    unfold repunit at hv
    norm_num at hv
    exact_mod_cast hv
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    subst hk
    have hk1 : 1 ≤ k := by
      have := hp.two_le
      omega
    obtain ⟨m, hm⟩ := four_pow_form k
    have h4 : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    rw [pow_one] at h4
    have hm1 : 1 ≤ m := by omega
    have hz : (4 : ℤ) ^ k = 3 * (m : ℤ) + 1 := by exact_mod_cast hm
    have hr : repunit 4 (2 * k + 1) = (6 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) := by
      unfold repunit
      have e : (4 : ℤ) ^ (2 * k + 1) - 1
          = (4 - 1) * ((6 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1)) := by
        rw [pow_succ, pow_mul', hz]
        ring
      rw [e]
      exact mul_div_cancel_left₀ _ (by norm_num)
    have hn : v = (6 * m + 1) * (2 * m + 1) := by exact_mod_cast (hv.trans hr)
    rw [hn] at hvp
    exact absurd hvp (Nat.not_prime_mul (by omega) (by omega))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a016054.main) := by
  intro h
  have h5 : 5 ∈ primeValues 4 :=
    ⟨by norm_num, 2, Nat.prime_two, Or.inl (by norm_num), by norm_num [repunit]⟩
  have hsub : primeValues 4 = {5} := by
    ext v
    constructor
    · rintro ⟨hvp, p, hp, -, hv⟩
      exact Set.mem_singleton_iff.mpr (only_five v p hvp hp hv)
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      rw [hv]
      exact h5
  have h4 := h 4 (by decide) ⟨5, h5⟩
  have hn : (4 : ℤ).natAbs = 4 := rfl
  simp only [hn, Nat.cast_ofNat] at h4
  have hl : Tendsto (fun x : ℝ => Real.logb 4 x) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 4))
  have hd : Tendsto (fun x : ℝ => (Real.logb 4 (Real.logb 4 x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hl.comp hl)
  have h0 : Tendsto (fun x : ℝ => (primeCount 4 x : ℝ) / Real.logb 4 (Real.logb 4 x))
      atTop (𝓝 0) := by
    refine hd.congr' ?_
    filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx
    have hs : primeValues 4 ∩ {v : ℕ | (v : ℝ) ≤ x} = {5} := by
      rw [hsub]
      exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (by simpa using hx))
    have hc : primeCount 4 x = 1 := by
      unfold primeCount
      rw [hs, Set.ncard_singleton]
    rw [hc, Nat.cast_one, one_div]
  have heq := tendsto_nhds_unique h4 h0
  exact (Real.exp_pos _).ne' heq
