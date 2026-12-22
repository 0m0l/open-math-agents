import OMAStatements.S_oeis_a345096
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace OMA.P_oeis_a345096

open Finset Filter Topology OMA.S_oeis_a345096

private lemma ib (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : 1 ≤ i) : i * k ≤ k ^ i := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [pow_succ, Nat.add_mul, one_mul]
    have : 2 * (i * k) ≤ (i * k) * k := by nlinarith [Nat.mul_le_mul_left (i * k) hk]
    have : k ≤ i * k := by simpa using Nat.mul_le_mul_right k hi
    exact le_trans (by omega : i * k + k ≤ (i * k) * k) (Nat.mul_le_mul_right k ih)

private lemma sol : type_of% @main := by
  let pw n k := (Icc 1 k).filter fun i => k ^ i ∣ n
  let tr n := ∑ k ∈ Icc 1 n, k
  have se n k i (hk : 0 < k) : summand n k i = 1 + if k ^ i ∣ n then k - 1 else 0 := by
    have hm' : (((k ^ i : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast pow_ne_zero i hk.ne'
    unfold summand; dsimp
    by_cases hd : k ^ i ∣ n
    · obtain ⟨t, ht⟩ := hd
      rw [if_pos ⟨t, ht⟩, show (n : ℚ) / (k ^ i : ℕ) = t from (div_eq_iff hm').2 (by rw [mul_comm]; exact_mod_cast ht)]
      simp; omega
    · have hq : (n : ℚ) / (k ^ i : ℕ) ∉ Set.range (Int.cast : ℤ → ℚ) := fun ⟨z, hz⟩ =>
        hd (Int.natCast_dvd_natCast.1 ⟨z, by rw [mul_comm]; exact_mod_cast (div_eq_iff hm').1 hz.symm⟩)
      rw [if_neg hd, (Int.ceil_eq_floor_add_one_iff_notMem _).2 hq]; simp
  have bds n (hn : 0 < n) : tr n ≤ value n ∧ value n ≤ tr n + 2 * (Nat.sqrt n + 1) * n := by
    have hs : value n = tr n + ∑ k ∈ Icc 1 n, (pw n k).card * (k - 1) := by
      unfold value tr; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => by simp_rw [se n k _ (Finset.mem_Icc.1 hk).1]; rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [pw]
    have eb {k} (hk : 0 < k) : (pw n k).card * (k - 1) ≤ if k ∈ n.divisors then n else 0 := by
      by_cases hd : k ∈ n.divisors
      · rw [if_pos hd]; by_cases h1 : k = 1; · simp [h1]
        have hc := Finset.card_le_card (show pw n k ⊆ Icc 1 (n / k) from fun i hi => by
          obtain ⟨hi', hdiv⟩ := Finset.mem_filter.1 hi; have h1' := (Finset.mem_Icc.1 hi').1
          exact Finset.mem_Icc.2 ⟨h1', (Nat.le_div_iff_mul_le hk).2 ((ib k (by omega) i h1').trans (Nat.le_of_dvd hn hdiv))⟩)
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
        exact (Nat.mul_le_mul hc (Nat.sub_le k 1)).trans (Nat.div_mul_le_self n k)
      · rw [if_neg hd, show pw n k = ∅ from Finset.eq_empty_iff_forall_notMem.2 fun i hi => by
          obtain ⟨hi', hdiv⟩ := Finset.mem_filter.1 hi; have := (Finset.mem_Icc.1 hi').1
          exact hd (Nat.mem_divisors.2 ⟨(dvd_pow_self k (by omega)).trans hdiv, hn.ne'⟩)]; simp
    have db : n.divisors.card ≤ 2 * (Nat.sqrt n + 1) := by
      let sm := Finset.range (Nat.sqrt n + 1)
      have cov : n.divisors ⊆ sm ∪ sm.image (n / ·) := fun d hd => by
        have hp := Nat.div_mul_cancel (Nat.mem_divisors.1 hd).1
        by_cases hsm : d ≤ Nat.sqrt n
        · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
        · have hq : 0 < n / d := by_contra fun h => hn.ne' (by simpa [Nat.eq_zero_of_not_pos h] using hp.symm)
          have hs' : n / d ≤ Nat.sqrt n := by
            by_contra! hl
            have hle : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (n / d) * d := Nat.mul_le_mul (by omega) (by omega)
            rw [hp] at hle; exact (Nat.not_le_of_lt (Nat.lt_succ_sqrt n)) hle
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨n / d, Finset.mem_range.2 (by omega),
            (congrArg (· / (n / d)) hp.symm).trans (Nat.mul_div_cancel_left d hq)⟩)
      have := (Finset.card_le_card cov).trans (Finset.card_union_le _ _); have := Finset.card_image_le (s := sm) (f := (n / ·)); have : sm.card = Nat.sqrt n + 1 := Finset.card_range _; omega
    rw [hs]; refine ⟨by omega, Nat.add_le_add_left ?_ _⟩
    calc _ ≤ ∑ k ∈ Icc 1 n, (if k ∈ n.divisors then n else 0) := Finset.sum_le_sum fun k hk => eb (Finset.mem_Icc.1 hk).1
      _ = ((Icc 1 n).filter (· ∈ n.divisors)).card * n := by rw [← Finset.sum_filter]; simp
      _ ≤ n.divisors.card * n := Nat.mul_le_mul_right n (Finset.card_le_card fun _ hi => (Finset.mem_filter.1 hi).2)
      _ ≤ _ := Nat.mul_le_mul_right n db
  have tt n : 2 * tr n = n * (n + 1) := by
    induction n with
    | zero => simp [tr]
    | succ n ih =>
      have ht : tr (n + 1) = tr n + (n + 1) := by unfold tr; rw [Finset.sum_Icc_succ_top (by omega)]
      rw [ht]; nlinarith
  have tl : Tendsto (fun n : ℕ => (tr n : ℝ) / n ^ 2) atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).div_const 2
    rw [add_zero] at h
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : 2 * (tr n : ℝ) = n * (n + 1) := by exact_mod_cast tt n
    change (1 + 1 / (n : ℝ)) / 2 = tr n / (n : ℝ) ^ 2; field_simp; linarith
  have sr : Tendsto (fun n : ℕ => (Real.sqrt n + 1) / n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [zero_add] at h
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    change (Real.sqrt n)⁻¹ + 1 / (n : ℝ) = (Real.sqrt n + 1) / n
    field_simp [(Real.sqrt_pos.2 hp).ne']; nlinarith [Real.sq_sqrt hp.le]
  have hu := tl.add (sr.const_mul 2); rw [mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast (bds n hn).1) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n : ((Nat.sqrt n : ℝ) ^ 2 ≤ n))
    have : (value n : ℝ) ≤ tr n + 2 * ((Nat.sqrt n : ℝ) + 1) * n := by exact_mod_cast (bds n hn).2
    change (value n : ℝ) / n ^ 2 ≤ tr n / n ^ 2 + 2 * ((Real.sqrt n + 1) / n)
    field_simp; nlinarith [mul_le_mul_of_nonneg_right hs hp.le]

end OMA.P_oeis_a345096

theorem OMA.solution : type_of% @OMA.S_oeis_a345096.main := OMA.P_oeis_a345096.sol
