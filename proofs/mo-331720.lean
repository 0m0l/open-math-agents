import OMAStatements.S_mo_331720
import Mathlib

/-!
Group the composite prime powers by their least prime factor p.
They divide the largest power of p below N, so the divisor sum costs at most log N.
There are at most sqrt N possible bases.
-/

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_331720.main := by
  let S (N : ℕ) := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n)
  have ht (N : ℕ) (t : ℝ) :
      ‖∑ n ∈ S N, (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ S N, Λ n := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro n hn
    have hn' : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have hb (N : ℕ) (hN : 1 ≤ N) : (∑ n ∈ S N, Λ n) ≤ Real.sqrt N * Real.log N := by
    let P := Finset.Icc 1 (Nat.sqrt N)
    have aux (n : ℕ) (hn : n ∈ S N) (hne : Λ n ≠ 0) :
        n.minFac ∈ P ∧ n ∈ (n.minFac ^ Nat.log n.minFac N).divisors := by
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hne)
      obtain ⟨h, hnp⟩ := Finset.mem_filter.mp hn
      have hl := (Finset.mem_Icc.mp h).2
      have hk2 : 2 ≤ k := by
        by_contra! hlt
        have : k = 1 := by omega
        exact hnp (by simpa [this] using hp)
      rw [Nat.pow_minFac hk.ne', hp.minFac_eq]
      exact ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt'.mpr
        ((Nat.pow_le_pow_right hp.pos hk2).trans hl)⟩,
        Nat.mem_divisors.mpr ⟨pow_dvd_pow p ((Nat.le_log_iff_pow_le hp.one_lt
          (by omega : N ≠ 0)).mpr hl), pow_ne_zero _ hp.ne_zero⟩⟩
    calc
      _ ≤ ∑ n ∈ S N, ∑ p ∈ P, if n.minFac = p ∧ Λ n ≠ 0 then Λ n else 0 := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases h : Λ n = 0
        · simp [h]
        · simpa [h] using (Finset.single_le_sum (f := fun p =>
            if n.minFac = p ∧ Λ n ≠ 0 then Λ n else 0)
            (fun _ _ => by split <;> positivity) (aux n hn h).1)
      _ ≤ ∑ _p ∈ P, Real.log N := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro p hp
        rw [← Finset.sum_filter]
        have hpos : 0 < p := (Finset.mem_Icc.mp hp).1
        apply le_trans _ (Real.log_le_log (by positivity : 0 < ((p ^ Nat.log p N : ℕ) : ℝ))
          (Nat.cast_le.mpr (Nat.pow_log_le_self p (by omega : N ≠ 0))))
        rw [← vonMangoldt_sum]
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        intro n hn
        obtain ⟨hn', he, hh⟩ := Finset.mem_filter.mp hn
        rw [← he]
        exact (aux n hn' hh).2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, P, Nat.card_Icc, Nat.add_sub_cancel]
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hN))
        exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
  exact ⟨ht, hb, fun N t hN => (ht N t).trans (hb N hN)⟩
