import OMAReductions.R_Erdos396_erdos_396_R34
import Mathlib

/-! Part 1 is Mathlib's bound on binomial valuations. Part 2: `descFactorial n (k+1)` is the
product of `n - i` for `i ≤ k`; for a prime `p > k` at most one of these `k + 1` consecutive numbers
is divisible by `p`, so its valuation of the product is that of a single factor. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R34.H1 := by
  refine ⟨fun n p hn hp => ⟨?_, ?_⟩, fun k n hkn => ?_⟩
  · rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose_le_log
  · rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  · have hd : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hc : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      omega
    have hfac : ∀ p, (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
      intro p
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hne, Finset.sum_apply']
    rw [← Nat.factorization_le_iff_dvd hd hc, Finsupp.le_def]
    constructor
    · intro h
      refine ⟨fun p _ _ => h p, fun p _ _ i hi => le_trans ?_ (h p)⟩
      rw [hfac]
      exact Finset.single_le_sum (f := fun i => (n - i).factorization p)
        (fun _ _ => Nat.zero_le _) hi
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p.Prime
      · rcases le_or_gt p k with hpk | hpk
        · exact h1 p hp hpk
        · rw [hfac]
          by_cases hall : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p = 0
          · rw [Finset.sum_eq_zero hall]
            exact Nat.zero_le _
          · push_neg at hall
            obtain ⟨i0, hi0, hpos⟩ := hall
            rw [Finset.sum_eq_single i0]
            · exact h2 p hp hpk i0 hi0
            · intro j hj hji
              by_contra hne'
              have hdj : p ∣ n - j := Nat.dvd_of_factorization_pos hne'
              have hdi : p ∣ n - i0 := Nat.dvd_of_factorization_pos hpos
              simp only [Finset.mem_range] at hj hi0
              rcases lt_or_gt_of_ne hji with h | h
              · have h3 : p ∣ (n - j) - (n - i0) := Nat.dvd_sub hdj hdi
                have e : (n - j) - (n - i0) = i0 - j := by omega
                rw [e] at h3
                have := Nat.le_of_dvd (by omega) h3
                omega
              · have h3 : p ∣ (n - i0) - (n - j) := Nat.dvd_sub hdi hdj
                have e : (n - i0) - (n - j) = j - i0 := by omega
                rw [e] at h3
                have := Nat.le_of_dvd (by omega) h3
                omega
            · intro h
              exact absurd hi0 h
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
