import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R4.H2.R1.H1: each odd prime has one supplier.

The ancestor reduction `Erdos1052.erdos_1052.R2` (imported through the parent chain) gives the balance
equation `∏ p ∈ n.primeFactors, (1 + V p) = 2 n` (`sum_udiv_of_isUnitaryPerfect`, `sum_udiv_eq_prod`)
and `small_two_exponent` (`v₂(n) < 5` forces `n ∈ {6, 60, 90}`), which shows `2 ∣ n`. Taking the
`r`-adic valuation of the balance equation for an odd prime `r` gives
`v_r(n) = ∑_{q ∣ n} v_r(1 + V q)`. If `r ∣ 1 + V q`, then `r ∣ 2 n`, so `r` is an odd prime factor of
`n`, and by the hypothesis no other `t` has `r ∣ 1 + V t`: the sum collapses to `v_r(1 + V q)`. For an
odd prime factor `r` the sum is positive, so some `q` has `r ∣ 1 + V q`, and then
`V r = r ^ v_r(1 + V q)` divides `1 + V q`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1.H1 := by
  intro n hn
  dsimp only
  intro hyp
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hne : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ≠ 0 := fun _ _ => by positivity
  have hfac : ∀ r : ℕ, r.Prime → r ≠ 2 →
      n.factorization r = ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r := by
    intro r hr hr2
    have h1 : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization r =
        (2 * n).factorization r := by
      rw [hsum]
    have h2r : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (n := 2) (p := r) h2r, zero_add] at h1
    exact h1.symm
  have hc : ∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ n.factorization q →
      n.factorization r = (1 + q ^ n.factorization q).factorization r := by
    intro q hq r hr hr2 hrq
    have hr2n : r ∣ 2 * n := by
      rw [← hsum]
      exact hrq.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq)
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp hr2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    have hrmem : r ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩⟩
    rw [hfac r hr hr2]
    apply Finset.sum_eq_single q
    · intro t ht htq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hrt
      exact htq (hyp r hrmem t ht q hq hrt hrq)
    · intro h
      exact absurd hq h
  refine ⟨?_, ?_, hc⟩
  · by_contra h2
    have h0 : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with h | h | h <;>
      exact h2 (by rw [h]; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩)
  · intro r hr
    obtain ⟨hr2, hrmem⟩ := Finset.mem_erase.mp hr
    have hrp := Nat.prime_of_mem_primeFactors hrmem
    have hposr : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hrmem)
    rw [hfac r hrp hr2] at hposr
    obtain ⟨q, hq, hqpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hposr.ne'
    have hrq : r ∣ 1 + q ^ n.factorization q := Nat.dvd_of_factorization_pos hqpos
    refine ⟨q, hq, ?_⟩
    show r ^ n.factorization r ∣ 1 + q ^ n.factorization q
    rw [hc q hq r hrp hr2 hrq]
    exact Nat.ordProj_dvd _ _
