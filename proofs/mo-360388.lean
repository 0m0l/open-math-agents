import OMAStatements.S_mo_360388
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_360388.main := by
  intro p hp hp2
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hpodd
  have hk : p - 1 = 2 * m := by omega
  have hden : p ∣ (bernoulli (p - 1)).den := by
    rw [hk]
    obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen m
    set S := (range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m) with hS
    have hpS : p ∈ S := by
      rw [hS, mem_filter, mem_range]
      exact ⟨by omega, hp, by rw [← hk]⟩
    rw [← Finset.add_sum_erase S _ hpS] at hN
    set R := ∑ q ∈ S.erase p, (1 : ℚ) / q with hR
    have hRden : ¬ p ∣ R.den := by
      intro h
      have h2 := h.trans (Rat.den_sum_dvd_prod_den (S.erase p) (fun q => (1 : ℚ) / q))
      rw [(Nat.prime_iff.mp hp).dvd_finsetProd_iff] at h2
      obtain ⟨q, hq, hpq⟩ := h2
      have hqS := mem_of_mem_erase hq
      rw [hS, mem_filter] at hqS
      have hqp : q ≠ p := ne_of_mem_erase hq
      rw [one_div, Rat.inv_natCast_den, if_neg hqS.2.1.ne_zero] at hpq
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hqS.2.1).mp hpq).symm
    by_contra hB
    have hBn : ¬ p ∣ (bernoulli (2 * m)).den := hB
    have heq : (1 : ℚ) / p = ((N : ℚ) + -R) + -bernoulli (2 * m) := by
      linear_combination -hN
    have h1 : ((1 : ℚ) / p).den = p := by
      rw [one_div, Rat.inv_natCast_den, if_neg hp.ne_zero]
    have h3 := Rat.add_den_dvd ((N : ℚ) + -R) (-bernoulli (2 * m))
    have h4 := Rat.add_den_dvd (N : ℚ) (-R)
    rw [← heq, h1, Rat.den_neg_eq_den] at h3
    rw [Rat.den_neg_eq_den, Rat.den_intCast, one_mul] at h4
    have h5 := h3.trans (Nat.mul_dvd_mul_right h4 _)
    rcases (Nat.Prime.dvd_mul hp).mp h5 with h6 | h6
    · exact hRden h6
    · exact hBn h6
  refine ⟨?_, ?_⟩
  · intro h
    simp only [OMA.S_mo_360388.coeff] at h
    have hc := (bernoulli (p - 1)).reduced
    have h1 : p ∣ (bernoulli (p - 1)).num.natAbs := Int.natCast_dvd.mp h
    have h2 : p ∣ Nat.gcd (bernoulli (p - 1)).num.natAbs (bernoulli (p - 1)).den :=
      Nat.dvd_gcd h1 hden
    rw [hc] at h2
    exact hp.not_dvd_one h2
  · intro n hn
    simp only [OMA.S_mo_360388.coeff, if_neg (show n ≠ 0 by omega)]
    apply Dvd.dvd.neg_right
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_left
    exact Int.natCast_dvd_natCast.mpr hden
