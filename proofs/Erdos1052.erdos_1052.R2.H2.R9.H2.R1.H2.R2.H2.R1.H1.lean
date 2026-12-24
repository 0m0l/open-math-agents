import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R9.H2.R1.H2.R2.H2.R1.H1: if prod (1 + p) divides 2^(a+1) * c * prod p over a
-- set S of primes, then the least prime factors of the odd parts of the shifts 1 + p, other than members of S
-- congruent to 1 modulo 3, number at most c + v3(c) + 5.

/-!
Let `q` be the least factor of the odd part `m` of `1 + p`. If `m = 1` then `q = 1`. Otherwise `q` is an odd
prime dividing `2 ^ (a + 1) * c * ∏ p`, so `q ∣ c` or `q ∈ S`; in the second case `q % 3 ≠ 1` leaves `q = 3` or
`q % 3 = 2`. So the filter lies in `{1, 3} ∪ c.primeFactors ∪ A` with `A = {q ∈ S | q % 3 = 2}`.
There are at most `c` prime factors of `c`. Each member of `A` gives a factor `3` of `∏ (1 + p)`, so
`3 ^ |A|` divides `2 ^ (a + 1) * c * ∏ p`, which divides `(2 ^ (a + 1) * R) * (3 * c)` with `R` the product of
the members of `S` other than `3`; as `3 ∤ 2 ^ (a + 1) * R`, `3 ^ |A| ∣ 3 * c` and `|A| ≤ v3(c) + 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1.H1 := by
  intro a c S hc hS hdvd
  show (Finset.filter (fun q => ¬ (q ∈ S ∧ q % 3 = 1))
    (S.image (fun p => (ordCompl[2] (1+p)).minFac))).card ≤ c + c.factorization 3 + 5
  have hk : 3 ^ (S.filter (fun q => q % 3 = 2)).card ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : ∏ p ∈ S.filter (fun q => q % 3 = 2), 3 ∣ ∏ p ∈ S.filter (fun q => q % 3 = 2), (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by
        have h2 := (Finset.mem_filter.mp hp).2
        omega)
    rw [Finset.prod_const] at h1
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hR : ¬ 3 ∣ ∏ p ∈ S.erase 3, p := by
    intro h
    obtain ⟨s, hs, h3s⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS s (Finset.mem_of_mem_erase hs))).mp h3s
    exact (Finset.ne_of_mem_erase hs) e.symm
  have hSR : (∏ p ∈ S, p) ∣ 3 * ∏ p ∈ S.erase 3, p := by
    by_cases h3 : 3 ∈ S
    · have e := Finset.mul_prod_erase S (fun p => p) h3
      rw [← e]
    · rw [Finset.erase_eq_of_notMem h3]
      exact dvd_mul_left _ _
  have hdiv : 3 ^ (S.filter (fun q => q % 3 = 2)).card ∣ 3 * c := by
    have h1 : 3 ^ (S.filter (fun q => q % 3 = 2)).card ∣ (2 ^ (a + 1) * ∏ p ∈ S.erase 3, p) * (3 * c) := by
      refine hk.trans (hdvd.trans ?_)
      obtain ⟨w, hw⟩ := hSR
      refine ⟨w, ?_⟩
      rw [show 2 ^ (a + 1) * c * (∏ p ∈ S, p) * w = 2 ^ (a + 1) * c * ((∏ p ∈ S, p) * w) by ring, ← hw]
      ring
    have hcop : Nat.Coprime (3 ^ (S.filter (fun q => q % 3 = 2)).card) (2 ^ (a + 1) * ∏ p ∈ S.erase 3, p) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num))
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hR))
    exact hcop.dvd_of_dvd_mul_left h1
  have hA : (S.filter (fun q => q % 3 = 2)).card ≤ c.factorization 3 + 1 := by
    by_contra hcon
    have h3k : 3 ^ (c.factorization 3 + 2) ∣ 3 * c := (pow_dvd_pow 3 (by omega)).trans hdiv
    have e : 3 ^ (c.factorization 3 + 2) = 3 * 3 ^ (c.factorization 3 + 1) := by ring
    rw [e] at h3k
    have h4 : 3 ^ (c.factorization 3 + 1) ∣ c := (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h3k
    have h5 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hc.ne').mp h4
    omega
  have c4 : c.primeFactors.card ≤ c := by
    calc c.primeFactors.card ≤ (Finset.Icc 1 c).card :=
          Finset.card_le_card (fun q hq => Finset.mem_Icc.mpr
            ⟨(Nat.prime_of_mem_primeFactors hq).pos, Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors hq)⟩)
      _ = c := by simp
  have c1 := Finset.card_insert_le 1 (insert 3 (c.primeFactors ∪ S.filter (fun q => q % 3 = 2)))
  have c2 := Finset.card_insert_le 3 (c.primeFactors ∪ S.filter (fun q => q % 3 = 2))
  have c3 := Finset.card_union_le c.primeFactors (S.filter (fun q => q % 3 = 2))
  refine (Finset.card_le_card
    (t := insert 1 (insert 3 (c.primeFactors ∪ S.filter (fun q => q % 3 = 2)))) ?_).trans (by omega)
  intro q hq
  obtain ⟨hqT, hqn⟩ := Finset.mem_filter.mp hq
  obtain ⟨p, hp, hqe⟩ := Finset.mem_image.mp hqT
  by_cases hm : ordCompl[2] (1 + p) = 1
  · rw [hm, Nat.minFac_one] at hqe
    rw [← hqe]
    exact Finset.mem_insert_self _ _
  · have hqp : q.Prime := by
      rw [← hqe]
      exact Nat.minFac_prime hm
    have hqm : q ∣ ordCompl[2] (1 + p) := by
      rw [← hqe]
      exact Nat.minFac_dvd _
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hqm
    have hd : q ∣ 2 ^ (a + 1) * c * ∏ p ∈ S, p :=
      (hqm.trans (Nat.ordCompl_dvd _ _)).trans ((Finset.dvd_prod_of_mem (fun p => 1 + p) hp).trans hdvd)
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    rcases (Nat.Prime.dvd_mul hqp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h)) hq2
      · exact Or.inr (Or.inr (Or.inl (Nat.mem_primeFactors.mpr ⟨hqp, h, hc.ne'⟩)))
    · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h
      have e := (Nat.prime_dvd_prime_iff_eq hqp (hS s hs)).mp hqs
      have hqS : q ∈ S := by
        rw [e]
        exact hs
      have h31 : q % 3 ≠ 1 := fun h1 => hqn ⟨hqS, h1⟩
      by_cases h0 : q % 3 = 0
      · exact Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm)
      · exact Or.inr (Or.inr (Or.inr ⟨hqS, by omega⟩))
