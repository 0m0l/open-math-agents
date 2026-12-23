import OMAReductions.R_oeis_a114887_R1

-- Reduction oeis-a114887.R1.H2.R1 of step oeis-a114887.R1.H2
-- Credit: @kimihiro64

namespace OMA.R_oeis_a114887_R1_H2_R1

open Finset OMA.S_oeis_a114887
open scoped ArithmeticFunction.sigma

/-- The even branch cannot have a support of size one or two. -/
theorem support_card_ge_three {n : ℕ} (he : Even n) (ht : IsTerm n) :
    3 ≤ n.primeFactors.card := by
  obtain ⟨hn, ⟨k, hk⟩, hd⟩ := ht
  have h2 := Nat.prime_two.mem_primeFactors (even_iff_two_dvd.mp he) hn.ne'
  have hpos := Finset.card_pos.mpr ⟨2, h2⟩
  by_contra! h
  have hc : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨p, e, hp, he', hne⟩ := (isPrimePow_nat_iff n).mp
      (isPrimePow_iff_card_primeFactors_eq_one.mpr hc)
    have hfac : n.primeFactors = {p} := by
      rw [← hne, Nat.primeFactors_prime_pow he'.ne' hp]
    have hp2 : p = 2 := by simpa [hfac, eq_comm] using h2
    have hne2 : n = 2 ^ e := by simpa [hp2] using hne.symm
    have hk2 : Even (σ 1 n) := by
      rw [hk]
      exact he.mul_left _
    have hm : 2 ∣ mersenne (e + 1) := by
      rw [hne2, OMA.R_oeis_a114887_R1.sigma_two_pow_eq_mersenne_succ] at hk2
      exact even_iff_two_dvd.mp hk2
    have hpw : 2 ∣ 2 ^ (e + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have hms := succ_mersenne (e + 1)
    rw [← hms] at hpw
    have hz := Nat.dvd_sub hpw hm
    exact (by decide : ¬ (2 : ℕ) ∣ 1) (by simpa only [Nat.add_sub_cancel_left] using hz)
  · have hc' : (n.primeFactors.erase 2).card = 1 := by
      rw [Finset.card_erase_of_mem h2, hc]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc'
    have hpM : p ∈ n.primeFactors.erase 2 := by simp [hp]
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpM
    have hpP := Nat.prime_of_mem_primeFactors hpn
    have hs : n.primeFactors = insert 2 {p} := by
      rw [← hp, Finset.insert_erase h2]
    have hsum : sumPrimeFactors n = 2 + p := by
      unfold sumPrimeFactors
      rw [hs, Finset.sum_insert (by simpa [eq_comm] using hp2), Finset.sum_singleton]
    rw [hsum] at hd
    obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (n := 2 + p) (by omega)
    have hqM := hq.mem_primeFactors (hqs.trans hd) hn.ne'
    rw [hs] at hqM
    have hqcases : q = 2 ∨ q = p := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hqM
    rcases hqcases with hr | hr
    · rw [hr] at hqs
      have hpOdd := (hpP.eq_two_or_odd).resolve_left hp2
      have hd2 := Nat.dvd_sub hqs (dvd_refl (2 : ℕ))
      rw [Nat.add_sub_cancel_left] at hd2
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hd2
      omega
    · rw [hr] at hqs
      have hpd : p ∣ 2 := by
        have hpd' := Nat.dvd_sub hqs (dvd_refl p)
        simpa using hpd'
      exact hp2 (by have := Nat.le_of_dvd (by decide : 0 < 2) hpd; have := hpP.two_le; omega)

/-- If the larger of two odd support primes divides the support sum,
    those two primes differ by exactly two. -/
theorem large_support_prime_twin {n p q : ℕ}
    (hs : n.primeFactors = {2, p, q}) (hp2 : 2 < p) (hpq : p < q)
    (hd : q ∣ sumPrimeFactors n) : q = p + 2 := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (n := n) (by simp [hs])
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (n := n) (by simp [hs])
  have hpo := (hp.eq_two_or_odd).resolve_left (by omega)
  have hqo := (hq.eq_two_or_odd).resolve_left (by omega)
  have hsum : sumPrimeFactors n = 2 + p + q := by
    unfold sumPrimeFactors
    rw [hs, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · omega
    · simp; omega
    · simp; omega
  rw [hsum] at hd
  have hv : q ∣ 2 + p := by
    have hd' := Nat.dvd_sub hd (dvd_refl q)
    simpa using hd'
  have hl := Nat.le_of_dvd (by omega : 0 < 2 + p) hv
  omega

/-- Remaining terms with three distinct factors; the large-prime divisor
    branch now requires an actual twin pair. -/
def H1 : Prop :=
  {n : ℕ | Even n ∧ ¬ Squarefree n ∧ σ 1 n ≠ 2 * n ∧ IsTerm n ∧
    ∃ p q : ℕ, 2 < p ∧ p < q ∧ n.primeFactors = {2, p, q} ∧
      (q ∣ sumPrimeFactors n → q = p + 2)}.Finite

/-- Remaining terms with at least four distinct factors. -/
def H2 : Prop :=
  {n : ℕ | Even n ∧ ¬ Squarefree n ∧ σ 1 n ≠ 2 * n ∧ IsTerm n ∧
    4 ≤ n.primeFactors.card}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a114887_R1.H2 := by
  intro h1 h2
  apply (h1.union h2).subset
  intro n h
  obtain ⟨he, hs, hne, ht⟩ := h
  have hmin := support_card_ge_three he ht
  by_cases hc : 4 ≤ n.primeFactors.card
  · exact Or.inr ⟨he, hs, hne, ht, hc⟩
  · have h2mem := Nat.prime_two.mem_primeFactors (even_iff_two_dvd.mp he) ht.1.ne'
    have hcard : (n.primeFactors.erase 2).card = 2 := by
      rw [Finset.card_erase_of_mem h2mem]
      omega
    obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp hcard
    have hordered : ∃ p q : ℕ, p < q ∧ n.primeFactors.erase 2 = {p, q} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, hsab⟩
      · exact ⟨b, a, hgt, hsab.trans (Finset.pair_comm _ _)⟩
    obtain ⟨p, q, hpq, hf⟩ := hordered
    have hpM : p ∈ n.primeFactors.erase 2 := by simp [hf]
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hpM).2
    have hpNe := (Finset.mem_erase.mp hpM).1
    have hplt : 2 < p := lt_of_le_of_ne hpP.two_le hpNe.symm
    have hf' : n.primeFactors = {2, p, q} := by
      rw [← hf, Finset.insert_erase h2mem]
    exact Or.inl ⟨he, hs, hne, ht, p, q, hplt, hpq, hf', large_support_prime_twin hf' hplt hpq⟩

end OMA.R_oeis_a114887_R1_H2_R1
