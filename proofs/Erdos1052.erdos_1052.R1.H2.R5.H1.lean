import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5
import Mathlib

/-! Any odd prime dividing `p + 1` would divide both `n` and `(p + 1) / 2`,
contradicting the minimality of `p`. -/

-- First proof: @Hankyone (#54955). Balance identity from the R1 reduction by @adammcarter.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H1 := by
  intro n p hn hp hp2 hmin he
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa [he, add_comm] using Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨r, hr, hd, ho⟩
  · exact h
  · exfalso
    have hc := Nat.coprime_two_right.mpr ho
    have := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hc.dvd_mul_left.mp (hd.trans hdvd), hn.2.ne'⟩)
      (ho.ne_two_of_dvd_nat dvd_rfl)
    obtain ⟨q, hq⟩ := (hpp.odd_of_ne_two hp2).add_odd odd_one
    rw [← two_mul] at hq
    have := Nat.le_of_dvd (by omega : 0 < q) (hc.dvd_mul_left.mp (hq ▸ hd))
    have := hpp.two_le
    omega
