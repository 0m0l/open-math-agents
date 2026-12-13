import OMAStatements.S_oeis_a260409
import Mathlib

namespace OMA.A260409proof

open OMA.S_oeis_a260409

theorem prime_vals (p : ℕ) (hp : p.Prime) : primeSum p = p ∧ quotientSum p = 1 := by
  unfold primeSum quotientSum
  rw [hp.primeFactors, Finset.sum_singleton, Finset.sum_singleton, Nat.div_self hp.pos]
  exact ⟨rfl, rfl⟩

theorem key (n : ℕ) (hn : ¬ n.Prime) : primeSum n ≤ quotientSum n := by
  unfold primeSum quotientSum
  set s := n.primeFactors with hs
  by_cases he : s = ∅
  · rw [he]; simp
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  set P := s.max' hne with hP
  have hPs : P ∈ s := Finset.max'_mem s hne
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hPs).2.2
  have hPp := Nat.prime_of_mem_primeFactors hPs
  have hPd := Nat.dvd_of_mem_primeFactors hPs
  have aux : ∀ q ∈ s, q ≠ P → q * P ≤ n ∧ q ≤ P := by
    intro q hq hqP
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hcop : Nat.Coprime q P := (Nat.coprime_primes hqp hPp).mpr hqP
    exact ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hcop.mul_dvd_of_dvd_of_dvd hqd hPd),
      Finset.le_max' s q hq⟩
  have e1 := Finset.add_sum_erase s (fun p => p) hPs
  have e2 := Finset.add_sum_erase s (fun p => n / p) hPs
  beta_reduce at e1 e2
  by_cases he2 : s.erase P = ∅
  · rw [he2, Finset.sum_empty, add_zero] at e1 e2
    obtain ⟨m, hm⟩ := hPd
    have hm2 : 2 ≤ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h | h | h
      · rw [h, mul_zero] at hm; exact absurd hm hn0
      · rw [h, mul_one] at hm; rw [hm] at hn; exact absurd hPp hn
      · exact h
    have hmf := Nat.minFac_prime (by omega : m ≠ 1)
    have hmin : m.minFac ∈ s := by
      rw [hs, Nat.mem_primeFactors]
      refine ⟨hmf, ?_, hn0⟩
      rw [hm]; exact Dvd.dvd.mul_left (Nat.minFac_dvd m) P
    have hfp : m.minFac = P := by
      by_contra hc
      have h3 : m.minFac ∈ s.erase P := Finset.mem_erase.mpr ⟨hc, hmin⟩
      rw [he2] at h3; simp at h3
    have hPm : P ≤ m := by rw [← hfp]; exact Nat.minFac_le (by omega)
    have b : P ≤ n / P := by
      rw [Nat.le_div_iff_mul_le hPp.pos]
      calc P * P ≤ P * m := Nat.mul_le_mul_left P hPm
        _ = n := hm.symm
    omega
  · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr he2
    have hrs := Finset.mem_erase.mp hr
    have e3 := Finset.add_sum_erase (s.erase P) (fun p => p) hr
    have e4 := Finset.add_sum_erase (s.erase P) (fun p => n / p) hr
    beta_reduce at e3 e4
    obtain ⟨h1, h2⟩ := aux r hrs.2 hrs.1
    have b1 : r ≤ n / P := (Nat.le_div_iff_mul_le hPp.pos).mpr h1
    have b2 : P ≤ n / r := (Nat.le_div_iff_mul_le (Nat.prime_of_mem_primeFactors hrs.2).pos).mpr
      (by rw [mul_comm]; exact h1)
    have b3 : ∑ q ∈ (s.erase P).erase r, q ≤ ∑ q ∈ (s.erase P).erase r, n / q := by
      apply Finset.sum_le_sum
      intro q hq
      have hq1 := Finset.mem_erase.mp hq
      have hq2 := Finset.mem_erase.mp hq1.2
      obtain ⟨g1, g2⟩ := aux q hq2.2 hq2.1
      exact (Nat.le_div_iff_mul_le (Nat.prime_of_mem_primeFactors hq2.2).pos).mpr
        (le_trans (Nat.mul_le_mul_left q g2) g1)
    omega

theorem mainT : ∀ x y : ℕ, listedPair x y → (¬ y.Prime ↔ x.Prime) := by
  intro j k ⟨hj2, hjk, hsum, hne⟩
  constructor
  · intro hk
    by_contra hj
    have a1 := key j hj
    have a2 := key k hk
    omega
  · intro hj hk
    have a1 := prime_vals j hj
    have a2 := prime_vals k hk
    omega

end OMA.A260409proof

theorem OMA.solution : type_of% @OMA.S_oeis_a260409.main := OMA.A260409proof.mainT
