import OMAReductions.R_oeis_a254748_R1_H1_R1
import Mathlib
-- READY step oeis-a254748.R1.H1.R1.H1 | PR 95973 | by LB3 (claude-code, claude-opus-5-5)
namespace B
theorem A : ∀ n : ℕ, Odd n → IsSquare n → Odd (∑ d ∈ n.divisors, d) := by
  intro n o s
  obtain ⟨m, rfl⟩ := s
  have b : m ≠ 0 := by
    rintro rfl
    exact absurd o (by decide)
  have a : m * m ≠ 0 := mul_ne_zero b b
  have c : Odd (m * m).divisors.card := by
    rw [Nat.card_divisors a, Nat.odd_iff, Finset.prod_nat_mod]
    have d : ∀ p ∈ (m * m).primeFactors, ((m * m).factorization p + 1) % 2 = 1 := by
      intro p _
      rw [Nat.factorization_mul b b]
      simp only [Finsupp.add_apply]
      omega
    rw [Finset.prod_congr rfl d]
    simp
  have e : ∀ d ∈ (m * m).divisors, d % 2 = 1 := by
    intro d hd
    have f : d ∣ m * m := (Nat.mem_divisors.mp hd).1
    exact Nat.odd_iff.mp (Odd.of_dvd_nat o f)
  rw [Nat.odd_iff, Finset.sum_nat_mod, Finset.sum_congr rfl e]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  exact Nat.odd_iff.mp c
theorem C : ∀ n : ℕ, (1 < n ∧ n.properDivisors.sum (fun d => d) = n) → IsSquare n → Even n := by
  intro n ⟨_, h⟩ s
  by_contra g
  have o : Odd n := Nat.not_even_iff_odd.mp g
  have i := A n o s
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, h] at i
  exact (Nat.not_even_iff_odd.mpr i) ⟨n, rfl⟩
end B
theorem OMA.solution : OMA.R_oeis_a254748_R1_H1_R1.H1 := fun n h1 h2 => B.C n h1 h2