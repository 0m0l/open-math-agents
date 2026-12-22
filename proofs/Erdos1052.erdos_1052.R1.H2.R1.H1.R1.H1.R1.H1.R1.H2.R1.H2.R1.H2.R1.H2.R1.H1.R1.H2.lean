import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Exclude the exponent class 332 modulo 664 by a repeated prime source. -/

namespace OMAProof.UnitaryPerfect332

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- The list-based Lucas certificate is adapted from the merged
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1 reduction.
theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c1 : Nat.Prime 490520489 := L _ 3 [2, 2, 2, 5233, 11717]
@[simp] theorem c5 : Nat.Prime 859638761 := L _ 3 [2, 2, 2, 5, 37, 580837]
@[simp] theorem c4 : Nat.Prime 6877110089 := L _ 3 [2, 2, 2, 859638761]
@[simp] theorem c3 : Nat.Prime 715219449257 := L _ 3 [2, 2, 2, 13, 6877110089]
@[simp] theorem c6 : Nat.Prime 53807065687951 := L _ 6 [2, 3, 5, 5, 47, 131, 257, 226697]
@[simp] theorem c2 : Nat.Prime 692709477974487648734443327 := L _ 3 [2, 3, 3, 715219449257, 53807065687951]
@[simp] theorem prime_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := L _ 7 [2, 2, 2, 2, 3, 83, 10909, 490520489, 692709477974487648734443327]

private lemma exclude_332 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (exponent : m % 664 = 332) : False := by
  have factors_of_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨successor, root, unique, _, _, _, _, _⟩ := facts hP factors_of_three balance
  have divides := two_pow_add_one_dvd_of_odd_mul (d := 332) exponent
  have large_root : 14767689550320172808742174828062347720350769 ∈ P :=
    root 14767689550320172808742174828062347720350769 prime_14767689550320172808742174828062347720350769 (by norm_num) (by simp)
      ((show 14767689550320172808742174828062347720350769 ∣ 2 ^ (332 : ℕ) + 1 by
        decide +kernel).trans divides)
  have small_root : 11953 ∈ P :=
    root 11953 (by norm_num) (by norm_num) (by simp)
      ((show (11953 : ℕ) ∣ 2 ^ (332 : ℕ) + 1 by decide +kernel).trans divides)
  have p139 : 139 ∈ P :=
    successor 139 (by norm_num) (by norm_num) (by simp) 11953 small_root (by norm_num)
  exact (show 14767689550320172808742174828062347720350769 ≠ (139 : ℕ) by norm_num)
    (unique 5 (by norm_num) (by norm_num) (by simp) 14767689550320172808742174828062347720350769 large_root
      139 p139 (by norm_num) (by norm_num))

end OMAProof.UnitaryPerfect332

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n perfect repeated exponent_three _ _ _ _ _ congruence _ => ?_⟩
  have nonzero : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr not_two not_three
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors hr)
    have not_repeated : ¬ 2 ≤ n.factorization r := fun h =>
      not_three ((repeated r).mp ⟨prime, not_two, (prime.pow_dvd_iff_le_factorization nonzero).mpr h⟩)
    omega
  have divides_three : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have prime_three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, divides_three, nonzero⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one perfect prime_three (by norm_num) simple
  rw [exponent_three, Nat.factorization_def n Nat.prime_two] at balance
  exact (OMAProof.UnitaryPerfect332.exclude_332 hP balance congruence).elim
