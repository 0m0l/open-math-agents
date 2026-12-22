import OMAStatements.S_mo_450771
import Mathlib

/-!
# An explicit radical threshold for triangular factorials

A solution beyond the finite test would produce consecutive integers a, a+1
with a+1 greater than the square of the product of their distinct prime
factors. In fact a+1 would exceed 16^1024. The second hypothesis is an
explicit weak abc-type bound for consecutive integers, with no unspecified
constant. It is not asserted to follow from qualitative abc at this cutoff.
-/

namespace OMA.R_mo_450771_R2

set_option maxRecDepth 8192 in
lemma growth (n : ℕ) (hn : 1024 ≤ n) : 9 * 256 ^ n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ, ← mul_assoc, mul_comm (n + 1)]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by omega) (Nat.succ_pos n)

/-- Finite square test, with the known solution excluded. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 1024 → n ≠ 2 →
    (8 * n.factorial + 9).sqrt ^ 2 ≠ 8 * n.factorial + 9

/-- A bound independent of factorials, required only above the cutoff. -/
def H2 : Prop :=
  ∀ a : ℕ, 16 ^ 1024 < a + 1 →
    a + 1 ≤ (∏ p ∈ (a * (a + 1)).primeFactors, p) ^ 2

lemma radical_bound {n a : ℕ} (hn : 2 ≤ n)
    (eq : 9 * (a * (a + 1)) = 2 * n.factorial) :
    (∏ p ∈ (a * (a + 1)).primeFactors, p) ^ 2 ≤ 16 ^ n := by
  have sub : (a * (a + 1)).primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have h : p ∣ 2 * n.factorial := eq ▸ dvd_mul_of_dvd_right dvd 9
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, prime⟩
    rcases prime.dvd_mul.mp h with h2 | hf
    · exact (Nat.le_of_dvd (by decide) h2).trans hn
    · exact prime.dvd_factorial.mp hf
  have hd : (∏ p ∈ (a * (a + 1)).primeFactors, p) ∣ primorial n := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub
  have h := (Nat.le_of_dvd (primorial_pos n) hd).trans (primorial_le_four_pow n)
  calc
    _ ≤ (4 ^ n) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 16 ^ n := by rw [← pow_mul, mul_comm n, pow_mul, show (4 : ℕ) ^ 2 = 16 by decide]

theorem main : H1 → H2 → type_of% @OMA.S_mo_450771.main := by
  intro finiteTest abc n k triangular
  have ev := (Nat.even_mul_succ_self k).two_dvd
  have hk : k * (k + 1) = 2 * (n.factorial + 1) := by omega
  by_cases small : n < 1024
  · by_cases h : n = 2
    · subst n
      rfl
    exfalso
    apply finiteTest n small h
    have sq : 8 * n.factorial + 9 = (2 * k + 1) ^ 2 := by nlinarith
    rw [sq, Nat.sqrt_eq']
  have hn : 1024 ≤ n := by omega
  have hkpos : 1 ≤ k := by
    by_contra! h
    interval_cases k
    simp at hk
  have prod : (k - 1) * (k + 2) = 2 * n.factorial := by
    rw [Nat.sub_mul, one_mul]
    have : k * (k + 2) = 2 * n.factorial + (k + 2) := by nlinarith
    omega
  have h3 : 3 ∣ (k - 1) * (k + 2) := by
    rw [prod]
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega)) _
  obtain ⟨a, ha⟩ : 3 ∣ k - 1 := by
    rcases Nat.prime_three.dvd_mul.mp h3 with h | h <;> omega
  have eq : 9 * (a * (a + 1)) = 2 * n.factorial := by
    rw [← prod, ha, show k + 2 = 3 * a + 3 by omega]
    ring
  have upper : a + 1 ≤ 16 ^ n := by
    by_cases h : 16 ^ 1024 < a + 1
    · exact (abc a h).trans (radical_bound (by omega) eq)
    · exact (le_of_not_gt h).trans (Nat.pow_le_pow_right (show 0 < 16 by decide) hn)
  have hprod : a * (a + 1) ≤ 256 ^ n := by
    rw [show 256 = 16 * 16 by decide, mul_pow]
    exact Nat.mul_le_mul (Nat.le_of_succ_le upper) upper
  have := growth n hn
  omega

end OMA.R_mo_450771_R2
