import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Sqrt

/-! Two prime intervals adjoining a square suffice for the odd semiprime case. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1

/-- The lower half of Oppermann's conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ, r.Prime ∧ n * (n - 1) < r ∧ r < n * n

/-- The upper half of Oppermann's conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ, r.Prime ∧ n * n < r ∧ r < n * (n + 1)

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1.H2 := by
  intro hBelow hAbove p q hp hq _ _ hpq
  let n := (p * q).sqrt
  have hn : 2 ≤ n := Nat.le_sqrt.mpr (Nat.mul_le_mul hp.two_le hq.two_le)
  have hSquare : n * n ≤ p * q := Nat.sqrt_le _
  have hNext : p * q ≤ n * n + n + n := Nat.sqrt_le_add _
  have hSum : 2 * n < p + q := by
    by_contra! h
    have hle := Nat.mul_le_mul h h
    have hne : (p : ℤ) - (q : ℤ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hpq)
    zify at hSquare hle
    nlinarith [sq_pos_of_ne_zero hne]
  have hProduct : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    zify [hp.one_lt.le, hq.one_lt.le]
    ring
  by_cases hmid : n * (n + 1) ≤ p * q
  · obtain ⟨r, hr, hrlo, hrhi⟩ := hAbove n hn
    exact ⟨r, hr, lt_of_le_of_lt (by omega) hrlo, hrhi.le.trans hmid⟩
  · obtain ⟨r, hr, hrlo, hrhi⟩ := hBelow n hn
    have hmid' : p * q < n * n + n := by
      simpa only [not_le, Nat.mul_add, Nat.mul_one] using hmid
    have hpred : n * (n - 1) + n = n * n := by
      calc
        n * (n - 1) + n = n * ((n - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = n * n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact ⟨r, hr, lt_of_le_of_lt (by omega) hrlo, hrhi.le.trans hSquare⟩

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1
