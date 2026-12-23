import OMAStatements.S_oeis_a136958
import Mathlib

/-!
# A136958 through twenty-one decimal digits

Removing trailing zeroes preserves both digit conditions. The finite
branch uses a search from the units digit upwards. Each extension must
give the next allowed digit of the square, irrespective of how more
significant digits are chosen.
-/

namespace OMA.R_oeis_a136958_R3

open OMA.S_oeis_a136958

private theorem shift_digits (m j : ℕ) (hm : 0 < m) :
    UsesDigits0478 (10 ^ j * m) ↔ UsesDigits0478 m := by
  unfold UsesDigits0478
  rw [Nat.digits_base_pow_mul (by decide) hm]
  simp only [List.mem_append, List.mem_replicate]
  constructor
  · intro h d hd
    exact h d (Or.inr hd)
  · intro h d hd
    rcases hd with ⟨_, rfl⟩ | hd
    · exact Or.inl rfl
    · exact h d hd

private theorem classify
    (small : ∀ n : ℕ, n < 10 ^ 21 → n % 10 ≠ 0 → IsTerm n → n = 88 ∨ n = 878)
    (large : ∀ n : ℕ, 10 ^ 21 ≤ n → n % 10 ≠ 0 → ¬ IsTerm n)
    (k : ℕ) (known : IsTerm k) (nonzero : k ≠ 0) :
    ∃ j : ℕ, k = 88 * 10 ^ j ∨ k = 878 * 10 ^ j := by
  obtain ⟨j, m, nodvd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd nonzero 10 (by decide)
  have hm : 0 < m := by
    by_contra! h
    have eq : m = 0 := by omega
    exact nodvd (by simp [eq])
  have unit : m % 10 ≠ 0 := fun h => nodvd (Nat.dvd_of_mod_eq_zero h)
  have square := known.2
  rw [mul_pow, ← pow_mul] at square
  have term : IsTerm m := ⟨(shift_digits _ _ hm).mp known.1,
    (shift_digits (m ^ 2) (j * 2) (by positivity)).mp square⟩
  by_cases bound : m < 10 ^ 21
  · rcases small m bound unit term with rfl | rfl
    · exact ⟨j, Or.inl (mul_comm _ _)⟩
    · exact ⟨j, Or.inr (mul_comm _ _)⟩
  exact False.elim (large m (Nat.le_of_not_gt bound) unit term)

private theorem no_four_shift (m j : ℕ) (hm : 0 < m) (h : 4 ∉ Nat.digits 10 m) :
    4 ∉ Nat.digits 10 (m * 10 ^ j) := by
  rw [mul_comm, Nat.digits_base_pow_mul (by decide) hm]
  simp [List.mem_replicate, h]

def H1 : Prop :=
  ∀ n : ℕ, n < 10 ^ 21 → n % 10 ≠ 0 → IsTerm n → n = 88 ∨ n = 878

def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 21 ≤ n → n % 10 ≠ 0 → ¬ IsTerm n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a136958.main := by
  intro small large
  have family := classify small large
  refine ⟨?_, family⟩
  intro n hn
  by_cases zero : n = 0
  · simp [zero]
  obtain ⟨j, e | e⟩ := family n hn zero
  · rw [e]
    exact no_four_shift 88 j (by decide) (by decide)
  · rw [e]
    exact no_four_shift 878 j (by decide) (by decide)

end OMA.R_oeis_a136958_R3
