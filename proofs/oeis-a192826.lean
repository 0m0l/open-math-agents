import OMAStatements.S_oeis_a192826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a192826.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have u (i : ℕ) : ((2*i+1) * (2*i).choose i : ℤ) = (2*i+1).choose i * (i+1) := by
    rw [← Nat.choose_symm_half]
    exact_mod_cast Nat.add_one_mul_choose_eq (2*i) i
  have q (i : ℕ) : ((2*i+2).choose (i+1) : ℤ) = 2 * (2*i+1).choose i := by
    rw [Nat.choose_succ_succ', Nat.choose_symm_half]
    push_cast
    ring
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · have u1 := u (i+1)
    have u2 := u (i+2)
    have u3 := u (i+3)
    have u4 := u (i+4)
    have q1 := q (i+1)
    have q2 := q (i+2)
    have q3 := q (i+3)
    simp [OMA.S_oeis_a192826.a, mul_add, add_assoc, show ∀ c, (2*i+c)/2 = i + c/2 by omega] at *
    grind
  · have u2 := u (i+2)
    have u3 := u (i+3)
    have u4 := u (i+4)
    have q1 := q (i+1)
    have q2 := q (i+2)
    have q3 := q (i+3)
    have q4 := q (i+4)
    simp [OMA.S_oeis_a192826.a, mul_add, add_assoc, show ∀ c, (2*i+c)/2 = i + c/2 by omega] at *
    grind
