import OMAStatements.S_mo_244317
import Mathlib

/-!
Every prime q < y is a square mod p: q = 2 because p = 1 mod 8, and an odd q by quadratic
reciprocity (p = 1 mod 4) since p = 1 mod q. Squares are closed under products, so induction
on the prime factorisation of a < y finishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp h8 hr
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h8
  have hq : ∀ q : ℕ, q.Prime → q < y → IsSquare ((q : ℕ) : ZMod p) := by
    intro q hq hqy
    by_cases hq2 : q = 2
    · subst hq2
      have h := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl h8)
      exact_mod_cast h
    · have : Fact q.Prime := ⟨hq⟩
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := q) (by omega) hq2,
        ← ZMod.natCast_mod p q, hr q hq hq2 hqy, Nat.cast_one]
      exact IsSquare.one
  refine induction_on_primes (motive := fun a => a < y → IsSquare ((a : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro _
    exact ⟨0, by simp⟩
  · intro _
    exact ⟨1, by simp⟩
  · intro q a hqp ih hlt
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, by simp⟩
    · have h1 : q ≤ q * a := Nat.le_mul_of_pos_right q ha
      have h2 : a ≤ q * a := Nat.le_mul_of_pos_left a hqp.pos
      rw [Nat.cast_mul]
      exact (hq q hqp (by omega)).mul (ih (by omega))
