import OMAStatements.S_oeis_a138738
import Mathlib

open OMA.S_oeis_a138738

lemma E0 (m : ℕ) : E m 0 = 1 := by rw [E]

lemma A (m n : ℕ) (hm : 2 ≤ m) : ((E m (n + 1) : ℕ) : ZMod 6) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, E]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_div_of_mul_dvd
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ 3).trans (Nat.factorial_dvd_factorial (by omega)))) _) _) _
  · exact dvd_zero 6

lemma E12 : E 1 2 = 2 := by simp [E, E0]

lemma B (n : ℕ) : ((E 1 (n + 2) : ℕ) : ZMod 6) = 2 * (n + 1) * E 1 n := by
  rw [E, Fin.sum_univ_succ, Fin.sum_univ_succ]
  push_cast
  rw [Finset.sum_eq_zero fun i _ => by simp [A]]
  simp [E0, Nat.factorial]
  ring

lemma F : ∀ k, ((E 1 (k + 3) : ℕ) : ZMod 6) = 0
  | 0 => by rw [B]; simp [E]
  | 1 => by rw [B, E12]; decide
  | k + 2 => by rw [show k + 2 + 3 = k + 3 + 2 from rfl, B, F k, mul_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a138738.main := by
  intro n
  rw [a, ← ZMod.natCast_eq_natCast_iff]
  induction n with
  | zero => rw [E0]
  | succ n ih =>
    rw [← ih, E, Fin.sum_univ_succ]
    push_cast
    rw [Finset.sum_eq_zero fun i _ => ?_]
    · simp [E0]
    · rcases i with ⟨_ | _ | k, _⟩
      · simp [E]
      · simp [E12, Nat.factorial]
        rw [mul_assoc _ 3, show (3 * 2 : ZMod 6) = 0 from rfl]
        simp
      · simp [F]
