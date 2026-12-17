import OMAReductions.R_oeis_a255679_R1
import Mathlib

-- Step oeis-a255679.R1.H2: hypothesis H2 of reduction oeis-a255679.R1

theorem OMA.solution : OMA.R_oeis_a255679_R1.H2 := by
  intro n i x y z
  have f : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  set a := Nat.nth Nat.Prime (i - 1)
  set b := Nat.nth Nat.Prime i
  have l : a < b := Nat.nth_strictMono f (by omega)
  have g : n ≤ b - a := z
  have m : 2 ≤ a := (Nat.prime_nth_prime (i - 1)).two_le
  have c : Nat.count Nat.Prime a = i - 1 := Nat.count_nth_of_infinite f _
  have d : Nat.count Nat.Prime b = i := Nat.count_nth_of_infinite f _
  have e : Nat.count Nat.Prime (a + 1) = i := by
    rw [Nat.count_succ, c, if_pos (Nat.prime_nth_prime (i - 1))]
    omega
  set k := (a + n - 1) / n with h
  have u : a ≤ k * n := by
    have p := Nat.div_add_mod (a + n - 1) n
    have q := Nat.mod_lt (a + n - 1) x
    rw [← h, mul_comm] at p
    generalize k * n = t at *
    omega
  have v : k * n ≤ a + n - 1 := by
    rw [h]
    exact Nat.div_mul_le_self _ _
  refine ⟨k, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at u; omega
    · exact h
  · rw [Nat.primeCounting, Nat.primeCounting']
    apply le_antisymm
    · rw [← d]
      exact Nat.count_monotone _ (by omega)
    · rw [← e]
      exact Nat.count_monotone _ (by omega)

