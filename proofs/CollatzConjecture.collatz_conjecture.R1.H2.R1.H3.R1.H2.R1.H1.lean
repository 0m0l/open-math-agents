import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace CollatzSieve1024
open CollatzConjecture

private def advance : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, ab => some ab
  | i + 1, (a, b) =>
    if a % 2 = 0 then advance i (if b % 2 = 0 then (a / 2, b / 2) else (3 * a, 3 * b + 1)) else none

private theorem step (c b q : ℕ) :
    collatzStep (2 * (c * q) + b) =
      if b % 2 = 0 then c * q + b / 2 else 3 * (2 * c) * q + (3 * b + 1) := by
  simp only [collatzStep, Nat.even_iff]
  split_ifs <;> first | omega | ring

private theorem advance_correct {i a b c d : ℕ} (q : ℕ) (h : advance i (a, b) = some (c, d)) :
    collatzStep^[i] (a * q + b) = c * q + d := by
  induction i generalizing a b with
  | zero =>
    simp [advance] at h
    simp [← h.1, ← h.2]
  | succ i ih =>
    by_cases ha : a % 2 = 0
    · obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
      rw [Function.iterate_succ_apply, Nat.mul_assoc, step c b q]
      split
      · next hb => simp [advance, hb] at h; exact ih h
      · next hb => simp [advance, hb] at h; exact ih h
    · simp [advance, ha] at h

private def descends (r i : ℕ) : Bool :=
  match advance i (1024, r) with
  | some (a, b) => decide (a ≤ 1024 ∧ b < r) || decide (r < 1000 ∧ a ≤ 1024 ∧ a + b < 1024 + r)
  | none => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem certificate : ∀ r ∈ Finset.range 1024, (r % 4 = 3 ∧ r ∉ ([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255,283,303,319,327,359,383,411,415,447,463,479,487,495,511,539,543,559,603,615,623,639,667,671,679,703,719,743,751,763,767,795,799,831,839,859,871,879,895,927,935,959,991,1007,1019,1023] : List ℕ)) →
    ∃ i : Fin 17, descends r ↑i = true := by
  decide +kernel

end CollatzSieve1024

open CollatzSieve1024 CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hn hmod hr
  obtain ⟨i, hi⟩ := certificate (n % 1024) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) ⟨by omega, hr⟩
  cases h : advance ↑i (1024, n % 1024) with
  | none => simp [descends, h] at hi
  | some ab =>
    obtain ⟨a, b⟩ := ab
    simp [descends, h] at hi
    have hiter := advance_correct (n / 1024) h
    rw [Nat.div_add_mod] at hiter
    have hdm := Nat.div_add_mod n 1024
    refine ⟨↑i, ?_⟩
    rcases hi with ⟨hi, hb⟩ | ⟨hr, hi, hi'⟩
    · have := Nat.mul_le_mul_right (n / 1024) hi
      omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n / 1024 by omega)
      rw [hd] at hiter hdm
      have := Nat.mul_le_mul_right d hi
      linarith
