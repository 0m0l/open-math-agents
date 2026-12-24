import OMAStatements.S_mo_455779
open OMA.S_mo_455779
-- One decide over all 17 entries with Fibonacci indices bounded by 12; larger indices are excluded
-- by Nat.fib_mono.reflect_lt since every entry is below fib 12.
theorem OMA.solution : type_of% @OMA.S_mo_455779.main :=
  have h : ∀ j < 17, L[j]! < Nat.fib 12 ∧ (∀ i < j, ∀ k < 12, Nat.fib k ≠ L[j]! - L[i]!) ∧ ∀ x < L[j]!, L[j - 1]! < x → ∃ i < j, ∃ k < 12, Nat.fib k = x - L[i]! := by decide
  ⟨rfl, fun i j hij hj ⟨k, hk⟩ => (h j hj).2.1 i hij k (Nat.fib_mono.reflect_lt (by have := (h j hj).1; omega)) hk, fun j _ hj x hx1 hx2 => let ⟨i, hi, k, _, hk⟩ := (h j hj).2.2 x hx2 hx1; ⟨i, hi, k, hk⟩⟩
