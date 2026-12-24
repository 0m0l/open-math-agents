import OMAReductions.R_oeis_a166945_R1
import Mathlib

/-! Finite verification of the record-difference property for `n ≤ 200`,
done in chunks of positions. -/

open OMA.S_oeis_a166945

def P (n : ℕ) : Prop :=
  2 ≤ n → (∀ k : ℕ, k < n → 2 ≤ k → diff k < diff n) → 5 < diff n →
    Nat.Prime (diff n) ∧ Nat.Prime (diff n - 2)

instance (n : ℕ) : Decidable (P n) := by unfold P; infer_instance

lemma c0 : ∀ m < 50, P (m) := by decide +kernel
lemma c1 : ∀ m < 50, P (50 + m) := by decide +kernel
lemma c2 : ∀ m < 50, P (100 + m) := by decide +kernel
lemma c3 : ∀ m < 51, P (150 + m) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a166945_R1.H1 := by
  intro n hn h2 hrec hgt
  have : P n := by
    by_cases h : n < 50
    · exact c0 n h
    by_cases h' : n < 100
    · simpa [Nat.add_sub_cancel' (by omega : 50 ≤ n)] using c1 (n - 50) (by omega)
    by_cases h'' : n < 150
    · simpa [Nat.add_sub_cancel' (by omega : 100 ≤ n)] using c2 (n - 100) (by omega)
    · simpa [Nat.add_sub_cancel' (by omega : 150 ≤ n)] using c3 (n - 150) (by omega)
  exact this h2 (fun k hk1 hk2 => hrec k hk2 hk1) hgt
