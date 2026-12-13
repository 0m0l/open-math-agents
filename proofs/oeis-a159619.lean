import OMAStatements.S_oeis_a159619
import Mathlib.Tactic

open OMA.S_oeis_a159619

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a159619.main) := by
  intro H
  have g {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (ho : ∀ m < k, m ∉ s) : sInf s = k :=
    (Nat.sInf_le hk).antisymm (not_lt.mp fun lt => ho _ lt (Nat.sInf_mem ⟨k, hk⟩))
  have v1 : a026491 1 = 4 := g (by decide) fun m hm => by interval_cases m <;> decide
  have v2 : a026491 2 = 5 := by rw [a026491, v1]; exact g (by decide) fun m _ ⟨_, _⟩ => by omega
  have h5 := H 1 le_rfl
  have : 5 < a026491 3 := by rw [a026491, v2]; exact (Nat.sInf_mem (s := {k | 5 < k ∧ a001285 (k - 1) = a001285 2}) ⟨8, by decide⟩).1
  change (4 : ℤ) = (a026491 3 : ℤ) - 1 at h5
  omega
