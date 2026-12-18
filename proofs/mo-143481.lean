import OMAStatements.S_mo_143481
import Mathlib

namespace OMA.MO143481

open OMA.S_mo_143481

open OMA.S_mo_143481

theorem main' : 
    IsHereditary InductiveReals ∧
    (∀ S : Set ℝ, IsHereditary S → InductiveReals ⊆ S) ∧
    (∀ r : ℝ, r ∈ InductiveReals ↔ ∃ n : ℕ, (n : ℝ) = r)
    := by
  refine ⟨?_, ?_, ?_⟩
  · refine And.intro ?_ ?_
    · intro S hS
      exact hS.1
    · intro x hx S hS
      exact hS.2 x (hx S hS)
  · intro S hS r hr
    exact hr S hS
  · intro r
    constructor
    · intro hr
      have hS : IsHereditary {r : ℝ | ∃ n : ℕ, (n : ℝ) = r} := by
        refine And.intro ⟨0, Nat.cast_zero⟩ ?_
        rintro x ⟨n, hn⟩
        exact ⟨n + 1, by rw [Nat.cast_add, Nat.cast_one, hn]⟩
      exact hr _ hS
    · rintro ⟨n, rfl⟩ S hS
      induction n with
      | zero =>
        rw [Nat.cast_zero]
        exact hS.1
      | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one]
        exact hS.2 _ ih

end OMA.MO143481

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := by
  exact OMA.MO143481.main'
