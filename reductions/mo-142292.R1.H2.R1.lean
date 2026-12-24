import OMAReductions.R_mo_142292_R1
import Mathlib

/-!
  Threshold split for H2 of mo-142292.R1 at K = 4.
  For every K ≤ 4, k = 4 satisfies k ≥ K and Nat.fermatNumber 4 = 65537 is prime.
  The leftover is every K > 4.
-/

namespace OMA.R_mo_142292_R1_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 4 → ∃ k ≥ K, (Nat.fermatNumber k).Prime

def H2 : Prop :=
  ∀ K : ℕ, 4 < K → ∃ k ≥ K, (Nat.fermatNumber k).Prime

theorem H1_holds : H1 := by
  intro K hK
  exact ⟨4, hK, by norm_num [Nat.fermatNumber]⟩

theorem main : H1 → H2 → OMA.R_mo_142292_R1.H2 := by
  intro h1 h2 K
  rcases Nat.lt_or_ge 4 K with h | h
  · exact h2 K h
  · exact h1 K h

end OMA.R_mo_142292_R1_H2_R1
