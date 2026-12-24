import Mathlib

/-! Source: https://mathoverflow.net/questions/431330 -/

namespace OMA.S_mo_431330

open FreeGroup

def BasisSets (n r : ℕ) :=
  {S : Set (FreeGroup (Fin (n + 1))) //
    (∃ e : FreeGroup (Fin (n + 1)) ≃* FreeGroup (Fin (n + 1)),
      S = Set.range (fun i : Fin (n + 1) => e (of i))) ∧
    ∀ g ∈ S, norm g ≤ r}

/-- Upper and lower estimates on the number of unordered free bases with a bound on the reduced word lengths. -/
theorem main : ∀ n r : ℕ, n ^ r ≤ Nat.card (BasisSets n (r + 1)) ∧
  Nat.card (BasisSets n (r + 1)) ≤ ((r + 2) * ((n + 1) * 2) ^ (r + 1)) ^ (n + 1) := by sorry

end OMA.S_mo_431330
