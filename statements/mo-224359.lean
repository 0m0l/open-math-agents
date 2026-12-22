import Mathlib

namespace OMA.S_mo_224359

/-- The character of the permutation representation Ind_{S_2 ≀ S_2}^{S_4}(1) at σ ∈ S_4,
    equal to the number of fixed-point-free involutions in S_4 commuting with σ
    (equivalently, the number of pairings of Fin 4 fixed by σ). -/
def plethysmChar (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun τ : Equiv.Perm (Fin 4) =>
    τ * τ = 1 ∧ (∀ i : Fin 4, τ i ≠ i) ∧ σ * τ = τ * σ)).card

/-- For S_4, the plethysm representation s_2 ∘ s_2 = Ind_{S_2 ≀ S_2}^{S_4}(1) has dimension 3,
    inner product 1 with the trivial character χ_{(4)}, and norm-squared 2,
    confirming the irreducible decomposition V_{(4)} ⊕ V_{(2,2)} matching s_2 ∘ s_2 = s_4 + s_{2,2}. -/
theorem main :
    plethysmChar 1 = 3 ∧
    (∑ σ : Equiv.Perm (Fin 4), plethysmChar σ) = 24 ∧
    (∑ σ : Equiv.Perm (Fin 4), (plethysmChar σ) ^ 2) = 48 := by
  sorry

end OMA.S_mo_224359
