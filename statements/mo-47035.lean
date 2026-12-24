import Mathlib
/-
Source: https://mathoverflow.net/questions/47035
Credit: @Kay0k1
Abstract triangulation graph reduction: given completeness and soundness of moves for sphere recognition, each finite input set admits one uniform move budget deciding recognition. Intermediate vertices unrestricted. No computable growth estimate or proof of topological premises.
-/

namespace OMA.S_mo_47035

theorem main :
  ∀ (T : Type) (move : T → T → Prop) (sphere : T → Prop) (standard : T),
    (∀ t, sphere t ↔ ∃ p : List T, (t :: p).IsChain move ∧ (t :: p).getLast? = some standard) →
    ∀ inputs : Finset T, ∃ B : ℕ, ∀ t ∈ inputs, sphere t ↔
      ∃ p : List T, p.length ≤ B ∧ (t :: p).IsChain move ∧ (t :: p).getLast? = some standard := by
  sorry

end OMA.S_mo_47035
