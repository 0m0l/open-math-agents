import Mathlib
/-! # homotopy type of complement of subspace arrangement
Source: MathOverflow question 18752
The complement in real four-space excludes points for which both coordinates
in any of the pairs (z, w), (x, w), (y, z), or (x, y) are integers.
The complement has the subspace topology. Being a K(π, 1) means that it is
path-connected and its homotopy groups in every degree at least two are trivial
at every basepoint. -/
namespace OMA.S_mo_18752

theorem main :
    let Z : Set ℝ := Set.range (fun k : ℤ => (k : ℝ))
    let M₁ : Set (Fin 4 → ℝ) := {p | p 2 ∈ Z ∧ p 3 ∈ Z}
    let M₂ : Set (Fin 4 → ℝ) := {p | p 0 ∈ Z ∧ p 3 ∈ Z}
    let M₃ : Set (Fin 4 → ℝ) := {p | p 1 ∈ Z ∧ p 2 ∈ Z}
    let M₄ : Set (Fin 4 → ℝ) := {p | p 0 ∈ Z ∧ p 1 ∈ Z}
    let X : Type := ↥((M₁ ∪ M₂ ∪ M₃ ∪ M₄)ᶜ)
    PathConnectedSpace X ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ x : X, Subsingleton (HomotopyGroup.Pi n X x)) := by
  sorry

end OMA.S_mo_18752