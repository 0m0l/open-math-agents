import Mathlib

/-!
# A relative Kuiper theorem

Source: https://mathoverflow.net/questions/307722

Let H₀ be an infinite-dimensional separable real Hilbert space and let H₁ be a real
Hilbert space continuously included in H₀ by a compact, injective linear map j with
dense range. Is the group of orthogonal automorphisms of H₀ whose restriction is
a bounded linear automorphism of H₁ path-connected in the sum of the two operator
norms? The source also asks about contractibility, which implies path-connectedness.

Represent an operator by the pair of its actions on H₀ and H₁.
The product topology on the pair is the topology of the sum of the operator norms.
-/

namespace OMA.S_mo_307722

/-- The relative orthogonal group with the topology of the two operator norms. -/
abbrev RelativeGroup {H₀ H₁ : Type} [NormedAddCommGroup H₀] [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₀] [NormedSpace ℝ H₁] (j : H₁ →L[ℝ] H₀) :=
  {AB : (H₀ →L[ℝ] H₀) × (H₁ →L[ℝ] H₁) //
    Isometry AB.1 ∧ Function.Surjective AB.1 ∧ Function.Bijective AB.2 ∧
      AB.1.comp j = j.comp AB.2}

theorem main : ∀ (H₀ H₁ : Type) [NormedAddCommGroup H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₀] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₀] [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₀]
    (hInfinite : ¬ FiniteDimensional ℝ H₀) (j : H₁ →L[ℝ] H₀)
    (hj : Function.Injective j) (hd : DenseRange j) (hc : IsCompactOperator j),
    PathConnectedSpace (RelativeGroup j) := by sorry

end OMA.S_mo_307722
