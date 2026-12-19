import Mathlib

/-!
# Affine realization of a topological suspension

Source: https://mathoverflow.net/questions/401200

“Let `X` be an affine variety. My question is does there exist another affine variety
with the homotopy type of the suspension of `X`?”

Here affine varieties are complex affine algebraic sets, allowing reducible sets.
Their complex points have the Euclidean subspace topology. The suspension is
unreduced, with one pole for each end of the cylinder. As a double mapping
cylinder it has two poles even when the input is empty. The claim asks for an
actual homotopy equivalence. The author's comment about shifting homology is
a related question about an invariant.
-/

namespace OMA.S_mo_401200

open scoped unitInterval

/-- The common zero locus in complex affine space, equipped with the subspace topology. -/
def zeroLocus {n : ℕ} (F : Set (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ p ∈ F, MvPolynomial.eval x p = 0}

/-- Attach the ends of the cylinder to distinct poles. -/
inductive SuspensionRel (X : Type) : (X × I) ⊕ Bool → (X × I) ⊕ Bool → Prop
  | lower (x : X) : SuspensionRel X (.inl (x, 0)) (.inr false)
  | upper (x : X) : SuspensionRel X (.inl (x, 1)) (.inr true)

/-- The unreduced suspension with its quotient topology. -/
abbrev Suspension (X : Type) := Quot (SuspensionRel X)

theorem main : ∀ (n : ℕ) (F : Set (MvPolynomial (Fin n) ℂ)),
    ∃ (m : ℕ) (G : Set (MvPolynomial (Fin m) ℂ)),
      Nonempty (ContinuousMap.HomotopyEquiv (Suspension (zeroLocus F)) (zeroLocus G)) := by
  sorry

end OMA.S_mo_401200
