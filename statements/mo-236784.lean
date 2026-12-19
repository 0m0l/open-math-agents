import Mathlib

/-!
# Moment map of equivariant line bundles
Source: https://mathoverflow.net/questions/236784

Local Cartan-formula calculation on differential forms in a line-bundle frame.
Multiplication in A is wedge product. We use only the degree-one case of
contraction's graded Leibniz rule, with first argument the connection form θ.
The degree-zero form i θ is the function θ(V). With ∇ = d + θ∧ and L given
by Cartan's formula, the difference acts by the negative of this function.
-/

namespace OMA.S_mo_236784

theorem main : ∀ (A : Type*) [Ring A] (d i : A →+ A) (θ : A),
    (∀ x : A, i (θ * x) = i θ * x - θ * i x) →
    let nabla := fun x => d x + θ * x
    let L := fun x => d (i x) + i (d x)
    ∀ x : A, L x - (i (nabla x) + nabla (i x)) = -(i θ) * x := by
  sorry

end OMA.S_mo_236784
