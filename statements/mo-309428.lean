import Mathlib

/-!
# Maximal separable subalgebras of semisimple algebras

Source: https://mathoverflow.net/questions/309428
Credit: @kent234535

The question asks whether maximal separable subalgebras of a finite-dimensional semisimple
algebra over a field are of unique dimension, isomorphic, or conjugate. Since conjugate
subalgebras are isomorphic and isomorphic finite-dimensional `k`-algebras have the same
`k`-dimension, we formalize the weakest of the three properties (uniqueness of `k`-dimension);
refuting it refutes isomorphism and conjugacy as well.

A finite-dimensional `k`-algebra `S` is separable over `k` if `E ⊗[k] S` is semisimple for
every field extension `E` of `k`.
-/

namespace OMA.S_mo_309428

open scoped TensorProduct

/-- A `k`-algebra `S` is separable over `k` if every base change `E ⊗[k] S` to a field
extension `E / k` is a semisimple ring. -/
def IsSeparableAlgebra (k S : Type) [Field k] [Ring S] [Algebra k S] : Prop :=
  ∀ (E : Type) [Field E] [Algebra k E], IsSemisimpleRing (E ⊗[k] S)

/-- A `k`-subalgebra `S` of `A` is a maximal separable subalgebra if `S` is separable over `k`
and no strictly larger `k`-subalgebra of `A` is separable over `k`. -/
def IsMaximalSeparable {k A : Type} [Field k] [Ring A] [Algebra k A]
    (S : Subalgebra k A) : Prop :=
  IsSeparableAlgebra k S ∧
    ∀ T : Subalgebra k A, S ≤ T → IsSeparableAlgebra k T → T = S

/-- Do any two maximal separable subalgebras of a finite-dimensional semisimple `k`-algebra
have the same `k`-dimension? -/
theorem main :
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
      [IsSemisimpleRing A] (S₁ S₂ : Subalgebra k A),
      IsMaximalSeparable S₁ → IsMaximalSeparable S₂ →
        Module.finrank k S₁ = Module.finrank k S₂ := by
  sorry

end OMA.S_mo_309428
