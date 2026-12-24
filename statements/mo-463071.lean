import Mathlib

/-!
# Finite generation of stack cohomology

Source: https://mathoverflow.net/questions/463071, the de Rham version.

For the classifying stack of the additive group over a field of positive
characteristic, the atlas Spec(k) has nerve with n-simplices affine n-space.
The first cohomology of its Čech–de Rham complex is exactly the submodule
of closed additive polynomials defined below. In total degree one, the
only cochains are functions on the first nerve level, since the atlas
itself has no 1-forms. The degree-zero differential is zero. The two
components of the degree-one differential are the polynomial derivative
and the alternating sum of pullbacks along the three face maps.

Thus infinite dimension in degree one obstructs finite generation of the
de Rham cohomology algebra, whose degree-zero part is the base field.
-/

namespace OMA.S_mo_463071

variable (k : Type*) [Field k]

abbrev TwoVariables := MvPolynomial (Fin 2) k

noncomputable def cechDifferential : Polynomial k →ₗ[k] TwoVariables k :=
  let x : TwoVariables k := MvPolynomial.X 0
  let y : TwoVariables k := MvPolynomial.X 1
  (Polynomial.aeval (R := k) y).toLinearMap -
    (Polynomial.aeval (R := k) (x + y)).toLinearMap +
    (Polynomial.aeval (R := k) x).toLinearMap

noncomputable def firstDeRhamBGa : Submodule k (Polynomial k) :=
  (cechDifferential k).ker ⊓ (Polynomial.derivative (R := k)).ker

theorem main :
    ∀ (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      ¬ FiniteDimensional k (firstDeRhamBGa k) := by
  sorry

end OMA.S_mo_463071
