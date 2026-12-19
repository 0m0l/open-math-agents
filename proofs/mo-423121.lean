import OMAStatements.S_mo_423121

open OMA.S_mo_423121

theorem OMA.solution : type_of% @OMA.S_mo_423121.main := by
  intro k _ n
  let A := MvPolynomial (Fin n) k
  let b := KaehlerDifferential.mvPolynomialBasis k (Fin n)
  haveI : Module.Free A (KaehlerDifferential k A) := Module.Free.of_basis b
  haveI : Module.Finite A (KaehlerDifferential k A) := Module.Finite.of_basis b
  let e := KaehlerDifferential.linearMapEquivDerivation k A (M := A)
  haveI : Module.Free A (KaehlerDifferential k A →ₗ[A] A) := Module.Free.linearMap _ _ _ _
  haveI : Module.Finite A (KaehlerDifferential k A →ₗ[A] A) := Module.Finite.linearMap _ _ _ _
  haveI : Module.Free A (Derivation k A A) := Module.Free.of_equiv e
  exact ⟨Module.Finite.equiv e, inferInstance⟩
