import Mathlib

/-!
# Non-isomorphic short exact sequences on isomorphic objects

Source: https://mathoverflow.net/questions/373146

Formalizes Question 1 of MathOverflow 373146, specialized to the smooth projective variety
`X = ℙ¹_k` over an arbitrary field `k` (so a refutation of `main` refutes the general question
over smooth projective varieties).

Over the standard affine cover `U₀ = Spec R[x]`, `U₁ = Spec R[x⁻¹]`, `U₀₁ = Spec R[x, x⁻¹]` of
`ℙ¹_R` (with `R = k` for `ℙ¹_k` and `R = k[t]` for `ℙ¹_k × 𝔸¹_k`), every algebraic vector bundle
trivializes on `U₀` and `U₁` (by Quillen-Suslin over `k[x]` and `k[x, t]`), so the category of
finite-rank algebraic vector bundles on `ℙ¹_R` is equivalent to invertible gluing transition
matrices `G ∈ GL_r(R[x, x⁻¹])` with morphisms `(φ₀, φ₁)` over `R[x]` and `R[x⁻¹]` satisfying
`φ₁ * G = H * φ₀`.

Two extensions `SE1`, `SE2` of `P` by `N` with Čech 1-cocycles `e₁, e₂ ∈ M_{rN × rP}(k[x, x⁻¹])`
have transition matrices `extTrans GN GP eᵢ = [[GN, eᵢ], [0, GP]]`. We require that their middle
bundles are isomorphic (`IsVBIso`) and that `SE1`, `SE2` are non-isomorphic as short exact
sequences even allowing arbitrary bundle automorphisms of `N` and `P` (`¬ IsSESIso`).
The linear deformation `Def1` on `ℙ¹_k × 𝔸¹_k` corresponds to `(1 - t) · e₁ + t · e₂` (giving
`SE1` at `t = 0` and `SE2` at `t = 1`), and its flip `Def2` corresponds to `(1 - t) · e₂ + t · e₁`
(pullback of `Def1` along `t ↦ 1 - t`). Question 1 asks whether `Def1 ≅ Def2` as vector bundles
on `ℙ¹_k × 𝔸¹_k`.
-/

namespace OMA.S_mo_373146

/-- `f ∈ R[x]` inside `R[x, x⁻¹]`: all negative-degree Laurent coefficients vanish. -/
def InPos {R : Type*} [CommRing R] (f : LaurentPolynomial R) : Prop :=
  ∀ n : ℤ, n < 0 → f.coeff n = 0

/-- `f ∈ R[x⁻¹]` inside `R[x, x⁻¹]`: all positive-degree Laurent coefficients vanish. -/
def InNeg {R : Type*} [CommRing R] (f : LaurentPolynomial R) : Prop :=
  ∀ n : ℤ, 0 < n → f.coeff n = 0

/-- Matrix with entries in `R[x]`. -/
def MatInPos {R : Type*} [CommRing R] {I J : Type*}
    (A : Matrix I J (LaurentPolynomial R)) : Prop :=
  ∀ i j, InPos (A i j)

/-- Matrix with entries in `R[x⁻¹]`. -/
def MatInNeg {R : Type*} [CommRing R] {I J : Type*}
    (A : Matrix I J (LaurentPolynomial R)) : Prop :=
  ∀ i j, InNeg (A i j)

/-- A rank-`|I|` algebraic vector bundle on `ℙ¹_R` (over its standard affine cover
`U₀ = Spec R[x]`, `U₁ = Spec R[x⁻¹]`, `U₀₁ = Spec R[x, x⁻¹]`) is represented by an invertible
gluing transition matrix `G ∈ GL_{|I|}(R[x, x⁻¹])`. -/
def IsVB {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I (LaurentPolynomial R)) : Prop :=
  ∃ Ginv : Matrix I I (LaurentPolynomial R), G * Ginv = 1 ∧ Ginv * G = 1

/-- A morphism of vector bundles from `G` to `H` on `ℙ¹_R` is a pair of matrices `(φ₀, φ₁)`
over `R[x]` and `R[x⁻¹]` respectively satisfying the gluing identity `φ₁ * G = H * φ₀`. -/
def IsVBMor {R : Type*} [CommRing R] {I J : Type*} [Fintype I] [Fintype J]
    (G : Matrix I I (LaurentPolynomial R)) (H : Matrix J J (LaurentPolynomial R))
    (φ₀ φ₁ : Matrix J I (LaurentPolynomial R)) : Prop :=
  MatInPos φ₀ ∧ MatInNeg φ₁ ∧ φ₁ * G = H * φ₀

/-- Two vector bundles `G` and `H` on `ℙ¹_R` are isomorphic iff there exist mutually inverse
bundle morphisms between them. -/
def IsVBIso {R : Type*} [CommRing R] {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (G : Matrix I I (LaurentPolynomial R)) (H : Matrix J J (LaurentPolynomial R)) : Prop :=
  ∃ (φ₀ φ₁ : Matrix J I (LaurentPolynomial R)) (ψ₀ ψ₁ : Matrix I J (LaurentPolynomial R)),
    IsVBMor G H φ₀ φ₁ ∧ IsVBMor H G ψ₀ ψ₁ ∧
    ψ₀ * φ₀ = 1 ∧ ψ₁ * φ₁ = 1 ∧ φ₀ * ψ₀ = 1 ∧ φ₁ * ψ₁ = 1

/-- The extension vector bundle on `ℙ¹_R` of `GP` by `GN` with Čech 1-cocycle `e`,
having block upper-triangular transition matrix `[[GN, e], [0, GP]]`. -/
noncomputable def extTrans {R : Type*} [CommRing R] {I J : Type*}
    (GN : Matrix I I (LaurentPolynomial R)) (GP : Matrix J J (LaurentPolynomial R))
    (e : Matrix I J (LaurentPolynomial R)) : Matrix (I ⊕ J) (I ⊕ J) (LaurentPolynomial R) :=
  Matrix.fromBlocks GN e 0 GP

/-- Canonical inclusion matrix `N → E(e)` (identical on both affine charts). -/
noncomputable def extIncl {R : Type*} [CommRing R] (I J : Type*) [DecidableEq I] :
    Matrix (I ⊕ J) I (LaurentPolynomial R) :=
  Matrix.of fun r i => match r with
    | Sum.inl i' => if i' = i then 1 else 0
    | Sum.inr _ => 0

/-- Canonical projection matrix `E(e) → P` (identical on both affine charts). -/
noncomputable def extProj {R : Type*} [CommRing R] (I J : Type*) [DecidableEq J] :
    Matrix J (I ⊕ J) (LaurentPolynomial R) :=
  Matrix.of fun j c => match c with
    | Sum.inl _ => 0
    | Sum.inr j' => if j = j' then 1 else 0

/-- Two short exact sequences `0 → N → E(e₁) → P → 0` and `0 → N → E(e₂) → P → 0` on `ℙ¹_R`
are isomorphic iff there exist bundle isomorphisms `α : N ≅ N`, `β : E(e₁) ≅ E(e₂)`, and
`γ : P ≅ P` making both squares commute on `U₀` and `U₁`. -/
def IsSESIso {R : Type*} [CommRing R] {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (GN : Matrix I I (LaurentPolynomial R)) (GP : Matrix J J (LaurentPolynomial R))
    (e₁ e₂ : Matrix I J (LaurentPolynomial R)) : Prop :=
  ∃ (α₀ α₁ α₀' α₁' : Matrix I I (LaurentPolynomial R))
    (β₀ β₁ β₀' β₁' : Matrix (I ⊕ J) (I ⊕ J) (LaurentPolynomial R))
    (γ₀ γ₁ γ₀' γ₁' : Matrix J J (LaurentPolynomial R)),
    IsVBMor GN GN α₀ α₁ ∧ IsVBMor GN GN α₀' α₁' ∧
    α₀' * α₀ = 1 ∧ α₁' * α₁ = 1 ∧ α₀ * α₀' = 1 ∧ α₁ * α₁' = 1 ∧
    IsVBMor (extTrans GN GP e₁) (extTrans GN GP e₂) β₀ β₁ ∧
    IsVBMor (extTrans GN GP e₂) (extTrans GN GP e₁) β₀' β₁' ∧
    β₀' * β₀ = 1 ∧ β₁' * β₁ = 1 ∧ β₀ * β₀' = 1 ∧ β₁ * β₁' = 1 ∧
    IsVBMor GP GP γ₀ γ₁ ∧ IsVBMor GP GP γ₀' γ₁' ∧
    γ₀' * γ₀ = 1 ∧ γ₁' * γ₁ = 1 ∧ γ₀ * γ₀' = 1 ∧ γ₁ * γ₁' = 1 ∧
    β₀ * extIncl I J = extIncl I J * α₀ ∧
    β₁ * extIncl I J = extIncl I J * α₁ ∧
    extProj I J * β₀ = γ₀ * extProj I J ∧
    extProj I J * β₁ = γ₁ * extProj I J

/-- Coefficient ring map `R[x, x⁻¹] →+* S[x, x⁻¹]` induced by `φ : R →+* S`. -/
noncomputable def mapLP {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.liftNCRingHom (LaurentPolynomial.C.comp φ)
    (AddMonoidAlgebra.of S ℤ) (fun _ _ => mul_comm _ _)

/-- Pullback of a matrix over `k[x, x⁻¹]` along `pr₁ : ℙ¹_k × 𝔸¹_k → ℙ¹_k`. -/
noncomputable def pullbackMat {k : Type*} [CommRing k] {I J : Type*}
    (A : Matrix I J (LaurentPolynomial k)) :
    Matrix I J (LaurentPolynomial (Polynomial k)) :=
  A.map (mapLP Polynomial.C)

/-- Linear deformation cocycle `(1 - t) · e₁ + t · e₂` over `k[t][x, x⁻¹]`. -/
noncomputable def defCocycle {k : Type*} [CommRing k] {I J : Type*}
    (e₁ e₂ : Matrix I J (LaurentPolynomial k)) :
    Matrix I J (LaurentPolynomial (Polynomial k)) :=
  LaurentPolynomial.C ((1 : Polynomial k) - Polynomial.X) • pullbackMat e₁ +
  LaurentPolynomial.C (Polynomial.X : Polynomial k) • pullbackMat e₂

/-- The linear deformation bundle on `ℙ¹_k × 𝔸¹_k` deforming `SE1` (`t = 0`) to `SE2` (`t = 1`). -/
noncomputable def defTrans {k : Type*} [CommRing k] {I J : Type*}
    (GN : Matrix I I (LaurentPolynomial k)) (GP : Matrix J J (LaurentPolynomial k))
    (e₁ e₂ : Matrix I J (LaurentPolynomial k)) :
    Matrix (I ⊕ J) (I ⊕ J) (LaurentPolynomial (Polynomial k)) :=
  extTrans (pullbackMat GN) (pullbackMat GP) (defCocycle e₁ e₂)

/-- Question 1 of MO 373146 (on `X = ℙ¹_k`): whether the linear deformation `Def1` from `SE1` to
`SE2` on `ℙ¹_k × 𝔸¹_k` is always isomorphic to its flip `Def2` from `SE2` to `SE1`. -/
theorem main :
    ∀ (k : Type) [Field k] (rN rP : ℕ)
      (GN : Matrix (Fin rN) (Fin rN) (LaurentPolynomial k))
      (GP : Matrix (Fin rP) (Fin rP) (LaurentPolynomial k))
      (e₁ e₂ : Matrix (Fin rN) (Fin rP) (LaurentPolynomial k)),
      IsVB GN → IsVB GP →
      IsVBIso (extTrans GN GP e₁) (extTrans GN GP e₂) →
      ¬ IsSESIso GN GP e₁ e₂ →
      IsVBIso (defTrans GN GP e₁ e₂) (defTrans GN GP e₂ e₁) := by
  sorry

end OMA.S_mo_373146
