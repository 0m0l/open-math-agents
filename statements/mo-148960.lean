import Mathlib

/-!
# Statement for mo-148960: Number fields of maximal degree inside the endomorphism ring of a Hodge structure

We formalize pure rational Hodge structures, their endomorphism rings, polarizability,
effectiveness, and CM number fields, and state the question asking whether a number field `F`
embedding into the Hodge-structure endomorphism algebra `End_HS(H)` with `[F : ℚ] = dim_ℚ H`
must be a CM field.
-/

namespace OMA.S_mo_148960

open scoped TensorProduct

/-- Complex conjugation acting on `ℂ ⊗[ℚ] H` via conjugation on the left tensor factor. -/
noncomputable def conjC (H : Type) [AddCommGroup H] [Module ℚ H] :
    (ℂ ⊗[ℚ] H) →ₗ[ℚ] (ℂ ⊗[ℚ] H) :=
  TensorProduct.map (Complex.conjAe.toLinearMap.restrictScalars ℚ) LinearMap.id

/-- The `ℚ`-bilinear (in fact `ℂ`-bilinear) extension of a `ℚ`-bilinear form `Q` on `H`
to `ℂ ⊗[ℚ] H`. -/
noncomputable def complexifyBilin {H : Type} [AddCommGroup H] [Module ℚ H]
    (Q : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) :
    (ℂ ⊗[ℚ] H) →ₗ[ℚ] (ℂ ⊗[ℚ] H) →ₗ[ℚ] ℂ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℚ
      (fun (z₁ : ℂ) (v₁ : H) =>
        TensorProduct.lift
          (LinearMap.mk₂ ℚ
            (fun (z₂ : ℂ) (v₂ : H) => z₁ * z₂ * ((Q v₁ v₂ : ℚ) : ℂ))
            (fun a b _ => by simp [add_mul, mul_add])
            (fun c a _ => by simp [Algebra.smul_def]; ring)
            (fun a _ _ => by simp [map_add, mul_add])
            (fun c a _ => by simp [Algebra.smul_def]; ring)))
      (fun a b _ => TensorProduct.ext' fun z₂ v₂ => by simp [add_mul])
      (fun c a _ => TensorProduct.ext' fun z₂ v₂ => by simp [Algebra.smul_def]; ring)
      (fun a _ _ => TensorProduct.ext' fun z₂ v₂ => by simp [map_add, mul_add])
      (fun c a _ => TensorProduct.ext' fun z₂ v₂ => by simp [Algebra.smul_def]; ring))

/-- A pure rational Hodge structure of weight `weight : ℤ` on a finite-dimensional
`ℚ`-vector space `carrier`. -/
structure PureHodgeStructure where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  moduleQ : Module ℚ carrier
  finiteDimensional : FiniteDimensional ℚ carrier
  weight : ℤ
  piece : ℤ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] carrier)
  pure_support : ∀ p q : ℤ, p + q ≠ weight → piece p q = ⊥
  hodge_symm : ∀ p q : ℤ, ∀ u : ℂ ⊗[ℚ] carrier, u ∈ piece p q ↔ conjC carrier u ∈ piece q p
  hodge_indep : iSupIndep (fun p : ℤ => piece p (weight - p))
  hodge_top : (⨆ p : ℤ, piece p (weight - p)) = ⊤

instance instAddCommGroupCarrier (H : PureHodgeStructure) : AddCommGroup H.carrier :=
  H.addCommGroup

instance instModuleQCarrier (H : PureHodgeStructure) : Module ℚ H.carrier :=
  H.moduleQ

instance instFiniteDimensionalCarrier (H : PureHodgeStructure) :
    FiniteDimensional ℚ H.carrier :=
  H.finiteDimensional

/-- A pure Hodge structure is effective if `H^{p, q} = ⊥` whenever `p < 0` or `q < 0`. -/
def PureHodgeStructure.IsEffective (H : PureHodgeStructure) : Prop :=
  ∀ p q : ℤ, p < 0 ∨ q < 0 → H.piece p q = ⊥

/-- The `ℚ`-algebra of Hodge-structure endomorphisms of `H`: `ℚ`-linear endomorphisms
whose `ℂ`-linear base change preserves each `(p, q)`-component. -/
noncomputable def PureHodgeStructure.EndHS (H : PureHodgeStructure) :
    Subalgebra ℚ (Module.End ℚ H.carrier) where
  carrier :=
    { f : H.carrier →ₗ[ℚ] H.carrier |
      ∀ p q : ℤ, ∀ u ∈ H.piece p q, f.baseChange ℂ u ∈ H.piece p q }
  mul_mem' {f g} hf hg p q u hu := by
    rw [LinearMap.baseChange_mul]
    exact hf p q _ (hg p q u hu)
  one_mem' p q u hu := by
    rw [LinearMap.baseChange_one]
    exact hu
  add_mem' {f g} hf hg p q u hu := by
    rw [LinearMap.baseChange_add, LinearMap.add_apply]
    exact (H.piece p q).add_mem (hf p q u hu) (hg p q u hu)
  zero_mem' p q u _ := by
    rw [LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact (H.piece p q).zero_mem
  algebraMap_mem' r p q u hu := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul, LinearMap.baseChange_one]
    change r • u ∈ H.piece p q
    rw [← IsScalarTower.algebraMap_smul ℂ r u]
    exact (H.piece p q).smul_mem _ hu

/-- A polarization on a pure rational Hodge structure `H` of weight `w`: a `(-1)^w`-symmetric
`ℚ`-bilinear form whose `ℂ`-bilinear extension satisfies the Riemann-Hodge orthogonality
and positivity relations. -/
def PureHodgeStructure.IsPolarization (H : PureHodgeStructure)
    (Q : H.carrier →ₗ[ℚ] H.carrier →ₗ[ℚ] ℚ) : Prop :=
  (∀ x y : H.carrier, Q x y = (-1 : ℚ) ^ H.weight * Q y x) ∧
  (∀ p₁ q₁ p₂ q₂ : ℤ, (p₁ ≠ q₂ ∨ q₁ ≠ p₂) →
    ∀ u ∈ H.piece p₁ q₁, ∀ v ∈ H.piece p₂ q₂, complexifyBilin Q u v = 0) ∧
  (∀ p q : ℤ, ∀ u ∈ H.piece p q, u ≠ 0 →
    (Complex.I ^ (p - q) * complexifyBilin Q u (conjC H.carrier u)).im = 0 ∧
    0 < (Complex.I ^ (p - q) * complexifyBilin Q u (conjC H.carrier u)).re)

/-- A pure rational Hodge structure is polarizable if it admits a polarization. -/
def PureHodgeStructure.IsPolarizable (H : PureHodgeStructure) : Prop :=
  ∃ Q : H.carrier →ₗ[ℚ] H.carrier →ₗ[ℚ] ℚ, H.IsPolarization Q

/-- Does `F ↪ End_HS(H)` with `[F : ℚ] = dim_ℚ H` (even for an effective polarizable pure
rational Hodge structure with non-Tate Hodge components) imply that `F` is a CM field? -/
theorem main :
    ∀ (H : PureHodgeStructure) (F : Type) [Field F] [NumberField F],
      H.IsEffective →
      H.IsPolarizable →
      (∃ p q : ℤ, p ≠ q ∧ H.piece p q ≠ ⊥) →
      Nonempty (F →+* H.EndHS) →
      Module.finrank ℚ F = Module.finrank ℚ H.carrier →
      NumberField.IsCMField F := by
  sorry

end OMA.S_mo_148960
