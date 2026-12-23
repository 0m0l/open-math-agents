import Mathlib

/-!
# Failure of algebraic ℓ-adic rigidity for Milnor K-theory

Source: https://mathoverflow.net/questions/386342

The ring is the dual numbers over the 2-adic rationals. The original
isomorphism assertion fails in degree one at ℓ = 2. We use the degree-one
image of the tensor algebra in its Steinberg quotient, and the map on
that image induced by the actual residue homomorphism.
-/

open scoped TensorProduct

noncomputable section

namespace OMA.S_mo_386342.Milnor

variable (A : Type*) [CommRing A]
variable {B : Type*} [CommRing B]

scoped instance unitIntModule (C : Type*) [CommRing C] : Module ℤ (Additive Cˣ) :=
  AddCommGroup.toIntModule (Additive Cˣ)

abbrev Symbols := Additive Aˣ
abbrev TensorRing := TensorAlgebra ℤ (Symbols A)

def steinbergGenerators : Set (TensorRing A) :=
  {x | ∃ u v : Aˣ, (u : A) + (v : A) = 1 ∧
    x = TensorAlgebra.ι ℤ (Additive.ofMul u) * TensorAlgebra.ι ℤ (Additive.ofMul v)}

def steinbergIdeal : TwoSidedIdeal (TensorRing A) :=
  TwoSidedIdeal.span (steinbergGenerators A)

abbrev Ring := (steinbergIdeal A).ringCon.Quotient

def quotient : TensorRing A →ₐ[ℤ] Ring A :=
  RingCon.mkₐ ℤ (steinbergIdeal A).ringCon

def degreeOne : Symbols A →ₗ[ℤ] Ring A :=
  (quotient A).toLinearMap.comp (TensorAlgebra.ι ℤ)

abbrev K1 := LinearMap.range (degreeOne A)

def unitsLinear (f : A →+* B) : Symbols A →ₗ[ℤ] Symbols B where
  toFun := (Units.map f.toMonoidHom).toAdditive
  map_add' := map_add (Units.map f.toMonoidHom).toAdditive
  map_smul' c x := map_zsmul (Units.map f.toMonoidHom).toAdditive c x

def toQuotient (f : A →+* B) : TensorRing A →ₐ[ℤ] Ring B :=
  (quotient B).comp (TensorAlgebra.lift ℤ ((TensorAlgebra.ι ℤ).comp (unitsLinear A f)))

def ringMap (f : A →+* B) : Ring A →ₐ[ℤ] Ring B :=
  RingCon.liftₐ (steinbergIdeal A).ringCon (toQuotient A f) (by
    have h : steinbergIdeal A ≤ TwoSidedIdeal.ker (toQuotient A f).toRingHom := by
      apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨u, v, huv, rfl⟩
      change _ ∈ TwoSidedIdeal.ker (toQuotient A f).toRingHom
      apply (TwoSidedIdeal.mem_ker _).2
      change quotient B ((TensorAlgebra.lift ℤ _) (_ * _)) = 0
      rw [map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
      simp only [LinearMap.comp_apply]
      have hgen : f (u : A) + f (v : A) = 1 := by rw [← map_add, huv, map_one]
      have hmem : (TensorAlgebra.ι ℤ (unitsLinear A f (Additive.ofMul u))) *
          TensorAlgebra.ι ℤ (unitsLinear A f (Additive.ofMul v)) ∈ steinbergIdeal B :=
        TwoSidedIdeal.subset_span ⟨Units.map f.toMonoidHom u, Units.map f.toMonoidHom v, hgen, rfl⟩
      have hrel := (TwoSidedIdeal.mem_iff _ _).mp hmem
      have hk := (RingCon.ker_mk'_eq (steinbergIdeal B).ringCon).symm ▸ hrel
      change (steinbergIdeal B).ringCon.mk' (_ * _) = 0
      simpa only [RingCon.ker_apply, map_zero] using hk
    intro x y hxy
    exact (RingCon.ker_apply _).2
      ((TwoSidedIdeal.ker_ringCon _).1 ((TwoSidedIdeal.ringCon_le_iff.mp h) hxy)))

def map (f : A →+* B) : K1 A →ₗ[ℤ] K1 B :=
  LinearMap.codRestrict (LinearMap.range (degreeOne B))
    ((ringMap A f).toLinearMap.comp (LinearMap.range (degreeOne A)).subtype) (by
      rintro ⟨_, x, rfl⟩
      refine ⟨unitsLinear A f x, ?_⟩
      change degreeOne B (unitsLinear A f x) = toQuotient A f (TensorAlgebra.ι ℤ x)
      symm
      exact congrArg (quotient B) (TensorAlgebra.lift_ι_apply _ _))

end OMA.S_mo_386342.Milnor

namespace OMA.S_mo_386342

open scoped Milnor

abbrev Base := ℚ_[2]
abbrev R := DualNumber Base
abbrev Coeff := ℤ_[2]

abbrev residueTensor :=
  TensorProduct.map (Milnor.map R (IsLocalRing.residue R))
    (LinearMap.id : Coeff →ₗ[ℤ] Coeff)

theorem main : HenselianLocalRing R ∧ IsUnit (2 : R) ∧
    ¬ Function.Injective residueTensor := by
  sorry

end OMA.S_mo_386342
