import Mathlib

/-!
# A group model with the same maximal compact integral points as its special-vertex model

Source: https://mathoverflow.net/questions/350783

Scope: The independent second question asks whether, over a local field, sharing the
maximal compact subgroup of a special-vertex Bruhat–Tits model forces a common
model after finite étale base extension.

We use the smooth affine principal open Spec of Z₂[X, (1+2X)⁻¹]. Its natural
point coordinates have multiplication x + y + 2xy. The comparison model is the
rank-one lattice automorphism group, the special-vertex model of GL₁. The generic
map sends x to the unit 1+2x, and the lattice map is extension of scalars on its
unit. The last clause rules out even an abstract point-group isomorphism on all
algebras after a nonzero finite extension. Any isomorphism of the base-changed
group schemes would induce those isomorphisms, so this includes all finite étale
extensions.
-/

namespace OMA.S_mo_350783

universe u

open scoped TensorProduct

structure DilatationPoint {A : Type*} [CommRing A] (t : A) where
  coord : A
  unit : Aˣ
  unit_eq : (unit : A) = 1 + t * coord

namespace DilatationPoint

variable {A : Type*} [CommRing A] {t : A}

def coordEmbedding : DilatationPoint t ↪ A where
  toFun := coord
  inj' := by
    intro x y h
    have hc : x.coord = y.coord := h
    have hu : x.unit = y.unit := Units.ext (by rw [x.unit_eq, y.unit_eq, hc])
    cases x
    cases y
    cases hc
    cases hu
    rfl

private def identity : DilatationPoint t := ⟨0, 1, by simp⟩

private def product (x y : DilatationPoint t) : DilatationPoint t where
  coord := x.coord + y.coord + t * x.coord * y.coord
  unit := x.unit * y.unit
  unit_eq := by
    rw [Units.val_mul, x.unit_eq, y.unit_eq]
    ring

private def inverse (x : DilatationPoint t) : DilatationPoint t where
  coord := -x.coord * (↑(x.unit⁻¹) : A)
  unit := x.unit⁻¹
  unit_eq := by
    have hh : ((x.unit : A) * (↑(x.unit⁻¹) : A)) = 1 := x.unit.val_inv
    rw [x.unit_eq] at hh
    linear_combination hh

instance : CommGroup (DilatationPoint t) where
  one := identity
  mul := product
  inv := inverse
  mul_assoc x y z := by
    apply coordEmbedding.injective
    change (product (product x y) z).coord = (product x (product y z)).coord
    dsimp [product]
    ring
  one_mul x := by
    apply coordEmbedding.injective
    change (product identity x).coord = x.coord
    simp [product, identity]
  mul_one x := by
    apply coordEmbedding.injective
    change (product x identity).coord = x.coord
    simp [product, identity]
  inv_mul_cancel x := by
    apply coordEmbedding.injective
    change (product (inverse x) x).coord = (identity (t := t)).coord
    dsimp [product, inverse, identity]
    have hh : ((x.unit : A) * (↑(x.unit⁻¹) : A)) = 1 := x.unit.val_inv
    rw [x.unit_eq] at hh
    linear_combination -x.coord * hh
  mul_comm x y := by
    apply coordEmbedding.injective
    change (product x y).coord = (product y x).coord
    dsimp [product]
    ring

def toUnits (t : A) : DilatationPoint t →* Aˣ where
  toFun x := x.unit
  map_one' := rfl
  map_mul' _ _ := rfl

def map {B : Type*} [CommRing B] (f : A →+* B) :
    DilatationPoint t →* DilatationPoint (f t) where
  toFun x := ⟨f x.coord, Units.map f x.unit, by
    change f (x.unit : A) = 1 + f t * f x.coord
    simp [x.unit_eq]⟩
  map_one' := by apply coordEmbedding.injective; exact f.map_zero
  map_mul' x y := by
    apply coordEmbedding.injective
    change f (x.coord + y.coord + t * x.coord * y.coord) =
      f x.coord + f y.coord + f t * f x.coord * f y.coord
    simp

end DilatationPoint

section Representability

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

noncomputable def denominator (t : R) : Polynomial R := 1 + Polynomial.C t * Polynomial.X

abbrev ModelRing (t : R) := Localization.Away (denominator t)

noncomputable def coordinate (t : R) : ModelRing t :=
  algebraMap (Polynomial R) (ModelRing t) Polynomial.X

noncomputable def toPoint {t : R} (f : ModelRing t →ₐ[R] A) :
    DilatationPoint (algebraMap R A t) := by
  let u := algebraMap (Polynomial R) (ModelRing t) (denominator t)
  have hu : IsUnit (f u) := (IsLocalization.Away.algebraMap_isUnit (denominator t)).map f
  refine ⟨f (coordinate t), hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  have hc : (algebraMap (Polynomial R) (ModelRing t)) (Polynomial.C t) =
      algebraMap R (ModelRing t) t :=
    (IsScalarTower.algebraMap_apply R (Polynomial R) (ModelRing t) t).symm
  simp [u, denominator, coordinate, hc]

end Representability

section RankOneLattice

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Automorphisms of the standard rank-one lattice after any scalar extension. -/
def scalarAut : Aˣ ≃* (A ≃ₗ[A] A) := by
  have linear_self_eq_mul (f : A ≃ₗ[A] A) (x : A) : f x = x * f 1 := by
    simpa [smul_eq_mul] using f.map_smul x (1 : A)
  exact {
    toFun := LinearEquiv.smulOfUnit
    invFun f :=
      ⟨f 1, f.symm 1, by simpa [mul_comm] using (linear_self_eq_mul f (f.symm 1)).symm,
        by simpa using (linear_self_eq_mul f (f.symm 1)).symm⟩
    left_inv u := Units.ext (by change (u : A) * 1 = u; simp)
    right_inv f := by
      ext x
      change f 1 * x = f x
      rw [linear_self_eq_mul f x, mul_comm]
    map_mul' u v := by
      ext x
      change (↑u * ↑v : A) * x = ↑u * (↑v * x)
      exact mul_assoc _ _ _
  }

end RankOneLattice

section Padic

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The canonical map of scalar automorphisms of the lattice into its fraction field. -/
noncomputable def fieldUnits : ℤ_[2]ˣ →* ℚ_[2]ˣ := Units.map (algebraMap ℤ_[2] ℚ_[2])

noncomputable def latticeImageMap : (ℤ_[2] ≃ₗ[ℤ_[2]] ℤ_[2]) →* ℚ_[2]ˣ :=
  fieldUnits.comp scalarAut.symm.toMonoidHom

/-- The dilatation with parameter two supplies a negative answer to the independent
maximal-compact sufficiency question. -/
theorem main :
    IsDiscreteValuationRing ℤ_[2] ∧ IsFractionRing ℤ_[2] ℚ_[2] ∧
    Algebra.Smooth ℤ_[2] (ModelRing (2 : ℤ_[2])) ∧
    Module.Flat ℤ_[2] (ModelRing (2 : ℤ_[2])) ∧
    (∀ (A : Type u) [CommRing A] [Algebra ℤ_[2] A],
      Function.Bijective (toPoint (t := (2 : ℤ_[2])) (A := A))) ∧
    (∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra ℤ_[2] A] [Algebra ℤ_[2] B]
      (f : ModelRing (2 : ℤ_[2]) →ₐ[ℤ_[2]] A) (g : A →ₐ[ℤ_[2]] B),
      toPoint (g.comp f) =
        (show DilatationPoint (algebraMap ℤ_[2] B 2) from
          g.commutes 2 ▸ DilatationPoint.map g.toRingHom (toPoint f))) ∧
    (∀ (A : Type u) [CommRing A] [Algebra ℚ_[2] A],
      Function.Bijective (DilatationPoint.toUnits
        ((algebraMap ℚ_[2] A) ((algebraMap ℤ_[2] ℚ_[2]) 2)))) ∧
    (fieldUnits.comp (DilatationPoint.toUnits (2 : ℤ_[2]))).range = latticeImageMap.range ∧
    IsCompact (latticeImageMap.range : Set (ℚ_[2]ˣ)) ∧
    (∀ H : Subgroup (ℚ_[2]ˣ), IsCompact (H : Set (ℚ_[2]ˣ)) → H ≤ latticeImageMap.range) ∧
    (∀ (S : Type u) [CommRing S] [Nontrivial S] [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S],
      ¬ (∀ (A : Type u) [CommRing A] [Algebra S A],
        Nonempty (DilatationPoint
          ((algebraMap S A) ((algebraMap ℤ_[2] S) 2)) ≃* (A ≃ₗ[A] A)))) := by
  sorry

end Padic
end OMA.S_mo_350783
