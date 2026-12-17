import Mathlib.Algebra.Prime.Lemmas
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# A nonflat restriction map of global functions on an affine scheme

Source: https://mathoverflow.net/questions/332407/properties-of-rings-of-global-functions-of-open-subschemes

The question explicitly requests examples and counterexamples, including reducible
schemes. Take the affine scheme consisting of two affine planes meeting at their
origins. Remove this common point using the four coordinate principal opens.
The restriction of global functions to this open subscheme is not flat.
-/

noncomputable section

namespace OMA.S_mo_332407

open Polynomial BigOperators

abbrev Plane (k : Type*) [Field k] := Polynomial (Polynomial k)

def origin (k : Type*) [Field k] : Plane k →+* k :=
  (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)

def meetingPlanes (k : Type*) [Field k] : Subring (Plane k × Plane k) where
  carrier := {z | origin k z.1 = origin k z.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change origin k (a.1 + b.1) = origin k (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  mul_mem' := by
    intro a b ha hb
    change origin k (a.1 * b.1) = origin k (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  neg_mem' := by
    intro a ha
    change origin k (-a.1) = origin k (-a.2)
    rw [map_neg, map_neg, ha]

abbrev firstCoordinate (k : Type*) [Field k]
    (p : Plane k) (hp : origin k p = 0) : meetingPlanes k :=
  ⟨(p, 0), hp.trans (map_zero _).symm⟩

abbrev secondCoordinate (k : Type*) [Field k]
    (p : Plane k) (hp : origin k p = 0) : meetingPlanes k :=
  ⟨(0, p), (map_zero _).trans hp.symm⟩

abbrev firstPatch (k : Type*) [Field k] : TopologicalSpace.Opens (PrimeSpectrum (meetingPlanes k)) :=
  PrimeSpectrum.basicOpen (firstCoordinate k X (by simp [origin])) ⊔
    PrimeSpectrum.basicOpen (firstCoordinate k (C X) (by simp [origin]))

abbrev secondPatch (k : Type*) [Field k] : TopologicalSpace.Opens (PrimeSpectrum (meetingPlanes k)) :=
  PrimeSpectrum.basicOpen (secondCoordinate k X (by simp [origin])) ⊔
    PrimeSpectrum.basicOpen (secondCoordinate k (C X) (by simp [origin]))

abbrev fourChartOpen (k : Type*) [Field k] : TopologicalSpace.Opens (PrimeSpectrum (meetingPlanes k)) :=
  firstPatch k ⊔ secondPatch k

open AlgebraicGeometry AlgebraicGeometry.StructureSheaf CategoryTheory Opposite

abbrev ActualSections (R : Type*) [CommRing R] (U : TopologicalSpace.Opens (PrimeSpectrum R)) :=
  (Spec.structureSheaf R).obj.obj (op U)

instance actualSectionsAlgebra (R : Type*) [CommRing R]
    (U : TopologicalSpace.Opens (PrimeSpectrum R)) : Algebra R (ActualSections R U) :=
  StructureSheaf.openAlgebra R (op U)

instance actualSectionsAway (R : Type*) [CommRing R] (r : R) :
    IsLocalization.Away r (ActualSections R (PrimeSpectrum.basicOpen r)) :=
  StructureSheaf.IsLocalization.to_basicOpen R r

theorem main : ∀ (k : Type) [Field k],
    IsNoetherianRing (meetingPlanes k) ∧
      ¬ Module.Flat (meetingPlanes k) (ActualSections (meetingPlanes k) (fourChartOpen k)) := by
  sorry

end OMA.S_mo_332407
