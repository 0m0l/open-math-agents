import OMAStatements.S_mo_457366
import Mathlib

open CategoryTheory OMA.S_mo_457366

private instance instShiftLinearBoundedDerived (R : Type _) [CommRing R] [IsNoetherianRing R]
    (n : ℤ) : (shiftFunctor (BoundedDerivedCategory R) n).Linear R where
  map_smul {X Y} f r := by
    apply DerivedCategory.Bounded.ι.map_injective
    rw [← cancel_mono ((DerivedCategory.Bounded.ι.commShiftIso n).hom.app Y)]
    erw [(DerivedCategory.Bounded.ι.commShiftIso n).hom.naturality, Functor.map_smul, Functor.map_smul,
      Linear.comp_smul, Linear.smul_comp,
      (DerivedCategory.Bounded.ι.commShiftIso n).hom.naturality]

theorem OMA.solution : type_of% @OMA.S_mo_457366.main := by
  intro R _ _ r X hr n
  let F := shiftFunctor (SingularityCategory R) n
  have : F.Linear R := Shift.linear_of_localization R (perfectComplexes R).trW.Q (perfectComplexes R).trW n
  rw [← F.map_id, ← F.map_smul, hr, F.map_zero]
