import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Constructions.SumProd

/-!
Source: https://mathoverflow.net/questions/448985
Credit: @Kay0k1

An exact extension criterion for the composite, not a computation
of the 3-primary stem. Take X and Y to be the 24- and 21-spheres, f the
first based map and theta a representative in the 3-local target Z.
The composite is based null exactly when theta extends over the reduced
mapping cone of f. In particular no choice of theta forces nontriviality
for an unspecified f: a constant f always gives an extension. No assertion
is made that the extension fails for a chosen nonzero stem generator.
-/

namespace OMA.S_mo_448985

inductive Glue {X Y : Type} (x : X) (f : X → Y) :
    Y ⊕ (unitInterval × X) → Y ⊕ (unitInterval × X) → Prop
  | attach (a : X) : Glue x f (.inr (0,a)) (.inl (f a))
  | tip (a : X) : Glue x f (.inr (1,a)) (.inl (f x))
  | axis (t : unitInterval) : Glue x f (.inr (t,x)) (.inl (f x))

def Extends {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : X) (f : X → Y) (g : Y → Z) : Prop :=
  ∃ F : Quot (Glue x f) → Z, Continuous F ∧
    ∀ y, F (Quot.mk (Glue x f) (.inl y)) = g y

theorem main :
    ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] (x : X) (f : X → Y) (g : Y → Z),
      Continuous f → Continuous g →
      (Extends x f g ↔
        ∃ H : unitInterval × X → Z, Continuous H ∧
          (∀ a, H (0,a) = g (f a)) ∧ (∀ a, H (1,a) = g (f x)) ∧
          (∀ t, H (t,x) = g (f x))) ∧
      Extends x (fun _ => f x) g := by
  sorry

end OMA.S_mo_448985
