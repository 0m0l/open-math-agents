import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Urysohn

/-!
Source: https://mathoverflow.net/questions/201313
Credit: @Kay0k1

At every threshold I (in particular a set of size aleph two), generalized
SOCA is equivalent to the homogeneous set assertion for a single explicit
open graph on Cantor space. Use injections of I to select the tested
subset and again to select a homogeneous subset of the same size. This
is the at least convention, since one can first thin any larger space.
The first two bits record the sides of basic open rectangles; the third
separates points even if the graph is empty. The representation is an
induced graph embedding, not necessarily continuous. This reduction is
in ordinary mathematics; it does not establish relative consistency.
-/

namespace OMA.S_mo_201313

open TopologicalSpace

abbrev Code := ℕ → Bool × Bool × Bool

def Edge (x y : Code) : Prop :=
  x ≠ y ∧ ∃ n, ((x n).1 = true ∧ (y n).2.1 = true) ∨
    ((y n).1 = true ∧ (x n).2.1 = true)

def Ramsey (I X : Type) (R : X → X → Prop) : Prop :=
  ∀ f : I → X, Function.Injective f → ∃ g : I → I, Function.Injective g ∧
    ∃ c : Prop, ∀ i j, i ≠ j → (R (f (g i)) (f (g j)) ↔ c)

def OpenGraph (X : Type) [TopologicalSpace X] (R : X → X → Prop) : Prop :=
  IsOpen {p : X × X | R p.1 p.2} ∧ (∀ x, ¬ R x x) ∧ ∀ x y, R x y → R y x

theorem main :
    OpenGraph Code Edge ∧
    (∀ (X : Type) [T : TopologicalSpace X] [T1Space X] [SecondCountableTopology X]
      (R : X → X → Prop), OpenGraph X R →
      ∃ f : X → Code, Function.Injective f ∧ ∀ x y, Edge (f x) (f y) ↔ R x y) ∧
    ∀ I : Type, Ramsey I Code Edge ↔
      ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]
        (R : X → X → Prop), OpenGraph X R → Ramsey I X R := by
  sorry

end OMA.S_mo_201313
