import Mathlib

/-!
# Final state conjecture for black holes

Source: https://en.wikipedia.org/wiki/Final_state_conjecture
Credit: @ordinarybob

The source describes the final state conjecture as the claim that generic
asymptotically flat vacuum initial data evolve, as time tends to infinity, to
finitely many Kerr black holes moving apart together with gravitational
radiation. The article also describes the broader claim that the end state of
the universe consists of black holes and gravitational radiation.

Mathlib does not currently formalize general relativity, Einstein initial data,
or gravitational radiation. The `PhysicalModel` interface therefore keeps
those notions as explicit predicates and an asymptotic evolution relation. The
parts that can be stated independently of that missing theory are formalized:
Kerr parameters have positive mass and bounded spin, the black-hole family is
finite, and distinct holes move apart when their spatial trajectories diverge.
-/

namespace OMA.S_wpc_final_state_conjecture

abbrev Point := EuclideanSpace Real (Fin 3)

/-- A Kerr black hole with mass, spin, and a spatial trajectory. -/
structure KerrBlackHole where
  mass : Real
  spin : Real
  trajectory : Real -> Point
  mass_pos : 0 < mass
  spin_bound : |spin| <= mass

/-- A gravitational-radiation field. Its general-relativistic field equation is
not formalized because Mathlib has no spacetime or Einstein-equation model. -/
abbrev GravitationalRadiation := Real -> Point

/-- A candidate asymptotic state: finitely many Kerr black holes and radiation. -/
structure FinalState where
  blackHoles : Finset KerrBlackHole
  radiation : GravitationalRadiation

/-- Two black holes move apart when their spatial separation tends to infinity. -/
def MovingApart (h1 h2 : KerrBlackHole) : Prop :=
  Filter.Tendsto (fun t : Real => dist (h1.trajectory t) (h2.trajectory t))
    Filter.atTop Filter.atTop

/-- Every distinct pair of holes in the finite final configuration moves apart. -/
def IsFinalState (state : FinalState) : Prop :=
  (state.blackHoles : Set KerrBlackHole).Pairwise MovingApart

/-- The general-relativistic notions that are not yet available in Mathlib. -/
structure PhysicalModel where
  Data : Type
  isGeneric : Data -> Prop
  isAsymptoticallyFlat : Data -> Prop
  isVacuum : Data -> Prop
  evolvesTo : Data -> FinalState -> Prop

theorem main :
    forall (model : PhysicalModel) (data : model.Data),
      model.isGeneric data /\
        model.isAsymptoticallyFlat data /\
        model.isVacuum data ->
      exists state : FinalState,
        model.evolvesTo data state /\ IsFinalState state := by
  sorry

end OMA.S_wpc_final_state_conjecture
