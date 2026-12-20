import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Where non-cellularity enters Siebenmann's example.

We use the classical generalized Schoenflies theorem in dimension
three as an explicit ambient hypothesis. In S³, a closed region with
a bicollared 2-sphere as boundary, locally occupying exactly one side,
is a closed 3-ball. We use round annulus coordinates to specify the
bicollar. The other ambient property is just the existence of
arbitrarily small coordinate balls with their standard annuli.

Take q to be the collapse map. The separation of the translated balls
gives an open neighbourhood U of each image p in which every other
fibre is a singleton. No assumption that the image is intrinsically
singular is made. We deduce that p is isolated in its homeomorphism
orbit. Thus even a continuous track from the identity through
homeomorphisms cannot move it. Wildness is not separately required;
what obstructs movement is failure of cellularity.
-/

namespace OMA.S_mo_110052
open Set
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Shell := {x : E | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Collar (W D : Set X) : Prop :=
  IsClosed W ∧ IsOpen D ∧ (∀ x ∈ W, x ∈ D ∨ x ∈ interior W) ∧
  ∃ e : D ≃ₜ Shell, ∀ x : D, x.val ∈ W ↔ ‖(e x).val‖ ≤ 1

def Ball (W : Set X) : Prop := Nonempty (W ≃ₜ Metric.closedBall (0 : E) 1)

def Cellular (K : Set X) := ∀ O : Set X, IsOpen O → K ⊆ O →
  ∃ W, K ⊆ interior W ∧ W ⊆ O ∧ Ball W

def SimpleOver (q : X → Y) (U : Set Y) : Prop :=
  ∀ x z, q x ∈ U → q x = q z → x = z

theorem main :
    ∀ (M Z : Type) [TopologicalSpace M] [TopologicalSpace Z] [T2Space Z],
    (∀ (x : M) (O : Set M), IsOpen O → x ∈ O →
      ∃ W D : Set M, Collar W D ∧ x ∈ interior W ∧ x ∉ D ∧ W ⊆ O ∧ D ⊆ O) →
    (∀ W D : Set M, Collar W D → Ball W) →
    ∀ (q : M → Z), Continuous q → IsClosedMap q → Function.Surjective q →
    ∀ (p : Z) (U : Set Z), IsOpen U → p ∈ U → SimpleOver q (U \ {p}) →
    ¬ Cellular (q ⁻¹' {p}) →
    (∀ h : Z ≃ₜ Z, h p ∈ U → h p = p) ∧
    (∀ (I : Type) [TopologicalSpace I] [PreconnectedSpace I]
      (h : I → Z ≃ₜ Z), Continuous (fun i => h i p) →
      ∀ i, h i p = p → ∀ j, h j p = p) := by
  sorry
end OMA.S_mo_110052
