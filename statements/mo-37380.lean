import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.MetricSpace.Basic

/-!
# Contractible neighborhoods with locally contractible closures

MathOverflow question 37380
https://mathoverflow.net/questions/37380
Credit: @deepqntm
-/

namespace OMA.S_mo_37380

open Topology

universe u

/-- An absolute neighborhood retract for separable metric spaces. The retraction
is expressed as a left inverse into the original space of the closed embedding. -/
private def IsSeparableMetricANR (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y] (e : X → Y),
    IsClosedEmbedding e →
      ∃ (U : Set Y) (heU : Set.range e ⊆ U), IsOpen U ∧
        ∃ r : U → X, Continuous r ∧ ∀ x : X, r ⟨e x, heU (Set.mem_range_self x)⟩ = x

/-- In a compact metric ANR, do contractible neighborhoods with locally
contractible closures form a neighborhood basis at every point? Closures carry
the subspace topology of the original compact space. -/
theorem main :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X], IsSeparableMetricANR X →
      ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
        ∃ V : Set X, V ∈ 𝓝 x ∧ V ⊆ U ∧
          ContractibleSpace V ∧ LocallyContractibleSpace (closure V : Set X) := by
  sorry

end OMA.S_mo_37380
