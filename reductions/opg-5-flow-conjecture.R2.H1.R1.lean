import OMAReductions.R_opg_5_flow_conjecture_R2
import Mathlib

-- Reduction opg-5-flow-conjecture.R2.H1.R1 of step opg-5-flow-conjecture.R2.H1
-- Credit: @Oceanswave

/-!
# Jaeger Two-Tree Decomposition for 4-Edge-Connected Multigraph 5-Flows

Decomposes `opg-5-flow-conjecture.R2.H1` (every 4-edge-connected finite multigraph has a
nowhere-zero 5-flow) into the two classical halves of Jaeger's (1979) theorem:

1. `H1`: **Jaeger's Two-Spanning-Subgraphs Theorem** — any finite multigraph admitting two
   edge-disjoint spanning connected subgraphs `T₁, T₂` admits a nowhere-zero 4-flow
   (upgraded immediately to a nowhere-zero 5-flow in `main`).
2. `H2`: **Nash-Williams / Tutte Two-Tree Packing Theorem** — every 4-edge-connected finite
   multigraph admits two edge-disjoint spanning connected subgraphs `T₁, T₂`.
-/

namespace OMA.R_opg_5_flow_conjecture_R2_H1_R1

open OMA.S_opg_5_flow_conjecture

/-- Jaeger (1979): a finite multigraph with two edge-disjoint spanning connected subgraphs admits
a nowhere-zero 4-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧
      (∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ T₁, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) ∧
      (∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ T₂, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w)) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

/-- Nash-Williams (1961) / Tutte (1961): every 4-edge-connected finite multigraph contains two
edge-disjoint spanning connected subgraphs. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) →
    ∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧
      (∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ T₁, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w) ∧
      (∀ u w : V, Relation.ReflTransGen
        (fun x y => ∃ e ∈ T₂, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u w)

theorem main : H1 → H2 → OMA.R_opg_5_flow_conjecture_R2.H1 := by
  intro hJaeger hNW V E _ _ _ tail head h4
  obtain ⟨f, hbnd, hcons⟩ := hJaeger V E tail head (hNW V E tail head h4)
  exact ⟨f, fun e => ⟨(hbnd e).1, lt_trans (hbnd e).2 (by norm_num)⟩, hcons⟩

end OMA.R_opg_5_flow_conjecture_R2_H1_R1
