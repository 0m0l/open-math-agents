import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Tactic

/-! Separate the two-edge-cut and the three-edge-connected parts of the short-cycle theorem. -/

open SimpleGraph
open scoped SimpleGraph

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1

/-- A connected cubic det-extremal graph supplies a three-edge-connected
piece. At most one edge may be negative in its signing. Deleting that
designated edge leaves a copy in the original graph. -/
def H1 : Prop :=
  ∀ (V K : Type) [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    G.IsBipartiteWith (Set.range row) (Set.range col) → G.Connected →
    (∀ v, G.degree v = 3) →
    (∃ ε : ℤˣ, ∀ p : Equiv.Perm K, (∀ j, G.Adj (row (p j)) (col j)) → Equiv.Perm.sign p = ε) →
    ∃ (U I : Type) (_ : Fintype U) (_ : Fintype I) (_ : DecidableEq I)
      (P : SimpleGraph U) (_ : DecidableRel P.Adj) (r c : I ↪ U) (a b : I),
      Nonempty U ∧ P.IsBipartiteWith (Set.range r) (Set.range c) ∧
      (∀ v, P.degree v = 3) ∧ P.IsEdgeConnected 3 ∧
      (∃ sign common : ℤˣ, ∀ p : Equiv.Perm I, (∀ j, P.Adj (r (p j)) (c j)) →
        Equiv.Perm.sign p * (if p b = a then sign else 1) = common) ∧
      P.deleteEdges {s(r a, c b)} ⊑ G

/-- A signed three-edge-connected cubic bipartite graph of the specified
form has a six-cycle avoiding the designated edge. -/
def H2 : Prop :=
  ∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq I]
    (P : SimpleGraph U) [DecidableRel P.Adj] (r c : I ↪ U) (a b : I),
    Nonempty U → P.IsBipartiteWith (Set.range r) (Set.range c) →
    (∀ v, P.degree v = 3) → P.IsEdgeConnected 3 →
    (∃ sign common : ℤˣ, ∀ p : Equiv.Perm I, (∀ j, P.Adj (r (p j)) (c j)) →
      Equiv.Perm.sign p * (if p b = a then sign else 1) = common) →
    cycleGraph 6 ⊑ P.deleteEdges {s(r a, c b)}

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro cut closure V K _ _ _ G _ row col bip conn cubic signed
  obtain ⟨U, I, finiteU, finiteI, eqI, P, decP, r, c, a, b, nonempty, parts, degrees, three, stable, copy⟩ :=
    cut V K G row col bip conn cubic signed
  exact (closure U I P r c a b nonempty parts degrees three stable).trans copy

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1
