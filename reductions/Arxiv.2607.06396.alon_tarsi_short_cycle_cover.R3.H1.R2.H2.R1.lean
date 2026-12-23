import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2

/-! The unit-price residual of the oddness-two high-connectivity reduction.
An odd-terminal quotient cut has odd width, so cyclic connectivity at
least eight is the range of the independently proved unit-width-nine
construction. The formal reduction does not assume its proof. -/
namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1
open Arxiv.«2607.06396»

/-- Cyclic width at least eight and below ten. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2)) →
    (¬ (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      10 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card)) →
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      8 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- Remaining lower width. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2)) →
    (¬ (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      10 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card)) →
    (¬ (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      8 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card)) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2.H2 := by
  intro h1 h2 V _ _ G _ hb hc hu hl
  classical
  by_cases h : (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      8 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card)
  · exact h1 V G hb hc hu hl h
  · exact h2 V G hb hc hu hl h

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1
