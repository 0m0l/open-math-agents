import FormalConjectures.Arxiv.«2607.06396».AlonTarsi

/-! An original-vertex-count reduction with a separate oddness-two branch. -/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3
open Arxiv.«2607.06396»

/-- Unweighted oddness-two result in the cyclically five-connected cubic core. -/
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
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- Noncubic branch, with induction on actual vertex count. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (¬ ∀ v, G.degree v = 3) →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- Cubic remainder: the graph has no qualifying oddness-two witness. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless →
    (∀ v, G.degree v = 3) →
    (¬ ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2))) →
    (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) →
    ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

theorem main : H1 → H2 → H3 →
    type_of% @Arxiv.«2607.06396».alon_tarsi_short_cycle_cover := by
  intro h1 h2 h3
  classical
  have result : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsBridgeless →
      ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ind =>
      intro V _ _ G _ hn hb
      have hs : (∀ (V' : Type) [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj], Fintype.card V' < Fintype.card V →
      G'.IsBridgeless → ∃ C : Multiset (SimpleGraph.Cycle G'), IsCycleCover G' C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G'.edgeFinset.card) := by
        intro V' _ _ G' _ hlt hb'
        rw [hn] at hlt
        exact ind (Fintype.card V') hlt V' G' rfl hb'
      by_cases hc : ∀ v, G.degree v = 3
      · by_cases hu : ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧
    (∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      5 ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧
    (∃ F : SimpleGraph V, F ≤ G ∧
      (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧
      Nat.card {D : F.ConnectedComponent //
        Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2))
        · exact h1 V G hb hc hu
        · exact h3 V G hb hc hu hs
      · exact h2 V G hb hc hs
  intro V _ _ G _ hb
  exact result (Fintype.card V) V G rfl hb

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3
