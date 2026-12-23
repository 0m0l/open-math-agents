-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle

/-!
# Reduction R1 for `opg-every-4-connected-toroidal-graph-has-a-hamilton-cycle`

Exact, zero-strengthening case split of `OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle.main`
(Grünbaum–Nash-Williams conjecture: every 4-vertex-connected toroidal graph has a Hamilton cycle):

* `H1`: Every 4-vertex-connected toroidal graph `G` is Hamiltonian whenever `G` lies in any of five
  classical 4-connected toroidal graph families:
  1. Ore graphs (`∀ u ≠ v, ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v`), covering Dirac
     graphs, `K_5, K_6, K_7`, `K_{4,4}`, and all 4-connected graphs of order at most 8;
  2. Graphs with independence number at most 4 (`G.IndepSetFree 5`), by the Chvátal–Erdős theorem
     combined with vertex Menger and the 4-fan lemma;
  3. All 4-regular toroidal grids `C_a □ C_b` (`a ≥ 3, b ≥ 3`);
  4. All 6-regular toroidal triangulations `T_{a,b}` (`a ≥ 3, b ≥ 3`);
  5. All 4-regular circulant cycle-squares `C_n²` (`n ≥ 5`), including all antiprisms.
* `H2`: The exact complementary case for 4-vertex-connected toroidal graphs outside these five
  structural families.
-/

namespace OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1

open SimpleGraph OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ((∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1))) ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)) ∨
          ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2 + 1) ∨
          ((e u).1 = (e v).1 + 1 ∧ (e u).2 = (e v).2 + 1)) ∨
      (∃ n : ℕ, 5 ≤ n ∧ ∃ e : V ≃ ZMod n,
        ∀ u v, G.Adj u v ↔
          e v = e u + 1 ∨ e u = e v + 1 ∨ e v = e u + 2 ∨ e u = e v + 2)) →
    IsKVertexConnected G 4 → IsToroidal G → G.IsHamiltonian

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ¬ ((∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1))) ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)) ∨
          ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2 + 1) ∨
          ((e u).1 = (e v).1 + 1 ∧ (e u).2 = (e v).2 + 1)) ∨
      (∃ n : ℕ, 5 ≤ n ∧ ∃ e : V ≃ ZMod n,
        ∀ u v, G.Adj u v ↔
          e v = e u + 1 ∨ e u = e v + 1 ∨ e v = e u + 2 ∨ e u = e v + 2)) →
    IsKVertexConnected G 4 → IsToroidal G → G.IsHamiltonian

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle.main := by
  intro h1 h2 V _ _ G hconn htor
  by_cases hq :
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1))) ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)) ∨
          ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2 + 1) ∨
          ((e u).1 = (e v).1 + 1 ∧ (e u).2 = (e v).2 + 1)) ∨
      (∃ n : ℕ, 5 ≤ n ∧ ∃ e : V ≃ ZMod n,
        ∀ u v, G.Adj u v ↔
          e v = e u + 1 ∨ e u = e v + 1 ∨ e v = e u + 2 ∨ e u = e v + 2)
  · exact h1 V G hq hconn htor
  · exact h2 V G hq hconn htor

end OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1
