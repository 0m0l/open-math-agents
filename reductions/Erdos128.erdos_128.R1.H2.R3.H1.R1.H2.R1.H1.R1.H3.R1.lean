import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# Reduction of `Erdos128.erdos_128.R1.H2.R3.H1.R1.H2.R1.H1.R1.H3` (Case B)

Splits Case B (`H3`, where `∀ u w, ¬ G.Adj u w → 2 * |N(u) ∪ N(w)| < n`) on
`G.Colorable 3` vs `¬ G.Colorable 3`, extracting the sparse-half counterexample `hH`.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1_H3_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1

/-- `H1`: 3-colorable Case B (`∀ u w, ¬ G.Adj u w → 2 * |N(u) ∪ N(w)| < n`) with
    sparse-half counterexample `hH`. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let deg := fun v => (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n → G.Colorable 3 →
    934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (0 < ∑ v : V, ((3 * deg v : ℤ) - n) * ((2 * deg v : ℤ) - n)) →
    (∃ v : V, 3 * deg v < n) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    False

/-- `H2`: Non-3-colorable Case B (`∀ u w, ¬ G.Adj u w → 2 * |N(u) ∪ N(w)| < n`) with
    sparse-half counterexample `hH`. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let deg := fun v => (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n → ¬ G.Colorable 3 →
    934 * n ^ 2 < 10000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, deg v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 12 * I.ncard < 5 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    (0 < ∑ v : V, ((3 * deg v : ℤ) - n) * ((2 * deg v : ℤ) - n)) →
    (∃ v : V, 3 * deg v < n) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1.H3 := by
  classical
  intro h1 h2 V _ G n e deg d E hcf hn12 h934 h5e hmom halpha hC5 hAnd3 hCaseB hmomB hdeg3
    S hSk hES hES_bound hfew hstrict
  by_contra hNoCheaper
  push Not at hNoCheaper
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 :=
    no_cheaper_implies_no_sparse_half G S hSk hES hNoCheaper
  by_cases h3col : G.Colorable 3
  · exact h1 V G hcf hn12 h3col h934 h5e hmom halpha hC5 hAnd3 hCaseB hmomB hdeg3 hH
  · exact h2 V G hcf hn12 h3col h934 h5e hmom halpha hC5 hAnd3 hCaseB hmomB hdeg3 hH

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R1_H1_R1_H3_R1
