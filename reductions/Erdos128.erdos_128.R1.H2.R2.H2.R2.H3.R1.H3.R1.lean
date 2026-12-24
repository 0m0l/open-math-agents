import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3

/-!
# Erdős 128, Higher-Density Non-3-Colorable Case A (`R1.H2.R2.H2.R1.H3.R1.H3`):
# Universal Case A Tightening, Sub-Half-Edge Elimination above `e = n^2/8`
# (`Δ < 8n/25`, `1800·e(R) > 11·n^2`), Unconditional 4-Colorable Floors
# (`11196·n^2 < 100000·e`, `Q0`, `Q3a`, `Q3b`), and Non-4-Colorable Vertex Floors (`16`, `22`)

The target step `OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.H3` is the higher-density
(`1/9 < e/n^2 < 1/5`), non-3-colorable (`¬ G.Colorable 3`), low minimum-degree (`δ ≤ n/3`)
Case A core.

Directly inside this reduction (all finite `n ≥ 12`, zero `sorry`, standard axioms only), we prove:
1. **Universal Case A & bipartite tightening** (`caseA_H3_tight_bounds`,
   `bipartite_card_lt_four_fifths`):
   - Every induced bipartite subgraph `S` satisfies `5 * |S| < 4 * n`.
   - Every Case A pair `(u, w)` satisfies `5 * |N(u) ∪ N(w)| < 4 * n`, `5 * |R| > n`,
     `10 * |A| > n`, `10 * |B| > n`, `8 * n^2 < 25 * (n - 2 * |C|)^2` (`1000 * |C| < 218 * n`),
     `n^2 < 50 * e(A ∪ B)`, `2 * n^2 * (|A| + |B|)^2 < 25 * (n - 2 * |C|)^2 * e(A ∪ B)`,
     `n^2 < 50 * |A| * |B|`, `n^2 < 25 * (n - 2 * d(u)) * |A|`, `n^2 < 25 * (n - 2 * d(w)) * |B|`,
     and `4 * n^2 * |R| + n^3 < 100 * e * |R|`.
2. **Exact all-sub-half-edges elimination above `n^2 / 8` and sharp sub-half invariants**
   (`subhalf_edge_H3_bounds`):
   when `∀ x ~ y, 2 * (d(x) + d(y)) ≤ n`, proves `2 * ∑ d(v)^2 ≤ n * e`, **`8 * e ≤ n^2`**,
   **`∀ I indep, 8 * |I| < 3 * n`**, **`∀ v, 25 * d(v) < 8 * n`** (`Δ < 0.32 n`),
   `∀ x ~ y, 2 * (n - d(x) - d(y))^2 < 25 * e(G[(N(x) ∪ N(y))ᶜ])`, and for every Case A pair:
   **`25 * |U| < 16 * n`**, **`50 * |C| < 7 * n`**, **`2 * n^2 < 25 * (n - 2 * d(u)) * (n - 2 * d(w))`**,
   and **`11 * n^2 < 1800 * e(G[R])`** (matching the exact 152-state SDP optimum).
3. **Maximum-weight heavy-edge extraction** (`exists_max_heavy_edge_H3`):
   whenever a heavy edge exists (automatically whenever `n^2 < 8 * e`), extracts a maximum-weight
   heavy edge `x ~ y` with `∑ d(v)^2 ≤ (d(x) + d(y)) * e`, `∀ a ∈ N(x), d(a) ≤ d(y)`,
   `∀ b ∈ N(y), d(b) ≤ d(x)`, `n^2 < 50 * e(N(x) ∪ N(y))`, `2 * (d(x) + d(y))^2 < 25 * e(N(x) ∪ N(y))`,
   `d(y) * n^2 < 25 * (n - 2 * d(x)) * e(N(x) ∪ N(y))`, and `5 * (d(x) + d(y)) < 4 * n`.
4. **Unconditional 4-colorable floors & sorted 4-coloring** (`four_color_subset_Q0`,
   `three_color_subset_floors`, `sorted_four_coloring_H3`):
   closes the entire 4-colorable density sliver `1/9 < e/n^2 ≤ 0.11196` by proving
   **`11196 * n^2 < 100000 * e`**, proves `Q0` (`8 |W|^2 - 4 |W| n + n^2 < 50 e(G[W])`) for every
   half-plus subset `W`, proves `Q3a`/`Q3b` for every 3-colorable half-plus subset (including every
   3-color union `V \ C_i`), and extracts a sorted 4-coloring `C_0 ≥ C_1 ≥ C_2 ≥ C_3 > 0`.
5. **Non-4-colorable vertex floors & residual structure** (`tf_le_ten_colorable_three`,
   `non_four_colorable_card_ge_sixteen`, `non_bipartite_tf_card_edges_ge_five`,
   `caseA_R_colorable3_col5`, `caseA_non3col_R_card_ge_22`):
   proves `16 ≤ n`, `¬ (G.induce R).Colorable 2`, `5 ≤ |R|`, and `5 ≤ e(G[R])` for every Case A
   pair, constructs a pair-covering 5-coloring witness whenever some `G[R]` is 3-colorable, and
   proves `11 ≤ |R|` and `22 ≤ n` when every `G[R]` is non-3-colorable.

Splits `H3.R1.H3` into four disjoint, strictly tightened leaves:
* `H1`: All-sub-half-edges Case A (`1/9 < e/n^2 ≤ 1/8`, `Δ < 8n/25`, `α < 3n/8`, `1800·e(G[R]) > 11·n^2`).
* `H2`: 4-colorable heavy-edge Case A (`11196·n^2 < 100000·e`, `5·e < n^2`, `Q0`, `Q3a`/`Q3b`, sorted 4-coloring, max-weight heavy edge).
* `H3`: 5-colorable non-4-colorable heavy-edge Case A (`16 ≤ n`, pair-covering 5-coloring, `∃` Case A pair with 3-colorable `G[R]`, max-weight heavy edge).
* `H4`: Deep non-4-colorable heavy-edge Case A (`22 ≤ n`, `∀` Case A pairs `¬ (G.induce R).Colorable 3`, `11 ≤ |R|`, max-weight heavy edge).
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1

/- ## Section 0: Disjoint tightened child leaves `H1`..`H4` -/

/-- `H1`: All-sub-half-edges non-3-colorable Case A (`1/9 < e/n^2 ≤ 1/8`, `2·D ≤ n·e`,
`8·α < 3·n`, `25·Δ < 8·n`, `25·|U| < 16·n`, `50·|C| < 7·n`, `11·n^2 < 1800·e(G[R])`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ I, G.IsIndepSet I → 2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ) →
    (∀ I, G.IsIndepSet I → 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ S, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    (∀ v, 25 * d v < 8 * n) →
    ¬ G.Colorable 3 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v, 3 * d v ≤ n) →
    (∀ x y, G.Adj x y →
      2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      25 * (N u ∪ N w).ncard < 16 * n ∧ 50 * C.ncard < 7 * n ∧
      n < 10 * A.ncard ∧ n < 10 * B.ncard ∧ n < 5 * R.ncard ∧
      n ^ 2 < 50 * eW (A ∪ B) ∧
      2 * n ^ 2 * (A.ncard + B.ncard) ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 * eW (A ∪ B) ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * d u) * eW (A ∪ B) ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * d w) * eW (A ∪ B) ∧
      2 * n ^ 2 < 25 * (n - 2 * d u) * (n - 2 * d w) ∧
      11 * n ^ 2 < 1800 * eW R ∧ 4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: 4-colorable heavy-edge Case A (`11196·n^2 < 100000·e`, `5·e < n^2`, `Q0`, `Q3a`/`Q3b`,
sorted 4-coloring `C_0 ≥ C_1 ≥ C_2 ≥ C_3 > 0`, max-weight heavy edge, tightened Case A bounds). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → 11196 * n ^ 2 < 100000 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ W : Set V, n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      (8 * w ^ 2 - 4 * w * n + (n : ℤ) ^ 2 < 50 * (eW W : ℤ)) ∧
      ((G.induce W).Colorable 3 →
        48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
        22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ))) →
    G.Colorable 4 → ¬ G.Colorable 3 →
    (∃ c : G.Coloring (Fin 4), let C : Fin 4 → Set V := fun i => {v | c v = i}
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 3).ncard ∧ n ≤ 2 * ((C 0).ncard + (C 1).ncard) ∧
      ((2 * ((C 1).ncard + (C 2).ncard) ≤ n ∧ 29 * n ^ 2 < 250 * e) ∨ n < 2 * ((C 1).ncard + (C 2).ncard))) →
    (∃ v, 3 * d v ≤ n) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y) ∧
      d y * n ^ 2 < 25 * (n - 2 * d x) * eW (N x ∪ N y) ∧ d x * n ^ 2 < 25 * (n - 2 * d y) * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ 0 < eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      2 * n ^ 2 * (A.ncard + B.ncard) ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H3`: 5-colorable non-4-colorable heavy-edge Case A (`16 ≤ n`, pair-covering 5-coloring witness,
`∃` Case A pair with 3-colorable `G[R]`, `∀` Case A pairs `¬ (G.induce R).Colorable 2` and
`5 ≤ |R| ∧ 5 ≤ e(G[R])`, max-weight heavy edge). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 16 ≤ n → n ^ 2 < 9 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    G.Colorable 5 → ¬ G.Colorable 4 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      n ≤ 2 * ((Finset.univ.filter (fun v => c v = i0)).card +
               (Finset.univ.filter (fun v => c v = j0)).card)) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v, 3 * d v ≤ n) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ (G.induce (N u ∪ N w)ᶜ).Colorable 3) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ ¬ (G.induce R).Colorable 2 ∧
      5 ≤ R.ncard ∧ 5 ≤ eW R ∧ n ^ 2 < 50 * eW (A ∪ B) ∧
      2 * n ^ 2 * (A.ncard + B.ncard) ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 * eW (A ∪ B) ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * d u) * eW (A ∪ B) ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * d w) * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H4`: Deep non-4-colorable heavy-edge Case A with non-3-colorable residual `G[R]`
(`22 ≤ n`, `∀` Case A pairs `¬ (G.induce R).Colorable 3`, `11 ≤ |R|`, `5 ≤ e(G[R])`,
max-weight heavy edge). -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n →
    n ^ 2 < 9 * e → 5 * e < n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I, G.IsIndepSet I → 2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ) →
    (∀ I, G.IsIndepSet I → 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ S, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ v, 3 * d v ≤ n) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧ 5 * (d x + d y) < 4 * n ∧
      (∀ a b, G.Adj a b → d a + d b ≤ d x + d y) ∧ (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧
      (∀ a, G.Adj x a → d a ≤ d y) ∧ (∀ b, G.Adj y b → d b ≤ d x) ∧
      n ^ 2 < 50 * eW (N x ∪ N y) ∧ 2 * (d x + d y) ^ 2 < 25 * eW (N x ∪ N y)) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      5 * (N u ∪ N w).ncard < 4 * n ∧ n < 5 * R.ncard ∧ n < 10 * A.ncard ∧ n < 10 * B.ncard ∧
      8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧ 1000 * C.ncard < 218 * n ∧
      ¬ (G.induce R).Colorable 3 ∧ 11 ≤ R.ncard ∧ 5 ≤ eW R ∧
      n ^ 2 < 50 * eW (A ∪ B) ∧
      2 * n ^ 2 * (A.ncard + B.ncard) ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 * eW (A ∪ B) ∧
      B.ncard * n ^ 2 < 25 * (n - 2 * d u) * eW (A ∪ B) ∧
      A.ncard * n ^ 2 < 25 * (n - 2 * d w) * eW (A ∪ B) ∧
      4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

section Helpers

/- ## Section 1: Cross-edge algebra, 4-colorable `Q0`, and color-class cut helpers -/

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  exact (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    crossEdges G A B = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
    crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
  omega

/-- Unified fractional cut for an independent set `I` and disjoint `S` with `2*|S| < n` and
`n ≤ 2*(|I| + |S|)`: forces `2 * |I| * n^2 ≤ 50 * e(I, S) * (n - 2*|S|) + 50 * (2*e(G[S])) * |I|`. -/
private lemma indep_bipartite_cut_R1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I S : Finset V)
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hS_lt : 2 * #S < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#I + #S)) :
    2 * (#I : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤
      50 * (crossEdges G I S : ℤ) * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) +
      50 * (crossEdges G S S : ℤ) * (#I : ℤ) := by
  set n := Fintype.card V
  by_cases hI0 : #I = 0
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
    subst hI_empty
    simp [crossEdges]
  · have hI_pos : 0 < #I := Nat.pos_of_ne_zero hI0
    have hIq_pos : (0 : ℚ) < (#I : ℚ) := by exact_mod_cast hI_pos
    have hS_lt_q : 2 * (#S : ℚ) < (n : ℚ) := by exact_mod_cast hS_lt
    have hcov_q : (n : ℚ) ≤ 2 * ((#I : ℚ) + (#S : ℚ)) := by exact_mod_cast hcov
    let w : ℚ := ((n : ℚ) - 2 * (#S : ℚ)) / (2 * (#I : ℚ))
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : V → ℚ := fun v => if v ∈ S then 1 else if v ∈ I then w else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v; dsimp only [x]
      split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      have hsub : S ∪ I ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ S ∪ I → x v = 0 := by
        intro v _ hv
        simp only [Finset.mem_union, not_or] at hv
        simp [x, hv.1, hv.2]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj.symm]
      have h1 : ∑ v ∈ S, x v = (#S : ℚ) := by
        trans ∑ _v ∈ S, (1 : ℚ)
        · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
        · simp
      have h2 : ∑ v ∈ I, x v = (#I : ℚ) * w := by
        trans ∑ _v ∈ I, w
        · exact Finset.sum_congr rfl fun v hv => by
            have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
            simp [x, hv, hvS]
        · simp
      rw [h1, h2]
      dsimp only [w]
      field_simp [ne_of_gt hIq_pos]
      linarith
    have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
      by_contra hle
      push Not at hle
      obtain ⟨V', hV'1, hV'2⟩ := fractional_sparse_half_half G x hbox hsum hle
      exact absurd hV'2 (not_le.mpr (hH V' hV'1))
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        (crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ) := by
      have hsub : S ∪ I ⊆ Finset.univ := Finset.subset_univ _
      have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          ∑ u ∈ S ∪ I, ∑ v ∈ S ∪ I, if G.Adj u v then x u * x v else 0 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset hsub]
          intro v _ hv
          simp only [Finset.mem_union, not_or] at hv
          simp [x, hv.1, hv.2]
        · intro u _ hu
          simp only [Finset.mem_union, not_or] at hu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [x, hu.1, hu.2]
      rw [houter, Finset.sum_union hdisj.symm]
      simp_rw [Finset.sum_union hdisj.symm]
      have hSS : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = (crossEdges G S S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        simp [x, hu, hv]
      have hSI : (∑ u ∈ S, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_comm G I S, crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
        simp only [x, hu, hv, hvS, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
      have hIS : (∑ u ∈ I, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
        simp only [x, hu, hv, huS, ↓reduceIte, mul_one, mul_ite, mul_zero]
      have hII : (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        simp [hI u hu v hv]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS, hSI, hIS, hII]
      ring
    rw [hquad] at hedge_gt
    have hmul : 2 * (#I : ℚ) * (n : ℚ) ^ 2 <
        2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) := by
      nlinarith
    have hsimp : 2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) =
        50 * (crossEdges G I S : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) +
        50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
      dsimp only [w]
      field_simp [ne_of_gt hIq_pos]
      ring
    rw [hsimp] at hmul
    exact_mod_cast le_of_lt hmul

/-- Fractional cut `fcut_10R`: weight `1` on indep `A` and `(n - 2|A|)/(2|R|)` on disjoint `R`. -/


/- ## Section 2: Pillar 1 — Recursive 4-colorable subset floor `Q0` and sharpened `V`-level bounds -/

private lemma k_color_subset_Q0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ∀ (k : ℕ), k ≤ 4 →
    ∀ (W : Finset V) (col : V → Fin k),
      (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → col x ≠ col y) →
      Fintype.card V ≤ 2 * #W →
      8 * (#W : ℚ) ^ 2 - 4 * (#W : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 <
        50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  intro k
  induction k with
  | zero =>
    intro _ W col _ hW
    have hpos : 0 < #W := by omega
    obtain ⟨w, _⟩ := Finset.card_pos.mp hpos
    exact Fin.elim0 (col w)
  | succ k ih =>
    intro hk W col hcol hW
    by_cases hk0 : k = 0
    · subst hk0
      have hind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv huv =>
        hcol u hu v hv huv (Fin.ext (by have := (col u).isLt; have := (col v).isLt; omega))
      obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G W hind (by omega)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    by_cases hWeq : 2 * #W = n
    · have h1 := hH (W : Set V) (by rw [Set.ncard_coe_finset]; omega)
      have h1q : ((n : ℚ) ^ 2) < 50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := by
        exact_mod_cast h1
      have hWq : 2 * (#W : ℚ) = (n : ℚ) := by exact_mod_cast hWeq
      nlinarith
    have hWgt : n < 2 * #W := by omega
    let M : ℚ := (#W : ℚ) / (n : ℚ)
    let t : ℚ := M - 1 / 2
    have ht_pos : 0 < t := by
      dsimp [t, M]
      rw [sub_pos, lt_div_iff₀ hn_pos]
      have : (n : ℚ) < 2 * (#W : ℚ) := by exact_mod_cast hWgt
      linarith
    have hM_le1 : M ≤ 1 := by
      dsimp [M]; rw [div_le_one hn_pos]
      exact_mod_cast Finset.card_le_univ W
    have ht_le_half : t ≤ 1 / 2 := by dsimp [t]; linarith
    let C : Fin (k + 1) → Finset V := fun i => W.filter (fun v => col v = i)
    let s : Fin (k + 1) → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
    let d : Fin (k + 1) → ℚ := fun i => max 0 (t - s i)
    let E : ℚ := ((G.induce (W : Set V)).edgeSet.ncard : ℚ)
    let degC : Fin (k + 1) → ℚ := fun i => (crossEdges G (C i) (W \ C i) : ℚ)
    have hC_ind : ∀ i : Fin (k + 1), ∀ u ∈ C i, ∀ v ∈ C i, ¬ G.Adj u v := by
      intro i u hu v hv huv
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      exact hcol u hu'.1 v hv'.1 huv (hu'.2.trans hv'.2.symm)
    have hs_lt_half : ∀ i : Fin (k + 1), s i < 1 / 2 := by
      intro i; by_contra hge; push Not at hge
      have h2 : (n : ℚ) ≤ 2 * (#(C i) : ℚ) := by
        dsimp [s] at hge; rw [le_div_iff₀ hn_pos] at hge; linarith
      have h2n : n ≤ 2 * #(C i) := by exact_mod_cast h2
      obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G (C i) (hC_ind i) (by omega)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hsum_card : (∑ i : Fin (k + 1), #(C i)) = #W := by
      have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin (k + 1)))) (t := C) (by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hunion : (Finset.univ : Finset (Fin (k + 1))).biUnion C = W := by
        ext v; simp [C]
      rw [hunion] at h; exact h.symm
    have hsum_s : (∑ i : Fin (k + 1), s i) = 1 / 2 + t := by
      dsimp [s, t, M]
      rw [← Finset.sum_div]
      have hq : (∑ i : Fin (k + 1), (#(C i) : ℚ)) = (#W : ℚ) := by exact_mod_cast hsum_card
      rw [hq]; ring
    have hsum_deg : (∑ i : Fin (k + 1), degC i) = 2 * E := by
      have hnat : (∑ i : Fin (k + 1), crossEdges G (C i) (W \ C i)) = crossEdges G W W := by
        have hpart : ∀ i : Fin (k + 1), crossEdges G (C i) (W \ C i) = crossEdges G (C i) W := by
          intro i
          have hsub : C i ⊆ W := Finset.filter_subset _ W
          have hunion : (W \ C i) ∪ C i = W := Finset.sdiff_union_of_subset hsub
          have hdisj : Disjoint (W \ C i) (C i) := Finset.sdiff_disjoint
          conv_rhs => rw [← hunion]
          rw [crossEdges_union_right G hdisj, crossEdges_indep_self G (hC_ind i), add_zero]
        simp_rw [hpart, crossEdges_eq_sum_ite]
        rw [← Finset.sum_biUnion (by
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro v h1 h2
          exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hunion : (Finset.univ : Finset (Fin (k + 1))).biUnion C = W := by ext v; simp [C]
        rw [hunion]
      rw [crossEdges_self_eq_two_mul_induce] at hnat
      dsimp [degC, E]; exact_mod_cast hnat
    -- Per-color inequality:
    have hper : ∀ i : Fin (k + 1),
        (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2) <
          50 * ((s i + d i) * E - t * degC i) := by
      intro i
      let U : Finset V := W \ C i
      have hCsub : C i ⊆ W := Finset.filter_subset _ W
      have hdisjCU : Disjoint (C i) U := Finset.disjoint_sdiff
      have hCU_union : C i ∪ U = W := Finset.union_sdiff_of_subset hCsub
      have hcardCU : #(C i) + #U = #W := by
        rw [← Finset.card_union_of_disjoint hdisjCU, hCU_union]
      have hedgeU : ((G.induce (U : Set V)).edgeSet.ncard : ℚ) = E - degC i := by
        have h1 : crossEdges G W W = crossEdges G U U + 2 * crossEdges G (C i) U := by
          rw [← hCU_union, crossEdges_union_left G hdisjCU, crossEdges_union_right G hdisjCU,
              crossEdges_union_right G hdisjCU, crossEdges_indep_self G (hC_ind i),
              crossEdges_comm G U (C i)]
          omega
        rw [crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce] at h1
        have hq : 2 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) =
            2 * ((G.induce (U : Set V)).edgeSet.ncard : ℚ) + 2 * (crossEdges G (C i) U : ℚ) := by
          exact_mod_cast h1
        dsimp [E, degC, U] at hq ⊢; linarith
      by_cases hst : t ≤ s i
      · -- Branch 1: M - s i <= 1/2, put x = 1 on U and x = (s i - t) / s i on C i
        have hdi : d i = 0 := max_eq_left (by linarith)
        have hsi_pos : 0 < s i := lt_of_lt_of_le ht_pos hst
        let r : ℚ := (s i - t) / s i
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hsi_pos.le
        have hr1 : r ≤ 1 := (div_le_one hsi_pos).mpr (by linarith)
        let x : V → ℚ := fun v => if v ∈ U then 1 else if v ∈ C i then r else 0
        have hbox : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
          dsimp [x]; split_ifs <;> constructor <;> linarith
        have hsum_x : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
          have h1 : ∀ v : V, x v = (if v ∈ U then (1 : ℚ) else 0) + (if v ∈ C i then r else 0) := by
            intro v; dsimp [x]
            by_cases hU : v ∈ U
            · have hC : v ∉ C i := Finset.disjoint_right.mp hdisjCU hU
              simp [hU, hC]
            · simp [hU]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          have hUq : (#U : ℚ) = (#W : ℚ) - (#(C i) : ℚ) := by
            have : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
            linarith
          have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
          have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
            dsimp [t, M]; field_simp [hn_pos.ne']; ring
          rw [hUq, hWq, hCiq]; dsimp [r]; field_simp [hsi_pos.ne']; linarith
        have hquad_x : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
            2 * ((E - degC i) + r * degC i) := by
          have hsplit : ∀ u : V, (∑ v : V, if G.Adj u v then x u * x v else 0) =
              x u * ((∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) +
                     r * (∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0)) := by
            intro u
            have h2 : ∀ v : V, (if G.Adj u v then x u * x v else 0) =
                (if v ∈ U then (if G.Adj u v then x u else 0) else 0) +
                (if v ∈ C i then (if G.Adj u v then x u * r else 0) else 0) := by
              intro v; dsimp [x]
              by_cases hU : v ∈ U
              · have hC : v ∉ C i := Finset.disjoint_right.mp hdisjCU hU
                by_cases hadj : G.Adj u v <;> simp [hU, hC, hadj]
              · by_cases hC : v ∈ C i <;> by_cases hadj : G.Adj u v <;> simp [hU, hC, hadj]
            simp_rw [h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
            have ha : (∑ v ∈ U, if G.Adj u v then x u else 0) = x u * (∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            have hb : (∑ v ∈ C i, if G.Adj u v then x u * r else 0) =
                x u * r * (∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            rw [ha, hb]; ring
          simp_rw [hsplit]
          have houter : ∀ f : V → ℚ, (∑ u : V, x u * f u) = (∑ u ∈ U, f u) + r * (∑ u ∈ C i, f u) := by
            intro f
            have h3 : ∀ u : V, x u * f u =
                (if u ∈ U then f u else 0) + (if u ∈ C i then r * f u else 0) := by
              intro u; dsimp [x]
              by_cases hU : u ∈ U
              · have hC : u ∉ C i := Finset.disjoint_right.mp hdisjCU hU
                simp [hU, hC]
              · by_cases hC : u ∈ C i <;> simp [hU, hC]
            simp_rw [h3, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
          rw [houter]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hUU : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) = 2 * (E - degC i) := by
            rw [← hedgeU]
            have h1 : (crossEdges G U U : ℚ) = 2 * ((G.induce (U : Set V)).edgeSet.ncard : ℚ) := by
              rw [crossEdges_self_eq_two_mul_induce]; push_cast; rfl
            rw [← h1, crossEdges_eq_sum_ite]; push_cast; rfl
          have hUC : (∑ u ∈ U, ∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) = degC i := by
            dsimp [degC, U]; rw [crossEdges_comm, crossEdges_eq_sum_ite]; push_cast; rfl
          have hCU : (∑ u ∈ C i, ∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) = degC i := by
            dsimp [degC, U]; rw [crossEdges_eq_sum_ite]; push_cast; rfl
          have hCC : (∑ u ∈ C i, ∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) = 0 := by
            have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G (hC_ind i)
            rw [crossEdges_eq_sum_ite] at this; exact_mod_cast this
          rw [hUU, hUC, hCU, hCC]; ring
        have hgt : (n : ℚ) ^ 2 < 25 * (2 * ((E - degC i) + r * degC i)) := by
          by_contra hle; push Not at hle
          obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum_x
            (by rw [hquad_x]; exact hle)
          exact absurd hV2 (not_le.mpr (hH V' hV1))
        have hmul := mul_lt_mul_of_pos_right hgt hsi_pos
        rw [hdi]
        have hR : 25 * (2 * ((E - degC i) + r * degC i)) * s i = 50 * ((s i + 0) * E - t * degC i) := by
          dsimp [r]; field_simp [hsi_pos.ne']; ring
        linarith
      · -- Branch 2: s i < t, so U = W \ C i has size > n/2 and is k-colorable!
        push Not at hst
        have hdi : d i = t - s i := max_eq_right (by linarith)
        have hU_ge : n ≤ 2 * #U := by
          have hUq : (#U : ℚ) = (1 / 2 + d i) * (n : ℚ) := by
            have h1 : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
            have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
            have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
              dsimp [t, M]; field_simp [hn_pos.ne']; ring
            rw [hdi]; linarith
          have hdi_pos : 0 < d i := by rw [hdi]; linarith
          have : (n : ℚ) ≤ 2 * (#U : ℚ) := by rw [hUq]; nlinarith
          exact_mod_cast this
        -- Construct k-coloring on U by removing color i!
        let colU : V → Fin k := fun v =>
          if hlt : (col v).val < i.val then ⟨(col v).val, by omega⟩
          else if hgt : i.val < (col v).val then ⟨(col v).val - 1, by omega⟩
          else ⟨0, by omega⟩
        have hcolU : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → colU x ≠ colU y := by
          intro x hx y hy hxy heq
          have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
          have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
          have hxi : col x ≠ i := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxW, h⟩)
          have hyi : col y ≠ i := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyW, h⟩)
          have hxyne : col x ≠ col y := hcol x hxW y hyW hxy
          have hval := congrArg Fin.val heq
          dsimp [colU] at hval
          have hxne : (col x).val ≠ i.val := fun h => hxi (Fin.ext h)
          have hyne : (col y).val ≠ i.val := fun h => hyi (Fin.ext h)
          by_cases hxi_lt : (col x).val < i.val <;> by_cases hyi_lt : (col y).val < i.val
          · simp only [hxi_lt, hyi_lt, ↓reduceDIte] at hval; exact hxyne (Fin.ext hval)
          · have hgt_y : i.val < (col y).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_y, ↓reduceDIte] at hval; omega
          · have hgt_x : i.val < (col x).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_x, ↓reduceDIte] at hval; omega
          · have hgt_x : i.val < (col x).val := by omega
            have hgt_y : i.val < (col y).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_x, hgt_y, ↓reduceDIte] at hval
            exact hxyne (Fin.ext (by omega))
        have hih := ih (by omega) U colU hcolU hU_ge
        rw [hedgeU] at hih
        have hUq : (#U : ℚ) = (1 / 2 + d i) * (n : ℚ) := by
          have h1 : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
          have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
          have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
            dsimp [t, M]; field_simp [hn_pos.ne']; ring
          rw [hdi]; linarith
        have hih' : (n : ℚ) ^ 2 * (1 + 4 * d i + 8 * d i ^ 2) < 50 * (E - degC i) := by
          rw [hUq] at hih; linarith
        have hmul := mul_lt_mul_of_pos_right hih' ht_pos
        have hsidi : s i + d i = t := by rw [hdi]; ring
        have hL : (n : ℚ) ^ 2 * (1 + 4 * d i + 8 * d i ^ 2) * t =
            (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2) := by
          rw [← hsidi]; ring
        have hR : 50 * (E - degC i) * t = 50 * ((s i + d i) * E - t * degC i) := by
          rw [hsidi]; ring
        linarith
    -- Sum hper over all i : Fin (k + 1)!
    have hsum_per : (∑ i : Fin (k + 1), (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2)) <
        ∑ i : Fin (k + 1), 50 * ((s i + d i) * E - t * degC i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hper i)
    let Dsum : ℚ := ∑ i : Fin (k + 1), d i
    have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun i _ => le_max_left _ _
    have hLHS_simp : (∑ i : Fin (k + 1), 50 * ((s i + d i) * E - t * degC i)) =
        50 * ((1 / 2 - t + Dsum) * E) := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hsum_s, hsum_deg]
      dsimp [Dsum]; ring
    have hden_pos : 0 < 1 / 2 - t + Dsum := by
      by_cases hth : t < 1 / 2
      · linarith
      · have hteq : t = 1 / 2 := le_antisymm ht_le_half (not_lt.mp hth)
        have h0 : 0 < d ⟨0, Nat.succ_pos k⟩ := by
          dsimp [d]; rw [lt_max_iff]; right
          have hlt := hs_lt_half ⟨0, Nat.succ_pos k⟩
          change 0 < t - s ⟨0, Nat.succ_pos k⟩
          linarith
        have hle : d ⟨0, Nat.succ_pos k⟩ ≤ Dsum :=
          Finset.single_le_sum (f := d) (fun i _ => le_max_left _ _) (Finset.mem_univ _)
        linarith
    have hsq_sum : 0 ≤ ∑ i : Fin (k + 1), (d i - t / 2) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq_exp : (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) =
        (∑ i : Fin (k + 1), d i ^ 2) - t * Dsum + ((k + 1 : ℕ) : ℚ) * (t ^ 2 / 4) := by
      have h1 : ∀ i : Fin (k + 1), (d i - t / 2) ^ 2 = d i ^ 2 - t * d i + t ^ 2 / 4 := fun i => by ring
      dsimp [Dsum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hRHS_ge : (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) ≤
        (1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2) := by
      have hk4 : ((k + 1 : ℕ) : ℚ) ≤ 4 := by exact_mod_cast hk
      have hdiff : ((1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2)) -
          (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) =
          (4 - ((k + 1 : ℕ) : ℚ)) * (2 * t ^ 3) + 8 * t * (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) := by
        rw [hsq_exp]; ring
      have ht3 : 0 ≤ (4 - ((k + 1 : ℕ) : ℚ)) * (2 * t ^ 3) := by positivity
      have ht8 : 0 ≤ 8 * t * (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) := by positivity
      linarith
    have hRHS_eq : (∑ i : Fin (k + 1), (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2)) =
        (n : ℚ) ^ 2 * ((1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2)) := by
      dsimp [Dsum]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_s]
    rw [hRHS_eq, hLHS_simp] at hsum_per
    have hcomb : (n : ℚ) ^ 2 * (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) <
        (50 * E) * (1 / 2 - t + Dsum) := by
      have hn2 : 0 ≤ (n : ℚ) ^ 2 := sq_nonneg _
      nlinarith only [hsum_per, hRHS_ge, hn2]
    have hdiv := lt_of_mul_lt_mul_right hcomb hden_pos.le
    have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
      dsimp [t, M]; field_simp [hn_pos.ne']; ring
    rw [hWq]; dsimp [E] at hdiv
    have hpoly : 8 * ((1 / 2 + t) * (n : ℚ)) ^ 2 - 4 * ((1 / 2 + t) * (n : ℚ)) * (n : ℚ) + (n : ℚ) ^ 2 =
        (n : ℚ) ^ 2 * (1 + 4 * t + 8 * t ^ 2) := by ring
    rw [hpoly]; exact hdiv

private lemma four_color_subset_Q0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h4 : G.Colorable 4) (W : Finset V) (hW : Fintype.card V ≤ 2 * #W) :
    8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
      25 * (crossEdges G W W : ℤ) := by
  obtain ⟨c⟩ := h4
  have hq := k_color_subset_Q0 G hn hH 4 (le_refl 4) W c (fun _ _ _ _ huv => c.valid huv) hW
  rw [crossEdges_self_eq_two_mul_induce]
  have hq' : ((8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 : ℤ) : ℚ) <
      ((25 * (2 * (G.induce (W : Set V)).edgeSet.ncard : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc 8 * (#W : ℚ) ^ 2 - 4 * (#W : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2
        < 50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := hq
      _ = 25 * (2 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ)) := by ring
  exact_mod_cast hq'

/- Color-class pair/triple bounds and sharpened 4-colorable floor -/
private lemma col_sum_weight {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) (w : Fin k → ℚ) :
    (∑ v : V, w (c v)) = ∑ i : Fin k, w i * (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) := by
  have hpart : (∑ v : V, w (c v)) = ∑ i : Fin k, ∑ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = i), w (c v) = w i :=
    fun v hv => congrArg w (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma col_quad_sum {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin k)) (w : Fin k → ℚ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, w i * w j *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => c u) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ u ∈ (Finset.univ : Finset V).filter (fun u => c u = i),
      (∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      ∑ j : Fin k, w i * w j *
        (#(((Finset.univ : Finset V).filter (fun v => c v = j)).filter (G.Adj u)) : ℚ) := by
    intro u hu
    have hcu : c u = i := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ v ∈ (Finset.univ : Finset V).filter (fun v => c v = j),
        (if G.Adj u v then w (c u) * w (c v) else 0) =
        if G.Adj u v then w i * w j else 0 := fun v hv => by rw [hcu, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]; congr 1
  dsimp [crossEdges]; push_cast; rfl

private lemma col_pair_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j : Fin k} (hij : i ≠ j)
    (hai : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) < 1 / 2)
    (haj : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ))
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ)) *
      (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                    ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i) / a j
  have hr0 : 0 ≤ r := div_nonneg (by linarith) haj.le
  have hr1 : r ≤ 1 := (div_le_one haj).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i then 1 else if p = j then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij]
      · by_cases hpj : p = j <;> simp [hpi, hpj, hij.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have haj' : a j ≠ 0 := haj.ne'
    rw [hCi, hCj]; dsimp [r]; field_simp [haj']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) = 2 * r * E i j := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * r * E i j
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then r * E i j else 0) + (if p1 = j then r * E j i else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + r * E p1 j) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij]
          · by_cases h2j : p2 = j <;> simp [h2i, h2j, hij.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin r (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i]
        · rw [hin 0 (by dsimp [w]; simp [h1i, h1j])]; simp [h1i, h1j]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * r * E i j) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt haj
  have haj' : a j ≠ 0 := haj.ne'
  have hs : 25 * (2 * r * E i j) * a j = 50 * (1 / 2 - a i) * E i j := by
    dsimp [r]; field_simp [haj']; ring
  change (n : ℚ) ^ 2 * a j < 50 * (1 / 2 - a i) * E i j
  rw [← hs]; exact hmul

private lemma col_triple_cut {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (c : G.Coloring (Fin k)) (hn_pos : (0 : ℚ) < (Fintype.card V : ℚ))
    {i j t : Fin k} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hat : 0 < (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ))
    (hle : (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) ≤ 1 / 2)
    (hge : 1 / 2 ≤ (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ) +
      (#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) :
    (Fintype.card V : ℚ) ^ 2 *
      ((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) <
    50 * (((#((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) / (Fintype.card V : ℚ)) *
        (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                      ((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) +
      (1 / 2 - (#((Finset.univ : Finset V).filter (fun v => c v = i)) : ℚ) / (Fintype.card V : ℚ) -
        (#((Finset.univ : Finset V).filter (fun v => c v = j)) : ℚ) / (Fintype.card V : ℚ)) *
        ((crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = i))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ) +
         (crossEdges G ((Finset.univ : Finset V).filter (fun v => c v = j))
                       ((Finset.univ : Finset V).filter (fun v => c v = t)) : ℚ))) := by
  set n := Fintype.card V
  let C : Fin k → Finset V := fun p => (Finset.univ : Finset V).filter (fun v => c v = p)
  let a : Fin k → ℚ := fun p => (#(C p) : ℚ) / (n : ℚ)
  let E : Fin k → Fin k → ℚ := fun p q => (crossEdges G (C p) (C q) : ℚ)
  let r : ℚ := (1 / 2 - a i - a j) / a t
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hat.le
  have hr1 : r ≤ 1 := (div_le_one hat).mpr (by linarith)
  let w : Fin k → ℚ := fun p => if p = i ∨ p = j then 1 else if p = t then r else 0
  have hbox : ∀ v : V, 0 ≤ w (c v) ∧ w (c v) ≤ 1 := fun v => by
    dsimp [w]; split_ifs <;> constructor <;> linarith
  have hw_sum : (n : ℚ) / 2 ≤ ∑ v : V, w (c v) := by
    rw [col_sum_weight (fun v => c v) w]
    change (n : ℚ) / 2 ≤ ∑ p : Fin k, w p * (#(C p) : ℚ)
    have h1 : ∀ p : Fin k, w p * (#(C p) : ℚ) =
        (if p = i then (#(C p) : ℚ) else 0) + (if p = j then (#(C p) : ℚ) else 0) +
        (if p = t then r * (#(C p) : ℚ) else 0) := by
      intro p; dsimp [w]; by_cases hpi : p = i
      · subst hpi; simp [hij, hit]
      · by_cases hpj : p = j
        · subst hpj; simp [hpi, hjt]
        · by_cases hpt : p = t <;> simp [hpi, hpj, hpt, hit.symm, hjt.symm]
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hCi : (#(C i) : ℚ) = a i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCj : (#(C j) : ℚ) = a j * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hCt : (#(C t) : ℚ) = a t * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
    have hat' : a t ≠ 0 := hat.ne'
    rw [hCi, hCj, hCt]; dsimp [r]; field_simp [hat']; linarith
  have hw_quad : (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
      2 * (E i j + r * (E i t + E j t)) := by
    rw [col_quad_sum G c w]
    change (∑ p1 : Fin k, ∑ p2 : Fin k, w p1 * w p2 * E p1 p2) = 2 * (E i j + r * (E i t + E j t))
    have hsym : ∀ p q : Fin k, E p q = E q p := fun p q => by
      dsimp [E]; exact_mod_cast crossEdges_comm G (C p) (C q)
    have hdiag : ∀ p : Fin k, E p p = 0 := fun p => by
      dsimp [E]
      have : crossEdges G (C p) (C p) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      exact_mod_cast this
    have hout : ∀ p1 : Fin k, (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
        (if p1 = i then E i j + r * E i t else 0) +
        (if p1 = j then E j i + r * E j t else 0) +
        (if p1 = t then r * E t i + r * E t j else 0) := by
      intro p1
      have hin : ∀ c1 : ℚ, w p1 = c1 → (∑ p2 : Fin k, w p1 * w p2 * E p1 p2) =
          c1 * (E p1 i + E p1 j + r * E p1 t) := by
        intro c1 hc1
        have h2 : ∀ p2 : Fin k, w p1 * w p2 * E p1 p2 =
            (if p2 = i then c1 * E p1 p2 else 0) + (if p2 = j then c1 * E p1 p2 else 0) +
            (if p2 = t then c1 * r * E p1 p2 else 0) := by
          intro p2; rw [hc1]; dsimp [w]; by_cases h2i : p2 = i
          · subst h2i; simp [hij, hit]
          · by_cases h2j : p2 = j
            · subst h2j; simp [h2i, hjt]
            · by_cases h2t : p2 = t <;> simp [h2i, h2j, h2t, hit.symm, hjt.symm]
        simp_rw [h2, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      by_cases h1i : p1 = i
      · subst h1i; rw [hin 1 (by dsimp [w]; simp), hdiag p1]; simp [hij, hit]
      · by_cases h1j : p1 = j
        · subst h1j; rw [hin 1 (by dsimp [w]; simp [h1i]), hdiag p1]; simp [h1i, hjt]
        · by_cases h1t : p1 = t
          · subst h1t; rw [hin r (by dsimp [w]; simp [h1i, h1j]), hdiag p1]; simp [h1i, h1j]; ring
          · rw [hin 0 (by dsimp [w]; simp [h1i, h1j, h1t])]; simp [h1i, h1j, h1t]
    simp_rw [hout, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsym j i, hsym t i, hsym t j]; ring
  have hgt : (n : ℚ) ^ 2 < 25 * (2 * (E i j + r * (E i t + E j t))) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G (fun v => w (c v)) hbox hw_sum
      (by rw [hw_quad]; exact hle)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  have hmul := mul_lt_mul_of_pos_right hgt hat
  have hat' : a t ≠ 0 := hat.ne'
  have hs : 25 * (2 * (E i j + r * (E i t + E j t))) * a t =
      50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t)) := by
    dsimp [r]; field_simp [hat']; ring
  change (n : ℚ) ^ 2 * a t < 50 * (a t * E i j + (1 / 2 - a i - a j) * (E i t + E j t))
  rw [← hs]; exact hmul

private lemma titu_two {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  have hsum : 0 < x + y := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y) * (x + y) - 4 = (x - y) ^ 2 / (x * y) := by
    field_simp [hx.ne', hy.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) := by positivity
  linarith

private lemma titu_three' {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x + y + z) ≤ 1 / x + 1 / y + 1 / z := by
  have hsum : 0 < x + y + z := by linarith
  rw [div_le_iff₀ hsum]
  have hid : (1 / x + 1 / y + 1 / z) * (x + y + z) - 9 =
      (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    field_simp [hx.ne', hy.ne', hz.ne']; ring
  have hnn : 0 ≤ (x - y) ^ 2 / (x * y) + (y - z) ^ 2 / (y * z) + (z - x) ^ 2 / (z * x) := by
    positivity
  linarith

/- ## Section 2: 3-colorable half-plus subset floors `Q3a`/`Q3b` -/

private lemma indep_fractional_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I S : Finset V) (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hS_lt : 2 * #S < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#I + #S)) :
    2 * (#I : ℚ) * (Fintype.card V : ℚ) ^ 2 <
      50 * (crossEdges G I S : ℚ) * ((Fintype.card V : ℚ) - 2 * (#S : ℚ)) +
      50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
  set n := Fintype.card V
  have hI_pos : 0 < #I := by omega
  have hIq_pos : (0 : ℚ) < (#I : ℚ) := by exact_mod_cast hI_pos
  have hS_lt_q : 2 * (#S : ℚ) < (n : ℚ) := by exact_mod_cast hS_lt
  have hcov_q : (n : ℚ) ≤ 2 * ((#I : ℚ) + (#S : ℚ)) := by exact_mod_cast hcov
  let w : ℚ := ((n : ℚ) - 2 * (#S : ℚ)) / (2 * (#I : ℚ))
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let x : V → ℚ := fun v => if v ∈ S then 1 else if v ∈ I then w else 0
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
    intro v; dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
    have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ S ∪ I → x v = 0 := by
      intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj.symm]
    have h1 : ∑ v ∈ S, x v = (#S : ℚ) := by
      trans ∑ _v ∈ S, (1 : ℚ); · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
      · simp
    have h2 : ∑ v ∈ I, x v = (#I : ℚ) * w := by
      trans ∑ _v ∈ I, w
      · exact Finset.sum_congr rfl fun v hv => by
          have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
          simp [x, hv, hvS]
      · simp
    rw [h1, h2]; dsimp only [w]; field_simp [ne_of_gt hIq_pos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
    by_contra hle; push Not at hle
    obtain ⟨V', hV'1, hV'2⟩ := fractional_sparse_half_half G x hbox hsum hle
    exact absurd hV'2 (not_le.mpr (hH V' hV'1))
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      (crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ) := by
    have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        ∑ u ∈ S ∪ I, ∑ v ∈ S ∪ I, if G.Adj u v then x u * x v else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
      · intro u _ hu; simp only [Finset.mem_union, not_or] at hu
        exact Finset.sum_eq_zero fun v _ => by simp [x, hu.1, hu.2]
    rw [houter, Finset.sum_union hdisj.symm]; simp_rw [Finset.sum_union hdisj.symm]
    have hSS : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = (crossEdges G S S : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast
      exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by simp [x, hu, hv]
    have hSI : (∑ u ∈ S, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
      rw [crossEdges_comm G I S, crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
      simp only [x, hu, hv, hvS, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
    have hIS : (∑ u ∈ I, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
      rw [crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
      simp only [x, hu, hv, huS, ↓reduceIte, mul_one, mul_ite, mul_zero]
    have hII : (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [hI u hu v hv]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS, hSI, hIS, hII]; ring
  rw [hquad] at hedge_gt
  have hmul : 2 * (#I : ℚ) * (n : ℚ) ^ 2 <
      2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) := by
    nlinarith
  have hsimp : 2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) =
      50 * (crossEdges G I S : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) +
      50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
    dsimp only [w]; field_simp [ne_of_gt hIq_pos]; ring
  linarith

lemma bterm1_nn {c x x' : ℚ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hx' : 0 ≤ x') (i j : ℕ) :
    0 ≤ c * x ^ i * x' ^ j :=
  mul_nonneg (mul_nonneg hc (pow_nonneg hx _)) (pow_nonneg hx' _)

lemma lt_of_mul_lt_and_poly {A B E P : ℚ} (hA : 0 < A) (hBE : B < E * A)
    (hP : 0 ≤ B - A * P) : P < E := by
  have h1 : A * P < A * E := by linarith
  exact lt_of_mul_lt_mul_left h1 (le_of_lt hA)

lemma poly_case1 {M E : ℚ} (hM_ge : (1 : ℚ) / 2 ≤ M) (hM_lt1 : M < 1)
    (hEM : M < E * (1 - M)) :
    (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4 < E) ∧
    (11 * M - (11 : ℚ) / 2 < E) ∧
    (8 * M ^ 2 - 4 * M + 1 < E) := by
  have h1M : 0 < 1 - M := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hid : M - (1 - M) * (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4) =
        (2 * M - 1) * (24 * M ^ 2 - 29 * M + 9) / 4 := by ring
    have hq : 0 ≤ 24 * M ^ 2 - 29 * M + 9 := by nlinarith [sq_nonneg (48 * M - 29)]
    have hpos : 0 ≤ M - (1 - M) * (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4) := by
      rw [hid]; exact div_nonneg (mul_nonneg (by linarith) hq) (by norm_num)
    exact lt_of_mul_lt_and_poly h1M hEM hpos
  · have hpos : 0 ≤ M - (1 - M) * (11 * M - (11 : ℚ) / 2) := by
      nlinarith [sq_nonneg (44 * M - 31)]
    exact lt_of_mul_lt_and_poly h1M hEM hpos
  · have hpos : 0 ≤ M - (1 - M) * (8 * M ^ 2 - 4 * M + 1) := by
      have hid : M - (1 - M) * (8 * M ^ 2 - 4 * M + 1) = (2 * M - 1) ^ 3 := by ring
      rw [hid]; exact pow_nonneg (by linarith) 3
    exact lt_of_mul_lt_and_poly h1M hEM hpos

lemma poly_case2 {u s2 E : ℚ} (hu_lo : (1 : ℚ) / 2 ≤ u) (hu_hi : u ≤ (4 : ℚ) / 5)
    (hs2_nn : 0 ≤ s2) (hs2_hi : 2 * s2 ≤ 1 - u)
    (hE_c2 : u * (1 + 2 * s2) < E * (1 - u) * (1 - 2 * s2)) :
    (12 * (u + s2) ^ 2 - (17 : ℚ) / 2 * (u + s2) + (9 : ℚ) / 4 < E) ∧
    (11 * (u + s2) - (11 : ℚ) / 2 < E) ∧
    (8 * (u + s2) ^ 2 - 4 * (u + s2) + 1 < E) := by
  have h1u : 0 < 1 - u := by linarith
  have h12s2 : 0 < 1 - 2 * s2 := by linarith
  have hden_pos : 0 < (1 - u) * (1 - 2 * s2) := mul_pos h1u h12s2
  have hE_c2' : u * (1 + 2 * s2) < E * ((1 - u) * (1 - 2 * s2)) := by linarith
  set x : ℚ := (u - (1 : ℚ) / 2) / ((3 : ℚ) / 10)
  set y : ℚ := 2 * s2 / (1 - u)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt h1u)
  have hy1 : y ≤ 1 := (div_le_one h1u).mpr (by linarith)
  have hu_eq : u = (1 : ℚ) / 2 + (3 : ℚ) / 10 * x := by dsimp [x]; ring
  have hs2_eq : s2 = y * (1 - u) / 2 := by
    dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt h1u)]; ring
  have hx1' : 0 ≤ 1 - x := by linarith
  have hy1' : 0 ≤ 1 - y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hpoly : 0 ≤ 4 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (12 * (u + s2) ^ 2 - (17 : ℚ) / 2 * (u + s2) + (9 : ℚ) / 4)) := by
      have hid : 4 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
          (12 * (u + s2) ^ 2 - (17 : ℚ) / 2 * (u + s2) + (9 : ℚ) / 4)) =
          ((3 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (99 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (87 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^4 + ((1 : ℚ) / 4 * (x)^0 * (1 - x)^4 + (11 : ℚ) / 20 * (x)^1 * (1 - x)^3 + (3 : ℚ) / 50 * (x)^2 * (1 - x)^2 + (61 : ℚ) / 25 * (x)^3 * (1 - x)^1 + (1918 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^3 + ((1 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (11 : ℚ) / 40 * (x)^1 * (1 - x)^3 + (129 : ℚ) / 100 * (x)^2 * (1 - x)^2 + (1367 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (3191 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^2 + ((1 : ℚ) / 4 * (x)^0 * (1 - x)^4 + (13 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (78 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (674 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (476 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^1 + ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (51 : ℚ) / 40 * (x)^1 * (1 - x)^3 + (189 : ℚ) / 100 * (x)^2 * (1 - x)^2 + (246 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (672 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^4 * (1 - y)^0 := by rw [hs2_eq, hu_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 1 3) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 4) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 3)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 4 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c2' (by linarith)
  · have hcub : 0 ≤ 44 - 188 * u + 264 * u ^ 2 - 121 * u ^ 3 := by
      have hid : 44 - 188 * u + 264 * u ^ 2 - 121 * u ^ 3 = (7 : ℚ) / 8 * (x)^0 * (1 - x)^12 + (243 : ℚ) / 40 * (x)^1 * (1 - x)^11 + (33 : ℚ) / 2 * (x)^2 * (1 - x)^10 + (5027 : ℚ) / 250 * (x)^3 * (1 - x)^9 + (3861 : ℚ) / 500 * (x)^4 * (1 - x)^8 + (3069 : ℚ) / 500 * (x)^5 * (1 - x)^7 + (12243 : ℚ) / 250 * (x)^6 * (1 - x)^6 + (27027 : ℚ) / 250 * (x)^7 * (1 - x)^5 + (120483 : ℚ) / 1000 * (x)^8 * (1 - x)^4 + (78947 : ℚ) / 1000 * (x)^9 * (1 - x)^3 + (3861 : ℚ) / 125 * (x)^10 * (1 - x)^2 + (834 : ℚ) / 125 * (x)^11 * (1 - x)^1 + (76 : ℚ) / 125 * (x)^12 * (1 - x)^0 := by
        rw [hu_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 12) (bterm1_nn (by norm_num) hx0 hx1' 1 11)) (bterm1_nn (by norm_num) hx0 hx1' 2 10)) (bterm1_nn (by norm_num) hx0 hx1' 3 9)) (bterm1_nn (by norm_num) hx0 hx1' 4 8)) (bterm1_nn (by norm_num) hx0 hx1' 5 7)) (bterm1_nn (by norm_num) hx0 hx1' 6 6)) (bterm1_nn (by norm_num) hx0 hx1' 7 5)) (bterm1_nn (by norm_num) hx0 hx1' 8 4)) (bterm1_nn (by norm_num) hx0 hx1' 9 3)) (bterm1_nn (by norm_num) hx0 hx1' 10 2)) (bterm1_nn (by norm_num) hx0 hx1' 11 1)) (bterm1_nn (by norm_num) hx0 hx1' 12 0)
    have hcomp : 44 * (1 - u) * (2 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (11 * (u + s2) - (11 : ℚ) / 2))) =
        (44 * (1 - u) * s2 - (22 * u ^ 2 - 46 * u + 22)) ^ 2 +
        4 * u * (44 - 188 * u + 264 * u ^ 2 - 121 * u ^ 3) := by ring
    have hrhs : 0 ≤ 44 * (1 - u) * (2 * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (11 * (u + s2) - (11 : ℚ) / 2))) := by
      rw [hcomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hcub)
    have hpoly : 0 ≤ u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) * (11 * (u + s2) - (11 : ℚ) / 2) := by
      have hpos : 0 < 88 * (1 - u) := by linarith
      have hmul : 0 ≤ (88 * (1 - u)) * (u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
          (11 * (u + s2) - (11 : ℚ) / 2)) := by linarith
      exact nonneg_of_mul_nonneg_right hmul hpos
    exact lt_of_mul_lt_and_poly hden_pos hE_c2' hpoly
  · have hpoly : 0 ≤ u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
        (8 * (u + s2) ^ 2 - 4 * (u + s2) + 1) := by
      have hid : u * (1 + 2 * s2) - (1 - u) * (1 - 2 * s2) *
          (8 * (u + s2) ^ 2 - 4 * (u + s2) + 1) =
          ((27 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (27 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^3 + ((9 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (261 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (468 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^2 + ((3 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (27 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (198 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (543 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^1 + ((1 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (1 : ℚ) / 2 * (x)^1 * (1 - x)^3 + (21 : ℚ) / 25 * (x)^2 * (1 - x)^2 + (197 : ℚ) / 250 * (x)^3 * (1 - x)^1 + (212 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^0 := by rw [hs2_eq, hu_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 3 1) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 3) (bterm1_nn (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 2 2) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 1 3) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c2' hpoly

lemma poly_case3 {s0 r E : ℚ} (hs0_lo : (1 : ℚ) / 4 ≤ s0) (hs0_hi : s0 < (2 : ℚ) / 5)
    (hr_lo : 1 - 2 * s0 ≤ r) (hr_hi : r < (1 : ℚ) / 2)
    (hE_c3 : s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r < E * s0 * (1 - 2 * s0))
    (hE_pair : 2 * r < E * (1 - 2 * s0)) :
    (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E) ∧
    (11 * (s0 + r) - (11 : ℚ) / 2 < E) ∧
    (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E) := by
  have hs0_pos : 0 < s0 := by linarith
  have h12s0_pos : 0 < 1 - 2 * s0 := by linarith
  have hden_pos : 0 < s0 * (1 - 2 * s0) := mul_pos hs0_pos h12s0_pos
  have hE_c3' : s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r < E * (s0 * (1 - 2 * s0)) := by linarith
  set x : ℚ := (s0 - (1 : ℚ) / 4) / ((3 : ℚ) / 20)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have hs0_eq : s0 = (1 : ℚ) / 4 + (3 : ℚ) / 20 * x := by dsimp [x]; ring
  have hQ3a : 12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E := by
    have hden_y : 0 < 2 * s0 - (1 : ℚ) / 2 := by linarith
    set y : ℚ := (r - (1 - 2 * s0)) / (2 * s0 - (1 : ℚ) / 2)
    have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hden_y)
    have hy1 : y ≤ 1 := (div_le_one hden_y).mpr (by linarith)
    have hy1' : 0 ≤ 1 - y := by linarith
    have hr_eq : r = (1 - 2 * s0) + y * (2 * s0 - (1 : ℚ) / 2) := by
      dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt hden_y)]; ring
    have hpoly : 0 ≤ 4 * (s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
        s0 * (1 - 2 * s0) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) := by
      have hid : 4 * (s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
          s0 * (1 - 2 * s0) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) =
          ((3 : ℚ) / 16 * (x)^0 * (1 - x)^4 + (21 : ℚ) / 80 * (x)^1 * (1 - x)^3 + (9 : ℚ) / 50 * (x)^2 * (1 - x)^2 + (33 : ℚ) / 500 * (x)^3 * (1 - x)^1 + (6 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^2 + ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (9 : ℚ) / 10 * (x)^1 * (1 - x)^3 + (189 : ℚ) / 200 * (x)^2 * (1 - x)^2 + (69 : ℚ) / 100 * (x)^3 * (1 - x)^1 + (108 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^1 + ((3 : ℚ) / 16 * (x)^0 * (1 - x)^4 + (51 : ℚ) / 80 * (x)^1 * (1 - x)^3 + (189 : ℚ) / 200 * (x)^2 * (1 - x)^2 + (123 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (336 : ℚ) / 625 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 2) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c3' (by linarith)
  have hQ3b : 11 * (s0 + r) - (11 : ℚ) / 2 < E := by
    have hcub : 0 ≤ 242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1 := by
      have hid : 242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1 = (15 : ℚ) / 32 * (x)^0 * (1 - x)^3 + (51 : ℚ) / 80 * (x)^1 * (1 - x)^2 + (6 : ℚ) / 25 * (x)^2 * (1 - x)^1 + (111 : ℚ) / 125 * (x)^3 * (1 - x)^0 := by
        rw [hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)
    have hcomp : 4 * (2 * (s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
        s0 * (1 - 2 * s0) * (11 * (s0 + r) - (11 : ℚ) / 2))) =
        (4 * r + (22 * s0 ^ 2 - 9 * s0 - 1)) ^ 2 +
        (1 - 2 * s0) * (242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1) := by ring
    have hpoly : 0 ≤ s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r -
        s0 * (1 - 2 * s0) * (11 * (s0 + r) - (11 : ℚ) / 2) := by
      have hrhs : 0 ≤ (4 * r + (22 * s0 ^ 2 - 9 * s0 - 1)) ^ 2 +
          (1 - 2 * s0) * (242 * s0 ^ 3 - 165 * s0 ^ 2 + 32 * s0 - 1) :=
        add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h12s0_pos) hcub)
      linarith
    exact lt_of_mul_lt_and_poly hden_pos hE_c3' hpoly
  have hQ0 : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E := by
    by_cases hM58 : (5 : ℚ) / 8 ≤ s0 + r
    · have hid : (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4) -
          (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1) = (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 := by ring
      have hnn : 0 ≤ (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      linarith
    · have hE_gt2 : (2 : ℚ) < E := lt_of_mul_lt_and_poly h12s0_pos hE_pair (by linarith)
      have hm_hi : s0 + r - (1 : ℚ) / 4 < (3 : ℚ) / 8 := by linarith
      have hm_lo : 0 ≤ s0 + r - (1 : ℚ) / 4 := by linarith
      have hsq : (s0 + r - (1 : ℚ) / 4) ^ 2 ≤ ((3 : ℚ) / 8) ^ 2 := by nlinarith
      have hid : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 = 8 * (s0 + r - (1 : ℚ) / 4) ^ 2 + (1 : ℚ) / 2 := by ring
      linarith
  exact ⟨hQ3a, hQ3b, hQ0⟩

lemma poly_case4a {s0 r E : ℚ} (hs0_lo : (1 : ℚ) / 4 ≤ s0) (hs0_hi : s0 ≤ (1 : ℚ) / 3)
    (hr_lo : (1 : ℚ) / 2 ≤ r) (hr_hi : r ≤ 2 * s0)
    (hE_c4 : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * (1 - 2 * s0) * (1 - r)) :
    (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E) ∧
    (11 * (s0 + r) - (11 : ℚ) / 2 < E) ∧
    (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E) := by
  have h12s0 : 0 < 1 - 2 * s0 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hden_pos : 0 < (1 - 2 * s0) * (1 - r) := mul_pos h12s0 h1r
  have hE_c4' : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * ((1 - 2 * s0) * (1 - r)) := by linarith
  have hQ3a_Q0 : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 ≤
      12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 := by
    have hid : (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4) -
        (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1) = (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 := by ring
    have hnn : 0 ≤ (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  set x : ℚ := (s0 - (1 : ℚ) / 4) / ((1 : ℚ) / 12)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have hs0_eq : s0 = (1 : ℚ) / 4 + (1 : ℚ) / 12 * x := by dsimp [x]; ring
  have hQ3a : 12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E := by
    by_cases hzero : 2 * s0 - (1 : ℚ) / 2 = 0
    · have hs0_v : s0 = (1 : ℚ) / 4 := by linarith
      have hr_v : r = (1 : ℚ) / 2 := by linarith
      rw [hs0_v, hr_v] at hE_c4 ⊢
      norm_num at hE_c4 ⊢
      linarith
    · have hden_y : 0 < 2 * s0 - (1 : ℚ) / 2 := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
      set y : ℚ := (r - (1 : ℚ) / 2) / (2 * s0 - (1 : ℚ) / 2)
      have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hden_y)
      have hy1 : y ≤ 1 := (div_le_one hden_y).mpr (by linarith)
      have hy1' : 0 ≤ 1 - y := by linarith
      have hr_eq : r = (1 : ℚ) / 2 + y * (2 * s0 - (1 : ℚ) / 2) := by
        dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt hden_y)]; ring
      have hpoly : 0 ≤ 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) := by
        have hid : 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
            (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) =
            ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (5 : ℚ) / 4 * (x)^1 * (1 - x)^3 + (121 : ℚ) / 72 * (x)^2 * (1 - x)^2 + (41 : ℚ) / 36 * (x)^3 * (1 - x)^1 + (1 : ℚ) / 3 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^3 + ((9 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (27 : ℚ) / 8 * (x)^1 * (1 - x)^3 + (143 : ℚ) / 36 * (x)^2 * (1 - x)^2 + (265 : ℚ) / 108 * (x)^3 * (1 - x)^1 + (13 : ℚ) / 18 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^2 + ((9 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (3 : ℚ) * (x)^1 * (1 - x)^3 + (23 : ℚ) / 8 * (x)^2 * (1 - x)^2 + (40 : ℚ) / 27 * (x)^3 * (1 - x)^1 + (23 : ℚ) / 54 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^1 + ((3 : ℚ) / 8 * (x)^0 * (1 - x)^4 + (7 : ℚ) / 8 * (x)^1 * (1 - x)^3 + (7 : ℚ) / 12 * (x)^2 * (1 - x)^2 + (5 : ℚ) / 18 * (x)^3 * (1 - x)^1 + (1 : ℚ) / 9 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
        rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 3) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 0)
      exact lt_of_mul_lt_and_poly hden_pos hE_c4' (by linarith)
  have hQ3b : 11 * (s0 + r) - (11 : ℚ) / 2 < E := by
    have hcub : 0 ≤ 88 * s0 ^ 3 + 52 * s0 ^ 2 - 46 * s0 + 7 := by
      have hid : 88 * s0 ^ 3 + 52 * s0 ^ 2 - 46 * s0 + 7 = (1 : ℚ) / 8 * (x)^0 * (1 - x)^3 + (1 : ℚ) / 12 * (x)^1 * (1 - x)^2 + (11 : ℚ) / 18 * (x)^2 * (1 - x)^1 + (19 : ℚ) / 27 * (x)^3 * (1 - x)^0 := by
        rw [hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)
    have h922 : 0 < 9 - 22 * s0 := by linarith
    have hcomp : 8 * (9 - 22 * s0) * (2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2))) =
        (4 * (9 - 22 * s0) * r + (-44 * s0 ^ 2 + 84 * s0 - 27)) ^ 2 +
        (9 - 22 * s0) * (88 * s0 ^ 3 + 52 * s0 ^ 2 - 46 * s0 + 7) := by ring
    have hrhs : 0 ≤ 8 * (9 - 22 * s0) * (2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2))) := by
      rw [hcomp]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h922) hcub)
    have hpoly : 0 ≤ 2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2) := by
      have hpos : 0 < 16 * (9 - 22 * s0) := by linarith
      have hmul : 0 ≤ (16 * (9 - 22 * s0)) * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2)) := by linarith
      exact nonneg_of_mul_nonneg_right hmul hpos
    exact lt_of_mul_lt_and_poly hden_pos hE_c4' hpoly
  exact ⟨hQ3a, hQ3b, by linarith⟩

lemma poly_case4b {s0 r E : ℚ} (hs0_lo : (1 : ℚ) / 3 ≤ s0) (hs0_hi : s0 < (2 : ℚ) / 5)
    (hr_lo : (1 : ℚ) / 2 ≤ r) (hr_hi : r ≤ 1 - s0)
    (hE_c4 : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * (1 - 2 * s0) * (1 - r)) :
    (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E) ∧
    (11 * (s0 + r) - (11 : ℚ) / 2 < E) ∧
    (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 < E) := by
  have h12s0 : 0 < 1 - 2 * s0 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hden_pos : 0 < (1 - 2 * s0) * (1 - r) := mul_pos h12s0 h1r
  have hE_c4' : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * ((1 - 2 * s0) * (1 - r)) := by linarith
  have hQ3a_Q0 : 8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1 ≤
      12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 := by
    have hid : (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4) -
        (8 * (s0 + r) ^ 2 - 4 * (s0 + r) + 1) = (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 := by ring
    have hnn : 0 ≤ (8 * (s0 + r) - 5) * (2 * (s0 + r) - 1) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  set x : ℚ := (s0 - (1 : ℚ) / 3) / ((1 : ℚ) / 15)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have hs0_eq : s0 = (1 : ℚ) / 3 + (1 : ℚ) / 15 * x := by dsimp [x]; ring
  have hden_y : 0 < (1 : ℚ) / 2 - s0 := by linarith
  set y : ℚ := (r - (1 : ℚ) / 2) / ((1 : ℚ) / 2 - s0)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hden_y)
  have hy1 : y ≤ 1 := (div_le_one hden_y).mpr (by linarith)
  have hy1' : 0 ≤ 1 - y := by linarith
  have hr_eq : r = (1 : ℚ) / 2 + y * ((1 : ℚ) / 2 - s0) := by
    dsimp [y]; rw [div_mul_cancel₀ _ (ne_of_gt hden_y)]; ring
  have hQ3a : 12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4 < E := by
    have hpoly : 0 ≤ 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) := by
      have hid : 4 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (12 * (s0 + r) ^ 2 - (17 : ℚ) / 2 * (s0 + r) + (9 : ℚ) / 4)) =
          ((1 : ℚ) / 3 * (x)^0 * (1 - x)^4 + (67 : ℚ) / 45 * (x)^1 * (1 - x)^3 + (593 : ℚ) / 225 * (x)^2 * (1 - x)^2 + (269 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (84 : ℚ) / 125 * (x)^4 * (1 - x)^0) * (y)^0 * (1 - y)^3 + ((13 : ℚ) / 18 * (x)^0 * (1 - x)^4 + (482 : ℚ) / 135 * (x)^1 * (1 - x)^3 + (1543 : ℚ) / 225 * (x)^2 * (1 - x)^2 + (2222 : ℚ) / 375 * (x)^3 * (1 - x)^1 + (2397 : ℚ) / 1250 * (x)^4 * (1 - x)^0) * (y)^1 * (1 - y)^2 + ((23 : ℚ) / 54 * (x)^0 * (1 - x)^4 + (70 : ℚ) / 27 * (x)^1 * (1 - x)^3 + (17 : ℚ) / 3 * (x)^2 * (1 - x)^2 + (662 : ℚ) / 125 * (x)^3 * (1 - x)^1 + (449 : ℚ) / 250 * (x)^4 * (1 - x)^0) * (y)^2 * (1 - y)^1 + ((1 : ℚ) / 9 * (x)^0 * (1 - x)^4 + (31 : ℚ) / 45 * (x)^1 * (1 - x)^3 + (361 : ℚ) / 225 * (x)^2 * (1 - x)^2 + (119 : ℚ) / 75 * (x)^3 * (1 - x)^1 + (14 : ℚ) / 25 * (x)^4 * (1 - x)^0) * (y)^3 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 0 3) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 1 2)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 2 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 4) (bterm1_nn (by norm_num) hx0 hx1' 1 3)) (bterm1_nn (by norm_num) hx0 hx1' 2 2)) (bterm1_nn (by norm_num) hx0 hx1' 3 1)) (bterm1_nn (by norm_num) hx0 hx1' 4 0)) hy0 hy1' 3 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c4' (by linarith)
  have hQ3b : 11 * (s0 + r) - (11 : ℚ) / 2 < E := by
    have hpoly : 0 ≤ 2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
        (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2)) := by
      have hid : 2 * (2 * r * (1 - r) + r * (1 - 2 * s0) -
          (1 - 2 * s0) * (1 - r) * (11 * (s0 + r) - (11 : ℚ) / 2)) =
          ((1 : ℚ) / 9 * (x)^0 * (1 - x)^3 + (4 : ℚ) / 9 * (x)^1 * (1 - x)^2 + (49 : ℚ) / 75 * (x)^2 * (1 - x)^1 + (8 : ℚ) / 25 * (x)^3 * (1 - x)^0) * (y)^0 * (1 - y)^2 + ((7 : ℚ) / 54 * (x)^0 * (1 - x)^3 + (23 : ℚ) / 30 * (x)^1 * (1 - x)^2 + (63 : ℚ) / 50 * (x)^2 * (1 - x)^1 + (159 : ℚ) / 250 * (x)^3 * (1 - x)^0) * (y)^1 * (1 - y)^1 + ((1 : ℚ) / 9 * (x)^0 * (1 - x)^3 + (4 : ℚ) / 9 * (x)^1 * (1 - x)^2 + (49 : ℚ) / 75 * (x)^2 * (1 - x)^1 + (8 : ℚ) / 25 * (x)^3 * (1 - x)^0) * (y)^2 * (1 - y)^0 := by rw [hr_eq, hs0_eq]; ring
      rw [hid]; exact add_nonneg (add_nonneg (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)) hy0 hy1' 0 2) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)) hy0 hy1' 1 1)) (bterm1_nn (add_nonneg (add_nonneg (add_nonneg (bterm1_nn (by norm_num) hx0 hx1' 0 3) (bterm1_nn (by norm_num) hx0 hx1' 1 2)) (bterm1_nn (by norm_num) hx0 hx1' 2 1)) (bterm1_nn (by norm_num) hx0 hx1' 3 0)) hy0 hy1' 2 0)
    exact lt_of_mul_lt_and_poly hden_pos hE_c4' (by linarith)
  exact ⟨hQ3a, hQ3b, by linarith⟩

set_option maxHeartbeats 400000 in
/-- Core normalized algebraic engine for all three 3-colorable half-plus subset floors (`Q0`, `Q3a`, `Q3b`). -/
lemma three_color_subset_floors_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Finset V) (col : V → Fin 3) (hcol : ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → col u ≠ col v)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hW : Fintype.card V ≤ 2 * #W) :
    let n : ℚ := (Fintype.card V : ℚ)
    let M : ℚ := (#W : ℚ) / n
    let E : ℚ := 50 * ((H.induce (W : Set V)).edgeSet.ncard : ℚ) / n ^ 2
    (8 * M ^ 2 - 4 * M + 1 < E) ∧
    (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4 < E) ∧
    (11 * M - (11 : ℚ) / 2 < E) := by
  dsimp only
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let C : Fin 3 → Finset V := fun i => W.filter (fun v => col v = i)
  have hC_ind : ∀ i : Fin 3, ∀ x ∈ C i, ∀ y ∈ C i, ¬ H.Adj x y := by
    intro i x hx y hy hxy
    exact hcol x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hC_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hC_lt : ∀ i : Fin 3, 5 * #(C i) < 2 * n := by
    intro i
    have hind : H.IsIndepSet (C i : Set V) := fun x hx y hy _ hxy =>
      hC_ind i x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    have := hα (C i : Set V) hind
    rwa [Set.ncard_coe_finset] at this
  have hperm : ∃ i0 i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      #(C i2) ≤ #(C i1) ∧ #(C i1) ≤ #(C i0) ∧
      C i0 ∪ C i1 ∪ C i2 = W := by
    have hU : C 0 ∪ C 1 ∪ C 2 = W := by
      ext v; simp only [C, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv
        match h : col v with
        | ⟨0, _⟩ => left; left; exact ⟨hv, rfl⟩
        | ⟨1, _⟩ => left; right; exact ⟨hv, rfl⟩
        | ⟨2, _⟩ => right; exact ⟨hv, rfl⟩
    by_cases h01 : #(C 1) ≤ #(C 0)
    · by_cases h12 : #(C 2) ≤ #(C 1)
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, h01, hU⟩
      · by_cases h02 : #(C 2) ≤ #(C 0)
        · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega, h02, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, by omega, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
    · by_cases h02 : #(C 2) ≤ #(C 0)
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, by omega, by
          rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
      · by_cases h12 : #(C 2) ≤ #(C 1)
        · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega, h12, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega, by
            rw [← hU]; ext v; simp only [Finset.mem_union]; tauto⟩
  obtain ⟨i0, i1, i2, h01, h02, h12, hs21, hs10, hW_eq⟩ := hperm
  let A0 := C i0; let A1 := C i1; let A2 := C i2
  have hA21 : #A2 ≤ #A1 := hs21
  have hA10 : #A1 ≤ #A0 := hs10
  have hd01 : Disjoint A0 A1 := hC_disj i0 i1 h01
  have hd02 : Disjoint A0 A2 := hC_disj i0 i2 h02
  have hd12 : Disjoint A1 A2 := hC_disj i1 i2 h12
  have hd01_2 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hA0_ind : ∀ x ∈ A0, ∀ y ∈ A0, ¬ H.Adj x y := hC_ind i0
  have hA1_ind : ∀ x ∈ A1, ∀ y ∈ A1, ¬ H.Adj x y := hC_ind i1
  have hA2_ind : ∀ x ∈ A2, ∀ y ∈ A2, ¬ H.Adj x y := hC_ind i2
  have hcardW : #W = #A0 + #A1 + #A2 := by
    rw [← hW_eq, Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01]
  have hedgeW : (H.induce (W : Set V)).edgeSet.ncard =
      crossEdges H A0 A1 + crossEdges H A0 A2 + crossEdges H A1 A2 := by
    have h2 := two_mul_induce_edgeSet_ncard H W
    have hce : crossEdges H W W = 2 * (H.induce (W : Set V)).edgeSet.ncard := by
      dsimp [crossEdges]; exact h2.symm
    have hce_exp : crossEdges H W W =
        2 * (crossEdges H A0 A1 + crossEdges H A0 A2 + crossEdges H A1 A2) := by
      calc crossEdges H W W = crossEdges H (A0 ∪ A1 ∪ A2) (A0 ∪ A1 ∪ A2) := by rw [hW_eq]
        _ = crossEdges H (A0 ∪ A1) (A0 ∪ A1 ∪ A2) + crossEdges H A2 (A0 ∪ A1 ∪ A2) :=
            crossEdges_union_left H hd01_2
        _ = (crossEdges H A0 (A0 ∪ A1 ∪ A2) + crossEdges H A1 (A0 ∪ A1 ∪ A2)) +
            crossEdges H A2 (A0 ∪ A1 ∪ A2) := by rw [crossEdges_union_left H hd01]
        _ = 2 * (crossEdges H A0 A1 + crossEdges H A0 A2 + crossEdges H A1 A2) := by
            simp only [crossEdges_union_right H hd01_2, crossEdges_union_right H hd01,
              crossEdges_indep_self H hA0_ind, crossEdges_indep_self H hA1_ind,
              crossEdges_indep_self H hA2_ind, crossEdges_comm H A1 A0,
              crossEdges_comm H A2 A0, crossEdges_comm H A2 A1]
            ring
    omega
  set s0 : ℚ := (#A0 : ℚ) / (n : ℚ)
  set s1 : ℚ := (#A1 : ℚ) / (n : ℚ)
  set s2 : ℚ := (#A2 : ℚ) / (n : ℚ)
  set M : ℚ := (#W : ℚ) / (n : ℚ)
  set E01 : ℚ := 50 * (crossEdges H A0 A1 : ℚ) / (n : ℚ) ^ 2
  set E02 : ℚ := 50 * (crossEdges H A0 A2 : ℚ) / (n : ℚ) ^ 2
  set E12 : ℚ := 50 * (crossEdges H A1 A2 : ℚ) / (n : ℚ) ^ 2
  set E : ℚ := 50 * ((H.induce (W : Set V)).edgeSet.ncard : ℚ) / (n : ℚ) ^ 2
  have hM_eq : M = s0 + s1 + s2 := by
    dsimp only [M, s0, s1, s2]; rw [hcardW]; push_cast; ring
  have hE_eq : E = E01 + E02 + E12 := by
    dsimp only [E, E01, E02, E12]; rw [hedgeW]; push_cast; ring
  have hs0_nn : 0 ≤ s0 := by positivity
  have hs1_nn : 0 ≤ s1 := by positivity
  have hs2_nn : 0 ≤ s2 := by positivity
  have hs21_q : s2 ≤ s1 := by dsimp only [s2, s1]; gcongr
  have hs10_q : s1 ≤ s0 := by dsimp only [s1, s0]; gcongr
  have hs0_lt : s0 < (2 : ℚ) / 5 := by
    dsimp only [s0]; rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 5)]
    have : (5 : ℚ) * (#A0 : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hC_lt i0
    linarith
  have hM_ge : (1 : ℚ) / 2 ≤ M := by
    dsimp only [M]; rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
    have : (n : ℚ) ≤ 2 * (#W : ℚ) := by exact_mod_cast hW
    linarith
  have hM_le : M ≤ 1 := by
    dsimp only [M]; rw [div_le_one hn_pos]; exact_mod_cast Finset.card_le_univ W
  have hE01_nn : 0 ≤ E01 := by positivity
  have hE02_nn : 0 ≤ E02 := by positivity
  have hE12_nn : 0 ≤ E12 := by positivity
  have hpair_cut : ∀ (X Y : Finset V), Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) → (∀ x ∈ Y, ∀ y ∈ Y, ¬ H.Adj x y) →
      2 * #X < n → n ≤ 2 * (#X + #Y) →
      2 * ((#Y : ℚ) / (n : ℚ)) <
        (50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2) * (1 - 2 * ((#X : ℚ) / (n : ℚ))) := by
    intro X Y hd hX hY hXlt hXY
    have hc := indep_fractional_cut H hH Y X hd.symm hY hXlt (by omega)
    rw [crossEdges_indep_self H hX, crossEdges_comm H Y X] at hc
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hc
    have hdiv := div_lt_div_of_pos_right hc (by positivity : (0 : ℚ) < (n : ℚ) ^ 3)
    have hL : 2 * (#Y : ℚ) * (n : ℚ) ^ 2 / (n : ℚ) ^ 3 = 2 * ((#Y : ℚ) / (n : ℚ)) := by
      field_simp [ne_of_gt hn_pos]
    have hR : 50 * (crossEdges H X Y : ℚ) * ((n : ℚ) - 2 * (#X : ℚ)) / (n : ℚ) ^ 3 =
        (50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2) * (1 - 2 * ((#X : ℚ) / (n : ℚ))) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have htri_cut : ∀ (X Y Z : Finset V), Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) → (∀ x ∈ Y, ∀ y ∈ Y, ¬ H.Adj x y) →
      (∀ x ∈ Z, ∀ y ∈ Z, ¬ H.Adj x y) →
      2 * (#X + #Y) < n → n ≤ 2 * (#X + #Y + #Z) →
      (2 * ((#X : ℚ) / (n : ℚ) + (#Y : ℚ) / (n : ℚ) + (#Z : ℚ) / (n : ℚ)) - 1) *
        (50 * (crossEdges H X Z : ℚ) / (n : ℚ) ^ 2 + 50 * (crossEdges H Y Z : ℚ) / (n : ℚ) ^ 2) <
      2 * ((#Z : ℚ) / (n : ℚ)) *
        ((50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2 + 50 * (crossEdges H X Z : ℚ) / (n : ℚ) ^ 2 +
          50 * (crossEdges H Y Z : ℚ) / (n : ℚ) ^ 2) - 1) := by
    intro X Y Z hXY hXZ hYZ hX hY hZ hSlt hcov
    have hd_Z_XY : Disjoint Z (X ∪ Y) := Finset.disjoint_union_right.mpr ⟨hXZ.symm, hYZ.symm⟩
    have hc := indep_fractional_cut H hH Z (X ∪ Y) hd_Z_XY hZ
      (by rw [Finset.card_union_of_disjoint hXY]; exact hSlt)
      (by rw [Finset.card_union_of_disjoint hXY]; omega)
    rw [Finset.card_union_of_disjoint hXY, crossEdges_union_right H hXY,
      crossEdges_union_left H hXY, crossEdges_union_right H hXY, crossEdges_union_right H hXY,
      crossEdges_indep_self H hX, crossEdges_indep_self H hY,
      crossEdges_comm H Y X, crossEdges_comm H Z X, crossEdges_comm H Z Y] at hc
    have hdiv := div_lt_div_of_pos_right hc (by positivity : (0 : ℚ) < (n : ℚ) ^ 3)
    have hL : 2 * (#Z : ℚ) * (n : ℚ) ^ 2 / (n : ℚ) ^ 3 = 2 * ((#Z : ℚ) / (n : ℚ)) := by
      field_simp [ne_of_gt hn_pos]
    have hR : (50 * ((crossEdges H X Z + crossEdges H Y Z : ℕ) : ℚ) *
        ((n : ℚ) - 2 * ((#X + #Y : ℕ) : ℚ)) +
        50 * ((0 + crossEdges H X Y + (crossEdges H X Y + 0) : ℕ) : ℚ) * (#Z : ℚ)) / (n : ℚ) ^ 3 =
        (50 * (crossEdges H X Z : ℚ) / (n : ℚ) ^ 2 + 50 * (crossEdges H Y Z : ℚ) / (n : ℚ) ^ 2) *
          (1 - 2 * ((#X : ℚ) / (n : ℚ)) - 2 * ((#Y : ℚ) / (n : ℚ))) +
        2 * (50 * (crossEdges H X Y : ℚ) / (n : ℚ) ^ 2) * ((#Z : ℚ) / (n : ℚ)) := by
      push_cast; field_simp [ne_of_gt hn_pos]; ring
    rw [hL, hR] at hdiv
    linarith
  have hE_main :
      (12 * M ^ 2 - (17 : ℚ) / 2 * M + (9 : ℚ) / 4 < E) ∧
      (11 * M - (11 : ℚ) / 2 < E) ∧
      (8 * M ^ 2 - 4 * M + 1 < E) := by
    by_cases h01_lt : 2 * (#A0 + #A1) < n
    · have h02_lt : 2 * (#A0 + #A2) < n := by omega
      have h12_lt : 2 * (#A1 + #A2) < n := by omega
      have hc2 := htri_cut A0 A1 A2 hd01 hd02 hd12 hA0_ind hA1_ind hA2_ind h01_lt (by omega)
      have hc1 := htri_cut A0 A2 A1 hd02 hd01 hd12.symm hA0_ind hA2_ind hA1_ind h02_lt (by omega)
      have hc0 := htri_cut A1 A2 A0 hd12 hd01.symm hd02.symm hA1_ind hA2_ind hA0_ind h12_lt (by omega)
      rw [crossEdges_comm H A2 A1] at hc1
      rw [crossEdges_comm H A1 A0, crossEdges_comm H A2 A0] at hc0
      change (2 * (s0 + s1 + s2) - 1) * (E02 + E12) < 2 * s2 * (E01 + E02 + E12 - 1) at hc2
      change (2 * (s0 + s2 + s1) - 1) * (E01 + E12) < 2 * s1 * (E02 + E01 + E12 - 1) at hc1
      change (2 * (s1 + s2 + s0) - 1) * (E01 + E02) < 2 * s0 * (E12 + E01 + E02 - 1) at hc0
      have hsum : (2 * M - 1) * (2 * E) < 2 * M * (E - 1) := by
        have hL : (2 * M - 1) * (2 * E) =
            (2 * (s0 + s1 + s2) - 1) * (E02 + E12) +
            (2 * (s0 + s2 + s1) - 1) * (E01 + E12) +
            (2 * (s1 + s2 + s0) - 1) * (E01 + E02) := by rw [hM_eq, hE_eq]; ring
        have hR : 2 * M * (E - 1) =
            2 * s2 * (E01 + E02 + E12 - 1) +
            2 * s1 * (E02 + E01 + E12 - 1) +
            2 * s0 * (E12 + E01 + E02 - 1) := by rw [hM_eq, hE_eq]; ring
        linarith
      have hM_lt1 : M < 1 := by
        have : s0 + s1 < (1 : ℚ) / 2 := by
          dsimp only [s0, s1]; rw [← add_div, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 2)]
          have : 2 * ((#A0 : ℚ) + (#A1 : ℚ)) < (n : ℚ) := by exact_mod_cast h01_lt
          linarith
        linarith
      exact poly_case1 hM_ge hM_lt1 (by linarith)
    · push Not at h01_lt
      have hA0_lt2 : 2 * #A0 < n := by have := hC_lt i0; change 5 * #A0 < 2 * n at this; omega
      have hA1_lt2 : 2 * #A1 < n := by have := hC_lt i1; change 5 * #A1 < 2 * n at this; omega
      have he01_a := hpair_cut A0 A1 hd01 hA0_ind hA1_ind hA0_lt2 h01_lt
      have he01_b := hpair_cut A1 A0 hd01.symm hA1_ind hA0_ind hA1_lt2 (by omega)
      rw [crossEdges_comm H A1 A0] at he01_b
      change 2 * s1 < E01 * (1 - 2 * s0) at he01_a
      change 2 * s0 < E01 * (1 - 2 * s1) at he01_b
      by_cases h02_lt : 2 * (#A0 + #A2) < n
      · have h12_lt : 2 * (#A1 + #A2) < n := by omega
        have hc1 := htri_cut A0 A2 A1 hd02 hd01 hd12.symm hA0_ind hA2_ind hA1_ind h02_lt (by omega)
        have hc0 := htri_cut A1 A2 A0 hd12 hd01.symm hd02.symm hA1_ind hA2_ind hA0_ind h12_lt (by omega)
        rw [crossEdges_comm H A2 A1] at hc1
        rw [crossEdges_comm H A1 A0, crossEdges_comm H A2 A0] at hc0
        change (2 * (s0 + s2 + s1) - 1) * (E01 + E12) < 2 * s1 * (E02 + E01 + E12 - 1) at hc1
        change (2 * (s1 + s2 + s0) - 1) * (E01 + E02) < 2 * s0 * (E12 + E01 + E02 - 1) at hc0
        set u : ℚ := s0 + s1
        have hu_lo : (1 : ℚ) / 2 ≤ u := by
          dsimp only [u, s0, s1]; rw [← add_div, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
          have : (n : ℚ) ≤ 2 * ((#A0 : ℚ) + (#A1 : ℚ)) := by exact_mod_cast h01_lt
          linarith
        have hu_hi : u ≤ (4 : ℚ) / 5 := by linarith
        have hs2_hi : 2 * s2 ≤ 1 - u := by
          have : s0 + s2 < (1 : ℚ) / 2 := by
            dsimp only [s0, s2]; rw [← add_div, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 2)]
            have : 2 * ((#A0 : ℚ) + (#A2 : ℚ)) < (n : ℚ) := by exact_mod_cast h02_lt
            linarith
          linarith
        have hE01_u : u < E01 * (1 - u) := by linarith
        have hM_u : M = u + s2 := by linarith
        have hE_c2 : u * (1 + 2 * s2) < E * (1 - u) * (1 - 2 * s2) := by
          have h1 : 2 * u + (2 * M - 1) * E01 < E * (1 - 2 * s2) := by
            have hL : (2 * (s0 + s2 + s1) - 1) * (E01 + E12) +
                (2 * (s1 + s2 + s0) - 1) * (E01 + E02) = (2 * M - 1) * (E + E01) := by rw [hM_eq, hE_eq]; ring
            have hR : 2 * s1 * (E02 + E01 + E12 - 1) + 2 * s0 * (E12 + E01 + E02 - 1) =
                2 * u * (E - 1) := by rw [hE_eq]; dsimp only [u]; ring
            have hdiff : E * (1 - 2 * s2) - (2 * u + (2 * M - 1) * E01) =
                2 * u * (E - 1) - (2 * M - 1) * (E + E01) := by rw [hM_u]; ring
            linarith
          have h1u_pos : 0 < 1 - u := by linarith
          have h2M_nn : 0 ≤ 2 * M - 1 := by linarith
          have h2 : (1 - u) * (2 * u + (2 * M - 1) * E01) < (1 - u) * (E * (1 - 2 * s2)) :=
            mul_lt_mul_of_pos_left h1 h1u_pos
          have h3 : (2 * M - 1) * u ≤ (2 * M - 1) * (E01 * (1 - u)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hE01_u) h2M_nn
          have hid : u * (1 + 2 * s2) = (1 - u) * (2 * u) + (2 * M - 1) * u := by rw [hM_u]; ring
          have hL2 : (1 - u) * (2 * u + (2 * M - 1) * E01) =
              (1 - u) * (2 * u) + (2 * M - 1) * (E01 * (1 - u)) := by ring
          have hR2 : (1 - u) * (E * (1 - 2 * s2)) = E * (1 - u) * (1 - 2 * s2) := by ring
          linarith
        rw [hM_u]
        exact poly_case2 hu_lo hu_hi hs2_nn hs2_hi hE_c2
      · push Not at h02_lt
        have he02_a := hpair_cut A0 A2 hd02 hA0_ind hA2_ind hA0_lt2 h02_lt
        change 2 * s2 < E02 * (1 - 2 * s0) at he02_a
        set r : ℚ := s1 + s2
        have hE0102 : 2 * r < (E01 + E02) * (1 - 2 * s0) := by linarith
        have hM_r : M = s0 + r := by linarith
        have h12s0_pos : 0 < 1 - 2 * s0 := by linarith
        by_cases h12_lt : 2 * (#A1 + #A2) < n
        · have hc0 := htri_cut A1 A2 A0 hd12 hd01.symm hd02.symm hA1_ind hA2_ind hA0_ind h12_lt (by omega)
          rw [crossEdges_comm H A1 A0, crossEdges_comm H A2 A0] at hc0
          change (2 * (s1 + s2 + s0) - 1) * (E01 + E02) < 2 * s0 * (E12 + E01 + E02 - 1) at hc0
          have hs0_s2 : (1 : ℚ) / 2 ≤ s0 + s2 := by
            dsimp only [s0, s2]; rw [← add_div, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
            have : (n : ℚ) ≤ 2 * ((#A0 : ℚ) + (#A2 : ℚ)) := by exact_mod_cast h02_lt
            linarith
          have hs0_lo : (1 : ℚ) / 4 ≤ s0 := by linarith
          have hr_lo : 1 - 2 * s0 ≤ r := by linarith
          have hr_hi : r < (1 : ℚ) / 2 := by
            dsimp only [r, s1, s2]; rw [← add_div, div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℚ) < 2)]
            have : 2 * ((#A1 : ℚ) + (#A2 : ℚ)) < (n : ℚ) := by exact_mod_cast h12_lt
            linarith
          have hE_c3 : s0 * (1 - 2 * s0) + (2 * (s0 + r) - 1) * r < E * s0 * (1 - 2 * s0) := by
            have h1 : (2 * (s0 + r) - 1) * (E01 + E02) < 2 * s0 * (E - 1) := by
              have hL : (2 * (s1 + s2 + s0) - 1) * (E01 + E02) = (2 * (s0 + r) - 1) * (E01 + E02) := by
                dsimp only [r]; ring
              have hR : 2 * s0 * (E12 + E01 + E02 - 1) = 2 * s0 * (E - 1) := by rw [hE_eq]; ring
              linarith
            have h2M_nn : 0 ≤ 2 * (s0 + r) - 1 := by linarith
            have h2 : (1 - 2 * s0) * ((2 * (s0 + r) - 1) * (E01 + E02)) <
                (1 - 2 * s0) * (2 * s0 * (E - 1)) := mul_lt_mul_of_pos_left h1 h12s0_pos
            have h3 : (2 * (s0 + r) - 1) * (2 * r) ≤
                (2 * (s0 + r) - 1) * ((E01 + E02) * (1 - 2 * s0)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hE0102) h2M_nn
            have hL2 : (1 - 2 * s0) * ((2 * (s0 + r) - 1) * (E01 + E02)) =
                (2 * (s0 + r) - 1) * ((E01 + E02) * (1 - 2 * s0)) := by ring
            have hR2 : (1 - 2 * s0) * (2 * s0 * (E - 1)) =
                2 * (E * s0 * (1 - 2 * s0) - s0 * (1 - 2 * s0)) := by ring
            have hM2 : (2 * (s0 + r) - 1) * (2 * r) = 2 * ((2 * (s0 + r) - 1) * r) := by ring
            linarith
          have hE_pair : 2 * r < E * (1 - 2 * s0) := by
            have h3 : (E01 + E02) * (1 - 2 * s0) ≤ E * (1 - 2 * s0) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h12s0_pos)
            linarith
          rw [hM_r]
          exact poly_case3 hs0_lo hs0_lt hr_lo hr_hi hE_c3 hE_pair
        · push Not at h12_lt
          have hA2_lt2 : 2 * #A2 < n := by have := hC_lt i2; change 5 * #A2 < 2 * n at this; omega
          have he12_a := hpair_cut A1 A2 hd12 hA1_ind hA2_ind hA1_lt2 h12_lt
          have he12_b := hpair_cut A2 A1 hd12.symm hA2_ind hA1_ind hA2_lt2 (by omega)
          rw [crossEdges_comm H A2 A1] at he12_b
          change 2 * s2 < E12 * (1 - 2 * s1) at he12_a
          change 2 * s1 < E12 * (1 - 2 * s2) at he12_b
          have hE12_r : r < E12 * (1 - r) := by linarith
          have hr_lo : (1 : ℚ) / 2 ≤ r := by
            dsimp only [r, s1, s2]; rw [← add_div, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hn_pos]
            have : (n : ℚ) ≤ 2 * ((#A1 : ℚ) + (#A2 : ℚ)) := by exact_mod_cast h12_lt
            linarith
          have hr_le_2s0 : r ≤ 2 * s0 := by linarith
          have hr_le_1s0 : r ≤ 1 - s0 := by linarith
          have hs0_lo : (1 : ℚ) / 4 ≤ s0 := by linarith
          have h1r_pos : 0 < 1 - r := by linarith
          have hE_c4 : 2 * r * (1 - r) + r * (1 - 2 * s0) < E * (1 - 2 * s0) * (1 - r) := by
            have h1 : (1 - r) * (2 * r) < (1 - r) * ((E01 + E02) * (1 - 2 * s0)) :=
              mul_lt_mul_of_pos_left hE0102 h1r_pos
            have h2 : (1 - 2 * s0) * r < (1 - 2 * s0) * (E12 * (1 - r)) :=
              mul_lt_mul_of_pos_left hE12_r h12s0_pos
            have hR2 : (1 - r) * ((E01 + E02) * (1 - 2 * s0)) + (1 - 2 * s0) * (E12 * (1 - r)) =
                E * (1 - 2 * s0) * (1 - r) := by rw [hE_eq]; ring
            have hL2 : (1 - r) * (2 * r) + (1 - 2 * s0) * r =
                2 * r * (1 - r) + r * (1 - 2 * s0) := by ring
            linarith
          rw [hM_r]
          by_cases hs0_mid : s0 ≤ (1 : ℚ) / 3
          · exact poly_case4a hs0_lo hs0_mid hr_lo hr_le_2s0 hE_c4
          · push Not at hs0_mid
            exact poly_case4b (le_of_lt hs0_mid) hs0_lt hr_lo hr_le_1s0 hE_c4
  exact ⟨hE_main.2.2, hE_main.1, hE_main.2.1⟩


/-- Exact integer 3-colorable half-plus subset floors (`Q0`, `Q3a`, `Q3b`) for any `W : Set V`
    with `n ≤ 2 * |W|`. -/
lemma three_color_subset_floors {V : Type} [Fintype V] (H : SimpleGraph V)
    (W : Set V) (hW3 : (H.induce W).Colorable 3)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, H.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hW : Fintype.card V ≤ 2 * W.ncard) :
    let n : ℤ := (Fintype.card V : ℤ)
    let w : ℤ := (W.ncard : ℤ)
    let eW : ℤ := ((H.induce W).edgeSet.ncard : ℤ)
    (8 * w ^ 2 - 4 * w * n + n ^ 2 < 50 * eW) ∧
    (48 * w ^ 2 - 34 * w * n + 9 * n ^ 2 < 200 * eW) ∧
    (22 * w * n - 11 * n ^ 2 < 100 * eW) := by
  classical
  let Wf : Finset V := W.toFinset
  have hWf_coe : (Wf : Set V) = W := Set.coe_toFinset W
  have hWf_card : #Wf = W.ncard := by rw [← Set.ncard_coe_finset, hWf_coe]
  obtain ⟨cW⟩ := hW3
  let col : V → Fin 3 := fun v => if hv : v ∈ W then cW ⟨v, hv⟩ else 0
  have hcol : ∀ u ∈ Wf, ∀ v ∈ Wf, H.Adj u v → col u ≠ col v := by
    intro u hu v hv huv
    have huW : u ∈ W := Set.mem_toFinset.mp hu
    have hvW : v ∈ W := Set.mem_toFinset.mp hv
    dsimp only [col]; simp only [huW, hvW, ↓reduceDIte]
    exact cW.valid (show (H.induce W).Adj ⟨u, huW⟩ ⟨v, hvW⟩ from huv)
  obtain ⟨h0, h3a, h3b⟩ := three_color_subset_floors_aux H Wf col hcol hn hH hα (by omega)
  rw [hWf_coe, hWf_card] at h0 h3a h3b
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by positivity
  have hq0 : 8 * (W.ncard : ℚ) ^ 2 - 4 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 <
      50 * ((H.induce W).edgeSet.ncard : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right h0 hn2_pos
    have hL : (8 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) ^ 2 -
        4 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) + 1) * (Fintype.card V : ℚ) ^ 2 =
        8 * (W.ncard : ℚ) ^ 2 - 4 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 := by
      field_simp [ne_of_gt hn_pos]
    have hR : 50 * ((H.induce W).edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 * (Fintype.card V : ℚ) ^ 2 =
        50 * ((H.induce W).edgeSet.ncard : ℚ) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hq3a : 48 * (W.ncard : ℚ) ^ 2 - 34 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + 9 * (Fintype.card V : ℚ) ^ 2 <
      200 * ((H.induce W).edgeSet.ncard : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right h3a (by positivity : (0 : ℚ) < 4 * (Fintype.card V : ℚ) ^ 2)
    have hL : (12 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) ^ 2 -
        (17 : ℚ) / 2 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) + (9 : ℚ) / 4) * (4 * (Fintype.card V : ℚ) ^ 2) =
        48 * (W.ncard : ℚ) ^ 2 - 34 * (W.ncard : ℚ) * (Fintype.card V : ℚ) + 9 * (Fintype.card V : ℚ) ^ 2 := by
      field_simp [ne_of_gt hn_pos]; ring
    have hR : 50 * ((H.induce W).edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 * (4 * (Fintype.card V : ℚ) ^ 2) =
        200 * ((H.induce W).edgeSet.ncard : ℚ) := by
      field_simp [ne_of_gt hn_pos]; ring
    linarith
  have hq3b : 22 * (W.ncard : ℚ) * (Fintype.card V : ℚ) - 11 * (Fintype.card V : ℚ) ^ 2 <
      100 * ((H.induce W).edgeSet.ncard : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right h3b (by positivity : (0 : ℚ) < 2 * (Fintype.card V : ℚ) ^ 2)
    have hL : (11 * ((W.ncard : ℚ) / (Fintype.card V : ℚ)) - (11 : ℚ) / 2) * (2 * (Fintype.card V : ℚ) ^ 2) =
        22 * (W.ncard : ℚ) * (Fintype.card V : ℚ) - 11 * (Fintype.card V : ℚ) ^ 2 := by
      field_simp [ne_of_gt hn_pos]; ring
    have hR : 50 * ((H.induce W).edgeSet.ncard : ℚ) / (Fintype.card V : ℚ) ^ 2 * (2 * (Fintype.card V : ℚ) ^ 2) =
        100 * ((H.induce W).edgeSet.ncard : ℚ) := by
      field_simp [ne_of_gt hn_pos]; ring
    linarith
  exact ⟨by exact_mod_cast hq0, by exact_mod_cast hq3a, by exact_mod_cast hq3b⟩


/- ## Section 3: Unconditional 4-colorable density floor `11196·n^2 < 100000·e` and sorted 4-coloring -/

/-- Public `Set V` form of `four_color_subset_Q0` (with no private helpers in its signature). -/
lemma four_color_subset_Q0_set {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (h4 : G.Colorable 4) (W : Set V) (hW : Fintype.card V ≤ 2 * W.ncard) :
    8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
      50 * ((G.induce W).edgeSet.ncard : ℤ) := by
  classical
  let Wf : Finset V := W.toFinset
  have hWf_coe : (Wf : Set V) = W := Set.coe_toFinset W
  have hWf_c : #Wf = W.ncard := by rw [← Set.ncard_coe_finset, hWf_coe]
  have h := four_color_subset_Q0 G hn hH h4 Wf (by omega)
  rw [crossEdges_self_eq_two_mul_induce, hWf_coe, hWf_c] at h
  push_cast at h; linarith

set_option maxHeartbeats 1000000 in
lemma sorted_four_coloring_H3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (h4 : G.Colorable 4) (hnot3 : ¬ G.Colorable 3) :
    11196 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard ∧
    ∃ c : G.Coloring (Fin 4),
      let C : Fin 4 → Set V := fun i => {v : V | c v = i}
      let n := Fintype.card V
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 3).ncard ∧ n ≤ 2 * ((C 0).ncard + (C 1).ncard) ∧
      (∀ i : Fin 4, 5 * (C i).ncard < 2 * n) ∧
      ((2 * ((C 1).ncard + (C 2).ncard) ≤ n ∧ 29 * n ^ 2 < 250 * G.edgeSet.ncard ∧
        n ^ 3 * (n - (C 0).ncard) < 50 * (C 0).ncard * (n - 2 * (C 0).ncard) * G.edgeSet.ncard) ∨
        (n < 2 * ((C 1).ncard + (C 2).ncard) ∧
         3 * n ^ 3 * (n - (C 3).ncard) <
           25 * (n - 2 * (C 3).ncard) * (n + 2 * (C 3).ncard) * G.edgeSet.ncard)) := by
  obtain ⟨c0⟩ := h4
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let sz0 : Fin 4 → ℕ := fun i => #((Finset.univ : Finset V).filter (fun v => c0 v = i))
  let ord : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => OrderDual.toDual (sz0 i))
  let c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun v => ord.symm (c0 v))
    (fun {u v} huv h => c0.valid huv (ord.symm.injective h))
  let Cf : Fin 4 → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC_card : ∀ i : Fin 4, #(Cf i) = sz0 (ord i) := by
    intro i; dsimp [Cf, sz0]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ord.symm (c0 v) = i ↔ c0 v = ord i
    exact Equiv.symm_apply_eq ord
  have hmono : ∀ i j : Fin 4, i ≤ j → #(Cf j) ≤ #(Cf i) := fun i j hij => by
    rw [hC_card i, hC_card j]
    exact Tuple.monotone_sort (fun t : Fin 4 => OrderDual.toDual (sz0 t)) hij
  have hC3_pos : 0 < #(Cf 3) := by
    by_contra h0; push Not at h0
    apply hnot3
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val, ?_⟩) ?_⟩
    · have hne3 : c v ≠ 3 := fun hv3 => by
        have hmem : v ∈ Cf 3 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩
        have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      have := (c v).isLt; omega
    · intro u v huv heq; exact c.valid huv (Fin.ext (Fin.mk.inj heq))
  have hC_set : ∀ i : Fin 4, {v : V | c v = i} = (Cf i : Set V) := by
    intro i; ext v; simp [Cf]
  have hC_ncard : ∀ i : Fin 4, ({v : V | c v = i} : Set V).ncard = #(Cf i) := by
    intro i; rw [hC_set i, Set.ncard_coe_finset]
  have hC_5lt : ∀ i : Fin 4, 5 * #(Cf i) < 2 * n := by
    intro i
    have hind : G.IsIndepSet (Cf i : Set V) := fun u hu v hv _ huv =>
      c.valid huv ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm)
    have h := hα (Cf i : Set V) hind
    rwa [Set.ncard_coe_finset] at h
  have hC_lt_half : ∀ i : Fin 4, 2 * #(Cf i) < n := fun i => by have := hC_5lt i; omega
  let a : Fin 4 → ℚ := fun i => (#(Cf i) : ℚ) / (n : ℚ)
  have ha_mono : a 3 ≤ a 2 ∧ a 2 ≤ a 1 ∧ a 1 ≤ a 0 := ⟨
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 2 3 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 1 2 (by decide)) hn_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hmono 0 1 (by decide)) hn_pos.le⟩
  have ha3_pos : 0 < a 3 := div_pos (by exact_mod_cast hC3_pos) hn_pos
  have ha2_pos : 0 < a 2 := lt_of_lt_of_le ha3_pos ha_mono.1
  have ha1_pos : 0 < a 1 := lt_of_lt_of_le ha2_pos ha_mono.2.1
  have ha0_pos : 0 < a 0 := lt_of_lt_of_le ha1_pos ha_mono.2.2
  have ha_lt_half : ∀ i : Fin 4, a i < 1 / 2 := fun i => by
    dsimp [a]; rw [div_lt_iff₀ hn_pos]
    have : (2 * #(Cf i) : ℚ) < (n : ℚ) := by exact_mod_cast hC_lt_half i
    linarith
  have hcard : #(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) = n := by
    have h := col_sum_weight (fun v => c v) (fun _ => (1 : ℚ))
    simp only [Fin.sum_univ_four, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have : ((#(Cf 0) + #(Cf 1) + #(Cf 2) + #(Cf 3) : ℕ) : ℚ) = (n : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have h01_ge : n ≤ 2 * (#(Cf 0) + #(Cf 1)) := by
    have h02 := hmono 0 2 (by decide); have h13 := hmono 1 3 (by decide); omega
  have hsum_a : a 0 + a 1 + a 2 + a 3 = 1 := by
    dsimp [a]; field_simp [hn_pos.ne']
    have : (#(Cf 0) : ℚ) + (#(Cf 1) : ℚ) + (#(Cf 2) : ℚ) + (#(Cf 3) : ℚ) = (n : ℚ) := by exact_mod_cast hcard
    linarith
  let E : Fin 4 → Fin 4 → ℚ := fun i j => (crossEdges G (Cf i) (Cf j) : ℚ)
  have hE_symm : ∀ i j : Fin 4, E i j = E j i := fun i j => by
    dsimp [E]; exact_mod_cast crossEdges_comm G (Cf i) (Cf j)
  have hE_diag : ∀ i : Fin 4, E i i = 0 := fun i => by
    dsimp [E]
    have : crossEdges G (Cf i) (Cf i) = 0 := crossEdges_indep_self G (fun u hu v hv huv =>
      c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    exact_mod_cast this
  have htotE : E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3 = (G.edgeSet.ncard : ℚ) := by
    have hq := col_quad_sum G c (fun _ => (1 : ℚ))
    simp only [one_mul, Fin.sum_univ_four] at hq
    have hL : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
      have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * G.edgeSet.ncard := by
        rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
      exact_mod_cast hnat
    rw [hL] at hq
    change 2 * (G.edgeSet.ncard : ℚ) =
      (E 0 0 + E 0 1 + E 0 2 + E 0 3) + (E 1 0 + E 1 1 + E 1 2 + E 1 3) +
      (E 2 0 + E 2 1 + E 2 2 + E 2 3) + (E 3 0 + E 3 1 + E 3 2 + E 3 3) at hq
    rw [hE_diag 0, hE_diag 1, hE_diag 2, hE_diag 3,
      hE_symm 1 0, hE_symm 2 0, hE_symm 2 1, hE_symm 3 0, hE_symm 3 1, hE_symm 3 2] at hq
    linarith
  have hdiv_step : ∀ {p q r : ℚ}, 0 < q → (n : ℚ) ^ 2 * p < 50 * q * r → (n : ℚ) ^ 2 * (p / q) < 50 * r := by
    intro p q r hq hlt
    have h1 : (n : ℚ) ^ 2 * p / q < 50 * r := (div_lt_iff₀ hq).mpr (by linarith)
    linarith [mul_div_assoc ((n : ℚ) ^ 2) p q]
  by_cases h4B : 2 * (#(Cf 1) + #(Cf 2)) ≤ n
  · have ha12_le : a 1 + a 2 ≤ 1 / 2 := by
      dsimp [a]; rw [← add_div, div_le_iff₀ hn_pos]
      have : (2 * (#(Cf 1) + #(Cf 2)) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h4B
      linarith
    have h03 : 1 / 2 ≤ a 0 + a 3 := by linarith
    have h02 : 1 / 2 ≤ a 0 + a 2 := by linarith [ha_mono.1]
    have h01 : 1 / 2 ≤ a 0 + a 1 := by linarith [ha_mono.2.1]
    have hp01 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos h01
    have hp02 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos h02
    have hp03 := col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (ha_lt_half 0) ha3_pos h03
    have h123 : 1 / 2 ≤ a 1 + a 2 + a 3 := by linarith [ha_lt_half 0]
    have ht3 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (by decide) (by decide) ha3_pos ha12_le h123
    have ht2 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos (by linarith [ha_mono.1]) (by linarith)
    have ht1 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos (by linarith [ha_mono.1, ha_mono.2.1]) (by linarith)
    change (n : ℚ) ^ 2 * a 1 < 50 * (1 / 2 - a 0) * E 0 1 at hp01
    change (n : ℚ) ^ 2 * a 2 < 50 * (1 / 2 - a 0) * E 0 2 at hp02
    change (n : ℚ) ^ 2 * a 3 < 50 * (1 / 2 - a 0) * E 0 3 at hp03
    change (n : ℚ) ^ 2 * a 3 < 50 * (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) at ht3
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht2
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht1
    rw [hE_symm 3 2] at ht2; rw [hE_symm 2 1, hE_symm 3 1] at ht1
    have hx0 : 0 < 1 / 2 - a 0 := by linarith [ha_lt_half 0]
    have hsum0 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * (1 / 2 - a 0) * (E 0 1 + E 0 2 + E 0 3) := by
      have h123' : a 1 + a 2 + a 3 = 1 - a 0 := by linarith
      nlinarith only [hp01, hp02, hp03, h123']
    have hsum1 : (n : ℚ) ^ 2 * (1 - a 0) < 50 * a 0 * (E 1 2 + E 1 3 + E 2 3) := by
      have ha1_eq : a 1 = 1 - a 0 - a 2 - a 3 := by linarith
      have hL : (n : ℚ) ^ 2 * a 3 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 1 = (n : ℚ) ^ 2 * (1 - a 0) := by rw [ha1_eq]; ring
      have hR : (a 3 * E 1 2 + (1 / 2 - a 1 - a 2) * (E 1 3 + E 2 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          a 0 * (E 1 2 + E 1 3 + E 2 3) := by rw [ha1_eq]; ring
      linarith
    have hdiv0 := hdiv_step hx0 hsum0
    have hdiv1 := hdiv_step ha0_pos hsum1
    have hsum_all : (n : ℚ) ^ 2 * ((1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0) < 50 * (G.edgeSet.ncard : ℚ) := by
      rw [← htotE]; linarith
    have hcoeff : (29 / 5 : ℚ) ≤ (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 := by
      have hden : 0 < 2 * a 0 * (1 / 2 - a 0) := mul_pos (mul_pos two_pos ha0_pos) hx0
      have hid : (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 = (1 - a 0) / (2 * a 0 * (1 / 2 - a 0)) := by
        have h1 : (1 - a 0) / (1 / 2 - a 0) * (1 / 2 - a 0) = 1 - a 0 := div_mul_cancel₀ _ hx0.ne'
        have h2 : (1 - a 0) / a 0 * a 0 = 1 - a 0 := div_mul_cancel₀ _ ha0_pos.ne'
        rw [eq_div_iff hden.ne']
        linear_combination 2 * a 0 * h1 + 2 * (1 / 2 - a 0) * h2
      rw [hid, le_div_iff₀ hden]
      nlinarith only [sq_nonneg (58 * a 0 - 17)]
    have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
    have he29q : 29 * (n : ℚ) ^ 2 < 250 * (G.edgeSet.ncard : ℚ) := by
      nlinarith only [hsum_all, hcoeff, hn2]
    have he29 : 29 * n ^ 2 < 250 * G.edgeSet.ncard := by exact_mod_cast he29q
    have h4B_exact : n ^ 3 * (n - #(Cf 0)) < 50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard := by
      have hden : 0 < 2 * a 0 * (1 / 2 - a 0) := mul_pos (mul_pos two_pos ha0_pos) hx0
      have hid : (1 - a 0) / (1 / 2 - a 0) + (1 - a 0) / a 0 = (1 - a 0) / (2 * a 0 * (1 / 2 - a 0)) := by
        have h1 : (1 - a 0) / (1 / 2 - a 0) * (1 / 2 - a 0) = 1 - a 0 := div_mul_cancel₀ _ hx0.ne'
        have h2 : (1 - a 0) / a 0 * a 0 = 1 - a 0 := div_mul_cancel₀ _ ha0_pos.ne'
        rw [eq_div_iff hden.ne']
        linear_combination 2 * a 0 * h1 + 2 * (1 / 2 - a 0) * h2
      rw [hid] at hsum_all
      have hmul := mul_lt_mul_of_pos_right hsum_all hden
      have hL : (n : ℚ) ^ 2 * ((1 - a 0) / (2 * a 0 * (1 / 2 - a 0))) * (2 * a 0 * (1 / 2 - a 0)) =
          (n : ℚ) ^ 2 * (1 - a 0) := by
        have := div_mul_cancel₀ (1 - a 0) hden.ne'
        linear_combination (n : ℚ) ^ 2 * this
      rw [hL] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul hn2
      have ha0n : a 0 * (n : ℚ) = (#(Cf 0) : ℚ) :=
        div_mul_cancel₀ _ hn_pos.ne'
      have hL2 : (n : ℚ) ^ 2 * (1 - a 0) * (n : ℚ) ^ 2 = (n : ℚ) ^ 3 * ((n : ℚ) - (#(Cf 0) : ℚ)) := by
        linear_combination -((n : ℚ) ^ 3) * ha0n
      have hR2 : 50 * (G.edgeSet.ncard : ℚ) * (2 * a 0 * (1 / 2 - a 0)) * (n : ℚ) ^ 2 =
          50 * (#(Cf 0) : ℚ) * ((n : ℚ) - 2 * (#(Cf 0) : ℚ)) * (G.edgeSet.ncard : ℚ) := by
        linear_combination (50 * (G.edgeSet.ncard : ℚ) * ((n : ℚ) - 2 * (a 0 * (n : ℚ) + (#(Cf 0) : ℚ)))) * ha0n
      rw [hL2, hR2] at hmul2
      have hle1 : #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
      have hle2 : 2 * #(Cf 0) ≤ n := by have := hC_lt_half 0; omega
      have hcast : ((n ^ 3 * (n - #(Cf 0)) : ℕ) : ℚ) <
          ((50 * #(Cf 0) * (n - 2 * #(Cf 0)) * G.edgeSet.ncard : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; exact hmul2
      exact_mod_cast hcast
    refine ⟨by change 11196 * n ^ 2 < 100000 * G.edgeSet.ncard; omega, c, ?_⟩
    dsimp only
    simp_rw [hC_ncard]
    exact ⟨hmono 2 3 (by decide), hmono 1 2 (by decide), hmono 0 1 (by decide),
      hC3_pos, h01_ge, hC_5lt, Or.inl ⟨h4B, he29, h4B_exact⟩⟩
  · push Not at h4B
    have h4A_strict : 1 / 2 < a 1 + a 2 := by
      dsimp [a]; rw [← add_div, lt_div_iff₀ hn_pos]
      have : (n : ℚ) < 2 * ((#(Cf 1) : ℚ) + (#(Cf 2) : ℚ)) := by exact_mod_cast h4B
      linarith
    have h03 : a 0 + a 3 ≤ 1 / 2 := by linarith
    have h13 : a 1 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.2]
    have h23 : a 2 + a 3 ≤ 1 / 2 := by linarith [ha_mono.2.1]
    have ht01 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h03 (by linarith [ha_lt_half 2])
    have ht02 := col_triple_cut G hH c hn_pos (show (0 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h03 (by linarith [ha_lt_half 1])
    have ht10 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h13 (by linarith [ha_lt_half 2])
    have ht12 := col_triple_cut G hH c hn_pos (show (1 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha2_pos h13 (by linarith [ha_lt_half 0])
    have ht20 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha0_pos h23 (by linarith [ha_lt_half 1])
    have ht21 := col_triple_cut G hH c hn_pos (show (2 : Fin 4) ≠ 3 by decide) (by decide) (by decide) ha1_pos h23 (by linarith [ha_lt_half 0])
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 3 1)) at ht01
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 3 2)) at ht02
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 0 + E 3 0)) at ht10
    change (n : ℚ) ^ 2 * a 2 < 50 * (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 3 2)) at ht12
    change (n : ℚ) ^ 2 * a 0 < 50 * (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 0 + E 3 0)) at ht20
    change (n : ℚ) ^ 2 * a 1 < 50 * (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 2 1 + E 3 1)) at ht21
    rw [hE_symm 3 1] at ht01; rw [hE_symm 3 2] at ht02
    rw [hE_symm 1 0, hE_symm 3 0] at ht10; rw [hE_symm 3 2] at ht12
    rw [hE_symm 2 0, hE_symm 3 0] at ht20; rw [hE_symm 2 1, hE_symm 3 1] at ht21
    let x0 : ℚ := 1 / 2 - a 0
    let x1 : ℚ := 1 / 2 - a 1
    let x2 : ℚ := 1 / 2 - a 2
    have hx0 : 0 < x0 := by dsimp [x0]; linarith [ha_lt_half 0]
    have hx1 : 0 < x1 := by dsimp [x1]; linarith [ha_lt_half 1]
    have hx2 : 0 < x2 := by dsimp [x2]; linarith [ha_lt_half 2]
    have hp01_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 1 by decide) (ha_lt_half 0) ha1_pos (by linarith [ha_mono.1, ha_mono.2.2]))
    have hp01_2 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 0 by decide) (ha_lt_half 1) ha0_pos (by linarith [ha_mono.1, ha_mono.2.2]))
    have hp02_1 := hdiv_step hx0 (col_pair_cut G hH c hn_pos (show (0 : Fin 4) ≠ 2 by decide) (ha_lt_half 0) ha2_pos (by linarith [ha_mono.2.1]))
    have hp02_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 0 by decide) (ha_lt_half 2) ha0_pos (by linarith [ha_mono.2.1]))
    have hp12_1 := hdiv_step hx1 (col_pair_cut G hH c hn_pos (show (1 : Fin 4) ≠ 2 by decide) (ha_lt_half 1) ha2_pos h4A_strict.le)
    have hp12_2 := hdiv_step hx2 (col_pair_cut G hH c hn_pos (show (2 : Fin 4) ≠ 1 by decide) (ha_lt_half 2) ha1_pos (by linarith))
    change (n : ℚ) ^ 2 * (a 1 / x0) < 50 * E 0 1 at hp01_1
    change (n : ℚ) ^ 2 * (a 0 / x1) < 50 * E 1 0 at hp01_2
    change (n : ℚ) ^ 2 * (a 2 / x0) < 50 * E 0 2 at hp02_1
    change (n : ℚ) ^ 2 * (a 0 / x2) < 50 * E 2 0 at hp02_2
    change (n : ℚ) ^ 2 * (a 2 / x1) < 50 * E 1 2 at hp12_1
    change (n : ℚ) ^ 2 * (a 1 / x2) < 50 * E 2 1 at hp12_2
    rw [hE_symm 1 0] at hp01_2; rw [hE_symm 2 0] at hp02_2; rw [hE_symm 2 1] at hp12_2
    have ha0_eq : a 0 = 1 - a 1 - a 2 - a 3 := by linarith
    have htri_sum : (n : ℚ) ^ 2 * (2 * (a 0 + a 1 + a 2)) <
        50 * ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) := by
      have hL : (n : ℚ) ^ 2 * a 1 + (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 +
          (n : ℚ) ^ 2 * a 2 + (n : ℚ) ^ 2 * a 0 + (n : ℚ) ^ 2 * a 1 =
          (n : ℚ) ^ 2 * (2 * (a 0 + a 1 + a 2)) := by ring
      have hR : (a 1 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 1 + E 1 3)) +
          (a 2 * E 0 3 + (1 / 2 - a 0 - a 3) * (E 0 2 + E 2 3)) +
          (a 0 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 0 1 + E 0 3)) +
          (a 2 * E 1 3 + (1 / 2 - a 1 - a 3) * (E 1 2 + E 2 3)) +
          (a 0 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 0 2 + E 0 3)) +
          (a 1 * E 2 3 + (1 / 2 - a 2 - a 3) * (E 1 2 + E 1 3)) =
          (1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2 := by rw [ha0_eq]; ring
      linarith
    have hp01 : (n : ℚ) ^ 2 * ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2) < 50 * ((a 0 + a 1) * E 0 1) := by
      have hp : 0 < a 0 + a 1 := by linarith
      nlinarith only [hp01_1, hp01_2, hp]
    have hp02 : (n : ℚ) ^ 2 * ((a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2) < 50 * ((a 0 + a 2) * E 0 2) := by
      have hp : 0 < a 0 + a 2 := by linarith
      nlinarith only [hp02_1, hp02_2, hp]
    have hp12 : (n : ℚ) ^ 2 * ((a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2) < 50 * ((a 1 + a 2) * E 1 2) := by
      have hp : 0 < a 1 + a 2 := by linarith
      nlinarith only [hp12_1, hp12_2, hp]
    let s : ℚ := a 0 + a 1 + a 2
    have hs_eq : s = 1 - a 3 := by dsimp [s]; linarith
    have hcomb : (n : ℚ) ^ 2 * (2 * s +
        ((a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
         (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
         (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2)) <
        50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
      have hR : ((1 - 2 * a 3) * (E 0 3 + E 1 3 + E 2 3) +
          (a 2 - a 3) * E 0 1 + (a 1 - a 3) * E 0 2 + (a 0 - a 3) * E 1 2) +
          (a 0 + a 1) * E 0 1 + (a 0 + a 2) * E 0 2 + (a 1 + a 2) * E 1 2 =
          (1 - 2 * a 3) * (E 0 1 + E 0 2 + E 0 3 + E 1 2 + E 1 3 + E 2 3) := by rw [ha0_eq]; ring
      rw [← htotE, mul_assoc (50 : ℚ), ← hR]
      dsimp only [s]
      linarith only [htri_sum, hp01, hp02, hp12]
    have hN0 : (s ^ 2 - a 0 ^ 2) / 4 ≤ ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 1 - a 2)]
    have hN1 : (s ^ 2 - a 1 ^ 2) / 4 ≤ ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 2)]
    have hN2 : (s ^ 2 - a 2 ^ 2) / 4 ≤ ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 := by
      dsimp [s]; nlinarith only [sq_nonneg (a 0 - a 1)]
    have hSp_ge : ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 ≤
        (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
        (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
        (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
      have h0 := div_le_div_of_nonneg_right hN0 hx0.le
      have h1 := div_le_div_of_nonneg_right hN1 hx1.le
      have h2 := div_le_div_of_nonneg_right hN2 hx2.le
      have hid : ((a 0 + a 1) * a 1 + (a 0 + a 2) * a 2) / 2 / x0 +
          ((a 0 + a 1) * a 0 + (a 1 + a 2) * a 2) / 2 / x1 +
          ((a 0 + a 2) * a 0 + (a 1 + a 2) * a 1) / 2 / x2 =
          (a 0 + a 1) * (a 1 / x0 + a 0 / x1) / 2 +
          (a 0 + a 2) * (a 2 / x0 + a 0 / x2) / 2 +
          (a 1 + a 2) * (a 2 / x1 + a 1 / x2) / 2 := by
        field_simp [hx0.ne', hx1.ne', hx2.ne']; ring
      have hdiv4 : ∀ u v : ℚ, u / 4 / v = (u / v) / 4 := fun _ _ => by ring
      rw [hdiv4] at h0 h1 h2; linarith
    have hdecomp : ∀ t x : ℚ, x = 1 / 2 - t → 0 < x → (s ^ 2 - t ^ 2) / x = (t + 1 / 2) + (s ^ 2 - 1 / 4) / x := by
      intro t x hxt hx; rw [div_eq_iff hx.ne', add_mul, div_mul_cancel₀ _ hx.ne', hxt]; ring
    have hSp_eq : 2 * s + ((s ^ 2 - a 0 ^ 2) / x0 + (s ^ 2 - a 1 ^ 2) / x1 + (s ^ 2 - a 2 ^ 2) / x2) / 4 =
        (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
      rw [hdecomp (a 0) x0 rfl hx0, hdecomp (a 1) x1 rfl hx1, hdecomp (a 2) x2 rfl hx2, hs_eq]
      have h0eq : a 0 = 1 - a 3 - a 1 - a 2 := by linarith
      rw [h0eq]; simp only [div_eq_mul_inv]; ring
    have hinv_lt : (n : ℚ) ^ 2 * ((9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 *
        (1 / x0 + 1 / x1 + 1 / x2)) < 50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
      have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      rw [← hSp_eq]; nlinarith only [hcomb, hSp_ge, hn2]
    have hxs : x0 + x1 + x2 = 1 / 2 + a 3 := by dsimp [x0, x1, x2]; linarith
    have hxsum_pos : 0 < 1 / 2 + a 3 := by linarith
    have hs2_nn : 0 ≤ (1 - a 3) ^ 2 - 1 / 4 := by nlinarith only [ha_lt_half 3]
    have htitu := titu_three' hx0 hx1 hx2
    rw [hxs] at htitu
    have hmain_lt : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) <
        50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) := by
      have hstep1 : 3 * (1 - a 3) / (1 / 2 + a 3) =
          (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (9 / (1 / 2 + a 3)) := by
        have h1 : (9 / (1 / 2 + a 3) : ℚ) * (1 / 2 + a 3) = 9 := div_mul_cancel₀ 9 hxsum_pos.ne'
        rw [div_eq_iff hxsum_pos.ne']
        linear_combination -(((1 - a 3) ^ 2 - 1 / 4) / 4) * h1
      have h1 : 3 * (1 - a 3) / (1 / 2 + a 3) ≤
          (9 * (1 - a 3) + 3 / 2) / 4 + ((1 - a 3) ^ 2 - 1 / 4) / 4 * (1 / x0 + 1 / x1 + 1 / x2) := by
        rw [hstep1]; nlinarith only [htitu, hs2_nn]
      have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
      nlinarith only [hinv_lt, h1, hn2]
    have he11196 : 11196 * n ^ 2 < 100000 * G.edgeSet.ncard := by
      have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
      have hcancel : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
          (n : ℚ) ^ 2 * (3 * (1 - a 3)) := by
        have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
          div_mul_cancel₀ _ hxsum_pos.ne'
        linear_combination (n : ℚ) ^ 2 * h1
      rw [hcancel] at hmul
      have hpoly : (2799 / 500 : ℚ) * (1 / 2 + a 3) * (1 - 2 * a 3) < 3 * (1 - a 3) := by
        nlinarith only [sq_nonneg (5598 * a 3 - 750)]
      have he_nn : (0 : ℚ) ≤ (G.edgeSet.ncard : ℚ) := Nat.cast_nonneg _
      have h1m : 0 < 1 - a 3 := by linarith [ha_lt_half 3]
      have hq : (11196 : ℚ) * (n : ℚ) ^ 2 < 100000 * (G.edgeSet.ncard : ℚ) := by
        have h1 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) <
            (50 * (G.edgeSet.ncard : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) := by linarith
        have h2 : (50 * (G.edgeSet.ncard : ℚ)) * ((1 / 2 + a 3) * (1 - 2 * a 3)) ≤
            (50 * (G.edgeSet.ncard : ℚ)) * (3 * (1 - a 3) / (2799 / 500)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        have h3 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) <
            (50 * (G.edgeSet.ncard : ℚ) / (2799 / 500)) * (3 * (1 - a 3)) := by linarith
        have h4 := lt_of_mul_lt_mul_right h3 (by linarith)
        linarith
      have hcast : ((11196 * n ^ 2 : ℕ) : ℚ) < ((100000 * G.edgeSet.ncard : ℕ) : ℚ) := by
        push_cast; exact hq
      exact_mod_cast hcast
    have h4A_exact : 3 * n ^ 3 * (n - #(Cf 3)) <
        25 * (n - 2 * #(Cf 3)) * (n + 2 * #(Cf 3)) * G.edgeSet.ncard := by
      have hmul := mul_lt_mul_of_pos_right hmain_lt hxsum_pos
      have hcancel : (n : ℚ) ^ 2 * (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) =
          (n : ℚ) ^ 2 * (3 * (1 - a 3)) := by
        have h1 : (3 * (1 - a 3) / (1 / 2 + a 3)) * (1 / 2 + a 3) = 3 * (1 - a 3) :=
          div_mul_cancel₀ _ hxsum_pos.ne'
        linear_combination (n : ℚ) ^ 2 * h1
      rw [hcancel] at hmul
      have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos hn_pos
      have hmul2 := mul_lt_mul_of_pos_right hmul hn2
      have ha3n : a 3 * (n : ℚ) = (#(Cf 3) : ℚ) :=
        div_mul_cancel₀ _ hn_pos.ne'
      have hL2 : (n : ℚ) ^ 2 * (3 * (1 - a 3)) * (n : ℚ) ^ 2 =
          3 * (n : ℚ) ^ 3 * ((n : ℚ) - (#(Cf 3) : ℚ)) := by
        linear_combination -(3 * (n : ℚ) ^ 3) * ha3n
      have hR2 : 50 * (1 - 2 * a 3) * (G.edgeSet.ncard : ℚ) * (1 / 2 + a 3) * (n : ℚ) ^ 2 =
          25 * ((n : ℚ) - 2 * (#(Cf 3) : ℚ)) * ((n : ℚ) + 2 * (#(Cf 3) : ℚ)) * (G.edgeSet.ncard : ℚ) := by
        linear_combination (-100 * (G.edgeSet.ncard : ℚ) * (a 3 * (n : ℚ) + (#(Cf 3) : ℚ))) * ha3n
      rw [hL2, hR2] at hmul2
      have hle1 : #(Cf 3) ≤ n := by have := hC_lt_half 3; omega
      have hle2 : 2 * #(Cf 3) ≤ n := by have := hC_lt_half 3; omega
      have hcast : ((3 * n ^ 3 * (n - #(Cf 3)) : ℕ) : ℚ) <
          ((25 * (n - 2 * #(Cf 3)) * (n + 2 * #(Cf 3)) * G.edgeSet.ncard : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; exact hmul2
      exact_mod_cast hcast
    refine ⟨he11196, c, ?_⟩
    dsimp only
    simp_rw [hC_ncard]
    exact ⟨hmono 2 3 (by decide), hmono 1 2 (by decide), hmono 0 1 (by decide),
      hC3_pos, h01_ge, hC_5lt, Or.inr ⟨h4B, h4A_exact⟩⟩

/- ## Section 4: Universal Case A tightening, bipartite ceiling, sub-half elimination, and heavy edges -/

private lemma sum_ite_mem_mem_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ x : V, ∑ y : V, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then (1 : ℚ) else 0) =
      (crossEdges G A B : ℚ) := by
  have hnat : (∑ x : V, ∑ y : V, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then 1 else 0) = crossEdges G A B := by
    rw [crossEdges_eq_sum_ite]
    have houter : (∑ x : V, ∑ y : V, if x ∈ A ∧ y ∈ B ∧ G.Adj x y then 1 else 0) =
        ∑ x : V, if x ∈ A then (∑ y : V, if y ∈ B ∧ G.Adj x y then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ A <;> simp [hx]
    rw [houter, ← Finset.sum_filter]
    have hA : Finset.univ.filter (fun x => x ∈ A) = A := by ext z; simp
    rw [hA]
    apply Finset.sum_congr rfl; intro x _
    have hinner : (∑ y : V, if y ∈ B ∧ G.Adj x y then 1 else 0) =
        ∑ y : V, if y ∈ B then (if G.Adj x y then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : y ∈ B <;> simp [hy]
    rw [hinner, ← Finset.sum_filter]
    have hB : Finset.univ.filter (fun y => y ∈ B) = B := by ext z; simp
    rw [hB]
  exact_mod_cast hnat

lemma bipartite_card_lt_four_fifths {V : Type} [Fintype V] (G : SimpleGraph V)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (S : Set V) (h2 : (G.induce S).Colorable 2) :
    5 * S.ncard < 4 * Fintype.card V := by
  classical
  obtain ⟨c⟩ := h2
  let S0 : Set V := {v : V | ∃ hv : v ∈ S, c ⟨v, hv⟩ = 0}
  let S1 : Set V := {v : V | ∃ hv : v ∈ S, c ⟨v, hv⟩ = 1}
  have hI0 : G.IsIndepSet S0 := by
    rintro u ⟨hu, hcu⟩ v ⟨hv, hcv⟩ _ huv
    have hne : c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ := c.valid huv
    rw [hcu, hcv] at hne; exact hne rfl
  have hI1 : G.IsIndepSet S1 := by
    rintro u ⟨hu, hcu⟩ v ⟨hv, hcv⟩ _ huv
    have hne : c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ := c.valid huv
    rw [hcu, hcv] at hne; exact hne rfl
  have hsub : S ⊆ S0 ∪ S1 := by
    intro v hv
    have hfin : c ⟨v, hv⟩ = 0 ∨ c ⟨v, hv⟩ = 1 := by
      generalize c ⟨v, hv⟩ = k; fin_cases k <;> simp
    rcases hfin with h0 | h1
    · exact Or.inl ⟨hv, h0⟩
    · exact Or.inr ⟨hv, h1⟩
  have hcard : S.ncard ≤ S0.ncard + S1.ncard := by
    calc S.ncard ≤ (S0 ∪ S1).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ S0.ncard + S1.ncard := Set.ncard_union_le S0 S1
  have h0 := hα S0 hI0
  have h1 := hα S1 hI1
  omega

set_option maxHeartbeats 1000000 in
/-- Universal exact Case A tightening for every covering non-adjacent pair `(u, w)`. -/
lemma caseA_H3_tight_bounds {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (u w : V) (huw : u ≠ w) (hnuw : ¬ G.Adj u w)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    let n := Fintype.card V
    let A := G.neighborSet u \ G.neighborSet w
    let B := G.neighborSet w \ G.neighborSet u
    let C := G.neighborSet u ∩ G.neighborSet w
    let U := G.neighborSet u ∪ G.neighborSet w
    let R := Uᶜ
    5 * U.ncard < 4 * n ∧ n < 5 * R.ncard ∧
    n < 10 * A.ncard ∧ n < 10 * B.ncard ∧
    8 * n ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 ∧
    1000 * C.ncard < 218 * n ∧
    n ^ 2 < 50 * (G.induce (A ∪ B)).edgeSet.ncard ∧
    2 * n ^ 2 * (A.ncard + B.ncard) ^ 2 < 25 * (n - 2 * C.ncard) ^ 2 * (G.induce (A ∪ B)).edgeSet.ncard ∧
    n ^ 2 < 50 * A.ncard * B.ncard ∧
    n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * A.ncard ∧
    n ^ 2 < 25 * (n - 2 * (G.neighborSet w).ncard) * B.ncard ∧
    4 * n ^ 2 * R.ncard + n ^ 3 < 100 * G.edgeSet.ncard * R.ncard := by
  classical
  dsimp only
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  let Af : Finset V := Nu \ Nw
  let Bf : Finset V := Nw \ Nu
  let Cf : Finset V := Nu ∩ Nw
  let Uf : Finset V := Nu ∪ Nw
  let Rf : Finset V := Finset.univ \ Uf
  have hNu_s : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_s : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
  have hA_s : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
    ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hB_s : G.neighborSet w \ G.neighborSet u = (Bf : Set V) := by
    ext z; simp [Bf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hC_s : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
    ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hU_s : G.neighborSet u ∪ G.neighborSet w = (Uf : Set V) := by
    ext z; simp [Uf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hR_s : (G.neighborSet u ∪ G.neighborSet w)ᶜ = (Rf : Set V) := by
    ext z; simp [Rf, Uf, Nu, Nw, SimpleGraph.mem_neighborSet]
  have hAB_s : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet w \ G.neighborSet u) =
      ((Af ∪ Bf : Finset V) : Set V) := by rw [hA_s, hB_s]; norm_cast
  have hNu_c : (G.neighborSet u).ncard = #Nu := by rw [hNu_s, Set.ncard_coe_finset]
  have hNw_c : (G.neighborSet w).ncard = #Nw := by rw [hNw_s, Set.ncard_coe_finset]
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_s, Set.ncard_coe_finset]
  have hB_c : (G.neighborSet w \ G.neighborSet u).ncard = #Bf := by rw [hB_s, Set.ncard_coe_finset]
  have hC_c : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_s, Set.ncard_coe_finset]
  have hU_c : (G.neighborSet u ∪ G.neighborSet w).ncard = #Uf := by rw [hU_s, Set.ncard_coe_finset]
  have hR_c : (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard = #Rf := by rw [hR_s, Set.ncard_coe_finset]
  have hdu_lt : 5 * #Nu < 2 * n := by
    have := deg_lt_two_fifths_of_alpha G hTF hα u; rwa [hNu_c] at this
  have hdw_lt : 5 * #Nw < 2 * n := by
    have := deg_lt_two_fifths_of_alpha G hTF hα w; rwa [hNw_c] at this
  have hdisj_AB : Disjoint Af Bf := Finset.disjoint_left.mpr fun z hzA hzB =>
    (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzB).1
  have hdisj_AC : Disjoint Af Cf := Finset.disjoint_left.mpr fun z hzA hzC =>
    (Finset.mem_sdiff.mp hzA).2 (Finset.mem_inter.mp hzC).2
  have hdisj_BC : Disjoint Bf Cf := Finset.disjoint_left.mpr fun z hzB hzC =>
    (Finset.mem_sdiff.mp hzB).2 (Finset.mem_inter.mp hzC).1
  have hdisj_ABC : Disjoint (Af ∪ Bf) Cf := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
  have hNu_eq : Af ∪ Cf = Nu := by ext z; simp [Af, Cf]; tauto
  have hNw_eq : Bf ∪ Cf = Nw := by ext z; simp [Bf, Cf]; tauto
  have hUf_eq : Af ∪ Bf ∪ Cf = Uf := by ext z; simp [Af, Bf, Cf, Uf]; tauto
  have hcard_Nu : #Af + #Cf = #Nu := by rw [← Finset.card_union_of_disjoint hdisj_AC, hNu_eq]
  have hcard_Nw : #Bf + #Cf = #Nw := by rw [← Finset.card_union_of_disjoint hdisj_BC, hNw_eq]
  have hcard_U : #Af + #Bf + #Cf = #Uf := by
    rw [← Finset.card_union_of_disjoint hdisj_AB, ← Finset.card_union_of_disjoint hdisj_ABC, hUf_eq]
  have hcard_UR : #Uf + #Rf = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Uf)
    have h1 : #Rf + #Uf = n := by simpa [Rf, n] using this
    omega
  have hcov' : n ≤ 2 * #Uf := by rwa [hU_c] at hcov
  have hU_5lt : 5 * #Uf < 4 * n := by omega
  have hR_5gt : n < 5 * #Rf := by omega
  have hA_10gt : n < 10 * #Af := by omega
  have hB_10gt : n < 10 * #Bf := by omega
  have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := fun x hx y hy hxy =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
  have hNw_ind : ∀ x ∈ Nw, ∀ y ∈ Nw, ¬ G.Adj x y := fun x hx y hy hxy =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
  have hA_ind : ∀ x ∈ Af, ∀ y ∈ Af, ¬ G.Adj x y := fun x hx y hy =>
    hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hB_ind : ∀ x ∈ Bf, ∀ y ∈ Bf, ¬ G.Adj x y := fun x hx y hy =>
    hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hC_ind : ∀ x ∈ Cf, ∀ y ∈ Cf, ¬ G.Adj x y := fun x hx y hy =>
    hNu_ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hAC_0 : crossEdges G Af Cf = 0 := by
    unfold crossEdges; apply Finset.sum_eq_zero; intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy; exact hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).1
  have hBC_0 : crossEdges G Bf Cf = 0 := by
    unfold crossEdges; apply Finset.sum_eq_zero; intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy; exact hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).2
  have heAB_eq : (G.induce (G.neighborSet u \ G.neighborSet w ∪ G.neighborSet w \ G.neighborSet u)).edgeSet.ncard =
      crossEdges G Af Bf := by
    rw [hAB_s, ← crossEdges_bipartite_eq_induce G hdisj_AB hA_ind hB_ind]
  have heU_eq : (G.induce (G.neighborSet u ∪ G.neighborSet w)).edgeSet.ncard = crossEdges G Af Bf := by
    rw [hU_s, ← hUf_eq]
    have h2 := crossEdges_self_eq_two_mul_induce G (Af ∪ Bf ∪ Cf)
    rw [crossEdges_union_left G hdisj_ABC, crossEdges_union_right G hdisj_ABC,
      crossEdges_union_right G hdisj_ABC, crossEdges_indep_self G hC_ind,
      crossEdges_union_left G hdisj_AB, crossEdges_union_right G hdisj_AB,
      crossEdges_union_right G hdisj_AB, crossEdges_indep_self G hA_ind,
      crossEdges_indep_self G hB_ind, crossEdges_comm G Bf Af,
      crossEdges_union_left G hdisj_AB, hAC_0, hBC_0,
      crossEdges_comm G Cf (Af ∪ Bf), crossEdges_union_left G hdisj_AB, hAC_0, hBC_0] at h2
    omega
  have heAB_50 : n ^ 2 < 50 * crossEdges G Af Bf := by
    have h := hH (G.neighborSet u ∪ G.neighborSet w) (by rw [hU_c]; omega)
    rw [heU_eq] at h; exact h
  have heAB_le_AB : crossEdges G Af Bf ≤ #Af * #Bf := by
    unfold crossEdges
    calc ∑ x ∈ Af, #(Bf.filter (G.Adj x)) ≤ ∑ _x ∈ Af, #Bf :=
          Finset.sum_le_sum fun x _ => Finset.card_filter_le Bf (G.Adj x)
      _ = #Af * #Bf := by simp
  have h50AB : n ^ 2 < 50 * #Af * #Bf := by
    calc n ^ 2 < 50 * crossEdges G Af Bf := heAB_50
      _ ≤ 50 * (#Af * #Bf) := Nat.mul_le_mul_left 50 heAB_le_AB
      _ = 50 * #Af * #Bf := by ring
  have hAB_pos : 0 < #Af + #Bf := by omega
  have h2C_lt : 2 * #Cf < n := by omega
  have hcut_CAB : 2 * n ^ 2 * (#Af + #Bf) ^ 2 < 25 * (n - 2 * #Cf) ^ 2 * crossEdges G Af Bf := by
    have hABq : (0 : ℚ) < (#Af : ℚ) + (#Bf : ℚ) := by exact_mod_cast hAB_pos
    let t : ℚ := ((n : ℚ) / 2 - (#Cf : ℚ)) / ((#Af : ℚ) + (#Bf : ℚ))
    have ht_pos : 0 < t := div_pos (by
      have : (2 * #Cf : ℚ) < (n : ℚ) := by exact_mod_cast h2C_lt
      linarith) hABq
    have ht_le1 : t ≤ 1 := (div_le_one hABq).mpr (by
      have : (n : ℚ) ≤ 2 * ((#Af : ℚ) + (#Bf : ℚ) + (#Cf : ℚ)) := by
        have : n ≤ 2 * (#Af + #Bf + #Cf) := by omega
        exact_mod_cast this
      linarith)
    let x : V → ℚ := fun v => if v ∈ Cf then 1 else if v ∈ Af ∪ Bf then t else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
      intro v; dsimp [x]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      have h1 : (∑ v : V, x v) = (#Cf : ℚ) + t * ((#Af : ℚ) + (#Bf : ℚ)) := by
        have hdisj_C_AB : Disjoint Cf (Af ∪ Bf) := hdisj_ABC.symm
        have hsplit : (∑ v : V, x v) = (∑ v ∈ Cf, x v) + (∑ v ∈ Af ∪ Bf, x v) +
            (∑ v ∈ Finset.univ \ (Cf ∪ (Af ∪ Bf)), x v) := by
          rw [← Finset.sum_union hdisj_C_AB, ← Finset.sum_union Finset.disjoint_sdiff]
          rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have s1 : ∑ v ∈ Cf, x v = (#Cf : ℚ) := by
          calc
            (∑ v ∈ Cf, x v) = ∑ _v ∈ Cf, (1 : ℚ) :=
              Finset.sum_congr rfl fun v hv => by simp [x, hv]
            _ = (#Cf : ℚ) := by simp
        have s2 : ∑ v ∈ Af ∪ Bf, x v = t * ((#Af : ℚ) + (#Bf : ℚ)) := by
          calc
            (∑ v ∈ Af ∪ Bf, x v) = ∑ _v ∈ Af ∪ Bf, t := by
              apply Finset.sum_congr rfl
              intro v hv
              have hnc : v ∉ Cf := Finset.disjoint_right.mp hdisj_C_AB hv
              simp only [x, if_neg hnc, if_pos hv]
            _ = _ := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_union_of_disjoint hdisj_AB]
              push_cast; ring
        have s3 : ∑ v ∈ Finset.univ \ (Cf ∪ (Af ∪ Bf)), x v = 0 := by
          apply Finset.sum_eq_zero; intro v hv
          have hv' := (Finset.mem_sdiff.mp hv).2
          simp only [Finset.mem_union, not_or] at hv'
          dsimp [x]; simp [hv'.1, hv'.2]
        rw [s1, s2, s3, add_zero]
      rw [h1]
      have ht_mul : t * ((#Af : ℚ) + (#Bf : ℚ)) = (n : ℚ) / 2 - (#Cf : ℚ) :=
        div_mul_cancel₀ _ hABq.ne'
      linarith
    have hquad : (∑ v1 : V, ∑ v2 : V, if G.Adj v1 v2 then x v1 * x v2 else 0) =
        2 * t ^ 2 * (crossEdges G Af Bf : ℚ) := by
      have hterm : ∀ v1 v2 : V, (if G.Adj v1 v2 then x v1 * x v2 else 0) =
          t ^ 2 * ((if v1 ∈ Af ∧ v2 ∈ Bf ∧ G.Adj v1 v2 then (1 : ℚ) else 0) +
                   (if v1 ∈ Bf ∧ v2 ∈ Af ∧ G.Adj v1 v2 then (1 : ℚ) else 0)) := by
        intro v1 v2
        by_cases hadj : G.Adj v1 v2
        · by_cases h1A : v1 ∈ Af
          · have h1nC : v1 ∉ Cf := Finset.disjoint_left.mp hdisj_AC h1A
            have h1nB : v1 ∉ Bf := Finset.disjoint_left.mp hdisj_AB h1A
            have h2nA : v2 ∉ Af := fun h2A => hA_ind v1 h1A v2 h2A hadj
            have h2nC : v2 ∉ Cf := fun h2C => hNu_ind v1 (Finset.mem_sdiff.mp h1A).1 v2 (Finset.mem_inter.mp h2C).1 hadj
            by_cases h2B : v2 ∈ Bf
            · dsimp [x]; simp [hadj, h1A, h1nC, h1nB, h2B, h2nA, h2nC]; ring
            · dsimp [x]; simp [hadj, h1A, h1nC, h1nB, h2B, h2nA, h2nC]
          · by_cases h1B : v1 ∈ Bf
            · have h1nC : v1 ∉ Cf := Finset.disjoint_left.mp hdisj_BC h1B
              have h2nB : v2 ∉ Bf := fun h2B => hB_ind v1 h1B v2 h2B hadj
              have h2nC : v2 ∉ Cf := fun h2C => hNw_ind v1 (Finset.mem_sdiff.mp h1B).1 v2 (Finset.mem_inter.mp h2C).2 hadj
              by_cases h2A : v2 ∈ Af
              · dsimp [x]; simp [hadj, h1A, h1B, h1nC, h2A, h2nB, h2nC]; ring
              · dsimp [x]; simp [hadj, h1A, h1B, h1nC, h2A, h2nB, h2nC]
            · by_cases h1C : v1 ∈ Cf
              · have h2nA : v2 ∉ Af := fun h2A => hNu_ind v1 (Finset.mem_inter.mp h1C).1 v2 (Finset.mem_sdiff.mp h2A).1 hadj
                have h2nB : v2 ∉ Bf := fun h2B => hNw_ind v1 (Finset.mem_inter.mp h1C).2 v2 (Finset.mem_sdiff.mp h2B).1 hadj
                have h2nC : v2 ∉ Cf := fun h2C => hC_ind v1 h1C v2 h2C hadj
                dsimp [x]; simp [hadj, h1A, h1B, h1C, h2nA, h2nB, h2nC]
              · dsimp [x]; simp [hadj, h1A, h1B, h1C]
        · simp [hadj]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [sum_ite_mem_mem_adj G Af Bf, sum_ite_mem_mem_adj G Bf Af, crossEdges_comm G Bf Af]; ring
    have hstrict : (n : ℚ) ^ 2 < 25 * (2 * t ^ 2 * (crossEdges G Af Bf : ℚ)) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum (by rw [hquad]; linarith)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hmul : (n : ℚ) ^ 2 * ((#Af : ℚ) + (#Bf : ℚ)) ^ 2 <
        50 * (((n : ℚ) / 2 - (#Cf : ℚ)) ^ 2) * (crossEdges G Af Bf : ℚ) := by
      have hsq : t ^ 2 * ((#Af : ℚ) + (#Bf : ℚ)) ^ 2 = ((n : ℚ) / 2 - (#Cf : ℚ)) ^ 2 := by
        dsimp [t]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hABq.ne')]
      have hAB2 : (0 : ℚ) < ((#Af : ℚ) + (#Bf : ℚ)) ^ 2 := sq_pos_of_pos hABq
      have h1 := mul_lt_mul_of_pos_right hstrict hAB2
      have hR : 25 * (2 * t ^ 2 * (crossEdges G Af Bf : ℚ)) * ((#Af : ℚ) + (#Bf : ℚ)) ^ 2 =
          50 * (t ^ 2 * ((#Af : ℚ) + (#Bf : ℚ)) ^ 2) * (crossEdges G Af Bf : ℚ) := by ring
      rw [hR, hsq] at h1; exact h1
    have hq : 2 * (n : ℚ) ^ 2 * ((#Af : ℚ) + (#Bf : ℚ)) ^ 2 <
        25 * ((n : ℚ) - 2 * (#Cf : ℚ)) ^ 2 * (crossEdges G Af Bf : ℚ) := by linarith
    have hcast : ((2 * n ^ 2 * (#Af + #Bf) ^ 2 : ℕ) : ℚ) <
        ((25 * (n - 2 * #Cf) ^ 2 * crossEdges G Af Bf : ℕ) : ℚ) := by
      have hle2C : 2 * #Cf ≤ n := by omega
      push_cast [Nat.cast_sub hle2C]; linarith
    exact_mod_cast hcast
  have h8_25C : 8 * n ^ 2 < 25 * (n - 2 * #Cf) ^ 2 := by
    have h4AB : 4 * crossEdges G Af Bf ≤ (#Af + #Bf) ^ 2 := by
      have h1 : 4 * (#Af * #Bf) ≤ (#Af + #Bf) ^ 2 := by
        zify; nlinarith [sq_nonneg ((#Af : ℤ) - (#Bf : ℤ))]
      omega
    have hlt3 : 8 * n ^ 2 * (#Af + #Bf) ^ 2 < 25 * (n - 2 * #Cf) ^ 2 * (#Af + #Bf) ^ 2 := by
      calc 8 * n ^ 2 * (#Af + #Bf) ^ 2
          = 4 * (2 * n ^ 2 * (#Af + #Bf) ^ 2) := by ring
        _ < 4 * (25 * (n - 2 * #Cf) ^ 2 * crossEdges G Af Bf) := Nat.mul_lt_mul_of_pos_left hcut_CAB (by decide)
        _ = 25 * (n - 2 * #Cf) ^ 2 * (4 * crossEdges G Af Bf) := by ring
        _ ≤ 25 * (n - 2 * #Cf) ^ 2 * (#Af + #Bf) ^ 2 := Nat.mul_le_mul_left _ h4AB
    exact Nat.lt_of_mul_lt_mul_right hlt3
  have hC_218 : 1000 * #Cf < 218 * n := by
    by_contra hge; push Not at hge
    have h1 : 1000 * (n - 2 * #Cf) ≤ 564 * n := by omega
    have h2 : 25 * (1000 * (n - 2 * #Cf)) ^ 2 ≤ 25 * (564 * n) ^ 2 :=
      Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left h1 2)
    have h3 : 8 * 1000000 * n ^ 2 < 25 * (1000 * (n - 2 * #Cf)) ^ 2 := by
      have : (1000 * (n - 2 * #Cf)) ^ 2 = 1000000 * (n - 2 * #Cf) ^ 2 := by ring
      rw [this]; nlinarith only [h8_25C]
    nlinarith only [h2, h3]
  have h4p := caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
  have hB_cut : #Bf * n ^ 2 < 25 * (n - 2 * #Nu) * crossEdges G Af Bf := by
    have h := h4p.2.1; rw [hB_c, hNu_c, heAB_eq] at h; exact h
  have hA_cut : #Af * n ^ 2 < 25 * (n - 2 * #Nw) * crossEdges G Af Bf := by
    have h := h4p.2.2.1; rw [hA_c, hNw_c, heAB_eq] at h; exact h
  have h4R : 4 * n ^ 2 * #Rf + n ^ 3 < 100 * G.edgeSet.ncard * #Rf := by
    have h := h4p.2.2.2.2.2.1; rwa [hR_c] at h
  have hA_quad : n ^ 2 < 25 * (n - 2 * #Nu) * #Af := by
    have h2 : #Bf * n ^ 2 < #Bf * (25 * (n - 2 * #Nu) * #Af) := by
      calc #Bf * n ^ 2 < 25 * (n - 2 * #Nu) * crossEdges G Af Bf := hB_cut
        _ ≤ 25 * (n - 2 * #Nu) * (#Af * #Bf) := Nat.mul_le_mul_left _ heAB_le_AB
        _ = #Bf * (25 * (n - 2 * #Nu) * #Af) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  have hB_quad : n ^ 2 < 25 * (n - 2 * #Nw) * #Bf := by
    have h2 : #Af * n ^ 2 < #Af * (25 * (n - 2 * #Nw) * #Bf) := by
      calc #Af * n ^ 2 < 25 * (n - 2 * #Nw) * crossEdges G Af Bf := hA_cut
        _ ≤ 25 * (n - 2 * #Nw) * (#Af * #Bf) := Nat.mul_le_mul_left _ heAB_le_AB
        _ = #Af * (25 * (n - 2 * #Nw) * #Bf) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  rw [hU_c, hR_c, hA_c, hB_c, hC_c, hNu_c, hNw_c, heAB_eq]
  exact ⟨hU_5lt, hR_5gt, hA_10gt, hB_10gt, h8_25C, hC_218, heAB_50, hcut_CAB, h50AB, hA_quad, hB_quad, h4R⟩

set_option maxHeartbeats 1000000 in
/-- Exact all-sub-half-edges elimination above `n^2 / 8` and sharp Case A sub-half invariants. -/
lemma subhalf_edge_H3_bounds {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (he_lo : Fintype.card V ^ 2 < 9 * G.edgeSet.ncard)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hId : ∀ I : Set V, G.IsIndepSet I →
      2 * Fintype.card V * (Fintype.card V - I.ncard) ^ 2 <
        25 * (Fintype.card V - 2 * I.ncard) * G.edgeSet.ncard)
    (hsub : ∀ x y : V, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V) :
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    2 * (∑ v, (G.neighborSet v).ncard ^ 2) ≤ n * e ∧
    8 * e ≤ n ^ 2 ∧
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) ∧
    (∀ v : V, 25 * (G.neighborSet v).ncard < 8 * n) ∧
    (∀ x y : V, G.Adj x y →
      2 * (n - (G.neighborSet x).ncard - (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard) ∧
    (∀ u w : V, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let C := G.neighborSet u ∩ G.neighborSet w
      let U := G.neighborSet u ∪ G.neighborSet w
      let R := Uᶜ
      25 * U.ncard < 16 * n ∧
      50 * C.ncard < 7 * n ∧
      2 * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (n - 2 * (G.neighborSet w).ncard) ∧
      11 * n ^ 2 < 1800 * (G.induce R).edgeSet.ncard ∧
      8 * (e + (G.induce (G.neighborSet u \ G.neighborSet w ∪ G.neighborSet w \ G.neighborSet u)).edgeSet.ncard) ≤
        8 * (G.induce R).edgeSet.ncard + n ^ 2) := by
  classical
  dsimp only
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have he0 : e = 0 := by
      dsimp [e]; rw [Set.ncard_eq_zero]
      ext s; simp only [Set.mem_empty_iff_false, iff_false]
      intro hs; rcases s with ⟨a, b⟩; exact IsEmpty.false a
    rw [hn0, he0] at he_lo; omega
  have h2D : 2 * (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ n * e := by
    have hdeg_eq : ∀ v : V, (G.neighborSet v).ncard = #(Finset.univ.filter (G.Adj v)) :=
      fun v => ncard_neighborSet_eq_card_filter G v
    have hsum_d2 : 2 * (∑ v : V, (G.neighborSet v).ncard ^ 2) =
        ∑ x : V, ∑ y : V, if G.Adj x y then ((G.neighborSet x).ncard + (G.neighborSet y).ncard) else 0 := by
      have h1 : ∀ x : V, ∑ y : V, (if G.Adj x y then (G.neighborSet x).ncard else 0) =
          (G.neighborSet x).ncard ^ 2 := by
        intro x
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← hdeg_eq x, sq]
      have h2 : (∑ x : V, ∑ y : V, if G.Adj x y then (G.neighborSet y).ncard else 0) =
          ∑ y : V, (G.neighborSet y).ncard ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        have : ∀ x : V, (if G.Adj x y then (G.neighborSet y).ncard else 0) =
            (if G.Adj y x then (G.neighborSet y).ncard else 0) := fun x => by
          by_cases h : G.Adj x y
          · simp [h, h.symm]
          · have h' : ¬ G.Adj y x := fun h' => h (h'.symm)
            simp [h, h']
        simp_rw [this]; exact h1 y
      have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then ((G.neighborSet x).ncard + (G.neighborSet y).ncard) else 0) =
          (∑ x : V, ∑ y : V, if G.Adj x y then (G.neighborSet x).ncard else 0) +
          (∑ x : V, ∑ y : V, if G.Adj x y then (G.neighborSet y).ncard else 0) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
        split_ifs <;> ring
      rw [hsplit, h2]; simp_rw [h1]; ring
    have hle : 2 * (∑ x : V, ∑ y : V, if G.Adj x y then ((G.neighborSet x).ncard + (G.neighborSet y).ncard) else 0) ≤
        n * (2 * e) := by
      have hinner : ∑ x : V, ∑ y : V, (if G.Adj x y then 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) else 0) ≤
          ∑ x : V, ∑ y : V, (if G.Adj x y then n else 0) := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro y _
        split_ifs with hxy
        · exact hsub x y hxy
        · exact le_refl 0
      have hL : 2 * (∑ x : V, ∑ y : V, if G.Adj x y then ((G.neighborSet x).ncard + (G.neighborSet y).ncard) else 0) =
          ∑ x : V, ∑ y : V, if G.Adj x y then 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
        split_ifs <;> ring
      have hR : (∑ x : V, ∑ y : V, if G.Adj x y then n else 0) = n * (2 * e) := by
        have hce : (∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0) = 2 * e := by
          rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
        calc (∑ x : V, ∑ y : V, if G.Adj x y then n else 0)
            = ∑ x : V, ∑ y : V, n * (if G.Adj x y then 1 else 0) := by
              apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
              split_ifs <;> ring
          _ = n * (∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0) := by simp_rw [← Finset.mul_sum]
          _ = n * (2 * e) := by rw [hce]
      rw [hL]; linarith
    have hmul2 : 2 * (2 * (∑ v : V, (G.neighborSet v).ncard ^ 2)) ≤ 2 * (n * e) := by
      have hne : n * (2 * e) = 2 * (n * e) := by ring
      linarith
    omega
  -- 2. `8 * e ≤ n^2` via exact `ℤ` Cauchy-Schwarz `4 * e^2 ≤ n * D`
  have h8e : 8 * e ≤ n ^ 2 := by
    set D := ∑ v : V, (G.neighborSet v).ncard ^ 2
    have hsum : ∑ v : V, (G.neighborSet v).ncard = 2 * e := (two_mul_edgeSet_ncard G).symm
    have hcs : 4 * e ^ 2 ≤ n * D := by
      have hnn : (0 : ℤ) ≤ ∑ u : V, ∑ v : V,
          (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ u : V, ∑ v : V,
          (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2) =
          2 * (n : ℤ) * (D : ℤ) - 2 * (2 * (e : ℤ)) ^ 2 := by
        have h1 : ∀ u v : V,
            (((G.neighborSet u).ncard : ℤ) - ((G.neighborSet v).ncard : ℤ)) ^ 2 =
            ((G.neighborSet u).ncard : ℤ) ^ 2 + ((G.neighborSet v).ncard : ℤ) ^ 2 -
              2 * (((G.neighborSet u).ncard : ℤ) * ((G.neighborSet v).ncard : ℤ)) := fun _ _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsum_z : (∑ v : V, ((G.neighborSet v).ncard : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hsum
        have hD_z : (∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2) = (D : ℤ) := by simp [D]
        rw [hsum_z, hD_z]; dsimp [n]; ring
      exact_mod_cast (show (4 : ℤ) * (e : ℤ) ^ 2 ≤ (n : ℤ) * (D : ℤ) by linarith)
    have h1 : 8 * e ^ 2 ≤ n ^ 2 * e := by
      calc 8 * e ^ 2 = 2 * (4 * e ^ 2) := by ring
        _ ≤ 2 * (n * D) := Nat.mul_le_mul_left 2 hcs
        _ = n * (2 * D) := by ring
        _ ≤ n * (n * e) := Nat.mul_le_mul_left n h2D
        _ = n ^ 2 * e := by ring
    have he_pos : 0 < e := by nlinarith only [he_lo, hn_pos]
    nlinarith only [h1, he_pos]
  have hα38 : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n := by
    intro I hI
    have h1 := hId I hI
    have hI_lt : 5 * I.ncard < 2 * n := hα I hI
    have hlt : 16 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * n ^ 2 := by
      calc 16 * n * (n - I.ncard) ^ 2 = 8 * (2 * n * (n - I.ncard) ^ 2) := by ring
        _ < 8 * (25 * (n - 2 * I.ncard) * e) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 25 * (n - 2 * I.ncard) * (8 * e) := by ring
        _ ≤ 25 * (n - 2 * I.ncard) * n ^ 2 := Nat.mul_le_mul_left _ h8e
    have hlt' : 16 * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * n := by
      have hmul : n * (16 * (n - I.ncard) ^ 2) < n * (25 * (n - 2 * I.ncard) * n) := by
        calc n * (16 * (n - I.ncard) ^ 2) = 16 * n * (n - I.ncard) ^ 2 := by ring
          _ < 25 * (n - 2 * I.ncard) * n ^ 2 := hlt
          _ = n * (25 * (n - 2 * I.ncard) * n) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    zify [show I.ncard ≤ n by omega, show 2 * I.ncard ≤ n by omega] at hlt'
    by_contra hge; push Not at hge
    have hgeZ : (3 : ℤ) * (n : ℤ) ≤ 8 * (I.ncard : ℤ) := by exact_mod_cast hge
    have hnZ : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    nlinarith only [hlt', hgeZ, hnZ]
  have hdeg32 : ∀ v : V, 25 * (G.neighborSet v).ncard < 8 * n := by
    intro v
    let Iv : Finset V := Finset.univ.filter (G.Adj v)
    let Wv : Finset V := Finset.univ \ Iv
    have hIv_c : (G.neighborSet v).ncard = #Iv := ncard_neighborSet_eq_card_filter G v
    have hIv_ind : ∀ x ∈ Iv, ∀ y ∈ Iv, ¬ G.Adj x y := fun x hx y hy hxy =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
    have hdisj : Disjoint Iv Wv := Finset.disjoint_sdiff
    have hunion : Iv ∪ Wv = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hcard : #Iv + #Wv = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hIv_lt : 5 * #Iv < 2 * n := by
      have := deg_lt_two_fifths_of_alpha G hTF hα v; rwa [hIv_c] at this
    have he_split : e = crossEdges G Iv Wv + (G.induce (Wv : Set V)).edgeSet.ncard := by
      have h2 := crossEdges_univ_eq_two_mul G
      rw [← hunion, crossEdges_union_left G hdisj, crossEdges_union_right G hdisj,
        crossEdges_union_right G hdisj, crossEdges_indep_self G hIv_ind,
        crossEdges_comm G Wv Iv, crossEdges_self_eq_two_mul_induce G Wv] at h2
      omega
    have heIW_ub : 2 * crossEdges G Iv Wv ≤ #Iv * (n - 2 * #Iv) := by
      have h1 : ∀ x ∈ Iv, 2 * #(Wv.filter (G.Adj x)) ≤ n - 2 * #Iv := by
        intro x hx
        have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
        have hsh := hsub v x hvx
        rw [hIv_c, ncard_neighborSet_eq_card_filter G x] at hsh
        have hle : #(Wv.filter (G.Adj x)) ≤ #(Finset.univ.filter (G.Adj x)) :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        omega
      calc 2 * crossEdges G Iv Wv
          = ∑ x ∈ Iv, 2 * #(Wv.filter (G.Adj x)) := by unfold crossEdges; rw [Finset.mul_sum]
        _ ≤ ∑ _x ∈ Iv, (n - 2 * #Iv) := Finset.sum_le_sum h1
        _ = #Iv * (n - 2 * #Iv) := by simp
    have hWv_pos : 0 < #Wv := by omega
    have hWvq : (0 : ℚ) < (#Wv : ℚ) := by exact_mod_cast hWv_pos
    let t : ℚ := ((n : ℚ) / 2 - (#Iv : ℚ)) / (#Wv : ℚ)
    have ht_pos : 0 < t := div_pos (by
      have : (2 * #Iv : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 2 * #Iv < n)
      linarith) hWvq
    have ht_le1 : t ≤ 1 := (div_le_one hWvq).mpr (by
      have : (#Iv : ℚ) + (#Wv : ℚ) = (n : ℚ) := by exact_mod_cast hcard
      linarith)
    let x : V → ℚ := fun z => if z ∈ Iv then 1 else t
    have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := fun z => by dsimp [x]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
      have h1 : (∑ z : V, x z) = (#Iv : ℚ) + t * (#Wv : ℚ) := by
        rw [← hunion, Finset.sum_union hdisj]
        have s1 : ∑ z ∈ Iv, x z = (#Iv : ℚ) := by
          calc
            (∑ z ∈ Iv, x z) = ∑ _z ∈ Iv, (1 : ℚ) :=
              Finset.sum_congr rfl fun z hz => by simp [x, hz]
            _ = (#Iv : ℚ) := by simp
        have s2 : ∑ z ∈ Wv, x z = t * (#Wv : ℚ) := by
          calc
            (∑ z ∈ Wv, x z) = ∑ _z ∈ Wv, t := by
              apply Finset.sum_congr rfl
              intro z hz
              simp [x, Finset.disjoint_right.mp hdisj hz]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [s1, s2]
      rw [h1, div_mul_cancel₀ _ hWvq.ne']; linarith
    have hquad : (∑ z1 : V, ∑ z2 : V, if G.Adj z1 z2 then x z1 * x z2 else 0) =
        2 * t * (crossEdges G Iv Wv : ℚ) + 2 * t ^ 2 * ((G.induce (Wv : Set V)).edgeSet.ncard : ℚ) := by
      rw (occs := .pos [1]) [← hunion]
      rw [Finset.sum_union hdisj]
      have sI : (∑ z1 ∈ Iv, ∑ z2 : V, if G.Adj z1 z2 then x z1 * x z2 else 0) =
          t * (crossEdges G Iv Wv : ℚ) := by
        have h1 : ∀ z1 ∈ Iv, (∑ z2 : V, if G.Adj z1 z2 then x z1 * x z2 else 0) =
            t * (#(Wv.filter (G.Adj z1)) : ℚ) := by
          intro z1 hz1
          rw [← hunion, Finset.sum_union hdisj]
          have hII : (∑ z2 ∈ Iv, if G.Adj z1 z2 then x z1 * x z2 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro z2 hz2; simp [hIv_ind z1 hz1 z2 hz2]
          have hIW : (∑ z2 ∈ Wv, if G.Adj z1 z2 then x z1 * x z2 else 0) =
              t * (#(Wv.filter (G.Adj z1)) : ℚ) := by
            calc
              (∑ z2 ∈ Wv, if G.Adj z1 z2 then x z1 * x z2 else 0) =
                  ∑ z2 ∈ Wv, if G.Adj z1 z2 then t else 0 := by
                apply Finset.sum_congr rfl
                intro z2 hz2
                have hni : z2 ∉ Iv := Finset.disjoint_right.mp hdisj hz2
                dsimp [x]; simp [hz1, hni]
              _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hII, zero_add, hIW]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; unfold crossEdges; push_cast; rfl
      have sW : (∑ z1 ∈ Wv, ∑ z2 : V, if G.Adj z1 z2 then x z1 * x z2 else 0) =
          t * (crossEdges G Wv Iv : ℚ) + t ^ 2 * (crossEdges G Wv Wv : ℚ) := by
        have h1 : ∀ z1 ∈ Wv, (∑ z2 : V, if G.Adj z1 z2 then x z1 * x z2 else 0) =
            t * (#(Iv.filter (G.Adj z1)) : ℚ) + t ^ 2 * (#(Wv.filter (G.Adj z1)) : ℚ) := by
          intro z1 hz1
          have hni1 : z1 ∉ Iv := Finset.disjoint_right.mp hdisj hz1
          rw [← hunion, Finset.sum_union hdisj]
          have hWI : (∑ z2 ∈ Iv, if G.Adj z1 z2 then x z1 * x z2 else 0) =
              t * (#(Iv.filter (G.Adj z1)) : ℚ) := by
            calc
              (∑ z2 ∈ Iv, if G.Adj z1 z2 then x z1 * x z2 else 0) =
                  ∑ z2 ∈ Iv, if G.Adj z1 z2 then t else 0 := by
                apply Finset.sum_congr rfl
                intro z2 hz2
                simp [x, hni1, hz2]
              _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hWW : (∑ z2 ∈ Wv, if G.Adj z1 z2 then x z1 * x z2 else 0) =
              t ^ 2 * (#(Wv.filter (G.Adj z1)) : ℚ) := by
            calc
              (∑ z2 ∈ Wv, if G.Adj z1 z2 then x z1 * x z2 else 0) =
                  ∑ z2 ∈ Wv, if G.Adj z1 z2 then t ^ 2 else 0 := by
                apply Finset.sum_congr rfl
                intro z2 hz2
                have hni2 : z2 ∉ Iv := Finset.disjoint_right.mp hdisj hz2
                simp [x, hni1, hni2, sq]
              _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hWI, hWW]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        unfold crossEdges; push_cast; rfl
      rw [sI, sW, crossEdges_comm G Wv Iv, crossEdges_self_eq_two_mul_induce G Wv]
      push_cast; ring
    have hstrict : (n : ℚ) ^ 2 <
        25 * (2 * t * (crossEdges G Iv Wv : ℚ) + 2 * t ^ 2 * ((G.induce (Wv : Set V)).edgeSet.ncard : ℚ)) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum (by rw [hquad]; linarith)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hWvq_eq : (#Wv : ℚ) = (n : ℚ) - (#Iv : ℚ) := by
      have : (#Iv : ℚ) + (#Wv : ℚ) = (n : ℚ) := by exact_mod_cast hcard
      linarith
    have hsub_e : ((G.induce (Wv : Set V)).edgeSet.ncard : ℚ) = (e : ℚ) - (crossEdges G Iv Wv : ℚ) := by
      have : (e : ℚ) = (crossEdges G Iv Wv : ℚ) + ((G.induce (Wv : Set V)).edgeSet.ncard : ℚ) := by
        exact_mod_cast he_split
      linarith
    have hmul : 16 * (n : ℚ) ^ 2 * ((n : ℚ) - (#Iv : ℚ)) ^ 2 <
        100 * (n : ℚ) * ((n : ℚ) - 2 * (#Iv : ℚ)) * (2 * (crossEdges G Iv Wv : ℚ)) +
        25 * ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 * (8 * (e : ℚ)) := by
      have h4W2 : (0 : ℚ) < 16 * (#Wv : ℚ) ^ 2 := by positivity
      have h1 := mul_lt_mul_of_pos_right hstrict h4W2
      have ht1 : t * (#Wv : ℚ) = ((n : ℚ) - 2 * (#Iv : ℚ)) / 2 := by
        dsimp [t]; rw [div_mul_cancel₀ _ hWvq.ne']; ring
      have ht2 : t ^ 2 * (#Wv : ℚ) ^ 2 = ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 / 4 := by
        calc t ^ 2 * (#Wv : ℚ) ^ 2 = (t * (#Wv : ℚ)) ^ 2 := by ring
          _ = (((n : ℚ) - 2 * (#Iv : ℚ)) / 2) ^ 2 := by rw [ht1]
          _ = ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 / 4 := by ring
      have hL : 25 * (2 * t * (crossEdges G Iv Wv : ℚ) +
          2 * t ^ 2 * ((G.induce (Wv : Set V)).edgeSet.ncard : ℚ)) * (16 * (#Wv : ℚ) ^ 2) =
          100 * (n : ℚ) * ((n : ℚ) - 2 * (#Iv : ℚ)) * (2 * (crossEdges G Iv Wv : ℚ)) +
          25 * ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 * (8 * (e : ℚ)) := by
        rw [hsub_e]
        have hstep1 : 25 * (2 * t * (crossEdges G Iv Wv : ℚ) +
            2 * t ^ 2 * ((e : ℚ) - (crossEdges G Iv Wv : ℚ))) * (16 * (#Wv : ℚ) ^ 2) =
            800 * (t * (#Wv : ℚ)) * (#Wv : ℚ) * (crossEdges G Iv Wv : ℚ) +
            800 * (t ^ 2 * (#Wv : ℚ) ^ 2) * ((e : ℚ) - (crossEdges G Iv Wv : ℚ)) := by ring
        rw [hstep1, ht1, ht2, hWvq_eq]; ring
      rw [hL, hWvq_eq] at h1; linarith
    have heIW_q : 2 * (crossEdges G Iv Wv : ℚ) ≤ (#Iv : ℚ) * ((n : ℚ) - 2 * (#Iv : ℚ)) := by
      have h2le : 2 * #Iv ≤ n := by omega
      have : ((2 * crossEdges G Iv Wv : ℕ) : ℚ) ≤ ((#Iv * (n - 2 * #Iv) : ℕ) : ℚ) := by
        exact_mod_cast heIW_ub
      push_cast [Nat.cast_sub h2le] at this; exact this
    have h8e_q : 8 * (e : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast h8e
    have hn_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
    have h1m2 : (0 : ℚ) ≤ (n : ℚ) - 2 * (#Iv : ℚ) := by
      have : (2 * #Iv : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 2 * #Iv < n)
      linarith
    have hcubic : 16 * (n : ℚ) * ((n : ℚ) - (#Iv : ℚ)) ^ 2 <
        25 * ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 * (4 * (#Iv : ℚ) + (n : ℚ)) := by
      have h1 : 100 * (n : ℚ) * ((n : ℚ) - 2 * (#Iv : ℚ)) * (2 * (crossEdges G Iv Wv : ℚ)) ≤
          100 * (n : ℚ) * ((n : ℚ) - 2 * (#Iv : ℚ)) * ((#Iv : ℚ) * ((n : ℚ) - 2 * (#Iv : ℚ))) :=
        mul_le_mul_of_nonneg_left heIW_q (by positivity)
      have h2 : 25 * ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 * (8 * (e : ℚ)) ≤
          25 * ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 * (n : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_left h8e_q (by positivity)
      have h3 : 16 * (n : ℚ) ^ 2 * ((n : ℚ) - (#Iv : ℚ)) ^ 2 <
          (n : ℚ) * (25 * ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 * (4 * (#Iv : ℚ) + (n : ℚ))) := by linarith
      nlinarith only [h3, hn_q]
    rw [hIv_c]; by_contra hge; push Not at hge
    let u : ℚ := 25 * (#Iv : ℚ) - 8 * (n : ℚ)
    have hu_nn : 0 ≤ u := by
      have hgeQ : 8 * (n : ℚ) ≤ 25 * (#Iv : ℚ) := by exact_mod_cast hge
      exact sub_nonneg.mpr hgeQ
    have hu_hi : 2 * u ≤ 9 * (n : ℚ) := by dsimp [u]; linarith [h1m2]
    have hid : 25 ^ 2 * (16 * (n : ℚ) * ((n : ℚ) - (#Iv : ℚ)) ^ 2 -
        25 * ((n : ℚ) - 2 * (#Iv : ℚ)) ^ 2 * (4 * (#Iv : ℚ) + (n : ℚ))) =
        7 * (n : ℚ) ^ 3 + u * (1184 * (n : ℚ) ^ 2 - 68 * (n : ℚ) * u - 16 * u ^ 2) := by
      dsimp [u]; ring
    have hpos_rhs : 0 < 7 * (n : ℚ) ^ 3 + u * (1184 * (n : ℚ) ^ 2 - 68 * (n : ℚ) * u - 16 * u ^ 2) := by
      have hinner : 554 * (n : ℚ) ^ 2 ≤ 1184 * (n : ℚ) ^ 2 - 68 * (n : ℚ) * u - 16 * u ^ 2 := by
        nlinarith only [hu_nn, hu_hi, hn_q]
      have hfactor : 0 ≤ 1184 * (n : ℚ) ^ 2 - 68 * (n : ℚ) * u - 16 * u ^ 2 :=
        le_trans (by positivity) hinner
      exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hu_nn hfactor)
    nlinarith only [hcubic, hid, hpos_rhs]
  have hsh_comp : ∀ x y : V, G.Adj x y →
      2 * (n - (G.neighborSet x).ncard - (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)ᶜ).edgeSet.ncard := by
    intro x y hxy
    let Nx : Finset V := Finset.univ.filter (G.Adj x)
    let Ny : Finset V := Finset.univ.filter (G.Adj y)
    let Rxy : Finset V := Finset.univ \ (Nx ∪ Ny)
    have hdisj : Disjoint Nx Ny := Finset.disjoint_left.mpr fun z hzx hzy =>
      not_adj_of_cliqueFree_three hTF hxy (Finset.mem_filter.mp hzy).2 (Finset.mem_filter.mp hzx).2
    have hNx_c : (G.neighborSet x).ncard = #Nx := ncard_neighborSet_eq_card_filter G x
    have hNy_c : (G.neighborSet y).ncard = #Ny := ncard_neighborSet_eq_card_filter G y
    have hRxy_s : (G.neighborSet x ∪ G.neighborSet y)ᶜ = (Rxy : Set V) := by
      ext z; simp [Rxy, Nx, Ny, SimpleGraph.mem_neighborSet]
    have hRxy_c : #Rxy = n - #Nx - #Ny := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nx ∪ Ny))
      rw [Finset.card_union_of_disjoint hdisj] at h1
      have h2 : #Rxy + (#Nx + #Ny) = n := by simpa [Rxy, n] using h1
      omega
    have hsh := hsub x y hxy
    rw [hNx_c, hNy_c] at hsh
    have hR_ge : n ≤ 2 * #Rxy := by omega
    have hR_pos : (0 : ℚ) < (#Rxy : ℚ) := by exact_mod_cast (by omega : 0 < #Rxy)
    let t : ℚ := (n : ℚ) / (2 * (#Rxy : ℚ))
    have ht_pos : 0 < t := div_pos (by exact_mod_cast hn_pos) (by positivity)
    have ht_le1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hR_ge)
    let f : V → ℚ := fun z => if z ∈ Rxy then t else 0
    have hbox : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => by dsimp [f]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, f z := by
      have h1 : (∑ z : V, f z) = t * (#Rxy : ℚ) := by
        dsimp only [f]; rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun z => z ∈ Rxy) = Rxy := by ext z; simp
        rw [this, Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1]; dsimp [t]; field_simp [hR_pos.ne']; linarith
    have hquad : (∑ z1 : V, ∑ z2 : V, if G.Adj z1 z2 then f z1 * f z2 else 0) =
        2 * t ^ 2 * ((G.induce (Rxy : Set V)).edgeSet.ncard : ℚ) := by
      have h1 : (∑ z1 : V, ∑ z2 : V, if G.Adj z1 z2 then f z1 * f z2 else 0) =
          t ^ 2 * (crossEdges G Rxy Rxy : ℚ) := by
        have hterm : ∀ z1 z2 : V, (if G.Adj z1 z2 then f z1 * f z2 else 0) =
            t ^ 2 * (if z1 ∈ Rxy ∧ z2 ∈ Rxy ∧ G.Adj z1 z2 then (1 : ℚ) else 0) := by
          intro z1 z2; dsimp [f]; by_cases h1 : z1 ∈ Rxy <;> by_cases h2 : z2 ∈ Rxy <;>
            by_cases ha : G.Adj z1 z2 <;> simp [h1, h2, ha, sq]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [sum_ite_mem_mem_adj G Rxy Rxy]
      rw [h1, crossEdges_self_eq_two_mul_induce]; push_cast; ring
    have hstrict : (n : ℚ) ^ 2 < 25 * (2 * t ^ 2 * ((G.induce (Rxy : Set V)).edgeSet.ncard : ℚ)) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G f hbox hsum (by rw [hquad]; linarith)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hq : 2 * (#Rxy : ℚ) ^ 2 < 25 * ((G.induce (Rxy : Set V)).edgeSet.ncard : ℚ) := by
      have hmul := mul_lt_mul_of_pos_right hstrict (by positivity : (0 : ℚ) < 4 * (#Rxy : ℚ) ^ 2)
      have hsq : 25 * (2 * t ^ 2 * ((G.induce (Rxy : Set V)).edgeSet.ncard : ℚ)) * (4 * (#Rxy : ℚ) ^ 2) =
          (n : ℚ) ^ 2 * (50 * ((G.induce (Rxy : Set V)).edgeSet.ncard : ℚ)) := by
        dsimp [t]; field_simp [hR_pos.ne']; ring
      rw [hsq] at hmul
      have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := by exact_mod_cast Nat.pow_pos hn_pos
      nlinarith only [hmul, hn2]
    rw [hNx_c, hNy_c, hRxy_s, ← hRxy_c]
    exact_mod_cast hq
  have hcaseA_sh : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      n ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      let C := G.neighborSet u ∩ G.neighborSet w
      let U := G.neighborSet u ∪ G.neighborSet w
      let R := Uᶜ
      25 * U.ncard < 16 * n ∧
      50 * C.ncard < 7 * n ∧
      2 * n ^ 2 < 25 * (n - 2 * (G.neighborSet u).ncard) * (n - 2 * (G.neighborSet w).ncard) ∧
      11 * n ^ 2 < 1800 * (G.induce R).edgeSet.ncard ∧
      8 * (e + (G.induce (G.neighborSet u \ G.neighborSet w ∪ G.neighborSet w \ G.neighborSet u)).edgeSet.ncard) ≤
        8 * (G.induce R).edgeSet.ncard + n ^ 2 := by
    intro u w huw hnuw hcov
    dsimp only
    let Nu : Finset V := Finset.univ.filter (G.Adj u)
    let Nw : Finset V := Finset.univ.filter (G.Adj w)
    let Af : Finset V := Nu \ Nw
    let Bf : Finset V := Nw \ Nu
    let Cf : Finset V := Nu ∩ Nw
    let Uf : Finset V := Nu ∪ Nw
    let Rf : Finset V := Finset.univ \ Uf
    have hNu_c : (G.neighborSet u).ncard = #Nu := ncard_neighborSet_eq_card_filter G u
    have hNw_c : (G.neighborSet w).ncard = #Nw := ncard_neighborSet_eq_card_filter G w
    have hA_s : G.neighborSet u \ G.neighborSet w = (Af : Set V) := by
      ext z; simp [Af, Nu, Nw, SimpleGraph.mem_neighborSet]
    have hB_s : G.neighborSet w \ G.neighborSet u = (Bf : Set V) := by
      ext z; simp [Bf, Nu, Nw, SimpleGraph.mem_neighborSet]
    have hC_s : G.neighborSet u ∩ G.neighborSet w = (Cf : Set V) := by
      ext z; simp [Cf, Nu, Nw, SimpleGraph.mem_neighborSet]
    have hU_s : G.neighborSet u ∪ G.neighborSet w = (Uf : Set V) := by
      ext z; simp [Uf, Nu, Nw, SimpleGraph.mem_neighborSet]
    have hR_s : (G.neighborSet u ∪ G.neighborSet w)ᶜ = (Rf : Set V) := by
      ext z; simp [Rf, Uf, Nu, Nw, SimpleGraph.mem_neighborSet]
    have hAB_s : (G.neighborSet u \ G.neighborSet w) ∪ (G.neighborSet w \ G.neighborSet u) =
        ((Af ∪ Bf : Finset V) : Set V) := by rw [hA_s, hB_s]; norm_cast
    have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #Af := by rw [hA_s, Set.ncard_coe_finset]
    have hB_c : (G.neighborSet w \ G.neighborSet u).ncard = #Bf := by rw [hB_s, Set.ncard_coe_finset]
    have hC_c : (G.neighborSet u ∩ G.neighborSet w).ncard = #Cf := by rw [hC_s, Set.ncard_coe_finset]
    have hU_c : (G.neighborSet u ∪ G.neighborSet w).ncard = #Uf := by rw [hU_s, Set.ncard_coe_finset]
    have hdu32 : 25 * #Nu < 8 * n := by have := hdeg32 u; rwa [hNu_c] at this
    have hdw32 : 25 * #Nw < 8 * n := by have := hdeg32 w; rwa [hNw_c] at this
    have hdisj_AB : Disjoint Af Bf := Finset.disjoint_left.mpr fun z hzA hzB =>
      (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzB).1
    have hdisj_AC : Disjoint Af Cf := Finset.disjoint_left.mpr fun z hzA hzC =>
      (Finset.mem_sdiff.mp hzA).2 (Finset.mem_inter.mp hzC).2
    have hdisj_BC : Disjoint Bf Cf := Finset.disjoint_left.mpr fun z hzB hzC =>
      (Finset.mem_sdiff.mp hzB).2 (Finset.mem_inter.mp hzC).1
    have hdisj_ABC : Disjoint (Af ∪ Bf) Cf := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
    have hdisj_UR : Disjoint Uf Rf := Finset.disjoint_sdiff
    have hNu_eq : Af ∪ Cf = Nu := by ext z; simp [Af, Cf]; tauto
    have hNw_eq : Bf ∪ Cf = Nw := by ext z; simp [Bf, Cf]; tauto
    have hUf_eq : Af ∪ Bf ∪ Cf = Uf := by ext z; simp [Af, Bf, Cf, Uf]; tauto
    have hcard_Nu : #Af + #Cf = #Nu := by rw [← Finset.card_union_of_disjoint hdisj_AC, hNu_eq]
    have hcard_Nw : #Bf + #Cf = #Nw := by rw [← Finset.card_union_of_disjoint hdisj_BC, hNw_eq]
    have hcard_U : #Af + #Bf + #Cf = #Uf := by
      rw [← Finset.card_union_of_disjoint hdisj_AB, ← Finset.card_union_of_disjoint hdisj_ABC, hUf_eq]
    have hcov' : n ≤ 2 * #Uf := by rwa [hU_c] at hcov
    have hU16 : 25 * #Uf < 16 * n := by omega
    have hC7 : 50 * #Cf < 7 * n := by omega
    have hNu_ind : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := fun x hx y hy hxy =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
    have hNw_ind : ∀ x ∈ Nw, ∀ y ∈ Nw, ¬ G.Adj x y := fun x hx y hy hxy =>
      not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
    have hA_ind : ∀ x ∈ Af, ∀ y ∈ Af, ¬ G.Adj x y := fun x hx y hy =>
      hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    have hB_ind : ∀ x ∈ Bf, ∀ y ∈ Bf, ¬ G.Adj x y := fun x hx y hy =>
      hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    have hC_ind : ∀ x ∈ Cf, ∀ y ∈ Cf, ¬ G.Adj x y := fun x hx y hy =>
      hNu_ind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
    have hAC_0 : crossEdges G Af Cf = 0 := by
      unfold crossEdges; apply Finset.sum_eq_zero; intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy; exact hNu_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).1
    have hBC_0 : crossEdges G Bf Cf = 0 := by
      unfold crossEdges; apply Finset.sum_eq_zero; intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy; exact hNw_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_inter.mp hy).2
    have heAB_eq : (G.induce (G.neighborSet u \ G.neighborSet w ∪ G.neighborSet w \ G.neighborSet u)).edgeSet.ncard =
        crossEdges G Af Bf := by
      rw [hAB_s, ← crossEdges_bipartite_eq_induce G hdisj_AB hA_ind hB_ind]
    have h2eAB_u : 2 * crossEdges G Af Bf ≤ #Af * (n - 2 * #Nu) := by
      have h1 : ∀ x ∈ Af, 2 * #(Bf.filter (G.Adj x)) ≤ n - 2 * #Nu := by
        intro x hx
        have hux : G.Adj u x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        have hsh := hsub u x hux
        rw [hNu_c, ncard_neighborSet_eq_card_filter G x] at hsh
        have hle : #(Bf.filter (G.Adj x)) ≤ #(Finset.univ.filter (G.Adj x)) :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        omega
      calc 2 * crossEdges G Af Bf = ∑ x ∈ Af, 2 * #(Bf.filter (G.Adj x)) := by unfold crossEdges; rw [Finset.mul_sum]
        _ ≤ ∑ _x ∈ Af, (n - 2 * #Nu) := Finset.sum_le_sum h1
        _ = #Af * (n - 2 * #Nu) := by simp
    have h2eAB_w : 2 * crossEdges G Af Bf ≤ #Bf * (n - 2 * #Nw) := by
      rw [crossEdges_comm G Af Bf]
      have h1 : ∀ y ∈ Bf, 2 * #(Af.filter (G.Adj y)) ≤ n - 2 * #Nw := by
        intro y hy
        have hwy : G.Adj w y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        have hsh := hsub w y hwy
        rw [hNw_c, ncard_neighborSet_eq_card_filter G y] at hsh
        have hle : #(Af.filter (G.Adj y)) ≤ #(Finset.univ.filter (G.Adj y)) :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        omega
      calc 2 * crossEdges G Bf Af = ∑ y ∈ Bf, 2 * #(Af.filter (G.Adj y)) := by unfold crossEdges; rw [Finset.mul_sum]
        _ ≤ ∑ _y ∈ Bf, (n - 2 * #Nw) := Finset.sum_le_sum h1
        _ = #Bf * (n - 2 * #Nw) := by simp
    have h4p := caseA_four_part_cuts G hTF hH hα u w huw hnuw hcov
    have hB_cut : #Bf * n ^ 2 < 25 * (n - 2 * #Nu) * crossEdges G Af Bf := by
      have h := h4p.2.1; rw [hB_c, hNu_c, heAB_eq] at h; exact h
    have hA_cut : #Af * n ^ 2 < 25 * (n - 2 * #Nw) * crossEdges G Af Bf := by
      have h := h4p.2.2.1; rw [hA_c, hNw_c, heAB_eq] at h; exact h
    have h2B : 2 * #Bf * n ^ 2 < 25 * (n - 2 * #Nu) ^ 2 * #Af := by
      calc 2 * #Bf * n ^ 2 = 2 * (#Bf * n ^ 2) := by ring
        _ < 2 * (25 * (n - 2 * #Nu) * crossEdges G Af Bf) := Nat.mul_lt_mul_of_pos_left hB_cut (by decide)
        _ = 25 * (n - 2 * #Nu) * (2 * crossEdges G Af Bf) := by ring
        _ ≤ 25 * (n - 2 * #Nu) * (#Af * (n - 2 * #Nu)) := Nat.mul_le_mul_left _ h2eAB_u
        _ = 25 * (n - 2 * #Nu) ^ 2 * #Af := by ring
    have h2A : 2 * #Af * n ^ 2 < 25 * (n - 2 * #Nw) ^ 2 * #Bf := by
      calc 2 * #Af * n ^ 2 = 2 * (#Af * n ^ 2) := by ring
        _ < 2 * (25 * (n - 2 * #Nw) * crossEdges G Af Bf) := Nat.mul_lt_mul_of_pos_left hA_cut (by decide)
        _ = 25 * (n - 2 * #Nw) * (2 * crossEdges G Af Bf) := by ring
        _ ≤ 25 * (n - 2 * #Nw) * (#Bf * (n - 2 * #Nw)) := Nat.mul_le_mul_left _ h2eAB_w
        _ = 25 * (n - 2 * #Nw) ^ 2 * #Bf := by ring
    have hprod_lt : 2 * n ^ 2 < 25 * (n - 2 * #Nu) * (n - 2 * #Nw) := by
      have hm := Nat.mul_lt_mul_of_lt_of_lt h2B h2A
      have hsq : (#Af * #Bf) * (2 * n ^ 2) ^ 2 < (#Af * #Bf) * (25 * (n - 2 * #Nu) * (n - 2 * #Nw)) ^ 2 := by
        calc (#Af * #Bf) * (2 * n ^ 2) ^ 2 = (2 * #Bf * n ^ 2) * (2 * #Af * n ^ 2) := by ring
          _ < (25 * (n - 2 * #Nu) ^ 2 * #Af) * (25 * (n - 2 * #Nw) ^ 2 * #Bf) := hm
          _ = (#Af * #Bf) * (25 * (n - 2 * #Nu) * (n - 2 * #Nw)) ^ 2 := by ring
      have hsq' := Nat.lt_of_mul_lt_mul_left hsq
      by_contra! hge
      exact (not_le_of_gt hsq') (Nat.pow_le_pow_left hge 2)
    have heR_pair : 11 * n ^ 2 < 1800 * (G.induce (Rf : Set V)).edgeSet.ncard ∧
        8 * (e + crossEdges G Af Bf) ≤ 8 * (G.induce (Rf : Set V)).edgeSet.ncard + n ^ 2 := by
      have hsumNu : 2 * crossEdges G Nu Finset.univ ≤ #Nu * (n - 2 * #Nu) := by
        have h1 : ∀ x ∈ Nu, 2 * #(Finset.univ.filter (G.Adj x)) ≤ n - 2 * #Nu := by
          intro x hx
          have hux : G.Adj u x := (Finset.mem_filter.mp hx).2
          have hsh := hsub u x hux
          rw [hNu_c, ncard_neighborSet_eq_card_filter G x] at hsh; omega
        calc 2 * crossEdges G Nu Finset.univ = ∑ x ∈ Nu, 2 * #(Finset.univ.filter (G.Adj x)) := by
              unfold crossEdges; rw [Finset.mul_sum]
          _ ≤ ∑ _x ∈ Nu, (n - 2 * #Nu) := Finset.sum_le_sum h1
          _ = #Nu * (n - 2 * #Nu) := by simp
      have hsumNw : 2 * crossEdges G Nw Finset.univ ≤ #Nw * (n - 2 * #Nw) := by
        have h1 : ∀ y ∈ Nw, 2 * #(Finset.univ.filter (G.Adj y)) ≤ n - 2 * #Nw := by
          intro y hy
          have hwy : G.Adj w y := (Finset.mem_filter.mp hy).2
          have hsh := hsub w y hwy
          rw [hNw_c, ncard_neighborSet_eq_card_filter G y] at hsh; omega
        calc 2 * crossEdges G Nw Finset.univ = ∑ y ∈ Nw, 2 * #(Finset.univ.filter (G.Adj y)) := by
              unfold crossEdges; rw [Finset.mul_sum]
          _ ≤ ∑ _y ∈ Nw, (n - 2 * #Nw) := Finset.sum_le_sum h1
          _ = #Nw * (n - 2 * #Nw) := by simp
      have hNu_decomp : crossEdges G Nu Finset.univ =
          crossEdges G Af Bf + crossEdges G Af Rf + crossEdges G Cf Rf := by
        have huniv : Uf ∪ Rf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [← huniv, crossEdges_union_right G hdisj_UR, ← hNu_eq,
          crossEdges_union_left G hdisj_AC, crossEdges_union_left G hdisj_AC]
        have h1 : crossEdges G Af Uf = crossEdges G Af Bf := by
          rw [← hUf_eq, crossEdges_union_right G hdisj_ABC, hAC_0, add_zero,
            crossEdges_union_right G hdisj_AB, crossEdges_indep_self G hA_ind, zero_add]
        have h2 : crossEdges G Cf Uf = 0 := by
          rw [← hUf_eq, crossEdges_union_right G hdisj_ABC, crossEdges_indep_self G hC_ind, add_zero,
            crossEdges_union_right G hdisj_AB, crossEdges_comm G Cf Af, hAC_0,
            crossEdges_comm G Cf Bf, hBC_0]
        rw [h1, h2]; omega
      have hNw_decomp : crossEdges G Nw Finset.univ =
          crossEdges G Af Bf + crossEdges G Bf Rf + crossEdges G Cf Rf := by
        have huniv : Uf ∪ Rf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [← huniv, crossEdges_union_right G hdisj_UR, ← hNw_eq,
          crossEdges_union_left G hdisj_BC, crossEdges_union_left G hdisj_BC]
        have h1 : crossEdges G Bf Uf = crossEdges G Af Bf := by
          rw [← hUf_eq, crossEdges_union_right G hdisj_ABC, hBC_0, add_zero,
            crossEdges_union_right G hdisj_AB, crossEdges_indep_self G hB_ind, add_zero,
            crossEdges_comm G Bf Af]
        have h2 : crossEdges G Cf Uf = 0 := by
          rw [← hUf_eq, crossEdges_union_right G hdisj_ABC, crossEdges_indep_self G hC_ind, add_zero,
            crossEdges_union_right G hdisj_AB, crossEdges_comm G Cf Af, hAC_0,
            crossEdges_comm G Cf Bf, hBC_0]
        rw [h1, h2]; omega
      have he_decomp : e = crossEdges G Af Bf + crossEdges G Af Rf + crossEdges G Bf Rf +
          crossEdges G Cf Rf + (G.induce (Rf : Set V)).edgeSet.ncard := by
        have huniv : Uf ∪ Rf = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have h2 := crossEdges_univ_eq_two_mul G
        rw [← huniv, crossEdges_union_left G hdisj_UR, crossEdges_union_right G hdisj_UR,
          crossEdges_union_right G hdisj_UR, crossEdges_comm G Rf Uf,
          crossEdges_self_eq_two_mul_induce G Rf] at h2
        have hUU : crossEdges G Uf Uf = 2 * crossEdges G Af Bf := by
          rw [← hUf_eq, crossEdges_union_left G hdisj_ABC, crossEdges_union_right G hdisj_ABC,
            crossEdges_union_right G hdisj_ABC, crossEdges_indep_self G hC_ind,
            crossEdges_union_left G hdisj_AB, crossEdges_union_right G hdisj_AB,
            crossEdges_union_right G hdisj_AB, crossEdges_indep_self G hA_ind,
            crossEdges_indep_self G hB_ind, crossEdges_comm G Bf Af,
            crossEdges_union_left G hdisj_AB, hAC_0, hBC_0,
            crossEdges_comm G Cf (Af ∪ Bf), crossEdges_union_left G hdisj_AB, hAC_0, hBC_0]
          omega
        have hUR : crossEdges G Uf Rf = crossEdges G Af Rf + crossEdges G Bf Rf + crossEdges G Cf Rf := by
          rw [← hUf_eq, crossEdges_union_left G hdisj_ABC, crossEdges_union_left G hdisj_AB]
        rw [hUU, hUR] at h2; omega
      have hquad_u : 8 * (#Nu * (n - 2 * #Nu)) ≤ n ^ 2 := by
        zify [show 2 * #Nu ≤ n by omega]; nlinarith [sq_nonneg ((n : ℤ) - 4 * (#Nu : ℤ))]
      have hquad_w : 8 * (#Nw * (n - 2 * #Nw)) ≤ n ^ 2 := by
        zify [show 2 * #Nw ≤ n by omega]; nlinarith [sq_nonneg ((n : ℤ) - 4 * (#Nw : ℤ))]
      have h8_ineq : 8 * (e + crossEdges G Af Bf) ≤ 8 * (G.induce (Rf : Set V)).edgeSet.ncard + n ^ 2 := by
        rw [hNu_decomp] at hsumNu; rw [hNw_decomp] at hsumNw
        omega
      have ht := caseA_H3_tight_bounds G hTF hH hα u w huw hnuw hcov
      have heAB_50 : n ^ 2 < 50 * crossEdges G Af Bf := by
        have h := ht.2.2.2.2.2.2.1; rwa [heAB_eq] at h
      have he_lo' : n ^ 2 < 9 * e := he_lo
      exact ⟨by omega, h8_ineq⟩
    rw [hU_c, hC_c, hNu_c, hNw_c, hR_s, heAB_eq]
    exact ⟨hU16, hC7, hprod_lt, heR_pair.1, heR_pair.2⟩
  exact ⟨h2D, h8e, hα38, hdeg32, hsh_comp, hcaseA_sh⟩

set_option maxHeartbeats 1000000 in
/-- Maximum-weight heavy-edge extraction and exact bipartite-core bounds. -/
lemma exists_max_heavy_edge_H3 {V : Type} [Fintype V]
    (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hex : ∃ x y : V, G.Adj x y ∧
      Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard)) :
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    ∃ x y : V, G.Adj x y ∧
      n < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      5 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 4 * n ∧
      (∀ a b : V, G.Adj a b →
        (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤
          (G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
      (∑ v, (G.neighborSet v).ncard ^ 2) ≤
        ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * e ∧
      (∀ a : V, G.Adj x a → (G.neighborSet a).ncard ≤ (G.neighborSet y).ncard) ∧
      (∀ b : V, G.Adj y b → (G.neighborSet b).ncard ≤ (G.neighborSet x).ncard) ∧
      n ^ 2 < 50 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard ∧
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ^ 2 <
        25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard ∧
      (G.neighborSet y).ncard * n ^ 2 <
        25 * (n - 2 * (G.neighborSet x).ncard) *
          (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard ∧
      (G.neighborSet x).ncard * n ^ 2 <
        25 * (n - 2 * (G.neighborSet y).ncard) *
          (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard := by
  classical
  dsimp only
  set n := Fintype.card V
  set e := G.edgeSet.ncard
  let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  obtain ⟨x0, y0, hxy0, hhe0⟩ := hex
  have hEne : E.Nonempty := ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy0⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hmax⟩ := Finset.exists_max_image E
    (fun p => (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) hEne
  have hxy : G.Adj x y := (Finset.mem_filter.mp hxy_mem).2
  have hge0 := hmax (x0, y0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy0⟩)
  dsimp only at hge0
  have hmax' : ∀ a b : V, G.Adj a b →
      (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤
        (G.neighborSet x).ncard + (G.neighborSet y).ncard := fun a b hab =>
    hmax (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  have hheavy : n < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) := by omega
  have hdx_lt := deg_lt_two_fifths_of_alpha G hTF hα x
  have hdy_lt := deg_lt_two_fifths_of_alpha G hTF hα y
  have h5sum : 5 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 4 * n := by omega
  have hD_le : (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤
      ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * e := by
    let M := (G.neighborSet x).ncard + (G.neighborSet y).ncard
    have hdeg_eq : ∀ v : V, (G.neighborSet v).ncard = #(Finset.univ.filter (G.Adj v)) :=
      fun v => ncard_neighborSet_eq_card_filter G v
    have hsum_d2 : 2 * (∑ v : V, (G.neighborSet v).ncard ^ 2) =
        ∑ a : V, ∑ b : V, if G.Adj a b then ((G.neighborSet a).ncard + (G.neighborSet b).ncard) else 0 := by
      have h1 : ∀ a : V, ∑ b : V, (if G.Adj a b then (G.neighborSet a).ncard else 0) =
          (G.neighborSet a).ncard ^ 2 := by
        intro a; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← hdeg_eq a, sq]
      have h2 : (∑ a : V, ∑ b : V, if G.Adj a b then (G.neighborSet b).ncard else 0) =
          ∑ b : V, (G.neighborSet b).ncard ^ 2 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
        have : ∀ a : V, (if G.Adj a b then (G.neighborSet b).ncard else 0) =
            (if G.Adj b a then (G.neighborSet b).ncard else 0) := fun a => by
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun h' => h (h'.symm)
            simp [h, h']
        simp_rw [this]; exact h1 b
      have hsplit : (∑ a : V, ∑ b : V, if G.Adj a b then ((G.neighborSet a).ncard + (G.neighborSet b).ncard) else 0) =
          (∑ a : V, ∑ b : V, if G.Adj a b then (G.neighborSet a).ncard else 0) +
          (∑ a : V, ∑ b : V, if G.Adj a b then (G.neighborSet b).ncard else 0) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _
        split_ifs <;> ring
      rw [hsplit, h2]; simp_rw [h1]; ring
    have hle : (∑ a : V, ∑ b : V, if G.Adj a b then ((G.neighborSet a).ncard + (G.neighborSet b).ncard) else 0) ≤
        M * (2 * e) := by
      have h1 : (∑ a : V, ∑ b : V, if G.Adj a b then ((G.neighborSet a).ncard + (G.neighborSet b).ncard) else 0) ≤
          ∑ a : V, ∑ b : V, if G.Adj a b then M else 0 := by
        apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
        split_ifs with hab
        · exact hmax' a b hab
        · exact le_refl 0
      have h2 : (∑ a : V, ∑ b : V, if G.Adj a b then M else 0) = M * (2 * e) := by
        have hce : (∑ a : V, ∑ b : V, if G.Adj a b then 1 else 0) = 2 * e := by
          rw [← crossEdges_eq_sum_ite, crossEdges_univ_eq_two_mul]
        calc (∑ a : V, ∑ b : V, if G.Adj a b then M else 0)
            = ∑ a : V, ∑ b : V, M * (if G.Adj a b then 1 else 0) := by
              apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
              split_ifs <;> ring
          _ = M * (∑ a : V, ∑ b : V, if G.Adj a b then 1 else 0) := by simp_rw [← Finset.mul_sum]
          _ = M * (2 * e) := by rw [hce]
      linarith
    have hmul2 : 2 * (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ 2 * (M * e) := by
      have hMe : M * (2 * e) = 2 * (M * e) := by ring
      linarith
    change (∑ v : V, (G.neighborSet v).ncard ^ 2) ≤ M * e
    omega
  have hna : ∀ a : V, G.Adj x a → (G.neighborSet a).ncard ≤ (G.neighborSet y).ncard := by
    intro a hxa; have := hmax' x a hxa; omega
  have hnb : ∀ b : V, G.Adj y b → (G.neighborSet b).ncard ≤ (G.neighborSet x).ncard := by
    intro b hyb; have := hmax' y b hyb; omega
  let Nx : Finset V := Finset.univ.filter (G.Adj x)
  let Ny : Finset V := Finset.univ.filter (G.Adj y)
  have hdisj : Disjoint Nx Ny := Finset.disjoint_left.mpr fun z hzx hzy =>
    not_adj_of_cliqueFree_three hTF hxy (Finset.mem_filter.mp hzy).2 (Finset.mem_filter.mp hzx).2
  have hNx_s : G.neighborSet x = (Nx : Set V) := by ext z; simp [Nx, SimpleGraph.mem_neighborSet]
  have hNy_s : G.neighborSet y = (Ny : Set V) := by ext z; simp [Ny, SimpleGraph.mem_neighborSet]
  have hU_s : G.neighborSet x ∪ G.neighborSet y = ((Nx ∪ Ny : Finset V) : Set V) := by
    rw [hNx_s, hNy_s, Finset.coe_union]
  have hNx_c : (G.neighborSet x).ncard = #Nx := by rw [hNx_s, Set.ncard_coe_finset]
  have hNy_c : (G.neighborSet y).ncard = #Ny := by rw [hNy_s, Set.ncard_coe_finset]
  have hU_c : (G.neighborSet x ∪ G.neighborSet y).ncard = #Nx + #Ny := by
    rw [hU_s, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
  have hNx_ind : ∀ a ∈ Nx, ∀ b ∈ Nx, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  have hNy_ind : ∀ a ∈ Ny, ∀ b ∈ Ny, ¬ G.Adj a b := fun a ha b hb hab =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
  have hdx_lt' : 5 * #Nx < 2 * n := by rwa [hNx_c] at hdx_lt
  have hdy_lt' : 5 * #Ny < 2 * n := by rwa [hNy_c] at hdy_lt
  have hheavy' : n < 2 * (#Nx + #Ny) := by rwa [hNx_c, hNy_c] at hheavy
  have heU_50 : n ^ 2 < 50 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard := by
    apply hH; rw [hU_c]; omega
  have heU_eq : (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard = crossEdges G Nx Ny := by
    rw [hU_s, ← crossEdges_bipartite_eq_induce G hdisj hNx_ind hNy_ind]
  have hsum_pos : 0 < #Nx + #Ny := by omega
  have h2sq : 2 * (#Nx + #Ny) ^ 2 < 25 * crossEdges G Nx Ny := by
    have hSq : (0 : ℚ) < (#Nx : ℚ) + (#Ny : ℚ) := by exact_mod_cast hsum_pos
    let t : ℚ := (n : ℚ) / (2 * ((#Nx : ℚ) + (#Ny : ℚ)))
    have ht_pos : 0 < t := div_pos (by exact_mod_cast (by omega : 0 < n)) (by positivity)
    have ht_le1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by
      have : n ≤ 2 * (#Nx + #Ny) := by omega
      exact_mod_cast this)
    let f : V → ℚ := fun z => if z ∈ Nx ∪ Ny then t else 0
    have hbox : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => by dsimp [f]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, f z := by
      have h1 : (∑ z : V, f z) = t * ((#Nx : ℚ) + (#Ny : ℚ)) := by
        dsimp only [f]; rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun z => z ∈ Nx ∪ Ny) = Nx ∪ Ny := by ext z; simp
        rw [this, Finset.sum_const, nsmul_eq_mul, Finset.card_union_of_disjoint hdisj]
        push_cast; ring
      rw [h1]; dsimp [t]; field_simp [hSq.ne']; linarith
    have hquad : (∑ z1 : V, ∑ z2 : V, if G.Adj z1 z2 then f z1 * f z2 else 0) =
        2 * t ^ 2 * (crossEdges G Nx Ny : ℚ) := by
      have h1 : (∑ z1 : V, ∑ z2 : V, if G.Adj z1 z2 then f z1 * f z2 else 0) =
          t ^ 2 * (crossEdges G (Nx ∪ Ny) (Nx ∪ Ny) : ℚ) := by
        have hterm : ∀ z1 z2 : V, (if G.Adj z1 z2 then f z1 * f z2 else 0) =
            t ^ 2 * (if z1 ∈ Nx ∪ Ny ∧ z2 ∈ Nx ∪ Ny ∧ G.Adj z1 z2 then (1 : ℚ) else 0) := by
          intro z1 z2; dsimp [f]; by_cases h1 : z1 ∈ Nx ∪ Ny <;> by_cases h2 : z2 ∈ Nx ∪ Ny <;>
            by_cases ha : G.Adj z1 z2 <;> simp [h1, h2, ha, sq]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [sum_ite_mem_mem_adj G (Nx ∪ Ny) (Nx ∪ Ny)]
      rw [h1, crossEdges_self_eq_two_mul_induce, ← crossEdges_bipartite_eq_induce G hdisj hNx_ind hNy_ind]
      push_cast; ring
    have hstrict : (n : ℚ) ^ 2 < 25 * (2 * t ^ 2 * (crossEdges G Nx Ny : ℚ)) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G f hbox hsum (by rw [hquad]; linarith)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hmul := mul_lt_mul_of_pos_right hstrict (by positivity : (0 : ℚ) < 4 * ((#Nx : ℚ) + (#Ny : ℚ)) ^ 2)
    have hsq : 25 * (2 * t ^ 2 * (crossEdges G Nx Ny : ℚ)) * (4 * ((#Nx : ℚ) + (#Ny : ℚ)) ^ 2) =
        (n : ℚ) ^ 2 * (50 * (crossEdges G Nx Ny : ℚ)) := by
      dsimp [t]; field_simp [hSq.ne']; ring
    rw [hsq] at hmul
    have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := by exact_mod_cast Nat.pow_pos (by omega : 0 < n)
    have hq : 2 * ((#Nx : ℚ) + (#Ny : ℚ)) ^ 2 < 25 * (crossEdges G Nx Ny : ℚ) := by
      nlinarith only [hmul, hn2]
    exact_mod_cast hq
  have hcut_y : #Ny * n ^ 2 < 25 * (n - 2 * #Nx) * crossEdges G Nx Ny := by
    have hNy_pos : (0 : ℚ) < (#Ny : ℚ) := by
      exact_mod_cast (by omega : 0 < #Ny)
    let t : ℚ := ((n : ℚ) / 2 - (#Nx : ℚ)) / (#Ny : ℚ)
    have ht_pos : 0 < t := div_pos (by
      have : (2 * #Nx : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 2 * #Nx < n)
      linarith) hNy_pos
    have ht_le1 : t ≤ 1 := (div_le_one hNy_pos).mpr (by
      have : (n : ℚ) ≤ 2 * ((#Nx : ℚ) + (#Ny : ℚ)) := by
        exact_mod_cast (by omega : n ≤ 2 * (#Nx + #Ny))
      linarith)
    let f : V → ℚ := fun z => if z ∈ Nx then 1 else if z ∈ Ny then t else 0
    have hbox : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => by dsimp [f]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, f z := by
      have h1 : (∑ z : V, f z) = (#Nx : ℚ) + t * (#Ny : ℚ) := by
        have hsplit : (∑ z : V, f z) = (∑ z ∈ Nx, f z) + (∑ z ∈ Ny, f z) +
            (∑ z ∈ Finset.univ \ (Nx ∪ Ny), f z) := by
          rw [← Finset.sum_union hdisj, ← Finset.sum_union Finset.disjoint_sdiff]
          rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have s1 : ∑ z ∈ Nx, f z = (#Nx : ℚ) := by
          calc
            (∑ z ∈ Nx, f z) = ∑ _z ∈ Nx, (1 : ℚ) :=
              Finset.sum_congr rfl fun z hz => by simp only [f, if_pos hz]
            _ = _ := by simp
        have s2 : ∑ z ∈ Ny, f z = t * (#Ny : ℚ) := by
          calc
            (∑ z ∈ Ny, f z) = ∑ _z ∈ Ny, t := by
              apply Finset.sum_congr rfl
              intro z hz
              have hn : z ∉ Nx := Finset.disjoint_right.mp hdisj hz
              simp only [f, if_neg hn, if_pos hz]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have s3 : ∑ z ∈ Finset.univ \ (Nx ∪ Ny), f z = 0 := by
          apply Finset.sum_eq_zero; intro z hz
          have hz' := (Finset.mem_sdiff.mp hz).2
          simp only [Finset.mem_union, not_or] at hz'
          dsimp [f]; simp [hz'.1, hz'.2]
        rw [s1, s2, s3, add_zero]
      rw [h1, div_mul_cancel₀ _ hNy_pos.ne']; linarith
    have hquad : (∑ z1 : V, ∑ z2 : V, if G.Adj z1 z2 then f z1 * f z2 else 0) =
        2 * t * (crossEdges G Nx Ny : ℚ) := by
      have hterm : ∀ z1 z2 : V, (if G.Adj z1 z2 then f z1 * f z2 else 0) =
          t * ((if z1 ∈ Nx ∧ z2 ∈ Ny ∧ G.Adj z1 z2 then (1 : ℚ) else 0) +
               (if z1 ∈ Ny ∧ z2 ∈ Nx ∧ G.Adj z1 z2 then (1 : ℚ) else 0)) := by
        intro z1 z2; by_cases ha : G.Adj z1 z2
        · by_cases h1x : z1 ∈ Nx
          · have h1ny : z1 ∉ Ny := Finset.disjoint_left.mp hdisj h1x
            have h2nx : z2 ∉ Nx := fun h2x => hNx_ind z1 h1x z2 h2x ha
            by_cases h2y : z2 ∈ Ny
            · dsimp [f]; simp [ha, h1x, h1ny, h2nx, h2y]
            · dsimp [f]; simp [ha, h1x, h1ny, h2nx, h2y]
          · by_cases h1y : z1 ∈ Ny
            · have h2ny : z2 ∉ Ny := fun h2y => hNy_ind z1 h1y z2 h2y ha
              by_cases h2x : z2 ∈ Nx
              · dsimp [f]; simp [ha, h1x, h1y, h2x, h2ny]
              · dsimp [f]; simp [ha, h1x, h1y, h2x, h2ny]
            · dsimp [f]; simp [ha, h1x, h1y]
        · simp [ha]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [sum_ite_mem_mem_adj G Nx Ny, sum_ite_mem_mem_adj G Ny Nx, crossEdges_comm G Ny Nx]; ring
    have hstrict : (n : ℚ) ^ 2 < 25 * (2 * t * (crossEdges G Nx Ny : ℚ)) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G f hbox hsum (by rw [hquad]; linarith)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hmul := mul_lt_mul_of_pos_right hstrict hNy_pos
    have hR : 25 * (2 * t * (crossEdges G Nx Ny : ℚ)) * (#Ny : ℚ) =
        25 * ((n : ℚ) - 2 * (#Nx : ℚ)) * (crossEdges G Nx Ny : ℚ) := by
      dsimp [t]; field_simp [hNy_pos.ne']
    rw [hR] at hmul
    have h2le : 2 * #Nx ≤ n := by omega
    have hcast : ((#Ny * n ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #Nx) * crossEdges G Nx Ny : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2le]; linarith
    exact_mod_cast hcast
  have hcut_x : #Nx * n ^ 2 < 25 * (n - 2 * #Ny) * crossEdges G Nx Ny := by
    have hNx_pos : (0 : ℚ) < (#Nx : ℚ) := by
      exact_mod_cast (by omega : 0 < #Nx)
    let t : ℚ := ((n : ℚ) / 2 - (#Ny : ℚ)) / (#Nx : ℚ)
    have ht_pos : 0 < t := div_pos (by
      have : (2 * #Ny : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 2 * #Ny < n)
      linarith) hNx_pos
    have ht_le1 : t ≤ 1 := (div_le_one hNx_pos).mpr (by
      have : (n : ℚ) ≤ 2 * ((#Nx : ℚ) + (#Ny : ℚ)) := by
        exact_mod_cast (by omega : n ≤ 2 * (#Nx + #Ny))
      linarith)
    let f : V → ℚ := fun z => if z ∈ Ny then 1 else if z ∈ Nx then t else 0
    have hbox : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => by dsimp [f]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ z : V, f z := by
      have h1 : (∑ z : V, f z) = (#Ny : ℚ) + t * (#Nx : ℚ) := by
        have hsplit : (∑ z : V, f z) = (∑ z ∈ Ny, f z) + (∑ z ∈ Nx, f z) +
            (∑ z ∈ Finset.univ \ (Ny ∪ Nx), f z) := by
          rw [← Finset.sum_union hdisj.symm, ← Finset.sum_union Finset.disjoint_sdiff]
          rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have s1 : ∑ z ∈ Ny, f z = (#Ny : ℚ) := by
          calc
            (∑ z ∈ Ny, f z) = ∑ _z ∈ Ny, (1 : ℚ) :=
              Finset.sum_congr rfl fun z hz => by simp only [f, if_pos hz]
            _ = _ := by simp
        have s2 : ∑ z ∈ Nx, f z = t * (#Nx : ℚ) := by
          calc
            (∑ z ∈ Nx, f z) = ∑ _z ∈ Nx, t := by
              apply Finset.sum_congr rfl
              intro z hz
              have hn : z ∉ Ny := Finset.disjoint_right.mp hdisj.symm hz
              simp only [f, if_neg hn, if_pos hz]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have s3 : ∑ z ∈ Finset.univ \ (Ny ∪ Nx), f z = 0 := by
          apply Finset.sum_eq_zero; intro z hz
          have hz' := (Finset.mem_sdiff.mp hz).2
          simp only [Finset.mem_union, not_or] at hz'
          dsimp [f]; simp [hz'.1, hz'.2]
        rw [s1, s2, s3, add_zero]
      rw [h1, div_mul_cancel₀ _ hNx_pos.ne']; linarith
    have hquad : (∑ z1 : V, ∑ z2 : V, if G.Adj z1 z2 then f z1 * f z2 else 0) =
        2 * t * (crossEdges G Nx Ny : ℚ) := by
      have hterm : ∀ z1 z2 : V, (if G.Adj z1 z2 then f z1 * f z2 else 0) =
          t * ((if z1 ∈ Nx ∧ z2 ∈ Ny ∧ G.Adj z1 z2 then (1 : ℚ) else 0) +
               (if z1 ∈ Ny ∧ z2 ∈ Nx ∧ G.Adj z1 z2 then (1 : ℚ) else 0)) := by
        intro z1 z2; by_cases ha : G.Adj z1 z2
        · by_cases h1y : z1 ∈ Ny
          · have h1nx : z1 ∉ Nx := Finset.disjoint_right.mp hdisj h1y
            have h2ny : z2 ∉ Ny := fun h2y => hNy_ind z1 h1y z2 h2y ha
            by_cases h2x : z2 ∈ Nx
            · dsimp [f]; simp [ha, h1y, h1nx, h2ny, h2x]
            · dsimp [f]; simp [ha, h1y, h1nx, h2ny, h2x]
          · by_cases h1x : z1 ∈ Nx
            · have h2nx : z2 ∉ Nx := fun h2x => hNx_ind z1 h1x z2 h2x ha
              by_cases h2y : z2 ∈ Ny
              · dsimp [f]; simp [ha, h1y, h1x, h2nx, h2y]
              · dsimp [f]; simp [ha, h1y, h1x, h2nx, h2y]
            · dsimp [f]; simp [ha, h1y, h1x]
        · simp [ha]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [sum_ite_mem_mem_adj G Nx Ny, sum_ite_mem_mem_adj G Ny Nx, crossEdges_comm G Ny Nx]; ring
    have hstrict : (n : ℚ) ^ 2 < 25 * (2 * t * (crossEdges G Nx Ny : ℚ)) := by
      by_contra hle; push Not at hle
      obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G f hbox hsum (by rw [hquad]; linarith)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hmul := mul_lt_mul_of_pos_right hstrict hNx_pos
    have hR : 25 * (2 * t * (crossEdges G Nx Ny : ℚ)) * (#Nx : ℚ) =
        25 * ((n : ℚ) - 2 * (#Ny : ℚ)) * (crossEdges G Nx Ny : ℚ) := by
      dsimp [t]; field_simp [hNx_pos.ne']
    rw [hR] at hmul
    have h2le : 2 * #Ny ≤ n := by omega
    have hcast : ((#Nx * n ^ 2 : ℕ) : ℚ) < ((25 * (n - 2 * #Ny) * crossEdges G Nx Ny : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub h2le]; linarith
    exact_mod_cast hcast
  refine ⟨x, y, hxy, hheavy, h5sum, hmax', hD_le, hna, hnb, heU_50, ?_, ?_, ?_⟩
  · rw [hNx_c, hNy_c, heU_eq]; exact h2sq
  · rw [hNx_c, hNy_c, heU_eq]; exact hcut_y
  · rw [hNx_c, hNy_c, heU_eq]; exact hcut_x

/- ## Section 5: Non-4-colorable small-graph bounds, `5 ≤ |R| ∧ 5 ≤ e(G[R])`, and 5-coloring witness -/

private lemma colorable2_of_no_odd_cycle {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L → ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    G.Colorable 2 := by
  classical
  have hno_walk : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hodd
    have hpos : 0 < p.length := by rcases hodd with ⟨m, hm⟩; omega
    exact hno p.length hodd (cyclic_of_walk p hpos)
  let rep : G.ConnectedComponent → V := fun comp => Quot.out comp
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    have heq : G.connectedComponentMk (rep (G.connectedComponentMk v)) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact SimpleGraph.ConnectedComponent.exact heq
  let distParity : V → Bool := fun v =>
    decide (Even (Classical.choice (hreach v)).length)
  refine ⟨SimpleGraph.Coloring.mk (fun v => if distParity v then 0 else 1) ?_⟩
  intro u v huv
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound huv.reachable
  let pu := Classical.choice (hreach u)
  let pv := Classical.choice (hreach v)
  have hpu_pv : Even (pu.length + 1 + pv.length) := by
    let p_loop : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
      (pu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append
        (hcomp ▸ pv.reverse)
    have hcast_len : ∀ {c1 c2 : G.ConnectedComponent} (h : c1 = c2) (q : G.Walk v (rep c2)),
        (h ▸ q).length = q.length := by
      rintro c1 _ rfl q; rfl
    have hlen : p_loop.length = pu.length + 1 + pv.length := by
      simp only [p_loop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      rw [hcast_len hcomp pv.reverse, SimpleGraph.Walk.length_reverse]
    have hne : ¬ Odd p_loop.length := hno_walk _ p_loop
    rw [hlen] at hne
    exact Nat.not_odd_iff_even.mp hne
  have hdiff : distParity u ≠ distParity v := by
    intro hsame
    simp only [distParity, decide_eq_decide] at hsame
    rcases Nat.even_or_odd pu.length with hu_ev | hu_od
    · have hv_ev : Even pv.length := hsame.mp hu_ev
      rcases hu_ev with ⟨a, ha⟩
      rcases hv_ev with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
    · have hv_od : Odd pv.length := Nat.not_even_iff_odd.mp (fun h =>
        (Nat.not_even_iff_odd.mpr hu_od) (hsame.mpr h))
      rcases hu_od with ⟨a, ha⟩
      rcases hv_od with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
  cases hdu : distParity u <;> cases hdv : distParity v <;> simp_all

private lemma not_colorable2_le_six_has_C5 {W : Type} [Fintype W] (H : SimpleGraph W)
    (hTF : H.CliqueFree 3) (hcard : Fintype.card W ≤ 6) (hnb : ¬ H.Colorable 2) :
    ∃ x : Fin 5 → W, Function.Injective x ∧ ∀ i : Fin 5, H.Adj (x i) (x (i + 1)) := by
  classical
  have hodd : ∃ L, Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L)) := by
    by_contra hno
    exact hnb (colorable2_of_no_odd_cycle H (fun L hL hf => hno ⟨L, hL, hf⟩))
  set L := Nat.find hodd
  have hL_spec : Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L)) :=
    Nat.find_spec hodd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ f : ℕ → W, ∀ i < L', H.Adj (f i) (f ((i + 1) % L')) :=
    fun L' hlt ho hex => Nat.find_min hodd hlt ⟨ho, hex⟩
  obtain ⟨hL_odd, f, hf⟩ := hL_spec
  have hL_ne1 : L ≠ 1 := by
    intro h1; have h0 := hf 0 (by omega); rw [h1] at h0; norm_num at h0
  have hL_ne3 : L ≠ 3 := by
    intro h3
    have e0 := hf 0 (by omega); have e1 := hf 1 (by omega); have e2 := hf 2 (by omega)
    rw [h3] at e0 e1 e2; norm_num at e0 e1 e2
    exact hTF {f 0, f 1, f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
  have hL_ge5 : 5 ≤ L := by rcases hL_odd with ⟨m, hm⟩; omega
  have hinj : Function.Injective (fun a : Fin L => f a.1) := by
    have hlt_ne : ∀ i j, i < j → j < L → f i ≠ f j := by
      intro i j hij hjL heq
      rcases Nat.even_or_odd (j - i) with hev | hod
      · have hodd2 : Odd (L - (j - i)) := by
          rcases hL_odd with ⟨m, hm⟩; rcases hev with ⟨k, hk⟩
          exact ⟨m - k, by omega⟩
        apply hL_min (L - (j - i)) (by omega) hodd2
        refine ⟨fun t => f ((j + t) % L), fun t ht => ?_⟩
        by_cases hlast : t + 1 = L - (j - i)
        · have hmod0 : (t + 1) % (L - (j - i)) = 0 := by rw [hlast, Nat.mod_self]
          have hstep : (j + t + 1) % L = i := by
            have hsum : j + t + 1 = L + i := by omega
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hlt' : (j + t) % L < L := Nat.mod_lt _ (by omega)
          have hadj := hf ((j + t) % L) hlt'
          have hadd1 : ((j + t) % L + 1) % L = (j + t + 1) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          dsimp only
          rw [hmod0, Nat.add_zero, Nat.mod_eq_of_lt hjL, ← heq, ← hstep, ← hadd1]
          exact hadj
        · have hmod1 : (t + 1) % (L - (j - i)) = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hlt' : (j + t) % L < L := Nat.mod_lt _ (by omega)
          have hadj := hf ((j + t) % L) hlt'
          have hadd1 : ((j + t) % L + 1) % L = (j + (t + 1)) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          dsimp only
          rw [hmod1, ← hadd1]
          exact hadj
      · apply hL_min (j - i) (by omega) hod
        refine ⟨fun t => f (i + t), fun t ht => ?_⟩
        by_cases hlast : t + 1 = j - i
        · have hmod0 : (t + 1) % (j - i) = 0 := by rw [hlast, Nat.mod_self]
          have hstep : (i + t + 1) % L = j := by
            have hsum : i + t + 1 = j := by omega
            rw [hsum, Nat.mod_eq_of_lt hjL]
          dsimp only
          rw [hmod0, Nat.add_zero, heq, ← hstep]
          exact hf (i + t) (by omega)
        · have hmod1 : (t + 1) % (j - i) = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep : (i + t + 1) % L = i + (t + 1) := Nat.mod_eq_of_lt (by omega)
          dsimp only
          rw [hmod1, ← hstep]
          exact hf (i + t) (by omega)
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_ne a.1 b.1 hlt b.2 hab
    · exact hlt_ne b.1 a.1 hgt a.2 hab.symm
  have hL_le : L ≤ Fintype.card W := by
    have h := Fintype.card_le_of_injective (fun a : Fin L => f a.1) hinj
    simpa using h
  have hL5 : L = 5 := by rcases hL_odd with ⟨m, hm⟩; omega
  refine ⟨fun i => f i.1, ?_, fun i => ?_⟩
  · intro a b hab
    have hfin := @hinj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    exact Fin.ext (congrArg (@Fin.val L) hfin)
  · have h := hf i.1 (by omega)
    rw [hL5] at h
    have hval : (i + 1 : Fin 5).1 = (i.1 + 1) % 5 := rfl
    rw [← hval] at h
    exact h

private lemma fin5_indep_forbid_card :
    ∀ S : Finset (Fin 5), (∀ i : Fin 5, ¬ (i ∈ S ∧ i + 1 ∈ S)) →
      #S ≤ 2 ∧ #(Finset.univ.filter (fun i : Fin 5 => i ∈ S ∧ i + 3 ∈ S)) ≤ 1 ∧
      (#S ≤ 1 → #(Finset.univ.filter (fun i : Fin 5 => i ∈ S ∧ i + 3 ∈ S)) = 0) := by
  decide

private lemma fin5_C5_no_chord {W : Type} {H : SimpleGraph W} (hTF : H.CliqueFree 3)
    (x : Fin 5 → W) (hx : ∀ i : Fin 5, H.Adj (x i) (x (i + 1))) (a b : Fin 5) :
    H.Adj (x a) (x b) → b = a + 1 ∨ a = b + 1 := by
  classical
  intro hab
  have hcheck : ∀ d : Fin 5, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by decide
  rcases hcheck (b - a) with hd | hd | hd | hd | hd
  · have hba : b = a := sub_eq_zero.mp hd
    subst hba; exact absurd hab (H.loopless.irrefl _)
  · left; exact eq_add_of_sub_eq' hd
  · exfalso
    have hba : b = a + 2 := by rw [← hd]; abel
    subst hba
    have h1 := hx a
    have h2 := hx (a + 1)
    have h12 : (a + 1 : Fin 5) + 1 = a + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) a
    rw [h12] at h2
    exact hTF {x a, x (a + 1), x (a + 2)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, hab, h2⟩)
  · exfalso
    have hba : a = b + 2 := by
      have h2 : a - b = 2 := by
        have hstep : ∀ x y : Fin 5, y - x = 3 → x - y = 2 := by decide
        exact hstep a b hd
      rw [← h2]; abel
    subst hba
    have h1 := hx b
    have h2 := hx (b + 1)
    have h12 : (b + 1 : Fin 5) + 1 = b + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) b
    rw [h12] at h2
    exact hTF {x b, x (b + 1), x (b + 2)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, hab.symm, h2⟩)
  · right
    have h2 : a - b = 1 := by
      have hstep : ∀ x y : Fin 5, y - x = 4 → x - y = 1 := by decide
      exact hstep a b hd
    exact eq_add_of_sub_eq' h2

private lemma fin5_C5_coloring_valid (i a b : Fin 5) (h : b = a + 1 ∨ a = b + 1) :
    (if a = i ∨ a = i + 2 then (0 : Fin 3) else if a = i + 1 ∨ a = i + 3 then 1 else 2) ≠
    (if b = i ∨ b = i + 2 then (0 : Fin 3) else if b = i + 1 ∨ b = i + 3 then 1 else 2) := by
  revert i a b h; decide

private lemma fin5_adj_pair_avoid (i a : Fin 5) :
    (a = i + 1 ∨ a = i + 3) → (a = i + 1 → (i : Fin 5) + 1 = a ∧ a + 1 = i + 2) ∧
    (a = i + 3 → (i + 2 : Fin 5) + 1 = a) := by
  revert i a; decide

/-- Every triangle-free graph on at most 10 vertices is 3-colorable. -/
lemma tf_le_ten_colorable_three :
    ∀ k ≤ 10, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = k → G.CliqueFree 3 → G.Colorable 3 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk10 V _ G hcard hTF
    classical
    by_cases hk3 : k ≤ 3
    · let e := (Fintype.equivFin V).trans (finCongr hcard)
      refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hk3 (e v)) ?_⟩
      intro u v huv heq
      have hev : e u = e v := Fin.ext (by simpa using congrArg Fin.val heq)
      exact G.ne_of_adj huv (e.injective hev)
    · -- k ≥ 4
      by_cases hdeg2 : ∃ v : V, #((Finset.univ : Finset V).filter (G.Adj v)) ≤ 2
      · obtain ⟨v, hv⟩ := hdeg2
        let V' := {x : V // x ≠ v}
        have hcard' : Fintype.card V' = k - 1 := by
          have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcard, h1]
        have hTF' : (G.induce {x : V | x ≠ v}).CliqueFree 3 := by
          intro s hs
          apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
          refine ⟨?_, by simp [hs.2]⟩
          intro a ha b hb hab
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
        obtain ⟨c'⟩ := ih (k - 1) (by omega) (by omega) V' (G.induce {x : V | x ≠ v}) hcard' hTF'
        let Nv : Finset V := Finset.univ.filter (G.Adj v)
        let used : Finset (Fin 3) := Nv.attach.image (fun y =>
          c' ⟨y.1, fun h => G.ne_of_adj (Finset.mem_filter.mp y.2).2 h.symm⟩)
        have hused_le : #used ≤ 2 := by
          calc #used ≤ #Nv.attach := Finset.card_image_le
            _ = #Nv := Finset.card_attach
            _ ≤ 2 := hv
        have hex_col : ∃ col : Fin 3, col ∉ used := by
          by_contra hall
          push Not at hall
          have : (Finset.univ : Finset (Fin 3)) ⊆ used := fun x _ => hall x
          have hle := Finset.card_le_card this
          simp at hle; omega
        obtain ⟨col, hcol⟩ := hex_col
        refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x = v then col else c' ⟨x, hx⟩) ?_⟩
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (G.ne_of_adj hab).symm
          simp only [↓reduceDIte, hb]
          intro heq
          apply hcol
          rw [heq]
          exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · by_cases hb : b = v
          · subst hb
            simp only [ha, ↓reduceDIte]
            intro heq
            apply hcol
            rw [← heq]
            exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact c'.valid hab
      · -- Minimum degree ≥ 3
        push Not at hdeg2
        have hne : (Finset.univ : Finset V).Nonempty := by
          rw [Finset.univ_nonempty_iff]
          have : 0 < Fintype.card V := by omega
          exact Fintype.card_pos_iff.mp this
        obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
          (fun w => #((Finset.univ : Finset V).filter (G.Adj w))) hne
        let N : Finset V := Finset.univ.filter (G.Adj v)
        let U : Finset V := (Finset.univ \ N).erase v
        have hΔ_ge3 : 3 ≤ #N := by
          have := hdeg2 v; change 2 < #N at this; omega
        have hv_notN : v ∉ N := by simp [N]
        have hv_in_sdiff : v ∈ Finset.univ \ N := by simp [hv_notN]
        have hcard_U : #U = k - 1 - #N := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
          rw [Finset.card_univ, hcard] at h1
          rw [Finset.card_erase_of_mem hv_in_sdiff]; omega
        have hN_indep : ∀ a ∈ N, ∀ b ∈ N, ¬ G.Adj a b := by
          intro a ha b hb hab
          exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp ha).2 hab
            (Finset.mem_filter.mp hb).2
        by_cases hUbip : (G.induce (U : Set V)).Colorable 2
        · obtain ⟨cU⟩ := hUbip
          refine ⟨SimpleGraph.Coloring.mk (fun w =>
            if w ∈ N then 2
            else if hw : w ∈ U then if cU ⟨w, hw⟩ = 0 then 0 else 1
            else 0) ?_⟩
          intro a b hab
          by_cases haN : a ∈ N
          · by_cases hbN : b ∈ N
            · exact absurd hab (hN_indep a haN b hbN)
            · simp only [haN, ↓reduceIte, hbN]
              split_ifs <;> decide
          · by_cases hbN : b ∈ N
            · simp only [haN, ↓reduceIte, hbN]
              split_ifs <;> decide
            · by_cases hav : a = v
              · subst hav; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) hbN
              · by_cases hbv : b = v
                · subst hbv; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩) haN
                · have haU : a ∈ U := Finset.mem_erase.mpr ⟨hav, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haN⟩⟩
                  have hbU : b ∈ U := Finset.mem_erase.mpr ⟨hbv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbN⟩⟩
                  simp only [haN, hbN, ↓reduceIte, haU, hbU, ↓reduceDIte]
                  have hne' : cU ⟨a, haU⟩ ≠ cU ⟨b, hbU⟩ := cU.valid hab
                  revert hne'; generalize cU ⟨a, haU⟩ = x1; generalize cU ⟨b, hbU⟩ = x2; decide +revert
        · -- G[U] is not 2-colorable; hence #U ≤ 6 gives a C_5 in U!
          have hcard_U_le6 : Fintype.card (U : Set V) ≤ 6 := by
            have hEq : Fintype.card (U : Set V) = #U := by
              rw [Fintype.card_subtype]; congr 1; ext x; simp
            omega
          have hTF_U : (G.induce (U : Set V)).CliqueFree 3 := by
            intro s hs
            apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
            refine ⟨?_, by simp [hs.2]⟩
            intro a ha b hb hab
            rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
            rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
            exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
          obtain ⟨xU, hxU_inj, hxU_adj⟩ := not_colorable2_le_six_has_C5 (G.induce (U : Set V)) hTF_U hcard_U_le6 hUbip
          let x : Fin 5 → V := fun j => (xU j).1
          have hx_mem : ∀ j : Fin 5, x j ∈ U := fun j => (xU j).2
          have hx_inj : Function.Injective x := fun a b h => hxU_inj (Subtype.ext h)
          have hx_adj : ∀ j : Fin 5, G.Adj (x j) (x (j + 1)) := hxU_adj
          let C5 : Finset V := Finset.univ.image x
          have hC5_card : #C5 = 5 := by
            rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
          have hC5_sub : C5 ⊆ U := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
            exact hx_mem j
          have hU_ge5 : 5 ≤ #U := by
            calc 5 = #C5 := hC5_card.symm
              _ ≤ #U := Finset.card_le_card hC5_sub
          -- For any vertex y, define its C5-neighborhood S_y ⊆ Fin 5 and forbidden rotations forbid y
          let Sy : V → Finset (Fin 5) := fun y => Finset.univ.filter (fun j : Fin 5 => G.Adj y (x j))
          let forbid : V → Finset (Fin 5) := fun y =>
            Finset.univ.filter (fun i : Fin 5 => G.Adj y (x i) ∧ G.Adj y (x (i + 3)))
          have hSy_indep : ∀ y : V, ∀ j : Fin 5, ¬ (j ∈ Sy y ∧ j + 1 ∈ Sy y) := by
            intro y j ⟨h1, h2⟩
            exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp h1).2 (hx_adj j)
              (Finset.mem_filter.mp h2).2
          have hforbid_eq : ∀ y : V,
              forbid y = Finset.univ.filter (fun i : Fin 5 => i ∈ Sy y ∧ i + 3 ∈ Sy y) := by
            intro y; ext i; simp [forbid, Sy]
          have hforbid_le1 : ∀ y : V, #(forbid y) ≤ 1 := by
            intro y; rw [hforbid_eq]; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).2.1
          have hSy_le2 : ∀ y : V, #(Sy y) ≤ 2 := by
            intro y; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).1
          have hforbid_zero_of_le1 : ∀ y : V, #(Sy y) ≤ 1 → #(forbid y) = 0 := by
            intro y h1; rw [hforbid_eq]; exact (fin5_indep_forbid_card (Sy y) (hSy_indep y)).2.2 h1
          -- Helper: given i : Fin 5 such that no y ∈ N is in forbid, and any extra z ∈ U \ C5 is
          -- non-adjacent to x (i + 4), build a valid 3-coloring!
          have hbuild : ∀ i : Fin 5,
              (∀ y ∈ N, ¬ (G.Adj y (x i) ∧ G.Adj y (x (i + 3)))) →
              (∀ z ∈ U \ C5, ¬ G.Adj z (x (i + 4))) →
              (∀ z1 ∈ U \ C5, ∀ z2 ∈ U \ C5, ¬ G.Adj z1 z2) →
              G.Colorable 3 := by
            intro i hNi hz4 hzz
            -- Map each w ∈ C5 to its unique index j : Fin 5, or color directly:
            let col : V → Fin 3 := fun w =>
              if w ∈ N then
                if G.Adj w (x i) ∨ G.Adj w (x (i + 2)) then 1 else 0
              else if w = x i ∨ w = x (i + 2) then 0
              else if w = x (i + 1) ∨ w = x (i + 3) then 1
              else 2
            -- Notice: v ↦ 2, x (i+4) ↦ 2, every z ∈ U \ C5 ↦ 2!
            have hcol_x : ∀ j : Fin 5, col (x j) =
                (if j = i ∨ j = i + 2 then (0 : Fin 3) else if j = i + 1 ∨ j = i + 3 then 1 else 2) := by
              intro j
              have hxj_notN : x j ∉ N := by
                have hmem := hx_mem j
                exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2
              simp only [col, hxj_notN, ↓reduceIte, hx_inj.eq_iff]
            have hnot_adj_N_13 : ∀ y ∈ N, (G.Adj y (x i) ∨ G.Adj y (x (i + 2))) →
                ¬ G.Adj y (x (i + 1)) ∧ ¬ G.Adj y (x (i + 3)) := by
              intro y hyN hor
              rcases hor with hy0 | hy2
              · refine ⟨fun hy1 => not_adj_of_cliqueFree_three hTF hy0 (hx_adj i) hy1,
                  fun hy3 => hNi y hyN ⟨hy0, hy3⟩⟩
              · have h12 : (i + 1 : Fin 5) + 1 = i + 2 := (by decide : ∀ k : Fin 5, k + 1 + 1 = k + 2) i
                have h23 : (i + 2 : Fin 5) + 1 = i + 3 := (by decide : ∀ k : Fin 5, k + 2 + 1 = k + 3) i
                refine ⟨fun hy1 => not_adj_of_cliqueFree_three hTF hy1 (h12 ▸ hx_adj (i + 1)) hy2,
                  fun hy3 => not_adj_of_cliqueFree_three hTF hy2 (h23 ▸ hx_adj (i + 2)) hy3⟩
            have hclassify : ∀ w : V, w ∈ N ∨ w ∈ C5 ∨ w = v ∨ w ∈ U \ C5 := by
              intro w
              by_cases hwN : w ∈ N
              · exact Or.inl hwN
              · by_cases hwv : w = v
                · exact Or.inr (Or.inr (Or.inl hwv))
                · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩
                  by_cases hwC : w ∈ C5
                  · exact Or.inr (Or.inl hwC)
                  · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hwU, hwC⟩)))
            have hcol_v : col v = 2 := by
              have hvC : ∀ j : Fin 5, v ≠ x j := fun j h =>
                (Finset.mem_erase.mp (hx_mem j)).1 h.symm
              simp only [col, hv_notN, ↓reduceIte, hvC, or_self]
            have hcol_z : ∀ z ∈ U \ C5, col z = 2 := by
              intro z hz
              have hzU := (Finset.mem_sdiff.mp hz).1
              have hzC := (Finset.mem_sdiff.mp hz).2
              have hzN : z ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzU).2).2
              have hzneq : ∀ j : Fin 5, z ≠ x j := fun j h =>
                hzC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
              simp only [col, hzN, ↓reduceIte, hzneq, or_self]
            refine ⟨SimpleGraph.Coloring.mk col ?_⟩
            intro a b hab
            have hN_col_ne : ∀ y ∈ N, ∀ w : V, G.Adj y w → col y ≠ col w := by
              intro y hyN w hyw
              have hw_notN : w ∉ N := fun hwN => hN_indep y hyN w hwN hyw
              by_cases hor : G.Adj y (x i) ∨ G.Adj y (x (i + 2))
              · have hcy : col y = 1 := by simp [col, hyN, hor]
                rw [hcy]
                have ⟨hn1, hn3⟩ := hnot_adj_N_13 y hyN hor
                have hw1 : w ≠ x (i + 1) := fun h => hn1 (h ▸ hyw)
                have hw3 : w ≠ x (i + 3) := fun h => hn3 (h ▸ hyw)
                simp only [col, hw_notN, ↓reduceIte, hw1, hw3, or_self]
                split_ifs <;> decide
              · have hcy : col y = 0 := by simp [col, hyN, hor]
                rw [hcy]
                push Not at hor
                have hw0 : w ≠ x i := fun h => hor.1 (h ▸ hyw)
                have hw2 : w ≠ x (i + 2) := fun h => hor.2 (h ▸ hyw)
                simp only [col, hw_notN, ↓reduceIte, hw0, hw2, or_self]
                split_ifs <;> decide
            have hz_C5_ne : ∀ z ∈ U \ C5, ∀ w ∈ C5, G.Adj z w → col z ≠ col w := by
              intro z hz w hw hzw
              rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
              rw [hcol_z z hz, hcol_x j]
              have hj4 : j ≠ i + 4 := fun h => hz4 z hz (h ▸ hzw)
              have hfin : ∀ j0 i0 : Fin 5, j0 ≠ i0 + 4 →
                  (2 : Fin 3) ≠ (if j0 = i0 ∨ j0 = i0 + 2 then 0 else if j0 = i0 + 1 ∨ j0 = i0 + 3 then 1 else 2) := by
                decide
              exact hfin j i hj4
            rcases hclassify a with ha | ha | ha | ha
            · exact hN_col_ne a ha b hab
            · rcases hclassify b with hb | hb | hb | hb
              · exact (hN_col_ne b hb a hab.symm).symm
              · rcases Finset.mem_image.mp ha with ⟨ja, _, rfl⟩
                rcases Finset.mem_image.mp hb with ⟨jb, _, rfl⟩
                rw [hcol_x ja, hcol_x jb]
                exact fin5_C5_coloring_valid i ja jb (fin5_C5_no_chord hTF x hx_adj ja jb hab)
              · subst hb
                have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
                exact absurd haN (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hC5_sub ha)).2).2
              · exact (hz_C5_ne b hb a ha hab.symm).symm
            · subst ha
              have hbN : b ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
              exact (hN_col_ne b hbN a hab.symm).symm
            · rcases hclassify b with hb | hb | hb | hb
              · exact (hN_col_ne b hb a hab.symm).symm
              · exact hz_C5_ne a ha b hb hab
              · subst hb
                have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
                exact absurd haN (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2).2
              · exact absurd hab (hzz a ha b hb)
          -- Split on #U = 5 vs #U = 6
          by_cases hU5 : #U = 5
          · have hU_eq : U \ C5 = ∅ := by
              rw [Finset.sdiff_eq_empty_iff_subset]
              exact (Finset.eq_of_subset_of_card_le hC5_sub (by omega)).symm.subset
            have hN_le4 : #N ≤ 4 := by omega
            let bad : Finset (Fin 5) := N.biUnion forbid
            have hbad_lt5 : #bad < 5 := by
              calc #bad ≤ ∑ y ∈ N, #(forbid y) := Finset.card_biUnion_le
                _ ≤ ∑ _y ∈ N, 1 := Finset.sum_le_sum (fun y _ => hforbid_le1 y)
                _ = #N := by simp
                _ < 5 := by omega
            have hex_i : ∃ i : Fin 5, i ∉ bad := by
              by_contra hall; push Not at hall
              have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ bad from fun j _ => hall j)
              simp at hle; omega
            obtain ⟨i, hi⟩ := hex_i
            refine hbuild i ?_ (by simp [hU_eq]) (by simp [hU_eq])
            intro y hyN hpair
            apply hi
            exact Finset.mem_biUnion.mpr ⟨y, hyN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩⟩
          · -- #U = 6, hence k = 10 and #N = Δ = 3 (so 3-regular!)
            have hU6 : #U = 6 := by omega
            have hN3 : #N = 3 := by omega
            have hdiff1 : #(U \ C5) = 1 := by
              have h1 := Finset.card_sdiff_add_card_eq_card hC5_sub
              omega
            obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff1
            have hz_mem : z ∈ U \ C5 := by rw [hz_eq]; simp
            have hzU : z ∈ U := (Finset.mem_sdiff.mp hz_mem).1
            have hzC : z ∉ C5 := (Finset.mem_sdiff.mp hz_mem).2
            have hz_notN : z ∉ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzU).2).2
            have hzv : z ≠ v := (Finset.mem_erase.mp hzU).1
            -- Every vertex has degree = 3!
            have hdeg_eq3 : ∀ w : V, #((Finset.univ : Finset V).filter (G.Adj w)) = 3 := by
              intro w
              have hlo : 3 ≤ #((Finset.univ : Finset V).filter (G.Adj w)) := by have := hdeg2 w; omega
              have hhi : #((Finset.univ : Finset V).filter (G.Adj w)) ≤ #N := hv_max w (Finset.mem_univ w)
              omega
            -- Split N into neighbors of z (N_good) and non-neighbors of z (N_bad)
            let Ngood : Finset V := N.filter (fun y => G.Adj z y)
            let Nbad : Finset V := N.filter (fun y => ¬ G.Adj z y)
            let fz : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => G.Adj z (x (i + 4)))
            -- N(z) ⊆ C5 ∪ Ngood (since z ≁ v and z ≁ z and U = C5 ∪ {z})
            have hNz_sub : (Finset.univ.filter (G.Adj z)) ⊆ (C5.filter (G.Adj z)) ∪ Ngood := by
              intro w hw
              have hzw : G.Adj z w := (Finset.mem_filter.mp hw).2
              by_cases hwN : w ∈ N
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwN, hzw⟩)
              · have hwv : w ≠ v := fun h => hz_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h ▸ hzw).symm⟩)
                have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩
                have hwC : w ∈ C5 := by
                  by_contra hnotC
                  have hmem : w ∈ U \ C5 := Finset.mem_sdiff.mpr ⟨hwU, hnotC⟩
                  rw [hz_eq, Finset.mem_singleton] at hmem
                  subst hmem; exact G.loopless.irrefl _ hzw
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwC, hzw⟩)
            have hdisj_z : Disjoint (C5.filter (G.Adj z)) Ngood := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              have hwU := hC5_sub (Finset.mem_filter.mp hw1).1
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hwU).2).2 (Finset.mem_filter.mp hw2).1
            have hCz_eq : #(C5.filter (G.Adj z)) = #(Sy z) := by
              have hbij : C5.filter (G.Adj z) = (Sy z).image x := by
                ext w; simp only [Finset.mem_filter, Finset.mem_image, C5, Sy, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨j, rfl⟩, hzw⟩; exact ⟨j, hzw, rfl⟩
                · rintro ⟨j, hzw, rfl⟩; exact ⟨⟨j, rfl⟩, hzw⟩
              rw [hbij, Finset.card_image_of_injective _ hx_inj]
            have hfz_eq : #fz = #(Sy z) := by
              let e4 : Fin 5 ≃ Fin 5 := Equiv.addRight (4 : Fin 5)
              have hbij : Sy z = fz.map e4.toEmbedding := by
                ext j; simp only [Sy, fz, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.toEmbedding_apply, e4, Equiv.coe_addRight]
                constructor
                · intro h
                  have hj4 : (j - 4 : Fin 5) + 4 = j := (by decide : ∀ k : Fin 5, k - 4 + 4 = k) j
                  exact ⟨j - 4, by rwa [hj4], hj4⟩
                · rintro ⟨i, hi, rfl⟩; exact hi
              rw [hbij, Finset.card_map]
            have h3_le : 3 ≤ #(Sy z) + #Ngood := by
              have hle := Finset.card_le_card hNz_sub
              rw [Finset.card_union_of_disjoint hdisj_z, hCz_eq, hdeg_eq3 z] at hle
              exact hle
            have hN_part : #Ngood + #Nbad = 3 := by
              dsimp only [Ngood, Nbad]; rw [Finset.card_filter_add_card_filter_not, hN3]
            have hNbad_le : #Nbad ≤ #(Sy z) := by omega
            -- For every y ∈ Ngood, y is adjacent to v and z (both ∉ C5), and d(y) = 3, so #(Sy y) ≤ 1!
            have hNgood_forbid : ∀ y ∈ Ngood, forbid y = ∅ := by
              intro y hy
              have hyN : y ∈ N := (Finset.mem_filter.mp hy).1
              have hyz : G.Adj y z := (Finset.mem_filter.mp hy).2.symm
              have hyv : G.Adj y v := (Finset.mem_filter.mp hyN).2.symm
              have hsub : ((Sy y).image x ∪ {v, z}) ⊆ Finset.univ.filter (G.Adj y) := by
                intro w hw
                rcases Finset.mem_union.mp hw with hw1 | hw2
                · rcases Finset.mem_image.mp hw1 with ⟨j, hj, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
                · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩
                  · rw [Finset.mem_singleton.mp hw3]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩
              have hdisj_y : Disjoint ((Sy y).image x) {v, z} := by
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                rcases Finset.mem_image.mp hw1 with ⟨j, _, rfl⟩
                rcases Finset.mem_insert.mp hw2 with hvx | hzx
                · exact (Finset.mem_erase.mp (hx_mem j)).1 hvx
                · have hzx' : x j = z := Finset.mem_singleton.mp hzx
                  rw [← hzx'] at hzC
                  exact hzC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
              have hle := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj_y, Finset.card_image_of_injective _ hx_inj,
                Finset.card_pair hzv.symm, hdeg_eq3 y] at hle
              exact Finset.card_eq_zero.mp (hforbid_zero_of_le1 y (by omega))
            let bad : Finset (Fin 5) := fz ∪ Nbad.biUnion forbid
            have hbad_lt5 : #bad < 5 := by
              have h1 : #bad ≤ #fz + #(Nbad.biUnion forbid) := Finset.card_union_le _ _
              have h2 : #(Nbad.biUnion forbid) ≤ #Nbad := by
                calc #(Nbad.biUnion forbid) ≤ ∑ y ∈ Nbad, #(forbid y) := Finset.card_biUnion_le
                  _ ≤ ∑ _y ∈ Nbad, 1 := Finset.sum_le_sum (fun y _ => hforbid_le1 y)
                  _ = #Nbad := by simp
              have h3 : #(Sy z) ≤ 2 := hSy_le2 z
              omega
            have hex_i : ∃ i : Fin 5, i ∉ bad := by
              by_contra hall; push Not at hall
              have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 5)) ⊆ bad from fun j _ => hall j)
              simp at hle; omega
            obtain ⟨i, hi⟩ := hex_i
            refine hbuild i ?_ ?_ ?_
            · intro y hyN hpair
              have hyf : i ∈ forbid y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩
              by_cases hzy : G.Adj z y
              · have h0 := hNgood_forbid y (Finset.mem_filter.mpr ⟨hyN, hzy⟩)
                rw [h0] at hyf; simp at hyf
              · apply hi
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyN, hzy⟩, hyf⟩)
            · intro z' hz' hbadz
              rw [hz_eq, Finset.mem_singleton] at hz'
              subst hz'
              apply hi
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadz⟩)
            · intro z1 hz1 z2 hz2 h12
              rw [hz_eq, Finset.mem_singleton] at hz1 hz2
              subst hz1; subst hz2
              exact G.loopless.irrefl _ h12

/-- Every non-4-colorable triangle-free graph has at least 16 vertices. -/
lemma non_four_colorable_card_ge_sixteen {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot4 : ¬ G.Colorable 4) :
    16 ≤ Fintype.card V := by
  classical
  by_contra hlt
  push Not at hlt
  by_cases hdeg3 : ∀ v : V, #((Finset.univ : Finset V).filter (G.Adj v)) ≤ 3
  · -- Greedy 4-coloring by induction on cardinality when Δ ≤ 3
    have hgreedy : ∀ k, ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
        Fintype.card W = k → (∀ w : W, #((Finset.univ : Finset W).filter (H.Adj w)) ≤ 3) →
        H.Colorable 4 := by
      intro k
      induction k with
      | zero =>
        intro W _ H h0 _
        refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
        intro a; exact absurd (Fintype.card_pos_iff.mpr ⟨a⟩) (by omega)
      | succ k ih =>
        intro W _ H hk hΔ
        have hpos : 0 < Fintype.card W := by omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
        let W' := {x : W // x ≠ v}
        have hcard' : Fintype.card W' = k := by
          have h1 : Fintype.card {x : W // x = v} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hk, h1]; omega
        have hΔ' : ∀ w : W', #((Finset.univ : Finset W').filter ((H.induce {x : W | x ≠ v}).Adj w)) ≤ 3 := by
          intro w
          have hsub : (Finset.univ.filter ((H.induce {x : W | x ≠ v}).Adj w)).map
              ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ.filter (H.Adj w.1) := by
            intro u hu
            rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2⟩
          calc #((Finset.univ : Finset W').filter ((H.induce {x : W | x ≠ v}).Adj w))
              = #((Finset.univ.filter ((H.induce {x : W | x ≠ v}).Adj w)).map
                  ⟨Subtype.val, Subtype.val_injective⟩) := (Finset.card_map _).symm
            _ ≤ #(Finset.univ.filter (H.Adj w.1)) := Finset.card_le_card hsub
            _ ≤ 3 := hΔ w.1
        obtain ⟨c'⟩ := ih W' (H.induce {x : W | x ≠ v}) hcard' hΔ'
        let Nv : Finset W := Finset.univ.filter (H.Adj v)
        let used : Finset (Fin 4) := Nv.attach.image (fun y =>
          c' ⟨y.1, fun h => H.ne_of_adj (Finset.mem_filter.mp y.2).2 h.symm⟩)
        have hused : #used ≤ 3 := by
          calc #used ≤ #Nv.attach := Finset.card_image_le
            _ = #Nv := Finset.card_attach
            _ ≤ 3 := hΔ v
        have hex : ∃ col : Fin 4, col ∉ used := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 4)) ⊆ used from fun c _ => hall c)
          simp at hle; omega
        obtain ⟨col, hcol⟩ := hex
        refine ⟨SimpleGraph.Coloring.mk (fun w => if hw : w = v then col else c' ⟨w, hw⟩) ?_⟩
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (H.ne_of_adj hab).symm
          simp only [↓reduceDIte, hb]
          intro heq
          apply hcol; rw [heq]
          exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · by_cases hb : b = v
          · subst hb
            simp only [ha, ↓reduceDIte]
            intro heq
            apply hcol; rw [← heq]
            exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact c'.valid hab
    exact hnot4 (hgreedy (Fintype.card V) V G rfl hdeg3)
  · -- ∃ v with d(v) ≥ 4; remove N(v) ∪ {v}, leaving ≤ 10 vertices, which is 3-colorable!
    push Not at hdeg3
    obtain ⟨v, hv4⟩ := hdeg3
    let N : Finset V := Finset.univ.filter (G.Adj v)
    let U : Finset V := (Finset.univ \ N).erase v
    have hv_notN : v ∉ N := by simp [N]
    have hcard_U : #U ≤ 10 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      rw [Finset.card_univ] at h1
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notN⟩)]
      change 3 < #N at hv4
      omega
    have hTF_U : (G.induce (U : Set V)).CliqueFree 3 := by
      intro s hs
      apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
      refine ⟨?_, by simp [hs.2]⟩
      intro a ha b hb hab
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
    obtain ⟨cU⟩ := tf_le_ten_colorable_three (Fintype.card (U : Set V))
      (by
        have hEq : Fintype.card (U : Set V) = #U := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        omega) (U : Set V) (G.induce (U : Set V)) rfl hTF_U
    apply hnot4
    refine ⟨SimpleGraph.Coloring.mk (fun w =>
      if w ∈ N then 3
      else if hw : w ∈ U then Fin.castLE (by omega : 3 ≤ 4) (cU ⟨w, hw⟩)
      else 0) ?_⟩
    intro a b hab
    by_cases haN : a ∈ N
    · by_cases hbN : b ∈ N
      · exact False.elim (not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp haN).2 hab
          (Finset.mem_filter.mp hbN).2)
      · simp only [haN, ↓reduceIte, hbN]
        by_cases hbU : b ∈ U
        · simp only [hbU, ↓reduceDIte]
          have hlt3 : (cU ⟨b, hbU⟩).1 < 3 := (cU ⟨b, hbU⟩).2
          intro heq
          have hval : (3 : ℕ) = (cU ⟨b, hbU⟩).1 := congrArg Fin.val heq
          omega
        · simp only [hbU, ↓reduceDIte]; decide
    · by_cases hbN : b ∈ N
      · simp only [haN, ↓reduceIte, hbN]
        by_cases haU : a ∈ U
        · simp only [haU, ↓reduceDIte]
          have hlt3 : (cU ⟨a, haU⟩).1 < 3 := (cU ⟨a, haU⟩).2
          intro heq
          have hval : (cU ⟨a, haU⟩).1 = 3 := congrArg Fin.val heq
          omega
        · simp only [haU, ↓reduceDIte]; decide
      · have hav : a ≠ v := fun h => hbN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hab⟩)
        have hbv : b ≠ v := fun h => haN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hab.symm⟩)
        have haU : a ∈ U := Finset.mem_erase.mpr ⟨hav, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haN⟩⟩
        have hbU : b ∈ U := Finset.mem_erase.mpr ⟨hbv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbN⟩⟩
        simp only [haN, hbN, ↓reduceIte, haU, hbU, ↓reduceDIte]
        intro heq
        exact cU.valid (show (G.induce (U : Set V)).Adj ⟨a, haU⟩ ⟨b, hbU⟩ from hab)
          (Fin.ext (by simpa using congrArg Fin.val heq))

/-- If `G[R]` is not 3-colorable and `2 * |R| ≤ n`, then `11 ≤ |R|` and `22 ≤ n`. -/
lemma caseA_non3col_R_card_ge_22 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (R : Set V)
    (hR3 : ¬ (G.induce R).Colorable 3) (h2R : 2 * R.ncard ≤ Fintype.card V) :
    11 ≤ R.ncard ∧ 22 ≤ Fintype.card V := by
  classical
  have hTF_R : (G.induce R).CliqueFree 3 := by
    intro s hs
    apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
    refine ⟨?_, by simp [hs.2]⟩
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
  have hR_ge11 : 11 ≤ R.ncard := by
    by_contra hlt
    push Not at hlt
    have hcard_R : Fintype.card R ≤ 10 := by
      have : R.ncard = Fintype.card R := by
        have hRf : R = ((Finset.univ.filter (· ∈ R) : Finset V) : Set V) := by ext x; simp
        conv_lhs => rw [hRf, Set.ncard_coe_finset]
        exact (Fintype.card_subtype (· ∈ R)).symm
      omega
    exact hR3 (tf_le_ten_colorable_three (Fintype.card R) hcard_R R (G.induce R) rfl hTF_R)
  exact ⟨hR_ge11, by omega⟩

/-- Every non-bipartite triangle-free graph has at least 5 vertices and at least 5 edges. -/
lemma non_bipartite_tf_card_edges_ge_five {W : Type} [Fintype W] (H : SimpleGraph W)
    (hTF : H.CliqueFree 3) (hnb : ¬ H.Colorable 2) :
    5 ≤ Fintype.card W ∧ 5 ≤ H.edgeSet.ncard := by
  classical
  have hex_odd : ∃ L, Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L)) := by
    by_contra hno
    exact hnb (colorable2_of_no_odd_cycle H fun L hodd ⟨f, hf⟩ => hno ⟨L, hodd, f, hf⟩)
  let P : ℕ → Prop := fun L => Odd L ∧ ∃ f : ℕ → W, ∀ i < L, H.Adj (f i) (f ((i + 1) % L))
  have hexP : ∃ L, P L := hex_odd
  let L := Nat.find hexP
  have hPL : P L := Nat.find_spec hexP
  have hminL : ∀ L' < L, ¬ P L' := fun L' hlt => Nat.find_min hexP hlt
  obtain ⟨hoddL, f, hf⟩ := hPL
  have hL_ne1 : L ≠ 1 := by
    intro h1; rw [h1] at hf
    have := hf 0 (by omega)
    simp at this
  have hL_ne3 : L ≠ 3 := by
    intro h3; rw [h3] at hf
    have h01 := hf 0 (by omega)
    have h12 := hf 1 (by omega)
    have h20 := hf 2 (by omega)
    simp only [Nat.mod_eq_of_lt (by omega : 1 < 3), Nat.mod_eq_of_lt (by omega : 2 < 3),
      Nat.mod_self] at h01 h12 h20
    exact not_adj_of_cliqueFree_three hTF h01 h12 h20.symm
  have hL_ge5 : 5 ≤ L := by rcases hoddL with ⟨m, hm⟩; omega
  have hf_inj : ∀ i < L, ∀ j < L, i < j → f i ≠ f j := by
    intro i hi j hj hij heq
    by_cases hpar : Odd (j - i)
    · apply hminL (j - i) (by omega)
      refine ⟨hpar, fun k => f (i + k), fun k hk => ?_⟩
      dsimp only
      by_cases hlast : k + 1 < j - i
      · rw [Nat.mod_eq_of_lt hlast]
        have hstep := hf (i + k) (by omega)
        rw [Nat.mod_eq_of_lt (by omega : i + k + 1 < L)] at hstep
        simpa [Nat.add_assoc] using hstep
      · have hk_eq : k + 1 = j - i := by omega
        rw [hk_eq, Nat.mod_self, Nat.add_zero, heq]
        have hstep := hf (i + k) (by omega)
        rw [Nat.mod_eq_of_lt (by omega : i + k + 1 < L)] at hstep
        have : i + k + 1 = j := by omega
        rwa [this] at hstep
    · have hodd2 : Odd (L - (j - i)) := by
        rcases hoddL with ⟨m, hm⟩
        have heven : Even (j - i) := Nat.not_odd_iff_even.mp hpar
        rcases heven with ⟨r, hr⟩
        exact ⟨m - r, by omega⟩
      apply hminL (L - (j - i)) (by omega)
      refine ⟨hodd2, fun k => if k < L - j then f (j + k) else f (k - (L - j)), fun k hk => ?_⟩
      dsimp only
      by_cases h1 : k + 1 < L - j
      · have hk1 : k < L - j := by omega
        rw [Nat.mod_eq_of_lt (by omega : k + 1 < L - (j - i)), if_pos hk1, if_pos h1]
        have hstep := hf (j + k) (by omega)
        rw [Nat.mod_eq_of_lt (by omega : j + k + 1 < L)] at hstep
        simpa [Nat.add_assoc] using hstep
      · by_cases h2 : k < L - j
        · have hk_eq : k + 1 = L - j := by omega
          have hjk : j + k = L - 1 := by omega
          have hstep := hf (L - 1) (by omega)
          have hmodL : (L - 1 + 1) % L = 0 := by
            have : L - 1 + 1 = L := by omega
            rw [this, Nat.mod_self]
          rw [hmodL] at hstep
          by_cases hi0 : i = 0
          · have hM_eq : k + 1 = L - (j - i) := by omega
            rw [hM_eq, Nat.mod_self, if_pos h2, if_pos (by omega : 0 < L - j), hjk, Nat.add_zero, ← heq, hi0]
            exact hstep
          · rw [Nat.mod_eq_of_lt (by omega : k + 1 < L - (j - i)), if_pos h2, if_neg (by omega : ¬ k + 1 < L - j), hjk]
            have : k + 1 - (L - j) = 0 := by omega
            rw [this]; exact hstep
        · by_cases h3 : k + 1 < L - (j - i)
          · rw [Nat.mod_eq_of_lt h3, if_neg h2, if_neg h1]
            have hstep := hf (k - (L - j)) (by omega)
            rw [Nat.mod_eq_of_lt (by omega : k - (L - j) + 1 < L)] at hstep
            have : k + 1 - (L - j) = k - (L - j) + 1 := by omega
            rw [this]; exact hstep
          · have hk_eq : k + 1 = L - (j - i) := by omega
            rw [hk_eq, Nat.mod_self, if_neg h2, if_pos (by omega : 0 < L - j), Nat.add_zero, ← heq]
            have hstep := hf (k - (L - j)) (by omega)
            rw [Nat.mod_eq_of_lt (by omega : k - (L - j) + 1 < L)] at hstep
            have : k - (L - j) + 1 = i := by omega
            rwa [this] at hstep
  have hf_inj_fin : Function.Injective (fun k : Fin L => f k.val) := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact absurd hab (hf_inj a.val a.isLt b.val b.isLt h)
    · exact Fin.ext h
    · exact absurd hab.symm (hf_inj b.val b.isLt a.val a.isLt h)
  have hcardW : 5 ≤ Fintype.card W := by
    have hle : L ≤ Fintype.card W := by
      have := Fintype.card_le_of_injective _ hf_inj_fin
      simpa using this
    omega
  have hedge_inj : Function.Injective (fun k : Fin L => s(f k.val, f ((k.val + 1) % L))) := by
    intro a b hab
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hf_inj_fin h1
    · have ha1 : (⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = b := hf_inj_fin h2
      have hb1 : (⟨(b.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a := hf_inj_fin h1.symm
      have hva : (a.val + 1) % L = b.val := congrArg Fin.val ha1
      have hvb : (b.val + 1) % L = a.val := congrArg Fin.val hb1
      by_cases ha : a.val + 1 < L
      · rw [Nat.mod_eq_of_lt ha] at hva
        by_cases hb : b.val + 1 < L
        · rw [Nat.mod_eq_of_lt hb] at hvb; omega
        · have : b.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hvb; omega
      · have : a.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hva
        by_cases hb : b.val + 1 < L
        · rw [Nat.mod_eq_of_lt hb] at hvb; omega
        · have : b.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hvb; omega
  have hedgeW : 5 ≤ H.edgeSet.ncard := by
    let emb : Fin L ↪ Sym2 W := ⟨fun k => s(f k.val, f ((k.val + 1) % L)), hedge_inj⟩
    let S : Finset (Sym2 W) := Finset.univ.map emb
    have hS_sub : (S : Set (Sym2 W)) ⊆ H.edgeSet := by
      intro e he
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨k, _, rfl⟩
      exact hf k.val k.isLt
    have hS_card : S.card = L := by simp [S]
    have hle : L ≤ H.edgeSet.ncard := by
      rw [← hS_card, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hS_sub (Set.toFinite _)
    omega
  exact ⟨hcardW, hedgeW⟩

/-- If a vertex pair `(u, w)` with `n ≤ 2 * |N(u) ∪ N(w)|` has a 3-colorable complement `G[R]`,
then `G` is 5-colorable and admits a 5-coloring with two color classes summing to `≥ n / 2`. -/
lemma caseA_R_colorable3_col5 {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hR3 : (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3) :
    G.Colorable 5 ∧
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      Fintype.card V ≤
        2 * ((Finset.univ.filter (fun v => c v = i0)).card +
             (Finset.univ.filter (fun v => c v = j0)).card)) := by
  classical
  obtain ⟨cR⟩ := hR3
  let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
  let c : V → Fin 5 := fun z =>
    if G.Adj u z then 0
    else if G.Adj w z then 1
    else if hz : z ∈ R then
      match cR ⟨z, hz⟩ with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => 3
      | ⟨2, _⟩ => 4
    else 2
  have hc_valid : ∀ {a b : V}, G.Adj a b → c a ≠ c b := by
    intro a b hab
    dsimp only [c]
    by_cases hua : G.Adj u a
    · by_cases hub : G.Adj u b
      · exact False.elim (not_adj_of_cliqueFree_three hTF hua hab hub)
      · by_cases hwb : G.Adj w b
        · simp [hua, hub, hwb]
        · have hbR : b ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hub, hwb]
          simp only [hua, ↓reduceIte, hub, hwb, hbR, ↓reduceDIte]
          generalize cR ⟨b, hbR⟩ = k; fin_cases k <;> decide
    · by_cases hwa : G.Adj w a
      · by_cases hub : G.Adj u b
        · simp [hua, hwa, hub]
        · by_cases hwb : G.Adj w b
          · exact False.elim (not_adj_of_cliqueFree_three hTF hwa hab hwb)
          · have hbR : b ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hub, hwb]
            simp only [hua, ↓reduceIte, hwa, hub, hwb, hbR, ↓reduceDIte]
            generalize cR ⟨b, hbR⟩ = k; fin_cases k <;> decide
      · have haR : a ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hua, hwa]
        by_cases hub : G.Adj u b
        · simp only [hua, ↓reduceIte, hwa, haR, ↓reduceDIte, hub]
          generalize cR ⟨a, haR⟩ = k; fin_cases k <;> decide
        · by_cases hwb : G.Adj w b
          · simp only [hua, ↓reduceIte, hwa, haR, ↓reduceDIte, hub, hwb]
            generalize cR ⟨a, haR⟩ = k; fin_cases k <;> decide
          · have hbR : b ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hub, hwb]
            simp only [hua, ↓reduceIte, hwa, haR, ↓reduceDIte, hub, hwb, hbR]
            have hne : cR ⟨a, haR⟩ ≠ cR ⟨b, hbR⟩ := cR.valid hab
            revert hne
            generalize cR ⟨a, haR⟩ = ka; generalize cR ⟨b, hbR⟩ = kb
            fin_cases ka <;> fin_cases kb <;> decide
  let col5 : G.Coloring (Fin 5) := SimpleGraph.Coloring.mk c hc_valid
  have hcol5_eq : ∀ z : V, col5 z = c z := fun _ => rfl
  have h01_eq : (Finset.univ.filter (fun z => col5 z = 0)).card +
      (Finset.univ.filter (fun z => col5 z = 1)).card =
      (G.neighborSet u ∪ G.neighborSet w).ncard := by
    let C0 : Finset V := Finset.univ.filter (fun z => col5 z = 0)
    let C1 : Finset V := Finset.univ.filter (fun z => col5 z = 1)
    have hdisj : Disjoint C0 C1 := by
      rw [Finset.disjoint_left]; intro z h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact absurd e1 (by decide)
    have hunion : ((C0 ∪ C1 : Finset V) : Set V) = G.neighborSet u ∪ G.neighborSet w := by
      ext z
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, C0, C1, Finset.mem_filter,
        Finset.mem_univ, true_and, SimpleGraph.mem_neighborSet, hcol5_eq]
      constructor
      · rintro (h0 | h1)
        · by_cases hu : G.Adj u z
          · exact Or.inl hu
          · by_cases hw : G.Adj w z
            · exact Or.inr hw
            · have hzR : z ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hu, hw]
              dsimp only [c] at h0
              simp only [hu, hw, ↓reduceIte, hzR, ↓reduceDIte] at h0
              exfalso; revert h0; generalize cR ⟨z, hzR⟩ = k; fin_cases k <;> decide
        · by_cases hu : G.Adj u z
          · exact Or.inl hu
          · by_cases hw : G.Adj w z
            · exact Or.inr hw
            · have hzR : z ∈ R := by simp [R, SimpleGraph.mem_neighborSet, hu, hw]
              dsimp only [c] at h1
              simp only [hu, hw, ↓reduceIte, hzR, ↓reduceDIte] at h1
              exfalso; revert h1; generalize cR ⟨z, hzR⟩ = k; fin_cases k <;> decide
      · rintro (hu | hw)
        · left; dsimp only [c]; simp [hu]
        · by_cases hu : G.Adj u z
          · left; dsimp only [c]; simp [hu]
          · right; dsimp only [c]; simp [hu, hw]
    rw [← Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset, hunion]
  refine ⟨⟨col5⟩, ⟨col5, 0, 1, by decide, ?_⟩⟩
  rw [h01_eq]; exact hcov

end Helpers

/- ## Section 6: Main reduction theorem -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1.H3 := by
  intro hH1 hH2 hH3 hH4 V _ G hTF hn12 he_lo he_hi hD hα hIc hId hnc3 hnc5 hmin _hC4 _hC5 _h2K2 hCaseA hPair
  classical
  by_contra hNoHalf
  push Not at hNoHalf
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV => hNoHalf V' hV
  have hn_pos : 0 < Fintype.card V := by omega
  have hbipart : ∀ S : Set V, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * Fintype.card V :=
    fun S h2 => bipartite_card_lt_four_fifths G hα S h2
  by_cases hsub : ∀ x y : V, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V
  · obtain ⟨h2D, h8e, hα38, hdeg32, hsh_comp, hcaseA_sh⟩ :=
      subhalf_edge_H3_bounds G hTF hH he_lo hα hId hsub
    obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn12 he_lo h8e h2D hD
      hα38 hIc hId hbipart hdeg32 hnc3 hnc5 hmin
      (fun x y hxy => ⟨hsub x y hxy, hsh_comp x y hxy⟩) hCaseA
      (fun u w huw hnuw hcov => by
        obtain ⟨_, hR5, hA10, hB10, _, _, heAB50, hCAB, _, _, _, h4R⟩ :=
          caseA_H3_tight_bounds G hTF hH hα u w huw hnuw hcov
        obtain ⟨_, _, hpB, hpA⟩ := hPair u w huw hnuw hcov
        obtain ⟨hU16, hC7, hprod, heR11, _⟩ := hcaseA_sh u w huw hnuw hcov
        exact ⟨hU16, hC7, hA10, hB10, hR5, heAB50, hCAB, hpB, hpA, hprod, heR11, h4R⟩)
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  · push Not at hsub
    have hmax_he := exists_max_heavy_edge_H3 G hTF hH hα hsub
    by_cases h4 : G.Colorable 4
    · have hQ0 : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
          8 * (W.ncard : ℤ) ^ 2 - 4 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
            50 * ((G.induce W).edgeSet.ncard : ℤ) :=
        fun W hW => four_color_subset_Q0_set G hn_pos hH h4 W hW
      have hQ3 : ∀ W : Set V, (G.induce W).Colorable 3 → Fintype.card V ≤ 2 * W.ncard →
          48 * (W.ncard : ℤ) ^ 2 - 34 * (W.ncard : ℤ) * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
            200 * ((G.induce W).edgeSet.ncard : ℤ) ∧
          22 * (W.ncard : ℤ) * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
            100 * ((G.induce W).edgeSet.ncard : ℤ) := fun W hW3 hW =>
        let hf := three_color_subset_floors G W hW3 hn_pos hH hα hW
        ⟨hf.2.1, hf.2.2⟩
      obtain ⟨he11196, hs4⟩ := sorted_four_coloring_H3 G hn_pos hH hα h4 hnc3
      have hs4' : ∃ c : G.Coloring (Fin 4),
          let C : Fin 4 → Set V := fun i => {v | c v = i}
          let n := Fintype.card V
          (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
          0 < (C 3).ncard ∧ n ≤ 2 * ((C 0).ncard + (C 1).ncard) ∧
          ((2 * ((C 1).ncard + (C 2).ncard) ≤ n ∧ 29 * n ^ 2 < 250 * G.edgeSet.ncard) ∨
            n < 2 * ((C 1).ncard + (C 2).ncard)) := by
        rcases hs4 with ⟨c, h1, h2, h3, h4c, h5, _, h7⟩
        refine ⟨c, h1, h2, h3, h4c, h5, ?_⟩
        rcases h7 with ⟨ha, hb, _⟩ | ⟨hc, _⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr hc
      have hmax_h2 : ∃ x y : V, G.Adj x y ∧
          Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
          (∀ a b : V, G.Adj a b →
            (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤
              (G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
          (∑ v, (G.neighborSet v).ncard ^ 2) ≤
            ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * G.edgeSet.ncard ∧
          2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ^ 2 <
            25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard ∧
          (G.neighborSet y).ncard * Fintype.card V ^ 2 <
            25 * (Fintype.card V - 2 * (G.neighborSet x).ncard) *
              (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard ∧
          (G.neighborSet x).ncard * Fintype.card V ^ 2 <
            25 * (Fintype.card V - 2 * (G.neighborSet y).ncard) *
              (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard := by
        rcases hmax_he with ⟨x, y, h1, h2, _, h4', h5, _, _, _, h9, h10, h11⟩
        exact ⟨x, y, h1, h2, h4', h5, h9, h10, h11⟩
      obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn12 he11196 he_hi hD
        (fun I hI => ⟨hα I hI, hIc I hI, hId I hI⟩)
        (fun W hW => ⟨hQ0 W hW, fun hW3 => hQ3 W hW3 hW⟩)
        h4 hnc3 hs4' hmin hmax_h2 hCaseA
        (fun u w huw hnuw hcov => by
          obtain ⟨_, _, _, _, h8C, _, heAB50, hCAB, _, _, _, h4R⟩ :=
            caseA_H3_tight_bounds G hTF hH hα u w huw hnuw hcov
          obtain ⟨_, heRpos, _, _⟩ := hPair u w huw hnuw hcov
          exact ⟨h8C, heRpos, heAB50, hCAB, h4R⟩)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · have hn16 : 16 ≤ Fintype.card V := non_four_colorable_card_ge_sixteen G hTF h4
      have hR_nb : ∀ u w : V, ¬ (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 2 :=
        fun u w hRb => h4 (caseA_R_bipartite_colorable4 G hTF u w hRb)
      have hR_ge5 : ∀ u w : V,
          5 ≤ (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard ∧
          5 ≤ (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard := by
        intro u w
        let R : Set V := (G.neighborSet u ∪ G.neighborSet w)ᶜ
        have hTF_R : (G.induce R).CliqueFree 3 := by
          intro s hs
          apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
          refine ⟨?_, by simp [hs.2]⟩
          intro a ha b hb hab
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
        have h5 := non_bipartite_tf_card_edges_ge_five (G.induce R) hTF_R (hR_nb u w)
        have hcardR : R.ncard = Fintype.card R := by
          have hRf : R = ((Finset.univ.filter (· ∈ R) : Finset V) : Set V) := by ext x; simp
          conv_lhs => rw [hRf, Set.ncard_coe_finset]
          exact (Fintype.card_subtype (· ∈ R)).symm
        exact ⟨show 5 ≤ R.ncard from hcardR.symm ▸ h5.1, h5.2⟩
      have hmax_he' : ∃ x y : V, G.Adj x y ∧
          Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
          5 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < 4 * Fintype.card V ∧
          (∀ a b : V, G.Adj a b →
            (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤
              (G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
          (∑ v, (G.neighborSet v).ncard ^ 2) ≤
            ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * G.edgeSet.ncard ∧
          (∀ a : V, G.Adj x a → (G.neighborSet a).ncard ≤ (G.neighborSet y).ncard) ∧
          (∀ b : V, G.Adj y b → (G.neighborSet b).ncard ≤ (G.neighborSet x).ncard) ∧
          Fintype.card V ^ 2 < 50 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard ∧
          2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ^ 2 <
            25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard := by
        rcases hmax_he with ⟨x, y, h1, h2, h3, h4', h5, h6, h7, h8, h9, _, _⟩
        exact ⟨x, y, h1, h2, h3, h4', h5, h6, h7, h8, h9⟩
      by_cases hR3_ex : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
          Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
          (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3
      · obtain ⟨u0, w0, _, _, hcov0, hR30⟩ := id hR3_ex
        obtain ⟨hcol5, hpair5⟩ := caseA_R_colorable3_col5 G hTF u0 w0 hcov0 hR30
        have hmax_h3 : ∃ x y : V, G.Adj x y ∧
            Fintype.card V < 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
            (∀ a b : V, G.Adj a b →
              (G.neighborSet a).ncard + (G.neighborSet b).ncard ≤
                (G.neighborSet x).ncard + (G.neighborSet y).ncard) ∧
            (∑ v, (G.neighborSet v).ncard ^ 2) ≤
              ((G.neighborSet x).ncard + (G.neighborSet y).ncard) * G.edgeSet.ncard ∧
            2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ^ 2 <
              25 * (G.induce (G.neighborSet x ∪ G.neighborSet y)).edgeSet.ncard := by
          rcases hmax_he' with ⟨x, y, h1, h2, _, h4', h5, _, _, _, h9⟩
          exact ⟨x, y, h1, h2, h4', h5, h9⟩
        obtain ⟨V', hV1, hV2⟩ := hH3 V G hTF hn16 he_lo he_hi hD
          (fun I hI => ⟨hα I hI, hIc I hI, hId I hI⟩)
          hcol5 h4 hpair5 hnc5 hmin hmax_h3 hR3_ex
          (fun u w huw hnuw hcov => by
            obtain ⟨_, _, _, _, h8C, _, heAB50, hCAB, _, _, _, h4R⟩ :=
              caseA_H3_tight_bounds G hTF hH hα u w huw hnuw hcov
            obtain ⟨_, _, hpB, hpA⟩ := hPair u w huw hnuw hcov
            obtain ⟨hR5c, hR5e⟩ := hR_ge5 u w
            exact ⟨h8C, hR_nb u w, hR5c, hR5e, heAB50, hCAB, hpB, hpA, h4R⟩)
        exact absurd hV2 (not_le.mpr (hH V' hV1))
      · push Not at hR3_ex
        obtain ⟨u0, w0, huw0, hnuw0, hcov0⟩ := id hCaseA
        have h2R0 : 2 * (G.neighborSet u0 ∪ G.neighborSet w0)ᶜ.ncard ≤ Fintype.card V := by
          have hcomp := Set.ncard_add_ncard_compl (G.neighborSet u0 ∪ G.neighborSet w0)
          rw [Nat.card_eq_fintype_card] at hcomp; omega
        have hn22 : 22 ≤ Fintype.card V :=
          (caseA_non3col_R_card_ge_22 G hTF _ (hR3_ex u0 w0 huw0 hnuw0 hcov0) h2R0).2
        obtain ⟨V', hV1, hV2⟩ := hH4 V G hTF hn22 he_lo he_hi hD hα hIc hId hbipart
          h4 hnc5 hmin hmax_he' hCaseA
          (fun u w huw hnuw hcov => by
            obtain ⟨hU5, hR5, hA10, hB10, h8C, hC218, heAB50, hCAB, _, _, _, h4R⟩ :=
              caseA_H3_tight_bounds G hTF hH hα u w huw hnuw hcov
            obtain ⟨_, _, hpB, hpA⟩ := hPair u w huw hnuw hcov
            obtain ⟨_, hR5e⟩ := hR_ge5 u w
            have h2R : 2 * (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard ≤ Fintype.card V := by
              have hcomp := Set.ncard_add_ncard_compl (G.neighborSet u ∪ G.neighborSet w)
              rw [Nat.card_eq_fintype_card] at hcomp; omega
            have hR11 := (caseA_non3col_R_card_ge_22 G hTF _ (hR3_ex u w huw hnuw hcov) h2R).1
            exact ⟨hU5, hR5, hA10, hB10, h8C, hC218, hR3_ex u w huw hnuw hcov, hR11, hR5e,
              heAB50, hCAB, hpB, hpA, h4R⟩)
        exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1
