import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1
import Mathlib.Tactic

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H1

/-!
# Erdős 128, All-Sub-Half-Edges Case A (`H3.R1.H3.R1.H1`):
# Sharp `9n < 50|A|, 50|B|`, AM-GM `2n^2 < 25(n - |U| - |C|)^2`,
# Chromatic 4-Way Split (`4-Col 4A`, `4-Col 4B`, `5-Col Non-4-Col`, `Deep Non-4-Col 22 ≤ n`),
# and Upgraded Residual Edge Floors (`696n^2 < 100000·e(R)`, `11n^2 < 1000·e(R)`)

Directly inside this reduction (all finite `n ≥ 12`, zero `sorry`, standard axioms only), we prove:
1. **Universal sub-half Case A tightening**:
   For every Case A pair `(u, w)` in `H1`, `9 * n < 50 * |A|`, `9 * n < 50 * |B|`,
   `9 * n < 50 * d(u)`, `9 * n < 50 * d(w)`, and `2 * n^2 < 25 * (n - |U| - |C|)^2`.
2. **4-colorable Case 4A (`H1`)**:
   Closes `(1/9, 0.11196]` (`11196 * n^2 < 100000 * e`), upgrades the residual floor to
   `696 * n^2 < 100000 * e(G[R])`, supplies `Q0` and `Q3a`/`Q3b`, and proves
   `4 * |C_3| < n`, `n < 4 * |C_0|`, `n < 4 * |C_1|`, `n < 10 * |C_2|`, and
   `3 * n^3 * (n - |C_3|) < 25 * (n - 2 * |C_3|) * (n + 2 * |C_3|) * e`.
3. **4-colorable Case 4B (`H2`)**:
   Closes `(1/9, 0.116]` (`29 * n^2 < 250 * e`, trapping `e/n^2 ∈ (0.116, 0.125]`), nearly doubles
   the residual floor to `11 * n^2 < 1000 * e(G[R])`, and proves
   `50 * |C_0|^2 + 4 * n^2 < 29 * |C_0| * n`, `1000 * |C_0| < 355 * n`, `29 * n < 200 * |C_3|`,
   and `4 * |C_2| ≤ n`.
4. **Non-4-colorable split (`H3`, `H4`)**:
   Proves `16 ≤ n`, `¬ (G.induce R).Colorable 2`, `5 ≤ |R| ∧ 5 ≤ e(G[R])`, splits into
   pair-covering 5-colorable (`H3`, `∃` 3-colorable `G[R]`) vs deep non-4-colorable (`H4`,
   `22 ≤ n`, `∀` Case A pairs `¬ (G.induce R).Colorable 3 ∧ 11 ≤ |R|`).
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1

/-- `H1`: All-sub-half-edges 4-colorable Case 4A (`11196·n^2 < 100000·e`, `8·e ≤ n^2`,
`696·n^2 < 100000·e(G[R])`, `9·n < 50·|A|, 50·|B|`, `Q0`, `Q3a`/`Q3b`, sorted 4-coloring). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → 11196 * n ^ 2 < 100000 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ v, 25 * d v < 8 * n) →
    (∀ W : Set V, n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      (8 * w ^ 2 - 4 * w * n + (n : ℤ) ^ 2 < 50 * (eW W : ℤ)) ∧
      ((G.induce W).Colorable 3 →
        48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
        22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ))) →
    G.Colorable 4 → ¬ G.Colorable 3 →
    (∃ c : G.Coloring (Fin 4), let C : Fin 4 → Set V := fun i => {v | c v = i}
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      0 < (C 3).ncard ∧ 4 * (C 3).ncard < n ∧ n < 4 * (C 1).ncard ∧ n < 10 * (C 2).ncard ∧
      n < 2 * ((C 1).ncard + (C 2).ncard) ∧
      3 * n ^ 3 * (n - (C 3).ncard) < 25 * (n - 2 * (C 3).ncard) * (n + 2 * (C 3).ncard) * e) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      25 * (N u ∪ N w).ncard < 16 * n ∧ 50 * C.ncard < 7 * n ∧
      9 * n < 50 * A.ncard ∧ 9 * n < 50 * B.ncard ∧
      2 * n ^ 2 < 25 * (n - (N u ∪ N w).ncard - C.ncard) ^ 2 ∧
      696 * n ^ 2 < 100000 * eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H2`: All-sub-half-edges 4-colorable Case 4B (`29·n^2 < 250·e`, `8·e ≤ n^2`,
`11·n^2 < 1000·e(G[R])`, `50·|C_0|^2 + 4·n^2 < 29·|C_0|·n`, `1000·|C_0| < 355·n`, `29·n < 200·|C_3|`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n → 29 * n ^ 2 < 250 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ v, 25 * d v < 8 * n) →
    (∀ W : Set V, n ≤ 2 * W.ncard → let w : ℤ := W.ncard
      (8 * w ^ 2 - 4 * w * n + (n : ℤ) ^ 2 < 50 * (eW W : ℤ)) ∧
      ((G.induce W).Colorable 3 →
        48 * w ^ 2 - 34 * w * n + 9 * (n : ℤ) ^ 2 < 200 * (eW W : ℤ) ∧
        22 * w * n - 11 * (n : ℤ) ^ 2 < 100 * (eW W : ℤ))) →
    G.Colorable 4 → ¬ G.Colorable 3 →
    (∃ c : G.Coloring (Fin 4), let C : Fin 4 → Set V := fun i => {v | c v = i}
      (C 3).ncard ≤ (C 2).ncard ∧ (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      2 * ((C 1).ncard + (C 2).ncard) ≤ n ∧ 4 * (C 2).ncard ≤ n ∧
      50 * (C 0).ncard ^ 2 + 4 * n ^ 2 < 29 * (C 0).ncard * n ∧
      1000 * (C 0).ncard < 355 * n ∧ 29 * n < 200 * (C 3).ncard) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      25 * (N u ∪ N w).ncard < 16 * n ∧ 50 * C.ncard < 7 * n ∧
      9 * n < 50 * A.ncard ∧ 9 * n < 50 * B.ncard ∧
      2 * n ^ 2 < 25 * (n - (N u ∪ N w).ncard - C.ncard) ^ 2 ∧
      11 * n ^ 2 < 1000 * eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H3`: All-sub-half-edges 5-colorable non-4-colorable Case A (`16 ≤ n`, `G.Colorable 5`,
pair-covering 5-coloring witness, `9·n < 50·|A|, 50·|B|`, `¬ (G.induce R).Colorable 2`, `5 ≤ |R| ∧ 5 ≤ e(G[R])`). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 16 ≤ n → n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ v, 25 * d v < 8 * n) →
    G.Colorable 5 → ¬ G.Colorable 4 →
    (∃ (c : G.Coloring (Fin 5)) (i0 j0 : Fin 5), i0 ≠ j0 ∧
      n ≤ 2 * ((Finset.univ.filter (fun v => c v = i0)).card +
               (Finset.univ.filter (fun v => c v = j0)).card)) →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ (G.induce (N u ∪ N w)ᶜ).Colorable 3) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      25 * (N u ∪ N w).ncard < 16 * n ∧ 50 * C.ncard < 7 * n ∧
      9 * n < 50 * A.ncard ∧ 9 * n < 50 * B.ncard ∧
      2 * n ^ 2 < 25 * (n - (N u ∪ N w).ncard - C.ncard) ^ 2 ∧
      ¬ (G.induce R).Colorable 2 ∧ 5 ≤ R.ncard ∧ 5 ≤ eW R ∧
      11 * n ^ 2 < 1800 * eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- `H4`: All-sub-half-edges deep non-4-colorable Case A (`22 ≤ n`, `∀` Case A pairs
`¬ (G.induce R).Colorable 3 ∧ 11 ≤ |R| ∧ 5 ≤ e(G[R])`, `9·n < 50·|A|, 50·|B|`). -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ v, 25 * d v < 8 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      25 * (N u ∪ N w).ncard < 16 * n ∧ 50 * C.ncard < 7 * n ∧
      9 * n < 50 * A.ncard ∧ 9 * n < 50 * B.ncard ∧
      2 * n ^ 2 < 25 * (n - (N u ∪ N w).ncard - C.ncard) ^ 2 ∧
      ¬ (G.induce R).Colorable 3 ∧ 11 ≤ R.ncard ∧ 5 ≤ eW R ∧
      11 * n ^ 2 < 1800 * eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

section Helpers

private lemma color_class_sum_four {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : G.Coloring (Fin 4)) :
    let C : Fin 4 → Set V := fun i => {v : V | c v = i}
    (C 0).ncard + (C 1).ncard + (C 2).ncard + (C 3).ncard = Fintype.card V := by
  dsimp only
  let Cf : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  have hnc : ∀ i : Fin 4, ({v : V | c v = i} : Set V).ncard = #(Cf i) := by
    intro i
    have hset : ({v : V | c v = i} : Set V) = (Cf i : Set V) := by ext v; simp [Cf]
    rw [hset, Set.ncard_coe_finset]
  simp_rw [hnc]
  have hsum : (∑ i : Fin 4, #(Cf i)) = Fintype.card V := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun v : V => c v)
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ => Finset.mem_univ _)
    simpa [Cf] using h.symm
  rw [Fin.sum_univ_four] at hsum
  exact hsum

private lemma subhalf_pair_sharpen {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg32 : ∀ v : V, 25 * (G.neighborSet v).ncard < 8 * Fintype.card V)
    (u w : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard)
    (hprod : 2 * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * (G.neighborSet u).ncard) *
        (Fintype.card V - 2 * (G.neighborSet w).ncard)) :
    let n := Fintype.card V
    let A := G.neighborSet u \ G.neighborSet w
    let B := G.neighborSet w \ G.neighborSet u
    let C := G.neighborSet u ∩ G.neighborSet w
    let U := G.neighborSet u ∪ G.neighborSet w
    9 * n < 50 * A.ncard ∧ 9 * n < 50 * B.ncard ∧
    2 * n ^ 2 < 25 * (n - U.ncard - C.ncard) ^ 2 := by
  classical
  dsimp only
  set n := Fintype.card V
  let Nu : Finset V := Finset.univ.filter (G.Adj u)
  let Nw : Finset V := Finset.univ.filter (G.Adj w)
  have hNu_s : G.neighborSet u = (Nu : Set V) := by ext z; simp [Nu, SimpleGraph.mem_neighborSet]
  have hNw_s : G.neighborSet w = (Nw : Set V) := by ext z; simp [Nw, SimpleGraph.mem_neighborSet]
  have hA_s : G.neighborSet u \ G.neighborSet w = ((Nu \ Nw : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hB_s : G.neighborSet w \ G.neighborSet u = ((Nw \ Nu : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hC_s : G.neighborSet u ∩ G.neighborSet w = ((Nu ∩ Nw : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hU_s : G.neighborSet u ∪ G.neighborSet w = ((Nu ∪ Nw : Finset V) : Set V) := by
    ext z; simp [Nu, Nw, SimpleGraph.mem_neighborSet]
  have hNu_c : (G.neighborSet u).ncard = #Nu := by rw [hNu_s, Set.ncard_coe_finset]
  have hNw_c : (G.neighborSet w).ncard = #Nw := by rw [hNw_s, Set.ncard_coe_finset]
  have hA_c : (G.neighborSet u \ G.neighborSet w).ncard = #(Nu \ Nw) := by rw [hA_s, Set.ncard_coe_finset]
  have hB_c : (G.neighborSet w \ G.neighborSet u).ncard = #(Nw \ Nu) := by rw [hB_s, Set.ncard_coe_finset]
  have hC_c : (G.neighborSet u ∩ G.neighborSet w).ncard = #(Nu ∩ Nw) := by rw [hC_s, Set.ncard_coe_finset]
  have hU_c : (G.neighborSet u ∪ G.neighborSet w).ncard = #(Nu ∪ Nw) := by rw [hU_s, Set.ncard_coe_finset]
  have hdu : 25 * #Nu < 8 * n := by have := hdeg32 u; rwa [hNu_c] at this
  have hdw : 25 * #Nw < 8 * n := by have := hdeg32 w; rwa [hNw_c] at this
  have hcov' : n ≤ 2 * #(Nu ∪ Nw) := by rwa [hU_c] at hcov
  have hsum_UC : #(Nu ∪ Nw) + #(Nu ∩ Nw) = #Nu + #Nw := Finset.card_union_add_card_inter Nu Nw
  have hdisj_AC : Disjoint (Nu \ Nw) (Nu ∩ Nw) :=
    Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdisj_BC : Disjoint (Nw \ Nu) (Nu ∩ Nw) :=
    Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hA_eq : #(Nu \ Nw) + #(Nu ∩ Nw) = #Nu := by
    rw [← Finset.card_union_of_disjoint hdisj_AC]
    congr 1; ext z; simp; tauto
  have hB_eq : #(Nw \ Nu) + #(Nu ∩ Nw) = #Nw := by
    rw [← Finset.card_union_of_disjoint hdisj_BC]
    congr 1; ext z; simp; tauto
  have hA9 : 9 * n < 50 * #(Nu \ Nw) := by omega
  have hB9 : 9 * n < 50 * #(Nw \ Nu) := by omega
  have hprod' : 2 * n ^ 2 < 25 * (n - 2 * #Nu) * (n - 2 * #Nw) := by rwa [hNu_c, hNw_c] at hprod
  have hamgm : (n - 2 * #Nu) * (n - 2 * #Nw) ≤ (n - #(Nu ∪ Nw) - #(Nu ∩ Nw)) ^ 2 := by
    have hle_u : 2 * #Nu ≤ n := by omega
    have hle_w : 2 * #Nw ≤ n := by omega
    have hle_uc : #(Nu ∪ Nw) + #(Nu ∩ Nw) ≤ n := by omega
    have h1 : #(Nu ∪ Nw) ≤ n := by omega
    have h2 : #(Nu ∩ Nw) ≤ n - #(Nu ∪ Nw) := by omega
    zify [hle_u, hle_w, h1, h2]
    have hs : (#(Nu ∪ Nw) : ℤ) + (#(Nu ∩ Nw) : ℤ) = (#Nu : ℤ) + (#Nw : ℤ) := by exact_mod_cast hsum_UC
    nlinarith only [hs, sq_nonneg ((#Nu : ℤ) - (#Nw : ℤ))]
  have hamgm2 : 2 * n ^ 2 < 25 * (n - #(Nu ∪ Nw) - #(Nu ∩ Nw)) ^ 2 := by
    calc 2 * n ^ 2 < 25 * (n - 2 * #Nu) * (n - 2 * #Nw) := hprod'
      _ = 25 * ((n - 2 * #Nu) * (n - 2 * #Nw)) := by ring
      _ ≤ 25 * (n - #(Nu ∪ Nw) - #(Nu ∩ Nw)) ^ 2 := Nat.mul_le_mul_left 25 hamgm
  rw [hA_c, hB_c, hU_c, hC_c]
  exact ⟨hA9, hB9, hamgm2⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4
  intro V _ G
  dsimp only
  intro hTF hn12 he_lo h8e h2D _hD hα38 hIc hId _hbip hdeg32 hnc3 hnc5 _hmin hsubPair hCaseA hPair
  classical
  by_contra hNoHalf
  push Not at hNoHalf
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV => hNoHalf V' hV
  have hn_pos : 0 < Fintype.card V := by omega
  have hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V :=
    fun I hI => by have := hα38 I hI; omega
  have hsub : ∀ x y : V, G.Adj x y →
      2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) ≤ Fintype.card V :=
    fun x y hxy => (hsubPair x y hxy).1
  have hsh_all := subhalf_edge_H3_bounds G hTF hH he_lo hα hId hsub
  have h8_eR : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard →
      8 * (G.edgeSet.ncard +
        (G.induce (G.neighborSet u \ G.neighborSet w ∪ G.neighborSet w \ G.neighborSet u)).edgeSet.ncard) ≤
        8 * (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard + Fintype.card V ^ 2 :=
    fun u w huw hnuw hcov => (hsh_all.2.2.2.2.2 u w huw hnuw hcov).2.2.2.2
  by_cases h4 : G.Colorable 4
  · have hQ : ∀ W : Set V, Fintype.card V ≤ 2 * W.ncard →
        let w : ℤ := W.ncard
        (8 * w ^ 2 - 4 * w * (Fintype.card V : ℤ) + (Fintype.card V : ℤ) ^ 2 <
          50 * ((G.induce W).edgeSet.ncard : ℤ)) ∧
        ((G.induce W).Colorable 3 →
          48 * w ^ 2 - 34 * w * (Fintype.card V : ℤ) + 9 * (Fintype.card V : ℤ) ^ 2 <
            200 * ((G.induce W).edgeSet.ncard : ℤ) ∧
          22 * w * (Fintype.card V : ℤ) - 11 * (Fintype.card V : ℤ) ^ 2 <
            100 * ((G.induce W).edgeSet.ncard : ℤ)) := fun W hW =>
      ⟨four_color_subset_Q0_set G hn_pos hH h4 W hW,
       fun hW3 => let hf := three_color_subset_floors G W hW3 hn_pos hH hα hW; ⟨hf.2.1, hf.2.2⟩⟩
    obtain ⟨he11196, c, h32, h21, h10, hC3_pos, _h01_ge, hC_5lt, h4AB⟩ :=
      sorted_four_coloring_H3 G hn_pos hH hα h4 hnc3
    have hCsum := color_class_sum_four G c
    dsimp only at h32 h21 h10 hC3_pos hC_5lt hCsum h4AB
    rcases h4AB with ⟨h4B, he29, h4B_exact⟩ | ⟨h4A, h4A_exact⟩
    · -- Case 4B: `2 * (|C_1| + |C_2|) ≤ n`
      have hC0_quad : 50 * ({v | c v = 0} : Set V).ncard ^ 2 + 4 * Fintype.card V ^ 2 <
          29 * ({v | c v = 0} : Set V).ncard * Fintype.card V := by
        set n := Fintype.card V
        set c0 := ({v | c v = 0} : Set V).ncard
        have hc0_lt : 2 * c0 < n := by have := hC_5lt 0; omega
        have h1 : 8 * n ^ 3 * (n - c0) < 50 * c0 * (n - 2 * c0) * n ^ 2 := by
          calc 8 * n ^ 3 * (n - c0) = 8 * (n ^ 3 * (n - c0)) := by ring
            _ < 8 * (50 * c0 * (n - 2 * c0) * G.edgeSet.ncard) :=
                Nat.mul_lt_mul_of_pos_left h4B_exact (by decide)
            _ = 50 * c0 * (n - 2 * c0) * (8 * G.edgeSet.ncard) := by ring
            _ ≤ 50 * c0 * (n - 2 * c0) * n ^ 2 := Nat.mul_le_mul_left _ h8e
        have h2 : n ^ 2 * (8 * n * (n - c0)) < n ^ 2 * (50 * c0 * (n - 2 * c0)) := by
          calc n ^ 2 * (8 * n * (n - c0)) = 8 * n ^ 3 * (n - c0) := by ring
            _ < 50 * c0 * (n - 2 * c0) * n ^ 2 := h1
            _ = n ^ 2 * (50 * c0 * (n - 2 * c0)) := by ring
        have h3 := Nat.lt_of_mul_lt_mul_left h2
        zify [show c0 ≤ n by omega, show 2 * c0 ≤ n by omega] at h3
        have hid : 8 * (n : ℤ) * ((n : ℤ) - (c0 : ℤ)) - 50 * (c0 : ℤ) * ((n : ℤ) - 2 * (c0 : ℤ)) =
            2 * (50 * (c0 : ℤ) ^ 2 + 4 * (n : ℤ) ^ 2 - 29 * (c0 : ℤ) * (n : ℤ)) := by ring
        have h4z : 50 * (c0 : ℤ) ^ 2 + 4 * (n : ℤ) ^ 2 < 29 * (c0 : ℤ) * (n : ℤ) := by linarith
        exact_mod_cast h4z
      have hC0_355 : 1000 * ({v | c v = 0} : Set V).ncard < 355 * Fintype.card V := by
        set n := Fintype.card V
        set c0 := ({v | c v = 0} : Set V).ncard
        by_contra hge; push Not at hge
        have hge_z : (355 : ℤ) * (n : ℤ) ≤ 1000 * (c0 : ℤ) := by exact_mod_cast hge
        have hq_z : 50 * (c0 : ℤ) ^ 2 + 4 * (n : ℤ) ^ 2 < 29 * (c0 : ℤ) * (n : ℤ) := by exact_mod_cast hC0_quad
        have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
        have hprod_nn : (0 : ℤ) ≤ (1000 * (c0 : ℤ) - 355 * (n : ℤ)) * (1000 * (c0 : ℤ) - 225 * (n : ℤ)) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [hprod_nn, hq_z, hn_z]
      have hC3_29 : 29 * Fintype.card V < 200 * ({v | c v = 3} : Set V).ncard := by omega
      have hC2_4 : 4 * ({v | c v = 2} : Set V).ncard ≤ Fintype.card V := by omega
      obtain ⟨V', hV1, hV2⟩ := hH2 V G hTF hn12 he29 h8e h2D
        (fun I hI => ⟨hα38 I hI, hIc I hI, hId I hI⟩) hdeg32 hQ h4 hnc3
        ⟨c, h32, h21, h10, h4B, hC2_4, hC0_quad, hC0_355, hC3_29⟩ hsubPair hCaseA
        (fun u w huw hnuw hcov => by
          obtain ⟨hU16, hC7, _, _, _, heAB50, _, _, _, hprod, _, _⟩ := hPair u w huw hnuw hcov
          obtain ⟨hA9, hB9, hamgm⟩ := subhalf_pair_sharpen G hdeg32 u w hcov hprod
          have h8i := h8_eR u w huw hnuw hcov
          have heR_11 : 11 * Fintype.card V ^ 2 <
              1000 * (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard := by
            omega
          exact ⟨hU16, hC7, hA9, hB9, hamgm, heR_11, heAB50⟩)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · -- Case 4A: `n < 2 * (|C_1| + |C_2|)`
      have hC3_4 : 4 * ({v | c v = 3} : Set V).ncard < Fintype.card V := by omega
      have hC1_4 : Fintype.card V < 4 * ({v | c v = 1} : Set V).ncard := by omega
      have hC2_10 : Fintype.card V < 10 * ({v | c v = 2} : Set V).ncard := by
        have := hC_5lt 0; have := hC_5lt 1; omega
      obtain ⟨V', hV1, hV2⟩ := hH1 V G hTF hn12 he11196 h8e h2D
        (fun I hI => ⟨hα38 I hI, hIc I hI, hId I hI⟩) hdeg32 hQ h4 hnc3
        ⟨c, h32, h21, h10, hC3_pos, hC3_4, hC1_4, hC2_10, h4A, h4A_exact⟩ hsubPair hCaseA
        (fun u w huw hnuw hcov => by
          obtain ⟨hU16, hC7, _, _, _, heAB50, _, _, _, hprod, _, _⟩ := hPair u w huw hnuw hcov
          obtain ⟨hA9, hB9, hamgm⟩ := subhalf_pair_sharpen G hdeg32 u w hcov hprod
          have h8i := h8_eR u w huw hnuw hcov
          have heR_696 : 696 * Fintype.card V ^ 2 <
              100000 * (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).edgeSet.ncard := by
            omega
          exact ⟨hU16, hC7, hA9, hB9, hamgm, heR_696, heAB50⟩)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
  · -- Non-4-colorable branch
    have hn16 : 16 ≤ Fintype.card V := non_four_colorable_card_ge_sixteen G hTF h4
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
      exact ⟨by change 5 ≤ R.ncard; omega, h5.2⟩
    by_cases hR3_ex : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧
        Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard ∧
        (G.induce (G.neighborSet u ∪ G.neighborSet w)ᶜ).Colorable 3
    · obtain ⟨u0, w0, _, _, hcov0, hR30⟩ := id hR3_ex
      obtain ⟨hcol5, hpair5⟩ := caseA_R_colorable3_col5 G hTF u0 w0 hcov0 hR30
      obtain ⟨V', hV1, hV2⟩ := hH3 V G hTF hn16 he_lo h8e h2D
        (fun I hI => ⟨hα38 I hI, hIc I hI, hId I hI⟩) hdeg32 hcol5 h4 hpair5 hnc5 hsubPair hR3_ex
        (fun u w huw hnuw hcov => by
          obtain ⟨hU16, hC7, _, _, _, heAB50, _, _, _, hprod, heR11, _⟩ := hPair u w huw hnuw hcov
          obtain ⟨hA9, hB9, hamgm⟩ := subhalf_pair_sharpen G hdeg32 u w hcov hprod
          obtain ⟨hR5c, hR5e⟩ := hR_ge5 u w
          exact ⟨hU16, hC7, hA9, hB9, hamgm, hR_nb u w, hR5c, hR5e, heR11, heAB50⟩)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    · push Not at hR3_ex
      obtain ⟨u0, w0, huw0, hnuw0, hcov0⟩ := id hCaseA
      have h2R0 : 2 * (G.neighborSet u0 ∪ G.neighborSet w0)ᶜ.ncard ≤ Fintype.card V := by
        have hcomp := Set.ncard_add_ncard_compl (G.neighborSet u0 ∪ G.neighborSet w0)
        rw [Nat.card_eq_fintype_card] at hcomp; omega
      have hn22 : 22 ≤ Fintype.card V :=
        (caseA_non3col_R_card_ge_22 G hTF _ (hR3_ex u0 w0 huw0 hnuw0 hcov0) h2R0).2
      obtain ⟨V', hV1, hV2⟩ := hH4 V G hTF hn22 he_lo h8e h2D
        (fun I hI => ⟨hα38 I hI, hIc I hI, hId I hI⟩) hdeg32 h4 hnc5 hsubPair hCaseA
        (fun u w huw hnuw hcov => by
          obtain ⟨hU16, hC7, _, _, _, heAB50, _, _, _, hprod, heR11, _⟩ := hPair u w huw hnuw hcov
          obtain ⟨hA9, hB9, hamgm⟩ := subhalf_pair_sharpen G hdeg32 u w hcov hprod
          obtain ⟨_, hR5e⟩ := hR_ge5 u w
          have h2R : 2 * (G.neighborSet u ∪ G.neighborSet w)ᶜ.ncard ≤ Fintype.card V := by
            have hcomp := Set.ncard_add_ncard_compl (G.neighborSet u ∪ G.neighborSet w)
            rw [Nat.card_eq_fintype_card] at hcomp; omega
          have hR11 := (caseA_non3col_R_card_ge_22 G hTF _ (hR3_ex u w huw hnuw hcov) h2R).1
          exact ⟨hU16, hC7, hA9, hB9, hamgm, hR3_ex u w huw hnuw hcov, hR11, hR5e, heR11, heAB50⟩)
      exact absurd hV2 (not_le.mpr (hH V' hV1))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1
