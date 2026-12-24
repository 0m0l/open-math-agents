import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → 100000 * e < 11335 * n ^ 2 →
    (∃ (col : G.Coloring (Fin 4)) (u : V),
      let f (k : Fin 4) := ({w : V | col w = k} : Set V).ncard
      let d (w : V) := (G.neighborSet w).ncard
      let g (k : Fin 4) := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
      col u = 0 ∧
      (∀ w : V, G.Adj u w → 10000 * (d u + d w) ≤ 5068 * n) ∧
      78 * n ≤ 1000 * f 3 ∧ 1000 * f 3 ≤ 186 * n ∧
      (∀ k : Fin 4, k ≠ 3 → 252 * n ≤ 1000 * f k ∧ 1000 * f k ≤ 313 * n ∧
        911 * n ≤ 1000 * (3 * f k + f 3) ∧ 1000 * (3 * f k + f 3) ≤ 1067 * n) ∧
      218 * n ≤ 1000 * d u ∧ 1000 * d u ≤ 285 * n ∧
      (g 2 ≤ g 1) ∧
      100000 * (e + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * n * d u < 21618 * n ^ 2 ∧
      (let N : ℤ := n
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := g k
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1))) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → 100000 * e < 11335 * n ^ 2 →
    (∃ (col : G.Coloring (Fin 4)) (u : V),
      let f (k : Fin 4) := ({w : V | col w = k} : Set V).ncard
      let d (w : V) := (G.neighborSet w).ncard
      let g (k : Fin 4) := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
      col u = 0 ∧
      (∀ w : V, G.Adj u w → 10000 * (d u + d w) ≤ 5068 * n) ∧
      78 * n ≤ 1000 * f 3 ∧ 1000 * f 3 ≤ 186 * n ∧
      (∀ k : Fin 4, k ≠ 3 → 252 * n ≤ 1000 * f k ∧ 1000 * f k ≤ 313 * n ∧
        911 * n ≤ 1000 * (3 * f k + f 3) ∧ 1000 * (3 * f k + f 3) ≤ 1067 * n) ∧
      218 * n ≤ 1000 * d u ∧ 1000 * d u ≤ 285 * n ∧
      (g 2 ≤ g 1) ∧
      100000 * (e + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * n * d u < 21618 * n ^ 2 ∧
      (let N : ℤ := n
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := g k
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3 ∧ 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1))) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → 23 ≤ n → 100000 * e < 11335 * n ^ 2 →
    (∃ (col : G.Coloring (Fin 4)) (u : V),
      let f (k : Fin 4) := ({w : V | col w = k} : Set V).ncard
      let d (w : V) := (G.neighborSet w).ncard
      let g (k : Fin 4) := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
      col u = 0 ∧
      (∀ w : V, G.Adj u w → 10000 * (d u + d w) ≤ 5068 * n) ∧
      78 * n ≤ 1000 * f 3 ∧ 1000 * f 3 ≤ 186 * n ∧
      (∀ k : Fin 4, k ≠ 3 → 252 * n ≤ 1000 * f k ∧ 1000 * f k ≤ 313 * n ∧
        911 * n ≤ 1000 * (3 * f k + f 3) ∧ 1000 * (3 * f k + f 3) ≤ 1067 * n) ∧
      218 * n ≤ 1000 * d u ∧ 1000 * d u ≤ 285 * n ∧
      (g 2 ≤ g 1) ∧
      100000 * (e + (G.induce (Set.univ \ G.neighborSet u)).edgeSet.ncard) + 20000 * n * d u < 21618 * n ^ 2 ∧
      (let N : ℤ := n
       let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
       let a (k : Fin 4) : ℤ := g k
       (0 ≤ -N + 2 * c 0 + 2 * c 1 + 2 * c 3) ∧ ¬ (0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2))) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 hH3 V _ G n₀ e₀ hTF hn23 he11335 hex
  dsimp only at hex
  obtain ⟨col, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, hPrev⟩ := hex
  let N : ℤ := Fintype.card V
  let c (k : Fin 4) : ℤ := ({w : V | col w = k ∧ ¬ G.Adj u w} : Set V).ncard
  let a (k : Fin 4) : ℤ := ({w : V | col w = k ∧ G.Adj u w} : Set V).ncard
  by_cases hCut : 0 ≤ -N + 2 * c 0 + 2 * c 2 + 2 * c 3 ∧ 0 ≤ N - 2 * c 0 - 2 * c 1 ∧ 0 ≤ N - 2 * c 1 - 2 * c 2 ∧ 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * a 2
  · by_cases hS : 0 ≤ N - 2 * c 1 - 2 * c 2 - 2 * a 1
    · exact hH1 V G hTF hn23 he11335 ⟨col, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, by tauto⟩
    · have hSn : 0 ≤ -N + 2 * c 1 + 2 * c 2 + 2 * a 1 := by omega
      exact hH2 V G hTF hn23 he11335 ⟨col, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, by tauto⟩
  · exact hH3 V G hTF hn23 he11335 ⟨col, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hPrev, hCut⟩⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
