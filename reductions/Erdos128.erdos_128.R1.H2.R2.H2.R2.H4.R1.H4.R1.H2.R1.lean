import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1

/-!
Split the intermediate-density mixed-edge case by chromatic number.
Each case retains both fractional cut bounds at its maximum-weight edge.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1 (heavy_edge_bipartite_cut)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    3 * n ^ 2 < 25 * e →
    (∃ c : G.Coloring (Fin 3), ∀ i, n < 4 * (c.colorClass i).ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 125 * (d x + d y) < 89 * n) →
    (∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 93 * n < 500 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      250 * (G.induce R).edgeSet.ncard < 11 * n ^ 2 ∧
      (let q := (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard
       n ^ 2 * d v < 25 * q * (n - 2 * d u) ∧
       n ^ 2 * d u < 25 * q * (n - 2 * d v))) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    ¬ G.Colorable 3 → G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 125 * (d x + d y) < 89 * n) →
    (∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 93 * n < 500 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      250 * (G.induce R).edgeSet.ncard < 11 * n ^ 2 ∧
      (let q := (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard
       n ^ 2 * d v < 25 * q * (n - 2 * d u) ∧
       n ^ 2 * d u < 25 * q * (n - 2 * d v)) ∧
      ¬ (G.induce R).Colorable 1) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d (v : V) := (G.neighborSet v).ncard
    G.CliqueFree 3 → 12 ≤ n →
    n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ v : V, 4 * d v < n) →
    (∀ x y : V, G.Adj x y → 125 * (d x + d y) < 89 * n) →
    (∃ u v : V,
      let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
      G.Adj u v ∧ d u ≤ d v ∧ n < 2 * (d u + d v) ∧ 93 * n < 500 * d u ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      250 * (G.induce R).edgeSet.ncard < 11 * n ^ 2 ∧
      (let q := (G.induce (G.neighborSet u ∪ G.neighborSet v)).edgeSet.ncard
       n ^ 2 * d v < 25 * q * (n - 2 * d u) ∧
       n ^ 2 * d u < 25 * q * (n - 2 * d v)) ∧
      ¬ (G.induce R).Colorable 2) →
    (∃ u' v' : V, G.Adj u' v' ∧ 2 * (d u' + d v') < n) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (21 ≤ n → ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

section Coloring
private lemma extend_residual_coloring {V : Type} {G : SimpleGraph V} {k : ℕ}
    (ht : G.CliqueFree 3) (u v : V)
    (h : (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).Colorable k) :
    G.Colorable (k + 2) := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if hu : G.Adj u x then ⟨k, by omega⟩
      else if hv : G.Adj v x then ⟨k + 1, by omega⟩
      else (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hu, hv]⟩).castAdd 2) ?_⟩
  intro x y hxy he
  by_cases hux : G.Adj u x <;> by_cases huy : G.Adj u y
  · exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
      ht hux.symm huy hxy
  · by_cases hvy : G.Adj v y
    · simp [hux, huy, hvy, Fin.ext_iff] at he
    · simp [hux, huy, hvy, Fin.ext_iff] at he
      exact (c ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩).isLt.ne' he
  · by_cases hvx : G.Adj v x
    · simp [hux, huy, hvx, Fin.ext_iff] at he
    · simp [hux, huy, hvx, Fin.ext_iff] at he
      exact (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩).isLt.ne he
  · by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
    · exact OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three
        ht hvx.symm hvy hxy
    · simp [hux, huy, hvx, hvy, Fin.ext_iff] at he
      have := (c ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩).isLt
      omega
    · simp [hux, huy, hvx, hvy, Fin.ext_iff] at he
      have := (c ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩).isLt
      omega
    · let xR : (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V) :=
        ⟨x, by simp [SimpleGraph.mem_neighborSet, hux, hvx]⟩
      let yR : (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V) :=
        ⟨y, by simp [SimpleGraph.mem_neighborSet, huy, hvy]⟩
      apply c.valid (v := xR) (w := yR) hxy
      apply Fin.ext
      simpa [hux, huy, hvx, hvy] using congrArg Fin.val he

private lemma three_color_classes {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3))
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V) :
    ∀ i, Fintype.card V < 4 * (c.colorClass i).ncard := by
  classical
  have hcard (i : Fin 3) : (c.colorClass i).ncard =
      ((Finset.univ : Finset V).filter (fun x => c x = i)).card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [SimpleGraph.Coloring.colorClass]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset V) (Finset.univ : Finset (Fin 3)) c
  simp only [← hcard, Finset.mem_univ, Finset.filter_true, Finset.card_univ,
    Fin.sum_univ_three] at hsum
  have h0 := hα _ (c.isIndepSet_colorClass 0)
  have h1 := hα _ (c.isIndepSet_colorClass 1)
  have h2 := hα _ (c.isIndepSet_colorClass 2)
  have lo₀ : Fintype.card V < 4 * (c.colorClass 0).ncard := by omega
  have lo₁ : Fintype.card V < 4 * (c.colorClass 1).ncard := by omega
  have lo₂ : Fintype.card V < 4 * (c.colorClass 2).ncard := by omega
  intro i
  fin_cases i
  · exact lo₀
  · exact lo₁
  · exact lo₂

end Coloring

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1.H2 := by
  classical
  intro h1 h2 h3 V inst G
  dsimp only
  intro ht hn heLo heHi hm hα hc3 hC5 hpair hq hc hv hδ hcap hmax hlight htri hC4
  by_contra hno
  push Not at hno
  have hα' (I : Set V) (hI : G.IsIndepSet I) : 5 * I.ncard < 2 * Fintype.card V := by
    have := hα I hI
    omega
  obtain ⟨u, v, huv, huvle, hheavy, hdu, hbest, hR⟩ := hmax
  have hcut₁ := heavy_edge_bipartite_cut G ht hno hα' u v huv hheavy
  have hcut₂ := heavy_edge_bipartite_cut G ht hno hα' v u huv.symm (by omega)
  rw [Set.union_comm (G.neighborSet v)] at hcut₂
  suffices hSparse : ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 from
    let ⟨S, hs, he⟩ := hSparse
    (Nat.not_lt_of_ge he) (hno S hs)
  by_cases h3c : G.Colorable 3
  · obtain ⟨c⟩ := h3c
    exact h1 V G ht hn heLo heHi hm hα (hc3 ⟨c⟩) ⟨c, three_color_classes c hα⟩
      hC5 hpair hq hc hv hδ hcap
      ⟨u, v, huv, huvle, hheavy, hdu, hbest, hR, hcut₁, hcut₂⟩ hlight htri hC4
  · by_cases h4c : G.Colorable 4
    · exact h2 V G ht hn heLo heHi hm hα h3c h4c hC5 hpair hq hc hv hδ hcap
        ⟨u, v, huv, huvle, hheavy, hdu, hbest, hR, ⟨hcut₁, hcut₂⟩,
          fun hr => h3c (extend_residual_coloring ht u v hr)⟩ hlight htri hC4
    · exact h3 V G ht hn heLo heHi hm hα h4c hC5 hpair hq hc hv hδ hcap
        ⟨u, v, huv, huvle, hheavy, hdu, hbest, hR, ⟨hcut₁, hcut₂⟩,
          fun hr => h4c (extend_residual_coloring ht u v hr)⟩ hlight htri hC4

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1
