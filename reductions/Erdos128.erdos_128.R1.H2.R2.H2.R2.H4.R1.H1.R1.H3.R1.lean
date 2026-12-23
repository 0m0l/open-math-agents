import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1

/-!
# Sparse halves in the sub-half four-colorable core

The three-color case forces every color class above a quarter. In the four-chromatic
case we distinguish whether the complement of the two neighborhoods at the maximum
edge is bipartite. This complement has at least half the vertices, and the density
lower bound limits its size from above.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1

/-- Three-colorable core with every color class larger than a quarter. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    (∃ c : G.Coloring (Fin 3), ∀ i, n < 4 * ({v | c v = i} : Set V).ncard) →
    3 * n ^ 2 < 25 * e →
    8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * S.ncard ∧ n ^ 2 < 50 * E S) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 10 * d v < 3 * n) →
    (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ n ^ 2 < 50 * E R ∧
      25 * R.ncard < 13 * n ∧ 200 * E R < 9 * n ^ 2 ∧ 2 * n ^ 2 < 125 * E (N u ∪ N v)) →
    (21 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Four-chromatic core with a bipartite complement of the two neighborhoods. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e →
    8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * S.ncard ∧ n ^ 2 < 50 * E S) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 1000 * d v < 312 * n) →
    (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ n ^ 2 < 50 * E R ∧
      9 * R.ncard < 5 * n ∧ 1000 * E R < 47 * n ^ 2 ∧ (G.induce R).Colorable 2) →
    (21 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- Four-chromatic core with a nonbipartite complement of the two neighborhoods. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → 12 ≤ n →
    G.Colorable 4 → ¬ G.Colorable 3 →
    n ^ 2 < 9 * e →
    8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * S.ncard ∧ n ^ 2 < 50 * E S) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 1000 * d v < 312 * n) →
    (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∃ u v, let R := Set.univ \ (N u ∪ N v)
      G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
      d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ n ^ 2 < 50 * E R ∧
      9 * R.ncard < 5 * n ∧ 1000 * E R < 47 * n ^ 2 ∧ ¬ (G.induce R).Colorable 2) →
    (21 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2


section Helpers

private lemma three_color_sizes {V : Type} [Fintype V] {G : SimpleGraph V}
    (hα : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V)
    (c : G.Coloring (Fin 3)) :
    ∀ i, Fintype.card V < 4 * ({v | c v = i} : Set V).ncard := by
  classical
  let C (i : Fin 3) := (Finset.univ : Finset V).filter (fun v => c v = i)
  have hC (i : Fin 3) : (C i : Set V) = {v | c v = i} := by
    ext v
    simp [C]
  have hlarge (i : Fin 3) : 8 * (C i).card < 3 * Fintype.card V := by
    rw [← Set.ncard_coe_finset, hC]
    exact hα _ (fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm))
  have hsum : (C 0).card + (C 1).card + (C 2).card = Fintype.card V := by
    simpa [C, Fin.sum_univ_three] using
      (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
        (Finset.univ : Finset (Fin 3)) (fun v => c v))
  intro i
  rw [← hC, Set.ncard_coe_finset]
  have h0 := hlarge 0
  have h1 := hlarge 1
  have h2 := hlarge 2
  fin_cases i
  · change Fintype.card V < 4 * (C 0).card
    omega
  · change Fintype.card V < 4 * (C 1).card
    omega
  · change Fintype.card V < 4 * (C 2).card
    omega

private lemma remaining_card {V : Type} [Fintype V] {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (G.neighborSet u).ncard + (G.neighborSet v).ncard +
      (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard = Fintype.card V := by
  have hdisj : Disjoint (G.neighborSet u) (G.neighborSet v) := by
    rw [Set.disjoint_left]
    intro z huz hvz
    exact not_adj_of_cliqueFree_three hTF huv hvz huz
  have hcard := Set.ncard_add_ncard_compl (G.neighborSet u ∪ G.neighborSet v)
  rw [Set.ncard_union_eq hdisj, Nat.card_eq_fintype_card] at hcard
  simpa only [Set.compl_eq_univ_sdiff] using hcard

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 V _ G n e d hTF hn h4 he9 he8 hD hmom hα hC5 hpair htriple
    hquad hcub hcomp hdeg hmin hsum hedge hC4
  classical
  by_contra hnone
  have hdense (S : Set V) (hS : n ≤ 2 * S.ncard) :
      n ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
    by_contra! hle
    exact hnone ⟨S, by omega, hle⟩
  obtain ⟨a, b, c, hab, hac, hbc, hcover⟩ := htriple
  have hab_ne : a ≠ b := by
    rintro rfl
    rw [Set.union_self] at hcover
    exact (not_lt_of_ge hcover) (hpair a c hac)
  have hac_ne : a ≠ c := by
    rintro rfl
    rw [Set.union_assoc, Set.union_comm (G.neighborSet b) (G.neighborSet a),
      ← Set.union_assoc, Set.union_self] at hcover
    exact (not_lt_of_ge hcover) (hpair a b hab)
  have hbc_ne : b ≠ c := by
    rintro rfl
    rw [Set.union_assoc, Set.union_self] at hcover
    exact (not_lt_of_ge hcover) (hpair a b hab)
  have htriple' : ∃ a b c : V, let S := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * S.ncard ∧ n ^ 2 < 50 * (G.induce S).edgeSet.ncard :=
    ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hab, hac, hbc, hcover, hdense _ hcover⟩
  obtain ⟨u, v, huv, huv_le, hu, h4e, hmax, hR47, hthree⟩ := hedge
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  have hRcard : d u + d v + R.ncard = n := remaining_card hTF huv
  have hRhalf : n ≤ 2 * R.ncard := by
    have := hsum u v huv
    omega
  have hRlow := hdense R hRhalf
  by_cases hcolor3 : G.Colorable 3
  · obtain ⟨he25, hdeg3, hR45, hAB⟩ := hthree hcolor3
    obtain ⟨color⟩ := hcolor3
    have hds : 12 * n < 25 * (d u + d v) := by
      apply lt_of_mul_lt_mul_left (a := n) _ (Nat.zero_le n)
      nlinarith only [he25, h4e]
    have hRupper : 25 * R.ncard < 13 * n := by omega
    exact hnone (h1 V G hTF hn ⟨color, three_color_sizes hα color⟩ he25 he8 hD hmom hα
      hC5 hpair htriple' hquad hcub hcomp hdeg3 hmin hsum
      ⟨u, v, huv, huv_le, hu, h4e, hmax, hRcard, hRhalf, hRlow, hRupper, hR45, hAB⟩ hC4)
  · have hds : 4 * n < 9 * (d u + d v) := by
      apply lt_of_mul_lt_mul_left (a := n) _ (Nat.zero_le n)
      nlinarith only [he9, h4e]
    have hRupper : 9 * R.ncard < 5 * n := by omega
    by_cases hbip : (G.induce R).Colorable 2
    · exact hnone (h2 V G hTF hn h4 hcolor3 he9 he8 hD hmom hα hC5 hpair htriple'
        hquad hcub hcomp hdeg hmin hsum
        ⟨u, v, huv, huv_le, hu, h4e, hmax, hRcard, hRhalf, hRlow, hRupper, hR47, hbip⟩ hC4)
    · exact hnone (h3 V G hTF hn h4 hcolor3 he9 he8 hD hmom hα hC5 hpair htriple'
        hquad hcub hcomp hdeg hmin hsum
        ⟨u, v, huv, huv_le, hu, h4e, hmax, hRcard, hRhalf, hRlow, hRupper, hR47, hbip⟩ hC4)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1
