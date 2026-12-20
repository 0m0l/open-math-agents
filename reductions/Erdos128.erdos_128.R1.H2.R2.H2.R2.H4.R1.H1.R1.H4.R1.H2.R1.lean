import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1

/-!
Split by whether some distinct pair has at least one eighth of the vertices
as common neighbors. The neighborhood unions for opposite pairs are disjoint.
Common neighbors are isolated in their pair's neighborhood union. Each
remainder has the large-set edge-density lower bound.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1

private lemma opposite_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    (hUnion : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V)
    (hDensity : ∀ S : Set V, Fintype.card V ≤ 2 * S.ncard →
      2 * S.ncard ^ 2 < 25 * (G.induce S).edgeSet.ncard)
    {a c : V} (hNot : ¬ G.Adj a c) :
    let S := Set.univ \ (G.neighborSet a ∪ G.neighborSet c)
    2 * S.ncard ^ 2 < 25 * (G.induce S).edgeSet.ncard := by
  dsimp
  apply hDensity
  have hsize := Set.ncard_compl_add_ncard (G.neighborSet a ∪ G.neighborSet c)
  rw [Nat.card_eq_fintype_card, Set.compl_eq_univ_sdiff] at hsize
  have hSmall := hUnion a c hNot
  omega

/-- A four-cycle with at least one eighth of the vertices adjacent to both endpoints of a diagonal. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := fun u v => Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e → 11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2 * S.ncard) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 16 * d v < 5 * n) → (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧ 625 * (R u v).ncard < 392 * n ∧
      1000 * E (R u v) < 47 * n ^ 2 ∧ 3 * n ^ 2 < 400 * E (N u ∪ N v) ∧ 250 * E (N u ∪ N v) < 11 * n ^ 2) →
    (∃ a b c z, a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
      Disjoint (N a ∪ N c) (N b ∪ N z) ∧
      (∀ x ∈ N a ∩ N c, ∀ y ∈ N a ∪ N c, ¬ G.Adj x y) ∧
      2 * (R a c).ncard ^ 2 < 25 * E (R a c) ∧ 2 * (R b z).ncard ^ 2 < 25 * E (R b z) ∧ n ≤ 8 * (N a ∩ N c).ncard) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- The case in which every distinct pair has fewer than one eighth of the vertices as common neighbors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := fun u v => Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e → 11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, let S := N a ∪ N b ∪ N c
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2 * S.ncard) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 16 * d v < 5 * n) → (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧ 625 * (R u v).ncard < 392 * n ∧
      1000 * E (R u v) < 47 * n ^ 2 ∧ 3 * n ^ 2 < 400 * E (N u ∪ N v) ∧ 250 * E (N u ∪ N v) < 11 * n ^ 2) →
    (∀ a c, a ≠ c → 8 * (N a ∩ N c).ncard < n) →
    (∃ a b c z, a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
      Disjoint (N a ∪ N c) (N b ∪ N z) ∧
      (∀ x ∈ N a ∩ N c, ∀ y ∈ N a ∪ N c, ¬ G.Adj x y) ∧
      2 * (R a c).ncard ^ 2 < 25 * E (R a c) ∧ 2 * (R b z).ncard ^ 2 < 25 * E (R b z)) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1.H2 := by
  intro hLarge hSmall V inst G
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hC4
  have diagonal {a b c : V} (hab : G.Adj a b) (hcb : G.Adj c b) : ¬ G.Adj a c :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three hTF hab hcb.symm
  have disjoint {a b c z : V} (hab : G.Adj a b) (hbc : G.Adj b c)
      (hcz : G.Adj c z) (hza : G.Adj z a) :
      Disjoint (G.neighborSet a ∪ G.neighborSet c) (G.neighborSet b ∪ G.neighborSet z) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    rcases hx with ha | hc <;> rcases hy with hb | hz
    · exact diagonal ha hb hab
    · exact diagonal ha hz hza.symm
    · exact diagonal hc hb hbc.symm
    · exact diagonal hc hz hcz
  have isolate {a c : V} : ∀ x ∈ G.neighborSet a ∩ G.neighborSet c,
      ∀ y ∈ G.neighborSet a ∪ G.neighborSet c, ¬ G.Adj x y := by
    intro x hx y hy
    rcases hy with hy | hy
    · exact diagonal hx.1.symm hy.symm
    · exact diagonal hx.2.symm hy.symm
  by_cases hCodegree : ∃ a c, a ≠ c ∧ Fintype.card V ≤ 8 * (G.neighborSet a ∩ G.neighborSet c).ncard
  · obtain ⟨a, c, hac, hcard⟩ := hCodegree
    have htwo : 1 < (G.neighborSet a ∩ G.neighborSet c).ncard := by omega
    obtain ⟨b, z, hb, hz, hbz⟩ := (Set.one_lt_ncard_iff (s := G.neighborSet a ∩ G.neighborSet c)).mp htwo
    refine hLarge V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
      hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge ?_
    exact ⟨a, b, c, z, hac, hbz, hb.1, hb.2.symm, hz.2, hz.1.symm,
      disjoint hb.1 hb.2.symm hz.2 hz.1.symm, isolate,
      opposite_cut G hUnion hDensity (diagonal hb.1 hb.2),
      opposite_cut G hUnion hDensity (diagonal hb.1.symm hz.1.symm), hcard⟩
  · have hBound : ∀ a c, a ≠ c → 8 * (G.neighborSet a ∩ G.neighborSet c).ncard < Fintype.card V := by
      intro a c hac
      exact lt_of_not_ge (fun hn' => hCodegree ⟨a, c, hac, hn'⟩)
    obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza⟩ := hC4
    exact hSmall V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
      hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hBound
      ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, disjoint hab hbc hcz hza, isolate,
        opposite_cut G hUnion hDensity (diagonal hab hbc.symm),
        opposite_cut G hUnion hDensity (diagonal hab.symm hza)⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1
