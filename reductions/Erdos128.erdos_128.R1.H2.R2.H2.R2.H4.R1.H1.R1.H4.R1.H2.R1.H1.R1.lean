import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1

/-!
Fix the vertices of a diagonal neighborhood union, or a smaller neighborhood
inside it, and extend to a half-set by sampling from the complement. An edge
with `j` endpoints outside the fixed set is present in exactly
`(r - j).choose (k - j)` of the extensions if `j ≤ k`.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1

/-- Exact edge total for fixed-size extensions from a vertex pool. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (k : ℕ),
    (∑ U ∈ B.powersetCard k, (G.induce (↑(A ∪ U) : Set V)).edgeSet.ncard) =
      ∑ e ∈ G.edgeFinset with e.toFinset ⊆ A ∪ B,
        let j := #(e.toFinset \ A)
        if j ≤ k then (#B - j).choose (k - j) else 0

/-- The large-codegree case after imposing the exact pinned extension bounds. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let F := fun v => (N v).toFinset
    let d := fun v => (N v).ncard
    let m := ∑ v, d v ^ 2
    let e := G.edgeSet.ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := fun u v => Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 16 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * m ≤ n * e → 11240 * m + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧ n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    10 * n * e < 6 * m + n ^ 3 →
    3 * n * m + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 16 * d v < 5 * n) → (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧ 625 * (R u v).ncard < 392 * n ∧
      1000 * E (R u v) < 47 * n ^ 2 ∧ 3 * n ^ 2 < 400 * E (N u ∪ N v) ∧ 250 * E (N u ∪ N v) < 11 * n ^ 2) →
    (∃ a b c z, a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
      n ≤ 8 * (N a ∩ N c).ncard ∧
      ∀ A ∈ ({F a ∪ F c, F b ∪ F z, F a ∩ F c, F a, F c} : Finset (Finset V)),
        let B := univ \ A
        let k := n / 2 - #A
        (n ^ 2 / 50 + 1) * (#B).choose k ≤ ∑ e ∈ G.edgeFinset,
          let j := #(e.toFinset \ A)
          if j ≤ k then (#B - j).choose (k - j) else 0) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro hSample hFinish V inst G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hC4
  by_contra hNo
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, _, _, _, _, hCodeg⟩ := hC4
  have hDiag₁ : ¬ G.Adj a c :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three hTF hab hbc
  have hDiag₂ : ¬ G.Adj b z :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three hTF hab.symm hza.symm
  let F := fun v => (G.neighborSet v).toFinset
  have hSize (u v : V) (h : ¬ G.Adj u v) : #(F u ∪ F v) ≤ Fintype.card V / 2 := by
    have h' := hUnion u v h
    have hSet : (↑(F u ∪ F v) : Set V) = G.neighborSet u ∪ G.neighborSet v := by simp [F]
    rw [← Set.ncard_coe_finset, hSet]
    omega
  apply hNo
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, ?_⟩
  change ∀ A ∈ ({F a ∪ F c, F b ∪ F z, F a ∩ F c, F a, F c} : Finset (Finset V)), _
  intro A hA
  have hSize₁ := hSize a c hDiag₁
  have hSize₂ := hSize b z hDiag₂
  have hBound : #A ≤ Fintype.card V / 2 := by
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact hSize₁
    · exact hSize₂
    · exact (card_le_card inter_subset_left).trans ((card_le_card subset_union_left).trans hSize₁)
    · exact (card_le_card subset_union_left).trans hSize₁
    · exact (card_le_card subset_union_right).trans hSize₁
  let B := (univ : Finset V) \ A
  let k := Fintype.card V / 2 - #A
  let T := Fintype.card V ^ 2 / 50 + 1
  have hDisjoint : Disjoint A B := disjoint_sdiff
  have hCover : A ∪ B = univ := by
    ext x
    simp [B, or_comm]
  have hCount := hSample V G A B k
  rw [hCover, filter_true_of_mem (fun _ _ => subset_univ _)] at hCount
  change T * (#B).choose k ≤ _
  rw [← hCount, ← card_powersetCard]
  have hConstant : T * #(B.powersetCard k) = ∑ _U ∈ B.powersetCard k, T := by
    simp [Nat.mul_comm]
  rw [hConstant]
  apply sum_le_sum
  intro U hU
  obtain ⟨hUB, hk⟩ := mem_powersetCard.mp hU
  have hTotal : #(A ∪ U) = Fintype.card V / 2 := by
    rw [card_union_of_disjoint (hDisjoint.mono_right hUB), hk]
    dsimp [k]
    omega
  have hHalf : Fintype.card V ≤ 2 * (↑(A ∪ U) : Set V).ncard + 1 := by
    rw [Set.ncard_coe_finset, hTotal]
    omega
  have hEdges : ¬ 50 * (G.induce (↑(A ∪ U) : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
    fun h => hNo ⟨↑(A ∪ U), hHalf, h⟩
  dsimp [T]
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
