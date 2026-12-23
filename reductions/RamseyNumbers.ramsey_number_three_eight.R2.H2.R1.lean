import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# Structural degree and regularity reduction for `RamseyNumbers.ramsey_number_three_eight.R2.H2`

Following Graver and Yackel (1968), McKay and Zhang (1992, *The value of the Ramsey number
R(3, 8)*, J. Graph Theory 16, 99-105), and Radziszowski (*Small Ramsey Numbers*, Dynamic
Survey DS1), we reduce `RamseyNumbers.ramsey_number_three_eight.R2.H2` (every non-3-colorable
graph on 28 vertices has a triangle or an independent 8-set) to three independent pillars:

1. `H1`: Off-diagonal Ramsey bound `IsGraphRamsey 23 3 7` ($R(3, 7) \le 23$).
2. `H2`: 7-regular extremal exclusion on 28 vertices (98 edges, disjoint edge neighborhoods).
3. `H3`: Non-7-regular exclusion on 28 vertices (all degrees in `{5, 6, 7}`, at least one
   vertex of degree at most 6, at most 97 edges, disjoint edge neighborhoods).

Inside `main`, we prove from scratch:
- Every vertex in a `(3, 8)`-free graph has degree at most 7 (its neighborhood is independent).
- Adjacent vertices have disjoint neighborhoods (from triangle-freeness).
- Non-neighborhood restriction with `H1` (`IsGraphRamsey 23 3 7`) bounds `Gᶜ.degree v ≤ 22`,
  which together with `G.degree v + Gᶜ.degree v = 27` forces `5 ≤ G.degree v ≤ 7`.
- Handshaking lemma yields `G.edgeFinset.card = 98` in the 7-regular case and
  `G.edgeFinset.card ≤ 97` whenever some vertex has degree at most 6.

Credit: @lee-pedri
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1

open SimpleGraph RamseyNumbers

private lemma degree_le_seven_of_cliqueFree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (h8 : Gᶜ.CliqueFree 8) (v : Fin n) :
    G.degree v ≤ 7 := by
  by_contra hgt
  push Not at hgt
  have hcard : 8 ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hcard
  have hclq : Gᶜ.IsNClique 8 s := by
    refine ⟨?_, hscard⟩
    intro x hx y hy hxy
    have hvx : G.Adj v x := (mem_neighborFinset G v x).mp (hs hx)
    have hvy : G.Adj v y := (mem_neighborFinset G v y).mp (hs hy)
    refine (G.compl_adj x y).mpr ⟨hxy, fun hxyAdj => ?_⟩
    exact h3 _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvx, hvy, hxyAdj⟩)
  exact h8 s hclq

private lemma disjoint_neighborFinset_of_cliqueFree_three {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) {u v : Fin n} (huv : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp hwu
  have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hwv
  exact h3 _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)

private lemma compl_neighbor_card_lt_of_ramsey {n m k l : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel Gᶜ.Adj]
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree (l + 1))
    (hR : IsGraphRamsey m k l) (v : Fin n) :
    (Gᶜ.neighborFinset v).card < m := by
  by_contra hge
  push Not at hge
  let S := Gᶜ.neighborFinset v
  let eFin : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin m ↪ Fin n :=
    (Fin.castLEEmb hge).trans (eFin.toEmbedding.trans (Function.Embedding.subtype _))
  let H : SimpleGraph (Fin m) := G.comap f
  have hH_cf : H.CliqueFree k := by
    have emb : H ↪g G := SimpleGraph.Embedding.comap f G
    exact SimpleGraph.CliqueFree.comap emb.isContained hG
  have hHc_cf : Hᶜ.CliqueFree l := by
    intro t ht
    have hnotv : v ∉ t.image f := by
      intro hv
      obtain ⟨x, _, hfx⟩ := Finset.mem_image.mp hv
      have hmem : f x ∈ S := (eFin (Fin.castLE hge x)).2
      rw [hfx, mem_neighborFinset] at hmem
      exact Gᶜ.ne_of_adj hmem rfl
    have hcard : (insert v (t.image f)).card = l + 1 := by
      rw [Finset.card_insert_of_notMem hnotv, Finset.card_image_of_injective _ f.injective, ht.2]
    have hclq : Gᶜ.IsClique (↑(insert v (t.image f)) : Set (Fin n)) := by
      rw [Finset.coe_insert, isClique_insert]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hxy : x ≠ y := fun h => hab (congrArg f h)
        have hadj : Hᶜ.Adj x y := ht.1 hx hy hxy
        exact (G.compl_adj (f x) (f y)).mpr ⟨hab, fun h => hadj.2 h⟩
      · intro a ha _
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
        exact (mem_neighborFinset Gᶜ v (f x)).mp (eFin (Fin.castLE hge x)).2
    exact hGc (insert v (t.image f)) ⟨hclq, hcard⟩
  exact hR H ⟨hH_cf, hHc_cf⟩

private lemma degree_add_compl_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : Fin n) :
    G.degree v + Gᶜ.degree v = n - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_neighborFinset] at h1 h2
    exact h2.2 h1
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      compl_adj]
    by_cases hvw : v = w
    · subst hvw
      simp [G.loopless]
    · simp only [ne_eq, Ne.symm hvw, not_false_eq_true, true_and, hvw]
      tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Off-diagonal Ramsey upper bound $R(3, 7) \le 23$. -/
def H1 : Prop :=
  IsGraphRamsey 23 3 7

/-- Extremal 7-regular case on 28 vertices: every vertex has degree 7 (98 edges total) and
adjacent vertices have disjoint neighborhoods. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 28), [DecidableRel G.Adj] →
    ¬ G.Colorable 3 →
    (∀ v : Fin 28, G.degree v = 7) →
    G.edgeFinset.card = 98 →
    (∀ u v : Fin 28, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v)) →
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 8

/-- Non-7-regular case on 28 vertices: all degrees lie in `{5, 6, 7}`, at least one vertex has
degree at most 6, the graph has at most 97 edges, and adjacent vertices have disjoint
neighborhoods. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 28), [DecidableRel G.Adj] →
    ¬ G.Colorable 3 →
    (∀ v : Fin 28, 5 ≤ G.degree v ∧ G.degree v ≤ 7) →
    (∃ v : Fin 28, G.degree v ≤ 6) →
    G.edgeFinset.card ≤ 97 →
    (∀ u v : Fin 28, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v)) →
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 8

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R2.H2 := by
  classical
  intro h1 h2 h3 G hnc
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hcf3, hcf8⟩
  have hdeg_le : ∀ v : Fin 28, G.degree v ≤ 7 :=
    degree_le_seven_of_cliqueFree G hcf3 hcf8
  have hdeg_ge : ∀ v : Fin 28, 5 ≤ G.degree v := by
    intro v
    have hc := compl_neighbor_card_lt_of_ramsey G hcf3 hcf8 h1 v
    rw [card_neighborFinset_eq_degree] at hc
    have hsum := degree_add_compl_degree G v
    omega
  have hdisj : ∀ u v : Fin 28, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v) :=
    fun _ _ huv => disjoint_neighborFinset_of_cliqueFree_three G hcf3 huv
  have hhand : ∑ v : Fin 28, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  by_cases hreg : ∀ v : Fin 28, G.degree v = 7
  · have hsum_deg : ∑ v : Fin 28, G.degree v = 196 := by
      simp [hreg]
    have hedges : G.edgeFinset.card = 98 := by omega
    rcases h2 G hnc hreg hedges hdisj with h3' | h8'
    · exact h3' hcf3
    · exact h8' hcf8
  · push Not at hreg
    obtain ⟨v0, hv0⟩ := hreg
    have hv0_le : G.degree v0 ≤ 6 := by
      have := hdeg_le v0
      omega
    have hsum_le : ∑ v : Fin 28, G.degree v ≤ 195 := by
      have hsplit : ∑ v : Fin 28, G.degree v =
          G.degree v0 + ∑ v ∈ Finset.univ.erase v0, G.degree v :=
        (Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ v0)).symm
      have hrest : ∑ v ∈ Finset.univ.erase v0, G.degree v ≤
          ∑ _v ∈ Finset.univ.erase v0, 7 :=
        Finset.sum_le_sum (fun v _ => hdeg_le v)
      have hrest_val : ∑ _v ∈ Finset.univ.erase v0, 7 = 189 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ v0)]
      omega
    have hedges : G.edgeFinset.card ≤ 97 := by omega
    rcases h3 G hnc (fun v => ⟨hdeg_ge v, hdeg_le v⟩) ⟨v0, hv0_le⟩ hedges hdisj with h3' | h8'
    · exact h3' hcf3
    · exact h8' hcf8

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1
