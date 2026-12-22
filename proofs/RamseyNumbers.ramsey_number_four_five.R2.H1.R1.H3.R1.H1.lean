import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1

/-!
# Triangle lower bound for 13-vertex (4,4)-Ramsey graphs with 35 edges

We prove that every `(4,4)`-graph `B` on `13` vertices with `35` edges has at least `18` triangles.
The proof is completely elementary and algebraic:
1. `R(3,3) = 6` and `R(3,4) = 9` yield `4 ≤ B.degree v ≤ 8` for every vertex `v`.
2. Goodman's identity on `B` gives `2 * (t + tbar) + 268 = ∑ v, B.degree v ^ 2`, and on any
   triangle-free induced neighborhood `H` on `m` vertices gives
   `6 * t(Hᶜ) + 6 * (m - 1) * e(H) = 3 * ∑ u, H.degree u ^ 2 + m * (m - 1) * (m - 2)`.
3. Summing `Excess.triangle_balance` over triangles of `Bᶜ` gives
   `2 * ∑ v, t(Bᶜ[N(v)]) + 2 * ∑ v, (12 - d v) * tb v = 26 * tbar + ∑ v, sb v`.
4. Elementary local bounds on `(K₃, I₄)`-free graphs of sizes `4..8` reduce `t ≤ 17` to the single
   master inequality `14 * t + 2 * (k56 + k63 + k69) ≥ 248 + 8 * c4 + 4 * c7 + 8 * c8 + slack`,
   which together with codegree incompatibility between `K56 ∪ K69` and `K63` and `Counting.cut_balance`
   leaves only two tight `(0,8,5,0,0)` configurations, both ruled out by `e(B[V₆]) ∈ [2, 8]`.
-/

namespace R45ThirteenH1

open Finset SimpleGraph
open scoped BigOperators
open OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1
open OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1

section BasicGraph

lemma isClique_pair_of_adj {W : Type*} [DecidableEq W] (G : SimpleGraph W) {a b : W} (h : G.Adj a b) :
    G.IsClique ({a, b} : Finset W) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact h
  · exact h.symm
  · exact (hxy rfl).elim

lemma card_coe_finset {W : Type*} (s : Finset W) [Fintype (s : Set W)] :
    Fintype.card (s : Set W) = s.card :=
  (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe s)

lemma card_filter_add_not {W : Type*} [DecidableEq W] (s : Finset W) (p : W → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

lemma card_clique2_compl :
    (H.cliqueFinset 2).card + (Hᶜ.cliqueFinset 2).card = (Fintype.card W).choose 2 := by
  have hdis : Disjoint (H.cliqueFinset 2) (Hᶜ.cliqueFinset 2) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1 := H.mem_cliqueFinset_iff.mp hs1
    have h2 := Hᶜ.mem_cliqueFinset_iff.mp hs2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h1.card_eq
    have adj1 : H.Adj a b := h1.isClique (by simp) (by simp) hab
    have adj2 : Hᶜ.Adj a b := h2.isClique (by simp) (by simp) hab
    exact adj2.2 adj1
  have hunion : H.cliqueFinset 2 ∪ Hᶜ.cliqueFinset 2 = (Finset.univ : Finset W).powersetCard 2 := by
    ext s
    simp only [Finset.mem_union, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.card_eq
    · intro hcard
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      by_cases hadj : H.Adj a b
      · left
        exact ⟨by simpa [SimpleGraph.isClique_pair, hab] using hadj, Finset.card_pair hab⟩
      · right
        exact ⟨isClique_pair_of_adj Hᶜ ⟨hab, hadj⟩, Finset.card_pair hab⟩
  rw [← Finset.card_union_of_disjoint hdis, hunion, Finset.card_powersetCard, Finset.card_univ]

lemma card_edges_inside_add_compl (s : Finset W) :
    ((H.cliqueFinset 2).filter (· ⊆ s)).card + ((Hᶜ.cliqueFinset 2).filter (· ⊆ s)).card =
      s.card.choose 2 := by
  have hdis : Disjoint ((H.cliqueFinset 2).filter (· ⊆ s)) ((Hᶜ.cliqueFinset 2).filter (· ⊆ s)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := H.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp he1).1
    have h2 := Hᶜ.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp he2).1
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h1.card_eq
    exact (h2.isClique (by simp) (by simp) hab).2 (h1.isClique (by simp) (by simp) hab)
  have hunion :
      (H.cliqueFinset 2).filter (· ⊆ s) ∪ (Hᶜ.cliqueFinset 2).filter (· ⊆ s) = s.powersetCard 2 := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      Finset.mem_powersetCard]
    constructor
    · rintro (⟨h1, hsub⟩ | ⟨h2, hsub⟩)
      · exact ⟨hsub, h1.card_eq⟩
      · exact ⟨hsub, h2.card_eq⟩
    · rintro ⟨hsub, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      by_cases hadj : H.Adj a b
      · left
        exact ⟨⟨by simpa [SimpleGraph.isClique_pair, hab] using hadj, Finset.card_pair hab⟩, hsub⟩
      · right
        exact ⟨⟨isClique_pair_of_adj Hᶜ ⟨hab, hadj⟩, Finset.card_pair hab⟩, hsub⟩
  rw [← Finset.card_union_of_disjoint hdis, hunion, Finset.card_powersetCard]

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
lemma induce_compl_eq (s : Finset W) :
    (H.induce (s : Set W))ᶜ = Hᶜ.induce (s : Set W) := by
  ext a b
  change (a ≠ b ∧ ¬H.Adj a.val b.val) ↔ (a.val ≠ b.val ∧ ¬H.Adj a.val b.val)
  simp

lemma degree_induce_eq (s : Finset W) (u : (s : Set W)) :
    (H.induce (s : Set W)).degree u = (s ∩ H.neighborFinset u.val).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_nbij (fun x : (s : Set W) => x.val) ?_ ?_ ?_
  · intro x hx
    have hadj : H.Adj u.val x.val := ((H.induce (s : Set W)).mem_neighborFinset u x).mp hx
    exact Finset.mem_inter.mpr ⟨x.property, (H.mem_neighborFinset _ _).mpr hadj⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro y hy
    obtain ⟨hys, hadj⟩ := Finset.mem_inter.mp hy
    exact ⟨⟨y, hys⟩, ((H.induce (s : Set W)).mem_neighborFinset u ⟨y, hys⟩).mpr ((H.mem_neighborFinset _ _).mp hadj), rfl⟩

lemma sum_degree_induce (s : Finset W) :
    ∑ u : (s : Set W), (H.induce (s : Set W)).degree u =
      ∑ x ∈ s, (s ∩ H.neighborFinset x).card := by
  rw [← Finset.sum_attach s (fun x => (s ∩ H.neighborFinset x).card)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [degree_induce_eq]

lemma sum_sq_degree_induce (s : Finset W) :
    ∑ u : (s : Set W), (H.induce (s : Set W)).degree u ^ 2 =
      ∑ x ∈ s, (s ∩ H.neighborFinset x).card ^ 2 := by
  rw [← Finset.sum_attach s (fun x => (s ∩ H.neighborFinset x).card ^ 2)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [degree_induce_eq]

lemma neighbor_induce_cliqueFree {k : ℕ} (hk : H.CliqueFree (k + 1)) (v : W) :
    (H.induce (H.neighborFinset v : Set W)).CliqueFree k := by
  rw [SimpleGraph.cliqueFree_induce_iff]
  intro t ht hc
  exact hk _ (hc.insert fun x hx => (H.mem_neighborFinset v x).mp (ht hx))

omit [Fintype W] in
lemma card_cliqueFinset_induce_compl (s : Finset W) (k : ℕ) :
    (((H.induce (s : Set W))ᶜ).cliqueFinset k).card =
      ((Hᶜ.induce (s : Set W)).cliqueFinset k).card := by
  congr 1
  ext t
  simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, induce_compl_eq]

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
lemma indep_induce_cliqueFree {k : ℕ} (hk : Hᶜ.CliqueFree k) (s : Finset W) :
    ((H.induce (s : Set W))ᶜ).CliqueFree k := by
  rw [induce_compl_eq, SimpleGraph.cliqueFree_induce_iff]
  exact hk.cliqueFreeOn

lemma degree_lt_of_cliqueFree {k : ℕ} (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree k) (v : W) :
    H.degree v < k := by
  by_contra! hge
  have hind : Hᶜ.IsClique (H.neighborFinset v : Set W) := by
    intro a ha b hb hab
    refine ⟨hab, fun hadj => ?_⟩
    have hva : H.Adj v a := (H.mem_neighborFinset v a).mp ha
    have hvb : H.Adj v b := (H.mem_neighborFinset v b).mp hb
    exact h3 {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hva, hvb, hadj⟩)
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq
    (show k ≤ (H.neighborFinset v).card by rw [H.card_neighborFinset_eq_degree]; omega)
  exact hc t ⟨hind.subset ht, hcard⟩

lemma nonneighbors_card (v : W) :
    Hᶜ.degree v + H.degree v + 1 = Fintype.card W := by
  have h1 := H.degree_compl v
  have h2 : H.degree v + 1 ≤ Fintype.card W := by
    have hmem : v ∉ H.neighborFinset v := H.notMem_neighborFinset_self v
    have hsub : insert v (H.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hmem, H.card_neighborFinset_eq_degree, Finset.card_univ] at hle
    exact hle
  omega

lemma cliqueFree_of_card_le_two (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 3) :
    Fintype.card W ≤ 5 := by
  by_contra! h6
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have h1 : H.degree v < 3 := degree_lt_of_cliqueFree H h3 hc v
  have h2 : Hᶜ.degree v < 3 := by
    apply degree_lt_of_cliqueFree Hᶜ hc
    simpa [compl_compl] using h3
  have h3' := nonneighbors_card H v
  omega

lemma nondeg_le_five_of_k3i4 (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (v : W) :
    Hᶜ.degree v ≤ 5 := by
  let S := Hᶜ.neighborFinset v
  let G' := H.induce (S : Set W)
  have hG3 : G'.CliqueFree 3 := (H.cliqueFree_induce_iff (S : Set W) 3).mpr h3.cliqueFreeOn
  have hGc3 : G'ᶜ.CliqueFree 3 := by
    rw [induce_compl_eq]
    exact neighbor_induce_cliqueFree Hᶜ hc v
  have hle := cliqueFree_of_card_le_two G' hG3 hGc3
  rw [card_coe_finset, Hᶜ.card_neighborFinset_eq_degree] at hle
  exact hle

lemma ramsey34 (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) : Fintype.card W ≤ 8 := by
  by_contra! h9
  have hall : ∀ v : W, H.degree v ≤ 3 ∧ Hᶜ.degree v ≤ 5 := fun v =>
    ⟨Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v), nondeg_le_five_of_k3i4 H h3 hc v⟩
  have hle9 : Fintype.card W ≤ 9 := by
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    have := nonneighbors_card H v
    have := hall v
    omega
  have heq9 : Fintype.card W = 9 := by omega
  have hreg : ∀ v : W, H.degree v = 3 := by
    intro v
    have := nonneighbors_card H v
    have := hall v
    omega
  have hsum := Counting.sum_degrees_eq H
  simp [hreg, heq9] at hsum
  omega

lemma goodman_general (hn : 2 ≤ Fintype.card W) :
    6 * ((H.cliqueFinset 3).card + (Hᶜ.cliqueFinset 3).card) +
      6 * (Fintype.card W - 1) * (H.cliqueFinset 2).card =
      3 * (∑ v : W, H.degree v ^ 2) +
        Fintype.card W * (Fintype.card W - 1) * (Fintype.card W - 2) := by
  let n := Fintype.card W
  have hsum := Counting.sum_anti_add_degree_square H
  simp_rw [Counting.anti_edges_eq H] at hsum
  have hcomp :
      (∑ v : W, ((H.cliqueFinset 2).filter (· ⊆ Hᶜ.neighborFinset v)).card) +
        (∑ v : W, ((Hᶜ.cliqueFinset 2).filter (· ⊆ Hᶜ.neighborFinset v)).card) =
        ∑ v : W, (Hᶜ.degree v).choose 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [card_edges_inside_add_compl H (Hᶜ.neighborFinset v), Hᶜ.card_neighborFinset_eq_degree]
  rw [Counting.sum_inside_neighbors Hᶜ 2] at hcomp
  have hdeg := Counting.sum_degrees_eq H
  have hch : 2 * ∑ v : W, (Hᶜ.degree v).choose 2 + 2 * (2 * n - 3) * (H.cliqueFinset 2).card =
      n * (n - 1) * (n - 2) + ∑ v : W, H.degree v ^ 2 := by
    have hpt : ∀ v : W,
        2 * (Hᶜ.degree v).choose 2 + (2 * n - 3) * H.degree v =
          (n - 1) * (n - 2) + H.degree v ^ 2 := by
      intro v
      have hnv := nonneighbors_card H v
      have h2c : 2 * (Hᶜ.degree v).choose 2 = Hᶜ.degree v * (Hᶜ.degree v - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      rw [h2c]
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ 2 * n by omega,
        show 1 ≤ Hᶜ.degree v + 1 by omega]
      have hnvz : (Hᶜ.degree v : ℤ) = (n : ℤ) - 1 - (H.degree v : ℤ) := by omega
      cases hc0 : Hᶜ.degree v with
      | zero =>
        have hd : H.degree v = n - 1 := by omega
        rw [hd]
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ 2 * n by omega]
        ring
      | succ k =>
        have hk : (k : ℤ) = (n : ℤ) - 2 - (H.degree v : ℤ) := by omega
        change (((k + 1 : ℕ) : ℤ) * (k : ℤ)) + ((2 * (n : ℤ) - 3) * (H.degree v : ℤ)) =
          ((n : ℤ) - 1) * ((n : ℤ) - 2) + (H.degree v : ℤ) ^ 2
        push_cast
        rw [hk]
        ring
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset W)) rfl fun v _ => hpt v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, hdeg] at hs
    change 2 * ∑ v : W, (Hᶜ.degree v).choose 2 + (2 * n - 3) * ((H.cliqueFinset 2).card * 2) =
      n * ((n - 1) * (n - 2)) + ∑ v : W, H.degree v ^ 2 at hs
    linarith
  have hcomb : 6 * (Hᶜ.cliqueFinset 3).card + 2 * (n * (H.cliqueFinset 2).card) + 6 * (H.cliqueFinset 3).card =
      2 * ∑ v : W, (Hᶜ.degree v).choose 2 + 2 * ∑ v : W, H.degree v ^ 2 := by
    have hcomp' : (∑ v : W, ((H.cliqueFinset 2).filter (· ⊆ Hᶜ.neighborFinset v)).card) +
        (Hᶜ.cliqueFinset 3).card * 3 = ∑ v : W, (Hᶜ.degree v).choose 2 := by
      simpa using hcomp
    have hsum' : (∑ v : W, ((H.cliqueFinset 2).filter (· ⊆ Hᶜ.neighborFinset v)).card) +
        ∑ v : W, H.degree v ^ 2 = n * (H.cliqueFinset 2).card + 3 * (H.cliqueFinset 3).card := by
      simpa [n] using hsum
    linarith
  have hfin : 6 * ((H.cliqueFinset 3).card + (Hᶜ.cliqueFinset 3).card) +
      6 * (n - 1) * (H.cliqueFinset 2).card =
      3 * (∑ v : W, H.degree v ^ 2) + n * (n - 1) * (n - 2) := by
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ 2 * n by omega] at hch hcomb ⊢
    linarith
  exact hfin

lemma goodman_k3free (h3 : H.CliqueFree 3) (hn : 2 ≤ Fintype.card W) :
    6 * (Hᶜ.cliqueFinset 3).card + 6 * (Fintype.card W - 1) * (H.cliqueFinset 2).card =
      3 * (∑ v : W, H.degree v ^ 2) +
        Fintype.card W * (Fintype.card W - 1) * (Fintype.card W - 2) := by
  have ht0 : (H.cliqueFinset 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    exact h3 t (H.mem_cliqueFinset_iff.mp ht)
  have hg := goodman_general H hn
  rw [ht0, zero_add] at hg
  exact hg

lemma mantel_k3free (h3 : H.CliqueFree 3) :
    4 * (H.cliqueFinset 2).card ≤ Fintype.card W ^ 2 := by
  have hedge : ∀ e ∈ H.cliqueFinset 2, ∑ x ∈ e, H.degree x ≤ Fintype.card W := by
    intro e he
    have hc := H.mem_cliqueFinset_iff.mp he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc.card_eq
    have adj : H.Adj a b := hc.isClique (by simp) (by simp) hab
    rw [Finset.sum_pair hab, ← H.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    have hdis : Disjoint (H.neighborFinset a) (H.neighborFinset b) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      exact h3 {a, b, z} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨adj, (H.mem_neighborFinset a z).mp hza, (H.mem_neighborFinset b z).mp hzb⟩)
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_univ _
  have hsum_sq : ∑ v : W, H.degree v ^ 2 ≤ Fintype.card W * (H.cliqueFinset 2).card := by
    have hw := Counting.edge_ends_weight H (fun v => H.degree v)
    simp_rw [← sq] at hw
    rw [← hw]
    calc ∑ e ∈ H.cliqueFinset 2, ∑ x ∈ e, H.degree x
        ≤ ∑ _e ∈ H.cliqueFinset 2, Fintype.card W := Finset.sum_le_sum hedge
      _ = (H.cliqueFinset 2).card * Fintype.card W := by simp
      _ = Fintype.card W * (H.cliqueFinset 2).card := Nat.mul_comm _ _
  have hcs : (∑ v : W, (H.degree v : ℤ)) ^ 2 ≤ (Fintype.card W : ℤ) * ∑ v : W, (H.degree v : ℤ) ^ 2 := by
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset W)) (f := fun v => (H.degree v : ℤ)))
  have hcsN : (∑ v : W, H.degree v) ^ 2 ≤ Fintype.card W * ∑ v : W, H.degree v ^ 2 := by
    exact_mod_cast hcs
  rw [Counting.sum_degrees_eq H] at hcsN
  have hmul : 4 * (H.cliqueFinset 2).card ^ 2 ≤ Fintype.card W ^ 2 * (H.cliqueFinset 2).card := by
    nlinarith
  by_cases he0 : (H.cliqueFinset 2).card = 0
  · simp [he0]
  · exact Nat.le_of_mul_le_mul_right (by linarith) (Nat.pos_of_ne_zero he0)

lemma sum_sq_ge_ten_sub_six :
    10 * (H.cliqueFinset 2).card ≤ (∑ v : W, H.degree v ^ 2) + 6 * Fintype.card W := by
  have hpt : ∀ v : W, 5 * H.degree v ≤ H.degree v ^ 2 + 6 := fun v => by
    zify; nlinarith [sq_nonneg ((H.degree v : ℤ) - 2),
      show ((H.degree v : ℤ) - 2) * ((H.degree v : ℤ) - 3) ≥ 0 by
        rcases le_or_gt (H.degree v) 2 with h | h
        · have : (H.degree v : ℤ) ≤ 2 := by exact_mod_cast h
          nlinarith
        · have : (3 : ℤ) ≤ H.degree v := by exact_mod_cast h
          nlinarith]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Counting.sum_degrees_eq H] at hs
  linarith

lemma sum_sq_ge_six_sub_two :
    6 * (H.cliqueFinset 2).card ≤ (∑ v : W, H.degree v ^ 2) + 2 * Fintype.card W := by
  have hpt : ∀ v : W, 3 * H.degree v ≤ H.degree v ^ 2 + 2 := fun v => by
    zify
    rcases le_or_gt (H.degree v) 1 with h | h
    · have : (H.degree v : ℤ) ≤ 1 := by exact_mod_cast h
      nlinarith
    · have : (2 : ℤ) ≤ H.degree v := by exact_mod_cast h
      nlinarith
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Counting.sum_degrees_eq H] at hs
  linarith

lemma sum_sq_le_six_mul_edges (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) :
    ∑ v : W, H.degree v ^ 2 ≤ 6 * (H.cliqueFinset 2).card := by
  have hpt : ∀ v : W, H.degree v ^ 2 ≤ 3 * H.degree v := fun v => by
    have hd : H.degree v ≤ 3 := Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
    nlinarith
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  rw [← Finset.mul_sum, Counting.sum_degrees_eq H] at hs
  linarith

/-- Deleting one endpoint of every edge outside a vertex `u` gives an independent set. -/
lemma indep_of_cover (S : Finset W)
    (hcov : ∀ e ∈ H.cliqueFinset 2, (e ∩ S).Nonempty) :
    Hᶜ.IsClique ((Finset.univ \ S : Finset W) : Set W) := by
  intro a ha b hb hab
  refine ⟨hab, fun hadj => ?_⟩
  have he : ({a, b} : Finset W) ∈ H.cliqueFinset 2 :=
    H.mem_cliqueFinset_iff.mpr ⟨by simpa [SimpleGraph.isClique_pair, hab] using hadj, Finset.card_pair hab⟩
  obtain ⟨x, hx⟩ := hcov {a, b} he
  obtain ⟨hxab, hxS⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_insert.mp hxab with rfl | hxb
  · exact (Finset.mem_sdiff.mp ha).2 hxS
  · rw [Finset.mem_singleton.mp hxb] at hxS
    exact (Finset.mem_sdiff.mp hb).2 hxS

omit [Fintype W] in
lemma exists_vertex_cover_card_le (E : Finset (Finset W))
    (hE : ∀ e ∈ E, e.Nonempty) :
    ∃ S : Finset W, S.card ≤ E.card ∧ ∀ e ∈ E, (e ∩ S).Nonempty := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert e E he ih =>
    obtain ⟨S, hSc, hcov⟩ := ih fun f hf => hE f (Finset.mem_insert_of_mem hf)
    obtain ⟨x, hx⟩ := hE e (Finset.mem_insert_self e E)
    refine ⟨insert x S, (Finset.card_insert_le x S).trans (by rw [Finset.card_insert_of_notMem he]; omega), ?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_self x S⟩⟩
    · obtain ⟨y, hy⟩ := hcov f hf'
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      exact ⟨y, Finset.mem_inter.mpr ⟨hy1, Finset.mem_insert_of_mem hy2⟩⟩

lemma edges_ge_sub_three (hc : Hᶜ.CliqueFree 4) :
    Fintype.card W ≤ (H.cliqueFinset 2).card + 3 := by
  by_contra! hlt
  obtain ⟨S, hSc, hcov⟩ := exists_vertex_cover_card_le (H.cliqueFinset 2) fun e he => by
    have hcard := (H.mem_cliqueFinset_iff.mp he).card_eq
    exact Finset.card_pos.mp (by omega)
  have hind := indep_of_cover H S hcov
  have hrem : 4 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega
  obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq hrem
  exact hc t ⟨hind.subset ht, htcard⟩

lemma five_k3i3_regular (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 3) (hm : Fintype.card W = 5) :
    ∀ v : W, H.degree v = 2 := by
  intro v
  have h1 : H.degree v < 3 := degree_lt_of_cliqueFree H h3 hc v
  have h2 : Hᶜ.degree v < 3 := degree_lt_of_cliqueFree Hᶜ hc (by simpa [compl_compl] using h3) v
  have h3' := nonneighbors_card H v
  omega

lemma local_m4_s2 (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (hm : Fintype.card W = 4) :
    ∑ v : W, H.degree v ^ 2 ≤ 4 * (H.cliqueFinset 2).card := by
  by_cases h3v : ∃ u : W, H.degree u = 3
  · obtain ⟨u, hu⟩ := h3v
    have hsub : H.neighborFinset u = Finset.univ.erase u := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨((H.mem_neighborFinset u x).mp hx).ne.symm, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hm,
          H.card_neighborFinset_eq_degree, hu]
    have hdeg_other : ∀ x : W, x ≠ u → H.degree x = 1 := by
      intro x hxu
      have hux : H.Adj u x := (H.mem_neighborFinset u x).mp (by rw [hsub]; exact Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩)
      have hnx : H.neighborFinset x = {u} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hxy
          by_contra hyu
          have huy : H.Adj u y := (H.mem_neighborFinset u y).mp (by rw [hsub]; exact Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ y⟩)
          exact h3 {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hux, huy, hxy⟩)
        · rintro rfl
          exact hux.symm
      rw [← H.card_neighborFinset_eq_degree, hnx, Finset.card_singleton]
    have hsum1 : ∑ v : W, H.degree v = 6 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hu,
        Finset.sum_congr rfl fun x hx => hdeg_other x (Finset.mem_erase.mp hx).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hm]
      norm_num
    have hsum2 : ∑ v : W, H.degree v ^ 2 = 12 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hu,
        Finset.sum_congr rfl fun x hx => by rw [hdeg_other x (Finset.mem_erase.mp hx).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hm]
      norm_num
    have he := Counting.sum_degrees_eq H
    omega
  · push Not at h3v
    have hpt : ∀ v : W, H.degree v ^ 2 ≤ 2 * H.degree v := fun v => by
      have hd : H.degree v ≤ 3 := Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
      have hne : H.degree v ≠ 3 := h3v v
      have hle2 : H.degree v ≤ 2 := by omega
      nlinarith
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [← Finset.mul_sum, Counting.sum_degrees_eq H] at hs
    linarith

lemma local_m5_e6 (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (hm : Fintype.card W = 5)
    (he : (H.cliqueFinset 2).card = 6) :
    (∑ v : W, H.degree v ^ 2) ≤ 30 ∧ ∀ v : W, 2 ≤ H.degree v := by
  have hge2 : ∀ v : W, 2 ≤ H.degree v := by
    intro v
    by_contra! hlt
    let S := (Finset.univ : Finset W).erase v
    let G' := H.induce (S : Set W)
    have hG3 : G'.CliqueFree 3 := (H.cliqueFree_induce_iff (S : Set W) 3).mpr h3.cliqueFreeOn
    have hcard : Fintype.card (S : Set W) = 4 := by
      simp [S, hm]
    have hmantel := mantel_k3free G' hG3
    rw [hcard] at hmantel
    have hsplit : ((H.cliqueFinset 2).filter (· ⊆ S)).card + H.degree v = (H.cliqueFinset 2).card := by
      rw [← Counting.through_two H v]
      have hdis : Disjoint ((H.cliqueFinset 2).filter (· ⊆ S)) ((H.cliqueFinset 2).filter (v ∈ ·)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_erase.mp ((Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2)).1 rfl
      have hun : (H.cliqueFinset 2).filter (· ⊆ S) ∪ (H.cliqueFinset 2).filter (v ∈ ·) = H.cliqueFinset 2 := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro he'
          by_cases hv : v ∈ e
          · exact Or.inr ⟨he', hv⟩
          · exact Or.inl ⟨he', fun x hx => Finset.mem_erase.mpr ⟨fun hxv => hv (hxv ▸ hx), Finset.mem_univ x⟩⟩
      rw [← Finset.card_union_of_disjoint hdis, hun]
    rw [Counting.inside_eq_induced H S 2] at hsplit
    change (G'.cliqueFinset 2).card + H.degree v = (H.cliqueFinset 2).card at hsplit
    omega
  refine ⟨?_, hge2⟩
  have hpt : ∀ v : W, H.degree v ^ 2 = 5 * H.degree v - 6 := fun v => by
    have hd1 : 2 ≤ H.degree v := hge2 v
    have hd2 : H.degree v ≤ 3 := Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
    interval_cases H.degree v <;> decide
  have hpt' : ∀ v : W, H.degree v ^ 2 + 6 = 5 * H.degree v := fun v => by
    have hd1 : 2 ≤ H.degree v := hge2 v
    have hd2 : H.degree v ≤ 3 := Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
    interval_cases H.degree v <;> decide
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset W)) rfl fun v _ => hpt' v
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm, smul_eq_mul,
    ← Finset.mul_sum, Counting.sum_degrees_eq H, he] at hs
  omega

lemma local_m5_le5_s2 (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (hm : Fintype.card W = 5)
    (he : (H.cliqueFinset 2).card ≤ 5) :
    (∑ v : W, H.degree v ^ 2) + 8 ≤ 6 * (H.cliqueFinset 2).card := by
  have hmid : 4 ≤ (Finset.univ.filter fun v : W => H.degree v = 1 ∨ H.degree v = 2).card := by
    by_cases h3v : ∃ x : W, H.degree x = 3
    · obtain ⟨x, hx⟩ := h3v
      have hNx_card : (H.neighborFinset x).card = 3 := by rw [H.card_neighborFinset_eq_degree, hx]
      have hrest_card : (Finset.univ.erase x \ H.neighborFinset x).card = 1 := by
        have hsub : H.neighborFinset x ⊆ Finset.univ.erase x := fun u hu =>
          Finset.mem_erase.mpr ⟨((H.mem_neighborFinset x u).mp hu).ne.symm, Finset.mem_univ u⟩
        have hc' := Finset.card_sdiff_of_subset hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hm, hNx_card] at hc'
        omega
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hrest_card
      have hy_mem : y ∈ Finset.univ.erase x \ H.neighborFinset x := by rw [hy_eq]; simp
      have hyx : y ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy_mem).1).1
      have hnyx : ¬H.Adj x y := fun h => (Finset.mem_sdiff.mp hy_mem).2 ((H.mem_neighborFinset x y).mpr h)
      have huniv : Finset.univ = insert x (insert y (H.neighborFinset x)) := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
        by_cases hzx : z = x
        · exact Or.inl hzx
        · by_cases hzn : z ∈ H.neighborFinset x
          · exact Or.inr (Or.inr hzn)
          · have : z ∈ Finset.univ.erase x \ H.neighborFinset x :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩, hzn⟩
            rw [hy_eq, Finset.mem_singleton] at this
            exact Or.inr (Or.inl this)
      have hNx_deg : ∀ u ∈ H.neighborFinset x, H.degree u = 1 ∨ H.degree u = 2 := by
        intro u hu
        have hxu : H.Adj x u := (H.mem_neighborFinset x u).mp hu
        have hsub : H.neighborFinset u ⊆ {x, y} := by
          intro z hz
          have huz : H.Adj u z := (H.mem_neighborFinset u z).mp hz
          have hmem : z ∈ insert x (insert y (H.neighborFinset x)) := by rw [← huniv]; exact Finset.mem_univ z
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · simp
          · rcases Finset.mem_insert.mp hmem' with rfl | hzn
            · simp
            · exact (h3 {x, u, z} (SimpleGraph.is3Clique_triple_iff.mpr
                ⟨hxu, (H.mem_neighborFinset x z).mp hzn, huz⟩)).elim
        have hle2 : H.degree u ≤ 2 := by
          rw [← H.card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        have hge1 : 1 ≤ H.degree u := by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (H.mem_neighborFinset u x).mpr hxu.symm⟩
        omega
      have hy_pos : 1 ≤ H.degree y := by
        by_contra! hy0
        have hind : Hᶜ.IsClique ((insert y (H.neighborFinset x) : Finset W) : Set W) := by
          intro a ha b hb hab
          refine ⟨hab, fun hadj => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · have : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hadj
            have : 0 < H.degree a := by rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, this⟩
            omega
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · have : a ∈ H.neighborFinset b := (H.mem_neighborFinset b a).mpr hadj.symm
              have : 0 < H.degree b := by rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨a, this⟩
              omega
            · exact h3 {x, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
                ⟨(H.mem_neighborFinset x a).mp ha', (H.mem_neighborFinset x b).mp hb', hadj⟩)
        have hcard4 : (insert y (H.neighborFinset x)).card = 4 := by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy_mem).2, hNx_card]
        exact hc _ ⟨hind, hcard4⟩
      have hy_lt3 : H.degree y < 3 := by
        by_contra! hy3
        have hy_eq3 : H.degree y = 3 := by
          have := degree_lt_of_cliqueFree H h3 hc y; omega
        have hsum : ∑ v : W, H.degree v ≥ 12 := by
          have hsub_y : H.neighborFinset y ⊆ H.neighborFinset x := by
            intro z hz
            have hyz : H.Adj y z := (H.mem_neighborFinset y z).mp hz
            have hmem : z ∈ insert x (insert y (H.neighborFinset x)) := by rw [← huniv]; exact Finset.mem_univ z
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact (hnyx hyz.symm).elim
            · rcases Finset.mem_insert.mp hmem' with rfl | hzn
              · exact (H.loopless.irrefl z hyz).elim
              · exact hzn
          have hyeq : H.neighborFinset y = H.neighborFinset x :=
            Finset.eq_of_subset_of_card_le hsub_y (by rw [hNx_card, H.card_neighborFinset_eq_degree, hy_eq3])
          have hu2 : ∀ u ∈ H.neighborFinset x, 2 ≤ H.degree u := by
            intro u hu
            have hxy_sub : ({x, y} : Finset W) ⊆ H.neighborFinset u := by
              intro z hz
              rcases Finset.mem_insert.mp hz with hzx | hzy
              · rw [hzx]
                exact (H.mem_neighborFinset u x).mpr ((H.mem_neighborFinset x u).mp hu).symm
              · rw [Finset.mem_singleton.mp hzy]
                exact (H.mem_neighborFinset u y).mpr ((H.mem_neighborFinset y u).mp (hyeq ▸ hu)).symm
            rw [← H.card_neighborFinset_eq_degree]
            exact (Finset.card_pair hyx.symm ▸ Finset.card_le_card hxy_sub)
          rw [huniv, Finset.sum_insert (by
            simp only [Finset.mem_insert, H.notMem_neighborFinset_self, or_false]; exact hyx.symm),
            Finset.sum_insert (Finset.mem_sdiff.mp hy_mem).2, hx, hy_eq3]
          have h3u : 6 ≤ ∑ u ∈ H.neighborFinset x, H.degree u := by
            calc 6 = ∑ _u ∈ H.neighborFinset x, 2 := by simp [hNx_card]
              _ ≤ ∑ u ∈ H.neighborFinset x, H.degree u := Finset.sum_le_sum hu2
          omega
        have hdeg := Counting.sum_degrees_eq H
        omega
      have hsub : insert y (H.neighborFinset x) ⊆ Finset.univ.filter (fun v : W => H.degree v = 1 ∨ H.degree v = 2) := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · omega
        · exact hNx_deg u hu'
      calc 4 = (insert y (H.neighborFinset x)).card := by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy_mem).2, hNx_card]
        _ ≤ _ := Finset.card_le_card hsub
    · push Not at h3v
      have hle2 : ∀ v : W, H.degree v ≤ 2 := fun v => by
        have := degree_lt_of_cliqueFree H h3 hc v
        have := h3v v
        omega
      have hzero_le1 : (Finset.univ.filter fun v : W => H.degree v = 0).card ≤ 1 := by
        by_contra! h2
        obtain ⟨S, hSc, hcov⟩ := exists_vertex_cover_card_le (H.cliqueFinset 2) fun e he => by
          have := (H.mem_cliqueFinset_iff.mp he).card_eq
          exact Finset.card_pos.mp (by omega)
        have hpos_card : (Finset.univ.filter fun v : W => H.degree v ≠ 0).card ≤ 3 := by
          have hc1 := card_filter_add_not (Finset.univ : Finset W) (fun v => H.degree v = 0)
          rw [Finset.card_univ, hm] at hc1
          change (Finset.univ.filter fun v : W => H.degree v = 0).card +
            (Finset.univ.filter fun v : W => H.degree v ≠ 0).card = 5 at hc1
          omega
        -- 3 vertices with max degree <= 2 and K3-free have at most 2 edges, wait: actually if >=2 isolated vertices,
        -- remaining <=3 vertices have <=2 edges (K3-free), so 1 vertex covers all edges? Wait: if 3 verts form P3 (a-b-c), b covers ALL edges!
        -- So 1 vertex covers ALL edges of H, leaving 4 independent vertices!
        let P := Finset.univ.filter fun v : W => H.degree v ≠ 0
        have hne_e : (H.cliqueFinset 2).Nonempty := by
          have hge := edges_ge_sub_three H hc
          rw [hm] at hge
          exact Finset.card_pos.mp (by omega)
        -- Pick max-degree vertex in P: since e >= 2 and |P| <= 3, sum deg >= 4 on <= 3 vertices => some v has deg >= 2!
        -- Since max deg <= 2, some v has deg = 2; its 2 neighbors are non-adj (K3-free) and lie in P (|P| <= 3), so P = {v, a, b}, ALL edges touch v!
        have hsum4 : 4 ≤ ∑ v ∈ P, H.degree v := by
          have hsum_all : ∑ v ∈ P, H.degree v = ∑ v : W, H.degree v := by
            refine Finset.sum_subset (Finset.subset_univ P) fun v _ hv => ?_
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
            exact hv
          rw [hsum_all, Counting.sum_degrees_eq H]
          have := edges_ge_sub_three H hc
          omega
        have hex2 : ∃ v ∈ P, H.degree v = 2 := by
          by_contra! hlt2
          have hle1 : ∀ v ∈ P, H.degree v ≤ 1 := fun v hv => by
            have := hle2 v; have := hlt2 v hv; omega
          have hsum_le := Finset.sum_le_sum hle1
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
          have hP3 : P.card ≤ 3 := hpos_card
          omega
        obtain ⟨v, _, hv2⟩ := hex2
        have hind : Hᶜ.IsClique ((Finset.univ.erase v : Finset W) : Set W) := by
          intro a ha b hb hab
          refine ⟨hab, fun hadj => ?_⟩
          have haP : a ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun h0 => by
            have : 0 < H.degree a := by rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, (H.mem_neighborFinset a b).mpr hadj⟩
            omega⟩
          have hbP : b ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun h0 => by
            have : 0 < H.degree b := by rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨a, (H.mem_neighborFinset b a).mpr hadj.symm⟩
            omega⟩
          have hPsub : insert v (H.neighborFinset v) ⊆ P := by
            intro z hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun h0 => ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hzn
            · omega
            · have : 0 < H.degree z := by
                rw [← H.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset z v).mpr ((H.mem_neighborFinset v z).mp hzn).symm⟩
              omega
          have hPeq : insert v (H.neighborFinset v) = P := by
            apply Finset.eq_of_subset_of_card_le hPsub
            rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self v), H.card_neighborFinset_eq_degree, hv2]
            exact hpos_card
          rw [← hPeq] at haP hbP
          have han : a ∈ H.neighborFinset v := (Finset.mem_insert.mp haP).resolve_left (Finset.mem_erase.mp ha).1
          have hbn : b ∈ H.neighborFinset v := (Finset.mem_insert.mp hbP).resolve_left (Finset.mem_erase.mp hb).1
          exact h3 {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨(H.mem_neighborFinset v a).mp han, (H.mem_neighborFinset v b).mp hbn, hadj⟩)
        exact hc (Finset.univ.erase v) ⟨hind, by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hm]⟩
      have hc1 := card_filter_add_not (Finset.univ : Finset W) (fun v => H.degree v = 0)
      rw [Finset.card_univ, hm] at hc1
      have hsub : Finset.univ.filter (fun v : W => ¬H.degree v = 0) ⊆
          Finset.univ.filter (fun v : W => H.degree v = 1 ∨ H.degree v = 2) := by
        intro v hv
        have hd0 := (Finset.mem_filter.mp hv).2
        have hd2 := hle2 v
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
      have := Finset.card_le_card hsub
      omega
  have hpt : ∀ v : W, H.degree v ^ 2 + (if H.degree v = 1 ∨ H.degree v = 2 then 2 else 0) ≤ 3 * H.degree v := by
    intro v
    have hd := Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
    interval_cases H.degree v <;> simp
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Counting.sum_degrees_eq H] at hs
  have hsum_ind : ∑ v : W, (if H.degree v = 1 ∨ H.degree v = 2 then 2 else 0) =
      2 * (Finset.univ.filter fun v : W => H.degree v = 1 ∨ H.degree v = 2).card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Nat.mul_comm]
  omega

lemma local_m6_e3 (_h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (hm : Fintype.card W = 6)
    (he : (H.cliqueFinset 2).card = 3) :
    (∑ v : W, H.degree v ^ 2) = 6 ∧ ∀ v : W, H.degree v = 1 := by
  have hle1 : ∀ v : W, H.degree v ≤ 1 := by
    intro v
    by_contra! hge2
    let E' := (H.cliqueFinset 2).filter (v ∉ ·)
    have hE'_card : E'.card + H.degree v = 3 := by
      rw [← he, ← Counting.through_two H v]
      have h := card_filter_add_not (H.cliqueFinset 2) (fun e => v ∈ e)
      change ((H.cliqueFinset 2).filter (v ∈ ·)).card + E'.card = (H.cliqueFinset 2).card at h
      omega
    obtain ⟨S, hSc, hcov⟩ := exists_vertex_cover_card_le E' fun e he' => by
      have := (H.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp he').1).card_eq
      exact Finset.card_pos.mp (by omega)
    let T := insert v S
    have hTc : T.card ≤ 2 := (Finset.card_insert_le v S).trans (by omega)
    have hcovAll : ∀ e ∈ H.cliqueFinset 2, (e ∩ T).Nonempty := by
      intro e he'
      by_cases hv : v ∈ e
      · exact ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_insert_self v S⟩⟩
      · obtain ⟨x, hx⟩ := hcov e (Finset.mem_filter.mpr ⟨he', hv⟩)
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hx1, Finset.mem_insert_of_mem hx2⟩⟩
    have hind := indep_of_cover H T hcovAll
    have hrem : 4 ≤ (Finset.univ \ T).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hm]
      omega
    obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq hrem
    exact hc t ⟨hind.subset ht, htcard⟩
  have heq1 : ∀ v : W, H.degree v = 1 := by
    intro v
    by_contra hne
    have h0 : H.degree v = 0 := by have := hle1 v; omega
    have hsum := Counting.sum_degrees_eq H
    rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), h0, zero_add] at hsum
    have hle5 : ∑ x ∈ Finset.univ.erase v, H.degree x ≤ 5 := by
      calc ∑ x ∈ Finset.univ.erase v, H.degree x
          ≤ ∑ _x ∈ Finset.univ.erase v, 1 := Finset.sum_le_sum fun x _ => hle1 x
        _ = 5 := by simp [Finset.card_erase_of_mem, hm]
    omega
  refine ⟨?_, heq1⟩
  simp [heq1, hm]

lemma local_m6_e9 (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (hm : Fintype.card W = 6)
    (he : (H.cliqueFinset 2).card = 9) :
    (∑ v : W, H.degree v ^ 2) ≤ 54 ∧ ∀ v : W, H.degree v = 3 := by
  have hle3 : ∀ v : W, H.degree v ≤ 3 := fun v => Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
  have heq3 : ∀ v : W, H.degree v = 3 := by
    intro v
    by_contra hne
    have hlt : H.degree v ≤ 2 := by have := hle3 v; omega
    have hsum := Counting.sum_degrees_eq H
    rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum
    have hle15 : ∑ x ∈ Finset.univ.erase v, H.degree x ≤ 15 := by
      calc ∑ x ∈ Finset.univ.erase v, H.degree x
          ≤ ∑ _x ∈ Finset.univ.erase v, 3 := Finset.sum_le_sum fun x _ => hle3 x
        _ = 15 := by simp [Finset.card_erase_of_mem, hm]
    omega
  refine ⟨?_, heq3⟩
  simp [heq3, hm]

lemma local_m6_mid_s2 (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (hm : Fintype.card W = 6)
    (he4 : 4 ≤ (H.cliqueFinset 2).card) (he8 : (H.cliqueFinset 2).card ≤ 8) :
    (∑ v : W, H.degree v ^ 2) + 20 ≤ 8 * (H.cliqueFinset 2).card := by
  have hle3 : ∀ v : W, H.degree v ≤ 3 := fun v => Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
  by_cases h0 : ∃ v : W, H.degree v = 0
  · obtain ⟨v, hv0⟩ := h0
    let S := (Finset.univ : Finset W).erase v
    let G' := H.induce (S : Set W)
    have hScard : Fintype.card (S : Set W) = 5 := by simp [S, hm]
    have hG3 : G'.CliqueFree 3 := (H.cliqueFree_induce_iff (S : Set W) 3).mpr h3.cliqueFreeOn
    have hGc3 : G'ᶜ.CliqueFree 3 := by
      rw [induce_compl_eq, SimpleGraph.cliqueFree_induce_iff]
      intro t ht htc
      exact hc (insert v t) (htc.insert fun x hx => ⟨(Finset.mem_erase.mp (ht hx)).1.symm, fun hadj => by
        have : 0 < H.degree v := by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (H.mem_neighborFinset v x).mpr hadj⟩
        omega⟩)
    have hreg := five_k3i3_regular G' hG3 hGc3 hScard
    have hdeg_other : ∀ x : W, x ≠ v → H.degree x = 2 := by
      intro x hxv
      have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
      have h1 := hreg ⟨x, hxS⟩
      rw [degree_induce_eq] at h1
      have heq : S ∩ H.neighborFinset x = H.neighborFinset x := by
        ext y
        simp only [Finset.mem_inter, S, Finset.mem_erase, Finset.mem_univ, and_true, and_iff_right_iff_imp]
        intro hy hyv
        subst hyv
        have : 0 < H.degree y := by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (H.mem_neighborFinset y x).mpr ((H.mem_neighborFinset x y).mp hy).symm⟩
        omega
      rw [heq, H.card_neighborFinset_eq_degree] at h1
      exact h1
    have hs1 : ∑ x : W, H.degree x = 10 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv0, zero_add,
        Finset.sum_congr rfl fun x hx => hdeg_other x (Finset.mem_erase.mp hx).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hm]
      norm_num
    have hs2 : ∑ x : W, H.degree x ^ 2 = 20 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv0,
        Finset.sum_congr rfl fun x hx => by rw [hdeg_other x (Finset.mem_erase.mp hx).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hm]
      norm_num
    have hdeg := Counting.sum_degrees_eq H
    omega
  · push Not at h0
    have hge1 : ∀ v : W, 1 ≤ H.degree v := fun v => Nat.pos_of_ne_zero (h0 v)
    have h2ge2 : 2 ≤ (Finset.univ.filter fun v : W => H.degree v = 2).card := by
      by_contra! hlt2
      have hparity : (Finset.univ.filter fun v : W => H.degree v = 2).card = 0 := by
        have hmod : ∀ v : W, H.degree v % 2 = (if H.degree v = 2 then 0 else 1) % 2 := fun v => by
          have := hge1 v; have := hle3 v; interval_cases H.degree v <;> decide
        have hsum_m : (∑ v : W, H.degree v) % 2 = (∑ v : W, if H.degree v = 2 then 0 else 1) % 2 := by
          rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun v _ => hmod v, ← Finset.sum_nat_mod]
        have h0m : (∑ v : W, H.degree v) % 2 = 0 := by
          rw [Counting.sum_degrees_eq H]; omega
        have hnot2 : ∑ v : W, (if H.degree v = 2 then 0 else 1) =
            (Finset.univ.filter fun v : W => ¬H.degree v = 2).card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
        have htot := card_filter_add_not (Finset.univ : Finset W) (fun v => H.degree v = 2)
        rw [Finset.card_univ, hm] at htot
        omega
      have hall13 : ∀ v : W, H.degree v = 1 ∨ H.degree v = 3 := by
        intro v
        have hne2 : H.degree v ≠ 2 := fun h2 => by
          have : 0 < (Finset.univ.filter fun u : W => H.degree u = 2).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩⟩
          omega
        have := hge1 v; have := hle3 v; omega
      let A := Finset.univ.filter fun v : W => H.degree v = 3
      let B1 := Finset.univ.filter fun v : W => H.degree v = 1
      have hAB : A.card + B1.card = 6 := by
        have htot := card_filter_add_not (Finset.univ : Finset W) (fun v => H.degree v = 3)
        rw [Finset.card_univ, hm] at htot
        have hBeq : B1 = Finset.univ.filter (fun v : W => ¬H.degree v = 3) := by
          ext v; simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hall13 v; omega
        rw [hBeq]; exact htot
      have hsumA : ∑ v ∈ A, H.degree v = 3 * A.card := by
        rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hsumB : ∑ v ∈ B1, H.degree v = B1.card := by
        rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2, Finset.sum_const, smul_eq_mul, mul_one]
      have hsumAll : 3 * A.card + B1.card = 2 * (H.cliqueFinset 2).card := by
        have hdis : Disjoint A B1 := by
          rw [Finset.disjoint_left]
          intro v hvA hvB
          have := (Finset.mem_filter.mp hvA).2
          have := (Finset.mem_filter.mp hvB).2
          omega
        have hun : A ∪ B1 = Finset.univ := by
          ext v; simp only [A, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (hall13 v).symm
        have hdeg := Counting.sum_degrees_eq H
        rw [← hun, Finset.sum_union hdis, hsumA, hsumB] at hdeg
        omega
      -- Inside A, at most floor(A.card^2 / 4) edges by Mantel!
      -- By Counting.cut_balance on A: sum_{v in A} d(v) + e(A^c) = e(H) + e(A),
      -- and sum_{v in A} d(v) = 2*e(A) + e(A, B1) <= 2*e(A) + B1.card!
      have hcut := Counting.cut_balance H A
      rw [hsumA] at hcut
      have hA_mantel : 4 * ((H.cliqueFinset 2).filter (· ⊆ A)).card ≤ A.card ^ 2 := by
        rw [Counting.inside_eq_induced H A 2]
        have hm' := mantel_k3free (H.induce (A : Set W)) ((H.cliqueFree_induce_iff (A : Set W) 3).mpr h3.cliqueFreeOn)
        simpa using hm'
      -- Also e(H) - e(A^c) - e(A) = e(A, B1) <= B1.card, and sum_{v in A} d(v) = 2*e(A) + e(A, B1):
      -- From hcut: 3*A.card + e(A^c) = e(H) + e(A), so 2*e(A) + (e(H) - e(A) - e(A^c)) = 3*A.card,
      -- and e(A, B1) + 2*e(B1) = B1.card => e(A, B1) <= B1.card!
      -- Wait: 2*e(A^c) + (3*A.card - 2*e(A)) = sum_{v in B1} d(v) = B1.card!
      -- Check: 2*e(A) + e(A, B1) = 3*A.card AND e(A, B1) + 2*e(B1) = B1.card!
      -- Subtracting hcut from hsumAll: 3*A.card + B1.card = 2*e(H), and 3*A.card + e(A^c) = e(H) + e(A),
      -- so 2*e(A) + B1.card = 3*A.card + 2*e(A^c) >= 3*A.card!
      have h2eA : 3 * A.card ≤ 2 * ((H.cliqueFinset 2).filter (· ⊆ A)).card + B1.card := by omega
      have hA_cases : A.card = 1 ∨ A.card = 2 := by
        have : A.card ≤ 5 := by omega
        have : 1 ≤ A.card := by omega
        interval_cases hAc : A.card <;> omega
      rcases hA_cases with hA1 | hA2
      · -- A.card = 1, B1.card = 5, e = 4: one deg-3 vertex u and five deg-1 vertices => K_{1,3} + K_2 => I_4!
        obtain ⟨u, huA⟩ := Finset.card_eq_one.mp hA1
        have huA' : u ∈ A := by rw [huA]; exact Finset.mem_singleton_self u
        have hu3 : H.degree u = 3 := (Finset.mem_filter.mp huA').2
        have hNu : (H.neighborFinset u).card = 3 := by rw [H.card_neighborFinset_eq_degree, hu3]
        have hrest : (Finset.univ.erase u \ H.neighborFinset u).card = 2 := by
          have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun x hx =>
            Finset.mem_erase.mpr ⟨((H.mem_neighborFinset u x).mp hx).ne.symm, Finset.mem_univ x⟩
          have hc' := Finset.card_sdiff_of_subset hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hm, hNu] at hc'
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase u \ H.neighborFinset u).card by omega)
        have hind : Hᶜ.IsClique ((insert y (H.neighborFinset u) : Finset W) : Set W) := by
          intro a ha b hb hab
          refine ⟨hab, fun hadj => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact hab rfl
            · have hbu : b ≠ u := ((H.mem_neighborFinset u b).mp hb').ne.symm
              have hb1 : H.degree b = 1 := by
                have hbnotA : b ∉ A := by rw [huA, Finset.mem_singleton]; exact hbu
                have := hall13 b
                have hbne3 : H.degree b ≠ 3 := fun h => hbnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
                omega
              have hsub2 : ({u, a} : Finset W) ⊆ H.neighborFinset b := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hzu | hza
                · rw [hzu]; exact (H.mem_neighborFinset b u).mpr ((H.mem_neighborFinset u b).mp hb').symm
                · rw [Finset.mem_singleton.mp hza]; exact (H.mem_neighborFinset b a).mpr hadj.symm
              have hau : u ≠ a := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1.symm
              have hle := Finset.card_le_card hsub2
              rw [Finset.card_pair hau, H.card_neighborFinset_eq_degree, hb1] at hle
              omega
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · have hau : a ≠ u := ((H.mem_neighborFinset u a).mp ha').ne.symm
              have ha1 : H.degree a = 1 := by
                have hanotA : a ∉ A := by rw [huA, Finset.mem_singleton]; exact hau
                have := hall13 a
                have hane3 : H.degree a ≠ 3 := fun h => hanotA (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
                omega
              have hsub2 : ({u, b} : Finset W) ⊆ H.neighborFinset a := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hzu | hzb
                · rw [hzu]; exact (H.mem_neighborFinset a u).mpr ((H.mem_neighborFinset u a).mp ha').symm
                · rw [Finset.mem_singleton.mp hzb]; exact (H.mem_neighborFinset a b).mpr hadj
              have hbu : u ≠ b := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1.symm
              have hle := Finset.card_le_card hsub2
              rw [Finset.card_pair hbu, H.card_neighborFinset_eq_degree, ha1] at hle
              omega
            · exact h3 {u, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
                ⟨(H.mem_neighborFinset u a).mp ha', (H.mem_neighborFinset u b).mp hb', hadj⟩)
        exact hc _ ⟨hind, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy).2, hNu]⟩
      · -- A.card = 2, B1.card = 4: all edges touch A (since e(A^c) = 0 from hcut/hsumAll/hA_mantel!), so B1 is I_4!
        rw [hA2] at hA_mantel hcut hsumAll hAB h2eA
        have heA_eq1 : ((H.cliqueFinset 2).filter (· ⊆ A)).card = 1 := by omega
        have heAc_eq0 : ((H.cliqueFinset 2).filter (· ⊆ Aᶜ)).card = 0 := by omega
        have hindB1 : Hᶜ.IsClique (B1 : Set W) := by
          intro a ha b hb hab
          refine ⟨hab, fun hadj => ?_⟩
          have hmem : ({a, b} : Finset W) ∈ (H.cliqueFinset 2).filter (· ⊆ Aᶜ) := by
            refine Finset.mem_filter.mpr ⟨H.mem_cliqueFinset_iff.mpr
              ⟨by simpa [SimpleGraph.isClique_pair, hab] using hadj, Finset.card_pair hab⟩, ?_⟩
            intro x hx
            rw [Finset.mem_compl]
            intro hxA
            have hx3 := (Finset.mem_filter.mp hxA).2
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · have := (Finset.mem_filter.mp ha).2; omega
            · rw [Finset.mem_singleton.mp hxb] at hx3
              have := (Finset.mem_filter.mp hb).2; omega
          have : 0 < ((H.cliqueFinset 2).filter (· ⊆ Aᶜ)).card := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        exact hc B1 ⟨hindB1, by omega⟩
    have hpt : ∀ v : W, H.degree v ^ 2 + 3 + (if H.degree v = 2 then 1 else 0) = 4 * H.degree v := fun v => by
      have := hge1 v; have := hle3 v; interval_cases H.degree v <;> simp
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset W)) rfl fun v _ => hpt v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm,
      smul_eq_mul, ← Finset.mul_sum, Counting.sum_degrees_eq H] at hs
    have hind2 : ∑ v : W, (if H.degree v = 2 then 1 else 0) =
        (Finset.univ.filter fun v : W => H.degree v = 2).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    omega

lemma local_m7_bounds (h3 : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 4) (hm : Fintype.card W = 7) :
    6 ≤ (H.cliqueFinset 2).card ∧ (∑ v : W, H.degree v ^ 2) + 38 ≤ 10 * (H.cliqueFinset 2).card := by
  have hge1 : ∀ v : W, 1 ≤ H.degree v := fun v => by
    have h1 := nonneighbors_card H v
    have h2 := nondeg_le_five_of_k3i4 H h3 hc v
    omega
  have hle3 : ∀ v : W, H.degree v ≤ 3 := fun v => Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H h3 hc v)
  have hdeg1_le2 : (Finset.univ.filter fun v : W => H.degree v = 1).card ≤ 2 := by
    by_cases hex : ∃ u : W, H.degree u = 1
    · obtain ⟨u, hu1⟩ := hex
      obtain ⟨w, hwu⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree]; exact hu1)
      have huw : H.Adj u w := (H.mem_neighborFinset u w).mp (by rw [hwu]; simp)
      let S := (Finset.univ : Finset W) \ {u, w}
      let G' := H.induce (S : Set W)
      have hScard : Fintype.card (S : Set W) = 5 := by
        have hsub : ({u, w} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
        rw [card_coe_finset, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_pair huw.ne, hm]
      have hG3 : G'.CliqueFree 3 := (H.cliqueFree_induce_iff (S : Set W) 3).mpr h3.cliqueFreeOn
      have hGc3 : G'ᶜ.CliqueFree 3 := by
        rw [induce_compl_eq, SimpleGraph.cliqueFree_induce_iff]
        intro t ht htc
        exact hc (insert u t) (htc.insert fun x hx => by
          have hxS := ht hx
          have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp hxS).2 (by rw [h]; simp)
          have hxw : x ≠ w := fun h => (Finset.mem_sdiff.mp hxS).2 (by rw [h]; simp)
          refine ⟨hxu.symm, fun hadj => ?_⟩
          have : x ∈ ({w} : Finset W) := by rw [← hwu]; exact (H.mem_neighborFinset u x).mpr hadj
          exact hxw (Finset.mem_singleton.mp this))
      have hreg := five_k3i3_regular G' hG3 hGc3 hScard
      have hge2_S : ∀ x ∈ S, 2 ≤ H.degree x := by
        intro x hx
        have h1 := hreg ⟨x, hx⟩
        rw [degree_induce_eq] at h1
        dsimp only at h1
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := H.neighborFinset x))
        rw [H.card_neighborFinset_eq_degree] at hle
        omega
      have hsub : Finset.univ.filter (fun v : W => H.degree v = 1) ⊆ {u, w} := by
        intro x hx
        have hx1 := (Finset.mem_filter.mp hx).2
        by_contra hnot
        have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
        have := hge2_S x hxS
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · push Not at hex
      have : Finset.univ.filter (fun v : W => H.degree v = 1) = ∅ := by
        ext v; simp [hex v]
      rw [this, Finset.card_empty]; omega
  constructor
  · have hpt : ∀ v : W, 2 - (if H.degree v = 1 then 1 else 0) ≤ H.degree v := fun v => by
      have := hge1 v; split_ifs <;> omega
    have hpt' : ∀ v : W, 2 ≤ H.degree v + (if H.degree v = 1 then 1 else 0) := fun v => by
      have := hge1 v; split_ifs <;> omega
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt' v
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm, smul_eq_mul,
      Counting.sum_degrees_eq H] at hs
    have hind1 : ∑ v : W, (if H.degree v = 1 then 1 else 0) =
        (Finset.univ.filter fun v : W => H.degree v = 1).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    omega
  · have hpt : ∀ v : W, H.degree v ^ 2 + 6 = 5 * H.degree v + (if H.degree v = 1 then 2 else 0) := fun v => by
      have := hge1 v; have := hle3 v; interval_cases H.degree v <;> simp
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset W)) rfl fun v _ => hpt v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm,
      smul_eq_mul, ← Finset.mul_sum, Counting.sum_degrees_eq H] at hs
    have hind1 : ∑ v : W, (if H.degree v = 1 then 2 else 0) =
        2 * (Finset.univ.filter fun v : W => H.degree v = 1).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Nat.mul_comm]
    omega

end BasicGraph

section MainProof

variable {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]

lemma triangle_balance_sum (red : B.CliqueFree 4) :
    (∑ w : V, ((B.cliqueFinset 3).filter (· ⊆ Bᶜ.neighborFinset w)).card) +
      (∑ v : V, B.degree v * ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) =
    Fintype.card V * (B.cliqueFinset 3).card +
      ∑ e ∈ B.cliqueFinset 2, (Finset.univ.filter fun w : V => e ⊆ B.neighborFinset w).card ^ 2 := by
  have h := Finset.sum_congr (s₁ := B.cliqueFinset 3) rfl fun T hT => Excess.triangle_balance B red T hT
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have s1 : ∑ T ∈ B.cliqueFinset 3, (Finset.univ.filter fun w : V => T ⊆ (B.neighborFinset w)ᶜ).card =
      ∑ w : V, ((B.cliqueFinset 3).filter (· ⊆ Bᶜ.neighborFinset w)).card := by
    have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (w : V) (T : Finset V) => T ⊆ (B.neighborFinset w)ᶜ) (s := Finset.univ) (t := B.cliqueFinset 3)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
    rw [← hb]
    exact Finset.sum_congr rfl fun w _ => by rw [Excess.anti_tri]
  have s2 : ∑ T ∈ B.cliqueFinset 3, ∑ x ∈ T, B.degree x =
      ∑ v : V, B.degree v * ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card := by
    have hb := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
      (fun (T : Finset V) (v : V) => v ∈ T) (s := B.cliqueFinset 3) (t := Finset.univ)
      (f := fun _ v => B.degree v)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.sum_const, smul_eq_mul] at hb
    have hT : ∀ T ∈ B.cliqueFinset 3, Finset.univ.filter (· ∈ T) = T := fun T _ => by ext; simp
    rw [Finset.sum_congr rfl fun T hT' => by rw [hT T hT']] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Counting.through_eq_inside_neighbors B v 2, Nat.mul_comm]
  have s3 : ∑ T ∈ B.cliqueFinset 3, ∑ e ∈ (B.cliqueFinset 2).filter (· ⊆ T),
        (Finset.univ.filter fun w : V => e ⊆ B.neighborFinset w).card =
      ∑ e ∈ B.cliqueFinset 2, (Finset.univ.filter fun w : V => e ⊆ B.neighborFinset w).card ^ 2 := by
    have hb := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
      (fun (T : Finset V) (e : Finset V) => e ⊆ T) (s := B.cliqueFinset 3) (t := B.cliqueFinset 2)
      (f := fun _ e => (Finset.univ.filter fun w : V => e ⊆ B.neighborFinset w).card)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.sum_const, smul_eq_mul] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Excess.tri_through_edge B e he, sq]
  have s4 : ∑ _T ∈ B.cliqueFinset 3, Fintype.card V = Fintype.card V * (B.cliqueFinset 3).card := by
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [s1, s2, s3, s4] at h
  exact h

lemma triangle_balance_compl_twice (blue : Bᶜ.CliqueFree 4) :
    2 * (∑ w : V, ((Bᶜ.cliqueFinset 3).filter (· ⊆ B.neighborFinset w)).card) +
      2 * (∑ v : V, Bᶜ.degree v * ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card) =
    2 * Fintype.card V * (Bᶜ.cliqueFinset 3).card +
      ∑ v : V, ∑ x ∈ Bᶜ.neighborFinset v, (Bᶜ.neighborFinset v ∩ Bᶜ.neighborFinset x).card ^ 2 := by
  have hb := triangle_balance_sum Bᶜ blue
  have hcc : ∀ w : V, Bᶜᶜ.neighborFinset w = B.neighborFinset w := fun w => by
    ext x; simp [compl_compl]
  simp_rw [hcc] at hb
  have hs := Excess.sum_pairs Bᶜ (fun e => (Finset.univ.filter fun w : V => e ⊆ Bᶜ.neighborFinset w).card ^ 2)
  simp only [Excess.pair_common] at hs
  linarith

lemma arith_tight_cases (c4 c5 c6 c7 c8 k56 k63 k69 t slackSum : ℕ)
    (ht17 : t < 18)
    (hmaster : 14 * t + 2 * (k56 + k63 + k69) ≥ 248 + 8 * c4 + 4 * c7 + 8 * c8 + slackSum)
    (hcounts_sum : c4 + c5 + c6 + c7 + c8 = 13)
    (hcounts_deg : 4 * c4 + 5 * c5 + 6 * c6 + 7 * c7 + 8 * c8 = 70)
    (hk56_le : k56 ≤ c5)
    (hk6_le : k63 + k69 ≤ c6)
    (hbudget : c4 + 2 * c5 + 3 * c6 + 6 * c7 + 8 * c8 + 4 * k56 + 6 * k69 + (c6 - k63 - k69) ≤ 3 * t)
    (h56_sum_slack : k56 * (2 * (k63 + 5)) ≤ slackSum + k56 * (2 * (c6 + 2 * c7 + 3 * c8)))
    (h69_bound : 1 ≤ k69 → k63 + 3 ≤ c6 + 2 * c7 + 3 * c8) :
    c4 = 0 ∧ c5 = 8 ∧ c6 = 5 ∧ c7 = 0 ∧ c8 = 0 ∧ k56 = 0 ∧
      slackSum = 0 ∧ t = 17 ∧ ((k63 = 5 ∧ k69 = 0) ∨ (k63 = 2 ∧ k69 = 3)) := by
  by_cases hk56 : k56 = 0
  · by_cases hk69 : k69 = 0
    · omega
    · have h69b := h69_bound (by omega)
      omega
  · have h56_le : k56 ≤ 5 := by omega
    have hk56_pos : 1 ≤ k56 := by omega
    by_cases hk69 : k69 = 0
    · interval_cases k56 <;> omega
    · have h69b := h69_bound (by omega)
      interval_cases k56 <;> omega

lemma local_av_bound (red : B.CliqueFree 4) (blue : Bᶜ.CliqueFree 4) (v : V)
    (hr : 4 ≤ B.degree v ∧ B.degree v ≤ 8)
    (htm : (B.degree v = 4 → 1 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
           (B.degree v = 5 → 2 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
           (B.degree v = 6 → 3 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
           (B.degree v = 7 → 6 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
           (B.degree v = 8 → 8 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card)) :
    2 * ((Bᶜ.cliqueFinset 3).filter (· ⊆ B.neighborFinset v)).card +
      2 * ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card ≤
      (if B.degree v = 4 then 8 else if B.degree v = 5 then 12 else if B.degree v = 6 then 20
       else if B.degree v = 7 then 32 else 64) +
      (if (B.degree v = 5 ∧ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card = 6) ∨
          (B.degree v = 6 ∧ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card = 3) ∨
          (B.degree v = 6 ∧ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card = 9)
       then 2 else 0) := by
  let H := B.induce (B.neighborFinset v : Set V)
  let tvv := ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card
  let avv := ((Bᶜ.cliqueFinset 3).filter (· ⊆ B.neighborFinset v)).card
  have hH3 : H.CliqueFree 3 := neighbor_induce_cliqueFree B red v
  have hHc4 : Hᶜ.CliqueFree 4 := indep_induce_cliqueFree B blue _
  have hHcard : Fintype.card (B.neighborFinset v : Set V) = B.degree v := by
    rw [card_coe_finset, B.card_neighborFinset_eq_degree]
  have htv_eq : tvv = (H.cliqueFinset 2).card := Counting.inside_eq_induced B (B.neighborFinset v) 2
  have hav_eq : avv = (Hᶜ.cliqueFinset 3).card := by
    rw [card_cliqueFinset_induce_compl B, ← Counting.inside_eq_induced Bᶜ (B.neighborFinset v) 3]
  have hg := goodman_k3free H hH3 (by rw [hHcard]; omega)
  rw [hHcard, ← htv_eq, ← hav_eq] at hg
  have hmantel := mantel_k3free H hH3
  rw [hHcard, ← htv_eq] at hmantel
  have hs6 := sum_sq_le_six_mul_edges H hH3 hHc4
  rw [← htv_eq] at hs6
  change 2 * avv + 2 * tvv ≤
    (if B.degree v = 4 then 8 else if B.degree v = 5 then 12 else if B.degree v = 6 then 20
     else if B.degree v = 7 then 32 else 64) +
    (if (B.degree v = 5 ∧ tvv = 6) ∨ (B.degree v = 6 ∧ tvv = 3) ∨ (B.degree v = 6 ∧ tvv = 9)
     then 2 else 0)
  have hd_cases : B.degree v = 4 ∨ B.degree v = 5 ∨ B.degree v = 6 ∨ B.degree v = 7 ∨ B.degree v = 8 := by omega
  rcases hd_cases with h | h | h | h | h
  · have hl4 := local_m4_s2 H hH3 hHc4 (by rw [hHcard, h])
    rw [← htv_eq] at hl4
    rw [h] at hg; simp [h]; omega
  · have htv6 : tvv ≤ 6 := by rw [h] at hmantel; omega
    by_cases h6 : tvv = 6
    · have hl5 := (local_m5_e6 H hH3 hHc4 (by rw [hHcard, h]) (by rw [← htv_eq]; exact h6)).1
      rw [h] at hg; simp [h, h6]; omega
    · have hl5 := local_m5_le5_s2 H hH3 hHc4 (by rw [hHcard, h]) (by rw [← htv_eq]; omega)
      rw [← htv_eq] at hl5
      rw [h] at hg; simp [h, h6]; omega
  · have htv9 : tvv ≤ 9 := by rw [h] at hmantel; omega
    have htv3 : 3 ≤ tvv := htm.2.2.1 h
    by_cases h3e : tvv = 3
    · have hl6 := (local_m6_e3 H hH3 hHc4 (by rw [hHcard, h]) (by rw [← htv_eq]; exact h3e)).1
      rw [h] at hg; simp [h, h3e]; omega
    · by_cases h9e : tvv = 9
      · have hl6 := (local_m6_e9 H hH3 hHc4 (by rw [hHcard, h]) (by rw [← htv_eq]; exact h9e)).1
        rw [h] at hg; simp [h, h9e]; omega
      · have hl6 := local_m6_mid_s2 H hH3 hHc4 (by rw [hHcard, h]) (by rw [← htv_eq]; omega) (by rw [← htv_eq]; omega)
        rw [← htv_eq] at hl6
        rw [h] at hg; simp [h, h3e, h9e]; omega
  · have hl7 := (local_m7_bounds H hH3 hHc4 (by rw [hHcard, h])).2
    rw [← htv_eq] at hl7
    rw [h] at hg; simp [h]; omega
  · have htv8 : 8 ≤ tvv := htm.2.2.2.2 h
    rw [h] at hg; simp [h]; omega

lemma local_tb_max (hV : Fintype.card V = 13) (red : B.CliqueFree 4) (blue : Bᶜ.CliqueFree 4) (v : V) :
    (B.degree v = 4 → ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card ≤ 12) ∧
    (B.degree v = 5 → ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card ≤ 10) ∧
    (B.degree v = 6 → ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card ≤ 9) ∧
    (B.degree v = 7 → ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card ≤ 6) ∧
    (B.degree v = 8 → ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card ≤ 4) := by
  let H := Bᶜ.induce (Bᶜ.neighborFinset v : Set V)
  have hH3 : H.CliqueFree 3 := neighbor_induce_cliqueFree Bᶜ blue v
  have hHc4 : Hᶜ.CliqueFree 4 := indep_induce_cliqueFree Bᶜ (by simpa [compl_compl] using red) _
  have hHcard : Fintype.card (Bᶜ.neighborFinset v : Set V) = Bᶜ.degree v := by
    rw [card_coe_finset, Bᶜ.card_neighborFinset_eq_degree]
  have htb_eq : ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card = (H.cliqueFinset 2).card :=
    Counting.inside_eq_induced Bᶜ (Bᶜ.neighborFinset v) 2
  have hmantel := mantel_k3free H hH3
  have hdeg3 : 2 * (H.cliqueFinset 2).card ≤ 3 * Bᶜ.degree v := by
    have hs := Counting.sum_degrees_eq H
    have hle : ∑ u : (Bᶜ.neighborFinset v : Set V), H.degree u ≤ 3 * Bᶜ.degree v := by
      calc ∑ u : (Bᶜ.neighborFinset v : Set V), H.degree u
          ≤ ∑ _u : (Bᶜ.neighborFinset v : Set V), 3 := Finset.sum_le_sum fun u _ =>
            Nat.lt_succ_iff.mp (degree_lt_of_cliqueFree H hH3 hHc4 u)
        _ = 3 * Bᶜ.degree v := by rw [Finset.sum_const, Finset.card_univ, hHcard, smul_eq_mul, Nat.mul_comm]
    omega
  rw [hHcard] at hmantel
  rw [← htb_eq] at hmantel hdeg3
  have hadd : Bᶜ.degree v + B.degree v = 12 := by have := nonneighbors_card B v; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hd' : Bᶜ.degree v = 8 := by omega
    rw [hd'] at hmantel hdeg3; omega
  · intro h; have hd' : Bᶜ.degree v = 7 := by omega
    rw [hd'] at hmantel hdeg3; omega
  · intro h; have hd' : Bᶜ.degree v = 6 := by omega
    rw [hd'] at hmantel hdeg3; omega
  · intro h; have hd' : Bᶜ.degree v = 5 := by omega
    rw [hd'] at hmantel hdeg3; omega
  · intro h; have hd' : Bᶜ.degree v = 4 := by omega
    rw [hd'] at hmantel hdeg3; omega

lemma local_tv_min (red : B.CliqueFree 4) (blue : Bᶜ.CliqueFree 4) (v : V) :
    (B.degree v = 4 → 1 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
    (B.degree v = 5 → 2 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
    (B.degree v = 6 → 3 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
    (B.degree v = 7 → 6 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) ∧
    (B.degree v = 8 → 8 ≤ ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card) := by
  let H := B.induce (B.neighborFinset v : Set V)
  have hH3 : H.CliqueFree 3 := neighbor_induce_cliqueFree B red v
  have hHc4 : Hᶜ.CliqueFree 4 := indep_induce_cliqueFree B blue _
  have hHcard : Fintype.card (B.neighborFinset v : Set V) = B.degree v := by
    rw [card_coe_finset, B.card_neighborFinset_eq_degree]
  have htv_eq : ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card = (H.cliqueFinset 2).card :=
    Counting.inside_eq_induced B (B.neighborFinset v) 2
  have hsub3 := edges_ge_sub_three H hHc4
  rw [hHcard, ← htv_eq] at hsub3
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => ?_, fun h => ?_⟩
  · have hl7 := local_m7_bounds H hH3 hHc4 (by rw [hHcard, h])
    rw [← htv_eq] at hl7
    exact hl7.1
  · have hge2 : ∀ u : (B.neighborFinset v : Set V), 2 ≤ H.degree u := fun u => by
      have h1 := nonneighbors_card H u
      have h2 := nondeg_le_five_of_k3i4 H hH3 hHc4 u
      rw [hHcard, h] at h1
      omega
    have hs := Counting.sum_degrees_eq H
    have h16 : 16 ≤ ∑ u : (B.neighborFinset v : Set V), H.degree u := by
      calc 16 = ∑ _u : (B.neighborFinset v : Set V), 2 := by
            rw [Finset.sum_const, Finset.card_univ, hHcard, h]; rfl
        _ ≤ ∑ u : (B.neighborFinset v : Set V), H.degree u := Finset.sum_le_sum fun u _ => hge2 u
    rw [← htv_eq] at hs
    omega

lemma main_bound (hV : Fintype.card V = 13) (red : B.CliqueFree 4) (blue : Bᶜ.CliqueFree 4)
    (hE : (B.cliqueFinset 2).card = 35) :
    18 ≤ (B.cliqueFinset 3).card := by
  by_contra! ht17
  let t := (B.cliqueFinset 3).card
  let tbar := (Bᶜ.cliqueFinset 3).card
  let d : V → ℕ := fun v => B.degree v
  let d' : V → ℕ := fun v => Bᶜ.degree v
  let tv : V → ℕ := fun v => ((B.cliqueFinset 2).filter (· ⊆ B.neighborFinset v)).card
  let tb : V → ℕ := fun v => ((Bᶜ.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card
  let av : V → ℕ := fun v => ((Bᶜ.cliqueFinset 3).filter (· ⊆ B.neighborFinset v)).card
  let sb : V → ℕ := fun v => ∑ x ∈ Bᶜ.neighborFinset v, (Bᶜ.neighborFinset v ∩ Bᶜ.neighborFinset x).card ^ 2
  have hd_sum : ∑ v : V, d v = 70 := by
    have := Counting.sum_degrees_eq B; rw [hE] at this; exact this
  have htv_sum : ∑ v : V, tv v = 3 * t := by
    simpa [tv, t, Nat.mul_comm] using Counting.sum_inside_neighbors B 2
  have htb_sum : ∑ v : V, tb v = 3 * tbar := by
    simpa [tb, tbar, Nat.mul_comm] using Counting.sum_inside_neighbors Bᶜ 2
  have hd_add : ∀ v : V, d' v + d v = 12 := fun v => by
    have := nonneighbors_card B v
    rw [hV] at this
    dsimp [d, d']
    omega
  have hnb_k3i4 : ∀ v : V,
      (B.induce (B.neighborFinset v : Set V)).CliqueFree 3 ∧
      ((B.induce (B.neighborFinset v : Set V))ᶜ).CliqueFree 4 := fun v =>
    ⟨neighbor_induce_cliqueFree B red v, indep_induce_cliqueFree B blue _⟩
  have hanti_k3i4 : ∀ v : V,
      (Bᶜ.induce (Bᶜ.neighborFinset v : Set V)).CliqueFree 3 ∧
      ((Bᶜ.induce (Bᶜ.neighborFinset v : Set V))ᶜ).CliqueFree 4 := fun v =>
    ⟨neighbor_induce_cliqueFree Bᶜ blue v, indep_induce_cliqueFree Bᶜ (by simpa [compl_compl] using red) _⟩
  have hd_range : ∀ v : V, 4 ≤ d v ∧ d v ≤ 8 := fun v => by
    have h1 := ramsey34 _ (hnb_k3i4 v).1 (hnb_k3i4 v).2
    have h2 := ramsey34 _ (hanti_k3i4 v).1 (hanti_k3i4 v).2
    rw [card_coe_finset, B.card_neighborFinset_eq_degree] at h1
    rw [card_coe_finset, Bᶜ.card_neighborFinset_eq_degree] at h2
    have := hd_add v
    dsimp [d, d'] at this ⊢
    omega
  have hgood : 2 * (t + tbar) + 268 = ∑ v : V, d v ^ 2 := by
    have hg := goodman_general B (by omega)
    rw [hV, hE] at hg
    change 6 * (t + tbar) + 6 * (13 - 1) * 35 = 3 * ∑ v : V, d v ^ 2 + 13 * (13 - 1) * (13 - 2) at hg
    omega
  have hbal : 2 * (∑ v : V, av v) + 2 * (∑ v : V, d' v * tb v) = 26 * tbar + ∑ v : V, sb v := by
    have h := triangle_balance_compl_twice B blue
    rw [hV] at h
    exact h
  -- Per-vertex induced graph properties
  have htv_eq : ∀ v : V, tv v = ((B.induce (B.neighborFinset v : Set V)).cliqueFinset 2).card := fun v =>
    Counting.inside_eq_induced B (B.neighborFinset v) 2
  have htb_eq : ∀ v : V, tb v = ((Bᶜ.induce (Bᶜ.neighborFinset v : Set V)).cliqueFinset 2).card := fun v =>
    Counting.inside_eq_induced Bᶜ (Bᶜ.neighborFinset v) 2
  have hav_eq : ∀ v : V, av v = (((B.induce (B.neighborFinset v : Set V))ᶜ).cliqueFinset 3).card := fun v => by
    rw [card_cliqueFinset_induce_compl B, ← Counting.inside_eq_induced Bᶜ (B.neighborFinset v) 3]
  have hsb_eq : ∀ v : V, sb v = ∑ u : (Bᶜ.neighborFinset v : Set V), (Bᶜ.induce (Bᶜ.neighborFinset v : Set V)).degree u ^ 2 := fun v =>
    (sum_sq_degree_induce Bᶜ (Bᶜ.neighborFinset v)).symm
  -- Vertex cut balance: tv v + tb v + 35 = (∑ u ∈ B.neighborFinset v, d u) + (d' v).choose 2
  have hcut : ∀ v : V, tv v + tb v + 35 = (∑ u ∈ B.neighborFinset v, d u) + (d' v).choose 2 := by
    intro v
    have hc1 := Counting.cut_balance B (B.neighborFinset v)
    rw [Counting.anti_edges_eq B v, hE] at hc1
    have hc2 := card_edges_inside_add_compl B (Bᶜ.neighborFinset v)
    rw [Bᶜ.card_neighborFinset_eq_degree] at hc2
    change (∑ u ∈ B.neighborFinset v, d u) + ((B.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card = 35 + tv v at hc1
    change ((B.cliqueFinset 2).filter (· ⊆ Bᶜ.neighborFinset v)).card + tb v = (d' v).choose 2 at hc2
    omega
  -- Per-vertex tb upper bounds and tv lower bounds
  have htb_max : ∀ v : V,
      (d v = 4 → tb v ≤ 12) ∧ (d v = 5 → tb v ≤ 10) ∧ (d v = 6 → tb v ≤ 9) ∧
      (d v = 7 → tb v ≤ 6) ∧ (d v = 8 → tb v ≤ 4) := fun v =>
    local_tb_max B hV red blue v
  have htv_min : ∀ v : V,
      (d v = 4 → 1 ≤ tv v) ∧ (d v = 5 → 2 ≤ tv v) ∧ (d v = 6 → 3 ≤ tv v) ∧
      (d v = 7 → 6 ≤ tv v) ∧ (d v = 8 → 8 ≤ tv v) := fun v =>
    local_tv_min B red blue v
  have htb_min : ∀ v : V, d v = 6 → 3 ≤ tb v := by
    intro v hv6
    let H := Bᶜ.induce (Bᶜ.neighborFinset v : Set V)
    have hHcard : Fintype.card (Bᶜ.neighborFinset v : Set V) = 6 := by
      rw [card_coe_finset, Bᶜ.card_neighborFinset_eq_degree]
      have := hd_add v; dsimp [d'] at this; omega
    have hsub3 := edges_ge_sub_three H (hanti_k3i4 v).2
    rw [hHcard, ← htb_eq v] at hsub3
    omega
  -- Define Cb, Ca, bonus, slack_b per vertex
  let Cb : V → ℕ := fun v =>
    if d v = 4 then 96 else if d v = 5 then 62 else if d v = 6 then 36 else if d v = 7 then 22 else 8
  let slack : V → ℕ := fun v =>
    if d v = 4 then 4 * (12 - tb v)
    else if d v = 5 then 2 * (10 - tb v)
    else if d v = 7 then 2 * (6 - tb v)
    else 0
  have hsb_bound : ∀ v : V, 2 * d' v * tb v + slack v ≤ sb v + 2 * tb v + Cb v := by
    intro v
    let H := Bᶜ.induce (Bᶜ.neighborFinset v : Set V)
    have hHcard : Fintype.card (Bᶜ.neighborFinset v : Set V) = d' v := by
      rw [card_coe_finset, Bᶜ.card_neighborFinset_eq_degree]
    have hs10 := sum_sq_ge_ten_sub_six H
    have hs6 := sum_sq_ge_six_sub_two H
    rw [hHcard, ← htb_eq v, ← hsb_eq v] at hs10 hs6
    have hadd := hd_add v
    have htm := htb_max v
    have hr := hd_range v
    dsimp [Cb, slack]
    have hd_cases : d v = 4 ∨ d v = 5 ∨ d v = 6 ∨ d v = 7 ∨ d v = 8 := by omega
    rcases hd_cases with h | h | h | h | h
    · have hd' : d' v = 8 := by omega
      have := htm.1 h; simp [h, hd'] at hs10 hs6 ⊢; omega
    · have hd' : d' v = 7 := by omega
      have := htm.2.1 h; simp [h, hd'] at hs10 hs6 ⊢; omega
    · have hd' : d' v = 6 := by omega
      have := htm.2.2.1 h; simp [h, hd'] at hs10 hs6 ⊢; omega
    · have hd' : d' v = 5 := by omega
      have := htm.2.2.2.1 h; simp [h, hd'] at hs10 hs6 ⊢; omega
    · have hd' : d' v = 4 := by omega
      have := htm.2.2.2.2 h; simp [h, hd'] at hs10 hs6 ⊢; omega
  let Ca : V → ℕ := fun v =>
    if d v = 4 then 8 else if d v = 5 then 12 else if d v = 6 then 20 else if d v = 7 then 32 else 64
  let is56 : V → Prop := fun v => d v = 5 ∧ tv v = 6
  let is63 : V → Prop := fun v => d v = 6 ∧ tv v = 3
  let is69 : V → Prop := fun v => d v = 6 ∧ tv v = 9
  let bonus : V → ℕ := fun v => if is56 v ∨ is63 v ∨ is69 v then 2 else 0
  have hav_bound : ∀ v : V, 2 * av v + 2 * tv v ≤ Ca v + bonus v := fun v =>
    local_av_bound B red blue v (hd_range v) (htv_min v)
  -- Master inequality!
  let c4 := (Finset.univ.filter fun v : V => d v = 4).card
  let c5 := (Finset.univ.filter fun v : V => d v = 5).card
  let c6 := (Finset.univ.filter fun v : V => d v = 6).card
  let c7 := (Finset.univ.filter fun v : V => d v = 7).card
  let c8 := (Finset.univ.filter fun v : V => d v = 8).card
  let k56 := (Finset.univ.filter is56).card
  let k63 := (Finset.univ.filter is63).card
  let k69 := (Finset.univ.filter is69).card
  have hsum_bonus : ∑ v : V, bonus v = 2 * (k56 + k63 + k69) := by
    have hdis1 : Disjoint (Finset.univ.filter is56) (Finset.univ.filter is63) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hdis2 : Disjoint (Finset.univ.filter is56 ∪ Finset.univ.filter is63) (Finset.univ.filter is69) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · have := (Finset.mem_filter.mp h1').2; omega
      · have := (Finset.mem_filter.mp h1').2; omega
    have hun : Finset.univ.filter (fun v : V => is56 v ∨ is63 v ∨ is69 v) =
        (Finset.univ.filter is56 ∪ Finset.univ.filter is63) ∪ Finset.univ.filter is69 := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hcard_u : (Finset.univ.filter fun v : V => is56 v ∨ is63 v ∨ is69 v).card = k56 + k63 + k69 := by
      rw [hun, Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1]
    dsimp [bonus]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Nat.mul_comm, hcard_u]
  have hpot : ∀ v : V,
      10 * d v ^ 2 + 464 =
        Ca v + Cb v + 128 * d v +
          (if d v = 4 then 8 else if d v = 7 then 4 else if d v = 8 then 8 else 0) := by
    intro v
    have hr := hd_range v
    have hc : d v = 4 ∨ d v = 5 ∨ d v = 6 ∨ d v = 7 ∨ d v = 8 := by omega
    rcases hc with h | h | h | h | h <;> simp [Ca, Cb, h]
  have hpot_sum : 10 * (∑ v : V, d v ^ 2) + 13 * 464 =
      (∑ v : V, Ca v) + (∑ v : V, Cb v) + 128 * 70 + (8 * c4 + 4 * c7 + 8 * c8) := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => hpot v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul, hd_sum] at hs
    have hrem : ∑ v : V, (if d v = 4 then 8 else if d v = 7 then 4 else if d v = 8 then 8 else 0) =
        8 * c4 + 4 * c7 + 8 * c8 := by
      have hsplit : ∀ v : V,
          (if d v = 4 then 8 else if d v = 7 then 4 else if d v = 8 then 8 else 0) =
          (if d v = 4 then 8 else 0) + (if d v = 7 then 4 else 0) + (if d v = 8 then 8 else 0) := fun v => by
        obtain ⟨h1, h2⟩ := hd_range v; interval_cases d v <;> simp
      rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul]
      dsimp [c4, c7, c8]
      ring
    linarith
  have hsum_av := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hav_bound v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    htv_sum, hsum_bonus] at hsum_av
  have hsum_sb := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hsb_bound v
  simp_rw [mul_assoc] at hsum_sb
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, htb_sum] at hsum_sb
  have hmaster : 14 * t + 2 * (k56 + k63 + k69) ≥ 248 + 8 * c4 + 4 * c7 + 8 * c8 + ∑ v : V, slack v := by
    have h20 : 20 * tbar + 6 * t + ∑ v : V, slack v ≤ (∑ v : V, Ca v) + (∑ v : V, Cb v) + 2 * (k56 + k63 + k69) := by
      omega
    omega
  -- Counts of degree classes
  have hcounts_sum : c4 + c5 + c6 + c7 + c8 = 13 := by
    have hpt : ∀ v : V,
        (if d v = 4 then 1 else 0) + (if d v = 5 then 1 else 0) + (if d v = 6 then 1 else 0) +
        (if d v = 7 then 1 else 0) + (if d v = 8 then 1 else 0) = 1 := fun v => by
      obtain ⟨h1, h2⟩ := hd_range v; interval_cases d v <;> simp
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => hpt v
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_univ, hV] at hs
    exact hs
  have hcounts_deg : 4 * c4 + 5 * c5 + 6 * c6 + 7 * c7 + 8 * c8 = 70 := by
    have hpt : ∀ v : V, d v =
        (if d v = 4 then 4 else 0) + (if d v = 5 then 5 else 0) + (if d v = 6 then 6 else 0) +
        (if d v = 7 then 7 else 0) + (if d v = 8 then 8 else 0) := fun v => by
      obtain ⟨h1, h2⟩ := hd_range v; interval_cases d v <;> simp
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => hpt v
    rw [hd_sum] at hs
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul] at hs
    dsimp [c4, c5, c6, c7, c8]; linarith
  have hk56_le : k56 ≤ c5 := Finset.card_le_card fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
  have hk6_le : k63 + k69 ≤ c6 := by
    have hdis : Disjoint (Finset.univ.filter is63) (Finset.univ.filter is69) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card fun v hv => by
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp h).2.1⟩
  -- Budget inequality (5f) from min_e + extra triangles on K56, K69, V6 \ (K63 u K69)
  have hbudget : c4 + 2 * c5 + 3 * c6 + 6 * c7 + 8 * c8 + 4 * k56 + 6 * k69 + (c6 - k63 - k69) ≤ 3 * t := by
    have hpt : ∀ v : V,
        (if d v = 4 then 1 else 0) + (if d v = 5 then 2 else 0) + (if d v = 6 then 3 else 0) +
        (if d v = 7 then 6 else 0) + (if d v = 8 then 8 else 0) +
        (if is56 v then 4 else 0) + (if is69 v then 6 else 0) +
        (if d v = 6 ∧ tv v ≠ 3 ∧ tv v ≠ 9 then 1 else 0) ≤ tv v := by
      intro v
      have hr := hd_range v
      have hm := htv_min v
      have hc : d v = 4 ∨ d v = 5 ∨ d v = 6 ∨ d v = 7 ∨ d v = 8 := by omega
      rcases hc with h | h | h | h | h
      · have := hm.1 h; simp [is56, is69, h]; omega
      · have := hm.2.1 h; simp [is56, is69, h]; split_ifs <;> omega
      · have := hm.2.2.1 h; simp [is56, is69, h]; split_ifs <;> omega
      · have := hm.2.2.2.1 h; simp [is56, is69, h]; omega
      · have := hm.2.2.2.2 h; simp [is56, is69, h]; omega
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
    rw [htv_sum] at hs
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul] at hs
    have hmid6 : (Finset.univ.filter fun v : V => d v = 6 ∧ tv v ≠ 3 ∧ tv v ≠ 9).card + k63 + k69 = c6 := by
      let S6 := Finset.univ.filter fun v : V => d v = 6
      have hdis1 : Disjoint (Finset.univ.filter is63) (Finset.univ.filter is69) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      have hdis2 : Disjoint (Finset.univ.filter fun v : V => d v = 6 ∧ tv v ≠ 3 ∧ tv v ≠ 9)
          (Finset.univ.filter is63 ∪ Finset.univ.filter is69) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have hm1 := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h2' | h2'
        · exact hm1.2.1 (Finset.mem_filter.mp h2').2.2
        · exact hm1.2.2 (Finset.mem_filter.mp h2').2.2
      have hun : (Finset.univ.filter fun v : V => d v = 6 ∧ tv v ≠ 3 ∧ tv v ≠ 9) ∪
          (Finset.univ.filter is63 ∪ Finset.univ.filter is69) = S6 := by
        ext v
        simp only [S6, is63, is69, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hc' : ((Finset.univ.filter fun v : V => d v = 6 ∧ tv v ≠ 3 ∧ tv v ≠ 9) ∪
          (Finset.univ.filter is63 ∪ Finset.univ.filter is69)).card = c6 := by rw [hun]
      rw [Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1] at hc'
      omega
    change c4 * 1 + c5 * 2 + c6 * 3 + c7 * 6 + c8 * 8 + k56 * 4 + k69 * 6 +
      (Finset.univ.filter fun v : V => d v = 6 ∧ tv v ≠ 3 ∧ tv v ≠ 9).card * 1 ≤ 3 * t at hs
    omega
  -- Codegree incompatibility: no edge between (is56 ∨ is69) and is63!
  have hno_adj : ∀ u v : V, (is56 u ∨ is69 u) → is63 v → ¬B.Adj u v := by
    intro u v hu hv hadj
    have hvu : v ∈ B.neighborFinset u := (B.mem_neighborFinset u v).mpr hadj
    have huv : u ∈ B.neighborFinset v := (B.mem_neighborFinset v u).mpr hadj.symm
    have hcodeg_eq :
        (B.induce (B.neighborFinset u : Set V)).degree ⟨v, hvu⟩ =
        (B.induce (B.neighborFinset v : Set V)).degree ⟨u, huv⟩ := by
      rw [degree_induce_eq, degree_induce_eq, Finset.inter_comm]
    have hdeg_v1 : (B.induce (B.neighborFinset v : Set V)).degree ⟨u, huv⟩ = 1 := by
      have hcard6 : Fintype.card (B.neighborFinset v : Set V) = 6 := by
        rw [card_coe_finset, B.card_neighborFinset_eq_degree]; exact hv.1
      have he3 : ((B.induce (B.neighborFinset v : Set V)).cliqueFinset 2).card = 3 := by
        rw [← htv_eq v]; exact hv.2
      exact (local_m6_e3 _ (hnb_k3i4 v).1 (hnb_k3i4 v).2 hcard6 he3).2 ⟨u, huv⟩
    have hdeg_u2 : 2 ≤ (B.induce (B.neighborFinset u : Set V)).degree ⟨v, hvu⟩ := by
      rcases hu with hu56 | hu69
      · have hcard5 : Fintype.card (B.neighborFinset u : Set V) = 5 := by
          rw [card_coe_finset, B.card_neighborFinset_eq_degree]; exact hu56.1
        have he6 : ((B.induce (B.neighborFinset u : Set V)).cliqueFinset 2).card = 6 := by
          rw [← htv_eq u]; exact hu56.2
        exact (local_m5_e6 _ (hnb_k3i4 u).1 (hnb_k3i4 u).2 hcard5 he6).2 ⟨v, hvu⟩
      · have hcard6 : Fintype.card (B.neighborFinset u : Set V) = 6 := by
          rw [card_coe_finset, B.card_neighborFinset_eq_degree]; exact hu69.1
        have he9 : ((B.induce (B.neighborFinset u : Set V)).cliqueFinset 2).card = 9 := by
          rw [← htv_eq u]; exact hu69.2
        have := (local_m6_e9 _ (hnb_k3i4 u).1 (hnb_k3i4 u).2 hcard6 he9).2 ⟨v, hvu⟩
        omega
    omega
  -- Consequence for K56: each u in K56 gives slack u >= 2 * (k63 + 5 - c6 - 2*c7 - 3*c8)
  have h56_slack : ∀ u : V, is56 u → 2 * (k63 + 5) ≤ slack u + 2 * (c6 + 2 * c7 + 3 * c8) := by
    intro u hu
    have hcu := hcut u
    have hdu5 : d u = 5 := hu.1
    have hdu' : d' u = 7 := by have := hd_add u; omega
    rw [hu.2, hdu'] at hcu
    have hch7 : (7 : ℕ).choose 2 = 21 := by decide
    rw [hch7] at hcu
    -- Upper bound ∑ w ∈ N(u), d w using disjointness from K63
    have hsum_nb : ∑ w ∈ B.neighborFinset u, d w ≤ 25 + (c6 - k63) + 2 * c7 + 3 * c8 := by
      have hpt : ∀ w ∈ B.neighborFinset u,
          d w ≤ 5 + (if d w = 6 ∧ ¬is63 w then 1 else 0) + (if d w = 7 then 2 else 0) + (if d w = 8 then 3 else 0) := by
        intro w hw
        have hnot63 : ¬is63 w := fun hw63 => hno_adj u w (Or.inl hu) hw63 ((B.mem_neighborFinset u w).mp hw)
        have hr := hd_range w
        have hc : d w = 4 ∨ d w = 5 ∨ d w = 6 ∨ d w = 7 ∨ d w = 8 := by omega
        rcases hc with h | h | h | h | h <;> simp [h, hnot63]
      have hs := Finset.sum_le_sum hpt
      simp only [Finset.sum_add_distrib, Finset.sum_const, B.card_neighborFinset_eq_degree,
        show B.degree u = 5 from hdu5, smul_eq_mul] at hs
      have h1 : ∑ w ∈ B.neighborFinset u, (if d w = 6 ∧ ¬is63 w then 1 else 0) ≤ c6 - k63 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
        have hsub : (B.neighborFinset u).filter (fun w => d w = 6 ∧ ¬is63 w) ⊆
            (Finset.univ.filter fun w : V => d w = 6) \ (Finset.univ.filter is63) := by
          intro w hw
          obtain ⟨_, hw6, hwn63⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw6⟩,
            fun h => hwn63 (Finset.mem_filter.mp h).2⟩
        have hsub63 : Finset.univ.filter is63 ⊆ Finset.univ.filter (fun w : V => d w = 6) := fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_sdiff_of_subset hsub63])
      have h2 : ∑ w ∈ B.neighborFinset u, (if d w = 7 then 2 else 0) ≤ 2 * c7 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (Finset.card_le_card fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
      have h3 : ∑ w ∈ B.neighborFinset u, (if d w = 8 then 3 else 0) ≤ 3 * c8 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left 3 (Finset.card_le_card fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
      omega
    have hsl : slack u = 2 * (10 - tb u) := by simp [slack, hdu5]
    have htb10 : tb u ≤ 10 := (htb_max u).2.1 hdu5
    omega
  have h56_sum_slack : k56 * (2 * (k63 + 5)) ≤ (∑ v : V, slack v) + k56 * (2 * (c6 + 2 * c7 + 3 * c8)) := by
    have hsub := Finset.sum_le_sum_of_subset (f := slack) (Finset.subset_univ (Finset.univ.filter is56))
    have h1 := Finset.sum_le_sum fun u (hu : u ∈ Finset.univ.filter is56) =>
      h56_slack u (Finset.mem_filter.mp hu).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    change k56 * (2 * (k63 + 5)) ≤ (∑ x ∈ Finset.univ.filter is56, slack x) +
      k56 * (2 * (c6 + 2 * c7 + 3 * c8)) at h1
    omega
  -- Consequence for K69: if k69 >= 1 then k63 + 3 <= c6 + 2*c7 + 3*c8
  have h69_bound : 1 ≤ k69 → k63 + 3 ≤ c6 + 2 * c7 + 3 * c8 := by
    intro hk69
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hk69
    have hu69 : is69 u := (Finset.mem_filter.mp hu).2
    have hcu := hcut u
    have hdu6 : d u = 6 := hu69.1
    have hdu' : d' u = 6 := by have := hd_add u; omega
    have htb3 : 3 ≤ tb u := htb_min u hdu6
    rw [hu69.2, hdu'] at hcu
    have hch6 : (6 : ℕ).choose 2 = 15 := by decide
    rw [hch6] at hcu
    have hsum_nb : ∑ w ∈ B.neighborFinset u, d w ≤ 30 + (c6 - k63 - 1) + 2 * c7 + 3 * c8 := by
      have hpt : ∀ w ∈ B.neighborFinset u,
          d w ≤ 5 + (if d w = 6 ∧ ¬is63 w ∧ w ≠ u then 1 else 0) + (if d w = 7 then 2 else 0) + (if d w = 8 then 3 else 0) := by
        intro w hw
        have hnot63 : ¬is63 w := fun hw63 => hno_adj u w (Or.inr hu69) hw63 ((B.mem_neighborFinset u w).mp hw)
        have hwu : w ≠ u := ((B.mem_neighborFinset u w).mp hw).ne.symm
        have hr := hd_range w
        have hc : d w = 4 ∨ d w = 5 ∨ d w = 6 ∨ d w = 7 ∨ d w = 8 := by omega
        rcases hc with h | h | h | h | h <;> simp [h, hnot63, hwu]
      have hs := Finset.sum_le_sum hpt
      simp only [Finset.sum_add_distrib, Finset.sum_const, B.card_neighborFinset_eq_degree,
        show B.degree u = 6 from hdu6, smul_eq_mul] at hs
      have h1 : ∑ w ∈ B.neighborFinset u, (if d w = 6 ∧ ¬is63 w ∧ w ≠ u then 1 else 0) ≤ c6 - k63 - 1 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
        have hsub : (B.neighborFinset u).filter (fun w => d w = 6 ∧ ¬is63 w ∧ w ≠ u) ⊆
            (Finset.univ.filter fun w : V => d w = 6) \ insert u (Finset.univ.filter is63) := by
          intro w hw
          obtain ⟨_, hw6, hwn63, hwu⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw6⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
          exact ⟨hwu, hwn63⟩
        have hsub63 : insert u (Finset.univ.filter is63) ⊆ Finset.univ.filter (fun w : V => d w = 6) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with hwu | hw'
          · rw [hwu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdu6⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw').2.1⟩
        have hunot : u ∉ Finset.univ.filter is63 := fun h => by
          have := (Finset.mem_filter.mp h).2.2; have := hu69.2; omega
        have hcard_ins : (insert u (Finset.univ.filter is63)).card = k63 + 1 := by
          rw [Finset.card_insert_of_notMem hunot]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hsub63, hcard_ins] at hle
        exact hle
      have h2 : ∑ w ∈ B.neighborFinset u, (if d w = 7 then 2 else 0) ≤ 2 * c7 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (Finset.card_le_card fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
      have h3 : ∑ w ∈ B.neighborFinset u, (if d w = 8 then 3 else 0) ≤ 3 * c8 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left 3 (Finset.card_le_card fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
      omega
    omega
  -- Now purely elementary arithmetic reduces EVERYTHING to c4=0, c5=8, c6=5, c7=0, c8=0, k56=0, slack=0!
  have htight := arith_tight_cases c4 c5 c6 c7 c8 k56 k63 k69 t (∑ v : V, slack v)
    ht17 hmaster hcounts_sum hcounts_deg hk56_le hk6_le hbudget h56_sum_slack h69_bound
  obtain ⟨hc4, hc5, hc6, hc7, hc8, hk56, hsl0, ht_eq, hcases⟩ := htight
  -- In the tight case (c5 = 8, c6 = 5), every vertex has degree 5 or 6, and every deg-5 vertex has tb v = 10!
  let V5 := Finset.univ.filter fun v : V => d v = 5
  let V6 := Finset.univ.filter fun v : V => d v = 6
  have hall56 : ∀ v : V, d v = 5 ∨ d v = 6 := by
    intro v
    have hr := hd_range v
    by_contra h
    have hc : d v = 4 ∨ d v = 7 ∨ d v = 8 := by omega
    rcases hc with h4 | h7 | h8
    · have : 0 < c4 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h4⟩⟩; omega
    · have : 0 < c7 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h7⟩⟩; omega
    · have : 0 < c8 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h8⟩⟩; omega
  have hsum_d2 : ∑ v : V, d v ^ 2 = 380 := by
    have hpt : ∀ v : V, d v ^ 2 = (if d v = 5 then 25 else 0) + (if d v = 6 then 36 else 0) := fun v => by
      rcases hall56 v with h5 | h6
      · simp [h5]
      · simp [h6]
    rw [Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    change c5 * 25 + c6 * 36 = 380
    omega
  have htbar_eq : tbar = 39 := by omega
  have htb_V5 : ∀ v ∈ V5, tb v = 10 := by
    intro v hv
    have hv5 : d v = 5 := (Finset.mem_filter.mp hv).2
    have hslv : slack v = 0 := by
      have hle := Finset.single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    simp [slack, hv5] at hslv
    have hle10 := (htb_max v).2.1 hv5
    omega
  have hdis56 : Disjoint V5 V6 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hun56 : V5 ∪ V6 = Finset.univ := by
    ext v; simp only [V5, V6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hall56 v
  have htb_V6_sum : ∑ v ∈ V6, tb v = 37 := by
    have hs := htb_sum
    rw [← hun56, Finset.sum_union hdis56, Finset.sum_congr rfl htb_V5, Finset.sum_const, smul_eq_mul] at hs
    change c5 * 10 + ∑ v ∈ V6, tb v = 3 * tbar at hs
    omega
  -- Compute ∑ v ∈ V6, (tv v + tb v) = 50 + 2 * e(B[V6])
  have hV6_sum : ∑ v ∈ V6, (tv v + tb v) = 50 + 2 * ((B.cliqueFinset 2).filter (· ⊆ V6)).card := by
    have hpt : ∀ v ∈ V6, tv v + tb v = 10 + (B.neighborFinset v ∩ V6).card := by
      intro v hv
      have hv6 : d v = 6 := (Finset.mem_filter.mp hv).2
      have hcu := hcut v
      have hdv' : d' v = 6 := by have := hd_add v; omega
      rw [hdv', show (6 : ℕ).choose 2 = 15 by decide] at hcu
      have hsn : ∑ u ∈ B.neighborFinset v, d u = 30 + (B.neighborFinset v ∩ V6).card := by
        have hdu : ∀ u ∈ B.neighborFinset v, d u = 5 + (if u ∈ V6 then 1 else 0) := fun u _ => by
          rcases hall56 u with h5 | h6
          · simp [V6, h5]
          · simp [V6, h6]
        rw [Finset.sum_congr rfl hdu, Finset.sum_add_distrib, Finset.sum_const,
          B.card_neighborFinset_eq_degree, show B.degree v = 6 from hv6, smul_eq_mul]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
        have hfilt : (B.neighborFinset v).filter (· ∈ V6) = B.neighborFinset v ∩ V6 := by
          ext u; simp
        rw [hfilt]
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hV6c : V6.card = 5 := hc6
    rw [hV6c]
    have hdeg_ind : ∑ v ∈ V6, (B.neighborFinset v ∩ V6).card = 2 * ((B.cliqueFinset 2).filter (· ⊆ V6)).card := by
      rw [Counting.inside_eq_induced B V6 2]
      have hd := Counting.sum_degrees_eq (B.induce (V6 : Set V))
      rw [sum_degree_induce B V6] at hd
      have hcomm : ∑ v ∈ V6, (B.neighborFinset v ∩ V6).card = ∑ v ∈ V6, (V6 ∩ B.neighborFinset v).card :=
        Finset.sum_congr rfl fun v _ => by rw [Finset.inter_comm]
      omega
    omega
  -- Eliminate the two final cases!
  rcases hcases with ⟨hk63, hk69⟩ | ⟨hk63, hk69⟩
  · -- Case 1: k63 = 5, k69 = 0 => all 5 vertices of V6 have tv = 3 => sum = 15 + 37 = 52 => e(V6) = 1 => I_4!
    have hV6_eq_63 : V6 = Finset.univ.filter is63 := by
      apply Finset.eq_of_subset_of_card_le _ (by change k63 ≤ c6; omega)
      · exact (Finset.eq_of_subset_of_card_le
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩)
          (by change c6 ≤ k63; omega)).symm.subset
    have htv_V6 : ∑ v ∈ V6, tv v = 15 := by
      rw [hV6_eq_63, Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.2,
        Finset.sum_const, smul_eq_mul]
      change k63 * 3 = 15; omega
    rw [Finset.sum_add_distrib, htv_V6, htb_V6_sum] at hV6_sum
    have heV6 : ((B.induce (V6 : Set V)).cliqueFinset 2).card = 1 := by
      rw [← Counting.inside_eq_induced B V6 2]; omega
    have hsub3 := edges_ge_sub_three (B.induce (V6 : Set V)) (indep_induce_cliqueFree B blue V6)
    rw [card_coe_finset] at hsub3
    have hV6c : V6.card = 5 := hc6
    omega
  · -- Case 2: k63 = 2, k69 = 3 => V6 = K63 u K69 => sum tv = 2*3 + 3*9 = 33 => sum = 70 => e(V6) = 10 => K_5 has K_4!
    have hdis : Disjoint (Finset.univ.filter is63) (Finset.univ.filter is69) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    have hV6_eq : Finset.univ.filter is63 ∪ Finset.univ.filter is69 = V6 := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rcases Finset.mem_union.mp hv with h | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp h).2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp h).2.1⟩
      · rw [Finset.card_union_of_disjoint hdis]; change c6 ≤ k63 + k69; omega
    have htv_V6 : ∑ v ∈ V6, tv v = 33 := by
      have h1 : ∑ v ∈ Finset.univ.filter is63, tv v = k63 * 3 := by
        rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.2, Finset.sum_const, smul_eq_mul]
      have h2 : ∑ v ∈ Finset.univ.filter is69, tv v = k69 * 9 := by
        rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.2, Finset.sum_const, smul_eq_mul]
      rw [← hV6_eq, Finset.sum_union hdis, h1, h2]
      omega
    rw [Finset.sum_add_distrib, htv_V6, htb_V6_sum] at hV6_sum
    have heV6 : ((B.cliqueFinset 2).filter (· ⊆ V6)).card = 10 := by omega
    have hcomp0 : ((Bᶜ.cliqueFinset 2).filter (· ⊆ V6)).card = 0 := by
      have hc2 := card_edges_inside_add_compl B V6
      rw [show V6.card = 5 from hc6, show (5 : ℕ).choose 2 = 10 by decide, heV6] at hc2
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < k69 by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < k63 by omega)
    have hne : u ≠ v := fun h => by
      have := (Finset.mem_filter.mp hu).2.2; have := (Finset.mem_filter.mp hv).2.2; subst h; omega
    have hnot : ¬B.Adj u v := hno_adj u v (Or.inr (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
    have hmem : ({u, v} : Finset V) ∈ (Bᶜ.cliqueFinset 2).filter (· ⊆ V6) := by
      refine Finset.mem_filter.mpr ⟨Bᶜ.mem_cliqueFinset_iff.mpr
        ⟨isClique_pair_of_adj Bᶜ ⟨hne, hnot⟩, Finset.card_pair hne⟩, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hxu | hxv
      · rw [hxu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
      · rw [Finset.mem_singleton.mp hxv]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
    have hpos : 0 < ((Bᶜ.cliqueFinset 2).filter (· ⊆ V6)).card := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [hcomp0] at hpos
    exact Nat.lt_irrefl 0 hpos

end MainProof

end R45ThirteenH1

theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1.H1 := by
  intro V _ _ B _ hV red blue hE
  exact R45ThirteenH1.main_bound B hV red blue hE
