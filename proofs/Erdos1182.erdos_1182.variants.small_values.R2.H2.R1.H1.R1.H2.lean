import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

/-!
# Universal containment of the order-7 template (mask 33688088) in 13-vertex triangle-free graphs

We prove that for every triangle-free graph `C` on `Fin 13`, the order-7 template `G` with mask
`33688088` embeds into `Cᶜ`. Equivalently, there is an injection `f : Fin 7 → Fin 13` whose image
has `C`-edges restricted to `{(0,3), (0,4), (1,2), (1,4), (2,3), (3,4)}` (so `{5, 6}` are isolated
and `{0, 1, 2, 3, 4}` has only the four non-edges `(0,1), (0,2), (1,3), (2,4)`).

The proof is completely elementary:
1. If `C` has an independent set `I` of size `6`, either some `v ∉ I` has at most `3` neighbors in
   `I` (embed `v` at `3` and `I` in `{0, 2, 4, 1, 5, 6}`), or every `v ∉ I` has at least `4`
   neighbors in `I`, forcing `V \ I` to be an independent set of size `7`.
2. Otherwise `α(C) ≤ 5` and `Δ(C) ≤ 5`, hence `e(C) ≤ 32`. By double counting ordered non-adjacent
   triples together with `9 * d ≤ d ^ 2 + 20`, every `e ≤ 31` has a non-adjacent pair `(x, y)` with
   at least `5` common non-neighbors; at `e = 32`, `3`-regularity on the `8`-vertex non-neighborhood
   of a degree-`4` vertex forces an independent set of size `6`.
3. Every `5`-vertex triangle-free graph with `Δ ≤ 3` and at most `5` edges embeds into `{0..4}`.
   If a common non-neighborhood of size `5` or `6` is `K_{2,3}` or `K_{3,3}`, partitioning the
   remaining vertices by adjacency to the two parts yields another non-adjacent pair whose common
   non-neighborhood contains a `5`-subset with an isolated vertex (hence at most `4` edges).
-/

namespace Erdos1182H2

open Finset SimpleGraph
open scoped BigOperators

abbrev maskH2 : ℕ := 33688088

def G7 : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ maskH2.testBit ((min i j).val * 7 + (max i j).val) = false
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

lemma copy_of_emb (C : SimpleGraph (Fin 13)) (f : Fin 7 → Fin 13) (hinj : Function.Injective f)
    (hmap : ∀ i j : Fin 7, C.Adj (f i) (f j) →
      maskH2.testBit ((min i j).val * 7 + (max i j).val) = true) :
    G7 ⊑ Cᶜ := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  refine ⟨fun heq => hij.1 (hinj heq), fun hadj => ?_⟩
  have h1 := hmap i j hadj
  rw [hij.2] at h1
  exact Bool.false_ne_true h1

lemma maskH2_of_five_nonedges (i j : Fin 7) (hi : i.val < 5) (hj : j.val < 5) (hne : i ≠ j)
    (h01 : ¬((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))
    (h02 : ¬((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)))
    (h13 : ¬((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)))
    (h24 : ¬((i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2))) :
    maskH2.testBit ((min i j).val * 7 + (max i j).val) = true := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma card_coe_finset {W : Type*} (s : Finset W) [Fintype (s : Set W)] :
    Fintype.card (s : Set W) = s.card :=
  (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe s)

lemma card_filter_add_not {W : Type*} [DecidableEq W] (s : Finset W) (p : W → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

lemma isClique_pair_of_adj {W : Type*} [DecidableEq W] (H : SimpleGraph W) {a b : W}
    (h : H.Adj a b) :
    H.IsClique ({a, b} : Finset W) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact h
  · exact h.symm
  · exact (hxy rfl).elim

lemma sum_degrees_eq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    ∑ v : W, H.degree v = 2 * (H.cliqueFinset 2).card := by
  have h1 : ∑ v : W, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have h2 : H.edgeFinset.card = (H.cliqueFinset 2).card := by
    refine Finset.card_nbij (fun e => e.toFinset) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_coe]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := he
        refine H.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩
        · simpa [Sym2.toFinset_mk_eq] using isClique_pair_of_adj H hab
        · simp [Sym2.toFinset_mk_eq, Finset.card_pair hab.ne]
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he1 he2
      dsimp only at heq
      induction e1 using Sym2.ind with
      | _ a b =>
        induction e2 using Sym2.ind with
        | _ c d =>
          simp only [Sym2.toFinset_mk_eq] at heq
          have hab : a ≠ b := he1.ne
          have hmem_a : a ∈ ({c, d} : Finset W) := by rw [← heq]; simp
          have hmem_b : b ∈ ({c, d} : Finset W) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a hmem_b
          rcases hmem_a with rfl | rfl <;> rcases hmem_b with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
    · intro s hs
      rw [Finset.mem_coe] at hs
      have hc := H.mem_cliqueFinset_iff.mp hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc.card_eq
      have hadj : H.Adj a b := hc.isClique (by simp) (by simp) hab
      refine ⟨s(a, b), by rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]; exact hadj, ?_⟩
      simp [Sym2.toFinset_mk_eq]
  omega

lemma degree_induce_eq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (s : Finset W) (u : (s : Set W)) :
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
    exact ⟨⟨y, hys⟩,
      ((H.induce (s : Set W)).mem_neighborFinset u ⟨y, hys⟩).mpr ((H.mem_neighborFinset _ _).mp hadj),
      rfl⟩

lemma inside_edges_eq_induced {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (s : Finset W) :
    ((H.cliqueFinset 2).filter (· ⊆ s)).card = ((H.induce (s : Set W)).cliqueFinset 2).card := by
  symm
  refine Finset.card_nbij (fun t => t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · intro t ht
    have hc := (H.induce (s : Set W)).mem_cliqueFinset_iff.mp ht
    refine Finset.mem_filter.mpr ⟨H.mem_cliqueFinset_iff.mpr ⟨?_, by simp [hc.card_eq]⟩, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hc.isClique ha hb fun hab => hxy (congrArg Subtype.val hab)
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
  · intro t1 _ t2 _ heq
    dsimp only at heq
    ext a
    have hmem : a.val ∈ t1.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
        a.val ∈ t2.map ⟨Subtype.val, Subtype.val_injective⟩ := by rw [heq]
    simpa only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right] using hmem
  · intro e he
    obtain ⟨he', hsub⟩ := Finset.mem_filter.mp he
    have hc := H.mem_cliqueFinset_iff.mp he'
    let emb : {x // x ∈ e} ↪ (s : Set W) :=
      ⟨fun x => ⟨x.val, hsub x.property⟩, fun x y h => by
        cases x; cases y; simp_all⟩
    let t : Finset (s : Set W) := e.attach.map emb
    refine ⟨t, (H.induce (s : Set W)).mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      simp only [t, emb, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists] at ha hb
      obtain ⟨x, hx, hxa⟩ := ha
      obtain ⟨y, hy, hyb⟩ := hb
      have hax : a.val = x := congrArg Subtype.val hxa.symm
      have hby : b.val = y := congrArg Subtype.val hyb.symm
      change H.Adj a.val b.val
      rw [hax, hby]
      exact hc.isClique hx hy fun hxy => hab (Subtype.ext (by rw [hax, hby, hxy]))
    · simp [t, hc.card_eq]
    · ext x
      simp only [t, emb, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ⟨⟨y, hy⟩, rfl⟩, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hsub hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

lemma sum_deg_inside_eq_twice_edges {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (s : Finset W) :
    ∑ v ∈ s, (s ∩ H.neighborFinset v).card = 2 * ((H.cliqueFinset 2).filter (· ⊆ s)).card := by
  rw [inside_edges_eq_induced H s, ← sum_degrees_eq (H.induce (s : Set W)),
    ← Finset.sum_attach s (fun v => (s ∩ H.neighborFinset v).card)]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (degree_induce_eq H s u).symm

lemma card_edges_through_eq_degree {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (v : W) :
    ((H.cliqueFinset 2).filter (v ∈ ·)).card = H.degree v := by
  rw [← H.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_nbij (fun x => ({v, x} : Finset W)) ?_ ?_ ?_
  · intro x hx
    have hadj := (H.mem_neighborFinset v x).mp hx
    exact Finset.mem_filter.mpr ⟨H.mem_cliqueFinset_iff.mpr
      ⟨isClique_pair_of_adj H hadj, Finset.card_pair hadj.ne⟩, by simp⟩
  · intro x hx y _ heq
    dsimp only at heq
    have hxne := ((H.mem_neighborFinset v x).mp hx).ne
    have hmem : x ∈ ({v, y} : Finset W) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hxne.symm
  · intro e he
    obtain ⟨he', hve⟩ := Finset.mem_filter.mp he
    have hc := H.mem_cliqueFinset_iff.mp he'
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc.card_eq
    have hadj : H.Adj a b := hc.isClique (by simp) (by simp) hab
    rcases Finset.mem_insert.mp hve with hva | hvb
    · rw [hva]; exact ⟨b, (H.mem_neighborFinset a b).mpr hadj, rfl⟩
    · rw [Finset.mem_singleton.mp hvb]
      exact ⟨a, (H.mem_neighborFinset b a).mpr hadj.symm, Finset.pair_comm b a⟩

lemma mantel_k3free {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (h3 : H.CliqueFree 3) :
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
    have hw : ∑ e ∈ H.cliqueFinset 2, ∑ x ∈ e, H.degree x = ∑ v : W, H.degree v ^ 2 := by
      have hb := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
        (fun (e : Finset W) (v : W) => v ∈ e) (s := H.cliqueFinset 2) (t := Finset.univ)
        (f := fun _ v => H.degree v)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.sum_const, smul_eq_mul] at hb
      have h1 : ∀ e ∈ H.cliqueFinset 2, Finset.univ.filter (· ∈ e) = e := fun e _ => by ext; simp
      rw [Finset.sum_congr rfl fun e he => by rw [h1 e he]] at hb
      rw [hb]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [card_edges_through_eq_degree H v, sq]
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
  rw [sum_degrees_eq H] at hcsN
  have hmul : 4 * (H.cliqueFinset 2).card ^ 2 ≤ Fintype.card W ^ 2 * (H.cliqueFinset 2).card := by
    nlinarith
  by_cases he0 : (H.cliqueFinset 2).card = 0
  · simp [he0]
  · exact Nat.le_of_mul_le_mul_right (by linarith) (Nat.pos_of_ne_zero he0)

lemma mantel_subset {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (h3 : H.CliqueFree 3) (s : Finset W) :
    4 * ((H.cliqueFinset 2).filter (· ⊆ s)).card ≤ s.card ^ 2 := by
  rw [inside_edges_eq_induced H s]
  have hm := mantel_k3free (H.induce (s : Set W)) ((H.cliqueFree_induce_iff (s : Set W) 3).mpr h3.cliqueFreeOn)
  rw [card_coe_finset] at hm
  exact hm

/-- Step 1: Any triangle-free graph on 13 vertices with an independent set of size 6 embeds `G7` in `Cᶜ`. -/
lemma embed_of_indep6 (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (I : Finset (Fin 13)) (hIcard : I.card = 6) (hIind : Cᶜ.IsClique (I : Set (Fin 13))) :
    G7 ⊑ Cᶜ := by
  by_cases hex : ∃ v : Fin 13, v ∉ I ∧ (I ∩ C.neighborFinset v).card ≤ 3
  · obtain ⟨v, hvI, hle3⟩ := hex
    let A := I ∩ C.neighborFinset v
    have hAsub : A ⊆ I := Finset.inter_subset_left
    have hAle : A.card ≤ 3 := hle3
    have hrem : 3 - A.card ≤ (I \ A).card := by
      rw [Finset.card_sdiff_of_subset hAsub, hIcard]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
    let A' := A ∪ E
    have hdisAE : Disjoint A E := Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
    have hA'sub : A' ⊆ I := Finset.union_subset hAsub (hEsub.trans Finset.sdiff_subset)
    have hA'card : A'.card = 3 := by
      rw [Finset.card_union_of_disjoint hdisAE, hEcard]; omega
    let B' := I \ A'
    have hB'card : B'.card = 3 := by
      rw [Finset.card_sdiff_of_subset hA'sub, hIcard, hA'card]
    have eA : Fin 3 ≃ A' := (A'.equivFinOfCardEq hA'card).symm
    have eB : Fin 3 ≃ B' := (B'.equivFinOfCardEq hB'card).symm
    let f : Fin 7 → Fin 13 := fun i =>
      match i with
      | ⟨0, _⟩ => (eA 0).val
      | ⟨1, _⟩ => (eB 0).val
      | ⟨2, _⟩ => (eA 1).val
      | ⟨3, _⟩ => v
      | ⟨4, _⟩ => (eA 2).val
      | ⟨5, _⟩ => (eB 1).val
      | ⟨6, _⟩ => (eB 2).val
    have hf_memA : ∀ k : Fin 3, (eA k).val ∈ A' := fun k => (eA k).property
    have hf_memB : ∀ k : Fin 3, (eB k).val ∈ B' := fun k => (eB k).property
    have hdisAB : ∀ (a b : Fin 3), (eA a).val ≠ (eB b).val := fun a b h =>
      (Finset.mem_sdiff.mp (hf_memB b)).2 (h ▸ hf_memA a)
    have hne_vA : ∀ a : Fin 3, (eA a).val ≠ v := fun a h => hvI (h ▸ hA'sub (hf_memA a))
    have hne_vB : ∀ b : Fin 3, (eB b).val ≠ v := fun b h =>
      hvI (h ▸ Finset.sdiff_subset (hf_memB b))
    have hinjA : ∀ a1 a2 : Fin 3, (eA a1).val = (eA a2).val → a1 = a2 := fun a1 a2 h =>
      eA.injective (Subtype.ext h)
    have hinjB : ∀ b1 b2 : Fin 3, (eB b1).val = (eB b2).val → b1 = b2 := fun b1 b2 h =>
      eB.injective (Subtype.ext h)
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first
        | rfl
        | exact (hne_vA _ hij).elim
        | exact (hne_vA _ hij.symm).elim
        | exact (hne_vB _ hij).elim
        | exact (hne_vB _ hij.symm).elim
        | exact (hdisAB _ _ hij).elim
        | exact (hdisAB _ _ hij.symm).elim
        | (have := hinjA _ _ hij; simp at this)
        | (have := hinjB _ _ hij; simp at this)
    refine copy_of_emb C f hinj fun i j hadj => ?_
    have hnoI : ∀ x ∈ I, ∀ y ∈ I, ¬C.Adj x y := fun x hx y hy hxy =>
      (hIind hx hy hxy.ne).2 hxy
    have hnoBv : ∀ b : Fin 3, ¬C.Adj (eB b).val v := fun b hbv => by
      have hmemA : (eB b).val ∈ A :=
        Finset.mem_inter.mpr ⟨Finset.sdiff_subset (hf_memB b), (C.mem_neighborFinset v _).mpr hbv.symm⟩
      exact (Finset.mem_sdiff.mp (hf_memB b)).2 (Finset.mem_union_left E hmemA)
    fin_cases i <;> fin_cases j <;> dsimp [f] at hadj <;>
      first
      | exact (C.loopless.irrefl _ hadj).elim
      | exact (hnoI _ (hA'sub (hf_memA _)) _ (hA'sub (hf_memA _)) hadj).elim
      | exact (hnoI _ (hA'sub (hf_memA _)) _ (Finset.sdiff_subset (hf_memB _)) hadj).elim
      | exact (hnoI _ (Finset.sdiff_subset (hf_memB _)) _ (hA'sub (hf_memA _)) hadj).elim
      | exact (hnoI _ (Finset.sdiff_subset (hf_memB _)) _ (Finset.sdiff_subset (hf_memB _)) hadj).elim
      | exact (hnoBv _ hadj).elim
      | exact (hnoBv _ hadj.symm).elim
      | decide
  · push Not at hex
    let J : Finset (Fin 13) := Finset.univ \ I
    have hJcard : J.card = 7 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIcard]
    have hJind : ∀ u ∈ J, ∀ w ∈ J, ¬C.Adj u w := by
      intro u hu w hw huw
      have hu4 : 4 ≤ (I ∩ C.neighborFinset u).card := hex u (Finset.mem_sdiff.mp hu).2
      have hw4 : 4 ≤ (I ∩ C.neighborFinset w).card := hex w (Finset.mem_sdiff.mp hw).2
      have hdis : Disjoint (I ∩ C.neighborFinset u) (I ∩ C.neighborFinset w) := by
        rw [Finset.disjoint_left]
        intro z hzu hzw
        exact h3 {u, w, z} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨huw, (C.mem_neighborFinset u z).mp (Finset.mem_inter.mp hzu).2,
                (C.mem_neighborFinset w z).mp (Finset.mem_inter.mp hzw).2⟩)
      have hsub : (I ∩ C.neighborFinset u) ∪ (I ∩ C.neighborFinset w) ⊆ I :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, hIcard] at hle
      omega
    have eJ : Fin 7 ≃ J := (J.equivFinOfCardEq hJcard).symm
    refine copy_of_emb C (fun i => (eJ i).val) (fun i j h => eJ.injective (Subtype.ext h)) ?_
    intro i j hadj
    exact (hJind _ (eJ i).property _ (eJ j).property hadj).elim

/-- Helper: build `Fin 5 ≃ W` from 5 elements whose Finset has cardinality 5. -/
lemma equiv_fin5_of_card5 {W : Type*} [Fintype W] [DecidableEq W] (hcard : Fintype.card W = 5)
    (v0 v1 v2 v3 v4 : W) (h5 : ({v0, v1, v2, v3, v4} : Finset W).card = 5) :
    ∃ p : Fin 5 ≃ W, p 0 = v0 ∧ p 1 = v1 ∧ p 2 = v2 ∧ p 3 = v3 ∧ p 4 = v4 := by
  let fn : Fin 5 → W := ![v0, v1, v2, v3, v4]
  have hsurj : Finset.univ.image fn = {v0, v1, v2, v3, v4} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [fn]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  have hinj : Function.Injective fn := by
    have hinjOn : Set.InjOn fn (Finset.univ : Finset (Fin 5)) :=
      Finset.card_image_iff.mp (by rw [hsurj, h5]; simp)
    intro i j hij
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  refine ⟨Equiv.ofBijective fn
    ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hcard]⟩),
    rfl, rfl, rfl, rfl, rfl⟩

lemma embed_five_deg3 {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hcard : Fintype.card W = 5) (h3 : H.CliqueFree 3)
    (he5 : (H.cliqueFinset 2).card ≤ 5) (u : W) (hu3 : H.degree u = 3) :
    ∃ p : Fin 5 ≃ W,
      ¬H.Adj (p 0) (p 1) ∧ ¬H.Adj (p 0) (p 2) ∧ ¬H.Adj (p 1) (p 3) ∧ ¬H.Adj (p 2) (p 4) := by
  have hNu_card : (H.neighborFinset u).card = 3 := by rw [H.card_neighborFinset_eq_degree, hu3]
  have hrest_card : (Finset.univ.erase u \ H.neighborFinset u).card = 1 := by
    have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨((H.mem_neighborFinset u x).mp hx).ne.symm, Finset.mem_univ x⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hcard, hNu_card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrest_card
  have hw_mem : w ∈ Finset.univ.erase u \ H.neighborFinset u := by rw [hw_eq]; simp
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw_mem).1).1
  have hnw : w ∉ H.neighborFinset u := (Finset.mem_sdiff.mp hw_mem).2
  have hnuw : ¬H.Adj u w := fun h => hnw ((H.mem_neighborFinset u w).mpr h)
  have hNu_ind : ∀ a ∈ H.neighborFinset u, ∀ b ∈ H.neighborFinset u, ¬H.Adj a b := fun a ha b hb hab =>
    h3 {u, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(H.mem_neighborFinset u a).mp ha, (H.mem_neighborFinset u b).mp hb, hab⟩)
  have hdw_le2 : H.degree w ≤ 2 := by
    have hsum : H.degree u + H.degree w + ∑ a ∈ H.neighborFinset u, H.degree a = 2 * (H.cliqueFinset 2).card := by
      have hun : Finset.univ = insert u (insert w (H.neighborFinset u)) := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
        by_cases hzu : z = u
        · exact Or.inl hzu
        · by_cases hzn : z ∈ H.neighborFinset u
          · exact Or.inr (Or.inr hzn)
          · have : z ∈ Finset.univ.erase u \ H.neighborFinset u :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩, hzn⟩
            rw [hw_eq, Finset.mem_singleton] at this
            exact Or.inr (Or.inl this)
      have hdeg := sum_degrees_eq H
      rw [hun, Finset.sum_insert (by simp only [Finset.mem_insert, H.notMem_neighborFinset_self, or_false]; exact hwu.symm),
        Finset.sum_insert hnw] at hdeg
      omega
    have hge1 : ∀ a ∈ H.neighborFinset u, 1 + (if H.Adj w a then 1 else 0) ≤ H.degree a := by
      intro a ha
      have hua : H.Adj u a := (H.mem_neighborFinset u a).mp ha
      split_ifs with hwa
      · have hsub : ({u, w} : Finset W) ⊆ H.neighborFinset a := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzu | hzw
          · rw [hzu]; exact (H.mem_neighborFinset a u).mpr hua.symm
          · rw [Finset.mem_singleton.mp hzw]; exact (H.mem_neighborFinset a w).mpr hwa.symm
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hwu.symm, H.card_neighborFinset_eq_degree] at hle
        exact hle
      · rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset a u).mpr hua.symm⟩
    have hNw_sub : H.neighborFinset w ⊆ H.neighborFinset u := by
      intro z hz
      have hwz : H.Adj w z := (H.mem_neighborFinset w z).mp hz
      by_contra hnot
      have hzu : z ≠ u := fun h => hnuw (h ▸ hwz.symm)
      have : z ∈ Finset.univ.erase u \ H.neighborFinset u :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩, hnot⟩
      rw [hw_eq, Finset.mem_singleton] at this
      exact H.loopless.irrefl w (this ▸ hwz)
    have hs_nu : 3 + H.degree w ≤ ∑ a ∈ H.neighborFinset u, H.degree a := by
      have h1 := Finset.sum_le_sum hge1
      rw [Finset.sum_add_distrib, Finset.sum_const, hNu_card, smul_eq_mul, mul_one] at h1
      have h2 : ∑ a ∈ H.neighborFinset u, (if H.Adj w a then 1 else 0) = H.degree w := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
          ← H.card_neighborFinset_eq_degree]
        congr 1; ext z
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
        intro h; exact (H.mem_neighborFinset u z).mp (hNw_sub ((H.mem_neighborFinset w z).mpr h))
      omega
    omega
  have hex_non : ∃ a0 ∈ H.neighborFinset u, ¬H.Adj w a0 := by
    by_contra! hall
    have hsub : H.neighborFinset u ⊆ H.neighborFinset w := fun a ha =>
      (H.mem_neighborFinset w a).mpr (hall a ha)
    have hle := Finset.card_le_card hsub
    rw [hNu_card, H.card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨a0, ha0_mem, hwa0⟩ := hex_non
  have hrem2 : ((H.neighborFinset u).erase a0).card = 2 := by
    rw [Finset.card_erase_of_mem ha0_mem, hNu_card]
  obtain ⟨a2, a4, ha24, heq24⟩ := Finset.card_eq_two.mp hrem2
  have ha2_mem : a2 ∈ H.neighborFinset u := Finset.mem_of_mem_erase (by rw [heq24]; simp)
  have ha4_mem : a4 ∈ H.neighborFinset u := Finset.mem_of_mem_erase (by rw [heq24]; simp)
  have ha20 : a2 ≠ a0 := (Finset.mem_erase.mp (by rw [heq24]; simp)).1
  have ha40 : a4 ≠ a0 := (Finset.mem_erase.mp (by rw [heq24]; simp)).1
  have ha0u : a0 ≠ u := ((H.mem_neighborFinset u a0).mp ha0_mem).ne.symm
  have ha2u : a2 ≠ u := ((H.mem_neighborFinset u a2).mp ha2_mem).ne.symm
  have ha4u : a4 ≠ u := ((H.mem_neighborFinset u a4).mp ha4_mem).ne.symm
  have ha0w : a0 ≠ w := fun h => hnw (h ▸ ha0_mem)
  have ha2w : a2 ≠ w := fun h => hnw (h ▸ ha2_mem)
  have ha4w : a4 ≠ w := fun h => hnw (h ▸ ha4_mem)
  have h5 : ({a0, w, a2, u, a4} : Finset W).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [ha0w, ha20.symm, ha0u, ha40.symm]),
      Finset.card_insert_of_notMem (by simp [ha2w.symm, hwu, ha4w.symm]),
      Finset.card_insert_of_notMem (by simp [ha2u, ha24]),
      Finset.card_pair ha4u.symm]
  obtain ⟨p, hp0, hp1, hp2, hp3, hp4⟩ := equiv_fin5_of_card5 hcard a0 w a2 u a4 h5
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hp1]; exact fun h => hwa0 h.symm
  · rw [hp0, hp2]; exact hNu_ind a0 ha0_mem a2 ha2_mem
  · rw [hp1, hp3]; exact fun h => hnuw h.symm
  · rw [hp2, hp4]; exact hNu_ind a2 ha2_mem a4 ha4_mem

lemma embed_five_deg0 {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hcard : Fintype.card W = 5) (h3 : H.CliqueFree 3)
    (hdeg2 : ∀ v : W, H.degree v ≤ 2) (a : W) (ha0 : H.degree a = 0) :
    ∃ p : Fin 5 ≃ W,
      ¬H.Adj (p 0) (p 1) ∧ ¬H.Adj (p 0) (p 2) ∧ ¬H.Adj (p 1) (p 3) ∧ ¬H.Adj (p 2) (p 4) := by
  have hna : ∀ x : W, ¬H.Adj a x := fun x h => by
    have : 0 < H.degree a := by
      rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x, (H.mem_neighborFinset a x).mpr h⟩
    omega
  let S4 := (Finset.univ : Finset W).erase a
  have hS4 : S4.card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨u, huS⟩ := Finset.card_pos.mp (show 0 < S4.card by omega)
  have hex_non : ∃ v ∈ S4.erase u, ¬H.Adj u v := by
    by_contra! hall
    have hsub : S4.erase u ⊆ H.neighborFinset u := fun x hx => (H.mem_neighborFinset u x).mpr (hall x hx)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem huS, hS4, H.card_neighborFinset_eq_degree] at hle
    have := hdeg2 u; omega
  obtain ⟨v, hvS', hnuv⟩ := hex_non
  have hvS : v ∈ S4 := Finset.mem_of_mem_erase hvS'
  have hvu : v ≠ u := (Finset.mem_erase.mp hvS').1
  have hrem2 : ((S4.erase u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hvS', Finset.card_erase_of_mem huS, hS4]
  obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hrem2
  have hxS : x ∈ S4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rw [hxy_eq]; simp))
  have hyS : y ∈ S4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rw [hxy_eq]; simp))
  have hxv : x ≠ v := (Finset.mem_erase.mp (by rw [hxy_eq]; simp)).1
  have hyv : y ≠ v := (Finset.mem_erase.mp (by rw [hxy_eq]; simp)).1
  have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (by rw [hxy_eq]; simp))).1
  have hyu : y ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (by rw [hxy_eq]; simp))).1
  have hua : u ≠ a := (Finset.mem_erase.mp huS).1
  have hva : v ≠ a := (Finset.mem_erase.mp hvS).1
  have hxa : x ≠ a := (Finset.mem_erase.mp hxS).1
  have hya : y ≠ a := (Finset.mem_erase.mp hyS).1
  have hpart : ∃ p1 p2 p3 p4 : W,
      ({a, p1, p2, p3, p4} : Finset W).card = 5 ∧ ¬H.Adj p1 p3 ∧ ¬H.Adj p2 p4 := by
    by_cases hadjxy : H.Adj x y
    · by_cases hux : H.Adj u x
      · have hnuy : ¬H.Adj u y := fun h => h3 {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hux, h, hadjxy⟩)
        by_cases hvx : H.Adj v x
        · have hsub : ({u, v, y} : Finset W) ⊆ H.neighborFinset x := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzu | hzv | hzy
            · rw [hzu]; exact (H.mem_neighborFinset x u).mpr hux.symm
            · rw [hzv]; exact (H.mem_neighborFinset x v).mpr hvx.symm
            · rw [hzy]; exact (H.mem_neighborFinset x y).mpr hadjxy
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hvu.symm, hyu.symm]),
            Finset.card_pair hyv.symm, H.card_neighborFinset_eq_degree] at hle
          have := hdeg2 x; omega
        · refine ⟨u, v, y, x, ?_, hnuy, hvx⟩
          rw [Finset.card_insert_of_notMem (by simp [hua.symm, hva.symm, hya.symm, hxa.symm]),
            Finset.card_insert_of_notMem (by simp [hvu.symm, hyu.symm, hxu.symm]),
            Finset.card_insert_of_notMem (by simp [hyv.symm, hxv.symm]),
            Finset.card_pair hxy.symm]
      · by_cases hvy : H.Adj v y
        · have hnvx : ¬H.Adj v x := fun h => h3 {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h, hvy, hadjxy⟩)
          by_cases huy : H.Adj u y
          · have hsub : ({u, v, x} : Finset W) ⊆ H.neighborFinset y := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hzu | hzv | hzx
              · rw [hzu]; exact (H.mem_neighborFinset y u).mpr huy.symm
              · rw [hzv]; exact (H.mem_neighborFinset y v).mpr hvy.symm
              · rw [hzx]; exact (H.mem_neighborFinset y x).mpr hadjxy.symm
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hvu.symm, hxu.symm]),
              Finset.card_pair hxv.symm, H.card_neighborFinset_eq_degree] at hle
            have := hdeg2 y; omega
          · refine ⟨u, v, y, x, ?_, huy, hnvx⟩
            rw [Finset.card_insert_of_notMem (by simp [hua.symm, hva.symm, hya.symm, hxa.symm]),
              Finset.card_insert_of_notMem (by simp [hvu.symm, hyu.symm, hxu.symm]),
              Finset.card_insert_of_notMem (by simp [hyv.symm, hxv.symm]),
              Finset.card_pair hxy.symm]
        · refine ⟨u, v, x, y, ?_, hux, hvy⟩
          rw [Finset.card_insert_of_notMem (by simp [hua.symm, hva.symm, hya.symm, hxa.symm]),
            Finset.card_insert_of_notMem (by simp [hvu.symm, hyu.symm, hxu.symm]),
            Finset.card_insert_of_notMem (by simp [hxv.symm, hyv.symm]),
            Finset.card_pair hxy]
    · refine ⟨u, x, v, y, ?_, hnuv, hadjxy⟩
      rw [Finset.card_insert_of_notMem (by simp [hua.symm, hva.symm, hya.symm, hxa.symm]),
        Finset.card_insert_of_notMem (by simp [hvu.symm, hyu.symm, hxu.symm]),
        Finset.card_insert_of_notMem (by simp [hxv, hxy]),
        Finset.card_pair hyv.symm]
  obtain ⟨p1, p2, p3, p4, h5c, h13, h24⟩ := hpart
  obtain ⟨p, hp0, hp1, hp2, hp3, hp4⟩ := equiv_fin5_of_card5 hcard a p1 p2 p3 p4 h5c
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hp1]; exact hna p1
  · rw [hp0, hp2]; exact hna p2
  · rw [hp1, hp3]; exact h13
  · rw [hp2, hp4]; exact h24

lemma embed_five_deg1 {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hcard : Fintype.card W = 5) (h3 : H.CliqueFree 3)
    (hdeg2 : ∀ v : W, H.degree v ≤ 2) (a : W) (ha1 : H.degree a = 1) :
    ∃ p : Fin 5 ≃ W,
      ¬H.Adj (p 0) (p 1) ∧ ¬H.Adj (p 0) (p 2) ∧ ¬H.Adj (p 1) (p 3) ∧ ¬H.Adj (p 2) (p 4) := by
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree]; exact ha1)
  have hab : H.Adj a b := (H.mem_neighborFinset a b).mp (by rw [hb_eq]; simp)
  have hna_other : ∀ z : W, z ≠ b → ¬H.Adj a z := fun z hzb haz => by
    have : z ∈ ({b} : Finset W) := by rw [← hb_eq]; exact (H.mem_neighborFinset a z).mpr haz
    exact hzb (Finset.mem_singleton.mp this)
  let S3 := (Finset.univ : Finset W) \ {a, b}
  have hS3 : S3.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_pair hab.ne]
  by_cases hbn : ∃ c ∈ S3, H.Adj b c
  · obtain ⟨c, hcS, hbc⟩ := hbn
    have hrem2 : (S3.erase c).card = 2 := by rw [Finset.card_erase_of_mem hcS, hS3]
    obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hrem2
    have hdS : d ∈ S3 := Finset.mem_of_mem_erase (by rw [hde_eq]; simp)
    have heS : e ∈ S3 := Finset.mem_of_mem_erase (by rw [hde_eq]; simp)
    have hdc : d ≠ c := (Finset.mem_erase.mp (by rw [hde_eq]; simp)).1
    have hec : e ≠ c := (Finset.mem_erase.mp (by rw [hde_eq]; simp)).1
    have hnb : ∀ z ∈ S3.erase c, ¬H.Adj b z := fun z hz hbz => by
      have hzc : z ≠ c := (Finset.mem_erase.mp hz).1
      have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).2 (by rw [h]; simp)
      have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hcS).2 (by rw [h]; simp)
      have hsub : ({a, c, z} : Finset W) ⊆ H.neighborFinset b := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hqa | hqc | hqz
        · rw [hqa]; exact (H.mem_neighborFinset b a).mpr hab.symm
        · rw [hqc]; exact (H.mem_neighborFinset b c).mpr hbc
        · rw [hqz]; exact (H.mem_neighborFinset b z).mpr hbz
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hca.symm, hza.symm]),
        Finset.card_pair hzc.symm, H.card_neighborFinset_eq_degree] at hle
      have := hdeg2 b; omega
    have hnc_one : ¬H.Adj c d ∨ ¬H.Adj c e := by
      by_contra! hboth
      have hdb : d ≠ b := fun h => (Finset.mem_sdiff.mp hdS).2 (by rw [h]; simp)
      have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp heS).2 (by rw [h]; simp)
      have hsub : ({b, d, e} : Finset W) ⊆ H.neighborFinset c := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hqb | hqd | hqe
        · rw [hqb]; exact (H.mem_neighborFinset c b).mpr hbc.symm
        · rw [hqd]; exact (H.mem_neighborFinset c d).mpr hboth.1
        · rw [hqe]; exact (H.mem_neighborFinset c e).mpr hboth.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hdb.symm, heb.symm]),
        Finset.card_pair hde, H.card_neighborFinset_eq_degree] at hle
      have := hdeg2 c; omega
    have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hcS).2 (by rw [h]; simp)
    have hcb : c ≠ b := hbc.ne.symm
    have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hdS).2 (by rw [h]; simp)
    have hdb : d ≠ b := fun h => (Finset.mem_sdiff.mp hdS).2 (by rw [h]; simp)
    have hea : e ≠ a := fun h => (Finset.mem_sdiff.mp heS).2 (by rw [h]; simp)
    have heb : e ≠ b := fun h => (Finset.mem_sdiff.mp heS).2 (by rw [h]; simp)
    rcases hnc_one with hncd | hnce
    · have h5 : ({a, e, c, b, d} : Finset W).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hea.symm, hca.symm, hab.ne, hda.symm]),
          Finset.card_insert_of_notMem (by simp [hec, heb, hde.symm]),
          Finset.card_insert_of_notMem (by simp [hcb, hdc.symm]),
          Finset.card_pair hdb.symm]
      obtain ⟨p, hp0, hp1, hp2, hp3, hp4⟩ := equiv_fin5_of_card5 hcard a e c b d h5
      refine ⟨p, ?_, ?_, ?_, ?_⟩
      · rw [hp0, hp1]; exact hna_other e heb
      · rw [hp0, hp2]; exact hna_other c hcb
      · rw [hp1, hp3]; exact fun h => hnb e (by rw [hde_eq]; simp) h.symm
      · rw [hp2, hp4]; exact hncd
    · have h5 : ({a, d, c, b, e} : Finset W).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hda.symm, hca.symm, hab.ne, hea.symm]),
          Finset.card_insert_of_notMem (by simp [hdc, hdb, hde]),
          Finset.card_insert_of_notMem (by simp [hcb, hec.symm]),
          Finset.card_pair heb.symm]
      obtain ⟨p, hp0, hp1, hp2, hp3, hp4⟩ := equiv_fin5_of_card5 hcard a d c b e h5
      refine ⟨p, ?_, ?_, ?_, ?_⟩
      · rw [hp0, hp1]; exact hna_other d hdb
      · rw [hp0, hp2]; exact hna_other c hcb
      · rw [hp1, hp3]; exact fun h => hnb d (by rw [hde_eq]; simp) h.symm
      · rw [hp2, hp4]; exact hnce
  · push Not at hbn
    obtain ⟨c, hcS⟩ := Finset.card_pos.mp (show 0 < S3.card by omega)
    have hrem2 : (S3.erase c).card = 2 := by rw [Finset.card_erase_of_mem hcS, hS3]
    obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hrem2
    have hdS : d ∈ S3 := Finset.mem_of_mem_erase (by rw [hde_eq]; simp)
    have heS : e ∈ S3 := Finset.mem_of_mem_erase (by rw [hde_eq]; simp)
    have hdc : d ≠ c := (Finset.mem_erase.mp (by rw [hde_eq]; simp)).1
    have hec : e ≠ c := (Finset.mem_erase.mp (by rw [hde_eq]; simp)).1
    have hnon3 : ¬H.Adj c d ∨ ¬H.Adj c e ∨ ¬H.Adj d e := by
      by_contra! hall
      exact h3 {c, d, e} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hall.1, hall.2.1, hall.2.2⟩)
    have hpick : ∃ q1 q2 q3 : W, q1 ∈ S3 ∧ q2 ∈ S3 ∧ q3 ∈ S3 ∧
        q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧ ¬H.Adj q2 q3 := by
      rcases hnon3 with h | h | h
      · exact ⟨e, c, d, heS, hcS, hdS, hec, hde.symm, hdc.symm, h⟩
      · exact ⟨d, c, e, hdS, hcS, heS, hdc, hde, hec.symm, h⟩
      · exact ⟨c, d, e, hcS, hdS, heS, hdc.symm, hec.symm, hde, h⟩
    obtain ⟨q1, q2, q3, hq1, hq2, hq3, h12, h13, h23, hn23⟩ := hpick
    have hq1a : q1 ≠ a := fun h => (Finset.mem_sdiff.mp hq1).2 (by rw [h]; simp)
    have hq1b : q1 ≠ b := fun h => (Finset.mem_sdiff.mp hq1).2 (by rw [h]; simp)
    have hq2a : q2 ≠ a := fun h => (Finset.mem_sdiff.mp hq2).2 (by rw [h]; simp)
    have hq2b : q2 ≠ b := fun h => (Finset.mem_sdiff.mp hq2).2 (by rw [h]; simp)
    have hq3a : q3 ≠ a := fun h => (Finset.mem_sdiff.mp hq3).2 (by rw [h]; simp)
    have hq3b : q3 ≠ b := fun h => (Finset.mem_sdiff.mp hq3).2 (by rw [h]; simp)
    have h5 : ({a, q1, q2, b, q3} : Finset W).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hq1a.symm, hq2a.symm, hab.ne, hq3a.symm]),
        Finset.card_insert_of_notMem (by simp [h12, hq1b, h13]),
        Finset.card_insert_of_notMem (by simp [hq2b, h23]),
        Finset.card_pair hq3b.symm]
    obtain ⟨p, hp0, hp1, hp2, hp3, hp4⟩ := equiv_fin5_of_card5 hcard a q1 q2 b q3 h5
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · rw [hp0, hp1]; exact hna_other q1 hq1b
    · rw [hp0, hp2]; exact hna_other q2 hq2b
    · rw [hp1, hp3]; exact fun h => hbn q1 hq1 h.symm
    · rw [hp2, hp4]; exact hn23

lemma embed_five_reg2 {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hcard : Fintype.card W = 5) (h3 : H.CliqueFree 3)
    (hreg2 : ∀ v : W, H.degree v = 2) :
    ∃ p : Fin 5 ≃ W,
      ¬H.Adj (p 0) (p 1) ∧ ¬H.Adj (p 0) (p 2) ∧ ¬H.Adj (p 1) (p 3) ∧ ¬H.Adj (p 2) (p 4) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  have hNa : (H.neighborFinset a).card = 2 := by rw [H.card_neighborFinset_eq_degree, hreg2 a]
  obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hNa
  have hab : H.Adj a b := (H.mem_neighborFinset a b).mp (by rw [hbc_eq]; simp)
  have hac : H.Adj a c := (H.mem_neighborFinset a c).mp (by rw [hbc_eq]; simp)
  have hnbc : ¬H.Adj b c := fun h => h3 {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, h⟩)
  let S2 := (Finset.univ : Finset W) \ {a, b, c}
  have hS2 : S2.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc]
  obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hS2
  have hdS : d ∈ S2 := by rw [hde_eq]; simp
  have heS : e ∈ S2 := by rw [hde_eq]; simp
  have hnb_in : ∃ z ∈ S2, H.Adj b z := by
    by_contra! hall
    have hsub : H.neighborFinset b ⊆ {a} := by
      intro z hz
      have hbz : H.Adj b z := (H.mem_neighborFinset b z).mp hz
      by_contra hza
      rw [Finset.mem_singleton] at hza
      have hzb : z ≠ b := hbz.ne.symm
      have hzc : z ≠ c := fun h => hnbc (h ▸ hbz)
      exact hall z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hza, hzb, hzc]⟩) hbz
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, hreg2 b, Finset.card_singleton] at hle
    omega
  have hpick : ∃ d' e' : W, S2 = {d', e'} ∧ d' ≠ e' ∧ H.Adj b d' ∧ ¬H.Adj b e' := by
    obtain ⟨z, hzS, hbz⟩ := hnb_in
    rw [hde_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with hzd | hze
    · rw [hzd] at hbz
      refine ⟨d, e, hde_eq, hde, hbz, fun hbe => ?_⟩
      have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hdS).2 (by rw [h]; simp)
      have hea : e ≠ a := fun h => (Finset.mem_sdiff.mp heS).2 (by rw [h]; simp)
      have hsub : ({a, d, e} : Finset W) ⊆ H.neighborFinset b := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hqa | hqd | hqe
        · rw [hqa]; exact (H.mem_neighborFinset b a).mpr hab.symm
        · rw [hqd]; exact (H.mem_neighborFinset b d).mpr hbz
        · rw [hqe]; exact (H.mem_neighborFinset b e).mpr hbe
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hda.symm, hea.symm]),
        Finset.card_pair hde, H.card_neighborFinset_eq_degree, hreg2 b] at hle
      omega
    · rw [hze] at hbz
      refine ⟨e, d, by rw [hde_eq, Finset.pair_comm], hde.symm, hbz, fun hbd => ?_⟩
      have hea : e ≠ a := fun h => (Finset.mem_sdiff.mp heS).2 (by rw [h]; simp)
      have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hdS).2 (by rw [h]; simp)
      have hsub : ({a, e, d} : Finset W) ⊆ H.neighborFinset b := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hqa | hqe | hqd
        · rw [hqa]; exact (H.mem_neighborFinset b a).mpr hab.symm
        · rw [hqe]; exact (H.mem_neighborFinset b e).mpr hbz
        · rw [hqd]; exact (H.mem_neighborFinset b d).mpr hbd
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hea.symm, hda.symm]),
        Finset.card_pair hde.symm, H.card_neighborFinset_eq_degree, hreg2 b] at hle
      omega
  obtain ⟨d', e', hS2', hd'e', hbd', hnbe'⟩ := hpick
  have hd'S : d' ∈ S2 := by rw [hS2']; simp
  have he'S : e' ∈ S2 := by rw [hS2']; simp
  have hnad' : ¬H.Adj a d' := fun h => by
    have : d' ∈ ({b, c} : Finset W) := by rw [← hbc_eq]; exact (H.mem_neighborFinset a d').mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact (Finset.mem_sdiff.mp hd'S).2 (by rcases this with h1 | h1 <;> simp [h1])
  have hnae' : ¬H.Adj a e' := fun h => by
    have : e' ∈ ({b, c} : Finset W) := by rw [← hbc_eq]; exact (H.mem_neighborFinset a e').mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact (Finset.mem_sdiff.mp he'S).2 (by rcases this with h1 | h1 <;> simp [h1])
  have hnd'c : ¬H.Adj d' c := fun hd'c => by
    have hnd'e' : ¬H.Adj d' e' := fun hd'e'' => by
      have hsub : ({b, c, e'} : Finset W) ⊆ H.neighborFinset d' := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with hqb | hqc | hqe'
        · rw [hqb]; exact (H.mem_neighborFinset d' b).mpr hbd'.symm
        · rw [hqc]; exact (H.mem_neighborFinset d' c).mpr hd'c
        · rw [hqe']; exact (H.mem_neighborFinset d' e').mpr hd'e''
      have he'b : e' ≠ b := fun h => (Finset.mem_sdiff.mp he'S).2 (by rw [h]; simp)
      have he'c : e' ≠ c := fun h => (Finset.mem_sdiff.mp he'S).2 (by rw [h]; simp)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hbc, he'b.symm]),
        Finset.card_pair he'c.symm, H.card_neighborFinset_eq_degree, hreg2 d'] at hle
      omega
    have hsub_e : H.neighborFinset e' ⊆ {c} := by
      intro z hz
      have he'z : H.Adj e' z := (H.mem_neighborFinset e' z).mp hz
      rw [Finset.mem_singleton]
      by_contra hzc
      have hza : z ≠ a := fun h => hnae' (h ▸ he'z.symm)
      have hzb : z ≠ b := fun h => hnbe' (h ▸ he'z.symm)
      have hzS : z ∈ S2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hza, hzb, hzc]⟩
      rw [hS2', Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with hzd' | hze'
      · exact hnd'e' (hzd' ▸ he'z.symm)
      · exact H.loopless.irrefl e' (hze' ▸ he'z)
    have hle := Finset.card_le_card hsub_e
    rw [H.card_neighborFinset_eq_degree, hreg2 e', Finset.card_singleton] at hle
    omega
  have hd'a : d' ≠ a := fun h => (Finset.mem_sdiff.mp hd'S).2 (by rw [h]; simp)
  have hd'b : d' ≠ b := fun h => (Finset.mem_sdiff.mp hd'S).2 (by rw [h]; simp)
  have hd'c : d' ≠ c := fun h => (Finset.mem_sdiff.mp hd'S).2 (by rw [h]; simp)
  have he'a : e' ≠ a := fun h => (Finset.mem_sdiff.mp he'S).2 (by rw [h]; simp)
  have he'b : e' ≠ b := fun h => (Finset.mem_sdiff.mp he'S).2 (by rw [h]; simp)
  have he'c : e' ≠ c := fun h => (Finset.mem_sdiff.mp he'S).2 (by rw [h]; simp)
  have h5 : ({a, e', d', b, c} : Finset W).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [he'a.symm, hd'a.symm, hab.ne, hac.ne]),
      Finset.card_insert_of_notMem (by simp [hd'e'.symm, he'b, he'c]),
      Finset.card_insert_of_notMem (by simp [hd'b, hd'c]),
      Finset.card_pair hbc]
  obtain ⟨p, hp0, hp1, hp2, hp3, hp4⟩ := equiv_fin5_of_card5 hcard a e' d' b c h5
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hp1]; exact hnae'
  · rw [hp0, hp2]; exact hnad'
  · rw [hp1, hp3]; exact fun h => hnbe' h.symm
  · rw [hp2, hp4]; exact hnd'c

lemma embed_five_aux {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hcard : Fintype.card W = 5) (h3 : H.CliqueFree 3)
    (hdeg3 : ∀ v : W, H.degree v ≤ 3) (he5 : (H.cliqueFinset 2).card ≤ 5) :
    ∃ p : Fin 5 ≃ W,
      ¬H.Adj (p 0) (p 1) ∧ ¬H.Adj (p 0) (p 2) ∧ ¬H.Adj (p 1) (p 3) ∧ ¬H.Adj (p 2) (p 4) := by
  by_cases h3v : ∃ u : W, H.degree u = 3
  · obtain ⟨u, hu3⟩ := h3v
    exact embed_five_deg3 H hcard h3 he5 u hu3
  · push Not at h3v
    have hdeg2 : ∀ v : W, H.degree v ≤ 2 := fun v => by have := hdeg3 v; have := h3v v; omega
    by_cases h0v : ∃ a : W, H.degree a = 0
    · obtain ⟨a, ha0⟩ := h0v
      exact embed_five_deg0 H hcard h3 hdeg2 a ha0
    · push Not at h0v
      by_cases h1v : ∃ a : W, H.degree a = 1
      · obtain ⟨a, ha1⟩ := h1v
        exact embed_five_deg1 H hcard h3 hdeg2 a ha1
      · push Not at h1v
        exact embed_five_reg2 H hcard h3 fun v => by have := hdeg2 v; have := h0v v; have := h1v v; omega

lemma embed_of_good_five (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (hno6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬Cᶜ.IsClique (I : Set (Fin 13)))
    (x y : Fin 13) (hxy : x ≠ y) (hnxy : ¬C.Adj x y)
    (T : Finset (Fin 13)) (hTcard : T.card = 5)
    (hTsub : T ⊆ Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y)
    (hTe : ((C.cliqueFinset 2).filter (· ⊆ T)).card ≤ 5) :
    G7 ⊑ Cᶜ := by
  let H := C.induce (T : Set (Fin 13))
  have hHcard : Fintype.card (T : Set (Fin 13)) = 5 := by rw [card_coe_finset, hTcard]
  have hH3 : H.CliqueFree 3 := (C.cliqueFree_induce_iff (T : Set (Fin 13)) 3).mpr h3.cliqueFreeOn
  have hHe : (H.cliqueFinset 2).card ≤ 5 := by rw [← inside_edges_eq_induced C T]; exact hTe
  have hHdeg3 : ∀ u : (T : Set (Fin 13)), H.degree u ≤ 3 := by
    intro u
    by_contra! hge4
    have hle4 : H.degree u ≤ 4 := by
      have hmem : u ∉ H.neighborFinset u := H.notMem_neighborFinset_self u
      have hle' := Finset.card_le_card (Finset.subset_univ (insert u (H.neighborFinset u)))
      rw [Finset.card_insert_of_notMem hmem, H.card_neighborFinset_eq_degree, Finset.card_univ, hHcard] at hle'
      omega
    have hNu_card : (T ∩ C.neighborFinset u.val).card = 4 := by
      rw [← degree_induce_eq C T u]
      change H.degree u = 4
      omega
    let S6 := insert x (insert y (T ∩ C.neighborFinset u.val))
    have hx_not : x ∉ T := fun hx =>
      ((Cᶜ.mem_neighborFinset x x).mp (Finset.mem_inter.mp (hTsub hx)).1).1 rfl
    have hy_not : y ∉ T := fun hy =>
      ((Cᶜ.mem_neighborFinset y y).mp (Finset.mem_inter.mp (hTsub hy)).2).1 rfl
    have hS6card : S6.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_inter, not_or]; exact ⟨hxy, fun h => hx_not h.1⟩),
        Finset.card_insert_of_notMem (fun h => hy_not (Finset.mem_inter.mp h).1), hNu_card]
    have hS6ind : Cᶜ.IsClique (S6 : Set (Fin 13)) := by
      intro a ha b hb hab
      refine ⟨hab, fun hadj => ?_⟩
      simp only [S6, Finset.mem_coe, Finset.mem_insert, Finset.mem_inter] at ha hb
      rcases ha with hax | hay | ⟨haT, hau⟩
      · rcases hb with hbx | hby | ⟨hbT, _⟩
        · exact hab (hax.trans hbx.symm)
        · exact hnxy (hax ▸ hby ▸ hadj)
        · exact ((Cᶜ.mem_neighborFinset x b).mp (Finset.mem_inter.mp (hTsub hbT)).1).2 (hax ▸ hadj)
      · rcases hb with hbx | hby | ⟨hbT, _⟩
        · exact hnxy (hay ▸ hbx ▸ hadj.symm)
        · exact hab (hay.trans hby.symm)
        · exact ((Cᶜ.mem_neighborFinset y b).mp (Finset.mem_inter.mp (hTsub hbT)).2).2 (hay ▸ hadj)
      · rcases hb with hbx | hby | ⟨_, hbu⟩
        · exact ((Cᶜ.mem_neighborFinset x a).mp (Finset.mem_inter.mp (hTsub haT)).1).2 (hbx ▸ hadj.symm)
        · exact ((Cᶜ.mem_neighborFinset y a).mp (Finset.mem_inter.mp (hTsub haT)).2).2 (hby ▸ hadj.symm)
        · exact h3 {u.val, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨(C.mem_neighborFinset u.val a).mp hau, (C.mem_neighborFinset u.val b).mp hbu, hadj⟩)
    exact hno6 S6 hS6card hS6ind
  obtain ⟨p, h01, h02, h13, h24⟩ := embed_five_aux H hHcard hH3 hHdeg3 hHe
  let f : Fin 7 → Fin 13 := fun i =>
    if h : i.val < 5 then (p ⟨i.val, h⟩).val
    else if i.val = 5 then x else y
  have hx_not : x ∉ T := fun hx =>
    ((Cᶜ.mem_neighborFinset x x).mp (Finset.mem_inter.mp (hTsub hx)).1).1 rfl
  have hy_not : y ∉ T := fun hy =>
    ((Cᶜ.mem_neighborFinset y y).mp (Finset.mem_inter.mp (hTsub hy)).2).1 rfl
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · simp only [f, hi, hj, dite_true] at hij
      have h5eq : (⟨i.val, hi⟩ : Fin 5) = ⟨j.val, hj⟩ := p.injective (Subtype.ext hij)
      exact Fin.ext (congrArg (Fin.val (n := 5)) h5eq)
    · exfalso
      simp only [f, hi, hj, dite_true, dite_false] at hij
      split_ifs at hij
      · exact hx_not (hij ▸ (p ⟨i.val, hi⟩).property)
      · exact hy_not (hij ▸ (p ⟨i.val, hi⟩).property)
    · exfalso
      simp only [f, hi, hj, dite_true, dite_false] at hij
      split_ifs at hij
      · exact hx_not (hij.symm ▸ (p ⟨j.val, hj⟩).property)
      · exact hy_not (hij.symm ▸ (p ⟨j.val, hj⟩).property)
    · simp only [f, hi, hj, dite_false] at hij
      have hi56 : i.val = 5 ∨ i.val = 6 := by omega
      have hj56 : j.val = 5 ∨ j.val = 6 := by omega
      rcases hi56 with hi5 | hi6 <;> rcases hj56 with hj5 | hj6
      · exact Fin.ext (by omega)
      · simp only [hi5, hj6, ite_true, show ¬(6 = 5) by decide, ite_false] at hij
        exact (hxy hij).elim
      · simp only [hi6, hj5, ite_true, show ¬(6 = 5) by decide, ite_false] at hij
        exact (hxy hij.symm).elim
      · exact Fin.ext (by omega)
  refine copy_of_emb C f hinj fun i j hadj => ?_
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
  · refine maskH2_of_five_nonedges i j hi hj (fun h => C.loopless.irrefl _ (h ▸ hadj)) ?_ ?_ ?_ ?_
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h01 hadj
      · exact h01 hadj.symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h02 hadj
      · exact h02 hadj.symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h13 hadj
      · exact h13 hadj.symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h24 hadj
      · exact h24 hadj.symm
  · exfalso
    simp only [f, hi, hj, dite_true, dite_false] at hadj
    split_ifs at hadj
    · exact ((Cᶜ.mem_neighborFinset x _).mp (Finset.mem_inter.mp (hTsub (p ⟨i.val, hi⟩).property)).1).2 hadj.symm
    · exact ((Cᶜ.mem_neighborFinset y _).mp (Finset.mem_inter.mp (hTsub (p ⟨i.val, hi⟩).property)).2).2 hadj.symm
  · exfalso
    simp only [f, hi, hj, dite_true, dite_false] at hadj
    split_ifs at hadj
    · exact ((Cᶜ.mem_neighborFinset x _).mp (Finset.mem_inter.mp (hTsub (p ⟨j.val, hj⟩).property)).1).2 hadj
    · exact ((Cᶜ.mem_neighborFinset y _).mp (Finset.mem_inter.mp (hTsub (p ⟨j.val, hj⟩).property)).2).2 hadj
  · exfalso
    simp only [f, hi, hj, dite_false] at hadj
    split_ifs at hadj
    · exact C.loopless.irrefl x hadj
    · exact hnxy hadj
    · exact hnxy hadj.symm
    · exact C.loopless.irrefl y hadj

/-- Step 3A: From a `K_{3,3}` in `S(x, y)`, produce a good 5-subset in another non-adjacent pair's `S`. -/
lemma exists_good_of_k33 (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (hno6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬Cᶜ.IsClique (I : Set (Fin 13)))
    (x y : Fin 13) (hxy : x ≠ y) (hnxy : ¬C.Adj x y)
    (S6 : Finset (Fin 13)) (hS6card : S6.card = 6)
    (hS6sub : S6 ⊆ Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y)
    (hS6e : ((C.cliqueFinset 2).filter (· ⊆ S6)).card = 9) :
    ∃ x' y' : Fin 13, x' ≠ y' ∧ ¬C.Adj x' y' ∧
      ∃ T : Finset (Fin 13), T.card = 5 ∧ T ⊆ Cᶜ.neighborFinset x' ∩ Cᶜ.neighborFinset y' ∧
        ((C.cliqueFinset 2).filter (· ⊆ T)).card ≤ 5 := by
  have hx_not : x ∉ S6 := fun hx => ((Cᶜ.mem_neighborFinset x x).mp (Finset.mem_inter.mp (hS6sub hx)).1).1 rfl
  have hy_not : y ∉ S6 := fun hy => ((Cᶜ.mem_neighborFinset y y).mp (Finset.mem_inter.mp (hS6sub hy)).2).1 rfl
  have hdeg_le3 : ∀ u ∈ S6, (S6 ∩ C.neighborFinset u).card ≤ 3 := by
    intro u hu
    by_contra! hge4
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hge4
    let I6 := insert x (insert y U)
    have hxU : x ∉ U := fun h => hx_not (Finset.mem_inter.mp (hUsub h)).1
    have hyU : y ∉ U := fun h => hy_not (Finset.mem_inter.mp (hUsub h)).1
    have hIcard : I6.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxU]), Finset.card_insert_of_notMem hyU, hUcard]
    have hIind : Cᶜ.IsClique (I6 : Set (Fin 13)) := by
      intro a ha b hb hab
      refine ⟨hab, fun hadj => ?_⟩
      simp only [I6, Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with hax | hay | haU
      · rcases hb with hbx | hby | hbU
        · exact hab (hax.trans hbx.symm)
        · exact hnxy (hax ▸ hby ▸ hadj)
        · exact ((Cᶜ.mem_neighborFinset x b).mp (Finset.mem_inter.mp (hS6sub (Finset.mem_inter.mp (hUsub hbU)).1)).1).2 (hax ▸ hadj)
      · rcases hb with hbx | hby | hbU
        · exact hnxy (hay ▸ hbx ▸ hadj.symm)
        · exact hab (hay.trans hby.symm)
        · exact ((Cᶜ.mem_neighborFinset y b).mp (Finset.mem_inter.mp (hS6sub (Finset.mem_inter.mp (hUsub hbU)).1)).2).2 (hay ▸ hadj)
      · rcases hb with hbx | hby | hbU
        · exact ((Cᶜ.mem_neighborFinset x a).mp (Finset.mem_inter.mp (hS6sub (Finset.mem_inter.mp (hUsub haU)).1)).1).2 (hbx ▸ hadj.symm)
        · exact ((Cᶜ.mem_neighborFinset y a).mp (Finset.mem_inter.mp (hS6sub (Finset.mem_inter.mp (hUsub haU)).1)).2).2 (hby ▸ hadj.symm)
        · exact h3 {u, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨(C.mem_neighborFinset u a).mp (Finset.mem_inter.mp (hUsub haU)).2,
             (C.mem_neighborFinset u b).mp (Finset.mem_inter.mp (hUsub hbU)).2, hadj⟩)
    exact hno6 I6 hIcard hIind
  have hdeg_eq3 : ∀ u ∈ S6, (S6 ∩ C.neighborFinset u).card = 3 := by
    intro u hu
    by_contra hne
    have hlt : (S6 ∩ C.neighborFinset u).card ≤ 2 := by have := hdeg_le3 u hu; omega
    have hsum := sum_deg_inside_eq_twice_edges C S6
    rw [hS6e, ← Finset.add_sum_erase _ _ hu] at hsum
    have hrest : ∑ w ∈ S6.erase u, (S6 ∩ C.neighborFinset w).card ≤ 15 := by
      calc ∑ w ∈ S6.erase u, (S6 ∩ C.neighborFinset w).card
          ≤ ∑ _w ∈ S6.erase u, 3 := Finset.sum_le_sum fun w hw => hdeg_le3 w (Finset.mem_of_mem_erase hw)
        _ = 15 := by rw [Finset.sum_const, Finset.card_erase_of_mem hu, hS6card]; rfl
    omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (show 0 < S6.card by omega)
  let B := S6 ∩ C.neighborFinset a0
  let A := S6 \ B
  have hBsub : B ⊆ S6 := Finset.inter_subset_left
  have hAsub : A ⊆ S6 := Finset.sdiff_subset
  have hBcard : B.card = 3 := hdeg_eq3 a0 ha0
  have hAcard : A.card = 3 := by rw [Finset.card_sdiff_of_subset hBsub, hS6card, hBcard]
  have hBind : ∀ b1 ∈ B, ∀ b2 ∈ B, ¬C.Adj b1 b2 := fun b1 hb1 b2 hb2 h =>
    h3 {a0, b1, b2} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(C.mem_neighborFinset a0 b1).mp (Finset.mem_inter.mp hb1).2,
       (C.mem_neighborFinset a0 b2).mp (Finset.mem_inter.mp hb2).2, h⟩)
  have hAB_all : ∀ a ∈ A, ∀ b ∈ B, C.Adj a b := by
    intro a ha b hb
    have hsub : S6 ∩ C.neighborFinset b ⊆ A := by
      intro z hz
      obtain ⟨hzS, hzb⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_sdiff.mpr ⟨hzS, fun hzB => hBind b hb z hzB ((C.mem_neighborFinset b z).mp hzb)⟩
    have heq : S6 ∩ C.neighborFinset b = A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hAcard, hdeg_eq3 b (hBsub hb)])
    have ha' : a ∈ S6 ∩ C.neighborFinset b := heq ▸ ha
    exact ((C.mem_neighborFinset b a).mp (Finset.mem_inter.mp ha').2).symm
  have hAind : ∀ a1 ∈ A, ∀ a2 ∈ A, ¬C.Adj a1 a2 := by
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    intro a1 ha1 a2 ha2 h
    exact h3 {b0, a1, a2} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(hAB_all a1 ha1 b0 hb0).symm, (hAB_all a2 ha2 b0 hb0).symm, h⟩)
  let R := Finset.univ \ insert x (insert y S6)
  have hRcard : R.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hxy, hx_not]), Finset.card_insert_of_notMem hy_not, hS6card]
  let R_A := R.filter fun r => ∃ a ∈ A, C.Adj r a
  let R_notA := R.filter fun r => ¬∃ a ∈ A, C.Adj r a
  have hRsplit : R_A.card + R_notA.card = 5 := by
    rw [← hRcard]; exact card_filter_add_not R _
  have hwin : ∀ (P : Finset (Fin 13)), P.card = 3 → P ⊆ S6 →
      (∀ u ∈ P, ∀ v ∈ P, ¬C.Adj u v) →
      ∀ (R2 : Finset (Fin 13)), R2.card = 2 → R2 ⊆ R →
      (∀ p ∈ P, ∀ r ∈ R2, ¬C.Adj p r) →
      ∃ x' y' : Fin 13, x' ≠ y' ∧ ¬C.Adj x' y' ∧
        ∃ T : Finset (Fin 13), T.card = 5 ∧ T ⊆ Cᶜ.neighborFinset x' ∩ Cᶜ.neighborFinset y' ∧
          ((C.cliqueFinset 2).filter (· ⊆ T)).card ≤ 5 := by
    intro P hPcard hPsub hPind R2 hR2card hR2sub hnoPR
    obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    have hP2 : (P.erase p1).card = 2 := by rw [Finset.card_erase_of_mem hp1, hPcard]
    obtain ⟨p2, p3, hp23, hP2_eq⟩ := Finset.card_eq_two.mp hP2
    have hp2 : p2 ∈ P := Finset.mem_of_mem_erase (by rw [hP2_eq]; simp)
    have hp3 : p3 ∈ P := Finset.mem_of_mem_erase (by rw [hP2_eq]; simp)
    have hp12 : p1 ≠ p2 := (Finset.mem_erase.mp (by rw [hP2_eq]; simp)).1.symm
    have hp13 : p1 ≠ p3 := (Finset.mem_erase.mp (by rw [hP2_eq]; simp)).1.symm
    let T := insert x (insert y (insert p3 R2))
    have hxR : x ∉ R2 := fun h => (Finset.mem_sdiff.mp (hR2sub h)).2 (by simp)
    have hyR : y ∉ R2 := fun h => (Finset.mem_sdiff.mp (hR2sub h)).2 (by simp)
    have hp3R : p3 ∉ R2 := fun h => (Finset.mem_sdiff.mp (hR2sub h)).2 (by simp [hPsub hp3])
    have hxp1 : p1 ≠ x := fun h => hx_not (h ▸ hPsub hp1)
    have hyp1 : p1 ≠ y := fun h => hy_not (h ▸ hPsub hp1)
    have hxp2 : p2 ≠ x := fun h => hx_not (h ▸ hPsub hp2)
    have hyp2 : p2 ≠ y := fun h => hy_not (h ▸ hPsub hp2)
    have hxp3 : x ≠ p3 := fun h => hx_not (h ▸ hPsub hp3)
    have hyp3 : y ≠ p3 := fun h => hy_not (h ▸ hPsub hp3)
    have hTcard : T.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxp3, hxR]),
        Finset.card_insert_of_notMem (by simp [hyp3, hyR]),
        Finset.card_insert_of_notMem hp3R, hR2card]
    have hTsub : T ⊆ Cᶜ.neighborFinset p1 ∩ Cᶜ.neighborFinset p2 := by
      intro z hz
      simp only [T, Finset.mem_insert] at hz
      refine Finset.mem_inter.mpr ⟨(Cᶜ.mem_neighborFinset p1 z).mpr ?_, (Cᶜ.mem_neighborFinset p2 z).mpr ?_⟩
      · rcases hz with hzx | hzy | hzp3 | hzR
        · rw [hzx]
          exact ⟨hxp1, fun h => ((Cᶜ.mem_neighborFinset x p1).mp (Finset.mem_inter.mp (hS6sub (hPsub hp1))).1).2 h.symm⟩
        · rw [hzy]
          exact ⟨hyp1, fun h => ((Cᶜ.mem_neighborFinset y p1).mp (Finset.mem_inter.mp (hS6sub (hPsub hp1))).2).2 h.symm⟩
        · rw [hzp3]; exact ⟨hp13, hPind p1 hp1 p3 hp3⟩
        · exact ⟨fun h => (Finset.mem_sdiff.mp (hR2sub hzR)).2 (by simp [h ▸ hPsub hp1]), hnoPR p1 hp1 z hzR⟩
      · rcases hz with hzx | hzy | hzp3 | hzR
        · rw [hzx]
          exact ⟨hxp2, fun h => ((Cᶜ.mem_neighborFinset x p2).mp (Finset.mem_inter.mp (hS6sub (hPsub hp2))).1).2 h.symm⟩
        · rw [hzy]
          exact ⟨hyp2, fun h => ((Cᶜ.mem_neighborFinset y p2).mp (Finset.mem_inter.mp (hS6sub (hPsub hp2))).2).2 h.symm⟩
        · rw [hzp3]; exact ⟨hp23, hPind p2 hp2 p3 hp3⟩
        · exact ⟨fun h => (Finset.mem_sdiff.mp (hR2sub hzR)).2 (by simp [h ▸ hPsub hp2]), hnoPR p2 hp2 z hzR⟩
    have hTe4 : ((C.cliqueFinset 2).filter (· ⊆ T)).card ≤ 4 := by
      have hsub_er : (C.cliqueFinset 2).filter (· ⊆ T) ⊆ (C.cliqueFinset 2).filter (· ⊆ T.erase p3) := by
        intro e he
        obtain ⟨he', hsub⟩ := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨he', fun z hz => Finset.mem_erase.mpr ⟨?_, hsub hz⟩⟩
        intro hzp3
        have hc := C.mem_cliqueFinset_iff.mp he'
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc.card_eq
        have hadj : C.Adj u v := hc.isClique (by simp) (by simp) huv
        have hnop3 : ∀ q ∈ T, ¬C.Adj p3 q := fun q hq h => by
          simp only [T, Finset.mem_insert] at hq
          rcases hq with hqx | hqy | hqp3 | hqR
          · exact ((Cᶜ.mem_neighborFinset x p3).mp (Finset.mem_inter.mp (hS6sub (hPsub hp3))).1).2 (hqx ▸ h).symm
          · exact ((Cᶜ.mem_neighborFinset y p3).mp (Finset.mem_inter.mp (hS6sub (hPsub hp3))).2).2 (hqy ▸ h).symm
          · exact C.loopless.irrefl p3 (hqp3 ▸ h)
          · exact hnoPR p3 hp3 q hqR h
        rcases Finset.mem_insert.mp hz with hzu | hzv
        · exact hnop3 v (hsub (by simp)) (by rw [← hzp3, hzu]; exact hadj)
        · exact hnop3 u (hsub (by simp)) (by rw [← hzp3, Finset.mem_singleton.mp hzv]; exact hadj.symm)
      have hm := mantel_subset C h3 (T.erase p3)
      have hcard4 : (T.erase p3).card = 4 := by
        rw [Finset.card_erase_of_mem (by simp [T]), hTcard]
      rw [hcard4] at hm
      have hle := Finset.card_le_card hsub_er
      omega
    exact ⟨p1, p2, hp12, hPind p1 hp1 p2 hp2, T, hTcard, hTsub, by omega⟩
  by_cases hnotA2 : 2 ≤ R_notA.card
  · obtain ⟨R2, hR2sub, hR2card⟩ := Finset.exists_subset_card_eq hnotA2
    refine hwin A hAcard hAsub hAind R2 hR2card (hR2sub.trans (Finset.filter_subset _ R)) ?_
    intro a ha r hr har
    exact (Finset.mem_filter.mp (hR2sub hr)).2 ⟨a, ha, har.symm⟩
  · have hA2 : 2 ≤ R_A.card := by omega
    obtain ⟨R2, hR2sub, hR2card⟩ := Finset.exists_subset_card_eq hA2
    refine hwin B hBcard hBsub hBind R2 hR2card (hR2sub.trans (Finset.filter_subset _ R)) ?_
    intro b hb r hr hbr
    obtain ⟨a, ha, hra⟩ := (Finset.mem_filter.mp (hR2sub hr)).2
    exact h3 {a, b, r} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hAB_all a ha b hb, hra.symm, hbr⟩)

/-- Step 3B: From any 6 common non-neighbors of a non-adjacent pair, find a good 5-subset. -/
lemma exists_good_of_six (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (hno6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬Cᶜ.IsClique (I : Set (Fin 13)))
    (x y : Fin 13) (hxy : x ≠ y) (hnxy : ¬C.Adj x y)
    (S6 : Finset (Fin 13)) (hS6card : S6.card = 6)
    (hS6sub : S6 ⊆ Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y) :
    ∃ x' y' : Fin 13, x' ≠ y' ∧ ¬C.Adj x' y' ∧
      ∃ T : Finset (Fin 13), T.card = 5 ∧ T ⊆ Cᶜ.neighborFinset x' ∩ Cᶜ.neighborFinset y' ∧
        ((C.cliqueFinset 2).filter (· ⊆ T)).card ≤ 5 := by
  by_cases he9 : ((C.cliqueFinset 2).filter (· ⊆ S6)).card = 9
  · exact exists_good_of_k33 C h3 hno6 x y hxy hnxy S6 hS6card hS6sub he9
  · have hm := mantel_subset C h3 S6
    rw [hS6card] at hm
    have he8 : ((C.cliqueFinset 2).filter (· ⊆ S6)).card ≤ 8 := by omega
    have hsum_er : ∑ u ∈ S6, ((C.cliqueFinset 2).filter (· ⊆ S6.erase u)).card =
        4 * ((C.cliqueFinset 2).filter (· ⊆ S6)).card := by
      have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (u : Fin 13) (e : Finset (Fin 13)) => e ⊆ S6.erase u)
        (s := S6) (t := (C.cliqueFinset 2).filter (· ⊆ S6))
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_filter] at hb
      have hl : ∀ u ∈ S6, (C.cliqueFinset 2).filter (fun e => e ⊆ S6 ∧ e ⊆ S6.erase u) =
          (C.cliqueFinset 2).filter (· ⊆ S6.erase u) := fun u _ => by
        ext e; simp only [Finset.mem_filter, and_congr_right_iff]
        intro _; exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.erase_subset u S6), h⟩⟩
      rw [Finset.sum_congr rfl fun u hu => congrArg Finset.card (hl u hu)] at hb
      rw [hb]
      have hr : ∀ e ∈ (C.cliqueFinset 2).filter (· ⊆ S6),
          (S6.filter (fun u => e ⊆ S6.erase u)).card = 4 := by
        intro e he
        obtain ⟨he', hsub⟩ := Finset.mem_filter.mp he
        have hc2 := (C.mem_cliqueFinset_iff.mp he').card_eq
        have heq : S6.filter (fun u => e ⊆ S6.erase u) = S6 \ e := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff, and_congr_right_iff]
          intro _
          exact ⟨fun h hu => (Finset.mem_erase.mp (h hu)).1 rfl,
                 fun hu z hz => Finset.mem_erase.mpr ⟨fun hzu => hu (hzu ▸ hz), hsub hz⟩⟩
        rw [heq, Finset.card_sdiff_of_subset hsub, hS6card, hc2]
      rw [Finset.sum_congr rfl hr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hex_u : ∃ u ∈ S6, ((C.cliqueFinset 2).filter (· ⊆ S6.erase u)).card ≤ 5 := by
      by_contra! hall
      have hge := Finset.sum_le_sum fun u hu => Nat.succ_le_of_lt (hall u hu)
      rw [Finset.sum_const, hS6card, smul_eq_mul] at hge
      omega
    obtain ⟨u, huS, hue⟩ := hex_u
    exact ⟨x, y, hxy, hnxy, S6.erase u, by rw [Finset.card_erase_of_mem huS, hS6card],
      (Finset.erase_subset u S6).trans hS6sub, hue⟩

/-- Step 3C: From any 5 common non-neighbors of a non-adjacent pair, find a good 5-subset. -/
lemma exists_good_of_five (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (hno6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬Cᶜ.IsClique (I : Set (Fin 13)))
    (x y : Fin 13) (hxy : x ≠ y) (hnxy : ¬C.Adj x y)
    (S5 : Finset (Fin 13)) (hS5card : S5.card = 5)
    (hS5sub : S5 ⊆ Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y) :
    ∃ x' y' : Fin 13, x' ≠ y' ∧ ¬C.Adj x' y' ∧
      ∃ T : Finset (Fin 13), T.card = 5 ∧ T ⊆ Cᶜ.neighborFinset x' ∩ Cᶜ.neighborFinset y' ∧
        ((C.cliqueFinset 2).filter (· ⊆ T)).card ≤ 5 := by
  by_cases he5 : ((C.cliqueFinset 2).filter (· ⊆ S5)).card ≤ 5
  · exact ⟨x, y, hxy, hnxy, S5, hS5card, hS5sub, he5⟩
  · have hm := mantel_subset C h3 S5
    rw [hS5card] at hm
    have he6 : ((C.cliqueFinset 2).filter (· ⊆ S5)).card = 6 := by omega
    have hx_not : x ∉ S5 := fun hx => ((Cᶜ.mem_neighborFinset x x).mp (Finset.mem_inter.mp (hS5sub hx)).1).1 rfl
    have hy_not : y ∉ S5 := fun hy => ((Cᶜ.mem_neighborFinset y y).mp (Finset.mem_inter.mp (hS5sub hy)).2).1 rfl
    have hdeg_le3 : ∀ u ∈ S5, (S5 ∩ C.neighborFinset u).card ≤ 3 := by
      intro u hu
      by_contra! hge4
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hge4
      let I6 := insert x (insert y U)
      have hxU : x ∉ U := fun h => hx_not (Finset.mem_inter.mp (hUsub h)).1
      have hyU : y ∉ U := fun h => hy_not (Finset.mem_inter.mp (hUsub h)).1
      have hIcard : I6.card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxU]), Finset.card_insert_of_notMem hyU, hUcard]
      have hIind : Cᶜ.IsClique (I6 : Set (Fin 13)) := by
        intro a ha b hb hab
        refine ⟨hab, fun hadj => ?_⟩
        simp only [I6, Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with hax | hay | haU
        · rcases hb with hbx | hby | hbU
          · exact hab (hax.trans hbx.symm)
          · exact hnxy (hax ▸ hby ▸ hadj)
          · exact ((Cᶜ.mem_neighborFinset x b).mp (Finset.mem_inter.mp (hS5sub (Finset.mem_inter.mp (hUsub hbU)).1)).1).2 (hax ▸ hadj)
        · rcases hb with hbx | hby | hbU
          · exact hnxy (hay ▸ hbx ▸ hadj.symm)
          · exact hab (hay.trans hby.symm)
          · exact ((Cᶜ.mem_neighborFinset y b).mp (Finset.mem_inter.mp (hS5sub (Finset.mem_inter.mp (hUsub hbU)).1)).2).2 (hay ▸ hadj)
        · rcases hb with hbx | hby | hbU
          · exact ((Cᶜ.mem_neighborFinset x a).mp (Finset.mem_inter.mp (hS5sub (Finset.mem_inter.mp (hUsub haU)).1)).1).2 (hbx ▸ hadj.symm)
          · exact ((Cᶜ.mem_neighborFinset y a).mp (Finset.mem_inter.mp (hS5sub (Finset.mem_inter.mp (hUsub haU)).1)).2).2 (hby ▸ hadj.symm)
          · exact h3 {u, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
              ⟨(C.mem_neighborFinset u a).mp (Finset.mem_inter.mp (hUsub haU)).2,
               (C.mem_neighborFinset u b).mp (Finset.mem_inter.mp (hUsub hbU)).2, hadj⟩)
      exact hno6 I6 hIcard hIind
    have hsum12 := sum_deg_inside_eq_twice_edges C S5
    rw [he6] at hsum12
    have hex_p1 : ∃ p1 ∈ S5, (S5 ∩ C.neighborFinset p1).card = 3 := by
      by_contra! hall
      have hle2 : ∀ u ∈ S5, (S5 ∩ C.neighborFinset u).card ≤ 2 := fun u hu => by
        have := hdeg_le3 u hu; have := hall u hu; omega
      have hle := Finset.sum_le_sum hle2
      rw [Finset.sum_const, hS5card, smul_eq_mul] at hle
      omega
    obtain ⟨p1, hp1, hp1_deg⟩ := hex_p1
    let Q := S5 ∩ C.neighborFinset p1
    let P := S5 \ Q
    have hQsub : Q ⊆ S5 := Finset.inter_subset_left
    have hPsub : P ⊆ S5 := Finset.sdiff_subset
    have hQcard : Q.card = 3 := hp1_deg
    have hPcard : P.card = 2 := by rw [Finset.card_sdiff_of_subset hQsub, hS5card, hQcard]
    have hp1P : p1 ∈ P := Finset.mem_sdiff.mpr ⟨hp1, fun h => C.loopless.irrefl p1 ((C.mem_neighborFinset p1 p1).mp (Finset.mem_inter.mp h).2)⟩
    have hP_er : (P.erase p1).card = 1 := by rw [Finset.card_erase_of_mem hp1P, hPcard]
    obtain ⟨p2, hp2_eq⟩ := Finset.card_eq_one.mp hP_er
    have hp2P : p2 ∈ P := Finset.mem_of_mem_erase (by rw [hp2_eq]; simp)
    have hp21 : p2 ≠ p1 := (Finset.mem_erase.mp (by rw [hp2_eq]; simp)).1
    have hP_eq : P = {p1, p2} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases h : z = p1
        · exact Or.inl h
        · have : z ∈ P.erase p1 := Finset.mem_erase.mpr ⟨h, hz⟩
          rw [hp2_eq, Finset.mem_singleton] at this; exact Or.inr this
      · rintro (rfl | rfl); exact hp1P; exact hp2P
    have hnp12 : ¬C.Adj p1 p2 := fun h =>
      (Finset.mem_sdiff.mp hp2P).2 (Finset.mem_inter.mpr ⟨hPsub hp2P, (C.mem_neighborFinset p1 p2).mpr h⟩)
    have hQind : ∀ q1 ∈ Q, ∀ q2 ∈ Q, ¬C.Adj q1 q2 := fun q1 hq1 q2 hq2 h =>
      h3 {p1, q1, q2} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(C.mem_neighborFinset p1 q1).mp (Finset.mem_inter.mp hq1).2,
         (C.mem_neighborFinset p1 q2).mp (Finset.mem_inter.mp hq2).2, h⟩)
    have hp2_deg : (S5 ∩ C.neighborFinset p2).card = 3 := by
      have hQ_le2 : ∀ q ∈ Q, (S5 ∩ C.neighborFinset q).card ≤ 2 := by
        intro q hq
        have hsub : S5 ∩ C.neighborFinset q ⊆ P := by
          intro z hz
          obtain ⟨hzS, hzq⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_sdiff.mpr ⟨hzS, fun hzQ => hQind q hq z hzQ ((C.mem_neighborFinset q z).mp hzq)⟩
        exact (Finset.card_le_card hsub).trans (by rw [hPcard])
      have hdisPQ : Disjoint P Q := Finset.sdiff_disjoint
      have hunPQ : P ∪ Q = S5 := Finset.sdiff_union_of_subset hQsub
      have hsplit : ∑ u ∈ S5, (S5 ∩ C.neighborFinset u).card =
          ∑ u ∈ P, (S5 ∩ C.neighborFinset u).card + ∑ u ∈ Q, (S5 ∩ C.neighborFinset u).card := by
        rw [← Finset.sum_union hdisPQ, hunPQ]
      rw [hP_eq, Finset.sum_pair hp21.symm, hp1_deg] at hsplit
      have hQsum : ∑ q ∈ Q, (S5 ∩ C.neighborFinset q).card ≤ 6 := by
        calc ∑ q ∈ Q, (S5 ∩ C.neighborFinset q).card
            ≤ ∑ _q ∈ Q, 2 := Finset.sum_le_sum hQ_le2
          _ = 6 := by rw [Finset.sum_const, hQcard]; rfl
      have hle3 := hdeg_le3 p2 (hPsub hp2P)
      omega
    have hPQ_all : ∀ p ∈ P, ∀ q ∈ Q, C.Adj p q := by
      intro p hp q hq
      rw [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hpp1 | hpp2
      · rw [hpp1]; exact (C.mem_neighborFinset p1 q).mp (Finset.mem_inter.mp hq).2
      · rw [hpp2]
        have hsub : S5 ∩ C.neighborFinset p2 ⊆ Q := by
          intro z hz
          obtain ⟨hzS, hzp2⟩ := Finset.mem_inter.mp hz
          by_contra hznotQ
          have hzP : z ∈ P := Finset.mem_sdiff.mpr ⟨hzS, hznotQ⟩
          rw [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hzP
          rcases hzP with hzp1 | hzp2'
          · exact hnp12 ((C.mem_neighborFinset p2 p1).mp (hzp1 ▸ hzp2)).symm
          · exact C.loopless.irrefl p2 ((C.mem_neighborFinset p2 p2).mp (hzp2' ▸ hzp2))
        have heq : S5 ∩ C.neighborFinset p2 = Q :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hQcard, hp2_deg])
        exact (C.mem_neighborFinset p2 q).mp (Finset.mem_inter.mp (heq ▸ hq)).2
    let R := Finset.univ \ insert x (insert y S5)
    have hRcard : R.card = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [hxy, hx_not]), Finset.card_insert_of_notMem hy_not, hS5card]
    let R_P := R.filter fun r => ∃ p ∈ P, C.Adj r p
    let R_notP := R.filter fun r => ¬∃ p ∈ P, C.Adj r p
    have hRsplit : R_P.card + R_notP.card = 6 := by
      rw [← hRcard]; exact card_filter_add_not R _
    by_cases hP2 : 2 ≤ R_P.card
    · obtain ⟨R2, hR2sub, hR2card⟩ := Finset.exists_subset_card_eq hP2
      obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
      have hQ2 : (Q.erase q1).card = 2 := by rw [Finset.card_erase_of_mem hq1, hQcard]
      obtain ⟨q2, q3, hq23, hQ2_eq⟩ := Finset.card_eq_two.mp hQ2
      have hq2 : q2 ∈ Q := Finset.mem_of_mem_erase (by rw [hQ2_eq]; simp)
      have hq3 : q3 ∈ Q := Finset.mem_of_mem_erase (by rw [hQ2_eq]; simp)
      have hq12 : q1 ≠ q2 := (Finset.mem_erase.mp (by rw [hQ2_eq]; simp)).1.symm
      have hq13 : q1 ≠ q3 := (Finset.mem_erase.mp (by rw [hQ2_eq]; simp)).1.symm
      have hnoQR : ∀ q ∈ Q, ∀ r ∈ R2, ¬C.Adj q r := fun q hq r hr hqr => by
        obtain ⟨p, hp, hrp⟩ := (Finset.mem_filter.mp (hR2sub hr)).2
        exact h3 {p, q, r} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hPQ_all p hp q hq, hrp.symm, hqr⟩)
      have hR2R : R2 ⊆ R := hR2sub.trans (Finset.filter_subset _ R)
      let T := insert x (insert y (insert q3 R2))
      have hxR : x ∉ R2 := fun h => (Finset.mem_sdiff.mp (hR2R h)).2 (by simp)
      have hyR : y ∉ R2 := fun h => (Finset.mem_sdiff.mp (hR2R h)).2 (by simp)
      have hq3R : q3 ∉ R2 := fun h => (Finset.mem_sdiff.mp (hR2R h)).2 (by simp [hQsub hq3])
      have hxq1 : q1 ≠ x := fun h => hx_not (h ▸ hQsub hq1)
      have hyq1 : q1 ≠ y := fun h => hy_not (h ▸ hQsub hq1)
      have hxq2 : q2 ≠ x := fun h => hx_not (h ▸ hQsub hq2)
      have hyq2 : q2 ≠ y := fun h => hy_not (h ▸ hQsub hq2)
      have hxq3 : x ≠ q3 := fun h => hx_not (h ▸ hQsub hq3)
      have hyq3 : y ≠ q3 := fun h => hy_not (h ▸ hQsub hq3)
      have hTcard : T.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxq3, hxR]),
          Finset.card_insert_of_notMem (by simp [hyq3, hyR]),
          Finset.card_insert_of_notMem hq3R, hR2card]
      have hTsub : T ⊆ Cᶜ.neighborFinset q1 ∩ Cᶜ.neighborFinset q2 := by
        intro z hz
        simp only [T, Finset.mem_insert] at hz
        refine Finset.mem_inter.mpr ⟨(Cᶜ.mem_neighborFinset q1 z).mpr ?_, (Cᶜ.mem_neighborFinset q2 z).mpr ?_⟩
        · rcases hz with hzx | hzy | hzq3 | hzR
          · rw [hzx]
            exact ⟨hxq1, fun h => ((Cᶜ.mem_neighborFinset x q1).mp (Finset.mem_inter.mp (hS5sub (hQsub hq1))).1).2 h.symm⟩
          · rw [hzy]
            exact ⟨hyq1, fun h => ((Cᶜ.mem_neighborFinset y q1).mp (Finset.mem_inter.mp (hS5sub (hQsub hq1))).2).2 h.symm⟩
          · rw [hzq3]; exact ⟨hq13, hQind q1 hq1 q3 hq3⟩
          · exact ⟨fun h => (Finset.mem_sdiff.mp (hR2R hzR)).2 (by simp [h ▸ hQsub hq1]), hnoQR q1 hq1 z hzR⟩
        · rcases hz with hzx | hzy | hzq3 | hzR
          · rw [hzx]
            exact ⟨hxq2, fun h => ((Cᶜ.mem_neighborFinset x q2).mp (Finset.mem_inter.mp (hS5sub (hQsub hq2))).1).2 h.symm⟩
          · rw [hzy]
            exact ⟨hyq2, fun h => ((Cᶜ.mem_neighborFinset y q2).mp (Finset.mem_inter.mp (hS5sub (hQsub hq2))).2).2 h.symm⟩
          · rw [hzq3]; exact ⟨hq23, hQind q2 hq2 q3 hq3⟩
          · exact ⟨fun h => (Finset.mem_sdiff.mp (hR2R hzR)).2 (by simp [h ▸ hQsub hq2]), hnoQR q2 hq2 z hzR⟩
      have hTe4 : ((C.cliqueFinset 2).filter (· ⊆ T)).card ≤ 4 := by
        have hsub_er : (C.cliqueFinset 2).filter (· ⊆ T) ⊆ (C.cliqueFinset 2).filter (· ⊆ T.erase q3) := by
          intro e he
          obtain ⟨he', hsub⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨he', fun z hz => Finset.mem_erase.mpr ⟨?_, hsub hz⟩⟩
          intro hzq3
          have hc := C.mem_cliqueFinset_iff.mp he'
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc.card_eq
          have hadj : C.Adj u v := hc.isClique (by simp) (by simp) huv
          have hnoq3 : ∀ w ∈ T, ¬C.Adj q3 w := fun w hw h => by
            simp only [T, Finset.mem_insert] at hw
            rcases hw with hwx | hwy | hwq3 | hwR
            · exact ((Cᶜ.mem_neighborFinset x q3).mp (Finset.mem_inter.mp (hS5sub (hQsub hq3))).1).2 (hwx ▸ h).symm
            · exact ((Cᶜ.mem_neighborFinset y q3).mp (Finset.mem_inter.mp (hS5sub (hQsub hq3))).2).2 (hwy ▸ h).symm
            · exact C.loopless.irrefl q3 (hwq3 ▸ h)
            · exact hnoQR q3 hq3 w hwR h
          rcases Finset.mem_insert.mp hz with hzu | hzv
          · exact hnoq3 v (hsub (by simp)) (by rw [← hzq3, hzu]; exact hadj)
          · exact hnoq3 u (hsub (by simp)) (by rw [← hzq3, Finset.mem_singleton.mp hzv]; exact hadj.symm)
        have hm := mantel_subset C h3 (T.erase q3)
        have hcard4 : (T.erase q3).card = 4 := by
          rw [Finset.card_erase_of_mem (by simp [T]), hTcard]
        rw [hcard4] at hm
        have hle := Finset.card_le_card hsub_er
        omega
      exact ⟨q1, q2, hq12, hQind q1 hq1 q2 hq2, T, hTcard, hTsub, by omega⟩
    · have hnotP4 : 4 ≤ R_notP.card := by omega
      obtain ⟨R4, hR4sub, hR4card⟩ := Finset.exists_subset_card_eq hnotP4
      have hR4R : R4 ⊆ R := hR4sub.trans (Finset.filter_subset _ R)
      let S6 := insert x (insert y R4)
      have hxR : x ∉ R4 := fun h => (Finset.mem_sdiff.mp (hR4R h)).2 (by simp)
      have hyR : y ∉ R4 := fun h => (Finset.mem_sdiff.mp (hR4R h)).2 (by simp)
      have hxp1 : p1 ≠ x := fun h => hx_not (h ▸ hPsub hp1P)
      have hyp1 : p1 ≠ y := fun h => hy_not (h ▸ hPsub hp1P)
      have hxp2 : p2 ≠ x := fun h => hx_not (h ▸ hPsub hp2P)
      have hyp2 : p2 ≠ y := fun h => hy_not (h ▸ hPsub hp2P)
      have hS6card : S6.card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxR]), Finset.card_insert_of_notMem hyR, hR4card]
      have hS6sub : S6 ⊆ Cᶜ.neighborFinset p1 ∩ Cᶜ.neighborFinset p2 := by
        intro z hz
        simp only [S6, Finset.mem_insert] at hz
        refine Finset.mem_inter.mpr ⟨(Cᶜ.mem_neighborFinset p1 z).mpr ?_, (Cᶜ.mem_neighborFinset p2 z).mpr ?_⟩
        · rcases hz with hzx | hzy | hzR
          · rw [hzx]
            exact ⟨hxp1, fun h => ((Cᶜ.mem_neighborFinset x p1).mp (Finset.mem_inter.mp (hS5sub (hPsub hp1P))).1).2 h.symm⟩
          · rw [hzy]
            exact ⟨hyp1, fun h => ((Cᶜ.mem_neighborFinset y p1).mp (Finset.mem_inter.mp (hS5sub (hPsub hp1P))).2).2 h.symm⟩
          · exact ⟨fun h => (Finset.mem_sdiff.mp (hR4R hzR)).2 (by simp [h ▸ hPsub hp1P]),
              fun h => (Finset.mem_filter.mp (hR4sub hzR)).2 ⟨p1, hp1P, h.symm⟩⟩
        · rcases hz with hzx | hzy | hzR
          · rw [hzx]
            exact ⟨hxp2, fun h => ((Cᶜ.mem_neighborFinset x p2).mp (Finset.mem_inter.mp (hS5sub (hPsub hp2P))).1).2 h.symm⟩
          · rw [hzy]
            exact ⟨hyp2, fun h => ((Cᶜ.mem_neighborFinset y p2).mp (Finset.mem_inter.mp (hS5sub (hPsub hp2P))).2).2 h.symm⟩
          · exact ⟨fun h => (Finset.mem_sdiff.mp (hR4R hzR)).2 (by simp [h ▸ hPsub hp2P]),
              fun h => (Finset.mem_filter.mp (hR4sub hzR)).2 ⟨p2, hp2P, h.symm⟩⟩
      exact exists_good_of_six C h3 hno6 p1 p2 hp21.symm hnp12 S6 hS6card hS6sub

/-- Step 4A: The `e = 32` case of `exists_nonadj_five`. -/
lemma exists_nonadj_five_e32 (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (hno6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬Cᶜ.IsClique (I : Set (Fin 13)))
    (hdeg5 : ∀ v : Fin 13, C.degree v ≤ 5) (he32 : (C.cliqueFinset 2).card = 32) :
    ∃ x y : Fin 13, x ≠ y ∧ ¬C.Adj x y ∧ 5 ≤ (Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y).card := by
  have hnon_card : ∀ v : Fin 13, (Cᶜ.neighborFinset v).card + C.degree v = 12 := fun v => by
    rw [Cᶜ.card_neighborFinset_eq_degree, C.degree_compl, Fintype.card_fin]
    have := hdeg5 v; omega
  have hex4 : ∃ x : Fin 13, C.degree x ≤ 4 := by
    by_contra! hall5
    have h5 : ∀ v : Fin 13, C.degree v = 5 := fun v => by have := hdeg5 v; have := hall5 v; omega
    have hs := sum_degrees_eq C
    simp [h5, he32] at hs
  obtain ⟨x, hx4'⟩ := hex4
  have hx4 : C.degree x = 4 ∧ ∀ v : Fin 13, v ≠ x → C.degree v = 5 := by
    have hs := sum_degrees_eq C
    rw [he32, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hs
    have hrest : ∑ v ∈ Finset.univ.erase x, C.degree v ≤ 60 := by
      calc ∑ v ∈ Finset.univ.erase x, C.degree v
          ≤ ∑ _v ∈ Finset.univ.erase x, 5 := Finset.sum_le_sum fun v _ => hdeg5 v
        _ = 60 := by simp [Finset.card_erase_of_mem]
    refine ⟨by omega, fun v hvx => ?_⟩
    by_contra hne
    have hlt : C.degree v ≤ 4 := by have := hdeg5 v; omega
    have hrest2 : ∑ w ∈ Finset.univ.erase x, C.degree w ≤ 59 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvx, Finset.mem_univ v⟩)]
      have h1 : ∑ w ∈ (Finset.univ.erase x).erase v, C.degree w ≤ 55 := by
        calc ∑ w ∈ (Finset.univ.erase x).erase v, C.degree w
            ≤ ∑ _w ∈ (Finset.univ.erase x).erase v, 5 := Finset.sum_le_sum fun w _ => hdeg5 w
          _ = 55 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvx, Finset.mem_univ v⟩),
              Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]; rfl
      omega
    omega
  let S := Cᶜ.neighborFinset x
  have hScard : S.card = 8 := by
    have h := hnon_card x
    change S.card + C.degree x = 12 at h
    omega
  by_cases hle2 : ∃ y ∈ S, (S ∩ C.neighborFinset y).card ≤ 2
  · obtain ⟨y, hyS, hy2⟩ := hle2
    have hxy : x ≠ y := ((Cᶜ.mem_neighborFinset x y).mp hyS).1
    have hnxy : ¬C.Adj x y := ((Cᶜ.mem_neighborFinset x y).mp hyS).2
    have hge5 : 5 ≤ (S ∩ Cᶜ.neighborFinset y).card := by
      have hdis : Disjoint (S ∩ C.neighborFinset y) (S ∩ Cᶜ.neighborFinset y) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact ((Cᶜ.mem_neighborFinset y z).mp (Finset.mem_inter.mp h2).2).2
          ((C.mem_neighborFinset y z).mp (Finset.mem_inter.mp h1).2)
      have hun : (S ∩ C.neighborFinset y) ∪ (S ∩ Cᶜ.neighborFinset y) = S.erase y := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          SimpleGraph.compl_adj, Finset.mem_erase]
        constructor
        · rintro (⟨hzS, hyz⟩ | ⟨hzS, hne, _⟩)
          · exact ⟨hyz.ne.symm, hzS⟩
          · exact ⟨hne.symm, hzS⟩
        · rintro ⟨hzy, hzS⟩
          by_cases h : C.Adj y z
          · exact Or.inl ⟨hzS, h⟩
          · exact Or.inr ⟨hzS, hzy.symm, h⟩
      have hc := Finset.card_union_of_disjoint hdis
      rw [hun, Finset.card_erase_of_mem hyS, hScard] at hc
      omega
    exact ⟨x, y, hxy, hnxy, hge5⟩
  · push Not at hle2
    have hpart : ∀ z : Fin 13, z = x ∨ z ∈ C.neighborFinset x ∨ z ∈ S := fun z => by
      by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hadj : C.Adj x z
        · exact Or.inr (Or.inl ((C.mem_neighborFinset x z).mpr hadj))
        · exact Or.inr (Or.inr ((Cᶜ.mem_neighborFinset x z).mpr ⟨Ne.symm hzx, hadj⟩))
    have hNx_in_S : ∀ u ∈ C.neighborFinset x, (S ∩ C.neighborFinset u).card = 4 := by
      intro u hu
      have hux : u ≠ x := ((C.mem_neighborFinset x u).mp hu).ne.symm
      have hxu : C.Adj x u := (C.mem_neighborFinset x u).mp hu
      have hsub : (C.neighborFinset u).erase x ⊆ S := by
        intro z hz
        obtain ⟨hzx, huz⟩ := Finset.mem_erase.mp hz
        refine (Cᶜ.mem_neighborFinset x z).mpr ⟨Ne.symm hzx, fun hxz => ?_⟩
        exact h3 {x, u, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxu, hxz, (C.mem_neighborFinset u z).mp huz⟩)
      have heq : S ∩ C.neighborFinset u = (C.neighborFinset u).erase x := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hzS, hzu⟩
          exact ⟨((Cᶜ.mem_neighborFinset x z).mp hzS).1.symm, hzu⟩
        · rintro ⟨hzx, hzu⟩
          exact ⟨hsub (Finset.mem_erase.mpr ⟨hzx, hzu⟩), hzu⟩
      rw [heq, Finset.card_erase_of_mem ((C.mem_neighborFinset u x).mpr hxu.symm),
        C.card_neighborFinset_eq_degree, hx4.2 u hux]
    have hcross : ∑ y ∈ S, (C.neighborFinset x ∩ C.neighborFinset y).card = 16 := by
      have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (u : Fin 13) (y : Fin 13) => C.Adj u y) (s := C.neighborFinset x) (t := S)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
      have hl : ∀ u ∈ C.neighborFinset x, (S.filter fun y => C.Adj u y) = S ∩ C.neighborFinset u := fun u _ => by
        ext y; simp [SimpleGraph.mem_neighborFinset]
      have hr : ∀ y ∈ S, ((C.neighborFinset x).filter fun u => C.Adj u y) = C.neighborFinset x ∩ C.neighborFinset y := fun y _ => by
        ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [Finset.sum_congr rfl fun u hu => congrArg Finset.card (hl u hu),
          Finset.sum_congr rfl fun y hy => congrArg Finset.card (hr y hy)] at hb
      rw [← hb, Finset.sum_congr rfl hNx_in_S, Finset.sum_const, C.card_neighborFinset_eq_degree, hx4.1]
      rfl
    have hsplit_y : ∀ y ∈ S, (S ∩ C.neighborFinset y).card + (C.neighborFinset x ∩ C.neighborFinset y).card = 5 := by
      intro y hy
      have hyx : y ≠ x := ((Cᶜ.mem_neighborFinset x y).mp hy).1.symm
      have hdis : Disjoint (S ∩ C.neighborFinset y) (C.neighborFinset x ∩ C.neighborFinset y) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact ((Cᶜ.mem_neighborFinset x z).mp (Finset.mem_inter.mp h1).1).2
          ((C.mem_neighborFinset x z).mp (Finset.mem_inter.mp h2).1)
      have hun : (S ∩ C.neighborFinset y) ∪ (C.neighborFinset x ∩ C.neighborFinset y) = C.neighborFinset y := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hz
          rcases hpart z with hzx | hzx | hzS
          · exact (((Cᶜ.mem_neighborFinset x y).mp hy).2 (hzx ▸ ((C.mem_neighborFinset y z).mp hz).symm)).elim
          · exact Or.inr ⟨hzx, hz⟩
          · exact Or.inl ⟨hzS, hz⟩
      rw [← Finset.card_union_of_disjoint hdis, hun, C.card_neighborFinset_eq_degree, hx4.2 y hyx]
    have hreg3 : ∀ y ∈ S, (S ∩ C.neighborFinset y).card = 3 := by
      have hsum_all : ∑ y ∈ S, (S ∩ C.neighborFinset y).card = 24 := by
        have hs := Finset.sum_congr (s₁ := S) rfl hsplit_y
        rw [Finset.sum_add_distrib, Finset.sum_const, hScard, smul_eq_mul, hcross] at hs
        omega
      intro y hy
      by_contra hne
      have hge4 : 4 ≤ (S ∩ C.neighborFinset y).card := by have := hle2 y hy; omega
      rw [← Finset.add_sum_erase _ _ hy] at hsum_all
      have hrest : 21 ≤ ∑ z ∈ S.erase y, (S ∩ C.neighborFinset z).card := by
        calc 21 = ∑ _z ∈ S.erase y, 3 := by rw [Finset.sum_const, Finset.card_erase_of_mem hy, hScard]; rfl
          _ ≤ ∑ z ∈ S.erase y, (S ∩ C.neighborFinset z).card :=
            Finset.sum_le_sum fun z hz => hle2 z (Finset.mem_of_mem_erase hz)
      omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (show 0 < (C.neighborFinset x).card by rw [C.card_neighborFinset_eq_degree, hx4.1]; omega)
    let A := S ∩ C.neighborFinset u0
    let B := S \ A
    have hAsub : A ⊆ S := Finset.inter_subset_left
    have hBsub : B ⊆ S := Finset.sdiff_subset
    have hAcard : A.card = 4 := hNx_in_S u0 hu0
    have hBcard : B.card = 4 := by rw [Finset.card_sdiff_of_subset hAsub, hScard, hAcard]
    have hAind : ∀ a1 ∈ A, ∀ a2 ∈ A, ¬C.Adj a1 a2 := fun a1 h1 a2 h2 h =>
      h3 {u0, a1, a2} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(C.mem_neighborFinset u0 a1).mp (Finset.mem_inter.mp h1).2,
         (C.mem_neighborFinset u0 a2).mp (Finset.mem_inter.mp h2).2, h⟩)
    have hBind : ∀ b1 ∈ B, ∀ b2 ∈ B, ¬C.Adj b1 b2 := by
      have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (a : Fin 13) (b : Fin 13) => C.Adj a b) (s := A) (t := B)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
      have hl : ∀ a ∈ A, (B.filter fun b => C.Adj a b) = S ∩ C.neighborFinset a := fun a ha => by
        ext z; simp only [B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨⟨hzS, _⟩, h⟩ => ⟨hzS, h⟩, fun ⟨hzS, h⟩ => ⟨⟨hzS, fun hzA => hAind a ha z hzA h⟩, h⟩⟩
      rw [Finset.sum_congr rfl fun a ha => congrArg Finset.card (hl a ha),
          Finset.sum_congr rfl fun a ha => hreg3 a (hAsub ha),
          Finset.sum_const, hAcard, smul_eq_mul] at hb
      have hr_le : ∀ b ∈ B, (A.filter fun a => C.Adj a b).card ≤ 3 := fun b hb => by
        have hsub : A.filter (fun a => C.Adj a b) ⊆ S ∩ C.neighborFinset b := fun a ha =>
          Finset.mem_inter.mpr ⟨hAsub (Finset.mem_filter.mp ha).1,
            (C.mem_neighborFinset b a).mpr (Finset.mem_filter.mp ha).2.symm⟩
        exact (Finset.card_le_card hsub).trans (by rw [hreg3 b (hBsub hb)])
      have hr_eq : ∀ b ∈ B, (A.filter fun a => C.Adj a b).card = 3 := by
        intro b hbB
        by_contra hne
        have hlt : (A.filter fun a => C.Adj a b).card ≤ 2 := by have := hr_le b hbB; omega
        rw [← Finset.add_sum_erase _ _ hbB] at hb
        have hrest : ∑ z ∈ B.erase b, (A.filter fun a => C.Adj a z).card ≤ 9 := by
          calc ∑ z ∈ B.erase b, (A.filter fun a => C.Adj a z).card
              ≤ ∑ _z ∈ B.erase b, 3 := Finset.sum_le_sum fun z hz => hr_le z (Finset.mem_of_mem_erase hz)
            _ = 9 := by rw [Finset.sum_const, Finset.card_erase_of_mem hbB, hBcard]; rfl
        omega
      intro b1 hb1 b2 hb2 h12
      have hsub : A.filter (fun a => C.Adj a b1) ⊆ S ∩ C.neighborFinset b1 := fun a ha =>
        Finset.mem_inter.mpr ⟨hAsub (Finset.mem_filter.mp ha).1,
          (C.mem_neighborFinset b1 a).mpr (Finset.mem_filter.mp ha).2.symm⟩
      have heq : A.filter (fun a => C.Adj a b1) = S ∩ C.neighborFinset b1 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hreg3 b1 (hBsub hb1), hr_eq b1 hb1])
      have hb2_in : b2 ∈ A.filter (fun a => C.Adj a b1) :=
        heq ▸ Finset.mem_inter.mpr ⟨hBsub hb2, (C.mem_neighborFinset b1 b2).mpr h12⟩
      exact (Finset.mem_sdiff.mp hb2).2 (Finset.mem_filter.mp hb2_in).1
    have honlyAB : ∀ T : Finset (Fin 13), T ⊆ S → T.card = 4 → (∀ t1 ∈ T, ∀ t2 ∈ T, ¬C.Adj t1 t2) →
        T = A ∨ T = B := by
      intro T hTsub hTcard hTind
      let TA := T ∩ A
      let TB := T ∩ B
      have hdis : Disjoint TA TB := Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)
      have hun : TA ∪ TB = T := by
        ext z; simp only [TA, TB, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          by_cases hzA : z ∈ A
          · exact Or.inl ⟨hz, hzA⟩
          · exact Or.inr ⟨hz, hTsub hz, hzA⟩
      have hsum4 : TA.card + TB.card = 4 := by rw [← Finset.card_union_of_disjoint hdis, hun, hTcard]
      have hTA_bound : ∀ a ∈ TA, 3 ≤ (B \ TB).card := by
        intro a ha
        have haS : a ∈ S := hTsub (Finset.mem_inter.mp ha).1
        have haA : a ∈ A := (Finset.mem_inter.mp ha).2
        have haT : a ∈ T := (Finset.mem_inter.mp ha).1
        have hsub : S ∩ C.neighborFinset a ⊆ B \ TB := by
          intro z hz
          obtain ⟨hzS, haz⟩ := Finset.mem_inter.mp hz
          have hzB : z ∈ B := Finset.mem_sdiff.mpr ⟨hzS, fun hzA => hAind a haA z hzA ((C.mem_neighborFinset a z).mp haz)⟩
          exact Finset.mem_sdiff.mpr ⟨hzB, fun hzTB => hTind a haT z (Finset.mem_inter.mp hzTB).1 ((C.mem_neighborFinset a z).mp haz)⟩
        exact (by rw [← hreg3 a haS]; exact Finset.card_le_card hsub)
      have hTB_bound : ∀ b ∈ TB, 3 ≤ (A \ TA).card := by
        intro b hb
        have hbS : b ∈ S := hTsub (Finset.mem_inter.mp hb).1
        have hbB : b ∈ B := (Finset.mem_inter.mp hb).2
        have hbT : b ∈ T := (Finset.mem_inter.mp hb).1
        have hsub : S ∩ C.neighborFinset b ⊆ A \ TA := by
          intro z hz
          obtain ⟨hzS, hbz⟩ := Finset.mem_inter.mp hz
          have hzA : z ∈ A := by
            by_contra hznotA
            exact hBind b hbB z (Finset.mem_sdiff.mpr ⟨hzS, hznotA⟩) ((C.mem_neighborFinset b z).mp hbz)
          exact Finset.mem_sdiff.mpr ⟨hzA, fun hzTA => hTind b hbT z (Finset.mem_inter.mp hzTA).1 ((C.mem_neighborFinset b z).mp hbz)⟩
        exact (by rw [← hreg3 b hbS]; exact Finset.card_le_card hsub)
      by_cases hTA0 : TA.card = 0
      · right
        exact Finset.eq_of_subset_of_card_le (by rw [← hun, Finset.card_eq_zero.mp hTA0, Finset.empty_union]; exact Finset.inter_subset_right)
          (by rw [hBcard, hTcard])
      · by_cases hTB0 : TB.card = 0
        · left
          exact Finset.eq_of_subset_of_card_le (by rw [← hun, Finset.card_eq_zero.mp hTB0, Finset.union_empty]; exact Finset.inter_subset_right)
            (by rw [hAcard, hTcard])
        · exfalso
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hTA0)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hTB0)
          have h1 := hTA_bound a ha
          have h2 := hTB_bound b hb
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hBcard] at h1
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hAcard] at h2
          change 3 ≤ 4 - TB.card at h1
          change 3 ≤ 4 - TA.card at h2
          omega
    let NA := (C.neighborFinset x).filter fun u => S ∩ C.neighborFinset u = A
    let NB := (C.neighborFinset x).filter fun u => S ∩ C.neighborFinset u = B
    have hdisN : Disjoint NA NB := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have hAB : A = B := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      exact (Finset.mem_sdiff.mp (hAB ▸ ha)).2 ha
    have hunN : NA ∪ NB = C.neighborFinset x := by
      ext u
      simp only [NA, NB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        have hTind : ∀ t1 ∈ S ∩ C.neighborFinset u, ∀ t2 ∈ S ∩ C.neighborFinset u, ¬C.Adj t1 t2 :=
          fun t1 h1 t2 h2 h => h3 {u, t1, t2} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨(C.mem_neighborFinset u t1).mp (Finset.mem_inter.mp h1).2,
             (C.mem_neighborFinset u t2).mp (Finset.mem_inter.mp h2).2, h⟩)
        rcases honlyAB _ Finset.inter_subset_left (hNx_in_S u hu) hTind with hA | hB
        · exact Or.inl ⟨hu, hA⟩
        · exact Or.inr ⟨hu, hB⟩
    have hNsum : NA.card + NB.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisN, hunN, C.card_neighborFinset_eq_degree, hx4.1]
    have hkill : ∀ (U Q : Finset (Fin 13)), 2 ≤ U.card → U ⊆ C.neighborFinset x →
        Q.card = 4 → Q ⊆ S → (∀ q1 ∈ Q, ∀ q2 ∈ Q, ¬C.Adj q1 q2) →
        (∀ u ∈ U, ∀ q ∈ Q, ¬C.Adj u q) → False := by
      intro U Q hU2 hUsub hQ4 hQsub hQind hnoUQ
      obtain ⟨U2, hU2sub, hU2card⟩ := Finset.exists_subset_card_eq hU2
      have hdisUQ : Disjoint U2 Q := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact ((Cᶜ.mem_neighborFinset x z).mp (hQsub h2)).2
          ((C.mem_neighborFinset x z).mp (hUsub (hU2sub h1)))
      have hI6card : (U2 ∪ Q).card = 6 := by rw [Finset.card_union_of_disjoint hdisUQ, hU2card, hQ4]
      have hI6ind : Cᶜ.IsClique ((U2 ∪ Q : Finset (Fin 13)) : Set (Fin 13)) := by
        intro a ha b hb hab
        refine ⟨hab, fun hadj => ?_⟩
        simp only [Finset.mem_coe, Finset.mem_union] at ha hb
        rcases ha with haU | haQ <;> rcases hb with hbU | hbQ
        · exact h3 {x, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨(C.mem_neighborFinset x a).mp (hUsub (hU2sub haU)),
             (C.mem_neighborFinset x b).mp (hUsub (hU2sub hbU)), hadj⟩)
        · exact hnoUQ a (hU2sub haU) b hbQ hadj
        · exact hnoUQ b (hU2sub hbU) a haQ hadj.symm
        · exact hQind a haQ b hbQ hadj
      exact hno6 (U2 ∪ Q) hI6card hI6ind
    exfalso
    by_cases hNA2 : 2 ≤ NA.card
    · refine hkill NA B hNA2 (Finset.filter_subset _ _) hBcard hBsub hBind fun u hu b hb hub => ?_
      have hbA : b ∈ A := (Finset.mem_filter.mp hu).2 ▸
        Finset.mem_inter.mpr ⟨hBsub hb, (C.mem_neighborFinset u b).mpr hub⟩
      exact (Finset.mem_sdiff.mp hb).2 hbA
    · have hNB2 : 2 ≤ NB.card := by omega
      refine hkill NB A hNB2 (Finset.filter_subset _ _) hAcard hAsub hAind fun u hu a ha hua => ?_
      have haB : a ∈ B := (Finset.mem_filter.mp hu).2 ▸
        Finset.mem_inter.mpr ⟨hAsub ha, (C.mem_neighborFinset u a).mpr hua⟩
      exact (Finset.mem_sdiff.mp haB).2 ha

lemma anti_edges_add_sum_deg (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (x : Fin 13) :
    ((C.cliqueFinset 2).filter (· ⊆ Cᶜ.neighborFinset x)).card +
      ∑ u ∈ C.neighborFinset x, C.degree u = (C.cliqueFinset 2).card := by
  let E_in := (C.cliqueFinset 2).filter (· ⊆ Cᶜ.neighborFinset x)
  let E_out := (C.cliqueFinset 2).filter (fun e => ¬e ⊆ Cᶜ.neighborFinset x)
  have htot := card_filter_add_not (C.cliqueFinset 2) (fun e => e ⊆ Cᶜ.neighborFinset x)
  change E_in.card + E_out.card = (C.cliqueFinset 2).card at htot
  have hEout : E_out.card = ∑ u ∈ C.neighborFinset x, C.degree u := by
    have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (u : Fin 13) (e : Finset (Fin 13)) => u ∈ e)
      (s := C.neighborFinset x) (t := C.cliqueFinset 2)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
    rw [Finset.sum_congr rfl fun u _ => card_edges_through_eq_degree C u] at hb
    rw [hb]
    have hr : ∀ e ∈ C.cliqueFinset 2,
        ((C.neighborFinset x).filter (· ∈ e)).card = if e ⊆ Cᶜ.neighborFinset x then 0 else 1 := by
      intro e he
      have hc := C.mem_cliqueFinset_iff.mp he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc.card_eq
      have hadj : C.Adj a b := hc.isClique (by simp) (by simp) hab
      have hnotboth : ¬(a ∈ C.neighborFinset x ∧ b ∈ C.neighborFinset x) := fun ⟨ha, hb⟩ =>
        h3 {x, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨(C.mem_neighborFinset x a).mp ha, (C.mem_neighborFinset x b).mp hb, hadj⟩)
      have hmem_iff : ¬({a, b} : Finset (Fin 13)) ⊆ Cᶜ.neighborFinset x ↔
          a ∈ C.neighborFinset x ∨ b ∈ C.neighborFinset x := by
        constructor
        · intro hnot
          by_contra! hneither
          apply hnot
          intro z hz
          rcases Finset.mem_insert.mp hz with hza | hzb
          · rw [hza]
            by_cases hax : a = x
            · exact (hneither.2 ((C.mem_neighborFinset x b).mpr (hax ▸ hadj))).elim
            · exact (Cᶜ.mem_neighborFinset x a).mpr ⟨Ne.symm hax, fun h => hneither.1 ((C.mem_neighborFinset x a).mpr h)⟩
          · rw [Finset.mem_singleton.mp hzb]
            by_cases hbx : b = x
            · exact (hneither.1 ((C.mem_neighborFinset x a).mpr (hbx ▸ hadj.symm))).elim
            · exact (Cᶜ.mem_neighborFinset x b).mpr ⟨Ne.symm hbx, fun h => hneither.2 ((C.mem_neighborFinset x b).mpr h)⟩
        · rintro (ha | hb) hsub
          · exact ((Cᶜ.mem_neighborFinset x a).mp (hsub (by simp))).2 ((C.mem_neighborFinset x a).mp ha)
          · exact ((Cᶜ.mem_neighborFinset x b).mp (hsub (by simp))).2 ((C.mem_neighborFinset x b).mp hb)
      split_ifs with hsub
      · have hneither : a ∉ C.neighborFinset x ∧ b ∉ C.neighborFinset x :=
          ⟨fun ha => hmem_iff.mpr (Or.inl ha) hsub, fun hb => hmem_iff.mpr (Or.inr hb) hsub⟩
        have heq : (C.neighborFinset x).filter (· ∈ ({a, b} : Finset (Fin 13))) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hz, rfl | rfl⟩; exact hneither.1 hz; exact hneither.2 hz
        rw [heq, Finset.card_empty]
      · rcases hmem_iff.mp hsub with ha | hb
        · have hb' : b ∉ C.neighborFinset x := fun hb => hnotboth ⟨ha, hb⟩
          have heq : (C.neighborFinset x).filter (· ∈ ({a, b} : Finset (Fin 13))) = {a} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hb' hz).elim
            · rintro rfl; exact ⟨ha, Or.inl rfl⟩
          rw [heq, Finset.card_singleton]
        · have ha' : a ∉ C.neighborFinset x := fun ha => hnotboth ⟨ha, hb⟩
          have heq : (C.neighborFinset x).filter (· ∈ ({a, b} : Finset (Fin 13))) = {b} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz, rfl | rfl⟩; exact (ha' hz).elim; rfl
            · rintro rfl; exact ⟨hb, Or.inr rfl⟩
          rw [heq, Finset.card_singleton]
    rw [Finset.sum_congr rfl hr, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, smul_eq_mul, mul_one]
  change E_in.card + ∑ u ∈ C.neighborFinset x, C.degree u = (C.cliqueFinset 2).card
  omega

/-- Step 4B: The `e ≤ 31` case of `exists_nonadj_five` via ordered non-adjacent triple counting. -/
lemma exists_nonadj_five_le31 (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (hdeg5 : ∀ v : Fin 13, C.degree v ≤ 5) (he31 : (C.cliqueFinset 2).card ≤ 31) :
    ∃ x y : Fin 13, x ≠ y ∧ ¬C.Adj x y ∧ 5 ≤ (Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y).card := by
  have hnon_card : ∀ v : Fin 13, (Cᶜ.neighborFinset v).card + C.degree v = 12 := fun v => by
    rw [Cᶜ.card_neighborFinset_eq_degree, C.degree_compl, Fintype.card_fin]
    have := hdeg5 v; omega
  have hanti_edges := anti_edges_add_sum_deg C h3
  have hsum_anti : (∑ x : Fin 13, ((C.cliqueFinset 2).filter (· ⊆ Cᶜ.neighborFinset x)).card) +
      ∑ x : Fin 13, C.degree x ^ 2 = 13 * (C.cliqueFinset 2).card := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun x _ => hanti_edges x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have hsq : ∑ x : Fin 13, ∑ u ∈ C.neighborFinset x, C.degree u = ∑ u : Fin 13, C.degree u ^ 2 := by
      have hb := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
        (fun (x : Fin 13) (u : Fin 13) => C.Adj x u) (s := Finset.univ) (t := Finset.univ)
        (f := fun _ u => C.degree u)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.sum_const, smul_eq_mul] at hb
      have hl : ∑ x : Fin 13, ∑ u ∈ Finset.univ.filter (fun u => C.Adj x u), C.degree u =
          ∑ x : Fin 13, ∑ u ∈ C.neighborFinset x, C.degree u := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      have hr : ∑ u : Fin 13, (Finset.univ.filter (fun x => C.Adj x u)).card * C.degree u =
          ∑ u : Fin 13, C.degree u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hfu : (Finset.univ.filter fun x => C.Adj x u) = C.neighborFinset u := by
          ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        rw [hfu, C.card_neighborFinset_eq_degree, sq]
      rw [← hl, hb, hr]
    rw [hsq] at hs
    exact hs
  have hpt_tri : ∀ x : Fin 13,
      (∑ y ∈ Cᶜ.neighborFinset x, (Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y).card) +
        2 * ((C.cliqueFinset 2).filter (· ⊆ Cᶜ.neighborFinset x)).card =
        (Cᶜ.neighborFinset x).card * ((Cᶜ.neighborFinset x).card - 1) := by
    intro x
    let S := Cᶜ.neighborFinset x
    rw [← sum_deg_inside_eq_twice_edges C S, ← Finset.sum_add_distrib]
    have hpt : ∀ y ∈ S, (S ∩ Cᶜ.neighborFinset y).card + (S ∩ C.neighborFinset y).card = S.card - 1 := by
      intro y hy
      have hdis : Disjoint (S ∩ Cᶜ.neighborFinset y) (S ∩ C.neighborFinset y) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact ((Cᶜ.mem_neighborFinset y z).mp (Finset.mem_inter.mp h1).2).2
          ((C.mem_neighborFinset y z).mp (Finset.mem_inter.mp h2).2)
      have hun : (S ∩ Cᶜ.neighborFinset y) ∪ (S ∩ C.neighborFinset y) = S.erase y := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          SimpleGraph.compl_adj, Finset.mem_erase]
        constructor
        · rintro (⟨hzS, hne, _⟩ | ⟨hzS, hyz⟩)
          · exact ⟨hne.symm, hzS⟩
          · exact ⟨hyz.ne.symm, hzS⟩
        · rintro ⟨hzy, hzS⟩
          by_cases h : C.Adj y z
          · exact Or.inr ⟨hzS, h⟩
          · exact Or.inl ⟨hzS, hzy.symm, h⟩
      rw [← Finset.card_union_of_disjoint hdis, hun, Finset.card_erase_of_mem hy]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  have hsum_tri : (∑ x : Fin 13, ∑ y ∈ Cᶜ.neighborFinset x, (Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y).card) +
      72 * (C.cliqueFinset 2).card = 1716 + 3 * ∑ x : Fin 13, C.degree x ^ 2 := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun x _ => hpt_tri x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hquad : ∀ x : Fin 13,
        (Cᶜ.neighborFinset x).card * ((Cᶜ.neighborFinset x).card - 1) + 23 * C.degree x =
          132 + C.degree x ^ 2 := by
      intro x
      have h1 := hnon_card x
      have h2 := hdeg5 x
      have hc : (Cᶜ.neighborFinset x).card = 12 - C.degree x := by omega
      rw [hc]
      interval_cases C.degree x <;> decide
    have hqsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun x _ => hquad x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_degrees_eq C] at hqsum
    omega
  have hconv : 18 * (C.cliqueFinset 2).card ≤ (∑ x : Fin 13, C.degree x ^ 2) + 260 := by
    have hpt : ∀ x : Fin 13, 9 * C.degree x ≤ C.degree x ^ 2 + 20 := fun x => by
      have h2 := hdeg5 x
      interval_cases C.degree x <;> decide
    have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sum_degrees_eq C] at hs
    omega
  have hsum_non : ∑ x : Fin 13, (Cᶜ.neighborFinset x).card = 156 - 2 * (C.cliqueFinset 2).card := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun x _ => hnon_card x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_degrees_eq C] at hs
    omega
  by_contra! hall4
  have hle4 : ∀ x : Fin 13, ∑ y ∈ Cᶜ.neighborFinset x, (Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y).card ≤
      4 * (Cᶜ.neighborFinset x).card := by
    intro x
    calc ∑ y ∈ Cᶜ.neighborFinset x, (Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y).card
        ≤ ∑ _y ∈ Cᶜ.neighborFinset x, 4 := Finset.sum_le_sum fun y hy => by
          have h1 := (Cᶜ.mem_neighborFinset x y).mp hy
          have := hall4 x y h1.1 h1.2
          omega
      _ = 4 * (Cᶜ.neighborFinset x).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have htot4 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hle4 x
  rw [← Finset.mul_sum, hsum_non] at htot4
  omega

lemma exists_nonadj_five (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj] (h3 : C.CliqueFree 3)
    (hno6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬Cᶜ.IsClique (I : Set (Fin 13))) :
    ∃ x y : Fin 13, x ≠ y ∧ ¬C.Adj x y ∧ 5 ≤ (Cᶜ.neighborFinset x ∩ Cᶜ.neighborFinset y).card := by
  have hdeg5 : ∀ v : Fin 13, C.degree v ≤ 5 := by
    intro v
    by_contra! hge6
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq
      (show 6 ≤ (C.neighborFinset v).card by rw [C.card_neighborFinset_eq_degree]; omega)
    have hIind : Cᶜ.IsClique (I : Set (Fin 13)) := by
      intro a ha b hb hab
      refine ⟨hab, fun hadj => ?_⟩
      exact h3 {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(C.mem_neighborFinset v a).mp (hIsub ha), (C.mem_neighborFinset v b).mp (hIsub hb), hadj⟩)
    exact hno6 I hIcard hIind
  have he_le32 : (C.cliqueFinset 2).card ≤ 32 := by
    have hs := sum_degrees_eq C
    have hle : ∑ v : Fin 13, C.degree v ≤ 65 := by
      calc ∑ v : Fin 13, C.degree v
          ≤ ∑ _v : Fin 13, 5 := Finset.sum_le_sum fun v _ => hdeg5 v
        _ = 65 := by simp
    omega
  by_cases he32 : (C.cliqueFinset 2).card = 32
  · exact exists_nonadj_five_e32 C h3 hno6 hdeg5 he32
  · exact exists_nonadj_five_le31 C h3 hdeg5 (by omega)

theorem main_H2 (C : SimpleGraph (Fin 13)) (h3 : C.CliqueFree 3) : G7 ⊑ Cᶜ := by
  classical
  by_cases h6 : ∃ I : Finset (Fin 13), I.card = 6 ∧ Cᶜ.IsClique (I : Set (Fin 13))
  · obtain ⟨I, hIc, hIi⟩ := h6
    exact embed_of_indep6 C h3 I hIc hIi
  · push Not at h6
    obtain ⟨x, y, hxy, hnxy, h5⟩ := exists_nonadj_five C h3 h6
    obtain ⟨S5, hS5sub, hS5card⟩ := Finset.exists_subset_card_eq h5
    obtain ⟨x', y', hx'y', hnx'y', T, hTcard, hTsub, hTe⟩ :=
      exists_good_of_five C h3 h6 x y hxy hnxy S5 hS5card hS5sub
    exact embed_of_good_five C h3 h6 x' y' hx'y' hnx'y' T hTcard hTsub hTe

end Erdos1182H2

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H2 := by
  intro C h3
  exact Erdos1182H2.main_H2 C h3
