import FormalConjectures.ErdosProblems.«619»
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse

open Finset SimpleGraph
open scoped BigOperators

namespace OMA619

variable {V : Type*} [Fintype V]

private lemma edges_with_tree_roots (R : SimpleGraph V) (X : Finset V)
    (hX : ∀ C : R.ConnectedComponent, C.toSimpleGraph.IsTree → ∃ x ∈ X, x ∈ C) :
    Fintype.card V ≤ R.edgeSet.ncard + X.card := by
  classical
  let : Fintype R.ConnectedComponent := Fintype.ofFinite _
  let (C : R.ConnectedComponent) : Fintype C := Fintype.ofFinite _
  let (C : R.ConnectedComponent) : Fintype C.toSimpleGraph.edgeSet := Fintype.ofFinite _
  let : Fintype R.edgeSet := Fintype.ofFinite _
  let T : Finset R.ConnectedComponent := univ.filter (·.toSimpleGraph.IsTree)
  have hC (C : R.ConnectedComponent) :
      Fintype.card C ≤ Fintype.card C.toSimpleGraph.edgeSet + if C.toSimpleGraph.IsTree then 1 else 0 := by
    have hn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hn
    by_cases ht : C.toSimpleGraph.IsTree
    · simpa [ht] using hn
    · have hne : Fintype.card C.toSimpleGraph.edgeSet + 1 ≠ Fintype.card C := fun he =>
        ht (isTree_iff_connected_and_card.2 ⟨C.connected_toSimpleGraph, by simpa only [Nat.card_eq_fintype_card] using he⟩)
      simp only [ht, if_false, add_zero]; omega
  have hv : Fintype.card V = ∑ C : R.ConnectedComponent, Fintype.card C := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr ⟨fun v => ⟨R.connectedComponentMk v, ⟨v, rfl⟩⟩, fun x => x.2.1, fun _ => rfl,
      fun ⟨C, v, hv⟩ => by change R.connectedComponentMk v = C at hv; subst C; rfl⟩
  let ce : (Σ C : R.ConnectedComponent, C.toSimpleGraph.edgeSet) → R.edgeSet :=
    fun ⟨_, e, he⟩ => ⟨Sym2.map Subtype.val e, by induction e using Sym2.inductionOn; exact he⟩
  have hce : Function.Injective ce := by
    rintro ⟨C, e, he⟩ ⟨D, f, hf⟩ h
    have hm : Sym2.map Subtype.val e = Sym2.map Subtype.val f := congrArg Subtype.val h
    have hCD : C = D := by
      clear h he hf; revert hm
      induction e using Sym2.inductionOn with | _ a b =>
      induction f using Sym2.inductionOn with | _ c d =>
      intro hm; rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hm
      rcases hm with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact a.2.symm.trans ((congrArg R.connectedComponentMk hm).trans c.2)
      · exact a.2.symm.trans ((congrArg R.connectedComponentMk hm).trans d.2)
    subst D; have := Sym2.map.injective Subtype.val_injective hm; subst f; rfl
  have he : (∑ C : R.ConnectedComponent, Fintype.card C.toSimpleGraph.edgeSet) ≤ R.edgeSet.ncard := by
    rw [← Fintype.card_sigma, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective ce hce
  choose root hrootX hrootC using fun C : T => hX C (mem_filter.1 C.2).2
  have ht : T.card ≤ X.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective (fun C : T => (⟨root C, hrootX C⟩ : X))
      fun C D h => by have h' : root C = root D := congrArg Subtype.val h; exact Subtype.ext ((hrootC C).symm.trans (h' ▸ hrootC D))
  have hs : (∑ C : R.ConnectedComponent, if C.toSimpleGraph.IsTree then (1 : ℕ) else 0) = T.card := by
    rw [← sum_filter]; simp [T]
  have hh := sum_le_sum (s := (univ : Finset R.ConnectedComponent)) fun C _ => hC C
  rw [← hv, sum_add_distrib, hs] at hh; omega

private lemma roots_exist (R : SimpleGraph V) :
    ∃ T : Finset V, (∀ C : R.ConnectedComponent, C.toSimpleGraph.IsTree → ∃ x ∈ T, x ∈ C) ∧
      (∀ x ∈ T, ∀ a b, R.Adj x a → R.Adj x b → a = b) ∧ Set.InjOn R.connectedComponentMk (T : Set V) := by
  classical
  let K := {C : R.ConnectedComponent // C.toSimpleGraph.IsTree}
  let : Fintype K := Fintype.ofFinite _
  have hleaf (C : K) : ∃ x ∈ C.1, ∀ a b, R.Adj x a → R.Adj x b → a = b := by
    let : Fintype C.1 := Fintype.ofFinite _
    let : DecidableRel C.1.toSimpleGraph.Adj := Classical.decRel _
    by_cases hn : Nontrivial C.1
    · obtain ⟨x, hx⟩ := C.2.exists_vert_degree_one_of_nontrivial
      obtain ⟨_, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.1 hx
      exact ⟨x.1, x.2, fun a b ha hb => congrArg Subtype.val
        ((hw ⟨a, C.1.mem_supp_of_adj_mem_supp x.2 ha⟩ ha).trans (hw ⟨b, C.1.mem_supp_of_adj_mem_supp x.2 hb⟩ hb).symm)⟩
    · have hs := not_nontrivial_iff_subsingleton.1 hn
      obtain ⟨x⟩ := C.1.connected_toSimpleGraph.nonempty
      exact ⟨x.1, x.2, fun a b ha hb => congrArg Subtype.val
        (hs.elim ⟨a, C.1.mem_supp_of_adj_mem_supp x.2 ha⟩ ⟨b, C.1.mem_supp_of_adj_mem_supp x.2 hb⟩)⟩
  choose root hC hl using hleaf
  refine ⟨univ.image root, fun C ht => ⟨root ⟨C, ht⟩, mem_image_of_mem _ (mem_univ _), hC _⟩,
    fun x hx => let ⟨C, _, h⟩ := mem_image.1 hx; h ▸ hl C, fun x hx y hy he => ?_⟩
  obtain ⟨C, _, rfl⟩ := mem_image.1 hx; obtain ⟨D, _, rfl⟩ := mem_image.1 hy
  exact congrArg root (Subtype.ext ((hC C).symm.trans (he.trans (hC D))))

private def inside (R : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ x ∈ X ∧ y ∈ X
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def outside (R : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ ¬(x ∈ X ∧ y ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun he => h.2 ⟨he.2, he.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private noncomputable def closedOne (G : SimpleGraph V) (x : V) : Finset V := by
  classical exact univ.filter fun y => x = y ∨ G.Adj x y

private def pathOne {n : ℕ} (x : Fin n) : Finset (Fin n) :=
  {x, ⟨x.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩, if h : x.1 + 1 < n then ⟨x.1 + 1, h⟩ else x}

private lemma pathOne_card {n : ℕ} (x : Fin n) : (pathOne x).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)

private lemma mem_pathOne {n : ℕ} {x y : Fin n} (h : x = y ∨ (pathGraph n).Adj x y) : y ∈ pathOne x := by
  rcases h with rfl | h
  · simp [pathOne]
  rcases pathGraph_adj.1 h with h | h
  · have hlt : x.1 + 1 < n := h ▸ y.isLt
    simp [pathOne, hlt, show y = ⟨x.1 + 1, hlt⟩ from Fin.ext h.symm]
  · simp [pathOne, show y = ⟨x.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ from Fin.ext (by dsimp; omega)]

private lemma extension_edges {n : ℕ} (H : SimpleGraph (Fin n)) (hd : H.ediam ≤ 3) :
    n ≤ (H \ pathGraph n).edgeSet.ncard + 704 := by
  classical
  let R := H \ pathGraph n
  have hs ⦃x y : Fin n⦄ (hxy : H.Adj x y) : (pathGraph n).Adj x y ∨ R.Adj x y :=
    if hb : (pathGraph n).Adj x y then Or.inl hb else Or.inr ⟨hxy, hb⟩
  have mc {x y : Fin n} : y ∈ closedOne H x ↔ x = y ∨ H.Adj x y := by simp [closedOne]
  have mcs {x y : Fin n} (hy : y ∈ closedOne H x) : x ∈ closedOne H y :=
    mc.2 ((mc.1 hy).imp Eq.symm SimpleGraph.Adj.symm)
  obtain ⟨T, hroots, hleaf, hinj⟩ := roots_exist R
  let X := T.biUnion (closedOne H)
  let rN (x : Fin n) := T ∩ closedOne H x
  have hX (C : R.ConnectedComponent) (hc : C.toSimpleGraph.IsTree) : ∃ x ∈ X, x ∈ C :=
    let ⟨x, hxT, hxC⟩ := hroots C hc; ⟨x, mem_biUnion.2 ⟨x, hxT, mc.2 (Or.inl rfl)⟩, hxC⟩
  have hXout (C : (outside R X).ConnectedComponent) (ht : C.toSimpleGraph.IsTree) : ∃ x ∈ X, x ∈ C := by
    by_contra! hbad
    have hstep {v w : Fin n} (hv : v ∈ C) (he : R.Adj v w) : (outside R X).Adj v w := ⟨he, fun h => hbad v h.1 hv⟩
    have hreach {v w : Fin n} (p : R.Walk v w) : v ∈ C → w ∈ C := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hv => ih (C.mem_supp_of_adj_mem_supp hv (hstep hv h))
    obtain ⟨u, hu⟩ := C.nonempty_supp
    let D := R.connectedComponentMk u
    have hsub : D.supp ⊆ C.supp := fun v hv =>
      let ⟨p⟩ := D.reachable_of_mem_supp (show u ∈ D from rfl) hv; hreach p hu
    let f : D.toSimpleGraph →g C.toSimpleGraph := ⟨fun v => ⟨v.1, hsub v.2⟩, fun {a _} h => hstep (hsub a.2) h⟩
    obtain ⟨v, hvX, hvD⟩ := hX D ⟨D.connected_toSimpleGraph, ht.isAcyclic.comap f fun _ _ h => Subtype.ext (congrArg (fun x : ↥C.supp => x.1) h)⟩
    exact hbad v hvX (hsub hvD)
  have hcount := edges_with_tree_roots (outside R X) X hXout
  rw [Fintype.card_fin] at hcount
  have hsplit : R.edgeSet.ncard = (outside R X).edgeSet.ncard + (inside R X).edgeSet.ncard := by
    have he : (outside R X).edgeSet ∪ (inside R X).edgeSet = R.edgeSet := by
      ext e; induction e using Sym2.inductionOn with | _ x y =>
        simp only [Set.mem_union, mem_edgeSet]
        change (R.Adj x y ∧ ¬(x ∈ X ∧ y ∈ X)) ∨ (R.Adj x y ∧ x ∈ X ∧ y ∈ X) ↔ R.Adj x y; tauto
    have hdj : Disjoint (outside R X).edgeSet (inside R X).edgeSet := Set.disjoint_left.2 fun e => by
      induction e using Sym2.inductionOn with | _ x y => exact fun ho hi => ho.2 hi.2
    rw [← he, Set.ncard_union_eq hdj]
  have hdeg (x : Fin n) (hx : x ∈ T) : (closedOne H x).card ≤ 4 := by
    let A := univ.filter (R.Adj x)
    have hc : A.card ≤ 1 := card_le_one_iff.2 fun ha hb => hleaf x hx _ _ (mem_filter.1 ha).2 (mem_filter.1 hb).2
    have hsub : closedOne H x ⊆ pathOne x ∪ A := fun y hy => by
      rcases mc.1 hy with he | hadj
      · exact mem_union_left _ (mem_pathOne (Or.inl he))
      · rcases hs hadj with hb | hr
        · exact mem_union_left _ (mem_pathOne (Or.inr hb))
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hr⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); have := pathOne_card x; omega
  have hrN (x : Fin n) : (rN x).card ≤ 4 := by
    let A := T.filter (R.Adj x)
    have hc : A.card ≤ 1 := card_le_one_iff.2 fun ha hb =>
      hinj (mem_filter.1 ha).1 (mem_filter.1 hb).1
        (ConnectedComponent.sound ((mem_filter.1 ha).2.symm.reachable.trans (mem_filter.1 hb).2.reachable))
    have hsub : rN x ⊆ pathOne x ∪ A := fun y hy => by
      obtain ⟨hyT, hyH⟩ := mem_inter.1 hy
      rcases mc.1 hyH with he | hadj
      · exact mem_union_left _ (mem_pathOne (Or.inl he))
      · rcases hs hadj with hb | hr
        · exact mem_union_left _ (mem_pathOne (Or.inr hb))
        · exact mem_union_right _ (mem_filter.2 ⟨hyT, hr⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); have := pathOne_card x; omega
  have hXcard : X.card ≤ T.card * 4 := card_biUnion_le_card_mul _ _ _ hdeg
  have hpair : T.card * T.card ≤ 48 * T.card + 32 * (inside R X).edgeSet.ncard := by
    let easy := T.biUnion fun u => ({u} : Finset (Fin n)) ×ˢ ((closedOne H u).biUnion fun a => (pathOne a).biUnion rN)
    let A : Finset (Fin n × Fin n) := univ.filter fun ab => (inside R X).Adj ab.1 ab.2
    let hard := A.biUnion fun ab => rN ab.1 ×ˢ rN ab.2
    have heasy : easy.card ≤ T.card * 48 := card_biUnion_le_card_mul _ _ _ fun u hu => by
      simp only [card_product, card_singleton, one_mul]
      have h1 : ((closedOne H u).biUnion fun a => (pathOne a).biUnion rN).card ≤ (closedOne H u).card * 12 :=
        card_biUnion_le_card_mul _ _ _ fun a _ => by
          have := card_biUnion_le_card_mul (pathOne a) rN 4 fun b _ => hrN b
          have := pathOne_card a; omega
      have := hdeg u hu; omega
    have hA : A.card = 2 * (inside R X).edgeSet.ncard := by rw [Set.ncard_eq_toFinset_card']; exact (inside R X).two_mul_card_edgeFinset.symm
    have hhard : hard.card ≤ A.card * 16 := card_biUnion_le_card_mul _ _ _ fun ab _ => by
      rw [card_product]; exact Nat.mul_le_mul (hrN ab.1) (hrN ab.2)
    have hcov : T ×ˢ T ⊆ easy ∪ hard := by
      rintro ⟨u, v⟩ huv; obtain ⟨hu, hv⟩ := mem_product.1 huv
      have hvd := ediam_le_iff.1 hd u v
      obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top fun he => by rw [he] at hvd; exact not_le.2 (ENat.natCast_lt_top 3) hvd
      have hw3 : w.length ≤ 3 := by rw [← hw] at hvd; exact_mod_cast hvd
      have hpad : ∃ a b, a ∈ closedOne H u ∧ b ∈ closedOne H a ∧ v ∈ closedOne H b := by
        cases w with
        | nil => exact ⟨_, _, mc.2 (Or.inl rfl), mc.2 (Or.inl rfl), mc.2 (Or.inl rfl)⟩
        | cons h w => cases w with
          | nil => exact ⟨_, _, mc.2 (Or.inr h), mc.2 (Or.inl rfl), mc.2 (Or.inl rfl)⟩
          | cons ha w => cases w with
            | nil => exact ⟨_, _, mc.2 (Or.inr h), mc.2 (Or.inr ha), mc.2 (Or.inl rfl)⟩
            | cons hb w => cases w with
              | nil => exact ⟨_, _, mc.2 (Or.inr h), mc.2 (Or.inr ha), mc.2 (Or.inr hb)⟩
              | cons _ _ => simp only [Walk.length_cons] at hw3; omega
      obtain ⟨a, b, ha, hab, hb⟩ := hpad
      have hEz (hab' : b ∈ pathOne a) : (u, v) ∈ easy :=
        mem_biUnion.2 ⟨u, hu, mem_product.2 ⟨mem_singleton_self _, mem_biUnion.2 ⟨a, ha, mem_biUnion.2 ⟨b, hab', mem_inter.2 ⟨hv, hb⟩⟩⟩⟩⟩
      rcases mc.1 hab with he | h
      · exact mem_union_left _ (hEz (mem_pathOne (Or.inl he)))
      rcases hs h with hg | hr
      · exact mem_union_left _ (hEz (mem_pathOne (Or.inr hg)))
      · exact mem_union_right _ (mem_biUnion.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hr, mem_biUnion.2 ⟨u, hu, ha⟩,
          mem_biUnion.2 ⟨v, hv, mcs hb⟩⟩, mem_product.2 ⟨mem_inter.2 ⟨hu, mcs ha⟩, mem_inter.2 ⟨hv, hb⟩⟩⟩)
    have h := (card_le_card hcov).trans (card_union_le _ _); rw [card_product] at h; omega
  change n ≤ R.edgeSet.ncard + 704
  by_cases hT : T.card ≤ 176
  · omega
  · have := Nat.mul_le_mul_left T.card (show 176 ≤ T.card by omega); rw [Nat.mul_comm] at this; omega

end OMA619

theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.h_three_lower := by
  refine ⟨704, by norm_num, fun n hn => ?_⟩
  let P : SimpleGraph (Fin n) := ⟨fun x y => x.1 % 2 ≠ y.1 % 2, ⟨fun _ _ h => h.symm⟩, ⟨fun _ h => h rfl⟩⟩
  have hle : pathGraph n ≤ P := fun x y h => by change x.1 % 2 ≠ y.1 % 2; rcases pathGraph_adj.1 h with h | h <;> omega
  have htf : P.CliqueFree 3 := fun _ hT => by
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.1 hT
    change x.1 % 2 ≠ y.1 % 2 at hxy; change x.1 % 2 ≠ z.1 % 2 at hxz; change y.1 % 2 ≠ z.1 % 2 at hyz; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨Fin (k + 1), inferInstance, pathGraph (k + 1), Fintype.card_fin _, pathGraph_connected k, htf.anti hle, ?_⟩
  by_cases hsmall : k + 1 ≤ 704
  · have : ((k + 1 : ℕ) : ℝ) ≤ 704 := by exact_mod_cast hsmall
    linarith [Nat.cast_nonneg (α := ℝ) (Erdos619.minNewEdges 3 (pathGraph (k + 1)))]
  · have hdiam : P.ediam ≤ 3 := ediam_le_of_edist_le fun x y => by
      by_cases hxy : x.1 % 2 = y.1 % 2
      · obtain ⟨z, hxz⟩ : ∃ z : Fin (k + 1), x.1 % 2 ≠ z.1 % 2 :=
          if hx : x.1 % 2 = 0 then ⟨⟨1, by omega⟩, by change x.1 % 2 ≠ 1; omega⟩ else ⟨⟨0, by omega⟩, hx⟩
        have hzy : z.1 % 2 ≠ y.1 % 2 := fun he => hxz (hxy.trans he.symm)
        calc P.edist x y ≤ P.edist x z + P.edist z y := P.edist_triangle
          _ ≤ 3 := by rw [edist_eq_one_iff_adj.2 hxz, edist_eq_one_iff_adj.2 hzy]; decide
      · rw [edist_eq_one_iff_adj.2 hxy]; decide
    have hne : {m : ℕ | ∃ H : SimpleGraph (Fin (k + 1)), pathGraph (k + 1) ≤ H ∧ H.CliqueFree 3 ∧
        H.ediam ≤ 3 ∧ (H \ pathGraph (k + 1)).edgeSet.ncard = m}.Nonempty := ⟨_, P, hle, htf, hdiam, rfl⟩
    obtain ⟨H, _, _, hd, hEq⟩ := Nat.sInf_mem hne
    have h := OMA619.extension_edges H hd
    change (H \ pathGraph (k + 1)).edgeSet.ncard = Erdos619.minNewEdges 3 (pathGraph (k + 1)) at hEq
    rw [hEq] at h
    have : ((k + 1 : ℕ) : ℝ) ≤ (Erdos619.minNewEdges 3 (pathGraph (k + 1)) : ℝ) + 704 := by exact_mod_cast h
    linarith
