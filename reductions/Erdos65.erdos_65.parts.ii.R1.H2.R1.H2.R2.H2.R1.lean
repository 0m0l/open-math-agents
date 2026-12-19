import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @Qwert-ly
namespace OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2_H2_R1

open SimpleGraph Finset

theorem retain_density (n e d : ℕ) (hn : 2 ≤ n) (hd : 2 * d < n)
    (hde : d ≤ e) (he : (n - 1) ^ 2 + 4 < 4 * e) :
    (n - 2) ^ 2 + 4 < 4 * (e - d) := by
  by_cases h : 2 * d + 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega] at he
    rw [show k + 2 - 2 = k by omega]
    zify [hde] at *
    nlinarith
  · have hn' : n = 2 * d + 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [hn', show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega] at he
    rw [show (2 * (k + 1)) ^ 2 = 4 * ((k + 1) ^ 2) by ring] at he
    have he' : (k + 1) ^ 2 + 2 ≤ e := by omega
    rw [hn', show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega]
    zify [hde] at he' ⊢
    nlinarith

theorem induced_card {V : Type} [Fintype V] (x : V)
    [Fintype ↑({x}ᶜ : Set V)] :
    Fintype.card ↑({x}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  have h : Fintype.card ↑({x} : Set V) = 1 := by simp
  have hc := @Fintype.card_subtype_compl V _ (· ∈ ({x} : Set V)) _
    ‹Fintype ↑({x}ᶜ : Set V)›
  exact hc.trans (by rw [h])

theorem induced_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeSet.ncard = G.edgeSet.ncard - G.degree x := by
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card' G.edgeSet]
  exact (G.card_edgeFinset_induce_compl_singleton x).trans
    (G.card_edgeFinset_deleteIncidenceSet x)

theorem cycle_avoiding_vertex {V : Type} {G : SimpleGraph V} {a x : V}
    {w : G.Walk a a} (hw : w.IsCycle) (hx : x ∉ w.support) :
    w.length ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths := by
  let s : Set V := {x}ᶜ
  have hs : ∀ v ∈ w.support, v ∈ s := by
    intro v hv
    simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => hx (h ▸ hv)
  let z := w.induce s hs
  have hmap : z.map (SimpleGraph.Embedding.induce s).toHom = w := w.map_induce hs
  have hz : z.IsCycle := Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce s).toHom)
    (hmap.symm ▸ hw)
  have hl := (Walk.length_map (SimpleGraph.Embedding.induce s).toHom z).symm.trans
    (congrArg (fun t : G.Walk a a => t.length) hmap)
  exact ⟨_, z, hz, hl⟩

theorem cycle_of_induced {V : Type} {G : SimpleGraph V} {s : Set V} {j : ℕ}
    (hj : j ∈ (G.induce s).cycleLengths) : j ∈ G.cycleLengths := by
  obtain ⟨a, w, hw, hj⟩ := hj
  let f : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  exact ⟨f.toHom a, w.map f.toHom, hw.map f.injective, (Walk.length_map f.toHom w).trans hj⟩

/-- Count edges using the independent neighborhood of a maximum-degree vertex.
Non-bipartiteness supplies an edge outside that neighborhood. Each neighbor
of the maximum-degree vertex can see at most one endpoint of this edge. -/
theorem triangleFree_edge_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (hfree : G.CliqueFree 3) :
    4 * G.edgeSet.ncard ≤ (Fintype.card V - 1) ^ 2 + 4 := by
  classical
  have outside_edge (s : Set V) (hs : G.IsIndepSet s) :
      ∃ x y, x ∉ s ∧ y ∉ s ∧ G.Adj x y := by
    by_contra! h
    apply hnb
    refine isBipartite_iff_exists_isBipartiteWith.mpr
      ⟨s, sᶜ, ⟨disjoint_compl_right, ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ s
    · exact Or.inl ⟨hx, fun hy => hs hx hy hxy.ne hxy⟩
    · exact Or.inr ⟨hx, by by_contra hy; exact h x y hx hy hxy⟩
  obtain ⟨a, _, _⟩ := outside_edge ∅ (by simp [SimpleGraph.IsIndepSet])
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset v
  have hA (z : V) : z ∈ A ↔ G.Adj v z := G.mem_neighborFinset v z
  have hi := G.isIndepSet_neighborSet_of_triangleFree hfree v
  obtain ⟨x, y, hx, hy, hxy⟩ := outside_edge _ hi
  have hxA : x ∈ Aᶜ := by simpa [hA] using hx
  have hyA : y ∈ Aᶜ := by simpa [hA] using hy
  let S := (Aᶜ.erase x).erase y
  have hSy : y ∈ Aᶜ.erase x := mem_erase.mpr ⟨hxy.ne.symm, hyA⟩
  have hS (z : V) : z ∈ S ↔ z ≠ y ∧ z ≠ x ∧ z ∉ A := by simp [S]
  have remaining (z : V) (hz : z ∉ A) (hzS : z ∉ S) : z = y ∨ z = x := by
    by_cases h : z = y
    · exact Or.inl h
    · exact Or.inr (by simpa [hS, h, hz] using hzS)
  have hcard : S.card + A.card + 2 = Fintype.card V := by
    calc
      S.card + A.card + 2 = A.card + ((S.card + 1) + 1) := by omega
      _ = A.card + (Aᶜ).card := by
        rw [show S.card + 1 = (Aᶜ.erase x).card from Finset.card_erase_add_one hSy,
          Finset.card_erase_add_one hxA]
      _ = Fintype.card V := Finset.card_add_card_compl A
  have indep (z t : V) (hz : z ∈ A) (ht : t ∈ A) : ¬G.Adj z t :=
    fun h => hi ((hA z).mp hz) ((hA t).mp ht) h.ne h
  let f (z : V) := if G.Adj x z then s(x, z) else s(y, z)
  let I := S.biUnion (fun z => G.incidenceFinset z)
  have incident (z t : V) (hz : z ∈ S) (h : G.Adj z t) : s(z, t) ∈ I :=
    mem_biUnion.mpr ⟨z, hz, (G.mem_incidenceFinset z _).mpr ((G.mem_incidenceSet z t).mpr h)⟩
  have side (z t : V) (hz : z ∉ A) (hzS : z ∉ S) (ht : t ∈ A) (h : G.Adj z t) :
      s(z, t) ∈ A.image f := by
    refine mem_image.mpr ⟨t, ht, ?_⟩
    have hzt := remaining z hz hzS
    rcases hzt with rfl | rfl
    · have hnot : ¬ G.Adj x t := fun hxt =>
        G.isIndepSet_neighborSet_of_triangleFree hfree t hxt.symm h.symm hxy.ne hxy
      simp [f, hnot]
    · simp [f, h]
  have covered : G.edgeFinset ⊆ I ∪ (insert s(x, y) (A.image f)) := by
    intro e
    refine Sym2.inductionOn e ?_
    intro z t he
    have hzt : G.Adj z t := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
    by_cases hzS : z ∈ S
    · exact mem_union_left _ (incident z t hzS hzt)
    by_cases htS : t ∈ S
    · exact mem_union_left _ (by simpa only [Sym2.eq_swap] using incident t z htS hzt.symm)
    apply mem_union_right
    by_cases hz : z ∈ A
    · have ht : t ∉ A := fun ht => indep z t hz ht hzt
      exact mem_insert_of_mem (by simpa only [Sym2.eq_swap] using side t z ht htS hz hzt.symm)
    by_cases ht : t ∈ A
    · exact mem_insert_of_mem (side z t hz hzS ht hzt)
    have hz' := remaining z hz hzS
    have ht' := remaining t ht htS
    rcases hz' with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact (G.irrefl hzt).elim
    · rw [Sym2.eq_swap]
      exact mem_insert_self _ _
    · exact mem_insert_self _ _
    · exact (G.irrefl hzt).elim
  have hI : I.card ≤ S.card * A.card := by
    calc
      I.card ≤ ∑ z ∈ S, (G.incidenceFinset z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ S, A.card := by
        apply sum_le_sum
        intro z _
        rw [G.card_incidenceFinset_eq_degree]
        exact (G.degree_le_maxDegree z).trans_eq hv
      _ = S.card * A.card := by simp
  have he : G.edgeSet.ncard ≤ (S.card + 1) * A.card + 1 := by
    rw [Set.ncard_eq_toFinset_card']
    change G.edgeFinset.card ≤ _
    have hcover := card_le_card covered
    have hsum := card_union_le I (insert s(x, y) (A.image f))
    have hins := card_insert_le s(x, y) (A.image f)
    have himage : (A.image f).card ≤ A.card := card_image_le
    rw [Nat.add_mul, one_mul]
    omega
  have hn : Fintype.card V - 1 = S.card + 1 + A.card := by omega
  rw [hn]
  have hsquare := sq_nonneg ((S.card : ℤ) + 1 - A.card)
  zify at he ⊢
  nlinarith

theorem triangle_of_dense {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (he : (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) :
    3 ∈ G.cycleLengths := by
  classical
  by_contra h
  exact (not_le_of_gt he) (triangleFree_edge_bound G hnb (by
    intro s hs
    exact h (SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩)))

namespace E65Path

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def holes (A B : Finset V) :=
  (A ×ˢ B).filter fun p => ¬ G.Adj p.1 p.2

@[simp] lemma inHoles {A B : Finset V} {a b : V} :
    (a,b) ∈ holes G A B ↔ (a ∈ A ∧ b ∈ B) ∧ ¬ G.Adj a b := by
  simp [holes]

lemma holesSwap (A B : Finset V) : (holes G B A).card = (holes G A B).card := by
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨a,b⟩ h
    simp only [Prod.swap_prod_mk, inHoles] at *
    exact ⟨h.1.symm, fun e => h.2 e.symm⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨a,b⟩ h
    rw [inHoles] at h
    exact ⟨(b,a), (inHoles G).2 ⟨h.1.symm, fun e => h.2 e.symm⟩, rfl⟩

private def chain (A B S T : Finset V) (m : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = 2*m ∧
    ∀ z ∈ p.support, z ∈ A ∨ z ∈ B

private def ready (A B : Finset V) (a b : V) : Prop :=
  (∃ y ∈ B.erase b, G.Adj a y) ∧ (∃ z ∈ A.erase a, G.Adj b z)

lemma star {A B D : Finset V} {a : V} (ha : a ∈ A) (hs : D ⊆ B)
    (hn : ∀ y ∈ D, ¬ G.Adj a y) (hc : (holes G A B).card ≤ D.card) :
    ∀ z ∈ A, z ≠ a → ∀ y ∈ B, G.Adj z y := by
  have sub : ({a} ×ˢ D : Finset (V × V)) ⊆ holes G A B := by
    rintro ⟨z,y⟩ h
    simp only [mem_product, mem_singleton] at h
    obtain ⟨rfl, hy⟩ := h
    exact (inHoles G).2 ⟨⟨ha, hs hy⟩, hn y hy⟩
  have eq := eq_of_subset_of_card_le sub (by simpa using hc)
  intro z hz hza y hy
  by_contra h
  have hm := (inHoles G (A := A) (B := B)).2 ⟨⟨hz,hy⟩,h⟩
  rw [← eq] at hm
  exact hza (mem_singleton.mp (mem_product.mp hm).1)

lemma afterStar {A B S T : Finset V} {a b : V}
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (s : S ⊆ A) (t : T ⊆ B)
    (ha : a ∈ S) (hb : b ∈ T) (hs : 3 ≤ S.card + T.card)
    (hc : (holes G A B).card < B.card)
    (h : ¬ ∃ y ∈ B.erase b, G.Adj a y) :
    ∃ u ∈ S, ∃ v ∈ T, ready G A B u v := by
  push Not at h
  have all := star G (s ha) (erase_subset b B) h
    (by rw [card_erase_of_mem (t hb)]; omega)
  have right (u v : V) (hv : v ∈ T) : ∃ z ∈ A.erase u, G.Adj v z := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((A.erase u).erase a).card by
      simp only [card_erase_eq_ite]
      split_ifs <;> omega)
    obtain ⟨hne,hu⟩ := mem_erase.mp hz
    exact ⟨z,hu,(all z (mem_of_mem_erase hu) hne v (t hv)).symm⟩
  by_cases hS : 2 ≤ S.card
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (S.erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase b).card by
      rw [card_erase_of_mem (t hb)]; omega)
    exact ⟨u,hu,b,hb,⟨y,hy,all u (s hu) ne y (mem_of_mem_erase hy)⟩,right u b hb⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.erase b).card by
    rw [card_erase_of_mem hb]; omega)
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  have e : G.Adj a b := by
    by_contra bad
    have sub : ({a} ×ˢ B : Finset (V × V)) ⊆ holes G A B := by
      rintro ⟨z,y⟩ hy
      simp only [mem_product, mem_singleton] at hy
      obtain ⟨rfl,hy⟩ := hy
      exact (inHoles G).2 ⟨⟨s ha,hy⟩,by
        by_cases he : y = b
        · exact he.symm ▸ bad
        · exact h y (mem_erase.mpr ⟨he,hy⟩)⟩
    exact hc.not_ge (by simpa using card_le_card sub)
  exact ⟨a,ha,v,hv,⟨b,mem_erase.mpr ⟨ne.symm,t hb⟩,e⟩,right a v hv⟩

lemma chooseEnds {A B S T : Finset V}
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (s : S ⊆ A) (t : T ⊆ B)
    (sn : S.Nonempty) (tn : T.Nonempty)
    (ca : (holes G A B).card < A.card) (cb : (holes G A B).card < B.card)
    (hs : 3 ≤ S.card + T.card ∨ (holes G A B).card + 1 < min A.card B.card) :
    ∃ u ∈ S, ∃ v ∈ T, ready G A B u v := by
  obtain ⟨a,ha⟩ := sn
  obtain ⟨b,hb⟩ := tn
  have big (u v : V) (U W : Finset V) (hu : u ∈ U) (hv : v ∈ W)
      (h : ¬ ∃ y ∈ W.erase v, G.Adj u y) :
      W.card - 1 ≤ (holes G U W).card := by
    push Not at h
    have sub : ({u} ×ˢ W.erase v : Finset (V × V)) ⊆ holes G U W := by
      rintro ⟨z,y⟩ hy
      simp only [mem_product, mem_singleton] at hy
      obtain ⟨rfl,hy⟩ := hy
      exact (inHoles G).2 ⟨⟨hu,mem_of_mem_erase hy⟩,h y hy⟩
    have hcard : ({u} ×ˢ W.erase v : Finset (V × V)).card = W.card - 1 := by
      rw [card_product, card_singleton, one_mul, card_erase_of_mem hv]
    rw [← hcard]
    exact card_le_card sub
  by_cases l : ∃ y ∈ B.erase b, G.Adj a y
  · by_cases r : ∃ z ∈ A.erase a, G.Adj b z
    · exact ⟨a,ha,b,hb,l,r⟩
    have hh := big b a B A (t hb) (s ha) r
    rw [holesSwap G A B] at hh
    obtain ⟨v,hv,u,hu,h⟩ := afterStar G hB hA t s hb ha (by omega)
      (by rw [holesSwap G A B]; exact ca) r
    exact ⟨u,hu,v,hv,h.2,h.1⟩
  have := big a b A B (s ha) (t hb) l
  exact afterStar G hA hB s t ha hb (by omega) cb l

private def near (A : Finset V) (v : V) := A.filter (G.Adj v)

lemma budget {A B : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    let U := A.erase a
    let W := B.erase b
    (holes G U W).card + (U.card - (near G U b).card) +
      (W.card - (near G W a).card) + (if G.Adj a b then 0 else 1) ≤
        (holes G A B).card := by
  intro U W
  let L := U.filter fun z => ¬ G.Adj b z
  let R := W.filter fun z => ¬ G.Adj a z
  let D := holes G U W
  let E := L ×ˢ ({b} : Finset V)
  let F := ({a} : Finset V) ×ˢ R
  have hl : U.card - (near G U b).card = L.card := by
    have eq := card_filter_add_card_filter_not (s := U) (G.Adj b)
    unfold near
    unfold L
    omega
  have hr : W.card - (near G W a).card = R.card := by
    have eq := card_filter_add_card_filter_not (s := W) (G.Adj a)
    unfold near
    unfold R
    omega
  have de : Disjoint D E := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩
    simp only [D,E,W,inHoles,mem_product,mem_singleton,mem_erase]
    grind
  have df : Disjoint (D ∪ E) F := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩
    simp only [D,E,F,L,U,inHoles,mem_union,mem_product,mem_filter,mem_singleton,mem_erase]
    grind
  have sub : (D ∪ E) ∪ F ⊆ holes G A B := by
    rintro ⟨x,y⟩
    simp only [D,E,F,L,R,U,W,mem_union,inHoles,mem_product,mem_filter,mem_singleton,mem_erase]
    grind [SimpleGraph.Adj.symm]
  have eq : ((D ∪ E) ∪ F).card = D.card + L.card + R.card := by
    rw [card_union_of_disjoint df, card_union_of_disjoint de]
    simp [E,F]
  rw [hl,hr]
  split
  · have le := card_le_card sub
    rw [eq] at le
    exact le
  next h =>
    have hn : (a,b) ∉ (D ∪ E) ∪ F := by simp [D,E,F,L,R,U,W]
    have lt := card_lt_card (show (D ∪ E) ∪ F ⊂ holes G A B from
      ⟨sub,fun rev => hn (rev ((inHoles G).2 ⟨⟨ha,hb⟩,h⟩))⟩)
    rw [eq] at lt
    exact lt

lemma wrap {A B S T : Finset V} {a b : V} {m : ℕ}
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (sa : a ∈ S) (tb : b ∈ T)
    (h : chain G (A.erase a) (B.erase b)
      (near G (A.erase a) b) (near G (B.erase b) a) m) :
    chain G A B S T (m+1) := by
  obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := h
  have e := (mem_filter.mp hu).2
  have f := (mem_filter.mp hv).2
  have ab := disjoint_left.mp dis ha
  have ba := disjoint_left.mp dis.symm hb
  have na : a ∉ p.support := by
    intro h
    simpa [ab] using hs a h
  have nb : b ∉ p.support := by
    intro h
    simpa [ba] using hs b h
  let q := (p.cons e).reverse
  have nq : a ∉ q.support := by
    change a ∉ (Walk.cons e p).reverse.support
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
    rintro (rfl | h)
    · exact ab hb
    · exact na h
  refine ⟨a,sa,b,tb,q.cons f, (hp.cons nb).reverse.cons nq, ?_, ?_⟩
  · simp only [q,Walk.length_cons,Walk.length_reverse]
    omega
  intro z hz
  simp only [q,Walk.support_cons,Walk.support_reverse,List.mem_cons,List.mem_reverse] at hz
  rcases hz with rfl | rfl | hz
  · exact .inl ha
  · exact .inr hb
  exact (hs z hz).imp mem_of_mem_erase mem_of_mem_erase

lemma onePair {A B S T : Finset V} (s : S ⊆ A) (t : T ⊆ B)
    (sn : S.Nonempty) (tn : T.Nonempty)
    (hc : (holes G A B).card < S.card*T.card) : chain G A B S T 1 := by
  have ex : ∃ a ∈ S, ∃ b ∈ T, G.Adj a b := by
    by_contra! h
    have sub : S ×ˢ T ⊆ holes G A B := by
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact (inHoles G).2 ⟨⟨s ha,t hb⟩,h a ha b hb⟩
    exact hc.not_ge (by simpa using card_le_card sub)
  obtain ⟨a,ha,b,hb,e⟩ := ex
  refine ⟨a,ha,b,hb,Walk.cons e .nil, ?_, rfl, ?_⟩
  · simp [Walk.isPath_def,e.ne]
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact .inl (s ha)
    · exact .inr (t hb)

lemma trim {A B : Finset V} {a : V} (ha : a ∈ A)
    (hn : ∀ y ∈ B, ¬ G.Adj a y) (hc : (holes G A B).card ≤ B.card) :
    (holes G (A.erase a) B).card = 0 := by
  have all := star G ha (Subset.refl B) hn hc
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  rintro ⟨z,y⟩ h
  simp only [inHoles,mem_erase] at h
  exact h.2 (all z h.1.1.2 h.1.1.1 y h.1.2)

set_option maxHeartbeats 1800000 in
lemma build (fuel : ℕ) (A B S T : Finset V) (m : ℕ)
    (hf : A.card+B.card ≤ fuel) (dis : Disjoint A B)
    (s : S ⊆ A) (t : T ⊆ B) (sn : S.Nonempty) (tn : T.Nonempty)
    (hm : 1 ≤ m) (ma : m ≤ A.card) (mb : m ≤ B.card)
    (hc : (holes G A B).card + (A.card-S.card) + (B.card-T.card) ≤ min A.card B.card)
    (sp : m < min A.card B.card ∨ (holes G A B).card = 0 ∧ S = A ∧ T = B) :
    chain G A B S T m := by
  induction fuel generalizing A B S T m with
  | zero => omega
  | succ fuel ih =>
    have ps := card_pos.mpr sn
    have pt := card_pos.mpr tn
    have cs := card_le_card s
    have ct := card_le_card t
    by_cases base : m = 1
    · subst m
      apply onePair G s t sn tn
      have h : (holes G A B).card < S.card + T.card - 1 := by omega
      have h' : (holes G A B).card + 2 ≤ S.card + T.card := by omega
      obtain ⟨i,hi⟩ : ∃ i, S.card = i+1 := ⟨S.card-1,by omega⟩
      obtain ⟨l,hl⟩ : ∃ l, T.card = l+1 := ⟨T.card-1,by omega⟩
      rw [hi,hl] at h' ⊢
      nlinarith [Nat.zero_le (i*l)]
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    have step (a b : V) (ha : a ∈ S) (hb : b ∈ T) (r : ready G A B a b)
        (h : (holes G A B).card < min A.card B.card ∨ ¬ G.Adj a b) :
        chain G A B S T (k+1) := by
      have ea := card_erase_add_one (s ha)
      have eb := card_erase_add_one (t hb)
      have bd := budget G (s ha) (t hb)
      try dsimp only at bd
      apply wrap G dis (s ha) (t hb) ha hb
      obtain ⟨⟨y,hy,ey⟩,z,hz,ez⟩ := r
      refine ih (A.erase a) (B.erase b) (near G (A.erase a) b) (near G (B.erase b) a) k (by omega) (dis.mono (erase_subset _ _) (erase_subset _ _))
        (filter_subset _ _) (filter_subset _ _) ⟨z,mem_filter.mpr ⟨hz,ez⟩⟩
        ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩ (by omega) (by omega) (by omega) ?_ ?_
      · by_cases eab : G.Adj a b
        · have hlt : (holes G A B).card < min A.card B.card := by
            rcases h with h | h
            · exact h
            · exact (h eab).elim
          have bd' : (holes G (A.erase a) (B.erase b)).card +
              ((A.erase a).card - (near G (A.erase a) b).card) +
              ((B.erase b).card - (near G (B.erase b) a).card) ≤ (holes G A B).card := by
            simpa [eab] using bd
          have hmin : min A.card B.card = min (A.erase a).card (B.erase b).card + 1 := by
            rw [← ea, ← eb]
            omega
          omega
        · have bd' : (holes G (A.erase a) (B.erase b)).card +
              ((A.erase a).card - (near G (A.erase a) b).card) +
              ((B.erase b).card - (near G (B.erase b) a).card) + 1 ≤ (holes G A B).card := by
            simpa [eab] using bd
          have hle : (holes G A B).card ≤ min A.card B.card := by omega
          have hmin : min A.card B.card = min (A.erase a).card (B.erase b).card + 1 := by
            rw [← ea, ← eb]
            omega
          omega
      rcases sp with sp | ⟨zero,_,_⟩
      · exact .inl (by omega)
      have l := card_le_card (show near G (A.erase a) b ⊆ A.erase a from filter_subset _ _)
      have r := card_le_card (show near G (B.erase b) a ⊆ B.erase b from filter_subset _ _)
      exact .inr ⟨by omega,eq_of_subset_of_card_le (filter_subset _ _) (by omega),
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)⟩
    by_cases loose : (holes G A B).card < min A.card B.card
    · by_cases small : min A.card B.card = 2
      · have zero : (holes G A B).card = 0 := by omega
        obtain ⟨a,ha⟩ := sn
        obtain ⟨b,hb⟩ := tn
        have all (u v : V) (hu : u ∈ A) (hv : v ∈ B) : G.Adj u v := by
          by_contra bad
          have := card_pos.mpr (show (holes G A B).Nonempty from
            ⟨(u,v),(inHoles G).2 ⟨⟨hu,hv⟩,bad⟩⟩)
          omega
        obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A.erase a).card by
          rw [card_erase_of_mem (s ha)]; omega)
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase b).card by
          rw [card_erase_of_mem (t hb)]; omega)
        exact step a b ha hb ⟨⟨v,hv,all a v (s ha) (mem_of_mem_erase hv)⟩,
          ⟨u,hu,(all u b (mem_of_mem_erase hu) (t hb)).symm⟩⟩ (.inl loose)
      obtain ⟨a,ha,b,hb,r⟩ := chooseEnds G (by omega : 3 ≤ A.card) (by omega : 3 ≤ B.card)
        s t sn tn (by omega) (by omega) (by omega)
      exact step a b ha hb r (.inl loose)
    have eqs := eq_of_subset_of_card_le s (by omega)
    have eqt := eq_of_subset_of_card_le t (by omega)
    subst S T
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (show 0 < (holes G A B).card by omega)
    obtain ⟨⟨ha,hb⟩,bad⟩ := (inHoles G).1 hab
    by_cases l : ∃ y ∈ B, G.Adj a y
    · by_cases r : ∃ z ∈ A, G.Adj b z
      · obtain ⟨y,hy,ey⟩ := l
        obtain ⟨z,hz,ez⟩ := r
        exact step a b ha hb ⟨⟨y,mem_erase.mpr ⟨by rintro rfl; contradiction,hy⟩,ey⟩,
          ⟨z,mem_erase.mpr ⟨by rintro rfl; exact bad ez.symm,hz⟩,ez⟩⟩ (.inr bad)
      push Not at r
      have zero : (holes G A (B.erase b)).card = 0 := by
        rw [← holesSwap G A (B.erase b)]
        exact trim G hb r (by rw [holesSwap G A B]; omega)
      have := card_erase_add_one hb
      obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := ih A (B.erase b) A (B.erase b) (k+1)
        (by omega) (dis.mono_right (erase_subset _ _)) (Subset.refl _) (Subset.refl _)
        sn (card_pos.mp (by omega)) hm ma (by omega) (by omega) (.inr ⟨zero,rfl,rfl⟩)
      exact ⟨u,hu,v,mem_of_mem_erase hv,p,hp,hl,fun z hz => (hs z hz).imp_right mem_of_mem_erase⟩
    push Not at l
    have zero := trim G ha l (by omega)
    have := card_erase_add_one ha
    obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := ih (A.erase a) B (A.erase a) B (k+1)
      (by omega) (dis.mono_left (erase_subset _ _)) (Subset.refl _) (Subset.refl _)
      (card_pos.mp (by omega)) tn hm (by omega) mb (by omega) (.inr ⟨zero,rfl,rfl⟩)
    exact ⟨u,mem_of_mem_erase hu,v,hv,p,hp,hl,fun z hz => (hs z hz).imp_left mem_of_mem_erase⟩

lemma fullRow {A B : Finset V} (h : (holes G A B).card < A.card) :
    ∃ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  by_contra! bad
  have sub : A ⊆ (holes G A B).image Prod.fst := by
    intro a ha
    obtain ⟨b,hb,e⟩ := bad a ha
    exact mem_image.mpr ⟨(a,b),(inHoles G).2 ⟨⟨ha,hb⟩,e⟩,rfl⟩
  exact h.not_ge ((card_le_card sub).trans card_image_le)

lemma fixedEnds {A B : Finset V} {a b : V} {m : ℕ}
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (r : ready G A B a b)
    (ca : (holes G A B).card < A.card) (cb : (holes G A B).card < B.card)
    (hm : 2 ≤ m) (ma : m < A.card) (mb : m < B.card) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = 2*m ∧
      ∀ z ∈ p.support, z ∈ A ∨ z ∈ B := by
  have bd := budget G ha hb
  try dsimp only at bd
  have := card_erase_add_one ha
  have eb := card_erase_add_one hb
  obtain ⟨⟨y,hy,ey⟩,z,hz,ez⟩ := r
  have inner := build G (A.card+B.card) (A.erase a) (B.erase b)
    (near G (A.erase a) b) (near G (B.erase b) a) (m-1) (by omega)
    (dis.mono (erase_subset _ _) (erase_subset _ _)) (filter_subset _ _) (filter_subset _ _)
    ⟨z,mem_filter.mpr ⟨hz,ez⟩⟩ ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := wrap G dis ha hb (mem_singleton_self a)
    (mem_singleton_self b) inner
  obtain rfl := mem_singleton.mp hu
  obtain rfl := mem_singleton.mp hv
  exact ⟨p,hp,by omega,hs⟩

lemma closePath {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (e : G.Adj b a) (hl : 3 ≤ p.length + 1) : p.length + 1 ∈ G.cycleLengths := by
  refine ⟨b,p.cons e,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,by simp⟩
  · rw [Walk.tail_cons]
    exact (Walk.isPath_copy p (Walk.getVert_zero p).symm rfl).mpr hp
  · simpa using hl

lemma alternate {W : Type} [DecidableEq W] (f : V → W) (A : Finset W)
    (cross : ∀ u v, G.Adj u v → (f u ∈ A ↔ f v ∉ A))
    {u v : V} (p : G.Walk u v) :
    2 * ((p.support.tail.map f).filter (fun z => decide (z ∈ A))).length +
      (if f u ∈ A then 1 else 0) = p.length + (if f v ∈ A then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have h := cross _ _ e
    simp only [Walk.support_cons,List.tail_cons,Walk.length_cons]
    have eq : p.support.map f = f w :: p.support.tail.map f :=
      congrArg (List.map f) p.cons_tail_support.symm
    rw [eq]
    by_cases hw : f w ∈ A
    · simp [hw,show f u ∉ A from fun hu => h.mp hu hw] at ih ⊢
      omega
    · simp [hw,h.mpr hw] at ih ⊢
      omega

lemma bound {W : Type} [DecidableEq W] (f : V → W) (inj : Function.Injective f)
    (A : Finset W) (cross : ∀ u v, G.Adj u v → (f u ∈ A ↔ f v ∉ A))
    {c : ℕ} (hc : c ∈ G.cycleLengths) : c ≤ 2*A.card ∧ ∃ k, c = 2*k := by
  obtain ⟨u,p,hp,rfl⟩ := hc
  let l := (p.support.tail.map f).filter (fun z => decide (z ∈ A))
  have eq : p.length = 2*l.length := (Nat.add_right_cancel (alternate G f A cross p)).symm
  have sub : l.toFinset ⊆ A := by
    intro z hz
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
  have le := card_le_card sub
  have nd : l.Nodup := (hp.support_nodup.map inj).filter _
  rw [List.toFinset_card_of_nodup nd] at le
  exact ⟨by omega,l.length,eq⟩

variable [Fintype V]

lemma both (x : V) (A B : Finset V)
    (cross : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (dis : Disjoint A B) (xa : x ∉ A) (xb : x ∉ B)
    (tri : 3 ∈ G.cycleLengths) : (near G A x).Nonempty := by
  by_contra h
  have no (u : V) (hu : u ∈ A) (e : G.Adj x u) : False :=
    h ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
  have alt : ∀ u v, G.Adj u v → (id u ∈ insert x A ↔ id v ∉ insert x A) := by
    intro u v e
    simp only [id_eq,mem_insert]
    by_cases hu : u = x
    · subst u
      exact iff_of_true (.inl rfl) (by simp [e.ne.symm,show v ∉ A from fun hv => no v hv e])
    by_cases hv : v = x
    · subst v
      simp [hu,show u ∉ A from fun ha => no u ha e.symm]
    rcases cross u v hu hv e with ⟨ua,vb⟩ | ⟨ub,va⟩
    · simp [ua,hv,disjoint_left.mp dis.symm vb]
    · simp [hu,va,disjoint_left.mp dis.symm ub]
  obtain ⟨_,k,hk⟩ := bound G id Function.injective_id (insert x A) alt tri
  omega

lemma countEdges (x : V) (A B : Finset V)
    (cross : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    G.edgeSet.ncard + (holes G A B).card ≤ A.card * B.card + G.degree x := by
  let E := (A ×ˢ B).filter fun p => G.Adj p.1 p.2
  let F := E.image fun p => s(p.1,p.2)
  have sub : G.edgeFinset ⊆ F ∪ G.incidenceFinset x := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have adj : G.Adj u v := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
      rw [mem_union,mem_incidenceFinset,mk'_mem_incidenceSet_iff]
      by_cases hu : u = x
      · exact .inr ⟨adj,.inl hu.symm⟩
      by_cases hv : v = x
      · exact .inr ⟨adj,.inr hv.symm⟩
      left
      rcases cross u v hu hv adj with h | ⟨ub,va⟩
      · exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr h,adj⟩,rfl⟩
      · exact mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨va,ub⟩,adj.symm⟩,
          Sym2.eq_swap⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_incidenceFinset_eq_degree] at h
  have le : F.card ≤ E.card := card_image_le
  have eq : E.card + (holes G A B).card = A.card * B.card := by
    unfold E holes
    rw [card_filter_add_card_filter_not,card_product]
  have ec : G.edgeSet.ncard = G.edgeFinset.card := by
    exact Set.ncard_eq_toFinset_card' G.edgeSet
  omega

lemma arithmetic (a b d e r : ℕ) (low : 2*d ≤ a+b)
    (dense : (a+b)^2+4 < 4*e) (edge : e+r ≤ a*b+d) :
    r < a ∧ r < b ∧ r+2 ≤ d := by
  zify at *
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg ((b : ℤ)-a-1)]
  · nlinarith [sq_nonneg ((a : ℤ)-b-1)]
  · nlinarith [sq_nonneg ((a : ℤ)-b)]

end E65Path

open SimpleGraph Finset E65Path

set_option maxHeartbeats 2000000 in
theorem bipartiteCase : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2.H4 := by
  classical
  intro V _ G _ x dense tri low bip c hc j hj hjc
  let X := ({x}ᶜ : Set V)
  let H := G.induce X
  obtain ⟨C⟩ := bip
  let A := univ.filter (fun u : V => ∃ h : u ∈ X, C ⟨u,h⟩ = 0)
  let B := (univ.erase x) \ A
  have xa : x ∉ A := by simp [A,X]
  have xb : x ∉ B := by simp [B]
  have dis : Disjoint A B := Finset.disjoint_sdiff
  have union : A ∪ B = univ.erase x := by
    ext u
    simp only [B,mem_union,mem_sdiff,mem_erase,mem_univ]
    grind
  have total := card_union_of_disjoint dis
  rw [union,card_erase_of_mem (mem_univ x),card_univ] at total
  have side (u : X) : u.val ∈ A ↔ C u = 0 := by
    constructor
    · intro h
      obtain ⟨_,hh⟩ := mem_filter.mp h
      obtain ⟨_,he⟩ := hh
      exact he
    · exact fun h => mem_filter.mpr ⟨mem_univ _,u.property,h⟩
  have other (u : X) : u.val ∈ B ↔ C u ≠ 0 := by
    have ne : u.val ≠ x := u.property
    simp [B,ne,side u]
  have diff (u v : X) (e : H.Adj u v) : C u ≠ C v := C.valid e
  have alt (u v : X) (e : H.Adj u v) : (u.val ∈ A ↔ v.val ∉ A) := by
    rw [side,side]
    have := diff u v e
    omega
  have alt' (u v : X) (e : H.Adj u v) : (u.val ∈ B ↔ v.val ∉ B) := by
    rw [other,other]
    have := diff u v e
    omega
  have cross (u v : V) (hu : u ≠ x) (hv : v ≠ x) (e : G.Adj u v) :
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    let a : X := ⟨u,hu⟩
    let b : X := ⟨v,hv⟩
    change (a.val ∈ A ∧ b.val ∈ B) ∨ (a.val ∈ B ∧ b.val ∈ A)
    rw [side,other,other,side]
    have := diff a b e
    omega
  have ca := (bound H Subtype.val Subtype.val_injective A alt hc).1
  have cb := (bound H Subtype.val Subtype.val_injective B alt' hc).1
  rw [total] at dense
  obtain ⟨ra,rb,rd⟩ := arithmetic A.card B.card (G.degree x) G.edgeSet.ncard
    (holes G A B).card (by omega) dense (countEdges G x A B cross)
  let m := j / 2
  have hm : 2 ≤ m := by unfold m; omega
  have ma : m < A.card := by unfold m; omega
  have mb : m < B.card := by unfold m; omega
  by_cases even : j = 2*m
  · obtain ⟨a,ha,ea⟩ := fullRow G ra
    obtain ⟨b,hb,eb⟩ := fullRow G (show (holes G B A).card < B.card by
      rw [holesSwap G A B]; exact rb)
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A.erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase b).card by
      rw [card_erase_of_mem hb]; omega)
    obtain ⟨p,hp,hl,_⟩ := fixedEnds G dis ha hb
      ⟨⟨v,hv,ea v (mem_of_mem_erase hv)⟩,⟨u,hu,eb u (mem_of_mem_erase hu)⟩⟩ ra rb hm ma mb
    rw [show j = p.length+1 by omega]
    exact closePath G p hp (eb a ha) (by omega)
  have sn := both G x A B cross dis xa xb tri
  have tn := both G x B A (fun u v hu hv e => (cross u v hu hv e).symm) dis.symm xb xa tri
  have cover : G.neighborFinset x ⊆ near G A x ∪ near G B x := by
    intro u hu
    have e : G.Adj x u := by simpa only [mem_neighborFinset] using hu
    have h : u ∈ A ∪ B := by rw [union]; exact mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩
    exact mem_union.mpr ((mem_union.mp h).imp (fun h => mem_filter.mpr ⟨h,e⟩)
      (fun h => mem_filter.mpr ⟨h,e⟩))
  have deg := (card_le_card cover).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at deg
  obtain ⟨a,ha,b,hb,r⟩ := chooseEnds G (by omega : 3 ≤ A.card) (by omega : 3 ≤ B.card)
    (show near G A x ⊆ A from filter_subset _ _) (show near G B x ⊆ B from filter_subset _ _)
    sn tn ra rb (by omega)
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨p,hp,hl,hs⟩ := fixedEnds G dis ha hb r ra rb hm ma mb
  have nx : x ∉ p.support := fun h => (hs x h).elim xa xb
  have odd : j = 2*m+1 := by unfold m at even ⊢; omega
  rw [show j = (p.cons ea).length+1 by rw [Walk.length_cons]; omega]
  exact closePath G (p.cons ea) (hp.cons nx) eb.symm (by rw [Walk.length_cons]; omega)

-- A simple segment specified by consecutive vertices.
lemma segment {V : Type} {G : SimpleGraph V} (f : ℕ → V) (t : ℕ)
    (step : ∀ i, i < t → G.Adj (f i) (f (i+1)))
    (inj : ∀ i k, i ≤ t → k ≤ t → f i = f k → i = k) :
    ∃ p : G.Walk (f 0) (f t), p.IsPath ∧ p.length = t ∧
      ∀ z ∈ p.support, ∃ i ≤ t, f i = z := by
  induction t generalizing f with
  | zero =>
    refine ⟨.nil, Walk.IsPath.nil, rfl, ?_⟩
    intro z hz
    exact ⟨0, le_rfl, (show z = f 0 by simpa using hz).symm⟩
  | succ t ih =>
    obtain ⟨p,hp,hl,hs⟩ := ih (fun i => f (i+1))
      (fun i h => step (i+1) (by omega))
      (fun i k hi hk e => Nat.succ.inj (inj (i+1) (k+1) (by omega) (by omega) e))
    have fresh : f 0 ∉ p.support := by
      intro h
      obtain ⟨i,hi,e⟩ := hs _ h
      have := inj (i+1) 0 (by omega) (by omega) e
      omega
    refine ⟨p.cons (step 0 (by omega)), hp.cons fresh, by rw [Walk.length_cons, hl], ?_⟩
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨0, Nat.zero_le _, rfl⟩
    obtain ⟨i,hi,e⟩ := hs z hz
    exact ⟨i+1, by omega, e⟩

private def wrapIndex (m k : ℕ) := if k < m then k else k-m

lemma wrapInj {m i k : ℕ} (hi : i < k+m) (hk : k < i+m)
    (e : wrapIndex m i = wrapIndex m k) : i = k := by
  unfold wrapIndex at e
  split_ifs at e <;> omega

lemma gapPair {m t : ℕ} (ht : t < m) (S : Finset ℕ)
    (sub : S ⊆ range m) (big : m < 2*S.card) :
    ∃ i ∈ S, wrapIndex m (i+t) ∈ S := by
  let g := fun i => wrapIndex m (i+t)
  have small (i) (hi : i ∈ S) : i < m := mem_range.mp (sub hi)
  have inj : Set.InjOn g ↑S := by
    intro i hi k hk e
    have a := small i hi
    have b := small k hk
    have := wrapInj (m := m) (i := i+t) (k := k+t) (by omega) (by omega) e
    omega
  have sub' : S.image g ⊆ range m := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have := small i hi
    apply mem_range.mpr
    unfold g wrapIndex
    split <;> omega
  by_contra! bad
  have dis : Disjoint (S.image g) S := by
    apply Finset.disjoint_left.mpr
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact bad i hi
  have h := card_le_card (Finset.union_subset sub' sub)
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, card_range] at h
  omega

lemma missingVertex {V : Type} [Fintype V] {G : SimpleGraph V} {a : V}
    (w : G.Walk a a) (pos : 0 < w.length) (hl : w.length < Fintype.card V) :
    ∃ x, x ∉ w.support := by
  classical
  by_contra! allMem
  have cover : univ ⊆ (range w.length).image w.getVert := by
    intro u _
    obtain ⟨i,e,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (allMem u)
    rcases eq_or_lt_of_le hi with h | h
    · subst i
      rw [Walk.getVert_length] at e
      exact mem_image.mpr ⟨0,mem_range.mpr pos, (w.getVert_zero).trans e⟩
    exact mem_image.mpr ⟨i,mem_range.mpr h,e⟩
  have h := (card_le_card cover).trans card_image_le
  rw [card_univ,card_range] at h
  omega

set_option maxHeartbeats 800000 in
lemma highDegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a x : V} {w : G.Walk a a} (hw : w.IsCycle) (hx : x ∉ w.support)
    (hl : w.length = Fintype.card V - 1) (hd : w.length < 2*G.degree x)
    (t : ℕ) (ht : t < w.length) (pos : 1 ≤ t) : t+2 ∈ G.cycleLengths := by
  classical
  let m := w.length
  have inj (i k : ℕ) (hi : i < m) (hk : k < m) (e : w.getVert i = w.getVert k) :
      i = k := by
    refine hw.getVert_injOn' ?_ ?_ e
    · change i ≤ m-1
      omega
    · change k ≤ m-1
      omega
  have cover : (range m).image w.getVert = univ.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_erase.mpr ⟨fun e => hx (e ▸ w.getVert_mem_support i),mem_univ _⟩
    · have h : Set.InjOn w.getVert ↑(range m) :=
        fun i hi k hk => inj i k (mem_range.mp hi) (mem_range.mp hk)
      rw [card_erase_of_mem (mem_univ x), card_univ, card_image_of_injOn h, card_range]
      exact hl.ge
  let S := (range m).filter (fun i => G.Adj x (w.getVert i))
  have sub : G.neighborFinset x ⊆ S.image w.getVert := by
    intro u hu
    have e := (G.mem_neighborFinset x u).mp hu
    have hu' : u ∈ (range m).image w.getVert := by
      rw [cover]
      exact mem_erase.mpr ⟨e.ne.symm, mem_univ _⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu'
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩,rfl⟩
  have size := (card_le_card sub).trans card_image_le
  rw [card_neighborFinset_eq_degree] at size
  change t < m at ht
  change m < 2*G.degree x at hd
  obtain ⟨b,hb,hend⟩ := gapPair ht S (filter_subset _ _) (by omega)
  have start := (mem_filter.mp hb).2
  have small := mem_range.mp (mem_filter.mp hb).1
  let f := fun i => w.getVert (wrapIndex m (b+i))
  have bound' (i : ℕ) (hi : i ≤ t) : wrapIndex m (b+i) < m := by
    unfold wrapIndex
    split <;> omega
  have distinct (i k : ℕ) (hi : i ≤ t) (hk : k ≤ t) (e : f i = f k) : i = k := by
    have h := inj _ _ (bound' i hi) (bound' k hk) e
    have := wrapInj (by omega) (by omega) h
    omega
  have step (i : ℕ) (hi : i < t) : G.Adj (f i) (f (i+1)) := by
    have e := w.adj_getVert_succ (bound' i hi.le)
    have eq : w.getVert (wrapIndex m (b+(i+1))) =
        w.getVert (wrapIndex m (b+i) + 1) := by
      by_cases last : b+i+1 = m
      · rw [show wrapIndex m (b+(i+1)) = 0 by unfold wrapIndex; split <;> omega,
            show wrapIndex m (b+i) + 1 = m by unfold wrapIndex; split <;> omega]
        exact w.getVert_zero.trans w.getVert_length.symm
      congr 1
      unfold wrapIndex
      split_ifs <;> omega
    unfold f
    rw [eq]
    exact e
  obtain ⟨p,hp,len,supp⟩ := segment (G := G) f t step distinct
  have fresh : x ∉ p.support := by
    intro h
    obtain ⟨i,_,e⟩ := supp x h
    exact hx (e ▸ (show f i ∈ w.support from w.getVert_mem_support _))
  have left : G.Adj x (f 0) := by simpa [f,wrapIndex,small] using start
  have right : G.Adj x (f t) := (mem_filter.mp hend).2
  have h := closePath G (p.cons left) (hp.cons fresh) right.symm
    (by rw [Walk.length_cons,len]; omega)
  rw [Walk.length_cons,len] at h
  exact h

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    5 ≤ Fintype.card V → Fintype.card V % 2 = 0 →
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    3 ∈ G.cycleLengths → Fintype.card V ∈ G.cycleLengths →
    Fintype.card V - 1 ∈ G.cycleLengths

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    5 ≤ Fintype.card V → Fintype.card V % 2 = 1 →
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    3 ∈ G.cycleLengths → Fintype.card V ∈ G.cycleLengths →
    Fintype.card V - 1 ∈ G.cycleLengths

theorem main : H1 → H2 → OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2.H2 := by
  classical
  intro even odd
  have aux (n : ℕ) : ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), (Fintype.card V - 1)^2 + 4 < 4 * G.edgeSet.ncard →
      3 ∈ G.cycleLengths → Fintype.card V ∈ G.cycleLengths →
      ∀ j, 4 ≤ j → j < Fintype.card V → j ∈ G.cycleLengths := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V inst hn G he tri ham j hj hjn
      have nearCycle : Fintype.card V - 1 ∈ G.cycleLengths := by
        by_cases par : Fintype.card V % 2 = 0
        · exact even V G (by omega) par he tri ham
        exact odd V G (by omega) (by omega) he tri ham
      by_cases eq : j = Fintype.card V - 1
      · exact eq.symm ▸ nearCycle
      obtain ⟨a,w,hw,hl⟩ := nearCycle
      obtain ⟨x,hx⟩ := missingVertex w (by omega) (by omega)
      by_cases hd : 2 * G.degree x < Fintype.card V
      · have hc := cycle_avoiding_vertex hw hx
        let s : Set V := {x}ᶜ
        let G' := G.induce s
        by_cases hb : G'.IsBipartite
        · exact bipartiteCase V G x he tri hd hb w.length hc j hj (by omega)
        have hn' : Fintype.card s = Fintype.card V - 1 := induced_card x
        have hde : G.degree x ≤ G.edgeSet.ncard := by
          rw [Set.ncard_eq_toFinset_card']
          exact G.degree_le_card_edgeFinset x
        have he' : (Fintype.card s - 1)^2 + 4 < 4 * G'.edgeSet.ncard := by
          rw [hn', Nat.sub_sub, induced_edges G x]
          exact retain_density _ _ _ (by omega) hd hde he
        have ham' : Fintype.card s ∈ G'.cycleLengths := by
          rw [show Fintype.card s = w.length by omega]
          exact hc
        exact cycle_of_induced (ih (Fintype.card s) (by omega) s rfl G' he'
          (triangle_of_dense G' hb he') ham' j hj (by omega))
      have h := highDegree G hw hx hl (by omega) (j-2) (by omega) (by omega)
      rwa [show j-2+2 = j by omega] at h
  intro V inst G
  exact aux (Fintype.card V) V rfl G

end OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2_H2_R1

