import OMAReductions.R_arxiv_1905_05986_R2

namespace H2Proof

open SimpleGraph

def HasRainbow3 {V : Type*} (F : Fin 3 → SimpleGraph V) : Prop :=
  ∃ u v : Fin 3 → V, (∀ i, (F i).Adj (u i) (v i)) ∧
    ∀ i l, i ≠ l → u i ≠ u l ∧ u i ≠ v l ∧ v i ≠ v l

def HasRainbow2 {V : Type*} (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : V, G₁.Adj u₁ v₁ ∧ G₂.Adj u₂ v₂ ∧
    u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂

def delVerts {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ S ∧ b ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance delVerts_decidable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) : DecidableRel (delVerts G S).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ a ∉ S ∧ b ∉ S))

@[simp]
lemma delVerts_adj {V : Type*} (G : SimpleGraph V) (S : Finset V) (a b : V) :
    (delVerts G S).Adj a b ↔ G.Adj a b ∧ a ∉ S ∧ b ∉ S :=
  Iff.rfl

lemma delVerts_le {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    delVerts G S ≤ G :=
  fun _ _ h => h.1

lemma ncard_edgeSet_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  have h : ((G.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)).ncard = G.edgeFinset.card :=
    Set.ncard_coe_finset _
  rw [G.coe_edgeFinset] at h
  exact h

lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  have h : ((G.neighborFinset v : Finset V) : Set V).ncard = (G.neighborFinset v).card :=
    Set.ncard_coe_finset _
  rw [G.coe_neighborFinset v] at h
  exact h

lemma degree_le_of_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  apply Finset.card_le_card
  intro x hx
  rw [SimpleGraph.mem_neighborFinset] at hx ⊢
  exact hle hx

lemma hasRainbow3_of_le {V : Type*} {F F' : Fin 3 → SimpleGraph V}
    (hle : ∀ i, F' i ≤ F i) (h : HasRainbow3 F') : HasRainbow3 F := by
  obtain ⟨u, v, hadj, hdisj⟩ := h
  exact ⟨u, v, fun i => hle i (hadj i), hdisj⟩

lemma hasRainbow2_of_le {V : Type*} {G₁ G₁' G₂ G₂' : SimpleGraph V}
    (h1 : G₁' ≤ G₁) (h2 : G₂' ≤ G₂) (h : HasRainbow2 G₁' G₂') : HasRainbow2 G₁ G₂ := by
  obtain ⟨u₁, v₁, u₂, v₂, ha, hb, h12, h13, h14, h15⟩ := h
  exact ⟨u₁, v₁, u₂, v₂, h1 ha, h2 hb, h12, h13, h14, h15⟩

lemma hasRainbow2_symm {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : HasRainbow2 G₁ G₂) : HasRainbow2 G₂ G₁ := by
  obtain ⟨u₁, v₁, u₂, v₂, ha, hb, h12, h13, h14, h15⟩ := h
  exact ⟨u₂, v₂, u₁, v₁, hb, ha, h12.symm, h14.symm, h13.symm, h15.symm⟩

lemma not_isAcyclic_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : ¬ G.IsAcyclic := by
  intro hacyc
  refine hacyc (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))) ?_
  simp [Walk.isCycle_def, Walk.isTrail_def, hab, hbc, hac, hab.symm, hac.symm]

lemma not_isAcyclic_of_four_cycle {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : ¬ G.IsAcyclic := by
  intro hacyc
  refine hacyc (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil)))) ?_
  simp [Walk.isCycle_def, Walk.isTrail_def, hab, hac, had, hbc, hbd, hcd,
    hab.symm, hac.symm, had.symm]

lemma exists_subgraph_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : k ≤ G.edgeSet.ncard) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.edgeSet.ncard = k := by
  classical
  have haux : ∀ d : ℕ, ∀ H : SimpleGraph V, H ≤ G → H.edgeSet.ncard = k + d →
      ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.edgeSet.ncard = k := by
    intro d
    induction d with
    | zero =>
      intro H hHG hcard
      exact ⟨H, hHG, by omega⟩
    | succ d ih =>
      intro H hHG hcard
      have hpos : 0 < H.edgeFinset.card := by
        rw [← ncard_edgeSet_eq_card]; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      let H' : SimpleGraph V := H.deleteEdges ({e} : Set (Sym2 V))
      have hH'H : H' ≤ H := SimpleGraph.deleteEdges_le {e}
      have hH'card : H'.edgeSet.ncard = k + d := by
        have hed : H'.edgeFinset = H.edgeFinset.erase e := by
          ext x
          simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
        rw [ncard_edgeSet_eq_card, hed, Finset.card_erase_of_mem he, ← ncard_edgeSet_eq_card, hcard]
        omega
      exact ih H' (hH'H.trans hHG) hH'card
  exact haux (G.edgeSet.ncard - k) G le_rfl (by omega)

lemma card_edgeFinset_delVerts_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinset.card - ∑ x ∈ S, G.degree x ≤
      (delVerts G S).edgeFinset.card := by
  induction S using Finset.induction_on with
  | empty =>
    have heq : (delVerts G ∅).edgeFinset = G.edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp [SimpleGraph.mem_edgeFinset, delVerts_adj]
    simp [heq]
  | @insert x s hxs ih =>
    have heq : delVerts G (insert x s) = (delVerts G s).deleteIncidenceSet x := by
      ext a b
      simp only [delVerts_adj, SimpleGraph.deleteIncidenceSet_adj, Finset.mem_insert, not_or]
      tauto
    have hcard := (delVerts G s).card_edgeFinset_deleteIncidenceSet x
    have hdeg : (delVerts G s).degree x ≤ G.degree x :=
      degree_le_of_le (delVerts_le G s) x
    have heq_card : (delVerts G (insert x s)).edgeFinset.card =
        ((delVerts G s).deleteIncidenceSet x).edgeFinset.card := by
      congr 1; ext e
      simp only [SimpleGraph.mem_edgeFinset, heq]
    rw [heq_card, Finset.sum_insert hxs]
    omega

lemma exists_adj_of_one_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : 1 ≤ G.edgeFinset.card) :
    ∃ u v : V, G.Adj u v := by
  obtain ⟨e, he_mem⟩ := Finset.card_pos.mp he
  induction e using Sym2.ind with | _ u v =>
  exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp he_mem⟩

lemma exists_disjoint_edges_of_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hacyc : G.IsAcyclic)
    (hdeg : ∀ v, G.degree v ≤ 2) (he : 3 ≤ G.edgeFinset.card) :
    ∃ x y z w : V, G.Adj x y ∧ G.Adj z w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_adj_of_one_le_card G (by omega)
  by_cases hdisj : ∃ z w, G.Adj z w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w
  · obtain ⟨z, w, hzw, h1, h2, h3, h4⟩ := hdisj
    exact ⟨x, y, z, w, hxy, hzw, h1, h2, h3, h4⟩
  · push Not at hdisj
    by_cases hx2 : ∃ a, a ≠ y ∧ G.Adj x a
    · obtain ⟨a, hay, hxa⟩ := hx2
      by_cases hy2 : ∃ b, b ≠ x ∧ G.Adj y b
      · obtain ⟨b, hbx, hyb⟩ := hy2
        by_cases hab : a = b
        · subst hab
          exact (not_isAcyclic_of_triangle hxy.ne hyb.ne hxa.ne hxy hyb hxa.symm hacyc).elim
        · exact ⟨x, a, y, b, hxa, hyb, hxy.ne, hbx.symm, hay, hab⟩
      · push Not at hy2
        have hsub : G.edgeFinset ⊆ (G.neighborFinset x).image (fun z => s(x, z)) := by
          intro e he_mem
          induction e using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he_mem
          by_cases hu : u = x
          · subst hu
            exact Finset.mem_image_of_mem _ ((G.mem_neighborFinset _ _).mpr he_mem)
          · by_cases hv : v = x
            · subst hv
              rw [Finset.mem_image]
              exact ⟨u, (G.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
            · have := hdisj u v he_mem (Ne.symm hu) (Ne.symm hv)
              by_cases huy : y = u
              · subst huy
                exact ((hy2 v hv) he_mem).elim
              · have hvy := this huy
                subst hvy
                exact ((hy2 u hu) he_mem.symm).elim
        have hcard : G.edgeFinset.card ≤ 2 := by
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hxdeg := hdeg x
          rw [SimpleGraph.degree] at hxdeg
          omega
        omega
    · push Not at hx2
      have hsub : G.edgeFinset ⊆ (G.neighborFinset y).image (fun z => s(y, z)) := by
        intro e he_mem
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he_mem
        by_cases hu : u = y
        · subst hu
          exact Finset.mem_image_of_mem _ ((G.mem_neighborFinset _ _).mpr he_mem)
        · by_cases hv : v = y
          · subst hv
            rw [Finset.mem_image]
            exact ⟨u, (G.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
          · have hxy_hit := hdisj u v he_mem
            by_cases hux : x = u
            · subst hux
              have hvy : v = y := by
                by_contra hne
                exact hx2 v hne he_mem
              exact (hv hvy).elim
            · have hvx := hxy_hit hux
              by_cases hvx' : x = v
              · subst hvx'
                have huy : u = y := by
                  by_contra hne
                  exact hx2 u hne he_mem.symm
                exact (hu huy).elim
              · exact (hv (hvx hvx' (Ne.symm hu)).symm).elim
      have hcard : G.edgeFinset.card ≤ 2 := by
        have := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hydeg := hdeg y
        rw [SimpleGraph.degree] at hydeg
        omega
      omega

private lemma lemmaA_case3_p4 {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    (hno : ∀ u₁ v₁ u₂ v₂ : V, G₁.Adj u₁ v₁ → G₂.Adj u₂ v₂ →
      u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂)
    {a b c d : V}
    (hG1_ac : G₁.Adj a c) (hG1_bd : G₁.Adj b d)
    (hG2_ab : G₂.Adj a b) (hG2_bc : G₂.Adj b c) (hG2_cd : G₂.Adj c d)
    (he1 : 3 ≤ G₁.edgeFinset.card) : False := by
  classical
  have hsub : G₁.edgeFinset ⊆ ({s(a, c), s(b, d)} : Finset (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    have h1 := hno u v a b he hG2_ab
    have h2 := hno u v b c he hG2_bc
    have h3 := hno u v c d he hG2_cd
    have hnot_ab : s(u, v) ≠ s(a, b) := fun h =>
      (Set.disjoint_left.mp hdisj) (G₁.mem_edgeSet.mpr he) (h ▸ G₂.mem_edgeSet.mpr hG2_ab)
    have hnot_bc : s(u, v) ≠ s(b, c) := fun h =>
      (Set.disjoint_left.mp hdisj) (G₁.mem_edgeSet.mpr he) (h ▸ G₂.mem_edgeSet.mpr hG2_bc)
    have hnot_cd : s(u, v) ≠ s(c, d) := fun h =>
      (Set.disjoint_left.mp hdisj) (G₁.mem_edgeSet.mpr he) (h ▸ G₂.mem_edgeSet.mpr hG2_cd)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with rfl | rfl | rfl | rfl
    · rcases h2 with h2 | h2 | rfl | rfl
      · exact (hG2_ab.ne h2).elim
      · exact (hG1_ac.ne h2).elim
      · exact (hnot_ab rfl).elim
      · exact Or.inl rfl
    · rcases h3 with h3 | h3 | rfl | rfl
      · exact (hG2_bc.ne h3).elim
      · exact (hG1_bd.ne h3).elim
      · exact (hnot_bc rfl).elim
      · exact Or.inr rfl
    · rcases h2 with rfl | rfl | h2 | h2
      · exact (hnot_ab Sym2.eq_swap).elim
      · exact Or.inl Sym2.eq_swap
      · exact (hG2_ab.ne h2).elim
      · exact (hG1_ac.ne h2).elim
    · rcases h3 with rfl | rfl | h3 | h3
      · exact (hnot_bc Sym2.eq_swap).elim
      · exact Or.inr Sym2.eq_swap
      · exact (hG2_bc.ne h3).elim
      · exact (hG1_bd.ne h3).elim
  have hcard : G₁.edgeFinset.card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private lemma lemmaA_case2_path3 {V : Type*} [Fintype V] [DecidableEq V]
    (G₂ : SimpleGraph V) [DecidableRel G₂.Adj] (hdeg2 : ∀ v, G₂.degree v ≤ 2)
    (he2 : 4 ≤ G₂.edgeFinset.card) {x y z : V} (hxz : x ≠ z)
    (hhit1 : ∀ u v : V, G₂.Adj u v → x = u ∨ x = v ∨ y = u ∨ y = v)
    (hhit2 : ∀ u v : V, G₂.Adj u v → y = u ∨ y = v ∨ z = u ∨ z = v) : False := by
  classical
  have hsub : G₂.edgeFinset ⊆ insert s(x, z)
      ((G₂.neighborFinset y).image (fun w => s(y, w))) := by
    intro e he_mem
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he_mem
    by_cases huy : u = y
    · subst huy
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((G₂.mem_neighborFinset _ _).mpr he_mem))
    · by_cases hvy : v = y
      · subst hvy
        rw [Finset.mem_insert]; right; rw [Finset.mem_image]
        exact ⟨u, (G₂.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
      · have h1 := hhit1 u v he_mem
        have h2 := hhit2 u v he_mem
        rw [Finset.mem_insert]; left
        rcases h1 with h1 | h1 | h1 | h1
        · rcases h2 with h2 | h2 | h2 | h2
          · exact (huy h2.symm).elim
          · exact (hvy h2.symm).elim
          · exact (hxz (h1.trans h2.symm)).elim
          · rw [← h1, ← h2]
        · rcases h2 with h2 | h2 | h2 | h2
          · exact (huy h2.symm).elim
          · exact (hvy h2.symm).elim
          · rw [← h1, ← h2]; exact Sym2.eq_swap
          · exact (hxz (h1.trans h2.symm)).elim
        · exact (huy h1.symm).elim
        · exact (hvy h1.symm).elim
  have hcard : G₂.edgeFinset.card ≤ 3 := by
    have hy := Finset.card_image_le (s := G₂.neighborFinset y) (f := fun w => s(y, w))
    have hdy := hdeg2 y
    rw [SimpleGraph.degree] at hdy
    exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans (by omega)
  omega

private lemma lemmaA_case2_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G₂ : SimpleGraph V) [DecidableRel G₂.Adj] (hacyc2 : G₂.IsAcyclic)
    (he2 : 4 ≤ G₂.edgeFinset.card)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hhit1 : ∀ u v : V, G₂.Adj u v → a = u ∨ a = v ∨ b = u ∨ b = v)
    (hhit2 : ∀ u v : V, G₂.Adj u v → c = u ∨ c = v ∨ d = u ∨ d = v) : False := by
  classical
  have hsub : G₂.edgeFinset ⊆ ({s(a, c), s(a, d), s(b, c), s(b, d)} : Finset (Sym2 V)) := by
    intro e he_mem
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hhit1 u v he_mem with h1 | h1 | h1 | h1 <;>
    rcases hhit2 u v he_mem with h2 | h2 | h2 | h2
    · exact (hac (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inl rfl
    · exact (had (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inl rfl)
    · rw [← h1, ← h2]; exact Or.inl Sym2.eq_swap
    · exact (hac (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inl Sym2.eq_swap)
    · exact (had (h1.trans h2.symm)).elim
    · exact (hbc (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl rfl))
    · exact (hbd (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact (hbc (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · exact (hbd (h1.trans h2.symm)).elim
  have hcard_le3 : ∀ s : Finset (Sym2 V), s.card ≤ 3 → G₂.edgeFinset ⊆ s → False := fun s hs hsub_s =>
    by have := (Finset.card_le_card hsub_s).trans hs; omega
  have card3 : ∀ x y z : Sym2 V, ({x, y, z} : Finset (Sym2 V)).card ≤ 3 := fun x y z =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have h_ac : G₂.Adj a c := by
    by_contra hm
    apply hcard_le3 {s(a, d), s(b, c), s(b, d)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | h'
    · exact (hm (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
    · exact h'
  have h_ad : G₂.Adj a d := by
    by_contra hm
    apply hcard_le3 {s(a, c), s(b, c), s(b, d)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h' | rfl | h'
    · exact Or.inl h'
    · exact (hm (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
    · exact Or.inr h'
  have h_bc : G₂.Adj b c := by
    by_contra hm
    apply hcard_le3 {s(a, c), s(a, d), s(b, d)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h' | h' | rfl | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact (hm (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
    · exact Or.inr (Or.inr h')
  have h_bd : G₂.Adj b d := by
    by_contra hm
    apply hcard_le3 {s(a, c), s(a, d), s(b, c)} (card3 _ _ _)
    intro e he_mem
    have := hsub he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h' | h' | h' | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
    · exact (hm (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
  exact not_isAcyclic_of_four_cycle hac hab had hbc.symm hcd hbd h_ac h_bc.symm h_bd h_ad.symm hacyc2

private lemma lemmaA_le {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    (hacyc1 : G₁.IsAcyclic) (hacyc2 : G₂.IsAcyclic)
    (hdeg1 : ∀ v, G₁.degree v ≤ 2) (hdeg2 : ∀ v, G₂.degree v ≤ 2)
    (he1 : 1 ≤ G₁.edgeFinset.card) (hle : G₁.edgeFinset.card ≤ G₂.edgeFinset.card)
    (hsum : 6 ≤ G₁.edgeFinset.card + G₂.edgeFinset.card) :
    HasRainbow2 G₁ G₂ := by
  classical
  by_contra hno
  have hno' : ∀ u₁ v₁ u₂ v₂ : V, G₁.Adj u₁ v₁ → G₂.Adj u₂ v₂ →
      u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h1 h2
    by_contra hbad
    push Not at hbad
    exact hno ⟨u₁, v₁, u₂, v₂, h1, h2, hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2⟩
  by_cases hc1 : G₁.edgeFinset.card = 1
  · have he2 : 5 ≤ G₂.edgeFinset.card := by omega
    obtain ⟨u₁, v₁, huv⟩ := exists_adj_of_one_le_card G₁ (by omega)
    have hsub : G₂.edgeFinset ⊆ (G₂.neighborFinset u₁).image (fun z => s(u₁, z)) ∪
        (G₂.neighborFinset v₁).image (fun z => s(v₁, z)) := by
      intro e he_mem
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he_mem
      rcases hno' u₁ v₁ a b huv he_mem with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((G₂.mem_neighborFinset _ _).mpr he_mem))
      · rw [Finset.mem_union]; left; rw [Finset.mem_image]
        exact ⟨a, (G₂.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((G₂.mem_neighborFinset _ _).mpr he_mem))
      · rw [Finset.mem_union]; right; rw [Finset.mem_image]
        exact ⟨a, (G₂.mem_neighborFinset _ _).mpr he_mem.symm, Sym2.eq_swap⟩
    have hcard : G₂.edgeFinset.card ≤ 4 := by
      have hu := Finset.card_image_le (s := G₂.neighborFinset u₁) (f := fun z => s(u₁, z))
      have hv := Finset.card_image_le (s := G₂.neighborFinset v₁) (f := fun z => s(v₁, z))
      have hdu := hdeg2 u₁; have hdv := hdeg2 v₁
      rw [SimpleGraph.degree] at hdu hdv
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
    omega
  · by_cases hc2 : G₁.edgeFinset.card = 2
    · have he2 : 4 ≤ G₂.edgeFinset.card := by omega
      obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < G₁.edgeFinset.card)
      obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem he₁]; omega : 0 < (G₁.edgeFinset.erase e₁).card)
      have he21 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂).1
      have he₂' : e₂ ∈ G₁.edgeFinset := (Finset.mem_erase.mp he₂).2
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      rw [SimpleGraph.mem_edgeFinset] at he₁ he₂'
      have hhit1 : ∀ u v : V, G₂.Adj u v → a = u ∨ a = v ∨ b = u ∨ b = v :=
        fun u v huv => hno' a b u v he₁ huv
      have hhit2 : ∀ u v : V, G₂.Adj u v → c = u ∨ c = v ∨ d = u ∨ d = v :=
        fun u v huv => hno' c d u v he₂' huv
      by_cases hac : a = c
      · have hbd' : b ≠ d := fun h => he21 (by rw [hac, h])
        exact lemmaA_case2_path3 G₂ hdeg2 he2 hbd'
          (fun u v huv => by have h := hhit1 u v huv; rw [hac] at h; tauto)
          (fun u v huv => by have h := hhit2 u v huv; rw [← hac] at h; rw [← hac]; tauto)
      · by_cases had : a = d
        · have hbc' : b ≠ c := fun h => he21 (by rw [had, h, Sym2.eq_swap])
          exact lemmaA_case2_path3 G₂ hdeg2 he2 hbc'
            (fun u v huv => by have h := hhit1 u v huv; tauto)
            (fun u v huv => by have h := hhit2 u v huv; rw [← had] at h; tauto)
        · by_cases hbc : b = c
          · have had' : a ≠ d := fun h => he21 (by rw [hbc, h, Sym2.eq_swap])
            exact lemmaA_case2_path3 G₂ hdeg2 he2 had' hhit1
              (fun u v huv => by have h := hhit2 u v huv; rw [← hbc] at h; tauto)
          · by_cases hbd : b = d
            · have hac' : a ≠ c := fun h => he21 (by rw [hbd, h])
              exact lemmaA_case2_path3 G₂ hdeg2 he2 hac' hhit1
                (fun u v huv => by have h := hhit2 u v huv; rw [← hbd] at h; tauto)
            · exact lemmaA_case2_disjoint G₂ hacyc2 he2 he₁.ne hac had hbc hbd he₂'.ne hhit1 hhit2
    · have he1' : 3 ≤ G₁.edgeFinset.card := by omega
      have he2' : 3 ≤ G₂.edgeFinset.card := by omega
      obtain ⟨x, y, z, w, hxy, hzw, hxz, hxw, hyz, hyw⟩ :=
        exists_disjoint_edges_of_three G₁ hacyc1 hdeg1 he1'
      have hsub : G₂.edgeFinset ⊆ ({s(x, z), s(x, w), s(y, z), s(y, w)} : Finset (Sym2 V)) := by
        intro e he_mem
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hno' x y u v hxy he_mem with h1 | h1 | h1 | h1 <;>
        rcases hno' z w u v hzw he_mem with h2 | h2 | h2 | h2
        · exact (hxz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inl rfl
        · exact (hxw (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inl rfl)
        · rw [← h1, ← h2]; exact Or.inl Sym2.eq_swap
        · exact (hxz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inl Sym2.eq_swap)
        · exact (hxw (h1.trans h2.symm)).elim
        · exact (hyz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl rfl))
        · exact (hyw (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact (hyz (h1.trans h2.symm)).elim
        · rw [← h1, ← h2]; exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        · exact (hyw (h1.trans h2.symm)).elim
      have hcard_le2 : ∀ s : Finset (Sym2 V), s.card ≤ 2 → G₂.edgeFinset ⊆ s → False :=
        fun s hs hsub_s => by have := (Finset.card_le_card hsub_s).trans hs; omega
      by_cases h_xz : G₂.Adj x z <;> by_cases h_xw : G₂.Adj x w <;>
        by_cases h_yz : G₂.Adj y z <;> by_cases h_yw : G₂.Adj y w
      · exact not_isAcyclic_of_four_cycle hxz hxy.ne hxw hyz.symm hzw.ne hyw
          h_xz h_yz.symm h_yw h_xw.symm hacyc2
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hzw.symm hxy h_xw.symm h_xz h_yz.symm he1'
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hzw hxy h_xz.symm h_xw h_yw.symm he1'
      · apply hcard_le2 {s(x, z), s(x, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | h | rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact (h_yw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hxy hzw h_xz h_yz.symm h_yw he1'
      · apply hcard_le2 {s(x, z), s(y, z)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | rfl | h | rfl
        · exact Or.inl h
        · exact (h_xw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inr h
        · exact (h_yw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
      · apply hcard_le2 {s(x, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | rfl | rfl | h
        · exact Or.inl h
        · exact (h_xw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact (h_yz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inr h
      · apply hcard_le2 {s(x, z), s(x, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | h | rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact (h_yw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
      · exact lemmaA_case3_p4 G₁ G₂ hdisj hno' hxy hzw.symm h_xw h_yw.symm h_yz he1'
      · apply hcard_le2 {s(x, w), s(y, z)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | h | h | rfl
        · exact (h_xz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
      · apply hcard_le2 {s(x, w), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | h | rfl | h
        · exact (h_xz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact (h_yz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inr h
      · apply hcard_le2 {s(x, w), s(y, z)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | h | h | rfl
        · exact (h_xz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
        · exact (h_yw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h
      · apply hcard_le2 {s(y, z), s(y, w)} Finset.card_le_two
        intro e he_mem
        have := hsub he_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | h | h
        · exact (h_xz (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact (h_xw (SimpleGraph.mem_edgeFinset.mp he_mem)).elim
        · exact Or.inl h
        · exact Or.inr h

lemma lemmaA {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    (hacyc1 : G₁.IsAcyclic) (hacyc2 : G₂.IsAcyclic)
    (hdeg1 : ∀ v, G₁.degree v ≤ 2) (hdeg2 : ∀ v, G₂.degree v ≤ 2)
    (he1 : 1 ≤ G₁.edgeFinset.card) (he2 : 1 ≤ G₂.edgeFinset.card)
    (hsum : 6 ≤ G₁.edgeFinset.card + G₂.edgeFinset.card) :
    HasRainbow2 G₁ G₂ := by
  by_cases hle : G₁.edgeFinset.card ≤ G₂.edgeFinset.card
  · exact lemmaA_le G₁ G₂ hdisj hacyc1 hacyc2 hdeg1 hdeg2 he1 hle hsum
  · exact hasRainbow2_symm (lemmaA_le G₂ G₁ hdisj.symm hacyc2 hacyc1 hdeg2 hdeg1 he2 (by omega) (by omega))

private lemma rainbow3_of_three_edges {V : Type*} {F : Fin 3 → SimpleGraph V}
    {u0 v0 u1 v1 u2 v2 : V}
    (h0 : (F 0).Adj u0 v0) (h1 : (F 1).Adj u1 v1) (h2 : (F 2).Adj u2 v2)
    (d01 : u0 ≠ u1 ∧ u0 ≠ v1 ∧ v0 ≠ u1 ∧ v0 ≠ v1)
    (d02 : u0 ≠ u2 ∧ u0 ≠ v2 ∧ v0 ≠ u2 ∧ v0 ≠ v2)
    (d12 : u1 ≠ u2 ∧ u1 ≠ v2 ∧ v1 ≠ u2 ∧ v1 ≠ v2) : HasRainbow3 F := by
  refine ⟨![u0, u1, u2], ![v0, v1, v2], fun i => ?_, fun i l hil => ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases l
    · exact (hil rfl).elim
    · exact ⟨d01.1, d01.2.1, d01.2.2.2⟩
    · exact ⟨d02.1, d02.2.1, d02.2.2.2⟩
    · exact ⟨d01.1.symm, d01.2.2.1.symm, d01.2.2.2.symm⟩
    · exact (hil rfl).elim
    · exact ⟨d12.1, d12.2.1, d12.2.2.2⟩
    · exact ⟨d02.1.symm, d02.2.2.1.symm, d02.2.2.2.symm⟩
    · exact ⟨d12.1.symm, d12.2.2.1.symm, d12.2.2.2.symm⟩
    · exact (hil rfl).elim

lemma rainbow3_extend {V : Type*} [DecidableEq V] {F : Fin 3 → SimpleGraph V}
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {u v : V} (hadj : (F i).Adj u v)
    (hm : HasRainbow2 (delVerts (F j) ({u, v} : Finset V)) (delVerts (F l) ({u, v} : Finset V))) :
    HasRainbow3 F := by
  obtain ⟨u1, v1, u2, v2, h1, h2, h12, h13, h14, h15⟩ := hm
  rw [delVerts_adj] at h1 h2
  rcases h1 with ⟨h1adj, hu1, hv1⟩
  rcases h2 with ⟨h2adj, hu2, hv2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu1 hv1 hu2 hv2
  let U : Fin 3 → V := fun k => if k = i then u else if k = j then u1 else u2
  let W : Fin 3 → V := fun k => if k = i then v else if k = j then v1 else v2
  have hUi : U i = u := if_pos rfl
  have hUj : U j = u1 := by simp [U, hij.symm]
  have hUl : U l = u2 := by simp [U, hil.symm, hjl.symm]
  have hWi : W i = v := if_pos rfl
  have hWj : W j = v1 := by simp [W, hij.symm]
  have hWl : W l = v2 := by simp [W, hil.symm, hjl.symm]
  have h3 : ∀ k : Fin 3, k = i ∨ k = j ∨ k = l := by omega
  refine ⟨U, W, fun k => ?_, fun a b hab => ?_⟩
  · rcases h3 k with rfl | rfl | rfl
    · rw [hUi, hWi]; exact hadj
    · rw [hUj, hWj]; exact h1adj
    · rw [hUl, hWl]; exact h2adj
  · rcases h3 a with rfl | rfl | rfl <;> rcases h3 b with rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    · rw [hUi, hUj, hWi, hWj]; exact ⟨Ne.symm hu1.1, Ne.symm hv1.1, Ne.symm hv1.2⟩
    · rw [hUi, hUl, hWi, hWl]; exact ⟨Ne.symm hu2.1, Ne.symm hv2.1, Ne.symm hv2.2⟩
    · rw [hUj, hUi, hWj, hWi]; exact ⟨hu1.1, hu1.2, hv1.2⟩
    · rw [hUj, hUl, hWj, hWl]; exact ⟨h12, h13, h15⟩
    · rw [hUl, hUi, hWl, hWi]; exact ⟨hu2.1, hu2.2, hv2.2⟩
    · rw [hUl, hUj, hWl, hWj]; exact ⟨h12.symm, h14.symm, h15.symm⟩

lemma fact1 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic)
    (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5)
    (hno : ¬ HasRainbow3 F)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {u v : V} (huv : (F i).Adj u v) :
    5 ≤ (F j).degree u + (F j).degree v + (F l).degree u + (F l).degree v := by
  by_contra hlt
  let Gj := delVerts (F j) {u, v}
  let Gl := delVerts (F l) {u, v}
  have hne : u ≠ v := huv.ne
  have hsum_pair : ∀ k : Fin 3, ∑ x ∈ ({u, v} : Finset V), (F k).degree x =
      (F k).degree u + (F k).degree v := fun k => Finset.sum_pair hne
  have hGj_card : 5 - ((F j).degree u + (F j).degree v) ≤ Gj.edgeFinset.card := by
    have := card_edgeFinset_delVerts_ge (F j) {u, v}
    rw [hcard j, hsum_pair j] at this
    exact this
  have hGl_card : 5 - ((F l).degree u + (F l).degree v) ≤ Gl.edgeFinset.card := by
    have := card_edgeFinset_delVerts_ge (F l) {u, v}
    rw [hcard l, hsum_pair l] at this
    exact this
  have hj_le : (F j).degree u + (F j).degree v ≤ 4 := by
    have := hdeg j u; have := hdeg j v; omega
  have hl_le : (F l).degree u + (F l).degree v ≤ 4 := by
    have := hdeg l u; have := hdeg l v; omega
  have hm := lemmaA Gj Gl
    ((hdisj j l hjl).mono (SimpleGraph.edgeSet_mono (delVerts_le _ _))
      (SimpleGraph.edgeSet_mono (delVerts_le _ _)))
    ((hacyc j).anti (delVerts_le _ _))
    ((hacyc l).anti (delVerts_le _ _))
    (fun x => (degree_le_of_le (delVerts_le _ _) x).trans (hdeg j x))
    (fun x => (degree_le_of_le (delVerts_le _ _) x).trans (hdeg l x))
    (by omega) (by omega) (by omega)
  exact hno (rainbow3_extend hij hil hjl huv hm)

private lemma lemma12_p3_force {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (X Z : Finset V) (hXZ : Disjoint X Z)
    (hbipB : ∀ u v, B.Adj u v → (u ∈ X ∧ v ∈ Z) ∨ (u ∈ Z ∧ v ∈ X))
    (hdegB : ∀ v, B.degree v ≤ 2) (hcardB : 2 ≤ B.edgeFinset.card)
    (hno : ¬ HasRainbow2 A B)
    {y x₁ x₂ : V} (hx12 : x₁ ≠ x₂) (hy : y ∈ X ∨ y ∈ Z)
    (hx1_opp : (y ∈ X → x₁ ∈ Z) ∧ (y ∈ Z → x₁ ∈ X))
    (hx2_opp : (y ∈ X → x₂ ∈ Z) ∧ (y ∈ Z → x₂ ∈ X))
    (hA1 : A.Adj y x₁) (hA2 : A.Adj y x₂) :
    ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ B.edgeFinset = {s(y, z₁), s(y, z₂)} ∧
      (y ∈ X → z₁ ∈ Z ∧ z₂ ∈ Z) ∧ (y ∈ Z → z₁ ∈ X ∧ z₂ ∈ X) := by
  have hhit : ∀ u v, B.Adj u v → u = y ∨ v = y := by
    intro u v huvB
    by_contra hne
    push Not at hne
    have h1 : x₁ = u ∨ x₁ = v := by
      by_contra hbad
      push Not at hbad
      exact hno ⟨y, x₁, u, v, hA1, huvB, hne.1.symm, hne.2.symm, hbad.1, hbad.2⟩
    have h2 : x₂ = u ∨ x₂ = v := by
      by_contra hbad
      push Not at hbad
      exact hno ⟨y, x₂, u, v, hA2, huvB, hne.1.symm, hne.2.symm, hbad.1, hbad.2⟩
    have hx_same : ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ (S = X ∨ S = Z) := by
      rcases hy with hyX | hyZ
      · refine ⟨Z, ?_, ?_, Or.inr rfl⟩
        · rcases h1 with rfl | h1
          · exact hx1_opp.1 hyX
          · rcases h2 with rfl | h2
            · exact hx2_opp.1 hyX
            · exact (hx12 (h1.trans h2.symm)).elim
        · rcases h1 with h1 | rfl
          · rcases h2 with h2 | rfl
            · exact (hx12 (h1.trans h2.symm)).elim
            · exact hx2_opp.1 hyX
          · exact hx1_opp.1 hyX
      · refine ⟨X, ?_, ?_, Or.inl rfl⟩
        · rcases h1 with rfl | h1
          · exact hx1_opp.2 hyZ
          · rcases h2 with rfl | h2
            · exact hx2_opp.2 hyZ
            · exact (hx12 (h1.trans h2.symm)).elim
        · rcases h1 with h1 | rfl
          · rcases h2 with h2 | rfl
            · exact (hx12 (h1.trans h2.symm)).elim
            · exact hx2_opp.2 hyZ
          · exact hx1_opp.2 hyZ
    rcases hx_same with ⟨S, huS, hvS, rfl | rfl⟩
    · rcases hbipB u v huvB with ⟨_, hvZ⟩ | ⟨huZ, _⟩
      · exact Finset.disjoint_left.mp hXZ hvS hvZ
      · exact Finset.disjoint_left.mp hXZ huS huZ
    · rcases hbipB u v huvB with ⟨huX, _⟩ | ⟨_, hvX⟩
      · exact Finset.disjoint_left.mp hXZ huX huS
      · exact Finset.disjoint_left.mp hXZ hvX hvS
  have hsub : B.edgeFinset ⊆ (B.neighborFinset y).image (fun z => s(y, z)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases hhit u v he with rfl | rfl
    · exact Finset.mem_image_of_mem _ ((B.mem_neighborFinset _ _).mpr he)
    · rw [Finset.mem_image]
      exact ⟨u, (B.mem_neighborFinset _ _).mpr he.symm, Sym2.eq_swap⟩
  have hdeg_ge : 2 ≤ (B.neighborFinset y).card := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have hdeg_eq : (B.neighborFinset y).card = 2 := by
    have := hdegB y
    rw [← B.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨z₁, z₂, hz12, hset⟩ := Finset.card_eq_two.mp hdeg_eq
  have hz1mem : z₁ ∈ B.neighborFinset y := by rw [hset]; simp
  have hz2mem : z₂ ∈ B.neighborFinset y := by rw [hset]; simp
  have hBz1 : B.Adj y z₁ := (B.mem_neighborFinset _ _).mp hz1mem
  have hBz2 : B.Adj y z₂ := (B.mem_neighborFinset _ _).mp hz2mem
  have hBeq : B.edgeFinset = {s(y, z₁), s(y, z₂)} := by
    ext e
    constructor
    · intro he
      have hmem := hsub he
      rw [Finset.mem_image] at hmem
      obtain ⟨w, hw, rfl⟩ := hmem
      rw [hset] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact SimpleGraph.mem_edgeFinset.mpr hBz1
      · exact SimpleGraph.mem_edgeFinset.mpr hBz2
  refine ⟨z₁, z₂, hz12, hBeq, fun hyX => ⟨?_, ?_⟩, fun hyZ => ⟨?_, ?_⟩⟩
  · rcases hbipB y z₁ hBz1 with ⟨_, hz⟩ | ⟨hyZ, _⟩
    · exact hz
    · exact (Finset.disjoint_left.mp hXZ hyX hyZ).elim
  · rcases hbipB y z₂ hBz2 with ⟨_, hz⟩ | ⟨hyZ, _⟩
    · exact hz
    · exact (Finset.disjoint_left.mp hXZ hyX hyZ).elim
  · rcases hbipB y z₁ hBz1 with ⟨hyX, _⟩ | ⟨_, hz⟩
    · exact (Finset.disjoint_left.mp hXZ hyX hyZ).elim
    · exact hz
  · rcases hbipB y z₂ hBz2 with ⟨hyX, _⟩ | ⟨_, hz⟩
    · exact (Finset.disjoint_left.mp hXZ hyX hyZ).elim
    · exact hz

lemma lemma12 {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (X Z : Finset V) (hXZ : Disjoint X Z)
    (hbipA : ∀ u v, A.Adj u v → (u ∈ X ∧ v ∈ Z) ∨ (u ∈ Z ∧ v ∈ X))
    (hbipB : ∀ u v, B.Adj u v → (u ∈ X ∧ v ∈ Z) ∨ (u ∈ Z ∧ v ∈ X))
    (hdisj : Disjoint A.edgeSet B.edgeSet)
    (hdegA : ∀ v, A.degree v ≤ 2) (hdegB : ∀ v, B.degree v ≤ 2)
    (hcardA : 2 ≤ A.edgeFinset.card) (hcardB : 2 ≤ B.edgeFinset.card)
    (hno : ¬ HasRainbow2 A B) :
    A.edgeFinset.card = 2 ∧ B.edgeFinset.card = 2 ∧
    ((∃ y x₁ x₂ z₁ z₂ : V, (y ∈ X ∨ y ∈ Z) ∧ x₁ ≠ x₂ ∧ z₁ ≠ z₂ ∧
        A.edgeFinset = {s(y, x₁), s(y, x₂)} ∧
        B.edgeFinset = {s(y, z₁), s(y, z₂)} ∧
        (y ∈ X → x₁ ∈ Z ∧ x₂ ∈ Z ∧ z₁ ∈ Z ∧ z₂ ∈ Z) ∧
        (y ∈ Z → x₁ ∈ X ∧ x₂ ∈ X ∧ z₁ ∈ X ∧ z₂ ∈ X)) ∨
     (∃ x₁ x₂ z₁ z₂ : V, x₁ ∈ X ∧ x₂ ∈ X ∧ z₁ ∈ Z ∧ z₂ ∈ Z ∧
        x₁ ≠ x₂ ∧ z₁ ≠ z₂ ∧
        A.edgeFinset = {s(x₁, z₁), s(x₂, z₂)} ∧
        B.edgeFinset = {s(x₁, z₂), s(x₂, z₁)})) := by
  by_cases hAp3 : ∃ y : V, 2 ≤ A.degree y
  · obtain ⟨y, hy2⟩ := hAp3
    have hyeq : (A.neighborFinset y).card = 2 := by
      have := hdegA y; rw [SimpleGraph.degree] at *; omega
    obtain ⟨x₁, x₂, hx12, hsetA⟩ := Finset.card_eq_two.mp hyeq
    have hx1mem : x₁ ∈ A.neighborFinset y := by rw [hsetA]; simp
    have hx2mem : x₂ ∈ A.neighborFinset y := by rw [hsetA]; simp
    have hAx1 : A.Adj y x₁ := (A.mem_neighborFinset _ _).mp hx1mem
    have hAx2 : A.Adj y x₂ := (A.mem_neighborFinset _ _).mp hx2mem
    have hyXZ : y ∈ X ∨ y ∈ Z := by
      rcases hbipA y x₁ hAx1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hx1_opp : (y ∈ X → x₁ ∈ Z) ∧ (y ∈ Z → x₁ ∈ X) := ⟨
      fun hyX => by rcases hbipA y x₁ hAx1 with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact (Finset.disjoint_left.mp hXZ hyX h).elim,
      fun hyZ => by rcases hbipA y x₁ hAx1 with ⟨h, _⟩ | ⟨_, h⟩; exact (Finset.disjoint_left.mp hXZ h hyZ).elim; exact h⟩
    have hx2_opp : (y ∈ X → x₂ ∈ Z) ∧ (y ∈ Z → x₂ ∈ X) := ⟨
      fun hyX => by rcases hbipA y x₂ hAx2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact (Finset.disjoint_left.mp hXZ hyX h).elim,
      fun hyZ => by rcases hbipA y x₂ hAx2 with ⟨h, _⟩ | ⟨_, h⟩; exact (Finset.disjoint_left.mp hXZ h hyZ).elim; exact h⟩
    obtain ⟨z₁, z₂, hz12, hBeq, hzX, hzZ⟩ :=
      lemma12_p3_force A B X Z hXZ hbipB hdegB hcardB hno hx12 hyXZ hx1_opp hx2_opp hAx1 hAx2
    have hBz1 : B.Adj y z₁ := SimpleGraph.mem_edgeFinset.mp (by rw [hBeq]; exact Finset.mem_insert_self _ _)
    have hBz2 : B.Adj y z₂ := SimpleGraph.mem_edgeFinset.mp (by rw [hBeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨x₁', x₂', hx12', hAeq, hx'X, hx'Z⟩ :=
      lemma12_p3_force B A X Z hXZ hbipA hdegA hcardA (fun h => hno (hasRainbow2_symm h))
        hz12 hyXZ ⟨fun h => (hzX h).1, fun h => (hzZ h).1⟩ ⟨fun h => (hzX h).2, fun h => (hzZ h).2⟩ hBz1 hBz2
    have hAx1' : A.Adj y x₁' := SimpleGraph.mem_edgeFinset.mp (by rw [hAeq]; exact Finset.mem_insert_self _ _)
    have hA_card : A.edgeFinset.card = 2 := by
      rw [hAeq, Finset.card_pair]
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact hx12' h
      · exact hAx1'.ne h2.symm
    have hB_card : B.edgeFinset.card = 2 := by
      rw [hBeq, Finset.card_pair]
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact hz12 h
      · exact hBz1.ne h2.symm
    refine ⟨hA_card, hB_card, Or.inl ⟨y, x₁', x₂', z₁, z₂, hyXZ, hx12', hz12, hAeq, hBeq,
      fun hyX => ⟨(hx'X hyX).1, (hx'X hyX).2, (hzX hyX).1, (hzX hyX).2⟩,
      fun hyZ => ⟨(hx'Z hyZ).1, (hx'Z hyZ).2, (hzZ hyZ).1, (hzZ hyZ).2⟩⟩⟩
  · push Not at hAp3
    have hA1 : ∀ v, A.degree v ≤ 1 := fun v => by have := hAp3 v; omega
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < A.edgeFinset.card)
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem he₁]; omega : 0 < (A.edgeFinset.erase e₁).card)
    have he21 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂).1
    have he₂' : e₂ ∈ A.edgeFinset := (Finset.mem_erase.mp he₂).2
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    rw [SimpleGraph.mem_edgeFinset] at he₁ he₂'
    have horient : ∀ u v, A.Adj u v → ∃ x z, x ∈ X ∧ z ∈ Z ∧ s(u, v) = s(x, z) := by
      intro u v huv
      rcases hbipA u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, v, hu, hv, rfl⟩
      · exact ⟨v, u, hv, hu, Sym2.eq_swap⟩
    obtain ⟨x₁, z₁, hx1, hz1, hs1⟩ := horient a b he₁
    obtain ⟨x₂, z₂, hx2, hz2, hs2⟩ := horient c d he₂'
    have hAx1z1 : A.Adj x₁ z₁ := SimpleGraph.mem_edgeFinset.mp (hs1 ▸ SimpleGraph.mem_edgeFinset.mpr he₁)
    have hAx2z2 : A.Adj x₂ z₂ := SimpleGraph.mem_edgeFinset.mp (hs2 ▸ SimpleGraph.mem_edgeFinset.mpr he₂')
    have hs12 : s(x₁, z₁) ≠ s(x₂, z₂) := by rw [← hs1, ← hs2]; exact he21.symm
    have hx12 : x₁ ≠ x₂ := by
      intro h; subst h
      have hz12 : z₁ ≠ z₂ := fun hz => hs12 (by rw [hz])
      have h2 : 2 ≤ A.degree x₁ := by
        have hsub : ({z₁, z₂} : Finset V) ⊆ A.neighborFinset x₁ := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (A.mem_neighborFinset _ _).mpr hAx1z1
          · exact (A.mem_neighborFinset _ _).mpr hAx2z2
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hz12, ← SimpleGraph.degree] at this
        exact this
      have := hA1 x₁; omega
    have hz12 : z₁ ≠ z₂ := by
      intro h; subst h
      have h2 : 2 ≤ A.degree z₁ := by
        have hsub : ({x₁, x₂} : Finset V) ⊆ A.neighborFinset z₁ := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (A.mem_neighborFinset _ _).mpr hAx1z1.symm
          · exact (A.mem_neighborFinset _ _).mpr hAx2z2.symm
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hx12, ← SimpleGraph.degree] at this
        exact this
      have := hA1 z₁; omega
    have hBsub : B.edgeFinset ⊆ {s(x₁, z₂), s(x₂, z₁)} := by
      intro e heB
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at heB
      have hhit1 : u = x₁ ∨ u = z₁ ∨ v = x₁ ∨ v = z₁ := by
        by_contra hbad; push Not at hbad
        exact hno ⟨x₁, z₁, u, v, hAx1z1, heB, hbad.1.symm, hbad.2.2.1.symm, hbad.2.1.symm, hbad.2.2.2.symm⟩
      have hhit2 : u = x₂ ∨ u = z₂ ∨ v = x₂ ∨ v = z₂ := by
        by_contra hbad; push Not at hbad
        exact hno ⟨x₂, z₂, u, v, hAx2z2, heB, hbad.1.symm, hbad.2.2.1.symm, hbad.2.1.symm, hbad.2.2.2.symm⟩
      have hnot1 : s(u, v) ≠ s(x₁, z₁) := fun h =>
        Set.disjoint_left.mp hdisj (h ▸ A.mem_edgeSet.mpr hAx1z1) (B.mem_edgeSet.mpr heB)
      have hnot2 : s(u, v) ≠ s(x₂, z₂) := fun h =>
        Set.disjoint_left.mp hdisj (h ▸ A.mem_edgeSet.mpr hAx2z2) (B.mem_edgeSet.mpr heB)
      have hx1z2_ne : x₁ ≠ z₂ := fun h => Finset.disjoint_left.mp hXZ hx1 (h ▸ hz2)
      have hx2z1_ne : x₂ ≠ z₁ := fun h => Finset.disjoint_left.mp hXZ hx2 (h ▸ hz1)
      have hsame_X : ∀ a b : V, B.Adj a b → a ∈ X → b ∈ X → False := fun a b hab haX hbX => by
        rcases hbipB a b hab with ⟨_, hbZ⟩ | ⟨haZ, _⟩
        · exact Finset.disjoint_left.mp hXZ hbX hbZ
        · exact Finset.disjoint_left.mp hXZ haX haZ
      have hsame_Z : ∀ a b : V, B.Adj a b → a ∈ Z → b ∈ Z → False := fun a b hab haZ hbZ => by
        rcases hbipB a b hab with ⟨haX, _⟩ | ⟨_, hbX⟩
        · exact Finset.disjoint_left.mp hXZ haX haZ
        · exact Finset.disjoint_left.mp hXZ hbX hbZ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hhit1 with h1 | h1 | h1 | h1 <;> rcases hhit2 with h2 | h2 | h2 | h2
      · exact (hx12 (h1.symm.trans h2)).elim
      · exact (hx1z2_ne (h1.symm.trans h2)).elim
      · exact (hsame_X u v heB (h1 ▸ hx1) (h2 ▸ hx2)).elim
      · rw [h1, h2]; exact Or.inl rfl
      · exact (hx2z1_ne (h1.symm.trans h2).symm).elim
      · exact (hz12 (h1.symm.trans h2)).elim
      · rw [h1, h2]; exact Or.inr Sym2.eq_swap
      · exact (hsame_Z u v heB (h1 ▸ hz1) (h2 ▸ hz2)).elim
      · exact (hsame_X u v heB (h2 ▸ hx2) (h1 ▸ hx1)).elim
      · rw [h1, h2]; exact Or.inl Sym2.eq_swap
      · exact (hx12 (h1.symm.trans h2)).elim
      · exact (hx1z2_ne (h1.symm.trans h2)).elim
      · rw [h1, h2]; exact Or.inr rfl
      · exact (hsame_Z u v heB (h2 ▸ hz2) (h1 ▸ hz1)).elim
      · exact (hx2z1_ne (h1.symm.trans h2).symm).elim
      · exact (hz12 (h1.symm.trans h2)).elim
    have hB_card : B.edgeFinset.card = 2 := by
      have := (Finset.card_le_card hBsub).trans Finset.card_le_two
      omega
    have hBeq : B.edgeFinset = {s(x₁, z₂), s(x₂, z₁)} := by
      apply Finset.eq_of_subset_of_card_le hBsub
      rw [hB_card]
      exact Finset.card_le_two
    have hBx1z2 : B.Adj x₁ z₂ := SimpleGraph.mem_edgeFinset.mp (by rw [hBeq]; exact Finset.mem_insert_self _ _)
    have hBx2z1 : B.Adj x₂ z₁ := SimpleGraph.mem_edgeFinset.mp (by rw [hBeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hAsub : A.edgeFinset ⊆ {s(x₁, z₁), s(x₂, z₂)} := by
      intro e heA
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at heA
      have hhit1 : u = x₁ ∨ u = z₂ ∨ v = x₁ ∨ v = z₂ := by
        by_contra hbad; push Not at hbad
        exact hno ⟨u, v, x₁, z₂, heA, hBx1z2, hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2⟩
      have hhit2 : u = x₂ ∨ u = z₁ ∨ v = x₂ ∨ v = z₁ := by
        by_contra hbad; push Not at hbad
        exact hno ⟨u, v, x₂, z₁, heA, hBx2z1, hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2⟩
      have hsame_X : ∀ p q : V, A.Adj p q → p ∈ X → q ∈ X → False := fun p q hpq hpX hqX => by
        rcases hbipA p q hpq with ⟨_, hqZ⟩ | ⟨hpZ, _⟩
        · exact Finset.disjoint_left.mp hXZ hqX hqZ
        · exact Finset.disjoint_left.mp hXZ hpX hpZ
      have hsame_Z : ∀ p q : V, A.Adj p q → p ∈ Z → q ∈ Z → False := fun p q hpq hpZ hqZ => by
        rcases hbipA p q hpq with ⟨hpX, _⟩ | ⟨_, hqX⟩
        · exact Finset.disjoint_left.mp hXZ hpX hpZ
        · exact Finset.disjoint_left.mp hXZ hqX hqZ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hhit1 with h1 | h1 | h1 | h1 <;> rcases hhit2 with h2 | h2 | h2 | h2
      · exact (hx12 (h1.symm.trans h2)).elim
      · exact (hAx1z1.ne (h1.symm.trans h2)).elim
      · exact (hsame_X u v heA (h1 ▸ hx1) (h2 ▸ hx2)).elim
      · rw [h1, h2]; exact Or.inl rfl
      · exact (hAx2z2.ne (h1.symm.trans h2).symm).elim
      · exact (hz12 (h1.symm.trans h2).symm).elim
      · rw [h1, h2]; exact Or.inr Sym2.eq_swap
      · exact (hsame_Z u v heA (h1 ▸ hz2) (h2 ▸ hz1)).elim
      · exact (hsame_X u v heA (h2 ▸ hx2) (h1 ▸ hx1)).elim
      · rw [h1, h2]; exact Or.inl Sym2.eq_swap
      · exact (hx12 (h1.symm.trans h2)).elim
      · exact (hAx1z1.ne (h1.symm.trans h2)).elim
      · rw [h1, h2]; exact Or.inr rfl
      · exact (hsame_Z u v heA (h2 ▸ hz1) (h1 ▸ hz2)).elim
      · exact (hAx2z2.ne (h1.symm.trans h2).symm).elim
      · exact (hz12 (h1.symm.trans h2).symm).elim
    have hA_card : A.edgeFinset.card = 2 := by
      have := (Finset.card_le_card hAsub).trans Finset.card_le_two
      omega
    have hAeq : A.edgeFinset = {s(x₁, z₁), s(x₂, z₂)} := by
      apply Finset.eq_of_subset_of_card_le hAsub
      rw [hA_card]
      exact Finset.card_le_two
    exact ⟨hA_card, hB_card, Or.inr ⟨x₁, x₂, z₁, z₂, hx1, hx2, hz1, hz2, hx12, hz12, hAeq, hBeq⟩⟩

-- ============================================================
-- Section 2: Classification of 5-edge acyclic Delta <= 2 graphs & Step 1
-- ============================================================

def pathEdges {V : Type*} : List V → List (Sym2 V)
  | a :: b :: t => s(a, b) :: pathEdges (b :: t)
  | _ => []

lemma pathEdges_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), pathEdges p.support = p.edges
  | _, _, .nil => rfl
  | _, _, .cons _ .nil => rfl
  | _, _, .cons hadj (.cons hadj2 t2) => by
    have ih := pathEdges_walk (Walk.cons hadj2 t2)
    simpa [pathEdges, Walk.support_cons, Walk.edges_cons] using ih

def walkLe {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G) :
    ∀ {u v : V}, G'.Walk u v → G.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hle h) (walkLe hle t)

lemma walkLe_support {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G) :
    ∀ {u v : V} (q : G'.Walk u v), (walkLe hle q).support = q.support
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [walkLe, Walk.support_cons, walkLe_support hle t]

lemma walkLe_length {V : Type*} {G' G : SimpleGraph V} (hle : G' ≤ G) :
    ∀ {u v : V} (q : G'.Walk u v), (walkLe hle q).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [walkLe, Walk.length_cons, walkLe_length hle t]

lemma walk_mem_edges_snd {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), ¬ p.Nil → s(a, p.snd) ∈ p.edges
  | _, _, .nil, h => (h .nil).elim
  | _, _, .cons _ _, _ => by simp [Walk.edges_cons]

lemma walk_mem_edges_penultimate {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), ¬ p.Nil → s(p.penultimate, b) ∈ p.edges
  | _, _, .nil, h => (h .nil).elim
  | _, _, .cons _ .nil, _ => by simp [Walk.penultimate, Walk.edges_cons]
  | _, _, .cons _ (.cons h2 t2), _ => by
    have ih := walk_mem_edges_penultimate (Walk.cons h2 t2) (by simp)
    rw [Walk.edges_cons]
    exact List.mem_cons_of_mem _ ih

lemma walk_interior_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    {a b x : V} (p : G.Walk a b) (hp : p.IsPath)
    (hx : x ∈ p.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∀ y, G.Adj x y → s(x, y) ∈ p.edges := by
  classical
  obtain ⟨q1, q2, _, _, rfl⟩ := hp.mem_support_iff_exists_append.mp hx
  have h1nil : ¬ q1.Nil := fun hn => hxa hn.eq.symm
  have h2nil : ¬ q2.Nil := fun hn => hxb hn.eq
  have hadj1 : G.Adj x q1.penultimate := (q1.adj_penultimate h1nil).symm
  have hadj2 : G.Adj x q2.snd := q2.adj_snd h2nil
  have hne : q1.penultimate ≠ q2.snd := by
    have hdisj := hp.disjoint_support_of_append h2nil
    intro heq
    have hp1 : q1.penultimate ∈ q1.support := q1.getVert_mem_support (q1.length - 1)
    have hp2 : q2.snd ∈ q2.tail.support := by
      rw [Walk.support_tail_of_not_nil q2 h2nil]
      exact q2.snd_mem_tail_support h2nil
    rw [heq] at hp1
    exact hdisj hp1 hp2
  have hsub : ({q1.penultimate, q2.snd} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hadj1
    · exact (G.mem_neighborFinset _ _).mpr hadj2
  have hcard : (G.neighborFinset x).card = 2 := by
    have h2 : 2 ≤ (G.neighborFinset x).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    have hd := hdeg x
    rw [← G.card_neighborFinset_eq_degree] at hd
    omega
  have heq : G.neighborFinset x = {q1.penultimate, q2.snd} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm
  intro y hy
  have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hy
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at hy_mem
  rw [Walk.edges_append, List.mem_append]
  rcases hy_mem with rfl | rfl
  · exact Or.inl (by simpa [Sym2.eq_swap] using walk_mem_edges_penultimate q1 h1nil)
  · exact Or.inr (walk_mem_edges_snd q2 h2nil)

private lemma longest_path_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : 1 ≤ G.edgeFinset.card) :
    ∃ (k : ℕ) (a b : V) (p : G.Walk a b),
      1 ≤ k ∧ p.IsPath ∧ p.length = k ∧
      ∀ u v : V, ∀ q : G.Walk u v, q.IsPath → q.length ≤ k := by
  classical
  let lengths : Finset ℕ :=
    (Finset.range (Fintype.card V + 1)).filter fun len =>
      ∃ a b : V, ∃ p : G.Walk a b, p.IsPath ∧ p.length = len
  have h1_mem : 1 ∈ lengths := by
    obtain ⟨u, v, huv⟩ := exists_adj_of_one_le_card G he
    let p : G.Walk u v := Walk.cons huv .nil
    have hp : p.IsPath := by simp [p, Walk.isPath_def, huv.ne]
    have hlen_card : p.support.length ≤ Fintype.card V :=
      hp.support_nodup.length_le_card
    have hsup : p.support.length = 2 := by simp [p]
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, u, v, p, hp, rfl⟩
  let k := lengths.max' ⟨1, h1_mem⟩
  have hk_mem : k ∈ lengths := Finset.max'_mem lengths ⟨1, h1_mem⟩
  have hk_ge1 : 1 ≤ k := Finset.le_max' lengths 1 h1_mem
  obtain ⟨_, a, b, p, hp, hplen⟩ := Finset.mem_filter.mp hk_mem
  have hmax : ∀ u v : V, ∀ q : G.Walk u v, q.IsPath → q.length ≤ k := by
    intro u v q hq
    have hsup : q.support.length ≤ Fintype.card V := hq.support_nodup.length_le_card
    have hlsup := q.length_support
    have hqmem : q.length ∈ lengths := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, u, v, q, hq, rfl⟩
    exact Finset.le_max' lengths q.length hqmem
  exact ⟨k, a, b, p, hk_ge1, hp, hplen, hmax⟩

lemma extract_longest_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hdeg : ∀ v, G.degree v ≤ 2)
    (he : 1 ≤ G.edgeFinset.card) :
    ∃ (k : ℕ) (L : List V),
      let G' := delVerts G L.toFinset
      1 ≤ k ∧ k ≤ G.edgeFinset.card ∧
      L.length = k + 1 ∧ L.Nodup ∧
      G' ≤ G ∧ G'.IsAcyclic ∧ (∀ v, G'.degree v ≤ 2) ∧
      G'.edgeFinset.card + k = G.edgeFinset.card ∧
      (∀ x ∈ L, G'.degree x = 0) ∧
      (∀ u v : V, ∀ q : G'.Walk u v, q.IsPath → q.length ≤ k) ∧
      (∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length = k) ∧
      G.edgeFinset = G'.edgeFinset ∪ (pathEdges L).toFinset ∧
      Disjoint G'.edgeFinset (pathEdges L).toFinset := by
  obtain ⟨k, a, b, p, hk_ge1, hp, hplen, hmax⟩ := longest_path_exists G he
  let S : Finset V := p.support.toFinset
  let G' : SimpleGraph V := delVerts G S
  have hG'le : G' ≤ G := delVerts_le G S
  have hp_nil : ¬ p.Nil := fun hn => by
    have : p.length = 0 := Walk.length_eq_zero_iff.mpr hn
    omega
  have hedge_touch : ∀ x y : V, G.Adj x y → x ∈ p.support → s(x, y) ∈ p.edges := by
    intro x y hadj hx
    by_cases hxa : x = a
    · subst hxa
      by_cases hy : y ∈ p.support
      · have hysnd := hacyc.eq_snd_of_adj_start hp hadj hy
        rw [hysnd]
        exact walk_mem_edges_snd p hp_nil
      · have hp2 : (Walk.cons hadj.symm p).IsPath := hp.cons hy
        have hlen2 := hmax y b (Walk.cons hadj.symm p) hp2
        rw [Walk.length_cons, hplen] at hlen2
        omega
    · by_cases hxb : x = b
      · subst hxb
        by_cases hy : y ∈ p.support
        · have hypen := hacyc.eq_penultimate_of_adj_end hp hadj hy
          rw [hypen]
          simpa [Sym2.eq_swap] using walk_mem_edges_penultimate p hp_nil
        · have hp2 : (p.concat hadj).IsPath := hp.concat hy hadj
          have hlen2 := hmax a y (p.concat hadj) hp2
          rw [Walk.length_concat, hplen] at hlen2
          omega
      · exact walk_interior_neighbors G hdeg p hp hx hxa hxb y hadj
  have hG_part : G.edgeFinset = G'.edgeFinset ∪ p.edges.toFinset := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset]
    simp only [G', delVerts_adj, S, List.mem_toFinset]
    constructor
    · intro hxy
      by_cases hx : x ∈ p.support
      · exact Or.inr (hedge_touch x y hxy hx)
      · by_cases hy : y ∈ p.support
        · exact Or.inr (by simpa [Sym2.eq_swap] using hedge_touch y x hxy.symm hy)
        · exact Or.inl ⟨hxy, hx, hy⟩
    · rintro (⟨hxy, _, _⟩ | hmem)
      · exact hxy
      · exact p.adj_of_mem_edges hmem
  have hG_disj : Disjoint G'.edgeFinset p.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e heG' hep
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG'
    simp only [G', delVerts_adj, S, List.mem_toFinset] at heG'
    rw [List.mem_toFinset] at hep
    exact heG'.2.1 (p.fst_mem_support_of_mem_edges hep)
  have hpe_card : p.edges.toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges, hplen]
  have hcard_sum : G'.edgeFinset.card + k = G.edgeFinset.card := by
    rw [hG_part, Finset.card_union_of_disjoint hG_disj, hpe_card]
  have hL_len : p.support.length = k + 1 := by rw [p.length_support, hplen]
  have hG'_deg_zero : ∀ x ∈ p.support, G'.degree x = 0 := by
    intro x hx
    rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [G'.mem_neighborFinset] at hy
    simp only [G', delVerts_adj, S, List.mem_toFinset] at hy
    exact hy.2.1 hx
  have hG'_max : ∀ u v : V, ∀ q : G'.Walk u v, q.IsPath → q.length ≤ k := by
    intro u v q hq
    let qG := walkLe hG'le q
    have hqG : qG.IsPath := by
      rw [Walk.isPath_def, walkLe_support]
      exact hq.support_nodup
    have hlen := hmax u v qG hqG
    rwa [walkLe_length] at hlen
  refine ⟨k, p.support, hk_ge1, by omega, hL_len, hp.support_nodup, hG'le,
    hacyc.anti hG'le, fun v => (degree_le_of_le hG'le v).trans (hdeg v),
    hcard_sum, hG'_deg_zero, hG'_max, ⟨a, b, p, hp, hplen⟩, ?_, ?_⟩
  · rw [pathEdges_walk p]; exact hG_part
  · rw [pathEdges_walk p]; exact hG_disj

def Is5P2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ e : Fin 10 ↪ V, G.edgeFinset = {s(e 0, e 1), s(e 2, e 3), s(e 4, e 5), s(e 6, e 7), s(e 8, e 9)}

def IsP3_3P2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ e : Fin 9 ↪ V, G.edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 3, e 4), s(e 5, e 6), s(e 7, e 8)}

def IsP4_2P2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ e : Fin 8 ↪ V, G.edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 4, e 5), s(e 6, e 7)}

def Is2P3_P2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ e : Fin 8 ↪ V, G.edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 3, e 4), s(e 4, e 5), s(e 6, e 7)}

def IsP4_P3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ e : Fin 7 ↪ V, G.edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 4, e 5), s(e 5, e 6)}

def IsP5_P2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ e : Fin 7 ↪ V, G.edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 3, e 4), s(e 5, e 6)}

def IsP6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ e : Fin 6 ↪ V, G.edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 3, e 4), s(e 4, e 5)}

def IsCore4Type {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Is2P3_P2 G ∨ IsP4_P3 G ∨ IsP5_P2 G ∨ IsP6 G

private lemma list_emb {V : Type*} (L : List V) (hnodup : L.Nodup) {m : ℕ} (hlen : L.length = m) :
    ∃ e : Fin m ↪ V, ∀ i : Fin m, e i = L[i.val]'(by omega) := by
  refine ⟨⟨fun i => L[i.val]'(by omega), fun i j h => ?_⟩, fun _ => rfl⟩
  have hi := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h
  exact Fin.ext (Fin.mk.inj hi)

private lemma nodup_disj_append {V : Type*} {L₁ L₂ : List V}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hd : ∀ x ∈ L₁, x ∉ L₂) :
    (L₁ ++ L₂).Nodup := by
  rw [List.nodup_append]
  exact ⟨h1, h2, fun x hx1 y hy2 heq => hd x hx1 (heq ▸ hy2)⟩

private lemma mem_pathEdges_endpoints_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (L : List V), 2 ≤ L.length →
      (∀ e ∈ (pathEdges L).toFinset, e ∈ G.edgeFinset) →
      ∀ x ∈ L, 1 ≤ G.degree x := by
  intro L hlen hsub x hx
  have hex : ∃ y, s(x, y) ∈ pathEdges L := by
    induction L with
    | nil => simp at hlen
    | cons a t ih =>
      cases t with
      | nil => simp at hlen
      | cons b t2 =>
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx_t
        · exact ⟨b, by simp [pathEdges]⟩
        · cases t2 with
          | nil =>
            simp only [List.mem_singleton] at hx_t
            subst hx_t
            exact ⟨a, by simp [pathEdges, Sym2.eq_swap]⟩
          | cons c t3 =>
            have ih' := ih (by simp) (fun e he => hsub e (by
              simp only [List.mem_toFinset, pathEdges] at he ⊢
              exact List.mem_cons_of_mem _ he)) hx_t
            obtain ⟨y, hy⟩ := ih'
            exact ⟨y, by simp only [pathEdges]; exact List.mem_cons_of_mem _ hy⟩
  obtain ⟨y, hy⟩ := hex
  have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hsub _ (List.mem_toFinset.mpr hy))
  have hmem : y ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hadj
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨y, hmem⟩

def pairEdges {V : Type*} : List V → List (Sym2 V)
  | a :: b :: t => s(a, b) :: pairEdges t
  | _ => []

private lemma deg_le_one_of_max_path_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hmax : ∀ u v : V, ∀ q : H.Walk u v, q.IsPath → q.length ≤ 1) :
    ∀ v, H.degree v ≤ 1 := by
  intro v
  by_contra hlt
  have h2 : 2 ≤ (H.neighborFinset v).card := by
    rw [H.card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  have hxv : H.Adj x v := ((H.mem_neighborFinset _ _).mp hx).symm
  have hvy : H.Adj v y := (H.mem_neighborFinset _ _).mp hy
  let q : H.Walk x y := Walk.cons hxv (Walk.cons hvy .nil)
  have hq : q.IsPath := by
    simp [q, Walk.isPath_def, hxv.ne, hvy.ne, hxy]
  have := hmax x y q hq
  simp [q] at this

private lemma matching_of_deg_le_one {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (c : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ 1) → H.edgeFinset.card = c →
      ∃ L : List V, L.length = 2 * c ∧ L.Nodup ∧
        (∀ x ∈ L, 1 ≤ H.degree x) ∧ H.edgeFinset = (pairEdges L).toFinset
  | 0, H, _, _, hcard => by
    have h0 : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h, by simp [pairEdges, h0]⟩
  | c + 1, H, _, hdeg, hcard => by
    obtain ⟨u, v, huv⟩ := exists_adj_of_one_le_card H (by omega)
    let H' : SimpleGraph V := delVerts H ({u, v} : Finset V)
    have hH'le : H' ≤ H := delVerts_le H {u, v}
    have hdeg_eq1 : ∀ x y y' : V, H.Adj x y → H.Adj x y' → y = y' := by
      intro x y y' h1 h2
      by_contra hne
      have hsub : ({y, y'} : Finset V) ⊆ H.neighborFinset x := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (H.mem_neighborFinset _ _).mpr h1
        · exact (H.mem_neighborFinset _ _).mpr h2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, H.card_neighborFinset_eq_degree] at this
      have := hdeg x; omega
    have hpart : H.edgeFinset = insert s(u, v) H'.edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        Finset.mem_singleton, H', delVerts_adj, not_or]
      constructor
      · intro hab
        by_cases ha : a = u
        · rw [ha] at hab; left; rw [ha, hdeg_eq1 u b v hab huv]
        · by_cases ha2 : a = v
          · rw [ha2] at hab; left; rw [ha2, hdeg_eq1 v b u hab huv.symm, Sym2.eq_swap]
          · by_cases hb : b = u
            · rw [hb] at hab; left; rw [hb, hdeg_eq1 u a v hab.symm huv, Sym2.eq_swap]
            · by_cases hb2 : b = v
              · rw [hb2] at hab; left; rw [hb2, hdeg_eq1 v a u hab.symm huv.symm]
              · exact Or.inr ⟨hab, ⟨ha, ha2⟩, ⟨hb, hb2⟩⟩
      · rintro (heq | ⟨hab, _, _⟩)
        · rw [← H.mem_edgeSet, heq]; exact huv
        · exact hab
    have hnot : s(u, v) ∉ H'.edgeFinset := by
      simp [H', SimpleGraph.mem_edgeFinset, delVerts_adj]
    have hH'card : H'.edgeFinset.card = c := by
      rw [hpart, Finset.card_insert_of_notMem hnot] at hcard; omega
    obtain ⟨L', hL'len, hL'nd, hL'deg, hL'eq⟩ :=
      matching_of_deg_le_one c H' (fun x => (degree_le_of_le hH'le x).trans (hdeg x)) hH'card
    have hu_zero : H'.degree u = 0 := by
      rw [← H'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy; rw [H'.mem_neighborFinset, delVerts_adj] at hy; exact hy.2.1 (by simp)
    have hv_zero : H'.degree v = 0 := by
      rw [← H'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy; rw [H'.mem_neighborFinset, delVerts_adj] at hy; exact hy.2.1 (by simp)
    have hu_not : u ∉ L' := fun h => by have := hL'deg u h; omega
    have hv_not : v ∉ L' := fun h => by have := hL'deg v h; omega
    refine ⟨u :: v :: L', by simp [hL'len]; omega,
      List.nodup_cons.mpr ⟨by simp [huv.ne, hu_not], List.nodup_cons.mpr ⟨hv_not, hL'nd⟩⟩,
      fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset _ _).mpr huv⟩
      · rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset _ _).mpr huv.symm⟩
      · exact (hL'deg x hx').trans (degree_le_of_le hH'le x)
    · rw [hpart, hL'eq]
      simp [pairEdges]

lemma classify5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hdeg : ∀ v, G.degree v ≤ 2)
    (hcard : G.edgeFinset.card = 5) :
    Is5P2 G ∨ IsP3_3P2 G ∨ IsP4_2P2 G ∨ IsCore4Type G := by
  have hdeg_pos : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (L₀ L : List V),
      2 ≤ L.length → (∀ x ∈ L₀, H.degree x = 0) →
      (∀ e ∈ (pathEdges L).toFinset, e ∈ H.edgeFinset) →
      ∀ x ∈ L₀, x ∉ L := by
    intro H _ L₀ L hlen h0 hsub x hx0 hxL
    have := mem_pathEdges_endpoints_adj H L hlen hsub x hxL
    have := h0 x hx0
    omega
  obtain ⟨k₁, L₁, hk1_ge, _, hL1_len, hL1_nd, hG1_le, hG1_ac, hG1_deg, hG1_card,
    hG1_zero, hG1_max, _, hG1_part, _⟩ := extract_longest_path G hacyc hdeg (by omega)
  have hk1_le : k₁ ≤ 5 := by omega
  by_cases c5 : k₁ = 5
  · subst c5
    have hG1_0 : (delVerts G L₁.toFinset).edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hG1_0, Finset.empty_union] at hG1_part
    rcases L₁ with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hL1_len
    obtain ⟨e, he⟩ := list_emb [v0, v1, v2, v3, v4, v5] hL1_nd (m := 6) (by simp)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, ?_⟩)))))
    rw [hG1_part]
    have h0 : e 0 = v0 := by simpa using he 0
    have h1 : e 1 = v1 := by simpa using he 1
    have h2 : e 2 = v2 := by simpa using he 2
    have h3 : e 3 = v3 := by simpa using he 3
    have h4 : e 4 = v4 := by simpa using he 4
    have h5 : e 5 = v5 := by simpa using he 5
    ext x
    simp only [pathEdges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_insert, Finset.mem_singleton, h0, h1, h2, h3, h4, h5]
  · by_cases c4 : k₁ = 4
    · subst c4
      have hG1_1 : (delVerts G L₁.toFinset).edgeFinset.card = 1 := by omega
      obtain ⟨k₂, L₂, hk2_ge, hk2_le, hL2_len, hL2_nd, _, _, _, hG2_card, _, _, _, hG2_part, _⟩ :=
        extract_longest_path (delVerts G L₁.toFinset) hG1_ac hG1_deg (by omega)
      have hk2_eq : k₂ = 1 := by omega
      subst hk2_eq
      have hG2_0 : (delVerts (delVerts G L₁.toFinset) L₂.toFinset).edgeFinset = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      rw [hG2_0, Finset.empty_union] at hG2_part
      have hdisj12 : ∀ x ∈ L₁, x ∉ L₂ := hdeg_pos (delVerts G L₁.toFinset) L₁ L₂ (by omega) hG1_zero (by
        intro e he; rw [hG2_part]; exact he)
      have hnd12 : (L₁ ++ L₂).Nodup := nodup_disj_append hL1_nd hL2_nd hdisj12
      rcases L₁ with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> simp at hL1_len
      rcases L₂ with _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩ <;> simp at hL2_len
      obtain ⟨e, he⟩ := list_emb [v0, v1, v2, v3, v4, v5, v6] hnd12 (m := 7) (by simp)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩)))))
      rw [hG1_part, hG2_part]
      have h0 : e 0 = v0 := by simpa using he 0
      have h1 : e 1 = v1 := by simpa using he 1
      have h2 : e 2 = v2 := by simpa using he 2
      have h3 : e 3 = v3 := by simpa using he 3
      have h4 : e 4 = v4 := by simpa using he 4
      have h5 : e 5 = v5 := by simpa using he 5
      have h6 : e 6 = v6 := by simpa using he 6
      ext x
      simp only [pathEdges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, h0, h1, h2, h3, h4, h5, h6]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
    · by_cases c3 : k₁ = 3
      · subst c3
        have hG1_2 : (delVerts G L₁.toFinset).edgeFinset.card = 2 := by omega
        obtain ⟨k₂, L₂, hk2_ge, hk2_le, hL2_len, hL2_nd, _, hG2_ac, hG2_deg, hG2_card,
          hG2_zero, _, _, hG2_part, _⟩ :=
          extract_longest_path (delVerts G L₁.toFinset) hG1_ac hG1_deg (by omega)
        have hdisj12 : ∀ x ∈ L₁, x ∉ L₂ := hdeg_pos (delVerts G L₁.toFinset) L₁ L₂ (by omega) hG1_zero (by
          intro e he; rw [hG2_part]; exact Finset.mem_union_right _ he)
        by_cases c32 : k₂ = 2
        · subst c32
          have hG2_0 : (delVerts (delVerts G L₁.toFinset) L₂.toFinset).edgeFinset = ∅ :=
            Finset.card_eq_zero.mp (by omega)
          rw [hG2_0, Finset.empty_union] at hG2_part
          have hnd12 : (L₁ ++ L₂).Nodup := nodup_disj_append hL1_nd hL2_nd hdisj12
          rcases L₁ with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hL1_len
          rcases L₂ with _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩ <;> simp at hL2_len
          obtain ⟨e, he⟩ := list_emb [v0, v1, v2, v3, v4, v5, v6] hnd12 (m := 7) (by simp)
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩))))
          rw [hG1_part, hG2_part]
          have h0 : e 0 = v0 := by simpa using he 0
          have h1 : e 1 = v1 := by simpa using he 1
          have h2 : e 2 = v2 := by simpa using he 2
          have h3 : e 3 = v3 := by simpa using he 3
          have h4 : e 4 = v4 := by simpa using he 4
          have h5 : e 5 = v5 := by simpa using he 5
          have h6 : e 6 = v6 := by simpa using he 6
          ext x
          simp only [pathEdges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, h0, h1, h2, h3, h4, h5, h6, or_assoc]
          constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
        · have hk2_eq : k₂ = 1 := by omega
          subst hk2_eq
          have hG2_1 : (delVerts (delVerts G L₁.toFinset) L₂.toFinset).edgeFinset.card = 1 := by omega
          obtain ⟨k₃, L₃, hk3_ge, hk3_le, hL3_len, hL3_nd, _, _, _, hG3_card, _, _, _, hG3_part, _⟩ :=
            extract_longest_path (delVerts (delVerts G L₁.toFinset) L₂.toFinset) hG2_ac hG2_deg (by omega)
          have hk3_eq : k₃ = 1 := by omega
          subst hk3_eq
          have hG3_0 : (delVerts (delVerts (delVerts G L₁.toFinset) L₂.toFinset) L₃.toFinset).edgeFinset = ∅ :=
            Finset.card_eq_zero.mp (by omega)
          rw [hG3_0, Finset.empty_union] at hG3_part
          have hdisj13 : ∀ x ∈ L₁, x ∉ L₃ := hdeg_pos (delVerts G L₁.toFinset) L₁ L₃ (by omega) hG1_zero (by
            intro e he; rw [hG2_part, hG3_part]; exact Finset.mem_union_left _ he)
          have hdisj23 : ∀ x ∈ L₂, x ∉ L₃ := hdeg_pos (delVerts (delVerts G L₁.toFinset) L₂.toFinset)
            L₂ L₃ (by omega) hG2_zero (by intro e he; rw [hG3_part]; exact he)
          have hnd123 : (L₁ ++ L₂ ++ L₃).Nodup := by
            refine nodup_disj_append (nodup_disj_append hL1_nd hL2_nd hdisj12) hL3_nd ?_
            intro x hx; rw [List.mem_append] at hx
            rcases hx with hx1 | hx2
            · exact hdisj13 x hx1
            · exact hdisj23 x hx2
          rcases L₁ with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hL1_len
          rcases L₂ with _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩ <;> simp at hL2_len
          rcases L₃ with _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩ <;> simp at hL3_len
          obtain ⟨e, he⟩ := list_emb [v0, v1, v2, v3, v4, v5, v6, v7] hnd123 (m := 8) (by simp)
          refine Or.inr (Or.inr (Or.inl ⟨e, ?_⟩))
          rw [hG1_part, hG2_part, hG3_part]
          have h0 : e 0 = v0 := by simpa using he 0
          have h1 : e 1 = v1 := by simpa using he 1
          have h2 : e 2 = v2 := by simpa using he 2
          have h3 : e 3 = v3 := by simpa using he 3
          have h4 : e 4 = v4 := by simpa using he 4
          have h5 : e 5 = v5 := by simpa using he 5
          have h6 : e 6 = v6 := by simpa using he 6
          have h7 : e 7 = v7 := by simpa using he 7
          ext x
          simp only [pathEdges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, h0, h1, h2, h3, h4, h5, h6, h7, or_assoc]
          constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      · by_cases c2 : k₁ = 2
        · subst c2
          have hG1_3 : (delVerts G L₁.toFinset).edgeFinset.card = 3 := by omega
          obtain ⟨k₂, L₂, hk2_ge, _, hL2_len, hL2_nd, _, hG2_ac, hG2_deg, hG2_card,
            hG2_zero, hG2_max, ⟨u2, v2, p2, hp2, hlen2⟩, hG2_part, _⟩ :=
            extract_longest_path (delVerts G L₁.toFinset) hG1_ac hG1_deg (by omega)
          have hk2_le2 : k₂ ≤ 2 := by
            have := hG1_max u2 v2 p2 hp2
            omega
          have hdisj12 : ∀ x ∈ L₁, x ∉ L₂ := hdeg_pos (delVerts G L₁.toFinset) L₁ L₂ (by omega) hG1_zero (by
            intro e he; rw [hG2_part]; exact Finset.mem_union_right _ he)
          by_cases c22 : k₂ = 2
          · subst c22
            have hG2_1 : (delVerts (delVerts G L₁.toFinset) L₂.toFinset).edgeFinset.card = 1 := by omega
            obtain ⟨k₃, L₃, hk3_ge, hk3_le, hL3_len, hL3_nd, _, _, _, hG3_card, _, _, _, hG3_part, _⟩ :=
              extract_longest_path (delVerts (delVerts G L₁.toFinset) L₂.toFinset) hG2_ac hG2_deg (by omega)
            have hk3_eq : k₃ = 1 := by omega
            subst hk3_eq
            have hG3_0 : (delVerts (delVerts (delVerts G L₁.toFinset) L₂.toFinset) L₃.toFinset).edgeFinset = ∅ :=
              Finset.card_eq_zero.mp (by omega)
            rw [hG3_0, Finset.empty_union] at hG3_part
            have hdisj13 : ∀ x ∈ L₁, x ∉ L₃ := hdeg_pos (delVerts G L₁.toFinset) L₁ L₃ (by omega) hG1_zero (by
              intro e he; rw [hG2_part, hG3_part]; exact Finset.mem_union_left _ he)
            have hdisj23 : ∀ x ∈ L₂, x ∉ L₃ := hdeg_pos (delVerts (delVerts G L₁.toFinset) L₂.toFinset)
              L₂ L₃ (by omega) hG2_zero (by intro e he; rw [hG3_part]; exact he)
            have hnd123 : (L₁ ++ L₂ ++ L₃).Nodup := by
              refine nodup_disj_append (nodup_disj_append hL1_nd hL2_nd hdisj12) hL3_nd ?_
              intro x hx; rw [List.mem_append] at hx
              rcases hx with hx1 | hx2
              · exact hdisj13 x hx1
              · exact hdisj23 x hx2
            rcases L₁ with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hL1_len
            rcases L₂ with _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩ <;> simp at hL2_len
            rcases L₃ with _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩ <;> simp at hL3_len
            obtain ⟨e, he⟩ := list_emb [v0, v1, v2, v3, v4, v5, v6, v7] hnd123 (m := 8) (by simp)
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩)))
            rw [hG1_part, hG2_part, hG3_part]
            have h0 : e 0 = v0 := by simpa using he 0
            have h1 : e 1 = v1 := by simpa using he 1
            have h2 : e 2 = v2 := by simpa using he 2
            have h3 : e 3 = v3 := by simpa using he 3
            have h4 : e 4 = v4 := by simpa using he 4
            have h5 : e 5 = v5 := by simpa using he 5
            have h6 : e 6 = v6 := by simpa using he 6
            have h7 : e 7 = v7 := by simpa using he 7
            ext x
            simp only [pathEdges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, h0, h1, h2, h3, h4, h5, h6, h7, or_assoc]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
          · have hk2_eq : k₂ = 1 := by omega
            subst hk2_eq
            have hG2_2 : (delVerts (delVerts G L₁.toFinset) L₂.toFinset).edgeFinset.card = 2 := by omega
            have hG2_deg1 : ∀ v, (delVerts (delVerts G L₁.toFinset) L₂.toFinset).degree v ≤ 1 :=
              deg_le_one_of_max_path_one _ hG2_max
            obtain ⟨L₃, hL3_len, hL3_nd, hL3_deg, hG2_eq⟩ :=
              matching_of_deg_le_one 2 (delVerts (delVerts G L₁.toFinset) L₂.toFinset) hG2_deg1 hG2_2
            have hdisj13 : ∀ x ∈ L₁, x ∉ L₃ := fun x hx1 hx3 => by
              have h0 := hG1_zero x hx1
              have h1 := hL3_deg x hx3
              have hle : (delVerts (delVerts G L₁.toFinset) L₂.toFinset).degree x ≤
                  (delVerts G L₁.toFinset).degree x :=
                degree_le_of_le (delVerts_le _ _) x
              omega
            have hdisj23 : ∀ x ∈ L₂, x ∉ L₃ := fun x hx2 hx3 => by
              have := hG2_zero x hx2; have := hL3_deg x hx3; omega
            have hnd123 : (L₁ ++ L₂ ++ L₃).Nodup := by
              refine nodup_disj_append (nodup_disj_append hL1_nd hL2_nd hdisj12) hL3_nd ?_
              intro x hx; rw [List.mem_append] at hx
              rcases hx with hx1 | hx2
              · exact hdisj13 x hx1
              · exact hdisj23 x hx2
            rcases L₁ with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hL1_len
            rcases L₂ with _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩ <;> simp at hL2_len
            rcases L₃ with _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | _⟩⟩⟩⟩ <;> simp at hL3_len
            obtain ⟨e, he⟩ := list_emb [v0, v1, v2, v3, v4, v5, v6, v7, v8] hnd123 (m := 9) (by simp)
            refine Or.inr (Or.inl ⟨e, ?_⟩)
            rw [hG1_part, hG2_part, hG2_eq]
            have h0 : e 0 = v0 := by simpa using he 0
            have h1 : e 1 = v1 := by simpa using he 1
            have h2 : e 2 = v2 := by simpa using he 2
            have h3 : e 3 = v3 := by simpa using he 3
            have h4 : e 4 = v4 := by simpa using he 4
            have h5 : e 5 = v5 := by simpa using he 5
            have h6 : e 6 = v6 := by simpa using he 6
            have h7 : e 7 = v7 := by simpa using he 7
            have h8 : e 8 = v8 := by simpa using he 8
            ext x
            simp only [pathEdges, pairEdges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              h0, h1, h2, h3, h4, h5, h6, h7, h8, or_assoc]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
        · have hk1_eq : k₁ = 1 := by omega
          subst hk1_eq
          have hG1_4 : (delVerts G L₁.toFinset).edgeFinset.card = 4 := by omega
          have hG1_deg1 : ∀ v, (delVerts G L₁.toFinset).degree v ≤ 1 :=
            deg_le_one_of_max_path_one _ hG1_max
          obtain ⟨L₂, hL2_len, hL2_nd, hL2_deg, hG1_eq⟩ :=
            matching_of_deg_le_one 4 (delVerts G L₁.toFinset) hG1_deg1 hG1_4
          have hdisj12 : ∀ x ∈ L₁, x ∉ L₂ := fun x hx1 hx2 => by
            have := hG1_zero x hx1; have := hL2_deg x hx2; omega
          have hnd12 : (L₁ ++ L₂).Nodup := nodup_disj_append hL1_nd hL2_nd hdisj12
          rcases L₁ with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hL1_len
          rcases L₂ with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
            simp at hL2_len
          obtain ⟨e, he⟩ := list_emb [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] hnd12 (m := 10) (by simp)
          refine Or.inl ⟨e, ?_⟩
          rw [hG1_part, hG1_eq]
          have h0 : e 0 = v0 := by simpa using he 0
          have h1 : e 1 = v1 := by simpa using he 1
          have h2 : e 2 = v2 := by simpa using he 2
          have h3 : e 3 = v3 := by simpa using he 3
          have h4 : e 4 = v4 := by simpa using he 4
          have h5 : e 5 = v5 := by simpa using he 5
          have h6 : e 6 = v6 := by simpa using he 6
          have h7 : e 7 = v7 := by simpa using he 7
          have h8 : e 8 = v8 := by simpa using he 8
          have h9 : e 9 = v9 := by simpa using he 9
          ext x
          simp only [pathEdges, pairEdges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, or_assoc]
          constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

-- Step 1: Eliminate 5P2, P3+3P2, P4+2P2

private lemma exists_disjoint_of_finset {V : Type*} [DecidableEq V] {k : ℕ}
    (S : Finset V) (p : Fin k → Finset V)
    (hp_disj : ∀ i j : Fin k, i ≠ j → Disjoint (p i) (p j))
    (hcard : S.card < k) :
    ∃ i : Fin k, Disjoint (p i) S := by
  by_contra hnone
  push Not at hnone
  have hex : ∀ i : Fin k, ∃ x, x ∈ p i ∩ S := fun i =>
    let ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hnone i)
    ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := (Finset.mem_inter.mp (hf i)).1
    have h2 := (Finset.mem_inter.mp (hf j)).1
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hp_disj i j hne) h1 h2
  have hsub : Finset.univ.image f ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (Finset.mem_inter.mp (hf i)).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  omega

lemma elim_5P2 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5)
    (h5 : Is5P2 (F 2)) : HasRainbow3 F := by
  obtain ⟨e, he⟩ := h5
  obtain ⟨u0, v0, u1, v1, h0, h1, h01, h02, h03, h04⟩ :=
    lemmaA (F 0) (F 1) (hdisj 0 1 (by decide)) (hacyc 0) (hacyc 1) (hdeg 0) (hdeg 1)
      (by rw [hcard 0]; omega) (by rw [hcard 1]; omega) (by rw [hcard 0, hcard 1]; omega)
  let S : Finset V := {u0, v0, u1, v1}
  have hS_le : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  let p : Fin 5 → Finset V := ![{e 0, e 1}, {e 2, e 3}, {e 4, e 5}, {e 6, e 7}, {e 8, e 9}]
  have hp_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (p i) (p j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p, Finset.disjoint_left, e.injective.eq_iff] at hij ⊢
  obtain ⟨k, hk⟩ := exists_disjoint_of_finset S p hp_disj (by omega)
  have hpick : ∀ a b : V, s(a, b) ∈ (F 2).edgeFinset → Disjoint ({a, b} : Finset V) S →
      HasRainbow3 F := by
    intro a b hab hd
    have h2 : (F 2).Adj a b := SimpleGraph.mem_edgeFinset.mp hab
    have haS : a ∉ S := Finset.disjoint_left.mp hd (by simp)
    have hbS : b ∉ S := Finset.disjoint_left.mp hd (by simp)
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at haS hbS
    exact rainbow3_of_three_edges h0 h1 h2 ⟨h01, h02, h03, h04⟩
      ⟨Ne.symm haS.1, Ne.symm hbS.1, Ne.symm haS.2.1, Ne.symm hbS.2.1⟩
      ⟨Ne.symm haS.2.2.1, Ne.symm hbS.2.2.1, Ne.symm haS.2.2.2, Ne.symm hbS.2.2.2⟩
  fin_cases k
  · exact hpick _ _ (by rw [he]; simp) hk
  · exact hpick _ _ (by rw [he]; simp) hk
  · exact hpick _ _ (by rw [he]; simp) hk
  · exact hpick _ _ (by rw [he]; simp) hk
  · exact hpick _ _ (by rw [he]; simp) hk

lemma elim_P3_3P2 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5)
    (hp3 : IsP3_3P2 (F 2)) : HasRainbow3 F := by
  obtain ⟨e, he⟩ := hp3
  let b := e 1
  let G0 := delVerts (F 0) {b}
  let G1 := delVerts (F 1) {b}
  have hG0c : 3 ≤ G0.edgeFinset.card := by
    have := card_edgeFinset_delVerts_ge (F 0) {b}
    rw [hcard 0, Finset.sum_singleton] at this
    change 5 - (F 0).degree b ≤ G0.edgeFinset.card at this
    have := hdeg 0 b; omega
  have hG1c : 3 ≤ G1.edgeFinset.card := by
    have := card_edgeFinset_delVerts_ge (F 1) {b}
    rw [hcard 1, Finset.sum_singleton] at this
    change 5 - (F 1).degree b ≤ G1.edgeFinset.card at this
    have := hdeg 1 b; omega
  obtain ⟨u0, v0, u1, v1, h0, h1, h01, h02, h03, h04⟩ :=
    lemmaA G0 G1
      ((hdisj 0 1 (by decide)).mono (SimpleGraph.edgeSet_mono (delVerts_le _ _))
        (SimpleGraph.edgeSet_mono (delVerts_le _ _)))
      ((hacyc 0).anti (delVerts_le _ _)) ((hacyc 1).anti (delVerts_le _ _))
      (fun x => (degree_le_of_le (delVerts_le _ _) x).trans (hdeg 0 x))
      (fun x => (degree_le_of_le (delVerts_le _ _) x).trans (hdeg 1 x))
      (by omega) (by omega) (by omega)
  rw [delVerts_adj] at h0 h1
  rcases h0 with ⟨h0adj, hu0b, hv0b⟩
  rcases h1 with ⟨h1adj, hu1b, hv1b⟩
  simp only [Finset.mem_singleton] at hu0b hv0b hu1b hv1b
  let S : Finset V := {u0, v0, u1, v1}
  have hbS : b ∉ S := by simp [S, Ne.symm hu0b, Ne.symm hv0b, Ne.symm hu1b, Ne.symm hv1b]
  have hS_le : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  let p : Fin 5 → Finset V := ![{e 0}, {e 2}, {e 3, e 4}, {e 5, e 6}, {e 7, e 8}]
  have hp_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (p i) (p j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p, Finset.disjoint_left, e.injective.eq_iff] at hij ⊢
  obtain ⟨k, hk⟩ := exists_disjoint_of_finset S p hp_disj (by omega)
  have hpick : ∀ a b' : V, s(a, b') ∈ (F 2).edgeFinset → a ∉ S → b' ∉ S →
      HasRainbow3 F := by
    intro a b' hab haS hbS'
    have h2 : (F 2).Adj a b' := SimpleGraph.mem_edgeFinset.mp hab
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at haS hbS'
    exact rainbow3_of_three_edges h0adj h1adj h2 ⟨h01, h02, h03, h04⟩
      ⟨Ne.symm haS.1, Ne.symm hbS'.1, Ne.symm haS.2.1, Ne.symm hbS'.2.1⟩
      ⟨Ne.symm haS.2.2.1, Ne.symm hbS'.2.2.1, Ne.symm haS.2.2.2, Ne.symm hbS'.2.2.2⟩
  fin_cases k
  · exact hpick (e 0) b (by rw [he]; simp [b]) (Finset.disjoint_left.mp hk (by simp [p])) hbS
  · exact hpick b (e 2) (by rw [he]; simp [b]) hbS (Finset.disjoint_left.mp hk (by simp [p]))
  · exact hpick (e 3) (e 4) (by rw [he]; simp) (Finset.disjoint_left.mp hk (by simp [p])) (Finset.disjoint_left.mp hk (by simp [p]))
  · exact hpick (e 5) (e 6) (by rw [he]; simp) (Finset.disjoint_left.mp hk (by simp [p])) (Finset.disjoint_left.mp hk (by simp [p]))
  · exact hpick (e 7) (e 8) (by rw [he]; simp) (Finset.disjoint_left.mp hk (by simp [p])) (Finset.disjoint_left.mp hk (by simp [p]))

private lemma p4_2p2_local_core {V : Type*} [Fintype V] [DecidableEq V]
    (G0 G1 : SimpleGraph V) [DecidableRel G0.Adj] [DecidableRel G1.Adj]
    {u v : V} (huv : u ≠ v)
    (hn0 : ¬ G0.Adj u v) (hn1 : ¬ G1.Adj u v)
    (hd0u : G0.degree u ≤ 2) (hd0v : G0.degree v ≤ 2)
    (hd1u : G1.degree u ≤ 2) (hd1v : G1.degree v ≤ 2)
    (hsum : 3 ≤ G0.degree u + G0.degree v)
    (hsum5 : G0.degree u + G0.degree v + G1.degree u + G1.degree v = 5)
    (hnopair : ∀ a b c d : V, G0.Adj a b → G1.Adj c d →
      (a = u ∨ a = v ∨ b = u ∨ b = v) → (c = u ∨ c = v ∨ d = u ∨ d = v) →
      ¬ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)) : False := by
  suffices h : ∀ (u' v' : V), u' ≠ v' → ¬ G0.Adj u' v' → ¬ G1.Adj u' v' →
      G0.degree u' ≤ 2 → G0.degree v' ≤ 2 → G1.degree u' ≤ 2 → G1.degree v' ≤ 2 →
      G0.degree v' ≤ G0.degree u' → 3 ≤ G0.degree u' + G0.degree v' →
      G0.degree u' + G0.degree v' + G1.degree u' + G1.degree v' = 5 →
      (∀ a b c d : V, G0.Adj a b → G1.Adj c d →
        (a = u' ∨ a = v' ∨ b = u' ∨ b = v') → (c = u' ∨ c = v' ∨ d = u' ∨ d = v') →
        ¬ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)) → False by
    by_cases hle : G0.degree v ≤ G0.degree u
    · exact h u v huv hn0 hn1 hd0u hd0v hd1u hd1v hle hsum hsum5 hnopair
    · refine h v u huv.symm (fun h' => hn0 h'.symm) (fun h' => hn1 h'.symm)
        hd0v hd0u hd1v hd1u (by omega) (by omega) (by omega) ?_
      intro a b c d h0 h1 ha hc
      exact hnopair a b c d h0 h1 (by tauto) (by tauto)
  intro u' v' huv' hn0' hn1' hd0u' hd0v' hd1u' hd1v' hvu' hsum' hsum5' hno'
  have hu2 : (G0.neighborFinset u').card = 2 := by
    rw [G0.card_neighborFinset_eq_degree]; omega
  obtain ⟨w1, w2, hw12, hwset⟩ := Finset.card_eq_two.mp hu2
  have hw1 : G0.Adj u' w1 := (G0.mem_neighborFinset _ _).mp (by rw [hwset]; simp)
  have hw2 : G0.Adj u' w2 := (G0.mem_neighborFinset _ _).mp (by rw [hwset]; simp)
  have hv_pos : (G0.neighborFinset v').Nonempty := Finset.card_pos.mp (by rw [G0.card_neighborFinset_eq_degree]; omega)
  obtain ⟨w3, hw3m⟩ := hv_pos
  have hw3 : G0.Adj v' w3 := (G0.mem_neighborFinset _ _).mp hw3m
  have hd1v0 : G1.degree v' = 0 := by
    by_contra hne
    have hpos : (G1.neighborFinset v').Nonempty :=
      Finset.card_pos.mp (by rw [G1.card_neighborFinset_eq_degree]; omega)
    obtain ⟨z, hzm⟩ := hpos
    have hz : G1.Adj v' z := (G1.mem_neighborFinset _ _).mp hzm
    have hzu' : z ≠ u' := fun heq => hn1' (heq ▸ hz.symm)
    by_cases hzw1 : w1 = z
    · have hw2v : w2 ≠ v' := fun heq => hn0' (heq ▸ hw2)
      have hw2z : w2 ≠ z := fun heq => hw12 (hzw1.trans heq.symm)
      exact hno' u' w2 v' z hw2 hz (Or.inl rfl) (Or.inr (Or.inl rfl)) ⟨huv', hzu'.symm, hw2v, hw2z⟩
    · have hw1v : w1 ≠ v' := fun heq => hn0' (heq ▸ hw1)
      exact hno' u' w1 v' z hw1 hz (Or.inl rfl) (Or.inr (Or.inl rfl)) ⟨huv', hzu'.symm, hw1v, hzw1⟩
  have hd0v_lt : G0.degree v' < 2 := by
    by_contra h2
    have hv2 : (G0.neighborFinset v').card = 2 := by
      rw [G0.card_neighborFinset_eq_degree]; omega
    obtain ⟨y1, y2, hy12, hyset⟩ := Finset.card_eq_two.mp hv2
    have hy1 : G0.Adj v' y1 := (G0.mem_neighborFinset _ _).mp (by rw [hyset]; simp)
    have hy2 : G0.Adj v' y2 := (G0.mem_neighborFinset _ _).mp (by rw [hyset]; simp)
    have hpos : (G1.neighborFinset u').Nonempty :=
      Finset.card_pos.mp (by rw [G1.card_neighborFinset_eq_degree]; omega)
    obtain ⟨z, hzm⟩ := hpos
    have hz : G1.Adj u' z := (G1.mem_neighborFinset _ _).mp hzm
    have hzv' : z ≠ v' := fun heq => hn1' (heq ▸ hz)
    by_cases hzy1 : y1 = z
    · have hy2u : y2 ≠ u' := fun heq => hn0' (heq ▸ hy2.symm)
      have hy2z : y2 ≠ z := fun heq => hy12 (hzy1.trans heq.symm)
      exact hno' v' y2 u' z hy2 hz (Or.inr (Or.inl rfl)) (Or.inl rfl) ⟨huv'.symm, hzv'.symm, hy2u, hy2z⟩
    · have hy1u : y1 ≠ u' := fun heq => hn0' (heq ▸ hy1.symm)
      exact hno' v' y1 u' z hy1 hz (Or.inr (Or.inl rfl)) (Or.inl rfl) ⟨huv'.symm, hzv'.symm, hy1u, hzy1⟩
  have hd1u2 : (G1.neighborFinset u').card = 2 := by
    rw [G1.card_neighborFinset_eq_degree]; omega
  obtain ⟨z1, z2, hz12, hzset⟩ := Finset.card_eq_two.mp hd1u2
  have hz1 : G1.Adj u' z1 := (G1.mem_neighborFinset _ _).mp (by rw [hzset]; simp)
  have hz2 : G1.Adj u' z2 := (G1.mem_neighborFinset _ _).mp (by rw [hzset]; simp)
  have hw3u : w3 ≠ u' := fun heq => hn0' (heq ▸ hw3.symm)
  by_cases hzw : z1 = w3
  · have hz2v' : v' ≠ z2 := fun heq => hn1' (heq.symm ▸ hz2)
    have hw3z2 : w3 ≠ z2 := fun heq => hz12 (hzw.trans heq)
    exact hno' v' w3 u' z2 hw3 hz2 (Or.inr (Or.inl rfl)) (Or.inl rfl) ⟨huv'.symm, hz2v', hw3u, hw3z2⟩
  · have hz1v' : v' ≠ z1 := fun heq => hn1' (heq.symm ▸ hz1)
    exact hno' v' w3 u' z1 hw3 hz1 (Or.inr (Or.inl rfl)) (Or.inl rfl) ⟨huv'.symm, hz1v', hw3u, fun h => hzw h.symm⟩

private lemma exists_disjoint_4 {V : Type*} [DecidableEq V] (S A0 A1 A2 A3 : Finset V)
    (d01 : Disjoint A0 A1) (d02 : Disjoint A0 A2) (d03 : Disjoint A0 A3)
    (d12 : Disjoint A1 A2) (d13 : Disjoint A1 A3) (d23 : Disjoint A2 A3)
    (hcard : S.card ≤ 3) :
    Disjoint A0 S ∨ Disjoint A1 S ∨ Disjoint A2 S ∨ Disjoint A3 S := by
  by_contra h
  push Not at h
  obtain ⟨x0, hx0, hx0S⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨x1, hx1, hx1S⟩ := Finset.not_disjoint_iff.mp h.2.1
  obtain ⟨x2, hx2, hx2S⟩ := Finset.not_disjoint_iff.mp h.2.2.1
  obtain ⟨x3, hx3, hx3S⟩ := Finset.not_disjoint_iff.mp h.2.2.2
  have hsub : ({x0, x1, x2, x3} : Finset V) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have h01 : x0 ≠ x1 := fun heq => Finset.disjoint_left.mp d01 hx0 (heq ▸ hx1)
  have h02 : x0 ≠ x2 := fun heq => Finset.disjoint_left.mp d02 hx0 (heq ▸ hx2)
  have h03 : x0 ≠ x3 := fun heq => Finset.disjoint_left.mp d03 hx0 (heq ▸ hx3)
  have h12 : x1 ≠ x2 := fun heq => Finset.disjoint_left.mp d12 hx1 (heq ▸ hx2)
  have h13 : x1 ≠ x3 := fun heq => Finset.disjoint_left.mp d13 hx1 (heq ▸ hx3)
  have h23 : x2 ≠ x3 := fun heq => Finset.disjoint_left.mp d23 hx2 (heq ▸ hx3)
  have h4 : ({x0, x1, x2, x3} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]
  have := Finset.card_le_card hsub
  omega

private lemma exists_disjoint_3 {V : Type*} [DecidableEq V] (S A0 A1 A2 : Finset V)
    (d01 : Disjoint A0 A1) (d02 : Disjoint A0 A2) (d12 : Disjoint A1 A2)
    (hcard : S.card ≤ 2) :
    Disjoint A0 S ∨ Disjoint A1 S ∨ Disjoint A2 S := by
  by_contra h
  push Not at h
  obtain ⟨x0, hx0, hx0S⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨x1, hx1, hx1S⟩ := Finset.not_disjoint_iff.mp h.2.1
  obtain ⟨x2, hx2, hx2S⟩ := Finset.not_disjoint_iff.mp h.2.2
  have hsub : ({x0, x1, x2} : Finset V) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h01 : x0 ≠ x1 := fun heq => Finset.disjoint_left.mp d01 hx0 (heq ▸ hx1)
  have h02 : x0 ≠ x2 := fun heq => Finset.disjoint_left.mp d02 hx0 (heq ▸ hx2)
  have h12 : x1 ≠ x2 := fun heq => Finset.disjoint_left.mp d12 hx1 (heq ▸ hx2)
  have h3 : ({x0, x1, x2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have := Finset.card_le_card hsub
  omega

private lemma elim_P4_2P2_miss_block {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) (hno : ¬ HasRainbow3 F)
    (e : Fin 8 ↪ V)
    (hb01 : (F 2).Adj (e 0) (e 1)) (hb23 : (F 2).Adj (e 2) (e 3))
    (hb45 : (F 2).Adj (e 4) (e 5)) (hb67 : (F 2).Adj (e 6) (e 7))
    {a b c d : V} (h0 : (F 0).Adj a b) (h1 : (F 1).Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hle3 : ({a, b, c, d} ∩ Finset.univ.image e).card ≤ 3) : False := by
  let X : Finset V := Finset.univ.image e
  let S : Finset V := {a, b, c, d}
  have dp : ∀ i j k l : Fin 8, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      Disjoint ({e i, e j} : Finset V) ({e k, e l} : Finset V) := by
    intro i j k l hik hil hjk hjl
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · exact hik (e.injective h)
    · exact hil (e.injective h)
    · exact hjk (e.injective h)
    · exact hjl (e.injective h)
  have hdisj := exists_disjoint_4 (S ∩ X) {e 0, e 1} {e 2, e 3} {e 4, e 5} {e 6, e 7}
    (dp 0 1 2 3 (by decide) (by decide) (by decide) (by decide))
    (dp 0 1 4 5 (by decide) (by decide) (by decide) (by decide))
    (dp 0 1 6 7 (by decide) (by decide) (by decide) (by decide))
    (dp 2 3 4 5 (by decide) (by decide) (by decide) (by decide))
    (dp 2 3 6 7 (by decide) (by decide) (by decide) (by decide))
    (dp 4 5 6 7 (by decide) (by decide) (by decide) (by decide))
    hle3
  have hpick : ∀ i j : Fin 8, (F 2).Adj (e i) (e j) →
      Disjoint ({e i, e j} : Finset V) (S ∩ X) → False := by
    intro i j h2 hd
    have hiX : e i ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hjX : e j ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hiS : e i ∉ S := fun hi => Finset.disjoint_left.mp hd (by simp) (Finset.mem_inter.mpr ⟨hi, hiX⟩)
    have hjS : e j ∉ S := fun hj => Finset.disjoint_left.mp hd (by simp) (Finset.mem_inter.mpr ⟨hj, hjX⟩)
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS hjS
    exact hno (rainbow3_of_three_edges h0 h1 h2 ⟨hac, had, hbc, hbd⟩
      ⟨Ne.symm hiS.1, Ne.symm hjS.1, Ne.symm hiS.2.1, Ne.symm hjS.2.1⟩
      ⟨Ne.symm hiS.2.2.1, Ne.symm hjS.2.2.1, Ne.symm hiS.2.2.2, Ne.symm hjS.2.2.2⟩)
  rcases hdisj with h | h | h | h
  · exact hpick 0 1 hb01 h
  · exact hpick 2 3 hb23 h
  · exact hpick 4 5 hb45 h
  · exact hpick 6 7 hb67 h

lemma elim_P4_2P2 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5)
    (hp4 : IsP4_2P2 (F 2)) : HasRainbow3 F := by
  by_contra hno
  obtain ⟨e, he⟩ := hp4
  let X : Finset V := Finset.univ.image e
  have hb01_mem : s(e 0, e 1) ∈ (F 2).edgeFinset := by rw [he]; simp
  have hb23_mem : s(e 2, e 3) ∈ (F 2).edgeFinset := by rw [he]; simp
  have hb45_mem : s(e 4, e 5) ∈ (F 2).edgeFinset := by rw [he]; simp
  have hb67_mem : s(e 6, e 7) ∈ (F 2).edgeFinset := by rw [he]; simp
  have hb01 : (F 2).Adj (e 0) (e 1) := SimpleGraph.mem_edgeFinset.mp hb01_mem
  have hb23 : (F 2).Adj (e 2) (e 3) := SimpleGraph.mem_edgeFinset.mp hb23_mem
  have hb45 : (F 2).Adj (e 4) (e 5) := SimpleGraph.mem_edgeFinset.mp hb45_mem
  have hb67 : (F 2).Adj (e 6) (e 7) := SimpleGraph.mem_edgeFinset.mp hb67_mem
  have hinside_one : ∀ (i j : Fin 2) (hij : i ≠ j), ∀ u v : V,
      (F i.castSucc).Adj u v → u ∈ X ∧ v ∈ X := by
    intro i j hij u v huv
    by_contra hout
    have hcard_inter : ({u, v} ∩ X).card ≤ 1 := by
      by_cases hu : u ∈ X
      · have hv : v ∉ X := fun hv => hout ⟨hu, hv⟩
        have hsub : {u, v} ∩ X ⊆ ({u} : Finset V) := by
          intro z hz; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with ⟨rfl | rfl, hzX⟩
          · simp
          · exact (hv hzX).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : {u, v} ∩ X ⊆ ({v} : Finset V) := by
          intro z hz; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with ⟨rfl | rfl, hzX⟩
          · exact (hu hzX).elim
          · simp
        exact (Finset.card_le_card hsub).trans (by simp)
    let Gj := delVerts (F j.castSucc) {u, v}
    have hGjc : 1 ≤ Gj.edgeFinset.card := by
      have := card_edgeFinset_delVerts_ge (F j.castSucc) {u, v}
      rw [hcard j.castSucc, Finset.sum_pair huv.ne] at this
      change 5 - ((F j.castSucc).degree u + (F j.castSucc).degree v) ≤ Gj.edgeFinset.card at this
      have := hdeg j.castSucc u; have := hdeg j.castSucc v; omega
    obtain ⟨c, d, hcd⟩ := exists_adj_of_one_le_card Gj hGjc
    rw [delVerts_adj] at hcd
    rcases hcd with ⟨hcd_adj, hc, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
    have hcd_le : ({c, d} ∩ X).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
    have hcard_union : ∀ S T : Finset V, ((S ∪ T) ∩ X).card ≤ (S ∩ X).card + (T ∩ X).card := by
      intro S T; rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have heq4 : ({u, v, c, d} : Finset V) = {u, v} ∪ {c, d} := by
        rw [Finset.insert_union, Finset.singleton_union]
      have hle3 : ({u, v, c, d} ∩ X).card ≤ 3 := by
        rw [heq4]; exact (hcard_union {u, v} {c, d}).trans (by omega)
      exact elim_P4_2P2_miss_block F hno e hb01 hb23 hb45 hb67 huv hcd_adj
        (Ne.symm hc.1) (Ne.symm hd.1) (Ne.symm hc.2) (Ne.symm hd.2) hle3
    · have heq4 : ({c, d, u, v} : Finset V) = {c, d} ∪ {u, v} := by
        rw [Finset.insert_union, Finset.singleton_union]
      have hle3 : ({c, d, u, v} ∩ X).card ≤ 3 := by
        rw [heq4]; exact (hcard_union {c, d} {u, v}).trans (by omega)
      exact elim_P4_2P2_miss_block F hno e hb01 hb23 hb45 hb67 hcd_adj huv
        hc.1 hc.2 hd.1 hd.2 hle3
    · exact (hij rfl).elim
  have hinside : ∀ k : Fin 2, ∀ u v : V, (F k.castSucc).Adj u v → u ∈ X ∧ v ∈ X := by
    intro k u v huv
    fin_cases k
    · exact hinside_one 0 1 (by decide) u v huv
    · exact hinside_one 1 0 (by decide) u v huv
  have hdeg_zero_out : ∀ k : Fin 2, ∀ x, x ∉ X → (F k.castSucc).degree x = 0 := by
    intro k x hxX
    rw [← (F k.castSucc).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [(F k.castSucc).mem_neighborFinset] at hy
    exact hxX (hinside k x y hy).1
  have hsum_X : ∀ k : Fin 2, ∑ x ∈ X, (F k.castSucc).degree x = 10 := by
    intro k
    have htot := SimpleGraph.sum_degrees_eq_twice_card_edges (F k.castSucc)
    have hsplit : ∑ x ∈ X, (F k.castSucc).degree x = ∑ x : V, (F k.castSucc).degree x := by
      rw [← Finset.sum_subset (Finset.subset_univ X)]
      intro x _ hxX; exact hdeg_zero_out k x hxX
    rw [hsplit, htot, hcard k.castSucc]
  let ds : V → ℕ := fun x => (F 0).degree x + (F 1).degree x
  have hds_sum : ∑ x ∈ X, ds x = 20 := by
    rw [Finset.sum_add_distrib]
    have h0 := hsum_X 0
    have h1 := hsum_X 1
    simpa using congrArg₂ (· + ·) h0 h1
  have hX_sum : ∑ x ∈ X, ds x =
      (ds (e 0) + ds (e 1)) + (ds (e 2) + ds (e 3)) +
      (ds (e 4) + ds (e 5)) + (ds (e 6) + ds (e 7)) := by
    dsimp only [X]
    rw [Finset.sum_image (fun x _ y _ h => e.injective h), Fin.sum_univ_eight]
    omega
  have hb0 : 5 ≤ ds (e 0) + ds (e 1) := by
    have := fact1 F hdisj hacyc hdeg hcard hno (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) hb01
    dsimp only [ds]; omega
  have hb1 : 5 ≤ ds (e 2) + ds (e 3) := by
    have := fact1 F hdisj hacyc hdeg hcard hno (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) hb23
    dsimp only [ds]; omega
  have hb2 : 5 ≤ ds (e 4) + ds (e 5) := by
    have := fact1 F hdisj hacyc hdeg hcard hno (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) hb45
    dsimp only [ds]; omega
  have hb3 : 5 ≤ ds (e 6) + ds (e 7) := by
    have := fact1 F hdisj hacyc hdeg hcard hno (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) hb67
    dsimp only [ds]; omega
  have hb0_eq : ds (e 0) + ds (e 1) = 5 := by omega
  have hnopair_B0 : ∀ a b c d : V, (F 0).Adj a b → (F 1).Adj c d →
      (a = e 0 ∨ a = e 1 ∨ b = e 0 ∨ b = e 1) →
      (c = e 0 ∨ c = e 1 ∨ d = e 0 ∨ d = e 1) →
      ¬ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
    intro a b c d h0 h1 ha hc ⟨hac, had, hbc, hbd⟩
    let S : Finset V := {a, b, c, d}
    have he0S : e 0 ∈ S := by
      rcases ha with rfl | h | rfl | h
      · simp [S]
      · rcases hc with rfl | h2 | rfl | h2
        · simp [S]
        · rw [h, h2] at hac; exact (hac rfl).elim
        · simp [S]
        · rw [h, h2] at had; exact (had rfl).elim
      · simp [S]
      · rcases hc with rfl | h2 | rfl | h2
        · simp [S]
        · rw [h, h2] at hbc; exact (hbc rfl).elim
        · simp [S]
        · rw [h, h2] at hbd; exact (hbd rfl).elim
    have he1S : e 1 ∈ S := by
      rcases ha with h | rfl | h | rfl
      · rcases hc with h2 | rfl | h2 | rfl
        · rw [h, h2] at hac; exact (hac rfl).elim
        · simp [S]
        · rw [h, h2] at had; exact (had rfl).elim
        · simp [S]
      · simp [S]
      · rcases hc with h2 | rfl | h2 | rfl
        · rw [h, h2] at hbc; exact (hbc rfl).elim
        · simp [S]
        · rw [h, h2] at hbd; exact (hbd rfl).elim
        · simp [S]
      · simp [S]
    let S' := S \ {e 0, e 1}
    have hS_le : S.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hsub01 : ({e 0, e 1} : Finset V) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hS'_le : S'.card ≤ 2 := by
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub01
      have h2 : ({e 0, e 1} : Finset V).card = 2 := Finset.card_pair (e.injective.ne (by decide))
      dsimp only [S']; omega
    have dp : ∀ i j k l : Fin 8, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
        Disjoint ({e i, e j} : Finset V) ({e k, e l} : Finset V) := by
      intro i j k l hik hil hjk hjl
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact hik (e.injective h)
      · exact hil (e.injective h)
      · exact hjk (e.injective h)
      · exact hjl (e.injective h)
    have hdisj3 := exists_disjoint_3 S' {e 2, e 3} {e 4, e 5} {e 6, e 7}
      (dp 2 3 4 5 (by decide) (by decide) (by decide) (by decide))
      (dp 2 3 6 7 (by decide) (by decide) (by decide) (by decide))
      (dp 4 5 6 7 (by decide) (by decide) (by decide) (by decide))
      hS'_le
    have hpick : ∀ i j : Fin 8, (F 2).Adj (e i) (e j) →
        Disjoint ({e i, e j} : Finset V) ({e 0, e 1} : Finset V) →
        Disjoint ({e i, e j} : Finset V) S' → False := by
      intro i j h2 hd01 hdS'
      have hxS : e i ∉ S := fun hi => by
        by_cases h01 : e i ∈ ({e 0, e 1} : Finset V)
        · exact Finset.disjoint_left.mp hd01 (by simp) h01
        · exact Finset.disjoint_left.mp hdS' (by simp) (Finset.mem_sdiff.mpr ⟨hi, h01⟩)
      have hyS : e j ∉ S := fun hj => by
        by_cases h01 : e j ∈ ({e 0, e 1} : Finset V)
        · exact Finset.disjoint_left.mp hd01 (by simp) h01
        · exact Finset.disjoint_left.mp hdS' (by simp) (Finset.mem_sdiff.mpr ⟨hj, h01⟩)
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS hyS
      exact hno (rainbow3_of_three_edges h0 h1 h2 ⟨hac, had, hbc, hbd⟩
        ⟨Ne.symm hxS.1, Ne.symm hyS.1, Ne.symm hxS.2.1, Ne.symm hyS.2.1⟩
        ⟨Ne.symm hxS.2.2.1, Ne.symm hyS.2.2.1, Ne.symm hxS.2.2.2, Ne.symm hyS.2.2.2⟩)
    rcases hdisj3 with h | h | h
    · exact hpick 2 3 hb23 (dp 2 3 0 1 (by decide) (by decide) (by decide) (by decide)) h
    · exact hpick 4 5 hb45 (dp 4 5 0 1 (by decide) (by decide) (by decide) (by decide)) h
    · exact hpick 6 7 hb67 (dp 6 7 0 1 (by decide) (by decide) (by decide) (by decide)) h
  have hdisj02 : ¬ (F 0).Adj (e 0) (e 1) := fun h =>
    Set.disjoint_left.mp (hdisj 0 2 (by decide)) ((F 0).mem_edgeSet.mpr h) ((F 2).mem_edgeSet.mpr hb01)
  have hdisj12 : ¬ (F 1).Adj (e 0) (e 1) := fun h =>
    Set.disjoint_left.mp (hdisj 1 2 (by decide)) ((F 1).mem_edgeSet.mpr h) ((F 2).mem_edgeSet.mpr hb01)
  by_cases h0ge3 : 3 ≤ (F 0).degree (e 0) + (F 0).degree (e 1)
  · exact p4_2p2_local_core (F 0) (F 1) hb01.ne hdisj02 hdisj12
      (hdeg 0 _) (hdeg 0 _) (hdeg 1 _) (hdeg 1 _) h0ge3 (by dsimp only [ds] at hb0_eq; omega) hnopair_B0
  · refine p4_2p2_local_core (F 1) (F 0) hb01.ne hdisj12 hdisj02
      (hdeg 1 _) (hdeg 1 _) (hdeg 0 _) (hdeg 0 _) (by dsimp only [ds] at hb0_eq; omega)
      (by dsimp only [ds] at hb0_eq; omega) ?_
    intro a b c d h1 h0 ha hc ⟨hac, had, hbc, hbd⟩
    exact hnopair_B0 c d a b h0 h1 hc ha ⟨hac.symm, hbc.symm, had.symm, hbd.symm⟩

-- ============================================================
-- Section 3: Step 2 - Zero-Escape Lemma for the 4 Core Types
-- ============================================================

def inX {V : Type*} (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ X ∧ b ∈ X
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance inX_dec {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (X : Finset V) : DecidableRel (inX G X).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ a ∈ X ∧ b ∈ X))

@[simp]
lemma inX_adj {V : Type*} (G : SimpleGraph V) (X : Finset V) (a b : V) :
    (inX G X).Adj a b ↔ G.Adj a b ∧ a ∈ X ∧ b ∈ X := Iff.rfl

lemma inX_le {V : Type*} (G : SimpleGraph V) (X : Finset V) : inX G X ≤ G :=
  fun _ _ h => h.1

def outX {V : Type*} (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X))
  symm := ⟨fun _ _ h => ⟨h.1.symm, Or.elim h.2 (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance outX_dec {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (X : Finset V) : DecidableRel (outX G X).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ ((a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X))))

@[simp]
lemma outX_adj {V : Type*} (G : SimpleGraph V) (X : Finset V) (a b : V) :
    (outX G X).Adj a b ↔ G.Adj a b ∧ ((a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X)) := Iff.rfl

lemma outX_le {V : Type*} (G : SimpleGraph V) (X : Finset V) : outX G X ≤ G :=
  fun _ _ h => h.1

lemma edgeFinset_card_inX_add_outX {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (hnoZ : ∀ u v : V, G.Adj u v → u ∈ X ∨ v ∈ X) :
    (inX G X).edgeFinset.card + (outX G X).edgeFinset.card = G.edgeFinset.card := by
  have hpart : G.edgeFinset = (inX G X).edgeFinset ∪ (outX G X).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      inX_adj, outX_adj]
    constructor
    · intro hab
      rcases hnoZ a b hab with ha | hb
      · by_cases hb : b ∈ X
        · exact Or.inl ⟨hab, ha, hb⟩
        · exact Or.inr ⟨hab, Or.inl ⟨ha, hb⟩⟩
      · by_cases ha : a ∈ X
        · exact Or.inl ⟨hab, ha, hb⟩
        · exact Or.inr ⟨hab, Or.inr ⟨ha, hb⟩⟩
    · rintro (⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
  have hdisj : Disjoint (inX G X).edgeFinset (outX G X).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, inX_adj, outX_adj] at h1 h2
    rcases h2.2 with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact hb h1.2.2
    · exact ha h1.2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]

lemma degree_eq_inX_add_outX {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {x : V} (hx : x ∈ X) :
    (inX G X).degree x + (outX G X).degree x = G.degree x := by
  have hpart : G.neighborFinset x = (inX G X).neighborFinset x ∪ (outX G X).neighborFinset x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, inX_adj, outX_adj]
    constructor
    · intro hy
      by_cases hyX : y ∈ X
      · exact Or.inl ⟨hy, hx, hyX⟩
      · exact Or.inr ⟨hy, Or.inl ⟨hx, hyX⟩⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hdisj : Disjoint ((inX G X).neighborFinset x) ((outX G X).neighborFinset x) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [SimpleGraph.mem_neighborFinset, inX_adj, outX_adj] at h1 h2
    rcases h2.2 with ⟨_, hy⟩ | ⟨hx', _⟩
    · exact hy h1.2.2
    · exact hx' hx
  rw [← G.card_neighborFinset_eq_degree, ← (inX G X).card_neighborFinset_eq_degree,
      ← (outX G X).card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]

def HasThreeMatchingIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ a1 b1 a2 b2 a3 b3 : V,
    G.Adj a1 b1 ∧ G.Adj a2 b2 ∧ G.Adj a3 b3 ∧
    a1 ∈ X ∧ b1 ∈ X ∧ a2 ∈ X ∧ b2 ∈ X ∧ a3 ∈ X ∧ b3 ∈ X ∧
    Disjoint ({a1, b1} : Finset V) ({a2, b2} : Finset V) ∧
    Disjoint ({a1, b1} : Finset V) ({a3, b3} : Finset V) ∧
    Disjoint ({a2, b2} : Finset V) ({a3, b3} : Finset V)

private lemma miss_three_matching {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) (X : Finset V) (h3 : HasThreeMatchingIn (F 2) X)
    (hno : ¬ HasRainbow3 F)
    {a b c d : V} (h0 : (F 0).Adj a b) (h1 : (F 1).Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hle2 : ({a, b, c, d} ∩ X).card ≤ 2) : False := by
  obtain ⟨a1, b1, a2, b2, a3, b3, he1, he2, he3, ha1, hb1, ha2, hb2, ha3, hb3, d12, d13, d23⟩ := h3
  let S : Finset V := {a, b, c, d}
  have hdisj3 := exists_disjoint_3 (S ∩ X) {a1, b1} {a2, b2} {a3, b3} d12 d13 d23 hle2
  have hpick : ∀ x y : V, (F 2).Adj x y → x ∈ X → y ∈ X →
      Disjoint ({x, y} : Finset V) (S ∩ X) → False := by
    intro x y h2 hxX hyX hd
    have hxS : x ∉ S := fun hx => Finset.disjoint_left.mp hd (by simp) (Finset.mem_inter.mpr ⟨hx, hxX⟩)
    have hyS : y ∉ S := fun hy => Finset.disjoint_left.mp hd (by simp) (Finset.mem_inter.mpr ⟨hy, hyX⟩)
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS hyS
    exact hno (rainbow3_of_three_edges h0 h1 h2 ⟨hac, had, hbc, hbd⟩
      ⟨Ne.symm hxS.1, Ne.symm hyS.1, Ne.symm hxS.2.1, Ne.symm hyS.2.1⟩
      ⟨Ne.symm hxS.2.2.1, Ne.symm hyS.2.2.1, Ne.symm hxS.2.2.2, Ne.symm hyS.2.2.2⟩)
  rcases hdisj3 with h | h | h
  · exact hpick a1 b1 he1 ha1 hb1 h
  · exact hpick a2 b2 he2 ha2 hb2 h
  · exact hpick a3 b3 he3 ha3 hb3 h

private lemma no_edges_inZ {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdeg : ∀ i v, (F i).degree v ≤ 2) (hcard : ∀ i, (F i).edgeFinset.card = 5)
    (hno : ¬ HasRainbow3 F) (X : Finset V) (h3 : HasThreeMatchingIn (F 2) X) :
    ∀ k : Fin 2, ∀ u v : V, (F k.castSucc).Adj u v → u ∈ X ∨ v ∈ X := by
  intro k u v huv
  by_contra hnot
  push Not at hnot
  have hinter0 : ({u, v} ∩ X).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl, hzX⟩
    · exact hnot.1 hzX
    · exact hnot.2 hzX
  have hcard_union : ∀ S T : Finset V, ((S ∪ T) ∩ X).card ≤ (S ∩ X).card + (T ∩ X).card := by
    intro S T; rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
  fin_cases k
  · let G1 := delVerts (F 1) {u, v}
    have hG1c : 1 ≤ G1.edgeFinset.card := by
      have := card_edgeFinset_delVerts_ge (F 1) {u, v}
      rw [hcard 1, Finset.sum_pair huv.ne] at this
      change 5 - ((F 1).degree u + (F 1).degree v) ≤ G1.edgeFinset.card at this
      have := hdeg 1 u; have := hdeg 1 v; omega
    obtain ⟨c, d, hcd⟩ := exists_adj_of_one_le_card G1 hG1c
    rw [delVerts_adj] at hcd
    rcases hcd with ⟨hcd_adj, hc, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
    have heq4 : ({u, v, c, d} : Finset V) = {u, v} ∪ {c, d} := by
      rw [Finset.insert_union, Finset.singleton_union]
    have hcd_le : ({c, d} ∩ X).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
    have hle2 : ({u, v, c, d} ∩ X).card ≤ 2 := by
      rw [heq4]; exact (hcard_union {u, v} {c, d}).trans (by omega)
    exact miss_three_matching F X h3 hno huv hcd_adj (Ne.symm hc.1) (Ne.symm hd.1) (Ne.symm hc.2) (Ne.symm hd.2) hle2
  · let G0 := delVerts (F 0) {u, v}
    have hG0c : 1 ≤ G0.edgeFinset.card := by
      have := card_edgeFinset_delVerts_ge (F 0) {u, v}
      rw [hcard 0, Finset.sum_pair huv.ne] at this
      change 5 - ((F 0).degree u + (F 0).degree v) ≤ G0.edgeFinset.card at this
      have := hdeg 0 u; have := hdeg 0 v; omega
    obtain ⟨a, b, hab⟩ := exists_adj_of_one_le_card G0 hG0c
    rw [delVerts_adj] at hab
    rcases hab with ⟨hab_adj, ha, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
    have heq4 : ({a, b, u, v} : Finset V) = {a, b} ∪ {u, v} := by
      rw [Finset.insert_union, Finset.singleton_union]
    have hab_le : ({a, b} ∩ X).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
    have hle2 : ({a, b, u, v} ∩ X).card ≤ 2 := by
      rw [heq4]; exact (hcard_union {a, b} {u, v}).trans (by omega)
    exact miss_three_matching F X h3 hno hab_adj huv ha.1 ha.2 hb.1 hb.2 hle2

private lemma outX_no_rainbow2 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) (X : Finset V)
    (h3 : HasThreeMatchingIn (F 2) X) (hno : ¬ HasRainbow3 F) :
    ¬ HasRainbow2 (outX (F 0) X) (outX (F 1) X) := by
  rintro ⟨u0, v0, u1, v1, h0, h1, h01, h02, h03, h04⟩
  rw [outX_adj] at h0 h1
  have hle1 : ({u0, v0} ∩ X).card ≤ 1 := by
    rcases h0.2 with ⟨_, hv0⟩ | ⟨hu0, _⟩
    · have hsub : {u0, v0} ∩ X ⊆ ({u0} : Finset V) := by
        intro z hz; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨rfl | rfl, hzX⟩
        · simp
        · exact (hv0 hzX).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : {u0, v0} ∩ X ⊆ ({v0} : Finset V) := by
        intro z hz; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨rfl | rfl, hzX⟩
        · exact (hu0 hzX).elim
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
  have hle1' : ({u1, v1} ∩ X).card ≤ 1 := by
    rcases h1.2 with ⟨_, hv1⟩ | ⟨hu1, _⟩
    · have hsub : {u1, v1} ∩ X ⊆ ({u1} : Finset V) := by
        intro z hz; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨rfl | rfl, hzX⟩
        · simp
        · exact (hv1 hzX).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : {u1, v1} ∩ X ⊆ ({v1} : Finset V) := by
        intro z hz; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨rfl | rfl, hzX⟩
        · exact (hu1 hzX).elim
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
  have heq4 : ({u0, v0, u1, v1} : Finset V) = {u0, v0} ∪ {u1, v1} := by
    rw [Finset.insert_union, Finset.singleton_union]
  have hle2 : ({u0, v0, u1, v1} ∩ X).card ≤ 2 := by
    rw [heq4, Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (by omega)
  exact miss_three_matching F X h3 hno h0.1 h1.1 h01 h02 h03 h04 hle2

private lemma out_edge_forces_cover {V : Type*}
    (F : Fin 3 → SimpleGraph V) (X : Finset V)
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hno : ¬ HasRainbow3 F)
    {k : Fin 2} {x z u v : V}
    (hxz : (outX (F k.castSucc) X).Adj x z) (_hx : x ∈ X) (hz : z ∉ X)
    (huv : (inX (F (1 - k).castSucc) X).Adj u v) (hux : u ≠ x) (hvx : v ≠ x) :
    ¬ (F 2).Adj u v ∧
    ∀ a b : V, (F 2).Adj a b → a ∈ X → b ∈ X →
      a = x ∨ b = x ∨ a = u ∨ a = v ∨ b = u ∨ b = v := by
  have hne : ¬ (F 2).Adj u v := by
    intro h2
    have hd : Disjoint (F (1 - k).castSucc).edgeSet (F 2).edgeSet := by
      apply hdisj; fin_cases k <;> decide
    exact Set.disjoint_left.mp hd ((F (1 - k).castSucc).mem_edgeSet.mpr huv.1)
      ((F 2).mem_edgeSet.mpr h2)
  refine ⟨hne, fun a b hab haX hbX => ?_⟩
  by_contra hmiss
  push Not at hmiss
  have haz : a ≠ z := fun h => hz (h ▸ haX)
  have hbz : b ≠ z := fun h => hz (h ▸ hbX)
  have huz : u ≠ z := fun h => hz (h ▸ huv.2.1)
  have hvz : v ≠ z := fun h => hz (h ▸ huv.2.2)
  fin_cases k
  · exact hno (rainbow3_of_three_edges hxz.1 huv.1 hab
      ⟨hux.symm, hvx.symm, huz.symm, hvz.symm⟩
      ⟨hmiss.1.symm, hmiss.2.1.symm, haz.symm, hbz.symm⟩
      ⟨hmiss.2.2.1.symm, hmiss.2.2.2.2.1.symm, hmiss.2.2.2.1.symm, hmiss.2.2.2.2.2.symm⟩)
  · exact hno (rainbow3_of_three_edges huv.1 hxz.1 hab
      ⟨hux, huz, hvx, hvz⟩
      ⟨hmiss.2.2.1.symm, hmiss.2.2.2.2.1.symm, hmiss.2.2.2.1.symm, hmiss.2.2.2.2.2.symm⟩
      ⟨hmiss.1.symm, hmiss.2.1.symm, haz.symm, hbz.symm⟩)

private lemma cover_path3 {V : Type*}
    {a b c x y : V} (hac : a ≠ c)
    (h1 : x = a ∨ x = b ∨ y = a ∨ y = b)
    (h2 : x = b ∨ x = c ∨ y = b ∨ y = c) :
    x = b ∨ y = b ∨ s(x, y) = s(a, c) := by
  rcases h1 with hxa | hxb | hya | hyb
  · rcases h2 with hxb2 | hxc | hyb2 | hyc
    · exact Or.inl hxb2
    · exact (hac (hxa ▸ hxc)).elim
    · exact Or.inr (Or.inl hyb2)
    · exact Or.inr (Or.inr (by rw [hxa, hyc]))
  · exact Or.inl hxb
  · rcases h2 with hxb2 | hxc | hyb2 | hyc
    · exact Or.inl hxb2
    · exact Or.inr (Or.inr (by rw [hya, hxc, Sym2.eq_swap]))
    · exact Or.inr (Or.inl hyb2)
    · exact (hac (hya ▸ hyc)).elim
  · exact Or.inr (Or.inl hyb)

private lemma cover_path4 {V : Type*}
    {a b c d x y : V} (hbc : s(x, y) ≠ s(b, c))
    (h1 : x = a ∨ x = b ∨ y = a ∨ y = b)
    (h2 : x = b ∨ x = c ∨ y = b ∨ y = c)
    (h3 : x = c ∨ x = d ∨ y = c ∨ y = d)
    (hac : a ≠ c) (hbc_ne : b ≠ c) (hbd : b ≠ d) :
    s(x, y) = s(a, c) ∨ s(x, y) = s(b, d) := by
  rcases cover_path3 hac h1 h2 with hxb | hyb | heq
  · rcases h3 with hxc | hxd | hyc | hyd
    · exact (hbc_ne (hxb ▸ hxc)).elim
    · exact (hbd (hxb ▸ hxd)).elim
    · exact (hbc (by rw [hxb, hyc])).elim
    · exact Or.inr (by rw [hxb, hyd])
  · rcases h3 with hxc | hxd | hyc | hyd
    · exact (hbc (by rw [hyb, hxc, Sym2.eq_swap])).elim
    · exact Or.inr (by rw [hyb, hxd, Sym2.eq_swap])
    · exact (hbc_ne (hyb ▸ hyc)).elim
    · exact (hbd (hyb ▸ hyd)).elim
  · exact Or.inl heq

private lemma cover_path5 {V : Type*}
    {a b c d e x y : V}
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e)
    (h1 : x = a ∨ x = b ∨ y = a ∨ y = b)
    (h2 : x = b ∨ x = c ∨ y = b ∨ y = c)
    (h3 : x = c ∨ x = d ∨ y = c ∨ y = d)
    (h4 : x = d ∨ x = e ∨ y = d ∨ y = e) :
    s(x, y) = s(b, d) := by
  rcases cover_path3 hac h1 h2 with hxb | hyb | heq1
  · rcases cover_path3 hce h3 h4 with hxd | hyd | heq2
    · exact (hbd (hxb ▸ hxd)).elim
    · rw [hxb, hyd]
    · rw [Sym2.eq_iff] at heq2
      rcases heq2 with ⟨hxc, _⟩ | ⟨hxe, _⟩
      · exact (hbc (hxb ▸ hxc)).elim
      · exact (hbe (hxb ▸ hxe)).elim
  · rcases cover_path3 hce h3 h4 with hxd | hyd | heq2
    · rw [hyb, hxd, Sym2.eq_swap]
    · exact (hbd (hyb ▸ hyd)).elim
    · rw [Sym2.eq_iff] at heq2
      rcases heq2 with ⟨_, hye⟩ | ⟨_, hyc⟩
      · exact (hbe (hyb ▸ hye)).elim
      · exact (hbc (hyb ▸ hyc)).elim
  · rw [Sym2.eq_iff] at heq1
    exfalso
    rcases heq1 with ⟨hxa, hyc⟩ | ⟨hxc, hya⟩
    · rcases h4 with hxd | hxe | hyd | hye
      · exact had (hxa ▸ hxd)
      · exact hae (hxa ▸ hxe)
      · exact hcd (hyc ▸ hyd)
      · exact hce (hyc ▸ hye)
    · rcases h4 with hxd | hxe | hyd | hye
      · exact hcd (hxc ▸ hxd)
      · exact hce (hxc ▸ hxe)
      · exact had (hya ▸ hyd)
      · exact hae (hya ▸ hye)

private lemma zero_escape_mode1_setup {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (_hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5)
    (hno : ¬ HasRainbow3 F)
    (X : Finset V) (h3 : HasThreeMatchingIn (F 2) X)
    (B_table : V → Finset (Sym2 V))
    (hB_le2 : ∀ x ∈ X, (B_table x).card ≤ 2)
    (hB_avoid : ∀ x ∈ X, ∀ u v : V, s(u, v) ∈ B_table x → u ≠ x ∧ v ≠ x)
    (hB_sub : ∀ k : Fin 2, ∀ x z u v : V,
      (outX (F k.castSucc) X).Adj x z → x ∈ X → z ∉ X →
      (inX (F (1 - k).castSucc) X).Adj u v → u ≠ x → v ≠ x → s(u, v) ∈ B_table x)
    (hB_Ib : ∀ x y : V, x ∈ X → y ∈ X → x ≠ y →
      Disjoint (B_table x) (B_table y) ∨
      ((B_table x ∩ B_table y).card ≤ 1 ∧
        (∀ u v, s(u, v) ∈ B_table y → u ≠ x ∧ v ≠ x) ∧
        (∀ u v, s(u, v) ∈ B_table x → u ≠ y ∧ v ≠ y) ∧
        (F 2).Adj x y)) :
    (∀ k : Fin 2, (outX (F k.castSucc) X).edgeFinset = ∅) ∨
    (∃ z x0 x0' x1 x1' : V, z ∉ X ∧ x0 ∈ X ∧ x0' ∈ X ∧ x1 ∈ X ∧ x1' ∈ X ∧
      x0 ≠ x0' ∧ x1 ≠ x1' ∧ x0 ≠ x1 ∧ x0 ≠ x1' ∧ x0' ≠ x1 ∧ x0' ≠ x1' ∧
      (outX (F 0) X).edgeFinset = {s(z, x0), s(z, x0')} ∧
      (outX (F 1) X).edgeFinset = {s(z, x1), s(z, x1')} ∧
      (inX (F 0) X).edgeFinset.card = 3 ∧ (inX (F 1) X).edgeFinset.card = 3) ∨
    (∃ (k0 : Fin 2) (x1 z1 : V), x1 ∈ X ∧ z1 ∉ X ∧
      (outX (F k0.castSucc) X).edgeFinset = {s(x1, z1)} ∧
      (inX (F k0.castSucc) X).edgeFinset.card = 4 ∧
      (inX (F k0.castSucc) X).degree x1 ≤ 1 ∧
      1 ≤ (outX (F (1 - k0).castSucc) X).edgeFinset.card ∧
      (outX (F (1 - k0).castSucc) X).edgeFinset.card ≤ 2 ∧
      (∀ x2 : V, (outX (F (1 - k0).castSucc) X).Adj x2 z1 → x2 ∈ X →
        x2 ≠ x1 ∧ (B_table x2).card = 2 ∧
        B_table x2 ⊆ (inX (F k0.castSucc) X).edgeFinset ∧
        (inX (F k0.castSucc) X).degree x2 = 2) ∧
      (∀ x2 z2 : V, (outX (F (1 - k0).castSucc) X).Adj x2 z2 → x2 ∈ X → z2 ∉ X → z2 = z1) ∧
      ((outX (F (1 - k0).castSucc) X).edgeFinset.card = 1 →
        (B_table x1).card = 2 ∧
        B_table x1 ⊆ (inX (F (1 - k0).castSucc) X).edgeFinset ∧
        (inX (F (1 - k0).castSucc) X).degree x1 = 2)) := by
  have hnoZ := no_edges_inZ F hdeg hcard hno X h3
  have hsum_card : ∀ k : Fin 2,
      (inX (F k.castSucc) X).edgeFinset.card + (outX (F k.castSucc) X).edgeFinset.card = 5 := fun k => by
    rw [edgeFinset_card_inX_add_outX _ X (hnoZ k), hcard k.castSucc]
  have hno_r2 := outX_no_rainbow2 F X h3 hno
  have h_in_bound : ∀ k : Fin 2, ∀ x z : V, (outX (F k.castSucc) X).Adj x z → x ∈ X → z ∉ X →
      (inX (F (1 - k).castSucc) X).edgeFinset ⊆
        ((inX (F (1 - k).castSucc) X).neighborFinset x).image (fun w => s(x, w)) ∪ B_table x := by
    intro k x z hxz hx hz e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [Finset.mem_union]
    by_cases hux : u = x
    · left; rw [hux]; exact Finset.mem_image_of_mem _ (((inX _ X).mem_neighborFinset _ _).mpr (hux ▸ he))
    · by_cases hvx : v = x
      · left; rw [hvx, Finset.mem_image]
        exact ⟨u, ((inX _ X).mem_neighborFinset _ _).mpr (hvx ▸ he.symm), Sym2.eq_swap⟩
      · right; exact hB_sub k x z u v hxz hx hz he hux hvx
  have h_in_le4 : ∀ k : Fin 2, ∀ x z : V, (outX (F k.castSucc) X).Adj x z → x ∈ X → z ∉ X →
      (inX (F (1 - k).castSucc) X).edgeFinset.card ≤ 4 := by
    intro k x z hxz hx hz
    have hsub := h_in_bound k x z hxz hx hz
    have h1 : (((inX (F (1 - k).castSucc) X).neighborFinset x).image (fun w => s(x, w))).card ≤ 2 := by
      refine Finset.card_image_le.trans ?_
      rw [(inX (F (1 - k).castSucc) X).card_neighborFinset_eq_degree]
      exact (degree_le_of_le (inX_le _ _) x).trans (hdeg _ x)
    have h2 := hB_le2 x hx
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
  have hboth_nonempty : ∀ k : Fin 2, (outX (F k.castSucc) X).edgeFinset.Nonempty →
      (outX (F (1 - k).castSucc) X).edgeFinset.Nonempty := by
    intro k ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, outX_adj] at he
    have h4 : (inX (F (1 - k).castSucc) X).edgeFinset.card ≤ 4 := by
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact h_in_le4 k u v ⟨he.1, Or.inl ⟨hu, hv⟩⟩ hu hv
      · exact h_in_le4 k v u ⟨he.1.symm, Or.inl ⟨hv, hu⟩⟩ hv hu
    have hsc := hsum_card (1 - k)
    exact Finset.card_pos.mp (by omega)
  by_cases hempty : (outX (F 0) X).edgeFinset = ∅ ∧ (outX (F 1) X).edgeFinset = ∅
  · left; intro k; fin_cases k <;> [exact hempty.1; exact hempty.2]
  · right
    have hpos0 : 1 ≤ (outX (F 0) X).edgeFinset.card := by
      by_contra h0
      have he0 : (outX (F 0) X).edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
      have hne1 : (outX (F 1) X).edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h1 => hempty ⟨he0, h1⟩)
      obtain ⟨w0, h0m⟩ := hboth_nonempty 1 hne1
      change w0 ∈ (outX (F 0) X).edgeFinset at h0m
      rw [he0] at h0m
      simp at h0m
    have hpos1 : 1 ≤ (outX (F 1) X).edgeFinset.card := by
      obtain ⟨w1, h1m⟩ := hboth_nonempty 0 (Finset.card_pos.mp hpos0)
      change w1 ∈ (outX (F 1) X).edgeFinset at h1m
      exact Finset.card_pos.mpr ⟨w1, h1m⟩
    by_cases hge2 : 2 ≤ (outX (F 0) X).edgeFinset.card ∧ 2 ≤ (outX (F 1) X).edgeFinset.card
    · left
      let Z : Finset V := Finset.univ \ X
      have hXZ : Disjoint X Z := disjoint_sdiff_self_right
      have hbip : ∀ k : Fin 2, ∀ u v, (outX (F k.castSucc) X).Adj u v →
          (u ∈ X ∧ v ∈ Z) ∨ (u ∈ Z ∧ v ∈ X) := by
        intro k u v huv
        rw [outX_adj] at huv
        rcases huv.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
        · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, hv⟩
      have hdisj01 : Disjoint (outX (F 0) X).edgeSet (outX (F 1) X).edgeSet :=
        (hdisj 0 1 (by decide)).mono (SimpleGraph.edgeSet_mono (outX_le _ _))
          (SimpleGraph.edgeSet_mono (outX_le _ _))
      obtain ⟨hA2, hB2, hlem12⟩ := lemma12 (outX (F 0) X) (outX (F 1) X) X Z hXZ
        (hbip 0) (hbip 1) hdisj01
        (fun v => (degree_le_of_le (outX_le _ _) v).trans (hdeg 0 v))
        (fun v => (degree_le_of_le (outX_le _ _) v).trans (hdeg 1 v))
        hge2.1 hge2.2 hno_r2
      have hin0 : (inX (F 0) X).edgeFinset.card = 3 := by
        have hsc := hsum_card 0
        change (inX (F 0) X).edgeFinset.card + (outX (F 0) X).edgeFinset.card = 5 at hsc
        omega
      have hin1 : (inX (F 1) X).edgeFinset.card = 3 := by
        have hsc := hsum_card 1
        change (inX (F 1) X).edgeFinset.card + (outX (F 1) X).edgeFinset.card = 5 at hsc
        omega
      rcases hlem12 with ⟨y, x1, x2, z1, z2, hyXZ, hx12, hz12, hAeq, hBeq, hyX, hyZ⟩ |
          ⟨x1, x2, z1, z2, hx1, hx2, hz1, hz2, hx12, hz12, hAeq, hBeq⟩
      · rcases hyXZ with hyX' | hyZ'
        · exfalso
          obtain ⟨hx1Z, hx2Z, hz1Z, _⟩ := hyX hyX'
          have hAx1 : (outX (F 0) X).Adj y x1 := SimpleGraph.mem_edgeFinset.mp (by rw [hAeq]; exact Finset.mem_insert_self _ _)
          have hAx2 : (outX (F 0) X).Adj y x2 := SimpleGraph.mem_edgeFinset.mp (by rw [hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hBz1 : (outX (F 1) X).Adj y z1 := SimpleGraph.mem_edgeFinset.mp (by rw [hBeq]; exact Finset.mem_insert_self _ _)
          have hout0_deg2 : 2 ≤ (outX (F 0) X).degree y := by
            have hsub : ({x1, x2} : Finset V) ⊆ (outX (F 0) X).neighborFinset y := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact ((outX (F 0) X).mem_neighborFinset _ _).mpr hAx1
              · exact ((outX (F 0) X).mem_neighborFinset _ _).mpr hAx2
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hx12, (outX (F 0) X).card_neighborFinset_eq_degree] at this
          have hin0_deg0 : (inX (F 0) X).degree y = 0 := by
            have hd := degree_eq_inX_add_outX (F 0) X hyX'
            have hd2 := hdeg 0 y
            omega
          have hsubB : (inX (F 0) X).edgeFinset ⊆ B_table y := by
            intro e he
            induction e using Sym2.ind with | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at he
            have huy : u ≠ y := fun heq => by
              have hmem : v ∈ (inX (F 0) X).neighborFinset y := ((inX (F 0) X).mem_neighborFinset _ _).mpr (heq ▸ he)
              rw [← (inX (F 0) X).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hin0_deg0
              exact hin0_deg0 v hmem
            have hvy : v ≠ y := fun heq => by
              have hmem : u ∈ (inX (F 0) X).neighborFinset y := ((inX (F 0) X).mem_neighborFinset _ _).mpr (heq ▸ he.symm)
              rw [← (inX (F 0) X).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hin0_deg0
              exact hin0_deg0 u hmem
            exact hB_sub 1 y z1 u v hBz1 hyX' (Finset.mem_sdiff.mp hz1Z).2 he huy hvy
          have := (Finset.card_le_card hsubB).trans (hB_le2 y hyX')
          omega
        · obtain ⟨hx1X, hx2X, hz1X, hz2X⟩ := hyZ hyZ'
          have hy_notX : y ∉ X := (Finset.mem_sdiff.mp hyZ').2
          have hdisj_sets : ∀ a ∈ ({x1, x2} : Finset V), a ∉ ({z1, z2} : Finset V) := by
            intro a ha hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            have hAa_mem : s(y, a) ∈ (outX (F 0) X).edgeFinset := by
              rw [hAeq]; rcases ha with rfl | rfl <;> simp
            have hBa_mem : s(y, a) ∈ (outX (F 1) X).edgeFinset := by
              rw [hBeq]; rcases hb with rfl | rfl <;> simp
            have hAa : (outX (F 0) X).Adj y a := SimpleGraph.mem_edgeFinset.mp hAa_mem
            have hBa : (outX (F 1) X).Adj y a := SimpleGraph.mem_edgeFinset.mp hBa_mem
            exact Set.disjoint_left.mp (hdisj 0 1 (by decide)) ((F 0).mem_edgeSet.mpr hAa.1) ((F 1).mem_edgeSet.mpr hBa.1)
          have h11 : x1 ≠ z1 := fun h => hdisj_sets x1 (by simp) (h ▸ by simp)
          have h12 : x1 ≠ z2 := fun h => hdisj_sets x1 (by simp) (h ▸ by simp)
          have h21 : x2 ≠ z1 := fun h => hdisj_sets x2 (by simp) (h ▸ by simp)
          have h22 : x2 ≠ z2 := fun h => hdisj_sets x2 (by simp) (h ▸ by simp)
          exact ⟨y, x1, x2, z1, z2, hy_notX, hx1X, hx2X, hz1X, hz2X, hx12, hz12,
            h11, h12, h21, h22, hAeq, hBeq, hin0, hin1⟩
      · exfalso
        have hz1' : z1 ∉ X := (Finset.mem_sdiff.mp hz1).2
        have hz2' : z2 ∉ X := (Finset.mem_sdiff.mp hz2).2
        have hBx1z2 : (outX (F 1) X).Adj x1 z2 := SimpleGraph.mem_edgeFinset.mp (by rw [hBeq]; exact Finset.mem_insert_self _ _)
        have hBx2z1 : (outX (F 1) X).Adj x2 z1 := SimpleGraph.mem_edgeFinset.mp (by rw [hBeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hd0_x1 : (inX (F 0) X).degree x1 ≤ 1 := by
          have hAx1 : (outX (F 0) X).Adj x1 z1 := SimpleGraph.mem_edgeFinset.mp (by rw [hAeq]; exact Finset.mem_insert_self _ _)
          have hpos : 1 ≤ (outX (F 0) X).degree x1 := by
            rw [← (outX (F 0) X).card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨z1, ((outX (F 0) X).mem_neighborFinset _ _).mpr hAx1⟩
          have hd := degree_eq_inX_add_outX (F 0) X hx1
          have hd2 := hdeg 0 x1
          omega
        have hd0_x2 : (inX (F 0) X).degree x2 ≤ 1 := by
          have hAx2 : (outX (F 0) X).Adj x2 z2 := SimpleGraph.mem_edgeFinset.mp (by rw [hAeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hpos : 1 ≤ (outX (F 0) X).degree x2 := by
            rw [← (outX (F 0) X).card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨z2, ((outX (F 0) X).mem_neighborFinset _ _).mpr hAx2⟩
          have hd := degree_eq_inX_add_outX (F 0) X hx2
          have hd2 := hdeg 0 x2
          omega
        rcases hB_Ib x1 x2 hx1 hx2 hx12 with hdisjB | ⟨hcap, hny, hnx, h2adj⟩
        · have hsub : (inX (F 0) X).edgeFinset ⊆
              ((inX (F 0) X).neighborFinset x1).image (fun w => s(x1, w)) ∪
              ((inX (F 0) X).neighborFinset x2).image (fun w => s(x2, w)) := by
            intro e he
            induction e using Sym2.ind with | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at he
            by_cases h1 : u = x1 ∨ v = x1
            · rw [Finset.mem_union]; left
              rcases h1 with rfl | rfl
              · exact Finset.mem_image_of_mem _ (((inX _ X).mem_neighborFinset _ _).mpr he)
              · rw [Finset.mem_image]; exact ⟨u, ((inX _ X).mem_neighborFinset _ _).mpr he.symm, Sym2.eq_swap⟩
            · by_cases h2 : u = x2 ∨ v = x2
              · rw [Finset.mem_union]; right
                rcases h2 with rfl | rfl
                · exact Finset.mem_image_of_mem _ (((inX _ X).mem_neighborFinset _ _).mpr he)
                · rw [Finset.mem_image]; exact ⟨u, ((inX _ X).mem_neighborFinset _ _).mpr he.symm, Sym2.eq_swap⟩
              · push Not at h1 h2
                have hb1 := hB_sub 1 x1 z2 u v hBx1z2 hx1 hz2' he h1.1 h1.2
                have hb2 := hB_sub 1 x2 z1 u v hBx2z1 hx2 hz1' he h2.1 h2.2
                exact (Finset.disjoint_left.mp hdisjB hb1 hb2).elim
          have hle2 : (inX (F 0) X).edgeFinset.card ≤ 2 := by
            have ha := Finset.card_image_le (s := (inX (F 0) X).neighborFinset x1) (f := fun w => s(x1, w))
            have hb := Finset.card_image_le (s := (inX (F 0) X).neighborFinset x2) (f := fun w => s(x2, w))
            rw [(inX (F 0) X).card_neighborFinset_eq_degree] at ha hb
            exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
          omega
        · have hsub : (inX (F 0) X).edgeFinset ⊆ B_table x1 ∩ B_table x2 := by
            intro e he
            induction e using Sym2.ind with | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at he
            have hnot_12 : s(u, v) ≠ s(x1, x2) := fun heq =>
              Set.disjoint_left.mp (hdisj 0 2 (by decide)) (heq ▸ (F 0).mem_edgeSet.mpr he.1) ((F 2).mem_edgeSet.mpr h2adj)
            have hux1 : u ≠ x1 := fun h => by
              have hvx2 : v ≠ x2 := fun h' => hnot_12 (by rw [h, h'])
              have hb := hB_sub 1 x2 z1 u v hBx2z1 hx2 hz1' he (h.symm ▸ hx12) hvx2
              exact (hny u v hb).1 h
            have hvx1 : v ≠ x1 := fun h => by
              have hux2 : u ≠ x2 := fun h' => hnot_12 (by rw [h, h', Sym2.eq_swap])
              have hb := hB_sub 1 x2 z1 u v hBx2z1 hx2 hz1' he hux2 (h.symm ▸ hx12)
              exact (hny u v hb).2 h
            have hux2 : u ≠ x2 := fun h => by
              have hb := hB_sub 1 x1 z2 u v hBx1z2 hx1 hz2' he hux1 hvx1
              exact (hnx u v hb).1 h
            have hvx2 : v ≠ x2 := fun h => by
              have hb := hB_sub 1 x1 z2 u v hBx1z2 hx1 hz2' he hux1 hvx1
              exact (hnx u v hb).2 h
            exact Finset.mem_inter.mpr ⟨hB_sub 1 x1 z2 u v hBx1z2 hx1 hz2' he hux1 hvx1,
              hB_sub 1 x2 z1 u v hBx2z1 hx2 hz1' he hux2 hvx2⟩
          have := (Finset.card_le_card hsub).trans hcap
          omega
    · right
      have hmode2 : ∀ (k0 : Fin 2), (outX (F k0.castSucc) X).edgeFinset.card = 1 →
          1 ≤ (outX (F (1 - k0).castSucc) X).edgeFinset.card →
          ∃ (x1 z1 : V), x1 ∈ X ∧ z1 ∉ X ∧
            (outX (F k0.castSucc) X).edgeFinset = {s(x1, z1)} ∧
            (inX (F k0.castSucc) X).edgeFinset.card = 4 ∧
            (inX (F k0.castSucc) X).degree x1 ≤ 1 ∧
            1 ≤ (outX (F (1 - k0).castSucc) X).edgeFinset.card ∧
            (outX (F (1 - k0).castSucc) X).edgeFinset.card ≤ 2 ∧
            (∀ x2 : V, (outX (F (1 - k0).castSucc) X).Adj x2 z1 → x2 ∈ X →
              x2 ≠ x1 ∧ (B_table x2).card = 2 ∧
              B_table x2 ⊆ (inX (F k0.castSucc) X).edgeFinset ∧
              (inX (F k0.castSucc) X).degree x2 = 2) ∧
            (∀ x2 z2 : V, (outX (F (1 - k0).castSucc) X).Adj x2 z2 → x2 ∈ X → z2 ∉ X → z2 = z1) ∧
            ((outX (F (1 - k0).castSucc) X).edgeFinset.card = 1 →
              (B_table x1).card = 2 ∧
              B_table x1 ⊆ (inX (F (1 - k0).castSucc) X).edgeFinset ∧
              (inX (F (1 - k0).castSucc) X).degree x1 = 2) := by
        intro k0 hk0_1 hk1_pos
        obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp hk0_1
        have he1_mem : e1 ∈ (outX (F k0.castSucc) X).edgeFinset := by rw [he1]; simp
        induction e1 using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, outX_adj] at he1_mem
        have horient : ∃ x1 z1, x1 ∈ X ∧ z1 ∉ X ∧ (outX (F k0.castSucc) X).edgeFinset = {s(x1, z1)} := by
          rcases he1_mem.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨a, b, ha, hb, he1⟩
          · exact ⟨b, a, hb, ha, by rw [he1, Sym2.eq_swap]⟩
        obtain ⟨x1, z1, hx1, hz1, heq1⟩ := horient
        have hax1z1_mem : s(x1, z1) ∈ (outX (F k0.castSucc) X).edgeFinset := by
          rw [heq1]; exact Finset.mem_singleton_self _
        have hax1z1 : (outX (F k0.castSucc) X).Adj x1 z1 :=
          SimpleGraph.mem_edgeFinset.mp hax1z1_mem
        have hin_card4 : (inX (F k0.castSucc) X).edgeFinset.card = 4 := by
          have := hsum_card k0; omega
        have hd_x1 : (inX (F k0.castSucc) X).degree x1 ≤ 1 := by
          have hpos : 1 ≤ (outX (F k0.castSucc) X).degree x1 := by
            rw [← (outX (F k0.castSucc) X).card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨z1, ((outX (F k0.castSucc) X).mem_neighborFinset _ _).mpr hax1z1⟩
          have hd := degree_eq_inX_add_outX (F k0.castSucc) X hx1
          have hd2 := hdeg k0.castSucc x1
          omega
        have hforce_k1 : ∀ (kA kB : Fin 2), kA ≠ kB →
            (inX (F kA.castSucc) X).edgeFinset.card = 4 →
            ∀ x2 z2 : V, (outX (F kB.castSucc) X).Adj x2 z2 → x2 ∈ X → z2 ∉ X →
            (B_table x2).card = 2 ∧
            B_table x2 ⊆ (inX (F kA.castSucc) X).edgeFinset ∧
            (inX (F kA.castSucc) X).degree x2 = 2 := by
          intro kA kB hkAB hcardA x2 z2 hx2z2 hx2 hz2
          have hk_eq : 1 - kB = kA := by fin_cases kA <;> fin_cases kB <;> simp at hkAB ⊢
          have hsub : (inX (F kA.castSucc) X).edgeFinset ⊆
              ((inX (F kA.castSucc) X).neighborFinset x2).image (fun w => s(x2, w)) ∪ B_table x2 := by
            have := h_in_bound kB x2 z2 hx2z2 hx2 hz2
            rwa [hk_eq] at this
          let C := ((inX (F kA.castSucc) X).neighborFinset x2).image (fun w => s(x2, w))
          have hC_sub : C ⊆ (inX (F kA.castSucc) X).edgeFinset := by
            intro ed hed
            rw [Finset.mem_image] at hed
            obtain ⟨w, hw, rfl⟩ := hed
            exact SimpleGraph.mem_edgeFinset.mpr (((inX (F kA.castSucc) X).mem_neighborFinset _ _).mp hw)
          have hC_le : C.card ≤ (inX (F kA.castSucc) X).degree x2 := by
            rw [← (inX (F kA.castSucc) X).card_neighborFinset_eq_degree]
            exact Finset.card_image_le
          have hd2 : (inX (F kA.castSucc) X).degree x2 ≤ 2 :=
            (degree_le_of_le (inX_le (F kA.castSucc) X) x2).trans (hdeg kA.castSucc x2)
          have hb2 := hB_le2 x2 hx2
          have hcard_le : 4 ≤ C.card + (B_table x2).card := by
            have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            simpa only [hcardA] using this
          have hB2_eq : (B_table x2).card = 2 := by omega
          have hC_eq : C.card = 2 := by omega
          have hd2_eq : (inX (F kA.castSucc) X).degree x2 = 2 := by omega
          have hdisj_CB : Disjoint C (B_table x2) := by
            rw [Finset.disjoint_left]
            intro ed he1' he2'
            rw [Finset.mem_image] at he1'
            obtain ⟨w, _, rfl⟩ := he1'
            exact (hB_avoid x2 hx2 x2 w he2').1 rfl
          have hsdiff_sub : (inX (F kA.castSucc) X).edgeFinset \ C ⊆ B_table x2 := by
            intro ed hed
            rw [Finset.mem_sdiff] at hed
            rcases Finset.mem_union.mp (hsub hed.1) with h1' | h2'
            · exact (hed.2 h1').elim
            · exact h2'
          have hsdiff_card : ((inX (F kA.castSucc) X).edgeFinset \ C).card = 2 := by
            have := Finset.card_sdiff_add_card_eq_card hC_sub
            omega
          have heqB : (inX (F kA.castSucc) X).edgeFinset \ C = B_table x2 :=
            Finset.eq_of_subset_of_card_le hsdiff_sub (by rw [hsdiff_card, hB2_eq])
          have hB_subA : B_table x2 ⊆ (inX (F kA.castSucc) X).edgeFinset := by
            rw [← heqB]; exact Finset.sdiff_subset
          exact ⟨hB2_eq, hB_subA, hd2_eq⟩
        have hk0_ne : k0 ≠ 1 - k0 := by fin_cases k0 <;> decide
        have hz2_eq : ∀ x2 z2 : V, (outX (F (1 - k0).castSucc) X).Adj x2 z2 → x2 ∈ X → z2 ∉ X → z2 = z1 := by
          intro x2 z2 hx2z2 hx2 hz2
          have h2 := hforce_k1 k0 (1 - k0) hk0_ne hin_card4 x2 z2 hx2z2 hx2 hz2
          have hx12 : x2 ≠ x1 := fun heq => by rw [heq] at h2; omega
          by_contra hz12
          apply hno_r2
          fin_cases k0
          · exact ⟨x1, z1, x2, z2, hax1z1, hx2z2, hx12.symm, fun h => hz2 (h ▸ hx1),
              fun h => hz1 (h ▸ hx2), Ne.symm hz12⟩
          · exact ⟨x2, z2, x1, z1, hx2z2, hax1z1, hx12, fun h => hz1 (h ▸ hx2),
              fun h => hz2 (h ▸ hx1), hz12⟩
        have hle2_out : (outX (F (1 - k0).castSucc) X).edgeFinset.card ≤ 2 := by
          have hsub_z1 : (outX (F (1 - k0).castSucc) X).edgeFinset ⊆
              ((outX (F (1 - k0).castSucc) X).neighborFinset z1).image (fun w => s(z1, w)) := by
            intro ed hed
            induction ed using Sym2.ind with | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
            have hadj : (outX (F (1 - k0).castSucc) X).Adj a b := hed
            rw [outX_adj] at hed
            rcases hed.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hbz := hz2_eq a b hadj ha hb
              subst hbz
              rw [Finset.mem_image]
              exact ⟨a, ((outX (F (1 - k0).castSucc) X).mem_neighborFinset _ _).mpr hadj.symm, Sym2.eq_swap⟩
            · have haz := hz2_eq b a hadj.symm hb ha
              subst haz
              exact Finset.mem_image_of_mem _ (((outX (F (1 - k0).castSucc) X).mem_neighborFinset _ _).mpr hadj)
          refine (Finset.card_le_card hsub_z1).trans (Finset.card_image_le.trans ?_)
          rw [(outX (F (1 - k0).castSucc) X).card_neighborFinset_eq_degree]
          exact (degree_le_of_le (outX_le _ _) z1).trans (hdeg _ z1)
        refine ⟨x1, z1, hx1, hz1, heq1, hin_card4, hd_x1, hk1_pos, hle2_out, ?_, hz2_eq, ?_⟩
        · intro x2 hx2z1 hx2
          have h2 := hforce_k1 k0 (1 - k0) hk0_ne hin_card4 x2 z1 hx2z1 hx2 hz1
          have hx12 : x2 ≠ x1 := fun heq => by rw [heq] at h2; omega
          exact ⟨hx12, h2⟩
        · intro hk1_1
          have hin1_4 : (inX (F (1 - k0).castSucc) X).edgeFinset.card = 4 := by
            have := hsum_card (1 - k0); omega
          exact hforce_k1 (1 - k0) k0 hk0_ne.symm hin1_4 x1 z1 hax1z1 hx1 hz1
      by_cases c0 : (outX (F 0) X).edgeFinset.card = 1
      · exact ⟨0, hmode2 0 c0 hpos1⟩
      · have c1 : (outX (F 1) X).edgeFinset.card = 1 := by omega
        exact ⟨1, hmode2 1 c1 hpos0⟩

private lemma adj_of_mem_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (h : s(a, b) ∈ G.edgeFinset) : G.Adj a b :=
  SimpleGraph.mem_edgeFinset.mp h

private lemma not_acyc_tri {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : ¬ G.IsAcyclic :=
  not_isAcyclic_of_triangle h1.ne h2.ne h3.ne.symm h1 h2 h3

private lemma not_cover_three_disj {V : Type*} [DecidableEq V] (u v a1 b1 a2 b2 a3 b3 : V)
    (d12 : Disjoint ({a1, b1} : Finset V) ({a2, b2} : Finset V))
    (d13 : Disjoint ({a1, b1} : Finset V) ({a3, b3} : Finset V))
    (d23 : Disjoint ({a2, b2} : Finset V) ({a3, b3} : Finset V))
    (h1 : a1 = u ∨ a1 = v ∨ b1 = u ∨ b1 = v)
    (h2 : a2 = u ∨ a2 = v ∨ b2 = u ∨ b2 = v)
    (h3 : a3 = u ∨ a3 = v ∨ b3 = u ∨ b3 = v) : False := by
  have hit : ∀ p q : V,
      (p = u ∨ p = v ∨ q = u ∨ q = v) → Disjoint ({u, v} : Finset V) {p, q} → False := by
    intro p q hp hd
    rcases hp with h | h | h | h
    · exact Finset.disjoint_left.mp hd (by rw [h]; exact Finset.mem_insert_self u {v}) (Finset.mem_insert_self p {q})
    · exact Finset.disjoint_left.mp hd (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (Finset.mem_insert_self p {q})
    · exact Finset.disjoint_left.mp hd (by rw [h]; exact Finset.mem_insert_self u {v}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    · exact Finset.disjoint_left.mp hd (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  rcases exists_disjoint_3 ({u, v} : Finset V) {a1, b1} {a2, b2} {a3, b3} d12 d13 d23 Finset.card_le_two with hd | hd | hd
  · exact hit a1 b1 h1 hd.symm
  · exact hit a2 b2 h2 hd.symm
  · exact hit a3 b3 h3 hd.symm

private lemma in_bound_card3_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : H.edgeFinset.card = 3) (hdeg : ∀ v, H.degree v ≤ 2)
    (x : V) (B : Finset (Sym2 V))
    (hsub : H.edgeFinset ⊆ (H.neighborFinset x).image (fun w => s(x, w)) ∪ B) :
    1 ≤ B.card := by
  have h1 : ((H.neighborFinset x).image (fun w => s(x, w))).card ≤ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [H.card_neighborFinset_eq_degree]
    exact hdeg x
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma in_bound_card3_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : H.edgeFinset.card = 3) (hdeg : ∀ v, H.degree v ≤ 2)
    (x p q : V) (hpx : p ≠ x) (hqx : q ≠ x)
    (hsub : H.edgeFinset ⊆ (H.neighborFinset x).image (fun w => s(x, w)) ∪ {s(p, q)}) :
    H.Adj p q ∧ H.degree x = 2 ∧ (H.neighborFinset x).card = 2 := by
  let C := (H.neighborFinset x).image (fun w => s(x, w))
  have hC_sub : C ⊆ H.edgeFinset := by
    intro e he; rw [Finset.mem_image] at he; obtain ⟨w, hw, rfl⟩ := he
    exact SimpleGraph.mem_edgeFinset.mpr ((H.mem_neighborFinset _ _).mp hw)
  have hC_le : C.card ≤ H.degree x := by
    rw [← H.card_neighborFinset_eq_degree]; exact Finset.card_image_le
  have hd2 := hdeg x
  have hcard_le : 3 ≤ C.card + ({s(p, q)} : Finset (Sym2 V)).card :=
    (by rw [hcard] : 3 ≤ H.edgeFinset.card).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have hsing : ({s(p, q)} : Finset (Sym2 V)).card = 1 := Finset.card_singleton _
  have hC_eq : C.card = 2 := by omega
  have hd_eq : H.degree x = 2 := by omega
  have hdeg_nb : (H.neighborFinset x).card = 2 := by rw [H.card_neighborFinset_eq_degree]; exact hd_eq
  have hdisj : Disjoint C ({s(p, q)} : Finset (Sym2 V)) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨w, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hx1, _⟩ | ⟨hx2, _⟩
    · exact hpx hx1.symm
    · exact hqx hx2.symm
  have hsdiff_sub : H.edgeFinset \ C ⊆ {s(p, q)} := by
    intro e he; rw [Finset.mem_sdiff] at he
    rcases Finset.mem_union.mp (hsub he.1) with hc | hb
    · exact (he.2 hc).elim
    · exact hb
  have hsdiff_card : (H.edgeFinset \ C).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hC_sub; omega
  have heq : H.edgeFinset \ C = {s(p, q)} :=
    Finset.eq_of_subset_of_card_le hsdiff_sub (by rw [hsdiff_card, hsing])
  have hpq : s(p, q) ∈ H.edgeFinset := by
    have : s(p, q) ∈ H.edgeFinset \ C := by rw [heq]; simp
    exact (Finset.mem_sdiff.mp this).1
  exact ⟨SimpleGraph.mem_edgeFinset.mp hpq, hd_eq, hdeg_nb⟩

private lemma two_neighbors_of_out_card_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (z1 : V) (hz1 : z1 ∉ X)
    (hcard2 : (outX G X).edgeFinset.card = 2)
    (hall : ∀ x2 z2 : V, (outX G X).Adj x2 z2 → x2 ∈ X → z2 ∉ X → z2 = z1) :
    ∃ x2 x2' : V, x2 ∈ X ∧ x2' ∈ X ∧ x2 ≠ x2' ∧ (outX G X).Adj x2 z1 ∧ (outX G X).Adj x2' z1 := by
  have hsub : (outX G X).edgeFinset ⊆ ((outX G X).neighborFinset z1).image (fun w => s(z1, w)) := by
    intro ed hed
    induction ed using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
    have hadj : (outX G X).Adj u v := hed
    rw [outX_adj] at hed
    rcases hed.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have := hall u v hadj hu hv; subst this
      rw [Finset.mem_image]; exact ⟨u, ((outX G X).mem_neighborFinset _ _).mpr hadj.symm, Sym2.eq_swap⟩
    · have := hall v u hadj.symm hv hu; subst this
      exact Finset.mem_image_of_mem _ (((outX G X).mem_neighborFinset _ _).mpr hadj)
  have h2 : 2 ≤ ((outX G X).neighborFinset z1).card := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le; omega
  obtain ⟨x2, hx2m, x2', hx2m', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((outX G X).neighborFinset z1).card)
  have hadj1 : (outX G X).Adj z1 x2 := ((outX G X).mem_neighborFinset _ _).mp hx2m
  have hadj2 : (outX G X).Adj z1 x2' := ((outX G X).mem_neighborFinset _ _).mp hx2m'
  have hx2X : x2 ∈ X := by
    rcases (outX_adj _ _ _ _).mp hadj1 with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
    · exact (hz1 h).elim
    · exact h
  have hx2'X : x2' ∈ X := by
    rcases (outX_adj _ _ _ _).mp hadj2 with ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
    · exact (hz1 h).elim
    · exact h
  exact ⟨x2, x2', hx2X, hx2'X, hne, hadj1.symm, hadj2.symm⟩

private lemma one_neighbor_of_out_card_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (z1 : V) (hz1 : z1 ∉ X)
    (hcard : 1 ≤ (outX G X).edgeFinset.card)
    (hall : ∀ x2 z2 : V, (outX G X).Adj x2 z2 → x2 ∈ X → z2 ∉ X → z2 = z1) :
    ∃ x2 : V, x2 ∈ X ∧ (outX G X).Adj x2 z1 := by
  obtain ⟨ed, hed⟩ := Finset.card_pos.mp hcard
  induction ed using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
  have hadj : (outX G X).Adj u v := hed
  rw [outX_adj] at hed
  rcases hed.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have := hall u v hadj hu hv; subst this; exact ⟨u, hu, hadj⟩
  · have := hall v u hadj.symm hv hu; subst this; exact ⟨v, hv, hadj.symm⟩

-- A crossing edge at x forces the two endpoints of every opposite internal
-- edge avoiding x, together with x, to cover the five listed core edges.
private lemma cover_table_of_labels {V : Type*} [DecidableEq V] {n : ℕ}
    (F : Fin 3 → SimpleGraph V) (e : Fin n ↪ V)
    (L : List (Fin n × Fin n)) (T : Fin n → Finset (Sym2 (Fin n)))
    (B : V → Finset (Sym2 V))
    (edges : ∀ p ∈ L, (F 2).Adj (e p.1) (e p.2))
    (table : ∀ i a b : Fin n, a ≠ b → a ≠ i → b ≠ i →
      (∀ p ∈ L, ¬ ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1))) →
      (∀ p ∈ L, p.1 = i ∨ p.2 = i ∨ p.1 = a ∨ p.1 = b ∨ p.2 = a ∨ p.2 = b) →
      s(a, b) ∈ T i)
    (lift : ∀ i a b, s(a, b) ∈ T i → s(e a, e b) ∈ B (e i))
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hno : ¬ HasRainbow3 F) {k : Fin 2} {x z u v : V}
    (hxz : (outX (F k.castSucc) (Finset.univ.image e)).Adj x z)
    (hx : x ∈ Finset.univ.image e) (hz : z ∉ Finset.univ.image e)
    (huv : (inX (F (1 - k).castSucc) (Finset.univ.image e)).Adj u v)
    (hux : u ≠ x) (hvx : v ≠ x) : s(u, v) ∈ B x := by
  obtain ⟨hne, hcov⟩ := out_edge_forces_cover F _ hdisj hno hxz hx hz huv hux hvx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huv.2.1
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp huv.2.2
  apply lift
  apply table _ _ _ (fun h => huv.1.ne (congrArg e h))
    (fun h => hux (congrArg e h)) (fun h => hvx (congrArg e h))
  · intro p hp hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (edges p hp)
    · exact hne (edges p hp).symm
  · intro p hp
    simpa only [e.injective.eq_iff] using hcov _ _ (edges p hp)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private def B4 {V : Type*} [DecidableEq V] (a b c d x : V) : Finset (Sym2 V) :=
  if x = a then {s(b, c), s(b, d)}
  else if x = b then {s(a, c), s(a, d)}
  else if x = c ∨ x = d then {s(a, b)}
  else ∅

private lemma zero_escape_B4 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    (X : Finset V) (h3 : HasThreeMatchingIn (F 2) X)
    {a b c d : V} (haX : a ∈ X) (hbX : b ∈ X) (hcX : c ∈ X) (hdX : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hF2cd : (F 2).Adj c d)
    (hB_sub : ∀ k : Fin 2, ∀ x z u v : V,
      (outX (F k.castSucc) X).Adj x z → x ∈ X → z ∉ X →
      (inX (F (1 - k).castSucc) X).Adj u v → u ≠ x → v ≠ x → s(u, v) ∈ B4 a b c d x) :
    ∀ k : Fin 2, (outX (F k.castSucc) X).edgeFinset = ∅ := by
  let B := B4 a b c d
  have hB_le2 : ∀ x ∈ X, (B x).card ≤ 2 := by
    intro x _
    dsimp [B, B4]
    split_ifs <;> simp [Finset.card_le_two]
  have hB_avoid : ∀ x ∈ X, ∀ u v : V, s(u, v) ∈ B x → u ≠ x ∧ v ≠ x := by
    intro x _ u v huv
    dsimp [B, B4] at huv
    split_ifs at huv with hxa hxb hxc
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv
      subst hxa; rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        (first | exact ⟨hab.symm, hac.symm⟩ | exact ⟨hac.symm, hab.symm⟩ |
          exact ⟨hab.symm, had.symm⟩ | exact ⟨had.symm, hab.symm⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv
      subst hxb; rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        (first | exact ⟨hab, hbc.symm⟩ | exact ⟨hbc.symm, hab⟩ |
          exact ⟨hab, hbd.symm⟩ | exact ⟨hbd.symm, hab⟩)
    · simp only [Finset.mem_singleton, Sym2.eq_iff] at huv
      rcases hxc with rfl | rfl <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact ⟨hac, hbc⟩ | exact ⟨hbc, hac⟩ | exact ⟨had, hbd⟩ | exact ⟨hbd, had⟩
    · simp at huv
  have hB_Ib : ∀ x y : V, x ∈ X → y ∈ X → x ≠ y →
      Disjoint (B x) (B y) ∨
      ((B x ∩ B y).card ≤ 1 ∧ (∀ u v, s(u, v) ∈ B y → u ≠ x ∧ v ≠ x) ∧
        (∀ u v, s(u, v) ∈ B x → u ≠ y ∧ v ≠ y) ∧ (F 2).Adj x y) := by
    intro x y hx hy hxy
    by_cases hcd_pair : (x = c ∧ y = d) ∨ (x = d ∧ y = c)
    · right
      rcases hcd_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hBx : B x = {s(a, b)} := by simp [B, B4, hac.symm, hbc.symm]
        have hBy : B y = {s(a, b)} := by simp [B, B4, had.symm, hbd.symm]
        refine ⟨by rw [hBx, hBy]; simp, fun u v huv => ?_, fun u v huv => ?_, hF2cd⟩
        · exact hB_avoid x hx u v (hBx.symm ▸ hBy ▸ huv)
        · exact hB_avoid y hy u v (hBy.symm ▸ hBx ▸ huv)
      · have hBx : B x = {s(a, b)} := by simp [B, B4, had.symm, hbd.symm]
        have hBy : B y = {s(a, b)} := by simp [B, B4, hac.symm, hbc.symm]
        refine ⟨by rw [hBx, hBy]; simp, fun u v huv => ?_, fun u v huv => ?_, hF2cd.symm⟩
        · exact hB_avoid x hx u v (hBx.symm ▸ hBy ▸ huv)
        · exact hB_avoid y hy u v (hBy.symm ▸ hBx ▸ huv)
    · left
      rw [Finset.disjoint_left]
      intro e he1 he2
      dsimp [B, B4] at he1 he2
      split_ifs at he1 with hxa hxb hxcd <;> split_ifs at he2 with hya hyb hycd
      · exact hxy (hxa.trans hya.symm)
      · subst hxa hyb
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hcd.symm] at he2
      · subst hxa
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm] at he2
      · simp at he2
      · subst hxb hya
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [hab, hac, had, hcd, hbc.symm, hbd.symm, hcd.symm] at he2
      · exact hxy (hxb.trans hyb.symm)
      · subst hxb
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [hab, hac.symm, had.symm, hbc.symm, hbd.symm] at he2
      · simp at he2
      · subst hya
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm] at he1
      · subst hyb
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [hab, hac.symm, had.symm, hbc.symm, hbd.symm] at he1
      · push Not at hcd_pair
        rcases hxcd with rfl | rfl <;> rcases hycd with rfl | rfl
        · exact hxy rfl
        · exact hcd_pair.1 rfl rfl
        · exact hcd_pair.2 rfl rfl
        · exact hxy rfl
      · simp at he2
      · simp at he1
      · simp at he1
      · simp at he1
      · simp at he1
  rcases zero_escape_mode1_setup F hdisj hacyc hdeg hcard hno X h3 B hB_le2 hB_avoid hB_sub hB_Ib with
      hdone | hIc | hII
  · exact hdone
  · exfalso
    obtain ⟨z, x0, x0', x1, x1', hz, hx0, hx0', hx1, hx1', h00', h11', h01, h01', h0'1, h0'1',
        hAeq, hBeq, hin0, hin1⟩ := hIc
    have hin_sub : ∀ (k : Fin 2) (x : V), (outX (F k.castSucc) X).Adj x z → x ∈ X →
        (inX (F (1 - k).castSucc) X).edgeFinset ⊆
          ((inX (F (1 - k).castSucc) X).neighborFinset x).image (fun w => s(x, w)) ∪ B x := by
      intro k x hxz hx e he
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_union]
      by_cases hux : u = x
      · left; rw [hux]; exact Finset.mem_image_of_mem _ (((inX _ X).mem_neighborFinset _ _).mpr (hux ▸ he))
      · by_cases hvx : v = x
        · left; rw [hvx, Finset.mem_image]
          exact ⟨u, ((inX _ X).mem_neighborFinset _ _).mpr (hvx ▸ he.symm), Sym2.eq_swap⟩
        · right; exact hB_sub k x z u v hxz hx hz he hux hvx
    have hin_ABCD : ∀ (k : Fin 2) (x : V), (outX (F k.castSucc) X).Adj x z → x ∈ X →
        (inX (F (1 - k).castSucc) X).edgeFinset.card = 3 → x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro k x hxz hx h3c
      have hpos := in_bound_card3_ge (inX (F (1 - k).castSucc) X) h3c
        (fun v => (degree_le_of_le (inX_le _ _) v).trans (hdeg _ v)) x (B x) (hin_sub k x hxz hx)
      by_contra hnot
      push Not at hnot
      have hBe : B x = ∅ := by simp [B, B4, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
      rw [hBe, Finset.card_empty] at hpos; omega
    have hax0 : (outX (F 0) X).Adj x0 z :=
      (adj_of_mem_edgeFinset (a := z) (b := x0) (by rw [hAeq]; simp)).symm
    have hax0' : (outX (F 0) X).Adj x0' z :=
      (adj_of_mem_edgeFinset (a := z) (b := x0') (by rw [hAeq]; simp)).symm
    have hax1 : (outX (F 1) X).Adj x1 z :=
      (adj_of_mem_edgeFinset (a := z) (b := x1) (by rw [hBeq]; simp)).symm
    have hax1' : (outX (F 1) X).Adj x1' z :=
      (adj_of_mem_edgeFinset (a := z) (b := x1') (by rw [hBeq]; simp)).symm
    have hin1_c : (inX (F (1 - (0 : Fin 2)).castSucc) X).edgeFinset.card = 3 := hin1
    have hin0_c : (inX (F (1 - (1 : Fin 2)).castSucc) X).edgeFinset.card = 3 := hin0
    have x0_in := hin_ABCD 0 x0 hax0 hx0 hin1_c
    have x0'_in := hin_ABCD 0 x0' hax0' hx0' hin1_c
    have x1_in := hin_ABCD 1 x1 hax1 hx1 hin0_c
    have x1'_in := hin_ABCD 1 x1' hax1' hx1' hin0_c
    have hc_in : c = x0 ∨ c = x0' ∨ c = x1 ∨ c = x1' := by
      by_contra hnot
      push Not at hnot
      have hsub : ({x0, x0', x1, x1'} : Finset V) ⊆ {a, b, d} := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl
        · rcases x0_in with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact (hnot.1 h.symm).elim; exact Or.inr (Or.inr h)]
        · rcases x0'_in with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact (hnot.2.1 h.symm).elim; exact Or.inr (Or.inr h)]
        · rcases x1_in with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact (hnot.2.2.1 h.symm).elim; exact Or.inr (Or.inr h)]
        · rcases x1'_in with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact (hnot.2.2.2 h.symm).elim; exact Or.inr (Or.inr h)]
      have h4 : ({x0, x0', x1, x1'} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h00', h01, h01']),
            Finset.card_insert_of_notMem (by simp [h0'1, h0'1']),
            Finset.card_pair h11']
      have hle3 : ({a, b, d} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      have := Finset.card_le_card hsub; omega
    have hc_kill : ∀ (k : Fin 2) (y : V), c ≠ y → y ∈ X →
        (y = a ∨ y = b ∨ y = c ∨ y = d) →
        (outX (F k.castSucc) X).Adj c z → (outX (F k.castSucc) X).Adj y z →
        (inX (F (1 - k).castSucc) X).edgeFinset.card = 3 → False := by
      intro k y hcy hy hy_in hcz hyz h3c
      let H := inX (F (1 - k).castSucc) X
      have hBc : B c = {s(a, b)} := by simp [B, B4, hac.symm, hbc.symm]
      have hsub_c := hin_sub k c hcz hcX
      rw [hBc] at hsub_c
      obtain ⟨hab_H, _, hnb_c⟩ := in_bound_card3_singleton H h3c
        (fun v => (degree_le_of_le (inX_le _ _) v).trans (hdeg _ v)) c a b hac hbc hsub_c
      have hsub_y := hin_sub k y hyz hy
      have hnb_sub : ∀ w ∈ H.neighborFinset c, w = a ∨ w = b := by
        intro w hw
        have hcw : s(c, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((H.mem_neighborFinset _ _).mp hw)
        have hmem := hsub_y hcw
        rw [Finset.mem_union] at hmem
        rcases hy_in with hy_a | hy_b | hy_c | hy_d
        · rw [hy_a] at hmem
          have hBa : B a = {s(b, c), s(b, d)} := by simp [B, B4]
          rw [hBa] at hmem
          rcases hmem with h1 | h2
          · rw [Finset.mem_image] at h1; obtain ⟨u, _, heq⟩ := h1
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨hca, hwa⟩
            · exact (hac rfl).elim
            · exact Or.inl hca.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h2
            rcases h2 with (⟨hcb, rfl⟩ | ⟨hcc, rfl⟩) | (⟨hcb, rfl⟩ | ⟨hcd', rfl⟩)
            · exact (hbc hcb.symm).elim
            · exact Or.inr rfl
            · exact (hbc hcb.symm).elim
            · exact (hcd hcd').elim
        · rw [hy_b] at hmem
          have hBb : B b = {s(a, c), s(a, d)} := by simp [B, B4, hab.symm]
          rw [hBb] at hmem
          rcases hmem with h1 | h2
          · rw [Finset.mem_image] at h1; obtain ⟨u, _, heq⟩ := h1
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨hcb, hwb⟩
            · exact (hbc rfl).elim
            · exact Or.inr hcb.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h2
            rcases h2 with (⟨hca, rfl⟩ | ⟨hcc, rfl⟩) | (⟨hca, rfl⟩ | ⟨hcd', rfl⟩)
            · exact (hac hca.symm).elim
            · exact Or.inl rfl
            · exact (hac hca.symm).elim
            · exact (hcd hcd').elim
        · exact (hcy hy_c.symm).elim
        · rw [hy_d] at hmem
          have hBd : B d = {s(a, b)} := by simp [B, B4, had.symm, hbd.symm]
          rw [hBd] at hmem
          rcases hmem with h1 | h2
          · rw [Finset.mem_image] at h1; obtain ⟨u, _, heq⟩ := h1
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨hdw, _⟩
            · exact (hcd rfl).elim
            · subst w
              have hd := hdisj (1 - k).castSucc 2 (by fin_cases k <;> decide)
              exact (Set.disjoint_left.mp hd ((SimpleGraph.mem_edgeFinset.mp hcw).1)
                ((F 2).mem_edgeSet.mpr hF2cd)).elim
          · simp only [Finset.mem_singleton, Sym2.eq_iff] at h2
            rcases h2 with ⟨hca, _⟩ | ⟨hcb, _⟩
            · exact (hac hca.symm).elim
            · exact (hbc hcb.symm).elim
      have heq_ab : H.neighborFinset c = {a, b} := by
        refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [hnb_c]; exact Finset.card_le_two)
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hnb_sub w hw
      have hca : H.Adj c a := (H.mem_neighborFinset _ _).mp (by rw [heq_ab]; simp)
      have hcb : H.Adj c b := (H.mem_neighborFinset _ _).mp (by rw [heq_ab]; simp)
      exact not_acyc_tri hab_H hcb.symm hca ((hacyc _).anti (inX_le _ _))
    rcases hc_in with rfl | rfl | rfl | rfl
    · exact hc_kill 0 x0' h00' hx0' x0'_in hax0 hax0' hin1_c
    · exact hc_kill 0 x0 h00'.symm hx0 x0_in hax0' hax0 hin1_c
    · exact hc_kill 1 x1' h11' hx1' x1'_in hax1 hax1' hin0_c
    · exact hc_kill 1 x1 h11'.symm hx1 x1_in hax1' hax1 hin0_c
  · exfalso
    obtain ⟨k0, x1, z1, hx1, hz1, _, _, hd_x1, hk1_pos, hle2_out, hfor, hz2_eq, hcard1⟩ := hII
    have hB_eq2_AB : ∀ x : V, (B x).card = 2 → x = a ∨ x = b := by
      intro x h2
      by_contra hnot; push Not at hnot
      dsimp [B, B4] at h2
      rw [if_neg hnot.1, if_neg hnot.2] at h2
      split_ifs at h2 <;> simp at h2
    have hBa : B a = {s(b, c), s(b, d)} := by simp [B, B4]
    have hBb : B b = {s(a, c), s(a, d)} := by simp [B, B4, hab.symm]
    by_cases hc1 : (outX (F (1 - k0).castSucc) X).edgeFinset.card = 1
    · obtain ⟨hBx1_2, _, _⟩ := hcard1 hc1
      obtain ⟨x2, hx2X, hax2z1⟩ := one_neighbor_of_out_card_pos (F (1 - k0).castSucc) X z1 hz1 hk1_pos hz2_eq
      obtain ⟨hx12_ne, hBx2_2, hBx2_sub, _⟩ := hfor x2 hax2z1 hx2X
      have hx1_ab := hB_eq2_AB x1 hBx1_2
      have hx2_ab := hB_eq2_AB x2 hBx2_2
      have hdeg2_x1 : 2 ≤ (inX (F k0.castSucc) X).degree x1 := by
        have mk_deg : (inX (F k0.castSucc) X).Adj x1 c → (inX (F k0.castSucc) X).Adj x1 d →
            2 ≤ (inX (F k0.castSucc) X).degree x1 := by
          intro h1 h2
          rw [← (inX (F k0.castSucc) X).card_neighborFinset_eq_degree]
          have hsub : ({c, d} : Finset V) ⊆ (inX (F k0.castSucc) X).neighborFinset x1 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ((inX _ X).mem_neighborFinset _ _).mpr h1
            · exact ((inX _ X).mem_neighborFinset _ _).mpr h2
          simpa [Finset.card_pair hcd] using Finset.card_le_card hsub
        rcases hx1_ab with rfl | rfl <;> rcases hx2_ab with rfl | rfl
        · exact (hx12_ne rfl).elim
        · exact mk_deg (adj_of_mem_edgeFinset (a := x1) (b := c) (hBx2_sub (by rw [hBb]; simp)))
            (adj_of_mem_edgeFinset (a := x1) (b := d) (hBx2_sub (by rw [hBb]; simp)))
        · exact mk_deg (adj_of_mem_edgeFinset (a := x1) (b := c) (hBx2_sub (by rw [hBa]; simp)))
            (adj_of_mem_edgeFinset (a := x1) (b := d) (hBx2_sub (by rw [hBa]; simp)))
        · exact (hx12_ne rfl).elim
      omega
    · have hc2 : (outX (F (1 - k0).castSucc) X).edgeFinset.card = 2 := by omega
      obtain ⟨x2, x2', hx2X, hx2'X, hx2ne, hax2, hax2'⟩ :=
        two_neighbors_of_out_card_two (F (1 - k0).castSucc) X z1 hz1 hc2 hz2_eq
      obtain ⟨_, hBx2_2, hBx2_sub, _⟩ := hfor x2 hax2 hx2X
      obtain ⟨_, hBx2'_2, hBx2'_sub, _⟩ := hfor x2' hax2' hx2'X
      have hx2_ab := hB_eq2_AB x2 hBx2_2
      have hx2'_ab := hB_eq2_AB x2' hBx2'_2
      have hboth : B a ⊆ (inX (F k0.castSucc) X).edgeFinset ∧ B b ⊆ (inX (F k0.castSucc) X).edgeFinset := by
        rcases hx2_ab with rfl | rfl <;> rcases hx2'_ab with rfl | rfl
        · exact (hx2ne rfl).elim
        · exact ⟨hBx2_sub, hBx2'_sub⟩
        · exact ⟨hBx2'_sub, hBx2_sub⟩
        · exact (hx2ne rfl).elim
      have hac' : (inX (F k0.castSucc) X).Adj a c :=
        adj_of_mem_edgeFinset (a := a) (b := c) (hboth.2 (by rw [hBb]; simp))
      have hcb' : (inX (F k0.castSucc) X).Adj c b :=
        (adj_of_mem_edgeFinset (a := b) (b := c) (hboth.1 (by rw [hBa]; simp))).symm
      have hbd' : (inX (F k0.castSucc) X).Adj b d :=
        adj_of_mem_edgeFinset (a := b) (b := d) (hboth.1 (by rw [hBa]; simp))
      have hda' : (inX (F k0.castSucc) X).Adj d a :=
        (adj_of_mem_edgeFinset (a := a) (b := d) (hboth.2 (by rw [hBb]; simp))).symm
      exact not_isAcyclic_of_four_cycle hac hab had hbc.symm hcd hbd hac' hcb' hbd' hda'
        ((hacyc k0.castSucc).anti (inX_le _ _))

private def BP4P3 {V : Type*} [DecidableEq V] (e : Fin 7 ↪ V) (x : V) : Finset (Sym2 V) :=
  if x = e 0 then {s(e 2, e 5)}
  else if x = e 1 then {s(e 2, e 5), s(e 3, e 5)}
  else if x = e 2 then {s(e 0, e 5), s(e 1, e 5)}
  else if x = e 3 then {s(e 1, e 5)}
  else if x = e 5 then {s(e 0, e 2), s(e 1, e 3)}
  else ∅

private lemma BP4P3_Ib {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (e : Fin 7 ↪ V) (h01 : G.Adj (e 0) (e 1)) (h23 : G.Adj (e 2) (e 3)) :
    ∀ i j : Fin 7, i ≠ j →
      Disjoint (BP4P3 e (e i)) (BP4P3 e (e j)) ∨
      ((BP4P3 e (e i) ∩ BP4P3 e (e j)).card ≤ 1 ∧
        (∀ u v, s(u, v) ∈ BP4P3 e (e j) → u ≠ e i ∧ v ≠ e i) ∧
        (∀ u v, s(u, v) ∈ BP4P3 e (e i) → u ≠ e j ∧ v ≠ e j) ∧ G.Adj (e i) (e j)) := by
  have hdisj_case : ∀ i j : Fin 7, i ≠ j →
      ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) →
      Disjoint (BP4P3 e (e i)) (BP4P3 e (e j)) := by
    intro i j hij hnot
    rw [Finset.disjoint_left]
    intro ed h1 h2
    fin_cases i <;> simp [BP4P3, e.injective.eq_iff] at h1
    · rw [h1] at h2; fin_cases j <;> simp [BP4P3, e.injective.eq_iff] at h2 hij hnot
    · rcases h1 with rfl | rfl <;> fin_cases j <;> simp [BP4P3, e.injective.eq_iff] at h2 hij hnot
    · rcases h1 with rfl | rfl <;> fin_cases j <;> simp [BP4P3, e.injective.eq_iff] at h2 hij hnot
    · rw [h1] at h2; fin_cases j <;> simp [BP4P3, e.injective.eq_iff] at h2 hij hnot
    · rcases h1 with rfl | rfl <;> fin_cases j <;> simp [BP4P3, e.injective.eq_iff] at h2 hij hnot
  intro i j hij
  by_cases hpair : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      have hcap : (BP4P3 e (e 0) ∩ BP4P3 e (e 1)).card ≤ 1 := by
        have : BP4P3 e (e 0) ∩ BP4P3 e (e 1) ⊆ {s(e 2, e 5)} := by
          intro ed hed; rw [Finset.mem_inter] at hed; simp [BP4P3] at hed; exact Finset.mem_singleton.mpr hed.1
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h01⟩
      · intro u v huv; simp [BP4P3, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP4P3] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hcap : (BP4P3 e (e 1) ∩ BP4P3 e (e 0)).card ≤ 1 := by
        have : BP4P3 e (e 1) ∩ BP4P3 e (e 0) ⊆ {s(e 2, e 5)} := by
          intro ed hed; rw [Finset.mem_inter] at hed; simp [BP4P3] at hed; exact Finset.mem_singleton.mpr hed.2
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h01.symm⟩
      · intro u v huv; simp [BP4P3] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP4P3, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hcap : (BP4P3 e (e 2) ∩ BP4P3 e (e 3)).card ≤ 1 := by
        have : BP4P3 e (e 2) ∩ BP4P3 e (e 3) ⊆ {s(e 1, e 5)} := by
          intro ed hed; rw [Finset.mem_inter] at hed; simp [BP4P3, e.injective.eq_iff] at hed; exact Finset.mem_singleton.mpr hed.2
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h23⟩
      · intro u v huv; simp [BP4P3, e.injective.eq_iff] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP4P3, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hcap : (BP4P3 e (e 3) ∩ BP4P3 e (e 2)).card ≤ 1 := by
        have : BP4P3 e (e 3) ∩ BP4P3 e (e 2) ⊆ {s(e 1, e 5)} := by
          intro ed hed; rw [Finset.mem_inter] at hed; simp [BP4P3, e.injective.eq_iff] at hed; exact Finset.mem_singleton.mpr hed.1
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h23.symm⟩
      · intro u v huv; simp [BP4P3, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP4P3, e.injective.eq_iff] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
  · exact Or.inl (hdisj_case i j hij hpair)

-- Use the increasing endpoint order to represent each labelled edge exactly once.
def supportPool (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

def supportDegree {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) : ℕ :=
  (S.filter fun p => i = p.1 ∨ i = p.2).card

def supportDisjoint {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

instance supportDisjoint_decidable {n : ℕ} (p q : Fin n × Fin n) :
    Decidable (supportDisjoint p q) :=
  by unfold supportDisjoint; infer_instance

-- These are the possible edges of the second color after fixing the first and third colors.
def supportPermitted {n : ℕ} (base first : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  ((supportPool n \ base) \ first).filter fun p =>
    ∀ q ∈ first, ∀ r ∈ base,
      ¬ (supportDisjoint q p ∧ supportDisjoint q r ∧ supportDisjoint p r)

-- At most two edges of the second color may meet any given vertex.
def BoundedSupportCertificate {n : ℕ} (base : Finset (Fin n × Fin n)) : Prop :=
  ∀ first ∈ (supportPool n \ base).powersetCard 5,
    (∀ i, supportDegree first i ≤ 2) →
    (supportPermitted base first).card < 5 ∨
      ∃ i : Fin n, ((supportPermitted base first).filter
        fun p => i ≠ p.1 ∧ i ≠ p.2).card < 3

def supportPath6 (n : ℕ) [NeZero n] : Finset (Fin n × Fin n) :=
  {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)}

def supportPath4Path3 (n : ℕ) [NeZero n] : Finset (Fin n × Fin n) :=
  {(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)}

def supportPath5Edge (n : ℕ) [NeZero n] : Finset (Fin n × Fin n) :=
  {(0, 1), (1, 2), (2, 3), (3, 4), (5, 6)}

def supportTwoPath3Edge (n : ℕ) [NeZero n] : Finset (Fin n × Fin n) :=
  {(0, 1), (1, 2), (3, 4), (4, 5), (6, 7)}

def supportTooSmall {n : ℕ} (P : Finset (Fin n × Fin n)) : Prop :=
  P.card < 5 ∨ ∃ i : Fin n, (P.filter fun p => i ≠ p.1 ∧ i ≠ p.2).card < 3

instance {n : ℕ} (P : Finset (Fin n × Fin n)) : Decidable (supportTooSmall P) := by
  unfold supportTooSmall
  infer_instance

private lemma supportTooSmall_of_subset {n : ℕ} {P Q : Finset (Fin n × Fin n)}
    (h : P ⊆ Q) : supportTooSmall Q → supportTooSmall P := by
  rintro (hsmall | ⟨i, hi⟩)
  · exact Or.inl ((Finset.card_le_card h).trans_lt hsmall)
  · exact Or.inr ⟨i, (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans_lt hi⟩

def supportTrim {n : ℕ} (base : Finset (Fin n × Fin n)) (a : Fin n × Fin n)
    (P : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  P.filter fun p => p ≠ a ∧
    ∀ r ∈ base, ¬ (supportDisjoint a p ∧ supportDisjoint a r ∧ supportDisjoint p r)

private lemma supportPermitted_subset_trim {n : ℕ}
    {base first P : Finset (Fin n × Fin n)} {a : Fin n × Fin n}
    (ha : a ∈ first) (h : supportPermitted base first ⊆ P) :
    supportPermitted base first ⊆ supportTrim base a P := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h hp,
    fun he => (Finset.mem_sdiff.mp hp'.1).2 (he.symm ▸ ha), hp'.2 a ha⟩

-- Choose the five edges of the first color by inclusion or exclusion. Each
-- inclusion removes second-color edges that would complete a rainbow. A vertex
-- of degree at most two must leave at least three of the five edges away from it.
def supportSearch {n : ℕ} (base : Finset (Fin n × Fin n))
    (es : List (Fin n × Fin n)) (chosen P : Finset (Fin n × Fin n)) (k : ℕ) : Bool :=
  if es.length < k ∨ supportTooSmall P then true
  else match k, es with
    | 0, _ => decide (∃ i : Fin n, 2 < supportDegree chosen i)
    | k + 1, a :: rest =>
        supportSearch base rest (insert a chosen) (supportTrim base a P) k &&
        supportSearch base rest chosen P (k + 1)
    | _ + 1, [] => false
termination_by structural es

private lemma supportSearch_sound {n : ℕ} (base first : Finset (Fin n × Fin n))
    (hdeg : ∀ i, supportDegree first i ≤ 2) (es : List (Fin n × Fin n))
    (chosen remaining P : Finset (Fin n × Fin n)) (k : ℕ)
    (hchosen : chosen ⊆ first) (hremaining : remaining ⊆ first)
    (hsub : remaining ⊆ es.toFinset) (hcard : remaining.card = k)
    (hP : supportPermitted base first ⊆ P)
    (hsearch : supportSearch base es chosen P k = true) :
    supportTooSmall (supportPermitted base first) := by
  have hle : k ≤ es.length := hcard ▸ (Finset.card_le_card hsub).trans (List.toFinset_card_le es)
  by_cases hsmall : supportTooSmall P
  · exact supportTooSmall_of_subset hP hsmall
  rw [supportSearch.eq_def, if_neg (not_or.mpr ⟨Nat.not_lt.mpr hle, hsmall⟩)] at hsearch
  cases k with
  | zero =>
    obtain ⟨i, hi⟩ := of_decide_eq_true hsearch
    have hleDegree : supportDegree chosen i ≤ supportDegree first i :=
      Finset.card_le_card (Finset.filter_subset_filter _ hchosen)
    have hi' := hdeg i
    omega
  | succ k =>
    cases es with
    | nil => simp at hle
    | cons a rest =>
      obtain ⟨hyes, hno⟩ := Bool.and_eq_true_iff.mp hsearch
      have hrest : ∀ {p}, p ∈ remaining → p ≠ a → p ∈ rest.toFinset := by
        intro p hp hne
        simpa only [List.toFinset_cons, Finset.mem_insert, hne, false_or] using hsub hp
      by_cases ha : a ∈ remaining
      · exact supportSearch_sound base first hdeg rest (insert a chosen) (remaining.erase a)
          (supportTrim base a P) k
          (Finset.insert_subset_iff.mpr ⟨hremaining ha, hchosen⟩)
          ((Finset.erase_subset _ _).trans hremaining)
          (fun _ hp => hrest (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
          (by rw [Finset.card_erase_of_mem ha, hcard]; omega)
          (supportPermitted_subset_trim (hremaining ha) hP) hyes
      · exact supportSearch_sound base first hdeg rest chosen remaining P (k + 1)
          hchosen hremaining (fun p hp => hrest hp (fun he => ha (he ▸ hp))) hcard hP hno
termination_by structural es

def supportSearchPool {n : ℕ} (base : Finset (Fin n × Fin n)) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).filter
    fun p => decide (p.1 < p.2 ∧ p ∉ base)

private lemma supportSearchPool_toFinset {n : ℕ} (base : Finset (Fin n × Fin n)) :
    (supportSearchPool base).toFinset = supportPool n \ base := by
  ext p
  rcases p with ⟨i, j⟩
  simp [supportSearchPool, supportPool, List.mem_flatMap, List.mem_map]

lemma bounded_support_certificate_of_search {n : ℕ} (base : Finset (Fin n × Fin n))
    (h : supportSearch base (supportSearchPool base) ∅ (supportPool n \ base) 5 = true) :
    BoundedSupportCertificate base := by
  intro first hfirst hdeg
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hfirst
  exact supportSearch_sound base first hdeg (supportSearchPool base) ∅ first
    (supportPool n \ base) 5 (Finset.empty_subset _) (Finset.Subset.refl _)
    (by rwa [supportSearchPool_toFinset]) hcard
    (fun p hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1) h

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
lemma bounded_P6_on6 : BoundedSupportCertificate (supportPath6 6) :=
  bounded_support_certificate_of_search _ (by decide +kernel)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
lemma bounded_P6_on7 : BoundedSupportCertificate (supportPath6 7) :=
  bounded_support_certificate_of_search _ (by decide +kernel)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
lemma bounded_P4_P3_on7 : BoundedSupportCertificate (supportPath4Path3 7) :=
  bounded_support_certificate_of_search _ (by decide +kernel)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
lemma bounded_P4_P3_on8 : BoundedSupportCertificate (supportPath4Path3 8) :=
  bounded_support_certificate_of_search _ (by decide +kernel)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
lemma bounded_P5_P2_on7 : BoundedSupportCertificate (supportPath5Edge 7) :=
  bounded_support_certificate_of_search _ (by decide +kernel)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
lemma bounded_2P3_P2_on8 : BoundedSupportCertificate (supportTwoPath3Edge 8) :=
  bounded_support_certificate_of_search _ (by decide +kernel)

def supportEdges {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin n ↪ V) : Finset (Fin n × Fin n) :=
  (supportPool n).filter fun p => G.Adj (e p.1) (e p.2)

lemma supportEdges_card {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ↪ V)
    (hG : ∀ {u v}, G.Adj u v → u ∈ Finset.univ.image e ∧ v ∈ Finset.univ.image e) :
    (supportEdges G e).card = G.edgeFinset.card := by
  let toEdge : Fin n × Fin n → Sym2 V := fun p => s(e p.1, e p.2)
  have hinj : Set.InjOn toEdge (supportEdges G e : Set (Fin n × Fin n)) := by
    intro p hp q hq heq
    have hp' : p.1 < p.2 := by simpa [supportEdges, supportPool] using
      (Finset.mem_filter.mp (show p ∈ supportEdges G e from hp)).1
    have hq' : q.1 < q.2 := by simpa [supportEdges, supportPool] using
      (Finset.mem_filter.mp (show q ∈ supportEdges G e from hq)).1
    change s(e p.1, e p.2) = s(e q.1, e q.2) at heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact Prod.ext (e.injective h.1) (e.injective h.2)
    · have h1 := e.injective h.1
      have h2 := e.injective h.2
      rw [h1, h2] at hp'
      exact (lt_asymm hp' hq').elim
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext a
  induction a using Sym2.inductionOn with
  | hf u v =>
    constructor
    · intro hm
      obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp hm
      rw [← hp']
      exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
    · intro hm
      have huv : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hm)
      obtain ⟨hu, hv⟩ := hG huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hne : i ≠ j := fun hij => G.ne_of_adj huv (congrArg e hij)
      rcases hne.lt_or_gt with hij | hji
      · exact Finset.mem_image.mpr ⟨(i, j), by simp [supportEdges, supportPool, hij, huv], rfl⟩
      · exact Finset.mem_image.mpr ⟨(j, i), by simp [supportEdges, supportPool, hji, huv.symm], Sym2.eq_swap⟩

lemma supportDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ↪ V) (i : Fin n) :
    supportDegree (supportEdges G e) i ≤ G.degree (e i) := by
  let incident := (supportEdges G e).filter fun p => i = p.1 ∨ i = p.2
  let other : Fin n × Fin n → V := fun p => e (if i = p.1 then p.2 else p.1)
  have hinc : ∀ p ∈ incident, s(e i, other p) = s(e p.1, e p.2) := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    change i = p.1 ∨ i = p.2 at h
    rcases h with h | h
    · simp [other, h]
    · have hp' : p.1 < p.2 := by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        simpa [supportPool] using this
      simp [other, h, hp'.ne', Sym2.eq_swap]
  have hinj : Set.InjOn other (incident : Set (Fin n × Fin n)) := by
    intro p hp q hq heq
    have hed : s(e p.1, e p.2) = s(e q.1, e q.2) := by
      rw [← hinc p hp, ← hinc q hq, heq]
    have hp' : p.1 < p.2 := by
      have hp0 : p ∈ incident := hp
      simpa [supportPool] using (Finset.mem_filter.mp (Finset.mem_filter.mp hp0).1).1
    have hq' : q.1 < q.2 := by
      have hq0 : q ∈ incident := hq
      simpa [supportPool] using (Finset.mem_filter.mp (Finset.mem_filter.mp hq0).1).1
    rcases Sym2.eq_iff.mp hed with h | h
    · exact Prod.ext (e.injective h.1) (e.injective h.2)
    · have h1 := e.injective h.1
      have h2 := e.injective h.2
      rw [h1, h2] at hp'
      exact (lt_asymm hp' hq').elim
  have hsub : incident.image other ⊆ G.neighborFinset (e i) := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    rw [G.mem_neighborFinset, ← G.mem_edgeSet, hinc p hp]
    exact G.mem_edgeSet.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  change incident.card ≤ G.degree (e i)
  rw [← Finset.card_image_of_injOn hinj, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card hsub

lemma bounded_support_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    {n : ℕ} (e : Fin n ↪ V)
    (hcover : ∀ i {u v}, (F i).Adj u v → u ∈ Finset.univ.image e ∧ v ∈ Finset.univ.image e)
    {base : Finset (Fin n × Fin n)} (hbase : ∀ p ∈ base, (F 2).Adj (e p.1) (e p.2))
    (cert : BoundedSupportCertificate base) : False := by
  let S := supportEdges (F 0) e
  let T := supportEdges (F 1) e
  have hSc : S.card = 5 := (supportEdges_card (F 0) e (@hcover 0)).trans (hcard 0)
  have hTc : T.card = 5 := (supportEdges_card (F 1) e (@hcover 1)).trans (hcard 1)
  have hpAdj : ∀ i, ∀ p ∈ supportEdges (F i) e, (F i).Adj (e p.1) (e p.2) :=
    fun _ _ hp => (Finset.mem_filter.mp hp).2
  have outsideBase : ∀ i : Fin 3, i ≠ 2 → supportEdges (F i) e ⊆ supportPool n \ base := by
    intro i hi p hp
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1, ?_⟩
    intro hb
    exact Set.disjoint_left.mp (hdisj i 2 hi) ((F i).mem_edgeSet.mpr (hpAdj i p hp))
      ((F 2).mem_edgeSet.mpr (hbase p hb))
  have hTsub : T ⊆ supportPermitted base S := by
    intro p hp
    apply Finset.mem_filter.mpr
    constructor
    · refine Finset.mem_sdiff.mpr ⟨outsideBase 1 (by decide) hp, ?_⟩
      intro hps
      exact Set.disjoint_left.mp (hdisj 0 1 (by decide))
        ((F 0).mem_edgeSet.mpr (hpAdj 0 p hps)) ((F 1).mem_edgeSet.mpr (hpAdj 1 p hp))
    · intro q hq r hr h
      have liftDisjoint : ∀ p q : Fin n × Fin n, supportDisjoint p q →
          e p.1 ≠ e q.1 ∧ e p.1 ≠ e q.2 ∧ e p.2 ≠ e q.1 ∧ e p.2 ≠ e q.2 :=
        fun _ _ hd => ⟨e.injective.ne hd.1, e.injective.ne hd.2.1,
          e.injective.ne hd.2.2.1, e.injective.ne hd.2.2.2⟩
      exact hno (rainbow3_of_three_edges (hpAdj 0 q hq) (hpAdj 1 p hp) (hbase r hr)
        (liftDisjoint q p h.1) (liftDisjoint q r h.2.1) (liftDisjoint p r h.2.2))
  have h := cert S (Finset.mem_powersetCard.mpr ⟨outsideBase 0 (by decide), hSc⟩)
    (fun i => (supportDegree_le (F 0) e i).trans (hdeg 0 (e i)))
  rcases h with h | ⟨i, hi⟩
  · have hle := Finset.card_le_card hTsub
    omega
  · have hparts := Finset.card_filter_add_card_filter_not (s := T) (p := fun p => i = p.1 ∨ i = p.2)
    have hTi : supportDegree T i ≤ 2 := (supportDegree_le (F 1) e i).trans (hdeg 1 (e i))
    have hTRest := Finset.card_le_card (Finset.filter_subset_filter
      (fun p : Fin n × Fin n => ¬ (i = p.1 ∨ i = p.2)) hTsub)
    have hbound : (T.filter (fun p => ¬ (i = p.1 ∨ i = p.2))).card < 3 := by
      rw [show (supportPermitted base S).filter (fun p => ¬ (i = p.1 ∨ i = p.2)) =
        (supportPermitted base S).filter (fun p => i ≠ p.1 ∧ i ≠ p.2) by
          ext p; simp only [Finset.mem_filter, not_or]] at hTRest
      omega
    unfold supportDegree at hTi
    omega

lemma support_cover_of_template {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin n ↪ V)
    (base : Finset (Fin n × Fin n))
    (he : G.edgeFinset = base.image (fun p => s(e p.1, e p.2)))
    {u v : V} (huv : G.Adj u v) :
    u ∈ Finset.univ.image e ∧ v ∈ Finset.univ.image e := by
  have hm : s(u, v) ∈ G.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv)
  rw [he] at hm
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma shared_support_of_template {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    (hshared : ∀ i v, 1 ≤ (F i).degree v ↔ 1 ≤ (F 2).degree v)
    {n : ℕ} (e : Fin n ↪ V) {base : Finset (Fin n × Fin n)}
    (he : (F 2).edgeFinset = base.image (fun p => s(e p.1, e p.2)))
    (cert : BoundedSupportCertificate base) : False := by
  have hpos : ∀ i u, 1 ≤ (F i).degree u → u ∈ Finset.univ.image e := by
    intro i u hu
    obtain ⟨w, hw⟩ := ((F 2).degree_pos_iff_exists_adj u).mp ((hshared i u).mp hu)
    exact (support_cover_of_template (F 2) e base he hw).1
  apply bounded_support_contradiction F hdisj hdeg hcard hno e ?_ ?_ cert
  · intro i u v huv
    exact ⟨hpos i u (((F i).degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩),
      hpos i v (((F i).degree_pos_iff_exists_adj v).mpr ⟨u, huv.symm⟩)⟩
  · intro p hp
    apply (F 2).mem_edgeSet.mp
    apply SimpleGraph.mem_edgeFinset.mp
    rw [he]
    exact Finset.mem_image_of_mem (fun q => s(e q.1, e q.2)) hp

-- In both remaining crossing configurations all exterior endpoints coincide.
-- One extra label therefore suffices for the bounded-support contradiction.
private lemma zero_escape_of_bounded_support {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5)
    (hno : ¬ HasRainbow3 F)
    (X : Finset V) (h3 : HasThreeMatchingIn (F 2) X)
    (B_table : V → Finset (Sym2 V))
    (hB_le2 : ∀ x ∈ X, (B_table x).card ≤ 2)
    (hB_avoid : ∀ x ∈ X, ∀ u v : V, s(u, v) ∈ B_table x → u ≠ x ∧ v ≠ x)
    (hB_sub : ∀ k : Fin 2, ∀ x z u v : V,
      (outX (F k.castSucc) X).Adj x z → x ∈ X → z ∉ X →
      (inX (F (1 - k).castSucc) X).Adj u v → u ≠ x → v ≠ x → s(u, v) ∈ B_table x)
    (hB_Ib : ∀ x y : V, x ∈ X → y ∈ X → x ≠ y →
      Disjoint (B_table x) (B_table y) ∨
      ((B_table x ∩ B_table y).card ≤ 1 ∧
        (∀ u v, s(u, v) ∈ B_table y → u ≠ x ∧ v ≠ x) ∧
        (∀ u v, s(u, v) ∈ B_table x → u ≠ y ∧ v ≠ y) ∧
        (F 2).Adj x y))
    (bounded : ∀ z ∉ X, (∀ (k : Fin 2) (u v : V), (F k.castSucc).Adj u v → u ∈ insert z X) → False) :
    ∀ k : Fin 2, (outX (F k.castSucc) X).edgeFinset = ∅ := by
  have hnoZ := no_edges_inZ F hdeg hcard hno X h3
  have close : ∀ z ∉ X, (∀ (k : Fin 2) (x y : V), (outX (F k.castSucc) X).Adj x y →
      x ∈ X → y ∉ X → y = z) → False := by
    intro z hz hcross
    apply bounded z hz
    intro k u v huv
    by_cases hu : u ∈ X
    · exact Finset.mem_insert_of_mem hu
    · have hv := (hnoZ k u v huv).resolve_left hu
      exact Finset.mem_insert.mpr (.inl (hcross k v u ⟨huv.symm, Or.inl ⟨hv, hu⟩⟩ hv hu))
  rcases zero_escape_mode1_setup F hdisj hacyc hdeg hcard hno X h3 B_table hB_le2 hB_avoid
      hB_sub hB_Ib with hdone | hIc | hII
  · exact hdone
  · obtain ⟨z, a, b, c, d, hz, ha, hb, hc, hd, _, _, _, _, _, _, h0, h1, _, _⟩ := hIc
    exfalso
    apply close z hz
    intro k x y hxy hx hy
    have hm : s(x, y) ∈ (outX (F k.castSucc) X).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    fin_cases k
    · change s(x, y) ∈ (outX (F 0) X).edgeFinset at hm
      rw [h0] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> first | rfl | contradiction
    · change s(x, y) ∈ (outX (F 1) X).edgeFinset at hm
      rw [h1] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> first | rfl | contradiction
  · obtain ⟨j, a, z, ha, hz, hj, _, _, _, _, _, hother, _⟩ := hII
    exfalso
    apply close z hz
    intro k x y hxy hx hy
    by_cases hkj : k = j
    · subst k
      have hm : s(x, y) ∈ (outX (F j.castSucc) X).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
      rw [hj, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (hy (h ▸ ha)).elim
    · have hk : k = 1 - j := by fin_cases k <;> fin_cases j <;> first | rfl | contradiction
      subst k
      exact hother x y hxy hx hy

private lemma bounded_extra_embedding {V : Type*} [DecidableEq V] {n : ℕ} (e : Fin n ↪ V) (z : V)
    (hz : z ∉ Finset.univ.image e) : ∃ f : Fin (n+1) ↪ V,
      (∀ i, f i.castSucc = e i) ∧ insert z (Finset.univ.image e) ⊆ Finset.univ.image f := by
  have hz' : z ∉ Set.range e := by
    rintro ⟨i, rfl⟩
    exact hz (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let f := Fin.Embedding.snoc e hz'
  refine ⟨f, fun _ => Fin.Embedding.snoc_castSucc, ?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | h
  · exact Finset.mem_image.mpr ⟨Fin.last n, Finset.mem_univ _, Fin.Embedding.snoc_last⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, Fin.Embedding.snoc_castSucc⟩

set_option maxHeartbeats 1800000 in
private lemma zero_escape_P4_P3 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    {e : Fin 7 ↪ V}
    (he : (F 2).edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 4, e 5), s(e 5, e 6)}) :
    let X : Finset V := Finset.univ.image e
    ∀ k : Fin 2, (outX (F k.castSucc) X).edgeFinset = ∅ := by
  intro X k
  have hF2 : ∀ a b : Fin 7, s(e a, e b) ∈ ({s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 4, e 5), s(e 5, e 6)} : Finset (Sym2 V)) →
      (F 2).Adj (e a) (e b) := by
    intro a b hab; exact SimpleGraph.mem_edgeFinset.mp (by rw [he]; exact hab)
  have h01 : (F 2).Adj (e 0) (e 1) := hF2 0 1 (by simp)
  have h12 : (F 2).Adj (e 1) (e 2) := hF2 1 2 (by simp)
  have h23 : (F 2).Adj (e 2) (e 3) := hF2 2 3 (by simp)
  have h45 : (F 2).Adj (e 4) (e 5) := hF2 4 5 (by simp)
  have h56 : (F 2).Adj (e 5) (e 6) := hF2 5 6 (by simp)
  have hne : ∀ a b : Fin 7, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
  have h3 : HasThreeMatchingIn (F 2) X := by
    refine ⟨e 0, e 1, e 2, e 3, e 4, e 5, h01, h23, h45,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ?_, ?_, ?_⟩ <;>
      simp [Finset.disjoint_left, hne 0 2 (by decide), hne 0 3 (by decide), hne 1 2 (by decide),
        hne 1 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide), hne 1 4 (by decide),
        hne 1 5 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 3 4 (by decide), hne 3 5 (by decide)]
  let B := BP4P3 e
  have hB_le2 : ∀ x ∈ X, (B x).card ≤ 2 := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> simp [B, BP4P3, e.injective.eq_iff]
  have hB_avoid : ∀ x ∈ X, ∀ u v : V, s(u, v) ∈ B x → u ≠ x ∧ v ≠ x := by
    intro x hx u v huv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> simp [B, BP4P3, e.injective.eq_iff] at huv <;>
      grind only [e.injective.eq_iff]
  have hB_sub : ∀ k' : Fin 2, ∀ x z u v : V,
      (outX (F k'.castSucc) X).Adj x z → x ∈ X → z ∉ X →
      (inX (F (1 - k').castSucc) X).Adj u v → u ≠ x → v ≠ x → s(u, v) ∈ B x := by
    intro k' x z u v hxz hx hz huv hux hvx
    refine cover_table_of_labels F e [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)]
      (BP4P3 (Function.Embedding.refl _)) (B) ?_ (by
        intro i a b hab hai hbi hd hc
        fin_cases i <;> simp [BP4P3] at hc hd ⊢ <;> grind -ring only) ?_ hdisj hno hxz hx hz huv hux hvx
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro i a b
      fin_cases i <;> simp [B, BP4P3, e.injective.eq_iff]
  have hB_Ib : ∀ x y : V, x ∈ X → y ∈ X → x ≠ y →
      Disjoint (B x) (B y) ∨
      ((B x ∩ B y).card ≤ 1 ∧ (∀ u v, s(u, v) ∈ B y → u ≠ x ∧ v ≠ x) ∧
        (∀ u v, s(u, v) ∈ B x → u ≠ y ∧ v ≠ y) ∧ (F 2).Adj x y) := by
    intro x y hx hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact BP4P3_Ib (F 2) e h01 h23 i j (fun h => hxy (congrArg e h))
  apply zero_escape_of_bounded_support F hdisj hacyc hdeg hcard hno X h3 B hB_le2 hB_avoid hB_sub hB_Ib ?_ k
  intro z hz hbounded
  obtain ⟨f, hf, hsub⟩ := bounded_extra_embedding e z hz
  have hlast : ∀ u v, (F 2).Adj u v → u ∈ X := by
    intro u v huv
    have hm : s(u, v) ∈ (F 2).edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    rw [he] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
    rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have cover : ∀ i {u v}, (F i).Adj u v → u ∈ Finset.univ.image f ∧ v ∈ Finset.univ.image f := by
    intro i u v huv
    fin_cases i
    · exact ⟨hsub (hbounded 0 _ _ huv), hsub (hbounded 0 _ _ huv.symm)⟩
    · exact ⟨hsub (hbounded 1 _ _ huv), hsub (hbounded 1 _ _ huv.symm)⟩
    · exact ⟨hsub (Finset.mem_insert_of_mem (hlast _ _ huv)), hsub (Finset.mem_insert_of_mem (hlast _ _ huv.symm))⟩
  apply bounded_support_contradiction F hdisj hdeg hcard hno f cover ?_ bounded_P4_P3_on8
  intro p hp
  simp only [supportPath4Path3, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · change (F 2).Adj (f (0 : Fin 7).castSucc) (f (1 : Fin 7).castSucc)
    rw [hf, hf]; exact h01
  · change (F 2).Adj (f (1 : Fin 7).castSucc) (f (2 : Fin 7).castSucc)
    rw [hf, hf]; exact h12
  · change (F 2).Adj (f (2 : Fin 7).castSucc) (f (3 : Fin 7).castSucc)
    rw [hf, hf]; exact h23
  · change (F 2).Adj (f (4 : Fin 7).castSucc) (f (5 : Fin 7).castSucc)
    rw [hf, hf]; exact h45
  · change (F 2).Adj (f (5 : Fin 7).castSucc) (f (6 : Fin 7).castSucc)
    rw [hf, hf]; exact h56

private def BP6 {V : Type*} [DecidableEq V] (e : Fin 6 ↪ V) (x : V) : Finset (Sym2 V) :=
  if x = e 0 then {s(e 2, e 4)}
  else if x = e 1 then {s(e 2, e 4), s(e 3, e 5)}
  else if x = e 2 then {s(e 0, e 4), s(e 1, e 4)}
  else if x = e 3 then {s(e 1, e 4), s(e 1, e 5)}
  else if x = e 4 then {s(e 0, e 2), s(e 1, e 3)}
  else if x = e 5 then {s(e 1, e 3)}
  else ∅

private lemma BP6_Ib {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (e : Fin 6 ↪ V) (h01 : G.Adj (e 0) (e 1)) (h23 : G.Adj (e 2) (e 3)) (h45 : G.Adj (e 4) (e 5)) :
    ∀ i j : Fin 6, i ≠ j →
      Disjoint (BP6 e (e i)) (BP6 e (e j)) ∨
      ((BP6 e (e i) ∩ BP6 e (e j)).card ≤ 1 ∧
        (∀ u v, s(u, v) ∈ BP6 e (e j) → u ≠ e i ∧ v ≠ e i) ∧
        (∀ u v, s(u, v) ∈ BP6 e (e i) → u ≠ e j ∧ v ≠ e j) ∧ G.Adj (e i) (e j)) := by
  have hdisj_case : ∀ i j : Fin 6, i ≠ j →
      ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
          (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)) →
      Disjoint (BP6 e (e i)) (BP6 e (e j)) := by
    intro i j hij hnot
    rw [Finset.disjoint_left]
    intro ed h1 h2
    fin_cases i <;> simp [BP6, e.injective.eq_iff] at h1
    · rw [h1] at h2; fin_cases j <;> simp [BP6, e.injective.eq_iff] at h2 hij hnot
    · rcases h1 with rfl | rfl <;> fin_cases j <;> simp [BP6, e.injective.eq_iff] at h2 hij hnot
    · rcases h1 with rfl | rfl <;> fin_cases j <;> simp [BP6, e.injective.eq_iff] at h2 hij hnot
    · rcases h1 with rfl | rfl <;> fin_cases j <;> simp [BP6, e.injective.eq_iff] at h2 hij hnot
    · rcases h1 with rfl | rfl <;> fin_cases j <;> simp [BP6, e.injective.eq_iff] at h2 hij hnot
    · rw [h1] at h2; fin_cases j <;> simp [BP6, e.injective.eq_iff] at h2 hij hnot
  intro i j hij
  by_cases hpair : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      have hcap : (BP6 e (e 0) ∩ BP6 e (e 1)).card ≤ 1 := by
        have : BP6 e (e 0) ∩ BP6 e (e 1) ⊆ {s(e 2, e 4)} := by
          intro ed hed; simpa [BP6] using (Finset.mem_inter.mp hed).1
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h01⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP6] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hcap : (BP6 e (e 1) ∩ BP6 e (e 0)).card ≤ 1 := by
        have : BP6 e (e 1) ∩ BP6 e (e 0) ⊆ {s(e 2, e 4)} := by
          intro ed hed; simpa [BP6] using (Finset.mem_inter.mp hed).2
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h01.symm⟩
      · intro u v huv; simp [BP6] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hB2 : BP6 e (e 2) = {s(e 0, e 4), s(e 1, e 4)} := by simp [BP6, e.injective.eq_iff]
      have hB3 : BP6 e (e 3) = {s(e 1, e 4), s(e 1, e 5)} := by simp [BP6, e.injective.eq_iff]
      have hcap : (BP6 e (e 2) ∩ BP6 e (e 3)).card ≤ 1 := by
        have : BP6 e (e 2) ∩ BP6 e (e 3) ⊆ {s(e 1, e 4)} := by
          intro ed hed; rw [Finset.mem_inter, hB2, hB3] at hed
          simp only [Finset.mem_insert, Finset.mem_singleton] at hed
          rcases hed.1 with rfl | rfl
          · simp [e.injective.eq_iff] at hed
          · simp
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h23⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hB2 : BP6 e (e 2) = {s(e 0, e 4), s(e 1, e 4)} := by simp [BP6, e.injective.eq_iff]
      have hB3 : BP6 e (e 3) = {s(e 1, e 4), s(e 1, e 5)} := by simp [BP6, e.injective.eq_iff]
      have hcap : (BP6 e (e 3) ∩ BP6 e (e 2)).card ≤ 1 := by
        have : BP6 e (e 3) ∩ BP6 e (e 2) ⊆ {s(e 1, e 4)} := by
          intro ed hed; rw [Finset.mem_inter, hB3, hB2] at hed
          simp only [Finset.mem_insert, Finset.mem_singleton] at hed
          rcases hed.2 with rfl | rfl
          · simp [e.injective.eq_iff] at hed
          · simp
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h23.symm⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hcap : (BP6 e (e 4) ∩ BP6 e (e 5)).card ≤ 1 := by
        have : BP6 e (e 4) ∩ BP6 e (e 5) ⊆ {s(e 1, e 3)} := by
          intro ed hed; simpa [BP6, e.injective.eq_iff] using (Finset.mem_inter.mp hed).2
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h45⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
    · right
      have hcap : (BP6 e (e 5) ∩ BP6 e (e 4)).card ≤ 1 := by
        have : BP6 e (e 5) ∩ BP6 e (e 4) ⊆ {s(e 1, e 3)} := by
          intro ed hed; simpa [BP6, e.injective.eq_iff] using (Finset.mem_inter.mp hed).1
        exact (Finset.card_le_card this).trans (by simp)
      refine ⟨hcap, ?_, ?_, h45.symm⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
      · intro u v huv; simp [BP6, e.injective.eq_iff] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
  · exact Or.inl (hdisj_case i j hij hpair)

set_option maxHeartbeats 1800000 in
private lemma zero_escape_P6 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    {e : Fin 6 ↪ V}
    (he : (F 2).edgeFinset = {s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 3, e 4), s(e 4, e 5)}) :
    let X : Finset V := Finset.univ.image e
    ∀ k : Fin 2, (outX (F k.castSucc) X).edgeFinset = ∅ := by
  intro X k
  have hF2 : ∀ a b : Fin 6, s(e a, e b) ∈ ({s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 3, e 4), s(e 4, e 5)} : Finset (Sym2 V)) →
      (F 2).Adj (e a) (e b) := fun a b hab => SimpleGraph.mem_edgeFinset.mp (by rw [he]; exact hab)
  have h01 : (F 2).Adj (e 0) (e 1) := hF2 0 1 (by simp)
  have h12 : (F 2).Adj (e 1) (e 2) := hF2 1 2 (by simp)
  have h23 : (F 2).Adj (e 2) (e 3) := hF2 2 3 (by simp)
  have h34 : (F 2).Adj (e 3) (e 4) := hF2 3 4 (by simp)
  have h45 : (F 2).Adj (e 4) (e 5) := hF2 4 5 (by simp)
  have hne : ∀ a b : Fin 6, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
  have h3 : HasThreeMatchingIn (F 2) X := by
    refine ⟨e 0, e 1, e 2, e 3, e 4, e 5, h01, h23, h45,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ?_, ?_, ?_⟩ <;>
      simp [Finset.disjoint_left, hne 0 2 (by decide), hne 0 3 (by decide), hne 1 2 (by decide),
        hne 1 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide), hne 1 4 (by decide),
        hne 1 5 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 3 4 (by decide), hne 3 5 (by decide)]
  let B := BP6 e
  have hB_le2 : ∀ x ∈ X, (B x).card ≤ 2 := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> simp [B, BP6, e.injective.eq_iff]
  have hB_avoid : ∀ x ∈ X, ∀ u v : V, s(u, v) ∈ B x → u ≠ x ∧ v ≠ x := by
    intro x hx u v huv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> simp [B, BP6, e.injective.eq_iff] at huv <;>
      grind only [e.injective.eq_iff]
  have hB_sub : ∀ k' : Fin 2, ∀ x z u v : V,
      (outX (F k'.castSucc) X).Adj x z → x ∈ X → z ∉ X →
      (inX (F (1 - k').castSucc) X).Adj u v → u ≠ x → v ≠ x → s(u, v) ∈ B x := by
    intro k' x z u v hxz hx hz huv hux hvx
    refine cover_table_of_labels F e [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
      (BP6 (Function.Embedding.refl _)) (B) ?_ (by
        intro i a b hab hai hbi hd hc
        fin_cases i <;> simp [BP6] at hc hd ⊢ <;> grind -ring only) ?_ hdisj hno hxz hx hz huv hux hvx
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro i a b
      fin_cases i <;> simp [B, BP6, e.injective.eq_iff]
  have hB_Ib : ∀ x y : V, x ∈ X → y ∈ X → x ≠ y →
      Disjoint (B x) (B y) ∨
      ((B x ∩ B y).card ≤ 1 ∧ (∀ u v, s(u, v) ∈ B y → u ≠ x ∧ v ≠ x) ∧
        (∀ u v, s(u, v) ∈ B x → u ≠ y ∧ v ≠ y) ∧ (F 2).Adj x y) := by
    intro x y hx hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact BP6_Ib (F 2) e h01 h23 h45 i j (fun h => hxy (congrArg e h))
  apply zero_escape_of_bounded_support F hdisj hacyc hdeg hcard hno X h3 B hB_le2 hB_avoid hB_sub hB_Ib ?_ k
  intro z hz hbounded
  obtain ⟨f, hf, hsub⟩ := bounded_extra_embedding e z hz
  have hlast : ∀ u v, (F 2).Adj u v → u ∈ X := by
    intro u v huv
    have hm : s(u, v) ∈ (F 2).edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    rw [he] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
    rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
        (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have cover : ∀ i {u v}, (F i).Adj u v → u ∈ Finset.univ.image f ∧ v ∈ Finset.univ.image f := by
    intro i u v huv
    fin_cases i
    · exact ⟨hsub (hbounded 0 _ _ huv), hsub (hbounded 0 _ _ huv.symm)⟩
    · exact ⟨hsub (hbounded 1 _ _ huv), hsub (hbounded 1 _ _ huv.symm)⟩
    · exact ⟨hsub (Finset.mem_insert_of_mem (hlast _ _ huv)), hsub (Finset.mem_insert_of_mem (hlast _ _ huv.symm))⟩
  apply bounded_support_contradiction F hdisj hdeg hcard hno f cover ?_ bounded_P6_on7
  intro p hp
  simp only [supportPath6, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · change (F 2).Adj (f (0 : Fin 6).castSucc) (f (1 : Fin 6).castSucc)
    rw [hf, hf]; exact h01
  · change (F 2).Adj (f (1 : Fin 6).castSucc) (f (2 : Fin 6).castSucc)
    rw [hf, hf]; exact h12
  · change (F 2).Adj (f (2 : Fin 6).castSucc) (f (3 : Fin 6).castSucc)
    rw [hf, hf]; exact h23
  · change (F 2).Adj (f (3 : Fin 6).castSucc) (f (4 : Fin 6).castSucc)
    rw [hf, hf]; exact h34
  · change (F 2).Adj (f (4 : Fin 6).castSucc) (f (5 : Fin 6).castSucc)
    rw [hf, hf]; exact h45

private lemma core4_hasThreeMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcore : IsCore4Type G) :
    HasThreeMatchingIn G (Finset.univ.filter (fun v : V => 1 ≤ G.degree v)) := by
  let X := Finset.univ.filter (fun v : V => 1 ≤ G.degree v)
  have mk_in : ∀ {u v : V}, G.Adj u v → u ∈ X ∧ v ∈ X := by
    intro u v hadj
    have hu : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset _ _).mpr hadj⟩
    have hv : 1 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hadj.symm⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  rcases hcore with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · have h01 : G.Adj (e 0) (e 1) := adj_of_mem_edgeFinset (a := e 0) (b := e 1) (by rw [he]; simp)
    have h34 : G.Adj (e 3) (e 4) := adj_of_mem_edgeFinset (a := e 3) (b := e 4) (by rw [he]; simp)
    have h67 : G.Adj (e 6) (e 7) := adj_of_mem_edgeFinset (a := e 6) (b := e 7) (by rw [he]; simp)
    have hne : ∀ a b : Fin 8, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
    exact ⟨e 0, e 1, e 3, e 4, e 6, e 7, h01, h34, h67, (mk_in h01).1, (mk_in h01).2,
      (mk_in h34).1, (mk_in h34).2, (mk_in h67).1, (mk_in h67).2,
      by simp [Finset.disjoint_left, hne 0 3 (by decide), hne 0 4 (by decide), hne 1 3 (by decide), hne 1 4 (by decide)],
      by simp [Finset.disjoint_left, hne 0 6 (by decide), hne 0 7 (by decide), hne 1 6 (by decide), hne 1 7 (by decide)],
      by simp [Finset.disjoint_left, hne 3 6 (by decide), hne 3 7 (by decide), hne 4 6 (by decide), hne 4 7 (by decide)]⟩
  · have h01 : G.Adj (e 0) (e 1) := adj_of_mem_edgeFinset (a := e 0) (b := e 1) (by rw [he]; simp)
    have h23 : G.Adj (e 2) (e 3) := adj_of_mem_edgeFinset (a := e 2) (b := e 3) (by rw [he]; simp)
    have h45 : G.Adj (e 4) (e 5) := adj_of_mem_edgeFinset (a := e 4) (b := e 5) (by rw [he]; simp)
    have hne : ∀ a b : Fin 7, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
    exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, h01, h23, h45, (mk_in h01).1, (mk_in h01).2,
      (mk_in h23).1, (mk_in h23).2, (mk_in h45).1, (mk_in h45).2,
      by simp [Finset.disjoint_left, hne 0 2 (by decide), hne 0 3 (by decide), hne 1 2 (by decide), hne 1 3 (by decide)],
      by simp [Finset.disjoint_left, hne 0 4 (by decide), hne 0 5 (by decide), hne 1 4 (by decide), hne 1 5 (by decide)],
      by simp [Finset.disjoint_left, hne 2 4 (by decide), hne 2 5 (by decide), hne 3 4 (by decide), hne 3 5 (by decide)]⟩
  · have h01 : G.Adj (e 0) (e 1) := adj_of_mem_edgeFinset (a := e 0) (b := e 1) (by rw [he]; simp)
    have h23 : G.Adj (e 2) (e 3) := adj_of_mem_edgeFinset (a := e 2) (b := e 3) (by rw [he]; simp)
    have h56 : G.Adj (e 5) (e 6) := adj_of_mem_edgeFinset (a := e 5) (b := e 6) (by rw [he]; simp)
    have hne : ∀ a b : Fin 7, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
    exact ⟨e 0, e 1, e 2, e 3, e 5, e 6, h01, h23, h56, (mk_in h01).1, (mk_in h01).2,
      (mk_in h23).1, (mk_in h23).2, (mk_in h56).1, (mk_in h56).2,
      by simp [Finset.disjoint_left, hne 0 2 (by decide), hne 0 3 (by decide), hne 1 2 (by decide), hne 1 3 (by decide)],
      by simp [Finset.disjoint_left, hne 0 5 (by decide), hne 0 6 (by decide), hne 1 5 (by decide), hne 1 6 (by decide)],
      by simp [Finset.disjoint_left, hne 2 5 (by decide), hne 2 6 (by decide), hne 3 5 (by decide), hne 3 6 (by decide)]⟩
  · have h01 : G.Adj (e 0) (e 1) := adj_of_mem_edgeFinset (a := e 0) (b := e 1) (by rw [he]; simp)
    have h23 : G.Adj (e 2) (e 3) := adj_of_mem_edgeFinset (a := e 2) (b := e 3) (by rw [he]; simp)
    have h45 : G.Adj (e 4) (e 5) := adj_of_mem_edgeFinset (a := e 4) (b := e 5) (by rw [he]; simp)
    have hne : ∀ a b : Fin 6, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
    exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, h01, h23, h45, (mk_in h01).1, (mk_in h01).2,
      (mk_in h23).1, (mk_in h23).2, (mk_in h45).1, (mk_in h45).2,
      by simp [Finset.disjoint_left, hne 0 2 (by decide), hne 0 3 (by decide), hne 1 2 (by decide), hne 1 3 (by decide)],
      by simp [Finset.disjoint_left, hne 0 4 (by decide), hne 0 5 (by decide), hne 1 4 (by decide), hne 1 5 (by decide)],
      by simp [Finset.disjoint_left, hne 2 4 (by decide), hne 2 5 (by decide), hne 3 4 (by decide), hne 3 5 (by decide)]⟩

set_option maxHeartbeats 8000000 in
private lemma zero_escape_on_last {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    (hcore2 : IsCore4Type (F 2)) :
    let X : Finset V := Finset.univ.filter (fun v => 1 ≤ (F 2).degree v)
    ∀ k : Fin 2, (outX (F k.castSucc) X).edgeFinset = ∅ := by
  intro X k
  have h3 : HasThreeMatchingIn (F 2) X := core4_hasThreeMatching (F 2) hcore2
  have active_eq_image : ∀ {m : ℕ} (e : Fin m ↪ V),
      (∀ v, 1 ≤ (F 2).degree v ↔ v ∈ Finset.univ.image e) →
      X = Finset.univ.image e := by
    intro m e heq; ext v; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]; exact heq v
  rcases hcore2 with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · have hF2 : ∀ a b : Fin 8, s(e a, e b) ∈ ({s(e 0, e 1), s(e 1, e 2), s(e 3, e 4), s(e 4, e 5), s(e 6, e 7)} : Finset (Sym2 V)) →
        (F 2).Adj (e a) (e b) := fun a b hab => SimpleGraph.mem_edgeFinset.mp (by rw [he]; exact hab)
    have h01 := hF2 0 1 (by simp); have h12 := hF2 1 2 (by simp)
    have h34 := hF2 3 4 (by simp); have h45 := hF2 4 5 (by simp); have h67 := hF2 6 7 (by simp)
    have hX : X = Finset.univ.image e := active_eq_image e (fun v => by
      constructor
      · intro hpos
        rw [← (F 2).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hm : s(v, w) ∈ (F 2).edgeFinset := SimpleGraph.mem_edgeFinset.mpr (((F 2).mem_neighborFinset _ _).mp hw)
        rw [he] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
            (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;>
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        rw [← (F 2).card_neighborFinset_eq_degree]; apply Finset.card_pos.mpr
        fin_cases i
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h01⟩
        · exact ⟨e 0, ((F 2).mem_neighborFinset _ _).mpr h01.symm⟩
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h12.symm⟩
        · exact ⟨e 4, ((F 2).mem_neighborFinset _ _).mpr h34⟩
        · exact ⟨e 3, ((F 2).mem_neighborFinset _ _).mpr h34.symm⟩
        · exact ⟨e 4, ((F 2).mem_neighborFinset _ _).mpr h45.symm⟩
        · exact ⟨e 7, ((F 2).mem_neighborFinset _ _).mpr h67⟩
        · exact ⟨e 6, ((F 2).mem_neighborFinset _ _).mpr h67.symm⟩)
    rw [hX] at h3 ⊢
    have hne : ∀ a b : Fin 8, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
    refine zero_escape_B4 F hdisj hacyc hdeg hcard hno (Finset.univ.image e) h3
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (hne 1 4 (by decide)) (hne 1 6 (by decide)) (hne 1 7 (by decide))
      (hne 4 6 (by decide)) (hne 4 7 (by decide)) (hne 6 7 (by decide)) h67 ?_ k
    intro k' x z u v hxz hx hz huv hux hvx
    refine cover_table_of_labels F e [(0, 1), (1, 2), (3, 4), (4, 5), (6, 7)]
      (B4 (1 : Fin 8) (4 : Fin 8) (6 : Fin 8) (7 : Fin 8)) (B4 (e 1) (e 4) (e 6) (e 7)) ?_ (by
        intro i a b hab hai hbi hd hc
        fin_cases i <;> simp [B4] at hc hd ⊢ <;> grind -ring only) ?_ hdisj hno hxz hx hz huv hux hvx
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro i a b
      fin_cases i <;> simp [B4, e.injective.eq_iff]
  · have hF2 : ∀ a b : Fin 7, s(e a, e b) ∈ ({s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 4, e 5), s(e 5, e 6)} : Finset (Sym2 V)) →
        (F 2).Adj (e a) (e b) := fun a b hab => SimpleGraph.mem_edgeFinset.mp (by rw [he]; exact hab)
    have h01 := hF2 0 1 (by simp); have h12 := hF2 1 2 (by simp); have h23 := hF2 2 3 (by simp)
    have h45 := hF2 4 5 (by simp); have h56 := hF2 5 6 (by simp)
    have hX : X = Finset.univ.image e := active_eq_image e (fun v => by
      constructor
      · intro hpos; rw [← (F 2).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hm : s(v, w) ∈ (F 2).edgeFinset := SimpleGraph.mem_edgeFinset.mpr (((F 2).mem_neighborFinset _ _).mp hw)
        rw [he] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
            (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        rw [← (F 2).card_neighborFinset_eq_degree]; apply Finset.card_pos.mpr
        fin_cases i
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h01⟩
        · exact ⟨e 0, ((F 2).mem_neighborFinset _ _).mpr h01.symm⟩
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h12.symm⟩
        · exact ⟨e 2, ((F 2).mem_neighborFinset _ _).mpr h23.symm⟩
        · exact ⟨e 5, ((F 2).mem_neighborFinset _ _).mpr h45⟩
        · exact ⟨e 4, ((F 2).mem_neighborFinset _ _).mpr h45.symm⟩
        · exact ⟨e 5, ((F 2).mem_neighborFinset _ _).mpr h56.symm⟩)
    rw [hX]; exact zero_escape_P4_P3 F hdisj hacyc hdeg hcard hno he k
  · have hF2 : ∀ a b : Fin 7, s(e a, e b) ∈ ({s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 3, e 4), s(e 5, e 6)} : Finset (Sym2 V)) →
        (F 2).Adj (e a) (e b) := fun a b hab => SimpleGraph.mem_edgeFinset.mp (by rw [he]; exact hab)
    have h01 := hF2 0 1 (by simp); have h12 := hF2 1 2 (by simp); have h23 := hF2 2 3 (by simp)
    have h34 := hF2 3 4 (by simp); have h56 := hF2 5 6 (by simp)
    have hX : X = Finset.univ.image e := active_eq_image e (fun v => by
      constructor
      · intro hpos; rw [← (F 2).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hm : s(v, w) ∈ (F 2).edgeFinset := SimpleGraph.mem_edgeFinset.mpr (((F 2).mem_neighborFinset _ _).mp hw)
        rw [he] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
            (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        rw [← (F 2).card_neighborFinset_eq_degree]; apply Finset.card_pos.mpr
        fin_cases i
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h01⟩
        · exact ⟨e 0, ((F 2).mem_neighborFinset _ _).mpr h01.symm⟩
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h12.symm⟩
        · exact ⟨e 2, ((F 2).mem_neighborFinset _ _).mpr h23.symm⟩
        · exact ⟨e 3, ((F 2).mem_neighborFinset _ _).mpr h34.symm⟩
        · exact ⟨e 6, ((F 2).mem_neighborFinset _ _).mpr h56⟩
        · exact ⟨e 5, ((F 2).mem_neighborFinset _ _).mpr h56.symm⟩)
    rw [hX] at h3 ⊢
    have hne : ∀ a b : Fin 7, a ≠ b → e a ≠ e b := fun _ _ h => e.injective.ne h
    refine zero_escape_B4 F hdisj hacyc hdeg hcard hno (Finset.univ.image e) h3
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (hne 1 3 (by decide)) (hne 1 5 (by decide)) (hne 1 6 (by decide))
      (hne 3 5 (by decide)) (hne 3 6 (by decide)) (hne 5 6 (by decide)) h56 ?_ k
    intro k' x z u v hxz hx hz huv hux hvx
    refine cover_table_of_labels F e [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6)]
      (B4 (1 : Fin 7) (3 : Fin 7) (5 : Fin 7) (6 : Fin 7)) (B4 (e 1) (e 3) (e 5) (e 6)) ?_ (by
        intro i a b hab hai hbi hd hc
        fin_cases i <;> simp [B4] at hc hd ⊢ <;> grind -ring only) ?_ hdisj hno hxz hx hz huv hux hvx
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro i a b
      fin_cases i <;> simp [B4, e.injective.eq_iff]
  · have hF2 : ∀ a b : Fin 6, s(e a, e b) ∈ ({s(e 0, e 1), s(e 1, e 2), s(e 2, e 3), s(e 3, e 4), s(e 4, e 5)} : Finset (Sym2 V)) →
        (F 2).Adj (e a) (e b) := fun a b hab => SimpleGraph.mem_edgeFinset.mp (by rw [he]; exact hab)
    have h01 := hF2 0 1 (by simp); have h12 := hF2 1 2 (by simp); have h23 := hF2 2 3 (by simp)
    have h34 := hF2 3 4 (by simp); have h45 := hF2 4 5 (by simp)
    have hX : X = Finset.univ.image e := active_eq_image e (fun v => by
      constructor
      · intro hpos; rw [← (F 2).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hm : s(v, w) ∈ (F 2).edgeFinset := SimpleGraph.mem_edgeFinset.mpr (((F 2).mem_neighborFinset _ _).mp hw)
        rw [he] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) |
            (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        rw [← (F 2).card_neighborFinset_eq_degree]; apply Finset.card_pos.mpr
        fin_cases i
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h01⟩
        · exact ⟨e 0, ((F 2).mem_neighborFinset _ _).mpr h01.symm⟩
        · exact ⟨e 1, ((F 2).mem_neighborFinset _ _).mpr h12.symm⟩
        · exact ⟨e 2, ((F 2).mem_neighborFinset _ _).mpr h23.symm⟩
        · exact ⟨e 3, ((F 2).mem_neighborFinset _ _).mpr h34.symm⟩
        · exact ⟨e 4, ((F 2).mem_neighborFinset _ _).mpr h45.symm⟩)
    rw [hX]; exact zero_escape_P6 F hdisj hacyc hdeg hcard hno he k

private lemma zero_escape_all {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    (hcore : ∀ i : Fin 3, IsCore4Type (F i)) :
    let X : Finset V := Finset.univ.filter (fun v => 1 ≤ (F 2).degree v)
    ∀ i : Fin 3, ∀ v : V, 1 ≤ (F i).degree v ↔ v ∈ X := by
  intro X
  have perm_incl : ∀ σ : Equiv.Perm (Fin 3),
      ∀ k : Fin 2, ∀ v : V, 1 ≤ (F (σ k.castSucc)).degree v → 1 ≤ (F (σ 2)).degree v := by
    intro σ k v hv
    let F' : Fin 3 → SimpleGraph V := fun i => F (σ i)
    have hdisj' : ∀ i l, i ≠ l → Disjoint (F' i).edgeSet (F' l).edgeSet :=
      fun i l hil => hdisj _ _ (fun h => hil (σ.injective h))
    have hacyc' : ∀ i, (F' i).IsAcyclic := fun i => hacyc (σ i)
    have hdeg' : ∀ i w, (F' i).degree w ≤ 2 := fun i w => hdeg (σ i) w
    have hcard' : ∀ i, (F' i).edgeFinset.card = 5 := fun i => hcard (σ i)
    have hno' : ¬ HasRainbow3 F' := by
      rintro ⟨u, w, hadj, hdisj_uw⟩
      apply hno
      refine ⟨u ∘ σ.symm, w ∘ σ.symm, fun i => ?_, fun i l hil => hdisj_uw _ _ (σ.symm.injective.ne hil)⟩
      have hi := hadj (σ.symm i)
      dsimp [F'] at hi; rw [Equiv.apply_symm_apply] at hi; exact hi
    have hcore2' : IsCore4Type (F' 2) := hcore (σ 2)
    let X' := Finset.univ.filter (fun u : V => 1 ≤ (F' 2).degree u)
    have hzero := zero_escape_on_last F' hdisj' hacyc' hdeg' hcard' hno' hcore2' k
    have h3' := core4_hasThreeMatching (F' 2) hcore2'
    have hnoZ := no_edges_inZ F' hdeg' hcard' hno' X' h3' k
    rw [← (F' k.castSucc).card_neighborFinset_eq_degree] at hv
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hv
    have hadj : (F' k.castSucc).Adj v w := ((F' k.castSucc).mem_neighborFinset _ _).mp hw
    by_contra hv_not
    have hv_notX : v ∉ X' := fun hm => hv_not (Finset.mem_filter.mp hm).2
    rcases hnoZ v w hadj with h | hwX
    · exact hv_notX h
    · have hout : s(v, w) ∈ (outX (F' k.castSucc) X').edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ⟨hadj, Or.inr ⟨hv_notX, hwX⟩⟩
      rw [hzero] at hout; simp at hout
  have s0 : ∀ v : V, 1 ≤ (F 0).degree v → 1 ≤ (F 2).degree v := perm_incl (Equiv.refl _) 0
  have s1 : ∀ v : V, 1 ≤ (F 1).degree v → 1 ≤ (F 2).degree v := perm_incl (Equiv.refl _) 1
  have s20 : ∀ v : V, 1 ≤ (F 2).degree v → 1 ≤ (F 0).degree v := by
    intro v hv
    have h := perm_incl (Equiv.swap (0 : Fin 3) 2) 0 v
    simp only [Fin.castSucc_zero] at h
    exact h hv
  have s21 : ∀ v : V, 1 ≤ (F 2).degree v → 1 ≤ (F 1).degree v := by
    intro v hv
    have h := perm_incl (Equiv.swap (1 : Fin 3) 2) 1 v
    simp only [Fin.castSucc_one] at h
    exact h hv
  intro i v
  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i
  · exact ⟨s0 v, s20 v⟩
  · exact ⟨s1 v, s21 v⟩
  · exact Iff.rfl

private lemma shared_support_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (_hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F)
    (hcore : ∀ i : Fin 3, IsCore4Type (F i))
    (hshared : ∀ i v, 1 ≤ (F i).degree v ↔ 1 ≤ (F 2).degree v) : False := by
  rcases hcore 2 with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · apply shared_support_of_template F hdisj hdeg hcard hno hshared e ?_ bounded_2P3_P2_on8
    simpa only [supportTwoPath3Edge, Finset.image_insert, Finset.image_singleton] using he
  · apply shared_support_of_template F hdisj hdeg hcard hno hshared e ?_ bounded_P4_P3_on7
    simpa only [supportPath4Path3, Finset.image_insert, Finset.image_singleton] using he
  · apply shared_support_of_template F hdisj hdeg hcard hno hshared e ?_ bounded_P5_P2_on7
    simpa only [supportPath5Edge, Finset.image_insert, Finset.image_singleton] using he
  · apply shared_support_of_template F hdisj hdeg hcard hno hshared e ?_ bounded_P6_on6
    simpa only [supportPath6, Finset.image_insert, Finset.image_singleton] using he

private lemma hasRainbow3_of_perm {V : Type*} {F : Fin 3 → SimpleGraph V}
    (σ : Equiv.Perm (Fin 3)) (h : HasRainbow3 (F ∘ σ)) : HasRainbow3 F := by
  obtain ⟨u, v, hadj, hsep⟩ := h
  refine ⟨u ∘ σ.symm, v ∘ σ.symm, fun i => ?_,
    fun i l hil => hsep _ _ (σ.symm.injective.ne hil)⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hadj (σ.symm i)

private lemma core4_of_no_rainbow3 {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [decAdj : ∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) (hno : ¬ HasRainbow3 F) :
    ∀ i, IsCore4Type (F i) := by
  intro i
  let σ := Equiv.swap (2 : Fin 3) i
  let F' := F ∘ σ
  let : ∀ j, DecidableRel (F' j).Adj := fun j => decAdj (σ j)
  have hdisj' : ∀ j l, j ≠ l → Disjoint (F' j).edgeSet (F' l).edgeSet :=
    fun j l hjl => hdisj _ _ (σ.injective.ne hjl)
  have hacyc' : ∀ j, (F' j).IsAcyclic := fun j => hacyc (σ j)
  have hdeg' : ∀ j v, (F' j).degree v ≤ 2 := fun j v => hdeg (σ j) v
  have hcard' : ∀ j, (F' j).edgeFinset.card = 5 := fun j => hcard (σ j)
  have hno' : ¬ HasRainbow3 F' := fun h => hno (hasRainbow3_of_perm σ h)
  rcases classify5 (F' 2) (hacyc' 2) (hdeg' 2) (hcard' 2) with h | h | h | h
  · exact (hno' (elim_5P2 F' hdisj' hacyc' hdeg' hcard' h)).elim
  · exact (hno' (elim_P3_3P2 F' hdisj' hacyc' hdeg' hcard' h)).elim
  · exact (hno' (elim_P4_2P2 F' hdisj' hacyc' hdeg' hcard' h)).elim
  · simpa only [F', Function.comp_apply, σ, Equiv.swap_apply_left] using h

private lemma hasRainbow3_of_five_edges {V : Type*} [Fintype V] [DecidableEq V]
    (F : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (F i).Adj]
    (hdisj : ∀ i l, i ≠ l → Disjoint (F i).edgeSet (F l).edgeSet)
    (hacyc : ∀ i, (F i).IsAcyclic) (hdeg : ∀ i v, (F i).degree v ≤ 2)
    (hcard : ∀ i, (F i).edgeFinset.card = 5) : HasRainbow3 F := by
  classical
  by_contra hno
  have hcore := core4_of_no_rainbow3 F hdisj hacyc hdeg hcard hno
  have hshared : ∀ i v, 1 ≤ (F i).degree v ↔ 1 ≤ (F 2).degree v := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      zero_escape_all F hdisj hacyc hdeg hcard hno hcore
  exact shared_support_contradiction F hdisj hacyc hdeg hcard hno hcore hshared

end H2Proof

open H2Proof in
theorem OMA.solution : OMA.R_arxiv_1905_05986_R2.H2 := by
  classical
  intro n F hdisj hacyc hdeg hcard
  choose F' hle hcard' using (fun i => exists_subgraph_ncard (F i) 5 (hcard i))
  let : ∀ i, DecidableRel (F i).Adj := fun _ => Classical.decRel _
  let : ∀ i, DecidableRel (F' i).Adj := fun _ => Classical.decRel _
  apply hasRainbow3_of_le hle
  refine hasRainbow3_of_five_edges F' ?_ (fun i => (hacyc i).anti (hle i)) ?_ ?_
  · intro i l hil
    exact (hdisj i l hil).mono (SimpleGraph.edgeSet_mono (hle i)) (SimpleGraph.edgeSet_mono (hle l))
  · intro i v
    exact (degree_le_of_le (hle i) v).trans (by
      rw [← ncard_neighborSet_eq_degree]
      exact hdeg i v)
  · intro i
    rw [← ncard_edgeSet_eq_card]
    exact hcard' i
