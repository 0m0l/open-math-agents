import OMAReductions.R_opg_57_regular_moore_graph_R1

-- Step opg-57-regular-moore-graph.R1.H2: hypothesis H2 of reduction opg-57-regular-moore-graph.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- Moore bound counting. For a vertex v, the neighbours u of v and the neighbours of u other
-- than v give 57 * 56 vertices, pairwise distinct (no 4-cycle) and distinct from v and its
-- neighbours (no triangle). As 1 + 57 + 57 * 56 = 3250, every vertex is within distance 2 of v.
-- This gives ediam = 2 (the graph is not complete), and an explicit 5-cycle; no triangle and
-- no 4-cycle give egirth at least 5.

namespace OMA.Moore57

open SimpleGraph

variable {G : SimpleGraph (Fin 3250)}

/-- Degree in the form of a neighbour finset. -/
lemma deg_card [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 3250, Nat.card { w : Fin 3250 // G.Adj v w } = 57) (v : Fin 3250) :
    (G.neighborFinset v).card = 57 := by
  have hcard : (G.neighborFinset v).card = Nat.card { w : Fin 3250 // G.Adj v w } := by
    rw [SimpleGraph.neighborFinset_eq_filter,
      ← Fintype.card_subtype (fun w : Fin 3250 => G.Adj v w), ← Nat.card_eq_fintype_card]
  rw [hcard]
  exact hdeg v

set_option maxRecDepth 8000 in
/-- Moore counting: every vertex is `v`, a neighbour of `v`, or shares a neighbour with `v`. -/
lemma near (hdeg : ∀ v : Fin 3250, Nat.card { w : Fin 3250 // G.Adj v w } = 57)
    (htri : ∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b c d : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (v x : Fin 3250) : x = v ∨ G.Adj v x ∨ ∃ u, G.Adj v u ∧ G.Adj u x := by
  have : DecidableRel G.Adj := Classical.decRel _
  have hd := deg_card hdeg
  set N := G.neighborFinset v with hN
  set T := N.sigma (fun u => (G.neighborFinset u).erase v) with hT
  have hTc : T.card = 57 * 56 := by
    rw [hT, Finset.card_sigma]
    have : ∀ u ∈ N, ((G.neighborFinset u).erase v).card = 56 := by
      intro u hu
      have hvu : v ∈ G.neighborFinset u := by
        rw [mem_neighborFinset]
        exact (G.adj_symm ((mem_neighborFinset G v u).mp hu))
      rw [Finset.card_erase_of_mem hvu, hd u]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hN, hd, smul_eq_mul]
  set I := T.image (fun p => p.2) with hI
  have hIc : I.card = 57 * 56 := by
    rw [hI, Finset.card_image_of_injOn, hTc]
    rintro ⟨u, w⟩ hp ⟨u', w'⟩ hp' heq
    simp only at heq
    subst heq
    simp only [hT, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, hN, mem_neighborFinset,
      Finset.mem_erase] at hp hp'
    obtain ⟨hvu, hwv, huw⟩ := hp
    obtain ⟨hvu', -, hu'w⟩ := hp'
    rcases hc4 v u w u' hvu huw (G.adj_symm hu'w) (G.adj_symm hvu') with h | h
    · exact absurd h.symm hwv
    · subst h; rfl
  have hdisj1 : Disjoint N I := by
    rw [Finset.disjoint_left]
    intro w hwN hwI
    rw [hI, Finset.mem_image] at hwI
    obtain ⟨⟨u, w'⟩, hp, rfl⟩ := hwI
    simp only [hT, Finset.mem_sigma, hN, mem_neighborFinset, Finset.mem_erase] at hp hwN
    exact htri v u w' hp.1 hp.2.2 (G.adj_symm hwN)
  have hvN : v ∉ N := by
    rw [hN, mem_neighborFinset]
    exact G.irrefl
  have hvI : v ∉ I := by
    intro hv
    rw [hI, Finset.mem_image] at hv
    obtain ⟨⟨u, w'⟩, hp, rfl⟩ := hv
    simp only [hT, Finset.mem_sigma, Finset.mem_erase] at hp
    exact hp.2.1 rfl
  have hall : insert v (N ∪ I) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (Finset.notMem_union.mpr ⟨hvN, hvI⟩),
      Finset.card_union_of_disjoint hdisj1, hIc, hN, hd, Fintype.card_fin]
  have hx : x ∈ insert v (N ∪ I) := by rw [hall]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_union] at hx
  rcases hx with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((mem_neighborFinset G v x).mp h))
  · right; right
    rw [hI, Finset.mem_image] at h
    obtain ⟨⟨u, w'⟩, hp, rfl⟩ := h
    simp only [hT, Finset.mem_sigma, hN, mem_neighborFinset, Finset.mem_erase] at hp
    exact ⟨u, hp.1, hp.2.2⟩

/-- Every cycle has length at least five. -/
lemma five_le_len
    (htri : ∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b c d : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (a : Fin 3250) (w : G.Walk a a) (hw : w.IsCycle) : 5 ≤ w.length := by
  have h3 := hw.three_le_length
  by_contra hlt0
  have hlt := not_le.mp hlt0
  rcases w with _ | ⟨h1, w1⟩
  · simp at h3
  rcases w1 with _ | ⟨h2, w2⟩
  · simp at h3
  rcases w2 with _ | ⟨h3', w3⟩
  · simp at h3
  rcases w3 with _ | ⟨h4, w4⟩
  · exact htri _ _ _ h1 h2 h3'
  rcases w4 with _ | ⟨h5, w5⟩
  · have hc := hw.2
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc4 _ _ _ _ h1 h2 h3' h4 with h | h
    · exact hc.2.1 (Or.inr h.symm)
    · exact hc.1 (Or.inr (Or.inl h))
  · simp only [Walk.length_cons] at hlt
    omega

end OMA.Moore57

namespace OMA.Moore57

open SimpleGraph

variable {G : SimpleGraph (Fin 3250)}

lemma ediam_two (hdeg : ∀ v : Fin 3250, Nat.card { w : Fin 3250 // G.Adj v w } = 57)
    (htri : ∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b c d : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d) :
    G.ediam = 2 := by
  have hle : G.ediam ≤ 2 := by
    apply ediam_le_of_edist_le
    intro u x
    rcases near hdeg htri hc4 u x with h | h | ⟨w, h1, h2⟩
    · subst h; simp
    · calc G.edist u x ≤ (Walk.cons h Walk.nil).length := edist_le _
        _ ≤ 2 := by simp
    · calc G.edist u x ≤ (Walk.cons h1 (Walk.cons h2 Walk.nil)).length := edist_le _
        _ = 2 := by simp
  have hne0 : G.ediam ≠ 0 := ediam_ne_zero
  have hne1 : G.ediam ≠ 1 := by
    rw [Ne, ediam_eq_one]
    intro htop
    have : DecidableRel G.Adj := Classical.decRel _
    have h57 := deg_card hdeg 0
    have hall : G.neighborFinset 0 = Finset.univ.erase 0 := by
      ext w
      rw [mem_neighborFinset, Finset.mem_erase, htop, top_adj]
      simp [eq_comm]
    rw [hall, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at h57
    omega
  have hnt : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
  lift G.ediam to ℕ using hnt with d hd
  norm_cast at hle hne0 hne1 ⊢
  omega

lemma egirth_five (hdeg : ∀ v : Fin 3250, Nat.card { w : Fin 3250 // G.Adj v w } = 57)
    (htri : ∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b c d : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d) :
    G.egirth = 5 := by
  have : DecidableRel G.Adj := Classical.decRel _
  apply le_antisymm
  · have hd := deg_card hdeg
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ :
        ∃ a ∈ G.neighborFinset 0, ∃ b ∈ G.neighborFinset 0, a ≠ b :=
      Finset.one_lt_card.mp (by rw [hd 0]; norm_num)
    rw [mem_neighborFinset] at hu1 hu2
    have hv1 : (0 : Fin 3250) ∈ G.neighborFinset u1 := by
      rw [mem_neighborFinset]; exact G.adj_symm hu1
    obtain ⟨w, hw, hw0⟩ := Finset.exists_mem_ne (by rw [hd u1]; norm_num) (0 : Fin 3250)
    rw [mem_neighborFinset] at hw
    have hwu2 : ¬ G.Adj w u2 := by
      intro h
      rcases hc4 0 u1 w u2 hu1 hw h (G.adj_symm hu2) with h' | h'
      · exact hw0 h'.symm
      · exact hu12 h'
    have hw2 : w ≠ u2 := by
      intro h
      subst h
      exact htri 0 u1 w hu1 hw (G.adj_symm hu2)
    obtain ⟨x, hwx, hxu2⟩ : ∃ x, G.Adj w x ∧ G.Adj x u2 := by
      rcases near hdeg htri hc4 w u2 with h | h | h
      · exact absurd h.symm hw2
      · exact absurd h hwu2
      · exact h
    have hx0 : x ≠ 0 := by
      intro h
      subst h
      exact htri _ u1 w hu1 hw hwx
    have hx1 : x ≠ u1 := by
      intro h
      subst h
      exact htri _ x u2 hu1 hxu2 (G.adj_symm hu2)
    have h01 : (0 : Fin 3250) ≠ u1 := G.ne_of_adj hu1
    have h02 : (0 : Fin 3250) ≠ u2 := G.ne_of_adj hu2
    have h1w : u1 ≠ w := G.ne_of_adj hw
    have hwx' : w ≠ x := G.ne_of_adj hwx
    have hx2 : x ≠ u2 := G.ne_of_adj hxu2
    have h0w : (0 : Fin 3250) ≠ w := fun h => hw0 h.symm
    let c : G.Walk 0 0 :=
      Walk.cons hu1 (Walk.cons hw (Walk.cons hwx (Walk.cons hxu2
        (Walk.cons (G.adj_symm hu2) Walk.nil))))
    have hc : c.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, by simp [c], ?_⟩
      · rw [Walk.isTrail_def]
        simp [c, Sym2.eq_iff, h01, h02, h1w, hwx', hx2, h0w, hx0, hx1, hw2, hu12,
          h01.symm, h02.symm, h1w.symm, hwx'.symm, hx2.symm, h0w.symm, hx0.symm, hx1.symm,
          hw2.symm, hu12.symm]
      · simp [c, h01, h02, h1w, hwx', hx2, h0w, hx0, hx1, hw2, hu12,
          h01.symm, h02.symm, h1w.symm, hwx'.symm, hx2.symm, h0w.symm, hx0.symm, hx1.symm,
          hw2.symm, hu12.symm]
    calc G.egirth ≤ c.length := egirth_le_length hc
      _ = 5 := by simp [c]
  · rw [le_egirth]
    intro a w hw
    exact_mod_cast five_le_len htri hc4 a w hw

end OMA.Moore57

theorem OMA.solution : OMA.R_opg_57_regular_moore_graph_R1.H2 := by
  intro G hdeg htri hc4
  exact ⟨OMA.Moore57.ediam_two hdeg htri hc4, OMA.Moore57.egirth_five hdeg htri hc4⟩
