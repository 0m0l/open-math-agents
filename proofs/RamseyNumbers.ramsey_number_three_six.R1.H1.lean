import OMAReductions.R_RamseyNumbers_ramsey_number_three_six_R1

-- Step RamseyNumbers.ramsey_number_three_six.R1.H1: hypothesis H1 of reduction RamseyNumbers.ramsey_number_three_six.R1
-- Credit: @michielkosters
-- H1 := ∀ (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj], G.CliqueFree 3 →     (∀ v, G.degree v = 4 ∨ G.degree v = 5) → (∃ v, G.degree v = 4) → ¬ Gᶜ.CliqueFree 6  -- The remaining case is a 5-regular triangle-free graph.

open SimpleGraph

private lemma q1
    (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6)
    (x : Fin 18) (hx : G.degree x = 4)
    (y : Fin 18) (hy : y ∈ Gᶜ.neighborFinset x) :
    (Gᶜ.neighborFinset x ∩ G.neighborFinset y).card = 4 := by
  classical
  have z3 : (Gᶜ.neighborFinset x).card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 13) (s := Gᶜ.neighborFinset x) (by simp [z3])
  have z2 : Finset.univ.map f ⊆ Gᶜ.neighborFinset x := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact hf ⟨i, rfl⟩
  have z5 : Finset.univ.map f = Gᶜ.neighborFinset x :=
    Finset.eq_of_subset_of_card_le z2 (by simp [z3])
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have hH : H.CliqueFree 3 := CliqueFree.comap e.isContained hG
  have z6 : Hᶜ.CliqueFree 5 := by
    intro t ht
    have hs : Gᶜ.IsNClique 5 (t.map f) := by
      refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
      intro u hu v hv z8
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
      exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => z8 (congrArg f he)))
    apply hc _ (hs.insert (a := x) ?_)
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
    exact (Gᶜ.mem_neighborFinset x (f i)).mp (hf ⟨i, rfl⟩)
  have z1 : ∀ i : Fin 13, H.degree i = 4 := by
    intro i
    have z9 := OMA.R_RamseyNumbers_ramsey_number_three_six_R1.degree_lt H hH z6 i
    have z7 := OMA.R_RamseyNumbers_ramsey_number_three_six_R1.nonneighbors_lt
      OMA.R_RamseyNumbers_ramsey_number_three_six_R1.nine_works H hH z6 i
    rw [H.degree_compl, Fintype.card_fin] at z7
    omega
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (z5 ▸ hy)
  have z4 : Gᶜ.neighborFinset x ∩ G.neighborFinset (f i) = (H.neighborFinset i).map f := by
    ext w
    simp only [← z5, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨j, rfl⟩, z0⟩
      exact ⟨j, z0, rfl⟩
    · rintro ⟨j, z0, rfl⟩
      exact ⟨⟨j, rfl⟩, z0⟩
  rw [z4, Finset.card_map, H.card_neighborFinset_eq_degree, z1 i]

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_six_R1.H1 := by
  intro G _ hG z18 ⟨v, hv⟩ hc
  let A := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have z9 : A.card = 4 := by
    rw [G.card_neighborFinset_eq_degree, hv]
  have z13 : B.card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have z3 : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w z27 z11
    rw [G.mem_neighborFinset] at z27
    rw [Gᶜ.mem_neighborFinset] at z11
    exact z11.2 z27
  have z1 : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy z28
    have z30 := G.isIndepSet_neighborSet_of_triangleFree hG v
    exact z30 ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy)
      (G.ne_of_adj z28) z28
  have z4 : ∀ u ∈ B, (A ∩ G.neighborFinset u).card ≤ 1 := by
    intro u hu
    have z16 := q1 G hG hc v hv u hu
    have z32 : G.neighborFinset u ⊆ A ∪ B := by
      intro w hw
      rw [G.mem_neighborFinset] at hw
      have z10 : v ≠ w := by
        rintro rfl
        exact ((Gᶜ.mem_neighborFinset v u).mp hu).2 hw.symm
      by_cases z0 : G.Adj v w
      · exact Finset.mem_union_left _ ((G.mem_neighborFinset v w).mpr z0)
      · exact Finset.mem_union_right _ ((Gᶜ.mem_neighborFinset v w).mpr ⟨z10, z0⟩)
    have z20 : G.neighborFinset u = (A ∩ G.neighborFinset u) ∪ (B ∩ G.neighborFinset u) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (z32 hw) with hA | hB
        · exact Or.inl ⟨hA, hw⟩
        · exact Or.inr ⟨hB, hw⟩
      · rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> exact hw
    have z15 : Disjoint (A ∩ G.neighborFinset u) (B ∩ G.neighborFinset u) :=
      z3.mono Finset.inter_subset_left Finset.inter_subset_left
    have z36 : G.degree u = (A ∩ G.neighborFinset u).card + (B ∩ G.neighborFinset u).card := by
      conv_lhs => rw [← G.card_neighborFinset_eq_degree, z20, Finset.card_union_of_disjoint z15]
    change (B ∩ G.neighborFinset u).card = 4 at z16
    rcases z18 u with h4 | h5 <;> omega
  have z40 : (∑ u ∈ B, (A ∩ G.neighborFinset u).card) ≤ 13 := by
    calc ∑ u ∈ B, (A ∩ G.neighborFinset u).card
      _ ≤ ∑ _u ∈ B, 1 := Finset.sum_le_sum z4
      _ = 13 := by simp [z13]
  have z5 : ∀ a ∈ A, (B ∩ G.neighborFinset a).card + 1 = G.degree a := by
    intro a ha
    have z21 : v ∈ G.neighborFinset a :=
      (G.mem_neighborFinset a v).mpr ((G.mem_neighborFinset v a).mp ha).symm
    have z37 : B ∩ G.neighborFinset a = (G.neighborFinset a).erase v := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_erase, Gᶜ.mem_neighborFinset,
        G.mem_neighborFinset, B]
      constructor
      · rintro ⟨⟨z10, _⟩, z2⟩
        exact ⟨z10.symm, z2⟩
      · rintro ⟨z41, z2⟩
        refine ⟨⟨z41.symm, ?_⟩, z2⟩
        intro z0
        exact z1 a ha w ((G.mem_neighborFinset v w).mpr z0) z2
    rw [z37, Finset.card_erase_add_one z21, G.card_neighborFinset_eq_degree]
  have z39 : 15 ≤ ∑ x ∈ A, (B ∩ G.neighborFinset x).card := by
    by_cases h3 : ∃ a ∈ A, (B ∩ G.neighborFinset a).card = 3
    · rcases h3 with ⟨a, z7, z44⟩
      have z17 : G.degree a = 4 := by
        have := z5 a z7
        omega
      have z22 : ∀ a' ∈ A.erase a, (B ∩ G.neighborFinset a').card = 4 := by
        intro a' z25
        have z12 : a' ∈ A := Finset.mem_of_mem_erase z25
        have z26 : a ≠ a' := (Finset.ne_of_mem_erase z25).symm
        have z14 : a' ∈ Gᶜ.neighborFinset a :=
          (Gᶜ.mem_neighborFinset a a').mpr ⟨z26, z1 a z7 a' z12⟩
        have z31 := q1 G hG hc a z17 a' z14
        have z19 : Gᶜ.neighborFinset a ∩ G.neighborFinset a' = B ∩ G.neighborFinset a' := by
          ext w
          simp only [Finset.mem_inter, Gᶜ.mem_neighborFinset, G.mem_neighborFinset, B]
          constructor
          · rintro ⟨⟨_, z2⟩, z6⟩
            refine ⟨⟨?_, ?_⟩, z6⟩
            · rintro rfl
              exact z2 ((G.mem_neighborFinset v a).mp z7).symm
            · intro z10
              exact z1 a' z12 w ((G.mem_neighborFinset v w).mpr z10) z6
          · rintro ⟨z11, z6⟩
            refine ⟨⟨?_, ?_⟩, z6⟩
            · rintro rfl
              exact Finset.disjoint_left.mp z3 z7 ((Gᶜ.mem_neighborFinset v a).mpr z11)
            · intro z2
              have z23 : ({a, a'} : Finset (Fin 18)) ⊆ A ∩ G.neighborFinset w := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with z42 | z33
                · rw [z42]
                  exact Finset.mem_inter.mpr ⟨z7, (G.mem_neighborFinset w a).mpr z2.symm⟩
                · rw [z33]
                  exact Finset.mem_inter.mpr ⟨z12, (G.mem_neighborFinset w a').mpr z6.symm⟩
              have z38 := Finset.card_le_card z23
              rw [Finset.card_pair z26] at z38
              have z43 := z4 w ((Gᶜ.mem_neighborFinset v w).mpr z11)
              omega
        rw [← z19, z31]
      have z35 := Finset.add_sum_erase A (fun x => (B ∩ G.neighborFinset x).card) z7
      have z8 : (A.erase a).card = 3 := by
        rw [Finset.card_erase_of_mem z7, z9]
      have z24 : ∑ x ∈ A.erase a, (B ∩ G.neighborFinset x).card = 12 := by
        calc ∑ x ∈ A.erase a, (B ∩ G.neighborFinset x).card
          _ = ∑ _x ∈ A.erase a, 4 := Finset.sum_congr rfl z22
          _ = 12 := by simp [z8]
      omega
    · have z29 : ∀ x ∈ A, (B ∩ G.neighborFinset x).card = 4 := by
        intro x hx
        have := z5 x hx
        rcases z18 x with h4 | h5
        · exfalso; exact h3 ⟨x, hx, by omega⟩
        · omega
      calc 15 ≤ 16 := by omega
        _ = ∑ _x ∈ A, 4 := by simp [z9]
        _ = ∑ x ∈ A, (B ∩ G.neighborFinset x).card := (Finset.sum_congr rfl z29).symm
  have z34 :
      ∑ x ∈ A, (B ∩ G.neighborFinset x).card = ∑ u ∈ B, (A ∩ G.neighborFinset u).card := by
    have hL : ∀ x, (B ∩ G.neighborFinset x).card = ∑ u ∈ B, if G.Adj x u then 1 else 0 := by
      intro x
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [G.mem_neighborFinset]
    have hR : ∀ u, (A ∩ G.neighborFinset u).card = ∑ x ∈ A, if G.Adj u x then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp [G.mem_neighborFinset]
    simp_rw [hL, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  omega
