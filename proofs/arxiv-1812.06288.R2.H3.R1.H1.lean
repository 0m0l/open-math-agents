import OMAReductions.R_arxiv_1812_06288_R2_H3_R1

-- Step arxiv-1812.06288.R2.H3.R1.H1: hypothesis H1 of reduction arxiv-1812.06288.R2_H3_R1
-- Credit: @Stewasev
-- H1 := ∀ (V : Type) [Fintype V] (C : Set (Set V)) (f : V → V → Set V) (G : Set V),
--     C.ncard + 1 = Fintype.card V → 5 ≤ G.ncard →
--     (∀ x y, f x y = f y x) → (∀ x y, x ≠ y → f x y ∈ C) →
--     (∀ p ∈ G, ∀ L ∈ C, ∃ x y, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = f x y) →
--     ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ f a b = f c d

theorem OMA.solution : OMA.R_arxiv_1812_06288_R2_H3_R1.H1 := by
  intro V _ C f G hC hG hf_symm hf_mem havoid
  classical
  by_contra hno
  push_neg at hno
  -- Helper: two edges of the same color must share a vertex
  have hshare : ∀ {a b c d : V}, a ≠ b → c ≠ d → f a b = f c d →
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a b c d hab hcd heq
    by_contra h
    push_neg at h
    exact hno a b c d hab hcd h.1 h.2.1 h.2.2.1 h.2.2.2 heq
  -- Convert C and G to Finsets
  let C_fin : Finset (Set V) := C.toFinset
  let G_fin : Finset V := G.toFinset
  have hC_card : C_fin.card + 1 = Fintype.card V := by
    rw [← Set.ncard_eq_toFinset_card' C]
    exact hC
  have hG_card : 5 ≤ G_fin.card := by
    rw [← Set.ncard_eq_toFinset_card' G]
    exact hG
  -- Pick a point p0 ∈ G
  have hG_ne : G_fin.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p0, hp0_fin⟩ := hG_ne
  have hp0 : p0 ∈ G := Set.mem_toFinset.mp hp0_fin
  -- Define star colors
  let IsStar : Set V → Prop := fun L => ∃ v : V, ∀ x y : V, x ≠ y → f x y = L → x = v ∨ y = v
  -- Lemma 1: any star center of L ∈ C is not in G
  have hstar_not_G : ∀ L ∈ C, ∀ v : V, (∀ x y : V, x ≠ y → f x y = L → x = v ∨ y = v) → v ∉ G := by
    intro L hL v hv hvG
    obtain ⟨x, y, hxy, hxv, hyv, hLxy⟩ := havoid v hvG L hL
    rcases hv x y hxy hLxy.symm with rfl | rfl
    · exact hxv rfl
    · exact hyv rfl
  -- Lemma 2: any non-star color L ∈ C is a full triangle T (card 3)
  have htri_exists : ∀ L ∈ C, ¬ IsStar L →
      ∃ T : Finset V, T.card = 3 ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x y = L) ∧
        (∀ x y : V, x ≠ y → f x y = L → x ∈ T ∧ y ∈ T) := by
    intro L hL hns
    obtain ⟨a, b, hab, _, _, hLab⟩ := havoid p0 hp0 L hL
    have hfab : f a b = L := hLab.symm
    have hna : ¬ (∀ x y : V, x ≠ y → f x y = L → x = a ∨ y = a) := fun h => hns ⟨a, h⟩
    push_neg at hna
    obtain ⟨x1, y1, hx1y1, hf1, hx1a, hy1a⟩ := hna
    have hsh1 := hshare hab hx1y1 (hfab.trans hf1.symm)
    have ⟨c, hca, hcb, hfbc⟩ : ∃ c : V, c ≠ a ∧ c ≠ b ∧ f b c = L := by
      rcases hsh1 with rfl | rfl | rfl | rfl
      · exact (hx1a rfl).elim
      · exact (hy1a rfl).elim
      · exact ⟨y1, hy1a, hx1y1.symm, hf1⟩
      · exact ⟨x1, hx1a, hx1y1, by rw [hf_symm]; exact hf1⟩
    have hnb : ¬ (∀ x y : V, x ≠ y → f x y = L → x = b ∨ y = b) := fun h => hns ⟨b, h⟩
    push_neg at hnb
    obtain ⟨x2, y2, hx2y2, hf2, hx2b, hy2b⟩ := hnb
    have hsh2a := hshare hab hx2y2 (hfab.trans hf2.symm)
    have hsh2c := hshare hcb.symm hx2y2 (hfbc.trans hf2.symm)
    have hfac : f a c = L := by
      rcases hsh2a with rfl | rfl | rfl | rfl
      · rcases hsh2c with rfl | rfl | rfl | rfl
        · exact (hx2b rfl).elim
        · exact (hy2b rfl).elim
        · exact (hca rfl).elim
        · exact hf2
      · rcases hsh2c with rfl | rfl | rfl | rfl
        · exact (hx2b rfl).elim
        · exact (hy2b rfl).elim
        · rw [hf_symm]; exact hf2
        · exact (hca rfl).elim
      · exact (hx2b rfl).elim
      · exact (hy2b rfl).elim
    refine ⟨{a, b, c}, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcb.symm]
      · simp [hab, hca.symm]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hfab
      · exact hfac
      · rw [hf_symm]; exact hfab
      · exact (hxy rfl).elim
      · exact hfbc
      · rw [hf_symm]; exact hfac
      · rw [hf_symm]; exact hfbc
      · exact (hxy rfl).elim
    · intro x y hxy hfxy
      have h1 := hshare hab hxy (hfab.trans hfxy.symm)
      have h2 := hshare hcb.symm hxy (hfbc.trans hfxy.symm)
      have h3 := hshare hca.symm hxy (hfac.trans hfxy.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · by_contra hx
        push_neg at hx
        rcases h1 with rfl | rfl | rfl | rfl
        · exact hx.1 rfl
        · rcases h2 with rfl | rfl | rfl | rfl
          · exact hx.2.1 rfl
          · exact hab rfl
          · exact hx.2.2 rfl
          · exact hca rfl
        · exact hx.2.1 rfl
        · rcases h3 with rfl | rfl | rfl | rfl
          · exact hx.1 rfl
          · exact hab rfl
          · exact hx.2.2 rfl
          · exact hcb rfl
      · by_contra hy
        push_neg at hy
        rcases h1 with rfl | rfl | rfl | rfl
        · rcases h2 with rfl | rfl | rfl | rfl
          · exact hab rfl
          · exact hy.2.1 rfl
          · exact hca rfl
          · exact hy.2.2 rfl
        · exact hy.1 rfl
        · rcases h3 with rfl | rfl | rfl | rfl
          · exact hab rfl
          · exact hy.1 rfl
          · exact hcb rfl
          · exact hy.2.2 rfl
        · exact hy.2.1 rfl
  -- Partition C_fin into star colors and triangle colors
  let C_star := C_fin.filter IsStar
  let C_tri := C_fin.filter (fun L => ¬ IsStar L)
  have hpart : C_star.card + C_tri.card = C_fin.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext L
      simp only [C_star, C_tri, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro L h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Pick a center for each star color
  let center : Set V → V := fun L =>
    if h : IsStar L then Classical.choose h else p0
  have hcenter_spec : ∀ L ∈ C_star, ∀ x y : V, x ≠ y → f x y = L → x = center L ∨ y = center L := by
    intro L hL
    have hs : IsStar L := (Finset.mem_filter.mp hL).2
    simpa [center, hs] using Classical.choose_spec hs
  let S : Finset V := C_star.image center
  have hS_le : S.card ≤ C_star.card := Finset.card_image_le
  have hS_disj_G : Disjoint S G_fin := by
    rw [Finset.disjoint_left]
    intro v hvS hvG
    obtain ⟨L, hLstar, rfl⟩ := Finset.mem_image.mp hvS
    have hLC : L ∈ C := Set.mem_toFinset.mp (Finset.mem_filter.mp hLstar).1
    exact hstar_not_G L hLC (center L) (hcenter_spec L hLstar) (Set.mem_toFinset.mp hvG)
  let U : Finset V := Finset.univ \ S
  have hG_sub_U : G_fin ⊆ U := by
    intro v hvG
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ v, Finset.disjoint_right.mp hS_disj_G hvG⟩
  have hU_ge5 : 5 ≤ U.card := le_trans hG_card (Finset.card_le_card hG_sub_U)
  have hU_card : U.card + S.card = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [U] using h1
  have htri_le : C_tri.card + 1 ≤ U.card := by omega
  -- Every ordered pair (x, y) in U.offDiag has f x y ∈ C_tri
  have hoff_tri : ∀ p ∈ U.offDiag, f p.1 p.2 ∈ C_tri := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
    have hmem : f p.1 p.2 ∈ C_fin := Set.mem_toFinset.mpr (hf_mem p.1 p.2 hne)
    rw [Finset.mem_filter]
    refine ⟨hmem, fun hs => ?_⟩
    have hLstar : f p.1 p.2 ∈ C_star := Finset.mem_filter.mpr ⟨hmem, hs⟩
    have hcS : center (f p.1 p.2) ∈ S := Finset.mem_image_of_mem center hLstar
    rcases hcenter_spec (f p.1 p.2) hLstar p.1 p.2 hne rfl with h1 | h2
    · exact (Finset.mem_sdiff.mp hp1).2 (h1 ▸ hcS)
    · exact (Finset.mem_sdiff.mp hp2).2 (h2 ▸ hcS)
  -- Pick the triangle T L for each L ∈ C_tri
  let T : Set V → Finset V := fun L =>
    if h : L ∈ C ∧ ¬ IsStar L then Classical.choose (htri_exists L h.1 h.2) else ∅
  have hT_spec : ∀ L ∈ C_tri,
      (T L).card = 3 ∧
      (∀ x ∈ T L, ∀ y ∈ T L, x ≠ y → f x y = L) ∧
      (∀ x y : V, x ≠ y → f x y = L → x ∈ T L ∧ y ∈ T L) := by
    intro L hL
    have h1 : L ∈ C := Set.mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have h2 : ¬ IsStar L := (Finset.mem_filter.mp hL).2
    simpa [T, h1, h2] using Classical.choose_spec (htri_exists L h1 h2)
  -- Fiber decomposition of U.offDiag over C_tri
  let fiber : Set V → Finset (V × V) := fun L => U.offDiag.filter (fun p => f p.1 p.2 = L)
  have hU_off_card : U.offDiag.card = ∑ L ∈ C_tri, (fiber L).card := by
    have hbi : U.offDiag = C_tri.biUnion fiber := by
      ext p
      simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      constructor
      · intro hp
        exact ⟨f p.1 p.2, hoff_tri p hp, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    rw [hbi, Finset.card_biUnion]
    intro L1 _ L2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  -- Bound each fiber size: ≤ 6 if T L ⊆ U, else ≤ 2
  have hfiber_sub : ∀ L ∈ C_tri, fiber L ⊆ (T L ∩ U).offDiag := by
    intro L hL p hp
    rcases Finset.mem_filter.mp hp with ⟨hpU, hfp⟩
    rcases Finset.mem_offDiag.mp hpU with ⟨hp1, hp2, hne⟩
    have hmemT := (hT_spec L hL).2.2 p.1 p.2 hne hfp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_inter.mpr ⟨hmemT.1, hp1⟩,
      Finset.mem_inter.mpr ⟨hmemT.2, hp2⟩, hne⟩
  have hfiber_le : ∀ L ∈ C_tri, (fiber L).card ≤ if T L ⊆ U then 6 else 2 := by
    intro L hL
    have hle := Finset.card_le_card (hfiber_sub L hL)
    rw [Finset.offDiag_card] at hle
    have hT3 : (T L).card = 3 := (hT_spec L hL).1
    have hinter_le : (T L ∩ U).card ≤ 3 := by
      calc (T L ∩ U).card ≤ (T L).card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := hT3
    by_cases hsub : T L ⊆ U
    · simp only [hsub, ↓reduceIte]
      have h3 : (T L ∩ U).card = 3 := by rw [Finset.inter_eq_left.mpr hsub, hT3]
      rw [h3] at hle
      omega
    · simp only [hsub, ↓reduceIte]
      have hlt : (T L ∩ U).card < 3 := by
        by_contra hge
        have heq : (T L ∩ U).card = (T L).card := by omega
        have heqset : T L ∩ U = T L := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact hsub (heqset ▸ Finset.inter_subset_right)
      have hle2 : (T L ∩ U).card ≤ 2 := by omega
      have hle_off : (T L ∩ U).card * (T L ∩ U).card - (T L ∩ U).card ≤ 2 := by
        interval_cases (T L ∩ U).card <;> decide
      omega
  -- Split C_tri into full triangles inside U (C_in) and others
  let C_in := C_tri.filter (fun L => T L ⊆ U)
  have hsum_bound : U.card * U.card ≤ 2 * C_tri.card + 4 * C_in.card + U.card := by
    have h1 : U.card * U.card - U.card = U.offDiag.card := (Finset.offDiag_card U).symm
    have h2 : ∑ L ∈ C_tri, (fiber L).card ≤ ∑ L ∈ C_tri, (if T L ⊆ U then 6 else 2) :=
      Finset.sum_le_sum hfiber_le
    have h3 : ∑ L ∈ C_tri, (if T L ⊆ U then 6 else 2) = 2 * C_tri.card + 4 * C_in.card := by
      have hsplit : ∀ L : Set V, (if T L ⊆ U then (6 : ℕ) else 2) = 2 + (if T L ⊆ U then 4 else 0) := by
        intro L; split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      ring
    have hge : U.card ≤ U.card * U.card := Nat.le_mul_self U.card
    omega
  -- Hence U.card ≤ 6
  have hCin_le : C_in.card ≤ C_tri.card := Finset.card_filter_le _ _
  have hU_le6 : U.card ≤ 6 := by nlinarith
  -- Case split: U.card = 5 or U.card = 6
  have hU56 : U.card = 5 ∨ U.card = 6 := by omega
  rcases hU56 with hU5 | hU6
  · -- Case U.card = 5: C_in.card ≥ 3, impossible in 5 vertices
    have hCin_ge3 : 3 ≤ C_in.card := by rw [hU5] at hsum_bound; omega
    obtain ⟨L1, hL1, L2, hL2, L3, hL3, h12, h13, h23⟩ :
        ∃ L1 ∈ C_in, ∃ L2 ∈ C_in, ∃ L3 ∈ C_in, L1 ≠ L2 ∧ L1 ≠ L3 ∧ L2 ≠ L3 := by
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hCin_ge3
      rw [Finset.card_eq_three] at hs_card
      obtain ⟨L1, L2, L3, h12, h13, h23, rfl⟩ := hs_card
      exact ⟨L1, hs_sub (by simp), L2, hs_sub (by simp), L3, hs_sub (by simp), h12, h13, h23⟩
    have hinter1 : ∀ A ∈ C_in, ∀ B ∈ C_in, A ≠ B → (T A ∩ T B).card ≤ 1 := by
      intro A hA B hB hAB
      by_contra hgt
      have hge2 : 2 ≤ (T A ∩ T B).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (T A ∩ T B).card)
      have hAtri := (Finset.mem_filter.mp hA).1
      have hBtri := (Finset.mem_filter.mp hB).1
      have hxA := (Finset.mem_inter.mp hx).1
      have hxB := (Finset.mem_inter.mp hx).2
      have hyA := (Finset.mem_inter.mp hy).1
      have hyB := (Finset.mem_inter.mp hy).2
      have h1 := (hT_spec A hAtri).2.1 x hxA y hyA hxy
      have h2 := (hT_spec B hBtri).2.1 x hxB y hyB hxy
      exact hAB (h1.symm.trans h2)
    have hT1_card : (T L1).card = 3 := (hT_spec L1 (Finset.mem_filter.mp hL1).1).1
    have hT2_card : (T L2).card = 3 := (hT_spec L2 (Finset.mem_filter.mp hL2).1).1
    have hT3_card : (T L3).card = 3 := (hT_spec L3 (Finset.mem_filter.mp hL3).1).1
    have h12_int : (T L1 ∩ T L2).card ≤ 1 := hinter1 L1 hL1 L2 hL2 h12
    have h13_int : (T L3 ∩ T L1).card ≤ 1 := hinter1 L3 hL3 L1 hL1 h13.symm
    have h23_int : (T L3 ∩ T L2).card ≤ 1 := hinter1 L3 hL3 L2 hL2 h23.symm
    have hunion_sub : T L1 ∪ T L2 ⊆ U :=
      Finset.union_subset (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hL2).2
    have hunion_card : 5 ≤ (T L1 ∪ T L2).card := by
      have h := Finset.card_union_add_card_inter (T L1) (T L2)
      omega
    have hunion_eq : T L1 ∪ T L2 = U :=
      Finset.eq_of_subset_of_card_le hunion_sub (by omega)
    have hT3_sub : T L3 ⊆ T L1 ∪ T L2 := hunion_eq ▸ (Finset.mem_filter.mp hL3).2
    have hT3_eq : T L3 = (T L3 ∩ T L1) ∪ (T L3 ∩ T L2) := by
      rw [← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.mpr hT3_sub).symm
    have hT3_le2 : (T L3).card ≤ 2 := by
      rw [hT3_eq]
      calc ((T L3 ∩ T L1) ∪ (T L3 ∩ T L2)).card
          ≤ (T L3 ∩ T L1).card + (T L3 ∩ T L2).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by omega
        _ = 2 := by norm_num
    omega
  · -- Case U.card = 6: C_in = C_tri (all 5 triangles inside U), parity contradiction on degree 5
    have hCin_eq : C_in.card = C_tri.card := by rw [hU6] at hsum_bound; omega
    have hCin_set : C_in = C_tri := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    obtain ⟨v, hvU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have herase_card : (U.erase v).card = 5 := by
      rw [Finset.card_erase_of_mem hvU, hU6]
    -- Partition U.erase v by color f v w ∈ C_in
    let nfiber : Set V → Finset V := fun L => (U.erase v).filter (fun w => f v w = L)
    have hpart_v : (U.erase v).card = ∑ L ∈ C_in, (nfiber L).card := by
      have hbi : U.erase v = C_in.biUnion nfiber := by
        ext w
        simp only [Finset.mem_biUnion, nfiber, Finset.mem_filter]
        constructor
        · intro hw
          have hwU : w ∈ U := Finset.mem_of_mem_erase hw
          have hvw : v ≠ w := (Finset.ne_of_mem_erase hw).symm
          have hmem_tri : f v w ∈ C_tri := hoff_tri (v, w) (Finset.mem_offDiag.mpr ⟨hvU, hwU, hvw⟩)
          exact ⟨f v w, hCin_set ▸ hmem_tri, hw, rfl⟩
        · rintro ⟨_, _, hw, _⟩
          exact hw
      rw [hbi, Finset.card_biUnion]
      intro L1 _ L2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
    have hnfiber_even : ∀ L ∈ C_in, (nfiber L).card = if v ∈ T L then 2 else 0 := by
      intro L hL
      have hLtri : L ∈ C_tri := (Finset.mem_filter.mp hL).1
      have hTsub : T L ⊆ U := (Finset.mem_filter.mp hL).2
      by_cases hvT : v ∈ T L
      · simp only [hvT, ↓reduceIte]
        have heq : nfiber L = (T L).erase v := by
          ext w
          simp only [nfiber, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hwv, _⟩, hfw⟩
            exact ⟨hwv, ((hT_spec L hLtri).2.2 v w hwv.symm hfw).2⟩
          · rintro ⟨hwv, hwT⟩
            exact ⟨⟨hwv, hTsub hwT⟩, (hT_spec L hLtri).2.1 v hvT w hwT hwv.symm⟩
        rw [heq, Finset.card_erase_of_mem hvT, (hT_spec L hLtri).1]
      · simp only [hvT, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwer, hfw⟩
        have hwv : w ≠ v := Finset.ne_of_mem_erase hwer
        exact hvT ((hT_spec L hLtri).2.2 v w hwv.symm hfw).1
    have heven : 2 ∣ (U.erase v).card := by
      rw [hpart_v]
      apply Finset.dvd_sum
      intro L hL
      rw [hnfiber_even L hL]
      split_ifs <;> decide
    omega
