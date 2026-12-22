import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2
/-! Count the lines determined by pairs of points with a common witness anchor. -/

open EuclideanGeometry Set Nat Finset
open scoped Classical
private lemma line_card (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (coe_subset.mpr (hs.trans (filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2.H1 := by
  classical
  intro T A Q W F cap sub outside gen rich
  let sec (a b : ℝ²) := Q.filter (fun p => p ∈ line[ℝ,a,b] ∧ a ≠ b)
  let pts (a : ℝ²) := A.biUnion (sec a)
  have size a (ha : a ∈ A) b (hb : b ∈ A) : (sec a b).card ≤ 2 := by
    by_cases ne : a = b
    · simp [sec, ne]
    let U := T.filter (fun p => p ∈ line[ℝ,a,b])
    have incl : insert a (insert b (sec a b)) ⊆ U := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact mem_filter.mpr ⟨sub ha, left_mem_affineSpan_pair ..⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact mem_filter.mpr ⟨sub hb, right_mem_affineSpan_pair ..⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp (outside (mem_filter.mp hp).1)).1,
        (mem_filter.mp hp).2.1⟩
    have absent x (hx : x ∈ A) : x ∉ sec a b := fun h =>
      (mem_sdiff.mp (outside (mem_filter.mp h).1)).2 hx
    have bound := (Finset.card_le_card incl).trans (line_card T cap a b)
    rw [card_insert_of_notMem (by simpa [ne] using absent a ha),
      card_insert_of_notMem (absent b hb)] at bound
    omega
  have degree a (ha : a ∈ A) : (pts a).card ≤ A.card * 2 := calc
    _ ≤ ∑ b ∈ A, (sec a b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ A, 2 := sum_le_sum (size a ha)
    _ = _ := by simp
  have witness p (hp : p ∈ Q) x (hx : x ∈ W p) : x ∈ A ∧ p ∈ pts x := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,_,hpab,hpcd,hw⟩ := gen p hp
    rw [hw] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha, mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hp,hpab,hab⟩⟩⟩
    · rw [pair_comm] at hpab
      exact ⟨hb, mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hp,hpab,hab.symm⟩⟩⟩
    · exact ⟨hc, mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hp,hpcd,hcd⟩⟩⟩
    · rw [pair_comm] at hpcd
      exact ⟨hd, mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hp,hpcd,hcd.symm⟩⟩⟩
  let lines (a : ℝ²) := ((pts a) ×ˢ (pts a)).image (fun z => line[ℝ,z.1,z.2])
  apply le_trans (Finset.card_le_card (t := A.biUnion lines) ?_)
  · calc
      _ ≤ ∑ a ∈ A, (lines a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ A, (A.card * 2) * (A.card * 2) := by
        apply sum_le_sum
        intro a ha
        apply card_image_le.trans
        rw [card_product]
        exact Nat.mul_le_mul (degree a ha) (degree a ha)
      _ ≤ _ := by simp; nlinarith [zero_le (A.card ^ 3)]
  · intro L h
    simp only [mem_filter] at h
    obtain ⟨hF,p,hp,q,hq,hne,inter⟩ := h
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp inter
    obtain ⟨hl,hsub⟩ := rich L hF
    obtain ⟨ha,px⟩ := witness p (hsub (mem_filter.mpr hp)) x hx
    have qx := (witness q (hsub (mem_filter.mpr hq)) x hy).2
    refine mem_biUnion.mpr ⟨x,ha,mem_image.mpr ⟨(p,q),mem_product.mpr ⟨px,qx⟩,?_⟩⟩
    obtain ⟨⟨a,_,b,_,_,rfl⟩,_⟩ := hl
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp.2
      hq.2 hne
