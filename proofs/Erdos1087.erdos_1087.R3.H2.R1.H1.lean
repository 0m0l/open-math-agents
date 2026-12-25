import OMAReductions.R_Erdos1087_erdos_1087_R3_H2_R1

open scoped EuclideanGeometry Classical
open Finset

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R3_H2_R1.H1 := by
  intro P
  let T := ((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c)
  let D := ((P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d)
  let F : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun (a,b,c,d) => {a,b,c,d}
  refine le_trans (b := (((P ×ˢ T).image F) ∪ D.image F).card) (card_le_card ?_) ?_
  · intro S hS
    obtain ⟨hs,hr⟩ := mem_filter.mp hS
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    have shared (x y z : ℝ²) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
        (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (eq : dist x y = dist x z) :
        S ∈ (P ×ˢ T).image F ∪ D.image F := by
      have small : ({x,y,z} : Finset ℝ²).card < S.card := by
        rw [sz]
        simp [xy,xz,yz]
      obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card small
      refine mem_union_left _ (mem_image.mpr ⟨(w,x,y,z), mem_product.mpr
        ⟨sub hw, mem_filter.mpr ⟨mem_product.mpr ⟨sub hx, mem_product.mpr
          ⟨sub hy,sub hz⟩⟩, xy,xz,yz,eq⟩⟩, ?_⟩)
      apply eq_of_subset_of_card_le
      · exact insert_subset hw (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
      · simp [F,sz,hn,xy,xz,yz]
    let E := S.offDiag.image Sym2.mk.uncurry
    have lt : (distanceSet S).card < E.card := by
      unfold E
      rw [Sym2.card_image_offDiag]
      exact hr
    have rep (e : Sym2 ℝ²) (he : e ∈ E) : e.out ∈ S.offDiag := by
      obtain ⟨⟨x,y⟩,hxy,heq⟩ := mem_image.mp he
      have h : Sym2.mk x y = Sym2.mk e.out.1 e.out.2 := by
        rw [show Sym2.mk e.out.1 e.out.2 = e from e.out_eq]
        exact heq
      obtain ⟨hx,hy,hne⟩ : x ∈ S ∧ y ∈ S ∧ x ≠ y := mem_offDiag.mp hxy
      apply mem_offDiag.mpr
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hx,hy,hne⟩
      · exact ⟨hy,hx,hne.symm⟩
    obtain ⟨e,he,f,hf,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt
      (f := fun p : Sym2 ℝ² => dist p.out.1 p.out.2)
      (fun p hp => mem_image.mpr ⟨p.out,rep p hp,rfl⟩)
    obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp (rep e he)
    obtain ⟨hc,hd,cd⟩ := mem_offDiag.mp (rep f hf)
    have diff : ¬ (e.out.1 = f.out.1 ∧ e.out.2 = f.out.2 ∨
        e.out.1 = f.out.2 ∧ e.out.2 = f.out.1) := by
      intro h
      apply ne
      exact e.out_eq.symm.trans ((Sym2.eq_iff.mpr h).trans f.out_eq)
    generalize e.out.1 = a, e.out.2 = b, f.out.1 = c, f.out.2 = d at *
    by_cases ac : a = c
    · subst c
      exact shared a b d ha hb hd ab cd (by tauto) eq
    by_cases ad : a = d
    · subst d
      rw [dist_comm c a] at eq
      exact shared a b c ha hb hc ab cd.symm (by tauto) eq
    by_cases bc : b = c
    · subst c
      rw [dist_comm a b] at eq
      exact shared b a d hb ha hd ab.symm cd ad eq
    by_cases bd : b = d
    · subst d
      rw [dist_comm a b, dist_comm c b] at eq
      exact shared b a c hb ha hc ab.symm cd.symm ac eq
    refine mem_union_right _ (mem_image.mpr ⟨(a,b,c,d),mem_filter.mpr
      ⟨mem_product.mpr ⟨sub ha,mem_product.mpr ⟨sub hb,mem_product.mpr
        ⟨sub hc,sub hd⟩⟩⟩,ab,ac,ad,bc,bd,cd,eq⟩,?_⟩)
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
    · simp [F,sz,ab,ac,ad,bc,bd,cd]
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    exact card_image_le.trans (card_product P T).le
