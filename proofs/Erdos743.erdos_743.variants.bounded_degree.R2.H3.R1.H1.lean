import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R1

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R1.H1 := by
  classical
  intro k n F B U e independent coreInj coreAdj
  let C (v : U) := univ.filter fun z => (∀ a ∉ U, z ≠ e a) ∧ ∀ a, F.Adj v a → B.Adj z (e a)
  change (∀ J : Finset U, J.card ≤ (J.biUnion C).card) ↔ _
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨h, hinj, allowed⟩
    have choices (v : U) := (mem_filter.mp (allowed v)).2
    let f (x : Fin k) := if hx : x ∈ U then h ⟨x,hx⟩ else e x
    have old (x) (hx : x ∉ U) : f x = e x := dif_neg hx
    have new (x) (hx : x ∈ U) : f x = h ⟨x,hx⟩ := dif_pos hx
    have inj : Function.Injective f := by
      intro x y eq
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
      · rw [new x hx,new y hy] at eq
        exact congrArg Subtype.val (hinj eq)
      · rw [new x hx,old y hy] at eq
        exact ((choices ⟨x,hx⟩).1 y hy eq).elim
      · rw [old x hx,new y hy] at eq
        exact ((choices ⟨y,hy⟩).1 x hx eq.symm).elim
      · rw [old x hx,old y hy] at eq
        exact coreInj hx hy eq
    refine ⟨f,inj,old,?_⟩
    intro u v edge
    obtain ⟨_,x,y,hxy,rfl,rfl⟩ := edge
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · exact (independent x hx y hy hxy).elim
    · rw [new x hx,old y hy]; exact (choices ⟨x,hx⟩).2 y hxy
    · rw [old x hx,new y hy]; exact ((choices ⟨y,hy⟩).2 x hxy.symm).symm
    · rw [old x hx,old y hy]; exact coreAdj x hx y hy hxy
  · rintro ⟨f,inj,old,emb⟩
    refine ⟨fun x => f x,inj.comp Subtype.val_injective,fun v => mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
    · intro a ha eq
      exact ha (inj (eq.trans (old a ha).symm) ▸ v.property)
    · intro a hva
      have ha : a ∉ U := fun ha => independent v v.property a ha hva
      rw [← old a ha]
      exact emb (F.map_adj_apply' hva (inj.ne hva.ne))
