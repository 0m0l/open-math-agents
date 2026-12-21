import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2

open Finset SimpleGraph
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2.H2 := by
  classical
  intro V _ _ G tri T A ia dis three
  let U := univ.filter (fun x : V => x ∉ T ∧ x ∉ A ∧ ∀ a ∈ A, ¬G.Adj x a)
  obtain ⟨B,sub,card⟩ := Finset.exists_subset_card_eq (show 3 ≤ U.card from three)
  obtain ⟨x,hx,y,hy,ne,nonedge⟩ : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬G.Adj x y := by
    by_contra! no
    exact tri B ⟨fun _ hx _ hy ne => no _ hx _ hy ne,card⟩
  have xx := (mem_filter.mp (sub hx)).2
  have yy := (mem_filter.mp (sub hy)).2
  have hA : Gᶜ.IsNClique A.card A := ⟨ia,rfl⟩
  have first := hA.insert (a := x) (fun a ha => ⟨fun e => xx.2.1 (e.symm ▸ ha),xx.2.2 a ha⟩)
  have second := first.insert (a := y) (by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨ne.symm,fun he => nonedge he.symm⟩
    · exact ⟨fun e => yy.2.1 (e.symm ▸ ha),yy.2.2 a ha⟩)
  refine ⟨insert y (insert x A),second,?_⟩
  exact Finset.disjoint_left.mpr (by
    intro a ha hT
    rcases mem_insert.mp ha with rfl|ha
    · exact yy.1 hT
    rcases mem_insert.mp ha with rfl|ha
    · exact xx.1 hT
    exact Finset.disjoint_left.mp dis ha hT)

