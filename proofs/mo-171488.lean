import OMAStatements.S_mo_171488

/-!
Source: https://mathoverflow.net/questions/171488
Credit: @Kay0k1

Topological gluing criterion for an embedded filling: two closed pieces covering a sphere have the sphere as their pushout along the intersection. Works for any ambient space. Smooth collar compatibility and finding the embedding are not proved.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_171488.main := by
  intro S Y _ _ A B ha hb hc f g hf hg he
  classical
  let h := A.piecewise f g
  have hA : Set.EqOn h f A := by intro x hx; simp [h,hx]
  have hB : Set.EqOn h g B := by
    intro x hx
    by_cases e : x ∈ A
    · exact (hA e).trans (he ⟨e,hx⟩)
    · simp [h,e]
  refine ⟨h, ⟨?_,hA,hB⟩, ?_⟩
  · rw [← continuousOn_univ, ← hc]
    exact (hf.congr hA).union_of_isClosed (hg.congr hB) ha hb
  · rintro k ⟨_,ka,kb⟩
    funext x
    have hx : x ∈ A ∪ B := hc.symm ▸ Set.mem_univ x
    rcases hx with e | e
    · exact (ka e).trans (hA e).symm
    · exact (kb e).trans (hB e).symm
