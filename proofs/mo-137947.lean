import OMAStatements.S_mo_137947

/-!
Source: https://mathoverflow.net/questions/137947
Credit: @Kay0k1

Split BRST extension case: adjoining a contractible pair to any additive complex preserves cohomology. Every extended cycle admits a base representative, and two base representatives differ by an extended boundary exactly when they differ by a base boundary. No OPE computation or general W-algebra splitting asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_137947.main := by
  intro A B i j d hd D
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp [D, hd]
  · rintro ⟨x,b,c⟩ h
    have hx : d x = 0 := congrArg Prod.fst h
    have hc : c = 0 := congrArg (fun z : A × B × B => z.2.1) h
    subst c
    exact ⟨x,hx,(0,0,b),by simp [D]⟩
  · intro x y
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w.1, congrArg Prod.fst hw⟩
    · rintro ⟨a,ha⟩
      exact ⟨(a,0,0),by simp [D,ha]⟩
