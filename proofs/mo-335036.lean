import OMAStatements.S_mo_335036

open OMA.S_mo_335036

theorem OMA.solution : type_of% @OMA.S_mo_335036.main := by
  intro G _
  have hclosed : IsClosed (charSet G) := by
    have heq :
        charSet G =
          {f : G → Circle | f 0 = 1} ∩
            ⋂ x : G, ⋂ y : G, {f : G → Circle | f (x + y) = f x * f y} := by
      ext f
      simp [charSet]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_apply (0 : G)) continuous_const
    · refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      exact isClosed_eq (continuous_apply (x + y))
        ((continuous_apply x).mul (continuous_apply y))
  have hcomp : IsCompact (charSet G) := hclosed.isCompact
  exact ⟨hclosed, hcomp, isCompact_iff_compactSpace.1 hcomp, inferInstance⟩
