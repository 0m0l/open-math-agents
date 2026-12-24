import OMAStatements.S_mo_331602

/-!
Source: https://mathoverflow.net/questions/331602
Credit: @Kay0k1

Open restriction on crystalline objects: intersecting the open support with a fixed open preserves arbitrary covering unions and binary pullbacks of opens. The PD thickening is unchanged. Only the open-cover part, not a general classification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331602.main := by
  intro X _ U hu ι V hv
  refine ⟨fun i => hu.inter (hv i), Set.inter_iUnion U V, ?_⟩
  intro i j
  ext x
  simp only [Set.mem_inter_iff]
  tauto
