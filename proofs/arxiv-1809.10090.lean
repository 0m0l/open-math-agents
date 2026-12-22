import OMAStatements.S_arxiv_1809_10090

open OMA.S_arxiv_1809_10090

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10090.main := by
  intro ι U W _ _ _ _ _ I B root weight d rootI horth hroot hweight
  refine ⟨fun i => hweight.1 i, ?_⟩
  intro i j
  change B ((weight i).1, 0) (rootI j, 0) = if i = j then d i else 0
  have hsplit : weight i = ((weight i).1, 0) + (0, (weight i).2) := by
    ext <;> simp
  have hpair := hweight.2 (i : ι) (j : ι)
  rw [hroot j, hsplit, map_add, LinearMap.add_apply, horth, add_zero] at hpair
  have heq : ((i : ι) = (j : ι)) ↔ i = j :=
    ⟨Subtype.ext, congrArg Subtype.val⟩
  simpa only [heq] using hpair
