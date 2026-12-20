import OMAStatements.S_mo_511317

open OMA.S_mo_511317

theorem OMA.solution : type_of% @OMA.S_mo_511317.main := by
  intro n Xn Xnm1 Cn Cnm1 _ _ _ _ D _hn
  obtain ⟨sec, hsec⟩ := D.splitEpi
  have hδ : D.filtDiff = (D.pm1.comp (altSumOfFaces D.face)).comp sec := by
    rw [← D.key, AddMonoidHom.comp_assoc, hsec, AddMonoidHom.comp_id]
  refine ⟨⟨sec, hsec, hδ⟩, fun δ' hδ' => ?_⟩
  rw [← D.key] at hδ'
  calc δ' = δ'.comp (D.p.comp sec) := by rw [hsec, AddMonoidHom.comp_id]
    _ = (δ'.comp D.p).comp sec := by rw [AddMonoidHom.comp_assoc]
    _ = (D.filtDiff.comp D.p).comp sec := by rw [hδ']
    _ = D.filtDiff := by
        rw [AddMonoidHom.comp_assoc, hsec, AddMonoidHom.comp_id]
