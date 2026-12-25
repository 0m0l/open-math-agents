import OMAStatements.S_mo_511317

open OMA.S_mo_511317

theorem OMA.solution : type_of% @OMA.S_mo_511317.main := by
  intro n Xn Xnm1 Cn Cnm1 _ _ _ _ D _
  obtain ⟨sec, hsec⟩ := D.splitEpi
  have hpoint (x : Cn) : D.p (sec x) = x :=
    DFunLike.congr_fun hsec x
  constructor
  · refine ⟨sec, hsec, ?_⟩
    ext x
    exact (congrArg D.filtDiff (hpoint x).symm).trans
      (DFunLike.congr_fun D.key (sec x))
  · intro δ hδ
    ext x
    exact (congrArg δ (hpoint x).symm).trans
      ((DFunLike.congr_fun (hδ.trans D.key.symm) (sec x)).trans
        (congrArg D.filtDiff (hpoint x)))
