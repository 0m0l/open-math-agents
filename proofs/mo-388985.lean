import OMAStatements.S_mo_388985

open OMA.S_mo_388985

theorem OMA.solution : type_of% @OMA.S_mo_388985.main := by
  intro W hW hs hstar A V hA hV F Je Jm hdual hmax
  obtain ⟨hFA, hFV⟩ := hdual
  obtain ⟨hJm, hJe⟩ := hmax
  have closed (U : KForm 1) (hU : ContDiffOn ℝ 2 U W) (p : Pt) (hp : p ∈ W) :
      extDerivWithin (extDerivWithin U W) W p = 0 :=
    extDerivWithin_extDerivWithin_apply (hU p hp) (by simp)
      hW.uniqueDiffOn (subset_closure (by rwa [hW.interior_eq])) hp
  have hdualField : Set.EqOn (fun p => hs p (F p))
      (fun p => (-1 : ℝ) • extDerivWithin V W p) W := by
    intro p hp
    change hs p (F p) = (-1 : ℝ) • extDerivWithin V W p
    rw [hFV p hp, hstar p hp, neg_one_smul]
  constructor
  · intro p hp
    rw [← hJe p hp, extDerivWithin_congr' hdualField hp,
      extDerivWithin_fun_smul _ _ (hW.uniqueDiffWithinAt hp), closed V hV p hp, smul_zero]
  · intro p hp
    rw [← hJm p hp, extDerivWithin_congr' hFA hp, closed A hA p hp]
