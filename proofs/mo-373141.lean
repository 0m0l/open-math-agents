import OMAStatements.S_mo_373141

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_373141.main := by
  intro Γ _ _ X _ _ _ μ _ s t hs ht f _ hinv
  exact hs.setLIntegral_eq ht f fun g x => hinv g x
