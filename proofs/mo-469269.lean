import OMAStatements.S_mo_469269
open MeasureTheory OMA.S_mo_469269

theorem OMA.solution : type_of% @OMA.S_mo_469269.main := fun d _ μ _ _ k _ ↦ iSup_le fun ψ ↦ lintegral_mono fun φ ↦ le_iSup (fun χ ↦ moment k χ φ) ψ
