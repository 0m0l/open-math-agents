import OMAStatements.S_mo_172331


open OMA.S_mo_172331

theorem OMA.solution : type_of% @OMA.S_mo_172331.main := by
  intro D M A R xs
  unfold diamond
  change ¬ Sat M A (Formula.box (Formula.neg (Formula.atom R xs)))
  intro h
  let Mtrue : LModel D := { rel := fun _ _ => True }
  have hMtrue : Sat Mtrue A (Formula.atom R xs) := by
    simp [Sat, Mtrue]
  have hbox : Sat Mtrue A (Formula.neg (Formula.atom R xs)) := h Mtrue
  have hnot : ¬ Sat Mtrue A (Formula.atom R xs) := by
    simpa [Sat] using hbox
  exact hnot hMtrue
