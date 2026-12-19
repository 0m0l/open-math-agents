import OMAStatements.S_oeis_a270008
open OMA.S_oeis_a270008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270008.main) := by
  rintro ⟨g, -, -, r, -⟩
  have f (n) := g (n + 1) (by omega)
  have h0 : a 0 = 1 := by decide +kernel
  have := f 0
  have := f 1
  have := f 2
  have := f 3
  have := f 4
  have := f 5
  have := f 6
  have := r 7 (by omega)
  norm_num at *
  qify at *
  linarith
