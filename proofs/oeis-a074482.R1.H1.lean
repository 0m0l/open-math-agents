import OMAReductions.R_oeis_a074482_R1

open OMA.S_oeis_a074482

-- A quotient–remainder equality at index j+1 certifies a constant tail.
private def index (n : ℕ) := [396,395,394,3,10,9,24,23,28,13,4,25,24,9,6,15].getD n 0

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  have hits : ∀ i : Fin 16, let j := index i.val
      j < 400 ∧ b i.val (j+1) % (j+1+i.val) = b i.val (j+1) / (j+1+i.val) := by
    decide +kernel
  exact ⟨index n, hits ⟨n,by omega⟩⟩
