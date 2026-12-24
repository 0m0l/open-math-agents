import OMAReductions.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1

/-! Finite supremum–infimum representation from pairwise separating polynomials. -/

open OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1

/-- At a point in the piece indexed by i, row i bounds f from below and column i
bounds the infimum of every row from above. -/
theorem OMA.solution : OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H2 := by
  intro f ι P g q _ _ hcover _ hmajor hminor hp x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (by rw [hcover]; trivial : x ∈ ⋃ i, P i)
  have : Nonempty ι := ⟨i⟩
  have hpiece := hp i x hi
  exact le_antisymm
    ((le_ciInf fun j => hpiece.le.trans (hmajor i j x hi)).trans (le_ciSup (Finite.bddAbove_range fun l => ⨅ j, MvPolynomial.eval x (q l j)) i))
    (ciSup_le fun j => (ciInf_le (Finite.bddBelow_range _) i).trans ((hminor j i x hi).trans hpiece.ge))
