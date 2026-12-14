import OMAStatements.S_mse_2359790

-- The seven units from the existing counterexample cover every residue modulo 7.
-- Check invertibility uniformly by quantifying over inverses in the finite ring.
private def tuple : Finset ℤ := {1, 7, 11, 13, 17, 19, 23}

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2359790.main) := by
  intro h
  have units : ∀ a ∈ tuple, ∃ b : ZMod 30, ((a + 0 : ℤ) : ZMod 30) * b = 1 := by decide
  have admissible := (h tuple 30 ⟨5, by decide⟩ (by decide)).mp
    ⟨0, fun a ha => isUnit_iff_exists_inv.mpr (units a ha)⟩
  have missing := admissible 7 (by decide)
  revert missing
  decide
-- Shortened from Cameron-Lyons, https://lefttosolve.com/r/10721. See also #29806 and #25477.
