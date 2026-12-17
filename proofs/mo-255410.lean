import OMAStatements.S_mo_255410

-- Problem: Minkowski's convex body theorem (MathOverflow 255410)
-- Upstream: formal-conjectures statements/mo-255410.lean (declaration OMA.S_mo_255410.main)
-- Credit: @yhay81
-- Mathlib's Blichfeldt–Minkowski argument (exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_
-- measure) with the fundamental domain of the ℤ-span of b, whose volume is |det b|.

theorem OMA.solution : type_of% @OMA.S_mo_255410.main := by
  classical
  intro n b s hconv hsymm hvol
  haveI hc : Countable (Submodule.span ℤ (Set.range b)) := inferInstance
  haveI : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := hc
  have fund := ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  have hF : MeasureTheory.volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ)
      < MeasureTheory.volume s := by
    rw [ZSpan.volume_fundamentalDomain, Module.finrank_fin_fun]
    exact hvol
  obtain ⟨x, hx0, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hF
  refine ⟨x, x.2, fun h => hx0 ?_, hxs⟩
  exact Subtype.ext h
