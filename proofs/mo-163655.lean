import OMAStatements.S_mo_163655

/-!
Source: https://mathoverflow.net/questions/163655
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the finite-dimensional algebraic core (Euler-Poincare principle) for a
three-term complex, not the infinite-dimensional basic de Rham complex. It
answers how the Euler number (E) can be computed without identifying the
cohomology with that of M: for a complex V0 -> V1 -> V2 of finite-dimensional
spaces (as for the invariant basic forms of the Hopf bundle in degrees 0, 1, 2
after reducing to a finite-dimensional invariant model), the alternating sum
of the dimensions of the cohomology groups equals the alternating sum of the
dimensions of the cochain spaces, whatever the differentials are.
-/

open OMA.S_mo_163655

theorem OMA.solution : type_of% @OMA.S_mo_163655.main := by
  intro K _ V0 V1 V2 _ _ _ _ _ _ _ _ _ d0 d1 h
  have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := LinearMap.range_le_ker_iff.2 h
  have h0 := d0.finrank_range_add_finrank_ker
  have h1 := d1.finrank_range_add_finrank_ker
  refine ⟨hle, Submodule.finrank_mono hle, ?_⟩
  omega
