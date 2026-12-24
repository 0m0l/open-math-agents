import OMAStatements.S_mo_346310

/-!
Source: https://mathoverflow.net/questions/346310
Credit: @Kay0k1

Conditional genus-two filling bound for a sequence with a signature-defect obstruction. If defects grow at least as n and every filling bounds their absolute value by twice its second Betti number plus two, the minimum diverges. Neither the topological estimate nor existence of such manifolds is asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346310.main := by
  intro F b I ρ att grow bound
  have est (n : ℕ) : n ≤ 2 * I n + 2 := by
    obtain ⟨x,hx⟩ := att n
    have e := (grow n).trans (bound n x)
    rw [hx] at e
    exact_mod_cast e
  refine ⟨est, Filter.tendsto_atTop.2 ?_⟩
  intro m
  filter_upwards [Filter.eventually_ge_atTop (2*m+2)] with n hn
  have := est n
  omega
