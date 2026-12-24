import OMAStatements.S_mo_25194

/-!
Source: https://mathoverflow.net/questions/25194
Credit: @Kay0k1

Rational Borel group cochains for a finite group acting on a discrete set. Every degree-one cocycle with function coefficients is a coboundary by averaging. Not a spectrum-level sheaf construction.
-/

open OMA.S_mo_25194

theorem OMA.solution : type_of% @OMA.S_mo_25194.main := by
  intro G X _ _ _ c hc
  refine ⟨fun x => (∑ g, c g x) / Fintype.card G, ?_⟩
  intro h x
  have e := Equiv.sum_comp (Equiv.mulRight h) (fun g => c g x)
  change (∑ g, c (g*h) x) = ∑ g, c g x at e
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  rw [← sub_div, eq_div_iff (by positivity : (Fintype.card G : ℚ) ≠ 0)]
  linarith
