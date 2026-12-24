import OMAStatements.S_mo_116997

/-!
Source: https://mathoverflow.net/questions/116997
Credit: @Kay0k1

Conditional genus at least two curve case: given the Mumford degree formula and positive Hodge degree, all positive powers have positive degree iff the boundary degree is at most twelve times the Hodge degree. The formula and geometric hypotheses are not derived.
-/

theorem OMA.solution : type_of% @OMA.S_mo_116997.main := by
  intro L D hL d formula
  constructor
  · intro h
    by_contra! bad
    obtain ⟨n, hn⟩ := exists_nat_gt (2*L/(D-12*L))
    have a := (div_lt_iff₀ (by linarith : 0 < D-12*L)).mp hn
    have b := h n
    rw [formula] at b
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr bad.le)]
  · intro h n
    rw [formula]
    have : 0 ≤ 12*L-D := sub_nonneg.mpr h
    positivity
