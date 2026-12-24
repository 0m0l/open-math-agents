import OMAStatements.S_mo_414031

/-!
Source: https://mathoverflow.net/questions/414031
Credit: @Kay0k1

Metric-free numerical calculation for projective hypersurface threefolds. Given the adjunction coefficient 5-d and the hypersurface Hilbert polynomial as a difference of ambient polynomials, vanishing of the coefficient is equivalent to oddness and determines the quintic polynomial. Adjunction and the exact sequence are inputs, not proved here.
-/

open OMA.S_mo_414031

theorem OMA.solution : type_of% @OMA.S_mo_414031.main := by
  intro d hd A P
  have calcP (h : 5-d = 0) (x : ℚ) : P x = (5*x^3+25*x)/6 := by
    dsimp [P,A]
    rw [show d = 5 by linarith]
    ring
  refine ⟨⟨?_, ?_⟩, calcP⟩
  · intro h x
    rw [calcP h, calcP h]
    ring
  · intro h
    have a := h 1
    have b := h 0
    dsimp [P,A] at a b
    have k : d * (5-d) = 0 := by linear_combination 2 * a - 2 * b
    exact (mul_eq_zero.mp k).resolve_left hd.ne' 
