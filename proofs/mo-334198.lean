import OMAStatements.S_mo_334198

/-!
# Affine sizes of the first positive multiples on the fruit cubic

The chart verification is an identity of rational functions. The finite orbit
checks use the rational point group from Mathlib. The order-two translate
changes which point enters the positive quadrant, while its double is unchanged.
-/

open OMA.S_mo_334198 WeierstrassCurve

private theorem fruit_chart_equivalence : chartEquivalence := by
  intro a b ha hb hab hd
  let x := -28*(a+b+2)/(6*(a+b)-1)
  let y := 364*(a-b)/(6*(a+b)-1)
  let f := (a+b+1)^3 - 6*(a+b+1)*(a*b+a+b) + 7*a*b
  have hfruit : (a/(b+1)+b/(a+1)+1/(a+b)-4) * ((a+1)*(b+1)*(a+b)) = f := by
    dsimp [f]; field_simp [ha,hb,hab]; ring
  have hcurve : (y^2-(x^3+109*x^2+224*x)) * (6*(a+b)-1)^3 = 529984*f := by
    dsimp [f,x,y]; field_simp [hd]; ring
  have hxd : x * (6*(a+b)-1) = -28*(a+b+2) := div_mul_cancel₀ _ hd
  have hyd : y * (6*(a+b)-1) = 364*(a-b) := div_mul_cancel₀ _ hd
  have hden : 12*x+56 ≠ 0 := by
    have e : (12*x+56)*(6*(a+b)-1) = -728 := by
      linear_combination 12 * hxd
    intro h; rw [h, zero_mul] at e; norm_num at e
  change (_ ↔ curve.Equation x y) ∧ _ / (12*x+56) = a ∧ _ / (12*x+56) = b
  constructor
  · rw [Affine.equation_iff]
    simp only [curve, zero_mul, add_zero]
    constructor
    · intro h
      rw [h, sub_self, zero_mul] at hfruit
      rw [← hfruit, mul_zero] at hcurve
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcurve).resolve_right (pow_ne_zero _ hd))
    · intro h
      rw [h, sub_self, zero_mul] at hcurve
      have hf : f = 0 := by linarith only [hcurve]
      rw [hf] at hfruit
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfruit).resolve_right (mul_ne_zero (mul_ne_zero ha hb) hab))
  · constructor
    · apply (div_eq_iff hden).2
      apply sub_eq_zero.mp
      apply fun h => (mul_eq_zero.mp h).resolve_right hd
      linear_combination (1-12*a) * hxd - hyd
    · apply (div_eq_iff hden).2
      apply sub_eq_zero.mp
      apply fun h => (mul_eq_zero.mp h).resolve_right hd
      linear_combination (1-12*b) * hxd + hyd

private theorem twice_zero : 2 • twoTorsion = 0 := by
  rw [two_nsmul]
  apply Affine.Point.add_self_of_Y_eq
  norm_num [curve, Affine.negY]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_334198.main := by
  refine ⟨fruit_chart_equivalence, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, twice_zero, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold firstPositive; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold firstPositive; decide +kernel
  · decide +kernel
  · intro h; cases h
  · rw [nsmul_add, twice_zero, add_zero]
  · decide +kernel
  · unfold firstPositive; decide +kernel
  · decide +kernel
