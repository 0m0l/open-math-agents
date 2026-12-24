import OMAStatements.S_mo_330905

/-!
# Rational evaluation of Meir's double contour integral

Source: https://mathoverflow.net/questions/330905
Credit: @saphitv

At each integration, write the integrand on the circle as
`G(z) - G(1/z)/z` with `G` holomorphic on a disk containing both the
circle and its reciprocal. The first term integrates to zero. Inversion
and Cauchy's formula evaluate the second at zero. The polynomial
identities below certify the two decompositions, including at x = 0.
-/

namespace OMA.S_mo_330905

open Complex Real Metric Set
private noncomputable abbrev radius : ℝ := 99 / 100
private noncomputable abbrev twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem weighted (R : ℝ) (hR : R ≠ 0) (G : ℂ → ℂ) :
    (∮ z in C(0,R), z⁻¹ * G z) =
      ∫ θ : ℝ in 0..2*Real.pi, I * G (circleMap 0 R θ) := by
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro θ _
  have h : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR
  dsimp only
  rw [deriv_circleMap, smul_eq_mul]
  field_simp

private theorem invert_weight (G : ℂ → ℂ) :
    (∮ z in C(0,radius), z⁻¹ * G z⁻¹) = ∮ z in C(0,radius⁻¹), z⁻¹ * G z := by
  rw [weighted radius (by norm_num [radius]) (fun z => G z⁻¹), weighted radius⁻¹ (by norm_num [radius]) G]
  simp only [circleMap_zero_inv]
  let f := fun θ => I * G (circleMap 0 radius⁻¹ θ)
  change (∫ θ : ℝ in 0..2*Real.pi, f (-θ)) = ∫ θ : ℝ in 0..2*Real.pi, f θ
  rw [intervalIntegral.integral_comp_neg f]
  have hp : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (fun w => I * G w) (periodic_circleMap 0 radius⁻¹ θ)
  simpa using hp.intervalIntegral_add_eq (-(2*Real.pi)) 0

/-- A disk-holomorphic function and its inverted copy give an explicit contour integral. -/
private theorem split_integral {F G : ℂ → ℂ}
    (hG : ∀ z : ℂ, ‖z‖ ≤ 2 → DifferentiableAt ℂ G z)
    (hF : ∀ z : ℂ, ‖z‖ = radius → F z = G z - z⁻¹ * G z⁻¹) :
    (∮ z in C(0,radius), F z) = -twoPiI * G 0 := by
  have hs (t : ℝ) (ht : t ≤ 2) : DifferentiableOn ℂ G (closedBall 0 t) := by
    intro z hz
    exact (hG z ((by simpa using hz : ‖z‖ ≤ t).trans ht)).differentiableWithinAt
  have cont : ContinuousOn G (sphere 0 radius) :=
    (hs radius (by norm_num [radius])).continuousOn.mono sphere_subset_closedBall
  have cont' : ContinuousOn (fun z : ℂ => z⁻¹ * G z⁻¹) (sphere 0 radius) := by
    intro z hz
    have hn : ‖z‖ = radius := by simpa using hz
    have hne : z ≠ 0 := by intro h; norm_num [h,radius] at hn
    exact ((continuousAt_inv₀ hne).mul ((hG z⁻¹ (by rw [norm_inv, hn]; norm_num [radius])).continuousAt.comp
      (continuousAt_inv₀ hne))).continuousWithinAt
  rw [circleIntegral.integral_congr (by norm_num [radius] : 0 ≤ radius)
    (fun z hz => hF z (by simpa using hz))]
  rw [circleIntegral.integral_sub (cont.circleIntegrable (by norm_num [radius]))
    (cont'.circleIntegrable (by norm_num [radius])), invert_weight]
  have h0 := ((hs radius (by norm_num [radius])).mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
    (by norm_num [radius] : 0 ≤ radius)
  have h1 := (hs radius⁻¹ (by norm_num [radius])).circleIntegral_sub_inv_smul (w := 0)
    (mem_ball_self (by norm_num [radius] : 0 < radius⁻¹))
  simpa [h0, twoPiI, sub_zero, smul_eq_mul] using congrArg (fun c : ℂ => (∮ z in C(0,radius), G z) - c) h1

/-- A cleared polynomial identity splits a rational integrand into its two reciprocal parts. -/
private theorem recip_split {m : ℕ} {z n d o i p op pp pr : ℂ}
    (hz : z ≠ 0) (hd : d ≠ 0) (ho : o ≠ 0) (hop : op ≠ 0)
    (hi : i = z^(m+1)*op) (hr : pr = z^m*pp)
    (h : n*d = p*i - pr*o) :
    n/(i*o) = p/(d*o) - z⁻¹*(pp/(d*op)) := by
  have hni : i ≠ 0 := hi ▸ mul_ne_zero (pow_ne_zero _ hz) hop
  calc
    n/(i*o) = p/(d*o) - pr/(d*i) := by
      field_simp
      linear_combination h
    _ = _ := by
      rw [hi, hr, pow_succ]
      field_simp

private theorem away {a b : ℂ} (h : ‖b‖ < ‖a‖) : a - b ≠ 0 :=
  sub_ne_zero.mpr (fun he => (ne_of_gt h) (congrArg norm he))

private theorem small_one {a : ℂ} (h : ‖a‖ < 1) : 1 - a ≠ 0 :=
  away (by simpa using h)

private theorem small_add {a : ℂ} (h : ‖a‖ < 1) : 1 + a ≠ 0 := by
  simpa using small_one (a := -a) (by simpa using h)

noncomputable section
-- Coefficients for the first contour (in a) and then the second contour (in b).
-- Each reverse polynomial lists the same coefficients in the opposite order.
private def middleFactor (b x : ℂ) := b^2*x^3 + b*x^6 + b*x^4 + 2*b*x^3 + b*x^2 + b + x^3
private def innerCoeff0 (b x : ℂ) : ℂ := b * middleFactor b x
private def innerCoeff1 (b x : ℂ) : ℂ := -x^2*(b^4*x^2 + b^3*x^5 + 2*b^3*x^2 - 2*b^3 + 2*b^2*x^5 + 4*b^2*x^2 - 2*b^2 + b*x^5 + 2*b*x^2 - 2*b + x^2)
private def innerCoeff2 (b x : ℂ) : ℂ := x^3*(-b^4*x^3 + 2*b^3*x^5 - 2*b^3*x^3 - b^3 + 2*b^2*x^5 - 4*b^2*x^3 - 2*b^2 + 2*b*x^5 - 2*b*x^3 - b - x^3)
private def innerCoeff3 (b x : ℂ) : ℂ := b*x^4*(b^2*x^3 + b*x^6 + b*x^4 + 2*b*x^3 + b*x^2 + b + x^3)
private def innerPoly (b x z : ℂ) := innerCoeff0 b x * z^0 + innerCoeff1 b x * z^1 + innerCoeff2 b x * z^2 + innerCoeff3 b x * z^3
private def innerReversePoly (b x z : ℂ) := innerCoeff3 b x * z^0 + innerCoeff2 b x * z^1 + innerCoeff1 b x * z^2 + innerCoeff0 b x * z^3
private def outerCoeff0 (x : ℂ) : ℂ := -x^10 + x^8 + x^7 - 2*x^6 - 2*x^5 - 2*x^4 + x^3 + x^2 - 1
private def outerCoeff1 (x : ℂ) : ℂ := x^2*(x - 1)*(2*x^9 + 3*x^8 + x^7 - 3*x^6 - x^5 + 3*x^4 + 8*x^3 + 6*x^2 + 2*x - 1)
private def outerCoeff2 (x : ℂ) : ℂ := -x^3*(x + 1)*(x^4 + x^3 - 2*x^2 + x + 1)*(x^6 - x^4 - 2*x^3 - x^2 + 1)
private def outerCoeff3 (x : ℂ) : ℂ := x^5*(x - 1)*(x^9 - 2*x^8 - 6*x^7 - 8*x^6 - 3*x^5 + x^4 + 3*x^3 - x^2 - 3*x - 2)
private def outerCoeff4 (x : ℂ) : ℂ := -x^7*(x^10 - x^8 - x^7 + 2*x^6 + 2*x^5 + 2*x^4 - x^3 - x^2 + 1)
private def outerPoly (x z : ℂ) := outerCoeff0 x * z^0 + outerCoeff1 x * z^1 + outerCoeff2 x * z^2 + outerCoeff3 x * z^3 + outerCoeff4 x * z^4
private def outerReversePoly (x z : ℂ) := outerCoeff4 x * z^0 + outerCoeff3 x * z^1 + outerCoeff2 x * z^2 + outerCoeff1 x * z^3 + outerCoeff0 x * z^4
private def innerDenom (b x z : ℂ) := (1-b*(x*z))*(b-x*z)*(1-x*z)^2
private def innerReverseDenom (b x z : ℂ) := (z-b*x)*(b*z-x)*(z-x)^2
private def innerScaleDenom (b x : ℂ) := (b-x^2)^2*(b+x)*(x-1)*(x+1)^3*(1+b*x)*(1-b*x^2)^2
private def innerNumerator (z : ℂ) := z^3*(1-z)
private def innerScale (b x : ℂ) := b^3*(1-b)/((1-b*x)^2*(b-x)^2)
private def outerDenom (x z : ℂ) := (1-x*z)^2*(1+x*z)*(1-x^2*z)^2
private def outerReverseDenom (x z : ℂ) := (z-x)^2*(z+x)*(z-x^2)^2
private def outerScaleDenom (x : ℂ) := (x-1)^5*(x+1)^3*(x^2+1)^2*(x^2+x+1)^3
private def outerNumerator (x z : ℂ) := z^3*(z-1)*middleFactor z x
private def outerScale (x : ℂ) := 1/((x-1)*(x+1)^3)
set_option maxHeartbeats 6000000 in
private theorem inner_identity (b x z : ℂ) :
    innerNumerator z * innerScaleDenom b x = innerPoly b x z * innerReverseDenom b x z - innerReversePoly b x z * innerDenom b x z := by
  unfold innerNumerator innerScaleDenom innerPoly innerReverseDenom innerReversePoly innerDenom innerCoeff0 innerCoeff1 innerCoeff2 innerCoeff3 middleFactor
  ring
private theorem inner_reverse_denom (b x z : ℂ) (hz : z ≠ 0) :
    innerReverseDenom b x z = z^4 * innerDenom b x z⁻¹ := by
  unfold innerReverseDenom innerDenom
  field_simp
private theorem inner_reverse_poly (b x z : ℂ) (hz : z ≠ 0) :
    innerReversePoly b x z = z^3 * innerPoly b x z⁻¹ := by
  unfold innerReversePoly innerPoly
  field_simp
  ring
set_option maxHeartbeats 6000000 in
private theorem outer_identity (x z : ℂ) :
    outerNumerator x z * outerScaleDenom x = outerPoly x z * outerReverseDenom x z - outerReversePoly x z * outerDenom x z := by
  unfold outerNumerator outerScaleDenom outerPoly outerReverseDenom outerReversePoly outerDenom outerCoeff0 outerCoeff1 outerCoeff2 outerCoeff3 outerCoeff4 middleFactor
  ring
private theorem outer_reverse_denom (x z : ℂ) (hz : z ≠ 0) :
    outerReverseDenom x z = z^5 * outerDenom x z⁻¹ := by
  unfold outerReverseDenom outerDenom
  field_simp
private theorem outer_reverse_poly (x z : ℂ) (hz : z ≠ 0) :
    outerReversePoly x z = z^4 * outerPoly x z⁻¹ := by
  unfold outerReversePoly outerPoly
  field_simp
  ring

private theorem tiny_mul {x z : ℂ} (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) : ‖x*z‖ < 1/4 := by
  rw [norm_mul]
  calc
    _ ≤ (1/10 : ℝ)*2 := mul_le_mul hx.le hz (norm_nonneg _) (by norm_num)
    _ < _ := by norm_num

private theorem tiny_sq {x : ℂ} (hx : ‖x‖ < 1/10) : ‖x^2‖ < 1/10 := by
  rw [norm_pow]
  calc
    _ ≤ (1/10 : ℝ)^2 := by gcongr
    _ < _ := by norm_num

private theorem x_factors {x : ℂ} (hx : ‖x‖ < 1/10) :
    x-1 ≠ 0 ∧ x+1 ≠ 0 ∧ x^2+1 ≠ 0 ∧ x^2+x+1 ≠ 0 := by
  have hh := tiny_sq hx
  refine ⟨fun h => (small_one (by linarith : ‖x‖ < 1)) (by linear_combination -h), ?_, ?_, ?_⟩
  · rw [add_comm x 1]; exact small_add (a := x) (by linarith)
  · rw [add_comm (x^2) 1]; exact small_add (a := x^2) (by linarith)
  · have he := norm_add_le (x^2) x
    rw [add_comm (x^2+x) 1]; exact small_add (a := x^2+x) (by linarith)

private theorem inner_denom_ne {b x z : ℂ} (hb : ‖b‖ = radius) (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) :
    innerDenom b x z ≠ 0 := by
  have h := tiny_mul hx hz
  exact mul_ne_zero (mul_ne_zero (small_one (by rw [norm_mul,hb]; dsimp [radius]; linarith))
    (away (by rw [hb]; dsimp [radius]; linarith))) (pow_ne_zero _ (small_one (by linarith)))

private theorem outer_denom_ne {x z : ℂ} (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) : outerDenom x z ≠ 0 := by
  have h := tiny_mul hx hz
  have hs := tiny_mul (tiny_sq hx) hz
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (small_one (by linarith)))
    (small_add (by linarith))) (pow_ne_zero _ (small_one (by linarith)))

private theorem inner_scale_denom_ne {b x : ℂ} (hb : ‖b‖ = radius) (hx : ‖x‖ < 1/10) : innerScaleDenom b x ≠ 0 := by
  have hs := tiny_sq hx
  obtain ⟨h1,h2,_,_⟩ := x_factors hx
  have ha : b+x ≠ 0 := by
    simpa using away (a := b) (b := -x) (by rw [norm_neg,hb]; dsimp [radius]; linarith)
  have he : b-x^2 ≠ 0 := away (by rw [hb]; dsimp [radius]; linarith)
  have hf := small_add (a := b*x) (by rw [norm_mul,hb]; dsimp [radius]; linarith)
  have hg := small_one (a := b*x^2) (by rw [norm_mul,hb]; dsimp [radius]; linarith)
  simp [innerScaleDenom, he, ha, h1, h2, hf, hg]

private theorem outer_scale_denom_ne {x : ℂ} (hx : ‖x‖ < 1/10) : outerScaleDenom x ≠ 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := x_factors hx
  simp [outerScaleDenom,h1,h2,h3,h4]

private theorem scaled_ratio {u v a b k : ℂ} (hk : k ≠ 0) (ha : u*k = a) (hb : v*k = b) :
    u/v = a/b := by rw [← ha, ← hb, mul_div_mul_right _ _ hk]

private theorem clear_integrand {a b : ℂ} (x : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    integrand a b x = innerScale b x * (innerNumerator a/(innerReverseDenom b x a*innerDenom b x a)) := by
  unfold integrand innerScale
  rw [div_mul_div_comm]
  apply scaled_ratio (k := a^4*b^4) (by positivity)
  · unfold innerNumerator
    field_simp
  · unfold innerReverseDenom innerDenom
    field_simp

private def innerPart (b x z : ℂ) := innerScale b x * (innerPoly b x z / (innerScaleDenom b x*innerDenom b x z))
private def outerPart (x z : ℂ) := outerScale x * (outerPoly x z / (outerScaleDenom x*outerDenom x z))
private def innerValue (x b : ℂ) := outerScale x * (outerNumerator x b/(outerReverseDenom x b*outerDenom x b))

private theorem inner_holomorphic {b x z : ℂ} (hb : ‖b‖ = radius) (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) :
    DifferentiableAt ℂ (innerPart b x) z := by
  unfold innerPart
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.div
  · unfold innerPoly; fun_prop
  · unfold innerDenom; fun_prop
  · exact mul_ne_zero (inner_scale_denom_ne hb hx) (inner_denom_ne hb hx hz)

private theorem outer_holomorphic {x z : ℂ} (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) :
    DifferentiableAt ℂ (outerPart x) z := by
  unfold outerPart
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.div
  · unfold outerPoly; fun_prop
  · unfold outerDenom; fun_prop
  · exact mul_ne_zero (outer_scale_denom_ne hx) (outer_denom_ne hx hz)

private theorem circle_bounds {z : ℂ} (hz : ‖z‖ = radius) : z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖z⁻¹‖ ≤ 2 := by
  refine ⟨fun hh => ?_, by rw [hz]; norm_num [radius], by rw [norm_inv,hz]; norm_num [radius]⟩
  norm_num [hh,radius] at hz

private theorem inner_integral {b x : ℂ} (hb : ‖b‖ = radius) (hx : ‖x‖ < 1/10) :
    (∮ a in C(0,radius), integrand a b x) = -twoPiI * innerPart b x 0 := by
  apply split_integral (fun _ hz => inner_holomorphic hb hx hz)
  intro a ha
  obtain ⟨ha0, hle, hinv⟩ := circle_bounds ha
  rw [clear_integrand x ha0 (circle_bounds hb).1]
  rw [recip_split (m := 3) ha0 (inner_scale_denom_ne hb hx) (inner_denom_ne hb hx hle) (inner_denom_ne hb hx hinv)
    (inner_reverse_denom b x a ha0) (inner_reverse_poly b x a ha0) (inner_identity b x a)]
  unfold innerPart
  ring

private theorem outer_integral {x : ℂ} (hx : ‖x‖ < 1/10) :
    (∮ b in C(0,radius), innerValue x b) = -twoPiI * outerPart x 0 := by
  apply split_integral (fun _ hz => outer_holomorphic hx hz)
  intro b hb
  obtain ⟨hb0, hle, hinv⟩ := circle_bounds hb
  unfold innerValue
  rw [recip_split (m := 4) hb0 (outer_scale_denom_ne hx) (outer_denom_ne hx hle) (outer_denom_ne hx hinv)
    (outer_reverse_denom x b hb0) (outer_reverse_poly x b hb0) (outer_identity x b)]
  unfold outerPart
  ring

private theorem inner_constant {b : ℂ} (hb : b ≠ 0) (x : ℂ) :
    -innerPart b x 0 = innerValue x b := by
  have hh : innerPoly b x 0 = b * middleFactor b x := by simp [innerPoly, innerCoeff0]
  have ho : innerDenom b x 0 = b := by simp [innerDenom]
  unfold innerPart
  rw [hh,ho, mul_comm b (middleFactor b x), mul_div_mul_right _ _ hb]
  unfold innerScale innerScaleDenom innerValue outerScale outerNumerator outerReverseDenom outerDenom
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

private def numerator {A : Type*} [CommRing A] (z : A) :=
  z^10 - z^8 - z^7 + 2*z^6 + 2*z^5 + 2*z^4 - z^3 - z^2 + 1

private def denominator {A : Type*} [CommRing A] (z : A) :=
  (z-1)^6 * (z+1)^6 * (z^2+1)^2 * (z^2+z+1)^3

private theorem outer_constant (x : ℂ) : -outerPart x 0 = numerator x / denominator x := by
  have hh : outerPoly x 0 = -numerator x := by simp [outerPoly,outerCoeff0,numerator]; ring
  have ho : outerDenom x 0 = 1 := by simp [outerDenom]
  unfold outerPart
  rw [hh,ho,mul_one]
  unfold outerScale
  rw [div_mul_div_comm, one_mul, neg_div, neg_neg]
  congr 1
  unfold outerScaleDenom denominator
  ring

theorem explicit_integral {x : ℂ} (hx : ‖x‖ < 1/10) :
    doubleIntegral x = twoPiI^2 * numerator x / denominator x := by
  unfold doubleIntegral
  calc
    _ = ∮ b in C(0,radius), twoPiI * innerValue x b := by
      apply circleIntegral.integral_congr (by norm_num [radius])
      intro b hb
      have hn : ‖b‖ = radius := by simpa using hb
      change (∮ a in C(0,radius), integrand a b x) = twoPiI * innerValue x b
      rw [inner_integral hn hx, ← inner_constant (circle_bounds hn).1 x]
      ring
    _ = _ := by
      rw [circleIntegral.integral_const_mul, outer_integral hx]
      rw [neg_mul, ← mul_neg, outer_constant]
      ring

theorem rational_representation :
    ∃ P Q : Polynomial ℂ, ∀ x : ℂ, ‖x‖ < 1 / 10 →
      Q.eval x ≠ 0 ∧ doubleIntegral x = P.eval x / Q.eval x := by
  refine ⟨Polynomial.C (twoPiI^2) * numerator Polynomial.X, denominator Polynomial.X, ?_⟩
  intro x hx
  obtain ⟨h1,h2,h3,h4⟩ := x_factors hx
  constructor
  · simp [denominator, h1, h2, h3, h4]
  · simpa [numerator, denominator] using explicit_integral hx

end
end OMA.S_mo_330905

theorem OMA.solution : type_of% @OMA.S_mo_330905.main := by
  exact OMA.S_mo_330905.rational_representation
