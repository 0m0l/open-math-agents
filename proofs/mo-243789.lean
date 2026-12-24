import OMAStatements.S_mo_243789

namespace OMA.S_mo_243789

open Complex HurwitzZeta Finset Metric Filter Topology
noncomputable section

variable {Z : ℂ → ℂ} {R : ℝ}

private lemma entire (h : ∀ s, s ≠ 1 → DifferentiableAt ℂ Z s)
    (ht : Tendsto (fun s => (s-1) * Z s) (𝓝[≠] 1) (𝓝 1)) :
    Differentiable ℂ (regular Z) := by
  have h' (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ (regular Z) s := by
    have hf : DifferentiableAt ℂ (fun x => 1 - (x-1) * Z x) s :=
      (differentiableAt_const _).sub ((differentiableAt_id.sub_const _).mul (h s hs))
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t hne
    exact Function.update_of_ne (show t ≠ 1 from hne) _ _
  intro s
  by_cases hs : s = 1
  · subst s
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t hne
      exact h' t hne
    · unfold regular
      exact continuousAt_update_same.mpr (by simpa using ht.const_sub (1 : ℂ))
  · exact h' s hs

private lemma forHurwitz (a : UnitAddCircle) : Differentiable ℂ (regular (hurwitzZeta a)) :=
  entire (fun _ hs => differentiableAt_hurwitzZeta a hs) (hurwitzZeta_residue_one a)

private lemma forShifted (a : ℝ) (l : ℕ) (ha : 0 < a) :
    Differentiable ℂ (regular (shifted a l)) := by
  let f := fun s : ℂ => ∑ j ∈ range l, (j + a : ℂ) ^ (-s)
  have hf : Differentiable ℂ f := by
    refine Differentiable.fun_sum fun j _ => differentiable_id.neg.const_cpow (Or.inl ?_)
    have hj : (j : ℝ) + a ≠ 0 := by positivity
    exact_mod_cast hj
  refine entire (fun s hs => (differentiableAt_hurwitzZeta a hs).sub (hf s)) ?_
  have h₀ : Tendsto (fun s => (s-1) * f s) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hc : Continuous (fun s : ℂ => (s-1) * f s) :=
      (continuous_id.sub continuous_const).mul hf.continuous
    simpa using (hc.tendsto (1 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
  simpa only [shifted, f, mul_sub, sub_zero] using (hurwitzZeta_residue_one a).sub h₀


private def RealRight (Z : ℂ → ℂ) : Prop := ∀ x : ℝ, 1 < x → (Z x).im = 0

private lemma realHurwitz (a : UnitAddCircle) : RealRight (hurwitzZeta a) := by
  let b := AddCircle.equivIoc (1 : ℝ) 0 a
  have hb : b.val ∈ Set.Icc (0 : ℝ) 1 := ⟨b.property.1.le, by simpa using b.property.2⟩
  have he : (b.val : UnitAddCircle) = a := AddCircle.coe_equivIoc
  intro x hx
  rw [← he]
  have hs := hasSum_hurwitzZeta_of_one_lt_re hb (s := (x : ℂ)) (by simpa using hx)
  have hm : HasSum (fun _ : ℕ => (0 : ℝ)) (hurwitzZeta b.val x).im := by
    have hp (j : ℕ) : (1 / (j + b.val : ℂ) ^ (x : ℂ)).im = 0 := by
      have h0 : 0 ≤ (j : ℝ) + b.val := add_nonneg (by positivity) hb.1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_cpow h0]
      simp
    have hs' := hs.map Complex.imCLM Complex.imCLM.continuous
    change HasSum (fun j : ℕ => (1 / (j + b.val : ℂ) ^ (x : ℂ)).im) _ at hs'
    simpa only [hp] using! hs'
  exact hm.unique hasSum_zero

private lemma realShifted (a : ℝ) (l : ℕ) (ha : 0 < a) : RealRight (shifted a l) := by
  intro x hx
  rw [shifted, sub_im, realHurwitz a x hx, Complex.im_sum, sum_eq_zero, sub_zero]
  intro j _
  have h0 : 0 ≤ (j : ℝ) + a := by positivity
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow h0]
  simp

private lemma realCoeffs (h : Differentiable ℂ (regular Z)) (hr : RealRight Z) (n : ℕ) :
    (stieltjes Z n).im = 0 := by
  have hd (k : ℕ) : ∀ x : ℝ, 1 ≤ x → (iteratedDeriv k (regular Z) x).im = 0 := by
    induction k with
    | zero =>
      intro x hx
      rw [iteratedDeriv_zero]
      rcases hx.eq_or_lt with rfl | hlt
      · simp [regular]
      · have hx' : (x : ℂ) ≠ 1 := by exact_mod_cast hlt.ne'
        rw [regular, Function.update_of_ne hx']
        simp [sub_im, mul_im, hr x hlt]
    | succ k ih =>
      intro x hx
      let f := iteratedDeriv k (regular Z)
      have hf : Differentiable ℂ f := ContDiff.differentiable_iteratedDeriv' k h.contDiff
      have he (y : ℝ) (hy : x ≤ y) : f y = ((f y).re : ℂ) :=
        Complex.ext rfl (ih y (hx.trans hy))
      have hu := (hf (x : ℂ)).hasDerivAt
      have hv := hu.real_of_complex.ofReal_comp.hasDerivWithinAt (s := Set.Ici x)
      have hw : HasDerivWithinAt (fun y : ℝ => f y) ((deriv f x).re : ℂ) (Set.Ici x) x :=
        hv.congr he (he x le_rfl)
      have hh := (uniqueDiffWithinAt_Ici x).eq_deriv _ hu.comp_ofReal.hasDerivWithinAt hw
      rw [iteratedDeriv_succ]
      exact congrArg Complex.im hh
  have hm : (iteratedDeriv (n+1) (regular Z) 1).im = 0 := by simpa using hd (n+1) 1 le_rfl
  apply Complex.conj_eq_iff_im.mp
  simp only [stieltjes, map_div₀, map_mul, map_pow, map_neg, map_one,
    Complex.conj_eq_iff_im.mpr hm, map_natCast]

private def part (Z : ℂ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  ((n+1).factorial : ℂ)⁻¹ * ((s-1)^(n+1) * iteratedDeriv (n+1) (regular Z) 1)

private lemma sumParts (h : Differentiable ℂ (regular Z)) (s : ℂ) :
    HasSum (part Z s) (regular Z s) := by
    have ht := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_of_entire h 1 s)
    have h0 : regular Z 1 = 0 := by simp [regular]
    simpa only [smul_eq_mul, Finset.sum_range_one, iteratedDeriv_zero, h0, mul_zero,
      sub_zero, part] using! ht

private lemma boundPart (h : Differentiable ℂ (regular Z)) (hR : 0 < R)
    (s : ℂ) (n : ℕ) :
    (part Z s n).re ≤ circleMax Z R * (‖s-1‖ / R)^(n+1) := by
  have hb : ∀ z ∈ sphere (1 : ℂ) R, ‖regular Z z‖ ≤ circleMax Z R := fun z hz =>
    le_csSup ((isCompact_sphere _ _).bddAbove_image h.continuous.norm.continuousOn)
      (Set.mem_image_of_mem _ hz)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (n+1) hR h.diffContOnCl hb
  refine (Complex.re_le_norm _).trans ?_
  unfold part
  rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
    (by positivity : 0 ≤ ((n+1).factorial : ℝ)⁻¹)).trans_eq ?_
  have hp : (0 : ℝ) < ↑(n+1).factorial := by positivity
  rw [div_pow]
  field_simp

private lemma scaled (Z : ℂ → ℂ) (s : ℂ) (n : ℕ) :
    stieltjes Z n * (1-s)^(n+1) = (n.factorial : ℂ) * part Z s n := by
    unfold stieltjes part
    rw [Nat.factorial_succ, Nat.cast_mul,
      show (s-1)^(n+1) = (-1 : ℂ)^(n+1) * (1-s)^(n+1) by rw [← mul_pow]; ring]
    have hp : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hq : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp

private lemma laurent (h : Differentiable ℂ (regular Z)) (s : ℂ) (hs : s ≠ 1) :
    HasSum (fun n : ℕ => stieltjes Z n * (1-s)^n / n.factorial) (Z s - 1 / (s-1)) := by
  have ht := (sumParts h s).div_const (1-s)
  have h1 := sub_ne_zero.mpr hs
  have h2 := sub_ne_zero.mpr hs.symm
  have eq (n : ℕ) : stieltjes Z n * (1-s)^n / n.factorial = part Z s n / (1-s) := by
    have hp : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [div_eq_div_iff hp h2, mul_assoc, ← pow_succ, scaled, mul_comm]
  have he : regular Z s / (1-s) = Z s - 1 / (s-1) := by
    rw [regular, Function.update_of_ne hs]
    field_simp
    ring
  simp_rw [eq]
  rw [← he]
  exact ht

private lemma boundSign (h : Differentiable ℂ (regular Z)) (hr : RealRight Z) (hR : 0 < R)
    (s : ℂ) (n : ℕ) :
    (part Z s n).re ≤ circleMax Z R * charge Z s (‖s-1‖ / R) n := by
  unfold charge
  split_ifs with hk
  · rw [mul_zero]
    have he := congrArg Complex.re (scaled Z s n)
    simp only [mul_re, realCoeffs h hr n, natCast_re, natCast_im, zero_mul, sub_zero] at he
    rw [he] at hk
    exact nonpos_of_mul_nonpos_right hk (by positivity : 0 < (n.factorial : ℝ))
  · exact boundPart h hR s n

private lemma region (h : Differentiable ℂ (regular Z)) (hr : RealRight Z) : Region Z := by
  refine ⟨realCoeffs h hr, laurent h, ?_⟩
  intro R m s hR hs hdist q hsmall hzero
  let B := circleMax Z R
  have q₀ : 0 ≤ q := div_nonneg (norm_nonneg _) hR.le
  have q₁ : q < 1 := (div_lt_one hR).mpr hdist
  have hgeom := (hasSum_geometric_of_lt_one q₀ q₁).mul_left (B * q^(m+1))
  have hrSum : HasSum (fun n => (part Z s n).re) (regular Z s).re :=
    (sumParts h s).map Complex.reCLM Complex.reCLM.continuous
  have hsum := (hasSum_nat_add_iff' m).mpr hrSum
  have htail : (regular Z s).re - ∑ i ∈ range m, (part Z s i).re ≤
      B * q^(m+1) * (1-q)⁻¹ := by
    refine hasSum_le (fun n => ?_) hsum hgeom
    refine (boundPart h hR s (n+m)).trans_eq ?_
    change B * q^(n+m+1) = _
    rw [show n+m+1 = m+1+n by omega, pow_add, mul_assoc]
  have hfirst : (∑ i ∈ range m, (part Z s i).re) ≤
      B * ∑ i ∈ range m, charge Z s q i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => boundSign h hr hR s i
  have hone : (regular Z s).re = 1 := by
    rw [regular, Function.update_of_ne hs, hzero, mul_zero, sub_zero, one_re]
  change B * _ < 1 at hsmall
  rw [mul_add, div_eq_mul_inv, ← mul_assoc] at hsmall
  linarith

end
end OMA.S_mo_243789

open OMA.S_mo_243789 in
theorem OMA.solution : type_of% @OMA.S_mo_243789.main := by
  refine ⟨?_, fun a => region (forHurwitz a) (realHurwitz a),
    fun a l ha _ => region (forShifted a l ha) (realShifted a l ha)⟩
  rw [← HurwitzZeta.hurwitzZeta_zero]
  exact region (forHurwitz 0) (realHurwitz 0)
