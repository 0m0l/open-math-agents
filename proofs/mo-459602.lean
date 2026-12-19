import OMAStatements.S_mo_459602

open scoped BigOperators
open OMA.S_mo_459602

private lemma sum_five {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private noncomputable def scale (x : Point) : ℝ := Real.exp (-x 0)

private lemma scale_pos (x : Point) : 0 < scale x := Real.exp_pos _

private lemma direction_exp (x : Point) (i : Fin 5) (a c : ℝ) :
    direction x i (fun y => Real.exp (a * y 0) * c) =
      Real.exp (a * x 0) * a * c *
        (Real.exp (-frameExponent i * x 0) * delta i 0) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (a * t) * c)
      (Real.exp (a * x 0) * a * c) (x 0) := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id (x 0)).const_mul a).exp).mul_const c)
  have hp := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5) :
    Point →L[ℝ] ℝ).hasFDerivAt (x := x)
  have he := (hd.comp_hasFDerivAt x hp).fderiv
  change fderiv ℝ (fun y : Point => Real.exp (a * y 0) * c) x = _ at he
  rw [direction, he]
  simp [frame]

private lemma mul_weight_inv (x : Point) (k : Fin 5) :
    weight x k * Real.exp (-frameExponent k * x 0) = 1 := by
  rw [weight, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

private lemma bracket_term (x : Point) (i j k : Fin 5) :
    weight x k * direction x i (fun y => frame y j k) =
      -(scale x * (frameExponent j * delta i 0 * delta j k)) := by
  simp only [frame, direction_exp]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = k
    · subst j
      simp only [delta, eq_self, if_true, mul_one, show frameExponent 0 = 1 by rfl, neg_one_mul]
      calc
        _ = (weight x k * Real.exp (-frameExponent k * x 0)) *
            (-frameExponent k * scale x) := by unfold scale; ring
        _ = _ := by rw [mul_weight_inv]; ring
    · simp [delta, hj]
  · simp [delta, hi]

private noncomputable def beta (i j k : Fin 5) : ℝ :=
  exponent i * delta j 0 * delta i k - exponent j * delta i 0 * delta j k

private lemma bracket_eq (x : Point) (i j k : Fin 5) :
    bracket x i j k = scale x * beta i j k := by
  rw [bracket, mul_sub, bracket_term, bracket_term, beta]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst i; subst j; ring
  · subst i; simp [delta, frameExponent, hj]
  · subst j; simp [delta, frameExponent, hi]
  · simp [delta, hi, hj]

private noncomputable def gamma (i j k : Fin 5) : ℝ :=
  exponent i * (delta j 0 * delta i k - delta i j * delta k 0)

private lemma connection_eq (x : Point) (i j k : Fin 5) :
    connection x i j k = scale x * gamma i j k := by
  simp only [connection, bracket_eq, beta, gamma]
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k; simp [delta]
    · simp [delta, hik, Ne.symm hik]
  · by_cases hik : i = k
    · subst k; simp [delta, hij, Ne.symm hij]
    · by_cases hjk : j = k
      · subst k; simp [delta, hij, Ne.symm hij]
      · simp [delta, hij, Ne.symm hij, hik, Ne.symm hik, hjk, Ne.symm hjk]

private lemma connection_direction (x : Point) (i j k l : Fin 5) :
    direction x i (fun y => connection y j k l) =
      scale x ^ 2 * (-delta i 0 * gamma j k l) := by
  simp only [connection_eq]
  have h := direction_exp x i (-1) (gamma j k l)
  simp only [neg_one_mul] at h
  unfold scale
  rw [h]
  by_cases hi : i = 0
  · subst i
    simp [delta, frameExponent]
    ring
  · simp [delta, hi]

private noncomputable def curvatureCoefficient (i j k l : Fin 5) : ℝ :=
  -delta i 0 * gamma j k l + delta j 0 * gamma i k l +
    ∑ a, (gamma j k a * gamma i a l - gamma i k a * gamma j a l -
      beta i j a * gamma a k l)

private lemma curvature_eq (x : Point) (i j k l : Fin 5) :
    curvature x i j k l = scale x ^ 2 * curvatureCoefficient i j k l := by
  unfold curvature
  rw [connection_direction, connection_direction]
  simp only [curvatureCoefficient, bracket_eq, connection_eq, sum_five]
  ring

set_option maxHeartbeats 1600000 in
private lemma ricci_zero (x : Point) (j k : Fin 5) : ricci x j k = 0 := by
  simp only [ricci, curvature_eq, ← Finset.mul_sum]
  suffices (∑ i, curvatureCoefficient i j k i) = 0 by rw [this, mul_zero]
  simp only [sum_five, curvatureCoefficient]
  fin_cases j <;> fin_cases k <;>
    norm_num [gamma, beta, delta, exponent, Fin.ext_iff]

private lemma weyl_eq (x : Point) (i j k l : Fin 5) :
    weyl x i j k l = curvature x i j k l := by
  simp [weyl, schouten, scalar, ricci_zero]

private lemma schouten_zero (x : Point) (i j : Fin 5) : schouten x i j = 0 := by
  simp [schouten, scalar, ricci_zero]

private lemma codazzi (x : Point) (i j k : Fin 5) :
    schoutenDerivative x i j k = schoutenDerivative x j i k := by
  simp [schoutenDerivative, schouten_zero, direction]

set_option maxHeartbeats 1600000 in
private lemma nullity_zero (x v : Point)
    (h : ∀ i j k, ∑ l, weyl x i j k l * v l = 0) : v = 0 := by
  funext l
  change v l = 0
  have hs : scale x ≠ 0 := (scale_pos x).ne'
  fin_cases l
  · have hz := h 0 1 1
    simp only [weyl_eq, curvature_eq, sum_five, curvatureCoefficient] at hz
    norm_num [gamma, beta, delta, exponent, Fin.ext_iff] at hz
    exact hz.resolve_left hs
  · have hz := h 1 0 0
    simp only [weyl_eq, curvature_eq, sum_five, curvatureCoefficient] at hz
    norm_num [gamma, beta, delta, exponent, Fin.ext_iff] at hz
    exact hz.resolve_left hs
  · have hz := h 2 0 0
    simp only [weyl_eq, curvature_eq, sum_five, curvatureCoefficient] at hz
    norm_num [gamma, beta, delta, exponent, Fin.ext_iff] at hz
    exact hz.resolve_left hs
  · have hz := h 3 0 0
    simp only [weyl_eq, curvature_eq, sum_five, curvatureCoefficient] at hz
    norm_num [gamma, beta, delta, exponent, Fin.ext_iff] at hz
    exact hz.resolve_left hs
  · have hz := h 4 0 0
    simp only [weyl_eq, curvature_eq, sum_five, curvatureCoefficient] at hz
    norm_num [gamma, beta, delta, exponent, Fin.ext_iff] at hz
    exact hz.resolve_left hs

private lemma frame_span (x v : Point) :
    (∑ i, (weight x i * v i) • frame x i) = v := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frame]
  rw [Finset.sum_eq_single k]
  · simp only [delta, eq_self, if_true, mul_one]
    calc
      _ = (weight x k * Real.exp (-frameExponent k * x 0)) * v k := by ring
      _ = v k := by rw [mul_weight_inv, one_mul]
  · intro i _ hi
    simp [delta, hi]
  · simp

private lemma const_of_radial_zero (f : Point → ℝ) (hf : Differentiable ℝ f)
    (h : ∀ x i j k, ∑ l, weyl x i j k l * direction x l f = 0) :
    ∀ x y, f x = f y := by
  have hzero (x : Point) := nullity_zero x (fun i => direction x i f) (h x)
  have hderiv (x : Point) : fderiv ℝ f x = 0 := by
    ext v
    rw [← frame_span x v, map_sum]
    simp only [map_smul, zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi : direction x i f = 0 := congrFun (hzero x) i
    change (weight x i * v i) • direction x i f = 0
    rw [hi, smul_zero]
  exact is_const_of_fderiv_eq_zero hf hderiv

theorem OMA.solution : type_of% @OMA.S_mo_459602.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ricci_zero, codazzi, nullity_zero, const_of_radial_zero⟩
  · intro i n
    unfold weight
    fun_prop
  · intro x u hu
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hc
      exact hu (funext hc)
    unfold metric
    calc
      0 < weight x i ^ 2 * u i * u i := by
        have hw : 0 < weight x i := Real.exp_pos _
        have hv : 0 < u i ^ 2 := sq_pos_of_ne_zero hi
        simpa only [pow_two, mul_assoc] using
          (mul_pos (pow_pos hw 2) hv)
      _ ≤ ∑ j, weight x j ^ 2 * u j * u j := by
        refine Finset.single_le_sum (f := fun j => weight x j ^ 2 * u j * u j)
          (fun j _ => ?_) (Finset.mem_univ i)
        rw [mul_assoc, ← pow_two]
        positivity
  · intro x u v
    simp only [metric, sum_five, innerWarp, outerWarp]
    have h3 : weight x 3 = weight x 2 := by norm_num [weight, frameExponent, exponent, Fin.ext_iff]
    have h4 : weight x 4 = weight x 2 := by norm_num [weight, frameExponent, exponent, Fin.ext_iff]
    rw [h3, h4]
    ring
  · intro x
    exact ⟨Real.exp_pos _, Real.exp_pos _⟩
  · refine ⟨0, fun _ => 1, ?_, ?_⟩ <;>
      simp only [innerWarp, outerWarp, weight, ne_eq, Real.exp_eq_exp] <;>
      norm_num [frameExponent, exponent, Fin.ext_iff]
  · intro x i j
    unfold metric
    by_cases hij : i = j
    · subst j
      rw [Finset.sum_eq_single i]
      · simp only [frame, delta, eq_self, if_true, mul_one]
        calc
          _ = (weight x i * Real.exp (-frameExponent i * x 0)) ^ 2 := by ring
          _ = 1 := by rw [mul_weight_inv, one_pow]
      · intro k _ hk
        simp [frame, delta, Ne.symm hk]
      · simp
    · rw [show delta i j = 0 by simp [delta, hij]]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i = k
      · subst k
        simp [frame, delta, Ne.symm hij]
      · simp [frame, delta, hik]
