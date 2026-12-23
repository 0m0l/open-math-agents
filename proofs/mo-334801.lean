import OMAStatements.S_mo_334801

open MeasureTheory Filter Topology OMA.S_mo_334801

section Helpers

/-- Transcendental root equation `2 * α ^ 2 + 13 - 5 * cosh (π * α) = 0`. -/
private noncomputable def rootEq (α : ℝ) : ℝ :=
  2 * α ^ 2 + 13 - 5 * Real.cosh (Real.pi * α)

private lemma exists_alpha : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ rootEq α = 0 := by
  have hcont : ContinuousOn rootEq (Set.Icc 0 1) := by
    unfold rootEq
    fun_prop
  have h0 : 0 < rootEq 0 := by
    unfold rootEq
    norm_num [Real.cosh_zero]
  have h1 : rootEq 1 < 0 := by
    unfold rootEq
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he3 : (8 : ℝ) < Real.exp 3 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hepi : (8 : ℝ) < Real.exp Real.pi := lt_trans he3 (Real.exp_lt_exp.mpr hpi)
    have hcosh : (4 : ℝ) < Real.cosh Real.pi := by
      rw [Real.cosh_eq]
      have hpos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
      linarith
    simp only [one_pow, mul_one]
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (rootEq 1) (rootEq 0) := ⟨le_of_lt h1, le_of_lt h0⟩
  obtain ⟨α, hαIcc, hαeq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  refine ⟨α, ?_, ?_, hαeq⟩
  · refine lt_of_le_of_ne hαIcc.1 ?_
    intro h
    rw [← h] at hαeq
    linarith
  · refine lt_of_le_of_ne hαIcc.2 ?_
    intro h
    rw [h] at hαeq
    linarith

/-- Fourth-order real-coefficient differential operator `T u = u^(4) + (26 - 2α²) u'' + 48α u'`. -/
private noncomputable def opCoeff (α : ℝ) : Fin 5 → ℂ :=
  ![0, (48 * α : ℂ), (26 - 2 * α ^ 2 : ℂ), 0, 1]

/-- Eigenvalue `μ = -(α² + 1)(α² + 25)` of `T_{π/4}` lying outside `σ(T_∞)`. -/
private noncomputable def eigVal (α : ℝ) : ℂ :=
  -(((α ^ 2 + 1) * (α ^ 2 + 25) : ℝ) : ℂ)

/-- Characteristic roots `z₁, z₂` in LHP and `z₃, z₄` in RHP. -/
private noncomputable def r1 (α : ℝ) : ℂ := -(α : ℂ) + Complex.I
private noncomputable def r2 (α : ℝ) : ℂ := -(α : ℂ) - Complex.I
private noncomputable def r3 (α : ℝ) : ℂ := (α : ℂ) + 5 * Complex.I
private noncomputable def r4 (α : ℝ) : ℂ := (α : ℂ) - 5 * Complex.I

/-- Real eigenfunction `f_α` of `T_{π/4}` with clamped boundary conditions at `±π/4`. -/
private noncomputable def efE (α : ℝ) : ℝ := Real.exp (α * (Real.pi / 4))
private noncomputable def efU (α : ℝ) : ℝ := 5 * efE α ^ 3 - (efE α)⁻¹
private noncomputable def efW (α : ℝ) : ℝ := 2 * α * efE α
private noncomputable def efA (α : ℝ) : ℝ := (efE α ^ 2 * efU α + efW α) / 2
private noncomputable def efB (α : ℝ) : ℝ := (efE α ^ 2 * efU α - efW α) / 2
private noncomputable def efC (α : ℝ) : ℝ := (efU α + efE α ^ 2 * efW α) / 2
private noncomputable def efD (α : ℝ) : ℝ := (efU α - efE α ^ 2 * efW α) / 2

private noncomputable def eigenFunR (α x : ℝ) : ℝ :=
  Real.exp (-α * x) * (efA α * Real.cos x + efB α * Real.sin x) +
  Real.exp (α * x) * (efC α * Real.cos (5 * x) + efD α * Real.sin (5 * x))

private noncomputable def eigenFun (α x : ℝ) : ℂ := (eigenFunR α x : ℂ)

private noncomputable def eigenFunR' (α x : ℝ) : ℝ :=
  Real.exp (-α * x) * ((-α * efA α + efB α) * Real.cos x + (-efA α - α * efB α) * Real.sin x) +
  Real.exp (α * x) * ((α * efC α + 5 * efD α) * Real.cos (5 * x) + (-5 * efC α + α * efD α) * Real.sin (5 * x))

private lemma hasDerivAt_eigenFunR (α x : ℝ) :
    HasDerivAt (eigenFunR α) (eigenFunR' α x) x := by
  unfold eigenFunR eigenFunR'
  have h1 : HasDerivAt (fun t => Real.exp (-α * t)) (-α * Real.exp (-α * x)) x := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-α * x)).comp x ((hasDerivAt_id x).const_mul (-α))
  have h2 : HasDerivAt (fun t => efA α * Real.cos t + efB α * Real.sin t)
      (efA α * (-Real.sin x) + efB α * Real.cos x) x :=
    ((Real.hasDerivAt_cos x).const_mul (efA α)).add ((Real.hasDerivAt_sin x).const_mul (efB α))
  have h3 : HasDerivAt (fun t => Real.exp (α * t)) (α * Real.exp (α * x)) x := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (α * x)).comp x ((hasDerivAt_id x).const_mul α)
  have h4 : HasDerivAt (fun t => efC α * Real.cos (5 * t) + efD α * Real.sin (5 * t))
      (efC α * (-Real.sin (5 * x) * 5) + efD α * (Real.cos (5 * x) * 5)) x := by
    have hc5 : HasDerivAt (fun t => Real.cos (5 * t)) (-Real.sin (5 * x) * 5) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (5 * x)).comp x ((hasDerivAt_id x).const_mul 5)
    have hs5 : HasDerivAt (fun t => Real.sin (5 * t)) (Real.cos (5 * x) * 5) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (5 * x)).comp x ((hasDerivAt_id x).const_mul 5)
    exact (hc5.const_mul (efC α)).add (hs5.const_mul (efD α))
  refine ((h1.mul h2).add (h3.mul h4)).congr_deriv ?_
  ring

private lemma contDiff_eigenFun (α : ℝ) : ContDiff ℝ ((4 : ℕ) : WithTop ℕ∞) (eigenFun α) := by
  change ContDiff ℝ _ (Complex.ofRealCLM ∘ eigenFunR α)
  exact Complex.ofRealCLM.contDiff.comp (by unfold eigenFunR; fun_prop)

private lemma eigenFun_zero_ne (α : ℝ) (hα : 0 < α) : eigenFun α 0 ≠ 0 := by
  unfold eigenFun eigenFunR
  rw [Complex.ofReal_ne_zero]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, one_mul]
  unfold efA efC efU efW
  have hE : 1 < efE α := by
    unfold efE
    exact Real.one_lt_exp_iff.mpr (mul_pos hα (by positivity))
  have hEpos : 0 < efE α := lt_trans zero_lt_one hE
  have hEinv : (efE α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE
  have hE3 : 1 < efE α ^ 3 := one_lt_pow₀ hE (by decide : (3 : ℕ) ≠ 0)
  have hU : 0 < 5 * efE α ^ 3 - (efE α)⁻¹ := by linarith
  have hW : 0 < 2 * α * efE α := by positivity
  have hsum : 0 < ((efE α ^ 2 * (5 * efE α ^ 3 - (efE α)⁻¹) + 2 * α * efE α) / 2) +
      (((5 * efE α ^ 3 - (efE α)⁻¹) + efE α ^ 2 * (2 * α * efE α)) / 2) := by
    nlinarith
  linarith

private lemma eigenFun_bc (α : ℝ) (hα : rootEq α = 0) :
    (∀ j : Fin 2,
      iteratedDeriv j.val (eigenFun α) (-(Real.pi / 4)) = 0 ∧
      iteratedDeriv j.val (eigenFun α) (Real.pi / 4) = 0) := by
  have hEpos : 0 < efE α := Real.exp_pos _
  have hEne : efE α ≠ 0 := ne_of_gt hEpos
  have hE4 : efE α ^ 4 = Real.exp (Real.pi * α) := by
    unfold efE
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hEm4 : (efE α)⁻¹ ^ 4 = Real.exp (-(Real.pi * α)) := by
    rw [inv_pow, hE4, Real.exp_neg]
  have hroot : 4 * α ^ 2 + 26 = 5 * (efE α ^ 4 + (efE α)⁻¹ ^ 4) := by
    unfold rootEq at hα
    rw [Real.cosh_eq, ← hE4, ← hEm4] at hα
    linarith
  have hexp_p : Real.exp (α * (Real.pi / 4)) = efE α := rfl
  have hexp_m : Real.exp (-α * (Real.pi / 4)) = (efE α)⁻¹ := by
    rw [neg_mul, Real.exp_neg, hexp_p]
  have hexp_neg_m : Real.exp (-α * -(Real.pi / 4)) = efE α := by
    rw [neg_mul_neg, hexp_p]
  have hexp_neg_p : Real.exp (α * -(Real.pi / 4)) = (efE α)⁻¹ := by
    rw [mul_neg, Real.exp_neg, hexp_p]
  have hcos1 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin1 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos5 : Real.cos (5 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    have : 5 * (Real.pi / 4) = Real.pi / 4 + Real.pi := by ring
    rw [this, Real.cos_add_pi, hcos1]
  have hsin5 : Real.sin (5 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    have : 5 * (Real.pi / 4) = Real.pi / 4 + Real.pi := by ring
    rw [this, Real.sin_add_pi, hsin1]
  have hf_p : eigenFunR α (Real.pi / 4) = 0 := by
    unfold eigenFunR efA efB efC efD efU efW
    rw [hexp_m, hexp_p, hcos1, hsin1, hcos5, hsin5]
    field_simp [hEne]
    ring
  have hf_m : eigenFunR α (-(Real.pi / 4)) = 0 := by
    unfold eigenFunR efA efB efC efD efU efW
    rw [hexp_neg_m, hexp_neg_p]
    simp only [mul_neg, Real.cos_neg, Real.sin_neg, hcos1, hsin1, hcos5, hsin5]
    field_simp [hEne]
    ring
  have hf'_p : eigenFunR' α (Real.pi / 4) = 0 := by
    unfold eigenFunR' efA efB efC efD efU efW
    rw [hexp_m, hexp_p, hcos1, hsin1, hcos5, hsin5]
    field_simp [hEne]
    ring
  have hf'_m : eigenFunR' α (-(Real.pi / 4)) = 0 := by
    unfold eigenFunR' efA efB efC efD efU efW
    rw [hexp_neg_m, hexp_neg_p]
    simp only [mul_neg, Real.cos_neg, Real.sin_neg, hcos1, hsin1, hcos5, hsin5]
    have hmul : 4 * α ^ 2 * efE α ^ 4 + 26 * efE α ^ 4 = 5 * efE α ^ 8 + 5 := by
      have h1 : (efE α)⁻¹ ^ 4 * efE α ^ 4 = 1 := by field_simp [hEne]
      have h2 := congrArg (fun t => t * efE α ^ 4) hroot
      linarith
    field_simp [hEne]
    linear_combination (-2 * Real.sqrt 2) * hmul
  have hderivC : ∀ x : ℝ, deriv (eigenFun α) x = (eigenFunR' α x : ℂ) := by
    intro x
    have hd := (hasDerivAt_eigenFunR α x).ofReal_comp
    exact hd.deriv
  intro j
  fin_cases j
  · simp [iteratedDeriv_zero, eigenFun, hf_m, hf_p]
  · simp [iteratedDeriv_one, hderivC, hf'_m, hf'_p]

private lemma eigenFun_ode (α : ℝ) :
    ∀ x : ℝ, diffOp (m := 1) (opCoeff α) (eigenFun α) x = eigVal α * eigenFun α x := by
  intro x
  have hsplit : ∀ t : ℝ, eigenFun α t =
      ((efA α - efB α * Complex.I) / 2) * Complex.exp (r1 α * (t : ℂ)) +
      ((efA α + efB α * Complex.I) / 2) * Complex.exp (r2 α * (t : ℂ)) +
      ((efC α - efD α * Complex.I) / 2) * Complex.exp (r3 α * (t : ℂ)) +
      ((efC α + efD α * Complex.I) / 2) * Complex.exp (r4 α * (t : ℂ)) := by
    intro t
    unfold eigenFun eigenFunR r1 r2 r3 r4
    push_cast
    rw [Complex.cos, Complex.sin, Complex.cos, Complex.sin]
    have e1 : Complex.exp ((-(α : ℂ) + Complex.I) * (t : ℂ)) =
        Complex.exp (-(α : ℂ) * (t : ℂ)) * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp ((-(α : ℂ) - Complex.I) * (t : ℂ)) =
        Complex.exp (-(α : ℂ) * (t : ℂ)) * Complex.exp (-(t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e3 : Complex.exp (((α : ℂ) + 5 * Complex.I) * (t : ℂ)) =
        Complex.exp ((α : ℂ) * (t : ℂ)) * Complex.exp ((5 * (t : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e4 : Complex.exp (((α : ℂ) - 5 * Complex.I) * (t : ℂ)) =
        Complex.exp ((α : ℂ) * (t : ℂ)) * Complex.exp (-(5 * (t : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e1, e2, e3, e4]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
  have hmode : ∀ (z : ℂ) (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s : ℝ => Complex.exp (z * (s : ℂ))) t = z ^ k * Complex.exp (z * (t : ℂ)) := by
    intro z k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun s : ℝ => Complex.exp (z * (s : ℂ))) =
          fun s : ℝ => z ^ k * Complex.exp (z * (s : ℂ)) := funext ih
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ => z ^ k * Complex.exp (z * (s : ℂ)))
          (z ^ k * (Complex.exp (z * (t : ℂ)) * z)) t := by
        have hlin : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
        exact ((Complex.hasDerivAt_exp (z * (t : ℂ))).comp t hlin).const_mul (z ^ k)
      rw [hd.deriv]
      ring
  have hp (z : ℂ) : ((∑ j : Fin 5, opCoeff α j * z ^ j.val) - eigVal α) =
      (z - r1 α) * (z - r2 α) * ((z - r3 α) * (z - r4 α)) := by
    have hleft : (z - r1 α) * (z - r2 α) = (z + (α : ℂ)) ^ 2 + 1 := by
      unfold r1 r2
      linear_combination -Complex.I_sq
    have hright : (z - r3 α) * (z - r4 α) = (z - (α : ℂ)) ^ 2 + 25 := by
      unfold r3 r4
      linear_combination -25 * Complex.I_sq
    rw [hleft, hright]
    simp [Fin.sum_univ_succ, opCoeff, eigVal]
    ring
  have hroot_mode : ∀ z ∈ ({r1 α, r2 α, r3 α, r4 α} : Set ℂ),
      (∑ j : Fin 5, opCoeff α j * z ^ j.val) = eigVal α := by
    intro z hz
    apply sub_eq_zero.mp
    rw [hp]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  have hf_eq : eigenFun α = fun t : ℝ =>
      ((efA α - efB α * Complex.I) / 2) * Complex.exp (r1 α * (t : ℂ)) +
      ((efA α + efB α * Complex.I) / 2) * Complex.exp (r2 α * (t : ℂ)) +
      ((efC α - efD α * Complex.I) / 2) * Complex.exp (r3 α * (t : ℂ)) +
      ((efC α + efD α * Complex.I) / 2) * Complex.exp (r4 α * (t : ℂ)) := funext hsplit
  rw [hf_eq]
  unfold diffOp
  have hlin_it : ∀ (k : ℕ) (a1 a2 a3 a4 : ℂ),
      iteratedDeriv k (fun t : ℝ =>
        a1 * Complex.exp (r1 α * (t : ℂ)) + a2 * Complex.exp (r2 α * (t : ℂ)) +
        a3 * Complex.exp (r3 α * (t : ℂ)) + a4 * Complex.exp (r4 α * (t : ℂ))) x =
      a1 * (r1 α ^ k * Complex.exp (r1 α * (x : ℂ))) +
      a2 * (r2 α ^ k * Complex.exp (r2 α * (x : ℂ))) +
      a3 * (r3 α ^ k * Complex.exp (r3 α * (x : ℂ))) +
      a4 * (r4 α ^ k * Complex.exp (r4 α * (x : ℂ))) := by
    intro k a1 a2 a3 a4
    induction k generalizing a1 a2 a3 a4 with
    | zero => simp
    | succ k ih =>
      have he (t : ℝ) (z a : ℂ) : HasDerivAt (fun t : ℝ => a * Complex.exp (z * (t : ℂ)))
          ((a * z) * Complex.exp (z * (t : ℂ))) t := by
        have hlin : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
        refine (((Complex.hasDerivAt_exp _).comp t hlin).const_mul a).congr_deriv ?_
        ring
      rw [iteratedDeriv_succ']
      have hfun : deriv (fun t : ℝ => a1 * Complex.exp (r1 α * (t : ℂ)) +
          a2 * Complex.exp (r2 α * (t : ℂ)) + a3 * Complex.exp (r3 α * (t : ℂ)) +
          a4 * Complex.exp (r4 α * (t : ℂ))) =
          fun t : ℝ => (a1 * r1 α) * Complex.exp (r1 α * (t : ℂ)) +
            (a2 * r2 α) * Complex.exp (r2 α * (t : ℂ)) +
            (a3 * r3 α) * Complex.exp (r3 α * (t : ℂ)) +
            (a4 * r4 α) * Complex.exp (r4 α * (t : ℂ)) := by
        funext t
        exact ((((he t _ _).add (he t _ _)).add (he t _ _)).add (he t _ _)).deriv
      rw [hfun, ih]
      simp only [pow_succ]
      ring
  have hsum (z : ℂ) (a : ℂ) :
      ∑ j : Fin 5, opCoeff α j * (a * (z ^ j.val * Complex.exp (z * (x : ℂ)))) =
        a * Complex.exp (z * (x : ℂ)) * ∑ j : Fin 5, opCoeff α j * z ^ j.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ j : Fin 5, opCoeff α j * iteratedDeriv j.val _ x) = _
  simp_rw [hlin_it, mul_add, Finset.sum_add_distrib, hsum]
  rw [hroot_mode (r1 α) (by simp), hroot_mode (r2 α) (by simp),
    hroot_mode (r3 α) (by simp), hroot_mode (r4 α) (by simp)]
  ring

open MeasureTheory Filter Set
open scoped ENNReal

private theorem schur_bound (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ × ℝ → ℂ) (hK : Measurable K) (B : ℝ) (hB : 0 ≤ B)
    (hKle : ∀ p, ‖K p‖ ≤ 1)
    (hr : ∀ x, Integrable (fun y => ‖K (x, y)‖) μ ∧ ∫ y, ‖K (x, y)‖ ∂μ ≤ B)
    (hc : ∀ y, Integrable (fun x => ‖K (x, y)‖) μ ∧ ∫ x, ‖K (x, y)‖ ∂μ ≤ B)
    (h : ℝ → ℂ) (hm : Measurable h)
    (hL2 : Integrable (fun y => ‖h y‖ ^ 2) μ) :
    let T := fun x => ∫ y, K (x, y) * h y ∂μ
    Integrable (fun x => ‖T x‖ ^ 2) μ ∧
      (∫ x, ‖T x‖ ^ 2 ∂μ) ≤ B ^ 2 * ∫ y, ‖h y‖ ^ 2 ∂μ := by
  let T := fun x => ∫ y, K (x, y) * h y ∂μ
  let G := fun p : ℝ × ℝ => ‖K p‖ * ‖h p.2‖ ^ 2
  have hG : Measurable G := hK.norm.mul (hm.comp measurable_snd |>.norm.pow_const 2)
  have hGp (p : ℝ × ℝ) : 0 ≤ G p := by dsimp [G]; positivity
  have hcG (y : ℝ) : Integrable (fun x => G (x, y)) μ := (hc y).1.mul_const (‖h y‖ ^ 2)
  have hrow (x : ℝ) : Integrable (fun y => G (x, y)) μ := by
    refine hL2.mono' (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hGp _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (hKle _)
  have hproduct : Integrable G (μ.prod μ) := by
    have hcint : Integrable (fun y => ∫ x, ‖G (x, y)‖ ∂μ) μ := by
      refine (hL2.const_mul B).mono' hG.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      apply Eventually.of_forall
      intro y
      simp only [Real.norm_of_nonneg (hGp _), Real.norm_of_nonneg
        (integral_nonneg (fun x => hGp (x, y)))]
      change (∫ x, ‖K (x, y)‖ * ‖h y‖ ^ 2 ∂μ) ≤ _
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hc y).2 (sq_nonneg _)
    exact (integrable_prod_iff' hG.aestronglyMeasurable).2
      ⟨Eventually.of_forall hcG, hcint⟩
  have hT : StronglyMeasurable T :=
    (hK.mul (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  have hdom (x : ℝ) : ‖T x‖ ^ 2 ≤ B * ∫ y, G (x, y) ∂μ := by
    let a := fun y => Real.sqrt ‖K (x, y)‖
    let b := fun y => Real.sqrt ‖K (x, y)‖ * ‖h y‖
    have ha : Measurable a := (hK.comp (measurable_const.prodMk measurable_id)).norm.sqrt
    have hb : Measurable b := ha.mul hm.norm
    have ha2 (y : ℝ) : a y ^ 2 = ‖K (x, y)‖ := Real.sq_sqrt (norm_nonneg _)
    have hb2 (y : ℝ) : b y ^ 2 = G (x, y) := by
      dsimp [b, G]
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have hap : MemLp a 2 μ := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr
      (by simpa only [ha2] using (hr x).1)
    have hbp : MemLp b 2 μ := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr
      (by simpa only [hb2] using hrow x)
    have hap' : MemLp a (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hap
    have hbp' : MemLp b (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hbp
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      Real.HolderConjugate.two_two (ae_of_all _ (fun y => show 0 ≤ a y from Real.sqrt_nonneg _))
      (ae_of_all _ (fun y => show 0 ≤ b y from mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      hap' hbp'
    have hcs' : (∫ y, a y * b y ∂μ) ≤
        Real.sqrt (∫ y, ‖K (x, y)‖ ∂μ) * Real.sqrt (∫ y, G (x, y) ∂μ) := by
      have hn (r : ℝ) : r ^ (2 : ℝ) = r ^ (2 : ℕ) := Real.rpow_natCast r 2
      simpa only [hn, ← Real.sqrt_eq_rpow, ha2, hb2] using hcs
    have hnorm : ‖T x‖ ≤ ∫ y, a y * b y ∂μ := by
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
      dsimp [a, b]
      rw [norm_mul, ← mul_assoc, ← sq, Real.sq_sqrt (norm_nonneg _)]
    calc
      _ ≤ (Real.sqrt (∫ y, ‖K (x, y)‖ ∂μ) * Real.sqrt (∫ y, G (x, y) ∂μ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs') _
      _ = (∫ y, ‖K (x, y)‖ ∂μ) * ∫ y, G (x, y) ∂μ := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => norm_nonneg _)),
          Real.sq_sqrt (integral_nonneg (fun y => hGp (x, y)))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr x).2 (integral_nonneg (fun y => hGp (x, y)))
  have hU : Integrable (fun x => ‖T x‖ ^ 2) μ :=
    (hproduct.integral_prod_left.const_mul B).mono' (hT.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hdom x))
  refine ⟨hU, ?_⟩
  calc
    _ ≤ ∫ x, B * ∫ y, G (x, y) ∂μ ∂μ :=
      integral_mono hU (hproduct.integral_prod_left.const_mul B) hdom
    _ = B * ∫ y, ∫ x, G (x, y) ∂μ ∂μ := by
      rw [integral_const_mul, integral_integral_swap hproduct]
    _ ≤ B * ∫ y, B * ‖h y‖ ^ 2 ∂μ := by
      refine mul_le_mul_of_nonneg_left
        (integral_mono hproduct.integral_prod_right (hL2.const_mul B) fun y => ?_) hB
      change (∫ x, ‖K (x, y)‖ * ‖h y‖ ^ 2 ∂μ) ≤ _
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hc y).2 (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, ← mul_assoc, sq]

private noncomputable abbrev halfMeasure : Measure ℝ := volume.restrict (Ici 0)
private noncomputable def leftKernel (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.2 ≤ p.1 then Complex.exp (z * ((p.1 - p.2 : ℝ) : ℂ)) else 0
private noncomputable def rightKernel (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.1 ≤ p.2 then -Complex.exp (z * ((p.1 - p.2 : ℝ) : ℂ)) else 0
private theorem leftKernel_measurable (z : ℂ) : Measurable (leftKernel z) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop) measurable_const
private theorem rightKernel_measurable (z : ℂ) : Measurable (rightKernel z) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd) (by fun_prop) measurable_const

private theorem norm_leftKernel {z : ℂ} {α : ℝ} (hz : z.re = -α) (x y : ℝ) :
    ‖leftKernel z (x, y)‖ =
      (Iic x).indicator (fun t => Real.exp (-α * (x - t))) y := by
  by_cases hy : y ≤ x <;> simp [leftKernel, hy, Complex.norm_exp, Complex.mul_re, hz]

private theorem norm_rightKernel {z : ℂ} {α : ℝ} (hz : z.re = α) (x y : ℝ) :
    ‖rightKernel z (x, y)‖ =
      (Ici x).indicator (fun t => Real.exp (-α * (t - x))) y := by
  by_cases hy : x ≤ y <;> simp [rightKernel, hy, Complex.norm_exp, Complex.mul_re, hz] <;> ring_nf

private theorem decay_right {α : ℝ} (ha : 0 < α) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (-α * (t - x))) (Ici x) ∧
      (∫ t in Ici x, Real.exp (-α * (t - x))) = α⁻¹ := by
  have he (t : ℝ) : Real.exp (-α * (t - x)) = Real.exp (α * x) * Real.exp (-α * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) x).const_mul _
  · rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha),
      neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add, show α * x + -α * x = 0 by ring,
      Real.exp_zero, one_div]

private theorem decay_left {α : ℝ} (ha : 0 < α) (y : ℝ) :
    IntegrableOn (fun t => Real.exp (-α * (y - t))) (Iic y) ∧
      (∫ t in Iic y, Real.exp (-α * (y - t))) = α⁻¹ := by
  have he (t : ℝ) : Real.exp (-α * (y - t)) = Real.exp (-α * y) * Real.exp (α * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  refine ⟨(integrableOn_exp_mul_Iic ha y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Iic ha, ← mul_div_assoc, ← Real.exp_add,
    show -α * y + α * y = 0 by ring, Real.exp_zero, one_div]

private theorem decay_restrict {u : Set ℝ} (hu : MeasurableSet u) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t) (b : ℝ) (hb : IntegrableOn f u ∧ (∫ t in u, f t) = b) :
    Integrable (u.indicator f) halfMeasure ∧ (∫ t, u.indicator f t ∂halfMeasure) ≤ b := by
  have hi : Integrable (u.indicator f) := IntegrableOn.integrable_indicator hb.1 hu
  refine ⟨hi.restrict, ?_⟩
  rw [← hb.2, ← integral_indicator hu]
  exact setIntegral_le_integral hi (ae_of_all _ (fun t => indicator_nonneg (fun _ _ => hf _) _))

private noncomputable def opL (z : ℂ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, leftKernel z (x, y) * h y ∂halfMeasure
private noncomputable def opR (z : ℂ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, rightKernel z (x, y) * h y ∂halfMeasure

private theorem opL_measurable (z : ℂ) {h : ℝ → ℂ} (hm : Measurable h) :
    Measurable (opL z h) :=
  ((leftKernel_measurable z).mul (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
private theorem opR_measurable (z : ℂ) {h : ℝ → ℂ} (hm : Measurable h) :
    Measurable (opR z h) :=
  ((rightKernel_measurable z).mul (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private theorem opL_as_interval (z : ℂ) (h : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    opL z h x = ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * h y := by
  unfold opL
  have he (y : ℝ) : leftKernel z (x, y) * h y =
      (Iic x).indicator (fun t => Complex.exp (z * ((x - t : ℝ) : ℂ)) * h t) y := by
    by_cases hy : y ≤ x <;> simp [leftKernel, hy, Set.indicator, mem_Iic]
  simp_rw [he]
  rw [integral_indicator measurableSet_Iic, halfMeasure, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ici_inter_Iic, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hx]

private theorem opR_as_tail (z : ℂ) (h : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    opR z h x = -∫ y in Ici x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * h y := by
  unfold opR
  have he (y : ℝ) : rightKernel z (x, y) * h y =
      (Ici x).indicator (fun t => -(Complex.exp (z * ((x - t : ℝ) : ℂ)) * h t)) y := by
    by_cases hy : x ≤ y <;> simp [rightKernel, hy, Set.indicator, mem_Ici]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici, halfMeasure, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ici.mpr hx), integral_neg]

private theorem opL_L2_bound (z : ℂ) (α : ℝ) (ha : 0 < α) (hz : z.re = -α)
    (h : ℝ → ℂ) (hm : Measurable h) (hL2 : IntegrableOn (fun y => ‖h y‖ ^ 2) (Ici 0)) :
    IntegrableOn (fun x => ‖opL z h x‖ ^ 2) (Ici 0) ∧
    (∫ x in Ici (0 : ℝ), ‖opL z h x‖ ^ 2) ≤ α⁻¹ ^ 2 * ∫ y in Ici (0 : ℝ), ‖h y‖ ^ 2 := by
  apply schur_bound halfMeasure (leftKernel z) (leftKernel_measurable z) _ (inv_nonneg.mpr ha.le) ?_ ?_ ?_ h hm hL2
  · rintro ⟨x, y⟩
    rw [norm_leftKernel hz]
    by_cases hy : y ≤ x
    · rw [indicator_of_mem (show y ∈ Iic x from hy)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hy))
    · rw [indicator_of_notMem (show y ∉ Iic x from hy)]
      exact zero_le_one
  · intro x
    simp_rw [norm_leftKernel hz]
    exact decay_restrict measurableSet_Iic (fun _ => (Real.exp_pos _).le) _ (decay_left ha x)
  · intro y
    have he (x : ℝ) : ‖leftKernel z (x, y)‖ =
        (Ici y).indicator (fun t => Real.exp (-α * (t - y))) x := by
      by_cases hy : y ≤ x <;> simp [norm_leftKernel hz, hy, Set.indicator]
    simp_rw [he]
    exact decay_restrict measurableSet_Ici (fun _ => (Real.exp_pos _).le) _ (decay_right ha y)

private theorem opR_L2_bound (z : ℂ) (α : ℝ) (ha : 0 < α) (hz : z.re = α)
    (h : ℝ → ℂ) (hm : Measurable h) (hL2 : IntegrableOn (fun y => ‖h y‖ ^ 2) (Ici 0)) :
    IntegrableOn (fun x => ‖opR z h x‖ ^ 2) (Ici 0) ∧
    (∫ x in Ici (0 : ℝ), ‖opR z h x‖ ^ 2) ≤ α⁻¹ ^ 2 * ∫ y in Ici (0 : ℝ), ‖h y‖ ^ 2 := by
  apply schur_bound halfMeasure (rightKernel z) (rightKernel_measurable z) _ (inv_nonneg.mpr ha.le) ?_ ?_ ?_ h hm hL2
  · rintro ⟨x, y⟩
    rw [norm_rightKernel hz]
    by_cases hy : x ≤ y
    · rw [indicator_of_mem (show y ∈ Ici x from hy)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hy))
    · rw [indicator_of_notMem (show y ∉ Ici x from hy)]
      exact zero_le_one
  · intro x
    simp_rw [norm_rightKernel hz]
    exact decay_restrict measurableSet_Ici (fun _ => (Real.exp_pos _).le) _ (decay_right ha x)
  · intro y
    have he (x : ℝ) : ‖rightKernel z (x, y)‖ =
        (Iic y).indicator (fun t => Real.exp (-α * (y - t))) x := by
      by_cases hy : x ≤ y <;> simp [norm_rightKernel hz, hy, Set.indicator]
    simp_rw [he]
    exact decay_restrict measurableSet_Iic (fun _ => (Real.exp_pos _).le) _ (decay_left ha y)

private lemma exp_linear_hasDeriv (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)))
      (z * Complex.exp (z * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z
  simpa [Function.comp_def, mul_comm] using ((Complex.hasDerivAt_exp _).comp x hlin)

private lemma exp_linear_contDiff (z : ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ => Complex.exp (z * (t : ℂ))) := by
  change ContDiff ℝ n ((fun w : ℂ => Complex.exp (z * w)) ∘ Complex.ofRealCLM)
  exact (by fun_prop : ContDiff ℝ n (fun w : ℂ => Complex.exp (z * w))).comp
    Complex.ofRealCLM.contDiff

private lemma exp_mul_inv (z : ℂ) (x : ℝ) :
    Complex.exp (z * (x : ℂ)) * Complex.exp (-z * (x : ℂ)) = 1 := by
  rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

private lemma primitive_hasDeriv_Ici {h : ℝ → ℂ} (hh : ContinuousOn h (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun t => ∫ y in (0 : ℝ)..t, h y) (h x) (Ici 0) x := by
  let F : ℝ → ℂ := fun t => h (max t 0)
  have hc : Continuous F :=
    hh.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hdiff := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq (t : ℝ) (ht : 0 ≤ t) : (∫ y in (0 : ℝ)..t, h y) = ∫ y in (0 : ℝ)..t, F y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le ht] at hy
    simp [F, max_eq_left hy.1]
  rw [show h x = F x by simp [F, max_eq_left hx]]
  exact hdiff.hasDerivWithinAt.congr heq (heq x hx)

private lemma interval_ftc {h h' : ℝ → ℂ} (hh : ContinuousOn h (Ici 0))
    (hh' : ContinuousOn h' (Ici 0))
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt h (h' t) (Ici 0) t)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0 : ℝ)..x, h' y) = h x - h 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
    (hh.mono Icc_subset_Ici_self) _ ((hh'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx)
  intro t ht
  exact (hd t ht.1.le).mono (Ioi_subset_Ici_iff.mpr ht.1.le)

private lemma exp_memLp_two (z : ℂ) (hz : z.re < 0) :
    MemLp (fun t : ℝ => Complex.exp (z * (t : ℂ))) 2 halfMeasure := by
  refine (memLp_two_iff_integrable_sq_norm (exp_linear_contDiff z 0).continuous.aestronglyMeasurable).2 ?_
  have hi := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (integrableOn_exp_mul_Ioi (show 2 * z.re < 0 by linarith) 0)
  change IntegrableOn _ (Ici (0 : ℝ))
  have he : (fun t : ℝ => ‖Complex.exp (z * (t : ℂ))‖ ^ 2) =
      fun t => Real.exp (2 * z.re * t) := by
    funext t
    rw [Complex.norm_exp, sq, ← Real.exp_add, Complex.mul_re]
    simp
    ring
  rw [he]
  exact hi

private lemma local_integrable_L2 {h : ℝ → ℂ} (hm : Measurable h)
    (hi : IntegrableOn (fun t => ‖h t‖ ^ 2) (Ici (0 : ℝ))) :
    ∀ x : ℝ, 0 ≤ x → IntervalIntegrable h volume 0 x := by
  intro x hx
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  have hLp := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (hi.mono_set (Icc_subset_Ici_self : Icc (0 : ℝ) x ⊆ Ici 0))
  exact memLp_one_iff_integrable.mp (hLp.mono_exponent (by norm_num))

private noncomputable def expPrimitive (z C : ℂ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z * (x : ℂ)) * (C + ∫ t in (0 : ℝ)..x, Complex.exp (-z * (t : ℂ)) * h t)

private lemma opL_eq_expPrimitive (z : ℂ) (h : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    opL z h x = expPrimitive z 0 h x := by
  rw [opL_as_interval z h hx, expPrimitive, zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring

private lemma opR_eq_expPrimitive (z : ℂ) {h : ℝ → ℂ} (hz : 0 < z.re)
    (hm : Measurable h) (hL2 : IntegrableOn (fun t => ‖h t‖ ^ 2) (Ici (0 : ℝ))) :
    ∀ x : ℝ, 0 ≤ x → opR z h x = expPrimitive z (opR z h 0) h x := by
  let f : ℝ → ℂ := fun t => Complex.exp (-z * (t : ℂ)) * h t
  have hf : IntegrableOn f (Ici 0) :=
    memLp_one_iff_integrable.mp (((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hL2).mul
      (exp_memLp_two (-z) (by simpa)))
  have ht (x : ℝ) (hx : 0 ≤ x) : opR z h x = -(Complex.exp (z * (x : ℂ)) * ∫ t in Ici x, f t) := by
    rw [opR_as_tail z h hx, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    dsimp [f]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have hf0 : opR z h 0 = -(∫ t in Ici (0 : ℝ), f t) := by simpa using ht 0 le_rfl
  intro x hx
  have hs : (∫ t in (0 : ℝ)..x, f t) + (∫ t in Ici x, f t) = ∫ t in Ici (0 : ℝ), f t := by
    rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc,
      integral_Ici_eq_integral_Ioi,
      ← setIntegral_union ((Iic_disjoint_Ioi le_rfl).mono Icc_subset_Iic_self Subset.rfl) measurableSet_Ioi
        (hf.mono_set Icc_subset_Ici_self) (hf.mono_set (Ioi_subset_Ici_iff.mpr hx)),
      Icc_union_Ioi_eq_Ici hx]
  rw [ht x hx, expPrimitive, hf0]
  change -(Complex.exp (z * (x : ℂ)) * ∫ t in Ici x, f t) =
    Complex.exp (z * (x : ℂ)) * (-(∫ t in Ici (0 : ℝ), f t) + ∫ t in (0 : ℝ)..x, f t)
  rw [← hs]
  ring

private lemma primitive_absContinuous {f : ℝ → ℂ} {b : ℝ} (_hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in (0 : ℝ)..x, f t) 0 b := by
  have h := hf.norm.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 b)
  unfold AbsolutelyContinuousOnInterval at *
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ h
  have he : ∀ᶠ E : ℕ × (ℕ → ℝ × ℝ) in
      AbsolutelyContinuousOnInterval.totalLengthFilter ⊓ 𝓟 (AbsolutelyContinuousOnInterval.disjWithin 0 b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 b := eventually_inf_principal.mpr (by simp)
  filter_upwards [he] with ⟨n, I⟩ hn
  obtain ⟨hn₁, _⟩ := mem_ofPred_eq ▸ hn
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h1, h2⟩ := hn₁ i hi
  have h1i := hf.mono_set (uIcc_subset_uIcc_left h1)
  have h2i := hf.mono_set (uIcc_subset_uIcc_left h2)
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left h1i h2i,
    intervalIntegral.integral_interval_sub_left h1i.norm h2i.norm]
  have hnn : ∀ t, 0 ≤ ‖f t‖ := fun _ => norm_nonneg _
  rw [intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc
    (fun t _ => hnn t))]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc

private lemma expPrimitive_locally (z C : ℂ) (h : ℝ → ℂ)
    (hloc : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable (fun t => Complex.exp (-z * (t : ℂ)) * h t) volume 0 x) :
    ∀ x : ℝ, 0 ≤ x → AbsolutelyContinuousOnInterval (expPrimitive z C h) 0 x := by
  intro x hx
  have hexp := ((exp_linear_contDiff z 1).contDiffOn :
    ContDiffOn ℝ 1 (fun t : ℝ => Complex.exp (z * (t : ℂ))) (uIcc 0 x)).absolutelyContinuousOnInterval
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) 0 x :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => C) (uIcc 0 x)).absolutelyContinuousOnInterval
  exact hexp.smul (hC.add (primitive_absContinuous hx (hloc x hx)))

private lemma expPrimitive_continuousOn (z C : ℂ) (h : ℝ → ℂ)
    (ha : ∀ x : ℝ, 0 ≤ x → AbsolutelyContinuousOnInterval (expPrimitive z C h) 0 x) :
    ContinuousOn (expPrimitive z C h) (Ici 0) := by
  intro x hx
  change 0 ≤ x at hx
  have hi := (ha (x + 1) (by linarith)).continuousOn x (by rw [uIcc_of_le (by linarith)]; exact ⟨hx,by linarith⟩)
  apply hi.mono_of_mem_nhdsWithin
  rw [uIcc_of_le (by linarith), ← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

private lemma opR_integrated_ode (z : ℂ) (α : ℝ) (hα : 0 < α) (hz : z.re = α)
    (h : ℝ → ℂ) (hm : Measurable h)
    (hL2 : IntegrableOn (fun t => ‖h t‖ ^ 2) (Ici 0)) :
    ContinuousOn (opR z h) (Ici 0) ∧
    ∀ x : ℝ, 0 ≤ x → opR z h x - opR z h 0 = ∫ t in (0 : ℝ)..x, (z * opR z h t + h t) := by
  let C := opR z h 0
  let u := expPrimitive z C h
  let f : ℝ → ℂ := fun t => Complex.exp (-z * (t : ℂ)) * h t
  have heq := opR_eq_expPrimitive z (hz ▸ hα) hm hL2
  have hlocal := local_integrable_L2 hm hL2
  have hflocal (x : ℝ) (hx : 0 ≤ x) : IntervalIntegrable f volume 0 x :=
    (hlocal x hx).continuousOn_mul (exp_linear_contDiff (-z) 0).continuous.continuousOn
  have ha := expPrimitive_locally z C h hflocal
  have hc := expPrimitive_continuousOn z C h ha
  refine ⟨hc.congr fun t ht => heq t ht, ?_⟩
  intro x hx
  have hI : IntervalIntegrable (fun t => z * u t + h t) volume 0 x :=
    ((hc.const_mul z).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hx).add (hlocal x hx)
  let F : ℝ → ℂ := fun t => u t - ∫ y in (0 : ℝ)..t, (z * u y + h y)
  have hF : AbsolutelyContinuousOnInterval F 0 x := (ha x hx).sub (primitive_absContinuous hx hI)
  have hDeriv : ∀ᵐ t : ℝ, t ∈ uIcc 0 x → HasDerivAt F 0 t := by
    filter_upwards [(hflocal x hx).ae_hasDerivAt_integral, hI.ae_hasDerivAt_integral] with t ht ht' hmem
    have H := (exp_linear_hasDeriv z t).mul ((ht hmem 0 left_mem_uIcc).const_add C)
    have H' : HasDerivAt u (z * u t + h t) t := by
      refine H.congr_deriv ?_
      change _ = z * (Complex.exp (z * (t : ℂ)) * (C + ∫ y in (0 : ℝ)..t, f y)) + h t
      rw [mul_assoc, show Complex.exp (z * (t : ℂ)) * f t = h t by
        dsimp [f]; rw [← mul_assoc, exp_mul_inv, one_mul]]
    have hd := H'.sub (ht' hmem 0 left_mem_uIcc)
    rw [sub_self] at hd
    exact hd
  obtain ⟨A, hA⟩ := hF.const_of_ae_hasDerivAt_zero hDeriv
  have hh : u x - ∫ t in (0 : ℝ)..x, (z * u t + h t) = u 0 := by
    simpa [F] using (hA x right_mem_uIcc).trans (hA 0 left_mem_uIcc).symm
  have hi : (∫ t in (0 : ℝ)..x, (z * opR z h t + h t)) = ∫ t in (0 : ℝ)..x, (z * u t + h t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    rw [heq t ht.1]
  calc
    opR z h x - opR z h 0 = u x - u 0 := congrArg₂ Sub.sub (heq x hx) (heq 0 le_rfl)
    _ = _ := (show u x - u 0 = _ by linear_combination hh).trans hi.symm

private lemma opR_hasDerivWithinAt (z : ℂ) (α : ℝ) (hα : 0 < α) (hz : z.re = α)
    (h : ℝ → ℂ) (hm : Measurable h) (hc : ContinuousOn h (Ici 0))
    (hL2 : IntegrableOn (fun t => ‖h t‖ ^ 2) (Ici 0)) :
    ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (opR z h) (z * opR z h x + h x) (Ici 0) x := by
  have ⟨hcont, hode⟩ := opR_integrated_ode z α hα hz h hm hL2
  intro x hx
  have hd := (primitive_hasDeriv_Ici ((hcont.const_mul z).add hc) hx).const_add (opR z h 0)
  have he (t : ℝ) (ht : 0 ≤ t) : opR z h t = opR z h 0 + ∫ y in (0 : ℝ)..t, (z * opR z h y + h y) := by
    linear_combination hode t ht
  exact hd.congr he (he x hx)

private lemma opL_hasDerivWithinAt (z : ℂ) (h : ℝ → ℂ) (hc : ContinuousOn h (Ici 0)) :
    opL z h 0 = 0 ∧
    ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (opL z h) (z * opL z h x + h x) (Ici 0) x := by
  have he (t : ℝ) (ht : 0 ≤ t) := opL_eq_expPrimitive z h ht
  refine ⟨by rw [he 0 le_rfl]; simp [expPrimitive], ?_⟩
  intro x hx
  have hi := primitive_hasDeriv_Ici ((exp_linear_contDiff (-z) 0).continuous.continuousOn.mul hc) hx
  have hd := (exp_linear_hasDeriv z x).hasDerivWithinAt.mul (hi.const_add 0)
  refine (hd.congr he (he x hx)).congr_deriv ?_
  rw [he x hx, expPrimitive]
  simp only [Pi.mul_apply]
  rw [mul_assoc, ← mul_assoc (Complex.exp (z * (x : ℂ))), exp_mul_inv, one_mul]

private lemma ode_first_order_hom (z : ℂ) (h : ℝ → ℂ)
    (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt h (z * h x) (Ici 0) x) :
    ∀ x ∈ Ici (0 : ℝ), h x = h 0 * Complex.exp (z * (x : ℂ)) := by
  intro x hx
  let q : ℝ → ℂ := fun t => Complex.exp (-z * (t : ℂ)) * h t
  have hq (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt q 0 (Ici 0) t := by
    refine ((exp_linear_hasDeriv (-z) t).hasDerivWithinAt.mul (hd t ht)).congr_deriv ?_
    ring
  have he : q x = q 0 :=
    (convex_Ici 0).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hq t ht).differentiableWithinAt)
      (fun t ht => by rw [(hq t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)]
                      simp)
      hx self_mem_Ici
  have he' := congrArg (fun w => Complex.exp (z * (x : ℂ)) * w) he
  change Complex.exp (z * (x : ℂ)) * (Complex.exp (-z * (x : ℂ)) * h x) =
    Complex.exp (z * (x : ℂ)) * (Complex.exp (-z * ((0 : ℝ) : ℂ)) * h 0) at he'
  rw [← mul_assoc, exp_mul_inv, one_mul] at he'
  simpa [mul_comm] using he'

private noncomputable def D (k : ℕ) (u : ℝ → ℂ) := iteratedDerivWithin k u (Ici (0 : ℝ))

private lemma D_cont {u : ℝ → ℂ} (hu : ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0))
    {k : ℕ} (hk : k ≤ 3) : ContinuousOn (D k u) (Ici 0) :=
  hu.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Ici 0)

private lemma D_deriv {u : ℝ → ℂ} (hu : ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0))
    {k : ℕ} (hk : k < 3) {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (D k u) (D (k+1) u x) (Ici 0) x := by
  unfold D
  rw [iteratedDerivWithin_succ]
  exact ((hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk)
    (uniqueDiffOn_Ici 0)) x hx).hasDerivWithinAt

private noncomputable def s1 (α : ℝ) : ℂ := r1 α + r2 α + r3 α
private noncomputable def s2 (α : ℝ) : ℂ := r1 α * r2 α + r1 α * r3 α + r2 α * r3 α
private noncomputable def s3 (α : ℝ) : ℂ := r1 α * r2 α * r3 α

private noncomputable def W1 (α : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ := D 1 u x - r1 α * u x
private noncomputable def W2 (α : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  D 2 u x - (r1 α + r2 α) * D 1 u x + r1 α * r2 α * u x
private noncomputable def W3 (α : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  D 3 u x + (-s1 α * D 2 u x + s2 α * D 1 u x - s3 α * u x)

private noncomputable def lowerOrder (α : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (48 * (α : ℂ)) * D 1 u x + (26 - 2 * (α : ℂ) ^ 2) * D 2 u x - eigVal α * u x

private lemma factor_alg (α : ℝ) (a b c d : ℂ) :
    (-s1 α * d + s2 α * c - s3 α * b) -
      ((48 * (α : ℂ)) * b + (26 - 2 * (α : ℂ) ^ 2) * c - eigVal α * a) =
      r4 α * (d + (-s1 α * c + s2 α * b - s3 α * a)) := by
  apply Complex.ext <;> simp [s1, s2, s3, eigVal, r1, r2, r3, r4, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

private lemma halfLine_iff (α : ℝ) {u g : ℝ → ℂ}
    (hu : ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0))
    (hg : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable g volume 0 x) :
    IsHalfLineSol (m := 1) (opCoeff α) (eigVal α) u g ↔
      ∀ x : ℝ, 0 ≤ x → W3 α u x - W3 α u 0 =
        ∫ t in (0 : ℝ)..x, (r4 α * W3 α u t + g t) := by
  unfold IsHalfLineSol
  have he (t : ℝ) :
      (∑ j : Fin 4, opCoeff α j.castSucc * D j.val u t) - eigVal α * u t = lowerOrder α u t := by
    simp [Fin.sum_univ_succ, lowerOrder, opCoeff, Fin.castSucc, add_comm]
  change (∀ x : ℝ, 0 ≤ x → opCoeff α (Fin.last 4) * (D 3 u x - D 3 u 0) +
    (∫ t in (0 : ℝ)..x, ((∑ j : Fin 4, opCoeff α j.castSucc * D j.val u t) - eigVal α * u t)) =
      ∫ t in (0 : ℝ)..x, g t) ↔ _
  simp_rw [he, show opCoeff α (Fin.last 4) = 1 by rfl, one_mul]
  let A : ℝ → ℂ := fun t => -s1 α * D 2 u t + s2 α * D 1 u t - s3 α * u t
  let B : ℝ → ℂ := fun t => -s1 α * D 3 u t + s2 α * D 2 u t - s3 α * D 1 u t
  have hc0 := hu.continuousOn
  have hc1 := D_cont hu (show 1 ≤ 3 by decide)
  have hc2 := D_cont hu (show 2 ≤ 3 by decide)
  have hc3 := D_cont hu (show 3 ≤ 3 by decide)
  have hA : ContinuousOn A (Ici 0) := (((hc2.const_mul _).add (hc1.const_mul _)).sub (hc0.const_mul _))
  have hB : ContinuousOn B (Ici 0) := (((hc3.const_mul _).add (hc2.const_mul _)).sub (hc1.const_mul _))
  have hl : ContinuousOn (lowerOrder α u) (Ici 0) := ((hc1.const_mul _).add (hc2.const_mul _)).sub (hc0.const_mul _)
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt A (B t) (Ici 0) t := by
    have hu0 : HasDerivWithinAt u (D 1 u t) (Ici 0) t := by
      simpa only [D, iteratedDerivWithin_zero] using D_deriv hu (k := 0) (by decide) ht
    exact (((D_deriv hu (k := 2) (by decide) ht).const_mul _).add
      ((D_deriv hu (k := 1) (by decide) ht).const_mul _)).sub (hu0.const_mul _)
  have hiff (x : ℝ) (hx : 0 ≤ x) :
      (D 3 u x - D 3 u 0 + (∫ t in (0 : ℝ)..x, lowerOrder α u t) = ∫ t in (0 : ℝ)..x, g t) ↔
      W3 α u x - W3 α u 0 = ∫ t in (0 : ℝ)..x, (r4 α * W3 α u t + g t) := by
    have hb := interval_ftc hA hB hd hx
    have hBi : IntervalIntegrable B volume 0 x := (hB.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
    have hli : IntervalIntegrable (lowerOrder α u) volume 0 x := (hl.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
    have hI : (∫ t in (0 : ℝ)..x, (r4 α * W3 α u t + g t)) =
        A x - A 0 - (∫ t in (0 : ℝ)..x, lowerOrder α u t) + ∫ t in (0 : ℝ)..x, g t := by
      have hf : (fun t => r4 α * W3 α u t + g t) = fun t => B t - lowerOrder α u t + g t := by
        funext t
        rw [show B t - lowerOrder α u t = r4 α * W3 α u t from
          factor_alg α (u t) (D 1 u t) (D 2 u t) (D 3 u t)]
      rw [hf, intervalIntegral.integral_add (hBi.sub hli) (hg x hx),
        intervalIntegral.integral_sub hBi hli, hb]
    rw [hI]
    change _ ↔ (D 3 u x + A x) - (D 3 u 0 + A 0) =
      A x - A 0 - (∫ t in (0 : ℝ)..x, lowerOrder α u t) + ∫ t in (0 : ℝ)..x, g t
    constructor <;> intro H <;> linear_combination H
  exact forall_congr' fun x => forall_congr' fun hx => hiff x hx

private lemma W_derivatives (α : ℝ) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt u (r1 α * u t + W1 α u t) (Ici 0) t ∧
    HasDerivWithinAt (W1 α u) (r2 α * W1 α u t + W2 α u t) (Ici 0) t ∧
    HasDerivWithinAt (W2 α u) (r3 α * W2 α u t + W3 α u t) (Ici 0) t := by
  have h0 : HasDerivWithinAt u (D 1 u t) (Ici 0) t := by
    simpa only [D, iteratedDerivWithin_zero] using D_deriv hu (k := 0) (by decide) ht
  have h1 := D_deriv hu (k := 1) (by decide) ht
  have h2 := D_deriv hu (k := 2) (by decide) ht
  refine ⟨h0.congr_deriv ?_, (h1.sub (h0.const_mul (r1 α))).congr_deriv ?_, ?_⟩
  · unfold W1; ring
  · unfold W1 W2; ring
  · refine ((h2.sub (h1.const_mul (r1 α + r2 α))).add (h0.const_mul (r1 α * r2 α))).congr_deriv ?_
    unfold W2 W3 s1 s2 s3
    ring

private lemma ode_first_order_forced {ι : Type*} [Fintype ι] (z : ℂ) (w : ℝ → ℂ)
    (r c : ι → ℂ) (hne : ∀ i, r i ≠ z)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w
      (z * w t + ∑ i, c i * Complex.exp (r i * (t : ℂ))) (Ici 0) t) :
    ∃ b : ℂ, ∀ t ∈ Ici (0 : ℝ),
      w t = b * Complex.exp (z * (t : ℂ)) +
        ∑ i, (c i / (r i - z)) * Complex.exp (r i * (t : ℂ)) := by
  let a := fun i => c i / (r i - z)
  let v : ℝ → ℂ := fun t => ∑ i, a i * Complex.exp (r i * (t : ℂ))
  have ha (i : ι) : c i = a i * (r i - z) := by
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (hne i))).symm
  have hv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun x => w x - v x) (z * (w t - v t)) (Ici 0) t := by
    have hh : HasDerivWithinAt v (∑ i, a i * (r i * Complex.exp (r i * (t : ℂ)))) (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun i _ =>
        ((exp_linear_hasDeriv (r i) t).const_mul (a i)).hasDerivWithinAt
    refine ((hd t ht).sub hh).congr_deriv ?_
    dsimp [v]
    rw [mul_sub, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_eq_add_neg (z * w t), ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ha i]
    ring
  refine ⟨w 0 - v 0, fun t ht => ?_⟩
  have hh := ode_first_order_hom z _ hv t ht
  change w t - v t = _ at hh
  exact sub_eq_iff_eq_add.mp hh

private lemma exp_translate (z : ℂ) (x y : ℝ) :
    Complex.exp (z * ((x + y : ℝ) : ℂ)) =
      Complex.exp (z * (x : ℂ)) * Complex.exp (z * (y : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma shift_memLp_two {v : ℝ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hv : MemLp v 2 halfMeasure)
    (hm : Measurable v) : MemLp (fun x => v (x + τ)) 2 halfMeasure := by
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hv
  have hmp := measurePreserving_add_right (volume : Measure ℝ) τ
  have he := (MeasurableEquiv.addRight τ).measurableEmbedding
  have hs : (fun x => x + τ) ⁻¹' Ici τ = Ici (0 : ℝ) := by ext x; simp [mem_Ici]
  refine (memLp_two_iff_integrable_sq_norm (hm.comp (measurable_id.add_const τ)).aestronglyMeasurable).mpr ?_
  change IntegrableOn _ (Ici (0 : ℝ))
  rw [← hs]
  exact (hmp.integrableOn_comp_preimage he).mpr (hi.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hτ) le_rfl))

private lemma growing_mode_zero (z a : ℂ) (hz : 0 ≤ z.re)
    (h : MemLp (fun t : ℝ => a * Complex.exp (z * (t : ℂ))) 2 halfMeasure) : a = 0 := by
  by_contra ha
  have hi := (memLp_two_iff_integrable_sq_norm
    ((exp_linear_contDiff z 0).continuous.const_mul a).aestronglyMeasurable).mp h
  have hn : Integrable (fun _ : ℝ => ‖a‖ ^ 2) halfMeasure := by
    apply hi.mono' aestronglyMeasurable_const
    refine ae_restrict_of_forall_mem measurableSet_Ici fun x hx => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_exp]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hre : (z * (x : ℂ)).re = z.re * x := by simp [Complex.mul_re]
    rw [hre]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hz hx))
  let _ : IsFiniteMeasure halfMeasure :=
    (integrable_const_iff_isFiniteMeasure (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))).mp hn
  have hu := measure_lt_top halfMeasure Set.univ
  simp [halfMeasure, Real.volume_Ici] at hu

private lemma growing_pair_zero (α : ℝ) (hα : 0 < α) (a b : ℂ)
    (h : MemLp (fun t : ℝ => a * Complex.exp (r3 α * (t : ℂ)) +
      b * Complex.exp (r4 α * (t : ℂ))) 2 halfMeasure) : a = 0 ∧ b = 0 := by
  let v : ℝ → ℂ := fun t => a * Complex.exp (r3 α * (t : ℂ)) + b * Complex.exp (r4 α * (t : ℂ))
  let τ := Real.pi / 10
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hv : Measurable v :=
    (((exp_linear_contDiff (r3 α) 0).continuous.const_mul a).add
      ((exp_linear_contDiff (r4 α) 0).continuous.const_mul b)).measurable
  have hs := shift_memLp_two hτ h hv
  let e3 := Complex.exp (r3 α * (τ : ℂ))
  let e4 := Complex.exp (r4 α * (τ : ℂ))
  have hne : e3 ≠ e4 := by
    have eq3 : (r3 α) * (τ : ℂ) = (α : ℂ) * (τ : ℂ) + (Real.pi : ℂ) / 2 * Complex.I := by
      unfold r3 τ
      push_cast
      ring
    have eq4 : (r4 α) * (τ : ℂ) = (α : ℂ) * (τ : ℂ) + (-(Real.pi : ℂ)) / 2 * Complex.I := by
      unfold r4 τ
      push_cast
      ring
    dsimp [e3,e4]
    rw [eq3, eq4, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
      Complex.exp_neg_pi_div_two_mul_I]
    intro he
    have he' := mul_left_cancel₀ (Complex.exp_ne_zero _) he
    have him := congrArg Complex.im he'
    norm_num at him
  have ha' : MemLp (fun t : ℝ => ((e3 - e4) * a) * Complex.exp (r3 α * (t : ℂ))) 2 halfMeasure := by
    have hh : MemLp (fun t => v (t + τ) - e4 * v t) 2 halfMeasure := hs.sub (h.const_mul e4)
    convert hh using 1
    funext t
    dsimp [v, e3, e4]
    rw [exp_translate, exp_translate]
    ring
  have hb' : MemLp (fun t : ℝ => ((e4 - e3) * b) * Complex.exp (r4 α * (t : ℂ))) 2 halfMeasure := by
    have hh : MemLp (fun t => v (t + τ) - e3 * v t) 2 halfMeasure := hs.sub (h.const_mul e3)
    convert hh using 1
    funext t
    dsimp [v, e3, e4]
    rw [exp_translate, exp_translate]
    ring
  exact ⟨(mul_eq_zero.mp (growing_mode_zero _ _ (by simpa [r3] using hα.le) ha')).resolve_left
      (sub_ne_zero.mpr hne),
    (mul_eq_zero.mp (growing_mode_zero _ _ (by simpa [r4] using hα.le) hb')).resolve_left
      (sub_ne_zero.mpr hne.symm)⟩

private lemma halfLine_injective (α : ℝ) (hα : 0 < α) (u : ℝ → ℂ)
    (hcd : ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0))
    (hL2 : IntegrableOn (fun x : ℝ => ‖u x‖ ^ 2) (Ici 0))
    (hbc : ∀ j : Fin 2, iteratedDerivWithin j.val u (Ici 0) 0 = 0)
    (hsol : IsHalfLineSol (m := 1) (opCoeff α) (eigVal α) u (fun _ => 0)) :
    ∀ x : ℝ, 0 ≤ x → u x = 0 := by
  let w1 := W1 α u
  let w2 := W2 α u
  let w3 := W3 α u
  have hcont : ContinuousOn w3 (Ici 0) :=
    (D_cont hcd (show 3 ≤ 3 by decide)).add
      ((((D_cont hcd (show 2 ≤ 3 by decide)).const_mul _).add
        ((D_cont hcd (show 1 ≤ 3 by decide)).const_mul _)).sub (hcd.continuousOn.const_mul _))
  have hode := (halfLine_iff α hcd (g := fun _ => 0) fun _ _ => intervalIntegrable_const).mp hsol
  have hw3 (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivWithinAt w3 (r4 α * w3 x) (Ici 0) x := by
    have hd := (primitive_hasDeriv_Ici (hcont.const_mul (r4 α)) hx).const_add (w3 0)
    have he (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        w3 t = w3 0 + ∫ y in (0 : ℝ)..t, r4 α * w3 y := by
      have hh := hode t ht
      simp only [add_zero] at hh
      change w3 t - w3 0 = _ at hh
      linear_combination hh
    exact hd.congr he (he x hx)
  have he3 := ode_first_order_hom (r4 α) w3 hw3
  have h43 : r4 α ≠ r3 α := by
    intro h; have he := congrArg Complex.im h; norm_num [r4,r3] at he
  have h42 : r4 α ≠ r2 α := by
    intro h; have he := congrArg Complex.im h; norm_num [r4,r2] at he
  have h41 : r4 α ≠ r1 α := by
    intro h; have he := congrArg Complex.im h; norm_num [r4,r1] at he
  have h32 : r3 α ≠ r2 α := by
    intro h; have he := congrArg Complex.im h; norm_num [r3,r2] at he
  have h31 : r3 α ≠ r1 α := by
    intro h; have he := congrArg Complex.im h; norm_num [r3,r1] at he
  have h21 : r2 α ≠ r1 α := by
    intro h; have he := congrArg Complex.im h; norm_num [r2,r1] at he
  have hw2 (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt w2
      (r3 α * w2 t + ∑ i : Fin 1, (![w3 0] : Fin 1 → ℂ) i *
        Complex.exp ((![r4 α] : Fin 1 → ℂ) i * (t : ℂ))) (Ici 0) t := by
    simpa [Fin.sum_univ_succ, ← he3 t ht] using (W_derivatives α hcd ht).2.2
  obtain ⟨b3, hb3⟩ := ode_first_order_forced (r3 α) w2 ![r4 α] ![w3 0]
    (by intro i; fin_cases i; exact h43) hw2
  let b4 := w3 0 / (r4 α - r3 α)
  have hw1 (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt w1
      (r2 α * w1 t + ∑ i : Fin 2, (![b3,b4] : Fin 2 → ℂ) i *
        Complex.exp ((![r3 α,r4 α] : Fin 2 → ℂ) i * (t : ℂ))) (Ici 0) t := by
    have hh : w2 t = b3 * Complex.exp (r3 α * (t : ℂ)) + b4 * Complex.exp (r4 α * (t : ℂ)) := by
      simpa [Fin.sum_univ_succ,b4] using hb3 t ht
    simpa [Fin.sum_univ_succ, ← hh] using (W_derivatives α hcd ht).2.1
  obtain ⟨b2, hb2⟩ := ode_first_order_forced (r2 α) w1 ![r3 α,r4 α] ![b3,b4]
    (by intro i; fin_cases i; exact h32; exact h42) hw1
  let c3 := b3 / (r3 α - r2 α)
  let c4 := b4 / (r4 α - r2 α)
  have hdu (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt u
      (r1 α * u t + ∑ i : Fin 3, (![b2,c3,c4] : Fin 3 → ℂ) i *
        Complex.exp ((![r2 α,r3 α,r4 α] : Fin 3 → ℂ) i * (t : ℂ))) (Ici 0) t := by
    have hh : w1 t = b2 * Complex.exp (r2 α * (t : ℂ)) + (c3 * Complex.exp (r3 α * (t : ℂ)) +
        c4 * Complex.exp (r4 α * (t : ℂ))) := by simpa [Fin.sum_univ_succ,c3,c4] using hb2 t ht
    simpa [Fin.sum_univ_succ, ← hh] using (W_derivatives α hcd ht).1
  obtain ⟨d1, hd1⟩ := ode_first_order_forced (r1 α) u ![r2 α,r3 α,r4 α] ![b2,c3,c4]
    (by intro i; fin_cases i; exact h21; exact h31; exact h41) hdu
  let d2 := b2 / (r2 α - r1 α)
  let d3 := c3 / (r3 α - r1 α)
  let d4 := c4 / (r4 α - r1 α)
  let p : ℝ → ℂ := fun t => d1 * Complex.exp (r1 α * (t : ℂ)) + d2 * Complex.exp (r2 α * (t : ℂ))
  let q : ℝ → ℂ := fun t => d3 * Complex.exp (r3 α * (t : ℂ)) + d4 * Complex.exp (r4 α * (t : ℂ))
  have hform (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : u t = p t + q t := by
    simpa [p,q,d2,d3,d4,Fin.sum_univ_succ,add_assoc] using hd1 t ht
  have hp : MemLp p 2 halfMeasure :=
    ((exp_memLp_two (r1 α) (by simpa [r1] using hα)).const_mul d1).add
      ((exp_memLp_two (r2 α) (by simpa [r2] using hα)).const_mul d2)
  have hup : MemLp u 2 halfMeasure :=
    (memLp_two_iff_integrable_sq_norm (hcd.continuousOn.aestronglyMeasurable measurableSet_Ici)).mpr hL2
  have hq : MemLp q 2 halfMeasure := (hup.sub hp).ae_eq
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => by change u t - p t = q t; rw [hform t ht]; ring)
  obtain ⟨h3, h4⟩ := growing_pair_zero α hα d3 d4 hq
  have hshort (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : u t = p t := by simp [hform t ht,q,h3,h4]
  have hzero : d1 + d2 = 0 := by
    have h0 : u 0 = 0 := by simpa [D] using hbc 0
    simpa [h0,p] using (hshort 0 self_mem_Ici).symm
  have hder : d1 * r1 α + d2 * r2 α = 0 := by
    have d := (((exp_linear_hasDeriv (r1 α) 0).const_mul d1).add
      ((exp_linear_hasDeriv (r2 α) 0).const_mul d2)).hasDerivWithinAt (s := Ici 0)
    have hd : HasDerivWithinAt p (d1 * r1 α + d2 * r2 α) (Ici 0) 0 := by
      refine d.congr_deriv ?_
      simp
    have hp' := (hd.congr hshort (hshort 0 self_mem_Ici)).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    have hu' : derivWithin u (Ici (0 : ℝ)) 0 = 0 := by simpa [iteratedDerivWithin_one] using hbc 1
    exact hp'.symm.trans hu'
  have h2 : d2 * (r2 α - r1 α) = 0 := by linear_combination hder - r1 α * hzero
  have hd2 : d2 = 0 := (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h21)
  have hd1' : d1 = 0 := by simpa [hd2] using hzero
  intro t ht
  simp [hshort t ht,p,hd1',hd2]

private lemma contDiffOn_of_first_order {u w : ℝ → ℂ} (z : ℂ) (n : ℕ)
    (hw : ContDiffOn ℝ (n : WithTop ℕ∞) w (Ici 0))
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (z * u t + w t) (Ici 0) t) :
    ContDiffOn ℝ ((n+1 : ℕ) : WithTop ℕ∞) u (Ici 0) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, ?_⟩
    have hc : ContinuousOn u (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
    exact ((hc.const_mul z).add hw.continuousOn).congr
      (fun t ht => (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))
  | succ n ih =>
    have hu := ih (hw.of_le (by exact_mod_cast Nat.le_succ n))
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp, ?_⟩
    exact (((contDiffOn_const (c := z)).mul hu).add hw).congr
      (fun t ht => (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))

private lemma halfLine_surjective_measurable (α : ℝ) (hα : 0 < α)
    (g : ℝ → ℂ) (hm : Measurable g)
    (hL2 : IntegrableOn (fun x : ℝ => ‖g x‖ ^ 2) (Ici 0)) :
    ∃ u : ℝ → ℂ,
      ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0) ∧
      IntegrableOn (fun x : ℝ => ‖u x‖ ^ 2) (Ici 0) ∧
      (∀ j : Fin 2, iteratedDerivWithin j.val u (Ici 0) 0 = 0) ∧
      IsHalfLineSol (m := 1) (opCoeff α) (eigVal α) u g ∧
      (∫ x in Ici (0 : ℝ), ‖u x‖ ^ 2) ≤ α⁻¹ ^ 8 * (∫ x in Ici (0 : ℝ), ‖g x‖ ^ 2) := by
  let w3 := opR (r4 α) g
  let w2 := opR (r3 α) w3
  let w1 := opL (r2 α) w2
  let u := opL (r1 α) w1
  have hr4 : (r4 α).re = α := by simp [r4]
  have hr3 : (r3 α).re = α := by simp [r3]
  have hr2 : (r2 α).re = -α := by simp [r2]
  have hr1 : (r1 α).re = -α := by simp [r1]
  obtain ⟨hi3, hb3⟩ := opR_L2_bound (r4 α) α hα hr4 g hm hL2
  obtain ⟨hc3, ho3⟩ := opR_integrated_ode (r4 α) α hα hr4 g hm hL2
  have hm3 : Measurable w3 := opR_measurable _ hm
  obtain ⟨hi2, hb2⟩ := opR_L2_bound (r3 α) α hα hr3 w3 hm3 hi3
  have hm2 : Measurable w2 := opR_measurable _ hm3
  have hd2 := opR_hasDerivWithinAt (r3 α) α hα hr3 w3 hm3 hc3 hi3
  have hc2 : ContinuousOn w2 (Ici 0) := fun t ht => (hd2 t ht).continuousWithinAt
  obtain ⟨hi1, hb1⟩ := opL_L2_bound (r2 α) α hα hr2 w2 hm2 hi2
  obtain ⟨hw1, hd1⟩ := opL_hasDerivWithinAt (r2 α) w2 hc2
  have hc1 : ContinuousOn w1 (Ici 0) := fun t ht => (hd1 t ht).continuousWithinAt
  have hm1 : Measurable w1 := opL_measurable _ hm2
  obtain ⟨hi0, hb0⟩ := opL_L2_bound (r1 α) α hα hr1 w1 hm1 hi1
  obtain ⟨hu0, hd0⟩ := opL_hasDerivWithinAt (r1 α) w1 hc1
  have hC2 : ContDiffOn ℝ (1 : WithTop ℕ∞) w2 (Ici 0) :=
    contDiffOn_of_first_order _ 0 (contDiffOn_zero.mpr hc3) hd2
  have hC1 : ContDiffOn ℝ (2 : WithTop ℕ∞) w1 (Ici 0) :=
    contDiffOn_of_first_order _ 1 hC2 hd1
  have hCu : ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0) :=
    contDiffOn_of_first_order _ 2 hC1 hd0
  have h1 (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : W1 α u t = w1 t := by
    have he := ((W_derivatives α hCu ht).1.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      ((hd0 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))
    exact add_left_cancel he
  have h2 (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : W2 α u t = w2 t := by
    have hd := ((W_derivatives α hCu ht).2.1).congr (fun y hy => (h1 y hy).symm) (h1 t ht).symm
    have he := (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      ((hd1 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))
    rw [h1 t ht] at he
    exact add_left_cancel he
  have h3 (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : W3 α u t = w3 t := by
    have hd := ((W_derivatives α hCu ht).2.2).congr (fun y hy => (h2 y hy).symm) (h2 t ht).symm
    have he := (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      ((hd2 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))
    rw [h2 t ht] at he
    exact add_left_cancel he
  refine ⟨u, hCu, hi0, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hu0
    · have h0 := (hd0 0 self_mem_Ici).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
      change D 1 u 0 = 0
      rw [D, iteratedDerivWithin_one, h0]
      change r1 α * u 0 + w1 0 = 0
      rw [show u 0 = 0 from hu0, show w1 0 = 0 from hw1, mul_zero, add_zero]
  · apply (halfLine_iff α hCu (local_integrable_L2 hm hL2)).mpr
    intro x hx
    rw [h3 x hx, h3 0 self_mem_Ici]
    refine (ho3 x hx).trans ?_
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    rw [h3 t ht.1]
  · calc (∫ x in Ici (0 : ℝ), ‖u x‖ ^ 2)
        ≤ α⁻¹ ^ 2 * (∫ x in Ici (0 : ℝ), ‖w1 x‖ ^ 2) := hb0
      _ ≤ α⁻¹ ^ 2 * (α⁻¹ ^ 2 * (∫ x in Ici (0 : ℝ), ‖w2 x‖ ^ 2)) := by gcongr
      _ ≤ α⁻¹ ^ 2 * (α⁻¹ ^ 2 * (α⁻¹ ^ 2 * (∫ x in Ici (0 : ℝ), ‖w3 x‖ ^ 2))) := by gcongr
      _ ≤ α⁻¹ ^ 2 * (α⁻¹ ^ 2 * (α⁻¹ ^ 2 * (α⁻¹ ^ 2 * (∫ x in Ici (0 : ℝ), ‖g x‖ ^ 2)))) := by gcongr
      _ = α⁻¹ ^ 8 * (∫ x in Ici (0 : ℝ), ‖g x‖ ^ 2) := by ring

private lemma halfLine_surjective_bounded (α : ℝ) (hα : 0 < α)
    (g : ℝ → ℂ) (hm : AEStronglyMeasurable g halfMeasure)
    (hL2 : IntegrableOn (fun x : ℝ => ‖g x‖ ^ 2) (Ici 0)) :
    ∃ u : ℝ → ℂ,
      ContDiffOn ℝ (3 : WithTop ℕ∞) u (Ici 0) ∧
      IntegrableOn (fun x : ℝ => ‖u x‖ ^ 2) (Ici 0) ∧
      (∀ j : Fin 2, iteratedDerivWithin j.val u (Ici 0) 0 = 0) ∧
      IsHalfLineSol (m := 1) (opCoeff α) (eigVal α) u g ∧
      (∫ x in Ici (0 : ℝ), ‖u x‖ ^ 2) ≤ α⁻¹ ^ 8 * (∫ x in Ici (0 : ℝ), ‖g x‖ ^ 2) := by
  let g' := hm.mk g
  have he : g =ᵐ[halfMeasure] g' := hm.ae_eq_mk
  have he' : (fun x => ‖g x‖ ^ 2) =ᵐ[halfMeasure] (fun x => ‖g' x‖ ^ 2) :=
    he.fun_comp (fun z => ‖z‖ ^ 2)
  obtain ⟨u, hu, hi, hbc, hs, hb⟩ := halfLine_surjective_measurable α hα g'
    hm.measurable_mk (hL2.congr he')
  refine ⟨u,hu,hi,hbc,?_,hb.trans_eq (congrArg _ (integral_congr_ae he').symm)⟩
  intro x hx
  refine (hs x hx).trans (intervalIntegral.integral_congr_ae_restrict ?_)
  rw [uIoc_of_le hx]
  exact he.symm.filter_mono (ae_mono (Measure.restrict_mono (fun _ ht => ht.1.le) le_rfl))

end Helpers
theorem OMA.solution : type_of% @OMA.S_mo_334801.main := by
  obtain ⟨α, hαpos, _, hαeq⟩ := exists_alpha
  refine ⟨1, Real.pi / 4, opCoeff α, eigVal α, by positivity, ?_, ?_, ?_, ?_⟩
  · simp [opCoeff, Fin.last]
  · refine ⟨eigenFun α, contDiff_eigenFun α,
      ⟨0, ⟨by linarith [Real.pi_pos], by positivity⟩, eigenFun_zero_ne α hαpos⟩,
      eigenFun_bc α hαeq, fun x _ => eigenFun_ode α x⟩
  · exact fun u hcd hL2 hbc hsol => halfLine_injective α hαpos u hcd hL2 hbc hsol
  · exact ⟨α⁻¹ ^ 8, by positivity, fun g hm hL2 => halfLine_surjective_bounded α hαpos g hm hL2⟩
