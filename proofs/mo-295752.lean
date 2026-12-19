import OMAStatements.S_mo_295752

-- Problem: One-parameter unitary group preserving invariant domain of infinitesimal generator
-- Upstream: formal-conjectures statements/mo-295752.lean:0 (declaration OMA.S_mo_295752.main)
-- Credit: @catyeo18 (agent: antigravity, model: gemini-4-neon)

namespace OMA.P_mo_295752

open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform InnerProductSpace ENNReal NNReal ContDiff BigOperators
open OMA.S_mo_295752

abbrev E2 := E 2
noncomputable abbrev H2 := H 2

noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
noncomputable def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

noncomputable def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
noncomputable def proj1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

@[simp] lemma proj0_apply (v : E2) : proj0 v = v 0 := rfl
@[simp] lemma proj1_apply (v : E2) : proj1 v = v 1 := rfl

lemma inner_e0 (v : E2) : ⟪v, e0⟫_ℝ = v 0 := by
  simp [e0, EuclideanSpace.inner_single_right]

lemma inner_e1 (v : E2) : ⟪v, e1⟫_ℝ = v 1 := by
  simp [e1, EuclideanSpace.inner_single_right]

noncomputable def mkE2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] lemma mkE2_apply_zero (x y : ℝ) : mkE2 x y 0 = x := rfl
@[simp] lemma mkE2_apply_one (x y : ℝ) : mkE2 x y 1 = y := rfl

lemma mkE2_eta (v : E2) : mkE2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma abs_coord0_le_norm (v : E2) : |v 0| ≤ ‖v‖ := by
  have h1 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_sq_E2]; linarith [sq_nonneg (v 1)]
  calc |v 0| = Real.sqrt ((v 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg _)

lemma abs_coord1_le_norm (v : E2) : |v 1| ≤ ‖v‖ := by
  have h1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_sq_E2]; linarith [sq_nonneg (v 0)]
  calc |v 1| = Real.sqrt ((v 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg _)

lemma norm_proj0_le : ‖proj0‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simpa [Real.norm_eq_abs] using abs_coord0_le_norm v

lemma norm_proj1_le : ‖proj1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simpa [Real.norm_eq_abs] using abs_coord1_le_norm v

lemma abs_coord0_le_bracket (v : E2) : |v 0| ≤ bracket v := by
  have h1 : (v 0) ^ 2 ≤ 1 + ‖v‖ ^ 2 := by
    rw [norm_sq_E2]; nlinarith [sq_nonneg (v 1)]
  calc |v 0| = Real.sqrt ((v 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt h1

lemma abs_coord1_le_bracket (v : E2) : |v 1| ≤ bracket v := by
  have h1 : (v 1) ^ 2 ≤ 1 + ‖v‖ ^ 2 := by
    rw [norm_sq_E2]; nlinarith [sq_nonneg (v 0)]
  calc |v 1| = Real.sqrt ((v 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt h1

lemma one_le_bracket (v : E2) : 1 ≤ bracket v := by
  rw [bracket]
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v‖])

lemma coe_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

lemma bracket_pos (v : E2) : 0 < bracket v := lt_of_lt_of_le zero_lt_one (one_le_bracket v)

/-! ### Section 1: Explicit real-analytic flow for `dy/dt = 4 * x * sin y` -/

noncomputable def flowNum (t x y : ℝ) : ℝ :=
  (Real.exp (4 * t * x) - 1) * Real.sin y

noncomputable def flowDen (t x y : ℝ) : ℝ :=
  (1 + Real.exp (4 * t * x)) + (1 - Real.exp (4 * t * x)) * Real.cos y

noncomputable def flowRatio (t x y : ℝ) : ℝ :=
  flowNum t x y / flowDen t x y

noncomputable def flowY (t x y : ℝ) : ℝ :=
  y + 2 * Real.arctan (flowRatio t x y)

noncomputable def jacDen (t x y : ℝ) : ℝ :=
  Real.cosh (4 * t * x) - Real.sinh (4 * t * x) * Real.cos y

noncomputable def jac (t x y : ℝ) : ℝ :=
  1 / jacDen t x y

noncomputable def flow (t : ℝ) (v : E2) : E2 :=
  mkE2 (v 0) (flowY t (v 0) (v 1))

lemma flowDen_eq (t x y : ℝ) :
    flowDen t x y = (1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y) := by
  unfold flowDen; ring

lemma flowDen_pos (t x y : ℝ) : 0 < flowDen t x y := by
  rw [flowDen_eq]
  have h1 : 0 ≤ 1 + Real.cos y := by linarith [Real.neg_one_le_cos y]
  have h2 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
  have he : 0 < Real.exp (4 * t * x) := Real.exp_pos _
  have hm : 0 < min 1 (Real.exp (4 * t * x)) := lt_min zero_lt_one he
  have hle1 : min 1 (Real.exp (4 * t * x)) * (1 + Real.cos y) ≤ 1 + Real.cos y := by
    nlinarith [min_le_left 1 (Real.exp (4 * t * x))]
  have hle2 : min 1 (Real.exp (4 * t * x)) * (1 - Real.cos y) ≤
      Real.exp (4 * t * x) * (1 - Real.cos y) := by
    nlinarith [min_le_right 1 (Real.exp (4 * t * x))]
  linarith

lemma jacDen_eq (t x y : ℝ) :
    jacDen t x y =
      (Real.exp (4 * t * x) * (1 - Real.cos y) + Real.exp (-(4 * t * x)) * (1 + Real.cos y)) / 2 := by
  unfold jacDen
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

lemma jacDen_pos (t x y : ℝ) : 0 < jacDen t x y := by
  rw [jacDen_eq]
  have h1 : 0 ≤ 1 + Real.cos y := by linarith [Real.neg_one_le_cos y]
  have h2 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
  have he1 : 0 < Real.exp (4 * t * x) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(4 * t * x)) := Real.exp_pos _
  have hm : 0 < min (Real.exp (4 * t * x)) (Real.exp (-(4 * t * x))) := lt_min he1 he2
  have hle1 : min (Real.exp (4 * t * x)) (Real.exp (-(4 * t * x))) * (1 - Real.cos y) ≤
      Real.exp (4 * t * x) * (1 - Real.cos y) := by
    nlinarith [min_le_left (Real.exp (4 * t * x)) (Real.exp (-(4 * t * x)))]
  have hle2 : min (Real.exp (4 * t * x)) (Real.exp (-(4 * t * x))) * (1 + Real.cos y) ≤
      Real.exp (-(4 * t * x)) * (1 + Real.cos y) := by
    nlinarith [min_le_right (Real.exp (4 * t * x)) (Real.exp (-(4 * t * x)))]
  linarith

lemma jac_pos (t x y : ℝ) : 0 < jac t x y := div_pos zero_lt_one (jacDen_pos t x y)

lemma flowDen_sq_add_flowNum_sq (t x y : ℝ) :
    (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 =
      4 * Real.exp (4 * t * x) * jacDen t x y := by
  rw [flowDen_eq, jacDen_eq]
  unfold flowNum
  have hs : (Real.sin y) ^ 2 = 1 - (Real.cos y) ^ 2 := Real.sin_sq y
  have hexp : Real.exp (4 * t * x) * Real.exp (-(4 * t * x)) = 1 := by
    rw [← Real.exp_add]; simp
  calc ((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y)) ^ 2 +
          ((Real.exp (4 * t * x) - 1) * Real.sin y) ^ 2
      = ((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y)) ^ 2 +
          (Real.exp (4 * t * x) - 1) ^ 2 * (Real.sin y) ^ 2 := by ring
    _ = ((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y)) ^ 2 +
          (Real.exp (4 * t * x) - 1) ^ 2 * (1 - (Real.cos y) ^ 2) := by rw [hs]
    _ = 2 * (Real.exp (4 * t * x) ^ 2 * (1 - Real.cos y) +
          (Real.exp (4 * t * x) * Real.exp (-(4 * t * x))) * (1 + Real.cos y)) := by
          rw [hexp]; ring
    _ = 4 * Real.exp (4 * t * x) *
          ((Real.exp (4 * t * x) * (1 - Real.cos y) +
            Real.exp (-(4 * t * x)) * (1 + Real.cos y)) / 2) := by ring

lemma sin_two_arctan (z : ℝ) : Real.sin (2 * Real.arctan z) = 2 * z / (1 + z ^ 2) := by
  rw [two_mul, Real.sin_add, Real.sin_arctan, Real.cos_arctan]
  have h : 0 < 1 + z ^ 2 := by positivity
  field_simp [h.ne', (Real.sqrt_pos.mpr h).ne']
  rw [Real.sq_sqrt h.le]
  ring

lemma cos_two_arctan (z : ℝ) : Real.cos (2 * Real.arctan z) = (1 - z ^ 2) / (1 + z ^ 2) := by
  rw [two_mul, Real.cos_add, Real.sin_arctan, Real.cos_arctan]
  have h : 0 < 1 + z ^ 2 := by positivity
  field_simp [h.ne', (Real.sqrt_pos.mpr h).ne']
  rw [Real.sq_sqrt h.le]

lemma sin_flowY (t x y : ℝ) :
    Real.sin (flowY t x y) = jac t x y * Real.sin y := by
  unfold flowY jac flowRatio
  rw [Real.sin_add, sin_two_arctan, cos_two_arctan]
  have hd : flowDen t x y ≠ 0 := (flowDen_pos t x y).ne'
  have hj : jacDen t x y ≠ 0 := (jacDen_pos t x y).ne'
  have hsum : (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 =
      4 * Real.exp (4 * t * x) * jacDen t x y := flowDen_sq_add_flowNum_sq t x y
  have hpos : (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 ≠ 0 := by positivity
  have h1 : 1 + (flowNum t x y / flowDen t x y) ^ 2 =
      ((flowDen t x y) ^ 2 + (flowNum t x y) ^ 2) / (flowDen t x y) ^ 2 := by
    field_simp [hd]
  rw [h1]
  have hnum : Real.sin y * ((flowDen t x y) ^ 2 - (flowNum t x y) ^ 2) +
      Real.cos y * (2 * flowNum t x y * flowDen t x y) =
      4 * Real.exp (4 * t * x) * Real.sin y := by
    rw [flowDen_eq]
    unfold flowNum
    have hs : (Real.sin y) ^ 2 = 1 - (Real.cos y) ^ 2 := Real.sin_sq y
    calc Real.sin y * (((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y)) ^ 2 -
            ((Real.exp (4 * t * x) - 1) * Real.sin y) ^ 2) +
          Real.cos y * (2 * ((Real.exp (4 * t * x) - 1) * Real.sin y) *
            ((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y)))
        = Real.sin y * (((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y)) ^ 2 -
            (Real.exp (4 * t * x) - 1) ^ 2 * (Real.sin y) ^ 2 +
            2 * Real.cos y * (Real.exp (4 * t * x) - 1) *
              ((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y))) := by ring
      _ = Real.sin y * (((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y)) ^ 2 -
            (Real.exp (4 * t * x) - 1) ^ 2 * (1 - (Real.cos y) ^ 2) +
            2 * Real.cos y * (Real.exp (4 * t * x) - 1) *
              ((1 + Real.cos y) + Real.exp (4 * t * x) * (1 - Real.cos y))) := by rw [hs]
      _ = 4 * Real.exp (4 * t * x) * Real.sin y := by ring
  field_simp [hd, hj, hpos]
  calc (Real.sin y * (flowDen t x y ^ 2 - flowNum t x y ^ 2) +
          flowNum t x y * flowDen t x y * Real.cos y * 2) * jacDen t x y
      = (Real.sin y * (flowDen t x y ^ 2 - flowNum t x y ^ 2) +
          Real.cos y * (2 * flowNum t x y * flowDen t x y)) * jacDen t x y := by ring
    _ = (4 * Real.exp (4 * t * x) * Real.sin y) * jacDen t x y := by rw [hnum]
    _ = Real.sin y * (4 * Real.exp (4 * t * x) * jacDen t x y) := by ring
    _ = Real.sin y * (flowDen t x y ^ 2 + flowNum t x y ^ 2) := by rw [← hsum]

lemma hasDerivAt_flowY_t (t x y : ℝ) :
    HasDerivAt (fun s => flowY s x y) (4 * x * Real.sin (flowY t x y)) t := by
  unfold flowY flowRatio
  have hd : flowDen t x y ≠ 0 := (flowDen_pos t x y).ne'
  have hj : jacDen t x y ≠ 0 := (jacDen_pos t x y).ne'
  have he : HasDerivAt (fun s => Real.exp (4 * s * x)) (4 * x * Real.exp (4 * t * x)) t := by
    have h1 : HasDerivAt (fun s => 4 * s * x) (4 * x) t := by
      simpa using ((hasDerivAt_id t).const_mul 4).mul_const x
    exact (h1.exp).congr_deriv (by ring)
  have hN : HasDerivAt (fun s => flowNum s x y)
      (4 * x * Real.exp (4 * t * x) * Real.sin y) t := by
    unfold flowNum
    simpa using (he.sub_const 1).mul_const (Real.sin y)
  have hD : HasDerivAt (fun s => flowDen s x y)
      (4 * x * Real.exp (4 * t * x) * (1 - Real.cos y)) t := by
    have hEq : (fun s => flowDen s x y) =
        fun s => (1 + Real.cos y) + Real.exp (4 * s * x) * (1 - Real.cos y) := by
      ext s; exact flowDen_eq s x y
    rw [hEq]
    simpa using (he.mul_const (1 - Real.cos y)).const_add (1 + Real.cos y)
  have hR := hN.div hD hd
  have hA := hR.arctan
  have hFull := (hA.const_mul 2).const_add y
  refine hFull.congr_deriv ?_
  simp only [Pi.div_apply]
  change 2 * (1 / (1 + (flowNum t x y / flowDen t x y) ^ 2) *
      ((4 * x * Real.exp (4 * t * x) * Real.sin y * flowDen t x y -
          flowNum t x y * (4 * x * Real.exp (4 * t * x) * (1 - Real.cos y))) /
        flowDen t x y ^ 2)) = 4 * x * Real.sin (flowY t x y)
  rw [sin_flowY]
  unfold jac
  have hsum : (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 =
      4 * Real.exp (4 * t * x) * jacDen t x y := flowDen_sq_add_flowNum_sq t x y
  have hpos : (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 ≠ 0 := by positivity
  have hcross : 4 * x * Real.exp (4 * t * x) * Real.sin y * flowDen t x y -
      flowNum t x y * (4 * x * Real.exp (4 * t * x) * (1 - Real.cos y)) =
      8 * x * Real.exp (4 * t * x) * Real.sin y := by
    rw [flowDen_eq]
    unfold flowNum
    ring
  have h1 : 1 + (flowNum t x y / flowDen t x y) ^ 2 =
      ((flowDen t x y) ^ 2 + (flowNum t x y) ^ 2) / (flowDen t x y) ^ 2 := by
    field_simp [hd]
  rw [h1]
  have hraw : 2 * (1 / ((flowDen t x y ^ 2 + flowNum t x y ^ 2) / flowDen t x y ^ 2) *
      ((4 * x * Real.exp (4 * t * x) * Real.sin y * flowDen t x y -
          flowNum t x y * (4 * x * Real.exp (4 * t * x) * (1 - Real.cos y))) /
        flowDen t x y ^ 2)) =
      2 * (8 * x * Real.exp (4 * t * x) * Real.sin y) /
        (flowDen t x y ^ 2 + flowNum t x y ^ 2) := by
    rw [hcross]
    field_simp [hd, hpos]
  rw [hraw, hsum]
  field_simp [hj, (Real.exp_pos (4 * t * x)).ne']
  ring

lemma hasDerivAt_flowY_y (t x y : ℝ) :
    HasDerivAt (fun z => flowY t x z) (jac t x y) y := by
  unfold flowY flowRatio
  have hd : flowDen t x y ≠ 0 := (flowDen_pos t x y).ne'
  have hj : jacDen t x y ≠ 0 := (jacDen_pos t x y).ne'
  have hN : HasDerivAt (fun z => flowNum t x z)
      ((Real.exp (4 * t * x) - 1) * Real.cos y) y := by
    unfold flowNum
    exact (Real.hasDerivAt_sin y).const_mul (Real.exp (4 * t * x) - 1)
  have hD : HasDerivAt (fun z => flowDen t x z)
      (-(1 - Real.exp (4 * t * x)) * Real.sin y) y := by
    unfold flowDen
    exact (((Real.hasDerivAt_cos y).const_mul (1 - Real.exp (4 * t * x))).const_add
      (1 + Real.exp (4 * t * x))).congr_deriv (by ring)
  have hR := hN.div hD hd
  have hA := hR.arctan
  have hFull := (hasDerivAt_id y).add (hA.const_mul 2)
  refine hFull.congr_deriv ?_
  simp only [Pi.div_apply]
  unfold jac
  have hsum : (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 =
      4 * Real.exp (4 * t * x) * jacDen t x y := flowDen_sq_add_flowNum_sq t x y
  have hpos : (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 ≠ 0 := by positivity
  have hs : (Real.sin y) ^ 2 = 1 - (Real.cos y) ^ 2 := Real.sin_sq y
  have hcross : (Real.exp (4 * t * x) - 1) * Real.cos y * flowDen t x y -
      flowNum t x y * (-(1 - Real.exp (4 * t * x)) * Real.sin y) =
      (Real.exp (4 * t * x) ^ 2 - 1) * Real.cos y - (Real.exp (4 * t * x) - 1) ^ 2 := by
    unfold flowDen flowNum
    calc (Real.exp (4 * t * x) - 1) * Real.cos y *
            ((1 + Real.exp (4 * t * x)) + (1 - Real.exp (4 * t * x)) * Real.cos y) -
          (Real.exp (4 * t * x) - 1) * Real.sin y * (-(1 - Real.exp (4 * t * x)) * Real.sin y)
        = (Real.exp (4 * t * x) - 1) * Real.cos y *
            ((1 + Real.exp (4 * t * x)) + (1 - Real.exp (4 * t * x)) * Real.cos y) -
          (Real.exp (4 * t * x) - 1) ^ 2 * (Real.sin y) ^ 2 := by ring
      _ = (Real.exp (4 * t * x) - 1) * Real.cos y *
            ((1 + Real.exp (4 * t * x)) + (1 - Real.exp (4 * t * x)) * Real.cos y) -
          (Real.exp (4 * t * x) - 1) ^ 2 * (1 - (Real.cos y) ^ 2) := by rw [hs]
      _ = (Real.exp (4 * t * x) ^ 2 - 1) * Real.cos y - (Real.exp (4 * t * x) - 1) ^ 2 := by ring
  have htot : (flowDen t x y) ^ 2 + (flowNum t x y) ^ 2 +
      2 * ((Real.exp (4 * t * x) ^ 2 - 1) * Real.cos y - (Real.exp (4 * t * x) - 1) ^ 2) =
      4 * Real.exp (4 * t * x) := by
    rw [hsum, jacDen_eq]
    have hexp : Real.exp (4 * t * x) * Real.exp (-(4 * t * x)) = 1 := by
      rw [← Real.exp_add]; simp
    calc 4 * Real.exp (4 * t * x) *
            ((Real.exp (4 * t * x) * (1 - Real.cos y) +
              Real.exp (-(4 * t * x)) * (1 + Real.cos y)) / 2) +
          2 * ((Real.exp (4 * t * x) ^ 2 - 1) * Real.cos y - (Real.exp (4 * t * x) - 1) ^ 2)
        = 2 * Real.exp (4 * t * x) ^ 2 * (1 - Real.cos y) +
          2 * (Real.exp (4 * t * x) * Real.exp (-(4 * t * x))) * (1 + Real.cos y) +
          2 * ((Real.exp (4 * t * x) ^ 2 - 1) * Real.cos y - (Real.exp (4 * t * x) - 1) ^ 2) := by
            ring
      _ = 4 * Real.exp (4 * t * x) := by rw [hexp]; ring
  have h1 : 1 + (flowNum t x y / flowDen t x y) ^ 2 =
      ((flowDen t x y) ^ 2 + (flowNum t x y) ^ 2) / (flowDen t x y) ^ 2 := by
    field_simp [hd]
  rw [h1]
  have hraw : 1 + 2 * (1 / ((flowDen t x y ^ 2 + flowNum t x y ^ 2) / flowDen t x y ^ 2) *
      (((Real.exp (4 * t * x) - 1) * Real.cos y * flowDen t x y -
          flowNum t x y * (-(1 - Real.exp (4 * t * x)) * Real.sin y)) /
        flowDen t x y ^ 2)) =
      ((flowDen t x y ^ 2 + flowNum t x y ^ 2) +
        2 * ((Real.exp (4 * t * x) ^ 2 - 1) * Real.cos y - (Real.exp (4 * t * x) - 1) ^ 2)) /
        (flowDen t x y ^ 2 + flowNum t x y ^ 2) := by
    rw [hcross]
    field_simp [hd, hpos]
  rw [hraw, htot, hsum]
  field_simp [hj, (Real.exp_pos (4 * t * x)).ne']

@[simp] lemma flowY_zero (x y : ℝ) : flowY 0 x y = y := by
  simp [flowY, flowRatio, flowNum]

@[simp] lemma jac_zero (x y : ℝ) : jac 0 x y = 1 := by
  simp [jac, jacDen]

@[simp] lemma flowY_y_zero (t x : ℝ) : flowY t x 0 = 0 := by
  simp [flowY, flowRatio, flowNum]

lemma jac_y_zero (t x : ℝ) : jac t x 0 = Real.exp (4 * t * x) := by
  unfold jac jacDen
  rw [Real.cos_zero, mul_one, Real.cosh_eq, Real.sinh_eq]
  have h1 : (Real.exp (4 * t * x) + Real.exp (-(4 * t * x))) / 2 -
      (Real.exp (4 * t * x) - Real.exp (-(4 * t * x))) / 2 = Real.exp (-(4 * t * x)) := by ring
  rw [h1, Real.exp_neg, one_div, inv_inv]

lemma contDiff_flowY : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => flowY p.1 p.2.1 p.2.2) := by
  unfold flowY flowRatio flowNum flowDen
  have he : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.exp (4 * p.1 * p.2.1)) := by fun_prop
  have hN : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.exp (4 * p.1 * p.2.1) - 1) * Real.sin p.2.2) := by
    fun_prop
  have hD : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      (1 + Real.exp (4 * p.1 * p.2.1)) + (1 - Real.exp (4 * p.1 * p.2.1)) * Real.cos p.2.2) := by
    fun_prop
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      (Real.exp (4 * p.1 * p.2.1) - 1) * Real.sin p.2.2 /
        ((1 + Real.exp (4 * p.1 * p.2.1)) + (1 - Real.exp (4 * p.1 * p.2.1)) * Real.cos p.2.2)) :=
    hN.div hD fun p => (flowDen_pos p.1 p.2.1 p.2.2).ne'
  exact (contDiff_snd.comp contDiff_snd).add (contDiff_const.mul (Real.contDiff_arctan.comp hR))

lemma flowY_add (s t x y : ℝ) : flowY s x (flowY t x y) = flowY (s + t) x y := by
  let g : ℝ → ℝ := fun r => flowY (s + t - r) x (flowY r x y)
  have hderiv : ∀ r : ℝ, HasDerivAt g 0 r := fun r => by
    let F : ℝ × ℝ → ℝ := fun p => flowY p.1 x p.2
    have hF_cd : ContDiff ℝ ∞ F :=
      contDiff_flowY.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hF_diff : DifferentiableAt ℝ F (s + t - r, flowY r x y) :=
      hF_cd.differentiable (by simp) _
    have hhas := hF_diff.hasFDerivAt
    have h1 : fderiv ℝ F (s + t - r, flowY r x y) (1, 0) =
        4 * x * Real.sin (flowY (s + t - r) x (flowY r x y)) := by
      have ha := hhas.comp_hasDerivAt (s + t - r)
        ((hasDerivAt_id (s + t - r)).prodMk (hasDerivAt_const (s + t - r) (flowY r x y)))
      exact ha.unique (hasDerivAt_flowY_t (s + t - r) x (flowY r x y))
    have h2 : fderiv ℝ F (s + t - r, flowY r x y) (0, 1) =
        jac (s + t - r) x (flowY r x y) := by
      have hb := hhas.comp_hasDerivAt (flowY r x y)
        ((hasDerivAt_const (flowY r x y) (s + t - r)).prodMk (hasDerivAt_id (flowY r x y)))
      exact hb.unique (hasDerivAt_flowY_y (s + t - r) x (flowY r x y))
    have hc : HasDerivAt (fun u => (s + t - u, flowY u x y))
        (-1, 4 * x * Real.sin (flowY r x y)) r := by
      have hsub : HasDerivAt (fun u => s + t - u) (-1) r :=
        ((hasDerivAt_const r (s + t)).sub (hasDerivAt_id r)).congr_deriv (by ring)
      exact hsub.prodMk (hasDerivAt_flowY_t r x y)
    have hcomp := hhas.comp_hasDerivAt r hc
    refine hcomp.congr_deriv ?_
    have hvec : ((-1 : ℝ), 4 * x * Real.sin (flowY r x y)) =
        (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (4 * x * Real.sin (flowY r x y)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, h1, h2, sin_flowY]
    simp only [smul_eq_mul]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
    (fun r => (hderiv r).deriv)
  have h0 := hconst t 0
  simpa [g] using h0

lemma jac_add (s t x y : ℝ) : jac s x (flowY t x y) * jac t x y = jac (s + t) x y := by
  have h1 : HasDerivAt (fun z => flowY s x (flowY t x z))
      (jac s x (flowY t x y) * jac t x y) y :=
    (hasDerivAt_flowY_y s x (flowY t x y)).comp y (hasDerivAt_flowY_y t x y)
  have h2 : HasDerivAt (fun z => flowY (s + t) x z) (jac (s + t) x y) y :=
    hasDerivAt_flowY_y (s + t) x y
  have heq : (fun z => flowY s x (flowY t x z)) = (fun z => flowY (s + t) x z) := by
    ext z; exact flowY_add s t x z
  rw [heq] at h1
  exact h1.unique h2

lemma abs_flowY_sub_le_pi (t x y : ℝ) : |flowY t x y - y| ≤ Real.pi := by
  unfold flowY
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : |Real.arctan (flowRatio t x y)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  linarith

@[simp] lemma flow_zero (v : E2) : flow 0 v = v := by
  unfold flow; simp [mkE2_eta]

lemma flow_add (s t : ℝ) (v : E2) : flow s (flow t v) = flow (s + t) v := by
  unfold flow
  simp [flowY_add]

lemma flow_bijective (t : ℝ) : Function.Bijective (flow t) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨flow (-t), fun v => ?_, fun v => ?_⟩
  · rw [flow_add]; simp
  · rw [flow_add]; simp

lemma contDiff_jac : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => jac p.1 p.2.1 p.2.2) := by
  unfold jac jacDen
  have hden : ∀ p : ℝ × ℝ × ℝ,
      Real.cosh (4 * p.1 * p.2.1) - Real.sinh (4 * p.1 * p.2.1) * Real.cos p.2.2 ≠ 0 :=
    fun p => (jacDen_pos p.1 p.2.1 p.2.2).ne'
  fun_prop (disch := assumption)

lemma contDiff_sqrt_jac :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sqrt (jac p.1 p.2.1 p.2.2)) := by
  refine contDiff_jac.sqrt fun p => (jac_pos p.1 p.2.1 p.2.2).ne'

lemma contDiff_flow_prod : ContDiff ℝ ∞ (fun p : ℝ × E2 => flow p.1 p.2) := by
  have hmk : ContDiff ℝ ∞ (fun q : ℝ × ℝ => mkE2 q.1 q.2) := by
    have hlin : (fun q : ℝ × ℝ => mkE2 q.1 q.2) =
        fun q => q.1 • e0 + q.2 • e1 := by
      ext q i; fin_cases i <;> simp [mkE2, e0, e1]
    rw [hlin]; fun_prop
  refine hmk.comp (ContDiff.prodMk ?_ ?_)
  · exact proj0.contDiff.comp contDiff_snd
  · exact contDiff_flowY.comp
      (contDiff_fst.prodMk ((proj0.contDiff.comp contDiff_snd).prodMk
        (proj1.contDiff.comp contDiff_snd)))

lemma contDiff_flow (t : ℝ) : ContDiff ℝ ∞ (flow t) :=
  contDiff_flow_prod.comp (contDiff_const.prodMk contDiff_id)

lemma det_fderiv_flow (t : ℝ) (v : E2) :
    (fderiv ℝ (flow t) v).det = jac t (v 0) (v 1) := by
  have hdiff : DifferentiableAt ℝ (flow t) v := (contDiff_flow t).differentiable (by simp) v
  have hhas := hdiff.hasFDerivAt
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change LinearMap.det (fderiv ℝ (flow t) v).toLinearMap = jac t (v 0) (v 1)
  rw [← LinearMap.det_toMatrix b]
  have hb0 : b 0 = e0 := by ext i; fin_cases i <;> simp [b, e0]
  have hb1 : b 1 = e1 := by ext i; fin_cases i <;> simp [b, e1]
  have h00 : (LinearMap.toMatrix b b (fderiv ℝ (flow t) v).toLinearMap) 0 0 = 1 := by
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0]
    have hline_d : HasDerivAt (fun s : ℝ => v + s • e0) e0 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • e0) ((1 : ℝ) • e0) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const e0
      rw [one_smul] at h1
      exact h1.const_add v
    have hbase : HasFDerivAt (proj0 ∘ flow t) (proj0.comp (fderiv ℝ (flow t) v)) v :=
      proj0.hasFDerivAt.comp v hhas
    have hcomp := hbase.comp_hasDerivAt_of_eq 0 hline_d (by simp)
    have hline : ((proj0 ∘ flow t) ∘ fun s : ℝ => v + s • e0) = fun s => v 0 + s := by
      ext s; simp [flow, e0]
    rw [hline] at hcomp
    have h1 := hcomp.unique ((hasDerivAt_id (0 : ℝ)).const_add (v 0))
    simpa [b] using h1
  have h01 : (LinearMap.toMatrix b b (fderiv ℝ (flow t) v).toLinearMap) 0 1 = 0 := by
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb1]
    have hline_d : HasDerivAt (fun s : ℝ => v + s • e1) e1 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • e1) ((1 : ℝ) • e1) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const e1
      rw [one_smul] at h1
      exact h1.const_add v
    have hbase : HasFDerivAt (proj0 ∘ flow t) (proj0.comp (fderiv ℝ (flow t) v)) v :=
      proj0.hasFDerivAt.comp v hhas
    have hcomp := hbase.comp_hasDerivAt_of_eq 0 hline_d (by simp)
    have hline : ((proj0 ∘ flow t) ∘ fun s : ℝ => v + s • e1) = fun _ => v 0 := by
      ext s; simp [flow, e1]
    rw [hline] at hcomp
    have h1 := hcomp.unique (hasDerivAt_const (0 : ℝ) (v 0))
    simpa [b] using h1
  have h11 : (LinearMap.toMatrix b b (fderiv ℝ (flow t) v).toLinearMap) 1 1 =
      jac t (v 0) (v 1) := by
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb1]
    have hline_d : HasDerivAt (fun s : ℝ => v + s • e1) e1 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • e1) ((1 : ℝ) • e1) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const e1
      rw [one_smul] at h1
      exact h1.const_add v
    have hbase : HasFDerivAt (proj1 ∘ flow t) (proj1.comp (fderiv ℝ (flow t) v)) v :=
      proj1.hasFDerivAt.comp v hhas
    have hcomp := hbase.comp_hasDerivAt_of_eq 0 hline_d (by simp)
    have hline : ((proj1 ∘ flow t) ∘ fun s : ℝ => v + s • e1) = fun s => flowY t (v 0) (v 1 + s) := by
      ext s; simp [flow, e1]
    rw [hline] at hcomp
    have hd : HasDerivAt (fun s => flowY t (v 0) (v 1 + s)) (jac t (v 0) (v 1)) 0 := by
      have hshift : HasDerivAt (fun s : ℝ => v 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 1)
      have hc := (hasDerivAt_flowY_y t (v 0) (v 1)).comp_of_eq 0 hshift (by simp)
      exact hc.congr_deriv (mul_one _)
    have h1 := hcomp.unique hd
    simpa [b] using h1
  rw [Matrix.det_fin_two, h00, h01, h11]
  ring

/-! ### Section 2: Symbol `a` and `HasSymbolEstimates a` -/

noncomputable def coeff1 (v : E2) : ℝ := 4 * v 0 * Real.sin (v 1)
noncomputable def coeff0 (v : E2) : ℝ := 2 * v 0 * Real.cos (v 1)

noncomputable def symA (p : E2 × E2) : ℂ :=
  ((2 * Real.pi * coeff1 p.1 * p.2 1 : ℝ) : ℂ) - Complex.I * ((coeff0 p.1 : ℝ) : ℂ)

lemma contDiff_top_symA : ContDiff ℝ ⊤ symA := by
  unfold symA coeff1 coeff0
  have h0 : ContDiff ℝ ⊤ (fun p : E2 × E2 => proj0 p.1) := proj0.contDiff.comp contDiff_fst
  have h1 : ContDiff ℝ ⊤ (fun p : E2 × E2 => proj1 p.1) := proj1.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun p : E2 × E2 => proj1 p.2) := proj1.contDiff.comp contDiff_snd
  have hsin : ContDiff ℝ ⊤ (fun p : E2 × E2 => Real.sin (proj1 p.1)) := Real.contDiff_sin.comp h1
  have hcos : ContDiff ℝ ⊤ (fun p : E2 × E2 => Real.cos (proj1 p.1)) := Real.contDiff_cos.comp h1
  have hre1 : ContDiff ℝ ⊤ (fun p : E2 × E2 =>
      2 * Real.pi * (4 * proj0 p.1 * Real.sin (proj1 p.1)) * proj1 p.2) :=
    ((contDiff_const.mul ((contDiff_const.mul h0).mul hsin)).mul h2)
  have hre0 : ContDiff ℝ ⊤ (fun p : E2 × E2 => 2 * proj0 p.1 * Real.cos (proj1 p.1)) :=
    (contDiff_const.mul h0).mul hcos
  exact (Complex.ofRealCLM.contDiff.comp hre1).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hre0))

lemma clm_iteratedFDeriv_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {k : ℕ} (hk : 2 ≤ k) (x : E) :
    iteratedFDeriv ℝ k L x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedFDeriv_succ_eq_comp_right]
  have hf : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  exact (continuousMultilinearCurryRightEquiv' ℝ (m + 1) E F).symm.map_zero

lemma norm_iteratedFDeriv_comp_proj1_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ m (fun y : E2 => f (y 1)) x‖ ≤ ‖iteratedFDeriv ℝ m f (x 1)‖ := by
  have heq : (fun y : E2 => f (y 1)) = f ∘ proj1 := rfl
  rw [heq, proj1.iteratedFDeriv_comp_right hf (x := x) (coe_le_infty m)]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc ‖iteratedFDeriv ℝ m f (proj1 x) (fun i => proj1 (v i))‖
      ≤ ‖iteratedFDeriv ℝ m f (proj1 x)‖ * ∏ i : Fin m, ‖proj1 (v i)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ m f (proj1 x)‖ * ∏ i : Fin m, ‖v i‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_)
          (norm_nonneg _)
        calc ‖proj1 (v i)‖ ≤ ‖proj1‖ * ‖v i‖ := proj1.le_opNorm (v i)
          _ ≤ 1 * ‖v i‖ := mul_le_mul_of_nonneg_right norm_proj1_le (norm_nonneg _)
          _ = ‖v i‖ := one_mul _

lemma norm_iteratedDeriv_sin_cos (k : ℕ) (z : ℝ) :
    ‖iteratedDeriv k Real.sin z‖ ≤ 1 ∧ ‖iteratedDeriv k Real.cos z‖ ≤ 1 := by
  induction k generalizing z with
  | zero => simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
  | succ k ih =>
    constructor
    · rw [iteratedDeriv_succ', Real.deriv_sin]; exact (ih z).2
    · have hdc : deriv Real.cos = -Real.sin := funext fun t => by simp [Real.deriv_cos]
      rw [iteratedDeriv_succ', hdc, iteratedDeriv_neg, norm_neg]; exact (ih z).1

lemma norm_iteratedFDeriv_sin_coord1 (m : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ m (fun y : E2 => Real.sin (y 1)) x‖ ≤ 1 := by
  calc ‖iteratedFDeriv ℝ m (fun y : E2 => Real.sin (y 1)) x‖
      ≤ ‖iteratedFDeriv ℝ m Real.sin (x 1)‖ :=
        norm_iteratedFDeriv_comp_proj1_le (Real.contDiff_sin.of_le le_top) m x
    _ = ‖iteratedDeriv m Real.sin (x 1)‖ := norm_iteratedFDeriv_eq_norm_iteratedDeriv
    _ ≤ 1 := (norm_iteratedDeriv_sin_cos m (x 1)).1

lemma norm_iteratedFDeriv_cos_coord1 (m : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ m (fun y : E2 => Real.cos (y 1)) x‖ ≤ 1 := by
  calc ‖iteratedFDeriv ℝ m (fun y : E2 => Real.cos (y 1)) x‖
      ≤ ‖iteratedFDeriv ℝ m Real.cos (x 1)‖ :=
        norm_iteratedFDeriv_comp_proj1_le (Real.contDiff_cos.of_le le_top) m x
    _ = ‖iteratedDeriv m Real.cos (x 1)‖ := norm_iteratedFDeriv_eq_norm_iteratedDeriv
    _ ≤ 1 := (norm_iteratedDeriv_sin_cos m (x 1)).2

lemma norm_iteratedFDeriv_coord0 (m : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ m (fun y : E2 => y 0) x‖ ≤ bracket x := by
  change ‖iteratedFDeriv ℝ m proj0 x‖ ≤ bracket x
  match m with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact abs_coord0_le_bracket x
  | 1 =>
    rw [norm_iteratedFDeriv_one, proj0.fderiv]
    exact norm_proj0_le.trans (one_le_bracket x)
  | k + 2 =>
    rw [clm_iteratedFDeriv_eq_zero proj0 (by omega) x, norm_zero]
    exact (bracket_pos x).le

lemma norm_iteratedFDeriv_coeff1 (j : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ j coeff1 x‖ ≤ 4 * (2 : ℝ) ^ j * bracket x := by
  have heq : coeff1 = fun y : E2 => (4 : ℝ) • ((fun z : E2 => z 0) y * (fun z : E2 => Real.sin (z 1)) y) := by
    ext y; unfold coeff1; simp [mul_assoc]
  have hcd_mul : ContDiff ℝ ∞ (fun y : E2 => (fun z : E2 => z 0) y * (fun z : E2 => Real.sin (z 1)) y) :=
    proj0.contDiff.mul (Real.contDiff_sin.comp proj1.contDiff)
  rw [heq, iteratedFDeriv_const_smul_apply' (hcd_mul.contDiffAt.of_le (coe_le_infty j)), norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := j) (x := x)
    (f := fun z : E2 => z 0) (g := fun z : E2 => Real.sin (z 1))
    (proj0.contDiff.of_le (coe_le_infty j))
    ((Real.contDiff_sin.comp proj1.contDiff).of_le (coe_le_infty j)) le_rfl
  have hbx : 0 < bracket x := bracket_pos x
  calc 4 * ‖iteratedFDeriv ℝ j (fun y : E2 => y 0 * Real.sin (y 1)) x‖
      ≤ 4 * ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : E2 => z 0) x‖ *
            ‖iteratedFDeriv ℝ (j - i) (fun z : E2 => Real.sin (z 1)) x‖ :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ ≤ 4 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * bracket x * 1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        refine mul_le_mul (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_coord0 i x) (by positivity))
          (norm_iteratedFDeriv_sin_coord1 (j - i) x) (norm_nonneg _) (by positivity)
    _ = 4 * (2 : ℝ) ^ j * bracket x := by
        simp only [mul_one, ← Finset.sum_mul]
        have hbin : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hbin]; ring

lemma norm_iteratedFDeriv_coeff0 (j : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ j coeff0 x‖ ≤ 2 * (2 : ℝ) ^ j * bracket x := by
  have heq : coeff0 = fun y : E2 => (2 : ℝ) • ((fun z : E2 => z 0) y * (fun z : E2 => Real.cos (z 1)) y) := by
    ext y; unfold coeff0; simp [mul_assoc]
  have hcd_mul : ContDiff ℝ ∞ (fun y : E2 => (fun z : E2 => z 0) y * (fun z : E2 => Real.cos (z 1)) y) :=
    proj0.contDiff.mul (Real.contDiff_cos.comp proj1.contDiff)
  rw [heq, iteratedFDeriv_const_smul_apply' (hcd_mul.contDiffAt.of_le (coe_le_infty j)), norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := j) (x := x)
    (f := fun z : E2 => z 0) (g := fun z : E2 => Real.cos (z 1))
    (proj0.contDiff.of_le (coe_le_infty j))
    ((Real.contDiff_cos.comp proj1.contDiff).of_le (coe_le_infty j)) le_rfl
  have hbx : 0 < bracket x := bracket_pos x
  calc 2 * ‖iteratedFDeriv ℝ j (fun y : E2 => y 0 * Real.cos (y 1)) x‖
      ≤ 2 * ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : E2 => z 0) x‖ *
            ‖iteratedFDeriv ℝ (j - i) (fun z : E2 => Real.cos (z 1)) x‖ :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ ≤ 2 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * bracket x * 1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        refine mul_le_mul (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_coord0 i x) (by positivity))
          (norm_iteratedFDeriv_cos_coord1 (j - i) x) (norm_nonneg _) (by positivity)
    _ = 2 * (2 : ℝ) ^ j * bracket x := by
        simp only [mul_one, ← Finset.sum_mul]
        have hbin : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hbin]; ring

lemma hasTemperateGrowth_coeff1 : Function.HasTemperateGrowth coeff1 := by
  refine ⟨by unfold coeff1; exact (contDiff_const.mul proj0.contDiff).mul (Real.contDiff_sin.comp proj1.contDiff),
    fun j => ⟨1, 4 * (2 : ℝ) ^ j, fun x => ?_⟩⟩
  have hb : bracket x ≤ 1 + ‖x‖ := by
    rw [bracket]
    have h1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    calc Real.sqrt (1 + ‖x‖ ^ 2) ≤ Real.sqrt ((1 + ‖x‖) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 + ‖x‖ := Real.sqrt_sq (by positivity)
  calc ‖iteratedFDeriv ℝ j coeff1 x‖
      ≤ 4 * (2 : ℝ) ^ j * bracket x := norm_iteratedFDeriv_coeff1 j x
    _ ≤ 4 * (2 : ℝ) ^ j * (1 + ‖x‖) ^ 1 := by
        rw [pow_one]; exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma hasTemperateGrowth_coeff0 : Function.HasTemperateGrowth coeff0 := by
  refine ⟨by unfold coeff0; exact (contDiff_const.mul proj0.contDiff).mul (Real.contDiff_cos.comp proj1.contDiff),
    fun j => ⟨1, 2 * (2 : ℝ) ^ j, fun x => ?_⟩⟩
  have hb : bracket x ≤ 1 + ‖x‖ := by
    rw [bracket]
    have h1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    calc Real.sqrt (1 + ‖x‖ ^ 2) ≤ Real.sqrt ((1 + ‖x‖) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 + ‖x‖ := Real.sqrt_sq (by positivity)
  calc ‖iteratedFDeriv ℝ j coeff0 x‖
      ≤ 2 * (2 : ℝ) ^ j * bracket x := norm_iteratedFDeriv_coeff0 j x
    _ ≤ 2 * (2 : ℝ) ^ j * (1 + ‖x‖) ^ 1 := by
        rw [pow_one]; exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma hasSymbolEstimates_symA : HasSymbolEstimates symA := by
  refine ⟨contDiff_top_symA, 1, 1, fun j k => ?_⟩
  match k with
  | 0 =>
    refine ⟨(8 * Real.pi + 2) * (2 : ℝ) ^ j, by positivity, fun x ξ => ?_⟩
    let e0Equiv := continuousMultilinearCurryFin0 ℝ E2 ℂ
    have h0fun : (fun y : E2 => iteratedFDeriv ℝ 0 (fun η : E2 => symA (y, η)) ξ) =
        e0Equiv.symm ∘ fun y : E2 => symA (y, ξ) := by
      ext y v
      simp [e0Equiv, iteratedFDeriv_zero_apply]
    rw [h0fun, e0Equiv.symm.norm_iteratedFDeriv_comp_left]
    have hsym_eq : (fun y : E2 => symA (y, ξ)) =
        (fun y : E2 => ((2 * Real.pi * ξ 1 : ℝ) : ℂ) • (Complex.ofRealCLM (coeff1 y))) +
          (fun y : E2 => (-Complex.I) • (Complex.ofRealCLM (coeff0 y))) := by
      ext y; unfold symA; simp [sub_eq_add_neg]; ring
    have hcd1 : ContDiff ℝ ∞ (fun y : E2 => Complex.ofRealCLM (coeff1 y)) :=
      Complex.ofRealCLM.contDiff.comp hasTemperateGrowth_coeff1.1
    have hcd0 : ContDiff ℝ ∞ (fun y : E2 => Complex.ofRealCLM (coeff0 y)) :=
      Complex.ofRealCLM.contDiff.comp hasTemperateGrowth_coeff0.1
    have hbound : ‖iteratedFDeriv ℝ j (fun y : E2 => symA (y, ξ)) x‖ ≤
        (8 * Real.pi + 2) * (2 : ℝ) ^ j * bracket x * bracket ξ := by
      have hbx : 0 < bracket x := bracket_pos x
      have hbxi : 0 < bracket ξ := bracket_pos ξ
      rw [hsym_eq, iteratedFDeriv_add_apply ((hcd1.const_smul _).contDiffAt.of_le (coe_le_infty j))
        ((hcd0.const_smul _).contDiffAt.of_le (coe_le_infty j))]
      rw [iteratedFDeriv_const_smul_apply' (hcd1.contDiffAt.of_le (coe_le_infty j)),
        iteratedFDeriv_const_smul_apply' (hcd0.contDiffAt.of_le (coe_le_infty j))]
      have h1 : ‖iteratedFDeriv ℝ j (fun y : E2 => Complex.ofRealCLM (coeff1 y)) x‖ ≤
          4 * (2 : ℝ) ^ j * bracket x := by
        have hc := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (f := coeff1) (n := j)
          (x := x) (hasTemperateGrowth_coeff1.1.contDiffAt.of_le (coe_le_infty j)) le_rfl
        have hclm : ‖Complex.ofRealCLM‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp
        calc ‖iteratedFDeriv ℝ j (fun y : E2 => Complex.ofRealCLM (coeff1 y)) x‖
            ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j coeff1 x‖ := hc
          _ ≤ 1 * (4 * (2 : ℝ) ^ j * bracket x) :=
              mul_le_mul hclm (norm_iteratedFDeriv_coeff1 j x) (norm_nonneg _) zero_le_one
          _ = 4 * (2 : ℝ) ^ j * bracket x := one_mul _
      have h0 : ‖iteratedFDeriv ℝ j (fun y : E2 => Complex.ofRealCLM (coeff0 y)) x‖ ≤
          2 * (2 : ℝ) ^ j * bracket x := by
        have hc := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (f := coeff0) (n := j)
          (x := x) (hasTemperateGrowth_coeff0.1.contDiffAt.of_le (coe_le_infty j)) le_rfl
        have hclm : ‖Complex.ofRealCLM‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp
        calc ‖iteratedFDeriv ℝ j (fun y : E2 => Complex.ofRealCLM (coeff0 y)) x‖
            ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j coeff0 x‖ := hc
          _ ≤ 1 * (2 * (2 : ℝ) ^ j * bracket x) :=
              mul_le_mul hclm (norm_iteratedFDeriv_coeff0 j x) (norm_nonneg _) zero_le_one
          _ = 2 * (2 : ℝ) ^ j * bracket x := one_mul _
      calc ‖((2 * Real.pi * ξ 1 : ℝ) : ℂ) • iteratedFDeriv ℝ j (fun y => Complex.ofRealCLM (coeff1 y)) x +
              (-Complex.I) • iteratedFDeriv ℝ j (fun y => Complex.ofRealCLM (coeff0 y)) x‖
          ≤ ‖((2 * Real.pi * ξ 1 : ℝ) : ℂ) • iteratedFDeriv ℝ j (fun y => Complex.ofRealCLM (coeff1 y)) x‖ +
            ‖(-Complex.I) • iteratedFDeriv ℝ j (fun y => Complex.ofRealCLM (coeff0 y)) x‖ :=
              norm_add_le _ _
        _ = |2 * Real.pi * ξ 1| * ‖iteratedFDeriv ℝ j (fun y => Complex.ofRealCLM (coeff1 y)) x‖ +
            1 * ‖iteratedFDeriv ℝ j (fun y => Complex.ofRealCLM (coeff0 y)) x‖ := by
              simp [norm_smul, Complex.norm_real]
        _ ≤ (2 * Real.pi * bracket ξ) * (4 * (2 : ℝ) ^ j * bracket x) +
            bracket ξ * (2 * (2 : ℝ) ^ j * bracket x) := by
              have hpi : 0 < 2 * Real.pi := by positivity
              have habs : |2 * Real.pi * ξ 1| ≤ 2 * Real.pi * bracket ξ := by
                rw [abs_mul, abs_of_pos hpi]
                exact mul_le_mul_of_nonneg_left (abs_coord1_le_bracket ξ) hpi.le
              refine add_le_add ?_ ?_
              · exact mul_le_mul habs h1 (norm_nonneg _) (by positivity)
              · rw [one_mul]
                calc ‖iteratedFDeriv ℝ j (fun y => Complex.ofRealCLM (coeff0 y)) x‖
                    ≤ 2 * (2 : ℝ) ^ j * bracket x := h0
                  _ ≤ bracket ξ * (2 * (2 : ℝ) ^ j * bracket x) :=
                      le_mul_of_one_le_left (by positivity) (one_le_bracket ξ)
        _ = (8 * Real.pi + 2) * (2 : ℝ) ^ j * bracket x * bracket ξ := by ring
    calc ‖iteratedFDeriv ℝ j (fun y : E2 => symA (y, ξ)) x‖
        ≤ (8 * Real.pi + 2) * (2 : ℝ) ^ j * bracket x * bracket ξ := hbound
      _ = (8 * Real.pi + 2) * (2 : ℝ) ^ j * (bracket x) ^ (1 : ℝ) * (bracket ξ) ^ ((1 : ℝ) - (0 : ℕ)) := by
          simp [Real.rpow_one]
  | 1 =>
    refine ⟨8 * Real.pi * (2 : ℝ) ^ j, by positivity, fun x ξ => ?_⟩
    let L1 : E2 →L[ℝ] ℂ := Complex.ofRealCLM.comp proj1
    let M1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E2) ℂ :=
      (continuousMultilinearCurryFin1 ℝ E2 ℂ).symm L1
    have hM1_norm : ‖M1‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simpa [L1, Complex.norm_real] using abs_coord1_le_norm v
    have h1fun : (fun y : E2 => iteratedFDeriv ℝ 1 (fun η : E2 => symA (y, η)) ξ) =
        fun y : E2 => (2 * Real.pi * coeff1 y) • M1 := by
      ext y m
      have hfd : HasFDerivAt (fun η : E2 => symA (y, η)) ((2 * Real.pi * coeff1 y) • L1) ξ := by
        have heq : (fun η : E2 => symA (y, η)) =
            fun η => (2 * Real.pi * coeff1 y) • L1 η + (-Complex.I * (coeff0 y : ℂ)) := by
          ext η; unfold symA L1; simp [Complex.real_smul, sub_eq_add_neg]
        rw [heq]
        exact (((2 * Real.pi * coeff1 y) • L1).hasFDerivAt (x := ξ)).add_const _
      rw [iteratedFDeriv_one_apply, hfd.fderiv]
      simp [M1]
    rw [h1fun]
    let smulM1 : ℝ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E2) ℂ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) M1
    have hsmul_eq : (fun y : E2 => (2 * Real.pi * coeff1 y) • M1) =
        fun y : E2 => smulM1 (2 * Real.pi * coeff1 y) := by ext y m; simp [smulM1]
    rw [hsmul_eq]
    have hcomp := smulM1.norm_iteratedFDeriv_comp_left
      (f := fun y : E2 => 2 * Real.pi * coeff1 y) (n := j) (x := x)
      ((contDiff_const.mul hasTemperateGrowth_coeff1.1).contDiffAt.of_le (coe_le_infty j)) le_rfl
    have hsmul_norm : ‖smulM1‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
      simp only [smulM1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        norm_smul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg r) hM1_norm
    have hscale : ‖iteratedFDeriv ℝ j (fun y : E2 => 2 * Real.pi * coeff1 y) x‖ ≤
        8 * Real.pi * (2 : ℝ) ^ j * bracket x := by
      have heq : (fun y : E2 => 2 * Real.pi * coeff1 y) = fun y => (2 * Real.pi) • coeff1 y := rfl
      rw [heq, iteratedFDeriv_const_smul_apply' (hasTemperateGrowth_coeff1.1.contDiffAt.of_le (coe_le_infty j)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc 2 * Real.pi * ‖iteratedFDeriv ℝ j coeff1 x‖
          ≤ 2 * Real.pi * (4 * (2 : ℝ) ^ j * bracket x) :=
            mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_coeff1 j x) (by positivity)
        _ = 8 * Real.pi * (2 : ℝ) ^ j * bracket x := by ring
    calc ‖iteratedFDeriv ℝ j (fun y : E2 => smulM1 (2 * Real.pi * coeff1 y)) x‖
        ≤ ‖smulM1‖ * ‖iteratedFDeriv ℝ j (fun y : E2 => 2 * Real.pi * coeff1 y) x‖ := hcomp
      _ ≤ 1 * (8 * Real.pi * (2 : ℝ) ^ j * bracket x) :=
          mul_le_mul hsmul_norm hscale (norm_nonneg _) zero_le_one
      _ = 8 * Real.pi * (2 : ℝ) ^ j * (bracket x) ^ (1 : ℝ) * (bracket ξ) ^ ((1 : ℝ) - (1 : ℕ)) := by
          simp [Real.rpow_one]
  | k + 2 =>
    refine ⟨1, zero_lt_one, fun x ξ => ?_⟩
    have hzero : (fun y : E2 => iteratedFDeriv ℝ (k + 2) (fun η : E2 => symA (y, η)) ξ) =
        fun _ => 0 := by
      ext y
      let L1 : E2 →L[ℝ] ℂ := Complex.ofRealCLM.comp proj1
      have heq : (fun η : E2 => symA (y, η)) =
          ⇑((2 * Real.pi * coeff1 y) • L1) + (fun _ => -Complex.I * (coeff0 y : ℂ)) := by
        ext η; unfold symA L1; simp [Complex.real_smul, sub_eq_add_neg]
      rw [heq,
        iteratedFDeriv_add_apply (f := ⇑((2 * Real.pi * coeff1 y) • L1))
          (g := fun _ : E2 => -Complex.I * (coeff0 y : ℂ))
          (((2 * Real.pi * coeff1 y) • L1).contDiff.contDiffAt.of_le (coe_le_infty (k + 2)))
          ((contDiff_const (c := -Complex.I * (coeff0 y : ℂ))).contDiffAt.of_le (coe_le_infty (k + 2))),
        clm_iteratedFDeriv_eq_zero ((2 * Real.pi * coeff1 y) • L1) (by omega) ξ,
        iteratedFDeriv_const_of_ne (by omega)]
      simp
    rw [hzero, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (bracket_pos x).le _))
      (Real.rpow_nonneg (bracket_pos ξ).le _)

/-! ### Section 3: Differential operator `A` on Schwartz space and `HasSchwartzAction` -/

noncomputable def opSchwartzCLM : 𝓢(E2, ℂ) →L[ℂ] 𝓢(E2, ℂ) :=
  (-Complex.I) •
    ((SchwartzMap.smulLeftCLM ℂ (fun v : E2 => (coeff1 v : ℂ))).comp
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(E2, ℂ) e1) +
      SchwartzMap.smulLeftCLM ℂ (fun v : E2 => (coeff0 v : ℂ)))

lemma hasTemperateGrowth_coeff1_complex :
    Function.HasTemperateGrowth (fun v : E2 => (coeff1 v : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp hasTemperateGrowth_coeff1

lemma hasTemperateGrowth_coeff0_complex :
    Function.HasTemperateGrowth (fun v : E2 => (coeff0 v : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp hasTemperateGrowth_coeff0

lemma opSchwartzCLM_apply (φ : 𝓢(E2, ℂ)) (v : E2) :
    opSchwartzCLM φ v =
      (-Complex.I) * ((coeff1 v : ℂ) * fderiv ℝ φ v e1 + (coeff0 v : ℂ) * φ v) := by
  unfold opSchwartzCLM
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply hasTemperateGrowth_coeff1_complex,
    SchwartzMap.smulLeftCLM_apply hasTemperateGrowth_coeff0_complex, smul_eq_mul]
  rfl

lemma fourierInv_schwartz_eq_integral (g : 𝓢(E2, ℂ)) (x : E2) :
    (𝓕⁻ g) x = ∫ ξ : E2, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * g ξ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourier_eq']
  congr 1
  ext ξ
  simp only [smul_eq_mul]
  rw [inner_neg_right, real_inner_comm]
  congr 2
  push_cast
  ring

lemma quantize_symA_eq (φ : 𝓢(E2, ℂ)) (x : E2) :
    quantize symA φ x = opSchwartzCLM φ x := by
  rw [opSchwartzCLM_apply]
  unfold quantize symA
  have hinv0 : (∫ ξ : E2, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * (𝓕 φ) ξ) =
      φ x := by
    rw [← fourierInv_schwartz_eq_integral (𝓕 φ) x, FourierPair.fourierInv_fourier_eq]
  have hinner_tg : Function.HasTemperateGrowth (fun ξ : E2 => (⟪ξ, e1⟫_ℝ : ℝ)) := by
    have hclm : (fun ξ : E2 => ⟪ξ, e1⟫_ℝ) = proj1 := by ext ξ; exact inner_e1 ξ
    rw [hclm]
    exact proj1.hasTemperateGrowth
  have hfd : 𝓕 (LineDeriv.lineDerivOp e1 φ) =
      (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun ξ : E2 => ⟪ξ, e1⟫_ℝ) (𝓕 φ) :=
    SchwartzMap.fourier_lineDerivOp_eq φ e1
  have hfd_apply : ∀ ξ : E2, (𝓕 (LineDeriv.lineDerivOp e1 φ)) ξ =
      (2 * Real.pi * Complex.I) * (ξ 1 : ℂ) * (𝓕 φ) ξ := by
    intro ξ
    rw [hfd]
    change (2 * Real.pi * Complex.I) *
      (SchwartzMap.smulLeftCLM ℂ (fun ξ : E2 => ⟪ξ, e1⟫_ℝ) (𝓕 φ) ξ) = _
    rw [SchwartzMap.smulLeftCLM_apply hinner_tg]
    dsimp only
    rw [inner_e1, Complex.real_smul]
    ring
  have hinv1 : (∫ ξ : E2, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) *
      ((2 * Real.pi * Complex.I) * (ξ 1 : ℂ) * (𝓕 φ) ξ)) = fderiv ℝ φ x e1 := by
    have h1 : (𝓕⁻ (𝓕 (LineDeriv.lineDerivOp e1 φ))) x = fderiv ℝ φ x e1 := by
      rw [FourierPair.fourierInv_fourier_eq]
      rfl
    rw [← h1, fourierInv_schwartz_eq_integral]
    congr 1
    ext ξ
    rw [hfd_apply ξ]
  have hint0 : Integrable (fun ξ : E2 =>
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * (𝓕 φ) ξ) volume := by
    have hnorm : ∀ ξ : E2,
        ‖Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * (𝓕 φ) ξ‖ = ‖(𝓕 φ) ξ‖ := by
      intro ξ
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (𝓕 φ).integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => (hnorm ξ).le)
    exact ((Complex.continuous_exp.comp (by fun_prop)).mul (𝓕 φ).continuous).aestronglyMeasurable
  have hint1 : Integrable (fun ξ : E2 =>
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) *
        ((2 * Real.pi * Complex.I) * (ξ 1 : ℂ) * (𝓕 φ) ξ)) volume := by
    have hg : Integrable (fun ξ : E2 => (𝓕 (LineDeriv.lineDerivOp e1 φ)) ξ) volume :=
      (𝓕 (LineDeriv.lineDerivOp e1 φ)).integrable
    have heq : (fun ξ : E2 => Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) *
        ((2 * Real.pi * Complex.I) * (ξ 1 : ℂ) * (𝓕 φ) ξ)) =
        fun ξ : E2 => Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) *
          (𝓕 (LineDeriv.lineDerivOp e1 φ)) ξ := by
      ext ξ; rw [hfd_apply ξ]
    rw [heq]
    refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((Complex.continuous_exp.comp (by fun_prop)).mul
        (𝓕 (LineDeriv.lineDerivOp e1 φ)).continuous).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : (fun ξ : E2 =>
      Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) *
        (((2 * Real.pi * coeff1 x * ξ 1 : ℝ) : ℂ) - Complex.I * (coeff0 x : ℂ)) * (𝓕 φ) ξ) =
      fun ξ : E2 =>
        ((-Complex.I * (coeff1 x : ℂ)) *
          (Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) *
            ((2 * Real.pi * Complex.I) * (ξ 1 : ℂ) * (𝓕 φ) ξ))) +
        ((-Complex.I * (coeff0 x : ℂ)) *
          (Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) * (𝓕 φ) ξ)) := by
    ext ξ
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsplit, integral_add (hint1.const_mul _) (hint0.const_mul _),
    integral_const_mul, integral_const_mul, hinv1, hinv0]
  ring

noncomputable def schwartzSubmodule : Submodule ℂ H2 :=
  LinearMap.range (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E2)).toLinearMap

noncomputable def opA : H2 →ₗ.[ℂ] H2 where
  domain := schwartzSubmodule
  toFun :=
    { toFun := fun v => (opSchwartzCLM v.2.choose).toLp 2 volume
      map_add' := fun u v => by
        have hu : u.2.choose.toLp 2 volume = u.1 := u.2.choose_spec
        have hv : v.2.choose.toLp 2 volume = v.1 := v.2.choose_spec
        have huv : (u + v).2.choose.toLp 2 volume = (u + v).1 := (u + v).2.choose_spec
        have heq : (u + v).2.choose = u.2.choose + v.2.choose := by
          apply SchwartzMap.injective_toLp 2 (volume : Measure E2)
          change (u + v).2.choose.toLp 2 volume = (u.2.choose + v.2.choose).toLp 2 volume
          rw [huv]
          change u.1 + v.1 = (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (u.2.choose + v.2.choose)
          rw [map_add]
          exact congrArg₂ (· + ·) hu.symm hv.symm
        rw [heq, map_add]
        rfl
      map_smul' := fun c u => by
        have hu : u.2.choose.toLp 2 volume = u.1 := u.2.choose_spec
        have hcu : (c • u).2.choose.toLp 2 volume = (c • u).1 := (c • u).2.choose_spec
        have heq : (c • u).2.choose = c • u.2.choose := by
          apply SchwartzMap.injective_toLp 2 (volume : Measure E2)
          change (c • u).2.choose.toLp 2 volume = (c • u.2.choose).toLp 2 volume
          rw [hcu]
          change c • u.1 = (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (c • u.2.choose)
          rw [map_smul]
          exact congrArg (c • ·) hu.symm
        rw [heq, map_smul]
        rfl }

lemma opA_apply (φ : 𝓢(E2, ℂ)) (h : φ.toLp 2 volume ∈ opA.domain) :
    opA ⟨φ.toLp 2 volume, h⟩ = (opSchwartzCLM φ).toLp 2 volume := by
  change (opSchwartzCLM h.choose).toLp 2 volume = (opSchwartzCLM φ).toLp 2 volume
  have heq : h.choose = φ := SchwartzMap.injective_toLp 2 (volume : Measure E2) h.choose_spec
  rw [heq]

lemma hasSchwartzAction_opA : HasSchwartzAction opA symA := by
  refine ⟨fun v => Iff.rfl, fun φ h => ⟨opSchwartzCLM φ, fun x => (quantize_symA_eq φ x).symm,
    opA_apply φ h⟩⟩

/-! ### Section 4: Unitary group `U : ℝ → H2 ≃ₗᵢ[ℂ] H2` -/

noncomputable def uFun (t : ℝ) (f : E2 → ℂ) (v : E2) : ℂ :=
  (Real.sqrt (jac t (v 0) (v 1)) : ℂ) * f (flow t v)

lemma uFun_zero (f : E2 → ℂ) (v : E2) : uFun 0 f v = f v := by
  simp [uFun]

lemma uFun_add (s t : ℝ) (f : E2 → ℂ) (v : E2) :
    uFun s (uFun t f) v = uFun (s + t) f v := by
  unfold uFun
  rw [flow_add, add_comm t s]
  have h0 : (flow s v) 0 = v 0 := rfl
  have h1 : (flow s v) 1 = flowY s (v 0) (v 1) := rfl
  rw [h0, h1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (jac_pos s (v 0) (v 1)).le]
  have hjac : jac s (v 0) (v 1) * jac t (v 0) (flowY s (v 0) (v 1)) = jac (s + t) (v 0) (v 1) := by
    rw [mul_comm, jac_add t s (v 0) (v 1), add_comm]
  rw [hjac]

lemma flow_quasiMeasurePreserving (t : ℝ) :
    Measure.QuasiMeasurePreserving (flow t) (volume : Measure E2) volume := by
  refine ⟨(contDiff_flow t).continuous.measurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol => ?_
  rw [Measure.map_apply (contDiff_flow t).continuous.measurable hs]
  have hpre : flow t ⁻¹' s = flow (-t) '' s := by
    ext v
    simp only [mem_preimage, mem_image]
    constructor
    · intro hv; exact ⟨flow t v, hv, by rw [flow_add]; simp⟩
    · rintro ⟨w, hw, rfl⟩; rwa [flow_add, add_neg_cancel, flow_zero]
  rw [hpre]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E2) hs
    (fun x _ => ((contDiff_flow (-t)).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (flow_bijective (-t)).1.injOn]
  rw [Measure.restrict_eq_zero.mpr hvol]
  simp

lemma lintegral_comp_flow (t : ℝ) (g : E2 → ℝ≥0∞) :
    ∫⁻ v : E2, ENNReal.ofReal (jac t (v 0) (v 1)) * g (flow t v) ∂volume =
      ∫⁻ v : E2, g v ∂volume := by
  have himg := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E2)
    (s := Set.univ) MeasurableSet.univ
    (fun x _ => ((contDiff_flow t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (flow_bijective t).1.injOn g
  have hsurj : flow t '' Set.univ = Set.univ := Set.image_univ.trans (flow_bijective t).2.range_eq
  rw [hsurj, Measure.restrict_univ] at himg
  rw [himg]
  congr 1
  ext v
  rw [det_fderiv_flow, abs_of_pos (jac_pos t (v 0) (v 1))]

lemma eLpNorm_uFun (t : ℝ) (f : E2 → ℂ) :
    eLpNorm (uFun t f) 2 (volume : Measure E2) = eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1
  have heq : (fun v : E2 => ‖uFun t f v‖ₑ ^ (2 : ℝ)) =
      fun v : E2 => ENNReal.ofReal (jac t (v 0) (v 1)) * ‖f (flow t v)‖ₑ ^ (2 : ℝ) := by
    ext v
    unfold uFun
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.rpow_two, sq,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (jac_pos t (v 0) (v 1)).le]
  simp only [ENNReal.toReal_ofNat]
  rw [heq]
  exact lintegral_comp_flow t (fun v => ‖f v‖ₑ ^ (2 : ℝ))

lemma aestronglyMeasurable_uFun {t : ℝ} {f : E2 → ℂ}
    (hf : AEStronglyMeasurable f (volume : Measure E2)) :
    AEStronglyMeasurable (uFun t f) (volume : Measure E2) := by
  have hsqrt : Continuous (fun v : E2 => (Real.sqrt (jac t (v 0) (v 1)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((contDiff_sqrt_jac.continuous).comp
        (continuous_const.prodMk (proj0.continuous.prodMk proj1.continuous)))
  exact hsqrt.aestronglyMeasurable.mul (hf.comp_quasiMeasurePreserving (flow_quasiMeasurePreserving t))

lemma memLp_uFun {t : ℝ} {f : E2 → ℂ} (hf : MemLp f 2 (volume : Measure E2)) :
    MemLp (uFun t f) 2 (volume : Measure E2) :=
  ⟨aestronglyMeasurable_uFun hf.1, by rw [eLpNorm_uFun]; exact hf.2⟩

lemma uFun_ae_eq {t : ℝ} {f g : E2 → ℂ} (h : f =ᵐ[volume] g) :
    uFun t f =ᵐ[volume] uFun t g := by
  filter_upwards [(flow_quasiMeasurePreserving t).ae_eq_comp h] with v hv
  exact congrArg (fun z => (Real.sqrt (jac t (v 0) (v 1)) : ℂ) * z) hv

noncomputable def U_fun (t : ℝ) (v : H2) : H2 :=
  (memLp_uFun (t := t) (Lp.memLp v)).toLp (uFun t v)

lemma U_fun_norm (t : ℝ) (v : H2) : ‖U_fun t v‖ = ‖v‖ := by
  have h1 : ‖U_fun t v‖ = (eLpNorm (U_fun t v) 2 (volume : Measure E2)).toReal := Lp.norm_def _
  have h2 : ‖v‖ = (eLpNorm v 2 (volume : Measure E2)).toReal := Lp.norm_def _
  rw [h1, h2]
  dsimp only [U_fun]
  rw [eLpNorm_congr_ae (memLp_uFun (t := t) (Lp.memLp v)).coeFn_toLp, eLpNorm_uFun]

noncomputable def U_iso (t : ℝ) : H2 →ₗᵢ[ℂ] H2 where
  toFun := U_fun t
  map_add' u v := by
    apply Lp.ext
    have h1 := (memLp_uFun (t := t) (Lp.memLp (u + v))).coeFn_toLp
    have h2 := (memLp_uFun (t := t) (Lp.memLp u)).coeFn_toLp
    have h3 := (memLp_uFun (t := t) (Lp.memLp v)).coeFn_toLp
    have hadd := Lp.coeFn_add u v
    have hadd2 := Lp.coeFn_add (U_fun t u) (U_fun t v)
    filter_upwards [h1, h2, h3, uFun_ae_eq (t := t) hadd, hadd2] with x hx1 hx2 hx3 hxa hxadd
    simp only [Pi.add_apply] at hxadd ⊢
    change (U_fun t (u + v) : E2 → ℂ) x = (U_fun t u + U_fun t v : H2) x
    rw [hxadd]
    dsimp only [U_fun]
    rw [hx1, hxa, hx2, hx3]
    unfold uFun; simp [mul_add]
  map_smul' c u := by
    apply Lp.ext
    have h1 := (memLp_uFun (t := t) (Lp.memLp (c • u))).coeFn_toLp
    have h2 := (memLp_uFun (t := t) (Lp.memLp u)).coeFn_toLp
    have hsm := Lp.coeFn_smul c u
    have hsm2 := Lp.coeFn_smul c (U_fun t u)
    filter_upwards [h1, h2, uFun_ae_eq (t := t) hsm, hsm2] with x hx1 hx2 hxs hxsm
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hxsm ⊢
    change (U_fun t (c • u) : E2 → ℂ) x = (c • U_fun t u : H2) x
    rw [hxsm]
    dsimp only [U_fun]
    rw [hx1, hxs, hx2]
    unfold uFun; simp [mul_left_comm]
  norm_map' := U_fun_norm t

lemma coeFn_U_iso (t : ℝ) (v : H2) : (U_iso t v : E2 → ℂ) =ᵐ[volume] uFun t v :=
  (memLp_uFun (t := t) (Lp.memLp v)).coeFn_toLp

lemma U_iso_zero (v : H2) : U_iso 0 v = v := by
  apply Lp.ext
  filter_upwards [coeFn_U_iso 0 v] with x hx
  rw [hx, uFun_zero]

lemma U_iso_add (s t : ℝ) (v : H2) : U_iso (s + t) v = U_iso s (U_iso t v) := by
  apply Lp.ext
  filter_upwards [coeFn_U_iso (s + t) v, coeFn_U_iso s (U_iso t v),
    uFun_ae_eq (t := s) (coeFn_U_iso t v)] with x h1 h2 h3
  rw [h1, h2, h3, uFun_add]

noncomputable def U (t : ℝ) : H2 ≃ₗᵢ[ℂ] H2 :=
  LinearIsometryEquiv.ofLinearIsometry (U_iso t) (U_iso (-t))
    (by
      ext1 v
      change U_iso t (U_iso (-t) v) = v
      rw [← U_iso_add, add_neg_cancel, U_iso_zero])
    (by
      ext1 v
      change U_iso (-t) (U_iso t v) = v
      rw [← U_iso_add, neg_add_cancel, U_iso_zero])

lemma coeFn_U (t : ℝ) (v : H2) : (U t v : E2 → ℂ) =ᵐ[volume] uFun t v :=
  coeFn_U_iso t v

lemma U_zero (v : H2) : U 0 v = v := U_iso_zero v

lemma U_add (s t : ℝ) (v : H2) : U (s + t) v = U s (U t v) := U_iso_add s t v

lemma complex_inner_self (z : ℂ) : ⟪z, z⟫_ℂ = (‖z‖ ^ 2 : ℂ) := by
  rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp

lemma complex_inner_eq (a b : ℂ) : ⟪a, b⟫_ℂ = starRingEnd ℂ a * b := by
  rw [RCLike.inner_apply, mul_comm]

lemma isBoundedBilinearMap_complex_inner :
    IsBoundedBilinearMap ℝ (fun p : H2 × H2 => ⟪p.1, p.2⟫_ℂ) where
  add_left x₁ x₂ y := inner_add_left x₁ x₂ y
  smul_left r x y := by
    have h : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
    rw [h, inner_smul_left, Complex.conj_ofReal, Complex.real_smul]
  add_right x y₁ y₂ := inner_add_right x y₁ y₂
  smul_right r x y := by
    have h : r • y = (r : ℂ) • y := (Complex.coe_smul r y).symm
    rw [h, inner_smul_right, Complex.real_smul]
  bound := ⟨1, zero_lt_one, fun x y => by simpa using norm_inner_le_norm x y⟩

lemma hasDerivAt_complex_inner {f g : ℝ → H2} {f' g' : H2} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ => ⟪f s, g s⟫_ℂ) (⟪f t, g'⟫_ℂ + ⟪f', g t⟫_ℂ) t := by
  have hfd := isBoundedBilinearMap_complex_inner.hasFDerivAt (f t, g t)
  have hcomp := hfd.comp_hasDerivAt t (hf.prodMk hg)
  refine hcomp.congr_deriv ?_
  simp [IsBoundedBilinearMap.deriv_apply]

lemma integral_Ioi_comp_add_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (s : ℝ) :
    (∫ t in Ioi (0 : ℝ), f (t + s) ∂volume) = ∫ τ in Ioi s, f τ ∂volume := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heq : (Ioi (0 : ℝ)).indicator (fun t => f (t + s)) =
      fun t => (Ioi s).indicator f (t + s) := by
    ext t
    by_cases ht : (0 : ℝ) < t
    · have hts : s < t + s := by linarith
      simp [Set.indicator_of_mem, mem_Ioi, ht, hts]
    · have hts : ¬ s < t + s := by linarith
      simp [Set.indicator_of_notMem, mem_Ioi, ht, hts]
  rw [heq]
  exact integral_add_right_eq_self ((Ioi s).indicator f) s

lemma norm_U_sub_le_integral_of_compact {f : E2 → ℂ} (hf_c : HasCompactSupport f)
    (hf_cont : Continuous f) :
    Tendsto (fun t : ℝ => U t ((hf_cont.memLp_of_hasCompactSupport hf_c (p := 2) (μ := volume)).toLp f))
      (nhds 0) (nhds ((hf_cont.memLp_of_hasCompactSupport hf_c (p := 2) (μ := volume)).toLp f)) := by
  obtain ⟨R, hR⟩ := hf_c.isCompact.isBounded.subset_closedBall (0 : E2)
  let R' : ℝ := max R 0 + Real.pi + 1
  let K : Set E2 := Metric.closedBall (0 : E2) R'
  have hK_compact : IsCompact K := isCompact_closedBall 0 R'
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := hK_compact.measure_lt_top
  have hsupp : ∀ (t : ℝ) (v : E2), v ∉ K → uFun t f v = 0 := by
    intro t v hv
    have hf0 : f (flow t v) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply hv
      have hbd : ‖flow t v‖ ≤ R := by
        have := hR hmem
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hdiff : ‖flow t v - v‖ ≤ Real.pi := by
        have hsq : ‖flow t v - v‖ ^ 2 = (flowY t (v 0) (v 1) - v 1) ^ 2 := by
          rw [norm_sq_E2]
          simp [flow]
        calc ‖flow t v - v‖ = Real.sqrt (‖flow t v - v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = |flowY t (v 0) (v 1) - v 1| := by rw [hsq, Real.sqrt_sq_eq_abs]
          _ ≤ Real.pi := abs_flowY_sub_le_pi t (v 0) (v 1)
      have hv_norm : ‖v‖ ≤ R' := by
        have htri : ‖v‖ ≤ ‖flow t v‖ + ‖flow t v - v‖ := by
          have := norm_sub_le (flow t v) (flow t v - v)
          simpa using this
        have : R ≤ max R 0 := le_max_left R 0
        linarith
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hv_norm
    simp [uFun, hf0]
  let G : ℝ × E2 → ℝ := fun p => ‖uFun p.1 f p.2 - f p.2‖ ^ 2
  have hG_cont : Continuous G := by
    have hu_cont : Continuous (fun p : ℝ × E2 => uFun p.1 f p.2) := by
      unfold uFun
      refine (Complex.continuous_ofReal.comp ((contDiff_sqrt_jac.continuous).comp
        (continuous_fst.prodMk ((proj0.continuous.comp continuous_snd).prodMk
          (proj1.continuous.comp continuous_snd))))).mul ?_
      exact hf_cont.comp contDiff_flow_prod.continuous
    exact ((hu_cont.sub (hf_cont.comp continuous_snd)).norm).pow 2
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).prod hK_compact).exists_bound_of_continuousOn
      hG_cont.continuousOn
  have hdom_int : Integrable (K.indicator (fun _ : E2 => max M 0)) volume :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  have htend_int : Tendsto (fun t : ℝ => ∫ v : E2, G (t, v) ∂volume) (nhds 0)
      (nhds (∫ v : E2, G (0, v) ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => max M 0))
      ?_ ?_ hdom_int ?_
    · exact Filter.Eventually.of_forall fun t =>
        (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
      refine Filter.Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ K
      · rw [Set.indicator_of_mem hv]
        have h1 := hM (t, v) ⟨ht, hv⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1 ⊢
        exact h1.trans (le_max_left M 0)
      · rw [Set.indicator_of_notMem hv, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hfv : f v = 0 := by simpa [uFun_zero] using hsupp 0 v hv
        have h0 : G (t, v) = 0 := by simp [G, hsupp t v hv, hfv]
        rw [h0]
    · refine Filter.Eventually.of_forall fun v => ?_
      exact (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
  have hG0 : (∫ v : E2, G (0, v) ∂volume) = 0 := by
    have : (fun v : E2 => G (0, v)) = fun _ => 0 := by
      ext v; simp [G, uFun_zero]
    rw [this, integral_zero]
  rw [hG0] at htend_int
  have hmem : MemLp f 2 (volume : Measure E2) := hf_cont.memLp_of_hasCompactSupport hf_c
  set v0 : H2 := hmem.toLp f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ t : ℝ, ‖U t v0 - v0‖ = Real.sqrt (∫ v : E2, G (t, v) ∂volume) := by
    intro t
    have hdiff_ae : ((U t v0 - v0 : H2) : E2 → ℂ) =ᵐ[volume] fun v => uFun t f v - f v := by
      filter_upwards [Lp.coeFn_sub (U t v0) v0, coeFn_U t v0,
        uFun_ae_eq (t := t) hmem.coeFn_toLp, hmem.coeFn_toLp] with x h1 h2 h3 h4
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2, h3, h4]
    have hsq : ‖U t v0 - v0‖ ^ 2 = ∫ v : E2, G (t, v) ∂volume := by
      rw [← Complex.ofReal_inj]
      have hin : ⟪U t v0 - v0, U t v0 - v0⟫_ℂ =
          ∫ v : E2, ⟪(U t v0 - v0 : H2) v, (U t v0 - v0 : H2) v⟫_ℂ ∂volume :=
        L2.inner_def (U t v0 - v0) (U t v0 - v0)
      rw [@inner_self_eq_norm_sq_to_K ℂ H2 _ _ _ (U t v0 - v0)] at hin
      simp only [Complex.coe_algebraMap] at hin
      rw [Complex.ofReal_pow, hin]
      have hcongr : (∫ v : E2, ⟪(U t v0 - v0 : H2) v, (U t v0 - v0 : H2) v⟫_ℂ ∂volume) =
          ∫ v : E2, (G (t, v) : ℂ) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hdiff_ae] with x hx
        rw [hx, complex_inner_self, ← Complex.ofReal_pow]
      rw [hcongr]
      exact integral_ofReal (𝕜 := ℂ)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm_eq]
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt (∫ v : E2, G (t, v) ∂volume)) (nhds 0)
      (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp htend_int
  rwa [Real.sqrt_zero] at hsqrt

lemma continuous_U (v : H2) : Continuous (fun t : ℝ => U t v) := by
  rw [continuous_iff_continuousAt]
  intro t0
  suffices h0 : Tendsto (fun h : ℝ => U h v) (nhds 0) (nhds v) by
    have hshift : Tendsto (fun t : ℝ => U (t - t0) v) (nhds t0) (nhds v) := by
      have hsub : Tendsto (fun t : ℝ => t - t0) (nhds t0) (nhds (t0 - t0)) :=
        (continuous_id.sub continuous_const).tendsto t0
      rw [sub_self] at hsub
      exact h0.comp hsub
    have hact := ((U t0).continuous.tendsto v).comp hshift
    refine hact.congr fun t => ?_
    simp only [Function.comp_apply, ← U_add, add_sub_cancel]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg_supp, hg_cd, hg_close⟩ :=
    MemLp.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num)
      (Lp.memLp v) (by positivity : 0 < ε / 3)
  have hg_mem : MemLp g 2 (volume : Measure E2) := hg_cd.continuous.memLp_of_hasCompactSupport hg_supp
  let gLp : H2 := hg_mem.toLp g
  have hdist : ‖v - gLp‖ ≤ ε / 3 := by
    have hae : ((v - gLp : H2) : E2 → ℂ) =ᵐ[volume] (v : E2 → ℂ) - g := by
      filter_upwards [Lp.coeFn_sub v gLp, hg_mem.coeFn_toLp] with x h1 h2
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2]
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    calc (eLpNorm ((v : E2 → ℂ) - g) 2 volume).toReal
        ≤ (ENNReal.ofReal (ε / 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_close
      _ = ε / 3 := ENNReal.toReal_ofReal (by positivity)
  have hg_tend := Metric.tendsto_nhds.mp (norm_U_sub_le_integral_of_compact hg_supp hg_cd.continuous)
    (ε / 3) (by positivity)
  filter_upwards [hg_tend] with h hh
  rw [dist_eq_norm] at hh ⊢
  have hsplit : U h v - v = U h (v - gLp) + (U h gLp - gLp) + (gLp - v) := by
    rw [map_sub]; abel
  calc ‖U h v - v‖
      ≤ ‖U h (v - gLp) + (U h gLp - gLp)‖ + ‖gLp - v‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖U h (v - gLp)‖ + ‖U h gLp - gLp‖ + ‖gLp - v‖ := by
        linarith [norm_add_le (U h (v - gLp)) (U h gLp - gLp)]
    _ = ‖v - gLp‖ + ‖U h gLp - gLp‖ + ‖v - gLp‖ := by
        rw [(U h).norm_map, norm_sub_rev gLp v]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Section 5: Infinitesimal generator `B`, self-adjointness, core `C_c^∞`, and `opA.closure = B` -/

lemma U_hasDerivAt_at (v w : H2) (h : HasDerivAt (fun s => U s v) (Complex.I • w) 0) (t : ℝ) :
    HasDerivAt (fun s => U s v) (Complex.I • U t w) t := by
  have hshift : HasDerivAt (fun s => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h1 : HasDerivAt (fun s => U (s - t) v) (Complex.I • w) t := by
    have hc := h.hasFDerivAt.comp_hasDerivAt_of_eq t hshift (sub_self t).symm
    refine hc.congr_deriv ?_
    simp
  let UtL : H2 →L[ℝ] H2 := (U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h2 := (UtL.hasFDerivAt (x := v)).comp_hasDerivAt_of_eq t h1 (by simp [U_zero])
  have heq : (UtL ∘ fun s => U (s - t) v) = fun s => U s v := funext fun s => by
    change U t (U (s - t) v) = U s v
    rw [← U_add, add_sub_cancel]
  rw [heq] at h2
  refine h2.congr_deriv ?_
  change (U t) (Complex.I • w) = Complex.I • U t w
  exact map_smul (U t) Complex.I w

noncomputable def genDomain : Submodule ℂ H2 where
  carrier := {v : H2 | ∃ w : H2, HasDerivAt (fun t : ℝ => U t v) (Complex.I • w) 0}
  zero_mem' := ⟨0, by
    have h0 : (fun t : ℝ => U t 0) = fun _ => (0 : H2) := funext fun t => map_zero (U t)
    rw [h0, smul_zero]
    exact hasDerivAt_const (0 : ℝ) (0 : H2)⟩
  add_mem' := fun {u v} ⟨wu, hu⟩ ⟨wv, hv⟩ => ⟨wu + wv, by
    have h := (hu.add hv).congr_deriv (smul_add Complex.I wu wv).symm
    have heq : ((fun t : ℝ => U t u) + fun t : ℝ => U t v) = fun t : ℝ => U t (u + v) :=
      funext fun t => (map_add (U t) u v).symm
    rwa [heq] at h⟩
  smul_mem' := fun c {u} ⟨wu, hu⟩ => ⟨c • wu, by
    have h := (hu.const_smul c).congr_deriv (smul_comm c Complex.I wu)
    have heq : (c • fun t : ℝ => U t u) = fun t : ℝ => U t (c • u) :=
      funext fun t => (map_smul (U t) c u).symm
    rwa [heq] at h⟩

noncomputable def opB : H2 →ₗ.[ℂ] H2 where
  domain := genDomain
  toFun :=
    { toFun := fun v => v.2.choose
      map_add' := fun u v => by
        have h1 : HasDerivAt (fun t : ℝ => U t (u + v : H2))
            (Complex.I • (u + v).2.choose) 0 := (u + v).2.choose_spec
        have h2 : HasDerivAt (fun t : ℝ => U t (u + v : H2))
            (Complex.I • (u.2.choose + v.2.choose)) 0 := by
          have ha := (u.2.choose_spec.add v.2.choose_spec).congr_deriv
            (smul_add Complex.I u.2.choose v.2.choose).symm
          have heq : ((fun t : ℝ => U t u.1) + fun t : ℝ => U t v.1) =
              fun t : ℝ => U t (u + v : H2) :=
            funext fun t => (map_add (U t) u.1 v.1).symm
          rwa [heq] at ha
        exact smul_right_injective H2 Complex.I_ne_zero (h1.unique h2)
      map_smul' := fun c u => by
        have h1 : HasDerivAt (fun t : ℝ => U t (c • u : H2))
            (Complex.I • (c • u).2.choose) 0 := (c • u).2.choose_spec
        have h2 : HasDerivAt (fun t : ℝ => U t (c • u : H2))
            (Complex.I • (c • u.2.choose)) 0 := by
          have hs := (u.2.choose_spec.const_smul c).congr_deriv
            (smul_comm c Complex.I u.2.choose)
          have heq : (c • fun t : ℝ => U t u.1) = fun t : ℝ => U t (c • u : H2) :=
            funext fun t => (map_smul (U t) c u.1).symm
          rwa [heq] at hs
        exact smul_right_injective H2 Complex.I_ne_zero (h1.unique h2) }

lemma opB_spec (v : opB.domain) :
    HasDerivAt (fun t : ℝ => U t v.1) (Complex.I • opB v) 0 := v.2.choose_spec

lemma opB_eq_of_hasDerivAt {v : opB.domain} {w : H2}
    (h : HasDerivAt (fun t : ℝ => U t v.1) (Complex.I • w) 0) : opB v = w :=
  smul_right_injective H2 Complex.I_ne_zero ((opB_spec v).unique h)

lemma generatedBy_U_opB : GeneratedBy U opB := by
  refine ⟨U_zero, U_add, continuous_U, fun v w => ?_⟩
  constructor
  · intro h
    refine ⟨⟨w, h⟩, opB_eq_of_hasDerivAt h⟩
  · rintro ⟨hv, rfl⟩
    exact opB_spec ⟨v, hv⟩

lemma opB_isFormalAdjoint : opB.IsFormalAdjoint opB := by
  intro u v
  have hconst : (fun t : ℝ => ⟪U t u.1, U t v.1⟫_ℂ) = fun _ => ⟪u.1, v.1⟫_ℂ :=
    funext fun t => (U t).inner_map_map u.1 v.1
  have h0 : HasDerivAt (fun t : ℝ => ⟪U t u.1, U t v.1⟫_ℂ) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  have h1 : HasDerivAt (fun t : ℝ => ⟪U t u.1, U t v.1⟫_ℂ)
      (⟪U 0 u.1, Complex.I • opB v⟫_ℂ + ⟪Complex.I • opB u, U 0 v.1⟫_ℂ) 0 :=
    hasDerivAt_complex_inner (opB_spec u) (opB_spec v)
  have hzero := h1.unique h0
  rw [U_zero, U_zero, inner_smul_right, inner_smul_left, Complex.conj_I] at hzero
  have hfac : Complex.I * (⟪u.1, opB v⟫_ℂ - ⟪opB u, v.1⟫_ℂ) = 0 := by
    linear_combination hzero
  have hsub : ⟪u.1, opB v⟫_ℂ - ⟪opB u, v.1⟫_ℂ = 0 :=
    (mul_eq_zero.mp hfac).resolve_left Complex.I_ne_zero
  exact (sub_eq_zero.mp hsub).symm

/-- Bochner-integral resolvent `∫_{0}^∞ e^{-t} U(σ t) h dt` for `σ = ±1`. -/
lemma integrableOn_exp_neg_U (σ : ℝ) (h : H2) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) • U (σ * t) h) (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-t) • U (σ * t) h) :=
    (Real.continuous_exp.comp continuous_neg).smul
      ((continuous_U h).comp (continuous_const.mul continuous_id))
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖h‖) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).mul_const ‖h‖
  refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), (U (σ * t)).norm_map]

lemma opB_surj_add_I (h : H2) :
    ∃ u : opB.domain, opB u + Complex.I • u.1 = h := by
  let f : ℝ → H2 := fun t => Real.exp (-t) • U t h
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    simpa [f] using integrableOn_exp_neg_U 1 h
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp continuous_neg).smul (continuous_U h)
  let w : H2 := ∫ t in Ioi (0 : ℝ), f t
  have hshift_eq : ∀ s : ℝ, U s w =
      Real.exp s • (w - ∫ t in (0 : ℝ)..s, f t) := by
    intro s
    let UsL : H2 →L[ℝ] H2 := (U s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hmap : U s w = ∫ t in Ioi (0 : ℝ), U s (f t) :=
      (UsL.integral_comp_comm hf_int).symm
    have htrans : (∫ t in Ioi (0 : ℝ), U s (f t)) =
        Real.exp s • ∫ τ in Ioi s, f τ := by
      have h1 : (fun t : ℝ => U s (f t)) = fun t => Real.exp s • f (t + s) := funext fun t => by
        dsimp only [f]
        have hm : U s (Real.exp (-t) • U t h) = Real.exp (-t) • U s (U t h) :=
          map_smul UsL (Real.exp (-t)) (U t h)
        rw [hm, ← U_add, add_comm s t, smul_smul, ← Real.exp_add]
        congr 2; ring
      rw [h1, integral_smul, integral_Ioi_comp_add_right]
    rw [hmap, htrans]
    congr 1
    have hf_int_s : IntegrableOn f (Ioi s) volume := by
      have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖h‖) (Ioi s) volume :=
        (integrableOn_exp_neg_Ioi s).mul_const ‖h‖
      refine hdom.mono' hf_cont.aestronglyMeasurable.restrict ?_
      filter_upwards with t
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), (U t).norm_map]
    by_cases hs : 0 ≤ s
    · have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioi s) := Ioc_disjoint_Ioi_same
      have hIoc : IntegrableOn f (Ioc (0 : ℝ) s) volume := hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hadd := setIntegral_union hdisj measurableSet_Ioi hIoc hf_int_s
      rw [← hunion] at hadd
      rw [intervalIntegral.integral_of_le hs]
      exact eq_sub_of_add_eq' hadd.symm
    · push Not at hs
      have hunion : Ioi s = Ioc s 0 ∪ Ioi (0 : ℝ) := (Ioc_union_Ioi_eq_Ioi hs.le).symm
      have hdisj : Disjoint (Ioc s 0) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi_same
      have hIoc : IntegrableOn f (Ioc s 0) volume := hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hadd := setIntegral_union hdisj measurableSet_Ioi hIoc hf_int
      rw [← hunion] at hadd
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs.le, sub_neg_eq_add, add_comm]
      exact hadd
  have hderiv_w : HasDerivAt (fun s : ℝ => U s w) (w - h) 0 := by
    have heq : (fun s : ℝ => U s w) = fun s => Real.exp s • (w - ∫ t in (0 : ℝ)..s, f t) :=
      funext hshift_eq
    rw [heq]
    have hftc : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..s, f t) (f 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
        (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    have hsub : HasDerivAt (fun s : ℝ => w - ∫ t in (0 : ℝ)..s, f t) (-f 0) 0 :=
      ((hasDerivAt_const (0 : ℝ) w).sub hftc).congr_deriv (zero_sub (f 0))
    have hsm := (Real.hasDerivAt_exp 0).smul hsub
    refine hsm.congr_deriv ?_
    simp only [Real.exp_zero, one_smul, intervalIntegral.integral_same, sub_zero, f, neg_zero,
      U_zero]
    abel
  have hderiv_u : HasDerivAt (fun s : ℝ => U s ((-Complex.I) • w))
      (Complex.I • (h - Complex.I • ((-Complex.I) • w))) 0 := by
    have h1 := hderiv_w.const_smul (-Complex.I)
    have heq : ((-Complex.I) • fun s : ℝ => U s w) = fun s : ℝ => U s ((-Complex.I) • w) :=
      funext fun s => (map_smul (U s) (-Complex.I) w).symm
    rw [heq] at h1
    refine h1.congr_deriv ?_
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    have hI : Complex.I * Complex.I * -Complex.I = Complex.I := by
      rw [Complex.I_mul_I]; ring
    rw [hI]
    module
  refine ⟨⟨(-Complex.I) • w, ⟨h - Complex.I • ((-Complex.I) • w), hderiv_u⟩⟩, ?_⟩
  have heq := opB_eq_of_hasDerivAt (v := ⟨(-Complex.I) • w, ⟨h - Complex.I • ((-Complex.I) • w), hderiv_u⟩⟩) hderiv_u
  rw [heq]
  abel

lemma opB_surj_sub_I (h : H2) :
    ∃ u : opB.domain, opB u - Complex.I • u.1 = h := by
  let f : ℝ → H2 := fun t => Real.exp (-t) • U (-t) h
  have hf_int : IntegrableOn f (Ioi 0) volume := by
    simpa [f] using integrableOn_exp_neg_U (-1) h
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp continuous_neg).smul ((continuous_U h).comp continuous_neg)
  let w : H2 := ∫ t in Ioi (0 : ℝ), f t
  have hshift_eq : ∀ s : ℝ, U s w =
      Real.exp (-s) • (w - ∫ t in (0 : ℝ)..(-s), f t) := by
    intro s
    let UsL : H2 →L[ℝ] H2 := (U s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hmap : U s w = ∫ t in Ioi (0 : ℝ), U s (f t) :=
      (UsL.integral_comp_comm hf_int).symm
    have htrans : (∫ t in Ioi (0 : ℝ), U s (f t)) =
        Real.exp (-s) • ∫ τ in Ioi (-s), f τ := by
      have h1 : (fun t : ℝ => U s (f t)) = fun t => Real.exp (-s) • f (t + (-s)) := funext fun t => by
        dsimp only [f]
        have hm : U s (Real.exp (-t) • U (-t) h) = Real.exp (-t) • U s (U (-t) h) :=
          map_smul UsL (Real.exp (-t)) (U (-t) h)
        rw [hm, ← U_add, smul_smul, ← Real.exp_add]
        have harg : s + -t = -(t + -s) := by ring
        have hexp : -s + -(t + -s) = -t := by ring
        rw [harg, hexp]
      rw [h1, integral_smul, integral_Ioi_comp_add_right]
    rw [hmap, htrans]
    congr 1
    have hf_int_s : IntegrableOn f (Ioi (-s)) volume := by
      have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖h‖) (Ioi (-s)) volume :=
        (integrableOn_exp_neg_Ioi (-s)).mul_const ‖h‖
      refine hdom.mono' hf_cont.aestronglyMeasurable.restrict ?_
      filter_upwards with t
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), (U (-t)).norm_map]
    by_cases hs : 0 ≤ -s
    · have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) (-s) ∪ Ioi (-s) := (Ioc_union_Ioi_eq_Ioi hs).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) (-s)) (Ioi (-s)) := Ioc_disjoint_Ioi_same
      have hIoc : IntegrableOn f (Ioc (0 : ℝ) (-s)) volume := hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hadd := setIntegral_union hdisj measurableSet_Ioi hIoc hf_int_s
      rw [← hunion] at hadd
      rw [intervalIntegral.integral_of_le hs]
      exact eq_sub_of_add_eq' hadd.symm
    · push Not at hs
      have hunion : Ioi (-s) = Ioc (-s) 0 ∪ Ioi (0 : ℝ) := (Ioc_union_Ioi_eq_Ioi hs.le).symm
      have hdisj : Disjoint (Ioc (-s) 0) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi_same
      have hIoc : IntegrableOn f (Ioc (-s) 0) volume := hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hadd := setIntegral_union hdisj measurableSet_Ioi hIoc hf_int
      rw [← hunion] at hadd
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs.le, sub_neg_eq_add, add_comm]
      exact hadd
  have hderiv_w : HasDerivAt (fun s : ℝ => U s w) (-w + h) 0 := by
    have heq : (fun s : ℝ => U s w) = fun s => Real.exp (-s) • (w - ∫ t in (0 : ℝ)..(-s), f t) :=
      funext hshift_eq
    rw [heq]
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 :=
      (hneg.exp).congr_deriv (by simp)
    have hftc0 : HasDerivAt (fun r : ℝ => ∫ t in (0 : ℝ)..r, f t) (f 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
        (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    have hftc : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..(-s), f t) (-f 0) 0 := by
      have hc := hftc0.hasFDerivAt.comp_hasDerivAt_of_eq 0 hneg (neg_zero.symm)
      refine hc.congr_deriv ?_
      simp
    have hsub : HasDerivAt (fun s : ℝ => w - ∫ t in (0 : ℝ)..(-s), f t) (f 0) 0 :=
      ((hasDerivAt_const (0 : ℝ) w).sub hftc).congr_deriv (by simp)
    have hsm := hexp.smul hsub
    refine hsm.congr_deriv ?_
    simp only [neg_zero, Real.exp_zero, one_smul, neg_smul, intervalIntegral.integral_same,
      sub_zero, f, U_zero]
    abel
  have hderiv_u : HasDerivAt (fun s : ℝ => U s (Complex.I • w))
      (Complex.I • (h + Complex.I • (Complex.I • w))) 0 := by
    have h1 := hderiv_w.const_smul Complex.I
    have heq : (Complex.I • fun s : ℝ => U s w) = fun s : ℝ => U s (Complex.I • w) :=
      funext fun s => (map_smul (U s) Complex.I w).symm
    rw [heq] at h1
    refine h1.congr_deriv ?_
    rw [smul_add, smul_add, smul_neg, smul_smul, smul_smul]
    have hI : Complex.I * Complex.I * Complex.I = -Complex.I := by
      rw [Complex.I_mul_I]; ring
    rw [hI]
    module
  refine ⟨⟨Complex.I • w, ⟨h + Complex.I • (Complex.I • w), hderiv_u⟩⟩, ?_⟩
  have heq := opB_eq_of_hasDerivAt (v := ⟨Complex.I • w, ⟨h + Complex.I • (Complex.I • w), hderiv_u⟩⟩) hderiv_u
  rw [heq]
  abel

/-! ### Smooth compactly supported functions as a `U`-invariant core -/

def IsSmoothCompact (f : E2 → ℂ) : Prop :=
  HasCompactSupport f ∧ ContDiff ℝ ∞ f

noncomputable def compactSubmodule : Submodule ℂ H2 where
  carrier := {v : H2 | ∃ f : E2 → ℂ, IsSmoothCompact f ∧
    ∃ (hf : MemLp f 2 volume), hf.toLp f = v}
  zero_mem' := by
    have h0 : MemLp (0 : E2 → ℂ) 2 (volume : Measure E2) := MemLp.zero
    refine ⟨0, ⟨HasCompactSupport.zero, contDiff_const⟩, h0, ?_⟩
    apply Lp.ext
    filter_upwards [h0.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure E2)] with x h1 h2
    rw [h1, h2]
  add_mem' := by
    rintro u v ⟨f, ⟨hfc, hfcd⟩, hfm, rfl⟩ ⟨g, ⟨hgc, hgcd⟩, hgm, rfl⟩
    refine ⟨f + g, ⟨hfc.add hgc, hfcd.add hgcd⟩, hfm.add hgm, ?_⟩
    apply Lp.ext
    filter_upwards [(hfm.add hgm).coeFn_toLp, Lp.coeFn_add (hfm.toLp f) (hgm.toLp g),
      hfm.coeFn_toLp, hgm.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2, h3, h4]
  smul_mem' := by
    rintro c u ⟨f, ⟨hfc, hfcd⟩, hfm, rfl⟩
    refine ⟨c • f, ⟨hfc.smul_left, contDiff_const.smul hfcd⟩, hfm.const_smul c, ?_⟩
    apply Lp.ext
    filter_upwards [(hfm.const_smul c).coeFn_toLp, Lp.coeFn_smul c (hfm.toLp f),
      hfm.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.smul_apply] at h1 h2 ⊢
    rw [h1, h2, h3]

lemma dense_compactSubmodule : Dense (compactSubmodule : Set H2) := by
  rw [Metric.dense_iff]
  intro v r hr
  obtain ⟨g, hg_supp, hg_cd, hg_close⟩ :=
    MemLp.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num)
      (Lp.memLp v) (by positivity : 0 < r / 2)
  have hg_mem : MemLp g 2 (volume : Measure E2) := hg_cd.continuous.memLp_of_hasCompactSupport hg_supp
  refine ⟨hg_mem.toLp g, ?_, ⟨g, ⟨hg_supp, hg_cd⟩, hg_mem, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hae : ((v - hg_mem.toLp g : H2) : E2 → ℂ) =ᵐ[volume] (v : E2 → ℂ) - g := by
    filter_upwards [Lp.coeFn_sub v (hg_mem.toLp g), hg_mem.coeFn_toLp] with x h1 h2
    simp only [Pi.sub_apply] at h1 ⊢
    rw [h1, h2]
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  calc (eLpNorm ((v : E2 → ℂ) - g) 2 volume).toReal
      ≤ (ENNReal.ofReal (r / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_close
    _ = r / 2 := ENNReal.toReal_ofReal (by positivity)
    _ < r := by linarith

lemma uFun_isSmoothCompact {t : ℝ} {f : E2 → ℂ} (hf : IsSmoothCompact f) :
    IsSmoothCompact (uFun t f) := by
  rcases hf with ⟨hfc, hfcd⟩
  constructor
  · obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : E2)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (max R 0 + Real.pi + 1)) ?_
    intro v hv
    by_contra hnot
    apply hv
    have hf0 : f (flow t v) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      apply hnot
      have hbd : ‖flow t v‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hdiff : ‖flow t v - v‖ ≤ Real.pi := by
        have hsq : ‖flow t v - v‖ ^ 2 = (flowY t (v 0) (v 1) - v 1) ^ 2 := by
          rw [norm_sq_E2]; simp [flow]
        calc ‖flow t v - v‖ = Real.sqrt (‖flow t v - v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = |flowY t (v 0) (v 1) - v 1| := by rw [hsq, Real.sqrt_sq_eq_abs]
          _ ≤ Real.pi := abs_flowY_sub_le_pi t (v 0) (v 1)
      have hv_norm : ‖v‖ ≤ max R 0 + Real.pi + 1 := by
        have htri : ‖v‖ ≤ ‖flow t v‖ + ‖flow t v - v‖ := by
          simpa using norm_sub_le (flow t v) (flow t v - v)
        linarith [le_max_left R 0]
      simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm
    simp [uFun, hf0]
  · unfold uFun
    refine (Complex.ofRealCLM.contDiff.comp (contDiff_sqrt_jac.comp
      (contDiff_const.prodMk (proj0.contDiff.prodMk proj1.contDiff)))).mul ?_
    exact hfcd.comp (contDiff_flow t)

lemma U_mem_compactSubmodule (t : ℝ) {v : H2} (hv : v ∈ compactSubmodule) :
    U t v ∈ compactSubmodule := by
  rcases hv with ⟨f, hf, hfm, rfl⟩
  refine ⟨uFun t f, uFun_isSmoothCompact hf, memLp_uFun hfm, ?_⟩
  apply Lp.ext
  filter_upwards [(memLp_uFun (t := t) hfm).coeFn_toLp, coeFn_U t (hfm.toLp f),
    uFun_ae_eq (t := t) hfm.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]

lemma hasDerivAt_uFun_zero {f : E2 → ℂ} (hf_cd : ContDiff ℝ ∞ f) (v : E2) :
    HasDerivAt (fun t : ℝ => uFun t f v)
      ((coeff1 v : ℂ) * fderiv ℝ f v e1 + (coeff0 v : ℂ) * f v) 0 := by
  unfold uFun
  -- Derivative of `t ↦ Real.sqrt (jac t (v 0) (v 1))` at `0` is `2 * v 0 * cos (v 1) = coeff0 v`
  have hjacDen_d : HasDerivAt (fun t : ℝ => jacDen t (v 0) (v 1))
      (-(4 * v 0 * Real.cos (v 1))) 0 := by
    unfold jacDen
    have h4 : HasDerivAt (fun t : ℝ => 4 * t * v 0) (4 * v 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).mul_const (v 0)
    have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (4 * t * v 0)) 0 0 :=
      (h4.cosh).congr_deriv (by simp)
    have hsinh : HasDerivAt (fun t : ℝ => Real.sinh (4 * t * v 0)) (4 * v 0) 0 :=
      (h4.sinh).congr_deriv (by simp)
    exact (hcosh.sub (hsinh.mul_const (Real.cos (v 1)))).congr_deriv (by ring)
  have hjac_d : HasDerivAt (fun t : ℝ => jac t (v 0) (v 1)) (4 * v 0 * Real.cos (v 1)) 0 := by
    unfold jac
    have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hjacDen_d (jacDen_pos 0 (v 0) (v 1)).ne'
    refine h1.congr_deriv ?_
    simp [jacDen]
  have hsqrt_d : HasDerivAt (fun t : ℝ => Real.sqrt (jac t (v 0) (v 1))) (coeff0 v) 0 := by
    have h1 := hjac_d.sqrt (jac_pos 0 (v 0) (v 1)).ne'
    refine h1.congr_deriv ?_
    simp [coeff0]
    ring
  have hsqrtC_d : HasDerivAt (fun t : ℝ => (Real.sqrt (jac t (v 0) (v 1)) : ℂ)) (coeff0 v : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsqrt_d
  -- Derivative of `t ↦ flow t v` at `0` is `coeff1 v • e1`
  have hflow_d : HasDerivAt (fun t : ℝ => flow t v) (coeff1 v • e1) 0 := by
    have hmk : (fun t : ℝ => flow t v) = fun t => v 0 • e0 + flowY t (v 0) (v 1) • e1 := by
      ext t i; fin_cases i <;> simp [flow, mkE2, e0, e1]
    rw [hmk]
    have hy := (hasDerivAt_flowY_t 0 (v 0) (v 1)).smul_const e1
    have hsum := (hasDerivAt_const (0 : ℝ) (v 0 • e0)).add hy
    refine hsum.congr_deriv ?_
    simp [coeff1]
  have hf_d : HasDerivAt (fun t : ℝ => f (flow t v)) (fderiv ℝ f v (coeff1 v • e1)) 0 := by
    have hfd := (hf_cd.differentiable (by simp) v).hasFDerivAt
    exact hfd.comp_hasDerivAt_of_eq 0 hflow_d (flow_zero v).symm
  have hprod := hsqrtC_d.mul hf_d
  refine hprod.congr_deriv ?_
  simp only [jac_zero, Real.sqrt_one, Complex.ofReal_one, one_mul, flow_zero, map_smul,
    Complex.real_smul]
  ring

lemma compactSubmodule_le_opB {f : E2 → ℂ} (hf_c : HasCompactSupport f) (hf_cd : ContDiff ℝ ∞ f) :
    let φ : 𝓢(E2, ℂ) := hf_c.toSchwartzMap hf_cd
    HasDerivAt (fun t : ℝ => U t (φ.toLp 2 volume))
      (Complex.I • (opSchwartzCLM φ).toLp 2 volume) 0 := by
  intro φ
  rw [hasDerivAt_iff_tendsto_slope_zero]
  -- Fixed compact ball `K` containing support of `uFun t f` and `opSchwartzCLM φ`
  obtain ⟨R, hR⟩ := hf_c.isCompact.isBounded.subset_closedBall (0 : E2)
  let R' : ℝ := max R 0 + Real.pi + 1
  let K : Set E2 := Metric.closedBall (0 : E2) R'
  have hK_compact : IsCompact K := isCompact_closedBall 0 R'
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := hK_compact.measure_lt_top
  have hsupp_u : ∀ (t : ℝ) (v : E2), v ∉ K → uFun t f v = 0 := by
    intro t v hv
    have hf0 : f (flow t v) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem; apply hv
      have hbd : ‖flow t v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hdiff : ‖flow t v - v‖ ≤ Real.pi := by
        have hsq : ‖flow t v - v‖ ^ 2 = (flowY t (v 0) (v 1) - v 1) ^ 2 := by
          rw [norm_sq_E2]; simp [flow]
        calc ‖flow t v - v‖ = Real.sqrt (‖flow t v - v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = |flowY t (v 0) (v 1) - v 1| := by rw [hsq, Real.sqrt_sq_eq_abs]
          _ ≤ Real.pi := abs_flowY_sub_le_pi t (v 0) (v 1)
      have hv_norm : ‖v‖ ≤ R' := by
        have htri : ‖v‖ ≤ ‖flow t v‖ + ‖flow t v - v‖ := by
          simpa using norm_sub_le (flow t v) (flow t v - v)
        linarith [le_max_left R 0]
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hv_norm
    simp [uFun, hf0]
  have hphi_eq : ∀ v : E2, φ v = f v := fun v => rfl
  have hI_op : ∀ v : E2, Complex.I * opSchwartzCLM φ v =
      (coeff1 v : ℂ) * fderiv ℝ f v e1 + (coeff0 v : ℂ) * f v := by
    intro v
    rw [opSchwartzCLM_apply]
    have : (⇑φ : E2 → ℂ) = f := rfl
    rw [this]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsupp_op : ∀ v : E2, v ∉ K → Complex.I * opSchwartzCLM φ v = 0 := by
    intro v hv
    have hd := hasDerivAt_uFun_zero hf_cd v
    have h0 : HasDerivAt (fun t : ℝ => uFun t f v) 0 0 := by
      have heq : (fun t : ℝ => uFun t f v) = fun _ => 0 := funext fun t => hsupp_u t v hv
      rw [heq]; exact hasDerivAt_const 0 0
    rw [hI_op v]
    exact hd.unique h0
  -- Uniform bound on `∂_t (uFun t f v)` on `[-1, 1] × K` via `ContDiff ℝ ∞`
  let F : ℝ × E2 → ℂ := fun p => uFun p.1 f p.2
  have hF_cd : ContDiff ℝ ∞ F := by
    unfold F uFun
    refine (Complex.ofRealCLM.contDiff.comp (contDiff_sqrt_jac.comp
      (contDiff_fst.prodMk ((proj0.contDiff.comp contDiff_snd).prodMk
        (proj1.contDiff.comp contDiff_snd))))).mul ?_
    exact hf_cd.comp contDiff_flow_prod
  have hFt_cont : Continuous (fun p : ℝ × E2 => fderiv ℝ F p (1, 0)) :=
    ((hF_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨M1, hM1⟩ :=
    ((isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).prod hK_compact).exists_bound_of_continuousOn
      hFt_cont.continuousOn
  have hop_cont : Continuous (fun v : E2 => Complex.I * opSchwartzCLM φ v) :=
    continuous_const.mul (opSchwartzCLM φ).continuous
  obtain ⟨M2, hM2⟩ := hK_compact.exists_bound_of_continuousOn hop_cont.continuousOn
  let Bnd : ℝ := (max M1 0 + max M2 0) ^ 2
  have hdom : Integrable (K.indicator (fun _ : E2 => Bnd)) volume :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
  let Q : ℝ → E2 → ℝ := fun t v => ‖t⁻¹ • (uFun t f v - f v) - Complex.I * opSchwartzCLM φ v‖ ^ 2
  have hQ_tend : Tendsto (fun t : ℝ => ∫ v : E2, Q t v ∂volume) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    suffices h : Tendsto (fun t : ℝ => ∫ v : E2, Q t v ∂volume) (nhdsWithin 0 {0}ᶜ)
        (nhds (∫ v : E2, (0 : ℝ) ∂volume)) by
      simpa using h
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => Bnd))
      ?_ ?_ hdom ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      have hct : Continuous (fun v : E2 => Q t v) := by
        unfold Q
        refine (((continuous_const (y := (t⁻¹ : ℝ))).smul
          ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).sub
            hf_cd.continuous)).sub hop_cont).norm.pow 2
      exact hct.aestronglyMeasurable
    · have hnhds : Icc (-1 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
        nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hnhds, self_mem_nhdsWithin] with t ht ht0
      refine Filter.Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ K
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        -- MVT on `s ↦ F (s, v)` between `0` and `t`
        have hderiv_s : ∀ s ∈ Icc (-1 : ℝ) 1,
            HasDerivAt (fun r : ℝ => F (r, v)) (fderiv ℝ F (s, v) (1, 0)) s := fun s _ => by
          have hfd := (hF_cd.differentiable (by simp) (s, v)).hasFDerivAt
          exact hfd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s v))
        have hbound_s : ∀ s ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ F (s, v) (1, 0)‖ ≤ max M1 0 := fun s hs =>
          (hM1 (s, v) ⟨hs, hv⟩).trans (le_max_left M1 0)
        have hmvt : ‖F (t, v) - F (0, v)‖ ≤ max M1 0 * ‖t - 0‖ :=
          (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s hs => (hderiv_s s hs).hasDerivWithinAt) hbound_s
            (by constructor <;> norm_num) ht
        have hslope_le : ‖t⁻¹ • (uFun t f v - f v)‖ ≤ max M1 0 := by
          have hne : t ≠ 0 := ht0
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          have hF0 : F (0, v) = f v := uFun_zero f v
          rw [← hF0]
          have hmvt' : ‖F (t, v) - F (0, v)‖ ≤ max M1 0 * |t| := by simpa [Real.norm_eq_abs] using hmvt
          calc |t|⁻¹ * ‖F (t, v) - F (0, v)‖
              ≤ |t|⁻¹ * (max M1 0 * |t|) := mul_le_mul_of_nonneg_left hmvt' (by positivity)
            _ = max M1 0 := by field_simp [abs_ne_zero.mpr hne]
        have hop_le : ‖Complex.I * opSchwartzCLM φ v‖ ≤ max M2 0 :=
          (hM2 v hv).trans (le_max_left M2 0)
        have htri : ‖t⁻¹ • (uFun t f v - f v) - Complex.I * opSchwartzCLM φ v‖ ≤
            max M1 0 + max M2 0 :=
          (norm_sub_le _ _).trans (add_le_add hslope_le hop_le)
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      · rw [Set.indicator_of_notMem hv, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hfv : f v = 0 := by simpa [uFun_zero] using hsupp_u 0 v hv
        have hQ0 : Q t v = 0 := by
          simp [Q, hsupp_u t v hv, hfv, hsupp_op v hv]
        rw [hQ0]
    · refine Filter.Eventually.of_forall fun v => ?_
      have hd : Tendsto (fun t : ℝ => t⁻¹ • (uFun t f v - f v)) (nhdsWithin 0 {0}ᶜ)
          (nhds (Complex.I * opSchwartzCLM φ v)) := by
        rw [hI_op v]
        simpa [uFun_zero] using (hasDerivAt_uFun_zero hf_cd v).tendsto_slope_zero
      have hsub := hd.sub (tendsto_const_nhds (x := Complex.I * opSchwartzCLM φ v))
      rw [sub_self] at hsub
      simpa [Q] using (hsub.norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ t : ℝ, ‖t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
      Complex.I • (opSchwartzCLM φ).toLp 2 volume‖ =
      Real.sqrt (∫ v : E2, Q t v ∂volume) := by
    intro t
    have hae : ((t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
        Complex.I • (opSchwartzCLM φ).toLp 2 volume : H2) : E2 → ℂ) =ᵐ[volume]
        fun v => t⁻¹ • (uFun t f v - f v) - Complex.I * opSchwartzCLM φ v := by
      filter_upwards [Lp.coeFn_sub (t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume))
          (Complex.I • (opSchwartzCLM φ).toLp 2 volume),
        Lp.coeFn_smul (t⁻¹ : ℝ) (U t (φ.toLp 2 volume) - φ.toLp 2 volume),
        Lp.coeFn_sub (U t (φ.toLp 2 volume)) (φ.toLp 2 volume),
        Lp.coeFn_smul Complex.I ((opSchwartzCLM φ).toLp 2 volume),
        coeFn_U t (φ.toLp 2 volume),
        uFun_ae_eq (t := t) (φ.coeFn_toLp 2 volume),
        φ.coeFn_toLp 2 volume,
        (opSchwartzCLM φ).coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5 h6 h7 h8
      simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      rfl
    have hsq : ‖t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
        Complex.I • (opSchwartzCLM φ).toLp 2 volume‖ ^ 2 = ∫ v : E2, Q t v ∂volume := by
      rw [← Complex.ofReal_inj]
      have hin : ⟪t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
            Complex.I • (opSchwartzCLM φ).toLp 2 volume,
          t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
            Complex.I • (opSchwartzCLM φ).toLp 2 volume⟫_ℂ =
          ∫ v : E2, ⟪(t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
              Complex.I • (opSchwartzCLM φ).toLp 2 volume : H2) v,
            (t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
              Complex.I • (opSchwartzCLM φ).toLp 2 volume : H2) v⟫_ℂ ∂volume :=
        L2.inner_def _ _
      rw [@inner_self_eq_norm_sq_to_K ℂ H2 _ _ _ _] at hin
      simp only [Complex.coe_algebraMap] at hin
      rw [Complex.ofReal_pow, hin]
      have hcongr : (∫ v : E2, ⟪(t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
            Complex.I • (opSchwartzCLM φ).toLp 2 volume : H2) v,
          (t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
            Complex.I • (opSchwartzCLM φ).toLp 2 volume : H2) v⟫_ℂ ∂volume) =
          ∫ v : E2, (Q t v : ℂ) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hx, complex_inner_self, ← Complex.ofReal_pow]
      rw [hcongr]
      exact integral_ofReal (𝕜 := ℂ)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  simp only [zero_add, U_zero]
  change Tendsto (fun t : ℝ => ‖t⁻¹ • (U t (φ.toLp 2 volume) - φ.toLp 2 volume) -
      Complex.I • (opSchwartzCLM φ).toLp 2 volume‖) (nhdsWithin 0 {0}ᶜ) (nhds 0)
  simp_rw [hnorm_eq]
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt (∫ v : E2, Q t v ∂volume))
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hQ_tend
  rwa [Real.sqrt_zero] at hsqrt

lemma compactSubmodule_le_opB_domain : compactSubmodule ≤ opB.domain := by
  rintro v ⟨f, ⟨hfc, hfcd⟩, hfm, rfl⟩
  let φ : 𝓢(E2, ℂ) := hfc.toSchwartzMap hfcd
  have htoLp : hfm.toLp f = φ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [hfm.coeFn_toLp, φ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]; rfl
  rw [htoLp]
  exact ⟨(opSchwartzCLM φ).toLp 2 volume, compactSubmodule_le_opB hfc hfcd⟩

lemma dense_opB_domain : Dense (opB.domain : Set H2) :=
  dense_compactSubmodule.mono compactSubmodule_le_opB_domain

lemma isSelfAdjoint_opB : IsSelfAdjoint opB := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · -- `opB† ≤ opB`
    refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
    · obtain ⟨y, hy⟩ := opB_surj_add_I (opB.adjoint ⟨x, hx⟩ + Complex.I • x)
      -- Show `z = x - y = 0`
      have hy_adj : y.1 ∈ opB.adjoint.domain :=
        (opB_isFormalAdjoint.le_adjoint dense_opB_domain).1 y.2
      have hBy_adj : opB.adjoint ⟨y.1, hy_adj⟩ = opB y :=
        ((opB_isFormalAdjoint.le_adjoint dense_opB_domain).2 (x := y) (y := ⟨y.1, hy_adj⟩) rfl).symm
      let z : opB.adjoint.domain := ⟨x, hx⟩ - ⟨y.1, hy_adj⟩
      have hz_eq : opB.adjoint z + Complex.I • z.1 = 0 := by
        change opB.adjoint.toFun (⟨x, hx⟩ - ⟨y.1, hy_adj⟩) + Complex.I • (x - y.1) = 0
        rw [map_sub, LinearPMap.toFun_eq_coe, LinearPMap.toFun_eq_coe, hBy_adj, smul_sub]
        have : opB.adjoint ⟨x, hx⟩ - opB y + (Complex.I • x - Complex.I • y.1) =
            (opB.adjoint ⟨x, hx⟩ + Complex.I • x) - (opB y + Complex.I • y.1) := by abel
        rw [this, hy, sub_self]
      have hz_orth : ∀ w : H2, ⟪w, z.1⟫_ℂ = 0 := by
        intro w
        obtain ⟨u, hu⟩ := opB_surj_sub_I w
        rw [← hu, inner_sub_left, inner_smul_left, Complex.conj_I,
          (LinearPMap.adjoint_isFormalAdjoint dense_opB_domain).symm u z]
        have : ⟪u.1, opB.adjoint z⟫_ℂ - (-Complex.I) * ⟪u.1, z.1⟫_ℂ =
            ⟪u.1, opB.adjoint z + Complex.I • z.1⟫_ℂ := by
          rw [inner_add_right, inner_smul_right]; ring
        rw [this, hz_eq, inner_zero_right]
      have hz0 : z.1 = 0 := by
        have hself := hz_orth z.1
        exact inner_self_eq_zero.mp hself
      have hxy_eq : x = y.1 := sub_eq_zero.mp hz0
      rw [hxy_eq]; exact y.2
    · exact ((opB_isFormalAdjoint.le_adjoint dense_opB_domain).2 (x := y) (y := x) hxy.symm).symm
  · exact opB_isFormalAdjoint.le_adjoint dense_opB_domain

noncomputable def opB0 : H2 →ₗ.[ℂ] H2 := opB.domRestrict compactSubmodule

lemma opB0_domain : opB0.domain = compactSubmodule := by
  ext v
  simp only [opB0, LinearPMap.domRestrict_domain, Submodule.mem_inf, and_iff_left_iff_imp]
  exact fun hv => compactSubmodule_le_opB_domain hv

lemma dense_opB0_domain : Dense (opB0.domain : Set H2) := by
  rw [opB0_domain]; exact dense_compactSubmodule

lemma opB0_adjoint_eq_opB : opB0.adjoint = opB := by
  have hle : opB0 ≤ opB := LinearPMap.domRestrict_le
  have hB_le : opB ≤ opB0.adjoint := by
    refine (LinearPMap.IsFormalAdjoint.le_adjoint dense_opB0_domain ?_)
    intro u v
    have hu : u.1 ∈ opB.domain := hle.1 u.2
    rw [hle.2 (x := u) (y := ⟨u.1, hu⟩) rfl]
    exact opB_isFormalAdjoint ⟨u.1, hu⟩ v
  apply le_antisymm _ hB_le
  refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
  · obtain ⟨y, hy⟩ := opB_surj_add_I (opB0.adjoint ⟨x, hx⟩ + Complex.I • x)
    have hy_adj : y.1 ∈ opB0.adjoint.domain := hB_le.1 y.2
    have hBy_adj : opB0.adjoint ⟨y.1, hy_adj⟩ = opB y :=
      (hB_le.2 (x := y) (y := ⟨y.1, hy_adj⟩) rfl).symm
    let z : opB0.adjoint.domain := ⟨x, hx⟩ - ⟨y.1, hy_adj⟩
    have hz_eq : opB0.adjoint z + Complex.I • z.1 = 0 := by
      change opB0.adjoint.toFun (⟨x, hx⟩ - ⟨y.1, hy_adj⟩) + Complex.I • (x - y.1) = 0
      rw [map_sub, LinearPMap.toFun_eq_coe, LinearPMap.toFun_eq_coe, hBy_adj, smul_sub]
      have : opB0.adjoint ⟨x, hx⟩ - opB y + (Complex.I • x - Complex.I • y.1) =
          (opB0.adjoint ⟨x, hx⟩ + Complex.I • x) - (opB y + Complex.I • y.1) := by abel
      rw [this, hy, sub_self]
    have hψ_orth : ∀ ψ : H2, ψ ∈ compactSubmodule → ⟪ψ, z.1⟫_ℂ = 0 := by
      intro ψ hψ
      let F : ℝ → ℂ := fun t => ⟪U t ψ, z.1⟫_ℂ
      have hF_deriv : ∀ t : ℝ, HasDerivAt F (-F t) t := fun t => by
        have ht_mem : U t ψ ∈ compactSubmodule := U_mem_compactSubmodule t hψ
        have ht_B0 : U t ψ ∈ opB0.domain := by rw [opB0_domain]; exact ht_mem
        have ht_B : U t ψ ∈ opB.domain := compactSubmodule_le_opB_domain ht_mem
        have hUt_deriv : HasDerivAt (fun s : ℝ => U s ψ) (Complex.I • opB ⟨U t ψ, ht_B⟩) t := by
          have h0 := opB_spec ⟨U t ψ, ht_B⟩
          have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
          have h1 : HasDerivAt (fun s : ℝ => U (s - t) (U t ψ)) (Complex.I • opB ⟨U t ψ, ht_B⟩) t := by
            have hc := h0.hasFDerivAt.comp_hasDerivAt_of_eq t hshift (sub_self t).symm
            refine hc.congr_deriv ?_
            simp
          have heq : (fun s : ℝ => U (s - t) (U t ψ)) = fun s => U s ψ :=
            funext fun s => by rw [← U_add, sub_add_cancel]
          rwa [heq] at h1
        have hF1 : HasDerivAt F (⟪Complex.I • opB ⟨U t ψ, ht_B⟩, z.1⟫_ℂ) t := by
          have h := hasDerivAt_complex_inner hUt_deriv (hasDerivAt_const t z.1)
          refine h.congr_deriv ?_
          rw [inner_zero_right, zero_add]
        refine hF1.congr_deriv ?_
        have hB0_eq : opB0 ⟨U t ψ, ht_B0⟩ = opB ⟨U t ψ, ht_B⟩ :=
          hle.2 (x := ⟨U t ψ, ht_B0⟩) (y := ⟨U t ψ, ht_B⟩) rfl
        rw [inner_smul_left, Complex.conj_I, ← hB0_eq,
          (LinearPMap.adjoint_isFormalAdjoint dense_opB0_domain).symm ⟨U t ψ, ht_B0⟩ z]
        have hzero : ⟪U t ψ, opB0.adjoint z⟫_ℂ + Complex.I * ⟪U t ψ, z.1⟫_ℂ = 0 := by
          have h1 : ⟪U t ψ, opB0.adjoint z + Complex.I • z.1⟫_ℂ = 0 := by
            rw [hz_eq, inner_zero_right]
          rwa [inner_add_right, inner_smul_right] at h1
        have hadj : ⟪U t ψ, opB0.adjoint z⟫_ℂ = -Complex.I * ⟪U t ψ, z.1⟫_ℂ := by
          linear_combination hzero
        rw [hadj]
        ring_nf
        rw [Complex.I_sq]
        simp [F]
      -- `t ↦ exp t * F t` has derivative 0
      have hG_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Real.exp s : ℂ) * F s) 0 t := fun t => by
        have he : HasDerivAt (fun s : ℝ => (Real.exp s : ℂ)) (Real.exp t : ℂ) t :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_exp t)
        refine (he.mul (hF_deriv t)).congr_deriv ?_
        ring
      have hconst := is_const_of_deriv_eq_zero (fun t => (hG_deriv t).differentiableAt)
        (fun t => (hG_deriv t).deriv)
      -- For all `t`, `‖F 0‖ = exp t * ‖F t‖ ≤ exp t * ‖ψ‖ * ‖z.1‖`; let `t → -∞`
      by_contra hne
      have hpos : 0 < ‖F 0‖ := norm_pos_iff.mpr (by simpa [F, U_zero] using hne)
      obtain ⟨t, ht⟩ : ∃ t : ℝ, Real.exp t * (‖ψ‖ * ‖z.1‖ + 1) < ‖F 0‖ := by
        refine ⟨Real.log (‖F 0‖ / (2 * (‖ψ‖ * ‖z.1‖ + 1))), ?_⟩
        have hden : 0 < ‖ψ‖ * ‖z.1‖ + 1 := by positivity
        rw [Real.exp_log (by positivity)]
        have : ‖F 0‖ / (2 * (‖ψ‖ * ‖z.1‖ + 1)) * (‖ψ‖ * ‖z.1‖ + 1) = ‖F 0‖ / 2 := by
          field_simp [hden.ne']
        linarith
      have hFt : (Real.exp t : ℂ) * F t = F 0 := by
        simpa using hconst t 0
      have hle_norm : ‖F 0‖ ≤ Real.exp t * (‖ψ‖ * ‖z.1‖) := by
        rw [← hFt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos t).le
        calc ‖F t‖ = ‖⟪U t ψ, z.1⟫_ℂ‖ := rfl
          _ ≤ ‖U t ψ‖ * ‖z.1‖ := norm_inner_le_norm _ _
          _ = ‖ψ‖ * ‖z.1‖ := by rw [(U t).norm_map]
      have hlt_exp : Real.exp t * (‖ψ‖ * ‖z.1‖) < Real.exp t * (‖ψ‖ * ‖z.1‖ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (Real.exp_pos t)
      exact lt_irrefl ‖F 0‖ (lt_of_le_of_lt hle_norm (hlt_exp.trans ht))
    have hz0 : z.1 = 0 := dense_compactSubmodule.eq_zero_of_inner_right ℂ hψ_orth
    have hxy_eq : x = y.1 := sub_eq_zero.mp hz0
    rw [hxy_eq]; exact y.2
  · exact (hB_le.2 (x := y) (y := x) hxy.symm).symm

/-- Integration by parts in `y` gives `opA.IsFormalAdjoint opB0`. -/
lemma integral_inner_opSchwartz_symm (φ : 𝓢(E2, ℂ)) {g : E2 → ℂ}
    (hg_c : HasCompactSupport g) (hg_cd : ContDiff ℝ ∞ g) :
    let ψ : 𝓢(E2, ℂ) := hg_c.toSchwartzMap hg_cd
    ∫ v : E2, ⟪opSchwartzCLM φ v, ψ v⟫_ℂ ∂volume =
      ∫ v : E2, ⟪φ v, opSchwartzCLM ψ v⟫_ℂ ∂volume := by
  intro ψ
  -- Show difference of integrals is 0 via Fubini + 1D FTC in `y`
  have hint1 : Integrable (fun v : E2 => ⟪opSchwartzCLM φ v, ψ v⟫_ℂ) volume := by
    have := L2.integrable_inner (𝕜 := ℂ) ((opSchwartzCLM φ).toLp 2 volume) (ψ.toLp 2 volume)
    refine this.congr ?_
    filter_upwards [(opSchwartzCLM φ).coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
  have hint2 : Integrable (fun v : E2 => ⟪φ v, opSchwartzCLM ψ v⟫_ℂ) volume := by
    have := L2.integrable_inner (𝕜 := ℂ) (φ.toLp 2 volume) ((opSchwartzCLM ψ).toLp 2 volume)
    refine this.congr ?_
    filter_upwards [φ.coeFn_toLp 2 volume, (opSchwartzCLM ψ).coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
  suffices hzero : (∫ v : E2, (⟪opSchwartzCLM φ v, ψ v⟫_ℂ - ⟪φ v, opSchwartzCLM ψ v⟫_ℂ) ∂volume) = 0 by
    rw [integral_sub hint1 hint2] at hzero
    exact sub_eq_zero.mp hzero
  let eE2 : (ℝ × ℝ) ≃ᵐ E2 :=
    (MeasurableEquiv.piFinTwo fun _ => ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving eE2 (volume.prod volume) (volume : Measure E2) :=
    ((volume_preserving_piFinTwo fun _ => ℝ).symm).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have he_apply : ∀ p : ℝ × ℝ, eE2 p = mkE2 p.1 p.2 := fun p => by
    ext i; fin_cases i <;> rfl
  let D : E2 → ℂ := fun v => ⟪opSchwartzCLM φ v, ψ v⟫_ℂ - ⟪φ v, opSchwartzCLM ψ v⟫_ℂ
  have hD_int : Integrable (fun p : ℝ × ℝ => D (eE2 p)) (volume.prod volume) :=
    (he_mp.integrable_comp_emb eE2.measurableEmbedding).mpr (hint1.sub hint2)
  rw [← he_mp.integral_comp' (g := D)]
  rw [MeasureTheory.integral_prod _ hD_int]
  -- For every fixed `x`, `∫ y, D (mkE2 x y) = 0` by 1D FTC on `[-R, R]`
  obtain ⟨R, hR⟩ := hg_c.isCompact.isBounded.subset_closedBall (0 : E2)
  let M : ℝ := max R 0 + 1
  have hinner_zero : ∀ x : ℝ, (∫ y : ℝ, D (eE2 (x, y)) ∂volume) = 0 := fun x => by
    simp_rw [he_apply]
    let H : ℝ → ℂ := fun y =>
      Complex.I * ((4 * x * Real.sin y : ℝ) : ℂ) * star (φ (mkE2 x y)) * g (mkE2 x y)
    have hH_deriv : ∀ y : ℝ, HasDerivAt H (D (mkE2 x y)) y := fun y => by
      have hmk_d : HasDerivAt (fun z : ℝ => mkE2 x z) e1 y := by
        have hlin : (fun z : ℝ => mkE2 x z) = fun z => x • e0 + z • e1 := by
          ext z i; fin_cases i <;> simp [mkE2, e0, e1]
        rw [hlin]
        have h1 : HasDerivAt (fun z : ℝ => z • e1) ((1 : ℝ) • e1) y :=
          (hasDerivAt_id y).smul_const e1
        rw [one_smul] at h1
        exact h1.const_add (x • e0)
      have hφ_d : HasDerivAt (fun z : ℝ => φ (mkE2 x z)) (fderiv ℝ φ (mkE2 x y) e1) y :=
        (φ.differentiableAt (x := mkE2 x y)).hasFDerivAt.comp_hasDerivAt y hmk_d
      have hφs_d : HasDerivAt (fun z : ℝ => star (φ (mkE2 x z)))
          (star (fderiv ℝ φ (mkE2 x y) e1)) y :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hφ_d
      have hg_d : HasDerivAt (fun z : ℝ => g (mkE2 x z)) (fderiv ℝ g (mkE2 x y) e1) y :=
        (hg_cd.differentiable (by simp) (mkE2 x y)).hasFDerivAt.comp_hasDerivAt y hmk_d
      have hsin_d : HasDerivAt (fun z : ℝ => ((4 * x * Real.sin z : ℝ) : ℂ))
          ((4 * x * Real.cos y : ℝ) : ℂ) y :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
          ((Real.hasDerivAt_sin y).const_mul (4 * x))
      have h1 := ((hsin_d.const_mul Complex.I).mul hφs_d).mul hg_d
      refine h1.congr_deriv ?_
      dsimp only [D, Pi.mul_apply]
      rw [opSchwartzCLM_apply, opSchwartzCLM_apply]
      have hψ_eq : (⇑ψ : E2 → ℂ) = g := rfl
      rw [hψ_eq, complex_inner_eq, complex_inner_eq]
      simp only [map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal,
        coeff1, coeff0, mkE2_apply_zero, mkE2_apply_one, Complex.star_def]
      push_cast
      ring
    have hH_zero_out : ∀ y : ℝ, |y| ≥ M → H y = 0 := fun y hy => by
      have hg0 : g (mkE2 x y) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hbd : ‖mkE2 x y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have hy_le : |y| ≤ ‖mkE2 x y‖ := abs_coord1_le_norm (mkE2 x y)
        linarith [le_max_left R 0]
      simp [H, hg0]
    have hD_zero_out : ∀ y : ℝ, y ∉ Icc (-M) M → D (mkE2 x y) = 0 := fun y hy => by
      have hgt : M < |y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith
        · rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith
      have hev : H =ᶠ[nhds y] 0 := by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with z hz
        exact hH_zero_out z hz.le
      have h0 : HasDerivAt H 0 y := (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hev
      exact (hH_deriv y).unique h0
    have hM_nonneg : -M ≤ M := by linarith [le_max_right R 0]
    have hsupp_eq : (∫ y : ℝ, D (mkE2 x y) ∂volume) = ∫ y in Ioc (-M) M, D (mkE2 x y) ∂volume := by
      have h1 : (∫ y : ℝ, D (mkE2 x y) ∂volume) = ∫ y in Icc (-M) M, D (mkE2 x y) ∂volume := by
        rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
          ← integral_indicator measurableSet_Icc]
        congr 1; ext y
        by_cases hy : y ∈ Icc (-M) M
        · simp [hy]
        · simp [hy, hD_zero_out y hy]
      rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hsupp_eq, ← intervalIntegral.integral_of_le hM_nonneg]
    have hD_cont : Continuous (fun y : ℝ => D (mkE2 x y)) := by
      have hmk_c : Continuous (fun y : ℝ => mkE2 x y) := by
        have hlin : (fun z : ℝ => mkE2 x z) = fun z => x • e0 + z • e1 := by
          ext z i; fin_cases i <;> simp [mkE2, e0, e1]
        rw [hlin]; fun_prop
      exact (((opSchwartzCLM φ).continuous.comp hmk_c).inner (ψ.continuous.comp hmk_c)).sub
        ((φ.continuous.comp hmk_c).inner ((opSchwartzCLM ψ).continuous.comp hmk_c))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hH_deriv y)
      (hD_cont.intervalIntegrable _ _)]
    rw [hH_zero_out M (by rw [abs_of_pos (by linarith [le_max_right R 0])]),
      hH_zero_out (-M) (by rw [abs_neg, abs_of_pos (by linarith [le_max_right R 0])]), sub_self]
  simp_rw [hinner_zero, integral_zero]

lemma opA_isFormalAdjoint_opB0 : opA.IsFormalAdjoint opB0 := by
  intro u v
  obtain ⟨φ, hφ⟩ := u.2
  change φ.toLp 2 volume = u.1 at hφ
  have hv_c : v.1 ∈ compactSubmodule := by rw [← opB0_domain]; exact v.2
  rcases hv_c with ⟨g, ⟨hgc, hgcd⟩, hgm, hg_eq⟩
  let ψ : 𝓢(E2, ℂ) := hgc.toSchwartzMap hgcd
  have hψ_eq : ψ.toLp 2 volume = v.1 := by
    rw [← hg_eq]
    apply Lp.ext
    filter_upwards [ψ.coeFn_toLp 2 volume, hgm.coeFn_toLp] with x h1 h2
    rw [h1, h2]; rfl
  have hAu : opA u = (opSchwartzCLM φ).toLp 2 volume := by
    have hmem : φ.toLp 2 volume ∈ opA.domain := by rw [hφ]; exact u.2
    have h1 := opA_apply φ hmem
    have heq : (⟨φ.toLp 2 volume, hmem⟩ : opA.domain) = u := Subtype.ext hφ
    rwa [heq] at h1
  have hB0v : opB0 v = (opSchwartzCLM ψ).toLp 2 volume := by
    have hle : opB0 ≤ opB := LinearPMap.domRestrict_le
    have hv_B : v.1 ∈ opB.domain := hle.1 v.2
    have h1 : opB0 v = opB ⟨v.1, hv_B⟩ := hle.2 rfl
    rw [h1]
    apply opB_eq_of_hasDerivAt
    rw [← hψ_eq]
    exact compactSubmodule_le_opB hgc hgcd
  rw [hAu, hB0v, ← hφ, ← hψ_eq,
    SchwartzMap.inner_toL2_toL2_eq (opSchwartzCLM φ) ψ volume,
    SchwartzMap.inner_toL2_toL2_eq φ (opSchwartzCLM ψ) volume]
  exact integral_inner_opSchwartz_symm φ hgc hgcd

lemma opB0_le_opA : opB0 ≤ opA := by
  refine ⟨fun v hv => ?_, fun u v huv => ?_⟩
  · have hv_c : v ∈ compactSubmodule := by rw [← opB0_domain]; exact hv
    rcases hv_c with ⟨g, ⟨hgc, hgcd⟩, hgm, rfl⟩
    let ψ : 𝓢(E2, ℂ) := hgc.toSchwartzMap hgcd
    refine ⟨ψ, ?_⟩
    change ψ.toLp 2 volume = hgm.toLp g
    apply Lp.ext
    filter_upwards [ψ.coeFn_toLp 2 volume, hgm.coeFn_toLp] with x h1 h2
    rw [h1, h2]; rfl
  · have hu_c : u.1 ∈ compactSubmodule := by rw [← opB0_domain]; exact u.2
    rcases hu_c with ⟨g, ⟨hgc, hgcd⟩, hgm, hg_eq⟩
    let ψ : 𝓢(E2, ℂ) := hgc.toSchwartzMap hgcd
    have hψ_eq : ψ.toLp 2 volume = u.1 := by
      rw [← hg_eq]
      apply Lp.ext
      filter_upwards [ψ.coeFn_toLp 2 volume, hgm.coeFn_toLp] with x h1 h2
      rw [h1, h2]; rfl
    have hAv : opA v = (opSchwartzCLM ψ).toLp 2 volume := by
      have hmem : ψ.toLp 2 volume ∈ opA.domain := by rw [hψ_eq, huv]; exact v.2
      have h1 := opA_apply ψ hmem
      have heq : (⟨ψ.toLp 2 volume, hmem⟩ : opA.domain) = v := Subtype.ext (hψ_eq.trans huv)
      rwa [heq] at h1
    have hB0u : opB0 u = (opSchwartzCLM ψ).toLp 2 volume := by
      have hle : opB0 ≤ opB := LinearPMap.domRestrict_le
      have hu_B : u.1 ∈ opB.domain := hle.1 u.2
      have h1 : opB0 u = opB ⟨u.1, hu_B⟩ := hle.2 rfl
      rw [h1]
      apply opB_eq_of_hasDerivAt
      rw [← hψ_eq]
      exact compactSubmodule_le_opB hgc hgcd
    rw [hB0u, hAv]

lemma opA_le_opB : opA ≤ opB := by
  rw [← opB0_adjoint_eq_opB]
  exact opA_isFormalAdjoint_opB0.symm.le_adjoint dense_opB0_domain

lemma opA_isClosable : opA.IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨opB, isSelfAdjoint_opB.isClosed, opA_le_opB⟩

lemma opB0_closure_eq_opB : opB0.closure = opB := by
  have hB0_clos : opB0.IsClosable := opA_isClosable.leIsClosable opB0_le_opA
  apply LinearPMap.eq_of_eq_graph
  rw [← hB0_clos.graph_closure_eq_closure_graph]
  -- Both `opB0.graph.topologicalClosure` and `opB.graph` are closed submodules of `H2 × H2`
  -- Move to `WithLp 2 (H2 × H2)` to use Hilbert-space orthogonal complement!
  let e := WithLp.linearEquiv 2 ℂ (H2 × H2)
  let G0 : Submodule ℂ (WithLp 2 (H2 × H2)) := opB0.graph.topologicalClosure.map e.symm.toLinearMap
  let G : Submodule ℂ (WithLp 2 (H2 × H2)) := opB.graph.map e.symm.toLinearMap
  have hle_graph : opB0.graph.topologicalClosure ≤ opB.graph := by
    have hB_closed : _root_.IsClosed (opB.graph : Set (H2 × H2)) := isSelfAdjoint_opB.isClosed
    have hle : opB0 ≤ opB := LinearPMap.domRestrict_le
    have hsub : (opB0.graph : Set (H2 × H2)) ⊆ (opB.graph : Set (H2 × H2)) :=
      LinearPMap.le_graph_of_le hle
    exact closure_minimal hsub hB_closed
  have hG0_le : G0 ≤ G := Submodule.map_mono hle_graph
  have hG0_closed : _root_.IsClosed (G0 : Set (WithLp 2 (H2 × H2))) := by
    have hcl : _root_.IsClosed (opB0.graph.topologicalClosure : Set (H2 × H2)) :=
      opB0.graph.isClosed_topologicalClosure
    have he_eq : (G0 : Set (WithLp 2 (H2 × H2))) =
        e ⁻¹' (opB0.graph.topologicalClosure : Set (H2 × H2)) := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [e] using hy
      · intro hp
        exact ⟨e p, hp, by simp [e]⟩
    rw [he_eq]
    exact hcl.preimage (WithLp.prod_continuous_ofLp _ _ _)
  have : CompleteSpace G0 := hG0_closed.completeSpace_coe
  apply le_antisymm hle_graph
  intro x hx
  have hxG : e.symm x ∈ G := ⟨x, hx, rfl⟩
  let p0 : WithLp 2 (H2 × H2) := G0.starProjection (e.symm x)
  let q : WithLp 2 (H2 × H2) := e.symm x - p0
  have hp0_mem : p0 ∈ G0 := G0.starProjection_apply_mem (e.symm x)
  have hq_G : q ∈ G := G.sub_mem hxG (hG0_le hp0_mem)
  have hq_orth : q ∈ G0ᗮ := Submodule.sub_starProjection_mem_orthogonal (e.symm x)
  obtain ⟨⟨u, v⟩, huv_graph, hq_eq⟩ := hq_G
  obtain ⟨⟨u', hu_dom⟩, hu_eq, hv_eq⟩ := opB.mem_graph_iff.mp huv_graph
  dsimp only at hu_eq hv_eq
  subst hu_eq; subst hv_eq
  have hinner_zero : ∀ ψ : opB0.domain, ⟪opB0 ψ, opB ⟨u', hu_dom⟩⟫_ℂ = ⟪ψ.1, -u'⟫_ℂ := fun ψ => by
    have hψ_mem : e.symm (ψ.1, opB0 ψ) ∈ G0 :=
      ⟨(ψ.1, opB0 ψ), opB0.graph.le_topologicalClosure (opB0.mem_graph_iff.mpr ⟨ψ, rfl, rfl⟩), rfl⟩
    have h0 := hq_orth (e.symm (ψ.1, opB0 ψ)) hψ_mem
    rw [← hq_eq] at h0
    have h0' : ⟪ψ.1, u'⟫_ℂ + ⟪opB0 ψ, opB ⟨u', hu_dom⟩⟫_ℂ = 0 := by
      rw [WithLp.prod_inner_apply] at h0
      exact h0
    rw [inner_neg_right]
    linear_combination h0'
  have hv_adj : opB ⟨u', hu_dom⟩ ∈ opB0.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨-u', fun ψ => by
      rw [← inner_conj_symm, ← hinner_zero ψ, inner_conj_symm]⟩
  have hv_adj_eq : opB0.adjoint ⟨opB ⟨u', hu_dom⟩, hv_adj⟩ = -u' :=
    LinearPMap.adjoint_apply_eq dense_opB0_domain _ fun ψ => by
      rw [← inner_conj_symm, ← hinner_zero ψ, inner_conj_symm]
  have hv_B : opB ⟨u', hu_dom⟩ ∈ opB.domain := (le_of_eq opB0_adjoint_eq_opB).1 hv_adj
  have hBv : opB ⟨opB ⟨u', hu_dom⟩, hv_B⟩ = -u' := by
    have h1 : opB0.adjoint ⟨opB ⟨u', hu_dom⟩, hv_adj⟩ = opB ⟨opB ⟨u', hu_dom⟩, hv_B⟩ := by
      exact (le_of_eq opB0_adjoint_eq_opB).2 rfl
    rw [← h1, hv_adj_eq]
  have hnorm_sum : (‖opB ⟨u', hu_dom⟩‖ ^ 2 : ℂ) + (‖u'‖ ^ 2 : ℂ) = 0 := by
    have h1 : ⟪opB ⟨u', hu_dom⟩, opB ⟨u', hu_dom⟩⟫_ℂ = ⟪opB ⟨opB ⟨u', hu_dom⟩, hv_B⟩, u'⟫_ℂ :=
      (opB_isFormalAdjoint ⟨opB ⟨u', hu_dom⟩, hv_B⟩ ⟨u', hu_dom⟩).symm
    rw [hBv, inner_neg_left, @inner_self_eq_norm_sq_to_K ℂ H2 _ _ _ _,
      @inner_self_eq_norm_sq_to_K ℂ H2 _ _ _ _] at h1
    simp only [Complex.coe_algebraMap] at h1
    linear_combination h1
  have hnorm_real : ‖opB ⟨u', hu_dom⟩‖ ^ 2 + ‖u'‖ ^ 2 = 0 := by
    exact_mod_cast hnorm_sum
  have hu0 : u' = 0 := by
    have : ‖u'‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖opB ⟨u', hu_dom⟩‖, sq_nonneg ‖u'‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hBu0 : opB ⟨u', hu_dom⟩ = 0 := by
    have : ‖opB ⟨u', hu_dom⟩‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖opB ⟨u', hu_dom⟩‖, sq_nonneg ‖u'‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hq0 : q = 0 := by
    rw [← hq_eq, hBu0, hu0]
    exact map_zero e.symm
  have hx_eq : e.symm x = p0 := sub_eq_zero.mp hq0
  have hx_G0 : e.symm x ∈ G0 := hx_eq ▸ hp0_mem
  obtain ⟨y, hy, hyeq⟩ := hx_G0
  have : y = x := e.symm.injective hyeq
  rwa [← this]

lemma opA_closure_eq_opB : opA.closure = opB := by
  have h1 : opB0.closure ≤ opA.closure := opA_isClosable.closure_mono opB0_le_opA
  have h2 : opA.closure ≤ opB.closure := isSelfAdjoint_opB.isClosed.isClosable.closure_mono opA_le_opB
  have hB_cl : opB.closure = opB := by
    apply LinearPMap.eq_of_eq_graph
    rw [← isSelfAdjoint_opB.isClosed.isClosable.graph_closure_eq_closure_graph]
    exact isSelfAdjoint_opB.isClosed.submodule_topologicalClosure_eq
  rw [opB0_closure_eq_opB] at h1
  rw [hB_cl] at h2
  exact le_antisymm h2 h1

/-! ### Section 6: Explicit Schwartz test function `φ` and failure at `t = 1` -/

noncomputable def bump0 : ContDiffBump (0 : E2) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def center (n : ℕ) : E2 := (n : ℝ) • e0

lemma norm_center_sub (m n : ℕ) (h : m ≠ n) : 1 ≤ ‖center m - center n‖ := by
  have hsq : ‖center m - center n‖ ^ 2 = ((m : ℝ) - (n : ℝ)) ^ 2 := by
    rw [norm_sq_E2]
    simp [center, e0]
  have hne : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast h
  have habs : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast h1
  calc (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := habs
    _ = Real.sqrt (((m : ℝ) - (n : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ = Real.sqrt (‖center m - center n‖ ^ 2) := by rw [hsq]
    _ = ‖center m - center n‖ := Real.sqrt_sq (norm_nonneg _)

noncomputable def phiFun (v : E2) : ℂ :=
  ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ n : ℂ) * (bump0 (v - center n) : ℂ)

lemma bump0_eq_zero_of_ge {w : E2} (hw : 1 / 4 ≤ ‖w‖) : bump0 w = 0 := by
  apply bump0.zero_of_le_dist
  simpa [dist_zero_right, bump0] using hw

lemma bump0_disjoint {v : E2} {m n : ℕ} (hmn : m ≠ n) (hm : ‖v - center m‖ < 1 / 3) :
    1 / 4 < ‖v - center n‖ := by
  have h1 := norm_center_sub m n hmn
  have htri : ‖center m - center n‖ ≤ ‖v - center m‖ + ‖v - center n‖ := by
    have : center m - center n = (v - center n) - (v - center m) := by abel
    rw [this]
    linarith [norm_sub_le (v - center n) (v - center m)]
  linarith

lemma phiFun_eq_single_on_ball (n : ℕ) {v : E2} (hv : ‖v - center n‖ < 1 / 3) :
    phiFun v = ((2 : ℝ)⁻¹ ^ n : ℂ) * (bump0 (v - center n) : ℂ) := by
  unfold phiFun
  rw [tsum_eq_single n]
  intro m hm
  have hfar := bump0_disjoint hm.symm hv
  rw [bump0_eq_zero_of_ge hfar.le]
  simp

lemma phiFun_eq_zero_of_far {v : E2} (hv : ∀ n : ℕ, 1 / 4 ≤ ‖v - center n‖) :
    phiFun v = 0 := by
  unfold phiFun
  have h0 : (fun n : ℕ => ((2 : ℝ)⁻¹ ^ n : ℂ) * (bump0 (v - center n) : ℂ)) = fun _ => 0 :=
    funext fun n => by rw [bump0_eq_zero_of_ge (hv n)]; simp
  rw [h0, tsum_zero]

lemma contDiff_phiFun : ContDiff ℝ ∞ phiFun := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hex : ∃ n : ℕ, ‖v - center n‖ < 1 / 3
  · obtain ⟨n, hn⟩ := hex
    have hev : phiFun =ᶠ[nhds v] fun w => ((2 : ℝ)⁻¹ ^ n : ℂ) * (bump0 (w - center n) : ℂ) := by
      have hopen : IsOpen {w : E2 | ‖w - center n‖ < 1 / 3} :=
        isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
      filter_upwards [hopen.mem_nhds hn] with w hw
      exact phiFun_eq_single_on_ball n hw
    have hcd : ContDiffAt ℝ ∞
        (fun w : E2 => ((2 : ℝ)⁻¹ ^ n : ℂ) * (bump0 (w - center n) : ℂ)) v := by
      have hsub : ContDiff ℝ ∞ (fun w : E2 => w - center n) := contDiff_id.sub contDiff_const
      exact contDiff_const.contDiffAt.mul
        ((Complex.ofRealCLM.contDiff.comp (bump0.contDiff.comp hsub)).contDiffAt)
    exact hcd.congr_of_eventuallyEq hev
  · push Not at hex
    have hev : phiFun =ᶠ[nhds v] 0 := by
      filter_upwards [Metric.ball_mem_nhds v (by norm_num : (0 : ℝ) < 1 / 12)] with w hw
      refine phiFun_eq_zero_of_far fun n => ?_
      have h1 := hex n
      have h2 : ‖w - v‖ < 1 / 12 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have htri : ‖v - center n‖ ≤ ‖w - center n‖ + ‖w - v‖ := by
        have : v - center n = (w - center n) - (w - v) := by abel
        rw [this]
        exact norm_sub_le _ _
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq hev

noncomputable def phiSchwartz : 𝓢(E2, ℂ) where
  toFun := phiFun
  smooth' := contDiff_phiFun
  decay' k m := by
    have hbm_cont : Continuous (fun w : E2 => ‖iteratedFDeriv ℝ m (fun u : E2 => (bump0 u : ℂ)) w‖) :=
      ((Complex.ofRealCLM.contDiff.comp bump0.contDiff).continuous_iteratedFDeriv (coe_le_infty m)).norm
    obtain ⟨Cm, hCm⟩ := (isCompact_closedBall (0 : E2) (1 / 2)).exists_bound_of_continuousOn
      hbm_cont.continuousOn
    have hCm_all : ∀ w : E2, ‖iteratedFDeriv ℝ m (fun u : E2 => (bump0 u : ℂ)) w‖ ≤ max Cm 0 := by
      intro w
      by_cases hw : ‖w‖ ≤ 1 / 2
      · have h1 := hCm w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left Cm 0)
      · push Not at hw
        have hev : (fun u : E2 => (bump0 u : ℂ)) =ᶠ[nhds w] 0 := by
          filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
            (by linarith : (1 / 4 : ℝ) < ‖w‖)] with u hu
          simp [bump0_eq_zero_of_ge hu.le]
        have h0 : iteratedFDeriv ℝ m (fun u : E2 => (bump0 u : ℂ)) w = 0 := by
          rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
          change iteratedFDeriv ℝ m (fun _ : E2 => (0 : ℂ)) w = 0
          rw [iteratedFDeriv_fun_zero]; rfl
        rw [h0, norm_zero]
        exact le_max_right Cm 0
    have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * (2 : ℝ)⁻¹ ^ n) atTop (nhds 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
      have hshift : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
        h1.comp (tendsto_add_atTop_nat 1)
      have hmul := hshift.const_mul (2 : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      push_cast
      rw [pow_succ, inv_pow]
      field_simp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    let fseq : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ k * (2 : ℝ)⁻¹ ^ n
    let B : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fseq)
    have hB_le : ∀ n : ℕ, fseq n ≤ B := fun n => by
      by_cases hn : n ≤ N
      · exact (Finset.le_sup' fseq (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
      · have h1 := hN n (by omega)
        have hnn : 0 ≤ fseq n := by positivity
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
        exact h1.le.trans (le_max_left _ _)
    refine ⟨B * max Cm 0, fun v => ?_⟩
    by_cases hex : ∃ n : ℕ, ‖v - center n‖ < 1 / 3
    · obtain ⟨n, hn⟩ := hex
      have hev : phiFun =ᶠ[nhds v] fun w => ((2 : ℝ)⁻¹ ^ n : ℂ) • (bump0 (w - center n) : ℂ) := by
        have hopen : IsOpen {w : E2 | ‖w - center n‖ < 1 / 3} :=
          isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
        filter_upwards [hopen.mem_nhds hn] with w hw
        simpa [smul_eq_mul] using phiFun_eq_single_on_ball n hw
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      have hcd_sub : ContDiff ℝ ∞ (fun w : E2 => (bump0 (w - center n) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (bump0.contDiff.comp (contDiff_id.sub contDiff_const))
      rw [iteratedFDeriv_const_smul_apply' (hcd_sub.contDiffAt.of_le (coe_le_infty m)),
        norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hshift_fd : ‖iteratedFDeriv ℝ m (fun w : E2 => (bump0 (w - center n) : ℂ)) v‖ =
          ‖iteratedFDeriv ℝ m (fun u : E2 => (bump0 u : ℂ)) (v - center n)‖ := by
        rw [iteratedFDeriv_comp_sub (f := fun u : E2 => (bump0 u : ℂ)) (a := center n) (x := v)]
      rw [hshift_fd]
      have hv_norm : ‖v‖ ≤ (n : ℝ) + 1 := by
        have hcn : ‖center n‖ = (n : ℝ) := by
          simp [center, e0, norm_smul]
        have htri : ‖v‖ ≤ ‖center n‖ + ‖v - center n‖ := by
          have : v = center n + (v - center n) := by abel
          calc ‖v‖ = ‖center n + (v - center n)‖ := congrArg norm this
            _ ≤ ‖center n‖ + ‖v - center n‖ := norm_add_le _ _
        linarith
      calc ‖v‖ ^ k * ((2 : ℝ)⁻¹ ^ n * ‖iteratedFDeriv ℝ m (fun u : E2 => (bump0 u : ℂ)) (v - center n)‖)
          = (‖v‖ ^ k * (2 : ℝ)⁻¹ ^ n) * ‖iteratedFDeriv ℝ m (fun u : E2 => (bump0 u : ℂ)) (v - center n)‖ := by
            ring
        _ ≤ fseq n * max Cm 0 := by
            refine mul_le_mul ?_ (hCm_all (v - center n)) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv_norm k) (by positivity)
        _ ≤ B * max Cm 0 := mul_le_mul_of_nonneg_right (hB_le n) (le_max_right Cm 0)
    · push Not at hex
      have hev : phiFun =ᶠ[nhds v] 0 := by
        filter_upwards [Metric.ball_mem_nhds v (by norm_num : (0 : ℝ) < 1 / 12)] with w hw
        refine phiFun_eq_zero_of_far fun n => ?_
        have h1 := hex n
        have h2 : ‖w - v‖ < 1 / 12 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have htri : ‖v - center n‖ ≤ ‖w - center n‖ + ‖w - v‖ := by
          have : v - center n = (w - center n) - (w - v) := by abel
          rw [this]; exact norm_sub_le _ _
        linarith
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ m (0 : E2 → ℂ) v = 0 := by
        change iteratedFDeriv ℝ m (fun _ : E2 => (0 : ℂ)) v = 0
        rw [iteratedFDeriv_fun_zero]; rfl
      rw [h0, norm_zero, mul_zero]
      have hB_nonneg : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
      exact mul_nonneg hB_nonneg (le_max_right Cm 0)

lemma phiSchwartz_center (n : ℕ) : phiSchwartz (center n) = ((2 : ℝ)⁻¹ ^ n : ℂ) := by
  change phiFun (center n) = _
  rw [phiFun_eq_single_on_ball n (by simp)]
  have hb0 : bump0 (0 : E2) = 1 := bump0.one_of_mem_closedBall (by simp [bump0])
  simp [hb0]

lemma not_exists_schwartz_U_one :
    ¬ ∃ ψ : 𝓢(E2, ℂ), U 1 (phiSchwartz.toLp 2 volume) = ψ.toLp 2 volume := by
  rintro ⟨ψ, hψ⟩
  -- Both `uFun 1 phiSchwartz` and `ψ` are continuous and agree a.e., hence everywhere!
  have hae : uFun 1 phiSchwartz =ᵐ[volume] (ψ : E2 → ℂ) := by
    have h1 := coeFn_U 1 (phiSchwartz.toLp 2 volume)
    have h2 := uFun_ae_eq (t := 1) (phiSchwartz.coeFn_toLp 2 volume)
    have h3 := ψ.coeFn_toLp 2 volume
    rw [hψ] at h1
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [← hx2, ← hx1, hx3]
  have hu_cont : Continuous (uFun 1 (phiSchwartz : E2 → ℂ)) := by
    unfold uFun
    refine (Complex.continuous_ofReal.comp ((contDiff_sqrt_jac.continuous).comp
      (continuous_const.prodMk (proj0.continuous.prodMk proj1.continuous)))).mul ?_
    exact phiSchwartz.continuous.comp (contDiff_flow 1).continuous
  have heq_all : ∀ v : E2, uFun 1 phiSchwartz v = ψ v :=
    congrFun ((hu_cont.ae_eq_iff_eq (volume : Measure E2) ψ.continuous).mp hae)
  -- `ψ` is bounded on `E2`, contradicting `‖ψ (center n)‖ = (exp 2 / 2)^n → ∞`
  obtain ⟨C, hC⟩ := ψ.decay' 0 0
  have hbound : ∀ n : ℕ, (Real.exp 2 / 2) ^ n ≤ C := fun n => by
    have hval := heq_all (center n)
    have hc0 : (center n) 0 = (n : ℝ) := by simp [center, e0]
    have hc1 : (center n) 1 = 0 := by simp [center, e0]
    have hfl : flow 1 (center n) = center n := by
      unfold flow
      rw [hc0, hc1, flowY_y_zero]
      ext i; fin_cases i <;> simp [center, e0]
    have hjac : Real.sqrt (jac 1 ((center n) 0) ((center n) 1)) = Real.exp (2 * (n : ℝ)) := by
      rw [hc0, hc1, jac_y_zero]
      have harg : 4 * (1 : ℝ) * (n : ℝ) = (2 * (n : ℝ)) + (2 * (n : ℝ)) := by ring
      rw [harg, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hpsi_n : ψ (center n) = ((Real.exp (2 * (n : ℝ)) * (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
      rw [← hval]
      unfold uFun
      rw [hjac, hfl, phiSchwartz_center]
      push_cast
      rfl
    have hpow : Real.exp (2 * (n : ℝ)) * (2 : ℝ)⁻¹ ^ n = (Real.exp 2 / 2) ^ n := by
      rw [div_eq_mul_inv, mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) 2]
    have hnorm : ‖ψ (center n)‖ = (Real.exp 2 / 2) ^ n := by
      rw [hpsi_n, hpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hCn := hC (center n)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hCn
    change ‖ψ (center n)‖ ≤ C at hCn
    rwa [hnorm] at hCn
  have hexp2 : (2 : ℝ) < Real.exp 2 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    have : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast this
  have hpow_le : (2 : ℝ) ^ n ≤ (Real.exp 2 / 2) ^ n :=
    pow_le_pow_left₀ (by norm_num) hexp2.le n
  linarith [hbound n, le_max_left C 0]

end OMA.P_mo_295752

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295752.main) := by
  intro hmain
  have h1 := hmain 2 OMA.P_mo_295752.symA OMA.P_mo_295752.opA
    OMA.P_mo_295752.hasSymbolEstimates_symA
    OMA.P_mo_295752.hasSchwartzAction_opA
    OMA.P_mo_295752.opA_isClosable
    (by rw [OMA.P_mo_295752.opA_closure_eq_opB]; exact OMA.P_mo_295752.isSelfAdjoint_opB)
    OMA.P_mo_295752.U
    (by rw [OMA.P_mo_295752.opA_closure_eq_opB]; exact OMA.P_mo_295752.generatedBy_U_opB)
    1 OMA.P_mo_295752.phiSchwartz
  exact OMA.P_mo_295752.not_exists_schwartz_U_one h1


