import OMAStatements.S_mo_449916

open scoped ContDiff
open OMA.S_mo_449916

namespace OMA.P_mo_449916

noncomputable def z : Chart 0 →L[ℂ] ℂ := ContinuousLinearMap.proj 0

def strip : Set (Chart 0) := {x | (z x).re ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)}

lemma strip_open : IsOpen strip :=
  isOpen_Ioo.preimage (Complex.continuous_re.comp z.continuous)

lemma zero_mem_strip : 0 ∈ strip := by
  change (z 0).re ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
  norm_num

lemma unit_ne_zero {x : Chart 0} (hx : x ∈ strip) : 1 + z x ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hl : -(1 / 2 : ℝ) < (z x).re := hx.1
  simp at hr
  linarith

noncomputable def wAlt (x : Chart 0) : ℂ := z x / (1 + z x)

noncomputable def qAlt (x : Chart 0) : ℂ := ((1 + z x) ^ 2)⁻¹

noncomputable def weight (x : Chart 0) : ℝ := 1 / 2 + (z x).re

noncomputable def nextNumerator (x : Chart 0) : ℂ := (-(2 : ℂ) / 3) * (weight x : ℂ)

noncomputable def zeroForm (q : Chart 0 → ℂ) : Chart 0 → Numerator 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (Chart 0) (Fin 0) (q x)

lemma zeroForm_smooth {U : Set (Chart 0)} {q : Chart 0 → ℂ}
    (hq : ContDiffOn ℝ ∞ q U) : ContDiffOn ℝ ∞ (zeroForm q) U := by
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Chart 0) ℂ (Fin 0)).contDiff.comp_contDiffOn hq

lemma zeroForm_holomorphic {U : Set (Chart 0)} {q : Chart 0 → ℂ}
    (hq : ContDiffOn ℂ ∞ q U) : IsHolomorphicNumerator U (zeroForm q) := by
  refine ⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℂ (Chart 0) (Fin 0) (q x), ?_, ?_⟩
  · exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Chart 0) ℂ (Fin 0)).contDiff.comp_contDiffOn hq
  · intro x _ v
    rfl

lemma zeroForm_derivative (q : Chart 0 → ℂ) (x : Chart 0) (v : Fin 1 → Chart 0) :
    extDeriv (zeroForm q) x v = fderiv ℝ q x (v 0) := by
  unfold zeroForm
  rw [extDeriv_constOfIsEmpty]
  rfl

lemma wedge_one (w : Chart 0 → ℂ) (q : Chart 0 → Numerator 0)
    (x : Chart 0) (v : Fin 1 → Chart 0) :
    wedgeAt w q x v = fderiv ℂ w x (v 0) * q x (Fin.removeNth 0 v) := by
  simp [wedgeAt]

lemma z_derivative (x v : Chart 0) : fderiv ℂ z x v = z v := by
  rw [z.hasFDerivAt.fderiv]

lemma wAlt_derivative {x : Chart 0} (hx : x ∈ strip) (v : Chart 0) :
    fderiv ℂ wAlt x v = (1 + z x)⁻¹ ^ 2 * z v := by
  have hb : HasDerivAt (fun t : ℂ => 1 + t) 1 (z x) :=
    (hasDerivAt_id (z x)).const_add 1
  have hd := (hasDerivAt_id (z x)).div hb (unit_ne_zero hx)
  have h := (hd.comp_hasFDerivAt x z.hasFDerivAt).fderiv
  change fderiv ℂ wAlt x = ((1 * (1 + z x) - z x * 1) / (1 + z x) ^ 2) • z at h
  rw [h]
  simp only [smul_apply, smul_eq_mul]
  field_simp [unit_ne_zero hx] <;> ring

lemma qAlt_derivative {x : Chart 0} (hx : x ∈ strip) (v : Chart 0) :
    fderiv ℝ qAlt x v = -(2 : ℂ) / (1 + z x) ^ 3 * z v := by
  have hb : HasDerivAt (fun t : ℂ => 1 + t) 1 (z x) :=
    (hasDerivAt_id (z x)).const_add 1
  have hd := (hb.pow 2).inv (pow_ne_zero 2 (unit_ne_zero hx))
  have h := ((hd.comp_hasFDerivAt x z.hasFDerivAt).restrictScalars ℝ).fderiv
  change fderiv ℝ qAlt x =
    ((-((2 : ℂ) * (1 + z x) ^ (2 - 1) * 1) / ((1 + z x) ^ 2) ^ 2) • z).restrictScalars ℝ at h
  rw [h]
  simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply, smul_eq_mul]
  field_simp [unit_ne_zero hx] <;> ring

lemma wAlt_smooth : ContDiffOn ℂ ∞ wAlt strip := by
  have hb : ContDiff ℂ ∞ (fun x : Chart 0 => 1 + z x) :=
    contDiff_const.add z.contDiff
  exact z.contDiff.contDiffOn.div hb.contDiffOn (fun _ hx => unit_ne_zero hx)

lemma qAlt_smooth : ContDiffOn ℂ ∞ qAlt strip := by
  have hb : ContDiff ℂ ∞ (fun x : Chart 0 => 1 + z x) :=
    contDiff_const.add z.contDiff
  exact (hb.pow 2).contDiffOn.inv (fun _ hx => pow_ne_zero 2 (unit_ne_zero hx))

lemma weight_smooth : ContDiff ℝ ∞ weight :=
  contDiff_const.add (Complex.reCLM.contDiff.comp (z.restrictScalars ℝ).contDiff)

lemma nextNumerator_derivative (x v : Chart 0) :
    fderiv ℝ nextNumerator x v = (-(2 : ℂ) / 3) * ((z v).re : ℂ) := by
  let rePart := Complex.reCLM.comp (z.restrictScalars ℝ)
  have hw : HasFDerivAt weight rePart x := rePart.hasFDerivAt.const_add (1 / 2)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hw
  have h := (hc.const_mul (-(2 : ℂ) / 3)).fderiv
  rw [show fderiv ℝ nextNumerator x = _ from h]
  rfl

lemma equation_z : IsLocalEquation z strip z := by
  refine ⟨z.contDiff.contDiffOn, fun x _ => ⟨Iff.rfl, fun _ hd => ?_⟩⟩
  have h := congrArg (fun L : Chart 0 →L[ℂ] ℂ => L (fun _ => 1)) hd
  rw [z_derivative] at h
  change (1 : ℂ) = 0 at h
  exact one_ne_zero h

lemma equation_wAlt : IsLocalEquation z strip wAlt := by
  refine ⟨wAlt_smooth, fun x hx => ⟨?_, fun _ hd => ?_⟩⟩
  · unfold wAlt
    simp [div_eq_zero_iff, unit_ne_zero hx]
  · have h := congrArg (fun L : Chart 0 →L[ℂ] ℂ => L (fun _ => 1)) hd
    rw [wAlt_derivative hx] at h
    change (1 + z x)⁻¹ ^ 2 * 1 = 0 at h
    exact (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (unit_ne_zero hx))) one_ne_zero) h

/- On projective space of dimension one, the input is dz/z⁴. In the chart at
infinity with coordinate u = 1/z it is -u² du, so its sole pole is at z = 0. -/
noncomputable def polarPolynomial : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1

noncomputable def numeratorPolynomial : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2

lemma polar_value : affineValue polarPolynomial = z := by
  funext x
  unfold affineValue polarPolynomial
  rw [MvPolynomial.eval_X]
  rfl

lemma initial_value (x : Chart 0) (v : Fin 1 → Chart 0) :
    rationalTop numeratorPolynomial polarPolynomial 4 x v = z (v 0) / z x ^ 4 := by
  unfold rationalTop
  rw [polar_value]
  change affineValue numeratorPolynomial x / z x ^ 4 *
    Matrix.det (Matrix.of (fun i l : Fin 1 => v l i)) = _
  rw [Matrix.det_eq_elem_of_subsingleton _ 0]
  have hp : affineValue numeratorPolynomial x = 1 := by
    simp [affineValue, numeratorPolynomial]
  rw [hp]
  change 1 / z x ^ 4 * z (v 0) = z (v 0) / z x ^ 4
  ring

noncomputable def firstForm : TopForm 0 :=
  fun x v => nextNumerator x * z (v 0) / z x ^ 3

noncomputable def secondForm : TopForm 0 :=
  fun x v => ((-(2 : ℂ) / 3) * ((z (v 0)).re : ℂ)) / (2 * z x ^ 2)

/- Near zero both coordinate charts contain a common small disk. A smooth cutoff
equal to one on a smaller disk extends the two weights by zero outside the
common disk. Its complement is supported away from zero. The second round uses
only the coordinate z near zero. These choices give the displayed local germs. -/
lemma first_reduction :
    Reduces z strip 3 (rationalTop numeratorPolynomial polarPolynomial 4) firstForm true := by
  let eqns : Fin 2 → Chart 0 → ℂ := Fin.cases z (fun _ => wAlt)
  let nums : Fin 2 → Chart 0 → ℂ := Fin.cases (fun _ => 1) (fun _ => qAlt)
  let weights : Fin 2 → Chart 0 → ℝ := Fin.cases (fun x => 1 - weight x) (fun _ => weight)
  refine ⟨2, eqns, fun i => zeroForm (nums i), weights, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨equation_z, zeroForm_smooth contDiffOn_const, fun x _ _ v => ?_⟩
      change rationalTop numeratorPolynomial polarPolynomial 4 x v =
        wedgeAt z (zeroForm (fun _ => 1)) x v / z x ^ 4
      rw [initial_value, wedge_one, z_derivative]
      change _ = z (v 0) * 1 / z x ^ 4
      rw [mul_one]
    · refine ⟨equation_wAlt, zeroForm_smooth (qAlt_smooth.restrict_scalars ℝ), fun x hx hz v => ?_⟩
      change rationalTop numeratorPolynomial polarPolynomial 4 x v =
        wedgeAt wAlt (zeroForm qAlt) x v / wAlt x ^ 4
      rw [initial_value, wedge_one, wAlt_derivative hx]
      change _ = ((1 + z x)⁻¹ ^ 2 * z (v 0) * ((1 + z x) ^ 2)⁻¹) / (z x / (1 + z x)) ^ 4
      field_simp [hz, unit_ne_zero hx]
  · intro _ i
    fin_cases i
    · exact zeroForm_holomorphic contDiffOn_const
    · exact zeroForm_holomorphic qAlt_smooth
  · intro i
    fin_cases i
    · exact (contDiff_const.sub weight_smooth).contDiffOn
    · exact weight_smooth.contDiffOn
  · intro x hx
    have hl : -(1 / 2 : ℝ) < (z x).re := hx.1
    have hu : (z x).re < 1 / 2 := hx.2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ 1 - weight x
        unfold weight
        linarith
      · change 0 ≤ weight x
        unfold weight
        linarith
    · rw [Fin.sum_univ_two]
      change 1 - weight x + weight x = 1
      ring
  · intro x hx hz v
    rw [Fin.sum_univ_two]
    change firstForm x v =
      ((1 - weight x : ℝ) : ℂ) * (extDeriv (zeroForm (fun _ => 1)) x v / (3 * z x ^ 3)) +
      (weight x : ℂ) * (extDeriv (zeroForm qAlt) x v / (3 * wAlt x ^ 3))
    rw [zeroForm_derivative, zeroForm_derivative, qAlt_derivative hx]
    simp only [fderiv_const_apply, zero_apply, zero_div, mul_zero, zero_add]
    unfold firstForm nextNumerator wAlt
    field_simp [hz, unit_ne_zero hx]

lemma second_reduction : Reduces z strip 2 firstForm secondForm false := by
  refine ⟨1, fun _ => z, fun _ => zeroForm nextNumerator, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨equation_z, zeroForm_smooth ?_, fun x _ _ v => ?_⟩
    · have hc := Complex.ofRealCLM.contDiff.comp weight_smooth
      exact (contDiff_const.mul hc).contDiffOn
    · rw [wedge_one, z_derivative]
      change nextNumerator x * z (v 0) / z x ^ 3 = z (v 0) * nextNumerator x / z x ^ 3
      rw [mul_comm (nextNumerator x)]
  · simp
  · exact fun _ => contDiffOn_const
  · simp
  · intro x _ _ v
    rw [Fin.sum_univ_one, zeroForm_derivative, nextNumerator_derivative]
    simp [secondForm]

lemma nonzero_in_neighborhood {V : Set (Chart 0)} (hV : IsOpen V) (h0 : 0 ∈ V) :
    ∃ x ∈ V, z x ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0 h0
  let x : Chart 0 := fun _ => ((r / 2 : ℝ) : ℂ)
  refine ⟨x, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    simpa [x, abs_of_pos (half_pos hr), abs_of_pos hr] using (half_lt_self hr)
  · change ((r / 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (half_pos hr).ne'

/- The real-part differential takes different values on real and imaginary
tangent vectors. A factorization through a holomorphic differential would
require complex linearity on these vectors. -/
lemma secondForm_cannot_factor {V : Set (Chart 0)} (hV : IsOpen V) (h0 : 0 ∈ V)
    (w : Chart 0 → ℂ) (q : Chart 0 → Numerator 0) :
    ¬ Factors z V 2 secondForm w q := by
  intro h
  obtain ⟨x, hx, hzx⟩ := nonzero_in_neighborhood hV h0
  let v : Fin 1 → Chart 0 := fun _ _ => 1
  let vi : Fin 1 → Chart 0 := fun i => Complex.I • v i
  have h1 := h.2.2 x hx hzx v
  have h2 := h.2.2 x hx hzx vi
  rw [wedge_one] at h1 h2
  have hvec : (0 : Fin 1).removeNth vi = (0 : Fin 1).removeNth v :=
    Subsingleton.elim _ _
  have hlin : fderiv ℂ w x (vi 0) = Complex.I * fderiv ℂ w x (v 0) := by
    change fderiv ℂ w x (Complex.I • v 0) = _
    rw [map_smul]
    rfl
  rw [hvec, hlin, mul_assoc, mul_div_assoc, ← h1] at h2
  have hsecond0 : secondForm x vi = 0 := by
    have hzvi : z (vi 0) = Complex.I := by simp [vi, v, z]
    simp [secondForm, hzvi]
  have hsecond1 : secondForm x v ≠ 0 := by
    have hzv : z (v 0) = 1 := rfl
    simp only [secondForm, hzv, Complex.one_re, Complex.ofReal_one, mul_one]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hzx))
  exact (mul_ne_zero Complex.I_ne_zero hsecond1) (h2.symm.trans hsecond0)

end OMA.P_mo_449916

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449916.main) := by
  open OMA.P_mo_449916 in
  intro h
  have hp : numeratorPolynomial.IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow 0 2
  have hf : polarPolynomial.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 1
  have hs : ∀ a : Fin 2 → ℂ, a ≠ 0 → MvPolynomial.eval a polarPolynomial = 0 →
      ∃ i, MvPolynomial.eval a (MvPolynomial.pderiv i polarPolynomial) ≠ 0 := by
    intro a _ _
    exact ⟨1, by simp [polarPolynomial]⟩
  have ha : affineValue polarPolynomial (0 : Chart 0) = 0 := by simp [polar_value]
  obtain ⟨V, w, q, hV, h0, _, hq⟩ :=
    h 0 1 1 2 (by decide) (by decide) numeratorPolynomial polarPolynomial hp hf hs
      strip 0 strip_open zero_mem_strip ha firstForm secondForm
      (by rw [polar_value]; exact first_reduction) (by rw [polar_value]; exact second_reduction)
  rw [polar_value] at hq
  exact secondForm_cannot_factor hV h0 w q hq
