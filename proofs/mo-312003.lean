import OMAStatements.S_mo_312003
import Mathlib

namespace OMA.Aux312003

open OMA.S_mo_312003 MeasureTheory

noncomputable def dvec : Fin 3 × Fin 2 → ℝ := fun p => if p.1 = 0 then 1 / 2 else 1

noncomputable def eqv : (Fin 3 × Fin 2 → ℝ) ≃ₗ[ℝ] Space 3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 × Fin 2 → ℝ)).symm

noncomputable def T : Space 3 →ₗ[ℝ] Space 3 :=
  (eqv : (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] Space 3) ∘ₗ
    (Matrix.toLin' (Matrix.diagonal dvec) ∘ₗ (eqv.symm : Space 3 →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ)))

theorem T_apply (z : Space 3) (p : Fin 3 × Fin 2) : (T z) p = dvec p * z p := by
  simp [T, eqv, Matrix.mulVec_diagonal]

theorem det_T : LinearMap.det T = 1 / 4 := by
  unfold T
  rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_diagonal]
  simp [dvec, Fintype.prod_prod_type, Fin.prod_univ_succ]
  norm_num

noncomputable def Tc : Space 3 →L[ℝ] Space 3 := LinearMap.toContinuousLinearMap T

theorem Tc_apply (z : Space 3) : Tc z = T z := rfl

theorem det_Tc : Tc.det = 1 / 4 := by
  unfold Tc ContinuousLinearMap.det
  rw [LinearMap.coe_toContinuousLinearMap, det_T]

theorem dvec_ne (p : Fin 3 × Fin 2) : dvec p ≠ 0 := by
  unfold dvec
  split_ifs <;> norm_num

theorem Tc_inj : Function.Injective Tc := by
  intro z w h
  ext p
  have h1 := congrArg (fun v : Space 3 => v p) h
  simp only [Tc_apply, T_apply] at h1
  exact mul_left_cancel₀ (dvec_ne p) h1

theorem coord_T0 (z : Space 3) : coord (Tc z) 0 = (1 / 2 : ℂ) * coord z 0 := by
  simp only [coord, Tc_apply, T_apply, dvec]
  push_cast
  simp
  ring

theorem coord_T (z : Space 3) (i : Fin 3) (hi : i ≠ 0) : coord (Tc z) i = coord z i := by
  simp [coord, Tc_apply, T_apply, dvec, hi]

noncomputable def r (i : Fin 3) (z : Space 3) : ℝ := ‖coord z i‖

theorem r_cont (i : Fin 3) : Continuous (r i) := by
  unfold r coord
  fun_prop

theorem r_T0 (z : Space 3) : r 0 (Tc z) = r 0 z / 2 := by
  unfold r
  rw [coord_T0, norm_mul]
  norm_num
  ring

theorem r_T (z : Space 3) (i : Fin 3) (hi : i ≠ 0) : r i (Tc z) = r i z := by
  unfold r
  rw [coord_T z i hi]

noncomputable def Cset : Set (Space 3) :=
  {z | 4 / 5 < r 1 z ∧ r 1 z < 1 ∧ 4 / 5 < r 2 z ∧ r 2 z < 1}

noncomputable def R : Set (Space 3) := {z | (0 < r 0 z ∧ r 0 z < 1 / 4) ∧ z ∈ Cset}

noncomputable def S0 : Set (Space 3) := {z | (1 / 8 ≤ r 0 z ∧ r 0 z < 1 / 4) ∧ z ∈ Cset}

noncomputable def U0 : Set (Space 3) := {z | (1 / 8 < r 0 z ∧ r 0 z < 1 / 4) ∧ z ∈ Cset}

theorem meas_C : MeasurableSet Cset := by
  have h1 := (r_cont 1).measurable
  have h2 := (r_cont 2).measurable
  exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt h1 measurable_const).inter
    ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const)))

theorem meas_R : MeasurableSet R := by
  have h0 := (r_cont 0).measurable
  exact ((measurableSet_lt measurable_const h0).inter (measurableSet_lt h0 measurable_const)).inter
    meas_C

theorem meas_S0 : MeasurableSet S0 := by
  have h0 := (r_cont 0).measurable
  exact ((measurableSet_le measurable_const h0).inter (measurableSet_lt h0 measurable_const)).inter
    meas_C

theorem open_U0 : IsOpen U0 := by
  have h0 := r_cont 0
  have h1 := r_cont 1
  have h2 := r_cont 2
  exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
    ((isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))))

theorem coord_eqv (f : Fin 3 × Fin 2 → ℝ) (i : Fin 3) :
    coord (eqv f) i = (f (i, 0) : ℂ) + Complex.I * (f (i, 1) : ℂ) := by
  simp [coord, eqv]

theorem U0_nonempty : U0.Nonempty := by
  refine ⟨eqv (fun p => if p.2 = 0 then (if p.1 = 0 then 3 / 16 else 9 / 10) else 0), ?_⟩
  have e0 : r 0 (eqv (fun p => if p.2 = 0 then (if p.1 = 0 then 3 / 16 else 9 / 10) else 0))
      = 3 / 16 := by
    unfold r
    rw [coord_eqv]
    simp
  have e1 : r 1 (eqv (fun p => if p.2 = 0 then (if p.1 = 0 then 3 / 16 else 9 / 10) else 0))
      = 9 / 10 := by
    unfold r
    rw [coord_eqv]
    simp
  have e2 : r 2 (eqv (fun p => if p.2 = 0 then (if p.1 = 0 then 3 / 16 else 9 / 10) else 0))
      = 9 / 10 := by
    unfold r
    rw [coord_eqv]
    simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [e0, e1, e2] <;> norm_num

noncomputable def g (z : Space 3) : ENNReal := ENNReal.ofReal (1 / (r 0 z) ^ 2)

theorem T_maps (z : Space 3) (hz : z ∈ R) :
    (0 < r 0 (Tc z) ∧ r 0 (Tc z) < 1 / 8) ∧ Tc z ∈ Cset := by
  obtain ⟨⟨h1, h2⟩, hc⟩ := hz
  refine ⟨⟨by rw [r_T0]; linarith, by rw [r_T0]; linarith⟩, ?_⟩
  unfold Cset at hc ⊢
  simp only [Set.mem_ofPred_eq, r_T z 1 (by decide), r_T z 2 (by decide)] at hc ⊢
  exact hc

theorem cov : ∫⁻ x in Tc '' R, g x = ∫⁻ x in R, g x := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume meas_R
    (f := Tc) (f' := fun _ => Tc)
    (fun x _ => (Tc.hasFDerivAt).hasFDerivWithinAt) Tc_inj.injOn g
  rw [h]
  apply setLIntegral_congr_fun meas_R
  intro x hx
  have hr : 0 < r 0 x := hx.1.1
  show ENNReal.ofReal |Tc.det| * g (Tc x) = g x
  unfold g
  rw [det_Tc, r_T0, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_of_pos (by norm_num)]
  field_simp
  ring

theorem J_pos : 0 < ∫⁻ x in S0, g x := by
  have hU : 0 < volume U0 := open_U0.measure_pos volume U0_nonempty
  have hsub : U0 ⊆ S0 := fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  have h1 : volume U0 ≤ ∫⁻ x in S0, g x := by
    calc volume U0 ≤ volume S0 := measure_mono hsub
      _ = ∫⁻ _ in S0, 1 := by simp
      _ ≤ ∫⁻ x in S0, g x := by
        apply setLIntegral_mono' meas_S0
        intro x hx
        unfold g
        rw [ENNReal.one_le_ofReal]
        have ha : 1 / 8 ≤ r 0 x := hx.1.1
        have hb : r 0 x < 1 / 4 := hx.1.2
        rw [le_div_iff₀ (by positivity)]
        nlinarith
  exact lt_of_lt_of_le hU h1

theorem I_top : ∫⁻ x in R, g x = ⊤ := by
  by_contra hI
  have hdisj : Disjoint (Tc '' R) S0 := by
    rw [Set.disjoint_left]
    rintro w ⟨z, hz, rfl⟩ hw'
    have h1 := (T_maps z hz).1.2
    have h2 := hw'.1.1
    linarith
  have hsubR : Tc '' R ∪ S0 ⊆ R := by
    rintro w (⟨z, hz, rfl⟩ | hw)
    · obtain ⟨⟨h1, h2⟩, hc⟩ := T_maps z hz
      exact ⟨⟨h1, by linarith⟩, hc⟩
    · exact ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩
  have h1 : ∫⁻ x in Tc '' R ∪ S0, g x ≤ ∫⁻ x in R, g x := lintegral_mono_set hsubR
  rw [lintegral_union meas_S0 hdisj, cov] at h1
  have hJ : 0 < ∫⁻ x in S0, g x := J_pos
  have h2 : (∫⁻ x in R, g x) + (∫⁻ x in S0, g x) ≤ (∫⁻ x in R, g x) + 0 := by
    rw [add_zero]
    exact h1
  have h3 : ∫⁻ x in S0, g x ≤ 0 := (ENNReal.add_le_add_iff_left hI).1 h2
  exact absurd h3 (not_le.2 hJ)

theorem Q (a b : ℂ) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1 / 4) (hb : 4 / 5 < ‖b‖) (hb' : ‖b‖ < 1) :
    1 / 4 / ‖a‖ ≤ ‖a / b + b / a - 2‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 ha
  have hb0 : b ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : a / b + b / a - 2 = (a - b) ^ 2 / (a * b) := by
    field_simp
    ring
  rw [e, norm_div, norm_pow, norm_mul]
  have h1 : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le b a
  have h2 : 11 / 20 ≤ ‖a - b‖ := by linarith
  have h3 : (11 / 20 : ℝ) ^ 2 ≤ ‖a - b‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  have h4 : 0 ≤ ‖a‖ * (‖a - b‖ ^ 2 - 1 / 4 * ‖b‖) := mul_nonneg ha.le (by nlinarith)
  rw [div_le_div_iff₀ ha (mul_pos ha (by linarith))]
  nlinarith

noncomputable def Eset : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}

theorem integrand_eq (z : Space 3) (h : ∀ i : Fin 3, coord z i ≠ 0) :
    integrand Eset ∅ z = (coord z 0 / coord z 1 + coord z 1 / coord z 0 - 2) *
      (coord z 0 / coord z 2 + coord z 2 / coord z 0 - 2) := by
  unfold integrand
  rw [if_pos h, Finset.prod_empty, mul_one]
  unfold Eset
  rw [Finset.prod_pair (by decide)]
  rfl

theorem bound (z : Space 3) (hz : z ∈ R) :
    ENNReal.ofReal (1 / 16) * g z ≤ ‖integrand Eset ∅ z‖ₑ := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hz
  have hne : ∀ i : Fin 3, coord z i ≠ 0 := by
    intro i
    fin_cases i
    · exact norm_pos_iff.1 h1
    · exact norm_pos_iff.1 (lt_trans (by norm_num) h3)
    · exact norm_pos_iff.1 (lt_trans (by norm_num) h5)
  rw [integrand_eq z hne, ← ofReal_norm, norm_mul]
  unfold g
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have q1 := Q (coord z 0) (coord z 1) h1 h2 h3 h4
  have q2 := Q (coord z 0) (coord z 2) h1 h2 h5 h6
  have hpos : (0 : ℝ) ≤ 1 / 4 / ‖coord z 0‖ := by positivity
  have hmul := mul_le_mul q1 q2 hpos (le_trans hpos q1)
  have e : (1 : ℝ) / 16 * (1 / r 0 z ^ 2) = 1 / 4 / ‖coord z 0‖ * (1 / 4 / ‖coord z 0‖) := by
    unfold r
    field_simp
    ring
  rw [e]
  exact hmul

theorem norm_sq (z : Space 3) : ‖z‖ ^ 2 = r 0 z ^ 2 + r 1 z ^ 2 + r 2 z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [r, Complex.sq_norm, Complex.normSq_apply, coord]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

theorem R_sub : R ⊆ annulus 3 := by
  intro z hz
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hz
  have hn := norm_sq z
  have hnn := norm_nonneg z
  constructor
  · nlinarith
  · nlinarith

theorem not_int : ¬ IntegrableOn (integrand Eset ∅) (annulus 3) := by
  intro hint
  have hfin : ∫⁻ z in annulus 3, ‖integrand Eset ∅ z‖ₑ < ⊤ := hint.hasFiniteIntegral
  have hlow : ∫⁻ z in R, ENNReal.ofReal (1 / 16) * g z
      ≤ ∫⁻ z in annulus 3, ‖integrand Eset ∅ z‖ₑ := by
    calc ∫⁻ z in R, ENNReal.ofReal (1 / 16) * g z
        ≤ ∫⁻ z in R, ‖integrand Eset ∅ z‖ₑ := setLIntegral_mono' meas_R (fun z hz => bound z hz)
      _ ≤ ∫⁻ z in annulus 3, ‖integrand Eset ∅ z‖ₑ := lintegral_mono_set R_sub
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, I_top,
    ENNReal.mul_top (by simp)] at hlow
  exact absurd hfin (not_lt.2 hlow)

end OMA.Aux312003

open OMA.S_mo_312003 OMA.Aux312003 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312003.main := by
  refine ⟨3, by norm_num, Eset, ∅, ?_, ?_, ?_, ?_⟩
  · unfold Eset
    decide
  · intro e he
    simp at he
  · intro e he
    simp at he
  · exact integral_undef not_int
