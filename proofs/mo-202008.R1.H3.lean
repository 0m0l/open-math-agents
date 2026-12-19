import OMAReductions.R_mo_202008_R1


namespace OMA.S_mo_202008_Proof

open OMA.S_mo_202008 MeasureTheory Filter Set Topology

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, g t = f t) (hd : g' = f') : HasDerivAt g g' x := by
  rw [hd]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)

/-! ### 1. Positivity, integrability, and scaling -/

private lemma cubicStep_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (cubicStep (a, b)).1 ∧ 0 < (cubicStep (a, b)).2 := by
  unfold cubicStep
  refine ⟨by positivity, ?_⟩
  apply Real.rpow_pos_of_pos
  have h1 : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
  positivity

private lemma cubicStep_iter_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < ((cubicStep^[n]) (a, b)).1 ∧ 0 < ((cubicStep^[n]) (a, b)).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact cubicStep_pos ih.1 ih.2

/-- Base dominating function on `(0, ∞)`: `1` on `(0, 1]` and `t^(-2)` on `(1, ∞)`. -/
private noncomputable def domFn (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else t ^ (-2 : ℝ)

private lemma integrableOn_domFn : IntegrableOn domFn (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
      integrableOn_const (by simp)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp [domFn, ht.2]
  · have h2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have hgt : 1 < t := ht
    simp [domFn, not_le.mpr hgt]

private lemma integrableOn_integrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (integrand (a, b)) (Ioi 0) := by
  let m : ℝ := min a b
  have hm : 0 < m := lt_min ha hb
  have hdom : IntegrableOn (fun t => max (1 / m ^ 3) 1 * domFn t) (Ioi 0) :=
    integrableOn_domFn.const_mul _
  refine Integrable.mono' hdom ?_ ?_
  · have hcont : ContinuousOn (integrand (a, b)) (Ioi 0) := by
      unfold integrand
      refine ContinuousOn.div continuousOn_id ?_ ?_
      · refine ContinuousOn.rpow_const ?_ (fun t ht => Or.inl (ne_of_gt ?_))
        · exact ((continuousOn_id.pow 3).add continuousOn_const).mul
            (((continuousOn_id.pow 3).add continuousOn_const).pow 2)
        · have ht0 : 0 < t := ht
          positivity
      · intro t ht
        have ht0 : 0 < t := ht
        exact ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hma : m ≤ a := min_le_left a b
    have hmb : m ≤ b := min_le_right a b
    have h1 : t ^ 3 + m ^ 3 ≤ t ^ 3 + a ^ 3 := by gcongr
    have h2 : t ^ 3 + m ^ 3 ≤ t ^ 3 + b ^ 3 := by gcongr
    have hden_ge : (t ^ 3 + m ^ 3) ^ 3 ≤ (t ^ 3 + a ^ 3) * (t ^ 3 + b ^ 3) ^ 2 := by
      have : (t ^ 3 + m ^ 3) ^ 3 = (t ^ 3 + m ^ 3) * (t ^ 3 + m ^ 3) ^ 2 := by ring
      rw [this]
      gcongr
    have hden_pos : 0 < (t ^ 3 + m ^ 3) ^ 3 := by positivity
    have hrpow : t ^ 3 + m ^ 3 ≤ ((t ^ 3 + a ^ 3) * (t ^ 3 + b ^ 3) ^ 2) ^ (1 / 3 : ℝ) := by
      have hcube : ((t ^ 3 + m ^ 3) ^ 3) ^ (1 / 3 : ℝ) = t ^ 3 + m ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [← hcube]
      exact Real.rpow_le_rpow (le_of_lt hden_pos) hden_ge (by norm_num)
    have hval_nn : 0 ≤ integrand (a, b) t := by
      unfold integrand
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hval_nn]
    have hle1 : integrand (a, b) t ≤ t / (t ^ 3 + m ^ 3) := by
      unfold integrand
      exact div_le_div_of_nonneg_left (le_of_lt ht0) (by positivity) hrpow
    refine le_trans hle1 ?_
    unfold domFn
    by_cases ht1 : t ≤ 1
    · simp only [ht1, ↓reduceIte, mul_one]
      have h2 : t / (t ^ 3 + m ^ 3) ≤ 1 / m ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_nonneg (le_of_lt ht0) 3, pow_pos hm 3]
      exact le_trans h2 (le_max_left _ _)
    · simp only [ht1, ↓reduceIte]
      have h2 : t / (t ^ 3 + m ^ 3) ≤ t ^ (-2 : ℝ) := by
        have ht2 : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
          rw [Real.rpow_neg (le_of_lt ht0), Real.rpow_two, one_div]
        rw [ht2, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hm 3]
      have hle_max : (1 : ℝ) ≤ max (1 / m ^ 3) 1 := le_max_right _ _
      have ht_nn : 0 ≤ t ^ (-2 : ℝ) := by positivity
      nlinarith

/-- Normalized kernel `K y t = t / ((t^3 + 1) * (t^3 + y^3)^2)^(1/3)`. -/
private noncomputable def K (y t : ℝ) : ℝ :=
  t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(2 / 3 : ℝ))

private noncomputable def F (y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), K y t

private lemma integrand_eq_K {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    integrand (1, y) t = K y t := by
  unfold integrand K
  have h1 : 0 < t ^ 3 + 1 := by positivity
  have h2 : 0 < t ^ 3 + y ^ 3 := by positivity
  rw [one_pow, Real.mul_rpow (le_of_lt h1) (by positivity),
    ← Real.rpow_natCast (t ^ 3 + y ^ 3) 2, ← Real.rpow_mul (le_of_lt h2)]
  have h23 : ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 := by norm_num
  rw [h23, Real.rpow_neg (le_of_lt h1), Real.rpow_neg (le_of_lt h2)]
  ring

private lemma integral_integrand_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), integrand (a, b) t) = (1 / a) * F (b / a) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (integrand (a, b)) 0 ha
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hpt : ∀ t ∈ Ioi (0 : ℝ), a * integrand (a, b) (a * t) = (1 / a) * K (b / a) t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [← integrand_eq_K (div_pos hb ha) ht0]
    unfold integrand
    have hfac : ((a * t) ^ 3 + a ^ 3) * ((a * t) ^ 3 + b ^ 3) ^ 2 =
        a ^ 9 * ((t ^ 3 + 1 ^ 3) * (t ^ 3 + (b / a) ^ 3) ^ 2) := by
      field_simp
    rw [hfac, Real.mul_rpow (by positivity) (by positivity)]
    have ha9 : (a ^ 9) ^ (1 / 3 : ℝ) = a ^ 3 := by
      rw [← Real.rpow_natCast a 9, ← Real.rpow_mul (le_of_lt ha)]
      norm_num
    rw [ha9]
    have hden_ne : (((t ^ 3 + 1 ^ 3) * (t ^ 3 + (b / a) ^ 3) ^ 2) ^ (1 / 3 : ℝ)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
    field_simp
  have h1 : (∫ t in Ioi (0 : ℝ), a * integrand (a, b) (a * t)) =
      a * ∫ t in Ioi (0 : ℝ), integrand (a, b) (a * t) := integral_const_mul a _
  have h2 : (∫ t in Ioi (0 : ℝ), (1 / a) * K (b / a) t) = (1 / a) * F (b / a) :=
    integral_const_mul (1 / a) _
  have h3 : (∫ t in Ioi (0 : ℝ), a * integrand (a, b) (a * t)) =
      ∫ t in Ioi (0 : ℝ), (1 / a) * K (b / a) t :=
    setIntegral_congr_fun measurableSet_Ioi hpt
  have h4 : a * ∫ t in Ioi (0 : ℝ), integrand (a, b) (a * t) = (1 / a) * F (b / a) := by
    rw [← h1, h3, h2]
  have h5 : (∫ t in Ioi (0 : ℝ), integrand (a, b) t) =
      a * ∫ t in Ioi (0 : ℝ), integrand (a, b) (a * t) := by
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have := congrArg (fun z => a * z) hcomp
    simp only [← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul] at this
    exact this.symm
  rw [h5, h4]

/-! ### 2. Derivatives of `F` under the integral sign -/

private noncomputable def K1 (y t : ℝ) : ℝ :=
  -2 * y ^ 2 * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ))

private noncomputable def K2 (y t : ℝ) : ℝ :=
  (6 * y ^ 4 - 4 * y * t ^ 3) * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ))

private noncomputable def F1 (y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), K1 y t
private noncomputable def F2 (y : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), K2 y t

private lemma hasDerivAt_K {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun s => K s t) (K1 y t) y := by
  have hpos : 0 < t ^ 3 + y ^ 3 := by positivity
  have hinner : HasDerivAt (fun s => t ^ 3 + s ^ 3) (3 * y ^ 2) y := by
    simpa using (hasDerivAt_pow 3 y).const_add (t ^ 3)
  have hrpow := hinner.rpow_const (p := -(2 / 3 : ℝ)) (Or.inl (ne_of_gt hpos))
  have hmul := hrpow.const_mul (t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)))
  refine hasDerivAt_congr hmul (fun s => by unfold K; ring) ?_
  have hexp : -(2 / 3 : ℝ) - 1 = -(5 / 3 : ℝ) := by norm_num
  rw [hexp]
  unfold K1
  ring

private lemma hasDerivAt_K1 {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun s => K1 s t) (K2 y t) y := by
  have hpos : 0 < t ^ 3 + y ^ 3 := by positivity
  have h1 : HasDerivAt (fun s => -2 * s ^ 2 * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)))
      (-4 * y * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ))) y := by
    have hp := ((hasDerivAt_pow 2 y).const_mul (-2 : ℝ)).mul_const (t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)))
    refine hasDerivAt_congr hp (fun s => by ring) ?_
    norm_num
    ring
  have hinner : HasDerivAt (fun s => t ^ 3 + s ^ 3) (3 * y ^ 2) y := by
    simpa using (hasDerivAt_pow 3 y).const_add (t ^ 3)
  have h2 := hinner.rpow_const (p := -(5 / 3 : ℝ)) (Or.inl (ne_of_gt hpos))
  have hprod := h1.mul h2
  refine hasDerivAt_congr hprod (fun s => by unfold K1; rfl) ?_
  have hexp : -(5 / 3 : ℝ) - 1 = -(8 / 3 : ℝ) := by norm_num
  rw [hexp]
  have hsplit : (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) =
      (t ^ 3 + y ^ 3) * (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ)) := by
    conv_lhs => rw [show -(5 / 3 : ℝ) = 1 + -(8 / 3 : ℝ) by norm_num]
    rw [Real.rpow_add hpos, Real.rpow_one]
  unfold K2
  rw [hsplit]
  ring

private lemma norm_K1_le {y₀ y t : ℝ} (hy₀ : 0 < y₀) (hyL : y₀ / 2 ≤ y) (hyU : y ≤ 2 * y₀)
    (ht : 0 < t) :
    ‖K1 y t‖ ≤ (8 * y₀ ^ 2 * max (1 / (y₀ / 2) ^ 5) 1) * domFn t := by
  have hy : 0 < y := by linarith
  have hm : 0 < y₀ / 2 := by linarith
  have hpos1 : 0 < t ^ 3 + 1 := by positivity
  have hpos2 : 0 < t ^ 3 + y ^ 3 := by positivity
  unfold K1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_neg (by norm_num : (-2 : ℝ) < 0),
    abs_of_pos (by positivity : 0 < y ^ 2),
    abs_of_pos ht,
    abs_of_pos (Real.rpow_pos_of_pos hpos1 _),
    abs_of_pos (Real.rpow_pos_of_pos hpos2 _)]
  have hy2 : y ^ 2 ≤ 4 * y₀ ^ 2 := by nlinarith
  have h1le : (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (le_of_lt hpos1)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [pow_pos ht 3]) (by norm_num))
  have hbase : t ^ 3 + (y₀ / 2) ^ 3 ≤ t ^ 3 + y ^ 3 := by gcongr
  have h2le : (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) ≤ (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) := by
    rw [Real.rpow_neg (le_of_lt hpos2), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
  have hstep1 : -(-2 : ℝ) * y ^ 2 * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) ≤
      8 * y₀ ^ 2 * (t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ))) := by
    have ha : -(-2 : ℝ) * y ^ 2 * t ≤ 8 * y₀ ^ 2 * t := by nlinarith
    have hb : (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) ≤
        (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) := by
      have hp1 : 0 ≤ (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) := by positivity
      have hp2 : 0 ≤ (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) := by positivity
      nlinarith
    calc -(-2 : ℝ) * y ^ 2 * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ))
        = (-(-2 : ℝ) * y ^ 2 * t) *
          ((t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ))) := by ring
      _ ≤ (8 * y₀ ^ 2 * t) * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) :=
          mul_le_mul ha hb (by positivity) (by positivity)
      _ = 8 * y₀ ^ 2 * (t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ))) := by ring
  refine le_trans hstep1 ?_
  have hmain : t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) ≤
      max (1 / (y₀ / 2) ^ 5) 1 * domFn t := by
    unfold domFn
    by_cases ht1 : t ≤ 1
    · simp only [ht1, ↓reduceIte, mul_one]
      have hge : (y₀ / 2) ^ 3 ≤ t ^ 3 + (y₀ / 2) ^ 3 := by linarith [pow_pos ht 3]
      have hrp : (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) ≤ 1 / (y₀ / 2) ^ 5 := by
        rw [Real.rpow_neg (by positivity), one_div]
        apply inv_anti₀ (by positivity)
        have heq : (y₀ / 2) ^ 5 = ((y₀ / 2) ^ 3) ^ (5 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (y₀ / 2) 3, ← Real.rpow_mul (le_of_lt hm)]
          norm_num
        rw [heq]
        exact Real.rpow_le_rpow (by positivity) hge (by norm_num)
      have hle : t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) ≤ 1 / (y₀ / 2) ^ 5 := by
        have : 0 ≤ (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) := by positivity
        nlinarith
      exact le_trans hle (le_max_left _ _)
    · simp only [ht1, ↓reduceIte]
      have htgt1 : 1 < t := not_le.mp ht1
      have hge : t ^ 3 ≤ t ^ 3 + (y₀ / 2) ^ 3 := by linarith [pow_pos hm 3]
      have hrp : (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) ≤ t ^ (-5 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt ht)]
        apply inv_anti₀ (by positivity)
        have heq : t ^ (5 : ℝ) = (t ^ 3) ^ (5 / 3 : ℝ) := by
          rw [← Real.rpow_natCast t 3, ← Real.rpow_mul (le_of_lt ht)]
          norm_num
        rw [heq]
        exact Real.rpow_le_rpow (by positivity) hge (by norm_num)
      have hprod : t * t ^ (-5 : ℝ) ≤ t ^ (-2 : ℝ) := by
        have h1 : t * t ^ (-5 : ℝ) = t ^ (-4 : ℝ) := by
          have : t ^ (1 : ℝ) * t ^ (-5 : ℝ) = t ^ ((1 : ℝ) + (-5 : ℝ)) := (Real.rpow_add ht 1 (-5)).symm
          rw [Real.rpow_one] at this
          rw [this]
          norm_num
        rw [h1]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt htgt1) (by norm_num)
      have hle : t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)) ≤ t ^ (-2 : ℝ) := by
        nlinarith
      have hle1 : (1 : ℝ) ≤ max (1 / (y₀ / 2) ^ 5) 1 := le_max_right _ _
      nlinarith [Real.rpow_pos_of_pos ht (-2 : ℝ)]
  have h8 : 0 ≤ 8 * y₀ ^ 2 := by positivity
  calc 8 * y₀ ^ 2 * (t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(5 / 3 : ℝ)))
      ≤ 8 * y₀ ^ 2 * (max (1 / (y₀ / 2) ^ 5) 1 * domFn t) := mul_le_mul_of_nonneg_left hmain h8
    _ = 8 * y₀ ^ 2 * max (1 / (y₀ / 2) ^ 5) 1 * domFn t := by ring

private lemma norm_K2_le {y₀ y t : ℝ} (hy₀ : 0 < y₀) (hyL : y₀ / 2 ≤ y) (hyU : y ≤ 2 * y₀)
    (ht : 0 < t) :
    ‖K2 y t‖ ≤
      ((160 * y₀ ^ 4 + 8 * y₀) * max (1 / (y₀ / 2) ^ 8) 1) * domFn t := by
  have hy : 0 < y := by linarith
  have hm : 0 < y₀ / 2 := by linarith
  have hpos1 : 0 < t ^ 3 + 1 := by positivity
  have hpos2 : 0 < t ^ 3 + y ^ 3 := by positivity
  unfold K2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos ht,
    abs_of_pos (Real.rpow_pos_of_pos hpos1 _),
    abs_of_pos (Real.rpow_pos_of_pos hpos2 _)]
  have hcoeff : |6 * y ^ 4 - 4 * y * t ^ 3| ≤ 160 * y₀ ^ 4 + 8 * y₀ * t ^ 3 := by
    have htri := abs_sub (6 * y ^ 4) (4 * y * t ^ 3)
    rw [abs_of_pos (by positivity : 0 < 6 * y ^ 4),
      abs_of_pos (by positivity : 0 < 4 * y * t ^ 3)] at htri
    have hy4 : y ^ 4 ≤ 16 * y₀ ^ 4 := by
      have : y ^ 2 ≤ 4 * y₀ ^ 2 := by nlinarith
      nlinarith
    have ht3 : 0 ≤ t ^ 3 := by positivity
    nlinarith [pow_nonneg (le_of_lt hy₀) 4]
  have h1le : (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (le_of_lt hpos1)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [pow_pos ht 3]) (by norm_num))
  have hbase : t ^ 3 + (y₀ / 2) ^ 3 ≤ t ^ 3 + y ^ 3 := by gcongr
  have h2le : (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ)) ≤ (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) := by
    rw [Real.rpow_neg (le_of_lt hpos2), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
  have hstep1 : |6 * y ^ 4 - 4 * y * t ^ 3| * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) *
        (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ)) ≤
      (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) := by
    have ha : (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ)) ≤
        (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) := by
      have hp1 : 0 ≤ (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ)) := by positivity
      have hp2 : 0 ≤ (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) := by positivity
      nlinarith
    have hprod1 : |6 * y ^ 4 - 4 * y * t ^ 3| * t ≤ (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t :=
      mul_le_mul_of_nonneg_right hcoeff (le_of_lt ht)
    calc |6 * y ^ 4 - 4 * y * t ^ 3| * t * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) *
          (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ))
        = (|6 * y ^ 4 - 4 * y * t ^ 3| * t) *
          ((t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) * (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ))) := by ring
      _ ≤ ((160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t) * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) :=
          mul_le_mul hprod1 ha (by positivity) (by positivity)
      _ = (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) := by ring
  refine le_trans hstep1 ?_
  unfold domFn
  by_cases ht1 : t ≤ 1
  · simp only [ht1, ↓reduceIte, mul_one]
    have ht3_le : t ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt ht) ht1
    have hge : (y₀ / 2) ^ 3 ≤ t ^ 3 + (y₀ / 2) ^ 3 := by linarith [pow_pos ht 3]
    have hrp : (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) ≤ 1 / (y₀ / 2) ^ 8 := by
      rw [Real.rpow_neg (by positivity), one_div]
      apply inv_anti₀ (by positivity)
      have heq : (y₀ / 2) ^ 8 = ((y₀ / 2) ^ 3) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (y₀ / 2) 3, ← Real.rpow_mul (le_of_lt hm)]
        norm_num
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have h1 : (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t ≤ 160 * y₀ ^ 4 + 8 * y₀ := by
      have ha : 160 * y₀ ^ 4 + 8 * y₀ * t ^ 3 ≤ 160 * y₀ ^ 4 + 8 * y₀ := by nlinarith
      have hb : 0 ≤ 160 * y₀ ^ 4 + 8 * y₀ := by positivity
      calc (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t ≤ (160 * y₀ ^ 4 + 8 * y₀) * 1 :=
            mul_le_mul ha ht1 (le_of_lt ht) hb
        _ = 160 * y₀ ^ 4 + 8 * y₀ := mul_one _
    have h2 : (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) ≤
        (160 * y₀ ^ 4 + 8 * y₀) * (1 / (y₀ / 2) ^ 8) :=
      mul_le_mul h1 hrp (by positivity) (by positivity)
    exact le_trans h2 (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · simp only [ht1, ↓reduceIte]
    have htgt1 : 1 < t := not_le.mp ht1
    have ht3_ge : 1 ≤ t ^ 3 := one_le_pow₀ (le_of_lt htgt1)
    have hge : t ^ 3 ≤ t ^ 3 + (y₀ / 2) ^ 3 := by linarith [pow_pos hm 3]
    have hrp : (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) ≤ t ^ (-8 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt ht)]
      apply inv_anti₀ (by positivity)
      have heq : t ^ (8 : ℝ) = (t ^ 3) ^ (8 / 3 : ℝ) := by
        rw [← Real.rpow_natCast t 3, ← Real.rpow_mul (le_of_lt ht)]
        norm_num
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have h1 : (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t ≤ (160 * y₀ ^ 4 + 8 * y₀) * t ^ 4 := by
      have ha : 160 * y₀ ^ 4 ≤ 160 * y₀ ^ 4 * t ^ 3 := by
        have hp : 0 ≤ 160 * y₀ ^ 4 := by positivity
        nlinarith
      have hb : 160 * y₀ ^ 4 + 8 * y₀ * t ^ 3 ≤ (160 * y₀ ^ 4 + 8 * y₀) * t ^ 3 := by linarith
      calc (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t ≤ ((160 * y₀ ^ 4 + 8 * y₀) * t ^ 3) * t :=
            mul_le_mul_of_nonneg_right hb (le_of_lt ht)
        _ = (160 * y₀ ^ 4 + 8 * y₀) * t ^ 4 := by ring
    have h2 : (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ)) ≤
        (160 * y₀ ^ 4 + 8 * y₀) * (t ^ 4 * t ^ (-8 : ℝ)) := by
      calc (160 * y₀ ^ 4 + 8 * y₀ * t ^ 3) * t * (t ^ 3 + (y₀ / 2) ^ 3) ^ (-(8 / 3 : ℝ))
          ≤ ((160 * y₀ ^ 4 + 8 * y₀) * t ^ 4) * t ^ (-8 : ℝ) :=
            mul_le_mul h1 hrp (by positivity) (by positivity)
        _ = (160 * y₀ ^ 4 + 8 * y₀) * (t ^ 4 * t ^ (-8 : ℝ)) := by ring
    have h3 : t ^ 4 * t ^ (-8 : ℝ) ≤ t ^ (-2 : ℝ) := by
      have heq : t ^ 4 * t ^ (-8 : ℝ) = t ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast t 4, ← Real.rpow_add ht]
        norm_num
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt htgt1) (by norm_num)
    have h4 : (160 * y₀ ^ 4 + 8 * y₀) * (t ^ 4 * t ^ (-8 : ℝ)) ≤
        (160 * y₀ ^ 4 + 8 * y₀) * t ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hle1 : (1 : ℝ) ≤ max (1 / (y₀ / 2) ^ 8) 1 := le_max_right _ _
    have h5 : (160 * y₀ ^ 4 + 8 * y₀) * t ^ (-2 : ℝ) ≤
        ((160 * y₀ ^ 4 + 8 * y₀) * max (1 / (y₀ / 2) ^ 8) 1) * t ^ (-2 : ℝ) := by
      have hmul : (160 * y₀ ^ 4 + 8 * y₀) * 1 ≤
          (160 * y₀ ^ 4 + 8 * y₀) * max (1 / (y₀ / 2) ^ 8) 1 :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
      rw [mul_one] at hmul
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    exact le_trans h2 (le_trans h4 h5)

private lemma integrableOn_K {y : ℝ} (hy : 0 < y) : IntegrableOn (K y) (Ioi 0) := by
  refine (integrableOn_integrand zero_lt_one hy).congr_fun (fun t ht => ?_) measurableSet_Ioi
  exact integrand_eq_K hy ht

private lemma continuousOn_K {y : ℝ} (hy : 0 < y) : ContinuousOn (K y) (Ioi 0) := by
  unfold K
  refine (continuousOn_id.mul ?_).mul ?_
  · exact ((continuousOn_id.pow 3).add continuousOn_const).rpow_const
      (fun t ht => Or.inl (ne_of_gt (add_pos (pow_pos ht 3) one_pos)))
  · exact ((continuousOn_id.pow 3).add continuousOn_const).rpow_const
      (fun t ht => Or.inl (ne_of_gt (add_pos (pow_pos ht 3) (pow_pos hy 3))))

private lemma continuousOn_K1 {y : ℝ} (hy : 0 < y) : ContinuousOn (K1 y) (Ioi 0) := by
  unfold K1
  refine (((continuousOn_const.mul continuousOn_id).mul ?_).mul ?_)
  · exact ((continuousOn_id.pow 3).add continuousOn_const).rpow_const
      (fun t ht => Or.inl (ne_of_gt (add_pos (pow_pos ht 3) one_pos)))
  · exact ((continuousOn_id.pow 3).add continuousOn_const).rpow_const
      (fun t ht => Or.inl (ne_of_gt (add_pos (pow_pos ht 3) (pow_pos hy 3))))

private lemma continuousOn_K2 {y : ℝ} (hy : 0 < y) : ContinuousOn (K2 y) (Ioi 0) := by
  unfold K2
  refine (((((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 3))).mul
      continuousOn_id).mul ?_).mul ?_))
  · exact ((continuousOn_id.pow 3).add continuousOn_const).rpow_const
      (fun t ht => Or.inl (ne_of_gt (add_pos (pow_pos ht 3) one_pos)))
  · exact ((continuousOn_id.pow 3).add continuousOn_const).rpow_const
      (fun t ht => Or.inl (ne_of_gt (add_pos (pow_pos ht 3) (pow_pos hy 3))))

private lemma hasDerivAt_F {y₀ : ℝ} (hy₀ : 0 < y₀) :
    IntegrableOn (K1 y₀) (Ioi 0) ∧ HasDerivAt F (F1 y₀) y₀ := by
  have hs : Icc (y₀ / 2) (2 * y₀) ∈ 𝓝 y₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (K y) (volume.restrict (Ioi 0)) := by
    filter_upwards [Ioi_mem_nhds hy₀] with y hy
    exact (continuousOn_K hy).aestronglyMeasurable measurableSet_Ioi
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := K) (F' := K1) (x₀ := y₀)
    hs hmeas (integrableOn_K hy₀)
    ((continuousOn_K1 hy₀).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      exact norm_K1_le hy₀ hy.1 hy.2 ht)
    (integrableOn_domFn.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      exact hasDerivAt_K (by linarith [hy.1]) ht)

private lemma hasDerivAt_F1 {y₀ : ℝ} (hy₀ : 0 < y₀) :
    IntegrableOn (K2 y₀) (Ioi 0) ∧ HasDerivAt F1 (F2 y₀) y₀ := by
  have hs : Icc (y₀ / 2) (2 * y₀) ∈ 𝓝 y₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (K1 y) (volume.restrict (Ioi 0)) := by
    filter_upwards [Ioi_mem_nhds hy₀] with y hy
    exact (continuousOn_K1 hy).aestronglyMeasurable measurableSet_Ioi
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := K1) (F' := K2) (x₀ := y₀)
    hs hmeas (hasDerivAt_F hy₀).1
    ((continuousOn_K2 hy₀).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      exact norm_K2_le hy₀ hy.1 hy.2 ht)
    (integrableOn_domFn.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      exact hasDerivAt_K1 (by linarith [hy.1]) ht)

/-! ### 3. Picard–Fuchs ODE for `F` -/

private noncomputable def antiA (y t : ℝ) : ℝ :=
  2 * y ^ 2 * t ^ 2 * (t ^ 3 + 1) ^ (2 / 3 : ℝ) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ))

private lemma hasDerivAt_antiA {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    HasDerivAt (antiA y)
      (y * (1 - y ^ 3) * K2 y t + (1 - 4 * y ^ 3) * K1 y t - 2 * y ^ 2 * K y t) t := by
  have hpos1 : 0 < t ^ 3 + 1 := by positivity
  have hpos2 : 0 < t ^ 3 + y ^ 3 := by positivity
  have ht3 : HasDerivAt (fun s => s ^ 3 + 1) (3 * t ^ 2) t := by
    simpa using (hasDerivAt_pow 3 t).add_const (1 : ℝ)
  have ht3y : HasDerivAt (fun s => s ^ 3 + y ^ 3) (3 * t ^ 2) t := by
    simpa using (hasDerivAt_pow 3 t).add_const (y ^ 3)
  have h1 : HasDerivAt (fun s => 2 * y ^ 2 * s ^ 2) (4 * y ^ 2 * t) t :=
    hasDerivAt_congr ((hasDerivAt_pow 2 t).const_mul (2 * y ^ 2)) (fun _ => rfl) (by norm_num; ring)
  have h2 := ht3.rpow_const (p := (2 / 3 : ℝ)) (Or.inl (ne_of_gt hpos1))
  have h3 := ht3y.rpow_const (p := -(5 / 3 : ℝ)) (Or.inl (ne_of_gt hpos2))
  have hprod := (h1.mul h2).mul h3
  refine hasDerivAt_congr hprod (fun s => by unfold antiA; rfl) ?_
  have h23 : (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) := by norm_num
  have h53 : -(5 / 3 : ℝ) - 1 = -(8 / 3 : ℝ) := by norm_num
  rw [h23, h53]
  have hpow1 : (t ^ 3 + 1) ^ (2 / 3 : ℝ) = (t ^ 3 + 1) * (t ^ 3 + 1) ^ (-(1 / 3 : ℝ)) := by
    conv_lhs => rw [show (2 / 3 : ℝ) = 1 + -(1 / 3 : ℝ) by norm_num]
    rw [Real.rpow_add hpos1, Real.rpow_one]
  have hpow2 : (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) =
      (t ^ 3 + y ^ 3) * (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ)) := by
    conv_lhs => rw [show -(5 / 3 : ℝ) = 1 + -(8 / 3 : ℝ) by norm_num]
    rw [Real.rpow_add hpos2, Real.rpow_one]
  have hpow3 : (t ^ 3 + y ^ 3) ^ (-(2 / 3 : ℝ)) =
      (t ^ 3 + y ^ 3) ^ 2 * (t ^ 3 + y ^ 3) ^ (-(8 / 3 : ℝ)) := by
    conv_lhs => rw [show -(2 / 3 : ℝ) = 2 + -(8 / 3 : ℝ) by norm_num]
    rw [Real.rpow_add hpos2, Real.rpow_two]
  unfold K K1 K2
  simp only [Pi.mul_apply]
  rw [hpow1, hpow2, hpow3]
  ring

private lemma tendsto_antiA_atTop {y : ℝ} (hy : 0 < y) :
    Tendsto (antiA y) atTop (𝓝 0) := by
  have hzero : Tendsto (fun t : ℝ => (4 * y ^ 2) * t⁻¹) atTop (𝓝 ((4 * y ^ 2) * 0)) :=
    tendsto_inv_atTop_zero.const_mul (4 * y ^ 2)
  rw [mul_zero] at hzero
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hpos1 : 0 < t ^ 3 + 1 := by positivity
  have hpos2 : 0 < t ^ 3 + y ^ 3 := by positivity
  unfold antiA
  have hnn : 0 ≤ 2 * y ^ 2 * t ^ 2 * (t ^ 3 + 1) ^ (2 / 3 : ℝ) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1 : (t ^ 3 + 1) ^ (2 / 3 : ℝ) ≤ 2 * t ^ 2 := by
    have ht3_ge : 1 ≤ t ^ 3 := one_le_pow₀ ht
    have hle : t ^ 3 + 1 ≤ 2 * t ^ 3 := by linarith
    have h2 : (t ^ 3 + 1) ^ (2 / 3 : ℝ) ≤ (2 * t ^ 3) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hle (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
    have h2p : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have ht2 : (t ^ 3) ^ (2 / 3 : ℝ) = t ^ 2 := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_mul (le_of_lt ht0)]
      norm_num
    rw [ht2] at h2
    nlinarith [pow_pos ht0 2]
  have h2 : (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) ≤ (t ^ 5)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    have hle : t ^ 3 ≤ t ^ 3 + y ^ 3 := by linarith [pow_pos hy 3]
    have ht5 : (t ^ 3) ^ (5 / 3 : ℝ) = t ^ 5 := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_mul (le_of_lt ht0)]
      norm_num
    rw [← ht5]
    exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have hprod : 2 * y ^ 2 * t ^ 2 * (t ^ 3 + 1) ^ (2 / 3 : ℝ) * (t ^ 3 + y ^ 3) ^ (-(5 / 3 : ℝ)) ≤
      2 * y ^ 2 * t ^ 2 * (2 * t ^ 2) * (t ^ 5)⁻¹ := by
    have ha : 2 * y ^ 2 * t ^ 2 * (t ^ 3 + 1) ^ (2 / 3 : ℝ) ≤ 2 * y ^ 2 * t ^ 2 * (2 * t ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    exact mul_le_mul ha h2 (by positivity) (by positivity)
  have heq : 2 * y ^ 2 * t ^ 2 * (2 * t ^ 2) * (t ^ 5)⁻¹ = 4 * y ^ 2 * t⁻¹ := by
    field_simp
    ring
  linarith

private lemma F_ode {y : ℝ} (hy : 0 < y) :
    y * (1 - y ^ 3) * F2 y + (1 - 4 * y ^ 3) * F1 y - 2 * y ^ 2 * F y = 0 := by
  have hintK : IntegrableOn (fun t => 2 * y ^ 2 * K y t) (Ioi 0) :=
    (integrableOn_K hy).const_mul _
  have hintK1 : IntegrableOn (fun t => (1 - 4 * y ^ 3) * K1 y t) (Ioi 0) :=
    (hasDerivAt_F hy).1.const_mul _
  have hintK2 : IntegrableOn (fun t => y * (1 - y ^ 3) * K2 y t) (Ioi 0) :=
    (hasDerivAt_F1 hy).1.const_mul _
  have hint12 : IntegrableOn
      (fun t => y * (1 - y ^ 3) * K2 y t + (1 - 4 * y ^ 3) * K1 y t) (Ioi 0) :=
    hintK2.add hintK1
  have hintComb : IntegrableOn
      (fun t => y * (1 - y ^ 3) * K2 y t + (1 - 4 * y ^ 3) * K1 y t - 2 * y ^ 2 * K y t)
      (Ioi 0) :=
    hint12.sub hintK
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hasDerivAt_antiA hy ht) hintComb (tendsto_antiA_atTop hy)
  have hA0 : antiA y 0 = 0 := by simp [antiA]
  rw [hA0, sub_self] at hftc
  have hlin : (∫ t in Ioi (0 : ℝ),
      (y * (1 - y ^ 3) * K2 y t + (1 - 4 * y ^ 3) * K1 y t - 2 * y ^ 2 * K y t)) =
      y * (1 - y ^ 3) * F2 y + (1 - 4 * y ^ 3) * F1 y - 2 * y ^ 2 * F y := by
    rw [integral_sub hint12 hintK, integral_add hintK2 hintK1,
      integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  linarith

/-! ### 4. Pullback `G(y) = (3 / (1 + 2y)) * F(φ y)` and its ODE -/

private noncomputable def phi (y : ℝ) : ℝ :=
  (9 * y * (1 + y + y ^ 2)) ^ (1 / 3 : ℝ) / (1 + 2 * y)

private noncomputable def phi1 (y : ℝ) : ℝ :=
  phi y * (1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y))

private noncomputable def G (y : ℝ) : ℝ :=
  (3 / (1 + 2 * y)) * F (phi y)

private noncomputable def G1 (y : ℝ) : ℝ :=
  (-6 / (1 + 2 * y) ^ 2) * F (phi y) + (3 / (1 + 2 * y)) * F1 (phi y) * phi1 y

private lemma phi_pos {y : ℝ} (hy : 0 < y) : 0 < phi y := by
  unfold phi
  have h1 : 0 < 9 * y * (1 + y + y ^ 2) := by positivity
  have h2 : 0 < 1 + 2 * y := by linarith
  exact div_pos (Real.rpow_pos_of_pos h1 _) h2

private lemma phi_cube {y : ℝ} (hy : 0 < y) :
    (phi y) ^ 3 = 9 * y * (1 + y + y ^ 2) / (1 + 2 * y) ^ 3 := by
  unfold phi
  rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma phi_one : phi 1 = 1 := by
  unfold phi
  have h27 : (9 * (1 : ℝ) * (1 + 1 + 1 ^ 2)) = (3 : ℝ) ^ 3 := by norm_num
  rw [h27, ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma hasDerivAt_phi {y : ℝ} (hy : 0 < y) :
    HasDerivAt phi (phi1 y) y := by
  have hq : 0 < 9 * y * (1 + y + y ^ 2) := by positivity
  have hd : 0 < 1 + 2 * y := by linarith
  have hinner : HasDerivAt (fun s => 9 * s * (1 + s + s ^ 2)) (9 * (1 + 2 * y + 3 * y ^ 2)) y := by
    have ha := (hasDerivAt_id y).const_mul (9 : ℝ)
    have hb := (hasDerivAt_pow 2 y).const_mul (9 : ℝ)
    have hc := (hasDerivAt_pow 3 y).const_mul (9 : ℝ)
    refine hasDerivAt_congr ((ha.add hb).add hc) (fun s => by simp; ring) ?_
    norm_num
    ring
  have hnum := hinner.rpow_const (p := (1 / 3 : ℝ)) (Or.inl (ne_of_gt hq))
  have hden : HasDerivAt (fun s => 1 + 2 * s) 2 y := by
    simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have hdiv := hnum.div hden (ne_of_gt hd)
  refine hasDerivAt_congr hdiv (fun s => by unfold phi; rfl) ?_
  have hsplit : (9 * y * (1 + y + y ^ 2)) ^ (1 / 3 - 1 : ℝ) =
      (9 * y * (1 + y + y ^ 2)) ^ (1 / 3 : ℝ) / (9 * y * (1 + y + y ^ 2)) := by
    rw [Real.rpow_sub hq, Real.rpow_one]
  rw [hsplit]
  unfold phi1 phi
  have h1 : (1 + y + y ^ 2) ≠ 0 := by positivity
  have h2 : (1 + 2 * y) ≠ 0 := ne_of_gt hd
  have h3 : y ≠ 0 := ne_of_gt hy
  field_simp
  ring

private lemma hasDerivAt_phi1 {y : ℝ} (hy : 0 < y) :
    HasDerivAt phi1
      (phi y * ((1 - y) * (-2 * (1 + 2 * y) * (3 * y * (1 + y + y ^ 2)) -
        (1 - y) * (3 * (1 + 2 * y + 3 * y ^ 2) * (1 + 2 * y) + 6 * y * (1 + y + y ^ 2)) +
        (1 - y) ^ 3)) /
        (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)) ^ 2) y := by
  have hd1 : 0 < 3 * y * (1 + y + y ^ 2) * (1 + 2 * y) := by positivity
  have hnum : HasDerivAt (fun s => phi s * (1 - s) ^ 2)
      (phi1 y * (1 - y) ^ 2 + phi y * (-2 * (1 - y))) y := by
    have h2 : HasDerivAt (fun s => (1 - s) ^ 2) (-2 * (1 - y)) y := by
      have ha : HasDerivAt (fun s => 1 - s) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      exact hasDerivAt_congr (ha.pow 2) (fun _ => rfl) (by norm_num)
    exact hasDerivAt_congr ((hasDerivAt_phi hy).mul h2) (fun _ => rfl) rfl
  have hden : HasDerivAt (fun s => 3 * s * (1 + s + s ^ 2) * (1 + 2 * s))
      (3 * (1 + 2 * y + 3 * y ^ 2) * (1 + 2 * y) + 6 * y * (1 + y + y ^ 2)) y := by
    have ha : HasDerivAt (fun s => 3 * s * (1 + s + s ^ 2)) (3 * (1 + 2 * y + 3 * y ^ 2)) y := by
      have x1 := (hasDerivAt_id y).const_mul (3 : ℝ)
      have x2 := (hasDerivAt_pow 2 y).const_mul (3 : ℝ)
      have x3 := (hasDerivAt_pow 3 y).const_mul (3 : ℝ)
      refine hasDerivAt_congr ((x1.add x2).add x3) (fun s => by simp; ring) ?_
      norm_num
      ring
    have hb : HasDerivAt (fun s => 1 + 2 * s) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_add (1 : ℝ)
    exact hasDerivAt_congr (ha.mul hb) (fun _ => rfl) (by ring)
  have hdiv := hnum.div hden (ne_of_gt hd1)
  refine hasDerivAt_congr hdiv (fun s => by unfold phi1; rfl) ?_
  unfold phi1
  have hne1 : 3 * y * (1 + y + y ^ 2) * (1 + 2 * y) ≠ 0 := ne_of_gt hd1
  field_simp
  ring

private lemma hasDerivAt_G {y : ℝ} (hy : 0 < y) :
    HasDerivAt G (G1 y) y := by
  have hd : 0 < 1 + 2 * y := by linarith
  have hc : HasDerivAt (fun s => 3 / (1 + 2 * s)) (-6 / (1 + 2 * y) ^ 2) y := by
    have h1 : HasDerivAt (fun s => 1 + 2 * s) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_add (1 : ℝ)
    exact hasDerivAt_congr ((hasDerivAt_const y (3 : ℝ)).div h1 (ne_of_gt hd)) (fun _ => rfl) (by ring)
  have hFphi : HasDerivAt (fun s => F (phi s)) (F1 (phi y) * phi1 y) y :=
    (hasDerivAt_F (phi_pos hy)).2.comp y (hasDerivAt_phi hy)
  exact hasDerivAt_congr (hc.mul hFphi) (fun s => by unfold G; rfl) (by unfold G1; ring)

private lemma hasDerivAt_G1_ode {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s => s * (1 - s ^ 3) * G1 s) (2 * y ^ 2 * G y) y := by
  have hd : 0 < 1 + 2 * y := by linarith
  have hphi_pos : 0 < phi y := phi_pos hy
  have hc : HasDerivAt (fun s => 3 / (1 + 2 * s)) (-6 / (1 + 2 * y) ^ 2) y := by
    have h1 : HasDerivAt (fun s => 1 + 2 * s) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_add (1 : ℝ)
    exact hasDerivAt_congr ((hasDerivAt_const y (3 : ℝ)).div h1 (ne_of_gt hd)) (fun _ => rfl) (by ring)
  have hc' : HasDerivAt (fun s => -6 / (1 + 2 * s) ^ 2) (24 / (1 + 2 * y) ^ 3) y := by
    have h1 : HasDerivAt (fun s => (1 + 2 * s) ^ 2) (4 * (1 + 2 * y)) y := by
      have ha : HasDerivAt (fun s => 1 + 2 * s) 2 y := by
        simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_add (1 : ℝ)
      exact hasDerivAt_congr (ha.pow 2) (fun _ => rfl) (by norm_num; ring)
    refine hasDerivAt_congr ((hasDerivAt_const y (-6 : ℝ)).div h1 (by positivity)) (fun _ => rfl) ?_
    have hne : 1 + 2 * y ≠ 0 := ne_of_gt hd
    field_simp
    ring
  have hFphi : HasDerivAt (fun s => F (phi s)) (F1 (phi y) * phi1 y) y :=
    (hasDerivAt_F hphi_pos).2.comp y (hasDerivAt_phi hy)
  have hF1phi : HasDerivAt (fun s => F1 (phi s)) (F2 (phi y) * phi1 y) y :=
    (hasDerivAt_F1 hphi_pos).2.comp y (hasDerivAt_phi hy)
  have hG1 : HasDerivAt G1
      ((24 / (1 + 2 * y) ^ 3) * F (phi y) +
        (-6 / (1 + 2 * y) ^ 2) * (F1 (phi y) * phi1 y) +
        ((-6 / (1 + 2 * y) ^ 2) * F1 (phi y) + (3 / (1 + 2 * y)) * (F2 (phi y) * phi1 y)) *
          phi1 y +
        (3 / (1 + 2 * y)) * F1 (phi y) *
          (phi y * ((1 - y) * (-2 * (1 + 2 * y) * (3 * y * (1 + y + y ^ 2)) -
            (1 - y) * (3 * (1 + 2 * y + 3 * y ^ 2) * (1 + 2 * y) + 6 * y * (1 + y + y ^ 2)) +
            (1 - y) ^ 3)) /
            (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)) ^ 2)) y := by
    have ht1 := hc'.mul hFphi
    have ht2 := (hc.mul hF1phi).mul (hasDerivAt_phi1 hy)
    exact hasDerivAt_congr (ht1.add ht2) (fun s => by unfold G1; rfl) (by simp only [Pi.mul_apply]; ring)
  have hfac : HasDerivAt (fun s => s * (1 - s ^ 3)) (1 - 4 * y ^ 3) y := by
    have ha := hasDerivAt_id y
    have hb := hasDerivAt_pow 4 y
    refine hasDerivAt_congr (ha.sub hb) (fun s => by simp; ring) ?_
    norm_num
  have hprod := hfac.mul hG1
  refine hasDerivAt_congr hprod (fun _ => rfl) ?_
  have hode := F_ode hphi_pos
  have hcube := phi_cube hy
  have hne1 : 1 + 2 * y ≠ 0 := ne_of_gt hd
  have hne2 : 1 + y + y ^ 2 ≠ 0 := by positivity
  have hne3 : y ≠ 0 := ne_of_gt hy
  have hne4 : phi y ≠ 0 := ne_of_gt hphi_pos
  have hmult :
      (3 * (1 - y) ^ 2 / ((1 + 2 * y) ^ 3 * (phi y) ^ 2)) *
        (phi y * (1 - (phi y) ^ 3) * F2 (phi y) +
          (1 - 4 * (phi y) ^ 3) * F1 (phi y) -
          2 * (phi y) ^ 2 * F (phi y)) = 0 := by
    rw [hode, mul_zero]
  have hc0 :
      (1 - 4 * y ^ 3) * (-6 / (1 + 2 * y) ^ 2) +
        y * (1 - y ^ 3) * (24 / (1 + 2 * y) ^ 3) -
        2 * y ^ 2 * (3 / (1 + 2 * y)) =
      (3 * (1 - y) ^ 2 / ((1 + 2 * y) ^ 3 * (phi y) ^ 2)) * (-2 * (phi y) ^ 2) := by
    field_simp
    ring
  have hc1 :
      (1 - 4 * y ^ 3) * (3 / (1 + 2 * y) * phi1 y) +
        y * (1 - y ^ 3) *
          ((-6 / (1 + 2 * y) ^ 2) * phi1 y + (-6 / (1 + 2 * y) ^ 2) * phi1 y +
            3 / (1 + 2 * y) *
              (phi y * ((1 - y) * (-2 * (1 + 2 * y) * (3 * y * (1 + y + y ^ 2)) -
                (1 - y) * (3 * (1 + 2 * y + 3 * y ^ 2) * (1 + 2 * y) + 6 * y * (1 + y + y ^ 2)) +
                (1 - y) ^ 3)) / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)) ^ 2)) =
      (3 * (1 - y) ^ 2 / ((1 + 2 * y) ^ 3 * (phi y) ^ 2)) * (1 - 4 * (phi y) ^ 3) := by
    unfold phi1
    apply mul_right_cancel₀ (pow_ne_zero 2 hne4)
    have hL :
        ((1 - 4 * y ^ 3) * (3 / (1 + 2 * y) * (phi y * (1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)))) +
          y * (1 - y ^ 3) *
            ((-6 / (1 + 2 * y) ^ 2) * (phi y * (1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y))) +
              (-6 / (1 + 2 * y) ^ 2) * (phi y * (1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y))) +
              3 / (1 + 2 * y) *
                (phi y * ((1 - y) * (-2 * (1 + 2 * y) * (3 * y * (1 + y + y ^ 2)) -
                  (1 - y) * (3 * (1 + 2 * y + 3 * y ^ 2) * (1 + 2 * y) + 6 * y * (1 + y + y ^ 2)) +
                  (1 - y) ^ 3)) / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)) ^ 2))) * (phi y) ^ 2 =
        (phi y) ^ 3 *
          ((1 - 4 * y ^ 3) * (3 / (1 + 2 * y) * ((1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)))) +
            y * (1 - y ^ 3) *
              ((-6 / (1 + 2 * y) ^ 2) * ((1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y))) +
                (-6 / (1 + 2 * y) ^ 2) * ((1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y))) +
                3 / (1 + 2 * y) *
                  (((1 - y) * (-2 * (1 + 2 * y) * (3 * y * (1 + y + y ^ 2)) -
                    (1 - y) * (3 * (1 + 2 * y + 3 * y ^ 2) * (1 + 2 * y) + 6 * y * (1 + y + y ^ 2)) +
                    (1 - y) ^ 3)) / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)) ^ 2))) := by
      ring
    have hR :
        (3 * (1 - y) ^ 2 / ((1 + 2 * y) ^ 3 * (phi y) ^ 2)) * (1 - 4 * (phi y) ^ 3) * (phi y) ^ 2 =
        3 * (1 - y) ^ 2 / (1 + 2 * y) ^ 3 * (1 - 4 * (phi y) ^ 3) := by
      field_simp
    rw [hL, hR, hcube]
    field_simp
    ring
  have hc2 :
      y * (1 - y ^ 3) * (3 / (1 + 2 * y) * phi1 y * phi1 y) =
      (3 * (1 - y) ^ 2 / ((1 + 2 * y) ^ 3 * (phi y) ^ 2)) * (phi y * (1 - (phi y) ^ 3)) := by
    unfold phi1
    apply mul_right_cancel₀ hne4
    have hL :
        y * (1 - y ^ 3) *
            (3 / (1 + 2 * y) * (phi y * (1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y))) *
              (phi y * (1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y)))) * phi y =
        (phi y) ^ 3 *
          (y * (1 - y ^ 3) *
            (3 / (1 + 2 * y) * ((1 - y) ^ 2 / (3 * y * (1 + y + y ^ 2) * (1 + 2 * y))) ^ 2)) := by
      ring
    have hR :
        (3 * (1 - y) ^ 2 / ((1 + 2 * y) ^ 3 * (phi y) ^ 2)) * (phi y * (1 - (phi y) ^ 3)) * phi y =
        3 * (1 - y) ^ 2 / (1 + 2 * y) ^ 3 * (1 - (phi y) ^ 3) := by
      field_simp
    rw [hL, hR, hcube]
    field_simp
    ring
  unfold G G1
  linear_combination hmult.symm - F (phi y) * hc0 - F1 (phi y) * hc1 - F2 (phi y) * hc2

/-! ### 5. Uniqueness of `H = F - G` on `(0, ∞)` -/

private noncomputable def H (y : ℝ) : ℝ := F y - G y
private noncomputable def H1 (y : ℝ) : ℝ := F1 y - G1 y

private lemma H_one : H 1 = 0 := by
  unfold H G
  rw [phi_one]
  ring

private lemma hasDerivAt_H {y : ℝ} (hy : 0 < y) : HasDerivAt H (H1 y) y :=
  hasDerivAt_congr ((hasDerivAt_F hy).2.sub (hasDerivAt_G hy)) (fun _ => rfl) rfl

private lemma hasDerivAt_H1_ode {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s => s * (1 - s ^ 3) * H1 s) (2 * y ^ 2 * H y) y := by
  have hF : HasDerivAt (fun s => s * (1 - s ^ 3) * F1 s) (2 * y ^ 2 * F y) y := by
    have hfac : HasDerivAt (fun s => s * (1 - s ^ 3)) (1 - 4 * y ^ 3) y := by
      have ha := hasDerivAt_id y
      have hb := hasDerivAt_pow 4 y
      refine hasDerivAt_congr (ha.sub hb) (fun s => by simp; ring) ?_
      norm_num
    exact hasDerivAt_congr (hfac.mul (hasDerivAt_F1 hy).2) (fun _ => rfl) (by linarith [F_ode hy])
  have hsub := hF.sub (hasDerivAt_G1_ode hy)
  exact hasDerivAt_congr hsub (fun s => by unfold H1; simp; ring) (by unfold H; ring)

/-- Key integral identity: `x * (1 - x^3) * H1 x = ∫ s in 1..x, 2 * s^2 * H s`. -/
private lemma integral_ode_eq {x : ℝ} (hx : 0 < x) :
    x * (1 - x ^ 3) * H1 x = ∫ s in (1 : ℝ)..x, 2 * s ^ 2 * H s := by
  have hderiv : ∀ s ∈ uIcc (1 : ℝ) x,
      HasDerivAt (fun t => t * (1 - t ^ 3) * H1 t) (2 * s ^ 2 * H s) s := by
    intro s hs
    have hs_pos : 0 < s := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact hasDerivAt_H1_ode hs_pos
  have hint : IntervalIntegrable (fun s => 2 * s ^ 2 * H s) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    refine (continuousOn_const.mul (continuousOn_id.pow 2)).mul ?_
    intro s hs
    have hs_pos : 0 < s := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact (hasDerivAt_H hs_pos).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_pow, sub_self, mul_zero, zero_mul, sub_zero] at hftc
  exact hftc.symm

/-- Contraction on `[3/4, 1]`: `H x = 0` for all `x ∈ [3/4, 1]`. -/
private lemma H_eq_zero_Icc_left : ∀ x ∈ Icc (3 / 4 : ℝ) 1, H x = 0 := by
  have hcont : ContinuousOn (fun s => |H s|) (Icc (3 / 4 : ℝ) 1) := by
    intro s hs
    exact (hasDerivAt_H (by linarith [hs.1])).continuousAt.abs.continuousWithinAt
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)) hcont
  let M : ℝ := |H x₀|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hH_le : ∀ s ∈ Icc (3 / 4 : ℝ) 1, |H s| ≤ M := fun s hs => hmax hs
  have hH1_le : ∀ s ∈ Ico (3 / 4 : ℝ) 1, |H1 s| ≤ (8 / 3 : ℝ) * M := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hfac_pos : 0 < s * (1 - s ^ 3) := by
      have hs3 : s ^ 3 < 1 := pow_lt_one₀ (le_of_lt hs_pos) hs.2 (by norm_num)
      nlinarith
    have heq := integral_ode_eq hs_pos
    rw [intervalIntegral.integral_symm] at heq
    have habs : s * (1 - s ^ 3) * |H1 s| = |∫ t in s..1, 2 * t ^ 2 * H t| := by
      have h1 : |s * (1 - s ^ 3) * H1 s| = s * (1 - s ^ 3) * |H1 s| := by
        rw [abs_mul, abs_of_pos hfac_pos]
      rw [← h1, heq, abs_neg]
    have hbound : |∫ t in s..1, 2 * t ^ 2 * H t| ≤ (2 * M) * (1 - s) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M) (a := s) (b := 1)
        (f := fun t => 2 * t ^ 2 * H t) (fun t ht => by
          rw [Set.uIoc_of_le (le_of_lt hs.2)] at ht
          have ht_mem : t ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith [hs.1, ht.1], ht.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t ^ 2)]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht_mem.1, ht_mem.2]
          nlinarith [hH_le t ht_mem])
      rw [Real.norm_eq_abs] at h
      rwa [abs_of_pos (show (0 : ℝ) < 1 - s by linarith [hs.2])] at h
    have hfac_ge : (3 / 4 : ℝ) * (1 - s) ≤ s * (1 - s ^ 3) := by
      have hcube : 1 - s ^ 3 = (1 - s) * (1 + s + s ^ 2) := by ring
      rw [hcube]
      have h1 : (3 / 4 : ℝ) ≤ s * (1 + s + s ^ 2) := by nlinarith [hs.1]
      have h2 : 0 ≤ 1 - s := by linarith [hs.2]
      calc (3 / 4 : ℝ) * (1 - s) ≤ (s * (1 + s + s ^ 2)) * (1 - s) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = s * ((1 - s) * (1 + s + s ^ 2)) := by ring
    have h1 : (3 / 4 : ℝ) * |H1 s| * (1 - s) ≤ (2 * M) * (1 - s) := by
      have : (3 / 4 : ℝ) * (1 - s) * |H1 s| ≤ (2 * M) * (1 - s) := by
        nlinarith [abs_nonneg (H1 s)]
      linarith
    have h2 : (3 / 4 : ℝ) * |H1 s| ≤ 2 * M :=
      le_of_mul_le_mul_right h1 (by linarith [hs.2])
    linarith
  have hM_le : M ≤ (2 / 3 : ℝ) * M := by
    by_cases hx1 : x₀ = 1
    · rw [show M = |H x₀| from rfl, hx1, H_one, abs_zero]
      linarith
    have hx_lt : x₀ < 1 := lt_of_le_of_ne hx₀.2 hx1
    have hderiv : ∀ s ∈ Icc x₀ 1, HasDerivAt H (H1 s) s :=
      fun s hs => hasDerivAt_H (by linarith [hx₀.1, hs.1])
    have hmvt := exists_hasDerivAt_eq_slope H H1 hx_lt
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hderiv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hc_mem : c ∈ Ico (3 / 4 : ℝ) 1 := ⟨by linarith [hx₀.1, hc.1], hc.2⟩
    have hdiff : H 1 - H x₀ = H1 c * (1 - x₀) := by
      have hne : 1 - x₀ ≠ 0 := by linarith
      exact ((eq_div_iff hne).mp hslope).symm
    rw [H_one, zero_sub] at hdiff
    have hM_eq : M = |H1 c| * (1 - x₀) := by
      change |H x₀| = _
      rw [← abs_neg, hdiff, abs_mul, abs_of_pos (show (0 : ℝ) < 1 - x₀ by linarith)]
    have h1x : 1 - x₀ ≤ 1 / 4 := by linarith [hx₀.1]
    have hc_le := hH1_le c hc_mem
    nlinarith
  have hM0 : M = 0 := by linarith
  intro x hx
  have hle : |H x| ≤ 0 := hM0 ▸ hH_le x hx
  exact abs_nonpos_iff.mp hle

/-- Contraction on `[1, 5/4]`: `H x = 0` for all `x ∈ [1, 5/4]`. -/
private lemma H_eq_zero_Icc_right : ∀ x ∈ Icc (1 : ℝ) (5 / 4), H x = 0 := by
  have hcont : ContinuousOn (fun s => |H s|) (Icc (1 : ℝ) (5 / 4)) := by
    intro s hs
    exact (hasDerivAt_H (by linarith [hs.1])).continuousAt.abs.continuousWithinAt
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 5 / 4)) hcont
  let M : ℝ := |H x₀|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hH_le : ∀ s ∈ Icc (1 : ℝ) (5 / 4), |H s| ≤ M := fun s hs => hmax hs
  have hH1_le : ∀ s ∈ Ioc (1 : ℝ) (5 / 4), |H1 s| ≤ (25 / 24 : ℝ) * M := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hfac_pos : 0 < s * (s ^ 3 - 1) := by
      have hs3 : 1 < s ^ 3 := one_lt_pow₀ hs.1 (by norm_num)
      nlinarith
    have heq := integral_ode_eq hs_pos
    have habs : s * (s ^ 3 - 1) * |H1 s| = |∫ t in (1 : ℝ)..s, 2 * t ^ 2 * H t| := by
      have h1 : |s * (1 - s ^ 3) * H1 s| = s * (s ^ 3 - 1) * |H1 s| := by
        rw [show s * (1 - s ^ 3) * H1 s = -(s * (s ^ 3 - 1) * H1 s) by ring,
          abs_neg, abs_mul, abs_of_pos hfac_pos]
      rw [← h1, heq]
    have hbound : |∫ t in (1 : ℝ)..s, 2 * t ^ 2 * H t| ≤ ((25 / 8 : ℝ) * M) * (s - 1) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (25 / 8 : ℝ) * M)
        (a := 1) (b := s) (f := fun t => 2 * t ^ 2 * H t) (fun t ht => by
          rw [Set.uIoc_of_le (le_of_lt hs.1)] at ht
          have ht_mem : t ∈ Icc (1 : ℝ) (5 / 4) := ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t ^ 2)]
          have ht2 : 2 * t ^ 2 ≤ 25 / 8 := by nlinarith [ht_mem.1, ht_mem.2]
          nlinarith [hH_le t ht_mem])
      rw [Real.norm_eq_abs] at h
      rwa [abs_of_pos (show (0 : ℝ) < s - 1 by linarith [hs.1])] at h
    have hfac_ge : 3 * (s - 1) ≤ s * (s ^ 3 - 1) := by
      have hcube : s ^ 3 - 1 = (s - 1) * (s ^ 2 + s + 1) := by ring
      rw [hcube]
      have h1 : 3 ≤ s * (s ^ 2 + s + 1) := by nlinarith [hs.1]
      have h2 : 0 ≤ s - 1 := by linarith [hs.1]
      calc 3 * (s - 1) ≤ (s * (s ^ 2 + s + 1)) * (s - 1) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = s * ((s - 1) * (s ^ 2 + s + 1)) := by ring
    have h1 : 3 * |H1 s| * (s - 1) ≤ ((25 / 8 : ℝ) * M) * (s - 1) := by
      have : 3 * (s - 1) * |H1 s| ≤ ((25 / 8 : ℝ) * M) * (s - 1) := by
        nlinarith [abs_nonneg (H1 s)]
      linarith
    have h2 : 3 * |H1 s| ≤ (25 / 8 : ℝ) * M :=
      le_of_mul_le_mul_right h1 (by linarith [hs.1])
    linarith
  have hM_le : M ≤ (25 / 96 : ℝ) * M := by
    by_cases hx1 : x₀ = 1
    · rw [show M = |H x₀| from rfl, hx1, H_one, abs_zero]
      linarith
    have hx_gt : 1 < x₀ := lt_of_le_of_ne hx₀.1 (Ne.symm hx1)
    have hderiv : ∀ s ∈ Icc 1 x₀, HasDerivAt H (H1 s) s :=
      fun s hs => hasDerivAt_H (by linarith [hs.1])
    have hmvt := exists_hasDerivAt_eq_slope H H1 hx_gt
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hderiv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hc_mem : c ∈ Ioc (1 : ℝ) (5 / 4) := ⟨hc.1, le_trans (le_of_lt hc.2) hx₀.2⟩
    have hdiff : H x₀ - H 1 = H1 c * (x₀ - 1) := by
      have hne : x₀ - 1 ≠ 0 := by linarith
      exact ((eq_div_iff hne).mp hslope).symm
    rw [H_one, sub_zero] at hdiff
    have hM_eq : M = |H1 c| * (x₀ - 1) := by
      change |H x₀| = _
      rw [hdiff, abs_mul, abs_of_pos (show (0 : ℝ) < x₀ - 1 by linarith)]
    have h1x : x₀ - 1 ≤ 1 / 4 := by linarith [hx₀.2]
    have hc_le := hH1_le c hc_mem
    nlinarith
  have hM0 : M = 0 := by linarith
  intro x hx
  have hle : |H x| ≤ 0 := hM0 ▸ hH_le x hx
  exact abs_nonpos_iff.mp hle

private lemma H1_eq_zero_at_three_quarters : H1 (3 / 4 : ℝ) = 0 := by
  have heq := integral_ode_eq (by norm_num : (0 : ℝ) < 3 / 4)
  have hzero : (∫ s in (1 : ℝ)..(3 / 4), 2 * s ^ 2 * H s) = 0 := by
    rw [intervalIntegral.integral_symm]
    have : Set.EqOn (fun s => 2 * s ^ 2 * H s) (fun _ => 0) (uIcc (3 / 4 : ℝ) 1) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)] at hs
      simp [H_eq_zero_Icc_left s hs]
    rw [intervalIntegral.integral_congr this]
    simp
  rw [hzero] at heq
  have hne : (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ) ^ 3) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp heq).resolve_left hne

private lemma H1_eq_zero_at_five_quarters : H1 (5 / 4 : ℝ) = 0 := by
  have heq := integral_ode_eq (by norm_num : (0 : ℝ) < 5 / 4)
  have hzero : (∫ s in (1 : ℝ)..(5 / 4), 2 * s ^ 2 * H s) = 0 := by
    have : Set.EqOn (fun s => 2 * s ^ 2 * H s) (fun _ => 0) (uIcc (1 : ℝ) (5 / 4)) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5 / 4)] at hs
      simp [H_eq_zero_Icc_right s hs]
    rw [intervalIntegral.integral_congr this]
    simp
  rw [hzero] at heq
  have hne : (5 / 4 : ℝ) * (1 - (5 / 4 : ℝ) ^ 3) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp heq).resolve_left hne

private lemma hasDerivAt_H1_away_one {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt H1 ((2 * y ^ 2 * H y - (1 - 4 * y ^ 3) * H1 y) / (y * (1 - y ^ 3))) y := by
  have hne : y * (1 - y ^ 3) ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with rfl | h1
    · linarith
    · have : y ^ 3 = 1 := by linarith
      have : (y - 1) * (y ^ 2 + y + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h2 | h2
      · exact hy1 (by linarith)
      · nlinarith
  have hfac : HasDerivAt (fun s => s * (1 - s ^ 3)) (1 - 4 * y ^ 3) y := by
    have ha := hasDerivAt_id y
    have hb := hasDerivAt_pow 4 y
    refine hasDerivAt_congr (ha.sub hb) (fun s => by simp; ring) ?_
    norm_num
  have hdiv := (hasDerivAt_H1_ode hy).div hfac hne
  have hrew : ∀ᶠ s in 𝓝 y, H1 s = (s * (1 - s ^ 3) * H1 s) / (s * (1 - s ^ 3)) := by
    have hcont : ContinuousAt (fun s => s * (1 - s ^ 3)) y := hfac.continuousAt
    filter_upwards [hcont.eventually_ne hne] with s hs
    exact (mul_div_cancel_left₀ (H1 s) hs).symm
  have hres := hdiv.congr_of_eventuallyEq hrew
  refine hres.congr_deriv ?_
  field_simp

/-- Grönwall energy uniqueness on `(0, 3/4]`. -/
private lemma H_eq_zero_left {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 3 / 4) : H a = 0 := by
  let c : ℝ := a * (1 - (3 / 4 : ℝ) ^ 3)
  have hc : 0 < c := by dsimp only [c]; positivity
  let K0 : ℝ := 1 + 3 * ((2 + 4) / c)
  let E : ℝ → ℝ := fun s => (H s ^ 2 + H1 s ^ 2) * Real.exp (K0 * s)
  have hE_hasDeriv : ∀ s ∈ Icc a (3 / 4),
      HasDerivAt E
        ((2 * H s * H1 s +
            2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3)))) *
          Real.exp (K0 * s) +
        (H s ^ 2 + H1 s ^ 2) * (Real.exp (K0 * s) * K0)) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_ne1 : s ≠ 1 := by linarith [hs.2]
    have hH := hasDerivAt_H hs_pos
    have hH1 := hasDerivAt_H1_away_one hs_pos hs_ne1
    have hsq : HasDerivAt (fun t => H t ^ 2 + H1 t ^ 2)
        (2 * H s * H1 s +
          2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3)))) s :=
      hasDerivAt_congr ((hH.pow 2).add (hH1.pow 2)) (fun _ => rfl) (by norm_num)
    have hexp : HasDerivAt (fun t => Real.exp (K0 * t)) (Real.exp (K0 * s) * K0) s :=
      hasDerivAt_congr (((hasDerivAt_id s).const_mul K0).exp) (fun _ => by simp) (by simp)
    exact hasDerivAt_congr (hsq.mul hexp) (fun _ => rfl) rfl
  have hE_deriv : ∀ s ∈ Icc a (3 / 4), 0 ≤ deriv E s := by
    intro s hs
    rw [(hE_hasDeriv s hs).deriv]
    have hden_ge : c ≤ s * (1 - s ^ 3) := by
      have h1 : 1 - (3 / 4 : ℝ) ^ 3 ≤ 1 - s ^ 3 := by
        have : s ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hs.1]) hs.2 3
        linarith
      have h2 : 0 ≤ 1 - (3 / 4 : ℝ) ^ 3 := by norm_num
      dsimp only [c]
      nlinarith [hs.1]
    have hden_pos : 0 < s * (1 - s ^ 3) := lt_of_lt_of_le hc hden_ge
    have hH2_le : |(2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))| ≤
        ((2 + 4) / c) * (|H s| + |H1 s|) := by
      rw [abs_div, abs_of_pos hden_pos]
      have hnum : |2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s| ≤ 2 * |H s| + 4 * |H1 s| := by
        have htri := abs_sub (2 * s ^ 2 * H s) ((1 - 4 * s ^ 3) * H1 s)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg s)] at htri
        have hs2 : 2 * s ^ 2 ≤ 2 := by nlinarith [hs.1, hs.2]
        have hs3 : |1 - 4 * s ^ 3| ≤ 4 := by
          have hs3_ub : s ^ 3 ≤ 1 := pow_le_one₀ (by linarith [hs.1]) (by linarith [hs.2])
          have hs3_lb : 0 ≤ s ^ 3 := pow_nonneg (by linarith [hs.1]) 3
          rw [abs_le]
          constructor <;> linarith
        nlinarith [abs_nonneg (H s), abs_nonneg (H1 s)]
      have h1 : |2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s| ≤ (2 + 4) * (|H s| + |H1 s|) := by
        nlinarith [abs_nonneg (H s), abs_nonneg (H1 s)]
      have h2 : |2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s| / (s * (1 - s ^ 3)) ≤
          ((2 + 4) * (|H s| + |H1 s|)) / c :=
        div_le_div₀ (by positivity) h1 hc hden_ge
      linarith [show ((2 + 4) * (|H s| + |H1 s|)) / c = ((2 + 4) / c) * (|H s| + |H1 s|) by ring]
    have hinner_ge : 0 ≤ 2 * H s * H1 s +
        2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))) +
        K0 * (H s ^ 2 + H1 s ^ 2) := by
      have h1 : -(2 * |H s| * |H1 s|) ≤ 2 * H s * H1 s := by
        have := neg_abs_le (2 * H s * H1 s)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      have h2 : -(2 * |H1 s| * (((2 + 4) / c) * (|H s| + |H1 s|))) ≤
          2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))) := by
        have ha := neg_abs_le (2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        nlinarith [abs_nonneg (H1 s)]
      have h3 : 2 * |H s| * |H1 s| ≤ H s ^ 2 + H1 s ^ 2 := by
        have : 0 ≤ (|H s| - |H1 s|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (H s), sq_abs (H1 s)]
      have h4 : 2 * |H1 s| * (|H s| + |H1 s|) ≤ 3 * (H s ^ 2 + H1 s ^ 2) := by
        have : 0 ≤ (|H s| - |H1 s|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (H s), sq_abs (H1 s)]
      have hK_nn : 0 ≤ (2 + 4) / c := by positivity
      dsimp only [K0]
      nlinarith
    have hexp_pos : 0 < Real.exp (K0 * s) := Real.exp_pos _
    nlinarith
  have hmono : MonotoneOn E (Icc a (3 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a (3 / 4))
      (fun s hs => (hE_hasDeriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hE_hasDeriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => hE_deriv s (interior_subset hs))
  have hle : E a ≤ E (3 / 4) := hmono ⟨le_rfl, ha1⟩ ⟨ha1, le_rfl⟩ ha1
  have hE34 : E (3 / 4) = 0 := by
    dsimp only [E]
    rw [H_eq_zero_Icc_left (3 / 4) ⟨le_rfl, by norm_num⟩, H1_eq_zero_at_three_quarters]
    ring
  rw [hE34] at hle
  have hnn : 0 ≤ (H a ^ 2 + H1 a ^ 2) := by positivity
  have hexp_pos : 0 < Real.exp (K0 * a) := Real.exp_pos _
  have hzero : H a ^ 2 + H1 a ^ 2 = 0 := by nlinarith
  nlinarith [sq_nonneg (H a), sq_nonneg (H1 a)]

/-- Grönwall energy uniqueness on `[5/4, ∞)`. -/
private lemma H_eq_zero_right {b : ℝ} (hb1 : 5 / 4 ≤ b) : H b = 0 := by
  let c : ℝ := (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ 3 - 1)
  have hc : 0 < c := by dsimp only [c]; norm_num
  let B : ℝ := max (2 * b ^ 2) (4 * b ^ 3)
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  let K0 : ℝ := 1 + 3 * (B / c)
  let E : ℝ → ℝ := fun s => (H s ^ 2 + H1 s ^ 2) * Real.exp (-(K0 * s))
  have hE_hasDeriv : ∀ s ∈ Icc (5 / 4) b,
      HasDerivAt E
        ((2 * H s * H1 s +
            2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3)))) *
          Real.exp (-(K0 * s)) +
        (H s ^ 2 + H1 s ^ 2) * (Real.exp (-(K0 * s)) * (-K0))) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_ne1 : s ≠ 1 := by linarith [hs.1]
    have hH := hasDerivAt_H hs_pos
    have hH1 := hasDerivAt_H1_away_one hs_pos hs_ne1
    have hsq : HasDerivAt (fun t => H t ^ 2 + H1 t ^ 2)
        (2 * H s * H1 s +
          2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3)))) s :=
      hasDerivAt_congr ((hH.pow 2).add (hH1.pow 2)) (fun _ => rfl) (by norm_num)
    have hexp : HasDerivAt (fun t => Real.exp (-(K0 * t))) (Real.exp (-(K0 * s)) * (-K0)) s :=
      hasDerivAt_congr ((((hasDerivAt_id s).const_mul K0).neg).exp)
        (fun _ => by simp) (by simp)
    exact hasDerivAt_congr (hsq.mul hexp) (fun _ => rfl) rfl
  have hE_deriv : ∀ s ∈ Icc (5 / 4) b, deriv E s ≤ 0 := by
    intro s hs
    rw [(hE_hasDeriv s hs).deriv]
    have hden_ge : c ≤ s * (s ^ 3 - 1) := by
      have h1 : (5 / 4 : ℝ) ^ 3 - 1 ≤ s ^ 3 - 1 := by
        have : (5 / 4 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs.1 3
        linarith
      have h2 : 0 ≤ (5 / 4 : ℝ) ^ 3 - 1 := by norm_num
      dsimp only [c]
      nlinarith [hs.1]
    have hden_pos : 0 < s * (s ^ 3 - 1) := lt_of_lt_of_le hc hden_ge
    have hH2_le : |(2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))| ≤
        (B / c) * (|H s| + |H1 s|) := by
      have habs_den : |s * (1 - s ^ 3)| = s * (s ^ 3 - 1) := by
        rw [show s * (1 - s ^ 3) = -(s * (s ^ 3 - 1)) by ring, abs_neg, abs_of_pos hden_pos]
      rw [abs_div, habs_den]
      have hnum : |2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s| ≤ B * (|H s| + |H1 s|) := by
        have htri := abs_sub (2 * s ^ 2 * H s) ((1 - 4 * s ^ 3) * H1 s)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg s)] at htri
        have hs2 : 2 * s ^ 2 ≤ B := by
          have : 2 * s ^ 2 ≤ 2 * b ^ 2 := by nlinarith [hs.1, hs.2]
          exact le_trans this (le_max_left _ _)
        have hs3 : |1 - 4 * s ^ 3| ≤ B := by
          have hs3_ge : 1 ≤ s ^ 3 := one_le_pow₀ (by linarith [hs.1])
          rw [abs_of_nonpos (by linarith)]
          have hs3_le : s ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by linarith [hs.1]) hs.2 3
          have : -(1 - 4 * s ^ 3) ≤ 4 * b ^ 3 := by linarith
          exact le_trans this (le_max_right _ _)
        nlinarith [abs_nonneg (H s), abs_nonneg (H1 s)]
      have h2 : |2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s| / (s * (s ^ 3 - 1)) ≤
          (B * (|H s| + |H1 s|)) / c :=
        div_le_div₀ (by positivity) hnum hc hden_ge
      linarith [show (B * (|H s| + |H1 s|)) / c = (B / c) * (|H s| + |H1 s|) by ring]
    have hinner_le : 2 * H s * H1 s +
        2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))) -
        K0 * (H s ^ 2 + H1 s ^ 2) ≤ 0 := by
      have h1 : 2 * H s * H1 s ≤ 2 * |H s| * |H1 s| := by
        have := le_abs_self (2 * H s * H1 s)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      have h2 : 2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))) ≤
          2 * |H1 s| * ((B / c) * (|H s| + |H1 s|)) := by
        have ha := le_abs_self (2 * H1 s * ((2 * s ^ 2 * H s - (1 - 4 * s ^ 3) * H1 s) / (s * (1 - s ^ 3))))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
        nlinarith [abs_nonneg (H1 s)]
      have h3 : 2 * |H s| * |H1 s| ≤ H s ^ 2 + H1 s ^ 2 := by
        have : 0 ≤ (|H s| - |H1 s|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (H s), sq_abs (H1 s)]
      have h4 : 2 * |H1 s| * (|H s| + |H1 s|) ≤ 3 * (H s ^ 2 + H1 s ^ 2) := by
        have : 0 ≤ (|H s| - |H1 s|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (H s), sq_abs (H1 s)]
      have hBc : 0 ≤ B / c := div_nonneg hB_nn (le_of_lt hc)
      dsimp only [K0]
      nlinarith
    have hexp_pos : 0 < Real.exp (-(K0 * s)) := Real.exp_pos _
    nlinarith
  have hanti : AntitoneOn E (Icc (5 / 4) b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (5 / 4) b)
      (fun s hs => (hE_hasDeriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hE_hasDeriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => hE_deriv s (interior_subset hs))
  have hle : E b ≤ E (5 / 4) := hanti ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩ hb1
  have hE54 : E (5 / 4) = 0 := by
    dsimp only [E]
    rw [H_eq_zero_Icc_right (5 / 4) ⟨by norm_num, le_rfl⟩, H1_eq_zero_at_five_quarters]
    ring
  rw [hE54] at hle
  have hnn : 0 ≤ (H b ^ 2 + H1 b ^ 2) := by positivity
  have hexp_pos : 0 < Real.exp (-(K0 * b)) := Real.exp_pos _
  have hzero : H b ^ 2 + H1 b ^ 2 = 0 := by nlinarith
  nlinarith [sq_nonneg (H b), sq_nonneg (H1 b)]

private lemma F_eq_G {y : ℝ} (hy : 0 < y) : F y = G y := by
  have hH0 : H y = 0 := by
    by_cases h1 : y ≤ 3 / 4
    · exact H_eq_zero_left hy h1
    · by_cases h2 : y ≤ 1
      · exact H_eq_zero_Icc_left y ⟨by linarith, h2⟩
      · by_cases h3 : y ≤ 5 / 4
        · exact H_eq_zero_Icc_right y ⟨by linarith, h3⟩
        · exact H_eq_zero_right (by linarith)
  unfold H at hH0
  linarith

private lemma step_integral_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), integrand (a, b) t) =
      ∫ t in Ioi (0 : ℝ), integrand (cubicStep (a, b)) t := by
  have hpos := cubicStep_pos ha hb
  rw [integral_integrand_scale ha hb, integral_integrand_scale hpos.1 hpos.2]
  have hy : 0 < b / a := div_pos hb ha
  rw [F_eq_G hy]
  unfold G cubicStep
  have hratio : (((a ^ 2 + a * b + b ^ 2) * b / 3) ^ (1 / 3 : ℝ)) / ((a + 2 * b) / 3) =
      phi (b / a) := by
    unfold phi
    have h1 : ((a ^ 2 + a * b + b ^ 2) * b / 3) ^ (1 / 3 : ℝ) / ((a + 2 * b) / 3) =
        ((9 * ((a ^ 2 + a * b + b ^ 2) * b)) ^ (1 / 3 : ℝ)) / (a + 2 * b) := by
      have h27 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hnum : (3 : ℝ) * ((a ^ 2 + a * b + b ^ 2) * b / 3) ^ (1 / 3 : ℝ) =
          (9 * ((a ^ 2 + a * b + b ^ 2) * b)) ^ (1 / 3 : ℝ) := by
        calc (3 : ℝ) * ((a ^ 2 + a * b + b ^ 2) * b / 3) ^ (1 / 3 : ℝ)
            = (27 : ℝ) ^ (1 / 3 : ℝ) * ((a ^ 2 + a * b + b ^ 2) * b / 3) ^ (1 / 3 : ℝ) := by
              rw [h27]
          _ = (27 * ((a ^ 2 + a * b + b ^ 2) * b / 3)) ^ (1 / 3 : ℝ) :=
              (Real.mul_rpow (by norm_num) (by positivity)).symm
          _ = (9 * ((a ^ 2 + a * b + b ^ 2) * b)) ^ (1 / 3 : ℝ) := by congr 1; ring
      rw [div_div_eq_mul_div, mul_comm, hnum]
    rw [h1]
    have ha3 : (9 * ((a ^ 2 + a * b + b ^ 2) * b)) =
        a ^ 3 * (9 * (b / a) * (1 + b / a + (b / a) ^ 2)) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      field_simp
    rw [ha3, Real.mul_rpow (by positivity) (by positivity)]
    have ha_c : (a ^ 3) ^ (1 / 3 : ℝ) = a := by
      rw [← Real.rpow_natCast a 3, ← Real.rpow_mul (le_of_lt ha)]
      norm_num
    rw [ha_c]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hden_ne : a + 2 * b ≠ 0 := by linarith
    have hden2_ne : 1 + 2 * (b / a) ≠ 0 := by positivity
    field_simp
  rw [hratio]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hden_ne : a + 2 * b ≠ 0 := by linarith
  have hden2_ne : 1 + 2 * (b / a) ≠ 0 := by positivity
  field_simp

private theorem solution_aux : type_of% @OMA.S_mo_202008.main := by
  intro a b ha hb n
  have hs := cubicStep_iter_pos ha hb n
  have hs' := cubicStep_iter_pos ha hb (n + 1)
  refine ⟨integrableOn_integrand hs.1 hs.2, integrableOn_integrand hs'.1 hs'.2, ?_⟩
  have hstep : (cubicStep^[n + 1]) (a, b) = cubicStep ((cubicStep^[n]) (a, b)) :=
    Function.iterate_succ_apply' cubicStep n (a, b)
  rw [hstep]
  exact step_integral_eq hs.1 hs.2

end OMA.S_mo_202008_Proof

theorem A1Anc.rootMain : type_of% @OMA.S_mo_202008.main :=
  OMA.S_mo_202008_Proof.solution_aux

theorem OMA.solution : OMA.R_mo_202008_R1.H3 := by
  intro a b ha hb n
  exact (A1Anc.rootMain a b ha hb n).2.2
