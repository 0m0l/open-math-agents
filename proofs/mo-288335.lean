import OMAStatements.S_mo_288335

open OMA.S_mo_288335

noncomputable def fW (t y p : ℝ) : ℝ :=
  if 0 < t then max 0 (y ^ 5 * (3 * p * t - y) / t ^ 3) else 0

lemma fW_nonneg (t y p : ℝ) : 0 ≤ fW t y p := by
  unfold fW
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma fW_bound (t y p : ℝ) (ht : 0 < t) : fW t y p ≤ 1458 * p ^ 6 * t ^ 3 := by
  unfold fW
  rw [if_pos ht]
  have ht3 : 0 < t ^ 3 := by positivity
  have hp : 0 ≤ 1458 * p ^ 6 * t ^ 3 := by positivity
  refine max_le hp ?_
  by_cases hy : |y| ≤ 3 * |p| * t
  · rw [div_le_iff₀ ht3]
    have h1 : |y ^ 5 * (3 * p * t - y)| ≤ (3 * |p| * t) ^ 5 * (6 * |p| * t) := by
      rw [abs_mul, abs_pow]
      have h2 : |3 * p * t - y| ≤ 6 * |p| * t := by
        calc |3 * p * t - y| ≤ |3 * p * t| + |y| := abs_sub _ _
          _ ≤ 3 * |p| * t + 3 * |p| * t := by
            have : |3 * p * t| = 3 * |p| * t := by
              rw [abs_mul, abs_mul, abs_of_pos ht]; norm_num
            rw [this]; linarith
          _ = 6 * |p| * t := by ring
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 5) h2 (abs_nonneg _) (by positivity)
    calc y ^ 5 * (3 * p * t - y) ≤ |y ^ 5 * (3 * p * t - y)| := le_abs_self _
      _ ≤ (3 * |p| * t) ^ 5 * (6 * |p| * t) := h1
      _ = 1458 * |p| ^ 6 * t ^ 6 := by ring
      _ = 1458 * p ^ 6 * t ^ 3 * t ^ 3 := by
        have : |p| ^ 6 = p ^ 6 := by
          rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
        rw [this]; ring
  · push Not at hy
    have : y ^ 5 * (3 * p * t - y) ≤ 0 := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy
        have h3 : 3 * p * t ≤ 3 * |p| * t := by
          have := le_abs_self p; nlinarith
        have : 3 * p * t - y ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      · rw [abs_of_neg hy0] at hy
        have h3 : -(3 * |p| * t) ≤ 3 * p * t := by
          have := neg_abs_le p; nlinarith
        have h4 : 0 ≤ 3 * p * t - y := by linarith
        have h5 : y ^ 5 < 0 := Odd.pow_neg (by decide) hy0
        exact mul_nonpos_of_nonpos_of_nonneg h5.le h4
    have h0 : y ^ 5 * (3 * p * t - y) / t ^ 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg this ht3.le
    exact h0.trans hp

lemma fW_cont : Continuous (fun x : ℝ × ℝ × ℝ => fW x.1 x.2.1 x.2.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x.1 0 with h | h | h
  · have : (fun x : ℝ × ℝ × ℝ => fW x.1 x.2.1 x.2.2) =ᶠ[nhds x] fun _ => 0 := by
      have : ∀ᶠ z : ℝ × ℝ × ℝ in nhds x, z.1 < 0 :=
        (continuous_fst.continuousAt.eventually (gt_mem_nhds h))
      filter_upwards [this] with z hz
      simp [fW, not_lt.mpr hz.le]
    exact continuousAt_const.congr this.symm
  · have hx : fW x.1 x.2.1 x.2.2 = 0 := by simp [fW, h]
    rw [ContinuousAt, hx]
    have hb : Filter.Tendsto (fun z : ℝ × ℝ × ℝ => 1458 * z.2.2 ^ 6 * |z.1| ^ 3) (nhds x) (nhds 0) := by
      have hc : Continuous (fun z : ℝ × ℝ × ℝ => 1458 * z.2.2 ^ 6 * |z.1| ^ 3) := by fun_prop
      have := hc.continuousAt (x := x)
      rwa [ContinuousAt, h, abs_zero, zero_pow (by norm_num), mul_zero] at this
    refine squeeze_zero (fun z => fW_nonneg _ _ _) (fun z => ?_) hb
    by_cases hz : 0 < z.1
    · rw [abs_of_pos hz]; exact fW_bound _ _ _ hz
    · simp [fW, hz]; positivity
  · have hpos : ∀ᶠ z : ℝ × ℝ × ℝ in nhds x, 0 < z.1 :=
      (continuous_fst.continuousAt.eventually (lt_mem_nhds h))
    have heq : (fun z : ℝ × ℝ × ℝ => fW z.1 z.2.1 z.2.2) =ᶠ[nhds x]
        fun z => max 0 (z.2.1 ^ 5 * (3 * z.2.2 * z.1 - z.2.1) / z.1 ^ 3) := by
      filter_upwards [hpos] with z hz
      simp [fW, hz]
    refine ContinuousAt.congr ?_ heq.symm
    refine continuousAt_const.max ?_
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : x.1 ≠ 0 := h.ne'
    positivity

lemma costL : cost fW (fun t => t) = ENNReal.ofReal (1 / 2) := by
  unfold cost
  have h1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (fW t t (deriv (fun t : ℝ => t) t)) = ENNReal.ofReal (2 * t ^ 3) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [deriv_id'']
    unfold fW
    rw [if_pos ht0]
    congr 1
    have : t ^ 5 * (3 * 1 * t - t) / t ^ 3 = 2 * t ^ 3 := by
      field_simp
      ring
    rw [this]
    exact max_eq_right (by positivity)
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc h1]
  have hi : MeasureTheory.IntegrableOn (fun t : ℝ => 2 * t ^ 3) (Set.Ioc (0 : ℝ) 1) := by
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] fun t : ℝ => 2 * t ^ 3 :=
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => by
      have : 0 < t := ht.1
      simp only [Pi.zero_apply]; positivity)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi hnn]
  congr 1
  rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num

noncomputable def gW (s : ℝ) : ℝ := 1 / 3 * s ^ (-(2 / 3) : ℝ)

noncomputable def yW (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, gW s

lemma gW_int (a b : ℝ) : IntervalIntegrable gW MeasureTheory.volume a b := by
  unfold gW
  exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _

lemma yW_eq (t : ℝ) : yW t = t ^ (1 / 3 : ℝ) := by
  unfold yW gW
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  field_simp

lemma yW_ac : AbsolutelyContinuousOnInterval yW 0 1 :=
  (gW_int 0 1).absolutelyContinuousOnInterval_intervalIntegral (by simp)

lemma yW_deriv (t : ℝ) (ht : 0 < t) : deriv yW t = gW t := by
  have hc : ContinuousAt gW t := by
    unfold gW
    exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne'))
  have hm : StronglyMeasurableAtFilter gW (nhds t) := by
    refine ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi ?_ t ht
    intro x hx
    unfold gW
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
      (Or.inl (ne_of_gt hx)))).continuousWithinAt
  exact (intervalIntegral.integral_hasDerivAt_right (gW_int 0 t) hm hc).deriv

lemma costW : cost fW yW = 0 := by
  unfold cost
  have h1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (fW t (yW t) (deriv yW t)) = 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [yW_deriv t ht0, yW_eq t]
    have h2 : 3 * gW t * t - t ^ (1 / 3 : ℝ) = 0 := by
      unfold gW
      have : t ^ (-(2 / 3) : ℝ) * t = t ^ (1 / 3 : ℝ) := by
        have h1 : t ^ (-(2 / 3) : ℝ) * t ^ (1 : ℝ) = t ^ (-(2 / 3) + 1 : ℝ) :=
          (Real.rpow_add ht0 _ _).symm
        rw [Real.rpow_one] at h1
        rw [h1]; norm_num
      calc 3 * (1 / 3 * t ^ (-(2 / 3) : ℝ)) * t - t ^ (1 / 3 : ℝ)
          = t ^ (-(2 / 3) : ℝ) * t - t ^ (1 / 3 : ℝ) := by ring
        _ = 0 := by rw [this]; ring
    have h3 : fW t (t ^ (1 / 3 : ℝ)) (gW t) = 0 := by
      unfold fW
      rw [if_pos ht0]
      have : 3 * gW t * t - t ^ (1 / 3 : ℝ) = 0 := h2
      rw [this]
      simp
    rw [h3]; simp
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc h1]
  simp

lemma phi_ac (y : ℝ → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hyac : AbsolutelyContinuousOnInterval y ε 1) :
    AbsolutelyContinuousOnInterval (fun t => y t ^ 6 / (2 * t ^ 2)) ε 1 := by
  have hpow : ∀ n : ℕ, AbsolutelyContinuousOnInterval (fun t => y t ^ (n + 1)) ε 1 := by
    intro n
    induction n with
    | zero => simpa using hyac
    | succ n ih =>
      have := ih.mul hyac
      convert this using 1
      ext t
      simp [pow_succ]
  have hinv : AbsolutelyContinuousOnInterval (fun t : ℝ => 1 / (2 * t ^ 2)) ε 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiffOn.div contDiffOn_const (contDiffOn_const.mul (contDiffOn_id.pow 2))
    intro t ht
    rw [Set.uIcc_of_le hε1.le] at ht
    have : 0 < t := lt_of_lt_of_le hε0 ht.1
    positivity
  have := (hpow 5).mul hinv
  convert this using 1
  ext t
  simp only [Pi.mul_apply]
  ring

lemma phi_deriv (y : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hd : DifferentiableAt ℝ y t) :
    deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t = y t ^ 5 * (3 * deriv y t * t - y t) / t ^ 3 := by
  have h1 : HasDerivAt (fun t => y t ^ 6) (6 * y t ^ 5 * deriv y t) t := by
    have := (hasDerivAt_pow 6 (y t)).comp t hd.hasDerivAt
    exact this.congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * t) t := by
    have := (hasDerivAt_pow 2 t).const_mul 2
    exact this.congr_deriv (by norm_num; ring)
  have h3 : HasDerivAt (fun t => y t ^ 6 / (2 * t ^ 2))
      ((6 * y t ^ 5 * deriv y t * (2 * t ^ 2) - y t ^ 6 * (4 * t)) / (2 * t ^ 2) ^ 2) t :=
    h1.div h2 (by positivity)
  rw [h3.deriv]
  field_simp
  ring

lemma lip_lower_eps (y : ℝ → ℝ) (K : NNReal) (hK : LipschitzOnWith K y (Set.Icc 0 1))
    (h0 : y 0 = 0) (h1 : y 1 = 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (1 / 2 - (K : ℝ) ^ 6 * ε ^ 4 / 2) ≤ cost fW y := by
  have hIcc : Set.uIcc ε 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le hε1.le]; exact Set.Icc_subset_Icc hε0.le le_rfl
  have hyac : AbsolutelyContinuousOnInterval y ε 1 :=
    (hK.mono hIcc).absolutelyContinuousOnInterval
  have hΦ := phi_ac y ε hε0 hε1 hyac
  have hint := hΦ.integral_deriv_eq_sub
  have hΦ1 : y 1 ^ 6 / (2 * (1:ℝ) ^ 2) = 1 / 2 := by rw [h1]; norm_num
  have hΦε : y ε ^ 6 / (2 * ε ^ 2) ≤ (K : ℝ) ^ 6 * ε ^ 4 / 2 := by
    have hd := hK.dist_le_mul ε ⟨hε0.le, hε1.le⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hε0] at hd
    have h2 : y ε ^ 6 ≤ ((K : ℝ) * ε) ^ 6 := by
      rw [← Even.pow_abs (by decide : Even 6)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 6
    have hε2 : 0 < 2 * ε ^ 2 := by positivity
    calc y ε ^ 6 / (2 * ε ^ 2) ≤ ((K : ℝ) * ε) ^ 6 / (2 * ε ^ 2) :=
          div_le_div_of_nonneg_right h2 hε2.le
      _ = (K : ℝ) ^ 6 * ε ^ 4 / 2 := by field_simp
  have hge : 1 / 2 - (K : ℝ) ^ 6 * ε ^ 4 / 2 ≤ ∫ t in ε..1, deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t := by
    rw [hint]
    rw [hΦ1]
    linarith
  have hII := hΦ.intervalIntegrable_deriv
  have hI' : MeasureTheory.IntegrableOn (deriv (fun t => y t ^ 6 / (2 * t ^ 2))) (Set.Ioc ε 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le).1 hII
  have hintg : MeasureTheory.IntegrableOn
      (fun t => max (deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t) 0) (Set.Ioc ε 1) := hI'.pos_part
  have hpos : IntervalIntegrable (fun t => max (deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t) 0)
      MeasureTheory.volume ε 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le).2 hintg
  have hle1 : ∫ t in ε..1, deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t
      ≤ ∫ t in ε..1, max (deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t) 0 :=
    intervalIntegral.integral_mono_on hε1.le hII hpos (fun t _ => le_max_left _ _)
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc ε 1)),
      max (deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t) 0 ≤ fW t (y t) (deriv y t) := by
    have h3 : ∀ᵐ t ∂(MeasureTheory.volume), t ∈ Set.uIcc ε 1 → DifferentiableAt ℝ y t :=
      hyac.ae_differentiableAt
    filter_upwards [MeasureTheory.ae_restrict_of_ae h3,
      MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t h4 h5
    have h6 : t ∈ Set.uIcc ε 1 := by
      rw [Set.uIcc_of_le hε1.le]; exact Set.Ioc_subset_Icc_self h5
    have htp : 0 < t := lt_trans hε0 h5.1
    rw [phi_deriv y t htp (h4 h6)]
    unfold fW
    rw [if_pos htp]
    exact (max_comm _ _).le
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc ε 1)]
      fun t => max (deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t) 0 :=
    Filter.Eventually.of_forall (fun t => le_max_right _ _)
  calc ENNReal.ofReal (1 / 2 - (K : ℝ) ^ 6 * ε ^ 4 / 2)
      ≤ ENNReal.ofReal (∫ t in ε..1, max (deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t) 0) :=
        ENNReal.ofReal_le_ofReal (hge.trans hle1)
    _ = ∫⁻ t in Set.Ioc ε 1, ENNReal.ofReal (max (deriv (fun t => y t ^ 6 / (2 * t ^ 2)) t) 0) := by
        rw [intervalIntegral.integral_of_le hε1.le,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintg hnn]
    _ ≤ ∫⁻ t in Set.Ioc ε 1, ENNReal.ofReal (fW t (y t) (deriv y t)) :=
        MeasureTheory.lintegral_mono_ae (hae.mono fun t ht => ENNReal.ofReal_le_ofReal ht)
    _ ≤ cost fW y := MeasureTheory.lintegral_mono_set (Set.Ioc_subset_Ioc_left hε0.le)

lemma lip_lower (y : ℝ → ℝ) (hy : IsLipCompetitor y) : ENNReal.ofReal (1 / 2) ≤ cost fW y := by
  obtain ⟨⟨K, hK⟩, h0, h1⟩ := hy
  have hT : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (1 / 2 - (K : ℝ) ^ 6 * ε ^ 4 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (1 / 2))) := by
    have hc : Continuous (fun ε : ℝ => 1 / 2 - (K : ℝ) ^ 6 * ε ^ 4 / 2) := by fun_prop
    have : Filter.Tendsto (fun ε : ℝ => 1 / 2 - (K : ℝ) ^ 6 * ε ^ 4 / 2) (nhds 0) (nhds (1 / 2)) := by
      simpa using hc.tendsto 0
    exact ENNReal.tendsto_ofReal (this.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact lip_lower_eps y K hK h0 h1 ε hε.1 hε.2

theorem OMA.solution : type_of% @OMA.S_mo_288335.main := by
  refine ⟨fW, fW_nonneg, fW_cont, fun t => t, yW,
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, rfl, rfl⟩,
    ⟨yW_ac, by simp [yW], by rw [yW_eq]; simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [costL]; exact ENNReal.ofReal_ne_top
  · intro y hy
    rw [costL]
    exact lip_lower y hy
  · intro y _
    rw [costW]
    exact bot_le
  · rw [costW, costL]
    exact ENNReal.ofReal_pos.2 (by norm_num)
