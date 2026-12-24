import OMAStatements.S_mo_139443

open OMA.S_mo_139443 MeasureTheory ENNReal

namespace OMA.H139443

variable {d : ℕ}

noncomputable abbrev Sh (h : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun x : EuclideanSpace ℝ (Fin d) => x + h)

lemma Sh_apply (h : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x) :
    Sh h u x = u (x + h) := rfl

lemma Sh_mul (h h' : EuclideanSpace ℝ (Fin d)) : Sh h * Sh h' = Sh (h + h') := by
  ext u x
  simp [Module.End.mul_apply, add_assoc, add_comm h h']

lemma Sh_pow (h : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Sh h ^ k = Sh ((k : ℝ) • h) := by
  induction k with
  | zero =>
    ext u x
    simp
  | succ n ih =>
    rw [pow_succ, ih, Sh_mul]
    congr 1
    push_cast
    rw [add_smul, one_smul]

lemma negpow (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ((-1 : Module.End ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) ^ n) u = ((-1 : ℝ) ^ n) • u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    ext x
    simp [pow_succ]

lemma fdiff_eq (r : ℕ) (h : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    fdiff r h u = ((Sh h - 1) ^ r) u := by
  have hc : Commute (Sh h) (-1 : Module.End ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) := by
    rw [commute_iff_eq]; ext u x; simp [Module.End.mul_apply]
  have : (Sh h - 1) ^ r = ∑ m ∈ Finset.range (r + 1),
      (r.choose m) • ((Sh h) ^ m * (-1) ^ (r - m)) := by
    rw [sub_eq_add_neg, hc.add_pow r]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← nsmul_eq_mul']
  rw [this]
  ext x
  simp only [fdiff, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hs : (-1 : ℝ) ^ (r + k) = (-1) ^ (r - k) := by
    have : r + k = (r - k) + 2 * k := by omega
    rw [this, pow_add, pow_mul]; simp
  rw [hs, Sh_pow]
  simp [negpow, Module.End.mul_apply]
  ring

lemma Sh_two (h : EuclideanSpace ℝ (Fin d)) :
    Sh ((2 : ℝ) • h) - 1 = (Sh h + 1) * (Sh h - 1) := by
  have : (2 : ℝ) • h = h + h := two_smul ℝ h
  rw [this, ← Sh_mul, add_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul]
  abel

lemma fdiff_two (r : ℕ) (h : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    fdiff r ((2 : ℝ) • h) u =
      ∑ j ∈ Finset.range (r + 1), r.choose j • (Sh ((j : ℝ) • h) (fdiff r h u)) := by
  rw [fdiff_eq, fdiff_eq, Sh_two, Commute.mul_pow]
  · have hc : Commute (Sh h) (1 : Module.End ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) :=
      Commute.one_right _
    rw [hc.add_pow r]
    rw [Module.End.mul_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← nsmul_eq_mul']
    simp [Sh_pow, Module.End.mul_apply]
  · exact (((Commute.refl (Sh h)).add_left (Commute.one_left (Sh h))).sub_right
      (Commute.one_right _))

lemma memLp_Sh {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hf : MemLp f p volume)
    (h : EuclideanSpace ℝ (Fin d)) : MemLp (Sh h f) p volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume h)

lemma eLpNorm_Sh {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hf : MemLp f p volume)
    (h : EuclideanSpace ℝ (Fin d)) : eLpNorm (Sh h f) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf.1 (measurePreserving_add_right volume h)

lemma memLp_diffpow {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hu : MemLp u p volume)
    (h : EuclideanSpace ℝ (Fin d)) (n : ℕ) : MemLp (((Sh h - 1) ^ n) u) p volume := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    have : (Sh h - 1) (((Sh h - 1) ^ n) u) = Sh h (((Sh h - 1) ^ n) u) - ((Sh h - 1) ^ n) u := by
      simp
    rw [this]
    exact (memLp_Sh ih h).sub ih

lemma memLp_fdiff {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hu : MemLp u p volume)
    (r : ℕ) (h : EuclideanSpace ℝ (Fin d)) : MemLp (fdiff r h u) p volume := by
  rw [fdiff_eq]; exact memLp_diffpow hu h r

lemma dyadic {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p volume) (r : ℕ) (h : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fdiff r ((2 : ℝ) • h) u) p volume ≤ 2 ^ r * eLpNorm (fdiff r h u) p volume := by
  have hF := memLp_fdiff hu r h
  rw [fdiff_two]
  refine (eLpNorm_sum_le (fun j _ => ?_) hp).trans ?_
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (memLp_Sh hF _).1.const_smul _
  · have : ∀ j ∈ Finset.range (r + 1),
        eLpNorm (r.choose j • Sh ((j : ℝ) • h) (fdiff r h u)) p volume
          = (r.choose j : ℝ≥0∞) * eLpNorm (fdiff r h u) p volume := by
      intro j _
      rw [← Nat.cast_smul_eq_nsmul ℝ, eLpNorm_const_smul, eLpNorm_Sh hF]
      simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    exact le_rfl

lemma lint_inv_top {t0 : ℝ} (ht0 : 0 < t0) :
    ∫⁻ t in Set.Ioc (0 : ℝ) t0, ENNReal.ofReal t⁻¹ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun n => ?_
  set a : ℝ := t0 * Real.exp (-(n : ℝ)) with ha
  have ha0 : 0 < a := by positivity
  have hale : a ≤ t0 := by
    rw [ha]
    have : Real.exp (-(n : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; simp
    nlinarith
  have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume a t0 := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro x hx
      rw [Set.uIcc_of_le hale] at hx
      exact (lt_of_lt_of_le ha0 hx.1).ne'
    · exact continuousOn_id
  have hlog : ∫ x in a..t0, x⁻¹ = n := by
    rw [integral_inv_of_pos ha0 ht0, ha]
    rw [show t0 / (t0 * Real.exp (-(n : ℝ))) = Real.exp (n : ℝ) by
      rw [Real.exp_neg]; field_simp]
    simp
  have h1 : ∫⁻ t in Set.Ioc a t0, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (n : ℝ) := by
    rw [← hlog, intervalIntegral.integral_of_le hale]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hale).mp hint
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact inv_nonneg.mpr (ha0.trans hx.1).le
  calc (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by simp
    _ = ∫⁻ t in Set.Ioc a t0, ENNReal.ofReal t⁻¹ := h1.symm
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) t0, ENNReal.ofReal t⁻¹ :=
      lintegral_mono_set (Set.Ioc_subset_Ioc_left ha0.le)

lemma modSm_mono {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (r : ℕ) {s t : ℝ}
    (hst : s ≤ t) : modSm r u p s ≤ modSm r u p t := by
  unfold modSm
  refine iSup₂_le fun h hh => ?_
  exact le_iSup₂ (f := fun (h : EuclideanSpace ℝ (Fin d)) (_ : h ∈ Metric.closedBall 0 t) =>
    eLpNorm (fdiff r h u) p volume) h (Metric.closedBall_subset_closedBall hst hh)

lemma modSm_two {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p volume) (r : ℕ) (t : ℝ) :
    modSm r u p (2 * t) ≤ 2 ^ r * modSm r u p t := by
  unfold modSm
  refine iSup₂_le fun h hh => ?_
  have hh' : (1 / 2 : ℝ) • h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t := by
    rw [mem_closedBall_zero_iff] at hh ⊢
    rw [norm_smul]
    norm_num
    linarith
  have : h = (2 : ℝ) • ((1 / 2 : ℝ) • h) := by
    rw [smul_smul]; norm_num
  calc eLpNorm (fdiff r h u) p volume
      = eLpNorm (fdiff r ((2 : ℝ) • ((1 / 2 : ℝ) • h)) u) p volume := by rw [← this]
    _ ≤ 2 ^ r * eLpNorm (fdiff r ((1 / 2 : ℝ) • h) u) p volume := dyadic hp hu r _
    _ ≤ _ := by
      gcongr
      exact le_iSup₂ (f := fun (h : EuclideanSpace ℝ (Fin d)) (_ : h ∈ Metric.closedBall 0 t) =>
        eLpNorm (fdiff r h u) p volume) ((1 / 2 : ℝ) • h) hh'

lemma modSm_pow {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p volume) (r : ℕ) (s : ℝ) (m : ℕ) :
    modSm r u p (2 ^ m * s) ≤ ((2 : ℝ≥0∞) ^ r) ^ m * modSm r u p s := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc modSm r u p (2 ^ (m + 1) * s) = modSm r u p (2 * (2 ^ m * s)) := by
          rw [pow_succ]; ring_nf
      _ ≤ 2 ^ r * modSm r u p (2 ^ m * s) := modSm_two hp hu r _
      _ ≤ 2 ^ r * (((2 : ℝ≥0∞) ^ r) ^ m * modSm r u p s) := by gcongr
      _ = ((2 : ℝ≥0∞) ^ r) ^ (m + 1) * modSm r u p s := by rw [pow_succ]; ring

lemma lower_bound {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p volume) (r : ℕ) {t0 s : ℝ} (ht0 : 0 < t0) (hs : 0 < s) (hst : s ≤ t0) :
    ENNReal.ofReal ((2 * t0) ^ (-(r : ℝ))) * modSm r u p t0
      ≤ ENNReal.ofReal (s ^ (-(r : ℝ))) * modSm r u p s := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := t0 / s) (y := (2 : ℝ))
    ((one_le_div hs).mpr hst) one_lt_two
  have h1 : 2 ^ n * s ≤ t0 := by
    rw [le_div_iff₀ hs] at hn1; exact hn1
  have h2 : t0 < 2 ^ (n + 1) * s := by
    rw [div_lt_iff₀ hs] at hn2; exact hn2
  have hm : modSm r u p t0 ≤ ((2 : ℝ≥0∞) ^ r) ^ (n + 1) * modSm r u p s :=
    (modSm_mono r h2.le).trans (modSm_pow hp hu r s (n + 1))
  have hreal : (2 * t0) ^ (-(r : ℝ)) * ((2 : ℝ) ^ r) ^ (n + 1) ≤ s ^ (-(r : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hs.le, Real.rpow_natCast, Real.rpow_natCast,
      inv_mul_le_iff₀ (by positivity), le_mul_inv_iff₀ (by positivity)]
    have : ((2 : ℝ) ^ r) ^ (n + 1) * s ^ r = (2 ^ (n + 1) * s) ^ r := by
      rw [← pow_mul, mul_comm r (n + 1), pow_mul, ← mul_pow]
    rw [this]
    apply pow_le_pow_left₀ (by positivity)
    rw [pow_succ]
    nlinarith
  calc ENNReal.ofReal ((2 * t0) ^ (-(r : ℝ))) * modSm r u p t0
      ≤ ENNReal.ofReal ((2 * t0) ^ (-(r : ℝ))) * (((2 : ℝ≥0∞) ^ r) ^ (n + 1) * modSm r u p s) := by
        gcongr
    _ = ENNReal.ofReal ((2 * t0) ^ (-(r : ℝ)) * ((2 : ℝ) ^ r) ^ (n + 1)) * modSm r u p s := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by positivity)]
        simp [mul_assoc]
    _ ≤ _ := by gcongr

lemma modSm_zero {u : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p volume) (r : ℕ) (q : ℝ) (hq : 1 ≤ q)
    (hfin : ∫⁻ t in Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u p t) ^ q * ENNReal.ofReal t⁻¹ ≠ ⊤)
    {t0 : ℝ} (ht0 : 0 < t0) : modSm r u p t0 = 0 := by
  by_contra hne
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 * t0) ^ (-(r : ℝ))) * modSm r u p t0 with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero ?_ hne
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * t0) (-(r : ℝ))
    simpa using this
  have hcq : c ^ q ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    push Not
    exact ⟨fun h => absurd h hc0, fun _ => by linarith⟩
  apply hfin
  rw [eq_top_iff]
  calc (⊤ : ℝ≥0∞) = c ^ q * ∫⁻ t in Set.Ioc (0 : ℝ) t0, ENNReal.ofReal t⁻¹ := by
        rw [lint_inv_top ht0, ENNReal.mul_top hcq]
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) t0, c ^ q * ENNReal.ofReal t⁻¹ := by
        rw [lintegral_const_mul]
        exact (measurable_inv.ennreal_ofReal)
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) t0,
          (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u p t) ^ q * ENNReal.ofReal t⁻¹ := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        gcongr
        exact lower_bound hp hu r ht0 ht.1 ht.2
    _ ≤ _ := lintegral_mono_set (Set.Ioc_subset_Ioi_self)

lemma Sh_ae_iter {v : EuclideanSpace ℝ (Fin d) → ℝ} (h : EuclideanSpace ℝ (Fin d))
    (hinv : Sh h v =ᵐ[volume] v) (n : ℕ) : Sh ((n : ℝ) • h) v =ᵐ[volume] v := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_smul]
    exact Filter.EventuallyEq.of_eq (by ext x; show v (x + 0) = v x; simp)
  | succ n ih =>
    have e : Sh (((n + 1 : ℕ) : ℝ) • h) v = Sh h (Sh ((n : ℝ) • h) v) := by
      rw [show Sh h (Sh ((n : ℝ) • h) v) = (Sh h * Sh ((n : ℝ) • h)) v from rfl, Sh_mul]
      congr 2
      push_cast
      rw [add_smul, one_smul, add_comm]
    rw [e]
    have hqmp : Measure.QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) => x + h)
        volume volume := (measurePreserving_add_right volume h).quasiMeasurePreserving
    exact (hqmp.ae_eq_comp ih).trans hinv

lemma invariant_zero {v : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞} (hv : MemLp v p volume)
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {h : EuclideanSpace ℝ (Fin d)} (hh : h ≠ 0)
    (hinv : Sh h v =ᵐ[volume] v) : v =ᵐ[volume] 0 := by
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖v x‖ ^ p.toReal with hg
  have hgint : Integrable g volume := hv.integrable_norm_rpow hp0 hpt
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  have hptr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hzero : ∀ R : ℝ, ∫ x, Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) g x = 0 := by
    intro R
    have heq : ∀ n : ℕ, ∫ x, Set.indicator (Metric.closedBall ((n : ℝ) • h) R) g x
        = ∫ x, Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) g x := by
      intro n
      rw [← integral_add_right_eq_self (μ := volume)
        (Set.indicator (Metric.closedBall ((n : ℝ) • h) R) g) ((n : ℝ) • h)]
      have hae := Sh_ae_iter h hinv n
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      by_cases hxm : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · have : x + (n : ℝ) • h ∈ Metric.closedBall ((n : ℝ) • h) R := by
          simpa [mem_closedBall_iff_norm, dist_eq_norm] using hxm
        rw [Set.indicator_of_mem this, Set.indicator_of_mem hxm]
        have : v (x + (n : ℝ) • h) = v x := hx
        simp only [hg, this]
      · have : x + (n : ℝ) • h ∉ Metric.closedBall ((n : ℝ) • h) R := by
          simpa [mem_closedBall_iff_norm, dist_eq_norm] using hxm
        rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hxm]
    have htend : Filter.Tendsto
        (fun n : ℕ => ∫ x, Set.indicator (Metric.closedBall ((n : ℝ) • h) R) g x)
        Filter.atTop (nhds 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := volume)
        (F := fun (n : ℕ) x => Set.indicator (Metric.closedBall ((n : ℝ) • h) R) g x)
        (f := fun _ => (0 : ℝ)) (bound := g)
        (fun n => hgint.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet)
        hgint
        (fun n => Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          by_cases hx : x ∈ Metric.closedBall ((n : ℝ) • h) R
          · rw [Set.indicator_of_mem hx, abs_of_nonneg (hg0 x)]
          · rw [Set.indicator_of_notMem hx]; simpa using hg0 x)
        (Filter.Eventually.of_forall fun x => by
          have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
          obtain ⟨N, hN⟩ := exists_nat_gt ((R + ‖x‖) / ‖h‖)
          refine tendsto_const_nhds.congr' ?_
          rw [Filter.EventuallyEq, Filter.eventually_atTop]
          refine ⟨N, fun n hn => ?_⟩
          have hx : x ∉ Metric.closedBall ((n : ℝ) • h) R := by
            rw [mem_closedBall_iff_norm, not_le]
            have h1 : ‖(n : ℝ) • h‖ = n * ‖h‖ := by
              rw [norm_smul]; simp
            have h2 : ‖(n : ℝ) • h‖ ≤ ‖x - (n : ℝ) • h‖ + ‖x‖ := by
              have := norm_sub_le_norm_sub_add_norm_sub ((0 : EuclideanSpace ℝ (Fin d))) x ((n : ℝ) • h)
              simpa [norm_sub_rev, add_comm] using this
            have h3 : (R + ‖x‖) < N * ‖h‖ := by
              rwa [div_lt_iff₀ hhpos] at hN
            have h4 : (N : ℝ) * ‖h‖ ≤ n * ‖h‖ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hhpos.le
            linarith
          rw [Set.indicator_of_notMem hx])
      simpa using this
    have hc := tendsto_const_nhds (x := ∫ x, Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) g x)
      (f := (Filter.atTop : Filter ℕ))
    exact tendsto_nhds_unique (hc.congr fun n => (heq n).symm) htend
  have hgz : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n → g x = 0 := by
    intro n
    have hI : Integrable (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) g) volume :=
      hgint.indicator Metric.isClosed_closedBall.measurableSet
    have := (integral_eq_zero_iff_of_nonneg (fun x => Set.indicator_nonneg (fun y _ => hg0 y) x) hI).mp
      (hzero n)
    filter_upwards [this] with x hx hxm
    simpa [Set.indicator_of_mem hxm] using hx
  have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n → g x = 0 :=
    ae_all_iff.mpr hgz
  filter_upwards [hall] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  have hgx := hx n (by simpa [mem_closedBall_iff_norm] using hn)
  simp only [hg] at hgx
  have : ‖v x‖ = 0 := by
    by_contra hne
    have : 0 < ‖v x‖ ^ p.toReal := Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) _
    linarith
  simpa using this

lemma pow_imp_zero {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {h : EuclideanSpace ℝ (Fin d)}
    (hh : h ≠ 0) (n : ℕ) : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp u p volume →
    ((Sh h - 1) ^ n) u =ᵐ[volume] 0 → u =ᵐ[volume] 0 := by
  induction n with
  | zero => intro u _ hz; simpa using hz
  | succ n ih =>
    intro u hu hz
    have hv := memLp_diffpow hu h n
    rw [pow_succ', Module.End.mul_apply] at hz
    have hinv : Sh h (((Sh h - 1) ^ n) u) =ᵐ[volume] ((Sh h - 1) ^ n) u := by
      have : (Sh h - 1) (((Sh h - 1) ^ n) u)
          = Sh h (((Sh h - 1) ^ n) u) - ((Sh h - 1) ^ n) u := by simp
      rw [this] at hz
      filter_upwards [hz] with x hx
      simpa [sub_eq_zero] using hx
    exact ih hu (invariant_zero hv hp0 hpt hh hinv)

end OMA.H139443

theorem OMA.solution : type_of% @OMA.S_mo_139443.main := by
  intro d hd r _ p q hp hq u hu hfin
  have hP1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hP0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hP1).ne'
  have hPt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨h0, hh0⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
  have hpos : 0 < ‖h0‖ := norm_pos_iff.mpr hh0
  have hz := OMA.H139443.modSm_zero hP1 hu r q hq hfin hpos
  have hle : eLpNorm (fdiff r h0 u) (ENNReal.ofReal p) volume
      ≤ modSm r u (ENNReal.ofReal p) ‖h0‖ :=
    le_iSup₂ (f := fun (h : EuclideanSpace ℝ (Fin d)) (_ : h ∈ Metric.closedBall 0 ‖h0‖) =>
      eLpNorm (fdiff r h u) (ENNReal.ofReal p) volume) h0 (by simp)
  rw [hz, nonpos_iff_eq_zero] at hle
  have hae := (eLpNorm_eq_zero_iff (OMA.H139443.memLp_fdiff hu r h0).1 hP0).mp hle
  rw [OMA.H139443.fdiff_eq] at hae
  exact OMA.H139443.pow_imp_zero hP0 hPt hh0 r hu hae
