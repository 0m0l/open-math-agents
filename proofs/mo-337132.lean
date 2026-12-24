import OMAStatements.S_mo_337132

open OMA.S_mo_337132
open MeasureTheory Filter Topology

namespace OMA.P_mo_337132

abbrev X := ℤ → ℕ

noncomputable instance instMetricX : MetricSpace X := PiCountable.metricSpace

def shiftE : X ≃ X where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def T : X ≃ₜ X where
  toEquiv := shiftE
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

lemma T_apply (x : X) : T x = fun i => x (i + 1) := rfl

lemma T_iter (j : ℕ) (x : X) : (⇑T)^[j] x = fun i => x (i + (j : ℤ)) := by
  induction j generalizing x with
  | zero => funext i; simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    show x (i + (j : ℤ) + 1) = x (i + ((j + 1 : ℕ) : ℤ))
    congr 1
    push_cast
    ring

lemma T_zpow (n : ℤ) (x : X) : (T ^ n) x = fun i => x (i + n) := by
  induction n using Int.induction_on generalizing x with
  | zero => rw [zpow_zero]; funext i; simp only [add_zero]; rfl
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih]
    funext i
    show x (i + (n : ℤ) + 1) = x (i + ((n : ℤ) + 1))
    congr 1
    ring
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih]
    funext i
    show x (i + -(n : ℤ) - 1) = x (i + (-(n : ℤ) - 1))
    congr 1
    ring

lemma expansive : IsExpansive T := by
  refine ⟨(2⁻¹ : ℝ) ^ (Encodable.encode (0 : ℤ)) / 2, by positivity, ?_⟩
  intro x y h
  funext n
  by_contra hne
  have h1 := h n
  rw [T_zpow, T_zpow] at h1
  have h2 : min ((2⁻¹ : ℝ) ^ (Encodable.encode (0 : ℤ))) (dist (x (0 + n)) (y (0 + n))) ≤
      dist (fun i => x (i + n)) (fun i => y (i + n)) :=
    PiCountable.min_dist_le_dist_pi (fun i => x (i + n)) (fun i => y (i + n)) (0 : ℤ)
  simp only [zero_add] at h2
  have h3 : (1 : ℝ) ≤ dist (x n) (y n) := Nat.pairwise_one_le_dist hne
  have h4 : (2⁻¹ : ℝ) ^ (Encodable.encode (0 : ℤ)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h5 : (0 : ℝ) < (2⁻¹ : ℝ) ^ (Encodable.encode (0 : ℤ)) := by positivity
  rw [min_eq_left (h4.trans h3)] at h2
  have h6 : dist (fun i => x (i + n)) (fun i => y (i + n)) ≤
      (2⁻¹ : ℝ) ^ (Encodable.encode (0 : ℤ)) / 2 := h1
  linarith

lemma not_compact : ¬ CompactSpace X := by
  intro hc
  have h1 : IsCompact ((fun x : X => x 0) '' Set.univ) :=
    isCompact_univ.image (continuous_apply 0)
  have h2 : (fun x : X => x 0) '' Set.univ = Set.univ := by
    ext k
    simp only [Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨fun _ => k, rfl⟩
  rw [h2] at h1
  exact Set.infinite_univ h1.finite_of_discrete

def Mk (k : ℕ) : ℕ := 2 ^ (k + 1)

lemma Mk_pos (k : ℕ) : 0 < Mk k := by unfold Mk; positivity

lemma Icc_ne (k : ℕ) : (Finset.Icc 1 (Mk k)).Nonempty :=
  ⟨1, by simp only [Finset.mem_Icc, le_refl, true_and]; exact Mk_pos k⟩

noncomputable def ρ (k : ℕ) : Measure ℕ :=
  (PMF.uniformOfFinset (Finset.Icc 1 (Mk k)) (Icc_ne k)).toMeasure

instance (k : ℕ) : IsProbabilityMeasure (ρ k) := by unfold ρ; infer_instance

noncomputable def lam (k : ℕ) : Measure X := Measure.infinitePi (fun _ : ℤ => ρ k)

instance (k : ℕ) : IsProbabilityMeasure (lam k) := by unfold lam; infer_instance

def p : X := fun _ => 0

noncomputable def ek (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma ek_pos (k : ℕ) : 0 < ek k := by unfold ek; positivity

lemma ek_le_one (k : ℕ) : ek k ≤ 1 := by
  unfold ek
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

noncomputable def nuM (k : ℕ) : Measure X :=
  ENNReal.ofReal (1 - ek k) • Measure.dirac p + ENNReal.ofReal (ek k) • lam k

instance (k : ℕ) : IsProbabilityMeasure (nuM k) := ⟨by
  simp only [nuM, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.2 (ek_le_one k)) (ek_pos k).le, sub_add_cancel,
    ENNReal.ofReal_one]⟩

noncomputable def nu (k : ℕ) : ProbabilityMeasure X := ⟨nuM k, inferInstance⟩

noncomputable def δp : ProbabilityMeasure X := ⟨Measure.dirac p, inferInstance⟩

lemma T_meas : Measurable (⇑T) := T.continuous.measurable

lemma T_p : T p = p := rfl

lemma map_lam (k : ℕ) : (lam k).map T = lam k := by
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => ρ k) (Equiv.subRight (1 : ℤ))
  have hT : (⇑T) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => ℕ) (Equiv.subRight (1 : ℤ))) := by
    funext x i
    rw [MeasurableEquiv.coe_piCongrLeft]
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : ℤ => ℕ) (Equiv.subRight (1 : ℤ)) x (i + 1)
    simp only [Equiv.subRight_apply, add_sub_cancel_right] at this
    rw [this]
    rfl
  rw [hT]
  exact h

lemma map_nuM (k : ℕ) : (nuM k).map T = nuM k := by
  simp only [nuM, Measure.map_add _ _ T_meas, Measure.map_smul, Measure.map_dirac' T_meas, map_lam,
    T_p]

lemma tendsto_nu : Tendsto nu atTop (𝓝 δp) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint : ∀ k, ∫ x, f x ∂(nu k : Measure X) =
      (1 - ek k) * f p + ek k * ∫ x, f x ∂(lam k) := by
    intro k
    show ∫ x, f x ∂(nuM k) = _
    rw [nuM, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.2 (ek_le_one k)), ENNReal.toReal_ofReal (ek_pos k).le]
    · simp only [smul_eq_mul]
    · exact (f.integrable _).smul_measure ENNReal.ofReal_ne_top
    · exact (f.integrable _).smul_measure ENNReal.ofReal_ne_top
  simp only [hint]
  show Tendsto _ atTop (𝓝 (∫ x, f x ∂(Measure.dirac p)))
  rw [integral_dirac]
  have he : Tendsto ek atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ k, ‖ek k * (∫ x, f x ∂(lam k) - f p)‖ ≤ ek k * (2 * ‖f‖) := by
    intro k
    rw [norm_mul, Real.norm_of_nonneg (ek_pos k).le]
    apply mul_le_mul_of_nonneg_left _ (ek_pos k).le
    calc ‖∫ x, f x ∂(lam k) - f p‖ ≤ ‖∫ x, f x ∂(lam k)‖ + ‖f p‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_integral_le_norm (lam k)) (f.norm_coe_le_norm p)
      _ = 2 * ‖f‖ := by ring
  have h0 : Tendsto (fun k => ek k * (∫ x, f x ∂(lam k) - f p)) atTop (𝓝 0) := by
    apply squeeze_zero_norm hb
    simpa using he.mul_const (2 * ‖f‖)
  have := h0.const_add (f p)
  simp only [add_zero] at this
  refine this.congr (fun k => by ring)

lemma ks_dirac : ksEntropy (⇑T) (Measure.dirac p) = 0 := by
  have h : ∀ {α : Type} [Fintype α] (Q : X → α), partitionEntropy (Measure.dirac p) Q = 0 := by
    intro α _ Q
    unfold partitionEntropy
    apply Finset.sum_eq_zero
    intro a _
    rw [measureReal_def, Measure.dirac_apply]
    by_cases hq : p ∈ Q ⁻¹' {a} <;> simp [hq]
  simp [ksEntropy, partitionEntropyRate, h]

def Pp (k : ℕ) (a : ℕ) : Fin (Mk k + 1) :=
  if h : a ≤ Mk k then ⟨a, Nat.lt_succ_of_le h⟩ else 0

def PX (k : ℕ) (x : X) : Fin (Mk k + 1) := Pp k (x 0)

lemma PX_meas (k : ℕ) : Measurable (PX k) :=
  (measurable_from_nat (f := Pp k)).comp (measurable_pi_apply 0)

lemma join_eq (k n : ℕ) (x : X) :
    joinPartition (⇑T) (PX k) n x = fun j => Pp k (x ((j.val : ℕ) : ℤ)) := by
  funext j
  simp only [joinPartition, PX, T_iter, zero_add]

lemma join_meas (k n : ℕ) : Measurable (joinPartition (⇑T) (PX k) n) := by
  have : joinPartition (⇑T) (PX k) n = fun x j => Pp k (x ((j.val : ℕ) : ℤ)) :=
    funext (join_eq k n)
  rw [this]
  exact measurable_pi_lambda _ fun j => Measurable.comp (g := Pp k)
    (f := fun c : X => c ((j.val : ℕ) : ℤ)) measurable_from_nat (measurable_pi_apply _)

lemma rho_le (k : ℕ) (c : Fin (Mk k + 1)) : ρ k (Pp k ⁻¹' {c}) ≤ (Mk k : ENNReal)⁻¹ := by
  rw [ρ, PMF.toMeasure_uniformOfFinset_apply (Icc_ne k) _ MeasurableSet.of_discrete, Nat.card_Icc,
    Nat.add_sub_cancel, ENNReal.div_eq_inv_mul]
  calc _ ≤ (Mk k : ENNReal)⁻¹ * 1 := by
        gcongr
        norm_cast
        apply Finset.card_le_one.2
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_preimage,
          Set.mem_singleton_iff] at ha hb
        have ha' := ha.2
        have hb' := hb.2
        rw [Pp, dif_pos ha.1.2] at ha'
        rw [Pp, dif_pos hb.1.2] at hb'
        have := ha'.trans hb'.symm
        simpa using congrArg Fin.val this
    _ = _ := mul_one _

lemma rho_zero (k : ℕ) : ρ k (Pp k ⁻¹' {0}) = 0 := by
  classical
  rw [ρ, PMF.toMeasure_uniformOfFinset_apply (Icc_ne k) _ MeasurableSet.of_discrete]
  apply ENNReal.div_eq_zero_iff.2
  left
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha
  simp only [Finset.mem_Icc] at ha
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Pp, dif_pos ha.2]
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_zero] at this
  omega

lemma lam_cell_le (k n : ℕ) (w : Fin n → Fin (Mk k + 1)) :
    lam k (joinPartition (⇑T) (PX k) n ⁻¹' {w}) ≤ ∏ j : Fin n, ρ k (Pp k ⁻¹' {w j}) := by
  classical
  let s : Finset ℤ := Finset.univ.image (fun j : Fin n => ((j.val : ℕ) : ℤ))
  let w' : ℤ → Fin (Mk k + 1) := fun i => if h : i.toNat < n then w ⟨i.toNat, h⟩ else 0
  have hinj : Function.Injective (fun j : Fin n => ((j.val : ℕ) : ℤ)) := by
    intro a b h
    exact Fin.ext (Nat.cast_injective h)
  have hw' : ∀ j : Fin n, w' ((j.val : ℕ) : ℤ) = w j := by
    intro j
    simp [w', j.isLt]
  have hsub : joinPartition (⇑T) (PX k) n ⁻¹' {w} ⊆
      Set.pi (s : Set ℤ) (fun i => Pp k ⁻¹' {w' i}) := by
    intro x hx i hi
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [join_eq] at hx
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hi
    obtain ⟨j, rfl⟩ := hi
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hw']
    exact congrFun hx j
  calc lam k _ ≤ lam k (Set.pi (s : Set ℤ) (fun i => Pp k ⁻¹' {w' i})) := measure_mono hsub
    _ = ∏ i ∈ s, ρ k (Pp k ⁻¹' {w' i}) := by
      rw [lam]
      exact Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete)
    _ = ∏ j : Fin n, ρ k (Pp k ⁻¹' {w j}) := by
      rw [Finset.prod_image (fun a _ b _ h => hinj h)]
      simp only [hw']

lemma lam_cell_le' (k n : ℕ) (w : Fin n → Fin (Mk k + 1)) :
    lam k (joinPartition (⇑T) (PX k) n ⁻¹' {w}) ≤ ((Mk k : ENNReal)⁻¹) ^ n := by
  calc _ ≤ _ := lam_cell_le k n w
    _ ≤ ∏ _j : Fin n, ((Mk k : ENNReal)⁻¹) := Finset.prod_le_prod' (fun j _ => rho_le k _)
    _ = _ := by simp

lemma lam_cell_zero (k n : ℕ) (hn : 0 < n) :
    lam k (joinPartition (⇑T) (PX k) n ⁻¹' {fun _ => 0}) = 0 := by
  have h := lam_cell_le k n (fun _ => 0)
  have h0 : ∏ j : Fin n, ρ k (Pp k ⁻¹' {(fun _ : Fin n => (0 : Fin (Mk k + 1))) j}) = 0 :=
    Finset.prod_eq_zero (i := (⟨0, hn⟩ : Fin n)) (Finset.mem_univ _) (rho_zero k)
  rw [h0] at h
  exact nonpos_iff_eq_zero.1 h

lemma negMulLog_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (-Real.log b) ≤ Real.negMulLog a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · simp only [Real.negMulLog]
    have h1 : Real.log a ≤ Real.log b := Real.log_le_log ha' hab
    have h2 := mul_le_mul_of_nonneg_left h1 ha'.le
    linarith

lemma entropy_lb (k n : ℕ) (hn : 0 < n) :
    ek k * ((n : ℝ) * Real.log (Mk k)) ≤
      partitionEntropy (nuM k) (joinPartition (⇑T) (PX k) n) := by
  classical
  set J := joinPartition (⇑T) (PX k) n with hJ
  set w0 : Fin n → Fin (Mk k + 1) := fun _ => 0 with hw0
  set E := (Finset.univ : Finset (Fin n → Fin (Mk k + 1))).erase w0 with hE
  set q : ℝ := ((Mk k : ℝ)⁻¹) ^ n with hq
  have hJm := join_meas k n
  have hcell : ∀ w, MeasurableSet (J ⁻¹' {w}) := fun w => hJm (measurableSet_singleton w)
  have hp : ∀ w, w ≠ w0 → p ∉ J ⁻¹' {w} := by
    intro w hw hpw
    apply hw
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hpw
    rw [← hpw, hJ, join_eq]
    funext j
    simp [p, Pp, hw0]
  have hA : ∀ w, w ≠ w0 → (nuM k).real (J ⁻¹' {w}) = ek k * (lam k).real (J ⁻¹' {w}) := by
    intro w hw
    rw [measureReal_def, measureReal_def, nuM, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, Measure.dirac_apply' _ (hcell w), Set.indicator_of_notMem (hp w hw)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ek_pos k).le]
  have hMne : (Mk k : ENNReal) ≠ 0 := by exact_mod_cast (Mk_pos k).ne'
  have hL : ∀ w, (lam k).real (J ⁻¹' {w}) ≤ q := by
    intro w
    rw [measureReal_def, hq]
    have h1 := lam_cell_le' k n w
    have h2 := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hMne)) h1
    simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using h2
  have hsum : ∑ w ∈ E, (lam k).real (J ⁻¹' {w}) = 1 := by
    have h1 := sum_measure_preimage_singleton (μ := lam k) E (f := J) (fun y _ => hcell y)
    have h2 : J ⁻¹' (E : Set _) = (J ⁻¹' {w0})ᶜ := by
      ext x
      simp [hE]
    rw [h2, prob_compl_eq_one_sub (hcell w0), hw0, lam_cell_zero k n hn, tsub_zero] at h1
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun w _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
  have hMpos : (0 : ℝ) < Mk k := by exact_mod_cast Mk_pos k
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hek := ek_pos k
  have hek1 := ek_le_one k
  have hlogq : Real.log q = -((n : ℝ) * Real.log (Mk k)) := by
    rw [hq, Real.log_pow, Real.log_inv]; ring
  have hlog : Real.log (ek k * q) = Real.log (ek k) + Real.log q :=
    Real.log_mul hek.ne' hq_pos.ne'
  unfold partitionEntropy
  calc ek k * ((n : ℝ) * Real.log (Mk k)) ≤ ek k * (-Real.log (ek k * q)) := by
        rw [hlog, hlogq]
        have := Real.log_nonpos hek.le hek1
        apply mul_le_mul_of_nonneg_left _ hek.le
        linarith
    _ = ∑ w ∈ E, (ek k * (lam k).real (J ⁻¹' {w})) * (-Real.log (ek k * q)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ w ∈ E, Real.negMulLog ((nuM k).real (J ⁻¹' {w})) := by
        apply Finset.sum_le_sum
        intro w hw
        rw [hA w (Finset.ne_of_mem_erase hw)]
        exact negMulLog_ge (mul_nonneg hek.le measureReal_nonneg)
          (mul_le_mul_of_nonneg_left (hL w) hek.le)
    _ ≤ ∑ w, Real.negMulLog ((nuM k).real (J ⁻¹' {w})) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro w _ _
        exact Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one

lemma rate_lb (k : ℕ) :
    ENNReal.ofReal (Real.log 2) ≤ partitionEntropyRate (⇑T) (nuM k) (PX k) := by
  unfold partitionEntropyRate
  refine Filter.le_limsup_of_frequently_le' ?_
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  apply ENNReal.ofReal_le_ofReal
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnpos]
  have h := entropy_lb k n hn
  have : ek k * ((n : ℝ) * Real.log (Mk k)) = Real.log 2 * n := by
    rw [ek, Mk, Nat.cast_pow, Real.log_pow]
    push_cast
    field_simp
  linarith

lemma ks_lb (k : ℕ) : ENNReal.ofReal (Real.log 2) ≤ ksEntropy (⇑T) (nuM k) := by
  unfold ksEntropy
  exact (rate_lb k).trans
    (le_iSup_of_le (Mk k + 1) (le_iSup_of_le (PX k) (le_iSup_of_le (PX_meas k) le_rfl)))

lemma not_usc : ¬ UpperSemicontinuousOn
    (fun μ : ProbabilityMeasure X => ksEntropy (⇑T) (μ : Measure X))
    {μ : ProbabilityMeasure X | MeasurePreserving (⇑T) (μ : Measure X) (μ : Measure X)} := by
  intro h
  have hmem : δp ∈
      {μ : ProbabilityMeasure X | MeasurePreserving (⇑T) (μ : Measure X) (μ : Measure X)} :=
    ⟨T_meas, by
      show (Measure.dirac p).map T = Measure.dirac p
      rw [Measure.map_dirac' T_meas, T_p]⟩
  have h1 := h δp hmem (ENNReal.ofReal (Real.log 2)) (by
    show ksEntropy (⇑T) (Measure.dirac p) < _
    rw [ks_dirac]
    exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two))
  have ht : Tendsto nu atTop (𝓝[{μ : ProbabilityMeasure X |
      MeasurePreserving (⇑T) (μ : Measure X) (μ : Measure X)}] δp) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nu, Eventually.of_forall fun k => ⟨T_meas, map_nuM k⟩⟩
  obtain ⟨k, hk⟩ := (ht.eventually h1).exists
  exact absurd (ks_lb k) (not_le.2 hk)

end OMA.P_mo_337132

theorem OMA.solution : type_of% @OMA.S_mo_337132.main := by
  refine ⟨OMA.P_mo_337132.X, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, OMA.P_mo_337132.T, OMA.P_mo_337132.not_compact,
    OMA.P_mo_337132.expansive, ?_⟩
  exact OMA.P_mo_337132.not_usc
