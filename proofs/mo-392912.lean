import OMAStatements.S_mo_392912

open OMA.S_mo_392912
open Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_392912

noncomputable def wave (x : ℝ) (w : Sample) : ℝ :=
  (w.2 + ((x * w.1 : ℝ) : Real.Angle)).cos

lemma wave_eq (x : ℝ) (w : Sample) : wave x w = Real.cos (w.2.toReal + x * w.1) := by
  unfold wave
  rw [← Real.Angle.coe_toReal w.2, ← Real.Angle.coe_add, Real.Angle.cos_coe]
  simp

lemma wave_joint : Continuous (fun p : ℝ × Sample => wave p.1 p.2) := by
  unfold wave
  exact Real.Angle.continuous_cos.comp
    (continuous_snd.snd.add (Real.Angle.continuous_coe.comp (continuous_fst.mul continuous_snd.fst)))

lemma wave_cont (x : ℝ) : Continuous (wave x) :=
  wave_joint.comp (continuous_const.prodMk continuous_id)

lemma wave_bound (x : ℝ) (w : Sample) : |wave x w| ≤ 1 := by
  rw [wave_eq]
  exact Real.abs_cos_le_one _

lemma wave_mem (x : ℝ) : MemLp (wave x) 2 probability :=
  MemLp.of_bound (wave_cont x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using wave_bound x w)

noncomputable def fw (x : ℝ) : Lp ℝ 2 probability := (wave_mem x).toLp _

lemma fw_ae (x : ℝ) : (fw x : Sample → ℝ) =ᵐ[probability] wave x :=
  MemLp.coeFn_toLp _

lemma law (x : ℝ) : Measure.map (wave x) probability = Measure.map Real.Angle.cos phase := by
  have h : MeasurePreserving (fun w : Sample => (w.1, w.2 + ((x * w.1 : ℝ) : Real.Angle)))
      probability probability := by
    unfold probability
    refine (MeasurePreserving.id uniform).skew_product (g := fun a θ => θ + ((x * a : ℝ) : Real.Angle)) ?_ ?_
    · exact (continuous_snd.add (Real.Angle.continuous_coe.comp
        (continuous_const.mul continuous_fst))).measurable
    · exact Filter.Eventually.of_forall fun a => (measurePreserving_add_right phase
        ((x * a : ℝ) : Real.Angle)).map_eq
  have h' := (measurePreserving_snd (μ := uniform) (ν := phase)).comp h
  change Measure.map (Real.Angle.cos ∘ (Prod.snd ∘ fun w : Sample => (w.1, w.2 + ((x * w.1 : ℝ) : Real.Angle)))) probability = _
  rw [← Measure.map_map Real.Angle.continuous_cos.measurable h'.measurable, h'.map_eq]

lemma modulus_bound (δ : ℝ) (hδ : 0 ≤ δ) :
    Measurable (modulus wave δ) ∧
    (∫⁻ w, modulus wave δ w ∂probability) ≤ ENNReal.ofReal (δ ^ 2) := by
  constructor
  · unfold modulus
    let ff : {p : ℝ × ℝ // |p.1 - p.2| ≤ δ} → Sample → ℝ≥0∞ :=
      fun p w => ENNReal.ofReal ((wave p.1.1 w - wave p.1.2 w)^2)
    have hff : (fun w => ⨆ p, ff p w) = ⨆ p, ff p := by
      funext w
      rw [iSup_apply]
    change Measurable (fun w => ⨆ p, ff p w)
    rw [hff]
    apply measurable_iSup_of_lowerSemicontinuous
    · intro p
      exact (((wave_cont p.1.1).sub (wave_cont p.1.2)).pow 2).measurable.ennreal_ofReal
    · intro w
      apply Continuous.lowerSemicontinuous
      apply ENNReal.continuous_ofReal.comp
      exact ((wave_joint.comp ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)).sub
        (wave_joint.comp ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const))).pow 2
  · have hu : ∀ᵐ w : Sample ∂probability, w.1 ∈ Ioc (0 : ℝ) 1 := by
      exact (measurePreserving_fst (μ := uniform) (ν := phase)).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioc)
    calc
      _ ≤ ∫⁻ _ : Sample, ENNReal.ofReal (δ ^ 2) ∂probability := by
        apply lintegral_mono_ae
        filter_upwards [hu] with w hw
        apply iSup_le
        intro p
        apply ENNReal.ofReal_le_ofReal
        have h := Real.abs_cos_sub_cos_le (w.2.toReal + p.1.1 * w.1)
          (w.2.toReal + p.1.2 * w.1)
        rw [← wave_eq, ← wave_eq] at h
        have harg : |w.2.toReal + p.1.1 * w.1 - (w.2.toReal + p.1.2 * w.1)| ≤ δ := by
          rw [show w.2.toReal + p.1.1 * w.1 - (w.2.toReal + p.1.2 * w.1) =
            (p.1.1 - p.1.2) * w.1 by ring, abs_mul, abs_of_nonneg hw.1.le]
          exact (mul_le_of_le_one_right (abs_nonneg _) hw.2).trans p.2
        have := h.trans harg
        nlinarith [abs_nonneg (wave p.1.1 w - wave p.1.2 w),
          sq_abs (wave p.1.1 w - wave p.1.2 w)]
      _ = _ := by simp

lemma int_cos (k : ℤ) (hk : k ≠ 0) (a : ℝ) :
    (∫ u in (0 : ℝ)..1, Real.cos (a + (k * (2 * Real.pi)) * u)) = 0 := by
  have hk' : (k : ℝ) * (2 * Real.pi) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) (by positivity)
  rw [intervalIntegral.integral_comp_add_mul Real.cos hk', integral_cos]
  simp [Real.sin_add_int_mul_two_pi]

lemma diff_int (n m : ℤ) (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (a : ℝ) :
    (∫ u in (0 : ℝ)..1, (Real.cos (a + (n * (2 * Real.pi)) * u) -
      Real.cos (a + (m * (2 * Real.pi)) * u)) ^ 2) = 1 := by
  have he (u : ℝ) :
      (Real.cos (a + (n * (2 * Real.pi)) * u) - Real.cos (a + (m * (2 * Real.pi)) * u)) ^ 2 =
      1 + (1/2 : ℝ) * Real.cos (2*a + (((2*n : ℤ) : ℝ) * (2*Real.pi))*u) +
      (1/2 : ℝ) * Real.cos (2*a + (((2*m : ℤ) : ℝ) * (2*Real.pi))*u) -
      Real.cos (0 + (((n-m : ℤ) : ℝ) * (2*Real.pi))*u) -
      Real.cos (2*a + (((n+m : ℤ) : ℝ) * (2*Real.pi))*u) := by
    push_cast
    rw [show 2*a + 2*(n:ℝ)*(2*Real.pi)*u = 2*(a + n*(2*Real.pi)*u) by ring,
      show 2*a + 2*(m:ℝ)*(2*Real.pi)*u = 2*(a + m*(2*Real.pi)*u) by ring,
      show 0 + ((n:ℝ)-m)*(2*Real.pi)*u = (a + n*(2*Real.pi)*u) - (a + m*(2*Real.pi)*u) by ring,
      show 2*a + ((n:ℝ)+m)*(2*Real.pi)*u = (a + n*(2*Real.pi)*u) + (a + m*(2*Real.pi)*u) by ring]
    let b := a + (n : ℝ)*(2*Real.pi)*u
    let c := a + (m : ℝ)*(2*Real.pi)*u
    change (Real.cos b - Real.cos c)^2 = 1 + 1/2 * Real.cos (2*b) + 1/2 * Real.cos (2*c) - Real.cos (b-c) - Real.cos (b+c)
    rw [Real.cos_two_mul b, Real.cos_two_mul c, Real.cos_sub b c, Real.cos_add b c]
    ring
  simp_rw [he]
  have ci (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_sub (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_add (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_add (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_cos _ (by omega) _, int_cos _ (by omega) _, int_cos _ (by omega) _,
    int_cos _ (by omega) _, intervalIntegral.integral_const]
  norm_num

lemma dist_wave (n m : ℤ) (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) :
    dist (fw (n * (2 * Real.pi))) (fw (m * (2 * Real.pi))) = 1 := by
  let x : ℝ := n * (2 * Real.pi)
  let y : ℝ := m * (2 * Real.pi)
  let g := fw x - fw y
  have hg : (g : Sample → ℝ) =ᵐ[probability] fun w => wave x w - wave y w := by
    filter_upwards [Lp.coeFn_sub (fw x) (fw y), fw_ae x, fw_ae y] with w h hx hy
    simpa [g, hx, hy] using h
  have hsq : (fun w => inner ℝ (g w) (g w)) =ᵐ[probability]
      fun w => (wave x w - wave y w)^2 := by
    filter_upwards [hg] with w hw
    rw [hw, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hi : Integrable (fun w => (wave x w - wave y w)^2) probability :=
    (integrable_congr hsq).mp (L2.integrable_inner (𝕜 := ℝ) g g)
  have hnorm : ‖g‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hsq]
    unfold probability at *
    rw [integral_prod_symm _ hi]
    have hinner (θ : Real.Angle) :
        (∫ u, (wave x (u, θ) - wave y (u, θ)) ^ 2 ∂uniform) = 1 := by
      unfold uniform
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp_rw [wave_eq]
      exact diff_int n m hn hm hne θ.toReal
    simp_rw [hinner]
    simp
  rw [dist_eq_norm]
  change ‖g‖ = 1
  nlinarith [norm_nonneg g]

set_option maxHeartbeats 2000000 in
lemma no_cover (ε : ℝ≥0) (hε : ε ≤ 1 / 4) :
    Metric.externalCoveringNumber ε (range fw) = ⊤ := by
  let s : ℕ → Lp ℝ 2 probability := fun n => fw ((Int.cast (Int.ofNat (n+1)) : ℝ) * (2 * Real.pi))
  have hd (n m : ℕ) (hne : n ≠ m) : dist (s n) (s m) = 1 := by
    change dist (fw ((Int.cast (Int.ofNat (n+1)) : ℝ) * (2 * Real.pi)))
      (fw ((Int.cast (Int.ofNat (m+1)) : ℝ) * (2 * Real.pi))) = 1
    apply dist_wave (Int.ofNat (n+1)) (Int.ofNat (m+1))
    · change 0 < ((n+1 : ℕ) : ℤ)
      omega
    · change 0 < ((m+1 : ℕ) : ℤ)
      omega
    · change ((n+1 : ℕ) : ℤ) ≠ ((m+1 : ℕ) : ℤ)
      omega
  have hinj : Function.Injective s := by
    intro n m h
    by_contra hne
    simpa [h] using hd n m hne
  have hs : range s ⊆ range fw := by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, rfl⟩
  have hsep : Metric.IsSeparated (↑(2 * ε) : ℝ≥0∞) (range s) := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
    have hnm : n ≠ m := fun h => hne (congrArg s h)
    rw [edist_dist, hd n m hnm]
    have h2 : 2 * ε ≤ (1/2 : ℝ≥0) := by
      calc
        2 * ε ≤ 2 * (1/4) := by gcongr
        _ = _ := by norm_num
    have h3 : (↑(2 * ε) : ℝ≥0∞) ≤ ↑(1/2 : ℝ≥0) := ENNReal.coe_le_coe.mpr h2
    exact h3.trans_lt (by norm_num)
  have hh : (range s).encard ≤ Metric.packingNumber (2 * ε) (range fw) :=
    Metric.IsSeparated.encard_le_packingNumber hs hsep
  rw [Set.encard_eq_top_iff.mpr (infinite_range_of_injective hinj)] at hh
  exact top_unique (hh.trans (Metric.packingNumber_two_mul_le_externalCoveringNumber _ _))


end OMA.P_mo_392912

open OMA.P_mo_392912

theorem OMA.solution : type_of% @OMA.S_mo_392912.main := by
  exact ⟨wave, fw, wave_cont, wave_bound, fun x => (law x).trans (law 0).symm,
    fw_ae, modulus_bound, no_cover⟩
