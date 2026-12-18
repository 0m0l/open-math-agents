import OMAStatements.S_mo_363061
open OMA.S_mo_363061
open MeasureTheory
namespace OMAAux_S_mo_363061
open scoped ENNReal
theorem main_aux : ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ (∃ K : Set ℂ, IsCompact K ∧ μ Kᶜ = 0) ∧
    (∀ z : ℂ, μ {z} = 0) ∧
    0 < μ {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂μ = ⊤}  := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = Real.exp (-(4:ℝ)^(k+1)) := ⟨_, fun _ => rfl⟩
  have hapos : ∀ k, 0 < a k := fun k => by rw [ha]; exact Real.exp_pos _
  have hstep : ∀ m, a (m+1) ≤ a m * (1/4) := by
    intro m
    have h1 : a (m+1) = a m * Real.exp (-(3 * (4:ℝ)^(m+1))) := by
      rw [ha, ha, ← Real.exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (hapos m).le
    rw [Real.exp_neg]
    have h2 : (4:ℝ) ≤ Real.exp (3 * (4:ℝ)^(m+1)) := by
      have h3 : (4:ℝ) ≤ (4:ℝ)^(m+1) := le_self_pow₀ (by norm_num) (by omega)
      have := Real.add_one_le_exp (3 * (4:ℝ)^(m+1))
      linarith
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  have hgeo : ∀ n k, a (k+n) ≤ a n * (1/4)^k := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (k+n)
      rw [show k+1+n = k+n+1 by ring, pow_succ]
      nlinarith
  have hsa : ∀ n, Summable (fun k => a (k+n)) := fun n =>
    Summable.of_nonneg_of_le (fun k => (hapos _).le) (hgeo n)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hsum : Summable a := by simpa using hsa 0
  obtain ⟨t, ht⟩ : ∃ t : (ℕ → Bool) → ℕ → ℝ, ∀ ε k, t ε k = if ε k then a k else 0 := ⟨_, fun _ _ => rfl⟩
  have htb : ∀ ε k, ‖t ε k‖ ≤ a k := by
    intro ε k
    rw [ht]; split_ifs
    · rw [Real.norm_of_nonneg (hapos k).le]
    · rw [norm_zero]; exact (hapos k).le
  have hts : ∀ ε, Summable (t ε) := fun ε => Summable.of_norm_bounded hsum (htb ε)
  obtain ⟨f, hf⟩ : ∃ f : (ℕ → Bool) → ℝ, ∀ ε, f ε = ∑' k, t ε k := ⟨_, fun _ => rfl⟩
  have hfc : Continuous f := by
    rw [funext hf]
    refine continuous_tsum (fun k => ?_) hsum (fun k ε => htb ε k)
    simp only [ht]
    exact (continuous_of_discreteTopology (f := fun b : Bool => if b then a k else 0)).comp (continuous_apply k)
  have hdiff : ∀ ε ε' n, (∀ k < n, ε k = ε' k) → f ε - f ε' = ∑' k, (t ε (k+n) - t ε' (k+n)) := by
    intro ε ε' n h
    have hs := (hts ε).sub (hts ε')
    rw [hf, hf, ← (hts ε).tsum_sub (hts ε'), ← hs.sum_add_tsum_nat_add n]
    rw [Finset.sum_eq_zero, zero_add]
    intro k hk
    rw [ht, ht, h k (Finset.mem_range.mp hk), sub_self]
  have htail : ∀ ε ε' n, ‖∑' k, (t ε (k+n) - t ε' (k+n))‖ ≤ a n * (4/3) := by
    intro ε ε' n
    have hg := (hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).mul_left (a n)
    have : a n * (1 - 1/4)⁻¹ = a n * (4/3) := by norm_num
    rw [this] at hg
    refine tsum_of_norm_bounded hg (fun k => ?_)
    refine le_trans ?_ (hgeo n k)
    rw [ht, ht, Real.norm_eq_abs, abs_le]
    have := (hapos (k+n)).le
    split_ifs <;> constructor <;> linarith
  have hinj : Function.Injective f := by
    intro ε ε' h
    by_contra hne
    have hex : ∃ n, ε n ≠ ε' n := Function.ne_iff.mp hne
    obtain ⟨n, hn, hlt⟩ : ∃ n, ε n ≠ ε' n ∧ ∀ k < n, ε k = ε' k :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
    have h1 := hdiff ε ε' n hlt
    rw [h, sub_self] at h1
    have hs : Summable (fun k => t ε (k+n) - t ε' (k+n)) :=
      (summable_nat_add_iff n).mpr ((hts ε).sub (hts ε'))
    rw [hs.tsum_eq_zero_add] at h1
    have e : (fun k => t ε (k+1+n) - t ε' (k+1+n)) = (fun k => t ε (k+(n+1)) - t ε' (k+(n+1))) := by
      funext k; rw [show k+1+n = k+(n+1) by ring]
    rw [e, zero_add] at h1
    have h2 := htail ε ε' (n+1)
    have h3 : |t ε n - t ε' n| = a n := by
      rw [ht, ht]
      cases hb : ε n <;> cases hb' : ε' n
      · exact absurd (hb.trans hb'.symm) hn
      · simp [abs_of_pos (hapos n)]
      · simp [abs_of_pos (hapos n)]
      · exact absurd (hb.trans hb'.symm) hn
    have h4 : t ε n - t ε' n = -(∑' k, (t ε (k+(n+1)) - t ε' (k+(n+1)))) := by linarith
    rw [h4, abs_neg, ← Real.norm_eq_abs] at h3
    have h5 := hstep n
    have := hapos n
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : Measure Bool, β = (PMF.uniformOfFintype Bool).toMeasure := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure β := by rw [hβ]; infer_instance
  have hβ1 : ∀ b, β {b} = 2⁻¹ := by
    intro b
    rw [hβ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
      Fintype.card_bool]
    norm_num
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (ℕ → Bool), ν = Measure.infinitePi (fun _ : ℕ => β) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hcyl : ∀ (ε : ℕ → Bool) (n : ℕ), ν (Set.pi (Finset.range n) (fun i => {ε i})) = (2⁻¹)^n := by
    intro ε n
    rw [hν, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
    simp only [hβ1, Finset.prod_const, Finset.card_range]
  have hatom : ∀ ε : ℕ → Bool, ν {ε} = 0 := by
    intro ε
    have h1 : ∀ n, ν {ε} ≤ (2⁻¹)^n := fun n => by
      rw [← hcyl ε n]
      exact measure_mono (by rw [Set.singleton_subset_iff]; exact fun i _ => rfl)
    have h2 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' h2 h1)
  obtain ⟨g, hg⟩ : ∃ g : (ℕ → Bool) → ℂ, ∀ ε, g ε = (f ε : ℂ) := ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by rw [funext hg]; exact Complex.continuous_ofReal.comp hfc
  have hginj : Function.Injective g := fun x y h => hinj (Complex.ofReal_injective (by rw [← hg, ← hg, h]))
  have hgm := hgc.measurable
  haveI : IsProbabilityMeasure (ν.map g) := Measure.isProbabilityMeasure_map hgm.aemeasurable
  have hK : IsCompact (Set.range g) := isCompact_range hgc
  refine ⟨ν.map g, inferInstance, ⟨Set.range g, hK, ?_⟩, ?_, ?_⟩
  · rw [Measure.map_apply hgm hK.isClosed.measurableSet.compl]
    have : g ⁻¹' (Set.range g)ᶜ = ∅ := by
      ext x; simp
    rw [this, measure_empty]
  · intro z
    rw [Measure.map_apply hgm (measurableSet_singleton z)]
    rcases (Set.subsingleton_singleton.preimage hginj).eq_empty_or_singleton with h | ⟨x, h⟩
    · rw [h, measure_empty]
    · rw [h, hatom]
  · have hpot : ∀ ε, ∫⁻ w, ENNReal.ofReal (-Real.log ‖g ε - w‖) ∂(ν.map g) = ⊤ := by
      intro ε
      have hm : Measurable (fun w : ℂ => ENNReal.ofReal (-Real.log ‖g ε - w‖)) :=
        ((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg).ennreal_ofReal
      rw [lintegral_map hm hgm]
      have hbig : ∀ n : ℕ, (2:ℝ≥0∞)^n ≤ ∫⁻ x, ENNReal.ofReal (-Real.log ‖g ε - g x‖) ∂ν := by
        intro n
        obtain ⟨C, hC⟩ : ∃ C : Set (ℕ → Bool), C = Set.pi (Finset.range n) (fun i => {ε i}) := ⟨_, rfl⟩
        have hCm : MeasurableSet C := by
          rw [hC]; exact MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => measurableSet_singleton _)
        have hD : ν (C \ {ε}) = (2⁻¹)^n := by
          rw [measure_sdiff_null (hatom ε), hC, hcyl]
        have hlow : ∀ x ∈ C \ {ε}, (4:ℝ≥0∞)^n ≤ ENNReal.ofReal (-Real.log ‖g ε - g x‖) := by
          intro x hx
          have hagree : ∀ k < n, ε k = x k := by
            intro k hk
            have := hx.1
            rw [hC] at this
            exact (this k (Finset.mem_coe.mpr (Finset.mem_range.mpr hk))).symm
          have hne : g ε - g x ≠ 0 := sub_ne_zero.mpr (fun h => hx.2 (hginj h).symm)
          have hpos : 0 < ‖g ε - g x‖ := norm_pos_iff.mpr hne
          have hle : ‖g ε - g x‖ ≤ a n * (4/3) := by
            rw [hg, hg, ← Complex.ofReal_sub, Complex.norm_real, hdiff ε x n hagree]
            exact htail ε x n
          have h1 : Real.log ‖g ε - g x‖ ≤ Real.log (4/3) - (4:ℝ)^(n+1) := by
            refine (Real.log_le_log hpos hle).trans (le_of_eq ?_)
            rw [Real.log_mul (hapos n).ne' (by norm_num), ha, Real.log_exp]; ring
          have h2 : Real.log (4/3) ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (x := 4/3) (by norm_num); linarith
          have h3 : (4:ℝ)^n ≤ -Real.log ‖g ε - g x‖ := by
            have h4 : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
            rw [pow_succ] at h1
            linarith
          have := ENNReal.ofReal_le_ofReal h3
          rwa [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at this
        calc (2:ℝ≥0∞)^n = 4^n * (2⁻¹)^n := by
              rw [← mul_pow]; congr 1
              rw [show (4:ℝ≥0∞) = 2*2 by norm_num, mul_assoc,
                ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
          _ = ∫⁻ _ in C \ {ε}, (4:ℝ≥0∞)^n ∂ν := by rw [setLIntegral_const, hD]
          _ ≤ ∫⁻ x in C \ {ε}, ENNReal.ofReal (-Real.log ‖g ε - g x‖) ∂ν :=
              setLIntegral_mono' (hCm.diff (measurableSet_singleton _)) hlow
          _ ≤ _ := setLIntegral_le_lintegral _ _
      exact top_le_iff.mp (le_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr (by norm_num)) hbig)
    have h1 : g ⁻¹' {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂(ν.map g) = ⊤} = Set.univ :=
      Set.eq_univ_of_forall hpot
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply hgm.aemeasurable _)
    rw [h1, measure_univ]
    exact one_pos
end OMAAux_S_mo_363061

theorem OMA.solution : type_of% @OMA.S_mo_363061.main := by exact @OMAAux_S_mo_363061.main_aux
