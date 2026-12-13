import OMAStatements.S_mo_35343

open OMA.S_mo_35343

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_35343.main) := by
  rintro ⟨F, hF⟩
  let one : Mult := ⟨fun _ => 1, measurable_const, 1, ae_of_all _ (fun t => by simp)⟩
  have hns : ¬ Strong (pure one) := by
    intro h
    have h1 := h (fun _ => 1) (integrable_const _) (ae_of_all _ (fun t => by simp))
    have h2 := tendsto_nhds_unique (tendsto_pure_nhds _ one) h1
    simp [one, μ, Measure.real] at h2
  have hnstr : ¬ Strict F (pure one) := fun h => hns ((hF _).2 h)
  simp only [Strict, not_forall, eventually_pure] at hnstr
  obtain ⟨a, ha, ε, hε, hnot⟩ := hnstr
  set E : Set ℝ := {t | ε < ‖a.val t‖} with hEdef
  have hEm : MeasurableSet E := measurableSet_lt measurable_const a.2.1.norm
  have hE : μ E ≠ 0 := by
    intro h0
    apply hnot
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) h0
    simp only [mem_setOf_eq, not_le, one] at ht
    simpa [hEdef] using ht
  let I : ℕ → ℤ → Set ℝ := fun n k => Icc ((k : ℝ) / (n + 1)) (((k : ℝ) + 1) / (n + 1))
  have hpig : ∀ n : ℕ, ∃ k : ℤ, μ (E ∩ I n k) ≠ 0 := by
    intro n
    by_contra h
    push_neg at h
    apply hE
    refine measure_mono_null (fun t ht => ?_) (measure_iUnion_null h)
    have hn : (0 : ℝ) < n + 1 := by positivity
    refine mem_iUnion.2 ⟨⌊t * (n + 1)⌋, ht, ?_, ?_⟩
    · rw [div_le_iff₀ hn]; exact Int.floor_le _
    · rw [le_div_iff₀ hn]; exact (Int.lt_floor_add_one _).le
  choose k hk using hpig
  let S : ℕ → Set ℝ := fun n => E ∩ I n (k n)
  have hSm : ∀ n, MeasurableSet (S n) := fun n => hEm.inter measurableSet_Icc
  have hSle : ∀ n, μ (S n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    calc μ (S n) ≤ μ (I n (k n)) := measure_mono inter_subset_right
      _ ≤ volume (I n (k n)) := Measure.le_iff'.1 Measure.restrict_le_self _
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        simp only [I, Real.volume_Icc]
        congr 1
        ring
  set M : ℝ := 2 / ε with hM
  have hMpos : 0 < M := by positivity
  let g : ℕ → Mult := fun n => ⟨(S n).indicator (fun _ => (M : ℂ)),
    measurable_const.indicator (hSm n), M, ae_of_all _ (fun t => by
      refine (norm_indicator_le_norm_self _ _).trans ?_
      simp [Complex.norm_real, abs_of_pos hMpos])⟩
  have hstrong : Strong (map g atTop) := by
    intro w hw hw0
    rw [tendsto_map'_iff]
    have heq : ∀ n, (fun f : Mult => ∫ t, w t * ‖f.val t‖ ^ 2 ∂μ) (g n)
        = ∫ t in S n, M ^ 2 * w t ∂μ := by
      intro n
      simp only
      rw [← integral_indicator (hSm n)]
      congr 1
      funext t
      by_cases ht : t ∈ S n
      · simp [g, ht, Complex.norm_real, abs_of_pos hMpos]; ring
      · simp [g, ht]
    have hmeas : Tendsto (μ ∘ S) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n => zero_le) hSle
    have := (hw.const_mul (M ^ 2)).tendsto_setIntegral_nhds_zero hmeas
    exact this.congr (fun n => (heq n).symm)
  have hstr := (hF _).1 hstrong a ha 1 one_pos
  rw [eventually_map] at hstr
  obtain ⟨n, hn⟩ := hstr.exists
  apply hk n
  rw [ae_iff] at hn
  refine measure_mono_null (fun t ht => ?_) hn
  have htE : ε < ‖a.val t‖ := ht.1
  simp only [mem_setOf_eq, not_le]
  have hg : (g n).val t = (M : ℂ) := by
    show (S n).indicator (fun _ => (M : ℂ)) t = _
    exact indicator_of_mem ht _
  rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  calc (1 : ℝ) < ε * M := by rw [hM, mul_div_cancel₀ _ hε.ne']; norm_num
    _ ≤ ‖a.val t‖ * M := by gcongr
