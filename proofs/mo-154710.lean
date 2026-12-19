import OMAStatements.S_mo_154710

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  let Ω : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.exp (-2 * p.1)}
  let u : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp p.1
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (Real.continuous_exp.comp (continuous_const.mul continuous_fst))))
  have hu_memLp : MemLp u 2 (volume.restrict Ω) := by
    have hvol_lt : volume Ω < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hΩ_open.measurableSet]
      have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' Ω) =
          (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-2 * t))) x := by
        intro x
        by_cases hx : x ∈ Set.Ioi (0 : ℝ)
        · have hx' : 0 < x := hx
          have hpre : Prod.mk x ⁻¹' Ω = Set.Ioo 0 (Real.exp (-2 * x)) := by
            ext y; simp [Ω, hx']
          rw [hpre, Real.volume_Ioo, sub_zero, Set.indicator_of_mem hx]
        · have hx' : ¬ 0 < x := hx
          have hpre : Prod.mk x ⁻¹' Ω = ∅ := by
            ext y; simp [Ω, hx']
          rw [hpre, measure_empty, Set.indicator_of_notMem hx]
      simp_rw [hsec]
      rw [lintegral_indicator measurableSet_Ioi]
      have hint : IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
      simpa [HasFiniteIntegral, Real.enorm_eq_ofReal (le_of_lt (Real.exp_pos _))] using
        hint.hasFiniteIntegral
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hvol_lt.ne
    have hu_cont : Continuous u := continuous_snd.mul (Real.continuous_exp.comp continuous_fst)
    refine MemLp.of_bound hu_cont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with p hp
    rcases hp with ⟨hx, hy0, hylt⟩
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hy0 (Real.exp_pos _))]
    calc
      p.2 * Real.exp p.1 ≤ Real.exp (-2 * p.1) * Real.exp p.1 :=
        mul_le_mul_of_nonneg_right (le_of_lt hylt) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-p.1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  refine ⟨Ω, u, hΩ_open, ?_, ?_, hu_memLp, ?_, ?_⟩
  · -- IsConnected Ω
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 * Real.exp (-2 * p.1))
    have hΦ_cont : Continuous Φ :=
      continuous_fst.prodMk (continuous_snd.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
    have hS_conn : IsConnected ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioo (0 : ℝ) 1)) :=
      (isConnected_Ioi (a := (0 : ℝ))).prod (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))
    have hΩ_eq : Ω = Φ '' ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioo (0 : ℝ) 1)) := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hy0, hylt⟩
        refine ⟨(x, y * Real.exp (2 * x)), ⟨hx, mul_pos hy0 (Real.exp_pos _), ?_⟩, ?_⟩
        · have hmul : y * Real.exp (2 * x) < Real.exp (-2 * x) * Real.exp (2 * x) :=
            mul_lt_mul_of_pos_right hylt (Real.exp_pos _)
          rw [← Real.exp_add] at hmul
          simpa using hmul
        · ext
          · rfl
          · dsimp [Φ]
            rw [mul_assoc, ← Real.exp_add]
            simp
      · rintro ⟨⟨x', s⟩, ⟨hx', hs0, hs1⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        refine ⟨hx', mul_pos hs0 (Real.exp_pos _), ?_⟩
        simpa using mul_lt_mul_of_pos_right hs1 (Real.exp_pos (-2 * x'))
    rw [hΩ_eq]
    exact hS_conn.image Φ hΦ_cont.continuousOn
  · -- ContDiff u
    exact contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst)
  · -- MemLp (u_xx + u_yy) 2 (volume.restrict Ω)
    have hlap : (fun p : ℝ × ℝ =>
        iteratedDeriv 2 (fun t : ℝ => u (t, p.2)) p.1 +
        iteratedDeriv 2 (fun t : ℝ => u (p.1, t)) p.2) = u := by
      ext ⟨x, y⟩
      have hdx : deriv (fun t : ℝ => u (t, y)) = fun t : ℝ => u (t, y) := by
        ext t
        exact ((Real.hasDerivAt_exp t).const_mul y).deriv
      have hxx : iteratedDeriv 2 (fun t : ℝ => u (t, y)) x = u (x, y) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hdx, hdx]
      have hdy : deriv (fun t : ℝ => u (x, t)) = fun _ : ℝ => Real.exp x := by
        ext t
        simp [u]
      have hyy : iteratedDeriv 2 (fun t : ℝ => u (x, t)) y = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hdy, deriv_const]
      rw [hxx, hyy, add_zero]
    rw [hlap]
    exact hu_memLp
  · -- ¬ MemLp u_xy 2 (volume.restrict Ω)
    have hmix : (fun p : ℝ × ℝ =>
        deriv (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) p.1) p.2) =
        fun p : ℝ × ℝ => Real.exp p.1 := by
      ext ⟨x, y⟩
      have hinner : (fun t : ℝ => deriv (fun s : ℝ => u (s, t)) x) =
          fun t : ℝ => t * Real.exp x := by
        ext t
        exact ((Real.hasDerivAt_exp x).const_mul t).deriv
      rw [hinner]
      simp
    rw [hmix]
    intro hmem
    have hsq : Integrable (fun p : ℝ × ℝ => (Real.exp p.1) ^ 2) (volume.restrict Ω) :=
      hmem.integrable_sq
    have hfin : ∫⁻ p in Ω, ENNReal.ofReal ((Real.exp p.1) ^ 2) < ⊤ := by
      simpa [HasFiniteIntegral, Real.enorm_eq_ofReal (sq_nonneg _)] using hsq.hasFiniteIntegral
    have hmeas : Measurable (Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((Real.exp p.1) ^ 2))) :=
      (ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_fst).pow 2)).measurable.indicator
        hΩ_open.measurableSet
    have hcalc : ∫⁻ p in Ω, ENNReal.ofReal ((Real.exp p.1) ^ 2) = ⊤ := by
      rw [← lintegral_indicator hΩ_open.measurableSet, Measure.volume_eq_prod,
        lintegral_prod _ hmeas.aemeasurable]
      have hinner : ∀ x : ℝ,
          ∫⁻ y : ℝ, Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((Real.exp p.1) ^ 2)) (x, y) =
            (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ENNReal)) x := by
        intro x
        by_cases hx : x ∈ Set.Ioi (0 : ℝ)
        · have hx' : 0 < x := hx
          have heq : (fun y : ℝ => Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((Real.exp p.1) ^ 2)) (x, y)) =
              (Set.Ioo 0 (Real.exp (-2 * x))).indicator (fun _ => ENNReal.ofReal ((Real.exp x) ^ 2)) := by
            ext y
            by_cases hy : y ∈ Set.Ioo 0 (Real.exp (-2 * x))
            · have hmemΩ : (x, y) ∈ Ω := ⟨hx', hy.1, hy.2⟩
              rw [Set.indicator_of_mem hmemΩ, Set.indicator_of_mem hy]
            · have hnotΩ : (x, y) ∉ Ω := fun h => hy ⟨h.2.1, h.2.2⟩
              rw [Set.indicator_of_notMem hnotΩ, Set.indicator_of_notMem hy]
          rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            sub_zero, Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg _)]
          have hmul : (Real.exp x) ^ 2 * Real.exp (-2 * x) = 1 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]
            have : x + x + -2 * x = 0 := by ring
            rw [this, Real.exp_zero]
          rw [hmul, ENNReal.ofReal_one]
        · have hx' : ¬ 0 < x := hx
          have heq : (fun y : ℝ => Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((Real.exp p.1) ^ 2)) (x, y)) =
              fun _ => 0 := by
            ext y
            have hnotΩ : (x, y) ∉ Ω := fun h => hx' h.1
            rw [Set.indicator_of_notMem hnotΩ]
          rw [heq, lintegral_zero, Set.indicator_of_notMem hx]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul, Real.volume_Ioi]
    exact hfin.ne hcalc
