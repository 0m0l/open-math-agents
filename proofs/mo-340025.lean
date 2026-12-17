import OMAStatements.S_mo_340025

open Set MeasureTheory ProbabilityTheory OMA.S_mo_340025
open scoped ENNReal

private abbrev tailMeasurable (A : Type) : MeasurableSpace (A × ℝ) where
  MeasurableSet' s := ∃ C : Set ℝ, C.Countable ∧
    ∀ a x y, x ∉ C → y ∉ C → ((a, x) ∈ s ↔ (a, y) ∈ s)
  measurableSet_empty := ⟨∅, countable_empty, by simp⟩
  measurableSet_compl := by
    rintro s ⟨C, hc, he⟩
    exact ⟨C, hc, fun a x y hx hy => not_congr (he a x y hx hy)⟩
  measurableSet_iUnion := by
    intro s hs
    choose C hc he using hs
    refine ⟨⋃ n, C n, countable_iUnion hc, ?_⟩
    intro a x y hx hy
    simp only [mem_iUnion, not_exists] at hx hy ⊢
    exact exists_congr fun n => he n a x y (hx n) (hy n)

private abbrev cc : MeasurableSpace ℝ where
  MeasurableSet' s := ∃ C : Set ℝ, C.Countable ∧
    ∀ x y, x ∉ C → y ∉ C → (x ∈ s ↔ y ∈ s)
  measurableSet_empty := ⟨∅, countable_empty, by simp⟩
  measurableSet_compl := by
    rintro s ⟨C, hc, he⟩
    exact ⟨C, hc, fun x y hx hy => not_congr (he x y hx hy)⟩
  measurableSet_iUnion := by
    intro s hs
    choose C hc he using hs
    refine ⟨⋃ n, C n, countable_iUnion hc, ?_⟩
    intro x y hx hy
    simp only [mem_iUnion, not_exists] at hx hy ⊢
    exact exists_congr fun n => he n x y (hx n) (hy n)

private theorem product_le_tail (A : Type) [MeasurableSpace A] :
    @Prod.instMeasurableSpace A ℝ _ cc ≤ tailMeasurable A := by
  let _ : MeasurableSpace ℝ := cc
  rw [← generateFrom_prod]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s, _, t, ht, rfl⟩
  obtain ⟨C, hc, he⟩ := ht
  exact ⟨C, hc, fun a x y hx hy => and_congr_right (fun _ => he x y hx hy)⟩

theorem OMA.solution : type_of% @OMA.S_mo_340025.main := by
  constructor
  · intro A X _ _ _ ν μ _ _ hac
    refine ⟨fun p => (ν.rnDeriv μ p.1 p.2).toReal,
      (Kernel.measurable_rnDeriv ν μ).ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_⟩
    intro a s hs
    rw [← Kernel.setLIntegral_rnDeriv (hac a) hs]
    apply setLIntegral_congr_fun_ae hs
    filter_upwards [Kernel.rnDeriv_ne_top ν μ (a := a)] with x hx _
    rw [ENNReal.ofReal_toReal hx]
  · let A := ℝ × ℝ
    let _ : MeasurableSpace A := ⊤
    let _ : MeasurableSpace ℝ := cc
    let _ : MeasurableSingletonClass ℝ := ⟨fun x =>
      ⟨{x}, countable_singleton x, fun _ _ h₁ h₂ => iff_of_false h₁ h₂⟩⟩
    let ν : Kernel A ℝ := ⟨fun p => Measure.dirac p.1, by
      intro s _
      trivial⟩
    let μ : Kernel A ℝ := ⟨fun p => (1 / 2 : ℝ≥0∞) • (Measure.dirac p.1 + Measure.dirac p.2),
      by intro s _; trivial⟩
    refine ⟨A, ℝ, inferInstance, cc, ν, μ, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))⟩
    · refine ⟨fun p => ⟨?_⟩⟩
      change ((1 / 2 : ℝ≥0∞) • (Measure.dirac p.1 + Measure.dirac p.2)) univ = 1
      rw [Measure.smul_apply, Measure.add_apply]
      norm_num
      exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
    · intro p s hs
      change ((1 / 2 : ℝ≥0∞) • (Measure.dirac p.1 + Measure.dirac p.2)) s = 0 at hs
      rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero, add_eq_zero] at hs
      exact hs.resolve_left (by norm_num) |>.1
    · rintro ⟨f, hf, hfg, h⟩
      have ht : MeasurableSet {p : A × ℝ | f p > 1} := measurableSet_lt measurable_const hf
      obtain ⟨C, hc, he⟩ := product_le_tail A _ ht
      have outside (D : Set ℝ) (hd : D.Countable) : ∃ a, a ∉ D := by
        by_contra! hh
        exact not_countable_univ (hd.mono fun a _ => hh a)
      obtain ⟨a, ha⟩ := outside C hc
      obtain ⟨b, hb⟩ := outside (insert a C) (hc.insert a)
      have hba : b ≠ a := fun eq => hb (eq ▸ mem_insert a C)
      have hbC : b ∉ C := fun hm => hb (mem_insert_of_mem a hm)
      have hval (x : ℝ) (hz : x = a ∨ x = b) :
          μ (a, b) {x} = (1 / 2 : ℝ≥0∞) := by
        change ((1 / 2 : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)) {x} = _
        rw [Measure.smul_apply, Measure.add_apply]
        rcases hz with rfl | rfl <;> simp [hba, Ne.symm hba]
      have h₁ := h (a, b) {a} (measurableSet_singleton _)
      have h₂ := h (a, b) {b} (measurableSet_singleton _)
      rw [lintegral_singleton, hval a (Or.inl rfl)] at h₁
      rw [lintegral_singleton, hval b (Or.inr rfl)] at h₂
      change ENNReal.ofReal (f ((a, b), a)) * (1 / 2) = Measure.dirac a {a} at h₁
      change ENNReal.ofReal (f ((a, b), b)) * (1 / 2) = Measure.dirac a {b} at h₂
      rw [Measure.dirac_apply, indicator_of_mem (mem_singleton _)] at h₁
      rw [Measure.dirac_apply, indicator_of_notMem (by simpa [eq_comm] using hba)] at h₂
      have ha' := congrArg ENNReal.toReal h₁
      have hb' := congrArg ENNReal.toReal h₂
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hfg _)] at ha' hb'
      have ham : ((a, b), a) ∈ {p : A × ℝ | f p > 1} := by
        change 1 < f ((a, b), a)
        linarith
      have hbm := (he (a, b) a b ha hbC).mp ham
      change 1 < f ((a, b), b) at hbm
      linarith
