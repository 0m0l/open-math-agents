import OMAStatements.S_mo_260186


open Set MeasureTheory OMA.S_mo_260186

-- The symmetric three-point mixture used in #157620.
private noncomputable def mix (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • .dirac 0 + ENNReal.ofReal (t / 2) • .dirac 1 +
    ENNReal.ofReal (t / 2) • .dirac (-1)

private lemma mix_int (g : ℝ → ℝ) (t : ℝ) : Integrable g (mix t) := by
  unfold mix
  repeat' apply Integrable.add_measure
  all_goals exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma mix_eval (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∫ x, g x ∂mix t = (1 - t) * g 0 + t / 2 * g 1 + t / 2 * g (-1) := by
  have hD (x : ℝ) (c : ℝ) : Integrable g (ENNReal.ofReal c • .dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold mix
  rw [integral_add_measure ((hD 0 _).add_measure (hD 1 _)) (hD (-1) _),
    integral_add_measure (hD 0 _) (hD 1 _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht'),
    ENNReal.toReal_ofReal (show 0 ≤ t / 2 by positivity)]

theorem OMA.solution : type_of% @OMA.S_mo_260186.main := by
  intro C δ hC hδ
  obtain ⟨t, ht, htδ⟩ := exists_between (lt_min hδ zero_lt_one)
  have ht' := (lt_min_iff.mp htδ).2.le
  let a := Real.sqrt (C / t)
  let f (x : ℝ) := a * x
  let P := Measure.dirac (0 : ℝ)
  have hP : testExpectation P f = 0 := by simp [testExpectation, P, f]
  have hQ : testExpectation (mix t) f = 0 := by
    rw [testExpectation, mix_eval f ht.le ht']; dsimp [f]; ring
  -- The integral formula also computes event probabilities.
  have hprob : IsProbabilityMeasure (mix t) := by
    apply isProbabilityMeasure_iff_real.mpr
    rw [← integral_indicator_one MeasurableSet.univ, mix_eval _ ht.le ht']
    simp
    ring
  have htv : probabilityTV P (mix t) < δ := by
    refine lt_of_le_of_lt ?_ (lt_min_iff.mp htδ).1
    unfold probabilityTV
    refine csSup_le ⟨0, ∅, .empty, by simp⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [← integral_indicator_one hs, ← integral_indicator_one hs, mix_eval _ ht.le ht']
    simp only [P, integral_dirac, Set.indicator, Pi.one_apply, abs_le]
    split_ifs <;> constructor <;> linarith
  refine ⟨P, mix t, f, inferInstance, hprob, continuous_const.mul continuous_id,
    integrable_dirac (by simp), mix_int f t, integrable_dirac (by simp),
    mix_int (fun x => (f x) ^ 2) t, hP.trans hQ.symm, by simp [testVariance, hP, P, f], ?_, htv⟩
  rw [testVariance, hQ, mix_eval _ ht.le ht']
  simp [f, a, Real.sq_sqrt (div_nonneg hC.le ht.le)]
  field_simp
  ring
