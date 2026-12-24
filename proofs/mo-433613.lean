import OMAStatements.S_mo_433613

open MeasureTheory ProbabilityTheory OMA.S_mo_433613

theorem OMA.solution : type_of% @OMA.S_mo_433613.main := by
  have hl : ∀ z : ℝ × ℝ, z ≠ 0 → LeadingLine z z := fun z hz =>
    ⟨hz, fun w => by nlinarith [sq_nonneg (z.1 * (z.1 * w.2 - z.2 * w.1)), sq_nonneg (z.2 * (z.1 * w.2 - z.2 * w.1))]⟩
  refine ⟨⟨by simp, by simp⟩, fun z hz => ⟨hl z hz, fun w hw => ?_⟩, fun σ hσ => ?_⟩
  · have hn : 0 < z.1^2 + z.2^2 := by
      by_contra h; exact hz (by ext <;> dsimp <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2])
    have hd : z.1 * w.2 - z.2 * w.1 = 0 :=
      sq_eq_zero_iff.mp <| (mul_eq_zero.mp <| le_antisymm (by nlinarith [hw.2 z]) (by positivity)).resolve_left hn.ne'
    let c := (z.1 * w.1 + z.2 * w.2) / (z.1^2 + z.2^2)
    have hc : w = (c * z.1, c * z.2) := by
      ext <;> dsimp [c] <;> field_simp
      · linear_combination -z.2 * hd
      · linear_combination z.1 * hd
    exact ⟨c, fun h => hw.1 (hc.trans (by simp [h])), hc⟩
  · let v : NNReal := ⟨σ^2, sq_nonneg σ⟩
    let g := gaussianReal 0 v
    let μ := g.prod g
    have : IsProbabilityMeasure g := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 v))
    have : NullSingletonClass g := nullSingletonClass_gaussianReal fun h => by
      have := congrArg (·.1) h; norm_num [v] at this; nlinarith
    let A := {z : ℝ × ℝ | z.1^2 < z.2^2}
    let B := {z : ℝ × ℝ | z.2^2 < z.1^2}
    let T := {z : ℝ × ℝ | z.1^2 = z.2^2}
    have hA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
    have hT0 : μ T = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
      have : ∀ x : ℝ, g {a | x^2 = a^2} = 0 := fun x =>
        measure_mono_null (fun y hy => sq_eq_sq_iff_eq_or_eq_neg.mp hy.symm)
          (measure_union_null (measure_singleton x) (measure_singleton (-x)))
      simp [this]
    have hAB : μ A = μ B := by
      have := congrArg (· A) (Measure.prod_swap (μ := g) (ν := g))
      rwa [Measure.map_apply measurable_swap hA, eq_comm] at this
    have hAc : μ Aᶜ = μ B := by
      refine le_antisymm ?_ (measure_mono fun _ => by dsimp [A, B]; exact not_lt_of_gt)
      refine (measure_mono fun z hz => ?_).trans ((measure_union_le B T).trans_eq (by rw [hT0, add_zero]))
      exact (lt_or_eq_of_le (by simpa [A] using hz)).imp id Eq.symm
    rw [show {z | LeadingLine z z ∧ z.1^2 < z.2^2} = A from
      Set.ext fun z => ⟨And.right, fun hz => ⟨hl z fun h => by simp [A, h] at hz, hz⟩⟩]
    exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 <| by
      simpa [hAc, ← hAB, ← two_mul] using measure_add_measure_compl hA (μ := μ)
