import OMAStatements.S_mo_277478

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_277478.main := by
  classical
  intro n hn μ hμ
  let S : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i
  have hS : Measurable S := by unfold S; fun_prop
  let G := fun x : Fin n → ℝ => (S x, x)
  have hg : Measurable G := hS.prodMk measurable_id
  let ν := μ.map G
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hg.aemeasurable
  have fst : ν.fst = μ.map S := by
    change (μ.map G).map Prod.fst = _
    rw [Measure.map_map measurable_fst hg]
    rfl
  obtain ⟨r, hr, law⟩ := ν.condKernel.exists_measurable_map_eq_unitInterval
  let C := projIcc (0 : ℝ) 1 zero_le_one
  have hc : Measurable C := continuous_projIcc.measurable
  let U := (volume : Measure ℝ).restrict (Icc 0 1)
  have hu : U.map C = (volume : Measure (Icc (0 : ℝ) 1)) := by
    have h : C ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) = id := by
      funext x
      exact projIcc_val zero_le_one x
    unfold U
    rw [← (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)).map_coe_volume,
      Measure.map_map hc measurable_subtype_coe, h, Measure.map_id]
  let T : ℝ × ℝ → ℝ × (Fin n → ℝ) := fun p => (p.1, r p.1 (C p.2))
  have ht : Measurable T :=
    measurable_fst.prodMk (hr.comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  have jt : ((μ.map S).prod U).map T = ν := by
    rw [← fst]
    refine Eq.trans ?_ (ν.disintegrate ν.condKernel)
    ext s hs
    rw [Measure.map_apply ht hs, Measure.prod_apply (ht hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro y
    have hr' : Measurable (r y) := hr.comp measurable_prodMk_left
    have hy : U.map (r y ∘ C) = ν.condKernel y := by
      rw [← Measure.map_map hr' hc, hu, law]
    rw [← hy, Measure.map_apply (hr'.comp hc) (measurable_prodMk_left hs)]
    rfl
  -- Correct the first coordinate everywhere, fixing every point on the graph.
  let j : Fin n := ⟨0, hn⟩
  let F : ℝ × (Fin n → ℝ) → Fin n → ℝ :=
    fun p i => p.2 i + if i = j then p.1 - S p.2 else 0
  have hf : Measurable F := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i = j <;> simp only [F, h, if_true, if_false] <;> fun_prop
  have hfg : F ∘ G = id := by
    funext x i
    simp [F, G]
  refine ⟨fun y w => F (T (y, w)), hf.comp ht, ?_, ?_⟩
  · intro y w
    simp only [F, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change S (T (y, w)).2 + (y - S (T (y, w)).2) = y
    ring
  · change ((μ.map S).prod U).map (F ∘ T) = μ
    rw [← Measure.map_map hf ht, jt]
    change (μ.map G).map F = μ
    rw [Measure.map_map hf hg, hfg, Measure.map_id]
