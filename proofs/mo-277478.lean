import OMAStatements.S_mo_277478

open OMA.S_mo_277478
open MeasureTheory ProbabilityTheory Set Function
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_277478.main := by
  classical
  intro n hn μ hμ
  let S : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i
  have hS : Measurable S := by dsimp [S]; fun_prop
  let ν := μ.map S
  let κ := condDistrib (id : (Fin n → ℝ) → (Fin n → ℝ)) S μ
  obtain ⟨g, hg, hgm⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  let J : ℝ × I → ℝ × (Fin n → ℝ) := fun p => (p.1, g p.1 p.2)
  have hJ : Measurable J := measurable_fst.prodMk hg
  have hdist : (ν.prod (volume : Measure I)).map J =
      μ.map (fun x => (S x, x)) := by
    change (ν.prod (volume : Measure I)).map J = μ.map (fun x => (S x, id x))
    rw [← compProd_map_condDistrib (X := S) (Y := id) (μ := μ) measurable_id.aemeasurable]
    change (ν.prod (volume : Measure I)).map J = ν.compProd κ
    ext t ht
    rw [Measure.map_apply hJ ht, Measure.prod_apply (hJ ht),
      Measure.compProd_apply ht]
    apply lintegral_congr
    intro a
    rw [← hgm a, Measure.map_apply hg.of_uncurry_left (measurable_prodMk_left ht)]
    rfl
  let j : Fin n := ⟨0, hn⟩
  let R : ℝ × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i => p.2 i + if i = j then p.1 - S p.2 else 0
  have hR : Measurable R := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i = j
    · simp only [R, hi, if_true]
      fun_prop
    · simp only [R, hi, if_false, add_zero]
      fun_prop
  have hsum (p : ℝ × (Fin n → ℝ)) : ∑ i, R p i = p.1 := by
    simp [R, Finset.sum_add_distrib, S]
  have hfix : R ∘ (fun x => (S x, x)) = id := by
    funext x i
    simp [R]
  let c : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hc : Measurable c := (continuous_projIcc).measurable
  let E : ℝ × I → ℝ × ℝ := Prod.map id Subtype.val
  have hE : Measurable E := measurable_id.prodMap measurable_subtype_coe
  let F : ℝ × ℝ → (Fin n → ℝ) := fun p => R (p.1, g p.1 (c p.2))
  have hF : Measurable F := hR.comp (measurable_fst.prodMk
    (hg.comp (measurable_fst.prodMk (hc.comp measurable_snd))))
  refine ⟨fun y w => F (y,w), hF, fun y w => hsum (y, g y (c w)), ?_⟩
  change (ν.prod (volume.restrict (Icc (0:ℝ) 1))).map F = μ
  have hprod : ν.prod (volume.restrict (Icc (0:ℝ) 1)) =
      (ν.prod (volume : Measure I)).map E := by
    rw [← unitInterval.measurePreserving_coe.map_eq, ← Measure.map_prod_map
      ν (volume : Measure I) measurable_id measurable_subtype_coe, Measure.map_id]
  have heq : F ∘ E = R ∘ J := by
    funext p
    simp [F, E, J, c, Set.projIcc_val]
  rw [hprod, Measure.map_map hF hE, heq, ← Measure.map_map hR hJ,
    hdist]
  change (μ.map (fun x => (S x, id x))).map R = μ
  rw [Measure.map_map hR (hS.prodMk measurable_id)]
  change μ.map (R ∘ (fun x => (S x, x))) = μ
  rw [hfix, Measure.map_id]
