import OMAStatements.S_mo_371521

/-!
Adapted from @joaonevess's proof #84243 and the question answered by
Anthony Quas (https://mathoverflow.net/a/371542). Average the capped jump
size first. Dominated convergence gives left isolation of the times where
this average exceeds a positive threshold.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace CadlagAux

open OMA.S_mo_371521

lemma measurable_eval {T : ℝ} (t : Time T) : Measurable (fun f : Path T => f.val t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma measurable_left {T : ℝ} (t : Time T) :
    Measurable (fun f : Path T => f.val.leftLim t) := by
  rcases eq_or_neBot (𝓝[<] t) with hb | hb
  · simpa only [leftLim_eq_of_eq_bot _ hb] using measurable_eval t
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (𝓝[<] t)
  refine measurable_of_tendsto_metrizable (fun n => measurable_eval (u n)) ?_
  exact tendsto_pi_nhds.mpr fun f =>
    (tendsto_leftLim_of_tendsto (f.property.2 t)).comp hu

lemma countable_bad {T : ℝ} (μ : Measure (Path T)) [IsProbabilityMeasure μ] :
    {t : Time T | μ {f : Path T | f.val.leftLim t = f.val t} ≠ 1}.Countable := by
  let J (t : Time T) (f : Path T) := min (dist (f.val.leftLim t) (f.val t)) 1
  let A (t : Time T) := ∫ f, J t f ∂μ
  have hm (t) : Measurable (J t) :=
    ((measurable_left t).dist (measurable_eval t)).min measurable_const
  have h0 (t) : 0 ≤ J t := fun _ => le_min dist_nonneg zero_le_one
  have hb (t) : ∀ᵐ f ∂μ, ‖J t f‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun f => by
      rw [Real.norm_of_nonneg (h0 t f)]
      exact min_le_right _ _
  have hlim (t : Time T) : Tendsto A (𝓝[<] t) (𝓝 0) := by
    have h (f : Path T) : Tendsto (fun s => J s f) (𝓝[<] t) (𝓝 0) := by
      have hl := tendsto_leftLim_of_tendsto (f.property.2 t)
      have hll := (continuousWithinAt_leftLim_Iic hl).mono Iio_subset_Iic_self
      simpa only [J, dist_self, min_eq_left zero_le_one] using
        (hll.tendsto.dist hl).min (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := J) (f := fun _ => (0 : ℝ))
        (fun _ => (1 : ℝ)) (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
        (Eventually.of_forall hb) (integrable_const _) (Eventually.of_forall h)
  let S (n : ℕ) := {t | 1 / (n + 1 : ℝ) < A t}
  have hc (n : ℕ) : (S n).Countable := by
    refine (countable_setOfPred_isolated_left_within (s := S n)).mono ?_
    intro t ht
    refine ⟨ht, ?_⟩
    have hev : ∀ᶠ s in 𝓝[<] t, A s < 1 / (n + 1 : ℝ) :=
      (hlim t).eventually (gt_mem_nhds (by positivity))
    rw [Set.inter_comm, nhdsWithin_inter', inf_principal_eq_bot]
    filter_upwards [hev] with s hs using not_lt_of_ge hs.le
  refine (Set.countable_iUnion hc).mono ?_
  intro t ht
  suffices hp : 0 < A t by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hi : Integrable (J t) μ := (integrable_const (1 : ℝ)).mono'
    (hm t).aestronglyMeasurable (hb t)
  refine lt_of_le_of_ne (integral_nonneg (h0 t)) fun hz => ht ?_
  have he := (integral_eq_zero_iff_of_nonneg (h0 t) hi).mp hz.symm
  refine Eq.trans (b := μ Set.univ) (measure_congr ?_) measure_univ
  filter_upwards [he] with f hf
  change min (dist (f.val.leftLim t) (f.val t)) 1 = 0 at hf
  change (f.val.leftLim t = f.val t) = True
  apply eq_true
  exact dist_eq_zero.mp (le_antisymm (le_of_not_gt fun hp =>
    (lt_min hp zero_lt_one).ne hf.symm) dist_nonneg)

end CadlagAux

open OMA.S_mo_371521 CadlagAux

theorem OMA.solution : type_of% @OMA.S_mo_371521.main := by
  intro T μ hμ
  let good : Set (Time T) := {t | μ {f : Path T | f.val.leftLim t = f.val t} = 1}
  change Dense good
  by_cases hT : 0 < T
  · let bad : Set ℝ := Subtype.val '' goodᶜ
    have hd : Dense badᶜ := Set.Countable.dense_compl (𝕜 := ℝ)
      ((countable_bad μ).image Subtype.val)
    have hsub : Ioo 0 T ∩ badᶜ ⊆ Subtype.val '' good := by
      rintro x ⟨hx, hxb⟩
      refine ⟨⟨x, ⟨hx.1.le, hx.2.le⟩⟩, ?_, rfl⟩
      by_contra h
      exact hxb ⟨_, h, rfl⟩
    have hclosure : Ioo 0 T ⊆ closure (Subtype.val '' good) :=
      (hd.open_subset_closure_inter isOpen_Ioo).trans (closure_mono hsub)
    have hInterval : Icc 0 T ⊆ closure (Subtype.val '' good) := by
      rw [← closure_Ioo hT.ne]
      exact closure_minimal hclosure isClosed_closure
    intro t
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hInterval t.property
  · intro t
    apply subset_closure
    have ht : IsBot t := by
      intro s
      change t.val ≤ s.val
      exact (t.property.2.trans (le_of_not_gt hT)).trans s.property.1
    change μ {f : Path T | f.val.leftLim t = f.val t} = 1
    simp [leftLim_eq_of_isBot ht]
