import OMAStatements.S_mo_492656

open OMA.S_mo_492656
open MeasureTheory Set Filter Topology Cardinal
open scoped NNReal unitInterval Cardinal

namespace OMA.P_mo_492656

lemma nonBorel : ∃ a : Set I, ¬ MeasurableSet a := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨b, hb, _, hbas⟩ := TopologicalSpace.exists_countable_basis I
  have hc : Cardinal.mk {s : Set I | MeasurableSet s} ≤ 𝔠 := by
    rw [BorelSpace.measurable_eq (α := I), hbas.borel_eq_generateFrom]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      (hb.le_aleph0.trans Cardinal.aleph0_le_continuum)
  have hd := Cardinal.mk_le_of_injective
    (f := fun s : Set I => (⟨s, h s⟩ : {s : Set I | MeasurableSet s}))
    (fun x y e => congrArg Subtype.val e)
  rw [Cardinal.mk_set, show Cardinal.mk I = 𝔠 from Cardinal.mk_Icc_real zero_lt_one] at hd
  exact (not_le_of_gt (Cardinal.cantor 𝔠)) (hd.trans hc)

end OMA.P_mo_492656

open OMA.P_mo_492656

theorem OMA.solution : type_of% @OMA.S_mo_492656.main := by
  classical
  obtain ⟨a, ha⟩ := nonBorel
  let g : I → ℝ := a.indicator fun _ => 1
  let η : ℝ≥0 → I → ℝ := fun t q => if t < 2 then (q : ℝ) else g q
  let θ : ℝ≥0 → I → ℝ := fun t q => if (t : ℝ) = (q : ℝ) then g q else 0
  let B : MeasurableSpace I := inferInstance
  have hcb : MeasurableSpace.comap (fun q : I => (q : ℝ)) (borel ℝ) = B :=
    unitInterval.measurableEmbedding_coe.comap_eq
  have hcoe : Measurable[B] (fun q : I => (q : ℝ)) :=
    unitInterval.measurableEmbedding_coe.measurable
  let τ : I → ℝ≥0 := unitInterval.toNNReal
  have hτ : Measurable[B] τ := unitInterval.toNNReal_continuous.measurable
  have hτle : ∀ q, τ q ≤ 1 := fun q => q.property.2
  have hobs : Measurable[B] (fun q : I => (τ q, fun _ : ℕ => (q : ℝ))) :=
    hτ.prodMk (measurable_pi_lambda _ fun _ => hcoe)
  let m : MeasurableSpace I := ⨆ t : ℝ≥0, MeasurableSpace.comap (η t) (borel ℝ)
  have heta : ∀ t, Measurable[m] (η t) := by
    intro t
    apply Measurable.of_comap_le
    exact le_iSup (fun j : ℝ≥0 => MeasurableSpace.comap (η j) (borel ℝ)) t
  have hη : ∀ t, StronglyMeasurable[m] (η t) := fun t => (heta t).stronglyMeasurable
  let f := Filtration.natural η hη
  have hearly : ∀ t : ℝ≥0, t < 2 → η t = fun q : I => (q : ℝ) := by
    intro t ht
    funext q
    simp [η, ht]
  have hzero : η 0 = fun q : I => (q : ℝ) := hearly 0 (by norm_num)
  have hc : MeasurableSpace.comap (η 0) (borel ℝ) = B := by
    rw [hzero]
    exact hcb
  have hbase : ∀ t, B ≤ f t := by
    intro t
    rw [← hc]
    change MeasurableSpace.comap (η 0) (borel ℝ) ≤ ⨆ j ≤ t, MeasurableSpace.comap (η j) (borel ℝ)
    exact le_iSup_of_le 0 (le_iSup_of_le (show (0 : ℝ≥0) ≤ t from zero_le) le_rfl)
  have hfil : f 1 ≤ B := by
    change (⨆ j ≤ (1 : ℝ≥0), MeasurableSpace.comap (η j) (borel ℝ)) ≤ _
    refine iSup₂_le fun j hj => ?_
    rw [hearly j (hj.trans_lt (by norm_num))]
    rw [hcb]
  have hgm : Measurable[m] g := by
    have h := heta 2
    simpa [η] using h
  have hqm : Measurable[m] (fun q : I => (q : ℝ)) := by
    simpa [hzero] using heta 0
  have hgn : ¬ Measurable[B] g := by
    intro hg
    apply ha
    have hp := hg (measurableSet_singleton (1 : ℝ))
    have he : a = g ⁻¹' {1} := by
      ext q
      by_cases hq : q ∈ a <;> simp [g, hq]
    rw [he]
    exact hp
  have hdiag : ∀ q, θ (τ q) q = g q := by intro q; simp [θ, τ]
  refine ⟨η, θ, hη, ?_, ?_, ?_, ?_, ?_⟩
  · intro q t
    by_cases ht : t < 2
    · apply (continuousWithinAt_const (s := Ici t) (x := t) (b := (q : ℝ))).congr_of_eventuallyEq_of_mem _ (le_refl t)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with u hu
      exact congrFun (hearly u hu) q
    · apply (continuousWithinAt_const (s := Ici t) (x := t) (b := g q)).congr_of_eventuallyEq_of_mem _ (le_refl t)
      filter_upwards [self_mem_nhdsWithin (a := t) (s := Ici t)] with u hu
      have h : ¬ u < 2 := not_lt_of_ge ((le_of_not_gt ht).trans hu)
      simp [η, h]
  · change Measurable[(borel ℝ≥0).prod m] (fun p : ℝ≥0 × I => if (p.1 : ℝ) = (p.2 : ℝ) then g p.2 else 0)
    rw [← BorelSpace.measurable_eq (α := ℝ≥0)]
    have hfst : Measurable[(NNReal.measurableSpace).prod m] (Prod.fst : ℝ≥0 × I → ℝ≥0) :=
      @measurable_fst ℝ≥0 I NNReal.measurableSpace m
    have hsnd : Measurable[NNReal.measurableSpace.prod m, m] (Prod.snd : ℝ≥0 × I → I) :=
      @measurable_snd ℝ≥0 I NNReal.measurableSpace m
    have hd : MeasurableSet[NNReal.measurableSpace.prod m] {p : ℝ≥0 × I | (p.1 : ℝ) = (p.2 : ℝ)} :=
      measurableSet_eq_fun (measurable_coe_nnreal_real.comp hfst) (hqm.comp hsnd)
    exact (hgm.comp hsnd).ite hd measurable_const
  · intro t
    have hs : MeasurableSet[B] {q : I | (t : ℝ) = (q : ℝ)} :=
      measurableSet_eq_fun measurable_const hcoe
    by_cases h : ∃ q : I, (t : ℝ) = (q : ℝ) ∧ q ∈ a
    · obtain ⟨q, hq, hqa⟩ := h
      have he : θ t = ({x : I | (t : ℝ) = (x : ℝ)}).indicator (fun _ => 1) := by
        funext x
        by_cases hx : (t : ℝ) = (x : ℝ)
        · have ex : x = q := Subtype.val_injective (hx.symm.trans hq)
          subst x
          simp [θ, g, hq, hqa]
        · simp [θ, hx]
      rw [he]
      exact measurable_const.indicator (hbase t _ hs)
    · have he : θ t = fun _ => 0 := by
        funext q
        by_cases hq : (t : ℝ) = (q : ℝ)
        · have hn : q ∉ a := fun hqa => h ⟨q, hq, hqa⟩
          simp [θ, g, hq, hn]
        · simp [θ, hq]
      rw [he]
      exact measurable_const
  · rintro ⟨r, F, hF, h⟩
    apply hgn
    have he : g = fun q : I => F (τ q, fun _ => (q : ℝ)) := by
      funext q
      have hh := h (τ q) 1 q (hτle q)
      rw [min_eq_left (hτle q), hdiag q] at hh
      simpa only [hearly _ ((min_le_right (r _) 1).trans_lt (by norm_num))] using hh
    rw [he]
    exact hF.comp hobs
  · intro hp
    apply hgn
    have hprod : Measurable[B, (Subtype.instMeasurableSpace.prod (f 1))]
      (fun q : I => ((⟨τ q, hτle q⟩ : Set.Iic (1 : ℝ≥0)), q)) :=
      hτ.subtype_mk.prodMk (measurable_id'' hfil)
    have hh := (hp 1).comp hprod
    simpa only [Function.comp_def, hdiag] using hh
