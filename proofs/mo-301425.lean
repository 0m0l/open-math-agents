import OMAStatements.S_mo_301425

namespace OMA.S_mo_301425

open Set
open scoped ENNReal NNReal

private theorem variation_compare_on {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (p : ℝ → E) (q : ℝ → F) (C : ℝ≥0) (s : Set ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (p x) (p y) ≤ (C : ℝ≥0∞) * edist (q x) (q y)) :
    eVariationOn p s ≤ (C : ℝ≥0∞) * eVariationOn q s := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  calc
    (∑ i ∈ Finset.range n, edist (p (u (i + 1))) (p (u i))) ≤
        ∑ i ∈ Finset.range n, (C : ℝ≥0∞) * edist (q (u (i + 1))) (q (u i)) :=
      Finset.sum_le_sum (fun i _ => h _ (hus _) _ (hus _))
    _ = (C : ℝ≥0∞) * ∑ i ∈ Finset.range n, edist (q (u (i + 1))) (q (u i)) := by
      rw [Finset.mul_sum]
    _ ≤ (C : ℝ≥0∞) * eVariationOn q s := by grw [eVariationOn.sum_le hu hus]

/-- Add the locally valid chord comparisons along a subordinate partition of the interval. -/
theorem local_variation_le {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (p : ℝ → E) (q : ℝ → F) (C : ℝ≥0)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ∩ U, ∀ y ∈ Icc (0 : ℝ) 1 ∩ U,
        edist (p x) (p y) ≤ (C : ℝ≥0∞) * edist (q x) (q y)) :
    eVariationOn p (Icc (0 : ℝ) 1) ≤ (C : ℝ≥0∞) * eVariationOn q (Icc (0 : ℝ) 1) := by
  let J := Icc (0 : ℝ) 1
  choose U hU hmem hcmp using fun t : J => hloc t t.property
  let cover (t : J) : Set J := Subtype.val ⁻¹' U t
  obtain ⟨T,hzero,hmono,⟨m,hm⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (a := (0:ℝ)) (b := 1) zero_le_one (c := cover)
    (fun i => (hU i).preimage continuous_subtype_val)
    (fun t _ => mem_iUnion.mpr ⟨t,hmem t⟩)
  let r (i : ℕ) : ℝ := T i
  have hr : Monotone r := fun _ _ h => hmono h
  have hp := eVariationOn.sum' p (n := m) hr
  have hq := eVariationOn.sum' q (n := m) hr
  rw [show r 0 = 0 from hzero, show r m = 1 from hm _ le_rfl] at hp hq
  rw [← hp, ← hq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨j,hj⟩ := hsub i
  have hpiece : Icc (r i) (r (i+1)) ⊆ J ∩ U j := by
    intro x hx
    have hxJ : x ∈ J := ⟨(T i).property.1.trans hx.1, hx.2.trans (T (i+1)).property.2⟩
    exact ⟨hxJ, hj (show (⟨x,hxJ⟩ : J) ∈ Icc (T i) (T (i+1)) from hx)⟩
  exact variation_compare_on p q C _ (fun x hx y hy => hcmp j x (hpiece hx) y (hpiece hy))

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Set E} {f : E → F} {J : E → E →L[ℝ] F} {a b : ℝ}

/-- A uniform upper bound on the derivative bounds each image chord. -/
theorem global_chord_upper (hM : Convex ℝ M)
    (hder : ∀ x ∈ M, HasFDerivWithinAt f (J x) M x)
    (hbound : ∀ x ∈ M, ‖J x‖ ≤ b) {y z : E} (hy : y ∈ M) (hz : z ∈ M) :
    dist (f y) (f z) ≤ b * dist y z := by
  simpa only [dist_eq_norm] using
    hM.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound hz hy

/-- On a sufficiently small convex neighborhood, chords lose at most ε from
the lower stretch bound of the derivative at the center. -/
theorem local_chord_lower (hM : Convex ℝ M)
    (hder : ∀ x ∈ M, HasFDerivWithinAt f (J x) M x)
    (hcont : ContinuousOn J M) (hlo : ∀ x ∈ M, ∀ v : E, a * ‖v‖ ≤ ‖J x v‖)
    {x : E} (hx : x ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ M ∩ U, ∀ z ∈ M ∩ U,
      (a - ε) * dist y z ≤ dist (f y) (f z) := by
  obtain ⟨r, hr, hclose⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) ε hε
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro y hy z hz
  have hconv := hM.inter (convex_ball x r)
  have hrest (t) (ht : t ∈ M ∩ Metric.ball x r) :
      HasFDerivWithinAt f (J t) (M ∩ Metric.ball x r) t :=
    (hder t ht.1).mono Set.inter_subset_left
  have hbound (t) (ht : t ∈ M ∩ Metric.ball x r) : ‖J t - J x‖ ≤ ε := by
    simpa only [← dist_eq_norm] using (hclose ht.1 ht.2).le
  have herr := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' hrest hbound hz hy
  have htri := norm_le_norm_add_norm_sub (f y-f z) (J x (y-z))
  simp only [dist_eq_norm]
  nlinarith [hlo x hx (y-z)]
end

/-- Uniform lower and upper stretch on a compact field of injective differentials. -/
theorem compact_stretch_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Set E} {J : E → E →L[ℝ] F} (hM : IsCompact M) (hJ : ContinuousOn J M)
    (hi : ∀ x ∈ M, Function.Injective (J x)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ M, ∀ v : E, a * ‖v‖ ≤ ‖J x v‖ ∧ ‖J x v‖ ≤ b * ‖v‖ := by
  let T := M ×ˢ Metric.sphere (0 : E) 1
  let u := fun p : E × E => ‖J p.1 p.2‖
  have hcompact : IsCompact T := hM.prod (isCompact_sphere _ _)
  have hju : ContinuousOn (fun p : E × E => J p.1) T :=
    hJ.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hcont : ContinuousOn u T := (hju.clm_apply continuous_snd.continuousOn).norm
  have hpos (p : E × E) (hp : p ∈ T) : 0 < u p := by
    apply norm_pos_iff.mpr
    intro h
    have hn : p.2 = 0 := hi p.1 hp.1 (h.trans (map_zero _).symm)
    have hnorm : ‖p.2‖ = 1 := by simpa using hp.2
    simp [hn] at hnorm
  have hunit (x : E) (hx : x ∈ M) (v : E) (hv : v ≠ 0) :
      (x, (‖v‖⁻¹ : ℝ) • v) ∈ T :=
    ⟨hx, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv⟩
  by_cases hne : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne hcont
    obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hne hcont
    refine ⟨u p, u q, hpos p hp, hpos q hq, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have hl : u p ≤ u (x, (‖v‖⁻¹ : ℝ) • v) := hmin (hunit x hx v hv)
    have hu : u (x, (‖v‖⁻¹ : ℝ) • v) ≤ u q := hmax (hunit x hx v hv)
    have he : u (x, (‖v‖⁻¹ : ℝ) • v) = ‖J x v‖ / ‖v‖ := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), div_eq_inv_mul]
    rw [he] at hl hu
    exact ⟨(le_div_iff₀ (norm_pos_iff.mpr hv)).mp hl, (div_le_iff₀ (norm_pos_iff.mpr hv)).mp hu⟩
  · refine ⟨1, 1, one_pos, one_pos, fun x hx v => ?_⟩
    have hv : v = 0 := by
      by_contra h
      exact hne ⟨_, hunit x hx v h⟩
    simp [hv]
open Set Filter Topology

private theorem lengths_from_stretches {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Set E} {f : E → F} {J : E → E →L[ℝ] F} {a b : ℝ}
    (hM : Convex ℝ M) (hder : ∀ x ∈ M, HasFDerivWithinAt f (J x) M x)
    (hJ : ContinuousOn J M) (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ x ∈ M, ∀ v : E, a * ‖v‖ ≤ ‖J x v‖ ∧ ‖J x v‖ ≤ b * ‖v‖) :
    ControlsLengths M f a b := by
  let B : ℝ≥0 := ⟨b,hb.le⟩
  have hLip : LipschitzOnWith B f M := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact global_chord_upper hM hder
      (fun u hu => (J u).opNorm_le_bound hb.le (fun v => (hbound u hu v).2)) hx hy
  have hlen (p : ℝ → E) (hp : CurveIn M p) :
      BoundedVariationOn (f ∘ p) timeInterval ∧
      a * arcLength p ≤ arcLength (f ∘ p) ∧ arcLength (f ∘ p) ≤ b * arcLength p := by
    obtain ⟨hcont,hmap,hfin⟩ := hp
    have hcomp := hLip.comp_boundedVariationOn hmap hfin
    have hupper := hLip.comp_eVariationOn_le hmap
    have hbr : (B : ℝ≥0∞) * eVariationOn p timeInterval ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
    have hreal := ENNReal.toReal_mono hbr hupper
    refine ⟨hcomp, ?_, ?_⟩
    · have hlower (c : ℝ) (hc : 0 < c) (hca : c < a) :
          c * arcLength p ≤ arcLength (f ∘ p) := by
        let C : ℝ≥0 := ⟨c⁻¹,inv_nonneg.mpr hc.le⟩
        have hv : eVariationOn p timeInterval ≤ (C : ℝ≥0∞) * eVariationOn (f ∘ p) timeInterval := by
          apply local_variation_le
          intro t ht
          obtain ⟨U,hU,hx,hu⟩ := local_chord_lower hM hder hJ (fun y hy v => (hbound y hy v).1)
            (hmap ht) (sub_pos.mpr hca)
          obtain ⟨V,hV,htV,hVU⟩ := mem_nhdsWithin.mp ((hcont t ht).preimage_mem_nhdsWithin (hU.mem_nhds hx))
          refine ⟨V,hV,htV,?_⟩
          intro x hx y hy
          have hxy := hu (p x) ⟨hmap hx.1, hVU ⟨hx.2,hx.1⟩⟩ (p y) ⟨hmap hy.1,hVU ⟨hy.2,hy.1⟩⟩
          have hr : dist (p x) (p y) ≤ c⁻¹ * dist (f (p x)) (f (p y)) :=
            (le_inv_mul_iff₀ hc).mpr (by simpa only [sub_sub_cancel] using hxy)
          rw [edist_dist, edist_dist]
          change ENNReal.ofReal (dist (p x) (p y)) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal (dist (f (p x)) (f (p y)))
          have he : (C : ℝ≥0∞) = ENNReal.ofReal c⁻¹ :=
            (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hc.le)).symm
          rw [he, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
          exact ENNReal.ofReal_le_ofReal hr
        have hv' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hcomp) hv
        apply (le_inv_mul_iff₀ hc).mp
        rw [ENNReal.toReal_mul] at hv'
        exact hv'
      by_contra! hbad
      let P := arcLength p
      let Q := arcLength (f ∘ p)
      have hP : 0 < P := by
        by_contra! h
        have hn : 0 ≤ P := ENNReal.toReal_nonneg
        have hq : 0 ≤ Q := ENNReal.toReal_nonneg
        change Q < a * P at hbad
        rw [le_antisymm h hn, mul_zero] at hbad
        linarith
      have hqa : Q/P < a := (div_lt_iff₀ hP).mpr (by simpa only [mul_comm] using hbad)
      obtain ⟨c,hc,hca⟩ := exists_between hqa
      have hq : 0 ≤ Q/P := div_nonneg ENNReal.toReal_nonneg hP.le
      exact (not_lt_of_ge (hlower c (hq.trans_lt hc) hca)) ((div_lt_iff₀ hP).mp hc)
    · rw [ENNReal.toReal_mul] at hreal
      exact hreal
  refine ⟨hlen, ?_⟩
  intro p q hp hq hqpos
  obtain ⟨_,hpl,hpu⟩ := hlen p hp
  obtain ⟨_,hql,hqu⟩ := hlen q hq
  have hq' := (mul_pos ha hqpos).trans_le hql
  have hp0 : 0 ≤ arcLength p := ENNReal.toReal_nonneg
  refine ⟨hq', ?_, ?_⟩
  · calc
      _ = (a * arcLength p) / (b * arcLength q) := by ring
      _ ≤ arcLength (f ∘ p) / arcLength (f ∘ q) :=
        div_le_div₀ ENNReal.toReal_nonneg hpl hq' hqu
  · calc
      _ ≤ (b * arcLength p) / (a * arcLength q) :=
        div_le_div₀ (mul_nonneg hb.le hp0) hpu (mul_pos ha hqpos) hql
      _ = _ := by ring

private theorem segment_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : eVariationOn (fun t : ℝ => t • v) timeInterval = ‖v‖₊ := by
  have hl : LipschitzWith ‖v‖₊ (fun t : ℝ => t • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
  apply le_antisymm
  · have h := hl.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ id timeInterval)
    simpa [timeInterval, eVariationOn_id_Icc] using h
  · have h := eVariationOn.edist_le (fun t : ℝ => t • v)
      (show (1 : ℝ) ∈ timeInterval by constructor <;> norm_num)
      (show (0 : ℝ) ∈ timeInterval by constructor <;> norm_num)
    simpa [enorm_eq_nnnorm] using h

private theorem segment_arcLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : arcLength (fun t : ℝ => t • v) = ‖v‖ := by
  simp [arcLength, segment_variation]

private theorem segment_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : CurveIn Set.univ (fun t : ℝ => t • v) :=
  ⟨(continuous_id.smul continuous_const).continuousOn, Set.mapsTo_univ _ _, by
    simp [BoundedVariationOn, segment_variation]⟩

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def planeStretch (a b : ℝ) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => (if i = 0 then b else a) * v i)
    map_add' := by intro v w; ext i; change _ * (v i + w i) = _; exact mul_add _ _ _
    map_smul' := by intro r v; ext i; change _ * (r * v i) = r * (_ * v i); ring }

private theorem planeStretch_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : Plane) :
    a * ‖v‖ ≤ ‖planeStretch a b v‖ ∧ ‖planeStretch a b v‖ ≤ b * ‖v‖ := by
  have hv : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hw : ‖planeStretch a b v‖ ^ 2 = (b * v 0) ^ 2 + (a * v 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hab' : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h₀ := mul_le_mul_of_nonneg_right hab' (sq_nonneg (v 0))
  have h₁ := mul_le_mul_of_nonneg_right hab' (sq_nonneg (v 1))
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, hv, hw]
    nlinarith
  · apply le_of_sq_le_sq _ (mul_nonneg (ha.le.trans hab) (norm_nonneg _))
    rw [mul_pow, hv, hw]
    nlinarith

private theorem affine_sharp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : AttainsBounds a b := by
  unfold AttainsBounds axisSegment
  let u : Plane := PiLp.single 2 0 (1 : ℝ)
  let v : Plane := PiLp.single 2 1 (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hTu : planeStretch a b u = b • u := by
    ext i
    change (if i = 0 then b else a) * u i = b * u i
    fin_cases i <;> simp [u]
  have hTv : planeStretch a b v = a • v := by
    ext i
    change (if i = 0 then b else a) * v i = a * v i
    fin_cases i <;> simp [v]
  refine ⟨planeStretch a b,
    planeStretch_bounds ha hab, segment_curve u, segment_curve v,
    (segment_arcLength u).trans hu, (segment_arcLength v).trans hv, ?_, ?_⟩
  · change arcLength (planeStretch a b ∘ (fun t : ℝ => t • u)) = b
    simp only [Function.comp_def, map_smul, hTu, segment_arcLength, norm_smul, hu,
      Real.norm_eq_abs, abs_of_pos (ha.trans_le hab), mul_one]
  · change arcLength (planeStretch a b ∘ (fun t : ℝ => t • v)) = a
    simp only [Function.comp_def, map_smul, hTv, segment_arcLength, norm_smul, hv,
      Real.norm_eq_abs, abs_of_pos ha, mul_one]

end OMA.S_mo_301425

open OMA.S_mo_301425

theorem OMA.solution : type_of% @OMA.S_mo_301425.main := by
  refine ⟨?_, fun a b ha hab => affine_sharp ha hab⟩
  intro n M f J hconv hder hcont
  refine ⟨fun a b ha hb h => lengths_from_stretches hconv hder hcont ha hb h, ?_⟩
  intro hcompact hinj
  obtain ⟨a, b, ha, hb, h⟩ := compact_stretch_bounds hcompact hcont hinj
  exact ⟨a, b, ha, hb, lengths_from_stretches hconv hder hcont ha hb h⟩
