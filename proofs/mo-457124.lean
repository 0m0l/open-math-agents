import OMAStatements.S_mo_457124

namespace Mo457124

open MeasureTheory Set Filter
open scoped Topology ENNReal

abbrev Plane := ℝ × ℝ

lemma restrictCrossing {g : ℝ → ℝ} (hg : Continuous g) {a b l r : ℝ}
    (hab : a ≤ b) (hl : g a ≤ l) (hr : r ≤ g b) (hlr : l < r) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc c b, g c = l ∧ g d = r ∧
      ∀ t ∈ Icc c d, g t ∈ Icc l r := by
  let R := Icc a b ∩ g ⁻¹' {r}
  have hR : IsCompact R := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  have hRne : R.Nonempty := by
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hab hg.continuousOn ⟨hl.trans hlr.le, hr⟩
    exact ⟨t, ht, hgt⟩
  obtain ⟨d, hd, hmin⟩ := hR.exists_isMinOn hRne (f := id) continuous_id.continuousOn
  have hdr : g d = r := hd.2
  let L := Icc a d ∩ g ⁻¹' {l}
  have hL : IsCompact L := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  have hLne : L.Nonempty := by
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hd.1.1 hg.continuousOn
      (show l ∈ Icc (g a) (g d) from ⟨hl, hdr ▸ hlr.le⟩)
    exact ⟨t, ht, hgt⟩
  obtain ⟨c, hc, hmax⟩ := hL.exists_isMaxOn hLne (f := id) continuous_id.continuousOn
  have hcl : g c = l := hc.2
  refine ⟨c, ⟨hc.1.1, hc.1.2.trans hd.1.2⟩, d, ⟨hc.1.2, hd.1.2⟩, hcl, hdr, ?_⟩
  intro t ht
  constructor
  · by_contra! h
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht.2 hg.continuousOn
      (show l ∈ Icc (g t) (g d) from ⟨h.le, hdr ▸ hlr.le⟩)
    have hsc : s ≤ c := hmax (show s ∈ L from ⟨⟨hc.1.1.trans (ht.1.trans hs.1), hs.2⟩, hgs⟩)
    have heq : t = c := le_antisymm (hs.1.trans hsc) ht.1
    exact h.ne (heq ▸ hcl)
  · by_contra! h
    have hat := hc.1.1.trans ht.1
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hat hg.continuousOn
      (show r ∈ Icc (g a) (g t) from ⟨hl.trans hlr.le, h.le⟩)
    have hds : d ≤ s := hmin (show s ∈ R from ⟨⟨hs.1, hs.2.trans (ht.2.trans hd.1.2)⟩, hgs⟩)
    have heq : t = d := le_antisymm ht.2 (hds.trans hs.2)
    exact h.ne' (heq ▸ hdr)

noncomputable def wave (d x : ℝ) : ℝ :=
  -(2 * d) * Real.cos (x / (d / 2) * (2 * Real.pi))

lemma waveDiff (d : ℝ) : Differentiable ℝ (wave d) := by
  change Differentiable ℝ (fun x : ℝ => -(2 * d) * Real.cos (x / (d / 2) * (2 * Real.pi)))
  simp only [div_eq_mul_inv]
  fun_prop

lemma waveBound {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : |wave d x| ≤ 2 * d := by
  rw [wave, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * d)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

lemma waveExtrema {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∃ l ∈ Icc (x - d / 2) (x + d / 2), ∃ r ∈ Icc (x - d / 2) (x + d / 2),
      l < r ∧ wave d l = -(2 * d) ∧ wave d r = 2 * d := by
  let q := d / 2
  have hq : 0 < q := by dsimp [q]; positivity
  let z : ℤ := ⌊x / q⌋
  let l : ℝ := (z : ℝ) * q
  have hlo : l ≤ x := (le_div_iff₀ hq).mp (Int.floor_le (x / q))
  have hhi : x < ((z : ℝ) + 1) * q := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one (x / q))
  have hhi' : x < l + q := by simpa [l, add_mul] using hhi
  change ∃ l ∈ Icc (x - q) (x + q), ∃ r ∈ Icc (x - q) (x + q),
    l < r ∧ wave d l = -(2 * d) ∧ wave d r = 2 * d
  refine ⟨l, ⟨by linarith, by linarith⟩, l + q / 2, ⟨by linarith, by linarith⟩,
    by linarith, ?_, ?_⟩
  · have he : l / q * (2 * Real.pi) = (z : ℝ) * (2 * Real.pi) := by
      rw [show l / q = (z : ℝ) by dsimp [l]; field_simp]
    change -(2 * d) * Real.cos (l / q * (2 * Real.pi)) = _
    rw [he, Real.cos_int_mul_two_pi, mul_one]
  · have he : (l + q / 2) / q * (2 * Real.pi) = (z : ℝ) * (2 * Real.pi) + Real.pi := by
      dsimp [l]
      field_simp
    change -(2 * d) * Real.cos ((l + q / 2) / q * (2 * Real.pi)) = _
    rw [he, Real.cos_add_pi, Real.cos_int_mul_two_pi]
    ring

noncomputable def turn (d : ℝ) (p : Plane) : Plane :=
  (p.2 + wave d p.1, p.1)

lemma turnDiff (d : ℝ) : Differentiable ℝ (turn d) :=
  (differentiable_snd.add ((waveDiff d).comp differentiable_fst)).prodMk differentiable_fst

noncomputable def segment : Set Plane := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ {0}

noncomputable def square : Set Plane := Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4)

def Crosses (g : ℝ → Plane) (p : Plane) (d : ℝ) : Prop :=
  ∃ a b : ℝ, a ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ b ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
    a ≤ b ∧ (g a).1 ≤ p.1 - d ∧ p.1 + d ≤ (g b).1 ∧
    ∀ t ∈ Icc a b, (g t).2 ∈ Icc (p.2 - d) (p.2 + d)

lemma turnCrosses {g : ℝ → Plane} (hg : Continuous g) {p : Plane} {d : ℝ}
    (hd : 0 < d) (h : Crosses g p d) : Crosses (turn d ∘ g) p.swap (d / 2) := by
  obtain ⟨a, b, ha, hb, hab, hleft, hright, hstrip⟩ := h
  obtain ⟨l, hl, r, hr, hlr, hwl, hwr⟩ := waveExtrema hd p.1
  obtain ⟨c, hc, e, he, hcl, her, hinside⟩ :=
    restrictCrossing hg.fst hab (l := l) (r := r)
      (by have := hl.1; linarith) (by have := hr.2; linarith) hlr
  have hce : Icc c e ⊆ Icc a b := Icc_subset_Icc hc.1 he.2
  have hc' := hstrip c (hce ⟨le_rfl, he.1⟩)
  have he' := hstrip e (hce ⟨he.1, le_rfl⟩)
  refine ⟨c, e, ⟨ha.1.trans hc.1, hc.2.trans hb.2⟩,
    ⟨(ha.1.trans hc.1).trans he.1, he.2.trans hb.2⟩, he.1, ?_, ?_, ?_⟩
  · change (g c).2 + wave d (g c).1 ≤ p.2 - d / 2
    rw [hcl, hwl]
    have := hc'.2
    linarith
  · change p.2 + d / 2 ≤ (g e).2 + wave d (g e).1
    rw [her, hwr]
    have := he'.1
    linarith
  · intro t ht
    exact Icc_subset_Icc hl.1 hr.2 (hinside t ht)


noncomputable def turnEquiv (d : ℝ) : Plane ≃ᵐ Plane where
  toFun := turn d
  invFun := fun p => (p.2, p.1 - wave d p.2)
  left_inv p := by simp [turn]
  right_inv p := by simp [turn]
  measurable_toFun := (turnDiff d).continuous.measurable
  measurable_invFun :=
    (continuous_snd.prodMk (continuous_fst.sub ((waveDiff d).continuous.comp continuous_snd))).measurable

lemma turnVolume (d : ℝ) : MeasurePreserving (turn d) volume volume := by
  let μ : Measure ℝ := volume
  let shear : Plane → Plane := fun p => (p.1, p.2 + wave d p.1)
  have hm : Measurable shear :=
    (continuous_fst.prodMk (continuous_snd.add ((waveDiff d).continuous.comp continuous_fst))).measurable
  have hs : MeasurePreserving shear (μ.prod μ) (μ.prod μ) := by
    refine ⟨hm, Measure.ext (fun s hms => ?_)⟩
    rw [Measure.map_apply hm hms, Measure.prod_apply (hm hms), Measure.prod_apply hms]
    congr 1
    funext x
    have hslice : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hms
    exact (measurePreserving_add_right μ (wave d x)).measure_preimage hslice.nullMeasurableSet
  exact Measure.measurePreserving_swap.comp hs

lemma imageVolume {α β : Type*} [MeasureSpace α] [MeasureSpace β] (e : α ≃ᵐ β)
    (he : MeasurePreserving e volume volume) {A : Set α} (hA : NullMeasurableSet A volume) :
    NullMeasurableSet (e '' A) volume ∧ volume (e '' A) = volume A := by
  rw [e.image_eq_preimage_symm]
  exact ⟨hA.preimage (he.symm e).quasiMeasurePreserving, (he.symm e).measure_preimage hA⟩

noncomputable def scale (k : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k

lemma scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

lemma scale_succ (k : ℕ) : scale (k + 1) = scale k / 4 := by
  rw [scale, pow_succ, scale]
  ring

lemma scale_lim : Tendsto scale atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 0)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  simpa only [mul_zero] using tendsto_const_nhds.mul h (a := (1 / 4 : ℝ))

noncomputable def maps : ℕ → Plane ≃ᵐ Plane
  | 0 => MeasurableEquiv.refl Plane
  | k + 1 => ((maps k).trans (turnEquiv (scale k))).trans (turnEquiv (scale k / 2))

lemma mapsDiff (k : ℕ) : Differentiable ℝ (maps k : Plane → Plane) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih => exact (turnDiff (scale k / 2)).comp ((turnDiff (scale k)).comp ih)

lemma mapsVolume (k : ℕ) : MeasurePreserving (maps k : Plane → Plane) volume volume := by
  induction k with
  | zero => exact MeasurePreserving.id volume
  | succ k ih => exact (turnVolume (scale k / 2)).comp ((turnVolume (scale k)).comp ih)

lemma twiceDist {d : ℝ} (hd : 0 ≤ d) (p : Plane) :
    dist (turn (d / 2) (turn d p)) p ≤ 2 * d := by
  rw [Prod.dist_eq, max_le_iff]
  simp only [turn, Real.dist_eq, add_sub_cancel_left]
  exact ⟨(waveBound (by positivity) _).trans (by linarith), waveBound hd _⟩

lemma mapsDist (k : ℕ) (p : Plane) : dist (maps (k + 1) p) (maps k p) ≤ 2 * scale k :=
  twiceDist (scale_pos k).le _

lemma mapsTail (k j : ℕ) (p : Plane) :
    dist (maps (k + j) p) (maps k p) ≤ 3 * (scale k - scale (k + j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, scale_succ]
    have h := (dist_triangle (maps ((k + j) + 1) p) (maps (k + j) p) (maps k p)).trans
      (add_le_add (mapsDist (k + j) p) ih)
    have hpos := scale_pos (k + j)
    linarith

lemma mapsLimit :
    ∃ f : Plane → Plane, TendstoUniformly (fun k p => maps k p) f atTop ∧
      ∀ k p, dist (f p) (maps k p) ≤ 3 * scale k := by
  have hs : Summable (fun k => 2 * scale k) := by
    simpa only [scale, mul_assoc] using
      (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (2 * (1 / 4 : ℝ))
  have hl (p : Plane) : ∃ z, Tendsto (fun k => maps k p) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _
      (fun k => by rw [dist_comm]; exact mapsDist k p) hs)
  choose f hf using hl
  have hb (k : ℕ) (p : Plane) : dist (f p) (maps k p) ≤ 3 * scale k := by
    apply le_of_tendsto ((hf p).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (mapsTail k j p).trans (by have := scale_pos (k + j); linarith)
  refine ⟨f, Metric.tendstoUniformly_iff.mpr ?_, hb⟩
  intro ε hε
  have ht : Tendsto (fun k => 3 * scale k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul scale_lim (a := (3 : ℝ))
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with k hk p
  exact (hb k p).trans_lt hk

lemma mapsCrosses (p : Plane) (hp : p ∈ square) (k : ℕ) :
    Crosses (fun t => maps k (t, 0)) p (scale k) := by
  induction k with
  | zero =>
    have hp₁ : p.1 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := hp.1
    have hp₂ : p.2 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := hp.2
    have h₀ : scale 0 = 1 / 4 := by simp [scale]
    refine ⟨-1 / 2, 1 / 2, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by norm_num, ?_, ?_, ?_⟩
    · change -1 / 2 ≤ p.1 - scale 0
      rw [h₀]
      linarith [hp₁.1]
    · change p.1 + scale 0 ≤ 1 / 2
      rw [h₀]
      linarith [hp₁.2]
    · intro t ht
      change 0 ∈ Icc (p.2 - scale 0) (p.2 + scale 0)
      rw [h₀]
      exact ⟨by linarith [hp₂.2], by linarith [hp₂.1]⟩
  | succ k ih =>
    have hg : Continuous (fun t : ℝ => maps k (t, 0)) :=
      (mapsDiff k).continuous.comp (continuous_id.prodMk continuous_const)
    have h := turnCrosses hg (scale_pos k) ih
    have h' := turnCrosses ((turnDiff _).continuous.comp hg)
      (div_pos (scale_pos k) (by norm_num)) h
    rw [show scale k / 2 / 2 = scale (k + 1) by rw [scale_succ]; ring] at h'
    exact h'

lemma mapsNear (p : Plane) (hp : p ∈ square) (k : ℕ) :
    ∃ z ∈ segment, dist p (maps k z) ≤ scale k := by
  obtain ⟨a, b, ha, hb, hab, hleft, hright, hstrip⟩ := mapsCrosses p hp k
  have hg : Continuous (fun t : ℝ => maps k (t, 0)) :=
    (mapsDiff k).continuous.comp (continuous_id.prodMk continuous_const)
  have hpos := scale_pos k
  obtain ⟨t, ht, htp⟩ := intermediate_value_Icc hab hg.fst.continuousOn
    (show p.1 ∈ Icc (maps k (a, 0)).1 (maps k (b, 0)).1 from ⟨by linarith, by linarith⟩)
  change (maps k (t, 0)).1 = p.1 at htp
  have hy := hstrip t ht
  refine ⟨(t, 0), ⟨⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_le_iff, htp, dist_self, Real.dist_eq]
  exact ⟨hpos.le, abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩

lemma coversSquare {f : Plane → Plane} (hf : TendstoUniformly (fun k p => maps k p) f atTop)
    (hb : ∀ k p, dist (f p) (maps k p) ≤ 3 * scale k) : square ⊆ f '' segment := by
  have hc : Continuous f :=
    hf.continuous (Eventually.of_forall fun k => (mapsDiff k).continuous).frequently
  have hs : IsCompact segment := isCompact_Icc.prod isCompact_singleton
  have hclosed := (hs.image hc).isClosed
  intro p hp
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_order.mp scale_lim).2 (ε / 4) (by positivity)).exists
  obtain ⟨z, hz, hdist⟩ := mapsNear p hp k
  refine ⟨f z, mem_image_of_mem f hz, ?_⟩
  have h := (dist_triangle p (maps k z) (f z)).trans (add_le_add hdist
    (show dist (maps k z) (f z) ≤ 3 * scale k by rw [dist_comm]; exact hb k z))
  linarith

noncomputable def coordinates : (Fin 2 → ℝ) ≃ᵐ Plane := MeasurableEquiv.piFinTwo (fun _ => ℝ)

lemma coordinatesVolume : MeasurePreserving coordinates volume volume :=
  volume_preserving_piFinTwo _

lemma coordinatesDiff : Differentiable ℝ (coordinates : (Fin 2 → ℝ) → Plane) :=
  (ContinuousLinearEquiv.piFinTwo ℝ (fun _ => ℝ)).differentiable

lemma coordinatesSymmDiff : Differentiable ℝ (coordinates.symm : Plane → Fin 2 → ℝ) :=
  (ContinuousLinearEquiv.piFinTwo ℝ (fun _ => ℝ)).symm.differentiable

lemma coordinatesSymmBound (p q : Plane) :
    dist (coordinates.symm p) (coordinates.symm q) ≤ dist p q := by
  rw [dist_pi_le_iff dist_nonneg, Fin.forall_fin_two, Prod.dist_eq]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

lemma segmentInBall : coordinates.symm '' segment ⊆ OMA.S_mo_457124.unitBall 2 := by
  rintro _ ⟨p, hp, rfl⟩
  change (∑ i, (coordinates.symm p i)^2) < 1
  rw [Fin.sum_univ_two]
  change p.1 ^ 2 + p.2 ^ 2 < 1
  have ht : p.1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := hp.1
  have hz : p.2 = 0 := hp.2
  rw [hz]
  nlinarith [mul_nonneg (show 0 ≤ p.1 + 1 / 2 by linarith [ht.1])
    (show 0 ≤ 1 / 2 - p.1 by linarith [ht.2])]

lemma segmentNull : volume segment = 0 := by
  change ((volume : Measure ℝ).prod volume) segment = 0
  rw [segment, Measure.prod_prod, measure_singleton, mul_zero]

lemma squarePositive : 0 < volume square := by
  change 0 < ((volume : Measure ℝ).prod volume) square
  rw [square, Measure.prod_prod, Real.volume_Icc]
  positivity

end Mo457124

open Mo457124 MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_457124.main := by
  obtain ⟨f, hf, hb⟩ := mapsLimit
  let u (k : ℕ) := (coordinates.trans (maps k)).trans coordinates.symm
  let F : OMA.S_mo_457124.Space 2 → OMA.S_mo_457124.Space 2 :=
    fun x => coordinates.symm (f (coordinates x))
  refine ⟨2, by omega, (fun k x => u k x), F, ?_, ?_, ?_⟩
  · intro k
    have hdiff : Differentiable ℝ (u k : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
      coordinatesSymmDiff.comp ((mapsDiff k).comp coordinatesDiff)
    have hvol : MeasurePreserving (u k : (Fin 2 → ℝ) → (Fin 2 → ℝ)) volume volume :=
      (coordinatesVolume.symm coordinates).comp ((mapsVolume k).comp coordinatesVolume)
    exact ⟨(u k).injective.injOn, hdiff.differentiableOn, fun A _ hA => imageVolume (u k) hvol hA⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hf ε hε] with k hk x hx
    exact (coordinatesSymmBound (f (coordinates x)) (maps k (coordinates x))).trans_lt (hk _)
  · intro h
    have hs : MeasurableSet segment := measurableSet_Icc.prod (measurableSet_singleton 0)
    have hq : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
    have hsymm := coordinatesVolume.symm coordinates
    have hA := imageVolume coordinates.symm hsymm hs.nullMeasurableSet
    have hQ := imageVolume coordinates.symm hsymm hq.nullMeasurableSet
    have hz := (h (coordinates.symm '' segment) segmentInBall hA.1).2
    have hsub : coordinates.symm '' square ⊆ F '' (coordinates.symm '' segment) := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, hw, rfl⟩ := coversSquare hf hb hp
      refine ⟨coordinates.symm w, mem_image_of_mem _ hw, ?_⟩
      simp [F]
    have hle := measure_mono (μ := volume) hsub
    rw [hQ.2, hz, hA.2, segmentNull] at hle
    exact (not_le_of_gt squarePositive) hle
