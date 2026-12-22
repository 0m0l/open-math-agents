import OMAStatements.S_mo_408496

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace OMA.BrownianBarriers

/-- The off-diagonal terms in the two-point four functions inequality. -/
private theorem cross_le {a b c d : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) (hd : d ≠ ∞)
    (hac : a ≤ c) (hbc : b ≤ c) (hab : a * b ≤ c * d) :
    a + b ≤ c + d := by
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨ha, hb⟩)
    (ENNReal.add_ne_top.mpr ⟨hc, hd⟩)).mp
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_add hc hd]
  have h₁ := ENNReal.toReal_mono hc hac
  have h₂ := ENNReal.toReal_mono hc hbc
  have h₃ := ENNReal.toReal_mono (ENNReal.mul_ne_top hc hd) hab
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h₃
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := c)) with h | h
  · linarith only [h, h₁, h₂, ENNReal.toReal_nonneg (a := d)]
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), h₃]

/-- The four functions inequality for integrals on the real line. -/
private theorem lintegral_four_functions (ν : Measure ℝ) [SFinite ν]
    {f g h k : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hk : Measurable k)
    (hfin : ∀ x, f x ≠ ∞ ∧ g x ≠ ∞ ∧ h x ≠ ∞ ∧ k x ≠ ∞)
    (hs : ∀ x y, f x * g y ≤ h (min x y) * k (max x y)) :
    (∫⁻ x, f x ∂ν) * (∫⁻ x, g x ∂ν) ≤ (∫⁻ x, h x ∂ν) * (∫⁻ x, k x ∂ν) := by
  have cross (x y : ℝ) (hxy : x ≤ y) :
      f x * g y + f y * g x ≤ h x * k y + h y * k x := by
    refine cross_le
      (ENNReal.mul_ne_top (hfin x).1 (hfin y).2.1)
      (ENNReal.mul_ne_top (hfin y).1 (hfin x).2.1)
      (ENNReal.mul_ne_top (hfin x).2.2.1 (hfin y).2.2.2)
      (ENNReal.mul_ne_top (hfin y).2.2.1 (hfin x).2.2.2) ?_ ?_ ?_
    · simpa only [min_eq_left hxy, max_eq_right hxy] using hs x y
    · simpa only [min_eq_right hxy, max_eq_left hxy] using hs y x
    · calc
        f x * g y * (f y * g x) = (f x * g x) * (f y * g y) := by ac_rfl
        _ ≤ (h x * k x) * (h y * k y) := by
          exact mul_le_mul' (by simpa using hs x x) (by simpa using hs y y)
        _ = h x * k y * (h y * k x) := by ac_rfl
  have symm_integral (u v : ℝ → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) :
      (∫⁻ z : ℝ × ℝ, (u z.1 * v z.2 + u z.2 * v z.1) ∂(ν.prod ν)) =
      2 * ((∫⁻ x, u x ∂ν) * (∫⁻ x, v x ∂ν)) := by
    have hu' : AEMeasurable u ν := hu.aemeasurable
    have hv' : AEMeasurable v ν := hv.aemeasurable
    have hm : Measurable (fun z : ℝ × ℝ => u z.1 * v z.2) :=
      (hu.comp measurable_fst).mul (hv.comp measurable_snd)
    rw [lintegral_add_left hm, lintegral_prod_mul hu' hv']
    simp_rw [mul_comm (u _) (v _)]
    rw [lintegral_prod_mul hv' hu', two_mul]
    ac_rfl
  have hle :
      (∫⁻ z : ℝ × ℝ, (f z.1 * g z.2 + f z.2 * g z.1) ∂(ν.prod ν)) ≤
        ∫⁻ z : ℝ × ℝ, (h z.1 * k z.2 + h z.2 * k z.1) ∂(ν.prod ν) := by
    apply lintegral_mono
    rintro ⟨x, y⟩
    rcases le_total x y with hxy | hyx
    · exact cross x y hxy
    · simpa only [add_comm] using cross y x hyx
  rw [symm_integral f g hf hg, symm_integral h k hh hk] at hle
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hle

/-- The Gaussian transition density is log-supermodular in the two endpoints. -/
private theorem gaussianPDF_sort (v : ℝ≥0) (x y u w : ℝ) :
    gaussianPDF x v u * gaussianPDF y v w ≤
      gaussianPDF (min x y) v (min u w) * gaussianPDF (max x y) v (max u w) := by
  have hcross (x y u w : ℝ) (hxy : x ≤ y) (huw : u ≤ w) :
      gaussianPDF x v w * gaussianPDF y v u ≤ gaussianPDF x v u * gaussianPDF y v w := by
    simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal]
    let c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
    change (c * Real.exp _) * (c * Real.exp _) ≤ (c * Real.exp _) * (c * Real.exp _)
    rw [mul_mul_mul_comm c _ c _, mul_mul_mul_comm c _ c _, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_self_nonneg c)
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr huw)]
  rcases le_total x y with hxy | hyx <;> rcases le_total u w with huw | hwu
  · rw [min_eq_left hxy, max_eq_right hxy, min_eq_left huw, max_eq_right huw]
  · simpa only [min_eq_left hxy, max_eq_right hxy, min_eq_right hwu, max_eq_left hwu] using
      hcross x y w u hxy hwu
  · simpa only [min_eq_right hyx, max_eq_left hyx, min_eq_left huw, max_eq_right huw, mul_comm] using
      hcross y x u w hyx huw
  · rw [min_eq_right hyx, max_eq_left hyx, min_eq_right hwu, max_eq_left hwu, mul_comm]

/-- The mass of a sequence of observations through Gaussian transition kernels,
starting at time `p` and position `x`. -/
private noncomputable def survival (E : ℝ≥0 → Set ℝ) :
    List ℝ≥0 → ℝ≥0 → ℝ → ℝ≥0∞
  | [], _, _ => 1
  | t :: ts, p, x =>
      ∫⁻ y, gaussianPDF x (t - p) y * (E t).indicator (survival E ts t) y

private theorem survival_measurable (E : ℝ≥0 → Set ℝ) (hE : ∀ t, MeasurableSet (E t))
    (ts : List ℝ≥0) (p : ℝ≥0) : Measurable (survival E ts p) := by
  induction ts generalizing p with
  | nil => exact measurable_const
  | cons t ts ih =>
    apply Measurable.lintegral_prod_right
    exact (measurable_uncurry_gaussianPDF.comp (by fun_prop : Measurable
      (fun z : ℝ × ℝ => (z.1, t - p, z.2)))).mul
      (((ih t).indicator (hE t)).comp measurable_snd)

private theorem survival_le_one (E : ℝ≥0 → Set ℝ) (ts : List ℝ≥0) (p : ℝ≥0) (x : ℝ) :
    survival E ts p x ≤ 1 := by
  induction ts generalizing p x with
  | nil => simp [survival]
  | cons t ts ih =>
    by_cases hv : t - p = 0
    · simp [survival, hv, gaussianPDF_zero_var]
    · rw [survival, ← lintegral_gaussianPDF_eq_one x hv]
      apply lintegral_mono
      intro y
      apply mul_le_of_le_one_right'
      by_cases hy : y ∈ E t
      · simpa only [indicator_of_mem hy] using ih t y
      · simp [indicator_of_notMem hy]

/-- The four functions condition on the observation sets is preserved at every
step of the Gaussian chain. -/
private theorem survival_sort {A B C D : ℝ≥0 → Set ℝ}
    (hA : ∀ t, MeasurableSet (A t)) (hB : ∀ t, MeasurableSet (B t))
    (hC : ∀ t, MeasurableSet (C t)) (hD : ∀ t, MeasurableSet (D t))
    (hsets : ∀ t u w, u ∈ A t → w ∈ B t → min u w ∈ C t ∧ max u w ∈ D t)
    (ts : List ℝ≥0) (p : ℝ≥0) (x y : ℝ) :
    survival A ts p x * survival B ts p y ≤
      survival C ts p (min x y) * survival D ts p (max x y) := by
  induction ts generalizing p x y with
  | nil => simp [survival]
  | cons t ts ih =>
    simp only [survival]
    have hm (E : ℝ≥0 → Set ℝ) (hE : ∀ r, MeasurableSet (E r)) (z : ℝ) :
        Measurable (fun u => gaussianPDF z (t - p) u * (E t).indicator (survival E ts t) u) :=
      (measurable_gaussianPDF _ _).mul ((survival_measurable _ hE _ _).indicator (hE t))
    have ht (E : ℝ≥0 → Set ℝ) (z u : ℝ) :
        gaussianPDF z (t - p) u * (E t).indicator (survival E ts t) u ≠ ∞ := by
      apply ENNReal.mul_ne_top gaussianPDF_ne_top
      by_cases hu : u ∈ E t
      · rw [indicator_of_mem hu]
        exact ((survival_le_one E ts t u).trans_lt ENNReal.one_lt_top).ne
      · simp [indicator_of_notMem hu]
    refine lintegral_four_functions volume (hm A hA _) (hm B hB _) (hm C hC _) (hm D hD _)
      (fun u => ⟨ht A _ u, ht B _ u, ht C _ u, ht D _ u⟩) ?_
    intro u w
    by_cases hu : u ∈ A t
    · by_cases hw : w ∈ B t
      · obtain ⟨hmin, hmax⟩ := hsets t u w hu hw
        rw [indicator_of_mem hu, indicator_of_mem hw, indicator_of_mem hmin,
          indicator_of_mem hmax, mul_mul_mul_comm (gaussianPDF x (t - p) u),
          mul_mul_mul_comm (gaussianPDF (min x y) (t - p) (min u w))]
        exact mul_le_mul' (gaussianPDF_sort _ _ _ _ _) (ih t u w)
      · simp [indicator_of_notMem hw]
    · simp [indicator_of_notMem hu]


section Observations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-- The observation constraints, viewed as a set of starting positions and increments. -/
private def observations (E : ℝ≥0 → Set ℝ) (T : Finset ℝ≥0) :
    Set (ℝ × (T → ℝ)) :=
  {z | ∀ u : T, z.1 + z.2 u ∈ E u}

private theorem observations_measurable (E : ℝ≥0 → Set ℝ)
    (hE : ∀ t, MeasurableSet (E t)) (T : Finset ℝ≥0) :
    MeasurableSet (observations E T) := by
  have h : observations E T =
      ⋂ u : T, (fun z : ℝ × (T → ℝ) => z.1 + z.2 u) ⁻¹' E u := by
    ext z
    simp [observations]
  rw [h]
  exact MeasurableSet.iInter fun u => by
    have hm : Measurable (fun z : ℝ × (T → ℝ) => z.1 + z.2 u) :=
      measurable_fst.add ((measurable_pi_apply u).comp measurable_snd)
    exact hm (hE u)

private theorem measure_observations [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (E : ℝ≥0 → Set ℝ) (hE : ∀ t, MeasurableSet (E t))
    (ts : List ℝ≥0) (p : ℝ≥0) (x : ℝ) (hts : (p :: ts).Pairwise (· < ·)) :
    P {ω | ∀ t ∈ ts, x + W (t - p) ω ∈ E t} = survival E ts p x := by
  induction ts generalizing W p x with
  | nil => simp [survival]
  | cons t ts ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hts
    have hpt : p < t := hp t (by simp)
    let v := t - p
    have hv : v ≠ 0 := (tsub_pos_of_lt hpt).ne'
    let Y : Ω → ℝ := fun ω => x + W v ω
    let X : ℝ≥0 → Ω → ℝ := fun r ω => W (v + r) ω - W v ω
    let T := ts.toFinset
    let Z : Ω → (T → ℝ) := fun ω u => X ((u : ℝ≥0) - t) ω
    have hX : IsPreBrownianReal X P := hW.shift v
    have mY : HasLaw Y (gaussianReal x v) P := by
      have h : HasLaw (x + ·) (gaussianReal x v) (gaussianReal 0 v) :=
        ⟨(measurable_const.add measurable_id).aemeasurable, by
          rw [gaussianReal_map_const_add, zero_add]⟩
      exact h.comp (hW.hasLaw_eval v)
    have mZ : AEMeasurable Z P :=
      aemeasurable_pi_lambda _ fun u => hX.aemeasurable ((u : ℝ≥0) - t)
    have hInd : IndepFun Y Z P := by
      have hm : Measurable (fun f : Set.Iic v → ℝ => x + f ⟨v, by simp⟩) :=
        measurable_const.add (measurable_pi_apply (⟨v, by simp⟩ : Set.Iic v))
      have hn : Measurable (fun (f : ℝ≥0 → ℝ) (u : T) => f ((u : ℝ≥0) - t)) :=
        measurable_pi_lambda _ fun u => measurable_pi_apply ((u : ℝ≥0) - t)
      exact (hW.indepFun_shift v).symm.comp hm hn
    let S : Set (ℝ × (T → ℝ)) := Prod.fst ⁻¹' E t ∩ observations E T
    have hS : MeasurableSet S :=
      (measurable_fst (hE t)).inter (observations_measurable E hE T)
    have hstep (u : ℝ≥0) (hu : u ∈ ts) (ω : Ω) :
        Y ω + X (u - t) ω = x + W (u - p) ω := by
      have htime : v + (u - t) = u - p := by
        rw [add_comm]
        exact tsub_add_tsub_cancel ((List.pairwise_cons.mp ht).1 u hu).le hpt.le
      dsimp [Y, X]
      rw [htime]
      ring
    have hpre :
        {ω | ∀ u ∈ t :: ts, x + W (u - p) ω ∈ E u} = (fun ω => (Y ω, Z ω)) ⁻¹' S := by
      ext ω
      change (∀ u ∈ t :: ts, x + W (u - p) ω ∈ E u) ↔
        Y ω ∈ E t ∧ ∀ u : T, Y ω + X ((u : ℝ≥0) - t) ω ∈ E u
      simp only [List.mem_cons, forall_eq_or_imp]
      refine and_congr_right fun _ => ⟨fun h u => ?_, fun h u hu => ?_⟩
      · have hu : (u : ℝ≥0) ∈ ts := List.mem_toFinset.mp u.property
        rw [hstep _ hu]
        exact h u hu
      · rw [← hstep u hu]
        exact h ⟨u, List.mem_toFinset.mpr hu⟩
    have hslice (y : ℝ) :
        (Measure.map Z P) (Prod.mk y ⁻¹' S) = (E t).indicator (survival E ts t) y := by
      by_cases hy : y ∈ E t
      · have hEq : Z ⁻¹' (Prod.mk y ⁻¹' S) = {ω | ∀ u ∈ ts, y + X (u - t) ω ∈ E u} := by
          ext ω
          change (y ∈ E t ∧ ∀ u : T, y + X ((u : ℝ≥0) - t) ω ∈ E u) ↔
            ∀ u ∈ ts, y + X (u - t) ω ∈ E u
          simp only [hy, true_and]
          exact ⟨fun h u hu => h ⟨u, List.mem_toFinset.mpr hu⟩,
            fun h u => h u (List.mem_toFinset.mp u.property)⟩
        rw [indicator_of_mem hy, Measure.map_apply_of_aemeasurable mZ
          (measurable_prodMk_left hS), hEq]
        exact ih hX t y ht
      · have : Prod.mk y ⁻¹' S = ∅ := by
          ext f
          simp [S, hy]
        rw [this, measure_empty, indicator_of_notMem hy]
    rw [hpre, ← Measure.map_apply_of_aemeasurable (mY.aemeasurable.prodMk mZ) hS,
      hInd.map_prod_eq_prod_map_map mY.aemeasurable mZ, mY.map_eq,
      Measure.prod_apply hS]
    simp_rw [hslice]
    rw [gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
        ((survival_measurable _ hE _ _).indicator (hE t))]
    rfl

end Observations

section Grids

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-- The event obtained by imposing the observations at the first `n` positive sample times. -/
private def gridEvent (d : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (E : ℝ≥0 → Set ℝ)
    (n : ℕ) : Set Ω :=
  {ω | ∀ i < n, 0 < d i → W (d i) ω ∈ E (d i)}

private theorem gridEvent_nullMeasurable (hW : IsPreBrownianReal W P)
    (d : ℕ → ℝ≥0) (E : ℝ≥0 → Set ℝ) (hE : ∀ t, MeasurableSet (E t)) (n : ℕ) :
    NullMeasurableSet (gridEvent d W E n) P := by
  classical
  have heq : gridEvent d W E n =
      ⋂ i : Fin n, if 0 < d i then W (d i) ⁻¹' E (d i) else Set.univ := by
    ext ω
    simp only [gridEvent, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i
      by_cases hi : 0 < d i
      · simpa only [if_pos hi, mem_preimage] using h i i.isLt hi
      · simp [hi]
    · intro h i hi hp
      simpa only [if_pos hp, mem_preimage] using h ⟨i, hi⟩
  rw [heq]
  refine NullMeasurableSet.iInter fun i => ?_
  split_ifs
  · exact (hW.aemeasurable _).nullMeasurableSet_preimage (hE _)
  · exact MeasurableSet.univ.nullMeasurableSet

omit [MeasurableSpace Ω] in
private theorem gridEvent_antitone (d : ℕ → ℝ≥0) (E : ℝ≥0 → Set ℝ) :
    Antitone (gridEvent d W E) :=
  fun _ _ hnm _ h i hi => h i (hi.trans_le hnm)

omit [MeasurableSpace Ω] in
private theorem gridEvent_inter (d : ℕ → ℝ≥0) (E F : ℝ≥0 → Set ℝ) (n : ℕ) :
    gridEvent d W (fun t => E t ∩ F t) n = gridEvent d W E n ∩ gridEvent d W F n := by
  ext ω
  simp only [gridEvent, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h => ⟨fun i hi hp => (h i hi hp).1, fun i hi hp => (h i hi hp).2⟩,
    fun ⟨h, k⟩ i hi hp => ⟨h i hi hp, k i hi hp⟩⟩

private theorem measure_gridEvent_sort [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (d : ℕ → ℝ≥0) (n : ℕ) {A B C D : ℝ≥0 → Set ℝ}
    (hA : ∀ t, MeasurableSet (A t)) (hB : ∀ t, MeasurableSet (B t))
    (hC : ∀ t, MeasurableSet (C t)) (hD : ∀ t, MeasurableSet (D t))
    (hsets : ∀ t u w, u ∈ A t → w ∈ B t → min u w ∈ C t ∧ max u w ∈ D t) :
    P (gridEvent d W A n) * P (gridEvent d W B n) ≤
      P (gridEvent d W C n) * P (gridEvent d W D n) := by
  classical
  let T := ((Finset.range n).image d).filter (0 < ·)
  let ts := T.sort
  have hmem (t : ℝ≥0) : t ∈ ts ↔ (∃ i < n, d i = t) ∧ 0 < t := by
    simp only [ts, T, Finset.mem_sort, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  have hts : ((0 : ℝ≥0) :: ts).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun t ht => ((hmem t).mp ht).2, T.sortedLT_sort.pairwise⟩
  have hmeasure (E : ℝ≥0 → Set ℝ) (hE : ∀ t, MeasurableSet (E t)) :
      P (gridEvent d W E n) = survival E ts 0 0 := by
    rw [← measure_observations hW E hE ts 0 0 hts]
    congr 1
    ext ω
    simp only [gridEvent, mem_ofPred_eq, tsub_zero, zero_add]
    constructor
    · intro h t ht
      obtain ⟨⟨i, hi, rfl⟩, hp⟩ := (hmem t).mp ht
      exact h i hi hp
    · intro h i hi hp
      exact h (d i) ((hmem _).mpr ⟨⟨i, hi, rfl⟩, hp⟩)
  rw [hmeasure A hA, hmeasure B hB, hmeasure C hC, hmeasure D hD]
  simpa only [min_self, max_self] using survival_sort hA hB hC hD hsets ts 0 0 0

/-- At times after the cutoff, the constraint is vacuous. -/
private def barrierAt (T : ℝ≥0) (I : Set ℝ) (t : ℝ≥0) : Set ℝ :=
  if t ≤ T then I else Set.univ

private theorem mem_barrierAt {T t : ℝ≥0} {I : Set ℝ} {x : ℝ} :
    x ∈ barrierAt T I t ↔ (t ≤ T → x ∈ I) := by
  by_cases h : t ≤ T <;> simp [barrierAt, h]

private theorem measurable_barrierAt (T : ℝ≥0) {I : Set ℝ} (hI : MeasurableSet I) (t : ℝ≥0) :
    MeasurableSet (barrierAt T I t) := by
  unfold barrierAt
  split_ifs
  · exact hI
  · exact MeasurableSet.univ

omit [MeasurableSpace Ω] in
/-- Closed barriers tested at a dense sequence recover the constraints on the whole interval. -/
private theorem iInter_gridEvent_barrierAt (d : ℕ → ℝ≥0) (hd : DenseRange d)
    (hcont : ∀ ω, Continuous (fun t => W t ω)) {T : ℝ≥0} (hT : 0 < T)
    {I : Set ℝ} (hI : IsClosed I) :
    (⋂ n, gridEvent d W (barrierAt T I) n) = {ω | ∀ t ≤ T, W t ω ∈ I} := by
  ext ω
  simp only [mem_iInter, gridEvent, mem_ofPred_eq, mem_barrierAt]
  constructor
  · intro h t ht
    let J := (fun s => W s ω) ⁻¹' I
    have hJ : IsClosed J := hI.preimage (hcont ω)
    have hsub : Ioo (0 : ℝ≥0) T ∩ range d ⊆ J := by
      rintro s ⟨hs, i, rfl⟩
      exact h (i + 1) i (Nat.lt_succ_self i) hs.1 hs.2.le
    have hsub' : Ioo (0 : ℝ≥0) T ⊆ J :=
      (hd.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal hsub hJ)
    apply closure_minimal hsub' hJ
    rw [closure_Ioo hT.ne]
    exact ⟨zero_le, ht⟩
  · exact fun h _ i _ _ hi => h (d i) hi

end Grids

private theorem cond_le_of_cross {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B C : Set Ω}
    (hA : NullMeasurableSet A P) (hB : NullMeasurableSet B P) (hab : A ⊆ B)
    (hcross : P (A ∩ C) * P B ≤ P A * P (B ∩ C)) :
    cond P A C ≤ cond P B C := by
  simp only [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply₀' hA, Measure.restrict_apply₀' hB,
    smul_eq_mul, inter_comm C, ← ENNReal.div_eq_inv_mul]
  by_cases ha : P A = 0
  · rw [measure_mono_null inter_subset_left ha, ENNReal.zero_div]
    exact bot_le
  have hb : P B ≠ 0 := fun hzero => ha (measure_mono_null hab hzero)
  apply (ENNReal.div_le_iff_le_mul (Or.inl ha) (Or.inl (measure_ne_top P A))).2
  rw [mul_comm (_ / _) (P A), ← mul_div_assoc]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl (measure_ne_top P B))).2 hcross

end OMA.BrownianBarriers

open OMA.BrownianBarriers OMA.S_mo_408496 in
theorem OMA.solution : type_of% @OMA.S_mo_408496.main := by
  intro Ω _ P _ W hW hcont α₁ α₂ a₁ a₂ b hα₁ hα₁₂ hα₂₁ _ha₁ ha₁₂ _hb
  classical
  let A := barrierAt 1 (Iic a₁)
  let B := fun t => barrierAt α₁ (Iic a₁) t ∩ barrierAt α₂ (Iic a₂) t
  let L := barrierAt 1 (Ici (-b))
  have hA := measurable_barrierAt 1 (measurableSet_Iic (a := a₁))
  have hB (t : ℝ≥0) : MeasurableSet (B t) :=
    (measurable_barrierAt α₁ measurableSet_Iic t).inter
      (measurable_barrierAt α₂ measurableSet_Iic t)
  have hL := measurable_barrierAt 1 (measurableSet_Ici (a := -b))
  have hAB (t : ℝ≥0) : A t ⊆ B t := by
    intro x hx
    have hu : t ≤ 1 → x ≤ a₁ := (mem_barrierAt (I := Iic a₁)).mp hx
    exact ⟨mem_barrierAt.mpr fun ht => hu (ht.trans (hα₁₂.le.trans hα₂₁)),
      mem_barrierAt.mpr fun ht => (hu (ht.trans hα₂₁)).trans ha₁₂.le⟩
  have hsets (t : ℝ≥0) (u w : ℝ) (hu : u ∈ A t ∩ L t) (hw : w ∈ B t) :
      min u w ∈ A t ∧ max u w ∈ B t ∩ L t := by
    have huA : t ≤ 1 → u ≤ a₁ := (mem_barrierAt (I := Iic a₁)).mp hu.1
    have huL : t ≤ 1 → -b ≤ u := (mem_barrierAt (I := Ici (-b))).mp hu.2
    refine ⟨mem_barrierAt.mpr fun ht => (min_le_left u w).trans (huA ht), ?_⟩
    refine ⟨?_, mem_barrierAt.mpr fun ht => (huL ht).trans (le_max_left u w)⟩
    rcases le_total u w with h | h
    · simpa only [max_eq_right h] using hw
    · simpa only [max_eq_left h] using hAB t hu.1
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have eA : (⋂ n, gridEvent d W A n) = maxEvent W 1 a₁ :=
    iInter_gridEvent_barrierAt d hd hcont zero_lt_one isClosed_Iic
  have eB : (⋂ n, gridEvent d W B n) = maxEvent W α₁ a₁ ∩ maxEvent W α₂ a₂ := by
    simp only [B, gridEvent_inter, iInter_inter_distrib,
      iInter_gridEvent_barrierAt d hd hcont hα₁ isClosed_Iic,
      iInter_gridEvent_barrierAt d hd hcont (hα₁.trans hα₁₂) isClosed_Iic]
    rfl
  have eL : (⋂ n, gridEvent d W L n) = minEvent W b :=
    iInter_gridEvent_barrierAt d hd hcont zero_lt_one isClosed_Ici
  have hnull (E : ℝ≥0 → Set ℝ) (hE : ∀ t, MeasurableSet (E t)) (n : ℕ) :
      NullMeasurableSet (gridEvent d W E n) P :=
    gridEvent_nullMeasurable hW.toIsPreBrownianReal d E hE n
  have hLim (E : ℝ≥0 → Set ℝ) (hE : ∀ t, MeasurableSet (E t)) :
      Tendsto (fun n => P (gridEvent d W E n)) atTop (𝓝 (P (⋂ n, gridEvent d W E n))) :=
    tendsto_measure_iInter_atTop (hnull E hE) (gridEvent_antitone d E) ⟨0, measure_ne_top _ _⟩
  have hAnull : NullMeasurableSet (maxEvent W 1 a₁) P :=
    eA ▸ NullMeasurableSet.iInter (hnull A hA)
  have hBnull : NullMeasurableSet (maxEvent W α₁ a₁ ∩ maxEvent W α₂ a₂) P :=
    eB ▸ NullMeasurableSet.iInter (hnull B hB)
  have hsubset : maxEvent W 1 a₁ ⊆ maxEvent W α₁ a₁ ∩ maxEvent W α₂ a₂ := by
    intro ω hω
    exact ⟨fun s hs => hω s (hs.trans (hα₁₂.le.trans hα₂₁)),
      fun s hs => (hω s (hs.trans hα₂₁)).trans ha₁₂.le⟩
  have tA := hLim A hA
  have tB := hLim B hB
  have tAL := hLim (fun t => A t ∩ L t) (fun t => (hA t).inter (hL t))
  have tBL := hLim (fun t => B t ∩ L t) (fun t => (hB t).inter (hL t))
  rw [eA] at tA
  rw [eB] at tB
  have eAL : (⋂ n, gridEvent d W (fun t => A t ∩ L t) n) =
      maxEvent W 1 a₁ ∩ minEvent W b := by
    simp only [gridEvent_inter, iInter_inter_distrib, eA, eL]
  have eBL : (⋂ n, gridEvent d W (fun t => B t ∩ L t) n) =
      (maxEvent W α₁ a₁ ∩ maxEvent W α₂ a₂) ∩ minEvent W b := by
    simp only [gridEvent_inter, iInter_inter_distrib, eB, eL]
  rw [eAL] at tAL
  rw [eBL] at tBL
  apply cond_le_of_cross hAnull hBnull hsubset
  apply le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.mul tAL (Or.inr (measure_ne_top P _)) tB (Or.inr (measure_ne_top P _)))
    (ENNReal.Tendsto.mul tA (Or.inr (measure_ne_top P _)) tBL (Or.inr (measure_ne_top P _)))
  exact Eventually.of_forall fun n => measure_gridEvent_sort hW.toIsPreBrownianReal d n
    (fun t => (hA t).inter (hL t)) hB hA (fun t => (hB t).inter (hL t)) hsets
