import OMAReductions.R_wp_rendezvous_problem_R1

-- Proof of wp-rendezvous-problem.R1.H1:
-- Exact closed-form evaluation cohatoExpectedTime = 3 / 4 of Alpern's (1995) COHATO
-- (coin half tour) strategy on UnitAddCircle, together with Borel mixed-strategy
-- admissibility yielding rendezvousValue <= 3 / 4.

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_wp_rendezvous_problem

section RendezvousCOHATO

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local instance : MeasurableSpace Route := instMeasurableSpaceRoute
local instance : BorelSpace Route := ⟨rfl⟩

local instance : SecondCountableTopology Route :=
  Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

local instance : TopologicalSpace.MetrizableSpace Route :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable Route

private lemma continuous_circlePos (a : ℝ) :
    Continuous (fun p : ℝ≥0 × UnitAddCircle × Route =>
      p.2.1 + ((a * p.2.2.val p.1 : ℝ) : UnitAddCircle)) := by
  have heval : Continuous (fun p : ℝ≥0 × UnitAddCircle × Route => p.2.2.val p.1) :=
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
      continuous_fst)
  have hmk : Continuous (fun r : ℝ => (r : UnitAddCircle)) := QuotientAddGroup.continuous_mk
  exact (continuous_fst.comp continuous_snd).add (hmk.comp (continuous_const.mul heval))

private lemma firstHit_le_coe_iff (s u : UnitAddCircle) (a b : ℝ) (f g : Route) (c : ℝ≥0) :
    firstHit s u a b f g ≤ (c : ℝ≥0∞) ↔
      ∃ t : Set.Icc (0 : ℝ≥0) c,
        s + ((a * f.val t.1 : ℝ) : UnitAddCircle) = u + ((b * g.val t.1 : ℝ) : UnitAddCircle) := by
  constructor
  · intro hle
    let H : Set ℝ≥0 :=
      { t : ℝ≥0 | s + ((a * f.val t : ℝ) : UnitAddCircle) = u + ((b * g.val t : ℝ) : UnitAddCircle) }
    have hH_closed : IsClosed H := by
      refine isClosed_eq ?_ ?_
      · exact (continuous_circlePos a).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
      · exact (continuous_circlePos b).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    let eps : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
    let K : ℕ → Set ℝ≥0 := fun n => H ∩ Set.Icc 0 (c + eps n)
    have hK_anti : ∀ n, K (n + 1) ⊆ K n := by
      intro n t ht
      refine ⟨ht.1, ht.2.1, ht.2.2.trans ?_⟩
      dsimp [eps]
      gcongr
      exact Nat.cast_le.mpr (Nat.le_succ n)
    have hK_nonempty : ∀ n, (K n).Nonempty := by
      intro n
      have heps : (0 : ℝ≥0) < eps n := by
        dsimp [eps]
        positivity
      have hlt : firstHit s u a b f g < ((c + eps n : ℝ≥0) : ℝ≥0∞) :=
        hle.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right c heps))
      rw [firstHit, iInf_lt_iff] at hlt
      rcases hlt with ⟨⟨t, ht⟩, htc⟩
      exact ⟨t, ht, zero_le, (ENNReal.coe_lt_coe.mp htc).le⟩
    have hK_closed : ∀ n, IsClosed (K n) := fun n => hH_closed.inter isClosed_Icc
    have hK0_compact : IsCompact (K 0) :=
      isCompact_Icc.of_isClosed_subset (hK_closed 0) Set.inter_subset_right
    obtain ⟨t₀, ht₀⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
        hK_anti hK_nonempty hK0_compact hK_closed
    rw [Set.mem_iInter] at ht₀
    have hhit : t₀ ∈ H := (ht₀ 0).1
    have htle : t₀ ≤ c := by
      by_contra hnot
      have hgt : (c : ℝ) < (t₀ : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_not_ge hnot)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have htn : (t₀ : ℝ) ≤ (c : ℝ) + 1 / ((n : ℝ) + 1) := by
        have h1 : (t₀ : ℝ) ≤ ((c + eps n : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr (ht₀ n).2.2
        simpa [eps] using h1
      linarith
    exact ⟨⟨t₀, zero_le, htle⟩, hhit⟩
  · rintro ⟨⟨t, _, htc⟩, hhit⟩
    exact (iInf_le _ ⟨t, hhit⟩).trans (ENNReal.coe_le_coe.mpr htc)

private lemma lowerSemicontinuous_firstHit_swapped (a b : ℝ) :
    LowerSemicontinuous
      (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
        firstHit w.2.1 w.2.2 a b w.1.1 w.1.2) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y = ⊤
  · subst hy
    have huniv :
        (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
          firstHit w.2.1 w.2.2 a b w.1.1 w.1.2) ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext w
      simp
    rw [huniv]
    exact isClosed_univ
  · lift y to ℝ≥0 using hy
    let S : Set (Set.Icc (0 : ℝ≥0) y × ((Route × Route) × (UnitAddCircle × UnitAddCircle))) :=
      { p | p.2.2.1 + ((a * p.2.1.1.val p.1.1 : ℝ) : UnitAddCircle) =
              p.2.2.2 + ((b * p.2.1.2.val p.1.1 : ℝ) : UnitAddCircle) }
    have hS_closed : IsClosed S := by
      refine isClosed_eq ?_ ?_
      · exact (continuous_circlePos a).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
              (continuous_fst.comp (continuous_fst.comp continuous_snd))))
      · exact (continuous_circlePos b).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
              (continuous_snd.comp (continuous_fst.comp continuous_snd))))
    have hpre :
        (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
          firstHit w.2.1 w.2.2 a b w.1.1 w.1.2) ⁻¹' Set.Iic (y : ℝ≥0∞) =
          Prod.snd '' S := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_image, Prod.exists, exists_eq_right, S]
      exact firstHit_le_coe_iff w.2.1 w.2.2 a b w.1.1 w.1.2 y
    have : CompactSpace (Set.Icc (0 : ℝ≥0) y) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [hpre]
    exact isClosedMap_snd_of_compactSpace _ hS_closed

private lemma measurable_expectedMeetingTime :
    Measurable (fun p : Route × Route => expectedMeetingTime p.1 p.2) := by
  unfold expectedMeetingTime
  have h11 : Measurable (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 1 1 w.1.1 w.1.2) :=
    (lowerSemicontinuous_firstHit_swapped 1 1).measurable
  have h1n : Measurable (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 1 (-1) w.1.1 w.1.2) :=
    (lowerSemicontinuous_firstHit_swapped 1 (-1)).measurable
  have hn1 : Measurable (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 (-1) 1 w.1.1 w.1.2) :=
    (lowerSemicontinuous_firstHit_swapped (-1) 1).measurable
  have hnn : Measurable (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 (-1) (-1) w.1.1 w.1.2) :=
    (lowerSemicontinuous_firstHit_swapped (-1) (-1)).measurable
  have hsum :
      Measurable (fun w : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
        (firstHit w.2.1 w.2.2 1 1 w.1.1 w.1.2 +
          firstHit w.2.1 w.2.2 1 (-1) w.1.1 w.1.2 +
            firstHit w.2.1 w.2.2 (-1) 1 w.1.1 w.1.2 +
              firstHit w.2.1 w.2.2 (-1) (-1) w.1.1 w.1.2) / 4) :=
    (((h11.add h1n).add hn1).add hnn).div_const 4
  have : IsProbabilityMeasure
      ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod
        (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    inferInstance
  exact Measurable.lintegral_prod_right' hsum

private lemma measurable_cohatoTrunc :
    ∀ (N : ℕ) (tail : ℕ → Bool),
      Measurable (fun x : ℝ => cohatoRoute (fun n => if n < N then bit x n else tail n))
  | 0, tail => by
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact measurable_const
  | N + 1, tail => by
      have hset : MeasurableSet { x : ℝ | (1 / 2 : ℝ) ≤ Int.fract (x * (2 : ℝ) ^ N) } :=
        measurableSet_Ici.preimage (measurable_fract.comp (measurable_id.mul_const _))
      have heq :
          (fun x : ℝ => cohatoRoute (fun n => if n < N + 1 then bit x n else tail n)) =
            fun x : ℝ =>
              if (1 / 2 : ℝ) ≤ Int.fract (x * (2 : ℝ) ^ N) then
                cohatoRoute (fun n => if n < N then bit x n else Function.update tail N true n)
              else
                cohatoRoute (fun n => if n < N then bit x n else Function.update tail N false n) := by
        ext1 x
        by_cases hx : (1 / 2 : ℝ) ≤ Int.fract (x * (2 : ℝ) ^ N)
        · rw [if_pos hx]
          congr 1
          ext1 n
          by_cases hn : n < N
          · have hn1 : n < N + 1 := Nat.lt_succ_of_lt hn
            simp [hn, hn1]
          · by_cases hne : n = N
            · subst hne
              have hbit : bit x n = true := decide_eq_true hx
              simp [hbit]
            · have hn1 : ¬ n < N + 1 := by omega
              simp [hn, hn1, Function.update, hne]
        · rw [if_neg hx]
          congr 1
          ext1 n
          by_cases hn : n < N
          · have hn1 : n < N + 1 := Nat.lt_succ_of_lt hn
            simp [hn, hn1]
          · by_cases hne : n = N
            · subst hne
              have hbit : bit x n = false := decide_eq_false hx
              simp [hbit]
            · have hn1 : ¬ n < N + 1 := by omega
              simp [hn, hn1, Function.update, hne]
      rw [heq]
      exact Measurable.ite hset (measurable_cohatoTrunc N _) (measurable_cohatoTrunc N _)

private lemma cohatoCoord_congr_of_lt {σ₁ σ₂ : ℕ → Bool} {t : ℝ≥0} {N : ℕ}
    (ht : halfTours t < N) (hσ : ∀ i < N, σ₁ i = σ₂ i) :
    cohatoCoord σ₁ t = cohatoCoord σ₂ t := by
  have hpref : prefixSum σ₁ (halfTours t) = prefixSum σ₂ (halfTours t) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [dir, dir, hσ i (hi.trans ht)]
  have hdir : dir σ₁ (halfTours t) = dir σ₂ (halfTours t) := by
    rw [dir, dir, hσ _ ht]
  simp [cohatoCoord, hpref, hdir]

private lemma measurable_cohatoBit : Measurable (fun x : ℝ => cohatoRoute (bit x)) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N x => cohatoRoute (fun n => if n < N then bit x n else false))
    (fun N => measurable_cohatoTrunc N (fun _ => false)) ?_
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_subtype_rng, ContinuousMap.tendsto_compactOpen_iff_forall]
  intro K hK
  obtain ⟨B, hB⟩ := hK.bddAbove
  refine tendsto_atTop_of_eventually_const (i₀ := halfTours B + 1) fun N hN => ?_
  ext ⟨t, htK⟩
  have htB : (t : ℝ) ≤ (B : ℝ) := NNReal.coe_le_coe.mpr (hB htK)
  have hht : halfTours t < N := by
    have hle : halfTours t ≤ halfTours B :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left htB (by positivity))
    omega
  exact cohatoCoord_congr_of_lt hht fun i hi => if_pos hi

private lemma measurable_expectedMeetingTime_right (f : Route) :
    Measurable (fun g : Route => expectedMeetingTime f g) := by
  unfold expectedMeetingTime
  have h11 : Measurable (fun w : Route × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 1 1 f w.1) :=
    ((lowerSemicontinuous_firstHit_swapped 1 1).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
  have h1n : Measurable (fun w : Route × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 1 (-1) f w.1) :=
    ((lowerSemicontinuous_firstHit_swapped 1 (-1)).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
  have hn1 : Measurable (fun w : Route × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 (-1) 1 f w.1) :=
    ((lowerSemicontinuous_firstHit_swapped (-1) 1).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
  have hnn : Measurable (fun w : Route × (UnitAddCircle × UnitAddCircle) =>
      firstHit w.2.1 w.2.2 (-1) (-1) f w.1) :=
    ((lowerSemicontinuous_firstHit_swapped (-1) (-1)).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
  have hsum :
      Measurable (fun w : Route × (UnitAddCircle × UnitAddCircle) =>
        (firstHit w.2.1 w.2.2 1 1 f w.1 +
          firstHit w.2.1 w.2.2 1 (-1) f w.1 +
            firstHit w.2.1 w.2.2 (-1) 1 f w.1 +
              firstHit w.2.1 w.2.2 (-1) (-1) f w.1) / 4) :=
    (((h11.add h1n).add hn1).add hnn).div_const 4
  have : IsProbabilityMeasure
      ((AddCircle.haarAddCircle : Measure UnitAddCircle).prod
        (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    inferInstance
  exact Measurable.lintegral_prod_right' hsum

private lemma rendezvousValue_le_expectedTime_cohato :
    rendezvousValue ≤
      expectedTime (Measure.map (fun x : ℝ => cohatoRoute (bit x))
        (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let μ : Measure Route := Measure.map (fun x : ℝ => cohatoRoute (bit x)) ν
  have hμ_prob : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map measurable_cohatoBit.aemeasurable
  unfold rendezvousValue
  exact iInf_le (fun q : { μ : Measure Route // IsProbabilityMeasure μ } => expectedTime q.val)
    ⟨μ, hμ_prob⟩

private lemma expectedTime_cohato_eq :
    expectedTime (Measure.map (fun x : ℝ => cohatoRoute (bit x))
      (volume.restrict (Set.Icc (0 : ℝ) 1))) = cohatoExpectedTime := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let μ : Measure Route := Measure.map (fun x : ℝ => cohatoRoute (bit x)) ν
  have hμ_prob : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map measurable_cohatoBit.aemeasurable
  change expectedTime μ = cohatoExpectedTime
  unfold expectedTime cohatoExpectedTime
  rw [lintegral_prod (fun p : Route × Route => expectedMeetingTime p.1 p.2)
    measurable_expectedMeetingTime.aemeasurable]
  have houter_meas : Measurable (fun f : Route => ∫⁻ g : Route, expectedMeetingTime f g ∂μ) :=
    Measurable.lintegral_prod_right' (f := fun p : Route × Route => expectedMeetingTime p.1 p.2)
      measurable_expectedMeetingTime
  rw [lintegral_map (f := fun f : Route => ∫⁻ g : Route, expectedMeetingTime f g ∂μ)
    (g := fun x : ℝ => cohatoRoute (bit x)) houter_meas measurable_cohatoBit]
  refine lintegral_congr fun x => ?_
  exact lintegral_map (f := fun g : Route => expectedMeetingTime (cohatoRoute (bit x)) g)
    (g := fun y : ℝ => cohatoRoute (bit y))
    (measurable_expectedMeetingTime_right (cohatoRoute (bit x))) measurable_cohatoBit

private lemma haarAddCircle_singleton (x : UnitAddCircle) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) {x} = 0 := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hvol, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

private lemma haarAddCircle_prod_diagonal :
    (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
      Measure (UnitAddCircle × UnitAddCircle)) { q | q.1 = q.2 } = 0 := by
  have hmeas : MeasurableSet { q : UnitAddCircle × UnitAddCircle | q.1 = q.2 } :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  have hslice : ∀ s : UnitAddCircle,
      (AddCircle.haarAddCircle : Measure UnitAddCircle)
        (Prod.mk s ⁻¹' { q : UnitAddCircle × UnitAddCircle | q.1 = q.2 }) = 0 := by
    intro s
    have hset : Prod.mk s ⁻¹' { q : UnitAddCircle × UnitAddCircle | q.1 = q.2 } = {s} := by
      ext u
      simp [eq_comm]
    rw [hset]
    exact haarAddCircle_singleton s
  simp_rw [hslice]
  simp

private lemma coe_eq_coe_iff_int (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ m : ℤ, y - x = (m : ℝ) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm' : (m : ℝ) * 1 = -x + y := by simpa [zsmul_eq_mul] using hm
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul]
    linarith

private lemma exists_lift_Ioo_of_ne {s u : UnitAddCircle} (hsu : s ≠ u) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ (d : UnitAddCircle) = u - s := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (u - s)
  let d : ℝ := Int.fract r
  have hd_eq : (d : UnitAddCircle) = u - s := by
    rw [← hr]
    exact (coe_eq_coe_iff_int d r).mpr ⟨⌊r⌋, by dsimp [d]; rw [Int.fract]; ring⟩
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hsu
    have hus : u - s = 0 := by
      rw [← hd_eq, hd0]
      exact QuotientAddGroup.mk_zero _
    exact (sub_eq_zero.mp hus).symm
  exact ⟨d, lt_of_le_of_ne (Int.fract_nonneg r) hd_ne.symm, Int.fract_lt_one r, hd_eq⟩

private lemma dir_eq_one_or_neg_one (σ : ℕ → Bool) (k : ℕ) :
    dir σ k = 1 ∨ dir σ k = -1 := by
  unfold dir
  split_ifs <;> simp

private lemma mul_sign_eq_one_or_neg_one {a e : ℝ}
    (ha : a = 1 ∨ a = -1) (he : e = 1 ∨ e = -1) :
    a * e = 1 ∨ a * e = -1 := by
  rcases ha with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

private lemma coe_sign_half {e : ℝ} (he : e = 1 ∨ e = -1) :
    ((e * (1 / 2) : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rcases he with rfl | rfl
  · norm_num
  · exact (coe_eq_coe_iff_int _ _).mpr ⟨1, by norm_num⟩

private lemma coe_mul_prefixSum (σ : ℕ → Bool) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    ∀ k : ℕ, ((a * prefixSum σ k : ℝ) : UnitAddCircle) = k • ((1 / 2 : ℝ) : UnitAddCircle)
  | 0 => by
      simp [prefixSum]
  | k + 1 => by
      have hstep : a * prefixSum σ (k + 1) =
          a * prefixSum σ k + (a * dir σ k) * (1 / 2) := by
        rw [prefixSum, Finset.sum_range_succ, ← prefixSum]
        ring
      rw [hstep, QuotientAddGroup.mk_add, coe_mul_prefixSum σ ha k,
        coe_sign_half (mul_sign_eq_one_or_neg_one ha (dir_eq_one_or_neg_one σ k)),
        succ_nsmul]

private lemma coe_mul_cohatoCoord (σ : ℕ → Bool) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (k : ℕ) (t : ℝ≥0) (hk1 : (k : ℝ) / 2 ≤ (t : ℝ)) (hk2 : (t : ℝ) ≤ ((k : ℝ) + 1) / 2) :
    ((a * cohatoCoord σ t : ℝ) : UnitAddCircle) =
      k • ((1 / 2 : ℝ) : UnitAddCircle) +
        (((a * dir σ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) := by
  rcases lt_or_eq_of_le hk2 with hlt | heq
  · have hht : halfTours t = k := by
      rw [halfTours, Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    have hcoord : a * cohatoCoord σ t =
        a * prefixSum σ k + (a * dir σ k) * ((t : ℝ) - (k : ℝ) / 2) := by
      simp [cohatoCoord, hht]
      ring
    rw [hcoord, QuotientAddGroup.mk_add, coe_mul_prefixSum σ ha k]
  · have hht : halfTours t = k + 1 := by
      have h2t : (2 : ℝ) * (t : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      rw [halfTours, h2t, Nat.floor_natCast]
    have hcoord : cohatoCoord σ t = prefixSum σ k + dir σ k * (1 / 2) := by
      have hzero : (t : ℝ) - ((k + 1 : ℕ) : ℝ) / 2 = 0 := by
        push_cast
        linarith
      rw [cohatoCoord, hht, hzero, mul_zero, add_zero, prefixSum, Finset.sum_range_succ,
        ← prefixSum]
    have hmul : a * cohatoCoord σ t =
        a * prefixSum σ k + (a * dir σ k) * ((t : ℝ) - (k : ℝ) / 2) := by
      rw [hcoord, heq]
      ring
    rw [hmul, QuotientAddGroup.mk_add, coe_mul_prefixSum σ ha k]

private lemma hit_on_halfTour_iff {s u : UnitAddCircle} {d : ℝ}
    (hd : (d : UnitAddCircle) = u - s) (σ₁ σ₂ : ℕ → Bool)
    {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (k : ℕ) (t : ℝ≥0) (hk1 : (k : ℝ) / 2 ≤ (t : ℝ)) (hk2 : (t : ℝ) ≤ ((k : ℝ) + 1) / 2) :
    s + ((a * (cohatoRoute σ₁).val t : ℝ) : UnitAddCircle) =
        u + ((b * (cohatoRoute σ₂).val t : ℝ) : UnitAddCircle) ↔
      (((a * dir σ₁ k - b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) =
        (d : UnitAddCircle) := by
  change s + ((a * cohatoCoord σ₁ t : ℝ) : UnitAddCircle) =
      u + ((b * cohatoCoord σ₂ t : ℝ) : UnitAddCircle) ↔ _
  rw [coe_mul_cohatoCoord σ₁ ha k t hk1 hk2, coe_mul_cohatoCoord σ₂ hb k t hk1 hk2]
  have hsub :
      (((a * dir σ₁ k - b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) =
        (((a * dir σ₁ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) -
          (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_sub]
    congr 1
    ring
  rw [hsub, hd]
  constructor <;> intro h
  · calc
      (((a * dir σ₁ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) -
          (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle)
        = (s + (k • ((1 / 2 : ℝ) : UnitAddCircle) +
            (((a * dir σ₁ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle))) -
          (s + (k • ((1 / 2 : ℝ) : UnitAddCircle) +
            (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle))) := by abel
      _ = (u + (k • ((1 / 2 : ℝ) : UnitAddCircle) +
            (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle))) -
          (s + (k • ((1 / 2 : ℝ) : UnitAddCircle) +
            (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle))) := by rw [h]
      _ = u - s := by abel
  · calc
      s + (k • ((1 / 2 : ℝ) : UnitAddCircle) +
          (((a * dir σ₁ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle))
        = s + k • ((1 / 2 : ℝ) : UnitAddCircle) +
            ((((a * dir σ₁ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) -
              (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle)) +
            (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) := by abel
      _ = s + k • ((1 / 2 : ℝ) : UnitAddCircle) + (u - s) +
            (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle) := by rw [h]
      _ = u + (k • ((1 / 2 : ℝ) : UnitAddCircle) +
            (((b * dir σ₂ k) * ((t : ℝ) - (k : ℝ) / 2) : ℝ) : UnitAddCircle)) := by abel

private lemma firstHit_cohato_of_first_mismatch {s u : UnitAddCircle} {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hd : (d : UnitAddCircle) = u - s)
    (σ₁ σ₂ : ℕ → Bool) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (k₀ : ℕ) (hprev : ∀ j < k₀, a * dir σ₁ j = b * dir σ₂ j)
    (hdiff : a * dir σ₁ k₀ ≠ b * dir σ₂ k₀) :
    firstHit s u a b (cohatoRoute σ₁) (cohatoRoute σ₂) =
      ENNReal.ofReal ((k₀ : ℝ) / 2 + (if a * dir σ₁ k₀ = 1 then d / 2 else (1 - d) / 2)) := by
  let τ₀ : ℝ := if a * dir σ₁ k₀ = 1 then d / 2 else (1 - d) / 2
  have hτ₀_nonneg : 0 ≤ τ₀ := by
    dsimp [τ₀]
    split_ifs <;> linarith
  have hτ₀_le : τ₀ ≤ 1 / 2 := by
    dsimp [τ₀]
    split_ifs <;> linarith
  let t₀ : ℝ≥0 := ⟨(k₀ : ℝ) / 2 + τ₀, by positivity⟩
  have ht₀_coe : (t₀ : ℝ≥0∞) = ENNReal.ofReal ((k₀ : ℝ) / 2 + τ₀) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  rw [← ht₀_coe]
  have he₁ : a * dir σ₁ k₀ = 1 ∨ a * dir σ₁ k₀ = -1 :=
    mul_sign_eq_one_or_neg_one ha (dir_eq_one_or_neg_one σ₁ k₀)
  have he₂ : b * dir σ₂ k₀ = 1 ∨ b * dir σ₂ k₀ = -1 :=
    mul_sign_eq_one_or_neg_one hb (dir_eq_one_or_neg_one σ₂ k₀)
  have hhit_iff_k₀ : ∀ (t : ℝ≥0), (k₀ : ℝ) / 2 ≤ (t : ℝ) → (t : ℝ) ≤ ((k₀ : ℝ) + 1) / 2 →
      (s + ((a * (cohatoRoute σ₁).val t : ℝ) : UnitAddCircle) =
          u + ((b * (cohatoRoute σ₂).val t : ℝ) : UnitAddCircle) ↔
        (t : ℝ) - (k₀ : ℝ) / 2 = τ₀) := by
    intro t h1 h2
    rw [hit_on_halfTour_iff hd σ₁ σ₂ ha hb k₀ t h1 h2]
    set τ : ℝ := (t : ℝ) - (k₀ : ℝ) / 2
    have hτ_def : τ = (t : ℝ) - (k₀ : ℝ) / 2 := rfl
    have hτ1 : 0 ≤ τ := by linarith
    have hτ2 : τ ≤ 1 / 2 := by linarith
    rcases he₁ with h_e1 | h_e1 <;> rcases he₂ with h_e2 | h_e2
    · exfalso; exact hdiff (h_e1.trans h_e2.symm)
    · have hτ₀_eq : τ₀ = d / 2 := if_pos h_e1
      rw [h_e1, h_e2, hτ₀_eq, coe_eq_coe_iff_int]
      constructor
      · rintro ⟨m, hm⟩
        have hm1 : (-1 : ℝ) < (m : ℝ) := by linarith
        have hm2 : (m : ℝ) < (1 : ℝ) := by linarith
        have hm1' : (-1 : ℤ) < m := by exact_mod_cast hm1
        have hm2' : m < (1 : ℤ) := by exact_mod_cast hm2
        have hm0 : m = 0 := by omega
        rw [hm0] at hm
        norm_num at hm
        linarith
      · intro hτ
        exact ⟨0, by norm_num; linarith⟩
    · have h_not1 : a * dir σ₁ k₀ ≠ 1 := by linarith
      have hτ₀_eq : τ₀ = (1 - d) / 2 := if_neg h_not1
      rw [h_e1, h_e2, hτ₀_eq, coe_eq_coe_iff_int]
      constructor
      · rintro ⟨m, hm⟩
        have hm1 : (0 : ℝ) < (m : ℝ) := by linarith
        have hm2 : (m : ℝ) < (2 : ℝ) := by linarith
        have hm1' : (0 : ℤ) < m := by exact_mod_cast hm1
        have hm2' : m < (2 : ℤ) := by exact_mod_cast hm2
        have hm0 : m = 1 := by omega
        rw [hm0] at hm
        norm_num at hm
        linarith
      · intro hτ
        exact ⟨1, by norm_num; linarith⟩
    · exfalso; exact hdiff (h_e1.trans h_e2.symm)
  have ht₀_hit :
      s + ((a * (cohatoRoute σ₁).val t₀ : ℝ) : UnitAddCircle) =
        u + ((b * (cohatoRoute σ₂).val t₀ : ℝ) : UnitAddCircle) := by
    have h1 : (k₀ : ℝ) / 2 ≤ (t₀ : ℝ) := by change (k₀ : ℝ) / 2 ≤ (k₀ : ℝ) / 2 + τ₀; linarith
    have h2 : (t₀ : ℝ) ≤ ((k₀ : ℝ) + 1) / 2 := by
      change (k₀ : ℝ) / 2 + τ₀ ≤ ((k₀ : ℝ) + 1) / 2
      linarith
    rw [hhit_iff_k₀ t₀ h1 h2]
    change ((k₀ : ℝ) / 2 + τ₀) - (k₀ : ℝ) / 2 = τ₀
    ring
  rw [firstHit]
  refine le_antisymm
    (iInf_le (fun x : { t : ℝ≥0 //
        s + ((a * (cohatoRoute σ₁).val t : ℝ) : UnitAddCircle) =
          u + ((b * (cohatoRoute σ₂).val t : ℝ) : UnitAddCircle) } => (x.val : ℝ≥0∞))
      ⟨t₀, ht₀_hit⟩)
    (le_iInf ?_)
  rintro ⟨t, ht⟩
  rcases lt_trichotomy (t : ℝ) ((k₀ : ℝ) / 2) with hlt | heq_or_gt
  · exfalso
    let j := halfTours t
    have hjB := halfTours_bounds t
    have hjk : j < k₀ := by
      have hjr : (j : ℝ) < (k₀ : ℝ) := by linarith [hjB.1]
      exact_mod_cast hjr
    have hhit_j := (hit_on_halfTour_iff hd σ₁ σ₂ ha hb j t hjB.1 (by linarith [hjB.2])).mp ht
    rw [hprev j hjk, sub_self, zero_mul] at hhit_j
    obtain ⟨m, hm⟩ := (coe_eq_coe_iff_int 0 d).mp hhit_j
    have hm1 : (0 : ℝ) < (m : ℝ) := by linarith
    have hm2 : (m : ℝ) < (1 : ℝ) := by linarith
    have hm1' : (0 : ℤ) < m := by exact_mod_cast hm1
    have hm2' : m < (1 : ℤ) := by exact_mod_cast hm2
    omega
  · have hge : (k₀ : ℝ) / 2 ≤ (t : ℝ) := by
      rcases heq_or_gt with h | h <;> linarith
    rcases le_or_gt (t : ℝ) (((k₀ : ℝ) + 1) / 2) with hle | hgt
    · have hτ_eq := (hhit_iff_k₀ t hge hle).mp ht
      have hteq : (t₀ : ℝ) ≤ (t : ℝ) := by
        change (k₀ : ℝ) / 2 + τ₀ ≤ (t : ℝ)
        linarith
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hteq)
    · have htle : (t₀ : ℝ) ≤ (t : ℝ) := by
        change (k₀ : ℝ) / 2 + τ₀ ≤ (t : ℝ)
        linarith
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp htle)

private lemma expectedMeetingTime_cohato_eq {σ₁ σ₂ : ℕ → Bool}
    (h_diff : ∃ k, σ₁ k ≠ σ₂ k) (h_same : ∃ k, σ₁ k = σ₂ k) :
    expectedMeetingTime (cohatoRoute σ₁) (cohatoRoute σ₂) =
      ((Nat.find h_diff : ℝ≥0∞) + (Nat.find h_same : ℝ≥0∞) + 1) / 4 := by
  let k₁ := Nat.find h_diff
  let k₂ := Nat.find h_same
  have hk₁_spec : σ₁ k₁ ≠ σ₂ k₁ := Nat.find_spec h_diff
  have hk₁_min : ∀ j < k₁, σ₁ j = σ₂ j := fun j hj =>
    Decidable.of_not_not (Nat.find_min h_diff hj)
  have hk₂_spec : σ₁ k₂ = σ₂ k₂ := Nat.find_spec h_same
  have hk₂_min : ∀ j < k₂, σ₁ j ≠ σ₂ j := fun j hj => Nat.find_min h_same hj
  have hpoint : ∀ s u : UnitAddCircle, s ≠ u →
      (firstHit s u 1 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
        firstHit s u 1 (-1) (cohatoRoute σ₁) (cohatoRoute σ₂) +
          firstHit s u (-1) 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
            firstHit s u (-1) (-1) (cohatoRoute σ₁) (cohatoRoute σ₂)) / 4 =
        ((k₁ : ℝ≥0∞) + (k₂ : ℝ≥0∞) + 1) / 4 := by
    intro s u hsu
    obtain ⟨d, hd0, hd1, hd⟩ := exists_lift_Ioo_of_ne hsu
    have hdir_eq_iff : ∀ j, dir σ₁ j = dir σ₂ j ↔ σ₁ j = σ₂ j := by
      intro j
      cases h1 : σ₁ j <;> cases h2 : σ₂ j <;> simp [dir, h1, h2] <;> norm_num
    have hdir_opp_iff : ∀ j, dir σ₁ j = -dir σ₂ j ↔ σ₁ j ≠ σ₂ j := by
      intro j
      cases h1 : σ₁ j <;> cases h2 : σ₂ j <;> simp [dir, h1, h2] <;> norm_num
    have h11 := firstHit_cohato_of_first_mismatch hd0 hd1 hd σ₁ σ₂ (Or.inl rfl) (Or.inl rfl) k₁
      (fun j hj => by simp [(hdir_eq_iff j).mpr (hk₁_min j hj)])
      (by simp [(hdir_eq_iff k₁).not.mpr hk₁_spec])
    have hnn := firstHit_cohato_of_first_mismatch hd0 hd1 hd σ₁ σ₂ (Or.inr rfl) (Or.inr rfl) k₁
      (fun j hj => by simp [(hdir_eq_iff j).mpr (hk₁_min j hj)])
      (by
        intro h
        apply (hdir_eq_iff k₁).not.mpr hk₁_spec
        linarith)
    have h1n := firstHit_cohato_of_first_mismatch hd0 hd1 hd σ₁ σ₂ (Or.inl rfl) (Or.inr rfl) k₂
      (fun j hj => by
        have hopp := (hdir_opp_iff j).mpr (hk₂_min j hj)
        linarith)
      (by
        have hsame := (hdir_eq_iff k₂).mpr hk₂_spec
        have hne0 := dir_eq_one_or_neg_one σ₂ k₂
        rcases hne0 with h2 | h2 <;> linarith)
    have hn1 := firstHit_cohato_of_first_mismatch hd0 hd1 hd σ₁ σ₂ (Or.inr rfl) (Or.inl rfl) k₂
      (fun j hj => by
        have hopp := (hdir_opp_iff j).mpr (hk₂_min j hj)
        linarith)
      (by
        have hsame := (hdir_eq_iff k₂).mpr hk₂_spec
        have hne0 := dir_eq_one_or_neg_one σ₂ k₂
        rcases hne0 with h2 | h2 <;> linarith)
    have hsum1 :
        firstHit s u 1 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
          firstHit s u (-1) (-1) (cohatoRoute σ₁) (cohatoRoute σ₂) =
            ENNReal.ofReal ((k₁ : ℝ) + 1 / 2) := by
      rw [h11, hnn]
      rcases dir_eq_one_or_neg_one σ₁ k₁ with h1 | h1
      · have h_1 : (1 : ℝ) * dir σ₁ k₁ = 1 := by linarith
        have h_2 : (-1 : ℝ) * dir σ₁ k₁ ≠ 1 := by linarith
        rw [if_pos h_1, if_neg h_2,
          ← ENNReal.ofReal_add (by linarith [Nat.cast_nonneg (α := ℝ) k₁])
            (by linarith [Nat.cast_nonneg (α := ℝ) k₁])]
        congr 1
        ring
      · have h_1 : (1 : ℝ) * dir σ₁ k₁ ≠ 1 := by linarith
        have h_2 : (-1 : ℝ) * dir σ₁ k₁ = 1 := by linarith
        rw [if_neg h_1, if_pos h_2,
          ← ENNReal.ofReal_add (by linarith [Nat.cast_nonneg (α := ℝ) k₁])
            (by linarith [Nat.cast_nonneg (α := ℝ) k₁])]
        congr 1
        ring
    have hsum2 :
        firstHit s u 1 (-1) (cohatoRoute σ₁) (cohatoRoute σ₂) +
          firstHit s u (-1) 1 (cohatoRoute σ₁) (cohatoRoute σ₂) =
            ENNReal.ofReal ((k₂ : ℝ) + 1 / 2) := by
      rw [h1n, hn1]
      rcases dir_eq_one_or_neg_one σ₁ k₂ with h1 | h1
      · have h_1 : (1 : ℝ) * dir σ₁ k₂ = 1 := by linarith
        have h_2 : (-1 : ℝ) * dir σ₁ k₂ ≠ 1 := by linarith
        rw [if_pos h_1, if_neg h_2,
          ← ENNReal.ofReal_add (by linarith [Nat.cast_nonneg (α := ℝ) k₂])
            (by linarith [Nat.cast_nonneg (α := ℝ) k₂])]
        congr 1
        ring
      · have h_1 : (1 : ℝ) * dir σ₁ k₂ ≠ 1 := by linarith
        have h_2 : (-1 : ℝ) * dir σ₁ k₂ = 1 := by linarith
        rw [if_neg h_1, if_pos h_2,
          ← ENNReal.ofReal_add (by linarith [Nat.cast_nonneg (α := ℝ) k₂])
            (by linarith [Nat.cast_nonneg (α := ℝ) k₂])]
        congr 1
        ring
    have hrearr :
        firstHit s u 1 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
          firstHit s u 1 (-1) (cohatoRoute σ₁) (cohatoRoute σ₂) +
            firstHit s u (-1) 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
              firstHit s u (-1) (-1) (cohatoRoute σ₁) (cohatoRoute σ₂) =
        (firstHit s u 1 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
          firstHit s u (-1) (-1) (cohatoRoute σ₁) (cohatoRoute σ₂)) +
        (firstHit s u 1 (-1) (cohatoRoute σ₁) (cohatoRoute σ₂) +
          firstHit s u (-1) 1 (cohatoRoute σ₁) (cohatoRoute σ₂)) := by
      ac_rfl
    rw [hrearr, hsum1, hsum2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hcoe : ENNReal.ofReal (((k₁ : ℝ) + 1 / 2) + ((k₂ : ℝ) + 1 / 2)) =
        (k₁ : ℝ≥0∞) + (k₂ : ℝ≥0∞) + 1 := by
      have hring : ((k₁ : ℝ) + 1 / 2) + ((k₂ : ℝ) + 1 / 2) = (k₁ : ℝ) + (k₂ : ℝ) + 1 := by ring
      rw [hring, ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [hcoe]
  let μc : Measure (UnitAddCircle × UnitAddCircle) :=
    AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
  have hae : ∀ᵐ q ∂μc,
      (firstHit q.1 q.2 1 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
        firstHit q.1 q.2 1 (-1) (cohatoRoute σ₁) (cohatoRoute σ₂) +
          firstHit q.1 q.2 (-1) 1 (cohatoRoute σ₁) (cohatoRoute σ₂) +
            firstHit q.1 q.2 (-1) (-1) (cohatoRoute σ₁) (cohatoRoute σ₂)) / 4 =
        ((k₁ : ℝ≥0∞) + (k₂ : ℝ≥0∞) + 1) / 4 := by
    rw [ae_iff]
    refine measure_mono_null (t := { q : UnitAddCircle × UnitAddCircle | q.1 = q.2 }) ?_
      haarAddCircle_prod_diagonal
    intro q hq
    by_contra hne
    exact hq (hpoint q.1 q.2 hne)
  rw [expectedMeetingTime, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

private noncomputable def dyadicLeft (τ : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (if τ j then (1 : ℝ) else 0) / (2 : ℝ) ^ (j + 1)

private lemma dyadicLeft_bounds (τ : ℕ → Bool) :
    ∀ N : ℕ, 0 ≤ dyadicLeft τ N ∧ dyadicLeft τ N + 1 / (2 : ℝ) ^ N ≤ 1
  | 0 => by simp [dyadicLeft]
  | N + 1 => by
      obtain ⟨h1, h2⟩ := dyadicLeft_bounds τ N
      have hstep : dyadicLeft τ (N + 1) =
          dyadicLeft τ N + (if τ N then (1 : ℝ) else 0) / (2 : ℝ) ^ (N + 1) := by
        simp [dyadicLeft, Finset.sum_range_succ]
      have hhalf : 1 / (2 : ℝ) ^ (N + 1) + 1 / (2 : ℝ) ^ (N + 1) = 1 / (2 : ℝ) ^ N := by
        rw [pow_succ]
        ring
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (N + 1) := by positivity
      rw [hstep]
      cases hτ : τ N <;>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_div, add_zero] <;>
        constructor <;> linarith

private lemma dyadicLeft_mul_two_pow_int (τ : ℕ → Bool) :
    ∀ N : ℕ, ∃ M : ℤ, dyadicLeft τ N * (2 : ℝ) ^ N = (M : ℝ)
  | 0 => ⟨0, by simp [dyadicLeft]⟩
  | N + 1 => by
      obtain ⟨M, hM⟩ := dyadicLeft_mul_two_pow_int τ N
      refine ⟨2 * M + (if τ N then 1 else 0), ?_⟩
      have hstep : dyadicLeft τ (N + 1) =
          dyadicLeft τ N + (if τ N then (1 : ℝ) else 0) / (2 : ℝ) ^ (N + 1) := by
        simp [dyadicLeft, Finset.sum_range_succ]
      have hpow : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
      have hcalc : dyadicLeft τ (N + 1) * (2 : ℝ) ^ (N + 1) =
          (dyadicLeft τ N * (2 : ℝ) ^ N) * 2 + (if τ N then (1 : ℝ) else 0) := by
        rw [hstep, add_mul, div_mul_cancel₀ _ hpow, pow_succ]
        ring
      rw [hcalc, hM]
      split_ifs <;> push_cast <;> ring

private lemma mem_dyadicIco_iff_forall_bit_eq (τ : ℕ → Bool) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∀ N : ℕ, (∀ j < N, bit y j = τ j) ↔
      y ∈ Set.Ico (dyadicLeft τ N) (dyadicLeft τ N + 1 / (2 : ℝ) ^ N)
  | 0 => by
      simp [dyadicLeft, hy0, hy1]
  | N + 1 => by
      have ih := mem_dyadicIco_iff_forall_bit_eq τ hy0 hy1 N
      have hstep : dyadicLeft τ (N + 1) =
          dyadicLeft τ N + (if τ N then (1 : ℝ) else 0) / (2 : ℝ) ^ (N + 1) := by
        simp [dyadicLeft, Finset.sum_range_succ]
      have hhalf : 1 / (2 : ℝ) ^ (N + 1) + 1 / (2 : ℝ) ^ (N + 1) = 1 / (2 : ℝ) ^ N := by
        rw [pow_succ]
        ring
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hfract_on : dyadicLeft τ N ≤ y → y < dyadicLeft τ N + 1 / (2 : ℝ) ^ N →
          Int.fract (y * (2 : ℝ) ^ N) = (y - dyadicLeft τ N) * (2 : ℝ) ^ N := by
        intro hL hR
        obtain ⟨M, hM⟩ := dyadicLeft_mul_two_pow_int τ N
        have hML : (M : ℝ) ≤ y * (2 : ℝ) ^ N := by
          rw [← hM]
          exact mul_le_mul_of_nonneg_right hL hpow_pos.le
        have hMR : y * (2 : ℝ) ^ N < (M : ℝ) + 1 := by
          have h1 : (dyadicLeft τ N + 1 / (2 : ℝ) ^ N) * (2 : ℝ) ^ N = (M : ℝ) + 1 := by
            rw [add_mul, hM, div_mul_cancel₀ _ hpow_pos.ne']
          rw [← h1]
          exact mul_lt_mul_of_pos_right hR hpow_pos
        have hfl : ⌊y * (2 : ℝ) ^ N⌋ = M := Int.floor_eq_iff.mpr ⟨hML, hMR⟩
        rw [Int.fract, hfl, ← hM]
        ring
      have hforall : (∀ j < N + 1, bit y j = τ j) ↔
          (∀ j < N, bit y j = τ j) ∧ bit y N = τ N := by
        constructor
        · intro h
          exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h N (Nat.lt_succ_self N)⟩
        · rintro ⟨hlt, heq⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact hlt j h
          · exact heq
      rw [hforall, ih]
      constructor
      · rintro ⟨⟨hL, hR⟩, hbitN⟩
        have hfr := hfract_on hL hR
        rw [Set.mem_Ico, hstep]
        cases hτ : τ N
        · simp only [hτ, Bool.false_eq_true, ↓reduceIte, zero_div, add_zero] at hbitN ⊢
          have hnot : ¬ (1 / 2 : ℝ) ≤ Int.fract (y * (2 : ℝ) ^ N) := by
            simpa [bit] using hbitN
          rw [hfr, not_le] at hnot
          have hyR : y < dyadicLeft τ N + 1 / (2 : ℝ) ^ (N + 1) := by
            have hdiv : (1 / 2 : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ (N + 1) := by
              rw [pow_succ]
              ring
            have hlt' : y - dyadicLeft τ N < (1 / 2 : ℝ) / (2 : ℝ) ^ N :=
              (lt_div_iff₀ hpow_pos).mpr hnot
            linarith
          exact ⟨hL, hyR⟩
        · simp only [hτ, ↓reduceIte] at hbitN ⊢
          have hge : (1 / 2 : ℝ) ≤ Int.fract (y * (2 : ℝ) ^ N) := by
            simpa [bit] using hbitN
          rw [hfr] at hge
          have hyL : dyadicLeft τ N + 1 / (2 : ℝ) ^ (N + 1) ≤ y := by
            have hdiv : (1 / 2 : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ (N + 1) := by
              rw [pow_succ]
              ring
            have hle' : (1 / 2 : ℝ) / (2 : ℝ) ^ N ≤ y - dyadicLeft τ N :=
              (div_le_iff₀ hpow_pos).mpr hge
            linarith
          exact ⟨hyL, by linarith⟩
      · intro hyN1
        rw [Set.mem_Ico, hstep] at hyN1
        have hsub : dyadicLeft τ N ≤ y ∧ y < dyadicLeft τ N + 1 / (2 : ℝ) ^ N := by
          cases hτ : τ N <;> simp only [hτ, Bool.false_eq_true, ↓reduceIte, zero_div, add_zero] at hyN1
          · exact ⟨hyN1.1, by linarith⟩
          · exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (N + 1) by positivity], by linarith⟩
        refine ⟨hsub, ?_⟩
        have hfr := hfract_on hsub.1 hsub.2
        have hdiv : (1 / 2 : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ (N + 1) := by
          rw [pow_succ]
          ring
        cases hτ : τ N <;> simp only [hτ, Bool.false_eq_true, ↓reduceIte, zero_div, add_zero] at hyN1
        · simp only [bit, hfr, decide_eq_false_iff_not, not_le]
          have hlt' : y - dyadicLeft τ N < (1 / 2 : ℝ) / (2 : ℝ) ^ N := by linarith
          exact (lt_div_iff₀ hpow_pos).mp hlt'
        · simp only [bit, hfr, decide_eq_true_eq]
          have hle' : (1 / 2 : ℝ) / (2 : ℝ) ^ N ≤ y - dyadicLeft τ N := by linarith
          exact (div_le_iff₀ hpow_pos).mp hle'

private lemma dyadicIco_eq (τ : ℕ → Bool) (N : ℕ) :
    { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j < N, bit y j = τ j } =
      Set.Ico (dyadicLeft τ N) (dyadicLeft τ N + 1 / (2 : ℝ) ^ N) := by
  obtain ⟨hB1, hB2⟩ := dyadicLeft_bounds τ N
  ext y
  constructor
  · rintro ⟨hy0, hy1, hbits⟩
    exact (mem_dyadicIco_iff_forall_bit_eq τ hy0 hy1 N).mp hbits
  · intro hy
    have hy0 : 0 ≤ y := hB1.trans hy.1
    have hy1 : y < 1 := hy.2.trans_le hB2
    exact ⟨hy0, hy1, (mem_dyadicIco_iff_forall_bit_eq τ hy0 hy1 N).mpr hy⟩

private lemma volume_dyadicIco (τ : ℕ → Bool) (N : ℕ) :
    volume { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j < N, bit y j = τ j } =
      ((1 : ℝ≥0∞) / 2) ^ N := by
  rw [dyadicIco_eq, Real.volume_Ico]
  have hsub : (dyadicLeft τ N + 1 / (2 : ℝ) ^ N) - dyadicLeft τ N = ((1 / 2 : ℝ) ^ N) := by
    rw [one_div_pow]
    ring
  rw [hsub, ENNReal.ofReal_pow (by positivity)]
  have hhalf_ofReal : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ℝ≥0∞) / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  rw [hhalf_ofReal]

private lemma volume_all_bits_eq_zero (τ : ℕ → Bool) :
    volume { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j : ℕ, bit y j = τ j } = 0 := by
  have hle : ∀ N : ℕ,
      volume { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j : ℕ, bit y j = τ j } ≤ ((1 : ℝ≥0∞) / 2) ^ N := by
    intro N
    rw [← volume_dyadicIco τ N]
    exact measure_mono fun y ⟨hy0, hy1, hall⟩ => ⟨hy0, hy1, fun j _ => hall j⟩
  have htend : Tendsto (fun N : ℕ => ((1 : ℝ≥0∞) / 2) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

private lemma tsum_mul_geometric_half :
    (∑' k : ℕ, (k : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2) ^ (k + 1)) = 1 := by
  let r : ℝ≥0∞ := (1 : ℝ≥0∞) / 2
  have hr2 : (2 : ℝ≥0∞) * r = 1 :=
    ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hfin : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (k : ℝ≥0∞) * r ^ (k + 1)) + ((N : ℝ≥0∞) + 1) * r ^ N = 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ, add_assoc]
        have htail :
            (N : ℝ≥0∞) * r ^ (N + 1) + ((N : ℝ≥0∞) + 1 + 1) * r ^ (N + 1) =
              ((N : ℝ≥0∞) + 1) * r ^ N := by
          calc
            (N : ℝ≥0∞) * r ^ (N + 1) + ((N : ℝ≥0∞) + 1 + 1) * r ^ (N + 1)
                = ((N : ℝ≥0∞) + 1) * (((2 : ℝ≥0∞) * r) * r ^ N) := by ring
            _ = ((N : ℝ≥0∞) + 1) * (1 * r ^ N) := by rw [hr2]
            _ = ((N : ℝ≥0∞) + 1) * r ^ N := by rw [one_mul]
        rw [htail, ih]
  let S : ℝ≥0∞ := ∑' k : ℕ, (k : ℝ≥0∞) * r ^ (k + 1)
  change S = 1
  have hS_le : S ≤ 1 := by
    dsimp [S]
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => le_self_add.trans_eq (hfin N)
  have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS_le
  have hgeom : (∑' k : ℕ, r ^ k) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - r = r := by
      have h1 : (1 : ℝ≥0∞) = r + r := by
        rw [← two_mul, hr2]
      rw [h1, ENNReal.add_sub_cancel_right (by norm_num [r])]
    rw [hsub]
    dsimp [r]
    rw [ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num)), div_one]
  have hshift : S = r * S + (r * r) * 2 := by
    conv_lhs =>
      dsimp [S]
      rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hterm :
        (fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞) * r ^ (k + 1 + 1)) =
          fun k : ℕ => r * ((k : ℝ≥0∞) * r ^ (k + 1)) + (r * r) * r ^ k := by
      ext1 k
      push_cast
      ring
    rw [hterm, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hgeom]
  have h2S : S + S = S + 1 := by
    calc
      S + S = (2 : ℝ≥0∞) * S := (two_mul S).symm
      _ = (2 : ℝ≥0∞) * (r * S + (r * r) * 2) := by nth_rw 1 [hshift]
      _ = ((2 : ℝ≥0∞) * r) * S + ((2 : ℝ≥0∞) * r) * ((2 : ℝ≥0∞) * r) := by ring
      _ = 1 * S + 1 * 1 := by rw [hr2]
      _ = S + 1 := by simp
  exact (ENNReal.add_right_inj hS_ne_top).mp h2S

private lemma cohatoExpectedTime_eq :
    cohatoExpectedTime = (3 : ℝ≥0∞) / 4 := by
  have hinner : ∀ x : ℝ,
      (∫⁻ y in Set.Icc (0 : ℝ) 1,
        expectedMeetingTime (cohatoRoute (bit x)) (cohatoRoute (bit y))) =
          (3 : ℝ≥0∞) / 4 := by
    intro x
    let B_eq : Set ℝ := { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j : ℕ, bit y j = bit x j }
    let B_opp : Set ℝ := { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j : ℕ, bit y j = !(bit x j) }
    let D : ℕ → Set ℝ := fun k =>
      { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j < k + 1,
          bit y j = (if j < k then bit x j else !(bit x j)) }
    let S : ℕ → Set ℝ := fun k =>
      { y : ℝ | 0 ≤ y ∧ y < 1 ∧ ∀ j < k + 1,
          bit y j = (if j < k then !(bit x j) else bit x j) }
    have hD_meas : ∀ k, MeasurableSet (D k) := fun k => by
      dsimp [D]; rw [dyadicIco_eq]; exact measurableSet_Ico
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k => by
      dsimp [S]; rw [dyadicIco_eq]; exact measurableSet_Ico
    have hD_vol : ∀ k, volume (D k) = ((1 : ℝ≥0∞) / 2) ^ (k + 1) := fun k =>
      volume_dyadicIco _ (k + 1)
    have hS_vol : ∀ k, volume (S k) = ((1 : ℝ≥0∞) / 2) ^ (k + 1) := fun k =>
      volume_dyadicIco _ (k + 1)
    have hD_sub : ∀ k, D k ⊆ Set.Icc (0 : ℝ) 1 := fun k y hy => ⟨hy.1, hy.2.1.le⟩
    have hS_sub : ∀ k, S k ⊆ Set.Icc (0 : ℝ) 1 := fun k y hy => ⟨hy.1, hy.2.1.le⟩
    let F_diff : ℝ → ℝ≥0∞ := fun y => ∑' k : ℕ, (D k).indicator (fun _ => (k : ℝ≥0∞)) y
    let F_same : ℝ → ℝ≥0∞ := fun y => ∑' k : ℕ, (S k).indicator (fun _ => (k : ℝ≥0∞)) y
    have hF_diff_meas : Measurable F_diff :=
      Measurable.tsum fun k => measurable_const.indicator (hD_meas k)
    have hF_same_meas : Measurable F_same :=
      Measurable.tsum fun k => measurable_const.indicator (hS_meas k)
    have hae_eq : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        expectedMeetingTime (cohatoRoute (bit x)) (cohatoRoute (bit y)) =
          (F_diff y + F_same y + 1) / 4 := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      have hnull : volume (({1} : Set ℝ) ∪ B_eq ∪ B_opp) = 0 := by
        have h1 : volume ({1} : Set ℝ) = 0 := measure_singleton (1 : ℝ)
        have h2 : volume B_eq = 0 := volume_all_bits_eq_zero (bit x)
        have h3 : volume B_opp = 0 := volume_all_bits_eq_zero (fun j => !(bit x j))
        exact measure_union_null (measure_union_null h1 h2) h3
      refine measure_mono_null (t := ({1} : Set ℝ) ∪ B_eq ∪ B_opp) ?_ hnull
      intro y hy
      have hy' : y ∈ Set.Icc (0 : ℝ) 1 ∧
          expectedMeetingTime (cohatoRoute (bit x)) (cohatoRoute (bit y)) ≠
            (F_diff y + F_same y + 1) / 4 :=
        Classical.not_imp.mp hy
      rcases hy' with ⟨⟨hy0, hy1⟩, hnot⟩
      by_cases hy_eq1 : y = 1
      · exact Or.inl (Or.inl (Set.mem_singleton_iff.mpr hy_eq1))
      have hy_lt1 : y < 1 := lt_of_le_of_ne hy1 hy_eq1
      by_cases hall_eq : ∀ j : ℕ, bit y j = bit x j
      · exact Or.inl (Or.inr ⟨hy0, hy_lt1, hall_eq⟩)
      by_cases hall_opp : ∀ j : ℕ, bit y j = !(bit x j)
      · exact Or.inr ⟨hy0, hy_lt1, hall_opp⟩
      exfalso
      apply hnot
      have h_diff : ∃ k, bit x k ≠ bit y k := by
        obtain ⟨k, hk⟩ := Classical.not_forall.mp hall_eq
        exact ⟨k, Ne.symm hk⟩
      have h_same : ∃ k, bit x k = bit y k := by
        obtain ⟨k, hk⟩ := Classical.not_forall.mp hall_opp
        refine ⟨k, ?_⟩
        cases hbx : bit x k <;> cases hby : bit y k <;> simp_all
      rw [expectedMeetingTime_cohato_eq h_diff h_same]
      let k₁ := Nat.find h_diff
      let k₂ := Nat.find h_same
      have hy_D : ∀ k, y ∈ D k ↔ k = k₁ := by
        intro k
        constructor
        · rintro ⟨_, _, hbits⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hkk := hbits k (Nat.lt_succ_self k)
            simp only [lt_irrefl, ↓reduceIte] at hkk
            have heq_k : bit x k = bit y k :=
              Decidable.of_not_not (Nat.find_min h_diff hlt)
            rw [heq_k] at hkk
            cases bit y k <;> simp at hkk
          · have hk1 := hbits k₁ (Nat.lt_succ_of_lt hgt)
            simp only [hgt, ↓reduceIte] at hk1
            exact Nat.find_spec h_diff hk1.symm
        · rintro rfl
          refine ⟨hy0, hy_lt1, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · simp only [hlt, ↓reduceIte]
            exact (Decidable.of_not_not (Nat.find_min h_diff hlt)).symm
          · simp only [lt_irrefl, ↓reduceIte]
            have hne : bit x k₁ ≠ bit y k₁ := Nat.find_spec h_diff
            cases hbx : bit x k₁ <;> cases hby : bit y k₁ <;> simp_all
      have hy_S : ∀ k, y ∈ S k ↔ k = k₂ := by
        intro k
        constructor
        · rintro ⟨_, _, hbits⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hkk := hbits k (Nat.lt_succ_self k)
            simp only [lt_irrefl, ↓reduceIte] at hkk
            exact Nat.find_min h_same hlt hkk.symm
          · have hk2 := hbits k₂ (Nat.lt_succ_of_lt hgt)
            simp only [hgt, ↓reduceIte] at hk2
            have heq_k2 : bit x k₂ = bit y k₂ := Nat.find_spec h_same
            rw [heq_k2] at hk2
            cases hby : bit y k₂ <;> simp [hby] at hk2
        · rintro rfl
          refine ⟨hy0, hy_lt1, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · simp only [hlt, ↓reduceIte]
            have hne : bit x j ≠ bit y j := Nat.find_min h_same hlt
            cases hbx : bit x j <;> cases hby : bit y j <;> simp_all
          · simp only [lt_irrefl, ↓reduceIte]
            exact (Nat.find_spec h_same).symm
      have hF1 : F_diff y = (k₁ : ℝ≥0∞) := by
        dsimp [F_diff]
        rw [tsum_eq_single k₁]
        · exact Set.indicator_of_mem ((hy_D k₁).mpr rfl) _
        · intro k hk
          exact Set.indicator_of_notMem (mt (hy_D k).mp hk) _
      have hF2 : F_same y = (k₂ : ℝ≥0∞) := by
        dsimp [F_same]
        rw [tsum_eq_single k₂]
        · exact Set.indicator_of_mem ((hy_S k₂).mpr rfl) _
        · intro k hk
          exact Set.indicator_of_notMem (mt (hy_S k).mp hk) _
      rw [hF1, hF2]
    rw [lintegral_congr_ae hae_eq]
    have hdiv :
        (∫⁻ y in Set.Icc (0 : ℝ) 1, (F_diff y + F_same y + 1) / 4) =
          ((∫⁻ y in Set.Icc (0 : ℝ) 1, F_diff y) +
            (∫⁻ y in Set.Icc (0 : ℝ) 1, F_same y) +
              (∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞))) / 4 := by
      have hrew : ∀ y : ℝ, (F_diff y + F_same y + 1) / 4 =
          (4 : ℝ≥0∞)⁻¹ * (F_diff y + F_same y + 1) := fun y => by
        rw [div_eq_mul_inv, mul_comm]
      have h12_meas : Measurable (fun y => F_diff y + F_same y) :=
        hF_diff_meas.add hF_same_meas
      have h123_meas : Measurable (fun y => F_diff y + F_same y + 1) :=
        h12_meas.add measurable_const
      simp_rw [hrew]
      rw [lintegral_const_mul _ h123_meas,
        lintegral_add_left h12_meas, lintegral_add_left hF_diff_meas,
        div_eq_mul_inv, mul_comm]
    rw [hdiv]
    have hint_D : (∫⁻ y in Set.Icc (0 : ℝ) 1, F_diff y) = 1 := by
      dsimp [F_diff]
      rw [lintegral_tsum fun k => (measurable_const.indicator (hD_meas k)).aemeasurable]
      have hterm : ∀ k : ℕ,
          (∫⁻ y in Set.Icc (0 : ℝ) 1, (D k).indicator (fun _ => (k : ℝ≥0∞)) y) =
            (k : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2) ^ (k + 1) := by
        intro k
        rw [lintegral_indicator (hD_meas k), Measure.restrict_restrict (hD_meas k),
          Set.inter_eq_self_of_subset_left (hD_sub k), lintegral_const,
          Measure.restrict_apply_univ, hD_vol k]
      simp_rw [hterm]
      exact tsum_mul_geometric_half
    have hint_S : (∫⁻ y in Set.Icc (0 : ℝ) 1, F_same y) = 1 := by
      dsimp [F_same]
      rw [lintegral_tsum fun k => (measurable_const.indicator (hS_meas k)).aemeasurable]
      have hterm : ∀ k : ℕ,
          (∫⁻ y in Set.Icc (0 : ℝ) 1, (S k).indicator (fun _ => (k : ℝ≥0∞)) y) =
            (k : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2) ^ (k + 1) := by
        intro k
        rw [lintegral_indicator (hS_meas k), Measure.restrict_restrict (hS_meas k),
          Set.inter_eq_self_of_subset_left (hS_sub k), lintegral_const,
          Measure.restrict_apply_univ, hS_vol k]
      simp_rw [hterm]
      exact tsum_mul_geometric_half
    have hint_1 : (∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞)) = 1 := by
      simp [Real.volume_Icc]
    rw [hint_D, hint_S, hint_1]
    norm_num
  rw [cohatoExpectedTime]
  simp_rw [hinner]
  simp [Real.volume_Icc]

end RendezvousCOHATO

theorem OMA.solution : OMA.R_wp_rendezvous_problem_R1.H1 := by
  refine ⟨cohatoExpectedTime_eq, ?_⟩
  exact rendezvousValue_le_expectedTime_cohato.trans_eq
    (expectedTime_cohato_eq.trans cohatoExpectedTime_eq)
