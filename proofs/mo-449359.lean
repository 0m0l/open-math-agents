import OMAStatements.S_mo_449359

open MeasureTheory Filter TopologicalSpace Set
open scoped Topology ENNReal MeasureTheory ProbabilityTheory

namespace OMA.MartingaleRegularization

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/- The initial stopped value is a nonnegative weight. On each intervening step it is measurable
with respect to the current filtration, so the weighted increment has nonnegative expectation. -/
private theorem integral_mul_stopped_increment_nonneg [IsProbabilityMeasure μ]
    {F : Filtration ℕ m} {Y : ℕ → Ω → ℝ} (hY : Submartingale Y F μ)
    (h₀ : ∀ i ω, 0 ≤ Y i ω) (K : ℝ) (hK : ∀ i ω, Y i ω ≤ K)
    {τ σ : Ω → WithTop ℕ} (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (hle : τ ≤ σ) {N : ℕ} (hN : ∀ ω, σ ω ≤ N) :
    0 ≤ ∫ ω, stoppedValue Y τ ω * (stoppedValue Y σ ω - stoppedValue Y τ ω) ∂μ := by
  classical
  let Z := stoppedValue Y τ
  let A := fun i : ℕ => {ω : Ω | τ ω ≤ i ∧ (i : WithTop ℕ) < σ ω}
  let W := fun i : ℕ => (A i).indicator Z
  have hA (i : ℕ) : MeasurableSet[F i] (A i) := by
    have h : {ω : Ω | (i : WithTop ℕ) < σ ω} = {ω : Ω | σ ω ≤ (i : WithTop ℕ)}ᶜ := by
      ext ω
      change ((i : WithTop ℕ) < σ ω) ↔ ¬ σ ω ≤ (i : WithTop ℕ)
      exact lt_iff_not_ge
    change MeasurableSet[F i] ({ω : Ω | τ ω ≤ i} ∩ {ω : Ω | (i : WithTop ℕ) < σ ω})
    rw [h]
    exact (hτ i).inter (hσ i).compl
  have hW (i : ℕ) : StronglyMeasurable[F i] (W i) := by
    have hprog := hY.stronglyAdapted.isStronglyProgressive_of_discrete
    have h := stronglyMeasurable_stoppedValue_of_le hprog (hτ.min_const i)
      (fun ω => min_le_right (τ ω) (i : WithTop ℕ))
    have heq : W i = (A i).indicator (stoppedValue Y fun ω => min (τ ω) (i : WithTop ℕ)) := by
      ext ω
      by_cases hw : ω ∈ A i
      · simp only [W, Z, indicator_of_mem hw, stoppedValue]
        have hmin : min (τ ω) (i : WithTop ℕ) = τ ω := min_eq_left hw.1
        exact congrArg (fun t : WithTop ℕ => Y t.untopA ω) hmin.symm
      · simp [W, hw]
    rw [heq]
    exact h.indicator (hA i)
  have hW₀ (i : ℕ) (ω : Ω) : 0 ≤ W i ω := by
    by_cases hw : ω ∈ A i
    · simpa [W, Z, hw, stoppedValue] using h₀ (τ ω).untopA ω
    · simp [W, hw]
  have hWK (i : ℕ) (ω : Ω) : ‖W i ω‖ ≤ K := by
    rw [Real.norm_of_nonneg (hW₀ i ω)]
    by_cases hw : ω ∈ A i
    · simpa [W, Z, hw, stoppedValue] using hK (τ ω).untopA ω
    · simpa [W, hw] using (h₀ 0 ω).trans (hK 0 ω)
  have hi (i : ℕ) : Integrable (fun ω => W i ω * (Y (i + 1) ω - Y i ω)) μ :=
    ((hY.integrable (i + 1)).sub (hY.integrable i)).bdd_mul
      ((hW i).mono (F.le i)).aestronglyMeasurable (Eventually.of_forall (hWK i))
  have hnonneg (i : ℕ) :
      0 ≤ ∫ ω, W i ω * (Y (i + 1) ω - Y i ω) ∂μ := by
    rw [← integral_condExp (F.le i)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hW i) (hi i)
      ((hY.integrable (i + 1)).sub (hY.integrable i)),
      hY.condExp_sub_nonneg (Nat.le_succ i)] with ω hw hg
    exact hw ▸ mul_nonneg (hW₀ i ω) hg
  have hprod (i : ℕ) (ω : Ω) :
      Z ω * (A i).indicator (Y (i + 1) - Y i) ω =
        W i ω * (Y (i + 1) ω - Y i ω) := by
    by_cases hw : ω ∈ A i <;> simp [W, hw]
  have heq : (fun ω => Z ω * (stoppedValue Y σ ω - Z ω)) =
      fun ω => ∑ i ∈ Finset.range (N + 1), W i ω * (Y (i + 1) ω - Y i ω) := by
    ext ω
    change Z ω * (stoppedValue Y σ - stoppedValue Y τ) ω = _
    rw [stoppedValue_sub_eq_sum' (u := Y) hle hN]
    simp_rw [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hprod i ω
  change 0 ≤ ∫ ω, Z ω * (stoppedValue Y σ ω - Z ω) ∂μ
  rw [heq]
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_nonneg fun i _ => hnonneg i

private theorem measure_mul_le_integral {A : Set Ω} (hA : MeasurableSet A)
    {Z : Ω → ℝ} (hZ : Integrable Z μ) (hZ₀ : ∀ ω, 0 ≤ Z ω)
    (c : ℝ) (hc : ∀ ω ∈ A, c ≤ Z ω) :
    ENNReal.ofReal c * μ A ≤ ENNReal.ofReal (∫ ω, Z ω ∂μ) := by
  rw [← lintegral_indicator_const hA, ofReal_integral_eq_lintegral_ofReal hZ
    (Eventually.of_forall hZ₀)]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ A
  · simpa [hω] using ENNReal.ofReal_le_ofReal (hc ω hω)
  · simp [hω]

private theorem measure_zero_of_large_thresholds [IsProbabilityMeasure μ] {A : Set Ω} (C d : ℝ) (hd : 0 < d)
    (h : ∀ k : ℕ, ENNReal.ofReal (k * d) * μ A ≤ ENNReal.ofReal C) : μ A = 0 := by
  by_contra hne
  have hpos : 0 < (μ A).toReal := ENNReal.toReal_pos hne (measure_ne_top μ A)
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 / (d * (μ A).toReal))
  have hlarge := (div_lt_iff₀ (mul_pos hd hpos)).1 hk
  have hsmall := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h k)
  rw [ENNReal.toReal_ofReal_mul _ _ (mul_nonneg (Nat.cast_nonneg k) hd.le),
    ENNReal.toReal_ofReal'] at hsmall
  rw [mul_assoc] at hsmall
  exact (not_lt_of_ge hsmall) hlarge

/- Enumerate a finite grid in increasing order and repeat its final time thereafter. -/
private def gridTime {ι : Type*} [LinearOrder ι] (s : Finset ι) (hs : s.Nonempty)
    (i : ℕ) : ι :=
  s.orderEmbOfFin rfl ⟨min i (s.card - 1),
    (min_le_right _ _).trans_lt (Nat.sub_lt (Finset.card_pos.mpr hs) Nat.zero_lt_one)⟩

private theorem gridTime_mono {ι : Type*} [LinearOrder ι] (s : Finset ι) (hs : s.Nonempty) :
    Monotone (gridTime s hs) := by
  intro i j hij
  apply (s.orderEmbOfFin rfl).monotone
  exact min_le_min_right _ hij

private theorem exists_gridTime {ι : Type*} [LinearOrder ι] (s : Finset ι) (hs : s.Nonempty)
    {i : ι} (hi : i ∈ s) : ∃ n ≤ s.card, gridTime s hs n = i := by
  let j := (s.orderIsoOfFin rfl).symm ⟨i, hi⟩
  refine ⟨j.val, j.isLt.le, ?_⟩
  have hj : j.val ≤ s.card - 1 := by omega
  simp only [gridTime, min_eq_left hj]
  rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

private def reindex {ι κ : Type*} [Preorder ι] [Preorder κ]
    (F : Filtration ι m) {g : κ → ι} (hg : Monotone g) : Filtration κ m where
  seq i := F (g i)
  mono' _ _ hij := F.mono (hg hij)
  le' i := F.le (g i)

private theorem submartingale_reindex {ι κ : Type*} [Preorder ι] [Preorder κ]
    {F : Filtration ι m} {X : ι → Ω → ℝ} (hX : Submartingale X F μ)
    {g : κ → ι} (hg : Monotone g) : Submartingale (X ∘ g) (reindex F hg) μ :=
  ⟨fun i => hX.stronglyAdapted (g i), fun _ _ hij => hX.ae_le_condExp (hg hij),
    fun i => hX.integrable (g i)⟩

private theorem supermartingale_reindex {ι κ : Type*} [Preorder ι] [Preorder κ]
    {F : Filtration ι m} {X : ι → Ω → ℝ} (hX : Supermartingale X F μ)
    {g : κ → ι} (hg : Monotone g) : Supermartingale (X ∘ g) (reindex F hg) μ :=
  ⟨fun i => hX.stronglyAdapted (g i), fun _ _ hij => hX.condExp_ae_le (hg hij),
    fun i => hX.integrable (g i)⟩

/- First-hit optional stopping gives the maximal bound for nonnegative supermartingales. -/
private theorem finite_grid_max [IsProbabilityMeasure μ] {F : Filtration ℕ m} {S : ℕ → Ω → ℝ}
    (hS : Supermartingale S F μ) (hS₀ : ∀ i ω, 0 ≤ S i ω) (r : ℝ) (N : ℕ) :
    ENNReal.ofReal r * μ {ω | ∃ i ≤ N, r ≤ S i ω} ≤
      ENNReal.ofReal (∫ ω, S 0 ω ∂μ) := by
  let τ : Ω → WithTop ℕ := fun ω => (hittingBtwn S (Ici r) 0 N ω : ℕ)
  have hτ : IsStoppingTime F τ := hS.stronglyAdapted.adapted.isStoppingTime_hittingBtwn
    (n := 0) (n' := N) (measurableSet_Ici (a := r))
  have hb : ∀ ω, τ ω ≤ N := fun ω => by
    exact WithTop.coe_le_coe.mpr (hittingBtwn_le (u := S) (s := Ici r) (n := 0) (m := N) ω)
  have hstop := hS.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) hτ
    (fun _ => bot_le) hb
  have hneg : stoppedValue (-S) τ = - stoppedValue S τ := rfl
  have hi : Integrable (stoppedValue S τ) μ :=
    integrable_stoppedValue ℕ hτ hS.integrable hb
  calc
    _ ≤ ENNReal.ofReal (∫ ω, stoppedValue S τ ω ∂μ) := by
      have hmeas : MeasurableSet {ω | ∃ i ≤ N, r ≤ S i ω} := by
        simp only [Set.ofPred_exists]
        exact MeasurableSet.iUnion fun i : ℕ => (MeasurableSet.const (i ≤ N)).inter <|
          measurableSet_le (measurable_const (a := r)) ((hS.stronglyMeasurable i).measurable.mono (F.le i) le_rfl)
      refine measure_mul_le_integral hmeas hi (fun ω => hS₀ _ ω) r ?_
      rintro ω ⟨i, hiN, hir⟩
      exact stoppedValue_hittingBtwn_mem (u := S) (s := Ici r) (n := 0) (m := N)
        ⟨i, ⟨Nat.zero_le i, hiN⟩, hir⟩
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [hneg, stoppedValue_const] at hstop
      change (∫ ω, -(S 0 ω) ∂μ) ≤ ∫ ω, -(stoppedValue S τ ω) ∂μ at hstop
      rw [integral_neg, integral_neg, neg_le_neg_iff] at hstop
      exact hstop

private theorem ae_bdd_nonneg_supermartingale [IsProbabilityMeasure μ] {ι : Type*} [LinearOrder ι] [Countable ι]
    {F : Filtration ι m} {S : ι → Ω → ℝ} (hS : Supermartingale S F μ)
    (hS₀ : ∀ i ω, 0 ≤ S i ω) (C : ℝ) (hC : ∀ i, ∫ ω, S i ω ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ i, S i ω ≤ R := by
  classical
  have hbound (k : ℕ) :
      ENNReal.ofReal (k : ℝ) * μ {ω | ∃ i, (k : ℝ) ≤ S i ω} ≤ ENNReal.ofReal C := by
    let A := fun s : Finset ι => {ω | ∃ i ∈ s, (k : ℝ) ≤ S i ω}
    have hA : Monotone A := fun _ _ hsub _ ⟨i, hi, hk⟩ => ⟨i, hsub hi, hk⟩
    have hUnion : {ω | ∃ i, (k : ℝ) ≤ S i ω} = ⋃ s, A s := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
      exact ⟨fun ⟨i, hi⟩ => ⟨{i}, i, Finset.mem_singleton_self i, hi⟩,
        fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
    rw [hUnion, hA.measure_iUnion, ENNReal.mul_iSup]
    apply iSup_le
    intro s
    by_cases hs : s.Nonempty
    · have hgrid := finite_grid_max (supermartingale_reindex hS (gridTime_mono s hs))
        (fun i ω => hS₀ (gridTime s hs i) ω) (k : ℝ) s.card
      refine le_trans (mul_le_mul_right (measure_mono ?_) _) <|
        hgrid.trans (ENNReal.ofReal_le_ofReal (hC (gridTime s hs 0)))
      rintro ω ⟨i, hi, hk⟩
      obtain ⟨n, hn, rfl⟩ := exists_gridTime s hs hi
      exact ⟨n, hn, hk⟩
    · have : A s = ∅ := by simp [A, Finset.not_nonempty_iff_eq_empty.mp hs]
      simp [this]
  rw [ae_iff]
  apply measure_zero_of_large_thresholds C 1 one_pos
  intro k
  rw [mul_one]
  refine (mul_le_mul_right (measure_mono ?_) _).trans (hbound k)
  intro ω hω
  change ¬(∃ R : ℝ, ∀ i, S i ω ≤ R) at hω
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => hω ⟨(k : ℝ), h⟩)
  exact ⟨i, (lt_of_not_ge hi).le⟩

private theorem integrable_square_of_bounded {Z : Ω → ℝ}
    (hZ : Integrable Z μ) (K : ℝ) (hK : ∀ ω, ‖Z ω‖ ≤ K) :
    Integrable (fun ω => Z ω ^ 2) μ := by
  simpa only [pow_two] using hZ.bdd_mul hZ.aestronglyMeasurable (Eventually.of_forall hK)

/- Expand the square and use nonnegativity of the weighted drift. The difference of
second moments will telescope across any increasing sequence of bounded stopping times. -/
private theorem integral_squared_jump_le [IsProbabilityMeasure μ]
    {F : Filtration ℕ m} {Y : ℕ → Ω → ℝ} (hY : Submartingale Y F μ)
    (h₀ : ∀ i ω, 0 ≤ Y i ω) (K : ℝ) (hK : ∀ i ω, Y i ω ≤ K)
    {τ σ : Ω → WithTop ℕ} (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (hle : τ ≤ σ) {N : ℕ} (hN : ∀ ω, σ ω ≤ N) :
    Integrable (fun ω => (stoppedValue Y σ ω - stoppedValue Y τ ω) ^ 2) μ ∧
      (∫ ω, (stoppedValue Y σ ω - stoppedValue Y τ ω) ^ 2 ∂μ) ≤
        (∫ ω, stoppedValue Y σ ω ^ 2 ∂μ) - ∫ ω, stoppedValue Y τ ω ^ 2 ∂μ := by
  let A := stoppedValue Y τ
  let B := stoppedValue Y σ
  have ha : Integrable A μ := hY.integrable_stoppedValue hτ fun ω => (hle ω).trans (hN ω)
  have hb : Integrable B μ := hY.integrable_stoppedValue hσ hN
  have haK (ω : Ω) : ‖A ω‖ ≤ K := by
    change ‖Y (τ ω).untopA ω‖ ≤ K
    rw [Real.norm_of_nonneg (h₀ (τ ω).untopA ω)]
    exact hK _ _
  have hbK (ω : Ω) : ‖B ω‖ ≤ K := by
    change ‖Y (σ ω).untopA ω‖ ≤ K
    rw [Real.norm_of_nonneg (h₀ (σ ω).untopA ω)]
    exact hK _ _
  have habK (ω : Ω) : ‖B ω - A ω‖ ≤ 2 * K := by
    calc
      _ ≤ ‖B ω‖ + ‖A ω‖ := norm_sub_le _ _
      _ ≤ 2 * K := by linarith [haK ω, hbK ω]
  have hab := hb.sub ha
  have habmul : Integrable (fun ω => A ω * (B ω - A ω)) μ :=
    hab.bdd_mul ha.aestronglyMeasurable (Eventually.of_forall haK)
  refine ⟨integrable_square_of_bounded hab _ habK, ?_⟩
  have heq : (fun ω => (B ω - A ω)^2) =
      fun ω => (B ω^2 - A ω^2) - 2 * (A ω * (B ω - A ω)) := by
    funext ω
    ring
  change (∫ ω, (B ω - A ω)^2 ∂μ) ≤ (∫ ω, B ω^2 ∂μ) - ∫ ω, A ω^2 ∂μ
  have hiB := integrable_square_of_bounded hb K hbK
  have hiA := integrable_square_of_bounded ha K haK
  have hdiff : Integrable (fun ω => B ω^2 - A ω^2) μ := hiB.sub hiA
  rw [heq, integral_sub hdiff (habmul.const_mul 2), integral_sub hiB hiA,
    integral_const_mul]
  linarith [integral_mul_stopped_increment_nonneg hY h₀ K hK hτ hσ hle hN]

/- Sample at the first absolute change of at least e from the preceding sampled value.
Use the final grid time when no further sample qualifies. -/
private noncomputable def moveStop (Y : ℕ → Ω → ℝ) (N : ℕ) (e : ℝ) :
    ℕ → Ω → WithTop ℕ
  | 0 => fun _ => 0
  | j + 1 => fun ω => (hittingBtwn (Y - stoppedProcess Y (moveStop Y N e j))
      {x | e ≤ |x|} ((moveStop Y N e j ω).untopA) N ω : ℕ)

private theorem moveStop_bdd (Y : ℕ → Ω → ℝ) (N : ℕ) (e : ℝ) (j : ℕ) (ω : Ω) :
    moveStop Y N e j ω ≤ N := by
  cases j with
  | zero => exact bot_le
  | succ j =>
    rw [moveStop]
    exact WithTop.coe_le_coe.mpr (hittingBtwn_le (u := Y - stoppedProcess Y (moveStop Y N e j))
      (s := {x | e ≤ |x|}) (n := (moveStop Y N e j ω).untopA) (m := N) ω)

private theorem moveStop_le_succ (Y : ℕ → Ω → ℝ) (N : ℕ) (e : ℝ) (j : ℕ) :
    moveStop Y N e j ≤ moveStop Y N e (j + 1) := by
  intro ω
  have hb := moveStop_bdd Y N e j ω
  have ht : moveStop Y N e j ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) hb
  have h := le_hittingBtwn (u := Y - stoppedProcess Y (moveStop Y N e j))
    (s := {x | e ≤ |x|}) (WithTop.untopA_le hb) ω
  rw [moveStop]
  exact (WithTop.untopA_le_iff ht).mp h

private theorem moveStop_isStoppingTime {F : Filtration ℕ m} {Y : ℕ → Ω → ℝ}
    (hY : StronglyAdapted F Y) (N : ℕ) (e : ℝ) (j : ℕ) :
    IsStoppingTime F (moveStop Y N e j) := by
  induction j with
  | zero => exact isStoppingTime_const F 0
  | succ j ih =>
    exact (hY.sub (hY.stoppedProcess_of_discrete ih)).adapted.isStoppingTime_hittingBtwn_isStoppingTime
      ih (moveStop_bdd Y N e j) (measurableSet_le measurable_const measurable_id.abs)

private theorem moveStop_hits_of_gap (Y : ℕ → Ω → ℝ) {N : ℕ} {e : ℝ} {j : ℕ} {ω : Ω}
    {p q : ℕ} (hpq : p ≤ q) (hqN : q ≤ N) (hp : moveStop Y N e j ω ≤ p)
    (hgap : 2 * e ≤ |Y q ω - Y p ω|) :
    moveStop Y N e (j + 1) ω ≤ q ∧
      e ≤ |stoppedValue Y (moveStop Y N e (j + 1)) ω -
        stoppedValue Y (moveStop Y N e j) ω| := by
  let τ := moveStop Y N e j
  let t := (τ ω).untopA
  let V := Y - stoppedProcess Y τ
  let A : Set ℝ := {x | e ≤ |x|}
  have hV (i : ℕ) (hi : τ ω ≤ i) : V i ω = Y i ω - stoppedValue Y τ ω := by
    exact congrArg (Y i ω - ·) (stoppedProcess_eq_of_ge hi)
  have hex : ∃ i ∈ Icc t q, V i ω ∈ A := by
    have ht : t ≤ p := WithTop.untopA_le hp
    have hq : τ ω ≤ q := hp.trans (WithTop.coe_le_coe.mpr hpq)
    by_cases h : e ≤ |Y p ω - stoppedValue Y τ ω|
    · refine ⟨p, ⟨ht, hpq⟩, ?_⟩
      simpa only [A, mem_ofPred_eq, hV p hp] using h
    · refine ⟨q, ⟨ht.trans hpq, le_rfl⟩, ?_⟩
      change e ≤ |V q ω|
      rw [hV q hq]
      have htri : |Y q ω - Y p ω| ≤
          |Y q ω - stoppedValue Y τ ω| + |Y p ω - stoppedValue Y τ ω| := by
        calc
          _ ≤ |Y q ω - stoppedValue Y τ ω| + |stoppedValue Y τ ω - Y p ω| :=
            abs_sub_le _ _ _
          _ = _ := by rw [abs_sub_comm (stoppedValue Y τ ω) (Y p ω)]
      linarith [lt_of_not_ge h]
  obtain ⟨i, hi, hiA⟩ := hex
  have hiN : i ∈ Icc t N := ⟨hi.1, hi.2.trans hqN⟩
  have hhit : hittingBtwn V A t N ω ≤ i := hittingBtwn_le_of_mem hiN.1 hiN.2 hiA
  refine ⟨WithTop.coe_le_coe.mpr (hhit.trans hi.2), ?_⟩
  have hh := hittingBtwn_mem_set (u := V) (s := A) ⟨i, hiN, hiA⟩
  have hle : τ ω ≤ ((hittingBtwn V A t N ω : ℕ) : WithTop ℕ) := moveStop_le_succ Y N e j ω
  change e ≤ |V (hittingBtwn V A t N ω) ω| at hh
  rw [hV _ hle] at hh
  let jhit := hittingBtwn V A t N ω
  have hjhit : (jhit : WithTop ℕ).untopA = jhit := rfl
  rw [moveStop]
  change e ≤ |Y (jhit : WithTop ℕ).untopA ω - Y (τ ω).untopA ω|
  rwa [hjhit]

private noncomputable def moveEnergy (Y : ℕ → Ω → ℝ) (N : ℕ) (e : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, (stoppedValue Y (moveStop Y N e (j + 1)) ω -
    stoppedValue Y (moveStop Y N e j) ω)^2

private theorem integral_moveEnergy_le [IsProbabilityMeasure μ] {F : Filtration ℕ m} {Y : ℕ → Ω → ℝ}
    (hY : Submartingale Y F μ) (h₀ : ∀ i ω, 0 ≤ Y i ω) (K : ℝ)
    (hK : ∀ i ω, Y i ω ≤ K) (N : ℕ) (e : ℝ) (k : ℕ) :
    Integrable (moveEnergy Y N e k) μ ∧ (∫ ω, moveEnergy Y N e k ω ∂μ) ≤ K^2 := by
  have ht := moveStop_isStoppingTime hY.stronglyAdapted N e
  have hb := moveStop_bdd Y N e
  have hstep (j : ℕ) := integral_squared_jump_le hY h₀ K hK (ht j) (ht (j + 1))
    (moveStop_le_succ Y N e j) (hb (j + 1))
  let T := fun j : ℕ => ∫ ω, stoppedValue Y (moveStop Y N e j) ω ^ 2 ∂μ
  let L := fun j : ℕ => fun ω =>
    (stoppedValue Y (moveStop Y N e (j + 1)) ω - stoppedValue Y (moveStop Y N e j) ω)^2
  refine ⟨integrable_finsetSum (Finset.range k) (fun j _ => (hstep j).1), ?_⟩
  change (∫ ω, ∑ j ∈ Finset.range k, L j ω ∂μ) ≤ K^2
  rw [integral_finsetSum (f := L) _ fun j _ => (hstep j).1]
  calc
    _ ≤ ∑ j ∈ Finset.range k, (T (j + 1) - T j) :=
      Finset.sum_le_sum fun j _ => (hstep j).2
    _ = T k - T 0 := Finset.sum_range_sub T k
    _ ≤ K^2 := by
      have hnonneg : 0 ≤ T 0 := integral_nonneg fun ω => sq_nonneg _
      have hfinal : T k ≤ K^2 := by
        have hi := hY.integrable_stoppedValue (ht k) (hb k)
        calc
          T k ≤ ∫ _ : Ω, K^2 ∂μ := by
            refine integral_mono (integrable_square_of_bounded hi K ?_) (integrable_const _) ?_
            · intro ω
              change ‖Y (moveStop Y N e k ω).untopA ω‖ ≤ K
              rw [Real.norm_of_nonneg (h₀ (moveStop Y N e k ω).untopA ω)]
              exact hK _ _
            · intro ω
              exact pow_le_pow_left₀ (h₀ _ ω) (hK _ ω) 2
          _ = K^2 := by simp
      linarith

/- The pairs lie inside the given time set, and the end of each pair precedes the start
of the next. Their values will be required to differ by at least twice the sampling threshold. -/
private abbrev MoveTimes {ι : Type*} [LinearOrder ι] (s : Set ι) (k : ℕ) :=
  {t : Fin k → ι × ι //
    (∀ j, (t j).1 ∈ s ∧ (t j).2 ∈ s ∧ (t j).1 < (t j).2) ∧
      ∀ i j, i < j → (t i).2 < (t j).1}

private def largeMoves {ι : Type*} [LinearOrder ι] (Y : ι → Ω → ℝ) (s : Set ι) (e : ℝ)
    (k : ℕ) : Set Ω :=
  {ω | ∃ t : MoveTimes s k, ∀ j, 2 * e ≤ |Y (t.1 j).2 ω - Y (t.1 j).1 ω|}

private theorem largeMoves_mono {ι : Type*} [LinearOrder ι] (Y : ι → Ω → ℝ) {s r : Set ι}
    (hs : s ⊆ r) (e : ℝ) (k : ℕ) : largeMoves Y s e k ⊆ largeMoves Y r e k := by
  rintro ω ⟨t, ht⟩
  refine ⟨⟨t.1, fun j => ?_, t.2.2⟩, ht⟩
  exact ⟨hs (t.2.1 j).1, hs (t.2.1 j).2.1, (t.2.1 j).2.2⟩

private theorem largeMoves_measurableSet {ι : Type*} [LinearOrder ι] [Countable ι]
    {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (s : Set ι) (e : ℝ) (k : ℕ) :
    MeasurableSet (largeMoves Y s e k) := by
  have heq : largeMoves Y s e k =
      ⋃ t : MoveTimes s k, ⋂ j : Fin k, {ω | 2 * e ≤ |Y (t.1 j).2 ω - Y (t.1 j).1 ω|} := by
    ext ω
    simp [largeMoves]
  rw [heq]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iInter fun j =>
    measurableSet_le measurable_const (((hY _).sub (hY _)).abs)

private theorem largeMoves_energy {Y : ℕ → Ω → ℝ} {N : ℕ} {e : ℝ} (he : 0 ≤ e) {k : ℕ}
    {ω : Ω} (hω : ω ∈ largeMoves Y (Iic N) e k) : k * e^2 ≤ moveEnergy Y N e k ω := by
  obtain ⟨t, ht⟩ := hω
  have hjump (j : ℕ) (hj : j < k) :
      moveStop Y N e (j + 1) ω ≤ ((t.1 ⟨j, hj⟩).2 : WithTop ℕ) ∧
        e ≤ |stoppedValue Y (moveStop Y N e (j + 1)) ω -
          stoppedValue Y (moveStop Y N e j) ω| := by
    induction j with
    | zero =>
      exact moveStop_hits_of_gap Y (t.2.1 ⟨0, hj⟩).2.2.le (t.2.1 ⟨0, hj⟩).2.1
        bot_le (ht ⟨0, hj⟩)
    | succ j ih =>
      have hj' : j < k := (Nat.lt_succ_self j).trans hj
      have hlt : (t.1 ⟨j, hj'⟩).2 < (t.1 ⟨j + 1, hj⟩).1 :=
        t.2.2 _ _ (Nat.lt_succ_self j)
      exact moveStop_hits_of_gap Y (t.2.1 ⟨j + 1, hj⟩).2.2.le
        (t.2.1 ⟨j + 1, hj⟩).2.1
        ((ih hj').1.trans (WithTop.coe_le_coe.mpr hlt.le)) (ht ⟨j + 1, hj⟩)
  calc
    _ = ∑ _j ∈ Finset.range k, e^2 := by simp [nsmul_eq_mul]
    _ ≤ moveEnergy Y N e k ω := by
      unfold moveEnergy
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← sq_abs (stoppedValue Y (moveStop Y N e (j + 1)) ω -
        stoppedValue Y (moveStop Y N e j) ω)]
      exact pow_le_pow_left₀ he (hjump j (Finset.mem_range.1 hj)).2 2

private theorem largeMoves_discrete_bound [IsProbabilityMeasure μ] {F : Filtration ℕ m} {Y : ℕ → Ω → ℝ}
    (hY : Submartingale Y F μ) (h₀ : ∀ i ω, 0 ≤ Y i ω) (K : ℝ)
    (hK : ∀ i ω, Y i ω ≤ K) (N : ℕ) {e : ℝ} (he : 0 ≤ e) (k : ℕ) :
    ENNReal.ofReal (k * e^2) * μ (largeMoves Y (Iic N) e k) ≤ ENNReal.ofReal (K^2) := by
  have h := integral_moveEnergy_le hY h₀ K hK N e k
  refine (measure_mul_le_integral (largeMoves_measurableSet
    (fun i => (hY.stronglyMeasurable i).measurable.mono (F.le i) le_rfl) _ _ _) h.1
      (fun ω => Finset.sum_nonneg fun j _ => sq_nonneg _) _ (fun _ => largeMoves_energy he)).trans
    (ENNReal.ofReal_le_ofReal h.2)

private theorem largeMoves_subset_grid {ι : Type*} [LinearOrder ι] {Y : ι → Ω → ℝ}
    (s : Finset ι) (hs : s.Nonempty) (e : ℝ) (k : ℕ) :
    largeMoves Y (s : Set ι) e k ⊆ largeMoves (Y ∘ gridTime s hs) (Iic s.card) e k := by
  rintro ω ⟨t, ht⟩
  choose a ha hga using fun j => exists_gridTime s hs (t.2.1 j).1
  choose b hb hgb using fun j => exists_gridTime s hs (t.2.1 j).2.1
  have hmono := gridTime_mono s hs
  have hreflect {i j : ℕ} (h : gridTime s hs i < gridTime s hs j) : i < j :=
    lt_of_not_ge fun hj => h.not_ge (hmono hj)
  refine ⟨⟨fun j => (a j, b j), ?_, ?_⟩, ?_⟩
  · intro j
    refine ⟨ha j, hb j, hreflect ?_⟩
    rw [hga, hgb]
    exact (t.2.1 j).2.2
  · intro i j hij
    apply hreflect
    rw [hgb, hga]
    exact t.2.2 i j hij
  · intro j
    simpa only [Function.comp_apply, hga, hgb] using ht j

private theorem ae_finitely_many_largeMoves [IsProbabilityMeasure μ] {ι : Type*} [LinearOrder ι] [Countable ι]
    {F : Filtration ι m} {Y : ι → Ω → ℝ} (hY : Submartingale Y F μ)
    (h₀ : ∀ i ω, 0 ≤ Y i ω) (K : ℝ) (hK : ∀ i ω, Y i ω ≤ K)
    {e : ℝ} (he : 0 < e) : ∀ᵐ ω ∂μ, ∃ k, ω ∉ largeMoves Y univ e k := by
  classical
  have hb (k : ℕ) :
      ENNReal.ofReal (k * e^2) * μ (largeMoves Y univ e k) ≤ ENNReal.ofReal (K^2) := by
    let A := fun s : Finset ι => largeMoves Y (s : Set ι) e k
    have hA : Monotone A := fun _ _ h => largeMoves_mono Y h e k
    have hUnion : largeMoves Y univ e k = ⋃ s, A s := by
      ext ω
      simp only [mem_iUnion]
      constructor
      · rintro ⟨t, ht⟩
        let s := (Finset.univ.image fun j => (t.1 j).1) ∪
          (Finset.univ.image fun j => (t.1 j).2)
        refine ⟨s, ⟨⟨t.1, fun j => ?_, t.2.2⟩, ht⟩⟩
        exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), (t.2.1 j).2.2⟩
      · rintro ⟨s, hs⟩
        exact largeMoves_mono Y (subset_univ (s : Set ι)) e k hs
    rw [hUnion, hA.measure_iUnion, ENNReal.mul_iSup]
    apply iSup_le
    intro s
    by_cases hs : s.Nonempty
    · have hgrid := largeMoves_discrete_bound (submartingale_reindex hY (gridTime_mono s hs))
        (fun i ω => h₀ (gridTime s hs i) ω) K (fun i ω => hK (gridTime s hs i) ω)
        s.card he.le k
      exact (mul_le_mul_right (measure_mono (largeMoves_subset_grid s hs e k)) _).trans hgrid
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      by_cases hk : k = 0
      · simp [hk]
      · have : A s = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          rintro ω ⟨t, _⟩
          have hmem := (t.2.1 ⟨0, Nat.pos_of_ne_zero hk⟩).1
          simp [hempty] at hmem
        simp [this]
  rw [ae_iff]
  apply measure_zero_of_large_thresholds (K^2) (e^2) (pow_pos he _)
  intro k
  refine (mul_le_mul_right (measure_mono ?_) _).trans (hb k)
  exact fun ω hω => not_not.mp fun hk => hω ⟨k, hk⟩

private def rationalLeft (v : ℝ) : Filter ℚ := comap ((↑) : ℚ → ℝ) (𝓝[<] v)

/- Failure of the Cauchy condition in every rational left neighborhood would supply
arbitrarily many successive disjoint pairs with a fixed positive separation in value. -/
private theorem path_left_limits {Y : ℚ → Ω → ℝ} {ω : Ω}
    (h : ∀ e : ℚ, 0 < e → ∃ k, ω ∉ largeMoves Y univ (e : ℝ) k) :
    ∀ v : ℝ, ∃ c : ℝ, Tendsto (fun u : ℚ => Y u ω) (rationalLeft v) (𝓝 c) := by
  intro v
  let y : ℚ → ℝ := fun u => Y u ω
  have hbasis := (nhdsLT_basis v).comap ((↑) : ℚ → ℝ)
  let hnb : NeBot (rationalLeft v) := hbasis.neBot_iff.2 (fun {_} ha => exists_rat_btwn ha)
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨hnb.map _, ?_⟩
  intro δ hδ
  have hnear : ∃ a : ℝ, a < v ∧ ∀ p q : ℚ, (p : ℝ) ∈ Ioo a v →
      (q : ℝ) ∈ Ioo a v → |y q - y p| < δ := by
    by_contra! hno
    obtain ⟨e, he, heδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
    obtain ⟨k, hk⟩ := h e (by exact_mod_cast he)
    let W := {p : ℚ × ℚ // p.1 < p.2 ∧ (p.2 : ℝ) < v ∧ 2 * (e : ℝ) ≤ |y p.2 - y p.1|}
    have hex (a : ℝ) (ha : a < v) : ∃ p : W, a < (p.1.1 : ℝ) := by
      obtain ⟨p, q, hp, hq, hpq⟩ := hno a ha
      have hpq' : 2 * (e : ℝ) ≤ |y q - y p| := by linarith
      rcases lt_trichotomy p q with hlt | heq | hgt
      · exact ⟨⟨(p, q), hlt, hq.2, hpq'⟩, hp.1⟩
      · subst q
        simp at hpq
        linarith
      · exact ⟨⟨(q, p), hgt, hp.2, by rwa [abs_sub_comm]⟩, hq.1⟩
    let next (p : W) : W := (hex (p.1.2 : ℝ) p.2.2.1).choose
    let p : ℕ → W := Nat.rec (hex (v - 1) (by linarith)).choose fun _ w => next w
    have hstep (j : ℕ) : (p j).1.2 < (p (j + 1)).1.1 :=
      Rat.cast_lt.1 (hex ((p j).1.2 : ℝ) (p j).2.2.1).choose_spec
    have hmono : StrictMono fun j => (p j).1.1 :=
      strictMono_nat_of_lt_succ fun j => (p j).2.1.trans (hstep j)
    apply hk
    refine ⟨⟨fun j => (p j.val).1, fun j => ⟨mem_univ _, mem_univ _, (p j.val).2.1⟩, ?_⟩,
      fun j => (p j.val).2.2.2⟩
    intro i j hij
    exact (hstep i.val).trans_le (hmono.monotone (Nat.succ_le_of_lt hij))
  obtain ⟨a, ha, hclose⟩ := hnear
  refine ⟨y '' (((↑) : ℚ → ℝ) ⁻¹' Ioo a v), (hbasis.map y).mem_of_mem ha, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  simpa only [Real.dist_eq] using hclose q p hq hp

private theorem ae_bounded_submartingale_left_limits [IsProbabilityMeasure μ]
    {F : Filtration ℚ m} {Y : ℚ → Ω → ℝ}
    (hY : Submartingale Y F μ) (h₀ : ∀ i ω, 0 ≤ Y i ω) (K : ℝ) (hK : ∀ i ω, Y i ω ≤ K)
    :
    ∀ᵐ ω ∂μ, ∀ v : ℝ, ∃ c : ℝ, Tendsto (fun u : ℚ => Y u ω) (rationalLeft v) (𝓝 c) := by
  have hE (e : ℚ) : ∀ᵐ ω ∂μ, 0 < e → ∃ k, ω ∉ largeMoves Y univ (e : ℝ) k := by
    by_cases he : 0 < e
    · exact (ae_finitely_many_largeMoves hY h₀ K hK (e := (e : ℝ))
        (by exact_mod_cast he)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  exact (ae_all_iff.2 hE).mono fun _ h => path_left_limits h

/- For each integer k the positive part of k minus the process is a bounded submartingale.
The maximal bound ensures that some such clipping agrees with k minus the process
at all rational times along almost every path. -/
private theorem ae_nonneg_supermartingale_left_limits [IsProbabilityMeasure μ] {F : Filtration ℚ m} {S : ℚ → Ω → ℝ}
    (hS : Supermartingale S F μ) (hS₀ : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ S i ω)
    (C : ℝ) (hC : ∀ i, ∫ ω, S i ω ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ∀ v : ℝ, ∃ c : ℝ, Tendsto (fun u : ℚ => S u ω) (rationalLeft v) (𝓝 c) := by
  let T : ℚ → Ω → ℝ := fun i ω => max (S i ω) 0
  have hST (i : ℚ) : S i =ᵐ[μ] T i :=
    (hS₀ i).mono fun _ h => (max_eq_left h).symm
  have hT : Supermartingale T F μ := by
    refine hS.congr (fun i => ?_) hST
    have hzero : StronglyMeasurable[F i] (fun _ : Ω => (0 : ℝ)) := stronglyMeasurable_const
    exact @StronglyMeasurable.sup _ _ _ _ (F i) _ _ _ (hS.stronglyMeasurable i) hzero
  have hT₀ (i : ℚ) (ω : Ω) : 0 ≤ T i ω := le_max_right _ _
  have hTC (i : ℚ) : ∫ ω, T i ω ∂μ ≤ C := by
    rw [← integral_congr_ae (hST i)]
    exact hC i
  let Y (k : ℕ) : ℚ → Ω → ℝ := fun i ω => max ((k : ℝ) - T i ω) 0
  have hY (k : ℕ) : Submartingale (Y k) F μ :=
    ((martingale_const F μ (k : ℝ)).submartingale.sub_supermartingale hT).pos
  have hYrange (k : ℕ) (i : ℚ) (ω : Ω) : Y k i ω ≤ k :=
    max_le (sub_le_self _ (hT₀ i ω)) (Nat.cast_nonneg _)
  have hL (k : ℕ) := ae_bounded_submartingale_left_limits (hY k) (fun _ _ => le_max_right _ _)
    (k : ℝ) (hYrange k)
  filter_upwards [ae_all_iff.2 hST, ae_bdd_nonneg_supermartingale hT hT₀ C hTC, ae_all_iff.2 hL]
    with ω hEq ⟨R, hR⟩ hlim
  intro v
  obtain ⟨k, hk⟩ := exists_nat_gt R
  obtain ⟨d, hd⟩ := hlim k v
  refine ⟨(k : ℝ) - d, (tendsto_const_nhds.sub hd).congr' (Eventually.of_forall fun u => ?_)⟩
  change (k : ℝ) - Y k u ω = S u ω
  rw [hEq u]
  unfold Y
  rw [max_eq_left (sub_nonneg.mpr ((hR u).trans hk.le)), sub_sub_cancel]

/- On a bounded time interval the terminal conditional absolute moment dominates X.
It and its difference with X are almost surely nonnegative supermartingales. -/
private theorem ae_clamped_left_limits [IsProbabilityMeasure μ] {F : Filtration ℝ m} {X : ℝ → Ω → ℝ}
    (hX : Submartingale X F μ) (a b : ℚ) (hab : a ≤ b) :
    ∀ᵐ ω ∂μ, ∀ v : ℝ, ∃ c : ℝ,
      Tendsto (fun u : ℚ => X ((max a (min b u) : ℚ) : ℝ) ω) (rationalLeft v) (𝓝 c) := by
  let g : ℚ → ℝ := fun u => ((max a (min b u) : ℚ) : ℝ)
  have hg : Monotone g := by
    intro i j hij
    exact Rat.cast_le.2 (max_le_max_left _ (min_le_min_left _ hij))
  have hag (u : ℚ) : (a : ℝ) ≤ g u := Rat.cast_le.2 (le_max_left _ _)
  have hgb (u : ℚ) : g u ≤ (b : ℝ) := Rat.cast_le.2 (max_le hab (min_le_left _ _))
  let B : Ω → ℝ := fun ω => |X (b : ℝ) ω|
  have hB : Integrable B μ := (hX.integrable _).abs
  let Z : ℝ → Ω → ℝ := fun t => μ[B | F t]
  have hZ : Martingale Z F μ := martingale_condExp B F μ
  let G := reindex F hg
  let M : ℚ → Ω → ℝ := Z ∘ g
  let S : ℚ → Ω → ℝ := M - X ∘ g
  have hM : Supermartingale M G μ := supermartingale_reindex hZ.supermartingale hg
  have hS : Supermartingale S G μ := hM.sub_submartingale (submartingale_reindex hX hg)
  have hM₀ (u : ℚ) : ∀ᵐ ω ∂μ, 0 ≤ M u ω :=
    condExp_nonneg (Eventually.of_forall fun ω => abs_nonneg (X (b : ℝ) ω))
  have hS₀ (u : ℚ) : ∀ᵐ ω ∂μ, 0 ≤ S u ω := by
    have hbound : X (g u) ≤ᵐ[μ] μ[B | F (g u)] :=
      (hX.ae_le_condExp (hgb u)).trans
        (condExp_mono (hX.integrable (b : ℝ)) hB (Eventually.of_forall fun ω => le_abs_self _))
    exact hbound.mono fun ω hω => sub_nonneg.mpr hω
  let C := ∫ ω, B ω ∂μ
  have hMC (u : ℚ) : (∫ ω, M u ω ∂μ) = C := integral_condExp (F.le (g u))
  have hSC (u : ℚ) : (∫ ω, S u ω ∂μ) ≤ C - ∫ ω, X (a : ℝ) ω ∂μ := by
    have hle := hX.setIntegral_le (hag u) (MeasurableSet.univ : MeasurableSet[F (a : ℝ)] univ)
    simp only [setIntegral_univ] at hle
    change (∫ ω, M u ω - X (g u) ω ∂μ) ≤ _
    rw [integral_sub (hM.integrable u) (hX.integrable (g u)), hMC]
    linarith
  filter_upwards [ae_nonneg_supermartingale_left_limits hM hM₀ C (fun u => (hMC u).le),
    ae_nonneg_supermartingale_left_limits hS hS₀ _ hSC] with ω hm hs
  intro v
  obtain ⟨c, hc⟩ := hm v
  obtain ⟨d, hd⟩ := hs v
  refine ⟨c - d, (hc.sub hd).congr' (Eventually.of_forall fun u => ?_)⟩
  change M u ω - (M u ω - X (g u) ω) = X (g u) ω
  ring

private theorem regularization [IsProbabilityMeasure μ] {F : Filtration ℝ m} {X : ℝ → Ω → ℝ}
    (hX : Submartingale X F μ) :
    ∀ᵐ ω ∂μ, ∀ v : ℝ, ∃ c : ℝ, Tendsto (fun u : ℚ => X (u : ℝ) ω) (rationalLeft v) (𝓝 c) := by
  have h (n : ℕ) := ae_clamped_left_limits hX (-(n : ℚ)) (n : ℚ)
    (by have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n; linarith)
  filter_upwards [ae_all_iff.2 h] with ω hw
  intro v
  obtain ⟨n, hn⟩ := exists_nat_gt |v|
  have hv₁ : -(n : ℝ) < v := by linarith [neg_abs_le v]
  have hv₂ : v < (n : ℝ) := (le_abs_self v).trans_lt hn
  obtain ⟨c, hc⟩ := hw n v
  refine ⟨c, hc.congr' ?_⟩
  have hmem : (((↑) : ℚ → ℝ) ⁻¹' Ioo (-(n : ℝ)) v) ∈ rationalLeft v :=
    preimage_mem_comap (Ioo_mem_nhdsLT hv₁)
  filter_upwards [hmem] with u hu
  change -(n : ℝ) < (u : ℝ) ∧ (u : ℝ) < v at hu
  have hu₁ : (-(n : ℚ)) ≤ u := by exact_mod_cast hu.1.le
  have hur : (u : ℝ) ≤ (n : ℝ) := hu.2.le.trans hv₂.le
  have hu₂ : u ≤ (n : ℚ) := by exact_mod_cast hur
  simp [min_eq_right hu₂, max_eq_right hu₁]

end OMA.MartingaleRegularization

open OMA.MartingaleRegularization

theorem OMA.solution : type_of% @OMA.S_mo_449359.main := by
  intro Ω m μ hμ F X hX
  exact regularization hX
