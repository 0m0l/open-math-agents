import OMAStatements.S_mo_255913

/-
Crux. Equality of gated finite-dimensional laws at a finite cutoff.

theorem killed_cylinder_law {Ω M J : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M] [Fintype J]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (hX : IsCTMC P X Q)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinit : ∀ i, P.real {w | X w 0 = i} = μ.real {i})
    {K : Set M} (hK : K.Finite) (T : Time) (t : J → Time) (ht : ∀ j, t j ≤ T)
    (C : J → Set M) :
    P {w | survivesThrough K (X w) T ∧ ∀ j, X w (t j) ∈ C j} =
      (μ.prod cloudLaw) {w |
        killedTrace l Q K (cloudMeasure w.2) w.1 T ≠ none ∧
        ∀ j, ∃ a ∈ C j, killedTrace l Q K (cloudMeasure w.2) w.1 (t j) = some a}
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology BigOperators
open OMA.S_mo_255913

namespace OMA.Mo255913

private theorem offDiagonalRate_nonneg {M : Type*} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (i j : M) : 0 ≤ offDiagonalRate Q i j := by
  by_cases h : i = j
  · simp [offDiagonalRate, h]
  · simpa [offDiagonalRate, h] using hQ.1 i j h

private theorem exitRate_nonneg {M : Type*} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (i : M) : 0 ≤ -Q i i := by
  rw [← (hQ.2 i).tsum_eq]
  exact tsum_nonneg (offDiagonalRate_nonneg hQ i)

private noncomputable def markPrefix {M : Type*}
    (l : M ↪ ℕ) (f : M → ℝ) (n : ℕ) : ℝ :=
  ∑' k, if l k < n then f k else 0

private theorem summable_markPrefix {M : Type*}
    (l : M ↪ ℕ) (f : M → ℝ) (n : ℕ) :
    Summable (fun k ↦ if l k < n then f k else 0) := by
  have hfin : ({k | l k < n} : Set M).Finite :=
    (finite_lt_nat n).preimage l.injective.injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ ?_
  have hn : ¬ l k < n := fun h ↦ hk (hfin.mem_toFinset.mpr h)
  simp [hn]

private theorem markPrefix_nonneg {M : Type*} {l : M ↪ ℕ} {f : M → ℝ}
    (hf : ∀ k, 0 ≤ f k) (n : ℕ) : 0 ≤ markPrefix l f n := by
  exact tsum_nonneg fun k ↦ by split <;> simp [hf]

private theorem markPrefix_add_le {M : Type*} {l : M ↪ ℕ} {f : M → ℝ}
    (hf : ∀ k, 0 ≤ f k) {i : M} {n : ℕ} (hn : l i < n) :
    markPrefix l f (l i) + f i ≤ markPrefix l f n := by
  have hs : Summable (fun k ↦ if k = i then f i else 0) := by
    refine summable_of_ne_finset_zero (s := {i}) fun k hk ↦ ?_
    exact if_neg (fun h ↦ hk (by simp [h]))
  have ht : (∑' k : M, if k = i then f i else 0) = f i := by simp
  rw [← ht]
  unfold markPrefix
  rw [← (summable_markPrefix l f (l i)).tsum_add hs]
  refine Summable.tsum_le_tsum ?_ ((summable_markPrefix l f (l i)).add hs)
    (summable_markPrefix l f n)
  intro k
  by_cases hki : k = i
  · subst k
    simp [hn]
  · by_cases hk : l k < l i
    · simp [hk, hki, hk.trans hn]
    · by_cases hk' : l k < n
      · simp [hk, hki, hk', hf]
      · simp [hk, hki, hk']

private theorem rowInterval_subset {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (i j : M) :
    markInterval l Q i j ⊆
      Ico (markPrefix l (fun k ↦ -Q k k) (l i))
        (markPrefix l (fun k ↦ -Q k k) (l i) + -Q i i) := by
  let f := offDiagonalRate Q i
  have hf : ∀ k, 0 ≤ f k := offDiagonalRate_nonneg hQ i
  have hs : Summable (fun k ↦ if k = j then f j else 0) := by
    refine summable_of_ne_finset_zero (s := {j}) fun k hk ↦ ?_
    exact if_neg (fun h ↦ hk (by simp [h]))
  have ht : (∑' k : M, if k = j then f j else 0) = f j := by simp
  have hbound : markPrefix l f (l j) + f j ≤ -Q i i := by
    rw [← (hQ.2 i).tsum_eq, ← ht]
    unfold markPrefix
    rw [← (summable_markPrefix l f (l j)).tsum_add hs]
    refine Summable.tsum_le_tsum ?_ ((summable_markPrefix l f (l j)).add hs)
      (hQ.2 i).summable
    intro k
    by_cases hkj : k = j
    · subst k
      simp [f]
    · by_cases hk : l k < l j
      · simp [hk, hkj, f]
      · simp [hk, hkj, hf, f]
  intro y hy
  change
    (markPrefix l (fun k ↦ -Q k k) (l i) + markPrefix l f (l j) ≤ y) ∧
    (y < markPrefix l (fun k ↦ -Q k k) (l i) + markPrefix l f (l j) + f j) at hy
  exact ⟨by linarith [markPrefix_nonneg (l := l) hf (l j)], by linarith [hy.2]⟩

private theorem markInterval_disjoint {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {i j k m : M} (h : (i, j) ≠ (k, m)) :
    Disjoint (markInterval l Q i j) (markInterval l Q k m) := by
  have disjoint_of_lt {a b c d : ℝ} (hab : b ≤ c) :
      Disjoint (Ico a b) (Ico c d) := by
    rw [Set.disjoint_left]
    exact fun _ hx hy ↦ (hx.2.trans_le (hab.trans hy.1)).false
  have disjoint_row {a b c d : M} (hab : l a < l c) :
      Disjoint (markInterval l Q a b) (markInterval l Q c d) :=
    (disjoint_of_lt (markPrefix_add_le (exitRate_nonneg hQ) hab)).mono
      (rowInterval_subset hQ a b) (rowInterval_subset hQ c d)
  have disjoint_col {a b c : M} (hbc : l b < l c) :
      Disjoint (markInterval l Q a b) (markInterval l Q a c) := by
    apply disjoint_of_lt
    change
      markPrefix l (fun k ↦ -Q k k) (l a) +
        markPrefix l (offDiagonalRate Q a) (l b) + offDiagonalRate Q a b ≤
      markPrefix l (fun k ↦ -Q k k) (l a) + markPrefix l (offDiagonalRate Q a) (l c)
    linarith [markPrefix_add_le (offDiagonalRate_nonneg hQ a) hbc]
  rcases lt_trichotomy (l i) (l k) with hl | he | hg
  · exact disjoint_row hl
  · have hik := l.injective he
    subst k
    have hjm : j ≠ m := fun hjm ↦ h (by rw [hjm])
    rcases lt_or_gt_of_ne (fun e ↦ hjm (l.injective e)) with hl | hg
    · exact disjoint_col hl
    · exact (disjoint_col hg).symm
  · exact (disjoint_row hg).symm

private theorem jumpSize_on_markInterval {M : Type*}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q)
    {i j : M} {y : ℝ} (hy : y ∈ markInterval l Q i j) :
    jumpSize l Q i y = (l j : ℝ) - l i := by
  unfold jumpSize
  rw [tsum_eq_single j]
  · simp [hy]
  · intro k hk
    have hd : Disjoint (markInterval l Q i j) (markInterval l Q i k) :=
      markInterval_disjoint hQ (fun e ↦ hk (congrArg Prod.snd e).symm)
    exact indicator_of_notMem (fun h ↦ Set.disjoint_left.mp hd hy h) _

private theorem jumpSize_off_markIntervals {M : Type*}
    {l : M ↪ ℕ} {Q : M → M → ℝ} {i : M} {y : ℝ}
    (hy : ∀ j, y ∉ markInterval l Q i j) : jumpSize l Q i y = 0 := by
  simp [jumpSize, indicator_of_notMem, hy]

private theorem volume_markInterval {M : Type*} (l : M ↪ ℕ)
    (Q : M → M → ℝ) (i j : M) :
    volume (markInterval l Q i j) = ENNReal.ofReal (offDiagonalRate Q i j) := by
  rw [markInterval, Real.volume_Ico]
  congr 1
  ring

private noncomputable def rowMarks {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (i : M) : Set ℝ := ⋃ j, markInterval l Q i j

private theorem measurableSet_rowMarks {M : Type*} [Countable M] (l : M ↪ ℕ)
    (Q : M → M → ℝ) (i : M) : MeasurableSet (rowMarks l Q i) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

private theorem volume_rowMarks {M : Type*} [Countable M] {l : M ↪ ℕ}
    {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (i : M) :
    volume (rowMarks l Q i) = ENNReal.ofReal (-Q i i) := by
  unfold rowMarks
  rw [measure_iUnion (fun j k hjk ↦
    markInterval_disjoint hQ (fun e ↦ hjk (congrArg Prod.snd e)))
    (fun _ ↦ measurableSet_Ico)]
  simp_rw [volume_markInterval]
  rw [← ENNReal.ofReal_tsum_of_nonneg (offDiagonalRate_nonneg hQ i) (hQ.2 i).summable,
    (hQ.2 i).tsum_eq]

private theorem timeMarkIntensity_Ioc_prod (a b : Time) (A : Set ℝ) :
    timeMarkIntensity (Ioc a b ×ˢ A) = ENNReal.ofReal ((b : ℝ) - a) * volume A := by
  rw [timeMarkIntensity, Measure.prod_prod, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have him : ((↑) : Time → ℝ) '' Ioc a b = Ioc (a : ℝ) (b : ℝ) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      exact ⟨⟨x, a.coe_nonneg.trans hx.1.le⟩, hx, rfl⟩
  rw [him, Real.volume_Ioc]

private theorem poisson_count_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Ω → Measure TimeMark} (hν : IsPoissonRandomMeasure P ν)
    {A : Set TimeMark} (hA : MeasurableSet A) (hfin : timeMarkIntensity A ≠ ∞) (n : ℕ) :
    P.real {ω | ν ω A = (n : ℝ≥0∞)} =
      Real.exp (-timeMarkIntensity.real A) * timeMarkIntensity.real A ^ n / (n.factorial : ℝ) := by
  have hn : MeasurableSet {x : ℝ≥0∞ | x = (n : ℝ≥0∞)} := measurableSet_singleton _
  rw [(hν.2.1 A hA hfin).measureReal_eq hn, measureReal_def,
    Measure.map_apply (measurable_of_countable _) hn]
  have heq : ((↑) : ℕ → ℝ≥0∞) ⁻¹' {x | x = (n : ℝ≥0∞)} = {n} := by
    ext k
    simp
  rw [heq, ← measureReal_def, poissonMeasure_real_singleton]
  rfl

private theorem poisson_count_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Ω → Measure TimeMark} (hν : IsPoissonRandomMeasure P ν)
    {A B : Set TimeMark} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    IndepFun (fun ω ↦ ν ω A) (fun ω ↦ ν ω B) P := by
  let S : Fin 2 → Set TimeMark := ![A, B]
  have hs (i : Fin 2) : MeasurableSet (S i) := by
    fin_cases i
    · exact hA
    · exact hB
  have hd : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [S, hAB.symm]
  have hi := hν.2.2.2 2 S hs hd
  exact hi.indepFun (i := 0) (j := 1) (by decide)

private theorem poisson_single_hit_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Ω → Measure TimeMark} (hν : IsPoissonRandomMeasure P ν)
    {A B : Set TimeMark} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (hfin : timeMarkIntensity B ≠ ∞) :
    P.real {ω | ν ω A = 1 ∧ ν ω B = 1} =
      Real.exp (-timeMarkIntensity.real B) * timeMarkIntensity.real A := by
  have hfinA : timeMarkIntensity A ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hAB)
  have hfinD : timeMarkIntensity (B \ A) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have hsplit (μ : Measure TimeMark) : μ (B \ A) + μ A = μ B := by
    simpa [inter_eq_right.mpr hAB] using measure_sdiff_add_inter (μ := μ) B hA
  have hset :
      {ω | ν ω A = 1 ∧ ν ω B = 1} =
        (fun ω ↦ ν ω A) ⁻¹' ({1} : Set ℝ≥0∞) ∩
          (fun ω ↦ ν ω (B \ A)) ⁻¹' ({0} : Set ℝ≥0∞) := by
    ext ω
    change (ν ω A = 1 ∧ ν ω B = 1) ↔ (ν ω A = 1 ∧ ν ω (B \ A) = 0)
    rw [← hsplit (ν ω)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, (ENNReal.add_left_inj (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp ?_⟩
      simpa [h1] using h2
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  have hi := poisson_count_indep hν hA (hB.diff hA) Set.disjoint_sdiff_right
  rw [hset, measureReal_def, hi.measure_inter_preimage_eq_mul _
    _ (measurableSet_singleton _) (measurableSet_singleton _), ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
  have h1 := poisson_count_probability hν hA hfinA 1
  have h0 := poisson_count_probability hν (hB.diff hA) hfinD 0
  simp only [Nat.cast_one, pow_one, Nat.factorial_one, div_one] at h1
  simp only [Nat.cast_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h0
  change P.real {ω | ν ω A = 1} * P.real {ω | ν ω (B \ A) = 0} = _
  rw [h1, h0]
  have hadd : timeMarkIntensity.real (B \ A) + timeMarkIntensity.real A =
      timeMarkIntensity.real B := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add hfinD hfinA, hsplit]
  rw [← hadd, neg_add, Real.exp_add]
  ring

private noncomputable def poissonGridKernel {M : Type*}
    (Q : M → M → ℝ) (t : Time) (i j : M) : ℝ :=
  (if i = j then 1 else 0) + (t : ℝ) * Real.exp ((t : ℝ) * Q i i) * Q i j

private def poissonGridEvent {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (a b : Time) (i j : M) (μ : Measure TimeMark) : Prop :=
  if i = j then
    μ (Ioc a b ×ˢ rowMarks l Q i) ≠ 1
  else
    μ (Ioc a b ×ˢ markInterval l Q i j) = 1 ∧ μ (Ioc a b ×ˢ rowMarks l Q i) = 1

private theorem poissonGridEvent_probability {Ω M : Type*} [MeasurableSpace Ω] [Countable M]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Ω → Measure TimeMark}
    (hν : IsPoissonRandomMeasure P ν) {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (a t : Time) (i j : M) :
    P.real {ω | poissonGridEvent l Q a (a + t) i j (ν ω)} = poissonGridKernel Q t i j := by
  let A := Ioc a (a + t) ×ˢ markInterval l Q i j
  let B := Ioc a (a + t) ×ˢ rowMarks l Q i
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ico
  have hB : MeasurableSet B := measurableSet_Ioc.prod (measurableSet_rowMarks l Q i)
  have hAB : A ⊆ B := fun z hz ↦ ⟨hz.1, mem_iUnion.mpr ⟨j, hz.2⟩⟩
  have hBval : timeMarkIntensity B = ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (-Q i i) := by
    simp [B, timeMarkIntensity_Ioc_prod, volume_rowMarks hQ, NNReal.coe_add]
  have hBfin : timeMarkIntensity B ≠ ∞ := by
    rw [hBval]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hBr : timeMarkIntensity.real B = (t : ℝ) * -Q i i := by
    simp [measureReal_def, hBval, ENNReal.toReal_mul, ENNReal.toReal_ofReal,
      exitRate_nonneg hQ i]
  by_cases hij : i = j
  · subst j
    have hcompl : {ω | poissonGridEvent l Q a (a + t) i i (ν ω)} =
        {ω | ν ω B = 1}ᶜ := by
      ext ω
      simp [poissonGridEvent, B]
    have hm : MeasurableSet {ω | ν ω B = 1} := (hν.1 B hB) (measurableSet_singleton 1)
    rw [hcompl, probReal_compl_eq_one_sub hm]
    have hp := poisson_count_probability hν hB hBfin 1
    simp only [Nat.cast_one, pow_one, Nat.factorial_one, div_one] at hp
    rw [hp, hBr]
    rw [poissonGridKernel, if_pos rfl]
    rw [mul_neg, neg_neg]
    ring
  · have hAr : timeMarkIntensity.real A = (t : ℝ) * Q i j := by
      have hj := hQ.1 i j hij
      simp [A, measureReal_def, timeMarkIntensity_Ioc_prod, volume_markInterval,
        NNReal.coe_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal, offDiagonalRate, hij, hj]
    change P.real {ω | if i = j then ν ω B ≠ 1 else ν ω A = 1 ∧ ν ω B = 1} = _
    rw [show {ω | if i = j then ν ω B ≠ 1 else ν ω A = 1 ∧ ν ω B = 1} =
        {ω | ν ω A = 1 ∧ ν ω B = 1} by simp [hij]]
    rw [poisson_single_hit_probability hν hA hB hAB hBfin, hAr, hBr,
      poissonGridKernel, if_neg hij, zero_add, mul_neg, neg_neg]
    ring

private theorem poissonGridKernel_derivative {M : Type*} (Q : M → M → ℝ) (i j : M) :
    Tendsto (fun t ↦ (poissonGridKernel Q t i j - poissonGridKernel Q 0 i j) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (Q i j)) := by
  have hcont : Continuous (fun t : Time ↦ Real.exp ((t : ℝ) * Q i i) * Q i j) := by
    fun_prop
  have hlim : Tendsto (fun t : Time ↦ Real.exp ((t : ℝ) * Q i i) * Q i j)
      (𝓝[>] 0) (𝓝 (Q i j)) := by
    simpa [ContinuousWithinAt] using
      hcont.continuousAt.continuousWithinAt (x := (0 : Time)) (s := Ioi 0)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : Time))] with t ht
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt (show (0 : ℝ) < t from ht)
  simp only [poissonGridKernel, NNReal.coe_zero, zero_mul, add_zero, add_sub_cancel_left]
  field_simp

/- The backward recursion computes the expectation of a product of tests,
   taking the kernels in reverse chronological order. -/
private noncomputable def backwardGrid {I : Type*} [Fintype I]
    (p : ℕ → I → I → ℝ) (g : ℕ → I → ℝ) (f : I → ℝ) : ℕ → I → ℝ
  | 0 => f
  | n + 1 => fun i ↦ g n i * ∑ j, p n i j * backwardGrid p g f n j

private theorem abs_kernel_sum {I : Type*} [Fintype I]
    (p f : I → ℝ) (c : ℝ) (hp : ∀ j, 0 ≤ p j) (hf : ∀ j, |f j| ≤ c) :
    |∑ j, p j * f j| ≤ (∑ j, p j) * c := by
  calc
    |∑ j, p j * f j| ≤ ∑ j, |p j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, p j * c := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hp j)]
      exact mul_le_mul_of_nonneg_left (hf j) (hp j)
    _ = _ := (Finset.sum_mul ..).symm

private theorem abs_backwardGrid {I : Type*} [Fintype I]
    {p : ℕ → I → I → ℝ} {g : ℕ → I → ℝ} {f : I → ℝ}
    (hp : ∀ n i j, 0 ≤ p n i j) (hp' : ∀ n i, ∑ j, p n i j ≤ 1)
    (hg : ∀ n i, |g n i| ≤ 1) (hf : ∀ i, |f i| ≤ 1) :
    ∀ n i, |backwardGrid p g f n i| ≤ 1 := by
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro i
    have hs := abs_kernel_sum (p n i) (backwardGrid p g f n) 1 (hp n i) ih
    rw [mul_one] at hs
    rw [backwardGrid, abs_mul]
    exact mul_le_one₀ (hg n i) (abs_nonneg _) (hs.trans (hp' n i))

private theorem backwardGrid_error {I : Type*} [Fintype I]
    {p q : ℕ → I → I → ℝ} {g : ℕ → I → ℝ} {f : I → ℝ} {e : ℕ → ℝ}
    (hp : ∀ n i j, 0 ≤ p n i j) (hp' : ∀ n i, ∑ j, p n i j ≤ 1)
    (hq : ∀ n i j, 0 ≤ q n i j) (hq' : ∀ n i, ∑ j, q n i j ≤ 1)
    (hg : ∀ n i, |g n i| ≤ 1) (hf : ∀ i, |f i| ≤ 1)
    (he : ∀ n i, ∑ j, |p n i j - q n i j| ≤ e n) :
    ∀ n i, |backwardGrid p g f n i - backwardGrid q g f n i| ≤
      ∑ k ∈ Finset.range n, e k := by
  let a := backwardGrid p g f
  let b := backwardGrid q g f
  have hb : ∀ n i, |b n i| ≤ 1 := abs_backwardGrid hq hq' hg hf
  intro n
  change ∀ i, |a n i - b n i| ≤ _
  induction n with
  | zero => simp [a, b, backwardGrid]
  | succ n ih =>
    intro i
    have hs := abs_kernel_sum (p n i) (fun j ↦ a n j - b n j)
      (∑ k ∈ Finset.range n, e k) (hp n i) ih
    have hc : 0 ≤ ∑ k ∈ Finset.range n, e k := le_trans (abs_nonneg _) (ih i)
    have hs' : |∑ j, p n i j * (a n j - b n j)| ≤ ∑ k ∈ Finset.range n, e k :=
      hs.trans (mul_le_of_le_one_left hc (hp' n i))
    have hu :
        |∑ j, (p n i j - q n i j) * b n j| ≤ e n := by
      calc
        _ ≤ ∑ j, |(p n i j - q n i j) * b n j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |p n i j - q n i j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hb n j) (abs_nonneg (p n i j - q n i j))
        _ ≤ _ := he n i
    have hid :
        a (n + 1) i - b (n + 1) i =
          g n i * ((∑ j, p n i j * (a n j - b n j)) +
            ∑ j, (p n i j - q n i j) * b n j) := by
      change g n i * (∑ j, p n i j * a n j) - g n i * (∑ j, q n i j * b n j) = _
      rw [← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hid, abs_mul, Finset.sum_range_succ]
    calc
      _ ≤ 1 * |(∑ j, p n i j * (a n j - b n j)) +
          ∑ j, (p n i j - q n i j) * b n j| :=
        mul_le_mul_of_nonneg_right (hg n i) (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact (abs_add_le _ _).trans (add_le_add hs' hu)

private theorem row_error_of_same_derivative {I : Type*} [Fintype I]
    {p q : Time → I → I → ℝ} {A : I → I → ℝ} (h0 : p 0 = q 0)
    (hp : ∀ i j, Tendsto (fun t ↦ (p t i j - p 0 i j) / (t : ℝ)) (𝓝[>] 0) (𝓝 (A i j)))
    (hq : ∀ i j, Tendsto (fun t ↦ (q t i j - q 0 i j) / (t : ℝ)) (𝓝[>] 0) (𝓝 (A i j)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Time, 0 < t → (t : ℝ) < δ →
      ∀ i, ∑ j, |p t i j - q t i j| ≤ ε * (t : ℝ) := by
  have habs (i j : I) : Tendsto (fun t : Time ↦ |(p t i j - q t i j) / (t : ℝ)|)
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((hp i j).sub (hq i j)).abs
    simp only [sub_self, abs_zero] at h
    convert h using 1
    ext t
    rw [← sub_div, h0]
    simp
  have hs (i : I) : Tendsto (fun t : Time ↦ ∑ j, |(p t i j - q t i j) / (t : ℝ)|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ habs i j)
  have hev : ∀ᶠ t : Time in 𝓝[>] 0, ∀ i,
      (∑ j, |(p t i j - q t i j) / (t : ℝ)|) < ε :=
    Filter.eventually_all.2 fun i ↦ (hs i).eventually (gt_mem_nhds he)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun t ht htd i ↦ ?_⟩
  have hball : t ∈ Metric.ball (0 : Time) δ := by
    simpa [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using htd
  have h := hsub (show t ∈ Metric.ball (0 : Time) δ ∩ Ioi 0 from ⟨hball, ht⟩) i
  have ht' : (0 : ℝ) < t := ht
  simp only [abs_div, abs_of_nonneg ht'.le, ← Finset.sum_div] at h
  exact (div_lt_iff₀ ht').mp h |>.le

private theorem finite_image_timeInterval {M : Type*} {x xLeft : Time → M}
    (hx : HasJumpPath x xLeft) (t : Time) : (x '' Icc 0 t).Finite := by
  have hlocal (s : Time) :
      ∃ U : Set Time, IsOpen U ∧ s ∈ U ∧ x '' U ⊆ {x s, xLeft s} := by
    obtain ⟨ε, hε, hr⟩ := hx.1 s
    have hsε : s < s + ε := lt_add_of_pos_right s hε
    by_cases hs : s = 0
    · refine ⟨Iio (s + ε), isOpen_Iio, hsε, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      have hsa : s ≤ a := hs ▸ (by positivity : (0 : Time) ≤ a)
      rw [hr a ⟨hsa, ha⟩]
      simp
    · obtain ⟨δ, hδ, hl⟩ := hx.2 s (pos_iff_ne_zero.mpr hs)
      refine ⟨Ioo (s - δ) (s + ε), isOpen_Ioo, ⟨tsub_lt_self (pos_iff_ne_zero.mpr hs) hδ, hsε⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      rcases lt_or_ge a s with h | h
      · rw [hl a ⟨ha.1, h⟩]
        simp
      · rw [hr a ⟨h, ha.2⟩]
        simp
  choose U ho hm hU using hlocal
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : Time)) (b := t)).elim_finite_subcover U ho
    (fun s _ ↦ mem_iUnion.mpr ⟨s, hm s⟩)
  have hfin : (⋃ s ∈ (D : Set Time), ({x s, xLeft s} : Set M)).Finite :=
    D.finite_toSet.biUnion fun s _ ↦ (finite_singleton (xLeft s)).insert (x s)
  refine hfin.subset ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hD hs)
  obtain ⟨haD, haU⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haD, hU a ⟨s, haU, rfl⟩⟩⟩

private def survivesThrough {M : Type*} (K : Set M) (x : Time → M) (t : Time) : Prop :=
  x t ∈ K ∧ ∀ q : ℚ, Real.toNNReal q ≤ t → x (Real.toNNReal q) ∈ K

private theorem survivesThrough_iff {M : Type*} {K : Set M} {x xLeft : Time → M}
    (hx : HasJumpPath x xLeft) (t : Time) :
    survivesThrough K x t ↔ ∀ s ≤ t, x s ∈ K := by
  refine ⟨?_, fun h ↦ ⟨h t le_rfl, fun q hq ↦ h (Real.toNNReal q) hq⟩⟩
  rintro ⟨ht, hq⟩ s hst
  rcases lt_or_eq_of_le hst with hst | rfl
  · obtain ⟨ε, hε, he⟩ := hx.1 s
    obtain ⟨q, _, hsq, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn s (min t (s + ε))).mp
      (lt_min hst (lt_add_of_pos_right s hε))
    have hqt := hqu.le.trans (min_le_left _ _)
    have hqe := hqu.trans_le (min_le_right _ _)
    simpa only [he _ ⟨hsq.le, hqe⟩] using hq q hqt
  · exact ht

private theorem measurable_history_eval {Ω M : Type*} [MeasurableSpace M] [Countable M]
    (X : Ω → Time → M) {s t : Time} (ht : t ≤ s) :
    Measurable[history X s] (fun ω ↦ X ω t) := by
  let : MeasurableSpace Ω := history X s
  refine measurable_to_countable' fun i ↦ MeasurableSpace.GenerateMeasurable.basic _ ?_
  exact ⟨t, ht, i, rfl⟩

private theorem measurableSet_survivesThrough {Ω M : Type*}
    [MeasurableSpace M] [Countable M] [DiscreteMeasurableSpace M]
    (X : Ω → Time → M) (K : Set M) {s t : Time} (ht : t ≤ s) :
    MeasurableSet[history X s] {ω | survivesThrough K (X ω) t} := by
  have hset :
      {ω | survivesThrough K (X ω) t} =
        (fun ω ↦ X ω t) ⁻¹' K ∩
          ⋂ q : ℚ, ⋂ (_ : Real.toNNReal q ≤ t), (fun ω ↦ X ω (Real.toNNReal q)) ⁻¹' K := by
    ext ω
    simp [survivesThrough]
  rw [hset]
  exact ((measurable_history_eval X ht) (MeasurableSet.of_discrete)).inter
    (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun hq ↦
      (measurable_history_eval X (hq.trans ht)) MeasurableSet.of_discrete)

private theorem markov_event_probability {Ω M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {p : Time → M → M → ℝ} (hp : ∀ t i j, 0 ≤ p t i j)
    (hMarkov : ∀ s t j A, MeasurableSet[history X s] A →
      P (A ∩ {ω | X ω (s + t) = j}) = ∫⁻ ω in A, ENNReal.ofReal (p t (X ω s) j) ∂P)
    (hX : Measurable X) (s t : Time) (i j : M) {A : Set Ω}
    (hA : MeasurableSet[history X s] A) (hi : ∀ ω ∈ A, X ω s = i) :
    P.real (A ∩ {ω | X ω (s + t) = j}) = P.real A * p t i j := by
  have hm : MeasurableSet A := by
    refine MeasurableSpace.generateFrom_le ?_ _ hA
    rintro _ ⟨a, ha, k, rfl⟩
    exact ((measurable_pi_apply a).comp hX) (measurableSet_singleton k)
  rw [measureReal_def, hMarkov s t j A hA,
    setLIntegral_congr_fun hm (g := fun _ ↦ ENNReal.ofReal (p t i j)) (fun ω hω ↦ by
      rw [hi ω hω]), setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp t i j),
    measureReal_def, mul_comm]

private theorem poissonGridKernel_nonneg {M : Type*} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (t : Time) (i j : M) : 0 ≤ poissonGridKernel Q t i j := by
  by_cases hij : i = j
  · subst j
    have h := Real.add_one_le_exp ((t : ℝ) * -Q i i)
    have h' : (t : ℝ) * -Q i i ≤ Real.exp ((t : ℝ) * -Q i i) := by linarith
    have h'' := mul_le_mul_of_nonneg_right h' (Real.exp_pos ((t : ℝ) * Q i i)).le
    rw [← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero] at h''
    simp only [poissonGridKernel, eq_self, if_true]
    calc
      0 ≤ 1 - ((t : ℝ) * -Q i i) * Real.exp ((t : ℝ) * Q i i) := by linarith
      _ = _ := by ring
  · simp only [poissonGridKernel, if_neg hij, zero_add]
    exact mul_nonneg (by positivity) (hQ.1 i j hij)

private theorem poissonGridKernel_hasSum {M : Type*} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (t : Time) (i : M) : HasSum (poissonGridKernel Q t i) 1 := by
  let c := (t : ℝ) * Real.exp ((t : ℝ) * Q i i)
  have hd : HasSum (fun j : M ↦ if j = i then (1 + c * Q i i) else 0) (1 + c * Q i i) :=
    hasSum_ite_eq _ _
  have hs := hd.add ((hQ.2 i).mul_left c)
  convert hs using 1
  · ext j
    by_cases h : i = j
    · subst j
      simp [poissonGridKernel, offDiagonalRate, c]
    · simp [poissonGridKernel, offDiagonalRate, h, Ne.symm h, c]
  · ring

private theorem finite_kernel_comparison {M : Type*} {I : Type*} [Fintype I]
    (ι : I ↪ M) {Q : M → M → ℝ} {p : Time → M → M → ℝ}
    (hQ : IsRateMatrix Q) (hp : ∀ t i j, 0 ≤ p t i j) (hpsum : ∀ t i, HasSum (p t i) 1)
    (hp0 : ∀ i j, p 0 i j = if i = j then 1 else 0)
    (hder : ∀ i j, Tendsto (fun t ↦ (p t i j - p 0 i j) / (t : ℝ)) (𝓝[>] 0) (𝓝 (Q i j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (d : ℕ → Time) (g : ℕ → I → ℝ) (f : I → ℝ),
      (∀ k < n, 0 < d k ∧ (d k : ℝ) < δ) →
      (∀ k i, |g k i| ≤ 1) → (∀ i, |f i| ≤ 1) → ∀ i,
      |backwardGrid (fun k i j ↦ p (d k) (ι i) (ι j)) g f n i -
        backwardGrid (fun k i j ↦ poissonGridKernel Q (d k) (ι i) (ι j)) g f n i| ≤
        ε * ∑ k ∈ Finset.range n, (d k : ℝ) := by
  let a (t : Time) (i j : I) := p t (ι i) (ι j)
  let b (t : Time) (i j : I) := poissonGridKernel Q t (ι i) (ι j)
  have h0 : a 0 = b 0 := by
    funext i j
    simp [a, b, hp0, poissonGridKernel]
  obtain ⟨δ, hδ, he⟩ := row_error_of_same_derivative h0
    (fun i j ↦ hder (ι i) (ι j)) (fun i j ↦ poissonGridKernel_derivative Q (ι i) (ι j)) hε
  have hsub (r : M → ℝ) (hn : ∀ j, 0 ≤ r j) (hs : HasSum r 1) :
      ∑ j, r (ι j) ≤ 1 := by
    classical
    rw [← Finset.sum_map]
    exact hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun j _ ↦ hn j)
  refine ⟨δ, hδ, fun n d g f hd hg hf i ↦ ?_⟩
  let e (k : ℕ) := if k < n then ε * (d k : ℝ) else
    ∑ i : I, ∑ j, |a (d k) i j - b (d k) i j|
  have hbound (k : ℕ) (i : I) : ∑ j, |a (d k) i j - b (d k) i j| ≤ e k := by
    by_cases hk : k < n
    · simpa only [e, if_pos hk] using he _ (hd k hk).1 (hd k hk).2 i
    · simp only [e, if_neg hk]
      exact Finset.single_le_sum (f := fun i ↦ ∑ j, |a (d k) i j - b (d k) i j|)
        (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h := backwardGrid_error (fun k i j ↦ hp (d k) (ι i) (ι j))
    (fun k i ↦ hsub _ (hp (d k) (ι i)) (hpsum (d k) (ι i)))
    (fun k i j ↦ poissonGridKernel_nonneg hQ (d k) (ι i) (ι j))
    (fun k i ↦ hsub _ (poissonGridKernel_nonneg hQ (d k) (ι i))
      (poissonGridKernel_hasSum hQ (d k) (ι i))) hg hf hbound n i
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ if_pos (Finset.mem_range.mp hk)

private theorem poisson_pgf (r : ℝ≥0) (z : ℂ) :
    ∫ n : ℕ, z ^ n ∂(poissonMeasure r) = Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  simp only [Complex.real_smul]
  calc
    _ = ∑' n : ℕ, (Real.exp (-(r : ℝ)) : ℂ) * (((r : ℂ) * z) ^ n / n.factorial) := by
      congr with n
      push_cast
      rw [mul_pow]
      ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) * Complex.exp ((r : ℂ) * z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      congr 1
      ring

private theorem independent_integral_product {ι A : Type*} [MeasurableSpace A]
    (μ : ι → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → A → ℂ) (hf : ∀ i, Measurable (f i)) (s : Finset ι) :
    ∫ x : ι → A, ∏ j ∈ s, f j (x j) ∂(Measure.infinitePi μ) =
      ∏ j ∈ s, ∫ a, f j a ∂(μ j) := by
  let H (x : s → A) : ℂ := ∏ j : s, f j (x j)
  have hH : Measurable H := Finset.measurable_fun_prod _
    fun j _ ↦ (hf j).comp (measurable_pi_apply j)
  calc
    _ = ∫ x, H (s.restrict x) ∂(Measure.infinitePi μ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ (Finset.prod_coe_sort s (fun j ↦ f j (x j))).symm
    _ = ∫ x, H x ∂(Measure.pi fun j : s ↦ μ j) :=
      integral_restrict_infinitePi μ hH.aestronglyMeasurable
    _ = _ := by
      unfold H
      rw [integral_fintype_prod_eq_prod]
      exact Finset.prod_coe_sort s (fun j ↦ ∫ a, f j a ∂(μ j))

private theorem iid_integral_product {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℂ} (hf : Measurable f) (s : Finset ℕ) :
    ∫ x : ℕ → A, ∏ j ∈ s, f (x j) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
      (∫ x, f x ∂μ) ^ s.card := by
  rw [independent_integral_product _ _ (fun _ ↦ hf), Finset.prod_const]

private noncomputable def finiteCloudLaw {A : Type*} [MeasurableSpace A]
    (r : ℝ≥0) (μ : Measure A) : Measure (ℕ × (ℕ → A)) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)

private theorem finiteCloud_generatingFunctional {A : Type*} [MeasurableSpace A]
    (r : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℂ} (hf : Measurable f) (hbounded : ∀ x, ‖f x‖ ≤ 1) :
    ∫ w : ℕ × (ℕ → A), ∏ j ∈ Finset.range w.1, f (w.2 j) ∂(finiteCloudLaw r μ) =
      Complex.exp ((r : ℂ) * ((∫ x, f x ∂μ) - 1)) := by
  let H (w : ℕ × (ℕ → A)) := ∏ j ∈ Finset.range w.1, f (w.2 j)
  have hH : Measurable H := by
    refine measurable_from_prod_countable_right fun n ↦ ?_
    change Measurable (fun x : ℕ → A ↦ ∏ j ∈ Finset.range n, f (x j))
    exact Finset.measurable_fun_prod _ fun j _ ↦ hf.comp (measurable_pi_apply j)
  have hnorm (w : ℕ × (ℕ → A)) : ‖H w‖ ≤ 1 := by
    unfold H
    rw [norm_prod]
    calc
      _ ≤ ∏ _j ∈ Finset.range w.1, (1 : ℝ) :=
        Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hbounded (w.2 j))
      _ = _ := by simp
  have hm : Integrable H ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) :=
    Integrable.of_bound hH.aestronglyMeasurable 1 (Eventually.of_forall hnorm)
  change ∫ w, H w ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) = _
  rw [integral_prod _ hm]
  calc
    _ = ∫ n : ℕ, (∫ x, f x ∂μ) ^ n ∂(poissonMeasure r) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun n ↦ ?_
      simpa [H] using iid_integral_product μ hf (Finset.range n)
    _ = _ := poisson_pgf r _

private noncomputable def finiteCloud {A : Type*} [MeasurableSpace A]
    (w : ℕ × (ℕ → A)) : Measure A := ∑ j ∈ Finset.range w.1, Measure.dirac (w.2 j)

private theorem finiteCloud_apply {A : Type*} [MeasurableSpace A]
    (w : ℕ × (ℕ → A)) {B : Set A} (hB : MeasurableSet B) :
    finiteCloud w B = ∑ j ∈ Finset.range w.1, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.2 j) := by
  rw [finiteCloud, Measure.finsetSum_apply]
  simp_rw [Measure.dirac_apply' _ hB]
  rfl

private theorem measurable_finiteCloud_apply {A : Type*} [MeasurableSpace A]
    {B : Set A} (hB : MeasurableSet B) :
    Measurable (fun w : ℕ × (ℕ → A) ↦ finiteCloud w B) := by
  simp_rw [finiteCloud_apply _ hB]
  refine measurable_from_prod_countable_right fun n ↦ ?_
  change Measurable (fun x : ℕ → A ↦
    ∑ j ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x j))
  exact Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_const.indicator hB).comp (measurable_pi_apply j)

private noncomputable def markUpdate {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (i : M) (y : ℝ) : M :=
  if h : ∃ j, y ∈ markInterval l Q i j then h.choose else i

private theorem markUpdate_on_interval {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {i j : M} {y : ℝ} (h : y ∈ markInterval l Q i j) :
    markUpdate l Q i y = j := by
  unfold markUpdate
  rw [dif_pos ⟨j, h⟩]
  by_contra hne
  exact Set.disjoint_left.mp (markInterval_disjoint hQ (fun e ↦ hne (congrArg Prod.snd e)))
    (Exists.choose_spec (⟨j, h⟩ : ∃ j, y ∈ markInterval l Q i j)) h

private theorem label_markUpdate_sub {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (i : M) (y : ℝ) :
    (l (markUpdate l Q i y) : ℝ) - l i = jumpSize l Q i y := by
  by_cases h : ∃ j, y ∈ markInterval l Q i j
  · obtain ⟨j, hj⟩ := h
    rw [markUpdate_on_interval hQ hj, jumpSize_on_markInterval hQ hj]
  · rw [markUpdate, dif_neg h, sub_self, jumpSize_off_markIntervals (fun j hj ↦ h ⟨j, hj⟩)]

private theorem poissonGridEvent_unique {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {a b : Time} {μ : Measure TimeMark} {i j k : M}
    (hj : poissonGridEvent l Q a b i j μ) (hk : poissonGridEvent l Q a b i k μ) : j = k := by
  by_contra h
  by_cases hij : i = j
  · have hik : i ≠ k := fun e ↦ h (hij.symm.trans e)
    unfold poissonGridEvent at hj hk
    rw [if_pos hij] at hj
    rw [if_neg hik] at hk
    exact hj hk.2
  · by_cases hik : i = k
    · unfold poissonGridEvent at hj hk
      rw [if_neg hij] at hj
      rw [if_pos hik] at hk
      exact hk hj.2
    · let J := Ioc a b ×ˢ markInterval l Q i j
      let K := Ioc a b ×ˢ markInterval l Q i k
      let R := Ioc a b ×ˢ rowMarks l Q i
      have hj' : μ J = 1 ∧ μ R = 1 := by simpa [poissonGridEvent, hij, J, R] using hj
      have hk' : μ K = 1 ∧ μ R = 1 := by simpa [poissonGridEvent, hik, K, R] using hk
      have hd : Disjoint J K := by
        rw [Set.disjoint_left]
        exact fun _ hx hy ↦ Set.disjoint_left.mp
          (markInterval_disjoint hQ (fun e ↦ h (congrArg Prod.snd e))) hx.2 hy.2
      have hsub : J ∪ K ⊆ R := union_subset
        (fun _ hz ↦ ⟨hz.1, mem_iUnion.mpr ⟨j, hz.2⟩⟩)
        (fun _ hz ↦ ⟨hz.1, mem_iUnion.mpr ⟨k, hz.2⟩⟩)
      have hm : MeasurableSet K := measurableSet_Ioc.prod measurableSet_Ico
      have hm' := measure_mono (μ := μ) hsub
      rw [measure_union hd hm, hj'.1, hk'.1, hj'.2] at hm'
      norm_num at hm'

private noncomputable def gridNext {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (K : Set M) (a b : Time) (μ : Measure TimeMark) : Option M → Option M
  | none => none
  | some i => if h : ∃ j ∈ K, poissonGridEvent l Q a b i j μ then some h.choose else none

private theorem gridNext_eq_some {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {a b : Time} {μ : Measure TimeMark} {i j : M} :
    gridNext l Q K a b μ (some i) = some j ↔ j ∈ K ∧ poissonGridEvent l Q a b i j μ := by
  change (if h : ∃ k ∈ K, poissonGridEvent l Q a b i k μ then some h.choose else none) =
      some j ↔ _
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · exact fun hj ↦ poissonGridEvent_unique hQ h.choose_spec.2 hj.2
  · exact ⟨False.elim, fun hj ↦ h ⟨j, hj⟩⟩

private theorem measurableSet_poissonGridEvent {Ω M : Type*} [MeasurableSpace Ω]
    (l : M ↪ ℕ) (Q : M → M → ℝ) [Countable M]
    (ν : Ω → Measure TimeMark) {s a b : Time} (hb : b ≤ s)
    (hm : ∀ A : Set TimeMark, MeasurableSet A → A ⊆ Iic s ×ˢ (univ : Set ℝ) →
      Measurable (fun ω ↦ ν ω A)) (i j : M) :
    MeasurableSet {ω | poissonGridEvent l Q a b i j (ν ω)} := by
  let R := Ioc a b ×ˢ rowMarks l Q i
  let J := Ioc a b ×ˢ markInterval l Q i j
  have hR : MeasurableSet {ω | ν ω R = 1} :=
    (hm R (measurableSet_Ioc.prod (measurableSet_rowMarks l Q i))
      (fun z hz ↦ ⟨hz.1.2.trans hb, mem_univ _⟩)) (measurableSet_singleton 1)
  have hJ : MeasurableSet {ω | ν ω J = 1} :=
    (hm J (measurableSet_Ioc.prod measurableSet_Ico)
      (fun z hz ↦ ⟨hz.1.2.trans hb, mem_univ _⟩)) (measurableSet_singleton 1)
  by_cases hij : i = j
  · rw [show {ω | poissonGridEvent l Q a b i j (ν ω)} = {ω | ν ω R = 1}ᶜ by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, poissonGridEvent, if_pos hij, R]]
    exact hR.compl
  · rw [show {ω | poissonGridEvent l Q a b i j (ν ω)} =
        {ω | ν ω J = 1} ∩ {ω | ν ω R = 1} by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, poissonGridEvent, if_neg hij, J, R]]
    exact hJ.inter hR

local instance {M : Type*} : MeasurableSpace (Option M) := ⊤

local instance {M : Type*} : DiscreteMeasurableSpace (Option M) := ⟨fun _ ↦ trivial⟩

private theorem measurable_gridNext {Ω M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [Countable M] [DiscreteMeasurableSpace M]
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (K : Set M)
    (ν : Ω → Measure TimeMark) {s a b : Time} (hb : b ≤ s)
    (hm : ∀ A : Set TimeMark, MeasurableSet A → A ⊆ Iic s ×ˢ (univ : Set ℝ) →
      Measurable (fun ω ↦ ν ω A)) {x : Ω → Option M} (hx : Measurable x) :
    Measurable (fun ω ↦ gridNext l Q K a b (ν ω) (x ω)) := by
  have hfixed (i : Option M) : Measurable (fun ω ↦ gridNext l Q K a b (ν ω) i) := by
    cases i with
    | none => exact measurable_const
    | some i =>
      have hmj (j : M) : MeasurableSet {ω | gridNext l Q K a b (ν ω) (some i) = some j} := by
        simp only [gridNext_eq_some hQ]
        by_cases hj : j ∈ K
        · simpa [hj] using measurableSet_poissonGridEvent l Q ν hb hm i j
        · simp [hj]
      refine measurable_to_countable' fun j ↦ ?_
      cases j with
      | some j => exact hmj j
      | none =>
        change MeasurableSet {ω | gridNext l Q K a b (ν ω) (some i) = none}
        have he : {ω | gridNext l Q K a b (ν ω) (some i) = none} =
            (⋃ j : M, {ω | gridNext l Q K a b (ν ω) (some i) = some j})ᶜ := by
          ext ω
          cases h : gridNext l Q K a b (ν ω) (some i) <;> simp [h]
        rw [he]
        exact (MeasurableSet.iUnion hmj).compl
  exact (measurable_from_prod_countable_left (f := fun w : Ω × Option M ↦
    gridNext l Q K a b (ν w.1) w.2) hfixed).comp (measurable_id.prodMk hx)

private noncomputable def gridTrace {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (K : Set M) (ν : Measure TimeMark) (x : M) (τ : ℕ → Time) : ℕ → Option M
  | 0 => if x ∈ K then some x else none
  | n + 1 => gridNext l Q K (τ n) (τ (n + 1)) ν (gridTrace l Q K ν x τ n)

private theorem measurable_gridTrace {Ω M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [Countable M] [DiscreteMeasurableSpace M]
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (K : Set M)
    (ν : Ω → Measure TimeMark) {s : Time}
    (hm : ∀ A : Set TimeMark, MeasurableSet A → A ⊆ Iic s ×ˢ (univ : Set ℝ) →
      Measurable (fun ω ↦ ν ω A)) {x : Ω → M} (hx : Measurable x) (τ : ℕ → Time)
    (n : ℕ) (hτ : ∀ k ≤ n, τ k ≤ s) :
    Measurable (fun ω ↦ gridTrace l Q K (ν ω) (x ω) τ n) := by
  induction n with
  | zero =>
    exact ((measurable_of_countable (fun y : M ↦ if y ∈ K then some y else none)).comp hx)
  | succ n ih =>
    exact measurable_gridNext hQ K ν (hτ (n + 1) le_rfl) hm
      (ih (fun k hk ↦ hτ k (hk.trans (Nat.le_succ _))))

private def stateGridEvent {Ω M I : Type*} (X : Ω → Time → M) (ι : I ↪ M)
    (τ : ℕ → Time) (g : ℕ → I → Prop) (n : ℕ) (i : I) : Set Ω :=
  {ω | X ω (τ n) = ι i ∧ ∀ k ≤ n, ∃ j, X ω (τ k) = ι j ∧ g k j}

private theorem stateGridEvent_union {Ω M I : Type*} (X : Ω → Time → M) (ι : I ↪ M)
    (τ : ℕ → Time) (g : ℕ → I → Prop) (n : ℕ) (j : I) (hg : g (n + 1) j) :
    stateGridEvent X ι τ g (n + 1) j =
      ⋃ i, stateGridEvent X ι τ g n i ∩ {ω | X ω (τ (n + 1)) = ι j} := by
  ext ω
  constructor
  · rintro ⟨hω, h⟩
    obtain ⟨i, hi, _⟩ := h n (Nat.le_succ _)
    exact mem_iUnion.mpr ⟨i, ⟨⟨hi, fun k hk ↦ h k (hk.trans (Nat.le_succ _))⟩, hω⟩⟩
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨⟨hi, hold⟩, hω⟩ := hi
    refine ⟨hω, fun k hk ↦ ?_⟩
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact hold k (Nat.lt_succ_iff.mp hlt)
    · exact ⟨j, hω, hg⟩

private theorem measurableSet_stateGridEvent {Ω M I : Type*}
    [MeasurableSpace M] [Countable M] [Countable I]
    (X : Ω → Time → M) (ι : I ↪ M) (τ : ℕ → Time) (g : ℕ → I → Prop)
    (n : ℕ) (i : I) {s : Time} (hτ : ∀ k ≤ n, τ k ≤ s) :
    MeasurableSet[history X s] (stateGridEvent X ι τ g n i) := by
  let E (k : ℕ) (j : I) := {ω | X ω (τ k) = ι j}
  have hE (k : ℕ) (hk : k ≤ n) (j : I) :
      MeasurableSet[history X s] (E k j) :=
    MeasurableSpace.GenerateMeasurable.basic _ ⟨τ k, hτ k hk, ι j, rfl⟩
  have he : stateGridEvent X ι τ g n i =
      E n i ∩ ⋂ k : ℕ, ⋂ (_ : k ≤ n), ⋃ j : I, ⋃ (_ : g k j), E k j := by
    ext ω
    simp [stateGridEvent, E, and_comm]
  rw [he]
  exact (hE n le_rfl i).inter (MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun hk ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ hE k hk j)

private theorem stateGridEvent_probability_succ {Ω M I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {p : Time → M → M → ℝ} (hp : ∀ t i j, 0 ≤ p t i j)
    (hMarkov : ∀ s t j A, MeasurableSet[history X s] A →
      P (A ∩ {ω | X ω (s + t) = j}) = ∫⁻ ω in A, ENNReal.ofReal (p t (X ω s) j) ∂P)
    (hX : Measurable X) (ι : I ↪ M) (τ : ℕ → Time) (g : ℕ → I → Prop)
    (n : ℕ) (d : Time) (hn : τ n + d = τ (n + 1)) (hτ : Monotone τ) (j : I) :
    P.real (stateGridEvent X ι τ g (n + 1) j) = if g (n + 1) j then
      ∑ i, P.real (stateGridEvent X ι τ g n i) * p d (ι i) (ι j) else 0 := by
  by_cases hg : g (n + 1) j
  · rw [if_pos hg, stateGridEvent_union X ι τ g n j hg]
    let A (i : I) := stateGridEvent X ι τ g n i
    let B := {ω | X ω (τ (n + 1)) = ι j}
    have hA (i : I) : MeasurableSet[history X (τ n)] (A i) :=
      measurableSet_stateGridEvent X ι τ g n i (fun _ hk ↦ hτ hk)
    have hle : history X (τ n) ≤ (inferInstance : MeasurableSpace Ω) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨k, _, x, rfl⟩
      exact ((measurable_pi_apply k).comp hX) (measurableSet_singleton x)
    have hB : MeasurableSet B :=
      ((measurable_pi_apply (τ (n + 1))).comp hX) (measurableSet_singleton (ι j))
    have hd : Pairwise (fun i k ↦ Disjoint (A i ∩ B) (A k ∩ B)) := fun i k hik ↦
      Set.disjoint_left.mpr fun ω hi hk ↦ hik (ι.injective (hi.1.1.symm.trans hk.1.1))
    rw [measureReal_iUnion_fintype hd (fun i ↦ (hle _ (hA i)).inter hB)]
    apply Finset.sum_congr rfl
    intro i _
    have hm := markov_event_probability hp hMarkov hX (τ n) d (ι i) (ι j)
      (hA i) (fun ω hω ↦ hω.1)
    rw [hn] at hm
    exact hm
  · rw [if_neg hg]
    have he : stateGridEvent X ι τ g (n + 1) j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨hω, h⟩
      obtain ⟨k, hk, hgk⟩ := h (n + 1) le_rfl
      exact hg (ι.injective (hk.symm.trans hω) ▸ hgk)
    rw [he, measureReal_empty]

private def unitBox (i : ℕ × ℤ) : Set TimeMark :=
  Ico (i.1 : Time) ((i.1 : Time) + 1) ×ˢ Ico (i.2 : ℝ) ((i.2 : ℝ) + 1)

private theorem mem_unitBox_iff (i : ℕ × ℤ) (z : TimeMark) :
    z ∈ unitBox i ↔ (⌊z.1⌋₊, ⌊z.2⌋) = i := by
  rw [Prod.mk.injEq]
  exact and_congr (Nat.floor_eq_iff (show 0 ≤ z.1 by positivity)).symm Int.floor_eq_iff.symm

private theorem unitBox_pairwise : Pairwise (fun i j ↦ Disjoint (unitBox i) (unitBox j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  exact fun z hi hj ↦ hij (((mem_unitBox_iff i z).mp hi).symm.trans ((mem_unitBox_iff j z).mp hj))

private theorem iUnion_unitBox : (⋃ i, unitBox i) = univ := by
  apply eq_univ_of_forall
  intro z
  exact mem_iUnion.mpr ⟨_, (mem_unitBox_iff _ z).mpr rfl⟩

private theorem measurableSet_unitBox (i : ℕ × ℤ) : MeasurableSet (unitBox i) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem timeMarkIntensity_Ico_prod (a b : Time) (A : Set ℝ) :
    timeMarkIntensity (Ico a b ×ˢ A) = ENNReal.ofReal ((b : ℝ) - a) * volume A := by
  rw [timeMarkIntensity, Measure.prod_prod, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have him : ((↑) : Time → ℝ) '' Ico a b = Ico (a : ℝ) (b : ℝ) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      exact ⟨⟨x, a.coe_nonneg.trans hx.1⟩, hx, rfl⟩
  rw [him, Real.volume_Ico]

private theorem timeMarkIntensity_unitBox (i : ℕ × ℤ) : timeMarkIntensity (unitBox i) = 1 := by
  simp [unitBox, timeMarkIntensity_Ico_prod, Real.volume_Ico, NNReal.coe_add]

private noncomputable def unitBoxLaw (i : ℕ × ℤ) : Measure TimeMark :=
  timeMarkIntensity.restrict (unitBox i)

local instance unitBoxLaw_isProbabilityMeasure (i : ℕ × ℤ) : IsProbabilityMeasure (unitBoxLaw i) :=
  ⟨by simp [unitBoxLaw, timeMarkIntensity_unitBox]⟩

private abbrev CloudSample := (ℕ × ℤ) → ℕ × (ℕ → TimeMark)

private noncomputable def cloudLaw : Measure CloudSample :=
  Measure.infinitePi fun i : ℕ × ℤ ↦ finiteCloudLaw 1 (unitBoxLaw i)

private noncomputable def cloudMeasure (w : CloudSample) : Measure TimeMark :=
  Measure.sum fun i : ℕ × ℤ ↦ finiteCloud (w i)

private theorem measurable_cloudMeasure_apply {A : Set TimeMark} (hA : MeasurableSet A) :
    Measurable (fun w : CloudSample ↦ cloudMeasure w A) := by
  simp_rw [cloudMeasure, Measure.sum_apply _ hA]
  exact Measurable.tsum fun i ↦ (measurable_finiteCloud_apply hA).comp (measurable_pi_apply i)

private noncomputable def stabilized {M : Type*} (fallback : M) (x : ℕ → M) : M :=
  if h : ∃ i, ∀ᶠ n in atTop, x n = i then h.choose else fallback

private theorem stabilized_of_eventually_eq {M : Type*} {x : ℕ → M} {i : M}
    (fallback : M) (hi : ∀ᶠ n in atTop, x n = i) : stabilized fallback x = i := by
  have h : ∃ i, ∀ᶠ n in atTop, x n = i := ⟨i, hi⟩
  rcases (h.choose_spec.and hi).exists with ⟨n, hn, hn'⟩
  rw [stabilized, dif_pos h]
  exact hn.symm.trans hn'

private theorem measurable_stabilized {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [Countable M] [MeasurableSingletonClass M] {fallback : Ω → M} (hf : Measurable fallback)
    {x : ℕ → Ω → M} (hx : ∀ n, Measurable (x n)) :
    Measurable (fun ω ↦ stabilized (fallback ω) (fun n ↦ x n ω)) := by
  let E (i : M) : Set Ω := ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), (x n) ⁻¹' {i}
  have hE (i : M) : MeasurableSet (E i) := MeasurableSet.iUnion fun k ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ hx n (measurableSet_singleton i)
  have hm (ω : Ω) (i : M) : ω ∈ E i ↔ ∀ᶠ n in atTop, x n ω = i := by
    simp [E, eventually_atTop]
  refine measurable_to_countable' fun i ↦ ?_
  have he : (fun ω ↦ stabilized (fallback ω) (fun n ↦ x n ω)) ⁻¹' {i} =
      E i ∪ ((⋃ j, E j)ᶜ ∩ fallback ⁻¹' {i}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion, hm]
    by_cases h : ∃ j, ∀ᶠ n in atTop, x n ω = j
    · simp only [h, not_true_eq_false, false_and, or_false]
      constructor
      · intro he
        rw [stabilized, dif_pos h] at he
        simpa only [he] using h.choose_spec
      · exact stabilized_of_eventually_eq (fallback ω)
    · rw [stabilized, dif_neg h]
      have hn : ¬ ∀ᶠ n in atTop, x n ω = i := fun hi ↦ h ⟨i, hi⟩
      simp only [h, hn, not_false_eq_true, true_and, false_or]
  rw [he]
  exact (hE i).union ((MeasurableSet.iUnion hE).compl.inter (hf (measurableSet_singleton i)))

private theorem eventually_grid_survival {M : Type*} {K : Set M} {x xLeft : Time → M}
    (hx : HasJumpPath x xLeft) (t : Time)
    (N : ℕ → ℕ) (τ : ℕ → ℕ → Time)
    (hends : ∀ m, τ m (N m) = t) (hle : ∀ m k, k ≤ N m → τ m k ≤ t)
    (hcovers : ∀ s r : Time, s < r → r ≤ t →
      ∀ᶠ m in atTop, ∃ k ≤ N m, τ m k ∈ Ico s r) :
    ∀ᶠ m in atTop, (∀ k ≤ N m, x (τ m k) ∈ K) ↔ survivesThrough K x t := by
  rw [survivesThrough_iff hx t]
  by_cases h : ∀ s ≤ t, x s ∈ K
  · exact Eventually.of_forall fun m ↦ iff_of_true (fun k hk ↦ h _ (hle m k hk)) h
  · push Not at h
    obtain ⟨s, hst, hs⟩ := h
    have hn' : ¬ ∀ s ≤ t, x s ∈ K := fun h ↦ hs (h s hst)
    rcases hst.lt_or_eq with hst | rfl
    · obtain ⟨ε, hε, hlocal⟩ := hx.1 s
      have hr : s < min t (s + ε) := lt_min hst (lt_add_of_pos_right _ hε)
      filter_upwards [hcovers _ _ hr (min_le_left _ _)] with m hm
      obtain ⟨k, hk, hmem⟩ := hm
      exact iff_of_false (fun hm ↦ hs (hlocal _ ⟨hmem.1, hmem.2.trans_le (min_le_right _ _)⟩ ▸
        hm k hk)) hn'
    · exact Eventually.of_forall fun m ↦ iff_of_false
        (fun hm ↦ hs ((hends m) ▸ hm (N m) le_rfl)) hn'

local instance finiteCloudLaw_isProbabilityMeasure {A : Type*} [MeasurableSpace A]
    (r : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (finiteCloudLaw r μ) := by
  unfold finiteCloudLaw
  infer_instance

local instance cloudLaw_isProbabilityMeasure : IsProbabilityMeasure cloudLaw := by
  unfold cloudLaw
  infer_instance

private theorem measurePreserving_cloudPoint (i : ℕ × ℤ) (n : ℕ) :
    MeasurePreserving (fun w : CloudSample ↦ (w i).2 n) cloudLaw (unitBoxLaw i) := by
  have hbox := measurePreserving_eval_infinitePi
    (fun j : ℕ × ℤ ↦ finiteCloudLaw 1 (unitBoxLaw j)) i
  have hloc : MeasurePreserving Prod.snd (finiteCloudLaw 1 (unitBoxLaw i))
      (Measure.infinitePi fun _ : ℕ ↦ unitBoxLaw i) := measurePreserving_snd
  have hpoint := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unitBoxLaw i) n
  exact hpoint.comp (hloc.comp hbox)

private theorem ae_cloudPoint_mem_unitBox :
    ∀ᵐ w ∂cloudLaw, ∀ i n, (w i).2 n ∈ unitBox i := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro n
  exact (measurePreserving_cloudPoint i n).quasiMeasurePreserving.ae
    (ae_restrict_mem (measurableSet_unitBox i))

private theorem integral_disjoint_phase {A I : Type*} [MeasurableSpace A] [Fintype I]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (B : I → Set A) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (c : I → ℂ) :
    (∫ x, Complex.exp (∑ i, (B i).indicator (fun _ ↦ c i) x) ∂μ) =
      1 + ∑ i, (μ.real (B i) : ℂ) * (Complex.exp (c i) - 1) := by
  let g (i : I) := (B i).indicator (fun _ ↦ Complex.exp (c i) - 1)
  have hpoint (x : A) : Complex.exp (∑ i, (B i).indicator (fun _ ↦ c i) x) =
      1 + ∑ i, g i x := by
    by_cases h : ∃ i, x ∈ B i
    · obtain ⟨i, hi⟩ := h
      have hnot (j : I) (hne : j ≠ i) : x ∉ B j :=
        fun hj ↦ Set.disjoint_left.mp (hdisj hne) hj hi
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp [g, hi]
      · exact fun j _ hji ↦ indicator_of_notMem (hnot j hji) _
      · simp
      · exact fun j _ hji ↦ indicator_of_notMem (hnot j hji) _
      · simp
    · have hnot (j : I) : x ∉ B j := fun hj ↦ h ⟨j, hj⟩
      simp [g, hnot]
  have hg (i : I) : Integrable (g i) μ := (integrable_const _).indicator (hB i)
  have hsum : Integrable (fun x ↦ ∑ i, g i x) μ :=
    integrable_finsetSum _ (fun i _ ↦ hg i)
  simp_rw [hpoint]
  rw [integral_add (integrable_const _) hsum, integral_const, integral_finsetSum _ (fun i _ ↦ hg i)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x, (B i).indicator (fun _ ↦ Complex.exp (c i) - 1) x ∂μ) = _
  rw [integral_indicator (hB i), setIntegral_const, Complex.real_smul, measureReal_def]

private theorem finiteCloud_disjoint_transform {A I : Type*} [MeasurableSpace A] [Fintype I]
    (r : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ]
    (B : I → Set A) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (c : I → ℂ)
    (hc : ∀ i, (c i).re ≤ 0) :
    (∫ w, Complex.exp (∑ i, (finiteCloud w (B i)).toReal * c i) ∂(finiteCloudLaw r μ)) =
      Complex.exp ((r : ℂ) * ∑ i, (μ.real (B i) : ℂ) * (Complex.exp (c i) - 1)) := by
  let f (x : A) := Complex.exp (∑ i, (B i).indicator (fun _ ↦ c i) x)
  have hf : Measurable f := Complex.measurable_exp.comp (Finset.measurable_fun_sum _
    fun i _ ↦ measurable_const.indicator (hB i))
  have hnorm (x : A) : ‖f x‖ ≤ 1 := by
    change ‖Complex.exp _‖ ≤ 1
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_sum]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : x ∈ B i
    · simpa [hi] using hc i
    · simp [hi]
  have hpoint (w : ℕ × (ℕ → A)) : Complex.exp (∑ i, (finiteCloud w (B i)).toReal * c i) =
      ∏ j ∈ Finset.range w.1, f (w.2 j) := by
    simp only [f, ← Complex.exp_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [finiteCloud_apply w (hB i), ENNReal.toReal_sum (fun j _ ↦ by
      by_cases hj : w.2 j ∈ B i <;> simp [hj]), Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : w.2 j ∈ B i <;> simp [hj]
  simp_rw [hpoint]
  rw [finiteCloud_generatingFunctional r μ hf hnorm, integral_disjoint_phase μ B hB hdisj c]
  congr 2
  ring

private theorem partialCloud_disjoint_transform {I : Type*} [Fintype I]
    (s : Finset (ℕ × ℤ)) (B : I → Set TimeMark) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (c : I → ℂ)
    (hc : ∀ i, (c i).re ≤ 0) :
    (∫ w, Complex.exp (∑ j ∈ s, ∑ i,
        (finiteCloud (w j) (B i)).toReal * c i) ∂cloudLaw) =
      Complex.exp (∑ j ∈ s, ∑ i,
        ((unitBoxLaw j).real (B i) : ℂ) * (Complex.exp (c i) - 1)) := by
  let f (j : ℕ × ℤ) (w : ℕ × (ℕ → TimeMark)) := Complex.exp
    (∑ i, (finiteCloud w (B i)).toReal * c i)
  have hf (j : ℕ × ℤ) : Measurable (f j) := by
    exact Complex.measurable_exp.comp (Finset.measurable_fun_sum _ fun i _ ↦
      (Complex.measurable_ofReal.comp
        ((measurable_finiteCloud_apply (hB i)).ennreal_toReal)).mul_const _)
  calc
    _ = (∫ w, ∏ j ∈ s, f j (w j) ∂cloudLaw) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun w ↦ Complex.exp_sum _ _
    _ = ∏ j ∈ s, ∫ w, f j w ∂(finiteCloudLaw 1 (unitBoxLaw j)) :=
      independent_integral_product _ f hf s
    _ = _ := by
      rw [Complex.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      simpa [f] using finiteCloud_disjoint_transform 1 (unitBoxLaw j) B hB hdisj c hc

private theorem tsum_unitBoxLaw_apply {B : Set TimeMark} (hB : MeasurableSet B) :
    (∑' j, unitBoxLaw j B) = timeMarkIntensity B := by
  have hdisj : Pairwise (fun i j ↦ Disjoint (B ∩ unitBox i) (B ∩ unitBox j)) :=
    fun _ _ hij ↦ (unitBox_pairwise hij).mono inter_subset_right inter_subset_right
  simp only [unitBoxLaw, Measure.restrict_apply hB]
  rw [← measure_iUnion hdisj (fun i ↦ hB.inter (measurableSet_unitBox i)),
    ← inter_iUnion, iUnion_unitBox, inter_univ]

private theorem finiteCloud_apply_eq_card {A : Type*} [MeasurableSpace A]
    (w : ℕ × (ℕ → A)) {B : Set A} (hB : MeasurableSet B) :
    finiteCloud w B = ((Finset.range w.1).filter (fun n ↦ w.2 n ∈ B)).card := by
  rw [finiteCloud_apply w hB]
  calc
    _ = ∑ n ∈ (Finset.range w.1).filter (fun n ↦ w.2 n ∈ B), (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      rfl
    _ = _ := by simp

private theorem cloudMeasure_apply_partial_sup (w : CloudSample) {B : Set TimeMark}
    (hB : MeasurableSet B) : cloudMeasure w B =
      ⨆ s : Finset (ℕ × ℤ), ∑ j ∈ s, finiteCloud (w j) B := by
  rw [cloudMeasure, Measure.sum_apply _ hB, ENNReal.tsum_eq_iSup_sum]

private noncomputable def partialCount (s : Finset (ℕ × ℤ)) (w : CloudSample)
    (B : Set TimeMark) : ℝ≥0∞ :=
  ∑ j ∈ s, finiteCloud (w j) B

private noncomputable def partialIntensity (s : Finset (ℕ × ℤ)) (B : Set TimeMark) : ℝ≥0∞ :=
  ∑ j ∈ s, unitBoxLaw j B

private theorem measurable_partialCount (s : Finset (ℕ × ℤ)) {B : Set TimeMark}
    (hB : MeasurableSet B) : Measurable (fun w ↦ partialCount s w B) :=
  Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_finiteCloud_apply hB).comp (measurable_pi_apply j)

private theorem partialCount_ne_top (s : Finset (ℕ × ℤ)) (w : CloudSample)
    {B : Set TimeMark} (hB : MeasurableSet B) : partialCount s w B ≠ ∞ := by
  apply ENNReal.sum_ne_top.mpr
  intro j _
  simp [finiteCloud_apply_eq_card _ hB]

private theorem partialIntensity_ne_top (s : Finset (ℕ × ℤ)) (B : Set TimeMark) :
    partialIntensity s B ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top (unitBoxLaw j) B

private theorem partialCount_charFun (s : Finset (ℕ × ℤ)) {I : Type*} [Fintype I]
    (B : I → Set TimeMark) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (t : EuclideanSpace ℝ I) :
    charFun (cloudLaw.map (fun w ↦ WithLp.toLp 2 (fun i ↦ (partialCount s w (B i)).toReal))) t =
      Complex.exp (∑ i, (partialIntensity s (B i)).toReal *
        (Complex.exp ((t i : ℂ) * Complex.I) - 1)) := by
  let c (i : I) : ℂ := (t i : ℂ) * Complex.I
  have hmc : Measurable (fun w ↦ WithLp.toLp 2 (fun i ↦ (partialCount s w (B i)).toReal)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_partialCount s (hB i)).ennreal_toReal)
  rw [charFun_apply, integral_map hmc.aemeasurable (by fun_prop)]
  convert partialCloud_disjoint_transform s B hB hdisj c (fun i ↦ by simp [c]) using 2
  · ext w
    congr 1
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply]
    rw [partialCount, ENNReal.toReal_sum (fun j _ ↦ by simp [finiteCloud_apply_eq_card _ (hB i)])]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, c]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [partialIntensity, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top (unitBoxLaw j) _),
      Complex.ofReal_sum, Finset.sum_mul]
    rfl

private theorem partialCount_realLaw (s : Finset (ℕ × ℤ)) {B : Set TimeMark}
    (hB : MeasurableSet B) :
    cloudLaw.map (fun w ↦ (partialCount s w B).toReal) =
      (poissonMeasure (partialIntensity s B).toNNReal).map ((↑) : ℕ → ℝ) := by
  let f (w : CloudSample) := (partialCount s w B).toReal
  have hf : Measurable f := (measurable_partialCount s hB).ennreal_toReal
  change cloudLaw.map f = _
  let : IsProbabilityMeasure (cloudLaw.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_cast_poissonMeasure]
  have heq := partialCount_charFun s (fun _ : Unit ↦ B) (fun _ ↦ hB)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (WithLp.toLp 2 (fun _ : Unit ↦ t))
  have hmc : Measurable (fun w ↦ WithLp.toLp 2 (fun _ : Unit ↦ f w)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ hf)
  rw [charFun_apply, integral_map hmc.aemeasurable (by fun_prop)] at heq
  rw [charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
  simpa [PiLp.inner_apply, f, Real.inner_apply, ENNReal.toReal] using heq

private theorem partialCount_law (s : Finset (ℕ × ℤ)) {B : Set TimeMark}
    (hB : MeasurableSet B) :
    cloudLaw.map (fun w ↦ partialCount s w B) =
      (poissonMeasure (partialIntensity s B).toNNReal).map ((↑) : ℕ → ℝ≥0∞) := by
  have hf := (measurable_partialCount s hB).ennreal_toReal
  have h := congrArg (Measure.map ENNReal.ofReal) (partialCount_realLaw s hB)
  rw [Measure.map_map ENNReal.measurable_ofReal hf,
    Measure.map_map ENNReal.measurable_ofReal Measurable.of_discrete] at h
  simpa [Function.comp_def, ENNReal.ofReal_toReal (partialCount_ne_top s _ hB)] using h

private theorem partialCount_indep (s : Finset (ℕ × ℤ)) {I : Type*} [Fintype I]
    (B : I → Set TimeMark) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    iIndepFun (fun i w ↦ partialCount s w (B i)) cloudLaw := by
  have hreal : iIndepFun (fun i w ↦ (partialCount s w (B i)).toReal) cloudLaw := by
    rw [iIndepFun_iff_charFun_pi (fun i ↦ (measurable_partialCount s (hB i)).ennreal_toReal.aemeasurable)]
    intro t
    rw [partialCount_charFun s B hB hdisj, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [partialCount_realLaw s (hB i), charFun_map_cast_poissonMeasure]
    rfl
  simpa [Function.comp_def, ENNReal.ofReal_toReal (partialCount_ne_top s _ (hB _))] using
    hreal.comp (fun _ ↦ ENNReal.ofReal) (fun _ ↦ ENNReal.measurable_ofReal)

private noncomputable def poissonCountLaw (r : ℝ≥0∞) : Measure ℝ≥0∞ :=
  if r = ∞ then Measure.dirac ∞ else (poissonMeasure r.toNNReal).map ((↑) : ℕ → ℝ≥0∞)

local instance poissonCountLaw_isProbabilityMeasure (r : ℝ≥0∞) :
    IsProbabilityMeasure (poissonCountLaw r) := by
  unfold poissonCountLaw
  split <;> infer_instance

private theorem poissonCountLaw_Iic {r x : ℝ≥0∞} (hr : r ≠ ∞) (hx : x ≠ ∞) :
    poissonCountLaw r (Iic x) =
      ∑ k ∈ Finset.range (⌊x.toReal⌋₊ + 1),
        ENNReal.ofReal (Real.exp (-r.toReal) * r.toReal ^ k / k.factorial) := by
  have he : ((↑) : ℕ → ℝ≥0∞) ⁻¹' Iic x = (Finset.range (⌊x.toReal⌋₊ + 1) : Set ℕ) := by
    ext n
    simp only [mem_preimage, mem_Iic, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    rw [Nat.le_floor_iff ENNReal.toReal_nonneg, ← ENNReal.toReal_natCast n,
      ENNReal.toReal_le_toReal (by simp) hx]
  rw [poissonCountLaw, if_neg hr, Measure.map_apply Measurable.of_discrete measurableSet_Iic,
    he, ← sum_measure_singleton]
  simp only [poissonMeasure_singleton, ENNReal.toReal]

private theorem tendsto_poissonCountLaw_Iic {J : Type*} {L : Filter J}
    {r : J → ℝ≥0∞} {R : ℝ≥0∞} (hr : ∀ j, r j ≠ ∞) (h : Tendsto r L (𝓝 R))
    (x : ℝ≥0∞) :
    Tendsto (fun j ↦ poissonCountLaw (r j) (Iic x)) L (𝓝 (poissonCountLaw R (Iic x))) := by
  by_cases hx : x = ∞
  · subst x
    simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := L))
  simp_rw [poissonCountLaw_Iic (hr _) hx]
  by_cases hR : R = ∞
  · subst R
    have ht : Tendsto (fun j ↦ (r j).toReal) L atTop := by
      refine tendsto_atTop.mpr fun a ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge a
      filter_upwards [ENNReal.tendsto_nhds_top_iff_nat.mp h n] with j hj
      exact hn.trans (by simpa using (ENNReal.toReal_le_toReal (by simp) (hr j)).mpr hj.le)
    have he : poissonCountLaw ∞ (Iic x) = 0 := by
      simp [poissonCountLaw, Measure.dirac_apply' _ measurableSet_Iic, hx]
    rw [he, ← Finset.sum_const_zero (s := Finset.range (⌊x.toReal⌋₊ + 1))]
    apply tendsto_finsetSum
    intro k _
    have hk := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hk' : Tendsto (fun j ↦ Real.exp (-(r j).toReal) * (r j).toReal ^ k /
        (k.factorial : ℝ)) L (𝓝 0) := by
      rw [← zero_div (k.factorial : ℝ)]
      refine ((hk.comp ht).div_const (k.factorial : ℝ)).congr' (Eventually.of_forall fun j ↦ ?_)
      exact congrArg (fun y : ℝ ↦ y / (k.factorial : ℝ))
        (mul_comm ((r j).toReal ^ k) (Real.exp (-(r j).toReal)))
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hk'
  · rw [poissonCountLaw_Iic hR hx]
    have ht := (ENNReal.tendsto_toReal hR).comp h
    apply tendsto_finsetSum
    intro k _
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((((Real.continuous_exp.tendsto _).comp ht.neg).mul (ht.pow k)).div_const (k.factorial : ℝ))

private theorem tendsto_partialIntensity {B : Set TimeMark} (hB : MeasurableSet B) :
    Tendsto (fun s ↦ partialIntensity s B) atTop (𝓝 (timeMarkIntensity B)) := by
  rw [← tsum_unitBoxLaw_apply hB]
  exact ENNReal.summable.hasSum

private theorem partialCount_monotone (w : CloudSample) (B : Set TimeMark) :
    Monotone (fun s ↦ partialCount s w B) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset h

private theorem tendsto_partialCount_rectangle {I : Type*} [Fintype I]
    (B : I → Set TimeMark) (hB : ∀ i, MeasurableSet (B i)) (a : I → ℝ≥0∞) :
    Tendsto (fun s ↦ cloudLaw {w | ∀ i, partialCount s w (B i) ≤ a i}) atTop
      (𝓝 (cloudLaw {w | ∀ i, cloudMeasure w (B i) ≤ a i})) := by
  let E (s : Finset (ℕ × ℤ)) := {w | ∀ i, partialCount s w (B i) ≤ a i}
  have hE (s : Finset (ℕ × ℤ)) : MeasurableSet (E s) := by
    have he : E s = ⋂ i, {w | partialCount s w (B i) ≤ a i} := by ext; simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ (measurable_partialCount s (hB i)) measurableSet_Iic
  have hm : Antitone E := fun s t h w hw i ↦ (partialCount_monotone w (B i) h).trans (hw i)
  have he : (⋂ n, E n) = {w | ∀ i, cloudMeasure w (B i) ≤ a i} := by
    ext w
    simp only [mem_iInter, E, mem_ofPred_eq, cloudMeasure_apply_partial_sup _ (hB _), iSup_le_iff]
    exact forall_comm
  rw [← he]
  exact tendsto_measure_iInter_atTop (fun s ↦ (hE s).nullMeasurableSet) hm
    ⟨∅, measure_ne_top cloudLaw _⟩

private theorem cloudCount_rectangle {I : Type*} [Fintype I]
    (B : I → Set TimeMark) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (a : I → ℝ≥0∞) :
    cloudLaw {w | ∀ i, cloudMeasure w (B i) ≤ a i} =
      ∏ i, poissonCountLaw (timeMarkIntensity (B i)) (Iic (a i)) := by
  refine tendsto_nhds_unique (tendsto_partialCount_rectangle B hB a) ?_
  have hp (s : Finset (ℕ × ℤ)) :
      cloudLaw {w | ∀ i, partialCount s w (B i) ≤ a i} =
        ∏ i, poissonCountLaw (partialIntensity s (B i)) (Iic (a i)) := by
    have he : {w | ∀ i, partialCount s w (B i) ≤ a i} =
        ⋂ i ∈ (Finset.univ : Finset I), (fun w ↦ partialCount s w (B i)) ⁻¹' Iic (a i) := by
      ext
      simp
    rw [he, (partialCount_indep s B hB hdisj).measure_inter_preimage_eq_mul
      Finset.univ (fun i _ ↦ measurableSet_Iic)]
    apply Finset.prod_congr rfl
    intro i _
    rw [poissonCountLaw, if_neg (partialIntensity_ne_top s _), ← partialCount_law s (hB i),
      Measure.map_apply (measurable_partialCount s (hB i)) measurableSet_Iic]
  simp_rw [hp]
  exact ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
    (fun i _ ↦ tendsto_poissonCountLaw_Iic (fun s ↦ partialIntensity_ne_top s _)
      (tendsto_partialIntensity (hB i)) (a i)) (fun _ _ ↦ measure_ne_top _ _)

private theorem cloudCount_law {B : Set TimeMark} (hB : MeasurableSet B) :
    cloudLaw.map (fun w ↦ cloudMeasure w B) = poissonCountLaw (timeMarkIntensity B) := by
  let := Measure.isProbabilityMeasure_map (μ := cloudLaw)
    (measurable_cloudMeasure_apply hB).aemeasurable
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply (measurable_cloudMeasure_apply hB) measurableSet_Iic]
  have he : (fun w ↦ cloudMeasure w B) ⁻¹' Iic a =
      {w | ∀ i : Unit, cloudMeasure w B ≤ (fun _ : Unit ↦ a) i} := by
    ext w
    exact ⟨fun hw _ ↦ hw, fun hw ↦ hw ()⟩
  rw [he]
  simpa only [Finset.univ_unique, Finset.prod_singleton] using
    cloudCount_rectangle (fun _ : Unit ↦ B) (fun _ ↦ hB)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (fun _ ↦ a)

private theorem cloudCount_indep {I : Type*} [Fintype I]
    (B : I → Set TimeMark) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    iIndepFun (fun i w ↦ cloudMeasure w (B i)) cloudLaw := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_cloudMeasure_apply (hB i)).aemeasurable)]
  simp_rw [cloudCount_law (hB _)]
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ ↦ range Iic)
    (fun _ ↦ (borel_eq_generateFrom_Iic ℝ≥0∞).symm) (fun _ ↦ isPiSystem_Iic) ?_ ?_
  · intro i
    exact ⟨fun _ ↦ Iic ∞, fun _ ↦ ⟨∞, rfl⟩, fun _ ↦ measure_lt_top _ _, by
      simp [iUnion_const]⟩
  · intro sets hsets
    choose a ha using hsets
    have he : sets = fun i ↦ Iic (a i) := funext fun i ↦ (ha i).symm
    subst sets
    rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_cloudMeasure_apply (hB i))
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
    convert cloudCount_rectangle B hB hdisj a using 2
    ext w
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_Iic, mem_ofPred_eq]

private theorem cloudMeasure_isPoisson : IsPoissonRandomMeasure cloudLaw cloudMeasure := by
  refine ⟨fun _ hB ↦ measurable_cloudMeasure_apply hB, ?_, ?_, ?_⟩
  · intro B hB hfin
    exact ⟨(measurable_cloudMeasure_apply hB).aemeasurable, by
      simpa only [poissonCountLaw, if_neg hfin] using cloudCount_law hB⟩
  · intro B hB hinf
    have hmeas : Measurable (fun w ↦ cloudMeasure w B) := measurable_cloudMeasure_apply hB
    change ∀ᵐ w ∂cloudLaw, w ∈ (fun x ↦ cloudMeasure x B) ⁻¹' ({∞} : Set ℝ≥0∞)
    rw [ae_mem_iff_measure_eq (μ := cloudLaw) (hmeas (measurableSet_singleton ∞)).nullMeasurableSet,
      measure_univ]
    rw [← Measure.map_apply hmeas (measurableSet_singleton ∞), cloudCount_law hB,
      hinf, poissonCountLaw, if_pos rfl]
    simp
  · exact fun _ B hB hdisj ↦ cloudCount_indep B hB hdisj

private noncomputable def countCell {I : Type*} (S : Set TimeMark)
    (B : I → Set TimeMark) (p : I → Bool) : Set TimeMark :=
  {z ∈ S | ∀ i, p i = decide (z ∈ B i)}

private theorem measurableSet_countCell {I : Type*} [Fintype I]
    {S : Set TimeMark} (hS : MeasurableSet S)
    {B : I → Set TimeMark} (hB : ∀ i, MeasurableSet (B i)) (p : I → Bool) :
    MeasurableSet (countCell S B p) := by
  have he : countCell S B p = S ∩ ⋂ i, if p i then B i else (B i)ᶜ := by
    ext z
    simp only [countCell, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    apply and_congr_right'
    apply forall_congr'
    intro i
    cases p i <;> simp
  rw [he]
  exact hS.inter (MeasurableSet.iInter fun i ↦ by split_ifs <;> first | exact hB i | exact (hB i).compl)

private theorem pairwise_countCell {I : Type*} (S : Set TimeMark) (B : I → Set TimeMark) :
    Pairwise (fun p q ↦ Disjoint (countCell S B p) (countCell S B q)) := by
  intro p q hpq
  refine Set.disjoint_left.mpr fun z hp hq ↦ hpq ?_
  funext i
  exact (hp.2 i).trans (hq.2 i).symm

private theorem measure_countCell_sum {I : Type*} [Fintype I] {S : Set TimeMark}
    (hS : MeasurableSet S) {B : I → Set TimeMark} (hB : ∀ i, MeasurableSet (B i))
    (hBS : ∀ i, B i ⊆ S) (μ : Measure TimeMark) (i : I) :
    μ (B i) = ∑ p ∈ Finset.univ.filter (fun p : I → Bool ↦ p i = true), μ (countCell S B p) := by
  have he : B i = ⋃ p ∈ Finset.univ.filter (fun p : I → Bool ↦ p i = true), countCell S B p := by
    ext z
    simp only [mem_iUnion, countCell, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      exact ⟨fun j ↦ decide (z ∈ B j), by simp [hz], hBS i hz, fun _ ↦ rfl⟩
    · rintro ⟨p, hp, _, hz⟩
      exact of_decide_eq_true ((hz i).symm.trans hp)
  conv_lhs => rw [he]
  exact measure_biUnion_finset
    (fun _ _ _ _ hpq ↦ pairwise_countCell S B hpq)
    (fun p _ ↦ measurableSet_countCell hS hB p)

private theorem cloudCount_indep_families {I J : Type*} [Fintype I] [Fintype J]
    {S T : Set TimeMark} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T)
    (B : I → Set TimeMark) (C : J → Set TimeMark)
    (hB : ∀ i, MeasurableSet (B i)) (hC : ∀ j, MeasurableSet (C j))
    (hBS : ∀ i, B i ⊆ S) (hCT : ∀ j, C j ⊆ T) :
    IndepFun (fun w i ↦ cloudMeasure w (B i)) (fun w j ↦ cloudMeasure w (C j)) cloudLaw := by
  let U := I → Bool
  let V := J → Bool
  let D : U ⊕ V → Set TimeMark := Sum.elim (countCell S B) (countCell T C)
  have hD : ∀ k, MeasurableSet (D k) := by
    intro k
    cases k with
    | inl p => exact measurableSet_countCell hS hB p
    | inr p => exact measurableSet_countCell hT hC p
  have hd : Pairwise (fun k l ↦ Disjoint (D k) (D l)) := by
    intro k l hkl
    cases k with
    | inl p =>
      cases l with
      | inl q => exact pairwise_countCell S B (fun h ↦ hkl (congrArg Sum.inl h))
      | inr q => exact hST.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    | inr p =>
      cases l with
      | inl q => exact hST.symm.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
      | inr q => exact pairwise_countCell T C (fun h ↦ hkl (congrArg Sum.inr h))
  let A := (Finset.univ : Finset U).map (Function.Embedding.inl : U ↪ U ⊕ V)
  let E := (Finset.univ : Finset V).map (Function.Embedding.inr : V ↪ U ⊕ V)
  have hAE : Disjoint A E := by
    simp [A, E, Finset.disjoint_left]
  let a (p : U) : A := ⟨Sum.inl p, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  let e (p : V) : E := ⟨Sum.inr p, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  let f (x : A → ℝ≥0∞) (i : I) :=
    ∑ p ∈ Finset.univ.filter (fun p : U ↦ p i = true), x (a p)
  let g (x : E → ℝ≥0∞) (j : J) :=
    ∑ p ∈ Finset.univ.filter (fun p : V ↦ p j = true), x (e p)
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum _ fun p _ ↦ measurable_pi_apply _
  have hMeasG : Measurable g := measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum _ fun p _ ↦ measurable_pi_apply _
  have h := (cloudCount_indep D hD hd).indepFun_finset A E hAE
    (fun k ↦ measurable_cloudMeasure_apply (hD k))
  refine (h.comp hf hMeasG).congr (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun w ↦ ?_)
  · funext i
    exact (measure_countCell_sum hS hB hBS (cloudMeasure w) i).symm
  · funext j
    exact (measure_countCell_sum hT hC hCT (cloudMeasure w) j).symm

private abbrev CloudCountIndex (S : Set TimeMark) :=
  {B : Set TimeMark // MeasurableSet B ∧ B ⊆ S}

private noncomputable def cloudCounts (S : Set TimeMark) (w : CloudSample) (B : CloudCountIndex S) :
    ℝ≥0∞ := cloudMeasure w B.1

private theorem measurable_cloudCounts (S : Set TimeMark) : Measurable (cloudCounts S) :=
  measurable_pi_iff.mpr fun B ↦ measurable_cloudMeasure_apply B.2.1

private theorem cloudCounts_indep {S T : Set TimeMark} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : Disjoint S T) :
    IndepFun (cloudCounts S) (cloudCounts T) cloudLaw := by
  apply IndepFun.process_indepFun_process
    (fun B : CloudCountIndex S ↦ measurable_cloudMeasure_apply B.2.1)
    (fun C : CloudCountIndex T ↦ measurable_cloudMeasure_apply C.2.1)
  intro I J
  exact cloudCount_indep_families hS hT hST (fun B : I ↦ B.1.1) (fun C : J ↦ C.1.1)
    (fun B ↦ B.1.2.1) (fun C ↦ C.1.2.1) (fun B ↦ B.1.2.2) (fun C ↦ C.1.2.2)

private theorem indepFun_prod_with_first
    {U V A B : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure U} {ρ : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {f : V → A} {g : V → B} (hf : Measurable f) (hG : Measurable g)
    (h : IndepFun f g ρ) :
    IndepFun (fun w : U × V ↦ (w.1, f w.2)) (fun w : U × V ↦ g w.2) (μ.prod ρ) := by
  have hF : Measurable (fun w : U × V ↦ (w.1, f w.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  have hG' : Measurable (fun w : U × V ↦ g w.2) := hG.comp measurable_snd
  apply (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG'.aemeasurable).2
  have hmF : (μ.prod ρ).map (fun w : U × V ↦ (w.1, f w.2)) = μ.prod (ρ.map f) := by
    change (μ.prod ρ).map (Prod.map id f) = _
    simpa only [Measure.map_id] using (Measure.map_prod_map μ ρ measurable_id hf).symm
  have hmG : (μ.prod ρ).map (fun w : U × V ↦ g w.2) = ρ.map g := by
    rw [← Function.comp_def, ← Measure.map_map hG measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [hmF, hmG]
  let d : U × V → U × (A × B) := Prod.map id (fun x ↦ (f x, g x))
  let e : (U × A) × B ≃ᵐ U × (A × B) := MeasurableEquiv.prodAssoc
  have hd : Measurable d := measurable_id.prodMap (hf.prodMk hG)
  change (μ.prod ρ).map (e.symm ∘ d) = _
  rw [← Measure.map_map e.symm.measurable hd]
  have hmap : (μ.prod ρ).map d = μ.prod ((ρ.map f).prod (ρ.map g)) := by
    unfold d
    rw [← Measure.map_prod_map μ ρ measurable_id (hf.prodMk hG), Measure.map_id,
      h.map_prod_eq_prod_map_map hf.aemeasurable hG.aemeasurable]
  rw [hmap]
  let : IsProbabilityMeasure (ρ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  let : IsProbabilityMeasure (ρ.map g) := Measure.isProbabilityMeasure_map hG.aemeasurable
  exact (MeasurePreserving.symm e (measurePreserving_prodAssoc μ (ρ.map f) (ρ.map g))).map_eq

private noncomputable def cloudPast {U : Type*} (s : Time) (w : U × CloudSample) :
    U × (CloudCountIndex (Iic s ×ˢ (univ : Set ℝ)) → ℝ≥0∞) :=
  (w.1, cloudCounts _ w.2)

private noncomputable def cloudFiltration (U : Type*) [MeasurableSpace U] :
    Filtration Time (inferInstance : MeasurableSpace (U × CloudSample)) where
  seq s := MeasurableSpace.comap (cloudPast (U := U) s) inferInstance
  mono' := by
    intro s t hst
    let j (B : CloudCountIndex (Iic s ×ˢ (univ : Set ℝ))) :
        CloudCountIndex (Iic t ×ˢ (univ : Set ℝ)) :=
      ⟨B.1, B.2.1, B.2.2.trans (Set.prod_mono (Iic_subset_Iic.mpr hst) Subset.rfl)⟩
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun w ↦ (w.1, fun B ↦ w.2 (j B)))
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun B ↦
        (measurable_pi_apply (j B)).comp measurable_snd)) rfl
  le' s := (measurable_fst.prodMk ((measurable_cloudCounts _).comp measurable_snd)).comap_le

private theorem cloudFiltration_measurable_first {U : Type*} [MeasurableSpace U] (s : Time) :
    Measurable[cloudFiltration U s] (Prod.fst : U × CloudSample → U) := by
  change Measurable[cloudFiltration U s] (Prod.fst ∘ cloudPast (U := U) s)
  exact measurable_fst.comp (comap_measurable (cloudPast s))

private theorem cloudFiltration_measurable_count {U : Type*} [MeasurableSpace U]
    (s : Time) {A : Set TimeMark} (hA : MeasurableSet A) (hAs : A ⊆ Iic s ×ˢ univ) :
    Measurable[cloudFiltration U s] (fun w : U × CloudSample ↦ cloudMeasure w.2 A) :=
  (measurable_pi_apply (⟨A, hA, hAs⟩ : CloudCountIndex _)).comp
    (measurable_snd.comp (comap_measurable (cloudPast s)))

private theorem cloudFiltration_isDriver {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] :
    IsPoissonDriver (μ.prod cloudLaw) (fun w : U × CloudSample ↦ cloudMeasure w.2)
      (cloudFiltration U) := by
  refine ⟨fun s _ hA hAs ↦ cloudFiltration_measurable_count s hA hAs, fun s ↦ ?_⟩
  let S := Iic s ×ˢ (univ : Set ℝ)
  let T := Ioi s ×ˢ (univ : Set ℝ)
  have hST : Disjoint S T :=
    Set.disjoint_left.mpr fun z hS hT ↦
      (not_lt_of_ge (show z.1 ≤ s from hS.1)) (show s < z.1 from hT.1)
  have hi := indepFun_prod_with_first (μ := μ)
    (measurable_cloudCounts S) (measurable_cloudCounts T)
    (cloudCounts_indep (measurableSet_Iic.prod MeasurableSet.univ)
      (measurableSet_Ioi.prod MeasurableSet.univ) hST)
  change Indep (cloudFiltration U s)
    (MeasurableSpace.comap (fun w : U × CloudSample ↦ cloudCounts T w.2) inferInstance)
      (μ.prod cloudLaw) at hi
  refine (indep_iff_forall_indepSet _).2 fun E G hE hG ↦ hi.indepSet_of_measurableSet hE ?_
  refine (MeasurableSpace.generateFrom_le ?_) G hG
  rintro H ⟨A, B, hA, hAT, hB, rfl⟩
  exact ((measurable_pi_apply (⟨A, hA, hAT⟩ : CloudCountIndex T)).comp
    (comap_measurable (fun w : U × CloudSample ↦ cloudCounts T w.2))) hB

private theorem IsPoissonRandomMeasure_comp {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ρ : Measure V} {ν : V → Measure TimeMark} {f : U → V}
    (hf : MeasurePreserving f μ ρ) (hν : IsPoissonRandomMeasure ρ ν) :
    IsPoissonRandomMeasure μ (ν ∘ f) := by
  refine ⟨fun _ hA ↦ (hν.1 _ hA).comp hf.measurable, ?_, ?_, ?_⟩
  · intro A hA hfin
    refine ⟨((hν.1 A hA).comp hf.measurable).aemeasurable, ?_⟩
    change μ.map ((fun w ↦ ν w A) ∘ f) = _
    rw [← Measure.map_map (hν.1 A hA) hf.measurable, hf.map_eq]
    exact (hν.2.1 A hA hfin).map_eq
  · intro A hA hinf
    exact hf.quasiMeasurePreserving.ae (hν.2.2.1 A hA hinf)
  · intro n A hA hd
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s B hB
    let E i := (fun w ↦ ν w (A i)) ⁻¹' B i
    have hE : ∀ i ∈ s, MeasurableSet (E i) := fun i hi ↦ hν.1 _ (hA i) (hB i hi)
    change μ (⋂ i ∈ s, f ⁻¹' E i) = ∏ i ∈ s, μ (f ⁻¹' E i)
    have hm : MeasurableSet (⋂ i ∈ s, E i) := s.measurableSet_biInter hE
    rw [← preimage_iInter₂, hf.measure_preimage hm.nullMeasurableSet]
    have hl : ρ (⋂ i ∈ s, E i) = ∏ i ∈ s, ρ (E i) :=
      (hν.2.2.2 n A hA hd).measure_inter_preimage_eq_mul s hB
    rw [hl]
    exact Finset.prod_congr rfl fun i hi ↦ (hf.measure_preimage (hE i hi).nullMeasurableSet).symm

private abbrev futureCountSpace {Ω : Type*} (ν : Ω → Measure TimeMark) (s : Time) :
    MeasurableSpace Ω :=
  MeasurableSpace.generateFrom
    {E : Set Ω | ∃ (A : Set TimeMark) (B : Set ℝ≥0∞),
      MeasurableSet A ∧ A ⊆ Ioi s ×ˢ (univ : Set ℝ) ∧ MeasurableSet B ∧
        E = (fun ω ↦ ν ω A) ⁻¹' B}

private theorem measurableSet_futureGridEvent {Ω M : Type*} [Countable M]
    (l : M ↪ ℕ) (Q : M → M → ℝ)
    (ν : Ω → Measure TimeMark) (a b : Time) (i j : M) :
    MeasurableSet[futureCountSpace ν a] {ω | poissonGridEvent l Q a b i j (ν ω)} := by
  let A := Ioc a b ×ˢ markInterval l Q i j
  let R := Ioc a b ×ˢ rowMarks l Q i
  have hs (C : Set ℝ) : Ioc a b ×ˢ C ⊆ Ioi a ×ˢ (univ : Set ℝ) :=
    fun z hz ↦ ⟨hz.1.1, mem_univ _⟩
  have hA : MeasurableSet[futureCountSpace ν a] {ω | ν ω A = 1} :=
    MeasurableSpace.GenerateMeasurable.basic _
      ⟨A, {1}, measurableSet_Ioc.prod measurableSet_Ico, hs _, measurableSet_singleton 1, rfl⟩
  have hR : MeasurableSet[futureCountSpace ν a] {ω | ν ω R = 1} :=
    MeasurableSpace.GenerateMeasurable.basic _
      ⟨R, {1}, measurableSet_Ioc.prod (measurableSet_rowMarks l Q i), hs _,
        measurableSet_singleton 1, rfl⟩
  by_cases hij : i = j
  · have he : {ω | poissonGridEvent l Q a b i j (ν ω)} = {ω | ν ω R = 1}ᶜ := by
      ext ω
      simp only [poissonGridEvent, if_pos hij, R, mem_compl_iff, mem_ofPred_eq]
    exact he ▸ hR.compl
  · have he : {ω | poissonGridEvent l Q a b i j (ν ω)} =
        {ω | ν ω A = 1} ∩ {ω | ν ω R = 1} := by
      ext ω
      simp only [poissonGridEvent, if_neg hij, A, R, mem_inter_iff, mem_ofPred_eq]
    exact he ▸ hA.inter hR

private def poissonStateGridEvent {Ω M I : Type*} (Z : ℕ → Ω → Option M)
    (ι : I ↪ M) (g : ℕ → I → Prop) (n : ℕ) (i : I) : Set Ω :=
  {ω | Z n ω = some (ι i) ∧ ∀ k ≤ n, ∃ j, Z k ω = some (ι j) ∧ g k j}

private theorem measurableSet_poissonStateGridEvent {Ω M I : Type*} [MeasurableSpace Ω]
    [Countable I] {Z : ℕ → Ω → Option M} (ι : I ↪ M) (g : ℕ → I → Prop)
    (n : ℕ) (i : I) (hZ : ∀ k ≤ n, Measurable (Z k)) :
    MeasurableSet (poissonStateGridEvent Z ι g n i) := by
  let E (k : ℕ) (j : I) := {ω | Z k ω = some (ι j)}
  have hE (k : ℕ) (hk : k ≤ n) (j : I) : MeasurableSet (E k j) :=
    hZ k hk (measurableSet_singleton _)
  have he : poissonStateGridEvent Z ι g n i =
      E n i ∩ ⋂ k : ℕ, ⋂ (_ : k ≤ n), ⋃ j : I, ⋃ (_ : g k j), E k j := by
    ext ω
    simp [poissonStateGridEvent, E, and_comm]
  rw [he]
  exact (hE n le_rfl i).inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hE k hk j)

private theorem poissonStateGridEvent_probability_succ {Ω M I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Ω → Measure TimeMark} {F : Filtration Time _}
    (hν : IsPoissonRandomMeasure P ν) (hF : IsPoissonDriver P ν F)
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) {x : Ω → M} (hx : Measurable[F 0] x)
    (ι : I ↪ M) (τ : ℕ → Time) (g : ℕ → I → Prop) (n : ℕ) (d : Time)
    (hn : τ n + d = τ (n + 1)) (hτ : Monotone τ) (j : I) :
    let Z (k : ℕ) (ω : Ω) := gridTrace l Q (range ι) (ν ω) (x ω) τ k
    P.real (poissonStateGridEvent Z ι g (n + 1) j) =
      if g (n + 1) j then ∑ i, P.real (poissonStateGridEvent Z ι g n i) *
        poissonGridKernel Q d (ι i) (ι j) else 0 := by
  let Z (k : ℕ) (ω : Ω) := gridTrace l Q (range ι) (ν ω) (x ω) τ k
  let E (i : I) := {ω | poissonGridEvent l Q (τ n) (τ (n + 1)) (ι i) (ι j) (ν ω)}
  let A (i : I) := poissonStateGridEvent Z ι g n i
  change P.real (poissonStateGridEvent Z ι g (n + 1) j) = _
  by_cases hgate : g (n + 1) j
  · have he : poissonStateGridEvent Z ι g (n + 1) j = ⋃ i, A i ∩ E i := by
      ext ω
      constructor
      · rintro ⟨hω, h⟩
        obtain ⟨i, hi, _⟩ := h n (Nat.le_succ _)
        refine mem_iUnion.mpr ⟨i, ⟨⟨hi, fun k hk ↦ h k (hk.trans (Nat.le_succ _))⟩, ?_⟩⟩
        change gridNext l Q (range ι) (τ n) (τ (n + 1)) (ν ω) (Z n ω) = _ at hω
        rw [hi] at hω
        exact ((gridNext_eq_some hQ).1 hω).2
      · intro h
        obtain ⟨i, ⟨⟨hi, hold⟩, hE⟩⟩ := mem_iUnion.mp h
        have hω : Z (n + 1) ω = some (ι j) := by
          change gridNext l Q (range ι) (τ n) (τ (n + 1)) (ν ω) (Z n ω) = _
          rw [hi]
          exact (gridNext_eq_some hQ).2 ⟨mem_range_self j, hE⟩
        refine ⟨hω, fun k hk ↦ ?_⟩
        rcases lt_or_eq_of_le hk with hlt | rfl
        · exact hold k (Nat.lt_succ_iff.mp hlt)
        · exact ⟨j, hω, hgate⟩
    have hA (i : I) : MeasurableSet[F (τ n)] (A i) := by
      refine @measurableSet_poissonStateGridEvent Ω M I (F (τ n)) _ Z ι g n i ?_
      intro k hk
      exact @measurable_gridTrace Ω M (F (τ n)) _ _ _ l Q hQ (range ι) ν (τ n) (hF.1 (τ n))
        x (hx.mono (F.mono (show 0 ≤ τ n from zero_le)) le_rfl) τ k
        (fun m hm ↦ hτ (hm.trans hk))
    have hE (i : I) : MeasurableSet[futureCountSpace ν (τ n)] (E i) :=
      measurableSet_futureGridEvent l Q ν (τ n) (τ (n + 1)) (ι i) (ι j)
    have hE' (i : I) : MeasurableSet (E i) :=
      measurableSet_poissonGridEvent l Q ν le_rfl (fun B hB _ ↦ hν.1 B hB) (ι i) (ι j)
    have hd : Pairwise (fun i k ↦ Disjoint (A i ∩ E i) (A k ∩ E k)) := fun i k hik ↦
      Set.disjoint_left.mpr fun ω hi hk ↦ hik (ι.injective (Option.some.inj (hi.1.1.symm.trans hk.1.1)))
    rw [if_pos hgate, he, measureReal_iUnion_fintype hd (fun i ↦ (F.le (τ n) _ (hA i)).inter (hE' i))]
    apply Finset.sum_congr rfl
    intro i _
    have hmul := ((hF.2 (τ n)).indepSet_of_measurableSet (hA i) (hE i)).measure_inter_eq_mul
    rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    congr 1
    simpa only [E, hn] using poissonGridEvent_probability hν hQ (τ n) d (ι i) (ι j)
  · rw [if_neg hgate]
    have he : poissonStateGridEvent Z ι g (n + 1) j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨hω, h⟩
      obtain ⟨k, hk, hgk⟩ := h (n + 1) le_rfl
      exact hgate (ι.injective (Option.some.inj (hk.symm.trans hω)) ▸ hgk)
    simp [he]

private theorem forwardGrid_step_error {I : Type*} [Fintype I]
    {p q : I → I → ℝ} {a b : I → ℝ} {g : I → Prop} {e : ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hp' : ∀ i, ∑ j, p i j ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∑ i, b i ≤ 1) (he : 0 ≤ e)
    (herr : ∀ i, ∑ j, |p i j - q i j| ≤ e) :
    (∑ j, |(if g j then ∑ i, a i * p i j else 0) -
      (if g j then ∑ i, b i * q i j else 0)|) ≤ (∑ i, |a i - b i|) + e := by
  calc
    _ ≤ ∑ j, ∑ i, (|a i - b i| * p i j + b i * |p i j - q i j|) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hG : g j
      · rw [if_pos hG, if_pos hG, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [show a i * p i j - b i * q i j =
          (a i - b i) * p i j + b i * (p i j - q i j) by ring]
        simpa only [abs_mul, abs_of_nonneg (hp i j), abs_of_nonneg (hb i)] using
          abs_add_le ((a i - b i) * p i j) (b i * (p i j - q i j))
      · simp only [if_neg hG, sub_self, abs_zero]
        exact Finset.sum_nonneg fun i _ ↦
          add_nonneg (mul_nonneg (abs_nonneg _) (hp i j)) (mul_nonneg (hb i) (abs_nonneg _))
    _ = ∑ i, (|a i - b i| * (∑ j, p i j) + b i * (∑ j, |p i j - q i j|)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (|a i - b i| + b i * e) := by
      apply Finset.sum_le_sum
      intro i _
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hp' i))
        (mul_le_mul_of_nonneg_left (herr i) (hb i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add_right (mul_le_of_le_one_left he hb') _

private theorem forwardGrid_history_error {I : Type*} [Fintype I]
    {p q : ℕ → I → I → ℝ} {a b : ℕ → I → ℝ} {g : ℕ → I → Prop} {e : ℕ → ℝ}
    (hp : ∀ k i j, 0 ≤ p k i j) (hp' : ∀ k i, ∑ j, p k i j ≤ 1)
    (hb : ∀ k i, 0 ≤ b k i) (hb' : ∀ k, ∑ i, b k i ≤ 1)
    (ha : ∀ k j, a (k + 1) j = if g (k + 1) j then ∑ i, a k i * p k i j else 0)
    (hbnext : ∀ k j, b (k + 1) j = if g (k + 1) j then ∑ i, b k i * q k i j else 0)
    (h0 : a 0 = b 0) (n : ℕ) (he : ∀ k < n, 0 ≤ e k)
    (herr : ∀ k < n, ∀ i, ∑ j, |p k i j - q k i j| ≤ e k) :
    (∑ j, |a n j - b n j|) ≤ ∑ k ∈ Finset.range n, e k := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ (∑ i, |a n i - b n i|) + e n := by
        simp_rw [ha n, hbnext n]
        exact forwardGrid_step_error (hp n) (hp' n) (hb n) (hb' n)
          (he n (Nat.lt_succ_self _)) (herr n (Nat.lt_succ_self _))
      _ ≤ _ := add_le_add_left (ih (fun k hk ↦ he k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ herr k (Nat.lt_succ_of_lt hk))) _

private theorem cloudPoint_pair_law
    {p q : (ℕ × ℤ) × ℕ} (hpq : p ≠ q) :
    cloudLaw.map (fun w ↦ ((w p.1).2 p.2, (w q.1).2 q.2)) =
      (unitBoxLaw p.1).prod (unitBoxLaw q.1) := by
  let f (w : CloudSample) (i : ℕ × ℤ) := (w i).2
  let ρ := Measure.infinitePi fun i : ℕ × ℤ ↦
    Measure.infinitePi fun _ : ℕ ↦ unitBoxLaw i
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦
    measurable_snd.comp (measurable_pi_apply i)
  have hm : cloudLaw.map f = ρ := by
    unfold cloudLaw ρ f
    rw [Measure.infinitePi_map_pi (fun i ↦ finiteCloudLaw 1 (unitBoxLaw i))
      (f := fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)]
    congr 1
    funext i
    exact (measurePreserving_snd (μ := poissonMeasure 1)).map_eq
  let e (i : ℕ × ℤ) := Measure.infinitePi fun _ : ℕ ↦ unitBoxLaw i
  have hi : iIndepFun (fun (a : (ℕ × ℤ) × ℕ) (w : (ℕ × ℤ) → ℕ → TimeMark) ↦
      w a.1 a.2) ρ :=
    iIndepFun_uncurry_infinitePi' (κ := ℕ)
      (fun i _ ↦ unitBoxLaw i) (X := fun _ _ ↦ id) (fun _ _ ↦ measurable_id)
  let g (w : (ℕ × ℤ) → ℕ → TimeMark) := (w p.1 p.2, w q.1 q.2)
  have hm1 (a : (ℕ × ℤ) × ℕ) : Measurable (fun w : (ℕ × ℤ) → ℕ → TimeMark ↦ w a.1 a.2) :=
    (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
  have hmap (a : (ℕ × ℤ) × ℕ) :
      ρ.map (fun w : (ℕ × ℤ) → ℕ → TimeMark ↦ w a.1 a.2) = unitBoxLaw a.1 :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unitBoxLaw a.1) a.2).comp
      (measurePreserving_eval_infinitePi e a.1)).map_eq
  change cloudLaw.map (g ∘ f) = _
  rw [← Measure.map_map ((hm1 p).prodMk (hm1 q)) hf, hm]
  have hgm := (hi.indepFun hpq).map_prod_eq_prod_map_map (hm1 p).aemeasurable (hm1 q).aemeasurable
  change ρ.map g = _ at hgm
  rw [hgm, hmap p, hmap q]

private theorem unitBoxLaw_time_singleton (i : ℕ × ℤ) (t : Time) :
    unitBoxLaw i ({t} ×ˢ (univ : Set ℝ)) = 0 := by
  apply le_antisymm (Measure.restrict_apply_le _ _ |>.trans_eq ?_) (zero_le)
  rw [timeMarkIntensity, Measure.prod_prod,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  simp

private theorem ae_cloudPoint_time_injective : ∀ᵐ w ∂cloudLaw,
    Function.Injective (fun p : (ℕ × ℤ) × ℕ ↦ ((w p.1).2 p.2).1) := by
  change ∀ᵐ w ∂cloudLaw, ∀ p q : (ℕ × ℤ) × ℕ,
    ((w p.1).2 p.2).1 = ((w q.1).2 q.2).1 → p = q
  rw [ae_all_iff]
  intro p
  rw [ae_all_iff]
  intro q
  by_cases hpq : p = q
  · exact Eventually.of_forall fun _ _ ↦ hpq
  let S : Set (TimeMark × TimeMark) := {z | z.1.1 = z.2.1}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hs : ((unitBoxLaw p.1).prod (unitBoxLaw q.1)) S = 0 := by
    rw [Measure.prod_apply hS]
    have hpoint (x : TimeMark) : Prod.mk x ⁻¹' S = {x.1} ×ˢ (univ : Set ℝ) := by
      ext y
      simp [S, eq_comm]
    simp_rw [hpoint, unitBoxLaw_time_singleton, lintegral_zero]
  let g (w : CloudSample) := ((w p.1).2 p.2, (w q.1).2 q.2)
  have hg' : Measurable g := (measurePreserving_cloudPoint p.1 p.2).measurable.prodMk
    (measurePreserving_cloudPoint q.1 q.2).measurable
  have he : cloudLaw (g ⁻¹' S) = 0 := by
    rw [← Measure.map_apply hg' hS, cloudPoint_pair_law hpq, hs]
  have hev : ∀ᵐ w ∂cloudLaw, w ∉ g ⁻¹' S := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using he
  filter_upwards [hev] with w hw h
  exact (hw h).elim

private theorem cloudMeasure_restrict_finite {w : CloudSample}
    (hw : ∀ i n, (w i).2 n ∈ unitBox i) (t : Time) (a b : ℝ)
    {A : Set TimeMark} (hA : MeasurableSet A) (hAs : A ⊆ Iic t ×ˢ Icc a b) :
    ∃ s : Finset ((ℕ × ℤ) × ℕ),
      (∀ p, p ∈ s ↔ p.2 < (w p.1).1 ∧ (w p.1).2 p.2 ∈ A) ∧
      (cloudMeasure w).restrict A = ∑ p ∈ s, Measure.dirac ((w p.1).2 p.2) := by
  let T := (Finset.Icc 0 ⌊t⌋₊).product (Finset.Icc ⌊a⌋ ⌊b⌋)
  have hT (i : ℕ × ℤ) (n : ℕ) (h : (w i).2 n ∈ A) : i ∈ T := by
    obtain ⟨ht, hab⟩ := hAs h
    have hi := (mem_unitBox_iff i ((w i).2 n)).1 (hw i n)
    rw [← hi]
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono ht⟩,
      Finset.mem_Icc.mpr ⟨Int.floor_mono hab.1, Int.floor_mono hab.2⟩⟩
  let s := T.biUnion fun i ↦
    ((Finset.range (w i).1).filter (fun n ↦ (w i).2 n ∈ A)).image (Prod.mk i)
  have hsm (p : (ℕ × ℤ) × ℕ) :
      p ∈ s ↔ p.2 < (w p.1).1 ∧ (w p.1).2 p.2 ∈ A := by
    rcases p with ⟨i, n⟩
    simp only [s, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨j, _, k, hk, rfl, rfl⟩
      exact hk
    · intro h
      exact ⟨i, hT i n h.2, n, h, rfl, rfl⟩
  refine ⟨s, hsm, ?_⟩
  ext B hB
  rw [Measure.restrict_apply hB, cloudMeasure, Measure.sum_apply _ (hB.inter hA),
    Measure.finsetSum_apply]
  have hT0 (i : ℕ × ℤ) (hi : i ∉ T) : (finiteCloud (w i)) (B ∩ A) = 0 := by
    rw [finiteCloud_apply _ (hB.inter hA)]
    exact Finset.sum_eq_zero fun n _ ↦
      indicator_of_notMem (fun hz ↦ hi (hT i n hz.2)) _
  rw [tsum_eq_sum (s := T) hT0, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
      finiteCloud_apply _ (hB.inter hA), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : (w i).2 n ∈ A <;>
      simp [h, Measure.dirac_apply' _ hB, indicator_apply]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hp hq ↦ hij
      ((congrArg Prod.fst (Finset.mem_image.mp hp).choose_spec.2).trans
        (congrArg Prod.fst (Finset.mem_image.mp hq).choose_spec.2).symm)

private theorem poisson_CTMC_grid_comparison {Ω Ω' M I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω → Time → M} {x : Ω' → M} {ν : Ω' → Measure TimeMark} {F : Filtration Time _}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (hX : IsCTMC P X Q)
    (hν : IsPoissonRandomMeasure P' ν) (hF : IsPoissonDriver P' ν F)
    (hx : Measurable[F 0] x) (hinit : ∀ i, P.real {w | X w 0 = i} = P'.real {w | x w = i})
    (ι : I ↪ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (τ : ℕ → Time) (n : ℕ) (g : ℕ → I → Prop),
      τ 0 = 0 → Monotone τ →
      (∀ k < n, τ k < τ (k + 1) ∧ ((τ (k + 1) - τ k : Time) : ℝ) < δ) →
      let Z (k : ℕ) (w : Ω') := gridTrace l Q (range ι) (ν w) (x w) τ k
      ∑ i, |P.real (stateGridEvent X ι τ g n i) - P'.real (poissonStateGridEvent Z ι g n i)| ≤
        ε * ∑ k ∈ Finset.range n, ((τ (k + 1) - τ k : Time) : ℝ) := by
  obtain ⟨hXm, _, p, hp, hps, hp0, _, hMarkov, hder⟩ := hX
  have h0 : (fun i j : I ↦ p 0 (ι i) (ι j)) =
      (fun i j : I ↦ poissonGridKernel Q 0 (ι i) (ι j)) := by
    funext i j
    simp [hp0, poissonGridKernel]
  obtain ⟨δ, hδ, herror⟩ := row_error_of_same_derivative h0
    (fun i j ↦ hder (ι i) (ι j)) (fun i j ↦ poissonGridKernel_derivative Q (ι i) (ι j)) hε
  refine ⟨δ, hδ, fun τ n g hτ0 hτ hs ↦ ?_⟩
  let Z (k : ℕ) (w : Ω') := gridTrace l Q (range ι) (ν w) (x w) τ k
  let a (k : ℕ) (i : I) := P.real (stateGridEvent X ι τ g k i)
  let b (k : ℕ) (i : I) := P'.real (poissonStateGridEvent Z ι g k i)
  let d (k : ℕ) := τ (k + 1) - τ k
  have hd (k : ℕ) : τ k + d k = τ (k + 1) := add_tsub_cancel_of_le (hτ (Nat.le_succ k))
  have hps' (k : ℕ) (i : I) : ∑ j, p (d k) (ι i) (ι j) ≤ 1 := by
    rw [← Finset.sum_map]
    exact (hps (d k) (ι i)).tsum_eq ▸
      (hps (d k) (ι i)).summable.sum_le_tsum _ (fun j _ ↦ hp (d k) (ι i) j)
  have hb (k : ℕ) : ∑ i, b k i ≤ 1 := by
    have hm (i : I) : MeasurableSet (poissonStateGridEvent Z ι g k i) := by
      apply measurableSet_poissonStateGridEvent
      intro m hm
      exact measurable_gridTrace hQ (range ι) ν (fun B hB _ ↦ hν.1 B hB)
        (hx.mono (F.le _) le_rfl) τ m (fun r hr ↦ hτ (hr.trans hm))
    have hpw : Pairwise (fun i j ↦ Disjoint (poissonStateGridEvent Z ι g k i)
        (poissonStateGridEvent Z ι g k j)) := fun i j hij ↦
      Set.disjoint_left.mpr fun _ hi hj ↦ hij (ι.injective (Option.some.inj (hi.1.symm.trans hj.1)))
    change (∑ i, P'.real (poissonStateGridEvent Z ι g k i)) ≤ 1
    rw [← measureReal_iUnion_fintype hpw hm, ← probReal_univ (μ := P')]
    exact measureReal_mono (subset_univ _)
  have hinit' : a 0 = b 0 := by
    funext i
    by_cases hgate : g 0 i
    · have ha : stateGridEvent X ι τ g 0 i = {w | X w 0 = ι i} := by
        ext w
        constructor
        · intro hw
          simpa only [hτ0, mem_ofPred_eq] using hw.1
        · intro h
          have ht : X w (τ 0) = ι i := by simpa only [hτ0, mem_ofPred_eq] using h
          refine ⟨ht, fun k hk ↦ ?_⟩
          have hk' := Nat.eq_zero_of_le_zero hk
          subst k
          exact ⟨i, ht, hgate⟩
      have hb0 : poissonStateGridEvent Z ι g 0 i = {w | x w = ι i} := by
        ext w
        simp only [poissonStateGridEvent, mem_ofPred_eq, Nat.le_zero]
        constructor
        · intro h
          have hz := h.1
          simp only [Z, gridTrace] at hz
          split_ifs at hz <;> exact Option.some.inj hz
        · intro h
          have hz : Z 0 w = some (ι i) := by simp [Z, gridTrace, h]
          exact ⟨hz, fun _ hk ↦ hk ▸ ⟨i, hz, hgate⟩⟩
      exact (congrArg P.real ha).trans ((hinit (ι i)).trans (congrArg P'.real hb0).symm)
    · have ha : stateGridEvent X ι τ g 0 i = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
        obtain ⟨j, hj, hgatej⟩ := hw.2 0 le_rfl
        exact hgate (ι.injective (hj.symm.trans hw.1) ▸ hgatej)
      have hb0 : poissonStateGridEvent Z ι g 0 i = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
        obtain ⟨j, hj, hgatej⟩ := hw.2 0 le_rfl
        exact hgate (ι.injective (Option.some.inj (hj.symm.trans hw.1)) ▸ hgatej)
      simp [a, b, ha, hb0]
  rw [Finset.mul_sum]
  exact forwardGrid_history_error (fun k i j ↦ hp (d k) (ι i) (ι j)) hps'
    (fun _ _ ↦ ENNReal.toReal_nonneg) hb
    (fun k j ↦ stateGridEvent_probability_succ hp hMarkov hXm ι τ g k (d k) (hd k) hτ j)
    (fun k j ↦ poissonStateGridEvent_probability_succ hν hF hQ hx ι τ g k (d k) (hd k) hτ j)
    hinit' n (fun k _ ↦ mul_nonneg hε.le (d k).coe_nonneg)
    (fun k hk ↦ herror (d k) (tsub_pos_of_lt (hs k hk).1) (hs k hk).2)

private theorem gridNext_no_mark {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {a b : Time} {μ : Measure TimeMark} {i : M}
    (hi : i ∈ K) (hμ : μ (Ioc a b ×ˢ rowMarks l Q i) = 0) :
    gridNext l Q K a b μ (some i) = some i := by
  refine (gridNext_eq_some hQ).2 ⟨hi, ?_⟩
  rw [poissonGridEvent, if_pos rfl, hμ]
  norm_num

private theorem gridNext_one_mark {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {a b : Time} {μ : Measure TimeMark} {i j : M}
    (hij : i ≠ j) (hA : μ (Ioc a b ×ˢ markInterval l Q i j) = 1)
    (hB : μ (Ioc a b ×ˢ rowMarks l Q i) = 1) :
    gridNext l Q K a b μ (some i) = if j ∈ K then some j else none := by
  have he : poissonGridEvent l Q a b i j μ := by
    rw [poissonGridEvent, if_neg hij]
    exact ⟨hA, hB⟩
  by_cases hj : j ∈ K
  · rw [if_pos hj]
    exact (gridNext_eq_some hQ).2 ⟨hj, he⟩
  · rw [if_neg hj]
    cases h : gridNext l Q K a b μ (some i) with
    | none => rfl
    | some k =>
      have hk := (gridNext_eq_some hQ).1 h
      exact False.elim (hj (poissonGridEvent_unique hQ hk.2 he ▸ hk.1))

private noncomputable def killedMarkUpdate {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (K : Set M) (state : Option M) (z : TimeMark) : Option M :=
  state.bind fun i ↦
    let j := markUpdate l Q i z.2
    if j ∈ K then some j else none

private theorem filter_time_split (xs : List TimeMark)
    (hs : xs.Pairwise (fun x y ↦ x.1 ≤ y.1)) {a b : Time} (hab : a ≤ b) :
    xs.filter (fun z ↦ decide (z.1 ≤ b)) =
      xs.filter (fun z ↦ decide (z.1 ≤ a)) ++
        xs.filter (fun z ↦ decide (z.1 ∈ Ioc a b)) := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    by_cases hza : z.1 ≤ a
    · have hzb := hza.trans hab
      simp [hza, hzb, ih htail, not_lt_of_ge hza]
    · have hnote : xs.filter (fun z ↦ decide (z.1 ≤ a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w hw hwa
        exact hza ((hhead w hw).trans (of_decide_eq_true hwa))
      by_cases hzb : z.1 ≤ b
      · simp [hza, hzb, lt_of_not_ge hza, hnote, ih htail]
      · simp [hza, hzb, hnote, ih htail]

private theorem gridNext_eq_foldl_of_window {M : Type*} [Countable M] {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {a b : Time} {μ : Measure TimeMark}
    {B : Set ℝ} (hB : ∀ i ∈ K, rowMarks l Q i ⊆ B)
    (zs : List TimeMark) (hcard : zs.length ≤ 1)
    (hμ : μ.restrict (Ioc a b ×ˢ B) = (zs.map Measure.dirac).sum)
    (hzs : ∀ z ∈ zs, z.1 ∈ Ioc a b)
    (state : Option M) (hstate : ∀ i, state = some i → i ∈ K) :
    gridNext l Q K a b μ state = zs.foldl (killedMarkUpdate l Q K) state := by
  cases state with
  | none =>
    simp only [gridNext]
    clear hcard hμ hzs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simpa only [List.foldl_cons, killedMarkUpdate, Option.bind_none] using ih
  | some i =>
    have hi : i ∈ K := hstate i rfl
    have hc {C : Set ℝ} (hC : MeasurableSet C) (hCB : C ⊆ B) :
        μ (Ioc a b ×ˢ C) = (zs.map Measure.dirac).sum (Ioc a b ×ˢ C) := by
      rw [← hμ, Measure.restrict_apply (measurableSet_Ioc.prod hC),
        inter_eq_left.mpr (Set.prod_mono Subset.rfl hCB)]
    cases zs with
    | nil =>
      apply gridNext_no_mark hQ hi
      simpa using hc (measurableSet_rowMarks l Q i) (hB i hi)
    | cons z zs =>
      have hzn : zs = [] := List.length_eq_zero_iff.mp (by simpa using hcard)
      subst zs
      have hz : z.1 ∈ Ioc a b := hzs z (by simp)
      simp only [List.foldl_cons, List.foldl_nil, killedMarkUpdate, Option.bind_some]
      by_cases h : ∃ j, z.2 ∈ markInterval l Q i j
      · obtain ⟨j, hj⟩ := h
        have hrow : z.2 ∈ rowMarks l Q i := mem_iUnion.mpr ⟨j, hj⟩
        have hij : i ≠ j := by
          rintro rfl
          simp [markInterval, offDiagonalRate] at hj
        have hsmall : markInterval l Q i j ⊆ B :=
          fun y hy ↦ hB i hi (mem_iUnion.mpr ⟨j, hy⟩)
        have ha : μ (Ioc a b ×ˢ markInterval l Q i j) = 1 := by
          rw [hc (C := markInterval l Q i j) measurableSet_Ico hsmall]
          simp [hz, hj]
        have hb : μ (Ioc a b ×ˢ rowMarks l Q i) = 1 := by
          rw [hc (measurableSet_rowMarks l Q i) (hB i hi)]
          simp [Measure.dirac_apply' _ (measurableSet_Ioc.prod (measurableSet_rowMarks l Q i)),
            hz, hrow]
        rw [markUpdate_on_interval hQ hj]
        exact gridNext_one_mark hQ hij ha hb
      · have hrow : z.2 ∉ rowMarks l Q i := fun hz ↦ h (mem_iUnion.mp hz)
        have hb : μ (Ioc a b ×ˢ rowMarks l Q i) = 0 := by
          rw [hc (measurableSet_rowMarks l Q i) (hB i hi)]
          simp [Measure.dirac_apply' _ (measurableSet_Ioc.prod (measurableSet_rowMarks l Q i)),
            hrow]
        rw [markUpdate, dif_neg h, if_pos hi]
        exact gridNext_no_mark hQ hi hb

private theorem gridTrace_eq_foldl_prefix {M : Type*} [Countable M] {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {μ : Measure TimeMark} {B : Set ℝ}
    (hB : ∀ i ∈ K, rowMarks l Q i ⊆ B) (x : M) (τ : ℕ → Time)
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (xs : List TimeMark)
    (hpos : ∀ z ∈ xs, 0 < z.1) (hs : xs.Pairwise (fun x y ↦ x.1 ≤ y.1))
    (n : ℕ)
    (hwin : ∀ k < n, let zs := xs.filter (fun z ↦ decide (z.1 ∈ Ioc (τ k) (τ (k + 1))))
      zs.length ≤ 1 ∧ μ.restrict (Ioc (τ k) (τ (k + 1)) ×ˢ B) = (zs.map Measure.dirac).sum) :
    gridTrace l Q K μ x τ n =
      (xs.filter (fun z ↦ decide (z.1 ≤ τ n))).foldl (killedMarkUpdate l Q K)
        (if x ∈ K then some x else none) := by
  induction n with
  | zero =>
    have he : xs.filter (fun z ↦ decide (z.1 ≤ τ 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z hz hzle
      exact (not_lt_of_ge (hτ0 ▸ of_decide_eq_true hzle)) (hpos z hz)
    simp [he, gridTrace]
  | succ n ih =>
    have hi := ih fun k hk ↦ hwin k (Nat.lt_succ_of_lt hk)
    let zs := xs.filter (fun z ↦ decide (z.1 ∈ Ioc (τ n) (τ (n + 1))))
    obtain ⟨hc, hμ⟩ := hwin n (Nat.lt_succ_self n)
    have hvalid (i : M) (he : gridTrace l Q K μ x τ n = some i) : i ∈ K := by
      cases n with
      | zero =>
        simp only [gridTrace] at he
        split_ifs at he with hx
        · exact (Option.some.inj he) ▸ hx
      | succ n =>
        simp only [gridTrace] at he
        cases ht : gridTrace l Q K μ x τ n with
        | none => simp [ht, gridNext] at he
        | some j => exact ((gridNext_eq_some hQ).1 (ht ▸ he)).1
    have hzs (z : TimeMark) (hz : z ∈ zs) : z.1 ∈ Ioc (τ n) (τ (n + 1)) :=
      of_decide_eq_true ((List.mem_filter.mp hz).2)
    rw [gridTrace, gridNext_eq_foldl_of_window hQ hB zs hc hμ hzs _ hvalid,
      hi, filter_time_split xs hs (hτ (Nat.le_succ _)), List.foldl_append]

private theorem cloudMeasure_restrict_chronological {w : CloudSample}
    (hw : ∀ i n, (w i).2 n ∈ unitBox i)
    (huniq : Function.Injective (fun p : (ℕ × ℤ) × ℕ ↦ ((w p.1).2 p.2).1))
    (t : Time) (a b : ℝ) :
    ∃ xs : List TimeMark, xs.Pairwise (fun z z' ↦ z.1 < z'.1) ∧
      (∀ z ∈ xs, z ∈ Ioc 0 t ×ˢ Icc a b) ∧
      (cloudMeasure w).restrict (Ioc 0 t ×ˢ Icc a b) = (xs.map Measure.dirac).sum := by
  let p : (ℕ × ℤ) × ℕ → TimeMark := fun k ↦ (w k.1).2 k.2
  let A : Set TimeMark := Ioc 0 t ×ˢ Icc a b
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Icc
  obtain ⟨s, hs, hμ⟩ := cloudMeasure_restrict_finite hw t a b hA
    (Set.prod_mono (fun _ hz ↦ hz.2) Subset.rfl)
  let l := s.toList.map p
  let r := fun z z' : TimeMark ↦ decide (z.1 ≤ z'.1)
  let xs := l.mergeSort r
  have hp : xs.Perm l := List.mergeSort_perm l r
  have hle : xs.Pairwise (fun z z' ↦ z.1 ≤ z'.1) := by
    have htrans (x y z : TimeMark) : r x y → r y z → r x z :=
      fun hxy hyz ↦ decide_eq_true ((of_decide_eq_true hxy).trans (of_decide_eq_true hyz))
    have htotal (x y : TimeMark) : (r x y || r y x) = true := by
      simpa [r] using le_total x.1 y.1
    simpa [r, xs] using List.pairwise_mergeSort htrans htotal l
  have hn : (xs.map Prod.fst).Nodup := by
    apply (hp.map Prod.fst).nodup_iff.mpr
    simpa only [l, List.map_map, Function.comp_def, p] using s.nodup_toList.map huniq
  have hne : xs.Pairwise (fun z z' ↦ z.1 ≠ z'.1) := List.pairwise_map.mp hn
  refine ⟨xs, (hle.and hne).imp (fun h ↦ lt_of_le_of_ne h.1 h.2), ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hz)
    exact ((hs k).mp (Finset.mem_toList.mp hk)).2
  · rw [hμ, (hp.map Measure.dirac).sum_eq]
    rw [show l.map Measure.dirac = s.toList.map (Measure.dirac ∘ p) by
      simp only [l, List.map_map]]
    exact (Finset.sum_map_toList _ _).symm

private theorem restrict_diracList (xs : List TimeMark) {d : Set TimeMark}
    (hd : MeasurableSet d) :
    ((xs.map Measure.dirac).sum : Measure TimeMark).restrict d =
      ((xs.filter (fun z ↦ decide (z ∈ d))).map Measure.dirac).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [List.map_cons, List.sum_cons, Measure.restrict_add, ih]
    by_cases hz : z ∈ d <;>
      simp [hz, restrict_dirac' hd]

private theorem chronological_window_restrict {μ : Measure TimeMark} (xs : List TimeMark)
    {t a b : Time} {B : Set ℝ} (hb : b ≤ t)
    (hmem : ∀ z ∈ xs, z ∈ Ioc 0 t ×ˢ B)
    (hμ : μ.restrict (Ioc 0 t ×ˢ B) = (xs.map Measure.dirac).sum)
    (hB : MeasurableSet B) :
    μ.restrict (Ioc a b ×ˢ B) =
      ((xs.filter (fun z ↦ decide (z.1 ∈ Ioc a b))).map Measure.dirac).sum := by
  have hsub : Ioc a b ×ˢ B ⊆ Ioc 0 t ×ˢ B :=
    Set.prod_mono (Ioc_subset_Ioc zero_le hb) Subset.rfl
  rw [← Measure.restrict_restrict_of_subset hsub, hμ,
    restrict_diracList xs (measurableSet_Ioc.prod hB)]
  congr 2
  apply List.filter_congr
  intro z hz
  simp [Set.mem_prod, (hmem z hz).2]

private theorem chronological_separation (xs : List TimeMark)
    (hs : xs.Pairwise (fun x y ↦ x.1 < y.1)) :
    ∃ δ : Time, 0 < δ ∧ xs.Pairwise (fun x y ↦ δ ≤ y.1 - x.1) := by
  induction xs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons x xs ih =>
    obtain ⟨hxs, htail⟩ := List.pairwise_cons.mp hs
    obtain ⟨δ, hδ, hsep⟩ := ih htail
    cases xs with
    | nil => exact ⟨δ, hδ, by simp⟩
    | cons y ys =>
      have hxy := hxs y (by simp)
      refine ⟨min δ (y.1 - x.1), lt_min hδ (tsub_pos_of_lt hxy), ?_⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_, hsep.imp (fun h ↦ (min_le_left _ _).trans h)⟩
      intro z hz
      have hyz : y.1 ≤ z.1 := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact ((List.pairwise_cons.mp htail).1 z hz).le
      exact (min_le_right _ _).trans (tsub_le_tsub_right hyz _)

private theorem chronological_window_length_le_one (xs : List TimeMark)
    {a b δ : Time} (hsep : xs.Pairwise (fun x y ↦ δ ≤ y.1 - x.1))
    (hd : b - a < δ) :
    (xs.filter (fun z ↦ decide (z.1 ∈ Ioc a b))).length ≤ 1 := by
  have hz : (xs.filter (fun z ↦ decide (z.1 ∈ Ioc a b))).Pairwise
      (fun x y ↦ δ ≤ y.1 - x.1) :=
    hsep.sublist List.filter_sublist
  have hm (z : TimeMark) (hz : z ∈ xs.filter (fun z ↦ decide (z.1 ∈ Ioc a b))) :
      z.1 ∈ Ioc a b := of_decide_eq_true (List.mem_filter.mp hz).2
  generalize xs.filter (fun z ↦ decide (z.1 ∈ Ioc a b)) = zs at *
  cases zs with
  | nil => simp
  | cons x zs =>
    cases zs with
    | nil => simp
    | cons y ys =>
      have hx := hm x (by simp)
      have hy := hm y (by simp)
      have hxy := (List.pairwise_cons.mp hz).1 y (by simp)
      exact (not_lt_of_ge (hxy.trans (tsub_le_tsub hy.2 hx.1.le)) hd).elim

private theorem mesh_covers {τ : ℕ → Time} {n : ℕ} {s r : Time}
    (hsr : s < r) (hr : r ≤ τ n) (hzero : τ 0 = 0)
    (hmesh : ∀ k < n, τ (k + 1) - τ k < r - s) :
    ∃ k ≤ n, τ k ∈ Ico s r := by
  have hex : ∃ k, s ≤ τ k := ⟨n, hsr.le.trans hr⟩
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex (hsr.le.trans hr)
  refine ⟨Nat.find hex, hkn, Nat.find_spec hex, ?_⟩
  generalize he : Nat.find hex = k at *
  cases k with
  | zero => simpa [hzero] using (zero_le : 0 ≤ s).trans_lt hsr
  | succ k =>
    have hk : τ k < s := lt_of_not_ge (Nat.find_min hex (he ▸ Nat.lt_succ_self k))
    have hgap := hmesh k (Nat.lt_of_succ_le hkn)
    exact lt_of_not_ge fun hge ↦
      (not_lt_of_ge (tsub_le_tsub hge hk.le)) hgap


private theorem exists_time_mesh (T d : Time) (hd : 0 < d) (D : Finset Time)
    (hD : ∀ t ∈ D, t ≤ T) :
    ∃ (τ : ℕ → Time) (n : ℕ), τ 0 = 0 ∧ τ n = T ∧ Monotone τ ∧
      (∀ k < n, τ k < τ (k + 1) ∧ τ (k + 1) - τ k ≤ d) ∧
      ∀ t ∈ D, ∃ k ≤ n, τ k = t := by
  let L := Finset.range (⌊T / d⌋₊ + 1)
  let S := insert 0 (insert T (D ∪ L.image (fun k : ℕ ↦ (k : Time) * d)))
  have hS0 : (0 : Time) ∈ S := Finset.mem_insert_self _ _
  have hST : T ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSle (s : Time) (hs : s ∈ S) : s ≤ T := by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with rfl | rfl | hs | ⟨k, hk, rfl⟩
    · exact zero_le
    · exact le_rfl
    · exact hD _ hs
    · apply (le_div_iff₀ hd).mp
      exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
        (Nat.floor_le (zero_le))
  let n := S.card - 1
  have hcard : S.card = n + 1 := by
    have := Finset.card_pos.mpr ⟨0, hS0⟩
    omega
  let e := S.orderEmbOfFin hcard
  let τ (k : ℕ) : Time := e ⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hτ : Monotone τ := fun _ _ hij ↦ e.monotone (min_le_min_right n hij)
  have honto (s : Time) (hs : s ∈ S) : ∃ k ≤ n, τ k = s := by
    obtain ⟨k, hk⟩ : s ∈ range e := by simpa [e, Finset.range_orderEmbOfFin] using hs
    have hkn : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
    exact ⟨k, hkn, (congrArg e (Fin.ext (min_eq_left hkn))).trans hk⟩
  have hτ0 : τ 0 = 0 := by
    obtain ⟨k, _, hk⟩ := honto 0 hS0
    exact le_antisymm ((hτ (Nat.zero_le k)).trans_eq hk) (zero_le)
  have hτT : τ n = T := by
    obtain ⟨k, hk, he⟩ := honto T hST
    exact le_antisymm (hSle _ (Finset.orderEmbOfFin_mem _ _ _)) (he.symm.trans_le (hτ hk))
  refine ⟨τ, n, hτ0, hτT, hτ, fun k hk ↦ ⟨?_, ?_⟩, ?_⟩
  · apply e.strictMono
    change min k n < min (k + 1) n
    rw [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)]
    exact Nat.lt_succ_self _
  · by_contra! h
    let j := ⌊τ k / d⌋₊ + 1
    have h1 : τ k < (j : Time) * d := by
      apply (div_lt_iff₀ hd).mp
      simpa [j, Nat.cast_succ] using Nat.lt_floor_add_one (τ k / d)
    have h2 : (j : Time) * d ≤ τ k + d := by
      rw [show (j : Time) = (⌊τ k / d⌋₊ : Time) + 1 by simp [j], add_mul, one_mul]
      exact add_le_add_left ((le_div_iff₀ hd).mp (Nat.floor_le (zero_le))) _
    have h3 : (j : Time) * d < τ (k + 1) :=
      h2.trans_lt (lt_tsub_iff_left.mp h)
    have hj : j ∈ L := by
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (le_div_iff₀ hd).mpr
      exact h3.le.trans ((hτ (Nat.succ_le_of_lt hk)).trans_eq hτT)
    have hmem : (j : Time) * d ∈ S := by
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))
    obtain ⟨i, _, hi⟩ := honto _ hmem
    have hki := hτ.reflect_lt (h1.trans_eq hi.symm)
    have hik := hτ.reflect_lt (hi.trans_lt h3)
    omega
  · intro t ht
    exact honto t (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)))

private noncomputable def meshWidth (m : ℕ) : Time := 1 / ((m : Time) + 1)

private theorem meshWidth_pos (m : ℕ) : 0 < meshWidth m := by
  unfold meshWidth
  positivity

private theorem eventually_meshWidth_lt {r : Time} (hr : 0 < r) :
    ∀ᶠ m in atTop, meshWidth m < r := by
  have h : Tendsto meshWidth atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact h.eventually (gt_mem_nhds hr)

private noncomputable def timeGrid (T : Time) (D : Finset Time)
    (hD : ∀ t ∈ D, t ≤ T) (m : ℕ) :=
  (exists_time_mesh T (meshWidth m) (meshWidth_pos m) D hD).choose

private theorem timeGrid_spec (T : Time) (D : Finset Time)
    (hD : ∀ t ∈ D, t ≤ T) (m : ℕ) :
    ∃ n : ℕ, timeGrid T D hD m 0 = 0 ∧ timeGrid T D hD m n = T ∧
      Monotone (timeGrid T D hD m) ∧
      (∀ k < n, timeGrid T D hD m k < timeGrid T D hD m (k + 1) ∧
        timeGrid T D hD m (k + 1) - timeGrid T D hD m k ≤ meshWidth m) ∧
      ∀ t ∈ D, ∃ k ≤ n, timeGrid T D hD m k = t :=
  (exists_time_mesh T (meshWidth m) (meshWidth_pos m) D hD).choose_spec

private theorem eventually_grid_prefix {M : Type*} [Countable M] {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {μ : Measure TimeMark} {B : Set ℝ}
    (hB : ∀ i ∈ K, rowMarks l Q i ⊆ B) (hBm : MeasurableSet B) (x : M)
    (τ : ℕ → ℕ → Time) (N : ℕ → ℕ) (hτ : ∀ m, Monotone (τ m))
    (hτ0 : ∀ m, τ m 0 = 0)
    (hmesh : ∀ m k, k < N m → τ m (k + 1) - τ m k ≤ meshWidth m)
    (T : Time) (hT : ∀ m, τ m (N m) ≤ T)
    (xs : List TimeMark) (hxs : xs.Pairwise (fun x y ↦ x.1 < y.1))
    (hmem : ∀ z ∈ xs, z ∈ Ioc 0 T ×ˢ B)
    (hμ : μ.restrict (Ioc 0 T ×ˢ B) = (xs.map Measure.dirac).sum) :
    ∀ᶠ m in atTop, ∀ k ≤ N m,
      gridTrace l Q K μ x (τ m) k =
        (xs.filter (fun z ↦ decide (z.1 ≤ τ m k))).foldl (killedMarkUpdate l Q K)
          (if x ∈ K then some x else none) := by
  obtain ⟨δ, hδ, hsep⟩ := chronological_separation xs hxs
  filter_upwards [eventually_meshWidth_lt hδ] with m hm k hk
  apply gridTrace_eq_foldl_prefix hQ hB x (τ m) (hτ m) (hτ0 m) xs
    (fun z hz ↦ (hmem z hz).1.1) (hxs.imp fun h ↦ h.le) k
  intro i hi
  have hi' := hi.trans_le hk
  exact ⟨chronological_window_length_le_one xs hsep ((hmesh m i hi').trans_lt hm),
    chronological_window_restrict xs ((hτ _ (Nat.succ_le_of_lt hi')).trans (hT _))
      hmem hμ hBm⟩

private theorem rowMarks_bounded {M : Type*} [Countable M] {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} (hK : K.Finite) :
    ∃ b : ℝ, ∀ i ∈ K, rowMarks l Q i ⊆ Icc 0 b := by
  let r (i : M) := markPrefix l (fun k ↦ -Q k k) (l i) + -Q i i
  obtain ⟨b, hb⟩ := (hK.image r).bddAbove
  refine ⟨b, fun i hi y hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  have hp := rowInterval_subset hQ i j hj
  exact ⟨(markPrefix_nonneg (l := l) (exitRate_nonneg hQ) (l i)).trans hp.1,
    hp.2.le.trans (hb ⟨i, hi, rfl⟩)⟩

private noncomputable def timeGridEnd (t : Time) (m : ℕ) : ℕ :=
  (timeGrid_spec t ∅ (by simp) m).choose

private theorem timeGridEnd_spec (t : Time) (m : ℕ) :
    let τ := timeGrid t ∅ (by simp) m
    let n := timeGridEnd t m
    τ 0 = 0 ∧ τ n = t ∧ Monotone τ ∧
      (∀ k < n, τ k < τ (k + 1) ∧ τ (k + 1) - τ k ≤ meshWidth m) :=
  let h := (timeGrid_spec t ∅ (by simp) m).choose_spec
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private noncomputable def killedTrace {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (K : Set M) (μ : Measure TimeMark) (x : M) (t : Time) : Option M :=
  stabilized none (fun m ↦
    gridTrace l Q K μ x (timeGrid t ∅ (by simp) m) (timeGridEnd t m))

private theorem measurable_killedTrace {Ω M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] [Countable M] [DiscreteMeasurableSpace M]
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (K : Set M)
    (ν : Ω → Measure TimeMark) (t : Time)
    (hm : ∀ A : Set TimeMark, MeasurableSet A → A ⊆ Iic t ×ˢ (univ : Set ℝ) →
      Measurable (fun ω ↦ ν ω A)) {x : Ω → M} (hx : Measurable x) :
    Measurable (fun ω ↦ killedTrace l Q K (ν ω) (x ω) t) := by
  apply measurable_stabilized measurable_const
  intro m
  obtain ⟨_, he, hmono, _⟩ := timeGridEnd_spec t m
  exact measurable_gridTrace hQ K ν hm hx _ _ (fun _ hk ↦ (hmono hk).trans_eq he)

private theorem killedTrace_eq_prefix {M : Type*} [Countable M] {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {μ : Measure TimeMark} {B : Set ℝ}
    (hB : ∀ i ∈ K, rowMarks l Q i ⊆ B) (hBm : MeasurableSet B) (x : M)
    {t T : Time} (ht : t ≤ T) (xs : List TimeMark) (hxs : xs.Pairwise (fun x y ↦ x.1 < y.1))
    (hmem : ∀ z ∈ xs, z ∈ Ioc 0 T ×ˢ B)
    (hμ : μ.restrict (Ioc 0 T ×ˢ B) = (xs.map Measure.dirac).sum) :
    killedTrace l Q K μ x t =
      (xs.filter (fun z ↦ decide (z.1 ≤ t))).foldl (killedMarkUpdate l Q K)
        (if x ∈ K then some x else none) := by
  apply stabilized_of_eventually_eq
  have hg (m : ℕ) := timeGridEnd_spec t m
  have H := eventually_grid_prefix hQ hB hBm x (timeGrid t ∅ (by simp)) (timeGridEnd t)
    (fun m ↦ (hg m).2.2.1) (fun m ↦ (hg m).1) (fun m k hk ↦ ((hg m).2.2.2 k hk).2)
    T (fun m ↦ (hg m).2.1.trans_le ht) xs hxs hmem hμ
  filter_upwards [H] with m hm
  simpa only [(hg m).2.1] using hm _ le_rfl

private theorem gridTrace_some_mem {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} {μ : Measure TimeMark} {x : M} {τ : ℕ → Time}
    (n : ℕ) {i : M} (hi : gridTrace l Q K μ x τ n = some i) : i ∈ K := by
  cases n with
  | zero =>
    simp only [gridTrace] at hi
    split_ifs at hi with hx
    · exact Option.some.inj hi ▸ hx
  | succ n =>
    simp only [gridTrace] at hi
    cases h : gridTrace l Q K μ x τ n with
    | none => simp [h, gridNext] at hi
    | some a => exact ((gridNext_eq_some hQ).mp (h ▸ hi)).1

private theorem gridTrace_none_mono {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    {K : Set M} {μ : Measure TimeMark} {x : M} {τ : ℕ → Time} {k n : ℕ} (hkn : k ≤ n)
    (h : gridTrace l Q K μ x τ k = none) : gridTrace l Q K μ x τ n = none := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => simp [gridTrace, ih, gridNext]

private theorem gridTrace_some_mono {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K L : Set M} (hKL : K ⊆ L) {μ : Measure TimeMark}
    {x : M} {τ : ℕ → Time} (n : ℕ) {i : M}
    (h : gridTrace l Q K μ x τ n = some i) : gridTrace l Q L μ x τ n = some i := by
  induction n generalizing i with
  | zero =>
    simp only [gridTrace] at h ⊢
    split_ifs at h with hx
    · rwa [if_pos (hKL hx)]
  | succ n ih =>
    rw [gridTrace] at h ⊢
    cases he : gridTrace l Q K μ x τ n with
    | none => simp [he, gridNext] at h
    | some j =>
      rw [he] at h
      rw [ih he]
      obtain ⟨hi, hp⟩ := (gridNext_eq_some hQ).mp h
      exact (gridNext_eq_some hQ).mpr ⟨hKL hi, hp⟩

private theorem killedTrace_prefixes {M : Type*} [Countable M] {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K : Set M} (hK : K.Finite) {w : CloudSample}
    (hw : ∀ i n, (w i).2 n ∈ unitBox i)
    (hu : Function.Injective (fun p : (ℕ × ℤ) × ℕ ↦ ((w p.1).2 p.2).1))
    (x : M) (T : Time) :
    ∃ b : ℝ, ∃ xs : List TimeMark, (∀ i ∈ K, rowMarks l Q i ⊆ Icc 0 b) ∧
      xs.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ z ∈ xs, z ∈ Ioc 0 T ×ˢ Icc 0 b) ∧
      (cloudMeasure w).restrict (Ioc 0 T ×ˢ Icc 0 b) = (xs.map Measure.dirac).sum ∧
      ∀ t ≤ T, killedTrace l Q K (cloudMeasure w) x t =
        (xs.filter (fun z ↦ decide (z.1 ≤ t))).foldl (killedMarkUpdate l Q K)
          (if x ∈ K then some x else none) := by
  obtain ⟨b, hB⟩ := rowMarks_bounded (l := l) hQ hK
  obtain ⟨xs, hs, hm, hμ⟩ := cloudMeasure_restrict_chronological hw hu T 0 b
  exact ⟨b, xs, hB, hs, hm, hμ, fun t ht ↦
    killedTrace_eq_prefix hQ hB measurableSet_Icc x ht xs hs hm hμ⟩

private theorem ae_cloud_good {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ] :
    ∀ᵐ w ∂μ.prod cloudLaw, (∀ i n, (w.2 i).2 n ∈ unitBox i) ∧
      Function.Injective (fun p : (ℕ × ℤ) × ℕ ↦ ((w.2 p.1).2 p.2).1) :=
  (measurePreserving_snd (μ := μ) (ν := cloudLaw)).quasiMeasurePreserving.ae
    (ae_cloudPoint_mem_unitBox.and ae_cloudPoint_time_injective)

private theorem measurableSpace_history_le {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [MeasurableSingletonClass M] {X : Ω → Time → M} (hX : Measurable X) (t : Time) :
    history X t ≤ (inferInstance : MeasurableSpace Ω) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨s, _, i, rfl⟩
  exact ((measurable_pi_apply s).comp hX) (measurableSet_singleton i)

private theorem tendsto_measureReal_eventually_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {E : ℕ → Set Ω}
    (hA : MeasurableSet A) (hE : ∀ n, MeasurableSet (E n))
    (h : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ E n ↔ w ∈ A) :
    Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 (P.real A)) :=
  (ENNReal.continuousAt_toReal (measure_ne_top P A)).tendsto.comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hE h)

private theorem killed_cylinder_law {Ω M J : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M] [Fintype J]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (hX : IsCTMC P X Q)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinit : ∀ i, P.real {w | X w 0 = i} = μ.real {i})
    {K : Set M} (hK : K.Finite) (T : Time) (t : J → Time) (ht : ∀ j, t j ≤ T)
    (C : J → Set M) :
    P {w | survivesThrough K (X w) T ∧ ∀ j, X w (t j) ∈ C j} =
      (μ.prod cloudLaw) {w |
        killedTrace l Q K (cloudMeasure w.2) w.1 T ≠ none ∧
        ∀ j, ∃ a ∈ C j, killedTrace l Q K (cloudMeasure w.2) w.1 (t j) = some a} := by
  let P' := μ.prod cloudLaw
  let x : M × CloudSample → M := Prod.fst
  let ν : M × CloudSample → Measure TimeMark := fun w ↦ cloudMeasure w.2
  let F := cloudFiltration M
  let Y (s : Time) (w : M × CloudSample) := killedTrace l Q K (ν w) (x w) s
  have hν : IsPoissonRandomMeasure P' ν :=
    IsPoissonRandomMeasure_comp (ν := cloudMeasure) (f := Prod.snd) (measurePreserving_snd (μ := μ) (ν := cloudLaw))
      cloudMeasure_isPoisson
  have hF : IsPoissonDriver P' ν F := cloudFiltration_isDriver μ
  have hx : Measurable[F 0] x := cloudFiltration_measurable_first 0
  have hinit' (i : M) : P.real {w | X w 0 = i} = P'.real {w | x w = i} := by
    rw [hinit i]
    exact congrArg ENNReal.toReal
      ((measurePreserving_fst (μ := μ) (ν := cloudLaw)).measure_preimage
        (measurableSet_singleton i).nullMeasurableSet).symm
  have hY (s : Time) : Measurable (Y s) :=
    measurable_killedTrace hQ K ν s (fun B hB _ ↦ hν.1 B hB) measurable_fst
  let I := K
  letI : Fintype I := hK.fintype
  let ι : I ↪ M := Function.Embedding.subtype _
  have hι : range ι = K := by simp [ι, I]
  let D := Finset.univ.image t
  have hD (s : Time) (hs : s ∈ D) : s ≤ T := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact ht j
  let τ := timeGrid T D hD
  choose N hzero hend hmono hmesh hobs using timeGrid_spec T D hD
  have hpick (m : ℕ) (j : J) : ∃ k ≤ N m, τ m k = t j :=
    hobs m (t j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  choose idx hiN hit using hpick
  let g (m k : ℕ) (i : I) : Prop := ∀ j, idx m j = k → ι i ∈ C j
  let Z (m k : ℕ) (w : M × CloudSample) := gridTrace l Q K (ν w) (x w) (τ m) k
  let E (m : ℕ) (i : I) := stateGridEvent X ι (τ m) (g m) (N m) i
  let H (m : ℕ) (i : I) := poissonStateGridEvent (Z m) ι (g m) (N m) i
  let A (m : ℕ) := ⋃ i, E m i
  let B (m : ℕ) := ⋃ i, H m i
  let Aend := {w | survivesThrough K (X w) T ∧ ∀ j, X w (t j) ∈ C j}
  let Bend := {w | Y T w ≠ none ∧ ∀ j, ∃ a ∈ C j, Y (t j) w = some a}
  have hE (m : ℕ) (i : I) : MeasurableSet (E m i) :=
    measurableSpace_history_le hX.1 T _ (measurableSet_stateGridEvent X ι _ _ _ _
      (fun k hk ↦ (hmono m hk).trans_eq (hend m)))
  have hH (m : ℕ) (i : I) : MeasurableSet (H m i) := by
    apply measurableSet_poissonStateGridEvent
    intro k hk
    exact measurable_gridTrace hQ K ν (fun A hA _ ↦ hν.1 A hA) measurable_fst _ _
      (fun r hr ↦ (hmono m (hr.trans hk)).trans_eq (hend m))
  have hAend : MeasurableSet Aend := by
    refine (measurableSpace_history_le hX.1 T _ (measurableSet_survivesThrough X K le_rfl)).inter ?_
    change MeasurableSet {w : Ω | ∀ j, X w (t j) ∈ C j}
    rw [show {w : Ω | ∀ j, X w (t j) ∈ C j} = ⋂ j, (fun w ↦ X w (t j)) ⁻¹' (C j) by ext w; simp]
    exact MeasurableSet.iInter fun j ↦ ((measurable_pi_apply (t j)).comp hX.1)
      (MeasurableSet.of_discrete : MeasurableSet (C j))
  have hBend : MeasurableSet Bend := by
    refine (hY T (measurableSet_singleton none)).compl.inter ?_
    change MeasurableSet {w : M × CloudSample | ∀ j, ∃ a ∈ C j, Y (t j) w = some a}
    rw [show {w | ∀ j, ∃ a ∈ C j, Y (t j) w = some a} =
      ⋂ j, ⋃ a : M, ⋃ (_ : a ∈ C j), (Y (t j)) ⁻¹' {some a} by ext w; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun a ↦
      MeasurableSet.iUnion fun _ ↦ hY _ (measurableSet_singleton _)
  have hAchar (m : ℕ) (w : Ω) : w ∈ A m ↔
      (∀ k ≤ N m, X w (τ m k) ∈ K) ∧ ∀ j, X w (t j) ∈ C j := by
    constructor
    · intro hw
      obtain ⟨i, _, he⟩ := mem_iUnion.mp hw
      refine ⟨fun k hk ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨k', hk', _⟩ := he k hk
        rw [hk']
        exact k'.2
      · obtain ⟨i', hi', hg⟩ := he (idx m j) (hiN m j)
        rw [← hit m j, hi']
        exact hg j rfl
    · rintro ⟨hs, hc⟩
      refine mem_iUnion.mpr ⟨⟨_, hs _ le_rfl⟩, rfl, fun k hk ↦ ?_⟩
      refine ⟨⟨_, hs k hk⟩, rfl, fun j hj ↦ ?_⟩
      change X w (τ m k) ∈ C j
      simpa only [← hj, hit m j] using hc j
  have hBchar (m : ℕ) (w : M × CloudSample) : w ∈ B m ↔
      Z m (N m) w ≠ none ∧ ∀ j, ∃ a ∈ C j, Z m (idx m j) w = some a := by
    constructor
    · intro hw
      obtain ⟨i, hi, he⟩ := mem_iUnion.mp hw
      refine ⟨by simp [hi], fun j ↦ ?_⟩
      obtain ⟨i', hi', hg⟩ := he (idx m j) (hiN m j)
      exact ⟨_, hg j rfl, hi'⟩
    · rintro ⟨hs, hc⟩
      have hk (k : ℕ) (hkn : k ≤ N m) : ∃ a : I, Z m k w = some (ι a) := by
        cases he : Z m k w with
        | none => exact (hs (gridTrace_none_mono hkn he)).elim
        | some a => exact ⟨⟨a, gridTrace_some_mem hQ k he⟩, rfl⟩
      obtain ⟨i, hi⟩ := hk _ le_rfl
      refine mem_iUnion.mpr ⟨i, hi, fun k hkn ↦ ?_⟩
      obtain ⟨a, ha⟩ := hk k hkn
      refine ⟨a, ha, fun j hj ↦ ?_⟩
      obtain ⟨b, hb, hb'⟩ := hc j
      rw [hj, ha] at hb'
      exact Option.some.inj hb' ▸ hb
  have hlimA : Tendsto (fun m ↦ P.real (A m)) atTop (𝓝 (P.real Aend)) := by
    refine tendsto_measureReal_eventually_iff hAend
      (fun m ↦ MeasurableSet.iUnion (hE m)) ?_
    filter_upwards [hX.2.1] with w hw
    obtain ⟨left, hl⟩ := hw
    have hcov (s r : Time) (hsr : s < r) (hr : r ≤ T) :
        ∀ᶠ m in atTop, ∃ k ≤ N m, τ m k ∈ Ico s r := by
      filter_upwards [eventually_meshWidth_lt (tsub_pos_of_lt hsr)] with m hm
      exact mesh_covers hsr (hr.trans_eq (hend m).symm) (hzero m)
        (fun k hk ↦ (hmesh m k hk).2.trans_lt hm)
    filter_upwards [eventually_grid_survival hl T N τ hend
      (fun m k hk ↦ (hmono m hk).trans_eq (hend m)) hcov] with m hm
    exact (hAchar m w).trans (and_congr_left' hm)
  have hlimB : Tendsto (fun m ↦ P'.real (B m)) atTop (𝓝 (P'.real Bend)) := by
    refine tendsto_measureReal_eventually_iff hBend
      (fun m ↦ MeasurableSet.iUnion (hH m)) ?_
    filter_upwards [ae_cloud_good μ] with w hw
    obtain ⟨b, hb⟩ := rowMarks_bounded (l := l) hQ hK
    obtain ⟨xs, hs, hm, hμ⟩ := cloudMeasure_restrict_chronological hw.1 hw.2 T 0 b
    filter_upwards [eventually_grid_prefix hQ hb measurableSet_Icc (x w) τ N hmono hzero
      (fun m k hk ↦ (hmesh m k hk).2) T (fun m ↦ (hend m).le) xs hs hm hμ] with m hm'
    have he (k : ℕ) (hk : k ≤ N m) : Z m k w = Y (τ m k) w :=
      (hm' k hk).trans (killedTrace_eq_prefix hQ hb measurableSet_Icc (x w)
        ((hmono m hk).trans_eq (hend m)) xs hs hm hμ).symm
    have he' (j : J) : Z m (idx m j) w = Y (t j) w :=
      (he _ (hiN m j)).trans (congrArg (fun s ↦ Y s w) (hit m j))
    change w ∈ B m ↔ Y T w ≠ none ∧ ∀ j, ∃ a ∈ C j, Y (t j) w = some a
    rw [hBchar, he _ le_rfl, show τ m (N m) = T from hend m]
    simp only [he']
  have hab (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m in atTop, |P.real (A m) - P'.real (B m)| ≤ ε * (T : ℝ) := by
    obtain ⟨δ, hδ, hcmp⟩ := poisson_CTMC_grid_comparison hQ hX hν hF hx hinit' ι hε
    filter_upwards [eventually_meshWidth_lt (show 0 < Real.toNNReal δ by positivity)] with m hm
    have he := hcmp (τ m) (N m) (g m) (hzero m) (hmono m) (fun k hk ↦
      ⟨(hmesh m k hk).1, by
        have ht' := (hmesh m k hk).2.trans_lt hm
        exact (NNReal.coe_lt_coe.mpr ht').trans_le (by simp [hδ.le])⟩)
    rw [hι] at he
    have ha : P.real (A m) = ∑ i, P.real (E m i) :=
      measureReal_iUnion_fintype (fun i j hij ↦ Set.disjoint_left.mpr
        fun _ hi hj ↦ hij (ι.injective (hi.1.symm.trans hj.1))) (hE m)
    have hb : P'.real (B m) = ∑ i, P'.real (H m i) :=
      measureReal_iUnion_fintype (fun i j hij ↦ Set.disjoint_left.mpr
        fun _ hi hj ↦ hij (ι.injective (Option.some.inj (hi.1.symm.trans hj.1)))) (hH m)
    have hsum : ∑ k ∈ Finset.range (N m), ((τ m (k + 1) - τ m k : Time) : ℝ) = T := by
      calc
        _ = ∑ k ∈ Finset.range (N m), ((τ m (k + 1) : ℝ) - (τ m k : ℝ)) :=
          Finset.sum_congr rfl (fun k _ ↦ NNReal.coe_sub (hmono m (Nat.le_succ k)))
        _ = _ := by
          rw [Finset.sum_range_sub (fun k ↦ (τ m k : ℝ)), show τ m (N m) = T from hend m,
            show τ m 0 = 0 from hzero m, NNReal.coe_zero, sub_zero]
    rw [ha, hb, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum ▸ he)
  have hz (ε : ℝ) (hε : 0 < ε) : |P.real Aend - P'.real Bend| ≤ ε * (T : ℝ) :=
    le_of_tendsto ((hlimA.sub hlimB).abs) (hab ε hε)
  have hz' : |P.real Aend - P'.real Bend| ≤ 0 := by
    have hc : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * (T : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (T : ℝ)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hc (fun m ↦ hz _ (by positivity))
  have hreal := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz' (abs_nonneg _)))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P' _)).mp hreal

private theorem killedTrace_some_eventually {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    {K : Set M} {μ : Measure TimeMark} {x : M} {t : Time} {i : M}
    (h : killedTrace l Q K μ x t = some i) :
    ∀ᶠ m in atTop, gridTrace l Q K μ x (timeGrid t ∅ (by simp) m) (timeGridEnd t m) = some i := by
  unfold killedTrace stabilized at h
  split_ifs at h with he
  exact h ▸ he.choose_spec

private theorem killedTrace_some_mono {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) {K L : Set M} (hKL : K ⊆ L)
    {μ : Measure TimeMark} {x : M} {t : Time} {i : M}
    (h : killedTrace l Q K μ x t = some i) : killedTrace l Q L μ x t = some i := by
  apply stabilized_of_eventually_eq
  filter_upwards [killedTrace_some_eventually h] with m hm
  exact gridTrace_some_mono hQ hKL _ hm

private theorem foldl_killed_none {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ} {K : Set M}
    (xs : List TimeMark) :
    xs.foldl (killedMarkUpdate l Q K) none = none := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simpa only [List.foldl_cons, killedMarkUpdate, Option.bind_none] using ih

private theorem foldl_killed_some {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ} {K : Set M}
    (xs : List TimeMark) (x : M) {i : M}
    (h : xs.foldl (killedMarkUpdate l Q K) (some x) = some i) :
    xs.foldl (fun a z ↦ markUpdate l Q a z.2) x = i := by
  induction xs generalizing x with
  | nil => exact Option.some.inj h
  | cons z xs ih =>
    simp only [List.foldl_cons, killedMarkUpdate, Option.bind_some] at h
    split_ifs at h with hmem
    · exact ih _ h
    · rw [foldl_killed_none] at h
      contradiction

private theorem fold_prefix_some {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ} {K : Set M}
    {xs : List TimeMark} (hs : xs.Pairwise (fun a b ↦ a.1 < b.1)) {x : M} {T : Time}
    (hT : ((xs.filter (fun z ↦ decide (z.1 ≤ T))).foldl (killedMarkUpdate l Q K)
      (if x ∈ K then some x else none)) ≠ none) :
    ∀ t ≤ T, ∃ i, (xs.filter (fun z ↦ decide (z.1 ≤ t))).foldl (killedMarkUpdate l Q K)
      (if x ∈ K then some x else none) = some i := by
  intro t ht
  cases h : (xs.filter (fun z ↦ decide (z.1 ≤ t))).foldl (killedMarkUpdate l Q K)
      (if x ∈ K then some x else none) with
  | some i => exact ⟨i, rfl⟩
  | none =>
    exfalso
    apply hT
    rw [filter_time_split xs (hs.imp fun h ↦ h.le) ht, List.foldl_append, h, foldl_killed_none]

private def cutoff {M : Type*} (l : M ↪ ℕ) (n : ℕ) : Set M := {i | l i < n}

private theorem cutoff_finite {M : Type*} (l : M ↪ ℕ) (n : ℕ) : (cutoff l n).Finite :=
  (finite_lt_nat n).preimage l.injective.injOn

private theorem cutoff_mono {M : Type*} (l : M ↪ ℕ) : Monotone (cutoff l) :=
  fun _ _ hab _ hi ↦ lt_of_lt_of_le hi hab

private noncomputable def cloudY {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (w : M × CloudSample) (t : Time) : M :=
  stabilized w.1 (fun n ↦ (killedTrace l Q (cutoff l n) (cloudMeasure w.2) w.1 t).getD w.1)

private theorem cloudY_eq_of_some {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (w : M × CloudSample) (t : Time) {n : ℕ} {i : M}
    (h : killedTrace l Q (cutoff l n) (cloudMeasure w.2) w.1 t = some i) :
    cloudY l Q w t = i := by
  apply stabilized_of_eventually_eq
  refine eventually_atTop.2 ⟨n, fun m hm ↦ ?_⟩
  rw [killedTrace_some_mono hQ (cutoff_mono l hm) h]
  rfl

private theorem cloudY_adapted {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) :
    Adapted (cloudFiltration M) (fun t w ↦ cloudY l Q w t) := by
  intro t
  let m := cloudFiltration M t
  change Measurable[m] (fun w ↦ cloudY l Q w t)
  letI : MeasurableSpace (M × CloudSample) := m
  have hx : Measurable (Prod.fst : M × CloudSample → M) :=
    cloudFiltration_measurable_first t
  apply measurable_stabilized hx
  intro n
  exact (measurable_of_countable (fun p : Option M × M ↦ p.1.getD p.2)).comp
    ((measurable_killedTrace hQ (cutoff l n) _ t
      (fun _ hB hBt ↦ cloudFiltration_measurable_count t hB hBt) hx).prodMk hx)

private theorem measurable_cloudY {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) : Measurable (cloudY l Q) :=
  measurable_pi_iff.mpr fun t ↦ (cloudY_adapted hQ t).mono ((cloudFiltration M).le t) le_rfl

private theorem eventually_cutoff_survive {M : Type*} {l : M ↪ ℕ} {x left : Time → M}
    (hx : HasJumpPath x left) (T : Time) :
    ∀ᶠ n in atTop, survivesThrough (cutoff l n) x T := by
  obtain ⟨b, hb⟩ := ((finite_image_timeInterval hx T).image l).bddAbove
  refine eventually_atTop.2 ⟨b + 1, fun n hn ↦ (survivesThrough_iff hx T).mpr fun s hs ↦ ?_⟩
  exact (Nat.lt_succ_of_le (hb ⟨x s, ⟨s, ⟨zero_le, hs⟩, rfl⟩, rfl⟩)).trans_le hn

private theorem ae_killedTrace_survives {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (hX : IsCTMC P X Q)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinit : ∀ i, P.real {w | X w 0 = i} = μ.real {i}) (T : Time) :
    ∀ᵐ w ∂μ.prod cloudLaw, ∃ n, killedTrace l Q (cutoff l n) (cloudMeasure w.2) w.1 T ≠ none := by
  let A (n : ℕ) := {w | survivesThrough (cutoff l n) (X w) T}
  let B (n : ℕ) := {w : M × CloudSample |
    killedTrace l Q (cutoff l n) (cloudMeasure w.2) w.1 T ≠ none}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSpace_history_le hX.1 T _ (measurableSet_survivesThrough X _ le_rfl)
  have hB (n : ℕ) : MeasurableSet (B n) :=
    ((measurable_killedTrace hQ (cutoff l n) (cloudMeasure ∘ Prod.snd) T
      (fun _ hC _ ↦ (measurable_cloudMeasure_apply hC).comp measurable_snd)
      measurable_fst) (measurableSet_singleton none)).compl
  have hprob (n : ℕ) : P (A n) = (μ.prod cloudLaw) (B n) := by
    simpa [A, B] using killed_cylinder_law hQ hX hinit (cutoff_finite l n) T
      (fun j : Fin 0 ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  have hlim : Tendsto (fun n ↦ P (A n)) atTop (𝓝 1) := by
    simpa only [measure_univ] using
      (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
        MeasurableSet.univ hA (hX.2.1.mono fun w ⟨left, hl⟩ ↦ by
          simpa [A] using eventually_cutoff_survive (l := l) hl T))
  have hU : (μ.prod cloudLaw) (⋃ n, B n) = 1 := by
    refine le_antisymm (prob_le_one) (le_of_tendsto' hlim fun n ↦ ?_)
    rw [hprob]
    exact measure_mono (subset_iUnion B n)
  have he : ∀ᵐ w ∂μ.prod cloudLaw, w ∈ ⋃ n, B n :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hB)).2 hU
  filter_upwards [he] with w hw
  exact mem_iUnion.mp hw

private theorem cloudY_cylinder_law {Ω M J : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M] [Fintype J]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (hX : IsCTMC P X Q)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinit : ∀ i, P.real {w | X w 0 = i} = μ.real {i})
    (T : Time) (t : J → Time) (ht : ∀ j, t j ≤ T) (C : J → Set M) :
    P {w | ∀ j, X w (t j) ∈ C j} = (μ.prod cloudLaw) {w | ∀ j, cloudY l Q w (t j) ∈ C j} := by
  let A (n : ℕ) := {w | survivesThrough (cutoff l n) (X w) T ∧ ∀ j, X w (t j) ∈ C j}
  let Z (n : ℕ) (s : Time) (w : M × CloudSample) :=
    killedTrace l Q (cutoff l n) (cloudMeasure w.2) w.1 s
  let B (n : ℕ) := {w | Z n T w ≠ none ∧ ∀ j, ∃ a ∈ C j, Z n (t j) w = some a}
  let Aend := {w | ∀ j, X w (t j) ∈ C j}
  let Bend := {w | ∀ j, cloudY l Q w (t j) ∈ C j}
  have hAend : MeasurableSet Aend := by
    rw [show Aend = ⋂ j, (fun w ↦ X w (t j)) ⁻¹' (C j) by ext w; simp [Aend]]
    exact MeasurableSet.iInter fun j ↦ ((measurable_pi_apply (t j)).comp hX.1)
      (MeasurableSet.of_discrete : MeasurableSet (C j))
  have hBend : MeasurableSet Bend := by
    rw [show Bend = ⋂ j, (fun w ↦ cloudY l Q w (t j)) ⁻¹' (C j) by ext w; simp [Bend]]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_pi_apply (t j)).comp (measurable_cloudY (l := l) hQ))
        (MeasurableSet.of_discrete : MeasurableSet (C j))
  have hZ (n : ℕ) (s : Time) : Measurable (Z n s) :=
    measurable_killedTrace hQ _ (cloudMeasure ∘ Prod.snd) s
      (fun _ hC _ ↦ (measurable_cloudMeasure_apply hC).comp measurable_snd) measurable_fst
  have hlimA : Tendsto (fun n ↦ P (A n)) atTop (𝓝 (P Aend)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hAend
      (fun n ↦ (measurableSpace_history_le hX.1 T _
        (measurableSet_survivesThrough X _ le_rfl)).inter hAend) ?_
    filter_upwards [hX.2.1] with w ⟨left, hl⟩
    filter_upwards [eventually_cutoff_survive (l := l) hl T] with n hn
    simp [A, Aend, hn]
  have hlimB : Tendsto (fun n ↦ (μ.prod cloudLaw) (B n)) atTop (𝓝 ((μ.prod cloudLaw) Bend)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hBend ?_ ?_
    · intro n
      refine ((hZ n T) (measurableSet_singleton none)).compl.inter ?_
      change MeasurableSet {w : M × CloudSample | ∀ j, ∃ a ∈ C j, Z n (t j) w = some a}
      rw [show {w | ∀ j, ∃ a ∈ C j, Z n (t j) w = some a} =
        ⋂ j, ⋃ a : M, ⋃ (_ : a ∈ C j), (Z n (t j)) ⁻¹' {some a} by ext w; simp]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun a ↦
        MeasurableSet.iUnion fun _ ↦ hZ _ _ (measurableSet_singleton _)
    · filter_upwards [ae_cloud_good μ, ae_killedTrace_survives (l := l) hQ hX hinit T] with w hw ⟨n, hn⟩
      obtain ⟨b, xs, _, hs, _, _, hpre⟩ :=
        killedTrace_prefixes (l := l) hQ (cutoff_finite l n) hw.1 hw.2 w.1 T
      rw [hpre T le_rfl] at hn
      have hex (s : Time) (h : s ≤ T) : ∃ a, Z n s w = some a := by
        simp only [Z, hpre s h]
        exact fold_prefix_some hs hn s h
      refine eventually_atTop.2 ⟨n, fun m hm ↦ ?_⟩
      have he (s : Time) (h : s ≤ T) : Z m s w = some (cloudY l Q w s) := by
        obtain ⟨a, ha⟩ := hex s h
        exact (killedTrace_some_mono hQ (cutoff_mono l hm) ha).trans
          (congrArg some (cloudY_eq_of_some hQ w s ha).symm)
      have hj (j : J) := he (t j) (ht j)
      change (Z m T w ≠ none ∧ ∀ j, ∃ a ∈ C j, Z m (t j) w = some a) ↔
        ∀ j, cloudY l Q w (t j) ∈ C j
      simp [he T le_rfl, hj]
  exact tendsto_nhds_unique hlimA (hlimB.congr fun n ↦
    (killed_cylinder_law hQ hX hinit (cutoff_finite l n) T t ht C).symm)

private theorem cloudY_law {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (hX : IsCTMC P X Q)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinit : ∀ i, P.real {w | X w 0 = i} = μ.real {i}) :
    (μ.prod cloudLaw).map (cloudY l Q) = P.map X := by
  let C := squareCylinders (fun _ : Time ↦ {s : Set M | MeasurableSet s})
  have hm := measurable_cloudY (l := l) hQ
  letI : IsProbabilityMeasure ((μ.prod cloudLaw).map (cloudY l Q)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ univ)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ hA _ hB _ ↦ MeasurableSet.inter hA hB)
      (fun _ ↦ MeasurableSet.univ))
    (Set.iUnion_const _)
    (fun _ ↦ ⟨∅, fun _ ↦ univ, by simp, by simp⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  rintro _ ⟨D, c, hc, rfl⟩
  have hD : MeasurableSet ((D : Set Time).pi c) := MeasurableSet.pi D.countable_toSet
    (fun s _ ↦ hc s (mem_univ _))
  rw [Measure.map_apply hm hD, Measure.map_apply hX.1 hD]
  let T := D.sup id
  have ht (s : D) : (s : Time) ≤ T := Finset.le_sup (f := id) s.2
  simpa [preimage, Set.mem_pi] using
    (cloudY_cylinder_law hQ hX hinit T (fun s : D ↦ (s : Time)) ht (fun s ↦ c s)).symm

private theorem foldl_killed_mem {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ} {K : Set M}
    (xs : List TimeMark) (state : Option M) (hstate : ∀ i, state = some i → i ∈ K)
    {i : M} (hi : xs.foldl (killedMarkUpdate l Q K) state = some i) : i ∈ K := by
  induction xs generalizing state with
  | nil => exact hstate i hi
  | cons z xs ih =>
    apply ih _ _ hi
    intro a ha
    cases state with
    | none => simp [killedMarkUpdate] at ha
    | some b =>
      simp only [killedMarkUpdate, Option.bind_some] at ha
      split_ifs at ha with h
      exact Option.some.inj ha ▸ h

private theorem cloudY_fold_on_survival {M : Type*} [Countable M]
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (w : M × CloudSample)
    (hw : ∀ i n, (w.2 i).2 n ∈ unitBox i)
    (hu : Function.Injective (fun p : (ℕ × ℤ) × ℕ ↦ ((w.2 p.1).2 p.2).1))
    (T : Time) (n : ℕ) (hT : killedTrace l Q (cutoff l n) (cloudMeasure w.2) w.1 T ≠ none) :
    ∃ b : ℝ, ∃ xs : List TimeMark, (∀ i ∈ cutoff l n, rowMarks l Q i ⊆ Icc 0 b) ∧
      xs.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ z ∈ xs, z ∈ Ioc 0 T ×ˢ Icc 0 b) ∧
      (cloudMeasure w.2).restrict (Ioc 0 T ×ˢ Icc 0 b) = (xs.map Measure.dirac).sum ∧
      ∀ t ≤ T, cloudY l Q w t ∈ cutoff l n ∧ cloudY l Q w t =
        (xs.filter (fun z ↦ decide (z.1 ≤ t))).foldl (fun i z ↦ markUpdate l Q i z.2) w.1 := by
  obtain ⟨b, xs, hB, hs, hm, hμ, hp⟩ :=
    killedTrace_prefixes hQ (cutoff_finite l n) hw hu w.1 T
  rw [hp T le_rfl] at hT
  have hx : w.1 ∈ cutoff l n := by
    by_contra h
    simp [h, foldl_killed_none] at hT
  refine ⟨b, xs, hB, hs, hm, hμ, fun t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := fold_prefix_some hs hT t ht
  have he := cloudY_eq_of_some hQ w t ((hp t ht).trans hi)
  rw [if_pos hx] at hi
  exact ⟨he ▸ foldl_killed_mem _ _ (fun j hj ↦ Option.some.inj hj ▸ hx) hi,
    he.trans (foldl_killed_some _ _ hi).symm⟩

private theorem finite_time_gaps (xs : List TimeMark) (t : Time) :
    ∃ ε : Time, 0 < ε ∧ ∀ z ∈ xs,
      (z.1 < t → ε ≤ t - z.1) ∧ (t < z.1 → ε ≤ z.1 - t) := by
  induction xs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons z xs ih =>
    obtain ⟨ε, hε, h⟩ := ih
    let e := if z.1 < t then t - z.1 else if t < z.1 then z.1 - t else 1
    have he : 0 < e := by
      dsimp only [e]
      split_ifs with h₁ h₂
      · exact tsub_pos_of_lt h₁
      · exact tsub_pos_of_lt h₂
      · exact zero_lt_one
    refine ⟨min ε e, lt_min hε he, fun a ha ↦ ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨fun hz ↦ (min_le_right _ _).trans (by simp [e, hz]),
        fun hz ↦ (min_le_right _ _).trans (by simp [e, not_lt_of_ge hz.le, hz])⟩
    · exact ⟨fun hz ↦ (min_le_left _ _).trans ((h a ha).1 hz),
        fun hz ↦ (min_le_left _ _).trans ((h a ha).2 hz)⟩

private theorem filter_time_right_local (xs : List TimeMark) (t : Time) :
    ∃ ε : Time, 0 < ε ∧ ∀ s ∈ Ico t (t + ε),
      xs.filter (fun z ↦ decide (z.1 ≤ s)) = xs.filter (fun z ↦ decide (z.1 ≤ t)) := by
  obtain ⟨ε, hε, h⟩ := finite_time_gaps xs t
  refine ⟨ε, hε, fun s hs ↦ List.filter_congr fun z hz ↦ ?_⟩
  have he : z.1 ≤ s ↔ z.1 ≤ t := by
    refine ⟨fun hzs ↦ le_of_not_gt fun htz ↦ ?_, fun hzt ↦ hzt.trans hs.1⟩
    have hh : t + ε ≤ z.1 := by
      rw [← add_tsub_cancel_of_le htz.le]
      exact add_le_add_right ((h z hz).2 htz) _
    exact (not_le_of_gt (hs.2.trans_le hh)) hzs
  simp [he]

private theorem filter_time_left_local (xs : List TimeMark) (t : Time) :
    ∃ ε : Time, 0 < ε ∧ ∀ s ∈ Ioo (t - ε) t,
      xs.filter (fun z ↦ decide (z.1 ≤ s)) = xs.filter (fun z ↦ decide (z.1 < t)) := by
  obtain ⟨ε, hε, h⟩ := finite_time_gaps xs t
  refine ⟨ε, hε, fun s hs ↦ List.filter_congr fun z hz ↦ ?_⟩
  have he : z.1 ≤ s ↔ z.1 < t := by
    refine ⟨fun hzs ↦ hzs.trans_lt hs.2, fun hzt ↦ ?_⟩
    have hh : z.1 ≤ t - ε := by
      apply le_tsub_of_add_le_right
      calc
        z.1 + ε ≤ z.1 + (t - z.1) := add_le_add_right ((h z hz).1 hzt) _
        _ = t := add_tsub_cancel_of_le hzt.le
    exact hh.trans hs.1.le
  simp [he]

private noncomputable def cloudYLeft {M : Type*} (l : M ↪ ℕ) (Q : M → M → ℝ)
    (w : M × CloudSample) (t : Time) : M :=
  stabilized (cloudY l Q w t) (fun m ↦ cloudY l Q w (t - meshWidth m))

private theorem cloudYLeft_of_left_const {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    {w : M × CloudSample} {t : Time} (ht : 0 < t) {ε : Time} (hε : 0 < ε) {i : M}
    (h : ∀ s ∈ Ioo (t - ε) t, cloudY l Q w s = i) : cloudYLeft l Q w t = i := by
  apply stabilized_of_eventually_eq
  filter_upwards [eventually_meshWidth_lt (lt_min ht hε)] with m hm
  have h1 : t - ε ≤ t - min t ε := tsub_le_tsub_left (min_le_right _ _) _
  exact h _ ⟨h1.trans_lt (tsub_lt_tsub_left_of_le (min_le_left _ _) hm),
    tsub_lt_self ht (meshWidth_pos m)⟩

private theorem cloudYLeft_eq_prefix {M : Type*}
    {l : M ↪ ℕ} {Q : M → M → ℝ} {w : M × CloudSample} {T : Time} (xs : List TimeMark)
    (hY : ∀ s ≤ T, cloudY l Q w s =
        (xs.filter (fun z ↦ decide (z.1 ≤ s))).foldl (fun i z ↦ markUpdate l Q i z.2) w.1)
    {t : Time} (ht : 0 < t) (htT : t ≤ T) :
    cloudYLeft l Q w t =
      (xs.filter (fun z ↦ decide (z.1 < t))).foldl (fun i z ↦ markUpdate l Q i z.2) w.1 := by
  obtain ⟨ε, hε, h⟩ := filter_time_left_local xs t
  apply cloudYLeft_of_left_const ht hε
  intro s hs
  rw [hY s (hs.2.le.trans htT), h s hs]

private theorem integral_diracList {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (xs : List A) (f : A → ℝ) :
    Integrable f ((xs.map Measure.dirac).sum : Measure A) ∧
      (∫ z, f z ∂((xs.map Measure.dirac).sum : Measure A)) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have hd : Integrable f (Measure.dirac z) := integrable_dirac (by simp)
    simpa only [List.map_cons, List.sum_cons, integral_add_measure hd ih.1, integral_dirac, ih.2]
      using And.intro (hd.add_measure ih.1) (rfl : f z + (xs.map f).sum = _)

private theorem foldl_jumpSize_sum {M : Type*} {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (xs : List TimeMark) (hs : xs.Pairwise (fun a b ↦ a.1 < b.1))
    (x : M) (left : Time → M)
    (hleft : ∀ z ∈ xs, left z.1 =
      (xs.filter (fun a ↦ decide (a.1 < z.1))).foldl (fun i a ↦ markUpdate l Q i a.2) x) :
    (l (xs.foldl (fun i a ↦ markUpdate l Q i a.2) x) : ℝ) - l x =
      (xs.map fun z ↦ jumpSize l Q (left z.1) z.2).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hnil : xs.filter (fun a ↦ decide (a.1 < z.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha hl
      exact (not_lt_of_ge (hhead a ha).le) (of_decide_eq_true hl)
    have hleftz : left z.1 = x := by
      simpa [hnil] using hleft z (by simp)
    have hleft' (a : TimeMark) (ha : a ∈ xs) :
        left a.1 = (xs.filter (fun b ↦ decide (b.1 < a.1))).foldl
          (fun i b ↦ markUpdate l Q i b.2) (markUpdate l Q x z.2) := by
      simpa [hhead a ha] using hleft a (List.mem_cons_of_mem _ ha)
    have he := ih htail (markUpdate l Q x z.2) hleft'
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hleftz]
    rw [← label_markUpdate_sub hQ x z.2, ← he]
    ring

private theorem cloudY_pathwise {M : Type*} [Countable M] {l : M ↪ ℕ} {Q : M → M → ℝ}
    (hQ : IsRateMatrix Q) (w : M × CloudSample)
    (hw : ∀ i n, (w.2 i).2 n ∈ unitBox i)
    (hu : Function.Injective (fun p : (ℕ × ℤ) × ℕ ↦ ((w.2 p.1).2 p.2).1))
    (hgood : ∀ N : ℕ, ∃ n, killedTrace l Q (cutoff l n) (cloudMeasure w.2) w.1 N ≠ none) :
    HasJumpPath (cloudY l Q w) (cloudYLeft l Q w) ∧
    ∀ t : Time,
      let f : TimeMark → ℝ := fun z ↦ jumpSize l Q (cloudYLeft l Q w z.1) z.2
      let μ := (cloudMeasure w.2).restrict (Ioc 0 t ×ˢ (univ : Set ℝ))
      Integrable f μ ∧ (l (cloudY l Q w t) : ℝ) - l (cloudY l Q w 0) = ∫ z, f z ∂μ := by
  have hloc (t : Time) : ∃ (T : Time) (n : ℕ) (b : ℝ) (xs : List TimeMark), t < T ∧
      (∀ i ∈ cutoff l n, rowMarks l Q i ⊆ Icc 0 b) ∧
      xs.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ z ∈ xs, z ∈ Ioc 0 T ×ˢ Icc 0 b) ∧
      (cloudMeasure w.2).restrict (Ioc 0 T ×ˢ Icc 0 b) = (xs.map Measure.dirac).sum ∧
      ∀ s ≤ T, cloudY l Q w s ∈ cutoff l n ∧ cloudY l Q w s =
        (xs.filter (fun z ↦ decide (z.1 ≤ s))).foldl (fun i z ↦ markUpdate l Q i z.2) w.1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨n, hn⟩ := hgood N
    obtain ⟨b, xs, hB, hs, hm, hμ, hY⟩ := cloudY_fold_on_survival hQ w hw hu N n hn
    exact ⟨N, n, b, xs, hN, hB, hs, hm, hμ, hY⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t
    obtain ⟨T, _, _, xs, hT, _, _, _, _, hY⟩ := hloc t
    obtain ⟨ε, hε, he⟩ := filter_time_right_local xs t
    refine ⟨min ε (T - t), lt_min hε (tsub_pos_of_lt hT), fun s hs ↦ ?_⟩
    have hsT : s ≤ T := hs.2.le.trans ((add_le_add_right (min_le_right _ _) _).trans_eq
      (add_tsub_cancel_of_le hT.le))
    rw [(hY s hsT).2, (hY t hT.le).2, he s ⟨hs.1,
      hs.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩]
  · intro t ht
    obtain ⟨T, _, _, xs, hT, _, _, _, _, hY⟩ := hloc t
    obtain ⟨ε, hε, he⟩ := filter_time_left_local xs t
    have hleft := cloudYLeft_eq_prefix xs (fun s hs ↦ (hY s hs).2) ht hT.le
    exact ⟨ε, hε, fun s hs ↦ by rw [(hY s (hs.2.le.trans hT.le)).2, he s hs, hleft]⟩
  · intro t
    dsimp only
    obtain ⟨T, n, b, xs, hT, hB, hs, hm, hμ, hY⟩ := hloc t
    let f : TimeMark → ℝ := fun z ↦ jumpSize l Q (cloudYLeft l Q w z.1) z.2
    let μ := (cloudMeasure w.2).restrict (Ioc 0 t ×ˢ (univ : Set ℝ))
    let A := Ioc 0 t ×ˢ Icc (0 : ℝ) b
    have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Icc
    have hμA : μ.restrict A = (cloudMeasure w.2).restrict A := by
      apply Measure.restrict_restrict_of_subset
      exact Set.prod_mono Subset.rfl (subset_univ _)
    let zs := xs.filter (fun z ↦ decide (z.1 ≤ t))
    have hz (z : TimeMark) (hz : z ∈ zs) : z ∈ xs ∧ z.1 ≤ t :=
      let h := List.mem_filter.mp hz
      ⟨h.1, of_decide_eq_true h.2⟩
    have hμzs : μ.restrict A = (zs.map Measure.dirac).sum := by
      rw [hμA, chronological_window_restrict xs hT.le hm hμ measurableSet_Icc]
      congr 2
      apply List.filter_congr
      intro z hz
      simp [Set.mem_Ioc, (hm z hz).1.1]
    have hleftmem (s : Time) (hs : 0 < s) (hst : s ≤ t) : cloudYLeft l Q w s ∈ cutoff l n := by
      obtain ⟨ε, hε, he⟩ := filter_time_left_local xs s
      obtain ⟨r, hr₁, hr₂⟩ := exists_between (tsub_lt_self hs hε)
      have hleft := cloudYLeft_eq_prefix xs (fun s hs ↦ (hY s hs).2) hs (hst.trans hT.le)
      have hrT := hr₂.le.trans (hst.trans hT.le)
      rw [← he r ⟨hr₁, hr₂⟩, ← (hY r hrT).2] at hleft
      exact hleft ▸ (hY r hrT).1
    have hzero : f =ᵐ[μ] A.indicator f := by
      filter_upwards [ae_restrict_mem (μ := cloudMeasure w.2)
        (measurableSet_Ioc.prod MeasurableSet.univ :
          MeasurableSet (Ioc (0 : Time) t ×ˢ (univ : Set ℝ)))] with z hz
      by_cases hza : z ∈ A
      · simp [hza]
      · rw [indicator_of_notMem hza]
        have hn : z.2 ∉ Icc (0 : ℝ) b := fun ha ↦ hza ⟨hz.1, ha⟩
        exact jumpSize_off_markIntervals (fun j hj ↦
          hn (hB _ (hleftmem z.1 hz.1.1 hz.1.2) (mem_iUnion.mpr ⟨j, hj⟩)))
    obtain ⟨hint, hsum⟩ := integral_diracList zs f
    have hy0 : cloudY l Q w 0 = w.1 := by
      rw [(hY 0 zero_le).2]
      have hnil : xs.filter (fun z ↦ decide (z.1 ≤ (0 : Time))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz he
        exact (not_le_of_gt (hm z hz).1.1) (of_decide_eq_true he)
      rw [hnil]
      rfl
    have hleft (z : TimeMark) (hmz : z ∈ zs) :
        cloudYLeft l Q w z.1 = (zs.filter (fun a ↦ decide (a.1 < z.1))).foldl
          (fun i a ↦ markUpdate l Q i a.2) w.1 := by
      rw [cloudYLeft_eq_prefix xs (fun s hs ↦ (hY s hs).2)
        (hm z (hz z hmz).1).1.1 ((hz z hmz).2.trans hT.le)]
      congr 1
      unfold zs
      rw [List.filter_filter]
      apply List.filter_congr
      intro a ha
      by_cases haz : a.1 < z.1
      · simp [haz, haz.le.trans (hz z hmz).2]
      · simp [haz]
    change Integrable f μ ∧ (l (cloudY l Q w t) : ℝ) - l (cloudY l Q w 0) = ∫ z, f z ∂μ
    have hintA : Integrable f (μ.restrict A) := by rwa [hμzs]
    refine ⟨(integrable_congr hzero).mpr ((integrable_indicator_iff hA).mpr hintA), ?_⟩
    rw [integral_congr_ae hzero, integral_indicator hA, hμzs, hsum, hy0, (hY t hT.le).2]
    exact foldl_jumpSize_sum hQ zs (hs.sublist List.filter_sublist) _ _ hleft

private theorem cloudY_satisfiesEquation {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Time → M}
    {l : M ↪ ℕ} {Q : M → M → ℝ} (hQ : IsRateMatrix Q) (hX : IsCTMC P X Q)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinit : ∀ i, P.real {w | X w 0 = i} = μ.real {i}) :
    SatisfiesEquation (μ.prod cloudLaw) l Q (cloudY l Q) (cloudMeasure ∘ Prod.snd) := by
  filter_upwards [ae_cloud_good μ, ae_all_iff.mpr
    (fun N : ℕ ↦ ae_killedTrace_survives (l := l) hQ hX hinit (N : Time))] with w hw hN
  exact ⟨cloudYLeft l Q w, cloudY_pathwise hQ w hw.1 hw.2 hN⟩

private def pullbackFiltration {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {f : U → V} (hf : Measurable f) (F : Filtration Time (inferInstance : MeasurableSpace V)) :
    Filtration Time (inferInstance : MeasurableSpace U) where
  seq t := (F t).comap f
  mono' _ _ h := MeasurableSpace.comap_mono (F.mono h)
  le' t := (MeasurableSpace.comap_mono (F.le t)).trans hf.comap_le

private theorem IsPoissonDriver_comp {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} [IsProbabilityMeasure P] {P' : Measure V} {f : U → V} (hf : MeasurePreserving f P P')
    {ν : V → Measure TimeMark} {F : Filtration Time _} (hF : IsPoissonDriver P' ν F)
    (hν : ∀ A : Set TimeMark, MeasurableSet A → Measurable (fun w ↦ ν w A)) :
    IsPoissonDriver P (ν ∘ f) (pullbackFiltration hf.measurable F) := by
  refine ⟨fun s A hA hAs ↦ (hF.1 s A hA hAs).comp (comap_measurable f), fun s ↦ ?_⟩
  have hfuture : futureCountSpace (ν ∘ f) s ≤ (futureCountSpace ν s).comap f := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨A, B, hA, hAs, hB, rfl⟩
    exact ⟨_, MeasurableSpace.GenerateMeasurable.basic _ ⟨A, B, hA, hAs, hB, rfl⟩, rfl⟩
  have hle : futureCountSpace ν s ≤ (inferInstance : MeasurableSpace V) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨A, B, hA, hAs, hB, rfl⟩
    exact hν A hA hB
  refine (indep_iff_forall_indepSet _).2 fun E G hE hG ↦ ?_
  obtain ⟨E', hE', rfl⟩ := hE
  obtain ⟨G', hG', rfl⟩ := hfuture G hG
  have hEm := F.le s E' hE'
  have hGm := hle G' hG'
  apply (indepSet_iff_measure_inter_eq_mul (hf.measurable hEm) (hf.measurable hGm) P).mpr
  rw [← preimage_inter, hf.measure_preimage (hEm.inter hGm).nullMeasurableSet,
    hf.measure_preimage hEm.nullMeasurableSet, hf.measure_preimage hGm.nullMeasurableSet]
  exact ((hF.2 s).indepSet_of_measurableSet hE' hG').measure_inter_eq_mul

end OMA.Mo255913

open OMA.Mo255913

theorem OMA.solution : type_of% @OMA.S_mo_255913.main := by
  intro Ω M mΩ mM hM hMc P hP X l Q _ _ hQ hX
  letI : IsProbabilityMeasure cloudLaw := cloudLaw_isProbabilityMeasure
  let μ := P.map (fun w ↦ X w 0)
  have hX0 : Measurable (fun w ↦ X w 0) := (measurable_pi_apply 0).comp hX.1
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hX0.aemeasurable
  have hinit (i : M) : P.real {w | X w 0 = i} = μ.real {i} := by
    rw [measureReal_def, measureReal_def, show μ {i} = P ((fun w ↦ X w 0) ⁻¹' {i}) from
      Measure.map_apply hX0 (measurableSet_singleton i)]
    rfl
  let ρ := μ.prod cloudLaw
  let ν : M × CloudSample → Measure TimeMark := cloudMeasure ∘ Prod.snd
  have hν : IsPoissonRandomMeasure ρ ν :=
    IsPoissonRandomMeasure_comp (ν := cloudMeasure) (f := Prod.snd) (measurePreserving_snd (μ := μ) (ν := cloudLaw)) cloudMeasure_isPoisson
  let U := Ω × (M × CloudSample)
  let P' : Measure U := P.prod ρ
  have hproj : MeasurePreserving (Prod.snd : U → M × CloudSample) P' ρ :=
    measurePreserving_snd
  let F := pullbackFiltration hproj.measurable (cloudFiltration M)
  let Y := cloudY l Q ∘ (Prod.snd : U → M × CloudSample)
  have hm := measurable_cloudY (l := l) hQ
  refine ⟨U, inferInstance, P', Y, ν ∘ Prod.snd, F, inferInstance, hm.comp hproj.measurable,
    ?_, IsPoissonRandomMeasure_comp hproj hν, ?_, ?_, ?_⟩
  · calc
      P'.map Y = (P'.map Prod.snd).map (cloudY l Q) :=
        (Measure.map_map hm hproj.measurable).symm
      _ = ρ.map (cloudY l Q) := by rw [hproj.map_eq]
      _ = P.map X := cloudY_law hQ hX hinit
  · intro t
    exact (cloudY_adapted hQ t).comp (comap_measurable Prod.snd)
  · exact IsPoissonDriver_comp hproj (cloudFiltration_isDriver μ) hν.1
  · have hEq : SatisfiesEquation ρ l Q (cloudY l Q) ν :=
      cloudY_satisfiesEquation hQ hX hinit
    exact hproj.quasiMeasurePreserving.ae hEq
