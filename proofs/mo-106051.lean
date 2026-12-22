import OMAStatements.S_mo_106051

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_106051.main := by
  intro μ s t hs ht hst
  have key : ∀ (c : ℝ) (a : ℝ≥0), c ^ 2 = (a : ℝ) ^ 2 →
      HasLaw (fun z : ℝ => μ + c * z) (gaussianReal μ (a ^ 2)) (gaussianReal 0 1) := by
    intro c a h
    refine ⟨by fun_prop, ?_⟩
    have hc : (fun z : ℝ => μ + c * z) = (fun y => μ + y) ∘ (fun z => c * z) := rfl
    rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [h]
  refine ⟨fun z => μ + s * z, fun z => μ + t * z, fun z => μ + (-t) * z,
    key _ _ rfl, key _ _ rfl, key _ _ (by ring), ?_⟩
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have e1 : {z : ℝ | μ < max (μ + s * z) (μ + t * z)} = Set.Ioi 0 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff]
    constructor
    · rintro (h | h)
      · by_contra hz; push Not at hz; nlinarith
      · by_contra hz; push Not at hz; nlinarith
    · intro hz; left; nlinarith
  have e2 : {z : ℝ | μ < max (μ + s * z) (μ + (-t) * z)} = {0}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, lt_max_iff]
    constructor
    · rintro (h | h) rfl <;> simp at h
    · intro hz
      rcases lt_or_gt_of_ne hz with h | h
      · right; nlinarith
      · left; nlinarith
  simp only []
  have : NullSingletonClass (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  rw [e1, e2, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_singleton,
    measure_univ, tsub_zero]
  by_contra hge
  push Not at hge
  have h1 : gaussianReal 0 1 (Set.Ioi 0) = 1 := le_antisymm prob_le_one hge
  have hm := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at hm
  have hneg : gaussianReal 0 1 (Set.Iio 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    calc gaussianReal 0 1 (Set.Iio 0) = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Set.Iio 0) := by
          rw [hm]
      _ = gaussianReal 0 1 ((fun x : ℝ => -x) ⁻¹' Set.Iio 0) :=
          Measure.map_apply measurable_neg measurableSet_Iio
      _ = gaussianReal 0 1 (Set.Ioi 0) := by
          congr 1; ext x; simp
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr (fun x h1 h2 => lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2))
  have hu := measure_union hdisj measurableSet_Ioi (μ := gaussianReal 0 1)
  have hle : gaussianReal 0 1 (Set.Iio 0 ∪ Set.Ioi 0) ≤ 1 := prob_le_one
  rw [hu, hneg, h1] at hle
  norm_num at hle
