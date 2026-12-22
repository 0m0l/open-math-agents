import OMAStatements.S_mo_56968

/-!
The grid argument constructs product measures conditioned on each bin. Weak compactness and
closed-set mass bounds turn feasible grid matrices into a coupling.

The strip argument pairs quantiles half a unit apart. For a finite upper bound, an alternating
Gaussian density pairs the tails at distance `a`, leaving a measure on the central interval.
-/


namespace Mo56968Analytic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Interval

open OMA.S_mo_56968 (standardNormal SupportsCoupling finiteStrip openEndedStrip centerMass rightTail)

local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

local instance : NullSingletonClass standardNormal :=
  nullSingletonClass_gaussianReal one_ne_zero

private theorem normal_Ioo_pos {s t : ℝ} (hst : s < t) :
    0 < standardNormal.real (Ioo s t) := by
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hzero
  have hzero' : volume (Ioo s t) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero'
  linarith

theorem rightTail_pos (x : ℝ) : 0 < rightTail x :=
  (normal_Ioo_pos (show x < x + 1 by linarith)).trans_le
    (measureReal_mono (fun _ h => h.1))

private theorem normal_leftTail (x : ℝ) : standardNormal.real (Iio (-x)) = rightTail x := by
  have hmap : standardNormal.map (fun y : ℝ => -y) = standardNormal := by
    simp [standardNormal, gaussianReal_map_neg]
  have hpre : (fun y : ℝ => -y) ⁻¹' Ioi x = Iio (-x) := by
    ext y
    change x < -y ↔ y < -x
    constructor <;> intro h <;> linarith
  calc
    standardNormal.real (Iio (-x)) = (standardNormal.map (fun y : ℝ => -y)).real (Ioi x) := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre]
    _ = rightTail x := by rw [hmap, rightTail]

private theorem normal_Icc (x : ℝ) (hx : 0 ≤ x) :
    standardNormal.real (Icc (-x) x) = 1 - 2 * rightTail x := by
  have hcompl : (Icc (-x) x)ᶜ = Iio (-x) ∪ Ioi x := by
    ext y
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
    constructor
    · intro h
      by_cases hl : y < -x
      · exact Or.inl hl
      · exact Or.inr (lt_of_not_ge fun hr => h ⟨le_of_not_gt hl, hr⟩)
    · rintro (hl | hr) h
      · exact hl.not_ge h.1
      · exact hr.not_ge h.2
  have hd : Disjoint (Iio (-x)) (Ioi x) := by
    refine disjoint_left.2 ?_
    intro y hy hy'
    exact (not_lt_of_ge (by linarith : -x ≤ x)) (mem_Ioi.mp hy' |>.trans (mem_Iio.mp hy))
  have he := probReal_add_probReal_compl (μ := standardNormal)
    (measurableSet_Icc (a := -x) (b := x))
  rw [hcompl, measureReal_union hd measurableSet_Ioi, normal_leftTail] at he
  change standardNormal.real (Icc (-x) x) + (rightTail x + rightTail x) = 1 at he
  linarith

private theorem marginals_compare {E : Set (ℝ × ℝ)} {A B : Set ℝ}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : SupportsCoupling E)
    (hin : Prod.fst ⁻¹' A ∩ E ⊆ Prod.snd ⁻¹' B) :
    standardNormal.real A ≤ standardNormal.real B := by
  obtain ⟨π, hfst, hsnd, hfull⟩ := h
  have : IsProbabilityMeasure π := ⟨by
    calc
      π univ = (π.map Prod.fst) univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [hfst, measure_univ]⟩
  have hzero : π Eᶜ = 0 := (prob_compl_eq_zero_iff hE).2 hfull
  have hmass : π.real (Prod.fst ⁻¹' A ∩ E) = π.real (Prod.fst ⁻¹' A) := by
    simpa only [measureReal_def] using congrArg ENNReal.toReal
      (measure_inter_conull (s := Prod.fst ⁻¹' A) hzero)
  calc
    standardNormal.real A = π.real (Prod.fst ⁻¹' A) := by
      rw [← map_measureReal_apply measurable_fst hA, hfst]
    _ = π.real (Prod.fst ⁻¹' A ∩ E) := hmass.symm
    _ ≤ π.real (Prod.snd ⁻¹' B) := measureReal_mono hin
    _ = standardNormal.real B := by
      rw [← map_measureReal_apply measurable_snd hB, hsnd]

private theorem center_separation {a x y : ℝ}
    (hx : x ∈ Ioo (-a / 2) (a / 2)) (hy : y ∈ Ioo (-a / 2) (a / 2)) :
    |x - y| < a := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem openEnded_necessary {a : ℝ} (h : SupportsCoupling (openEndedStrip a)) :
    centerMass a ≤ 1 / 2 := by
  have hE : IsClosed (openEndedStrip a) := by
    exact isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs
  have hm := marginals_compare hE.measurableSet (A := Ioo (-a / 2) (a / 2))
    (B := (Ioo (-a / 2) (a / 2))ᶜ) measurableSet_Ioo measurableSet_Ioo.compl h (by
      rintro z ⟨hx, hz⟩ hy
      exact (not_lt_of_ge (show a ≤ |z.1 - z.2| from hz)) (center_separation hx hy))
  rw [probReal_compl_eq_one_sub measurableSet_Ioo] at hm
  unfold centerMass
  linarith

theorem finite_necessary {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : SupportsCoupling (finiteStrip a b)) :
    2 * centerMass a + 2 * rightTail (b + a / 2) ≤ 1 := by
  let I := Ioo (-a / 2) (a / 2)
  let D := Icc (-(b + a / 2)) (b + a / 2)
  have hi : I ⊆ D := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : Continuous (fun z : ℝ × ℝ => |z.1 - z.2|) :=
    (continuous_fst.sub continuous_snd).abs
  have hE : IsClosed (finiteStrip a b) :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hm := marginals_compare hE.measurableSet (A := I) (B := D \ I)
    measurableSet_Ioo (measurableSet_Icc.diff measurableSet_Ioo) h (by
      rintro z ⟨hx, hz⟩
      have hz' : a ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ b := hz
      have hb := abs_le.mp hz'.2
      exact ⟨⟨by linarith [hx.1, hb.2], by linarith [hx.2, hb.1]⟩, fun hy =>
        (not_lt_of_ge hz'.1) (center_separation hx hy)⟩)
  rw [measureReal_sdiff hi measurableSet_Ioo] at hm
  change centerMass a ≤ standardNormal.real D - centerMass a at hm
  rw [show standardNormal.real D = _ from normal_Icc (b + a / 2) (by linarith)] at hm
  linarith

theorem some_finite_necessary {a : ℝ} (ha : 0 ≤ a)
    (h : ∃ b, a < b ∧ SupportsCoupling (finiteStrip a b)) :
    centerMass a < 1 / 2 := by
  obtain ⟨b, hb, hstrip⟩ := h
  linarith [finite_necessary ha hb hstrip, rightTail_pos (b + a / 2)]

private theorem normal_cdf_sub {s t : ℝ} (hst : s ≤ t) :
    standardNormal.real (Ioo s t) = cdf standardNormal t - cdf standardNormal s := by
  rw [measureReal_congr Ioo_ae_eq_Ioc, cdf_eq_real, cdf_eq_real,
    ← measureReal_sdiff (Iic_subset_Iic.mpr hst) measurableSet_Iic, Iic_sdiff_Iic]

private theorem center_formula {a : ℝ} (ha : 0 ≤ a) :
    centerMass a = cdf standardNormal (a / 2) - cdf standardNormal (-a / 2) :=
  normal_cdf_sub (by linarith)

private theorem center_eq_primitive {a : ℝ} (ha : 0 ≤ a) :
    centerMass a = (∫ x in -(a / 2)..a / 2, gaussianPDFReal 0 1 x) := by
  rw [centerMass, measureReal_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le
    (show -(a / 2) ≤ a / 2 by linarith)]
  simp only [neg_div, measureReal_def, standardNormal,
    gaussianReal_apply_eq_integral 0 one_ne_zero]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg (fun _ => gaussianPDFReal_nonneg 0 1 _)

theorem continuousOn_centerMass : ContinuousOn centerMass (Ici 0) := by
  have h := intervalIntegral.continuous_primitive
    (fun a b => (integrable_gaussianPDFReal 0 1).intervalIntegrable (a := a) (b := b)) 0
  have hc : Continuous (fun a : ℝ =>
      (∫ x in 0..a / 2, gaussianPDFReal 0 1 x) -
        ∫ x in 0.. -(a / 2), gaussianPDFReal 0 1 x) :=
    (h.comp (continuous_id.div_const 2)).sub (h.comp (continuous_id.div_const 2).neg)
  apply hc.continuousOn.congr
  intro a ha
  dsimp only
  rw [center_eq_primitive ha, ← intervalIntegral.integral_add_adjacent_intervals
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable (a := -(a / 2)) (b := 0))
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable (a := 0) (b := a / 2)),
    intervalIntegral.integral_symm (a := -(a / 2)) (b := 0)]
  ring

theorem tendsto_centerMass : Tendsto centerMass atTop (𝓝 1) := by
  have hp : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨2 * b, fun a ha => by linarith⟩
  have hn : Tendsto (fun x : ℝ => -x / 2) atTop atBot :=
    tendsto_atBot.2 fun b => eventually_atTop.2 ⟨-2 * b, fun a ha => by linarith⟩
  have ht := ((tendsto_cdf_atTop standardNormal).comp hp).sub
    ((tendsto_cdf_atBot standardNormal).comp hn)
  simpa only [sub_zero] using ht.congr' (eventually_atTop.2
    ⟨0, fun _ h => (center_formula h).symm⟩)

theorem strictMonoOn_centerMass : StrictMonoOn centerMass (Ici 0) := by
  intro a ha b _ hab
  have ha' : 0 ≤ a := ha
  let I := Ioo (-a / 2) (a / 2)
  let J := Ioo (a / 2) (b / 2)
  have hI : I ⊆ Ioo (-b / 2) (b / 2) :=
    fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJ : J ⊆ Ioo (-b / 2) (b / 2) :=
    fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  have hd : Disjoint I J := disjoint_left.2 fun _ h₁ h₂ => lt_asymm h₁.2 h₂.1
  have hm := measureReal_mono (μ := standardNormal) (union_subset hI hJ)
  rw [measureReal_union hd measurableSet_Ioo] at hm
  have hpos : 0 < standardNormal.real J := normal_Ioo_pos (by linarith)
  unfold centerMass
  change standardNormal.real I < _
  linarith

theorem unique_center : ∃! a : ℝ, 0 < a ∧ centerMass a = 1 / 2 := by
  have hz : centerMass 0 = 0 := by simp [centerMass]
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (tendsto_centerMass.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  let M := max 1 b
  have hm : (0 : ℝ) ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM : 1 / 2 < centerMass M := hb _ (le_max_right _ _)
  have hc : ContinuousOn centerMass (Icc 0 M) :=
    continuousOn_centerMass.mono (fun _ hx => hx.1)
  obtain ⟨a, ha, hval⟩ :=
    intermediate_value_Icc hm hc (show (1 / 2 : ℝ) ∈ Icc (centerMass 0) (centerMass M) from
      ⟨by rw [hz]; norm_num, hM.le⟩)
  have hpos : 0 < a := lt_of_le_of_ne ha.1 (by
    intro he
    rw [← he, hz] at hval
    norm_num at hval)
  exact ⟨a, ⟨hpos, hval⟩, fun x hx =>
    (strictMonoOn_centerMass.injOn hx.1.le hpos.le (hx.2.trans hval.symm))⟩


private theorem normal_interval_integral {x y : ℝ} (h : x ≤ y) :
    standardNormal.real (Ioo x y) = ∫ t in x..y, gaussianPDFReal 0 1 t := by
  rw [measureReal_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le h]
  simp only [measureReal_def, standardNormal, gaussianReal_apply_eq_integral 0 one_ne_zero]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg (fun _ => gaussianPDFReal_nonneg 0 1 _)

private theorem gaussianPDFReal_translate_le {r t : ℝ} (hr : 0 ≤ r) (ht : -r ≤ t) :
    gaussianPDFReal 0 1 (t + 2 * r) ≤ gaussianPDFReal 0 1 t := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  have hs : 0 ≤ (2 * r) * (2 * (t + r)) := mul_nonneg (by positivity) (by linarith)
  nlinarith

private theorem normal_interval_translate_right {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    standardNormal.real (Ioo (c - r) (c + r)) ≤ standardNormal.real (Ioo (-r) r) := by
  let f := gaussianPDFReal 0 1
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hmod : IntervalIntegrable (fun t => f (t + 2 * r)) volume (-r) (c - r) := by
    simpa only [add_sub_cancel_right] using
      (hi (-r + 2 * r) (c - r + 2 * r)).comp_add_right (2 * r)
  have hle : (∫ t in -r..c - r, f (t + 2 * r)) ≤ ∫ t in -r..c - r, f t :=
    intervalIntegral.integral_mono_on (by linarith) hmod (hi _ _)
      (fun t ht => gaussianPDFReal_translate_le hr ht.1)
  rw [intervalIntegral.integral_comp_add_right] at hle
  have hleft : -r + 2 * r = r := by ring
  have hright : c - r + 2 * r = c + r := by ring
  rw [hleft, hright] at hle
  rw [normal_interval_integral (show c - r ≤ c + r by linarith),
    normal_interval_integral (show -r ≤ r by linarith)]
  change (∫ t in c - r..c + r, f t) ≤ ∫ t in -r..r, f t
  have hadd₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi (-r) r) (hi r (c + r))
  have hadd₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi (-r) (c - r)) (hi (c - r) (c + r))
  linarith

private theorem normal_interval_reflect (s t : ℝ) :
    standardNormal.real (Ioo s t) = standardNormal.real (Ioo (-t) (-s)) := by
  have hmap : standardNormal.map (fun y : ℝ => -y) = standardNormal := by
    simp [standardNormal, gaussianReal_map_neg]
  have hpre : (fun y : ℝ => -y) ⁻¹' Ioo s t = Ioo (-t) (-s) := by
    ext y
    change s < -y ∧ -y < t ↔ -t < y ∧ y < -s
    constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)
  calc
    standardNormal.real (Ioo s t) = (standardNormal.map (fun y : ℝ => -y)).real (Ioo s t) :=
      congrArg (fun μ : Measure ℝ => μ.real (Ioo s t)) hmap.symm
    _ = standardNormal.real (Ioo (-t) (-s)) := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ioo, hpre]

theorem normal_interval_le_centerMass {x y : ℝ} (h : x ≤ y) :
    standardNormal.real (Icc x y) ≤ centerMass (y - x) := by
  let c := (x + y) / 2
  let r := (y - x) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hl : c - r = x := by dsimp [c, r]; ring
  have ht : c + r = y := by dsimp [c, r]; ring
  rw [← measureReal_congr Ioo_ae_eq_Icc]
  change standardNormal.real (Ioo x y) ≤ standardNormal.real (Ioo (-(y - x) / 2) r)
  rw [neg_div, show (y - x) / 2 = r from rfl]
  by_cases hc : 0 ≤ c
  · simpa only [hl, ht] using normal_interval_translate_right hr hc
  · rw [normal_interval_reflect]
    have hrl : -c - r = -y := by linarith
    have hrt : -c + r = -x := by linarith
    simpa only [hrl, hrt] using normal_interval_translate_right hr (by linarith : 0 ≤ -c)

theorem tendsto_rightTail : Tendsto rightTail atTop (𝓝 0) := by
  have hform (x : ℝ) : rightTail x = 1 - cdf standardNormal x := by
    rw [rightTail, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [show rightTail = fun x => 1 - cdf standardNormal x from funext hform]
  simpa only [sub_self] using (tendsto_cdf_atTop standardNormal).const_sub 1

theorem some_finite_sufficient_of_bound
    (hf : ∀ a b : ℝ, 0 ≤ a → a < b → 2 * a ≤ b →
      2 * centerMass a + 4 * rightTail (b / 2) ≤ 1 → SupportsCoupling (finiteStrip a b))
    {a : ℝ} (ha : 0 ≤ a) (hc : centerMass a < 1 / 2) :
    ∃ b : ℝ, a < b ∧ SupportsCoupling (finiteStrip a b) := by
  have hε : 0 < (1 - 2 * centerMass a) / 4 := by linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 (tendsto_rightTail.eventually (Iio_mem_nhds hε))
  let b := 2 * max (a + 1) T
  have h₁ : a + 1 ≤ max (a + 1) T := le_max_left _ _
  have h₂ : T ≤ b / 2 := by
    have := le_max_right (a + 1) T
    dsimp [b]
    linarith
  have h₃ : rightTail (b / 2) < (1 - 2 * centerMass a) / 4 := hT (b / 2) h₂
  exact ⟨b, by dsimp [b]; linarith, hf a b ha (by dsimp [b]; linarith)
    (by dsimp [b]; linarith) (by linarith)⟩


end Mo56968Analytic

namespace Mo56968Compact

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_56968 (standardNormal)

local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private def FixedMarginals (π : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  (π : Measure (ℝ × ℝ)).map Prod.fst = standardNormal ∧
    (π : Measure (ℝ × ℝ)).map Prod.snd = standardNormal

private theorem fixedMarginals_compact :
    IsCompact {π : ProbabilityMeasure (ℝ × ℝ) | FixedMarginals π} := by
  let μ : ProbabilityMeasure ℝ := ⟨standardNormal, inferInstance⟩
  let S : Set (ProbabilityMeasure (ℝ × ℝ)) := {π | FixedMarginals π}
  have hs : IsClosed S := by
    have hf := ProbabilityMeasure.continuous_map (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have hg := ProbabilityMeasure.continuous_map (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    have he : S = ((fun π : ProbabilityMeasure (ℝ × ℝ) =>
        π.map measurable_fst.aemeasurable) ⁻¹' {μ}) ∩
        ((fun π : ProbabilityMeasure (ℝ × ℝ) =>
        π.map measurable_snd.aemeasurable) ⁻¹' {μ}) := by
      ext π
      change FixedMarginals π ↔
        (π.map measurable_fst.aemeasurable = μ ∧ π.map measurable_snd.aemeasurable = μ)
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨Subtype.ext h₁, Subtype.ext h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
    rw [he]
    exact (isClosed_singleton.preimage hf).inter (isClosed_singleton.preimage hg)
  suffices ht : IsTightMeasureSet {((π : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) |
      π ∈ S} by
    simpa only [hs.closure_eq] using isCompact_closure_of_isTightMeasureSet ht
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have ht := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := standardNormal)))
  obtain ⟨K, hK, hμ⟩ := ht (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  have hKμ : standardNormal Kᶜ ≤ ε / 2 := hμ _ (mem_singleton _)
  refine ⟨K ×ˢ K, hK.prod hK, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  obtain ⟨h₁, h₂⟩ := (show FixedMarginals π from hπ)
  have hKmeas := hK.isClosed.measurableSet.compl
  calc
    (π : Measure (ℝ × ℝ)) ((K ×ˢ K)ᶜ)
        ≤ (π : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' Kᶜ) +
          (π : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' Kᶜ) := by
      rw [compl_prod_eq_union]
      simpa only [prod_univ, univ_prod] using measure_union_le
        (μ := (π : Measure (ℝ × ℝ))) (Kᶜ ×ˢ univ) (univ ×ˢ Kᶜ)
    _ = standardNormal Kᶜ + standardNormal Kᶜ := by
      rw [← Measure.map_apply measurable_fst hKmeas, ← Measure.map_apply measurable_snd hKmeas,
        h₁, h₂]
    _ ≤ ε / 2 + ε / 2 := add_le_add hKμ hKμ
    _ = ε := ENNReal.add_halves ε

theorem exists_weak_limit_of_fixed_marginals
    (π : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (h₁ : ∀ n, (π n : Measure (ℝ × ℝ)).map Prod.fst = standardNormal)
    (h₂ : ∀ n, (π n : Measure (ℝ × ℝ)).map Prod.snd = standardNormal) :
    ∃ ν : ProbabilityMeasure (ℝ × ℝ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (π ∘ φ) atTop (𝓝 ν) ∧
      (ν : Measure (ℝ × ℝ)).map Prod.fst = standardNormal ∧
      (ν : Measure (ℝ × ℝ)).map Prod.snd = standardNormal := by
  obtain ⟨ν, hν, φ, hφ, ht⟩ := fixedMarginals_compact.tendsto_subseq
    (x := π) (fun n => ⟨h₁ n, h₂ n⟩)
  exact ⟨ν, φ, hφ, ht, hν⟩

theorem limit_keeps_mass_on_closed {π : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    {ν : ProbabilityMeasure (ℝ × ℝ)} (hπ : Tendsto π atTop (𝓝 ν))
    {F : Set (ℝ × ℝ)} (hF : IsClosed F) {p : ℝ≥0∞}
    (hm : ∀ᶠ n in atTop, p ≤ (π n : Measure (ℝ × ℝ)) F) :
    p ≤ (ν : Measure (ℝ × ℝ)) F :=
  (le_limsup_of_frequently_le' hm.frequently).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hπ hF)


end Mo56968Compact

namespace Mo56968Grid

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Function Topology

open OMA.S_mo_56968
  (standardNormal SupportsCoupling BinIndex gridEdge bin CellMeets HasNormalBinMasses possibleMass)

local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private theorem edge_zero (m : ℕ) : gridEdge m 0 = -(m : ℝ) := by simp [gridEdge]

private theorem edge_last (m : ℕ) :
    gridEdge m (2 * m * (m + 1)) = (m : ℝ) := by
  simp only [gridEdge, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem edge_mono (m : ℕ) : StrictMono (gridEdge m) := by
  intro i j h
  unfold gridEdge
  gcongr

private theorem measurable_bin (m : ℕ) (i : BinIndex m) : MeasurableSet (bin m i) := by
  unfold bin
  split_ifs <;> first | exact measurableSet_Iio | exact measurableSet_Ici | exact measurableSet_Ico

private theorem bin_lower {m : ℕ} {i : BinIndex m} {x : ℝ}
    (hi : 0 < (i : ℕ)) (hx : x ∈ bin m i) : gridEdge m (i.val - 1) ≤ x := by
  unfold bin at hx
  rw [if_neg hi.ne'] at hx
  split_ifs at hx with h
  · rw [h, Nat.add_sub_cancel, edge_last]
    exact hx
  · exact hx.1

private theorem bin_upper {m : ℕ} {i : BinIndex m} {x : ℝ}
    (hi : i.val < 2 * m * (m + 1) + 1) (hx : x ∈ bin m i) : x < gridEdge m i.val := by
  unfold bin at hx
  split_ifs at hx with h₀ h₁
  · rw [h₀, edge_zero]
    exact hx
  · exact (hi.ne h₁).elim
  · exact hx.2

private theorem bin_disjoint (m : ℕ) : Pairwise (Disjoint on bin m) := by
  have h : ∀ (i j : BinIndex m), i < j → Disjoint (bin m i) (bin m j) := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    refine disjoint_left.mpr fun x hx hy => ?_
    have hi := bin_upper (show i.val < 2 * m * (m + 1) + 1 by omega) hx
    have hj := bin_lower (show 0 < j.val by omega) hy
    exact (not_lt_of_ge (le_trans ((edge_mono m).monotone (show i.val ≤ j.val - 1 by omega)) hj)) hi
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact h i j hij
  · exact (h j i hij).symm

private theorem bin_cover (m : ℕ) : (⋃ i, bin m i) = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hlo : x < -(m : ℝ)
  · let i : BinIndex m := ⟨0, by omega⟩
    exact mem_iUnion.mpr ⟨i, by simpa [bin, i] using hlo⟩
  by_cases hhi : (m : ℝ) ≤ x
  · let i : BinIndex m := ⟨2 * m * (m + 1) + 1, by omega⟩
    exact mem_iUnion.mpr ⟨i, by simpa [bin, i] using hhi⟩
  let y := (x + (m : ℝ)) * ((m : ℝ) + 1)
  have hy : 0 ≤ y := mul_nonneg (by linarith) (by positivity)
  have hyp : y < ((2 * m * (m + 1) : ℕ) : ℝ) := by
    push_cast
    have h := mul_lt_mul_of_pos_right (show x + (m : ℝ) < 2 * (m : ℝ) by linarith)
      (show 0 < (m : ℝ) + 1 by positivity)
    exact h
  have hi : ⌊y⌋₊ < 2 * m * (m + 1) := (Nat.floor_lt hy).2 hyp
  let i : BinIndex m := ⟨⌊y⌋₊ + 1, by omega⟩
  have hi0 : i.val ≠ 0 := by simp [i]
  have hiL : i.val ≠ 2 * m * (m + 1) + 1 := by dsimp [i]; omega
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [bin, if_neg hi0, if_neg hiL]
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hf := Nat.floor_le hy
  have hg := Nat.lt_floor_add_one y
  constructor
  · have hval : i.val - 1 = ⌊y⌋₊ := by simp [i]
    rw [hval, gridEdge, sub_le_iff_le_add, div_le_iff₀ hp]
    exact hf
  · rw [gridEdge, lt_sub_iff_add_lt, lt_div_iff₀ hp]
    simpa [i] using hg

private theorem row_cover (m : ℕ) (i : BinIndex m) :
    (⋃ j, bin m i ×ˢ bin m j) = Prod.fst ⁻¹' bin m i := by
  ext x
  simp only [mem_iUnion, mem_prod, mem_preimage]
  constructor
  · rintro ⟨j, hj, -⟩
    exact hj
  · intro hi
    have hx : x.2 ∈ ⋃ j, bin m j := by rw [bin_cover]; exact mem_univ _
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact ⟨j, hi, hj⟩

private theorem col_cover (m : ℕ) (j : BinIndex m) :
    (⋃ i, bin m i ×ˢ bin m j) = Prod.snd ⁻¹' bin m j := by
  ext x
  simp only [mem_iUnion, mem_prod, mem_preimage]
  constructor
  · rintro ⟨i, -, hi⟩
    exact hi
  · intro hj
    have hx : x.1 ∈ ⋃ i, bin m i := by rw [bin_cover]; exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, hi, hj⟩

private theorem row_disjoint (m : ℕ) (i : BinIndex m) :
    Pairwise (Disjoint on fun j => bin m i ×ˢ bin m j) := by
  intro j k hjk
  exact disjoint_left.mpr fun _ h₁ h₂ =>
    (disjoint_left.mp (bin_disjoint m hjk)) h₁.2 h₂.2

private theorem col_disjoint (m : ℕ) (j : BinIndex m) :
    Pairwise (Disjoint on fun i => bin m i ×ˢ bin m j) := by
  intro i k hik
  exact disjoint_left.mpr fun _ h₁ h₂ =>
    (disjoint_left.mp (bin_disjoint m hik)) h₁.1 h₂.1

private theorem coupling_matrix (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (hfst : π.map Prod.fst = standardNormal) (hsnd : π.map Prod.snd = standardNormal)
    (m : ℕ) : ∃ w : BinIndex m → BinIndex m → ℝ,
      HasNormalBinMasses m w ∧ ∀ E : Set (ℝ × ℝ),
        π.real E ≤ possibleMass E m w ∧ possibleMass E m w ≤ 1 := by
  classical
  let w : BinIndex m → BinIndex m → ℝ := fun i j => π.real (bin m i ×ˢ bin m j)
  have hrow : ∀ i, ∑ j, w i j = standardNormal.real (bin m i) := by
    intro i
    calc
      _ = π.real (⋃ j, bin m i ×ˢ bin m j) :=
        (measureReal_iUnion_fintype (row_disjoint m i)
          (fun j => (measurable_bin m i).prod (measurable_bin m j))).symm
      _ = standardNormal.real (bin m i) := by
        rw [row_cover, ← map_measureReal_apply measurable_fst (measurable_bin m i), hfst]
  have hcol : ∀ j, ∑ i, w i j = standardNormal.real (bin m j) := by
    intro j
    calc
      _ = π.real (⋃ i, bin m i ×ˢ bin m j) :=
        (measureReal_iUnion_fintype (col_disjoint m j)
          (fun i => (measurable_bin m i).prod (measurable_bin m j))).symm
      _ = standardNormal.real (bin m j) := by
        rw [col_cover, ← map_measureReal_apply measurable_snd (measurable_bin m j), hsnd]
  have htotal : (∑ i, ∑ j, w i j) = 1 := by
    calc
      _ = ∑ i, standardNormal.real (bin m i) := Finset.sum_congr rfl fun i _ => hrow i
      _ = standardNormal.real (⋃ i, bin m i) :=
        (measureReal_iUnion_fintype (bin_disjoint m) (measurable_bin m)).symm
      _ = 1 := by rw [bin_cover, probReal_univ]
  refine ⟨w, ⟨fun _ _ => measureReal_nonneg, hrow, hcol⟩, fun E => ⟨?_, ?_⟩⟩
  · let A : BinIndex m → BinIndex m → Set (ℝ × ℝ) := fun i j =>
      if CellMeets E m i j then bin m i ×ˢ bin m j else ∅
    have hA : ∀ i j, MeasurableSet (A i j) := by
      intro i j
      unfold A
      split_ifs
      · exact (measurable_bin m i).prod (measurable_bin m j)
      · exact MeasurableSet.empty
    have hsub : ∀ i j, A i j ⊆ bin m i ×ˢ bin m j := by
      intro i j
      unfold A
      split_ifs
      · exact subset_rfl
      · exact empty_subset _
    have hE : E ⊆ ⋃ i, ⋃ j, A i j := by
      intro z hz
      have hx : z.1 ∈ ⋃ i, bin m i := by simp [bin_cover]
      have hy : z.2 ∈ ⋃ j, bin m j := by simp [bin_cover]
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      have hc : CellMeets E m i j := ⟨z, ⟨subset_closure hi, subset_closure hj⟩, hz⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, by simp [A, hc, hi, hj]⟩⟩
    have hd₁ (i : BinIndex m) : Pairwise (Disjoint on A i) :=
      fun j k hjk => (row_disjoint m i hjk).mono (hsub i j) (hsub i k)
    have hd₂ : Pairwise (Disjoint on fun i => ⋃ j, A i j) := by
      intro i k hik
      refine disjoint_left.2 ?_
      intro z hz hz'
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      obtain ⟨l, hl⟩ := mem_iUnion.1 hz'
      exact (disjoint_left.1 (bin_disjoint m hik)) (hsub i j hj).1 (hsub k l hl).1
    calc
      π.real E ≤ π.real (⋃ i, ⋃ j, A i j) := measureReal_mono hE
      _ = ∑ i, π.real (⋃ j, A i j) :=
        measureReal_iUnion_fintype hd₂ fun i => MeasurableSet.iUnion (hA i)
      _ = ∑ i, ∑ j, π.real (A i j) :=
        Finset.sum_congr rfl fun i _ => measureReal_iUnion_fintype (hd₁ i) (hA i)
      _ = possibleMass E m w := by simp only [possibleMass, A, apply_ite, measureReal_empty, w]
  · rw [← htotal]
    unfold possibleMass
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · exact measureReal_nonneg

private theorem coupling_is_probability (π : Measure (ℝ × ℝ))
    (hfst : π.map Prod.fst = standardNormal) : IsProbabilityMeasure π :=
  ⟨by
    calc
      π univ = (π.map Prod.fst) univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [hfst, measure_univ]⟩

theorem feasible_grid_of_coupling {E : Set (ℝ × ℝ)}
    (h : SupportsCoupling E) (m : ℕ) :
    ∃ w : BinIndex m → BinIndex m → ℝ, HasNormalBinMasses m w ∧ possibleMass E m w = 1 := by
  obtain ⟨π, hfst, hsnd, hπE⟩ := h
  have := coupling_is_probability π hfst
  obtain ⟨w, hw, hle⟩ := coupling_matrix π hfst hsnd m
  have hfull : π.real E = 1 := by simp [measureReal_def, hπE]
  exact ⟨w, hw, le_antisymm (hle E).2 (hfull ▸ (hle E).1)⟩

theorem compact_grids_of_coupling {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (h : SupportsCoupling E) :
    ∃ K : ℕ → Set (ℝ × ℝ), Monotone K ∧ (∀ k, IsCompact (K k) ∧ K k ⊆ E) ∧
      ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ, HasNormalBinMasses m w ∧
        ∀ k ≤ m, 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ possibleMass (K k) m w := by
  obtain ⟨π, hfst, hsnd, hπE⟩ := h
  have := coupling_is_probability π hfst
  let p : ℕ → ℝ := fun k => 1 - (1 / 2 : ℝ) ^ (k + 1)
  have hp (k : ℕ) : ENNReal.ofReal (p k) < π E := by
    rw [hπE, ENNReal.ofReal_lt_one]
    dsimp [p]
    have : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith
  have hc (k : ℕ) : ∃ K : Set (ℝ × ℝ), K ⊆ E ∧
      (IsCompact K ∧ IsClosed K) ∧ ENNReal.ofReal (p k) < π K :=
    (innerRegular_isCompact_isClosed_measurableSet_of_finite π) hE _ (hp k)
  choose C hCE hC hCmass using hc
  let K : ℕ → Set (ℝ × ℝ) := fun k => ⋃ j : Fin (k + 1), C j.val
  have hpK (k : ℕ) : p k ≤ π.real (K k) := by
    have hsub : C k ⊆ K k :=
      subset_iUnion (fun j : Fin (k + 1) => C j.val) ⟨k, Nat.lt_succ_self k⟩
    exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top π _)).1 (hCmass k).le).trans
      (measureReal_mono hsub)
  refine ⟨K, ?_, ?_, ?_⟩
  · intro a b hab x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨j.val, by omega⟩, hj⟩
  · intro k
    exact ⟨isCompact_iUnion (fun j : Fin (k + 1) => (hC j.val).1),
      iUnion_subset (fun j => hCE j.val)⟩
  · intro m
    obtain ⟨w, hw, hmass⟩ := coupling_matrix π hfst hsnd m
    exact ⟨w, hw, fun k _ => (hpK k).trans (hmass (K k)).1⟩


private theorem normal_bin_ne_zero (m : ℕ) (i : BinIndex m) :
    standardNormal (bin m i) ≠ 0 := by
  suffices h : ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ bin m i by
    obtain ⟨l, r, hlr, hsub⟩ := h
    exact ((Mo56968Analytic.normal_Ioo_pos hlr).trans_le
      (measureReal_mono (μ := standardNormal) hsub)).ne'
      ∘ fun hzero => by simp [measureReal_def, hzero]
  unfold bin
  split_ifs with h₀ h₁
  · exact ⟨-(m : ℝ) - 1, -(m : ℝ), by linarith, fun _ h => h.2⟩
  · exact ⟨(m : ℝ), (m : ℝ) + 1, by linarith, fun _ h => h.1.le⟩
  · exact ⟨gridEdge m (i.val - 1), gridEdge m i.val, (edge_mono m) (by omega),
      fun _ h => ⟨h.1.le, h.2⟩⟩

private noncomputable def normalConditioned (m : ℕ) (i : BinIndex m) : Measure ℝ :=
  (standardNormal (bin m i))⁻¹ • standardNormal.restrict (bin m i)

private instance (m : ℕ) (i : BinIndex m) : IsProbabilityMeasure (normalConditioned m i) :=
  ⟨by
    rw [normalConditioned, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel (normal_bin_ne_zero m i) (measure_ne_top _ _)]⟩

private theorem normalized_bin_apply (m : ℕ) (i j : BinIndex m) :
    normalConditioned m i (bin m j) = if i = j then 1 else 0 := by
  classical
  have hμ := measurable_bin m j
  rw [normalConditioned, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hμ]
  split_ifs with h
  · subst j
    rw [inter_self, ENNReal.inv_mul_cancel (normal_bin_ne_zero m i) (measure_ne_top _ _)]
  · rw [(bin_disjoint m h).symm.inter_eq, measure_empty, mul_zero]

private theorem sum_restricted_bins (m : ℕ) :
    ∑ i, standardNormal.restrict (bin m i) = standardNormal := by
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion (bin_disjoint m) (measurable_bin m),
    bin_cover, Measure.restrict_univ]

private theorem sum_normalized_bins (m : ℕ) (v : BinIndex m → BinIndex m → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) (hrow : ∀ i, ∑ j, v i j = standardNormal.real (bin m i)) :
    ∑ i, ∑ j, ENNReal.ofReal (v i j) • normalConditioned m i = standardNormal := by
  rw [← sum_restricted_bins m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hv i j), hrow i,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), normalConditioned, smul_smul,
    ENNReal.mul_inv_cancel (normal_bin_ne_zero m i) (measure_ne_top _ _), one_smul]

private theorem map_grid_sum {Y : Type*} [MeasurableSpace Y] {f : ℝ × ℝ → Y}
    (hf : Measurable f) (m : ℕ) (v : BinIndex m → BinIndex m → Measure (ℝ × ℝ)) :
    (∑ i, ∑ j, v i j).map f = ∑ i, ∑ j, (v i j).map f := by
  simp only [← Measure.mapₗ_apply_of_measurable hf, map_sum]

theorem realize_grid (m : ℕ) (w : BinIndex m → BinIndex m → ℝ) (hw : HasNormalBinMasses m w) :
    ∃ π : ProbabilityMeasure (ℝ × ℝ),
      (π : Measure (ℝ × ℝ)).map Prod.fst = standardNormal ∧
      (π : Measure (ℝ × ℝ)).map Prod.snd = standardNormal ∧
      ∀ i j, (π : Measure (ℝ × ℝ)) (bin m i ×ˢ bin m j) = ENNReal.ofReal (w i j) := by
  classical
  let M : BinIndex m → BinIndex m → Measure (ℝ × ℝ) :=
    fun i j => ENNReal.ofReal (w i j) • (normalConditioned m i).prod (normalConditioned m j)
  let π : Measure (ℝ × ℝ) := ∑ i, ∑ j, M i j
  have hfst : π.map Prod.fst = standardNormal := by
    rw [show π = ∑ i, ∑ j, M i j from rfl, map_grid_sum measurable_fst]
    simp only [M, Measure.map_smul, Measure.map_fst_prod, measure_univ, one_smul]
    exact sum_normalized_bins m w hw.1 hw.2.1
  have hsnd : π.map Prod.snd = standardNormal := by
    rw [show π = ∑ i, ∑ j, M i j from rfl, map_grid_sum measurable_snd]
    simp only [M, Measure.map_smul, Measure.map_snd_prod, measure_univ, one_smul]
    rw [Finset.sum_comm]
    exact sum_normalized_bins m (fun i j => w j i) (fun i j => hw.1 j i) hw.2.2
  refine ⟨⟨π, coupling_is_probability π hfst⟩, hfst, hsnd, ?_⟩
  intro i j
  change (∑ k, ∑ l, M k l) (bin m i ×ˢ bin m j) = _
  simp only [Measure.finsetSum_apply, M, Measure.smul_apply, smul_eq_mul,
    Measure.prod_prod, normalized_bin_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  · intro k _ hk
    simp [hk]
  · simp


private def centralInterval (m : ℕ) : Set ℝ := Ioo (-(m : ℝ)) (m : ℝ)

private theorem tendsto_outside :
    Tendsto (fun m => standardNormal.real (centralInterval m)ᶜ) atTop (𝓝 0) := by
  have hinter : (⋂ m : ℕ, (centralInterval m)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt |x|
    exact mem_iInter.1 hx m (abs_lt.1 hm)
  have ht := tendsto_measure_iInter_atTop (μ := standardNormal)
    (s := fun m => (centralInterval m)ᶜ)
    (fun _ => measurableSet_Ioo.compl.nullMeasurableSet)
    (fun _ _ hij => compl_subset_compl.2 (Ioo_subset_Ioo
      (neg_le_neg (by exact_mod_cast hij)) (by exact_mod_cast hij))) ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp ht

private theorem bin_dist_le_of_central {m : ℕ} {i : BinIndex m} {x y : ℝ}
    (hx : x ∈ bin m i) (hc : x ∈ centralInterval m)
    (hy : y ∈ closure (bin m i)) :
    dist x y ≤ 1 / ((m : ℝ) + 1) := by
  have hi : i.val ≠ 0 := by
    intro h
    have : x < -(m : ℝ) := by simpa [bin, h] using hx
    exact this.not_ge hc.1.le
  have hj : i.val ≠ 2 * m * (m + 1) + 1 := by
    intro h
    have : (m : ℝ) ≤ x := by simpa [bin, hi, h] using hx
    exact hc.2.not_ge this
  rw [bin, if_neg hi, if_neg hj] at hx hy
  have hbounds := closure_minimal Ico_subset_Icc_self isClosed_Icc hy
  have hwidth : gridEdge m i.val - gridEdge m (i.val - 1) = 1 / ((m : ℝ) + 1) := by
    simp only [gridEdge, Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
    ring
  rw [Real.dist_eq, ← hwidth, abs_le]
  exact ⟨by linarith [hbounds.2, hx.1], by linarith [hbounds.1, hx.2]⟩

private theorem possibleMass_le_thickening_add_tail (m : ℕ) (E : Set (ℝ × ℝ))
    (π : ProbabilityMeasure (ℝ × ℝ)) (w : BinIndex m → BinIndex m → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hfst : (π : Measure (ℝ × ℝ)).map Prod.fst = standardNormal)
    (hsnd : (π : Measure (ℝ × ℝ)).map Prod.snd = standardNormal)
    (hcell : ∀ i j, (π : Measure (ℝ × ℝ)) (bin m i ×ˢ bin m j) = ENNReal.ofReal (w i j))
    (δ : ℝ) (hδ : 1 / ((m : ℝ) + 1) ≤ δ) :
    possibleMass E m w ≤ (π : Measure (ℝ × ℝ)).real (Metric.cthickening δ E) +
      2 * standardNormal.real (centralInterval m)ᶜ := by
  classical
  let A : BinIndex m → BinIndex m → Set (ℝ × ℝ) := fun i j =>
    if CellMeets E m i j then bin m i ×ˢ bin m j else ∅
  have hA : ∀ i j, MeasurableSet (A i j) := by
    intro i j
    unfold A
    split_ifs
    · exact (measurable_bin m i).prod (measurable_bin m j)
    · exact MeasurableSet.empty
  have hsub : ∀ i j, A i j ⊆ bin m i ×ˢ bin m j := by
    intro i j
    unfold A
    split_ifs
    · exact subset_rfl
    · exact empty_subset _
  have hd₁ (i : BinIndex m) : Pairwise (Disjoint on A i) :=
    fun j k hjk => (row_disjoint m i hjk).mono (hsub i j) (hsub i k)
  have hd₂ : Pairwise (Disjoint on fun i => ⋃ j, A i j) := by
    intro i k hik
    refine disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz'
    exact (disjoint_left.1 (bin_disjoint m hik)) (hsub i j hj).1 (hsub k l hl).1
  let N := Metric.cthickening δ E
  let T := (centralInterval m)ᶜ
  have himage : (⋃ i, ⋃ j, A i j) ⊆ N ∪ (Prod.fst ⁻¹' T ∪ Prod.snd ⁻¹' T) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨j, hz⟩ := mem_iUnion.1 hi
    by_cases hx : z.1 ∈ centralInterval m
    · by_cases hy : z.2 ∈ centralInterval m
      · apply Or.inl
        have hz' := hsub i j hz
        unfold A at hz
        split_ifs at hz with h
        · obtain ⟨y, hycell, hyE⟩ := h
          refine Metric.mem_cthickening_of_dist_le z y δ E hyE ?_
          rw [Prod.dist_eq]
          exact max_le (le_trans (bin_dist_le_of_central hz'.1 hx hycell.1) hδ)
            (le_trans (bin_dist_le_of_central hz'.2 hy hycell.2) hδ)
        · exact False.elim hz
      · exact Or.inr (Or.inr hy)
    · exact Or.inr (Or.inl hx)
  have hT : MeasurableSet T := measurableSet_Ioo.compl
  calc
    possibleMass E m w = ∑ i, ∑ j, (π : Measure (ℝ × ℝ)).real (A i j) := by
      unfold possibleMass
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold A
      split_ifs
      · rw [measureReal_def, hcell, ENNReal.toReal_ofReal (hw i j)]
      · simp
    _ = ∑ i, (π : Measure (ℝ × ℝ)).real (⋃ j, A i j) := by
      exact Finset.sum_congr rfl fun i _ => (measureReal_iUnion_fintype (hd₁ i) (hA i)).symm
    _ = (π : Measure (ℝ × ℝ)).real (⋃ i, ⋃ j, A i j) :=
      (measureReal_iUnion_fintype hd₂ (fun i => MeasurableSet.iUnion (hA i))).symm
    _ ≤ (π : Measure (ℝ × ℝ)).real (N ∪ (Prod.fst ⁻¹' T ∪ Prod.snd ⁻¹' T)) :=
      measureReal_mono himage
    _ ≤ (π : Measure (ℝ × ℝ)).real N + 2 * standardNormal.real T := by
      refine (measureReal_union_le _ _).trans (add_le_add_right ?_ _)
      calc
        (π : Measure (ℝ × ℝ)).real (Prod.fst ⁻¹' T ∪ Prod.snd ⁻¹' T)
            ≤ (π : Measure (ℝ × ℝ)).real (Prod.fst ⁻¹' T) +
              (π : Measure (ℝ × ℝ)).real (Prod.snd ⁻¹' T) := measureReal_union_le _ _
        _ = 2 * standardNormal.real T := by
          rw [← map_measureReal_apply measurable_fst hT, ← map_measureReal_apply measurable_snd hT,
            hfst, hsnd, two_mul]

private theorem weak_limit_keeps_grid_mass (w : (m : ℕ) → BinIndex m → BinIndex m → ℝ)
    (hw : ∀ m, HasNormalBinMasses m (w m)) :
    ∃ ν : ProbabilityMeasure (ℝ × ℝ),
      (ν : Measure (ℝ × ℝ)).map Prod.fst = standardNormal ∧
      (ν : Measure (ℝ × ℝ)).map Prod.snd = standardNormal ∧
      ∀ E : Set (ℝ × ℝ), IsClosed E → ∀ p : ℝ,
        (∀ᶠ m in atTop, p ≤ possibleMass E m (w m)) → p ≤ (ν : Measure (ℝ × ℝ)).real E := by
  choose π hfst hsnd hcell using fun m => realize_grid m (w m) (hw m)
  obtain ⟨ν, φ, hφ, hconv, hν₁, hν₂⟩ :=
    Mo56968Compact.exists_weak_limit_of_fixed_marginals π hfst hsnd
  refine ⟨ν, hν₁, hν₂, ?_⟩
  intro E hE p hp
  apply le_of_forall_lt_imp_le_of_dense
  intro q hq
  have hpositive (δ : ℝ) (hδ : 0 < δ) :
      ENNReal.ofReal q ≤ (ν : Measure (ℝ × ℝ)) (Metric.cthickening δ E) := by
    apply Mo56968Compact.limit_keeps_mass_on_closed hconv Metric.isClosed_cthickening
    have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hmesh : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hφ'.eventually hp,
      hφ'.eventually (hmesh.eventually (Iio_mem_nhds hδ)),
      hφ'.eventually (tendsto_outside.eventually (Iio_mem_nhds (show 0 < (p - q) / 2 by linarith)))]
      with n hn hmesh' hout
    have hb := possibleMass_le_thickening_add_tail (φ n) E (π (φ n)) (w (φ n)) (hw (φ n)).1
      (hfst (φ n)) (hsnd (φ n)) (hcell (φ n)) δ (le_of_lt hmesh')
    apply ENNReal.ofReal_le_of_le_toReal
    change q ≤ ((π (φ n) : Measure (ℝ × ℝ)).real (Metric.cthickening δ E))
    change p ≤ possibleMass E (φ n) (w (φ n)) at hn
    change standardNormal.real (centralInterval (φ n))ᶜ < (p - q) / 2 at hout
    linarith
  have ht := tendsto_measure_cthickening_of_isClosed (μ := (ν : Measure (ℝ × ℝ)))
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ hE
  have hqE : ENNReal.ofReal q ≤ (ν : Measure (ℝ × ℝ)) E := by
    apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    have he : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact he.mono fun δ hδ => hpositive δ hδ
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hqE

theorem coupling_of_closed_grids {E : Set (ℝ × ℝ)} (hE : IsClosed E)
    (h : ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ,
      HasNormalBinMasses m w ∧ possibleMass E m w = 1) : SupportsCoupling E := by
  choose w hw hmass using h
  obtain ⟨ν, hfst, hsnd, hbound⟩ := weak_limit_keeps_grid_mass w hw
  have hm := hbound E hE 1 (Eventually.of_forall fun m => (hmass m).ge)
  exact ⟨ν, hfst, hsnd, le_antisymm prob_le_one (by simpa using ENNReal.ofReal_le_of_le_toReal hm)⟩

theorem coupling_of_compact_grids {E : Set (ℝ × ℝ)} {K : ℕ → Set (ℝ × ℝ)}
    (hK : ∀ k, IsCompact (K k) ∧ K k ⊆ E)
    (h : ∀ m : ℕ, ∃ w : BinIndex m → BinIndex m → ℝ, HasNormalBinMasses m w ∧
      ∀ k ≤ m, 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ possibleMass (K k) m w) :
    SupportsCoupling E := by
  choose w hw hmass using h
  obtain ⟨ν, hfst, hsnd, hbound⟩ := weak_limit_keeps_grid_mass w hw
  have hm (k : ℕ) : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ (ν : Measure (ℝ × ℝ)).real E :=
    (hbound (K k) (hK k).1.isClosed _ (eventually_atTop.2 ⟨k, fun m hm => hmass m k hm⟩)).trans
      (measureReal_mono (hK k).2)
  have hlim : Tendsto (fun k : ℕ => 1 - (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 1) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa using (hp.comp (tendsto_add_atTop_nat 1)).const_sub 1
  have hE := le_of_tendsto' hlim hm
  exact ⟨ν, hfst, hsnd, le_antisymm prob_le_one (by simpa using ENNReal.ofReal_le_of_le_toReal hE)⟩


end Mo56968Grid

namespace Mo56968Quantile

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

private theorem continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ : ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hl : Function.leftLim (cdf μ : ℝ → ℝ) x = cdf μ x := by
    have hd := (cdf μ).measure_singleton x
    rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at hd
    exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) (sub_nonpos.mp hd)
  apply continuousAt_iff_continuous_left'_right'.2
  exact ⟨(monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq.2 hl,
    ((cdf μ).right_continuous' x).mono Ioi_subset_Ici_self⟩

private noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf (cdf μ ⁻¹' Ici u) else 0

private theorem quantile_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf μ (quantile μ u) = u ∧ ∀ x : ℝ, quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  obtain ⟨l, hl⟩ := (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)
    |>.exists
  obtain ⟨r, hr⟩ := (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)
    |>.exists
  have hlr : l ≤ r :=
    le_of_not_gt fun h => (not_lt_of_ge ((monotone_cdf μ) h.le)) (lt_trans hl hr)
  let S := cdf μ ⁻¹' Ici u
  have hS : S.Nonempty := ⟨r, hr.le⟩
  have hb : BddBelow S := ⟨l, fun z hz =>
    le_of_not_gt fun h => (not_lt_of_ge (show u ≤ cdf μ z from hz))
      ((monotone_cdf μ) h.le |>.trans_lt hl)⟩
  have hclosed : IsClosed S := isClosed_Ici.preimage (continuous_cdf μ)
  have hmin := hclosed.csInf_mem hS hb
  have hq : quantile μ u = sInf S := if_pos hu
  obtain ⟨z, _, hz⟩ :=
    intermediate_value_Icc hlr (continuous_cdf μ).continuousOn (show u ∈ Icc (cdf μ l) (cdf μ r) from
      ⟨hl.le, hr.le⟩)
  have hzS : z ∈ S := by show u ≤ cdf μ z; rw [hz]
  refine ⟨?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [hq]
    exact le_antisymm (((monotone_cdf μ) (csInf_le hb hzS)).trans_eq hz) hmin
  · rw [hq] at hx
    exact (show u ≤ cdf μ (sInf S) from hmin).trans ((monotone_cdf μ) hx)
  · rw [hq]
    exact csInf_le hb hx

private theorem measurable_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Measurable (quantile μ) := by
  apply measurable_of_Iic
  intro x
  let D := Ioo (0 : ℝ) 1
  have he : quantile μ ⁻¹' Iic x = (D ∩ Iic (cdf μ x)) ∪ (if 0 ≤ x then Dᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ D
    · have h := (quantile_spec μ hu).2 x
      change quantile μ u ≤ x ↔ u ∈ (D ∩ Iic (cdf μ x)) ∪ (if 0 ≤ x then Dᶜ else ∅)
      by_cases hx : 0 ≤ x <;> simp [h, hu, hx]
    · change quantile μ u ≤ x ↔ u ∈ (D ∩ Iic (cdf μ x)) ∪ (if 0 ≤ x then Dᶜ else ∅)
      have hq : quantile μ u = 0 := if_neg hu
      by_cases hx : 0 ≤ x <;> simp [hq, hu, hx]
  rw [he]
  apply (measurableSet_Ioo.inter measurableSet_Iic).union
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

theorem map_quantile_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (volume.restrict (Ioc (0 : ℝ) 1)).map (quantile μ) = μ := by
  have hm := measurable_quantile μ
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  have : IsProbabilityMeasure ((volume.restrict (Ioc (0 : ℝ) 1)).map (quantile μ)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_Iic
  intro x
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    ← ofReal_cdf]
  have hlow : Ioo (0 : ℝ) (cdf μ x) ⊆ quantile μ ⁻¹' Iic x ∩ Ioo 0 1 := by
    intro u hu
    have h01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le (cdf_le_one μ x)⟩
    exact ⟨((quantile_spec μ h01).2 x).2 hu.2.le, h01⟩
  have hhigh : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 ⊆ Ioc 0 (cdf μ x) := by
    rintro u ⟨hx, hu⟩
    exact ⟨hu.1, ((quantile_spec μ hu).2 x).1 hx⟩
  have hl := measure_mono (μ := (volume : Measure ℝ)) hlow
  have hh := measure_mono (μ := (volume : Measure ℝ)) hhigh
  rw [Real.volume_Ioo, sub_zero] at hl
  rw [Real.volume_Ioc, sub_zero] at hh
  exact le_antisymm hh hl


open OMA.S_mo_56968 (openEndedStrip)

theorem half_quantile_coupling (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a : ℝ) (hgap : ∀ x y : ℝ, x ≤ y → y - x < a → μ.real (Icc x y) < 1 / 2) :
    ∃ π : Measure (ℝ × ℝ), π.map Prod.fst = μ ∧ π.map Prod.snd = μ ∧ π (openEndedStrip a) = 1 := by
  let L := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  let R := volume.restrict (Ioc (1 / 2 : ℝ) 1)
  let d : ℝ → ℝ := fun u => u + 1 / 2
  let Q := quantile μ
  let f : ℝ → ℝ × ℝ := fun u => (Q u, Q (d u))
  let g : ℝ → ℝ × ℝ := fun u => (Q (d u), Q u)
  have hd : Measurable d := by unfold d; fun_prop
  have hQ : Measurable Q := measurable_quantile μ
  have hf : Measurable f := hQ.prodMk (hQ.comp hd)
  have hg : Measurable g := (hQ.comp hd).prodMk hQ
  have htrans : L.map d = R := by
    have he : d ⁻¹' Ioc (1 / 2 : ℝ) 1 = Ioc 0 (1 / 2) := by
      ext x
      change (1 / 2 < x + 1 / 2 ∧ x + 1 / 2 ≤ 1) ↔ (0 < x ∧ x ≤ 1 / 2)
      constructor <;> (rintro ⟨h₁, h₂⟩; constructor <;> linarith)
    unfold L R
    rw [← he, ← Measure.restrict_map hd measurableSet_Ioc]
    rw [show (volume : Measure ℝ).map d = volume from map_add_right_eq_self volume (1 / 2)]
  have hsplit : L + R = volume.restrict (Ioc (0 : ℝ) 1) := by
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
      disjoint_left.2 fun _ h₁ h₂ => h₂.1.not_ge h₁.2
    unfold L R
    rw [← Measure.restrict_union hdisj measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  have hmarg : L.map Q + L.map (Q ∘ d) = μ := by
    rw [← Measure.map_map hQ hd, htrans, ← Measure.map_add _ _ hQ, hsplit]
    exact map_quantile_uniform μ
  have hfst₁ : (L.map f).map Prod.fst = L.map Q := Measure.map_map measurable_fst hf
  have hfst₂ : (L.map g).map Prod.fst = L.map (Q ∘ d) := Measure.map_map measurable_fst hg
  have hsnd₁ : (L.map f).map Prod.snd = L.map (Q ∘ d) := Measure.map_map measurable_snd hf
  have hsnd₂ : (L.map g).map Prod.snd = L.map Q := Measure.map_map measurable_snd hg
  have hfst : (L.map f + L.map g).map Prod.fst = μ := by
    rwa [Measure.map_add _ _ measurable_fst, hfst₁, hfst₂]
  have hsnd : (L.map f + L.map g).map Prod.snd = μ := by
    rwa [Measure.map_add _ _ measurable_snd, hsnd₁, hsnd₂, add_comm]
  have hE : MeasurableSet (openEndedStrip a) :=
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs).measurableSet
  have hdist (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) : a ≤ Q (d u) - Q u := by
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
    have hd' : d u ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [d]; linarith [hu.1],
      by dsimp [d]; linarith [hu.2]⟩
    have hQu : cdf μ (Q u) = u := (quantile_spec μ hu').1
    have hQd : cdf μ (Q (d u)) = d u := (quantile_spec μ hd').1
    have hle : Q u ≤ Q (d u) := by
      apply ((quantile_spec μ hu').2 _).2
      rw [hQd]
      dsimp [d]
      linarith
    have hmass : μ.real (Icc (Q u) (Q (d u))) = 1 / 2 := by
      rw [← measureReal_congr Ioc_ae_eq_Icc,
        ← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic,
        ← cdf_eq_real, ← cdf_eq_real, hQu, hQd]
      dsimp [d]
      ring
    exact le_of_not_gt fun h => (hgap _ _ hle h).ne hmass
  have hae : ∀ᵐ u ∂L, u ∈ Ioo (0 : ℝ) (1 / 2) := by
    unfold L
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hmass {h : ℝ → ℝ × ℝ} (hh : Measurable h)
      (hmem : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), h u ∈ openEndedStrip a) :
      L.map h (openEndedStrip a) = L univ := by
    rw [Measure.map_apply hh hE]
    apply measure_congr
    filter_upwards [hae] with u hu
    exact propext (iff_of_true (hmem u hu) (mem_univ u))
  have hfm := hmass hf (fun u hu => by
    change a ≤ |Q u - Q (d u)|
    exact (hdist u hu).trans (by simpa only [neg_sub] using neg_le_abs (Q u - Q (d u))))
  have hgm := hmass hg (fun u hu => (hdist u hu).trans (le_abs_self _))
  have htotal : (L.map f + L.map g) univ = 1 := by
    calc
      _ = ((L.map f + L.map g).map Prod.fst) univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [hfst, measure_univ]
  refine ⟨L.map f + L.map g, hfst, hsnd, ?_⟩
  rw [Measure.add_apply, hfm, hgm]
  simpa only [Measure.add_apply, Measure.map_apply hf MeasurableSet.univ,
    Measure.map_apply hg MeasurableSet.univ, preimage_univ] using htotal


end Mo56968Quantile

namespace Mo56968Tail

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators

private noncomputable def normalDensity : ℝ → ℝ := gaussianPDFReal 0 1

private theorem density_nonneg (x : ℝ) : 0 ≤ normalDensity x :=
  gaussianPDFReal_nonneg 0 1 x

private theorem density_antitone : AntitoneOn normalDensity (Ici 0) := by
  intro x hx y _ hxy
  simp only [normalDensity, gaussianPDFReal_def, sub_zero, NNReal.coe_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  have hsq := pow_le_pow_left₀ (show 0 ≤ x from hx) hxy 2
  linarith

private theorem density_tendsto_zero : Tendsto normalDensity atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    refine eventually_atTop.2 ⟨max 2 b, fun x hx => ?_⟩
    have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
    have hbx : b ≤ x := (le_max_right _ _).trans hx
    have hxx : 0 ≤ x * (x - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have ht : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hs
  have hh := (Real.tendsto_exp_atBot.comp ht).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  simpa [normalDensity, gaussianPDFReal_def, Function.comp_def, neg_div] using hh

private noncomputable def stripeSample (a x : ℝ) (n : ℕ) : ℝ :=
  normalDensity (x + ((n : ℝ) + 1) * a)

private theorem stripeSample_antitone {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Antitone (stripeSample a x) := by
  intro i j hij
  have hcast : (i : ℝ) ≤ j := by exact_mod_cast hij
  apply density_antitone
  · show 0 ≤ x + ((i : ℝ) + 1) * a
    positivity
  · show 0 ≤ x + ((j : ℝ) + 1) * a
    positivity
  · gcongr

private noncomputable def stripeTerm (a x : ℝ) (n : ℕ) : ℝ :=
  stripeSample a x (2 * n) - stripeSample a x (2 * n + 1)

/-- Density at the lower endpoint of a tail pair with displacement `a`. -/
noncomputable def stripeDensity (a x : ℝ) : ℝ := ∑' n, stripeTerm a x n

theorem measurable_stripeDensity (a : ℝ) : Measurable (stripeDensity a) := by
  unfold stripeDensity
  apply Measurable.tsum
  intro n
  unfold stripeTerm stripeSample normalDensity
  fun_prop

private theorem stripeTerm_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ stripeTerm a x n :=
  sub_nonneg.2 (stripeSample_antitone ha hx (Nat.le_succ _))

private theorem sum_stripeTerm_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (n : ℕ) :
    (∑ k ∈ Finset.range n, stripeTerm a x k) ≤ stripeSample a x 0 - stripeSample a x (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hh : stripeSample a x (2 * (n + 1)) ≤ stripeSample a x (2 * n + 1) :=
      stripeSample_antitone ha hx (by omega)
    rw [show stripeTerm a x n = stripeSample a x (2 * n) - stripeSample a x (2 * n + 1) from rfl]
    linarith only [ih, hh]

private theorem summable_stripeTerm {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Summable (stripeTerm a x) :=
  summable_of_sum_range_le (stripeTerm_nonneg ha hx) fun n =>
    (sum_stripeTerm_le ha hx n).trans (sub_le_self _ (density_nonneg _))

theorem stripeDensity_bounds {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ stripeDensity a x ∧ stripeDensity a x ≤ normalDensity (x + a) := by
  refine ⟨tsum_nonneg (stripeTerm_nonneg ha hx), ?_⟩
  have hb := Real.tsum_le_of_sum_range_le (stripeTerm_nonneg ha hx) fun n =>
    (sum_stripeTerm_le ha hx n).trans (sub_le_self _ (density_nonneg _))
  simpa [stripeDensity, stripeSample] using hb

theorem stripeDensity_balance {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    stripeDensity a x + stripeDensity a (x + a) = normalDensity (x + a) := by
  have hshift (n : ℕ) : stripeSample a (x + a) n = stripeSample a x (n + 1) := by
    unfold stripeSample
    push_cast
    congr 1
    ring
  have hs := (summable_stripeTerm ha.le hx).hasSum.add
    (summable_stripeTerm ha.le (show 0 ≤ x + a by positivity)).hasSum
  change HasSum (fun n => stripeTerm a x n + stripeTerm a (x + a) n)
    (stripeDensity a x + stripeDensity a (x + a)) at hs
  have hpt (n : ℕ) : stripeTerm a x n + stripeTerm a (x + a) n =
      stripeSample a x (2 * n) - stripeSample a x (2 * (n + 1)) := by
    simp only [stripeTerm, hshift]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    ring
  simp_rw [hpt] at hs
  have hlim : Tendsto (fun n : ℕ => stripeSample a x (2 * n)) atTop (𝓝 0) := by
    apply density_tendsto_zero.comp
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - x) / a)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hb : b - x < (N : ℝ) * a := (div_lt_iff₀ ha).1 hN
    have hp : (N : ℝ) * a ≤ ((↑(2 * n) : ℝ) + 1) * a := by
      push_cast
      have hn₀ : 0 ≤ (n : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) ha.le
    linarith
  have ht := (tendsto_const_nhds (x := stripeSample a x 0)).sub hlim
  have ht' : Tendsto (fun n => ∑ k ∈ Finset.range n,
      (stripeSample a x (2 * k) - stripeSample a x (2 * (k + 1)))) atTop
      (𝓝 (stripeSample a x 0)) := by
    simp only [sub_zero] at ht
    refine ht.congr fun n => ?_
    exact (Finset.sum_range_sub' (fun k => stripeSample a x (2 * k)) n).symm
  have hres := tendsto_nhds_unique hs.tendsto_sum_nat ht'
  simpa [stripeSample] using hres


open scoped ENNReal
open OMA.S_mo_56968 (standardNormal finiteStrip rightTail)

private theorem mapped_density {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hmap : (volume : Measure ℝ).map f = volume) (hfg : Function.LeftInverse g f)
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    ((volume : Measure ℝ).withDensity ρ).map f = volume.withDensity (ρ ∘ g) := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  have he := setLIntegral_map (μ := (volume : Measure ℝ)) hs (hρ.comp hg) hf
  rw [hmap] at he
  have hgfix (x : ℝ) : g (f x) = x := hfg x
  simpa only [Function.comp_def, hgfix] using he.symm

private theorem normalDensity_even (x : ℝ) : normalDensity (-x) = normalDensity x := by
  simp [normalDensity, gaussianPDFReal_def]

/-- Use only the right tail to create a right-hand pairing, and reflect it for the left tail. -/
theorem gaussian_tail_repair {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : 2 * a ≤ b) :
    ∃ γ : Measure (ℝ × ℝ),
      let τ := γ.map Prod.fst
      γ.map Prod.snd = τ ∧ τ ≤ standardNormal ∧
        γ (finiteStrip a b) = τ univ ∧
        (standardNormal - τ) (Icc (-(b / 2)) (b / 2))ᶜ = 0 ∧
        τ.real univ ≤ 4 * rightTail (b / 2) := by
  let B := b / 2
  have hB : a ≤ B := by dsimp [B]; linarith
  let R : ℝ → ℝ≥0∞ := fun x => if B - a < x then ENNReal.ofReal (stripeDensity a x) else 0
  let S : ℝ → ℝ≥0∞ := fun x => R (x - a)
  let P : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (normalDensity x)
  have hR : Measurable R := by
    change Measurable (fun x => if x ∈ Ioi (B - a) then ENNReal.ofReal (stripeDensity a x) else 0)
    exact (measurable_stripeDensity a).ennreal_ofReal.piecewise measurableSet_Ioi measurable_const
  have hS : Measurable S := hR.comp (by fun_prop)
  have hμ : standardNormal = (volume : Measure ℝ).withDensity P := by
    exact gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hzero (x : ℝ) (hx : x ≤ 0) : R x + S x = 0 := by
    have hr : ¬ B - a < x := by linarith
    have hs : ¬ B - a < x - a := by linarith
    simp only [R, S, if_neg hr, if_neg hs, add_zero]
  have hhigh (x : ℝ) (hx : B < x) : R x + S x = P x := by
    have hr : B - a < x := by linarith
    have hs : B - a < x - a := by linarith
    have hx' : 0 ≤ x - a := by linarith
    have hx₀ : 0 ≤ x := by linarith
    have hbal := stripeDensity_balance ha hx'
    rw [sub_add_cancel] at hbal
    simp only [R, S, P, if_pos hr, if_pos hs]
    rw [← ENNReal.ofReal_add (stripeDensity_bounds ha.le hx₀).1
      (stripeDensity_bounds ha.le hx').1, add_comm, hbal]
  have hright (x : ℝ) : R x + S x ≤ P x := by
    by_cases hx : B < x
    · rw [hhigh x hx]
    have hs : ¬ B - a < x - a := by linarith
    by_cases hr : B - a < x
    · have hx' : 0 ≤ x := by linarith
      have hinc : x ≤ x + a := by linarith
      simp only [R, S, P, if_pos hr, if_neg hs, add_zero]
      exact ENNReal.ofReal_le_ofReal ((stripeDensity_bounds ha.le hx').2.trans
        (density_antitone hx' (hx'.trans hinc) hinc))
    · simp only [R, S, if_neg hr, if_neg hs, add_zero, zero_le]
  have hPneg (x : ℝ) : P (-x) = P x := congrArg ENNReal.ofReal (normalDensity_even x)
  let T : ℝ → ℝ≥0∞ := fun x => (R x + S x) + (R (-x) + S (-x))
  have hle (x : ℝ) : T x ≤ P x := by
    by_cases hx : 0 ≤ x
    · have hz := hzero (-x) (by linarith)
      simpa only [T, hz, add_zero] using hright x
    · have hz := hzero x (by linarith)
      simpa only [T, hz, zero_add, hPneg] using hright (-x)
  have houter (x : ℝ) (hx : x ∈ (Icc (-B) B)ᶜ) : T x = P x := by
    by_cases hr : B < x
    · have hz := hzero (-x) (by linarith)
      simpa only [T, hz, add_zero] using hhigh x hr
    · have hl : B < -x := by
        by_contra h
        exact hx ⟨by linarith [le_of_not_gt h], le_of_not_gt hr⟩
      have hz := hzero x (by linarith)
      simpa only [T, hz, zero_add, hPneg] using hhigh (-x) hl
  let ρ : Measure ℝ := volume.withDensity R
  let τ : Measure ℝ := volume.withDensity T
  let d : ℝ → ℝ := fun x => x + a
  let e : ℝ → ℝ := fun x => -x
  have hd : Measurable d := by unfold d; fun_prop
  have he : Measurable e := by unfold e; fun_prop
  have hneg : (volume : Measure ℝ).map e = volume := Measure.map_neg_eq_self volume
  have hρshift : ρ.map d = volume.withDensity S := by
    exact mapped_density hd (by fun_prop) (map_add_right_eq_self volume a)
      (show Function.LeftInverse (fun x : ℝ => x - a) d from fun x => add_sub_cancel_right x a) hR
  have hρneg : ρ.map e = volume.withDensity (R ∘ e) :=
    mapped_density he he hneg (fun x => neg_neg x) hR
  have hShiftNeg : (ρ.map d).map e = volume.withDensity (S ∘ e) := by
    rw [hρshift]
    exact mapped_density he he hneg (fun x => neg_neg x) hS
  have hsum : ρ + ρ.map d + (ρ.map e + (ρ.map d).map e) = τ := by
    rw [hShiftNeg, hρshift, hρneg]
    change (volume : Measure ℝ).withDensity R + volume.withDensity S +
      (volume.withDensity (R ∘ e) + volume.withDensity (S ∘ e)) = volume.withDensity T
    rw [← withDensity_add_left hR, ← withDensity_add_left (hR.comp he),
      ← withDensity_add_left (hR.add hS)]
    rfl
  have hdom : τ ≤ standardNormal := by
    rw [hμ]
    exact withDensity_mono (Eventually.of_forall hle)
  have hD : MeasurableSet (Icc (-B) B)ᶜ := measurableSet_Icc.compl
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have : IsFiniteMeasure τ := isFiniteMeasure_of_le standardNormal hdom
  have hresidual : (standardNormal - τ) (Icc (-B) B)ᶜ = 0 := by
    rw [Measure.sub_apply hD hdom]
    rw [show standardNormal (Icc (-B) B)ᶜ = τ (Icc (-B) B)ᶜ by
      rw [hμ, show τ = volume.withDensity T from rfl, withDensity_apply _ hD, withDensity_apply _ hD]
      exact setLIntegral_congr_fun hD fun x hx => (houter x hx).symm]
    exact tsub_self _
  have hmρ : ρ univ ≤ standardNormal (Ioi B) := by
    have hshift_le : ρ.map d ≤ standardNormal.restrict (Ioi B) := by
      rw [hρshift, hμ, restrict_withDensity measurableSet_Ioi, ← withDensity_indicator measurableSet_Ioi]
      apply withDensity_mono
      filter_upwards [] with x
      by_cases hx : x ∈ Ioi B
      · rw [indicator_of_mem hx]
        exact (le_add_of_nonneg_left zero_le).trans (hright x)
      · have hs : ¬ B - a < x - a := by
          intro hh
          exact hx (by change B < x; linarith)
        simp only [S, R, if_neg hs, indicator_of_notMem hx, le_rfl]
    have hh := hshift_le univ
    rw [Measure.map_apply hd MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at hh
    exact hh
  have hmτ : τ.real univ ≤ 4 * rightTail B := by
    have hρfinite : ρ univ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top _ _) hmρ
    have hm : τ univ = (ρ univ + ρ univ) + (ρ univ + ρ univ) := by
      rw [← hsum]
      simp only [Measure.add_apply, Measure.map_apply he MeasurableSet.univ,
        Measure.map_apply hd MeasurableSet.univ, preimage_univ]
    have hreal : (ρ univ).toReal ≤ rightTail B :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmρ
    rw [measureReal_def, hm, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hρfinite,hρfinite⟩)
      (ENNReal.add_ne_top.2 ⟨hρfinite,hρfinite⟩), ENNReal.toReal_add hρfinite hρfinite]
    linarith
  let f₁ : ℝ → ℝ × ℝ := fun x => (x, d x)
  let f₂ : ℝ → ℝ × ℝ := fun x => (d x, x)
  let f₃ : ℝ → ℝ × ℝ := fun x => (e x, e (d x))
  let f₄ : ℝ → ℝ × ℝ := fun x => (e (d x), e x)
  have hf₁ : Measurable f₁ := measurable_id.prodMk hd
  have hf₂ : Measurable f₂ := hd.prodMk measurable_id
  have hf₃ : Measurable f₃ := he.prodMk (he.comp hd)
  have hf₄ : Measurable f₄ := (he.comp hd).prodMk he
  let γ := (ρ.map f₁ + ρ.map f₂) + (ρ.map f₃ + ρ.map f₄)
  have hγfst : γ.map Prod.fst = τ := by
    simp only [γ, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hf₁,
      Measure.map_map measurable_fst hf₂, Measure.map_map measurable_fst hf₃,
      Measure.map_map measurable_fst hf₄]
    change ρ.map id + ρ.map d + (ρ.map e + ρ.map (e ∘ d)) = τ
    rw [Measure.map_id, ← Measure.map_map he hd, hsum]
  have hγsnd : γ.map Prod.snd = τ := by
    simp only [γ, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hf₁,
      Measure.map_map measurable_snd hf₂, Measure.map_map measurable_snd hf₃,
      Measure.map_map measurable_snd hf₄]
    change ρ.map d + ρ.map id + (ρ.map (e ∘ d) + ρ.map e) = τ
    rw [add_comm (ρ.map d), add_comm (ρ.map (e ∘ d)), Measure.map_id,
      ← Measure.map_map he hd, hsum]
  have hF : MeasurableSet (finiteStrip a b) := by
    have hc : Continuous (fun z : ℝ × ℝ => |z.1 - z.2|) :=
      (continuous_fst.sub continuous_snd).abs
    exact ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).measurableSet
  have hfull {f : ℝ → ℝ × ℝ} (hf : Measurable f)
      (hall : ∀ x, |(f x).1 - (f x).2| = a) :
      (ρ.map f) (finiteStrip a b) = (ρ.map f) univ := by
    have heq : f ⁻¹' finiteStrip a b = univ := by
      ext x
      change (a ≤ |(f x).1 - (f x).2| ∧ |(f x).1 - (f x).2| ≤ b) ↔ x ∈ univ
      rw [hall x]
      simp [hab.le]
    rw [Measure.map_apply hf hF, Measure.map_apply hf MeasurableSet.univ, heq, preimage_univ]
  have hfull₁ := hfull hf₁ (fun x => by change |x - (x + a)| = a; rw [show x - (x+a) = -a by ring, abs_neg, abs_of_pos ha])
  have hfull₂ := hfull hf₂ (fun x => by change |x + a - x| = a; rw [show x+a-x = a by ring, abs_of_pos ha])
  have hfull₃ := hfull hf₃ (fun x => by change |-x - -(x + a)| = a; rw [show -x - -(x+a) = a by ring, abs_of_pos ha])
  have hfull₄ := hfull hf₄ (fun x => by change |-(x + a) - -x| = a; rw [show -(x+a) - -x = -a by ring, abs_neg, abs_of_pos ha])
  refine ⟨γ, ?_⟩
  rw [hγfst]
  refine ⟨hγsnd, hdom, ?_, hresidual, hmτ⟩
  rw [← hγfst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  simp only [γ, Measure.add_apply, hfull₁, hfull₂, hfull₃, hfull₄]


end Mo56968Tail

namespace Mo56968Assembly

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_56968
open Mo56968Analytic Mo56968Grid Mo56968Quantile

theorem openEnded_sufficient {a : ℝ} (hc : centerMass a ≤ 1 / 2) :
    SupportsCoupling (openEndedStrip a) := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have : NullSingletonClass standardNormal := nullSingletonClass_gaussianReal one_ne_zero
  apply half_quantile_coupling standardNormal a
  intro x y hxy hlen
  have hai : 0 ≤ a := (sub_nonneg.2 hxy).trans hlen.le
  exact (normal_interval_le_centerMass hxy).trans_lt
    ((strictMonoOn_centerMass (sub_nonneg.2 hxy) hai hlen).trans_le hc)

theorem main_of_finite_strip_bound
    (hfinite : ∀ a b : ℝ, 0 ≤ a → a < b → 2 * a ≤ b →
      2 * centerMass a + 4 * rightTail (b / 2) ≤ 1 → SupportsCoupling (finiteStrip a b)) :
    type_of% @OMA.S_mo_56968.main := by
  refine ⟨?_, ?_, unique_center, ?_, ?_, fun a b => finite_necessary, hfinite⟩
  · intro E hE
    exact ⟨fun h m => feasible_grid_of_coupling h m, coupling_of_closed_grids hE⟩
  · intro E hE
    refine ⟨compact_grids_of_coupling hE, ?_⟩
    rintro ⟨K, _, hK, h⟩
    exact coupling_of_compact_grids hK h
  · intro a _
    exact ⟨openEnded_necessary, openEnded_sufficient⟩
  · intro a ha
    exact ⟨some_finite_necessary ha, some_finite_sufficient_of_bound hfinite ha⟩


open scoped ENNReal

private theorem finite_strip_of_zero {b : ℝ} (hb : 0 ≤ b) : SupportsCoupling (finiteStrip 0 b) := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  let d : ℝ → ℝ × ℝ := fun x => (x, x)
  have hd : Measurable d := by unfold d; fun_prop
  refine ⟨standardNormal.map d, ?_, ?_, ?_⟩
  · exact (Measure.map_map measurable_fst hd).trans Measure.map_id
  · exact (Measure.map_map measurable_snd hd).trans Measure.map_id
  · have hc : Continuous (fun z : ℝ × ℝ => |z.1 - z.2|) :=
      (continuous_fst.sub continuous_snd).abs
    have hclosed : IsClosed (finiteStrip 0 b) :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have he : d ⁻¹' finiteStrip 0 b = univ := by
      ext x
      simp [d, finiteStrip, hb]
    rw [Measure.map_apply hd hclosed.measurableSet, he, measure_univ]

theorem finite_sufficient_of_tail_repair {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbound : 2 * centerMass a + 4 * rightTail (b / 2) ≤ 1)
    (hrepair : 0 < a → ∃ γ : Measure (ℝ × ℝ),
      let τ := γ.map Prod.fst
      γ.map Prod.snd = τ ∧ τ ≤ standardNormal ∧
        γ (finiteStrip a b) = τ univ ∧
        (standardNormal - τ) (Icc (-(b / 2)) (b / 2))ᶜ = 0 ∧
        τ.real univ ≤ 4 * rightTail (b / 2)) :
    SupportsCoupling (finiteStrip a b) := by
  rcases ha.eq_or_lt with rfl | ha
  · exact finite_strip_of_zero hab.le
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have : NullSingletonClass standardNormal := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨γ, hsγ, hdom, hγ, houter, hmass⟩ := hrepair ha
  let τ := γ.map Prod.fst
  let ν := standardNormal - τ
  let M := ν univ
  let D := Icc (-(b / 2)) (b / 2)
  have : IsFiniteMeasure τ := isFiniteMeasure_of_le standardNormal hdom
  have hsplit : ν + τ = standardNormal := Measure.sub_add_cancel_of_le hdom
  have hle : ν ≤ standardNormal := Measure.sub_le
  have htotal : ν.real univ + τ.real univ = 1 := by
    rw [← measureReal_add_apply, hsplit, probReal_univ]
  have hνmass : 2 * centerMass a ≤ ν.real univ := by
    change τ.real univ ≤ _ at hmass
    linarith
  have hc : 0 < centerMass a := Mo56968Analytic.normal_Ioo_pos (by linarith)
  have hMpos : 0 < M.toReal := by
    change 0 < ν.real univ
    linarith
  have hM0 : M ≠ 0 := fun h => by simp [h] at hMpos
  have hMtop : M ≠ ∞ := measure_ne_top _ _
  let normalized := M⁻¹ • ν
  have : IsProbabilityMeasure normalized := ⟨by
    change M⁻¹ * M = 1
    exact ENNReal.inv_mul_cancel hM0 hMtop⟩
  have : NullSingletonClass normalized := ⟨fun x => by
    have hz : ν {x} = 0 := le_antisymm ((hle {x}).trans (by simp)) zero_le
    simp [normalized, hz]⟩
  obtain ⟨ω, hfst, hsnd, hopen⟩ := half_quantile_coupling normalized a (by
    intro x y hxy hgap
    have hdom' : ν.real (Icc x y) ≤ standardNormal.real (Icc x y) :=
      ENNReal.toReal_mono (measure_ne_top standardNormal _) (hle _)
    have hsmall := hdom'.trans_lt
      ((normal_interval_le_centerMass hxy).trans_lt
        (strictMonoOn_centerMass (sub_nonneg.2 hxy) ha.le hgap))
    change (M⁻¹ • ν).real (Icc x y) < 1 / 2
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
    apply (div_lt_iff₀ hMpos).2
    change ν.real (Icc x y) < 1 / 2 * ν.real univ
    linarith)
  have : IsProbabilityMeasure ω := ⟨by
    calc
      ω univ = (ω.map Prod.fst) univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [hfst, measure_univ]⟩
  have hDm : MeasurableSet D := measurableSet_Icc
  have hnormalizedouter : normalized Dᶜ = 0 := by
    change ν Dᶜ = 0 at houter
    simp [normalized, houter]
  have hnormalizedD : normalized D = 1 := (prob_compl_eq_zero_iff hDm).1 hnormalizedouter
  have hleft : ∀ᵐ z ∂ω, z.1 ∈ D := by
    apply (mem_ae_iff_prob_eq_one (measurable_fst hDm)).2
    rw [← Measure.map_apply measurable_fst hDm, hfst, hnormalizedD]
  have hright : ∀ᵐ z ∂ω, z.2 ∈ D := by
    apply (mem_ae_iff_prob_eq_one (measurable_snd hDm)).2
    rw [← Measure.map_apply measurable_snd hDm, hsnd, hnormalizedD]
  have hf : Continuous (fun z : ℝ × ℝ => |z.1 - z.2|) :=
    (continuous_fst.sub continuous_snd).abs
  have hmopen : MeasurableSet (openEndedStrip a) :=
    (isClosed_le continuous_const hf).measurableSet
  have hmfin : MeasurableSet (finiteStrip a b) :=
    ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)).measurableSet
  have hωfin : ω (finiteStrip a b) = 1 := by
    apply (mem_ae_iff_prob_eq_one hmfin).1
    have hp := (mem_ae_iff_prob_eq_one hmopen).2 hopen
    filter_upwards [hleft, hright, hp] with z hx hy hz
    refine ⟨hz, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [hx.1, hy.2]
    · linarith [hx.2, hy.1]
  have hnormalizedscale : M • normalized = ν := by
    change M • (M⁻¹ • ν) = ν
    rw [smul_smul, ENNReal.mul_inv_cancel hM0 hMtop, one_smul]
  refine ⟨M • ω + γ, ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, hfst, hnormalizedscale]
    exact hsplit
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, hsnd, hnormalizedscale, hsγ]
    exact hsplit
  · rw [Measure.add_apply, Measure.smul_apply, hωfin, smul_eq_mul, mul_one, hγ]
    change (ν + τ) univ = 1
    rw [hsplit, measure_univ]


end Mo56968Assembly

theorem OMA.solution : type_of% @OMA.S_mo_56968.main :=
  Mo56968Assembly.main_of_finite_strip_bound fun _ _ ha hab hb hbound =>
    Mo56968Assembly.finite_sufficient_of_tail_repair ha hab hbound
      fun hpos => Mo56968Tail.gaussian_tail_repair hpos hab hb

