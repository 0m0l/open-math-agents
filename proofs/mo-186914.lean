import OMAStatements.S_mo_186914
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace OMA.S_mo_186914

open MeasureTheory Set
open scoped ENNReal

private theorem reflect_lag (s : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ t in Iic s, φ (s - t) * f t) =
      ∫⁻ v in Ioi (0 : ℝ), φ v * f (s - v) := by
  have hsub : Measurable (fun v : ℝ => s - v) :=
    measurable_const.sub measurable_id
  have hp : MeasurePreserving (fun v : ℝ => s - v) volume volume := by
    have hneg : MeasurePreserving (fun v : ℝ => -v) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) s).comp hneg
  have hpre : (fun v : ℝ => s - v) ⁻¹' Ioi (0 : ℝ) = Iio s := by
    ext v
    simp
  have hm : Measurable (fun v => φ v * f (s - v)) := hφ.mul (hf.comp hsub)
  have h := hp.setLIntegral_comp_preimage (measurableSet_Ioi (a := (0 : ℝ))) hm
  rw [hpre, restrict_Iio_eq_restrict_Iic] at h
  simpa only [sub_sub_cancel] using h

private theorem split_observation (s : ℝ) (f r : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hr : Measurable r) (hr_le : ∀ t, r t ≤ 1)
    (φ : ℝ → Bool → ℝ≥0∞) (hφ : ∀ δ, Measurable (fun v => φ v δ)) :
    observation s f r φ =
      φ 0 false * (∫⁻ t in Ioi s, f t) +
        φ 0 true * (∫⁻ t in Iic s, f t * (1 - r t)) +
        ∫⁻ v in Ioi (0 : ℝ), φ v true * (f (s - v) * r (s - v)) := by
  have hm : Measurable (fun t => φ (s - t) true * (f t * r t)) :=
    ((hφ true).comp (measurable_const.sub measurable_id)).mul (hf.mul hr)
  have hn : Measurable (fun t => f t * (1 - r t)) :=
    hf.mul (measurable_const.sub hr)
  have hleft :
      (∫⁻ t in Iic s, f t *
        (r t * φ (delay s t true) (occurred s t) +
          (1 - r t) * φ (delay s t false) (occurred s t))) =
        (∫⁻ t in Iic s, φ (s - t) true * (f t * r t)) +
          φ 0 true * (∫⁻ t in Iic s, f t * (1 - r t)) := by
    calc
      _ = ∫⁻ t in Iic s, φ (s - t) true * (f t * r t) +
          φ 0 true * (f t * (1 - r t)) := by
        apply setLIntegral_congr_fun measurableSet_Iic
        intro t ht
        have ht' : t ≤ s := ht
        simp only [delay, occurred, decide_eq_true_eq.mpr ht', Bool.true_and,
          Bool.false_and, if_true, Bool.false_eq_true, if_false, mul_add]
        ac_rfl
      _ = _ := by rw [lintegral_add_left hm, lintegral_const_mul _ hn]
  have hright :
      (∫⁻ t in Ioi s, f t *
        (r t * φ (delay s t true) (occurred s t) +
          (1 - r t) * φ (delay s t false) (occurred s t))) =
        φ 0 false * (∫⁻ t in Ioi s, f t) := by
    rw [← lintegral_const_mul _ hf]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : ¬ t ≤ s := not_le.mpr ht
    simp [delay, occurred, ht', ← add_mul, add_comm (r t),
      tsub_add_cancel_of_le (hr_le t), mul_comm]
  unfold observation
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := s)), compl_Iic,
    hleft, hright, reflect_lag s (fun t => f t * r t) (hf.mul hr) _ (hφ true)]
  ac_rfl

private theorem recall_extremes (s : ℝ) (f : ℝ → ℝ≥0∞) :
    observation s f (fun _ => 0) positiveRecall = 0 ∧
      observation s f (fun _ => 1) positiveRecall = ∫⁻ t in Iio s, f t := by
  constructor
  · simp [observation, delay, positiveRecall]
  · rw [← lintegral_indicator measurableSet_Iio]
    unfold observation
    apply lintegral_congr
    intro t
    by_cases ht : t < s
    · have hs : t ≤ s := ht.le
      simp [delay, occurred, positiveRecall, hs, ht, sub_pos]
    · by_cases hs : t ≤ s
      · simp [delay, occurred, positiveRecall, hs, ht, sub_pos]
      · simp [delay, occurred, positiveRecall, hs, ht]


variable {Z : Type*} [MeasurableSpace Z]

private theorem measurable_record (a : Design Z) (d : Bool) :
    Measurable (fun v => record a v d) := by
  unfold record
  fun_prop

private theorem measurable_observe (b : Bool) : Measurable (observe b : Design Z × ℝ → _) := by
  have hpast : MeasurableSet {x : Design Z × ℝ | x.2 ≤ x.1.1} :=
    measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
  have hd : Measurable (fun x : Design Z × ℝ => occurred x.1.1 x.2) := by
    have h : (fun x : Design Z × ℝ => occurred x.1.1 x.2) =
        fun x => if x.2 ≤ x.1.1 then true else false := by
      funext x
      by_cases hx : x.2 ≤ x.1.1 <;> simp [occurred, hx]
    rw [h]
    exact Measurable.ite hpast measurable_const measurable_const
  have hv : Measurable (fun x : Design Z × ℝ => delay x.1.1 x.2 b) := by
    cases b
    · simp [delay]
    · have h : (fun x : Design Z × ℝ => delay x.1.1 x.2 true) =
          fun x => if x.2 ≤ x.1.1 then x.1.1 - x.2 else 0 := by
        funext x
        by_cases hx : x.2 ≤ x.1.1 <;> simp [delay, occurred, hx]
      rw [h]
      exact Measurable.ite hpast ((measurable_fst.comp measurable_fst).sub measurable_snd)
        measurable_const
  exact (measurable_fst.comp measurable_fst).prodMk
    (hv.prodMk (hd.prodMk (measurable_snd.comp measurable_fst)))

private theorem measurable_branchWeight {g : Design Z → ℝ≥0∞}
    {f r : Design Z → ℝ → ℝ≥0∞} (hg : Measurable g)
    (hf : Measurable (Function.uncurry f)) (hr : Measurable (Function.uncurry r))
    (b : Bool) : Measurable (branchWeight g f r b) := by
  cases b
  · exact (hg.comp measurable_fst).mul hf |>.mul (measurable_const.sub hr)
  · exact (hg.comp measurable_fst).mul hf |>.mul hr

private theorem measurable_futureMass {f : Design Z → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) : Measurable (futureMass f) := by
  have h : MeasurableSet {x : Design Z × ℝ | x.1.1 < x.2} :=
    measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd
  have hm := (hf.indicator h).lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert hm using 1
  funext a
  exact (lintegral_indicator measurableSet_Ioi _).symm

private theorem measurable_unrecalledMass {f r : Design Z → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hr : Measurable (Function.uncurry r)) :
    Measurable (unrecalledMass f r) := by
  have h : MeasurableSet {x : Design Z × ℝ | x.2 ≤ x.1.1} :=
    measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
  have hm := ((hf.mul (measurable_const (a := (1 : ℝ≥0∞)) |>.sub hr)).indicator h).lintegral_prod_right'
    (ν := (volume : Measure ℝ))
  convert hm using 1
  funext a
  exact (lintegral_indicator measurableSet_Iic _).symm

private theorem measurable_density {g : Design Z → ℝ≥0∞} {f r : Design Z → ℝ → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable (Function.uncurry f))
    (hr : Measurable (Function.uncurry r)) : Measurable (density g f r) := by
  have ha : Measurable (fun x : Recorded Z => (x.1, x.2.2.2)) := by fun_prop
  have hv : Measurable (fun x : Recorded Z => x.2.1) := by fun_prop
  have hd : Measurable (fun x : Recorded Z => x.2.2.1) := by fun_prop
  have hlag : Measurable (fun x : Recorded Z => ((x.1, x.2.2.2), x.1 - x.2.1)) :=
    ha.prodMk (measurable_fst.sub hv)
  have hzero := measurableSet_eq_fun hv (measurable_const (a := (0 : ℝ)))
  have htrue := measurableSet_eq_fun hd (measurable_const (a := true))
  have hpos := measurableSet_lt (measurable_const (a := (0 : ℝ))) hv
  exact (hg.comp ha).mul (Measurable.ite hzero
    (Measurable.ite htrue ((measurable_unrecalledMass hf hr).comp ha)
      ((measurable_futureMass hf).comp ha))
    (Measurable.ite (htrue.inter hpos) ((hf.comp hlag).mul (hr.comp hlag)) measurable_const))

private theorem measurable_binSet (lo hi : ℝ) :
    MeasurableSet (binSet (Z := Z) lo hi) := by
  have hs : Measurable (fun x : Design Z × ℝ => x.1.1) := by fun_prop
  exact (measurableSet_lt (hs.sub_const hi) measurable_snd).inter
    (measurableSet_le measurable_snd ((hs.sub_const lo).min hs))

private theorem measurable_binMass {f r : Design Z → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hr : Measurable (Function.uncurry r))
    (lo hi : ℝ) : Measurable (binMass f r lo hi) := by
  have hq : Measurable (fun x : Design Z × ℝ => f x.1 x.2 * (1 - r x.1 x.2)) :=
    hf.mul (measurable_const.sub hr)
  have hm := (hq.indicator (measurable_binSet lo hi)).lintegral_prod_right'
    (ν := (volume : Measure ℝ))
  convert hm using 1
  funext a
  exact (lintegral_indicator measurableSet_Ioc _).symm

private theorem measure_unrecalledBin (ν : Measure (Design Z))
    {g : Design Z → ℝ≥0∞} {f r : Design Z → ℝ → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable (Function.uncurry f))
    (hr : Measurable (Function.uncurry r)) (lo hi : ℝ) :
    unrecalledBinLaw ν g f r lo hi =
      Measure.map (fun a => record a 0 true) (ν.withDensity (fun a => g a * binMass f r lo hi a)) := by
  have hm : Measurable (fun a : Design Z => record a 0 true) := by
    unfold record
    fun_prop
  ext B hB
  let φ : Recorded Z → ℝ≥0∞ := B.indicator 1
  have hφ : Measurable φ := measurable_const.indicator hB
  have hφl : Measurable (fun x => φ (observe false x)) := hφ.comp (measurable_observe false)
  have hφr : Measurable (fun a => φ (record a 0 true)) := hφ.comp hm
  have hw := (measurable_branchWeight hg hf hr false).indicator (measurable_binSet lo hi)
  have hprod : Measurable (fun x =>
      (binSet lo hi).indicator (branchWeight g f r false) x * φ (observe false x)) :=
    hw.mul hφl
  calc
    _ = ∫⁻ x, φ x ∂unrecalledBinLaw ν g f r lo hi := (lintegral_indicator_one hB).symm
    _ = ∫⁻ x, (binSet lo hi).indicator (branchWeight g f r false) x *
          φ (observe false x) ∂ν.prod volume := by
      rw [unrecalledBinLaw, lintegral_map hφ (measurable_observe false)]
      exact lintegral_withDensity_eq_lintegral_mul _ hw hφl
    _ = ∫⁻ a, (g a * binMass f r lo hi a) * φ (record a 0 true) ∂ν := by
      rw [lintegral_prod _ hprod.aemeasurable]
      apply lintegral_congr
      intro a
      let J := Ioc (a.1 - hi) (min (a.1 - lo) a.1)
      have hq : Measurable (fun t => f a t * (1 - r a t)) :=
        (hf.comp measurable_prodMk_left).mul (measurable_const.sub (hr.comp measurable_prodMk_left))
      change (∫⁻ t, (J.indicator (fun t => branchWeight g f r false (a, t))) t *
          φ (observe false (a, t))) = _
      have hJ : MeasurableSet J := measurableSet_Ioc
      simp_rw [← indicator_mul_left J (fun t => branchWeight g f r false (a, t))
        (fun t => φ (observe false (a, t)))]
      rw [lintegral_indicator hJ]
      change (∫⁻ t in J, branchWeight g f r false (a, t) * φ (observe false (a, t))) =
        g a * (∫⁻ t in J, f a t * (1 - r a t)) * φ (record a 0 true)
      rw [show g a * (∫⁻ t in J, f a t * (1 - r a t)) * φ (record a 0 true) =
          (g a * φ (record a 0 true)) * (∫⁻ t in J, f a t * (1 - r a t)) by ac_rfl,
        ← lintegral_const_mul _ hq]
      apply setLIntegral_congr_fun hJ
      intro t ht
      have hts : t ≤ a.1 := ht.2.trans (min_le_right _ _)
      simp [observe, delay, occurred, hts, branchWeight]
      ac_rfl
    _ = ∫⁻ x, φ x ∂Measure.map (fun a => record a 0 true)
          (ν.withDensity (fun a => g a * binMass f r lo hi a)) := by
      rw [lintegral_map hφ hm]
      exact (lintegral_withDensity_eq_lintegral_mul _
        (hg.mul (measurable_binMass hf hr lo hi)) hφr).symm
    _ = _ := lintegral_indicator_one hB

private theorem lintegral_observed (ν : Measure (Design Z))
    {g : Design Z → ℝ≥0∞} {f r : Design Z → ℝ → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable (Function.uncurry f))
    (hr : Measurable (Function.uncurry r))
    {φ : Recorded Z → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x, φ x ∂observedLaw ν g f r) =
      ∫⁻ a, g a * observation a.1 (f a) (r a) (fun v d => φ (record a v d)) ∂ν := by
  have hφt : Measurable (fun x => φ (observe true x)) :=
    hφ.comp (measurable_observe true)
  have hφf : Measurable (fun x => φ (observe false x)) :=
    hφ.comp (measurable_observe false)
  have hwt := measurable_branchWeight hg hf hr true
  have hwf := measurable_branchWeight hg hf hr false
  rw [observedLaw, lintegral_add_measure, lintegral_map hφ (measurable_observe true),
    lintegral_map hφ (measurable_observe false),
    lintegral_withDensity_eq_lintegral_mul _ hwt hφt,
    lintegral_withDensity_eq_lintegral_mul _ hwf hφf]
  simp only [Pi.mul_apply]
  have hmt : Measurable (fun x => branchWeight g f r true x * φ (observe true x)) :=
    hwt.mul hφt
  have hmf : Measurable (fun x => branchWeight g f r false x * φ (observe false x)) :=
    hwf.mul hφf
  have hsum : Measurable (fun x => branchWeight g f r true x * φ (observe true x) +
      branchWeight g f r false x * φ (observe false x)) := hmt.add hmf
  rw [← lintegral_add_left hmt, lintegral_prod _ hsum.aemeasurable]
  apply lintegral_congr
  intro a
  have hsec : Measurable (fun t =>
      f a t * (r a t * φ (observe true (a, t)) +
        (1 - r a t) * φ (observe false (a, t)))) := by
    exact (hf.comp measurable_prodMk_left).mul
      (((hr.comp measurable_prodMk_left).mul (hφt.comp measurable_prodMk_left)).add
        ((measurable_const.sub (hr.comp measurable_prodMk_left)).mul
          (hφf.comp measurable_prodMk_left)))
  change _ = g a * (∫⁻ t, f a t *
    (r a t * φ (observe true (a, t)) + (1 - r a t) * φ (observe false (a, t))))
  rw [← lintegral_const_mul _ hsec]
  apply lintegral_congr
  intro t
  simp [branchWeight, mul_add]
  ac_rfl

private theorem sigmaFinite_reference (ν : Measure (Design Z)) [SigmaFinite ν] :
    SigmaFinite (reference ν) := by
  let reorder : Design Z × (ℝ × Bool) ≃ᵐ Recorded Z :=
    { toFun := fun x => record x.1 x.2.1 x.2.2
      invFun := fun x => ((x.1, x.2.2.2), (x.2.1, x.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by
        change Measurable (fun x : Design Z × (ℝ × Bool) => record x.1 x.2.1 x.2.2)
        unfold record
        fun_prop
      measurable_invFun := by
        change Measurable (fun x : Recorded Z => ((x.1, x.2.2.2), (x.2.1, x.2.2.1)))
        fun_prop }
  exact reorder.sigmaFinite_map

private theorem lintegral_reference (ν : Measure (Design Z))
    {F : Recorded Z → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂reference ν) =
      ∫⁻ a, (F (record a 0 false) + F (record a 0 true)) +
        (∫⁻ v in Ioi (0 : ℝ), F (record a v false) + F (record a v true)) ∂ν := by
  have hm : Measurable (fun x : Design Z × (ℝ × Bool) => record x.1 x.2.1 x.2.2) := by
    unfold record
    fun_prop
  have hc : Measurable (fun x : Design Z × (ℝ × Bool) => F (record x.1 x.2.1 x.2.2)) :=
    hF.comp hm
  rw [reference, lintegral_map hF hm, lintegral_prod _ hc.aemeasurable]
  apply lintegral_congr
  intro a
  have hs : Measurable (fun x : ℝ × Bool => F (record a x.1 x.2)) :=
    (hF.comp hm).comp measurable_prodMk_left
  rw [lintegral_prod _ hs.aemeasurable]
  simp only [lintegral_add_measure, lintegral_dirac]

private theorem lintegral_density (ν : Measure (Design Z))
    {g : Design Z → ℝ≥0∞} {f r : Design Z → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hr : Measurable (Function.uncurry r))
    (hr_le : ∀ a t, r a t ≤ 1)
    (hp : Measurable (density g f r))
    {φ : Recorded Z → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x, density g f r x * φ x ∂reference ν) =
      ∫⁻ a, g a * observation a.1 (f a) (r a) (fun v d => φ (record a v d)) ∂ν := by
  have hmφ : Measurable (fun x => density g f r x * φ x) := hp.mul hφ
  rw [lintegral_reference ν hmφ]
  apply lintegral_congr
  intro a
  have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
  have hra : Measurable (r a) := hr.comp measurable_prodMk_left
  have hφa : ∀ d, Measurable (fun v => φ (record a v d)) :=
    fun d => hφ.comp (measurable_record a d)
  rw [split_observation _ _ _ hfa hra (hr_le a) _ hφa]
  have hm : Measurable (fun v => φ (record a v true) * (f a (a.1 - v) * r a (a.1 - v))) :=
    (hφa true).mul ((hfa.mul hra).comp (measurable_const.sub measurable_id))
  have hpos : (∫⁻ v in Ioi (0 : ℝ),
      density g f r (record a v false) * φ (record a v false) +
        density g f r (record a v true) * φ (record a v true)) =
      g a * (∫⁻ v in Ioi (0 : ℝ), φ (record a v true) *
        (f a (a.1 - v) * r a (a.1 - v))) := by
    rw [← lintegral_const_mul _ hm]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv' : 0 < v := hv
    simp [density, record, ne_of_gt hv', hv']
    ac_rfl
  rw [hpos]
  simp [density, record, futureMass, unrecalledMass, mul_add]
  ac_rfl

end OMA.S_mo_186914

open OMA.S_mo_186914 MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_186914.main := by
  intro Z _ ν _ η surv g f r hg hf hr hr_le hg_one hf_one h_survival
  have hp := measurable_density hg hf hr
  refine ⟨measurable_observe, sigmaFinite_reference ν, hp, ?_, ?_, ?_, ?_, ?_⟩
  · have h := lintegral_observed ν hg hf hr
      (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
    rw [lintegral_const, one_mul] at h
    rw [h]
    calc
      _ = ∫⁻ a, g a ∂ν := by
        apply lintegral_congr
        intro a
        have he : observation a.1 (f a) (r a) (fun _ _ => 1) = 1 := by
          unfold observation
          calc
            _ = ∫⁻ t, f a t := by
              apply lintegral_congr
              intro t
              simp [add_comm (r a t), tsub_add_cancel_of_le (hr_le a t)]
            _ = 1 := hf_one a
        rw [he, mul_one]
      _ = 1 := hg_one
  · ext B hB
    let φ : Recorded Z → ℝ≥0∞ := B.indicator 1
    have hφ : Measurable φ := measurable_const.indicator hB
    calc
      _ = ∫⁻ x, φ x ∂observedLaw ν g f r := (lintegral_indicator_one hB).symm
      _ = ∫⁻ x, density g f r x * φ x ∂reference ν :=
        (lintegral_observed ν hg hf hr hφ).trans
          (lintegral_density ν hf hr hr_le hp hφ).symm
      _ = ∫⁻ x, φ x ∂(reference ν).withDensity (density g f r) :=
        (lintegral_withDensity_eq_lintegral_mul _ hp hφ).symm
      _ = _ := lintegral_indicator_one hB
  · intro a
    simpa [density, record, futureMass] using congrArg (g a * ·) (h_survival a a.1)
  · intro lo hi
    exact ⟨measurable_binMass hf hr lo hi, measure_unrecalledBin ν hg hf hr lo hi⟩
  · intro a
    exact recall_extremes a.1 (f a)
