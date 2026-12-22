import OMAStatements.S_mo_395684
import Mathlib

/-!
# Absorbed mean field diffusion for arbitrary positive initial laws
Source: https://mathoverflow.net/questions/395684
Credit: @Cameron-Lyons

Pass to variance time. The inverse clock is the integral of a function of
survival. Existence follows by order, since negative drift has constant speed.
For uniqueness, split off one Gaussian increment, retaining the rest of the
path. A gap between two survival events forces the increment into a narrow
interval. This gives uniform local contraction with no density assumption
on the starting law. Dyadic slope bounds prove the inverse-clock identity
even for merely monotone survival profiles.
-/

namespace OMA.S_mo_395684

open Filter Set Function MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Real NNReal ENNReal

noncomputable section

/-! ## Survival as a measurable path event -/

abbrev pathVal (r : ℝ≥0) (w : Trail) : ℝ := w.val r

lemma val_meas (r : ℝ≥0) : Measurable (pathVal r) :=
  (measurable_pi_apply r).comp measurable_subtype_coe

lemma alive_meas {d : ℝ≥0 → ℝ} (hd : Continuous d) (s : ℝ≥0) :
    MeasurableSet {z | Alive d s z} := by
  let : Nonempty (Iic s) := ⟨⟨s, mem_Iic.mpr le_rfl⟩⟩
  let a := TopologicalSpace.denseSeq (Iic s)
  let Q := {q : ℚ // 0 < (q : ℝ)}
  have he : {z | Alive d s z} =
      ⋃ q : Q, ⋂ i : ℕ, {z : ℝ × Trail |
        (q.val : ℝ) ≤ z.1 + z.2.val (a i) + d (a i)} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hz
      obtain ⟨ε, hε, h⟩ := (show IsCompact (Iic s) by rw [← Icc_bot]; exact isCompact_Icc).exists_forall_le'
        (f := fun r => z.1 + z.2.val r + d r)
        ((continuous_const.add z.2.property).add hd).continuousOn (a := 0) hz
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hε
      exact ⟨⟨q, hq⟩, fun i => hq'.le.trans (h _ (a i).property)⟩
    · rintro ⟨q, hq⟩ r hr
      apply lt_of_lt_of_le q.property
      exact (TopologicalSpace.denseRange_denseSeq (Iic s)).induction_on
        (p := fun u => (q.val : ℝ) ≤ z.1 + z.2.val u + d u) ⟨r, hr⟩
        (isClosed_le continuous_const
          (((continuous_const.add z.2.property).add hd).comp continuous_subtype_val)) hq
  rw [he]
  exact .iUnion fun q => .iInter fun i => measurableSet_le measurable_const
    ((measurable_fst.add ((val_meas _).comp measurable_snd)).add measurable_const)

def mass (μ : Measure ℝ) (W : Measure Trail) (d : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  (μ.prod W).real {z | Alive d s z}

lemma mass_anti (μ : Measure ℝ) (W : Measure Trail)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W] (d : ℝ≥0 → ℝ) :
    Antitone (mass μ W d) := by
  intro s t h
  exact measureReal_mono fun z hz r hr => hz r (hr.trans h)

lemma mass_mono (μ : Measure ℝ) (W : Measure Trail)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W] {d e : ℝ≥0 → ℝ}
    (he : d ≤ e) (s : ℝ≥0) :
    mass μ W d s ≤ mass μ W e s := by
  refine measureReal_mono ?_
  intro z hz r hr
  exact (hz r hr).trans_le (add_le_add_right (he r) _)

/-! ## Reconstruction and initial marginal -/

abbrev Clock := ℝ≥0 ≃o ℝ≥0

def drift (b : ℝ) (T : Clock) (r : ℝ≥0) : ℝ := b * (T r : ℝ)

lemma cont_drift (b : ℝ) (T : Clock) : Continuous (drift b T) :=
  continuous_const.mul (NNReal.continuous_coe.comp T.continuous)

lemma zero_clock (A : Clock) : A 0 = 0 := A.map_bot

lemma stopped_meas (b : ℝ) (A : Clock) : Measurable (stopped b A) := by
  classical
  refine measurable_pi_lambda _ fun t => ?_
  unfold stopped
  exact Measurable.ite (alive_meas (cont_drift b A.symm) (A t))
    ((measurable_fst.add ((val_meas _).comp measurable_snd)).add measurable_const)
    measurable_const

def processLaw (μ : Measure ℝ) (W : Measure Trail) (b : ℝ) (A : Clock) :=
  (μ.prod W).map (stopped b A)

def positive (L : Measure (ℝ≥0 → ℝ)) (t : ℝ≥0) := L.real {w | 0 < w t}

lemma process_mass (μ : Measure ℝ) (W : Measure Trail) (b : ℝ) (A : Clock) (t : ℝ≥0) :
    positive (processLaw μ W b A) t = mass μ W (drift b A.symm) (A t) := by
  unfold positive processLaw mass
  rw [measureReal_def, measureReal_def, Measure.map_apply (stopped_meas b A)
    (measurableSet_lt measurable_const (measurable_pi_apply t))]
  suffices (stopped b A ⁻¹' {w | 0 < w t}) =
      {z | Alive (drift b A.symm) (A t) z} by rw [this]
  ext z
  change 0 < stopped b A z t ↔ Alive (drift b A.symm) (A t) z
  unfold stopped
  split_ifs with h
  · have hh := h (A t) le_rfl
    simp only [A.symm_apply_apply] at hh
    exact iff_of_true hh h
  · exact iff_of_false (lt_irrefl 0) h

lemma initial_law {μ : Measure ℝ} {W : Measure Trail}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W] (hμ : μ (Ioi 0) = 1)
    (hW : IsBrownianReal pathVal W) (b : ℝ) (A : Clock) :
    (processLaw μ W b A).map (fun w => w 0) = μ := by
  unfold processLaw
  rw [Measure.map_map (measurable_pi_apply 0) (stopped_meas b A)]
  have hx : ∀ᵐ x ∂μ, 0 < x := (ae_iff_prob_eq_one (by fun_prop)).mpr hμ
  have h0 : ∀ᵐ w ∂W, w.val 0 = 0 := hW.eval_zero_ae_eq_zero
  trans (μ.prod W).map Prod.fst
  · apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae h0] with z hz hw
    change stopped b A z 0 = z.1
    unfold stopped
    simp only [zero_clock, hw, NNReal.coe_zero, mul_zero, add_zero]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      intro r hr
      rw [zero_clock] at hr
      have hr0 : r = 0 := le_antisymm hr zero_le
      simpa [hr0, hw, zero_clock] using hz
  · exact Measure.fst_prod

/-! ## Split off the increment on a time interval -/

def ramp (u v t : ℝ≥0) : ℝ :=
  ((min t v : ℝ≥0) - (min t u : ℝ≥0) : ℝ) / ((v : ℝ) - u)

def increment (u v : ℝ≥0) := pathVal v - pathVal u

def residual (u v : ℝ≥0) (w : Trail) : Trail :=
  ⟨fun t => w.val t - ramp u v t * increment u v w, by
    refine w.property.sub (Continuous.mul ?_ continuous_const)
    unfold ramp
    fun_prop⟩

def restore (u v : ℝ≥0) (p : Trail × ℝ) : Trail :=
  ⟨fun t => p.1.val t + ramp u v t * p.2, by
    refine p.1.property.add (Continuous.mul ?_ continuous_const)
    unfold ramp
    fun_prop⟩

lemma restore_residual (u v : ℝ≥0) (w : Trail) :
    restore u v (residual u v w, increment u v w) = w := by
  ext t
  exact sub_add_cancel _ _

lemma inc_meas (u v : ℝ≥0) : Measurable (increment u v) :=
  (val_meas v).sub (val_meas u)

lemma residual_meas (u v : ℝ≥0) : Measurable (residual u v) :=
  (measurable_pi_lambda _ fun t =>
    (val_meas t).sub (measurable_const.mul (inc_meas u v))).subtype_mk

lemma restore_meas (u v : ℝ≥0) : Measurable (restore u v) :=
  (measurable_pi_lambda _ fun t =>
    ((val_meas t).comp measurable_fst).add (measurable_const.mul measurable_snd)).subtype_mk

lemma ramp_nonneg {u v : ℝ≥0} (hu : u < v) (t : ℝ≥0) :
    0 ≤ ramp u v t :=
  div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (min_le_min_left _ hu.le)))
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.le))

/-! ## Orthogonality gives independence -/

lemma orthogonal {W : Measure Trail} [IsProbabilityMeasure W]
    (h : IsBrownianReal pathVal W) {u v : ℝ≥0} (hu : u < v) (t : ℝ≥0) :
    cov[fun w => (residual u v w).val t, increment u v; W] = 0 := by
  have h₂ (s : ℝ≥0) := (h.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hi : MemLp (increment u v) 2 W := (h₂ v).sub (h₂ u)
  change cov[pathVal t - (fun w => ramp u v t * increment u v w), increment u v; W] = 0
  rw [covariance_sub_left (h₂ t) (hi.const_mul _) hi, covariance_const_mul_left]
  have hc (r : ℝ≥0) : cov[pathVal r, increment u v; W] =
      ((min r v : ℝ≥0) : ℝ) - (min r u : ℝ≥0) := by
    rw [increment, covariance_sub_right (h₂ r) (h₂ v) (h₂ u),
      h.covariance_eval, h.covariance_eval]
  rw [hc, increment, covariance_sub_left (h₂ v) (h₂ u) ((h₂ v).sub (h₂ u))]
  change _ - _ * (cov[pathVal v, increment u v; W] -
    cov[pathVal u, increment u v; W]) = 0
  rw [hc, hc, min_self, min_self, min_eq_right hu.le, min_eq_left hu.le, sub_self, sub_zero]
  unfold ramp
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hu).ne'), sub_self]

lemma split_indep {W : Measure Trail} [IsProbabilityMeasure W]
    (h : IsBrownianReal pathVal W) {u v : ℝ≥0} (hu : u < v) :
    IndepFun (residual u v) (increment u v) W := by
  let X (t : ℝ≥0) (w : Trail) := (residual u v w).val t
  let Y (_ : Unit) := increment u v
  have hg : IsGaussianProcess (Sum.elim X Y) W := by
    apply h.isGaussianProcess.of_isGaussianProcess
    rintro (t | _)
    · exact ⟨{t, v, u},
        { toFun := fun x => x ⟨t, by simp⟩ - ramp u v t *
            (x ⟨v, by simp⟩ - x ⟨u, by simp⟩)
          map_add' := fun x y => by simp; ring
          map_smul' := fun c x => by simp; ring }, fun w => rfl⟩
    · exact ⟨{v, u},
        { toFun := fun x => x ⟨v, by simp⟩ - x ⟨u, by simp⟩
          map_add' := fun x y => by simp; ring
          map_smul' := fun c x => by simp; ring }, fun w => rfl⟩
  have hXY := hg.indepFun_of_covariance_eq_zero
    (fun t => ((val_meas t).comp (residual_meas u v)).aemeasurable)
    (fun _ => (inc_meas u v).aemeasurable) (fun t _ => orthogonal h hu t)
  have h' : IndepFun (fun w => (residual u v w).val) (increment u v) W :=
    hXY.comp measurable_id (measurable_pi_apply ())
  unfold IndepFun at *
  change Indep (MeasurableSpace.comap _ (MeasurableSpace.comap Subtype.val _)) _ _
  rw [MeasurableSpace.comap_comp]
  exact h'

/-! ## Gaussian concentration on a short interval -/

lemma gaussian_bound {a : ℝ≥0} (ha : 0 < a) (s : Set ℝ) {r : ℝ} (_hr : 0 ≤ r)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x - y ≤ r) :
    gaussianReal 0 a s ≤ ENNReal.ofReal ((√(a : ℝ))⁻¹ * (2 * r)) := by
  obtain he | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp [he]
  have hs : s ⊆ Icc (x - r) (x + r) := by
    intro y hy
    exact ⟨sub_le_comm.mp (hd x hx y hy), by linarith [hd y hy x hx]⟩
  refine (measure_mono hs).trans ?_
  have ha' : (0 : ℝ) < a := ha
  have hc : ∀ t, gaussianPDF 0 a t ≤ ENNReal.ofReal ((√(a : ℝ))⁻¹) := by
    intro t
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    have hπ : (a : ℝ) ≤ 2 * π * (a : ℝ) := by
      nlinarith [Real.pi_gt_three]
    refine (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.2 ha')
      (Real.sqrt_le_sqrt hπ)
  rw [gaussianReal_apply _ ha.ne']
  refine (lintegral_mono (fun t => hc t)).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
  have he : x + r - (x - r) = 2 * r := by ring
  rw [he]

lemma small_step {a : ℝ≥0} (ha : 0 < a) {C D : ℝ} (hD : 0 ≤ D)
    (hs : 4 * C * √(a : ℝ) ≤ 1) :
    (√(a : ℝ))⁻¹ * (2 * (C * D * a)) ≤ D / 2 := by
  have ha' : (0 : ℝ) < a := ha
  calc
    _ = (4 * C * √(a : ℝ)) * (D / 2) := by
      have hp := Real.sqrt_pos.mpr ha'
      field_simp
      rw [Real.sq_sqrt ha'.le]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hs

lemma product_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} [IsProbabilityMeasure P] {Q : Measure β} [SFinite Q]
    {S : Set (α × β)} (hS : MeasurableSet S) {a : ℝ≥0∞}
    (h : ∀ x, Q (Prod.mk x ⁻¹' S) ≤ a) :
    (P.prod Q) S ≤ a := by
  rw [Measure.prod_apply hS]
  exact (lintegral_mono h).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

/-! ## Restore the path and bound the gap between events -/

lemma rebuild {W : Measure Trail} [IsProbabilityMeasure W]
    (h : IsBrownianReal pathVal W) {u v : ℝ≥0} (hu : u < v) :
    ((W.map (residual u v)).prod (gaussianReal 0 (v - u))).map (restore u v) = W := by
  have he : W.map (increment u v) = gaussianReal 0 (v - u) := by
    have hn : nndist (v : ℝ) (u : ℝ) = v - u := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hu)),
        NNReal.coe_sub hu.le]
    rw [← hn]
    exact (h.hasLaw_sub v u).map_eq
  rw [← he, ← (split_indep h hu).map_prod_eq_prod_map_map
    (residual_meas u v).aemeasurable (inc_meas u v).aemeasurable,
    Measure.map_map (restore_meas u v)
      ((residual_meas u v).prodMk (inc_meas u v))]
  have hc : restore u v ∘ (fun w => (residual u v w, increment u v w)) = id :=
    funext (restore_residual u v)
  rw [hc, Measure.map_id]

lemma gap_size {u v s : ℝ≥0} (hu : u < v) {r : ℝ} {d e : ℝ≥0 → ℝ}
    (h : ∀ t ≤ s, d t - e t ≤ ramp u v t * r) (x : ℝ) (w : Trail)
    {y z : ℝ} (hy : ¬ Alive e s (x, restore u v (w,y)))
    (hz : Alive d s (x, restore u v (w,z))) : y - z ≤ r := by
  by_contra! he
  apply hy
  intro t ht
  have h1 := hz t ht
  change 0 < x + (w.val t + ramp u v t * z) + d t at h1
  change 0 < x + (w.val t + ramp u v t * y) + e t
  linarith [h t ht, mul_le_mul_of_nonneg_left he.le (ramp_nonneg hu t)]

/-! ## Local estimate for the two survival probabilities -/

lemma mass_estimate {W : Measure Trail} [IsProbabilityMeasure W]
    (h : IsBrownianReal pathVal W) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {d e : ℝ≥0 → ℝ} (hd : Continuous d) (he : Continuous e)
    {u v s : ℝ≥0} (hu : u < v) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : 4 * C * √((v - u : ℝ≥0) : ℝ) ≤ 1)
    (hf : ∀ t ≤ s, d t - e t ≤ ramp u v t * (C * D * ((v - u : ℝ≥0) : ℝ))) :
    mass μ W d s - mass μ W e s ≤ D / 2 := by
  let S := {z | Alive d s z} \ {z | Alive e s z}
  have hm : MeasurableSet S := (alive_meas hd s).diff (alive_meas he s)
  have h₁ : mass μ W d s ≤ (μ.prod W).real S + mass μ W e s := by
    refine (measureReal_mono (μ := μ.prod W) (s₁ := {z | Alive d s z}) (s₂ := S ∪
      {z | Alive e s z}) ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases hxe : Alive e s x
    · exact Or.inr hxe
    · exact Or.inl ⟨hx,hxe⟩
  refine (sub_le_iff_le_add.mpr (h₁.trans (add_le_add_left ?_ _)))
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine product_le hm fun x => ?_
  have hx := hm.preimage (measurable_prodMk_left (x := x))
  have hw := Measure.map_apply (μ := (W.map (residual u v)).prod
    (gaussianReal 0 (v - u))) (restore_meas u v) hx
  rw [rebuild h hu] at hw
  rw [hw]
  let := Measure.isProbabilityMeasure_map (μ := W) (residual_meas u v).aemeasurable
  refine product_le (hx.preimage (restore_meas u v)) fun w => ?_
  exact (gaussian_bound (tsub_pos_of_lt hu) _ (r := C * D * ((v - u : ℝ≥0) : ℝ))
    (by positivity) (fun y hy z hz => gap_size hu hf x w hy.2 hz.1)).trans
    (ENNReal.ofReal_le_ofReal (small_step (tsub_pos_of_lt hu) hD hs))

/-! ## Survival profiles and the inverse rate -/

abbrev Profile := (ℝ≥0)ᵒᵈ →o Icc (0 : ℝ) 1

def lev (p : Profile) (t : ℝ≥0) : ℝ := (p (OrderDual.toDual t)).val

lemma lev_anti (p : Profile) : Antitone (lev p) :=
  fun _ _ h => p.monotone (OrderDual.toDual_le_toDual.mpr h)

lemma lev_range (p : Profile) (t : ℝ≥0) : lev p t ∈ Icc (0 : ℝ) 1 :=
  (p (OrderDual.toDual t)).property

def survival (μ : Measure ℝ) (W : Measure Trail)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W] (d : ℝ≥0 → ℝ) : Profile where
  toFun t := ⟨mass μ W d (OrderDual.ofDual t), measureReal_nonneg, measureReal_le_one⟩
  monotone' := fun _ _ h => mass_anti μ W d (OrderDual.ofDual_le_ofDual.mpr h)

def rate (b σ p : ℝ) : ℝ := ((1 + if 0 < b then p else 0) / σ) ^ 2

def density (b σ : ℝ) (p : Profile) (s : ℝ≥0) : ℝ := rate b σ (lev p s)

lemma rate_bound (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : Profile) (t : ℝ≥0) :
    (1 / σ)^2 ≤ density b σ p t := by
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ hσ.le
  exact le_add_of_nonneg_right (by split_ifs; exact (lev_range _ _).1; exact le_rfl)

lemma rate_pos (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : Profile) (t : ℝ≥0) :
    0 < density b σ p t :=
  lt_of_lt_of_le (by positivity) (rate_bound b hσ p t)

lemma rate_order (b : ℝ) {σ x y : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    rate b σ x ≤ rate b σ y := by
  unfold rate
  split_ifs
  · exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hσ.le) _
  · exact le_rfl

lemma density_anti (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : Profile) :
    Antitone (density b σ p) :=
  fun _ _ h => rate_order b hσ (lev_range _ _).1 (lev_anti p h)

lemma speed_inv (b σ x : ℝ) : speed b σ x = (rate b σ x)⁻¹ := by
  unfold speed rate
  rw [← inv_pow, inv_div]

/-! ## Integral bounds that use no derivatives -/

def prim (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := ∫ r in (0 : ℝ)..(s : ℝ), f r.toNNReal

def Slopes (f T : ℝ≥0 → ℝ) : Prop :=
  ∀ u v : ℝ≥0, u ≤ v →
    ((v : ℝ) - u) * f v ≤ T v - T u ∧ T v - T u ≤ ((v : ℝ) - u) * f u

lemma prim_int {f : ℝ≥0 → ℝ} (hf : Antitone f) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume a b :=
  (show Antitone (fun r : ℝ => f r.toNNReal) from
    fun _ _ h => hf (Real.toNNReal_mono h)).intervalIntegrable

lemma prim_cont {f : ℝ≥0 → ℝ} (hf : Antitone f) : Continuous (prim f) :=
  (intervalIntegral.continuous_primitive (prim_int hf) 0).comp NNReal.continuous_coe

lemma prim_zero (f : ℝ≥0 → ℝ) : prim f 0 = 0 := by simp [prim]

lemma prim_sub {f : ℝ≥0 → ℝ} (hf : Antitone f) (u v : ℝ≥0) :
    prim f v - prim f u = ∫ r in (u : ℝ)..(v : ℝ), f r.toNNReal :=
  sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (prim_int hf _ _) (prim_int hf _ _)).symm

lemma prim_slopes {f : ℝ≥0 → ℝ} (hf : Antitone f) : Slopes f (prim f) := by
  intro u v hu
  have h : (u : ℝ) ≤ v := hu
  rw [prim_sub hf]
  constructor
  · have hh := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := f v))
      (prim_int hf _ _) fun r hr => hf (by simpa using Real.toNNReal_mono hr.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  · have hh := intervalIntegral.integral_mono_on h (prim_int hf _ _)
      (intervalIntegrable_const (c := f u)) fun r hr => hf
        (by simpa using Real.toNNReal_mono hr.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh

/-! ## Uniqueness from dyadic subdivision -/

lemma slopes_le {f T U : ℝ≥0 → ℝ} (hT : Slopes f T) (hU : Slopes f U)
    (h₀ : T 0 = U 0) (s : ℝ≥0) : T s ≤ U s := by
  have h : ∀ n : ℕ, ∀ u v : ℝ≥0, u ≤ v →
      T v - T u - (U v - U u) ≤ ((v : ℝ) - u) * (f u - f v) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro u v huv
      rw [pow_zero, mul_one]
      linarith [(hT u v huv).2, (hU u v huv).1]
    | succ n ih =>
      intro u v huv
      let w := (u + v) / 2
      have hw : (w : ℝ) = ((u : ℝ) + v) / 2 := by simp [w]
      have huv' := NNReal.coe_le_coe.mpr huv
      have h₁ := ih u w (NNReal.coe_le_coe.mp (by linarith))
      have h₂ := ih w v (NNReal.coe_le_coe.mp (by linarith))
      rw [hw] at h₁ h₂
      rw [pow_succ]
      linarith only [h₁, h₂]
  have hl := ge_of_tendsto'
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (((s : ℝ) - ↑(0 : ℝ≥0)) * (f 0 - f s))) (fun n => h n 0 s zero_le)
  rw [mul_zero] at hl
  linarith

lemma slopes_iff {f T : ℝ≥0 → ℝ} (hf : Antitone f) (hz : T 0 = 0) :
    Slopes f T ↔ T = prim f := by
  constructor
  · intro h
    have h₀ := hz.trans (prim_zero f).symm
    exact funext fun t => le_antisymm (slopes_le h (prim_slopes hf) h₀ t)
      (slopes_le (prim_slopes hf) h h₀.symm t)
  · rintro rfl
    exact prim_slopes hf

/-! ## Construct and invert the clock -/

lemma clock_exists (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : Profile) :
    ∃ T : Clock, (fun s => (T s : ℝ)) = prim (density b σ p) := by
  let f := density b σ p
  have hf : Antitone f := density_anti b hσ p
  have hc : ∀ s : ℝ≥0, (s : ℝ) * (1 / σ)^2 ≤ prim f s := by
    intro s
    have ht := (prim_slopes hf 0 s zero_le).1
    rw [NNReal.coe_zero, prim_zero, sub_zero, sub_zero] at ht
    exact (mul_le_mul_of_nonneg_left (rate_bound b hσ p s) s.property).trans ht
  let g (s : ℝ≥0) : ℝ≥0 := ⟨prim f s, (by positivity : (0 : ℝ) ≤ (s : ℝ) *
      (1 / σ)^2).trans (hc s)⟩
  have hg : StrictMono g := by
    intro s t h
    apply NNReal.coe_lt_coe.mp
    exact sub_pos.mp (lt_of_lt_of_le
      (mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)) (rate_pos b hσ p t))
      (prim_slopes hf s t h.le).1)
  have hs : Surjective g := by
    intro y
    let t : ℝ≥0 := ⟨(y : ℝ) / (1 / σ)^2, by positivity⟩
    have ht : (y : ℝ) ≤ prim f t := by
      have hy := hc t
      change (y : ℝ) / (1 / σ)^2 * (1 / σ)^2 ≤ prim f t at hy
      rwa [div_mul_cancel₀ _ (by positivity)] at hy
    have hy : (y : ℝ) ∈ Icc (prim f 0) (prim f t) :=
      ⟨by rw [prim_zero]; exact y.property, ht⟩
    obtain ⟨s, -, he⟩ := intermediate_value_Icc zero_le (prim_cont hf).continuousOn hy
    exact ⟨s, NNReal.eq he⟩
  exact ⟨StrictMono.orderIsoOfSurjective g hg hs, rfl⟩

def flipRate (f : ℝ≥0 → ℝ) (A : Clock) (x : ℝ≥0) : ℝ := -(f (A x))⁻¹

lemma swap_slopes {f : ℝ≥0 → ℝ} (hp : ∀ x, 0 < f x) (A : Clock) :
    Slopes (flipRate f A) (fun x => -(A x : ℝ)) ↔
    Slopes f (fun x => (A.symm x : ℝ)) := by
  have key (x y : ℝ≥0) :
      (((y : ℝ) - x) * flipRate f A y ≤ -(A y : ℝ) - -(A x : ℝ) ∧
        -(A y : ℝ) - -(A x : ℝ) ≤ ((y : ℝ) - x) * flipRate f A x) ↔
      (((A y : ℝ) - A x) * f (A y) ≤ (y : ℝ) - x ∧
        (y : ℝ) - x ≤ ((A y : ℝ) - A x) * f (A x)) := by
    unfold flipRate
    rw [show -(A y : ℝ) - -(A x : ℝ) = -((A y : ℝ) - A x) by ring,
      mul_neg, mul_neg, neg_le_neg_iff, neg_le_neg_iff,
      le_mul_inv_iff₀ (hp _), mul_inv_le_iff₀ (hp _)]
  constructor
  · intro h u v huv
    have hh := (key _ _).mp (h (A.symm u) (A.symm v) (A.symm.monotone huv))
    simpa only [A.apply_symm_apply] using hh
  · intro h x y hxy
    apply (key _ _).mpr
    simpa only [A.symm_apply_apply] using h (A x) (A y) (A.monotone hxy)

/-! ## From physical time to variance time -/

lemma inverse_iff {f : ℝ≥0 → ℝ} (hf : Antitone f) (hp : ∀ x, 0 < f x) (A : Clock) :
    (∀ t : ℝ≥0, (A t : ℝ) =
      ∫ r in (0 : ℝ)..(t : ℝ), (f (A r.toNNReal))⁻¹) ↔
    (fun x => (A.symm x : ℝ)) = prim f := by
  have hneg : Antitone (flipRate f A) :=
    fun _ _ h => neg_le_neg ((inv_le_inv₀ (hp _) (hp _)).mpr (hf (A.monotone h)))
  have h₁ : (fun x => (A.symm x : ℝ)) 0 = 0 := by simp [zero_clock]
  have h₂ : (fun x => -(A x : ℝ)) 0 = 0 := by simp [zero_clock]
  rw [← slopes_iff hf h₁, ← swap_slopes hp A, slopes_iff hneg h₂]
  simp only [funext_iff, prim, flipRate, intervalIntegral.integral_neg, neg_inj]

lemma clock_iff {μ : Measure ℝ} {W : Measure Trail}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W]
    {b σ : ℝ} (hσ : 0 < σ) (A : Clock) :
    (∀ t : ℝ≥0, (A t : ℝ) = ∫ r in (0 : ℝ)..(t : ℝ),
        speed b σ (positive (processLaw μ W b A) r.toNNReal)) ↔
    (fun s => (A.symm s : ℝ)) = prim (density b σ (survival μ W (drift b A.symm))) := by
  simp only [process_mass, speed_inv]
  let p := survival μ W (drift b A.symm)
  exact inverse_iff (density_anti b hσ p) (rate_pos b hσ p) A

def translate (b σ : ℝ) (p : Profile) (t : ℝ≥0) : ℝ :=
  b * prim (density b σ p) t

lemma translate_cont (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : Profile) :
    Continuous (translate b σ p) :=
  continuous_const.mul (prim_cont (density_anti b hσ p))

lemma drift_eq {b σ : ℝ} {T : Clock} {p : Profile}
    (h : (fun t => (T t : ℝ)) = prim (density b σ p)) :
    drift b T = translate b σ p := by
  ext t
  exact congrArg (b * ·) (congrFun h t)

/-! ## The change in the deterministic drift -/

def lip (b σ : ℝ) : ℝ := (4 * |b|) / σ ^ 2

lemma lip_nonneg (b σ : ℝ) : 0 ≤ lip b σ := by
  unfold lip
  positivity

lemma lip_rate {b σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (p q : Profile) (s : ℝ≥0) (h : lev p s - lev q s ≤ D) :
    b * (density b σ p s - density b σ q s) ≤ lip b σ * D := by
  have h₁ := (lev_range p s).1
  have h₂ := (lev_range p s).2
  have h₃ := (lev_range q s).1
  have h₄ := (lev_range q s).2
  by_cases hb : 0 < b
  · have hr : (lev p s - lev q s) * (2 + lev p s + lev q s) ≤ 4 * D :=
      calc
        _ ≤ D * (2 + lev p s + lev q s) := mul_le_mul_of_nonneg_right h (by linarith)
        _ ≤ 4 * D := by nlinarith
    simp only [density, rate, if_pos hb, lip, abs_of_pos hb]
    field_simp
    linarith only [hr]
  · simp only [density, rate, if_neg hb, sub_self, mul_zero]
    exact mul_nonneg (lip_nonneg _ _) hD

lemma translate_estimate {b σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (p q : Profile) {u t : ℝ≥0} (hut : u ≤ t)
    (h : ∀ s ≤ t, lev p s - lev q s ≤ D) :
    translate b σ p t - translate b σ q t -
      (translate b σ p u - translate b σ q u) ≤ ((t : ℝ) - u) * (lip b σ * D) := by
  have hp := density_anti b hσ p
  have hq := density_anti b hσ q
  let f := fun x : ℝ => density b σ p x.toNNReal
  let g := fun x : ℝ => density b σ q x.toNNReal
  have hi : IntervalIntegrable f volume (u : ℝ) (t : ℝ) := prim_int hp _ _
  have hj : IntervalIntegrable g volume (u : ℝ) (t : ℝ) := prim_int hq _ _
  have ha := intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hut)
    ((hi.sub hj).const_mul b) (intervalIntegrable_const (c := lip b σ * D))
    (fun r hr => lip_rate hσ hD p q r.toNNReal (h _ (by simpa using Real.toNNReal_mono hr.2)))
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi hj] at ha
  unfold f g at ha
  rw [← prim_sub hp, ← prim_sub hq] at ha
  unfold translate
  linarith only [ha]

/-! ## A fixed point and a comparison on each time interval -/

lemma translate_mono_on {b σ : ℝ} (hσ : 0 < σ) (p q : Profile) (t : ℝ≥0)
    (h : ∀ s ≤ t, lev p s ≤ lev q s) :
    translate b σ p t ≤ translate b σ q t := by
  have he := translate_estimate (b := b) hσ (le_refl (0 : ℝ)) p q
    (u := 0) (t := t) zero_le (fun s hs => sub_nonpos.mpr (h s hs))
  simpa [translate, prim_zero, sub_nonpos] using he

lemma fixed_family {α : Type} [CompleteLattice α] (F : α → α) (hF : Monotone F) :
    ∃ x, F x = x := by
  let G : α →o α := ⟨F, hF⟩
  exact ⟨G.gfp, G.map_gfp⟩

lemma has_profile (μ : Measure ℝ) (W : Measure Trail)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W] (b : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ p : Profile, survival μ W (translate b σ p) = p := by
  apply fixed_family (α := Profile) (fun p => survival μ W (translate b σ p))
  intro p q h t
  exact mass_mono μ W (d := translate b σ p) (e := translate b σ q)
    (fun s => translate_mono_on hσ p q s (fun r _ => h (OrderDual.toDual r)))
    (OrderDual.ofDual t)

lemma ramp_estimate {b σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (p q : Profile) {u v : ℝ≥0} (hu : u < v)
    (h₀ : ∀ s ≤ u, lev p s ≤ lev q s)
    (h : ∀ s ≤ v, lev p s - lev q s ≤ D) (t : ℝ≥0) (ht : t ≤ v) :
    translate b σ p t - translate b σ q t ≤
      ramp u v t * (lip b σ * D * ((v - u : ℝ≥0) : ℝ)) := by
  by_cases hr : t ≤ u
  · exact (sub_nonpos.mpr (translate_mono_on hσ p q t
      (fun s hs => h₀ s (hs.trans hr)))).trans
        (mul_nonneg (ramp_nonneg hu t)
          (mul_nonneg (mul_nonneg (lip_nonneg _ _) hD) (by positivity)))
  have ht' := le_of_not_ge hr
  have he := translate_estimate (b := b) hσ hD p q ht'
    (fun s hs => h s (hs.trans ht))
  have he' := translate_mono_on (b := b) hσ p q u h₀
  unfold ramp
  rw [min_eq_left ht, min_eq_right ht', NNReal.coe_sub hu.le,
    mul_comm (lip b σ * D), ← mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hu).ne')]
  linarith only [he, he']

/-! ## Local geometric convergence of the difference bound -/

section

variable {μ : Measure ℝ} {W : Measure Trail}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure W] {b σ : ℝ} {p q : Profile}

lemma level_eq (hp : survival μ W (translate b σ p) = p) (s : ℝ≥0) :
    lev p s = mass μ W (translate b σ p) s :=
  (congrArg (fun r => lev r s) hp).symm

lemma at_start (hp : survival μ W (translate b σ p) = p)
    (hq : survival μ W (translate b σ q) = q) : lev p 0 = lev q 0 := by
  rw [level_eq hp, level_eq hq]
  have he : {z | Alive (translate b σ p) 0 z} =
      {z | Alive (translate b σ q) 0 z} := by
    ext z
    simp [Alive, translate, prim_zero, nonpos_iff_eq_zero]
  unfold mass
  rw [he]

lemma extend_order (hW : IsBrownianReal pathVal W) (hσ : 0 < σ)
    (hp : survival μ W (translate b σ p) = p)
    (hq : survival μ W (translate b σ q) = q)
    {u v : ℝ≥0} (hu : u < v) (hs : 4 * lip b σ * √((v - u : ℝ≥0) : ℝ) ≤ 1)
    (h₀ : ∀ s ≤ u, lev p s ≤ lev q s) :
    ∀ s ≤ v, lev p s ≤ lev q s := by
  have hl : ∀ n : ℕ, ∀ s ≤ v, lev p s - lev q s ≤ (1 / 2 : ℝ)^n := by
    intro n
    induction n with
    | zero =>
      intro s _
      rw [pow_zero]
      linarith [(lev_range p s).2, (lev_range q s).1]
    | succ n ih =>
      intro s h
      rw [level_eq hp, level_eq hq, pow_succ, mul_one_div]
      refine mass_estimate hW μ (translate_cont b hσ p) (translate_cont b hσ q)
        hu (lip_nonneg b σ) (by positivity) hs ?_
      exact fun t ht => ramp_estimate hσ (by positivity) p q hu h₀ ih t (ht.trans h)
  intro t ht
  exact sub_nonpos.mp (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n => hl n t ht))

end

/-! ## Propagate the order over the half-line -/

lemma uniform_step {C : ℝ} (hc : 0 ≤ C) :
    ∃ δ : ℝ≥0, 0 < δ ∧ 4 * C * √(δ : ℝ) ≤ 1 := by
  have h : 0 < 1 + 4 * C := by positivity
  refine ⟨⟨(1 / (1 + 4 * C)) ^ 2, by positivity⟩, ?_, ?_⟩
  · change (0 : ℝ) < (1 / (1 + 4 * C)) ^ 2
    positivity
  · change 4 * C * √((1 / (1 + 4 * C)) ^ 2) ≤ 1
    rw [Real.sqrt_sq (by positivity), mul_one_div, div_le_iff₀ h]
    linarith

lemma profile_le {μ : Measure ℝ} {W : Measure Trail}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W] {b σ : ℝ} {p q : Profile}
    (hW : IsBrownianReal pathVal W) (hσ : 0 < σ)
    (hp : survival μ W (translate b σ p) = p)
    (hq : survival μ W (translate b σ q) = q) : p ≤ q := by
  obtain ⟨δ, hδ, hc⟩ := uniform_step (lip_nonneg b σ)
  have h : ∀ n : ℕ, ∀ s ≤ (n : ℝ≥0) * δ, lev p s ≤ lev q s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have he : s = 0 := le_antisymm (by simpa using hs) zero_le
      rw [he, at_start hp hq]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine extend_order hW hσ hp hq (lt_add_of_pos_right _ hδ) ?_ ih
      rwa [add_tsub_cancel_left]
  intro t
  let s := OrderDual.ofDual t
  obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) / δ)
  have hδ' : (0 : ℝ) < δ := hδ
  have hn' : s ≤ (n : ℝ≥0) * δ := NNReal.coe_le_coe.mp
    (by simpa using ((div_lt_iff₀ hδ').mp hn).le)
  exact h n s hn'

/-! ## Return to the complete process law -/

section

variable {μ : Measure ℝ} {W : Measure Trail}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure W] {b σ : ℝ}

lemma weak_exists (μ : Measure ℝ) (W : Measure Trail)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure W] (b : ℝ) (hσ : 0 < σ) :
    ∃ A : Clock, IsWeakLaw μ W b σ (processLaw μ W b A) := by
  obtain ⟨p, hp⟩ := has_profile μ W b hσ
  obtain ⟨T, hT⟩ := clock_exists b hσ p
  refine ⟨T.symm, Measure.isProbabilityMeasure_map (stopped_meas b T.symm).aemeasurable,
    T.symm, rfl, (clock_iff (μ := μ) (W := W) (b := b) hσ T.symm).mpr ?_⟩
  rw [OrderIso.symm_symm, drift_eq hT, hp]
  exact hT

lemma weak_unique (hW : IsBrownianReal pathVal W) (hσ : 0 < σ)
    {L M : Measure (ℝ≥0 → ℝ)} (hL : IsWeakLaw μ W b σ L)
    (hM : IsWeakLaw μ W b σ M) : L = M := by
  obtain ⟨-, A, rfl, ha⟩ := hL
  obtain ⟨-, B, rfl, hb⟩ := hM
  have hA := (clock_iff (μ := μ) (W := W) (b := b) hσ A).mp ha
  have hB := (clock_iff (μ := μ) (W := W) (b := b) hσ B).mp hb
  let p := survival μ W (drift b A.symm)
  let q := survival μ W (drift b B.symm)
  have hp : survival μ W (translate b σ p) = p := by
    rw [← drift_eq hA]
  have hq : survival μ W (translate b σ q) = q := by
    rw [← drift_eq hB]
  have he : p = q := le_antisymm (profile_le hW hσ hp hq) (profile_le hW hσ hq hp)
  have hc : A.symm = B.symm := by
    have h := hA.trans ((congrArg (fun r => prim (density b σ r)) he).trans hB.symm)
    exact OrderIso.ext (funext fun s => NNReal.eq (congrFun h s))
  have hab : A = B := congrArg OrderIso.symm hc
  rw [hab]

end

end

end OMA.S_mo_395684

open OMA.S_mo_395684

theorem OMA.solution : type_of% @OMA.S_mo_395684.main := by
  intro μ _ hμ W _ hW b σ hσ
  obtain ⟨A, hA⟩ := weak_exists μ W b hσ
  exact ⟨processLaw μ W b A, ⟨hA, initial_law hμ hW b A⟩,
    fun _ h => weak_unique hW hσ h.1 hA⟩
