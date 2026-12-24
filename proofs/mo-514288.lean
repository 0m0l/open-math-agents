import OMAStatements.S_mo_514288
import Mathlib

-- Credit: @pankajarm
/-!
Minkowski existence and uniqueness for three-dimensional polytopes with mixed causal conormals.

Put `a i = J (n i)` with `J` the Lorentz reflection, so that the polytope is `{x | ⟪a i, x⟫ ≤ b i}`,
and let `V b` be its volume. The intrinsic facet weight is exactly the derivative of `V` in the variable `b i`.
* Existence: maximise `V b * exp (-∑ w i * b i)` and rescale.
* Uniqueness: `V` is log-concave (Prekopa, by the one-dimensional transport argument applied three times), so
  every critical point is a global maximum. Equality in Prekopa for the slices orthogonal to `a i` makes the
  normalised slice distributions translates of each other, so the support numbers differ by the inner product
  of `a i` with the difference of the centroids.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace MK

/-- log-concavity for nonnegative functions. -/
structure LC {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → ℝ) : Prop where
  nn : ∀ x, 0 ≤ F x
  lc : ∀ x y, ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 → F x ^ p * F y ^ q ≤ F (p • x + q • y)

lemma LC.pos {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E → ℝ} (h : LC F) {x y : E}
    (hx : 0 < F x) (hy : 0 < F y) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    0 < F (p • x + q • y) := by
  rcases hp.eq_or_lt with rfl | hp
  · have : q = 1 := by linarith
    subst this; simpa using hy
  rcases hq.eq_or_lt with rfl | hq
  · have : p = 1 := by linarith
    subst this; simpa using hx
  exact lt_of_lt_of_le (by positivity) (h.lc x y p q hp hq hpq)

lemma LC.convex_pos {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E → ℝ} (h : LC F) :
    Convex ℝ {x | 0 < F x} := by
  intro x hx y hy p q hp hq hpq
  exact h.pos hx hy hp hq hpq

lemma LC.concaveOn {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E → ℝ} (h : LC F) :
    ConcaveOn ℝ {x | 0 < F x} (fun x => Real.log (F x)) := by
  refine ⟨h.convex_pos, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hx' : 0 < F x := hx
  have hy' : 0 < F y := hy
  rcases hp.eq_or_lt with rfl | hp
  · have : q = 1 := by linarith
    subst this; simp
  rcases hq.eq_or_lt with rfl | hq
  · have : p = 1 := by linarith
    subst this; simp
  have h1 := h.lc x y p q hp hq hpq
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx', Real.log_rpow hy'] at h2
  simpa using h2

lemma pos_of_mem_int {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ interior {x | 0 < f x}) : 0 < f x := by
  have h : x ∈ {x | 0 < f x} := interior_subset hx
  exact h

lemma LC.continuousOn {f : ℝ → ℝ} (h : LC f) : ContinuousOn f (interior {x | 0 < f x}) := by
  have h1 : ConcaveOn ℝ (interior {x | 0 < f x}) (fun x => Real.log (f x)) :=
    h.concaveOn.subset interior_subset h.convex_pos.interior
  have h2 := h1.continuousOn isOpen_interior
  have h3 : ContinuousOn (fun x => Real.exp (Real.log (f x))) (interior {x | 0 < f x}) :=
    Real.continuous_exp.comp_continuousOn h2
  refine h3.congr ?_
  intro x hx
  have : 0 < f x := pos_of_mem_int hx
  simp [Real.exp_log this]

/-- Quantile function of a log-concave density. -/
lemma quantile {f : ℝ → ℝ} (h : LC f) (hi : Integrable f) (hV : 0 < ∫ x, f x) :
    ∃ r : ℝ → ℝ, ∀ α ∈ Ioo (0:ℝ) 1, 0 < f (r α) ∧ ContinuousAt f (r α) ∧
      HasDerivAt r ((∫ x, f x) / f (r α)) α ∧ ∫ x in Iic (r α), f x = α * ∫ x, f x := by
  set V := ∫ x, f x with hVdef
  set U : ℝ → ℝ := fun x => ∫ t in Iic x, f t with hU
  set J : Set ℝ := interior {x | 0 < f x} with hJ
  have hJo : IsOpen J := isOpen_interior
  have hcont := h.continuousOn
  have hUmono : Monotone U := by
    intro x y hxy
    exact setIntegral_mono_set hi.integrableOn (ae_of_all _ h.nn) (Iic_subset_Iic.2 hxy).eventuallyLE
  have hUder : ∀ x ∈ J, HasDerivAt U (f x) x := by
    intro x hx
    have h1 : HasDerivAt (fun u => ∫ t in x..u, f t) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable)
        (hi.aestronglyMeasurable.stronglyMeasurableAtFilter)
        (hcont.continuousAt (hJo.mem_nhds hx))
    have h2 : U = fun u => U x + ∫ t in x..u, f t := by
      funext u
      have := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic x)) (hi.integrableOn (s := Iic u))
      simp only [hU]
      linarith
    rw [h2]
    exact h1.const_add _
  have hUcont : Continuous U := by
    have h2 : U = fun u => U 0 + ∫ t in (0:ℝ)..u, f t := by
      funext u
      have := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic 0)) (hi.integrableOn (s := Iic u))
      simp only [hU]
      linarith
    rw [h2]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0)
  have hbot : Tendsto U atBot (𝓝 0) := by
    have := tendsto_setIntegral_of_antitone (μ := volume) (f := f) (s := fun x : ℝᵒᵈ => Iic (OrderDual.ofDual x))
      (fun _ => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab) ⟨OrderDual.toDual 0, hi.integrableOn⟩
    have h0 : (⋂ x : ℝᵒᵈ, Iic (OrderDual.ofDual x)) = (∅ : Set ℝ) := by
      ext y
      simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact ⟨OrderDual.toDual (y - 1), by simp⟩
    rw [h0] at this
    simp only [Measure.restrict_empty, integral_zero_measure] at this
    exact this
  have htop : Tendsto U atTop (𝓝 V) := by
    have := tendsto_setIntegral_of_monotone (μ := volume) (f := f) (s := fun x : ℝ => Iic x)
      (fun _ => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab) hi.integrableOn
    rw [iUnion_Iic] at this
    simpa using this
  have hmemJ : ∀ x, 0 < U x → U x < V → x ∈ J := by
    intro x h0 h1
    have hy : ∃ y < x, 0 < f y := by
      by_contra hcon
      push Not at hcon
      have : U x = 0 := by
        simp only [hU]
        rw [integral_Iic_eq_integral_Iio]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        exact le_antisymm (hcon t ht) (h.nn t)
      linarith
    have hz : ∃ z > x, 0 < f z := by
      by_contra hcon
      push Not at hcon
      have h3 : ∫ t in Ioi x, f t = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        exact le_antisymm (hcon t ht) (h.nn t)
      have h4 := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn (μ := volume)
      simp only [hU] at h1
      linarith
    obtain ⟨y, hyx, hy⟩ := hy
    obtain ⟨z, hzx, hz⟩ := hz
    have hsub : Ioo y z ⊆ {x | 0 < f x} :=
      Ioo_subset_Icc_self.trans (h.convex_pos.ordConnected.out hy hz)
    exact (interior_maximal hsub isOpen_Ioo) ⟨hyx, hzx⟩
  have hinj : ∀ x ∈ J, ∀ y, U x = U y → x = y := by
    have key : ∀ x ∈ J, ∀ y, (0 < U y ∧ U y < V → y ∈ J) → x < y → U x < U y := by
      intro x hx y _ hxy
      obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z, x < z ∧ z < y ∧ Icc x z ⊆ J := by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo x hx
        refine ⟨x + min (ε/2) ((y-x)/2), ?_, ?_, ?_⟩
        · have : 0 < min (ε/2) ((y-x)/2) := lt_min (by linarith) (by linarith)
          linarith
        · have : min (ε/2) ((y-x)/2) ≤ (y-x)/2 := min_le_right _ _
          linarith
        · intro t ht
          apply hb
          have : min (ε/2) ((y-x)/2) ≤ ε/2 := min_le_left _ _
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
      have h1 : U x < U z := by
        have h5 : 0 < ∫ t in x..z, f t := by
          apply intervalIntegral.intervalIntegral_pos_of_pos_on hi.intervalIntegrable _ hz1
          intro t ht
          exact pos_of_mem_int (hz3 ⟨ht.1.le, ht.2.le⟩)
        have := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic x)) (hi.integrableOn (s := Iic z))
        simp only [hU]
        linarith
      exact h1.trans_le (hUmono hz2.le)
    have key2 : ∀ x ∈ J, ∀ y, y < x → U y < U x := by
      intro x hx y hxy
      obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z, z < x ∧ y < z ∧ Icc z x ⊆ J := by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo x hx
        refine ⟨x - min (ε/2) ((x-y)/2), ?_, ?_, ?_⟩
        · have : 0 < min (ε/2) ((x-y)/2) := lt_min (by linarith) (by linarith)
          linarith
        · have : min (ε/2) ((x-y)/2) ≤ (x-y)/2 := min_le_right _ _
          linarith
        · intro t ht
          apply hb
          have : min (ε/2) ((x-y)/2) ≤ ε/2 := min_le_left _ _
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
      have h1 : U z < U x := by
        have h5 : 0 < ∫ t in z..x, f t := by
          apply intervalIntegral.intervalIntegral_pos_of_pos_on hi.intervalIntegrable _ hz1
          intro t ht
          exact pos_of_mem_int (hz3 ⟨ht.1.le, ht.2.le⟩)
        have := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic z)) (hi.integrableOn (s := Iic x))
        simp only [hU]
        linarith
      exact (hUmono hz2.le).trans_lt h1
    intro x hx y hxy
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd hxy (key x hx y (fun hh => hmemJ y hh.1 hh.2) h1).ne
    · exact h1
    · exact absurd hxy.symm (key2 x hx y h1).ne
  have hex : ∀ α ∈ Ioo (0:ℝ) 1, ∃ x, U x = α * V := by
    intro α hα
    have h1 : 0 < α * V := mul_pos hα.1 hV
    have h2 : α * V < V := by nlinarith [hα.2]
    obtain ⟨x, hx⟩ := (hbot.eventually_lt_const h1).exists
    obtain ⟨y, hy⟩ := (htop.eventually_const_lt h2).exists
    exact mem_range_of_exists_le_of_exists_ge hUcont ⟨x, hx.le⟩ ⟨y, hy.le⟩
  classical
  choose! r hr using hex
  have hrJ : ∀ α ∈ Ioo (0:ℝ) 1, r α ∈ J := by
    intro α hα
    apply hmemJ
    · rw [hr α hα]; exact mul_pos hα.1 hV
    · rw [hr α hα]; nlinarith [hα.2]
  have hsm : StrictMonoOn r (Ioo 0 1) := by
    intro α hα β hβ hab
    by_contra hcon
    push Not at hcon
    have := hUmono hcon
    rw [hr α hα, hr β hβ] at this
    nlinarith
  refine ⟨r, fun α hα => ?_⟩
  have hfpos : 0 < f (r α) := pos_of_mem_int (hrJ α hα)
  have hcr : ContinuousAt r α := by
    apply hsm.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hα.1 hα.2)
    have hopen : {x | U x ∈ Ioo 0 V} ∈ 𝓝 (r α) := by
      apply hUcont.continuousAt.preimage_mem_nhds
      apply Ioo_mem_nhds
      · rw [hr α hα]; exact mul_pos hα.1 hV
      · rw [hr α hα]; nlinarith [hα.2]
    filter_upwards [hopen] with x hx
    have hβ : U x / V ∈ Ioo (0:ℝ) 1 := ⟨div_pos hx.1 hV, (div_lt_one hV).2 hx.2⟩
    refine ⟨U x / V, hβ, ?_⟩
    apply hinj _ (hrJ _ hβ)
    rw [hr _ hβ]
    field_simp
  refine ⟨hfpos, hcont.continuousAt (hJo.mem_nhds (hrJ α hα)), ?_, hr α hα⟩
  have h1 : HasDerivAt (fun x => U x / V) (f (r α) / V) (r α) := (hUder _ (hrJ α hα)).div_const V
  have h2 := HasDerivAt.of_local_left_inverse hcr h1 (by positivity) (by
    filter_upwards [Ioo_mem_nhds hα.1 hα.2] with β hβ
    rw [hr β hβ]; field_simp)
  simpa [inv_div] using h2

/-- `r` is a quantile function of `f`. -/
def QF (f r : ℝ → ℝ) : Prop :=
  ∀ α ∈ Ioo (0:ℝ) 1, 0 < f (r α) ∧ ContinuousAt f (r α) ∧
      HasDerivAt r ((∫ x, f x) / f (r α)) α ∧ ∫ x in Iic (r α), f x = α * ∫ x, f x

lemma pl_aux {f g h r s : ℝ → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hh0 : ∀ x, 0 ≤ h x) (hhi : Integrable h)
    (hfg : ∀ x y, f x ^ p * g y ^ q ≤ h (p * x + q * y))
    (hr : QF f r) (hs : QF g s) (hf : 0 < ∫ x, f x) (hg : 0 < ∫ x, g x) :
    IntegrableOn (fun α => (p * ((∫ x, f x) / f (r α)) + q * ((∫ x, g x) / g (s α))) *
      h (p * r α + q * s α)) (Ioo 0 1) ∧
    ∫ α in Ioo (0:ℝ) 1, (p * ((∫ x, f x) / f (r α)) + q * ((∫ x, g x) / g (s α))) *
      h (p * r α + q * s α) ≤ ∫ x, h x ∧
    ∀ α ∈ Ioo (0:ℝ) 1, (p * ((∫ x, f x) / f (r α)) + q * ((∫ x, g x) / g (s α))) *
      (f (r α) ^ p * g (s α) ^ q) ≤ (p * ((∫ x, f x) / f (r α)) + q * ((∫ x, g x) / g (s α))) *
      h (p * r α + q * s α) := by
  set Vf := ∫ x, f x
  set Vg := ∫ x, g x
  set z : ℝ → ℝ := fun α => p * r α + q * s α with hz
  set z' : ℝ → ℝ := fun α => p * (Vf / f (r α)) + q * (Vg / g (s α)) with hz'
  have hpos : ∀ α ∈ Ioo (0:ℝ) 1, 0 < z' α := by
    intro α hα
    have h1 := (hr α hα).1
    have h2 := (hs α hα).1
    simp only [hz']
    positivity
  have hder : ∀ α ∈ Ioo (0:ℝ) 1, HasDerivAt z (z' α) α := by
    intro α hα
    exact ((hr α hα).2.2.1.const_mul p).add ((hs α hα).2.2.1.const_mul q)
  have hsm : StrictMonoOn z (Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    · intro α hα
      exact (hder α hα).continuousAt.continuousWithinAt
    · intro α hα
      rw [interior_Ioo] at hα
      rw [(hder α hα).deriv]
      exact hpos α hα
  have hw : ∀ α ∈ Ioo (0:ℝ) 1, HasDerivWithinAt z (z' α) (Ioo 0 1) α :=
    fun α hα => (hder α hα).hasDerivWithinAt
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hw hsm.injOn h
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hw hsm.injOn h).1
    hhi.integrableOn
  have h3 : ∀ α ∈ Ioo (0:ℝ) 1, |z' α| • h (z α) = z' α * h (z α) := by
    intro α hα
    rw [abs_of_pos (hpos α hα), smul_eq_mul]
  refine ⟨h2.congr_fun h3 measurableSet_Ioo, ?_, ?_⟩
  · rw [← setIntegral_congr_fun measurableSet_Ioo h3, ← h1]
    exact setIntegral_le_integral hhi (ae_of_all _ hh0)
  · intro α hα
    exact mul_le_mul_of_nonneg_left (hfg _ _) (hpos α hα).le

lemma amgm_aux {A B a b p q : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    A ^ p * B ^ q ≤ (p * (A / a) + q * (B / b)) * (a ^ p * b ^ q) := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le (div_pos hA ha).le (div_pos hB hb).le hpq
  have h2 : A ^ p * B ^ q = ((A / a) ^ p * (B / b) ^ q) * (a ^ p * b ^ q) := by
    rw [Real.div_rpow hA.le ha.le, Real.div_rpow hB.le hb.le]
    have : 0 < a ^ p := by positivity
    have : 0 < b ^ q := by positivity
    field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma prekopa1 {f g h : ℝ → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hlf : LC f) (hlg : LC g) (hif : Integrable f) (hig : Integrable g)
    (hh0 : ∀ x, 0 ≤ h x) (hhi : Integrable h)
    (hfg : ∀ x y, f x ^ p * g y ^ q ≤ h (p * x + q * y)) :
    (∫ x, f x) ^ p * (∫ x, g x) ^ q ≤ ∫ x, h x := by
  have hh : 0 ≤ ∫ x, h x := integral_nonneg hh0
  have hf0 : 0 ≤ ∫ x, f x := integral_nonneg fun x => hlf.nn x
  have hg0 : 0 ≤ ∫ x, g x := integral_nonneg fun x => hlg.nn x
  rcases hf0.eq_or_lt with hf | hf
  · rw [← hf, Real.zero_rpow hp.ne']; simpa using hh
  rcases hg0.eq_or_lt with hg | hg
  · rw [← hg, Real.zero_rpow hq.ne']; simpa using hh
  obtain ⟨r, hr⟩ := quantile hlf hif hf
  obtain ⟨s, hs⟩ := quantile hlg hig hg
  obtain ⟨h1, h2, h3⟩ := pl_aux hp hq hh0 hhi hfg hr hs hf hg
  refine le_trans ?_ h2
  have h4 : ∫ α in Ioo (0:ℝ) 1, (∫ x, f x) ^ p * (∫ x, g x) ^ q =
      (∫ x, f x) ^ p * (∫ x, g x) ^ q := by
    rw [setIntegral_const]; simp
  rw [← h4]
  apply setIntegral_mono_on (integrableOn_const (by simp)) h1 measurableSet_Ioo
  intro α hα
  exact (amgm_aux hf hg (hr α hα).1 (hs α hα).1 hp hq hpq).trans (h3 α hα)

/-- Prekopa: marginals of log-concave functions are log-concave. -/
lemma LC.integral {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E × ℝ → ℝ} (h : LC F)
    (hi : ∀ e, Integrable (fun s => F (e, s))) : LC (fun e => ∫ s, F (e, s)) := by
  have hsec : ∀ e, LC (fun s => F (e, s)) := by
    intro e
    refine ⟨fun x => h.nn _, ?_⟩
    intro x y p q hp hq hpq
    have := h.lc (e, x) (e, y) p q hp hq hpq
    simpa [← add_smul, hpq] using this
  refine ⟨fun e => integral_nonneg fun s => h.nn _, ?_⟩
  intro x y p q hp hq hpq
  apply prekopa1 hp hq hpq (hsec x) (hsec y) (hi x) (hi y) (fun s => h.nn _) (hi _)
  intro s t
  have := h.lc (x, s) (y, t) p q hp hq hpq
  simpa using this

/-- Equality in Prekopa: normalized distribution functions are translates. -/
lemma prekopa_eq {f g h : ℝ → ℝ} 
    (hlf : LC f) (hlg : LC g) (hif : Integrable f) (hig : Integrable g)
    (hh0 : ∀ x, 0 ≤ h x) (hhi : Integrable h)
    (hfg : ∀ x y, f x ^ (1/2:ℝ) * g y ^ (1/2:ℝ) ≤ h ((1/2) * x + (1/2) * y))
    (hf : 0 < ∫ x, f x) (hg : 0 < ∫ x, g x)
    (heq : ∫ x, h x ≤ (∫ x, f x) ^ (1/2:ℝ) * (∫ x, g x) ^ (1/2:ℝ)) :
    ∃ τ : ℝ, ∀ x, (∫ t in Iic (x + τ), g t) / (∫ t, g t) = (∫ t in Iic x, f t) / (∫ t, f t) := by
  obtain ⟨r, hr⟩ := quantile hlf hif hf
  obtain ⟨s, hs⟩ := quantile hlg hig hg
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨h1, h2, h3⟩ := pl_aux hhalf hhalf hh0 hhi hfg hr hs hf hg
  set Vf := ∫ x, f x with hVf
  set Vg := ∫ x, g x with hVg
  set C := Vf ^ (1/2:ℝ) * Vg ^ (1/2:ℝ) with hC
  set G : ℝ → ℝ := fun α => ((1/2) * (Vf / f (r α)) + (1/2) * (Vg / g (s α))) *
      h ((1/2) * r α + (1/2) * s α) with hG
  have hge : ∀ α ∈ Ioo (0:ℝ) 1, C ≤ G α := fun α hα =>
    (amgm_aux hf hg (hr α hα).1 (hs α hα).1 hhalf hhalf (by norm_num)).trans (h3 α hα)
  have hint : IntegrableOn (fun α => G α - C) (Ioo 0 1) := h1.sub (by simp)
  have hzero : ∫ α in Ioo (0:ℝ) 1, (G α - C) = 0 := by
    apply le_antisymm
    · have : ∫ α in Ioo (0:ℝ) 1, (G α - C) = (∫ α in Ioo (0:ℝ) 1, G α) - C := by
        rw [integral_sub h1 (by simp)]; simp
      rw [this]
      linarith
    · exact setIntegral_nonneg measurableSet_Ioo fun α hα => by linarith [hge α hα]
  have hae : (fun α => G α - C) =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
    rw [← setIntegral_eq_zero_iff_of_nonneg_ae _ hint]
    · exact hzero
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
      simpa using hge α hα
  have hae2 : (fun α => Vf / f (r α)) =ᵐ[volume.restrict (Ioo 0 1)] (fun α => Vg / g (s α)) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with α h0 hα
    have h0' : G α = C := by simpa [sub_eq_zero] using h0
    have h4 := h3 α hα
    have hfp := (hr α hα).1
    have hgp := (hs α hα).1
    change _ ≤ G α at h4
    rw [h0'] at h4
    set A := Vf / f (r α) with hA
    set B := Vg / g (s α) with hB
    have hAp : 0 < A := div_pos hf hfp
    have hBp : 0 < B := div_pos hg hgp
    have hCe : C = (A ^ (1/2:ℝ) * B ^ (1/2:ℝ)) * (f (r α) ^ (1/2:ℝ) * g (s α) ^ (1/2:ℝ)) := by
      rw [hA, hB, Real.div_rpow hf.le hfp.le, Real.div_rpow hg.le hgp.le]
      have : 0 < f (r α) ^ (1/2:ℝ) := by positivity
      have : 0 < g (s α) ^ (1/2:ℝ) := by positivity
      field_simp
      try exact hC
    rw [hCe] at h4
    have h5 := le_of_mul_le_mul_right h4 (by positivity)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h5
    have h6 : (Real.sqrt A - Real.sqrt B)^2 ≤ 0 := by
      nlinarith [Real.sq_sqrt hAp.le, Real.sq_sqrt hBp.le]
    have h7 : Real.sqrt A = Real.sqrt B := by nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
    exact (Real.sqrt_inj hAp.le hBp.le).1 h7
  have hEq : EqOn (fun α => Vf / f (r α)) (fun α => Vg / g (s α)) (Ioo 0 1) := by
    apply Measure.eqOn_open_of_ae_eq hae2 isOpen_Ioo
    · intro α hα
      have h5 := hr α hα
      exact (ContinuousAt.div continuousAt_const
        (ContinuousAt.comp (f := r) h5.2.1 h5.2.2.1.continuousAt) h5.1.ne').continuousWithinAt
    · intro α hα
      have h5 := hs α hα
      exact (ContinuousAt.div continuousAt_const
        (ContinuousAt.comp (f := s) h5.2.1 h5.2.2.1.continuousAt) h5.1.ne').continuousWithinAt
  have hconst : ∃ τ, ∀ α ∈ Ioo (0:ℝ) 1, s α = r α + τ := by
    have hd : ∀ α ∈ Ioo (0:ℝ) 1, HasDerivAt (fun α => s α - r α) 0 α := by
      intro α hα
      have := (hs α hα).2.2.1.sub (hr α hα).2.2.1
      have h8 := hEq hα
      simp only at h8
      rw [← h8, sub_self] at this
      exact this
    have hmem : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    refine ⟨s (1/2) - r (1/2), fun α hα => ?_⟩
    have := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hα hmem
    linarith
  obtain ⟨τ, hτ⟩ := hconst
  refine ⟨τ, ?_⟩
  -- one sided comparison
  have key : ∀ (f g r s : ℝ → ℝ) (τ : ℝ), Integrable f → Integrable g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      0 < ∫ x, f x → 0 < ∫ x, g x → QF f r → QF g s → (∀ α ∈ Ioo (0:ℝ) 1, s α = r α + τ) → 
      ∀ x, (∫ t in Iic (x + τ), g t) / (∫ t, g t) ≤ (∫ t in Iic x, f t) / (∫ t, f t) := by
    intro f g r s τ hif hig hf0 hg0 hf hg hr hs hτ x
    apply le_of_forall_gt_imp_ge_of_dense
    intro α hα
    have h0 : 0 ≤ (∫ t in Iic x, f t) / (∫ t, f t) :=
      div_nonneg (setIntegral_nonneg measurableSet_Iic fun t _ => hf0 t) hf.le
    rcases lt_or_ge α 1 with h1 | h1
    · have hα' : α ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt hα, h1⟩
      have hx : x ≤ r α := by
        by_contra hcon
        push Not at hcon
        have h2 := setIntegral_mono_set (hif.integrableOn (s := Iic x)) (ae_of_all _ hf0) (Iic_subset_Iic.2 hcon.le).eventuallyLE
        rw [(hr α hα').2.2.2] at h2
        rw [div_lt_iff₀ hf] at hα
        linarith
      rw [div_le_iff₀ hg, ← (hs α hα').2.2.2]
      apply setIntegral_mono_set hig.integrableOn (ae_of_all _ hg0) (Iic_subset_Iic.2 _).eventuallyLE
      rw [hτ α hα']
      linarith
    · refine le_trans ?_ h1
      rw [div_le_one hg]
      exact setIntegral_le_integral hig (ae_of_all _ hg0)
  intro x
  apply le_antisymm
  · exact key f g r s τ hif hig hlf.nn hlg.nn hf hg hr hs hτ x
  · have := key g f s r (-τ) hig hif hlg.nn hlf.nn hg hf hs hr (fun α hα => by rw [hτ α hα]; ring) (x + τ)
    simpa using this

abbrev Sp := EuclideanSpace ℝ (Fin 3)
abbrev Pl := EuclideanSpace ℝ (Fin 2)

def Po {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) : Set Sp := {x | ∀ i, ⟪a i, x⟫ ≤ b i}

noncomputable def Vo {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) : ℝ := volume.real (Po a b)

lemma Po_eq_iInter {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) : Po a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by
  ext x; simp [Po]

lemma Po_closed {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) : IsClosed (Po a b) := by
  rw [Po_eq_iInter]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma Po_meas {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) : MeasurableSet (Po a b) :=
  (Po_closed a b).measurableSet

lemma Po_joint_convex {k : ℕ} (a : Fin k → Sp) {b c : Fin k → ℝ} {x y : Sp} (hx : x ∈ Po a b)
    (hy : y ∈ Po a c) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : p • x + q • y ∈ Po a (p • b + q • c) := by
  intro i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx i) hp) (mul_le_mul_of_nonneg_left (hy i) hq)

lemma Po_translate {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) (v : Sp) :
    Po a (fun i => b i + ⟪a i, v⟫) = (fun x => v + x) '' Po a b := by
  ext x
  constructor
  · intro hx
    refine ⟨x - v, fun i => ?_, by simp⟩
    rw [inner_sub_right]
    linarith [hx i]
  · rintro ⟨y, hy, rfl⟩ i
    simp only [inner_add_right]
    linarith [hy i]

lemma Vo_translate {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) (v : Sp) :
    Vo a (fun i => b i + ⟪a i, v⟫) = Vo a b := by
  unfold Vo
  rw [Po_translate, Set.image_add_left, measureReal_def, measureReal_def, measure_preimage_add]

lemma Po_smul {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) {l : ℝ} (hl : 0 < l) :
    Po a (l • b) = l • Po a b := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl.ne']
  simp only [Po, mem_setOf_eq, inner_smul_right, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  rw [inv_mul_le_iff₀ hl]

lemma Vo_smul {k : ℕ} (a : Fin k → Sp) (b : Fin k → ℝ) {l : ℝ} (hl : 0 < l) :
    Vo a (l • b) = l ^ 3 * Vo a b := by
  unfold Vo
  rw [Po_smul a b hl, measureReal_def, measureReal_def, Measure.addHaar_smul]
  simp [abs_of_pos hl, ENNReal.toReal_mul, hl.le]

/-- orthonormal coordinates -/
lemma coord_mp (β : OrthonormalBasis (Fin 3) ℝ Sp) :
    MeasurePreserving (fun x : ℝ × (ℝ × ℝ) => x.1 • β 0 + x.2.1 • β 1 + x.2.2 • β 2) := by
  have h1 := (volume_preserving_finTwoArrow ℝ).symm
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h4 := PiLp.volume_preserving_toLp (Fin 3)
  have h5 := β.repr.symm.measurePreserving
  have h6 := h5.comp (h4.comp (h3.comp h2))
  convert h6 using 1
  funext x
  simp only [Function.comp]
  rw [← OrthonormalBasis.sum_repr_symm]
  simp [Fin.sum_univ_three, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  rfl

lemma exists_basis {ν : Sp} (hν : ‖ν‖ = 1) : ∃ β : OrthonormalBasis (Fin 3) ℝ Sp, β 0 = ν := by
  have h : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => ν)) := by
    constructor
    · intro i; exact hν
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨β, hβ⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨β, hβ 0 (by simp)⟩

lemma exists_slice {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b)) {ν : Sp}
    (hν : ‖ν‖ = 1) : ∃ F : (Fin k → ℝ) × ℝ → ℝ, LC F ∧ (∀ b, Integrable fun s => F (b, s)) ∧
      (∀ b, ∫ s, F (b, s) = Vo a b) ∧
      ∀ b x, ∫ s in Iic x, F (b, s) = volume.real (Po a b ∩ {y | ⟪ν, y⟫ ≤ x}) := by
  obtain ⟨β, hβ⟩ := exists_basis hν
  set Φ : ℝ × (ℝ × ℝ) → Sp := fun x => x.1 • β 0 + x.2.1 • β 1 + x.2.2 • β 2 with hΦ
  have hmp : MeasurePreserving Φ := coord_mp β
  have hΦc : Continuous Φ := by fun_prop
  set G : (((Fin k → ℝ) × ℝ) × ℝ) × ℝ → ℝ := fun z =>
    (Po a z.1.1.1).indicator (fun _ => (1:ℝ)) (Φ (z.1.1.2, (z.1.2, z.2))) with hG
  have o := β.orthonormal
  have h00 : ∀ i j, ⟪β i, β j⟫ = if i = j then (1:ℝ) else 0 := orthonormal_iff_ite.1 o
  have hin0 : ∀ x, ⟪ν, Φ x⟫ = x.1 := by
    intro x
    rw [← hβ]
    simp [hΦ, inner_add_right, inner_smul_right, h00]
  have hin1 : ∀ x, ⟪β 1, Φ x⟫ = x.2.1 := by
    intro x
    simp [hΦ, inner_add_right, inner_smul_right, h00]
  have hin2 : ∀ x, ⟪β 2, Φ x⟫ = x.2.2 := by
    intro x
    simp [hΦ, inner_add_right, inner_smul_right, h00]
  have hLC : LC G := by
    refine ⟨fun x => indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
    intro x y p q hp hq hpq
    by_cases hx : Φ (x.1.1.2, (x.1.2, x.2)) ∈ Po a x.1.1.1
    · by_cases hy : Φ (y.1.1.2, (y.1.2, y.2)) ∈ Po a y.1.1.1
      · have h := Po_joint_convex a hx hy hp.le hq.le
        have h' : p • Φ (x.1.1.2, (x.1.2, x.2)) + q • Φ (y.1.1.2, (y.1.2, y.2)) =
            Φ ((p • x + q • y).1.1.2, ((p • x + q • y).1.2, (p • x + q • y).2)) := by
          simp only [hΦ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          module
        rw [h'] at h
        simp only [hG]
        rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem]
        · simp
        · simpa using h
      · simp only [hG]
        rw [indicator_of_notMem hy, Real.zero_rpow hq.ne', mul_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    · simp only [hG]
      rw [indicator_of_notMem hx, Real.zero_rpow hp.ne', zero_mul]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  -- integrability of sections
  have hR : ∀ b, ∃ R, ∀ x, Φ x ∈ Po a b → |x.2.1| ≤ R ∧ |x.2.2| ≤ R := by
    intro b
    obtain ⟨R, hR⟩ := (hbd b).exists_norm_le
    refine ⟨R, fun x hx => ⟨?_, ?_⟩⟩
    · rw [← hin1 x]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [β.norm_eq_one, one_mul]; exact hR _ hx
    · rw [← hin2 x]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [β.norm_eq_one, one_mul]; exact hR _ hx
  have hi1 : ∀ e, Integrable fun s => G (e, s) := by
    intro e
    obtain ⟨R, hR⟩ := hR e.1.1
    have hm : MeasurableSet {s : ℝ | Φ (e.1.2, (e.2, s)) ∈ Po a e.1.1} :=
      (Po_closed a _).measurableSet.preimage (by fun_prop)
    have : (fun s => G (e, s)) = {s : ℝ | Φ (e.1.2, (e.2, s)) ∈ Po a e.1.1}.indicator (fun _ => (1:ℝ)) := by
      funext s; simp [hG, indicator]
    rw [this]
    refine (integrable_indicator_iff hm).2 ?_
    refine integrableOn_const (ne_of_lt ?_)
    refine lt_of_le_of_lt (measure_mono (t := Icc (-R) R) ?_) (by simp)
    intro s hs
    exact abs_le.1 (hR _ hs).2
  have hi2' : ∀ e : (Fin k → ℝ) × ℝ, Integrable fun y : ℝ × ℝ => G ((e, y.1), y.2) := by
    intro e
    obtain ⟨R, hR⟩ := hR e.1
    have hm : MeasurableSet {y : ℝ × ℝ | Φ (e.2, y) ∈ Po a e.1} :=
      (Po_closed a _).measurableSet.preimage (by fun_prop)
    have : (fun y : ℝ × ℝ => G ((e, y.1), y.2)) = {y : ℝ × ℝ | Φ (e.2, y) ∈ Po a e.1}.indicator (fun _ => (1:ℝ)) := by
      funext s; simp [hG, indicator]
    rw [this]
    refine (integrable_indicator_iff hm).2 ?_
    refine integrableOn_const (ne_of_lt ?_)
    refine lt_of_le_of_lt (measure_mono (t := Icc (-R) R ×ˢ Icc (-R) R) ?_) ?_
    · intro s hs
      exact ⟨abs_le.1 (hR _ hs).1, abs_le.1 (hR _ hs).2⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (by simp)
  have hi2 : ∀ e, Integrable fun s => ∫ t, G ((e, s), t) := fun e => (hi2' e).integral_prod_left
  have hi3' : ∀ b, Integrable fun x : ℝ × (ℝ × ℝ) => G (((b, x.1), x.2.1), x.2.2) := by
    intro b
    have h1 : Integrable ((Po a b).indicator (fun _ => (1:ℝ))) :=
      (integrable_indicator_iff (Po_meas a b)).2 (integrableOn_const (hbd b).measure_lt_top.ne)
    exact hmp.integrable_comp_of_integrable h1
  have hin : ∀ b s, ∫ y : ℝ × ℝ, G (((b, s), y.1), y.2) = ∫ y, ∫ t, G (((b, s), y), t) := by
    intro b s
    rw [Measure.volume_eq_prod, integral_prod _ (hi2' (b, s))]
  have hi3 : ∀ b, Integrable fun s => ∫ y, ∫ t, G (((b, s), y), t) := by
    intro b
    simp_rw [← hin]
    exact (hi3' b).integral_prod_left
  have hsl : ∀ b x, ∫ s in Iic x, ∫ y, ∫ t, G (((b, s), y), t) = volume.real (Po a b ∩ {y | ⟪ν, y⟫ ≤ x}) := by
    intro b x
    simp_rw [← hin]
    have hm : MeasurableSet (Po a b ∩ {y | ⟪ν, y⟫ ≤ x}) :=
      (Po_meas a b).inter (isClosed_le (by fun_prop) continuous_const).measurableSet
    have h2 := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
      (s := Iic x) (t := univ) (fun x : ℝ × (ℝ × ℝ) => G (((b, x.1), x.2.1), x.2.2)) (hi3' b).integrableOn
    simp only [Measure.restrict_univ] at h2
    rw [← h2, ← Measure.volume_eq_prod, ← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    rw [← hmp.measureReal_preimage hm.nullMeasurableSet, ← integral_indicator_one (hm.preimage hΦc.measurable)]
    congr 1
    funext z
    have hz := hin0 z
    by_cases h1 : Φ z ∈ Po a b
    · by_cases h3 : z.1 ≤ x
      · have : z ∈ Φ ⁻¹' (Po a b ∩ {y | ⟪ν, y⟫ ≤ x}) := ⟨h1, by simpa [hz] using h3⟩
        rw [indicator_of_mem this, indicator_of_mem (show z ∈ Iic x ×ˢ univ from ⟨h3, trivial⟩)]
        simp [hG, h1]
      · have : z ∉ Φ ⁻¹' (Po a b ∩ {y | ⟪ν, y⟫ ≤ x}) := fun h => h3 (by simpa [hz] using h.2)
        rw [indicator_of_notMem this, indicator_of_notMem (fun h => h3 h.1)]
    · have : z ∉ Φ ⁻¹' (Po a b ∩ {y | ⟪ν, y⟫ ≤ x}) := fun h => h1 h.1
      rw [indicator_of_notMem this]
      by_cases h3 : z ∈ Iic x ×ˢ (univ : Set (ℝ × ℝ))
      · rw [indicator_of_mem h3]
        simp [hG, h1]
      · rw [indicator_of_notMem h3]
  refine ⟨fun e => ∫ y, ∫ t, G ((e, y), t), (hLC.integral hi1).integral hi2, hi3, ?_, hsl⟩
  intro b
  simp_rw [← hin]
  have h2 := integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ))) 
      (fun x : ℝ × (ℝ × ℝ) => G (((b, x.1), x.2.1), x.2.2)) (hi3' b)
  simp only at h2
  rw [← h2, ← Measure.volume_eq_prod]
  unfold Vo
  rw [← hmp.measureReal_preimage (Po_meas a b).nullMeasurableSet, ← integral_indicator_one ((Po_meas a b).preimage hΦc.measurable)]
  congr 1

lemma affine_level_null {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (g : E →ᵃ[ℝ] ℝ) (c : ℝ) (h : ∃ y, g y ≠ c) :
    volume {y | g y = c} = 0 := by
  have h1 : {y | g y = c} = (((affineSpan ℝ {c}).comap g : AffineSubspace ℝ E) : Set E) := by
    ext y
    simp
  rw [h1]
  apply Measure.addHaar_affineSubspace
  intro htop
  obtain ⟨y, hy⟩ := h
  have : y ∈ ((affineSpan ℝ {c}).comap g : AffineSubspace ℝ E) := by rw [htop]; trivial
  exact hy (by simpa [AffineSubspace.mem_affineSpan_singleton] using this)

lemma plane_null {a : Sp} (ha : a ≠ 0) (c : ℝ) : volume {x : Sp | ⟪a, x⟫ = c} = 0 := by
  have h := affine_level_null (E := Sp) (innerₛₗ ℝ a).toAffineMap c (by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon a
    simp at h0 h1
    rw [← h0] at h1
    exact ha (by simpa using h1))
  simpa using h

lemma plane_basis (e : Pl →ᵃⁱ[ℝ] Sp) {ν : Sp} (hν : ‖ν‖ = 1)
    (hp : ∀ y, ⟪ν, e.linearIsometry y⟫ = 0) :
    ∃ β : OrthonormalBasis (Fin 3) ℝ Sp, β 0 = ν ∧ 
      ∀ y : Pl, e y = e 0 + (y 0 • β 1 + y 1 • β 2) := by
  set L := e.linearIsometry with hL
  set u := L (EuclideanSpace.single 0 1)
  set v := L (EuclideanSpace.single 1 1)
  have huv : ⟪u, v⟫ = 0 := by
    simp only [u, v]
    rw [L.inner_map_map, EuclideanSpace.inner_single_left]; simp
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  have ho : Orthonormal ℝ ![ν, u, v] := by
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simp [hν, hu, hv]
    · intro i j hij
      have h1 : ⟪ν, u⟫ = 0 := hp _
      have h2 : ⟪ν, v⟫ = 0 := hp _
      have h1' : ⟪u, ν⟫ = 0 := by rw [real_inner_comm]; exact h1
      have h2' : ⟪v, ν⟫ = 0 := by rw [real_inner_comm]; exact h2
      have h3' : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  have ho' : Orthonormal ℝ ((univ : Set (Fin 3)).domRestrict ![ν, u, v]) :=
    ho.comp _ Subtype.val_injective
  obtain ⟨β, hβ⟩ := ho'.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨β, hβ 0 trivial, fun y => ?_⟩
  have h1 : β 1 = u := hβ 1 trivial
  have h2 : β 2 = v := hβ 2 trivial
  rw [h1, h2]
  have h3 : e y = e 0 + L y := by
    have := e.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at this
    rw [this, add_comm]
  rw [h3]
  congr 1
  simp only [u, v]
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

lemma plane_mp (e : Pl →ᵃⁱ[ℝ] Sp) {ν : Sp} (hν : ‖ν‖ = 1)
    (hp : ∀ y, ⟪ν, e.linearIsometry y⟫ = 0) :
    MeasurePreserving (fun x : ℝ × Pl => e x.2 + x.1 • ν) := by
  obtain ⟨β, hβ0, hβ⟩ := plane_basis e hν hp
  have h1 := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  have h3 := (measurePreserving_add_left (volume : Measure Sp) (e 0)).comp ((coord_mp β).comp h2)
  have h4 : (fun x : ℝ × Pl => e x.2 + x.1 • ν) = ((fun x => e 0 + x) ∘
      (fun x : ℝ × (ℝ × ℝ) => x.1 • β 0 + x.2.1 • β 1 + x.2.2 • β 2) ∘
      Prod.map id (⇑MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp)) := by
    funext x
    rw [hβ, ← hβ0]
    change _ = e 0 + (x.1 • β 0 + x.2 0 • β 1 + x.2 1 • β 2)
    abel
  rw [h4]
  exact h3

lemma shift_apply {k : ℕ} (b : Fin k → ℝ) (i j : Fin k) (t : ℝ) :
    (b + t • (Pi.single i (1:ℝ) : Fin k → ℝ)) j = b j + if j = i then t else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma facet_deriv {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b))
    (ha0 : ∀ i, a i ≠ 0) (hpar : ∀ i j, i ≠ j → ∀ c : ℝ, 0 < c → a j ≠ c • a i)
    (b : Fin k → ℝ) (hV : 0 < Vo a b) (i : Fin k) (e : Pl →ᵃⁱ[ℝ] Sp)
    (he : ∀ y, ⟪a i, e y⟫ = b i) :
    HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) (volume.real (e ⁻¹' (Po a b)) / ‖a i‖) 0 := by
  set N := ‖a i‖ with hN
  have hNp : 0 < N := norm_pos_iff.2 (ha0 i)
  set ν := N⁻¹ • a i with hνdef
  have hν : ‖ν‖ = 1 := by
    rw [hνdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNp.le), ← hN]
    field_simp
  have hel : ∀ y, e.linearIsometry y = e y - e 0 := by
    intro y
    have := e.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at this
    rw [this]; simp
  have hp : ∀ y, ⟪ν, e.linearIsometry y⟫ = 0 := by
    intro y
    rw [hel, hνdef, inner_smul_left, inner_sub_right, he, he]; simp
  have haν : ⟪a i, ν⟫ = N := by
    rw [hνdef, inner_smul_right, real_inner_self_eq_norm_sq, ← hN]; field_simp
  set Ψ : ℝ × Pl → Sp := fun x => e x.2 + x.1 • ν with hΨ
  have hmp : MeasurePreserving Ψ := plane_mp e hν hp
  have hec : Continuous e := e.continuous
  have hΨc : Continuous Ψ := by fun_prop
  have hain : ∀ x, ⟪a i, Ψ x⟫ = b i + x.1 * N := by
    intro x
    simp only [hΨ, inner_add_right, inner_smul_right, he, haν]
  set D := Po a (b + (1:ℝ) • Pi.single i 1) with hD
  set H : ℝ × Pl → ℝ := fun x => D.indicator (fun _ => (1:ℝ)) (Ψ x) with hH
  have hHi : Integrable H := by
    have h1 : Integrable (D.indicator (fun _ => (1:ℝ))) :=
      (integrable_indicator_iff (Po_meas a _)).2 (integrableOn_const (hbd _).measure_lt_top.ne)
    exact hmp.integrable_comp_of_integrable h1
  set S : ℝ → ℝ := fun s => ∫ y, H (s, y) with hS
  have hSi : Integrable S := hHi.integral_prod_left
  have hval : ∀ t ≤ (1:ℝ), Vo a (b + t • Pi.single i 1) = ∫ s in Iic (t / N), S s := by
    intro t ht
    have h2 := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Pl))
      (s := Iic (t/N)) (t := univ) H hHi.integrableOn
    simp only [Measure.restrict_univ] at h2
    simp only [hS]
    rw [← h2, ← Measure.volume_eq_prod, ← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    unfold Vo
    rw [← hmp.measureReal_preimage (Po_meas a _).nullMeasurableSet,
      ← integral_indicator_one ((Po_meas a _).preimage hΨc.measurable)]
    congr 1
    funext z
    have hz := hain z
    have hiff : Ψ z ∈ Po a (b + t • Pi.single i 1) ↔ Ψ z ∈ D ∧ z.1 ≤ t / N := by
      constructor
      · intro h
        refine ⟨fun j => (h j).trans ?_, ?_⟩
        · rw [shift_apply, shift_apply]
          split_ifs <;> linarith
        · have := h i
          rw [shift_apply, if_pos rfl, hz] at this
          rw [le_div_iff₀ hNp]; linarith
      · rintro ⟨h1, h2⟩ j
        rw [shift_apply]
        split_ifs with hj
        · subst hj
          rw [hz]
          rw [le_div_iff₀ hNp] at h2; linarith
        · have := h1 j
          rw [shift_apply, if_neg hj] at this
          exact this
    by_cases h1 : Ψ z ∈ Po a (b + t • Pi.single i 1)
    · have h3 := hiff.1 h1
      rw [indicator_of_mem (show z ∈ Ψ ⁻¹' (Po a (b + t • Pi.single i 1)) from h1), indicator_of_mem (show z ∈ Iic (t/N) ×ˢ univ from ⟨h3.2, trivial⟩)]
      simp [hH, h3.1]
    · rw [indicator_of_notMem (show z ∉ Ψ ⁻¹' (Po a (b + t • Pi.single i 1)) from h1)]
      by_cases h3 : z ∈ Iic (t/N) ×ˢ (univ : Set Pl)
      · rw [indicator_of_mem h3]
        have : Ψ z ∉ D := fun h => h1 (hiff.2 ⟨h, h3.1⟩)
        simp [hH, this]
      · rw [indicator_of_notMem h3]
  have hS0 : S 0 = volume.real (e ⁻¹' (Po a b)) := by
    simp only [hS]
    rw [← integral_indicator_one ((Po_meas a _).preimage hec.measurable)]
    congr 1
    funext y
    have hiff : Ψ (0, y) ∈ D ↔ y ∈ e ⁻¹' (Po a b) := by
      simp only [hΨ, zero_smul, add_zero, mem_preimage]
      constructor
      · intro h j
        by_cases hj : j = i
        · subst hj; exact (he y).le
        · have := h j
          rwa [shift_apply, if_neg hj, add_zero] at this
      · intro h j
        rw [shift_apply]
        have := h j
        split_ifs <;> linarith
    by_cases h : y ∈ e ⁻¹' (Po a b)
    · rw [indicator_of_mem h]; simp [hH, hiff.2 h]
    · rw [indicator_of_notMem h]
      have : Ψ (0, y) ∉ D := fun h' => h (hiff.1 h')
      simp [hH, this]
  have hae : ∀ j, j ≠ i → ∀ᵐ y : Pl, ⟪a j, e y⟫ ≠ b j := by
    intro j hj
    by_cases hc : ∃ y, ⟪a j, e y⟫ ≠ b j
    · have h := affine_level_null (E := Pl) ((innerₛₗ ℝ (a j)).toAffineMap.comp e.toAffineMap) (b j) (by simpa using hc)
      rw [ae_iff]
      simpa using h
    · exfalso
      push Not at hc
      obtain ⟨β, hβ0, hβ⟩ := plane_basis e hν hp
      have h1 : ⟪a j, β 1⟫ = 0 := by
        have h2 := hc 0
        have h3 := hc (EuclideanSpace.single 0 1)
        rw [hβ] at h3
        simp [inner_add_right, h2] at h3
        exact h3
      have h2 : ⟪a j, β 2⟫ = 0 := by
        have h2 := hc 0
        have h3 := hc (EuclideanSpace.single 1 1)
        rw [hβ] at h3
        simp [inner_add_right, h2] at h3
        exact h3
      have h3 : a j = (⟪ν, a j⟫ * N⁻¹) • a i := by
        have h4 := β.sum_repr' (a j)
        rw [Fin.sum_univ_three, real_inner_comm (a j) (β 1), real_inner_comm (a j) (β 2), h1, h2, hβ0] at h4
        simp only [zero_smul, add_zero] at h4
        rw [mul_smul, ← hνdef]
        exact h4.symm
      set c := ⟪ν, a j⟫ * N⁻¹
      have hc0 : c < 0 := by
        rcases lt_trichotomy c 0 with h | h | h
        · exact h
        · rw [h, zero_smul] at h3; exact absurd h3 (ha0 j)
        · exact absurd h3 (hpar i j (Ne.symm hj) c h)
      have hbj : b j = c * b i := by
        rw [← hc 0, h3, inner_smul_left, he]; simp
      have hsub : Po a b ⊆ {x | ⟪a i, x⟫ = b i} := by
        intro x hx
        have h5 := hx j
        have h6 := hx i
        rw [h3, inner_smul_left, hbj] at h5
        simp only [conj_trivial] at h5
        have h7 := (mul_le_mul_left_of_neg hc0).1 h5
        exact le_antisymm h6 h7
      have h0 : Vo a b = 0 := by
        unfold Vo
        rw [measureReal_def, measure_mono_null hsub (plane_null (ha0 i) _)]; simp
      linarith
  have hSc : ContinuousAt S 0 := by
    obtain ⟨R, hR⟩ := (hbd (b + (1:ℝ) • Pi.single i 1)).exists_norm_le
    refine continuousAt_of_dominated (bound := (Metric.closedBall (0:Pl) (R + 1 + ‖e 0‖)).indicator (fun _ => (1:ℝ))) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun s => ?_
      have hm : Measurable fun y : Pl => Ψ (s, y) := by fun_prop
      exact ((measurable_const.indicator (Po_meas a _)).comp hm).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with s hs
      refine ae_of_all _ fun y => ?_
      by_cases h : Ψ (s, y) ∈ D
      · have hy : y ∈ Metric.closedBall (0:Pl) (R + 1 + ‖e 0‖) := by
          rw [mem_closedBall_zero_iff]
          have h1 := hR _ h
          have h2 : ‖y‖ = ‖Ψ (s, y) - s • ν - e 0‖ := by
            rw [← e.linearIsometry.norm_map y, hel]; simp [hΨ]
          have h3 : ‖s • ν‖ ≤ 1 := by
            rw [norm_smul, hν, mul_one]
            simpa using (Metric.mem_ball.1 hs).le
          calc ‖y‖ = _ := h2
            _ ≤ ‖Ψ (s, y) - s • ν‖ + ‖e 0‖ := norm_sub_le _ _
            _ ≤ ‖Ψ (s, y)‖ + ‖s • ν‖ + ‖e 0‖ := by gcongr; exact norm_sub_le _ _
            _ ≤ _ := by gcongr
        rw [indicator_of_mem hy]; simp [hH, h]
      · simp only [hH]
        rw [indicator_of_notMem h, norm_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (Metric.isBounded_closedBall.measure_lt_top.ne))
    · have h1 : ∀ᵐ y : Pl, ∀ j, j ≠ i → ⟪a j, e y⟫ ≠ b j := by
        rw [ae_all_iff]
        intro j
        by_cases hj : j = i
        · exact ae_of_all _ fun y h => absurd hj h
        · filter_upwards [hae j hj] with y hy _ using hy
      filter_upwards [h1] with y hy
      have hcj : ∀ j, ContinuousAt (fun s : ℝ => ⟪a j, Ψ (s, y)⟫) 0 := by
        intro j
        have : Continuous (fun s : ℝ => ⟪a j, Ψ (s, y)⟫) := by fun_prop
        exact this.continuousAt
      have h0 : ∀ j, ⟪a j, Ψ (0, y)⟫ = ⟪a j, e y⟫ := by intro j; simp [hΨ]
      by_cases h : ∀ j, j ≠ i → ⟪a j, e y⟫ < b j
      · have h2 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, ⟪a j, Ψ (s, y)⟫ < (b + (1:ℝ) • (Pi.single i 1 : Fin k → ℝ)) j := by
          rw [eventually_all]
          intro j
          refine (hcj j).eventually_lt continuousAt_const ?_
          rw [h0, shift_apply]
          split_ifs with hj
          · subst hj; rw [he]; linarith
          · rw [add_zero]; exact h j hj
        have h3 : (fun s => H (s, y)) =ᶠ[𝓝 0] fun _ => 1 := by
          filter_upwards [h2] with s hs
          have : Ψ (s, y) ∈ D := fun j => (hs j).le
          simp [hH, this]
        exact continuousAt_const.congr h3.symm
      · push Not at h
        obtain ⟨j, hj, hjb⟩ := h
        have hjb' : b j < ⟪a j, e y⟫ := lt_of_le_of_ne hjb (Ne.symm (hy j hj))
        have h2 : ∀ᶠ s in 𝓝 (0:ℝ), b j < ⟪a j, Ψ (s, y)⟫ := by
          refine continuousAt_const.eventually_lt (hcj j) ?_
          rw [h0]; exact hjb'
        have h3 : (fun s => H (s, y)) =ᶠ[𝓝 0] fun _ => 0 := by
          filter_upwards [h2] with s hs
          have : Ψ (s, y) ∉ D := by
            intro h
            have := h j
            rw [shift_apply, if_neg hj, add_zero] at this
            linarith
          simp [hH, this]
        exact continuousAt_const.congr h3.symm
  have hd : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, S s) (S 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right hSi.intervalIntegrable
      hSi.aestronglyMeasurable.stronglyMeasurableAtFilter hSc
  have hd2 : HasDerivAt (fun t : ℝ => ∫ s in (0:ℝ)..(t / N), S s) (S 0 * (1 / N)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t / N) (1 / N) 0 := (hasDerivAt_id 0).div_const N
    have hd' : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, S s) (S 0) ((fun t : ℝ => t / N) 0) := by
      simpa using hd
    exact HasDerivAt.comp (0:ℝ) hd' h1
  have hd3 := hd2.const_add (∫ s in Iic (0:ℝ), S s)
  rw [← hS0, div_eq_mul_one_div]
  refine hd3.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [hval t (le_of_lt ht)]
  have := intervalIntegral.integral_Iic_sub_Iic (hSi.integrableOn (s := Iic 0)) (hSi.integrableOn (s := Iic (t/N)))
  linarith

lemma Po_bound {k : ℕ} (a : Fin k → Sp) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (hbal : ∑ i, w i • a i = 0) (hsp : Submodule.span ℝ (range a) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) → ∀ x ∈ Po a b, ‖x‖ ≤ C * ∑ i, w i * b i := by
  set T : Sp →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun i => innerₛₗ ℝ (a i) with hT
  have hTa : ∀ x i, T x i = ⟪a i, x⟫ := fun x i => rfl
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∀ i, ⟪a i, x⟫ = 0 := fun i => by rw [← hTa, hx]; rfl
    have h2 : ∀ y ∈ Submodule.span ℝ (range a), ⟪y, x⟫ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h1 i
      | zero => simp
      | add y z _ _ h3 h4 => rw [inner_add_left, h3, h4, add_zero]
      | smul c y _ h3 => rw [inner_smul_left, h3, mul_zero]
    have h3 := h2 x (by rw [hsp]; trivial)
    simpa using h3
  obtain ⟨K, hK, hanti⟩ := T.exists_antilipschitzWith hker
  refine ⟨K * ∑ i, (w i)⁻¹, mul_nonneg K.2 (Finset.sum_nonneg fun i _ => (inv_pos.2 (hw i)).le), ?_⟩
  intro b hb x hx
  set B := ∑ i, w i * b i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hb i)
  have h1 : ∑ i, w i * (b i - ⟪a i, x⟫) = B := by
    have h2 : ∑ i, w i * ⟪a i, x⟫ = 0 := by
      have : ⟪∑ i, w i • a i, x⟫ = 0 := by rw [hbal, inner_zero_left]
      rw [sum_inner] at this
      simpa [inner_smul_left] using this
    simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_zero, hB]
  have h2 : ∀ i, |⟪a i, x⟫| ≤ B * (w i)⁻¹ := by
    intro i
    have h3 : w i * (b i - ⟪a i, x⟫) ≤ B := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun i => w i * (b i - ⟪a i, x⟫))
        (fun j _ => mul_nonneg (hw j).le (sub_nonneg.2 (hx j))) (Finset.mem_univ i)
    have h4 : w i * b i ≤ B := 
      Finset.single_le_sum (f := fun i => w i * b i)
        (fun j _ => mul_nonneg (hw j).le (hb j)) (Finset.mem_univ i)
    have h5 := hx i
    have h6 := hb i
    have h7 := hw i
    have h8 : 0 ≤ w i * b i := by positivity
    have h9 : |⟪a i, x⟫| * w i = |⟪a i, x⟫ * w i| := by rw [abs_mul, abs_of_pos h7]
    rw [← div_eq_mul_inv, le_div_iff₀ h7, h9, abs_le]
    constructor
    · nlinarith
    · nlinarith
  have h3 : ‖T x‖ ≤ B * ∑ i, (w i)⁻¹ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (Finset.sum_nonneg fun i _ => (inv_pos.2 (hw i)).le))]
    intro i
    rw [hTa, Real.norm_eq_abs]
    refine (h2 i).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    exact Finset.single_le_sum (f := fun i => (w i)⁻¹) (fun j _ => (inv_pos.2 (hw j)).le) (Finset.mem_univ i)
  have h4 := hanti.le_mul_dist x 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h4
  calc ‖x‖ ≤ K * ‖T x‖ := h4
    _ ≤ K * (B * ∑ i, (w i)⁻¹) := mul_le_mul_of_nonneg_left h3 K.2
    _ = _ := by ring

lemma Po_mono {k : ℕ} (a : Fin k → Sp) {b c : Fin k → ℝ} (h : ∀ i, b i ≤ c i) : Po a b ⊆ Po a c :=
  fun _ hx i => (hx i).trans (h i)

lemma Po_bdd {k : ℕ} (a : Fin k → Sp) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (hbal : ∑ i, w i • a i = 0) (hsp : Submodule.span ℝ (range a) = ⊤) (b : Fin k → ℝ) :
    Bornology.IsBounded (Po a b) := by
  obtain ⟨C, _, hC⟩ := Po_bound a w hw hbal hsp
  refine Bornology.IsBounded.subset ?_ (Po_mono a (c := fun i => max (b i) 0) fun i => le_max_left _ _)
  exact isBounded_iff_forall_norm_le.2 ⟨_, hC _ fun i => le_max_right _ _⟩

lemma Vo_mono {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b)) {b c : Fin k → ℝ}
    (h : ∀ i, b i ≤ c i) : Vo a b ≤ Vo a c :=
  measureReal_mono (Po_mono a h) (hbd c).measure_lt_top.ne

lemma Vo_pos_of_strict {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b)) {b : Fin k → ℝ}
    {x : Sp} (hx : ∀ i, ⟪a i, x⟫ < b i) : 0 < Vo a b := by
  have ho : IsOpen {x : Sp | ∀ i, ⟪a i, x⟫ < b i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have h1 : 0 < volume (Po a b) :=
    (ho.measure_pos volume ⟨x, hx⟩).trans_le (measure_mono fun y hy i => (hy i).le)
  exact ENNReal.toReal_pos h1.ne' (hbd b).measure_lt_top.ne

lemma strict_of_Vo_pos {k : ℕ} (a : Fin k → Sp) (ha0 : ∀ i, a i ≠ 0) {b : Fin k → ℝ}
    (h : 0 < Vo a b) : ∃ x, ∀ i, ⟪a i, x⟫ < b i := by
  by_contra hcon
  push Not at hcon
  have h1 : Po a b ⊆ ⋃ i, {x | ⟪a i, x⟫ = b i} := by
    intro x hx
    obtain ⟨i, hi⟩ := hcon x
    exact mem_iUnion.2 ⟨i, le_antisymm (hx i) hi⟩
  have h2 : volume (Po a b) = 0 :=
    measure_mono_null h1 (measure_iUnion_null fun i => plane_null (ha0 i) _)
  unfold Vo at h
  rw [measureReal_def, h2] at h
  simp at h

lemma Vo_cont {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b)) (ha0 : ∀ i, a i ≠ 0) :
    Continuous (Vo a) := by
  have h1 : Vo a = fun b => ∫ x, (Po a b).indicator (fun _ => (1:ℝ)) x := by
    funext b
    exact (integral_indicator_one (Po_meas a b)).symm
  rw [h1, continuous_iff_continuousAt]
  intro b
  refine continuousAt_of_dominated (bound := (Po a (fun i => b i + 1)).indicator (fun _ => (1:ℝ))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun c => (measurable_const.indicator (Po_meas a _)).aestronglyMeasurable
  · have h2 : ∀ᶠ c in 𝓝 b, ∀ i, c i < b i + 1 := by
      rw [eventually_all]
      intro i
      exact (continuous_apply i).continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h2] with c hc
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Po a c
    · rw [indicator_of_mem hx, indicator_of_mem (Po_mono a (fun i => (hc i).le) hx)]; simp
    · rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · exact (integrable_indicator_iff (Po_meas a _)).2 (integrableOn_const (hbd _).measure_lt_top.ne)
  · have h2 : ∀ᵐ x : Sp, ∀ i, ⟪a i, x⟫ ≠ b i := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]
      simpa using plane_null (ha0 i) (b i)
    filter_upwards [h2] with x hx
    by_cases h : ∀ i, ⟪a i, x⟫ < b i
    · have h3 : ∀ᶠ c in 𝓝 b, ∀ i, ⟪a i, x⟫ < c i := by
        rw [eventually_all]
        intro i
        exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt (h i)
      have h4 : (fun c => (Po a c).indicator (fun _ => (1:ℝ)) x) =ᶠ[𝓝 b] fun _ => 1 := by
        filter_upwards [h3] with c hc
        exact indicator_of_mem (show x ∈ Po a c from fun i => (hc i).le) _
      exact continuousAt_const.congr h4.symm
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have hj' : b j < ⟪a j, x⟫ := lt_of_le_of_ne hj (Ne.symm (hx j))
      have h3 : ∀ᶠ c : Fin k → ℝ in 𝓝 b, c j < ⟪a j, x⟫ :=
        (continuous_apply j).continuousAt.eventually_lt continuousAt_const hj'
      have h4 : (fun c => (Po a c).indicator (fun _ => (1:ℝ)) x) =ᶠ[𝓝 b] fun _ => 0 := by
        filter_upwards [h3] with c hc
        exact indicator_of_notMem (show x ∉ Po a c from fun h => absurd (h j) (not_le.2 hc)) _
      exact continuousAt_const.congr h4.symm

lemma exists_max {k : ℕ} (a : Fin k → Sp) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (hbal : ∑ i, w i • a i = 0) (hsp : Submodule.span ℝ (range a) = ⊤) (ha0 : ∀ i, a i ≠ 0) :
    ∃ b, 0 < Vo a b ∧ ∀ c, Vo a c * Real.exp (-∑ i, w i * c i) ≤ Vo a b * Real.exp (-∑ i, w i * b i) := by
  have hbd := Po_bdd a w hw hbal hsp
  obtain ⟨C, hC0, hC⟩ := Po_bound a w hw hbal hsp
  set Θ : (Fin k → ℝ) → ℝ := fun b => Vo a b * Real.exp (-∑ i, w i * b i) with hΘ
  have hΘc : Continuous Θ := (Vo_cont a hbd ha0).mul (by fun_prop)
  set b1 : Fin k → ℝ := fun _ => 1
  have hb1 : 0 < Vo a b1 := Vo_pos_of_strict a hbd (x := 0) (fun i => by simp [b1])
  have hθ1 : 0 < Θ b1 := mul_pos hb1 (Real.exp_pos _)
  set v1 := volume.real (Metric.ball (0:Sp) 1) with hv1
  have hvb : ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) → Vo a b ≤ (C * ∑ i, w i * b i) ^ 3 * v1 := by
    intro b hb
    have hB0 : 0 ≤ ∑ i, w i * b i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hb i)
    have h1 : Vo a b ≤ volume.real (Metric.closedBall (0:Sp) (C * ∑ i, w i * b i)) := by
      refine measureReal_mono ?_ Metric.isBounded_closedBall.measure_lt_top.ne
      intro x hx
      rw [mem_closedBall_zero_iff]
      exact hC b hb x hx
    refine h1.trans (le_of_eq ?_)
    rw [measureReal_def, Measure.addHaar_closedBall _ _ (mul_nonneg hC0 hB0), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hv1, measureReal_def]
    simp
  have hlim : Tendsto (fun B : ℝ => (C ^ 3 * v1) * (B ^ 3 * Real.exp (-B))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul (C ^ 3 * v1)
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (hlim.eventually_lt_const hθ1)
  set R := max R0 (∑ i, w i * b1 i) with hR
  set Q : Set (Fin k → ℝ) := {b | (∀ i, 0 ≤ b i) ∧ ∑ i, w i * b i ≤ R} with hQ
  have hQc : IsCompact Q := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := fun i => R / w i)) ?_ ?_
    · have h1 : IsClosed {b : Fin k → ℝ | ∀ i, 0 ≤ b i} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      exact h1.inter (isClosed_le (f := fun b : Fin k → ℝ => ∑ i, w i * b i) (by fun_prop) continuous_const)
    · intro b hb
      refine ⟨hb.1, fun i => ?_⟩
      show b i ≤ R / w i
      rw [le_div_iff₀ (hw i), mul_comm]
      refine le_trans ?_ hb.2
      exact Finset.single_le_sum (f := fun i => w i * b i)
        (fun j _ => mul_nonneg (hw j).le (hb.1 j)) (Finset.mem_univ i)
  have hb1Q : b1 ∈ Q := ⟨fun i => zero_le_one, le_max_right _ _⟩
  obtain ⟨b, hbQ, hbmax⟩ := hQc.exists_isMaxOn ⟨b1, hb1Q⟩ hΘc.continuousOn
  have hb1' : Θ b1 ≤ Θ b := hbmax hb1Q
  refine ⟨b, ?_, ?_⟩
  · exact pos_of_mul_pos_left (hθ1.trans_le hb1') (Real.exp_pos _).le
  · intro c
    change Θ c ≤ Θ b
    by_cases hne : (Po a c).Nonempty
    · obtain ⟨x, hx⟩ := hne
      set c' : Fin k → ℝ := fun i => c i + ⟪a i, -x⟫ with hc'
      have hc'0 : ∀ i, 0 ≤ c' i := by
        intro i
        simp only [hc', inner_neg_right]
        linarith [hx i]
      have hsum : ∑ i, w i * c' i = ∑ i, w i * c i := by
        have h2 : ∑ i, w i * ⟪a i, -x⟫ = 0 := by
          have : ⟪∑ i, w i • a i, -x⟫ = 0 := by rw [hbal, inner_zero_left]
          rw [sum_inner] at this
          simpa [inner_smul_left] using this
        simp only [hc', mul_add, Finset.sum_add_distrib, h2, add_zero]
      have hΘ' : Θ c = Θ c' := by
        simp only [hΘ]
        rw [hsum, hc', Vo_translate]
      rw [hΘ']
      by_cases hB : ∑ i, w i * c' i ≤ R
      · exact hbmax (show c' ∈ Q from ⟨hc'0, hB⟩)
      · push Not at hB
        have h3 := hR0 (∑ i, w i * c' i) ((le_max_left _ _).trans hB.le)
        refine le_trans ?_ (h3.le.trans hb1')
        calc Θ c' ≤ ((C * ∑ i, w i * c' i) ^ 3 * v1) * Real.exp (-∑ i, w i * c' i) :=
              mul_le_mul_of_nonneg_right (hvb c' hc'0) (Real.exp_pos _).le
          _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty] at hne
      have : Θ c = 0 := by simp [hΘ, Vo, hne]
      rw [this]
      exact hθ1.le.trans hb1'

/-- an isometric parametrization of a plane -/
lemma exists_plane {a : Sp} (ha : a ≠ 0) (c : ℝ) :
    ∃ e : Pl →ᵃⁱ[ℝ] Sp, range e = {x | ⟪a, x⟫ = c} := by
  have : Fact (Module.finrank ℝ Sp = 2 + 1) := ⟨by simp⟩
  set β := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 ha
  set L : Pl →ₗᵢ[ℝ] Sp := ((ℝ ∙ a)ᗮ).subtypeₗᵢ.comp β.repr.symm.toLinearIsometry with hL
  set p : Sp := (c / ⟪a, a⟫) • a
  have haa : ⟪a, a⟫ ≠ 0 := inner_self_ne_zero.2 ha
  have hp : ⟪a, p⟫ = c := by simp only [p, inner_smul_right]; field_simp
  refine ⟨(AffineIsometryEquiv.constVAdd ℝ Sp p).toAffineIsometry.comp L.toAffineIsometry, ?_⟩
  have hv : ∀ y, ((AffineIsometryEquiv.constVAdd ℝ Sp p).toAffineIsometry.comp L.toAffineIsometry) y = p + L y := by
    intro y; rfl
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [hv]
    have h1 : ⟪a, L y⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (β.repr.symm y).2
    simp [inner_add_right, hp, h1]
  · intro hx
    have h1 : x - p ∈ (ℝ ∙ a)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hp, hx, sub_self]
    refine ⟨β.repr ⟨x - p, h1⟩, ?_⟩
    rw [hv]
    simp [hL]

lemma sum_shift {k : ℕ} (w b : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    ∑ j, w j * (b + t • (Pi.single i (1:ℝ) : Fin k → ℝ)) j = (∑ j, w j * b j) + t * w i := by
  simp only [shift_apply, mul_add, Finset.sum_add_distrib]
  simp [mul_comm]

lemma exists_crit {k : ℕ} (a : Fin k → Sp) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (hbal : ∑ i, w i • a i = 0) (hsp : Submodule.span ℝ (range a) = ⊤) (ha0 : ∀ i, a i ≠ 0)
    (hpar : ∀ i j, i ≠ j → ∀ c : ℝ, 0 < c → a j ≠ c • a i) :
    ∃ b, 0 < Vo a b ∧ ∀ i, HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) (w i) 0 := by
  have hbd := Po_bdd a w hw hbal hsp
  obtain ⟨b, hb, hmax⟩ := exists_max a w hw hbal hsp ha0
  have hder : ∀ i, HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) (Vo a b * w i) 0 := by
    intro i
    obtain ⟨e, he⟩ := exists_plane (ha0 i) (b i)
    have h1 := facet_deriv a hbd ha0 hpar b hb i e (fun y => by
      have : e y ∈ range e := mem_range_self y
      rw [he] at this; exact this)
    set A := volume.real (e ⁻¹' (Po a b)) / ‖a i‖
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-((∑ j, w j * b j) + t * w i)))
        (Real.exp (-((∑ j, w j * b j) + 0 * w i)) * (-(1 * w i))) 0 :=
      ((((hasDerivAt_id (0:ℝ)).mul_const (w i)).const_add _).neg).exp
    have h3 := h1.mul h2
    have hloc : IsLocalMax ((fun t : ℝ => Vo a (b + t • Pi.single i 1)) *
        (fun t : ℝ => Real.exp (-((∑ j, w j * b j) + t * w i)))) 0 := by
      refine Eventually.of_forall fun t => ?_
      have := hmax (b + t • Pi.single i 1)
      rw [sum_shift] at this
      simpa using this
    have h4 := hloc.hasDerivAt_eq_zero h3
    simp only [zero_smul, add_zero, zero_mul] at h4
    have h5 : (A - Vo a b * w i) * Real.exp (-∑ j, w j * b j) = 0 := by rw [← h4]; ring
    have h6 : A = Vo a b * w i := by
      have := (mul_eq_zero.1 h5).resolve_right (Real.exp_pos _).ne'
      linarith
    rw [← h6]; exact h1
  set V := Vo a b
  set l := (Real.sqrt V)⁻¹ with hl
  have hsq : 0 < Real.sqrt V := Real.sqrt_pos.2 hb
  have hlp : 0 < l := inv_pos.2 hsq
  have hl2 : l ^ 2 * V = 1 := by
    rw [hl, inv_pow, Real.sq_sqrt hb.le]; field_simp
  refine ⟨l • b, by rw [Vo_smul a b hlp]; positivity, fun i => ?_⟩
  have h1 : (fun t : ℝ => Vo a (l • b + t • Pi.single i 1)) =
      fun t : ℝ => l ^ 3 * Vo a (b + (t / l) • Pi.single i 1) := by
    funext t
    rw [← Vo_smul a _ hlp, smul_add, smul_smul]
    congr 3
    field_simp
  rw [h1]
  have h2 : HasDerivAt (fun t : ℝ => t / l) (1 / l) 0 := (hasDerivAt_id 0).div_const l
  have h3 : HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) (V * w i) ((fun t : ℝ => t / l) 0) := by
    simpa using hder i
  have h4 := (HasDerivAt.comp (0:ℝ) h3 h2).const_mul (l ^ 3)
  have h5 : l ^ 3 * (V * w i * (1 / l)) = w i := by
    have h6 : l ^ 3 * (V * w i * (1 / l)) = (l ^ 2 * V) * w i := by field_simp
    rw [h6, hl2, one_mul]
  rw [h5] at h4
  exact h4

lemma Vo_LC {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b)) : LC (Vo a) := by
  obtain ⟨F, hF, hFi, hFV, _⟩ := exists_slice a hbd (ν := EuclideanSpace.single 0 1) (by simp)
  have h := hF.integral hFi
  have h2 : (fun e => ∫ s, F (e, s)) = Vo a := funext hFV
  rwa [h2] at h

lemma nonneg_of_deriv {σ : ℝ → ℝ} {d : ℝ} (h : HasDerivAt σ d 0) (h0 : σ 0 = 0)
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ σ s) : 0 ≤ d := by
  have h1 := h.tendsto_slope_zero_right
  refine ge_of_tendsto h1 ?_
  filter_upwards [hn, self_mem_nhdsWithin] with s hs hs0
  have hs0' : (0:ℝ) < s := hs0
  rw [zero_add, h0, sub_zero, smul_eq_mul]
  positivity

/-- a critical point of the log-volume functional is a global maximum. -/
lemma crit_max {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b)) (hk : 0 < k)
    (w : Fin k → ℝ) (b : Fin k → ℝ) (hb : 0 < Vo a b)
    (hd : ∀ i, HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) (Vo a b * w i) 0)
    (c : Fin k → ℝ) (hc : 0 < Vo a c) :
    Real.log (Vo a c) - ∑ i, w i * c i ≤ Real.log (Vo a b) - ∑ i, w i * b i := by
  have hcv := (Vo_LC a hbd).concaveOn
  set S : Set (Fin k → ℝ) := {x | 0 < Vo a x} with hS
  set φ : (Fin k → ℝ) → ℝ := fun x => Real.log (Vo a x) with hφ
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  set d := c - b with hdd
  have hder : ∀ i, HasDerivAt (fun t : ℝ => φ (b + t • Pi.single i 1)) (w i) 0 := by
    intro i
    have h1 := (hd i).log (by simpa using hb.ne')
    simp only [zero_smul, add_zero] at h1
    rw [mul_div_cancel_left₀ _ hb.ne'] at h1
    exact h1
  have hder2 : ∀ i, HasDerivAt (fun s : ℝ => φ (b + (s * (-(k * d i))) • Pi.single i 1)) (w i * (-(k * d i))) 0 := by
    intro i
    have h2 : HasDerivAt (fun s : ℝ => s * (-(k * d i))) (-(k * d i)) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (-(k * d i))
    have h3 : HasDerivAt (fun t : ℝ => φ (b + t • Pi.single i 1)) (w i) ((fun s : ℝ => s * (-(k * d i))) 0) := by
      simpa using hder i
    exact HasDerivAt.comp (0:ℝ) h3 h2
  set σ : ℝ → ℝ := fun s => (φ b + s * (φ b - φ c)) -
    ∑ i, (1 / (k:ℝ)) * φ (b + (s * (-(k * d i))) • Pi.single i 1) with hσ
  have hσd : HasDerivAt σ ((φ b - φ c) - ∑ i, (1 / (k:ℝ)) * (w i * (-(k * d i)))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => φ b + s * (φ b - φ c)) (φ b - φ c) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (φ b - φ c)).const_add (φ b)
    exact h1.sub (HasDerivAt.fun_sum fun i _ => (hder2 i).const_mul _)
  have hσ0 : σ 0 = 0 := by
    simp only [hσ, zero_mul, zero_smul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ σ s := by
    have h1 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, 0 < Vo a (b + (s * (-(k * d i))) • Pi.single i 1) := by
      rw [eventually_all]
      intro i
      have h2 : ContinuousAt (fun s : ℝ => s * (-(k * d i))) 0 := by fun_prop
      have h3 : ContinuousAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) ((fun s : ℝ => s * (-(k * d i))) 0) := by
        simpa using (hd i).continuousAt
      have h4 := ContinuousAt.comp (f := fun s : ℝ => s * (-(k * d i))) h3 h2
      refine continuousAt_const.eventually_lt h4 ?_
      simpa using hb
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
    have hs0' : (0:ℝ) < s := hs0
    have hsum1 : ∑ i : Fin k, (1 / (k:ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h2 := hcv.le_map_sum (t := Finset.univ) (w := fun _ : Fin k => 1 / (k:ℝ))
      (p := fun i => b + (s * (-(k * d i))) • Pi.single i 1) (fun i _ => by positivity) hsum1 (fun i _ => hs i)
    have hmem := hcv.1.sum_mem (t := Finset.univ) (w := fun _ : Fin k => 1 / (k:ℝ))
      (z := fun i => b + (s * (-(k * d i))) • Pi.single i 1) (fun i _ => by positivity) hsum1 (fun i _ => hs i)
    have h3 : ∑ i, (1 / (k:ℝ)) • (b + (s * (-(k * d i))) • (Pi.single i 1 : Fin k → ℝ)) = b - s • d := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, shift_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hsum1]
      simp
      field_simp
      ring
    rw [h3] at h2 hmem
    have h4 := hcv.2 hmem hc (show 0 ≤ 1 / (1 + s) by positivity) (show 0 ≤ s / (1 + s) by positivity) (by field_simp)
    have h5 : (1 / (1 + s)) • (b - s • d) + (s / (1 + s)) • c = b := by
      funext j
      simp only [hdd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [h5] at h4
    simp only [smul_eq_mul] at h2 h4
    have h6 : φ (b - s • d) + s * φ c ≤ (1 + s) * φ b := by
      have : 1 / (1 + s) * φ (b - s • d) + s / (1 + s) * φ c = (φ (b - s • d) + s * φ c) / (1 + s) := by
        field_simp
      change 1 / (1 + s) * φ (b - s • d) + s / (1 + s) * φ c ≤ φ b at h4
      rw [this, div_le_iff₀ (by positivity)] at h4
      linarith
    change ∑ i, 1 / (k:ℝ) * φ (b + (s * (-(k * d i))) • Pi.single i 1) ≤ φ (b - s • d) at h2
    simp only [hσ]
    linarith
  have hfin := nonneg_of_deriv hσd hσ0 hev
  have h7 : ∑ i, (1 / (k:ℝ)) * (w i * (-(k * d i))) = -(∑ i, w i * c i - ∑ i, w i * b i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hdd, Pi.sub_apply]
    field_simp
    try ring
  rw [h7] at hfin
  change φ c - _ ≤ φ b - _
  linarith

lemma cut_lt {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b))
    {w : ℝ} (hw : 0 < w) (b : Fin k → ℝ) (i : Fin k)
    (hd : HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) w 0) {t : ℝ} (ht : 0 < t) :
    Vo a (b + (-t) • Pi.single i 1) < Vo a b := by
  have h1 := hd.tendsto_slope_zero_left
  have h2 := h1.eventually_const_lt hw
  have h3 : ∀ᶠ s in 𝓝[<] (0:ℝ), s ∈ Ioo (-t) 0 := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨s, hs1, hs2⟩ := (h2.and h3).exists
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hs1
  have h4 : s⁻¹ < 0 := inv_lt_zero.2 hs2.2
  have h5 : Vo a (b + s • Pi.single i 1) - Vo a b < 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h6 : Vo a (b + (-t) • Pi.single i 1) ≤ Vo a (b + s • Pi.single i 1) := by
    apply Vo_mono a hbd
    intro j
    rw [shift_apply, shift_apply]
    split_ifs <;> linarith [hs2.1]
  linarith

/-- comparison of one support number. -/
lemma support_shift {k : ℕ} (a : Fin k → Sp) (hbd : ∀ b, Bornology.IsBounded (Po a b))
    (b c : Fin k → ℝ) (hb : 0 < Vo a b) (hc : 0 < Vo a c)
    (hm : Vo a ((1/2:ℝ) • b + (1/2:ℝ) • c) ≤ Vo a b ^ (1/2:ℝ) * Vo a c ^ (1/2:ℝ))
    (i : Fin k) (ha0 : a i ≠ 0)
    (hcb : ∀ t : ℝ, 0 < t → Vo a (b + (-t) • Pi.single i 1) < Vo a b)
    (hcc : ∀ t : ℝ, 0 < t → Vo a (c + (-t) • Pi.single i 1) < Vo a c) :
    c i = b i + ⟪a i, (Vo a c)⁻¹ • (∫ y in Po a c, y) - (Vo a b)⁻¹ • (∫ y in Po a b, y)⟫ := by
  set N := ‖a i‖ with hN
  have hNp : 0 < N := norm_pos_iff.2 ha0
  set ν := N⁻¹ • a i with hνdef
  have hν : ‖ν‖ = 1 := by
    rw [hνdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNp.le), ← hN]
    field_simp
  have hνa : ∀ y, ⟪ν, y⟫ = ⟪a i, y⟫ / N := by
    intro y; rw [hνdef, inner_smul_left]; simp; ring
  obtain ⟨F, hF, hFi, hFV, hFs⟩ := exists_slice a hbd hν
  have hsec : ∀ e, LC (fun s => F (e, s)) := by
    intro e
    refine ⟨fun x => hF.nn _, ?_⟩
    intro x y p q hp hq hpq
    have := hF.lc (e, x) (e, y) p q hp hq hpq
    simpa [← add_smul, hpq] using this
  obtain ⟨τ, hτ⟩ := prekopa_eq (hsec b) (hsec c) (hFi b) (hFi c) (fun s => hF.nn _)
    (hFi ((1/2:ℝ) • b + (1/2:ℝ) • c))
    (fun x y => by
      have := hF.lc (b, x) (c, y) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
      simpa using this)
    (by rw [hFV]; exact hb) (by rw [hFV]; exact hc) (by rw [hFV, hFV, hFV]; exact hm)
  simp only [hFV, hFs] at hτ
  -- the top of the body
  have htop : ∀ b : Fin k → ℝ, 0 < Vo a b → (∀ t : ℝ, 0 < t → Vo a (b + (-t) • Pi.single i 1) < Vo a b) → ∀ x,
      volume.real (Po a b ∩ {y | ⟪ν, y⟫ ≤ x}) / Vo a b = 1 ↔ b i / N ≤ x := by
    intro b hb hcb x
    rw [div_eq_one_iff_eq hb.ne']
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [lt_div_iff₀ hNp] at hcon
      have h1 := hcb (b i - x * N) (by linarith)
      have h2 : Po a b ∩ {y | ⟪ν, y⟫ ≤ x} ⊆ Po a (b + (-(b i - x * N)) • Pi.single i 1) := by
        rintro y ⟨hy1, hy2⟩ j
        have hy2' : ⟪ν, y⟫ ≤ x := hy2
        rw [hνa, div_le_iff₀ hNp] at hy2'
        rw [shift_apply]
        split_ifs with hj
        · subst hj; linarith
        · rw [add_zero]; exact hy1 j
      have h3 := measureReal_mono h2 (hbd _).measure_lt_top.ne (μ := volume)
      rw [h] at h3
      exact absurd h1 (not_lt.2 h3)
    · intro h
      have : Po a b ∩ {y | ⟪ν, y⟫ ≤ x} = Po a b := by
        apply inter_eq_left.2
        intro y hy
        show ⟪ν, y⟫ ≤ x
        rw [hνa]
        exact (div_le_div_of_nonneg_right (hy i) hNp.le).trans h
      rw [this]; rfl
  have hτ1 : c i / N = b i / N + τ := by
    apply le_antisymm
    · rw [← htop c hc hcc, hτ, htop b hb hcb]
    · have h1 := (htop c hc hcc (c i / N)).2 le_rfl
      have h2 := hτ (c i / N - τ)
      rw [sub_add_cancel, h1] at h2
      have h3 := (htop b hb hcb _).1 h2.symm
      linarith
  -- comparison of means
  have hfin : ∀ b, volume (Po a b) ≠ ⊤ := fun b => (hbd b).measure_lt_top.ne
  have hintg : ∀ b, IntegrableOn (fun y : Sp => y) (Po a b) := by
    intro b
    exact (continuous_id.continuousOn.integrableOn_compact (Metric.isCompact_of_isClosed_isBounded (Po_closed a b) (hbd b)))
  have hmean : Vo a b * ∫ y in Po a c, ⟪ν, y⟫ = Vo a c * ∫ y in Po a b, (⟪ν, y⟫ + τ) := by
    have hf1 : IsFiniteMeasure (volume.restrict (Po a b)) := ⟨by simpa using (hbd b).measure_lt_top⟩
    have hf2 : IsFiniteMeasure (volume.restrict (Po a c)) := ⟨by simpa using (hbd c).measure_lt_top⟩
    have hm1 : Measurable fun y : Sp => ⟪ν, y⟫ := by fun_prop
    have hm2 : Measurable fun y : Sp => ⟪ν, y⟫ + τ := by fun_prop
    set ρc := (volume (Po a b)) • (volume.restrict (Po a c)).map (fun y : Sp => ⟪ν, y⟫) with hρc
    set ρb := (volume (Po a c)) • (volume.restrict (Po a b)).map (fun y : Sp => ⟪ν, y⟫ + τ) with hρb
    have : IsFiniteMeasure ρc := Measure.smul_finite _ (hfin b)
    have heq : ρc = ρb := by
      apply Measure.ext_of_Iic
      intro x
      simp only [hρc, hρb, Measure.smul_apply, smul_eq_mul]
      rw [Measure.map_apply hm1 measurableSet_Iic, Measure.map_apply hm2 measurableSet_Iic,
        Measure.restrict_apply (hm1 measurableSet_Iic), Measure.restrict_apply (hm2 measurableSet_Iic)]
      have h1 := hτ (x - τ)
      rw [sub_add_cancel, div_eq_div_iff hc.ne' hb.ne'] at h1
      have h2 : (fun y : Sp => ⟪ν, y⟫) ⁻¹' Iic x ∩ Po a c = Po a c ∩ {y | ⟪ν, y⟫ ≤ x} := by
        rw [inter_comm]; rfl
      have h3 : (fun y : Sp => ⟪ν, y⟫ + τ) ⁻¹' Iic x ∩ Po a b = Po a b ∩ {y | ⟪ν, y⟫ ≤ x - τ} := by
        rw [inter_comm]; ext y; simp [le_sub_iff_add_le]
      rw [h2, h3]
      have hn1 : volume (Po a c ∩ {y | ⟪ν, y⟫ ≤ x}) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (hfin c)
      have hn2 : volume (Po a b ∩ {y | ⟪ν, y⟫ ≤ x - τ}) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (hfin b)
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (hfin b) hn1) (ENNReal.mul_ne_top (hfin c) hn2),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp only [Vo, measureReal_def] at h1
      linarith
    have h1 : ∫ x, x ∂ρc = ∫ x, x ∂ρb := by rw [heq]
    rw [hρc, hρb, integral_smul_measure, integral_smul_measure,
      integral_map (f := fun x : ℝ => x) hm1.aemeasurable aestronglyMeasurable_id,
      integral_map (f := fun x : ℝ => x) hm2.aemeasurable aestronglyMeasurable_id] at h1
    exact h1
  have hI : ∀ b, ∫ y in Po a b, ⟪ν, y⟫ = ⟪ν, ∫ y in Po a b, y⟫ := fun b => integral_inner (hintg b) ν
  have hint2 : IntegrableOn (fun y : Sp => ⟪ν, y⟫) (Po a b) := (hintg b).const_inner ν
  rw [integral_add hint2 (integrableOn_const (hfin b)), hI, hI] at hmean
  have hconst : ∫ y in Po a b, τ = Vo a b * τ := by simp [Vo]
  rw [hconst] at hmean
  rw [inner_sub_right, inner_smul_right, inner_smul_right]
  have e1 : ∀ y, ⟪a i, y⟫ = N * ⟪ν, y⟫ := by intro y; rw [hνa]; field_simp
  rw [e1, e1]
  have h8 : c i = b i + τ * N := by
    field_simp at hτ1
    linarith
  have h9 : (Vo a c)⁻¹ * ⟪ν, ∫ y in Po a c, y⟫ = (Vo a b)⁻¹ * ⟪ν, ∫ y in Po a b, y⟫ + τ := by
    field_simp
    linarith
  rw [h8]
  linear_combination (-N) * h9

lemma crit_unique {k : ℕ} (a : Fin k → Sp) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (hbal : ∑ i, w i • a i = 0) (hsp : Submodule.span ℝ (range a) = ⊤) (ha0 : ∀ i, a i ≠ 0)
    (b c : Fin k → ℝ) (hb : 0 < Vo a b) (hc : 0 < Vo a c)
    (hdb : ∀ i, HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) (w i) 0)
    (hdc : ∀ i, HasDerivAt (fun t : ℝ => Vo a (c + t • Pi.single i 1)) (w i) 0) :
    ∃ v : Sp, ∀ i, c i = b i + ⟪a i, v⟫ := by
  have hbd := Po_bdd a w hw hbal hsp
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exfalso
      have h0 : range a = ∅ := range_eq_empty a
      rw [h0, Submodule.span_empty] at hsp
      exact bot_ne_top hsp
    · exact h
  set l := Vo a b / Vo a c with hl
  have hlp : 0 < l := div_pos hb hc
  set c' := l • c with hc'
  have hVc' : Vo a c' = l ^ 3 * Vo a c := Vo_smul a c hlp
  have hc'p : 0 < Vo a c' := by rw [hVc']; positivity
  set w' : Fin k → ℝ := fun i => w i / Vo a b with hw'
  have hw'p : ∀ i, 0 < w' i := fun i => div_pos (hw i) hb
  have hdb' : ∀ i, HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1)) (Vo a b * w' i) 0 := by
    intro i
    have : Vo a b * w' i = w i := by simp only [hw']; field_simp
    rw [this]; exact hdb i
  have hdc' : ∀ i, HasDerivAt (fun t : ℝ => Vo a (c' + t • Pi.single i 1)) (Vo a c' * w' i) 0 := by
    intro i
    have h1 : (fun t : ℝ => Vo a (c' + t • Pi.single i 1)) =
        fun t : ℝ => l ^ 3 * Vo a (c + (t / l) • Pi.single i 1) := by
      funext t
      rw [← Vo_smul a _ hlp, smul_add, smul_smul]
      congr 3
      field_simp
    rw [h1]
    have h2 : HasDerivAt (fun t : ℝ => t / l) (1 / l) 0 := (hasDerivAt_id 0).div_const l
    have h3 : HasDerivAt (fun t : ℝ => Vo a (c + t • Pi.single i 1)) (w i) ((fun t : ℝ => t / l) 0) := by
      simpa using hdc i
    have h4 := (HasDerivAt.comp (0:ℝ) h3 h2).const_mul (l ^ 3)
    have h5 : l ^ 3 * (w i * (1 / l)) = Vo a c' * w' i := by
      rw [hVc']
      have h6 : l * Vo a c = Vo a b := by rw [hl]; field_simp
      simp only [hw']
      rw [← h6]
      field_simp
    rw [← h5]; exact h4
  have hmaxb := crit_max a hbd hk w' b hb hdb'
  have hmaxc := crit_max a hbd hk w' c' hc'p hdc'
  set m := (1/2:ℝ) • b + (1/2:ℝ) • c' with hm
  have hVm : 0 < Vo a m := (Vo_LC a hbd).pos hb hc'p (by norm_num) (by norm_num) (by norm_num)
  have h1 := hmaxb m hVm
  have h2 := hmaxc m hVm
  have hsm : ∑ i, w' i * m i = (1/2) * ∑ i, w' i * b i + (1/2) * ∑ i, w' i * c' i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 : Vo a m ≤ Vo a b ^ (1/2:ℝ) * Vo a c' ^ (1/2:ℝ) := by
    rw [← Real.log_le_log_iff hVm (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hb, Real.log_rpow hc'p]
    linarith
  set v := (Vo a c')⁻¹ • (∫ y in Po a c', y) - (Vo a b)⁻¹ • (∫ y in Po a b, y) with hv
  have h4 : ∀ i, c' i = b i + ⟪a i, v⟫ := by
    intro i
    exact support_shift a hbd b c' hb hc'p h3 i (ha0 i)
      (fun t ht => cut_lt a hbd (mul_pos hb (hw'p i)) b i (hdb' i) ht)
      (fun t ht => cut_lt a hbd (mul_pos hc'p (hw'p i)) c' i (hdc' i) ht)
  have h5 : Vo a c' = Vo a b := by
    have : c' = fun i => b i + ⟪a i, v⟫ := funext h4
    rw [this, Vo_translate]
  have h6 : l = 1 := by
    have h7 : l * Vo a c = Vo a b := by rw [hl]; field_simp
    rw [hVc', ← h7] at h5
    have h8 : l ^ 2 = 1 := by
      have h9 : l * Vo a c * (l ^ 2 - 1) = 0 := by linear_combination h5
      have := (mul_eq_zero.1 h9).resolve_left (by positivity)
      linarith
    nlinarith
  refine ⟨v, fun i => ?_⟩
  rw [← h4 i, hc', h6, one_smul]

/-- the Lorentz reflection. -/
def Jm : Sp →ₗ[ℝ] Sp where
  toFun x := !₂[-(x 0), x 1, x 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp

lemma Jm_inner (n x : Sp) : ⟪Jm n, x⟫ = OMA.S_mo_514288.lorentz n x := by
  simp only [Jm, OMA.S_mo_514288.lorentz, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

lemma Jm_Jm (x : Sp) : Jm (Jm x) = x := by
  ext i; fin_cases i <;> simp [Jm]

lemma area_alg {u0 u1 u2 v0 v1 v2 a0 a1 a2 : ℝ} (hu : u0^2 + u1^2 + u2^2 = 1) (hv : v0^2 + v1^2 + v2^2 = 1)
    (huv : u0 * v0 + u1 * v1 + u2 * v2 = 0) (hau : a0 * u0 + a1 * u1 + a2 * u2 = 0)
    (hav : a0 * v0 + a1 * v1 + a2 * v2 = 0) :
    ((-(u0 * u0) + u1 * u1 + u2 * u2) * (-(v0 * v0) + v1 * v1 + v2 * v2) -
      (-(u0 * v0) + u1 * v1 + u2 * v2)^2) * (a0^2 + a1^2 + a2^2) = -(-(a0^2) + a1^2 + a2^2) := by
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = u1 * v2 - u2 * v1 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = u2 * v0 - u0 * v2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = u0 * v1 - u1 * v0 := ⟨_, rfl⟩
  have hc : c0^2 + c1^2 + c2^2 = 1 := by
    have : c0^2 + c1^2 + c2^2 = (u0^2 + u1^2 + u2^2) * (v0^2 + v1^2 + v2^2) - (u0 * v0 + u1 * v1 + u2 * v2)^2 := by
      rw [hc0, hc1, hc2]; ring
    rw [this, hu, hv, huv]; ring
  have hG : (-(u0 * u0) + u1 * u1 + u2 * u2) * (-(v0 * v0) + v1 * v1 + v2 * v2) -
      (-(u0 * v0) + u1 * v1 + u2 * v2)^2 = c0^2 - c1^2 - c2^2 := by
    rw [hc0, hc1, hc2]; ring
  -- c × a = 0
  have h0 : c1 * a2 - c2 * a1 = 0 := by
    rw [hc1, hc2]; linear_combination v0 * hau - u0 * hav
  have h1 : c2 * a0 - c0 * a2 = 0 := by
    rw [hc2, hc0]; linear_combination v1 * hau - u1 * hav
  have h2 : c0 * a1 - c1 * a0 = 0 := by
    rw [hc0, hc1]; linear_combination v2 * hau - u2 * hav
  obtain ⟨s, hs⟩ : ∃ s, s = a0 * c0 + a1 * c1 + a2 * c2 := ⟨_, rfl⟩
  have e0 : a0 = s * c0 := by rw [hs]; linear_combination (-a0) * hc + c2 * h1 - c1 * h2
  have e1 : a1 = s * c1 := by rw [hs]; linear_combination (-a1) * hc + c0 * h2 - c2 * h0
  have e2 : a2 = s * c2 := by rw [hs]; linear_combination (-a2) * hc + c1 * h0 - c0 * h1
  rw [hG, e0, e1, e2]
  linear_combination (s^2 * (c0^2 - c1^2 - c2^2)) * hc

lemma facetArea_eq (n : Sp) (hn : OMA.S_mo_514288.lorentz n n = 1 ∨ OMA.S_mo_514288.lorentz n n = -1)
    (β : ℝ) (e : Pl →ᵃⁱ[ℝ] Sp) (he : ∀ y, ⟪Jm n, e y⟫ = β) (F : Set Sp) :
    OMA.S_mo_514288.facetArea e F = volume.real (e ⁻¹' F) / ‖Jm n‖ := by
  have hel : ∀ y, e.linearIsometry y = e y - e 0 := by
    intro y
    have := e.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at this
    rw [this]; simp
  have hp : ∀ y, ⟪Jm n, e.linearIsometry y⟫ = 0 := by
    intro y
    rw [hel, inner_sub_right, he, he, sub_self]
  unfold OMA.S_mo_514288.facetArea
  simp only [AffineIsometry.linear_eq_linearIsometry, LinearIsometry.coe_toLinearMap]
  set u := e.linearIsometry (EuclideanSpace.single 0 1) with hu
  set v := e.linearIsometry (EuclideanSpace.single 1 1) with hv
  have huv : ⟪u, v⟫ = 0 := by
    rw [hu, hv, LinearIsometry.inner_map_map, EuclideanSpace.inner_single_left]; simp
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, LinearIsometry.norm_map]; simp
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, LinearIsometry.norm_map]; simp
  have hau : ⟪Jm n, u⟫ = 0 := hp _
  have hav : ⟪Jm n, v⟫ = 0 := hp _
  have hN2 : ‖Jm n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Jm_inner]
    simp [OMA.S_mo_514288.lorentz, Jm]; ring
  rw [Jm_inner] at hau hav
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at huv huu hvv
  simp only [OMA.S_mo_514288.lorentz] at hau hav hn ⊢
  have key := area_alg (u0 := u 0) (u1 := u 1) (u2 := u 2) (v0 := v 0) (v1 := v 1) (v2 := v 2)
    (a0 := -(n 0)) (a1 := n 1) (a2 := n 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  set G := (-(u 0 * u 0) + u 1 * u 1 + u 2 * u 2) * (-(v 0 * v 0) + v 1 * v 1 + v 2 * v 2) -
      (-(u 0 * v 0) + u 1 * v 1 + u 2 * v 2)^2 with hG
  have h1 : |G| * ‖Jm n‖ ^ 2 = 1 := by
    have h2 : G * ‖Jm n‖ ^ 2 = -(-(n 0 * n 0) + n 1 * n 1 + n 2 * n 2) := by
      rw [hN2]; linear_combination key
    have h3 : |G * ‖Jm n‖ ^ 2| = 1 := by
      rw [h2]; rcases hn with h | h <;> rw [h] <;> simp
    rwa [abs_mul, abs_of_nonneg (sq_nonneg ‖Jm n‖)] at h3
  have hNp : 0 < ‖Jm n‖ := by
    rcases (norm_nonneg (Jm n)).eq_or_lt with h | h
    · rw [← h] at h1; simp at h1
    · exact h
  have h4 : |G| = (‖Jm n‖⁻¹) ^ 2 := by
    field_simp; exact h1
  rw [h4, Real.sqrt_sq (inv_nonneg.2 hNp.le), measureReal_def, div_eq_mul_inv]

theorem minkowski_aux (k : ℕ) (n : Fin k → Sp) (w : Fin k → ℝ)
    (hinj : Function.Injective n) (hsp : Submodule.span ℝ (Set.range n) = ⊤)
    (hn : ∀ i, OMA.S_mo_514288.lorentz (n i) (n i) = 1 ∨ OMA.S_mo_514288.lorentz (n i) (n i) = -1)
    (hw : ∀ i, 0 < w i) (hbal : (∑ i, w i • n i) = 0) :
    ∃ P : Set Sp, OMA.S_mo_514288.Realizes n w P ∧ ∀ Q : Set Sp, OMA.S_mo_514288.Realizes n w Q →
        ∃ (T : Sp ≃ₗ[ℝ] Sp) (t : Sp),
          (∀ x y, OMA.S_mo_514288.lorentz (T x) (T y) = OMA.S_mo_514288.lorentz x y) ∧
            Q = (fun x => t + T x) '' P := by
  set a : Fin k → Sp := fun i => Jm (n i) with ha
  have hla : ∀ i x, OMA.S_mo_514288.lorentz (n i) x = ⟪a i, x⟫ := fun i x => (Jm_inner _ _).symm
  have ha0 : ∀ i, a i ≠ 0 := by
    intro i h
    have h1 := hla i (n i)
    rw [h, inner_zero_left] at h1
    rcases hn i with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  have hpar : ∀ i j, i ≠ j → ∀ c : ℝ, 0 < c → a j ≠ c • a i := by
    intro i j hij c hc h
    have h1 : n j = c • n i := by
      have := congrArg Jm h
      simpa only [ha, map_smul, Jm_Jm] using this
    have h2 : OMA.S_mo_514288.lorentz (n j) (n j) = c^2 * OMA.S_mo_514288.lorentz (n i) (n i) := by
      rw [h1]; simp [OMA.S_mo_514288.lorentz]; ring
    have h3 : c ^ 2 = 1 := by
      have : 0 < c^2 := by positivity
      rcases hn i with h4 | h4 <;> rcases hn j with h5 | h5 <;> rw [h4, h5] at h2 <;> linarith
    have h4 : c = 1 := by nlinarith
    rw [h4, one_smul] at h1
    exact hij (hinj h1).symm
  have hbal' : ∑ i, w i • a i = 0 := by
    have := congrArg Jm hbal
    simpa only [map_sum, map_smul, map_zero] using this
  have hsp' : Submodule.span ℝ (range a) = ⊤ := by
    have h1 : range a = Jm '' (range n) := by rw [← range_comp]; rfl
    rw [h1, ← Submodule.map_span, hsp, Submodule.map_top, LinearMap.range_eq_top]
    exact fun x => ⟨Jm x, Jm_Jm x⟩
  have hbd := Po_bdd a w hw hbal' hsp'
  have hPo : ∀ b : Fin k → ℝ, (⋂ i, {x | OMA.S_mo_514288.lorentz (n i) x ≤ b i}) = Po a b := by
    intro b
    rw [Po_eq_iInter]
    simp only [hla]
  have hpl : ∀ i c, OMA.S_mo_514288.supportingPlane (n i) c = {x | ⟪a i, x⟫ = c} := by
    intro i c
    simp only [OMA.S_mo_514288.supportingPlane, hla]
  -- areas are derivatives of the volume
  have hfd : ∀ (b : Fin k → ℝ), 0 < Vo a b → ∀ i (e : Pl →ᵃⁱ[ℝ] Sp),
      range e = OMA.S_mo_514288.supportingPlane (n i) (b i) →
      HasDerivAt (fun t : ℝ => Vo a (b + t • Pi.single i 1))
        (OMA.S_mo_514288.facetArea e (Po a b ∩ OMA.S_mo_514288.supportingPlane (n i) (b i))) 0 := by
    intro b hb i e he
    have hey : ∀ y, ⟪a i, e y⟫ = b i := by
      intro y
      have : e y ∈ range e := mem_range_self y
      rw [he, hpl] at this
      exact this
    rw [facetArea_eq (n i) (hn i) (b i) e hey]
    have h1 : e ⁻¹' (Po a b ∩ OMA.S_mo_514288.supportingPlane (n i) (b i)) = e ⁻¹' (Po a b) := by
      ext y
      rw [hpl]
      exact ⟨fun h => h.1, fun h => ⟨h, hey y⟩⟩
    rw [h1]
    exact facet_deriv a hbd ha0 hpar b hb i e hey
  obtain ⟨b, hb, hdb⟩ := exists_crit a w hw hbal' hsp' ha0 hpar
  refine ⟨Po a b, ⟨Metric.isCompact_of_isClosed_isBounded (Po_closed a b) (hbd b), ?_, b, (hPo b).symm, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := strict_of_Vo_pos a ha0 hb
    have ho : IsOpen {x : Sp | ∀ i, ⟪a i, x⟫ < b i} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    exact ⟨x, interior_maximal (fun y hy i => (hy i).le) ho hx⟩
  · intro i
    obtain ⟨e, he⟩ := exists_plane (ha0 i) (b i)
    rw [← hpl] at he
    exact ⟨e, he, (hfd b hb i e he).unique (hdb i)⟩
  · rintro Q ⟨hQc, hQi, c, hQ, hQa⟩
    rw [hPo] at hQ
    subst hQ
    have hc : 0 < Vo a c :=
      ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hQi).ne' (hbd c).measure_lt_top.ne
    have hdc : ∀ i, HasDerivAt (fun t : ℝ => Vo a (c + t • Pi.single i 1)) (w i) 0 := by
      intro i
      obtain ⟨e, he, hA⟩ := hQa i
      have := hfd c hc i e he
      rwa [hA] at this
    obtain ⟨v, hv⟩ := crit_unique a w hw hbal' hsp' ha0 b c hb hc hdb hdc
    refine ⟨LinearEquiv.refl ℝ Sp, v, fun x y => rfl, ?_⟩
    have : c = fun i => b i + ⟪a i, v⟫ := funext hv
    rw [this, Po_translate]
    rfl

end MK

theorem OMA.solution : type_of% @OMA.S_mo_514288.main := by
  intro k n w hinj hsp hn _ _ hw hbal
  exact MK.minkowski_aux k n w hinj hsp hn hw hbal

