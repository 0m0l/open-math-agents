import OMAStatements.S_mo_433042
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set Metric Function
open scoped BigOperators ContDiff ENNReal Topology Pointwise
open OMA.S_mo_433042

namespace Inward433042

def tr {E F : Type} [Add E] (a : E) (f : E → F) : E → F := fun x => f (x + a)

lemma tr_eq {E F : Type} [Add E] (a : E) (f : E → F) :
    tr a f = fun x => f (x + a) := rfl

lemma tr_zero {E F : Type} [AddZeroClass E] (f : E → F) : tr 0 f = f := by
  funext x
  simp [tr]

lemma tr_tr {E F : Type} [AddSemigroup E] (a b : E) (f : E → F) :
    tr a (tr b f) = tr (a + b) f := by
  funext x
  simp only [tr, add_assoc]

-- Keep membership with every real norm estimate, including estimates on restricted measures.
structure Bd {E : Type} [MeasurableSpace E] (q : ℝ≥0∞) (μ : Measure E)
    (f : E → ℝ) (C : ℝ) : Prop where
  mem : MemLp f q μ
  le : lpNorm f q μ ≤ C

section Bounds
variable {E : Type} [MeasurableSpace E] {μ ν : Measure E} {q : ℝ≥0∞}
  {f g : E → ℝ} {C D : ℝ}

lemma Bd.nonneg (h : Bd q μ f C) : 0 ≤ C := lpNorm_nonneg.trans h.le

lemma Bd.mono (h : Bd q μ f C) (hCD : C ≤ D) : Bd q μ f D :=
  ⟨h.mem, h.le.trans hCD⟩

lemma Bd.en (h : Bd q μ f C) : eLpNorm f q μ ≤ ENNReal.ofReal C := by
  rw [← ofReal_lpNorm h.mem]
  exact ENNReal.ofReal_le_ofReal h.le

lemma bd_of_en (hf : AEStronglyMeasurable f μ) (hC : 0 ≤ C)
    (h : eLpNorm f q μ ≤ ENNReal.ofReal C) : Bd q μ f C := by
  have hm : MemLp f q μ := ⟨hf, h.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hm, (ENNReal.ofReal_le_ofReal_iff hC).mp ((ofReal_lpNorm hm).le.trans h)⟩

lemma Bd.congr (h : Bd q μ f C) (e : f =ᵐ[μ] g) : Bd q μ g C :=
  bd_of_en (h.mem.ae_eq e).1 h.nonneg ((eLpNorm_congr_ae e).ge.trans h.en)

lemma Bd.shrink (h : Bd q μ f C) (e : ν ≤ μ) : Bd q ν f C :=
  bd_of_en (h.mem.mono_measure e).1 h.nonneg ((eLpNorm_mono_measure f e).trans h.en)

lemma Bd.smul (h : Bd q μ f C) (a : ℝ) : Bd q μ (a • f) (|a| * C) := by
  refine ⟨h.mem.const_smul a, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)

lemma Bd.dom (h : Bd q μ f C) {M : ℝ} (hM : 0 ≤ M) (hν : ν ≤ ENNReal.ofReal M • μ) :
    Bd q ν f (M ^ q.toReal⁻¹ * C) := by
  refine bd_of_en (h.mem.of_measure_le_smul ENNReal.ofReal_ne_top hν).1
    (mul_nonneg (Real.rpow_nonneg hM _) h.nonneg) ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM _), ← ENNReal.ofReal_rpow_of_nonneg hM
    (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine (eLpNorm_le_of_measure_le_smul hν).trans ?_
  rw [one_div, ENNReal.toReal_inv, smul_eq_mul]
  exact mul_le_mul_right h.en _

lemma Bd.pull (h : Bd q μ f C) {T : E → E} (hT : Measurable T)
    {M : ℝ} (hM : 0 ≤ M) (e : ν.map T ≤ ENNReal.ofReal M • μ) :
    Bd q ν (f ∘ T) (M ^ q.toReal⁻¹ * C) := by
  have H := h.dom hM e
  exact bd_of_en (H.mem.comp_of_map hT.aemeasurable).1 H.nonneg
    ((eLpNorm_map_measure H.mem.1 hT.aemeasurable).ge.trans H.en)

lemma bd_zero (q : ℝ≥0∞) (μ : Measure E) : Bd q μ (0 : E → ℝ) 0 :=
  ⟨MemLp.zero, (lpNorm_zero _ _).le⟩

lemma bd_indicator {s : Set E} (hs : MeasurableSet s) :
    Bd q μ (s.indicator f) C ↔ Bd q (μ.restrict s) f C := by
  constructor
  · intro h
    exact bd_of_en ((memLp_indicator_iff_restrict hs).mp h.mem).1 h.nonneg
      ((eLpNorm_indicator_eq_eLpNorm_restrict hs).ge.trans h.en)
  · intro h
    exact bd_of_en ((memLp_indicator_iff_restrict hs).mpr h.mem).1 h.nonneg
      ((eLpNorm_indicator_eq_eLpNorm_restrict hs).le.trans h.en)

variable [hq : Fact (1 ≤ q)]

lemma Bd.add (h : Bd q μ f C) (h' : Bd q μ g D) : Bd q μ (f + g) (C + D) :=
  ⟨h.mem.add h'.mem, (lpNorm_add_le h.mem hq.out).trans (add_le_add h.le h'.le)⟩

lemma Bd.sub (h : Bd q μ f C) (h' : Bd q μ g D) : Bd q μ (f - g) (C + D) :=
  ⟨h.mem.sub h'.mem, (lpNorm_sub_le h.mem hq.out).trans (add_le_add h.le h'.le)⟩

lemma Bd.union {s t : Set E} (h : Bd q (μ.restrict s) f C)
    (h' : Bd q (μ.restrict t) f D) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Bd q (μ.restrict (s ∪ t)) f (C + D) := by
  rw [← bd_indicator (hs.union ht)]
  have H : Bd q (μ.restrict (t \ s)) f D :=
    h'.shrink (Measure.restrict_mono_set _ sdiff_subset)
  have e : (s ∪ t).indicator f = s.indicator f + (t \ s).indicator f := by
    funext x
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy]
  rw [e]
  exact ((bd_indicator hs).mpr h).add ((bd_indicator (ht.diff hs)).mpr H)

end Bounds

structure Weight (r : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ r
  pos : ∀ x, 0 < r x
  even : Function.Even r
  steep : Tendsto (fun t => -deriv (Real.log ∘ r) t) atTop atTop

section Line
variable {r : ℝ → ℝ}

lemma Weight.decay (h : Weight r) (L : ℝ) (hL : 0 < L) :
    ∃ R : ℝ, 0 < R ∧ StrictAntiOn r (Ici R) ∧
      ∀ x ≥ R, ∀ s ≥ 0, r (x + s) ≤ Real.exp (-L * s) * r x := by
  have hd : Differentiable ℝ (Real.log ∘ r) :=
    (h.smooth.differentiable (by simp)).log fun x => (h.pos x).ne'
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and (h.steep.eventually (eventually_gt_atTop L)))
  have hlt : ∀ x ∈ interior (Ici R), deriv (Real.log ∘ r) x < -L := by
    intro x hx
    have h' := (hR x (interior_subset hx)).2
    linarith
  have ha := strictAntiOn_of_deriv_neg (convex_Ici R) hd.continuous.continuousOn
    (fun x hx => (hlt x hx).trans (neg_neg_of_pos hL))
  refine ⟨R, (hR R le_rfl).1, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (Real.log_lt_log_iff (h.pos y) (h.pos x)).mp (ha hx hy hxy)
  intro x hx s hs
  have hsub := (convex_Ici R).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (fun y hy => (hlt y hy).le) x hx (x + s)
    (le_trans hx (le_add_of_nonneg_right hs)) (le_add_of_nonneg_right hs)
  simp only [Function.comp_apply, add_sub_cancel_left] at hsub
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hsub)
  rwa [Real.exp_log (h.pos _), Real.exp_add, Real.exp_log (h.pos _)] at he

lemma Weight.inward (h : Weight r) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ≥ 0, ∀ s ∈ Icc 0 B, r x ≤ M * r (x - s) := by
  obtain ⟨R, _, ha, _⟩ := h.decay 1 one_pos
  have hc : Continuous (fun z : ℝ × ℝ => r z.1 / r (z.1 - z.2)) :=
    (h.smooth.continuous.comp continuous_fst).div
      (h.smooth.continuous.comp (continuous_fst.sub continuous_snd)) fun _ => (h.pos _).ne'
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := R + B)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := B))).bddAbove_image hc.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro x hx s hs
  rcases le_total x (R + B) with hsmall | hlarge
  · apply (div_le_iff₀ (h.pos _)).mp
    exact le_trans (hM ⟨(x, s), ⟨⟨hx, hsmall⟩, hs⟩, rfl⟩) (le_max_right _ _)
  · have hxs : R ≤ x - s := by linarith [hs.2]
    have hle : r x ≤ r (x - s) :=
      ha.antitoneOn hxs (hxs.trans (sub_le_self x hs.1)) (sub_le_self x hs.1)
    exact hle.trans (le_mul_of_one_le_left (h.pos _).le (le_max_left _ _))

lemma Weight.tail (h : Weight r) {a δ B : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ∀ s ∈ Icc a B, r x ≤ δ * r (x - s) := by
  let L := max 1 (-Real.log δ / a)
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlog : -Real.log δ ≤ L * a := (div_le_iff₀ ha).mp (le_max_right _ _)
  obtain ⟨R, _, _, hR⟩ := h.decay L hL
  refine ⟨max 1 (R + B), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro x hx s hs
  have hxs : R ≤ x - s := by linarith [hs.2, (le_max_right 1 (R + B)).trans hx]
  have h1 := hR (x - s) hxs s (ha.le.trans hs.1)
  rw [sub_add_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (h.pos _).le)
  exact (Real.exp_le_exp.mpr (show -L * s ≤ Real.log δ by
    linarith [mul_le_mul_of_nonneg_left hs.1 hL.le])).trans_eq (Real.exp_log hd)

lemma Weight.bounded (h : Weight r) : ∃ C, ∀ x, r x ≤ C := by
  obtain ⟨R, hR, ha, _⟩ := h.decay 1 one_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image
    h.smooth.continuous.continuousOn
  refine ⟨M, fun x => ?_⟩
  have e : r |x| = r x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, h.even x]
  rw [← e]
  rcases le_total |x| R with hx | hx
  · exact hM ⟨_, ⟨abs_nonneg _, hx⟩, rfl⟩
  · exact (ha.antitoneOn (by simp : R ∈ Ici R) hx hx).trans
      (hM ⟨R, ⟨hR.le, le_rfl⟩, rfl⟩)

end Line

section Products
variable {d : ℕ} {ρ : Fin d → ℝ → ℝ} {q : ℝ≥0∞} {C : ℝ}

def dens {R : Type} [CommMonoid R] (r : Fin d → ℝ → R) (x : Space d) : R :=
  ∏ i, r i (x.ofLp i)

lemma dens_pos (h : ∀ i, Weight (ρ i)) (x : Space d) : 0 < dens ρ x :=
  Finset.prod_pos fun i _ => (h i).pos _

lemma dens_cont (h : ∀ i, Weight (ρ i)) : Continuous (dens ρ) := by
  exact continuous_finsetProd (f := fun i (x : Space d) => ρ i (x i)) Finset.univ
    fun i _ => (h i).smooth.continuous.comp (show Continuous (fun x : Space d => x i) by fun_prop)

lemma map_density_le {w w' : Space d → ℝ} (hw' : Continuous w') {M : ℝ} (hM : 0 ≤ M)
    {S : Set (Space d)} (hS : MeasurableSet S) (v : Space d)
    (h : ∀ x ∈ S, w x ≤ M * w' (x + v)) :
    (((volume.withDensity fun x => ENNReal.ofReal (w x)).restrict S).map (· + v)) ≤
      ENNReal.ofReal M • (volume.withDensity fun x => ENNReal.ofReal (w' x)) := by
  have hp := measurePreserving_add_right (volume : Measure (Space d)) v
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply hp.measurable hA, Measure.restrict_apply (hp.measurable hA),
    withDensity_apply _ ((hp.measurable hA).inter hS), Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hA, ← hp.setLIntegral_comp_preimage hA hw'.measurable.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (inter_subset_left (t := S)))
  refine setLIntegral_mono' ((hp.measurable hA).inter hS) ?_
  intro x hx
  rw [← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (h x hx.2)

lemma compact_dom (h : ∀ i, Weight (ρ i)) {K : Set (Space d)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ volume.restrict K ≤ ENNReal.ofReal M • productDensity ρ := by
  have hc : Continuous (fun x => 1 / dens ρ x) :=
    continuous_const.div (dens_cont h) fun x => (dens_pos h x).ne'
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  have hm : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨_, hm, ?_⟩
  have he := map_density_le (w := fun _ => 1) (dens_cont h) hm.le hK.measurableSet 0
    (fun x hx => by
      rw [add_zero]
      exact (div_le_iff₀ (dens_pos h x)).mp ((hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)))
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul, add_zero, Measure.map_id'] at he
  exact he

lemma compact_rev (h : ∀ i, Weight (ρ i)) {K : Set (Space d)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ (productDensity ρ).restrict K ≤ ENNReal.ofReal M • volume.restrict K := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image (dens_cont h).continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  unfold productDensity
  rw [restrict_withDensity hK.measurableSet]
  calc
    _ ≤ (volume.restrict K).withDensity (ENNReal.ofReal (max 1 M) • (1 : Space d → ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_le_ofReal ((hM ⟨x, hx, rfl⟩).trans (le_max_right _ _))
    _ = _ := by rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top, withDensity_one]

lemma local_mem [hq : Fact (1 ≤ q)] (h : ∀ i, Weight (ρ i)) {f : Space d → ℝ}
    (hf : MemLp f q (productDensity ρ)) : LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  obtain ⟨_, _, hm⟩ := compact_dom h hK
  exact (hf.of_measure_le_smul ENNReal.ofReal_ne_top hm).integrable hq.out

-- The sign is fixed throughout this estimate. Both half-spaces include their boundary.
lemma axis_ratio (h : ∀ i, Weight (ρ i)) (i : Fin d) {b : ℝ} (hb : b = 1 ∨ b = -1)
    (x : Space d) (s : ℝ) {M : ℝ}
    (hr : ρ i (b * x i) ≤ M * ρ i (b * x i - s)) :
    dens ρ x ≤ M * dens ρ (x + s • ((-b) • EuclideanSpace.single i 1)) := by
  let y := x + s • ((-b) • EuclideanSpace.single i (1 : ℝ))
  have hi : ρ i (x i) ≤ M * ρ i (y i) := by
    rcases hb with rfl | rfl
    · simpa [y, EuclideanSpace.single, sub_eq_add_neg] using hr
    · have he : -1 * x i - s = -(x i + s) := by ring
      rw [he, (h i).even (x i + s), neg_one_mul, (h i).even (x i)] at hr
      simpa [y, EuclideanSpace.single] using hr
  let J := Finset.univ.erase i
  have he : (∏ j ∈ J, ρ j (x j)) = ∏ j ∈ J, ρ j (y j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [y, EuclideanSpace.single, (Finset.mem_erase.mp hj).1]
  change (∏ j, ρ j (x j)) ≤ M * ∏ j, ρ j (y j)
  rw [← Finset.mul_prod_erase _ (fun j => ρ j (x j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ρ j (y j)) (Finset.mem_univ i), ← mul_assoc, he]
  exact mul_le_mul_of_nonneg_right hi (Finset.prod_nonneg fun j _ => ((h j).pos _).le)

lemma axis_bound (h : ∀ i, Weight (ρ i)) (i : Fin d) {b : ℝ} (hb : b = 1 ∨ b = -1)
    {R M s : ℝ} (hM : 0 ≤ M) (hr : ∀ z ≥ R, ρ i z ≤ M * ρ i (z - s))
    {f : Space d → ℝ} (hf : Bd q (productDensity ρ) f C) :
    Bd q ((productDensity ρ).restrict {x | R ≤ b * x i})
      (tr (s • ((-b) • EuclideanSpace.single i 1)) f) (M ^ q.toReal⁻¹ * C) := by
  have hs : MeasurableSet {x : Space d | R ≤ b * x i} :=
    measurableSet_le measurable_const (by fun_prop)
  let v := s • ((-b) • EuclideanSpace.single i (1 : ℝ))
  exact hf.pull (T := (· + v)) (measurable_id.add measurable_const) hM
    (map_density_le (w := dens ρ) (dens_cont h) hM hs v fun x hx =>
      axis_ratio h i hb x s (hr _ hx))

end Products

end Inward433042

namespace Inward433042

-- All shifts here are constant vectors on the whole space.
def diffN {E F : Type} [Add E] [Sub F] (v : E) (n : ℕ) (f : E → F) : E → F :=
  (fun g : E → F => tr v g - g)^[n] f

lemma diff_succ {E F : Type} [Add E] [Sub F] (v : E) (n : ℕ) (f : E → F) :
    diffN v (n + 1) f = tr v (diffN v n f) - diffN v n f :=
  Function.iterate_succ_apply' (fun g : E → F => tr v g - g) n f

lemma diff_succ' {E F : Type} [Add E] [Sub F] (v : E) (n : ℕ) (f : E → F) :
    diffN v (n + 1) f = diffN v n (tr v f - f) :=
  Function.iterate_succ_apply (fun g : E → F => tr v g - g) n f

variable {d n : ℕ} {v : Space d} {u g φ : Space d → ℝ}

structure Weak (n : ℕ) (v : Space d) (u g : Space d → ℝ) : Prop where
  left : LocallyIntegrable u volume
  right : LocallyIntegrable g volume
  test : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u x * iteratedFDeriv ℝ n φ x (fun _ => v)) = (-1 : ℝ) ^ n * ∫ x, g x * φ x

lemma Weak.scale (h : Weak n v u g) (a : ℝ) :
    Weak n (a • v) u ((a ^ n) • g) := by
  refine ⟨h.left, h.right.smul _, fun ψ hd hc => ?_⟩
  have he (x : Space d) :
      iteratedFDeriv ℝ n ψ x (fun _ => a • v) =
        a ^ n * iteratedFDeriv ℝ n ψ x (fun _ => v) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (iteratedFDeriv ℝ n ψ x).map_smul_univ (fun _ => a) (fun _ => v)
  have hu (x : Space d) (z : ℝ) : u x * (a ^ n * z) = a ^ n * (u x * z) :=
    mul_left_comm _ _ _
  simp only [he, Pi.smul_apply, smul_eq_mul, hu,
    mul_assoc (a ^ n), integral_const_mul, h.test ψ hd hc]
  ring

lemma Weak.zero (h : Weak 0 v u g) : u =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq h.left h.right
  intro ψ hd hc
  simpa only [smul_eq_mul, iteratedFDeriv_zero_apply, pow_zero, one_mul, mul_one, mul_comm]
    using h.test ψ hd hc

lemma local_tr (h : LocallyIntegrable u volume) (a : Space d) :
    LocallyIntegrable (tr a u) volume := by
  apply (locallyIntegrable_map_homeomorph (Homeomorph.addRight a) (f := u) (μ := volume)).mp
  change LocallyIntegrable u (volume.map (· + a))
  rw [(measurePreserving_add_right volume a).map_eq]
  exact h

lemma jet_diff (hd : ContDiff ℝ ∞ φ) (n : ℕ) (v : Space d) :
    Differentiable ℝ (fun x => iteratedFDeriv ℝ n φ x (fun _ => v)) := by
  have h := hd.differentiable_iteratedFDeriv (m := n)
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
  exact h.continuousMultilinear_apply_const (fun _ => v)

lemma jet_support (hc : HasCompactSupport φ) (n : ℕ) (v : Space d) :
    HasCompactSupport (fun x => iteratedFDeriv ℝ n φ x (fun _ => v)) := by
  have hK : IsCompact (tsupport (iteratedFDeriv ℝ n φ)) := hc.iteratedFDeriv n
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  apply subset_tsupport
  intro he
  exact hx (by simp [he])

set_option maxHeartbeats 600000 in
lemma jet_ftc (hd : ContDiff ℝ ∞ φ) (n : ℕ) (v x : Space d) (t : ℝ) :
    iteratedFDeriv ℝ n φ (x - t • v) (fun _ => v) -
      iteratedFDeriv ℝ n φ x (fun _ => v) =
      -t * ∫ s in Ioc (0 : ℝ) 1,
        iteratedFDeriv ℝ (n + 1) φ (x - s • (t • v)) (fun _ => v) := by
  let P := fun y => iteratedFDeriv ℝ n φ y (fun _ => v)
  let Q := fun y => iteratedFDeriv ℝ (n + 1) φ y (fun _ => v)
  let γ := fun s : ℝ => x - s • (t • v)
  have hi := hd.differentiable_iteratedFDeriv (m := n)
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
  have he (y) : fderiv ℝ P y v = Q y :=
    ((hi y).iteratedFDeriv_succ_apply_left' (m := fun _ => v)).symm
  have hp : Differentiable ℝ P := jet_diff hd n v
  have hq : Continuous Q := (jet_diff hd (n + 1) v).continuous
  have hγ (s : ℝ) : HasDerivAt γ ((-t) • v) s := by
    have H := (hasDerivAt_const s x).sub ((hasDerivAt_id' s).smul_const (t • v))
    rw [one_smul, zero_sub] at H
    rw [neg_smul]
    exact H
  have hder (s : ℝ) : HasDerivAt (P ∘ γ) (-t * Q (γ s)) s := by
    have H := (hp (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    rwa [map_smul, he, smul_eq_mul] at H
  have hcont : Continuous (fun s => -t * Q (γ s)) :=
    continuous_const.mul (hq.comp (continuous_iff_continuousAt.mpr (fun s => (hγ s).continuousAt)))
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun s _ => hder s) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul] at H
  simpa only [Function.comp_apply, γ, one_smul, zero_smul, sub_zero, P, Q] using H.symm

lemma unit_prob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

lemma unit_ae : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), s ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ⟨hs.1.le, hs.2⟩

section Averaging
variable {τ : Measure ℝ} [IsProbabilityMeasure τ] {a b : ℝ → Space d}

lemma shift_preserving (ha : Continuous a) :
    MeasurePreserving (fun z : ℝ × Space d => z.2 + a z.1) (τ.prod volume) volume := by
  have hs := (MeasurePreserving.id τ).skew_product
    (μc := (volume : Measure (Space d))) (μd := volume) (g := fun s x => x + a s)
    (measurable_snd.add (ha.measurable.comp measurable_fst))
    (ae_of_all _ fun s => (measurePreserving_add_right volume (a s)).map_eq)
  exact measurePreserving_snd.comp hs

lemma local_avg (hτ : ∀ᵐ s ∂τ, s ∈ Icc (0 : ℝ) 1)
    (hu : LocallyIntegrable u volume) (ha : Continuous a) :
    LocallyIntegrable (fun x => ∫ s, u (x + a s) ∂τ) volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  let L := K + a '' Icc (0 : ℝ) 1
  have hL : IsCompact L := hK.add (isCompact_Icc.image ha)
  have hi := (shift_preserving (τ := τ) ha).integrable_comp_of_integrable
    ((hu.integrableOn_isCompact hL).integrable_indicator hL.measurableSet)
  have hle : τ.prod (volume.restrict K) ≤ τ.prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hi' : Integrable (fun z : ℝ × Space d => u (z.2 + a z.1))
      (τ.prod (volume.restrict K)) := by
    apply (hi.mono_measure hle).congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hτ,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK.measurableSet)] with z hs hx
    exact indicator_of_mem (show z.2 + a z.1 ∈ L from
      ⟨z.2, hx, a z.1, ⟨z.1, hs, rfl⟩, rfl⟩) _
  exact hi'.integral_prod_right

-- Truncate only the locally integrable factor, on a compact set containing all required shifts.
lemma paired (hτ : ∀ᵐ s ∂τ, s ∈ Icc (0 : ℝ) 1) (hu : LocallyIntegrable u volume)
    (hp : Continuous φ) (hc : HasCompactSupport φ) (ha : Continuous a) (hb : Continuous b) :
    Integrable (fun z : ℝ × Space d => u (z.2 + a z.1) * φ (z.2 - b z.1))
      (τ.prod volume) := by
  let L := tsupport φ + (fun s => a s + b s) '' Icc (0 : ℝ) 1
  have hK : IsCompact (tsupport φ) := hc
  have hL : IsCompact L := hK.add (isCompact_Icc.image (ha.add hb))
  have hi := (shift_preserving (τ := τ) ha).integrable_comp_of_integrable
    ((hu.integrableOn_isCompact hL).integrable_indicator hL.measurableSet)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hp
  have hg : Continuous (fun z : ℝ × Space d => φ (z.2 - b z.1)) :=
    hp.comp (continuous_snd.sub (hb.comp continuous_fst))
  apply (hi.mul_bdd hg.aestronglyMeasurable (c := B) (ae_of_all _ fun _ => hB _)).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hτ] with z hz
  change L.indicator u (z.2 + a z.1) * φ (z.2 - b z.1) = _
  by_cases hx : z.2 - b z.1 ∈ tsupport φ
  · have hmem : z.2 + a z.1 ∈ L :=
      ⟨_, hx, a z.1 + b z.1, ⟨z.1, hz, rfl⟩, by abel⟩
    rw [indicator_of_mem hmem]
  · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]

lemma unshift (u φ : Space d → ℝ) (v : Space d) :
    (∫ x, u (x + v) * φ x) = ∫ x, u x * φ (x - v) := by
  rw [← integral_add_right_eq_self (fun x => u x * φ (x - v)) v]
  simp only [add_sub_cancel_right]

lemma test_avg (hτ : ∀ᵐ s ∂τ, s ∈ Icc (0 : ℝ) 1) (hu : LocallyIntegrable u volume)
    (hp : Continuous φ) (hc : HasCompactSupport φ) (ha : Continuous a) :
    (∫ x, u x * ∫ s, φ (x - a s) ∂τ) =
      ∫ s, ∫ x, u x * φ (x - a s) ∂volume ∂τ := by
  have hi : Integrable (uncurry fun s x => u x * φ (x - a s)) (τ.prod volume) := by
    simpa only [uncurry_def, add_zero] using
      paired hτ hu hp hc (a := fun _ => 0) continuous_const ha
  rw [integral_integral_swap hi]
  simp only [integral_const_mul]

lemma avg_test (hτ : ∀ᵐ s ∂τ, s ∈ Icc (0 : ℝ) 1) (hu : LocallyIntegrable u volume)
    (hp : Continuous φ) (hc : HasCompactSupport φ) (ha : Continuous a) :
    (∫ s, ∫ x, u x * φ (x - a s) ∂volume ∂τ) =
      ∫ x, (∫ s, u (x + a s) ∂τ) * φ x := by
  have hi : Integrable (uncurry fun s x => u (x + a s) * φ x) (τ.prod volume) := by
    simpa only [uncurry_def, sub_zero] using
      paired hτ hu hp hc ha (b := fun _ => 0) continuous_const
  simp_rw [← unshift u φ]
  rw [integral_integral_swap hi]
  simp only [integral_mul_const]

end Averaging

lemma test_diff (hu : LocallyIntegrable u volume) (hp : Continuous φ) (hc : HasCompactSupport φ)
    (a : Space d) :
    (∫ x, (tr a u - u) x * φ x) = ∫ x, u x * (φ (x - a) - φ x) := by
  have i₁ : Integrable (fun x => u (x + a) * φ x) volume :=
    (local_tr hu a).integrable_smul_right_of_hasCompactSupport hp hc
  have i₂ : Integrable (fun x => u x * φ (x - a)) volume :=
    hu.integrable_smul_right_of_hasCompactSupport (hp.comp (Homeomorph.subRight a).continuous)
      (hc.comp_homeomorph (Homeomorph.subRight a))
  have i₀ : Integrable (fun x => u x * φ x) volume :=
    hu.integrable_smul_right_of_hasCompactSupport hp hc
  simp only [Pi.sub_apply, tr, sub_mul, mul_sub]
  rw [integral_sub i₁ i₀, integral_sub i₂ i₀, unshift]

-- One difference consumes one weak derivative and introduces one unit-interval average.
set_option maxHeartbeats 800000 in
lemma Weak.step (h : Weak (n + 1) v u g) (t : ℝ) :
    Weak n v (tr (t • v) u - u)
      (t • fun x => ∫ s in Ioc (0 : ℝ) 1, g (x + s • (t • v))) := by
  haveI := unit_prob
  let a := fun s : ℝ => s • (t • v)
  have ha : Continuous a := by unfold a; fun_prop
  refine ⟨(local_tr h.left _).sub h.left, (local_avg unit_ae h.right ha).smul t, ?_⟩
  intro ψ hd hc
  let P := fun x => iteratedFDeriv ℝ n ψ x (fun _ => v)
  let Q := fun x => iteratedFDeriv ℝ (n + 1) ψ x (fun _ => v)
  have hp : Continuous P := (jet_diff hd n v).continuous
  have hq : Continuous Q := (jet_diff hd (n + 1) v).continuous
  have hw (s : ℝ) : (∫ x, u x * Q (x - a s)) =
      (-1 : ℝ) ^ (n + 1) * ∫ x, g x * ψ (x - a s) := by
    have H := h.test (fun x => ψ (x - a s))
      (hd.comp (contDiff_id.sub contDiff_const)) (hc.comp_homeomorph (Homeomorph.subRight _))
    simpa only [iteratedFDeriv_comp_sub, Q] using H
  have hf (x) : P (x - t • v) - P x =
      -t * ∫ s in Ioc (0 : ℝ) 1, Q (x - a s) := jet_ftc hd n v x t
  rw [test_diff h.left hp (jet_support hc n v)]
  calc
    _ = -t * ∫ x, u x * ∫ s in Ioc (0 : ℝ) 1, Q (x - a s) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change u x * (P (x - t • v) - P x) = _
      rw [hf, mul_left_comm]
    _ = _ := by
      rw [test_avg unit_ae h.left hq (jet_support hc (n + 1) v) ha]
      simp_rw [hw]
      rw [integral_const_mul, avg_test unit_ae h.right hd.continuous hc ha]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc t, integral_const_mul, a, pow_succ]
      ring

-- The Peano kernel is the n-fold iterate of the same translated interval average.
lemma Weak.representation (h : Weak n v u g) (t : ℝ) :
    diffN (t • v) n u =ᵐ[volume]
      (fun w : Space d → ℝ => t • fun x => ∫ z in Ioc (0 : ℝ) 1, w (x + z • (t • v)))^[n] g := by
  induction n generalizing u g with
  | zero => exact h.zero
  | succ n ih =>
    rw [diff_succ', Function.iterate_succ_apply]
    exact ih (h.step t)

end Inward433042

namespace Inward433042

variable {d : ℕ} {q : ℝ≥0∞} {μ : Measure (Space d)}
  {v : Space d} {u g : Space d → ℝ} {C : ℝ}

lemma shifted_joint {A : Type} [MeasurableSpace A] {τ : Measure A}
    [SFinite μ] [SFinite τ] (hm : μ ≪ volume) (hf : AEStronglyMeasurable u volume)
    {a : A → Space d} (ha : Measurable a) :
    AEStronglyMeasurable (fun z : Space d × A => u (z.1 + a z.2)) (μ.prod τ) := by
  have h : Measure.QuasiMeasurePreserving (fun z : Space d × A => z.1 + a z.2)
      (μ.prod τ) volume :=
    MeasureTheory.QuasiMeasurePreserving.prod_of_left (measurable_fst.add (ha.comp measurable_snd))
      (ae_of_all _ fun y => (measurePreserving_add_right volume (a y)).quasiMeasurePreserving.mono_left hm)
  exact hf.comp_quasiMeasurePreserving h

lemma Bd.shift {K L : Set (Space d)} {a : Space d} (h : Bd q (volume.restrict L) u C)
    (hL : MeasurableSet L) (ha : ∀ x ∈ K, x + a ∈ L) :
    Bd q (volume.restrict K) (tr a u) C := by
  have hp := (measurePreserving_add_right volume a).restrict_preimage hL
  have h' : Bd q (volume.restrict ((· + a) ⁻¹' L)) (tr a u) C :=
    bd_of_en (h.mem.comp_measurePreserving hp).1 h.nonneg
      ((eLpNorm_comp_measurePreserving h.mem.1 hp).le.trans h.en)
  exact h'.shrink (Measure.restrict_mono_set _ fun x hx => ha x hx)

variable [hq : Fact (1 ≤ q)]

lemma exp_pos (ht : q ≠ ⊤) : 0 < q.toReal :=
  ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hq.out)) ht

lemma norm_power {A : Type} [MeasurableSpace A] {ν : Measure A} (ht : q ≠ ⊤) (f : A → ℝ) :
    (eLpNorm f q ν) ^ q.toReal = ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (lt_of_lt_of_le zero_lt_one hq.out)) ht,
    one_div, ENNReal.rpow_inv_rpow (exp_pos ht).ne']

-- Probability averaging is contractive also at the endpoint q = 1.
lemma avg_bd {A : Type} [MeasurableSpace A] {τ : Measure A} [IsProbabilityMeasure τ]
    [SFinite μ] (ht : q ≠ ⊤) (hC : 0 ≤ C) (F : Space d → A → ℝ)
    (hF : AEStronglyMeasurable (uncurry F) (μ.prod τ))
    (hb : ∀ᵐ y ∂τ, Bd q μ (fun x => F x y) C) :
    Bd q μ (fun x => ∫ y, F x y ∂τ) C := by
  refine bd_of_en hF.integral_prod_right' hC ?_
  apply (ENNReal.rpow_le_rpow_iff (exp_pos ht)).mp
  rw [norm_power ht]
  have hj : AEMeasurable (uncurry fun x y => ‖F x y‖ₑ ^ q.toReal) (μ.prod τ) :=
    hF.enorm.pow_const q.toReal
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ^ q.toReal ∂τ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with x hx
      rw [← norm_power ht (F x)]
      apply ENNReal.rpow_le_rpow _ ENNReal.toReal_nonneg
      refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hq.out hx)
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact enorm_integral_le_lintegral_enorm (F x)
    _ = ∫⁻ y, ∫⁻ x, ‖F x y‖ₑ ^ q.toReal ∂μ ∂τ := lintegral_lintegral_swap hj
    _ ≤ ∫⁻ _ : A, (ENNReal.ofReal C) ^ q.toReal ∂τ := by
      apply lintegral_mono_ae
      filter_upwards [hb] with y hy
      rw [← norm_power ht (fun x => F x y)]
      exact ENNReal.rpow_le_rpow hy.en ENNReal.toReal_nonneg
    _ = _ := by simp

-- Bound the iterated kernel on any measure dominated in null sets by volume.
set_option maxHeartbeats 800000 in
lemma peano_bound [SFinite μ] (hm : μ ≪ volume) (ht : q ≠ ⊤)
    {t : ℝ} (ht0 : 0 ≤ t) {n : ℕ} (hl : LocallyIntegrable g volume) {s : ℝ} (hC : 0 ≤ C)
    (hg : ∀ r ∈ Icc s (s + n * t), Bd q μ (tr (r • v) g) C) :
    Bd q μ (tr (s • v)
      ((fun w : Space d → ℝ => t • fun x => ∫ z in Ioc (0 : ℝ) 1, w (x + z • (t • v)))^[n] g))
      (t ^ n * C) := by
  haveI := unit_prob
  induction n generalizing g C with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, one_mul]
    exact hg s (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    have ha : Continuous (fun z : ℝ => z • (t • v)) := by fun_prop
    refine ih (C := t * C) ((local_avg unit_ae hl ha).smul t) (mul_nonneg ht0 hC) ?_
    intro r hr
    let F := fun (x : Space d) (z : ℝ) => g (x + r • v + z • (t • v))
    have hmeas : AEStronglyMeasurable (uncurry F)
        (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      simpa only [uncurry_def, F, add_assoc] using
        (shifted_joint (τ := volume.restrict (Ioc (0 : ℝ) 1)) hm hl.aestronglyMeasurable
          (a := fun z => r • v + z • (t • v)) (by fun_prop))
    have hF : ∀ᵐ z ∂volume.restrict (Ioc (0 : ℝ) 1), Bd q μ (fun x => F x z) C := by
      filter_upwards [unit_ae] with z hz
      have hz' : r + z * t ∈ Icc s (s + (↑(n + 1) : ℝ) * t) := by
        constructor
        · exact hr.1.trans (le_add_of_nonneg_right (mul_nonneg hz.1 ht0))
        · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith [hr.2, mul_le_mul_of_nonneg_right hz.2 ht0]
      simpa only [F, tr_eq, add_smul, mul_smul, add_assoc] using hg _ hz'
    have hbd := (avg_bd ht hC F hmeas hF).smul t
    rw [abs_of_nonneg ht0] at hbd
    exact hbd

lemma diff_bound [SFinite μ] (hm : μ ≪ volume) (ht : q ≠ ⊤)
    {t : ℝ} (ht0 : 0 ≤ t) {n : ℕ} (hw : Weak n v u g) {s : ℝ} (hC : 0 ≤ C)
    (hg : ∀ r ∈ Icc s (s + n * t), Bd q μ (tr (r • v) g) C) :
    Bd q μ (tr (s • v) (diffN (t • v) n u)) (t ^ n * C) := by
  have hp := (measurePreserving_add_right volume (s • v)).quasiMeasurePreserving.mono_left hm
  exact (peano_bound (n := n) (v := v) (s := s) hm ht ht0 hw.right hC hg).congr
    (hp.ae_eq (hw.representation t).symm)

-- A ray consists of translations with nonnegative parameter in a fixed direction.
def Ray (q : ℝ≥0∞) (μ : Measure (Space d)) (v : Space d) (f : ℕ → Space d → ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∀ s ∈ Icc 0 L, Bd q μ (tr (s • v) (f j)) B

def SmallDiff (q : ℝ≥0∞) (μ : Measure (Space d)) (v : Space d) (f : ℕ → Space d → ℝ)
    (n : ℕ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t →
    ∀ j, ∀ s ∈ Icc 0 L, Bd q μ (tr (s • v) (diffN (t • v) n (f j))) ε

variable {f w : ℕ → Space d → ℝ} {k : ℕ}

lemma top_small [SFinite μ] (hm : μ ≪ volume) (ht : q ≠ ⊤) (hk : 1 ≤ k)
    (hw : ∀ j, Weak k v (f j) (w j)) (hb : Ray q μ v w) :
    SmallDiff q μ v f k := by
  intro L hL ε hε
  obtain ⟨B, hB, H⟩ := hb (L + k) (by positivity)
  have hlim : Tendsto (fun t : ℝ => t ^ k * B) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_pow (show k ≠ 0 by omega), zero_mul] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).pow k).mul_const B
  filter_upwards [hlim.eventually_le_const hε, eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)]
    with t hsmall ht1
  intro ht0 j s hs
  refine (diff_bound hm ht ht0 (hw j) hB ?_).mono hsmall
  intro r hr
  exact H j r ⟨hs.1.trans hr.1, hr.2.trans (add_le_add hs.2
    (by simpa using mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)))⟩

lemma ray_diff (hf : Ray q μ v f) (n : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc 0 L,
      Bd q μ (tr (s • v) (diffN (t • v) n (f j))) B := by
  induction n generalizing L with
  | zero =>
    obtain ⟨B, hB, H⟩ := hf L hL
    exact ⟨B, hB, fun _ _ => H⟩
  | succ n ih =>
    obtain ⟨B, hB, H⟩ := ih (L + 1) (by positivity)
    refine ⟨B + B, add_nonneg hB hB, ?_⟩
    intro t ht j s hs
    rw [diff_succ]
    have h₁ := H t ht j (s + t) ⟨add_nonneg hs.1 ht.1, add_le_add hs.2 ht.2⟩
    have h₀ := H t ht j s ⟨hs.1, hs.2.trans (le_add_of_nonneg_right zero_le_one)⟩
    rw [add_smul, ← tr_tr] at h₁
    exact h₁.sub h₀

-- If second differences are small, all first differences are close to the initial one.
-- Summing them then bounds N times that initial difference by two endpoint values and the error.
lemma discrete_estimate (F : ℕ → Space d → ℝ) {N : ℕ} {B δ : ℝ} (hd : 0 ≤ δ)
    (h0 : Bd q μ (F 0) B) (hN : Bd q μ (F N) B)
    (h2 : ∀ m < N, Bd q μ ((F (m + 1 + 1) - F (m + 1)) - (F (m + 1) - F m)) δ) :
    (N : ℝ) * lpNorm (F 1 - F 0) q μ ≤ B + B + (N : ℝ) * (N * δ) := by
  let D := F 1 - F 0
  have h1 : ∀ m ≤ N, Bd q μ ((F (m + 1) - F m) - D) (m * δ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa only [D, Nat.zero_add, sub_self, Nat.cast_zero, zero_mul] using bd_zero q μ
    | succ m ih =>
      intro hm
      have H := (h2 m hm).add (ih (Nat.le_of_lt hm))
      rw [sub_add_sub_cancel] at H
      exact H.mono (le_of_eq (by push_cast; ring))
  have hsum : ∀ m ≤ N, Bd q μ ((F m - F 0) - (m : ℝ) • D) (m * (N * δ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa only [sub_self, Nat.cast_zero, zero_smul, zero_mul] using bd_zero q μ
    | succ m ih =>
      intro hm
      have hm' : m ≤ N := Nat.le_of_lt hm
      have hl : (m : ℝ) * δ ≤ N * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm') hd
      have H := ((h1 m hm').mono hl).add (ih hm')
      have e : (F (m + 1) - F m - D) + (F m - F 0 - (m : ℝ) • D) =
          F (m + 1) - F 0 - ((m + 1 : ℕ) : ℝ) • D := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      rw [e] at H
      exact H.mono (le_of_eq (by push_cast; ring))
  have h := ((hN.sub h0).sub (hsum N le_rfl)).le
  rw [sub_sub_cancel, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg N)] at h
  exact h

lemma sample_next (f : Space d → ℝ) (v : Space d) (s t : ℝ) (n m : ℕ) :
    tr ((s + (↑(m + 1) : ℝ) * t) • v) (diffN (t • v) n f) -
      tr ((s + m * t) • v) (diffN (t • v) n f) =
    tr ((s + m * t) • v) (diffN (t • v) (n + 1) f) := by
  have e : s + (↑(m + 1) : ℝ) * t = (s + m * t) + t := by push_cast; ring
  rw [e, add_smul, ← tr_tr, diff_succ] <;> rfl

set_option maxHeartbeats 800000 in
lemma drop_order (hf : Ray q μ v f) {n : ℕ} (hs : SmallDiff q μ v f (n + 2)) :
    SmallDiff q μ v f (n + 1) := by
  intro L hL ε hε
  obtain ⟨B, hB, Hb⟩ := ray_diff hf n (L + 1) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + B) / (ε / 2))
  have hn : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hN' := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hN
  let δ := ε / 2 / N
  have hd : 0 < δ := by unfold δ; positivity
  have he : (N : ℝ) * δ = ε / 2 := mul_div_cancel₀ _ hn.ne'
  have hlim : Tendsto (fun t : ℝ => (N : ℝ) * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (N : ℝ)
  filter_upwards [hs (L + 1) (by positivity) δ hd, hlim.eventually_le_const zero_lt_one,
    eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1)] with t hsmall hNt ht1
  intro ht0 j s hs0
  let F := fun m : ℕ => tr ((s + m * t) • v) (diffN (t • v) n (f j))
  have hm (m : ℕ) (hm : m ≤ N) : s + m * t ∈ Icc 0 (L + 1) := by
    have hmt : (m : ℝ) * t ≤ N * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ht0
    exact ⟨add_nonneg hs0.1 (by positivity), add_le_add hs0.2 (hmt.trans hNt)⟩
  have H (m : ℕ) (h : m ≤ N) : Bd q μ (F m) B := Hb t ⟨ht0, ht1⟩ j _ (hm m h)
  have H2 (m : ℕ) (h : m < N) :
      Bd q μ ((F (m + 1 + 1) - F (m + 1)) - (F (m + 1) - F m)) δ := by
    unfold F
    rw [sample_next (f j) v s t n (m + 1), sample_next (f j) v s t n m,
      sample_next (f j) v s t (n + 1) m]
    exact hsmall ht0 j _ (hm m h.le)
  have hbd := discrete_estimate F hd.le (H 0 (Nat.zero_le _)) (H N le_rfl) H2
  have hn' : 0 < N := by exact_mod_cast hn
  have hmem := ((H 1 hn').sub (H 0 (Nat.zero_le _))).mem
  have e : F 1 - F 0 = tr (s • v) (diffN (t • v) (n + 1) (f j)) := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_mul, add_zero, F] using
      sample_next (f j) v s t n 0
  rw [← e]
  refine ⟨hmem, le_of_mul_le_mul_left (hbd.trans ?_) hn⟩
  rw [he]
  exact (add_le_add hN'.le le_rfl).trans (le_of_eq (by ring))

lemma first_small [SFinite μ] (hm : μ ≪ volume) (ht : q ≠ ⊤) (hk : 1 ≤ k)
    (hw : ∀ j, Weak k v (f j) (w j)) (hf : Ray q μ v f) (hb : Ray q μ v w)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → ∀ j, Bd q μ (tr (t • v) (f j) - f j) ε := by
  have hdown : ∀ n : ℕ, SmallDiff q μ v f (n + 1) → SmallDiff q μ v f 1 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (drop_order hf h)
  have H := top_small hm ht hk hw hb
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  filter_upwards [hdown n H 0 le_rfl ε he] with t h
  intro ht0 j
  have H' := h ht0 j 0 (by simp)
  rw [zero_smul, tr_zero] at H'
  exact H'

end Inward433042

namespace Inward433042

-- Only the constant multi-indices are recorded.
structure Family {d : ℕ} (k : ℕ) (q : ℝ≥0∞) (ρ : Fin d → ℝ → ℝ)
    (f : ℕ → Space d → ℝ) (C : ℝ) : Prop where
  order : 1 ≤ k
  finite : q ≠ ⊤
  weights : ∀ i, Weight (ρ i)
  bounded : ∀ j, Bd q (productDensity ρ) (f j) C
  pure : ∀ i : Fin d, ∃ w : ℕ → Space d → ℝ, ∀ j,
    Weak k (EuclideanSpace.single i 1) (f j) (w j) ∧ Bd q (productDensity ρ) (w j) C

variable {d k : ℕ} {q : ℝ≥0∞} {ρ : Fin d → ℝ → ℝ} {f : ℕ → Space d → ℝ} {C : ℝ}
  {K : Set (Space d)}

lemma Family.signed (H : Family k q ρ f C) (i : Fin d) {b : ℝ} (hb : b = 1 ∨ b = -1) :
    ∃ w : ℕ → Space d → ℝ, (∀ j, Weak k ((-b) • EuclideanSpace.single i 1) (f j) (w j)) ∧
      ∀ j, Bd q (productDensity ρ) (w j) C := by
  obtain ⟨w, hw⟩ := H.pure i
  refine ⟨fun j => ((-b) ^ k) • w j, fun j => (hw j).1.scale _, fun j => ?_⟩
  have h := (hw j).2.smul ((-b) ^ k)
  rw [abs_pow, abs_neg, show |b| = 1 by rcases hb with rfl | rfl <;> norm_num, one_pow,
    one_mul] at h
  exact h

lemma compact_bounds (h : ∀ i, Weight (ρ i)) (hb : ∀ j, Bd q (productDensity ρ) (f j) C)
    (hK : IsCompact K) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j, Bd q (volume.restrict K) (f j) B := by
  obtain ⟨M, hM, hm⟩ := compact_dom h hK
  exact ⟨_, ((hb 0).dom hM.le hm).nonneg, fun j => (hb j).dom hM.le hm⟩

lemma compact_ray (h : ∀ i, Weight (ρ i)) (hb : ∀ j, Bd q (productDensity ρ) (f j) C)
    (hK : IsCompact K) (v : Space d) : Ray q (volume.restrict K) v f := by
  intro L _
  have hA : IsCompact (K + (fun s : ℝ => s • v) '' Icc 0 L) :=
    hK.add (isCompact_Icc.image (by fun_prop))
  obtain ⟨B, hB, H⟩ := compact_bounds h hb hA
  exact ⟨B, hB, fun j s hs => (H j).shift hA.measurableSet
    (fun x hx => ⟨x, hx, s • v, ⟨s, hs, rfl⟩, rfl⟩)⟩

variable [hq : Fact (1 ≤ q)]

lemma axis_small (H : Family k q ρ f C) (hK : IsCompact K) (i : Fin d) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, Bd q (volume.restrict K)
      (tr (t • EuclideanSpace.single i 1) (f j) - f j) ε := by
  have hside (b : ℝ) (hb : b = 1 ∨ b = -1) :
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → ∀ j, Bd q (volume.restrict K)
        (tr (t • ((-b) • EuclideanSpace.single i 1)) (f j) - f j) ε := by
    obtain ⟨w, hw, hbw⟩ := H.signed i hb
    exact first_small Measure.absolutelyContinuous_restrict H.finite H.order hw
      (compact_ray H.weights H.bounded hK _) (compact_ray H.weights hbw hK _) he
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  filter_upwards [hside (-1) (Or.inr rfl), hn.eventually (hside 1 (Or.inl rfl))] with t ha hb
  rcases le_total 0 t with ht | ht
  · simpa using ha ht
  · simpa using hb (neg_nonneg.mpr ht)

lemma add_shift {u : Space d → ℝ} {a b : Space d} {L : Set (Space d)} {ε : ℝ}
    (hL : MeasurableSet L) (hm : ∀ x ∈ K, x + b ∈ L)
    (ha : Bd q (volume.restrict L) (tr a u - u) (ε / 2))
    (hb : Bd q (volume.restrict K) (tr b u - u) (ε / 2)) :
    Bd q (volume.restrict K) (tr (a + b) u - u) ε := by
  have e : tr b (tr a u - u) + (tr b u - u) = tr (a + b) u - u := by
    change tr b (tr a u) - tr b u + (tr b u - u) = _
    rw [tr_tr, add_comm b a, sub_add_sub_cancel]
  rw [← e]
  exact ((ha.shift hL hm).add hb).mono (by linarith)

lemma finite_shifts (H : Family k q ρ f C) (hK : IsCompact K)
    (I : Finset (Fin d)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : Space d), ∀ j, Bd q (volume.restrict K)
      (tr (∑ i ∈ I, z i • EuclideanSpace.single i 1) (f j) - f j) ε := by
  induction I using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards with z j
    rw [Finset.sum_empty, tr_zero, sub_self]
    exact (bd_zero _ _).mono he.le
  | @insert i I _hi ih =>
    let w := fun z : Space d => ∑ l ∈ I, z l • EuclideanSpace.single l (1 : ℝ)
    have hL := hK.add (isCompact_closedBall (0 : Space d) 1)
    have hw : Tendsto w (𝓝 0) (𝓝 0) := by
      have hc : Continuous w := by unfold w; fun_prop
      simpa [w] using hc.tendsto 0
    have hx : Tendsto (fun z : Space d => z i) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : Space d => z i) by fun_prop).tendsto 0
    filter_upwards [hx.eventually (axis_small H hL i (half_pos he)), ih (half_pos he),
      hw.eventually (closedBall_mem_nhds _ zero_lt_one)] with z ha hb hz
    intro j
    rw [Finset.sum_insert _hi]
    exact add_shift hL.measurableSet (fun x h => ⟨x, h, w z, hz, rfl⟩) (ha j) (hb j)

lemma translations (H : Family k q ρ f C) (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : Space d), ∀ j, Bd q (volume.restrict K) (tr z (f j) - f j) ε := by
  filter_upwards [finite_shifts H hK Finset.univ he] with z hz
  have e : (∑ i, z i • EuclideanSpace.single i (1 : ℝ)) = z := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  rwa [e] at hz

lemma Bd.int_norm {ν : Measure (Space d)} [IsFiniteMeasure ν] {u : Space d → ℝ}
    (h : Bd q ν u C) (ht : q ≠ ⊤) :
    (∫ x, ‖u x‖ ∂ν) ≤ ν.real univ + C ^ q.toReal := by
  have h0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq.out)
  have h1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono ht hq.out
  have hi := h.mem.integrable_norm_rpow h0 ht
  have hnn : 0 ≤ ∫ x, ‖u x‖ ^ q.toReal ∂ν :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (u x)) _
  have hp := Real.rpow_le_rpow lpNorm_nonneg h.le (show 0 ≤ q.toReal from ENNReal.toReal_nonneg)
  rw [lpNorm_eq_integral_norm_rpow_toReal h0 ht h.mem.1, Real.rpow_inv_rpow hnn
    (exp_pos ht).ne'] at hp
  calc
    _ ≤ ∫ x, 1 + ‖u x‖ ^ q.toReal ∂ν := by
      apply integral_mono (h.mem.integrable hq.out).norm ((integrable_const _).add hi)
      intro x
      change ‖u x‖ ≤ 1 + ‖u x‖ ^ q.toReal
      rcases le_total ‖u x‖ 1 with hx | hx
      · exact hx.trans (le_add_of_nonneg_right (by positivity))
      · exact (Real.self_le_rpow_of_one_le hx h1).trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
      exact add_le_add le_rfl hp

structure Kernel (η : Space d → ℝ) : Prop where
  cont : Continuous η
  compact : HasCompactSupport η
  nn : ∀ x, 0 ≤ η x
  mass : (∫ x, η x) = 1

variable {η : Space d → ℝ}

lemma kernel_exists (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ η : Space d → ℝ, Kernel η ∧ support η ⊆ ball (0 : Space d) r := by
  let b : ContDiffBump (0 : Space d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.normed volume, ⟨b.continuous_normed, b.hasCompactSupport_normed,
    b.nonneg_normed, b.integral_normed⟩, ?_⟩
  exact (b.support_normed_eq (μ := volume)).subset

lemma Kernel.prob (h : Kernel η) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (η x)) := by
  constructor
  have hi := h.cont.integrable_of_hasCompactSupport (μ := volume) h.compact
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h.nn), h.mass, ENNReal.ofReal_one]

lemma Kernel.error (h : Kernel η) {u : Space d → ℝ} (hu : LocallyIntegrable u volume)
    {x : Space d} (hx : x ∈ K) :
    (∫ z, u (x + z) - u x ∂volume.withDensity (fun z => ENNReal.ofReal (η z))) =
      (∫ y in K + tsupport η, η (y - x) * u y) - u x := by
  have hi : Integrable (fun z => η z * u (x + z)) volume := by
    have ht : LocallyIntegrable (fun z => u (x + z)) volume := by
      simpa only [tr_eq, add_comm x] using local_tr hu x
    exact ht.integrable_smul_left_of_hasCompactSupport h.cont h.compact
  have hc : Integrable (fun z => η z * u x) volume :=
    (h.cont.integrable_of_hasCompactSupport h.compact).mul_const _
  have he : (∫ y in K + tsupport η, η (y - x) * u y) = ∫ z, η z * u (x + z) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_add_left_eq_self
      (fun y => η (y - x) * u y) x]
    · simp only [add_sub_cancel_left]
    · intro y hy
      have hn : y - x ∉ tsupport η := fun hmem =>
        hy ⟨x, hx, y - x, hmem, by abel⟩
      rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]
  rw [integral_withDensity_eq_integral_toReal_smul h.cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nn _), smul_eq_mul, mul_sub]
  rw [integral_sub hi hc, integral_mul_const, h.mass, one_mul, he]

lemma smooth_error (H : Family k q ρ f C) (hK : IsCompact K) (h : Kernel η)
    {ε : ℝ} (he : 0 < ε) (hb : ∀ z ∈ support η, ∀ j,
      Bd q (volume.restrict K) (tr z (f j) - f j) ε) (j : ℕ) :
    Bd q (volume.restrict K)
      ((fun x => ∫ y in K + tsupport η, η (y - x) * f j y) - f j) ε := by
  let τ : Measure (Space d) := volume.withDensity fun z => ENNReal.ofReal (η z)
  haveI : IsProbabilityMeasure τ := h.prob
  have hf := local_mem H.weights (H.bounded j).mem
  let F := fun (x z : Space d) => f j (x + z) - f j x
  have hm : AEStronglyMeasurable (uncurry F) ((volume.restrict K).prod τ) := by
    have h₁ := shifted_joint (μ := volume.restrict K) (τ := τ)
      Measure.absolutelyContinuous_restrict hf.aestronglyMeasurable measurable_id
    have h₂ : AEStronglyMeasurable (fun z : Space d × Space d => f j z.1)
        ((volume.restrict K).prod τ) :=
      hf.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h₁.sub h₂
  have ht : ∀ᵐ z ∂τ, Bd q (volume.restrict K) (fun x => F x z) ε := by
    apply (ae_withDensity_iff h.cont.measurable.ennreal_ofReal).mpr
    filter_upwards with z hz
    have hn : η z ≠ 0 := fun h0 => hz (by rw [h0, ENNReal.ofReal_zero])
    exact hb z hn j
  apply (avg_bd H.finite he.le F hm ht).congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact h.error hf hx

-- Quantitative uniform continuity on the enlarged integration set.
structure Equi (S : ℕ → Space d → ℝ) : Prop where
  bounded : ∀ x, ∃ B : ℝ, ∀ j, ‖S j x‖ ≤ B
  modulus : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ x y, dist x y < r → ∀ j, dist (S j x) (S j y) ≤ ε

lemma small_factor {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a * B ≤ ε := by
  refine ⟨ε / (B + 1), by positivity, ?_⟩
  calc
    _ ≤ ε / (B + 1) * (B + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

lemma int_est {L : Set (Space d)} {u w : Space d → ℝ} {A B : ℝ}
    (hi : IntegrableOn u L volume) (hb : (∫ y in L, ‖u y‖) ≤ B)
    (ha : 0 ≤ A) (hw : ∀ y, ‖w y‖ ≤ A) :
    ‖∫ y in L, w y * u y‖ ≤ A * B := by
  have hi' : Integrable u (volume.restrict L) := hi
  calc
    _ ≤ ∫ y in L, A * ‖u y‖ := by
      apply norm_integral_le_of_norm_le (hi'.norm.const_mul A)
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw y) (norm_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb ha

lemma smooth_equi (H : Family k q ρ f C) (h : Kernel η) {L : Set (Space d)}
    (hL : IsCompact L) :
    Equi (fun j x => ∫ y in L, η (y - x) * f j y) := by
  haveI : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.mpr hL.measure_ne_top
  obtain ⟨M, hM, hm⟩ := compact_bounds H.weights H.bounded hL
  let B := (volume.restrict L).real univ + M ^ q.toReal
  have hb (j) : (∫ y in L, ‖f j y‖) ≤ B := (hm j).int_norm H.finite
  have hi (j) : IntegrableOn (f j) L volume := (hm j).mem.integrable hq.out
  constructor
  · intro x
    obtain ⟨A, hA⟩ := h.compact.exists_bound_of_continuous h.cont
    have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    exact ⟨A * B, fun j => int_est (w := fun y => η (y - x)) (hi j) (hb j) ha fun _ => hA _⟩
  intro ε he
  have hB : 0 ≤ B := (integral_nonneg fun y => norm_nonneg (f 0 y)).trans (hb 0)
  obtain ⟨a, ha, hae⟩ := small_factor hB he
  obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuous_iff.mp
    (h.compact.uniformContinuous_of_continuous h.cont) a ha
  refine ⟨r, hr, ?_⟩
  intro x z hxz j
  have hi' (p : Space d) : IntegrableOn (fun y => η (y - p) * f j y) L volume := by
    have hc : Continuous (fun y => η (y - p)) := h.cont.comp (continuous_id.sub continuous_const)
    exact IntegrableOn.continuousOn_mul hc.continuousOn (hi j) hL
  rw [dist_eq_norm, ← integral_sub (hi' x) (hi' z)]
  simp_rw [← sub_mul]
  refine (int_est (w := fun y => η (y - x) - η (y - z)) (hi j) (hb j) ha.le ?_).trans hae
  intro y
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hr'
  rwa [dist_eq_norm, show y - x - (y - z) = z - x by abel, ← dist_eq_norm, dist_comm]

lemma approximate (H : Family k q ρ f C) (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ S : ℕ → Space d → ℝ, Equi S ∧
      ∀ j, Bd q (volume.restrict K) (S j - f j) ε := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp (translations H hK he)
  obtain ⟨η, h, hη⟩ := kernel_exists d hr
  have hc : IsCompact (tsupport η) := h.compact
  exact ⟨_, smooth_equi H h (hK.add hc), smooth_error H hK h he
    (fun z hz => hr' z (hη hz))⟩

-- The same ultrafilter works for every radius and every tolerance.
lemma scalar_pairs (U : Ultrafilter ℕ) (a : ℕ → ℝ) (hb : ∃ B, ∀ j, ‖a j‖ ≤ B)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in (U : Filter ℕ) ×ˢ (U : Filter ℕ), dist (a z.1) (a z.2) ≤ ε := by
  obtain ⟨B, hB⟩ := hb
  have hmem : closedBall (0 : ℝ) B ∈ U.map a := by
    change ∀ᶠ j in (U : Filter ℕ), a j ∈ closedBall (0 : ℝ) B
    filter_upwards with j
    simpa only [mem_closedBall, dist_zero_right] using hB j
  obtain ⟨l, _, hl⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hmem
  have ha : Tendsto a (U : Filter ℕ) (𝓝 l) := hl
  have hv : ∀ᶠ j in (U : Filter ℕ), dist (a j) l < ε / 2 :=
    ha.eventually (ball_mem_nhds l (half_pos he))
  filter_upwards [hv.prod_mk hv] with z hz
  exact (dist_triangle_right _ _ l).trans (by linarith [hz.1, hz.2])

lemma Equi.pairs {S : ℕ → Space d → ℝ} (h : Equi S) (hK : IsCompact K)
    (U : Ultrafilter ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in (U : Filter ℕ) ×ˢ (U : Filter ℕ),
      ∀ x ∈ K, dist (S z.1 x) (S z.2 x) ≤ ε := by
  classical
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨r, hr, hm⟩ := h.modulus _ he'
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover (fun x => ball x r) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  have H : ∀ᶠ z in (U : Filter ℕ) ×ˢ (U : Filter ℕ),
      ∀ y ∈ I, dist (S z.1 y) (S z.2 y) ≤ ε / 3 :=
    (eventually_all_finset I).mpr fun y _ => scalar_pairs U (fun j => S j y) (h.bounded y) he'
  filter_upwards [H] with z hz
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hI hx)
  have h₁ := hm x y hxy z.1
  have h₂ := hm y x (by rw [dist_comm]; exact hxy) z.2
  exact (dist_triangle4 _ (S z.1 y) (S z.2 y) _).trans (by linarith [hz y hy])

lemma bd_uniform {ν : Measure (Space d)} [IsFiniteMeasure ν] {u : Space d → ℝ}
    (hu : AEStronglyMeasurable u ν) {a : ℝ} (ha : 0 ≤ a) (hb : ∀ᵐ x ∂ν, ‖u x‖ ≤ a) :
    Bd q ν u (a * ν.real univ ^ q.toReal⁻¹) := by
  refine bd_of_en hu (mul_nonneg ha (Real.rpow_nonneg measureReal_nonneg _)) ?_
  rw [ENNReal.ofReal_mul ha, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg
    (inv_nonneg.mpr ENNReal.toReal_nonneg), measureReal_def, ENNReal.ofReal_toReal
    (measure_ne_top ν univ), mul_comm]
  exact eLpNorm_le_of_ae_bound hb

lemma local_pairs (H : Family k q ρ f C) (hK : IsCompact K)
    (U : Ultrafilter ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in (U : Filter ℕ) ×ˢ (U : Filter ℕ),
      Bd q (volume.restrict K) (f z.1 - f z.2) ε := by
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨S, hs, herr⟩ := approximate H hK he'
  obtain ⟨_, _, hb⟩ := compact_bounds H.weights H.bounded hK
  have hm (j) : MemLp (S j) q (volume.restrict K) := by
    simpa only [sub_add_cancel] using (herr j).mem.add (hb j).mem
  obtain ⟨a, ha, hsmall⟩ := small_factor
    (Real.rpow_nonneg (measureReal_nonneg (μ := volume.restrict K) (s := univ)) q.toReal⁻¹) he'
  filter_upwards [hs.pairs hK U ha] with z hz
  have hu : ∀ᵐ x ∂volume.restrict K, ‖(S z.1 - S z.2) x‖ ≤ a := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Pi.sub_apply, ← dist_eq_norm]
    exact hz x hx
  have hb' := (bd_uniform (q := q) ((hm z.1).sub (hm z.2)).1 ha.le hu).mono hsmall
  have h := (hb'.sub (herr z.1)).add (herr z.2)
  have e : S z.1 - S z.2 - (S z.1 - f z.1) + (S z.2 - f z.2) = f z.1 - f z.2 := by abel
  rw [e] at h
  exact h.mono (by linarith)

lemma compact_pairs (H : Family k q ρ f C) (hK : IsCompact K)
    (U : Ultrafilter ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in (U : Filter ℕ) ×ˢ (U : Filter ℕ),
      Bd q ((productDensity ρ).restrict K) (f z.1 - f z.2) ε := by
  obtain ⟨M, hM, hm⟩ := compact_rev H.weights hK
  obtain ⟨a, ha, hsmall⟩ := small_factor (Real.rpow_nonneg hM.le q.toReal⁻¹) he
  filter_upwards [local_pairs H hK U ha] with z hz
  exact (hz.dom hM.le hm).mono (by rwa [mul_comm])

end Inward433042

namespace Inward433042

variable {d k : ℕ} {q : ℝ≥0∞} {ρ : Fin d → ℝ → ℝ} {f : ℕ → Space d → ℝ} {C : ℝ}

lemma inward_ray (h : ∀ i, Weight (ρ i)) (hf : ∀ j, Bd q (productDensity ρ) (f j) C)
    (i : Fin d) {b : ℝ} (hb : b = 1 ∨ b = -1) :
    Ray q ((productDensity ρ).restrict {x | 0 ≤ b * x i}) ((-b) • EuclideanSpace.single i 1) f := by
  intro L _
  obtain ⟨M, hM, H⟩ := (h i).inward L
  refine ⟨M ^ q.toReal⁻¹ * C, mul_nonneg (Real.rpow_nonneg hM.le _) (hf 0).nonneg, ?_⟩
  intro j s hs
  exact axis_bound h i hb hM.le (fun z hz => H z hz s hs) (hf j)

variable [hq : Fact (1 ≤ q)]

-- A single strictly inward step suffices on each tail.
set_option maxHeartbeats 800000 in
lemma half_tail (H : Family k q ρ f C) (i : Fin d) {b : ℝ} (hb : b = 1 ∨ b = -1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ j,
      Bd q ((productDensity ρ).restrict {x | R ≤ b * x i}) (f j) ε := by
  haveI : SFinite (productDensity ρ) := by unfold productDensity; infer_instance
  obtain ⟨w, hw, hbw⟩ := H.signed i hb
  have hac : (productDensity ρ).restrict {x | 0 ≤ b * x i} ≪ volume :=
    Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)
  have hsmall := first_small hac H.finite H.order hw (inward_ray H.weights H.bounded i hb)
    (inward_ray H.weights hbw i hb) (half_pos he)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hsmall
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have hd := hr' (y := t) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    exact half_lt_self hr) ht.le
  obtain ⟨a, ha, haC⟩ := small_factor (H.bounded 0).nonneg (half_pos he)
  have hδ : 0 < a ^ q.toReal := Real.rpow_pos_of_pos ha _
  obtain ⟨R, hR, htail⟩ := (H.weights i).tail (B := t) ht hδ
  refine ⟨R, hR, fun j => ?_⟩
  have hshift := axis_bound H.weights i hb hδ.le (R := R) (s := t)
    (fun z hz => htail z hz t ⟨le_rfl, le_rfl⟩) (H.bounded j)
  rw [Real.rpow_rpow_inv ha.le (exp_pos H.finite).ne'] at hshift
  have hsub : {x : Space d | R ≤ b * x i} ⊆ {x | 0 ≤ b * x i} :=
    fun _ hx => hR.le.trans hx
  have herr := (hd j).shrink (Measure.restrict_mono_set _ hsub)
  have hsum := (hshift.mono haC).sub herr
  rw [sub_sub_cancel] at hsum
  exact hsum.mono (by linarith)

lemma tail_cover (H : Family k q ρ f C) (I : Finset (Fin d)) {ε : ℝ} (he : 0 < ε) :
    ∃ (R : ℝ) (S : Set (Space d)), MeasurableSet S ∧
      (∀ x ∉ S, ∀ i ∈ I, |x i| ≤ R) ∧
      ∀ j, Bd q ((productDensity ρ).restrict S) (f j) ε := by
  induction I using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0, ∅, MeasurableSet.empty, by simp, fun j => ?_⟩
    rw [← bd_indicator MeasurableSet.empty, Set.indicator_empty]
    exact (bd_zero _ _).mono he.le
  | @insert i I _ ih =>
    have he' : 0 < ε / 3 := by positivity
    obtain ⟨R, S, hS, hx, hj⟩ := ih he'
    obtain ⟨A, _, hA⟩ := half_tail H i (b := 1) (Or.inl rfl) he'
    obtain ⟨B, _, hB⟩ := half_tail H i (b := -1) (Or.inr rfl) he'
    let U := {x : Space d | A ≤ 1 * x i}
    let V := {x : Space d | B ≤ -1 * x i}
    have hU : MeasurableSet U := measurableSet_le measurable_const (by fun_prop)
    have hV : MeasurableSet V := measurableSet_le measurable_const (by fun_prop)
    refine ⟨max R (max A B), S ∪ (U ∪ V), hS.union (hU.union hV), ?_, ?_⟩
    · intro x h j hj'
      rcases Finset.mem_insert.mp hj' with hji | hmem
      · subst j
        have h₁ : ¬ A ≤ 1 * x i := fun ha => h (Or.inr (Or.inl ha))
        have h₂ : ¬ B ≤ -1 * x i := fun hb => h (Or.inr (Or.inr hb))
        have ha := (le_max_left A B).trans (le_max_right R _)
        have hb := (le_max_right A B).trans (le_max_right R _)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact (hx x (fun hs => h (Or.inl hs)) j hmem).trans (le_max_left _ _)
    · intro j
      exact ((hj j).union ((hA j).union (hB j) hU hV) hS (hU.union hV)).mono (by linarith)

lemma tight (H : Family k q ρ f C) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set (Space d), IsCompact K ∧
      ∀ j, Bd q ((productDensity ρ).restrict Kᶜ) (f j) ε := by
  obtain ⟨R, S, _, hR, hb⟩ := tail_cover H Finset.univ he
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let r := ∑ _i : Fin d, R
  refine ⟨closedBall 0 r, isCompact_closedBall _ _, ?_⟩
  have h : (closedBall (0 : Space d) r)ᶜ ⊆ S := by
    intro x hx
    by_contra hs
    apply hx
    rw [mem_closedBall, dist_zero_right]
    calc
      _ = ‖∑ i, e.repr x i • e i‖ := congrArg norm (e.sum_repr x).symm
      _ ≤ ∑ i, ‖e.repr x i • e i‖ := norm_sum_le _ _
      _ ≤ r := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, e.norm_eq_one i, mul_one, Real.norm_eq_abs]
        exact hR x hs i hi
  exact fun j => (hb j).shrink (Measure.restrict_mono_set _ h)

lemma global_pairs (H : Family k q ρ f C) (U : Ultrafilter ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in (U : Filter ℕ) ×ˢ (U : Filter ℕ),
      lpNorm (f z.1 - f z.2) q (productDensity ρ) < ε := by
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨K, hK, ht⟩ := tight H he'
  filter_upwards [compact_pairs H hK U he'] with z hz
  have h := hz.union ((ht z.1).sub (ht z.2)) hK.measurableSet hK.measurableSet.compl
  rw [union_compl_self, Measure.restrict_univ] at h
  exact h.le.trans_lt (by linarith)

lemma Family.extract (H : Family k q ρ f C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      lpNorm (f (σ i) - f (σ j)) q (productDensity ρ) < ε := by
  let F : ℕ → Lp ℝ q (productDensity ρ) := fun j => (H.bounded j).mem.toLp (f j)
  have hdist (i j) : dist (F i) (F j) = lpNorm (f i - f j) q (productDensity ρ) := by
    unfold F
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
      toReal_eLpNorm ((H.bounded i).mem.sub (H.bounded j).mem).1]
  obtain ⟨U, hU⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have hc : Cauchy (Filter.map F (U : Filter ℕ)) := by
    apply cauchy_map_iff'.mpr
    apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
    intro ε he
    filter_upwards [global_pairs H U he] with z hz
    change dist (F z.1) (F z.2) < ε
    rwa [hdist]
  obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.mp hc
  obtain ⟨σ, hσ, hs⟩ := (hl.mapClusterPt.mono hU).tendsto_subseq
  refine ⟨σ, hσ, fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq ε he
  refine ⟨N, fun i j hi hj => ?_⟩
  rw [← hdist]
  exact hN i hi j hj

end Inward433042

open Inward433042

theorem OMA.solution : type_of% @OMA.S_mo_433042.main := by
  intro d k p _ hk hp ρ hρ
  dsimp only
  intro f g hf hb
  obtain ⟨C, hC⟩ := hb
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hw (i : Fin d) : Weight (ρ i) :=
    ⟨(hρ i).1, (hρ i).2.1, (hρ i).2.2.1, (hρ i).2.2.2.2.2⟩
  have H : Family k (ENNReal.ofReal p) ρ f C := by
    refine ⟨hk, ENNReal.ofReal_ne_top, hw, fun j => ⟨(hf j).1, (hC j).1⟩, ?_⟩
    intro i
    let a : Fin k → Fin d := fun _ => i
    refine ⟨fun j => g j a, fun j => ?_⟩
    have hg := (hf j).2 a
    exact ⟨⟨local_mem hw (hf j).1, local_mem hw hg.1, hg.2⟩, ⟨hg.1, (hC j).2 a⟩⟩
  exact H.extract
