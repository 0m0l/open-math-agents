import OMAStatements.S_mo_471534
import Mathlib

/-!
# Very weak solutions with second derivative data

Problem by Tian LAN, https://mathoverflow.net/questions/471534 (CC BY-SA).
Lean statement by @Toolbloxindex. See also the transposition suggestion
by @JJYYY-JJY on the mo-471534 desk, note 1631475.

For q conjugate to p, we prove the adjoint Hessian estimate directly on
compactly supported smooth tests. The constant-coefficient step uses a
two-variable Bellman inequality and a supremum over finite sequences of
translation averages. For rough coefficients we localize in the space of
matrix values. The resulting error is removed using the critical Sobolev
embedding, a bounded arctangent test and truncation of coefficient gradients.

The last step is Hahn–Banach and real L^q duality. The proof yields a bound
on the entire ball, with one constant for all index pairs, in global_existence.
-/

/-! ## Real duality on a finite measure space and transposition -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real BigOperators symmDiff
noncomputable section
namespace Elliptic471534
open OMA.S_mo_471534

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- On a finite measure space, evaluating a functional on indicators defines a
countably additive signed measure. Prove additivity in the norm of L^q first. -/
lemma sum_indicators (hq : q ≠ ∞) (s : ℕ → Set X)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => indicatorConstLp (μ := μ) q (hs i) (measure_ne_top μ _) (1 : ℝ))
      (indicatorConstLp q (MeasurableSet.iUnion hs) (measure_ne_top μ _) (1 : ℝ)) := by
  let b : Finset ℕ → Set X := fun t => ⋃ i ∈ t, s i
  have mb : ∀ t, MeasurableSet (b t) := fun t => t.measurableSet_biUnion (fun i _ => hs i)
  have sb : ∀ t, b t ⊆ ⋃ i, s i := fun t => iUnion₂_subset fun i _ => subset_iUnion s i
  have add (t : Finset ℕ) :
      ∑ i ∈ t, indicatorConstLp q (hs i) (measure_ne_top μ _) (1 : ℝ) =
      indicatorConstLp q (mb t) (measure_ne_top μ _) (1 : ℝ) := by
    induction t using Finset.induction_on with
    | empty => simp [b, indicatorConstLp]
    | @insert i t hi ih =>
      have d : Disjoint (s i) (b t) := by
        refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
        exact hd (by rintro rfl; contradiction)
      rw [Finset.sum_insert hi, ih, ← indicatorConstLp_disjoint_union (hs i) (mb t)
        (measure_ne_top μ _) (measure_ne_top μ _) d]
      have eq : b (insert i t) = s i ∪ b t := by simp [b]
      simp only [indicatorConstLp, eq]
  let e := fun t => (⋃ i, s i) \ b t
  have hem : ∀ t, NullMeasurableSet (e t) μ := fun t =>
    ((MeasurableSet.iUnion hs).diff (mb t)).nullMeasurableSet
  have em : Antitone e := by
    intro t u htu x hx
    exact ⟨hx.1, fun hx' => hx.2 (iUnion₂_mono' (fun i hi => ⟨i, htu hi, Subset.rfl⟩) hx')⟩
  have ez : (⋂ t, e t) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx ∅).1
    exact (mem_iInter.mp hx {i}).2 (mem_iUnion₂.mpr ⟨i, by simp, hi⟩)
  have ht := tendsto_measure_iInter_atTop hem em ⟨∅, measure_ne_top μ _⟩
  rw [ez, measure_empty] at ht
  change Tendsto (fun t : Finset ℕ => ∑ i ∈ t, _) atTop _
  simp_rw [add]
  apply tendsto_indicatorConstLp_set hq
  simpa only [fun t => symmDiff_of_le (sb t), Function.comp_def, e] using ht

open scoped Classical in
def signed (hq : q ≠ ∞) (T : Lp ℝ q μ →L[ℝ] ℝ) : SignedMeasure X where
  measureOf' s := if hs : MeasurableSet s then
    T (indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ)) else 0
  empty' := by simp
  not_measurable' := by intro s hs; simp [hs]
  m_iUnion' := by
    intro s hs hd
    simp only [dif_pos (MeasurableSet.iUnion hs)]
    convert! (sum_indicators hq (μ := μ) s hs hd).mapL T using 1
    funext i
    exact dif_pos (hs i)

lemma signed_apply (hq : q ≠ ∞) (T : Lp ℝ q μ →L[ℝ] ℝ) {s : Set X} (hs : MeasurableSet s) :
    signed hq T s = T (indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ)) := by
  classical
  exact dif_pos hs

lemma indicators_density (hq : q ≠ ∞) (T : Lp ℝ q μ →L[ℝ] ℝ) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ s : Set X, ∀ hs : MeasurableSet s,
        T (indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ)) = ∫ x in s, g x ∂μ := by
  have ac : signed hq T ≪ᵥ μ.toENNRealVectorMeasure := by
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro s hs hz
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hz
    rw [signed_apply hq T hs]
    have zero : indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ) = 0 := by
      rw [← norm_eq_zero, norm_indicatorConstLp (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq]
      simp [hz, measureReal_def]
      exact Real.zero_rpow (inv_ne_zero (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq).ne')
    rw [zero, map_zero]
  let v := signed hq T
  refine ⟨v.rnDeriv μ, v.measurable_rnDeriv μ, v.integrable_rnDeriv μ, ?_⟩
  intro s hs
  rw [← signed_apply hq T hs, ← withDensityᵥ_apply (v.integrable_rnDeriv μ) hs,
    v.withDensityᵥ_rnDeriv_eq μ ac]

end Elliptic471534
end

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real BigOperators symmDiff
noncomputable section
namespace Elliptic471534
open OMA.S_mo_471534

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Restricting the density to a bounded level set makes it a valid L^p
multiplier. Equality on indicators then extends by density. -/
def cut {s : Set X} (hs : MeasurableSet s) : Lp ℝ q μ →L[ℝ] Lp ℝ q μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ q q
    (indicatorConstLp ∞ hs (measure_ne_top μ _) (1 : ℝ))

lemma cut_ae {s : Set X} (hs : MeasurableSet s) {v : X → ℝ} (hv : MemLp v q μ) :
    (cut hs (hv.toLp v) : X → ℝ) =ᵐ[μ] s.indicator v := by
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := q)
    (indicatorConstLp ∞ hs (measure_ne_top μ _) (1 : ℝ)) (hv.toLp v)).trans ?_
  filter_upwards [hv.coeFn_toLp, (indicatorConstLp_coeFn (p := ∞) (hs := hs)
    (hμs := measure_ne_top μ _) (c := (1 : ℝ)))] with x hx he
  change indicatorConstLp ∞ hs (measure_ne_top μ _) (1 : ℝ) x * (hv.toLp v) x = _
  rw [he, hx]
  by_cases h : x ∈ s <;> simp [h]

lemma lp_ind_ext (hq : q ≠ ∞) (T U : Lp ℝ q μ →L[ℝ] ℝ)
    (h : ∀ s : Set X, ∀ hs : MeasurableSet s,
      T (indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ)) =
      U (indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ))) : T = U := by
  apply ContinuousLinearMap.ext
  refine Lp.induction hq (fun v => T v = U v) ?_ ?_ (isClosed_eq T.continuous U.continuous)
  · intro c s hs hμ
    have eq : indicatorConstLp q hs hμ.ne c =
        c • indicatorConstLp q hs hμ.ne (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμ.ne) (c := c),
        Lp.coeFn_smul c (indicatorConstLp q hs hμ.ne (1 : ℝ)),
        indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμ.ne) (c := (1 : ℝ))] with x hx hy hz
      rw [hx, hy, Pi.smul_apply, hz]
      by_cases hxs : x ∈ s <;> simp [hxs]
    simp only [Lp.simpleFunc.coe_indicatorConst, eq, map_smul, h s hs]
  · intro f g hf hg _ h1 h2
    rw [map_add, map_add, h1, h2]

lemma restricted_pair (hq : q ≠ ∞) (T : Lp ℝ q μ →L[ℝ] ℝ)
    {g : X → ℝ} (ht : ∀ s : Set X, ∀ hs : MeasurableSet s,
      T (indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ)) = ∫ x in s, g x ∂μ)
    {s : Set X} (hs : MeasurableSet s) (hg : MemLp (s.indicator g) p μ)
    {v : X → ℝ} (hv : MemLp v q μ) :
    T (cut hs (hv.toLp v)) = ∫ x, s.indicator g x * v x ∂μ := by
  let U := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hg.toLp _)
  have ev (w : X → ℝ) (hw : MemLp w q μ) :
      U (hw.toLp w) = ∫ x, s.indicator g x * w x ∂μ := by
    unfold U
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hw.coeFn_toLp] with x hx hy
    rw [hx, hy]
    rfl
  have eq : T.comp (cut hs) = U := by
    apply lp_ind_ext hq
    intro b hb
    let hb' := memLp_indicator_const (μ := μ) q hb (1 : ℝ) (Or.inr (measure_ne_top μ _))
    have I : cut hs (hb'.toLp _) =
        indicatorConstLp q (hs.inter hb) (measure_ne_top μ _) (1 : ℝ) := by
      apply Lp.ext
      exact (cut_ae hs hb').trans (by
        rw [Set.indicator_indicator]
        exact indicatorConstLp_coeFn.symm)
    change T (cut hs (hb'.toLp _)) = U (hb'.toLp _)
    rw [I, ht, ev]
    rw [← integral_indicator (hs.inter hb)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ b <;> simp [h1, h2]
  change T.comp (cut hs) (hv.toLp v) = _
  rw [eq, ev]

/-- The signed power attaining equality in Hölder on each truncation. -/
def extremizer (a : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then -‖x‖ ^ (a - 1) else ‖x‖ ^ (a - 1)

lemma extremizer_norm (a x : ℝ) : ‖extremizer a x‖ = ‖x‖ ^ (a - 1) := by
  have h : 0 ≤ ‖x‖ ^ (a - 1) := by positivity
  unfold extremizer
  split <;> simp only [norm_neg, Real.norm_of_nonneg h]

lemma extremizer_mul {a : ℝ} (ha : 1 < a) (x : ℝ) :
    x * extremizer a x = ‖x‖ ^ a := by
  have h := Real.rpow_add_one' (norm_nonneg x) (y := a - 1) (by linarith)
  rw [sub_add_cancel] at h
  rw [h]
  by_cases h0 : x < 0
  · simp [extremizer, h0, Real.norm_eq_abs, abs_of_neg h0, mul_comm]
  · simp [extremizer, h0, Real.norm_eq_abs, abs_of_nonneg (le_of_not_gt h0), mul_comm]

omit [IsFiniteMeasure μ] in
lemma dual_norm_bound (hp : p ≠ ∞) (hq : q ≠ ∞) {w : X → ℝ}
    (hw : MemLp w p μ) (mw : Measurable w) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ v : X → ℝ, ∀ hv : MemLp v q μ,
      (∫ x, w x * v x ∂μ) ≤ C * ‖hv.toLp v‖) :
    eLpNorm w p μ ≤ ENNReal.ofReal C := by
  have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  let v := fun x => extremizer p.toReal (w x)
  have hm : Measurable v := by
    unfold v extremizer
    exact Measurable.ite (measurableSet_lt mw measurable_const)
      ((mw.norm.pow_const _).neg) (mw.norm.pow_const _)
  have he : ∀ x, ‖v x‖ ^ q.toReal = ‖w x‖ ^ p.toReal := by
    intro x
    unfold v
    rw [extremizer_norm, ← Real.rpow_mul (norm_nonneg _),
      h.sub_one_mul_conj]
  have hv : MemLp v q μ := by
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable hq0 hq).mp
    simp_rw [he]
    exact hw.integrable_norm_rpow hp0 hp
  let I := ∫ x, ‖w x‖ ^ p.toReal ∂μ
  have hi : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hvn : ‖hv.toLp v‖ = I ^ q.toReal⁻¹ := by
    rw [Lp.norm_toLp, toReal_eLpNorm hv.1, lpNorm_eq_integral_norm_rpow_toReal hq0 hq hv.1]
    simp_rw [he]
    rfl
  have hI := bound v hv
  rw [hvn] at hI
  simp only [v, extremizer_mul h.lt] at hI
  rw [hw.eLpNorm_eq_integral_rpow_norm hp0 hp]
  apply ENNReal.ofReal_le_ofReal
  change I ^ p.toReal⁻¹ ≤ C
  rcases hi.eq_or_lt with hz | hz
  · rw [← hz, Real.zero_rpow h.inv_ne_zero]
    exact hc
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz q.toReal⁻¹)
  rw [← Real.rpow_add hz, h.inv_add_inv_eq_one, Real.rpow_one]
  exact hI

lemma cut_norm_le {s : Set X} (hs : MeasurableSet s) {v : X → ℝ} (hv : MemLp v q μ) :
    ‖cut hs (hv.toLp v)‖ ≤ ‖hv.toLp v‖ := by
  rw [Lp.norm_def, Lp.norm_toLp, eLpNorm_congr_ae (cut_ae hs hv)]
  apply ENNReal.toReal_mono hv.2.ne
  apply eLpNorm_mono
  intro x
  by_cases hh : x ∈ s <;> simp [hh]

/-- Real L^q duality for a finite measure, with the bound on the density. -/
theorem represent (hp : p ≠ ∞) (hq : q ≠ ∞) (T : Lp ℝ q μ →L[ℝ] ℝ) :
    ∃ g : X → ℝ, MemLp g p μ ∧ eLpNorm g p μ ≤ ENNReal.ofReal ‖T‖ ∧
      ∀ v : X → ℝ, ∀ hv : MemLp v q μ, T (hv.toLp v) = ∫ x, g x * v x ∂μ := by
  obtain ⟨g, mg, _, ht⟩ := indicators_density hq T
  let s := fun n : ℕ => {x | ‖g x‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le mg.norm measurable_const
  have hu (n : ℕ) : MemLp ((s n).indicator g) p μ := by
    apply MemLp.of_bound (mg.indicator (hs n)).aestronglyMeasurable (n : ℝ)
    refine Eventually.of_forall fun x => ?_
    by_cases h : x ∈ s n
    · rw [indicator_of_mem h]
      exact h
    · simp [h]
  have bd (n : ℕ) : eLpNorm ((s n).indicator g) p μ ≤ ENNReal.ofReal ‖T‖ := by
    apply dual_norm_bound (q := q) hp hq (hu n) (mg.indicator (hs n)) (norm_nonneg T)
    intro v hv
    rw [← restricted_pair hq T ht (hs n) (hu n) hv]
    exact (le_abs_self _).trans ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (cut_norm_le (hs n) hv) (norm_nonneg T)))
  have B : eLpNorm g p μ ≤ ENNReal.ofReal ‖T‖ := by
    apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall bd) (fun n => (hu n).1)
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt ‖g x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (indicator_of_mem (show x ∈ s n from hN.le.trans (Nat.cast_le.mpr hn)) g).symm
  have hg : MemLp g p μ := ⟨mg.aestronglyMeasurable, B.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨g, hg, B, ?_⟩
  intro v hv
  have ce : cut MeasurableSet.univ (hv.toLp v) = hv.toLp v := by
    apply Lp.ext
    simpa using (cut_ae MeasurableSet.univ hv).trans (by simpa using hv.coeFn_toLp.symm)
  have hg' : MemLp ((Set.univ : Set X).indicator g) p μ := by simpa using hg
  simpa only [ce, indicator_univ] using restricted_pair hq T ht MeasurableSet.univ hg' hv

/-- Quantitative Hahn–Banach factorization on the range of a test operator. -/
lemma extend_range {V Y : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : V →ₗ[ℝ] Y) (b : V →ₗ[ℝ] ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ v, ‖b v‖ ≤ C * ‖A v‖) :
    ∃ T : Y →L[ℝ] ℝ, ‖T‖ ≤ C ∧ ∀ v, T (A v) = b v := by
  obtain ⟨i, hi⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hi' (y : LinearMap.range A) : A (i y) = (y : Y) :=
    congrArg Subtype.val (show A.rangeRestrict (i y) = y from LinearMap.congr_fun hi y)
  have hbi (y : LinearMap.range A) : ‖b.comp i y‖ ≤ C * ‖y‖ := by
    simpa only [LinearMap.comp_apply, hi', Submodule.coe_norm] using hb (i y)
  let S := (b.comp i).mkContinuous C hbi
  obtain ⟨T, hT, hnorm⟩ := exists_extension_norm_eq (LinearMap.range A) S
  refine ⟨T, hnorm.trans_le (S.opNorm_le_bound hc hbi), ?_⟩
  intro v
  let y := A.rangeRestrict v
  change T (y : Y) = b v
  rw [hT y]
  change b (i y) = b v
  have h := hb (i y - v)
  rw [map_sub, map_sub, hi', show (y : Y) = A v from rfl, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- If the desired derivative is bounded by the adjoint in L^q on test
functions, transposition gives the solution in L^p, without a boundary trace. -/
theorem transpose_norm {V : Type} [AddCommGroup V] [Module ℝ V]
    (hp : p ≠ ∞) (hq : q ≠ ∞)
    (A D : V →ₗ[ℝ] (X → ℝ)) (ha : ∀ v, MemLp (A v) q μ) (hd : ∀ v, MemLp (D v) q μ)
    {C : ℝ} (hc : 0 ≤ C) (estimate : ∀ v, lpNorm (D v) q μ ≤ C * lpNorm (A v) q μ)
    {f : X → ℝ} (hf : MemLp f p μ) :
    ∃ u : X → ℝ, MemLp u p μ ∧
      lpNorm u p μ ≤ (‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q‖ * C) * lpNorm f p μ ∧
      ∀ v,
      (∫ x, u x * A v x ∂μ) = ∫ x, f x * D v x ∂μ := by
  let lift := fun (J : V →ₗ[ℝ] (X → ℝ)) (hj : ∀ v, MemLp (J v) q μ) =>
    (show V →ₗ[ℝ] Lp ℝ q μ from {
      toFun := fun v => (hj v).toLp (J v)
      map_add' := by
        intro v w
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        rw [map_add]
      map_smul' := by
        intro c v
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        rw [map_smul]
    })
  let F := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hf.toLp f)
  have est (v : V) :
      ‖(F.toLinearMap.comp (lift D hd)) v‖ ≤ (‖F‖ * C) * ‖lift A ha v‖ := by
    rw [mul_assoc]
    refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg F))
    change ‖(hd v).toLp _‖ ≤ C * ‖(ha v).toLp _‖
    rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm (hd v).1, toReal_eLpNorm (ha v).1]
    exact estimate v
  obtain ⟨T, hTn, hT⟩ := extend_range (lift A ha) (F.toLinearMap.comp (lift D hd))
    (mul_nonneg (norm_nonneg _) hc) est
  obtain ⟨u, hu, hub, ht⟩ := represent hp hq T
  refine ⟨u,hu,?_,fun v => ?_⟩
  · have h1 : lpNorm u p μ ≤ ‖T‖ := by
      rw [← toReal_eLpNorm hu.1]
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
    have h2 := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q).le_opNorm (hf.toLp f)
    rw [Lp.norm_toLp,toReal_eLpNorm hf.1] at h2
    exact (h1.trans hTn).trans ((mul_le_mul_of_nonneg_right h2 hc).trans_eq (by ring))
  rw [← ht _ (ha v)]
  refine (hT v).trans ?_
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hf.toLp f) ((hd v).toLp _) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (hd v).coeFn_toLp] with x hx hy
  rw [hx, hy]
  rfl

end Elliptic471534
end

/-! ## Test functions, the formal adjoint and Sobolev estimates -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real BigOperators symmDiff
noncomputable section
namespace Elliptic471534
open OMA.S_mo_471534

variable {n : ℕ}

abbrev Tests (n : ℕ) := TestFunction (unitBall n) ℝ ⊤
abbrev Coeff (n : ℕ) := Fin n → Fin n → Space n → ℝ
abbrev ballVol (n : ℕ) : Measure (Space n) := volume.restrict (unitBall n : Set (Space n))

lemma finite_ball (n : ℕ) : IsFiniteMeasure (ballVol n) := by
  apply isFiniteMeasure_restrict.mpr
  exact measure_ball_ne_top

def part (i : Fin n) : Tests n →L[ℝ] Tests n :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)

lemma part_eq (i : Fin n) (φ : Tests n) :
    ⇑(part i φ) = coordinateDerivative i φ := by
  funext x
  rw [part, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ le_top]
  rfl

def second (k l : Fin n) : Tests n →ₗ[ℝ] (Space n → ℝ) where
  toFun φ := part k (part l φ)
  map_add' φ ψ := by rw [map_add, map_add]; rfl
  map_smul' c φ := by rw [map_smul, map_smul]; rfl

lemma second_eq (k l : Fin n) (φ : Tests n) :
    second k l φ = coordinateDerivative k (coordinateDerivative l φ) := by
  change ⇑(part k (part l φ)) = _
  rw [part_eq, part_eq]

def formalAdj {a : Coeff n} (ha : IsBoundedSobolev a) : Tests n →ₗ[ℝ] (Space n → ℝ) where
  toFun := adjoint a ha
  map_add' := by
    intro φ ψ
    funext x
    simp only [Pi.add_apply, adjoint, ← part_eq]
    simp only [map_add, Pi.add_apply, FunLike.coe_add]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_smul' := by
    intro c φ
    funext x
    simp only [Pi.smul_apply, adjoint, ← part_eq]
    simp only [map_smul, Pi.smul_apply,
      FunLike.coe_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma adj_mem {a : Coeff n} (ha : IsBoundedSobolev a) {q : ℝ≥0∞}
    (hq : q ≤ n) (φ : Tests n) : MemLp (formalAdj ha φ) q (ballVol n) := by
  have := finite_ball n
  change MemLp (adjoint a ha φ) q (ballVol n)
  unfold adjoint
  simp only [← part_eq]
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  have h1 := ((Classical.choose_spec (ha i j).2.2 j).1.mono_exponent hq)
  have h2 : MemLp (a i j) q (ballVol n) := (ha i j).1.mono_exponent le_top
  exact ((part i φ).memLp_top.mul' h1).add ((part j (part i φ)).memLp_top.mul' h2)

lemma second_mem (k l : Fin n) (q : ℝ≥0∞) (φ : Tests n) :
    MemLp (second k l φ) q (ballVol n) := by
  have := finite_ball n
  exact (part k (part l φ)).memLp_top.mono_exponent le_top

lemma exponents (hn : 2 ≤ n) {p : ℝ} (hp : (n : ℝ) / (n - 1 : ℝ) < p) :
    1 < p ∧ Real.conjExponent p < (n : ℝ) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hn0] at hp
  have hp1 : 1 < p := by nlinarith
  refine ⟨hp1, ?_⟩
  rw [Real.conjExponent, div_lt_iff₀ (by linarith : 0 < p - 1)]
  nlinarith

def adjSize {a : Coeff n} (ha : IsBoundedSobolev a) (q : ℝ) (u : Tests n) :=
  lpNorm (formalAdj ha u) (ENNReal.ofReal q) (ballVol n)

/-- Products remain admissible test functions. -/
def tprod (u v : Tests n) : Tests n :=
  ⟨⇑u * ⇑v, u.contDiff.mul v.contDiff, u.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans u.tsupport_subset⟩

lemma product_diff (u v : Tests n) (i : Fin n) (x : Space n) :
    coordinateDerivative i (tprod u v) x =
      part i u x * v x + u x * part i v x := by
  have hu := u.contDiff.differentiable (by simp) x
  have hv := v.contDiff.differentiable (by simp) x
  rw [part_eq, part_eq]
  unfold coordinateDerivative
  change fderiv ℝ (⇑u * ⇑v) x _ = _
  rw [fderiv_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma two_diff (u : Tests n) (i j : Fin n) : part i (part j u) = part j (part i u) := by
  ext x
  let e := fun k : Fin n => (EuclideanSpace.single k (1 : ℝ) : Space n)
  have h : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (u.contDiff.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
  have calcD (r s : Fin n) : part r (part s u) x =
      fderiv ℝ (fderiv ℝ u) x (e r) (e s) := by
    rw [part_eq, part_eq]
    change fderiv ℝ (fun z => fderiv ℝ u z ((fun _ : Space n => e s) z)) x (e r) = _
    rw [fderiv_clm_apply h (differentiableAt_const _)]
    simp
  rw [calcD, calcD]
  exact u.contDiff.contDiffAt.isSymmSndFDerivAt (by simp; decide) _ _

def da {a : Coeff n} (ha : IsBoundedSobolev a) (i j r : Fin n) :=
  Classical.choose (ha i j).2.2 r

lemma da_spec {a : Coeff n} (ha : IsBoundedSobolev a) (i j : Fin n) :
    IsSobolevGradient (a i j) (da ha i j) :=
  Classical.choose_spec (ha i j).2.2

lemma da_int (hn : 2 ≤ n) {a : Coeff n} (ha : IsBoundedSobolev a) (i j l : Fin n) :
    Integrable (da ha i j l) (ballVol n) := by
  have := finite_ball n
  exact ((da_spec ha i j l).1).integrable (by exact_mod_cast (show 1 ≤ n by omega))

lemma times_tests {b : Space n → ℝ} (hb : Integrable b (ballVol n)) (u v : Tests n) :
    Integrable (fun x => b x * u x * v x) (ballVol n) := by
  rw [← memLp_one_iff_integrable] at hb ⊢
  exact v.memLp_top.mul' (u.memLp_top.mul' (r := 1) hb)

lemma a_int {a : Coeff n} (ha : IsBoundedSobolev a) (i j : Fin n) :
    Integrable (a i j) (ballVol n) := by
  have := finite_ball n
  exact (ha i j).1.integrable le_top

/-- Distributional product rule tested against two compactly supported factors. -/
lemma product_ibp {a : Coeff n} (ha : IsBoundedSobolev a) (i j r : Fin n)
    (u v : Tests n) :
    (∫ x, da ha i j r x * u x * v x ∂ballVol n) =
    -((∫ x, a i j x * part r u x * v x ∂ballVol n) +
      ∫ x, a i j x * u x * part r v x ∂ballVol n) := by
  have eq := (da_spec ha i j r).2 (tprod u v)
  change (∫ x, da ha i j r x * (u x * v x) ∂ballVol n) =
    -(∫ x, a i j x * coordinateDerivative r (tprod u v) x ∂ballVol n) at eq
  simp_rw [product_diff, mul_add, ← mul_assoc] at eq
  rwa [integral_add (times_tests (a_int ha i j) _ _) (times_tests (a_int ha i j) _ _)] at eq

def form (a : Coeff n) (u v : Tests n) : ℝ :=
  ∑ i, ∑ j, ∫ x, a i j x * part i u x * part j v x ∂ballVol n

lemma adj_form (hn : 2 ≤ n) {a : Coeff n} (ha : IsBoundedSobolev a) (u v : Tests n) :
    (∫ x, formalAdj ha u x * v x ∂ballVol n) = -form a u v := by
  let J := fun (i j : Fin n) (x : Space n) =>
    da ha i j j x * part i u x * v x + a i j x * part j (part i u) x * v x
  have hj (i j : Fin n) : Integrable (J i j) (ballVol n) :=
    (times_tests (da_int hn ha i j j) _ _).add (times_tests (a_int ha i j) _ _)
  have h (x : Space n) : formalAdj ha u x * v x = ∑ i, ∑ j, J i j x := by
    change adjoint a ha u x * v x = _
    simp only [adjoint, ← part_eq, Finset.sum_mul, add_mul, J, da]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hj i j))]
  unfold form
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hj i j), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold J
  rw [integral_add (times_tests (da_int hn ha i j j) _ _) (times_tests (a_int ha i j) _ _),
    product_ibp]
  ring

/-- The full gradient of the zero-extended test. -/
def gradSize (s : ℝ) (v : Tests n) :=
  lpNorm (fderiv ℝ v) (ENNReal.ofReal s) volume

lemma grad_mem (s : ℝ) (v : Tests n) :
    MemLp (fderiv ℝ v) (ENNReal.ofReal s) volume :=
  (v.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (v.hasCompactSupport.fderiv ℝ)

lemma test_mem (s : ℝ) (v : Tests n) :
    MemLp v (ENNReal.ofReal s) (ballVol n) := by
  have := finite_ball n
  exact v.memLp_top.mono_exponent le_top

lemma sobolev_tests (hn : 2 ≤ n) {s t : ℝ} (hs : 1 < s) (ht : 1 < t)
    (h : t⁻¹ = s⁻¹ - (n : ℝ)⁻¹) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ v : Tests n, lpNorm v (ENNReal.ofReal t) (ballVol n) ≤
      S * gradSize s v := by
  have dim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have dimpos : 0 < Module.finrank ℝ (Space n) := by rw [dim]; omega
  have hst : 0 ≤ s := by linarith
  have htt : 0 ≤ t := by linarith
  have hs' : 1 ≤ s.toNNReal := by exact_mod_cast (show (1 : ℝ≥0) ≤ s.toNNReal from
    NNReal.coe_le_coe.mp (by simp [Real.coe_toNNReal _ hst, hs.le]))
  have h' : (t.toNNReal : ℝ)⁻¹ = (s.toNNReal : ℝ)⁻¹ -
      (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    simpa only [Real.coe_toNNReal _ hst, Real.coe_toNNReal _ htt, dim] using h
  let S := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) (s.toNNReal : ℝ)
  refine ⟨S, NNReal.coe_nonneg _, fun v => ?_⟩
  have bound : eLpNorm v (ENNReal.ofReal t) volume ≤
      (S : ℝ≥0∞) * eLpNorm (fderiv ℝ v) (ENNReal.ofReal s) volume :=
    eLpNorm_le_eLpNorm_fderiv_of_eq volume
      (v.contDiff.of_le (by simp)) v.hasCompactSupport hs' dimpos h'
  have e := (eLpNorm_mono_measure _ (Measure.restrict_le_self
      (μ := volume) (s := (unitBall n : Set (Space n))))).trans bound
  have b := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top : (S : ℝ≥0∞) ≠ ∞) (grad_mem s v).2.ne) e
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm v.aestronglyMeasurable,
    toReal_eLpNorm (grad_mem s v).1] at b
  exact b

lemma pair_bound {X : Type} [MeasurableSpace X] {μ : Measure X} {s t : ℝ}
    (h : s.HolderConjugate t) {u v : X → ℝ} (hu : MemLp u (ENNReal.ofReal s) μ)
    (hv : MemLp v (ENNReal.ofReal t) μ) :
    |∫ x, u x * v x ∂μ| ≤ lpNorm u (ENNReal.ofReal s) μ * lpNorm v (ENNReal.ofReal t) μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr h.pos)
        ENNReal.ofReal_ne_top hu.1,
      lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr h.symm.pos)
        ENNReal.ofReal_ne_top hv.1,
      ENNReal.toReal_ofReal h.nonneg, ENNReal.toReal_ofReal h.symm.nonneg]
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq h hu hv

lemma mul_bound {X : Type} [MeasurableSpace X] {μ : Measure X} {p q r : ℝ≥0∞}
    [p.HolderTriple q r] {u v : X → ℝ} (hu : MemLp u p μ) (hv : MemLp v q μ) :
    lpNorm (fun x => u x * v x) r μ ≤ lpNorm u p μ * lpNorm v q μ := by
  change lpNorm (u * v) r μ ≤ _
  rw [← toReal_eLpNorm (hu.1.mul hv.1), ← toReal_eLpNorm hu.1, ← toReal_eLpNorm hv.1,
    ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hu.2.ne hv.2.ne)
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hv.1 hu.1
  exact h

lemma choose_r (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q) (hqn : q < (n : ℝ)) :
    ∃ r : ℝ, 1 < r ∧ Real.HolderTriple (n : ℝ) r q := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hpos : 0 < q := by linarith
  have hdiff : 0 < q⁻¹ - (n : ℝ)⁻¹ := sub_pos.mpr (inv_strictAnti₀ hpos hqn)
  refine ⟨(q⁻¹ - (n : ℝ)⁻¹)⁻¹, ?_, ?_⟩
  · apply (one_lt_inv₀ hdiff).mpr
    have hq' : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    exact (sub_lt_self _ (inv_pos.mpr hn')).trans hq'
  · exact ⟨by rw [inv_inv]; ring, hn', inv_pos.mpr hdiff⟩

lemma coord_sum_bound (L : Space n →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (EuclideanSpace.single i 1)‖ := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have eq : (∑ i : Fin n, x i • (EuclideanSpace.single i (1 : ℝ) : Space n)) = x := by
    ext j
    simp [Pi.single_apply]
  calc
    ‖L x‖ = ‖L (∑ i : Fin n, x i • (EuclideanSpace.single i (1 : ℝ) : Space n))‖ :=
      congrArg (fun y => ‖L y‖) eq.symm
    _ ≤ _ := by
      rw [map_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

lemma gradSize_bound (u : Tests n) (s : ℝ) (hs : 1 ≤ s) {M : ℝ}
    (h : ∀ i, lpNorm (part i u) (ENNReal.ofReal s) (ballVol n) ≤ M) :
    gradSize s u ≤ (n : ℝ) * M := by
  let p := ENNReal.ofReal s
  have hs' : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hs
  have hv (i : Fin n) : MemLp (part i u) p volume :=
    (part i u).continuous.memLp_of_hasCompactSupport (part i u).hasCompactSupport
  let w := fun i : Fin n => fun x => ‖part i u x‖
  have wh (i : Fin n) : MemLp (w i) p volume := (hv i).norm
  have hb : gradSize s u ≤ lpNorm (∑ i, w i) p volume := by
    apply lpNorm_mono_real (memLp_finsetSum' _ (fun i _ => wh i))
    intro x
    simp only [Finset.sum_apply, w, part_eq, coordinateDerivative]
    exact coord_sum_bound _
  refine hb.trans ((lpNorm_sum_le (fun i _ => wh i) hs').trans ?_)
  calc
    _ ≤ ∑ _i : Fin n, M := by
      apply Finset.sum_le_sum
      intro i _
      unfold w
      rw [lpNorm_norm (hv i).1]
      have eq : (unitBall n : Set (Space n)).indicator (part i u) = part i u :=
        Set.indicator_eq_self.mpr ((subset_tsupport _).trans (part i u).tsupport_subset)
      have hh := h i
      rw [← toReal_eLpNorm (test_mem s _).1, ballVol,
        ← eLpNorm_indicator_eq_eLpNorm_restrict (unitBall n).isOpen.measurableSet, eq] at hh
      rw [← toReal_eLpNorm (hv i).1]
      exact hh
    _ = _ := by simp

end Elliptic471534
end

/-! ## A two-variable Bellman inequality for conjugate powers -/

noncomputable section
namespace Elliptic471534.Bellman

variable {p q : ℝ}

def diff (p x h : ℝ) := |x+h| ^ p + |x-h| ^ p - 2 * |x| ^ p

lemma half_power (hp : 2 ≤ p) (x h : ℝ) :
    2 * (x^2 + h^2) ^ (p/2) ≤ |x+h|^p + |x-h|^p := by
  have c := convexOn_rpow (by linarith : (1 : ℝ) ≤ p / 2)
  have t := c.2 (show (x+h)^2 ∈ Set.Ici (0:ℝ) from sq_nonneg (x+h))
    (show (x-h)^2 ∈ Set.Ici (0:ℝ) from sq_nonneg (x-h))
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  have pw (u : ℝ) : (u^2)^(p/2) = |u|^p := by
    rw [← sq_abs u, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    ring_nf
  simp only [smul_eq_mul, pw, show (1:ℝ)/2*(x+h)^2+(1:ℝ)/2*(x-h)^2 = x^2+h^2 by ring] at t
  linarith only [t]

lemma high (hp : 2 ≤ p) (x h : ℝ) :
    2 * |h|^p ≤ diff p x h := by
  have t := Real.add_rpow_le_rpow_add (sq_nonneg x) (sq_nonneg h)
    (by linarith : (1:ℝ) ≤ p / 2)
  have pw (u : ℝ) : (u^2)^(p/2) = |u|^p := by
    rw [← sq_abs u, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    ring_nf
  rw [pw,pw] at t
  unfold diff
  linarith only [t, half_power hp x h]

lemma high_quad (hp : 2 ≤ p) {x : ℝ} (hx : 1 ≤ |x|) (h : ℝ) :
    2 * h^2 ≤ diff p x h := by
  have h1 : 1 ≤ x^2 := by nlinarith [sq_abs x]
  have h2 : 0 < x^2 := by linarith
  have ht : 1 ≤ p/2 := by linarith
  have h3 : 0 ≤ h^2/x^2 := by positivity
  have hb : 1 + h^2/x^2 ≤ (1 + h^2/x^2) ^ (p/2) :=
    Real.self_le_rpow_of_one_le (by linarith) ht
  have hc := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg h2.le (p/2))
  rw [← Real.mul_rpow h2.le (by positivity), show x^2*(1+h^2/x^2) = x^2+h^2 by rw [mul_add,mul_one,mul_div_cancel₀ _ h2.ne'],
    mul_add, mul_one] at hc
  have hd := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le h1 ht) h3
  rw [mul_div_cancel₀ _ h2.ne'] at hd
  have pw : (x^2)^(p/2) = |x|^p := by
    rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    ring_nf
  unfold diff
  linarith only [hd, hc, pw, half_power hp x h]

lemma low_aux (h1 : 1 < q) {t : ℝ} (ht : 0 ≤ t) :
    (q-1)^2 * t^2 ≤ (4*(1+t)) * (|1+t|^q + |1-t|^q - 2) := by
  have hp : 0 < 1 + t := by positivity
  have hc := one_add_mul_self_le_rpow_one_add (show -1 ≤ t by linarith)
    (show 1 ≤ (q+1)/2 by linarith)
  have hsq := pow_le_pow_left₀ (by nlinarith : 0 ≤ 1+(q+1)/2*t) hc 2
  rw [← Real.rpow_two ((1+t)^((q+1)/2)), ← Real.rpow_mul hp.le, show (q+1)/2*2 = q+1 by ring,
    Real.rpow_add_one hp.ne'] at hsq
  have hh : 1 - q*t ≤ |1-t|^q := by
    have he := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ |1-t|-1 by linarith [abs_nonneg (1-t)]) h1.le
    rw [show 1 + (|1-t|-1) = |1-t| by ring] at he
    nlinarith only [he, mul_le_mul_of_nonneg_left (le_abs_self (1-t))
      (show 0 ≤ q by linarith)]
  rw [abs_of_pos hp]
  nlinarith only [hsq, mul_le_mul_of_nonneg_left hh hp.le]

lemma low_quad (h1 : 1 < q) {k : ℝ} (hk : |k| ≤ 2) :
    (q-1)^2 * k^2 ≤ 12 * diff q 1 k := by
  have h : (q-1)^2 * k^2 ≤ (4*(1+|k|)) * diff q 1 k := by
    have ha := low_aux h1 (abs_nonneg k)
    rw [sq_abs] at ha
    simp only [diff, abs_one, Real.one_rpow, mul_one]
    rcases le_total 0 k with h | h
    · rwa [abs_of_nonneg h] at ha ⊢
    · rw [abs_of_nonpos h, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (|1-k|^q)] at ha
      rwa [abs_of_nonpos h, ← sub_eq_add_neg]
  have hd : 0 ≤ diff q 1 k := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ (q-1)^2 * k^2).trans h) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hd)

lemma low_far (h1 : 1 < q) (k : ℝ) :
    |k|^q - 1 ≤ diff q 1 k := by
  have h := Real.add_rpow_le_rpow_add (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg k) h1.le
  rw [Real.one_rpow] at h
  simp only [diff, abs_one, Real.one_rpow]
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ 1+k)]
    linarith [Real.rpow_nonneg (abs_nonneg (1-k)) q]
  · rw [abs_of_nonpos h0, ← sub_eq_add_neg] at h
    rw [abs_of_nonpos h0, abs_of_nonneg (by linarith : 0 ≤ 1-k)]
    linarith [Real.rpow_nonneg (abs_nonneg (1+k)) q]

def scale (q : ℝ) := 4096 / (q-1)^2

lemma scale_ge (h1 : 1 < q) (h2 : q ≤ 2) : 4096 ≤ scale q := by
  rw [scale, le_div_iff₀ (pow_pos (sub_pos.mpr h1) 2)]
  nlinarith

lemma cost_small (h1 : 1 < q) {k : ℝ} (hk : |k| ≤ 2) :
    100 * k^2 ≤ scale q * diff q 1 k := by
  rw [scale, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (sub_pos.mpr h1) 2)]
  nlinarith only [low_quad h1 hk, mul_nonneg (sq_nonneg (q-1)) (sq_nonneg k)]

lemma cost_large (h1 : 1 < q) (h2 : q ≤ 2) {k : ℝ} (hk : 1/4 ≤ |k|) :
    2 + |k|^q ≤ scale q * diff q 1 k := by
  rcases le_total |k| 2 with h | h
  · have hu : |k|^q ≤ 2^2 := by
      rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow (abs_nonneg _) h (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2)
    nlinarith [sq_abs k, cost_small h1 h]
  · have hv : 2 ≤ |k|^q := h.trans (Real.self_le_rpow_of_one_le (by linarith) h1.le)
    have hu := low_far h1 k
    have hn : 0 ≤ diff q 1 k := by linarith
    linarith only [hv,hu,mul_le_mul_of_nonneg_right (scale_ge h1 h2) hn]

def aux (p q x y : ℝ) := max (|x|^p) (x^2 * |y|^(2-q))
/-- When p ≥ 2, the extra term supplies curvature in x even near x = 0.
The large coefficient only simplifies the scalar inequalities. -/
def B (p q x y : ℝ) := scale q * (|x|^p + |y|^q) + aux p q x y

def mixed (p q x h k : ℝ) :=
  aux p q (x+h) (1+k) + aux p q (x-h) (1-k) - 2 * aux p q x 1

lemma small_factor {b t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : |t| ≤ 1/4) :
    1 + b*t - 2*t^2 ≤ |1+t|^b := by
  have hl := (abs_le.mp ht).1
  have hp : 0 < 1+t := by linarith
  have hw := one_add_mul_self_le_rpow_one_add (show -1 ≤ t by linarith)
    (show 1 ≤ b + 1 by linarith)
  rw [Real.rpow_add_one hp.ne'] at hw
  rw [abs_of_pos hp]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hw, mul_nonneg (show 0 ≤ 2*(1+t)-b by linarith) (sq_nonneg t)]

lemma mixed_lower (hp : 2 ≤ p) (q x h k : ℝ) (hx : 1 ≤ |x|) :
    0 ≤ mixed p q x h k := by
  have eq : aux p q x 1 = |x|^p := by
    simp only [aux, abs_one, Real.one_rpow, mul_one]
    exact max_eq_left (by simpa only [Real.rpow_two, sq_abs] using
      Real.rpow_le_rpow_of_exponent_le hx hp)
  rw [mixed, eq]
  have h0 := high hp x h
  unfold diff at h0
  unfold aux
  linarith only [h0, Real.rpow_nonneg (abs_nonneg h) p,
    le_max_left (|x+h|^p) ((x+h)^2 * |1+k|^(2-q)),
    le_max_left (|x-h|^p) ((x-h)^2 * |1-k|^(2-q))]

lemma aux_one (hp : 2 ≤ p) (q : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    aux p q x 1 = x^2 := by
  simp only [aux, abs_one, Real.one_rpow, mul_one]
  exact max_eq_right (by simpa only [Real.rpow_two, sq_abs] using
    Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx (by norm_num) hp)

lemma rough (hp : 2 ≤ p) (q x h k : ℝ) : -2 ≤ mixed p q x h k := by
  rcases le_total 1 |x| with hl | hl
  · exact (by norm_num : (-2:ℝ) ≤ 0).trans (mixed_lower hp q x h k hl)
  rw [mixed, aux_one hp q hl]
  have h1 (a b : ℝ) : 0 ≤ aux p q a b :=
    le_trans (Real.rpow_nonneg (abs_nonneg a) _) (le_max_left _ _)
  nlinarith [h1 (x+h) (1+k), h1 (x-h) (1-k), abs_nonneg x, sq_abs x]

lemma mixed_quad (hp : 2 ≤ p) (h1 : 1 < q) (h2 : q ≤ 2) {x k : ℝ}
    (hx : |x| ≤ 1) (hk : |k| ≤ 1/4) (h : ℝ) :
    h^2 - 12*k^2 ≤ mixed p q x h k := by
  let b := 2 - q
  have hb : 0 ≤ b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  have hA : (x+h)^2 * (1 + b*k - 2*k^2) ≤ aux p q (x+h) (1+k) :=
    (mul_le_mul_of_nonneg_left (small_factor hb hb' hk) (sq_nonneg (x+h))).trans
      (le_max_right _ _)
  have hB : (x-h)^2 * (1 - b*k - 2*k^2) ≤ aux p q (x-h) (1-k) := by
    have hh := small_factor hb hb' (show |-k| ≤ 1/4 by simpa using hk)
    rw [mul_neg, neg_sq, ← sub_eq_add_neg, ← sub_eq_add_neg] at hh
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (x-h))).trans (le_max_right _ _)
  have hk' : 4*k^2 ≤ 1/4 := by nlinarith [sq_abs k, abs_nonneg k]
  have hx' : x^2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hb'' : b^2 ≤ 1 := by nlinarith
  have hb3 : b^2*x^2 ≤ 1 := (mul_le_mul_of_nonneg_right hb'' (sq_nonneg x)).trans
    (by simpa using hx')
  rw [mixed,aux_one hp q hx]
  nlinarith only [hA,hB, sq_nonneg (h+4*b*k*x), mul_le_mul_of_nonneg_right hb3 (sq_nonneg k),
    mul_le_mul_of_nonneg_right hx' (sq_nonneg k), mul_le_mul_of_nonneg_right hk' (sq_nonneg h),
    sq_nonneg h]

lemma young (hc : p.HolderConjugate q) (h k : ℝ) : |h*k| ≤ |h|^p + |k|^q := by
  rw [abs_mul]
  exact (Real.young_inequality_of_nonneg (abs_nonneg h) (abs_nonneg k) hc).trans
    (add_le_add (div_le_self (by positivity) hc.lt.le) (div_le_self (by positivity) hc.symm.lt.le))

lemma normalized (hc : p.HolderConjugate q) (hp : 2 ≤ p) (h2 : q ≤ 2) (x h k : ℝ) :
    |h*k| ≤ B p q (x+h) (1+k) + B p q (x-h) (1-k) - 2 * B p q x 1 := by
  have h1 := hc.symm.lt
  have hK : 1 ≤ scale q := by linarith [scale_ge h1 h2]
  have dh : 0 ≤ diff p x h :=
    (by positivity : 0 ≤ 2 * |h|^p).trans (high hp x h)
  have hdh := le_mul_of_one_le_left dh hK
  have he : B p q (x+h) (1+k) + B p q (x-h) (1-k) - 2 * B p q x 1 =
      scale q * diff p x h + scale q * diff q 1 k + mixed p q x h k := by
    unfold B diff mixed
    ring
  rw [he]
  rcases le_total (1/4) |k| with hk | hk
  · linarith only [young hc h k, cost_large h1 h2 hk, rough hp q x h k, hdh, high hp x h,
      Real.rpow_nonneg (abs_nonneg h) p]
  have ke := cost_small h1 (show |k| ≤ 2 by linarith)
  have ph : |h*k| ≤ h^2 + k^2 := by
    rw [abs_mul]
    nlinarith [sq_abs h,sq_abs k,sq_nonneg (|h|-|k|),sq_nonneg k,sq_nonneg h]
  rcases le_total 1 |x| with hx | hx
  · linarith only [ph,hdh,ke,high_quad hp hx h,mixed_lower hp q x h k hx,
      sq_nonneg k,sq_nonneg h]
  · linarith only [ph,hdh,dh,ke,mixed_quad hp h1 h2 hx hk h,sq_nonneg k]

lemma rescale (hc : p.HolderConjugate q) {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    B p q (s^(q-1)*x) (s*y) = s^q * B p q x y := by
  have e1 : |s^(q-1)*x| ^ p = s^q * |x|^p := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _), Real.mul_rpow (by positivity)
      (abs_nonneg _), ← Real.rpow_mul hs.le, hc.symm.sub_one_mul_conj]
  have e2 : |s*y|^q = s^q * |y|^q := by
    rw [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _)]
  have e3 : (s^(q-1)*x)^2 * |s*y|^(2-q) = s^q * (x^2*|y|^(2-q)) := by
    rw [abs_mul, abs_of_pos hs, mul_pow, ← Real.rpow_two (s^(q-1)), ← Real.rpow_mul hs.le,
      Real.mul_rpow hs.le (abs_nonneg _)]
    have e := Real.rpow_add hs ((q-1)*2) (2-q)
    rw [show (q-1)*2+(2-q) = q by ring] at e
    rw [e]
    ring
  simp only [B,aux,e1,e2,e3,← mul_max_of_nonneg _ _ (Real.rpow_nonneg hs.le q)]
  ring

lemma B_neg (p q x y : ℝ) : B p q x (-y) = B p q x y := by
  simp [B,aux]

lemma midpoint_pos (hc : p.HolderConjugate q) (hp : 2 ≤ p) (h2 : q ≤ 2)
    (x : ℝ) {y : ℝ} (hy : 0 < y) (h k : ℝ) :
    |h*k| ≤ B p q (x+h) (y+k) + B p q (x-h) (y-k) - 2 * B p q x y := by
  let a := y^(q-1)
  have ha : 0 < a := by unfold a; positivity
  have hj := mul_le_mul_of_nonneg_left (normalized hc hp h2 (x/a) (h/a) (k/y))
    (Real.rpow_nonneg hy.le q)
  have he : y^q * |h/a * (k/y)| = |h*k| := by
    rw [← abs_of_pos (Real.rpow_pos_of_pos hy q), ← abs_mul]
    congr 1
    rw [show y^q = a*y by unfold a; rw [← Real.rpow_add_one hy.ne', sub_add_cancel]]
    field_simp
  rw [he, mul_sub, mul_add, mul_left_comm _ 2, ← rescale hc hy,
    ← rescale hc hy, ← rescale hc hy] at hj
  change _ ≤ B p q (a * (x/a + h/a)) _ + B p q (a * (x/a - h/a)) _ -
    2 * B p q (a * (x/a)) _ at hj
  simpa only [mul_add,mul_sub,mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hy.ne',mul_one] using hj

lemma zero_aux (hc : p.HolderConjugate q) (x : ℝ) :
    aux p q x 0 = |x|^p := by
  by_cases h : 2 - q = 0
  · have hq : q = 2 := by linarith
    have hp : p = 2 := by rw [hc.symm.conjugate_eq, hq]; norm_num
    simp [aux, h, hp]
  · simp [aux, Real.zero_rpow h, Real.rpow_nonneg (abs_nonneg x) p]

lemma midpoint_all (hc : p.HolderConjugate q) (hp : 2 ≤ p) (h2 : q ≤ 2)
    (x y h k : ℝ) :
    |h*k| ≤ B p q (x+h) (y+k) + B p q (x-h) (y-k) - 2 * B p q x y := by
  rcases lt_trichotomy 0 y with hy | hy | hy
  · exact midpoint_pos hc hp h2 x hy h k
  · subst y
    have h0 := high hp x h
    unfold diff at h0
    have hK := scale_ge hc.symm.lt h2
    have ha : 0 ≤ |x+h|^p + |x-h|^p - 2*|x|^p :=
      (by positivity : 0 ≤ 2*|h|^p).trans h0
    have hk := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (abs_nonneg k) q)
    have he (u v : ℝ) : |u|^p ≤ aux p q u v := le_max_left _ _
    simp only [B, zero_add, zero_sub, abs_neg, abs_zero, Real.zero_rpow hc.symm.ne_zero,
      zero_aux hc]
    linarith only [mul_le_mul_of_nonneg_right hK ha,hk,h0,young hc h k,
      he (x+h) k,he (x-h) (-k), Real.rpow_nonneg (abs_nonneg h) p,
      Real.rpow_nonneg (abs_nonneg k) q]
  · have ht := midpoint_pos hc hp h2 x (neg_pos.mpr hy) h (-k)
    rw [show -y + -k = -(y+k) by ring, show -y - -k = -(y-k) by ring,
      B_neg,B_neg,B_neg,mul_neg,abs_neg] at ht
    exact ht

lemma upper_aux (hc : p.HolderConjugate q) (hp : 2 ≤ p) (x y : ℝ) :
    B p q x y ≤ (scale q+1) * (|x|^p + |y|^q) := by
  have h1 (u : ℝ) : B p q u 1 ≤ (scale q+1) * (|u|^p + |(1:ℝ)|^q) := by
    have hh : aux p q u 1 ≤ |u|^p + 1 := by
      simp only [aux,abs_one,Real.one_rpow,mul_one]
      refine max_le (by linarith) ?_
      rcases le_total 1 |u| with hu | hu
      · have ha : u^2 ≤ |u|^p := by simpa [sq_abs] using
          Real.rpow_le_rpow_of_exponent_le hu hp
        linarith
      · nlinarith [sq_abs u,abs_nonneg u,Real.rpow_nonneg (abs_nonneg u) p]
    simp only [B,abs_one,Real.one_rpow]
    linarith
  rcases (abs_nonneg y).eq_or_lt with he | he
  · rw [abs_eq_zero.mp he.symm]
    simp only [B, zero_aux hc, abs_zero,Real.zero_rpow hc.symm.ne_zero]
    linarith
  have ha : 0 < |y|^(q-1) := by positivity
  have h := mul_le_mul_of_nonneg_left (h1 (x/|y|^(q-1))) (Real.rpow_nonneg he.le q)
  rw [← rescale hc he, mul_div_cancel₀ _ ha.ne', mul_one,
    mul_left_comm, mul_add, abs_one, Real.one_rpow, mul_one,
    abs_div, abs_of_pos ha, Real.div_rpow (abs_nonneg _) ha.le,
    ← Real.rpow_mul he.le, hc.symm.sub_one_mul_conj,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos he _).ne'] at h
  rcases le_total 0 y with ht | ht
  · simpa only [abs_of_nonneg ht] using h
  · rw [abs_of_nonpos ht,B_neg] at h
    simpa only [abs_of_nonpos ht] using h

/-- Quantitative convexity in two real variables. This formulation is
symmetric in the conjugate exponents. -/
structure Good (p q : ℝ) (F : ℝ → ℝ → ℝ) (K : ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  pos : 0 ≤ K
  lower : ∀ x y, 0 ≤ F x y
  upper : ∀ x y, F x y ≤ K * (|x|^p + |y|^q)
  defect : ∀ a b c d, |(a-b)*(c-d)| ≤ 8 * ((F a c + F b d)/2 - F ((a+b)/2) ((c+d)/2))

lemma good_high (hc : p.HolderConjugate q) (hp : 2 ≤ p) :
    Good p q (B p q) (scale q+1) := by
  have hq : q ≤ 2 := by
    rw [hc.conjugate_eq, div_le_iff₀ hc.sub_one_pos]
    linarith
  have hK : 0 ≤ scale q := by linarith [scale_ge hc.symm.lt hq]
  refine ⟨?_,by positivity,?_,upper_aux hc hp,?_⟩
  · have hx : Continuous (fun z : ℝ × ℝ => |z.1|^p) :=
      continuous_fst.abs.rpow_const fun _ => Or.inr hc.nonneg
    have hy : Continuous (fun z : ℝ × ℝ => |z.2|^q) :=
      continuous_snd.abs.rpow_const fun _ => Or.inr hc.symm.nonneg
    have hz : Continuous (fun z : ℝ × ℝ => |z.2|^(2-q)) :=
      continuous_snd.abs.rpow_const fun _ => Or.inr (sub_nonneg.mpr hq)
    exact (continuous_const.mul (hx.add hy)).add
      (hx.max ((continuous_fst.pow 2).mul hz))
  · intro x y
    unfold B aux
    exact add_nonneg (by positivity) (le_trans (by positivity) (le_max_left _ _))
  · intro a b c d
    have h := midpoint_all hc hp hq ((a+b)/2) ((c+d)/2) ((a-b)/2) ((c-d)/2)
    rw [show (a+b)/2 + (a-b)/2 = a by ring, show (c+d)/2 + (c-d)/2 = c by ring,
      show (a+b)/2 - (a-b)/2 = b by ring, show (c+d)/2 - (c-d)/2 = d by ring,
      show (a-b)/2*((c-d)/2) = (a-b)*(c-d)/4 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    linarith

theorem exists_good (hc : p.HolderConjugate q) :
    ∃ (F : ℝ → ℝ → ℝ) (K : ℝ), Good p q F K := by
  rcases le_total 2 p with hp | hp
  · exact ⟨_,_,good_high hc hp⟩
  have hq : 2 ≤ q := by
    rw [hc.conjugate_eq, le_div_iff₀ hc.sub_one_pos]
    linarith
  have g := good_high hc.symm hq
  refine ⟨fun x y => B q p y x, scale p+1, g.cont.comp continuous_swap, g.pos,
    fun x y => g.lower y x, ?_, ?_⟩
  · intro x y
    rw [add_comm (|x|^p)]
    exact g.upper y x
  · intro a b c d
    rw [mul_comm (a-b)]
    exact g.defect c d a b

end Elliptic471534.Bellman
end

/-! ## Translation averages, the potential and the directional estimate -/

open MeasureTheory Set Filter Topology CompactlySupported
open scoped ENNReal NNReal Real BigOperators
noncomputable section
namespace Elliptic471534.Shift
open OMA.S_mo_471534

variable {n : ℕ}

abbrev CC (n : ℕ) := C_c(Space n, ℝ)

def J : CC n →ₗ[ℝ] ℝ where
  toFun u := ∫ x, u x
  map_add' f g := integral_add' f.integrable g.integrable
  map_smul' c f := integral_smul c f

lemma J_mono {u v : CC n} (h : ∀ x, u x ≤ v x) : J u ≤ J v :=
  integral_mono u.integrable v.integrable h

lemma J_nonneg {u : CC n} (h : ∀ x, 0 ≤ u x) : 0 ≤ J u := integral_nonneg h

def shift (z : Space n) : CC n →ₗ[ℝ] CC n where
  toFun f := ⟨⟨fun x => f (x+z), f.continuous.comp (continuous_id.add continuous_const)⟩,
    f.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.addRight z).isClosedEmbedding⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma shift_apply (z : Space n) (f : CC n) (x : Space n) :
    shift z f x = f (x+z) := rfl

lemma J_sh (z : Space n) (f : CC n) : J (shift z f) = J f :=
  integral_add_right_eq_self f z

lemma pair_sh (z : Space n) (u v : CC n) :
    J (shift z u * shift z v) = J (u*v) := J_sh z (u*v)

lemma pair_rev (z : Space n) (u v : CC n) :
    J (u * shift z v) = J (shift (-z) u * v) := by
  rw [← pair_sh (-z) u (shift z v)]
  congr 2
  ext x
  simp

def step (z : Space n) := (1/2 : ℝ) • (LinearMap.id (M := CC n) (R := ℝ) + shift z)

@[simp] lemma step_apply (z : Space n) (f : CC n) (x : Space n) :
    step z f x = (f x + f (x+z))/2 := by
  change (1/2 : ℝ) * (f x + f (x+z)) = _
  ring

def diff (z : Space n) (u : CC n) := shift z u - u
def d2 (z : Space n) (u : CC n) := u + u - shift z u - shift (-z) u

lemma step_loss (z : Space n) (u v : CC n) :
    J (u*v) - J (step z u * step z v) = J (diff z u * diff z v) / 4 := by
  have h : step z u * step z v = (1/4 : ℝ) •
      ((u + shift z u)*(v + shift z v)) := by
    ext x
    simp [Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [h]
  simp only [diff, map_smul, smul_eq_mul, sub_mul, mul_sub, add_mul, mul_add,
    map_add,map_sub,pair_sh]
  ring

lemma differences (z : Space n) (u v : CC n) :
    J (diff z u * diff z v) = J (d2 z u * v) := by
  simp only [diff,d2,sub_mul, mul_sub, add_mul, map_add, map_sub, pair_sh, pair_rev z u v]
  ring

lemma sq_pos (f : CC n) : 0 ≤ J (f*f) := J_nonneg fun x => mul_self_nonneg (f x)

lemma sq_step (z : Space n) (f : CC n) :
    J (step z f * step z f) ≤ J (f*f) := by
  have h := step_loss z f f
  linarith only [h,sq_pos (diff z f)]

def mag (f : CC n) : CC n := ⟨⟨fun x => |f x|, f.continuous.abs⟩, f.hasCompactSupport.abs⟩

lemma mag_step (z : Space n) (f : CC n) : J (mag (step z f)) ≤ J (mag f) := by
  have a : J (step z (mag f)) = J (mag f) := by
    change J ((1/2 : ℝ) • (mag f + shift z (mag f))) = _
    rw [map_smul,map_add,J_sh,smul_eq_mul]
    ring
  rw [← a]
  apply J_mono
  intro x
  rw [step_apply]
  change |step z f x| ≤ (|f x| + |f (x+z)|)/2
  rw [step_apply, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

lemma abs_bound {f : CC n} {b : ℝ} (h : ∀ x, |f x| ≤ b) (v : CC n) :
    |J (f*v)| ≤ b * J (mag v) := by
  rw [← smul_eq_mul b, ← map_smul]
  apply abs_le.mpr
  constructor
  · rw [← map_neg]
    apply J_mono
    intro x
    change -(b * |v x|) ≤ f x * v x
    exact (abs_le.mp (show |f x * v x| ≤ b * |v x| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _))).1
  · apply J_mono
    intro x
    change f x * v x ≤ b * |v x|
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

def mix : List (Space n) → (CC n →ₗ[ℝ] CC n)
  | [] => LinearMap.id
  | z :: zs => (step z).comp (mix zs)

@[simp] lemma mix_cons (z : Space n) (zs : List (Space n)) (f : CC n) :
    mix (z::zs) f = step z (mix zs f) := rfl

lemma mix_bound {f : CC n} {b : ℝ} (h : ∀ x, |f x| ≤ b) (zs : List (Space n)) :
    ∀ x, |mix zs f x| ≤ b := by
  induction zs with
  | nil => exact h
  | cons z zs ih =>
    intro x
    rw [mix_cons, step_apply, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le (mix zs f x) (mix zs f (x+z)),ih x,ih (x+z)]

lemma mix_sq (f : CC n) (zs : List (Space n)) :
    J (mix zs f * mix zs f) ≤ J (f*f) := by
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih => exact (sq_step z (mix zs f)).trans ih

lemma mix_mag (f : CC n) (zs : List (Space n)) :
    J (mag (mix zs f)) ≤ J (mag f) := by
  induction zs with
  | nil => exact le_rfl
  | cons z zs ih => exact (mag_step z (mix zs f)).trans ih

lemma mix_sh (zs : List (Space n)) (z : Space n) (f : CC n) :
    mix zs (shift z f) = shift z (mix zs f) := by
  induction zs with
  | nil => rfl
  | cons a zs ih =>
    rw [mix_cons, mix_cons,ih]
    ext x
    simp [add_right_comm x a z]

lemma mix_diff (zs : List (Space n)) (z : Space n) (f : CC n) :
    mix zs (diff z f) = diff z (mix zs f) := by
  rw [diff,map_sub,mix_sh]
  rfl

lemma mix_d2 (zs : List (Space n)) (z : Space n) (f : CC n) :
    mix zs (d2 z f) = d2 z (mix zs f) := by
  simp only [d2,map_sub,map_add,mix_sh]

variable {p q K : ℝ} {B : ℝ → ℝ → ℝ}

lemma B_zero (h : Bellman.Good p q B K) (hc : p.HolderConjugate q) : B 0 0 = 0 := by
  apply le_antisymm _ (h.lower _ _)
  simpa only [abs_zero,Real.zero_rpow hc.ne_zero,Real.zero_rpow hc.symm.ne_zero,
    add_zero,mul_zero] using h.upper 0 0

def joint (h : Bellman.Good p q B K) (hc : p.HolderConjugate q) (f v : CC n) : CC n :=
  ⟨⟨fun x => B (f x) (v x), h.cont.comp (f.continuous.prodMk v.continuous)⟩,
    f.hasCompactSupport.comp₂_left v.hasCompactSupport (B_zero h hc)⟩

def charge (h : Bellman.Good p q B K) (hc : p.HolderConjugate q) (f v : CC n) :=
  J (joint h hc f v)

lemma charge_nonneg (h : Bellman.Good p q B K) (hc : p.HolderConjugate q) (f v : CC n) :
    0 ≤ charge h hc f v := J_nonneg fun x => h.lower (f x) (v x)

lemma step_fixed (z : Space n) (f : CC n) : J (step z f) = J f := by
  change J ((1/2 : ℝ) • (f + shift z f)) = _
  rw [map_smul,map_add,J_sh,smul_eq_mul]
  ring

lemma charge_loss (h : Bellman.Good p q B K) (hc : p.HolderConjugate q) (z : Space n)
    (f v : CC n) :
    |J (diff z f * diff z v)| ≤
      8 * (charge h hc f v - charge h hc (step z f) (step z v)) := by
  let w := step z (joint h hc f v) - joint h hc (step z f) (step z v)
  have eq : J ((8:ℝ) • w) =
      8 * (charge h hc f v - charge h hc (step z f) (step z v)) := by
    unfold w
    rw [map_smul, smul_eq_mul, map_sub, step_fixed]
    rfl
  have hb (x : Space n) : |(diff z f * diff z v) x| ≤ ((8:ℝ) • w) x := by
    change |(f (x+z)-f x)*(v (x+z)-v x)| ≤ 8 *
      (step z (joint h hc f v) x - B (step z f x) (step z v x))
    rw [step_apply, step_apply,step_apply]
    have e := h.defect (f x) (f (x+z)) (v x) (v (x+z))
    rw [show (f x-f (x+z))*(v x-v (x+z)) =
        (f (x+z)-f x)*(v (x+z)-v x) by ring] at e
    exact e
  rw [← eq,abs_le,← map_neg]
  exact ⟨J_mono fun x => (abs_le.mp (hb x)).1, J_mono fun x => (abs_le.mp (hb x)).2⟩

end Elliptic471534.Shift
end

open MeasureTheory Set Filter Topology CompactlySupported
open scoped ENNReal NNReal Real BigOperators
noncomputable section
namespace Elliptic471534.Shift
open OMA.S_mo_471534

variable {n : ℕ}

variable {ι : Type} [Fintype ι] {p q K : ℝ} {B : ℝ → ℝ → ℝ}

/-- Energy after an arbitrary common sequence of averages. Each direction
is charged separately, so its cross term can be estimated by the midpoint
defect. The final quadratic penalty will go to zero. -/
def pot (h : Bellman.Good p q B K) (hc : p.HolderConjugate q)
    (a : ℝ) (f : CC n) (g : ι → CC n) (v : CC n) : ℝ :=
  J (f*v) - 2 * (∑ i, charge h hc (g i) v) - a * J (v*v)

lemma pot_le (h : Bellman.Good p q B K) (hc : p.HolderConjugate q)
    {a : ℝ} (ha : 0 ≤ a) (f : CC n) (g : ι → CC n) (v : CC n) :
    pot h hc a f g v ≤ J (f*v) := by
  unfold pot
  have h1 : 0 ≤ ∑ i, charge h hc (g i) v := Finset.sum_nonneg fun _ _ =>
    charge_nonneg h hc _ _
  linarith only [h1,mul_nonneg ha (sq_pos v)]

lemma pot_step (h : Bellman.Good p q B K) (hc : p.HolderConjugate q)
    (a : ℝ) (f : CC n) (g : ι → CC n) (v : CC n) (z : Space n) (i : ι) :
    4 * (pot h hc a f g v - pot h hc a (step z f) (fun i => step z (g i)) (step z v)) ≤
      J (d2 z (f - g i) * v) - a * J (diff z v * diff z v) := by
  have h1 := charge_loss h hc z (g i) v
  have h2 := Finset.single_le_sum (f := fun j => charge h hc (g j) v -
      charge h hc (step z (g j)) (step z v)) (s := Finset.univ)
      (fun j _ => by
        linarith only [charge_loss h hc z (g j) v, abs_nonneg (J (diff z (g j) * diff z v))]) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at h2
  have eq : diff z (f - g i) = diff z f - diff z (g i) := by
    simp only [diff, map_sub]
    abel
  rw [← differences,eq,sub_mul,map_sub]
  unfold pot
  linarith only [(le_abs_self _).trans h1,h2,step_loss z f v,
    congrArg (a * ·) (step_loss z v v)]

def residual (z : ι → Space n) (f : CC n) (g : ι → CC n) := ∑ i, d2 (z i) (f - g i)

lemma pot_sum (h : Bellman.Good p q B K) (hc : p.HolderConjugate q)
    {a : ℝ} (ha : 0 ≤ a) (f : CC n) (g : ι → CC n) (v : CC n) (z : ι → Space n) (j : ι) :
    (∑ i, 4 * (pot h hc a f g v -
        pot h hc a (step (z i) f) (fun b => step (z i) (g b)) (step (z i) v))) ≤
      J (residual z f g * v) - a * J (diff (z j) v * diff (z j) v) := by
  refine (Finset.sum_le_sum (fun i _ => pot_step h hc a f g v (z i) i)).trans ?_
  rw [Finset.sum_sub_distrib, residual, Finset.sum_mul,map_sum,← Finset.mul_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => J (diff (z i) v * diff (z i) v))
      (fun _ _ => sq_pos _) (Finset.mem_univ j)) ha) _

lemma young_step (a : ℝ) (z : Space n) (u v : CC n) :
    2*a*J (diff z u * v) ≤ a^2 * J (u*u) + J (diff z v * diff z v) := by
  have e : J (diff z u * v) = -J (shift z u * diff z v) := by
    rw [diff, diff, sub_mul, mul_sub,map_sub,map_sub,pair_sh]
    ring
  have eq : J ((a • shift z u + diff z v) * (a • shift z u + diff z v)) =
      a^2 * J (u*u) + 2*a*J (shift z u * diff z v) + J (diff z v * diff z v) := by
    simp only [add_mul, mul_add, smul_mul_assoc,mul_smul_comm,map_add,map_smul,
      smul_eq_mul,pair_sh, mul_comm (diff z v) (shift z u)]
    ring
  rw [e]
  linarith only [eq,sq_pos (a • shift z u + diff z v)]

/-- A discrete maximum principle. It suffices to increase a bounded
functional of the averaging history whenever that functional is too large. -/
lemma maximum {α : Type} (P : List α → ℝ) (z : ι → α) (bd : BddAbove (Set.range P))
    {b c : ℝ} (hc : 0 < c)
    (h : ∀ s, c * P s + (∑ i, 4*(P s - P (z i :: s))) ≤ b) : c * P [] ≤ b := by
  let S := sSup (Set.range P)
  have hs (s : List α) : P s ≤ S := le_csSup bd (Set.mem_range_self _)
  let N := (Fintype.card ι : ℝ)
  have hn : 0 ≤ N := by unfold N; positivity
  have hl : 0 < c+4*N := by positivity
  have he : S ≤ (b+4*N*S)/(c+4*N) := by
    apply csSup_le (range_nonempty P)
    rintro _ ⟨s,rfl⟩
    have hlo : N*(4*(P s - S)) ≤ ∑ i, 4*(P s-P (z i :: s)) := by
      have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        show 4*(P s-S) ≤ 4*(P s-P (z i :: s)) by linarith only [hs (z i :: s)])
      simpa [N] using H
    rw [le_div_iff₀ hl]
    linarith only [h s,hlo]
  rw [le_div_iff₀ hl] at he
  linarith only [he,mul_le_mul_of_nonneg_left (hs []) hc.le]

/-- Use one direction in which f is approximately a first difference.
This gives a strict term in the supremum inequality. The errors are uniform
over all averaging histories, with no uniform bound on their supports. -/
lemma discrete (h : Bellman.Good p q B K) (hc : p.HolderConjugate q)
    (f u : CC n) (g : ι → CC n) (v : CC n) (z : ι → Space n) (j : ι)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h1 : ∀ x, |(t • f - diff (z j) u) x| ≤ a*t)
    (h2 : ∀ x, |residual z f g x| ≤ a^3*t^2) :
    2 * pot h hc a f g v ≤ a * (3*J (mag v) + J (u*u)) := by
  let P := fun s => pot h hc a (mix s f) (fun i => mix s (g i)) (mix s v)
  have hp (s) : P s ≤ J (mix s f * mix s v) := pot_le h hc ha.le _ _ _
  have bd : BddAbove (Set.range P) := by
    obtain ⟨L,hL⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    refine ⟨L * J (mag v),?_⟩
    rintro _ ⟨s,rfl⟩
    refine (hp s).trans ((le_abs_self _).trans ?_)
    exact (abs_bound (mix_bound hL s) _).trans (mul_le_mul_of_nonneg_left (mix_mag v s) hL0)
  have stepBd (s) :
      (2*a^2*t^2) * P s + (∑ i, 4*(P s-P (z i :: s))) ≤
        a^3*t^2*(3*J (mag v)+J (u*u)) := by
    let w := mix s v
    let y := mix s u
    let x := mix s f
    let b := fun i => mix s (g i)
    have e1 : t * J (x*w) - J (diff (z j) y * w) ≤ a*t*J (mag v) := by
      have hb := (le_abs_self _).trans ((abs_bound (mix_bound h1 s) w).trans
        (mul_le_mul_of_nonneg_left (mix_mag v s) (by positivity)))
      rw [map_sub,map_smul,mix_diff,sub_mul,smul_mul_assoc,map_sub,map_smul,
        smul_eq_mul] at hb
      exact hb
    have e2 : J (residual z x b * w) ≤ a^3*t^2*J (mag v) := by
      have hb := (le_abs_self _).trans ((abs_bound (mix_bound h2 s) w).trans
        (mul_le_mul_of_nonneg_left (mix_mag v s) (by positivity)))
      simp only [residual,map_sum,mix_d2,map_sub] at hb
      exact hb
    have hp1 : P s ≤ J (x*w) := hp s
    have hp2 : (∑ i, 4*(P s-P (z i :: s))) ≤
        J (residual z x b * w) - a * J (diff (z j) w * diff (z j) w) :=
      pot_sum h hc ha.le x b w z j
    have hy : J (y*y) ≤ J (u*u) := mix_sq u s
    linarith only [hp2,e2,mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 2*a^2*t^2),
      mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2*a^2*t),
      mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ a^3*t^2),
      mul_le_mul_of_nonneg_left (young_step (a*t) (z j) y w) ha.le]
  have hmax := maximum P z bd (by positivity : 0 < 2*a^2*t^2) stepBd
  change 2*a^2*t^2*pot h hc a f g v ≤ _ at hmax
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a^2*t^2)
  linarith only [hmax]

def Approx (f u : CC n) (g : ι → CC n) (j : ι) :=
  ∀ a : ℝ, 0 < a → ∃ (t : ℝ) (z : ι → Space n), 0 < t ∧
    (∀ x, |(t • f - diff (z j) u) x| ≤ a*t) ∧
    (∀ x, |residual z f g x| ≤ a^3*t^2)

lemma discrete_limit (h : Bellman.Good p q B K) (hc : p.HolderConjugate q)
    (f u : CC n) (g : ι → CC n) (v : CC n) (j : ι) (e : Approx f u g j) :
    J (f*v) ≤ 2 * ∑ i, charge h hc (g i) v := by
  let d := J (f*v) - 2 * ∑ i, charge h hc (g i) v
  let C := 3*J (mag v) + J (u*u) + 2 * J (v*v)
  by_contra! hneg
  have hd : 0 < d := sub_pos.mpr hneg
  have hm : 0 ≤ J (mag v) := J_nonneg fun x => abs_nonneg (v x)
  have hc0 : 0 < C+1 := by unfold C; linarith only [hm,sq_pos u,sq_pos v]
  let a := d / (C+1)
  have ha : 0 < a := div_pos hd hc0
  obtain ⟨t,z,ht,h1,h2⟩ := e a ha
  have hi := discrete h hc f u g v z j ha ht h1 h2
  have he : a*(C+1) = d := div_mul_cancel₀ d hc0.ne'
  change 2*(d - a * J (v*v)) ≤ _ at hi
  unfold C at he
  linarith only [hi,he,ha,hd]

def N (p : ℝ) (f : CC n) := lpNorm f (ENNReal.ofReal p) volume

lemma mass (hp : 0 < p) (f : CC n) : N p f ^ p = ∫ x, |f x|^p := by
  rw [N, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top (f := ⇑f) f.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    Real.rpow_inv_rpow (integral_nonneg (fun _ => by positivity)) hp.ne']
  simp [Real.norm_eq_abs]

lemma mass_int (hp : 0 < p) (f : CC n) : Integrable (fun x => |f x| ^ p) := by
  have h1 : MemLp f (ENNReal.ofReal p) volume :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  simpa [Real.norm_eq_abs, hp.le] using
    h1.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top

lemma charge_upper (h : Bellman.Good p q B K) (hc : p.HolderConjugate q) (f v : CC n) :
    charge h hc f v ≤ K * (N p f^p + N q v^q) := by
  rw [mass hc.pos,mass hc.symm.pos, ← integral_add (mass_int hc.pos f)
    (mass_int hc.symm.pos v), ← integral_const_mul]
  exact integral_mono (joint h hc f v).integrable
    (((mass_int hc.pos f).add (mass_int hc.symm.pos v)).const_mul K) (fun x => h.upper _ _)

lemma maximizing (hc : p.HolderConjugate q) (f : CC n) {a : ℝ} (ha : 0 < a) :
    ∃ v : CC n, J (f*v) = a * N p f^p ∧ N q v ^ q = a^q * N p f^p := by
  let w := fun t : ℝ => a*((max t 0)^(p-1) - (max (-t) 0)^(p-1))
  have hw : Continuous w :=
    continuous_const.mul (((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr hc.sub_one_pos.le)).sub
        ((continuous_id.neg.max continuous_const).rpow_const (fun _ => Or.inr hc.sub_one_pos.le)))
  let v : CC n := ⟨⟨w ∘ f, hw.comp f.continuous⟩, f.hasCompactSupport.comp_left
    (show w 0 = 0 by simp [w])⟩
  have eq (x) : v x = a * extremizer p (f x) := by
    change w (f x) = _
    by_cases hx : f x < 0
    · simp [w,extremizer,hx,max_eq_right hx.le,max_eq_left (neg_nonneg.mpr hx.le),
        Real.zero_rpow hc.sub_one_ne_zero, Real.norm_eq_abs, abs_of_neg hx]
    · have hx' := le_of_not_gt hx
      simp [w,extremizer,hx,max_eq_left hx',max_eq_right (neg_nonpos.mpr hx'),
        Real.zero_rpow hc.sub_one_ne_zero, Real.norm_eq_abs, abs_of_nonneg hx']
  refine ⟨v,?_,?_⟩
  · rw [mass hc.pos,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change f x * v x = _
    rw [eq,mul_left_comm,extremizer_mul hc.lt,Real.norm_eq_abs]
  · rw [mass hc.symm.pos,mass hc.pos,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change |v x| ^ q = a ^ q * |f x| ^ p
    rw [eq,abs_mul,abs_of_pos ha,← Real.norm_eq_abs (extremizer _ _),extremizer_norm,
      Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul (norm_nonneg _),
      hc.sub_one_mul_conj,Real.norm_eq_abs]

theorem bound (ι : Type) [Fintype ι] (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f u : CC n) (g : ι → CC n) (j : ι), Approx f u g j →
      ∀ M : ℝ, 0 ≤ M → (∀ i, N p (g i) ≤ M) → N p f ≤ C * M := by
  let q := Real.conjExponent p
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  obtain ⟨B,K,h⟩ := Bellman.exists_good hc
  let L := 2*(Fintype.card ι : ℝ)*K
  have hl : 0 ≤ L := by have := h.pos; unfold L; positivity
  let a := ((2*L+1)⁻¹)^((q-1)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have he : 2*L*a^q ≤ a := by
    have h0 : a^(q-1) = (2*L+1)⁻¹ :=
      Real.rpow_inv_rpow (by positivity) hc.symm.sub_one_ne_zero
    have h1 : a^q = (2*L+1)⁻¹*a := by
      rw [← h0,← Real.rpow_add_one ha.ne',sub_add_cancel]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right (show 2*L*(2*L+1)⁻¹ ≤ 1 by
      rw [← div_eq_mul_inv,div_le_one (by positivity : 0 < 2*L+1)]; linarith) ha.le
    linarith
  refine ⟨(2*L/a)^(p⁻¹), by positivity, fun f u g j e M hm hg => ?_⟩
  obtain ⟨v,hv,hv'⟩ := maximizing hc f ha
  have ht := discrete_limit h hc f u g v j e
  have hi : a*N p f^p ≤ L*(M^p + a^q*N p f^p) := by
    rw [← hv,← hv']
    refine ht.trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (charge_upper h hc (g i) v).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (Real.rpow_le_rpow lpNorm_nonneg (hg i) hc.nonneg) _) h.pos))
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤2)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,L]
    ring
  have hn : 0 ≤ N p f := lpNorm_nonneg
  rw [← Real.rpow_le_rpow_iff hn (by positivity) hc.pos,Real.mul_rpow (by positivity) hm,
    Real.rpow_inv_rpow (by positivity) hc.ne_zero,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [hi,mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hn p)]

end Elliptic471534.Shift
end

open MeasureTheory Set Filter Topology CompactlySupported
open scoped ENNReal NNReal Real BigOperators
noncomputable section
namespace Elliptic471534.Shift
open OMA.S_mo_471534

variable {n : ℕ}

def Along (d : Space n) (f g : CC n) : Prop :=
  ∀ (x : Space n) (s : ℝ), HasDerivAt (fun h : ℝ => f (x + h • d)) (g (x + s • d)) s

lemma close (f : CC n) (d : Space n) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (x : Space n) (s : ℝ), |s| ≤ t → |f (x+s • d) - f x| ≤ a := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous) a ha
  have hlim : Tendsto (fun t : ℝ => t * ‖d‖) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using hid.mul_const ‖d‖
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with t ht x s hs
  have hb : dist (x+s • d) x < δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_lt ht
  simpa only [Real.dist_eq] using (h hb).le

lemma first_diff {f g : CC n} {d : Space n} (h : Along d f g) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x, |(t • g - diff (t • d) f) x| ≤ a*t := by
  filter_upwards [close g d ha, self_mem_nhdsWithin] with t ht ht0 x
  have ht' : 0 < t := ht0
  have hc : Continuous (fun s : ℝ => f (x+s • d)) := continuous_iff_continuousAt.mpr
    fun s => (h x s).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ (fun s => g (x+s • d)) ht'
    hc.continuousOn (fun s _ => h x s)
  simp only [zero_smul, add_zero, sub_zero] at he
  rw [eq_div_iff ht'.ne'] at he
  change |t*g x - (f (x+t • d)-f x)| ≤ _
  rw [← he,mul_comm t,← sub_mul,abs_mul,abs_sub_comm,abs_of_pos ht']
  exact mul_le_mul_of_nonneg_right
    (ht x s ((abs_of_pos hs.1).trans_le hs.2.le)) ht'.le

lemma second_diff {f g u : CC n} {d : Space n} (h : Along d f g) (k : Along d g u)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x, |d2 (t • d) f x + t^2 * u x| ≤ a*t^2 := by
  filter_upwards [close u d (half_pos ha), self_mem_nhdsWithin] with t ht ht0 x
  have ht' : 0 < t := ht0
  let F := fun s : ℝ => f (x+s • d) + f (x+(-s) • d) - s^2*u x
  let G := fun s : ℝ => g (x+s • d) - g (x+(-s) • d) - 2*s*u x
  have hD (s : ℝ) : HasDerivAt F (G s) s := by
    have hh : HasDerivAt (fun t : ℝ => f (x+(-t) • d))
        (g (x+(-s) • d) * -1) s :=
      (h x (-s)).comp s (hasDerivAt_id' s).neg
    have he := ((h x s).add hh).sub (((hasDerivAt_id' s).fun_pow 2).mul_const (u x))
    simpa [F,G, sub_eq_add_neg,Pi.add_def,Pi.neg_def] using! he
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hD s).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F G ht' hc.continuousOn (fun r _ => hD r)
  rw [sub_zero,eq_div_iff ht'.ne'] at he
  have hc' : Continuous (fun r : ℝ => g (x+r • d)) := continuous_iff_continuousAt.mpr
    fun r => (k x r).continuousAt
  have hl : -s < s := neg_lt_self hs.1
  obtain ⟨r,hr,hg⟩ := exists_hasDerivAt_eq_slope _ (fun r => u (x+r • d)) hl
    hc'.continuousOn (fun r _ => k x r)
  rw [eq_div_iff (sub_pos.mpr hl).ne'] at hg
  have hs' := ht x r (le_trans (abs_le.mpr ⟨hr.1.le,hr.2.le⟩) hs.2.le)
  have hG : G s = 2*s*(u (x+r • d)-u x) := by
    unfold G
    linarith only [hg]
  have ht2 : d2 (t • d) f x + t^2*u x = -(G s * t) := by
    rw [he]
    change f x + f x - f (x+t • d) - f (x+ -(t • d)) + t^2*u x = _
    simp only [F,neg_smul,neg_zero,zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0)]
    ring
  rw [ht2,hG,abs_neg,abs_mul,abs_mul,abs_of_pos (mul_pos zero_lt_two hs.1),abs_of_pos ht']
  calc
    _ ≤ 2*t*(a/2)*t := by gcongr; exact hs.2.le
    _ = _ := by ring

def forget : Tests n →ₗ[ℝ] CC n where
  toFun f := ⟨⟨f,f.continuous⟩, f.hasCompactSupport⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def D (d : Space n) : Tests n →L[ℝ] Tests n := TestFunction.lineDerivCLM ℝ d

lemma D_apply (d : Space n) (u : Tests n) (x : Space n) :
    D d u x = fderiv ℝ u x d := by
  rw [D, TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ le_top]

lemma along (d : Space n) (u : Tests n) : Along d (forget u) (forget (D d u)) := by
  intro x s
  have hd : HasDerivAt (fun r : ℝ => x+r • d) d s := by
    simpa only [one_smul] using (((hasDerivAt_id' s).smul_const d).const_add x)
  change HasDerivAt (fun r : ℝ => u (x+r • d)) (D d u (x+s • d)) s
  rw [D_apply]
  exact ((u.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hd

variable {ι : Type} [Fintype ι]

/-- Uniform first and second differences recover the differential identity.
For each error tolerance, one common positive step works in every direction. -/
lemma approx_of_equation (d : ι → Space n) (j : ι) (f u : Tests n) (g : ι → Tests n)
    (hf : D (d j) u = f)
    (he : ∑ i, D (d i) (D (d i) (f-g i)) = 0) :
    Approx (forget f) (forget u) (fun i => forget (g i)) j := by
  intro a ha
  have : Nonempty ι := ⟨j⟩
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let b := a^3 / (Fintype.card ι : ℝ)
  have hb : 0 < b := by unfold b; positivity
  let w := fun i => D (d i) (D (d i) (f-g i))
  have hsum : ∑ i, forget (w i) = 0 := by
    rw [← map_sum,show ∑ i, w i = 0 from he,map_zero]
  have h1 := first_diff (along (d j) u) ha
  rw [hf] at h1
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i x,
      |d2 (t • d i) (forget (f-g i)) x + t^2 * forget (w i) x| ≤ b*t^2 :=
    eventually_all.mpr fun i => second_diff (along (d i) (f-g i))
      (along (d i) (D (d i) (f-g i))) hb
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hfirst,hsecond,ht⟩ := (h1.and (h2.and hp)).exists
  refine ⟨t,fun i => t • d i, ht,hfirst, fun x => ?_⟩
  have eq : (∑ i, forget (w i) x) = 0 := by
    rw [← CompactlySupportedContinuousMap.sum_apply,hsum]
    rfl
  have hu := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hsecond i x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,eq,mul_zero,add_zero, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hu
  simp only [map_sub] at hu
  simp only [residual, CompactlySupportedContinuousMap.sum_apply]
  refine hu.trans_eq ?_
  unfold b
  field_simp

def tn (q : ℝ) (u : Tests n) := lpNorm u (ENNReal.ofReal q) (ballVol n)

lemma norm_forget (q : ℝ) (u : Tests n) : N q (forget u) = tn q u := by
  have eq : (unitBall n : Set (Space n)).indicator u = u :=
    Set.indicator_eq_self.mpr ((subset_tsupport _).trans u.tsupport_subset)
  change lpNorm u (ENNReal.ofReal q) volume = lpNorm u (ENNReal.ofReal q) (ballVol n)
  rw [← toReal_eLpNorm u.aestronglyMeasurable, ← toReal_eLpNorm u.aestronglyMeasurable,ballVol,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (unitBall n).isOpen.measurableSet, eq]

/-- L^q estimate for a finite sum of directional squares on compact tests.
No multiplier theorem, convolution kernel or elliptic regularity is assumed. -/
theorem direction_bound (ι : Type) [Fintype ι] {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ι → Space n) (j : ι) (f u : Tests n) (g : ι → Tests n),
      D (d j) u = f → (∑ i, D (d i) (D (d i) (f-g i))) = 0 →
        ∀ M : ℝ, 0 ≤ M → (∀ i, tn q (g i) ≤ M) → tn q f ≤ C*M := by
  obtain ⟨C,hC,h⟩ := bound (n := n) ι hq
  refine ⟨C,hC,fun d j f u g hf he M hm hg => ?_⟩
  rw [← norm_forget]
  apply h _ _ _ _ (approx_of_equation d j f u g hf he) M hm
  intro i
  rw [norm_forget]
  exact hg i

end Elliptic471534.Shift
end

/-! ## Constant-coefficient div–curl estimate by polarization -/

open MeasureTheory Set Filter Topology CompactlySupported
open scoped ENNReal NNReal Real BigOperators
noncomputable section
namespace Elliptic471534.Shift
open OMA.S_mo_471534

variable {n : ℕ}

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def elliptic (m : ℝ) (A : Mat n) : Prop :=
  ∀ x : Fin n → ℝ, m * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, A i j * x i * x j

def atPoint (a : Coeff n) (x : Space n) : Mat n := fun i j => a i j x

lemma elliptic_ae {a : Coeff n} (he : UniformlyElliptic a) :
    ∃ m : ℝ, 0 < m ∧ ∀ᵐ x ∂ballVol n, elliptic m (atPoint a x) := by
  obtain ⟨m,_,hm,_,hh⟩ := he
  refine ⟨m,hm,?_⟩
  filter_upwards [hh] with x hx
  intro v
  have hv := (hx (WithLp.toLp 2 v)).1
  rw [EuclideanSpace.norm_sq_eq] at hv
  simpa only [atPoint, WithLp.ofLp_toLp, Real.norm_eq_abs,sq_abs] using hv

def symm (A : Mat n) (i j : Fin n) := (A i j + A j i)/2

lemma swap_sum (A : Mat n) (x : Fin n → ℝ) :
    (∑ i, ∑ j, symm A i j * x i * x j) = ∑ i, ∑ j, A i j * x i * x j := by
  have eq : (∑ i, ∑ j, A j i * x i * x j) = ∑ i, ∑ j, A i j * x i * x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [symm,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
  rw [eq]
  ring

open scoped MatrixOrder in
lemma gram {R : Mat n} (hs : ∀ i j, R j i = R i j)
    (hq : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, R i j * x i * x j) :
    ∃ r : Fin n → Space n, ∀ i j, ∑ k, (r k i * r k j) = R i j := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of R
  have h : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec,Matrix.isHermitian_iff_isSymm]
    refine ⟨?_,fun x => ?_⟩
    · ext i j
      exact hs i j
    · simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
      apply (hq x).trans_eq
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change R i j * x i * x j = x i * (R i j * x j)
      ring
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun k => WithLp.toLp 2 (T k), fun i j => ?_⟩
  change (∑ k, T k i * T k j) = M i j
  rw [hT,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  simp

def weight (n : ℕ) (m : ℝ) := 4 * n / m

lemma factor {A : Mat n} {m : ℝ} (hm : 0 < m) (he : elliptic m A) :
    ∃ r : Fin n → Space n, ∀ i j, ∑ k, (r k i * r k j) =
      weight n m * symm A i j - if i = j then 4*(n:ℝ) else 0 := by
  apply gram
  · intro i j
    simp [symm,eq_comm,add_comm]
  intro x
  have h : weight n m * (m * (∑ i, x i ^2)) ≤
      weight n m * (∑ i, ∑ j, symm A i j * x i * x j) :=
    mul_le_mul_of_nonneg_left ((he x).trans_eq (swap_sum A x).symm)
      (by unfold weight; positivity)
  have hh : weight n m * m = 4 * (n:ℝ) := div_mul_cancel₀ _ hm.ne'
  rw [← mul_assoc,hh] at h
  simp only [sub_mul, Finset.sum_sub_distrib,ite_mul, zero_mul, Finset.sum_ite_eq,Finset.mem_univ,
    if_true]
  apply sub_nonneg.mpr
  simpa only [Finset.mul_sum,← mul_assoc, sq] using h

def axis (i : Fin n) : Space n := EuclideanSpace.single i 1

lemma D_add (d e : Space n) (u : Tests n) : D (d+e) u = D d u + D e u := by
  ext x
  simp only [D_apply,FunLike.coe_add,Pi.add_apply,map_add]

lemma D_sub (d e : Space n) (u : Tests n) : D (d-e) u = D d u - D e u := by
  ext x
  simp only [D_apply,FunLike.coe_sub,Pi.sub_apply,map_sub]

lemma D_axis (i : Fin n) : D (axis i) = part i := rfl

lemma D_expand (d : Space n) (u : Tests n) :
    D d u = ∑ i, d i • part i u := by
  ext x
  have eq : (∑ i : Fin n, d i • axis i) = d := by
    ext i
    simp [axis, Pi.single_apply]
  rw [D_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    part_eq,coordinateDerivative]
  exact (congrArg (fun y => fderiv ℝ u x y) eq.symm).trans
    (by simp only [map_sum,map_smul,axis])

def L (A : Mat n) (u : Tests n) := ∑ i, ∑ j, A i j • part j (part i u)

lemma rows (r : Fin n → Space n) (u : Tests n) :
    (∑ k, D (r k) (D (r k) u)) = L (fun i j => ∑ k, r k i * r k j) u := by
  have eq (d : Space n) : D d (D d u) = ∑ i, ∑ j, (d i * d j) • part j (part i u) := by
    rw [D_expand d u, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, D_expand,Finset.smul_sum]
    simp only [mul_smul]
  simp_rw [eq]
  rw [Finset.sum_comm]
  unfold L
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

lemma L_symm (A : Mat n) (u : Tests n) : L (symm A) u = L A u := by
  have h : (∑ i, ∑ j, A j i • part j (part i u)) = L A u := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [two_diff]
  have eq (i j : Fin n) : symm A i j • part j (part i u) =
      (1/2 : ℝ) • (A i j • part j (part i u) + A j i • part j (part i u)) := by
    unfold symm
    module
  unfold L
  simp only [eq,← Finset.smul_sum,Finset.sum_add_distrib]
  rw [h]
  unfold L
  module

abbrev Ix (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n

def dirs (r : Fin n → Space n) : Ix n → Space n
  | .inl (i,j) => axis i + axis j
  | .inr (.inl (i,j)) => axis i - axis j
  | .inr (.inr k) => r k

def traceD (u : Tests n) := ∑ i, part i (part i u)

lemma axis_squares (u : Tests n) :
    (∑ i, ∑ j, D (axis i + axis j) (D (axis i + axis j) u)) +
    (∑ i, ∑ j, D (axis i - axis j) (D (axis i - axis j) u)) =
    (4*(n:ℝ)) • traceD u := by
  have pair (i j : Fin n) :
      D (axis i + axis j) (D (axis i + axis j) u) +
      D (axis i - axis j) (D (axis i - axis j) u) =
      (2:ℝ) • part i (part i u) + (2:ℝ) • part j (part j u) := by
    simp only [D_add,D_sub,D_axis,map_add,map_sub]
    module
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib,pair]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,traceD]
  module

lemma directions_eq {A : Mat n} {m : ℝ} (hm : 0 < m) (he : elliptic m A) :
    ∃ r : Fin n → Space n, ∀ u : Tests n,
      ∑ i, D (dirs r i) (D (dirs r i) u) = weight n m • L A u := by
  obtain ⟨r,hr⟩ := factor hm he
  refine ⟨r,fun u => ?_⟩
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,dirs]
  rw [← add_assoc,axis_squares, rows]
  have eq : L (fun i j => ∑ k, r k i * r k j) u =
      weight n m • L (symm A) u - (4*(n:ℝ)) • traceD u := by
    unfold L traceD
    simp only [hr, sub_smul, Finset.sum_sub_distrib, ite_smul,zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum,mul_smul]
  rw [eq, L_symm]
  abel

abbrev FieldT (n : ℕ) := Fin n → Tests n
def divA (A : Mat n) (v : FieldT n) := ∑ i, ∑ j, A i j • part j (v i)
def rot (v : FieldT n) (i k : Fin n) := part i (v k) - part k (v i)
def rhs (A : Mat n) (v : FieldT n) (k j : Fin n) : Tests n :=
  (if j = k then divA A v else 0) + ∑ i, A i j • rot v i k

lemma div_rhs (A : Mat n) (v : FieldT n) (k : Fin n) :
    (∑ j, part j (rhs A v k j)) = L A (v k) := by
  have e : (∑ j, part j (if j = k then divA A v else 0)) = part k (divA A v) := by
    simp [apply_ite (part _)]
  simp only [rhs,map_add,Finset.sum_add_distrib,e]
  simp only [map_sum]
  rw [Finset.sum_comm (f := fun j i => part j (A i j • rot v i k))]
  unfold divA L
  simp only [map_sum,map_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rot, map_sub,two_diff (v i) k j]
  module

lemma L_rhs (A : Mat n) (v : FieldT n) (k l : Fin n) :
    ∑ j, part l (part j (rhs A v k j)) = L A (part l (v k)) := by
  rw [← map_sum,div_rhs]
  unfold L
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [two_diff _ l j,two_diff _ l i]

def pack (c : ℝ) (l : Fin n) (g : FieldT n) : Ix n → Tests n
  | .inl (i,j) => if i = l then (c/4) • g j else 0
  | .inr (.inl (i,j)) => if i = l then -((c/4) • g j) else 0
  | .inr (.inr _) => 0

lemma pack_eq (c : ℝ) (l : Fin n) (g : FieldT n) (r : Fin n → Space n) :
    ∑ i, D (dirs r i) (D (dirs r i) (pack c l g i)) =
      c • ∑ j, part l (part j (g j)) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,dirs,pack,map_zero,
    Finset.sum_const_zero,add_zero]
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single l]
  · rw [← Finset.sum_add_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [if_true,D_add,D_sub,D_axis,map_neg,map_add,map_sub,map_smul]
    rw [two_diff (g j) j l]
    module
  · intro i _ hi
    simp [hi]
  · simp

/-- Encode all mixed derivatives using the sum and difference of basis
vectors. The remaining positive semidefinite part supplies additional
directions with zero data. -/
lemma eq_system {m : ℝ} {A : Mat n} (hm : 0 < m) (he : elliptic m A) :
    ∃ r : Fin n → Space n, ∀ (v : FieldT n) (k l : Fin n),
      (∑ i, D (dirs r i) (D (dirs r i)
        (part l (v k) - pack (weight n m) l (rhs A v k) i))) = 0 := by
  obtain ⟨r,h⟩ := directions_eq hm he
  refine ⟨r, fun v k l => ?_⟩
  simp only [map_sub, Finset.sum_sub_distrib,h,pack_eq,L_rhs, sub_self]

lemma tn_nonneg (q : ℝ) (f : Tests n) : 0 ≤ tn q f := lpNorm_nonneg

@[simp] lemma tn_zero (q : ℝ) : tn q (0 : Tests n) = 0 := by
  simp [tn]

@[simp] lemma tn_smul (q c : ℝ) (f : Tests n) : tn q (c • f) = |c| * tn q f := by
  simp only [tn,FunLike.coe_smul,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]

@[simp] lemma tn_neg (q : ℝ) (f : Tests n) : tn q (-f) = tn q f := by
  rw [tn,tn,FunLike.coe_neg,lpNorm_neg]

lemma E_one {q : ℝ} (hq : 1 < q) : 1 ≤ ENNReal.ofReal q := by
  simpa using ENNReal.ofReal_le_ofReal hq.le

lemma tn_add {q : ℝ} (hq : 1 < q) (f g : Tests n) : tn q (f+g) ≤ tn q f + tn q g := by
  simp only [tn, FunLike.coe_add]
  exact lpNorm_add_le (test_mem _ _) (E_one hq)

lemma tn_sum {q : ℝ} (hq : 1 < q) {ι : Type} [Fintype ι] (f : ι → Tests n) :
    tn q (∑ i, f i) ≤ ∑ i, tn q (f i) := by
  unfold tn
  rw [FunLike.coe_sum]
  exact lpNorm_sum_le (fun _ _ => test_mem _ _) (E_one hq)

lemma pack_bound (c : ℝ) (l : Fin n) (g : FieldT n) (q M : ℝ) (hm : 0 ≤ M)
    (hg : ∀ j, tn q (g j) ≤ M) : ∀ i, tn q (pack c l g i) ≤ |c/4| * M := by
  rintro (⟨i,j⟩ | (⟨i,j⟩ | k))
  · by_cases h : i = l
    · simp only [pack, if_pos h, tn_smul]
      exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
    · simp only [pack,if_neg h,tn_zero]; positivity
  · by_cases h : i = l
    · simp only [pack, if_pos h,tn_neg,tn_smul]
      exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
    · simp only [pack,if_neg h,tn_zero]; positivity
  · simp only [pack,tn_zero]; positivity

lemma rhs_bound {A : Mat n} {R : ℝ} (hR : 0 ≤ R) (hA : ∀ i j, |A i j| ≤ R)
    {q : ℝ} (hq : 1 < q) (v : FieldT n) {M : ℝ} (hm : 0 ≤ M)
    (hd : tn q (divA A v) ≤ M) (hr : ∀ i j, tn q (rot v i j) ≤ M) (k j : Fin n) :
    tn q (rhs A v k j) ≤ (1+n*R)*M := by
  have h1 : tn q (if j = k then divA A v else 0) ≤ M := by
    split
    · exact hd
    · rwa [tn_zero]
  refine (tn_add hq _ _).trans (le_trans (add_le_add h1 (tn_sum hq _)) ?_)
  have h2 (i : Fin n) : tn q (A i j • rot v i k) ≤ R*M := by
    rw [tn_smul]
    exact mul_le_mul (hA i j) (hr i k) (tn_nonneg _ _) hR
  refine (add_le_add le_rfl (Finset.sum_le_sum fun i _ => h2 i)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Uniform constant-coefficient divergence and curl estimate on the unit ball.
Only the quadratic lower bound and the entrywise upper bound are used. -/
theorem gaffney (n : ℕ) {m R q : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hq : 1 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Mat n), elliptic m A → (∀ i j, |A i j| ≤ R) →
      ∀ (v : FieldT n) (M : ℝ), 0 ≤ M → tn q (divA A v) ≤ M →
        (∀ i j, tn q (rot v i j) ≤ M) → ∀ k l, tn q (part l (v k)) ≤ K*M := by
  obtain ⟨C,hC,H⟩ := direction_bound (n := n) (Ix n) hq
  refine ⟨C*|weight n m/4| * (1+n*R)+1, by positivity,
    fun A he hA v M hM hd hr k l => ?_⟩
  obtain ⟨r,h⟩ := eq_system hm he
  have h1 : D (dirs r (.inl (l,l))) ((1/2:ℝ) • v k) = part l (v k) := by
    simp only [dirs,D_add,D_axis,map_smul]
    module
  have h2 := pack_bound (weight n m) l (rhs A v k) q ((1+n*R)*M) (by positivity)
    (rhs_bound hR hA hq v hM hd hr k)
  have h3 := H (dirs r) (.inl (l,l)) _ _ _ h1 (h v k l) _ (by positivity) h2
  exact h3.trans (by linarith only [hM])

end Elliptic471534.Shift
end

/-! ## Mollification on the support of a test function -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real BigOperators Convolution
noncomputable section
namespace Elliptic471534.Mollify
open OMA.S_mo_471534 Shift

variable {n : ℕ}

/-- Jensen's inequality for a nonnegative kernel given as a density. -/
lemma jensen {X : Type} [MeasurableSpace X] {μ : Measure X}
    {w g : X → ℝ} (hw : ∀ x, 0 ≤ w x) (mw : Measurable w)
    (iw : Integrable w μ) (uw : (∫ x, w x ∂μ) = 1)
    {q : ℝ} (hq : 1 < q) (ig : Integrable (fun x => w x * |g x|) μ)
    (ip : Integrable (fun x => w x * |g x|^q) μ) :
    |∫ x, w x * g x ∂μ|^q ≤ ∫ x, w x * |g x|^q ∂μ := by
  let b : X → ℝ≥0 := fun x => ⟨w x,hw x⟩
  have mb : Measurable b := mw.subtype_mk
  let ν := μ.withDensity (fun x => (b x : ℝ≥0∞))
  have hp : IsProbabilityMeasure ν := by
    apply isProbabilityMeasure_iff.mpr
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      lintegral_coe_eq_integral b iw]
    change ENNReal.ofReal (∫ x, w x ∂μ) = _
    rw [uw,ENNReal.ofReal_one]
  have h1 : Integrable (fun x => |g x|) ν :=
    (integrable_withDensity_iff_integrable_coe_smul mb).mpr ig
  have h2 : Integrable (fun x => |g x|^q) ν :=
    (integrable_withDensity_iff_integrable_coe_smul mb).mpr ip
  have h := (convexOn_rpow hq.le).map_integral_le (μ := ν)
    (f := fun x => |g x|) (Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn
    isClosed_Ici (Eventually.of_forall fun x => abs_nonneg (g x)) h1 h2
  unfold ν at h
  rw [integral_withDensity_eq_integral_smul mb,
    integral_withDensity_eq_integral_smul mb] at h
  refine le_trans (b := (∫ x, w x * |g x| ∂μ)^q) ?_ h
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
  have hh := norm_integral_le_integral_norm (μ := μ) (fun x => w x * g x)
  simpa only [Real.norm_eq_abs,abs_mul,fun x => abs_of_nonneg (hw x)] using hh

abbrev Bump (n : ℕ) := ContDiffBump (0 : Space n)
def conv (b : Bump n) (f : Space n → ℝ) :=
  (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f : Space n → ℝ)

lemma conv_int (b : Bump n) {f : Space n → ℝ} (hf : Integrable f) (x : Space n) :
    Integrable (fun y => b.normed volume y * f (x-y)) :=
  b.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    b.continuous_normed hf.locallyIntegrable x

lemma conv_cont (b : Bump n) {f : Space n → ℝ} (hf : Integrable f) :
    Continuous (conv b f) :=
  b.hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    b.continuous_normed hf.locallyIntegrable

lemma conv_power (b : Bump n) {f : Space n → ℝ} (hf : Integrable f)
    {q : ℝ} (hq : 1 < q) (hp : Integrable (fun y => |f y|^q)) (x : Space n) :
    |conv b f x|^q ≤ conv b (fun y => |f y|^q) x := by
  have hi : Integrable (b.normed volume) :=
    b.continuous_normed.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  exact jensen (g := fun y => f (x-y)) b.nonneg_normed b.continuous_normed.measurable
    hi b.integral_normed hq (conv_int b hf.abs x) (conv_int b hp x)

abbrev NormB (q : ℝ) (f : Space n → ℝ) := lpNorm f (ENNReal.ofReal q) (ballVol n)
abbrev InB (q : ℝ) (f : Space n → ℝ) := MemLp f (ENNReal.ofReal q) (ballVol n)

lemma cont_mem {f : Space n → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (ballVol n) := by
  have := finite_ball n
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem (μ := volume) (unitBall n).isOpen.measurableSet] with x hx
  exact hM x (Metric.ball_subset_closedBall hx)

lemma norm_restrict {p : ℝ≥0∞} {f : Space n → ℝ} (hf : MemLp f p volume) :
    lpNorm f p (ballVol n) ≤ lpNorm f p volume := by
  rw [← toReal_eLpNorm (hf.restrict (unitBall n)).1, ← toReal_eLpNorm hf.1]
  exact ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma norm_real {X : Type} [MeasurableSpace X] {μ : Measure X}
    {q : ℝ} (hq : 1 < q) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f (ENNReal.ofReal q) μ = (∫ x, |f x|^q ∂μ)^q⁻¹ := by
  have hq0 : 0 < q := by linarith
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq0)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq0.le]
  simp only [Real.norm_eq_abs]

lemma int_pow {X : Type} [MeasurableSpace X] {μ : Measure X}
    {q : ℝ} (hq : 1 < q) {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun x => |f x|^q) μ := by
  have hq0 : 0 < q := by linarith
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top

lemma conv_contract (b : Bump n) {f : Space n → ℝ} (hf : Integrable f)
    {q : ℝ} (hq : 1 < q) (hp : MemLp f (ENNReal.ofReal q) volume) :
    NormB q (conv b f) ≤ lpNorm f (ENNReal.ofReal q) volume := by
  let w := fun x => |f x|^q
  have iw := int_pow hq hp
  have hi : Integrable (b.normed volume) :=
    b.continuous_normed.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  have hj : Integrable (conv b w) :=
    hi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) iw
  have eq : (∫ x, conv b w x) = ∫ x, w x := by
    unfold conv
    rw [integral_convolution _ hi iw, b.integral_normed,ContinuousLinearMap.lsmul_apply, one_smul]
  have hd (x) := conv_power b hf hq iw x
  have hg : Integrable (fun x => |conv b f x|^q) := by
    apply hj.mono'
      (((conv_cont b hf).abs.rpow_const (p := q) fun _ => Or.inr (by linarith)).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |conv b f x|^q)]
      exact hd x
  have hm : MemLp (conv b f) (ENNReal.ofReal q) volume := by
    have hq0 : 0 < q := by linarith
    apply (integrable_norm_rpow_iff (conv_cont b hf).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hg
  refine (norm_restrict hm).trans ?_
  rw [norm_real hq hm.1, norm_real hq hp.1]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_mono hg hj hd).trans_eq eq) (inv_nonneg.mpr (by linarith))

lemma conv_sub (b : Bump n) {f g : Space n → ℝ} (hf : Integrable f) (hg : Integrable g) :
    conv b (f-g) = conv b f - conv b g := by
  funext x
  change (∫ y, b.normed volume y * (f (x-y) - g (x-y))) =
    (∫ y, b.normed volume y * f (x-y)) - (∫ y, b.normed volume y * g (x-y))
  simp_rw [mul_sub]
  exact integral_sub (conv_int b hf x) (conv_int b hg x)

def bump (n : ℕ) (t : ℝ) : Bump n :=
  if h : 0 < t then ⟨t/2,t,half_pos h,half_lt_self h⟩ else ⟨1,2,by norm_num,by norm_num⟩

lemma bump_out {t : ℝ} (ht : 0 < t) : (bump n t).rOut = t := by simp [bump,ht]

lemma smooth_uniform {g : Space n → ℝ} (hc : HasCompactSupport g) (hg : Continuous g)
    {q ε : ℝ} (hq : 1 < q) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, NormB q (conv (bump n t) g - g) ≤ ε := by
  have := finite_ball n
  let p := ENNReal.ofReal q
  have hp : p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  let V := (ballVol n).real univ ^ p.toReal⁻¹
  have hv : 0 ≤ V := by unfold V; positivity
  let b := ε/(1+V)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hg) b hb
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ := (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hpos] with t ht ht0
  refine (lpNorm_mono_real (memLp_const (μ := ballVol n) (p := p) b) (fun x => ?_)).trans ?_
  · rw [Pi.sub_apply,← dist_eq_norm]
    apply ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable
    intro y hy
    rw [bump_out ht0] at hy
    exact (h ((Metric.mem_ball.mp hy).trans ht)).le
  · rw [lpNorm_const' hp ENNReal.ofReal_ne_top,Real.norm_of_nonneg hb.le]
    change b * V ≤ ε
    have hb' : b*(1+V) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

lemma smooth_strong {f : Space n → ℝ} (hf : Integrable f) {q ε : ℝ} (hq : 1 < q)
    (hp : MemLp f (ENNReal.ofReal q) volume) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, NormB q (conv (bump n t) f - f) ≤ ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨g,hc,hm,hs⟩ := hp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top (E_one hq) he'
  have ig : Integrable g := hm.continuous.integrable_of_hasCompactSupport hc
  have hg : MemLp g (ENNReal.ofReal q) volume := hm.continuous.memLp_of_hasCompactSupport hc
  have h1 : lpNorm (f-g) (ENNReal.ofReal q) volume ≤ ε/3 := by
    rw [← toReal_eLpNorm (hp.sub hg).1]
    simpa [he'.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  filter_upwards [smooth_uniform hc hm.continuous hq he'] with t ht
  let b := bump n t
  have h2 := (conv_contract b (hf.sub ig) hq (hp.sub hg)).trans h1
  have h3 := (norm_restrict (hp.sub hg)).trans h1
  have id : conv b f - f = (conv b (f-g) + (conv b g - g)) - (f-g) := by
    rw [conv_sub b hf ig]
    abel
  change NormB q (conv b f - f) ≤ _
  rw [id]
  have h4 := cont_mem (conv_cont b (hf.sub ig)) (ENNReal.ofReal q)
  have h5 := cont_mem ((conv_cont b ig).sub hm.continuous) (ENNReal.ofReal q)
  have h6 : NormB q (conv b g - g) ≤ ε/3 := ht
  refine (lpNorm_sub_le (g := f-g) (h4.add h5) (E_one hq)).trans ?_
  have h7 := lpNorm_add_le (g := conv b g - g) h4 (E_one hq)
  exact (add_le_add (h7.trans (add_le_add h2 h6)) h3).trans_eq (by ring)

def ext0 (f : Space n → ℝ) := (unitBall n : Set (Space n)).indicator f

def moll (t : ℝ) (f : Space n → ℝ) := conv (bump n t) (ext0 f)

lemma ext_int {f : Space n → ℝ} (hf : Integrable f (ballVol n)) : Integrable (ext0 f) :=
  (integrable_indicator_iff (unitBall n).isOpen.measurableSet).mpr hf

lemma moll_smooth (t : ℝ) {f : Space n → ℝ} (hf : Integrable f (ballVol n)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (moll t f) :=
  (bump n t).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (bump n t).contDiff_normed (ext_int hf).locallyIntegrable

lemma moll_close {f : Space n → ℝ} {q ε : ℝ} (hq : 1 < q)
    (hp : InB q f) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, NormB q (moll t f - f) ≤ ε := by
  have := finite_ball n
  have hf := hp.integrable (E_one hq)
  have hx : MemLp (ext0 f) (ENNReal.ofReal q) volume :=
    (memLp_indicator_iff_restrict (unitBall n).isOpen.measurableSet).mpr hp
  filter_upwards [smooth_strong (ext_int hf) hq hx he] with t ht
  have heq : (moll t f - f) =ᵐ[ballVol n] (conv (bump n t) (ext0 f) - ext0 f) := by
    filter_upwards [ae_restrict_mem (μ := volume) (unitBall n).isOpen.measurableSet] with x hx
    simp only [Pi.sub_apply,moll,ext0,indicator_of_mem hx]
  have hs : InB q (moll t f - f) :=
    (cont_mem (moll_smooth t hf).continuous _).sub hp
  unfold NormB at ht ⊢
  rw [← toReal_eLpNorm hs.1,eLpNorm_congr_ae heq,toReal_eLpNorm (hs.aestronglyMeasurable.congr heq)]
  exact ht

def kernel (t : ℝ) := (bump n t).normed (volume : Measure (Space n))

lemma kernel_smooth (t : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (kernel (n := n) t) :=
  (bump n t).contDiff_normed

lemma from_ext (u v : Space n → ℝ) :
    (∫ y, u y * ext0 v y) = ∫ y, v y * u y ∂ballVol n := by
  rw [ballVol,← integral_indicator (unitBall n).isOpen.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ (unitBall n : Set (Space n)) <;> simp [ext0,hy,mul_comm]

lemma moll_eq (t : ℝ) (f : Space n → ℝ) (x : Space n) :
    moll t f x = ∫ y, f y * kernel t (x-y) ∂ballVol n := by
  unfold moll conv
  rw [convolution_eq_swap]
  exact from_ext (fun y => kernel t (x-y)) f

lemma deriv_moll {f : Space n → ℝ} (hf : Integrable f (ballVol n)) (t : ℝ) (i : Fin n)
    (x : Space n) :
    coordinateDerivative i (moll t f) x =
      ∫ y, f y * coordinateDerivative i (kernel t) (x-y) ∂ballVol n := by
  have hc : HasCompactSupport (kernel (n := n) t) := (bump n t).hasCompactSupport_normed
  have hs : ContDiff ℝ 1 (kernel (n := n) t) := (kernel_smooth t).of_le (by simp)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let L' := L.precompL (Space n)
  have he := hc.hasFDerivAt_convolution_left L hs (ext_int hf).locallyIntegrable x
  have hi := convolutionExistsAt_iff_integrable_swap.mp
    ((hc.fderiv ℝ).convolutionExists_left L' (hs.continuous_fderiv one_ne_zero)
      (ext_int hf).locallyIntegrable x)
  change fderiv ℝ (kernel t ⋆[L,volume] ext0 f) x (axis i) = _
  rw [he.fderiv,convolution_eq_swap,ContinuousLinearMap.integral_apply hi]
  exact from_ext (fun y => coordinateDerivative i (kernel t) (x-y)) f

def Inside (t : ℝ) (x : Space n) :=
  Metric.closedBall x t ⊆ (unitBall n : Set (Space n))

lemma kernel_support {t : ℝ} (ht : 0 < t) (x : Space n) :
    tsupport (fun y => kernel t (x-y)) ⊆ Metric.closedBall x t := by
  change tsupport ((kernel t) ∘ (Homeomorph.subLeft x)) ⊆ _
  rw [tsupport_comp_eq_preimage, kernel,ContDiffBump.tsupport_normed_eq,bump_out ht]
  intro y hy
  change x-y ∈ Metric.closedBall (0 : Space n) t at hy
  simpa only [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm x y] using hy

def kernelTest {t : ℝ} (ht : 0 < t) {x : Space n} (hx : Inside t x) : Tests n :=
  ⟨fun y => kernel t (x-y),
    (kernel_smooth t).comp (contDiff_const.sub contDiff_id),
    ((bump n t).hasCompactSupport_normed (μ := volume)).comp_isClosedEmbedding
      (Homeomorph.subLeft x).isClosedEmbedding,
    (kernel_support ht x).trans hx⟩

lemma kernelTest_deriv {t : ℝ} (ht : 0 < t) {x : Space n} (hx : Inside t x)
    (i : Fin n) (y : Space n) :
    coordinateDerivative i (kernelTest ht hx) y = -coordinateDerivative i (kernel t) (x-y) := by
  have hd := ((kernel_smooth (n := n) t).differentiable (by simp) (x-y)).hasFDerivAt
  have hh := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  change fderiv ℝ ((kernel t) ∘ (fun z => x-z)) y (axis i) = _
  rw [(hd.comp y hh).fderiv]
  simp [coordinateDerivative,axis]

lemma weak_moll {f : Space n → ℝ} (hf : Integrable f (ballVol n))
    {g : Fin n → Space n → ℝ} (hg : IsSobolevGradient f g)
    {t : ℝ} (ht : 0 < t) {x : Space n} (hx : Inside t x) (i : Fin n) :
    coordinateDerivative i (moll t f) x = moll t (g i) x := by
  have he := (hg i).2 (kernelTest ht hx)
  rw [deriv_moll hf,moll_eq]
  simp_rw [kernelTest_deriv,mul_neg,integral_neg,neg_neg] at he
  exact he.symm

lemma inside_support (u : Tests n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ tsupport u, Inside t x := by
  obtain ⟨δ,hδ,h⟩ := u.hasCompactSupport.exists_cthickening_subset_open
    (unitBall n).isOpen u.tsupport_subset
  filter_upwards [(eventually_lt_nhds hδ).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht x hx
  exact (Metric.closedBall_subset_closedBall ht.le).trans
    ((Metric.closedBall_subset_cthickening hx δ).trans h)

lemma weight_one {t : ℝ} (ht : 0 < t) {x : Space n} (hx : Inside t x) :
    (∫ y, kernel t (x-y) ∂ballVol n) = 1 := by
  have hz : ∀ y, y ∉ (unitBall n : Set (Space n)) → kernel t (x-y) = 0 := by
    intro y hy
    by_contra hn
    exact hy (hx (kernel_support ht x (subset_tsupport _ hn)))
  rw [ballVol,setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_sub_left_eq_self]
  exact (bump n t).integral_normed

lemma weight_int {t : ℝ} (ht : 0 < t) {x : Space n} (hx : Inside t x)
    {f : Space n → ℝ} (hf : Integrable f (ballVol n)) :
    Integrable (fun y => f y * kernel t (x-y)) (ballVol n) := by
  rw [← memLp_one_iff_integrable] at hf ⊢
  exact (kernelTest ht hx).memLp_top.mul' hf

def smoothA (t : ℝ) (a : Coeff n) : Space n → Mat n :=
  fun x i j => moll t (a i j) x

lemma smoothA_reg {a : Coeff n} (ha : IsBoundedSobolev a) (t : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (smoothA t a) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => moll_smooth t (a_int ha i j)

lemma smoothA_ell {a : Coeff n} (ha : IsBoundedSobolev a) {m : ℝ}
    (he : ∀ᵐ y ∂ballVol n, elliptic m (atPoint a y))
    {t : ℝ} (ht : 0 < t) {x : Space n} (hx : Inside t x) : elliptic m (smoothA t a x) := by
  intro v
  let w := fun y => kernel t (x-y)
  let f := fun i j y => a i j y * w y * v i * v j
  have hi (i j) : Integrable (f i j) (ballVol n) :=
    ((weight_int ht hx (a_int ha i j)).mul_const (v i)).mul_const (v j)
  have hw : Integrable w (ballVol n) :=
    (kernelTest ht hx).continuous.integrable_of_hasCompactSupport
      (kernelTest ht hx).hasCompactSupport
  have H : (∫ y, m*(∑ i, v i ^2)*w y ∂ballVol n) ≤
      ∫ y, ∑ i, ∑ j, f i j y ∂ballVol n := by
    refine integral_mono_ae (hw.const_mul _)
      (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))) ?_
    filter_upwards [he] with y hy
    have hw' : 0 ≤ w y := (bump n t).nonneg_normed _
    refine (mul_le_mul_of_nonneg_right (hy v) hw').trans_eq ?_
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold atPoint f
    ring
  rw [integral_const_mul,show (∫ y, w y ∂ballVol n) = 1 from weight_one ht hx,mul_one,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at H
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold f smoothA
  rw [moll_eq,integral_mul_const,integral_mul_const]

lemma upper {a : Coeff n} (ha : IsBoundedSobolev a) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i j, ∀ᵐ x ∂ballVol n, |a i j x| ≤ R := by
  obtain ⟨B,hB⟩ := Finite.exists_le
    (fun z : Fin n × Fin n => lpNorm (a z.1 z.2) ∞ (ballVol n))
  refine ⟨max B 0,le_max_right _ _,fun i j => ?_⟩
  filter_upwards [ae_le_lpNorm_exponent_top (ha i j).1] with x hx
  exact hx.trans ((hB (i,j)).trans (le_max_left _ _))

lemma smoothA_bound {a : Coeff n} (ha : IsBoundedSobolev a) {R : ℝ}
    (hA : ∀ i j, ∀ᵐ y ∂ballVol n, |a i j y| ≤ R)
    {t : ℝ} (ht : 0 < t) {x : Space n} (hx : Inside t x) (i j : Fin n) :
    |smoothA t a x i j| ≤ R := by
  let w := fun y => kernel t (x-y)
  have hw : Integrable w (ballVol n) :=
    (kernelTest ht hx).continuous.integrable_of_hasCompactSupport
      (kernelTest ht hx).hasCompactSupport
  unfold smoothA
  rw [moll_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans
    (integral_mono_ae (weight_int ht hx (a_int ha i j)).norm (hw.const_mul R) ?_) ?_)
  · filter_upwards [hA i j] with y hy
    have hn : 0 ≤ w y := (bump n t).nonneg_normed _
    change ‖a i j y * w y‖ ≤ R*w y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right hy hn
  · rw [integral_const_mul,show (∫ y, w y ∂ballVol n) = 1 from weight_one ht hx,mul_one]

end Elliptic471534.Mollify
end

/-! ## Freezing in matrix space and passage to rough coefficients -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace Elliptic471534.Freeze
open OMA.S_mo_471534 Shift Mollify

variable {n : ℕ} {q : ℝ}

def Bound (q : ℝ) (f : Space n → ℝ) (M : ℝ) : Prop := InB q f ∧ NormB q f ≤ M

namespace Bound

variable {f g : Space n → ℝ} {M N c : ℝ}

lemma widen (h : Bound q f M) (hm : M ≤ N) : Bound q f N := ⟨h.1,h.2.trans hm⟩

lemma add (h : Bound q f M) (k : Bound q g N) (hq : 1 < q) : Bound q (f+g) (M+N) :=
  ⟨h.1.add k.1,(lpNorm_add_le h.1 (E_one hq)).trans (add_le_add h.2 k.2)⟩

lemma sub (h : Bound q f M) (k : Bound q g N) (hq : 1 < q) : Bound q (f-g) (M+N) :=
  ⟨h.1.sub k.1,(lpNorm_sub_le h.1 (E_one hq)).trans (add_le_add h.2 k.2)⟩

lemma abs (h : Bound q f M) : Bound q (fun x => |f x|) M := by
  have he : (fun x => |f x|) = (fun x => ‖f x‖) := by simp [Real.norm_eq_abs]
  rw [he]
  exact ⟨h.1.norm,(lpNorm_norm h.1.1 _).trans_le h.2⟩

lemma const (h : Bound q f M) (hc : 0 ≤ c) : Bound q (fun x => c * f x) (c*M) := by
  change Bound q (c • f) (c*M)
  refine ⟨h.1.const_smul _,?_⟩
  unfold NormB
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h.2 hc

lemma dom (h : Bound q g M) (hf : AEStronglyMeasurable f (ballVol n))
    (hle : ∀ x, |f x| ≤ |g x|) : Bound q f M := by
  have he : ∀ᵐ x ∂ballVol n, ‖f x‖ ≤ ‖g x‖ := Eventually.of_forall hle
  refine ⟨h.1.mono hf he,le_trans ?_ h.2⟩
  rw [NormB,NormB, ← toReal_eLpNorm hf, ← toReal_eLpNorm h.1.1]
  exact ENNReal.toReal_mono h.1.2.ne (eLpNorm_mono_ae he)

lemma dom' (h : Bound q g M) (hf : Continuous f)
    (hle : ∀ x, |f x| ≤ g x) : Bound q f M :=
  h.dom hf.aestronglyMeasurable (fun x => (hle x).trans (le_abs_self _))

lemma times (h : Bound q f M) (hc : 0 ≤ c) (hg : Continuous g)
    (hle : ∀ x, |g x| ≤ c * |f x|) : Bound q g (c*M) :=
  (h.abs.const hc).dom' hg hle

lemma sum {ι : Type} [Fintype ι] {F : ι → Space n → ℝ} {b : ι → ℝ}
    (hq : 1 < q) (h : ∀ i, Bound q (F i) (b i)) :
    Bound q (fun x => ∑ i, F i x) (∑ i, b i) := by
  rw [← Finset.sum_fn]
  exact ⟨memLp_finsetSum' _ (fun i _ => (h i).1),
    (lpNorm_sum_le (fun i _ => (h i).1) (E_one hq)).trans
      (Finset.sum_le_sum fun i _ => (h i).2)⟩

lemma sum₂ {F : Fin n → Fin n → Space n → ℝ} (hq : 1 < q) (h : ∀ i j, Bound q (F i j) M) :
    Bound q (fun x => ∑ i, ∑ j, F i j x) ((n:ℝ)*(n*M)) := by
  have hh := sum hq (fun i => sum hq (h i))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

end Bound

lemma cover (n : ℕ) (m : ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hd : 0 < δ) :
    ∃ s : Set (Mat n), s.Finite ∧
      (∀ B ∈ s, elliptic m B ∧ ∀ i j, |B i j| ≤ R) ∧
      ∀ A : Mat n, elliptic m A → (∀ i j, |A i j| ≤ R) →
        ∃ B ∈ s, dist A B < δ := by
  let K := {A : Mat n | elliptic m A ∧ ∀ i j, |A i j| ≤ R}
  have hk : K ⊆ Metric.closedBall (0 : Mat n) R := by
    intro A hA
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
    exact fun i => (pi_norm_le_iff_of_nonneg hR).mpr (hA.2 i)
  obtain ⟨s,hs,hf,hc⟩ := Metric.finite_approx_of_totallyBounded
    ((isCompact_closedBall _ _).totallyBounded.subset hk) δ hd
  refine ⟨s,hf,fun B hb => hs hb,fun A he ha => ?_⟩
  obtain ⟨B,hB,hb⟩ := mem_iUnion₂.mp (hc (show A ∈ K from ⟨he,ha⟩))
  exact ⟨B,hB, Metric.mem_ball.mp hb⟩

end Elliptic471534.Freeze
end

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace Elliptic471534.Freeze
open OMA.S_mo_471534 Shift Mollify

variable {n : ℕ} {q : ℝ}

abbrev Smooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := @ContDiff ℝ _ X _ _ Y _ _ (↑(⊤ : ℕ∞))

def eta (B : Mat n) {δ : ℝ} (hd : 0 < δ) : ContDiffBump B :=
  ⟨δ/2,δ,half_pos hd,half_lt_self hd⟩

variable {T : Space n → Mat n} {δ : ℝ} {B : Mat n}

def W (T : Space n → Mat n) (B : Mat n) {δ : ℝ} (hd : 0 < δ) (x : Space n) : ℝ :=
  eta B hd (T x)

lemma W_smooth (hT : Smooth T) (hd : 0 < δ) : Smooth (W T B hd) :=
  (eta B hd).contDiff.comp hT

lemma W_le (hd : 0 < δ) (x : Space n) : |W T B hd x| ≤ 1 := by
  rw [W,abs_of_nonneg (eta B hd).nonneg]
  exact (eta B hd).le_one

lemma W_dist (hd : 0 < δ) (x : Space n) (i j : Fin n) :
    |(B i j - T x i j) * W T B hd x| ≤ δ*|W T B hd x| := by
  rcases le_total δ (dist (T x) B) with h | h
  · have hz : W T B hd x = 0 := (eta B hd).zero_of_le_dist h
    simp [hz]
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [dist_comm,dist_eq_norm] at h
  exact (norm_le_pi_norm ((B-T x) i) j).trans ((norm_le_pi_norm (B-T x) i).trans h)

def localize {w : Space n → ℝ} (hw : Smooth w) (u : Tests n) : Tests n :=
  ⟨w * ⇑u, hw.mul u.contDiff, u.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans u.tsupport_subset⟩

lemma localize_diff {w : Space n → ℝ} (hw : Smooth w) (u : Tests n)
    (i : Fin n) (x : Space n) :
    part i (localize hw u) x = coordinateDerivative i w x * u x + w x * part i u x := by
  rw [part_eq,part_eq]
  unfold coordinateDerivative
  change fderiv ℝ (w * ⇑u) x _ = _
  rw [fderiv_mul (hw.differentiable (by simp) x) (u.contDiff.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

lemma dentry (hT : Smooth T) (l i j : Fin n) (x : Space n) :
    coordinateDerivative l (fun y => T y i j) x = fderiv ℝ T x (axis l) i j := by
  have hd := hT.differentiable (by simp) x
  unfold coordinateDerivative
  rw [fderiv_apply ((differentiableAt_pi.mp hd) i) j,fderiv_apply hd i]
  rfl

lemma W_deriv (hd : 0 < δ) (B : Mat n) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (T : Space n → Mat n), Smooth T →
      ∀ (l : Fin n) (x : Space n),
        |coordinateDerivative l (W T B hd) x| ≤
          E * (∑ i, ∑ j, |coordinateDerivative l (fun y => T y i j) x|) := by
  have hb : Smooth (⇑(eta B hd)) := (eta B hd).contDiff
  obtain ⟨C,hC⟩ := ((eta B hd).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  refine ⟨max C 0,le_max_right _ _,fun T hT l x => ?_⟩
  have hg : ‖fderiv ℝ T x (axis l)‖ ≤
      (∑ i, ∑ j, |coordinateDerivative l (fun y => T y i j) x|) := by
    simp_rw [dentry hT]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun j => |fderiv ℝ T x (axis l) i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |fderiv ℝ T x (axis l) i j|)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  change ‖fderiv ℝ ((⇑(eta B hd)) ∘ T) x (axis l)‖ ≤ _
  rw [fderiv_comp x (hb.differentiable (by simp) _) (hT.differentiable (by simp) _)]
  refine ((fderiv ℝ (⇑(eta B hd)) (T x)).le_opNorm _).trans ?_
  exact mul_le_mul ((hC _).trans (le_max_left _ _)) hg (norm_nonneg _) (le_max_right _ _)

end Elliptic471534.Freeze
end

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace Elliptic471534.Freeze
open OMA.S_mo_471534 Shift Mollify

variable {n : ℕ} {q : ℝ}

def principal (T : Space n → Mat n) (u : Tests n) (x : Space n) :=
  ∑ i, ∑ j, T x i j * part j (part i u) x

def GradProd (q : ℝ) (T : Space n → Mat n) (u : Tests n) (b : ℝ) : Prop :=
  ∀ i j l k : Fin n, Bound q
    (fun x => coordinateDerivative l (fun y => T y i j) x * part k u x) b

def drift (w : Space n → ℝ) (u : Tests n) (i j : Fin n) (x : Space n) :=
  coordinateDerivative j w x * part i u x

def weighted (w : Space n → ℝ) (u : Tests n) (i j : Fin n) (x : Space n) :=
  w x * part j (part i u) x

def vector {w : Space n → ℝ} (hw : Smooth w) (u : Tests n) : FieldT n :=
  fun i => localize hw (part i u)

variable {T : Space n → Mat n} {B : Mat n} {δ R b M e : ℝ} {w : Space n → ℝ}

lemma drift_cont (hw : Smooth w) (u : Tests n) (i j : Fin n) :
    Continuous (drift w u i j) :=
  ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).mul (part i u).continuous

lemma weighted_cont (hw : Smooth w) (u : Tests n) (i j : Fin n) :
    Continuous (weighted w u i j) :=
  hw.continuous.mul (part j (part i u)).continuous

lemma drift_bound (hq : 1 < q) (hd : 0 < δ) (B : Mat n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Space n → Mat n, Smooth T →
      ∀ (u : Tests n) (b : ℝ), GradProd q T u b →
        ∀ i j, Bound q (drift (W T B hd) u i j) (C*b) := by
  obtain ⟨E,hE,h⟩ := W_deriv hd B
  refine ⟨E*n*n, by positivity,fun T hT u b hg i j => ?_⟩
  have hb := Bound.sum₂ hq (fun k l => (hg k l j i).abs)
  have hw : Smooth (W T B hd) := W_smooth hT hd
  rw [show E*n*n*b = E*((n:ℝ)*(n*b)) by ring]
  refine (hb.const hE).dom' (drift_cont hw u i j) (fun x => ?_)
  simp only [drift,abs_mul]
  have hx := mul_le_mul_of_nonneg_right (h T hT j x) (abs_nonneg (part i u x))
  rw [mul_assoc] at hx
  simpa only [Finset.sum_mul] using hx

lemma local_change (hw : Smooth w) (u : Tests n) (i j : Fin n) :
    ⇑(part j (vector hw u i)) = drift w u i j + weighted w u i j := by
  funext x
  exact localize_diff hw (part i u) j x

lemma curl_bound (hq : 1 < q) (hw : Smooth w) (u : Tests n)
    (he : ∀ i j, Bound q (drift w u i j) e) (i j : Fin n) :
    tn q (rot (vector hw u) i j) ≤ e+e := by
  have eq : ⇑(rot (vector hw u) i j) = drift w u j i - drift w u i j := by
    simp only [rot,FunLike.coe_sub,local_change]
    have h : weighted w u j i = weighted w u i j := by
      unfold weighted
      rw [two_diff u i j]
    rw [h]
    abel
  rw [tn,eq]
  exact ((he j i).sub (he i j) hq).2

lemma div_bound (hq : 1 < q) (hd : 0 < δ) (hT : Smooth T) (u : Tests n)
    (hR : 0 ≤ R) (hB : ∀ i j, |B i j| ≤ R)
    (he : ∀ i j, Bound q (drift (W T B hd) u i j) e)
    (hp : Bound q (principal T u) b)
    (hM : ∀ i j, Bound q (weighted (W T B hd) u i j) M) :
    tn q (divA B (vector (W_smooth (B := B) hT hd) u)) ≤
      b + n*(n*(R*e + δ*M)) := by
  let w := W T B hd
  have hw : Smooth w := W_smooth hT hd
  let E := fun i j x => B i j * drift w u i j x + (B i j - T x i j) * weighted w u i j x
  have hE (i j : Fin n) : Bound q (E i j) (R*e+δ*M) := by
    have h1 := (he i j).times hR
      (g := fun x => B i j * drift w u i j x) (continuous_const.mul (drift_cont hw u i j))
      (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB i j) (abs_nonneg _))
    have ht : Continuous (fun x => T x i j) :=
      continuous_apply j |>.comp ((continuous_apply i).comp hT.continuous)
    have h2 := (hM i j).times hd.le
      (g := fun x => (B i j-T x i j)*weighted w u i j x)
      ((continuous_const.sub ht).mul (weighted_cont hw u i j)) (fun x => by
        unfold weighted w
        rw [← mul_assoc,abs_mul,abs_mul (W T B hd x),← mul_assoc]
        exact mul_le_mul_of_nonneg_right (W_dist hd x i j) (abs_nonneg _))
    exact h1.add h2 hq
  have hb : Bound q (fun x => w x * principal T u x) b := by
    have hi : Continuous (principal T u) := by
      unfold principal
      have hc := hT.continuous
      fun_prop
    apply hp.dom (hw.continuous.mul hi).aestronglyMeasurable
    intro x
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (W_le hd x)
  have eq : ⇑(divA B (vector hw u)) =
      (fun x => w x * principal T u x) + (fun x => ∑ i, ∑ j, E i j x) := by
    funext x
    simp only [divA, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, local_change,Pi.add_apply,principal,Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold E weighted
    ring
  rw [tn,eq]
  exact (hb.add (Bound.sum₂ hq hE) hq).2

end Elliptic471534.Freeze
end

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace Elliptic471534.Freeze
open OMA.S_mo_471534 Shift Mollify

variable {n : ℕ} {q : ℝ}

lemma max_entry (hn : 2 ≤ n) (h : Fin n → Fin n → ℝ) :
    ∃ k l, ∀ i j, h i j ≤ h k l := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨⟨k,l⟩,_,hh⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin n × Fin n => h z.1 z.2) Finset.univ_nonempty
  exact ⟨k,l,fun i j => hh (i,j) (Finset.mem_univ _)⟩

/-- Apply the constant-coefficient estimate to a cut-off gradient. Here
the cutoff lives in matrix space. Absorb the largest weighted Hessian entry
before summing the estimates over the finite cover. -/
lemma local_estimate (hn : 2 ≤ n) (hq : 1 < q) {δ R K : ℝ} (hd : 0 < δ)
    (hR : 0 ≤ R) (hK : 0 < K) (he : K*n*n*δ = 1/2) (B : Mat n) (hB : ∀ i j, |B i j| ≤ R)
    (H : ∀ (v : FieldT n) (b : ℝ), 0 ≤ b → tn q (divA B v) ≤ b →
      (∀ i j, tn q (rot v i j) ≤ b) → ∀ k l, tn q (part l (v k)) ≤ K*b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Space n → Mat n, Smooth T →
      ∀ (u : Tests n) (b : ℝ), 0 ≤ b → GradProd q T u b → Bound q (principal T u) b →
        ∀ i j, Bound q (weighted (W T B hd) u i j) (C*b) := by
  obtain ⟨E,hE,dr⟩ := drift_bound hq hd B
  refine ⟨2*(K*(1+n*(n*(R*E))+(E+E))+E), by positivity, fun T hT u b hb hg hp => ?_⟩
  let w := W T B hd
  have hw : Smooth w := W_smooth hT hd
  have he' := dr T hT u b hg
  obtain ⟨k,l,hM⟩ := max_entry hn (fun i j => NormB q (weighted w u i j))
  let M := NormB q (weighted w u k l)
  have hm : 0 ≤ M := lpNorm_nonneg
  have bd (i j) : Bound q (weighted w u i j) M :=
    ⟨cont_mem (weighted_cont hw u i j) _,hM i j⟩
  let X := b + n*(n*(R*(E*b) + δ*M))
  have hx : 0 ≤ X := by unfold X; positivity
  have he0 : 0 ≤ E*b + E*b := by positivity
  have h1 := div_bound hq hd hT u hR hB he' hp bd
  have h2 := curl_bound hq hw u he'
  have h3 := H (vector hw u) (X+(E*b+E*b)) (add_nonneg hx he0)
    (h1.trans (le_add_of_nonneg_right he0))
    (fun i j => (h2 i j).trans (le_add_of_nonneg_left hx)) k l
  have h4 : Bound q (part l (vector hw u k)) (K * (X + (E*b+E*b))) :=
    ⟨test_mem _ _,h3⟩
  have h5 := (h4.sub (he' k l) hq).2
  rw [local_change,add_sub_cancel_left] at h5
  change M ≤ _ at h5
  intro i j
  apply (bd i j).widen
  unfold X at h5
  linarith only [h5,congrArg (· * M) he]

lemma part_tsupport (u : Tests n) (i : Fin n) : tsupport (part i u) ⊆ tsupport u := by
  rw [part_eq]
  apply Subset.trans _ (tsupport_fderiv_subset ℝ (f := ⇑u))
  apply closure_mono
  intro x hx
  exact fun h => hx (by simp [coordinateDerivative,h])

lemma smooth_estimate (hn : 2 ≤ n) (hq : 1 < q) {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Space n → Mat n, Smooth T →
      ∀ (u : Tests n) (b : ℝ), 0 ≤ b →
      (∀ x ∈ tsupport u, elliptic m (T x) ∧ ∀ i j, |T x i j| ≤ R) →
      GradProd q T u b → Bound q (principal T u) b →
      ∀ i j, tn q (part j (part i u)) ≤ C*b := by
  obtain ⟨K,hK,H⟩ := gaffney n hm hR hq
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let δ := 1 / (2*K*n*n)
  have hd : 0 < δ := by unfold δ; positivity
  have he : K*n*n*δ = 1/2 := by unfold δ; field_simp
  obtain ⟨s,hs,hB,hcover⟩ := cover n m hR (half_pos hd)
  let := hs.fintype
  choose C hC h using fun B : s =>
    local_estimate hn hq hd hR hK he B (hB _ B.2).2 (H B (hB _ B.2).1 (hB _ B.2).2)
  refine ⟨∑ B, C B, Finset.sum_nonneg (fun _ _ => hC _),fun T hT u b hb ht hg hp i j => ?_⟩
  have hh := Bound.sum hq (fun B => (h B T hT u b hb hg hp i j).abs)
  rw [← Finset.sum_mul] at hh
  refine (hh.dom' (f := ⇑(part j (part i u))) (part j (part i u)).continuous ?_).2
  intro x
  by_cases hx : x ∈ tsupport u
  · obtain ⟨A,hA,ha⟩ := hcover (T x) (ht x hx).1 (ht x hx).2
    let B : s := ⟨A,hA⟩
    have hw : W T B hd x = 1 := (eta (B:Mat n) hd).one_of_mem_closedBall
      (Metric.mem_closedBall.mpr ha.le)
    apply le_trans _ (Finset.single_le_sum
      (f := fun B : s => |weighted (W T B hd) u i j x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ B))
    simp only [weighted,hw,one_mul,le_refl]
  · have hz : part j (part i u) x = 0 := by
      by_contra hz
      exact hx (part_tsupport u i (part_tsupport (part i u) j (subset_tsupport _ hz)))
    rw [hz,abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma moll_times {f : Space n → ℝ} {b : ℝ} (hq : 1 < q) (hf : InB q f)
    (v : Tests n) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Bound q (fun x => (moll t f x - f x) * v x) b := by
  have := finite_ball n
  let V := lpNorm v ∞ (ballVol n)
  have hv : 0 ≤ V := lpNorm_nonneg
  let δ := b/(1+V)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [moll_close hq hf hd] with t ht
  have h1 : InB q (moll t f - f) :=
    (cont_mem (moll_smooth t (hf.integrable (E_one hq))).continuous _).sub hf
  refine ⟨v.memLp_top.mul' h1,?_⟩
  have h2 := mul_bound (r := ENNReal.ofReal q) h1 v.memLp_top
  refine h2.trans ((mul_le_mul_of_nonneg_right ht hv).trans ?_)
  have he : δ*(1+V) = b := div_mul_cancel₀ _ (by positivity)
  linarith

def RoughProd {a : Coeff n} (ha : IsBoundedSobolev a) (q : ℝ) (u : Tests n) (b : ℝ) :=
  ∀ i j l k, Bound q (fun x => da ha i j l x * part k u x) b

lemma moll_grad {a : Coeff n} (ha : IsBoundedSobolev a) (hq : 1 < q)
    (hqn : ENNReal.ofReal q ≤ n) (u : Tests n) {b : ℝ} (hb : 0 < b)
    (hp : RoughProd ha q u b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, GradProd q (smoothA t a) u (b+b) := by
  have := finite_ball n
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  unfold GradProd
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l =>
    eventually_all.mpr fun k => ?_
  have hd : InB q (da ha i j l) := (da_spec ha i j l).1.mono_exponent hqn
  filter_upwards [ht0,inside_support u,moll_times hq hd (part k u) hb] with t ht hu he
  have eq : (fun x => coordinateDerivative l (fun y => smoothA t a y i j) x * part k u x) =
      (fun x => (moll t (da ha i j l) x - da ha i j l x)*part k u x) +
        (fun x => da ha i j l x * part k u x) := by
    funext x
    rw [Pi.add_apply]
    change coordinateDerivative l (moll t (a i j)) x * part k u x = _
    by_cases hx : x ∈ tsupport u
    · rw [weak_moll (a_int ha i j) (da_spec ha i j) ht (hu x hx)]
      ring
    · have hz : part k u x = 0 := by
        by_contra hz
        exact hx (part_tsupport u k (subset_tsupport _ hz))
      simp [hz]
  rw [eq]
  exact he.add (hp i j l k) hq

lemma moll_principal {a : Coeff n} (ha : IsBoundedSobolev a) (hq : 1 < q)
    (hqn : ENNReal.ofReal q ≤ n) (u : Tests n) {b : ℝ} (hb : 0 < b)
    (hp : RoughProd ha q u b) (hg : adjSize ha q u ≤ b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Bound q (principal (smoothA t a) u) (b+n*(n*(b+b))) := by
  have := finite_ball n
  let err := fun t (i j : Fin n) (x : Space n) =>
    (moll t (a i j) x - a i j x)*part j (part i u) x - da ha i j j x * part i u x
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, Bound q (err t i j) (b+b) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hi : InB q (a i j) := (ha i j).1.mono_exponent le_top
    filter_upwards [moll_times hq hi (part j (part i u)) hb] with t ht
    exact ht.sub (hp i j j i) hq
  filter_upwards [h1] with t ht
  have h2 : Bound q (formalAdj ha u) b := ⟨adj_mem ha hqn u,hg⟩
  have eq : principal (smoothA t a) u =
      formalAdj ha u + (fun x => ∑ i, ∑ j, err t i j x) := by
    funext x
    rw [Pi.add_apply]
    change _ = adjoint a ha u x + _
    simp only [adjoint,← part_eq,principal,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold smoothA err da
    ring
  rw [eq]
  exact h2.add (Bound.sum₂ hq ht) hq

/-- The estimate with a lower-order product. The coefficient entries only
have weak first derivatives. Smoothing takes place after fixing the test. -/
theorem rough_estimate (hn : 2 ≤ n) (hq : 1 < q) (hqn : q < (n:ℝ))
    {a : Coeff n} (ha : IsBoundedSobolev a) (he : UniformlyElliptic a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Tests n) (b : ℝ), 0 < b →
      RoughProd ha q u b → adjSize ha q u ≤ b → ∀ i j, tn q (part j (part i u)) ≤ C*b := by
  obtain ⟨m,hm,hl⟩ := elliptic_ae he
  obtain ⟨R,hR,hA⟩ := upper ha
  obtain ⟨K,hK,h⟩ := smooth_estimate hn hq hm hR
  have hqN : ENNReal.ofReal q ≤ n := by simpa using ENNReal.ofReal_le_ofReal hqn.le
  refine ⟨K*(3+n*(n*2))+1,by positivity,fun u b hb hp hg i j => ?_⟩
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs,hg',hp'⟩ := (ht0.and ((inside_support u).and
    ((moll_grad ha hq hqN u hb hp).and (moll_principal ha hq hqN u hb hp hg)))).exists
  let D := b + n*(n*(b+b)) + (b+b)
  have hd : 0 ≤ D := by unfold D; positivity
  have hs' : ∀ x ∈ tsupport u,
      elliptic m (smoothA t a x) ∧ ∀ i j, |smoothA t a x i j| ≤ R :=
    fun x hx => ⟨smoothA_ell ha hl ht (hs x hx),smoothA_bound ha hA ht (hs x hx)⟩
  have h1 : GradProd q (smoothA t a) u D := fun i j l k =>
    (hg' i j l k).widen (le_add_of_nonneg_left (by positivity))
  have h2 := hp'.widen (show _ ≤ D from le_add_of_nonneg_right (by positivity))
  apply (h _ (smoothA_reg ha t) u D hd hs' h1 h2 i j).trans
  unfold D
  linarith only [hb]

end Elliptic471534.Freeze
end

/-! ## Removing lower-order terms by a bounded energy test -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Real
noncomputable section
namespace Elliptic471534.Absorb
open OMA.S_mo_471534 Shift Mollify Freeze

variable {n : ℕ} {q r : ℝ}

/-- Uniform L^q integrability plus control of a bounded monotone test.
The estimate is symmetric with respect to the two regimes q < 2 and q ≥ 2. -/
lemma weighted_power (hq : 1 < q) (hr : q < r) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ,
      |x|^q ≤ ε * (1 + |x|^r + |y|^q) + K * (x^2/(1+y^2)) := by
  have hp : 0 < q := by linarith
  let d := ε ^ q⁻¹
  let L := (ε⁻¹) ^ (r-q)⁻¹
  let R := (L^q/ε) ^ q⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hL : 0 < L := by unfold L; positivity
  have hR : 0 < R := by unfold R; positivity
  let K := L^q*(1+R^2)/d^2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,fun x y => ?_⟩
  have ht : 0 ≤ K*(x^2/(1+y^2)) := by positivity
  have h0 : 0 ≤ ε*(1+|x|^r+|y|^q) := by positivity
  rcases le_total |x| d with hx | hx
  · have hi : |x|^q ≤ ε := (Real.rpow_le_rpow (abs_nonneg _) hx hp.le).trans_eq
      (Real.rpow_inv_rpow he.le hp.ne')
    apply hi.trans
    have h1 : 0 ≤ ε * |x|^r := by positivity
    have h2 : 0 ≤ ε * |y|^q := by positivity
    linarith only [ht,h1,h2]
  rcases le_total L |x| with h | h
  · have hx' := hL.trans_le h
    have hi := Real.rpow_le_rpow hL.le h (sub_nonneg.mpr hr.le)
    rw [show L^(r-q) = ε⁻¹ from Real.rpow_inv_rpow (by positivity) (sub_pos.mpr hr).ne',
      Real.rpow_sub hx'] at hi
    rw [le_div_iff₀ (by positivity : 0 < |x|^q)] at hi
    have h1 : |x|^q ≤ ε*|x|^r := by
      rw [← div_le_iff₀' he,div_eq_inv_mul]
      exact hi
    linarith only [ht,h1,he,show 0 ≤ ε*|y|^q by positivity]
  have hi := Real.rpow_le_rpow (abs_nonneg x) h hp.le
  rcases le_total R |y| with hy | hy
  · have hz := Real.rpow_le_rpow hR.le hy hp.le
    rw [show R^q = L^q/ε from Real.rpow_inv_rpow (by positivity) hp.ne',
      div_le_iff₀ he] at hz
    linarith only [hi,hz,ht,he,show 0 ≤ ε*|x|^r by positivity]
  have h1 : d^2 ≤ x^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hd.le hx 2
  have h2 : y^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have h3 : L^q ≤ K * (x^2/(1+y^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity : 0 ≤ L^q)).trans ?_
    rw [show L^q*(1+R^2) = K*d^2 from (div_mul_cancel₀ _ (by positivity : d^2 ≠ 0)).symm]
    exact mul_le_mul_of_nonneg_left h1 hK.le
  exact hi.trans (h3.trans (le_add_of_nonneg_left h0))

def energy (u v : Tests n) := ∫ x, (v x)^2/(1+(u x)^2) ∂ballVol n

lemma energy_int (u v : Tests n) :
    Integrable (fun x => (v x)^2/(1+(u x)^2)) (ballVol n) := by
  have hc : Continuous (fun x => (v x)^2/(1+(u x)^2)) :=
    (v.continuous.pow 2).div (continuous_const.add (u.continuous.pow 2)) (fun _ => by positivity)
  exact memLp_one_iff_integrable.mp (cont_mem hc 1)

lemma mass (hq : 1 < q) (v : Tests n) :
    tn q v ^ q = ∫ x, |v x|^q ∂ballVol n := by
  rw [tn, norm_real hq v.aestronglyMeasurable]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) (by linarith)

lemma energy_small (n : ℕ) (hq : 1 < q) (hr : q < r) {S P η : ℝ}
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ (u v : Tests n), tn q u ≤ P → tn r v ≤ S →
      energy u v ≤ d → tn q v ≤ η := by
  have := finite_ball n
  have hq0 : 0 < q := by linarith
  have hr' := hq.trans hr
  let A := (ballVol n).real univ + S^r + P^q
  have ha : 0 ≤ A := by unfold A; positivity
  let ε := η^q / (2*(1+A))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,h⟩ := weighted_power hq hr he
  let d := η^q / (2*K)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,fun u v hu hv hw => ?_⟩
  have hi := int_pow hq (test_mem q u)
  have hj := int_pow hr' (test_mem r v)
  have H1 : Integrable (fun x => 1+|v x|^r) (ballVol n) := (integrable_const _).add hj
  have H2 : Integrable (fun x => 1+|v x|^r+|u x|^q) (ballVol n) := H1.add hi
  have integ := integral_mono (int_pow hq (test_mem q v))
    ((((integrable_const (μ := ballVol n) (1:ℝ)).add hj).add hi).const_mul ε |>.add
      ((energy_int u v).const_mul K)) (fun x => h (v x) (u x))
  simp only [Pi.add_apply] at integ
  have hh : (∫ x, |v x|^q ∂ballVol n) ≤
      ε * ((ballVol n).real univ + tn r v ^ r + tn q u ^ q) + K * energy u v := by
    rw [mass hr',mass hq,energy]
    refine integ.trans_eq ?_
    rw [integral_add (H2.const_mul ε)
      ((energy_int u v).const_mul _),integral_const_mul,integral_const_mul,
      integral_add H1 hi,integral_add (integrable_const _) hj,
      integral_const,smul_eq_mul,mul_one]
  rw [← Real.rpow_le_rpow_iff (tn_nonneg q v) hη.le hq0, mass hq]
  apply hh.trans
  have hb : (ballVol n).real univ + tn r v ^ r + tn q u ^ q ≤ A :=
    add_le_add (add_le_add le_rfl (Real.rpow_le_rpow (tn_nonneg _ _) hv (by linarith)))
      (Real.rpow_le_rpow (tn_nonneg _ _) hu hq0.le)
  have he1 : ε * (2*(1+A)) = η^q := div_mul_cancel₀ _ (by positivity)
  have he2 : d * (2*K) = η^q := div_mul_cancel₀ _ (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left hb he.le)
    (mul_le_mul_of_nonneg_left hw hK.le)).trans ?_
  linarith only [he,he1,he2]

def atanTest (u : Tests n) : Tests n :=
  ⟨Real.arctan ∘ u,Real.contDiff_arctan.comp u.contDiff,
   u.hasCompactSupport.comp_left Real.arctan_zero,
   (tsupport_comp_subset Real.arctan_zero u).trans u.tsupport_subset⟩

lemma atan_part (u : Tests n) (i : Fin n) (x : Space n) :
    part i (atanTest u) x = (1 / (1+u x ^ 2)) * part i u x := by
  rw [part_eq,part_eq]
  have hh := (u.contDiff.differentiable (by simp) x).hasFDerivAt.arctan
  change fderiv ℝ (fun y => Real.arctan (u y)) x (axis i) = _
  rw [hh.fderiv]
  rfl

lemma co_atan {a : Coeff n} (ha : IsBoundedSobolev a) (he : UniformlyElliptic a) :
    ∃ m : ℝ, 0 < m ∧ ∀ (u : Tests n) (k : Fin n),
      m * energy u (part k u) ≤ form a u (atanTest u) := by
  obtain ⟨m,_,hm,_,ae⟩ := he
  refine ⟨m,hm,fun u k => ?_⟩
  let V := fun x => (WithLp.toLp 2 (fun i : Fin n => part i u x) : Space n)
  let J := fun (i j : Fin n) (x : Space n) => a i j x * part i u x * part j (atanTest u) x
  have hj (i j : Fin n) : Integrable (J i j) (ballVol n) :=
    times_tests (a_int ha i j) _ _
  have hi (i : Fin n) : Integrable (fun x => ∑ j, J i j x) (ballVol n) :=
    integrable_finsetSum _ (fun j _ => hj i j)
  have eq : form a u (atanTest u) = ∫ x, ∑ i, ∑ j, J i j x ∂ballVol n := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_finsetSum _ (fun j _ => hj i j)).symm
  rw [eq,energy,← integral_const_mul]
  refine integral_mono_ae ((energy_int _ _).const_mul _)
    (integrable_finsetSum _ (fun i _ => hi i)) ?_
  filter_upwards [ae] with x hx
  have le : |part k u x| ≤ ‖V x‖ := PiLp.norm_apply_le (V x) k
  have h1 : m*(part k u x)^2 ≤ ∑ i, ∑ j, a i j x * part i u x * part j u x := by
    refine (mul_le_mul_of_nonneg_left ?_ hm.le).trans (hx (V x)).1
    simpa using pow_le_pow_left₀ (abs_nonneg (part k u x)) le 2
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 1 + u x^2)).trans_eq ?_
  simp only [Finset.sum_div,J,atan_part]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma atan_est (hn : 2 ≤ n) (hq : 1 < q) (hqn : q < (n:ℝ))
    {a : Coeff n} (ha : IsBoundedSobolev a) (he : UniformlyElliptic a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Tests n) (k : Fin n), energy u (part k u) ≤ C * adjSize ha q u := by
  have := finite_ball n
  have hc := Real.HolderConjugate.conjExponent hq
  let p := Real.conjExponent q
  have hqN : ENNReal.ofReal q ≤ n := by simpa using ENNReal.ofReal_le_ofReal hqn.le
  obtain ⟨m,hm,h⟩ := co_atan ha he
  let R := NormB (n := n) p (fun _ => π/2)
  have hr : 0 ≤ R := lpNorm_nonneg
  refine ⟨R/m,by positivity,fun u k => ?_⟩
  have hat : tn p (atanTest u) ≤ R := by
    apply lpNorm_mono_real (memLp_const _)
    intro x
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (u x)).le,(Real.arctan_lt_pi_div_two _).le⟩
  have hi := (h u k).trans (le_abs_self _)
  rw [← abs_neg,← adj_form hn ha] at hi
  have hj : m * energy u (part k u) ≤ adjSize ha q u * R :=
    hi.trans ((pair_bound hc (adj_mem ha hqN u) (test_mem p (atanTest u))).trans
      (mul_le_mul_of_nonneg_left hat lpNorm_nonneg))
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [hj]

lemma poincare (hq : 1 < q) (hqn : q < (n:ℝ)) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ u : Tests n, tn q u ≤ P * gradSize q u := by
  let B := (unitBall n : Set (Space n))
  let V := (volume : Measure (Space n))
  let S := eLpNormLESNormFDerivOfLeConst ℝ V B q.toNNReal q.toNNReal
  refine ⟨S,NNReal.coe_nonneg _,fun u => ?_⟩
  have hq0 : 0 ≤ q := by linarith
  have hh : 1 ≤ q.toNNReal :=
    NNReal.coe_le_coe.mp (by simp [Real.coe_toNNReal _ hq0,hq.le])
  have hdim : q.toNNReal < Module.finrank ℝ (Space n) := by
    apply NNReal.coe_lt_coe.mp
    simpa [Real.coe_toNNReal _ hq0,Space] using hqn
  have ub : Bornology.IsBounded B := Metric.isBounded_ball
  have hb := eLpNorm_le_eLpNorm_fderiv V (u.contDiff.of_le (by simp))
    ((subset_tsupport u).trans u.tsupport_subset) hh hdim ub
  have bd : eLpNorm u (ENNReal.ofReal q) (ballVol n) ≤
      S * eLpNorm (fderiv ℝ u) (ENNReal.ofReal q) V :=
    (eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := V) (s := B))).trans hb
  have be := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (grad_mem q u).2.ne) bd
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm u.aestronglyMeasurable,
    toReal_eLpNorm (grad_mem q u).1] at be
  exact be

def Normal (q : ℝ) (u : Tests n) := ∀ i j, tn q (part j (part i u)) ≤ 1

lemma normal_bounds (hn : 2 ≤ n) (hq : 1 < q) (hqn : q < (n:ℝ)) (hr : 1 < r)
    (hrq : Real.HolderTriple (n:ℝ) r q) :
    ∃ S P : ℝ, 0 < S ∧ 0 ≤ P ∧ ∀ u : Tests n, Normal q u →
      tn q u ≤ P ∧ ∀ i, tn r (part i u) ≤ S := by
  obtain ⟨A,hA,h⟩ := poincare hq hqn
  obtain ⟨S,hS,h'⟩ := sobolev_tests hn hq hr
    (by linarith only [hrq.inv_add_inv_eq_inv])
  refine ⟨S*n+1, A*(n*(A*n)),by positivity,by positivity,fun u hu => ?_⟩
  have bd (i : Fin n) : gradSize q (part i u) ≤ n := by
    simpa only [mul_one] using gradSize_bound (part i u) q hq.le (M := 1) (hu i)
  have hg (i : Fin n) : tn q (part i u) ≤ A*n :=
    (h _).trans (mul_le_mul_of_nonneg_left (bd i) hA)
  refine ⟨(h _).trans (mul_le_mul_of_nonneg_left (gradSize_bound _ _ hq.le hg) hA),?_⟩
  exact fun i => ((h' _).trans (mul_le_mul_of_nonneg_left (bd i) hS)).trans
    (le_add_of_nonneg_right zero_le_one)

lemma lower_small (hn : 2 ≤ n) (hq : 1 < q) (hqn : q < (n:ℝ))
    {a : Coeff n} (ha : IsBoundedSobolev a) (he : UniformlyElliptic a)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : Tests n, Normal q u → adjSize ha q u ≤ d →
      ∀ i, tn q (part i u) ≤ η := by
  obtain ⟨r,hr,h⟩ := choose_r hn hq hqn
  have hr' : q < r := by
    by_contra! hle
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by linarith : 0 < r) hle))
      (by simpa only [one_div] using h.symm.inv_lt_inv)
  obtain ⟨S,P,hS,hP,hb⟩ := normal_bounds hn hq hqn hr h
  obtain ⟨d,hd,hs⟩ := energy_small n hq hr' hS.le hP hη
  obtain ⟨C,hC,hc⟩ := atan_est hn hq hqn ha he
  refine ⟨d/(C+1),by positivity,fun u hu hg i => ?_⟩
  apply hs u (part i u) (hb u hu).1 ((hb u hu).2 i)
  refine (hc u i).trans ?_
  rw [le_div_iff₀ (by positivity)] at hg
  have h0 : 0 ≤ adjSize ha q u := lpNorm_nonneg
  linarith only [hg,h0]

/-- Approximate the coefficient derivative in L^n by a bounded simple
function. The critical L^r term has an arbitrarily small coefficient. -/
lemma mixed_bound (hq : 1 < q) (hrq : Real.HolderTriple (n:ℝ) r q)
    {f : Space n → ℝ} (hf : MemLp f (n:ℝ≥0∞) (ballVol n))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Tests n,
      Bound q (fun x => f x * v x) (δ * tn r v + K * tn q v) := by
  have : ENNReal.HolderTriple (n : ℝ≥0∞) (ENNReal.ofReal r) (ENNReal.ofReal q) := by
    simpa using hrq.ennrealOfReal
  obtain ⟨g,hg,hgm⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt (by finiteness)
    (ENNReal.ofReal_ne_zero_iff.mpr hd)
  have hs : lpNorm (f - ⇑g) n (ballVol n) ≤ δ := by
    rw [← toReal_eLpNorm (hf.sub hgm).1]
    simpa [hd.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hg.le
  refine ⟨lpNorm g ∞ (ballVol n),lpNorm_nonneg,fun v => ?_⟩
  have hb : Bound q (fun x => (f-⇑g) x * v x) (δ * tn r v) :=
    ⟨(test_mem r v).mul' (hf.sub hgm),(mul_bound (hf.sub hgm) (test_mem r v)).trans
      (mul_le_mul_of_nonneg_right hs lpNorm_nonneg)⟩
  have hc : Bound q (fun x => g x * v x) (lpNorm g ∞ (ballVol n) * tn q v) :=
    ⟨(test_mem q v).mul' (g.memLp_top _),mul_bound (g.memLp_top _) (test_mem q v)⟩
  rw [show (fun x => f x * v x) = (fun x => (f-⇑g) x * v x) + (fun x => g x * v x) by
    funext x; simp; ring]
  exact hb.add hc hq

lemma product_small (hn : 2 ≤ n) (hq : 1 < q) (hqn : q < (n:ℝ))
    {a : Coeff n} (ha : IsBoundedSobolev a) (he : UniformlyElliptic a)
    {b : ℝ} (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : Tests n, Normal q u → adjSize ha q u ≤ d →
      RoughProd ha q u b := by
  obtain ⟨r,hr,h⟩ := choose_r hn hq hqn
  obtain ⟨S,P,hS,_,h2⟩ := normal_bounds hn hq hqn hr h
  let δ := b/(2*S)
  have hd : 0 < δ := by unfold δ; positivity
  choose K hK hk using fun i j l : Fin n => mixed_bound hq h (da_spec ha i j l).1 hd
  obtain ⟨R,hR⟩ := Finite.exists_le (fun z : Fin n × Fin n × Fin n => K z.1 z.2.1 z.2.2)
  let L := max R 0 + 1
  have hl : 0 < L := by unfold L; positivity
  have hkl (i j l) : K i j l ≤ L := (hR (i,j,l)).trans
    ((le_max_left R (0:ℝ)).trans (le_add_of_nonneg_right zero_le_one))
  let η := b/(2*L)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d,hd',hs⟩ := lower_small hn hq hqn ha he hη
  refine ⟨d,hd',fun u hu hg i j l k => ?_⟩
  apply (hk i j l (part k u)).widen
  have h1 := mul_le_mul_of_nonneg_left ((h2 u hu).2 k) hd.le
  have h3 := mul_le_mul (hkl i j l) (hs u hu hg k) (tn_nonneg _ _) hl.le
  refine (add_le_add h1 h3).trans_eq ?_
  unfold δ η
  field_simp
  ring

lemma shrink (hn : 2 ≤ n) (hq : 1 < q) (hqn : q < (n:ℝ))
    {a : Coeff n} (ha : IsBoundedSobolev a) (he : UniformlyElliptic a) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : Tests n, Normal q u → adjSize ha q u ≤ d →
      ∀ i j, tn q (part j (part i u)) ≤ 1/2 := by
  obtain ⟨C,hC,h⟩ := rough_estimate hn hq hqn ha he
  let b := 1/(2*C)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨d,hd,hp⟩ := product_small hn hq hqn ha he hb
  refine ⟨min d b,lt_min hd hb,fun u hu hg i j => ?_⟩
  have hg' := le_min_iff.mp hg
  exact (h u b hb (hp u hu hg'.1) hg'.2 i j).trans_eq (by unfold b; field_simp)

end Elliptic471534.Absorb
end

/-! ## The adjoint estimate and very weak existence -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real BigOperators symmDiff
noncomputable section
namespace Elliptic471534
open OMA.S_mo_471534

variable {n : ℕ}

open Shift Freeze Absorb

/-- The simultaneous Hessian estimate on the whole requested range. -/
theorem estimate_all (hn : 2 ≤ n) {a : Coeff n} (ha : IsBoundedSobolev a)
    (he : UniformlyElliptic a) {q : ℝ} (hq : 1 < q) (hqn : q < (n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Tests n) (k l : Fin n),
      tn q (part k (part l u)) ≤ C * adjSize ha q u := by
  obtain ⟨d,hd,h⟩ := shrink hn hq hqn ha he
  refine ⟨d⁻¹,by positivity,fun u k l => ?_⟩
  obtain ⟨i,j,hm⟩ := max_entry hn (fun a b => tn q (part b (part a u)))
  let M := tn q (part j (part i u))
  have hM : 0 ≤ M := tn_nonneg _ _
  have hg : 0 ≤ adjSize ha q u := lpNorm_nonneg
  apply (hm l k).trans
  change M ≤ _
  rcases hM.eq_or_lt with hz | hz
  · rw [← hz]; positivity
  let v : Tests n := M⁻¹ • u
  have hv (a b : Fin n) :
      tn q (part b (part a v)) = M⁻¹ * tn q (part b (part a u)) := by
    rw [show v = M⁻¹ • u from rfl,map_smul,map_smul,tn_smul,abs_of_pos (inv_pos.mpr hz)]
  have hv1 : Normal q v := by
    intro a b
    rw [hv]
    exact (mul_le_mul_of_nonneg_left (hm a b) (inv_pos.mpr hz).le).trans_eq (inv_mul_cancel₀ hz.ne')
  have hv2 : tn q (part j (part i v)) = 1 := by
    rw [hv]
    exact inv_mul_cancel₀ hz.ne'
  by_contra! hh
  have hlt : adjSize ha q v ≤ d := by
    have heq : adjSize ha q v = M⁻¹ * adjSize ha q u := by
      unfold adjSize v
      rw [map_smul,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz)]
    rw [heq,inv_mul_le_iff₀ hz]
    rw [inv_mul_lt_iff₀ hd] at hh
    linarith
  have bad := h v hv1 hlt i j
  rw [hv2] at bad
  norm_num at bad

/-- A quantitative strengthening. One uniform constant works for all pairs
of indices. Both integrands are integrable, and the representing function
belongs to L^p on the entire ball. -/
theorem global_existence (hn : 2 ≤ n) {a : Coeff n} (ha : IsBoundedSobolev a)
    (he : UniformlyElliptic a) {p : ℝ} (hp : (n:ℝ)/((n:ℝ)-1) < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k l : Fin n) (f : Space n → ℝ),
      MemLp f (ENNReal.ofReal p) (ballVol n) →
      ∃ u : Space n → ℝ, MemLp u (ENNReal.ofReal p) (ballVol n) ∧
        lpNorm u (ENNReal.ofReal p) (ballVol n) ≤ K * lpNorm f (ENNReal.ofReal p) (ballVol n) ∧
        ∀ φ : Tests n,
          Integrable (fun x => u x * adjoint a ha φ x) (ballVol n) ∧
          Integrable (fun x => f x * coordinateDerivative k (coordinateDerivative l φ) x)
            (ballVol n) ∧
          (∫ x, u x * adjoint a ha φ x ∂ballVol n) =
          ∫ x, f x * coordinateDerivative k (coordinateDerivative l φ) x ∂ballVol n := by
  have := finite_ball n
  obtain ⟨hp1,hqn⟩ := exponents hn hp
  let q := Real.conjExponent p
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq1 : 1 < q := hc.symm.lt
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hc.ennrealOfReal
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  have hq : ENNReal.ofReal q ≤ (n : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hqn.le
  obtain ⟨C,hC,h⟩ := estimate_all hn ha he hq1 hqn
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (ballVol n) (ENNReal.ofReal p) (ENNReal.ofReal q)
  refine ⟨‖P‖ * C, by positivity, fun k l f hf => ?_⟩
  obtain ⟨u,hu,bd,eq⟩ := transpose_norm ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (formalAdj ha) (second k l) (adj_mem ha hq) (second_mem k l _) hC.le (fun v => h v k l) hf
  refine ⟨u,hu,bd,fun φ => ?_⟩
  refine ⟨hu.integrable_mul (adj_mem ha hq φ), ?_, ?_⟩
  · rw [← second_eq k l φ]
    exact hf.integrable_mul (second_mem k l (ENNReal.ofReal q) φ)
  · rw [← second_eq k l φ]
    exact eq φ

end Elliptic471534
end

theorem OMA.solution : type_of% @OMA.S_mo_471534.main := by
  intro n hn a ha he k l p hp f hf
  obtain ⟨_,_,h⟩ := Elliptic471534.global_existence hn ha he hp
  obtain ⟨u,hu,_,hsol⟩ := h k l f hf
  refine ⟨u,?_,fun φ => (hsol φ).2.2⟩
  intro K _ hK
  exact hu.mono_measure (Measure.restrict_mono_set volume hK)
