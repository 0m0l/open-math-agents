import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1
-- Credit: @EugeneDraitsev
-- H3 := ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →     (∃ C : WilsonFamily g, WilsonRegularity C ∧       ∃ order : ℕ → ℕ, StrictMono order ∧       ∃ T : Hierarchy C,         C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧         T.Reconstructed) →     ∃ C : WilsonFamily g, WilsonRegularity C ∧     ∃ order : ℕ → ℕ, StrictMono order ∧       ∃ T : Hierarchy C,         C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧         T.Reconstructed ∧ T.OperatorProductExpansion

/-!
# Wilson limits for fixed local gauge-invariant observables

Given a regular family, retain its group, lattice, coupling, Haar measure and
normalized Wilson law. The existential conclusion lets us choose the insertion
family. Use all continuous gauge-invariant rules on fixed finite stencils in
the positive lattice, folded periodically at every insertion site.

A finite-volume partition estimate bounds the expected action of each face
by K / beta + 390 / L. On the infinite positive lattice, flat connections are
pure gauge by invariance of path transport under adjacent swaps. Compactness
bounds the discrepancy from the flat value by an arbitrary tolerance plus
a finite weighted sum of face actions. Thus every joint moment tends to its
flat value uniformly in positions and periods, even for overlapping stencils.
The separated Riemann sums give the required ordered continuum limit.

The resulting scalar hierarchy satisfies reconstruction and the full OPE.
The last section proves that no single-phase reconstruction of this family
can pass the short-distance trace test. This proves the stated H3 only.
It does not construct an interacting theory or establish a mass gap.
-/

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

abbrev Index (n : ℕ) := Σ _ : Fin n, Axis

/-- Flattened real coordinates respect the normalizations of both Euclidean volumes. -/
def pack (n : ℕ) : (Index n → ℝ) ≃ᵐ Points n :=
  (MeasurableEquiv.toLp 2 (Index n → ℝ)).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).toMeasurableEquiv

theorem pack_preserves (n : ℕ) : MeasurePreserving (pack n) volume volume :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Index n))

theorem pack_continuous (n : ℕ) : Continuous (pack n) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).continuous.comp
    (PiLp.homeomorph 2 (fun _ : Index n => ℝ)).symm.continuous

theorem pack_coord {n : ℕ} (u : Index n → ℝ) (i : Fin n) (a : Axis) :
    pack n u i a = u ⟨i,a⟩ := rfl

/-- The measure on configurations, read as the usual product of spacetime measures. -/
theorem tuple_preserves (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → Spacetime)) volume volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → Spacetime)).trans (pack n).symm
  have he : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, Eq.symm (Measure.pi_eq (μ := fun _ : Index n => (volume : Measure ℝ)) ?_)⟩
    intro s hs
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    let t := fun i : Fin n => univ.pi (fun a : Axis => s ⟨i,a⟩)
    have hpre : e ⁻¹' univ.pi s =
        univ.pi (fun i => (WithLp.ofLp : Spacetime → Axis → ℝ) ⁻¹' t i) := by
      ext w
      simp only [mem_preimage, mem_univ_pi, t]
      exact ⟨fun h i a => h ⟨i,a⟩, fun h j => h j.1 j.2⟩
    rw [hpre, volume_pi_pi, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(PiLp.volume_preserving_ofLp Axis).measure_preimage
      (MeasurableSet.univ_pi (fun a => hs ⟨i,a⟩)).nullMeasurableSet, volume_pi_pi]
  exact ((he.trans (pack_preserves n)) : MeasurePreserving (e.trans (pack n)) volume volume)

theorem tensor_integral {n : ℕ} (f : Fin n → YangMills.TestFunction) :
    (∫ x, Hierarchy.tensorTest f x) = ∏ i, ∫ z : Spacetime, f i z := by
  rw [← (tuple_preserves n).integral_comp' (Hierarchy.tensorTest f)]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure Spacetime))
    (fun i => (f i : Spacetime → ℂ))

end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section Grid
variable {ι : Type} [Fintype ι] {m : ℕ} [NeZero m]

def node (h : ℝ) (x : ι → ZMod m) : ι → ℝ := fun i => h * ((x i).valMinAbs : ℝ)

/-- The right endpoint convention also works for the half-period tie at an even modulus. -/
def cell (h : ℝ) (x : ι → ZMod m) : Set (ι → ℝ) :=
  univ.pi (fun i => Ioc (node h x i - h) (node h x i))

omit [NeZero m] in
lemma cell_measurable (h : ℝ) (x : ι → ZMod m) : MeasurableSet (cell h x) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

omit [NeZero m] in
lemma cell_volume (h : ℝ) (x : ι → ZMod m) :
    volume (cell h x) = ENNReal.ofReal h ^ Fintype.card ι := by
  rw [cell, volume_pi_pi]
  simp [Real.volume_Ioc]

omit [Fintype ι] in
lemma node_range {P h : ℝ} (hh : 0 < h) (hP : (m:ℝ) * h = P) (x : ι → ZMod m) (i : ι) :
    -P/2 < node h x i ∧ node h x i ≤ P/2 := by
  obtain ⟨hl,hu⟩ := ZMod.valMinAbs_mem_Ioc (x i)
  have hl' : -(m:ℝ) < ((x i).valMinAbs : ℝ) * 2 := by exact_mod_cast hl
  have hu' : ((x i).valMinAbs : ℝ) * 2 ≤ (m:ℝ) := by exact_mod_cast hu
  unfold node
  constructor
  · linarith [mul_lt_mul_of_pos_left hl' hh]
  · linarith [mul_le_mul_of_nonneg_left hu' hh.le]

omit [Fintype ι] [NeZero m] in
lemma cell_unique {h : ℝ} (hh : 0 < h) {x y : ι → ZMod m} {u : ι → ℝ}
    (hx : u ∈ cell h x) (hy : u ∈ cell h y) : x = y := by
  have aux {a b : ι → ZMod m} (ha : u ∈ cell h a) (hb : u ∈ cell h b) (i : ι) :
      (a i).valMinAbs ≤ (b i).valMinAbs := by
    by_contra! hlt
    have hc : ((b i).valMinAbs : ℝ) + 1 ≤ ((a i).valMinAbs : ℝ) := by
      exact_mod_cast (show (b i).valMinAbs + 1 ≤ (a i).valMinAbs by omega)
    have h1 := (ha i trivial).1
    have h2 := (hb i trivial).2
    unfold node at *
    linarith [mul_le_mul_of_nonneg_left hc hh.le]
  exact funext fun i => ZMod.injective_valMinAbs (le_antisymm (aux hx hy i) (aux hy hx i))

omit [Fintype ι] in
lemma cell_covers {P h : ℝ} (hh : 0 < h) (hP : (m:ℝ)*h = P)
    {u : ι → ℝ} (hu : ∀ i, -P/2 < u i ∧ u i + h ≤ P/2) :
    ∃ x : ι → ZMod m, u ∈ cell h x := by
  let k := fun i => ⌈u i / h⌉
  refine ⟨fun i => (k i : ZMod m), fun i _ => ?_⟩
  have h1 : u i ≤ (k i : ℝ)*h := (div_le_iff₀ hh).mp (Int.le_ceil _)
  have h2 : ((k i : ℝ) - 1)*h < u i := (lt_div_iff₀ hh).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
  have hl : -(m : ℝ) < (k i:ℝ)*2 := by
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith [(hu i).1]
  have hr : (k i:ℝ)*2 ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_right _ hh
    linarith [(hu i).2]
  have he : (k i : ZMod m).valMinAbs = k i :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by exact_mod_cast hl, by exact_mod_cast hr⟩
  simp only [mem_Ioc, node, he]
  constructor <;> linarith

end Grid
end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section
variable {ι : Type} [Fintype ι] {m : ℕ} [NeZero m]

def sample (h : ℝ) (A : (ι → ZMod m) → ℂ) (u : ι → ℝ) : ℂ :=
  ∑ x, (cell h x).indicator (fun _ => A x) u

lemma sample_value {h : ℝ} (hh : 0 < h) (A : (ι → ZMod m) → ℂ)
    {x : ι → ZMod m} {u : ι → ℝ} (hx : u ∈ cell h x) : sample h A u = A x := by
  rw [sample, Finset.sum_eq_single x, indicator_of_mem hx]
  · exact fun y _ hy => indicator_of_notMem (fun hu => hy (cell_unique hh hu hx)) _
  · simp

lemma sample_off {h : ℝ} (A : (ι → ZMod m) → ℂ)
    {u : ι → ℝ} (hx : ¬∃ x : ι → ZMod m, u ∈ cell h x) : sample h A u = 0 := by
  exact Finset.sum_eq_zero fun x _ => indicator_of_notMem (fun hu => hx ⟨x,hu⟩) _

omit [NeZero m] in
lemma term_integrable (h : ℝ) (A : (ι → ZMod m) → ℂ) (x : ι → ZMod m) :
    Integrable ((cell h x).indicator (fun _ => A x)) volume :=
  (integrable_indicator_iff (cell_measurable h x)).mpr
    (integrableOn_const (by rw [cell_volume]; finiteness))

lemma sample_integrable (h : ℝ) (A : (ι → ZMod m) → ℂ) :
    Integrable (sample h A) volume :=
  integrable_finsetSum _ fun i _ => term_integrable h A i

lemma quadrature (h : ℝ) (hh : 0 < h) (A : (ι → ZMod m) → ℂ) :
    (∫ u, sample h A u) = (h:ℂ) ^ Fintype.card ι * ∑ x, A x := by
  unfold sample
  rw [integral_finsetSum _ (fun x _ => term_integrable h A x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (cell_measurable h x), measureReal_def, cell_volume,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, Complex.real_smul, Complex.ofReal_pow]

end

section Limit
variable {ι : Type} [Fintype ι] {m : ℕ → ℕ} [∀ N, NeZero (m N)]
    {h : ℕ → ℝ} {P : ℝ}

lemma eventually_covers (hh : ∀ N, 0 < h N) (hm : ∀ N, (m N:ℝ) * h N = P)
    (ht : Tendsto h atTop (𝓝 0)) {u : ι → ℝ}
    (hu : ∀ i, -P/2 < u i ∧ u i < P/2) :
    ∀ᶠ N in atTop, ∃ x : ι → ZMod (m N), u ∈ cell (h N) x := by
  have he : ∀ᶠ N in atTop, ∀ i, u i + h N < P/2 := by
    refine eventually_all.mpr fun i => ?_
    have ht' : Tendsto (fun N => u i + h N) atTop (𝓝 (u i)) := by
      simpa using ht.const_add (u i)
    exact ht'.eventually (gt_mem_nhds (hu i).2)
  filter_upwards [he] with N hN
  exact cell_covers (hh N) (hm N) (fun i => ⟨(hu i).1, (hN i).le⟩)

lemma sample_tendsto (hh : ∀ N, 0 < h N) (hm : ∀ N, (m N:ℝ)*h N = P)
    (ht : Tendsto h atTop (𝓝 0)) (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hu : ∀ u, f u ≠ 0 → ∀ i, -P/2 < u i ∧ u i < P/2) (u : ι → ℝ) :
    Tendsto (fun N => sample (h N) (fun x : ι → ZMod (m N) => f (node (h N) x)) u)
      atTop (𝓝 (f u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := u)) ε hε
  have hev : ∀ᶠ N in atTop, f u ≠ 0 → ∃ x : ι → ZMod (m N), u ∈ cell (h N) x := by
    by_cases hz : f u = 0
    · exact Eventually.of_forall fun _ h => (h hz).elim
    exact (eventually_covers hh hm ht (hu u hz)).mono (fun _ h _ => h)
  filter_upwards [hev, ht.eventually (gt_mem_nhds hδ)] with N hN hsmall
  by_cases hex : ∃ x : ι → ZMod (m N), u ∈ cell (h N) x
  · obtain ⟨x,hx⟩ := hex
    rw [sample_value (hh N) _ hx]
    apply hnear
    refine (dist_pi_lt_iff hδ).mpr fun i => ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx i trivial).2)]
    linarith [(hx i trivial).1]
  · rw [sample_off _ hex, (show f u = 0 from by_contra fun he => hex (hN he)), dist_self]
    exact hε
end Limit
end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section
variable {ι : Type} [Fintype ι] {m : ℕ → ℕ} [∀ N, NeZero (m N)]
    {h : ℕ → ℝ} {P : ℝ}

/-- The entries may depend on the cutoff in addition to the lattice site.
Only the entries multiplied by the test need to be controlled. -/
theorem lattice_integral (hh : ∀ N, 0 < h N) (hm : ∀ N, (m N:ℝ) * h N = P)
    (ht : Tendsto h atTop (𝓝 0)) (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hu : ∀ u, f u ≠ 0 → ∀ i, -P/2 < u i ∧ u i < P/2)
    (A : ∀ N, (ι → ZMod (m N)) → ℂ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x, dist (A N x) (f (node (h N) x)) < ε) :
    Tendsto (fun N => (h N:ℂ) ^ Fintype.card ι * ∑ x, A N x)
      atTop (𝓝 (∫ u, f u)) := by
  let box : Set (ι → ℝ) := Icc (fun _ => -P/2-1) (fun _ => P/2)
  have hc : IsCompact box := isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  let bound := box.indicator (fun _ => |B|+1)
  have bi : Integrable bound volume :=
    (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
  have bl : ∀ u, 0 ≤ bound u := fun u => indicator_nonneg (fun _ _ => by positivity) u
  have hb : ∀ᶠ N in atTop, ∀ᵐ u ∂volume, ‖sample (h N) (A N) u‖ ≤ bound u := by
    filter_upwards [ha 1 zero_lt_one, ht.eventually (gt_mem_nhds zero_lt_one)] with N hN h1
    refine Eventually.of_forall fun u => ?_
    by_cases hex : ∃ x : ι → ZMod (m N), u ∈ cell (h N) x
    · obtain ⟨x,hx⟩ := hex
      have hn : node (h N) x ∈ box := by
        constructor
        · intro i
          change -P/2-1 ≤ node (h N) x i
          linarith [(node_range (hh N) (hm N) x i).1]
        · exact fun i => (node_range (hh N) (hm N) x i).2
      have hbox : u ∈ box := by
        constructor
        · intro i
          change -P/2-1 ≤ u i
          linarith [(node_range (hh N) (hm N) x i).1, (hx i trivial).1]
        · exact fun i => (hx i trivial).2.trans (hn.2 i)
      rw [sample_value (hh N) _ hx, show bound u = |B|+1 from indicator_of_mem hbox _]
      have hdist := hN x
      rw [dist_eq_norm] at hdist
      linarith [norm_sub_norm_le (A N x) (f (node (h N) x)), hB _ hn, le_abs_self B]
    · rw [sample_off _ hex, norm_zero]
      exact bl u
  have hm' : ∀ᶠ N in atTop, AEStronglyMeasurable (sample (h N) (A N)) volume :=
    Eventually.of_forall fun N => (sample_integrable (h N) (A N)).aestronglyMeasurable
  have hl : ∀ᵐ u ∂volume, Tendsto (fun N => sample (h N) (A N) u) atTop (𝓝 (f u)) := by
    refine Eventually.of_forall fun u => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have ht' := Metric.tendsto_nhds.mp (sample_tendsto hh hm ht f hf hu u)
      (ε/2) (half_pos hε)
    filter_upwards [ha (ε/2) (half_pos hε), ht'] with N hN hnear
    let v := sample (h N) (fun x : ι → ZMod (m N) => f (node (h N) x)) u
    have hdiff : dist (sample (h N) (A N) u) v < ε/2 := by
      unfold v
      by_cases hex : ∃ x : ι → ZMod (m N), u ∈ cell (h N) x
      · obtain ⟨x,hx⟩ := hex
        rw [sample_value (hh N) _ hx, sample_value (hh N) _ hx]
        exact hN x
      · rw [sample_off _ hex, sample_off _ hex, dist_self]
        exact half_pos hε
    exact (dist_triangle _ v _).trans_lt ((add_lt_add hdiff hnear).trans_eq (add_halves ε))
  have he := tendsto_integral_filter_of_dominated_convergence bound hm' hb bi hl
  simpa only [quadrature _ (hh _) _] using he

end
end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

section
variable {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ}

lemma mesh_pos (N : ℕ) : 0 < C.mesh N :=
  inv_pos.mpr (by exact_mod_cast (C.denominator N).pos)

lemma mesh_limit : Tendsto C.mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)

lemma period_mesh (N p : ℕ) : ((C.period p * C.denominator N).val : ℝ)*C.mesh N =
    ((C.period p).val : ℝ) := by
  change (((C.period p).val * (C.denominator N).val : ℕ) : ℝ) *
    ((C.denominator N).val : ℝ)⁻¹ = _
  rw [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (C.denominator N).pos.ne'), mul_one]

def placed (N p : ℕ) (x : Fin n → Site (C.period p * C.denominator N)) : Points n :=
  WithLp.toLp 2 (fun i => C.place N p (x i))

def reindex (n : ℕ) (l : ℕ+) : (Index n → ZMod l.val) ≃ (Fin n → Site l) :=
  Equiv.piCurry (fun (_ : Fin n) (_ : Axis) => ZMod l.val)

lemma node_placed (N p : ℕ) (x : Index n → ZMod (C.period p * C.denominator N).val) :
    pack n (node (C.mesh N) x) = placed C N p (reindex n _ x) := rfl

/-- Sufficient local estimate at each fixed physical period. All dependence on the
gauge dynamics is in the array of finite moments. The limiting density only has to
be continuous after multiplication by the separated test. -/
theorem wilson_limit (p : ℕ) (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n)
    (hp : C.suitable p t) (K : Points n → ℂ) (hc : Continuous (fun y => t y * K y))
    (hk : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x : Fin n → Site (C.period p * C.denominator N),
      dist (t (placed C N p x) * C.finiteMoment N p v x)
        (t (placed C N p x) * K (placed C N p x)) < ε) :
    Tendsto (fun N => C.smear N p v t) atTop (𝓝 (∫ y, t y * K y)) := by
  let f := fun u => t (pack n u) * K (pack n u)
  let A := fun (N : ℕ) (x : Fin n → Site (C.period p * C.denominator N)) =>
    t (placed C N p x) * C.finiteMoment N p v x
  have hf : Continuous f := hc.comp (pack_continuous n)
  have hu : ∀ u, f u ≠ 0 → ∀ i, -((C.period p).val:ℝ)/2 < u i ∧
      u i < ((C.period p).val:ℝ)/2 := by
    intro u hne i
    have hs : pack n u ∈ tsupport t :=
      subset_tsupport t (left_ne_zero_of_mul hne)
    rw [neg_div]
    exact hp hs i.1 i.2
  have hd : Fintype.card (Index n) = 4*n := by
    simp [Index, Fintype.card_sigma, Axis, Nat.mul_comm]
  have hA := lattice_integral (mesh_pos C) (fun N => period_mesh C N p) (mesh_limit C)
    f hf hu (fun N x => A N (reindex n _ x))
    (fun ε hε => (hk ε hε).mono fun _ he x => he (reindex n _ x))
  have hint : (∫ u, f u) = ∫ y, t y * K y :=
    (pack_preserves n).integral_comp' (fun y => t y * K y)
  rw [hint,hd] at hA
  simp_rw [Equiv.sum_comp] at hA
  exact hA

end
end YMScaling
end

noncomputable section

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Matrix MeasureTheory Set Filter Function Metric Bornology
open scoped InnerProductSpace Topology BigOperators Matrix.Norms.L2Operator

namespace YMUnit

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L15-L476 (via LTS Wiki)
abbrev Mone := (⊤ : Submodule ℂ ℂ)

def Iₗ : TestFunction →ₗ[ℂ] ℂ := (SchwartzMap.integralCLM ℂ volume).toLinearMap

def smOpPoint (c : ℂ) : Mone →ₗ[ℂ] Mone :=
  { toFun := fun s => ⟨c * s.1, Submodule.mem_top⟩,
    map_add' := by
      intro x y
      apply Subtype.ext
      simp [Submodule.coe_add, Submodule.coe_mk]
      ring_nf
    map_smul' := by
      intro z x
      apply Subtype.ext
      simp [Submodule.coe_mk]
      ring_nf }

def smearOp (ℓ : ℂ) (t : TestFunction) : Mone →ₗ[ℂ] Mone :=
  smOpPoint (ℓ • Iₗ t)

def fieldMid (ℓ : ℂ) : TestFunction →ₗ[ℂ] Mone →ₗ[ℂ] Mone :=
  { toFun := smearOp ℓ,
    map_add' := by
      intro t u
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [smOpPoint, smearOp, Iₗ, Submodule.coe_mk, LinearMap.map_add, mul_add]
      ring_nf
    map_smul' := by
      intro z t
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [smOpPoint, smearOp, Iₗ, Submodule.coe_mk]
      ring_nf }

def fieldOuter : ℂ →ₗ[ℂ] (TestFunction →ₗ[ℂ] Mone →ₗ[ℂ] Mone) :=
  { toFun := fieldMid,
    map_add' := by
      intro a b
      refine LinearMap.ext fun t => ?_
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [fieldMid, smearOp, smOpPoint, Iₗ, Submodule.coe_mk]
      ring_nf
    map_smul' := by
      intro z a
      refine LinearMap.ext fun t => ?_
      refine LinearMap.ext fun s => ?_
      apply Subtype.ext
      simp [fieldMid, smearOp, smOpPoint, Iₗ, Submodule.coe_mk]
      ring_nf }

def L1 : ProperLorentz :=
  ⟨1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) = 1
      exact LinearMap.det_id
    · intro x
      rfl
    · intro x
      rfl⟩

def Lmul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.1 * h.1, by
    refine ⟨?_, ?_, ?_⟩
    · change LinearMap.det (g.1.val.toLinearMap.comp h.1.val.toLinearMap) = 1
      rw [LinearMap.det_comp, g.2.1, h.2.1, mul_one]
    · intro x
      change minkowskiSquare (g.1.val (h.1.val x)) = _
      rw [g.2.2.1, h.2.2.1]
    · intro x
      change g.1.val (h.1.val x) ∈ forwardCone ↔ x ∈ forwardCone
      exact (g.2.2.2 _).trans (h.2.2.2 _)⟩

theorem shift_growth (b : Spacetime) :
    (fun x : Spacetime => x - b).HasTemperateGrowth := by
  exact (ContinuousLinearMap.id ℝ Spacetime).hasTemperateGrowth.sub (by fun_prop)

theorem shift_isometry (b : Spacetime) : Isometry (fun x : Spacetime => x - b) :=
  Isometry.of_dist_eq fun x y => dist_sub_right x y b

def pullTest (s : PoincareCoordinates) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (shift_growth s.2) (shift_isometry s.2).antilipschitz
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime s.1.val⁻¹) f)

theorem det1_vol {L : Spacetime →ₗ[ℝ] Spacetime} (hL : LinearMap.det L = 1) :
    Measure.map L volume = volume := by
  have hf : LinearMap.det L ≠ 0 := by rw [hL]; norm_num
  rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) (f := L) hf, hL]
  · simp [ENNReal.ofReal_one, inv_one, abs_one, one_smul]

theorem vol_shift (b : Spacetime) :
    Measure.map (fun x : Spacetime => x - b) volume = volume := by
  have hform : (fun x : Spacetime => x - b) = (fun x : Spacetime => (-b) + x) := by
    ext x; rw [sub_eq_add_neg, add_comm]
  rw [hform]
  exact MeasureTheory.map_add_left_eq_self volume (-b)

theorem vol_affine {Linv : Spacetime →L[ℝ] Spacetime} (hL : LinearMap.det Linv.toLinearMap = 1)
    (b : Spacetime) :
    Measure.map (fun x : Spacetime => Linv (x - b)) volume = volume := by
  have hf : LinearMap.det Linv.toLinearMap ≠ 0 := by rw [hL]; norm_num
  have hlin : Measure.map (Linv : Spacetime → Spacetime) volume = volume := by
    have : (Linv : Spacetime → Spacetime) = (Linv.toLinearMap : Spacetime → Spacetime) := by
      ext x; rfl
    rw [this, MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := volume) (f := Linv.toLinearMap) hf, hL]
    simp [ENNReal.ofReal_one, inv_one, abs_one, one_smul]
  have hsh : Measure.map (fun x : Spacetime => x - b) volume = volume := vol_shift b
  have hcomp : Measure.map (fun x : Spacetime => Linv (x - b)) volume =
      (Measure.map (fun x : Spacetime => x - b) volume).map Linv := by
    rw [MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hcomp, hsh, hlin]

abbrev Hone : HilbertSpace where
  carrier := ℂ
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance

abbrev Lone : FieldLabels where
  carrier := ℂ
  addCommGroup := inferInstance
  module := inferInstance

def fieldsOne : FieldSystem Hone Lone where
  domain := ⊤
  vacuum := ⟨(1 : ℂ), Submodule.mem_top⟩
  field := fieldOuter

def translationsOne : TranslationAction Hone where
  operator _ := ContinuousLinearMap.id ℂ Hone.carrier
  identity := rfl
  add _ _ := by simp
  unitary _ state := by simp
  stronglyContinuous _ := continuous_const

open scoped Classical in
noncomputable def projAt (A : Set Spacetime) : Hone.carrier →L[ℂ] Hone.carrier :=
  if (0 : Spacetime) ∈ A then ContinuousLinearMap.id ℂ Hone.carrier else 0

open scoped Classical in
theorem projAt_apply (A : Set Spacetime) (s : Hone.carrier) :
    projAt A s = if (0 : Spacetime) ∈ A then s else 0 := by
  by_cases h : (0 : Spacetime) ∈ A <;> simp [projAt, h]

def momentumOne : EnergyMomentumMeasure Hone where
  projection A := projAt A
  empty := by
    apply ContinuousLinearMap.ext
    intro s
    rw [projAt_apply, if_neg (by simp : (0 : Spacetime) ∉ (∅ : Set Spacetime))]
    rfl
  univ := by
    apply ContinuousLinearMap.ext
    intro s
    rw [projAt_apply, if_pos (Set.mem_univ (0 : Spacetime))]
    rfl
  intersection {left right} _ _ := by
    apply ContinuousLinearMap.ext
    intro s
    show (projAt left) ((projAt right) s) = (projAt (left ∩ right)) s
    rw [projAt_apply, projAt_apply, projAt_apply]
    split_ifs with h1 h2 h3 <;> simp_all [Set.mem_inter_iff]
  selfAdjoint {region} _ := by
    by_cases h : (0 : Spacetime) ∈ region
    · have hid : projAt region = ContinuousLinearMap.id ℂ Hone.carrier := by
        apply ContinuousLinearMap.ext
        intro s
        rw [projAt_apply, if_pos h]
        rfl
      rw [hid]
      exact ContinuousLinearMap.adjoint_id
    · have hz : projAt region = 0 := by
        apply ContinuousLinearMap.ext
        intro s
        rw [projAt_apply, if_neg h]
        rfl
      rw [hz]
      exact map_zero _
  countablyAdditive regions _ disjoint state := by
    by_cases h0 : ∃ i, (0 : Spacetime) ∈ regions i
    · obtain ⟨i, hi⟩ := h0
      have hdisj : ∀ j, j ≠ i → (0 : Spacetime) ∉ regions j := by
        intro j hj hjz
        exact Set.disjoint_left.mp (disjoint hj) hjz hi
      have hterm : ∀ j, projAt (regions j) state = if j = i then state else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [projAt_apply, if_pos hi]
          simp
        · rw [projAt_apply, if_neg (hdisj j hj), if_neg hj]
      have hmem : (0 : Spacetime) ∈ ⋃ i, regions i := Set.mem_iUnion_of_mem i hi
      have htarget : projAt (⋃ i, regions i) state = state := by
        rw [projAt_apply, if_pos hmem]
      rw [htarget]
      simp only [hterm]
      exact hasSum_ite_eq i state
    · have hall : ∀ i, (0 : Spacetime) ∉ regions i := by
        intro m hm
        exact h0 ⟨m, hm⟩
      have hterm : ∀ j, projAt (regions j) state = 0 := by
        intro j
        rw [projAt_apply, if_neg (hall j)]
      have htarget : projAt (⋃ i, regions i) state = 0 := by
        have hmem : (0 : Spacetime) ∉ ⋃ i, regions i := by
          intro hm
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
          exact hall i hi
        rw [projAt_apply, if_neg hmem]
      rw [htarget]
      simp only [hterm]
      exact hasSum_zero
  diagonal s := (ENNReal.ofReal (‖s‖ ^ 2)) • Measure.dirac (0 : Spacetime)
  finite s := by
    refine ⟨?_⟩
    have h : (((ENNReal.ofReal (‖s‖ ^ 2)) • Measure.dirac (0 : Spacetime)) Set.univ)
        = ENNReal.ofReal (‖s‖ ^ 2) := by
      rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ (0 : Spacetime)), mul_one]
    rw [h]
    exact ENNReal.ofReal_lt_top
  diagonalIdentity {region} hmeas state := by
    by_cases h : (0 : Spacetime) ∈ region
    · have hd : ((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime)) region
          = ENNReal.ofReal (‖state‖ ^ 2) := by
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
          MeasureTheory.Measure.dirac_apply_of_mem h, mul_one]
      show (((ENNReal.ofReal (‖state‖ ^ 2) • Measure.dirac (0 : Spacetime)).real region : ℝ) : ℂ)
          = inner ℂ state (projAt region state)
      rw [MeasureTheory.measureReal_def, hd, ENNReal.toReal_ofReal (sq_nonneg ‖state‖),
        projAt_apply, if_pos h]
      simp [inner_self_eq_norm_sq_to_K]
    · have hd : ((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime)) region = 0 := by
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
        by_cases hd0 : (0 : Spacetime) ∈ region
        · rw [MeasureTheory.Measure.dirac_apply_of_mem hd0, mul_one]
          exfalso
          exact h hd0
        · rw [MeasureTheory.Measure.dirac_apply]
          simp only [Set.indicator_of_notMem hd0]
          simp
      show (((ENNReal.ofReal (‖state‖ ^ 2) • Measure.dirac (0 : Spacetime)).real region : ℝ) : ℂ)
          = inner ℂ state (projAt region state)
      rw [MeasureTheory.measureReal_def, hd]
      rw [projAt_apply, if_neg h]
      simp [RCLike.inner_apply]

def actionOne : PoincareAction Hone Lone where
  Symmetry := PoincareCoordinates
  one := ⟨(L1, 0)⟩
  mul := ⟨fun g h => (Lmul g.1 h.1, g.1.val.val h.2 + g.2)⟩
  topology := inferInstance
  onStates _ := ContinuousLinearMap.id ℂ Hone.carrier
  onLabels _ := LinearEquiv.refl ℂ ℂ
  onTests := pullTest
  pureTranslation x := (L1, x)
  identity := rfl
  composition _ _ := by simp
  unitary _ state := by simp
  stronglyContinuous _ := continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates _ _ := ⟨rfl, rfl⟩
  translationCoordinates _ := ⟨rfl, rfl⟩
  pullback _ _ _ := rfl
  translationZero := rfl
  translationAdd x y := by
    change (L1, x + y) = (Lmul L1 L1, L1.val.val y + x)
    have h : L1 = Lmul L1 L1 := Subtype.ext (by simp [L1, Lmul])
    exact Prod.ext h (by change x + y = y + x; exact add_comm _ _)

def adjointLabelOne : Lone.carrier →ₛₗ[starRingEnd ℂ] Lone.carrier :=
  { toFun := fun ℓ => starRingEnd ℂ ℓ,
    map_add' := fun a b => map_add (starRingEnd ℂ) a b
    map_smul' := fun z ℓ => map_mul (starRingEnd ℂ) z ℓ }

def theoryOne : WightmanTheory Hone Lone where
  fields := fieldsOne
  adjointLabel := adjointLabelOne
  translations := translationsOne
  energyMomentum := momentumOne
  poincare := actionOne
  translationCompatibility _ := rfl

noncomputable def bumpTest : TestFunction :=
  SchwartzMap.postcompCLM (Complex.ofRealCLM) ((ExistsContDiffBumpBase.u_compact_support Spacetime).toSchwartzMap (ExistsContDiffBumpBase.u_smooth Spacetime))

theorem bumpTest_int_ne : Iₗ bumpTest ≠ 0 := by
  have hpos : (0 : ℝ) < ∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume := by
    refine (integral_pos_iff_support_of_nonneg ExistsContDiffBumpBase.u_nonneg ?_).mpr ?_
    · exact (ExistsContDiffBumpBase.u_continuous Spacetime).integrable_of_hasCompactSupport
        (ExistsContDiffBumpBase.u_compact_support Spacetime)
    · rw [ExistsContDiffBumpBase.u_support]; exact measure_ball_pos _ _ zero_lt_one
  have hint : (∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume) ≠ 0 := ne_of_gt hpos
  show Iₗ bumpTest ≠ 0
  have h2 : Iₗ bumpTest = ((∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume : ℝ) : ℂ) := by
    show ((SchwartzMap.integralCLM ℂ volume) bumpTest : ℂ) = _
    rw [SchwartzMap.integralCLM_apply]
    simp only [bumpTest, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
    show (∫ x : Spacetime, ((ExistsContDiffBumpBase.u x : ℝ) : ℂ) ∂volume) = ((∫ x : Spacetime, ExistsContDiffBumpBase.u x ∂volume : ℝ) : ℂ)
    exact integral_ofReal
  rw [h2]
  exact_mod_cast hint

theorem fieldsOne_apply (ℓ : ℂ) (t : TestFunction) (s : Mone) :
    (fieldsOne.field ℓ t s).1 = (ℓ • Iₗ t) * s.1 := rfl

theorem theoryOne_W0 : theoryOne.W0 where
  spectralRepresentation state momentum := by
    change charFun (((ENNReal.ofReal (‖state‖ ^ 2)) • Measure.dirac (0 : Spacetime))) momentum
      = inner ℂ state (ContinuousLinearMap.id ℂ Hone.carrier state)
    rw [charFun_apply, MeasureTheory.integral_smul_measure, integral_dirac]
    simp [inner_self_eq_norm_sq_to_K]
  positiveEnergy := by
    show projAt forwardConeᶜ = 0
    apply ContinuousLinearMap.ext
    intro s
    by_cases h0 : (0 : Spacetime) ∈ forwardConeᶜ
    · have hf : (0 : Spacetime) ∈ forwardCone := by
        have hsp : spatial (0 : Spacetime) = 0 := rfl
        simp [forwardCone, time, hsp]
      simp only [Set.mem_compl_iff] at h0
      exact absurd hf h0
    · rw [projAt_apply, if_neg h0]
      simp
  uniqueVacuum state _ := by
    refine ⟨state, ?_⟩
    change state • (1 : ℂ) = state
    simp

theorem fieldsOne_domain : fieldsOne.DomainAxioms where
  normalizedVacuum := by
    change ‖(1 : ℂ)‖ = 1
    simp
  denseDomain := by
    have h : (fieldsOne.domain : Set Hone.carrier) = Set.univ := by
      simp [fieldsOne]
    rw [h]
    exact dense_univ
  cyclicVacuum := by
    have hspan : Submodule.span ℂ (Set.range fun word ↦ (fieldsOne.vector word).1) = ⊤ := by
      apply eq_top_iff.mpr
      intro z hz
      have hmem : (1 : ℂ) ∈ Set.range fun word ↦ (fieldsOne.vector word).1 := by
        refine ⟨[], ?_⟩
        rfl
      have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range fun word ↦ (fieldsOne.vector word).1) :=
        Submodule.subset_span hmem
      have hz1 : (z : ℂ) = (z : ℂ) • (1 : ℂ) := by simp
      rw [hz1]
      exact Submodule.smul_mem _ z h1
    exact hspan.symm
  tempered label state := by
    have hcont : Continuous fun t : TestFunction => ((label : ℂ) • Iₗ t) * (state.1 : ℂ) := by
      apply Continuous.mul
      · exact Continuous.smul (f := fun _ : TestFunction => (label : ℂ)) (g := fun t : TestFunction => (Iₗ t : ℂ)) continuous_const (SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).continuous
      · exact continuous_const
    have hcont2 : Continuous fun t : TestFunction => (fieldsOne.field label t state).1 := by
      have heq : (fun t : TestFunction => (fieldsOne.field label t state).1) = fun t : TestFunction => ((label : ℂ) • Iₗ t) * (state.1 : ℂ) := by
        funext t
        exact fieldsOne_apply label t state
      rw [heq]
      exact hcont
    exact hcont2

theorem fieldsOne_adjoint : fieldsOne.AdjointAxiom adjointLabelOne := by
  intro label test left right
  change inner ℂ (((label : ℂ) • Iₗ test) * (left.1 : ℂ)) (right.1 : ℂ) =
      inner ℂ (left.1 : ℂ) (((starRingEnd ℂ (label : ℂ)) • Iₗ (conjugateTest test)) * (right.1 : ℂ))
  have hconj : Iₗ (conjugateTest test) = starRingEnd ℂ (Iₗ test) := by
    show (SchwartzMap.integralCLM ℂ volume) (conjugateTest test) = starRingEnd ℂ ((SchwartzMap.integralCLM ℂ volume) test)
    rw [SchwartzMap.integralCLM_apply, SchwartzMap.integralCLM_apply]
    simp only [conjugateTest, SchwartzMap.postcompCLM_apply]
    change (∫ x : Spacetime, starRingEnd ℂ (test x) ∂volume) = starRingEnd ℂ (∫ x : Spacetime, test x ∂volume)
    exact integral_conj
  rw [hconj]
  simp only [RCLike.inner_apply, smul_eq_mul]
  rw [map_mul, map_mul]
  ring

theorem theoryOne_W2 : theoryOne.W2 where
  labelIdentity label := rfl
  labelComposition g h label := rfl
  domainInvariant g := by
    intro z hz
    exact hz
  vacuumInvariant g := by
    show (theoryOne.poincare.onStates g) (theoryOne.fields.vacuum.1 : Hone.carrier) = theoryOne.fields.vacuum.1
    change (ContinuousLinearMap.id ℂ Hone.carrier) (theoryOne.fields.vacuum.1 : Hone.carrier) = theoryOne.fields.vacuum.1
    simp
  fieldCovariance g label test state := by
    have hdet' : LinearMap.det ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap.toLinearMap) = 1 := by
      have hd : LinearMap.det ((g.1.val : Spacetime →L[ℝ] Spacetime).toLinearMap) = 1 := g.1.property.1
      have hcomp : ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap.toLinearMap).comp ((g.1.val : Spacetime →L[ℝ] Spacetime).toLinearMap) = LinearMap.id := by
        apply LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
        show (((g.1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) : Spacetime →L[ℝ] Spacetime)
            (((g.1.val : (Spacetime →L[ℝ] Spacetime)ˣ) : Spacetime →L[ℝ] Spacetime) x)) = x
        have h1 : (g.1.val⁻¹ * g.1.val : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 := inv_mul_eq_one.mpr rfl
        rw [← mul_apply_eq_comp, ← Units.val_mul, h1]
        simp
      have hmul := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, hd, mul_one, LinearMap.det_id] at hmul
      exact hmul
    have hvol : Measure.map (fun x : Spacetime => ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap) (x - g.2)) volume = volume :=
      vol_affine hdet' g.2
    have hint : Iₗ (pullTest g test) = Iₗ test := by
      show (∫ x : Spacetime, pullTest g test x ∂volume) = ∫ x : Spacetime, test x ∂volume
      have hcomp : (∫ x : Spacetime, pullTest g test x ∂volume)
          = ∫ y : Spacetime, test y ∂(Measure.map (fun x : Spacetime => ((ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.1.val⁻¹).toContinuousLinearMap) (x - g.2)) volume) := by
        rw [MeasureTheory.integral_map]
        · rfl
        · fun_prop
        · fun_prop
      rw [hcomp, hvol]
    show (theoryOne.poincare.onStates g) ((theoryOne.fields.field label test state).1)
        = ((theoryOne.fields.field ((theoryOne.poincare.onLabels g) label) ((theoryOne.poincare.onTests g) test) ⟨(theoryOne.poincare.onStates g) (state.1 : Hone.carrier), Submodule.mem_top⟩).1)
    have e1 : ((theoryOne.poincare.onStates g) ((theoryOne.fields.field label test state).1) : Hone.carrier) = ((theoryOne.fields.field label test state).1 : Hone.carrier) := rfl
    have e2 : ((theoryOne.fields.field ((theoryOne.poincare.onLabels g) label) ((theoryOne.poincare.onTests g) test) ⟨(theoryOne.poincare.onStates g) (state.1 : Hone.carrier), Submodule.mem_top⟩).1 : Hone.carrier) = ((theoryOne.fields.field label (pullTest g test) ⟨(state.1 : ℂ), Submodule.mem_top⟩).1 : Hone.carrier) := rfl
    rw [e1, e2]
    have h1 := fieldsOne_apply label test ⟨state.1, Submodule.mem_top⟩
    have h2 := fieldsOne_apply label (pullTest g test) ⟨(state.1 : ℂ), Submodule.mem_top⟩
    rw [hint] at h2
    exact h1.trans h2.symm

theorem fieldsOne_faithful : fieldsOne.Faithful := by
  intro label hlabel
  refine ⟨bumpTest, ?_⟩
  intro hzero
  have happ : ∀ s : Mone, (fieldsOne.field label bumpTest s).1 = 0 := by
    intro s
    have hs : fieldsOne.field label bumpTest s = 0 := by rw [hzero]; rfl
    rw [hs]
    rfl
  have h1 := happ ⟨(1 : ℂ), Submodule.mem_top⟩
  rw [fieldsOne_apply] at h1
  simp only [mul_one] at h1
  have hsm : (label : ℂ) • Iₗ bumpTest = 0 := h1
  rcases smul_eq_zero.mp hsm with h | h
  · exact hlabel h
  · exact bumpTest_int_ne h

theorem fieldsOne_acts : fieldsOne.field (1 : ℂ) bumpTest ≠ 0 := by
  intro hzero
  have happ : ∀ s : Mone, (fieldsOne.field (1 : ℂ) bumpTest s).1 = 0 := by
    intro s
    have hs : fieldsOne.field (1 : ℂ) bumpTest s = 0 := by rw [hzero]; rfl
    rw [hs]
    rfl
  have h1 := happ ⟨(1 : ℂ), Submodule.mem_top⟩
  rw [fieldsOne_apply] at h1
  simp only [mul_one] at h1
  have hsm : (1 : ℂ) • Iₗ bumpTest = 0 := h1
  simp only [one_smul] at hsm
  exact bumpTest_int_ne hsm


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L489-L560 (via LTS Wiki)
/- Ambient compactness argument adapted from the Wilson pillar proof. -/
instance unitaryGroupCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let m := n + 1
  let M : Type := Matrix (Fin m) (Fin m) ℂ
  have hEq : (Matrix.unitaryGroup (Fin m) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    have hm : A ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
    have hnorm : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary ⟨h1, hA⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
  have hCompact : IsCompact {A : M | A * star A = 1} :=
    Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hCompact
  exact isCompact_iff_compactSpace.mp hCompact

instance subgroupCompact (g : GaugeGroup) : CompactSpace g.image :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact g.imageClosed)

instance subgroupSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have hA : Topology.IsEmbedding ((↑) : g.image → UnitaryRepresentation g.n) :=
    Topology.IsEmbedding.subtypeVal
  have hB : Topology.IsEmbedding
      ((↑) : UnitaryRepresentation g.n → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    Topology.IsEmbedding.subtypeVal
  have : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ)
    infer_instance
  exact (hB.comp hA).secondCountableTopology

theorem plaquette_continuous (g : GaugeGroup) (l : ℕ+) (x : Site l) (i j : Axis) :
    Continuous (fun U : Configuration g l => plaquette U x i j) := by
  unfold plaquette
  fun_prop

theorem energy_continuous (g : GaugeGroup) (l : ℕ+) :
    Continuous (wilsonEnergy (g := g) (l := l)) := by
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  refine continuous_const.sub (Continuous.div_const ?_ _)
  apply Complex.continuous_re.comp
  unfold Matrix.trace
  apply continuous_finsetSum
  intro i _
  have hP := plaquette_continuous g l p.1 p.2.val.1 p.2.val.2
  have hval : Continuous (fun u : g.image => (u.1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply i).comp (continuous_apply i)).comp (hval.comp hP)

theorem wilsonLaw_univ (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    wilsonLaw g l β haar univ = 1 := by
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let density := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have : IsProbabilityMeasure prior := by dsimp [prior]; infer_instance
  have hcont : Continuous density :=
    Real.continuous_exp.comp (continuous_const.mul (energy_continuous g l))
  have hint : Integrable density prior :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < ∫ V, density V ∂prior := integral_exp_pos hint
  change (prior.withDensity fun U => ENNReal.ofReal
    (density U / ∫ V, density V ∂prior)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
    (Eventually.of_forall fun U => div_nonneg (Real.exp_nonneg _) hZ.le)]
  simp only [div_eq_mul_inv, integral_mul_const, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L596-L617 (via LTS Wiki)
theorem suitable_eventually {g : GaugeGroup} (C : WilsonFamily g)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p : ℕ in atTop, C.suitable p t := by
  have hcompact : IsCompact (tsupport t) := t.hasCompactSupport
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Points n)).mp hcompact.isBounded
  obtain ⟨l, hl⟩ := exists_nat_gt (2 * R)
  have hperiod (p : ℕ) : p + 1 ≤ (C.period p).val := by
    induction p with
    | zero => exact (C.period 0).pos
    | succ p ih =>
      have hp : (C.period p).val < (C.period (p + 1)).val := C.periodStrict (Nat.lt_succ_self p)
      omega
  filter_upwards [eventually_ge_atTop l] with p hp
  intro x hx i a
  have hnorm : ‖x‖ ≤ R := by simpa using hR hx
  have hcoord : |x i a| ≤ R := by
    change ‖x i a‖ ≤ R
    exact ((PiLp.norm_apply_le (x i) a).trans (PiLp.norm_apply_le x i)).trans hnorm
  have hlarge : R < ((C.period p).val : ℝ) / 2 := by
    have h : (l : ℝ) ≤ ((C.period p).val : ℝ) := by exact_mod_cast (le_trans hp ((Nat.le_succ p).trans (hperiod p)))
    linarith
  exact abs_lt.mp (hcoord.trans_lt hlarge)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L686-L700 (via LTS Wiki)
theorem pUnitDiracOpenPos' :
    (Measure.dirac PUnit.unit : Measure PUnit).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  have hUuniv : U = Set.univ := by
    ext z
    refine ⟨?_, ?_⟩
    · intro _
      exact Set.mem_univ z
    · intro _
      have hzx : z = x := Subsingleton.elim z x
      subst z
      exact hx
  rw [hUuniv, Measure.dirac_apply_of_mem (Set.mem_univ PUnit.unit)]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H2.R1.H1.lean#L707-L720 (via LTS Wiki)
theorem fieldsOne_locality : fieldsOne.LocalCommutativity := by
  intro l₁ l₂ t₁ t₂ _ state
  apply Subtype.ext
  have h1 := fieldsOne_apply l₁ t₁ ((fieldsOne.field l₂ t₂) state)
  have h2 := fieldsOne_apply l₂ t₂ state
  have h3 := fieldsOne_apply l₂ t₂ ((fieldsOne.field l₁ t₁) state)
  have h4 := fieldsOne_apply l₁ t₁ state
  rw [h2] at h1
  rw [h4] at h3
  rw [h1, h3]
  ring

theorem theoryOne_Axioms : theoryOne.Axioms :=
  ⟨theoryOne_W0, ⟨fieldsOne_domain, fieldsOne_adjoint⟩, theoryOne_W2, ⟨fieldsOne_locality⟩⟩

end YMUnit
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

abbrev Mat (g : GaugeGroup) := Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ
abbrev mat (a : g.image) : Mat g := a.1.1
def cost (a : g.image) := 1 - (mat a).trace.re / ((g.n + 1 : ℕ) : ℝ)
def dim (g : GaugeGroup) : ℝ := ((g.n + 1 : ℕ) : ℝ)
lemma dim_pos (g : GaugeGroup) : 0 < dim g := by unfold dim; positivity

lemma cost_cont : Continuous (cost (g := g)) := by
  refine continuous_const.sub (Continuous.div_const (Complex.continuous_re.comp ?_) _)
  unfold mat Matrix.trace
  refine continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous (mat (g := g)) := continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply i).comp (continuous_apply i)).comp hc

lemma sq_frob (a : Mat g) : ‖a‖ ^ 2 = (a * star a).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.ofReal_re, Real.rpow_two, Complex.normSq_eq_norm_sq]

lemma orth (a : g.image) : mat a * star (mat a) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp a.1.2

@[simp] lemma mat_mul (a b : g.image) : mat (a*b) = mat a * mat b := rfl
@[simp] lemma mat_inv (a : g.image) : mat a⁻¹ = star (mat a) :=
  Matrix.UnitaryGroup.inv_val a.1
@[simp] lemma mat_one : mat (1 : g.image) = 1 := rfl
@[simp] lemma cost_one : cost (1 : g.image) = 0 := by
  simp [cost, Matrix.trace_one, Fintype.card_fin, div_self (show (g.n:ℝ)+1 ≠ 0 by positivity)]

lemma cost_comm (a b : g.image) : cost (a*b) = cost (b*a) := by
  unfold cost
  rw [mat_mul, mat_mul, Matrix.trace_mul_comm]

@[simp] lemma cost_conj (a b : g.image) : cost (a*b*a⁻¹) = cost b := by
  rw [cost_comm, inv_mul_cancel_left]

@[simp] lemma cost_inv (a : g.image) : cost a⁻¹ = cost a := by
  simp [cost, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

lemma dist_cost (a b : g.image) :
    ‖mat a - mat b‖ ^ 2 = 2 * dim g * cost (a*b⁻¹) := by
  have he : (mat b * star (mat a)).trace.re = (mat a * star (mat b)).trace.re := by
    conv_lhs => rw [show mat b * star (mat a) = star (mat a * star (mat b)) by simp]
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [sq_frob, star_sub, sub_mul, mul_sub, mul_sub, orth, orth, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  unfold cost dim
  simp only [Complex.sub_re, Complex.natCast_re, mat_mul, mat_inv, he]
  field_simp
  ring

lemma norm_cost (a : g.image) :
    ‖mat a - 1‖ ^ 2 = 2 * dim g * cost a := by simpa using dist_cost a 1

lemma cost_nonneg (a : g.image) : 0 ≤ cost a := by
  have h := sq_nonneg ‖mat a - 1‖
  rw [norm_cost] at h
  exact nonneg_of_mul_nonneg_right h (by have := dim_pos g; positivity)

lemma cost_zero (a : g.image) : cost a = 0 ↔ a = 1 := by
  refine ⟨fun h => ?_, by rintro rfl; exact cost_one⟩
  have e := norm_cost a
  rw [h, mul_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at e
  exact Subtype.ext (Subtype.ext e)

lemma cost_le (a : g.image) : cost a ≤ 2 := by
  have hu (x : g.image) : ‖mat x‖ ^ 2 = dim g := by
    rw [sq_frob, orth, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]; rfl
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (mat a) (mat (1 : g.image))) 2
  rw [mat_one, norm_cost] at h
  have h1 := hu 1
  rw [mat_one] at h1
  apply le_of_mul_le_mul_left _ (show 0 < 2 * dim g by have := dim_pos g; positivity)
  nlinarith [hu a, sq_nonneg (‖mat a‖ - ‖(1 : Mat g)‖)]

lemma cost_mul_le (a b : g.image) : cost (a*b) ≤ 2 * (cost a + cost b) := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (mat a-1) (mat b⁻¹-1)) 2
  rw [sub_sub_sub_cancel_right, dist_cost, inv_inv] at h2
  apply le_of_mul_le_mul_left _ (show 0 < 2 * dim g by have := dim_pos g; positivity)
  have he := norm_cost b⁻¹
  rw [cost_inv] at he
  nlinarith [norm_cost a, sq_nonneg (‖mat a - 1‖ - ‖mat b⁻¹ - 1‖)]

lemma cost_four (a b c d : g.image) :
    cost (a * (b * (c⁻¹ * d⁻¹))) ≤ 4 * (cost a + cost b + cost c + cost d) := by
  rw [← mul_assoc]
  have h := cost_mul_le c⁻¹ d⁻¹
  rw [cost_inv, cost_inv] at h
  linarith [cost_mul_le (a*b) (c⁻¹*d⁻¹), cost_mul_le a b]
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

/-- Cover a Frobenius sublevel set by translated smaller ones, uniformly
in its radius. No regularity of exponential coordinates is needed. -/
theorem sublevels (g : GaugeGroup) : ∃ K : ℕ, 1 ≤ K ∧
    ∀ (μ : Measure g.image) [μ.IsMulLeftInvariant] (t : ℝ),
      μ {u | cost u < t} ≤ (K : ℝ≥0∞) * μ {u | cost u < t / 192} := by
  obtain ⟨B, -, hfin, hB⟩ := (isCompact_closedBall (0 : Mat g) 1).finite_cover_balls
    (show (0:ℝ) < 1 / 32 by norm_num)
  refine ⟨hfin.toFinset.card+1, Nat.le_add_left _ _, ?_⟩
  intro μ _ t
  by_cases ht : 0 < t
  · let r := Real.sqrt (2 * dim g * t)
    have hd := dim_pos g
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have he : r^2 = 2 * dim g * t := Real.sq_sqrt (by positivity)
    let f (u : g.image) := r⁻¹ • (mat u - 1)
    have hsmall (u : g.image) (hu : cost u < t) : f u ∈ closedBall (0 : Mat g) 1 := by
      rw [mem_closedBall, dist_zero_right, show f u = r⁻¹ • (mat u - 1) from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact le_of_sq_le_sq (by rw [norm_cost, he]; gcongr) hr.le
    let A (b : Mat g) := {u | f u ∈ ball b (1/32)}
    have hcover : {u : g.image | cost u < t} ⊆ ⋃ b ∈ hfin.toFinset, A b := by
      intro u hu
      obtain ⟨b,hb,hbu⟩ := mem_iUnion₂.mp (hB (hsmall u hu))
      exact mem_iUnion₂.mpr ⟨b, hfin.mem_toFinset.mpr hb, hbu⟩
    let C : Set g.image := {u | cost u < t/192}
    have hcap (b : Mat g) : μ (A b) ≤ μ C := by
      rcases (A b).eq_empty_or_nonempty with h|⟨v,hv⟩
      · simp [h]
      rw [← measure_preimage_mul μ v⁻¹ C]
      refine measure_mono fun u hu => ?_
      change cost (v⁻¹*u) < t/192
      have hh : dist (f u) (f v) < 1/16 :=
        lt_of_le_of_lt (dist_triangle_right _ _ b)
          (by linarith [mem_ball.mp (show f u ∈ ball b (1/32) from hu),
                        mem_ball.mp (show f v ∈ ball b (1/32) from hv)])
      rw [dist_eq_norm] at hh
      unfold f at hh
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr] at hh
      have hs := pow_lt_pow_left₀ hh (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
      rw [dist_cost, mul_pow, he, cost_comm] at hs
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * dim g by positivity)
      nlinarith [mul_pos hd ht]
    calc
      _ ≤ ∑ b ∈ hfin.toFinset, μ (A b) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _b ∈ hfin.toFinset, μ C := Finset.sum_le_sum fun b _ => hcap b
      _ = (hfin.toFinset.card : ℝ≥0∞) * μ C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
  · have h : {u : g.image | cost u < t} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun u hu => ht (lt_of_le_of_lt (cost_nonneg u) hu)
    simp [h]
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

lemma right_invariant (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  refine ⟨fun a => ?_⟩
  have : IsProbabilityMeasure (μ.map (· * a)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const a) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

def temp (β : ℝ) (u : g.image) := Real.exp (-β * cost u)
def z (μ : Measure g.image) (β : ℝ) := ∫ u, temp β u ∂μ

lemma temp_cont (β : ℝ) : Continuous (temp (g := g) β) :=
  Real.continuous_exp.comp (continuous_const.mul cost_cont)

lemma temp_int (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ) :
    Integrable (temp β) μ :=
  (temp_cont β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma z_pos (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ) : 0 < z μ β :=
  integral_exp_pos (temp_int μ β)

lemma z_layer (μ : Measure g.image) [IsProbabilityMeasure μ] (β : ℝ) :
    ENNReal.ofReal (z μ β) = ∫⁻ t : ℝ in Ioi 0, μ {a | t < temp β a} := by
  have hp : 0 ≤ᵐ[μ] temp β := Eventually.of_forall fun _ => Real.exp_nonneg _
  rw [← lintegral_eq_lintegral_meas_lt μ hp (temp_int μ β).aemeasurable, z,
    ofReal_integral_eq_lintegral_ofReal (temp_int μ β) hp]

theorem z_compare (g : GaugeGroup) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
      (β : ℝ), 0 < β → z μ (β / 2) ≤ K * z μ (96 * β) := by
  obtain ⟨K,hK,h⟩ := sublevels g
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  intro μ _ _ β hβ
  apply (ENNReal.ofReal_le_ofReal_iff (by have := z_pos μ (96 * β); positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, z_layer, z_layer,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have h1 : {a : g.image | t < temp (β / 2) a} =
      {a | cost a < -Real.log t / (β / 2)} := by
    ext a
    simp only [mem_ofPred_eq, temp, ← Real.log_lt_iff_lt_exp ht', lt_div_iff₀ (by positivity : 0 < β/2)]
    constructor <;> intro ha <;> linarith
  have h2 : {a : g.image | t < temp (96 * β) a} =
      {a | cost a < -Real.log t / (β / 2) / 192} := by
    ext a
    simp only [mem_ofPred_eq, temp, ← Real.log_lt_iff_lt_exp ht',
      lt_div_iff₀ (by norm_num : (0:ℝ) < 192), lt_div_iff₀ (by positivity : 0 < β/2)]
    constructor <;> intro ha <;> linarith
  rw [h1,h2]
  exact h μ _

end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

abbrev Edge (l : ℕ+) := Site l × Axis
abbrev prior (l : ℕ+) (μ : Measure g.image) : Measure (Configuration g l) :=
  Measure.pi fun _ => μ

def layer (r : Edge l → ℕ) (n : ℕ) (v : Configuration g l) : Configuration g l :=
  fun i => if r i = n then v i else 1

lemma layer_cont (r : Edge l → ℕ) (n : ℕ) :
    Continuous (layer (g := g) r n) := by
  refine continuous_pi fun i => ?_
  unfold layer
  by_cases h : r i = n
  · simpa only [if_pos h] using (show Continuous (fun v : Configuration g l => v i) from continuous_apply i)
  · simp only [if_neg h]; exact continuous_const

lemma layer_avg (r : Edge l → ℕ) (μ : Measure g.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (n : ℕ)
    (F : Configuration g l → ℝ) (hF : Continuous F) :
    ∫ u, ∫ v, F (layer r n v * u) ∂prior l μ ∂prior l μ = ∫ u, F u ∂prior l μ := by
  have hc : Continuous (uncurry fun (u v : Configuration g l) => F (layer r n v * u)) :=
    hF.comp (((layer_cont r n).comp continuous_snd).mul continuous_fst)
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_mul_left_eq_self F]
  simp

/-- A triangular left/right change of Haar variables. At each rank one
can use all the variables at preceding ranks as continuous multipliers. -/
theorem triangular (r : Edge l → ℕ) (μ : Measure g.image)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (A B : Configuration g l → Configuration g l)
    (hA : Continuous A) (hB : Continuous B)
    (ht : ∀ (u v : Configuration g l) (i : Edge l),
      (∀ j, r j < r i → u j = v j) → A u i = A v i ∧ B u i = B v i)
    (F : Configuration g l → ℝ) (hF : Continuous F) :
    ∫ u, F (A u * u * B u) ∂prior l μ = ∫ u, F u ∂prior l μ := by
  have : μ.IsMulRightInvariant := right_invariant μ
  let T (k : ℕ) (u : Configuration g l) : Configuration g l :=
    fun i => if r i < k then A u i * u i * B u i else u i
  have hc (k : ℕ) : Continuous (fun u => F (T k u)) := by
    refine hF.comp (continuous_pi fun i => ?_)
    unfold T
    by_cases h : r i < k
    · simp only [if_pos h];fun_prop
    · simp only [if_neg h];exact continuous_apply i
  have hstep (n : ℕ) (u v : Configuration g l) :
      T (n+1) (layer r n v * u) =
      T n (layer r n (A u * v * (u * B u * u⁻¹)) * u) := by
    funext i
    have hh (w : Configuration g l) (hi : r i ≤ n) :
        A (layer r n w * u) i = A u i ∧ B (layer r n w * u) i = B u i := by
      apply ht
      intro j hj
      simp only [Pi.mul_apply, layer, if_neg (show r j ≠ n by omega), one_mul]
    by_cases hi : r i ≤ n
    · simp only [T, if_pos (show r i < n+1 by omega), (hh _ hi).1, (hh _ hi).2]
      rcases lt_or_eq_of_le hi with h|h
      · simp only [if_pos h, Pi.mul_apply, layer, if_neg h.ne, one_mul]
      · simp only [if_neg (show ¬r i < n by omega), Pi.mul_apply, layer, if_pos h,
          Pi.inv_apply]
        group
    · simp only [T, if_neg (show ¬r i < n+1 by omega), if_neg (show ¬r i < n by omega),
        Pi.mul_apply, layer, if_neg (show r i ≠ n by omega), one_mul]
  have hmain (n : ℕ) : ∫ u, F (T n u) ∂prior l μ = ∫ u, F u ∂prior l μ := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [← ih, ← layer_avg r μ n _ (hc (n+1)), ← layer_avg r μ n _ (hc n)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [hstep]
      let f (v : Configuration g l) := F (T n (layer r n v * u))
      exact (integral_mul_left_eq_self (μ := prior l μ)
        (fun v => f (v * (u * B u * u⁻¹))) (A u)).trans
        (integral_mul_right_eq_self f (u * B u * u⁻¹))
  let m := Finset.univ.sup r
  have he (u : Configuration g l) : T (m+1) u = A u * u * B u := by
    funext i
    have h : r i ≤ m := Finset.le_sup (f := r) (Finset.mem_univ i)
    simp only [T, if_pos (show r i < m+1 by omega), Pi.mul_apply]
  simpa only [he] using hmain (m+1)
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

abbrev δ (i : Axis) : Site l := Pi.single i 1
def sites (l : ℕ+) : ℝ := Fintype.card (Site l)
def cut (x : Site l) : ℝ := if x 0 = 0 then 1 else 0
def surface (l : ℕ+) : ℝ := ∑ x : Site l, cut x
def leaf (U : Configuration g l) (x : Site l) (d : Directions) :=
  cost (plaquette U x d.1.1 d.1.2)
def part (U : Configuration g l) (e : Edge l) : ℝ :=
  if e.2 = 0 then 0 else cost (U e)
def horiz (U : Configuration g l) : ℝ := ∑ e, part U e

lemma sites_pos (l : ℕ+) : 0 < sites l := by
  unfold sites
  exact_mod_cast Fintype.card_pos
lemma surface_nn (l : ℕ+) : 0 ≤ surface l := by
  apply Finset.sum_nonneg
  intro i _
  unfold cut
  split <;> norm_num

lemma sum_shift (f : Site l → ℝ) (v : Site l) : ∑ x, f (x+v) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight v) f

lemma surface_id (l : ℕ+) : (l.val : ℝ) * surface l = sites l := by
  have hh (x : Site l) : ∑ i : ZMod l.val, cut (x+(Pi.single (0:Axis) i : Site l)) = 1 := by
    simp only [cut, Pi.add_apply, Pi.single_eq_same, add_eq_zero_iff_neg_eq]
    exact Fintype.sum_ite_eq _ (fun _ => 1)
  calc
    _ = ∑ _i : ZMod l.val, surface l := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
    _ = ∑ i : ZMod l.val, ∑ x : Site l, cut (x+(Pi.single (0:Axis) i : Site l)) :=
      by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (sum_shift (l := l) cut (Pi.single (0:Axis) i)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sites]

lemma before (x : Site l) (h : x 0 ≠ 0) :
    ((x - δ (l := l) 0) 0).val + 1 = (x 0).val := by
  have hp : 0 < (x 0).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp h)
  have he : (x - δ (l := l) 0) 0 = (((x 0).val-1 : ℕ) : ZMod l.val) := by
    rw [Nat.cast_sub hp, ZMod.natCast_zmod_val, Nat.cast_one, Pi.sub_apply, δ, Pi.single_eq_same]
  rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (x 0).val_lt; omega)]
  omega

lemma after (x : Site l) (h : (x + δ (l := l) 0) 0 ≠ 0) :
    ((x + δ (l := l) 0) 0).val = (x 0).val + 1 := by simpa using (before _ h).symm

lemma face_sum (U : Configuration g l) :
    wilsonEnergy U = ∑ x : Site l, ∑ d : Directions, leaf U x d :=
  Fintype.sum_prod_type (fun p : Site l × Directions => leaf U p.1 p.2)

lemma horizontal_sum (U : Configuration g l) :
    horiz U = ∑ x : Site l, ∑ i : Axis, part U (x,i) :=
  Fintype.sum_prod_type (part U)

lemma leaf_nn (U : Configuration g l) (x : Site l) (d : Directions) :
    0 ≤ leaf U x d := cost_nonneg _

lemma six : Fintype.card Directions = 6 := by decide

lemma axes (f : Directions → ℝ) :
    ∑ d, f d = f ⟨(0,1), by decide⟩ + f ⟨(0,2), by decide⟩ + f ⟨(0,3), by decide⟩
      + f ⟨(1,2), by decide⟩ + f ⟨(1,3), by decide⟩ + f ⟨(2,3), by decide⟩ := by
  let e : Fin 6 → Directions := ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(0,3), by decide⟩,
    ⟨(1,2), by decide⟩, ⟨(1,3), by decide⟩, ⟨(2,3), by decide⟩]
  have he : Bijective e := by unfold e; decide
  rw [← (Equiv.ofBijective e he).sum_comp f]
  change ∑ i, f (e i) = _
  simp [Fin.sum_univ_succ, e, add_assoc]

lemma horiz_cont : Continuous (horiz (g := g) (l := l)) := by
  refine continuous_finsetSum _ fun e _ => ?_
  unfold part
  by_cases h : e.2 = 0
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]; exact cost_cont.comp (continuous_apply e)
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}




/-- Replace each transverse link off the first slice by the plaquette
ending at it. All left and right multipliers use earlier variables. -/
def height (e : Edge l) : ℕ := if e.2 = 0 then 0 else (e.1 0).val + 1
def marked (e : Edge l) := e.2 ≠ 0 ∧ e.1 0 ≠ 0
def leftP (U : Configuration g l) : Configuration g l := fun e =>
  if marked e then U (e.1-(δ (l := l) 0),0) else 1
def rightP (U : Configuration g l) : Configuration g l := fun e =>
  if marked e then (U (e.1-(δ (l := l) 0)+(δ (l := l)) e.2,0))⁻¹ * (U (e.1-(δ (l := l) 0),e.2))⁻¹ else 1
def curls (U : Configuration g l) := leftP U * U * rightP U

lemma curl_integral (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (F : Configuration g l → ℝ) (hF : Continuous F) :
    ∫ U, F (curls U) ∂prior l μ = ∫ U, F U ∂prior l μ := by
  refine triangular height μ leftP rightP ?_ ?_ ?_ F hF
  · refine continuous_pi fun e => ?_
    unfold leftP
    by_cases h : marked e <;> simp only [h, if_true, if_false] <;> fun_prop
  · refine continuous_pi fun e => ?_
    unfold rightP
    by_cases h : marked e <;> simp only [h, if_true, if_false] <;> fun_prop
  intro u v e h
  by_cases hm : marked e
  · have h0 (x : Site l) : u (x,0) = v (x,0) := by
      apply h
      simp [height, hm.1]
    have h1 : u (e.1-(δ (l := l) 0),e.2) = v (e.1-(δ (l := l) 0),e.2) := by
      apply h
      simp only [height, if_neg hm.1]
      have := before e.1 hm.2
      omega
    simp only [leftP, rightP, if_pos hm, h0, h1, and_self]
  · simp [leftP,rightP,hm]

lemma part_curls (U : Configuration g l) (x : Site l) (d : Directions) (h : d.1.1 = 0) :
    part (curls U) (x,d.1.2) ≤ leaf U (x-(δ (l := l) 0)) d + 2 * cut x := by
  have hn : d.1.2 ≠ 0 := by have hi := d.2; rw [h] at hi; exact ne_of_gt hi
  simp only [part, if_neg hn, leaf, h]
  by_cases hx : x 0 = 0
  · simp only [cut, if_pos hx]
    linarith [cost_le (curls U (x,d.1.2)), cost_nonneg (plaquette U (x-(δ (l := l) 0)) 0 d.1.2)]
  have he : marked (x,d.1.2) := ⟨hn,hx⟩
  simp only [curls, leftP, rightP, Pi.mul_apply, if_pos he, cut, if_neg hx,
    plaquette, show x - (δ (l := l) 0) + Pi.single (0:Axis) (1 : ZMod l.val) = x from sub_add_cancel _ _,
    δ, mul_assoc, mul_zero, add_zero, le_refl]

lemma curl_energy (U : Configuration g l) : horiz (curls U) ≤ wilsonEnergy U + 6 * surface l := by
  let f (x : Site l) := ∑ d, leaf U x d
  have he : ∑ x, f (x - (δ (l := l) 0)) = wilsonEnergy U := by
    rw [face_sum]
    exact Equiv.sum_comp (Equiv.subRight (δ (l := l) 0)) f
  rw [horizontal_sum, ← he, surface, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold f
  rw [Fin.sum_univ_four, axes]
  have h0 : part (curls U) (x,0) = 0 := by simp [part]
  rw [h0]
  have h1 := part_curls U x ⟨(0,1), by decide⟩ rfl
  have h2 := part_curls U x ⟨(0,2), by decide⟩ rfl
  have h3 := part_curls U x ⟨(0,3), by decide⟩ rfl
  linarith [leaf_nn U (x-(δ (l := l) 0)) ⟨(1,2), by decide⟩,
    leaf_nn U (x-(δ (l := l) 0)) ⟨(1,3), by decide⟩, leaf_nn U (x-(δ (l := l) 0)) ⟨(2,3), by decide⟩]
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}




def gauge (s : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => s e.1 * U e * (s (e.1 + (δ (l := l)) e.2))⁻¹

lemma gauge_leaf (s : Site l → g.image) (U : Configuration g l) (x : Site l) (d : Directions) :
    leaf (gauge s U) x d = leaf U x d := by
  have he (i j : Axis) : plaquette (gauge s U) x i j =
      s x * plaquette U x i j * (s x)⁻¹ := by
    unfold plaquette gauge
    simp only [δ, add_right_comm x (Pi.single i (1 : ZMod l.val)) (Pi.single j (1 : ZMod l.val))]
    group
  unfold leaf
  rw [he, cost_conj]

lemma gauge_energy (s : Site l → g.image) (U : Configuration g l) :
    wilsonEnergy (gauge s U) = wilsonEnergy U := by
  simp only [face_sum, gauge_leaf]

def along (U : Configuration g l) : ℕ → Site l → g.image
  | 0, _ => 1
  | n+1, x => along U n (x-(δ (l := l) 0)) * U (x-(δ (l := l) 0),0)

def axial (U : Configuration g l) (x : Site l) := along U (x 0).val x

lemma axial_cont (x : Site l) : Continuous (fun U : Configuration g l => axial U x) := by
  suffices hh : ∀ (n : ℕ) (y : Site l), Continuous (fun U : Configuration g l => along U n y) from
    hh _ _
  intro n
  induction n with
  | zero => intro y; simp only [along]; exact continuous_const
  | succ n ih =>
    intro y
    simp only [along]
    exact (ih (y-(δ (l := l) 0))).mul (continuous_apply _)

lemma axial_dep (u v : Configuration g l) (he : ∀ x : Site l, u (x,0) = v (x,0)) :
    axial u = axial v := by
  have hh (n : ℕ) (x : Site l) : along u n x = along v n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp only [along,ih,he]
  exact funext fun x => hh _ _

lemma axial_one (U : Configuration g l) (x : Site l) (h : (x+(δ (l := l) 0)) 0 ≠ 0) :
    gauge (axial U) U (x,0) = 1 := by
  change axial U x * U (x,0) * (axial U (x+(δ (l := l) 0)))⁻¹ = 1
  unfold axial
  rw [after x h, along, add_sub_cancel_right, mul_inv_cancel]

def leftG (U : Configuration g l) : Configuration g l := fun e =>
  if e.2 = 0 then 1 else axial U e.1
def rightG (U : Configuration g l) : Configuration g l := fun e =>
  if e.2 = 0 then 1 else (axial U (e.1 + (δ (l := l)) e.2))⁻¹
def flat (U : Configuration g l) := leftG U * U * rightG U

lemma flat_integral (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (F : Configuration g l → ℝ) (hF : Continuous F) :
    ∫ U, F (flat U) ∂prior l μ = ∫ U, F U ∂prior l μ := by
  refine triangular height μ leftG rightG ?_ ?_ ?_ F hF
  · refine continuous_pi fun e => ?_
    unfold leftG
    by_cases h : e.2 = 0
    · simp only [if_pos h]; exact continuous_const
    · simp only [if_neg h]; exact axial_cont _
  · refine continuous_pi fun e => ?_
    unfold rightG
    by_cases h : e.2 = 0
    · simp only [if_pos h]; exact continuous_const
    · simp only [if_neg h]; exact (axial_cont _).inv
  intro u v e h
  by_cases hm : e.2 = 0
  · simp [leftG,rightG,hm]
  have h0 (x : Site l) : u (x,0) = v (x,0) := by
    apply h
    simp [height, hm]
  simp only [leftG,rightG,axial_dep u v h0,and_self]

end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}




lemma along_sum (U : Configuration g l) (i : Axis) :
    ∑ x, cost (gauge (axial U) U (x,i)) ≤ horiz (flat U) + 2 * surface l := by
  have he : ∑ x : Site l, 2 * cut (x+(δ (l := l) 0)) = 2 * surface l := by
    rw [← Finset.mul_sum, sum_shift]; rfl
  rw [horizontal_sum, ← he, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hnn (j : Axis) (_ : j ∈ Finset.univ) : 0 ≤ part (flat U) (x,j) := by
    unfold part
    split
    · exact le_rfl
    · exact cost_nonneg _
  by_cases hi : i = 0
  · subst i
    have := Finset.sum_nonneg hnn
    by_cases h : (x+(δ (l := l) 0)) 0 = 0
    · simp only [cut, if_pos h]
      linarith [cost_le (gauge (axial U) U (x,0))]
    · rw [axial_one U x h, cost_one]
      simpa only [cut, if_neg h, mul_zero, add_zero] using this
  have hh := Finset.single_le_sum hnn (Finset.mem_univ i)
  have hc : 0 ≤ 2 * cut (x+(δ (l := l) 0)) := by unfold cut; split <;> norm_num
  apply le_add_of_le_of_nonneg _ hc
  simpa only [part, flat, Pi.mul_apply, leftG, rightG, if_neg hi, gauge] using hh

lemma upper_by_links (U : Configuration g l) (b : ℝ)
    (hu : ∀ i : Axis, ∑ x, cost (U (x,i)) ≤ b) :
    wilsonEnergy U ≤ 96 * b := by
  have hs (i : Axis) (v : Site l) : ∑ x, cost (U (x+v,i)) ≤ b :=
    le_trans (sum_shift (fun x => cost (U (x,i))) v).le (hu i)
  rw [face_sum, Finset.sum_comm]
  calc
    _ ≤ ∑ _d : Directions, (16*b) := by
      refine Finset.sum_le_sum fun d _ => ?_
      let i := d.1.1
      let j := d.1.2
      calc
        _ ≤ ∑ x : Site l, 4 * (cost (U (x,i)) + cost (U (x+(δ (l := l)) i,j)) +
              cost (U (x+(δ (l := l)) j,i)) + cost (U (x,j))) :=
          Finset.sum_le_sum fun x _ => cost_four _ _ _ _
        _ ≤ _ := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          linarith [hu i, hs j ((δ (l := l)) i), hs i ((δ (l := l)) j), hu j]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, six]; ring

lemma flat_energy (U : Configuration g l) :
    wilsonEnergy U ≤ 96 * (horiz (flat U) + 2 * surface l) := by
  rw [← gauge_energy (axial U) U]
  exact upper_by_links _ _ (along_sum U)
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

def weight (β : ℝ) (U : Configuration g l) := Real.exp (-β * wilsonEnergy U)
def hweight (β : ℝ) (U : Configuration g l) := Real.exp (-β * horiz U)
def Z (μ : Measure g.image) (l : ℕ+) (β : ℝ) := ∫ U, weight β U ∂prior l μ
def bulk (μ : Measure g.image) (l : ℕ+) (β : ℝ) := ∫ U, hweight β U ∂prior l μ
lemma weight_cont (β : ℝ) : Continuous (weight (g := g) (l := l) β) :=
  Real.continuous_exp.comp (continuous_const.mul (YMUnit.energy_continuous g l))
lemma hweight_cont (β : ℝ) : Continuous (hweight (g := g) (l := l) β) :=
  Real.continuous_exp.comp (continuous_const.mul horiz_cont)

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

lemma wintegrable {μ : Measure g.image} [IsProbabilityMeasure μ]
    {F : Configuration g l → ℝ} (h : Continuous F) :
    Integrable F (prior l μ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Z_pos (l : ℕ+) (β : ℝ) : 0 < Z μ l β :=
  integral_exp_pos (wintegrable (weight_cont β))

lemma bulk_product (l : ℕ+) (β : ℝ) :
    bulk μ l β = ∏ e : Edge l, if e.2 = 0 then 1 else z μ β := by
  let f (e : Edge l) (u : g.image) := if e.2 = 0 then (1:ℝ) else temp β u
  have hh (U : Configuration g l) : hweight β U = ∏ e, f e (U e) := by
    unfold hweight horiz
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold part f temp
    by_cases h : e.2 = 0 <;> simp [h]
  unfold bulk
  simp_rw [hh]
  rw [integral_fintype_prod_eq_prod f (μ := fun _ => μ)]
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold f z
  by_cases h : e.2 = 0 <;> simp [h]

variable [μ.IsHaarMeasure]

lemma Z_upper (l : ℕ+) (β : ℝ) (hβ : 0 < β) :
    Z μ l β ≤ Real.exp (6*β*surface l) * bulk μ l β := by
  unfold Z bulk
  rw [← curl_integral μ _ (hweight_cont β), ← integral_const_mul]
  have hc : Continuous (fun U : Configuration g l => hweight β (curls U)) := by
    refine (hweight_cont β).comp ?_
    have hl : Continuous (leftP (g := g) (l := l)) := by
      refine continuous_pi fun e => ?_
      unfold leftP; by_cases h : marked e <;> simp only [h, if_true, if_false] <;> fun_prop
    have hr : Continuous (rightP (g := g) (l := l)) := by
      refine continuous_pi fun e => ?_
      unfold rightP; by_cases h : marked e <;> simp only [h, if_true, if_false] <;> fun_prop
    exact (hl.mul continuous_id).mul hr
  refine integral_mono (wintegrable (weight_cont β))
    (wintegrable (continuous_const.mul hc)) fun U => ?_
  simp only [weight,hweight, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (curl_energy U) hβ.le]

lemma Z_lower (l : ℕ+) (β : ℝ) (hβ : 0 < β) :
    bulk μ l (96*β) ≤ Real.exp (192*β*surface l) * Z μ l β := by
  unfold Z bulk
  rw [← flat_integral μ _ (hweight_cont (96*β)), ← integral_const_mul]
  have hc : Continuous (fun U : Configuration g l => hweight (96*β) (flat U)) := by
    refine (hweight_cont _).comp ?_
    have hl : Continuous (leftG (g := g) (l := l)) := by
      refine continuous_pi fun e => ?_
      unfold leftG
      by_cases h : e.2 = 0
      · simp only [if_pos h]; exact continuous_const
      · simp only [if_neg h]; exact axial_cont _
    have hr : Continuous (rightG (g := g) (l := l)) := by
      refine continuous_pi fun e => ?_
      unfold rightG
      by_cases h : e.2 = 0
      · simp only [if_pos h]; exact continuous_const
      · simp only [if_neg h]; exact (axial_cont _).inv
    exact (hl.mul continuous_id).mul hr
  refine integral_mono (wintegrable hc)
    (wintegrable (continuous_const.mul (weight_cont β))) fun U => ?_
  simp only [weight,hweight, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (flat_energy U) hβ.le]
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

lemma bulk_compare (μ : Measure g.image) [IsProbabilityMeasure μ] (l : ℕ+)
    {K β : ℝ} (hK : 1 ≤ K) (hz : z μ (β / 2) ≤ K * z μ (96 * β)) :
    bulk μ l (β / 2) ≤ Real.exp (4 * Real.log K * sites l) * bulk μ l (96 * β) := by
  have he : Real.exp (4 * Real.log K * sites l) = ∏ _e : Edge l, K := by
    have hc : (Fintype.card (Edge l) : ℝ) = sites l * 4 := by
      simp only [Edge, Fintype.card_prod, sites, Axis, Fintype.card_fin, Nat.cast_mul]
      norm_num
    rw [Finset.prod_const, Finset.card_univ,
      show 4 * Real.log K * sites l = Fintype.card (Edge l) * Real.log K by rw [hc];ring,
      Real.exp_nat_mul, Real.exp_log (by linarith : 0 < K)]
  rw [he, bulk_product, bulk_product, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod ?_ ?_
  · intro e _
    split
    · norm_num
    · exact (z_pos _ _).le
  · intro e _
    by_cases h : e.2 = 0
    · simpa only [if_pos h, mul_one] using hK
    · simpa only [if_neg h] using hz

/-- Finite-volume bound for the ratio of Wilson partition functions,
with a surface term for the single cut in the periodic axial direction. -/
theorem partition_ratio (g : GaugeGroup) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
      (l : ℕ+) (β : ℝ), 0 < β →
      Z μ l (β / 2) ≤ Real.exp (A * sites l + 195 * β * surface l) * Z μ l β := by
  obtain ⟨K,hK,hz⟩ := z_compare g
  refine ⟨4 * Real.log K, mul_nonneg (by norm_num) (Real.log_nonneg hK), ?_⟩
  intro μ _ _ l β hβ
  calc
    _ ≤ _ := Z_upper μ l (β/2) (by positivity)
    _ ≤ Real.exp (6*(β/2)*surface l) *
        (Real.exp (4 * Real.log K * sites l) * bulk μ l (96*β)) :=
      mul_le_mul_of_nonneg_left (bulk_compare μ l hK (hz μ β hβ)) (Real.exp_nonneg _)
    _ ≤ Real.exp (6*(β/2)*surface l) *
        (Real.exp (4 * Real.log K * sites l) * (Real.exp (192*β*surface l) * Z μ l β)) := by
      gcongr; exact Z_lower μ l β hβ
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

lemma law_int (l : ℕ+) (β : ℝ) (F : Configuration g l → ℝ) :
    ∫ U, F U ∂wilsonLaw g l β μ =
      (∫ U, weight β U * F U ∂prior l μ) / Z μ l β := by
  change ∫ U, F U ∂(prior l μ).withDensity
    (fun U => ENNReal.ofReal (weight β U / Z μ l β)) = _
  have hm := ((weight_cont (g := g) (l := l) β).div_const (Z μ l β)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ weight β U from Real.exp_nonneg _) (Z_pos μ l β).le),
    smul_eq_mul, div_mul_eq_mul_div]

lemma tilt (l : ℕ+) (β : ℝ) :
    ∫ U, Real.exp (β / 2 * wilsonEnergy U) ∂wilsonLaw g l β μ =
      Z μ l (β / 2) / Z μ l β := by
  rw [law_int]
  have he (U : Configuration g l) :
      weight β U * Real.exp (β / 2 * wilsonEnergy U) = weight (β/2) U := by
    unfold weight
    rw [← Real.exp_add]
    congr 1;ring
  simp only [he, Z]

lemma law_prob (l : ℕ+) (β : ℝ) : IsProbabilityMeasure (wilsonLaw g l β μ) :=
  ⟨YMUnit.wilsonLaw_univ _ _ _ _⟩

lemma exp_mean_le (l : ℕ+) (β : ℝ) :
    Real.exp (β / 2 * ∫ U, wilsonEnergy U ∂wilsonLaw g l β μ)
      ≤ Z μ l (β / 2) / Z μ l β := by
  have := law_prob μ l β
  have hc : Continuous (fun U : Configuration g l => β / 2 * wilsonEnergy U) :=
    continuous_const.mul (YMUnit.energy_continuous g l)
  rw [← tilt, ← integral_const_mul]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem mean_bound (g : GaugeGroup) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
      (l : ℕ+) (β : ℝ), 0 < β →
      ∫ U, wilsonEnergy U ∂wilsonLaw g l β μ ≤ K / β * sites l + 390 * surface l := by
  obtain ⟨A,hA,h⟩ := partition_ratio g
  refine ⟨2*A,by positivity,?_⟩
  intro ν _ _ l β hβ
  have ht := Real.exp_le_exp.mp ((exp_mean_le ν l β).trans
    ((div_le_iff₀ (Z_pos ν l β)).mpr (h ν l β hβ)))
  apply le_of_mul_le_mul_left _ hβ
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hβ.ne']
  linarith
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

def translate (a : Site l) (U : Configuration g l) : Configuration g l := fun e => U (a+e.1,e.2)
lemma translate_leaf (U : Configuration g l) (a x : Site l) (d : Directions) :
    leaf (translate a U) x d = leaf U (a+x) d := by
  simp only [leaf, plaquette, translate, add_assoc]

lemma translate_energy (U : Configuration g l) (a : Site l) :
    wilsonEnergy (translate a U) = wilsonEnergy U := by
  simp only [face_sum, translate_leaf]
  exact Equiv.sum_comp (Equiv.addLeft a) (fun x => ∑ d, leaf U x d)

lemma leaf_cont (x : Site l) (d : Directions) :
    Continuous (fun U : Configuration g l => leaf U x d) :=
  cost_cont.comp (YMUnit.plaquette_continuous g l x d.1.1 d.1.2)

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

lemma translation_prior (a : Site l) (F : Configuration g l → ℝ) :
    ∫ U, F (translate a U) ∂prior l μ = ∫ U, F U ∂prior l μ := by
  let e : Edge l ≃ Edge l := (Equiv.addLeft a).prodCongr (Equiv.refl _)
  let m := MeasurableEquiv.piCongrLeft (fun _ : Edge l => g.image) e.symm
  have he (U : Configuration g l) : translate a U = m U := by
    funext j
    have hh := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ => g.image) U (e j)
    rw [e.symm_apply_apply] at hh
    exact hh.symm
  simp_rw [he]
  exact (measurePreserving_piCongrLeft (fun _ : Edge l => μ) e.symm).integral_comp' F

lemma translation_law (a : Site l) (β : ℝ) (F : Configuration g l → ℝ) :
    ∫ U, F (translate a U) ∂wilsonLaw g l β μ = ∫ U, F U ∂wilsonLaw g l β μ := by
  rw [law_int, law_int, ← translation_prior μ a (fun U => weight β U * F U)]
  simp only [weight, translate_energy]

lemma law_integrable {β : ℝ} {μ : Measure g.image} [IsProbabilityMeasure μ]
    {F : Configuration g l → ℝ} (h : Continuous F) :
    Integrable F (wilsonLaw g l β μ) := by
  have := law_prob μ l β
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma local_mean (β : ℝ) (x : Site l) (d : Directions) :
    sites l * (∫ U, leaf U x d ∂wilsonLaw g l β μ) ≤
      ∫ U, wilsonEnergy U ∂wilsonLaw g l β μ := by
  let ν := wilsonLaw g l β μ
  have he (y : Site l) :
      ∫ U, leaf U y d ∂ν = ∫ U, leaf U x d ∂ν := by
    simpa only [translate_leaf, sub_add_cancel] using
      translation_law μ (y-x) β (fun U => leaf U x d)
  have he' : sites l * (∫ U, leaf U x d ∂ν) = ∫ U, ∑ y, leaf U y d ∂ν := by
    rw [integral_finsetSum _ (fun y _ => law_integrable (leaf_cont y d))]
    dsimp only [ν] at he ⊢
    simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, sites]
  rw [he']
  refine integral_mono (law_integrable (continuous_finsetSum _ (fun y _ => leaf_cont y d)))
    (law_integrable (YMUnit.energy_continuous g l)) fun U => ?_
  rw [face_sum]
  exact Finset.sum_le_sum fun y _ =>
    Finset.single_le_sum (f := leaf U y) (fun i _ => leaf_nn U y i) (Finset.mem_univ d)

/-- Local mean action, uniform in the period and in the position and
orientation of the plaquette. -/
theorem plaquette_bound (g : GaugeGroup) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
      (l : ℕ+) (β : ℝ), 0 < β → ∀ (x : Site l) (d : Directions),
      ∫ U, leaf U x d ∂wilsonLaw g l β ν ≤ K / β + 390 / (l.val : ℝ) := by
  obtain ⟨K,hK,h⟩ := mean_bound g
  refine ⟨K,hK,?_⟩
  intro ν _ _ l β hβ x d
  apply le_of_mul_le_mul_left _ (sites_pos l)
  refine (local_mean ν β x d).trans ((h ν l β hβ).trans ?_)
  rw [mul_add, mul_comm (K/β), ← surface_id l]
  have hl : (l.val : ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)
end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson
variable {g : GaugeGroup} {l : ℕ+}

variable {C : WilsonFamily g}
abbrev side (C : WilsonFamily g) (N p : ℕ) := C.period p * C.denominator N
def mu (C : WilsonFamily g) (N p : ℕ) :=
  wilsonLaw g (side C N p) (C.beta N p) C.haar
def plaquetteMean (C : WilsonFamily g) (N p : ℕ) (x : Site (side C N p)) (d : Directions) :=
  ∫ U, leaf U x d ∂mu C N p

lemma side_ge (C : WilsonFamily g) (N p : ℕ) : (C.denominator N).val ≤ (side C N p).val :=
  Nat.le_mul_of_pos_left _ (C.period p).pos

lemma running_estimate (hC : WilsonRegularity C) : ∃ D : ℝ, 0 < D ∧
    ∀ B : ℝ, ∀ᶠ N in atTop, ∀ p : ℕ, 1 < (side C N p).val ∧
      B < C.beta N p ∧ C.beta N p ≤ D * ((side C N p).val : ℝ) := by
  obtain ⟨s,hs,h⟩ := hC.running
  refine ⟨s+s,by positivity,?_⟩
  intro B
  have hd : Tendsto (fun n => ((C.denominator n).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hl := Real.tendsto_log_atTop.comp hd
  filter_upwards [h (s/2) (by positivity), C.denominatorStrict.tendsto_atTop.eventually
    (eventually_gt_atTop 1), hl.eventually (eventually_gt_atTop (B/(s/2)))] with N hN hn hk
  intro p
  have hh := hN p
  rw [WilsonFamily.mesh,inv_inv,abs_lt] at hh
  have hpos : 0 < Real.log ((C.denominator N).val : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlo : B < s/2 * Real.log ((C.denominator N).val : ℝ) :=
    (div_lt_iff₀' (by positivity : 0 < s/2)).mp hk
  refine ⟨hn.trans_le (side_ge C N p),?_,?_⟩
  · have := (lt_div_iff₀ hpos).mp (show s/2 < C.beta N p / Real.log ((C.denominator N).val : ℝ)
      by linarith [hh.1])
    exact hlo.trans this
  · calc
      _ ≤ (s+s) * Real.log ((C.denominator N).val : ℝ) :=
        (div_le_iff₀ hpos).mp (by linarith [hh.2])
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.log_le_self (by positivity)).trans (by exact_mod_cast side_ge C N p)) (by positivity)

end YMWilson
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

abbrev Node := Axis → ℕ
abbrev Lattice (g : GaugeGroup) := (Node × Axis) → g.image
abbrev step (i : Axis) : Node := Pi.single i 1

def Flat (U : Lattice g) : Prop :=
  ∀ x i j, U (x,i) * U (x + step i,j) = U (x,j) * U (x + step j,i)

def changeGauge (t : Node → g.image) (U : Lattice g) : Lattice g :=
  fun e => t e.1 * U e * (t (e.1 + step e.2))⁻¹

def walk (U : Lattice g) : Node → List Axis → g.image
  | _, [] => 1
  | x, i::w => U (x,i) * walk U (x+step i) w

lemma path_independent {U : Lattice g} (h : Flat U) (x : Node)
    {v w : List Axis} (he : v.Perm w) : walk U x v = walk U x w := by
  induction he generalizing x with
  | nil => rfl
  | cons i _ ih => rw [walk,walk,ih]
  | swap i j w => simp only [walk,← mul_assoc,h x j i,add_right_comm x (step j) (step i)]
  | trans _ _ hv hw => exact (hv x).trans (hw x)

def counts (w : List Axis) : Node := fun i => w.count i

lemma counts_cons (i : Axis) (w : List Axis) : counts (i::w) = counts w + step i := by
  funext j
  simp only [counts,step,List.count_cons,Pi.single_apply,Pi.add_apply,beq_iff_eq]
  simp only [eq_comm (a := j) (b := i)]

def route (x : Node) := (Finset.univ : Finset Axis).toList.flatMap fun i => List.replicate (x i) i

lemma counts_route (x : Node) : counts (route x) = x := by
  funext j
  simp [counts,route,List.count_flatMap,Finset.sum_map_toList,comp_def,List.count_replicate]

lemma walk_snoc (U : Lattice g) (x : Node) (w : List Axis) (i : Axis) :
    walk U x (w ++ [i]) = walk U x w * U (x + counts w,i) := by
  induction w generalizing x with
  | nil => simp [walk,show counts [] = 0 by funext j;simp [counts]]
  | cons j w ih =>
    rw [List.cons_append,walk,walk,ih,counts_cons,← mul_assoc,
      add_right_comm x (step j) (counts w),add_assoc]

theorem flat_gauge (U : Lattice g) (h : Flat U) : ∃ t, changeGauge t U = 1 := by
  let t (x : Node) := walk U 0 (route x)
  have he (x : Node) (i : Axis) : t (x+step i) = t x * U (x,i) := by
    have hc : counts (route (x+step i)) = counts (route x ++ [i]) := by
      rw [counts_route]
      funext j
      change _ = (route x ++ [i]).count j
      rw [List.count_append]
      have hh : (route x).count j = x j := congrFun (counts_route x) j
      simp only [hh,step,Pi.single_apply,Pi.add_apply,List.count_cons,List.count_nil,
        zero_add,beq_iff_eq]
      simp only [eq_comm (a := j) (b := i)]
    have hp : (route (x+step i)).Perm (route x ++ [i]) :=
      List.perm_iff_count.mpr fun j => congrFun hc j
    unfold t
    rw [path_independent h _ hp,walk_snoc,counts_route,zero_add]
  refine ⟨t,?_⟩
  funext e
  simp only [changeGauge,he,mul_inv_cancel,Pi.one_apply]

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

def curve (U : Lattice g) (x : Node) (d : Directions) : ℝ :=
  let i := d.val.1
  let j := d.val.2
  cost (U (x,i) * U (x+step i,j) * (U (x,j) * U (x+step j,i))⁻¹)

lemma curve_nn (U : Lattice g) (x : Node) (d : Directions) : 0 ≤ curve U x d :=
  cost_nonneg _

lemma curve_cont (x : Node) (d : Directions) : Continuous (fun U : Lattice g => curve U x d) := by
  have hc (i j : Axis) : Continuous (fun U : Lattice g => U (x,i) * U (x+step i,j)) :=
    (continuous_apply (x,i)).mul (continuous_apply (x+step i,j))
  exact cost_cont.comp ((hc d.1.1 d.1.2).mul (hc d.1.2 d.1.1).inv)

lemma flat_of_small {U : Lattice g} (h : ∀ x d, curve U x d ≤ 0) : Flat U := by
  have he (x : Node) (i j : Axis) (hi : i < j) :
      U (x,i) * U (x+step i,j) = U (x,j) * U (x+step j,i) :=
    by
      let d : Directions := ⟨(i,j),hi⟩
      have hh := le_antisymm (h x d) (curve_nn U x d)
      unfold curve at hh
      rw [cost_zero,mul_inv_eq_one] at hh
      exact hh
  intro x i j
  rcases lt_trichotomy i j with hij|hij|hij
  · exact he x i j hij
  · rw [hij]
  exact (he x j i hij).symm

def placeAt (x : Site l) (y : Node) : Site l := fun i => x i + y i

lemma place_step (x : Site l) (y : Node) (i : Axis) :
    placeAt x (y + step i) = placeAt x y + δ i := by
  funext j
  by_cases h : j = i <;> simp [h,placeAt,step,δ,add_assoc]

def unfoldAt (x : Site l) (U : Configuration g l) : Lattice g :=
  fun e => U (placeAt x e.1,e.2)

lemma unfolded_curve (x : Site l) (U : Configuration g l) (y : Node) (d : Directions) :
    curve (unfoldAt x U) y d = leaf U (placeAt x y) d := by
  simp only [curve,unfoldAt,place_step,leaf,plaquette,mul_inv_rev,δ,mul_assoc]

lemma unfolded_cont (x : Site l) :
    Continuous (unfoldAt x : Configuration g l → Lattice g) :=
  continuous_pi fun _ => continuous_apply _

lemma unfolded_gauge (x : Site l) (U : Configuration g l) (s : Site l → g.image) :
    unfoldAt x (gauge s U) = changeGauge (s ∘ placeAt x) (unfoldAt x U) := by
  funext e
  simp only [unfoldAt,gauge,changeGauge,comp_apply,place_step]

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

abbrev Probe (n : ℕ) := Fin n × Node × Directions × ℕ

def test (e : Probe n) (A : Fin n → Lattice g) : ℝ :=
  (e.2.2.2:ℝ) * curve (A e.1) e.2.1 e.2.2.1

lemma test_nn (e : Probe n) (A : Fin n → Lattice g) : 0 ≤ test e A :=
  mul_nonneg (Nat.cast_nonneg _) (curve_nn _ _ _)

lemma test_cont (e : Probe n) : Continuous (test (g := g) e) :=
  continuous_const.mul ((curve_cont (g := g) e.2.1 e.2.2.1).comp (continuous_apply e.1))

/-- The compactness argument has no independence assumption. It controls arbitrary
joint observables that are constant on the flat locus by finitely many faces. -/
theorem finite_majorant {F : (Fin n → Lattice g) → ℂ} (hc : Continuous F)
    (hf : ∀ A, (∀ i, Flat (A i)) → F A = F 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (Probe n), ∀ A, ‖F A - F 1‖ ≤ ε + ∑ e ∈ s, test e A := by
  let d (A : Fin n → Lattice g) := ‖F A - F 1‖
  have hd : Continuous d := (hc.sub continuous_const).norm
  let bad := {A | ε ≤ d A}
  have hb : IsCompact bad := (isClosed_le continuous_const hd).isCompact
  let V (e : Probe n) := {A : Fin n → Lattice g | d A < test e A}
  have ho (e : Probe n) : IsOpen (V e) := isOpen_lt hd (test_cont e)
  have he : bad ⊆ ⋃ e, V e := by
    intro A hA
    have hh : ∃ i x j, 0 < curve (A i) x j := by
      by_contra! h
      have hh := hf A (fun i => flat_of_small (h i))
      exact hε.not_ge ((show ε ≤ d A from hA).trans (by simp [d,hh]))
    obtain ⟨i,x,j,hp⟩ := hh
    obtain ⟨k,hk⟩ := exists_nat_gt (d A / curve (A i) x j)
    exact mem_iUnion.mpr ⟨(i,x,j,k),(div_lt_iff₀ hp).mp hk⟩
  obtain ⟨s,hs⟩ := hb.elim_finite_subcover V ho he
  refine ⟨s,fun A => ?_⟩
  by_cases hh : A ∈ bad
  · obtain ⟨e,he,hv⟩ := mem_iUnion₂.mp (hs hh)
    exact le_add_of_nonneg_of_le hε.le ((show d A < test e A from hv).le.trans
      (Finset.single_le_sum (f := fun b => test b A) (fun _ _ => test_nn _ _) he))
  exact le_add_of_le_of_nonneg (le_of_not_ge hh) (Finset.sum_nonneg fun _ _ => test_nn _ _)

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

variable {C : WilsonFamily g}

lemma small_faces (hC : WilsonRegularity C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p : ℕ, ∀ (x : Site (side C N p)) (d : Directions),
      plaquetteMean C N p x d < ε := by
  have := C.probability
  have := C.invariantHaar
  obtain ⟨K,hK,hu⟩ := plaquette_bound g
  obtain ⟨D,hD,hr⟩ := running_estimate hC
  filter_upwards [hr ((K+390*D)/ε)] with N hN
  intro p x d
  obtain ⟨_,hb,hh⟩ := hN p
  have hβ : 0 < C.beta N p := lt_trans (by positivity) hb
  apply lt_of_mul_lt_mul_left _ hβ.le
  refine (mul_le_mul_of_nonneg_left (hu C.haar _ _ hβ x d) hβ.le).trans_lt ?_
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hε).mp hb)
  rw [mul_add,mul_div_cancel₀ _ hβ.ne', ← mul_div_assoc]
  exact add_le_add (le_refl K) ((div_le_iff₀
    (show 0 < ((side C N p).val : ℝ) by positivity)).mpr (by linarith))

def views (x : Fin n → Site l) (U : Configuration g l) (i : Fin n) : Lattice g :=
  unfoldAt (x i) U

lemma views_cont (x : Fin n → Site l) : Continuous (views (g := g) x) :=
  continuous_pi fun i => unfolded_cont (x i)

lemma mean_test (C : WilsonFamily g) {N p : ℕ} (x : Fin n → Site (side C N p)) (e : Probe n) :
    ∫ U, test e (views x U) ∂mu C N p =
      (e.2.2.2:ℝ) * plaquetteMean C N p (placeAt (x e.1) e.2.1) e.2.2.1 := by
  simp only [test,views,unfolded_curve,integral_const_mul,plaquetteMean]

def weightSum (s : Finset (Probe n)) := ∑ e ∈ s, (e.2.2.2:ℝ)

lemma average_bound (C : WilsonFamily g) {N p : ℕ} (x : Fin n → Site (side C N p))
    {F : (Fin n → Lattice g) → ℂ} (hc : Continuous F)
    {ε δ : ℝ} (s : Finset (Probe n))
    (hf : ∀ A, ‖F A - F 1‖ ≤ ε + ∑ e ∈ s, test e A)
    (hu : ∀ y d, plaquetteMean C N p y d < δ) :
    dist (∫ U, F (views x U) ∂mu C N p) (F 1) ≤ ε + weightSum s * δ := by
  have := C.probability
  have hprob : IsProbabilityMeasure (mu C N p) := law_prob C.haar _ _
  have hi : Integrable (fun U : Configuration g (side C N p) => F (views x U)) (mu C N p) :=
    (hc.comp (views_cont x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (e : Probe n) : Integrable (fun U => test e (views x U)) (mu C N p) :=
    law_integrable (μ := C.haar) ((test_cont e).comp (views_cont x))
  have hs := integrable_finsetSum s (fun e _ => he e)
  rw [dist_eq_norm]
  have hid : (∫ _U, F 1 ∂mu C N p) = F 1 := by simp
  rw [← hid,← integral_sub hi (integrable_const _)]
  refine (norm_integral_le_of_norm_le ((integrable_const ε).add hs)
    (Eventually.of_forall fun U => hf (views x U))).trans ?_
  simp only [Pi.add_apply]
  have hε : (∫ _U, ε ∂mu C N p) = ε := by simp
  rw [integral_add (integrable_const ε) hs,hε,integral_finsetSum s (fun e _ => he e)]
  unfold weightSum
  rw [Finset.sum_mul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun e _ => by
    rw [mean_test]; exact mul_le_mul_of_nonneg_left (hu _ _).le (Nat.cast_nonneg _))

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

variable {C : WilsonFamily g}

/-- Convergence of joint lattice readings, uniformly over positions and physical
periods. The input need only be continuous and constant on all flat arrays. -/
theorem flat_limit (hC : WilsonRegularity C) {F : (Fin n → Lattice g) → ℂ}
    (hc : Continuous F) (hf : ∀ A, (∀ i, Flat (A i)) → F A = F 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p : ℕ, ∀ x : Fin n → Site (side C N p),
      dist (∫ U, F (views x U) ∂mu C N p) (F 1) < ε := by
  obtain ⟨s,hs⟩ := finite_majorant hc hf (half_pos hε)
  have hk : 0 ≤ weightSum s := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let b := ε/2 / (weightSum s + 1)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [small_faces hC hb] with N hN
  intro p x
  refine (average_bound C x hc s hs (hN p)).trans_lt ?_
  have h : (weightSum s + 1) * b = ε/2 := mul_div_cancel₀ _ (by positivity)
  linarith

/-- A fixed continuous gauge-invariant observable on finitely many lattice
edges. The degree is part of the insertion label, independent of the mesh. -/
structure LocalRule (g : GaugeGroup) where
  degree : ℕ
  value : Lattice g → ℂ
  continuous : Continuous value
  invariant : ∀ (t : Node → g.image) (U : Lattice g), value (changeGauge t U) = value U
  finite : ∃ s : Finset Node, ∀ U V : Lattice g,
    (∀ e : Node × Axis, e.1 ∈ s → e.1 + step e.2 ∈ s → U e = V e) → value U = value V

def constRule (g : GaugeGroup) (d : ℕ) (z : ℂ) : LocalRule g :=
  ⟨d,fun _ => z,continuous_const,fun _ _ => rfl,∅,fun _ _ _ => rfl⟩

lemma flat_value (v : LocalRule g) {U : Lattice g} (h : Flat U) : v.value U = v.value 1 := by
  obtain ⟨t,ht⟩ := flat_gauge U h
  exact (v.invariant t U).symm.trans (congrArg v.value ht)

def family (C : WilsonFamily g) : WilsonFamily g :=
  { C with Token := LocalRule g, insertion := fun _ _ v x U => v.value (unfoldAt x U) }

theorem moments (hC : WilsonRegularity C) (v : Fin n → LocalRule g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p : ℕ, ∀ x : Fin n → Site (side C N p),
      dist ((family C).finiteMoment N p v x) (∏ i, (v i).value 1) < ε := by
  let F (A : Fin n → Lattice g) := ∏ i, (v i).value (A i)
  have hc : Continuous F :=
    continuous_finsetProd _ fun i _ => (v i).continuous.comp (continuous_apply i)
  have hf (A : Fin n → Lattice g) (ha : ∀ i, Flat (A i)) : F A = F 1 :=
    Finset.prod_congr rfl fun i _ => flat_value _ (ha i)
  exact flat_limit hC hc hf hε

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

def stencil (s : Finset Node) : Finset (Axis → ℤ) := s.image fun y i => (y i : ℤ)

lemma mem_stencil {s : Finset Node} {y : Node} (h : y ∈ s) (x : Site l) :
    placeAt x y ∈ (stencil s).image (fun z => (fun i => (z i : ZMod l.val)) + x) := by
  refine Finset.mem_image.mpr ⟨fun i => (y i:ℤ),Finset.mem_image.mpr ⟨y,h,rfl⟩,?_⟩
  funext i
  simp [placeAt,add_comm]

theorem regular (C : WilsonFamily g) (hC : WilsonRegularity C) : WilsonRegularity (family C) := by
  refine ⟨hC.running,?_,?_,?_⟩
  · intro N p v x
    exact (LocalRule.continuous v).comp (unfolded_cont x)
  · intro N p v x t U
    change LocalRule.value v (unfoldAt x (gauge t U)) = LocalRule.value v (unfoldAt x U)
    rw [unfolded_gauge]
    exact LocalRule.invariant v _ _
  intro v
  obtain ⟨s,hs⟩ := LocalRule.finite v
  refine ⟨stencil s,?_⟩
  intro N p x _sites U V h
  apply hs (unfoldAt x U) (unfoldAt x V)
  intro e he he'
  have hm := mem_stencil he' x
  rw [place_step] at hm
  exact h (placeAt x e.1,e.2) (mem_stencil he x) hm

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

open YMUnit YMScaling
abbrev Mark := Σ _ : ℕ, ℂ
def scalar (z : Mark) : ℂ := z.2
variable (C : WilsonFamily g)
def stack : Hierarchy (family C) where
  H := Hone
  labels := Lone
  theory := theoryOne
  Field _ := ℂ
  fieldAdd _ := inferInstance
  fieldSpace _ := inferInstance
  fieldFinite _ := inferInstance
  toLabel _ := LinearMap.id
  project z := (⟨LocalRule.degree z,LocalRule.value z 1⟩ : Mark)
  Character := PUnit
  characterMetric := inferInstance
  characterSets := inferInstance
  characterBorel := inferInstance
  characterCompact := inferInstance
  phaseMeasure := Measure.dirac PUnit.unit
  selected := PUnit.unit
  correlation {_} _ a _ := ∏ i, (a i).2
  continuation {_} a _ _ := ∏ i, (a i).2
  Channel _ := PUnit
  finiteChannels _ := inferInstance
  actor j _ := if j = 0 then 1 else 0
  coefficient {_} {_} a j _ _ _ := if j = 0 then ∏ i, (a i).2 else 0
  centeredTrace := 0

theorem converges (hC : WilsonRegularity C) : (family C).Converges id
    (fun v => (stack C).correlation none ((stack C).project ∘ v)) := by
  intro m v t
  let K := fun _ : Points m => ∏ i, LocalRule.value (v i) 1
  refine ⟨suitable_eventually (family C) t, fun _ => ∫ y, t y * K y, ?_, tendsto_const_nhds⟩
  intro p hp
  apply wilson_limit (family C) p v t hp K (t.continuous.mul continuous_const)
  intro ε hε
  obtain ⟨B,hB⟩ := t.continuous.bounded_above_of_compact_support t.hasCompactSupport
  let L := |B| + 1
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [moments hC v (div_pos hε hL)] with N hN
  intro x
  let y := placed (family C) N p x
  have hv : ‖t y‖ ≤ L := (hB y).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  rw [dist_eq_norm,← mul_sub,norm_mul]
  have he := (lt_div_iff₀' hL).mp (hN p x)
  rw [dist_eq_norm] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) he

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

open YMUnit YMScaling
variable (C : WilsonFamily g)
lemma vector_product (w : List (ℂ × YangMills.TestFunction)) :
    (fieldsOne.vector w).1 = (w.map (fun p => p.1 * Iₗ p.2)).prod := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change p.1 * Iₗ p.2 * (fieldsOne.vector w).1 = _
    rw [ih, List.map_cons, List.prod_cons]

lemma vacuum_product {n : ℕ} (a : Fin n → ℂ) (f : Fin n → YangMills.TestFunction) :
    fieldsOne.vacuumExpectation a f = (∏ i, a i) * ∏ i, ∫ z : Spacetime, f i z := by
  unfold FieldSystem.vacuumExpectation
  rw [vector_product]
  change inner ℂ (1:ℂ) _ = _
  rw [RCLike.inner_apply, map_one, mul_one, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, Finset.prod_mul_distrib]
  rfl

theorem reconstructed : (stack C).Reconstructed where
  wightman := theoryOne_Axioms
  faithful := fieldsOne_faithful
  injective _ := fun _ _ h => h
  acts := ⟨⟨0,(1:ℂ)⟩, bumpTest, fieldsOne_acts⟩
  covers := fun z => ⟨⟨0,z⟩,rfl⟩
  represents := fun z => ⟨constRule g z.1 z.2,rfl⟩
  normalized := by change IsProbabilityMeasure (Measure.dirac PUnit.unit); infer_instance
  fullSupport := pUnitDiracOpenPos'
  permutation _ {_} a _ _ π := Equiv.prod_comp π (fun i => scalar (a i))
  smooth _ {_} _ := contDiffOn_const
  characterContinuity {_} _ _ _ := continuous_const
  mixture {_} a _ _ := by
    change (∫ _ : PUnit, ∏ i, scalar (a i) ∂Measure.dirac PUnit.unit) = _
    rw [integral_dirac]
    rfl
  analytic {_} _ _ := differentiableOn_const _
  root {_} _ _ _ := rfl
  boundary {n} a height _ f := by
    change Tendsto (fun _ : ℝ => ∫ x, (∏ i, scalar (a i)) * Hierarchy.tensorTest f x)
      (𝓝[>] 0) (𝓝 (fieldsOne.vacuumExpectation (fun i => scalar (a i)) f))
    rw [vacuum_product (fun i => scalar (a i)) f]
    simp only [integral_const_mul, tensor_integral]
    exact tendsto_const_nhds

variable {I J : Type} [Fintype I] [Fintype J]

lemma bare_grouped (s : Option (stack C).Character) (a : I → (stack C).Tag)
    (x : I → Spacetime) (b : J → (stack C).Tag) (y : J → Spacetime) :
    (stack C).grouped s a x b y = (∏ i, scalar (a i)) * ∏ j, scalar (b j) := by
  let f : I ⊕ J → ℂ := fun z => scalar (Sum.elim a b z)
  exact ((Fintype.equivFin (I ⊕ J)).symm.prod_comp f).trans (Fintype.prod_sum_type f)

/-- All orders of the expansion are exact, even before taking the collision limit. -/
lemma grouped_exact (s : Option (stack C).Character) (a : I → (stack C).Tag)
    (x : I → Spacetime) (b : J → (stack C).Tag) (y : J → Spacetime) (o : Spacetime) (D : ℕ) :
    (stack C).grouped s a x b y =
      ∑ j : Fin (D+1), ∑ i : (stack C).Channel j.val, (stack C).coefficient a j.val i x o *
        (stack C).grouped s (fun _ : Unit => ⟨j.val,(stack C).actor j.val i⟩) (fun _ => o) b y := by
  rw [bare_grouped, Finset.sum_eq_single (0 : Fin (D+1))]
  · change _ = ∑ i : PUnit, (∏ i, scalar (a i)) *
        (stack C).grouped s (fun _ : Unit => ⟨0,(1:ℂ)⟩) (fun _ => o) b y
    rw [Fintype.sum_unique, bare_grouped]
    have hunit : (∏ _ : Unit, scalar ⟨0, 1⟩) = 1 := by simp [scalar]
    erw [hunit, one_mul]
  · intro j _ hj
    have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
    apply Finset.sum_eq_zero
    intro i _
    have hz : (stack C).coefficient a j.val i x o = 0 := if_neg hj'
    rw [hz, zero_mul]
  · simp

theorem bare_ope : (stack C).OperatorProductExpansion where
  coefficients {_} _ a _ _ ε _ _ he j i := by
    by_cases hj : j = 0
    · subst j
      have hw : 0 ≤ (stack C).weight a := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have ht := tendsto_rpow_neg_nhdsGT_zero
        (show ((0 : ℕ) : ℝ) - (stack C).weight a - ε < 0 by push_cast; linarith)
      filter_upwards [ht.eventually (eventually_ge_atTop ‖∏ i, scalar (a i)‖)] with r hr
      exact fun _ _ _ => hr
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro x o _
      have hz : (stack C).coefficient a j i x o = 0 := if_neg hj
      rw [hz,norm_zero]
      exact Real.rpow_nonneg (le_of_lt (show 0 < r from hr)) _
  remainder {_} {_} _ _ a b _ _ _ _ _ _ _ _ D := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    intro x o y _ _ s
    rw [← grouped_exact C s a x b y o D, sub_self, norm_zero]
    exact Real.rpow_nonneg (le_of_lt (show 0 < r from hr)) _

theorem calibration (hC : WilsonRegularity C) :
    WilsonRegularity (family C) ∧ (family C).Converges id
      (fun v => (stack C).correlation none ((stack C).project ∘ v)) ∧
    (stack C).Reconstructed ∧ (stack C).OperatorProductExpansion :=
  ⟨regular C hC, converges C hC, reconstructed C, bare_ope C⟩

/-- This witness has no positive-energy excitation. The finite-cutoff clause
of the problem is essential even with reconstruction and the complete OPE. -/
theorem bare_not_massive : ¬ PositiveFiniteMassGap (stack C).theory := by
  rintro ⟨_,cutoff,_,_,_,hne⟩
  apply hne
  change projAt {p | 0 < time p ∧ time p < cutoff} = 0
  apply ContinuousLinearMap.ext
  intro s
  rw [projAt_apply, if_neg]
  · rfl
  · simp [time]

lemma bare_not_trace : ¬ (stack C).TraceTest := by
  intro ht
  apply ht.excludes []
  exact Eventually.of_forall fun r => by
    change (∏ _ : Fin 2, (0:ℂ)) = ([] : List ℂ).sum
    simp

end YMWilson.Bare
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal Matrix.Norms.Frobenius
namespace YMWilson.Bare
variable {g : GaugeGroup} {l : ℕ+} {n : ℕ}

open Hierarchy
open scoped Distributions
abbrev localSet (n : ℕ) : Set (Points n) := (WilsonFamily.separated n : Set (Points n))

lemma times_support {F : Points n → ℂ} (hF : ContinuousOn F (localSet n))
    {u : Points n → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ localSet n) : Integrable (fun x => u x • F x) := by
  have hh := (integrable_indicator_iff (μ := volume) (isClosed_tsupport u).measurableSet).mpr
    (ContinuousOn.integrableOn_compact (show IsCompact (tsupport u) from hc)
      (hu.continuousOn.smul (hF.mono hs)))
  rwa [indicator_eq_self.2 (fun x hx => subset_tsupport u
    (show x ∈ support u from fun he => hx (by simp [he])))] at hh

lemma separate_tests {F G : Points n → ℂ} (hF : ContinuousOn F (localSet n))
    (hG : ContinuousOn G (localSet n)) (h : ∀ t : WilsonFamily.SeparatedTest n,
      (∫ x, t x * F x) = ∫ x, t x * G x) :
    EqOn F G (localSet n) := by
  have ho : IsOpen (localSet n) := (WilsonFamily.separated n).isOpen
  have he : ∀ᵐ x ∂volume, x ∈ localSet n → (F-G) x = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hF.sub hG).locallyIntegrableOn ho.measurableSet) ?_
    intro u hu hc hs
    let t : WilsonFamily.SeparatedTest n := ⟨Complex.ofReal ∘ u,
      Complex.ofRealCLM.contDiff.comp hu,hc.comp_left Complex.ofReal_zero,
      (closure_mono (show support (Complex.ofReal ∘ u) ⊆ support u from
        fun x hx h => hx (by simp [h]))).trans hs⟩
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (times_support hF hu.continuous hc hs) (times_support hG hu.continuous hc hs),
      sub_eq_zero]
    simp only [Complex.real_smul]
    exact h t
  intro x hx
  by_contra hn
  let s := {y | y ∈ localSet n ∧ F y ≠ G y}
  have hs : s ∈ 𝓝 x :=
    inter_mem (ho.mem_nhds hx) (((hF.continuousAt (ho.mem_nhds hx)).prodMk_nhds
      (hG.continuousAt (ho.mem_nhds hx))).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hn))
  have hz : volume s = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine (measure_mono (t := {x | ¬ (x ∈ localSet n → (F-G) x = 0)}) ?_).trans
      (le_of_eq (ae_iff.mp he))
    exact fun y hy h => hy.2 (sub_eq_zero.mp (h hy.1))
  obtain ⟨O,hO,ho,hx⟩ := _root_.mem_nhds_iff.mp hs
  exact (ho.measure_pos volume ⟨x,hx⟩).ne' (measure_mono_null hO hz)

variable (C : WilsonFamily g) {o : ℕ → ℕ} (T : Hierarchy (family C))

/-- The selected phase is required only for the final trace obstruction.
Before selection the correlation is constant on separated configurations for
*every* convergent reconstruction and every strictly increasing volume order. -/
theorem flat_mixture (hC : WilsonRegularity C) (ho : StrictMono o) (hr : T.Reconstructed)
    (ht : (family C).Converges o (fun v => T.correlation none (T.project ∘ v)))
    (v : Fin n → LocalRule g) : EqOn (T.correlation none (T.project ∘ v))
      (fun _ => ∏ i, (v i).value 1) (localSet n) := by
  refine separate_tests (hr.smooth _ _).continuousOn continuousOn_const ?_
  intro f
  obtain ⟨ta,A,hA,hAT⟩ := ht n v f
  obtain ⟨_,B,hB,hBT⟩ := converges C hC n v f
  have he : ∀ p, (family C).suitable p f → A p = B p :=
    fun p hp => tendsto_nhds_unique (hA p hp) (hB p hp)
  -- Uniqueness at each volume uses arbitrary p. To compare the outer
  -- limits we use strict growth of the given volume order below.
  exact tendsto_nhds_unique (hAT.congr' (ta.mono (fun k hk => he _ hk)))
    (hBT.comp ho.tendsto_atTop)

def FollowsMixture :=
  ∀ n : ℕ, ∀ v : Fin n → (family C).Token,
    EqOn (T.correlation (some T.selected) (T.project ∘ v))
      (T.correlation none (T.project ∘ v)) (localSet n)

lemma single_phase [Subsingleton T.Character] (hr : T.Reconstructed) : FollowsMixture C T := by
  intro n v x hx
  have : IsProbabilityMeasure T.phaseMeasure := hr.normalized
  rw [← hr.mixture (T.project ∘ v) _ hx]
  have he : (fun i => T.correlation (some i) (T.project ∘ v) x) =
      fun _ => T.correlation (some T.selected) (T.project ∘ v) x :=
    funext fun i => by rw [Subsingleton.elim i T.selected]
  rw [he,integral_const,probReal_univ,one_smul]

lemma pair_sep {r : ℝ} (h : 0 < r) : timePair r ∈ localSet 2 := by
  have hh : StrictMono (fun i => time (timePair r i)) := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i;subst j
    change -(r/2) < r/2
    linarith
  exact fun _ _ he => hh.injective (congrArg time he)

/-- A finite track with no factors is constant. Thus a single-phase
reconstruction of these unrenormalized observables cannot pass TraceTest. -/
theorem excludes_trace (hC : WilsonRegularity C) (ho : StrictMono o) (hr : T.Reconstructed)
    (ht : (family C).Converges o (fun v => T.correlation none (T.project ∘ v)))
    (hm : FollowsMixture C T) : ¬ T.TraceTest := by
  obtain ⟨v,hv⟩ := hr.represents ⟨4,T.centeredTrace⟩
  let c : ℂ := ∏ _i : Fin 2, LocalRule.value v 1
  let u : Track := ⟨0,Fin.elim0⟩
  intro h
  apply h.excludes [(c,u)]
  filter_upwards [self_mem_nhdsWithin] with r hr'
  have hy := pair_sep (show 0 < r from hr')
  have he := (hm 2 (fun _ => v) hy).trans
    (flat_mixture C T hC ho hr ht (fun _ => v) hy)
  have he' : T.traceTwo r = c := by
    simp only [comp_def,hv] at he
    exact he
  rw [he']
  simp [wickProfile,u]

theorem single_phase_obstruction [Subsingleton T.Character] (hC : WilsonRegularity C)
    (ho : StrictMono o) : ¬ T.Properties o := by
  intro h
  exact excludes_trace C T hC ho h.reconstruction h.wilson
    (single_phase C T h.reconstruction) h.nonfree

end YMWilson.Bare
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H3 := by
  intro g _ _ hex
  obtain ⟨C,hC,_⟩ := hex
  obtain ⟨hr,hw,ha,ho⟩ := YMWilson.Bare.calibration C hC
  exact ⟨YMWilson.Bare.family C,hr,id,strictMono_id,YMWilson.Bare.stack C,hw,ha,ho⟩
