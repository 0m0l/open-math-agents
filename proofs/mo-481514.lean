import OMAStatements.S_mo_481514
open OMA.S_mo_481514
open MeasureTheory
open scoped ENNReal
noncomputable section
universe u v
namespace Recovery

variable {X : Type u} {Y : Type v}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace.SeparableSpace Y]

def law (μ : P1 X) : Measure X := μ.val

instance lawProb (μ : P1 X) : IsProbabilityMeasure (law μ) :=
  inferInstanceAs (IsProbabilityMeasure (μ.val : Measure X))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5388390b6128fc2fcf80a68c4ffb071a74a430c/reductions/mo-481514.R1.lean#L65-L103 (via LTS Wiki)
def point (x : X) : P1 X :=
  ⟨⟨Measure.dirac x, inferInstance⟩, x, by
    change (∫⁻ z, edist z x ∂Measure.dirac x) ≠ ⊤
    simp [lintegral_dirac]⟩

theorem law_point (x : X) : law (point x) = Measure.dirac x := rfl

def moment (μ : P1 X) (x : X) := ∫⁻ y, edist x y ∂law μ

theorem moment_ne_top (μ : P1 X) (x : X) : moment μ x ≠ ⊤ := by
  obtain ⟨o, ho⟩ := μ.property
  change (∫⁻ y, edist y o ∂law μ) ≠ ⊤ at ho
  refine ne_top_of_le_ne_top ?_ (lintegral_mono
    (μ := law μ) (fun y => edist_triangle x o y))
  simp_rw [edist_comm o]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, ho⟩

theorem cost_bound (μ ν : P1 X) (γ : ProbabilityMeasure (X × X))
    (hf : (γ : Measure (X × X)).fst = law μ) (hs : (γ : Measure (X × X)).snd = law ν) :
    wassersteinOne X μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂(γ : Measure (X × X)) := by
  unfold wassersteinOne
  exact (iInf_le _ γ).trans ((iInf_le _ hf).trans (iInf_le _ hs))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5388390b6128fc2fcf80a68c4ffb071a74a430c/reductions/mo-481514.R1.lean#L49-L63 (via LTS Wiki)
theorem cost_prod (μ ν : P1 X) :
    wassersteinOne X μ ν ≤ ∫⁻ x, moment ν x ∂law μ := by
  have h := cost_bound μ ν (μ.val.prod ν.val) Measure.fst_prod Measure.snd_prod
  change wassersteinOne X μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂(law μ).prod (law ν) at h
  rw [lintegral_prod _ measurable_edist.aemeasurable] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5388390b6128fc2fcf80a68c4ffb071a74a430c/reductions/mo-481514.R1.lean#L65-L103 (via LTS Wiki)
theorem point_cost (x : X) (ν : P1 X) : wassersteinOne X (point x) ν = moment ν x := by
  refine le_antisymm ?_ ?_
  · simpa only [law_point, lintegral_dirac] using cost_prod (point x) ν
  unfold wassersteinOne
  refine le_iInf fun γ => le_iInf fun hf => le_iInf fun hs => ?_
  change (γ : Measure (X × X)).fst = Measure.dirac x at hf
  change (γ : Measure (X × X)).snd = law ν at hs
  have hx : ∀ᵐ z ∂(γ : Measure (X × X)), z.1 = x := by
    rw [ae_iff]
    change (γ : Measure (X × X)) (Prod.fst ⁻¹' ({x} : Set X)ᶜ) = 0
    rw [← Measure.fst_apply (measurableSet_singleton x).compl, hf]
    simp
  unfold moment
  rw [← hs, Measure.snd, lintegral_map measurable_edist_right measurable_snd]
  exact le_of_eq (lintegral_congr_ae (hx.mono fun z hz => by simp [hz]))

theorem cost_point (μ : P1 X) (y : X) : wassersteinOne X μ (point y) = moment μ y := by
  refine le_antisymm ?_ ?_
  · simpa only [moment, law_point, lintegral_dirac, edist_comm y] using cost_prod μ (point y)
  unfold wassersteinOne
  refine le_iInf fun γ => le_iInf fun hf => le_iInf fun hs => ?_
  change (γ : Measure (X × X)).snd = Measure.dirac y at hs
  change (γ : Measure (X × X)).fst = law μ at hf
  have hy : ∀ᵐ z ∂(γ : Measure (X × X)), z.2 = y := by
    rw [ae_iff]
    change (γ : Measure (X × X)) (Prod.snd ⁻¹' ({y} : Set X)ᶜ) = 0
    rw [← Measure.snd_apply (measurableSet_singleton y).compl, hs]
    simp
  unfold moment
  rw [← hf, Measure.fst, lintegral_map measurable_edist_right measurable_fst]
  exact le_of_eq (lintegral_congr_ae (hy.mono fun z hz => by simp [hz, edist_comm y]))

theorem point_point (x y : X) : wassersteinOne X (point x) (point y) = edist x y := by
  rw [point_cost, moment, law_point, lintegral_dirac]

theorem restrictToPoints (e : P1 X ≃ P1 Y)
    (he : ∀ μ ν, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν)
    (hf : ∀ x, ∃ y, e (point x) = point y)
    (hg : ∀ y, ∃ x, e.symm (point y) = point x) : Nonempty (X ≃ᵢ Y) := by
  choose f hf using hf
  have hi : Isometry f := by
    intro x x'
    rw [← point_point, ← hf, ← hf, he, point_point]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hg y
    refine ⟨x, edist_eq_zero.mp ?_⟩
    rw [← point_point, ← hf, ← hx, e.apply_symm_apply, point_point, edist_self]
  exact ⟨⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩⟩


def half : ℝ≥0∞ := 2⁻¹

theorem halves : half + half = 1 := by
  simpa [half, div_eq_mul_inv] using (ENNReal.add_halves 1)

theorem half_top : half ≠ ⊤ := by simp [half]
theorem half_zero : half ≠ 0 := by simp [half]

def avgLaw {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z) : Measure Z :=
  half • μ + half • ν

instance avgProb {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (avgLaw μ ν) := by
  constructor
  simp [avgLaw, Measure.add_apply, Measure.smul_apply, halves]

theorem avg_int {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z) (f : Z → ℝ≥0∞) :
    ∫⁻ z, f z ∂avgLaw μ ν = half * (∫⁻ z, f z ∂μ) + half * (∫⁻ z, f z ∂ν) := by
  simp only [avgLaw, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

def avg (μ ν : P1 X) : P1 X :=
  ⟨⟨avgLaw (law μ) (law ν), inferInstance⟩, by
    obtain ⟨x, _⟩ := μ.property
    refine ⟨x, ?_⟩
    change (∫⁻ z, edist z x ∂avgLaw (law μ) (law ν)) ≠ ⊤
    rw [avg_int]
    simp_rw [edist_comm _ x]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top half_top (moment_ne_top μ x),
       ENNReal.mul_ne_top half_top (moment_ne_top ν x)⟩⟩

theorem moment_avg (μ ν : P1 X) (x : X) :
    moment (avg μ ν) x = half * moment μ x + half * moment ν x :=
  avg_int (law μ) (law ν) (fun y => edist x y)

theorem cost_avg (ρ μ ν : P1 X) :
    wassersteinOne X ρ (avg μ ν) ≤
      half * wassersteinOne X ρ μ + half * wassersteinOne X ρ ν := by
  unfold wassersteinOne
  simp only [ENNReal.mul_iInf_of_ne half_zero half_top, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun η => le_iInf fun hη => le_iInf fun kη =>
    le_iInf fun γ => le_iInf fun hγ => le_iInf fun kγ => ?_
  let τ : ProbabilityMeasure (X × X) :=
    ⟨avgLaw (γ : Measure (X × X)) (η : Measure (X × X)), inferInstance⟩
  have hf : (τ : Measure (X × X)).fst = law ρ := by
    change (avgLaw (γ : Measure (X × X)) (η : Measure (X × X))).fst = (ρ.val : Measure X)
    unfold avgLaw
    rw [Measure.fst_add, Measure.fst, Measure.fst, Measure.map_smul, Measure.map_smul]
    unfold Measure.fst at hγ hη
    rw [hγ, hη, ← add_smul, halves, one_smul]
  have hs : (τ : Measure (X × X)).snd = law (avg μ ν) := by
    change (avgLaw (γ : Measure (X × X)) (η : Measure (X × X))).snd =
      avgLaw (μ.val : Measure X) (ν.val : Measure X)
    unfold avgLaw
    rw [Measure.snd_add, Measure.snd, Measure.snd, Measure.map_smul, Measure.map_smul]
    unfold Measure.snd at kγ kη
    rw [kγ, kη]
  exact (cost_bound ρ (avg μ ν) τ hf hs).trans_eq
    (avg_int (γ : Measure (X × X)) (η : Measure (X × X)) (fun z => edist z.1 z.2))


section Product
variable {A : Type*} {B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem mem_prod_supp [TopologicalSpace A] [TopologicalSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {a : A} {b : B}
    (ha : a ∈ μ.support) (hb : b ∈ ν.support) : (a,b) ∈ (μ.prod ν).support := by
  rw [Measure.mem_support_iff_forall]
  intro s hs
  rw [nhds_prod_eq] at hs
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hs
  apply lt_of_lt_of_le _ (measure_mono huv)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp ha u hu).ne'
    ((Measure.mem_support_iff_forall _).mp hb v hv).ne'

theorem prod_pair_int (γ : Measure A) [IsProbabilityMeasure γ]
    (f : A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p.1 + f p.2 ∂γ.prod γ) = (∫⁻ z, f z ∂γ) + ∫⁻ z, f z ∂γ := by
  rw [lintegral_add_left (show Measurable fun p : A × A => f p.1 from hf.comp measurable_fst)]
  have h₁ : (γ.prod γ).map Prod.fst = γ := Measure.fst_prod
  have h₂ : (γ.prod γ).map Prod.snd = γ := Measure.snd_prod
  rw [← lintegral_map hf measurable_fst, ← lintegral_map hf measurable_snd, h₁, h₂]

theorem pair_map_eq (γ : Measure A) [IsProbabilityMeasure γ]
    (f g : A × A → B) (hf : Measurable f) (hg : Measurable g)
    (a : A → B) (ha : Measurable a)
    (h : ∀ p, (f p = a p.1 ∧ g p = a p.2) ∨ (f p = a p.2 ∧ g p = a p.1)) :
    avgLaw ((γ.prod γ).map f) ((γ.prod γ).map g) = γ.map a := by
  apply Measure.ext_of_lintegral
  intro k hk
  rw [avg_int, lintegral_map hk hf, lintegral_map hk hg,
    ← mul_add, ← lintegral_add_left (show Measurable fun p => k (f p) from hk.comp hf), lintegral_map hk ha]
  have hh : (fun p => k (f p) + k (g p)) =
      fun p : A × A => k (a p.1) + k (a p.2) := by
    funext p
    rcases h p with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v]
    rw [add_comm]
  rw [hh, prod_pair_int γ (fun t => k (a t)) (hk.comp ha), mul_add,
    ← add_mul, halves, one_mul]

end Product

def direct (p : (X × X) × (X × X)) : ℝ≥0∞ :=
  edist p.1.1 p.1.2 + edist p.2.1 p.2.2

def crossed (p : (X × X) × (X × X)) : ℝ≥0∞ :=
  edist p.1.1 p.2.2 + edist p.2.1 p.1.2

theorem cont_direct : Continuous (direct (X := X)) := by unfold direct; fun_prop
theorem cont_crossed : Continuous (crossed (X := X)) := by unfold crossed; fun_prop

set_option maxHeartbeats 800000 in
theorem optimal_pairs (μ ν : P1 X) (γ : Measure (X × X)) [IsProbabilityMeasure γ]
    (hf : γ.fst = law μ) (hs : γ.snd = law ν)
    (hopt : (∫⁻ z, edist z.1 z.2 ∂γ) ≤ wassersteinOne X μ ν)
    (hfin : (∫⁻ z, edist z.1 z.2 ∂γ) ≠ ⊤) {a b : X × X}
    (ha : a ∈ γ.support) (hb : b ∈ γ.support) : direct (a,b) ≤ crossed (a,b) := by
  classical
  let s : Set ((X × X) × (X × X)) := {p | direct p ≤ crossed p}
  have hclosed : IsClosed s := isClosed_le cont_direct cont_crossed
  let f := s.piecewise Prod.fst (fun p => (p.1.1, p.2.2))
  let g := s.piecewise Prod.snd (fun p => (p.2.1, p.1.2))
  have hmf : Measurable f := measurable_fst.piecewise hclosed.measurableSet (by fun_prop)
  have hmg : Measurable g := measurable_snd.piecewise hclosed.measurableSet (by fun_prop)
  let t := γ.prod γ
  let τ : ProbabilityMeasure (X × X) := ⟨avgLaw (t.map f) (t.map g), by
    have : IsProbabilityMeasure (t.map f) := Measure.isProbabilityMeasure_map hmf.aemeasurable
    have : IsProbabilityMeasure (t.map g) := Measure.isProbabilityMeasure_map hmg.aemeasurable
    infer_instance⟩
  have marg (q : X × X → X) (hq : Measurable q)
      (h : ∀ p, (q (f p) = q p.1 ∧ q (g p) = q p.2) ∨
        (q (f p) = q p.2 ∧ q (g p) = q p.1)) :
      (τ : Measure (X × X)).map q = γ.map q := by
    change (avgLaw (t.map f) (t.map g)).map q = _
    unfold avgLaw
    rw [Measure.map_add _ _ hq, Measure.map_smul, Measure.map_smul,
      Measure.map_map hq hmf, Measure.map_map hq hmg]
    exact pair_map_eq γ (q ∘ f) (q ∘ g) (hq.comp hmf) (hq.comp hmg) q hq h
  have hm₁ : (τ : Measure (X × X)).fst = law μ := by
    rw [Measure.fst, ← hf]
    exact marg Prod.fst measurable_fst (fun p => by
      by_cases hp : p ∈ s <;> simp [f, g, hp])
  have hm₂ : (τ : Measure (X × X)).snd = law ν := by
    rw [Measure.snd, ← hs]
    exact marg Prod.snd measurable_snd (fun p => by
      by_cases hp : p ∈ s <;> simp [f, g, hp])
  let r := fun p : (X × X) × (X × X) => min (direct p) (crossed p)
  have hc : (fun p => edist (f p).1 (f p).2 + edist (g p).1 (g p).2) = r := by
    funext p
    by_cases hp : p ∈ s
    · simp only [r, min_eq_left (show direct p ≤ crossed p from hp),
        f, g, Set.piecewise_eq_of_mem _ _ _ hp]
      rfl
    · have hp' : crossed p ≤ direct p := le_of_not_ge hp
      simp only [r, min_eq_right hp', f, g, Set.piecewise_eq_of_notMem _ _ _ hp]
      rfl
  have hτ := hopt.trans (cost_bound μ ν τ hm₁ hm₂)
  change _ ≤ ∫⁻ z, edist z.1 z.2 ∂avgLaw (t.map f) (t.map g) at hτ
  rw [avg_int, lintegral_map measurable_edist hmf, lintegral_map measurable_edist hmg,
    ← mul_add, ← lintegral_add_left (show Measurable fun p => edist (f p).1 (f p).2 from measurable_edist.comp hmf), hc] at hτ
  have hval : (∫⁻ p, direct p ∂t) =
      (∫⁻ z, edist z.1 z.2 ∂γ) + ∫⁻ z, edist z.1 z.2 ∂γ :=
    prod_pair_int γ (fun z => edist z.1 z.2) measurable_edist
  have hle : (∫⁻ p, direct p ∂t) ≤ ∫⁻ p, r p ∂t := by
    apply (ENNReal.mul_le_mul_iff_right half_zero half_top).mp
    rw [hval, mul_add, ← add_mul, halves, one_mul]
    exact hτ
  have hlt : (∫⁻ p, direct p ∂t) ≠ ⊤ := by
    rw [hval]
    exact ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩
  have hr : r ≤ direct := fun p => min_le_left _ _
  have heq : r =ᵐ[t] direct := ae_eq_of_ae_le_of_lintegral_le
    (Filter.Eventually.of_forall hr) (ne_top_of_le_ne_top hlt (lintegral_mono hr))
    cont_direct.measurable.aemeasurable hle
  have hmem : s ∈ ae t := heq.mono fun p hp => by
    exact hp.ge.trans (show r p ≤ crossed p from min_le_right _ _)
  exact Measure.support_subset_of_isClosed hclosed hmem (mem_prod_supp ha hb)


def blend (e : P1 X ≃ P1 Y) (a b : Y) : P1 Y :=
  e (avg (e.symm (point a)) (e.symm (point b)))

variable (e : P1 X ≃ P1 Y)
  (he : ∀ μ ν, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν)

include he

theorem blend_bound (a b c : Y) :
    moment (blend e a b) c ≤ half * edist c a + half * edist c b := by
  have h := cost_avg (e.symm (point c)) (e.symm (point a)) (e.symm (point b))
  rw [← he, ← he (e.symm (point c)) (e.symm (point a)),
    ← he (e.symm (point c)) (e.symm (point b))] at h
  rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, point_point, point_point, point_cost] at h
  exact h

theorem blend_exact (x : X) (a b : Y) :
    wassersteinOne Y (e (point x)) (blend e a b) =
      half * moment (e (point x)) a + half * moment (e (point x)) b := by
  unfold blend
  rw [he, point_cost, moment_avg, ← point_cost, ← point_cost, ← he, ← he (point x) (e.symm (point b)),
    e.apply_symm_apply, e.apply_symm_apply, cost_point, cost_point]

theorem blend_product (x : X) (a b : Y) :
    (∫⁻ z, edist z.1 z.2 ∂(law (e (point x))).prod (law (blend e a b))) =
      wassersteinOne Y (e (point x)) (blend e a b) := by
  rw [lintegral_prod _ measurable_edist.aemeasurable]
  apply le_antisymm _ (cost_prod _ _)
  rw [blend_exact e he]
  refine (lintegral_mono (μ := law (e (point x))) (fun c => blend_bound e he a b c)).trans ?_
  rw [lintegral_add_left (show Measurable fun c => half * edist c a by fun_prop),
    lintegral_const_mul _ measurable_edist_left, lintegral_const_mul _ measurable_edist_left]
  unfold moment
  simp_rw [edist_comm _ a, edist_comm _ b]
  exact le_rfl

theorem cross_bound (x : X) (a b : Y)
    {r s z w : Y} (hr : r ∈ (law (e (point x))).support)
    (hs : s ∈ (law (e (point x))).support)
    (hz : z ∈ (law (blend e a b)).support)
    (hw : w ∈ (law (blend e a b)).support) :
    edist r z + edist s w ≤ edist r w + edist s z := by
  have hp := blend_product e he x a b
  have hfin : (∫⁻ z, edist z.1 z.2 ∂(law (e (point x))).prod (law (blend e a b))) ≠ ⊤ := by
    rw [hp, blend_exact e he]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top half_top (moment_ne_top _ _),
       ENNReal.mul_ne_top half_top (moment_ne_top _ _)⟩
  exact optimal_pairs _ _ _ Measure.fst_prod Measure.snd_prod hp.le hfin
    (mem_prod_supp hr hz) (mem_prod_supp hs hw)

theorem cross_integrated (x : X) (a b : Y)
    {r s z : Y} (hr : r ∈ (law (e (point x))).support)
    (hs : s ∈ (law (e (point x))).support)
    (hz : z ∈ (law (blend e a b)).support) :
    edist r z + moment (blend e a b) s ≤ moment (blend e a b) r + edist s z := by
  let μ := law (blend e a b)
  have h : (fun w => edist r z + edist s w) ≤ᵐ[μ]
      (fun w => edist r w + edist s z) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with w hw
    exact cross_bound e he x a b hr hs hz hw
  have k := lintegral_mono_ae h
  rw [lintegral_add_left measurable_const, lintegral_add_left measurable_edist_right,
    lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at k
  exact k

theorem blend_endpoint (a b : Y) :
    moment (blend e a b) a = half * edist a b := by
  have h₁ := blend_bound e he a b a
  have h₂ := blend_bound e he a b b
  rw [edist_self, mul_zero, zero_add] at h₁
  rw [edist_self, mul_zero, add_zero, edist_comm b a] at h₂
  have k : edist a b ≤ moment (blend e a b) a + moment (blend e a b) b := by
    have h := lintegral_mono (μ := law (blend e a b)) (fun z => edist_triangle a z b)
    rw [lintegral_const, measure_univ, mul_one, lintegral_add_left measurable_edist_right] at h
    simp_rw [edist_comm _ b] at h
    simpa only [edist_comm b a, moment] using h
  apply le_antisymm h₁
  apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top half_top (edist_ne_top a b))).mp
  rw [← add_mul, halves, one_mul, add_comm (half * edist a b)]
  exact k.trans (add_le_add le_rfl h₂)

omit he in
theorem blend_comm (a b : Y) : blend e a b = blend e b a := by
  unfold blend
  congr 1
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  change avgLaw (law _) (law _) = avgLaw (law _) (law _)
  unfold avgLaw
  exact add_comm _ _

theorem midpoint_support (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) :
    ∃ z : Y, edist a z = half * edist a b ∧ edist b z = half * edist a b := by
  let m := blend e a b
  have h₁ : moment m a = half * edist a b := blend_endpoint e he a b
  have h₂ : moment m b = half * edist a b := by
    unfold m
    rw [blend_comm e a b, blend_endpoint e he, edist_comm b a]
  have hle : (fun _ => edist a b) ≤ᵐ[law m] (fun z => edist a z + edist b z) := by
    exact Filter.Eventually.of_forall (fun z => by simpa only [edist_comm z b] using edist_triangle a z b)
  have hsum : (fun _ => edist a b) =ᵐ[law m] (fun z => edist a z + edist b z) := by
    apply ae_eq_of_ae_le_of_lintegral_le hle
    · rw [lintegral_const, measure_univ, mul_one]
      exact edist_ne_top _ _
    · exact (measurable_edist_right.add measurable_edist_right).aemeasurable
    · rw [lintegral_add_left measurable_edist_right, lintegral_const, measure_univ, mul_one]
      change moment m a + moment m b ≤ _
      rw [h₁, h₂, ← add_mul, halves, one_mul]
  obtain ⟨z,hz,h⟩ := (Filter.Eventually.and
    (show ∀ᵐ z ∂law m, z ∈ (law m).support from Measure.support_mem_ae) hsum).exists
  have hdist {r s : Y} (hr : r ∈ (law (e (point x))).support)
      (hs : s ∈ (law (e (point x))).support) (heq : moment m r = moment m s) :
      edist r z ≤ edist s z := by
    have k := cross_integrated e he x a b hr hs hz
    change edist r z + moment m s ≤ moment m r + edist s z at k
    rw [heq, add_comm (edist r z)] at k
    exact (ENNReal.add_le_add_iff_left (moment_ne_top m s)).mp k
  have heq := le_antisymm (hdist ha hb (h₁.trans h₂.symm)) (hdist hb ha (h₂.trans h₁.symm))
  change edist a b = edist a z + edist b z at h
  refine ⟨z, ?_, ?_⟩ <;> rw [h, mul_add, heq, ← add_mul, halves, one_mul]


omit he in
theorem moment_triangle (m : P1 Y) (a b : Y) :
    dist a b ≤ (moment m a).toReal + (moment m b).toReal := by
  have h := lintegral_mono (μ := law m) (fun z => edist_triangle a z b)
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left measurable_edist_right] at h
  have h' : edist a b ≤ moment m a + moment m b := by
    unfold moment
    simpa only [edist_comm _ b] using h
  rw [dist_edist, ← ENNReal.toReal_add (moment_ne_top _ _) (moment_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨moment_ne_top _ _, moment_ne_top _ _⟩) h'

theorem blend_bound_real (a b c : Y) :
    (moment (blend e a b) c).toReal ≤ (dist c a + dist c b) / 2 := by
  have ha := ENNReal.mul_ne_top half_top (edist_ne_top c a)
  have hb := ENNReal.mul_ne_top half_top (edist_ne_top c b)
  have k := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) (blend_bound e he a b c)
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← dist_edist, ← dist_edist] at k
  norm_num [half] at k
  linarith

theorem blend_equidist (a b : Y) {z : Y}
    (hz : z ∈ (law (blend e a b)).support) :
    dist a z + dist z b = dist a b := by
  have hle : (fun _ => edist a b) ≤ᵐ[law (blend e a b)] (fun z => edist a z + edist z b) :=
    Filter.Eventually.of_forall (fun z => edist_triangle a z b)
  have hsum : (fun _ => edist a b) =ᵐ[law (blend e a b)] (fun z => edist a z + edist z b) := by
    apply ae_eq_of_ae_le_of_lintegral_le hle
    · rw [lintegral_const, measure_univ, mul_one]
      exact edist_ne_top _ _
    · exact (measurable_edist_right.add measurable_edist_left).aemeasurable
    · rw [lintegral_add_left measurable_edist_right, lintegral_const, measure_univ, mul_one]
      have h₂ : moment (blend e a b) b = half * edist a b := by
        rw [blend_comm e a b, blend_endpoint e he, edist_comm b a]
      have h₁ := blend_endpoint e he a b
      have hh : (∫⁻ w, edist w b ∂law (blend e a b)) = half * edist a b := by
        simpa only [moment, edist_comm b] using h₂
      rw [hh]
      change moment _ a + _ ≤ _
      rw [h₁, ← add_mul, halves, one_mul]
  have hclosed : IsClosed {w | edist a b = edist a w + edist w b} :=
    isClosed_eq continuous_const (by fun_prop)
  have h : edist a b = edist a z + edist z b :=
    Measure.support_subset_of_isClosed hclosed hsum hz
  rw [dist_edist, dist_edist, dist_edist, h, ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _)]

theorem cross_real (x : X) (a b : Y)
    {r s z : Y} (hr : r ∈ (law (e (point x))).support)
    (hs : s ∈ (law (e (point x))).support)
    (hz : z ∈ (law (blend e a b)).support) :
    dist r z + (moment (blend e a b) s).toReal ≤
      (moment (blend e a b) r).toReal + dist s z := by
  rw [dist_edist, dist_edist, ← ENNReal.toReal_add (edist_ne_top _ _) (moment_ne_top _ _),
    ← ENNReal.toReal_add (moment_ne_top _ _) (edist_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨moment_ne_top _ _, edist_ne_top _ _⟩)
    (cross_integrated e he x a b hr hs hz)

theorem subsegment_mid (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support)
    (c d : Y) (h : dist a c + dist c d + dist d b = dist a b) {z : Y}
    (hz : z ∈ (law (blend e c d)).support) :
    dist c z = dist c d / 2 ∧ dist z d = dist c d / 2 := by
  have hcd := blend_equidist e he c d hz
  have had : dist a d = dist a c + dist c d := by
    linarith [dist_triangle a c d, dist_triangle a d b]
  have hbc : dist b c = dist b d + dist c d := by
    linarith [dist_triangle b d c, dist_triangle a c b, dist_comm c b, dist_comm b d, dist_comm d c]
  have ha' := blend_bound_real e he c d a
  have hb' := blend_bound_real e he c d b
  have hlow := moment_triangle (blend e c d) a b
  have hca := cross_real e he x c d ha hb hz
  have hcb := cross_real e he x c d hb ha hz
  have hbt : dist b z ≤ dist b d + dist z d := by
    simpa only [dist_comm d z] using dist_triangle b d z
  have hat := dist_triangle a c z
  have hab : dist a b ≤ dist a z + dist b z := by
    simpa only [dist_comm z b] using dist_triangle a z b
  constructor <;> linarith [dist_comm d b]


omit he

def along (a b c d : Y) := dist a c + dist c d + dist d b = dist a b

theorem between_ends {a b c d : Y} (h : along a b c d) :
    dist a c + dist c b = dist a b ∧ dist a d + dist d b = dist a b ∧
      dist a c + dist c d = dist a d := by
  unfold along at h
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith [dist_triangle a c b, dist_triangle a d b, dist_triangle c d b, dist_triangle a c d]

theorem along_trans {a b c d z : Y} (h₁ : along a b c d) (h₂ : along a b d z) :
    along a b c z := by
  have h := (between_ends h₁).2.2
  unfold along at *
  linarith [dist_triangle c d z, dist_triangle a c z, dist_triangle a z b]

theorem along_sub {a b c d z : Y} (h : along a b c d)
    (hz : dist c z + dist z d = dist c d) :
    along a b c z ∧ along a b z d := by
  unfold along at *
  constructor <;> linarith [dist_triangle a z b, dist_triangle c z b,
    dist_triangle z d b, dist_triangle a c z, dist_triangle a z d, dist_triangle a d b]

set_option maxHeartbeats 1200000 in
theorem segment_of_midpoints [CompleteSpace Y] (a b : Y)
    (hmid : ∀ c d : Y, along a b c d →
      ∃ z, dist c z = dist c d / 2 ∧ dist z d = dist c d / 2) :
    ∃ f : Set.Icc (0 : ℝ) (dist a b) → Y, Isometry f ∧
      ∀ t, dist a (f t) = (t : ℝ) ∧ dist (f t) b = dist a b - t := by
  have hab : along a b a b := by simp [along]
  obtain ⟨M, hM, hsub⟩ := (IsChain.pair hab).exists_maxChain
  have ha : a ∈ M := hsub (by simp)
  have hb : b ∈ M := hsub (by simp)
  have hmem (z : Y) (hz : ∀ y ∈ M, z ≠ y → along a b z y ∨ along a b y z) : z ∈ M := by
    have h := hM.2 (hM.1.insert hz) (Set.subset_insert z M)
    exact h.symm ▸ Set.mem_insert z M
  have hclosed : IsClosed M := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    apply hmem z
    intro y hy hne
    have hc : IsClosed {w | along a b w y ∨ along a b y w} := by
      change IsClosed ({w | along a b w y} ∪ {w | along a b y w})
      unfold along
      exact (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)
    by_contra hn
    have hc' : IsClosed ({w | along a b w y ∨ along a b y w} ∪ {y}) :=
      hc.union isClosed_singleton
    have hin : M ⊆ {w | along a b w y ∨ along a b y w} ∪ {y} := by
      intro w hw
      by_cases h : w = y
      · exact Or.inr h
      · exact Or.inl (hM.1 hw hy h)
    exact (closure_minimal hin hc' hz).elim hn hne
  have : CompleteSpace M := hclosed.completeSpace_coe
  have hend (c : Y) (hc : c ∈ M) : dist a c + dist c b = dist a b := by
    rcases eq_or_ne c a with h | h
    · simp [h]
    rcases hM.1 hc ha h with hh|hh
    · exact (between_ends hh).1
    · exact (between_ends hh).2.1
  have hord {c d : Y} (hc : c ∈ M) (hd : d ∈ M) (hle : dist a c ≤ dist a d) :
      along a b c d := by
    rcases eq_or_ne c d with h|h
    · subst d
      simpa [along] using hend c hc
    rcases hM.1 hc hd h with h' | h'
    · exact h'
    have heq := (between_ends h').2.2
    have hp := dist_pos.mpr (Ne.symm h)
    linarith
  let F : M → ℝ := fun x => dist a x.val
  have hi : Isometry F := by
    apply Isometry.of_dist_eq
    intro c d
    rw [Real.dist_eq, Subtype.dist_eq]
    change |dist a c.val - dist a d.val| = dist c.val d.val
    rcases le_total (dist a c.val) (dist a d.val) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [(between_ends (hord c.property d.property h)).2.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [(between_ends (hord d.property c.property h)).2.2, dist_comm c.val d.val]
  let R := Set.range F
  have hR : IsClosed R := hi.isClosedEmbedding.isClosed_range
  have hsurj (t : Set.Icc (0 : ℝ) (dist a b)) : ∃ x : M, F x = t.val := by
    by_contra hnt
    have hnt' : t.val ∉ R := hnt
    have h0 : (0 : ℝ) ∈ R := ⟨⟨a, ha⟩, dist_self a⟩
    have hD : dist a b ∈ R := ⟨⟨b, hb⟩, rfl⟩
    have hL := (hR.inter (isClosed_Iic (a := t.val))).isGreatest_csSup
      ⟨0, h0, t.property.1⟩ ⟨t.val, fun _ h => h.2⟩
    have hU := (hR.inter (isClosed_Ici (a := t.val))).isLeast_csInf
      ⟨dist a b, hD, t.property.2⟩ ⟨t.val, fun _ h => h.2⟩
    obtain ⟨c,hc⟩ := hL.1.1
    obtain ⟨d,hd⟩ := hU.1.1
    have hcm : F c < t.val := lt_of_le_of_ne (hc.trans_le hL.1.2) (fun h => hnt' ⟨c,h⟩)
    have hdm : t.val < F d := lt_of_le_of_ne (hU.1.2.trans_eq hd.symm) (fun h => hnt' ⟨d,h.symm⟩)
    have hcd := hord c.property d.property (hcm.le.trans hdm.le)
    obtain ⟨z, hz, hz'⟩ := hmid _ _ hcd
    have hseg := along_sub hcd (z := z) (by linarith)
    have hin : z ∈ M := by
      apply hmem
      intro w hw _
      rcases le_total (F ⟨w,hw⟩) t.val with h|h
      · have h' : F ⟨w, hw⟩ ≤ F c := (hL.2 (show F ⟨w,hw⟩ ∈ R ∩ Set.Iic t.val from
          ⟨⟨⟨w,hw⟩,rfl⟩,h⟩)).trans_eq hc.symm
        exact Or.inr (along_trans (hord hw c.property h') hseg.1)
      · have h' : F d ≤ F ⟨w, hw⟩ := hd.trans_le (hU.2
          (show F ⟨w,hw⟩ ∈ R ∩ Set.Ici t.val from ⟨⟨⟨w,hw⟩,rfl⟩,h⟩))
        exact Or.inl (along_trans hseg.2 (hord d.property hw h'))
    have hzR : dist a z ∈ R := ⟨⟨z,hin⟩,rfl⟩
    have hp : 0 < dist c.val d.val := by
      have hg := hcm.trans hdm
      change dist a c.val < dist a d.val at hg
      linarith [(between_ends hcd).2.2]
    rcases le_total (dist a z) t.val with h | h
    · have h' : dist a z ≤ F c := (hL.2 (show dist a z ∈ R ∩ Set.Iic t.val from ⟨hzR,h⟩)).trans_eq hc.symm
      change dist a z ≤ dist a c.val at h'
      linarith [(between_ends hseg.1).2.2]
    · have h' : F d ≤ dist a z := hd.trans_le (hU.2 (show dist a z ∈ R ∩ Set.Ici t.val from ⟨hzR,h⟩))
      change dist a d.val ≤ dist a z at h'
      linarith [(between_ends hseg.2).2.2]
  choose g hg using hsurj
  refine ⟨fun t => (g t).val, ?_, ?_⟩
  · apply Isometry.of_dist_eq
    intro s t
    change dist (g s) (g t) = dist s.val t.val
    rw [← hi.dist_eq, hg, hg]
  · intro t
    have h : dist a (g t).val = t.val := hg t
    exact ⟨h, by linarith [hend _ (g t).property]⟩

include he in
theorem support_segment [CompleteSpace Y] (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) :
    ∃ f : Set.Icc (0 : ℝ) (dist a b) → Y, Isometry f ∧
      ∀ t, dist a (f t) = (t : ℝ) ∧ dist (f t) b = dist a b - t := by
  apply segment_of_midpoints
  intro c d h
  obtain ⟨z,hz⟩ := (show ∀ᵐ z ∂law (blend e c d), z ∈ (law (blend e c d)).support from
    Measure.support_mem_ae).exists
  exact ⟨z, subsegment_mid e he x ha hb c d h hz⟩


theorem moment_le (μ : P1 X) (x y : X) :
    moment μ x ≤ edist x y + moment μ y := by
  have h := lintegral_mono (μ := law μ) (fun z => edist_triangle x y z)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at h
  exact h

theorem moment_cont (μ : P1 X) : Continuous (moment μ) := by
  have h (x y : X) : (moment μ x).toReal ≤ dist x y + (moment μ y).toReal := by
    rw [dist_edist, ← ENNReal.toReal_add (edist_ne_top _ _) (moment_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, moment_ne_top _ _⟩)
      (moment_le μ x y)
  have hc : LipschitzWith 1 (fun x => (moment μ x).toReal) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, abs_le]
    norm_num
    constructor <;> linarith [h x y, h y x, dist_comm y x]
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (moment_ne_top μ _)] using
    ENNReal.continuous_ofReal.comp hc.continuous

include he in
theorem affine_at (x : X) {c : Y} (hc : c ∈ (law (e (point x))).support) (a b : Y) :
    moment (blend e a b) c = half * edist c a + half * edist c b := by
  let ν := law (e (point x))
  let f := fun w => half * edist w a + half * edist w b
  have hf : Continuous f := by unfold f; fun_prop (disch := exact half_top)
  have hval : ∫⁻ w, f w ∂ν = wassersteinOne Y (e (point x)) (blend e a b) := by
    unfold f ν
    rw [blend_exact e he, lintegral_add_left (show Measurable fun c => half * edist c a by fun_prop),
      lintegral_const_mul _ measurable_edist_left, lintegral_const_mul _ measurable_edist_left]
    unfold moment
    simp_rw [edist_comm _ a, edist_comm _ b]
  have hfin : (∫⁻ w, f w ∂ν) ≠ ⊤ := by
    rw [hval, blend_exact e he]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top half_top (moment_ne_top _ _),
       ENNReal.mul_ne_top half_top (moment_ne_top _ _)⟩
  have hle : moment (blend e a b) ≤ f := blend_bound e he a b
  have hae : moment (blend e a b) =ᵐ[ν] f :=
    ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle)
      (ne_top_of_le_ne_top hfin (lintegral_mono hle)) hf.measurable.aemeasurable
      (hval.trans_le (cost_prod _ _))
  exact Measure.support_subset_of_isClosed (isClosed_eq (moment_cont _) hf) hae hc

theorem cost_self (μ : P1 X) : wassersteinOne X μ μ = 0 := by
  let f : X → X × X := fun x => (x,x)
  have hf : Measurable f := by unfold f; fun_prop
  let γ : ProbabilityMeasure (X × X) :=
    ⟨(law μ).map f, Measure.isProbabilityMeasure_map hf.aemeasurable⟩
  have hg : (γ : Measure (X × X)).fst = law μ := by
    change ((law μ).map f).map Prod.fst = _
    rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  have hg' : (γ : Measure (X × X)).snd = law μ := by
    change ((law μ).map f).map Prod.snd = _
    rw [Measure.map_map measurable_snd hf]
    exact Measure.map_id
  refine le_antisymm ?_ (show (0 : ℝ≥0∞) ≤ _ from bot_le)
  have hb := cost_bound μ μ γ hg hg'
  change _ ≤ ∫⁻ z, edist z.1 z.2 ∂(law μ).map f at hb
  rw [lintegral_map measurable_edist hf] at hb
  simpa only [f, edist_self, lintegral_zero] using hb

theorem cost_avg_both (μ ν ρ σ : P1 X) :
    wassersteinOne X (avg μ ν) (avg ρ σ) ≤
      half * wassersteinOne X μ ρ + half * wassersteinOne X ν σ := by
  unfold wassersteinOne
  simp only [ENNReal.mul_iInf_of_ne half_zero half_top, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun η => le_iInf fun hη => le_iInf fun kη =>
    le_iInf fun γ => le_iInf fun hγ => le_iInf fun kγ => ?_
  let τ : ProbabilityMeasure (X × X) :=
    ⟨avgLaw (γ : Measure (X × X)) (η : Measure (X × X)), inferInstance⟩
  have hf : (τ : Measure (X × X)).fst = law (avg μ ν) := by
    change (avgLaw (γ : Measure (X × X)) (η : Measure (X × X))).fst =
      avgLaw (μ.val : Measure X) (ν.val : Measure X)
    unfold avgLaw
    rw [Measure.fst_add, Measure.fst, Measure.fst, Measure.map_smul, Measure.map_smul]
    unfold Measure.fst at hγ hη
    rw [hγ, hη]
  have hs : (τ : Measure (X × X)).snd = law (avg ρ σ) := by
    change (avgLaw (γ : Measure (X × X)) (η : Measure (X × X))).snd =
      avgLaw (ρ.val : Measure X) (σ.val : Measure X)
    unfold avgLaw
    rw [Measure.snd_add, Measure.snd, Measure.snd, Measure.map_smul, Measure.map_smul]
    unfold Measure.snd at kγ kη
    rw [kγ, kη]
  exact (cost_bound (avg μ ν) (avg ρ σ) τ hf hs).trans_eq
    (avg_int (γ : Measure (X × X)) (η : Measure (X × X)) (fun z => edist z.1 z.2))

include he in
theorem blend_lip (a b c : Y) :
    wassersteinOne Y (blend e a c) (blend e a b) ≤ half * edist c b := by
  unfold blend
  rw [he]
  apply (cost_avg_both _ _ _ _).trans
  rw [cost_self, mul_zero, zero_add, ← he, e.apply_symm_apply, e.apply_symm_apply, point_point]

theorem transport_test (μ ν : P1 X) (f g : X → ℝ≥0∞) (k : ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x ∈ (law μ).support, ∀ y ∈ (law ν).support,
      f x + g y ≤ edist x y + k) :
    (∫⁻ x, f x ∂law μ) + (∫⁻ y, g y ∂law ν) ≤ wassersteinOne X μ ν + k := by
  unfold wassersteinOne
  simp only [ENNReal.iInf_add]
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun kγ => ?_
  let ξ : Measure (X × X) := γ
  change ξ.map Prod.fst = law μ at hγ
  change ξ.map Prod.snd = law ν at kγ
  have hx : ∀ᵐ z ∂ξ, z.1 ∈ (law μ).support := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [hγ]
    exact Measure.support_mem_ae
  have hy : ∀ᵐ z ∂ξ, z.2 ∈ (law ν).support := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [kγ]
    exact Measure.support_mem_ae
  have hle : (fun z => f z.1 + g z.2) ≤ᵐ[ξ] fun z => edist z.1 z.2 + k := by
    filter_upwards [hx,hy] with z hz hz'
    exact h z.1 hz z.2 hz'
  have hh := lintegral_mono_ae hle
  rw [lintegral_add_left (show Measurable fun z : X × X => f z.1 from hf.comp measurable_fst),
    lintegral_add_left measurable_edist, lintegral_const, measure_univ, mul_one,
    ← lintegral_map hf measurable_fst, ← lintegral_map hg measurable_snd, hγ, kγ] at hh
  exact hh


theorem half_dist (a b : Y) : (half * edist a b).toReal = dist a b / 2 := by
  rw [ENNReal.toReal_mul, ← dist_edist]
  norm_num [half]
  ring

theorem half_sum_dist (a b c : Y) :
    (half * edist a b + half * edist a c).toReal = (dist a b + dist a c) / 2 := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top half_top (edist_ne_top _ _))
    (ENNReal.mul_ne_top half_top (edist_ne_top _ _)), half_dist, half_dist]
  ring

theorem fin_half_dist (a b : Y) : half * edist a b ≠ ⊤ :=
  ENNReal.mul_ne_top half_top (edist_ne_top _ _)

include he

theorem middle_sum (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) (c : Y) {w : Y}
    (hw : w ∈ (law (blend e a c)).support) :
    dist c w + dist b w ≤ (dist c a + dist c b) / 2 + dist a b / 2 := by
  have k := cross_real e he x a c hb ha hw
  rw [blend_endpoint e he, half_dist, affine_at e he x hb, half_sum_dist] at k
  have h := blend_equidist e he a c hw
  linarith [dist_comm b a, dist_comm b c, dist_comm c a, dist_comm c w]

set_option maxHeartbeats 800000 in
theorem universal_mid (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) {z : Y}
    (hz : z ∈ (law (blend e a b)).support) (c : Y) :
    edist c z ≤ half * edist c a + half * edist c b := by
  let m := blend e a b
  let n := blend e a c
  let K := half * edist c a + half * edist c b
  let D := half * edist a b
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨fin_half_dist _ _, fin_half_dist _ _⟩
  have hD : D ≠ ⊤ := fin_half_dist _ _
  let g := fun y => max (edist c y) K
  have hgc : Continuous g := by unfold g; fun_prop
  have htest (r : Y) (hr : r ∈ (law n).support) (y : Y) (hy : y ∈ (law m).support) :
      edist b r + g y ≤ edist r y + (K + D) := by
    have hr' := middle_sum e he x ha hb c hr
    have hy' := (subsegment_mid e he x ha hb a b (by simp) hy).2
    have hgt : g y ≠ ⊤ := ne_of_lt (max_lt (edist_lt_top _ _) (lt_top_iff_ne_top.mpr hK))
    apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, hgt⟩)
      (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, ENNReal.add_ne_top.mpr ⟨hK,hD⟩⟩)).mp
    rw [ENNReal.toReal_add (edist_ne_top _ _) hgt, ENNReal.toReal_add (edist_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨hK,hD⟩), ENNReal.toReal_add hK hD, ← dist_edist, ← dist_edist]
    have hKr : K.toReal = (dist c a + dist c b) / 2 := half_sum_dist _ _ _
    have hDr : D.toReal = dist a b / 2 := half_dist _ _
    rcases le_total (edist c y) K with h | h
    · rw [show g y = K from max_eq_right h]
      linarith [dist_triangle b y r, dist_comm b y, dist_comm y r]
    · rw [show g y = edist c y from max_eq_left h, ← dist_edist]
      linarith [dist_triangle c r y]
  have h := transport_test n m (fun r => edist b r) g (K + D)
    measurable_edist_right hgc.measurable htest
  have hnm : wassersteinOne Y n m ≤ half * edist c b := blend_lip e he a b c
  have hbval : moment n b = half * edist c b + D := by
    unfold n D
    rw [affine_at e he x hb, edist_comm b a, edist_comm b c, add_comm]
  change moment n b + (∫⁻ y, g y ∂law m) ≤ _ at h
  have hi : (∫⁻ y, g y ∂law m) ≤ K := by
    apply (ENNReal.add_le_add_iff_left (moment_ne_top n b)).mp
    refine h.trans ((add_le_add hnm le_rfl).trans_eq ?_)
    rw [hbval]
    ac_rfl
  have hh : (fun _ => K) =ᵐ[law m] g := by
    apply ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall fun _ => le_max_right _ _)
    · rw [lintegral_const, measure_univ, mul_one]
      exact hK
    · exact hgc.measurable.aemeasurable
    · rw [lintegral_const, measure_univ, mul_one]
      exact hi
  have heq : K = g z := Measure.support_subset_of_isClosed
    (isClosed_eq continuous_const hgc) hh hz
  exact (le_max_left _ _).trans heq.ge

theorem active_mid (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) {z : Y}
    (hz : z ∈ (law (blend e a b)).support) (u : X)
    {c : Y} (hc : c ∈ (law (e (point u))).support) :
    edist c z = half * edist c a + half * edist c b := by
  let m := law (blend e a b)
  let K := half * edist c a + half * edist c b
  have hk : (∫⁻ t, edist c t ∂m) = K := affine_at e he u hc a b
  have hle : (fun t => edist c t) ≤ᵐ[m] (fun _ => K) := by
    filter_upwards [Measure.support_mem_ae (μ := m)] with t ht
    exact universal_mid e he x ha hb ht c
  have hh : (fun t => edist c t) =ᵐ[m] (fun _ => K) := by
    apply ae_eq_of_ae_le_of_lintegral_le hle (moment_ne_top (blend e a b) c)
      measurable_const.aemeasurable
    rw [lintegral_const, measure_univ, mul_one, hk]
  exact Measure.support_subset_of_isClosed (isClosed_eq (by fun_prop) continuous_const) hh hz


omit he in
theorem point_of_singleton (μ : P1 Y) (h : (law μ).support.Subsingleton) :
    ∃ y, μ = point y := by
  obtain ⟨y,hy⟩ := (show ∀ᵐ z ∂law μ, z ∈ (law μ).support from Measure.support_mem_ae).exists
  have hae : (id : Y → Y) =ᵐ[law μ] (fun _ => y) := by
    filter_upwards [Measure.support_mem_ae (μ := law μ)] with z hz using h hz hy
  refine ⟨y, ?_⟩
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  change law μ = Measure.dirac y
  have k := Measure.map_congr (mβ := inferInstance) hae
  simpa [Measure.map_const] using k

omit he in
theorem support_point (y : Y) : y ∈ (law (point y)).support := by
  rw [law_point, Measure.mem_support_iff_forall]
  intro U hU
  simp [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]

theorem no_active_middle (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support)
    (hne : a ≠ b) {z : Y} (hz : z ∈ (law (blend e a b)).support) (u : X) :
    z ∉ (law (e (point u))).support := by
  intro h
  have k := active_mid e he x ha hb hz u h
  rw [edist_self, eq_comm, add_eq_zero, mul_eq_zero, mul_eq_zero] at k
  exact hne ((edist_eq_zero.mp (k.1.resolve_left half_zero)).symm.trans
    (edist_eq_zero.mp (k.2.resolve_left half_zero)))

theorem split_reverse (x : X) {a b : Y}
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support)
    (hne : a ≠ b) :
    ∃ z : Y, ¬ (law (e.symm (point z))).support.Subsingleton := by
  obtain ⟨z,hz⟩ := (show ∀ᵐ z ∂law (blend e a b), z ∈ (law (blend e a b)).support from
    Measure.support_mem_ae).exists
  refine ⟨z, fun hs => ?_⟩
  obtain ⟨u,hu⟩ := point_of_singleton _ hs
  apply no_active_middle e he x ha hb hne hz u
  rw [← hu, e.apply_symm_apply]
  exact support_point z

theorem recover_of_preserve
    (hp : ∀ x, ∃ y, e (point x) = point y) : Nonempty (X ≃ᵢ Y) := by
  apply restrictToPoints e he hp
  intro y
  apply point_of_singleton
  intro a ha b hb
  by_contra hne
  have hi : ∀ μ ν, wassersteinOne X (e.symm μ) (e.symm ν) = wassersteinOne Y μ ν :=
    fun μ ν => by simpa only [e.apply_symm_apply] using (he (e.symm μ) (e.symm ν)).symm
  obtain ⟨x, hx⟩ := split_reverse e.symm hi y ha hb hne
  obtain ⟨z,hz⟩ := hp x
  apply hx
  rw [Equiv.symm_symm, hz, law_point]
  intro p hp q hq
  have hsub : (Measure.dirac z).support ⊆ {z} :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp [ae_dirac_eq])
  exact (show p = z from hsub hp).trans (show q = z from hsub hq).symm

theorem recover_no_segment [CompleteSpace Y]
    (hY : ∀ r : ℝ, 0 < r → ∀ f : Set.Icc (0 : ℝ) r → Y, ¬ Isometry f) :
    Nonempty (X ≃ᵢ Y) := by
  apply recover_of_preserve e he
  intro x
  apply point_of_singleton
  intro a ha b hb
  by_contra hne
  obtain ⟨f,hf,_⟩ := support_segment e he x ha hb
  exact hY _ (dist_pos.mpr hne) f hf


omit he

def W (μ ν : P1 X) : ℝ := (wassersteinOne X μ ν).toReal
def E (μ : P1 X) (f : X → ℝ) : ℝ := ∫ x, f x ∂law μ
def pair (a b : X) : P1 X := avg (point a) (point b)

theorem cost_finite (μ ν : P1 X) : wassersteinOne X μ ν ≠ ⊤ := by
  obtain ⟨o,_⟩ := μ.property
  have h := (cost_prod μ ν).trans (lintegral_mono (μ := law μ) (fun x => moment_le ν x o))
  rw [lintegral_add_left measurable_edist_left, lintegral_const, measure_univ, mul_one] at h
  have heq : (∫⁻ x, edist x o ∂law μ) = moment μ o := by simp only [moment, edist_comm o]
  rw [heq] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨moment_ne_top _ _, moment_ne_top _ _⟩) h

theorem int_dist (μ : P1 X) (a : X) : Integrable (fun x => dist a x) (law μ) := by
  refine ⟨(show Continuous (fun x => dist a x) by fun_prop).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => dist_nonneg)]
  simp_rw [← edist_dist]
  exact lt_top_iff_ne_top.mpr (moment_ne_top μ a)

theorem E_dist (μ : P1 X) (a : X) : E μ (dist a) = (moment μ a).toReal := by
  unfold E
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (int_dist μ a).aestronglyMeasurable]
  simp only [moment, edist_dist]

theorem E_pair (a b : X) (f : X → ℝ) : E (pair a b) f = (f a + f b) / 2 := by
  change (∫ x, f x ∂(half • Measure.dirac a + half • Measure.dirac b)) = _
  rw [integral_add_measure ((integrable_dirac (f := f) (a := a) (by simp)).smul_measure half_top)
    ((integrable_dirac (f := f) (a := b) (by simp)).smul_measure half_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [half]
  <;> ring

theorem dual (μ ν : P1 X) {f g : X → ℝ} (hf : Integrable f (law μ))
    (hg : Integrable g (law ν))
    (h : ∀ x ∈ (law μ).support, ∀ y ∈ (law ν).support, f x + g y ≤ dist x y) :
    E μ f + E ν g ≤ W μ ν := by
  apply (ENNReal.ofReal_le_iff_le_toReal (cost_finite μ ν)).mp
  unfold wassersteinOne
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun kγ => ?_
  let ξ : Measure (X × X) := γ
  change ξ.map Prod.fst = law μ at hγ
  change ξ.map Prod.snd = law ν at kγ
  have hx : ∀ᵐ z ∂ξ, z.1 ∈ (law μ).support := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [hγ]
    exact Measure.support_mem_ae
  have hy : ∀ᵐ z ∂ξ, z.2 ∈ (law ν).support := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [kγ]
    exact Measure.support_mem_ae
  rw [← hγ] at hf
  rw [← kγ] at hg
  have hi := (hf.comp_aemeasurable measurable_fst.aemeasurable).add
    (hg.comp_aemeasurable measurable_snd.aemeasurable)
  let l : X × X → ℝ := fun z => f z.1 + g z.2
  have heq : E μ f + E ν g = ∫ z, l z ∂ξ := by
    unfold E l
    rw [← hγ, ← kγ, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
      integral_add (show Integrable (fun z => f z.1) ξ from hf.comp_aemeasurable measurable_fst.aemeasurable)
        (show Integrable (fun z => g z.2) ξ from hg.comp_aemeasurable measurable_snd.aemeasurable)]
  rw [heq]
  have hp : Integrable l ξ := hi
  have hpos : Integrable (fun z => max (l z) 0) ξ := hp.sup (integrable_const 0)
  have hlp := integral_mono hp hpos (fun z => le_max_left (l z) 0)
  refine (ENNReal.ofReal_le_ofReal hlp).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hpos (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono_ae
  filter_upwards [hx,hy] with z h₁ h₂
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (max_le (h _ h₁ _ h₂) dist_nonneg)

theorem eq_supp {μ : P1 X} {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable f (law μ)) (hj : Integrable g (law μ))
    (hle : ∀ t ∈ (law μ).support, f t ≤ g t) (hE : E μ g ≤ E μ f)
    {y : X} (hy : y ∈ (law μ).support) : f y = g y := by
  have hpos : 0 ≤ᵐ[law μ] g - f := by
    filter_upwards [Measure.support_mem_ae (μ := law μ)] with x hx using sub_nonneg.mpr (hle x hx)
  have hval : ∫ x, (g - f) x ∂law μ = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hpos)
    simp only [Pi.sub_apply, integral_sub hj hi]
    exact sub_nonpos.mpr hE
  have h := (integral_eq_zero_iff_of_nonneg_ae hpos (hj.sub hi)).mp hval
  have ha : f =ᵐ[law μ] g := h.mono fun t ht => (sub_eq_zero.mp ht).symm
  exact Measure.support_subset_of_isClosed (isClosed_eq hf hg) ha hy

theorem pair_cost (c a b : X) : W (pair c a) (pair c b) ≤ dist a b / 2 := by
  have h := cost_avg_both (point c) (point a) (point c) (point b)
  rw [cost_self, mul_zero, zero_add, point_point] at h
  exact (ENNReal.toReal_mono (fin_half_dist a b) h).trans_eq (half_dist a b)

def midway (e : P1 X ≃ P1 Y) (p q : P1 Y) :=
  e (avg (e.symm p) (e.symm q))

def corner (e : P1 X ≃ P1 Y) (c a b : Y) :=
  midway e (pair c a) (pair c b)

theorem pair_comm (a b : X) : pair a b = pair b a := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  exact add_comm _ _

theorem avg_comm (a b : P1 X) : avg a b = avg b a := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  exact add_comm _ _

theorem cost_refl (x : P1 X) : W x x = 0 := by simp [W, cost_self]
theorem cost_nonneg (x y : P1 X) : 0 ≤ W x y := ENNReal.toReal_nonneg

include he

theorem midway_lip (p q r s : P1 Y) :
    W (midway e p q) (midway e r s) ≤ (W p r + W q s) / 2 := by
  unfold W midway
  rw [he]
  have h := cost_avg_both (e.symm p) (e.symm q) (e.symm r) (e.symm s)
  rw [← he (e.symm p) (e.symm r), ← he (e.symm q) (e.symm s)] at h
  simp only [Equiv.apply_symm_apply] at h
  have hn₁ := ENNReal.mul_ne_top half_top (cost_finite p r)
  have hn₂ := ENNReal.mul_ne_top half_top (cost_finite q s)
  apply (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hn₁, hn₂⟩) h).trans_eq
  rw [ENNReal.toReal_add hn₁ hn₂, ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num [half]
  <;> ring

omit he in
theorem mid_self (p : P1 Y) : midway e p p = p := by
  have ha (q : P1 X) : avg q q = q := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    change half • (q.val : Measure X) + half • (q.val : Measure X) = (q.val : Measure X)
    rw [← add_smul, halves, one_smul]
  rw [midway, ha, e.apply_symm_apply]

theorem corner_one (c a b : Y) :
    W (pair c a) (corner e c a b) ≤ dist a b / 4 := by
  have h := midway_lip e he (pair c a) (pair c a) (pair c a) (pair c b)
  rw [mid_self, cost_refl] at h
  unfold corner
  linarith [pair_cost c a b]

theorem corner_two (c a b : Y) :
    W (corner e c a b) (pair c b) ≤ dist a b / 4 := by
  have h := midway_lip e he (pair c a) (pair c b) (pair c b) (pair c b)
  rw [mid_self, cost_refl] at h
  unfold corner
  linarith [pair_cost c a b]


omit he

theorem W_point (x : X) (μ : P1 X) : W (point x) μ = E μ (dist x) := by
  rw [W, point_cost, E_dist]

theorem W_pt (μ : P1 X) (x : X) : W μ (point x) = E μ (dist x) := by
  rw [W, cost_point, E_dist]

theorem W_diff (μ ν : P1 X) (a : X) :
    E ν (dist a) - E μ (dist a) ≤ W μ ν := by
  have h := dual μ ν (int_dist μ a).neg (int_dist ν a) (fun x _ y _ => by
    simp only [Pi.neg_apply]
    linarith [dist_triangle a x y])
  simpa only [E, Pi.neg_apply, integral_neg, sub_eq_neg_add] using h

theorem W_diff' (μ ν : P1 X) (a : X) :
    E μ (dist a) - E ν (dist a) ≤ W μ ν := by
  have h := dual μ ν (int_dist μ a) (int_dist ν a).neg (fun x _ y _ => by
    simp only [Pi.neg_apply]
    linarith [dist_triangle a y x, dist_comm x y])
  simpa only [E, Pi.neg_apply, integral_neg, sub_eq_add_neg] using h

theorem int_pair (a b : X) (f : X → ℝ) : Integrable f (law (pair a b)) := by
  exact ((integrable_dirac (f := f) (a := a) (by simp)).smul_measure half_top).add_measure
    ((integrable_dirac (f := f) (a := b) (by simp)).smul_measure half_top)

theorem pair_supp {a b t : X} (ht : t ∈ (law (pair a b)).support) : t = a ∨ t = b := by
  have h : ∀ᵐ z ∂law (pair a b), z ∈ ({a,b} : Set X) := by
    change ∀ᵐ z ∂(half • Measure.dirac a + half • Measure.dirac b), z ∈ ({a,b} : Set X)
    rw [ae_iff]
    simp [Measure.add_apply, Measure.smul_apply]
  exact Measure.support_subset_of_isClosed ((Set.finite_singleton b).insert a).isClosed h ht

def flag (c a b : X) (y : X) : ℝ :=
  (dist a y + dist b y - dist a b) / (dist a c + dist b c - dist a b)

theorem flag_cont (c a b : X) : Continuous (flag c a b) := by unfold flag; fun_prop
theorem flag_int (μ : P1 X) (c a b : X) : Integrable (flag c a b) (law μ) := by
  exact (((int_dist μ a).add (int_dist μ b)).sub (integrable_const _)).div_const _

include he

theorem corner_mom (c a b : Y) :
    E (corner e c a b) (dist a) = dist a c / 2 + dist a b / 4 ∧
    E (corner e c a b) (dist b) = dist b c / 2 + dist a b / 4 := by
  have h₁ := corner_one e he c a b
  have h₂ := corner_two e he c a b
  have h₃ := W_diff (pair c a) (corner e c a b) a
  have h₄ := W_diff (corner e c a b) (pair c b) a
  have h₅ := W_diff' (pair c a) (corner e c a b) b
  have h₆ := W_diff' (corner e c a b) (pair c b) b
  simp only [E_pair, dist_self, dist_comm b a] at h₃ h₄ h₅ h₆
  constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem corner_cones (c a b : Y) (k : ℝ) {w : Y}
    (hw : w ∈ (law (corner e c a b)).support)
    (hk₁ : dist a b - dist b c ≤ k) (hk₂ : k ≤ dist a c) :
    max (dist a b - dist b w) (k - dist c w) =
      min (dist a w) (k + dist c w) := by
  let N := corner e c a b
  let l := fun t => max (dist a b - dist b t) (k - dist c t)
  let u := fun t => min (dist a t) (k + dist c t)
  have hl : Integrable l (law N) :=
    ((integrable_const _).sub (int_dist _ b)).sup ((integrable_const _).sub (int_dist _ c))
  have hu : Integrable u (law N) :=
    (int_dist _ a).inf ((integrable_const _).add (int_dist _ c))
  have hle (t : Y) (_ : t ∈ (law N).support) : l t ≤ u t := by
    unfold l u
    apply max_le <;> apply le_min <;>
      linarith [dist_triangle a t b, dist_triangle a t c, dist_triangle b t c,
        dist_comm t b, dist_comm t c, dist_nonneg (x := c) (y := t)]
  classical
  let F := fun t => if t = c then k else (0 : ℝ)
  let G := fun t => if t = c then k else dist a b
  have hF := dual (pair c a) N (int_pair c a (-F)) hu (by
    intro x hx y _
    simp only [Pi.neg_apply, F, u]
    rcases pair_supp hx with rfl|rfl
    · rw [if_pos rfl]
      linarith [min_le_right (dist a y) (k + dist x y)]
    · split
      · next h =>
          subst c
          linarith [min_le_right (dist x y) (k + dist x y)]
      · linarith [min_le_left (dist x y) (k + dist c y)])
  have hG := dual N (pair c b) hl.neg (int_pair c b G) (by
    intro y _ x hx
    simp only [Pi.neg_apply, G, l]
    rcases pair_supp hx with rfl|rfl
    · rw [if_pos rfl]
      linarith [le_max_right (dist a b - dist b y) (k - dist x y), dist_comm x y]
    · split
      · next h =>
          subst c
          linarith [le_max_right (dist a x - dist x y) (k - dist x y), dist_comm x y]
      · linarith [le_max_left (dist a x - dist x y) (k - dist c y), dist_comm x y])
  have hFa : F a = 0 := by
    unfold F
    split
    · next h => subst c; linarith [dist_self a, dist_comm b a]
    · rfl
  have hGb : G b = dist a b := by
    unfold G
    split
    · next h => subst c; linarith [dist_self b]
    · rfl
  have hFc : F c = k := if_pos rfl
  have hGc : G c = k := if_pos rfl
  rw [E_pair, Pi.neg_apply, Pi.neg_apply, hFc, hFa] at hF
  have hn : E N (-l) = - E N l := by simp only [E, Pi.neg_apply, integral_neg]
  rw [hn, E_pair, hGc, hGb] at hG
  apply eq_supp (f := l) (g := u) (by unfold l; fun_prop) (by unfold u; fun_prop) hl hu hle _ hw
  have h₁ : W (pair c a) N ≤ dist a b / 4 := corner_one e he c a b
  have h₂ : W N (pair c b) ≤ dist a b / 4 := corner_two e he c a b
  linarith

theorem corner_supp (c a b : Y) (h : dist a b < dist a c + dist b c) {w : Y}
    (hw : w ∈ (law (corner e c a b)).support) :
    w = c ∨ dist a w + dist b w = dist a b := by
  have h₁ := corner_cones e he c a b (dist a c) hw (by linarith) le_rfl
  have h₂ := corner_cones e he c a b (dist a b - dist b c) hw le_rfl (by linarith)
  by_cases hh : w = c
  · exact Or.inl hh
  right
  have hp := dist_pos.mpr (Ne.symm hh)
  have aux (k : ℝ) (heq : max (dist a b - dist b w) (k - dist c w) =
      min (dist a w) (k + dist c w)) :
      dist a w + dist b w = dist a b ∨ k = dist a w + dist c w ∨
      k = dist a b - dist b w - dist c w := by
    simp only [max_def, min_def] at heq
    split_ifs at heq <;> first | left; linarith | right; left; linarith | right; right; linarith
  have h₃ := corner_cones e he c a b ((dist a c + dist a b - dist b c)/2) hw
    (by linarith) (by linarith)
  by_contra hn
  rcases (aux _ h₁).resolve_left hn with h1|h1 <;>
    rcases (aux _ h₂).resolve_left hn with h2|h2 <;>
    rcases (aux _ h₃).resolve_left hn with h3|h3 <;> linarith

theorem corner_flag (c a b : Y) (h : dist a b < dist a c + dist b c) :
    E (corner e c a b) (flag c a b) = 1/2 := by
  let μ := corner e c a b
  obtain ⟨h₁,h₂⟩ := corner_mom e he c a b
  unfold E at *
  unfold flag
  rw [integral_div, integral_sub (show Integrable (fun y => dist a y + dist b y) (law μ) from (int_dist μ a).add (int_dist μ b)) (integrable_const _),
    integral_add (int_dist μ a) (int_dist μ b), integral_const, probReal_univ, one_smul]
  apply (div_eq_iff (by linarith : dist a c + dist b c - dist a b ≠ 0)).mpr
  linarith


omit he

theorem flag_self {a b c : X} (h : dist a b < dist a c + dist b c) :
    flag c a b c = 1 := div_self (sub_ne_zero.mpr h.ne')

theorem flag_off {a b c y : X} (h : dist a y + dist b y = dist a b) :
    flag c a b y = 0 := by simp [flag, h]

theorem E_mul (μ : P1 X) (r : ℝ) (f : X → ℝ) :
    E μ (fun y => r * f y) = r * E μ f := integral_const_mul _ _

theorem E_add {μ : P1 X} {f g : X → ℝ} (hf : Integrable f (law μ)) (hg : Integrable g (law μ)) :
    E μ (fun y => f y + g y) = E μ f + E μ g := integral_add hf hg

theorem E_const (μ : P1 X) (r : ℝ) : E μ (fun _ => r) = r := by
  simp [E]

theorem E_mono {μ : P1 X} {f g : X → ℝ} (hf : Integrable f (law μ)) (hg : Integrable g (law μ))
    (hle : ∀ y ∈ (law μ).support, f y ≤ g y) : E μ f ≤ E μ g := by
  apply integral_mono_ae hf hg
  filter_upwards [Measure.support_mem_ae (μ := law μ)] with y hy using hle y hy

include he

theorem corner_close (c a b : Y) :
    W (corner e c a b) (blend e a b) ≤ (dist c a + dist c b)/4 := by
  have h := midway_lip e he (pair c a) (pair c b) (point a) (point b)
  rw [W_pt, W_pt, E_pair, E_pair, dist_self, dist_self, dist_comm a c, dist_comm b c] at h
  exact h.trans_eq (by ring)

theorem corner_cross (c a b : Y) :
    W (corner e c a b) (corner e b a c) ≤ dist c b / 4 := by
  unfold corner
  rw [pair_comm c a, pair_comm b a, pair_comm b c]
  have h := midway_lip e he (pair a c) (pair c b) (pair a b) (pair c b)
  rw [cost_refl] at h
  linarith [pair_cost a c b]

set_option maxHeartbeats 600000 in
theorem corner_detail (x : X) {a b : Y} (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) (u : X) {c : Y}
    (hc : c ∈ (law (e (point u))).support)
    (h : dist a b < dist a c + dist b c) {y : Y}
    (hy : y ∈ (law (corner e c a b)).support) (hne : y ≠ c) :
    dist c y = (dist c a + dist c b)/2 ∧ dist b y = dist a b / 2 := by
  let N := corner e c a b
  let K := (dist c a + dist c b)/2
  let F := fun y => K * flag c a b y
  have hF : Integrable F (law N) := (flag_int _ _ _ _).const_mul _
  have hFc : Continuous F := continuous_const.mul (flag_cont _ _ _)
  have hFc' : F c = K := by simp [F, flag_self h]
  have hFy : F y = 0 := by
    have h' := (corner_supp e he _ _ _ h hy).resolve_left hne
    simp [F, flag_off h']
  have hval : E N F = (dist c a + dist c b)/4 := by
    unfold F N K
    rw [E_mul, corner_flag e he _ _ _ h]
    ring
  have aux (q : Y) (r : ℝ)
      (hqr : ∀ z ∈ (law (blend e a b)).support, dist q z = r) : dist q y = r := by
    let G := fun t => max (F t) |dist q t - r|
    have hG : Integrable G (law N) := hF.sup (((int_dist N q).sub (integrable_const r)).abs)
    have hGc : Continuous G := by unfold G; fun_prop
    have htest (t : Y) (ht : t ∈ (law N).support) (z : Y)
        (hz : z ∈ (law (blend e a b)).support) : G t + 0 ≤ dist t z := by
      rw [add_zero]
      apply max_le
      · rcases corner_supp e he c a b h ht with ht'|ht'
        · rw [ht', hFc']
          have hh := congrArg ENNReal.toReal (active_mid e he x ha hb hz u hc)
          rw [← dist_edist, half_sum_dist] at hh
          exact hh.ge
        · simp only [F, flag_off ht', mul_zero]
          exact dist_nonneg
      · rw [← hqr z hz]
        simpa only [dist_comm t q, dist_comm z q] using abs_dist_sub_le t z q
    have hdual := dual N (blend e a b) hG (integrable_const 0) htest
    rw [E_const, add_zero] at hdual
    have hle : E N G ≤ E N F := hdual.trans ((corner_close e he c a b).trans_eq hval.symm)
    have heq := eq_supp hFc hGc hF hG (fun _ _ => le_max_left _ _) hle hy
    have h0 : |dist q y - r| ≤ 0 := (le_max_right _ _).trans (heq.ge.trans_eq hFy)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  constructor
  · apply aux c
    intro z hz
    have hh := congrArg ENNReal.toReal (active_mid e he x ha hb hz u hc)
    rw [← dist_edist, half_sum_dist] at hh
    exact hh
  · apply aux b
    intro z hz
    rw [dist_comm b z]
    exact (subsegment_mid e he x ha hb a b (by simp) hz).2

theorem corner_center (c a b : Y) :
    E (corner e c a b) (dist c) ≤ (dist c a + dist c b)/4 := by
  have h := midway_lip e he (point c) (point c) (pair c a) (pair c b)
  rw [mid_self, W_point, W_point, W_point, E_pair, E_pair, dist_self] at h
  exact h.trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem triangle_obstruction {a b c : Y}
    (h : dist a b < dist a c + dist b c)
    (h' : dist a c < dist a b + dist c b)
    (K : ℝ) (hK : 0 < K) (hgap : 0 < dist a b / 2 - (dist c b - K))
    (hgeom : ∀ r ∈ (law (corner e c a b)).support, r ≠ c →
      K ≤ dist c r ∧ dist b r = dist a b / 2) : False := by
  let N := corner e c a b
  let P := corner e b a c
  have hB : 0 < dist c b := by
    by_contra! hn
    linarith [dist_triangle a c b, dist_comm b c]
  let ε := min 1 ((dist a b / 2 - (dist c b - K)) / K)
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hgap hK)
  have hε' : ε ≤ 1 := min_le_left _ _
  have hsmall : ε * K ≤ dist a b / 2 - (dist c b - K) :=
    (le_div_iff₀ hK).mp (min_le_right _ _)
  let f := fun t => (-(1-ε)) * dist c t
  let g := fun t => (1-ε) * dist c t + (ε * dist c b) * flag b a c t
  have hf : Integrable f (law N) := (int_dist N c).const_mul _
  have hg : Integrable g (law P) :=
    ((int_dist P c).const_mul _).add ((flag_int P b a c).const_mul _)
  have htest (r : Y) (hr : r ∈ (law N).support) (s : Y) (hs : s ∈ (law P).support) :
      f r + g s ≤ dist r s := by
    unfold f g
    rcases corner_supp e he b a c h' hs with hsb | hsb
    · rw [hsb, flag_self h']
      by_cases hr' : r = c
      · rw [hr', dist_self]; linarith
      obtain ⟨h₁,h₂⟩ := hgeom r hr hr'
      rw [dist_comm r b, h₂]
      linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hε')]
    · rw [flag_off hsb]
      have hk := mul_le_mul_of_nonneg_left (dist_triangle c r s) (sub_nonneg.mpr hε')
      nlinarith [dist_nonneg (x := r) (y := s)]
  have hd := dual N P hf hg htest
  have hval : E P g = (1-ε) * E P (dist c) + (ε * dist c b) * (1/2) := by
    unfold g
    rw [E_add (show Integrable (fun t => (1-ε) * dist c t) (law P) from
      (int_dist P c).const_mul _) (show Integrable (fun t => (ε * dist c b) * flag b a c t) (law P)
        from (flag_int P b a c).const_mul _), E_mul, E_mul, corner_flag e he _ _ _ h']
  have hval' : E N f = (-(1-ε)) * E N (dist c) := E_mul _ _ _
  rw [hval, hval'] at hd
  have hp : E P (dist c) = dist c b / 2 + dist a c / 4 := (corner_mom e he b a c).2
  have hn : E N (dist c) ≤ (dist c a + dist c b) / 4 := corner_center e he c a b
  have hw : W N P ≤ dist c b / 4 := corner_cross e he c a b
  rw [hp] at hd
  rw [dist_comm c a] at hn
  linarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hε'), mul_pos hε hB]

theorem corner_move (a b c r : Y) :
    W (corner e r a b) (corner e c a b) ≤ dist r c / 2 := by
  unfold corner
  rw [pair_comm r a, pair_comm r b, pair_comm c a, pair_comm c b]
  exact (midway_lip e he _ _ _ _).trans (by linarith [pair_cost a r c, pair_cost b r c])

theorem exterior_witness (x : X) {a b : Y} (hne : a ≠ b)
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support)
    {c : Y} (h : dist a b < dist a c + dist b c)
    (hext : dist a c = dist a b + dist c b) :
    ∃ r : Y, dist a r - dist b r = dist a b / 2 ∧
      dist a b < dist a r + dist b r ∧ dist r c < dist b c + dist a b / 4 := by
  obtain ⟨d,hd⟩ := (show ∀ᵐ t ∂law (blend e a b), t ∈ (law (blend e a b)).support from
    Measure.support_mem_ae).exists
  have hd' := (subsegment_mid e he x ha hb a b (by simp) hd)
  let m := blend e c d
  have hc : dist c d = dist c b + dist a b / 2 := by
    have hu := universal_mid e he x ha hb hd c
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin_half_dist _ _,fin_half_dist _ _⟩) hu
    rw [← dist_edist, half_sum_dist] at hle
    linarith [dist_triangle a d c, dist_comm d c, dist_comm c a, hd'.1]
  have hm : E m (dist b) = (dist b c + dist b d) / 2 := by
    rw [E_dist, affine_at e he x hb, half_sum_dist]
  have hex : ∃ r ∈ (law m).support, dist a b / 4 < dist b r := by
    by_contra! hn
    have hk := E_mono (int_dist m b) (integrable_const (dist a b / 4)) hn
    rw [E_const] at hk
    change E m (dist b) ≤ _ at hk
    linarith [hd'.2, dist_comm b d, dist_comm c b]
  obtain ⟨r,hr,hr'⟩ := hex
  have h₁ := cross_real e he x c d ha hb hr
  have h₂ := cross_real e he x c d hb ha hr
  rw [affine_at e he x ha, affine_at e he x hb, half_sum_dist, half_sum_dist] at h₁ h₂
  have h₃ : dist a r - dist b r = dist a b / 2 := by
    linarith [hd'.1, hd'.2, dist_comm b d, dist_comm c b]
  have h₄ := blend_equidist e he c d hr
  exact ⟨r,h₃, by linarith, by linarith [dist_triangle a d r, hd'.1, dist_comm d r, dist_comm r c, dist_comm c b]⟩

set_option maxHeartbeats 1200000 in
theorem exterior_impossible (x : X) {a b : Y} (hne : a ≠ b)
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) (u : X) {c : Y}
    (hc : c ∈ (law (e (point u))).support)
    (h : dist a b < dist a c + dist b c)
    (hext : dist a c = dist a b + dist c b) : False := by
  obtain ⟨r,hp,hout,hnear⟩ := exterior_witness e he x hne ha hb h hext
  let D := dist a b
  let N := corner e r a b
  let M := corner e c a b
  let L := dist r c - D / 4
  let ε := dist b c - L
  have hε : 0 < ε := by unfold ε L D; linarith
  let F := fun t => D / 4 * flag r a b t
  let G := fun t => L * flag c a b t
  let U := fun t => max (F t) (min (min ε (D/4)) |dist b t - D / 2|)
  have hf : Integrable F (law N) := (flag_int _ _ _ _).const_mul _
  have hg : Integrable G (law M) := (flag_int _ _ _ _).const_mul _
  have hu : Integrable U (law N) :=
    hf.sup ((integrable_const (min ε (D/4))).inf ((int_dist _ b).sub (integrable_const (D/2))).abs)
  have hfc : Continuous F := continuous_const.mul (flag_cont _ _ _)
  have huc : Continuous U := by unfold U; fun_prop
  have htest (t : Y) (ht : t ∈ (law N).support) (s : Y) (hs : s ∈ (law M).support) :
      U t + G s ≤ dist t s := by
    have hD := dist_pos.mpr hne
    have hF : F r = D / 4 := by simp [F, flag_self hout]
    have hG : G c = L := by simp [G, flag_self h]
    have hUr : U r = D / 4 := by
      unfold U
      rw [hF, max_eq_left]
      exact (min_le_left _ _).trans (min_le_right _ _)
    rcases corner_supp e he r a b hout ht with ht'|ht'
    · subst t
      rw [hUr]
      rcases corner_supp e he c a b h hs with hs'|hs'
      · rw [hs', hG]
        unfold L
        linarith
      · have hds := (corner_detail e he x ha hb u hc h hs (by
          intro hh; subst s; linarith)).2
        have h := dist_triangle a s r
        have h' := dist_triangle b r s
        simp only [G, flag_off hs', mul_zero, add_zero]
        unfold D
        linarith [dist_comm s r]
    · have hf0 : F t = 0 := by simp [F, flag_off ht']
      unfold U
      rw [hf0]
      rcases corner_supp e he c a b h hs with hs'|hs'
      · rw [hs', hG]
        have hk : max 0 (min (min ε (D/4)) |dist b t - D/2|) ≤ ε := max_le hε.le ((min_le_left _ _).trans (min_le_left _ _))
        have hL : ε + L = dist b c := sub_add_cancel _ _
        linarith [dist_triangle a t c, dist_comm b c, dist_nonneg (x := b) (y := t)]
      · have hds := (corner_detail e he x ha hb u hc h hs (by
          intro hh; subst s; linarith)).2
        simp only [G, flag_off hs', mul_zero, add_zero]
        apply max_le dist_nonneg
        apply min_le_of_right_le
        unfold D
        rw [← hds]
        simpa only [dist_comm t b, dist_comm s b] using abs_dist_sub_le t s b
  have hdual := dual N M hu hg htest
  have hbound : E N U ≤ E N F := by
    have hG : E M G = L * (1/2) := by
      unfold G M
      rw [E_mul, corner_flag e he _ _ _ h]
    have hF : E N F = D/4 * (1/2) := by
      unfold F N
      rw [E_mul, corner_flag e he _ _ _ hout]
    have hk : W N M ≤ dist r c / 2 := corner_move e he a b c r
    have hL : L = dist r c - D / 4 := rfl
    linarith
  apply triangle_obstruction e he hout (by linarith [dist_comm r b, dist_pos.mpr hne])
    (dist a r - D/2) (by unfold D; linarith [dist_pos.mpr hne])
    (by unfold D; linarith [dist_comm r b, dist_pos.mpr hne])
  intro t ht hne'
  have heq := eq_supp hfc huc hf hu (fun _ _ => le_max_left _ _) hbound ht
  have hf0 : F t = 0 := by simp [F, flag_off ((corner_supp e he _ _ _ hout ht).resolve_left hne')]
  have hd : dist b t = D / 2 := by
    have hl : min (min ε (D/4)) |dist b t - D/2| ≤ 0 := (le_max_right _ _).trans (heq.ge.trans_eq hf0)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((min_le_iff.mp hl).resolve_left (not_le.mpr (lt_min hε (by unfold D; linarith [dist_pos.mpr hne])))))
  have ht' := (corner_supp e he _ _ _ hout ht).resolve_left hne'
  unfold D at *
  exact ⟨by linarith [dist_triangle a t r, dist_comm t r], hd⟩

theorem encloses (x : X) {a b : Y} (hne : a ≠ b)
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) (u : X) {c : Y}
    (hc : c ∈ (law (e (point u))).support) :
    dist a c + dist b c = dist a b := by
  have h₁ := dist_triangle a c b
  rw [dist_comm c b] at h₁
  by_contra hbad
  have h := lt_of_le_of_ne h₁ (Ne.symm hbad)
  by_cases h' : dist a c < dist a b + dist c b
  · by_cases h'' : dist b c < dist a b + dist c a
    · apply triangle_obstruction e he h h' ((dist c a + dist c b) / 2)
        (by linarith [dist_comm a c, dist_comm b c, dist_pos.mpr hne]) (by linarith [dist_comm b c])
      intro r hr hn
      obtain ⟨k,l⟩ := corner_detail e he x ha hb u hc h hr hn
      exact ⟨k.ge,l⟩
    · apply exterior_impossible e he x hne.symm hb ha u hc
      · linarith [dist_comm b a]
      · linarith [dist_triangle b a c, dist_comm b a, dist_comm a c]
  · apply exterior_impossible e he x hne ha hb u hc h
    linarith [dist_triangle a b c, dist_comm c b]

theorem binary (x : X) {a b : Y} (hne : a ≠ b)
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) :
    ∀ y ∈ (law (e (point x))).support, y = a ∨ y = b := by
  intro y hy
  by_cases h : y = a
  · exact Or.inl h
  have h₁ := encloses e he x hne ha hb x hy
  have h₂ := encloses e he x (Ne.symm h) ha hy x hb
  right
  exact dist_eq_zero.mp (by linarith [dist_comm y b])


omit he

theorem W_eq_of_cost {e : P1 X ≃ P1 Y}
    (he : ∀ μ ν, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν)
    (μ ν : P1 X) : W (e μ) (e ν) = W μ ν := congrArg ENNReal.toReal (he μ ν)

theorem inv_cost {e : P1 X ≃ P1 Y}
    (he : ∀ μ ν, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν)
    (μ ν : P1 Y) : wassersteinOne X (e.symm μ) (e.symm ν) = wassersteinOne Y μ ν := by
  simpa only [e.apply_symm_apply] using (he (e.symm μ) (e.symm ν)).symm

theorem dirac_of_zero {μ : P1 X} {a : X} (h : E μ (dist a) = 0) : μ = point a := by
  have hmem : ∀ y ∈ (law μ).support, y = a := by
    intro y hy
    have hz : (0 : ℝ) = dist a y := eq_supp continuous_const (by fun_prop)
      (integrable_const 0) (int_dist μ a) (fun _ _ => dist_nonneg)
      (by rw [E_const]; exact h.le) hy
    exact (dist_eq_zero.mp hz.symm).symm
  obtain ⟨x,hx⟩ := point_of_singleton μ (fun y hy z hz => (hmem y hy).trans (hmem z hz).symm)
  have heq : x = a := hmem x (by rw [hx]; exact support_point x)
  rw [hx, heq]

theorem support_of_point {a t : X} (h : t ∈ (law (point a)).support) : t = a := by
  rw [law_point] at h
  have hsub : (Measure.dirac a).support ⊆ {a} :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp [ae_dirac_eq])
  exact hsub h

theorem E_nonneg (μ : P1 X) (a : X) : 0 ≤ E μ (dist a) :=
  integral_nonneg (fun _ => dist_nonneg)

theorem cross_mom (e : P1 X ≃ P1 Y)
    (he : ∀ μ ν, wassersteinOne Y (e μ) (e ν) = wassersteinOne X μ ν)
    (x : X) (a : Y) :
    E (e.symm (point a)) (dist x) = E (e (point x)) (dist a) := by
  rw [← W_point, ← W_eq_of_cost he, e.apply_symm_apply, W_pt]

theorem point_W (x y : X) : W (point x) (point y) = dist x y := by
  rw [W, point_point, ← dist_edist]

theorem E_on_supp {μ : P1 X} {f : X → ℝ} {k : ℝ}
    (h : ∀ y ∈ (law μ).support, f y = k) : E μ f = k := by
  have hh : f =ᵐ[law μ] (fun _ => k) := by
    filter_upwards [Measure.support_mem_ae (μ := law μ)] with t ht using h t ht
  exact (integral_congr_ae hh).trans (E_const μ k)

theorem real_prod_bound (μ ν : P1 X) {D : ℝ}
    (h : ∀ y ∈ (law μ).support, E ν (dist y) ≤ D) :
    W μ ν ≤ D := by
  obtain ⟨t,ht⟩ := (show ∀ᵐ t ∂law μ, t ∈ (law μ).support from Measure.support_mem_ae).exists
  have hD := (E_nonneg ν t).trans (h t ht)
  have hh : moment ν ≤ᵐ[law μ] fun _ => ENNReal.ofReal D := by
    filter_upwards [Measure.support_mem_ae (μ := law μ)] with y hy
    have k := h y hy
    rw [E_dist] at k
    simpa only [ENNReal.ofReal_toReal (moment_ne_top _ _)] using ENNReal.ofReal_le_ofReal k
  have hk := (cost_prod μ ν).trans (lintegral_mono_ae hh)
  rw [lintegral_const, measure_univ, mul_one] at hk
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq (ENNReal.toReal_ofReal hD)

theorem point_of_saturated (μ ν : P1 X) (D : ℝ)
    (hd : W μ ν = D) (hs : ∀ t, E μ (dist t) + E ν (dist t) = D) :
    ∃ t, μ = point t := by
  have hm : ∀ t, moment ν t ≤ ENNReal.ofReal D := by
    intro t
    have h' : E ν (dist t) ≤ D := by linarith [hs t,E_nonneg μ t]
    rw [E_dist] at h'
    simpa only [ENNReal.ofReal_toReal (moment_ne_top _ _)] using ENNReal.ofReal_le_ofReal h'
  have hle : moment ν ≤ᵐ[law μ] (fun _ => ENNReal.ofReal D) :=
    Filter.Eventually.of_forall hm
  have hk : (∫⁻ t, moment ν t ∂law μ) ≤ ENNReal.ofReal D := by
    simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae hle
  have hval : ENNReal.ofReal D = wassersteinOne X μ ν := by
    rw [← hd, W, ENNReal.ofReal_toReal (cost_finite _ _)]
  have hae : moment ν =ᵐ[law μ] (fun _ => ENNReal.ofReal D) := by
    apply ae_eq_of_ae_le_of_lintegral_le hle (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
      measurable_const.aemeasurable
    rw [lintegral_const, measure_univ, mul_one, hval]
    exact cost_prod _ _
  obtain ⟨t,ht⟩ := hae.exists
  have hE : E ν (dist t) = D := by
    rw [E_dist, ht, ENNReal.toReal_ofReal (hd ▸ cost_nonneg μ ν)]
  exact ⟨t, dirac_of_zero (by linarith [hs t])⟩

include he

theorem active_point (x : X) {a : Y} (ha : a ∈ (law (e (point x))).support) :
    ∃ t : X, e (point t) = point a := by
  by_cases h : (law (e (point x))).support.Subsingleton
  · obtain ⟨t,ht⟩ := point_of_singleton _ h
    rw [ht] at ha
    exact ⟨x,by rw [ht, support_of_point ha]⟩
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ (law (e (point x))).support, a ≠ b := by
    by_contra! hn
    exact h (fun y hy z hz => (hn y hy).symm.trans (hn z hz))
  have hd : W (e.symm (point a)) (e.symm (point b)) = dist a b := by
    rw [W_eq_of_cost (inv_cost he), point_W]
  have hs (t : X) :
      E (e.symm (point a)) (dist t) + E (e.symm (point b)) (dist t) = dist a b := by
    rw [cross_mom e he t a, cross_mom e he t b, ← E_add (int_dist _ a) (int_dist _ b)]
    exact E_on_supp (fun _ hy => encloses e he x hne ha hb t hy)
  obtain ⟨t,ht⟩ := point_of_saturated _ _ _ hd hs
  exact ⟨t, by rw [← ht, e.apply_symm_apply]⟩

theorem enclosed_all (x : X) {a b : Y} (hne : a ≠ b)
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) (y : Y) :
    dist a y + dist b y = dist a b := by
  obtain ⟨p,hp⟩ := active_point e he x ha
  obtain ⟨q,hq⟩ := active_point e he x hb
  have h₁ : e.symm (point a) = point p := by rw [← hp, e.symm_apply_apply]
  have h₂ : e.symm (point b) = point q := by rw [← hq, e.symm_apply_apply]
  have hs (t : X) : dist p t + dist q t = dist a b := by
    have h : E (e (point t)) (dist a) + E (e (point t)) (dist b) = dist a b := by
      rw [← E_add (int_dist _ a) (int_dist _ b)]
      exact E_on_supp (fun _ hy => encloses e he x hne ha hb t hy)
    rw [← cross_mom e he, ← cross_mom e he, h₁, h₂, ← W_pt, ← W_pt, point_W, point_W] at h
    exact h
  rw [← point_W a y, ← point_W b y, ← W_eq_of_cost (inv_cost he), ← W_eq_of_cost (inv_cost he)
    (point b) (point y), h₁,h₂,W_point, W_point, ← E_add (int_dist _ p) (int_dist _ q)]
  exact E_on_supp (fun t _ => hs t)


omit he

theorem diameter_of_enclosed {a b : X} (h : ∀ y, dist a y + dist b y = dist a b)
    (r s : X) : dist r s ≤ dist a b := by
  linarith [h r,h s,dist_triangle r a s,dist_triangle r b s,dist_comm a r,dist_comm b r]

theorem supp_between {μ : P1 X} {p q : X}
    (h : E μ (dist p) + E μ (dist q) = dist p q) {r : X} (hr : r ∈ (law μ).support) :
    dist p r + dist q r = dist p q := by
  let f := fun t => dist p t + dist q t
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Integrable f (law μ) := (int_dist μ p).add (int_dist μ q)
  have heq : E μ f = dist p q := by
    unfold f
    rw [E_add (int_dist _ p) (int_dist _ q)]
    exact h
  have hle (t : X) (_ : t ∈ (law μ).support) : dist p q ≤ f t := by
    simpa only [f, dist_comm t q] using dist_triangle p t q
  exact (eq_supp continuous_const hf (integrable_const _) hi hle
    (by rw [E_const, heq]) hr).symm

theorem between_diam {p q r s : X} (hr : dist p r + dist q r = dist p q)
    (hs : dist p s + dist q s = dist p q) : dist r s ≤ dist p q := by
  linarith [dist_triangle r p s, dist_triangle r q s, dist_comm p r, dist_comm q r]

include he

theorem paired_dist {p q : X} {a b : Y}
    (hp : e (point p) = point a) (hq : e (point q) = point b) :
    dist p q = dist a b := by
  rw [← point_W p q, ← W_eq_of_cost he, hp, hq, point_W]

theorem short_segment_point (x : X) {a b : Y} (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) (u : X) {c : Y}
    (hc : c ∈ (law (e (point u))).support) (hshort : dist a c < dist a b)
    {w : Y} (hw : dist a w + dist c w = dist a c) :
    ∃ v : X, e (point v) = point w := by
  obtain ⟨p,hp⟩ := active_point e he x ha
  obtain ⟨q,hq⟩ := active_point e he u hc
  obtain ⟨s,hs⟩ := active_point e he x hb
  have hac := paired_dist e he hp hq
  have hab := paired_dist e he hp hs
  let μ := e.symm (point w)
  have hmid : E μ (dist p) + E μ (dist q) = dist p q := by
    rw [← W_point, ← W_point, ← W_eq_of_cost he (point p) μ, ← W_eq_of_cost he (point q) μ,
      hp, hq, hac]
    unfold μ
    rw [e.apply_symm_apply, point_W, point_W]
    exact hw
  have hsing : (law μ).support.Subsingleton := by
    intro r hr t ht
    by_contra hne
    have hen := enclosed_all e.symm (inv_cost he) w hne hr ht
    have hle := diameter_of_enclosed hen p s
    have hlt := between_diam (supp_between hmid hr) (supp_between hmid ht)
    linarith
  obtain ⟨v,hv⟩ := point_of_singleton μ hsing
  exact ⟨v,by rw [← hv]; exact e.apply_symm_apply _⟩

set_option maxHeartbeats 600000 in
theorem mid_spread (x : X) {a b : Y} (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) {c : Y}
    (hc : dist a c + dist b c = dist a b)
    {w z : Y} (hw : w ∈ (law (blend e a c)).support)
    (hz : z ∈ (law (blend e a c)).support) :
    dist w z ≤ dist a c / 2 := by
  let M := blend e a c
  let N := blend e a w
  let R := dist a c / 4
  have h : dist a a + dist a c + dist c b = dist a b := by
    rw [dist_self, zero_add, dist_comm c b, hc]
  have hw' := subsegment_mid e he x ha hb a c h hw
  have hwb : dist a a + dist a w + dist w b = dist a b := by
    linarith [dist_self a, dist_triangle a w b, dist_triangle w c b, hw'.1,hw'.2]
  let g := fun t => max R (dist w t - R)
  have hg : Integrable g (law M) :=
    (integrable_const R).sup ((int_dist M w).sub (integrable_const R))
  have hgc : Continuous g := by unfold g; fun_prop
  have htest (r : Y) (hr : r ∈ (law N).support) (t : Y) (ht : t ∈ (law M).support) :
      (0 : ℝ) + g t ≤ dist r t := by
    have hr' := subsegment_mid e he x ha hb a w hwb hr
    have ht' := subsegment_mid e he x ha hb a c h ht
    rw [zero_add]
    unfold g R
    apply max_le
    · linarith [dist_triangle a r t, hr'.1, ht'.1, hw'.1]
    · linarith [dist_triangle w r t, dist_comm r w, hr'.2, hw'.1]
  have hval := dual N M (integrable_const 0) hg htest
  rw [E_const, zero_add] at hval
  have hle : W N M ≤ R := by
    have hk := ENNReal.toReal_mono (fin_half_dist w c) (blend_lip e he a c w)
    rw [half_dist] at hk
    change W N M ≤ dist w c / 2 at hk
    unfold R
    linarith [hw'.2]
  have heq : R = g z := eq_supp continuous_const hgc (integrable_const R) hg
    (fun _ _ => le_max_left _ _) (by rw [E_const]; exact hval.trans hle) hz
  have hh : dist w z - R ≤ R := (le_max_right _ _).trans heq.ge
  unfold R at hh
  linarith

theorem only_ends (x : X) {a b : Y} (hne : a ≠ b)
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) (u : X)
    {c : Y} (hc : c ∈ (law (e (point u))).support) : c = a ∨ c = b := by
  by_contra! hbad
  have h := encloses e he x hne ha hb u hc
  have hshort : dist a c < dist a b := by linarith [dist_pos.mpr (Ne.symm hbad.2)]
  let M := blend e a c
  obtain ⟨w,hw⟩ := (show ∀ᵐ t ∂law M, t ∈ (law M).support from Measure.support_mem_ae).exists
  have hmid := subsegment_mid e he x ha hb a c (by
    rw [dist_self, zero_add, dist_comm c b, h]) hw
  have hwc : dist a w + dist c w = dist a c := by
    linarith [dist_comm c w, hmid.1,hmid.2]
  obtain ⟨v,hv⟩ := short_segment_point e he x ha hb u hc hshort hwc
  have hwv : w ∈ (law (e (point v))).support := by rw [hv]; exact support_point _
  have hval : E M (dist w) = dist a c / 2 := by
    rw [E_dist, affine_at e he v hwv, half_sum_dist]
    linarith [dist_comm w a, dist_comm w c]
  have heq : dist w w = dist a c / 2 := eq_supp (by fun_prop) continuous_const
    (int_dist M w) (integrable_const (dist a c / 2))
    (fun _ hz => mid_spread e he x ha hb h hw hz) (by rw [E_const,hval]) hw
  exact hbad.1 (dist_eq_zero.mp (by linarith [dist_self w,dist_comm c a]))


omit he

theorem two_point_formula (μ : P1 X) {p q : X}
    (h : ∀ t ∈ (law μ).support, t = p ∨ t = q) (f : X → ℝ) :
    dist p q * E μ f = dist p q * f p + (f q - f p) * E μ (dist p) := by
  have hval : (fun t => dist p q * f t) =ᵐ[law μ]
      fun t => dist p q * f p + (f q - f p) * dist p t := by
    filter_upwards [Measure.support_mem_ae (μ := law μ)] with t ht
    rcases h t ht with htp | htq
    · simp [htp]
    · rw [htq]
      ring
  rw [← E_mul μ (dist p q) f]
  have hi : Integrable (fun t => (f q - f p) * dist p t) (law μ) :=
    (int_dist μ p).const_mul _
  exact (integral_congr_ae hval).trans (by
    change E μ (fun t => dist p q * f p + (f q - f p) * dist p t) = _
    rw [E_add (integrable_const _) hi, E_const, E_mul])

theorem two_point_ext (μ ν : P1 X) {p q : X} (hne : p ≠ q)
    (hμ : ∀ t ∈ (law μ).support, t = p ∨ t = q)
    (hν : ∀ t ∈ (law ν).support, t = p ∨ t = q)
    (h : E μ (dist p) = E ν (dist p)) : μ = ν := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  change law μ = law ν
  apply Measure.ext
  intro s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let f := s.indicator (1 : X → ℝ)
  have heq : E μ f = E ν f := by
    apply mul_left_cancel₀ (dist_pos.mpr hne).ne'
    rw [two_point_formula μ hμ, two_point_formula ν hν, h]
  change (law μ).real s = (law ν).real s
  rw [← integral_indicator_one hs, ← integral_indicator_one hs]
  exact heq

include he

theorem coord_injective {a : Y} {p q : X} (z : Y) (hpq : p ≠ q)
    (hp : p ∈ (law (e.symm (point z))).support)
    (hq : q ∈ (law (e.symm (point z))).support)
    (ha : ∃ r, e (point r) = point a) :
    Function.Injective (dist a) := by
  obtain ⟨r,hr⟩ := ha
  have hrt : e.symm (point a) = point r := by rw [← hr,e.symm_apply_apply]
  have hends (y : Y) : ∀ t ∈ (law (e.symm (point y))).support, t = p ∨ t = q :=
    fun _ ht => only_ends e.symm (inv_cost he) z hpq hp hq y ht
  have hmem : r = p ∨ r = q := hends a r (by rw [hrt]; exact support_point _)
  intro b c hdist
  have heq : E (e.symm (point b)) (dist r) = E (e.symm (point c)) (dist r) := by
    rw [← W_point, ← W_point, ← hrt, W_eq_of_cost (inv_cost he), W_eq_of_cost (inv_cost he),
      point_W, point_W]
    exact hdist
  have hbc : e.symm (point b) = e.symm (point c) := by
    rcases hmem with h|h
    · rw [h] at heq
      exact two_point_ext _ _ hpq (hends b) (hends c) heq
    · rw [h] at heq
      exact two_point_ext _ _ hpq.symm (fun t ht => (hends b t ht).symm)
        (fun t ht => (hends c t ht).symm) heq
  have hpt := e.symm.injective hbc
  exact support_of_point (show b ∈ (law (point c)).support from hpt ▸ support_point b)

theorem as_interval [CompleteSpace Y] (x : X) {a b : Y} (hne : a ≠ b)
    (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) :
    Nonempty (Y ≃ᵢ Set.Icc (0 : ℝ) (dist a b)) := by
  obtain ⟨z,hz⟩ := split_reverse e he x ha hb hne
  obtain ⟨p,hp,q,hq,hpq⟩ := Set.not_subsingleton_iff.mp hz
  have hi := coord_injective e he z hpq hp hq (active_point e he x ha)
  obtain ⟨f,hf,hval⟩ := support_segment e he x ha hb
  have hs : Function.Surjective f := by
    intro y
    have hy := enclosed_all e he x hne ha hb y
    let t : Set.Icc (0 : ℝ) (dist a b) :=
      ⟨dist a y, dist_nonneg, by linarith [dist_nonneg (x := b) (y := y)]⟩
    exact ⟨t, hi (hval t).1⟩
  let F : Set.Icc (0 : ℝ) (dist a b) ≃ᵢ Y :=
    ⟨Equiv.ofBijective f ⟨hf.injective, hs⟩, hf⟩
  exact ⟨F.symm⟩

theorem recover_split [CompleteSpace X] [CompleteSpace Y] (x : X) {a b : Y}
    (hne : a ≠ b) (ha : a ∈ (law (e (point x))).support)
    (hb : b ∈ (law (e (point x))).support) : Nonempty (X ≃ᵢ Y) := by
  have hi := inv_cost he
  obtain ⟨y,hy⟩ := split_reverse e he x ha hb hne
  obtain ⟨p,hp,q,hq,hpq⟩ := Set.not_subsingleton_iff.mp hy
  have hx := enclosed_all e.symm hi y hpq hp hq
  have hy' := enclosed_all e he x hne ha hb
  have hlength : dist p q = dist a b := by
    apply le_antisymm
    · obtain ⟨c,hc⟩ := active_point e.symm hi y hp
      obtain ⟨d,hd⟩ := active_point e.symm hi y hq
      rw [← paired_dist e.symm hi hc hd]
      exact diameter_of_enclosed hy' c d
    · obtain ⟨r,hr⟩ := active_point e he x ha
      obtain ⟨s,hs⟩ := active_point e he x hb
      rw [← paired_dist e he hr hs]
      exact diameter_of_enclosed hx r s
  have hX := as_interval e.symm hi y hpq hp hq
  rw [hlength] at hX
  obtain ⟨F⟩ := hX
  obtain ⟨G⟩ := as_interval e he x hne ha hb
  exact ⟨F.trans G.symm⟩

end Recovery

open Recovery

theorem OMA.solution : type_of% @OMA.S_mo_481514.main := by
  classical
  intro X Y _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨e, he⟩ := h
  by_cases hs : ∀ x, (law (e (point x))).support.Subsingleton
  · have hp : ∀ x, ∃ y, e (point x) = point y := fun x => point_of_singleton _ (hs x)
    exact recover_of_preserve e he hp
  · obtain ⟨x,hx⟩ := not_forall.mp hs
    obtain ⟨a,ha,b,hb,hne⟩ := Set.not_subsingleton_iff.mp hx
    exact recover_split e he x hne ha hb
