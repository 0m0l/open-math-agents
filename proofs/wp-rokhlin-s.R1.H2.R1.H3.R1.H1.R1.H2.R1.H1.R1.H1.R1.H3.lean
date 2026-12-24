import OMAReductions.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
/- Finite projective character block extraction for localized stationary array laws.
Adapted from OpenAI, openai/math, 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
namespace OAI
namespace Rokhlin
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate
section
structure ProjectiveCharacters {Y L : Type*} [MeasurableSpace Y] [AddCommGroup L]
    (η : Measure Y) (χ : L → Y → ℂ) : Prop where
  measurable : ∀ l, AEStronglyMeasurable (χ l) η
  modulus : ∀ l, ∀ᵐ y ∂η, ‖χ l y‖ = 1
  zero : χ 0 =ᵐ[η] fun _ => 1
  mul : ∀ l l', ∃ c : ℂ, ‖c‖ = 1 ∧
    (fun y => χ l y * χ l' y) =ᵐ[η] (fun y => c * χ (l + l') y)
  mean : ∀ l, l ≠ 0 → ∫ y, χ l y ∂η = 0
end
open MeasureTheory Filter
open scoped BigOperators Topology
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
open Filter
open scoped BigOperators Topology InnerProductSpace
open scoped BigOperators
open Polynomial
open scoped BigOperators
open MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate
end Rokhlin
end OAI
namespace OAI
noncomputable section
namespace Rokhlin
section
open MeasureTheory MeasurableSpace
open scoped ENNReal
variable {Y : Type*} [m : MeasurableSpace Y] [CountablyGenerated Y]
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
def hilbertTestAlgebra : Set (Set Y) := generateSetAlgebra (Set.range (natGeneratingSequence Y))
lemma hilbertTestAlgebra_algebra : IsSetAlgebra (hilbertTestAlgebra (Y := Y)) :=
  isSetAlgebra_generateSetAlgebra
lemma hilbertTestAlgebra_countable : (hilbertTestAlgebra (Y := Y)).Countable :=
  countable_generateSetAlgebra (Set.countable_range _)
lemma hilbertTestAlgebra_generates : m = generateFrom (hilbertTestAlgebra (Y := Y)) := by
  rw [hilbertTestAlgebra,generateFrom_generateSetAlgebra_eq,generateFrom_natGeneratingSequence]
lemma hilbertTestAlgebra_measurable {s : Set Y} (hs : s ∈ hilbertTestAlgebra) : MeasurableSet s := by
  rw [hilbertTestAlgebra_generates (Y := Y)]
  exact measurableSet_generateFrom hs
lemma hilbertTestAlgebra_dense (μ : Measure Y) [IsFiniteMeasure μ] :
    (Submodule.span ℂ (Set.range (fun s : hilbertTestAlgebra (Y := Y) =>
      indicatorConstLp 2 (hilbertTestAlgebra_measurable s.property) (measure_ne_top μ s) (1 : ℂ)))).topologicalClosure = ⊤ := by
  let D := (Submodule.span ℂ (Set.range (fun s : hilbertTestAlgebra (Y := Y) =>
      indicatorConstLp 2 (hilbertTestAlgebra_measurable s.property) (measure_ne_top μ s) (1 : ℂ)))).topologicalClosure
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hilbertTestAlgebra_algebra hilbertTestAlgebra_generates
  have hunit (s : Set Y) (hs : s ∈ hilbertTestAlgebra) (hμs : μ s ≠ ∞) (c : ℂ) :
      indicatorConstLp 2 (hd.measurable s hs) hμs c ∈ D := by
    have he : indicatorConstLp 2 (hd.measurable s hs) hμs c =
        c • indicatorConstLp 2 (hilbertTestAlgebra_measurable hs) (measure_ne_top μ s) (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hd.measurable s hs) (hμs := hμs) (c := c),
        Lp.coeFn_smul c (indicatorConstLp 2 (hilbertTestAlgebra_measurable hs) (measure_ne_top μ s) (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hilbertTestAlgebra_measurable hs) (hμs := measure_ne_top μ s) (c := (1 : ℂ))] with y hy hsm h1
      rw [hy,hsm]
      change s.indicator (fun _ => c) y = c • indicatorConstLp 2 (hilbertTestAlgebra_measurable hs) (measure_ne_top μ s) (1 : ℂ) y
      rw [h1]
      by_cases hys : y ∈ s <;> simp [hys]
    rw [he]
    exact D.smul_mem c (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨s,hs⟩,rfl⟩))
  apply top_unique
  intro v _
  change v ∈ D
  apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun v => v ∈ D)
  · intro c s hs hμs
    have hm := hd.indicatorConstLp_subset_closure (p := 2) c ⟨s,hs,hμs.ne,rfl⟩
    exact (closure_minimal (by rintro _ ⟨s,hs,hμs,rfl⟩; exact hunit s hs hμs c) (Submodule.isClosed_topologicalClosure _)) hm
  · intro f g hf hg hfg hF hG
    exact D.add_mem hF hG
  · exact (Submodule.isClosed_topologicalClosure _)
end
section
open MeasureTheory MeasurableSpace Topology
open scoped ENNReal
variable {Y : Type*} [MeasurableSpace Y] [CountablyGenerated Y]
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
abbrev HilbertTestKey (Y : Type*) [MeasurableSpace Y] [CountablyGenerated Y] :=
  List ((ℚ × ℚ) × hilbertTestAlgebra (Y := Y))
instance : Countable (HilbertTestKey Y) := by
  have : Countable (hilbertTestAlgebra (Y := Y)) := hilbertTestAlgebra_countable.to_subtype
  infer_instance
def hilbertTestFunction (t : HilbertTestKey Y) : Y → ℂ :=
  fun y => (t.map (fun p => ((p.1.1 : ℂ) + p.1.2 * Complex.I) *
    (p.2.val.indicator (fun _ => (1 : ℂ))) y)).sum
lemma hilbertTestFunction_measurable (t : HilbertTestKey Y) : Measurable (hilbertTestFunction t) := by
  induction t with
  | nil =>
    change Measurable (fun _ : Y => (0 : ℂ))
    exact measurable_const
  | cons p t ih =>
    change Measurable (fun y => ((p.1.1 : ℂ) + p.1.2 * Complex.I) *
      (p.2.val.indicator (fun _ => (1 : ℂ))) y + hilbertTestFunction t y)
    exact (measurable_const.mul (measurable_const.indicator (hilbertTestAlgebra_measurable p.2.property))).add ih
def hilbertTestVector (μ : Measure Y) [IsFiniteMeasure μ] (t : HilbertTestKey Y) : Lp ℂ 2 μ :=
  (t.map (fun p => ((p.1.1 : ℂ) + p.1.2 * Complex.I) •
    indicatorConstLp 2 (hilbertTestAlgebra_measurable p.2.property) (measure_ne_top μ p.2.val) (1 : ℂ))).sum
lemma hilbertTestVector_append (μ : Measure Y) [IsFiniteMeasure μ] (s t : HilbertTestKey Y) :
    hilbertTestVector μ (s ++ t) = hilbertTestVector μ s + hilbertTestVector μ t := by
  simp [hilbertTestVector]
lemma rationalComplex_dense : DenseRange (fun p : ℚ × ℚ => (p.1 : ℂ) + p.2 * Complex.I) := by
  have h := Rat.denseRange_cast (𝕜 := ℝ)
  have hh := h.prodMap h
  have hsurj : Function.Surjective (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by
    intro z
    exact ⟨(z.re,z.im),Complex.re_add_im z⟩
  convert hsurj.denseRange.comp hh (by fun_prop) using 1
  ext p
  simp
lemma hilbertTestVector_dense (μ : Measure Y) [IsFiniteMeasure μ] :
    DenseRange (hilbertTestVector μ) := by
  let S : AddSubmonoid (Lp ℂ 2 μ) := {
    carrier := Set.range (hilbertTestVector μ)
    zero_mem' := ⟨[],by simp [hilbertTestVector]⟩
    add_mem' := by
      rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
      exact ⟨s ++ t,hilbertTestVector_append μ s t⟩ }
  let D := S.topologicalClosure
  have hd : IsClosed (D : Set (Lp ℂ 2 μ)) := AddSubmonoid.isClosed_topologicalClosure S
  have hsingle (t : hilbertTestAlgebra (Y := Y)) (c : ℂ) :
      c • indicatorConstLp 2 (hilbertTestAlgebra_measurable t.property)
        (measure_ne_top μ t.val) (1 : ℂ) ∈ D := by
    refine rationalComplex_dense.induction_on c
      (hd.preimage (continuous_id.smul continuous_const)) ?_
    intro q
    apply (show (S : Set (Lp ℂ 2 μ)) ⊆ D from subset_closure)
    exact ⟨[(q,t)],by simp [hilbertTestVector]⟩
  have hspan : (Submodule.span ℂ (Set.range (fun t : hilbertTestAlgebra (Y := Y) =>
      indicatorConstLp 2 (hilbertTestAlgebra_measurable t.property)
        (measure_ne_top μ t.val) (1 : ℂ))) : Set (Lp ℂ 2 μ)) ⊆ D := by
    intro v hv
    have h : ∀ c : ℂ, c • v ∈ D := by
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t,rfl⟩ := hx
        exact hsingle t
      | zero => intro c; simp only [smul_zero]; exact D.zero_mem
      | add x y hx hy ihx ihy =>
        intro c
        simpa only [smul_add] using D.add_mem (ihx c) (ihy c)
      | smul a x hx ih => intro c; simpa only [smul_smul] using ih (c*a)
    simpa using h 1
  intro v
  have hall : (Submodule.span ℂ (Set.range (fun t : hilbertTestAlgebra (Y := Y) =>
      indicatorConstLp 2 (hilbertTestAlgebra_measurable t.property)
        (measure_ne_top μ t.val) (1 : ℂ)))).topologicalClosure = ⊤ := hilbertTestAlgebra_dense μ
  have hv : v ∈ (Submodule.span ℂ (Set.range (fun t : hilbertTestAlgebra (Y := Y) =>
      indicatorConstLp 2 (hilbertTestAlgebra_measurable t.property)
        (measure_ne_top μ t.val) (1 : ℂ)))).topologicalClosure := by rw [hall]; trivial
  exact closure_minimal hspan hd hv
end
section
open Filter Topology MeasureTheory
def IsDistanceCode (d : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ z n) ∧ (∀ n m, z n ≤ d n m + z m) ∧
    (∀ n m, d n m ≤ z n + z m) ∧ ∀ m : ℕ, ∃ n, z n < (1/2 : ℝ)^m
variable {H : Type*} [MetricSpace H] [CompleteSpace H]
omit [CompleteSpace H] in
lemma distance_isCode {a : ℕ → H} (ha : DenseRange a) (v : H) :
    IsDistanceCode (fun n m => dist (a n) (a m)) (fun n => dist v (a n)) := by
  refine ⟨fun n => dist_nonneg, ?_, ?_, ?_⟩
  · intro n m
    simpa [dist_comm,add_comm] using dist_triangle v (a m) (a n)
  · intro n m
    simpa [dist_comm] using dist_triangle (a n) v (a m)
  · intro m
    exact ha.exists_dist_lt v (by positivity : 0 < (1/2 : ℝ)^m)
lemma IsDistanceCode.exists_eq {a : ℕ → H} {z : ℕ → ℝ}
    (hz : IsDistanceCode (fun n m => dist (a n) (a m)) z) :
    ∃ v : H, ∀ n, dist v (a n) = z n := by
  choose b hb using hz.2.2.2
  have ht : Tendsto (fun m => z (b m)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => hz.1 _)
      (Eventually.of_forall fun m => (hb m).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hc : CauchySeq (fun m => a (b m)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hz.2.2.1 (b m) (b n)
    have := hN m hm
    have := hN n hn
    linarith
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,fun n => le_antisymm ?_ ?_⟩
  · have h := le_of_tendsto_of_tendsto (hv.dist tendsto_const_nhds)
      (ht.add_const (z n)) (Eventually.of_forall fun m => hz.2.2.1 (b m) n)
    simpa using h
  · have h := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_const_nhds.dist hv).add ht)
      (Eventually.of_forall fun m => hz.2.1 n (b m))
    simpa [dist_comm] using h
omit [CompleteSpace H] in
lemma distance_code_injective {a : ℕ → H} (ha : DenseRange a) :
    Function.Injective (fun v : H => fun n => dist v (a n)) := by
  intro v w he
  have hh : ∀ b : H, dist v b = dist w b := fun b => ha.induction_on b
    (isClosed_eq (continuous_const.dist continuous_id) (continuous_const.dist continuous_id))
    (fun n => congrFun he n)
  simpa [dist_comm] using (hh v).symm
variable {U : Type*} [MeasurableSpace U]
lemma measurableSet_distanceCode (d : U → ℕ → ℕ → ℝ)
    (hd : ∀ n m, Measurable (fun u => d u n m)) :
    MeasurableSet {p : U × (ℕ → ℝ) | IsDistanceCode (d p.1) p.2} := by
  have hz (n : ℕ) : Measurable (fun p : U × (ℕ → ℝ) => p.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have hd' (n m : ℕ) : Measurable (fun p : U × (ℕ → ℝ) => d p.1 n m) :=
    (hd n m).comp measurable_fst
  simp only [IsDistanceCode, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  exact (MeasurableSet.iInter fun n => measurableSet_le measurable_const (hz n)).inter
    ((MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
      measurableSet_le (hz n) ((hd' n m).add (hz m))).inter
    ((MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
      measurableSet_le (hd' n m) ((hz n).add (hz m))).inter
    (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      measurableSet_lt (hz n) measurable_const)))
end
section
open MeasureTheory MeasurableSpace ProbabilityTheory
open scoped ENNReal InnerProductSpace
variable {Y : Type*} [MeasurableSpace Y] [CountablyGenerated Y]
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
lemma hilbertTestVector_coe (μ : Measure Y) [IsFiniteMeasure μ] (t : HilbertTestKey Y) :
    ↑(hilbertTestVector μ t) =ᵐ[μ] hilbertTestFunction t := by
  induction t with
  | nil => exact Lp.coeFn_zero _ _ _
  | cons p t ih =>
    let c : ℂ := (p.1.1 : ℂ) + p.1.2 * Complex.I
    let f := indicatorConstLp 2 (hilbertTestAlgebra_measurable p.2.property)
      (measure_ne_top μ p.2.val) (1 : ℂ)
    change ↑(c • f + hilbertTestVector μ t) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (c • f) (hilbertTestVector μ t),Lp.coeFn_smul c f,
      indicatorConstLp_coeFn (p := 2) (hs := hilbertTestAlgebra_measurable p.2.property)
        (hμs := measure_ne_top μ p.2.val) (c := (1 : ℂ)),ih] with y hadd hsm hf ht
    change (c • f + hilbertTestVector μ t) y = c * _ + hilbertTestFunction t y
    rw [hadd]
    change (c • f) y + hilbertTestVector μ t y = _
    rw [hsm]
    change c * f y + hilbertTestVector μ t y = _
    rw [hf,ht]
def hilbertTestKeys : ℕ → HilbertTestKey Y := Classical.choose (exists_surjective_nat (HilbertTestKey Y))
lemma hilbertTestKeys_surjective : Function.Surjective (hilbertTestKeys (Y := Y)) :=
  Classical.choose_spec (exists_surjective_nat (HilbertTestKey Y))
def hilbertTests (μ : Measure Y) [IsFiniteMeasure μ] (n : ℕ) : Lp ℂ 2 μ :=
  hilbertTestVector μ (hilbertTestKeys n)
lemma hilbertTests_dense (μ : Measure Y) [IsFiniteMeasure μ] : DenseRange (hilbertTests μ) :=
  by
    have hr : Set.range (hilbertTests μ) = Set.range (hilbertTestVector μ) := by
      ext v
      constructor
      · rintro ⟨n,rfl⟩
        exact ⟨hilbertTestKeys n,rfl⟩
      · rintro ⟨t,rfl⟩
        obtain ⟨n,rfl⟩ := hilbertTestKeys_surjective t
        exact ⟨n,rfl⟩
    intro v
    simpa only [hr] using hilbertTestVector_dense μ v
lemma hilbertTestVector_dist (μ : Measure Y) [IsFiniteMeasure μ] (s t : HilbertTestKey Y) :
    dist (hilbertTestVector μ s) (hilbertTestVector μ t) =
      Real.sqrt (Complex.re (∫ y, inner ℂ (hilbertTestFunction s y - hilbertTestFunction t y)
        (hilbertTestFunction s y - hilbertTestFunction t y) ∂μ)) := by
  rw [dist_eq_norm]
  have he : (∫ y, inner ℂ ((hilbertTestVector μ s - hilbertTestVector μ t) y)
      ((hilbertTestVector μ s - hilbertTestVector μ t) y) ∂μ) =
      ∫ y, inner ℂ (hilbertTestFunction s y - hilbertTestFunction t y)
        (hilbertTestFunction s y - hilbertTestFunction t y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hilbertTestVector μ s) (hilbertTestVector μ t),
      hilbertTestVector_coe μ s,hilbertTestVector_coe μ t] with y hd hs ht
    rw [hd]
    change inner ℂ (hilbertTestVector μ s y - hilbertTestVector μ t y)
      (hilbertTestVector μ s y - hilbertTestVector μ t y) = _
    rw [hs,ht]
  rw [←he,←L2.inner_def]
  exact norm_eq_sqrt_re_inner (𝕜 := ℂ) _
variable {U : Type*} [MeasurableSpace U]
lemma hilbertTests_dist_measurable (κ : Kernel U Y) [IsMarkovKernel κ] (n m : ℕ) :
    Measurable (fun u => dist (hilbertTests (κ u) n) (hilbertTests (κ u) m)) := by
  simp only [hilbertTests,hilbertTestVector_dist]
  apply Real.continuous_sqrt.measurable.comp
  apply Complex.continuous_re.measurable.comp
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_kernel
  exact ((hilbertTestFunction_measurable _).sub (hilbertTestFunction_measurable _)).stronglyMeasurable.inner
    ((hilbertTestFunction_measurable _).sub (hilbertTestFunction_measurable _)).stronglyMeasurable
end
section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  (κ : Kernel U Y) [IsMarkovKernel κ]
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
def HilbertCode := {p : U × (ℕ → ℝ) //
  IsDistanceCode (fun n m => dist (hilbertTests (κ p.1) n) (hilbertTests (κ p.1) m)) p.2}
instance : MeasurableSpace (HilbertCode κ) := inferInstanceAs (MeasurableSpace (Subtype _))
instance [StandardBorelSpace U] : StandardBorelSpace (HilbertCode κ) := by
  apply MeasurableSet.standardBorel
  exact measurableSet_distanceCode _ (hilbertTests_dist_measurable κ)
namespace HilbertCode
variable {κ}
def base (p : HilbertCode κ) : U := p.val.1
def code (p : HilbertCode κ) : ℕ → ℝ := p.val.2
lemma measurable_base : Measurable (base (κ := κ)) := measurable_fst.comp measurable_subtype_coe
lemma measurable_code (n : ℕ) : Measurable (fun p : HilbertCode κ => p.code n) :=
  ((measurable_pi_apply n).comp measurable_snd).comp measurable_subtype_coe
def decode (p : HilbertCode κ) : Lp ℂ 2 (κ p.base) := p.property.exists_eq.choose
lemma decode_dist (p : HilbertCode κ) (n : ℕ) :
    dist p.decode (hilbertTests (κ p.base) n) = p.code n := p.property.exists_eq.choose_spec n
def encode (u : U) (v : Lp ℂ 2 (κ u)) : HilbertCode κ :=
  ⟨(u,fun n => dist v (hilbertTests (κ u) n)),distance_isCode (hilbertTests_dense (κ u)) v⟩
lemma decode_encode (u : U) (v : Lp ℂ 2 (κ u)) : (encode u v).decode = v := by
  apply distance_code_injective (hilbertTests_dense (κ u))
  funext n
  exact (encode u v).decode_dist n
lemma encode_decode (p : HilbertCode κ) : encode p.base p.decode = p := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext n
  exact p.decode_dist n
def approxIndex (p : HilbertCode κ) (m : ℕ) : ℕ := Nat.find (p.property.2.2.2 m)
lemma approxIndex_spec (p : HilbertCode κ) (m : ℕ) :
    dist (hilbertTests (κ p.base) (approxIndex p m)) p.decode < (1/2 : ℝ)^m := by
  rw [dist_comm,decode_dist]
  exact Nat.find_spec (p.property.2.2.2 m)
lemma measurable_approxIndex (m : ℕ) : Measurable (fun p : HilbertCode κ => approxIndex p m) := by
  exact Measurable.find (f := fun n (_ : HilbertCode κ) => n) (fun _ => measurable_const)
    (fun n => measurableSet_lt (measurable_code (κ := κ) n) measurable_const)
    (fun p => p.property.2.2.2 m)
def approximant (m : ℕ) (p : HilbertCode κ × Y) : ℂ :=
  hilbertTestFunction (hilbertTestKeys (approxIndex p.1 m)) p.2
lemma measurable_approximant (m : ℕ) : Measurable (approximant (κ := κ) m) := by
  have hm : Measurable (fun p : ℕ × Y => hilbertTestFunction (hilbertTestKeys p.1) p.2) :=
    measurable_from_prod_countable_right fun n => hilbertTestFunction_measurable (hilbertTestKeys n)
  exact hm.comp (((measurable_approxIndex m).comp measurable_fst).prodMk measurable_snd)
def representative (p : HilbertCode κ × Y) : ℂ :=
  limUnder atTop (fun m => approximant m p)
lemma measurable_representative : Measurable (representative (κ := κ)) := by
  exact (StronglyMeasurable.limUnder fun m => (measurable_approximant m).stronglyMeasurable).measurable
lemma representative_eq_decode (p : HilbertCode κ) :
    (fun y => representative (p,y)) =ᵐ[κ p.base] (p.decode : Y → ℂ) := by
  let v (m : ℕ) : Lp ℂ 2 (κ p.base) :=
    hilbertTests (κ p.base) (approxIndex p m) - p.decode
  have hvnorm (m) : ‖v m‖ ≤ (1/2 : ℝ)^m := by
    simpa only [v,←dist_eq_norm] using (approxIndex_spec p m).le
  have hsum : Summable (fun m => ‖v m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hvnorm summable_geometric_two
  have hfinite : ∑' m, eLpNorm (v m : Y → ℂ) 2 (κ p.base) ≠ ⊤ := by
    have he (m) : eLpNorm (v m : Y → ℂ) 2 (κ p.base) = (‖v m‖₊ : ℝ≥0∞) := by
      rw [Lp.nnnorm_def,ENNReal.coe_toNNReal (Lp.eLpNorm_ne_top _)]
    simp only [he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum)
  have hae := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun m => Lp.aestronglyMeasurable (v m)) hfinite
  have heq : ∀ᵐ y ∂κ p.base, ∀ m, v m y = approximant m (p,y) - p.decode y := by
    rw [ae_all_iff]
    intro m
    filter_upwards [Lp.coeFn_sub (hilbertTests (κ p.base) (approxIndex p m)) p.decode,
      hilbertTestVector_coe (κ p.base) (hilbertTestKeys (approxIndex p m))] with y hd hf
    change (hilbertTests (κ p.base) (approxIndex p m) - p.decode) y = _
    rw [hd]
    change hilbertTestVector (κ p.base) (hilbertTestKeys (approxIndex p m)) y - p.decode y = _
    rw [hf]
    rfl
  filter_upwards [hae,heq] with y hy he
  apply Tendsto.limUnder_eq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := hy.tendsto_atTop_zero
  simpa only [he] using ht
end HilbertCode
end
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  {κ : Kernel U Y} [IsMarkovKernel κ]
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
omit [MeasurableSpace.CountablyGenerated Y] in
lemma lp_dist_of_representatives {μ : Measure Y} (v w : Lp ℂ 2 μ)
    (f g : Y → ℂ) (hf : (v : Y → ℂ) =ᵐ[μ] f) (hg : (w : Y → ℂ) =ᵐ[μ] g) :
    dist v w = Real.sqrt (Complex.re (∫ y, inner ℂ (f y - g y) (f y - g y) ∂μ)) := by
  rw [dist_eq_norm]
  have he : (∫ y, inner ℂ ((v-w) y) ((v-w) y) ∂μ) =
      ∫ y, inner ℂ (f y-g y) (f y-g y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v w,hf,hg] with y hd hv hw
    rw [hd]
    change inner ℂ (v y-w y) (v y-w y) = _
    rw [hv,hw]
  rw [←he,←L2.inner_def]
  exact norm_eq_sqrt_re_inner (𝕜 := ℂ) _
namespace HilbertCode
def distance (p q : HilbertCode κ) : ℝ := Real.sqrt (Complex.re (∫ y,
  inner ℂ (representative (p,y) - representative (q,y))
    (representative (p,y) - representative (q,y)) ∂κ p.base))
lemma distance_encode (u : U) (v w : Lp ℂ 2 (κ u)) :
    distance (encode u v) (encode u w) = dist v w := by
  have hv := representative_eq_decode (encode u v)
  have hw := representative_eq_decode (encode u w)
  simp only [decode_encode] at hv hw
  exact (lp_dist_of_representatives v w _ _ hv.symm hw.symm).symm
end HilbertCode
lemma measurable_hilbert_encode {V : Type*} [MeasurableSpace V]
    (u : V → U) (hu : Measurable u) (s : ∀ v, Lp ℂ 2 (κ (u v)))
    (f : V × Y → ℂ) (hf : Measurable f)
    (he : ∀ v, (s v : Y → ℂ) =ᵐ[κ (u v)] (fun y => f (v,y))) :
    Measurable (fun v => HilbertCode.encode (u v) (s v)) := by
  apply Measurable.subtype_mk
  apply hu.prodMk
  apply measurable_pi_iff.mpr
  intro n
  have hdist : (fun v => dist (s v) (hilbertTests (κ (u v)) n)) =
      fun v => Real.sqrt (Complex.re (∫ y,
        inner ℂ (f (v,y)-hilbertTestFunction (hilbertTestKeys n) y)
          (f (v,y)-hilbertTestFunction (hilbertTestKeys n) y) ∂κ (u v))) := by
    funext v
    exact lp_dist_of_representatives _ _ _ _ (he v) (hilbertTestVector_coe _ _)
  change Measurable (fun v => dist (s v) (hilbertTests (κ (u v)) n))
  rw [hdist]
  have hh := hf.sub ((hilbertTestFunction_measurable (hilbertTestKeys n)).comp measurable_snd)
  exact Real.continuous_sqrt.measurable.comp
    (Complex.continuous_re.measurable.comp
      ((hh.stronglyMeasurable.inner hh.stronglyMeasurable).integral_kernel_prod_right
        (κ := κ.comap u hu)).measurable)
end
section
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def RayCanonical (t : ℕ → H) (v : H) : Prop :=
  ∃ n, (∀ m < n, inner ℂ (t m) v = 0) ∧
    0 < (inner ℂ (t n) v).re ∧ (inner ℂ (t n) v).im = 0
lemma exists_inner_ne_zero_of_dense (t : ℕ → H) (ht : DenseRange t) {v : H} (hv : v ≠ 0) :
    ∃ n, inner ℂ (t n) v ≠ 0 := by
  by_contra! h
  have he : ∀ w, inner ℂ w v = 0 := by
    intro w
    exact ht.induction_on w (isClosed_eq (continuous_id.inner continuous_const) continuous_const) h
  exact hv ((inner_self_eq_zero (𝕜 := ℂ)).mp (he v))
lemma exists_rayCanonical (t : ℕ → H) (ht : DenseRange t) {v : H} (hv : v ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ RayCanonical t (a • v) := by
  have hex := exists_inner_ne_zero_of_dense t ht hv
  let n := Nat.find hex
  let z := inner ℂ (t n) v
  have hz : z ≠ 0 := Nat.find_spec hex
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let a : ℂ := (‖z‖ : ℂ) / z
  have han : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hnz,div_self hnz.ne']
  refine ⟨a,han,n,?_,?_,?_⟩
  · intro m hm
    rw [inner_smul_right,not_ne_iff.mp (Nat.find_min hex hm),mul_zero]
  · have he : inner ℂ (t n) (a • v) = (‖z‖ : ℂ) := by
      rw [inner_smul_right]
      exact div_mul_cancel₀ _ hz
    rw [he,Complex.ofReal_re]
    exact hnz
  · have he : inner ℂ (t n) (a • v) = (‖z‖ : ℂ) := by
      rw [inner_smul_right]
      exact div_mul_cancel₀ _ hz
    rw [he,Complex.ofReal_im]
lemma rayCanonical_unique {t : ℕ → H} {v w : H}
    (hv : RayCanonical t v) (hw : RayCanonical t w)
    {a : ℂ} (ha : ‖a‖ = 1) (he : v = a • w) : v = w := by
  obtain ⟨n,hn,hpn,hin⟩ := hv
  obtain ⟨m,hm,hpm,him⟩ := hw
  have hne : inner ℂ (t n) v ≠ 0 := by
    intro h; rw [h] at hpn; simp at hpn
  have hme : inner ℂ (t m) w ≠ 0 := by
    intro h; rw [h] at hpm; simp at hpm
  have han : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hnm : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · have hh := hm n h
      rw [he,inner_smul_right,hh,mul_zero] at hne
      exact (hne rfl).elim
    · exact h
    · have hh := hn m h
      rw [he,inner_smul_right] at hh
      exact (mul_ne_zero han hme hh).elim
  subst m
  have hev : inner ℂ (t n) v = ((inner ℂ (t n) v).re : ℂ) := by
    apply Complex.ext <;> simp [hin]
  have hew : inner ℂ (t n) w = ((inner ℂ (t n) w).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hnorm : ‖inner ℂ (t n) v‖ = ‖inner ℂ (t n) w‖ := by
    rw [he,inner_smul_right,norm_mul,ha,one_mul]
  have hcoeff : inner ℂ (t n) v = inner ℂ (t n) w := by
    rw [hev,hew] at hnorm ⊢
    have hh : (inner ℂ (t n) v).re = (inner ℂ (t n) w).re := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpn,abs_of_pos hpm] using hnorm
    rw [hh]
  have ha1 : a = 1 := by
    apply (mul_right_cancel₀ hme)
    simpa only [one_mul,←inner_smul_right,←he,one_smul] using hcoeff
  simpa [ha1] using he
end
section
open MeasureTheory MeasurableSpace Set
variable {P T : Type*} [MeasurableSpace P] [CountablySeparated P]
  [MeasurableSpace T] [StandardBorelSpace T]
lemma borel_injective_cover_branches (p : T → P) (hp : Measurable p)
    (U : ℕ → Set T) (hU : ∀ n, MeasurableSet (U n))
    (hcover : (⋃ n, U n) = Set.univ)
    (hinj : ∀ n, Set.InjOn p (U n)) :
    ∃ C : ℕ → Set T, (∀ n, MeasurableSet (C n)) ∧
      (⋃ n, C n) = Set.univ ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ n, MeasurableEmbedding (fun x : C n => p x)) := by
  refine ⟨disjointed U, fun n => MeasurableSet.disjointed hU n, ?_, disjoint_disjointed U, ?_⟩
  · rwa [iUnion_disjointed]
  · intro n
    let : StandardBorelSpace ↥(disjointed U n) := MeasurableSet.standardBorel (MeasurableSet.disjointed hU n)
    apply (hp.comp measurable_subtype_coe).measurableEmbedding
    intro x y hxy
    apply Subtype.ext
    exact hinj n (disjointed_subset U n x.property) (disjointed_subset U n y.property) hxy
end
namespace HilbertCode
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]
def coefficient (p : HilbertCode κ) (n : ℕ) : ℂ :=
  ∫ y, inner ℂ (hilbertTestFunction (hilbertTestKeys n) y) (representative (p,y)) ∂κ p.base
lemma coefficient_eq (p : HilbertCode κ) (n : ℕ) :
    coefficient p n = inner ℂ (hilbertTests (κ p.base) n) p.decode := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hilbertTestVector_coe (κ p.base) (hilbertTestKeys n),representative_eq_decode p]
    with y ht hv
  rw [hv]
  change inner ℂ _ _ = inner ℂ (hilbertTestVector _ _ y) _
  rw [ht]
lemma measurable_coefficient (n : ℕ) : Measurable (fun p : HilbertCode κ => coefficient p n) := by
  have hh : StronglyMeasurable (fun p : HilbertCode κ × Y =>
      inner ℂ (hilbertTestFunction (hilbertTestKeys n) p.2) (representative p)) :=
    ((hilbertTestFunction_measurable _).comp measurable_snd).stronglyMeasurable.inner
      measurable_representative.stronglyMeasurable
  exact (hh.integral_kernel_prod_right (κ := κ.comap base measurable_base)
    (f := fun p y => inner ℂ (hilbertTestFunction (hilbertTestKeys n) y) (representative (p,y)))).measurable
def IsCanonical (p : HilbertCode κ) : Prop := RayCanonical (hilbertTests (κ p.base)) p.decode
lemma measurableSet_isCanonical : MeasurableSet {p : HilbertCode κ | IsCanonical p} := by
  simp only [IsCanonical,RayCanonical,←coefficient_eq,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_coefficient m) measurable_const
  · exact (measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp (measurable_coefficient n))).inter
      (measurableSet_eq_fun (Complex.continuous_im.measurable.comp (measurable_coefficient n)) measurable_const)
def IsUnimodular (p : HilbertCode κ) : Prop :=
  ∀ᵐ y ∂κ p.base, ‖representative (p,y)‖ = 1
lemma measurableSet_isUnimodular : MeasurableSet {p : HilbertCode κ | IsUnimodular p} := by
  have ht : MeasurableSet {p : HilbertCode κ × Y | ‖representative p‖ ≠ 1} :=
    (measurableSet_eq_fun measurable_representative.norm measurable_const).compl
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ.comap base measurable_base) ht
  exact measurableSet_eq_fun hm measurable_const
lemma norm_decode_eq_one {p : HilbertCode κ} (hp : IsUnimodular p) : ‖p.decode‖ = 1 := by
  have hn : ∀ᵐ y ∂κ p.base, ‖p.decode y‖ = ‖(1 : ℂ)‖ := by
    filter_upwards [hp,representative_eq_decode p] with y hy he
    simpa only [norm_one,he] using hy
  rw [Lp.norm_def,eLpNorm_congr_norm_ae hn,eLpNorm_const (1 : ℂ) (by norm_num) (IsProbabilityMeasure.ne_zero (κ p.base))]
  simp
lemma distance_le_codes (p q : HilbertCode κ) (he : p.base = q.base) (n : ℕ) :
    distance p q ≤ p.code n + q.code n := by
  rcases p with ⟨⟨u,a⟩,ha⟩
  rcases q with ⟨⟨v,b⟩,hb⟩
  change u = v at he
  subst v
  let p : HilbertCode κ := ⟨(u,a),ha⟩
  let q : HilbertCode κ := ⟨(u,b),hb⟩
  change distance p q ≤ p.code n + q.code n
  have hp : encode u p.decode = p := encode_decode p
  have hq : encode u q.decode = q := encode_decode q
  have hd : distance p q = dist p.decode q.decode := by
    exact (congrArg₂ distance hp hq).symm.trans (distance_encode u
      (show Lp ℂ 2 (κ u) from p.decode) (show Lp ℂ 2 (κ u) from q.decode))
  rw [hd]
  rw [←decode_dist p n,←decode_dist q n]
  exact (dist_triangle _ (hilbertTests (κ u) n) _).trans_eq (by rw [dist_comm (hilbertTests (κ u) n) q.decode]; rfl)
end HilbertCode
section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ComplexConjugate
theorem exact_mean_dichotomy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : 3 ≤ Fintype.card ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (heq : ∀ i, a i = ∏ j ∈ Finset.univ.erase i, a j) :
    (∀ i, a i = 0) ∨ (∀ i, a i = 1) := by
  classical
  by_cases hz : ∃ i, a i = 0
  · obtain ⟨i, hi⟩ := hz
    left
    intro j
    by_cases hij : i = j
    · simpa [← hij] using hi
    · rw [heq j]
      exact Finset.prod_eq_zero (by simp [hij]) hi
  · have hn (i) : a i ≠ 0 := fun hi => hz ⟨i, hi⟩
    have hp (i) : 0 < a i := lt_of_le_of_ne (ha i) (hn i).symm
    have hl (i) : 2 * Real.log (a i) = ∑ j, Real.log (a j) := by
      have hh := congrArg Real.log (heq i)
      rw [Real.log_prod (fun j _ => hn j)] at hh
      have hs := Finset.sum_erase_add (s := Finset.univ)
        (fun j => Real.log (a j)) (Finset.mem_univ i)
      linarith
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
      rfl (fun i _ => hl i)
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hc : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
    have hsum : ∑ j, Real.log (a j) = 0 := by nlinarith
    right
    intro i
    have hi : Real.log (a i) = 0 := by simpa [hsum] using hl i
    rw [← Real.exp_log (hp i), hi, Real.exp_zero]
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem exact_tuple_mean_equations
    (f : ι → Ω → ℂ) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hn : ∀ i, ∀ᵐ ω ∂μ, ‖f i ω‖ = 1)
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset ι) => f j) μ)
    (c : ℂ) (hc : ‖c‖ = 1) (hprod : ∀ᵐ ω ∂μ, ∏ i, f i ω = c) :
    ∀ i, ‖∫ ω, f i ω ∂μ‖ = ∏ j ∈ Finset.univ.erase i, ‖∫ ω, f j ω ∂μ‖ := by
  intro i
  have hi : (fun ω => ∏ j ∈ Finset.univ.erase i, f j ω) =ᵐ[μ]
      (fun ω => c * conj (f i ω)) := by
    filter_upwards [hprod, hn i] with ω hω hnω
    rw [← Complex.inv_eq_conj hnω, ← hω]
    rw [← Finset.prod_erase_mul Finset.univ (fun j => f j ω) (Finset.mem_univ i)]
    have hne : f i ω ≠ 0 := by intro hh; simp [hh] at hnω
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hp : ∫ ω, ∏ j ∈ Finset.univ.erase i, f j ω ∂μ =
      ∏ j ∈ Finset.univ.erase i, ∫ ω, f j ω ∂μ := by
    have h := (hind i).integral_fun_prod_eq_prod_integral (fun j => hm j)
    have hh (g : ι → ℂ) : ∏ j : (Finset.univ.erase i : Finset ι), g j =
        ∏ j ∈ Finset.univ.erase i, g j := Finset.prod_coe_sort _ _
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => (hh (fun j => f j ω)).symm)).trans ?_
    exact h.trans (hh (fun j => ∫ ω, f j ω ∂μ))
  have hh : ∏ j ∈ Finset.univ.erase i, ∫ ω, f j ω ∂μ =
      c * conj (∫ ω, f i ω ∂μ) := by
    rw [← hp, integral_congr_ae hi, integral_const_mul, integral_conj]
  have hw := congrArg norm hh
  simpa only [norm_prod, norm_mul, hc, Complex.norm_conj, one_mul] using hw.symm
theorem ae_eq_mean_of_norm_mean_eq_one (f : Ω → ℂ)
    (hn : ∀ᵐ ω ∂μ, ‖f ω‖ = 1) (hi : ‖∫ ω, f ω ∂μ‖ = 1) :
    f =ᵐ[μ] (fun _ => ∫ ω, f ω ∂μ) := by
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const (hn.mono fun _ h => h.le)
      with h | h
  · simpa only [average_eq_integral, Function.const_def] using h
  · simp [hi] at h
theorem exact_tuple_dichotomy
    (hk : 3 ≤ Fintype.card ι)
    (f : ι → Ω → ℂ) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hn : ∀ i, ∀ᵐ ω ∂μ, ‖f i ω‖ = 1)
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset ι) => f j) μ)
    (c : ℂ) (hc : ‖c‖ = 1) (hprod : ∀ᵐ ω ∂μ, ∏ i, f i ω = c) :
    (∀ i, ∫ ω, f i ω ∂μ = 0) ∨
      (∀ i, f i =ᵐ[μ] (fun _ => ∫ ω, f i ω ∂μ) ∧ ‖∫ ω, f i ω ∂μ‖ = 1) := by
  rcases exact_mean_dichotomy hk (fun i => ‖∫ ω, f i ω ∂μ‖)
      (fun _ => norm_nonneg _) (exact_tuple_mean_equations f hm hn hind c hc hprod)
      with h | h
  · exact Or.inl fun i => norm_eq_zero.mp (h i)
  · exact Or.inr fun i => ⟨ae_eq_mean_of_norm_mean_eq_one (f i) (hn i) (h i), h i⟩
theorem exact_quotient_dichotomy
    {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (hk : 3 ≤ Fintype.card ι) (X : ∀ i, Ω → S i)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset ι) => X j) μ)
    (f g : ∀ i, S i → ℂ) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hnf : ∀ i, ∀ᵐ ω ∂μ, ‖f i (X i ω)‖ = 1)
    (hng : ∀ i, ∀ᵐ ω ∂μ, ‖g i (X i ω)‖ = 1)
    (c d : ℂ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hpf : ∀ᵐ ω ∂μ, ∏ i, f i (X i ω) = c)
    (hpg : ∀ᵐ ω ∂μ, ∏ i, g i (X i ω) = d) :
    (∀ i, ∫ ω, f i (X i ω) * conj (g i (X i ω)) ∂μ = 0) ∨
    (∀ i, ∃ a : ℂ, ‖a‖ = 1 ∧
      (fun ω => f i (X i ω)) =ᵐ[μ] (fun ω => a * g i (X i ω))) := by
  let q (i : ι) (ω : Ω) := f i (X i ω) * conj (g i (X i ω))
  have hqm (i) : AEStronglyMeasurable (q i) μ :=
    ((hf i).comp_aemeasurable (hX i)).aestronglyMeasurable.mul
      (((hg i).comp_aemeasurable (hX i)).aestronglyMeasurable.star)
  have hqn (i) : ∀ᵐ ω ∂μ, ‖q i ω‖ = 1 := by
    filter_upwards [hnf i, hng i] with ω hfω hgω
    simp [q, hfω, hgω]
  have hqi (i) : iIndepFun (fun j : (Finset.univ.erase i : Finset ι) => q j) μ := by
    exact (hind i).comp (fun j y => f j y * conj (g j y))
      (fun j => (hf j).mul (Complex.continuous_conj.measurable.comp (hg j)))
  have hqp : ∀ᵐ ω ∂μ, ∏ i, q i ω = c * conj d := by
    filter_upwards [hpf, hpg] with ω hfω hgω
    simp only [q, Finset.prod_mul_distrib, ← map_prod, hfω, hgω]
  have hcd : ‖c * conj d‖ = 1 := by simp [hc, hd]
  rcases exact_tuple_dichotomy hk q hqm hqn hqi (c * conj d) hcd hqp with h | h
  · exact Or.inl h
  · right
    intro i
    refine ⟨∫ ω, q i ω ∂μ, (h i).2, ?_⟩
    filter_upwards [(h i).1, hng i] with ω hh hn
    rw [← hh]
    change f i (X i ω) = (f i (X i ω) * conj (g i (X i ω))) * g i (X i ω)
    rw [← Complex.inv_eq_conj hn, mul_assoc, inv_mul_cancel₀, mul_one]
    intro hz
    simp [hz] at hn
end
namespace HilbertCode
open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ComplexConjugate
section DecodingInnerProducts
variable {U Y I : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]
  [Fintype I] [DecidableEq I]
lemma inner_decode (p q : HilbertCode κ) (he : p.base = q.base) :
    ∫ y, representative (p,y) * conj (representative (q,y)) ∂κ p.base =
      inner ℂ (he ▸ q.decode) p.decode := by
  cases p with | mk p hp =>
    cases q with | mk q hq =>
      rcases p with ⟨u,a⟩
      rcases q with ⟨v,b⟩
      change u = v at he
      subst v
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [representative_eq_decode (⟨(u,a),hp⟩ : HilbertCode κ),
        representative_eq_decode (⟨(u,b),hq⟩ : HilbertCode κ)] with y hy hz
      rw [hy,hz]
      exact (RCLike.inner_apply _ _).symm
lemma eq_of_decode_smul {p q : HilbertCode κ} (he : p.base = q.base)
    (hp : IsCanonical p) (hq : IsCanonical q) {a : ℂ} (ha : ‖a‖ = 1)
    (hv : (fun y => representative (p,y)) =ᵐ[κ p.base]
      (fun y => a * representative (q,y))) : p = q := by
  rcases p with ⟨⟨u,f⟩,hf⟩
  rcases q with ⟨⟨v,g⟩,hg⟩
  change u = v at he
  subst v
  let p : HilbertCode κ := ⟨(u,f),hf⟩
  let q : HilbertCode κ := ⟨(u,g),hg⟩
  have hs : (p.decode : Lp ℂ 2 (κ u)) = a • (q.decode : Lp ℂ 2 (κ u)) := by
    apply Lp.ext
    change (fun y => (p.decode : Lp ℂ 2 (κ u)) y) =ᵐ[κ u]
      (fun y => (a • (q.decode : Lp ℂ 2 (κ u)) : Lp ℂ 2 (κ u)) y)
    filter_upwards [hv,representative_eq_decode p,representative_eq_decode q,
      Lp.coeFn_smul a (q.decode : Lp ℂ 2 (κ u))] with y hy hpy hqy hs
    exact hpy.symm.trans ((hy.trans (congrArg (a*·) hqy)).trans hs.symm)
  have hvv : (p.decode : Lp ℂ 2 (κ u)) = (q.decode : Lp ℂ 2 (κ u)) :=
    rayCanonical_unique hp hq ha hs
  exact (encode_decode p).symm.trans ((congrArg (encode u) hvv).trans (encode_decode q))
lemma distance_ge_one_of_orthogonal {p q : HilbertCode κ} (he : p.base = q.base)
    (hp : IsUnimodular p) (hq : IsUnimodular q)
    (hz : ∫ y, representative (p,y) * conj (representative (q,y)) ∂κ p.base = 0) :
    1 ≤ distance p q := by
  rcases p with ⟨⟨u,a⟩,ha⟩
  rcases q with ⟨⟨t,b⟩,hb⟩
  change u = t at he
  subst t
  let p : HilbertCode κ := ⟨(u,a),ha⟩
  let q : HilbertCode κ := ⟨(u,b),hb⟩
  let v : Lp ℂ 2 (κ u) := p.decode
  let w : Lp ℂ 2 (κ u) := q.decode
  have hid : inner ℂ w v = 0 := (inner_decode p q rfl).symm.trans hz
  have hn1 : ‖v‖ = 1 := norm_decode_eq_one hp
  have hn2 : ‖w‖ = 1 := norm_decode_eq_one hq
  have hn := norm_sub_sq (𝕜 := ℂ) w v
  rw [hid,hn1,hn2] at hn
  have hd : distance p q = dist v w :=
    (congrArg₂ distance (encode_decode p) (encode_decode q)).symm.trans
      (distance_encode u v w)
  change 1 ≤ distance p q
  rw [hd,dist_comm,dist_eq_norm]
  norm_num at hn
  have hh := norm_nonneg (w-v)
  nlinarith
omit [Fintype I] [DecidableEq I] in
lemma ae_norm_representative_comp (μ : Measure (I → Y)) (p q : HilbertCode κ)
    (he : p.base = q.base) (hq : IsUnimodular q) (i : I)
    (hm : MeasurePreserving (fun y : I → Y => y i) μ (κ p.base)) :
    ∀ᵐ y ∂μ, ‖representative (q,y i)‖ = 1 := by
  have h : ∀ᵐ y ∂κ p.base, ‖representative (q,y)‖ = 1 := by rw [he]; exact hq
  exact hm.quasiMeasurePreserving.ae h
omit [DecidableEq I] in
lemma ae_norm_prod_representative (μ : Measure (I → Y)) (p : I → HilbertCode κ)
    (hn : ∀ i, ∀ᵐ y ∂μ, ‖representative (p i,y i)‖ = 1) :
    ∀ᵐ y ∂μ, ‖∏ i, representative (p i,y i)‖ = 1 := by
  filter_upwards [ae_all_iff.mpr hn] with y hy
  simp only [norm_prod,hy,Finset.prod_const_one]
lemma code_tuple_quotient (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ]
    (p q : I → HilbertCode κ) (he : ∀ i, (p i).base = (q i).base)
    (hp : ∀ i, IsUnimodular (p i))
    (hq : ∀ i, IsUnimodular (q i))
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (κ (p i).base))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ)
    (hpe : ‖∫ y, ∏ i, representative (p i,y i) ∂μ‖ = 1)
    (hqe : ‖∫ y, ∏ i, representative (q i,y i) ∂μ‖ = 1) :
    (∀ i, ∫ y, representative (p i,y i) * conj (representative (q i,y i)) ∂μ = 0) ∨
    (∀ i, ∃ a : ℂ, ‖a‖ = 1 ∧ (fun y : I → Y => representative (p i,y i)) =ᵐ[μ]
       (fun y => a * representative (q i,y i))) := by
  have hpm (i) : Measurable (fun y => representative (p i,y)) :=
    measurable_representative.comp measurable_prodMk_left
  have hqm (i) : Measurable (fun y => representative (q i,y)) :=
    measurable_representative.comp measurable_prodMk_left
  have hpn (i) := (hm i).quasiMeasurePreserving.ae (hp i)
  have hqn (i) := ae_norm_representative_comp μ (p i) (q i) (he i) (hq i) i (hm i)
  have hpProd := ae_norm_prod_representative μ p hpn
  have hqProd := ae_norm_prod_representative μ q hqn
  exact exact_quotient_dichotomy (μ := μ) (S := fun _ : I => Y) hk (fun i y => y i) (fun i => (hm i).measurable.aemeasurable)
    hind (fun i y => representative (p i,y)) (fun i y => representative (q i,y))
    hpm hqm hpn hqn _ _ hpe hqe
    (ae_eq_mean_of_norm_mean_eq_one _ hpProd hpe)
    (ae_eq_mean_of_norm_mean_eq_one _ hqProd hqe)
lemma exact_codes_dichotomy (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ]
    (p q : I → HilbertCode κ) (he : ∀ i, (p i).base = (q i).base)
    (hp : ∀ i, IsCanonical (p i) ∧ IsUnimodular (p i))
    (hq : ∀ i, IsCanonical (q i) ∧ IsUnimodular (q i))
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (κ (p i).base))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ)
    (hpe : ‖∫ y, ∏ i, representative (p i,y i) ∂μ‖ = 1)
    (hqe : ‖∫ y, ∏ i, representative (q i,y i) ∂μ‖ = 1) :
    p = q ∨ ∀ i, 1 ≤ distance (p i) (q i) := by
  have hpm (i) : Measurable (fun y => representative (p i,y)) :=
    measurable_representative.comp measurable_prodMk_left
  have hqm (i) : Measurable (fun y => representative (q i,y)) :=
    measurable_representative.comp measurable_prodMk_left
  rcases code_tuple_quotient hk μ p q he (fun i => (hp i).2) (fun i => (hq i).2)
    hm hind hpe hqe with hz | hs
  · right
    intro i
    have hz' : ∫ y, representative (p i,y) * conj (representative (q i,y)) ∂κ (p i).base = 0 := by
      rw [←(hm i).map_eq]
      have hf : Measurable (fun y => representative (p i,y) * conj (representative (q i,y))) :=
        (hpm i).mul (Complex.continuous_conj.measurable.comp (hqm i))
      exact (integral_map (hm i).measurable.aemeasurable hf.aestronglyMeasurable).trans (hz i)
    exact distance_ge_one_of_orthogonal (he i) (hp i).2 (hq i).2 hz'
  · left
    funext i
    obtain ⟨a,ha,hv⟩ := hs i
    apply eq_of_decode_smul (he i) (hp i).1 (hq i).1 ha
    rw [←(hm i).map_eq]
    apply (ae_map_iff (hm i).measurable.aemeasurable
      (measurableSet_eq_fun (hpm i) (measurable_const.mul (hqm i)))).mpr
    exact hv
end DecodingInnerProducts
variable {U Y P T : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]
  [MeasurableSpace P] [MeasurableSpace.CountablySeparated P]
  [MeasurableSpace T] [StandardBorelSpace T]
lemma separated_branches (p : T → P) (hp : Measurable p)
    (v : T → HilbertCode κ) (hv : Measurable v)
    (hb : ∀ x y, p x = p y → (v x).base = (v y).base)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x y, p x = p y → x ≠ y → δ ≤ distance (v x) (v y)) :
    ∃ C : ℕ → Set T, (∀ n, MeasurableSet (C n)) ∧
      (⋃ n, C n) = Set.univ ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ n, MeasurableEmbedding (fun x : C n => p x)) := by
  let B : ℕ → Set T := fun n => {x | (v x).code n < δ / 3}
  apply borel_injective_cover_branches p hp B
  · intro n
    exact measurableSet_lt ((measurable_code n).comp hv) measurable_const
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := (hilbertTests_dense (κ (v x).base)).exists_dist_lt (v x).decode
      (by positivity : 0 < δ/3)
    apply Set.mem_iUnion.mpr
    refine ⟨n,?_⟩
    change (v x).code n < δ/3
    rw [←decode_dist]
    exact hn
  · intro n x hx y hy hxy
    by_contra hne
    have h := hsep x y hxy hne
    have ht := distance_le_codes (v x) (v y) (hb x y hxy) n
    change (v x).code n < δ/3 at hx
    change (v y).code n < δ/3 at hy
    linarith
end HilbertCode
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
variable {P U Y I : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
def exactCodeMean (t : P × (I → HilbertCode κ)) : ℂ :=
  ∫ y, ∏ i, HilbertCode.representative (t.2 i,y i) ∂Λ t.1
omit [StandardBorelSpace P] [StandardBorelSpace U] [DecidableEq I] in
lemma measurable_exactCodeMean : Measurable (exactCodeMean κ Λ) := by
  have hh : StronglyMeasurable (fun t : (P × (I → HilbertCode κ)) × (I → Y) =>
      ∏ i, HilbertCode.representative (t.1.2 i,t.2 i)) := by
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    exact HilbertCode.measurable_representative.comp
      (((measurable_pi_apply i).comp measurable_fst.snd).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  exact (hh.integral_kernel_prod_right (κ := Λ.comap Prod.fst measurable_fst)
    (f := fun (t : P × (I → HilbertCode κ)) (y : I → Y) =>
      ∏ i, HilbertCode.representative (t.2 i,y i))).measurable
def exactCodeSet : Set (P × (I → HilbertCode κ)) :=
  {t | (∀ i, (t.2 i).base = u t.1 i) ∧
    (∀ i, HilbertCode.IsCanonical (t.2 i) ∧ HilbertCode.IsUnimodular (t.2 i)) ∧
    ‖exactCodeMean κ Λ t‖ = 1}
omit [DecidableEq I] in
omit [StandardBorelSpace P] in
lemma measurableSet_exactCodeSet (hu : Measurable u) : MeasurableSet (exactCodeSet κ Λ u) := by
  have hbase (i : I) : MeasurableSet {t : P × (I → HilbertCode κ) | (t.2 i).base = u t.1 i} :=
    measurableSet_eq_fun
      ((HilbertCode.measurable_base (κ := κ)).comp ((measurable_pi_apply i).comp measurable_snd))
      (((measurable_pi_apply i).comp hu).comp measurable_fst)
  have hcan (i : I) : MeasurableSet {t : P × (I → HilbertCode κ) |
      HilbertCode.IsCanonical (t.2 i) ∧ HilbertCode.IsUnimodular (t.2 i)} :=
    (HilbertCode.measurableSet_isCanonical.inter HilbertCode.measurableSet_isUnimodular).preimage
      ((measurable_pi_apply i).comp measurable_snd)
  have hb : MeasurableSet {t : P × (I → HilbertCode κ) | ∀ i, (t.2 i).base = u t.1 i} := by
    convert MeasurableSet.iInter hbase using 1
    ext t
    simp
  have hc : MeasurableSet {t : P × (I → HilbertCode κ) |
      ∀ i, HilbertCode.IsCanonical (t.2 i) ∧ HilbertCode.IsUnimodular (t.2 i)} := by
    convert MeasurableSet.iInter hcan using 1
    ext t
    simp
  exact hb.inter (hc.inter (measurableSet_eq_fun (measurable_exactCodeMean κ Λ).norm measurable_const))
abbrev ExactCodeTuple := exactCodeSet κ Λ u
lemma exactCodeTuple_branches (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) :
    ∃ C : ℕ → Set (ExactCodeTuple κ Λ u), (∀ n, MeasurableSet (C n)) ∧
      (⋃ n, C n) = Set.univ ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ n, MeasurableEmbedding (fun x : C n => x.1.1.1)) := by
  let : StandardBorelSpace (ExactCodeTuple κ Λ u) :=
    (measurableSet_exactCodeSet κ Λ u hu).standardBorel
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  refine HilbertCode.separated_branches (fun t : ExactCodeTuple κ Λ u => t.1.1)
    measurable_subtype_coe.fst (fun t => t.1.2 i₀)
    ((measurable_pi_apply i₀).comp measurable_subtype_coe.snd) ?_ 1 zero_lt_one ?_
  · intro x y hxy
    exact (x.property.1 i₀).trans ((congrArg (fun p => u p i₀) hxy).trans (y.property.1 i₀).symm)
  · intro x y hxy hne
    have hb i : (x.1.2 i).base = (y.1.2 i).base :=
      (x.property.1 i).trans ((congrArg (fun p => u p i) hxy).trans (y.property.1 i).symm)
    have hmp i : MeasurePreserving (fun z : I → Y => z i) (Λ x.1.1) (κ (x.1.2 i).base) := by
      rw [x.property.1 i]
      exact hm x.1.1 i
    have hymean : ‖exactCodeMean κ Λ (x.1.1,y.1.2)‖ = 1 := by
      rw [show (x.1.1,y.1.2) = y.1 from Prod.ext hxy rfl]
      exact y.property.2.2
    rcases HilbertCode.exact_codes_dichotomy hk (Λ x.1.1) x.1.2 y.1.2 hb
      x.property.2.1 y.property.2.1 hmp (hind x.1.1) x.property.2.2 hymean with he | hd
    · exact (hne (Subtype.ext (Prod.ext hxy he))).elim
    · exact hd i₀
end
section
open MeasureTheory Set Function
variable {P T Z : Type*} [MeasurableSpace P] [MeasurableSpace T] [MeasurableSpace Z]
lemma measurable_branch_sections (f : T → P) (g : T → Z) (hg : Measurable g)
    (d : P → Z) (hd : Measurable d) (C : ℕ → Set T)
    (hcover : (⋃ n, C n) = Set.univ)
    (hemb : ∀ n, MeasurableEmbedding (fun x : C n => f x)) :
    ∃ (D : ℕ → Set P) (s : ℕ → P → Z),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (s n)) ∧
      (∀ n p, p ∉ D n → s n p = d p) ∧
      (∀ n p, p ∈ D n → ∃ t, f t = p ∧ s n p = g t) ∧
      (∀ t, ∃ n, f t ∈ D n ∧ s n (f t) = g t) := by
  let F (n : ℕ) : C n → P := fun x => f x
  let D (n : ℕ) : Set P := Set.range (F n)
  let s (n : ℕ) := Function.extend (F n) (fun t => g t) d
  refine ⟨D,s,fun n => (hemb n).measurableSet_range,?_,?_,?_,?_⟩
  · intro n
    exact (hemb n).measurable_extend (hg.comp measurable_subtype_coe) hd
  · intro n p hp
    exact Function.extend_apply' _ _ p hp
  · intro n p hp
    obtain ⟨t,rfl⟩ := hp
    exact ⟨t,rfl,(hemb n).injective.extend_apply _ _ t⟩
  · intro t
    have ht : t ∈ ⋃ n, C n := by rw [hcover]; trivial
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ht
    exact ⟨n,⟨⟨t,hn⟩,rfl⟩,(hemb n).injective.extend_apply _ _ ⟨t,hn⟩⟩
lemma measurableSet_branched_relation [MeasurableEq Z]
    (f : T → P) (g : T → Z) (hg : Measurable g)
    (d : P → Z) (hd : Measurable d) (C : ℕ → Set T)
    (hcover : (⋃ n, C n) = Set.univ)
    (hemb : ∀ n, MeasurableEmbedding (fun x : C n => f x)) :
    MeasurableSet {pz : P × Z | ∃ t, f t = pz.1 ∧ g t = pz.2} := by
  obtain ⟨D,s,hD,hs,_,hhas,hevery⟩ := measurable_branch_sections f g hg d hd C hcover hemb
  have he : {pz : P × Z | ∃ t, f t = pz.1 ∧ g t = pz.2} =
      ⋃ n, {pz : P × Z | pz.1 ∈ D n ∧ s n pz.1 = pz.2} := by
    ext pz
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨t,hf,hg⟩
      obtain ⟨n,hn,he⟩ := hevery t
      exact ⟨n,hf ▸ hn,by rw [←hf,he,hg]⟩
    · rintro ⟨n,hn,he⟩
      obtain ⟨t,hf,hg⟩ := hhas n pz.1 hn
      exact ⟨t,hf,hg.symm.trans he⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (hD n).preimage measurable_fst |>.inter
    (measurableSet_eq_fun ((hs n).comp measurable_fst) measurable_snd)
end
section
open MeasureTheory ProbabilityTheory Set Topology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
abbrev RationalSpanKey := List ((ℚ × ℚ) × ℕ)
variable {P U Y : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]
  {u : P → U}
def MeasurableSection (v : ∀ p, Lp ℂ 2 (κ (u p))) : Prop :=
  Measurable (fun p => HilbertCode.encode (u p) (v p))
lemma MeasurableSection.zero (hu : Measurable u) :
    MeasurableSection (κ := κ) (u := u) (fun _ => 0) := by
  exact measurable_hilbert_encode u hu _ (fun _ => 0) measurable_const
    (fun _ => Lp.coeFn_zero _ _ _)
end
section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
lemma exactCode_sections (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) :
    ∃ (D : ℕ → Set P) (s : ℕ → P → I → HilbertCode κ),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (s n)) ∧
      (∀ n p i, (s n p i).base = u p i) ∧
      (∀ n p, p ∈ D n → (p,s n p) ∈ exactCodeSet κ Λ u) ∧
      (∀ n p, p ∉ D n → s n p = fun i => HilbertCode.encode (u p i) 0) ∧
      (∀ t ∈ exactCodeSet κ Λ u, ∃ n, t.1 ∈ D n ∧ s n t.1 = t.2) := by
  let T := ExactCodeTuple κ Λ u
  obtain ⟨C,_,hcover,_,hemb⟩ := exactCodeTuple_branches κ Λ u hu hk hm hind
  let d : P → I → HilbertCode κ := fun p i => HilbertCode.encode (u p i) 0
  have hd : Measurable d := by
    apply measurable_pi_iff.mpr
    intro i
    exact MeasurableSection.zero ((measurable_pi_apply i).comp hu)
  obtain ⟨D,s,hD,hs,hzero,hhas,hevery⟩ := measurable_branch_sections
    (fun t : T => t.1.1) (fun t : T => t.1.2) measurable_subtype_coe.snd d hd C hcover hemb
  have hmem (n) (p) (hp : p ∈ D n) : (p,s n p) ∈ exactCodeSet κ Λ u := by
    obtain ⟨t,ht,hs⟩ := hhas n p hp
    rw [hs,←ht]
    exact t.property
  refine ⟨D,s,hD,hs,?_,hmem,hzero,?_⟩
  · intro n p i
    by_cases hp : p ∈ D n
    · exact (hmem n p hp).1 i
    · rw [hzero n p hp]
      rfl
  · intro t ht
    exact hevery ⟨t,ht⟩
lemma measurableSet_exactCodeSlot (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) (i : I) :
    MeasurableSet {pz : P × HilbertCode κ | ∃ a : I → HilbertCode κ,
      (pz.1,a) ∈ exactCodeSet κ Λ u ∧ a i = pz.2} := by
  obtain ⟨C,_,hcover,_,hemb⟩ := exactCodeTuple_branches κ Λ u hu hk hm hind
  have hd : Measurable (fun p : P => HilbertCode.encode (u p i) (0 : Lp ℂ 2 (κ (u p i)))) :=
    MeasurableSection.zero ((measurable_pi_apply i).comp hu)
  have h := measurableSet_branched_relation
    (fun t : ExactCodeTuple κ Λ u => t.1.1) (fun t : ExactCodeTuple κ Λ u => t.1.2 i)
    ((measurable_pi_apply i).comp measurable_subtype_coe.snd) _ hd C hcover hemb
  convert h using 1
  ext pz
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨⟨(pz.1,a),ha⟩,rfl,he⟩
  · rintro ⟨t,ht,he⟩
    exact ⟨t.1.2,by rw [←ht]; exact t.property,he⟩
end
section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate
local instance instMeasurableSpaceCircle_circleLp : MeasurableSpace Circle := inferInstanceAs (MeasurableSpace (Submonoid.unitSphere ℂ))
local instance instBorelSpaceCircle_circleLp : BorelSpace Circle := inferInstanceAs (BorelSpace (Submonoid.unitSphere ℂ))
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
lemma circle_memLp (f : X → Circle) (hf : Measurable f) :
    MemLp (fun x => (f x : ℂ)) 2 μ :=
  MemLp.of_bound (measurable_subtype_coe.comp hf).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (Circle.norm_coe (f x)).le)
def circleLp (f : X → Circle) (hf : Measurable f) : Lp ℂ 2 μ :=
  (circle_memLp μ f hf).toLp (fun x => (f x : ℂ))
lemma circleLp_coe (f : X → Circle) (hf : Measurable f) :
    circleLp μ f hf =ᵐ[μ] (fun x => (f x : ℂ)) := MemLp.coeFn_toLp _
lemma circleLp_norm [IsProbabilityMeasure μ] (f : X → Circle) (hf : Measurable f) :
    ‖circleLp μ f hf‖ = 1 := by
  have hn : ∀ᵐ x ∂μ, ‖circleLp μ f hf x‖ = ‖(1 : ℂ)‖ := by
    filter_upwards [circleLp_coe μ f hf] with x hx
    rw [hx,Circle.norm_coe,norm_one]
  rw [Lp.norm_def,eLpNorm_congr_norm_ae hn,eLpNorm_const (1 : ℂ) (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
  simp
lemma circleLp_ne_zero [IsProbabilityMeasure μ] (f : X → Circle) (hf : Measurable f) :
    circleLp μ f hf ≠ 0 := by
  intro h
  have hn := circleLp_norm μ f hf
  simp only [h,norm_zero,zero_ne_one] at hn
end
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
omit [DecidableEq I] in
lemma normalized_exact_codes (p : P)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (f : I → Y → Circle) (hf : ∀ i, Measurable (f i)) (c : Circle)
    (he : ∀ᵐ y ∂Λ p, ∏ i, f i (y i) = c) :
    ∃ (a : I → HilbertCode κ) (d : I → ℂ), (p,a) ∈ exactCodeSet κ Λ u ∧
      ∀ i, ‖d i‖ = 1 ∧ a i = HilbertCode.encode (u p i)
        (d i • circleLp (κ (u p i)) (f i) (hf i)) := by
  have hc (i) := exists_rayCanonical (hilbertTests (κ (u p i)))
    (hilbertTests_dense (κ (u p i))) (circleLp_ne_zero (κ (u p i)) (f i) (hf i))
  choose d hd hdcan using hc
  let a : I → HilbertCode κ := fun i => HilbertCode.encode (u p i)
    (d i • circleLp (κ (u p i)) (f i) (hf i))
  have hrepr (i) : (fun y => HilbertCode.representative (a i,y)) =ᵐ[κ (u p i)]
      (fun y => d i * (f i y : ℂ)) := by
    filter_upwards [HilbertCode.representative_eq_decode (a i),
      Lp.coeFn_smul (d i) (circleLp (κ (u p i)) (f i) (hf i)),
      circleLp_coe (κ (u p i)) (f i) (hf i)] with y h1 h2 h3
    change HilbertCode.representative (a i,y) =
      (HilbertCode.decode (HilbertCode.encode (u p i) (d i • circleLp (κ (u p i)) (f i) (hf i))) : Lp ℂ 2 (κ (u p i))) y at h1
    rw [HilbertCode.decode_encode] at h1
    exact h1.trans (h2.trans (congrArg (d i * ·) h3))
  have heprod : (fun y => ∏ i, HilbertCode.representative (a i,y i)) =ᵐ[Λ p]
      (fun _ => (∏ i, d i) * (c : ℂ)) := by
    filter_upwards [ae_all_iff.mpr (fun i => (hm i).quasiMeasurePreserving.ae_eq_comp (hrepr i)),he]
      with y hy he
    have hcoe : (∏ i, (f i (y i) : ℂ)) = (c : ℂ) :=
      (map_prod Circle.coeHom (fun i => f i (y i)) Finset.univ).symm.trans
        (congrArg (fun z : Circle => (z : ℂ)) he)
    calc
      (∏ i, HilbertCode.representative (a i,y i)) = ∏ i, d i * (f i (y i) : ℂ) :=
        Finset.prod_congr rfl (fun i _ => hy i)
      _ = (∏ i, d i) * (∏ i, (f i (y i) : ℂ)) := Finset.prod_mul_distrib
      _ = (∏ i, d i) * (c : ℂ) := congrArg ((∏ i, d i) * ·) hcoe
  refine ⟨a,d,⟨fun _ => rfl,?_,?_⟩,fun i => ⟨hd i,rfl⟩⟩
  · intro i
    constructor
    · change RayCanonical (hilbertTests (κ (u p i)))
        (HilbertCode.decode (HilbertCode.encode (u p i) (d i • circleLp (κ (u p i)) (f i) (hf i))))
      rw [HilbertCode.decode_encode]
      exact hdcan i
    · change ∀ᵐ y ∂κ (u p i), ‖HilbertCode.representative (a i,y)‖ = 1
      filter_upwards [hrepr i] with y hy
      rw [hy,norm_mul,hd i,Circle.norm_coe,one_mul]
  · change ‖∫ y, ∏ i, HilbertCode.representative (a i,y i) ∂Λ p‖ = 1
    rw [integral_congr_ae heprod,integral_const]
    simp only [probReal_univ,one_smul,norm_mul,norm_prod,hd,Finset.prod_const_one,
      Circle.norm_coe,one_mul]
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
def circleOfValue (z : ℂ) : Circle := by
  classical
  exact ⟨if ‖z‖ = 1 then z else 1, by
    split_ifs with h
    · exact mem_sphere_zero_iff_norm.mpr h
    · exact mem_sphere_zero_iff_norm.mpr (norm_one : ‖(1 : ℂ)‖ = 1)⟩
lemma circleOfValue_coe {z : ℂ} (h : ‖z‖ = 1) : (circleOfValue z : ℂ) = z := by
  classical
  change (if ‖z‖ = 1 then z else (1 : ℂ)) = z
  exact if_pos h
lemma measurable_circleOfValue : Measurable circleOfValue := by
  classical
  apply Measurable.subtype_mk
  exact measurable_id.ite (measurableSet_eq_fun measurable_norm measurable_const) measurable_const
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
namespace HilbertCode
variable {κ}
def circleRep (q : HilbertCode κ) (y : Y) : Circle := circleOfValue (representative (κ := κ) (q,y))
lemma circleRep_coe (q : HilbertCode κ) (y : Y)
    (h : ‖representative (κ := κ) (q,y)‖ = 1) :
    (circleRep (κ := κ) q y : ℂ) = representative (κ := κ) (q,y) :=
  circleOfValue_coe (z := representative (κ := κ) (q,y)) h
lemma measurable_circleRep : Measurable (fun qy : HilbertCode κ × Y => circleRep qy.1 qy.2) :=
  measurable_circleOfValue.comp measurable_representative
lemma measurable_circleRep_fixed (q : HilbertCode κ) : Measurable (circleRep (κ := κ) q) := by
  have h : Measurable (fun y : Y => (q,y)) := measurable_const.prodMk measurable_id
  have hh : Measurable (fun y : Y => representative (κ := κ) (q,y)) :=
    (measurable_representative (κ := κ)).comp h
  exact measurable_circleOfValue.comp hh
lemma circleRep_ae (q : HilbertCode κ) (hq : IsUnimodular q) :
    (fun y => (circleRep (κ := κ) q y : ℂ)) =ᵐ[κ q.base] (fun y => representative (κ := κ) (q,y)) :=
  hq.mono fun _ h => circleOfValue_coe h
lemma circleLp_circleRep (q : HilbertCode κ) (hq : IsUnimodular q) :
    circleLp (κ q.base) (circleRep (κ := κ) q) (measurable_circleRep_fixed (κ := κ) q) = q.decode := by
  apply Lp.ext
  exact (circleLp_coe (κ q.base) (circleRep (κ := κ) q) (measurable_circleRep_fixed (κ := κ) q)).trans
    ((circleRep_ae (κ := κ) q hq).trans (representative_eq_decode q))
end HilbertCode
omit [DecidableEq I] in
lemma exactCode_circle_tuple {p : P} {a : I → HilbertCode κ}
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (ha : (p,a) ∈ exactCodeSet κ Λ u) :
    ∃ c : Circle, ∀ᵐ y ∂Λ p, ∏ i, HilbertCode.circleRep (κ := κ) (a i) (y i) = c := by
  let c : Circle := ⟨exactCodeMean κ Λ (p,a),mem_sphere_zero_iff_norm.mpr ha.2.2⟩
  have hn (i) : ∀ᵐ y ∂Λ p, ‖HilbertCode.representative (κ := κ) (a i,y i)‖ = 1 := by
    have h : ∀ᵐ y ∂κ (u p i), ‖HilbertCode.representative (κ := κ) (a i,y)‖ = 1 := by
      rw [←ha.1 i]
      exact (ha.2.1 i).2
    exact (hm i).quasiMeasurePreserving.ae h
  have hnp : ∀ᵐ y ∂Λ p, ‖∏ i, HilbertCode.representative (κ := κ) (a i,y i)‖ = 1 :=
    HilbertCode.ae_norm_prod_representative (κ := κ) (Λ p) a hn
  have hmean : ‖∫ y, ∏ i, HilbertCode.representative (κ := κ) (a i,y i) ∂Λ p‖ = 1 := ha.2.2
  have he : (fun y => ∏ i, HilbertCode.representative (κ := κ) (a i,y i)) =ᵐ[Λ p]
      (fun _ => exactCodeMean κ Λ (p,a)) :=
    ae_eq_mean_of_norm_mean_eq_one (μ := Λ p) _ hnp hmean
  refine ⟨c,?_⟩
  filter_upwards [he,ae_all_iff.mpr hn] with y hy hn
  apply Circle.coe_injective
  change ((∏ i, HilbertCode.circleRep (κ := κ) (a i) (y i) : Circle) : ℂ) = exactCodeMean κ Λ (p,a)
  change Circle.coeHom (∏ i, HilbertCode.circleRep (κ := κ) (a i) (y i)) = _
  rw [map_prod]
  exact (Finset.prod_congr rfl (fun i _ => HilbertCode.circleRep_coe (κ := κ) (a i) (y i) (hn i))).trans hy
end
namespace HilbertCode
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]
abbrev UnitCode (κ : Kernel U Y) [IsMarkovKernel κ] := {q : HilbertCode κ // q.IsUnimodular}
lemma unitCode_exists_coefficient (q : UnitCode κ) : ∃ n, coefficient q.val n ≠ 0 := by
  have hne : q.val.decode ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_decode_eq_one q.property]; norm_num)
  simpa only [coefficient_eq] using exists_inner_ne_zero_of_dense
    (hilbertTests (κ q.val.base)) (hilbertTests_dense _) hne
def firstCoefficient (q : UnitCode κ) : ℕ := Nat.find (unitCode_exists_coefficient q)
def unitPhase (q : UnitCode κ) : ℂ :=
  (‖coefficient q.val (firstCoefficient q)‖ : ℂ) / coefficient q.val (firstCoefficient q)
lemma measurable_unitPhase : Measurable (unitPhase (κ := κ)) := by
  have hm : Measurable (fun q : UnitCode κ => coefficient q.val (firstCoefficient q)) :=
    Measurable.find (fun n => (measurable_coefficient n).comp measurable_subtype_coe)
      (fun n => (measurableSet_eq_fun ((measurable_coefficient n).comp measurable_subtype_coe)
        measurable_const).compl) unitCode_exists_coefficient
  exact (Complex.continuous_ofReal.measurable.comp hm.norm).div hm
lemma unitPhase_norm (q : UnitCode κ) : ‖unitPhase q‖ = 1 := by
  have hz : coefficient q.val (firstCoefficient q) ≠ 0 := Nat.find_spec (unitCode_exists_coefficient q)
  simp only [unitPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact div_self (norm_ne_zero_iff.mpr hz)
lemma unitPhase_canonical (q : UnitCode κ) :
    RayCanonical (hilbertTests (κ q.val.base)) (unitPhase q • q.val.decode) := by
  have hz : coefficient q.val (firstCoefficient q) ≠ 0 := Nat.find_spec (unitCode_exists_coefficient q)
  refine ⟨firstCoefficient q,?_,?_,?_⟩
  · intro n hn
    rw [inner_smul_right,←coefficient_eq]
    rw [not_ne_iff.mp (Nat.find_min (unitCode_exists_coefficient q) hn),mul_zero]
  · rw [inner_smul_right,←coefficient_eq]
    unfold unitPhase
    rw [div_mul_cancel₀ _ hz,Complex.ofReal_re]
    exact norm_pos_iff.mpr hz
  · rw [inner_smul_right,←coefficient_eq]
    unfold unitPhase
    rw [div_mul_cancel₀ _ hz,Complex.ofReal_im]
def normalizeUnit (q : UnitCode κ) : HilbertCode κ := encode q.val.base (unitPhase q • q.val.decode)
lemma normalizeUnit_canonical (q : UnitCode κ) : (normalizeUnit q).IsCanonical := by
  change RayCanonical _ (decode (encode _ _))
  rw [decode_encode]
  exact unitPhase_canonical q
lemma normalizeUnit_representative (q : UnitCode κ) :
    (fun y => representative (normalizeUnit q,y)) =ᵐ[κ q.val.base]
      fun y => unitPhase q * representative (q.val,y) := by
  have hr := representative_eq_decode (normalizeUnit q)
  change (fun y => representative (normalizeUnit q,y)) =ᵐ[κ q.val.base]
    fun y => (decode (encode _ (unitPhase q • q.val.decode)) : Lp ℂ 2 (κ q.val.base)) y at hr
  rw [decode_encode] at hr
  filter_upwards [hr,Lp.coeFn_smul (unitPhase q) q.val.decode,representative_eq_decode q.val]
    with y h1 h2 h3
  exact h1.trans (h2.trans (congrArg (unitPhase q * ·) h3.symm))
lemma normalizeUnit_unimodular (q : UnitCode κ) : (normalizeUnit q).IsUnimodular := by
  filter_upwards [normalizeUnit_representative q,q.property] with y h1 h2
  rw [h1,norm_mul,unitPhase_norm,h2,mul_one]
lemma measurable_normalizeUnit : Measurable (normalizeUnit (κ := κ)) := by
  apply measurable_hilbert_encode (fun q : UnitCode κ => q.val.base)
    (measurable_base.comp measurable_subtype_coe) _
    (fun qy => unitPhase qy.1 * representative (qy.1.val,qy.2))
  · exact (measurable_unitPhase.comp measurable_fst).mul
      (measurable_representative.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
  · intro q
    filter_upwards [Lp.coeFn_smul (unitPhase q) q.val.decode,representative_eq_decode q.val]
      with y h1 h2
    exact h1.trans (congrArg (unitPhase q * ·) h2.symm)
def transportRaw (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) : HilbertCode κ :=
  encode (F q.base) (circleLp (κ (F q.base)) (circleRep (κ := κ) q ∘ E.symm)
    ((measurable_circleRep_fixed q).comp E.symm.measurable))
lemma transportRaw_representative (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) :
    (fun y => representative (transportRaw F E q,y)) =ᵐ[κ (F q.base)]
      (fun y => (circleRep (κ := κ) q (E.symm y) : ℂ)) := by
  have h := representative_eq_decode (transportRaw F E q)
  change (fun y => representative (transportRaw F E q,y)) =ᵐ[κ (F q.base)]
    (decode (encode _ _) : Y → ℂ) at h
  rw [decode_encode] at h
  exact h.trans (circleLp_coe _ _ _)
lemma transportRaw_unimodular (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) :
    (transportRaw F E q).IsUnimodular := by
  filter_upwards [transportRaw_representative F E q] with y hy
  rw [hy,Circle.norm_coe]
lemma measurable_circleRep_comp (E : Y ≃ᵐ Y) :
    Measurable (fun qy : HilbertCode κ × Y => circleRep (κ := κ) qy.1 (E.symm qy.2)) := by
  have hm : Measurable (fun qy : HilbertCode κ × Y => (qy.1,E.symm qy.2)) :=
    measurable_fst.prodMk (E.symm.measurable.comp measurable_snd)
  have hr : Measurable (fun qy : HilbertCode κ × Y => representative (κ := κ) (qy.1,E.symm qy.2)) :=
    (measurable_representative (κ := κ)).comp hm
  exact measurable_circleOfValue.comp hr
lemma measurable_transportRaw (F : U → U) (hF : Measurable F) (E : Y ≃ᵐ Y) :
    Measurable (transportRaw (κ := κ) F E) := by
  unfold transportRaw
  apply measurable_hilbert_encode (κ := κ) (fun q : HilbertCode κ => F q.base)
    (hF.comp (measurable_base (κ := κ)))
    (fun q => circleLp (κ (F q.base)) (circleRep (κ := κ) q ∘ E.symm)
      ((measurable_circleRep_fixed q).comp E.symm.measurable))
    (fun qy : HilbertCode κ × Y => (circleRep (κ := κ) qy.1 (E.symm qy.2) : ℂ))
  · exact measurable_subtype_coe.comp (measurable_circleRep_comp (κ := κ) E)
  · intro q
    exact circleLp_coe _ _ _
def transport (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) : HilbertCode κ :=
  normalizeUnit ⟨transportRaw F E q,transportRaw_unimodular F E q⟩
lemma transport_base (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) :
    (transport F E q).base = F q.base := rfl
lemma transport_canonical (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) :
    (transport F E q).IsCanonical := normalizeUnit_canonical _
lemma transport_unimodular (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) :
    (transport F E q).IsUnimodular := normalizeUnit_unimodular _
lemma measurable_transport (F : U → U) (hF : Measurable F) (E : Y ≃ᵐ Y) :
    Measurable (transport (κ := κ) F E) :=
  measurable_normalizeUnit.comp (Measurable.subtype_mk (measurable_transportRaw F hF E))
lemma transport_representative (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ)
    (hq : q.IsUnimodular)
    (hE : MeasurePreserving E (κ q.base) (κ (F q.base))) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (fun y => representative (transport F E q,y)) =ᵐ[κ (F q.base)]
      (fun y => c * representative (q,E.symm y)) := by
  let r : UnitCode κ := ⟨transportRaw F E q,transportRaw_unimodular F E q⟩
  refine ⟨unitPhase r,unitPhase_norm r,?_⟩
  have hinv := MeasurePreserving.symm E hE
  have hrep := hinv.quasiMeasurePreserving.ae (circleRep_ae q hq)
  filter_upwards [normalizeUnit_representative r,transportRaw_representative F E q,hrep]
    with y h1 h2 h3
  exact h1.trans (congrArg (unitPhase r * ·) (h2.trans h3))
lemma transport_inverse (F : U ≃ᵐ U) (E : Y ≃ᵐ Y) (q : HilbertCode κ)
    (hq : q.IsUnimodular) (hc : q.IsCanonical)
    (hE : MeasurePreserving E (κ q.base) (κ (F q.base))) :
    transport F.symm E.symm (transport F E q) = q := by
  have hinv : MeasurePreserving E.symm (κ (transport F E q).base)
      (κ (F.symm (transport F E q).base)) := by
    simpa only [transport_base,F.symm_apply_apply] using MeasurePreserving.symm E hE
  obtain ⟨c,hc1,hr⟩ := transport_representative F E q hq hE
  obtain ⟨d,hd1,hs⟩ := transport_representative F.symm E.symm (transport F E q)
    (transport_unimodular F E q) hinv
  have hs' : (fun y => representative (transport F.symm E.symm (transport F E q),y)) =ᵐ[κ q.base]
      (fun y => d * representative (transport F E q,E y)) := by
    simpa only [transport_base,F.symm_apply_apply,MeasurableEquiv.symm_symm] using hs
  apply eq_of_decode_smul (by simp only [transport_base,F.symm_apply_apply])
    (transport_canonical _ _ _) hc (a := d*c) (by rw [norm_mul,hd1,hc1,mul_one])
  simp only [transport_base,F.symm_apply_apply]
  filter_upwards [hs',hE.quasiMeasurePreserving.ae hr] with y h1 h2
  rw [h1,h2,E.symm_apply_apply,mul_assoc]
end HilbertCode
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
omit [IsMarkovKernel Λ] in
lemma exactCode_transport (F : U → U) (E : Y ≃ᵐ Y) (p p' : P)
    (hu : ∀ i, u p' i = F (u p i))
    (hκ : ∀ i, MeasurePreserving E (κ (u p i)) (κ (F (u p i))))
    (hΛ : MeasurePreserving (fun y : I → Y => fun i => E (y i)) (Λ p) (Λ p'))
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (q : I → HilbertCode κ) (hq : (p,q) ∈ exactCodeSet κ Λ u) :
    (p',fun i => HilbertCode.transport F E (q i)) ∈ exactCodeSet κ Λ u := by
  classical
  have hkq (i) : MeasurePreserving E (κ (q i).base) (κ (F (q i).base)) := by
    rw [hq.1 i]; exact hκ i
  choose c hc hrep using fun i => HilbertCode.transport_representative F E (q i) (hq.2.1 i).2 (hkq i)
  refine ⟨fun i => by rw [HilbertCode.transport_base,hq.1 i,hu i],
    fun i => ⟨HilbertCode.transport_canonical _ _ _,HilbertCode.transport_unimodular _ _ _⟩,?_⟩
  have hr (i) : ∀ᵐ y ∂Λ p,
      HilbertCode.representative (HilbertCode.transport F E (q i),E (y i)) =
      c i * HilbertCode.representative (q i,y i) := by
    have hh := (hkq i).quasiMeasurePreserving.ae (hrep i)
    have hh' : ∀ᵐ y ∂κ (u p i),
        HilbertCode.representative (HilbertCode.transport F E (q i),E y) =
          c i * HilbertCode.representative (q i,y) := by
      rw [←hq.1 i]
      simpa only [E.symm_apply_apply] using hh
    exact (hm i).quasiMeasurePreserving.ae hh'
  have he : (fun y : I → Y => ∏ i, HilbertCode.representative
      (HilbertCode.transport F E (q i),E (y i))) =ᵐ[Λ p]
      (fun y => (∏ i, c i) * ∏ i, HilbertCode.representative (q i,y i)) := by
    filter_upwards [ae_all_iff.mpr hr] with y hy
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hy i)
  have hmeas : AEStronglyMeasurable (fun y : I → Y => ∏ i,
      HilbertCode.representative (HilbertCode.transport F E (q i),y i)) (Λ p') := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    exact HilbertCode.measurable_representative.comp (measurable_const.prodMk (measurable_pi_apply i))
  change ‖∫ y, ∏ i, HilbertCode.representative (HilbertCode.transport F E (q i),y i) ∂Λ p'‖ = 1
  rw [←hΛ.hasLaw.integral_comp hmeas]
  simp only [Function.comp_def]
  rw [integral_congr_ae he,integral_const_mul,norm_mul]
  have hn : ‖∏ i, c i‖ = 1 := by rw [norm_prod]; simp only [hc,Finset.prod_const_one]
  rw [hn,one_mul]
  exact hq.2.2
end Rokhlin
end
end OAI
namespace OAI
noncomputable section
namespace Rokhlin
section
open MeasureTheory ProbabilityTheory
universe u
namespace ArrayObjects
section
structure StandardSpace where
  α : Type u
  measurableSpace : MeasurableSpace α
  standardBorel : @StandardBorelSpace α measurableSpace
  nonempty : Nonempty α
instance : CoeSort StandardSpace (Type u) := ⟨StandardSpace.α⟩
instance (S : StandardSpace) : MeasurableSpace S := S.measurableSpace
instance (S : StandardSpace) : StandardBorelSpace S := S.standardBorel
instance (S : StandardSpace) : Nonempty S := S.nonempty
abbrev Index (I : Type u) (n : ℕ) := Fin n → I
abbrev Arr (I Y : Type u) (n : ℕ) := Index I n → Y
abbrev amap {I Y Z : Type u} (f : Y → Z) (n : ℕ) : Arr I Y n → Arr I Z n :=
  fun y v => f (y v)
abbrev plane {I Y : Type u} (n : ℕ) (a : Fin (n + 1)) (i : I) :
    Arr I Y (n + 1) → Arr I Y n := fun y v => y (a.insertNth i v)
abbrev planes {I Y : Type u} (n : ℕ) (J : Finset I) :
    Arr I Y (n + 1) → (j : J) → Arr I Y n :=
  fun y j => plane n (Fin.last n) j y
def zeroEquiv (I Y : Type u) [MeasurableSpace Y] : Arr I Y 0 ≃ᵐ Y where
  toFun y := y Fin.elim0
  invFun y := fun _ => y
  left_inv y := by funext v; exact congrArg y (Subsingleton.elim _ _)
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr (fun _ => measurable_id)
lemma measurable_amap {I Y Z : Type u}
    [MeasurableSpace Y] [MeasurableSpace Z] {f : Y → Z} (hf : Measurable f) (n : ℕ) :
    Measurable (amap (I := I) f n) :=
  measurable_pi_iff.mpr (fun _ => hf.comp (measurable_pi_apply _))
lemma measurable_plane {I Y : Type u} [MeasurableSpace Y]
    (n : ℕ) (a : Fin (n + 1)) (i : I) : Measurable (plane (Y := Y) n a i) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
lemma measurable_planes {I Y : Type u} [MeasurableSpace Y]
    (n : ℕ) (J : Finset I) : Measurable (planes (Y := Y) n J) :=
  measurable_pi_iff.mpr (fun _ => measurable_plane _ _ _)
@[simp] lemma amap_id {I Y : Type u} (n : ℕ) : amap (I := I) (id : Y → Y) n = id := rfl
@[simp] lemma amap_comp {I X Y Z : Type u} (g : Y → Z) (f : X → Y) (n : ℕ) :
    amap (I := I) (g ∘ f) n = amap g n ∘ amap f n := rfl
@[simp] lemma plane_amap {I Y Z : Type u} (f : Y → Z) (n : ℕ)
    (a : Fin (n + 1)) (i : I) :
    plane n a i ∘ amap f (n + 1) = amap f n ∘ plane n a i := rfl
variable (I : Type u) [Fintype I]
structure InitialLaws (X : StandardSpace.{u}) (T : X ≃ᵐ X) where
  law : (n : ℕ) → Measure (Arr I X n)
  probability : ∀ n, IsProbabilityMeasure (law n)
  invariant : ∀ n, MeasurePreserving (amap T n) (law n) (law n)
  consistent : ∀ n (a : Fin (n + 1)) i,
    (law (n + 1)).map (plane n a i) = law n
  proper : ∀ n (J : Finset I), J ≠ Finset.univ →
    (law (n + 1)).map (planes n J) = Measure.pi (fun _ : J => law n)
instance {X : StandardSpace.{u}} {T : X ≃ᵐ X} (base : InitialLaws I X T) (n : ℕ) : IsProbabilityMeasure (base.law n) := base.probability n
structure Object {X : StandardSpace.{u}} {T : X ≃ᵐ X} (base : InitialLaws I X T) where
  Y : StandardSpace.{u}
  U : StandardSpace.{u}
  timeY : Y ≃ᵐ Y
  timeU : U ≃ᵐ U
  x : Y → X
  par : Y → U
  measurable_x : Measurable x
  measurable_par : Measurable par
  time_x : x ∘ timeY = T ∘ x
  time_par : par ∘ timeY = timeU ∘ par
  law : (n : ℕ) → Measure (Arr I Y n)
  probability : ∀ n, IsProbabilityMeasure (law n)
  invariant : ∀ n, MeasurePreserving (amap timeY n) (law n) (law n)
  over_base : ∀ n, (law n).map (amap x n) = base.law n
  consistent : ∀ n (a : Fin (n + 1)) i,
    (law (n + 1)).map (plane n a i) = law n
  proper : ∀ n (J : Finset I), J ≠ Finset.univ →
    (law (n + 1)).map (planes n J) = Measure.pi (fun _ : J => law n)
  conditional : ∀ n (J : Finset I), J ≠ Finset.univ →
    condDistrib (planes n J) (amap par (n + 1)) (law (n + 1))
      =ᵐ[(law (n + 1)).map (amap par (n + 1))]
    fun p => Measure.pi (fun j : J =>
      condDistrib (id : Arr I Y n → Arr I Y n) (amap par n) (law n)
        (plane n (Fin.last n) j p))
  local_independent : IndepFun x par ((law 0).map (zeroEquiv I Y))
instance {X : StandardSpace.{u}} {T : X ≃ᵐ X} {base : InitialLaws I X T} (M : Object I base) (n : ℕ) : IsProbabilityMeasure (M.law n) := M.probability n
end
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
end ArrayObjects
open scoped InnerProductSpace
namespace ArrayObjects.Object
open scoped ENNReal
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T}
def IsSaturated (M : Object I base) : Prop :=
  (∀ (n : ℕ) (J : Finset I), J ≠ Finset.univ →
    condDistrib (fun (y : Arr I M.Y (n + 2)) (j : J) => plane (n + 1) 0 (j : I) y)
      (amap M.par (n + 2)) (M.law (n + 2))
      =ᵐ[(M.law (n + 2)).map (amap M.par (n + 2))]
    fun q => Measure.pi fun j : J =>
      condDistrib (id : Arr I M.Y (n + 1) → Arr I M.Y (n + 1)) (amap M.par (n + 1)) (M.law (n + 1))
        (plane (n + 1) 0 (j : I) q)) ∧
  (∀ (a : I) (J : Finset I), J ≠ Finset.univ →
    condDistrib (planes 1 J) (plane 1 0 a) ((M.law 2).map (amap M.par 2))
      =ᵐ[(M.law 1).map (amap M.par 1)]
    fun q => Measure.pi fun j : J =>
      condDistrib (id : Arr I M.U 1 → Arr I M.U 1) (plane 0 0 a) ((M.law 1).map (amap M.par 1))
        (planes 0 J q j)) ∧
  (∀ (a j : I) (f : I → Arr I M.U 1 × Arr I M.Y 0 → ℂ),
    (∀ i, Measurable (f i)) → (∀ i q, ‖f i q‖ = 1) →
    (∀ᵐ q ∂(M.law 1).map (amap M.par 1),
      (∀ i, Measurable (fun z => f i (q, z))) ∧ (∀ i z, ‖f i (q, z)‖ = 1) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ y ∂condDistrib (id : Arr I M.Y 1 → Arr I M.Y 1) (amap M.par 1) (M.law 1) q,
        (Finset.univ.prod fun i => f i (q, plane 0 0 i y)) = z) →
    ∀ᵐ e ∂(M.law 2).map (amap M.par 2),
      ∃ h : I → Arr I M.Y 0 → ℂ,
        ((∀ i, Measurable (h i)) ∧ (∀ i z, ‖h i z‖ = 1) ∧
          ∃ z : ℂ, ‖z‖ = 1 ∧
            ∀ᵐ y ∂condDistrib (id : Arr I M.Y 1 → Arr I M.Y 1) (amap M.par 1) (M.law 1) (plane 1 (Fin.last 1) j e),
              (Finset.univ.prod fun i => h i (plane 0 0 i y)) = z) ∧
        ∀ᵐ z ∂condDistrib (id : Arr I M.Y 0 → Arr I M.Y 0) (amap M.par 0) (M.law 0)
            (plane 0 0 a (plane 1 (Fin.last 1) j e)),
          h a z = f j (plane 1 0 a e, z))
end ArrayObjects.Object
namespace KernelTests
variable {Ω U B : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
omit [Nonempty B] in
lemma ae_eq_of_evaluations (ν : Measure U) [IsFiniteMeasure ν]
    (κ η : Kernel U B) [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : ∀ S : Set B, MeasurableSet S →
      (fun u => κ u S) =ᵐ[ν] (fun u => η u S)) : κ =ᵐ[ν] η := by
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro A S hA hS
  rw [Measure.compProd_apply_prod hA hS, Measure.compProd_apply_prod hA hS]
  exact lintegral_congr_ae ((h S hS).filter_mono ae_restrict_le)
lemma hasCondDistrib_of_indicators (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → U) (O : Ω → B) (hE : Measurable E) (hO : Measurable O)
    (κ : Kernel U B) [IsMarkovKernel κ]
    (h : ∀ S : Set B, MeasurableSet S →
      μ⟦O ⁻¹' S | MeasurableSpace.comap E inferInstance⟧ =ᵐ[μ]
        fun ω => (κ (E ω)).real S) : HasCondDistrib O E κ μ := by
  have he : condDistrib O E μ =ᵐ[μ.map E] κ := by
    apply ae_eq_of_evaluations
    intro S hS
    apply (ae_map_iff hE.aemeasurable
      (measurableSet_eq_fun ((condDistrib O E μ).measurable_coe hS) (κ.measurable_coe hS))).mpr
    filter_upwards [condDistrib_ae_eq_condExp hE hO hS, h S hS] with ω h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h1.trans h2)
  exact ⟨(hE.prodMk hO).aemeasurable,
    (compProd_map_condDistrib hO.aemeasurable).symm.trans (Measure.compProd_congr he)⟩
end KernelTests
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FiniteKernel
variable {ι X : Type*} {Y : ι → Type*}
  [Fintype ι] [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]
noncomputable def pi (κ : ∀ i, Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel X (∀ i, Y i) where
  toFun x := Measure.pi (fun i => κ i x)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _ => (κ i).measurable_coe (hs i (Set.mem_univ i)))
@[simp] theorem pi_apply (κ : ∀ i, Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)] (x : X) :
    pi κ x = Measure.pi (fun i => κ i x) := rfl
instance (κ : ∀ i, Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (pi κ) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩
@[simp] theorem pi_box (κ : ∀ i, Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)]
    (x : X) (s : ∀ i, Set (Y i)) :
    pi κ x (Set.pi Set.univ s) = ∏ i, κ i x (s i) := Measure.pi_pi _ _
end FiniteKernel
open MeasureTheory ProbabilityTheory
namespace ConditionalScreens
variable {Ω X Y Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {P : Measure Ω} [SFinite P]
  {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
  {κ : Kernel X Y} [IsMarkovKernel κ]
  {η : Kernel (X × Y) Z} [IsMarkovKernel η]
omit [SFinite P] [IsMarkovKernel κ] [IsMarkovKernel η] in
theorem chain (hy : HasCondDistrib y x κ P)
    (hz : HasCondDistrib z (fun ω => (x ω, y ω)) η P) :
    HasCondDistrib (fun ω => (y ω, z ω)) x (κ ⊗ₖ η) P := by
  refine ⟨hy.aemeasurable_fst.prodMk
    (hy.aemeasurable_snd.prodMk hz.aemeasurable_snd), ?_⟩
  calc
    P.map (fun ω => (x ω, y ω, z ω)) =
        (P.map (fun ω => ((x ω, y ω), z ω))).map MeasurableEquiv.prodAssoc := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hz.aemeasurable]
      rfl
    _ = ((P.map x ⊗ₘ κ) ⊗ₘ η).map MeasurableEquiv.prodAssoc := by
      rw [hz.map_eq, hy.map_eq]
    _ = P.map x ⊗ₘ (κ ⊗ₖ η) := Measure.compProd_assoc'
theorem compProd_prodMkRight (κ : Kernel X Y) [IsSFiniteKernel κ]
    (l : Kernel X Z) [IsSFiniteKernel l] :
    κ ⊗ₖ l.prodMkRight Y = κ ×ₖ l := by
  ext a s hs
  rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]
  rfl
end ConditionalScreens
open MeasureTheory ProbabilityTheory
namespace ConditionalTransport
variable {Ω Ω' A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
theorem pullback {P : Measure Ω} {Q : Measure Ω'} {f : Ω → Ω'}
    {E : Ω' → A} {O : Ω' → B} {κ : Kernel A B}
    (hf : MeasurePreserving f P Q) (hE : Measurable E)
    (h : HasCondDistrib O E κ Q) : HasCondDistrib (O ∘ f) (E ∘ f) κ P := by
  have hh := h.comp hf.hasLaw
  have he : P.map (E ∘ f) = Q.map E := by
    rw [← Measure.map_map hE hf.measurable, hf.map_eq]
  change HasLaw (fun ω => (E (f ω), O (f ω))) (P.map (E ∘ f) ⊗ₘ κ) P
  rw [he]
  exact hh
theorem recondition [StandardBorelSpace B] [Nonempty B]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → A} {D : Ω → C} {O : Ω → B}
    {κ : Kernel A B} [IsMarkovKernel κ] {η : Kernel C B} [IsMarkovKernel η]
    (hE : Measurable E) (hD : Measurable D) (hO : Measurable O)
    (h : HasCondDistrib O E κ P)
    (hfield : MeasurableSpace.comap E inferInstance = MeasurableSpace.comap D inferInstance)
    (hk : (fun ω => κ (E ω)) =ᵐ[P] fun ω => η (D ω)) : HasCondDistrib O D η P := by
  apply KernelTests.hasCondDistrib_of_indicators _ D O hD hO
  intro S hS
  have hc := ae_of_ae_map hE.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd E hO.aemeasurable h.map_eq)
  have hi := condDistrib_ae_eq_condExp (μ := P) hE hO hS
  rw [hfield] at hi
  filter_upwards [hc, hi, hk] with ω h1 h2 h3
  exact h2.symm.trans (by rw [h1, h3])
omit [MeasurableSpace Ω] in
theorem comap_le_of_factor {f : Ω → A} {g : Ω → C} {p : C → A}
    (hp : Measurable p) (h : f = p ∘ g) :
    MeasurableSpace.comap f inferInstance ≤ MeasurableSpace.comap g inferInstance := by
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hp.comap_le
end ConditionalTransport
namespace ArrayObjects.Object
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
noncomputable def ownKernel (n : ℕ) : Kernel (Arr I M.U n) (Arr I M.Y n) :=
  condDistrib id (amap M.par n) (M.law n)
instance ownKernel_markov (n : ℕ) : IsMarkovKernel (ownKernel M n) := by
  unfold ownKernel
  infer_instance
lemma ownKernel_conditional (n : ℕ) :
    HasCondDistrib id (amap M.par n) (M.ownKernel n) (M.law n) :=
  ⟨((measurable_amap M.measurable_par n).prodMk measurable_id).aemeasurable,
    (compProd_map_condDistrib measurable_id.aemeasurable).symm⟩
lemma planes_conditional (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    HasCondDistrib (planes n J) (amap M.par (n + 1))
      (FiniteKernel.pi (fun j : J => (M.ownKernel n).comap
        (plane n (Fin.last n) j) (measurable_plane _ _ _))) (M.law (n + 1)) := by
  refine ⟨((measurable_amap M.measurable_par _).prodMk (measurable_planes _ _)).aemeasurable, ?_⟩
  exact (compProd_map_condDistrib (measurable_planes n J).aemeasurable).symm.trans
    (Measure.compProd_congr (M.conditional n J hJ))
end ArrayObjects.Object
namespace ArrayObjects
variable {I : Type u}
lemma cons_snoc {n : ℕ} (c j : I) (v : Fin n → I) :
    (Fin.cons c (Fin.snoc (α := fun _ => I) v j) : Fin (n + 2) → I) =
      Fin.snoc (α := fun _ => I) (Fin.cons c v) j := by
  simpa only [show (Fin.last n).succ = Fin.last (n + 1) from rfl,
    Fin.insertNth_last'] using (Fin.insertNth_succ_cons (Fin.last n) j c v).symm
namespace Object.Rolled
variable [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
noncomputable abbrev Outside (j : I) : Finset I := by
  classical
  exact Finset.univ.erase j
variable [DecidableEq I]
abbrev RawData (n : ℕ) (j : I) :=
  Arr I M.U (n + 2) × (Outside j → Arr I M.Y (n + 1))
abbrev RevealData (R : Finset I) (n : ℕ) (j : I) :=
  RawData M n j × (R → Arr I M.Y n)
abbrev missingRow (n : ℕ) (j c : I) (y : Arr I M.Y (n + 2)) : Arr I M.Y n :=
  plane n (Fin.last n) j (plane (n + 1) 0 c y)
omit [DecidableEq I] in
lemma measurable_missingRow (n : ℕ) (j c : I) :
    Measurable (missingRow M n j c) :=
  (measurable_plane _ _ _).comp (measurable_plane _ _ _)
abbrev OldData (n : ℕ) (j : I) :=
  Arr I M.U (n + 1) × (Outside j → Arr I M.Y n)
end Object.Rolled
end ArrayObjects
namespace ArrayObjects.Object.Rolled
section
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev parents (R : Finset I) (n : ℕ) (y : Arr I M.Y (n + 1)) : R → Arr I M.Y n :=
  fun c => plane n 0 c y
lemma measurable_parents (R : Finset I) (n : ℕ) : Measurable (parents M R n) :=
  measurable_pi_iff.mpr (fun _ => measurable_plane _ _ _)
end
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev ParentOutside (R : Finset I) (n : ℕ) (j : I) :=
  Arr I M.U (n + 2) × (Outside j → R → Arr I M.Y n)
abbrev ScreenData (R : Finset I) (n : ℕ) (j : I) :=
  ParentOutside M R n j × (R → Arr I M.Y n)
end ArrayObjects.Object.Rolled
namespace ArrayObjects.Object.Rolled
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
theorem rows_conditional (hM : M.IsSaturated) (J : Finset I)
    (hJ : J ≠ Finset.univ) (n : ℕ) :
    HasCondDistrib (fun y => fun a : J => plane (n + 1) 0 (a : I) y)
      (amap M.par (n + 2))
      (FiniteKernel.pi (fun a : J => (M.ownKernel (n + 1)).comap
        (plane (n + 1) 0 (a : I)) (measurable_plane _ _ _))) (M.law (n + 2)) := by
  let _ := ‹DecidableEq I›
  have hm : Measurable (fun (y : Arr I M.Y (n + 2)) (a : J) => plane (n + 1) 0 (a : I) y) :=
    measurable_pi_iff.mpr fun a => measurable_plane _ _ _
  refine ⟨((measurable_amap M.measurable_par (n + 2)).prodMk hm).aemeasurable, ?_⟩
  exact (compProd_map_condDistrib hm.aemeasurable).symm.trans
    (Measure.compProd_congr (hM.1 n J hJ))
end ArrayObjects.Object.Rolled
namespace ArrayObjects.Object.Rolled
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
omit [DecidableEq I] in
lemma plane_first_last (n : ℕ) (a j : I) :
    plane (Y := M.Y) n 0 a ∘ plane (n + 1) (Fin.last (n + 1)) j =
      plane n (Fin.last n) j ∘ plane (n + 1) 0 a := by
  funext y v
  change y ((Fin.last (n + 1)).insertNth j ((0 : Fin (n + 1)).insertNth a v)) =
    y ((0 : Fin (n + 2)).insertNth a ((Fin.last n).insertNth j v))
  simp only [Fin.insertNth_last', Fin.insertNth_zero']
  rw [cons_snoc]
end ArrayObjects.Object.Rolled
namespace FiniteKernel
lemma map_eval {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (κ : ∀ i, Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)] (i : ι) :
    (pi κ).map (Function.eval i) = κ i := by
  ext x : 1
  rw [Kernel.map_apply _ (measurable_pi_apply i)]
  exact (measurePreserving_eval (fun j => κ j x) i).map_eq
end FiniteKernel
namespace ArrayObjects.Object
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
omit [DecidableEq I] in
lemma plane_conditional (hI : 2 ≤ Fintype.card I) (n : ℕ) (a : I) :
    HasCondDistrib (plane n (Fin.last n) a) (amap M.par (n + 1))
      ((M.ownKernel n).comap (plane n (Fin.last n) a) (measurable_plane _ _ _))
      (M.law (n + 1)) := by
  have hproper : ({a} : Finset I) ≠ Finset.univ := by
    intro he
    have hc := congrArg Finset.card he
    simp only [Finset.card_singleton, Finset.card_univ] at hc
    omega
  have h := (M.planes_conditional n {a} hproper).comp_left
    (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset I)))
  rw [FiniteKernel.map_eval] at h
  exact h
omit [DecidableEq I] in
noncomputable def parameterLaw (n : ℕ) : Measure (Arr I M.U n) :=
  (M.law n).map (amap M.par n)
omit [DecidableEq I] in
instance parameterLaw_probability (n : ℕ) : IsProbabilityMeasure (M.parameterLaw n) :=
  (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) (measurable_amap M.measurable_par n).aemeasurable
omit [DecidableEq I] in
noncomputable def parameterCoordinateKernel (a : I) :
    Kernel (Arr I M.U 0) (Arr I M.U 1) :=
  condDistrib id (plane 0 0 a) (M.parameterLaw 1)
omit [DecidableEq I] in
instance parameterCoordinateKernel_markov (a : I) :
    IsMarkovKernel (M.parameterCoordinateKernel a) := by
  unfold parameterCoordinateKernel
  infer_instance
end ArrayObjects.Object
namespace ArrayObjects.Object.Rolled
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
theorem parameter_geometry (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I)
    (a : I) (J : Finset I) (hJ : J ≠ Finset.univ) :
    HasCondDistrib (planes 1 J) (plane 1 0 a)
      (FiniteKernel.pi (fun j : J => (M.parameterCoordinateKernel a).comap
        (plane 0 0 j) (measurable_plane _ _ _))) (M.parameterLaw 2) := by
  let _ := ‹DecidableEq I›; let _ := hI
  have hmap : (M.parameterLaw 2).map (plane 1 0 a) = M.parameterLaw 1 := by
    dsimp [Object.parameterLaw]
    rw [Measure.map_map (measurable_plane 1 0 a) (measurable_amap M.measurable_par 2),
      plane_amap, ← Measure.map_map (measurable_amap M.measurable_par 1) (measurable_plane 1 0 a),
      M.consistent 1 0 a]
  refine ⟨((measurable_plane 1 0 a).prodMk (measurable_planes 1 J)).aemeasurable, ?_⟩
  refine (compProd_map_condDistrib (measurable_planes 1 J).aemeasurable).symm.trans ?_
  apply Measure.compProd_congr
  rw [hmap]
  exact hM.2.1 a J hJ
end ArrayObjects.Object.Rolled
namespace ConditionalScreens
variable {Ω S Z O : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace Z] [MeasurableSpace O] [StandardBorelSpace O] [Nonempty O]
theorem joint_of_screen {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Ω → S} {z : Ω → Z} {o : Ω → O}
    (hs : Measurable s) (hz : Measurable z) (ho : Measurable o)
    (f : Z → S) (hf : Measurable f) (hsz : s = f ∘ z)
    (κ : Kernel S Z) [IsMarkovKernel κ] (l : Kernel S O) [IsMarkovKernel l]
    (hκ : HasCondDistrib z s κ μ)
    (hl : HasCondDistrib o z (l.comap f hf) μ) :
    HasCondDistrib (fun ω => (z ω, o ω)) s (κ ×ₖ l) μ := by
  have hl' : HasCondDistrib o (fun ω => (s ω, z ω)) (l.prodMkRight Z) μ := by
    apply ConditionalTransport.recondition hz (hs.prodMk hz) ho hl
    · apply le_antisymm
      · exact ConditionalTransport.comap_le_of_factor measurable_snd rfl
      · apply ConditionalTransport.comap_le_of_factor (hf.prodMk measurable_id)
        simpa only [Function.comp_def, id_eq] using congrArg (fun v => fun ω => (v ω, z ω)) hsz
    · filter_upwards [] with ω
      change l (f (z ω)) = l (s ω)
      rw [hsz]; rfl
  have h := chain hκ hl'
  rwa [compProd_prodMkRight] at h
end ConditionalScreens
namespace ArrayObjects.Object
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
lemma parameterLaw_consistent (n : ℕ) (a : Fin (n + 1)) (i : I) :
    (M.parameterLaw (n + 1)).map (plane n a i) = M.parameterLaw n := by
  unfold parameterLaw
  rw [Measure.map_map (measurable_plane _ _ _) (measurable_amap M.measurable_par _),
    plane_amap, ← Measure.map_map (measurable_amap M.measurable_par _)
      (measurable_plane _ _ _), M.consistent]
variable [DecidableEq I]
theorem diagonal_parameter_product (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I) (i : I) :
    HasCondDistrib (fun p => (plane 1 0 i p, plane 1 (Fin.last 1) i p))
      (plane 0 0 i ∘ plane 1 0 i)
      ((M.parameterCoordinateKernel i) ×ₖ (M.parameterCoordinateKernel i))
      (M.parameterLaw 2) := by
  have hproper : ({i} : Finset I) ≠ Finset.univ := by
    intro he
    have hc := congrArg Finset.card he
    simp only [Finset.card_singleton, Finset.card_univ] at hc
    omega
  have hcol := (Rolled.parameter_geometry M hM hI i {i} hproper).comp_left
    (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset I)))
  rw [FiniteKernel.map_eval] at hcol
  have hc : HasCondDistrib (id : Arr I M.U 1 → Arr I M.U 1) (plane 0 0 i)
      (M.parameterCoordinateKernel i) (M.parameterLaw 1) :=
    ⟨((measurable_plane _ _ _).prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib measurable_id.aemeasurable).symm⟩
  have hrow := ConditionalTransport.pullback
    (show MeasurePreserving (plane 1 0 i) (M.parameterLaw 2) (M.parameterLaw 1) from
      ⟨measurable_plane _ _ _, M.parameterLaw_consistent 1 0 i⟩)
    (measurable_plane _ _ _) hc
  exact ConditionalScreens.joint_of_screen
    (s := plane 0 0 i ∘ plane 1 0 i) (z := plane 1 0 i) (o := plane 1 (Fin.last 1) i)
    ((measurable_plane _ _ _).comp (measurable_plane _ _ _))
    (measurable_plane _ _ _) (measurable_plane _ _ _)
    (plane 0 0 i) (measurable_plane _ _ _) rfl
    (M.parameterCoordinateKernel i) (M.parameterCoordinateKernel i) hrow hcol
end ArrayObjects.Object
namespace ArrayObjects.Object.Rolled
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev ParentData (R : Finset I) (n : ℕ) :=
  Arr I M.U (n + 2) × (R → Arr I M.Y (n + 1))
abbrev GroupData (A C : Finset I) (n : ℕ) :=
  Arr I M.U (n + 2) × (C → A → Arr I M.Y n)
abbrev WholeGroupData (P C : Finset I) (n : ℕ) :=
  ParentData M P n × (C → Arr I M.Y (n + 1))
end ArrayObjects.Object.Rolled
end
section
open MeasureTheory ProbabilityTheory
variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace.CountablyGenerated Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (u : Ω → U) (hu : Measurable u)
  (κ : Kernel U Ω) [IsMarkovKernel κ]
include hu in
lemma conditional_kernel_equivariant
    (hκ : HasCondDistrib id u κ μ) (T : Ω ≃ᵐ Ω) (S : U ≃ᵐ U)
    (hT : MeasurePreserving T μ μ) (hfactor : u ∘ T = S ∘ u) :
    κ.map T =ᵐ[μ.map u] κ.comap S S.measurable := by
  have h₁ : HasCondDistrib T (u ∘ T) κ μ := by
    refine ⟨(hu.comp T.measurable |>.prodMk T.measurable).aemeasurable,?_⟩
    have hp : μ.map (u ∘ T) = μ.map u := by
      rw [←Measure.map_map hu T.measurable,hT.map_eq]
    rw [hp]
    calc
      μ.map (fun x => (u (T x),T x)) =
          (μ.map T).map (fun x => (u x,x)) := by
        exact (Measure.map_map (μ := μ) (hu.prodMk measurable_id) T.measurable).symm
      _ = μ.map u ⊗ₘ κ := by rw [hT.map_eq]; exact hκ.map_eq
  have h₂ := h₁.measurableEquiv_comp_right S.symm
  have hc : S.symm ∘ (u ∘ T) = u := by
    rw [hfactor]
    funext x
    exact S.symm_apply_apply _
  rw [hc] at h₂
  have h₃ := hκ.comp_left T.measurable
  exact Kernel.ae_eq_of_compProd_eq (h₃.map_eq.symm.trans h₂.map_eq)
end
namespace ArrayObjects
open MeasureTheory ProbabilityTheory
universe u
variable {I Y Z : Type u} [MeasurableSpace Y] [MeasurableSpace Z]
def amapEquiv (E : Y ≃ᵐ Z) (n : ℕ) : Arr I Y n ≃ᵐ Arr I Z n where
  toFun := amap E n
  invFun := amap E.symm n
  left_inv x := by funext a; exact E.symm_apply_apply _
  right_inv x := by funext a; exact E.apply_symm_apply _
  measurable_toFun := measurable_amap E.measurable n
  measurable_invFun := measurable_amap E.symm.measurable n
namespace Object
variable [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T} (M : Object I base)
lemma parameterLaw_invariant (n : ℕ) :
    MeasurePreserving (amap M.timeU n) (M.parameterLaw n) (M.parameterLaw n) := by
  refine ⟨measurable_amap M.timeU.measurable n,?_⟩
  change ((M.law n).map (amap M.par n)).map (amap M.timeU n) = _
  rw [Measure.map_map (measurable_amap M.timeU.measurable _) (measurable_amap M.measurable_par _)]
  have he : amap (I := I) M.timeU n ∘ amap M.par n = amap M.par n ∘ amap M.timeY n := by
    rw [←amap_comp,←amap_comp,M.time_par]
  rw [he,←Measure.map_map (measurable_amap M.measurable_par _) (measurable_amap M.timeY.measurable _),
    (M.invariant n).map_eq]
  rfl
lemma ownKernel_time_equivariant (n : ℕ) :
    (M.ownKernel n).map (amap M.timeY n) =ᵐ[M.parameterLaw n]
      (M.ownKernel n).comap (amap M.timeU n) (measurable_amap M.timeU.measurable n) := by
  apply conditional_kernel_equivariant (M.law n) (amap M.par n)
    (measurable_amap M.measurable_par _) (M.ownKernel n) (M.ownKernel_conditional n)
    (amapEquiv M.timeY n) (amapEquiv M.timeU n) (M.invariant n)
  change amap M.par n ∘ amap M.timeY n = amap M.timeU n ∘ amap M.par n
  rw [←amap_comp,←amap_comp,M.time_par]
lemma ownKernel_time_preserving (n : ℕ) :
    ∀ᵐ p ∂M.parameterLaw n, MeasurePreserving (amap M.timeY n)
      (M.ownKernel n p) (M.ownKernel n (amap M.timeU n p)) := by
  filter_upwards [M.ownKernel_time_equivariant n] with p hp
  exact ⟨measurable_amap M.timeY.measurable n,
    (Kernel.map_apply _ (measurable_amap M.timeY.measurable n) _).symm.trans hp⟩
end Object
end ArrayObjects
open MeasureTheory ProbabilityTheory
namespace ConditionalFibres
variable {Ω U X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → U} {x : Ω → X} {y : Ω → Y}
  {η : Kernel U Ω} [IsMarkovKernel η] {κ : Kernel (U × X) Y} [IsMarkovKernel κ]
theorem marginal (hx : Measurable x) (hη : HasCondDistrib id u η μ)
    {α : Kernel U X} [IsMarkovKernel α] (hα : HasCondDistrib x u α μ) :
    ∀ᵐ a ∂μ.map u, MeasurePreserving x (η a) (α a) := by
  let : IsMarkovKernel (η.map x) := Kernel.IsMarkovKernel.map η hx
  have he : η.map x =ᵐ[μ.map u] α :=
    Kernel.ae_eq_of_compProd_eq ((hη.comp_left hx).map_eq.symm.trans hα.map_eq)
  filter_upwards [he] with a ha
  exact ⟨hx, (Kernel.map_apply η hx a).symm.trans ha⟩
end ConditionalFibres
end Rokhlin
end
end OAI
namespace OAI
namespace Rokhlin
open MeasureTheory ProbabilityTheory
universe u
open MeasureTheory ProbabilityTheory Finset Function Filter Preorder
open scoped ENNReal
namespace InverseSystems
section
variable {X : ℕ → Type*}
abbrev Path (θ : ∀ n, X (n + 1) → X n) :=
  {x : ∀ n, X n // ∀ n, θ n (x (n + 1)) = x n}
variable [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
  (θ : ∀ n, X (n + 1) → X n) (hθ : ∀ n, Measurable (θ n))
variable [∀ n, Nonempty (X n)] (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
  (hp : ∀ n, (μ (n + 1)).map (θ n) = μ n)
variable (T : ∀ n, X n ≃ᵐ X n)
    (hc : ∀ n x, θ n (T (n + 1) x) = T n (θ n x))
end
variable {X : ℕ → Type*} {J : Type*} [∀ n, MeasurableSpace (X n)]
  (θ : ∀ n, X (n + 1) → X n)
variable [Countable J] [∀ n, StandardBorelSpace (X n)]
  (hθ : ∀ n, Measurable (θ n))
variable [∀ n, Nonempty (X n)] (ρ : ∀ n, Measure (J → X n))
  [∀ n, IsProbabilityMeasure (ρ n)]
  (hp : ∀ n, (ρ (n + 1)).map (fun y j => θ n (y j)) = ρ n)
variable {K : Type*} [Countable K]
end InverseSystems
open MeasureTheory Filter
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory
open MeasureTheory
open scoped ENNReal
namespace ArrayObjects.Object
open scoped ENNReal Topology
open Filter
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T}
namespace Saturating
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
end Saturating
end ArrayObjects.Object
end Rokhlin
end OAI
namespace OAI
noncomputable section
namespace Rokhlin
namespace JoiningOperator
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
section
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure Ω} {ν : Measure X} {ρ : Measure Y} {τ : Measure Z}
  {x : Ω → X} {y : Ω → Y} {z : X → Z}
abbrev pull (hx : MeasurePreserving x μ ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ x hx).toContinuousLinearMap
def operator (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν := (pull hx).adjoint ∘L pull hy
lemma operator_adjoint (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ) :
    (operator hx hy).adjoint = operator hy hx := by simp [operator]
lemma pull_adjoint_pull (hx : MeasurePreserving x μ ν) :
    (pull hx).adjoint ∘L pull hx = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (pull hx)).mp
  intro g
  exact Lp.norm_compMeasurePreserving g hx
lemma pull_comp (hx : MeasurePreserving x μ ν) (hz : MeasurePreserving z ν τ) :
    pull (hz.comp hx) = pull hx ∘L pull hz := by
  apply ContinuousLinearMap.ext
  intro f
  exact Lp.compMeasurePreserving_comp_apply f hz hx
lemma inner_operator (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (g : Lp ℂ 2 ν) (h : Lp ℂ 2 ρ) :
    inner ℂ g (operator hx hy h) = ∫ ω, inner ℂ (g (x ω)) (h (y ω)) ∂μ := by
  change inner ℂ g ((pull hx).adjoint (pull hy h)) = _
  rw [adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g hx, Lp.coeFn_compMeasurePreserving h hy]
    with ω hg hh
  change inner ℂ (Lp.compMeasurePreserving x hx g ω) (Lp.compMeasurePreserving y hy h ω) = _
  rw [hg, hh]
  rfl
lemma operator_pullback {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {f : Ω' → Ω} (hf : MeasurePreserving f μ' μ)
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ) :
    operator (hx.comp hf) (hy.comp hf) = operator hx hy := by
  simp only [operator]
  rw [pull_comp hf hx, pull_comp hf hy, adjoint_comp]
  calc
    ((pull hx).adjoint ∘L (pull hf).adjoint) ∘L (pull hf ∘L pull hy) =
        (pull hx).adjoint ∘L (((pull hf).adjoint ∘L pull hf) ∘L pull hy) := by
      simp only [comp_assoc]
    _ = (pull hx).adjoint ∘L pull hy := by rw [pull_adjoint_pull, id_comp]
end
section
variable {Ω X Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure X} {ρ : Measure Y}
  {x : Ω → X} {y : Ω → Y}
lemma pull_range (hx : MeasurePreserving x μ ν) :
    LinearMap.range (pull hx).toLinearMap =
      lpMeas ℂ ℂ (MeasurableSpace.comap x inferInstance) 2 μ := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    have hm : StronglyMeasurable[MeasurableSpace.comap x inferInstance] (fun ω => g (x ω)) :=
      g.1.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
    exact hm.aestronglyMeasurable.congr (Lp.coeFn_compMeasurePreserving g hx).symm
  · intro hf
    have hm := mem_lpMeas_iff_aestronglyMeasurable.mp hf
    obtain ⟨g, hg, he⟩ := hm.stronglyMeasurable_mk.exists_eq_measurable_comp
    have hfe : f =ᵐ[μ] g ∘ x := hm.ae_eq_mk.trans (Filter.Eventually.of_forall (congrFun he))
    have hLp : MemLp g 2 ν := by
      rw [← hx.map_eq]
      exact (memLp_map_measure_iff hg.aestronglyMeasurable hx.aemeasurable).mpr
        ((memLp_congr_ae hfe).mp (Lp.memLp f))
    refine ⟨hLp.toLp g, ?_⟩
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (hLp.toLp g) hx).trans
      ((hx.quasiMeasurePreserving.ae_eq_comp hLp.coeFn_toLp).trans hfe.symm)
lemma pull_adjoint_projection (hx : MeasurePreserving x μ ν) (f : Lp ℂ 2 μ) :
    pull hx ((pull hx).adjoint f) =
      (condExpL2 ℂ ℂ hx.measurable.comap_le f : Lp ℂ 2 μ) := by
  let S := lpMeas ℂ ℂ (MeasurableSpace.comap x inferInstance) 2 μ
  let : Fact (MeasurableSpace.comap x inferInstance ≤ mΩ) := ⟨hx.measurable.comap_le⟩
  change _ = S.starProjection f
  apply (S.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · change _ ∈ lpMeas ℂ ℂ (MeasurableSpace.comap x inferInstance) 2 μ
    rw [← pull_range hx]
    exact ⟨(pull hx).adjoint f, rfl⟩
  · intro u hu
    change u ∈ lpMeas ℂ ℂ (MeasurableSpace.comap x inferInstance) 2 μ at hu
    rw [← pull_range hx] at hu
    obtain ⟨g, rfl⟩ := hu
    rw [inner_sub_left]
    change inner ℂ f (pull hx g) -
      inner ℂ (pull hx ((pull hx).adjoint f)) (pull hx g) = 0
    rw [← adjoint_inner_left, ← adjoint_inner_left]
    change inner ℂ ((pull hx).adjoint f) g -
      inner ℂ (((pull hx).adjoint ∘L pull hx) ((pull hx).adjoint f)) g = 0
    rw [pull_adjoint_pull]
    simp
end
variable {Ω S T A B C D : Type*}
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {νs : Measure S} {νt : Measure T}
  {νa : Measure A} {νb : Measure B} {νc : Measure C} {νd : Measure D}
  {s : Ω → S} {t : Ω → T} {a : S → A} {b : S → B} {c : T → C} {d : T → D}
end JoiningOperator
namespace ArrayObjects.Object.Rolled
open scoped ENNReal
open MeasureTheory ProbabilityTheory
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
namespace ArrayObjects.Object.Rolled
open ContinuousLinearMap MeasureTheory ProbabilityTheory
open scoped ENNReal
section GroupedPolarData
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end GroupedPolarData
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
section
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end
section
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
end Rokhlin
end
end OAI
namespace OAI
noncomputable section
namespace Rokhlin
section
open MeasureTheory
open scoped ENNReal
variable {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
end
namespace JoiningOperator
open MeasureTheory ProbabilityTheory
open scoped ENNReal
section
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω Z X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
  {μ : Measure Ω} {ν : Measure X} {ρ : Measure Y} {η : Measure Z}
  [IsFiniteMeasure ν] [IsFiniteMeasure ρ] [IsFiniteMeasure η]
  {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
end
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω Z X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
  {μ : Measure Ω} {ν : Measure X} {ρ : Measure Y} {η : Measure Z}
  [retained8 : IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] [IsFiniteMeasure η]
  {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
end JoiningOperator
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
end
section
open MeasureTheory ProbabilityTheory Set
theorem ae_map_descent {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace Ω] [StandardBorelSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → S} (hf : Measurable f)
    {P : S → Prop} (hP : ∀ᵐ ω ∂μ, P (f ω)) : ∀ᵐ s ∂μ.map f, P s := by
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let κ := condDistrib id f μ
  have hnull : NullMeasurableSet {ω | P (f ω)} μ := by
    exact NullMeasurableSet.congr (nullMeasurableSet_univ (μ := μ))
      (by filter_upwards [hP] with ω hω; exact propext (iff_of_true trivial hω))
  obtain ⟨t,ht,htm,hte⟩ := hnull.exists_measurable_subset_ae_eq
  have hta : ∀ᵐ ω ∂μ, ω ∈ t := by
    filter_upwards [hP,hte] with ω hω he
    exact he.mpr hω
  have hgood : ∀ᵐ s ∂μ.map f, ∀ᵐ ω ∂κ s, ω ∈ t ∧ f ω = s := by
    apply Measure.ae_ae_of_ae_compProd (p := fun p : S × Ω => p.2 ∈ t ∧ f p.2 = p.1)
    change ∀ᵐ p ∂μ.map f ⊗ₘ condDistrib id f μ, p.2 ∈ t ∧ f p.2 = p.1
    rw [compProd_map_condDistrib aemeasurable_id]
    apply (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      ((htm.preimage measurable_snd).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst))).mpr
    filter_upwards [hta] with ω hω
    exact ⟨hω,rfl⟩
  filter_upwards [hgood] with s hs
  obtain ⟨ω,hω,he⟩ := hs.exists
  rw [←he]
  exact ht hω
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u
variable {I : Type u} [Fintype I] [retained10 : DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev Cell (i : I) := ({i} : Finset I) → ({i} : Finset I) → Arr I M.Y 0
lemma row_marginal_fibre (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I) (i : I) :
    ∀ᵐ e ∂M.parameterLaw 2, MeasurePreserving (plane 1 0 i) (M.ownKernel 2 e)
      (M.ownKernel 1 (plane 1 0 i e)) := by
  have hproper : ({i} : Finset I) ≠ Finset.univ := by
    intro he
    have := congrArg Finset.card he
    simp only [Finset.card_singleton,Finset.card_univ] at this
    omega
  have h := (rows_conditional M hM {i} hproper 0).comp_left
    (measurable_pi_apply (⟨i,Finset.mem_singleton_self i⟩ : ({i} : Finset I)))
  rw [FiniteKernel.map_eval] at h
  exact ConditionalFibres.marginal (measurable_plane _ _ _)
    (M.ownKernel_conditional 2) h
omit [DecidableEq I] in
lemma column_marginal_fibre (hI : 2 ≤ Fintype.card I) (i : I) :
    ∀ᵐ e ∂M.parameterLaw 2, MeasurePreserving (plane 1 (Fin.last 1) i) (M.ownKernel 2 e)
      (M.ownKernel 1 (plane 1 (Fin.last 1) i e)) := by
  exact ConditionalFibres.marginal (measurable_plane _ _ _) (M.ownKernel_conditional 2)
    (M.plane_conditional hI 1 i)
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory Set
section
lemma iIndepFun_map_iff_measurable {A B J C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [Fintype J] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : B → J → C) (g : A → B) (hf : ∀ j, Measurable (fun b => f b j)) (hg : Measurable g) :
    iIndepFun (fun j b => f b j) (μ.map g) ↔ iIndepFun (fun j a => f (g a) j) μ := by
  let : IsProbabilityMeasure (μ.map g) := (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) hg.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (hf j).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (f := fun j a => f (g a) j) (fun j => ((hf j).comp hg).aemeasurable)]
  simp only [Measure.map_map (measurable_pi_iff.mpr hf) hg,
    Measure.map_map (hf _) hg]
  rfl
end
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev tupleParameter (p : Arr I M.U 1) : I → Arr I M.U 0 := fun j => plane 0 0 j p
omit [DecidableEq I] in
lemma measurable_tupleParameter : Measurable (tupleParameter M) :=
  measurable_pi_iff.mpr fun _ => measurable_plane _ _ _
lemma tuple_planes_product (j : I) :
    ∀ᵐ p ∂M.parameterLaw 1, MeasurePreserving (planes 0 (Finset.univ.erase j))
      (M.ownKernel 1 p)
      (Measure.pi (fun t : (Finset.univ.erase j : Finset I) =>
        M.ownKernel 0 (plane 0 0 t p))) := by
  have hproper : Finset.univ.erase j ≠ (Finset.univ : Finset I) := by
    intro he
    have := congrArg (fun s : Finset I => j ∈ s) he
    simp at this
  exact ConditionalFibres.marginal (measurable_planes _ _)
    (M.ownKernel_conditional 1) (M.planes_conditional 0 _ hproper)
end ArrayObjects.Object.Rolled
end
section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (hu : Measurable u)
def productTupleKernel : Kernel P (I → Y) :=
  FiniteKernel.pi (fun i => κ.comap (fun p => u p i) ((measurable_pi_apply i).comp hu))
instance : IsMarkovKernel (productTupleKernel κ u hu) := inferInstanceAs (IsMarkovKernel (FiniteKernel.pi _))
include hu in
lemma exists_good_tuple_kernel (μ : Measure P)
    (hm : ∀ᵐ p ∂μ, ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ᵐ p ∂μ, ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) :
    ∃ Λ' : Kernel P (I → Y), IsMarkovKernel Λ' ∧ Λ' =ᵐ[μ] Λ ∧
      (∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ' p) (κ (u p i))) ∧
      (∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
        fun y : I → Y => y j) (Λ' p)) := by
  classical
  let Q := fun p => (∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i))) ∧
    (∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) => fun y : I → Y => y j) (Λ p))
  have hq : ∀ᵐ p ∂μ, Q p := hm.and hind
  have hn : NullMeasurableSet {p | Q p} μ :=
    NullMeasurableSet.congr (nullMeasurableSet_univ (μ := μ))
      (by filter_upwards [hq] with p h; exact propext (iff_of_true trivial h))
  obtain ⟨D,hD,hDm,he⟩ := hn.exists_measurable_subset_ae_eq
  let L := Kernel.piecewise hDm Λ (productTupleKernel κ u hu)
  have hlm (p) (i) : MeasurePreserving (fun y : I → Y => y i) (L p) (κ (u p i)) := by
    by_cases hp : p ∈ D
    · simpa only [L,Kernel.piecewise_apply,if_pos hp] using (hD hp).1 i
    · simpa only [L,Kernel.piecewise_apply,if_neg hp,productTupleKernel,FiniteKernel.pi_apply,
        Kernel.comap_apply] using (measurePreserving_eval (fun i => κ (u p i)) i)
  have hli (p) (i) : iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (L p) := by
    by_cases hp : p ∈ D
    · simpa only [L,Kernel.piecewise_apply,if_pos hp] using (hD hp).2 i
    · simp only [L,Kernel.piecewise_apply,if_neg hp,productTupleKernel,FiniteKernel.pi_apply,Kernel.comap_apply]
      exact (iIndepFun_pi (μ := fun i => κ (u p i)) (fun _ => measurable_id.aemeasurable)).precomp
        Subtype.val_injective
  refine ⟨L,inferInstance,?_,hlm,hli⟩
  filter_upwards [hq,he] with p hp he
  exact (Kernel.piecewise_apply p).trans (if_pos (he.mpr hp))
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev rawTuple (y : Arr I M.Y 1) : I → Arr I M.Y 0 := fun j => plane 0 0 j y
omit [DecidableEq I] in
lemma measurable_rawTuple : Measurable (rawTuple M) :=
  measurable_pi_iff.mpr fun _ => measurable_plane _ _ _
def rawTupleKernel : Kernel (Arr I M.U 1) (I → Arr I M.Y 0) := (M.ownKernel 1).map (rawTuple M)
instance : IsMarkovKernel (rawTupleKernel M) := Kernel.IsMarkovKernel.map _ (measurable_rawTuple M)
omit [DecidableEq I] in
lemma rawTuple_marginal (hI : 2 ≤ Fintype.card I) :
    ∀ᵐ p ∂M.parameterLaw 1, ∀ j,
      MeasurePreserving (fun z : I → Arr I M.Y 0 => z j) (rawTupleKernel M p)
        (M.ownKernel 0 (tupleParameter M p j)) := by
  have h (j : I) := ConditionalFibres.marginal (measurable_plane 0 0 j)
    (M.ownKernel_conditional 1) (M.plane_conditional hI 0 j)
  filter_upwards [ae_all_iff.mpr h] with p hp j
  refine ⟨measurable_pi_apply j,?_⟩
  rw [rawTupleKernel,Kernel.map_apply _ (measurable_rawTuple M),
    Measure.map_map (measurable_pi_apply j) (measurable_rawTuple M)]
  exact (hp j).map_eq
lemma rawTuple_proper :
    ∀ᵐ p ∂M.parameterLaw 1, ∀ j,
      iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
        fun z : I → Arr I M.Y 0 => z t) (rawTupleKernel M p) := by
  filter_upwards [ae_all_iff.mpr (tuple_planes_product M)] with p hp j
  rw [rawTupleKernel,Kernel.map_apply _ (measurable_rawTuple M)]
  apply (iIndepFun_map_iff_measurable (J := ↥(Finset.univ.erase j)) _ _ _
    (fun t => measurable_pi_apply (t : I)) (measurable_rawTuple M)).mpr
  have h := iIndepFun_pi (μ := fun t : (Finset.univ.erase j : Finset I) =>
    M.ownKernel 0 (plane 0 0 t p)) (fun _ : (Finset.univ.erase j : Finset I) =>
    measurable_id.aemeasurable)
  rw [←(hp j).map_eq] at h
  exact (iIndepFun_map_iff_measurable (M.ownKernel 1 p)
    (fun (b : ↥(Finset.univ.erase j : Finset I) → Arr I M.Y 0) t => b t)
    (planes 0 (Finset.univ.erase j)) (fun t => measurable_pi_apply t)
    (measurable_planes 0 _)).mp h
lemma raw_good_tuple_kernel (hI : 2 ≤ Fintype.card I) :
    ∃ Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0), IsMarkovKernel Λ ∧
      Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M ∧
      (∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
        (M.ownKernel 0 (tupleParameter M p j))) ∧
      (∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
        fun y : I → Arr I M.Y 0 => y t) (Λ p)) :=
  exists_good_tuple_kernel (M.ownKernel 0) (rawTupleKernel M) (tupleParameter M)
    (measurable_tupleParameter M) (M.parameterLaw 1) (rawTuple_marginal M hI) (rawTuple_proper M)
end
universe u
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
lemma rawTuple_time_commute : rawTuple M ∘ amap M.timeY 1 =
    (fun y : I → Arr I M.Y 0 => fun i => amap M.timeY 0 (y i)) ∘ rawTuple M := rfl
lemma rawTuple_time_preserving :
    ∀ᵐ p ∂M.parameterLaw 1,
      MeasurePreserving (fun y : I → Arr I M.Y 0 => fun i => amap M.timeY 0 (y i))
        (rawTupleKernel M p) (rawTupleKernel M (amap M.timeU 1 p)) := by
  filter_upwards [M.ownKernel_time_preserving 1] with p hp
  have htime : Measurable (fun y : I → Arr I M.Y 0 => fun i => amap M.timeY 0 (y i)) :=
    measurable_pi_iff.mpr fun i => (measurable_amap M.timeY.measurable 0).comp (measurable_pi_apply i)
  refine ⟨htime,?_⟩
  rw [rawTupleKernel,Kernel.map_apply _ (measurable_rawTuple M),
    Kernel.map_apply _ (measurable_rawTuple M),Measure.map_map htime (measurable_rawTuple M),
    ←rawTuple_time_commute M,←Measure.map_map (measurable_rawTuple M) (measurable_amap M.timeY.measurable 1),hp.map_eq]
lemma tupleParameter_time (p : Arr I M.U 1) (i : I) :
    tupleParameter M (amap M.timeU 1 p) i = amap M.timeU 0 (tupleParameter M p i) := rfl
lemma goodTuple_time_preserving
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M) :
    ∀ᵐ p ∂M.parameterLaw 1,
      MeasurePreserving (fun y : I → Arr I M.Y 0 => fun i => amap M.timeY 0 (y i))
        (Λ p) (Λ (amap M.timeU 1 p)) := by
  filter_upwards [rawTuple_time_preserving M,hL,
    (M.parameterLaw_invariant 1).quasiMeasurePreserving.ae hL] with p hp h1 h2
  rw [h1,h2]; exact hp
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y))
  (u : P → I → U)
def exactCodeEquivTransport (F : U ≃ᵐ U) (E : Y ≃ᵐ Y) (p p' : P)
    (hu : ∀ i, u p' i = F (u p i))
    (hκ : ∀ i, MeasurePreserving E (κ (u p i)) (κ (F (u p i))))
    (hΛ : MeasurePreserving (fun y : I → Y => fun i => E (y i)) (Λ p) (Λ p'))
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hm' : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p') (κ (u p' i))) :
    {q : I → HilbertCode κ // (p,q) ∈ exactCodeSet κ Λ u} ≃
      {q : I → HilbertCode κ // (p',q) ∈ exactCodeSet κ Λ u} := by
  have hu' (i) : u p i = F.symm (u p' i) := by rw [hu i,F.symm_apply_apply]
  have hκ' (i) : MeasurePreserving E.symm (κ (u p' i)) (κ (F.symm (u p' i))) := by
    rw [hu i,F.symm_apply_apply]
    exact MeasurePreserving.symm E (hκ i)
  have hΛ' : MeasurePreserving (fun y : I → Y => fun i => E.symm (y i)) (Λ p') (Λ p) :=
    MeasurePreserving.symm (MeasurableEquiv.piCongrRight (fun _ : I => E)) hΛ
  refine {
    toFun := fun q => ⟨fun i => HilbertCode.transport F E (q.val i),
      exactCode_transport κ Λ u F E p p' hu hκ hΛ hm q.val q.property⟩
    invFun := fun q => ⟨fun i => HilbertCode.transport F.symm E.symm (q.val i),
      exactCode_transport κ Λ u F.symm E.symm p' p hu' hκ' hΛ' hm' q.val q.property⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro q
    apply Subtype.ext
    funext i
    apply HilbertCode.transport_inverse F E (q.val i) (q.property.2.1 i).2 (q.property.2.1 i).1
    rw [q.property.1 i]
    exact hκ i
  · intro q
    apply Subtype.ext
    funext i
    have h := HilbertCode.transport_inverse F.symm E.symm (q.val i)
      (q.property.2.1 i).2 (q.property.2.1 i).1
    apply h
    rw [q.property.1 i]
    exact hκ' i
end
section
open MeasureTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable (Y : Type*) [MeasurableSpace Y]
def measurableCircleSubgroup : Subgroup (Y → Circle) where
  carrier := {f | Measurable f}
  one_mem' := measurable_const
  mul_mem' := fun hf hg => hf.mul hg
  inv_mem' := fun hf => hf.inv
abbrev MeasurableCircle := measurableCircleSubgroup Y
instance measurableCircleCoeFun : CoeFun (MeasurableCircle Y) (fun _ => Y → Circle) := ⟨fun f => f.val⟩
lemma measurableCircle_measurable (f : MeasurableCircle Y) : Measurable (f : Y → Circle) := f.property
variable {Y} (μ : Measure Y)
def phaseSubgroup : Subgroup (MeasurableCircle Y) where
  carrier := {f | ∃ c : Circle, (f : Y → Circle) =ᵐ[μ] fun _ => c}
  one_mem' := ⟨1,Filter.Eventually.of_forall fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b,?_⟩
    filter_upwards [ha,hb] with y hfy hgy
    exact congrArg₂ (·*·) hfy hgy
  inv_mem' := by
    rintro f ⟨a,ha⟩
    refine ⟨a⁻¹,?_⟩
    filter_upwards [ha] with y hy
    exact congrArg Inv.inv hy
abbrev ProjectiveCircle := MeasurableCircle Y ⧸ phaseSubgroup μ
def projectiveCircle (f : Y → Circle) (hf : Measurable f) : ProjectiveCircle μ :=
  QuotientGroup.mk (⟨f,hf⟩ : MeasurableCircle Y)
lemma projectiveCircle_eq_iff (f g : Y → Circle) (hf : Measurable f) (hg : Measurable g) :
    projectiveCircle μ f hf = projectiveCircle μ g hg ↔
      ∃ c : Circle, f =ᵐ[μ] fun y => c*g y := by
  change (QuotientGroup.mk (⟨f,hf⟩ : MeasurableCircle Y) =
    QuotientGroup.mk (⟨g,hg⟩ : MeasurableCircle Y)) ↔ _
  rw [QuotientGroup.eq]
  change (∃ c : Circle, (fun y => (f y)⁻¹ * g y) =ᵐ[μ] fun _ => c) ↔ _
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c⁻¹,?_⟩
    filter_upwards [hc] with y hy
    apply eq_inv_mul_iff_mul_eq.mpr
    exact (mul_comm c (f y)).trans (inv_mul_eq_iff_eq_mul.mp hy).symm
  · rintro ⟨c,hc⟩
    refine ⟨c⁻¹,?_⟩
    filter_upwards [hc] with y hy
    rw [hy,mul_inv_rev]
    simp [mul_comm]
lemma projectiveCircle_mul (f g : Y → Circle) (hf : Measurable f) (hg : Measurable g) :
    projectiveCircle μ (fun y => f y * g y) (hf.mul hg) =
      projectiveCircle μ f hf * projectiveCircle μ g hg := rfl
lemma projectiveCircle_one : projectiveCircle μ (fun _ : Y => 1) measurable_const = 1 := rfl
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Y I : Type*} [MeasurableSpace Y] [Fintype I]
def exactCircleTuples (μ : Measure (I → Y)) : Subgroup (I → MeasurableCircle Y) where
  carrier := {f | ∃ c : Circle, ∀ᵐ y ∂μ, ∏ i, f i (y i) = c}
  one_mem' := ⟨1,Filter.Eventually.of_forall fun _ => by simp⟩
  mul_mem' := by
    rintro f g ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c*d,?_⟩
    filter_upwards [hc,hd] with y hy hz
    change (∏ i, f i (y i) * g i (y i)) = c*d
    rw [Finset.prod_mul_distrib,hy,hz]
  inv_mem' := by
    rintro f ⟨c,hc⟩
    refine ⟨c⁻¹,?_⟩
    filter_upwards [hc] with y hy
    change (∏ i, (f i (y i))⁻¹) = c⁻¹
    rw [Finset.prod_inv_distrib,hy]
def tupleProjectivize (ν : I → Measure Y) : (I → MeasurableCircle Y) →*
    (∀ i, ProjectiveCircle (ν i)) where
  toFun := fun f i => QuotientGroup.mk (f i)
  map_one' := rfl
  map_mul' := fun _ _ => rfl
def exactProjectiveTuples (μ : Measure (I → Y)) (ν : I → Measure Y) :
    Subgroup (∀ i, ProjectiveCircle (ν i)) :=
  (exactCircleTuples μ).map (tupleProjectivize ν)
def exactProjectiveSlot (μ : Measure (I → Y)) (ν : I → Measure Y) (i : I) :
    exactProjectiveTuples μ ν →* ProjectiveCircle (ν i) where
  toFun := fun a => a.val i
  map_one' := rfl
  map_mul' := fun _ _ => rfl
variable [DecidableEq I]
lemma exactCircleTuples_constant_of_slot (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ] (ν : I → Measure Y)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (ν i))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ)
    (f : I → MeasurableCircle Y) (hf : f ∈ exactCircleTuples μ)
    (i : I) (hi : projectiveCircle (ν i) (f i) (measurableCircle_measurable Y (f i)) = 1) :
    ∀ j, projectiveCircle (ν j) (f j) (measurableCircle_measurable Y (f j)) = 1 := by
  have hpm (j : I) : Measurable (fun y : I → Y => (f j (y j) : ℂ)) :=
    measurable_subtype_coe.comp ((measurableCircle_measurable Y (f j)).comp (measurable_pi_apply j))
  have hpn (j : I) : ∀ᵐ y ∂μ, ‖(f j (y j) : ℂ)‖ = 1 :=
    Filter.Eventually.of_forall fun _ => Circle.norm_coe _
  have hpi (j : I) : iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => (f t (y t) : ℂ)) μ :=
    (hind j).comp (fun t y => (f t y : ℂ))
      (fun t => measurable_subtype_coe.comp (measurableCircle_measurable Y (f t)))
  obtain ⟨c,hc⟩ := hf
  have hc' : ∀ᵐ y ∂μ, ∏ j, (f j (y j) : ℂ) = (c : ℂ) := by
    filter_upwards [hc] with y hy
    exact (map_prod Circle.coeHom _ _).symm.trans (congrArg (fun a : Circle => (a : ℂ)) hy)
  have hx := exact_tuple_dichotomy hk (fun j (y : I → Y) => (f j (y j) : ℂ))
    (fun j => (hpm j).aestronglyMeasurable) hpn hpi (c : ℂ) (Circle.norm_coe c) hc'
  have hi' : ∃ d : Circle, (f i : Y → Circle) =ᵐ[ν i] fun _ => d := by
    rw [←projectiveCircle_one (ν i),projectiveCircle_eq_iff] at hi
    simpa only [mul_one] using hi
  obtain ⟨d,hd⟩ := hi'
  have hdi : (fun y : I → Y => (f i (y i) : ℂ)) =ᵐ[μ] fun _ => (d : ℂ) :=
    ((hm i).quasiMeasurePreserving.ae_eq_comp hd).mono fun _ h => congrArg (fun a : Circle => (a : ℂ)) h
  rcases hx with hz | he
  · have hh := hz i
    rw [integral_congr_ae hdi,integral_const,probReal_univ,one_smul] at hh
    have hn := Circle.norm_coe d
    rw [hh,norm_zero] at hn
    norm_num at hn
  · intro j
    let a : Circle := ⟨∫ y, (f j (y j) : ℂ) ∂μ,mem_sphere_zero_iff_norm.mpr (he j).2⟩
    have hj : ∀ᵐ y ∂μ, f j (y j) = a :=
      (he j).1.mono fun _ h => Circle.coe_injective h
    have hj' : (f j : Y → Circle) =ᵐ[ν j] fun _ => a := by
      rw [←(hm j).map_eq]
      apply (ae_map_iff (hm j).measurable.aemeasurable
        (measurableSet_eq_fun (measurableCircle_measurable Y (f j)) measurable_const)).mpr
      exact hj
    rw [←projectiveCircle_one (ν j),projectiveCircle_eq_iff]
    exact ⟨a,by simpa only [mul_one] using hj'⟩
lemma exactProjectiveSlot_injective (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ] (ν : I → Measure Y)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (ν i))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ) (i : I) :
    Function.Injective (exactProjectiveSlot μ ν i) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨f,hf,hfa⟩ := a.property
  have hi : projectiveCircle (ν i) (f i) (measurableCircle_measurable Y (f i)) = 1 := by
    change tupleProjectivize ν f i = 1
    rw [hfa]
    exact ha
  apply Subtype.ext
  funext j
  have hj := exactCircleTuples_constant_of_slot hk μ ν hm hind f hf i hi j
  change (a : ∀ j, ProjectiveCircle (ν j)) j = 1
  rw [←hfa]
  exact hj
def exactProjectiveMatching (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ] (ν : I → Measure Y)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (ν i))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ) (i j : I) :
    (exactProjectiveSlot μ ν i).range ≃* (exactProjectiveSlot μ ν j).range :=
  (MonoidHom.ofInjective (exactProjectiveSlot_injective hk μ ν hm hind i)).symm.trans
    (MonoidHom.ofInjective (exactProjectiveSlot_injective hk μ ν hm hind j))
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
namespace HilbertCode
variable {κ}
def projective (u : U) (q : HilbertCode κ) : ProjectiveCircle (κ u) :=
  projectiveCircle (κ u) (circleRep q) (measurable_circleRep_fixed q)
lemma projective_injective {u : U} {q r : HilbertCode κ}
    (hbq : q.base = u) (hbr : r.base = u)
    (hcq : q.IsCanonical) (hcr : r.IsCanonical)
    (huq : q.IsUnimodular) (hur : r.IsUnimodular)
    (he : projective u q = projective u r) : q = r := by
  obtain ⟨c,hc⟩ := (projectiveCircle_eq_iff (κ u) _ _ _ _).mp he
  have hq := circleRep_ae q huq
  have hr := circleRep_ae r hur
  rw [hbq] at hq
  rw [hbr] at hr
  apply eq_of_decode_smul (hbq.trans hbr.symm) hcq hcr (Circle.norm_coe c)
  rw [hbq]
  filter_upwards [hc,hq,hr] with y hy hqy hry
  rw [←hqy,hy]
  change (c : ℂ) * (circleRep r y : ℂ) = (c : ℂ) * representative (r,y)
  rw [hry]
lemma projective_encode_phase {u : U} (f : Y → Circle) (hf : Measurable f)
    (d : ℂ) (hd : ‖d‖ = 1) (q : HilbertCode κ)
    (he : q = encode u (d • circleLp (κ u) f hf)) (hu : q.IsUnimodular) :
    projective u q = projectiveCircle (κ u) f hf := by
  let c : Circle := ⟨d,mem_sphere_zero_iff_norm.mpr hd⟩
  apply (projectiveCircle_eq_iff (κ u) _ _ _ _).mpr
  refine ⟨c,?_⟩
  have hb : q.base = u := by rw [he]; rfl
  have hr := representative_eq_decode (encode u (d • circleLp (κ u) f hf))
  change (fun y => representative (encode u (d • circleLp (κ u) f hf),y)) =ᵐ[κ u]
    fun y => (decode (encode u (d • circleLp (κ u) f hf)) : Lp ℂ 2 (κ u)) y at hr
  rw [decode_encode] at hr
  have hcircle := circleRep_ae q hu
  rw [hb] at hcircle
  filter_upwards [hcircle,hr,Lp.coeFn_smul d (circleLp (κ u) f hf),circleLp_coe (κ u) f hf]
    with y h1 h2 h3 h4
  apply Circle.coe_injective
  change (circleRep q y : ℂ) = d * (f y : ℂ)
  exact h1.trans ((congrArg (fun z : HilbertCode κ => representative (z,y)) he).trans
    (h2.trans (h3.trans (congrArg (d * ·) h4))))
end HilbertCode
omit [DecidableEq I] in
lemma exact_code_projective_mem {p : P} {a : I → HilbertCode κ}
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (ha : (p,a) ∈ exactCodeSet κ Λ u) :
    (fun i => HilbertCode.projective (u p i) (a i)) ∈
      exactProjectiveTuples (Λ p) (fun i => κ (u p i)) := by
  obtain ⟨c,hc⟩ := exactCode_circle_tuple κ Λ u hm ha
  refine ⟨(fun i => ⟨HilbertCode.circleRep (a i),HilbertCode.measurable_circleRep_fixed (a i)⟩),?_,rfl⟩
  exact ⟨c,hc⟩
omit [DecidableEq I] in
lemma exact_projective_has_codes (p : P)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (v : exactProjectiveTuples (Λ p) (fun i => κ (u p i))) :
    ∃ a : I → HilbertCode κ, (p,a) ∈ exactCodeSet κ Λ u ∧
      ∀ i, HilbertCode.projective (u p i) (a i) = v.val i := by
  obtain ⟨f,hf,hfv⟩ := v.property
  obtain ⟨c,hc⟩ := hf
  obtain ⟨a,d,ha,hd⟩ := normalized_exact_codes κ Λ u p hm
    (fun i => f i) (fun i => (measurableCircle_measurable Y (f i))) c hc
  refine ⟨a,ha,?_⟩
  intro i
  have he := HilbertCode.projective_encode_phase (κ := κ) (f i) (measurableCircle_measurable Y (f i))
    (d i) (hd i).1 (a i) (hd i).2 (ha.2.1 i).2
  exact he.trans (congrFun hfv i)
end
section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
omit [StandardBorelSpace U] in
lemma HilbertCode.distance_self (q : HilbertCode κ) : HilbertCode.distance q q = 0 := by
  rw [←HilbertCode.encode_decode q,HilbertCode.distance_encode,dist_self]
omit [StandardBorelSpace P] [StandardBorelSpace U] in
lemma exactCode_unique_slot (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    {p : P} {a b : I → HilbertCode κ}
    (ha : (p,a) ∈ exactCodeSet κ Λ u) (hb : (p,b) ∈ exactCodeSet κ Λ u)
    (i : I) (hi : a i = b i) : a = b := by
  rcases HilbertCode.exact_codes_dichotomy hk (Λ p) a b
    (fun j => (ha.1 j).trans (hb.1 j).symm) ha.2.1 hb.2.1
    (fun j => by simpa only [ha.1 j] using hm p j) (hind p) ha.2.2 hb.2.2 with h | h
  · exact h
  · have h := h i
    rw [hi,HilbertCode.distance_self] at h
    norm_num at h
lemma exactCode_slot_embedding (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) (i : I) :
    MeasurableEmbedding (fun t : ExactCodeTuple κ Λ u => (t.1.1,t.1.2 i)) := by
  let : StandardBorelSpace (ExactCodeTuple κ Λ u) :=
    (measurableSet_exactCodeSet κ Λ u hu).standardBorel
  apply Measurable.measurableEmbedding
    (measurable_subtype_coe.fst.prodMk ((measurable_pi_apply i).comp measurable_subtype_coe.snd))
  intro a b hab
  have hp : a.1.1 = b.1.1 := congrArg (fun x : P × HilbertCode κ => x.1) hab
  have hi : a.1.2 i = b.1.2 i := congrArg (fun x : P × HilbertCode κ => x.2) hab
  have hb : (a.1.1,b.1.2) ∈ exactCodeSet κ Λ u := by rw [hp]; exact b.property
  exact Subtype.ext (Prod.ext hp (exactCode_unique_slot κ Λ u hk hm hind a.property hb i hi))
def exactMatching (i : I) : P × HilbertCode κ → I → HilbertCode κ :=
  Function.extend (fun t : ExactCodeTuple κ Λ u => (t.1.1,t.1.2 i))
    (fun t => t.1.2) (fun pq j => HilbertCode.encode (u pq.1 j) 0)
lemma measurable_exactMatching (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) (i : I) :
    Measurable (exactMatching κ Λ u i) := by
  apply (exactCode_slot_embedding κ Λ u hu hk hm hind i).measurable_extend
    measurable_subtype_coe.snd
  apply measurable_pi_iff.mpr
  intro j
  exact MeasurableSection.zero (((measurable_pi_apply j).comp hu).comp measurable_fst)
lemma exactMatching_exact (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) (i : I)
    {p : P} {a : I → HilbertCode κ} (ha : (p,a) ∈ exactCodeSet κ Λ u) :
    exactMatching κ Λ u i (p,a i) = a :=
  (exactCode_slot_embedding κ Λ u hu hk hm hind i).injective.extend_apply _ _ ⟨(p,a),ha⟩
end
section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
abbrev ExactCodeSlot (p : P) (i : I) := {q : HilbertCode κ //
  ∃ a : I → HilbertCode κ, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q}
omit [DecidableEq I] in
lemma codeSlot_projective_range (p : P)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i))) (i : I) :
    {g : ProjectiveCircle (κ (u p i)) | ∃ q : ExactCodeSlot κ Λ u p i,
      HilbertCode.projective (u p i) q.val = g} =
      (exactProjectiveSlot (Λ p) (fun j => κ (u p j)) i).range := by
  ext g
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨a,ha,hai⟩ := q.property
    let v : exactProjectiveTuples (Λ p) (fun j => κ (u p j)) :=
      ⟨fun j => HilbertCode.projective (u p j) (a j),exact_code_projective_mem κ Λ u hm ha⟩
    exact ⟨v,by change HilbertCode.projective (u p i) (a i) = g; rw [hai,hq]⟩
  · rintro ⟨v,hv⟩
    obtain ⟨a,ha,he⟩ := exact_projective_has_codes κ Λ u p hm v
    exact ⟨⟨a i,a,ha,rfl⟩,(he i).trans hv⟩
omit [DecidableEq I] [IsMarkovKernel Λ] in
lemma codeSlot_projective_injective (p : P) (i : I) :
    Function.Injective (fun q : ExactCodeSlot κ Λ u p i => HilbertCode.projective (u p i) q.val) := by
  intro q r he
  obtain ⟨a,ha,hai⟩ := q.property
  obtain ⟨b,hb,hbi⟩ := r.property
  apply Subtype.ext
  change HilbertCode.projective (u p i) q.val = HilbertCode.projective (u p i) r.val at he
  rw [←hai,←hbi] at he ⊢
  exact HilbertCode.projective_injective (ha.1 i) (hb.1 i)
    (ha.2.1 i).1 (hb.2.1 i).1 (ha.2.1 i).2 (hb.2.1 i).2 he
def codeSlotEquivProjective (p : P)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i))) (i : I) :
    ExactCodeSlot κ Λ u p i ≃ (exactProjectiveSlot (Λ p) (fun j => κ (u p j)) i).range := by
  let f : ExactCodeSlot κ Λ u p i →
      (exactProjectiveSlot (Λ p) (fun j => κ (u p j)) i).range := fun q =>
    ⟨HilbertCode.projective (u p i) q.val,by
      exact (Set.ext_iff.mp (codeSlot_projective_range κ Λ u p hm i) _).mp ⟨q,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro q r he
    exact codeSlot_projective_injective κ Λ u p i (congrArg Subtype.val he)
  · intro v
    have hv := v.property
    have hv := (Set.ext_iff.mp (codeSlot_projective_range κ Λ u p hm i) v.val).mpr hv
    obtain ⟨q,hq⟩ := hv
    exact ⟨q,Subtype.ext hq⟩
end
section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y))
  (u : P → I → U)
lemma exactSlot_transport (F : U → U) (E : Y ≃ᵐ Y) (p p' : P)
    (hu : ∀ i, u p' i = F (u p i))
    (hκ : ∀ i, MeasurePreserving E (κ (u p i)) (κ (F (u p i))))
    (hΛ : MeasurePreserving (fun y : I → Y => fun i => E (y i)) (Λ p) (Λ p'))
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (i : I) (q : HilbertCode κ)
    (hq : ∃ a : I → HilbertCode κ, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q) :
    ∃ a : I → HilbertCode κ, (p',a) ∈ exactCodeSet κ Λ u ∧ a i = HilbertCode.transport F E q := by
  obtain ⟨a,ha,hai⟩ := hq
  exact ⟨fun j => HilbertCode.transport F E (a j),
    exactCode_transport κ Λ u F E p p' hu hκ hΛ hm a ha,congrArg _ hai⟩
def localGraphTimeEquiv (F : U ≃ᵐ U) (E : Y ≃ᵐ Y) (p p' : P)
    (hu : ∀ i, u p' i = F (u p i))
    (hκ : ∀ i, MeasurePreserving E (κ (u p i)) (κ (F (u p i))))
    (hΛ : MeasurePreserving (fun y : I → Y => fun i => E (y i)) (Λ p) (Λ p'))
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (S : Set (U × HilbertCode κ)) (i : I)
    (hS : ∀ q, (u p i,q) ∈ S ↔ ∃ a : I → HilbertCode κ, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q)
    (hS' : ∀ q, (F (u p i),q) ∈ S ↔ ∃ a : I → HilbertCode κ, (p',a) ∈ exactCodeSet κ Λ u ∧ a i = q) :
    {q : HilbertCode κ // (u p i,q) ∈ S} ≃ {q : HilbertCode κ // (F (u p i),q) ∈ S} := by
  have hu' (i) : u p i = F.symm (u p' i) := by rw [hu i,F.symm_apply_apply]
  have hκ' (i) : MeasurePreserving E.symm (κ (u p' i)) (κ (F.symm (u p' i))) := by
    rw [hu i,F.symm_apply_apply]; exact MeasurePreserving.symm E (hκ i)
  have hΛ' : MeasurePreserving (fun y : I → Y => fun i => E.symm (y i)) (Λ p') (Λ p) :=
    MeasurePreserving.symm (MeasurableEquiv.piCongrRight (fun _ : I => E)) hΛ
  refine {
    toFun := fun q => ⟨HilbertCode.transport F E q.val,
      (hS' _).mpr (exactSlot_transport κ Λ u F E p p' hu hκ hΛ (hm p) i q.val ((hS _).mp q.property))⟩
    invFun := fun q => ⟨HilbertCode.transport F.symm E.symm q.val,
      (hS _).mpr (exactSlot_transport κ Λ u F.symm E.symm p' p hu' hκ' hΛ' (hm p') i q.val ((hS' _).mp q.property))⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro q
    obtain ⟨a,ha,hai⟩ := (hS _).mp q.property
    apply Subtype.ext
    apply HilbertCode.transport_inverse F E q.val
    · rw [←hai]; exact (ha.2.1 i).2
    · rw [←hai]; exact (ha.2.1 i).1
    · rw [←hai,ha.1 i]; exact hκ i
  · intro q
    obtain ⟨a,ha,hai⟩ := (hS' _).mp q.property
    apply Subtype.ext
    apply HilbertCode.transport_inverse F.symm E.symm q.val
    · rw [←hai]; exact (ha.2.1 i).2
    · rw [←hai]; exact (ha.2.1 i).1
    · rw [←hai,ha.1 i]; exact hκ' i
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory
variable {Ω S Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [StandardBorelSpace S] [StandardBorelSpace Z]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → S} {z : Ω → Z}
  {κ : Kernel S Z} [IsSFiniteKernel κ]
lemma conditional_ae_descent (hs : Measurable s) (hz : Measurable z)
    (hκ : HasCondDistrib z s κ μ) {P : S → Z → Prop} (hP : ∀ᵐ ω ∂μ, P (s ω) (z ω)) :
    ∀ᵐ a ∂μ.map s, ∀ᵐ b ∂κ a, P a b := by
  apply Measure.ae_ae_of_ae_compProd (p := fun p : S × Z => P p.1 p.2)
  rw [←hκ.map_eq]
  exact ae_map_descent μ (hs.prodMk hz) hP
end
section
open MeasureTheory ProbabilityTheory
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev CellAt (a j : I) := ({j} : Finset I) → ({a} : Finset I) → Arr I M.Y 0
end ArrayObjects.Object.Rolled
end
section
variable {I : Type*} [Fintype I] [DecidableEq I]
lemma pair_complement_nonempty (hk : 3 ≤ Fintype.card I) (i j : I) :
    (({i,j} : Finset I)ᶜ).Nonempty := by
  apply Finset.card_pos.mp
  have hc := Finset.card_compl ({i,j} : Finset I)
  have hp : ({i,j} : Finset I).card ≤ 2 := by
    by_cases h : i = j
    · simp [h]
    · simp [Finset.card_pair h]
  omega
end
section
open MeasureTheory
open scoped BigOperators
variable {I Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Y]
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace ArrayObjects.Object.Rolled
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
def rawExactCone (i : I) (ν : Measure (Arr I M.Y 0)) [IsFiniteMeasure ν] (p : Arr I M.U 1) :
    Set (Lp ℂ 2 ν) := {v | ∃ (f : I → Arr I M.Y 0 → Circle) (hf : ∀ j, Measurable (f j))
      (c : Circle) (d : ℂ), v = d • circleLp ν (f i) (hf i) ∧
      ∀ᵐ y ∂M.ownKernel 1 p, ∏ j, f j (plane 0 0 j y) = c}
end ArrayObjects.Object.Rolled
end
section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
omit [DecidableEq I] in
lemma canonical_smul_exact_tuple (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (v : Lp ℂ 2 (κ (u p i))) (hv : RayCanonical (hilbertTests (κ (u p i))) v) (hn : ‖v‖ = 1)
    (f : I → Y → Circle) (hf : ∀ j, Measurable (f j)) (c : Circle) (d : ℂ)
    (he : ∀ᵐ y ∂Λ p, ∏ j, f j (y j) = c)
    (hvd : v = d • circleLp (κ (u p i)) (f i) (hf i)) :
    ∃ a : I → HilbertCode κ, (p,a) ∈ exactCodeSet κ Λ u ∧
      a i = HilbertCode.encode (u p i) v := by
  obtain ⟨a,b,ha,hb⟩ := normalized_exact_codes κ Λ u p hm f hf c he
  have hdn : ‖d‖ = 1 := by
    rw [hvd,norm_smul,circleLp_norm,mul_one] at hn
    exact hn
  let w := b i • circleLp (κ (u p i)) (f i) (hf i)
  have hc : RayCanonical (hilbertTests (κ (u p i))) w := by
    have h := (ha.2.1 i).1
    change HilbertCode.IsCanonical (a i) at h
    rw [(hb i).2] at h
    change RayCanonical (hilbertTests (κ (u p i))) (HilbertCode.decode (HilbertCode.encode (u p i) w)) at h
    simpa only [HilbertCode.decode_encode] using h
  have hb0 : b i ≠ 0 := by
    intro hz
    simpa only [hz,norm_zero,zero_ne_one] using (hb i).1
  have heq : v = (d * (b i)⁻¹) • w := by
    dsimp only [w]
    rw [smul_smul,mul_assoc,inv_mul_cancel₀ hb0,mul_one]
    exact hvd
  have hwn : ‖d * (b i)⁻¹‖ = 1 := by rw [norm_mul,norm_inv,hdn,(hb i).1,inv_one,mul_one]
  have hwv := rayCanonical_unique hv hc hwn heq
  exact ⟨a,ha,(hb i).2.trans (congrArg (HilbertCode.encode (u p i)) hwv.symm)⟩
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [retained11 : DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
def rawLineGraph (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) :
    I → Set (Arr I M.U 1 × HilbertCode (M.ownKernel 0)) := fun i =>
  {pz | ∃ a : I → HilbertCode (M.ownKernel 0),
    (pz.1,a) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) ∧ a i = pz.2}
include retained11 in
lemma rawCode_of_cone (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (p : Arr I M.U 1) (i : I) (hL : Λ p = rawTupleKernel M p)
    (hm : ∀ j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (q : HilbertCode (M.ownKernel 0)) (hb : q.base = tupleParameter M p i)
    (hc : q.IsCanonical) (hu : q.IsUnimodular)
    (he : circleLp (M.ownKernel 0 (tupleParameter M p i)) (HilbertCode.circleRep q)
      (HilbertCode.measurable_circleRep_fixed q) ∈
      rawExactCone M i (M.ownKernel 0 (tupleParameter M p i)) p) :
    (p,q) ∈ rawLineGraph M Λ i := by
  let _ := retained11
  have hq : HilbertCode.encode (tupleParameter M p i)
      (circleLp (M.ownKernel 0 (tupleParameter M p i)) (HilbertCode.circleRep q)
        (HilbertCode.measurable_circleRep_fixed q)) = q := by
    rw [←hb,HilbertCode.circleLp_circleRep q hu,HilbertCode.encode_decode]
  have hcan : RayCanonical (hilbertTests (M.ownKernel 0 (tupleParameter M p i)))
      (circleLp (M.ownKernel 0 (tupleParameter M p i)) (HilbertCode.circleRep q)
        (HilbertCode.measurable_circleRep_fixed q)) := by
    rw [←hq] at hc
    change RayCanonical (hilbertTests (M.ownKernel 0 (tupleParameter M p i)))
      (HilbertCode.decode (HilbertCode.encode (tupleParameter M p i) _)) at hc
    simpa only [HilbertCode.decode_encode] using hc
  obtain ⟨f,hf,c,d,hd,he⟩ := he
  have he' : ∀ᵐ y ∂Λ p, ∏ j, f j (y j) = c := by
    rw [hL,rawTupleKernel,Kernel.map_apply _ (measurable_rawTuple M)]
    exact ae_map_descent _ (measurable_rawTuple M) he
  obtain ⟨a,ha,hai⟩ := canonical_smul_exact_tuple (M.ownKernel 0) Λ (tupleParameter M)
    p i hm _ hcan (circleLp_norm _ _ _) f hf c d he' hd
  exact ⟨a,ha,hai.trans hq⟩
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory
variable {Ω S Z : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Z]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Ω → S} {z : Ω → Z}
  {κ : Kernel S Z} [IsSFiniteKernel κ]
lemma conditional_ae_lift (hs : Measurable s) (hz : Measurable z)
    (hκ : HasCondDistrib z s κ μ) {P : Z → Prop} (hPm : MeasurableSet {z | P z})
    (hP : ∀ᵐ a ∂μ.map s, ∀ᵐ b ∂κ a, P b) : ∀ᵐ ω ∂μ, P (z ω) := by
  have h : ∀ᵐ sb ∂(μ.map s) ⊗ₘ κ, P sb.2 :=
    (Measure.ae_compProd_iff (hPm.preimage measurable_snd)).mpr hP
  rw [←hκ.map_eq] at h
  exact ae_of_ae_map (hs.prodMk hz).aemeasurable h
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
omit [DecidableEq I] in
lemma parameterCoordinate_conditional (i : I) :
    HasCondDistrib (id : Arr I M.U 1 → Arr I M.U 1) (plane 0 0 i)
      (M.parameterCoordinateKernel i) (M.parameterLaw 1) :=
  ⟨((measurable_plane _ _ _).prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib measurable_id.aemeasurable).symm⟩
omit [DecidableEq I] in
lemma coordinate_conditional_descent (i : I) {P : Arr I M.U 0 → Arr I M.U 1 → Prop}
    (hP : ∀ᵐ p ∂M.parameterLaw 1, P (plane 0 0 i p) p) :
    ∀ᵐ u ∂M.parameterLaw 0, ∀ᵐ p ∂M.parameterCoordinateKernel i u, P u p := by
  have h := conditional_ae_descent (κ := M.parameterCoordinateKernel i) (measurable_plane _ _ _) measurable_id
    (parameterCoordinate_conditional M i) hP
  rwa [M.parameterLaw_consistent 0 0 i] at h
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory
namespace FiniteKernel
variable {ι S Y : Type*} [Fintype ι] [MeasurableSpace S] [MeasurableSpace Y]
lemma map_pair (κ : ι → Kernel S Y) [∀ i, IsMarkovKernel (κ i)]
    (i j : ι) (hij : i ≠ j) :
    (pi κ).map (fun y => (y i,y j)) = κ i ×ₖ κ j := by
  ext s : 1
  rw [Kernel.map_apply _ ((measurable_pi_apply i).prodMk (measurable_pi_apply j)),pi_apply,Kernel.prod_apply]
  have hi : iIndepFun (fun i : ι => Function.eval i) (Measure.pi (fun i => κ i s)) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  rw [(hi.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval (fun i => κ i s) i).map_eq,
    (measurePreserving_eval (fun i => κ i s) j).map_eq]
end FiniteKernel
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
lemma parameter_pair_geometry (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (a j t : I) (hjt : j ≠ t) :
    HasCondDistrib (fun e => (plane 1 (Fin.last 1) j e,plane 1 (Fin.last 1) t e))
      (plane 1 0 a)
      ((M.parameterCoordinateKernel a).comap (plane 0 0 j) (measurable_plane _ _ _) ×ₖ
       (M.parameterCoordinateKernel a).comap (plane 0 0 t) (measurable_plane _ _ _))
      (M.parameterLaw 2) := by
  have hpair : ({j,t} : Finset I) ≠ Finset.univ := by
    intro h
    have := pair_complement_nonempty hk j t
    simp only [h,Finset.compl_univ,Finset.not_nonempty_empty] at this
  let j' : ({j,t} : Finset I) := ⟨j,by simp⟩
  let t' : ({j,t} : Finset I) := ⟨t,by simp⟩
  have hne : j' ≠ t' := fun h => hjt (congrArg Subtype.val h)
  have h := (parameter_geometry M hM (by omega) a {j,t} hpair).comp_left
    ((measurable_pi_apply j').prodMk (measurable_pi_apply t'))
  rw [FiniteKernel.map_pair _ j' t' hne] at h
  exact h
end ArrayObjects.Object.Rolled
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
section CircleSlotIndicators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
omit [DecidableEq I] in
lemma parameter_cell_commute (a j : I) (e : Arr I M.U 2) :
    tupleParameter M (plane 1 0 a e) j = tupleParameter M (plane 1 (Fin.last 1) j e) a := by
  funext x
  simp only [tupleParameter,plane]
  congr 1
  funext t
  fin_cases t <;> rfl
omit [DecidableEq I] in
lemma rawExactCone_parameter_congr (i : I) (u v : Arr I M.U 0) (h : u = v)
    (p : Arr I M.U 1) (f : Arr I M.Y 0 → Circle) (hf : Measurable f) :
    (circleLp (M.ownKernel 0 u) f hf ∈ rawExactCone M i (M.ownKernel 0 u) p) ↔
    (circleLp (M.ownKernel 0 v) f hf ∈ rawExactCone M i (M.ownKernel 0 v) p) := by
  subst v
  rfl
lemma rawLineGraph_row_inclusion (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) (a j : I) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ q : HilbertCode (M.ownKernel 0),
      (plane 1 0 a e, q) ∈ rawLineGraph M Λ j →
      (plane 1 (Fin.last 1) j e, q) ∈ rawLineGraph M Λ a := by
  classical
  obtain ⟨D, s, hD, hs, hbase, hmem, _, hcover⟩ := exactCode_sections (M.ownKernel 0) Λ
    (tupleParameter M) (measurable_tupleParameter M) hk hm hind
  let f : ℕ → Arr I M.U 1 → I → Arr I M.Y 0 → Circle :=
    fun n p i y => if p ∈ D n then HilbertCode.circleRep (s n p i) y else 1
  have hf (n i) : Measurable (fun py : Arr I M.U 1 × Arr I M.Y 0 => f n py.1 i py.2) :=
    (HilbertCode.measurable_circleRep.comp
      ((((measurable_pi_apply i).comp (hs n)).comp measurable_fst).prodMk measurable_snd)).ite
      ((hD n).preimage measurable_fst) measurable_const
  have hex (n) : ∀ᵐ p ∂M.parameterLaw 1, ∃ c : Circle,
      ∀ᵐ y ∂M.ownKernel 1 p, ∏ i, f n p i (plane 0 0 i y) = c := by
    filter_upwards [hL] with p hp
    by_cases hpd : p ∈ D n
    · obtain ⟨c, hc⟩ := exactCode_circle_tuple (M.ownKernel 0) Λ (tupleParameter M) (hm p) (hmem n p hpd)
      rw [hp, rawTupleKernel, Kernel.map_apply _ (measurable_rawTuple M)] at hc
      refine ⟨c, ?_⟩
      have he := ae_of_ae_map (measurable_rawTuple M).aemeasurable hc
      simpa only [f, if_pos hpd, rawTuple] using he
    · exact ⟨1, Filter.Eventually.of_forall (fun _ => by simp only [f, if_neg hpd, Finset.prod_const_one])⟩
  have htr (n) : ∀ᵐ e ∂M.parameterLaw 2,
      ∃ h : I → Arr I M.Y 0 → ℂ,
        ((∀ i, Measurable (h i)) ∧ (∀ i z, ‖h i z‖ = 1) ∧
          ∃ z : ℂ, ‖z‖ = 1 ∧
            ∀ᵐ y ∂M.ownKernel 1 (plane 1 (Fin.last 1) j e),
              (∏ i, h i (plane 0 0 i y)) = z) ∧
        ∀ᵐ z ∂M.ownKernel 0 (plane 0 0 a (plane 1 (Fin.last 1) j e)),
          h a z = (f n (plane 1 0 a e) j z : ℂ) := by
    apply hM.2.2 a j (fun i qy => (f n qy.1 i qy.2 : ℂ))
    · intro i
      exact measurable_subtype_coe.comp (hf n i)
    · intro i qy
      exact Circle.norm_coe _
    · filter_upwards [hex n] with q ⟨c, hc⟩
      refine ⟨fun i => (measurable_subtype_coe.comp (hf n i)).comp (measurable_const.prodMk measurable_id),
        fun i z => Circle.norm_coe _, (c : ℂ), Circle.norm_coe c, ?_⟩
      filter_upwards [hc] with y hy
      exact (map_prod Circle.coeHom (fun i => f n q i (plane 0 0 i y)) Finset.univ).symm.trans
        (congrArg (fun w : Circle => (w : ℂ)) hy)
  have hcol : MeasurePreserving (plane 1 (Fin.last 1) j) (M.parameterLaw 2) (M.parameterLaw 1) :=
    ⟨measurable_plane _ _ _, M.parameterLaw_consistent _ _ _⟩
  filter_upwards [ae_all_iff.mpr htr, hcol.quasiMeasurePreserving.ae hL] with e htrs hLe
  intro q hq
  obtain ⟨b, hb, hbi⟩ := hq
  dsimp only [Prod.fst, Prod.snd] at hb hbi
  obtain ⟨n, hnd, hns⟩ := hcover (_, b) hb
  dsimp only [Prod.fst, Prod.snd] at hnd hns
  have hfq : f n (plane 1 0 a e) j = HilbertCode.circleRep q := by
    funext y
    dsimp only [f]
    rw [if_pos hnd, hns, hbi]
  obtain ⟨h, ⟨hhm, hhn, z₀, hz₀, hprod⟩, hha⟩ := htrs n
  let g : I → Arr I M.Y 0 → Circle := fun i z => ⟨h i z, mem_sphere_zero_iff_norm.mpr (hhn i z)⟩
  have hgm (i : I) : Measurable (g i) := (hhm i).subtype_mk
  let c₀ : Circle := ⟨z₀, mem_sphere_zero_iff_norm.mpr hz₀⟩
  have hgprod : ∀ᵐ y ∂M.ownKernel 1 (plane 1 (Fin.last 1) j e), ∏ i, g i (plane 0 0 i y) = c₀ := by
    filter_upwards [hprod] with y hy
    apply Circle.coe_injective
    exact (map_prod Circle.coeHom (fun i => g i (plane 0 0 i y)) Finset.univ).trans hy
  have hcc : q.IsCanonical ∧ q.IsUnimodular := by
    rw [← hbi]
    exact hb.2.1 j
  have hqb : q.base = tupleParameter M (plane 1 (Fin.last 1) j e) a := by
    rw [← hbi]
    exact (hb.1 j).trans (parameter_cell_commute M a j e)
  apply rawCode_of_cone M Λ _ a hLe (hm _) q hqb hcc.1 hcc.2
  refine ⟨g, hgm, c₀, 1, ?_, hgprod⟩
  rw [one_smul]
  apply Lp.ext
  filter_upwards [circleLp_coe (M.ownKernel 0 (tupleParameter M (plane 1 (Fin.last 1) j e) a))
      (HilbertCode.circleRep q) (HilbertCode.measurable_circleRep_fixed q),
    circleLp_coe (M.ownKernel 0 (tupleParameter M (plane 1 (Fin.last 1) j e) a))
      (g a) (hgm a), hha] with z hz1 hz2 hz3
  rw [hz1, hz2]
  change (HilbertCode.circleRep q z : ℂ) = h a z
  rw [hz3, hfq]
end CircleSlotIndicators
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
omit [DecidableEq I] in
lemma rawLineGraph_base {Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)}
    {p : Arr I M.U 1} {i : I} {q : HilbertCode (M.ownKernel 0)}
    (h : (p,q) ∈ rawLineGraph M Λ i) : q.base = tupleParameter M p i := by
  obtain ⟨a,ha,hq⟩ := h
  dsimp only [Prod.fst,Prod.snd] at ha hq
  rw [←hq]
  exact ha.1 i
omit [DecidableEq I] in
lemma rawLineGraph_canonical {Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)}
    {p : Arr I M.U 1} {i : I} {q : HilbertCode (M.ownKernel 0)}
    (h : (p,q) ∈ rawLineGraph M Λ i) : q.IsCanonical ∧ q.IsUnimodular := by
  obtain ⟨a,ha,hq⟩ := h
  dsimp only [Prod.fst,Prod.snd] at ha hq
  rw [←hq]
  exact ha.2.1 i
lemma rawLineGraph_separated (hk : 3 ≤ Fintype.card I)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (p : Arr I M.U 1) (i : I) (q r : HilbertCode (M.ownKernel 0))
    (hq : (p,q) ∈ rawLineGraph M Λ i) (hr : (p,r) ∈ rawLineGraph M Λ i)
    (hne : q ≠ r) : 1 ≤ HilbertCode.distance q r := by
  obtain ⟨a,ha,hai⟩ := hq
  obtain ⟨b,hb,hbi⟩ := hr
  dsimp only [Prod.fst,Prod.snd] at ha hb hai hbi
  have h := HilbertCode.exact_codes_dichotomy (κ := M.ownKernel 0) hk (Λ p) a b
    (fun j => (ha.1 j).trans (hb.1 j).symm) ha.2.1 hb.2.1
    (fun j => by simpa only [ha.1 j] using hm p j) (hind p) ha.2.2 hb.2.2
  rcases h with h | h
  · exact (hne (hai.symm.trans ((congrFun h i).trans hbi))).elim
  · simpa only [hai,hbi] using h i
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory Set
variable {P Z U : Type*} [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace U]
omit [MeasurableSpace Z] in
lemma iid_random_set_descent (μ : Measure P) [IsProbabilityMeasure μ]
    (S : P → Set Z) (he : ∀ᵐ pq ∂μ.prod μ, S pq.1 = S pq.2) :
    ∀ᵐ p ∂μ, S p = {z | ∀ᵐ q ∂μ, z ∈ S q} := by
  filter_upwards [Measure.ae_ae_of_ae_prod he] with p hp
  ext z
  constructor
  · intro hz
    filter_upwards [hp] with q hq
    rwa [←hq]
  · intro hz
    obtain ⟨q,hq,hzq⟩ := (hp.and hz).exists
    rwa [hq]
def essentialMembership (κ : Kernel U P) (S : Set (P × Z)) : Set (U × Z) :=
  {uz | κ uz.1 {p | (p,uz.2) ∈ S} = 1}
lemma measurableSet_essentialMembership (κ : Kernel U P) [IsSFiniteKernel κ]
    {S : Set (P × Z)} (hS : MeasurableSet S) :
    MeasurableSet (essentialMembership κ S) := by
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
    (hS.preimage (measurable_snd.prodMk measurable_fst.snd))
  exact measurableSet_eq_fun h measurable_const
lemma mem_essentialMembership_iff (κ : Kernel U P) [IsMarkovKernel κ]
    {S : Set (P × Z)} (hS : MeasurableSet S) (u : U) (z : Z) :
    (u,z) ∈ essentialMembership κ S ↔ ∀ᵐ p ∂κ u, (p,z) ∈ S := by
  exact (mem_ae_iff_prob_eq_one (hS.preimage (measurable_id.prodMk measurable_const))).symm
lemma conditional_random_set_descent (κ : Kernel U P) [IsMarkovKernel κ]
    {S : Set (P × Z)} (hS : MeasurableSet S) (u : U)
    (he : ∀ᵐ pq ∂(κ u).prod (κ u), {z | (pq.1,z) ∈ S} = {z | (pq.2,z) ∈ S}) :
    ∀ᵐ p ∂κ u, {z | (p,z) ∈ S} = {z | (u,z) ∈ essentialMembership κ S} := by
  filter_upwards [iid_random_set_descent (κ u) (fun p => {z | (p,z) ∈ S}) he] with p hp
  rw [hp]
  ext z
  exact (mem_essentialMembership_iff κ hS u z).symm
end
section
open MeasureTheory ProbabilityTheory Set
variable {P Z : Type*} [MeasurableSpace P]
lemma iid_random_set_equality (μ : Measure P) [IsProbabilityMeasure μ]
    (S : P → Set Z) (he : ∀ᵐ pq ∂μ.prod μ, S pq.1 ⊆ S pq.2) :
    ∀ᵐ pq ∂μ.prod μ, S pq.1 = S pq.2 := by
  have hs : MeasurePreserving (Prod.swap : P × P → P × P) (μ.prod μ) (μ.prod μ) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  filter_upwards [he,hs.quasiMeasurePreserving.ae he] with pq hp hq
  exact Set.Subset.antisymm hp hq
end
section
open MeasureTheory ProbabilityTheory Set
variable {U Y : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  (κ : Kernel U Y) [IsMarkovKernel κ]
lemma separated_family_sections (S : Set (U × HilbertCode κ)) (hS : MeasurableSet S)
    (hb : ∀ u q, (u,q) ∈ S → q.base = u)
    (hsep : ∀ u q r, (u,q) ∈ S → (u,r) ∈ S → q ≠ r → 1 ≤ HilbertCode.distance q r) :
    ∃ (D : ℕ → Set U) (s : ℕ → U → HilbertCode κ),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (s n)) ∧
      (∀ n u, (s n u).base = u) ∧
      (∀ n u, u ∈ D n → (u,s n u) ∈ S) ∧
      (∀ u q, (u,q) ∈ S → ∃ n, u ∈ D n ∧ s n u = q) := by
  let : StandardBorelSpace S := hS.standardBorel
  obtain ⟨C,_,hcover,_,hemb⟩ := HilbertCode.separated_branches
    (fun x : S => x.1.1) measurable_subtype_coe.fst
    (fun x : S => x.1.2) measurable_subtype_coe.snd
    (fun x y he => (hb _ _ x.property).trans (he.trans (hb _ _ y.property).symm))
    1 (by norm_num) (by
      intro x y he hne
      apply hsep x.1.1 x.1.2 y.1.2 x.property
      · rw [he]
        exact y.property
      · intro h
        exact hne (Subtype.ext (Prod.ext he h)))
  obtain ⟨D,s,hD,hs,hzero,hmem,hcov⟩ := measurable_branch_sections
    (fun x : S => x.1.1) (fun x : S => x.1.2) measurable_subtype_coe.snd
    (fun u => HilbertCode.encode u 0) (MeasurableSection.zero measurable_id) C hcover hemb
  refine ⟨D,s,hD,hs,?_,?_,?_⟩
  · intro n u
    by_cases hu : u ∈ D n
    · obtain ⟨x,hx,he⟩ := hmem n u hu
      rw [he]
      exact (hb _ _ x.property).trans hx
    · rw [hzero n u hu]
      rfl
  · intro n u hu
    obtain ⟨x,hx,he⟩ := hmem n u hu
    rw [he,←hx]
    exact x.property
  · intro u q hq
    exact hcov ⟨(u,q),hq⟩
end
section
open MeasureTheory ProbabilityTheory Set
variable {P U Z : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Z]
lemma measurableSet_enumerated_fibre_eq
    (S : Set (P × Z)) (T : Set (U × Z)) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (f : P → U) (hf : Measurable f)
    (D : ℕ → Set P) (s : ℕ → P → Z) (hD : ∀ n, MeasurableSet (D n))
    (hs : ∀ n, Measurable (s n))
    (hsm : ∀ n p, p ∈ D n → (p,s n p) ∈ S)
    (hsc : ∀ p z, (p,z) ∈ S → ∃ n, p ∈ D n ∧ s n p = z)
    (E : ℕ → Set U) (t : ℕ → U → Z) (hE : ∀ n, MeasurableSet (E n))
    (ht : ∀ n, Measurable (t n))
    (htm : ∀ n u, u ∈ E n → (u,t n u) ∈ T)
    (htc : ∀ u z, (u,z) ∈ T → ∃ n, u ∈ E n ∧ t n u = z) :
    MeasurableSet {p | {z | (p,z) ∈ S} = {z | (f p,z) ∈ T}} := by
  have he : {p | {z | (p,z) ∈ S} = {z | (f p,z) ∈ T}} =
      {p | (∀ n, p ∈ D n → (f p,s n p) ∈ T) ∧
           (∀ n, f p ∈ E n → (p,t n (f p)) ∈ S)} := by
    ext p
    constructor
    · intro hp
      constructor
      · intro n hn
        exact Set.ext_iff.mp hp (s n p) |>.mp (hsm n p hn)
      · intro n hn
        exact Set.ext_iff.mp hp (t n (f p)) |>.mpr (htm n (f p) hn)
    · rintro ⟨ha,hb⟩
      ext z
      constructor
      · intro hz
        obtain ⟨n,hn,rfl⟩ := hsc p z hz
        exact ha n hn
      · intro hz
        obtain ⟨n,hn,rfl⟩ := htc (f p) z hz
        exact hb n hn
  rw [he]
  change MeasurableSet ({p | ∀ n, p ∈ D n → (f p,s n p) ∈ T} ∩
    {p | ∀ n, f p ∈ E n → (p,t n (f p)) ∈ S})
  simp only [Set.ofPred_forall]
  refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun n => ?_)
  · convert (hD n).compl.union (hT.preimage (hf.prodMk (hs n))) using 1
    ext p
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage]
    tauto
  · convert ((hE n).preimage hf).compl.union (hS.preimage (measurable_id.prodMk ((ht n).comp hf))) using 1
    ext p
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage,Function.comp_apply,id_eq]
    tauto
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
include hk hm hind in
lemma measurableSet_rawLineGraph (i : I) : MeasurableSet (rawLineGraph M Λ i) :=
  measurableSet_exactCodeSlot (M.ownKernel 0) Λ (tupleParameter M) (measurable_tupleParameter M) hk hm hind i
include hM hk hL hm hind in
lemma rawLineGraph_conditional_descent (i : I) :
    ∀ᵐ u ∂M.parameterLaw 0, ∀ᵐ p ∂M.parameterCoordinateKernel i u,
      {q | (p,q) ∈ rawLineGraph M Λ i} =
        {q | (u,q) ∈ essentialMembership (M.parameterCoordinateKernel i) (rawLineGraph M Λ i)} := by
  have h := conditional_ae_descent
    (P := fun _ pq => {q | (pq.1,q) ∈ rawLineGraph M Λ i} ⊆ {q | (pq.2,q) ∈ rawLineGraph M Λ i})
    ((measurable_plane 0 0 i).comp (measurable_plane 1 0 i))
    ((measurable_plane _ _ _).prodMk (measurable_plane _ _ _))
    (M.diagonal_parameter_product hM (by omega) i)
    (rawLineGraph_row_inclusion M hM hk Λ hL hm hind i i)
  rw [←Measure.map_map (measurable_plane 0 0 i) (measurable_plane 1 0 i),
    M.parameterLaw_consistent 1 0 i,M.parameterLaw_consistent 0 0 i] at h
  simp only [Kernel.prod_apply] at h
  filter_upwards [h] with u hu
  exact conditional_random_set_descent (M.parameterCoordinateKernel i)
    (measurableSet_rawLineGraph M hk Λ hm hind i) u
    (iid_random_set_equality _ (fun p => {q | (p,q) ∈ rawLineGraph M Λ i}) hu)
include hM hk hL hm hind in
lemma exists_localLineGraph (i : I) :
    ∃ S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)),
      MeasurableSet S ∧
      (∀ u q, (u,q) ∈ S → q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular) ∧
      (∀ u q r, (u,q) ∈ S → (u,r) ∈ S → q ≠ r → 1 ≤ HilbertCode.distance q r) ∧
      (∀ᵐ p ∂M.parameterLaw 1, {q | (p,q) ∈ rawLineGraph M Λ i} =
        {q | (tupleParameter M p i,q) ∈ S}) := by
  let S₀ := essentialMembership (M.parameterCoordinateKernel i) (rawLineGraph M Λ i)
  have hS₀ : MeasurableSet S₀ := measurableSet_essentialMembership _
    (measurableSet_rawLineGraph M hk Λ hm hind i)
  have ha := rawLineGraph_conditional_descent M hM hk Λ hL hm hind i
  have hb := coordinate_conditional_descent M i
    (P := fun u p => tupleParameter M p i = u) (Filter.Eventually.of_forall fun _ => rfl)
  let Q : Arr I M.U 0 → Prop := fun u =>
    (∀ q, (u,q) ∈ S₀ → q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular) ∧
    (∀ q r, (u,q) ∈ S₀ → (u,r) ∈ S₀ → q ≠ r → 1 ≤ HilbertCode.distance q r)
  have hQ : ∀ᵐ u ∂M.parameterLaw 0, Q u := by
    filter_upwards [ha,hb] with u ha hb
    obtain ⟨p,hp,hpu⟩ := (ha.and hb).exists
    have heq (q) : (p,q) ∈ rawLineGraph M Λ i ↔ (u,q) ∈ S₀ := Set.ext_iff.mp hp q
    constructor
    · intro q hq
      have hq' := (heq q).mpr hq
      exact ⟨(rawLineGraph_base M hq').trans hpu,rawLineGraph_canonical M hq'⟩
    · intro q r hq hr hne
      exact rawLineGraph_separated M hk Λ hm hind p i q r ((heq q).mpr hq) ((heq r).mpr hr) hne
  have hn : NullMeasurableSet {u | Q u} (M.parameterLaw 0) :=
    NullMeasurableSet.congr (nullMeasurableSet_univ (μ := M.parameterLaw 0))
      (by filter_upwards [hQ] with u h; exact propext (iff_of_true trivial h))
  obtain ⟨A,hA,hAm,hAe⟩ := hn.exists_measurable_subset_ae_eq
  let S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)) := (Prod.fst ⁻¹' A) ∩ S₀
  have hS : MeasurableSet S := (hAm.preimage measurable_fst).inter hS₀
  have hSb (u q) (hq : (u,q) ∈ S) : q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular :=
    (hA hq.1).1 q hq.2
  have hSs (u q r) (hq : (u,q) ∈ S) (hr : (u,r) ∈ S) (hne : q ≠ r) :
      1 ≤ HilbertCode.distance q r := (hA hq.1).2 q r hq.2 hr.2 hne
  obtain ⟨E,t,hE,ht,_,htm,htc⟩ := separated_family_sections (M.ownKernel 0) S hS
    (fun u q hq => (hSb u q hq).1) hSs
  obtain ⟨D,s,hD,hs,_,hsm,_,hsc⟩ := exactCode_sections (M.ownKernel 0) Λ
    (tupleParameter M) (measurable_tupleParameter M) hk hm hind
  have hemeas : MeasurableSet {p | {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}} :=
    measurableSet_enumerated_fibre_eq (rawLineGraph M Λ i) S
      (measurableSet_rawLineGraph M hk Λ hm hind i) hS (fun p => tupleParameter M p i)
      ((measurable_pi_apply i).comp (measurable_tupleParameter M))
      D (fun n p => s n p i) hD (fun n => (measurable_pi_apply i).comp (hs n))
      (fun n p hp => ⟨s n p,hsm n p hp,rfl⟩) (by
        intro p q hq
        obtain ⟨b,hb,hbi⟩ := hq
        obtain ⟨n,hn,he⟩ := hsc (p,b) hb
        exact ⟨n,hn,(congrFun he i).trans hbi⟩)
      E t hE ht htm htc
  refine ⟨S,hS,hSb,hSs,?_⟩
  apply conditional_ae_lift (κ := M.parameterCoordinateKernel i) (measurable_plane _ _ _) measurable_id
    (parameterCoordinate_conditional M i) hemeas
  rw [M.parameterLaw_consistent 0 0 i]
  filter_upwards [ha,hb,hQ,hAe] with u ha hb hQ hAe
  filter_upwards [ha,hb] with p hp hpu
  rw [hpu,hp]
  ext q
  exact (and_iff_right (hAe.mpr hQ)).symm
end
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
lemma localLineGraph_inclusion (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : I → Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ i, ∀ᵐ p ∂M.parameterLaw 1, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S i}) (a j : I) :
    ∀ᵐ u ∂M.parameterLaw 0, {q | (u,q) ∈ S j} ⊆ {q | (u,q) ∈ S a} := by
  have hrow : MeasurePreserving (plane 1 0 a) (M.parameterLaw 2) (M.parameterLaw 1) :=
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
  have hcol : MeasurePreserving (plane 1 (Fin.last 1) j) (M.parameterLaw 2) (M.parameterLaw 1) :=
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
  have h : ∀ᵐ e ∂M.parameterLaw 2,
      {q | (tupleParameter M (plane 1 0 a e) j,q) ∈ S j} ⊆
      {q | (tupleParameter M (plane 1 0 a e) j,q) ∈ S a} := by
    filter_upwards [rawLineGraph_row_inclusion M hM hk Λ hL hm hind a j,
      hrow.quasiMeasurePreserving.ae (hS j),hcol.quasiMeasurePreserving.ae (hS a)] with e he hr hc
    rw [parameter_cell_commute M a j e] at hr ⊢
    rw [←hr,←hc]
    exact he
  have hd := ae_map_descent (P := fun u => {q | (u,q) ∈ S j} ⊆ {q | (u,q) ∈ S a}) (M.parameterLaw 2)
    ((measurable_plane 0 0 j).comp (measurable_plane 1 0 a)) h
  rwa [←Measure.map_map (measurable_plane 0 0 j) (measurable_plane 1 0 a),
    M.parameterLaw_consistent 1 0 a,M.parameterLaw_consistent 0 0 j] at hd
lemma exists_commonLocalLineGraph (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) :
    ∃ S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)),
      MeasurableSet S ∧
      (∀ u q, (u,q) ∈ S → q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular) ∧
      (∀ u q r, (u,q) ∈ S → (u,r) ∈ S → q ≠ r → 1 ≤ HilbertCode.distance q r) ∧
      (∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
        {q | (tupleParameter M p i,q) ∈ S}) := by
  classical
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i₀ : I := Classical.choice hI
  choose S hSm hSb hSs hSe using exists_localLineGraph M hM hk Λ hL hm hind
  have he (i : I) : ∀ᵐ u ∂M.parameterLaw 0, {q | (u,q) ∈ S i} = {q | (u,q) ∈ S i₀} := by
    filter_upwards [localLineGraph_inclusion M hM hk Λ hL hm hind S hSe i₀ i,
      localLineGraph_inclusion M hM hk Λ hL hm hind S hSe i i₀] with u ha hb
    exact Subset.antisymm ha hb
  have hep (i : I) : ∀ᵐ p ∂M.parameterLaw 1,
      {q | (tupleParameter M p i,q) ∈ S i} = {q | (tupleParameter M p i,q) ∈ S i₀} :=
    (show MeasurePreserving (plane 0 0 i) (M.parameterLaw 1) (M.parameterLaw 0) from
      ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae (he i)
  refine ⟨S i₀,hSm i₀,hSb i₀,hSs i₀,?_⟩
  filter_upwards [ae_all_iff.mpr hSe,ae_all_iff.mpr hep] with p h₁ h₂ i
  exact (h₁ i).trans (h₂ i)
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
lemma exactCode_of_circle_tuple {p : P} {a : I → HilbertCode κ}
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hb : ∀ i, (a i).base = u p i)
    (hcan : ∀ i, (a i).IsCanonical ∧ (a i).IsUnimodular)
    (c : Circle)
    (he : ∀ᵐ y ∂Λ p, ∏ i, HilbertCode.circleRep (a i) (y i) = c) :
    (p,a) ∈ exactCodeSet κ Λ u := by
  refine ⟨hb,hcan,?_⟩
  have hrep (i) : ∀ᵐ y ∂Λ p,
      (HilbertCode.circleRep (a i) (y i) : ℂ) = HilbertCode.representative (a i,y i) := by
    have h := HilbertCode.circleRep_ae (a i) (hcan i).2
    rw [hb i] at h
    exact (hm i).quasiMeasurePreserving.ae h
  have hmean : (fun y => ∏ i, HilbertCode.representative (a i,y i)) =ᵐ[Λ p]
      fun _ => (c : ℂ) := by
    filter_upwards [he,ae_all_iff.mpr hrep] with y hy hr
    calc
      _ = ∏ i, (HilbertCode.circleRep (a i) (y i) : ℂ) :=
        Finset.prod_congr rfl (fun i _ => (hr i).symm)
      _ = ((∏ i, HilbertCode.circleRep (a i) (y i) : Circle) : ℂ) :=
        (map_prod Circle.coeHom (fun i => HilbertCode.circleRep (a i) (y i)) Finset.univ).symm
      _ = _ := congrArg (fun z : Circle => (z : ℂ)) hy
  change ‖∫ y, ∏ i, HilbertCode.representative (a i,y i) ∂Λ p‖ = 1
  rw [integral_congr_ae hmean,integral_const,probReal_univ,one_smul,Circle.norm_coe]
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
lemma independent_circle_product_constant
    (f : I → Ω → Circle) (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f μ) (c : Circle)
    (he : ∀ᵐ x ∂μ, ∏ i, f i x = c) :
    ∀ i, ∃ d : Circle, f i =ᵐ[μ] fun _ => d := by
  classical
  let g : I → Ω → ℂ := fun i x => (f i x : ℂ)
  have hg (i) : Measurable (g i) := measurable_subtype_coe.comp (hf i)
  have hgi : iIndepFun g μ := by
    exact hind.comp (fun (_ : I) (z : Circle) => (z : ℂ)) (fun _ => measurable_subtype_coe)
  have hprod : (∏ i, ∫ x, g i x ∂μ) = (c : ℂ) := by
    rw [←hgi.integral_fun_prod_eq_prod_integral (fun i => (hg i).aestronglyMeasurable)]
    have he' : (fun x => ∏ i, g i x) =ᵐ[μ] fun _ => (c : ℂ) := by
      filter_upwards [he] with x hx
      exact (map_prod Circle.coeHom _ _).symm.trans (congrArg (fun z : Circle => (z : ℂ)) hx)
    rw [integral_congr_ae he',integral_const,probReal_univ,one_smul]
  have hle (i) : ‖∫ x, g i x ∂μ‖ ≤ 1 := by
    calc
      _ ≤ ∫ x, ‖g i x‖ ∂μ := norm_integral_le_integral_norm _
      _ = 1 := by simp only [g,Circle.norm_coe,integral_const,probReal_univ,smul_eq_mul,one_mul]
  have hnorm : (∏ i, ‖∫ x, g i x ∂μ‖) = 1 := by
    rw [←norm_prod,hprod,Circle.norm_coe]
  intro i
  have hone : ‖∫ x, g i x ∂μ‖ = 1 := by
    apply le_antisymm (hle i)
    calc
      1 = ‖∫ x, g i x ∂μ‖ * ∏ j ∈ Finset.univ.erase i, ‖∫ x, g j x ∂μ‖ := by
        rw [mul_comm,Finset.prod_erase_mul _ _ (Finset.mem_univ i),hnorm]
      _ ≤ ‖∫ x, g i x ∂μ‖ * 1 := mul_le_mul_of_nonneg_left
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hle j)) (norm_nonneg _)
      _ = _ := mul_one _
  have heq : g i =ᵐ[μ] fun _ => ∫ x, g i x ∂μ := by
    rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const
      (μ := μ) (f := g i) (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun x => (Circle.norm_coe (f i x)).le) with h | h
    · simpa only [average_eq_integral,Function.const_def] using h
    · simp only [hone,probReal_univ,one_mul,lt_self_iff_false] at h
  refine ⟨⟨∫ x, g i x ∂μ,mem_sphere_zero_iff_norm.mpr hone⟩,?_⟩
  exact heq.mono fun _ h => Circle.coe_injective h
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
lemma circle_square_consistency [DecidableEq I]
    (f : I → J → Ω → Circle) (hf : ∀ i j, Measurable (f i j))
    (a : I)
    (hind : iIndepFun (fun i : (Finset.univ.erase a : Finset I) =>
      fun x => ∏ j, f i j x) μ)
    (c : J → Circle) (hc : ∀ j, ∀ᵐ x ∂μ, ∏ i, f i j x = c j)
    (d : Circle) (hd : ∀ᵐ x ∂μ, ∏ j, f a j x = d) :
    ∀ i, ∃ e : Circle, ∀ᵐ x ∂μ, ∏ j, f i j x = e := by
  have ht : ∀ᵐ x ∂μ, ∏ i, ∏ j, f i j x = ∏ j, c j := by
    filter_upwards [ae_all_iff.mpr hc] with x hx
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl (fun j _ => hx j)
  have hp : ∀ᵐ x ∂μ,
      ∏ i : (Finset.univ.erase a : Finset I), ∏ j, f i j x = (∏ j, c j) / d := by
    filter_upwards [ht,hd] with x htx hdx
    rw [Finset.prod_coe_sort (Finset.univ.erase a) (fun i => ∏ j, f i j x)]
    apply (eq_div_iff_mul_eq').mpr
    rw [←hdx,Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    exact htx
  have hfm (i : (Finset.univ.erase a : Finset I)) : Measurable (fun x => ∏ j, f i j x) :=
    Finset.measurable_prod _ (fun j _ => hf i j)
  have he := independent_circle_product_constant μ
    (fun i : (Finset.univ.erase a : Finset I) => fun x => ∏ j, f i j x)
    hfm hind ((∏ j, c j) / d) hp
  intro i
  by_cases hi : i = a
  · subst i; exact ⟨d,hd⟩
  · exact he ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩⟩
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
lemma whole_rows_independent_fibre (hM : M.IsSaturated) (a : I) :
    ∀ᵐ e ∂M.parameterLaw 2, iIndepFun
      (fun i : (Finset.univ.erase a : Finset I) => plane 1 0 (i : I)) (M.ownKernel 2 e) := by
  have hp := ConditionalFibres.marginal (measurable_parents M (Finset.univ.erase a) 1)
    (M.ownKernel_conditional 2)
    (rows_conditional M hM (Finset.univ.erase a) (by
      intro he; have := Finset.mem_univ a; rw [←he] at this; exact Finset.notMem_erase a _ this) 0)
  filter_upwards [hp] with e he
  change MeasurePreserving _ _ (Measure.pi (fun i : (Finset.univ.erase a : Finset I) =>
    M.ownKernel 1 (plane 1 0 (i : I) e))) at he
  have h := iIndepFun_pi (μ := fun i : (Finset.univ.erase a : Finset I) =>
    M.ownKernel 1 (plane 1 0 (i : I) e)) (fun _ => measurable_id.aemeasurable)
  rw [←he.map_eq] at h
  exact (iIndepFun_map_iff_measurable (M.ownKernel 2 e)
    (fun (z : ∀ _ : (Finset.univ.erase a : Finset I), Arr I M.Y 1) i => z i)
    (fun y i => plane 1 0 (i : I) y) (fun i => measurable_pi_apply i)
    (measurable_parents M _ _)).mp h
lemma rawSquare_marginals (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M) :
    ∀ᵐ e ∂M.parameterLaw 2, (∀ i, MeasurePreserving
      (rawTuple M ∘ plane 1 0 i) (M.ownKernel 2 e) (Λ (plane 1 0 i e))) ∧
      (∀ j, MeasurePreserving (rawTuple M ∘ plane 1 (Fin.last 1) j)
        (M.ownKernel 2 e) (Λ (plane 1 (Fin.last 1) j e))) := by
  have hrow (i : I) : ∀ᵐ e ∂M.parameterLaw 2,
      Λ (plane 1 0 i e) = rawTupleKernel M (plane 1 0 i e) :=
    (show MeasurePreserving (plane 1 0 i) (M.parameterLaw 2) (M.parameterLaw 1) from
      ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hL
  have hcol (j : I) : ∀ᵐ e ∂M.parameterLaw 2,
      Λ (plane 1 (Fin.last 1) j e) = rawTupleKernel M (plane 1 (Fin.last 1) j e) :=
    (show MeasurePreserving (plane 1 (Fin.last 1) j) (M.parameterLaw 2) (M.parameterLaw 1) from
      ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hL
  filter_upwards [ae_all_iff.mpr hrow,ae_all_iff.mpr hcol,
    ae_all_iff.mpr (row_marginal_fibre M hM hI),ae_all_iff.mpr (column_marginal_fibre M hI)]
    with e hr hc hmr hmc
  constructor
  · intro i
    rw [hr i]
    exact (MeasurePreserving.mk (measurable_rawTuple M)
      (Kernel.map_apply _ (measurable_rawTuple M) _).symm).comp (hmr i)
  · intro j
    rw [hc j]
    exact (MeasurePreserving.mk (measurable_rawTuple M)
      (Kernel.map_apply _ (measurable_rawTuple M) _).symm).comp (hmc j)
lemma rawSquare_exact_consistency (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j))) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ (q : I → I → HilbertCode (M.ownKernel 0)) (a : I),
      (∀ j, (plane 1 (Fin.last 1) j e,fun i => q i j) ∈
        exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)) →
      (plane 1 0 a e,q a) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∀ i, (plane 1 0 i e,q i) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) := by
  filter_upwards [rawSquare_marginals M hM hI Λ hL,
    ae_all_iff.mpr (whole_rows_independent_fibre M hM)] with e hmar hind q a hcodes hr
  let f : I → I → Arr I M.Y 2 → Circle := fun i j y =>
    HilbertCode.circleRep (q i j) (missingRow M 0 j i y)
  have hf (i j : I) : Measurable (f i j) :=
    (HilbertCode.measurable_circleRep_fixed _).comp (measurable_missingRow M _ _ _)
  choose c hconst using fun j => exactCode_circle_tuple (M.ownKernel 0) Λ (tupleParameter M)
    (hm _) (hcodes j)
  have hcol (j : I) : ∀ᵐ y ∂M.ownKernel 2 e, ∏ i, f i j y = c j := by
    have h := (hmar.2 j).quasiMeasurePreserving.ae (hconst j)
    convert h using 1
    congr! 3 with y i
    exact congrArg (HilbertCode.circleRep (q i j)) (congrFun (plane_first_last M 0 i j) y).symm
  obtain ⟨d,hd⟩ := exactCode_circle_tuple (M.ownKernel 0) Λ (tupleParameter M) (hm _) hr
  have hrow : ∀ᵐ y ∂M.ownKernel 2 e, ∏ j, f a j y = d :=
    (hmar.1 a).quasiMeasurePreserving.ae hd
  have hi : iIndepFun (fun i : (Finset.univ.erase a : Finset I) => fun y => ∏ j, f i j y)
      (M.ownKernel 2 e) := by
    exact (hind a).comp (fun (i : (Finset.univ.erase a : Finset I)) (y : Arr I M.Y 1) =>
      ∏ j, HilbertCode.circleRep (q i j) (plane 0 0 j y)) (fun i =>
        Finset.measurable_prod _ (fun j _ =>
          (HilbertCode.measurable_circleRep_fixed _).comp (measurable_plane _ _ _)))
  have hex := circle_square_consistency (M.ownKernel 2 e) f hf a hi c hcol d hrow
  intro i
  obtain ⟨b,hb⟩ := hex i
  have hbe : ∀ᵐ z ∂Λ (plane 1 0 i e), ∏ j, HilbertCode.circleRep (q i j) (z j) = b := by
    have hh := ae_map_descent (P := fun z : I → Arr I M.Y 0 =>
      ∏ j, HilbertCode.circleRep (q i j) (z j) = b)
      (M.ownKernel 2 e) (hmar.1 i).measurable hb
    rwa [(hmar.1 i).map_eq] at hh
  apply exactCode_of_circle_tuple (M.ownKernel 0) Λ (tupleParameter M) (hm _) _ _ b hbe
  · intro j
    exact ((hcodes j).1 i).trans (parameter_cell_commute M i j e).symm
  · intro j
    exact (hcodes j).2.1 i
end ArrayObjects.Object.Rolled
open MeasureTheory Set
variable {U Z : Type*} [MeasurableSpace U] [MeasurableSpace Z] [MeasurableEq Z]
lemma enumerate_without_repetition (S : Set (U × Z))
    (D : ℕ → Set U) (s : ℕ → U → Z)
    (hD : ∀ n, MeasurableSet (D n)) (hs : ∀ n, Measurable (s n))
    (hm : ∀ n u, u ∈ D n → (u,s n u) ∈ S)
    (hc : ∀ u z, (u,z) ∈ S → ∃ n, u ∈ D n ∧ s n u = z) :
    ∃ E : ℕ → Set U, (∀ n, MeasurableSet (E n)) ∧
      (∀ n, E n ⊆ D n) ∧
      (∀ n u, u ∈ E n → (u,s n u) ∈ S) ∧
      (∀ u z, (u,z) ∈ S → ∃ n, u ∈ E n ∧ s n u = z) ∧
      (∀ u n m, u ∈ E n → u ∈ E m → s n u = s m u → n = m) := by
  classical
  let E : ℕ → Set U := fun n => D n \ ⋃ m < n, {u | u ∈ D m ∧ s m u = s n u}
  have hED (n) : E n ⊆ D n := fun _ h => h.1
  refine ⟨E,?_,hED,(fun n u h => hm n u (hED n h)),?_,?_⟩
  · intro n
    exact (hD n).diff (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      (hD m).inter (measurableSet_eq_fun (hs m) (hs n)))
  · intro u z hz
    have hex := hc u z hz
    let n := Nat.find hex
    have hn : u ∈ D n ∧ s n u = z := Nat.find_spec hex
    refine ⟨n,⟨hn.1,?_⟩,hn.2⟩
    intro hu
    obtain ⟨m,hem⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hmn,he⟩ := Set.mem_iUnion.mp hem
    exact Nat.find_min hex hmn ⟨he.1,he.2.trans hn.2⟩
  · intro u n m hn hm he
    have hnot (n m : ℕ) (hn : u ∈ E n) (hm : u ∈ E m) (he : s n u = s m u) : ¬n < m := by
      intro hnm
      exact hm.2 (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨hnm,hn.1,he⟩⟩)
    exact Nat.le_antisymm (not_lt.mp (hnot m n hm hn he.symm)) (not_lt.mp (hnot n m hn hm he))
end Rokhlin
end
end OAI
namespace OAI
noncomputable section
namespace Rokhlin
section
open MeasureTheory Set
open scoped ENNReal BigOperators
variable {U Z : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]
structure BorelFibreEnumeration (S : Set (U × Z)) where
  domain : ℕ → Set U
  section_ : ℕ → U → Z
  measurable_domain : ∀ n, MeasurableSet (domain n)
  measurable_section : ∀ n, Measurable (section_ n)
  mem : ∀ n u, u ∈ domain n → (u,section_ n u) ∈ S
  cover : ∀ u z, (u,z) ∈ S → ∃ n, u ∈ domain n ∧ section_ n u = z
  unique : ∀ u n m, u ∈ domain n → u ∈ domain m → section_ n u = section_ m u → n = m
namespace BorelFibreEnumeration
variable {S : Set (U × Z)} (E : BorelFibreEnumeration S)
def indexDomain : Set (U × ℕ) := {x | x.1 ∈ E.domain x.2}
omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma measurable_indexDomain : MeasurableSet E.indexDomain := by
  have he : E.indexDomain = ⋃ n, E.domain n ×ˢ {n} := by
    ext x; simp [indexDomain]
  rw [he]
  exact MeasurableSet.iUnion (fun n => (E.measurable_domain n).prod (measurableSet_singleton n))
instance : StandardBorelSpace E.indexDomain := E.measurable_indexDomain.standardBorel
def point (x : E.indexDomain) : U × Z := (x.val.1,E.section_ x.val.2 x.val.1)
omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma measurable_point : Measurable E.point := by
  apply measurable_subtype_coe.fst.prodMk
  have h : Measurable (fun x : U × ℕ => E.section_ x.2 x.1) :=
    measurable_from_prod_countable_left (fun n => E.measurable_section n)
  exact h.comp measurable_subtype_coe
omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma injective_point : Function.Injective E.point := by
  intro x y h
  have hu : x.val.1 = y.val.1 := congrArg (fun p : U × Z => p.1) h
  have hn : x.val.2 = y.val.2 := E.unique x.val.1 x.val.2 y.val.2 x.property
    (by rw [hu]; exact y.property) (by
      have hh := congrArg (fun p : U × Z => p.2) h
      change E.section_ x.val.2 x.val.1 = E.section_ y.val.2 y.val.1 at hh
      rwa [←hu] at hh)
  exact Subtype.ext (Prod.ext hu hn)
lemma measurableEmbedding_point : MeasurableEmbedding E.point :=
  E.measurable_point.measurableEmbedding E.injective_point
def indexMeasure (ν : Measure U) : Measure E.indexDomain :=
  (ν.prod Measure.count).comap Subtype.val
instance indexMeasure_sigmaFinite (ν : Measure U) [SigmaFinite ν] : SigmaFinite (E.indexMeasure ν) := by
  apply SigmaFinite.of_map (E.indexMeasure ν) measurable_subtype_coe.aemeasurable
  change SigmaFinite (Measure.map Subtype.val ((ν.prod Measure.count).comap Subtype.val))
  rw [map_comap_subtype_coe E.measurable_indexDomain]
  infer_instance
def measure (ν : Measure U) : Measure (U × Z) := (E.indexMeasure ν).map E.point
instance measure_sigmaFinite (ν : Measure U) [SigmaFinite ν] : SigmaFinite (E.measure ν) :=
  E.measurableEmbedding_point.sigmaFinite_map
lemma ae_mem (ν : Measure U) : ∀ᵐ x ∂E.measure ν, x ∈ S := by
  rw [measure,E.measurableEmbedding_point.ae_map_iff]
  exact Filter.Eventually.of_forall (fun x => E.mem _ _ x.property)
lemma lintegral_measure (ν : Measure U) [SigmaFinite ν]
    (F : U × Z → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂E.measure ν = ∫⁻ u, ∑' n, (E.domain n).indicator
      (fun u => F (u,E.section_ n u)) u ∂ν := by
  rw [measure,E.measurableEmbedding_point.lintegral_map]
  change (∫⁻ x : E.indexDomain, F (x.val.1,E.section_ x.val.2 x.val.1)
    ∂(ν.prod Measure.count).comap Subtype.val) = _
  rw [MeasureTheory.lintegral_subtype_comap E.measurable_indexDomain
    (fun x : U × ℕ => F (x.1,E.section_ x.2 x.1))]
  rw [←lintegral_indicator E.measurable_indexDomain]
  have hm : Measurable (fun x : U × ℕ => E.indexDomain.indicator
      (fun x => F (x.1,E.section_ x.2 x.1)) x) := by
    apply Measurable.indicator _ E.measurable_indexDomain
    exact hF.comp (measurable_fst.prodMk
      (measurable_from_prod_countable_left E.measurable_section))
  rw [lintegral_prod _ hm.aemeasurable]
  congr 1
  funext u
  rw [lintegral_count]
  rfl
end BorelFibreEnumeration
end
section
open MeasureTheory ProbabilityTheory Set
variable {U Y : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  (κ : Kernel U Y) [IsMarkovKernel κ]
lemma separated_family_enumeration (S : Set (U × HilbertCode κ)) (hS : MeasurableSet S)
    (hb : ∀ u q, (u,q) ∈ S → q.base = u)
    (hsep : ∀ u q r, (u,q) ∈ S → (u,r) ∈ S → q ≠ r → 1 ≤ HilbertCode.distance q r) :
    Nonempty (BorelFibreEnumeration S) := by
  obtain ⟨D,s,hD,hs,_,hm,hc⟩ := separated_family_sections κ S hS hb hsep
  obtain ⟨E,hE,_,he,hec,heu⟩ := enumerate_without_repetition S D s hD hs hm hc
  exact ⟨⟨E,s,hE,hs,he,hec,heu⟩⟩
end
namespace BorelFibreEnumeration
open MeasureTheory Set
open scoped ENNReal BigOperators
variable {U Z V W : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  [MeasurableSpace V] [StandardBorelSpace V]
  [MeasurableSpace W] [StandardBorelSpace W]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)
def fibreEquiv (u : U) : {n : ℕ // u ∈ E.domain n} ≃ {z : Z // (u,z) ∈ S} := by
  let f : {n : ℕ // u ∈ E.domain n} → {z : Z // (u,z) ∈ S} :=
    fun n => ⟨E.section_ n u,E.mem n u n.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro n m he
    exact Subtype.ext (E.unique u n m n.property m.property (congrArg Subtype.val he))
  · intro z
    obtain ⟨n,hn,he⟩ := E.cover u z.val z.property
    exact ⟨⟨n,hn⟩,Subtype.ext he⟩
omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma sum_sections (u : U) (g : U × Z → ℝ≥0∞) :
    ∑' n, (E.domain n).indicator (fun u => g (u,E.section_ n u)) u =
      ∑' z : {z : Z // (u,z) ∈ S}, g (u,z.val) := by
  classical
  have he := (E.fibreEquiv u).tsum_eq (fun z => g (u,z.val))
  change (∑' n : {n : ℕ // u ∈ E.domain n}, g (u,E.section_ n u)) = _ at he
  have hs := tsum_subtype {n : ℕ | u ∈ E.domain n} (fun n => g (u,E.section_ n u))
  simpa only [Set.indicator_apply,Set.mem_ofPred_eq] using hs.symm.trans he
lemma measurePreserving_fibrewise {R : Set (V × W)} (D : BorelFibreEnumeration R)
    (ν : Measure U) [SigmaFinite ν] (ρ : Measure V) [SigmaFinite ρ]
    (t : U → V) (ht : MeasurePreserving t ν ρ)
    (f : U × Z → W) (hf : Measurable f)
    (he : ∀ᵐ u ∂ν, ∃ e : {z : Z // (u,z) ∈ S} ≃ {w : W // (t u,w) ∈ R},
      ∀ z, (e z).val = f (u,z.val)) :
    MeasurePreserving (fun x : U × Z => (t x.1,f x)) (E.measure ν) (D.measure ρ) := by
  have hm : Measurable (fun x : U × Z => (t x.1,f x)) := (ht.measurable.comp measurable_fst).prodMk hf
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hm]
  have hleft := E.lintegral_measure ν (fun x => F (t x.1,f x)) (hF.comp hm)
  rw [hleft,D.lintegral_measure ρ F hF]
  have hsum : Measurable (fun v => ∑' n, (D.domain n).indicator
      (fun v => F (v,D.section_ n v)) v) := by
    apply Measurable.tsum
    intro n
    exact (hF.comp (measurable_id.prodMk (D.measurable_section n))).indicator (D.measurable_domain n)
  rw [←ht.lintegral_comp hsum]
  apply lintegral_congr_ae
  filter_upwards [he] with u hu
  obtain ⟨e,he⟩ := hu
  rw [E.sum_sections u (fun x => F (t x.1,f x)),D.sum_sections (t u) F]
  have hh := e.tsum_eq (fun w => F (t u,w.val))
  simpa only [he] using hh
end BorelFibreEnumeration
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {P U Y I : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
lemma exactCode_enumeration (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) :
    Nonempty (BorelFibreEnumeration (exactCodeSet κ Λ u)) := by
  obtain ⟨D,s,hD,hs,_,hm,_,hc⟩ := exactCode_sections κ Λ u hu hk hm hind
  obtain ⟨E,hE,_,he,hec,heu⟩ := enumerate_without_repetition (exactCodeSet κ Λ u)
    D s hD hs hm (fun p a ha => hc (p,a) ha)
  exact ⟨⟨E,s,hE,hs,he,hec,heu⟩⟩
def exactFibreSlotEquiv (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    (S : Set (U × HilbertCode κ)) (p : P) (i : I)
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} =
      {q | (u p i,q) ∈ S}) :
    {a : I → HilbertCode κ // (p,a) ∈ exactCodeSet κ Λ u} ≃
      {q : HilbertCode κ // (u p i,q) ∈ S} := by
  let f : {a : I → HilbertCode κ // (p,a) ∈ exactCodeSet κ Λ u} →
      {q : HilbertCode κ // (u p i,q) ∈ S} := fun a =>
    ⟨a.val i,by exact (Set.ext_iff.mp hS _).mp ⟨a.val,a.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    exact Subtype.ext (exactCode_unique_slot κ Λ u hk hm hind a.property b.property i
      (congrArg Subtype.val he))
  · intro q
    obtain ⟨a,ha,he⟩ := (Set.ext_iff.mp hS _).mpr q.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
lemma exactCounting_slot_preserving (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    (S : Set (U × HilbertCode κ)) (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet κ Λ u))
    (π : Measure P) [SigmaFinite π] (ν : Measure U) [SigmaFinite ν]
    (i : I) (hui : MeasurePreserving (fun p => u p i) π ν)
    (hS : ∀ᵐ p ∂π, {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} =
      {q | (u p i,q) ∈ S}) :
    MeasurePreserving (fun x : P × (I → HilbertCode κ) => (u x.1 i,x.2 i))
      (Eπ.measure π) (E.measure ν) := by
  apply Eπ.measurePreserving_fibrewise E π ν (fun p => u p i) hui
    (fun x => x.2 i) ((measurable_pi_apply i).comp measurable_snd)
  filter_upwards [hS] with p hp
  exact ⟨exactFibreSlotEquiv κ Λ u hk hm hind S p i hp,fun _ => rfl⟩
end
section
open MeasureTheory ProbabilityTheory Set
variable {P Q U Y I : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace Q] [StandardBorelSpace Q]
  [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (row col : Q → I → P)
def exactSquareSet : Set (Q × (I → I → HilbertCode κ)) :=
  {eq | (∀ a, (row eq.1 a,eq.2 a) ∈ exactCodeSet κ Λ u) ∧
    (∀ s, (col eq.1 s,fun a => eq.2 a s) ∈ exactCodeSet κ Λ u)}
omit [StandardBorelSpace P] [StandardBorelSpace Q] [DecidableEq I] in
lemma measurableSet_exactSquareSet (hu : Measurable u) (hr : Measurable row) (hc : Measurable col) :
    MeasurableSet (exactSquareSet κ Λ u row col) := by
  have hrow (a : I) : MeasurableSet {eq : Q × (I → I → HilbertCode κ) |
      (row eq.1 a,eq.2 a) ∈ exactCodeSet κ Λ u} :=
    (measurableSet_exactCodeSet κ Λ u hu).preimage
      ((((measurable_pi_apply a).comp hr).comp measurable_fst).prodMk
        ((measurable_pi_apply a).comp measurable_snd))
  have hcol (s : I) : MeasurableSet {eq : Q × (I → I → HilbertCode κ) |
      (col eq.1 s,fun a => eq.2 a s) ∈ exactCodeSet κ Λ u} := by
    apply (measurableSet_exactCodeSet κ Λ u hu).preimage
    apply (((measurable_pi_apply s).comp hc).comp measurable_fst).prodMk
    exact measurable_pi_iff.mpr (fun a => (measurable_pi_apply s).comp
      ((measurable_pi_apply a).comp measurable_snd))
  convert (MeasurableSet.iInter hrow).inter (MeasurableSet.iInter hcol) using 1
  ext eq
  simp [exactSquareSet]
omit [StandardBorelSpace P] [MeasurableSpace Q] [StandardBorelSpace Q] [StandardBorelSpace U] in
lemma exactSquare_unique_cell (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    {e : Q} {q r : I → I → HilbertCode κ}
    (hq : (e,q) ∈ exactSquareSet κ Λ u row col)
    (hr : (e,r) ∈ exactSquareSet κ Λ u row col) (a s : I) (he : q a s = r a s) : q = r := by
  have hc : (fun i => q i s) = fun i => r i s :=
    exactCode_unique_slot κ Λ u hk hm hind (hq.2 s) (hr.2 s) a he
  funext i
  exact exactCode_unique_slot κ Λ u hk hm hind (hq.1 i) (hr.1 i) s (congrFun hc i)
omit [StandardBorelSpace P] [MeasurableSpace Q] [StandardBorelSpace Q] [StandardBorelSpace U] in
lemma exactSquare_separated (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    {e : Q} {q r : I → I → HilbertCode κ}
    (hq : (e,q) ∈ exactSquareSet κ Λ u row col)
    (hr : (e,r) ∈ exactSquareSet κ Λ u row col) (a s : I) (hne : q ≠ r) :
    1 ≤ HilbertCode.distance (q a s) (r a s) := by
  rcases HilbertCode.exact_codes_dichotomy hk (Λ (row e a)) (q a) (r a)
    (fun j => ((hq.1 a).1 j).trans ((hr.1 a).1 j).symm) (hq.1 a).2.1 (hr.1 a).2.1
    (fun j => by simpa only [(hq.1 a).1 j] using hm (row e a) j)
    (hind (row e a)) (hq.1 a).2.2 (hr.1 a).2.2 with h | h
  · exact (hne (exactSquare_unique_cell κ Λ u row col hk hm hind hq hr a s (congrFun h s))).elim
  · exact h s
omit [StandardBorelSpace P] in
lemma exactSquare_enumeration (hu : Measurable u) (hrow : Measurable row) (hcol : Measurable col)
    (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) :
    Nonempty (BorelFibreEnumeration (exactSquareSet κ Λ u row col)) := by
  let A := exactSquareSet κ Λ u row col
  let : StandardBorelSpace A := (measurableSet_exactSquareSet κ Λ u row col hu hrow hcol).standardBorel
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C,_,hcover,_,hemb⟩ := HilbertCode.separated_branches
    (fun t : A => t.1.1) measurable_subtype_coe.fst
    (fun t : A => t.1.2 i₀ i₀)
    ((measurable_pi_apply i₀).comp ((measurable_pi_apply i₀).comp measurable_subtype_coe.snd))
    (by
      intro x y he
      exact ((x.property.1 i₀).1 i₀).trans
        ((congrArg (fun e => u (row e i₀) i₀) he).trans ((y.property.1 i₀).1 i₀).symm))
    1 (by norm_num) (by
      intro x y he hne
      have hy : (x.1.1,y.1.2) ∈ A := by rw [he]; exact y.property
      exact exactSquare_separated κ Λ u row col hk hm hind x.property hy i₀ i₀
        (fun h => hne (Subtype.ext (Prod.ext he h))))
  let d : Q → I → I → HilbertCode κ := fun e a s => HilbertCode.encode (u (row e a) s) 0
  have hd : Measurable d := by
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_pi_iff.mpr
    intro s
    exact MeasurableSection.zero (((measurable_pi_apply s).comp hu).comp
      ((measurable_pi_apply a).comp hrow))
  obtain ⟨D,sec,hD,hs,_,hmem,hcov⟩ := measurable_branch_sections
    (fun t : A => t.1.1) (fun t => t.1.2) measurable_subtype_coe.snd d hd C hcover hemb
  have hm' (n) (e) (he : e ∈ D n) : (e,sec n e) ∈ A := by
    obtain ⟨t,ht,he⟩ := hmem n e he
    rw [he,←ht]
    exact t.property
  have hc' (e) (q) (hq : (e,q) ∈ A) : ∃ n, e ∈ D n ∧ sec n e = q := hcov ⟨(e,q),hq⟩
  obtain ⟨E,hE,_,he,hec,heu⟩ := enumerate_without_repetition A D sec hD hs hm' hc'
  exact ⟨⟨E,sec,hE,hs,he,hec,heu⟩⟩
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
def rawExactSquare : Set (Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0))) :=
  exactSquareSet (M.ownKernel 0) Λ (tupleParameter M)
    (fun e i => plane 1 0 i e) (fun e j => plane 1 (Fin.last 1) j e)
lemma rawSquare_row_completion (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ (a : I) (r : I → HilbertCode (M.ownKernel 0)),
      (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧ q a = r := by
  have hr (a : I) := (show MeasurePreserving (plane 1 0 a)
    (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  have hc (s : I) := (show MeasurePreserving (plane 1 (Fin.last 1) s)
    (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  filter_upwards [ae_all_iff.mpr hr,ae_all_iff.mpr hc,
    rawSquare_exact_consistency M hM (by omega) Λ hL hm] with e hrow hcol hcons a r hr
  have hex (s : I) : ∃ b : I → HilbertCode (M.ownKernel 0),
      (plane 1 (Fin.last 1) s e,b) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) ∧ b a = r s := by
    have hs : (tupleParameter M (plane 1 0 a e) s,r s) ∈ S :=
      (Set.ext_iff.mp (hrow a s) _).mp ⟨r,hr,rfl⟩
    rw [parameter_cell_commute M a s e] at hs
    exact (Set.ext_iff.mp (hcol s a) _).mpr hs
  choose b hb hba using hex
  let q : I → I → HilbertCode (M.ownKernel 0) := fun i s => b s i
  have hqa : q a = r := funext hba
  have hqc (s : I) : (plane 1 (Fin.last 1) s e,fun i => q i s) ∈
      exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) := hb s
  refine ⟨q,⟨hcons q a hqc ?_,hqc⟩,hqa⟩
  rwa [hqa]
lemma rawSquare_column_completion (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ (s : I) (c : I → HilbertCode (M.ownKernel 0)),
      (plane 1 (Fin.last 1) s e,c) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧
        (fun i => q i s) = c := by
  obtain ⟨a⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hr := (show MeasurePreserving (plane 1 0 a) (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  have hc (s : I) := (show MeasurePreserving (plane 1 (Fin.last 1) s)
    (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  filter_upwards [hr,ae_all_iff.mpr hc,rawSquare_row_completion M Λ hM hk hL hm S hS]
    with e hrow hcol hcompl s c hc
  have hs : (tupleParameter M (plane 1 (Fin.last 1) s e) a,c a) ∈ S :=
    (Set.ext_iff.mp (hcol s a) _).mp ⟨c,hc,rfl⟩
  rw [←parameter_cell_commute M a s e] at hs
  obtain ⟨r,hr,hrs⟩ := (Set.ext_iff.mp (hrow s) _).mpr hs
  obtain ⟨q,hq,hqa⟩ := hcompl a r hr
  refine ⟨q,hq,?_⟩
  exact exactCode_unique_slot (M.ownKernel 0) Λ (tupleParameter M) hk hm hind
    (hq.2 s) hc a ((congrFun hqa s).trans hrs)
lemma rawSquare_row_bijective (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (e : Arr I M.U 2) (a : I)
    (hc : ∀ r, (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧ q a = r) :
    ∃ f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} ≃
        {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)},
      ∀ q, (f q).val = q.val a := by
  let f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} →
      {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} :=
    fun q => ⟨q.val a,q.property.1 a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q r he
      apply Subtype.ext
      exact exactSquare_unique_cell (M.ownKernel 0) Λ (tupleParameter M)
        (fun e i => plane 1 0 i e) (fun e j => plane 1 (Fin.last 1) j e) hk hm hind
        q.property r.property a a (congrFun (congrArg Subtype.val he) a)
    · intro r
      obtain ⟨q,hq,he⟩ := hc r.val r.property
      exact ⟨⟨q,hq⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩
lemma rawSquare_col_bijective (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (e : Arr I M.U 2) (s : I)
    (hc : ∀ r, (plane 1 (Fin.last 1) s e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧ (fun i => q i s) = r) :
    ∃ f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} ≃
        {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 (Fin.last 1) s e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)},
      ∀ q, (f q).val = fun i => q.val i s := by
  let f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} →
      {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 (Fin.last 1) s e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} :=
    fun q => ⟨fun i => q.val i s,q.property.2 s⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q r he
      apply Subtype.ext
      exact exactSquare_unique_cell (M.ownKernel 0) Λ (tupleParameter M)
        (fun e i => plane 1 0 i e) (fun e j => plane 1 (Fin.last 1) j e) hk hm hind
        q.property r.property s s (congrFun (congrArg Subtype.val he) s)
    · intro r
      obtain ⟨q,hq,he⟩ := hc r.val r.property
      exact ⟨⟨q,hq⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩
lemma rawCounting_rows_preserving (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a : I) :
    MeasurePreserving (fun x : Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0)) =>
      (plane 1 0 a x.1,x.2 a)) (Eσ.measure (M.parameterLaw 2)) (Eπ.measure (M.parameterLaw 1)) := by
  apply Eσ.measurePreserving_fibrewise Eπ _ _ (plane 1 0 a)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x => x.2 a) ((measurable_pi_apply a).comp measurable_snd)
  filter_upwards [rawSquare_row_completion M Λ hM hk hL hm S hS] with e he
  exact rawSquare_row_bijective M Λ hk hm hind e a (he a)
lemma rawCounting_columns_preserving (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s : I) :
    MeasurePreserving (fun x : Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0)) =>
      (plane 1 (Fin.last 1) s x.1,fun i => x.2 i s))
      (Eσ.measure (M.parameterLaw 2)) (Eπ.measure (M.parameterLaw 1)) := by
  apply Eσ.measurePreserving_fibrewise Eπ _ _ (plane 1 (Fin.last 1) s)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x i => x.2 i s) (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd))
  filter_upwards [rawSquare_column_completion M Λ hM hk hL hm hind S hS] with e he
  exact rawSquare_col_bijective M Λ hk hm hind e s (he s)
lemma rawCounting_coordinate_preserving (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) (i : I) :
    MeasurePreserving (fun x : Arr I M.U 1 × (I → HilbertCode (M.ownKernel 0)) =>
      (tupleParameter M x.1 i,x.2 i)) (Eπ.measure (M.parameterLaw 1)) (E.measure (M.parameterLaw 0)) := by
  apply exactCounting_slot_preserving (M.ownKernel 0) Λ (tupleParameter M) hk hm hind S E Eπ _ _ i
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
  exact hS.mono (fun _ hp => hp i)
end ArrayObjects.Object.Rolled
namespace BorelFibreEnumeration
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {P U Z : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)
def comapBase (t : P → U) (ht : Measurable t) :
    BorelFibreEnumeration {x : P × Z | (t x.1,x.2) ∈ S} where
  domain n := t ⁻¹' E.domain n
  section_ n := E.section_ n ∘ t
  measurable_domain n := ht (E.measurable_domain n)
  measurable_section n := (E.measurable_section n).comp ht
  mem n p hp := E.mem n (t p) hp
  cover p z hz := E.cover (t p) z hz
  unique p n m hn hm he := E.unique (t p) n m hn hm he
lemma ae_base (ν : Measure U) [SigmaFinite ν] {P : U → Prop} (h : ∀ᵐ u ∂ν, P u) :
    ∀ᵐ x ∂E.measure ν, P x.1 := by
  rw [measure,E.measurableEmbedding_point.ae_map_iff]
  have h' : ∀ᵐ x ∂ν.prod Measure.count, P x.1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (Measure.count : Measure ℕ))).ae h
  have hs : ∀ᵐ x ∂(ν.prod Measure.count).restrict E.indexDomain, P x.1 :=
    ae_restrict_of_ae h'
  rw [←map_comap_subtype_coe E.measurable_indexDomain] at hs
  exact (MeasurableEmbedding.subtype_coe E.measurable_indexDomain).ae_map_iff.mp hs
lemma comapBase_preserving (π : Measure P) [SigmaFinite π] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t π ν) :
    MeasurePreserving (fun x : P × Z => (t x.1,x.2)) ((E.comapBase t ht.measurable).measure π)
      (E.measure ν) := by
  apply (E.comapBase t ht.measurable).measurePreserving_fibrewise E π ν t ht
    Prod.snd measurable_snd
  exact Filter.Eventually.of_forall (fun _ => ⟨Equiv.refl _,fun _ => rfl⟩)
omit [StandardBorelSpace P] [MeasurableSpace U] [StandardBorelSpace U] in
lemma lintegral_indicator_kernel (η : Measure P) (D : Set U) (u : U)
    (g : P → ℝ≥0∞) :
    D.indicator (fun _ => ∫⁻ p, g p ∂η) u = ∫⁻ p, D.indicator (fun _ => g p) u ∂η := by
  classical
  by_cases hu : u ∈ D <;> simp [hu]
lemma parameter_conditional (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (η : Kernel U P) [IsMarkovKernel η] (hη : HasCondDistrib id t η μ) :
    HasCondDistrib Prod.fst (fun x : P × Z => (t x.1,x.2))
      (η.comap (Prod.fst : U × Z → U) (@measurable_fst U Z _ ‹MeasurableSpace Z›)) ((E.comapBase t ht.measurable).measure μ) := by
  have hobs := E.comapBase_preserving μ ν t ht
  refine ⟨(hobs.measurable.prodMk measurable_fst).aemeasurable,?_⟩
  rw [hobs.map_eq]
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (hobs.measurable.prodMk measurable_fst)]
  have hleft := (E.comapBase t ht.measurable).lintegral_measure μ
    (fun x : P × Z => F ((t x.1,x.2),x.1)) (hF.comp (hobs.measurable.prodMk measurable_fst))
  rw [hleft]
  rw [Measure.lintegral_compProd hF]
  have hg : Measurable (fun x : U × Z => ∫⁻ p, F (x,p) ∂η x.1) :=
    Measurable.lintegral_kernel_prod_right (f := fun x p => F (x,p)) hF (κ := η.comap (Prod.fst : U × Z → U) measurable_fst)
  simp only [Kernel.comap_apply]
  rw [E.lintegral_measure ν _ hg]
  let H : U × P → ℝ≥0∞ := fun up => ∑' n, (E.domain n).indicator
    (fun u => F ((u,E.section_ n u),up.2)) up.1
  have hH : Measurable H := by
    apply Measurable.tsum
    intro n
    exact ((hF.comp ((measurable_fst.prodMk ((E.measurable_section n).comp measurable_fst)).prodMk
      measurable_snd)).indicator ((E.measurable_domain n).preimage measurable_fst))
  have hpair : MeasurePreserving (fun p => (t p,p)) μ (ν ⊗ₘ η) :=
    ⟨ht.measurable.prodMk measurable_id,by simpa only [ht.map_eq,id_eq] using hη.map_eq⟩
  have he := hpair.lintegral_comp hH
  rw [Measure.lintegral_compProd hH] at he
  change (∫⁻ p, H (t p,p) ∂μ) = _
  rw [he]
  apply lintegral_congr
  intro u
  dsimp only [H]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    symm
    exact lintegral_indicator_kernel (η u) (E.domain n) u (fun p => F ((u,E.section_ n u),p))
  · intro n
    by_cases hu : u ∈ E.domain n
    · have hf : Measurable (fun p : P => F ((u,E.section_ n u),p)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      convert hf.aemeasurable using 1
      ext p
      exact Set.indicator_of_mem hu _
    · simp only [Set.indicator_of_notMem hu]
      exact measurable_const.aemeasurable
end BorelFibreEnumeration
namespace ConditionalTransport
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure Ω} [SFinite μ] {x : Ω → A} {y : Ω → B}
  {κ : Kernel A B} [IsSFiniteKernel κ]
lemma with_observation (h : HasCondDistrib y x κ μ) :
    HasCondDistrib (fun ω => (x ω,y ω)) x (Kernel.id ×ₖ κ) μ := by
  refine ⟨h.aemeasurable_fst.prodMk h.aemeasurable,?_⟩
  have hm : Measurable (fun ab : A × B => (ab.1,ab)) := measurable_fst.prodMk measurable_id
  have hmap : μ.map (fun ω => (x ω,x ω,y ω)) =
      ((μ.map x) ⊗ₘ κ).map (fun ab : A × B => (ab.1,ab)) := by
    rw [←h.map_eq, AEMeasurable.map_map_of_aemeasurable
      hm.aemeasurable h.aemeasurable]
    rfl
  rw [hmap]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm]
  have hf' : Measurable (fun ab : A × B => f (ab.1,ab)) := hf.comp hm
  rw [Measure.lintegral_compProd hf',
    Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  have hfa : Measurable (fun ab : A × B => f (a,ab)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.lintegral_id_prod hfa κ a]
lemma map_observation (h : HasCondDistrib y x κ μ) (f : A × B → C) (hf : Measurable f) :
    HasCondDistrib (fun ω => f (x ω,y ω)) x ((Kernel.id ×ₖ κ).map f) μ :=
  (with_observation h).comp_left hf
end ConditionalTransport
namespace BorelFibreEnumeration
open MeasureTheory ProbabilityTheory Set
variable {P U Z W : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  [MeasurableSpace W] [StandardBorelSpace W]
  {S : Set (P × Z)} (E : BorelFibreEnumeration S)
  {R : Set (U × W)} (D : BorelFibreEnumeration R)
include D in
lemma parameter_conditional_of_fibrewise
    (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (f : P × Z → W) (hf : Measurable f)
    (he : ∀ᵐ p ∂μ, ∃ e : {z : Z // (p,z) ∈ S} ≃ {w : W // (t p,w) ∈ R},
      ∀ z, (e z).val = f (p,z.val))
    (η : Kernel U P) [IsMarkovKernel η] (hη : HasCondDistrib id t η μ) :
    HasCondDistrib Prod.fst (fun x : P × Z => (t x.1,f x))
      (η.comap (Prod.fst : U × W → U) (@measurable_fst U W _ ‹MeasurableSpace W›))
      (E.measure μ) := by
  have hobs : MeasurePreserving (fun x : P × Z => (x.1,f x)) (E.measure μ)
      ((D.comapBase t ht.measurable).measure μ) :=
    E.measurePreserving_fibrewise (D.comapBase t ht.measurable) μ μ id
      (MeasurePreserving.id μ) f hf he
  have hp := D.comapBase_preserving μ ν t ht
  have hc := D.parameter_conditional μ ν t ht η hη
  change HasLaw _ _ _ at hc ⊢
  rw [hp.map_eq] at hc
  have hout : MeasurePreserving (fun x : P × Z => (t x.1,f x)) (E.measure μ) (D.measure ν) :=
    hp.comp hobs
  rw [hout.map_eq]
  exact hc.comp hobs.hasLaw
end BorelFibreEnumeration
namespace Kernel
open MeasureTheory ProbabilityTheory
variable {A B C D E F : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
def depMap (κ : ProbabilityTheory.Kernel A B) (f : A × B → C) : ProbabilityTheory.Kernel A C :=
  (ProbabilityTheory.Kernel.id ×ₖ κ).map f
instance depMap_sfinite (κ : ProbabilityTheory.Kernel A B) [IsSFiniteKernel κ]
    (f : A × B → C) : IsSFiniteKernel (depMap κ f) := by
  unfold depMap
  infer_instance
lemma depMap_markov (κ : ProbabilityTheory.Kernel A B) [IsMarkovKernel κ] (f : A × B → C)
    (hf : Measurable f) : IsMarkovKernel (depMap κ f) := by
  unfold depMap
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ hf
lemma depMap_apply (κ : ProbabilityTheory.Kernel A B) [IsSFiniteKernel κ]
    {f : A × B → C} (hf : Measurable f) (a : A) :
    depMap κ f a = (κ a).map (fun b => f (a,b)) := by
  rw [depMap,ProbabilityTheory.Kernel.map_apply _ hf,
    ProbabilityTheory.Kernel.prod_apply,ProbabilityTheory.Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl
lemma depMap_comap (κ : ProbabilityTheory.Kernel A B) [IsSFiniteKernel κ]
    {f : A × B → C} (hf : Measurable f) (g : D → A) (hg : Measurable g) :
    (depMap κ f).comap g hg = depMap (κ.comap g hg) (fun db => f (g db.1,db.2)) := by
  have hfg : Measurable (fun db : D × B => f (g db.1,db.2)) :=
    hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  ext d : 1
  rw [ProbabilityTheory.Kernel.comap_apply,depMap_apply κ hf,
    depMap_apply _ hfg,
    ProbabilityTheory.Kernel.comap_apply]
lemma depMap_prod (κ : ProbabilityTheory.Kernel A B) (η : ProbabilityTheory.Kernel A C)
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {f : A × B → D} {g : A × C → E} (hf : Measurable f) (hg : Measurable g) :
    depMap (κ ×ₖ η) (fun x => (f (x.1,x.2.1),g (x.1,x.2.2))) =
      depMap κ f ×ₖ depMap η g := by
  have hfg : Measurable (fun x : A × (B × C) => (f (x.1,x.2.1),g (x.1,x.2.2))) :=
    (hf.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hg.comp (measurable_fst.prodMk measurable_snd.snd))
  ext a : 1
  rw [depMap_apply _ hfg,
    ProbabilityTheory.Kernel.prod_apply,ProbabilityTheory.Kernel.prod_apply,
    depMap_apply _ hf,depMap_apply _ hg]
  exact (Measure.map_prod_map (κ a) (η a) (hf.comp measurable_prodMk_left)
    (hg.comp measurable_prodMk_left)).symm
end Kernel
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
abbrev RawLabel := Arr I M.U 0 × HilbertCode (M.ownKernel 0)
abbrev RawLabelTuple := Arr I M.U 1 × (I → HilbertCode (M.ownKernel 0))
def rawLabelSlot (a : I) (x : RawLabelTuple M) : RawLabel M :=
  (tupleParameter M x.1 a,x.2 a)
omit [DecidableEq I] in
lemma measurable_rawLabelSlot (a : I) : Measurable (rawLabelSlot M a) :=
  ((measurable_plane _ _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply a).comp measurable_snd)
def rawMatchedLabel (a b : I) (x : RawLabel M × Arr I M.U 1) : RawLabel M :=
  (tupleParameter M x.2 b,exactMatching (M.ownKernel 0) Λ (tupleParameter M) a (x.2,x.1.2) b)
lemma measurable_rawMatchedLabel (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) (a b : I) :
    Measurable (rawMatchedLabel M Λ a b) := by
  exact ((measurable_plane _ _ _).comp measurable_snd).prodMk
    ((measurable_pi_apply b).comp ((measurable_exactMatching (M.ownKernel 0) Λ
      (tupleParameter M) (measurable_tupleParameter M) hk hm hind a).comp
      (measurable_snd.prodMk measurable_fst.snd)))
def rawLabelTransition (a b : I) : Kernel (RawLabel M) (RawLabel M) :=
  Rokhlin.Kernel.depMap ((M.parameterCoordinateKernel a).comap Prod.fst measurable_fst)
    (rawMatchedLabel M Λ a b)
lemma rawLabelTransition_markov (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) (a b : I) :
    IsMarkovKernel (rawLabelTransition M Λ a b) :=
  Rokhlin.Kernel.depMap_markov _ _ (measurable_rawMatchedLabel M Λ hk hm hind a b)
lemma rawCounting_parameter_given_label (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) (a : I) :
    HasCondDistrib Prod.fst (rawLabelSlot M a)
      ((M.parameterCoordinateKernel a).comap (Prod.fst : RawLabel M → Arr I M.U 0)
        (@measurable_fst (Arr I M.U 0) (HilbertCode (M.ownKernel 0)) _ inferInstance))
      (Eπ.measure (M.parameterLaw 1)) := by
  have he : ∀ᵐ p ∂M.parameterLaw 1, ∃ e :
      {q : I → HilbertCode (M.ownKernel 0) //
        (p,q) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} ≃
      {q : HilbertCode (M.ownKernel 0) // (tupleParameter M p a,q) ∈ S},
      ∀ z, (e z).val = z.val a := by
    filter_upwards [hS] with p hp
    exact ⟨exactFibreSlotEquiv (M.ownKernel 0) Λ (tupleParameter M) hk hm hind S p a
      (hp a),fun _ => rfl⟩
  have hη : HasCondDistrib id (fun p => tupleParameter M p a)
      (M.parameterCoordinateKernel a) (M.parameterLaw 1) :=
    ⟨((measurable_plane _ _ _).prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib measurable_id.aemeasurable).symm⟩
  exact Eπ.parameter_conditional_of_fibrewise E (M.parameterLaw 1) (M.parameterLaw 0)
    (fun p => tupleParameter M p a)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x => x.2 a) ((measurable_pi_apply a).comp measurable_snd) he
    (M.parameterCoordinateKernel a) hη
lemma rawCounting_label_transition (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) (a b : I) :
    HasCondDistrib (rawLabelSlot M b) (rawLabelSlot M a) (rawLabelTransition M Λ a b)
      (Eπ.measure (M.parameterLaw 1)) := by
  have h := ConditionalTransport.map_observation
    (rawCounting_parameter_given_label M Λ hk hm hind S hS E Eπ a)
    (rawMatchedLabel M Λ a b) (measurable_rawMatchedLabel M Λ hk hm hind a b)
  change HasLaw _ _ _ at h ⊢
  apply h.congr
  filter_upwards [Eπ.ae_mem (M.parameterLaw 1)] with v hv
  refine Prod.ext (by rfl) ?_
  refine Prod.ext (by rfl) ?_
  dsimp only [rawLabelSlot,rawMatchedLabel]
  rw [exactMatching_exact (M.ownKernel 0) Λ (tupleParameter M)
    (measurable_tupleParameter M) hk hm hind a hv]
end ArrayObjects.Object.Rolled
namespace BorelFibreEnumeration
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {P Q U Z : Type*} [MeasurableSpace Q] [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)
lemma observation_conditional (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (o : P → Q) (ho : Measurable o) (η : Kernel U Q) [IsMarkovKernel η] (hη : HasCondDistrib o t η μ) :
    HasCondDistrib (fun x : P × Z => o x.1) (fun x : P × Z => (t x.1,x.2))
      (η.comap (Prod.fst : U × Z → U) (@measurable_fst U Z _ ‹MeasurableSpace Z›)) ((E.comapBase t ht.measurable).measure μ) := by
  have hobs := E.comapBase_preserving μ ν t ht
  refine ⟨(hobs.measurable.prodMk (ho.comp measurable_fst)).aemeasurable,?_⟩
  rw [hobs.map_eq]
  apply Measure.ext_of_lintegral
  intro F hF
  have hjoint : Measurable (fun x : P × Z => ((t x.1,x.2),o x.1)) :=
    hobs.measurable.prodMk (ho.comp measurable_fst)
  rw [lintegral_map hF hjoint]
  have hleft := (E.comapBase t ht.measurable).lintegral_measure μ
    (fun x : P × Z => F ((t x.1,x.2),o x.1)) (hF.comp (hobs.measurable.prodMk (ho.comp measurable_fst)))
  rw [hleft]
  rw [Measure.lintegral_compProd hF]
  have hg : Measurable (fun x : U × Z => ∫⁻ p, F (x,p) ∂η x.1) :=
    Measurable.lintegral_kernel_prod_right (f := fun x p => F (x,p)) hF (κ := η.comap (Prod.fst : U × Z → U) measurable_fst)
  simp only [Kernel.comap_apply]
  rw [E.lintegral_measure ν _ hg]
  let H : U × Q → ℝ≥0∞ := fun up => ∑' n, (E.domain n).indicator
    (fun u => F ((u,E.section_ n u),up.2)) up.1
  have hH : Measurable H := by
    apply Measurable.tsum
    intro n
    exact ((hF.comp ((measurable_fst.prodMk ((E.measurable_section n).comp measurable_fst)).prodMk
      measurable_snd)).indicator ((E.measurable_domain n).preimage measurable_fst))
  have hpair : MeasurePreserving (fun p => (t p,o p)) μ (ν ⊗ₘ η) :=
    ⟨ht.measurable.prodMk ho,by simpa only [ht.map_eq] using hη.map_eq⟩
  have he := hpair.lintegral_comp hH
  rw [Measure.lintegral_compProd hH] at he
  change (∫⁻ p, H (t p,o p) ∂μ) = _
  rw [he]
  apply lintegral_congr
  intro u
  dsimp only [H]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    symm
    exact lintegral_indicator_kernel (η u) (E.domain n) u (fun p => F ((u,E.section_ n u),p))
  · intro n
    by_cases hu : u ∈ E.domain n
    · have hf : Measurable (fun p : Q => F ((u,E.section_ n u),p)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      convert hf.aemeasurable using 1
      ext p
      exact Set.indicator_of_mem hu _
    · simp only [Set.indicator_of_notMem hu]
      exact measurable_const.aemeasurable
end BorelFibreEnumeration
section
open MeasureTheory ProbabilityTheory Set
namespace BorelFibreEnumeration
variable {P Q U Z W : Type*} [MeasurableSpace Q] [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  [MeasurableSpace W] [StandardBorelSpace W]
  {S : Set (P × Z)} (E : BorelFibreEnumeration S)
  {R : Set (U × W)} (D : BorelFibreEnumeration R)
include D in
lemma observation_conditional_of_fibrewise
    (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (f : P × Z → W) (hf : Measurable f)
    (he : ∀ᵐ p ∂μ, ∃ e : {z : Z // (p,z) ∈ S} ≃ {w : W // (t p,w) ∈ R},
      ∀ z, (e z).val = f (p,z.val))
    (o : P → Q) (ho : Measurable o) (η : Kernel U Q) [IsMarkovKernel η] (hη : HasCondDistrib o t η μ) :
    HasCondDistrib (fun x : P × Z => o x.1) (fun x : P × Z => (t x.1,f x))
      (η.comap (Prod.fst : U × W → U) (@measurable_fst U W _ ‹MeasurableSpace W›))
      (E.measure μ) := by
  have hobs : MeasurePreserving (fun x : P × Z => (x.1,f x)) (E.measure μ)
      ((D.comapBase t ht.measurable).measure μ) :=
    E.measurePreserving_fibrewise (D.comapBase t ht.measurable) μ μ id
      (MeasurePreserving.id μ) f hf he
  have hp := D.comapBase_preserving μ ν t ht
  have hc := D.observation_conditional μ ν t ht o ho η hη
  change HasLaw _ _ _ at hc ⊢
  rw [hp.map_eq] at hc
  have hout : MeasurePreserving (fun x : P × Z => (t x.1,f x)) (E.measure μ) (D.measure ν) :=
    hp.comp hobs
  rw [hout.map_eq]
  exact hc.comp hobs.hasLaw
end BorelFibreEnumeration
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
abbrev RawLabelSquare := Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0))
def rawLabelRow (a : I) (x : RawLabelSquare M) : RawLabelTuple M := (plane 1 0 a x.1,x.2 a)
def rawLabelColumn (s : I) (x : RawLabelSquare M) : RawLabelTuple M :=
  (plane 1 (Fin.last 1) s x.1,fun a => x.2 a s)
lemma rawCounting_parameter_pair_given_row (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a s t : I) (hst : s ≠ t) :
    HasCondDistrib (fun x : RawLabelSquare M =>
      (plane 1 (Fin.last 1) s x.1,plane 1 (Fin.last 1) t x.1))
      (rawLabelRow M a)
      (((M.parameterCoordinateKernel a).comap (plane 0 0 s) (measurable_plane _ _ _) ×ₖ
        (M.parameterCoordinateKernel a).comap (plane 0 0 t) (measurable_plane _ _ _)).comap
          (Prod.fst : RawLabelTuple M → Arr I M.U 1)
          (@measurable_fst (Arr I M.U 1) (I → HilbertCode (M.ownKernel 0)) _ inferInstance)) (Eσ.measure (M.parameterLaw 2)) := by
  have he := (rawSquare_row_completion M Λ hM hk hL hm S hS).mono
    (fun e he => rawSquare_row_bijective M Λ hk hm hind e a (he a))
  exact Eσ.observation_conditional_of_fibrewise Eπ _ _ (plane 1 0 a)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x => x.2 a) ((measurable_pi_apply a).comp measurable_snd) he
    (fun e => (plane 1 (Fin.last 1) s e,plane 1 (Fin.last 1) t e))
    ((measurable_plane _ _ _).prodMk (measurable_plane _ _ _)) _
    (parameter_pair_geometry M hM hk a s t hst)
lemma rawCounting_target_pair_given_row (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a b s t : I) (hst : s ≠ t) :
    HasCondDistrib (fun x : RawLabelSquare M =>
      (rawLabelSlot M s (rawLabelRow M b x),rawLabelSlot M t (rawLabelRow M b x)))
      (rawLabelRow M a)
      ((rawLabelTransition M Λ a b).comap (rawLabelSlot M s) (measurable_rawLabelSlot M s) ×ₖ
       (rawLabelTransition M Λ a b).comap (rawLabelSlot M t) (measurable_rawLabelSlot M t))
      (Eσ.measure (M.parameterLaw 2)) := by
  let κ := (M.parameterCoordinateKernel a).comap (Prod.fst : RawLabel M → Arr I M.U 0)
    (@measurable_fst (Arr I M.U 0) (HilbertCode (M.ownKernel 0)) _ inferInstance)
  let fs : RawLabelTuple M × Arr I M.U 1 → RawLabel M :=
    fun x => rawMatchedLabel M Λ a b (rawLabelSlot M s x.1,x.2)
  let ft : RawLabelTuple M × Arr I M.U 1 → RawLabel M :=
    fun x => rawMatchedLabel M Λ a b (rawLabelSlot M t x.1,x.2)
  have hfs : Measurable fs := (measurable_rawMatchedLabel M Λ hk hm hind a b).comp
    (((measurable_rawLabelSlot M s).comp measurable_fst).prodMk measurable_snd)
  have hft : Measurable ft := (measurable_rawMatchedLabel M Λ hk hm hind a b).comp
    (((measurable_rawLabelSlot M t).comp measurable_fst).prodMk measurable_snd)
  have hpair : Measurable (fun x : RawLabelTuple M × (Arr I M.U 1 × Arr I M.U 1) =>
      (fs (x.1,x.2.1),ft (x.1,x.2.2))) :=
    (hfs.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hft.comp (measurable_fst.prodMk measurable_snd.snd))
  have hbase := rawCounting_parameter_pair_given_row M Λ hM hk hL hm hind S hS Eπ Eσ a s t hst
  have hker : (((M.parameterCoordinateKernel a).comap (plane 0 0 s) (measurable_plane _ _ _) ×ₖ
        (M.parameterCoordinateKernel a).comap (plane 0 0 t) (measurable_plane _ _ _)).comap
          (Prod.fst : RawLabelTuple M → Arr I M.U 1)
            (@measurable_fst (Arr I M.U 1) (I → HilbertCode (M.ownKernel 0)) _ inferInstance)) =
      κ.comap (rawLabelSlot M s) (measurable_rawLabelSlot M s) ×ₖ
      κ.comap (rawLabelSlot M t) (measurable_rawLabelSlot M t) := by
    ext x : 1
    simp only [Kernel.comap_apply,Kernel.prod_apply,κ,rawLabelSlot,tupleParameter]
  rw [hker] at hbase
  have h := ConditionalTransport.map_observation hbase _ hpair
  change HasCondDistrib _ _ (Rokhlin.Kernel.depMap _ _) _ at h
  rw [Rokhlin.Kernel.depMap_prod _ _ hfs hft] at h
  have hs := Rokhlin.Kernel.depMap_comap κ
    (measurable_rawMatchedLabel M Λ hk hm hind a b) (rawLabelSlot M s) (measurable_rawLabelSlot M s)
  have ht := Rokhlin.Kernel.depMap_comap κ
    (measurable_rawMatchedLabel M Λ hk hm hind a b) (rawLabelSlot M t) (measurable_rawLabelSlot M t)
  change (rawLabelTransition M Λ a b).comap _ _ = Rokhlin.Kernel.depMap _ fs at hs
  change (rawLabelTransition M Λ a b).comap _ _ = Rokhlin.Kernel.depMap _ ft at ht
  rw [←hs,←ht] at h
  change HasLaw _ _ _ at h ⊢
  apply h.congr
  filter_upwards [Eσ.ae_mem (M.parameterLaw 2)] with x hx
  refine Prod.ext (by rfl) ?_
  dsimp only [fs,ft,rawMatchedLabel,rawLabelSlot,rawLabelRow]
  rw [exactMatching_exact (M.ownKernel 0) Λ (tupleParameter M)
      (measurable_tupleParameter M) hk hm hind a (hx.2 s),
    exactMatching_exact (M.ownKernel 0) Λ (tupleParameter M)
      (measurable_tupleParameter M) hk hm hind a (hx.2 t)]
  rw [parameter_cell_commute M b s x.1,parameter_cell_commute M b t x.1]
end ArrayObjects.Object.Rolled
end
namespace SigmaFiniteConditional
open MeasureTheory ProbabilityTheory
variable {Ω A B : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure Ω} [SigmaFinite μ] {x : Ω → A} {y : Ω → B}
  {κ : Kernel A B} [IsMarkovKernel κ]
omit [SigmaFinite μ] in
lemma sigmaFinite_trim (hx : Measurable x) [hσ : SigmaFinite (μ.map x)] :
    SigmaFinite (μ.trim hx.comap_le) := by
  rw [←map_trim_comap hx] at hσ
  exact SigmaFinite.of_map _ (Measurable.of_comap_le (le_refl _)).aemeasurable hσ
lemma condExp_of_kernel (hx : Measurable x) [SigmaFinite (μ.map x)]
    (h : HasCondDistrib y x κ μ) (g : B → ℂ) (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω => g (y ω)) μ) :
    μ[(fun ω => g (y ω)) | MeasurableSpace.comap x inferInstance] =ᵐ[μ]
      (fun ω => ∫ b, g b ∂κ (x ω)) := by
  let := sigmaFinite_trim (μ := μ) hx
  have hm : StronglyMeasurable (fun a => ∫ b, g b ∂κ a) := hg.integral_kernel
  have hj : Integrable (fun ab : A × B => g ab.2) ((μ.map x) ⊗ₘ κ) := by
    rw [←h.map_eq]
    exact (integrable_map_measure (hg.comp_measurable measurable_snd).aestronglyMeasurable
      h.aemeasurable).mpr hgi
  have hi : Integrable (fun a => ∫ b, g b ∂κ a) (μ.map x) := by
    exact hj.integral_compProd
  have hix : Integrable (fun ω => ∫ b, g b ∂κ (x ω)) μ :=
    (integrable_map_measure hm.aestronglyMeasurable hx.aemeasurable).mp hi
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hgi
    (fun _ _ _ => hix.integrableOn) _
    ((hm.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable)
  rintro _ ⟨s,hs,rfl⟩ _
  rw [←setIntegral_map hs hm.aestronglyMeasurable hx.aemeasurable]
  have he := Measure.setIntegral_compProd hs MeasurableSet.univ hj.integrableOn
  simp only [Measure.restrict_univ] at he
  rw [←he,←h.map_eq]
  have hgm : AEStronglyMeasurable (fun ab : A × B => g ab.2)
      (μ.map (fun ω => (x ω,y ω))) := (hg.comp_measurable measurable_snd).aestronglyMeasurable
  rw [setIntegral_map (hs.prod MeasurableSet.univ) hgm h.aemeasurable]
  have hset : (fun ω => (x ω,y ω)) ⁻¹' (s ×ˢ Set.univ) = x ⁻¹' s := by
    ext ω
    simp
  rw [hset]
end SigmaFiniteConditional
namespace JoiningOperator
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
section
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure Ω} [SigmaFinite μ] {ν : Measure X} [SigmaFinite ν]
  {ρ : Measure Y} {τ : Measure Z} [SigmaFinite τ]
  {x : Ω → X} {y : Ω → Y} {z : X → Z}
omit [SigmaFinite μ] in
lemma operator_ae_eq_condExp_integrable
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (g : Lp ℂ 2 ρ) (hgi : Integrable (g : Y → ℂ) ρ) :
    (fun ω => operator hx hy g (x ω)) =ᵐ[μ]
      μ[(fun ω => g (y ω)) | MeasurableSpace.comap x inferInstance] := by
  have hσ : SigmaFinite (μ.map x) := by rw [hx.map_eq]; infer_instance
  let := SigmaFiniteConditional.sigmaFinite_trim (μ := μ) hx.measurable
  have hp := pull_adjoint_projection hx (pull hy g)
  have hi : Integrable (pull hy g : Ω → ℂ) μ :=
    ((hy.integrable_comp g.1.stronglyMeasurable.aestronglyMeasurable).mpr hgi).congr (Lp.coeFn_compMeasurePreserving g hy).symm
  have hc := (Lp.memLp (pull hy g)).condExpL2_ae_eq_condExp' (𝕜 := ℂ) hx.measurable.comap_le hi
  rw [Lp.toLp_coeFn, ←hp] at hc
  exact (Lp.coeFn_compMeasurePreserving (operator hx hy g) hx).symm.trans
    (hc.trans (condExp_congr_ae (Lp.coeFn_compMeasurePreserving g hy)))
lemma screened_operator_integrable
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (hz : MeasurePreserving z ν τ) {κ : Kernel Z Y} [IsMarkovKernel κ]
    (h : HasCondDistrib y x (κ.comap z hz.measurable) μ)
    (g : Lp ℂ 2 ρ) (hgi : Integrable (g : Y → ℂ) ρ) :
    operator hx hy g = (pull hz ∘L operator (hz.comp hx) hy) g := by
  have hσx : SigmaFinite (μ.map x) := by rw [hx.map_eq]; infer_instance
  have hσz : SigmaFinite (μ.map (z ∘ x)) := by rw [(hz.comp hx).map_eq]; infer_instance
  apply (Lp.compMeasurePreservingₗᵢ ℂ x hx).injective
  change pull hx (operator hx hy g) = (pull hx ∘L pull hz) (operator (hz.comp hx) hy g)
  rw [←pull_comp]
  apply Lp.ext
  have hi : Integrable (fun ω => g (y ω)) μ := (hy.integrable_comp g.1.stronglyMeasurable.aestronglyMeasurable).mpr hgi
  have hce := (SigmaFiniteConditional.condExp_of_kernel hx.measurable h g
    g.1.stronglyMeasurable hi).trans
    (SigmaFiniteConditional.condExp_of_kernel (hz.measurable.comp hx.measurable)
      h.comp_right g g.1.stronglyMeasurable hi).symm
  exact (Lp.coeFn_compMeasurePreserving _ hx).trans
    ((operator_ae_eq_condExp_integrable hx hy g hgi).trans
      (hce.trans ((operator_ae_eq_condExp_integrable (hz.comp hx) hy g hgi).symm.trans
        (Lp.coeFn_compMeasurePreserving _ (hz.comp hx)).symm)))
theorem screened_operator_sigmaFinite
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (hz : MeasurePreserving z ν τ) {κ : Kernel Z Y} [IsMarkovKernel κ]
    (h : HasCondDistrib y x (κ.comap z hz.measurable) μ) :
    operator hx hy = pull hz ∘L operator (hz.comp hx) hy := by
  apply ContinuousLinearMap.ext
  apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun g => operator hx hy g = (pull hz ∘L operator (hz.comp hx) hy) g)
  · intro c s hs hμs
    apply screened_operator_integrable hx hy hz h
    change Integrable (indicatorConstLp 2 hs hμs.ne c : Y → ℂ) ρ
    apply Integrable.congr _ (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)).symm
    exact (integrable_indicator_iff hs).mpr (integrableOn_const (C := c) hμs.ne)
  · intro f g hf hg hfg hF hG
    simp only [map_add,hF,hG]
  · exact isClosed_eq (operator hx hy).continuous
      (pull hz ∘L operator (hz.comp hx) hy).continuous
end
section
variable {Ω R X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} [SigmaFinite μ] {σ : Measure R} [SigmaFinite σ]
  {ν : Measure X} {ρ : Measure Y}
  {r : Ω → R} {x : Ω → X} {y : Ω → Y}
  {κ : Kernel R X} {η : Kernel R Y} [IsMarkovKernel κ] [IsMarkovKernel η]
lemma product_operator_inner_integrable
    (hr : MeasurePreserving r μ σ) (hx : MeasurePreserving x μ ν)
    (hy : MeasurePreserving y μ ρ) (h : HasCondDistrib (fun ω => (x ω,y ω)) r (κ ×ₖ η) μ)
    (f : Lp ℂ 2 ν) (g : Lp ℂ 2 ρ)
    (hfi : Integrable (f : X → ℂ) ν) (hgi : Integrable (g : Y → ℂ) ρ) :
    inner ℂ f (operator hx hy g) =
      inner ℂ (operator hr hx f) (operator hr hy g) := by
  have hσ : SigmaFinite (μ.map r) := by rw [hr.map_eq]; infer_instance
  have hf : HasCondDistrib x r κ μ := by simpa using h.fst
  have hg : HasCondDistrib y r η μ := by simpa using h.snd
  have hfx : Integrable (fun ω => f (x ω)) μ :=
    (hx.integrable_comp f.1.stronglyMeasurable.aestronglyMeasurable).mpr hfi
  have hgy : Integrable (fun ω => g (y ω)) μ :=
    (hy.integrable_comp g.1.stronglyMeasurable.aestronglyMeasurable).mpr hgi
  have hef := (operator_ae_eq_condExp_integrable hr hx f hfi).trans
    (SigmaFiniteConditional.condExp_of_kernel hr.measurable hf f f.1.stronglyMeasurable hfx)
  have heg := (operator_ae_eq_condExp_integrable hr hy g hgi).trans
    (SigmaFiniteConditional.condExp_of_kernel hr.measurable hg g g.1.stronglyMeasurable hgy)
  let F : R × (X × Y) → ℂ := fun u => inner ℂ (f u.2.1) (g u.2.2)
  have hFm : StronglyMeasurable F :=
    (f.1.stronglyMeasurable.comp_measurable measurable_snd.fst).inner
      (g.1.stronglyMeasurable.comp_measurable measurable_snd.snd)
  have hi : Integrable (fun ω => inner ℂ (f (x ω)) (g (y ω))) μ := by
    apply (L2.integrable_inner (pull hx f) (pull hy g)).congr
    filter_upwards [Lp.coeFn_compMeasurePreserving f hx,Lp.coeFn_compMeasurePreserving g hy]
      with ω h1 h2
    change inner ℂ (Lp.compMeasurePreserving x hx f ω)
      (Lp.compMeasurePreserving y hy g ω) = _
    rw [h1,h2]
    rfl
  have hFi : Integrable F ((μ.map r) ⊗ₘ (κ ×ₖ η)) := by
    rw [←h.map_eq]
    exact (integrable_map_measure hFm.aestronglyMeasurable h.aemeasurable).mpr hi
  rw [inner_operator]
  calc
    (∫ ω, inner ℂ (f (x ω)) (g (y ω)) ∂μ) = ∫ u, F u ∂(μ.map r) ⊗ₘ (κ ×ₖ η) :=
      h.integral_comp hFm.aestronglyMeasurable
    _ = ∫ u, inner ℂ (∫ z, f z ∂κ u) (∫ z, g z ∂η u) ∂μ.map r := by
      rw [Measure.integral_compProd hFi]
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [F,Kernel.prod_apply,RCLike.inner_apply]
      simp_rw [mul_comm (g _) _]
      rw [integral_prod_mul (μ := κ u) (ν := η u)
        (fun z => starRingEnd ℂ (f z)) (fun z => g z),integral_conj]
      exact mul_comm _ _
    _ = ∫ ω, inner ℂ (∫ z, f z ∂κ (r ω)) (∫ z, g z ∂η (r ω)) ∂μ := by
      apply integral_map hr.aemeasurable
      exact ((f.1.stronglyMeasurable.integral_kernel).inner
        (g.1.stronglyMeasurable.integral_kernel)).aestronglyMeasurable
    _ = ∫ ω, inner ℂ (operator hr hx f (r ω)) (operator hr hy g (r ω)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hef,heg] with ω h1 h2
      rw [h1,h2]
    _ = inner ℂ (operator hr hx f) (operator hr hy g) := by
      rw [L2.inner_def]
      exact hr.hasLaw.integral_comp (f := fun u =>
        inner ℂ (operator hr hx f u) (operator hr hy g u))
        (((operator hr hx f).1.stronglyMeasurable).inner (𝕜 := ℂ)
          (operator hr hy g).1.stronglyMeasurable).aestronglyMeasurable
lemma indicator_integrable {A : Type*} [MeasurableSpace A] (ζ : Measure A)
    (s : Set A) (hs : MeasurableSet s) (hζ : ζ s < ∞) (c : ℂ) :
    Integrable (indicatorConstLp 2 hs hζ.ne c : A → ℂ) ζ := by
  apply Integrable.congr _ (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hζ.ne) (c := c)).symm
  exact (integrable_indicator_iff hs).mpr (integrableOn_const (C := c) hζ.ne)
theorem product_operator
    (hr : MeasurePreserving r μ σ) (hx : MeasurePreserving x μ ν)
    (hy : MeasurePreserving y μ ρ) (h : HasCondDistrib (fun ω => (x ω,y ω)) r (κ ×ₖ η) μ) :
    operator hx hy = (operator hr hx).adjoint ∘L operator hr hy := by
  have htest (g : Lp ℂ 2 ρ) (hgi : Integrable (g : Y → ℂ) ρ) (f : Lp ℂ 2 ν) :
      inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g) := by
    apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun f => inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g))
    · intro d t ht hν
      exact product_operator_inner_integrable hr hx hy h _ g (indicator_integrable ν t ht hν d) hgi
    · intro f₁ f₂ hf₁ hf₂ hfg h1 h2
      simp only [map_add,inner_add_left,h1,h2]
    · exact isClosed_eq (continuous_id.inner continuous_const)
        ((operator hr hx).continuous.inner continuous_const)
  have hi : ∀ (f : Lp ℂ 2 ν) (g : Lp ℂ 2 ρ),
      inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g) := by
    intro f
    apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun g => inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g))
    · intro c s hs hρ
      exact htest _ (indicator_integrable ρ s hs hρ c) f
    · intro g₁ g₂ hg₁ hg₂ hfg h1 h2
      simp only [map_add,inner_add_right,h1,h2]
    · exact isClosed_eq (continuous_const.inner (operator hx hy).continuous)
        (continuous_const.inner (operator hr hy).continuous)
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.comp_apply,adjoint_inner_right]
  exact hi f g
end
variable {Ω P Z I : Type*} [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace Z]
  {μ : Measure Ω} [SigmaFinite μ] {π : Measure P} [SigmaFinite π]
  {ξ : Measure Z} [SigmaFinite ξ]
lemma operator_congr {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ₁ : Measure A} {μ₂ : Measure B} {μ₃ : Measure C}
    {f f' : A → B} {g g' : A → C}
    (hf : MeasurePreserving f μ₁ μ₂) (hg : MeasurePreserving g μ₁ μ₃)
    (hf' : MeasurePreserving f' μ₁ μ₂) (hg' : MeasurePreserving g' μ₁ μ₃)
    (he : f = f') (he' : g = g') : operator hf hg = operator hf' hg' := by
  subst f'; subst g'; rfl
lemma square_operator (row col : I → Ω → P) (slot : I → P → Z)
    (hr : ∀ a, MeasurePreserving (row a) μ π)
    (hc : ∀ s, MeasurePreserving (col s) μ π)
    (hq : ∀ i, MeasurePreserving (slot i) π ξ)
    (hcomm : ∀ a s, slot s ∘ row a = slot a ∘ col s)
    (a b s t : I) (K : Kernel Z Z) [IsMarkovKernel K]
    (h : HasCondDistrib (fun ω => (slot s (row b ω),slot t (row b ω))) (row a)
      (K.comap (slot s) (hq s).measurable ×ₖ K.comap (slot t) (hq t).measurable) μ) :
    operator (hq s) (hq t) = (operator (hq a) (hq b)).adjoint ∘L
      operator (hq s) (hq t) ∘L operator (hq a) (hq b) := by
  have hscreen (j : I)
      (hj : HasCondDistrib (slot j ∘ row b) (row a) (K.comap (slot j) (hq j).measurable) μ) :
      operator (hr a) ((hq j).comp (hr b)) = pull (hq j) ∘L operator (hq a) (hq b) := by
    rw [screened_operator_sigmaFinite (hr a) ((hq j).comp (hr b)) (hq j) hj]
    have hcol := operator_congr ((hq j).comp (hr a)) ((hq j).comp (hr b))
      ((hq a).comp (hc j)) ((hq b).comp (hc j)) (hcomm a j) (hcomm b j)
    rw [hcol,operator_pullback (hc j) (hq a) (hq b)]
  have hfst : HasCondDistrib (slot s ∘ row b) (row a) (K.comap (slot s) (hq s).measurable) μ :=
    by simpa only [Kernel.fst_prod, Function.comp_def] using h.fst
  have hsnd : HasCondDistrib (slot t ∘ row b) (row a) (K.comap (slot t) (hq t).measurable) μ :=
    by simpa only [Kernel.snd_prod, Function.comp_def] using h.snd
  have hp := product_operator (hr a) ((hq s).comp (hr b)) ((hq t).comp (hr b)) h
  rw [operator_pullback (hr b) (hq s) (hq t),hscreen s hfst,hscreen t hsnd] at hp
  apply hp.trans
  simp only [adjoint_comp,comp_assoc]
  rfl
end JoiningOperator
namespace ArrayObjects.Object.Rolled
open ContinuousLinearMap MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace
section RawLabelCells
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
omit [DecidableEq I] in
lemma rawLabel_cell_commute (a s : I) :
    rawLabelSlot M s ∘ rawLabelRow M a = rawLabelSlot M a ∘ rawLabelColumn M s := by
  funext x
  exact Prod.ext (parameter_cell_commute M a s x.1) rfl
lemma rawCounting_square_operator (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a b s t : I) (hst : s ≠ t) :
    let hq := rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ
    JoiningOperator.operator (hq s) (hq t) =
      (JoiningOperator.operator (hq a) (hq b)).adjoint ∘L
        JoiningOperator.operator (hq s) (hq t) ∘L
          JoiningOperator.operator (hq a) (hq b) := by
  let := rawLabelTransition_markov M Λ hk hm hind a b
  exact JoiningOperator.square_operator (rawLabelRow M) (rawLabelColumn M) (rawLabelSlot M)
    (rawCounting_rows_preserving M Λ hM hk hL hm hind S hS Eπ Eσ)
    (rawCounting_columns_preserving M Λ hM hk hL hm hind S hS Eπ Eσ)
    (rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ)
    (rawLabel_cell_commute M) a b s t (rawLabelTransition M Λ a b)
    (rawCounting_target_pair_given_row M Λ hM hk hL hm hind S hS Eπ Eσ a b s t hst)
end RawLabelCells
universe u
variable {I : Type u} [Fintype I] [retained13 : DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
omit [DecidableEq I] in
lemma ownKernel_tuple_time_preserving : ∀ᵐ p ∂M.parameterLaw 1, ∀ i,
    MeasurePreserving (amap M.timeY 0) (M.ownKernel 0 (tupleParameter M p i))
      (M.ownKernel 0 (amap M.timeU 0 (tupleParameter M p i))) := by
  apply ae_all_iff.mpr
  intro i
  exact (show MeasurePreserving (plane 0 0 i) (M.parameterLaw 1) (M.parameterLaw 0) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae
      (M.ownKernel_time_preserving 0)
def rawLabelTime (z : RawLabel M) : RawLabel M :=
  (amap M.timeU 0 z.1,HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) z.2)
def rawLabelTimeInv (z : RawLabel M) : RawLabel M :=
  (amap M.timeU.symm 0 z.1,HilbertCode.transport (amap M.timeU.symm 0) (amapEquiv M.timeY.symm 0) z.2)
def rawLabelTupleTime (z : RawLabelTuple M) : RawLabelTuple M :=
  (amap M.timeU 1 z.1,fun i => HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) (z.2 i))
omit [DecidableEq I] in
lemma measurable_rawLabelTimeInv : Measurable (rawLabelTimeInv M) :=
  ((measurable_amap M.timeU.symm.measurable 0).comp measurable_fst).prodMk
    ((HilbertCode.measurable_transport _ (measurable_amap M.timeU.symm.measurable 0) _).comp measurable_snd)
omit [DecidableEq I] in
lemma localGraph_time_equiv (i : I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ u ∂M.parameterLaw 0,
      ∃ e : {q // (u,q) ∈ S} ≃ {q // (amap M.timeU 0 u,q) ∈ S},
        ∀ q, (e q).val = HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1,
      ∃ e : {q // (tupleParameter M p i,q) ∈ S} ≃
        {q // (amap M.timeU 0 (tupleParameter M p i),q) ∈ S},
        ∀ q, (e q).val = HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val := by
    filter_upwards [ownKernel_tuple_time_preserving M,goodTuple_time_preserving M Λ hL,hS,
      (M.parameterLaw_invariant 1).quasiMeasurePreserving.ae hS] with p hk hΛ h1 h2
    refine ⟨localGraphTimeEquiv (M.ownKernel 0) Λ (tupleParameter M) (amapEquiv M.timeU 0)
      (amapEquiv M.timeY 0) p (amap M.timeU 1 p) (tupleParameter_time M p) hk hΛ hm S i ?_ ?_,fun _ => rfl⟩
    · intro q
      exact (Set.ext_iff.mp (h1 i) q).symm
    · intro q
      exact (Set.ext_iff.mp (h2 i) q).symm
  have hd := ae_map_descent (P := fun u =>
    ∃ e : {q // (u,q) ∈ S} ≃ {q // (amap M.timeU 0 u,q) ∈ S},
      ∀ q, (e q).val = HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val)
    (M.parameterLaw 1) (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd
include retained13 in
lemma rawCounting_time_preserving (i : I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) (E : BorelFibreEnumeration S) :
    MeasurePreserving (rawLabelTime M) (E.measure (M.parameterLaw 0)) (E.measure (M.parameterLaw 0)) := by
  let _ := retained13
  apply E.measurePreserving_fibrewise E _ _ (amap M.timeU 0) (M.parameterLaw_invariant 0)
    (fun z => HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) z.2)
    ((HilbertCode.measurable_transport _ (measurable_amap M.timeU.measurable 0) _).comp measurable_snd)
  exact localGraph_time_equiv M Λ i hL hm S hS
omit [DecidableEq I] in
lemma rawTupleCounting_time_preserving
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) :
    MeasurePreserving (rawLabelTupleTime M) (Eπ.measure (M.parameterLaw 1)) (Eπ.measure (M.parameterLaw 1)) := by
  apply Eπ.measurePreserving_fibrewise Eπ _ _ (amap M.timeU 1) (M.parameterLaw_invariant 1)
    (fun z i => HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) (z.2 i))
    (measurable_pi_iff.mpr fun i => (HilbertCode.measurable_transport _
      (measurable_amap M.timeU.measurable 0) _).comp ((measurable_pi_apply i).comp measurable_snd))
  filter_upwards [ownKernel_tuple_time_preserving M,goodTuple_time_preserving M Λ hL] with p hk hΛ
  exact ⟨exactCodeEquivTransport (M.ownKernel 0) Λ (tupleParameter M) (amapEquiv M.timeU 0)
    (amapEquiv M.timeY 0) p (amap M.timeU 1 p) (tupleParameter_time M p) hk hΛ (hm p)
    (hm (amap M.timeU 1 p)),fun _ => rfl⟩
end ArrayObjects.Object.Rolled
section
open MeasureTheory ContinuousLinearMap
variable {Z : Type*} [MeasurableSpace Z] (ξ : Measure Z)
  (τ σ : Z → Z) (hτ : MeasurePreserving τ ξ ξ) (hσ : MeasurePreserving σ ξ ξ)
lemma lp_time_inverse (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) (v : Lp ℂ 2 ξ) :
    Lp.compMeasurePreservingₗᵢ ℂ τ hτ (Lp.compMeasurePreservingₗᵢ ℂ σ hσ v) = v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ σ hσ v) hτ,
    hτ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving v hσ),hστ] with z h1 h2 h3
  exact h1.trans (h2.trans (congrArg (fun x => v x) h3))
def aeLpTime (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) : Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ τ hτ)
    (fun v => ⟨Lp.compMeasurePreservingₗᵢ ℂ σ hσ v,lp_time_inverse ξ τ σ hτ hσ hστ v⟩)
lemma aeLpTime_coe (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) (v : Lp ℂ 2 ξ) :
    (aeLpTime ξ τ σ hτ hσ hστ v : Z → ℂ) =ᵐ[ξ] (fun z => v (τ z)) :=
  Lp.coeFn_compMeasurePreserving v hτ
include hτ in
omit hσ in
lemma inverse_measurePreserving (hσm : Measurable σ) (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) :
    MeasurePreserving σ ξ ξ := by
  refine ⟨hσm,?_⟩
  calc
    ξ.map σ = (ξ.map τ).map σ := congrArg (Measure.map σ) hτ.map_eq.symm
    _ = ξ.map (σ ∘ τ) := Measure.map_map hσm hτ.measurable
    _ = ξ.map id := Measure.map_congr hστ
    _ = ξ := Measure.map_id
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
omit [DecidableEq I] [IsMarkovKernel Λ] in
lemma localGraph_code_properties (i : I) (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ u ∂M.parameterLaw 0, ∀ q, (u,q) ∈ S →
      q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1, ∀ q, (tupleParameter M p i,q) ∈ S →
      q.base = tupleParameter M p i ∧ q.IsCanonical ∧ q.IsUnimodular := by
    filter_upwards [hS] with p hp
    intro q hq
    have he : (p,q) ∈ rawLineGraph M Λ i := (Set.ext_iff.mp (hp i) q).mpr hq
    obtain ⟨a,ha,hq⟩ := he
    change a i = q at hq
    rw [←hq]
    exact ⟨ha.1 i,ha.2.1 i⟩
  have hd := ae_map_descent (P := fun u => ∀ q, (u,q) ∈ S →
    q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular) (M.parameterLaw 1)
    (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd
omit [DecidableEq I] [IsMarkovKernel Λ] in
lemma rawLabelTime_left_inverse (i : I) (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) (E : BorelFibreEnumeration S) :
    ∀ᵐ z ∂E.measure (M.parameterLaw 0), rawLabelTimeInv M (rawLabelTime M z) = z := by
  filter_upwards [E.ae_mem (M.parameterLaw 0),
    E.ae_base (M.parameterLaw 0) (localGraph_code_properties M Λ i S hS),
    E.ae_base (M.parameterLaw 0) (M.ownKernel_time_preserving 0)] with z hz hq htime
  obtain ⟨hb,hc,hu⟩ := hq z.2 hz
  apply Prod.ext
  · exact (amapEquiv M.timeU 0).symm_apply_apply z.1
  · exact HilbertCode.transport_inverse (amapEquiv M.timeU 0)
      (amapEquiv M.timeY 0) z.2 hu hc (by rw [hb]; exact htime)
end ArrayObjects.Object.Rolled
namespace JoiningOperator
open MeasureTheory ContinuousLinearMap
variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  (ρ : Measure W) (ξ : Measure Z) (x y : W → Z)
  (hx : MeasurePreserving x ρ ξ) (hy : MeasurePreserving y ρ ξ)
  (τ : Z → Z) (hτ : MeasurePreserving τ ξ ξ)
  (t : W → W) (ht : MeasurePreserving t ρ ρ)
include ht in
lemma operator_time_conjugate (hxt : x ∘ t = τ ∘ x) (hyt : y ∘ t = τ ∘ y) :
    (pull hτ).adjoint ∘L operator hx hy ∘L pull hτ = operator hx hy := by
  have he : operator (hτ.comp hx) (hτ.comp hy) = operator (hx.comp ht) (hy.comp ht) := by
    exact operator_congr _ _ _ _ hxt.symm hyt.symm
  rw [operator,pull_comp hx hτ,pull_comp hy hτ,adjoint_comp] at he
  simpa only [operator,comp_assoc] using he.trans (operator_pullback ht hx hy)
include ht in
lemma operator_commutes_time (hxt : x ∘ t = τ ∘ x) (hyt : y ∘ t = τ ∘ y)
    (V : Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ) (hV : (V : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ) = pull hτ) :
    ∀ v, V (operator hx hy v) = operator hx hy (V v) := by
  have he := operator_time_conjugate ρ ξ x y hx hy τ hτ t ht hxt hyt
  rw [←hV,V.adjoint_eq_symm] at he
  intro v
  have hh := congrArg (fun A : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ => V (A v)) he
  change V (V.symm (operator hx hy (V v))) = V (operator hx hy v) at hh
  rw [V.apply_symm_apply] at hh
  exact hh.symm
end JoiningOperator
section
open ContinuousLinearMap
open scoped InnerProductSpace
section
theorem partial_unitary_algebra {A : Type*} [Monoid A] [StarMul A]
    (a : A) (h₁ : a = star a * a * a) (h₂ : a = a * a * star a) :
    star a * a = a * star a ∧ IsStarProjection (star a * a) := by
  have hn : star a * a = a * star a := calc
    star a * a = star a * (a * a * star a) := congrArg (star a * ·) h₂
    _ = (star a * a * a) * star a := by simp only [mul_assoc]
    _ = a * star a := congrArg (· * star a) h₁.symm
  refine ⟨hn, ?_⟩
  apply IsStarProjection.mk
  · change (star a * a) * (star a * a) = star a * a
    calc
      (star a * a) * (star a * a) = (star a * a) * (a * star a) := by rw [hn]
      _ = ((star a * a) * a) * star a := by simp only [mul_assoc]
      _ = a * star a := by rw [← h₁]
      _ = star a * a := hn.symm
  · simp only [IsSelfAdjoint, star_mul, star_star]
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
theorem partial_unitary_range (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint) :
    (M.adjoint * M).range = M.range := by
  have hn := (partial_unitary_algebra M h₁ h₂).1
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    refine ⟨M.adjoint w, ?_⟩
    have hh := congrArg (fun A : H →L[ℂ] H => A w) hn
    exact hh.symm
  · rintro v ⟨w, rfl⟩
    refine ⟨M w, ?_⟩
    exact (congrArg (fun A : H →L[ℂ] H => A w) h₁).symm
theorem partial_unitary_range_adjoint (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint) :
    M.range = M.adjoint.range := by
  have ha₁ : M.adjoint = M * M.adjoint * M.adjoint := by
    change star M = M * star M * star M
    have hh := congrArg star h₂
    simpa only [← star_eq_adjoint, star_mul, star_star, mul_assoc] using hh
  have ha₂ : M.adjoint = M.adjoint * M.adjoint * M := by
    change star M = star M * star M * M
    have hh := congrArg star h₁
    simpa only [← star_eq_adjoint, star_mul, star_star, mul_assoc] using hh
  rw [← partial_unitary_range M h₁ h₂,
    ← partial_unitary_range M.adjoint (by simpa using ha₁) (by simpa using ha₂),
    adjoint_adjoint]
  exact congrArg (fun A : H →L[ℂ] H => A.range) (partial_unitary_algebra M h₁ h₂).1
theorem partial_unitary_norm_on_range (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (v : H) (hv : v ∈ M.range) :
    ‖M v‖ = ‖v‖ := by
  have hfix : (M.adjoint * M) v = v := by
    rcases hv with ⟨w, rfl⟩
    exact (congrArg (fun A : H →L[ℂ] H => A w) h₁).symm
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [← adjoint_inner_right]
  exact congrArg (fun w => (inner ℂ v w).re) hfix
end
open MeasureTheory Filter
theorem countable_essential_image_of_countable_fibres
    {Z U C : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    [MeasurableSpace C] [MeasurableEq C]
    (ξ : Measure Z) [SigmaFinite ξ] (ν : Measure U) [IsProbabilityMeasure ν]
    (ψ : Z → C) (hψ : Measurable ψ) (D : C ≃ᵐ C)
    (q : U → ℕ → C) (hq : ∀ n, Measurable (fun u => q u n))
    (hocc : ∀ᵐ z ∂ξ, ∀ᵐ u ∂ν, ∃ n, D (ψ z) = q u n) :
    ∃ S : Set C, S.Countable ∧ ∀ᵐ z ∂ξ, ψ z ∈ S := by
  have hm : MeasurableSet {zu : Z × U | ∃ n, D (ψ zu.1) = q zu.2 n} := by
    simp_rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    exact measurableSet_eq_fun (D.measurable.comp (hψ.comp measurable_fst))
      ((hq n).comp measurable_snd)
  obtain ⟨u, hu⟩ := ((MeasureTheory.Measure.ae_ae_comm hm).mp hocc).exists
  refine ⟨D.symm '' Set.range (q u), (Set.countable_range (q u)).image D.symm, ?_⟩
  filter_upwards [hu] with z hz
  obtain ⟨n, hn⟩ := hz
  exact ⟨q u n, ⟨n, rfl⟩, by rw [← hn, D.symm_apply_apply]⟩
variable {H J K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem deterministic_transition_of_norm_eq
    (U : H →ₗᵢ[ℂ] K) (V : J →ₗᵢ[ℂ] K) (v : J)
    (hn : ‖(U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap) v‖ = ‖v‖) :
    U ((U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap) v) = V v := by
  let M := U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap
  have hi : inner ℂ (U (M v)) (V v) = inner ℂ (M v) (M v) := by
    change inner ℂ (U.toContinuousLinearMap (M v)) (V v) = _
    rw [← adjoint_inner_right]
    rfl
  have hz : ‖U (M v) - V v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), U.norm_map, V.norm_map, hi, inner_self_eq_norm_sq, hn]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
end
section
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
lemma partial_unitary_fixed (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) {v : H} (hv : v ∈ M.range) :
    M.adjoint (M v) = v := by
  obtain ⟨w,rfl⟩ := hv
  exact (congrArg (fun A : H →L[ℂ] H => A w) h₁).symm
lemma partial_unitary_fixed' (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint)
    {v : H} (hv : v ∈ M.range) : M (M.adjoint v) = v := by
  have hn := (partial_unitary_algebra M h₁ h₂).1
  have hh := congrArg (fun A : H →L[ℂ] H => A v) hn
  exact hh.symm.trans (partial_unitary_fixed M h₁ hv)
def partialUnitary (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint) :
    M.range ≃ₗᵢ[ℂ] M.range where
  toFun v := ⟨M v,⟨v,rfl⟩⟩
  invFun v := ⟨M.adjoint v,by exact (partial_unitary_range_adjoint M h₁ h₂).ge ⟨v,rfl⟩⟩
  map_add' v w := Subtype.ext (M.map_add _ _)
  map_smul' c v := Subtype.ext (M.map_smul _ _)
  left_inv v := Subtype.ext (partial_unitary_fixed M h₁ v.property)
  right_inv v := Subtype.ext (partial_unitary_fixed' M h₁ h₂ v.property)
  norm_map' v := partial_unitary_norm_on_range M h₁ v.val v.property
def commutingRangeUnitary (M : H →L[ℂ] H) (V : H ≃ₗᵢ[ℂ] H)
    (hV : ∀ v, V (M v) = M (V v)) : M.range ≃ₗᵢ[ℂ] M.range where
  toFun v := ⟨V v,by obtain ⟨w,hw⟩ := v.property; exact ⟨V w,by change M (V w) = V v; exact (hV w).symm.trans (congrArg V hw)⟩⟩
  invFun v := ⟨V.symm v,by
    obtain ⟨w,hw⟩ := v.property
    refine ⟨V.symm w,?_⟩
    apply V.injective
    change V (M (V.symm w)) = V (V.symm v)
    rw [hV,V.apply_symm_apply,V.apply_symm_apply]
    exact hw⟩
  map_add' v w := Subtype.ext (V.map_add _ _)
  map_smul' c v := Subtype.ext (V.map_smul _ _)
  left_inv v := Subtype.ext (V.symm_apply_apply v)
  right_inv v := Subtype.ext (V.apply_symm_apply v)
  norm_map' v := V.norm_map v
lemma partialUnitary_commutingRange (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint)
    (V : H ≃ₗᵢ[ℂ] H) (hV : ∀ v, V (M v) = M (V v)) :
    Commute (partialUnitary M h₁ h₂) (commutingRangeUnitary M V hV) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply Subtype.ext
  exact (hV v).symm
end
section
open MeasureTheory
abbrev LabelOrbitVector := (ℤ × ℤ) → ℂ
def labelShiftFirst : LabelOrbitVector ≃ᵐ LabelOrbitVector where
  toFun c p := c (p.1+1,p.2)
  invFun c p := c (p.1-1,p.2)
  left_inv c := by funext p; simp
  right_inv c := by funext p; simp
  measurable_toFun := measurable_pi_iff.mpr fun p => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun p => measurable_pi_apply _
def labelShiftSecond : LabelOrbitVector ≃ᵐ LabelOrbitVector where
  toFun c p := c (p.1,p.2+1)
  invFun c p := c (p.1,p.2-1)
  left_inv c := by funext p; simp
  right_inv c := by funext p; simp
  measurable_toFun := measurable_pi_iff.mpr fun p => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun p => measurable_pi_apply _
variable {Z H : Type*} [MeasurableSpace Z] (ξ : Measure Z)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : H →ₗᵢ[ℂ] Lp ℂ 2 ξ) (D S : H ≃ₗᵢ[ℂ] H) (v : H)
def labelOrbitLP (p : ℤ × ℤ) : Lp ℂ 2 ξ := U ((D ^ p.1) ((S ^ p.2) v))
def labelOrbit (z : Z) : LabelOrbitVector := fun p => labelOrbitLP ξ U D S v p z
lemma measurable_labelOrbit : Measurable (labelOrbit ξ U D S v) :=
  measurable_pi_iff.mpr fun p => (Lp.stronglyMeasurable (labelOrbitLP ξ U D S v p)).measurable
lemma labelOrbitLP_first (p : ℤ × ℤ) :
    labelOrbitLP ξ U D S v (p.1+1,p.2) = U (D ((D ^ p.1) ((S ^ p.2) v))) := by
  unfold labelOrbitLP
  rw [show p.1+1 = 1+p.1 by omega,zpow_add,zpow_one]
  rfl
lemma labelOrbitLP_second (hDS : Commute D S) (p : ℤ × ℤ) :
    labelOrbitLP ξ U D S v (p.1,p.2+1) = U (S ((D ^ p.1) ((S ^ p.2) v))) := by
  unfold labelOrbitLP
  rw [show p.2+1 = 1+p.2 by omega,zpow_add,zpow_one]
  have h := (hDS.zpow_left p.1).eq
  exact congrArg U (congrArg (fun e : H ≃ₗᵢ[ℂ] H => e ((S ^ p.2) v)) h)
variable {W : Type*} [MeasurableSpace W] (ρ : Measure W)
  (source target : W → Z)
lemma labelOrbit_transition
    (hdet : ∀ w : H, ∀ᵐ x ∂ρ, U w (target x) = U (D w) (source x)) :
    ∀ᵐ x ∂ρ, labelOrbit ξ U D S v (target x) =
      labelShiftFirst (labelOrbit ξ U D S v (source x)) := by
  have ha (p : ℤ × ℤ) := hdet ((D ^ p.1) ((S ^ p.2) v))
  filter_upwards [ae_all_iff.mpr ha] with x hx
  funext p
  change labelOrbitLP ξ U D S v p (target x) = labelOrbitLP ξ U D S v (p.1+1,p.2) (source x)
  rw [labelOrbitLP_first]
  exact hx p
lemma labelOrbit_time (hDS : Commute D S) (τ : Z → Z)
    (htime : ∀ w : H, ∀ᵐ z ∂ξ, U w (τ z) = U (S w) z) :
    ∀ᵐ z ∂ξ, labelOrbit ξ U D S v (τ z) =
      labelShiftSecond (labelOrbit ξ U D S v z) := by
  have ha (p : ℤ × ℤ) := htime ((D ^ p.1) ((S ^ p.2) v))
  filter_upwards [ae_all_iff.mpr ha] with z hz
  funext p
  change labelOrbitLP ξ U D S v p (τ z) = labelOrbitLP ξ U D S v (p.1,p.2+1) z
  rw [labelOrbitLP_second ξ U D S v hDS]
  exact hz p
lemma labelOrbit_zero : labelOrbitLP ξ U D S v (0,0) = U v := by
  simp [labelOrbitLP]
end
section
open MeasureTheory
open scoped ENNReal
variable {Z : Type*} [MeasurableSpace Z] (ξ : Measure Z) [SigmaFinite ξ]
lemma exists_positive_memLp_two : ∃ f : Z → ℝ,
    Measurable f ∧ (∀ z, 0 < f z ∧ f z ≤ 1) ∧ Integrable f ξ ∧ MemLp f 2 ξ := by
  obtain ⟨g,hg,hm,hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite ξ (by simp : (1 : ℝ≥0∞) ≠ 0)
  let f : Z → ℝ := fun z => min (g z : ℝ) 1
  have hf : Measurable f := (measurable_coe_nnreal_real.comp hm).min measurable_const
  have hpos (z) : 0 < f z := lt_min (hg z) zero_lt_one
  have hle (z) : f z ≤ 1 := min_le_right _ _
  have hgint : Integrable (fun z => (g z : ℝ)) ξ := by
    have hh := integrable_toReal_of_lintegral_ne_top (hm.coe_nnreal_ennreal.aemeasurable) (ne_top_of_lt hi)
    simpa only [ENNReal.coe_toReal] using hh
  have hfi : Integrable f ξ := hgint.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_pos (hpos z)]; exact min_le_left _ _))
  refine ⟨f,hf,fun z => ⟨hpos z,hle z⟩,hfi,?_⟩
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply hfi.mono' (hf.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_pos (hpos z)]
  nlinarith [hpos z,hle z]
end
namespace JoiningOperator
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
section KernelRepresentatives
variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  {ρ : Measure W} [SigmaFinite ρ] {ξ : Measure Z} [SigmaFinite ξ]
  {source target : W → Z}
  (hs : MeasurePreserving source ρ ξ) (ht : MeasurePreserving target ρ ξ)
  (K : Kernel Z Z) [IsMarkovKernel K]
  (hK : HasCondDistrib target source K ρ)
include hK in
lemma operator_integral_representative (g : Lp ℂ 2 ξ) (f : Z → ℂ)
    (hf : StronglyMeasurable f) (hfi : Integrable f ξ) (hg : (g : Z → ℂ) =ᵐ[ξ] f) :
    (operator hs ht g : Z → ℂ) =ᵐ[ξ] (fun z => ∫ y, f y ∂K z) := by
  have hσ : SigmaFinite (ρ.map source) := by rw [hs.map_eq]; infer_instance
  have hgi := hfi.congr hg.symm
  have he := operator_ae_eq_condExp_integrable hs ht g hgi
  have hx : (fun w => g (target w)) =ᵐ[ρ] (fun w => f (target w)) := ht.quasiMeasurePreserving.ae hg
  have hc := SigmaFiniteConditional.condExp_of_kernel hs.measurable hK f hf
    ((ht.integrable_comp hf.aestronglyMeasurable).mpr hfi)
  have he' := he.trans ((condExp_congr_ae hx).trans hc)
  have hd := (ae_map_iff hs.measurable.aemeasurable
    (measurableSet_eq_fun (Lp.stronglyMeasurable (operator hs ht g)).measurable
      hf.integral_kernel.measurable)).mpr he'
  rwa [hs.map_eq] at hd
include hs ht hK in
omit [SigmaFinite ρ] in
lemma kernel_integrable (f : Z → ℝ) (hf : Measurable f) (hfi : Integrable f ξ) :
    ∀ᵐ z ∂ξ, Integrable f (K z) := by
  have hj : Integrable (fun zy : Z × Z => f zy.2) (ξ ⊗ₘ K) := by
    rw [←hs.map_eq,←hK.map_eq]
    exact (integrable_map_measure (hf.comp measurable_snd).aestronglyMeasurable
      hK.aemeasurable).mpr ((ht.integrable_comp hf.aestronglyMeasurable).mpr hfi)
  exact hj.ae_of_compProd
include K hK in
lemma exists_positive_range_vector : ∃ v : Lp ℂ 2 ξ,
    v ∈ (operator hs ht).range ∧ ∀ᵐ z ∂ξ, 0 < (v z).re := by
  obtain ⟨f,hf,hpos,hfi,hflp⟩ := Rokhlin.exists_positive_memLp_two ξ
  have hfc : MemLp (fun z => (f z : ℂ)) 2 ξ := hflp.ofReal
  let g : Lp ℂ 2 ξ := hfc.toLp _
  refine ⟨operator hs ht g,⟨g,rfl⟩,?_⟩
  have he := operator_integral_representative hs ht K hK g (fun z => (f z : ℂ))
    (Complex.measurable_ofReal.comp hf).stronglyMeasurable hfi.ofReal hfc.coeFn_toLp
  filter_upwards [he,kernel_integrable hs ht K hK f hf hfi] with z hz hi
  rw [hz,integral_complex_ofReal]
  change 0 < ∫ y, f y ∂K z
  apply (integral_pos_iff_support_of_nonneg (fun y => (hpos y).1.le) hi).mpr
  have he : Function.support f = univ := by
    ext y
    simp only [Function.mem_support,mem_univ,iff_true]
    exact ne_of_gt (hpos y).1
  rw [he,measure_univ]
  exact zero_lt_one
end KernelRepresentatives
variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  {ρ : Measure W} [SigmaFinite ρ] {ξ : Measure Z} [SigmaFinite ξ]
  {source target : W → Z}
  (hs : MeasurePreserving source ρ ξ) (ht : MeasurePreserving target ρ ξ)
omit [SigmaFinite ρ] [SigmaFinite ξ] in
lemma deterministic_on_range
    (h₁ : operator hs ht = (operator hs ht).adjoint * operator hs ht * operator hs ht)
    (v : (operator hs ht).range) :
    ∀ᵐ x ∂ρ, v.val (target x) = operator hs ht v.val (source x) := by
  let U : Lp ℂ 2 ξ →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ source hs
  let V : Lp ℂ 2 ξ →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ target ht
  have hn : ‖(U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap) v.val‖ = ‖v.val‖ :=
    partial_unitary_norm_on_range (operator hs ht) h₁ v.val v.property
  have he : U (operator hs ht v.val) = V v.val :=
    deterministic_transition_of_norm_eq U V v.val hn
  have h : (U (operator hs ht v.val) : W → ℂ) =ᵐ[ρ] (V v.val : W → ℂ) := Lp.ext_iff.mp he
  filter_upwards [h,Lp.coeFn_compMeasurePreserving (operator hs ht v.val) hs,
    Lp.coeFn_compMeasurePreserving v.val ht] with w hw h1 h2
  exact h2.symm.trans (hw.symm.trans h1)
lemma exists_orbit_vector
    (h₁ : operator hs ht = (operator hs ht).adjoint * operator hs ht * operator hs ht)
    (h₂ : operator hs ht = operator hs ht * operator hs ht * (operator hs ht).adjoint)
    (V : Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ)
    (hV : ∀ v, V (operator hs ht v) = operator hs ht (V v))
    (τ : Z → Z) (htime : ∀ v : Lp ℂ 2 ξ, (V v : Z → ℂ) =ᵐ[ξ] fun z => v (τ z))
    (K : Kernel Z Z) [IsMarkovKernel K] (hK : HasCondDistrib target source K ρ) :
    ∃ (ψ : Z → LabelOrbitVector) (v : Lp ℂ 2 ξ),
      Measurable ψ ∧ (∀ z, ψ z (0,0) = v z) ∧
      (∀ᵐ z ∂ξ, 0 < (v z).re) ∧
      (∀ᵐ w ∂ρ, ψ (target w) = labelShiftFirst (ψ (source w))) ∧
      (∀ᵐ z ∂ξ, ψ (τ z) = labelShiftSecond (ψ z)) := by
  obtain ⟨v,hvr,hvp⟩ := exists_positive_range_vector hs ht K hK
  let vr : (operator hs ht).range := ⟨v,hvr⟩
  let U := (operator hs ht).range.subtypeₗᵢ
  let D := partialUnitary (operator hs ht) h₁ h₂
  let S := commutingRangeUnitary (operator hs ht) V hV
  have hDS : Commute D S := partialUnitary_commutingRange _ h₁ h₂ V hV
  refine ⟨labelOrbit ξ U D S vr,v,measurable_labelOrbit _ _ _ _ _,?_,hvp,?_,?_⟩
  · intro z
    exact congrArg (fun g : Lp ℂ 2 ξ => g z) (labelOrbit_zero ξ U D S vr)
  · exact labelOrbit_transition ξ U D S vr ρ source target (deterministic_on_range hs ht h₁)
  · exact labelOrbit_time ξ U D S vr hDS τ (fun w => (htime w.val).symm)
end JoiningOperator
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
omit [DecidableEq I] in
lemma parameterLaw_proper (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    (M.parameterLaw (n+1)).map (planes n J) = Measure.pi (fun _ : J => M.parameterLaw n) := by
  unfold Object.parameterLaw
  rw [Measure.map_map (measurable_planes _ _) (measurable_amap M.measurable_par _)]
  have he : planes n J ∘ amap M.par (n+1) =
      (fun z : J → Arr I M.Y n => fun j => amap M.par n (z j)) ∘ planes n J := rfl
  have hg : Measurable (fun z : J → Arr I M.Y n => fun j => amap M.par n (z j)) :=
    measurable_pi_iff.mpr fun j => (measurable_amap M.measurable_par n).comp (measurable_pi_apply j)
  rw [he,←Measure.map_map hg (measurable_planes n J),M.proper n J hJ,
    Measure.pi_map_pi (fun _ => (measurable_amap M.measurable_par n).aemeasurable)]
lemma parameter_pair_preserving (hk : 3 ≤ Fintype.card I) (s t : I) (hst : s ≠ t) :
    MeasurePreserving (fun p => (tupleParameter M p s,tupleParameter M p t))
      (M.parameterLaw 1) ((M.parameterLaw 0).prod (M.parameterLaw 0)) := by
  have hJ : ({s,t} : Finset I) ≠ Finset.univ := by
    intro h
    have hcard : ({s,t} : Finset I).card = 2 := by simp [hst]
    rw [h,Finset.card_univ] at hcard
    omega
  let s' : ({s,t} : Finset I) := ⟨s,by simp⟩
  let t' : ({s,t} : Finset I) := ⟨t,by simp⟩
  have hne : s' ≠ t' := fun h => hst (congrArg Subtype.val h)
  have hi : iIndepFun (fun i : ({s,t} : Finset I) => Function.eval i)
      (Measure.pi (fun _ : ({s,t} : Finset I) => M.parameterLaw 0)) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hp : MeasurePreserving (fun z : ({s,t} : Finset I) → Arr I M.U 0 => (z s',z t'))
      (Measure.pi (fun _ => M.parameterLaw 0)) ((M.parameterLaw 0).prod (M.parameterLaw 0)) := by
    refine ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),?_⟩
    rw [(hi.indepFun hne).map_prod_eq_prod_map_map (measurable_pi_apply s').aemeasurable
      (measurable_pi_apply t').aemeasurable,
      (measurePreserving_eval (fun _ : ({s,t} : Finset I) => M.parameterLaw 0) s').map_eq,
      (measurePreserving_eval (fun _ : ({s,t} : Finset I) => M.parameterLaw 0) t').map_eq]
  exact hp.comp ⟨measurable_planes 0 {s,t},parameterLaw_proper M 0 {s,t} hJ⟩
variable (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
lemma rawCounting_target_parameter_independent (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (s t : I) (hst : s ≠ t) :
    MeasurePreserving (fun z : RawLabelTuple M => (rawLabelSlot M s z,(rawLabelSlot M t z).1))
      (Eπ.measure (M.parameterLaw 1)) ((E.measure (M.parameterLaw 0)).prod (M.parameterLaw 0)) := by
  have he : ∀ᵐ p ∂M.parameterLaw 1, ∃ e :
      {q : I → HilbertCode (M.ownKernel 0) //
        (p,q) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} ≃
      {q : HilbertCode (M.ownKernel 0) // (tupleParameter M p s,q) ∈ S},
      ∀ z, (e z).val = z.val s := by
    filter_upwards [hS] with p hp
    exact ⟨exactFibreSlotEquiv (M.ownKernel 0) Λ (tupleParameter M) hk hm hind S p s
      (hp s),fun _ => rfl⟩
  have hη : HasCondDistrib (fun p => tupleParameter M p t) (fun p => tupleParameter M p s)
      (Kernel.const (Arr I M.U 0) (M.parameterLaw 0)) (M.parameterLaw 1) := by
    refine ⟨((measurable_plane _ _ _).prodMk (measurable_plane _ _ _)).aemeasurable,?_⟩
    change (M.parameterLaw 1).map (fun p => (tupleParameter M p s,tupleParameter M p t)) =
      (M.parameterLaw 1).map (plane 0 0 s) ⊗ₘ Kernel.const _ (M.parameterLaw 0)
    rw [M.parameterLaw_consistent,Measure.compProd_const]
    exact (parameter_pair_preserving M hk s t hst).map_eq
  have hc := Eπ.observation_conditional_of_fibrewise E (M.parameterLaw 1) (M.parameterLaw 0)
    (fun p => tupleParameter M p s) ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun z => z.2 s) ((measurable_pi_apply s).comp measurable_snd) he
    (fun p => tupleParameter M p t) (measurable_plane _ _ _)
    (Kernel.const _ (M.parameterLaw 0)) hη
  refine ⟨(measurable_rawLabelSlot M s).prodMk (measurable_rawLabelSlot M t).fst,?_⟩
  have hh := hc.map_eq
  rw [(rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ s).map_eq] at hh
  change (Eπ.measure (M.parameterLaw 1)).map (fun z => (rawLabelSlot M s z,(rawLabelSlot M t z).1)) =
    E.measure (M.parameterLaw 0) ⊗ₘ Kernel.const _ (M.parameterLaw 0) at hh
  rwa [Measure.compProd_const] at hh
end ArrayObjects.Object.Rolled
namespace BorelFibreEnumeration
open MeasureTheory Set
variable {U Z : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)
lemma ae_fibre_all (ν : Measure U) [SigmaFinite ν] {P : U × Z → Prop}
    (h : ∀ᵐ x ∂E.measure ν, P x) :
    ∀ᵐ u ∂ν, ∀ z, (u,z) ∈ S → P (u,z) := by
  rw [measure,E.measurableEmbedding_point.ae_map_iff] at h
  have hh : ∀ᵐ x ∂(ν.prod Measure.count).restrict E.indexDomain,
      P (x.1,E.section_ x.2 x.1) := by
    rw [←map_comap_subtype_coe E.measurable_indexDomain]
    exact (MeasurableEmbedding.subtype_coe E.measurable_indexDomain).ae_map_iff.mpr h
  have hprod := (ae_restrict_iff' E.measurable_indexDomain).mp hh
  have ha := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [ha] with u hu
  have hon : ∀ n : ℕ, u ∈ E.domain n → P (u,E.section_ n u) := by
    simpa only [Measure.ae_count_iff,indexDomain,Set.mem_ofPred_eq] using hu
  intro z hz
  obtain ⟨n,hn,rfl⟩ := E.cover u z hz
  exact hon n hn
end BorelFibreEnumeration
section
open MeasureTheory Set
variable {U Z C W : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace C] [MeasurableEq C]
  [MeasurableSpace W] {S : Set (U × Z)} (E : BorelFibreEnumeration S)
  (ν : Measure U) [IsProbabilityMeasure ν] (ρ : Measure W) [SigmaFinite ρ]
  (source target : W → U × Z)
omit [SigmaFinite ρ] in
lemma countable_orbit_image (ht : MeasurePreserving target ρ (E.measure ν))
    (hpp : MeasurePreserving (fun w => (source w,(target w).1)) ρ ((E.measure ν).prod ν))
    (ψ : U × Z → C) (hψ : Measurable ψ) (D : C ≃ᵐ C)
    (hD : ∀ᵐ w ∂ρ, ψ (target w) = D (ψ (source w))) :
    ∃ R : Set C, R.Countable ∧ ∀ᵐ z ∂E.measure ν, ψ z ∈ R := by
  let q : U → ℕ → C := fun u n => ψ (u,E.section_ n u)
  have hq (n : ℕ) : Measurable (fun u => q u n) :=
    hψ.comp (measurable_id.prodMk (E.measurable_section n))
  have hmeas : MeasurableSet {zu : (U × Z) × U | ∃ n, D (ψ zu.1) = q zu.2 n} := by
    simp_rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun
      (D.measurable.comp (hψ.comp measurable_fst)) ((hq n).comp measurable_snd)
  have hw : ∀ᵐ w ∂ρ, ∃ n, D (ψ (source w)) = q (target w).1 n := by
    filter_upwards [hD,ht.quasiMeasurePreserving.ae (E.ae_mem ν)] with w hw hm
    obtain ⟨n,_,hn⟩ := E.cover (target w).1 (target w).2 hm
    exact ⟨n,hw.symm.trans (congrArg ψ (Prod.ext rfl hn.symm))⟩
  have hp : ∀ᵐ zu ∂(E.measure ν).prod ν, ∃ n, D (ψ zu.1) = q zu.2 n := by
    rw [←hpp.map_eq]
    exact (ae_map_iff hpp.measurable.aemeasurable hmeas).mpr hw
  exact countable_essential_image_of_countable_fibres (E.measure ν) ν ψ hψ D q hq
    (Measure.ae_ae_of_ae_prod hp)
end
section
open MeasureTheory ProbabilityTheory Set ContinuousLinearMap
namespace JoiningOperator
lemma partial_unitary_of_squares_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H)
    (hb : B = A.adjoint) (hb' : B.adjoint = A)
    (h1 : A = A.adjoint ∘L A ∘L A) (h2 : A = B.adjoint ∘L A ∘L B) :
    A = A.adjoint * A * A ∧ A = A * A * A.adjoint := by
  constructor
  · simpa only [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc] using h1
  · rw [hb',hb] at h2
    simpa only [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc] using h2
lemma partial_unitary_of_squares {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {μ : Measure W} {ν : Measure Z} {f g : W → Z}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ν)
    (h1 : operator hf hg = (operator hf hg).adjoint ∘L operator hf hg ∘L operator hf hg)
    (h2 : operator hf hg = (operator hg hf).adjoint ∘L operator hf hg ∘L operator hg hf) :
    operator hf hg = (operator hf hg).adjoint * operator hf hg * operator hf hg ∧
      operator hf hg = operator hf hg * operator hf hg * (operator hf hg).adjoint :=
  partial_unitary_of_squares_aux _ _ (operator_adjoint hf hg).symm
    (operator_adjoint hg hf) h1 h2
end JoiningOperator
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)
include hM hL Eσ hst in
lemma rawCounting_partial_unitary :
    let hq := rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ
    let A := JoiningOperator.operator (hq s) (hq t)
    A = A.adjoint * A * A ∧ A = A * A * A.adjoint := by
  dsimp only
  exact JoiningOperator.partial_unitary_of_squares _ _
    (rawCounting_square_operator M Λ hM hk hL hm hind S hS E Eπ Eσ s t s t hst)
    (rawCounting_square_operator M Λ hM hk hL hm hind S hS E Eπ Eσ t s s t hst)
include hM hk hL hm hind hS Eσ hst in
lemma rawCounting_exists_orbit :
    ∃ (ψ : RawLabel M → LabelOrbitVector) (v : Lp ℂ 2 (E.measure (M.parameterLaw 0))),
      Measurable ψ ∧ (∀ z, ψ z (0,0) = v z) ∧
      (∀ᵐ z ∂E.measure (M.parameterLaw 0), 0 < (v z).re) ∧
      (∀ᵐ w ∂Eπ.measure (M.parameterLaw 1), ψ (rawLabelSlot M t w) = labelShiftFirst (ψ (rawLabelSlot M s w))) ∧
      (∀ᵐ z ∂E.measure (M.parameterLaw 0), ψ (rawLabelTime M z) = labelShiftSecond (ψ z)) ∧
      (∃ R : Set LabelOrbitVector, R.Countable ∧ ∀ᵐ z ∂E.measure (M.parameterLaw 0), ψ z ∈ R) := by
  let hq := rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ
  have hτ := rawCounting_time_preserving M Λ s hL hm S hS E
  have hi := rawLabelTime_left_inverse M Λ s S hS E
  have hσ := inverse_measurePreserving (E.measure (M.parameterLaw 0)) (rawLabelTime M)
    (rawLabelTimeInv M) hτ (measurable_rawLabelTimeInv M) hi
  let V := aeLpTime _ _ _ hτ hσ hi
  have hV : ∀ v, V (JoiningOperator.operator (hq s) (hq t) v) =
      JoiningOperator.operator (hq s) (hq t) (V v) :=
    JoiningOperator.operator_commutes_time _ _ _ _ (hq s) (hq t) _ hτ _
      (rawTupleCounting_time_preserving M Λ hL hm Eπ) rfl rfl V rfl
  have hA := rawCounting_partial_unitary M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst
  let := rawLabelTransition_markov M Λ hk hm hind s t
  obtain ⟨ψ,v,hψ,hzero,hpos,htr,htime⟩ := JoiningOperator.exists_orbit_vector (hq s) (hq t)
    hA.1 hA.2 V hV (rawLabelTime M) (aeLpTime_coe _ _ _ hτ hσ hi)
    (rawLabelTransition M Λ s t) (rawCounting_label_transition M Λ hk hm hind S hS E Eπ s t)
  refine ⟨ψ,v,hψ,hzero,hpos,htr,htime,?_⟩
  exact countable_orbit_image E (M.parameterLaw 0) (Eπ.measure (M.parameterLaw 1))
    (rawLabelSlot M s) (rawLabelSlot M t) (hq t)
    (rawCounting_target_parameter_independent M Λ hk hm hind S hS E Eπ s t hst)
    ψ hψ labelShiftFirst htr
end ArrayObjects.Object.Rolled
end
namespace BorelFibreEnumeration
open MeasureTheory Set
open scoped ENNReal
variable {U Z : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)
def restrictGraph (Q : Set (U × Z)) (hQ : MeasurableSet Q) : BorelFibreEnumeration (S ∩ Q) where
  domain n := {u | u ∈ E.domain n ∧ (u,E.section_ n u) ∈ Q}
  section_ := E.section_
  measurable_domain n := (E.measurable_domain n).inter ((measurable_id.prodMk (E.measurable_section n)) hQ)
  measurable_section := E.measurable_section
  mem n u hu := ⟨E.mem n u hu.1,hu.2⟩
  cover u z hz := by
    obtain ⟨n,hn,he⟩ := E.cover u z hz.1
    exact ⟨n,⟨hn,by rw [he]; exact hz.2⟩,he⟩
  unique u n m hn hm he := E.unique u n m hn.1 hm.1 he
lemma restrictGraph_mass (ν : Measure U) [SigmaFinite ν]
    (Q : Set (U × Z)) (hQ : MeasurableSet Q) :
    (E.restrictGraph Q hQ).measure ν univ = E.measure ν Q := by
  rw [←lintegral_one,←lintegral_indicator_one hQ]
  change (∫⁻ u, (1 : ℝ≥0∞) ∂(E.restrictGraph Q hQ).measure ν) =
    ∫⁻ a, Q.indicator (fun _ => (1 : ℝ≥0∞)) a ∂E.measure ν
  rw [(E.restrictGraph Q hQ).lintegral_measure ν (fun _ => 1) measurable_const,
    E.lintegral_measure ν (Q.indicator (fun _ => 1)) (measurable_const.indicator hQ)]
  apply lintegral_congr
  intro u
  apply tsum_congr
  intro n
  classical
  simp only [restrictGraph,indicator_apply,mem_ofPred]
  split_ifs <;> simp_all
lemma ae_finite_fibres (ν : Measure U) [SigmaFinite ν]
    (hν : E.measure ν univ < ∞) : ∀ᵐ u ∂ν, {z | (u,z) ∈ S}.Finite := by
  let g : U → ℝ≥0∞ := fun u => ∑' n, (E.domain n).indicator (fun _ => 1) u
  have hg : Measurable g := Measurable.tsum fun n => measurable_const.indicator (E.measurable_domain n)
  have hi : ∫⁻ u, g u ∂ν ≠ ∞ := by
    rw [←E.lintegral_measure ν (fun _ => 1) measurable_const,lintegral_one]
    exact hν.ne
  filter_upwards [ae_lt_top hg hi] with u hu
  have he : g u = Measure.count {n : ℕ | u ∈ E.domain n} := by
    rw [←lintegral_indicator_one (Set.to_countable _).measurableSet,lintegral_count]
    rfl
  rw [he,Measure.count_apply_lt_top] at hu
  have hr : {z | (u,z) ∈ S} = (fun n => E.section_ n u) '' {n | u ∈ E.domain n} := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn,he⟩ := E.cover u z hz
      exact ⟨n,hn,he⟩
    · rintro ⟨n,hn,rfl⟩
      exact E.mem n u hn
  rw [hr]
  exact hu.image _
lemma ae_finite_level (ν : Measure U) [SigmaFinite ν]
    (Q : Set (U × Z)) (hQ : MeasurableSet Q) (hν : E.measure ν Q < ∞) :
    ∀ᵐ u ∂ν, {z | (u,z) ∈ S ∧ (u,z) ∈ Q}.Finite := by
  apply (E.restrictGraph Q hQ).ae_finite_fibres ν
  rw [E.restrictGraph_mass ν Q hQ]
  exact hν
end BorelFibreEnumeration
section
open MeasureTheory Set
open scoped ENNReal
variable {Z C W : Type*} [MeasurableSpace Z] [MeasurableSpace C]
  [MeasurableSingletonClass C] [MeasurableSpace W]
  (ξ : Measure Z) (ψ : Z → C)
def positiveLevels : Set C := {b | ξ {z | ψ z = b} ≠ 0}
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
lemma positiveLevels_countable (S : Set C) (hSc : S.Countable)
    (hS : ∀ᵐ z ∂ξ, ψ z ∈ S) : (positiveLevels ξ ψ).Countable := by
  apply hSc.mono
  intro b hb
  by_contra hbS
  have he : ∀ᵐ z ∂ξ, ψ z ≠ b := hS.mono fun z hz he => hbS (he ▸ hz)
  have hz : ξ {z | ψ z = b} = 0 := by simpa only [ae_iff,not_not] using he
  exact hb hz
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
lemma ae_mem_positiveLevels (S : Set C) (hSc : S.Countable)
    (hS : ∀ᵐ z ∂ξ, ψ z ∈ S) : ∀ᵐ z ∂ξ, ψ z ∈ positiveLevels ξ ψ := by
  let : Countable S := hSc.to_subtype
  have h (b : S) : ∀ᵐ z ∂ξ, ψ z = b.val → b.val ∈ positiveLevels ξ ψ := by
    by_cases hb : ξ {z | ψ z = b.val} = 0
    · have he : ∀ᵐ z ∂ξ, ψ z ≠ b.val := by simpa only [ae_iff,not_not] using hb
      exact he.mono fun _ hz he => False.elim (hz he)
    · exact Filter.Eventually.of_forall fun _ _ => hb
  filter_upwards [hS,ae_all_iff.mpr h] with z hz hb
  exact hb ⟨ψ z,hz⟩ rfl
omit [MeasurableSingletonClass C] in
lemma joining_transport_invariant (hψ : Measurable ψ) (ρ : Measure W)
    (source target : W → Z) (hs : MeasurePreserving source ρ ξ)
    (ht : MeasurePreserving target ρ ξ) (D : C ≃ᵐ C)
    (hD : (ψ ∘ target) =ᵐ[ρ] (D ∘ ψ ∘ source)) :
    MeasurePreserving D (ξ.map ψ) (ξ.map ψ) := by
  refine ⟨D.measurable,?_⟩
  rw [←hs.map_eq,Measure.map_map hψ hs.measurable,
    Measure.map_map D.measurable (hψ.comp hs.measurable),←Measure.map_congr hD,
    ←Measure.map_map hψ ht.measurable,ht.map_eq]
  rw [←Measure.map_map hψ hs.measurable,hs.map_eq]
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
lemma finite_positive_level_mass (v : Lp ℂ 2 ξ) (c : C → ℂ)
    (hcoord : ∀ᵐ z ∂ξ, c (ψ z) = v z) (hpos : ∀ᵐ z ∂ξ, v z ≠ 0)
    (b : positiveLevels ξ ψ) : ξ {z | ψ z = b.val} < ∞ := by
  have hb : c b.val ≠ 0 := by
    intro hb
    have he : ∀ᵐ z ∂ξ, ψ z ≠ b.val := by
      filter_upwards [hcoord,hpos] with z hz hp he
      exact hp (hz.symm.trans ((congrArg c he).trans hb))
    exact b.property (by simpa only [ae_iff,not_not] using he)
  have hi : Integrable (fun z => ‖v z‖ ^ 2) ξ := (Lp.memLp v).integrable_norm_pow (by decide : 2 ≠ 0)
  have hbound := hi.measure_ge_lt_top (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb))
  apply lt_of_le_of_lt _ hbound
  apply measure_mono_ae
  filter_upwards [hcoord] with z hz hzb
  change ‖c b.val‖ ^ 2 ≤ ‖v z‖ ^ 2
  rw [←hz,hzb]
end
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)
include hM hk hL hm hind hS Eπ Eσ hst in
lemma exists_raw_finite_levels :
    ∃ ψ : RawLabel M → LabelOrbitVector,
      Measurable ψ ∧
      (positiveLevels (E.measure (M.parameterLaw 0)) ψ).Countable ∧
      (∀ᵐ u ∂M.parameterLaw 0, ∀ q, (u,q) ∈ S →
        ψ (u,q) ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
      (∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        E.measure (M.parameterLaw 0) {z | ψ z = b.val} < ∞) ∧
      (∀ᵐ u ∂M.parameterLaw 0, ∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        {q | (u,q) ∈ S ∧ ψ (u,q) = b.val}.Finite) ∧
      MeasurePreserving labelShiftFirst ((E.measure (M.parameterLaw 0)).map ψ)
        ((E.measure (M.parameterLaw 0)).map ψ) ∧
      MeasurePreserving labelShiftSecond ((E.measure (M.parameterLaw 0)).map ψ)
        ((E.measure (M.parameterLaw 0)).map ψ) ∧
      (∀ᵐ p ∂M.parameterLaw 1, ∀ a, (p,a) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
        ψ (tupleParameter M p t,a t) = labelShiftFirst (ψ (tupleParameter M p s,a s))) ∧
      (∀ᵐ u ∂M.parameterLaw 0, ∀ q, (u,q) ∈ S →
        ψ (rawLabelTime M (u,q)) = labelShiftSecond (ψ (u,q))) := by
  obtain ⟨ψ,v,hψ,hzero,hpos,htr,htime,R,hRc,hR⟩ :=
    rawCounting_exists_orbit M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst
  have hBc := positiveLevels_countable (E.measure (M.parameterLaw 0)) ψ R hRc hR
  let : Countable (positiveLevels (E.measure (M.parameterLaw 0)) ψ) := hBc.to_subtype
  have hb (b : positiveLevels (E.measure (M.parameterLaw 0)) ψ) :
      E.measure (M.parameterLaw 0) {z | ψ z = b.val} < ∞ := by
    apply finite_positive_level_mass _ ψ v (fun c => c (0,0))
      (Filter.Eventually.of_forall hzero) _ b
    filter_upwards [hpos] with z hz
    intro he
    rw [he,Complex.zero_re] at hz
    exact lt_irrefl _ hz
  refine ⟨ψ,hψ,hBc,E.ae_fibre_all _ (ae_mem_positiveLevels _ ψ R hRc hR),hb,?_,?_,?_,
    Eπ.ae_fibre_all _ htr,E.ae_fibre_all _ htime⟩
  · apply ae_all_iff.mpr
    intro b
    exact E.ae_finite_level _ {z | ψ z = b.val} (measurableSet_eq_fun hψ measurable_const) (hb b)
  · exact joining_transport_invariant _ ψ hψ _ (rawLabelSlot M s) (rawLabelSlot M t)
      (rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ s)
      (rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ t) labelShiftFirst htr
  · exact joining_transport_invariant _ ψ hψ _ id (rawLabelTime M) (MeasurePreserving.id _)
      (rawCounting_time_preserving M Λ s hL hm S hS E) labelShiftSecond htime
end ArrayObjects.Object.Rolled
end Rokhlin
end
end OAI
namespace OAI
noncomputable section
namespace Rokhlin
section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (S : Set (U × HilbertCode κ))
def localProjectiveGroup (a : U) : Subgroup (ProjectiveCircle (κ a)) :=
  Subgroup.closure {g | ∃ q, (a,q) ∈ S ∧ HilbertCode.projective a q = g}
omit [DecidableEq I] in
lemma localProjectiveGroup_eq (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    localProjectiveGroup κ S (u p i) = (exactProjectiveSlot (Λ p) (fun j => κ (u p j)) i).range := by
  unfold localProjectiveGroup
  have he : {g : ProjectiveCircle (κ (u p i)) | ∃ q, (u p i,q) ∈ S ∧ HilbertCode.projective (u p i) q = g} =
      {g | ∃ q : ExactCodeSlot κ Λ u p i, HilbertCode.projective (u p i) q.val = g} := by
    ext g
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨⟨q,(Set.ext_iff.mp hS q).mpr hq⟩,he⟩
    · rintro ⟨q,he⟩
      exact ⟨q.val,(Set.ext_iff.mp hS q.val).mp q.property,he⟩
  rw [he,codeSlot_projective_range κ Λ u p hm i,Subgroup.closure_eq]
omit [DecidableEq I] in
def localCodeEquivSlot (p : P) (i : I)
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    {q // (u p i,q) ∈ S} ≃ ExactCodeSlot κ Λ u p i := Equiv.setCongr hS.symm
omit [DecidableEq I] in
def localCodeEquivGroup (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    {q // (u p i,q) ∈ S} ≃ localProjectiveGroup κ S (u p i) :=
  (localCodeEquivSlot κ Λ u S p i hS).trans ((codeSlotEquivProjective κ Λ u p hm i).trans
    (MulEquiv.subgroupCongr (localProjectiveGroup_eq κ Λ u S p i hm hS).symm).toEquiv)
omit [DecidableEq I] in
lemma localCodeEquivGroup_val (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (q : {q // (u p i,q) ∈ S}) :
    (localCodeEquivGroup κ Λ u S p i hm hS q).val = HilbertCode.projective (u p i) q.val := rfl
def localProjectiveMatching (hk : 3 ≤ Fintype.card I) (p : P)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p)) (i j : I)
    (hSi : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (hSj : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a j = q} = {q | (u p j,q) ∈ S}) :
    localProjectiveGroup κ S (u p i) ≃* localProjectiveGroup κ S (u p j) :=
  (MulEquiv.subgroupCongr (localProjectiveGroup_eq κ Λ u S p i hm hSi)).trans
    ((exactProjectiveMatching hk (Λ p) (fun j => κ (u p j)) hm hind i j).trans
      (MulEquiv.subgroupCongr (localProjectiveGroup_eq κ Λ u S p j hm hSj).symm))
end
section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]
    (S : Set (U × HilbertCode κ)) (a b : U)
    (e : {q // (a,q) ∈ S} ≃ {q // (b,q) ∈ S})
    (F : ProjectiveCircle (κ a) ≃* ProjectiveCircle (κ b))
    (he : ∀ q, F (HilbertCode.projective a q.val) = HilbertCode.projective b (e q).val)
include he in
lemma localProjectiveGroup_map :
    (localProjectiveGroup κ S a).map F.toMonoidHom = localProjectiveGroup κ S b := by
  unfold localProjectiveGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨f,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨(e ⟨q,hq⟩).val,(e ⟨q,hq⟩).property,(he ⟨q,hq⟩).symm⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨HilbertCode.projective a (e.symm ⟨q,hq⟩).val,
      ⟨(e.symm ⟨q,hq⟩).val,(e.symm ⟨q,hq⟩).property,rfl⟩,?_⟩
    change F (HilbertCode.projective a (e.symm ⟨q,hq⟩).val) = _
    simpa only [e.apply_symm_apply] using he (e.symm ⟨q,hq⟩)
def localProjectiveTransport : localProjectiveGroup κ S a ≃* localProjectiveGroup κ S b :=
  (F.subgroupMap (localProjectiveGroup κ S a)).trans
    (MulEquiv.subgroupCongr (localProjectiveGroup_map κ S a b e F he))
lemma localProjectiveTransport_val (g : localProjectiveGroup κ S a) :
    (localProjectiveTransport κ S a b e F he g).val = F g.val := rfl
end
section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (S : Set (U × HilbertCode κ))
lemma localProjectiveMatching_code (hk : 3 ≤ Fintype.card I) (p : P)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p)) (i j : I)
    (hSi : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (hSj : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a j = q} = {q | (u p j,q) ∈ S})
    (a : I → HilbertCode κ) (ha : (p,a) ∈ exactCodeSet κ Λ u) :
    localProjectiveMatching κ Λ u S hk p hm hind i j hSi hSj
      (localCodeEquivGroup κ Λ u S p i hm hSi
        ⟨a i,(Set.ext_iff.mp hSi _).mp ⟨a,ha,rfl⟩⟩) =
    localCodeEquivGroup κ Λ u S p j hm hSj
        ⟨a j,(Set.ext_iff.mp hSj _).mp ⟨a,ha,rfl⟩⟩ := by
  let v : exactProjectiveTuples (Λ p) (fun t => κ (u p t)) :=
    ⟨fun t => HilbertCode.projective (u p t) (a t),exact_code_projective_mem κ Λ u hm ha⟩
  let ei := MonoidHom.ofInjective (exactProjectiveSlot_injective hk (Λ p) (fun t => κ (u p t)) hm hind i)
  let ej := MonoidHom.ofInjective (exactProjectiveSlot_injective hk (Λ p) (fun t => κ (u p t)) hm hind j)
  apply Subtype.ext
  change (ej (ei.symm (ei v))).val = (ej v).val
  rw [ei.symm_apply_apply]
end
section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {U Y C : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]
    (S : Set (U × HilbertCode κ))
def localGroupCode (a : U) (g : localProjectiveGroup κ S a) : HilbertCode κ :=
  if h : ∃ q, (a,q) ∈ S ∧ HilbertCode.projective a q = g.val then h.choose
  else HilbertCode.encode a 0
lemma localGroupCode_equiv (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val)
    (q : {q // (a,q) ∈ S}) : localGroupCode κ S a (e q) = q.val := by
  have h : ∃ r, (a,r) ∈ S ∧ HilbertCode.projective a r = (e q).val := ⟨q.val,q.property,(he q).symm⟩
  rw [localGroupCode,dif_pos h]
  have hh := h.choose_spec
  have heq : e ⟨h.choose,hh.1⟩ = e q := Subtype.ext ((he _).trans hh.2)
  exact congrArg Subtype.val (e.injective heq)
def localGroupBlock (ψ : U × HilbertCode κ → C) (a : U) (g : localProjectiveGroup κ S a) : C :=
  ψ (a,localGroupCode κ S a g)
lemma localGroupBlock_equiv (ψ : U × HilbertCode κ → C) (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val)
    (q : {q // (a,q) ∈ S}) : localGroupBlock κ S ψ a (e q) = ψ (a,q.val) := by
  unfold localGroupBlock
  rw [localGroupCode_equiv κ S a e he q]
lemma localProjectiveTransport_block (ψ : U × HilbertCode κ → C) (a b : U)
    (e : {q // (a,q) ∈ S} ≃ {q // (b,q) ∈ S})
    (F : ProjectiveCircle (κ a) ≃* ProjectiveCircle (κ b))
    (he : ∀ q, F (HilbertCode.projective a q.val) = HilbertCode.projective b (e q).val)
    (ea : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (ha : ∀ q, (ea q).val = HilbertCode.projective a q.val)
    (eb : {q // (b,q) ∈ S} ≃ localProjectiveGroup κ S b)
    (hb : ∀ q, (eb q).val = HilbertCode.projective b q.val)
    (D : C → C) (hψ : ∀ q : {q // (a,q) ∈ S}, ψ (b,(e q).val) = D (ψ (a,q.val))) :
    ∀ g, localGroupBlock κ S ψ b (localProjectiveTransport κ S a b e F he g) =
      D (localGroupBlock κ S ψ a g) := by
  intro g
  obtain ⟨q,rfl⟩ := ea.surjective g
  have hh : localProjectiveTransport κ S a b e F he (ea q) = eb (e q) := by
    apply Subtype.ext
    rw [localProjectiveTransport_val,ha,he,hb]
  rw [hh,localGroupBlock_equiv κ S ψ b eb hb,localGroupBlock_equiv κ S ψ a ea ha]
  exact hψ q
variable {P I : Type*} [MeasurableSpace P] [Fintype I] [DecidableEq I]
    (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ] (u : P → I → U)
lemma localProjectiveMatching_block (hk : 3 ≤ Fintype.card I) (p : P)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p)) (i j : I)
    (hSi : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (hSj : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a j = q} = {q | (u p j,q) ∈ S})
    (ψ : U × HilbertCode κ → C) (D : C → C)
    (hψ : ∀ a, (p,a) ∈ exactCodeSet κ Λ u → ψ (u p j,a j) = D (ψ (u p i,a i))) :
    ∀ g, localGroupBlock κ S ψ (u p j)
      (localProjectiveMatching κ Λ u S hk p hm hind i j hSi hSj g) =
      D (localGroupBlock κ S ψ (u p i) g) := by
  intro g
  let e := localCodeEquivGroup κ Λ u S p i hm hSi
  obtain ⟨q,rfl⟩ := e.surjective g
  obtain ⟨a,ha,hai⟩ := (Set.ext_iff.mp hSi _).mpr q.property
  have hq : q = ⟨a i,(Set.ext_iff.mp hSi _).mp ⟨a,ha,rfl⟩⟩ := Subtype.ext hai.symm
  subst q
  change localGroupBlock κ S ψ (u p j)
    (localProjectiveMatching κ Λ u S hk p hm hind i j hSi hSj
      (localCodeEquivGroup κ Λ u S p i hm hSi _)) = _
  rw [localProjectiveMatching_code κ Λ u S hk p hm hind i j hSi hSj a ha]
  rw [localGroupBlock_equiv κ S ψ (u p j) _ (localCodeEquivGroup_val κ Λ u S p j hm hSj)]
  rw [localGroupBlock_equiv κ S ψ (u p i) _ (localCodeEquivGroup_val κ Λ u S p i hm hSi)]
  exact hψ a ha
end
section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Y : Type*} [MeasurableSpace Y]
def measurableCircleTime (E : Y ≃ᵐ Y) : MeasurableCircle Y ≃* MeasurableCircle Y where
  toFun f := ⟨(f : Y → Circle) ∘ E.symm,(measurableCircle_measurable Y f).comp E.symm.measurable⟩
  invFun f := ⟨(f : Y → Circle) ∘ E,(measurableCircle_measurable Y f).comp E.measurable⟩
  left_inv f := Subtype.ext (by funext y; exact congrArg f (E.symm_apply_apply y))
  right_inv f := Subtype.ext (by funext y; exact congrArg f (E.apply_symm_apply y))
  map_mul' f g := rfl
lemma measurableCircleTime_phase (E : Y ≃ᵐ Y) (μ ν : Measure Y)
    (hE : MeasurePreserving E μ ν) : (phaseSubgroup μ).map (measurableCircleTime E) = phaseSubgroup ν := by
  ext f
  constructor
  · rintro ⟨g,⟨c,hg⟩,rfl⟩
    exact ⟨c,(MeasurePreserving.symm E hE).quasiMeasurePreserving.ae_eq_comp hg⟩
  · rintro ⟨c,hf⟩
    refine ⟨(measurableCircleTime E).symm f,⟨c,hE.quasiMeasurePreserving.ae_eq_comp hf⟩,
      (measurableCircleTime E).apply_symm_apply f⟩
def projectiveTime (E : Y ≃ᵐ Y) (μ ν : Measure Y) (hE : MeasurePreserving E μ ν) :
    ProjectiveCircle μ ≃* ProjectiveCircle ν :=
  QuotientGroup.congr (phaseSubgroup μ) (phaseSubgroup ν) (measurableCircleTime E) (measurableCircleTime_phase E μ ν hE)
lemma projectiveTime_apply (E : Y ≃ᵐ Y) (μ ν : Measure Y) (hE : MeasurePreserving E μ ν)
    (f : Y → Circle) (hf : Measurable f) :
    projectiveTime E μ ν hE (projectiveCircle μ f hf) =
      projectiveCircle ν (f ∘ E.symm) (hf.comp E.symm.measurable) := rfl
namespace HilbertCode
variable {U : Type*} [MeasurableSpace U] [MeasurableSpace.CountablyGenerated Y]
  {κ : Kernel U Y} [IsMarkovKernel κ]
lemma projective_transport (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ)
    (hq : q.IsUnimodular) (hE : MeasurePreserving E (κ q.base) (κ (F q.base))) :
    projective (F q.base) (transport F E q) =
      projectiveTime E (κ q.base) (κ (F q.base)) hE (projective q.base q) := by
  rw [projective,projective,projectiveTime_apply,projectiveCircle_eq_iff]
  obtain ⟨c,hc,hr⟩ := transport_representative F E q hq hE
  let d : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hc⟩
  refine ⟨d,?_⟩
  have ht := circleRep_ae (transport F E q) (transport_unimodular F E q)
  have hs := (MeasurePreserving.symm E hE).quasiMeasurePreserving.ae_eq_comp (circleRep_ae q hq)
  filter_upwards [ht,hr,hs] with y hty hry hsy
  apply Circle.coe_injective
  exact hty.trans (hry.trans (congrArg (c * ·) hsy.symm))
end HilbertCode
end
section
open MeasureTheory Set
variable {U P B : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace P] [StandardBorelSpace P]
  (ν : Measure U) [IsProbabilityMeasure ν] (π : Measure P) [IsProbabilityMeasure π]
  (s t : P → U) (hst : MeasurePreserving (fun p => (s p,t p)) π (ν.prod ν))
  (A : U → Type*) [∀ u, Group (A u)] (block : ∀ u, A u → B) (D : B ≃ B)
include hst in
lemma exists_block_preserving_trivialization
    (h : ∀ᵐ p ∂π, ∃ e : A (s p) ≃* A (t p), ∀ a, block (t p) (e a) = D (block (s p) a)) :
    ∃ u₀ : U, ∀ᵐ u ∂ν, ∃ J : A u₀ ≃* A u, ∀ a, block u (J a) = block u₀ a := by
  have hp : ∀ᵐ z ∂ν.prod ν, ∃ e : A z.1 ≃* A z.2,
      ∀ a, block z.2 (e a) = D (block z.1 a) := by
    rw [←hst.map_eq]
    exact ae_map_descent π hst.measurable h
  obtain ⟨uS,huS⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  obtain ⟨u₀,e₀,he₀⟩ := huS.exists
  refine ⟨u₀,huS.mono ?_⟩
  intro u hu
  obtain ⟨e,he⟩ := hu
  refine ⟨e₀.symm.trans e,fun a => ?_⟩
  change block u (e (e₀.symm a)) = block u₀ a
  rw [he,←he₀,e₀.apply_symm_apply]
include hst in
lemma exists_good_block_preserving_trivialization (Q : U → Prop) (hQ : ∀ᵐ u ∂ν, Q u)
    (h : ∀ᵐ p ∂π, ∃ e : A (s p) ≃* A (t p), ∀ a, block (t p) (e a) = D (block (s p) a)) :
    ∃ u₀ : U, Q u₀ ∧ ∀ᵐ u ∂ν, ∃ J : A u₀ ≃* A u, ∀ a, block u (J a) = block u₀ a := by
  obtain ⟨v,hv⟩ := exists_block_preserving_trivialization ν π s t hst A block D h
  obtain ⟨u₀,hu₀,e,he⟩ := (hQ.and hv).exists
  refine ⟨u₀,hu₀,hv.mono ?_⟩
  intro u hu
  obtain ⟨e',he'⟩ := hu
  refine ⟨e.symm.trans e',fun a => ?_⟩
  change block u (e' (e.symm a)) = _
  rw [he',←he,e.apply_symm_apply]
omit [StandardBorelSpace U] in
lemma exists_block_automorphism
    (u₀ : U) (hJ : ∀ᵐ u ∂ν, ∃ J : A u₀ ≃* A u, ∀ a, block u (J a) = block u₀ a)
    (T : U → U) (hT : MeasurePreserving T ν ν) (S : B ≃ B)
    (ht : ∀ᵐ u ∂ν, ∃ τ : A u ≃* A (T u), ∀ a, block (T u) (τ a) = S (block u a)) :
    ∃ G : A u₀ ≃* A u₀, ∀ a, block u₀ (G a) = S.symm (block u₀ a) := by
  obtain ⟨u,hu,htu,htime⟩ := (hJ.and ((hT.quasiMeasurePreserving.ae hJ).and ht)).exists
  obtain ⟨J,hJ₁⟩ := hu
  obtain ⟨J',hJ₂⟩ := htu
  obtain ⟨τ,hτ⟩ := htime
  let V : A u₀ ≃* A u₀ := J.trans (τ.trans J'.symm)
  have hV (a) : block u₀ (V a) = S (block u₀ a) := by
    change block u₀ (J'.symm (τ (J a))) = _
    rw [←hJ₂,J'.apply_symm_apply,hτ,hJ₁]
  refine ⟨V.symm,fun a => ?_⟩
  apply S.injective
  rw [S.apply_symm_apply,←hV,V.apply_symm_apply]
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
include hm hS in
omit [DecidableEq I] in
lemma localGraph_group_equiv (i : I) :
    ∀ᵐ a ∂M.parameterLaw 0, ∃ e : {q // (a,q) ∈ S} ≃ localProjectiveGroup (M.ownKernel 0) S a,
      ∀ q, (e q).val = HilbertCode.projective a q.val := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1,
      ∃ e : {q // (tupleParameter M p i,q) ∈ S} ≃
        localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p i),
        ∀ q, (e q).val = HilbertCode.projective (tupleParameter M p i) q.val := by
    filter_upwards [hS] with p hp
    exact ⟨localCodeEquivGroup (M.ownKernel 0) Λ (tupleParameter M) S p i (hm p) (hp i),
      localCodeEquivGroup_val (M.ownKernel 0) Λ (tupleParameter M) S p i (hm p) (hp i)⟩
  have hd := ae_map_descent (P := fun a =>
    ∃ e : {q // (a,q) ∈ S} ≃ localProjectiveGroup (M.ownKernel 0) S a,
      ∀ q, (e q).val = HilbertCode.projective a q.val)
    (M.parameterLaw 1) (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd
include hm hS in
lemma localGraph_matching_blocks {C : Type*} (hk : 3 ≤ Fintype.card I)
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) (s t : I)
    (ψ : RawLabel M → C) (D : C → C)
    (hψ : ∀ᵐ p ∂M.parameterLaw 1, ∀ a, (p,a) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ψ (tupleParameter M p t,a t) = D (ψ (tupleParameter M p s,a s))) :
    ∀ᵐ p ∂M.parameterLaw 1,
      ∃ e : localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p s) ≃*
          localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p t),
        ∀ g, localGroupBlock (M.ownKernel 0) S ψ (tupleParameter M p t) (e g) =
          D (localGroupBlock (M.ownKernel 0) S ψ (tupleParameter M p s) g) := by
  filter_upwards [hS,hψ] with p hp hψ
  exact ⟨localProjectiveMatching (M.ownKernel 0) Λ (tupleParameter M) S hk p (hm p) (hind p) s t (hp s) (hp t),
    localProjectiveMatching_block (M.ownKernel 0) S Λ (tupleParameter M) hk p (hm p) (hind p) s t
      (hp s) (hp t) ψ D hψ⟩
include hm hS in
omit [DecidableEq I] in
lemma localGraph_time_blocks {C : Type*} (i : I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (ψ : RawLabel M → C) (D : C → C)
    (hψ : ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S → ψ (rawLabelTime M (a,q)) = D (ψ (a,q))) :
    ∀ᵐ a ∂M.parameterLaw 0,
      ∃ τ : localProjectiveGroup (M.ownKernel 0) S a ≃*
          localProjectiveGroup (M.ownKernel 0) S (amap M.timeU 0 a),
        ∀ g, localGroupBlock (M.ownKernel 0) S ψ (amap M.timeU 0 a) (τ g) =
          D (localGroupBlock (M.ownKernel 0) S ψ a g) := by
  classical
  have heq := localGraph_group_equiv M Λ hm S hS i
  filter_upwards [localGraph_time_equiv M Λ i hL hm S hS,
    M.ownKernel_time_preserving 0,localGraph_code_properties M Λ i S hS,
    heq,(M.parameterLaw_invariant 0).quasiMeasurePreserving.ae heq,hψ]
      with a hcode htime hprop hea heb hψ
  obtain ⟨e,he⟩ := hcode
  obtain ⟨ea,ha⟩ := hea
  obtain ⟨eb,hb⟩ := heb
  let F := projectiveTime (amapEquiv M.timeY 0) (M.ownKernel 0 a)
    (M.ownKernel 0 (amap M.timeU 0 a)) htime
  have hf (q : {q // (a,q) ∈ S}) : F (HilbertCode.projective a q.val) =
      HilbertCode.projective (amap M.timeU 0 a) (e q).val := by
    rw [he]
    have hq := hprop q.val q.property
    have hh (b : Arr I M.U 0) (hb : q.val.base = b)
        (ht : MeasurePreserving (amapEquiv M.timeY 0) (M.ownKernel 0 b)
          (M.ownKernel 0 (amap M.timeU 0 b))) :
        projectiveTime (amapEquiv M.timeY 0) (M.ownKernel 0 b)
          (M.ownKernel 0 (amap M.timeU 0 b)) ht (HilbertCode.projective b q.val) =
        HilbertCode.projective (amap M.timeU 0 b)
          (HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val) := by
      subst b
      exact (HilbertCode.projective_transport (amap M.timeU 0) (amapEquiv M.timeY 0)
        q.val hq.2.2 ht).symm
    exact hh a hq.1 htime
  refine ⟨localProjectiveTransport (M.ownKernel 0) S a (amap M.timeU 0 a) e F hf,?_⟩
  apply localProjectiveTransport_block (M.ownKernel 0) S ψ a (amap M.timeU 0 a) e F hf ea ha eb hb D
  intro q
  rw [he]
  exact hψ q.val q.property
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory Set
variable {U Y C : Type*} [MeasurableSpace U] [StandardBorelSpace U]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (κ : Kernel U Y) [IsMarkovKernel κ] (S : Set (U × HilbertCode κ))
    (E : BorelFibreEnumeration S)
include E in
omit [StandardBorelSpace U] in
lemma localGroup_countable (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a) :
    Countable (localProjectiveGroup κ S a) := by
  have hc : {q | (a,q) ∈ S}.Countable := by
    apply (Set.countable_range (fun n => E.section_ n a)).mono
    intro q hq
    obtain ⟨n,_,hn⟩ := E.cover a q hq
    exact ⟨n,hn⟩
  let : Countable {q // (a,q) ∈ S} := hc.to_subtype
  exact e.symm.injective.countable
omit [StandardBorelSpace U] in
lemma localGroupBlock_symm (ψ : U × HilbertCode κ → C) (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val)
    (g : localProjectiveGroup κ S a) :
    localGroupBlock κ S ψ a g = ψ (a,(e.symm g).val) := by
  have h := localGroupBlock_equiv κ S ψ a e he (e.symm g)
  simpa only [e.apply_symm_apply] using h
omit [StandardBorelSpace U] in
lemma localGroupBlock_finite (ψ : U × HilbertCode κ → C) (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val) (b : C)
    (hb : {q | (a,q) ∈ S ∧ ψ (a,q) = b}.Finite) :
    {g | localGroupBlock κ S ψ a g = b}.Finite := by
  apply Set.Finite.of_injOn (f := fun g => (e.symm g).val) _ _ hb
  · intro g hg
    exact ⟨(e.symm g).property,(localGroupBlock_symm κ S ψ a e he g).symm.trans hg⟩
  · intro g _ h _ heq
    exact e.symm.injective (Subtype.ext heq)
variable (ν : Measure U) [IsProbabilityMeasure ν] (ψ : U × HilbertCode κ → C)
    (a₀ : U)
    (hJ : ∀ᵐ a ∂ν, ∃ J : localProjectiveGroup κ S a₀ ≃* localProjectiveGroup κ S a,
      ∀ g, localGroupBlock κ S ψ a (J g) = localGroupBlock κ S ψ a₀ g)
    (he : ∀ᵐ a ∂ν, ∃ e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a,
      ∀ q, (e q).val = HilbertCode.projective a q.val)
include hJ he in
lemma localGroupBlock_nonempty (b : positiveLevels (E.measure ν) ψ) :
    {g | localGroupBlock κ S ψ a₀ g = b.val}.Nonempty := by
  by_contra hn
  have hz : ∀ᵐ z ∂E.measure ν, ψ z ≠ b.val := by
    filter_upwards [E.ae_mem ν,E.ae_base ν hJ,E.ae_base ν he] with z hz hj he
    obtain ⟨J,hj⟩ := hj
    obtain ⟨e,he⟩ := he
    intro hzb
    apply hn
    refine ⟨J.symm (e ⟨z.2,hz⟩),?_⟩
    change localGroupBlock κ S ψ a₀ (J.symm (e ⟨z.2,hz⟩)) = b.val
    rw [←hj,J.apply_symm_apply,localGroupBlock_equiv κ S ψ z.1 e he]
    exact hzb
  exact b.property (by simpa only [ae_iff,not_not] using hz)
end
section
open MeasureTheory ProbabilityTheory Set
variable {U Y C : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (κ : Kernel U Y) [IsMarkovKernel κ] (S : Set (U × HilbertCode κ))
    (ψ : U × HilbertCode κ → C)
lemma localBlock_card_le (a₀ a : U) (b : C)
    (hb : {g : localProjectiveGroup κ S a₀ | localGroupBlock κ S ψ a₀ g = b}.Finite)
    (J : localProjectiveGroup κ S a₀ ≃* localProjectiveGroup κ S a)
    (hJ : ∀ g, localGroupBlock κ S ψ a (J g) = localGroupBlock κ S ψ a₀ g)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val) :
    ∃ h : {q | (a,q) ∈ S ∧ ψ (a,q) = b}.Finite, h.toFinset.card ≤ hb.toFinset.card := by
  classical
  let A : Set (HilbertCode κ) := {q | (a,q) ∈ S ∧ ψ (a,q) = b}
  let B : Set (localProjectiveGroup κ S a₀) := {g | localGroupBlock κ S ψ a₀ g = b}
  let map : A → B := fun q => ⟨J.symm (e ⟨q.val,q.property.1⟩),by
    change localGroupBlock κ S ψ a₀ (J.symm (e ⟨q.val,q.property.1⟩)) = b
    rw [←hJ,J.apply_symm_apply,localGroupBlock_equiv κ S ψ a e he]
    exact q.property.2⟩
  have hi : Function.Injective map := by
    intro q r h
    have h' := J.symm.injective (congrArg Subtype.val h)
    have hh : (⟨q.val,q.property.1⟩ : {q // (a,q) ∈ S}) = ⟨r.val,r.property.1⟩ := e.injective h'
    exact Subtype.ext (Subtype.mk.inj hh)
  let : Finite B := hb.to_subtype
  let : Finite A := Finite.of_injective map hi
  have hf : A.Finite := Set.toFinite A
  refine ⟨hf,?_⟩
  have h := Nat.card_le_card_of_injective map hi
  change A.ncard ≤ B.ncard at h
  rw [Set.ncard_eq_toFinset_card A hf,Set.ncard_eq_toFinset_card B hb] at h
  exact h
end
namespace ArrayObjects.Object.Rolled
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
section FiniteBlocks
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)
include hM hk hL hm hind hS Eπ Eσ hst in
lemma exists_raw_finite_blocks :
    ∃ (ψ : RawLabel M → LabelOrbitVector) (a₀ : Arr I M.U 0),
      Measurable ψ ∧
      (positiveLevels (E.measure (M.parameterLaw 0)) ψ).Countable ∧
      Countable (localProjectiveGroup (M.ownKernel 0) S a₀) ∧
      (∀ g : localProjectiveGroup (M.ownKernel 0) S a₀,
        localGroupBlock (M.ownKernel 0) S ψ a₀ g ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
      (∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        {g | localGroupBlock (M.ownKernel 0) S ψ a₀ g = b.val}.Finite ∧
        {g | localGroupBlock (M.ownKernel 0) S ψ a₀ g = b.val}.Nonempty) ∧
      (∀ᵐ a ∂M.parameterLaw 0,
        ∃ J : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a,
          ∀ g, localGroupBlock (M.ownKernel 0) S ψ a (J g) = localGroupBlock (M.ownKernel 0) S ψ a₀ g) ∧
      (∃ G : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a₀,
        ∀ g, localGroupBlock (M.ownKernel 0) S ψ a₀ (G g) =
          labelShiftSecond.symm (localGroupBlock (M.ownKernel 0) S ψ a₀ g)) ∧
      (∀ᵐ a ∂M.parameterLaw 0, ∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        {q | (a,q) ∈ S ∧ ψ (a,q) = b.val}.Finite) ∧
      (∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
        ψ (a,q) ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
      (∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
        ψ (rawLabelTime M (a,q)) = labelShiftSecond (ψ (a,q))) := by
  obtain ⟨ψ,hψ,hBc,hpos,hfinite,hfib,hD,hV,htr,ht⟩ :=
    exists_raw_finite_levels M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst
  let A : Arr I M.U 0 → Type _ := fun a => localProjectiveGroup (M.ownKernel 0) S a
  let block := localGroupBlock (M.ownKernel 0) S ψ
  have heq := localGraph_group_equiv M Λ hm S hS s
  let Q : Arr I M.U 0 → Prop := fun a =>
    (∃ e : {q // (a,q) ∈ S} ≃ A a, ∀ q, (e q).val = HilbertCode.projective a q.val) ∧
    (∀ q, (a,q) ∈ S → ψ (a,q) ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
    (∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
      {q | (a,q) ∈ S ∧ ψ (a,q) = b.val}.Finite)
  have hQ : ∀ᵐ a ∂M.parameterLaw 0, Q a := heq.and (hpos.and hfib)
  obtain ⟨a₀,ha₀,hJ⟩ := exists_good_block_preserving_trivialization
    (M.parameterLaw 0) (M.parameterLaw 1) (fun p => tupleParameter M p s) (fun p => tupleParameter M p t)
    (parameter_pair_preserving M hk s t hst) A block labelShiftFirst.toEquiv Q hQ
    (localGraph_matching_blocks M Λ hm S hS hk hind s t ψ labelShiftFirst htr)
  obtain ⟨e,he⟩ := ha₀.1
  refine ⟨ψ,a₀,hψ,hBc,localGroup_countable (M.ownKernel 0) S E a₀ e,?_,?_,hJ,?_,hfib,hpos,ht⟩
  · intro g
    rw [localGroupBlock_symm (M.ownKernel 0) S ψ a₀ e he]
    exact ha₀.2.1 _ (e.symm g).property
  · intro b
    exact ⟨localGroupBlock_finite (M.ownKernel 0) S ψ a₀ e he b.val (ha₀.2.2 b),
      localGroupBlock_nonempty (M.ownKernel 0) S E (M.parameterLaw 0) ψ a₀ hJ heq b⟩
  · exact exists_block_automorphism (M.parameterLaw 0) A block a₀ hJ
      (amap M.timeU 0) (M.parameterLaw_invariant 0) labelShiftSecond.toEquiv
      (localGraph_time_blocks M Λ hm S hS s hL ψ labelShiftSecond ht)
end FiniteBlocks
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
section PairTransport
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
end PairTransport
end ArrayObjects.Object.Rolled
section
open MeasureTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
def projectiveRep (g : ProjectiveCircle μ) : MeasurableCircle Y :=
  if g = 1 then 1 else Quotient.out g
lemma projectiveRep_class (g : ProjectiveCircle μ) :
    projectiveCircle μ (projectiveRep μ g) (measurableCircle_measurable Y _) = g := by
  by_cases hg : g = 1
  · subst g
    simp only [projectiveRep]
    exact projectiveCircle_one μ
  · rw [projectiveRep,if_neg hg]
    exact Quotient.out_eq g
lemma projectiveRep_one : projectiveRep μ 1 = 1 := by simp [projectiveRep]
def projectiveCharacter (g : ProjectiveCircle μ) (y : Y) : ℂ := projectiveRep μ g y
lemma projectiveCharacter_measurable (g : ProjectiveCircle μ) :
    Measurable (projectiveCharacter μ g) :=
  measurable_subtype_coe.comp (measurableCircle_measurable Y _)
lemma projectiveCharacter_mul (g h : ProjectiveCircle μ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (fun y => projectiveCharacter μ g y * projectiveCharacter μ h y) =ᵐ[μ]
        fun y => c * projectiveCharacter μ (g*h) y := by
  have he : projectiveCircle μ (fun y => projectiveRep μ g y * projectiveRep μ h y)
      ((measurableCircle_measurable Y _).mul (measurableCircle_measurable Y _)) =
      projectiveCircle μ (projectiveRep μ (g*h)) (measurableCircle_measurable Y _) := by
    rw [projectiveCircle_mul _ _ _ (measurableCircle_measurable Y _)
      (measurableCircle_measurable Y _),projectiveRep_class,projectiveRep_class,projectiveRep_class]
  obtain ⟨c,hc⟩ := (projectiveCircle_eq_iff μ _ _ _ _).mp he
  refine ⟨(c : ℂ),Circle.norm_coe c,?_⟩
  filter_upwards [hc] with y hy
  exact congrArg (fun c : Circle => (c : ℂ)) hy
lemma projectiveCharacters_of_zero_mean (L : Subgroup (ProjectiveCircle μ))
    (hm : ∀ g : L, g ≠ 1 → ∫ y, projectiveCharacter μ g.val y ∂μ = 0) :
    ProjectiveCharacters μ (fun g : Additive L => projectiveCharacter μ g.toMul.val) where
  measurable g := (projectiveCharacter_measurable μ _).aestronglyMeasurable
  modulus _ := Filter.Eventually.of_forall fun _ => Circle.norm_coe _
  zero := Filter.Eventually.of_forall fun _ => by
    change (projectiveRep μ 1 _ : ℂ) = 1
    rw [projectiveRep_one]; rfl
  mul g h := projectiveCharacter_mul μ g.toMul.val h.toMul.val
  mean g hg := hm g.toMul hg
end
section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]
def absoluteCoefficient (f : Y → ℂ) (z : U × HilbertCode κ) : ℝ :=
  ‖∫ y, f y * conj (HilbertCode.circleRep z.2 y : ℂ) ∂κ z.1‖
lemma measurable_absoluteCoefficient (f : Y → ℂ) (hf : Measurable f) :
    Measurable (absoluteCoefficient κ f) := by
  have hm : Measurable (fun p : (U × HilbertCode κ) × Y => (p.1.2,p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hrep : Measurable (fun p : (U × HilbertCode κ) × Y =>
      HilbertCode.representative (κ := κ) (p.1.2,p.2)) :=
    (HilbertCode.measurable_representative (κ := κ)).comp hm
  have hr : Measurable (fun p : (U × HilbertCode κ) × Y =>
      (HilbertCode.circleRep p.1.2 p.2 : ℂ)) :=
    measurable_subtype_coe.comp (measurable_circleOfValue.comp hrep)
  exact ((hf.comp measurable_snd).mul (continuous_star.measurable.comp hr)).stronglyMeasurable.integral_kernel_prod_right
    (κ := κ.comap Prod.fst measurable_fst) |>.norm.measurable
lemma absoluteCoefficient_nonneg (f : Y → ℂ) (z : U × HilbertCode κ) :
    0 ≤ absoluteCoefficient κ f z := norm_nonneg _
lemma absoluteCoefficient_le (f : Y → ℂ) (C : ℝ) (z : U × HilbertCode κ)
    (hf : ∀ᵐ y ∂κ z.1, ‖f y‖ ≤ C) : absoluteCoefficient κ f z ≤ C := by
  have hb : ∀ᵐ y ∂κ z.1, ‖f y * conj (HilbertCode.circleRep z.2 y : ℂ)‖ ≤ C := by
    filter_upwards [hf] with y hy
    simpa only [norm_mul,Complex.norm_conj,Circle.norm_coe,mul_one] using hy
  simpa [absoluteCoefficient, Measure.real] using
    norm_integral_le_of_norm_le_const hb
omit [MeasurableSpace.CountablyGenerated Y] in
lemma norm_integral_mul_conj_of_phase {μ : Measure Y} (f g h : Y → ℂ) (c : ℂ)
    (hc : ‖c‖ = 1) (he : g =ᵐ[μ] fun y => c * h y) :
    ‖∫ y, f y * conj (g y) ∂μ‖ = ‖∫ y, f y * conj (h y) ∂μ‖ := by
  have ht : (fun y => f y * conj (g y)) =ᵐ[μ]
      fun y => conj c * (f y * conj (h y)) := he.mono fun y hy => by
    dsimp only at hy ⊢
    rw [hy,map_mul]; ring
  rw [integral_congr_ae ht,integral_const_mul,norm_mul,Complex.norm_conj,hc,one_mul]
lemma absoluteCoefficient_projective (f : Y → ℂ) (a : U) (q : HilbertCode κ) :
    absoluteCoefficient κ f (a,q) =
      ‖∫ y, f y * conj (projectiveCharacter (κ a) (HilbertCode.projective a q) y) ∂κ a‖ := by
  have he : projectiveCircle (κ a) (HilbertCode.circleRep q)
      (HilbertCode.measurable_circleRep_fixed q) =
      projectiveCircle (κ a) (projectiveRep (κ a) (HilbertCode.projective a q))
        (measurableCircle_measurable Y _) := by
    rw [projectiveRep_class]
    rfl
  obtain ⟨c,hc⟩ := (projectiveCircle_eq_iff _ _ _ _ _).mp he
  apply norm_integral_mul_conj_of_phase _ _ _ (c : ℂ) (Circle.norm_coe c)
  filter_upwards [hc] with y hy
  exact congrArg (fun z : Circle => (z : ℂ)) hy
lemma absoluteCoefficient_encode_smul (f : Y → ℂ) (a : U)
    (g : Y → Circle) (hg : Measurable g) (d : ℂ) (hd : ‖d‖ = 1) :
    absoluteCoefficient κ f (a,HilbertCode.encode a (d • circleLp (κ a) g hg)) =
      ‖∫ y, f y * conj (g y : ℂ) ∂κ a‖ := by
  let q := HilbertCode.encode a (d • circleLp (κ a) g hg)
  have hr : (fun y => HilbertCode.representative (q,y)) =ᵐ[κ a]
      (fun y => d * (g y : ℂ)) := by
    have h := HilbertCode.representative_eq_decode q
    change (fun y => HilbertCode.representative (q,y)) =ᵐ[κ a]
      (HilbertCode.decode (HilbertCode.encode a (d • circleLp (κ a) g hg)) : Y → ℂ) at h
    rw [HilbertCode.decode_encode] at h
    filter_upwards [h,Lp.coeFn_smul d (circleLp (κ a) g hg),circleLp_coe (κ a) g hg]
      with y h1 h2 h3
    exact h1.trans (h2.trans (congrArg (d * ·) h3))
  have hu : q.IsUnimodular := hr.mono fun y hy => by
    dsimp only at hy
    rw [hy,norm_mul,hd,Circle.norm_coe,mul_one]
  exact norm_integral_mul_conj_of_phase _ _ _ d hd ((HilbertCode.circleRep_ae q hu).trans hr)
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
omit [DecidableEq I] in
lemma raw_exact_coefficient_zero (p : Arr I M.U 1) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (f : Arr I M.Y 0 → ℂ)
    (hzero : ∀ q, (p,q) ∈ rawLineGraph M Λ i →
      absoluteCoefficient (M.ownKernel 0) f (tupleParameter M p i,q) = 0)
    (g : I → Arr I M.Y 0 → Circle) (hg : ∀ j, Measurable (g j)) (c : Circle)
    (he : ∀ᵐ y ∂Λ p, ∏ j, g j (y j) = c) :
    ∫ y, f y * conj (g i y : ℂ) ∂M.ownKernel 0 (tupleParameter M p i) = 0 := by
  obtain ⟨a,d,ha,hd⟩ := normalized_exact_codes (M.ownKernel 0) Λ (tupleParameter M)
    p hm g hg c he
  have hz := hzero (a i) ⟨a,ha,rfl⟩
  rw [(hd i).2,absoluteCoefficient_encode_smul _ _ _ _ _ _ (hd i).1] at hz
  exact norm_eq_zero.mp hz
end ArrayObjects.Object.Rolled
namespace BorelFibreEnumeration
open MeasureTheory Set
open scoped BigOperators
section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {U Z W : Type*} [MeasurableSpace U] [MeasurableSpace Z] [MeasurableSpace W]
variable {S : Set (U × Z)} (E : BorelFibreEnumeration S)
def sumFibreEquiv (a : U) : {n : ℕ // a ∈ E.domain n} ≃ {z : Z // (a,z) ∈ S} :=
  Equiv.ofBijective (fun n => ⟨E.section_ n.val a,E.mem n.val a n.property⟩) (by
    constructor
    · intro n m h
      exact Subtype.ext (E.unique a n.val m.val n.property m.property (congrArg Subtype.val h))
    · intro z
      obtain ⟨n,hn,he⟩ := E.cover a z.val z.property
      exact ⟨⟨n,hn⟩,Subtype.ext he⟩)
def fibreSum (F : U × Z → ℝ) (a : U) : ℝ :=
  ∑' n : ℕ, if a ∈ E.domain n then F (a,E.section_ n a) else 0
lemma measurable_fibreSum (F : U × Z → ℝ) (hF : Measurable F) :
    Measurable (E.fibreSum F) := by
  apply Measurable.tsum
  intro n
  exact Measurable.ite (E.measurable_domain n)
    (hF.comp (measurable_id.prodMk (E.measurable_section n))) measurable_const
lemma fibreSum_eq_tsum (F : U × Z → ℝ) (a : U) :
    E.fibreSum F a = ∑' z : {z : Z // (a,z) ∈ S}, F (a,z.val) := by
  rw [fibreSum,←(E.sumFibreEquiv a).tsum_eq]
  exact (tsum_subtype {n | a ∈ E.domain n} (fun n => F (a,E.section_ n a))).symm
lemma fibreSum_eq_finite_sum (F : U × Z → ℝ) (a : U) (h : {z | (a,z) ∈ S}.Finite) :
    E.fibreSum F a = ∑ z ∈ h.toFinset, F (a,z) := by
  rw [E.fibreSum_eq_tsum]
  let : Fintype {z : Z // (a,z) ∈ S} := h.fintype
  rw [tsum_fintype]
  exact (Finset.sum_subtype h.toFinset (fun z => h.mem_toFinset (a := z)) (fun z => F (a,z))).symm
lemma fibreSum_nonneg (F : U × Z → ℝ) (hF : ∀ z, 0 ≤ F z) (a : U) :
    0 ≤ E.fibreSum F a := by
  apply tsum_nonneg
  intro n
  split_ifs
  · exact hF _
  · exact le_rfl
lemma fibreSum_eq_zero_iff (F : U × Z → ℝ) (hF : ∀ z, 0 ≤ F z)
    (a : U) (h : {z | (a,z) ∈ S}.Finite) :
    E.fibreSum F a = 0 ↔ ∀ z, (a,z) ∈ S → F (a,z) = 0 := by
  rw [E.fibreSum_eq_finite_sum F a h,Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hF (a,z))]
  simp only [h.mem_toFinset,Set.mem_ofPred_eq]
lemma fibreSum_eq_sum_equiv {K : Type*} [Fintype K] (a : U)
    (e : K ≃ {z : Z // (a,z) ∈ S}) (F : U × Z → ℝ) :
    E.fibreSum F a = ∑ k, F (a,(e k).val) := by
  rw [E.fibreSum_eq_tsum,←e.tsum_eq,tsum_fintype]
variable {R : Set (U × W)} (D : BorelFibreEnumeration R)
lemma fibreSum_transport (a b : U) (e : {z : Z // (a,z) ∈ S} ≃ {w : W // (b,w) ∈ R})
    (F : U × Z → ℝ) (G : U × W → ℝ)
    (he : ∀ z, F (a,z.val) = G (b,(e z).val)) : E.fibreSum F a = D.fibreSum G b := by
  rw [E.fibreSum_eq_tsum,D.fibreSum_eq_tsum,←e.tsum_eq]
  exact tsum_congr he
variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]
def restrictLevel (ψ : U × Z → C) (hψ : Measurable ψ) (b : C) :
    BorelFibreEnumeration {z | z ∈ S ∧ ψ z = b} where
  domain n := {a | a ∈ E.domain n ∧ ψ (a,E.section_ n a) = b}
  section_ := E.section_
  measurable_domain n := (E.measurable_domain n).inter
    ((hψ.comp (measurable_id.prodMk (E.measurable_section n))) (measurableSet_singleton b))
  measurable_section := E.measurable_section
  mem n a ha := ⟨E.mem n a ha.1,ha.2⟩
  cover a z hz := by
    obtain ⟨n,hn,he⟩ := E.cover a z hz.1
    exact ⟨n,⟨hn,he ▸ hz.2⟩,he⟩
  unique a n m hn hm he := E.unique a n m hn.1 hm.1 he
end
variable {U Z C : Type*} [MeasurableSpace U] [MeasurableSpace Z]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)
lemma fibreSum_le_card_mul (F : U × Z → ℝ) (c : ℝ) (a : U)
    (h : {z | (a,z) ∈ S}.Finite) (hF : ∀ z, (a,z) ∈ S → F (a,z) ≤ c) :
    E.fibreSum F a ≤ h.toFinset.card * c := by
  rw [E.fibreSum_eq_finite_sum F a h]
  calc
    _ ≤ ∑ _z ∈ h.toFinset, c := Finset.sum_le_sum fun z hz => hF z (h.mem_toFinset.mp hz)
    _ = _ := by simp
lemma exists_positive_block (ν : Measure U) [IsFiniteMeasure ν]
    (ψ : U × Z → C) (hψ : Measurable ψ) (B : Set C) (hB : B.Countable)
    (F : U × Z → ℝ) (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (c : ℝ) (hc : 0 ≤ c) (hFc : ∀ z, F z ≤ c)
    (hcover : ∀ᵐ a ∂ν, ∀ z, (a,z) ∈ S → ψ (a,z) ∈ B)
    (hfinite : ∀ b ∈ B, ∃ N : ℕ, ∀ᵐ a ∂ν,
      ∃ h : {z | (a,z) ∈ S ∧ ψ (a,z) = b}.Finite, h.toFinset.card ≤ N)
    (hn : ¬ (∀ᵐ a ∂ν, ∀ z, (a,z) ∈ S → F (a,z) = 0)) :
    ∃ b ∈ B, 0 < ∫ a, (E.restrictLevel ψ hψ b).fibreSum F a ∂ν := by
  classical
  let : Countable B := hB.to_subtype
  by_contra hh
  have hz (b : B) : ∀ᵐ a ∂ν, (E.restrictLevel ψ hψ b.val).fibreSum F a = 0 := by
    obtain ⟨N,hN⟩ := hfinite b.val b.property
    have h0 : ∀ a, 0 ≤ (E.restrictLevel ψ hψ b.val).fibreSum F a :=
      (E.restrictLevel ψ hψ b.val).fibreSum_nonneg F hF0
    have hi : Integrable ((E.restrictLevel ψ hψ b.val).fibreSum F) ν := by
      apply Integrable.mono' (integrable_const ((N : ℝ) * c))
        ((E.restrictLevel ψ hψ b.val).measurable_fibreSum F hF).aestronglyMeasurable
      filter_upwards [hN] with a ha
      obtain ⟨h,hcard⟩ := ha
      rw [Real.norm_eq_abs,abs_of_nonneg (h0 a)]
      exact ((E.restrictLevel ψ hψ b.val).fibreSum_le_card_mul F c a h
        (fun z _ => hFc (a,z))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hc)
    have he : ∫ a, (E.restrictLevel ψ hψ b.val).fibreSum F a ∂ν = 0 := by
      apply le_antisymm
      · exact not_lt.mp (fun h => hh ⟨b.val,b.property,h⟩)
      · exact integral_nonneg h0
    exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall h0) hi).mp he
  apply hn
  have hf (b : B) : ∀ᵐ a ∂ν, {z | (a,z) ∈ S ∧ ψ (a,z) = b.val}.Finite := by
    obtain ⟨N,hN⟩ := hfinite b.val b.property
    exact hN.mono fun a ha => ha.choose
  filter_upwards [hcover,ae_all_iff.mpr hz,ae_all_iff.mpr hf] with a ha hz hf
  intro z hzS
  let b : B := ⟨ψ (a,z),ha z hzS⟩
  exact ((E.restrictLevel ψ hψ b.val).fibreSum_eq_zero_iff F hF0 a (hf b)).mp
    (hz b) z ⟨hzS,rfl⟩
end BorelFibreEnumeration
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
structure PositiveRawBlock (S : Set (RawLabel M)) (E : BorelFibreEnumeration S)
    (f : Arr I M.Y 0 → ℂ) where
  ψ : RawLabel M → LabelOrbitVector
  measurable_ψ : Measurable ψ
  a₀ : Arr I M.U 0
  b : LabelOrbitVector
  finite_block : {g : localProjectiveGroup (M.ownKernel 0) S a₀ |
    localGroupBlock (M.ownKernel 0) S ψ a₀ g = b}.Finite
  G : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a₀
  block_shift : ∀ g, localGroupBlock (M.ownKernel 0) S ψ a₀ (G g) =
    labelShiftSecond.symm (localGroupBlock (M.ownKernel 0) S ψ a₀ g)
  identifications : ∀ᵐ a ∂M.parameterLaw 0,
    ∃ J : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a,
      ∀ g, localGroupBlock (M.ownKernel 0) S ψ a (J g) = localGroupBlock (M.ownKernel 0) S ψ a₀ g
  time_labels : ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
    ψ (rawLabelTime M (a,q)) = labelShiftSecond (ψ (a,q))
  positive : 0 < ∫ a, (E.restrictLevel ψ measurable_ψ b).fibreSum
    (absoluteCoefficient (M.ownKernel 0) f) a ∂M.parameterLaw 0
variable (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)
end ArrayObjects.Object.Rolled
section
open MeasureTheory Set
variable {U Z C : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {S : Set (U × Z)} (E : BorelFibreEnumeration S)
    (ψ : U × Z → C) (hψ : Measurable ψ)
def fibreLevelEquiv (a b : U) (e : {z // (a,z) ∈ S} ≃ {z // (b,z) ∈ S})
    (D : C ≃ C) (he : ∀ z, ψ (b,(e z).val) = D (ψ (a,z.val))) (c : C) :
    {z // (a,z) ∈ S ∧ ψ (a,z) = D.symm c} ≃ {z // (b,z) ∈ S ∧ ψ (b,z) = c} :=
  Equiv.ofBijective (fun z => ⟨(e ⟨z.val,z.property.1⟩).val,⟨(e _).property,by
    rw [he,z.property.2,D.apply_symm_apply]⟩⟩) (by
    constructor
    · intro z w h
      have hv : (e ⟨z.val,z.property.1⟩).val = (e ⟨w.val,w.property.1⟩).val := congrArg (fun w : {z // (b,z) ∈ S ∧ ψ (b,z) = c} => w.val) h
      have hh : e ⟨z.val,z.property.1⟩ = e ⟨w.val,w.property.1⟩ := Subtype.ext hv
      have h' := e.injective hh
      exact Subtype.ext (Subtype.mk.inj h')
    · intro w
      let z := e.symm ⟨w.val,w.property.1⟩
      have hz : ψ (a,z.val) = D.symm c := by
        apply D.injective
        rw [D.apply_symm_apply,←he,e.apply_symm_apply]
        exact w.property.2
      refine ⟨⟨z.val,⟨z.property,hz⟩⟩,?_⟩
      apply Subtype.ext
      have hv : (e z).val = w.val := congrArg Subtype.val (e.apply_symm_apply ⟨w.val,w.property.1⟩)
      exact hv)
lemma fibreLevelSum_transport (a b : U) (e : {z // (a,z) ∈ S} ≃ {z // (b,z) ∈ S})
    (D : C ≃ C) (he : ∀ z, ψ (b,(e z).val) = D (ψ (a,z.val))) (c : C)
    (F G : U × Z → ℝ) (hFG : ∀ z, F (a,z.val) = G (b,(e z).val)) :
    (E.restrictLevel ψ hψ (D.symm c)).fibreSum F a =
      (E.restrictLevel ψ hψ c).fibreSum G b := by
  apply BorelFibreEnumeration.fibreSum_transport _ _ a b (fibreLevelEquiv ψ a b e D he c)
  intro z
  exact hFG ⟨z.val,z.property.1⟩
end
section
open MeasureTheory Set Filter
open scoped Topology
variable {U Z C : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {S : Set (U × Z)} (E : BorelFibreEnumeration S)
    (ψ : U × Z → C) (hψ : Measurable ψ) (D : C ≃ C) (b : C)
    (F : ℕ → U × Z → ℝ)
def movingFibreSum (n : ℕ) (a : U) : ℝ :=
  (E.restrictLevel ψ hψ ((D.symm^[n]) b)).fibreSum (F n) a
lemma measurable_movingFibreSum (hm : ∀ n, Measurable (F n)) (n : ℕ) :
    Measurable (movingFibreSum E ψ hψ D b F n) :=
  (E.restrictLevel ψ hψ _).measurable_fibreSum _ (hm n)
variable (ν : Measure U) (T : U → U) (hT : MeasurePreserving T ν ν)
lemma movingFibreSum_step
    (h : ∀ᵐ a ∂ν, ∃ e : {z // (a,z) ∈ S} ≃ {z // (T a,z) ∈ S},
      (∀ z, ψ (T a,(e z).val) = D (ψ (a,z.val))) ∧
      (∀ n z, F (n+1) (a,z.val) = F n (T a,(e z).val))) (n : ℕ) :
    movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T := by
  filter_upwards [h] with a ha
  obtain ⟨e,he,hF⟩ := ha
  change (E.restrictLevel ψ hψ _).fibreSum _ a = (E.restrictLevel ψ hψ _).fibreSum _ (T a)
  rw [Function.iterate_succ_apply']
  exact fibreLevelSum_transport E ψ hψ a (T a) e D he _ _ _ (hF n)
include hT in
lemma movingFibreSum_iterate
    (hstep : ∀ n, movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T) (n : ℕ) :
    movingFibreSum E ψ hψ D b F n =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F 0) ∘ T^[n] := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [hstep n,hT.quasiMeasurePreserving.ae_eq_comp ih] with a h1 h2
    exact h1.trans h2
include hT in
lemma movingFibreSum_integral [IsFiniteMeasure ν]
    (hm : ∀ n, Measurable (F n))
    (hstep : ∀ n, movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T) (n : ℕ) :
    ∫ a, movingFibreSum E ψ hψ D b F n a ∂ν =
      ∫ a, movingFibreSum E ψ hψ D b F 0 a ∂ν := by
  rw [integral_congr_ae (movingFibreSum_iterate E ψ hψ D b F ν T hT hstep n)]
  have hmap := integral_map (hT.iterate n).measurable.aemeasurable
    ((measurable_movingFibreSum E ψ hψ D b F hm 0).aestronglyMeasurable (μ := ν.map (T^[n])))
  rw [(hT.iterate n).map_eq] at hmap
  exact hmap.symm
include hT in
lemma movingFibreSum_bound
    (hstep : ∀ n, movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T) (c : ℝ)
    (hb : ∀ᵐ a ∂ν, 0 ≤ movingFibreSum E ψ hψ D b F 0 a ∧
      movingFibreSum E ψ hψ D b F 0 a ≤ c) (n : ℕ) :
    ∀ᵐ a ∂ν, 0 ≤ movingFibreSum E ψ hψ D b F n a ∧ movingFibreSum E ψ hψ D b F n a ≤ c := by
  filter_upwards [movingFibreSum_iterate E ψ hψ D b F ν T hT hstep n,
    (hT.iterate n).quasiMeasurePreserving.ae hb] with a he ha
  rwa [he]
end
section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]
lemma absoluteCoefficient_transport (F : U → U) (E : Y ≃ᵐ Y)
    (f : Y → ℂ) (q : HilbertCode κ) (hq : q.IsUnimodular)
    (hE : MeasurePreserving E (κ q.base) (κ (F q.base))) :
    absoluteCoefficient κ f (F q.base,HilbertCode.transport F E q) =
      absoluteCoefficient κ (f ∘ E) (q.base,q) := by
  obtain ⟨d,hd,hr⟩ := HilbertCode.transport_representative F E q hq hE
  have ht := HilbertCode.circleRep_ae (HilbertCode.transport F E q)
    (HilbertCode.transport_unimodular F E q)
  have hs := (MeasurePreserving.symm E hE).quasiMeasurePreserving.ae_eq_comp (HilbertCode.circleRep_ae q hq)
  have he : (fun y => (HilbertCode.circleRep (HilbertCode.transport F E q) y : ℂ)) =ᵐ[κ (F q.base)]
      fun y => d * (HilbertCode.circleRep q (E.symm y) : ℂ) := by
    filter_upwards [ht,hr,hs] with y h1 h2 h3
    exact h1.trans (h2.trans (congrArg (d * ·) h3.symm))
  rw [absoluteCoefficient,norm_integral_mul_conj_of_phase _ _ _ d hd he]
  rw [←hE.integral_comp E.measurableEmbedding (fun y => f y * conj (HilbertCode.circleRep q (E.symm y) : ℂ))]
  simp only [E.symm_apply_apply,absoluteCoefficient,Function.comp_apply]
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [retained14 : DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (i : I) (E : BorelFibreEnumeration S)
    (ψ : RawLabel M → LabelOrbitVector) (hψ : Measurable ψ)
    (ht : ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
      ψ (rawLabelTime M (a,q)) = labelShiftSecond (ψ (a,q)))
include hL hm hS ht i in
include retained14 in
lemma raw_moving_sum_step (b : LabelOrbitVector) (f : Arr I M.Y 0 → ℂ) (n : ℕ) :
    movingFibreSum E ψ hψ labelShiftSecond.toEquiv b
      (fun n => absoluteCoefficient (M.ownKernel 0) (f ∘ (amap M.timeY 0)^[n])) (n+1) =ᵐ[M.parameterLaw 0]
      (movingFibreSum E ψ hψ labelShiftSecond.toEquiv b
        (fun n => absoluteCoefficient (M.ownKernel 0) (f ∘ (amap M.timeY 0)^[n])) n) ∘ amap M.timeU 0 := by
  let _ := retained14
  apply movingFibreSum_step
  filter_upwards [localGraph_time_equiv M Λ i hL hm S hS,
    localGraph_code_properties M Λ i S hS, M.ownKernel_time_preserving 0,ht] with a he hq htime ht
  obtain ⟨e,he⟩ := he
  refine ⟨e,?_,?_⟩
  · intro q
    rw [he]
    exact ht q q.property
  · intro n q
    rw [he]
    obtain ⟨hb,_,hu⟩ := hq q q.property
    have H := absoluteCoefficient_transport (M.ownKernel 0) (amap M.timeU 0)
      (amapEquiv M.timeY 0) (f ∘ (amap M.timeY 0)^[n]) q.val hu (by rw [hb]; exact htime)
    rw [hb] at H
    rw [H]
    congr 1
end ArrayObjects.Object.Rolled
section
open MeasureTheory Set
variable {U Z C H : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {S : Set (U × Z)} (E : BorelFibreEnumeration S)
    (ψ : U × Z → C) (hψ : Measurable ψ) (D : C ≃ C)
    (τ : H → C) (G : H ≃ H)
    (hG : ∀ h, τ (G h) = D.symm (τ h))
include hG in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
lemma block_iterate (n : ℕ) (l : H) :
    τ ((G^[n]) l) = (D.symm^[n]) (τ l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hG,ih,Function.iterate_succ_apply']
def movingBlockCodeEquiv (a : U) (e : H ≃ {z // (a,z) ∈ S})
    (he : ∀ l, ψ (a,(e l).val) = τ l) (b : C) (n : ℕ) :
    {l // τ l = b} ≃ {z // (a,z) ∈ S ∧ ψ (a,z) = (D.symm^[n]) b} :=
  (Equiv.subtypeEquiv (p := fun l => τ l = b)
    (q := fun z : {z // (a,z) ∈ S} => ψ (a,z.val) = (D.symm^[n]) b) ((G^n).trans e) (by
    intro l
    change τ l = b ↔ ψ (a,(e ((G^n) l)).val) = (D.symm^[n]) b
    rw [he,Equiv.Perm.coe_pow,block_iterate D τ G hG]
    exact (Function.Injective.iterate D.symm.injective n).eq_iff.symm)).trans
      { toFun := fun z => ⟨z.val.val,z.val.property,z.property⟩
        invFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
include hG in
lemma movingBlock_sum (a : U) (e : H ≃ {z // (a,z) ∈ S})
    (he : ∀ l, ψ (a,(e l).val) = τ l) (b : C)
    (hb : {l | τ l = b}.Finite) (n : ℕ) (F : U × Z → ℝ) :
    (E.restrictLevel ψ hψ ((D.symm^[n]) b)).fibreSum F a =
      ∑ l ∈ hb.toFinset, F (a,(e ((G^[n]) l)).val) := by
  classical
  let : Fintype {l : H // τ l = b} := hb.fintype
  rw [(E.restrictLevel ψ hψ _).fibreSum_eq_sum_equiv a
    (movingBlockCodeEquiv ψ D τ G hG a e he b n) F]
  change (∑ k : {l : H // τ l = b}, F (a,(e ((G^[n]) k.val)).val)) = _
  exact (Finset.sum_subtype hb.toFinset (fun l => hb.mem_toFinset (a := l))
    (fun l => F (a,(e ((G^[n]) l)).val))).symm
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Y I : Type*} [MeasurableSpace Y] [Fintype I] [DecidableEq I]
lemma exactCircleTuples_mean_zero (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ] (ν : I → Measure Y)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (ν i))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ)
    (f : I → MeasurableCircle Y) (hf : f ∈ exactCircleTuples μ)
    (i : I) (hi : projectiveCircle (ν i) (f i) (measurableCircle_measurable Y (f i)) ≠ 1) :
    ∫ y, (f i y : ℂ) ∂ν i = 0 := by
  have hfm (j : I) : Measurable (fun y : Y => (f j y : ℂ)) :=
    measurable_subtype_coe.comp (measurableCircle_measurable Y (f j))
  have hpm (j : I) : Measurable (fun y : I → Y => (f j (y j) : ℂ)) :=
    (hfm j).comp (measurable_pi_apply j)
  have hpn (j : I) : ∀ᵐ y ∂μ, ‖(f j (y j) : ℂ)‖ = 1 :=
    Filter.Eventually.of_forall fun _ => Circle.norm_coe _
  have hpi (j : I) : iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => (f t (y t) : ℂ)) μ :=
    (hind j).comp (fun t y => (f t y : ℂ)) (fun t => hfm t)
  obtain ⟨c,hc⟩ := hf
  have hc' : ∀ᵐ y ∂μ, ∏ j, (f j (y j) : ℂ) = (c : ℂ) := by
    filter_upwards [hc] with y hy
    exact (map_prod Circle.coeHom _ _).symm.trans (congrArg (fun a : Circle => (a : ℂ)) hy)
  have hx := exact_tuple_dichotomy hk (fun j (y : I → Y) => (f j (y j) : ℂ))
    (fun j => (hpm j).aestronglyMeasurable) hpn hpi (c : ℂ) (Circle.norm_coe c) hc'
  rcases hx with hz | he
  · rw [←(hm i).map_eq,integral_map (hm i).aemeasurable (hfm i).aestronglyMeasurable]
    exact hz i
  · exfalso
    apply hi
    let a : Circle := ⟨∫ y, (f i (y i) : ℂ) ∂μ,mem_sphere_zero_iff_norm.mpr (he i).2⟩
    have hj : ∀ᵐ y ∂μ, f i (y i) = a :=
      (he i).1.mono fun _ h => Circle.coe_injective h
    have hj' : (f i : Y → Circle) =ᵐ[ν i] fun _ => a := by
      rw [←(hm i).map_eq]
      apply (ae_map_iff (hm i).measurable.aemeasurable
        (measurableSet_eq_fun (measurableCircle_measurable Y (f i)) measurable_const)).mpr
      exact hj
    rw [←projectiveCircle_one (ν i),projectiveCircle_eq_iff]
    exact ⟨a,by simpa only [mul_one] using hj'⟩
lemma exactProjectiveSlot_mean_zero (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ] (ν : I → Measure Y)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (ν i))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ) (i : I)
    (g : ProjectiveCircle (ν i)) (hg : g ∈ (exactProjectiveSlot μ ν i).range) (hne : g ≠ 1) :
    ∫ y, projectiveCharacter (ν i) g y ∂ν i = 0 := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨f,hf,hfa⟩ := a.property
  have hfi : projectiveCircle (ν i) (f i) (measurableCircle_measurable Y (f i)) = g := by
    change tupleProjectivize ν f i = g
    rw [hfa]
    exact ha
  have hz := exactCircleTuples_mean_zero hk μ ν hm hind f hf i (fun h => hne (hfi.symm.trans h))
  have he : projectiveCircle (ν i) (projectiveRep (ν i) g) (measurableCircle_measurable Y _) =
      projectiveCircle (ν i) (f i) (measurableCircle_measurable Y _) :=
    (projectiveRep_class (ν i) g).trans hfi.symm
  obtain ⟨c,hc⟩ := (projectiveCircle_eq_iff (ν i) _ _ _ _).mp he
  have hc' : projectiveCharacter (ν i) g =ᵐ[ν i] fun y => (c : ℂ) * (f i y : ℂ) :=
    hc.mono fun _ h => congrArg (fun c : Circle => (c : ℂ)) h
  rw [integral_congr_ae hc',integral_const_mul,hz,mul_zero]
end
section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (S : Set (U × HilbertCode κ))
lemma localProjectiveCharacters (hk : 3 ≤ Fintype.card I) (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    ProjectiveCharacters (κ (u p i))
      (fun g : Additive (localProjectiveGroup κ S (u p i)) =>
        projectiveCharacter (κ (u p i)) g.toMul.val) := by
  apply projectiveCharacters_of_zero_mean
  intro g hg
  apply exactProjectiveSlot_mean_zero hk (Λ p) (fun j => κ (u p j)) hm hind i g.val
  · rw [←localProjectiveGroup_eq κ Λ u S p i hm hS]
    exact g.property
  · intro he
    apply hg
    exact Subtype.ext he
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
include hk hm hind hS in
lemma localGraph_projectiveCharacters (i : I) :
    ∀ᵐ a ∂M.parameterLaw 0, ProjectiveCharacters (M.ownKernel 0 a)
      (fun g : Additive (localProjectiveGroup (M.ownKernel 0) S a) =>
        projectiveCharacter (M.ownKernel 0 a) g.toMul.val) := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1, ProjectiveCharacters (M.ownKernel 0 (tupleParameter M p i))
      (fun g : Additive (localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p i)) =>
        projectiveCharacter (M.ownKernel 0 (tupleParameter M p i)) g.toMul.val) := by
    filter_upwards [hS] with p hp
    exact localProjectiveCharacters (M.ownKernel 0) Λ (tupleParameter M) S hk p i (hm p) (hind p) (hp i)
  have hd := ae_map_descent (P := fun a => ProjectiveCharacters (M.ownKernel 0 a)
    (fun g : Additive (localProjectiveGroup (M.ownKernel 0) S a) =>
      projectiveCharacter (M.ownKernel 0 a) g.toMul.val))
    (M.parameterLaw 1) (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd
end ArrayObjects.Object.Rolled
namespace ProjectiveCharacters
open MeasureTheory
variable {Y L K : Type*} [MeasurableSpace Y] [AddCommGroup L] [AddCommGroup K]
    {η : Measure Y} {χ : L → Y → ℂ}
lemma reindex (hχ : ProjectiveCharacters η χ) (e : K ≃+ L) :
    ProjectiveCharacters η (fun k => χ (e k)) where
  measurable k := hχ.measurable _
  modulus k := hχ.modulus _
  zero := by simpa only [map_zero] using hχ.zero
  mul k l := by simpa only [map_add] using hχ.mul (e k) (e l)
  mean k hk := hχ.mean (e k) (by intro h; exact hk (e.injective (h.trans (map_zero e).symm)))
end ProjectiveCharacters
end Rokhlin
end
end OAI

section Leaf3Adapter
open MeasureTheory ProbabilityTheory Filter Set Fintype
open scoped BigOperators Topology ComplexConjugate
open OAI.Rokhlin OAI.Rokhlin.ArrayObjects
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp

private lemma prob_subsingleton_eq {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha
    rw [hs, measure_univ, measure_univ]

theorem OMA.solution : OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro I _ _ hk F A m l s c π Y U _ _ _ _ _ _ R Q p μ _ ν w X hp hpQ hμR hμc hμp hcond hpar hTrans i f hf hb hnot
  let Z : StandardSpace.{0} := ⟨PUnit, inferInstance, inferInstance, inferInstance⟩
  let YS : StandardSpace.{0} := ⟨Y, inferInstance, inferInstance, inferInstance⟩
  let US : StandardSpace.{0} := ⟨U, inferInstance, inferInstance, inferInstance⟩
  let base : InitialLaws I Z (MeasurableEquiv.refl Z) := {
    law := fun n => Measure.dirac (fun _ => PUnit.unit)
    probability := fun _ => inferInstance
    invariant := fun n => ⟨measurable_amap measurable_id n, by
      let _ : IsProbabilityMeasure ((Measure.dirac (fun _ : Index I n => PUnit.unit)).map (amap (MeasurableEquiv.refl Z) n)) :=
        Measure.isProbabilityMeasure_map (measurable_amap measurable_id n).aemeasurable
      exact prob_subsingleton_eq _ _⟩
    consistent := fun n a j => by
      let _ : IsProbabilityMeasure ((Measure.dirac (fun _ : Index I (n + 1) => PUnit.unit)).map (plane n a j)) :=
        Measure.isProbabilityMeasure_map (measurable_plane n a j).aemeasurable
      exact prob_subsingleton_eq _ _
    proper := fun n J _ => by
      let _ : IsProbabilityMeasure ((Measure.dirac (fun _ : Index I (n + 1) => PUnit.unit)).map (planes n J)) :=
        Measure.isProbabilityMeasure_map (measurable_planes n J).aemeasurable
      exact prob_subsingleton_eq _ _
  }
  let M : Object I base := {
    Y := YS
    U := US
    timeY := R
    timeU := Q
    x := fun _ => PUnit.unit
    par := p
    measurable_x := measurable_const
    measurable_par := hp
    time_x := rfl
    time_par := hpQ
    law := μ
    probability := inferInstance
    invariant := fun n => ⟨measurable_amap R.measurable n, hμR n⟩
    over_base := fun n => by
      let _ : IsProbabilityMeasure ((μ n).map (amap (fun _ : YS => PUnit.unit) n)) :=
        Measure.isProbabilityMeasure_map (measurable_amap measurable_const n).aemeasurable
      exact prob_subsingleton_eq _ _
    consistent := hμc
    proper := fun n J hJ => hμp n J (Finset.ssubset_univ_iff.mpr hJ)
    conditional := fun n J hJ => hcond n 0 J (Finset.ssubset_univ_iff.mpr hJ)
    local_independent := by
      let _ : IsProbabilityMeasure ((μ 0).map (zeroEquiv I YS)) :=
        Measure.isProbabilityMeasure_map (zeroEquiv I YS).measurable.aemeasurable
      exact (indepFun_const_right p PUnit.unit).symm
  }
  have hM : M.IsSaturated := by
    refine ⟨?_, ?_, ?_⟩
    · intro n J hJ
      exact hcond (n + 1) 1 J (Finset.ssubset_univ_iff.mpr hJ)
    · intro a J hJ
      exact hpar a J (Finset.ssubset_univ_iff.mpr hJ)
    · intro a j g hgm hgn hgq
      exact hTrans a j g hgm hgn hgq
  obtain ⟨Λ, hΛ, hL, hm, hind⟩ := Object.Rolled.raw_good_tuple_kernel M (by omega)
  let _ := hΛ
  obtain ⟨S, hSm, hSb, hSs, hS⟩ := Object.Rolled.exists_commonLocalLineGraph M hM hk Λ hL hm hind
  obtain ⟨E⟩ := separated_family_enumeration (M.ownKernel 0) S hSm (fun u q hq => (hSb u q hq).1) hSs
  obtain ⟨Eπ⟩ := exactCode_enumeration (M.ownKernel 0) Λ (Object.Rolled.tupleParameter M)
    (Object.Rolled.measurable_tupleParameter M) hk hm hind
  obtain ⟨Eσ⟩ := exactSquare_enumeration (M.ownKernel 0) Λ (Object.Rolled.tupleParameter M)
    (fun e a => plane 1 0 a e) (fun e s => plane 1 (Fin.last 1) s e)
    (Object.Rolled.measurable_tupleParameter M) (measurable_pi_iff.mpr fun _ => measurable_plane _ _ _)
    (measurable_pi_iff.mpr fun _ => measurable_plane _ _ _) hk hm hind
  have hNontriv : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht_ne⟩ := exists_ne i
  obtain ⟨ψ, a₀, hψ, hBc, _, _, hfinite, hJ, ⟨G₀, hG₀⟩, _, hcover, ht⟩ :=
    Object.Rolled.exists_raw_finite_blocks M Λ hM hk hL hm hind S hS E Eπ Eσ i t ht_ne.symm
  have he := Object.Rolled.localGraph_group_equiv M Λ hm S hS i
  have hfin : ∀ b ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ, ∃ N : ℕ,
      ∀ᵐ a ∂M.parameterLaw 0,
      ∃ h : {q | (a, q) ∈ S ∧ ψ (a, q) = b}.Finite, h.toFinset.card ≤ N := by
    intro b₀ hb₀
    have hB := (hfinite ⟨b₀, hb₀⟩).1
    refine ⟨hB.toFinset.card, ?_⟩
    filter_upwards [he, hJ] with a hea hJa
    obtain ⟨ea, hea⟩ := hea
    obtain ⟨Ja, hJa⟩ := hJa
    exact localBlock_card_le (M.ownKernel 0) S ψ a₀ a b₀ hB Ja hJa ea hea
  have hn_coeff : ¬ ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a, q) ∈ S →
      absoluteCoefficient (M.ownKernel 0) f (a, q) = 0 := by
    intro hz
    have hpa : MeasurePreserving (fun q => Object.Rolled.tupleParameter M q i)
        (M.parameterLaw 1) (M.parameterLaw 0) :=
      ⟨measurable_plane 0 0 i, M.parameterLaw_consistent 0 0 i⟩
    apply hnot
    filter_upwards [hL, hS, hpa.quasiMeasurePreserving.ae hz] with q hLq hSq hzq
    intro h ⟨hhm, hhn, z₀, hz₀, hprod⟩
    let g : I → Arr I M.Y 0 → Circle := fun j z => ⟨h j z, mem_sphere_zero_iff_norm.mpr (hhn j z)⟩
    have hgm (j : I) : Measurable (g j) := (hhm j).subtype_mk
    let c₀ : Circle := ⟨z₀, mem_sphere_zero_iff_norm.mpr hz₀⟩
    have hgprod0 : ∀ᵐ y ∂M.ownKernel 1 q, ∏ j, g j (plane 0 0 j y) = c₀ := by
      filter_upwards [hprod] with y hy
      apply Circle.coe_injective
      exact (map_prod Circle.coeHom (fun j => g j (plane 0 0 j y)) Finset.univ).trans hy
    have hgprod : ∀ᵐ y ∂Λ q, ∏ j, g j (y j) = c₀ := by
      rw [hLq, Object.Rolled.rawTupleKernel, Kernel.map_apply _ (Object.Rolled.measurable_rawTuple M)]
      exact ae_map_descent _ (Object.Rolled.measurable_rawTuple M) hgprod0
    have hzero : ∀ r, (q, r) ∈ Object.Rolled.rawLineGraph M Λ i →
        absoluteCoefficient (M.ownKernel 0) f (Object.Rolled.tupleParameter M q i, r) = 0 := by
      intro r hr
      exact hzq r (by change r ∈ {r | (Object.Rolled.tupleParameter M q i, r) ∈ S}; rw [← hSq i]; exact hr)
    exact Object.Rolled.raw_exact_coefficient_zero M Λ q i (hm q) f hzero g hgm c₀ hgprod
  obtain ⟨b₀, hb₀, hpos⟩ := E.exists_positive_block (M.parameterLaw 0) ψ hψ
    (positiveLevels (E.measure (M.parameterLaw 0)) ψ) hBc
    (absoluteCoefficient (M.ownKernel 0) f)
    (measurable_absoluteCoefficient (M.ownKernel 0) f hf)
    (absoluteCoefficient_nonneg (M.ownKernel 0) f) 1 zero_le_one
    (fun z => absoluteCoefficient_le _ _ 1 z (Filter.Eventually.of_forall hb))
    hcover hfin hn_coeff
  let P : Object.Rolled.PositiveRawBlock M S E f :=
    ⟨ψ, hψ, a₀, b₀, (hfinite ⟨b₀, hb₀⟩).1, G₀, hG₀, hJ, ht, hpos⟩
  let K : Type := Additive (localProjectiveGroup (M.ownKernel 0) S P.a₀)
  let G : K ≃ₗ[ℤ] K := P.G.toAdditive.toIntLinearEquiv
  let τ : K → LabelOrbitVector := fun g => localGroupBlock (M.ownKernel 0) S P.ψ P.a₀ g.toMul
  have hb' : {g : K | τ g = P.b}.Finite := P.finite_block
  let B : Finset K := hb'.toFinset
  let Ff := fun n => absoluteCoefficient (M.ownKernel 0) (f ∘ (amap M.timeY 0)^[n])
  let bsum : ℕ → Arr I M.U 0 → ℝ :=
    movingFibreSum E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b Ff
  have hFm (n : ℕ) : Measurable (Ff n) :=
    measurable_absoluteCoefficient _ _ (hf.comp ((measurable_amap M.timeY.measurable 0).iterate n))
  have hstep (n : ℕ) : bsum (n + 1) =ᵐ[M.parameterLaw 0] (bsum n) ∘ amap M.timeU 0 :=
    Object.Rolled.raw_moving_sum_step M Λ hL hm S hS i E P.ψ P.measurable_ψ P.time_labels P.b f n
  let C : ℝ := P.finite_block.toFinset.card
  have hbound0 : ∀ᵐ a ∂M.parameterLaw 0, 0 ≤ bsum 0 a ∧ bsum 0 a ≤ C := by
    filter_upwards [he, P.identifications] with a ha hJa
    obtain ⟨ea, hea⟩ := ha
    obtain ⟨Ja, hJa⟩ := hJa
    obtain ⟨hfin_a, hcard⟩ := localBlock_card_le (M.ownKernel 0) S P.ψ P.a₀ a P.b P.finite_block Ja hJa ea hea
    constructor
    · exact (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum_nonneg _
        (absoluteCoefficient_nonneg _ _) a
    · have h1 := (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum_le_card_mul
        (Ff 0) 1 a hfin_a (fun q _ => absoluteCoefficient_le _ _ 1 (a, q) (Eventually.of_forall hb))
      exact h1.trans (by simpa only [mul_one] using (Nat.cast_le (α := ℝ)).mpr hcard)
  refine ⟨K, inferInstance, G, B, bsum, C, Nat.cast_nonneg _,
    fun n => (measurable_movingFibreSum E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b Ff hFm n).aestronglyMeasurable,
    movingFibreSum_bound E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b Ff
      (M.parameterLaw 0) (amap M.timeU 0) (M.parameterLaw_invariant 0) hstep C hbound0,
    movingFibreSum_integral E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b Ff
      (M.parameterLaw 0) (amap M.timeU 0) (M.parameterLaw_invariant 0) hFm hstep,
    P.positive, ?_⟩
  filter_upwards [he, P.identifications,
    Object.Rolled.localGraph_projectiveCharacters M Λ hk hm hind S hS i] with a ha hJa hχ₀
  obtain ⟨ea, hea⟩ := ha
  obtain ⟨Ja, hJa⟩ := hJa
  let χ : K → Arr I M.Y 0 → ℂ := fun k => projectiveCharacter (M.ownKernel 0 a) (Ja k.toMul).val
  have hχ : ProjectiveCharacters (M.ownKernel 0 a) χ := hχ₀.reindex Ja.toAdditive
  refine ⟨χ, hχ.measurable, hχ.modulus, hχ.zero, hχ.mul, hχ.mean, ?_⟩
  intro n
  let e' : K ≃ {q // (a, q) ∈ S} :=
    { toFun := fun g => ea.symm (Ja g.toMul)
      invFun := fun q => Additive.ofMul (Ja.symm (ea q))
      left_inv := fun g => by simp
      right_inv := fun q => by simp }
  have he' (g : K) : P.ψ (a, (e' g).val) = τ g := by
    dsimp only [e', Equiv.coe_fn_mk]
    rw [← localGroupBlock_equiv (M.ownKernel 0) S P.ψ a ea hea, ea.apply_symm_apply, hJa]
  have hG' (g : K) : τ (G.toEquiv g) = labelShiftSecond.toEquiv.symm (τ g) := P.block_shift _
  change (E.restrictLevel P.ψ P.measurable_ψ ((labelShiftSecond.toEquiv.symm^[n]) P.b)).fibreSum (Ff n) a = _
  rw [movingBlock_sum E P.ψ P.measurable_ψ labelShiftSecond.toEquiv τ G.toEquiv hG' a e' he' P.b hb' n (Ff n)]
  apply Finset.sum_congr rfl
  intro r _
  dsimp only [Ff]
  rw [absoluteCoefficient_projective]
  have hq : HilbertCode.projective a (e' ((G.toEquiv^[n]) r)).val = (Ja ((G ^ n) r).toMul).val := by
    rw [← hea]
    dsimp only [e', Equiv.coe_fn_mk]
    rw [ea.apply_symm_apply, LinearEquiv.coe_pow]
    rfl
  rw [hq]
  rfl
end Leaf3Adapter
