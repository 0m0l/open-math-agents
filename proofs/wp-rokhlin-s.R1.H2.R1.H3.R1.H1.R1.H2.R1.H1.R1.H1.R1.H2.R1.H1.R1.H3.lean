import OMAReductions.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
/- Parameter-pair indicator forcing of active slot membership along localized array rows.
Adapted from OpenAI, openai/math, 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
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
variable {U : Type*} [MeasurableSpace U]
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
lemma measurable_distance : Measurable (fun p : HilbertCode κ × HilbertCode κ => distance p.1 p.2) := by
  let ξ : Kernel (HilbertCode κ × HilbertCode κ) Y := κ.comap (fun p : HilbertCode κ × HilbertCode κ => p.1.base)
    (measurable_base.comp measurable_fst)
  have hf : StronglyMeasurable (fun p : (HilbertCode κ × HilbertCode κ) × Y =>
      inner ℂ (representative (p.1.1,p.2)-representative (p.1.2,p.2))
        (representative (p.1.1,p.2)-representative (p.1.2,p.2))) := by
    have h₁ : Measurable (fun p : (HilbertCode κ × HilbertCode κ) × Y => representative (p.1.1,p.2)) := (measurable_representative (κ := κ)).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h₂ : Measurable (fun p : (HilbertCode κ × HilbertCode κ) × Y => representative (p.1.2,p.2)) := (measurable_representative (κ := κ)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (h₁.sub h₂).stronglyMeasurable.inner (h₁.sub h₂).stronglyMeasurable
  exact Real.continuous_sqrt.measurable.comp
    (Complex.continuous_re.measurable.comp (hf.integral_kernel_prod_right (κ := ξ) (f := fun p y =>
      inner ℂ (representative (p.1,y)-representative (p.2,y))
        (representative (p.1,y)-representative (p.2,y)))).measurable)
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
open MeasureTheory ProbabilityTheory Set Topology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
abbrev RationalSpanKey := List ((ℚ × ℚ) × ℕ)
def rationalSpanTest (v : ℕ → H) (t : RationalSpanKey) : H :=
  (t.map (fun p => ((p.1.1 : ℂ) + p.1.2 * Complex.I) • v p.2)).sum
lemma rationalSpanTest_append (v : ℕ → H) (s t : RationalSpanKey) :
    rationalSpanTest v (s ++ t) = rationalSpanTest v s + rationalSpanTest v t := by
  simp [rationalSpanTest]
lemma closure_rationalSpanTest (v : ℕ → H) :
    closure (Set.range (rationalSpanTest v)) =
      ((Submodule.span ℂ (Set.range v)).topologicalClosure : Set H) := by
  let S : AddSubmonoid H := {
    carrier := Set.range (rationalSpanTest v)
    zero_mem' := ⟨[],by simp [rationalSpanTest]⟩
    add_mem' := by
      rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
      exact ⟨s ++ t,rationalSpanTest_append v s t⟩ }
  let D := S.topologicalClosure
  have hd : IsClosed (D : Set H) := AddSubmonoid.isClosed_topologicalClosure S
  apply Set.Subset.antisymm
  · apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨t,rfl⟩
    apply Submodule.le_topologicalClosure
    induction t with
    | nil => exact Submodule.zero_mem _
    | cons p t ih =>
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.2,rfl⟩)) ih
  · have hsingle (n : ℕ) (c : ℂ) : c • v n ∈ D := by
      refine rationalComplex_dense.induction_on c
        (hd.preimage (continuous_id.smul continuous_const)) ?_
      intro q
      apply (show (S : Set H) ⊆ D from subset_closure)
      exact ⟨[(q,n)],by simp [rationalSpanTest]⟩
    apply closure_minimal _ hd
    intro w hw
    have h : ∀ c : ℂ, c • w ∈ D := by
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨n,rfl⟩ := hx; exact hsingle n
      | zero => intro c; simp only [smul_zero]; exact D.zero_mem
      | add x y hx hy ihx ihy =>
        intro c
        simpa only [smul_add] using D.add_mem (ihx c) (ihy c)
      | smul a x hx ih => intro c; simpa only [smul_smul] using ih (c*a)
    simpa using h 1
variable {P U Y : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]
  {u : P → U}
def MeasurableSection (v : ∀ p, Lp ℂ 2 (κ (u p))) : Prop :=
  Measurable (fun p => HilbertCode.encode (u p) (v p))
lemma MeasurableSection.zero (hu : Measurable u) :
    MeasurableSection (κ := κ) (u := u) (fun _ => 0) := by
  exact measurable_hilbert_encode u hu _ (fun _ => 0) measurable_const
    (fun _ => Lp.coeFn_zero _ _ _)
lemma MeasurableSection.add {v w : ∀ p, Lp ℂ 2 (κ (u p))}
    (hv : MeasurableSection v) (hw : MeasurableSection w) :
    MeasurableSection (fun p => v p + w p) := by
  have hu : Measurable u := HilbertCode.measurable_base.comp hv
  let f : P × Y → ℂ := fun py => HilbertCode.representative (HilbertCode.encode (u py.1) (v py.1),py.2)
  let g : P × Y → ℂ := fun py => HilbertCode.representative (HilbertCode.encode (u py.1) (w py.1),py.2)
  have hf : Measurable f := HilbertCode.measurable_representative.comp ((hv.comp measurable_fst).prodMk measurable_snd)
  have hg : Measurable g := HilbertCode.measurable_representative.comp ((hw.comp measurable_fst).prodMk measurable_snd)
  refine measurable_hilbert_encode u hu _ (f+g) (hf.add hg) ?_
  intro p
  filter_upwards [Lp.coeFn_add (v p) (w p),
    HilbertCode.representative_eq_decode (HilbertCode.encode (u p) (v p)),
    HilbertCode.representative_eq_decode (HilbertCode.encode (u p) (w p))] with y ha hv hw
  simp only [HilbertCode.decode_encode] at hv hw
  rw [ha]
  change (v p) y + (w p) y = _
  exact congrArg₂ (fun a b : ℂ => a+b) hv.symm hw.symm
lemma MeasurableSection.smul {v : ∀ p, Lp ℂ 2 (κ (u p))}
    (hv : MeasurableSection v) (c : ℂ) : MeasurableSection (fun p => c • v p) := by
  have hu : Measurable u := HilbertCode.measurable_base.comp hv
  let f : P × Y → ℂ := fun py => c * HilbertCode.representative (HilbertCode.encode (u py.1) (v py.1),py.2)
  have hf : Measurable f := measurable_const.mul (HilbertCode.measurable_representative.comp
    ((hv.comp measurable_fst).prodMk measurable_snd))
  refine measurable_hilbert_encode u hu _ f hf ?_
  intro p
  filter_upwards [Lp.coeFn_smul c (v p),
    HilbertCode.representative_eq_decode (HilbertCode.encode (u p) (v p))] with y ha hv
  simp only [HilbertCode.decode_encode] at hv
  rw [ha]
  change c * (v p) y = _
  exact congrArg (c * ·) hv.symm
lemma MeasurableSection.rationalSpanTest (hu : Measurable u)
    {s : ℕ → ∀ p, Lp ℂ 2 (κ (u p))} (hs : ∀ n, MeasurableSection (s n))
    (t : RationalSpanKey) : MeasurableSection (fun p => rationalSpanTest (fun n => s n p) t) := by
  induction t with
  | nil => exact MeasurableSection.zero hu
  | cons p t ih => exact ((hs p.2).smul _).add ih
lemma measurableSet_section_mem_span (hu : Measurable u)
    {s : ℕ → ∀ p, Lp ℂ 2 (κ (u p))} (hs : ∀ n, MeasurableSection (s n))
    {v : ∀ p, Lp ℂ 2 (κ (u p))} (hv : MeasurableSection v) :
    MeasurableSet {p | v p ∈ (Submodule.span ℂ (Set.range (fun n => s n p))).topologicalClosure} := by
  have he (p) : v p ∈ (Submodule.span ℂ (Set.range (fun n => s n p))).topologicalClosure ↔
      ∀ m : ℕ, ∃ t : RationalSpanKey,
        dist (v p) (rationalSpanTest (fun n => s n p) t) < (1 : ℝ) / (m+1) := by
    change v p ∈ ((Submodule.span ℂ (Set.range (fun n => s n p))).topologicalClosure : Set _) ↔ _
    rw [←closure_rationalSpanTest (fun n => s n p)]
    exact Metric.mem_closure_range_iff_nat
  simp_rw [he,Set.ofPred_forall,Set.ofPred_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro t
  have hd := HilbertCode.measurable_distance.comp (hv.prodMk (MeasurableSection.rationalSpanTest hu hs t))
  have hd' : Measurable (fun p => dist (v p) (rationalSpanTest (fun n => s n p) t)) := by
    convert hd using 1
    funext p
    exact (HilbertCode.distance_encode (u p) (v p) (rationalSpanTest (fun n => s n p) t)).symm
  exact measurableSet_lt hd' measurable_const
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
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)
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
  (∀ (a : I) (J : Finset I), J ≠ Finset.univ →
    condDistrib (planes 1 J) (plane 1 0 a) ((M.law 2).map (amap M.par 2))
      =ᵐ[(M.law 1).map (amap M.par 1)]
    fun q => Measure.pi fun j : J =>
      condDistrib (id : Arr I M.U 1 → Arr I M.U 1) (plane 0 0 a) ((M.law 1).map (amap M.par 1))
        (planes 0 J q j)) ∧
  (∀ [DecidableEq I] (a j : I),
    let w1 := condDistrib (id : Arr I M.Y 1 → Arr I M.Y 1) (amap M.par 1) (M.law 1)
    let w0 := condDistrib (id : Arr I M.Y 0 → Arr I M.Y 0) (amap M.par 0) (M.law 0)
    let s0 (i : I) (y : Arr I M.Y 1) (t : ↥(({i} : Finset I)ᶜ)) := plane 0 0 (t : I) y
    let S (i : I) (η : Measure (Arr I M.Y 0)) (q : Arr I M.U 1) : Submodule ℂ (Lp ℂ 2 η) :=
      ⨆ h : MeasurePreserving (plane 0 0 i) (w1 q) η,
        ((lpMeas ℂ ℂ (MeasurableSpace.comap (s0 i) inferInstance) 2 (w1 q)).map
          (Lp.compMeasurePreservingₗᵢ ℂ _ h).toContinuousLinearMap.adjoint.toLinearMap).topologicalClosure
    ∀ᵐ e ∂(M.law 2).map (amap M.par 2), ∀ (h : I → Arr I M.Y 0 → ℂ),
      ((∀ i, Measurable (h i)) ∧ (∀ i z, ‖h i z‖ = 1) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ y ∂w1 (plane 1 0 a e), ∏ i, h i (plane 0 0 i y) = z) →
      (∀ v : Lp ℂ 2 (w0 (plane 0 0 j (plane 1 0 a e))),
        (v : Arr I M.Y 0 → ℂ) =ᵐ[w0 (plane 0 0 j (plane 1 0 a e))] h j →
        v ∈ (S a (w0 (plane 0 0 j (plane 1 0 a e))) (plane 1 1 j e))ᗮ ∨
        v ∈ S a (w0 (plane 0 0 j (plane 1 0 a e))) (plane 1 1 j e)) ∧
      ∀ t ≠ j, ∀ (v₁ : Lp ℂ 2 (w0 (plane 0 0 j (plane 1 0 a e))))
        (v₂ : Lp ℂ 2 (w0 (plane 0 0 t (plane 1 0 a e)))),
        (v₁ : Arr I M.Y 0 → ℂ) =ᵐ[w0 (plane 0 0 j (plane 1 0 a e))] h j →
        (v₂ : Arr I M.Y 0 → ℂ) =ᵐ[w0 (plane 0 0 t (plane 1 0 a e))] h t →
        (v₁ ∈ S a (w0 (plane 0 0 j (plane 1 0 a e))) (plane 1 1 j e) ↔
         v₂ ∈ S a (w0 (plane 0 0 t (plane 1 0 a e))) (plane 1 1 t e)))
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
abbrev OldData (n : ℕ) (j : I) :=
  Arr I M.U (n + 1) × (Outside j → Arr I M.Y n)
end Object.Rolled
end ArrayObjects
namespace ArrayObjects.Object.Rolled
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev ParentOutside (R : Finset I) (n : ℕ) (j : I) :=
  Arr I M.U (n + 2) × (Outside j → R → Arr I M.Y n)
abbrev ScreenData (R : Finset I) (n : ℕ) (j : I) :=
  ParentOutside M R n j × (R → Arr I M.Y n)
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
  exact hM.1 a J hJ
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
lemma pull_adjoint_pull (hx : MeasurePreserving x μ ν) :
    (pull hx).adjoint ∘L pull hx = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (pull hx)).mp
  intro g
  exact Lp.norm_compMeasurePreserving g hx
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
lemma operator_ae_eq_condExp [IsFiniteMeasure μ]
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ) (h : Lp ℂ 2 ρ) :
    (fun ω => operator hx hy h (x ω)) =ᵐ[μ]
      μ[(fun ω => h (y ω)) | MeasurableSpace.comap x inferInstance] := by
  have hp := pull_adjoint_projection hx (pull hy h)
  have hc := (Lp.memLp (pull hy h)).condExpL2_ae_eq_condExp (𝕜 := ℂ) hx.measurable.comap_le
  rw [Lp.toLp_coeFn, ← hp] at hc
  exact (Lp.coeFn_compMeasurePreserving (operator hx hy h) hx).symm.trans
    (hc.trans (condExp_congr_ae (Lp.coeFn_compMeasurePreserving h hy)))
end
section
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure X} {ρ : Measure Y}
  {τ : Measure Z} {x : Ω → X} {y : Ω → Y} {z : X → Z}
lemma condExp_of_kernel (hx : Measurable x) {κ : Kernel X Y} [IsMarkovKernel κ]
    (h : HasCondDistrib y x κ μ) (g : Y → ℂ) (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω => g (y ω)) μ) :
    μ[(fun ω => g (y ω)) | MeasurableSpace.comap x inferInstance] =ᵐ[μ]
      (fun ω => ∫ v, g v ∂κ (x ω)) := by
  have he : condDistrib y x μ =ᵐ[μ.map x] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd x h.aemeasurable_snd h.map_eq
  have he' := ae_of_ae_map hx.aemeasurable he
  filter_upwards [condExp_ae_eq_integral_condDistrib hx h.aemeasurable_snd hg hgi, he']
    with ω hω heω
  exact hω.trans (by rw [heω])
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
section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
section EssentialKernel
variable {X E H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
def essentialKernel (μ : Measure X) (A : X → E →L[ℂ] H) : Submodule ℂ E where
  carrier := {v | ∀ᵐ x ∂μ, A x v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∀ᵐ x ∂μ, A x (v + w) = 0
    change ∀ᵐ x ∂μ, A x v = 0 at hv
    change ∀ᵐ x ∂μ, A x w = 0 at hw
    filter_upwards [hv, hw] with x hx hy
    simp [map_add, hx, hy]
  smul_mem' := by
    intro c v hv
    change ∀ᵐ x ∂μ, A x (c • v) = 0
    change ∀ᵐ x ∂μ, A x v = 0 at hv
    filter_upwards [hv] with x hx
    simp [hx]
theorem essentialKernel.ae_annihilate [SecondCountableTopology E]
    (μ : Measure X) (A : X → E →L[ℂ] H) :
    ∀ᵐ x ∂μ, ∀ v : essentialKernel μ A, A x v = 0 := by
  let K := essentialKernel μ A
  have h (n : ℕ) : ∀ᵐ x ∂μ, A x (TopologicalSpace.denseSeq K n) = 0 :=
    (TopologicalSpace.denseSeq K n).property
  filter_upwards [ae_all_iff.mpr h] with x hx
  have hh : (fun v : K => A x v) = (fun _ : K => (0 : H)) := by
    apply (TopologicalSpace.denseRange_denseSeq K).equalizer
      ((A x).continuous.comp continuous_subtype_val) continuous_const
    funext n
    exact hx n
  intro v
  exact congrFun hh v
end EssentialKernel
section EssentialRange
variable {X E H J : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
noncomputable def essentialRange (μ : Measure X) (F : X → E →L[ℂ] H) : Submodule ℂ H :=
  (essentialKernel μ (fun x => (F x).adjoint))ᗮ
lemma essentialRange.ae_range_le [SecondCountableTopology H]
    (μ : Measure X) (F : X → E →L[ℂ] H) :
    ∀ᵐ x ∂μ, LinearMap.range (F x).toLinearMap ≤ essentialRange μ F := by
  filter_upwards [essentialKernel.ae_annihilate μ (fun x => (F x).adjoint)] with x hx
  rintro v ⟨w, rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  change inner ℂ z (F x w) = 0
  rw [← adjoint_inner_left, hx ⟨z, hz⟩, inner_zero_left]
end EssentialRange
variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end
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
section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
variable {P H : Type*} [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]
omit [SecondCountableTopology H] in
lemma essential_projection_not_ae_zero (μ : Measure P)
    (V : P → Submodule ℂ H) [∀ p, (V p).HasOrthogonalProjection]
    (v : H) (hv : v ∈ essentialRange μ (fun p => (V p).starProjection)) (hne : v ≠ 0) :
    ¬ ∀ᵐ p ∂μ, (V p).starProjection v = 0 := by
  intro hz
  have hk : v ∈ essentialKernel μ (fun p => (V p).starProjection.adjoint) := by
    change ∀ᵐ p ∂μ, (V p).starProjection.adjoint v = 0
    simpa only [(isSelfAdjoint_starProjection _).adjoint_eq] using hz
  exact hne ((inner_self_eq_zero (𝕜 := ℂ)).mp ((Submodule.mem_orthogonal _ _).mp hv v hk))
lemma active_projection_not_ae_zero (μ : Measure P)
    (V : P → Submodule ℂ H) [∀ p, (V p).HasOrthogonalProjection] :
    ∀ᵐ p ∂μ, ∀ v ∈ V p, v ≠ 0 → ¬ ∀ᵐ q ∂μ, (V q).starProjection v = 0 := by
  filter_upwards [essentialRange.ae_range_le μ (fun p => (V p).starProjection)] with p hp
  intro v hv hne
  exact essential_projection_not_ae_zero μ V v
    (hp ⟨v,(V p).starProjection_eq_self_iff.mpr hv⟩) hne
end
namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u
variable {I : Type u} [Fintype I] [retained10 : DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev Cell (i : I) := ({i} : Finset I) → ({i} : Finset I) → Arr I M.Y 0
abbrev slotRest (i : I) (y : Arr I M.Y 1) : ↥(({i} : Finset I)ᶜ) → Arr I M.Y 0 :=
  fun j => plane 0 0 j y
lemma measurable_slotRest (i : I) : Measurable (slotRest M i) := by
  exact measurable_pi_iff.mpr fun _ => measurable_plane _ _ _
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory Set
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
abbrev tupleParameter (p : Arr I M.U 1) : I → Arr I M.U 0 := fun j => plane 0 0 j p
end ArrayObjects.Object.Rolled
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
def rawSlotActive (i : I) (ν : Measure (Arr I M.Y 0)) (p : Arr I M.U 1) : Submodule ℂ (Lp ℂ 2 ν) := by
  classical
  exact if h : MeasurePreserving (plane 0 0 i) (M.ownKernel 1 p) ν then
    (LinearMap.range (JoiningOperator.operator h
      (MeasurePreserving.mk (measurable_slotRest M i) rfl)).toLinearMap).topologicalClosure
  else ⊥
lemma rawSlotActive_eq (i : I) (ν : Measure (Arr I M.Y 0)) (p : Arr I M.U 1)
    (h : MeasurePreserving (plane 0 0 i) (M.ownKernel 1 p) ν) :
    rawSlotActive M i ν p = (LinearMap.range (JoiningOperator.operator h
      (MeasurePreserving.mk (measurable_slotRest M i) rfl)).toLinearMap).topologicalClosure := by
  rw [rawSlotActive,dif_pos h]
lemma rawSlotActive_closed (i : I) (ν : Measure (Arr I M.Y 0)) (p : Arr I M.U 1) :
    IsClosed (rawSlotActive M i ν p : Set (Lp ℂ 2 ν)) := by
  unfold rawSlotActive
  split
  · exact Submodule.isClosed_topologicalClosure _
  · exact isClosed_singleton
instance (i : I) (ν : Measure (Arr I M.Y 0)) (p : Arr I M.U 1) :
    CompleteSpace (rawSlotActive M i ν p) := (rawSlotActive_closed M i ν p).completeSpace_coe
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
lemma prod_complement (i : I) (g : I → Circle) :
    (∏ j, g j) = g i * ∏ j : ↥(({i} : Finset I)ᶜ), g j := by
  rw [Fintype.prod_eq_mul_prod_compl i g,Finset.prod_coe_sort]
lemma prod_equation_solve (i : I) (g : I → Circle) (c : Circle) (h : ∏ j, g j = c) :
    g i = c * ∏ j : ↥(({i} : Finset I)ᶜ), (g j)⁻¹ := by
  rw [Finset.prod_inv_distrib,←h,prod_complement i,mul_assoc,mul_inv_cancel,mul_one]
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
private lemma slotSub_eq_rawSlotActive_aux (i : I) (η : Measure (Arr I M.Y 0)) (q : Arr I M.U 1) :
    (⨆ h : MeasurePreserving (plane 0 0 i) (condDistrib (id : Arr I M.Y 1 → Arr I M.Y 1) (amap M.par 1) (M.law 1) q) η,
      ((lpMeas ℂ ℂ (MeasurableSpace.comap (fun (y : Arr I M.Y 1) (t : ↥(({i} : Finset I)ᶜ)) => plane 0 0 (t : I) y) inferInstance) 2
        (condDistrib (id : Arr I M.Y 1 → Arr I M.Y 1) (amap M.par 1) (M.law 1) q)).map
        (Lp.compMeasurePreservingₗᵢ ℂ _ h).toContinuousLinearMap.adjoint.toLinearMap).topologicalClosure) =
    rawSlotActive M i η q := by
  classical
  let F : MeasurePreserving (plane 0 0 i) (M.ownKernel 1 q) η → Submodule ℂ (Lp ℂ 2 η) :=
    fun h => ((lpMeas ℂ ℂ (MeasurableSpace.comap (slotRest M i) inferInstance) 2 (M.ownKernel 1 q)).map
      (Lp.compMeasurePreservingₗᵢ ℂ _ h).toContinuousLinearMap.adjoint.toLinearMap).topologicalClosure
  change (⨆ h, F h) = rawSlotActive M i η q
  by_cases h₁ : MeasurePreserving (plane 0 0 i) (M.ownKernel 1 q) η
  · have hsup : (⨆ h, F h) = F h₁ :=
      le_antisymm (iSup_le fun h => Subsingleton.elim h h₁ ▸ le_rfl) (le_iSup F h₁)
    rw [hsup, rawSlotActive_eq M i η q h₁]
    dsimp only [F]
    congr 1
    let h₂ : MeasurePreserving (slotRest M i) (M.ownKernel 1 q) ((M.ownKernel 1 q).map (slotRest M i)) :=
      MeasurePreserving.mk (measurable_slotRest M i) rfl
    rw [← JoiningOperator.pull_range h₂]
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
  · have hsup : (⨆ h, F h) = ⊥ := iSup_eq_bot.mpr fun h => (h₁ h).elim
    rw [hsup]
    unfold rawSlotActive
    split_ifs with h'
    · exact (h₁ h').elim
    · rfl
lemma raw_row_membership_transfer (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (a j t : I) (hjt : j ≠ t) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ (f : I → Arr I M.Y 0 → Circle)
      (hf : ∀ i, Measurable (f i)) (c : Circle),
      (∀ᵐ y ∂M.ownKernel 1 (plane 1 0 a e), ∏ i, f i (plane 0 0 i y) = c) →
      (circleLp (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (f j) (hf j) ∈
        rawSlotActive M a (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (plane 1 (Fin.last 1) j e) ↔
      circleLp (M.ownKernel 0 (plane 0 0 t (plane 1 0 a e))) (f t) (hf t) ∈
        rawSlotActive M a (M.ownKernel 0 (plane 0 0 t (plane 1 0 a e))) (plane 1 (Fin.last 1) t e)) := by
  let _ := hk
  filter_upwards [hM.2 a j] with e he f hf c hprod
  let h : I → Arr I M.Y 0 → ℂ := fun i z => (f i z : ℂ)
  have hX : (∀ i, Measurable (h i)) ∧ (∀ i z, ‖h i z‖ = 1) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ y ∂M.ownKernel 1 (plane 1 0 a e), ∏ i, h i (plane 0 0 i y) = z := by
    refine ⟨fun i => measurable_subtype_coe.comp (hf i), fun i z => Circle.norm_coe _,
      (c : ℂ), Circle.norm_coe c, ?_⟩
    filter_upwards [hprod] with y hy
    exact (map_prod Circle.coeHom (fun i => f i (plane 0 0 i y)) Finset.univ).symm.trans
      (congrArg (fun w : Circle => (w : ℂ)) hy)
  have htr := (he h hX).2 t hjt.symm
    (circleLp (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (f j) (hf j))
    (circleLp (M.ownKernel 0 (plane 0 0 t (plane 1 0 a e))) (f t) (hf t))
    (circleLp_coe _ (f j) (hf j)) (circleLp_coe _ (f t) (hf t))
  rwa [slotSub_eq_rawSlotActive_aux M a _ _, slotSub_eq_rawSlotActive_aux M a _ _] at htr
end ArrayObjects.Object.Rolled
end
namespace JoiningOperator
open MeasureTheory
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure X} {ρ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {x : Ω → X} {y : Ω → Y}
lemma circleLp_operator (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (f : X → Circle) (g : Y → Circle) (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ ω ∂μ, f (x ω) = g (y ω)) :
    operator hx hy (circleLp ρ g hg) = circleLp ν f hf := by
  have hp : pull hx (circleLp ν f hf) = pull hy (circleLp ρ g hg) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (circleLp ν f hf) hx,
      Lp.coeFn_compMeasurePreserving (circleLp ρ g hg) hy,
      hx.quasiMeasurePreserving.ae (circleLp_coe ν f hf),
      hy.quasiMeasurePreserving.ae (circleLp_coe ρ g hg),he] with ω h1 h2 h3 h4 h5
    exact (h1.trans h3).trans ((congrArg ((↑) : Circle → ℂ) h5).trans (h2.trans h4).symm)
  change (pull hx).adjoint (pull hy (circleLp ρ g hg)) = _
  rw [←hp]
  exact congrArg (fun A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => A (circleLp ν f hf)) (pull_adjoint_pull hx)
end JoiningOperator
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace ArrayObjects.Object.Rolled
section
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
lemma raw_tuple_active (i : I) (p : Arr I M.U 1) (ν : Measure (Arr I M.Y 0)) [IsFiniteMeasure ν]
    (hm : MeasurePreserving (plane 0 0 i) (M.ownKernel 1 p) ν)
    (f : I → Arr I M.Y 0 → Circle) (hf : ∀ i, Measurable (f i)) (c : Circle)
    (he : ∀ᵐ y ∂M.ownKernel 1 p, ∏ j, f j (plane 0 0 j y) = c) :
    circleLp ν (f i) (hf i) ∈ rawSlotActive M i ν p := by
  rw [rawSlotActive_eq M i ν p hm]
  apply Submodule.le_topologicalClosure
  let g : (↥(({i} : Finset I)ᶜ) → Arr I M.Y 0) → Circle :=
    fun z => c * ∏ j : ↥(({i} : Finset I)ᶜ), (f j (z j))⁻¹
  have hg : Measurable g := measurable_const.mul (Finset.measurable_prod _ fun j _ =>
    ((hf j).comp (measurable_pi_apply j)).inv)
  refine ⟨circleLp ((M.ownKernel 1 p).map (slotRest M i)) g hg,?_⟩
  apply JoiningOperator.circleLp_operator hm (MeasurePreserving.mk (measurable_slotRest M i) rfl)
    (f i) g (hf i) hg
  exact he.mono fun y hy => prod_equation_solve i (fun j => f j (plane 0 0 j y)) c hy
lemma raw_row_line_projection (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I) (a j : I) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ (f : I → Arr I M.Y 0 → Circle)
      (hf : ∀ i, Measurable (f i)) (c : Circle),
      (∀ᵐ y ∂M.ownKernel 1 (plane 1 0 a e), ∏ i, f i (plane 0 0 i y) = c) →
      let ν := M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))
      let v := circleLp ν (f j) (hf j)
      (rawSlotActive M a ν (plane 1 (Fin.last 1) j e)).starProjection v = 0 ∨
      (rawSlotActive M a ν (plane 1 (Fin.last 1) j e)).starProjection v = v := by
  let _ := hk
  filter_upwards [hM.2 a j] with e he f hf c hprod
  let h : I → Arr I M.Y 0 → ℂ := fun i z => (f i z : ℂ)
  have hX : (∀ i, Measurable (h i)) ∧ (∀ i z, ‖h i z‖ = 1) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ᵐ y ∂M.ownKernel 1 (plane 1 0 a e), ∏ i, h i (plane 0 0 i y) = z := by
    refine ⟨fun i => measurable_subtype_coe.comp (hf i), fun i z => Circle.norm_coe _,
      (c : ℂ), Circle.norm_coe c, ?_⟩
    filter_upwards [hprod] with y hy
    exact (map_prod Circle.coeHom (fun i => f i (plane 0 0 i y)) Finset.univ).symm.trans
      (congrArg (fun w : Circle => (w : ℂ)) hy)
  have hbin := (he h hX).1
    (circleLp (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (f j) (hf j))
    (circleLp_coe _ (f j) (hf j))
  rw [slotSub_eq_rawSlotActive_aux M a _ _] at hbin
  rcases hbin with h0 | h1
  · exact Or.inl ((rawSlotActive M a (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e)))
      (plane 1 (Fin.last 1) j e)).starProjection_apply_eq_zero_iff.mpr h0)
  · exact Or.inr ((rawSlotActive M a (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e)))
      (plane 1 (Fin.last 1) j e)).starProjection_eq_self_iff.mpr h1)
end
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
end
section
open MeasureTheory ProbabilityTheory Set
variable {P Ω X Y U : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  [retained12 : StandardBorelSpace Ω] [StandardBorelSpace X]
  [StandardBorelSpace Y] [Nonempty Y]
  (Λ : Kernel P Ω) [IsMarkovKernel Λ] (x : Ω → X) (y : Ω → Y)
  (hx : Measurable x) (hy : Measurable y)
def joiningPosterior : Kernel (P × X) Y := (Λ.map (fun ω => (x ω,y ω))).condKernel
instance : IsMarkovKernel (joiningPosterior Λ x y) := inferInstanceAs (IsMarkovKernel (Λ.map (fun ω => (x ω,y ω))).condKernel)
omit [StandardBorelSpace Ω] in
include hx hy in
lemma joiningPosterior_conditional (p : P) :
    HasCondDistrib y x ((joiningPosterior Λ x y).sectR p) (Λ p) := by
  let K := Λ.map (fun ω => (x ω,y ω))
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (hx.prodMk hy)
  have h := congrArg (fun K : Kernel P (X × Y) => K p) (Kernel.disintegrate K K.condKernel)
  rw [Kernel.compProd_apply_eq_compProd_sectR,Kernel.fst_apply,Kernel.map_apply _ (hx.prodMk hy)] at h
  refine ⟨(hx.prodMk hy).aemeasurable,?_⟩
  rw [Measure.map_map measurable_fst (hx.prodMk hy)] at h
  exact h.symm
variable (κ : Kernel U X) [IsMarkovKernel κ] (u : P → U)
  (f : Y → ℂ) (hf : Measurable f) (B : ℝ) (hB : ∀ z, ‖f z‖ ≤ B)
omit [StandardBorelSpace Ω] in
include hf B hB in
lemma posterior_memLp (p : P) :
    MemLp (fun a => ∫ z, f z ∂joiningPosterior Λ x y (p,a)) 2 (κ (u p)) := by
  refine MemLp.of_bound (by
    exact (hf.stronglyMeasurable.integral_kernel (κ := joiningPosterior Λ x y)).comp_measurable
      measurable_prodMk_left |>.aestronglyMeasurable) B ?_
  exact Filter.Eventually.of_forall fun a => by
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := joiningPosterior Λ x y (p,a))
        (Filter.Eventually.of_forall hB))
def posteriorVector (p : P) : Lp ℂ 2 (κ (u p)) :=
  (posterior_memLp Λ x y κ u f hf B hB p).toLp _
include retained12 in
lemma measurableSection_posteriorVector (hu : Measurable u) :
    MeasurableSection (posteriorVector Λ x y κ u f hf B hB) := by
  let _ := retained12
  exact measurable_hilbert_encode u hu _ (fun pa => ∫ z, f z ∂joiningPosterior Λ x y pa)
    (hf.stronglyMeasurable.integral_kernel (κ := joiningPosterior Λ x y)).measurable
    (fun p => (posterior_memLp Λ x y κ u f hf B hB p).coeFn_toLp)
lemma posteriorVector_eq_operator (p : P)
    (hxm : MeasurePreserving x (Λ p) (κ (u p))) :
    posteriorVector Λ x y κ u f hf B hB p =
      JoiningOperator.operator hxm (MeasurePreserving.mk hy rfl)
        ((MemLp.of_bound hf.aestronglyMeasurable B
          (Filter.Eventually.of_forall hB) : MemLp f 2 ((Λ p).map y)).toLp f) := by
  let g := (MemLp.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall hB) : MemLp f 2 ((Λ p).map y)).toLp f
  have he : (fun ω => g (y ω)) =ᵐ[Λ p] (fun ω => f (y ω)) :=
    (MeasurePreserving.mk hy rfl).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp _)
  have hl : Integrable (fun ω => f (y ω)) (Λ p) :=
    (MemLp.of_bound (hf.comp hy).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun ω => hB (y ω))) : MemLp (fun ω => f (y ω)) 2 (Λ p)).integrable (by norm_num)
  have hop := JoiningOperator.operator_ae_eq_condExp hxm (MeasurePreserving.mk hy rfl) g
  have hce := JoiningOperator.condExp_of_kernel hxm.measurable (joiningPosterior_conditional Λ x y hxm.measurable hy p)
    f hf.stronglyMeasurable hl
  have hop' : (fun ω => JoiningOperator.operator hxm (MeasurePreserving.mk hy rfl) g (x ω)) =ᵐ[Λ p]
      (fun ω => ∫ z, f z ∂joiningPosterior Λ x y (p,x ω)) :=
    hop.trans ((condExp_congr_ae he).trans hce)
  have hh : ∀ᵐ z ∂(Λ p).map x, posteriorVector Λ x y κ u f hf B hB p z =
      JoiningOperator.operator hxm (MeasurePreserving.mk hy rfl) g z := by
    apply ae_map_descent _ hxm.measurable
    filter_upwards [hxm.quasiMeasurePreserving.ae_eq_comp
      (posterior_memLp Λ x y κ u f hf B hB p).coeFn_toLp,hop'] with ω hv ho
    exact hv.trans ho.symm
  rw [hxm.map_eq] at hh
  exact Lp.ext hh
end
section
open MeasureTheory ProbabilityTheory Set
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
lemma hilbertTestFunction_bounded (t : HilbertTestKey Y) :
    ∃ B : ℝ, ∀ y, ‖hilbertTestFunction t y‖ ≤ B := by
  induction t with
  | nil => exact ⟨0,fun _ => by simp [hilbertTestFunction]⟩
  | cons p t ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨‖(p.1.1 : ℂ) + p.1.2 * Complex.I‖ + B,fun y => ?_⟩
    change ‖((p.1.1 : ℂ) + p.1.2 * Complex.I) * (p.2.val.indicator (fun _ => (1 : ℂ))) y + hilbertTestFunction t y‖ ≤ _
    apply (norm_add_le _ _).trans
    apply add_le_add _ (hB y)
    by_cases h : y ∈ p.2.val
    · simp only [Set.indicator_of_mem h,mul_one,le_refl]
    · simp only [Set.indicator_of_notMem h,mul_zero,norm_zero]
      exact norm_nonneg _
variable {P Ω X U : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace U] [StandardBorelSpace Ω] [StandardBorelSpace X]
  [StandardBorelSpace Y] [Nonempty Y]
  (Λ : Kernel P Ω) [IsMarkovKernel Λ] (x : Ω → X) (y : Ω → Y)
  (κ : Kernel U X) [IsMarkovKernel κ] (u : P → U)
def posteriorTest (n : ℕ) (p : P) : Lp ℂ 2 (κ (u p)) :=
  posteriorVector Λ x y κ u (hilbertTestFunction (hilbertTestKeys n))
    (hilbertTestFunction_measurable _) (hilbertTestFunction_bounded _).choose
    (hilbertTestFunction_bounded _).choose_spec p
lemma measurableSection_posteriorTest (hu : Measurable u) (n : ℕ) :
    MeasurableSection (posteriorTest Λ x y κ u n) :=
  measurableSection_posteriorVector Λ x y κ u _ (hilbertTestFunction_measurable _)
    (hilbertTestFunction_bounded (hilbertTestKeys n)).choose
    (hilbertTestFunction_bounded (hilbertTestKeys n)).choose_spec hu
lemma posteriorTest_eq_operator (hy : Measurable y) (p : P)
    (hxm : MeasurePreserving x (Λ p) (κ (u p))) (n : ℕ) :
    posteriorTest Λ x y κ u n p =
      JoiningOperator.operator hxm (MeasurePreserving.mk hy rfl) (hilbertTests ((Λ p).map y) n) := by
  rw [posteriorTest,posteriorVector_eq_operator Λ x y hy κ u _ _ _ _ p hxm]
  congr 1
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (hilbertTestVector_coe _ _).symm
lemma operator_range_le_iff_tests {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (L : A →L[ℂ] B)
    (v : ℕ → A) (hv : DenseRange v) (S : Submodule ℂ B) (hS : IsClosed (S : Set B)) :
    (LinearMap.range L.toLinearMap).topologicalClosure ≤ S ↔ ∀ n, L (v n) ∈ S := by
  constructor
  · intro h n
    exact h (Submodule.le_topologicalClosure _ ⟨v n,rfl⟩)
  · intro h
    apply Submodule.topologicalClosure_minimal _ _ hS
    rintro _ ⟨a,rfl⟩
    exact hv.induction_on a (hS.preimage L.continuous) h
end
section
open MeasureTheory ProbabilityTheory
section
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
lemma operator_range_eq_span_tests {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (L : A →L[ℂ] B)
    (v : ℕ → A) (hv : DenseRange v) :
    (LinearMap.range L.toLinearMap).topologicalClosure =
      (Submodule.span ℂ (Set.range (fun n => L (v n)))).topologicalClosure := by
  apply le_antisymm
  · apply (operator_range_le_iff_tests L v hv _ (Submodule.isClosed_topologicalClosure _)).mpr
    intro n
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩)
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact ⟨v n,rfl⟩
variable {P U Y : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]
lemma MeasurableSection.circle (u : P → U) (hu : Measurable u) (f : P → Y → Circle)
    (hf : Measurable (Function.uncurry f)) :
    MeasurableSection (fun p => circleLp (κ (u p)) (f p)
      (hf.comp (measurable_const.prodMk measurable_id))) := by
  apply measurable_hilbert_encode u hu _ (fun py : P × Y => (f py.1 py.2 : ℂ))
    (measurable_subtype_coe.comp hf)
  intro p
  exact circleLp_coe _ _ _
lemma MeasurableSection.comp {Q : Type*} [MeasurableSpace Q] {u : P → U}
    {v : ∀ p, Lp ℂ 2 (κ (u p))} (hv : MeasurableSection v) (g : Q → P) (hg : Measurable g) :
    MeasurableSection (fun q => v (g q)) := Measurable.comp hv hg
end
namespace ArrayObjects.Object.Rolled
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
def rawSlotTest (i : I) (n : ℕ) (p : Arr I M.U 1) : Lp ℂ 2 (M.ownKernel 0 (plane 0 0 i p)) :=
  posteriorTest (M.ownKernel 1) (plane 0 0 i) (slotRest M i) (M.ownKernel 0) (plane 0 0 i) n p
def rawSlotTestSpan (i : I) (p : Arr I M.U 1) : Submodule ℂ (Lp ℂ 2 (M.ownKernel 0 (plane 0 0 i p))) :=
  (Submodule.span ℂ (Set.range (fun n => rawSlotTest M i n p))).topologicalClosure
lemma measurableSection_rawSlotTest (i : I) (n : ℕ) : MeasurableSection (rawSlotTest M i n) :=
  measurableSection_posteriorTest _ _ _ _ _ (measurable_plane _ _ _) n
lemma rawSlotTest_eq_operator (i : I) (p : Arr I M.U 1)
    (hp : MeasurePreserving (plane 0 0 i) (M.ownKernel 1 p)
      (M.ownKernel 0 (plane 0 0 i p))) (n : ℕ) :
    rawSlotTest M i n p = JoiningOperator.operator hp
      (MeasurePreserving.mk (measurable_slotRest M i) rfl)
      (hilbertTests ((M.ownKernel 1 p).map (slotRest M i)) n) :=
  posteriorTest_eq_operator _ _ _ _ _ (measurable_slotRest M i) p hp n
lemma rawSlotActive_eq_testSpan (hI : 2 ≤ Fintype.card I) (i : I) :
    ∀ᵐ p ∂M.parameterLaw 1,
      rawSlotActive M i (M.ownKernel 0 (plane 0 0 i p)) p = rawSlotTestSpan M i p := by
  have hm := ConditionalFibres.marginal (measurable_plane 0 0 i)
    (M.ownKernel_conditional 1) (M.plane_conditional hI 0 i)
  filter_upwards [hm] with p hp
  have hp' : MeasurePreserving (plane 0 0 i) (M.ownKernel 1 p)
      (M.ownKernel 0 (plane 0 0 i p)) := hp
  rw [rawSlotActive_eq M i _ p hp',rawSlotTestSpan]
  have ht : (fun n => rawSlotTest M i n p) = (fun n => JoiningOperator.operator hp'
      (MeasurePreserving.mk (measurable_slotRest M i) rfl)
      (hilbertTests ((M.ownKernel 1 p).map (slotRest M i)) n)) :=
    funext (rawSlotTest_eq_operator M i p hp')
  rw [ht]
  exact operator_range_eq_span_tests _ _ (hilbertTests_dense _)
variable {P : Type*} [MeasurableSpace P]
lemma measurableSet_rawSlot_mem (i : I) (f : P → Arr I M.Y 0 → Circle)
    (hf : Measurable (Function.uncurry f)) :
    MeasurableSet {pq : P × Arr I M.U 1 | circleLp (M.ownKernel 0 (plane 0 0 i pq.2)) (f pq.1)
      (hf.comp (measurable_const.prodMk measurable_id)) ∈ rawSlotTestSpan M i pq.2} := by
  apply measurableSet_section_mem_span ((measurable_plane _ _ _).comp measurable_snd)
    (fun n => (measurableSection_rawSlotTest M i n).comp Prod.snd measurable_snd)
  exact MeasurableSection.circle _ ((measurable_plane _ _ _).comp measurable_snd)
    (fun pq => f pq.1) (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
def rawSlotIndicator (i : I) (f : P → Arr I M.Y 0 → Circle)
    (hf : Measurable (Function.uncurry f)) (p : P) (q : Arr I M.U 1) : Bool := by
  classical
  exact decide (circleLp (M.ownKernel 0 (plane 0 0 i q)) (f p)
    (hf.comp (measurable_const.prodMk measurable_id)) ∈ rawSlotTestSpan M i q)
lemma measurable_rawSlotIndicator (i : I) (f : P → Arr I M.Y 0 → Circle)
    (hf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (rawSlotIndicator M i f hf)) := by
  classical
  change Measurable (fun pq : P × Arr I M.U 1 => decide
    (circleLp (M.ownKernel 0 (plane 0 0 i pq.2)) (f pq.1)
      (hf.comp (measurable_const.prodMk measurable_id)) ∈ rawSlotTestSpan M i pq.2))
  apply measurable_to_bool
  simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq] using
    measurableSet_rawSlot_mem M i f hf
lemma rawSlotIndicator_eq_true_iff (i : I) (f : P → Arr I M.Y 0 → Circle)
    (hf : Measurable (Function.uncurry f)) (p : P) (q : Arr I M.U 1) :
    rawSlotIndicator M i f hf p q = true ↔
      circleLp (M.ownKernel 0 (plane 0 0 i q)) (f p)
        (hf.comp (measurable_const.prodMk measurable_id)) ∈ rawSlotTestSpan M i q := by
  classical
  exact decide_eq_true_iff
end ArrayObjects.Object.Rolled
end
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma independent_equal_indicators {f g : Ω → Bool}
    (hf : Measurable f) (hfg : IndepFun f g μ) (he : f =ᵐ[μ] g) :
    (∀ᵐ ω ∂μ, f ω = false) ∨ ∀ᵐ ω ∂μ, f ω = true := by
  have hi : IndepFun f f μ := hfg.congr Filter.EventuallyEq.rfl he.symm
  have hp := hi.measure_inter_preimage_eq_mul ({true} : Set Bool) ({true} : Set Bool)
    (measurableSet_singleton _) (measurableSet_singleton _)
  simp only [inter_self] at hp
  let p := μ (f ⁻¹' ({true} : Set Bool))
  have hfin : p ≠ ∞ := measure_ne_top _ _
  have hz : p = 0 ∨ p = 1 := by
    by_cases h : p = 0
    · exact Or.inl h
    · right
      apply (ENNReal.mul_right_inj h hfin).mp
      simpa only [p,mul_one] using hp.symm
  rcases hz with hz | ho
  · left
    have ha : ∀ᵐ ω ∂μ, ω ∉ f ⁻¹' ({true} : Set Bool) := by
      exact ae_iff.mpr (by simpa only [p,not_not,Set.ofPred_mem_eq] using hz)
    filter_upwards [ha] with ω hω
    cases h : f ω <;> simp_all
  · right
    exact (mem_ae_iff_prob_eq_one ((measurableSet_singleton true).preimage hf)).mpr ho
end
section
open MeasureTheory ProbabilityTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
lemma product_equal_positive_indicators (f : X → Bool) (g : Y → Bool)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ p ∂μ.prod ν, f p.1 = g p.2)
    (hp : μ {x | f x = true} ≠ 0) :
    (∀ᵐ x ∂μ, f x = true) ∧ ∀ᵐ y ∂ν, g y = true := by
  have h := independent_equal_indicators (hf.comp measurable_fst) (indepFun_prod hf hg) he
  have htrue : ∀ᵐ p ∂μ.prod ν, f p.1 = true := by
    rcases h with hz | ht
    · have hfalse : ∀ᵐ x ∂μ, f x = false := by
        rw [←(measurePreserving_fst (μ := μ) (ν := ν)).map_eq]
        exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hf measurable_const)).mpr hz
      apply False.elim
      apply hp
      simpa only [Bool.not_eq_false] using (ae_iff.mp hfalse)
    · exact ht
  constructor
  · rw [←(measurePreserving_fst (μ := μ) (ν := ν)).map_eq]
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hf measurable_const)).mpr htrue
  · rw [←(measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
    apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun hg measurable_const)).mpr
    filter_upwards [htrue,he] with p hp he
    exact he ▸ hp
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [StandardBorelSpace Ω] [StandardBorelSpace S] [StandardBorelSpace X] [StandardBorelSpace Y]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {s : Ω → S} {x : Ω → X} {y : Ω → Y}
  {κ : Kernel S X} {l : Kernel S Y} [IsMarkovKernel κ] [IsMarkovKernel l]
omit [StandardBorelSpace Ω] [StandardBorelSpace S] [StandardBorelSpace X] in
lemma conditional_joint_ae_lift (hs : Measurable s) (hx : Measurable x)
    (hκ : HasCondDistrib x s κ ρ) {P : S → X → Prop}
    (hPm : MeasurableSet {p : S × X | P p.1 p.2})
    (hP : ∀ᵐ a ∂ρ.map s, ∀ᵐ b ∂κ a, P a b) : ∀ᵐ ω ∂ρ, P (s ω) (x ω) := by
  have h : ∀ᵐ p ∂(ρ.map s) ⊗ₘ κ, P p.1 p.2 := (Measure.ae_compProd_iff hPm).mpr hP
  rw [←hκ.map_eq] at h
  exact ae_of_ae_map (hs.prodMk hx).aemeasurable h
lemma conditional_equal_positive_indicators
    (hs : Measurable s) (hx : Measurable x) (hy : Measurable y)
    (hκ : HasCondDistrib (fun ω => (x ω,y ω)) s (κ ×ₖ l) ρ)
    (f : S → X → Bool) (g : S → Y → Bool)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (he : ∀ᵐ ω ∂ρ, f (s ω) (x ω) = g (s ω) (y ω))
    (hp : ∀ᵐ a ∂ρ.map s, κ a {z | f a z = true} ≠ 0) :
    ∀ᵐ ω ∂ρ, f (s ω) (x ω) = true ∧ g (s ω) (y ω) = true := by
  have hd := conditional_ae_descent (κ := κ ×ₖ l)
    (P := fun a p => f a p.1 = g a p.2) hs (hx.prodMk hy) hκ he
  have ht : ∀ᵐ a ∂ρ.map s, ∀ᵐ p ∂(κ ×ₖ l) a, f a p.1 = true ∧ g a p.2 = true := by
    filter_upwards [hd,hp] with a ha hp
    rw [Kernel.prod_apply] at ha ⊢
    have h := product_equal_positive_indicators (f a) (g a)
      (hf.comp (measurable_const.prodMk measurable_id))
      (hg.comp (measurable_const.prodMk measurable_id)) ha hp
    exact (measurePreserving_fst.quasiMeasurePreserving.ae h.1).and
      (measurePreserving_snd.quasiMeasurePreserving.ae h.2)
  apply conditional_joint_ae_lift hs (hx.prodMk hy) hκ _ ht
  exact ((measurableSet_eq_fun (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    measurable_const).inter (measurableSet_eq_fun
      (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) measurable_const))
end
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
lemma raw_diagonal_binary (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I) (i : I) :
    ∀ᵐ u ∂M.parameterLaw 0,
    ∀ᵐ pq ∂(M.parameterCoordinateKernel i u).prod (M.parameterCoordinateKernel i u),
    ∀ (f : I → Arr I M.Y 0 → Circle) (hf : ∀ j, Measurable (f j)) (c : Circle),
      (∀ᵐ y ∂M.ownKernel 1 pq.1, ∏ j, f j (plane 0 0 j y) = c) →
      let v := circleLp (M.ownKernel 0 u) (f i) (hf i)
      (rawSlotActive M i (M.ownKernel 0 u) pq.2).starProjection v = 0 ∨
      (rawSlotActive M i (M.ownKernel 0 u) pq.2).starProjection v = v := by
  let P : Arr I M.U 0 → (Arr I M.U 1 × Arr I M.U 1) → Prop := fun u pq =>
    ∀ (f : I → Arr I M.Y 0 → Circle) (hf : ∀ j, Measurable (f j)) (c : Circle),
      (∀ᵐ y ∂M.ownKernel 1 pq.1, ∏ j, f j (plane 0 0 j y) = c) →
      let v := circleLp (M.ownKernel 0 u) (f i) (hf i)
      (rawSlotActive M i (M.ownKernel 0 u) pq.2).starProjection v = 0 ∨
      (rawSlotActive M i (M.ownKernel 0 u) pq.2).starProjection v = v
  have h := conditional_ae_descent (P := P)
    ((measurable_plane 0 0 i).comp (measurable_plane 1 0 i))
    ((measurable_plane _ _ _).prodMk (measurable_plane _ _ _))
    (M.diagonal_parameter_product hM (by omega) i) (raw_row_line_projection M hM hk i i)
  rw [←Measure.map_map (measurable_plane 0 0 i) (measurable_plane 1 0 i),
    M.parameterLaw_consistent 1 0 i,M.parameterLaw_consistent 0 0 i] at h
  simpa only [Kernel.prod_apply] using h
omit [DecidableEq I] in
lemma raw_coordinate_marginal (hI : 2 ≤ Fintype.card I) (i : I) :
    ∀ᵐ u ∂M.parameterLaw 0, ∀ᵐ p ∂M.parameterCoordinateKernel i u,
      MeasurePreserving (plane 0 0 i) (M.ownKernel 1 p) (M.ownKernel 0 u) := by
  exact coordinate_conditional_descent M i
    (ConditionalFibres.marginal (measurable_plane 0 0 i)
      (M.ownKernel_conditional 1) (M.plane_conditional hI 0 i))
lemma raw_slot_mem_parameter_congr (i : I) (u v : Arr I M.U 0) (h : u = v)
    (p : Arr I M.U 1) (f : Arr I M.Y 0 → Circle) (hf : Measurable f) :
    (circleLp (M.ownKernel 0 u) f hf ∈ rawSlotActive M i (M.ownKernel 0 u) p) ↔
    (circleLp (M.ownKernel 0 v) f hf ∈ rawSlotActive M i (M.ownKernel 0 v) p) := by
  subst v
  rfl
lemma raw_diagonal_positive (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I) (i : I)
    (f : Arr I M.U 1 → I → Arr I M.Y 0 → Circle)
    (hf : ∀ j, Measurable (fun py : Arr I M.U 1 × Arr I M.Y 0 => f py.1 j py.2))
    (he : ∀ᵐ p ∂M.parameterLaw 1, ∃ c : Circle,
      ∀ᵐ y ∂M.ownKernel 1 p, ∏ j, f p j (plane 0 0 j y) = c) :
    ∀ᵐ p ∂M.parameterLaw 1,
      M.parameterCoordinateKernel i (plane 0 0 i p)
        {q | rawSlotIndicator M i (fun p => f p i) (hf i) p q = true} ≠ 0 := by
  have hI : 2 ≤ Fintype.card I := by omega
  have hq := coordinate_conditional_descent M i
    (P := fun u p => plane 0 0 i p = u) (Filter.Eventually.of_forall fun _ => rfl)
  have ht := coordinate_conditional_descent M i
    (P := fun _ p => rawSlotActive M i (M.ownKernel 0 (plane 0 0 i p)) p = rawSlotTestSpan M i p)
    (rawSlotActive_eq_testSpan M hI i)
  have hex := coordinate_conditional_descent M i (P := fun _ p => ∃ c : Circle,
      ∀ᵐ y ∂M.ownKernel 1 p, ∏ j, f p j (plane 0 0 j y) = c) he
  have hp : ∀ᵐ u ∂M.parameterLaw 0, ∀ᵐ p ∂M.parameterCoordinateKernel i u,
      M.parameterCoordinateKernel i (plane 0 0 i p)
        {q | rawSlotIndicator M i (fun p => f p i) (hf i) p q = true} ≠ 0 := by
    filter_upwards [raw_diagonal_binary M hM hk i,raw_coordinate_marginal M hI i,hq,ht,hex]
      with u hbin hm hq ht hex
    have hnon := active_projection_not_ae_zero (M.parameterCoordinateKernel i u)
      (fun p => rawSlotActive M i (M.ownKernel 0 u) p)
    filter_upwards [Measure.ae_ae_of_ae_prod hbin,hm,hq,hex,hnon] with p hbin hm hpu hex hnon
    obtain ⟨c, hc⟩ := hex
    let hf' : ∀ j, Measurable (f p j) := fun j => (hf j).comp (measurable_const.prodMk measurable_id)
    let v := circleLp (M.ownKernel 0 u) (f p i) (hf' i)
    have hva : v ∈ rawSlotActive M i (M.ownKernel 0 u) p := raw_tuple_active M i p _ hm (f p) hf' c hc
    have hne : v ≠ 0 := circleLp_ne_zero _ _ _
    intro hz
    rw [hpu] at hz
    have hnmem : ∀ᵐ q ∂M.parameterCoordinateKernel i u,
        rawSlotIndicator M i (fun p => f p i) (hf i) p q ≠ true := by
      apply ae_iff.mpr
      simpa only [not_not] using hz
    apply hnon v hva hne
    filter_upwards [hbin,hq,ht,hnmem] with q hbin hqu ht hnmem
    rcases hbin (f p) hf' c hc with hzero | hself
    · exact hzero
    · apply False.elim
      apply hnmem
      apply (rawSlotIndicator_eq_true_iff M i (fun p => f p i) (hf i) p q).mpr
      rw [←ht]
      have hmem := (rawSlotActive M i (M.ownKernel 0 u) q).starProjection_eq_self_iff.mp hself
      exact (raw_slot_mem_parameter_congr M i u _ hqu.symm q (f p i) (hf' i)).mp hmem
  have hmeas : MeasurableSet {p : Arr I M.U 1 |
      M.parameterCoordinateKernel i (plane 0 0 i p)
        {q | rawSlotIndicator M i (fun p => f p i) (hf i) p q = true} ≠ 0} := by
    have h := Kernel.measurable_kernel_prodMk_left
      (κ := (M.parameterCoordinateKernel i).comap (plane 0 0 i) (measurable_plane _ _ _))
      (measurableSet_eq_fun (measurable_rawSlotIndicator M i (fun p => f p i) (hf i)) (measurable_const (a := true)))
    exact (measurableSet_eq_fun h (measurable_const (a := (0 : ℝ≥0∞)))).compl
  apply conditional_ae_lift (κ := M.parameterCoordinateKernel i) (measurable_plane _ _ _) measurable_id
    (parameterCoordinate_conditional M i) hmeas
  rwa [M.parameterLaw_consistent 0 0 i]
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
lemma rawSlotIndicator_on_square (hI : 2 ≤ Fintype.card I) (a j : I)
    (f : Arr I M.U 1 → Arr I M.Y 0 → Circle)
    (hf : Measurable (Function.uncurry f)) :
    ∀ᵐ e ∂M.parameterLaw 2,
      rawSlotIndicator M a f hf (plane 1 0 a e) (plane 1 (Fin.last 1) j e) = true ↔
      circleLp (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (f (plane 1 0 a e))
        (hf.comp (measurable_const.prodMk measurable_id)) ∈
      rawSlotActive M a (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (plane 1 (Fin.last 1) j e) := by
  have hmp : MeasurePreserving (plane 1 (Fin.last 1) j) (M.parameterLaw 2) (M.parameterLaw 1) :=
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae (rawSlotActive_eq_testSpan M hI a)] with e he
  rw [rawSlotIndicator_eq_true_iff,←he]
  have hloc : plane 0 0 j (plane 1 0 a e) = plane 0 0 a (plane 1 (Fin.last 1) j e) := by
    funext x
    simp only [plane]
    congr 1
    funext t
    fin_cases t <;> rfl
  rw [hloc]
lemma raw_row_indicators_equal (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (a j t : I) (hjt : j ≠ t)
    (f : Arr I M.U 1 → I → Arr I M.Y 0 → Circle)
    (hf : ∀ i, Measurable (fun py : Arr I M.U 1 × Arr I M.Y 0 => f py.1 i py.2))
    (he : ∀ᵐ p ∂M.parameterLaw 1, ∃ c : Circle,
      ∀ᵐ y ∂M.ownKernel 1 p, ∏ i, f p i (plane 0 0 i y) = c) :
    ∀ᵐ e ∂M.parameterLaw 2,
      rawSlotIndicator M a (fun p => f p j) (hf j) (plane 1 0 a e) (plane 1 (Fin.last 1) j e) =
      rawSlotIndicator M a (fun p => f p t) (hf t) (plane 1 0 a e) (plane 1 (Fin.last 1) t e) := by
  have hr : MeasurePreserving (plane 1 0 a) (M.parameterLaw 2) (M.parameterLaw 1) :=
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
  filter_upwards [raw_row_membership_transfer M hM hk a j t hjt,
    rawSlotIndicator_on_square M (by omega) a j (fun p => f p j) (hf j),
    rawSlotIndicator_on_square M (by omega) a t (fun p => f p t) (hf t),hr.quasiMeasurePreserving.ae he]
    with e htrans hj ht hex
  obtain ⟨c,hc⟩ := hex
  apply Bool.eq_iff_iff.mpr
  rw [hj,ht]
  exact htrans (f (plane 1 0 a e))
    (fun i => (hf i).comp (measurable_const.prodMk measurable_id)) c hc
lemma raw_row_membership_forced (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I) (a j : I)
    (f : Arr I M.U 1 → I → Arr I M.Y 0 → Circle)
    (hf : ∀ i, Measurable (fun py : Arr I M.U 1 × Arr I M.Y 0 => f py.1 i py.2))
    (he : ∀ᵐ p ∂M.parameterLaw 1, ∃ c : Circle,
      ∀ᵐ y ∂M.ownKernel 1 p, ∏ i, f p i (plane 0 0 i y) = c) :
    ∀ᵐ e ∂M.parameterLaw 2,
      circleLp (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (f (plane 1 0 a e) j)
        ((hf j).comp (measurable_const.prodMk measurable_id)) ∈
      rawSlotActive M a (M.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (plane 1 (Fin.last 1) j e) := by
  have hforce (t : I) (hat : a ≠ t) :
      ∀ᵐ e ∂M.parameterLaw 2,
      rawSlotIndicator M a (fun p => f p a) (hf a) (plane 1 0 a e) (plane 1 (Fin.last 1) a e) = true ∧
      rawSlotIndicator M a (fun p => f p t) (hf t) (plane 1 0 a e) (plane 1 (Fin.last 1) t e) = true := by
    apply conditional_equal_positive_indicators (measurable_plane _ _ _) (measurable_plane _ _ _)
      (measurable_plane _ _ _) (parameter_pair_geometry M hM hk a a t hat)
      (rawSlotIndicator M a (fun p => f p a) (hf a)) (rawSlotIndicator M a (fun p => f p t) (hf t))
      (measurable_rawSlotIndicator M a _ _) (measurable_rawSlotIndicator M a _ _)
      (raw_row_indicators_equal M hM hk a a t hat f hf he)
    rw [M.parameterLaw_consistent 1 0 a]
    exact raw_diagonal_positive M hM hk a f hf he
  have hind : ∀ᵐ e ∂M.parameterLaw 2,
      rawSlotIndicator M a (fun p => f p j) (hf j) (plane 1 0 a e) (plane 1 (Fin.last 1) j e) = true := by
    by_cases haj : a = j
    · subst j
      have hex : ∃ t : I, a ≠ t := by
        by_contra! h
        have hc : Fintype.card I ≤ 1 := Fintype.card_le_one_iff.mpr (fun x y => (h x).symm.trans (h y))
        omega
      obtain ⟨t,hat⟩ := hex
      exact (hforce t hat).mono fun _ h => h.1
    · exact (hforce j haj).mono fun _ h => h.2
  filter_upwards [hind,rawSlotIndicator_on_square M (by omega) a j (fun p => f p j) (hf j)] with e he hh
  exact hh.mp he
omit [DecidableEq I] in
lemma parameter_cell_commute (a j : I) (e : Arr I M.U 2) :
    tupleParameter M (plane 1 0 a e) j = tupleParameter M (plane 1 (Fin.last 1) j e) a := by
  funext x
  simp only [tupleParameter,plane]
  congr 1
  funext t
  fin_cases t <;> rfl
end CircleSlotIndicators
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
end ArrayObjects.Object.Rolled
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.instMeasurableSpaceCircle_circleLp
local instance : BorelSpace Circle := OAI.Rokhlin.instBorelSpaceCircle_circleLp
variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
end
open MeasureTheory Set
variable {U Z : Type*} [MeasurableSpace U] [MeasurableSpace Z] [MeasurableEq Z]
end Rokhlin
end
end OAI
namespace OAI
noncomputable section
namespace Rokhlin
section
open MeasureTheory
abbrev LabelOrbitVector := (ℤ × ℤ) → ℂ
variable {Z H : Type*} [MeasurableSpace Z] (ξ : Measure Z)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : H →ₗᵢ[ℂ] Lp ℂ 2 ξ) (D S : H ≃ₗᵢ[ℂ] H) (v : H)
variable {W : Type*} [MeasurableSpace W] (ρ : Measure W)
  (source target : W → Z)
end
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
end Rokhlin
end
end OAI

section LeafH2H1R1H3Adapter
open MeasureTheory ProbabilityTheory Filter Set Fintype
open scoped BigOperators Topology ComplexConjugate ENNReal InnerProductSpace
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

theorem OMA.solution : OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  classical
  intro I _ decI0 hk A l s c π Y U _ _ _ _ _ _ p μ _ m ν w X S E M hp hμc hμp hcond0 hpar hc1 a j f hf hfb hex
  let Z : StandardSpace.{0} := ⟨PUnit, inferInstance, inferInstance, inferInstance⟩
  let YS : StandardSpace.{0} := ⟨Y, inferInstance, inferInstance, inferInstance⟩
  let US : StandardSpace.{0} := ⟨U, inferInstance, inferInstance, inferInstance⟩
  let base : InitialLaws I Z (MeasurableEquiv.refl Z) := {
    law := fun _ => Measure.dirac (fun _ => PUnit.unit)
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
  let M_obj : Object I base := {
    Y := YS
    U := US
    timeY := MeasurableEquiv.refl YS
    timeU := MeasurableEquiv.refl US
    x := fun _ => PUnit.unit
    par := p
    measurable_x := measurable_const
    measurable_par := hp
    time_x := rfl
    time_par := rfl
    law := μ
    probability := inferInstance
    invariant := fun n => ⟨measurable_amap measurable_id n, Measure.map_id⟩
    over_base := fun n => by
      let _ : IsProbabilityMeasure ((μ n).map (amap (fun _ : YS => PUnit.unit) n)) :=
        Measure.isProbabilityMeasure_map (measurable_amap measurable_const n).aemeasurable
      exact prob_subsingleton_eq _ _
    consistent := hμc
    proper := fun n J hJ => hμp n J (Finset.ssubset_univ_iff.mpr hJ)
    conditional := fun n J hJ => hcond0 n J (Finset.ssubset_univ_iff.mpr hJ)
    local_independent := by
      let _ : IsProbabilityMeasure ((μ 0).map (zeroEquiv I YS)) :=
        Measure.isProbabilityMeasure_map (zeroEquiv I YS).measurable.aemeasurable
      exact (indepFun_const_right p PUnit.unit).symm
  }
  have hM : M_obj.IsSaturated := by
    refine ⟨fun a₀ J hJ => hpar a₀ J (Finset.ssubset_univ_iff.mpr hJ), ?_⟩
    intro decI a₀ j₀
    have hdeq : decI = decI0 := Subsingleton.elim _ _
    subst hdeq
    exact hc1 a₀ j₀
  let f_c : Arr I M_obj.U 1 → I → Arr I M_obj.Y 0 → Circle :=
    fun q i z => ⟨f i (q, z), mem_sphere_zero_iff_norm.mpr (hfb i (q, z))⟩
  have hf_c : ∀ i, Measurable (fun qz : Arr I M_obj.U 1 × Arr I M_obj.Y 0 => f_c qz.1 i qz.2) :=
    fun i => (hf i).subtype_mk
  have hex_c : ∀ᵐ q ∂M_obj.parameterLaw 1, ∃ c₀ : Circle,
      ∀ᵐ y ∂M_obj.ownKernel 1 q, ∏ i, f_c q i (plane 0 0 i y) = c₀ := by
    filter_upwards [hex] with q hq
    obtain ⟨_, _, c₀, hc₀, hprod⟩ := hq
    refine ⟨⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀⟩, ?_⟩
    filter_upwards [hprod] with y hy
    apply Subtype.ext
    exact (map_prod Circle.coeHom (fun i => f_c q i (plane 0 0 i y)) Finset.univ).trans hy
  have hforced := Object.Rolled.raw_row_membership_forced M_obj hM hk a j f_c hf_c hex_c
  filter_upwards [hforced] with e he
  refine ⟨circleLp (M_obj.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (f_c (plane 1 0 a e) j)
    ((hf_c j).comp (measurable_const.prodMk measurable_id)), ?_, ?_⟩
  · exact circleLp_coe _ (f_c (plane 1 0 a e) j) _
  · have hsup : S a (E a j e) (l 1 1 j e) =
        Object.Rolled.rawSlotActive M_obj a
          (M_obj.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) (plane 1 (Fin.last 1) j e) := by
      let F : MeasurePreserving (plane 0 0 a) (M_obj.ownKernel 1 (plane 1 (Fin.last 1) j e))
          (M_obj.ownKernel 0 (plane 0 0 j (plane 1 0 a e))) →
          Submodule ℂ (Lp ℂ 2 (M_obj.ownKernel 0 (plane 0 0 j (plane 1 0 a e)))) :=
        fun h => ((lpMeas ℂ ℂ (MeasurableSpace.comap (Object.Rolled.slotRest M_obj a) inferInstance) 2
          (M_obj.ownKernel 1 (plane 1 (Fin.last 1) j e))).map
          (Lp.compMeasurePreservingₗᵢ ℂ _ h).toContinuousLinearMap.adjoint.toLinearMap).topologicalClosure
      change (⨆ h, F h) = _
      by_cases h₁ : MeasurePreserving (plane 0 0 a) (M_obj.ownKernel 1 (plane 1 (Fin.last 1) j e))
          (M_obj.ownKernel 0 (plane 0 0 j (plane 1 0 a e)))
      · have hs0 : (⨆ h, F h) = F h₁ :=
          le_antisymm (iSup_le fun h => Subsingleton.elim h h₁ ▸ le_rfl) (le_iSup F h₁)
        rw [hs0, Object.Rolled.rawSlotActive_eq M_obj a _ _ h₁]
        dsimp only [F]
        congr 1
        let h₂ : MeasurePreserving (Object.Rolled.slotRest M_obj a)
            (M_obj.ownKernel 1 (plane 1 (Fin.last 1) j e))
            ((M_obj.ownKernel 1 (plane 1 (Fin.last 1) j e)).map (Object.Rolled.slotRest M_obj a)) :=
          MeasurePreserving.mk (Object.Rolled.measurable_slotRest M_obj a) rfl
        rw [← JoiningOperator.pull_range h₂]
        ext x
        constructor
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨z, rfl⟩
        · rintro ⟨z, rfl⟩
          exact ⟨_, ⟨z, rfl⟩, rfl⟩
      · have hs0 : (⨆ h, F h) = ⊥ := iSup_eq_bot.mpr fun h => (h₁ h).elim
        rw [hs0]
        unfold Object.Rolled.rawSlotActive
        split_ifs with h'
        · exact (h₁ h').elim
        · rfl
    rw [hsup]
    exact he
end LeafH2H1R1H3Adapter
