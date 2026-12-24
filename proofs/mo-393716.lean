import OMAStatements.S_mo_393716

-- Credit: @mjkang-estrella

open Filter Set Topology MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff
open OMA.S_mo_393716

noncomputable section
namespace InducedMellin

variable {G X : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSpace X] {D : Slice G X}

lemma add_equiv {f g : G → ℂ} (hf : Equivariant D f) (hg : Equivariant D g) :
    Equivariant D (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro h x
  simp only [Pi.add_apply, hf.2, hg.2, mul_add]

lemma add_induced {f g : G → ℂ} {y : ℝ} (hf : Induced D y f) (hg : Induced D y g) :
    Induced D y (f + g) := by
  refine ⟨add_equiv hf.1 hg.1, ?_⟩
  intro u x
  simp only [Pi.add_apply, hf.2, hg.2, mul_add]

lemma smul_induced {f : G → ℂ} {y : ℝ} (hf : Induced D y f) (c : ℂ) :
    Induced D y (c • f) := by
  refine ⟨⟨measurable_const.mul hf.1.1, ?_⟩, ?_⟩
  · intro h x
    simp only [Pi.smul_apply, smul_eq_mul, hf.1.2, mul_left_comm c]
  · intro u x
    simp only [Pi.smul_apply, smul_eq_mul, hf.2, mul_left_comm c]

lemma represents_iff (D : Slice G X) (y : ℝ) (v : Lp ℂ 2 D.μ) :
    v ∈ Fiber D y ↔ Represents D y v := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span hv⟩
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨fun _ => 0, ⟨⟨measurable_const, fun _ _ => by simp⟩, fun _ _ => by simp⟩, ?_⟩
    exact (Lp.coeFn_zero _ _ _).symm
  | add v w _ _ hv hw =>
    obtain ⟨f,hf,hvf⟩ := hv
    obtain ⟨g,hg,hwg⟩ := hw
    refine ⟨f + g, add_induced hf hg, ?_⟩
    filter_upwards [hvf, hwg, Lp.coeFn_add v w] with x hx hy hz
    simp only [Pi.add_apply, hx, hy, hz]
  | smul a v _ hv =>
    obtain ⟨f,hf,hvf⟩ := hv
    refine ⟨a • f, smul_induced hf a, ?_⟩
    filter_upwards [hvf, Lp.coeFn_smul a v] with x hx hy
    simp only [Pi.smul_apply, hx, hy]

/-- This pointwise change of spectral parameter is the identity on the compact slice. -/
def twist (D : Slice G X) (s : ℝ) (F : G → ℂ) (g : G) : ℂ :=
  (Real.fourierChar (D.r g * s) : ℂ) * F g

omit [MeasurableSpace G] in
lemma twist_rep (s : ℝ) (F : G → ℂ) (x : X) :
    twist D s F (D.rep x) = F (D.rep x) := by
  simp [twist, D.normalized]

variable [OpensMeasurableSpace G]

lemma twist_induced (s : ℝ) {y : ℝ} {F : G → ℂ} (hF : Induced D y F) :
    Induced D (y + s) (twist D s F) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc : Continuous (fun g => (Real.fourierChar (D.r g * s) : ℂ)) := by
      simp only [Real.fourierChar_apply]
      have := D.continuous_r
      fun_prop
    exact hc.measurable.mul hF.1.1
  · intro h g
    rw [twist, D.invariant, hF.1.2, twist]
    ring
  · intro u g
    rw [twist, D.translate, hF.2, twist]
    simp only [phase, mul_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring

lemma change_parameter {s : ℝ} (t : ℝ) {v : Lp ℂ 2 D.μ} (h : Represents D s v) :
    Represents D t v := by
  obtain ⟨F,hF,hv⟩ := h
  refine ⟨twist D (t - s) F, ?_, ?_⟩
  · simpa only [add_sub_cancel] using twist_induced (t - s) hF
  · simpa only [twist_rep] using hv

lemma fiber_eq (D : Slice G X) (y : ℝ) : Fiber D y = Fiber D 0 := by
  ext v
  rw [represents_iff, represents_iff]
  exact ⟨change_parameter 0, change_parameter y⟩

def cutoff (D : Slice G X) (ψ : ℝ → ℂ) (F : G → ℂ) (g : G) : ℂ :=
  ψ (D.r g) / (2 * Real.pi : ℂ) * F g

lemma cutoff_test [IsTopologicalGroup G] {F : G → ℂ} (hF : Induced D 0 F)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Test D (cutoff D ψ F) := by
  refine ⟨⟨?_, ?_⟩, _, (hc.isCompact.image D.continuous_a).mul D.compact, ?_⟩
  · exact (((hψ.comp D.continuous_r).measurable.div_const _).mul hF.1.1)
  · intro h g
    rw [cutoff, D.invariant, hF.1.2, cutoff]
    ring
  · intro g hg
    obtain ⟨h,x,e⟩ := D.decomp g
    refine ⟨h, _, ⟨D.a (D.r g), ⟨_, ?_, rfl⟩, D.rep x, ⟨x,rfl⟩, rfl⟩, e⟩
    apply subset_closure
    intro hzero
    exact hg (by simp [cutoff, show ψ (D.r g) = 0 from hzero])

omit [OpensMeasurableSpace G] in
lemma cutoff_kernel {F : G → ℂ} (hF : Induced D 0 F) (ψ : ℝ → ℂ) (y : ℝ) (g : G) :
    kernel D (cutoff D ψ F) y g = fun u =>
      (Real.fourierChar (-(u*y)) : ℂ) * ψ (u + D.r g) * F g := by
  funext u
  rw [kernel, cutoff, D.translate, hF.2]
  have hc : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [phase, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, neg_mul,
    mul_neg, Real.exp_neg, Complex.ofReal_inv]
  have he := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (Real.pi * u))
  field_simp

lemma fourier_translate (ψ : ℝ → ℂ) (a y : ℝ) :
    (∫ u, (Real.fourierChar (-(u * y)) : ℂ) * ψ (u + a)) =
      (Real.fourierChar (a * y) : ℂ) * 𝓕 ψ y := by
  have h := congrFun
    (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume ψ a) y
  simpa only [Fourier.fourierIntegral_def, Function.comp_apply, Real.fourier_eq,
    Circle.smul_def, smul_eq_mul, Real.inner_apply] using h

omit [OpensMeasurableSpace G] in
/-- Exact formula on the whole group, before passing to classes on the compact slice. -/
lemma cutoff_formula {F : G → ℂ} (hF : Induced D 0 F) (ψ : ℝ → ℂ) (y : ℝ) :
    Mellin D (cutoff D ψ F) y = (𝓕 ψ y) • twist D y F := by
  funext g
  rw [Mellin, cutoff_kernel hF, integral_mul_const, fourier_translate]
  rw [Pi.smul_apply, smul_eq_mul, twist]
  ring

omit [OpensMeasurableSpace G] in
lemma cutoff_integrable {F : G → ℂ} (hF : Induced D 0 F) {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (y : ℝ) (g : G) :
    Integrable (kernel D (cutoff D ψ F) y g) := by
  rw [cutoff_kernel hF]
  apply Integrable.mul_const
  apply Continuous.integrable_of_hasCompactSupport
  · simp only [Real.fourierChar_apply]
    fun_prop
  · exact HasCompactSupport.mul_left (f := fun u => (Real.fourierChar (-(u*y)) : ℂ))
      (hc.comp_homeomorph (Homeomorph.addRight (D.r g)))

omit [OpensMeasurableSpace G] in
lemma add_test {f g : G → ℂ} (hf : Test D f) (hg : Test D g) : Test D (f + g) := by
  refine ⟨add_equiv hf.1 hg.1, ?_⟩
  obtain ⟨C,hC,hCf⟩ := hf.2
  obtain ⟨C',hC',hCg⟩ := hg.2
  refine ⟨C ∪ C', hC.union hC', ?_⟩
  intro x hx
  by_cases h : f x = 0
  · obtain ⟨a,z,hz,ha⟩ := hCg x (by simpa [h] using hx)
    exact ⟨a,z,Or.inr hz,ha⟩
  · obtain ⟨a,z,hz,ha⟩ := hCf x h
    exact ⟨a,z,Or.inl hz,ha⟩

omit [OpensMeasurableSpace G] in
lemma add_image {S : Set (G → ℂ)} {A B : Lp (Fiber D 0) 2 positiveLine}
    (hA : Image D S A) (hB : Image D S B) : Image D S (A + B) := by
  obtain ⟨f,hfs,hf,hfi,hfM,hfA⟩ := hA
  obtain ⟨g,hgs,hg,hgi,hgM,hgB⟩ := hB
  have hk : ∀ y x, kernel D (f + g) y x = kernel D f y x + kernel D g y x := by
    intro y x
    funext u
    simp only [kernel, Pi.add_apply, mul_add]
  have hM : ∀ y, Mellin D (f + g) y = Mellin D f y + Mellin D g y := by
    intro y
    funext x
    rw [Mellin, hk]
    exact integral_add (hfi y x) (hgi y x)
  refine ⟨f + g, (Elementary D S).add_mem hfs hgs, add_test hf hg, ?_, ?_, ?_⟩
  · intro y x
    rw [hk]
    exact (hfi y x).add (hgi y x)
  · intro y
    rw [hM]
    obtain ⟨h₁, v, hv⟩ := hfM y
    obtain ⟨h₂, w, hw⟩ := hgM y
    refine ⟨add_induced h₁ h₂, v + w, ?_⟩
    filter_upwards [hv,hw,Lp.coeFn_add v w] with x hx hy hz
    simp only [Pi.add_apply,hx,hy,hz]
  · filter_upwards [hfA,hgB,Lp.coeFn_add A B] with y hy hy' h
    filter_upwards [hy,hy',Lp.coeFn_add (A y).val (B y).val] with x hx hx' hb
    simp only [hM, Pi.add_apply, hx, hx', h, Submodule.coe_add, hb]

def Scalars : Set (Lp ℂ 2 positiveLine) :=
  {w | ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    ∀ᵐ y ∂positiveLine, w y = 𝓕 ψ y}

def multiply (v : Fiber D 0) : Lp ℂ 2 positiveLine →L[ℂ] Lp (Fiber D 0) 2 positiveLine :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLpL 2 positiveLine

lemma tensor_in_image [IsTopologicalGroup G] {S : Set (G → ℂ)} (v : Fiber D 0)
    (hvS : v ∈ Vectors D S) :
    MapsTo (multiply v) Scalars {A | Image D S A} := by
  rintro w ⟨ψ,hψ,hc,hw⟩
  obtain ⟨F,hFS,hF,hv⟩ := hvS
  have hcS : cutoff D ψ F ∈ Elementary D S :=
    Submodule.subset_span ⟨F,hFS,hF,ψ,hψ,hc,rfl⟩
  refine ⟨cutoff D ψ F, hcS, cutoff_test hF hψ.continuous hc,
    cutoff_integrable hF hψ.continuous hc, ?_, ?_⟩
  · intro y
    rw [cutoff_formula hF]
    refine ⟨smul_induced (by simpa only [zero_add] using twist_induced y hF) _,
      (𝓕 ψ y) • v.val, ?_⟩
    filter_upwards [hv,Lp.coeFn_smul (𝓕 ψ y) v.val] with x hx hx'
    rw [hx', Pi.smul_apply, Pi.smul_apply, twist_rep, hx]
  · filter_upwards [hw, (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp w]
      with y hy h
    have he : multiply v w y = (𝓕 ψ y) • v := by
      change multiply v w y = w y • v at h
      rw [hy] at h
      exact h
    filter_upwards [hv,Lp.coeFn_smul (𝓕 ψ y) v.val] with x hx hx'
    rw [he, Submodule.coe_smul, hx', Pi.smul_apply, cutoff_formula hF,
      Pi.smul_apply, twist_rep, hx]

def restrictLp (f : Lp (α := ℝ) ℂ 2) : Lp ℂ 2 positiveLine :=
  ((Lp.memLp f).restrict (s := Ioi 0)).toLp f

lemma restrict_ae (f : Lp (α := ℝ) ℂ 2) :
    (restrictLp f : ℝ → ℂ) =ᵐ[positiveLine] f :=
  ((Lp.memLp f).restrict (s := Ioi 0)).coeFn_toLp

lemma restrict_continuous : Continuous restrictLp := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, Lp.dist_def]
  rw [eLpNorm_congr_ae ((restrict_ae f).sub (restrict_ae g))]
  exact ENNReal.toReal_mono ((Lp.memLp f).sub (Lp.memLp g)).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

def bumps : Set (Lp (α := ℝ) ℂ 2) :=
  {u | ∃ ψ : 𝓢(ℝ,ℂ), HasCompactSupport ψ ∧ u = ψ.toLp 2}

lemma dense_bumps : Dense bumps := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨g,hc,hd,hg⟩ := MemLp.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    (Lp.memLp f) hε
  let ψ := hc.toSchwartzMap hd
  refine ⟨ψ.toLp 2, ⟨ψ,hc,rfl⟩, ?_⟩
  · have he : (f : ℝ → ℂ) - (ψ.toLp 2 : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) - g := by
      filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
      simp only [Pi.sub_apply,hx]
      rfl
    rw [Metric.mem_closedBall', Lp.dist_def, eLpNorm_congr_ae he]
    grw [hg, ENNReal.toReal_ofReal hε.le]
    simp

/-- Approximate the inverse Fourier transform before restricting to positive y. -/
lemma scalar_closure (f : Lp (α := ℝ) ℂ 2) : restrictLp f ∈ closure Scalars := by
  obtain ⟨g,rfl⟩ := (Lp.fourierTransformₗᵢ ℝ ℂ).surjective f
  refine map_mem_closure (f := restrictLp ∘ Lp.fourierTransformₗᵢ ℝ ℂ)
    (restrict_continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
    (dense_bumps g) ?_
  rintro _ ⟨ψ,hc,rfl⟩
  refine ⟨ψ, ψ.smooth ⊤, hc, ?_⟩
  change ∀ᵐ y ∂positiveLine, restrictLp (𝓕 (ψ.toLp 2)) y = 𝓕 (ψ : ℝ → ℂ) y
  rw [SchwartzMap.toLp_fourier_eq, ← SchwartzMap.fourier_coe]
  exact (restrict_ae _).trans (ae_restrict_of_ae ((𝓕 ψ).coeFn_toLp 2 volume))

lemma indicator_closure {s : Set ℝ} (hs : MeasurableSet s) (hμ : positiveLine s ≠ ⊤) :
    indicatorConstLp 2 hs hμ (1 : ℂ) ∈ closure Scalars := by
  have hμ' : volume (s ∩ Ioi 0) ≠ ⊤ := by rwa [positiveLine, Measure.restrict_apply hs] at hμ
  let f := indicatorConstLp 2 (hs.inter measurableSet_Ioi) hμ' (1 : ℂ)
  have he : restrictLp f = indicatorConstLp 2 hs hμ (1 : ℂ) := by
    apply Lp.ext
    refine (restrict_ae f).trans ?_
    refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
    have hf : (f : ℝ → ℂ) =ᵐ[volume] (s ∩ Ioi 0).indicator (fun _ => (1 : ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [ae_restrict_of_ae hf, ae_restrict_mem measurableSet_Ioi]
      with x hx hxx
    by_cases h : x ∈ s <;> simp [hx,h,hxx]
  rw [← he]
  exact scalar_closure _

omit [OpensMeasurableSpace G] in
lemma multiply_indicator (v : Fiber D 0) {s : Set ℝ} (hs : MeasurableSet s)
    (hμ : positiveLine s ≠ ⊤) :
    multiply v (indicatorConstLp 2 hs hμ (1 : ℂ)) = indicatorConstLp 2 hs hμ v := by
  apply Lp.ext
  refine ((ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLpL
    (indicatorConstLp 2 hs hμ (1 : ℂ))).trans ?_
  refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ)
    (c := (1 : ℂ))] with y hy
  by_cases h : y ∈ s <;> simp [hy,h]

lemma indicator_continuous {E : Type} [NormedAddCommGroup E] {s : Set ℝ}
    (hs : MeasurableSet s) (hμ : positiveLine s ≠ ⊤) :
    Continuous (fun v : E => indicatorConstLp 2 hs hμ v) := by
  let C := (positiveLine s).toNNReal ^ (1 / (2 : ENNReal).toReal)
  apply LipschitzWith.continuous (K := C)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm, dist_eq_norm, indicatorConstLp_sub, mul_comm]
  exact nnnorm_indicatorConstLp_le

/-- Scalar approximation gives the simple tensors. Finite sums suffice by L² induction. -/
lemma density [IsTopologicalGroup G] (D : Slice G X) (S : Set (G → ℂ))
    (hS : Dense (Vectors D S)) :
    Dense {A | Image D S A} := by
  intro A
  refine Lp.induction (p := 2) (by norm_num) (fun f =>
    f ∈ closure {a | Image D S a}) ?_ ?_ isClosed_closure A
  · intro v s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    rw [← closure_closure]
    refine map_mem_closure (indicator_continuous hs hμ.ne) (hS v) ?_
    intro w hw
    rw [← multiply_indicator]
    exact map_mem_closure (multiply w).continuous (indicator_closure hs hμ.ne)
      (tensor_in_image w hw)
  · intro f g hf hg _ h₁ h₂
    exact map_mem_closure₂ (f := (· + ·)) continuous_add h₁ h₂
      (fun _ h _ h' => add_image h h')

end InducedMellin

theorem OMA.solution : type_of% @OMA.S_mo_393716.main := by
  intro G X _ _ _ _ _ _ D
  refine ⟨InducedMellin.represents_iff D, InducedMellin.fiber_eq D,
    InducedMellin.density D univ ?_, InducedMellin.density D⟩
  intro v
  obtain ⟨F,hF,h⟩ := (InducedMellin.represents_iff D 0 v).mp v.property
  exact subset_closure ⟨F,mem_univ _,hF,h⟩
