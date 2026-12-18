import OMAStatements.S_mo_499024
import Mathlib

-- Credit: @magician-blue


-- Source: https://github.com/openai/math/blob/main/lean/OAI/Analysis/BernoulliCone/SobolevCalculus.lean#L823
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution ContDiff
universe uα uF uK uι

namespace CapacityMollification

variable {d : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {F : Type uF} [NormedAddCommGroup F]

/-- Translation on the actual Lebesgue L² space. -/
def translate (f : Lp F 2 (volume : Measure (Space d))) (y : Space d) :
    Lp F 2 (volume : Measure (Space d)) :=
  Lp.compMeasurePreserving (fun x => x - y) (measurePreserving_sub_right volume y) f

lemma continuous_translate (f : Lp F 2 (volume : Measure (Space d))) :
    Continuous (translate f) := by
  let shifts : Space d → C(Space d, Space d) :=
    fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hc : Continuous shifts := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.sub continuous_fst)
  exact continuous_const.compMeasurePreservingLp hc
    (fun y => measurePreserving_sub_right volume y) (by norm_num)

lemma coeFn_translate (f : Lp F 2 (volume : Measure (Space d))) (y : Space d) :
    translate f y =ᵐ[volume] fun x => f (x - y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume y)

@[simp] lemma translate_zero (f : Lp F 2 (volume : Measure (Space d))) :
    translate f 0 = f := by
  apply Lp.ext
  simpa using coeFn_translate f 0

@[simp] lemma norm_translate (f : Lp F 2 (volume : Measure (Space d))) (y : Space d) :
    ‖translate f y‖ = ‖f‖ := by
  exact Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume y)

lemma translate_toLp {f : Space d → F} (hf : MemLp f 2 volume) (y : Space d) :
    translate (hf.toLp f) y = (hf.comp_measurePreserving
      (measurePreserving_sub_right volume y)).toLp (fun x => f (x - y)) := by
  apply Lp.ext
  exact (coeFn_translate (hf.toLp f) y).trans
    (((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
      (hf.comp_measurePreserving (measurePreserving_sub_right volume y)).coeFn_toLp.symm)

lemma eLpNorm_translate_tendsto {f : Space d → F} (hf : MemLp f 2 volume) :
    Tendsto (fun y : Space d => eLpNorm (fun x => f (x - y) - f x) 2 volume)
      (𝓝 0) (𝓝 0) := by
  have hn := (((continuous_translate (hf.toLp f)).sub
    (continuous_const (y := hf.toLp f))).continuousAt (x := (0 : Space d))).enorm
  have heq (y : Space d) : ‖translate (hf.toLp f) y - hf.toLp f‖ₑ =
      eLpNorm (fun x => f (x - y) - f x) 2 volume := by
    rw [translate_toLp hf, ← MemLp.toLp_sub, Lp.enorm_toLp]
    rfl
  simpa [ContinuousAt, Pi.sub_apply, heq] using hn

section Inner
variable [InnerProductSpace ℝ F]

lemma integrable_inner_of_memLp {α : Type uα} [MeasurableSpace α] {μ : Measure α}
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  exact (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun x => norm_inner_le_norm (f x) (g x))

lemma integral_inner_bound {α : Type uα} {K : Type uK} [MeasurableSpace α]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {μ : Measure α} {f g : α → K} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have he : (∫ x, inner ℝ (f x) (g x) ∂μ) =
      inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [he, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

lemma integral_norm_inner_bound {α : Type uα} [MeasurableSpace α] {μ : Measure α}
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖inner ℝ (f x) (g x)‖ ∂μ) ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  calc
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
      integral_mono (integrable_inner_of_memLp hf hg).norm (hf.norm.integrable_mul hg.norm)
        (fun x => norm_inner_le_norm (f x) (g x))
    _ ≤ |∫ x, ‖f x‖ * ‖g x‖ ∂μ| := le_abs_self _
    _ ≤ _ := by
      simpa only [Real.inner_apply, eLpNorm_norm f, eLpNorm_norm g] using
        integral_inner_bound hf.norm hg.norm

/-- The Fubini integrability needed to compare a pointwise convolution with
its Bochner integral in L². The testing function is arbitrary L². -/
lemma integrable_convolution_inner {κ : Space d → ℝ} {f g : Space d → F}
    (hκ : Integrable κ volume) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p : Space d × Space d =>
      inner ℝ (κ p.2 • f (p.1 - p.2)) (g p.1)) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : Space d × Space d =>
      inner ℝ (κ p.2 • f (p.1 - p.2)) (g p.1)) (volume.prod volume) :=
    (hκ.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
      hf.aestronglyMeasurable).inner
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  rw [integrable_prod_iff' hmeas]
  have hft (y : Space d) : MemLp (fun x => f (x - y)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume y)
  refine ⟨ae_of_all _ fun y => ?_, ?_⟩
  · simpa only [real_inner_smul_left] using
      (integrable_inner_of_memLp (hft y) hg).const_mul (κ y)
  · have hm : AEStronglyMeasurable (fun y : Space d =>
        ∫ x : Space d, ‖inner ℝ (κ y • f (x - y)) (g x)‖) volume :=
      hmeas.prod_swap.norm.integral_prod_right'
    apply Integrable.mono' (hκ.norm.mul_const
      ((eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal)) hm
    apply ae_of_all
    intro y
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    simp_rw [real_inner_smul_left, norm_mul, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hi := integral_norm_inner_bound (hft y) hg
    have heq : eLpNorm (fun x => f (x - y)) 2 volume = eLpNorm f 2 volume :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_sub_right volume y)
    rwa [heq] at hi

lemma memLp_convolution {κ : Space d → ℝ} {f : Space d → F}
    (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hf : MemLp f 2 volume) (hcf : HasCompactSupport f) :
    MemLp (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 2 volume :=
  (hcκ.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ
    (hf.locallyIntegrable (by norm_num))).memLp_of_hasCompactSupport
    (hcκ.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcf)

/-- A pointwise mollification is the same element of L² as the Bochner
average of translates. This proof includes the Fubini and representative bridge. -/
lemma convolution_toLp_eq_integral_translate {κ : Space d → ℝ} {f : Space d → F}
    [CompleteSpace F]
    (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (hf : MemLp f 2 volume) (hcf : HasCompactSupport f) :
    (memLp_convolution hκ hcκ hf hcf).toLp
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) =
      ∫ y, κ y • translate (hf.toLp f) y := by
  have hiκ : Integrable κ volume := hκ.integrable_of_hasCompactSupport hcκ
  have hLpInt : Integrable (fun y => κ y • translate (hf.toLp f) y) volume :=
    (hκ.smul (continuous_translate (hf.toLp f))).integrable_of_hasCompactSupport hcκ.smul_right
  have hce := hcκ.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ
    (hf.locallyIntegrable (by norm_num))
  apply ext_inner_left ℝ
  intro g
  rw [← integral_inner hLpInt g]
  have htrans (y : Space d) : inner ℝ g (translate (hf.toLp f) y) =
      ∫ x, inner ℝ (g x) (f (x - y)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_translate (hf.toLp f) y,
      (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp]
      with x hx hy
    rw [hx]
    exact congrArg (inner ℝ (g x)) hy
  have hFubini : Integrable (fun p : Space d × Space d =>
      inner ℝ (g p.1) (κ p.2 • f (p.1 - p.2))) (volume.prod volume) := by
    simpa only [real_inner_comm] using integrable_convolution_inner hiκ hf (Lp.memLp g)
  calc
    _ = ∫ x, inner ℝ (g x) ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(memLp_convolution hκ hcκ hf hcf).coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, ∫ y, inner ℝ (g x) (κ y • f (x - y)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (integral_inner (hce x) (g x)).symm
    _ = ∫ y, ∫ x, inner ℝ (g x) (κ y • f (x - y)) :=
      integral_integral_swap hFubini
    _ = ∫ y, inner ℝ g (κ y • translate (hf.toLp f) y) := by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      simp_rw [real_inner_smul_right, integral_const_mul, htrans]

/-- L² convergence of compactly supported mollifications. It applies at
once to the function and its weak gradient, once the weak derivative identity
has been proved. -/
lemma convolution_toLp_tendsto {ι : Type uι} {l : Filter ι}
    [CompleteSpace F]
    {φ : ι → ContDiffBump (0 : Space d)} {f : Space d → F}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (hf : MemLp f 2 volume) (hcf : HasCompactSupport f) :
    Tendsto (fun i => (memLp_convolution (φ i).continuous_normed
      (φ i).hasCompactSupport_normed hf hcf).toLp
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)) l
      (𝓝 (hf.toLp f)) := by
  have hc : Continuous (fun y : Space d => translate (hf.toLp f) (-y)) :=
    (continuous_translate (hf.toLp f)).comp continuous_neg
  have ht := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hc 0
  have heq (i : ι) :
      (((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => translate (hf.toLp f) (-y))) 0) =
        (memLp_convolution (φ i).continuous_normed (φ i).hasCompactSupport_normed hf hcf).toLp
          ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
    rw [convolution_toLp_eq_integral_translate (φ i).continuous_normed
      (φ i).hasCompactSupport_normed hf hcf]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub, neg_neg]
  simpa only [heq, neg_zero, translate_zero] using ht

lemma eLpNorm_convolution_sub_tendsto {ι : Type uι} {l : Filter ι}
    [CompleteSpace F]
    {φ : ι → ContDiffBump (0 : Space d)} {f : Space d → F}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (hf : MemLp f 2 volume) (hcf : HasCompactSupport f) :
    Tendsto (fun i => eLpNorm
      (fun x => ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
      2 volume) l (𝓝 0) := by
  have ht := ((convolution_toLp_tendsto hφ hf hcf).sub
    (tendsto_const_nhds (x := hf.toLp f))).enorm
  have heq (i : ι) :
      ‖(memLp_convolution (φ i).continuous_normed (φ i).hasCompactSupport_normed hf hcf).toLp
        ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - hf.toLp f‖ₑ =
      eLpNorm
        (fun x => ((φ i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        2 volume := by
    rw [← MemLp.toLp_sub, Lp.enorm_toLp]
    rfl
  simpa only [heq, sub_self, enorm_zero] using ht

end Inner

end CapacityMollification
end

namespace OMA.S_mo_499024

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace NNReal ENNReal BigOperators

variable {n : ℕ} {Ω K hole : Set (Space n)}
variable {u v : Space n → ℝ} {g h : Space n → Space n} {ε : ℝ}

private theorem admissible_smul (hu : admissible Ω K u g) (t : ℝ) :
    admissible Ω K (fun x => t * u x) (fun x => t • g x) := by
  refine ⟨hu.1.const_smul t, hu.2.1.const_smul t, ?_, ?_⟩
  · filter_upwards [hu.2.2.1] with x hx
    change u x = 0 at hx
    simp [hx]
  · intro φ hφ hc hsub i
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [hu.2.2.2 φ hφ hc hsub i, mul_neg]

private theorem admissible_add (hu : admissible Ω K u g) (hv : admissible Ω K v h) :
    admissible Ω K (fun x => u x + v x) (fun x => g x + h x) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_, ?_⟩
  · filter_upwards [hu.2.2.1, hv.2.2.1] with x hx hy
    change u x = 0 at hx
    change v x = 0 at hy
    simp [hx, hy]
  · intro φ hφ hc hsub i
    have hφLp : MemLp φ 2 (volume.restrict Ω) :=
      hφ.continuous.memLp_of_hasCompactSupport hc
    let e : Space n := EuclideanSpace.single i 1
    have hs : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
      (hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) => L e) (by simp)
    have hderivLp : MemLp (fun x => fderiv ℝ φ x e) 2 (volume.restrict Ω) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport hs
    have hgLp := hu.2.1.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hhLp := hv.2.1.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have huI : Integrable (fun x => u x * fderiv ℝ φ x e) (volume.restrict Ω) :=
      hu.1.integrable_mul hderivLp
    have hvI : Integrable (fun x => v x * fderiv ℝ φ x e) (volume.restrict Ω) :=
      hv.1.integrable_mul hderivLp
    have hgI : Integrable (fun x => (g x i) * φ x) (volume.restrict Ω) :=
      hgLp.integrable_mul hφLp
    have hhI : Integrable (fun x => (h x i) * φ x) (volume.restrict Ω) :=
      hhLp.integrable_mul hφLp
    simp only [PiLp.add_apply, add_mul]
    rw [integral_add huI hvI, integral_add hgI hhI,
      hu.2.2.2 φ hφ hc hsub i, hv.2.2.2 φ hφ hc hsub i, neg_add]

private theorem integrable_inner_of_memLp
    (hg : MemLp g 2 (volume.restrict Ω)) (hh : MemLp h 2 (volume.restrict Ω)) :
    Integrable (fun x => ⟪g x, h x⟫_ℝ) (volume.restrict Ω) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hh.toLp h)).congr
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- The first variation of the variational Poisson problem. -/
private theorem poisson_first_variation [IsFiniteMeasure (volume.restrict Ω)]
    (hu : isPoissonSolution Ω hole ε u g)
    (hv : admissible Ω (scaledHole ε hole) v h) :
    (∫ x in Ω, ⟪g x, h x⟫_ℝ) = ε ^ (n - 2) * (∫ x in Ω, v x) := by
  let A : ℝ := ∫ x in Ω, ‖g x‖ ^ 2
  let B : ℝ := ∫ x in Ω, ⟪g x, h x⟫_ℝ
  let C : ℝ := ∫ x in Ω, ‖h x‖ ^ 2
  let U : ℝ := ∫ x in Ω, u x
  let V : ℝ := ∫ x in Ω, v x
  let a : ℝ := ε ^ (n - 2)
  let f : ℝ → ℝ := fun t => A / 2 - a * U + (B - a * V) * t + C / 2 * t ^ 2
  have hg := hu.1.2.1
  have hh := hv.2.1
  have hgg := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hhh := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hgh := integrable_inner_of_memLp hg hh
  have huInt := hu.1.1.integrable (by norm_num)
  have hvInt := hv.1.integrable (by norm_num)
  have hf (t : ℝ) :
      energy Ω ε (fun x => u x + t * v x) (fun x => g x + t • h x) = f t := by
    have hnorm (x : Space n) :
        ‖g x + t • h x‖ ^ 2 = (‖g x‖ ^ 2 + (2 * t) * ⟪g x, h x⟫_ℝ) + t ^ 2 * ‖h x‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    unfold energy f
    simp_rw [hnorm]
    have hgt : Integrable (fun x => ‖g x‖ ^ 2 + (2 * t) * ⟪g x, h x⟫_ℝ)
        (volume.restrict Ω) := hgg.add (hgh.const_mul (2 * t))
    rw [integral_add hgt (hhh.const_mul (t ^ 2)),
      integral_add hgg (hgh.const_mul (2 * t)), integral_add huInt (hvInt.const_mul t)]
    simp only [integral_const_mul]
    unfold A B C U V a
    ring
  have hmin : IsMinOn f univ 0 := by
    refine isMinOn_univ_iff.mpr fun t => ?_
    have hft := hu.2 _ _ (admissible_add hu.1 (admissible_smul hv t))
    rw [hf] at hft
    have h0 : energy Ω ε u g = f 0 := by simpa using hf 0
    rwa [h0] at hft
  have hd : HasDerivAt f (B - a * V) 0 := by
    simpa [f, id, Pi.add_def] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (B - a * V)).const_add (A / 2 - a * U)).add
        (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (C / 2))
  exact sub_eq_zero.mp ((hmin.isLocalMin univ_mem).hasDerivAt_eq_zero hd)

/-- The Dirichlet energy equals the forcing coefficient times the integral of the solution. -/
private theorem poisson_energy_identity [IsFiniteMeasure (volume.restrict Ω)]
    (hu : isPoissonSolution Ω hole ε u g) :
    (∫ x in Ω, ‖g x‖ ^ 2) = ε ^ (n - 2) * (∫ x in Ω, u x) := by
  simpa only [real_inner_self_eq_norm_sq] using poisson_first_variation hu hu.1


private theorem finiteMeasure_restrict (hΩ : IsCompact (closure Ω)) :
    IsFiniteMeasure (volume.restrict Ω) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt (hΩ.measure_lt_top (μ := volume))

private theorem eventually_smul_image_subset {A : Set (Space n)}
    (hA : A ∈ 𝓝 (0 : Space n)) (hK : Bornology.IsBounded K) :
    ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, (fun x => ε • x) '' K ⊆ A := by
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK
  have hR' : (0 : ℝ) < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hR')] with t ht
  rintro _ ⟨x, hx, rfl⟩
  apply hrA
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
  calc
    t * ‖x‖ ≤ t * max R 1 :=
      mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left _ _)) ht.1.le
    _ < r := (lt_div_iff₀ hR').mp ht.2

private theorem integral_fderiv_apply_eq_zero {φ : Space n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (e : Space n) :
    (∫ x, fderiv ℝ φ x e) = 0 := by
  have hcont := (hφ.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : Space n => e))
  have hcs : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
    (hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) => L e) (by simp)
  have hd := hcont.integrable_of_hasCompactSupport (μ := volume) hcs
  have hφi := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Space n))) (f := fun _ => (1 : ℝ)) (g := φ) (v := e)
    (by simp) (by simpa using hd) (by simpa using hφi)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hφ.differentiable (by simp)) x)

private theorem admissible_component_indicator
    {A B : Set (Space n)} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcover : Ω = A ∪ B)
    (hK : K ⊆ A) [IsFiniteMeasure (volume.restrict Ω)] :
    admissible Ω K (B.indicator (fun _ => (1 : ℝ))) (fun _ => 0) := by
  classical
  have hBΩ : B ⊆ Ω := hcover ▸ subset_union_right
  have hmK : (B.indicator (fun _ => (1 : ℝ))) =ᵐ[volume.restrict K] fun _ => 0 := by
    have hKA : volume.restrict K ≤ volume.restrict A :=
      Measure.restrict_mono_set _ hK
    apply ae_mono hKA
    filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
    exact indicator_of_notMem (disjoint_left.mp hAB hx) _
  refine ⟨(memLp_const (1 : ℝ)).indicator hB.measurableSet, memLp_const 0, hmK, ?_⟩
  intro φ hφ hc hsub i
  let ψ := B.indicator φ
  let e : Space n := EuclideanSpace.single i 1
  have hnearOn {x : Space n} (hx : x ∈ B) : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [hB.eventually_mem hx] with y hy using indicator_of_mem hy _
  have hnearOff {x : Space n} (hx : x ∉ B) : ψ =ᶠ[𝓝 x] 0 := by
    by_cases hxA : x ∈ A
    · filter_upwards [hA.eventually_mem hxA] with y hy
      exact indicator_of_notMem (disjoint_left.mp hAB hy) _
    · have hxΩ : x ∉ Ω := by simp [hcover, hx, hxA]
      have hxφ : x ∉ tsupport φ := fun h => hxΩ (hsub h)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxφ] with y hy
      simp [ψ, show φ y = 0 from hy]
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ B
    · exact hφ.contDiffAt.congr_of_eventuallyEq (hnearOn hx)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hnearOff hx)
  have hcψ : HasCompactSupport ψ :=
    HasCompactSupport.intro hc fun x hx => by
      have hz : φ x = 0 := by
        by_contra h
        exact hx (subset_tsupport φ h)
      simp [ψ, hz]
  have hp (x : Space n) :
      B.indicator (fun _ => (1 : ℝ)) x * fderiv ℝ φ x e = fderiv ℝ ψ x e := by
    by_cases hx : x ∈ B
    · rw [(hnearOn hx).fderiv_eq (𝕜 := ℝ)]
      simp [hx]
    · rw [(hnearOff hx).fderiv_eq (𝕜 := ℝ)]
      simp [hx]
  change (∫ x in Ω, B.indicator (fun _ => (1 : ℝ)) x * fderiv ℝ φ x e) = _
  simp only [PiLp.zero_apply, zero_mul, integral_zero, neg_zero, hp]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_fderiv_apply_eq_zero hψ hcψ e
  · intro x hx
    have hxB : x ∉ B := fun h => hx (hBΩ h)
    rw [(hnearOff hxB).fderiv_eq (𝕜 := ℝ)]
    simp

/-- Existence of minimizers for all small positive scales forces the outer set to be connected. -/
private theorem preconnected_of_eventually_poisson {w : ℝ → Space n → ℝ}
    {G : ℝ → Space n → Space n} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hhole : IsCompact (closure hole)) (h0 : 0 ∈ Ω)
    (hw : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, isPoissonSolution Ω hole ε (w ε) (G ε)) :
    IsPreconnected Ω := by
  let := finiteMeasure_restrict hΩc
  have no_other_side {A B : Set (Space n)} (hA : IsOpen A) (hB : IsOpen B)
      (hAB : Disjoint A B) (hcover : Ω = A ∪ B) (h0A : 0 ∈ A) : B = ∅ := by
    by_contra hne
    have hBΩ : B ⊆ Ω := hcover ▸ subset_union_right
    have hBpos : 0 < (volume B).toReal :=
      ENNReal.toReal_pos (hB.measure_pos volume (nonempty_iff_ne_empty.mpr hne)).ne'
        ((measure_mono (hBΩ.trans subset_closure)).trans_lt
          (hΩc.measure_lt_top (μ := volume))).ne
    have he := eventually_smul_image_subset (hA.mem_nhds h0A) hhole.isBounded
    obtain ⟨t, ht, hε, hsol⟩ :=
      (eventually_mem_nhdsWithin.and (he.and hw)).exists
    have hvar := poisson_first_variation hsol
      (admissible_component_indicator hA hB hAB hcover hε)
    have hmass : (∫ x in Ω, B.indicator (fun _ => (1 : ℝ)) x) = (volume B).toReal := by
      rw [integral_indicator hB.measurableSet, Measure.restrict_restrict_of_subset hBΩ,
        integral_const]
      simp [measureReal_def]
    rw [hmass] at hvar
    have htpos : 0 < t ^ (n - 2) := pow_pos ht _
    exact (mul_pos htpos hBpos).ne' (by simpa using hvar.symm)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hcover hdisj
  have heq : Ω = (Ω ∩ A) ∪ (Ω ∩ B) := by
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.mpr hcover).symm
  have hd : Disjoint (Ω ∩ A) (Ω ∩ B) := by
    apply disjoint_left.mpr
    intro x hx hy
    have : x ∈ Ω ∩ (A ∩ B) := ⟨hx.1, hx.2, hy.2⟩
    simp [hdisj] at this
  rcases hcover h0 with h | h
  · left
    have he := no_other_side (hΩ.inter hA) (hΩ.inter hB) hd heq ⟨h0, h⟩
    simpa [he] using heq.subset
  · right
    have he := no_other_side (hΩ.inter hB) (hΩ.inter hA) hd.symm
      (heq.trans (union_comm _ _)) ⟨h0, h⟩
    simpa [he] using heq.subset


private theorem memLp_restrict_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : Space n → F} (hf : Continuous f) (hΩo : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) :
    MemLp f 2 (volume.restrict Ω) := by
  let := finiteMeasure_restrict hΩc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hΩc.image hf).isBounded
  refine MemLp.of_bound hf.aestronglyMeasurable R ?_
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
  exact hR (f x) ⟨x, subset_closure hx, rfl⟩

private noncomputable def smoothGradient (u : Space n → ℝ) (x : Space n) : Space n :=
  (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ u x)

private theorem norm_smoothGradient (u : Space n → ℝ) (x : Space n) :
    ‖smoothGradient u x‖ = ‖fderiv ℝ u x‖ :=
  (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _

private theorem admissible_of_contDiff (hu : ContDiff ℝ ∞ u)
    (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hK : MeasurableSet K)
    (hz : ∀ x ∈ K, u x = 0) :
    admissible Ω K u (smoothGradient u) := by
  have hud := hu.continuous_fderiv (by simp)
  have hg : Continuous (smoothGradient u) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp hud
  refine ⟨memLp_restrict_of_continuous hu.continuous hΩo hΩc,
    memLp_restrict_of_continuous hg hΩo hΩc, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hK] with x hx using hz x hx
  · intro φ hφ hc hsub i
    let e : Space n := EuclideanSpace.single i 1
    have hcoord (x : Space n) : (smoothGradient u x) i = fderiv ℝ u x e := by
      change (smoothGradient u x) i = fderiv ℝ u x (EuclideanSpace.single i 1)
      rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
      simp [smoothGradient]
    simp_rw [hcoord]
    change (∫ x in Ω, u x * fderiv ℝ φ x e) = -(∫ x in Ω, fderiv ℝ u x e * φ x)
    have hs₁ : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
      (hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) => L e) (by simp)
    have hdc (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
        Continuous (fun x => fderiv ℝ f x e) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => u x * fderiv ℝ φ x e),
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => fderiv ℝ u x e * φ x)]
    · apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · exact ((hdc u hu).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
      · exact (hu.continuous.mul (hdc φ hφ)).integrable_of_hasCompactSupport hs₁.mul_left
      · exact (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
      · exact fun x _ => (hu.differentiable (by simp)) x
      · exact fun x _ => (hφ.differentiable (by simp)) x
    · intro x hx
      have hx' : x ∉ tsupport φ := fun h => hx (hsub h)
      have hzφ : φ x = 0 := by
        by_contra h
        exact hx' (subset_tsupport φ h)
      simp [hzφ]
    · intro x hx
      have hx' : x ∉ tsupport φ := fun h => hx (hsub h)
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx']


private theorem scaled_test_fderiv {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (r c : ℝ) (x : Space n) :
    fderiv ℝ (fun y => c * (1 - φ (r • y))) x =
      (-c * r) • fderiv ℝ φ (r • x) := by
  have hd := (((hasFDerivAt_const (1 : ℝ) x).sub
    (((hφ.differentiable (by simp) (r • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul r))).const_smul c).fderiv
  change fderiv ℝ (fun y => c * (1 - φ (r • y))) x = _ at hd
  rw [hd]
  ext y
  simp [mul_assoc]

/-- Comparing with a scaled smooth test gives a lower bound on the total mass. -/
private theorem eventually_mass_ge_of_test {w : ℝ → Space n → ℝ} {G : ℝ → Space n → Space n}
    {φ : Space n → ℝ} (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hhole : IsCompact (closure hole)) (h0 : 0 ∈ Ω)
    (hw : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, isPoissonSolution Ω hole ε (w ε) (G ε))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h1 : ∀ x ∈ closure hole, φ x = 1) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0,
      2 * c * (volume Ω).toReal - c ^ 2 * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) - δ ≤
        ∫ x in Ω, w ε x := by
  let := finiteMeasure_restrict hΩc
  have hsupp := eventually_smul_image_subset (hΩo.mem_nhds h0) hc.isBounded
  have ha : Tendsto (fun t : ℝ => 2 * c * t ^ n * (∫ x, φ x))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) :=
      tendsto_id'.2 nhdsWithin_le_nhds
    have hh := (tendsto_const_nhds (x := 2 * c)).mul (hid.pow n)
    have hn' : n ≠ 0 := by omega
    simpa [zero_pow hn'] using hh.mul (tendsto_const_nhds (x := ∫ x, φ x))
  filter_upwards [hw, eventually_mem_nhdsWithin, hsupp, ha.eventually_lt_const hδ] with t ht ht0 hts he
  have ht0' : 0 < t := ht0
  let v : Space n → ℝ := fun x => c * (1 - φ (t⁻¹ • x))
  have hv : ContDiff ℝ ∞ v :=
    contDiff_const.mul (contDiff_const.sub (hφ.comp (contDiff_id.const_smul _)))
  have hK : MeasurableSet (scaledHole t hole) :=
    (hhole.image (continuous_const_smul t)).measurableSet
  have hz : ∀ x ∈ scaledHole t hole, v x = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    simp [v, inv_smul_smul₀ ht0'.ne', h1 x hx]
  have hvadm := admissible_of_contDiff hv hΩo hΩc hK hz
  have hvelim : ∀ x ∉ Ω, t⁻¹ • x ∉ tsupport φ := by
    intro x hx h
    exact hx (hts ⟨t⁻¹ • x, h, smul_inv_smul₀ ht0'.ne' x⟩)
  have htestmass : (∫ x in Ω, φ (t⁻¹ • x)) = t ^ n * (∫ x, φ x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg ht0'.le _),
      smul_eq_mul]
    intro x hx
    by_contra h
    exact hvelim x hx (subset_tsupport φ h)
  have hm : (∫ x in Ω, v x) = c * ((volume Ω).toReal - t ^ n * (∫ x, φ x)) := by
    have hmem : MemLp (fun x => φ (t⁻¹ • x)) 2 (volume.restrict Ω) :=
      memLp_restrict_of_continuous (hφ.continuous.comp (continuous_const_smul _)) hΩo hΩc
    simp only [v, integral_const_mul]
    rw [integral_sub (integrable_const 1) (hmem.integrable (by norm_num)), htestmass]
    simp [integral_const, measureReal_def]
  have htestGrad :
      (∫ x in Ω, ‖fderiv ℝ φ (t⁻¹ • x)‖ ^ 2) = t ^ n * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      Measure.integral_comp_inv_smul _ (fun x => ‖fderiv ℝ φ x‖ ^ 2),
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg ht0'.le _), smul_eq_mul]
    intro x hx
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (hvelim x hx)]
  have hgd (x : Space n) :
      ‖smoothGradient v x‖ ^ 2 = (c ^ 2 * (t⁻¹) ^ 2) * ‖fderiv ℝ φ (t⁻¹ • x)‖ ^ 2 := by
    rw [norm_smoothGradient, scaled_test_fderiv hφ]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hgscaled : (∫ x in Ω, ‖smoothGradient v x‖ ^ 2) =
      t ^ (n - 2) * c ^ 2 * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
    simp_rw [hgd]
    rw [integral_const_mul, htestGrad,
      show t ^ n = t ^ (n - 2) * t ^ 2 by rw [← pow_add, Nat.sub_add_cancel hn]]
    field_simp
  have hineq := ht.2 v _ hvadm
  unfold energy at hineq
  rw [poisson_energy_identity ht, hm, hgscaled] at hineq
  have hineq' :
      0 ≤ t ^ (n - 2) * ((∫ x in Ω, w t x) -
        (2 * c * (volume Ω).toReal - c ^ 2 * (∫ x, ‖fderiv ℝ φ x‖ ^ 2)
          - 2 * c * t ^ n * (∫ x, φ x))) := by
    linarith only [hineq]
  have ha' := nonneg_of_mul_nonneg_right hineq' (pow_pos ht0' _)
  linarith only [ha', he]


/-- A smooth saturation of the identity with an arbitrarily small derivative loss. -/
private theorem exists_smooth_saturation {k : ℝ} (hk : 1 < k) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ (∀ t ≥ 1, F t = 1) ∧
      ∀ t, ‖deriv F t‖ ≤ k := by
  let β := k⁻¹
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hβ0 : 0 < β := inv_pos.mpr hk0
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ hk
  let p : ℝ → ℝ := fun s => Real.smoothTransition ((1 - s) / (1 - β))
  have hp : ContDiff ℝ ∞ p :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hp0 (s : ℝ) : 0 ≤ p s := Real.smoothTransition.nonneg _
  have hp1 (s : ℝ) : p s ≤ 1 := Real.smoothTransition.le_one _
  have hpEq1 (s : ℝ) (hs : s ≤ β) : p s = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hβ1)).mpr (by linarith))
  have hpEq0 (s : ℝ) (hs : 1 ≤ s) : p s = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_nonneg.mpr hβ1.le))
  let D : ℝ := ∫ s in 0..1, p s
  have hD : β ≤ D := by
    have hleft : (∫ s in 0..β, p s) = β := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro s hs
        exact hpEq1 s ((uIcc_of_le hβ0.le ▸ hs).2)
    rw [← hleft]
    exact intervalIntegral.integral_mono_interval le_rfl hβ0.le hβ1.le
      (Eventually.of_forall hp0) (hp.continuous.intervalIntegrable _ _)
  have hD0 := hβ0.trans_le hD
  let F : ℝ → ℝ := fun t => (∫ s in 0..t, p s) / D
  have hFD (t : ℝ) : HasDerivAt F (p t / D) t :=
    (intervalIntegral.integral_hasDerivAt_right (hp.continuous.intervalIntegrable 0 t)
      hp.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hp.continuous.continuousAt).div_const D
  have hF' : deriv F = fun t => p t / D := funext fun t => (hFD t).deriv
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun t => (hFD t).differentiableAt, ?_⟩,
    by simp [F], ?_, ?_⟩
  · rw [hF']
    exact hp.div_const _
  · intro t ht
    have htail : (∫ s in 1..t, p s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        exact hpEq0 s ((uIcc_of_le ht ▸ hs).1)
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals (hp.continuous.intervalIntegrable 0 1)
      (hp.continuous.intervalIntegrable 1 t), htail, add_zero, div_self hD0.ne']
  · intro t
    rw [hF', Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hp0 t) hD0.le)]
    apply (div_le_iff₀ hD0).mpr
    exact (hp1 t).trans (by
      have h := (div_le_iff₀ hk0).mp (show 1 / k ≤ D by simpa [one_div, β] using hD)
      simpa [mul_comm] using h)

private theorem exists_capacity_test_of_compact (hK : IsCompact K) :
    ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let b : ContDiffBump (0 : Space n) := {
    rIn := max R 1
    rOut := max R 1 + 1
    rIn_pos := zero_lt_one.trans_le (le_max_right R 1)
    rIn_lt_rOut := lt_add_of_pos_right _ zero_lt_one
  }
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  intro x hx
  apply b.one_of_mem_closedBall
  simpa [b, Metric.mem_closedBall] using (hR x hx).trans (le_max_left R 1)

private theorem capacity_nonneg (K : Set (Space n)) : 0 ≤ capacity K := by
  apply Real.sInf_nonneg
  rintro _ ⟨φ, _, _, _, rfl⟩
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem exists_exact_capacity_test {b : ℝ}
    (hK : IsCompact K) (hb : capacity K < b) :
    ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x ∈ K, φ x = 1) ∧ (∫ x, ‖fderiv ℝ φ x‖ ^ 2) < b := by
  have hne : {r | ∃ φ : Space n → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x ∈ K, 1 ≤ φ x) ∧
        r = ∫ x, ‖fderiv ℝ φ x‖ ^ 2}.Nonempty := by
    obtain ⟨φ, hφ, hc, hφ1⟩ := exists_capacity_test_of_compact hK
    exact ⟨_, φ, hφ, hc, fun x hx => (hφ1 x hx).ge, rfl⟩
  obtain ⟨r, ⟨φ, hφ, hc, h1, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hb
  let E : ℝ := ∫ x, ‖fderiv ℝ φ x‖ ^ 2
  have hcE : Continuous (fun t : ℝ => t ^ 2 * E) :=
    (continuous_id.pow 2).mul continuous_const
  have hlim : Tendsto (fun t : ℝ => t ^ 2 * E) (𝓝[Ioi (1 : ℝ)] 1) (𝓝 E) := by
    simpa using (hcE.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨k, hk, hkE⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually_lt_const hr)).exists
  have hk' : 1 < k := hk
  obtain ⟨F, hF, h0, hs, hd⟩ := exists_smooth_saturation hk'
  have hφ' : ContDiff ℝ ∞ (F ∘ φ) := hF.comp hφ
  have hc' : HasCompactSupport (F ∘ φ) := hc.comp_left h0
  refine ⟨F ∘ φ, hφ', hc', fun x hx => hs _ (h1 x hx), ?_⟩
  have hdb (x : Space n) :
      ‖fderiv ℝ (F ∘ φ) x‖ ≤ k * ‖fderiv ℝ φ x‖ := by
    rw [fderiv_comp x (hF.differentiable (by simp) _) (hφ.differentiable (by simp) _)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [← norm_deriv_eq_norm_fderiv]
    exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
  have hIntegrable {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
    have hm : MemLp (fderiv ℝ f) 2 volume :=
      (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hle : (∫ x, ‖fderiv ℝ (F ∘ φ) x‖ ^ 2) ≤ k ^ 2 * E := by
    unfold E
    rw [← integral_const_mul]
    apply integral_mono (hIntegrable hφ' hc') ((hIntegrable hφ hc).const_mul _)
    intro x
    change ‖fderiv ℝ (F ∘ φ) x‖ ^ 2 ≤ k ^ 2 * ‖fderiv ℝ φ x‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdb x) 2
  exact hle.trans_lt hkE


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-351929.lean#L299
private theorem lpNorm_two_eq_sqrt_integral {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {f : X → F} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [ENNReal.toReal_ofNat, Real.rpow_natCast]

private theorem capacity_pos_of_open_subset {U : Set (Space n)}
    (hn : 2 < n) (hK : IsCompact K) (hUo : IsOpen U) (hUne : U.Nonempty) (hU : U ⊆ K) :
    0 < capacity K := by
  let d : ℝ := (2 : ℝ)⁻¹ - (n : ℝ)⁻¹
  have hd : 0 < d := sub_pos.mpr (by
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) < n by exact_mod_cast hn))
  let q : ℝ≥0 := Real.toNNReal d⁻¹
  have hq : (q : ℝ) = d⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hd.le)
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by
    have : (q : ℝ) ≠ 0 := by rw [hq]; exact inv_ne_zero hd.ne'
    exact ENNReal.coe_ne_zero.mpr (fun h => this (by simp [h]))
  let C : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) 2
  let D : ℝ := (C : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let f₀ := U.indicator (fun _ : Space n => (1 : ℝ))
  let A : ℝ := (eLpNorm f₀ (q : ℝ≥0∞) volume).toReal
  have hμU : 0 < volume U := hUo.measure_pos volume hUne
  have hμU' : volume U < ⊤ :=
    (measure_mono hU).trans_lt (hK.measure_lt_top (μ := volume))
  have hA : 0 < A := by
    unfold A f₀
    rw [eLpNorm_indicator_const hUo.measurableSet hq0 ENNReal.coe_ne_top,
      enorm_one, one_mul, ← ENNReal.toReal_rpow]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμU.ne' hμU'.ne) _
  have hne : {r | ∃ φ : Space n → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x ∈ K, 1 ≤ φ x) ∧
        r = ∫ x, ‖fderiv ℝ φ x‖ ^ 2}.Nonempty := by
    obtain ⟨φ, hφ, hc, hφ1⟩ := exists_capacity_test_of_compact hK
    exact ⟨_, φ, hφ, hc, fun x hx => (hφ1 x hx).ge, rfl⟩
  apply (sq_pos_of_pos (div_pos hA hD)).trans_le (le_csInf hne ?_)
  rintro _ ⟨φ, hφ, hc, hdom, rfl⟩
  have hSob : eLpNorm φ (q : ℝ≥0∞) volume ≤
      (C : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 2 volume := by
    simpa [C] using eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure (Space n)))
      (hφ.of_le (by simp) : ContDiff ℝ 1 φ) hc (p := (2 : ℝ≥0)) (p' := q) (by norm_num)
      (by rw [finrank_euclideanSpace_fin]; omega)
      (by rw [hq, inv_inv, finrank_euclideanSpace_fin]; simp [d])
  have hmon : eLpNorm f₀ (q : ℝ≥0∞) volume ≤ eLpNorm φ (q : ℝ≥0∞) volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ U
    · simpa [f₀, hx] using (hdom x (hU hx)).trans (le_abs_self (φ x))
    · simp [f₀, hx]
  have hm : MemLp (fderiv ℝ φ) 2 volume :=
    (hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.eLpNorm_ne_top)
    (hmon.trans hSob)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm hm.aestronglyMeasurable] at h
  have hA' : A / D ≤ lpNorm (fderiv ℝ φ) 2 volume := by
    apply (div_le_iff₀ hD).mpr
    calc
      A ≤ (C : ℝ) * lpNorm (fderiv ℝ φ) 2 volume := h
      _ ≤ lpNorm (fderiv ℝ φ) 2 volume * D := by
        rw [mul_comm (C : ℝ)]
        apply mul_le_mul_of_nonneg_left _ lpNorm_nonneg
        simp [D]
  rw [← Real.sq_sqrt (integral_nonneg (fun x : Space n => sq_nonneg ‖fderiv ℝ φ x‖)),
    ← lpNorm_two_eq_sqrt_integral hm]
  exact pow_le_pow_left₀ (div_nonneg hA.le hD.le) hA' 2


/-- The recovery bound with the exact Newtonian capacity as coefficient. -/
private theorem eventually_mass_ge_capacity {w : ℝ → Space n → ℝ} {G : ℝ → Space n → Space n}
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hhole : IsCompact (closure hole)) (h0 : 0 ∈ Ω)
    (hw : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, isPoissonSolution Ω hole ε (w ε) (G ε))
    (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0,
      2 * c * (volume Ω).toReal - c ^ 2 * capacity (closure hole) - δ ≤
        ∫ x in Ω, w ε x := by
  let β := (δ / 2) / (c ^ 2 + 1)
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨φ, hφ, hc, h1, he⟩ := exists_exact_capacity_test hhole
    (lt_add_of_pos_right (capacity (closure hole)) hβ)
  have hβ' : β * (c ^ 2 + 1) = δ / 2 := by
    exact div_mul_cancel₀ _ (by positivity)
  have hβ'' : c ^ 2 * β ≤ δ / 2 := by linarith only [hβ', hβ]
  have he' := mul_le_mul_of_nonneg_left he.le (sq_nonneg c)
  filter_upwards [eventually_mass_ge_of_test hn hΩo hΩc hhole h0 hw hφ hc h1 c
    (half_pos hδ)] with t ht
  linarith only [ht, he', hβ'']

private theorem integral_sub_const_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ x, (f x - c) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 * (μ univ).toReal := by
  have hf₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hf₁ := hf.integrable (by norm_num)
  have hsum : Integrable (fun x => f x ^ 2 + (-2 * c) * f x) μ :=
    hf₂.add (hf₁.const_mul (-2 * c))
  calc
    (∫ x, (f x - c) ^ 2 ∂μ) = ∫ x, (f x ^ 2 + (-2 * c) * f x) + c ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = _ := by
      rw [integral_add hsum (integrable_const _), integral_add hf₂ (hf₁.const_mul (-2 * c)),
        integral_const_mul, integral_const, smul_eq_mul, measureReal_def]
      ring

/-- It suffices to prove the sharp lower Rayleigh bound for the minimizers. -/
private theorem convergence_of_rayleigh {w : ℝ → Space n → ℝ} {G : ℝ → Space n → Space n}
    (hn : 2 < n) (hΩ : smoothBoundedDomain Ω) (hhole : smoothBoundedDomain hole)
    (h0 : 0 ∈ Ω) (h0hole : 0 ∈ hole)
    (hw : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, isPoissonSolution Ω hole ε (w ε) (G ε))
    (hR : ∀ b > (volume Ω).toReal / capacity (closure hole),
      ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0,
        ε ^ (n - 2) * (∫ x in Ω, (w ε x) ^ 2) ≤ b * ∫ x in Ω, ‖G ε x‖ ^ 2) :
    Tendsto
      (fun ε => lpNorm (fun x => w ε x - (volume Ω).toReal / capacity (closure hole))
        2 (volume.restrict Ω))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let := finiteMeasure_restrict hΩ.2.1
  let V := (volume Ω).toReal
  let C := capacity (closure hole)
  let c := V / C
  let M := fun t => ∫ x in Ω, w t x
  let Q := fun t => ∫ x in Ω, (w t x) ^ 2
  let R := fun t => ∫ x in Ω, (w t x - c) ^ 2
  have hV : 0 < V :=
    ENNReal.toReal_pos (hΩ.1.measure_pos volume ⟨0, h0⟩).ne'
      ((measure_mono subset_closure).trans_lt (hΩ.2.1.measure_lt_top (μ := volume))).ne
  have hC : 0 < C := capacity_pos_of_open_subset hn hhole.2.1 hhole.1 ⟨0, h0hole⟩ subset_closure
  have hc : 0 < c := div_pos hV hC
  have hcC : c * C = V := div_mul_cancel₀ _ hC.ne'
  have hvar {t : ℝ} (ht : isPoissonSolution Ω hole t (w t) (G t)) (a : ℝ) :
      (∫ x in Ω, (w t x - a) ^ 2) = Q t - 2 * a * M t + a ^ 2 * V := by
    simpa [Q, M, V] using integral_sub_const_sq ht.1.1 a
  have hMassNonneg : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, 0 ≤ M t := by
    filter_upwards [hw, eventually_mem_nhdsWithin] with t ht ht0
    have hi : 0 ≤ ∫ x in Ω, ‖G t x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    rw [poisson_energy_identity ht] at hi
    exact nonneg_of_mul_nonneg_right hi (pow_pos ht0 _)
  have hCS : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, (M t) ^ 2 ≤ V * Q t := by
    filter_upwards [hw] with t ht
    have hh := hvar ht (M t / V)
    have hnon : 0 ≤ ∫ x in Ω, (w t x - M t / V) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    rw [hh] at hnon
    have h1 : (M t / V) * V = M t := div_mul_cancel₀ _ hV.ne'
    have h2 : (M t / V) ^ 2 * V ^ 2 = (M t) ^ 2 := by rw [← mul_pow, h1]
    nlinarith only [h2, mul_nonneg hnon hV.le, congrArg (fun x => 2 * M t * x) h1]
  have hbQ (b : ℝ) (hb : c < b) : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, Q t ≤ b * M t := by
    filter_upwards [hw, hR b hb, eventually_mem_nhdsWithin] with t ht hb' ht0
    rw [poisson_energy_identity ht] at hb'
    have htpos : 0 < t := ht0
    have hbt : t ^ (n - 2) * Q t ≤ t ^ (n - 2) * (b * M t) := by
      simpa only [Q, M, mul_left_comm b] using hb'
    exact le_of_mul_le_mul_left hbt (pow_pos htpos (n - 2))
  have hM : Tendsto M (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (c * V)) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy
      filter_upwards [eventually_mass_ge_capacity hn.le hΩ.1 hΩ.2.1 hhole.2.1 h0 hw c
        (half_pos (sub_pos.mpr hy))] with t ht
      change 2 * c * V - c ^ 2 * C - (c * V - y) / 2 ≤ M t at ht
      have hpoly : c ^ 2 * C = c * V := by rw [sq, mul_assoc, hcC]
      rw [hpoly] at ht
      linarith only [ht, hy]
    · intro y hy
      have hlt : c < y / V := (lt_div_iff₀ hV).mpr hy
      obtain ⟨b, hb, hby⟩ := exists_between hlt
      have hy' := (lt_div_iff₀ hV).mp hby
      filter_upwards [hbQ b hb, hMassNonneg, hCS] with t ht ht0 htCS
      apply lt_of_le_of_lt ?_ hy'
      by_cases hMt : M t = 0
      · rw [hMt]
        exact mul_nonneg (hc.trans hb).le hV.le
      · have htCS' := htCS.trans (mul_le_mul_of_nonneg_left ht hV.le)
        apply le_of_mul_le_mul_right _ (lt_of_le_of_ne ht0 (Ne.symm hMt))
        simpa only [sq, mul_assoc, mul_left_comm b V] using htCS'
  have hR0 : Tendsto R (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy
      exact Eventually.of_forall fun t => hy.trans_le (integral_nonneg fun _ => sq_nonneg _)
    · intro y hy
      let b := c + y / 2 / (c * V)
      have hb : c < b := lt_add_of_pos_right _ (div_pos (half_pos hy) (mul_pos hc hV))
      have hb' : b * (c * V) = c * (c * V) + y / 2 := by
        unfold b
        rw [add_mul, div_mul_cancel₀ _ (mul_pos hc hV).ne']
      have hl : Tendsto (fun t => (b - 2 * c) * M t + c ^ 2 * V)
          (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((b - 2 * c) * (c * V) + c ^ 2 * V)) :=
        (tendsto_const_nhds.mul hM).add tendsto_const_nhds
      have hly : (b - 2 * c) * (c * V) + c ^ 2 * V < y := by
        linarith only [hb', hy]
      filter_upwards [hl.eventually_lt_const hly, hbQ b hb, hw] with t ht1 ht2 ht3
      change (∫ x in Ω, (w t x - c) ^ 2) < y
      rw [hvar ht3 c]
      linarith only [ht1, ht2]
  have hs := hR0.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards [hw] with t ht
  have hmem : MemLp (fun x => w t x - c) 2 (volume.restrict Ω) :=
    ht.1.1.sub (memLp_const c)
  simp [lpNorm_two_eq_sqrt_integral hmem, R, Real.norm_eq_abs, sq_abs, c, V, C]


private theorem fderiv_comp_dilation {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (r : ℝ) (x : Space n) :
    fderiv ℝ (fun y => φ (r • y)) x = r • fderiv ℝ φ (r • x) := by
  change fderiv ℝ (φ ∘ fun y => r • y) x = _
  rw [(((hφ.differentiable (by simp) (r • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul r)).fderiv]
  ext y
  simp

private theorem integral_fderiv_dilation_pow {φ : Space n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≤ n) :
    (∫ x, ‖fderiv ℝ (fun y => φ (t⁻¹ • y)) x‖ ^ k) =
      t ^ (n - k) * (∫ x, ‖fderiv ℝ φ x‖ ^ k) := by
  simp_rw [fderiv_comp_dilation hφ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_pow]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul _ (fun x => ‖fderiv ℝ φ x‖ ^ k),
    finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg ht.le _), smul_eq_mul,
    show t ^ n = t ^ (n - k) * t ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]
  have hcancel : (t⁻¹) ^ k * t ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
  calc
    _ = ((t⁻¹) ^ k * t ^ k) * (t ^ (n - k) * (∫ x, ‖fderiv ℝ φ x‖ ^ k)) := by ring
    _ = _ := by rw [hcancel, one_mul]

private noncomputable def capacityEnergies (K : Set (Space n)) : Set ℝ :=
  {r | ∃ φ : Space n → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x ∈ K, 1 ≤ φ x) ∧
      r = ∫ x, ‖fderiv ℝ φ x‖ ^ 2}

private theorem capacityEnergies_nonempty (hK : IsCompact K) :
    (capacityEnergies K).Nonempty := by
  obtain ⟨φ, hφ, hc, hφ1⟩ := exists_capacity_test_of_compact hK
  exact ⟨_, φ, hφ, hc, fun x hx => (hφ1 x hx).ge, rfl⟩

private theorem capacityEnergies_bddBelow (K : Set (Space n)) :
    BddBelow (capacityEnergies K) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨φ, _, _, _, rfl⟩
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem capacity_dilation (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (hK : IsCompact K) :
    capacity ((fun x => t • x) '' K) = t ^ (n - 2) * capacity K := by
  let a := t ^ (n - 2)
  have ha : 0 < a := pow_pos ht _
  let e : ℝ ≃o ℝ := OrderIso.mulLeft₀ a ha
  have he : capacityEnergies ((fun x => t • x) '' K) = e '' capacityEnergies K := by
    ext r
    constructor
    · rintro ⟨φ, hφ, hc, h1, rfl⟩
      let φ' : Space n → ℝ := fun x => φ (t • x)
      have hφ' : ContDiff ℝ ∞ φ' := hφ.comp (contDiff_id.const_smul t)
      refine ⟨_, ⟨φ', hφ', hc.comp_smul ht.ne', fun x hx => h1 _ ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      have hscaled : (∫ x, ‖fderiv ℝ φ' x‖ ^ 2) =
          a⁻¹ * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
        simpa [φ', a, inv_pow] using integral_fderiv_dilation_pow hφ (inv_pos.mpr ht) hn
      change a * (∫ x, ‖fderiv ℝ φ' x‖ ^ 2) = _
      rw [hscaled, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · rintro ⟨r, ⟨φ, hφ, hc, h1, rfl⟩, rfl⟩
      let φ' : Space n → ℝ := fun x => φ (t⁻¹ • x)
      have hφ' : ContDiff ℝ ∞ φ' := hφ.comp (contDiff_id.const_smul t⁻¹)
      refine ⟨φ', hφ', hc.comp_smul (inv_ne_zero ht.ne'), ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        simpa [φ', inv_smul_smul₀ ht.ne'] using h1 x hx
      · exact (integral_fderiv_dilation_pow hφ ht hn).symm
  change sInf (capacityEnergies ((fun x => t • x) '' K)) = e (sInf (capacityEnergies K))
  rw [he, e.map_csInf' (capacityEnergies_nonempty hK) (capacityEnergies_bddBelow K)]


private theorem norm_finsetSum_pow_of_disjoint {m : ℕ} {L : ℕ → Space n →L[ℝ] ℝ}
    (hn : n ≠ 0)
    (hL : ∀ i j, i < j → L i = 0 ∨ L j = 0) :
    ‖∑ i ∈ Finset.range m, L i‖ ^ n = ∑ i ∈ Finset.range m, ‖L i‖ ^ n := by
  classical
  by_cases h : ∃ i ∈ Finset.range m, L i ≠ 0
  · obtain ⟨i, hi, hLi⟩ := h
    have hother (j : ℕ) (hji : j ≠ i) : L j = 0 := by
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact (hL j i hlt).resolve_right hLi
      · exact (hL i j hgt).resolve_left hLi
    have hsum : (∑ j ∈ Finset.range m, L j) = L i :=
      Finset.sum_eq_single_of_mem i hi fun j _ hji => hother j hji
    have hsum' : (∑ j ∈ Finset.range m, ‖L j‖ ^ n) = ‖L i‖ ^ n :=
      Finset.sum_eq_single_of_mem i hi fun j _ hji => by simp [hother j hji, hn]
    rw [hsum, hsum']
  · push Not at h
    have hsum : (∑ i ∈ Finset.range m, L i) = 0 := Finset.sum_eq_zero h
    have hsum' : (∑ i ∈ Finset.range m, ‖L i‖ ^ n) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi, hn]
    simp [hsum, hsum', hn]

/-- A point has zero critical Dirichlet energy capacity. The derivatives of the
scaled bumps have disjoint annular supports, so averaging makes the energy small. -/
private theorem exists_cutoff_small_critical_energy (hn : 2 ≤ n)
    (hΩo : IsOpen Ω) (h0 : 0 ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : Space n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ᶠ x in 𝓝 (0 : Space n), χ x = 1) ∧
      (∫ x, ‖fderiv ℝ χ x‖ ^ n) < δ := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds h0)
  let R := r / 3
  have hR : 0 < R := by dsimp [R]; positivity
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  let ρ : ℕ → ℝ := fun i => R * (1 / 3 : ℝ) ^ i
  have hρ (i : ℕ) : 0 < ρ i := mul_pos hR (pow_pos (by norm_num) i)
  have hρant : Antitone ρ := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hR.le
  have hρsep {i j : ℕ} (hij : i < j) : 2 * ρ j < ρ i := by
    have hj := hρant (show i + 1 ≤ j from hij)
    have hs : ρ (i + 1) = ρ i / 3 := by
      simp only [ρ, pow_succ]
      ring
    rw [hs] at hj
    linarith only [hj, hρ i]
  have hρR (i : ℕ) : ρ i ≤ R := by simpa [ρ] using hρant (Nat.zero_le i)
  let B (i : ℕ) (x : Space n) : ℝ := b ((ρ i)⁻¹ • x)
  have hB (i : ℕ) : ContDiff ℝ ∞ (B i) := b.contDiff.comp (contDiff_id.const_smul _)
  have hBs (i : ℕ) : HasCompactSupport (B i) := b.hasCompactSupport.comp_smul (inv_ne_zero (hρ i).ne')
  have hB01 (i : ℕ) (x : Space n) : 0 ≤ B i x ∧ B i x ≤ 1 := ⟨b.nonneg, b.le_one⟩
  have hNorm (i : ℕ) (x : Space n) : ‖(ρ i)⁻¹ • x‖ = ‖x‖ / ρ i := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ i).le), div_eq_inv_mul]
  have hB1 (i : ℕ) {x : Space n} (hx : ‖x‖ ≤ ρ i) : B i x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, hNorm]
    exact (div_le_iff₀ (hρ i)).mpr (by simpa [b] using hx)
  have hB0 (i : ℕ) {x : Space n} (hx : 2 * ρ i < ‖x‖) : B i x = 0 := by
    by_contra h
    have hs : (ρ i)⁻¹ • x ∈ Function.support (b : Space n → ℝ) := h
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, hNorm] at hs
    have hh := (div_lt_iff₀ (hρ i)).mp hs
    exact hx.not_gt (by simpa [b] using hh)
  have hDzero (i : ℕ) {x : Space n} (hx : ‖x‖ < ρ i ∨ 2 * ρ i < ‖x‖) :
      fderiv ℝ (B i) x = 0 := by
    have hDb : fderiv ℝ (b : Space n → ℝ) ((ρ i)⁻¹ • x) = 0 := by
      rcases hx with hlt | hgt
      · have hmem : (ρ i)⁻¹ • x ∈ Metric.ball 0 b.rIn := by
          rw [Metric.mem_ball, dist_zero_right, hNorm]
          exact (div_lt_iff₀ (hρ i)).mpr (by simpa [b] using hlt)
        have he : (b : Space n → ℝ) =ᶠ[𝓝 ((ρ i)⁻¹ • x)] fun _ => 1 := by
          filter_upwards [Metric.isOpen_ball.eventually_mem hmem] with y hy
          exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        rw [he.fderiv_eq (𝕜 := ℝ)]
        simp
      · apply fderiv_of_notMem_tsupport
        rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right, hNorm]
        exact not_le.mpr ((lt_div_iff₀ (hρ i)).mpr (by simpa [b] using hgt))
    change fderiv ℝ (fun y => b ((ρ i)⁻¹ • y)) x = 0
    rw [fderiv_comp_dilation b.contDiff, hDb, smul_zero]
  let E : ℝ := ∫ x, ‖fderiv ℝ (b : Space n → ℝ) x‖ ^ n
  have hE : 0 ≤ E := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (E / δ))
  have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  let χ : Space n → ℝ := fun x => (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, B i x
  have hχ : ContDiff ℝ ∞ χ := by
    apply contDiff_const.mul
    simpa only [Finset.sum_apply] using
      (ContDiff.sum (s := Finset.range m) fun i _ => hB i)
  have hχzero {x : Space n} (hx : x ∉ Metric.closedBall 0 (2 * R)) : χ x = 0 := by
    have hlt : 2 * R < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hx
    unfold χ
    rw [Finset.sum_eq_zero fun i _ => hB0 i ((mul_le_mul_of_nonneg_left (hρR i) (by norm_num)).trans_lt hlt),
      mul_zero]
  have hχsupp : tsupport χ ⊆ Metric.closedBall 0 (2 * R) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra h
    exact hx (hχzero h)
  refine ⟨χ, hχ, HasCompactSupport.intro (isCompact_closedBall _ _) (fun _ => hχzero),
    hχsupp.trans ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply hr
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    apply hx.trans_lt
    dsimp [R]
    linarith
  · intro x
    have hlo : 0 ≤ ∑ i ∈ Finset.range m, B i x :=
      Finset.sum_nonneg fun i _ => (hB01 i x).1
    have hhi : (∑ i ∈ Finset.range m, B i x) ≤ m := by
      calc
        _ ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (hB01 i x).2
        _ = _ := by simp
    exact ⟨mul_nonneg (inv_nonneg.mpr hm0.le) hlo,
      (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hm0.le)).trans_eq (inv_mul_cancel₀ hm0.ne')⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Space n) (hρ m)] with x hx
    have hx' : ‖x‖ ≤ ρ m := by
      simpa [Metric.mem_closedBall] using Metric.ball_subset_closedBall hx
    unfold χ
    have hone : (∑ i ∈ Finset.range m, B i x) = ∑ _i ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => hB1 i (hx'.trans (hρant (Finset.mem_range.mp hi).le))
    simp [hone, hm0.ne']
  · have hDχ (x : Space n) : fderiv ℝ χ x = (m : ℝ)⁻¹ •
        ∑ i ∈ Finset.range m, fderiv ℝ (B i) x := by
      have hd (i : ℕ) (_ : i ∈ Finset.range m) : DifferentiableAt ℝ (B i) x :=
        (hB i).differentiable (by simp) x
      have hsum := HasFDerivAt.fun_sum (fun i hi => (hd i hi).hasFDerivAt)
      exact (hsum.const_smul ((m : ℝ)⁻¹)).fderiv
    have hDdis (x : Space n) (i j : ℕ) (hij : i < j) :
        fderiv ℝ (B i) x = 0 ∨ fderiv ℝ (B j) x = 0 := by
      by_cases hlt : ‖x‖ < ρ i
      · exact Or.inl (hDzero i (Or.inl hlt))
      · exact Or.inr (hDzero j (Or.inr ((hρsep hij).trans_le (not_lt.mp hlt))))
    have hpow (x : Space n) :
        ‖fderiv ℝ χ x‖ ^ n =
          (m : ℝ)⁻¹ ^ n * ∑ i ∈ Finset.range m, ‖fderiv ℝ (B i) x‖ ^ n := by
      rw [hDχ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm0.le), mul_pow,
        norm_finsetSum_pow_of_disjoint hn0 (hDdis x)]
    have hInt (i : ℕ) (_ : i ∈ Finset.range m) :
        Integrable (fun x => ‖fderiv ℝ (B i) x‖ ^ n) := by
      have hcs : HasCompactSupport (fun x => ‖fderiv ℝ (B i) x‖ ^ n) :=
        ((hBs i).fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) => ‖L‖ ^ n)
          (by simp [hn0])
      exact (((hB i).continuous_fderiv (by simp)).norm.pow n).integrable_of_hasCompactSupport hcs
    have hEn (i : ℕ) : (∫ x, ‖fderiv ℝ (B i) x‖ ^ n) = E := by
      simpa [B, E] using integral_fderiv_dilation_pow b.contDiff (hρ i) (le_refl n)
    calc
      (∫ x, ‖fderiv ℝ χ x‖ ^ n) =
          (m : ℝ)⁻¹ ^ n * ((m : ℝ) * E) := by
        simp_rw [hpow]
        rw [integral_const_mul, integral_finsetSum _ hInt]
        simp [hEn]
      _ ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * E) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (inv_nonneg.mpr hm0.le) (inv_le_one_of_one_le₀ hm1.le) hn)
          (mul_nonneg hm0.le hE)
      _ = E / m := by field_simp
      _ < δ := by
        have hmd : E / δ < m := (le_max_right _ _).trans_lt hm
        rw [div_lt_iff₀ hm0, mul_comm]
        exact (div_lt_iff₀ hδ).mp hmd


private def hasWeakGradientOn (Ω : Set (Space n)) (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin n,
      (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, (g x i) * φ x)

private theorem smoothGradient_apply (f : Space n → ℝ) (x : Space n) (i : Fin n) :
    (smoothGradient f x) i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
  simp [smoothGradient]

private theorem memLp_of_zero_off {F : Type*} [NormedAddCommGroup F]
    {f : Space n → F} {p : ℝ≥0∞} (hΩ : MeasurableSet Ω)
    (hf : MemLp f p (volume.restrict Ω)) (hz : ∀ x ∉ Ω, f x = 0) : MemLp f p volume := by
  have hi : MemLp (Ω.indicator f) p volume := (memLp_indicator_iff_restrict hΩ).mpr hf
  apply MemLp.ae_eq _ hi
  filter_upwards [] with x
  by_cases hx : x ∈ Ω <;> simp [hx, hz]

private theorem weakGradientOn_const_sub [IsFiniteMeasure (volume.restrict Ω)]
    (hu : MemLp u 2 (volume.restrict Ω)) (hw : hasWeakGradientOn Ω u g) (c : ℝ) :
    hasWeakGradientOn Ω (fun x => c - u x) (-g) := by
  intro φ hφ hc hsub i
  let e : Space n := EuclideanSpace.single i 1
  let d : Space n → ℝ := fun x => fderiv ℝ φ x e
  have hd : Continuous d := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport d :=
    (hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) => L e) (by simp)
  have hdLp : MemLp d 2 (volume.restrict Ω) := hd.memLp_of_hasCompactSupport hdc
  have huI : Integrable (fun x => u x * d x) (volume.restrict Ω) := hu.integrable_mul hdLp
  have hd0 : (∫ x in Ω, d x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_fderiv_apply_eq_zero hφ hc e
    · intro x hx
      have hx' : x ∉ tsupport φ := fun h => hx (hsub h)
      simp [d, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx']
  have hweak := hw φ hφ hc hsub i
  change (∫ x in Ω, u x * d x) = _ at hweak
  change (∫ x in Ω, (c - u x) * d x) = _
  simp_rw [sub_mul]
  rw [integral_sub ((hdLp.integrable (by norm_num)).const_mul c) huI,
    integral_const_mul, hd0, mul_zero, zero_sub, hweak]
  simp [Pi.neg_apply, PiLp.neg_apply, neg_mul, integral_neg]

/-- A smooth cutoff supported inside the domain gives a global weak gradient. -/
private theorem weakGradient_cutoff {χ : Space n → ℝ} (hΩ : MeasurableSet Ω)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hw : hasWeakGradientOn Ω u g) :
    let U : Space n → ℝ := fun x => χ x * u x
    let H : Space n → Space n := fun x => χ x • g x + u x • smoothGradient χ x
    HasCompactSupport U ∧ MemLp U 2 volume ∧ MemLp H 2 volume ∧ hasWeakGradientOn univ U H := by
  let U : Space n → ℝ := fun x => χ x * u x
  let H : Space n → Space n := fun x => χ x • g x + u x • smoothGradient χ x
  have hU0 (x : Space n) (hx : x ∉ Ω) : χ x = 0 := by
    by_contra h
    exact hx (hs (subset_tsupport χ h))
  have hfd0 (x : Space n) (hx : x ∉ Ω) : fderiv ℝ χ x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))
  have hH0 (x : Space n) (hx : x ∉ Ω) : H x = 0 := by
    simp [H, hU0 x hx, smoothGradient, hfd0 x hx]
  have hχLp : MemLp χ ∞ (volume.restrict Ω) := hχ.continuous.memLp_of_hasCompactSupport hc
  have hgradc : Continuous (smoothGradient χ) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have hgradsupp : HasCompactSupport (smoothGradient χ) :=
    (hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) =>
      (InnerProductSpace.toDual ℝ (Space n)).symm L)
      (by simp)
  have hgradLp : MemLp (smoothGradient χ) ∞ (volume.restrict Ω) :=
    hgradc.memLp_of_hasCompactSupport hgradsupp
  have hULp : MemLp U 2 (volume.restrict Ω) := hu.smul hχLp
  have hHLp : MemLp H 2 (volume.restrict Ω) :=
    (hg.smul hχLp).add (hgradLp.smul hu)
  change HasCompactSupport U ∧ MemLp U 2 volume ∧ MemLp H 2 volume ∧ hasWeakGradientOn univ U H
  refine ⟨hc.mul_right, memLp_of_zero_off hΩ hULp (fun x hx => by simp [U, hU0 x hx]),
    memLp_of_zero_off hΩ hHLp hH0, ?_⟩
  intro φ hφ hφc _ i
  simp only [setIntegral_univ]
  let e : Space n := EuclideanSpace.single i 1
  let dχ : Space n → ℝ := fun x => fderiv ℝ χ x e
  let dφ : Space n → ℝ := fun x => fderiv ℝ φ x e
  have hd (f : Space n → ℝ) (hf : ContDiff ℝ ∞ f) :
      Continuous (fun x => fderiv ℝ f x e) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc {f : Space n → ℝ} (hf : HasCompactSupport f) :
      HasCompactSupport (fun x => fderiv ℝ f x e) :=
    (hf.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) => L e) (by simp)
  have hdχ : Continuous dχ := hd χ hχ
  have hdφ : Continuous dφ := hd φ hφ
  have hI1 : Integrable (fun x => u x * (χ x * dφ x)) (volume.restrict Ω) :=
    hu.integrable_mul ((hχ.continuous.mul hdφ).memLp_of_hasCompactSupport hc.mul_right :
      MemLp (fun x => χ x * dφ x) 2 (volume.restrict Ω))
  have hI2 : Integrable (fun x => u x * (dχ x * φ x)) (volume.restrict Ω) :=
    hu.integrable_mul ((hdχ.mul hφ.continuous).memLp_of_hasCompactSupport (hdc hc).mul_right :
      MemLp (fun x => dχ x * φ x) 2 (volume.restrict Ω))
  have hgLp := hg.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hI3 : Integrable (fun x => (g x i) * (χ x * φ x)) (volume.restrict Ω) :=
    hgLp.integrable_mul ((hχ.continuous.mul hφ.continuous).memLp_of_hasCompactSupport hc.mul_right :
      MemLp (fun x => χ x * φ x) 2 (volume.restrict Ω))
  have Hweak := hw (fun x => χ x * φ x) (hχ.mul hφ) hc.mul_right
    ((tsupport_mul_subset_left (f := χ) (g := φ)).trans hs) i
  have hD (x : Space n) :
      fderiv ℝ (fun y => χ y * φ y) x e = χ x * dφ x + dχ x * φ x := by
    change fderiv ℝ (χ * φ) x e = _
    rw [fderiv_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp [dχ, dφ, mul_comm]
  change (∫ x in Ω, u x * fderiv ℝ (fun y => χ y * φ y) x e) = _ at Hweak
  simp_rw [hD, mul_add] at Hweak
  rw [integral_add hI1 hI2] at Hweak
  change (∫ x, U x * dφ x) = -(∫ x, (H x i) * φ x)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => U x * dφ x),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => (H x i) * φ x)]
  · have hleft (x : Space n) : U x * dφ x = u x * (χ x * dφ x) := by
      simp [U, mul_left_comm, mul_assoc]
    have hright (x : Space n) :
        (H x i) * φ x = (g x i) * (χ x * φ x) + u x * (dχ x * φ x) := by
      simp only [H, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smoothGradient_apply, dχ]
      ring
    simp_rw [hleft, hright]
    rw [integral_add hI3 hI2]
    linarith only [Hweak]
  · intro x hx
    simp [hH0 x hx]
  · intro x hx
    simp [U, hU0 x hx]


private theorem lpNorm_le_of_measure_le {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ ν : Measure X} {f : X → F} {p : ℝ≥0∞}
    (hμν : μ ≤ ν) (hf : MemLp f p ν) : lpNorm f p μ ≤ lpNorm f p ν := by
  rw [← toReal_eLpNorm (hf.mono_measure hμν).aestronglyMeasurable,
    ← toReal_eLpNorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hμν)

private theorem exists_cutoff_small_gradient_norm (hn : 2 ≤ n)
    (hΩo : IsOpen Ω) (h0 : 0 ∈ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ χ : Space n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ᶠ x in 𝓝 (0 : Space n), χ x = 1) ∧
      MemLp (smoothGradient χ) (n : ℝ≥0∞) volume ∧
      lpNorm (smoothGradient χ) (n : ℝ≥0∞) volume ≤ η := by
  obtain ⟨χ, hχ, hc, hs, hrange, hone, he⟩ :=
    exists_cutoff_small_critical_energy hn hΩo h0 (pow_pos hη n)
  have hgradc : Continuous (smoothGradient χ) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have hgradsupp : HasCompactSupport (smoothGradient χ) :=
    (hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) =>
      (InnerProductSpace.toDual ℝ (Space n)).symm L) (by simp)
  have hgLp : MemLp (smoothGradient χ) (n : ℝ≥0∞) volume :=
    hgradc.memLp_of_hasCompactSupport hgradsupp
  refine ⟨χ, hχ, hc, hs, hrange, hone, hgLp, ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hn0) (by simp)
    hgLp.aestronglyMeasurable]
  simp_rw [norm_smoothGradient, ENNReal.toReal_natCast, Real.rpow_natCast]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hηr : (η ^ n) ^ (n : ℝ)⁻¹ = η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, mul_inv_cancel₀ hn'.ne', Real.rpow_one]
  exact ((Real.rpow_lt_rpow (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)) he
    (inv_pos.mpr hn')).trans_eq hηr).le

private theorem lpNorm_smul_le_of_holder {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] {f : X → ℝ} {G : X → F}
    (hf : MemLp f p μ) (hG : MemLp G q μ) :
    lpNorm (f • G) r μ ≤ lpNorm f p μ * lpNorm G q μ := by
  have hfg : MemLp (f • G) r μ := hG.smul hf
  rw [← toReal_eLpNorm hfg.aestronglyMeasurable, ← toReal_eLpNorm hf.aestronglyMeasurable,
    ← toReal_eLpNorm hG.aestronglyMeasurable, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hG.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hG.aestronglyMeasurable hf.aestronglyMeasurable)


/-- The compactly supported weak test formulation of the capacity lower bound. -/
private def weakCapacityBound (K : Set (Space n)) : Prop :=
  ∀ (v : Space n → ℝ) (H : Space n → Space n) (m : ℝ),
    HasCompactSupport v → HasCompactSupport H → MemLp v 2 volume → MemLp H 2 volume →
    hasWeakGradientOn univ v H → (v =ᵐ[volume.restrict K] fun _ => m) →
    m ^ 2 * capacity K ≤ ∫ x, ‖H x‖ ^ 2

private theorem capacity_energy_estimate {q : ℝ≥0∞} [ENNReal.HolderTriple q (n : ℝ≥0∞) 2]
    [IsFiniteMeasure (volume.restrict Ω)] {S : Set (Space n)} {χ : Space n → ℝ} {m A η : ℝ}
    (hS : S ⊆ Ω) (hΩ : MeasurableSet Ω) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ S) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcv : ∀ x ∈ K, χ x = 1) (hKm : MeasurableSet K)
    (hgLp : MemLp (smoothGradient χ) (n : ℝ≥0∞) volume)
    (hη : lpNorm (smoothGradient χ) (n : ℝ≥0∞) volume ≤ η)
    (hw : admissible Ω K u g)
    (hm : MemLp (fun x => m - u x) q (volume.restrict S)) (hA : 0 ≤ A)
    (hP : lpNorm (fun x => m - u x) q (volume.restrict S) ≤
      A * lpNorm g 2 (volume.restrict Ω))
    (hCap : weakCapacityBound K) :
    m ^ 2 * capacity K ≤ (1 + η * A) ^ 2 * ∫ x in Ω, ‖g x‖ ^ 2 := by
  let μ := volume.restrict Ω
  let v : Space n → ℝ := fun x => m - u x
  let U : Space n → ℝ := fun x => χ x * v x
  let H : Space n → Space n := fun x => χ x • (-g x) + v x • smoothGradient χ x
  have hv : MemLp v 2 μ := (memLp_const m).sub hw.1
  have hvweak := weakGradientOn_const_sub hw.1 hw.2.2.2 m
  obtain ⟨hUs, hULp, hHLp, hweak⟩ :=
    weakGradient_cutoff hΩ hχ hc (hs.trans hS) hv hw.2.1.neg hvweak
  change MemLp H 2 volume at hHLp
  have hu0 : U =ᵐ[volume.restrict K] fun _ => m := by
    filter_upwards [hw.2.2.1, ae_restrict_mem hKm] with x hx hxK
    change u x = 0 at hx
    simp [U, v, hcv x hxK, hx]
  have hHχ : Function.support H ⊆ tsupport χ := by
    intro x hx
    by_contra hxt
    have hzx : χ x = 0 := by
      by_contra hz
      exact hxt (subset_tsupport χ hz)
    have hzD : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
    exact hx (by simp [H, hzx, smoothGradient, hzD])
  have hHcs : HasCompactSupport H := HasCompactSupport.intro hc fun x hx => by
    by_contra h
    exact hx (hHχ h)
  have hCap' : m ^ 2 * capacity K ≤ ∫ x, ‖H x‖ ^ 2 :=
    hCap U H m hUs hHcs hULp hHLp hweak hu0
  have hHrestrict : lpNorm H 2 volume = lpNorm H 2 μ := by
    rw [← toReal_eLpNorm hHLp.aestronglyMeasurable,
      ← toReal_eLpNorm (hHLp.restrict Ω).aestronglyMeasurable]
    rw [eLpNorm_restrict_eq_of_support_subset (hHχ.trans (hs.trans hS))]
  have hgmask : MemLp (fun x => χ x • (-g x)) 2 μ :=
    hw.2.1.neg.smul (hχ.continuous.memLp_of_hasCompactSupport (p := ∞) hc)
  have hp1 : lpNorm (fun x => χ x • (-g x)) 2 μ ≤ lpNorm g 2 μ := by
    rw [← lpNorm_norm hw.2.1.aestronglyMeasurable]
    apply lpNorm_mono_real hw.2.1.norm
    intro x
    rw [norm_smul, Real.norm_of_nonneg (h01 x).1, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2
  have hg' : lpNorm (smoothGradient χ) (n : ℝ≥0∞) (volume.restrict S) ≤ η :=
    (lpNorm_le_of_measure_le Measure.restrict_le_self hgLp).trans hη
  have hProdS : Function.support (v • smoothGradient χ) ⊆ S := by
    intro x hx
    by_contra hxS
    have hxχ : x ∉ tsupport χ := fun h => hxS (hs h)
    apply hx
    simp [smoothGradient, fderiv_of_notMem_tsupport ℝ hxχ]
  have hProd : MemLp (v • smoothGradient χ) 2 (volume.restrict S) := (hgLp.restrict S).smul hm
  have hProdR : MemLp (v • smoothGradient χ) 2 μ := by
    have hχLp : MemLp (smoothGradient χ) ⊤ μ :=
      ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
        (hχ.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
        ((hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) =>
          (InnerProductSpace.toDual ℝ (Space n)).symm L) (by simp))
    exact hχLp.smul hv
  have hp2 : lpNorm (v • smoothGradient χ) 2 μ ≤ (A * lpNorm g 2 μ) * η := by
    rw [← toReal_eLpNorm hProdR.aestronglyMeasurable,
      ← eLpNorm_restrict_eq_of_support_subset (μ := μ) hProdS,
      Measure.restrict_restrict_of_subset hS, toReal_eLpNorm hProd.aestronglyMeasurable]
    exact (lpNorm_smul_le_of_holder hm (hgLp.restrict S)).trans
      (mul_le_mul hP hg' lpNorm_nonneg (mul_nonneg hA lpNorm_nonneg))
  have hHbound : lpNorm H 2 volume ≤ (1 + η * A) * lpNorm g 2 μ := by
    rw [hHrestrict]
    calc
      _ ≤ lpNorm (fun x => χ x • (-g x)) 2 μ + lpNorm (v • smoothGradient χ) 2 μ :=
        lpNorm_add_le hgmask (by norm_num)
      _ ≤ lpNorm g 2 μ + (A * lpNorm g 2 μ) * η := add_le_add hp1 hp2
      _ = _ := by ring
  have hnorm2 {F : Type} [NormedAddCommGroup F] {μ' : Measure (Space n)}
      {f : Space n → F} (hf : MemLp f 2 μ') :
      (lpNorm f 2 μ') ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ' := by
    rw [lpNorm_two_eq_sqrt_integral hf, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  have hnormG : (lpNorm g 2 μ) ^ 2 = ∫ x in Ω, ‖g x‖ ^ 2 := hnorm2 hw.2.1
  calc
    _ ≤ (lpNorm H 2 volume) ^ 2 := hCap'.trans_eq (hnorm2 hHLp).symm
    _ ≤ ((1 + η * A) * lpNorm g 2 μ) ^ 2 :=
      pow_le_pow_left₀ lpNorm_nonneg hHbound 2
    _ = _ := by rw [mul_pow, hnormG]

/-- The critical estimate is needed only in a fixed neighborhood of the hole. -/
private def poincareSobolevBound (Ω : Set (Space n)) (q : ℝ≥0∞) : Prop :=
  ∃ (S : Set (Space n)) (A : ℝ), IsOpen S ∧ 0 ∈ S ∧ S ⊆ Ω ∧ 0 ≤ A ∧
    ∀ (u : Space n → ℝ) (g : Space n → Space n),
      MemLp u 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
      hasWeakGradientOn Ω u g →
      let m := (∫ x in Ω, u x) / (volume Ω).toReal
      let v := fun x => m - u x
      MemLp v q (volume.restrict S) ∧
        lpNorm v q (volume.restrict S) ≤ A * lpNorm g 2 (volume.restrict Ω) ∧
        lpNorm v 2 (volume.restrict Ω) ≤ A * lpNorm g 2 (volume.restrict Ω)

/-- Poincaré–Sobolev and the weak capacity bound imply the sharp Rayleigh estimate. -/
private theorem rayleigh_of_weakCapacityBound {q : ℝ≥0∞} [ENNReal.HolderTriple q (n : ℝ≥0∞) 2]
    {w : ℝ → Space n → ℝ} {G : ℝ → Space n → Space n}
    (hn : 2 < n) (hΩ : smoothBoundedDomain Ω) (hhole : smoothBoundedDomain hole)
    (h0 : 0 ∈ Ω) (h0hole : 0 ∈ hole)
    (hw : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, isPoissonSolution Ω hole ε (w ε) (G ε))
    (hPS : poincareSobolevBound Ω q)
    (hCap : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, weakCapacityBound (scaledHole ε hole)) :
    ∀ b > (volume Ω).toReal / capacity (closure hole),
      ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0,
        ε ^ (n - 2) * (∫ x in Ω, (w ε x) ^ 2) ≤ b * ∫ x in Ω, ‖G ε x‖ ^ 2 := by
  let := finiteMeasure_restrict hΩ.2.1
  obtain ⟨S, A, hSo, h0S, hSΩ, hA, hP⟩ := hPS
  let V := (volume Ω).toReal
  let C := capacity (closure hole)
  let c := V / C
  have hV : 0 < V :=
    ENNReal.toReal_pos (hΩ.1.measure_pos volume ⟨0, h0⟩).ne'
      ((measure_mono subset_closure).trans_lt (hΩ.2.1.measure_lt_top (μ := volume))).ne
  have hC : 0 < C := capacity_pos_of_open_subset hn hhole.2.1 hhole.1 ⟨0, h0hole⟩ subset_closure
  have hcpos : 0 < c := div_pos hV hC
  have hcC : c * C = V := div_mul_cancel₀ _ hC.ne'
  intro b hb
  have hlim : Tendsto (fun η : ℝ => c * (1 + η * A) ^ 2) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 c) := by
    have hcont : Continuous (fun η : ℝ => c * (1 + η * A) ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hηb⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually_lt_const hb)).exists
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1, hLpχ, hηχ⟩ :=
    exists_cutoff_small_gradient_norm hn.le hSo h0S hη
  have hnear := eventually_smul_image_subset (A := {x | χ x = 1}) hχ1 hhole.2.1.isBounded
  let D := 1 + η * A
  have hcoef : Tendsto (fun t : ℝ => c * D ^ 2 + t ^ (n - 2) * A ^ 2)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (c * D ^ 2)) := by
    have hcont : Continuous (fun t : ℝ => c * D ^ 2 + t ^ (n - 2) * A ^ 2) := by fun_prop
    have hn' : n - 2 ≠ 0 := by omega
    simpa [zero_pow hn'] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hw, hCap, hnear, hcoef.eventually_lt_const hηb, eventually_mem_nhdsWithin]
    with t ht htCap hχK htCoef ht0
  let m := (∫ x in Ω, w t x) / V
  let a := t ^ (n - 2)
  let E := ∫ x in Ω, ‖G t x‖ ^ 2
  let Q := ∫ x in Ω, (w t x) ^ 2
  let R := ∫ x in Ω, (m - w t x) ^ 2
  have ht0' : 0 < t := ht0
  have ha : 0 ≤ a := (pow_pos ht0' _).le
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hmV : m * V = ∫ x in Ω, w t x := div_mul_cancel₀ _ hV.ne'
  obtain ⟨hmq, hmP, hmP₂⟩ := hP (w t) (G t) ht.1.1 ht.1.2.1 ht.1.2.2.2
  have hKm : MeasurableSet (scaledHole t hole) :=
    (hhole.2.1.image (continuous_const_smul t)).measurableSet
  have hsCap : capacity (scaledHole t hole) = a * C := capacity_dilation hn.le ht0' hhole.2.1
  have hmCap := capacity_energy_estimate hSΩ hΩ.1.measurableSet hχ hχc hχs hχ01
    (fun x hx => hχK hx) hKm hLpχ hηχ ht.1 hmq hA hmP htCap
  change m ^ 2 * capacity (scaledHole t hole) ≤ D ^ 2 * E at hmCap
  rw [hsCap] at hmCap
  have hRm : Q = m ^ 2 * V + R := by
    have h := integral_sub_const_sq ht.1.1 m
    rw [Measure.restrict_apply_univ, ← hmV] at h
    have hR' : R = ∫ x in Ω, (w t x - m) ^ 2 := by
      unfold R
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    rw [← hR'] at h
    linarith only [h]
  have hR0 : 0 ≤ R := integral_nonneg (fun _ => sq_nonneg _)
  have hv₂ : MemLp (fun x => m - w t x) 2 (volume.restrict Ω) := (memLp_const m).sub ht.1.1
  have hR₂ : R ≤ A ^ 2 * E := by
    have h := pow_le_pow_left₀ lpNorm_nonneg hmP₂ 2
    rw [mul_pow, lpNorm_two_eq_sqrt_integral ht.1.2.1, Real.sq_sqrt hE,
      lpNorm_two_eq_sqrt_integral hv₂] at h
    simp_rw [Real.norm_eq_abs, sq_abs] at h
    rw [Real.sq_sqrt hR0] at h
    exact h
  have hmean : a * (m ^ 2 * V) ≤ c * D ^ 2 * E := by
    calc
      _ = c * (m ^ 2 * (a * C)) := by rw [← hcC]; ring
      _ ≤ c * (D ^ 2 * E) := mul_le_mul_of_nonneg_left hmCap hcpos.le
      _ = _ := by ring
  calc
    a * Q = a * (m ^ 2 * V) + a * R := by rw [hRm, mul_add]
    _ ≤ c * D ^ 2 * E + a * (A ^ 2 * E) := add_le_add hmean (mul_le_mul_of_nonneg_left hR₂ ha)
    _ = (c * D ^ 2 + a * A ^ 2) * E := by ring
    _ ≤ b * E := mul_le_mul_of_nonneg_right htCoef.le hE


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-495807.lean#L567
/-- Near a regular boundary point there is a fixed inward translation
that carries the local closure a distance proportional to the step into the set. -/
private theorem inward_ball_of_smoothBoundary {p : Space n} (hΩ : smoothBoundedDomain Ω)
    (hp : p ∈ frontier Ω) :
    ∃ (d : Space n) (r κ : ℝ), 0 < r ∧ 0 < κ ∧
      ∀ x ∈ closure Ω, dist x p < r → ∀ t ∈ Ioo (0 : ℝ) r,
        Metric.closedBall (x + t • d) (κ * t) ⊆ Ω := by
  obtain ⟨V, φ, hV, hpV, hφ, _, hL0, hlocal⟩ := hΩ.2.2 p hp
  let L := fderiv ℝ φ p
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    apply hL0
    ext w
    exact h w
  let d : Space n := (-(L w)⁻¹) • w
  have hd : L d = -1 := by
    simp [d, hw]
  let κ := (4 * (‖L‖ + 1))⁻¹
  let β := (4 * (‖d‖ + 1))⁻¹
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith only [norm_nonneg L]
  have hβ : 0 < β := by dsimp [β]; positivity
  have hκL : ‖L‖ * κ ≤ 1 / 4 := by
    unfold κ
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ) * (‖L‖ + 1))).mpr
    linarith
  have hβd : β * (‖d‖ + 1) = 1 / 4 := by
    unfold β
    field_simp
  have hstrict : HasStrictFDerivAt φ L p :=
    (hφ.contDiffAt (hV.mem_nhds hpV)).hasStrictFDerivAt (by simp)
  have hb := hstrict.isLittleO.bound hβ
  rw [nhds_prod_eq] at hb
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hb
  obtain ⟨R, hR, hwithin⟩ := Metric.eventually_nhds_iff.mp
    (hP.and (hQ.and (hV.eventually_mem hpV)))
  let r := R / (2 * (‖d‖ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrHalf : r ≤ R / 2 := by
    have hd1 : 1 ≤ ‖d‖ + 1 := by linarith only [norm_nonneg d]
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * (‖d‖ + 1))).mpr
    have h := mul_le_mul_of_nonneg_left hd1 hR.le
    linarith
  have hrprod : (‖d‖ + 1) * r = R / 2 := by
    unfold r
    field_simp
  have hclosure (x : Space n) (hx : x ∈ closure Ω) (hxV : x ∈ V) : φ x ≤ 0 := by
    by_contra! hpos
    have hcont : Tendsto φ (𝓝 x) (𝓝 (φ x)) :=
      (hφ.contDiffAt (hV.mem_nhds hxV)).continuousAt
    have hgt : ∀ᶠ y in 𝓝 x, 0 < φ y := hcont (Ioi_mem_nhds hpos)
    have hneigh : {y | y ∈ V ∧ 0 < φ y} ∈ 𝓝 x :=
      (hV.eventually_mem hxV).and hgt
    obtain ⟨y, hy, hyΩ⟩ := mem_closure_iff_nhds.mp hx _ hneigh
    have hy' : y ∈ {z ∈ V | φ z < 0} := hlocal ▸ ⟨hyΩ, hy.1⟩
    exact hy.2.not_gt hy'.2
  refine ⟨d, r, κ, hr, hκ, ?_⟩
  intro x hx hxp t ht y hy
  have ht0 : 0 < t := ht.1
  let z := y - (x + t • d)
  have hz : ‖z‖ ≤ κ * t := by simpa [z, Metric.mem_closedBall, dist_eq_norm] using hy
  have hsplit : y - x = t • d + z := by dsimp [z]; abel
  have hdist : ‖y - x‖ ≤ (‖d‖ + 1) * t := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have hh := mul_le_mul_of_nonneg_right hκ1 ht0.le
    linarith only [hz, hh]
  have hdiff : dist y x < R / 2 := by
    rw [dist_eq_norm, ← hrprod]
    exact hdist.trans_lt (mul_lt_mul_of_pos_left ht.2 (by positivity))
  have hxR : dist x p < R := hxp.trans_le (hrHalf.trans (by linarith))
  have hyR : dist y p < R := (dist_triangle _ _ _).trans_lt (by linarith [hxp, hrHalf])
  have hxParts := hwithin hxR
  have hyParts := hwithin hyR
  have herr := hPQ hyParts.1 hxParts.2.1
  change ‖φ y - φ x - L (y - x)‖ ≤ β * ‖y - x‖ at herr
  have herr' : φ y - φ x - L (y - x) ≤ t / 4 := by
    calc
      _ ≤ ‖φ y - φ x - L (y - x)‖ := le_abs_self _
      _ ≤ β * ‖y - x‖ := herr
      _ ≤ β * ((‖d‖ + 1) * t) := mul_le_mul_of_nonneg_left hdist hβ.le
      _ = _ := by rw [← mul_assoc, hβd]; ring
  have hLz : L z ≤ t / 4 := by
    calc
      _ ≤ ‖L z‖ := le_abs_self _
      _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (κ * t) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = (‖L‖ * κ) * t := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hκL ht0.le]
  rw [hsplit, map_add, map_smul, hd, smul_eq_mul] at herr'
  have hyφ : φ y < 0 := by linarith only [hclosure x hx hxParts.2.2, herr', hLz, ht0]
  have hymem : y ∈ Ω ∩ V := hlocal.symm ▸ ⟨hyParts.2.2, hyφ⟩
  exact hymem.1


open scoped Convolution

-- Source: https://github.com/openai/math/blob/main/lean/OAI/Analysis/BernoulliCone/SobolevCalculus.lean#L1053
private theorem smoothGradient_convolution_of_support {κ : Space n → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hU : MemLp u 2 volume) (hG : MemLp g 2 volume) (hweak : hasWeakGradientOn Ω u g)
    (x : Space n) (hx : tsupport (fun y => κ (x - y)) ⊆ Ω) :
    smoothGradient (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  have hlocu : LocallyIntegrable u volume := hU.locallyIntegrable (by norm_num)
  have hlocg : LocallyIntegrable g volume := hG.locallyIntegrable (by norm_num)
  have hκ₁ : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  have hder := hκc.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hlocu hκ₁ x
  have heq : u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] κ =
      κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := convolution_flip _
  rw [heq] at hder
  apply PiLp.ext
  intro i
  rw [smoothGradient_apply, hder.fderiv,
    convolution_precompR_apply _ hlocu (hκc.fderiv ℝ) (hκ.continuous_fderiv (by simp))]
  let e : Space n := EuclideanSpace.single i 1
  let ψ : Space n → ℝ := fun y => κ (x - y)
  have hψ : ContDiff ℝ ∞ ψ := hκ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hκc.comp_homeomorph (Homeomorph.subLeft x)
  have hd (y : Space n) : fderiv ℝ ψ y e = -(fderiv ℝ κ (x - y) e) := by
    have hd' := (hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    change HasFDerivAt ψ _ y at hd'
    rw [hd'.fderiv]
    simp
  have hw := hweak ψ hψ hψc hx i
  change (∫ y in Ω, u y * fderiv ℝ ψ y e) = -(∫ y in Ω, (g y i) * ψ y) at hw
  have hψ0 (y : Space n) (hy : y ∉ Ω) : y ∉ tsupport ψ := fun hs => hy (hx hs)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      simp [fderiv_of_notMem_tsupport ℝ (hψ0 y hy)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have hz : ψ y = 0 := by by_contra h; exact hψ0 y hy (subset_tsupport _ h)
      simp [hz])] at hw
  simp only [hd, mul_neg, integral_neg] at hw
  have hi := hκc.convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hlocg hκ.continuous x
  have hi' : Integrable (fun y => κ (x - y) • g y) volume := hi
  rw [convolution_lsmul_swap]
  change _ = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ y, κ (x - y) • g y)
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi']
  calc
    _ = ∫ y, u y * fderiv ℝ κ (x - y) e := by
      simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp [e, mul_comm]
    _ = ∫ y, (g y i) * κ (x - y) := neg_injective hw
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      change (g y i) * κ (x - y) = _
      rw [map_smul, smul_eq_mul]
      ac_rfl

private theorem smoothGradient_convolution {κ : Space n → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hU : MemLp u 2 volume) (hG : MemLp g 2 volume) (hweak : hasWeakGradientOn univ u g)
    (x : Space n) :
    smoothGradient (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x :=
  smoothGradient_convolution_of_support hκ hκc hU hG hweak x (subset_univ _)

private theorem normed_convolution_eq_of_ae_const {φ : ContDiffBump (0 : Space n)}
    {s : Set (Space n)} {f : Space n → ℝ} {m : ℝ} {x : Space n}
    (hs : MeasurableSet s) (hf : f =ᵐ[volume.restrict s] fun _ => m)
    (hx : Metric.ball x φ.rOut ⊆ s) :
    (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = m := by
  classical
  let f' : Space n → ℝ := fun y => if y ∈ s then m else f y
  have hconst := (ae_restrict_iff' hs).mp hf
  have hf' : f =ᵐ[volume] f' := by
    filter_upwards [hconst] with y hy
    by_cases h : y ∈ s
    · simpa [f', h] using hy h
    · simp [f', h]
  rw [convolution_congr _ (EventuallyEq.rfl) hf']
  have hxe : x ∈ s := hx (Metric.mem_ball_self φ.rOut_pos)
  rw [φ.normed_convolution_eq_right]
  · simp [f', hxe]
  · intro y hy
    simp [f', hx hy, hxe]


private def approximatesPair (u : Space n → ℝ) (g : Space n → Space n)
    (f : ℕ → Space n → ℝ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j)) ∧
  Tendsto (fun j => eLpNorm (fun x => f j x - u x) 2 volume) atTop (𝓝 0) ∧
  Tendsto (fun j => eLpNorm (fun x => smoothGradient (f j) x - g x) 2 volume) atTop (𝓝 0)

private theorem eLpNorm_shifted_sub_tendsto {F : Type*} [NormedAddCommGroup F]
    {u : Space n → F} {f : ℕ → Space n → F} {a : ℕ → Space n} (hu : MemLp u 2 volume)
    (hf : ∀ j, MemLp (f j) 2 volume)
    (ht : Tendsto a atTop (𝓝 0))
    (hconv : Tendsto (fun j => eLpNorm (fun x => f j x - u x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => f j (x - a j) - u x) 2 volume) atTop (𝓝 0) := by
  have huShift := (CapacityMollification.eLpNorm_translate_tendsto hu).comp ht
  have hsum := hconv.add huShift
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => bot_le
  · apply Eventually.of_forall
    intro j
    let v : Space n → F := fun x => f j (x - a j) - u (x - a j)
    let w : Space n → F := fun x => u (x - a j) - u x
    have hv : MemLp v 2 volume :=
      ((hf j).sub hu).comp_measurePreserving (measurePreserving_sub_right volume (a j))
    have hw : MemLp w 2 volume :=
      (hu.comp_measurePreserving (measurePreserving_sub_right volume (a j))).sub hu
    have hvEq : eLpNorm v 2 volume = eLpNorm (fun x => f j x - u x) 2 volume := by
      change eLpNorm ((f j - u) ∘ fun x => x - a j) 2 volume = eLpNorm (f j - u) 2 volume
      exact eLpNorm_comp_measurePreserving ((hf j).sub hu).aestronglyMeasurable
        (measurePreserving_sub_right volume (a j))
    calc
      _ = eLpNorm (v + w) 2 volume := by
        congr 1
        funext x
        change f j (x - a j) - u x =
          (f j (x - a j) - u (x - a j)) + (u (x - a j) - u x)
        abel
      _ ≤ eLpNorm v 2 volume + eLpNorm w 2 volume :=
        eLpNorm_add_le hv.aestronglyMeasurable hw.aestronglyMeasurable (by norm_num)
      _ = _ := by rw [hvEq]; rfl

private theorem smoothGradient_add_const {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (a x : Space n) :
    smoothGradient (fun y => f (y + a)) x = smoothGradient f (x + a) := by
  have hd := ((hf.differentiable (by simp) (x + a)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).add_const a)
  change HasFDerivAt (fun y => f (y + a)) _ x at hd
  simp [smoothGradient, hd.fderiv]

private noncomputable def inwardStep (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem inwardStep_pos (j : ℕ) : 0 < inwardStep j := by
  unfold inwardStep
  positivity

private theorem inwardStep_tendsto : Tendsto inwardStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def inwardBump (n j : ℕ) : ContDiffBump (0 : Space n) where
  rIn := inwardStep j ^ 2 / 2
  rOut := inwardStep j ^ 2
  rIn_pos := by positivity [inwardStep_pos j]
  rIn_lt_rOut := by linarith only [pow_pos (inwardStep_pos j) 2]

private theorem local_plateau_approximation {S : Set (Space n)} {m r κ : ℝ} {d : Space n}
    (hK : MeasurableSet K) (hconst : u =ᵐ[volume.restrict K] fun _ => m)
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (huc : HasCompactSupport u) (hgc : HasCompactSupport g) (hweak : hasWeakGradientOn univ u g)
    (hr : 0 < r) (hκ : 0 < κ)
    (hin : ∀ x ∈ S, ∀ t ∈ Ioo (0 : ℝ) r, Metric.closedBall (x + t • d) (κ * t) ⊆ K) :
    ∃ f : ℕ → Space n → ℝ, approximatesPair u g f ∧ ∀ᶠ j in atTop, EqOn (f j) (fun _ => m) S := by
  let B := inwardBump n
  let U (j : ℕ) := (B j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let G (j : ℕ) := (B j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  let f (j : ℕ) (x : Space n) := U j (x + inwardStep j • d)
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) :=
    (B j).hasCompactSupport_normed.contDiff_convolution_left _ (B j).contDiff_normed
      (hu.locallyIntegrable (by norm_num))
  have hUC (j : ℕ) : HasCompactSupport (U j) :=
    (B j).hasCompactSupport_normed.convolution _ huc
  have hLPu (j : ℕ) : MemLp (U j) 2 volume :=
    CapacityMollification.memLp_convolution (B j).continuous_normed (B j).hasCompactSupport_normed hu huc
  have hLPg (j : ℕ) : MemLp (G j) 2 volume :=
    CapacityMollification.memLp_convolution (B j).continuous_normed (B j).hasCompactSupport_normed hg hgc
  have hB : Tendsto (fun j => (B j).rOut) atTop (𝓝 0) := by
    simpa [B, inwardBump] using inwardStep_tendsto.pow 2
  have ht : Tendsto (fun j => -(inwardStep j • d)) atTop (𝓝 (0 : Space n)) := by
    simpa using (inwardStep_tendsto.smul (tendsto_const_nhds (x := d))).neg
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact ⟨(hU j).comp (contDiff_id.add contDiff_const),
      (hUC j).comp_homeomorph (Homeomorph.addRight (inwardStep j • d))⟩
  · have ht' := eLpNorm_shifted_sub_tendsto hu hLPu ht
      (CapacityMollification.eLpNorm_convolution_sub_tendsto hB hu huc)
    simpa [f, sub_neg_eq_add] using ht'
  · have hd (j : ℕ) (x : Space n) : smoothGradient (f j) x = G j (x + inwardStep j • d) := by
      rw [show f j = (fun y => U j (y + inwardStep j • d)) from rfl, smoothGradient_add_const (hU j)]
      exact smoothGradient_convolution (B j).contDiff_normed (B j).hasCompactSupport_normed hu hg hweak _
    simp_rw [hd]
    have ht' := eLpNorm_shifted_sub_tendsto hg hLPg ht
      (CapacityMollification.eLpNorm_convolution_sub_tendsto hB hg hgc)
    simpa [sub_neg_eq_add] using ht'
  · filter_upwards [inwardStep_tendsto.eventually_lt_const hr, inwardStep_tendsto.eventually_lt_const hκ]
      with j hj hjκ
    intro x hx
    have hsub := hin x hx (inwardStep j) ⟨inwardStep_pos j, hj⟩
    apply normed_convolution_eq_of_ae_const hK hconst
    refine Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall ?_).trans hsub)
    change inwardStep j ^ 2 ≤ κ * inwardStep j
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hjκ.le (inwardStep_pos j).le


private theorem eLpNorm_add_tendsto_zero {F : Type*} [NormedAddCommGroup F]
    {f g : ℕ → Space n → F}
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hg : ∀ j, AEStronglyMeasurable (g j) volume)
    (hf0 : Tendsto (fun j => eLpNorm (f j) 2 volume) atTop (𝓝 0))
    (hg0 : Tendsto (fun j => eLpNorm (g j) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j + g j) 2 volume) atTop (𝓝 0) := by
  have h0 := hf0.add hg0
  rw [zero_add] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun j => eLpNorm_add_le (hf j) (hg j) (by norm_num))

private theorem eLpNorm_tendsto_zero_of_le_mul {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {f : ℕ → Space n → F} {g : ℕ → Space n → G}
    (C : ℝ≥0) (h : ∀ j x, ‖f j x‖ ≤ (C : ℝ) * ‖g j x‖)
    (hg : Tendsto (fun j => eLpNorm (g j) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) 2 volume) atTop (𝓝 0) := by
  have hbig := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hg (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hbig
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbig
    (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro j
  have hb : ∀ᵐ x ∂(volume : Measure (Space n)), ‖f j x‖₊ ≤ C * ‖g j x‖₊ :=
    Eventually.of_forall fun x => by exact_mod_cast h j x
  simpa only [ENNReal.smul_def, smul_eq_mul] using
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hb 2

private theorem smoothGradient_add_patch {f v χ : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (hχ : ContDiff ℝ ∞ χ) (x : Space n) :
    smoothGradient (fun y => f y + χ y * (v y - f y)) x =
      smoothGradient f x + χ x • (smoothGradient v x - smoothGradient f x) +
        (v x - f x) • smoothGradient χ x := by
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, smoothGradient_apply]
  change fderiv ℝ (f + χ * (v - f)) x (EuclideanSpace.single i 1) = _
  have hd : DifferentiableAt ℝ (χ * (v - f)) x :=
    (hχ.mul (hv.sub hf)).differentiable (by simp) x
  have hsub : DifferentiableAt ℝ (v - f) x :=
    (hv.sub hf).differentiable (by simp) x
  rw [fderiv_add (hf.differentiable (by simp) x) hd,
    fderiv_mul (hχ.differentiable (by simp) x) hsub,
    fderiv_sub (hv.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp only [add_apply, sub_apply, smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem continuous_smoothGradient {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (smoothGradient φ) :=
  (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (hφ.continuous_fderiv (by simp))

private theorem hasCompactSupport_smoothGradient {φ : Space n → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (smoothGradient φ) :=
  (hc.fderiv ℝ).comp_left (g := fun (L : Space n →L[ℝ] ℝ) =>
      (InnerProductSpace.toDual ℝ (Space n)).symm L) (by simp)

private theorem exists_bound_of_smoothGradient {χ : Space n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ C : ℝ≥0, ∀ x, ‖smoothGradient χ x‖ ≤ (C : ℝ) := by
  have hc := hasCompactSupport_smoothGradient hχc
  have hct := continuous_smoothGradient hχ
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hc.image hct).isBounded
  refine ⟨(max R 0).toNNReal, fun x => ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right R 0)]
  by_cases hx : x ∈ tsupport (smoothGradient χ)
  · exact (hR _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · have hz : smoothGradient χ x = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    simp [hz]

set_option maxHeartbeats 1000000 in
private theorem approximatesPair_patch {f v : ℕ → Space n → ℝ} {χ : Space n → ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hf : approximatesPair u g f) (hv : approximatesPair u g v)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ01 : ∀ x, ‖χ x‖ ≤ 1) :
    approximatesPair u g (fun j x => f j x + χ x * (v j x - f j x)) := by
  obtain ⟨hfs, hfu, hfg⟩ := hf
  obtain ⟨hvs, hvu, hvg⟩ := hv
  have hFLp (j : ℕ) : MemLp (f j) 2 volume :=
    (hfs j).1.continuous.memLp_of_hasCompactSupport (hfs j).2
  have hVLp (j : ℕ) : MemLp (v j) 2 volume :=
    (hvs j).1.continuous.memLp_of_hasCompactSupport (hvs j).2
  have hFGLp (j : ℕ) : MemLp (smoothGradient (f j)) 2 volume :=
    (continuous_smoothGradient (hfs j).1).memLp_of_hasCompactSupport
      (hasCompactSupport_smoothGradient (hfs j).2)
  have hVGLp (j : ℕ) : MemLp (smoothGradient (v j)) 2 volume :=
    (continuous_smoothGradient (hvs j).1).memLp_of_hasCompactSupport
      (hasCompactSupport_smoothGradient (hvs j).2)
  have hdiff {F : Type} [NormedAddCommGroup F] {J : Space n → F} {a b : ℕ → Space n → F}
      (hJ : MemLp J 2 volume) (ha : ∀ j, MemLp (a j) 2 volume) (hb : ∀ j, MemLp (b j) 2 volume)
      (ha0 : Tendsto (fun j => eLpNorm (a j - J) 2 volume) atTop (𝓝 0))
      (hb0 : Tendsto (fun j => eLpNorm (b j - J) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (a j - b j) 2 volume) atTop (𝓝 0) := by
    have hb0' : Tendsto (fun j => eLpNorm (J - b j) 2 volume) atTop (𝓝 0) := by
      simp_rw [eLpNorm_sub_comm J]
      exact hb0
    have ht := eLpNorm_add_tendsto_zero
      (fun j => ((ha j).sub hJ).aestronglyMeasurable)
      (fun j => (hJ.sub (hb j)).aestronglyMeasurable) ha0 hb0'
    simpa only [sub_add_sub_cancel] using ht
  have hvf := hdiff (J := u) (a := v) (b := f) hu hVLp hFLp hvu hfu
  have hvgf := hdiff (J := g) (a := fun j => smoothGradient (v j))
    (b := fun j => smoothGradient (f j)) hg hVGLp hFGLp hvg hfg
  have hχMul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ → Space n → F}
      (h : Tendsto (fun j => eLpNorm (a j) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (fun x => χ x • a j x) 2 volume) atTop (𝓝 0) := by
    apply eLpNorm_tendsto_zero_of_le_mul 1 _ h
    intro j x
    rw [norm_smul, NNReal.coe_one, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact ⟨(hfs j).1.add (hχ.mul ((hvs j).1.sub (hfs j).1)),
      (hfs j).2.add hc.mul_right⟩
  · have ht := eLpNorm_add_tendsto_zero
      (f := fun j => f j - u) (g := fun j x => χ x * (v j x - f j x))
      (fun j => ((hFLp j).sub hu).aestronglyMeasurable)
      (fun j => hχ.continuous.aestronglyMeasurable.smul ((hVLp j).sub (hFLp j)).aestronglyMeasurable)
      hfu (hχMul (a := fun j => v j - f j) hvf)
    have he (j : ℕ) : (fun x => f j x + χ x * (v j x - f j x) - u x) =
        (f j - u) + (fun x => χ x * (v j x - f j x)) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    simp_rw [he]
    exact ht
  · obtain ⟨C, hC⟩ := exists_bound_of_smoothGradient hχ hc
    have hχg : Tendsto (fun j => eLpNorm
        (fun x => (v j x - f j x) • smoothGradient χ x) 2 volume) atTop (𝓝 0) := by
      apply eLpNorm_tendsto_zero_of_le_mul C _ hvf
      intro j x
      simp only [norm_smul, Pi.sub_apply]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    have ha (j : ℕ) : AEStronglyMeasurable (smoothGradient (f j) - g) volume :=
      ((hFGLp j).sub hg).aestronglyMeasurable
    have hb (j : ℕ) : AEStronglyMeasurable
        (fun x => χ x • (smoothGradient (v j) x - smoothGradient (f j) x)) volume :=
      hχ.continuous.aestronglyMeasurable.smul ((hVGLp j).sub (hFGLp j)).aestronglyMeasurable
    have hd (j : ℕ) : AEStronglyMeasurable
        (fun x => (v j x - f j x) • smoothGradient χ x) volume :=
      ((hVLp j).sub (hFLp j)).aestronglyMeasurable.smul (continuous_smoothGradient hχ).aestronglyMeasurable
    have ht := eLpNorm_add_tendsto_zero (fun j => (ha j).add (hb j)) hd
      (eLpNorm_add_tendsto_zero ha hb hfg (hχMul hvgf)) hχg
    have he (j : ℕ) :
        (fun x => smoothGradient (fun y => f j y + χ y * (v j y - f j y)) x - g x) =
          ((smoothGradient (f j) - g) + (fun x => χ x •
            (smoothGradient (v j) x - smoothGradient (f j) x))) +
          (fun x => (v j x - f j x) • smoothGradient χ x) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, smoothGradient_add_patch (hfs j).1 (hvs j).1 hχ]
      abel
    simp_rw [he]
    exact ht


private theorem local_inward_cover (hΩ : smoothBoundedDomain Ω) {p : Space n}
    (hp : p ∈ closure Ω) :
    ∃ (d : Space n) (r κ : ℝ), 0 < r ∧ 0 < κ ∧
      ∀ x ∈ closure Ω, dist x p < r → ∀ t ∈ Ioo (0 : ℝ) r,
        Metric.closedBall (x + t • d) (κ * t) ⊆ Ω := by
  by_cases hpi : p ∈ Ω
  · obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.1.mem_nhds hpi)
    refine ⟨0, R / 3, 1, by positivity, zero_lt_one, ?_⟩
    intro x _ hx t ht y hy
    apply hsub
    simp only [smul_zero, add_zero, one_mul, Metric.mem_closedBall] at hy
    exact (dist_triangle y x p).trans_lt (by linarith only [hy, hx, ht.2, hR])
  · exact inward_ball_of_smoothBoundary hΩ (by
      rw [frontier, hΩ.1.interior_eq]
      exact ⟨hp, hpi⟩)

set_option maxHeartbeats 800000 in
private theorem exists_global_plateau_approximation {m : ℝ} (hΩ : smoothBoundedDomain Ω)
    (hconst : u =ᵐ[volume.restrict (closure Ω)] fun _ => m)
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (huc : HasCompactSupport u) (hgc : HasCompactSupport g) (hweak : hasWeakGradientOn univ u g) :
    ∃ f : ℕ → Space n → ℝ, approximatesPair u g f ∧
      ∀ᶠ j in atTop, EqOn (f j) (fun _ => m) (closure Ω) := by
  classical
  let K := closure Ω
  have hK : MeasurableSet K := isClosed_closure.measurableSet
  choose d r κ hr hκ hi using fun p : K => local_inward_cover hΩ p.property
  have hCover : K ⊆ ⋃ p : K, Metric.ball (p : Space n) (r p / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  obtain ⟨s, hs⟩ := hΩ.2.1.elim_finite_subcover
    (fun p : K => Metric.ball (p : Space n) (r p / 2)) (fun _ => Metric.isOpen_ball) hCover
  let A (s : Finset K) : Set (Space n) :=
    K ∩ ⋃ p ∈ s, Metric.ball (p : Space n) (r p / 2)
  have hind (s : Finset K) : ∃ f : ℕ → Space n → ℝ, approximatesPair u g f ∧
      ∀ᶠ j in atTop, EqOn (f j) (fun _ => m) (A s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : A ∅ = ∅ := by simp [A]
      rw [he]
      exact local_plateau_approximation (d := 0) hK hconst hu hg huc hgc hweak
        zero_lt_one zero_lt_one (fun _ hx => False.elim (by simp at hx))
    | insert p s hps hrec =>
      obtain ⟨f, hf, hfpl⟩ := hrec
      let S := K ∩ Metric.ball (p : Space n) (r p)
      obtain ⟨v, hv, hvpl⟩ := local_plateau_approximation (S := S) hK hconst
        hu hg huc hgc hweak (hr p) (hκ p) (fun x hx t ht =>
          (hi p x hx.1 (Metric.mem_ball.mp hx.2) t ht).trans subset_closure)
      let χ : ContDiffBump (p : Space n) := ⟨r p / 2, r p, half_pos (hr p), half_lt_self (hr p)⟩
      have hχ : ∀ x, ‖(χ : Space n → ℝ) x‖ ≤ 1 := by
        intro x
        simpa only [Real.norm_of_nonneg χ.nonneg] using χ.le_one (x := x)
      refine ⟨_, approximatesPair_patch hu hg hf hv χ.contDiff χ.hasCompactSupport hχ, ?_⟩
      filter_upwards [hfpl, hvpl] with j hjf hjv
      intro x hx
      have hxK : x ∈ K := hx.1
      have hxUnion : x ∈ ⋃ q ∈ insert p s, Metric.ball (q : Space n) (r q / 2) := hx.2
      obtain ⟨q, hqs, hxq⟩ := mem_iUnion₂.mp hxUnion
      rcases Finset.mem_insert.mp hqs with hqp | hq
      · subst q
        have hxsmall : x ∈ Metric.ball (p : Space n) (r p / 2) := hxq
        have hχ1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxsmall)
        have hxS : x ∈ S :=
          ⟨hxK, Metric.ball_subset_ball (half_lt_self (hr p)).le hxsmall⟩
        simp [hχ1, hjv hxS]
      · have hxold : x ∈ A s := ⟨hxK, mem_iUnion₂.mpr ⟨q, hq, hxq⟩⟩
        by_cases hχx : χ x = 0
        · simp [hχx, hjf hxold]
        · have hxχ : x ∈ Function.support (χ : Space n → ℝ) := hχx
          rw [χ.support_eq] at hxχ
          have hxS : x ∈ S := ⟨hxK, hxχ⟩
          simp [hjf hxold, hjv hxS]
  obtain ⟨f, hf, hx⟩ := hind s
  have hKA : closure Ω ⊆ A s := fun _ hx => ⟨hx, hs hx⟩
  exact ⟨f, hf, hx.mono fun _ h => h.mono hKA⟩

private theorem capacity_le_energy_of_constant_test {φ : Space n → ℝ} {m : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hm : EqOn φ (fun _ => m) K) :
    m ^ 2 * capacity K ≤ ∫ x, ‖smoothGradient φ x‖ ^ 2 := by
  by_cases hm0 : m = 0
  · rw [hm0, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact integral_nonneg (fun _ => sq_nonneg _)
  let ψ : Space n → ℝ := fun x => m⁻¹ * φ x
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul hφ
  have hcψ : HasCompactSupport ψ :=
    hc.comp_left (g := fun y => m⁻¹ * y) (by simp)
  have hOne : ∀ x ∈ K, 1 ≤ ψ x := by
    intro x hx
    simp [ψ, hm hx, hm0]
  have hE : capacity K ≤ (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) :=
    csInf_le (capacityEnergies_bddBelow K) ⟨ψ, hψ, hcψ, hOne, rfl⟩
  have hfd (x : Space n) : fderiv ℝ ψ x = m⁻¹ • fderiv ℝ φ x := by
    exact (((hφ.differentiable (by simp) x).hasFDerivAt).const_smul m⁻¹).fderiv
  have hpow (x : Space n) : ‖fderiv ℝ ψ x‖ ^ 2 = (m⁻¹) ^ 2 * ‖smoothGradient φ x‖ ^ 2 := by
    rw [hfd, norm_smoothGradient, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hpow, integral_const_mul] at hE
  have hE' := mul_le_mul_of_nonneg_left hE (sq_nonneg m)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hm0, one_pow, one_mul] at hE'
  exact hE'

private theorem weakCapacityBound_of_smooth (hΩ : smoothBoundedDomain Ω) :
    weakCapacityBound (closure Ω) := by
  intro u g m hcu hcg hu hg hw hconst
  obtain ⟨f, ⟨hfs, _, hfg⟩, hfpl⟩ :=
    exists_global_plateau_approximation hΩ hconst hu hg hcu hcg hw
  let N (j : ℕ) := lpNorm (fun x => smoothGradient (f j) x - g x) 2 volume
  have hmem (j : ℕ) : MemLp (smoothGradient (f j)) 2 volume :=
    (continuous_smoothGradient (hfs j).1).memLp_of_hasCompactSupport
      (hasCompactSupport_smoothGradient (hfs j).2)
  have hN : Tendsto N atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfg
    have he : (fun j => (eLpNorm (fun x => smoothGradient (f j) x - g x) 2 volume).toReal) =
        N := by
      funext j
      exact toReal_eLpNorm ((hmem j).sub hg).aestronglyMeasurable
    simpa only [Function.comp_def, ENNReal.toReal_zero, he] using hh
  let M := lpNorm g 2 volume
  have hM : M ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    change (lpNorm g 2 volume) ^ 2 = _
    rw [lpNorm_two_eq_sqrt_integral hg, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  rw [← hM]
  have hlim : Tendsto (fun j => (N j + M) ^ 2) atTop (𝓝 (M ^ 2)) := by
    simpa using (hN.add (tendsto_const_nhds (x := M))).pow 2
  apply ge_of_tendsto hlim
  filter_upwards [hfpl] with j hj
  have h1 := capacity_le_energy_of_constant_test (hfs j).1 (hfs j).2 hj
  have h2 : lpNorm (smoothGradient (f j)) 2 volume ≤ N j + M := by
    change lpNorm (smoothGradient (f j)) 2 volume ≤
      lpNorm (smoothGradient (f j) - g) 2 volume + lpNorm g 2 volume
    simpa only [sub_add_cancel] using lpNorm_add_le ((hmem j).sub hg) (g := g) (by norm_num)
  have h3 : (lpNorm (smoothGradient (f j)) 2 volume) ^ 2 =
      ∫ x, ‖smoothGradient (f j) x‖ ^ 2 := by
    rw [lpNorm_two_eq_sqrt_integral (hmem j), Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  rw [← h3] at h1
  exact h1.trans (pow_le_pow_left₀ lpNorm_nonneg h2 2)


private theorem smoothBoundedDomain_dilation {t : ℝ} (ht : t ≠ 0)
    (hΩ : smoothBoundedDomain Ω) : smoothBoundedDomain ((fun x => t • x) '' Ω) := by
  let e : Space n ≃ₜ Space n := Homeomorph.smulOfNeZero t ht
  change smoothBoundedDomain (e '' Ω)
  refine ⟨e.isOpenMap Ω hΩ.1, ?_, ?_⟩
  · rw [← e.image_closure]
    exact hΩ.2.1.image e.continuous
  · intro p hp
    rw [← e.image_frontier] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨V, φ, hV, hxV, hφ, hx0, hxD, hloc⟩ := hΩ.2.2 x hx
    have he : ContDiff ℝ ∞ (e.symm : Space n → Space n) := contDiff_id.const_smul t⁻¹
    have hmaps : MapsTo e.symm (e '' V) V := by
      rintro _ ⟨y, hy, rfl⟩
      simpa using hy
    refine ⟨e '' V, φ ∘ e.symm, e.isOpenMap V hV, mem_image_of_mem e hxV,
      hφ.comp he.contDiffOn hmaps, by simpa using hx0, ?_, ?_⟩
    · have hd : HasFDerivAt e.symm (t⁻¹ • ContinuousLinearMap.id ℝ (Space n)) (e x) :=
        (hasFDerivAt_id (e x)).const_smul t⁻¹
      have hφd : HasFDerivAt φ (fderiv ℝ φ x) (e.symm (e x)) := by
        rw [e.symm_apply_apply]
        exact ((hφ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
      have heq := (hφd.comp (e x) hd).fderiv
      rw [heq]
      have hd' : (fderiv ℝ φ x).comp (t⁻¹ • ContinuousLinearMap.id ℝ (Space n)) =
          t⁻¹ • fderiv ℝ φ x := by ext y; simp
      rw [hd']
      exact smul_ne_zero (inv_ne_zero ht) hxD
    · ext y
      simp only [e.image_eq_preimage_symm, mem_inter_iff, mem_preimage,
        mem_ofPred_eq, Function.comp_apply]
      exact Set.ext_iff.mp hloc (e.symm y)

private theorem eventually_weakCapacityBound_scaledHole (hhole : smoothBoundedDomain hole) :
    ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, weakCapacityBound (scaledHole t hole) := by
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have h := weakCapacityBound_of_smooth (smoothBoundedDomain_dilation ht0.ne' hhole)
  let e : Space n ≃ₜ Space n := Homeomorph.smulOfNeZero t ht0.ne'
  change weakCapacityBound (closure (e '' hole)) at h
  rw [← e.image_closure] at h
  exact h


/-- The limit follows once the critical Poincaré–Sobolev inequality is available. -/
private theorem convergence_of_poincareSobolev {q : ℝ≥0∞} [ENNReal.HolderTriple q (n : ℝ≥0∞) 2]
    {w : ℝ → Space n → ℝ} {G : ℝ → Space n → Space n}
    (hn : 2 < n) (hΩ : smoothBoundedDomain Ω) (hhole : smoothBoundedDomain hole)
    (h0 : 0 ∈ Ω) (h0hole : 0 ∈ hole)
    (hw : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, isPoissonSolution Ω hole ε (w ε) (G ε))
    (hPS : poincareSobolevBound Ω q) :
    Tendsto
      (fun ε => lpNorm (fun x => w ε x - (volume Ω).toReal / capacity (closure hole))
        2 (volume.restrict Ω))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) :=
  convergence_of_rayleigh hn hΩ hhole h0 h0hole hw
    (rayleigh_of_weakCapacityBound hn hΩ hhole h0 h0hole hw hPS
      (eventually_weakCapacityBound_scaledHole hhole))


private noncomputable def criticalExponent (n : ℕ) : ℝ≥0 :=
  ((2 : ℝ)⁻¹ - (n : ℝ)⁻¹)⁻¹.toNNReal

private theorem criticalExponent_spec (hn : 2 < n) :
    (2 : ℝ≥0∞) ≤ criticalExponent n ∧
      ENNReal.HolderTriple (criticalExponent n : ℝ≥0∞) (n : ℝ≥0∞) 2 := by
  let d : ℝ := (2 : ℝ)⁻¹ - (n : ℝ)⁻¹
  let q := criticalExponent n
  have hd : 0 < d := sub_pos.mpr (by
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) < n by exact_mod_cast hn))
  have hq : (q : ℝ) = d⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hd.le)
  have hd₂ : d ≤ (2 : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (by positivity))
  have hq₂R : (2 : ℝ) ≤ q := by
    rw [hq]
    have h := one_div_le_one_div_of_le hd hd₂
    simpa [one_div] using h
  have hq₂ : (2 : ℝ≥0∞) ≤ q := by exact_mod_cast hq₂R
  have hq0 : (q : ℝ≥0∞) ≠ 0 := (zero_lt_two.trans_le hq₂).ne'
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨hq₂, ⟨?_⟩⟩
  have hf₁ := ENNReal.inv_ne_top.mpr hq0
  have hf₂ := ENNReal.inv_ne_top.mpr hn0
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩)
    (ENNReal.inv_ne_top.mpr (by norm_num : (2 : ℝ≥0∞) ≠ 0))).mp
  simp only [ENNReal.toReal_add hf₁ hf₂, ENNReal.toReal_inv, ENNReal.coe_toReal,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, hq, inv_inv]
  dsimp [d]
  ring

private theorem criticalExponent_inv (hn : 2 < n) :
    ((criticalExponent n : ℝ≥0) : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  have hd : 0 < (2 : ℝ)⁻¹ - (n : ℝ)⁻¹ := sub_pos.mpr (by
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) < n by exact_mod_cast hn))
  rw [criticalExponent, Real.coe_toNNReal _ (inv_nonneg.mpr hd.le), inv_inv]

private theorem weak_sobolev_compact (hn : 2 < n)
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (huc : HasCompactSupport u) (hgc : HasCompactSupport g) (hw : hasWeakGradientOn univ u g) :
    let q : ℝ≥0∞ := criticalExponent n
    let C := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) 2
    MemLp u q volume ∧ lpNorm u q volume ≤ (C : ℝ) * lpNorm g 2 volume := by
  let q := criticalExponent n
  let C := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) 2
  obtain ⟨f, ⟨hs, hf, hd⟩, _⟩ := local_plateau_approximation
    (K := ∅) (S := ∅) (m := 0) (d := 0) MeasurableSet.empty (by simp [Filter.EventuallyEq])
    hu hg huc hgc hw zero_lt_one zero_lt_one (fun _ hx => hx.elim)
  have hfsm (j : ℕ) : AEStronglyMeasurable (f j) volume := (hs j).1.continuous.aestronglyMeasurable
  obtain ⟨σ, hσ, hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    hfsm hu.aestronglyMeasurable hf).exists_seq_tendsto_ae
  have hbound (j : ℕ) : eLpNorm (f j) (q : ℝ≥0∞) volume ≤
      (C : ℝ≥0∞) * (eLpNorm (fun x => smoothGradient (f j) x - g x) 2 volume + eLpNorm g 2 volume) := by
    have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) volume
      ((hs j).1.of_le (by simp)) (hs j).2 (p := 2) (p' := q) (by norm_num)
      (by simpa using (show 0 < n by omega)) (by simpa [q] using criticalExponent_inv hn)
    have he : eLpNorm (fderiv ℝ (f j)) 2 volume = eLpNorm (smoothGradient (f j)) 2 volume :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun x => (norm_smoothGradient (f j) x).symm)
    rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by norm_num, he] at hSob
    refine hSob.trans (mul_le_mul_right (a := (C : ℝ≥0∞)) ?_)
    have hgd : AEStronglyMeasurable (smoothGradient (f j)) volume := (continuous_smoothGradient (hs j).1).aestronglyMeasurable
    change eLpNorm (smoothGradient (f j)) 2 volume ≤
      eLpNorm (smoothGradient (f j) - g) 2 volume + eLpNorm g 2 volume
    simpa only [sub_add_cancel] using eLpNorm_add_le (p := 2) (hgd.sub hg.aestronglyMeasurable)
      hg.aestronglyMeasurable (by norm_num)
  let B (j : ℕ) := (C : ℝ≥0∞) *
    (eLpNorm (fun x => smoothGradient (f (σ j)) x - g x) 2 volume + eLpNorm g 2 volume)
  have hB : Tendsto B atTop (𝓝 ((C : ℝ≥0∞) * eLpNorm g 2 volume)) := by
    have ht := (hd.comp hσ.tendsto_atTop).add_const (eLpNorm g 2 volume)
    simpa only [B, zero_add, Function.comp_def] using
      ENNReal.Tendsto.const_mul ht (Or.inr (by simp : (C : ℝ≥0∞) ≠ ⊤))
  have he : eLpNorm u (q : ℝ≥0∞) volume ≤ (C : ℝ≥0∞) * eLpNorm g 2 volume := by
    apply (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => hfsm (σ j)) u hlim).trans
    rw [← hB.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun j => hbound (σ j))
  have hfin : (C : ℝ≥0∞) * eLpNorm g 2 volume ≠ ⊤ := ENNReal.mul_ne_top (by simp) hg.eLpNorm_ne_top
  have hum : MemLp u (q : ℝ≥0∞) volume := ⟨hu.aestronglyMeasurable, he.trans_lt hfin.lt_top⟩
  refine ⟨hum, ?_⟩
  rw [← toReal_eLpNorm hu.aestronglyMeasurable, ← toReal_eLpNorm hg.aestronglyMeasurable,
    ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin he

private theorem lpNorm_eq_restrict_of_support_subset {F : Type*} [NormedAddCommGroup F]
    {f : Space n → F} {p : ℝ≥0∞} (hf : MemLp f p volume) (hs : Function.support f ⊆ Ω) :
    lpNorm f p volume = lpNorm f p (volume.restrict Ω) := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← toReal_eLpNorm (hf.restrict Ω).aestronglyMeasurable,
    eLpNorm_restrict_eq_of_support_subset hs]

private theorem exists_local_critical_bound (hn : 2 < n) (hΩ : IsOpen Ω) (h0 : 0 ∈ Ω) :
    ∃ (S : Set (Space n)) (D : ℝ), IsOpen S ∧ 0 ∈ S ∧ S ⊆ Ω ∧ 0 ≤ D ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n),
        MemLp u 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
        hasWeakGradientOn Ω u g →
        MemLp u (criticalExponent n : ℝ≥0∞) (volume.restrict S) ∧
        lpNorm u (criticalExponent n : ℝ≥0∞) (volume.restrict S) ≤
          D * (lpNorm g 2 (volume.restrict Ω) + lpNorm u 2 (volume.restrict Ω)) := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds h0)
  let ψ : ContDiffBump (0 : Space n) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let S := Metric.ball (0 : Space n) (R / 4)
  have hsΩ : S ⊆ Ω := (Metric.ball_subset_ball (by linarith : R / 4 ≤ R)).trans hRΩ
  have hψΩ : tsupport (ψ : Space n → ℝ) ⊆ Ω := by
    rw [ψ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [ψ]; linarith)).trans hRΩ
  obtain ⟨K, hK⟩ := exists_bound_of_smoothGradient ψ.contDiff ψ.hasCompactSupport
  let C := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) 2
  let E := max 1 (K : ℝ)
  have hE : 0 ≤ E := (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)
  refine ⟨S, (C : ℝ) * E, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hsΩ,
    mul_nonneg C.coe_nonneg hE, ?_⟩
  intro u g hu hg huw
  let μ := volume.restrict Ω
  let v := fun x => ψ x * u x
  let G := fun x => ψ x • g x + u x • smoothGradient (ψ : Space n → ℝ) x
  obtain ⟨hvc, hv, hG, hvw⟩ := weakGradient_cutoff hΩ.measurableSet ψ.contDiff
    ψ.hasCompactSupport hψΩ hu hg huw
  have hGsupport : Function.support G ⊆ tsupport (ψ : Space n → ℝ) := by
    intro x hx
    by_contra hxs
    have hz : ψ x = 0 := by
      by_contra hz
      exact hxs (subset_tsupport _ hz)
    apply hx
    simp [G, hz, smoothGradient, fderiv_of_notMem_tsupport ℝ hxs]
  have hGc : HasCompactSupport G := HasCompactSupport.intro ψ.hasCompactSupport fun x hx => by
    by_contra h
    exact hx (hGsupport h)
  obtain ⟨hvq, hSob⟩ := weak_sobolev_compact hn hv hG hvc hGc hvw
  change MemLp v (criticalExponent n : ℝ≥0∞) volume at hvq
  change lpNorm v (criticalExponent n : ℝ≥0∞) volume ≤ (C : ℝ) * lpNorm G 2 volume at hSob
  have heq : v =ᵐ[volume.restrict S] u := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simp [v, ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  have huq := (hvq.restrict S).ae_eq heq
  have hψLp : MemLp (ψ : Space n → ℝ) ⊤ μ := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hG₁ : lpNorm (fun x => ψ x • g x) 2 μ ≤ lpNorm g 2 μ := by
    rw [← lpNorm_norm hg.aestronglyMeasurable]
    refine lpNorm_mono_real hg.norm (fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg ψ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) ψ.le_one
  have hG₂ : lpNorm (fun x => u x • smoothGradient (ψ : Space n → ℝ) x) 2 μ ≤
      (K : ℝ) * lpNorm u 2 μ := by
    rw [← lpNorm_norm hu.aestronglyMeasurable, ← show (‖(K : ℝ)‖₊ : ℝ) = (K : ℝ) from
      Real.norm_of_nonneg K.coe_nonneg, ← lpNorm_const_smul (K : ℝ) (fun x => ‖u x‖)
      (volume.restrict Ω) (p := 2)]
    refine lpNorm_mono_real (hu.norm.const_smul (K : ℝ)) (fun x => ?_)
    rw [norm_smul, Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hGbound : lpNorm G 2 volume ≤ E * (lpNorm g 2 μ + lpNorm u 2 μ) := by
    rw [lpNorm_eq_restrict_of_support_subset hG (hGsupport.trans hψΩ)]
    calc
      _ ≤ lpNorm (fun x => ψ x • g x) 2 μ +
          lpNorm (fun x => u x • smoothGradient (ψ : Space n → ℝ) x) 2 μ :=
        lpNorm_add_le (hg.smul hψLp) (by norm_num)
      _ ≤ lpNorm g 2 μ + (K : ℝ) * lpNorm u 2 μ := add_le_add hG₁ hG₂
      _ ≤ E * (lpNorm g 2 μ + lpNorm u 2 μ) := by
        rw [mul_add]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg)
        simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (K : ℝ))
          (lpNorm_nonneg (f := g) (p := 2) (μ := μ))
  refine ⟨huq, ?_⟩
  rw [← toReal_eLpNorm huq.aestronglyMeasurable, ← eLpNorm_congr_ae heq,
    toReal_eLpNorm (hvq.restrict S).aestronglyMeasurable]
  exact (lpNorm_le_of_measure_le Measure.restrict_le_self hvq).trans
    (hSob.trans ((mul_le_mul_of_nonneg_left hGbound C.coe_nonneg).trans_eq (by ring)))

private def poincareL2Bound (Ω : Set (Space n)) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : Space n → ℝ) (g : Space n → Space n),
    MemLp u 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
    hasWeakGradientOn Ω u g →
    lpNorm (fun x => (∫ y in Ω, u y) / (volume Ω).toReal - u x) 2 (volume.restrict Ω) ≤
      A * lpNorm g 2 (volume.restrict Ω)

private theorem poincareSobolevBound_of_l2 (hn : 2 < n)
    (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (h0 : 0 ∈ Ω)
    (hP : poincareL2Bound Ω) : poincareSobolevBound Ω (criticalExponent n : ℝ≥0∞) := by
  let := finiteMeasure_restrict hΩc
  obtain ⟨S, D, hSo, h0S, hSΩ, hD, hSob⟩ := exists_local_critical_bound hn hΩo h0
  obtain ⟨A, hA, hP⟩ := hP
  let C := max A (D * (1 + A))
  refine ⟨S, C, hSo, h0S, hSΩ, hA.trans (le_max_left _ _), ?_⟩
  intro u g hu hg huw
  let μ := volume.restrict Ω
  let m := (∫ y in Ω, u y) / (volume Ω).toReal
  let v := fun x => m - u x
  have hv : MemLp v 2 μ := (memLp_const m).sub hu
  have hv₂ : lpNorm v 2 μ ≤ A * lpNorm g 2 μ := hP u g hu hg huw
  obtain ⟨hvq, hq⟩ := hSob v (-g) hv hg.neg (weakGradientOn_const_sub hu huw m)
  rw [lpNorm_neg g 2 (volume.restrict Ω)] at hq
  refine ⟨hvq, hq.trans ?_, hv₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) lpNorm_nonneg)⟩
  calc
    _ ≤ D * (lpNorm g 2 μ + A * lpNorm g 2 μ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hv₂ _) hD
    _ = D * (1 + A) * lpNorm g 2 μ := by ring
    _ ≤ C * lpNorm g 2 μ := mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg


section SmoothPoincare
open Function

section Translation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/AnalyticMinimizers/Spaces/Sobolev/Calculus/Translation/Energy.lean#L42
/-- The fundamental private theorem of calculus on the segment from `x` to `x + h`. -/
private theorem sub_eq_intervalIntegral_fderiv {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) :
    f (x + h) - f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h := by
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hcomp (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (fderiv ℝ f (x + t • h) h) t :=
    (hf.differentiable (by simp) (x + t • h)).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ f (x + t • h) h :=
    ((hf.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hcomp t) (hc.intervalIntegrable 0 1)).symm

omit [CompleteSpace F] in
/-- Jensen's inequality on a Lebesgue interval of length one. -/
private theorem norm_intervalIntegral_rpow_le {g : ℝ → F} (hg : Continuous g)
    {p : ℝ} (hp : 1 ≤ p) :
    ‖∫ t in (0 : ℝ)..1, g t‖ ^ p ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ ^ p := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hc : Continuous fun t ↦ ‖g t‖ ^ p := hg.norm.rpow_const (fun _ ↦ Or.inr hp0)
  have hj := (convexOn_rpow hp).map_set_average_le
    (μ := (volume : Measure ℝ)) (t := Ioc (0 : ℝ) 1) (f := fun t ↦ ‖g t‖)
    (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hp0)) isClosed_Ici
    (by simp) (by simp) (Filter.Eventually.of_forall fun t ↦ norm_nonneg (g t))
    (hg.norm.intervalIntegrable 0 1).1 (hc.intervalIntegrable 0 1).1
  rw [setAverage_eq, setAverage_eq,
    Real.volume_real_Ioc_of_le zero_le_one] at hj
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) zero_le_one
  calc
    ‖∫ t in (0 : ℝ)..1, g t‖ ^ p ≤ (∫ t in (0 : ℝ)..1, ‖g t‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hn hp0
    _ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ ^ p := by
      simpa [intervalIntegral.integral_of_le zero_le_one, Function.comp_def] using hj

/-- The p-th power of an increment is controlled by the derivative energy along its segment. -/
private theorem norm_sub_rpow_le_intervalIntegral_fderiv {f : E → F} (hf : ContDiff ℝ 1 f)
    {p : ℝ} (hp : 1 ≤ p) (x h : E) :
    ‖f (x + h) - f x‖ ^ p ≤
      ‖h‖ ^ p * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • h)‖ ^ p := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ f (x + t • h) :=
    (hf.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hdir : Continuous fun t : ℝ ↦ ‖fderiv ℝ f (x + t • h) h‖ ^ p :=
    (hc.clm_apply continuous_const).norm.rpow_const (fun _ ↦ Or.inr hp0)
  have hen : Continuous fun t : ℝ ↦ ‖fderiv ℝ f (x + t • h)‖ ^ p :=
    hc.norm.rpow_const (fun _ ↦ Or.inr hp0)
  calc
    ‖f (x + h) - f x‖ ^ p ≤
        ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • h) h‖ ^ p := by
      rw [sub_eq_intervalIntegral_fderiv hf x h]
      exact norm_intervalIntegral_rpow_le (hc.clm_apply continuous_const) hp
    _ ≤ ∫ t in (0 : ℝ)..1, ‖h‖ ^ p * ‖fderiv ℝ f (x + t • h)‖ ^ p := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hdir.intervalIntegrable 0 1) ((hen.const_mul _).intervalIntegrable 0 1)
      intro t _
      calc
        ‖fderiv ℝ f (x + t • h) h‖ ^ p ≤ (‖fderiv ℝ f (x + t • h)‖ * ‖h‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) ((fderiv ℝ f (x + t • h)).le_opNorm h) hp0
        _ = ‖h‖ ^ p * ‖fderiv ℝ f (x + t • h)‖ ^ p := by
          rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]
    _ = ‖h‖ ^ p * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (x + t • h)‖ ^ p :=
      intervalIntegral.integral_const_mul _ _

end Translation

variable {S T : Set (Space n)} {f : Space n → ℝ}

private theorem setIntegral_affine_le {F : Space n → ℝ} (hF : IntegrableOn F Ω)
    (hF0 : ∀ x, 0 ≤ F x) {a : ℝ} (ha : 1 / 2 ≤ a) (b : Space n)
    (hsub : (fun x => a • x + b) '' S ⊆ Ω) :
    (∫ x in S, F (a • x + b)) ≤ (2 : ℝ) ^ n * (∫ x in Ω, F x) := by
  have ha0 : 0 < a := by linarith
  let e : Space n ≃ₜ Space n := (Homeomorph.smul (isUnit_iff_ne_zero.mpr ha0.ne').unit).trans
    (Homeomorph.addRight b)
  have he (x : Space n) : e x = a • x + b := rfl
  have hmap : Measure.map e (volume : Measure (Space n)) =
      ENNReal.ofReal (a ^ n)⁻¹ • volume := by
    change Measure.map ((fun x : Space n => x + b) ∘ (a • ·)) volume = _
    have hb : Measurable (fun x : Space n => x + b) := measurable_id.add_const b
    rw [← Measure.map_map hb (measurable_const_smul a),
      Measure.map_addHaar_smul volume ha0.ne', Measure.map_smul, map_add_right_eq_self]
    simp [abs_of_pos (inv_pos.mpr (pow_pos ha0 n))]
  have hme : MeasurableEmbedding e := e.isClosedEmbedding.measurableEmbedding
  have hS : e '' S ⊆ Ω := hsub
  have hA : (∫ x in S, F (a • x + b)) = (a ^ n)⁻¹ * ∫ x in e '' S, F x := by
    simp_rw [← he]
    have h := hme.setIntegral_map (μ := volume) F (e '' S)
    rw [preimage_image_eq _ e.injective, hmap, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
    exact h.symm
  have hScale : (a ^ n)⁻¹ ≤ (2 : ℝ) ^ n := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ha0.le) ((inv_le_iff_one_le_mul₀ ha0).mpr (by linarith)) _
  rw [hA]
  calc
    _ ≤ (a ^ n)⁻¹ * ∫ x in Ω, F x := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hF (ae_of_all _ hF0) (ae_of_all _ hS)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (integral_nonneg hF0)

private theorem integrableOn_of_continuous_subset_compact {X F : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F] [SecondCountableTopology F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {C D : Set X} {f : X → F}
    (hf : Continuous f) (hC : IsCompact C) (hD : D ⊆ C) : IntegrableOn f D μ :=
  (hf.continuousOn.integrableOn_compact hC).mono_set hD

set_option maxHeartbeats 800000 in
private theorem midpoint_integral_le (hΩ : IsCompact (closure Ω))
    (hS : S ⊆ Ω) (hSm : MeasurableSet S) (y : Space n)
    (hf : ContDiff ℝ ∞ f) {D : ℝ}
    (hdist : ∀ x ∈ S, ‖y - x‖ ≤ D)
    (hpath : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) :
    (∫ x in S, (f (x + (1 / 2 : ℝ) • (y - x)) - f x) ^ 2) ≤
      D ^ 2 * (2 : ℝ) ^ n * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 := by
  let J := Ioc (0 : ℝ) 1
  let F := fun x : Space n => ‖fderiv ℝ f x‖ ^ 2
  let G (x : Space n) (t : ℝ) := F (x + t • ((1 / 2 : ℝ) • (y - x)))
  have hFc : Continuous F := (hf.continuous_fderiv (by simp)).norm.pow 2
  have hF : IntegrableOn F Ω := integrableOn_of_continuous_subset_compact hFc hΩ subset_closure
  have hsub : S ⊆ closure Ω := hS.trans subset_closure
  have hG : Integrable (Function.uncurry G) ((volume.restrict S).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
    apply integrableOn_of_continuous_subset_compact (C := closure Ω ×ˢ Icc (0 : ℝ) 1)
    · apply hFc.comp
      change Continuous (fun z : Space n × ℝ => z.1 + z.2 • ((1 / 2 : ℝ) • (y - z.1)))
      fun_prop
    · exact hΩ.prod isCompact_Icc
    · exact Set.prod_mono hsub (Ioc_subset_Icc_self)
  have hleft : IntegrableOn (fun x => (f (x + (1 / 2 : ℝ) • (y - x)) - f x) ^ 2) S := by
    apply integrableOn_of_continuous_subset_compact _ hΩ hsub
    exact ((hf.continuous.comp (by fun_prop)).sub hf.continuous).pow 2
  have hGpoint (t : ℝ) (ht : t ∈ J) : (∫ x in S, G x t) ≤ (2 : ℝ) ^ n * (∫ x in Ω, F x) := by
    have he (x : Space n) : x + t • ((1 / 2 : ℝ) • (y - x)) =
        (1 - t / 2) • x + (t / 2) • y := by
      module
    simp_rw [G, he]
    have htL : (1 / 2 : ℝ) ≤ 1 - t / 2 := by linarith [ht.2]
    apply setIntegral_affine_le hF (fun _ => sq_nonneg _) htL
    rintro _ ⟨x, hx, rfl⟩
    change (1 - t / 2) • x + (t / 2) • y ∈ Ω
    rw [← he, smul_smul]
    exact hpath x hx _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ : (∫ t in J, ∫ x in S, G x t) ≤ (2 : ℝ) ^ n * ∫ x in Ω, F x := by
    have hJint := hG.swap.integral_prod_left
    have h := setIntegral_mono_on hJint (integrableOn_const (by simp [J]))
      measurableSet_Ioc hGpoint
    simpa [J, Real.volume_real_Ioc_of_le zero_le_one] using h
  calc
    _ ≤ ∫ x in S, D ^ 2 * (∫ t in J, G x t) := by
      apply setIntegral_mono_on hleft (hG.integral_prod_left.const_mul _) hSm
      intro x hx
      have h := norm_sub_rpow_le_intervalIntegral_fderiv (hf.of_le (by simp))
        (show 1 ≤ (2 : ℝ) by norm_num) x ((1 / 2 : ℝ) • (y - x))
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, intervalIntegral.integral_of_le zero_le_one] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun _ => sq_nonneg _)))
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hdist x hx)
    _ = D ^ 2 * (∫ t in J, ∫ x in S, G x t) := by
      rw [integral_const_mul, integral_integral_swap hG]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hJ (sq_nonneg _)

private theorem two_sets_poincare (hΩ : IsCompact (closure Ω))
    (hS : S ⊆ Ω) (hT : T ⊆ Ω) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hT0 : (volume : Measure (Space n)) T ≠ 0)
    {D : ℝ}
    (hdist : ∀ x ∈ S, ∀ y ∈ T, ‖y - x‖ ≤ D)
    (hpath : ∀ x ∈ S, ∀ y ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
      (∫ x in S, (f x - ⨍ y in T, f y) ^ 2) ≤ C * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 := by
  let V := volume.real (α := Space n)
  have hTf : (volume : Measure (Space n)) T ≠ ⊤ :=
    ((measure_mono (hT.trans subset_closure)).trans_lt (hΩ.measure_lt_top (μ := volume))).ne
  let C := (V T)⁻¹ * (2 * (V T + V S) * (D ^ 2 * (2 : ℝ) ^ n))
  have hC : 0 ≤ C := by dsimp [C, V, Measure.real]; positivity
  refine ⟨C, hC, ?_⟩
  intro f hf
  let Δ (x y : Space n) := (f x - f y) ^ 2
  let H (x y : Space n) := (f (x + (1 / 2 : ℝ) • (y - x)) - f x) ^ 2
  let E := ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2
  let W := D ^ 2 * (2 : ℝ) ^ n * E
  have hS' : S ⊆ closure Ω := hS.trans subset_closure
  have hT' : T ⊆ closure Ω := hT.trans subset_closure
  have hI {Q : Space n × Space n → ℝ} (hQ : Continuous Q) :
      Integrable Q ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
    exact integrableOn_of_continuous_subset_compact hQ (hΩ.prod hΩ) (Set.prod_mono hS' hT')
  have hΔ : Integrable (Function.uncurry Δ) ((volume.restrict S).prod (volume.restrict T)) := by
    apply hI
    change Continuous (fun z : Space n × Space n => (f z.1 - f z.2) ^ 2)
    exact ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).pow 2
  have hH₁ : Integrable (Function.uncurry H) ((volume.restrict S).prod (volume.restrict T)) := by
    apply hI
    change Continuous (fun z : Space n × Space n => (f (z.1 + (1 / 2 : ℝ) • (z.2 - z.1)) - f z.1) ^ 2)
    exact ((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp continuous_fst)).pow 2
  have hH₂ : Integrable (fun z : Space n × Space n => H z.2 z.1)
      ((volume.restrict S).prod (volume.restrict T)) := by
    apply hI
    change Continuous (fun z : Space n × Space n => (f (z.2 + (1 / 2 : ℝ) • (z.1 - z.2)) - f z.2) ^ 2)
    exact ((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp continuous_snd)).pow 2
  have hWT : (∫ y in T, ∫ x in S, H x y) ≤ V T * W := by
    calc
      _ ≤ ∫ _ in T, W := by
        refine setIntegral_mono_on hH₁.swap.integral_prod_left
          (integrableOn_const hTf) hTm (fun y hy => ?_)
        exact midpoint_integral_le hΩ hS hSm y hf (fun x hx => hdist x hx y hy)
          (fun x hx t ht => hpath x hx y hy t ht)
      _ = _ := by simp [V, smul_eq_mul]
  have hWS : (∫ x in S, ∫ y in T, H y x) ≤ V S * W := by
    calc
      _ ≤ ∫ _ in S, W := by
        refine setIntegral_mono_on hH₂.integral_prod_left
          (integrableOn_const (((measure_mono hS').trans_lt (hΩ.measure_lt_top (μ := volume))).ne))
          hSm (fun x hx => ?_)
        apply midpoint_integral_le hΩ hT hTm x hf
        · intro y hy
          rw [norm_sub_rev]
          exact hdist x hx y hy
        · intro y hy t ht
          have he : y + t • (x - y) = x + (1 - t) • (y - x) := by
            rw [sub_smul, one_smul, smul_sub, smul_sub]
            abel
          rw [he]
          exact hpath x hx y hy (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      _ = _ := by simp [V, smul_eq_mul]
  have hΔH : (∫ x in S, ∫ y in T, Δ x y) ≤ 2 * (V T * W + V S * W) := by
    rw [integral_integral hΔ]
    calc
      _ ≤ ∫ z : Space n × Space n, 2 * (H z.1 z.2 + H z.2 z.1)
          ∂((volume.restrict S).prod (volume.restrict T)) := by
        refine integral_mono hΔ ((hH₁.add hH₂).const_mul 2) (fun z => ?_)
        have he : z.2 + (1 / 2 : ℝ) • (z.1 - z.2) = z.1 + (1 / 2 : ℝ) • (z.2 - z.1) := by
          module
        dsimp [Δ, H]
        rw [he]
        nlinarith [sq_nonneg (f (z.1 + (1 / 2 : ℝ) • (z.2 - z.1)) * 2 - f z.1 - f z.2)]
      _ = 2 * ((∫ y in T, ∫ x in S, H x y) + (∫ x in S, ∫ y in T, H y x)) := by
        rw [integral_const_mul]
        change 2 * (∫ z, Function.uncurry H z + H z.2 z.1
          ∂((volume.restrict S).prod (volume.restrict T))) = _
        rw [integral_add hH₁ hH₂, integral_prod_symm _ hH₁, integral_prod _ hH₂]
        rfl
      _ ≤ _ := by linarith
  have hfT : IntegrableOn f T := integrableOn_of_continuous_subset_compact hf.continuous hΩ hT'
  let m := ⨍ y in T, f y
  have hj (x : Space n) : (f x - m) ^ 2 ≤ (V T)⁻¹ * ∫ y in T, Δ x y := by
    have hint : IntegrableOn (fun y => f x - f y) T := (integrableOn_const hTf).sub hfT
    have hint₂ : IntegrableOn (Δ x) T := integrableOn_of_continuous_subset_compact
      ((continuous_const.sub hf.continuous).pow 2) hΩ hT'
    have he : (⨍ y in T, f x - f y) = f x - m := by
      have hfconst : IntegrableOn (fun _ : Space n => f x) T := integrableOn_const hTf
      dsimp only [m]
      rw [setAverage_eq, setAverage_eq, integral_sub hfconst hfT, setIntegral_const]
      simp only [smul_eq_mul, measureReal_def]
      have hV : ((volume : Measure (Space n)) T).toReal ≠ 0 := (ENNReal.toReal_pos hT0 hTf).ne'
      change ((volume T).toReal)⁻¹ * (((volume T).toReal) * f x - ∫ y in T, f y) = _
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hV, one_mul]
    have hJ := (show Even (2 : ℕ) by decide).convexOn_pow (𝕜 := ℝ)
    have hj := hJ.map_set_average_le (μ := volume) (t := T) (f := fun y => f x - f y)
      (continuousOn_pow 2) isClosed_univ hT0 hTf (Filter.Eventually.of_forall fun _ => mem_univ _)
      hint hint₂
    rw [he, setAverage_eq, smul_eq_mul] at hj
    exact hj
  have hInt : IntegrableOn (fun x => (f x - m) ^ 2) S :=
    integrableOn_of_continuous_subset_compact ((hf.continuous.sub continuous_const).pow 2) hΩ hS'
  calc
    _ ≤ ∫ x in S, (V T)⁻¹ * ∫ y in T, Δ x y :=
      setIntegral_mono_on hInt (hΔ.integral_prod_left.const_mul _) hSm (fun x _ => hj x)
    _ = (V T)⁻¹ * (∫ x in S, ∫ y in T, Δ x y) := integral_const_mul _ _
    _ ≤ (V T)⁻¹ * (2 * (V T * W + V S * W)) :=
      mul_le_mul_of_nonneg_left hΔH (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = C * E := by dsimp [C, W]; ring

set_option maxHeartbeats 1000000 in
private theorem glue_poincare {ι : Type*} [Fintype ι] [Nonempty ι]
    (hΩ : IsCompact (closure Ω)) (hpre : IsPreconnected Ω) (U : ι → Set (Space n))
    (hUo : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty) (hUS : ∀ i, U i ⊆ Ω)
    (hcover : Ω ⊆ ⋃ i, U i) (m : ι → (Space n → ℝ) → ℝ)
    (hlocal : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
      (∫ x in U i, (f x - m i f) ^ 2) ≤ C * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
      (∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2) ≤ C * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  let good (i : ι) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
    (∫ x in U i, (f x - m i₀ f) ^ 2) ≤ C * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2
  have hgood_near (i j : ι) (hi : good i) (hij : (U i ∩ U j).Nonempty) : good j := by
    obtain ⟨A, hA, ha⟩ := hi
    obtain ⟨B, hB, hb⟩ := hlocal j
    let S := U i ∩ U j
    let V := (volume : Measure (Space n)).real S
    let Vj := (volume : Measure (Space n)).real (U j)
    have hS₀ := ((hUo i).inter (hUo j)).measure_pos volume hij
    have hSfin : (volume : Measure (Space n)) S < ⊤ :=
      (measure_mono ((inter_subset_left.trans (hUS i)).trans subset_closure)).trans_lt
        (hΩ.measure_lt_top (μ := volume))
    have hV : 0 < V := ENNReal.toReal_pos hS₀.ne' hSfin.ne
    let D := 2 * (A + B) / V
    have hD : 0 ≤ D := by dsimp [D]; positivity
    refine ⟨2 * (B + Vj * D), by unfold Vj; positivity, ?_⟩
    intro f hf
    let E := ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2
    let a := m i₀ f
    let b := m j f
    let Δ (c : ℝ) (x : Space n) := (f x - c) ^ 2
    have hint {T : Set (Space n)} (hT : T ⊆ Ω) (c : ℝ) : IntegrableOn (Δ c) T :=
      integrableOn_of_continuous_subset_compact ((hf.continuous.sub continuous_const).pow 2)
        hΩ (hT.trans subset_closure)
    have hterm (c d : ℝ) (x : Space n) : (c - d) ^ 2 ≤ 2 * (Δ c x + Δ d x) := by
      dsimp [Δ]
      nlinarith [sq_nonneg (2 * f x - c - d)]
    have hgap : (b - a) ^ 2 ≤ D * E := by
      have hSa : (∫ x in S, Δ a x) ≤ A * E :=
        (setIntegral_mono_set (hint (hUS i) a) (ae_of_all _ fun x => sq_nonneg _)
          (ae_of_all _ fun _ hx => hx.1)).trans (ha f hf)
      have hSb : (∫ x in S, Δ b x) ≤ B * E :=
        (setIntegral_mono_set (hint (hUS j) b) (ae_of_all _ fun x => sq_nonneg _)
          (ae_of_all _ fun _ hx => hx.2)).trans (hb f hf)
      have h := setIntegral_mono_on (integrableOn_const hSfin.ne)
        (((hint (inter_subset_left.trans (hUS i)) b).add
          (hint (inter_subset_left.trans (hUS i)) a)).const_mul 2)
        ((hUo i).inter (hUo j)).measurableSet (fun x _ => hterm b a x)
      change (∫ _ in S, (b - a) ^ 2) ≤ (∫ x in S, 2 * (Δ b x + Δ a x)) at h
      rw [setIntegral_const, smul_eq_mul, integral_const_mul,
        integral_add (hint (inter_subset_left.trans (hUS i)) b)
          (hint (inter_subset_left.trans (hUS i)) a)] at h
      change V * (b - a) ^ 2 ≤ _ at h
      dsimp only [D]
      rw [div_mul_eq_mul_div, le_div_iff₀ hV]
      nlinarith only [h, hSa, hSb]
    have hJfin : (volume : Measure (Space n)) (U j) ≠ ⊤ :=
      ((measure_mono ((hUS j).trans subset_closure)).trans_lt (hΩ.measure_lt_top (μ := volume))).ne
    change (∫ x in U j, Δ a x) ≤ 2 * (B + Vj * D) * E
    calc
      _ ≤ ∫ x in U j, 2 * (Δ b x + (b - a) ^ 2) := by
        refine setIntegral_mono_on (hint (hUS j) a)
          (((hint (hUS j) b).add (integrableOn_const hJfin)).const_mul 2) (hUo j).measurableSet
          (fun x _ => ?_)
        dsimp [Δ]
        nlinarith [sq_nonneg (f x - 2 * b + a)]
      _ = 2 * ((∫ x in U j, Δ b x) + Vj * (b - a) ^ 2) := by
        rw [integral_const_mul, integral_add (hint (hUS j) b) (integrableOn_const hJfin),
          setIntegral_const, smul_eq_mul]
      _ ≤ 2 * (B * E + Vj * (D * E)) := by gcongr; exact hb f hf
      _ = _ := by ring
  let G := ⋃ i, ⋃ _ : good i, U i
  let B := ⋃ i, ⋃ _ : ¬good i, U i
  have hGo : IsOpen G := isOpen_iUnion fun i => isOpen_iUnion fun _ => hUo i
  have hBo : IsOpen B := isOpen_iUnion fun i => isOpen_iUnion fun _ => hUo i
  have hGB : Disjoint G B := by
    refine Set.disjoint_left.mpr (fun x hxG hxB => ?_)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxG
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxB
    exact hj (hgood_near i j hi ⟨x, hxi, hxj⟩)
  have hcov : Ω ⊆ G ∪ B := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    by_cases hg : good i
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, hg, hi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, hg, hi⟩)
  obtain ⟨x₀, hx₀⟩ := hUne i₀
  have hx₀G : x₀ ∈ G := mem_iUnion₂.mpr ⟨i₀, hlocal i₀, hx₀⟩
  have hG : Ω ⊆ G := (hpre.subset_or_subset hGo hBo hGB hcov).resolve_right (fun h =>
    Set.disjoint_left.mp hGB hx₀G (h (hUS i₀ hx₀)))
  have hg (i : ι) : good i := by
    by_contra hi
    obtain ⟨x, hx⟩ := hUne i
    exact Set.disjoint_left.mp hGB (hG (hUS i hx)) (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  choose C hC hCg using hg
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro f hf
  let c := m i₀ f
  let μ := volume.restrict Ω
  let Z (x : Space n) := (f x - c) ^ 2
  let ν (i : ι) := volume.restrict (U i)
  have hm : μ ≤ ∑ i, ν i := by
    rw [← Measure.sum_fintype]
    exact (Measure.restrict_mono hcover le_rfl).trans Measure.restrict_iUnion_le
  have hZi (i : ι) : Integrable Z (ν i) := integrableOn_of_continuous_subset_compact
    ((hf.continuous.sub continuous_const).pow 2) hΩ ((hUS i).trans subset_closure)
  have hsum : (∫ x in Ω, Z x) ≤ (∑ i, C i) * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 := by
    calc
      _ ≤ ∫ x, Z x ∂(∑ i, ν i) :=
        integral_mono_measure hm (ae_of_all _ fun _ => sq_nonneg _) (integrable_finsetSum_measure.2 fun i _ => hZi i)
      _ = ∑ i, ∫ x in U i, Z x := integral_finsetSum_measure (fun i _ => hZi i)
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => hCg i f hf)
  let := finiteMeasure_restrict hΩ
  have hΩpos : (0 : ℝ) < volume.real Ω :=
    ENNReal.toReal_pos (((hUo i₀).measure_pos volume (hUne i₀)).trans_le (measure_mono (hUS i₀))).ne'
      (((measure_mono subset_closure).trans_lt (hΩ.measure_lt_top (μ := volume))).ne)
  have hf₂ : MemLp f 2 μ := by
    have hsq : IntegrableOn (fun x => f x ^ 2) Ω :=
      integrableOn_of_continuous_subset_compact (hf.continuous.pow 2) hΩ subset_closure
    exact (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr hsq
  let M := ⨍ y in Ω, f y
  have hM : M * (volume Ω).toReal = ∫ x in Ω, f x := by
    dsimp only [M]
    rw [setAverage_eq, smul_eq_mul, ← mul_comm ((volume Ω).toReal), ← mul_assoc,
      measureReal_def, mul_inv_cancel₀ (show (volume Ω).toReal ≠ 0 from hΩpos.ne'), one_mul]
  have h1 := integral_sub_const_sq hf₂ c
  have h2 := integral_sub_const_sq hf₂ M
  rw [Measure.restrict_apply_univ, ← hM] at h1 h2
  have hmin : (∫ x in Ω, (f x - M) ^ 2) ≤ ∫ x in Ω, Z x := by
    change (∫ x in Ω, (f x - M) ^ 2) ≤ ∫ x in Ω, (f x - c) ^ 2
    change (∫ x in Ω, (f x - c) ^ 2) = _ at h1
    change (∫ x in Ω, (f x - M) ^ 2) = _ at h2
    nlinarith only [h1, h2, mul_nonneg (show 0 ≤ (volume Ω).toReal from hΩpos.le) (sq_nonneg (c - M))]
  exact hmin.trans hsum

private theorem exists_segment_patch (hΩ : smoothBoundedDomain Ω) {p : Space n} (hp : p ∈ closure Ω) :
    ∃ (r : ℝ) (T : Set (Space n)), 0 < r ∧ IsOpen T ∧ T.Nonempty ∧ T ⊆ Ω ∧
      ∀ x ∈ Ω ∩ Metric.ball p r, ∀ y ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := by
  obtain ⟨d, r, κ, hr, hκ, hcone⟩ := local_inward_cover hΩ hp
  let s := r / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : s < r := half_lt_self hr
  let δ := min (r / 2) (κ * s / 4)
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt hsr
  let q := p + s • d
  let T := Metric.ball q δ
  refine ⟨δ, T, hδ, Metric.isOpen_ball, ⟨q, Metric.mem_ball_self hδ⟩, ?_, ?_⟩
  · exact ((Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [mul_pos hκ hs]))).trans
      Metric.ball_subset_closedBall).trans (hcone p hp (by simpa using hr) s ⟨hs, hsr⟩)
  · intro x hx y hy t ht
    by_cases ht0 : t = 0
    · simpa [ht0] using hx.1
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hts : t * s ∈ Ioo (0 : ℝ) r := ⟨mul_pos htpos hs,
      (mul_le_of_le_one_left hs.le ht.2).trans_lt hsr⟩
    apply hcone x (subset_closure hx.1) ((Metric.mem_ball.mp hx.2).trans hδr) (t * s) hts
    let e := y - (x + s • d)
    have he : e = (y - q) + (p - x) := by dsimp [e, q]; abel
    have hxe : ‖p - x‖ < δ := by simpa only [← dist_eq_norm, dist_comm p x] using Metric.mem_ball.mp hx.2
    have hye : ‖y - q‖ < δ := by simpa only [← dist_eq_norm] using Metric.mem_ball.mp hy
    have heB : ‖e‖ ≤ κ * s := by
      rw [he]
      have hb := min_le_right (r / 2) (κ * s / 4)
      change δ ≤ κ * s / 4 at hb
      exact (norm_add_le _ _).trans (by linarith [mul_pos hκ hs])
    have heq : (x + t • (y - x)) - (x + (t * s) • d) = t • e := by
      dsimp only [e]
      module
    rw [Metric.mem_closedBall, dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg ht.1]
    calc
      _ ≤ t * (κ * s) := mul_le_mul_of_nonneg_left heB ht.1
      _ = κ * (t * s) := by ring

private theorem smooth_poincare (hΩ : smoothBoundedDomain Ω) (hpre : IsPreconnected Ω) (h0 : 0 ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
      (∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2) ≤ C * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 := by
  classical
  let K := closure Ω
  choose r T hr hTo hTne hTΩ hpath using fun p : K => exists_segment_patch hΩ p.property
  have hCover : K ⊆ ⋃ p : K, Metric.ball (p : Space n) (r p) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hΩ.2.1.elim_finite_subcover
    (fun p : K => Metric.ball (p : Space n) (r p)) (fun _ => Metric.isOpen_ball) hCover
  have hS₀ := mem_iUnion₂.mp (hs (subset_closure h0))
  let : Nonempty (↥s) := by obtain ⟨p, hp, _⟩ := hS₀; exact ⟨⟨p, hp⟩⟩
  let U (i : ↥s) := Ω ∩ Metric.ball (i.1 : Space n) (r i.1)
  have hUo (i : ↥s) : IsOpen (U i) := hΩ.1.inter Metric.isOpen_ball
  have hUne (i : ↥s) : (U i).Nonempty := by
    have hb : Metric.ball (i.1 : Space n) (r i.1) ∈ 𝓝 (i.1 : Space n) := Metric.ball_mem_nhds _ (hr i.1)
    obtain ⟨x, hxb, hxΩ⟩ := mem_closure_iff_nhds.mp i.1.property _ hb
    exact ⟨x, hxΩ, hxb⟩
  have hUcover : Ω ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hx, hxp⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ.2.1.isBounded
  apply glue_poincare hΩ.2.1 hpre U hUo hUne (fun _ => inter_subset_left) hUcover
    (fun i f => ⨍ y in T i.1, f y)
  intro i
  apply two_sets_poincare hΩ.2.1 inter_subset_left (hTΩ i.1) (hUo i).measurableSet
    (hTo i.1).measurableSet ((hTo i.1).measure_pos volume (hTne i.1)).ne'
  · intro x hx y hy
    calc
      ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hR y (subset_closure (hTΩ i.1 hy))) (hR x (subset_closure hx.1))
  · exact hpath i.1

end SmoothPoincare


section SmoothApproximation
open ContinuousLinearMap

private theorem eLpNorm_tendsto_zero_restrict {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → Space n → F} {μ : Measure (Space n)} (S : Set (Space n))
    (hf : Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) 2 (μ.restrict S)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun j =>
      eLpNorm_mono_measure (f j) Measure.restrict_le_self)

private def approximatesPairOn (S : Set (Space n)) (u : Space n → ℝ) (g : Space n → Space n)
    (f : ℕ → Space n → ℝ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j)) ∧
  Tendsto (fun j => eLpNorm (fun x => f j x - u x) 2 (volume.restrict S)) atTop (𝓝 0) ∧
  Tendsto (fun j => eLpNorm (fun x => smoothGradient (f j) x - g x) 2 (volume.restrict S)) atTop (𝓝 0)

private theorem exists_local_smooth_approximation {S : Set (Space n)} {r κ : ℝ} {d : Space n}
    (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hS : S ⊆ Ω)
    (hSm : MeasurableSet S) (hu : MemLp u 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (hw : hasWeakGradientOn Ω u g)
    (hr : 0 < r) (hκ : 0 < κ)
    (hin : ∀ x ∈ S, ∀ t ∈ Ioo (0 : ℝ) r, Metric.closedBall (x + t • d) (κ * t) ⊆ Ω) :
    ∃ f : ℕ → Space n → ℝ, approximatesPairOn S u g f := by
  classical
  let U := Ω.indicator u
  let G := Ω.indicator g
  have hU : MemLp U 2 volume := (memLp_indicator_iff_restrict hΩo.measurableSet).mpr hu
  have hG : MemLp G 2 volume := (memLp_indicator_iff_restrict hΩo.measurableSet).mpr hg
  have hUc : HasCompactSupport U := HasCompactSupport.intro hΩc fun x hx => by
    simp [U, show x ∉ Ω from fun h => hx (subset_closure h)]
  have hGc : HasCompactSupport G := HasCompactSupport.intro hΩc fun x hx => by
    simp [G, show x ∉ Ω from fun h => hx (subset_closure h)]
  have hweak : hasWeakGradientOn Ω U G := by
    intro φ hφ hφc hφs i
    have heU : (fun x => U x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict Ω]
        (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
      simp [U, hx]
    have heG : (fun x => (G x i) * φ x) =ᵐ[volume.restrict Ω] (fun x => (g x i) * φ x) := by
      filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
      simp [G, hx]
    rw [integral_congr_ae heU, integral_congr_ae heG]
    exact hw φ hφ hφc hφs i
  let B := inwardBump n
  let f₀ (j : ℕ) := (B j).normed volume ⋆[lsmul ℝ ℝ, volume] U
  let f₁ (j : ℕ) := (B j).normed volume ⋆[lsmul ℝ ℝ, volume] G
  let f (j : ℕ) (x : Space n) := f₀ j (x + inwardStep j • d)
  let fG (j : ℕ) (x : Space n) := f₁ j (x + inwardStep j • d)
  have hf₀ (j : ℕ) : ContDiff ℝ ∞ (f₀ j) :=
    (B j).hasCompactSupport_normed.contDiff_convolution_left _ (B j).contDiff_normed
      (hU.locallyIntegrable (by norm_num))
  have hf₀c (j : ℕ) : HasCompactSupport (f₀ j) :=
    (B j).hasCompactSupport_normed.convolution _ hUc
  have hf₀Lp (j : ℕ) : MemLp (f₀ j) 2 volume :=
    CapacityMollification.memLp_convolution (B j).continuous_normed (B j).hasCompactSupport_normed hU hUc
  have hf₁Lp (j : ℕ) : MemLp (f₁ j) 2 volume :=
    CapacityMollification.memLp_convolution (B j).continuous_normed (B j).hasCompactSupport_normed hG hGc
  have hB : Tendsto (fun j => (B j).rOut) atTop (𝓝 0) := by
    simpa [B, inwardBump] using inwardStep_tendsto.pow 2
  have ht : Tendsto (fun j => -(inwardStep j • d)) atTop (𝓝 (0 : Space n)) := by
    simpa using (inwardStep_tendsto.smul (tendsto_const_nhds (x := d))).neg
  refine ⟨f, ⟨?_, ?_, ?_⟩⟩
  · intro j
    exact ⟨(hf₀ j).comp (contDiff_id.add contDiff_const),
      (hf₀c j).comp_homeomorph (Homeomorph.addRight (inwardStep j • d))⟩
  · have ht' := eLpNorm_shifted_sub_tendsto hU hf₀Lp ht
      (CapacityMollification.eLpNorm_convolution_sub_tendsto hB hU hUc)
    have htS := eLpNorm_tendsto_zero_restrict S ht'
    simp only [sub_neg_eq_add] at htS
    refine htS.congr (fun j => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem hSm] with x hx
    simp [f, U, hS hx]
  · have ht' := eLpNorm_shifted_sub_tendsto hG hf₁Lp ht
      (CapacityMollification.eLpNorm_convolution_sub_tendsto hB hG hGc)
    have htS := eLpNorm_tendsto_zero_restrict S ht'
    simp only [sub_neg_eq_add] at htS
    refine htS.congr' ?_
    filter_upwards [inwardStep_tendsto.eventually_lt_const hr, inwardStep_tendsto.eventually_lt_const hκ]
      with j hj hjκ
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hSm] with x hx
    have hsub := hin x hx (inwardStep j) ⟨inwardStep_pos j, hj⟩
    have hrad : (B j).rOut ≤ κ * inwardStep j := by
      change inwardStep j ^ 2 ≤ κ * inwardStep j
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hjκ.le (inwardStep_pos j).le
    have hsupp : tsupport (fun y => (B j).normed volume ((x + inwardStep j • d) - y)) ⊆ Ω := by
      let e := Homeomorph.subLeft (x + inwardStep j • d)
      change tsupport (((B j).normed volume) ∘ e) ⊆ Ω
      rw [tsupport_comp_eq_preimage _ e, (B j).tsupport_normed_eq]
      intro y hy
      apply hsub
      change dist ((x + inwardStep j • d) - y) 0 ≤ (B j).rOut at hy
      rw [dist_zero_right, ← dist_eq_norm, dist_comm] at hy
      exact hy.trans hrad
    have hd : smoothGradient (f j) x = fG j x := by
      rw [show f j = (fun y => f₀ j (y + inwardStep j • d)) from rfl, smoothGradient_add_const (hf₀ j)]
      exact smoothGradient_convolution_of_support (B j).contDiff_normed (B j).hasCompactSupport_normed
        hU hG hweak _ hsupp
    simp [fG, G, hS hx, hd]

open scoped Manifold

private theorem eLpNorm_tendsto_zero_of_local_bound {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {f : ℕ → Space n → F} {g : ℕ → Space n → G}
    {S : Set (Space n)} (hS : S ⊆ Ω) {C : ℝ≥0}
    (hf : ∀ j, Function.support (f j) ⊆ S)
    (h : ∀ j x, ‖f j x‖ ≤ (C : ℝ) * ‖g j x‖)
    (hg : Tendsto (fun j => eLpNorm (g j) 2 (volume.restrict S)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
  have hbig := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hg (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hbig
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbig
    (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro j
  rw [← eLpNorm_restrict_eq_of_support_subset (hf j), Measure.restrict_restrict_of_subset hS]
  have hb : ∀ᵐ x ∂(volume.restrict S), ‖f j x‖₊ ≤ C * ‖g j x‖₊ :=
    Eventually.of_forall fun x => by exact_mod_cast h j x
  simpa only [ENNReal.smul_def, smul_eq_mul] using
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hb 2

private theorem eLpNorm_sum_tendsto_zero {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {μ : Measure (Space n)} {f : ι → ℕ → Space n → F}
    (hf : ∀ i j, AEStronglyMeasurable (f i j) μ)
    (h : ∀ i, Tendsto (fun j => eLpNorm (f i j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (∑ i, f i j) 2 μ) atTop (𝓝 0) := by
  classical
  have hsum : Tendsto (fun j => ∑ i, eLpNorm (f i j) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun j =>
      eLpNorm_sum_le (fun i _ => hf i j) (by norm_num))

private theorem smoothGradient_mul {f h : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (x : Space n) :
    smoothGradient (fun y => f y * h y) x = f x • smoothGradient h x + h x • smoothGradient f x := by
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smoothGradient_apply]
  change fderiv ℝ (f * h) x (EuclideanSpace.single i 1) = _
  rw [fderiv_mul (hf.differentiable (by simp) x) (hh.differentiable (by simp) x)]
  rfl

private theorem smoothGradient_sum {ι : Type*} [Fintype ι] {a : ι → Space n → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (x : Space n) :
    smoothGradient (fun y => ∑ i, a i y) x = ∑ i, smoothGradient (a i) x := by
  unfold smoothGradient
  rw [fderiv_fun_sum (fun i _ => (ha i).differentiable (by simp) x), map_sum]

private theorem eLpNorm_tendsto_zero_of_patch {H H' : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup H'] {B : Set (Space n)}
    (hΩm : MeasurableSet Ω) (e : ℕ → Space n → H') (v : ℕ → Space n → H) (W : ℝ≥0)
    (hsupp : ∀ j x, x ∉ B → e j x = 0)
    (hbound : ∀ j x, ‖e j x‖ ≤ (W : ℝ) * ‖v j x‖)
    (ht : Tendsto (fun j => eLpNorm (v j) 2 (volume.restrict (Ω ∩ B))) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (e j) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let e' (j : ℕ) := Ω.indicator (e j)
  have hts : ∀ j, Function.support (e' j) ⊆ Ω ∩ B := by
    intro j x hx
    by_contra hxs
    by_cases hΩx : x ∈ Ω
    · exact hx (by simp [e', hΩx, hsupp j x (fun h => hxs ⟨hΩx, h⟩)])
    · exact hx (by simp [e', hΩx])
  have hbound' (j : ℕ) (x : Space n) : ‖e' j x‖ ≤ (W : ℝ) * ‖v j x‖ := by
    by_cases hx : x ∈ Ω
    · simpa [e', hx] using hbound j x
    · simpa [e', hx] using mul_nonneg W.coe_nonneg (norm_nonneg (v j x))
  refine (eLpNorm_tendsto_zero_of_local_bound (inter_subset_left (s := Ω) (t := B)) hts hbound' ht).congr
    (fun j => eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem hΩm] with x hx
  simp [e', hx]

set_option maxHeartbeats 800000 in
private theorem approximatesPairOn_finite_partition {ι : Type*} [Fintype ι]
    (hΩo : IsOpen Ω) (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (B : ι → Set (Space n)) (c : ι → Space n → ℝ)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hcs : ∀ i, HasCompactSupport (c i))
    (hc01 : ∀ i x, ‖c i x‖ ≤ 1) (hc1 : ∀ x ∈ Ω, ∑ i, c i x = 1)
    (hcsupp : ∀ i, tsupport (c i) ⊆ B i)
    (f : ι → ℕ → Space n → ℝ) (hf : ∀ i, approximatesPairOn (Ω ∩ B i) u g (f i)) :
    ∃ F : ℕ → Space n → ℝ, approximatesPairOn Ω u g F := by
  classical
  let S (i : ι) := Ω ∩ B i
  have hc0 (x : Space n) (hx : x ∈ Ω) : ∑ i, smoothGradient (c i) x = 0 := by
    rw [← smoothGradient_sum hc]
    have he : (fun y => ∑ i, c i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (hΩo.eventually_mem hx).mono fun y hy => hc1 y hy
    unfold smoothGradient
    rw [he.fderiv_eq]
    simp
  have hc_off (i : ι) (x : Space n) (hx : x ∉ B i) : c i x = 0 := by
    by_contra h
    exact hx (hcsupp i (subset_tsupport _ h))
  have hdc_off (i : ι) (x : Space n) (hx : x ∉ B i) : smoothGradient (c i) x = 0 := by
    have hmem : x ∉ tsupport (c i) := fun h => hx (hcsupp i h)
    unfold smoothGradient
    rw [fderiv_of_notMem_tsupport ℝ hmem, map_zero]
  let F (j : ℕ) (x : Space n) := ∑ i, c i x * f i j x
  let μ := volume.restrict Ω
  let a (i : ι) (j : ℕ) (x : Space n) := c i x * (f i j x - u x)
  let b (i : ι) (j : ℕ) (x : Space n) := c i x • (smoothGradient (f i j) x - g x)
  let D (i : ι) (j : ℕ) (x : Space n) := (f i j x - u x) • smoothGradient (c i) x
  have ha (i : ι) (j : ℕ) : AEStronglyMeasurable (a i j) μ :=
    (hc i).continuous.aestronglyMeasurable.mul (((hf i).1 j).1.continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable)
  have hb (i : ι) (j : ℕ) : AEStronglyMeasurable (b i j) μ :=
    (hc i).continuous.aestronglyMeasurable.smul
      ((continuous_smoothGradient ((hf i).1 j).1).aestronglyMeasurable.sub hg.aestronglyMeasurable)
  have hD (i : ι) (j : ℕ) : AEStronglyMeasurable (D i j) μ :=
    (((hf i).1 j).1.continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable).smul
      (continuous_smoothGradient (hc i)).aestronglyMeasurable
  have hfu (i : ι) : Tendsto (fun j => eLpNorm (fun x => f i j x - u x) 2
      (volume.restrict (S i))) atTop (𝓝 0) := (hf i).2.1
  have hfg (i : ι) : Tendsto (fun j => eLpNorm (fun x => smoothGradient (f i j) x - g x) 2
      (volume.restrict (S i))) atTop (𝓝 0) := (hf i).2.2
  have ha0 (i : ι) : Tendsto (fun j => eLpNorm (a i j) 2 μ) atTop (𝓝 0) := by
    refine eLpNorm_tendsto_zero_of_patch (B := B i) hΩo.measurableSet (a i)
      (fun j x => f i j x - u x) 1 ?_ ?_ (hfu i)
    · intro j x hx
      simp only [a, hc_off i x hx, zero_mul]
    · intro j x
      simp only [a, norm_mul, NNReal.coe_one, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc01 i x)
  have hb0 (i : ι) : Tendsto (fun j => eLpNorm (b i j) 2 μ) atTop (𝓝 0) := by
    refine eLpNorm_tendsto_zero_of_patch (B := B i) hΩo.measurableSet (b i)
      (fun j x => smoothGradient (f i j) x - g x) 1 ?_ ?_ (hfg i)
    · intro j x hx
      simp only [b, hc_off i x hx, zero_smul]
    · intro j x
      simp only [b, norm_smul, NNReal.coe_one, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc01 i x)
  have hD0 (i : ι) : Tendsto (fun j => eLpNorm (D i j) 2 μ) atTop (𝓝 0) := by
    obtain ⟨W, hW⟩ := exists_bound_of_smoothGradient (hc i) (hcs i)
    refine eLpNorm_tendsto_zero_of_patch (B := B i) hΩo.measurableSet (D i)
      (fun j x => f i j x - u x) W ?_ ?_ (hfu i)
    · intro j x hx
      simp only [D, hdc_off i x hx, smul_zero]
    · intro j x
      change ‖(f i j x - u x) • smoothGradient (c i) x‖ ≤ _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hW x) (norm_nonneg _)
  refine ⟨F, ⟨?_, ?_, ?_⟩⟩
  · intro j
    refine ⟨ContDiff.sum (fun i _ => (hc i).mul ((hf i).1 j).1), ?_⟩
    have hfinite (s : Finset ι) : HasCompactSupport (fun x => ∑ i ∈ s, c i x * f i j x) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (HasCompactSupport.zero : HasCompactSupport (0 : Space n → ℝ))
      | insert i s hi ih =>
        have hci : HasCompactSupport (fun x => c i x * f i j x) := (hcs i).mul_right
        simp only [Finset.sum_insert hi]
        exact hci.add ih
    exact hfinite Finset.univ
  · refine (eLpNorm_sum_tendsto_zero ha ha0).congr (fun j => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    simp only [Finset.sum_apply, a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1 x hx,
      one_mul, F]
  · let H (i : ι) (j : ℕ) := b i j + D i j
    have hH (i : ι) : Tendsto (fun j => eLpNorm (H i j) 2 μ) atTop (𝓝 0) := by
      have ht := (hb0 i).add (hD0 i)
      rw [zero_add] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun j =>
          eLpNorm_add_le (hb i j) (hD i j) (by norm_num))
    refine (eLpNorm_sum_tendsto_zero (fun i j => (hb i j).add (hD i j)) hH).congr
      (fun j => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    simp only [Finset.sum_apply, Pi.add_apply, b, D, smul_sub, sub_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hc1 x hx, hc0 x hx, one_smul,
      smul_zero, sub_zero]
    unfold F
    rw [smoothGradient_sum (fun i => (hc i).mul ((hf i).1 j).1)]
    simp_rw [smoothGradient_mul (hc _) ((hf _).1 j).1, Finset.sum_add_distrib]
    abel

set_option maxHeartbeats 500000 in
private theorem exists_smooth_approximation (hΩ : smoothBoundedDomain Ω)
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hw : hasWeakGradientOn Ω u g) : ∃ f : ℕ → Space n → ℝ, approximatesPairOn Ω u g f := by
  classical
  let K := closure Ω
  choose d r κ hr hκ hi using fun p : K => local_inward_cover hΩ p.property
  have hCover : K ⊆ ⋃ p : K, Metric.ball (p : Space n) (r p) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hΩ.2.1.elim_finite_subcover
    (fun p : K => Metric.ball (p : Space n) (r p)) (fun _ => Metric.isOpen_ball) hCover
  let B (i : ↥s) := Metric.ball (i.1 : Space n) (r i.1)
  let S (i : ↥s) := Ω ∩ B i
  have hS (i : ↥s) : S i ⊆ Ω := inter_subset_left
  have hB : K ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Space n))
    isClosed_closure B (fun _ => Metric.isOpen_ball) hB
  let c (i : ↥s) : Space n → ℝ := ρ i
  have hc (i : ↥s) : ContDiff ℝ ∞ (c i) := (ρ i).contMDiff.contDiff
  have hcs (i : ↥s) : HasCompactSupport (c i) :=
    (isCompact_closedBall (i.1 : Space n) (r i.1)).of_isClosed_subset (isClosed_tsupport _)
      ((hρ i).trans Metric.ball_subset_closedBall)
  have hc01 (i : ↥s) (x : Space n) : ‖c i x‖ ≤ 1 := by
    change ‖ρ i x‖ ≤ 1
    simpa only [Real.norm_of_nonneg (ρ.nonneg i x)] using ρ.le_one i x
  have hc1 (x : Space n) (hx : x ∈ Ω) : ∑ i, c i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (subset_closure hx)
  choose f hf using fun i : ↥s => exists_local_smooth_approximation hΩ.1 hΩ.2.1 (hS i)
    (hΩ.1.measurableSet.inter Metric.isOpen_ball.measurableSet) hu hg hw (hr i.1) (hκ i.1)
    (fun x hx t ht => hi i.1 x (subset_closure hx.1) hx.2 t ht)
  exact approximatesPairOn_finite_partition hΩ.1 hu hg B c hc hcs hc01 hc1 hρ f hf

end SmoothApproximation

private theorem weak_poincare (hΩ : smoothBoundedDomain Ω) (hpre : IsPreconnected Ω)
    (h0 : 0 ∈ Ω) : poincareL2Bound Ω := by
  let μ := volume.restrict Ω
  let : IsFiniteMeasure μ := finiteMeasure_restrict hΩ.2.1
  let V := (volume Ω).toReal
  let m (v : Space n → ℝ) := (∫ x in Ω, v x) / V
  let onef : Space n → ℝ := fun _ => 1
  have h1 : MemLp onef 2 μ := memLp_const 1
  let e := h1.toLp onef
  let mean (v : Lp ℝ 2 μ) := inner ℝ v e / V
  let center (v : Lp ℝ 2 μ) := (mean v) • e - v
  have hc : Continuous center := by
    apply Continuous.sub _ continuous_id
    exact ((continuous_id.inner continuous_const).div_const V).smul continuous_const
  obtain ⟨C, hC, hs⟩ := smooth_poincare hΩ hpre h0
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, ?_⟩
  intro u g hu hg huw
  obtain ⟨f, hf, ht, htg⟩ := exists_smooth_approximation hΩ hu hg huw
  have hfv (j : ℕ) : MemLp (f j) 2 μ := (hf j).1.continuous.memLp_of_hasCompactSupport (hf j).2
  have hfg (j : ℕ) : MemLp (smoothGradient (f j)) 2 μ :=
    (continuous_smoothGradient (hf j).1).memLp_of_hasCompactSupport (hasCompactSupport_smoothGradient (hf j).2)
  have hm (v : Space n → ℝ) (hv : MemLp v 2 μ) : mean (hv.toLp v) = m v := by
    dsimp only [mean, m]
    congr 1
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, h1.coeFn_toLp] with x hx hy
    change inner ℝ (hv.toLp v x) (h1.toLp onef x) = v x
    rw [hx, hy]
    simp [onef]
  have hcNorm (v : Space n → ℝ) (hv : MemLp v 2 μ) :
      ‖center (hv.toLp v)‖ = lpNorm (fun x => m v - v x) 2 μ := by
    have hmem : MemLp (fun x => m v - v x) 2 μ := (memLp_const _).sub hv
    rw [Lp.norm_def, ← toReal_eLpNorm hmem.aestronglyMeasurable]
    congr 1
    apply eLpNorm_congr_ae
    let U := hv.toLp v
    change ⇑(mean U • e - U) =ᵐ[μ] (fun x => m v - v x)
    filter_upwards [Lp.coeFn_sub (mean U • e) U, Lp.coeFn_smul (mean U) e, hv.coeFn_toLp,
      h1.coeFn_toLp] with x hsub hsm hU he
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm
    rw [hsub, hsm]
    change mean (hv.toLp v) * h1.toLp onef x - hv.toLp v x = _
    rw [hm v hv, hU, he]
    simp [onef]
  have hLF := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfv u hu).mpr ht
  have hLG := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => smoothGradient (f j)) hfg g hg).mpr htg
  have hLC := (hc.continuousAt.tendsto.comp hLF).norm
  have hRN := hLG.norm.const_mul (Real.sqrt C)
  have hlp (v : Space n → Space n) (hv : MemLp v 2 μ) : ‖hv.toLp v‖ = lpNorm v 2 μ := by
    rw [Lp.norm_toLp, toReal_eLpNorm hv.aestronglyMeasurable]
  rw [hcNorm u hu] at hLC
  rw [hlp g hg] at hRN
  change lpNorm (fun x => m u - u x) 2 μ ≤ Real.sqrt C * lpNorm g 2 μ
  refine le_of_tendsto_of_tendsto' hLC hRN (fun j => ?_)
  change ‖center ((hfv j).toLp (f j))‖ ≤ Real.sqrt C * ‖(hfg j).toLp (smoothGradient (f j))‖
  rw [hcNorm, hlp]
  have hmem : MemLp (fun x => m (f j) - f j x) 2 μ := (memLp_const _).sub (hfv j)
  rw [lpNorm_two_eq_sqrt_integral hmem, lpNorm_two_eq_sqrt_integral (hfg j), ← Real.sqrt_mul hC]
  simp_rw [norm_smoothGradient, Real.norm_eq_abs, sq_abs]
  apply Real.sqrt_le_sqrt
  have hEq : m (f j) = ⨍ x in Ω, f j x := by
    rw [setAverage_eq]
    dsimp [m, V, Measure.real]
    rw [div_eq_mul_inv]
    exact mul_comm _ _
  simp only [hEq]
  exact (le_of_eq (integral_congr_ae (ae_of_all _ fun x => by ring))).trans (hs (f j) (hf j).1)

end OMA.S_mo_499024

open OMA.S_mo_499024

theorem OMA.solution : type_of% @OMA.S_mo_499024.main := by
  intro n hn Ω hole hΩ hhole h0 h0hole w g h
  have hw := h.mono fun _ hp => hp.2
  have hpre := preconnected_of_eventually_poisson hΩ.1 hΩ.2.1 hhole.2.1 h0 hw
  obtain ⟨_, hHolder⟩ := criticalExponent_spec hn
  letI := hHolder
  exact convergence_of_poincareSobolev hn hΩ hhole h0 h0hole hw
    (poincareSobolevBound_of_l2 hn hΩ.1 hΩ.2.1 h0 (weak_poincare hΩ hpre h0))
