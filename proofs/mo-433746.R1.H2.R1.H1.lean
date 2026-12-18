import OMAReductions.R_mo_433746_R1_H2_R1

/-!
# The complete weak spectrum of the Dirichlet half-Laplacian on the interval

Credit: @lastguru-net

The exact form in the problem is represented by a closed $L^2$ divided-difference
graph. Coercivity gives its bounded positive variational inverse. Cell averages
approximate this inverse in operator norm by finite-rank maps, and smooth tests
identify its kernel on the interval. On the supported subspace, a greedy
compact spectral construction gives a complete ordered orthonormal eigenbasis,
with multiplicities. Reciprocation yields the ordered weak eigenvalues of the
original energy form.

This proves the abstract weak-spectrum hypothesis. It does not impose
simplicity, parity, any eigenvalue asymptotic, or pointwise regularity.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.MO433746WeakBasis

open OMA.S_mo_433746

section VariationalInverse

noncomputable abbrev U := Lp ℝ 2 (volume : Measure ℝ)
noncomputable abbrev V := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

noncomputable def quotient (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) / (z.1 - z.2)

def zeroOutside (f : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0

def graphSet : Set (U × V) :=
  {w | zeroOutside w.1 ∧ w.2 =ᵐ[volume] quotient w.1}

private theorem ae_fst {p : ℝ → Prop} (hp : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z.1 :=
  MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hp

private theorem ae_snd {p : ℝ → Prop} (hp : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z.2 :=
  MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hp

theorem quotient_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    quotient f =ᵐ[volume] quotient g := by
  filter_upwards [ae_fst h, ae_snd h] with z h₁ h₂
  simp [quotient, h₁, h₂]

private theorem quotient_meas {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (quotient f) volume := by
  change AEStronglyMeasurable (fun z : ℝ × ℝ => (f z.1 - f z.2) / (z.1 - z.2)) volume
  simp only [div_eq_mul_inv]
  exact ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul (by
      fun_prop : Measurable (fun z : ℝ × ℝ => (z.1 - z.2)⁻¹)).aestronglyMeasurable

theorem isFormDomain_iff_quotient {f : ℝ → ℝ} : IsFormDomain f ↔
    MemLp f 2 volume ∧ zeroOutside f ∧ MemLp (quotient f) 2 volume := by
  constructor <;> rintro ⟨hl, hs, hq⟩ <;> refine ⟨hl, hs, ?_⟩
  · apply (memLp_two_iff_integrable_sq (quotient_meas hl.aestronglyMeasurable)).2
    simpa [quotient, div_pow] using hq
  · have hi := (memLp_two_iff_integrable_sq (quotient_meas hl.aestronglyMeasurable)).1 hq
    simpa [quotient, div_pow] using hi

theorem isFormDomain_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    IsFormDomain f ↔ IsFormDomain g := by
  have hs : zeroOutside f ↔ zeroOutside g := by
    constructor <;> intro hh
    · filter_upwards [h, hh] with x hx h' hi
      rw [← hx, h' hi]
    · filter_upwards [h, hh] with x hx h' hi
      rw [hx, h' hi]
  simp only [isFormDomain_iff_quotient, memLp_congr_ae h, hs,
    memLp_congr_ae (quotient_congr h)]

theorem isFormDomain_iff_graph {f : ℝ → ℝ} : IsFormDomain f ↔
    ∃ w ∈ graphSet, (w.1 : ℝ → ℝ) =ᵐ[volume] f := by
  constructor
  · rw [isFormDomain_iff_quotient]
    rintro ⟨hf, hs, hq⟩
    refine ⟨(hf.toLp f, hq.toLp (quotient f)), ⟨?_, ?_⟩, hf.coeFn_toLp⟩
    · filter_upwards [hf.coeFn_toLp, hs] with x hx h' hi
      rw [hx, h' hi]
    · exact hq.coeFn_toLp.trans (quotient_congr hf.coeFn_toLp).symm
  · rintro ⟨w, ⟨ws, wq⟩, hf⟩
    apply (isFormDomain_congr hf).1
    exact isFormDomain_iff_quotient.2 ⟨Lp.memLp w.1, ws, (Lp.memLp w.2).ae_eq wq⟩

theorem graph_energy {u v : U × V} (hu : u ∈ graphSet) (hv : v ∈ graphSet) :
    energy u.1 v.1 = inner ℝ u.2 v.2 / (2 * Real.pi) := by
  unfold energy
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu.2, hv.2] with z hz hz'
  rw [Real.inner_apply, hz, hz', quotient, quotient, div_mul_div_comm, pow_two]

theorem isClosed_graphSet : IsClosed graphSet := by
  apply IsSeqClosed.isClosed
  intro w x hw hx
  obtain ⟨a, ha, hax⟩ := (tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto x).comp hx)).exists_seq_tendsto_ae
  have ht := ((continuous_snd.tendsto x).comp hx).comp ha.tendsto_atTop
  obtain ⟨b, hb, hbx⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hfst : ∀ᵐ y ∂(volume : Measure ℝ),
      Tendsto (fun n => (w (a (b n))).1 y) atTop (𝓝 (x.1 y)) := by
    filter_upwards [hax] with y hy
    exact hy.comp hb.tendsto_atTop
  have hs : ∀ᵐ y ∂(volume : Measure ℝ), ∀ n, y ∉ interval → (w n).1 y = 0 :=
    ae_all_iff.2 fun n => (hw n).1
  have hq : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ∀ n, (w n).2 z = quotient (w n).1 z :=
    ae_all_iff.2 fun n => (hw n).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hs, hfst] with y hy ht hyo
    have he : (fun n => (w (a (b n))).1 y) = fun _ => 0 := funext fun n => hy _ hyo
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · filter_upwards [hq, ae_fst hfst, ae_snd hfst, hbx] with z hz hz₁ hz₂ ht
    have hlim : Tendsto (fun n => quotient (w (a (b n))).1 z) atTop (𝓝 (quotient x.1 z)) :=
      (hz₁.sub hz₂).div_const _
    have he : (fun n => (w (a (b n))).2 z) = fun n => quotient (w (a (b n))).1 z :=
      funext fun n => hz _
    change Tendsto (fun n => (w (a (b n))).2 z) atTop (𝓝 (x.2 z)) at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht hlim

private theorem quotient_add (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    quotient (f + g) z = quotient f z + quotient g z := by
  have h : f z.1 + g z.1 - (f z.2 + g z.2) =
      (f z.1 - f z.2) + (g z.1 - g z.2) := by ring
  simp only [quotient, Pi.add_apply, h, add_div]

private theorem quotient_smul (c : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    quotient (c • f) z = c * quotient f z := by
  simp only [quotient, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc]

noncomputable def graphSubmodule : Submodule ℝ (U × V) where
  carrier := graphSet
  zero_mem' := by
    change zeroOutside (⇑(0 : U)) ∧ (⇑(0 : V)) =ᵐ[volume] quotient (⇑(0 : U))
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
      exact hx
    · have hq := quotient_congr (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ)), hq] with z hz hz'
      rw [hz, hz']
      simp [quotient]
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · change zeroOutside (⇑(u.1 + v.1))
      filter_upwards [hu.1, hv.1, Lp.coeFn_add u.1 v.1] with x hx hy hz hi
      rw [hz]
      change u.1 x + v.1 x = 0
      rw [hx hi, hy hi, add_zero]
    · change (⇑(u.2 + v.2)) =ᵐ[volume] quotient (⇑(u.1 + v.1))
      have hq := quotient_congr (Lp.coeFn_add u.1 v.1)
      filter_upwards [hu.2, hv.2, Lp.coeFn_add u.2 v.2, hq] with z hx hy hz hq'
      rw [hz, hq', quotient_add]
      change u.2 z + v.2 z = _
      rw [hx, hy]
  smul_mem' c u hu := by
    refine ⟨?_, ?_⟩
    · change zeroOutside (⇑(c • u.1))
      filter_upwards [hu.1, Lp.coeFn_smul c u.1] with x hx hy hi
      simp [hy, hx hi]
    · change (⇑(c • u.2)) =ᵐ[volume] quotient (⇑(c • u.1))
      have hq := quotient_congr (Lp.coeFn_smul c u.1)
      filter_upwards [hu.2, Lp.coeFn_smul c u.2, hq] with z hx hy hz
      simp [hy, hz, quotient_smul, hx, smul_eq_mul]

instance : CompleteSpace graphSubmodule := isClosed_graphSet.completeSpace_coe

private theorem integral_sq_eq_norm_sq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : Lp ℝ 2 μ) : (∫ x, (f x) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

/-- Coercivity from the unit-length exterior interval `(2,3)`. -/
theorem graph_coercive (w : U × V) (hw : w ∈ graphSet) :
    ‖w.1‖ ^ 2 ≤ 16 * ‖w.2‖ ^ 2 := by
  let J := Set.Ioo (2 : ℝ) 3
  let μ : Measure ℝ := volume
  let ν : Measure ℝ := μ.restrict J
  have hμ : μ.prod μ = (volume : Measure (ℝ × ℝ)) := rfl
  have hle : μ.prod ν ≤ μ.prod μ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hv : ν Set.univ = 1 := by
    norm_num [ν, μ, J, Measure.restrict_apply, Real.volume_Ioo]
  have hvInt : ∫ _y, (1 : ℝ) ∂ν = 1 := by simp [hv, integral_const, Measure.real]
  have hy : ∀ᵐ y ∂ν, y ∈ J := ae_restrict_mem measurableSet_Ioo
  have huSq : Integrable (fun x => (w.1 x)^2) μ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable w.1)).1 (Lp.memLp w.1)
  have hqSq : Integrable (fun z => (w.2 z)^2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable w.2)).1 (Lp.memLp w.2)
  have hleft : Integrable (fun z : ℝ × ℝ => (w.1 z.1)^2) (μ.prod ν) := by
    have hyInt : Integrable (fun _ : ℝ => (1 : ℝ)) ν :=
      integrable_const_iff.2 (Or.inr ⟨by rw [hv]; exact ENNReal.one_lt_top⟩)
    simpa using huSq.mul_prod hyInt
  have hc : ∀ᵐ z ∂(μ.prod ν), (w.1 z.1)^2 ≤ 16 * (w.2 z)^2 := by
    have hxzero := ae_mono hle (ae_fst hw.1)
    have hyzero := ae_mono hle (ae_snd hw.1)
    have hzq := ae_mono hle hw.2
    filter_upwards [hxzero, hyzero, hzq, Measure.quasiMeasurePreserving_snd.ae hy]
      with z hxs hys hq hj
    by_cases hxi : z.1 ∈ interval
    · have hx : -1 < z.1 ∧ z.1 < 1 := hxi
      have hy : 2 < z.2 ∧ z.2 < 3 := hj
      have hz : z.2 ∉ interval := by intro hi; exact (not_lt_of_ge (by linarith : 1 ≤ z.2)) hi.2
      have hxy : z.1 - z.2 ≠ 0 := by linarith [hx.2, hy.1]
      have he : w.2 z * (z.1 - z.2) = w.1 z.1 := by
        rw [hq, quotient, hys hz, sub_zero, div_mul_cancel₀ _ hxy]
      have hdist : (z.1 - z.2)^2 ≤ 16 := by
        have ha : |z.1 - z.2| ≤ 4 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        nlinarith [abs_nonneg (z.1 - z.2), sq_abs (z.1 - z.2)]
      rw [← he, mul_pow]
      calc
        _ ≤ (w.2 z)^2 * 16 := mul_le_mul_of_nonneg_left hdist (sq_nonneg (w.2 z))
        _ = _ := mul_comm _ _
    · simpa only [hxs hxi, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (w.2 z)))
  calc
    ‖w.1‖ ^ 2 = ∫ z : ℝ × ℝ, (w.1 z.1)^2 ∂(μ.prod ν) := by
      rw [integral_prod _ hleft, ← integral_sq_eq_norm_sq]
      congr 1
      funext x
      simpa only [mul_one, hvInt] using
        (integral_const_mul (μ := ν) ((w.1 x)^2) (fun _ => (1 : ℝ))).symm
    _ ≤ ∫ z : ℝ × ℝ, 16 * (w.2 z)^2 ∂(μ.prod ν) :=
      integral_mono_ae hleft ((hqSq.mono_measure hle).const_mul _) hc
    _ ≤ ∫ z : ℝ × ℝ, 16 * (w.2 z)^2 ∂(μ.prod μ) :=
      integral_mono_measure hle (Eventually.of_forall fun _ => by positivity) (hqSq.const_mul _)
    _ = 16 * ‖w.2‖ ^ 2 := by rw [integral_const_mul, integral_sq_eq_norm_sq]

noncomputable def graphToU : graphSubmodule →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U V).comp graphSubmodule.subtypeL

noncomputable def graphToV : graphSubmodule →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ U V).comp graphSubmodule.subtypeL

private theorem graph_norm_le (x : graphSubmodule) : ‖x‖ ≤ 4 * ‖graphToV x‖ := by
  have h := graph_coercive x.1 x.2
  have h₁ : ‖x.1.1‖ ≤ 4 * ‖x.1.2‖ := by
    by_contra! hk
    have hl := mul_self_lt_mul_self (show 0 ≤ 4 * ‖x.1.2‖ by positivity) hk
    nlinarith
  change ‖x.1‖ ≤ 4 * ‖x.1.2‖
  exact max_le h₁ (by nlinarith [norm_nonneg x.1.2])

private theorem graphToV_anti : AntilipschitzWith 4 graphToV := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  simpa only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat] using graph_norm_le (x - y)

/-- The same form domain, now as a Hilbert space with norm `‖quotient f‖₂`. -/
noncomputable def energySpace : Submodule ℝ V := graphToV.range

instance : CompleteSpace energySpace := (graphToV_anti.isClosed_range graphToV.uniformContinuous).completeSpace_coe

noncomputable def energyEquiv : graphSubmodule ≃L[ℝ] energySpace :=
  ContinuousLinearEquiv.ofBijective graphToV.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun x y h => graphToV_anti.injective (congrArg Subtype.val h))
    (LinearMap.range_eq_top.mpr (by
      intro y
      obtain ⟨x, hx⟩ := y.2
      exact ⟨x, Subtype.ext hx⟩))

noncomputable def energyInclusion : energySpace →L[ℝ] U :=
  graphToU.comp energyEquiv.symm.toContinuousLinearMap

noncomputable def solveGraph (f : U) : graphSubmodule :=
  energyEquiv.symm ((2 * Real.pi) • energyInclusion.adjoint f)

/-- Riesz solution of the original energy equation, with the normalization
`1 / (2π)` accounted for exactly. -/
theorem solveGraph_energy (f : U) (x : graphSubmodule) :
    energy (solveGraph f).1.1 x.1.1 = inner ℝ f x.1.1 := by
  rw [graph_energy (solveGraph f).2 x.2]
  change inner ℝ (energyEquiv (solveGraph f)) (energyEquiv x) / (2 * Real.pi) =
    inner ℝ f x.1.1
  rw [solveGraph, ContinuousLinearEquiv.apply_symm_apply]
  change @inner ℝ energySpace _ ((2 * Real.pi) • energyInclusion.adjoint f) (energyEquiv x) /
    (2 * Real.pi) = inner ℝ f x.1.1
  rw [real_inner_smul_left (energyInclusion.adjoint f) (energyEquiv x) (2 * Real.pi),
    ContinuousLinearMap.adjoint_inner_left]
  have he : energyInclusion (energyEquiv x) = x.1.1 := by
    simp [energyInclusion, graphToU]
  rw [he, mul_comm, mul_div_cancel_right₀ _ (by positivity : 2 * Real.pi ≠ 0)]

noncomputable def weakInverse : U →L[ℝ] U :=
  (2 * Real.pi) • (energyInclusion.comp energyInclusion.adjoint)

theorem weakInverse_positive : weakInverse.IsPositive :=
  energyInclusion.isPositive_self_comp_adjoint.smul_of_nonneg (by positivity)

private theorem solveGraph_fst (f : U) : (solveGraph f).1.1 = weakInverse f := by
  change graphToU (energyEquiv.symm ((2 * Real.pi) • energyInclusion.adjoint f)) = _
  simp [weakInverse, energyInclusion]

private theorem energy_congr_right (f : ℝ → ℝ) {g g' : ℝ → ℝ}
    (h : g =ᵐ[volume] g') : energy f g = energy f g' := by
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_fst h, ae_snd h] with z h₁ h₂
  rw [h₁, h₂]

private theorem inner_eq_setIntegral (f g : U) (hg : zeroOutside g) :
    inner ℝ f g = ∫ x in interval, f x * g x := by
  rw [L2.inner_def, ← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [hg] with x h
  by_cases hx : x ∈ interval
  · simp [Set.indicator_of_mem hx, mul_comm]
  · simp [Set.indicator_of_notMem hx, h hx]

/-- The bounded positive weak inverse satisfies the original variational
identity against every test in `IsFormDomain`. No compactness or spectral
assumption is needed here. -/
theorem weakInverse_spec (f : U) : IsFormDomain (weakInverse f) ∧
    ∀ g : ℝ → ℝ, IsFormDomain g → energy (weakInverse f) g = ∫ x in interval, f x * g x := by
  constructor
  · exact isFormDomain_iff_graph.2 ⟨(solveGraph f).1, (solveGraph f).2,
      by rw [solveGraph_fst]⟩
  · intro g hg
    obtain ⟨v, hv, hva⟩ := isFormDomain_iff_graph.1 hg
    have he := solveGraph_energy f (⟨v, hv⟩ : graphSubmodule)
    change energy (solveGraph f).1.1 v.1 = inner ℝ f v.1 at he
    rw [solveGraph_fst, energy_congr_right (weakInverse f) hva, inner_eq_setIntegral f v.1 hv.1] at he
    rw [he]
    exact integral_congr_ae (ae_restrict_of_ae (Filter.EventuallyEq.rfl.mul hva))

private theorem energy_symm (f g : ℝ → ℝ) : energy f g = energy g f := by
  simp only [energy, mul_comm (f _ - f _) (g _ - g _)]

private theorem energy_smul (c : ℝ) (f g : ℝ → ℝ) :
    energy (c • f) g = c * energy f g := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc, mul_div_assoc,
    integral_const_mul]

/-- The nonlocal variational eigenvalue problem is the ordinary eigenspace
problem for the bounded inverse, restricted to the form domain. -/
theorem weakEigenfunction_iff (f : U) (hf : IsFormDomain f) (l : ℝ) :
    IsWeakEigenfunction f l ↔ l • weakInverse f = f := by
  constructor
  · intro h
    obtain ⟨w, hw, hwa⟩ := isFormDomain_iff_graph.1 hf
    let x : graphSubmodule := ⟨w, hw⟩
    have hxf : x.1.1 = f := Lp.ext hwa
    let y := solveGraph f
    let z := x - l • y
    have hz : IsFormDomain z.1.1 :=
      isFormDomain_iff_graph.2 ⟨z.1, z.2, Filter.EventuallyEq.rfl⟩
    have h₁ : energy x.1.1 z.1.1 = l * inner ℝ f z.1.1 := by
      rw [hxf, h.2 _ hz, inner_eq_setIntegral f z.1.1 z.2.1]
    have h₂ : energy y.1.1 z.1.1 = inner ℝ f z.1.1 := solveGraph_energy f z
    rw [graph_energy x.2 z.2] at h₁
    rw [graph_energy y.2 z.2] at h₂
    have hp : 2 * Real.pi ≠ 0 := by positivity
    rw [div_eq_iff hp] at h₁ h₂
    have hzz : inner ℝ z.1.2 z.1.2 = 0 := by
      change inner ℝ (x.1.2 - l • y.1.2) z.1.2 = 0
      rw [inner_sub_left, real_inner_smul_left, h₁, h₂]
      ring
    have hzn : z.1.2 = 0 := by
      rw [real_inner_self_eq_norm_sq] at hzz
      exact norm_eq_zero.mp (by nlinarith)
    have hz0 : z = 0 := graphToV_anti.injective (by simpa [graphToV] using hzn)
    have hxy : x = l • y := sub_eq_zero.mp hz0
    have hpr : x.1.1 = l • y.1.1 := congrArg (fun t : graphSubmodule => t.1.1) hxy
    rwa [hxf, solveGraph_fst, eq_comm] at hpr
  · intro h
    refine ⟨hf, ?_⟩
    intro g hg
    have ha := Lp.coeFn_smul l (weakInverse f)
    rw [h] at ha
    rw [energy_symm f g, energy_congr_right g ha, energy_symm g, energy_smul,
      (weakInverse_spec f).2 g hg]

end VariationalInverse

section CompactnessAndDensity

open Set Function ContinuousLinearMap
open scoped NNReal BigOperators

private theorem quotient_integrable_sq {f : ℝ → ℝ} (hf : IsFormDomain f) :
    Integrable (fun z => (quotient f z)^2) volume := by
  simpa [quotient, div_pow] using hf.2.2

private theorem centered_variance {μ : Measure ℝ} [IsFiniteMeasure μ] {v : ℝ → ℝ}
    (hv : MemLp v 2 μ) (hc : ∫ x, v x ∂μ = 0) :
    (∫ z : ℝ × ℝ, (v z.1 - v z.2)^2 ∂(μ.prod μ)) =
      2 * μ.real univ * ∫ x, (v x)^2 ∂μ := by
  have hvi := hv.integrable (by norm_num)
  have hvs := hv.integrable_sq
  have h1 : Integrable (fun z : ℝ × ℝ => (v z.1)^2) (μ.prod μ) := by
    simpa using hvs.mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun z : ℝ × ℝ => (v z.2)^2) (μ.prod μ) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hvs
  have h3 := (hvi.mul_prod hvi).const_mul (2 : ℝ)
  simp_rw [show ∀ z : ℝ × ℝ, (v z.1 - v z.2)^2 =
      (v z.1)^2 + (v z.2)^2 - 2 * (v z.1 * v z.2) by intro z; ring]
  have h12 : Integrable (fun z : ℝ × ℝ => (v z.1)^2 + (v z.2)^2) (μ.prod μ) := h1.add h2
  rw [integral_sub h12 h3, integral_add h1 h2,
    integral_fun_fst (fun x => (v x)^2), integral_fun_snd (fun x => (v x)^2),
    integral_const_mul, integral_prod_mul, hc]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  ring

private theorem cell_variance_bound {f : ℝ → ℝ} (hf : IsFormDomain f) {a b : ℝ} (hab : a < b) :
    (∫ x in Ioc a b, (f x - ((∫ y in Ioc a b, f y) / (b-a)))^2) ≤
      ((b-a)/2) * ∫ z in (Ioc a b) ×ˢ (Ioc a b), (quotient f z)^2 := by
  let J := Ioc a b
  let μ : Measure ℝ := volume.restrict J
  let c := (∫ x, f x ∂μ) / (b-a)
  let v := fun x => f x - c
  have hvol : volume J = ENNReal.ofReal (b-a) := Real.volume_Ioc
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol]; exact ENNReal.ofReal_lt_top⟩
  have hμ : μ.real univ = b-a := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hfm : MemLp f 2 μ := hf.1.mono_measure Measure.restrict_le_self
  have hvm : MemLp v 2 μ := hfm.sub (memLp_const c)
  have hvc : ∫ x, v x ∂μ = 0 := by
    change (∫ x, f x - c ∂μ) = 0
    rw [integral_sub (hfm.integrable (by norm_num)) (integrable_const c), integral_const,
      smul_eq_mul, hμ]
    dsimp [c]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hv := centered_variance hvm hvc
  simp only [v, sub_sub_sub_cancel_right] at hv
  rw [hμ] at hv
  have hle : (∫ z, (f z.1 - f z.2)^2 ∂(μ.prod μ)) ≤
      (b-a)^2 * ∫ z, (quotient f z)^2 ∂(μ.prod μ) := by
    have hq : Integrable (fun z => (quotient f z)^2) (μ.prod μ) := by
      exact (quotient_integrable_sq hf).mono_measure (Measure.prod_mono
        Measure.restrict_le_self Measure.restrict_le_self)
    have hpt : ∀ᵐ z ∂(μ.prod μ), (f z.1 - f z.2)^2 ≤ (b-a)^2 * (quotient f z)^2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume)
        (measurableSet_Ioc : MeasurableSet J)),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume)
          (measurableSet_Ioc : MeasurableSet J))] with z hx hy
      change z.1 ∈ Ioc a b at hx
      change z.2 ∈ Ioc a b at hy
      by_cases hxy : z.1 = z.2
      · simp [quotient, hxy]
      · have he : (quotient f z) * (z.1 - z.2) = f z.1 - f z.2 := by
          exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
        have hd : (z.1 - z.2)^2 ≤ (b-a)^2 := by
          have hd' : |z.1 - z.2| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd' 2
        rw [← he, mul_pow, mul_comm ((quotient f z)^2)]
        exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hq.const_mul _) hpt
  rw [hv] at hle
  have hb : 0 < b-a := sub_pos.mpr hab
  have hdiv : (∫ x, (f x - c)^2 ∂μ) ≤
      ((b-a)/2) * ∫ z, (quotient f z)^2 ∂(μ.prod μ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * (b-a) by positivity)).mp
    calc
      _ ≤ (b-a)^2 * ∫ z, (quotient f z)^2 ∂(μ.prod μ) := hle
      _ = _ := by ring
  rw [Measure.prod_restrict] at hdiv
  exact hdiv

private noncomputable def width (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private noncomputable def edge (n k : ℕ) : ℝ := -1 + k * width n

private theorem edge_mono (n : ℕ) : StrictMono (edge n) := by
  intro i j hij
  unfold edge
  linarith only [mul_lt_mul_of_pos_right (show (i : ℝ) < (j : ℝ) by exact_mod_cast hij) (width_pos n)]

private theorem edge_last (n : ℕ) : edge n (n+1) = 1 := by
  unfold edge width
  rw [Nat.cast_add, Nat.cast_one, mul_comm, div_mul_cancel₀ _ (by positivity)]
  norm_num

private noncomputable def cell (n : ℕ) (i : Fin (n+1)) : Set ℝ :=
  Ioc (edge n i) (edge n (i+1))

private theorem cell_meas (n : ℕ) (i : Fin (n+1)) : MeasurableSet (cell n i) :=
  measurableSet_Ioc

private theorem edge_diff (n k : ℕ) : edge n (k+1) - edge n k = width n := by
  simp only [edge, Nat.cast_add, Nat.cast_one]
  ring

private theorem cell_union (n : ℕ) : (⋃ i, cell n i) = Ioc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    change edge n i < x ∧ x ≤ edge n (i+1) at hi
    have hl := (edge_mono n).monotone (Nat.zero_le (i : ℕ))
    have hr := (edge_mono n).monotone (Nat.succ_le_of_lt i.isLt)
    rw [show edge n 0 = -1 by simp [edge]] at hl
    rw [edge_last] at hr
    exact ⟨hl.trans_lt hi.1, hi.2.trans hr⟩
  · intro x hx
    have hx' : x ∈ Ioc (edge n 0) (edge n (n+1)) := by
      rw [edge_last, show edge n 0 = -1 by simp [edge]]
      exact hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc (n+1) (edge n) hx')
    obtain ⟨hiN, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hiN⟩, hxi⟩

private theorem cell_disjoint (n : ℕ) : Pairwise (Disjoint on cell n) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Ioc_disjoint_Ioc_of_le ((edge_mono n).monotone (Nat.succ_le_of_lt h))
  · exact (Ioc_disjoint_Ioc_of_le ((edge_mono n).monotone (Nat.succ_le_of_lt h))).symm

private noncomputable def cellVec (n : ℕ) (i : Fin (n+1)) : U :=
  indicatorConstLp 2 (cell_meas n i)
    (by change volume (Ioc (edge n i) (edge n (i+1))) ≠ ∞; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) 1

private theorem cellVec_ae (n : ℕ) (i : Fin (n+1)) :
    (⇑(cellVec n i)) =ᵐ[volume] (cell n i).indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

private theorem inner_cellVec (n : ℕ) (i : Fin (n+1)) (u : U) :
    inner ℝ (cellVec n i) u = ∫ x in cell n i, u x := by
  rw [L2.inner_def, ← integral_indicator (cell_meas n i)]
  apply integral_congr_ae
  filter_upwards [cellVec_ae n i] with x hx
  by_cases hi : x ∈ cell n i
  · simp [hx, hi]
  · simp [hx, hi]

private noncomputable def term (n : ℕ) (i : Fin (n+1)) : U →L[ℝ] U :=
  (width n)⁻¹ • (ContinuousLinearMap.toSpanSingleton ℝ (cellVec n i)).comp
    (innerSL ℝ (cellVec n i))

private noncomputable def project (n : ℕ) : U →L[ℝ] U :=
  ∑ i : Fin (n+1), term n i

private noncomputable def average (n : ℕ) (i : Fin (n+1)) (u : U) : ℝ :=
  (∫ x in cell n i, u x) / width n

private theorem project_isCompact (n : ℕ) : IsCompactOperator (project n) := by
  change project n ∈ compactOperator (RingHom.id ℝ) U U
  apply Submodule.sum_mem
  intro i _
  change IsCompactOperator (term n i)
  unfold term
  exact ((isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℝ (cellVec n i))).comp_clm
      (innerSL ℝ (cellVec n i))).smul ((width n)⁻¹ : ℝ)

private theorem project_apply (n : ℕ) (u : U) :
    project n u = ∑ i : Fin (n+1), average n i u • cellVec n i := by
  simp only [project, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [term, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
    inner_cellVec, average, smul_smul, div_eq_mul_inv, mul_comm]

private theorem project_ae (n : ℕ) (u : U) : (⇑(project n u)) =ᵐ[volume]
    fun x => ∑ i : Fin (n+1), (cell n i).indicator (fun _ => average n i u) x := by
  rw [project_apply]
  have hs : ∀ i : Fin (n+1),
      (⇑(average n i u • cellVec n i)) =ᵐ[volume]
        (cell n i).indicator (fun _ => average n i u) := by
    intro i
    filter_upwards [Lp.coeFn_smul (average n i u) (cellVec n i), cellVec_ae n i] with x hx hy
    by_cases hi : x ∈ cell n i <;> simp [hx, hy, hi, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin (n+1) => average n i u • cellVec n i),
    ae_all_iff.2 hs] with x hx hy
  rw [hx]
  exact Finset.sum_congr rfl (fun i _ => hy i)

private theorem sum_cell_on (n : ℕ) (u : U) (x : ℝ) (i : Fin (n+1)) (h : x ∈ cell n i) :
    (∑ j : Fin (n+1), (cell n j).indicator (fun _ => average n j u) x) = average n i u := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    have h' : x ∉ cell n j := fun hjx => (disjoint_left.1 (cell_disjoint n hj)) hjx h
    simp [h']
  · simp

private theorem sum_cell_off (n : ℕ) (u : U) (x : ℝ) (h : x ∉ ⋃ i, cell n i) :
    (∑ j : Fin (n+1), (cell n j).indicator (fun _ => average n j u) x) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact indicator_of_notMem (fun hj => h (mem_iUnion.2 ⟨j, hj⟩)) _

private theorem project_error_sq (n : ℕ) (u : U) (hu : IsFormDomain u) :
    ‖u - project n u‖^2 ≤
      (width n / 2) * ∫ z : ℝ × ℝ, (quotient u z)^2 := by
  let v := u - project n u
  let S := ⋃ i, cell n i
  have hS : MeasurableSet S := MeasurableSet.iUnion (cell_meas n)
  have hv := (Lp.memLp v).integrable_sq
  have hv_ae : (⇑v) =ᵐ[volume] fun x =>
      u x - ∑ i : Fin (n+1), (cell n i).indicator (fun _ => average n i u) x := by
    filter_upwards [Lp.coeFn_sub u (project n u), project_ae n u] with x hx hx'
    change (u - project n u) x = _
    rw [hx]
    change u x - project n u x = _
    rw [hx']
  have hv_zero : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S → v x = 0 := by
    filter_upwards [hv_ae, hu.2.1] with x hx hz hxS
    have hz' : x ∉ interval := by
      intro hi
      apply hxS
      change x ∈ ⋃ i, cell n i
      rw [cell_union]
      exact ⟨hi.1, hi.2.le⟩
    rw [hx, sum_cell_off n u x hxS, hz hz', sub_zero]
  have hq := quotient_integrable_sq hu
  have hd : 0 ≤ width n / 2 := by have := width_pos n; positivity
  change ‖v‖^2 ≤ _
  rw [← integral_sq_eq_norm_sq]
  calc
    (∫ x, (v x)^2) = ∫ x in S, (v x)^2 := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [hv_zero] with x hx
      by_cases h : x ∈ S
      · simp [h]
      · simp [h, hx h]
    _ = ∑ i : Fin (n+1), ∫ x in cell n i, (v x)^2 :=
      integral_iUnion_fintype (cell_meas n) (cell_disjoint n) (fun _ => hv.integrableOn)
    _ ≤ ∑ i : Fin (n+1), (width n / 2) *
        ∫ z in (cell n i) ×ˢ (cell n i), (quotient u z)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hEq : (∫ x in cell n i, (v x)^2) =
          ∫ x in cell n i, (u x - average n i u)^2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hv_ae, ae_restrict_mem (cell_meas n i)] with x he hi
        rw [he, sum_cell_on n u x i hi]
      rw [hEq]
      have h := cell_variance_bound hu (edge_mono n (Nat.lt_succ_self (i : ℕ)))
      simpa only [cell, average, edge_diff] using h
    _ ≤ (width n/2) * ∫ z : ℝ × ℝ, (quotient u z)^2 := by
      rw [← Finset.mul_sum, ← integral_iUnion_fintype
        (fun i => (cell_meas n i).prod (cell_meas n i))
        (fun _ _ hij => disjoint_prod.mpr (Or.inl (cell_disjoint n hij)))
        (fun _ => hq.integrableOn)]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hq (Eventually.of_forall fun _ => sq_nonneg _)) hd

private theorem inverse_q_bound {K : U →L[ℝ] U}
    (hK : ∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) (f : U) :
    (∫ z, (quotient (K f) z)^2) ≤ (2 * Real.pi * ‖K‖) * ‖f‖^2 := by
  have hf := (hK f).1
  have he := (hK f).2 (K f) hf
  unfold energy at he
  rw [← inner_eq_setIntegral f (K f) hf.2.1, div_eq_iff (by positivity : 2 * Real.pi ≠ 0)] at he
  have he' : (∫ z, (quotient (K f) z)^2) = 2 * Real.pi * inner ℝ f (K f) := by
    simp only [quotient, div_pow]
    simpa only [pow_two, mul_comm] using he
  rw [he']
  calc
    _ ≤ 2 * Real.pi * (‖f‖ * ‖K f‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm f (K f)) (by positivity)
    _ ≤ 2 * Real.pi * (‖f‖ * (‖K‖ * ‖f‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (K.le_opNorm f) (norm_nonneg f)) (by positivity)
    _ = _ := by ring

private theorem inverse_isCompact (K : U →L[ℝ] U)
    (hK : ∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) :
    IsCompactOperator K := by
  let C := 2 * Real.pi * ‖K‖
  let r := fun n => width n / 2 * C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr (n : ℕ) : 0 ≤ r n := by dsimp [r]; have := width_pos n; positivity
  have hsq (n : ℕ) (f : U) : ‖((project n).comp K - K) f‖^2 ≤ r n * ‖f‖^2 := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ← norm_sub_rev (K f)]
    calc
      _ ≤ (width n / 2) * ∫ z, (quotient (K f) z)^2 :=
        project_error_sq n (K f) (hK f).1
      _ ≤ (width n / 2) * (C * ‖f‖^2) := by
        exact mul_le_mul_of_nonneg_left (inverse_q_bound hK f) (by have := width_pos n; positivity)
      _ = _ := by simp only [r, mul_assoc]
  have hopp (n : ℕ) : ‖(project n).comp K - K‖ ≤ Real.sqrt (r n) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    have H := hsq n f
    have he : (Real.sqrt (r n) * ‖f‖)^2 = r n * ‖f‖^2 := by
      rw [mul_pow, Real.sq_sqrt (hr n)]
    rw [← he] at H
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp H
  have hlim : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    have he (n : ℕ) : r n = C * (1 / ((n : ℝ) + 1)) := by
      dsimp [r, width]
      ring
    rw [show r = (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) from funext he]
    simpa only [mul_zero] using h
  have hsqrt : Tendsto (fun n => Real.sqrt (r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  have hconv : Tendsto (fun n => (project n).comp K) atTop (𝓝 K) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hopp hsqrt)
  exact isCompactOperator_of_tendsto hconv (Eventually.of_forall fun n => (project_isCompact n).comp_clm K)

private theorem smooth_test_in_form {g : ℝ → ℝ} (hd : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ interval) : IsFormDomain g := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hd.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hout : ∀ x ∉ interval, g x = 0 := by
    intro x hx
    by_contra hn
    exact hx (hs (subset_tsupport _ hn))
  refine ⟨hc.memLp_of_bound hd.continuous.aestronglyMeasurable _ (Eventually.of_forall hM),
    Eventually.of_forall hout, ?_⟩
  let k := fun t : ℝ => (1 + t^2)⁻¹
  let ind := interval.indicator (fun _ : ℝ => (1 : ℝ))
  let D := fun z : ℝ × ℝ => ind z.1 * k (z.2 - z.1)
  let C := (L : ℝ)^2 + (2*M)^2
  have hC : 0 ≤ C := by positivity
  have hDi : Integrable D volume := by
    have hi : Integrable ind volume := by
      exact integrable_indicator_iff (show MeasurableSet interval from measurableSet_Ioo) |>.2
        (integrableOn_const (by simp [interval, Real.volume_Ioo]))
    exact MeasurePreserving.integrable_comp_of_integrable
      (measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ))
      (hi.mul_prod integrable_inv_one_add_sq)
  have hDs : Integrable (fun z : ℝ × ℝ => D z.swap) volume := hDi.swap
  have hm : Measurable (fun z : ℝ × ℝ => (g z.1 - g z.2)^2 / (z.1 - z.2)^2) := by
    exact (((hd.continuous.measurable.comp measurable_fst).sub
      (hd.continuous.measurable.comp measurable_snd)).pow_const _).div
      ((measurable_fst.sub measurable_snd).pow_const _)
  refine ((hDi.add hDs).const_mul C).mono' hm.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  have hn : 0 ≤ (g z.1 - g z.2)^2 / (z.1 - z.2)^2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  have hD (z : ℝ × ℝ) : 0 ≤ D z := by
    dsimp [D, k, ind]
    exact mul_nonneg (by classical exact indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
  have hq : (g z.1 - g z.2)^2 / (z.1 - z.2)^2 ≤ C / (1 + (z.2 - z.1)^2) := by
    by_cases hz : z.1 = z.2
    · simp [hz, hC]
    have hn0 : z.1 - z.2 ≠ 0 := sub_ne_zero.mpr hz
    have hd0 : 0 < (z.1 - z.2)^2 := sq_pos_of_ne_zero hn0
    have hL₁ : |g z.1-g z.2| ≤ L * |z.1-z.2| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul z.1 z.2
    have hQ : (g z.1 - g z.2)^2 / (z.1 - z.2)^2 ≤ (L : ℝ)^2 := by
      apply (div_le_iff₀ hd0).2
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hL₁ 2
    have hAbs : |g z.1 - g z.2| ≤ 2*M := by
      have ha := abs_sub (g z.1) (g z.2)
      have h₁ := hM z.1
      have h₂ := hM z.2
      rw [Real.norm_eq_abs] at h₁ h₂
      linarith
    have hQ₂ : (g z.1 - g z.2)^2 ≤ (2*M)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [show (z.2-z.1)^2 = (z.1-z.2)^2 by ring]
    apply (le_div_iff₀ (by positivity : 0 < 1+(z.1-z.2)^2)).2
    rw [mul_add, mul_one, div_mul_cancel₀ _ hd0.ne']
    exact add_le_add hQ hQ₂
  by_cases hx : z.1 ∈ interval
  · have hDx : D z = (1 + (z.2-z.1)^2)⁻¹ := by simp [D, k, ind, hx]
    change _ ≤ C * (D z + D z.swap)
    calc
      _ ≤ C * D z := by simpa only [hDx, div_eq_mul_inv] using hq
      _ ≤ C * (D z + D z.swap) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hD _)) hC
  · by_cases hy : z.2 ∈ interval
    · have hDy : D z.swap = (1 + (z.2-z.1)^2)⁻¹ := by
        simp [D, k, ind, hy, show (z.1-z.2)^2 = (z.2-z.1)^2 by ring]
      change _ ≤ C * (D z + D z.swap)
      calc
        _ ≤ C * D z.swap := by simpa only [hDy, div_eq_mul_inv] using hq
        _ ≤ C * (D z + D z.swap) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hD _)) hC
    · rw [hout z.1 hx, hout z.2 hy, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
      exact mul_nonneg hC (add_nonneg (hD _) (hD _))

private theorem kernel_exterior (K : U →L[ℝ] U)
    (hK : ∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) :
    ∀ f : U, K f = 0 → ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interval → f x = 0 := by
  intro f hzero
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · exact ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  · intro g hd hc hs
    have hg := (hK f).2 g (smooth_test_in_form hd hc hs)
    have hleft : energy (K f) g = 0 := by
      have hae : (K f : ℝ → ℝ) =ᵐ[volume] 0 := by
        rw [hzero]
        exact Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
      unfold energy
      suffices (∫ z : ℝ × ℝ, ((K f : ℝ → ℝ) z.1 - (K f : ℝ → ℝ) z.2) *
          (g z.1 - g z.2) / (z.1-z.2)^2) = 0 by rw [this, zero_div]
      rw [← integral_zero (μ := (volume : Measure (ℝ × ℝ))) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae, Measure.quasiMeasurePreserving_snd.ae hae]
        with z h₁ h₂
      change ((K f : ℝ → ℝ) z.1 - (K f : ℝ → ℝ) z.2) * (g z.1 - g z.2) /
        (z.1-z.2)^2 = 0
      simp [h₁, h₂]
    rw [← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)] at hg
    rw [hleft] at hg
    rw [hg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ interval
    · simp [hx, smul_eq_mul, mul_comm]
    · have hz : g x = 0 := by
        by_contra hn
        exact hx (hs (subset_tsupport _ hn))
      simp [hx, hz]

end CompactnessAndDensity

section OrderedSpectrum

open Set Submodule
open scoped NNReal RealInnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem maximal_eigenvector {T : E →L[ℝ] E} [Nontrivial E]
    (hc : IsCompactOperator T) (hp : T.IsPositive) (hi : Function.Injective T) :
    ∃ x : E, ‖x‖ = 1 ∧ T x = ‖T‖ • x := by
  have hn : T ≠ 0 := by
    intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne E
    exact hxy (hi (by simp [h]))
  have hr := T.spectralRadius_eq_nnnorm hp.isSelfAdjoint
  have hnS : (spectrum ℝ T).Nonempty := by
    by_contra h
    have hS : spectrum ℝ T = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hz : (‖T‖₊ : ℝ≥0∞) = 0 := hr.symm.trans (by simp [spectralRadius, hS])
    exact hn (norm_eq_zero.mp (by simpa using congrArg ENNReal.toReal hz))
  have hr' : (spectralRadius ℝ T).toReal = ‖T‖ := by rw [hr]; rfl
  have hnorm : ‖T‖ ∈ spectrum ℝ T := by
    rcases Real.spectralRadius_mem_spectrum_or hnS with h | h
    · simpa only [hr'] using h
    · rw [hr'] at h
      have hnonneg : 0 ≤ -‖T‖ := (SpectrumRestricts.nnreal_iff.mp hp.spectrumRestricts) _ h
      linarith only [hnonneg, norm_pos_iff.mpr hn]
  obtain ⟨y, hy, hy0⟩ := ((hc.hasEigenvalue_iff_mem_spectrum
    (norm_ne_zero_iff.mpr hn)).2 hnorm).exists_hasEigenvector
  have hey : T y = ‖T‖ • y := Module.End.mem_eigenspace_iff.mp hy
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  · rw [map_smul, hey, smul_comm]

omit [CompleteSpace E] in
private theorem not_uniform_eigenvalue_lower_bound {T : E →L[ℝ] E} (hc : IsCompactOperator T)
    {v : ℕ → E} {m : ℕ → ℝ} (hn : ∀ i, ‖v i‖ = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0)
    (he : ∀ i, T (v i) = m i • v i) {r : ℝ} (hr : 0 < r) :
    ¬ ∀ i, r ≤ m i := by
  intro hl
  obtain ⟨z, _, φ, hφ, hφlim⟩ := (hc.isCompact_closure_image_closedBall 1).isSeqCompact
    (x := fun n => T (v n)) fun n => subset_closure (mem_image_of_mem T (by simpa using (hn n).le))
  have hs : Tendsto (fun n => T (v (φ (n+1))) - T (v (φ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hφlim.comp (tendsto_add_atTop_nat 1)).sub hφlim
  have hevent : ∀ᶠ n in atTop, ‖T (v (φ (n+1))) - T (v (φ n))‖ < r :=
    (tendsto_order.1 (by simpa only [norm_zero] using hs.norm)).2 _ hr
  obtain ⟨n, hnlt⟩ := hevent.exists
  have hne := (hφ (Nat.lt_succ_self n)).ne'
  have h₁ := hl (φ (n+1))
  have h₂ := hl (φ n)
  have heq : ‖T (v (φ (n+1))) - T (v (φ n))‖^2 = (m (φ (n+1)))^2 + (m (φ n))^2 := by
    rw [norm_sub_sq_real, he, he, real_inner_smul_left, real_inner_smul_right, ho _ _ hne]
    simp [norm_smul, hn, Real.norm_of_nonneg (hr.le.trans h₁), Real.norm_of_nonneg (hr.le.trans h₂)]
  have hs₁ := (sq_le_sq₀ hr.le (hr.le.trans h₁)).2 h₁
  have hs₂ : ‖T (v (φ (n+1))) - T (v (φ n))‖^2 < r^2 :=
    (sq_lt_sq₀ (norm_nonneg _) hr.le).2 hnlt
  nlinarith only [heq, hs₁, hs₂, sq_nonneg (m (φ n))]

private structure Frame (T : E →L[ℝ] E) where
  used : Submodule ℝ E
  fin : FiniteDimensional ℝ used
  invariant : ∀ x ∈ used, T x ∈ used

omit [CompleteSpace E] in
private theorem complementary_invariant {T : E →L[ℝ] E} (hs : T.IsSymmetric) (p : Frame T) :
    ∀ x ∈ p.usedᗮ, T x ∈ p.usedᗮ := by
  intro x hx y hy
  calc
    inner ℝ y (T x) = inner ℝ (T y) x := (hs y x).symm
    _ = 0 := ((p.used.mem_orthogonal x).1 hx) _ (p.invariant y hy)

omit [CompleteSpace E] in
private theorem complement_nontrivial {T : E →L[ℝ] E} (hE : ¬ FiniteDimensional ℝ E)
    (p : Frame T) : Nontrivial p.usedᗮ := by
  let : FiniteDimensional ℝ p.used := p.fin
  rw [← not_subsingleton_iff_nontrivial, Submodule.subsingleton_iff_eq_bot]
  intro h
  have ht := (p.used.orthogonal_eq_bot_iff).mp h
  let : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := ht ▸ p.fin
  exact hE (Submodule.topEquiv (R := ℝ) (M := E)).finiteDimensional

private noncomputable def Frame.extend {T : E →L[ℝ] E} (p : Frame T) (v : E) {m : ℝ}
    (hv : T v = m • v) : Frame T := by
  letI : FiniteDimensional ℝ p.used := p.fin
  refine ⟨p.used ⊔ ℝ ∙ v, inferInstance, ?_⟩
  intro x hx
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [map_add, map_smul, hv, smul_smul]
  exact Submodule.add_mem_sup (p.invariant _ hu) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem ordered_basis (T : E →L[ℝ] E) (hcomp : IsCompactOperator T)
    (hpos : T.IsPositive) (hinj : Function.Injective T) (hE : ¬ FiniteDimensional ℝ E) :
    ∃ (m : ℕ → ℝ) (v : ℕ → E), Antitone m ∧ (∀ j, 0 < m j) ∧
      (∀ j, T (v j) = m j • v j) ∧
      (∀ j k, inner ℝ (v j) (v k) = if j = k then 1 else 0) ∧
      (∀ f g : E, (∀ j, inner ℝ f (v j) = inner ℝ g (v j)) → f = g) := by
  classical
  let rest (p : Frame T) : p.usedᗮ →L[ℝ] p.usedᗮ :=
    T.restrict (complementary_invariant hpos.isSymmetric p)
  have hrest_pos (p : Frame T) : (rest p).IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff _).2 ⟨?_, ?_⟩
    · exact hpos.isSymmetric.restrict_invariant (complementary_invariant hpos.isSymmetric p)
    · exact fun x => (ContinuousLinearMap.isPositive_iff T).1 hpos |>.2 x
  have hrest_inj (p : Frame T) : Function.Injective (rest p) := by
    intro x y heq
    exact Subtype.ext (hinj (congrArg Subtype.val heq))
  have hrest_eigen (p : Frame T) :
      ∃ x : p.usedᗮ, ‖x‖ = 1 ∧ rest p x = ‖rest p‖ • x := by
    let := complement_nontrivial hE p
    have hc : IsCompactOperator (rest p) :=
      hcomp.restrict' (complementary_invariant hpos.isSymmetric p)
    exact maximal_eigenvector hc (hrest_pos p) (hrest_inj p)
  choose pick hpn hpe using hrest_eigen
  have he (p : Frame T) : T (pick p : E) = ‖rest p‖ • (pick p : E) :=
    congrArg Subtype.val (hpe p)
  let init : Frame T := ⟨⊥, inferInstance, by simp⟩
  let s : ℕ → Frame T := Nat.rec init fun _ p => p.extend (pick p) (he p)
  let v (n : ℕ) : E := pick (s n)
  let m (n : ℕ) : ℝ := ‖rest (s n)‖
  have hstep (n : ℕ) : (s (n+1)).used = (s n).used ⊔ ℝ ∙ v n := rfl
  have hsmono : Monotone fun n => (s n).used :=
    monotone_nat_of_le_succ (fun n => by rw [hstep]; exact le_sup_left)
  have hins (n : ℕ) : v n ∈ (s (n+1)).used := by
    rw [hstep]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hn (n : ℕ) : ‖v n‖ = 1 := hpn _
  have hev (n : ℕ) : T (v n) = m n • v n := he _
  have hb (n : ℕ) (x : E) (hx : x ∈ (s n).usedᗮ) : ‖T x‖ ≤ m n * ‖x‖ :=
    (rest (s n)).le_opNorm ⟨x, hx⟩
  have hmpos (n : ℕ) : 0 < m n := by
    by_contra! h
    have hzero : m n = 0 := le_antisymm h (norm_nonneg (rest (s n)))
    have hTzero : T (v n) = 0 := by rw [hev, hzero, zero_smul]
    have hz : v n = 0 := hinj (hTzero.trans (map_zero T).symm)
    have hn' := hn n
    simp [hz] at hn'
  have hmmono : Antitone m := by
    intro n k hnk
    have h := hb n (v k) (Submodule.orthogonal_le (hsmono hnk) (pick (s k)).property)
    rwa [hev, norm_smul, Real.norm_of_nonneg (hmpos k).le, hn, mul_one, mul_one] at h
  have ho (i j : ℕ) (hij : i ≠ j) : inner ℝ (v i) (v j) = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Submodule.inner_right_of_mem_orthogonal
        (hsmono (Nat.succ_le_of_lt h) (hins i)) (pick (s j)).property
    · exact Submodule.inner_left_of_mem_orthogonal
        (hsmono (Nat.succ_le_of_lt h) (hins j)) (pick (s i)).property
  refine ⟨m, v, hmmono, hmpos, hev, ?_, ?_⟩
  · intro j k
    by_cases h : j = k
    · subst k
      simp [hn]
    · simp [h, ho _ _ h]
  · intro f g hfg
    by_contra hnfg
    let x := f-g
    have hxo (n : ℕ) : x ∈ (s n).usedᗮ := by
      induction n with
      | zero => change x ∈ (⊥ : Submodule ℝ E)ᗮ; simp
      | succ n ih =>
        rw [hstep, ← Submodule.inf_orthogonal, Submodule.mem_inf,
          Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact ⟨ih, by dsimp [x]; rw [inner_sub_left, hfg, sub_self]⟩
    have hx : x ≠ 0 := sub_ne_zero.mpr hnfg
    have hTx : T x ≠ 0 := fun h => hx (hinj (by simpa using h))
    have hr : 0 < ‖T x‖ / ‖x‖ :=
      div_pos (norm_pos_iff.mpr hTx) (norm_pos_iff.mpr hx)
    exact not_uniform_eigenvalue_lower_bound hcomp hn ho hev hr
      (fun n => (div_le_iff₀ (norm_pos_iff.mpr hx)).2 (hb n x (hxo n)))

end Abstract

private def supported : Submodule ℝ U where
  carrier := {f | ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
    exact hx
  add_mem' {f g} hf hg := by
    change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → (f+g) x = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfx hgx hxi
    rw [hx]
    change f x + g x = 0
    rw [hfx hxi, hgx hxi, add_zero]
  smul_mem' c f hf := by
    change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → (c • f) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx hxi
    rw [hx]
    change c * f x = 0
    rw [hfx hxi, mul_zero]

private theorem isClosed_supported : IsClosed (supported : Set U) := by
  apply IsSeqClosed.isClosed
  intro w f hw hf
  obtain ⟨a, _, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hw' : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n, x ∉ interval → w n x = 0 :=
    ae_all_iff.2 fun n => hw n
  filter_upwards [ha, hw'] with x hx hz hxi
  have he : (fun n => w (a n) x) = fun _ => 0 := funext fun n => hz _ hxi
  rw [he] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

private instance supported_complete : CompleteSpace supported := isClosed_supported.completeSpace_coe

private noncomputable def cut (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem cut_pos (n : ℕ) : 0 < cut n := by unfold cut; positivity

private theorem cut_lt_one (n : ℕ) : cut n < 1 := by
  unfold cut
  exact (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem cut_anti : StrictAnti cut := by
  intro i j h
  unfold cut
  exact one_div_lt_one_div_of_lt (by positivity)
    (by linarith only [show (i : ℝ) < (j : ℝ) by exact_mod_cast h])

private noncomputable def band (n : ℕ) : Set ℝ := Ioc (cut (n+1)) (cut n)

private theorem band_le (n : ℕ) : band n ⊆ interval := by
  intro x hx
  change cut (n+1) < x ∧ x ≤ cut n at hx
  exact ⟨(by linarith [cut_pos (n+1), hx.1]), hx.2.trans_lt (cut_lt_one n)⟩

private theorem band_disjoint : Pairwise (fun i j => Disjoint (band i) (band j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (Ioc_disjoint_Ioc_of_le (cut_anti.antitone (Nat.succ_le_of_lt h))).symm
  · exact Ioc_disjoint_Ioc_of_le (cut_anti.antitone (Nat.succ_le_of_lt h))

private theorem band_meas (n : ℕ) : MeasurableSet (band n) := measurableSet_Ioc

private theorem band_finite (n : ℕ) : volume (band n) ≠ ∞ := by
  rw [band, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private noncomputable def bandVector (n : ℕ) : supported := by
  refine ⟨indicatorConstLp 2 (band_meas n) (band_finite n) 1, ?_⟩
  have hae : ∀ᵐ x : ℝ ∂volume,
      x ∉ band n → indicatorConstLp 2 (band_meas n) (band_finite n) (1 : ℝ) x = 0 :=
    indicatorConstLp_coeFn_notMem
  filter_upwards [hae] with x hx hxi
  exact hx fun hn => hxi (band_le n hn)

private theorem bandVector_norm_pos (n : ℕ) : 0 < ‖bandVector n‖ := by
  have h : inner ℝ (bandVector n : U) (bandVector n : U) =
      (volume : Measure ℝ).real (band n ∩ band n) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (band_meas n) (band_meas n)
      (band_finite n) (band_finite n)
  rw [real_inner_self_eq_norm_sq, inter_self, Measure.real, band, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (cut_anti (Nat.lt_succ_self n)).le)] at h
  have hpos : 0 < cut n-cut (n+1) := sub_pos.mpr (cut_anti (Nat.lt_succ_self n))
  change 0 < ‖(bandVector n : U)‖
  by_contra! h'
  rw [le_antisymm h' (norm_nonneg _), zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  linarith

private theorem bandVector_orthog {i j : ℕ} (hij : i ≠ j) :
    inner ℝ (bandVector i) (bandVector j) = 0 := by
  change inner ℝ (bandVector i : U) (bandVector j : U) = 0
  rw [show inner ℝ (bandVector i : U) (bandVector j : U) =
      (volume : Measure ℝ).real (band i ∩ band j) from
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (band_meas i) (band_meas j)
      (band_finite i) (band_finite j)]
  simp [(band_disjoint hij).inter_eq]

private theorem supported_infinite : ¬ FiniteDimensional ℝ supported := by
  intro h
  let : FiniteDimensional ℝ supported := h
  let v (n : ℕ) : supported := ‖bandVector n‖⁻¹ • bandVector n
  have ho : Orthonormal ℝ v := by
    constructor
    · intro n
      simp only [v, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖bandVector n‖⁻¹)]
      exact inv_mul_cancel₀ (bandVector_norm_pos n).ne'
    · intro i j hij
      change inner ℝ (‖bandVector i‖⁻¹ • (bandVector i : U))
        (‖bandVector j‖⁻¹ • (bandVector j : U)) = 0
      have hz : inner ℝ (bandVector i : U) (bandVector j : U) = 0 := bandVector_orthog hij
      rw [real_inner_smul_left, real_inner_smul_right, hz, mul_zero, mul_zero]
  exact (Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (M := supported) v) ho.linearIndependent


private theorem lifted_basis (K : U →L[ℝ] U)
    (hpos : K.IsPositive) (hcomp : IsCompactOperator K)
    (hs : ∀ f : U, K f ∈ supported)
    (hker : ∀ f : U, K f = 0 → ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interval → f x = 0) :
    ∃ (m : ℕ → ℝ) (v : ℕ → U), Antitone m ∧ (∀ j, 0 < m j) ∧
      (∀ j, K (v j) = m j • v j) ∧ (∀ j, v j ∈ supported) ∧
      (∀ j k, inner ℝ (v j) (v k) = if j = k then 1 else 0) ∧
      (∀ f g : U, f ∈ supported → g ∈ supported →
        (∀ j, inner ℝ f (v j) = inner ℝ g (v j)) → f = g) := by
  let T : supported →L[ℝ] supported := K.restrict (fun x _ => hs x)
  have hc : IsCompactOperator T := hcomp.restrict' (fun x _ => hs x)
  have hp : T.IsPositive :=
    (ContinuousLinearMap.isPositive_iff _).2
      ⟨hpos.isSymmetric.restrict_invariant (fun x _ => hs x),
        fun x => (ContinuousLinearMap.isPositive_iff K).1 hpos |>.2 x⟩
  have hi : Function.Injective T := by
    intro f g h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hz : K ((f : U) - (g : U)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have hOut : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → ((f : U) - (g : U)) x = 0 :=
      supported.sub_mem f.2 g.2
    exact Lp.ext (by
      filter_upwards [hker _ hz, hOut, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hx' hzero
      rw [hzero]
      by_cases hxi : x ∈ interval
      · exact hx hxi
      · exact hx' hxi)
  obtain ⟨m, v, hmono, hm, he, ho, hsep⟩ := ordered_basis T hc hp hi supported_infinite
  refine ⟨m, fun n => v n, hmono, hm, fun n => congrArg Subtype.val (he n),
    fun n => (v n).2, ho, ?_⟩
  intro f g hf hg h
  have hs' : (⟨f, hf⟩ : supported) = ⟨g, hg⟩ :=
    hsep ⟨f, hf⟩ ⟨g, hg⟩ h
  exact congrArg Subtype.val hs'

end OrderedSpectrum

private theorem domain_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsFormDomain f) :
    IsFormDomain (c • f) := by
  refine ⟨hf.1.const_mul c, ?_, ?_⟩
  · filter_upwards [hf.2.1] with x hx hi
    simp [hx hi]
  · convert hf.2.2.const_mul (c ^ 2) using 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, mul_div_assoc]

private theorem pair_invariance {a b c d : ℝ → ℝ}
    (h₁ : a =ᵐ[volume] b) (h₂ : c =ᵐ[volume] d) :
    (∫ x in interval, a x * c x) = ∫ x in interval, b x * d x :=
  integral_congr_ae (ae_restrict_of_ae (h₁.mul h₂))

end OMA.MO433746WeakBasis

open OMA.MO433746WeakBasis OMA.S_mo_433746 in
theorem OMA.solution : OMA.R_mo_433746_R1_H2_R1.H1 := by
  classical
  let K := weakInverse
  have hspec := weakInverse_spec
  obtain ⟨m, v, hmon, hm, hv, hsup, hortho, hsep⟩ :=
    lifted_basis K weakInverse_positive (inverse_isCompact K hspec)
      (fun f => (hspec f).1.2.1) (kernel_exterior K hspec)
  have hinv (j : ℕ) : (m j)⁻¹ • K (v j) = v j := by
    rw [hv j, smul_smul, inv_mul_cancel₀ (hm j).ne', one_smul]
  have hform (j : ℕ) : IsFormDomain (v j) := by
    have hae := Lp.coeFn_smul (m j)⁻¹ (K (v j))
    rw [hinv j] at hae
    exact (isFormDomain_congr hae.symm).1 (domain_smul (m j)⁻¹ (hspec (v j)).1)
  refine ⟨fun j => (m j)⁻¹, fun j => v j, ?_, fun j => inv_pos.mpr (hm j), ?_, ?_, ?_⟩
  · intro j k hjk
    exact inv_anti₀ (hm k) (hmon hjk)
  · intro j
    exact (weakEigenfunction_iff (v j) (hform j) _).2 (hinv j)
  · intro j k
    exact (inner_eq_setIntegral (v j) (v k) (hsup k)).symm.trans (hortho j k)
  · intro f g hf hg hfg
    let F := hf.1.toLp f
    let G := hg.1.toLp g
    have hF : IsFormDomain F := (isFormDomain_congr hf.1.coeFn_toLp.symm).1 hf
    have hG : IsFormDomain G := (isFormDomain_congr hg.1.coeFn_toLp.symm).1 hg
    have h : F = G := hsep F G hF.2.1 hG.2.1 (fun j => by
      rw [inner_eq_setIntegral F (v j) (hsup j), inner_eq_setIntegral G (v j) (hsup j),
        pair_invariance hf.1.coeFn_toLp Filter.EventuallyEq.rfl,
        pair_invariance hg.1.coeFn_toLp Filter.EventuallyEq.rfl, hfg j])
    have hfa : (F : ℝ → ℝ) =ᵐ[volume] f := hf.1.coeFn_toLp
    rw [h] at hfa
    exact hfa.symm.trans hg.1.coeFn_toLp
