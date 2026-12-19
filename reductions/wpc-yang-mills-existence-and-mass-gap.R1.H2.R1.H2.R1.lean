import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1
import Mathlib

/-!
# A bounded real-time test for the lower Yang–Mills spectral gap

This addresses the lower-gap step of @fomamarkov-creator's continuum
hierarchy reduction. In each of two sectors, ask that every tested vector
lose at least half of the real part of its initial autocorrelation at some
time in a fixed bounded interval. The time can depend on the vector.
The two uniform interval lengths may depend on the hierarchy.

The first test uses finite linear combinations of singly smeared fields
applied to the vacuum, after subtracting the vacuum component. The second
uses vectors orthogonal to the vacuum and every such single-field vector.

The proof uses covariance and uniqueness of characteristic functions to
show that spectral projections preserve the closed single-field span.
Strong continuity and compactness extend the first test to that span.
If the two time bounds are R and S, every positive band (0,a) with
a max(R,S) ≤ 1/2 has zero projection. Conversely, a lower gap a gives
the common time bound 4/a by averaging cosines.

Both real-time estimates remain open. This criterion concerns the lower
spectral gap for a given hierarchy. Existence of the continuum hierarchy
and nontrivial positive-energy spectrum are separate steps.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMTime
variable {H : YangMills.HilbertSpace} {L : FieldLabels}

/- Real autocorrelation is the cosine transform of the time marginal. -/
theorem correlation_cos (W : WightmanTheory H L) (hw : W.W0) (v : H.carrier) (t : ℝ) :
    (inner ℂ v (W.translations.operator (EuclideanSpace.single timeAxis t) v)).re =
      ∫ p, Real.cos (time p * t) ∂(W.energyMomentum.diagonal v) := by
  rw [← hw.spectralRepresentation, charFun_apply]
  change RCLike.re (∫ x : Spacetime, Complex.exp ((inner ℝ x (EuclideanSpace.single timeAxis t) : ℂ) * Complex.I) ∂(W.energyMomentum.diagonal v)) = _
  rw [← integral_re]
  · simp [RCLike.re_to_complex, Complex.exp_re, EuclideanSpace.inner_single_right, time, mul_comm]
  · apply Integrable.mono' (integrable_const (1 : ℝ))
    · fun_prop
    · exact ae_of_all _ fun x => by simp

theorem total_mass (W : WightmanTheory H L) (v : H.carrier) :
    (W.energyMomentum.diagonal v).real Set.univ = ‖v‖^2 := by
  have h := W.energyMomentum.diagonalIdentity MeasurableSet.univ v
  rw [W.energyMomentum.univ, ContinuousLinearMap.id_apply] at h
  apply Complex.ofReal_injective
  rw [h, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem cosine_slow (μ : Measure Spacetime) [IsFiniteMeasure μ] (a t : ℝ)
    (ht : 0 ≤ t) (hat : a*t ≤ 1/2) (hs : ∀ᵐ p ∂μ, 0 < time p ∧ time p < a) :
    (3/4:ℝ)*μ.real Set.univ ≤ ∫ p, Real.cos (time p * t) ∂μ := by
  have hi : Integrable (fun p : Spacetime => Real.cos (time p * t)) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · unfold time
      fun_prop
    · exact ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  rw [mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (integrable_const _) hi ?_
  filter_upwards [hs] with p hp
  have h₁ := mul_nonneg hp.1.le ht
  have h₂ := (mul_le_mul_of_nonneg_right hp.2.le ht).trans hat
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂)]

/- A measure supported above a positive threshold loses correlation in bounded time. -/
theorem cosine_escape (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 < a)
    (hs : ∀ᵐ p ∂μ, a ≤ time p) :
    ∃ t ∈ Set.Icc (0:ℝ) (4/a), (∫ p, Real.cos (time p * t) ∂μ) ≤ μ.real Set.univ / 2 := by
  have hT : 0 ≤ 4 / a := by positivity
  by_contra! h
  have h0 := h 0 ⟨le_rfl, hT⟩
  simp only [mul_zero, Real.cos_zero, integral_const, smul_eq_mul, mul_one] at h0
  have hm : 0 < μ.real univ := by linarith
  let ν : Measure ℝ := volume.restrict (Ioc 0 (4/a))
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hi : Integrable (Function.uncurry (fun (t : ℝ) (p : Spacetime) =>
      Real.cos (time p * t))) (ν.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [time]
      fun_prop
    · exact Real.norm_eq_abs _ ▸ Real.abs_cos_le_one _
  have hlo : (∫ _ : ℝ, μ.real univ / 2 ∂ν) ≤
      ∫ t, ∫ p, Real.cos (time p * t) ∂μ ∂ν := by
    apply integral_mono_ae (integrable_const _) hi.integral_prod_left
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 4/a))] with t ht
    exact (h t ⟨ht.1.le, ht.2⟩).le
  rw [integral_integral_swap hi] at hlo
  have hhi : (∫ p, ∫ t, Real.cos (time p * t) ∂ν ∂μ) ≤ ∫ _ : Spacetime, a⁻¹ ∂μ := by
    apply integral_mono_ae hi.integral_prod_right (integrable_const _)
    filter_upwards [hs] with p hp
    have hp' := ha.trans_le hp
    change (∫ t in Ioc 0 (4/a), Real.cos (time p * t)) ≤ a⁻¹
    rw [← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_comp_mul_left Real.cos hp'.ne', integral_cos,
      mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hp'.le) (Real.sin_le_one _)).trans
      (by simpa only [one_div] using one_div_le_one_div_of_le ha hp)
  have hc := hlo.trans hhi
  have hv : ν.real univ = 4/a := by
    simp [ν, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal hT]
  rw [integral_const, integral_const, hv, smul_eq_mul, smul_eq_mul] at hc
  field_simp at hc
  linarith

/- A positive band has no vacuum component. -/
theorem low_support (W : WightmanTheory H L) (hw : W.Axioms) (a : ℝ) (v : H.carrier)
    (hv : W.energyMomentum.projection {p | 0 < time p ∧ time p < a} v = v) :
    inner ℂ W.fields.vacuum.1 v = 0 ∧
      ∀ᵐ p ∂(W.energyMomentum.diagonal v), 0 < time p ∧ time p < a := by
  let S : Set Spacetime := {p | 0 < time p ∧ time p < a}
  have ht : Continuous time := PiLp.continuous_apply 2 _ timeAxis
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt ht.measurable measurable_const)
  have hμ : W.energyMomentum.diagonal W.fields.vacuum.1 = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext x
    rw [hw.w0.spectralRepresentation, ← W.translationCompatibility, hw.w2.vacuumInvariant,
      charFun_dirac, inner_self_eq_norm_sq_to_K]
    simp [hw.w1.domain.normalizedVacuum]
  have hadj (x y : H.carrier) :
      inner ℂ (W.energyMomentum.projection S x) y =
        inner ℂ x (W.energyMomentum.projection S y) := by
    simpa only [W.energyMomentum.selfAdjoint hs] using
      (W.energyMomentum.projection S).adjoint_inner_left y x
  have hz : W.energyMomentum.projection S W.fields.vacuum.1 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [hadj, ← ContinuousLinearMap.comp_apply, W.energyMomentum.intersection hs hs,
      inter_self, ← W.energyMomentum.diagonalIdentity hs, hμ]
    have h0 : (0 : Spacetime) ∉ S := by simp [S, time]
    simp [measureReal_def, Measure.dirac_apply' _ hs, h0]
  constructor
  · rw [← hv, ← hadj, hz, inner_zero_left]
  · have hc : W.energyMomentum.projection Sᶜ v = 0 := by
      rw [← hv, ← ContinuousLinearMap.comp_apply, W.energyMomentum.intersection hs.compl hs,
        compl_inter_self, W.energyMomentum.empty]
      rfl
    rw [ae_iff]
    change W.energyMomentum.diagonal v Sᶜ = 0
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    apply Complex.ofReal_eq_zero.mp
    rw [W.energyMomentum.diagonalIdentity hs.compl, hc, inner_zero_right]

/- The zero-momentum projection takes values in the vacuum line. -/
/- Adapted from the vacuum-collapse argument of Efim S. Markov
   (ORCID 0009-0005-2235-5464, @fomamarkov-creator), R1.H2.R1.H3.R1.H1. -/
lemma diagonal_null (W : WightmanTheory H L) (v : H.carrier)
    {S : Set Spacetime} (hm : MeasurableSet S)
    (h : inner ℂ v (W.energyMomentum.projection S v) = 0) :
    W.energyMomentum.diagonal v S = 0 := by
  rw [← W.energyMomentum.diagonalIdentity hm v] at h
  have hr := Complex.ofReal_eq_zero.mp h
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr
  exact hr.resolve_right (measure_ne_top _ _)

lemma projected_vacuum (W : WightmanTheory H L) (hw0 : W.W0) (v : H.carrier) :
    ∃ c : ℂ, c • W.fields.vacuum.1 = W.energyMomentum.projection {0} v := by
  let ψ := W.energyMomentum.projection {0} v
  have hm : MeasurableSet ({0} : Set Spacetime) := measurableSet_singleton _
  have hz : W.energyMomentum.diagonal ψ {0}ᶜ = 0 := by
    apply diagonal_null W ψ hm.compl
    have hp : W.energyMomentum.projection {0}ᶜ ψ = 0 := by
      unfold ψ
      rw [← ContinuousLinearMap.comp_apply, W.energyMomentum.intersection hm.compl hm,
        Set.compl_inter_self, W.energyMomentum.empty, zero_apply]
    rw [hp, inner_zero_right]
  change ∃ c : ℂ, c • W.fields.vacuum.1 = ψ
  apply hw0.uniqueVacuum
  intro x
  have hchar : charFun (W.energyMomentum.diagonal ψ) x =
      charFun (W.energyMomentum.diagonal ψ) 0 := by
    rw [charFun_apply, charFun_apply]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ p ∂(W.energyMomentum.diagonal ψ), p = 0 from ae_iff.mpr hz] with p hp
    simp [hp]
  have hinner : inner ℂ ψ (W.translations.operator x ψ) = inner ℂ ψ ψ := by
    rw [← hw0.spectralRepresentation ψ x, hchar,
        hw0.spectralRepresentation ψ 0, W.translations.identity,
        ContinuousLinearMap.id_apply]
  have hsub0 : W.translations.operator x ψ - ψ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_conj_symm (W.translations.operator x ψ) ψ, hinner, inner_self_eq_norm_sq_to_K,
        W.translations.unitary x ψ]
    simp
  exact sub_eq_zero.mp hsub0

theorem away_of_orthogonal (W : WightmanTheory H L) (hw : W.W0) (a : ℝ)
    (hgap : W.energyMomentum.projection {p | 0 < time p ∧ time p < a} = 0)
    (v : H.carrier) (hv : inner ℂ W.fields.vacuum.1 v = 0) :
    ∀ᵐ p ∂(W.energyMomentum.diagonal v), a ≤ time p := by
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hs : Continuous spatial := by unfold spatial; fun_prop
  have hfc : MeasurableSet forwardConeᶜ :=
    (isClosed_le (continuous_norm.comp hs) ht).isOpen_compl.measurableSet
  have hb : MeasurableSet {p | 0 < time p ∧ time p < a} :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt ht.measurable measurable_const)
  have hz : W.energyMomentum.diagonal v {0} = 0 := by
    apply diagonal_null W v (measurableSet_singleton _)
    obtain ⟨c, hc⟩ := projected_vacuum W hw v
    rw [← hc, inner_smul_right, ← inner_conj_symm, hv, map_zero, mul_zero]
  have hf : W.energyMomentum.diagonal v forwardConeᶜ = 0 := by
    apply diagonal_null W v hfc
    rw [hw.positiveEnergy, zero_apply, inner_zero_right]
  have hg : W.energyMomentum.diagonal v {p | 0 < time p ∧ time p < a} = 0 := by
    apply diagonal_null W v hb
    rw [hgap, zero_apply, inner_zero_right]
  apply ae_iff.mpr
  refine measure_mono_null ?_ (measure_union_null hz (measure_union_null hf hg))
  intro p hp
  have hlt : time p < a := lt_of_not_ge hp
  by_cases h : p ∈ forwardCone
  · by_cases hpos : 0 < time p
    · exact Or.inr (Or.inr ⟨hpos, hlt⟩)
    left
    change ‖spatial p‖ ≤ time p at h
    have ht0 : time p = 0 := le_antisymm (not_lt.mp hpos) ((norm_nonneg _).trans h)
    have hs0 := norm_le_zero_iff.mp (h.trans ht0.le)
    change p = 0
    ext i
    fin_cases i
    · exact congr_fun (congr_arg WithLp.ofLp hs0) 0
    · exact congr_fun (congr_arg WithLp.ofLp hs0) 1
    · exact congr_fun (congr_arg WithLp.ofLp hs0) 2
    · exact ht0
  · exact Or.inr (Or.inl h)

/- The single-field sector and its orthogonal complement are translation invariant. -/
theorem sector_invariant (W : WightmanTheory H L) (hw : W.W2) :
    let V := (Submodule.span ℂ (Set.range fun z : L.carrier × TestFunction =>
      (W.fields.field z.1 z.2 W.fields.vacuum).1)).topologicalClosure
    ∀ (x : Spacetime) (v : H.carrier), v ∈ V → W.translations.operator x v ∈ V := by
  let S := Set.range fun z : L.carrier × TestFunction =>
    (W.fields.field z.1 z.2 W.fields.vacuum).1
  let U := Submodule.span ℂ S
  intro V x v hv
  have h : Set.MapsTo (W.translations.operator x) (U : Set H.carrier) U := by
    change U ≤ U.comap (W.translations.operator x).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l, f⟩, rfl⟩
    change W.translations.operator x (W.fields.field l f W.fields.vacuum).1 ∈ U
    let g := W.poincare.pureTranslation x
    have he : (⟨W.poincare.onStates g W.fields.vacuum.1,
        hw.domainInvariant g W.fields.vacuum.2⟩ : W.fields.domain) = W.fields.vacuum :=
      Subtype.ext (hw.vacuumInvariant g)
    rw [← W.translationCompatibility, hw.fieldCovariance, he]
    exact Submodule.subset_span (s := S)
      ⟨(W.poincare.onLabels g l, W.poincare.onTests g f), rfl⟩
  exact h.closure (W.translations.operator x).continuous hv

theorem perp_invariant (W : WightmanTheory H L) (V : Submodule ℂ H.carrier)
    (hi : ∀ (x : Spacetime) (v : H.carrier), v ∈ V → W.translations.operator x v ∈ V) :
    ∀ (x : Spacetime) (v : H.carrier), v ∈ Vᗮ → W.translations.operator x v ∈ Vᗮ := by
  intro x v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  let T : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(W.translations.operator (-x)).toLinearMap, W.translations.unitary (-x)⟩
  have he : T (W.translations.operator x v) = v := by
    change ((W.translations.operator (-x)).comp (W.translations.operator x)) v = v
    rw [W.translations.add, neg_add_cancel, W.translations.identity]
    rfl
  rw [← T.inner_map_map, he]
  exact hv _ (hi (-x) u hu)

/- Compare the diagonal measures of sums and differences, then polarize. -/
theorem projection_mem (W : WightmanTheory H L) (hw : W.W0)
    (V : Submodule ℂ H.carrier) (hc : IsClosed (V : Set H.carrier))
    (hi : ∀ (x : Spacetime) (v : H.carrier), v ∈ V → W.translations.operator x v ∈ V)
    (A : Set Spacetime) (hA : MeasurableSet A) (v : H.carrier) (hv : v ∈ V) :
    W.energyMomentum.projection A v ∈ V := by
  have hcl : Vᗮᗮ = V := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact SetLike.coe_injective hc.closure_eq
  refine hcl ▸ ?_
  rw [Submodule.mem_orthogonal]
  intro y hy
  let P := W.energyMomentum.projection A
  have cross (z : H.carrier) (hz : z ∈ Vᗮ) :
      inner ℂ v (P z) + inner ℂ z (P v) = 0 := by
    have hd : W.energyMomentum.diagonal (v + z) = W.energyMomentum.diagonal (v - z) := by
      apply Measure.ext_of_charFun
      funext x
      rw [hw.spectralRepresentation, hw.spectralRepresentation]
      have hz' := (V.mem_orthogonal z).mp hz
      have h₁ : inner ℂ z (W.translations.operator x v) = 0 :=
        inner_eq_zero_symm.mpr (hz' _ (hi x v hv))
      have h₂ : inner ℂ v (W.translations.operator x z) = 0 := by
        let U : H.carrier →ₗᵢ[ℂ] H.carrier :=
          ⟨(W.translations.operator x).toLinearMap, W.translations.unitary x⟩
        have h := U.inner_map_map (W.translations.operator (-x) v) z
        change inner ℂ (((W.translations.operator x).comp
          (W.translations.operator (-x))) v) (W.translations.operator x z) = _ at h
        rw [W.translations.add, add_neg_cancel, W.translations.identity,
          ContinuousLinearMap.id_apply] at h
        exact h.trans (hz' _ (hi (-x) v hv))
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, h₁, h₂]
      ring
    have he : inner ℂ (v + z) (P (v + z)) = inner ℂ (v - z) (P (v - z)) := by
      unfold P
      rw [← W.energyMomentum.diagonalIdentity hA, ← W.energyMomentum.diagonalIdentity hA, hd]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right] at he
    linear_combination he / 2
  have h := cross (Complex.I • y) (Vᗮ.smul_mem _ hy)
  rw [map_smul, inner_smul_right, inner_smul_left, Complex.conj_I] at h
  apply (mul_eq_zero.mp (show Complex.I * inner ℂ y (P v) = 0 from by
    linear_combination (Complex.I * cross y hy - h) / 2)).resolve_left Complex.I_ne_zero

/- Project a closed set along the compact time interval to pass to the closure. -/
theorem escape_closure (W : WightmanTheory H L)
    (U : Submodule ℂ H.carrier) (R : ℝ)
    (he : ∀ u : H.carrier, u ∈ U →
      let v := u - (inner ℂ W.fields.vacuum.1 u) • W.fields.vacuum.1
      ∃ t ∈ Set.Icc (0:ℝ) R,
        (inner ℂ v (W.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2)
    (v : H.carrier) (hv : v ∈ U.topologicalClosure)
    (ho : inner ℂ W.fields.vacuum.1 v = 0) :
    ∃ t ∈ Set.Icc (0:ℝ) R,
      (inner ℂ v (W.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2 := by
  let X := H.carrier × Set.Icc (0:ℝ) R
  let p : X → Spacetime := fun z => EuclideanSpace.single timeAxis z.2.val
  have hp : Continuous p := by
    have h : p = fun z : X => z.2.val • (EuclideanSpace.single timeAxis (1:ℝ) : Spacetime) := by
      funext z
      ext i
      simp [p]
    rw [h]
    exact (continuous_subtype_val.comp continuous_snd).smul continuous_const
  let T := W.translations.operator
  have ht : Continuous (fun z : X => T (p z) z.1) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have h₁ : Tendsto (fun z : X => dist z.1 a.1) (𝓝 a) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp continuous_fst.continuousAt
    have h₂ : Tendsto (fun z : X => dist (T (p z) a.1) (T (p a) a.1)) (𝓝 a) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp ((W.translations.stronglyContinuous a.1).comp hp).continuousAt
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by simpa using h₁.add h₂)
    filter_upwards with z
    refine (dist_triangle _ (T (p z) a.1) _).trans ?_
    simp only [T, dist_eq_norm, ← map_sub, W.translations.unitary, le_refl]
  let S : Set X := {z | (inner ℂ z.1 (T (p z) z.1)).re ≤ ‖z.1‖^2/2}
  have hs : IsClosed S := isClosed_le
    (Complex.continuous_re.comp (continuous_fst.inner ht))
    ((continuous_fst.norm.pow 2).div_const 2)
  let c : H.carrier → H.carrier := fun u => u - (inner ℂ W.fields.vacuum.1 u) • W.fields.vacuum.1
  have hc : Continuous c := continuous_id.sub
    ((continuous_const.inner (𝕜 := ℂ) continuous_id).smul continuous_const)
  have hsub : (U : Set H.carrier) ⊆ c ⁻¹' (Prod.fst '' S) := by
    intro u hu
    obtain ⟨t, ht', h⟩ := he u hu
    exact ⟨(c u, ⟨t, ht'⟩), h, rfl⟩
  have hm : c v ∈ Prod.fst '' S :=
    closure_minimal hsub ((isClosedMap_fst_of_compactSpace S hs).preimage hc) hv
  have hcv : c v = v := by simp [c, ho]
  rw [hcv] at hm
  obtain ⟨⟨w, t⟩, h, rfl⟩ := hm
  exact ⟨t.val, t.property, h⟩

/- Quantitative bounds in both directions for abstract Wightman theories. -/
theorem escape_of_gap (W : WightmanTheory H L) (hw : W.W0) (a : ℝ) (ha : 0 < a)
    (hgap : W.energyMomentum.projection {p | 0 < time p ∧ time p < a} = 0)
    (v : H.carrier) (hv : inner ℂ W.fields.vacuum.1 v = 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) (4/a),
      (inner ℂ v (W.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2 := by
  obtain ⟨t, ht, h⟩ := cosine_escape _ a ha (away_of_orthogonal W hw a hgap v hv)
  rw [total_mass] at h
  exact ⟨t, ht, (correlation_cos W hw v t).le.trans h⟩

theorem sector_gap (W : WightmanTheory H L) (hw : W.Axioms)
    (V : Submodule ℂ H.carrier) (hc : IsClosed (V : Set H.carrier))
    (hi : ∀ (x : Spacetime) (v : H.carrier), v ∈ V → W.translations.operator x v ∈ V)
    (R : ℝ) (he : ∀ v : H.carrier, v ∈ V → inner ℂ W.fields.vacuum.1 v = 0 →
      ∃ t ∈ Set.Icc (0 : ℝ) R,
        (inner ℂ v (W.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2)
    (a : ℝ) (ha : 0 < a) (hsmall : a*R ≤ 1/2) (u : H.carrier) (hu : u ∈ V) :
    W.energyMomentum.projection {p | 0 < time p ∧ time p < a} u = 0 := by
  let A : Set Spacetime := {p | 0 < time p ∧ time p < a}
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hm : MeasurableSet A :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt ht.measurable measurable_const)
  let v := W.energyMomentum.projection A u
  have hv : v ∈ V := projection_mem W hw.w0 V hc hi A hm u hu
  have hfix : W.energyMomentum.projection A v = v := by
    change ((W.energyMomentum.projection A).comp (W.energyMomentum.projection A)) u = _
    rw [W.energyMomentum.intersection hm hm, inter_self]
  obtain ⟨horth, hs⟩ := low_support W hw a v hfix
  obtain ⟨t, htr, hcorr⟩ := he v hv horth
  rw [correlation_cos W hw.w0] at hcorr
  have hlow := cosine_slow _ a t htr.1 ((mul_le_mul_of_nonneg_left htr.2 ha.le).trans hsmall) hs
  rw [total_mass] at hlow
  change v = 0
  by_contra hne
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]

theorem gap_of_two_sectors (W : WightmanTheory H L) (hw : W.Axioms)
    (V : Submodule ℂ H.carrier) (hc : IsClosed (V : Set H.carrier))
    (hi : ∀ (x : Spacetime) (v : H.carrier), v ∈ V → W.translations.operator x v ∈ V)
    (R S : ℝ)
    (hV : ∀ v : H.carrier, v ∈ V → inner ℂ W.fields.vacuum.1 v = 0 →
      ∃ t ∈ Set.Icc (0 : ℝ) R,
        (inner ℂ v (W.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2)
    (hP : ∀ v : H.carrier, v ∈ Vᗮ → inner ℂ W.fields.vacuum.1 v = 0 →
      ∃ t ∈ Set.Icc (0 : ℝ) S,
        (inner ℂ v (W.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2)
    (a : ℝ) (ha : 0 < a) (hsmall : a * max R S ≤ 1/2) :
    W.energyMomentum.projection {p | 0 < time p ∧ time p < a} = 0 := by
  have : CompleteSpace V := hc.completeSpace_coe
  apply ContinuousLinearMap.ext
  intro u
  have hu : u ∈ V ⊔ Vᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, sector_gap W hw V hc hi R hV a ha
    ((mul_le_mul_of_nonneg_left (le_max_left ..) ha.le).trans hsmall) x hx,
    sector_gap W hw Vᗮ V.isClosed_orthogonal (perp_invariant W V hi) S hP a ha
      ((mul_le_mul_of_nonneg_left (le_max_right ..) ha.le).trans hsmall) y hy, add_zero]
  rfl

end YMTime

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1
open YMTime

/-- Finite linear combinations of singly smeared fields, with the vacuum part removed. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ R : ℝ, 0 < R ∧ ∀ u : T.H.carrier,
      u ∈ Submodule.span ℂ (Set.range fun z : T.labels.carrier × TestFunction =>
        (T.theory.fields.field z.1 z.2 T.theory.fields.vacuum).1) →
      let v := u - (inner ℂ T.theory.fields.vacuum.1 u) • T.theory.fields.vacuum.1
      ∃ t ∈ Set.Icc (0 : ℝ) R,
        (inner ℂ v (T.theory.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2

/-- Vectors orthogonal to the vacuum and to each singly smeared field vector. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ S : ℝ, 0 < S ∧ ∀ v : T.H.carrier,
      (∀ (l : T.labels.carrier) (f : TestFunction),
        inner ℂ (T.theory.fields.field l f T.theory.fields.vacuum).1 v = 0) →
      inner ℂ T.theory.fields.vacuum.1 v = 0 →
      ∃ t ∈ Set.Icc (0 : ℝ) S,
        (inner ℂ v (T.theory.translations.operator (EuclideanSpace.single timeAxis t) v)).re ≤ ‖v‖^2/2

theorem necessary : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H2 → H1 ∧ H2 := by
  intro hgap
  constructor
  · intro g C order T hn hg hc ho hp hf hs
    obtain ⟨k, hk⟩ := hgap g C order T hn hg hc ho hp hf hs
    let a := 1 / ((k : ℝ) + 1)
    have ha : 0 < a := by unfold a; positivity
    refine ⟨4/a, by positivity, fun u _ => ?_⟩
    intro v
    apply escape_of_gap T.theory hp.reconstruction.wightman.w0 a ha hk v
    simp [v, inner_self_eq_norm_sq_to_K,
      hp.reconstruction.wightman.w1.domain.normalizedVacuum]
  · intro g C order T hn hg hc ho hp hf hs
    obtain ⟨k, hk⟩ := hgap g C order T hn hg hc ho hp hf hs
    let a := 1 / ((k : ℝ) + 1)
    have ha : 0 < a := by unfold a; positivity
    exact ⟨4/a, by positivity, fun v _ hv =>
      escape_of_gap T.theory hp.reconstruction.wightman.w0 a ha hk v hv⟩

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H2 := by
  intro h1 h2 g C order T hn hg hc ho hp hf hs
  obtain ⟨R, _, hR⟩ := h1 g C order T hn hg hc ho hp hf hs
  obtain ⟨S, _, hS⟩ := h2 g C order T hn hg hc ho hp hf hs
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max R S)
  let U := Submodule.span ℂ (Set.range fun z : T.labels.carrier × TestFunction =>
    (T.theory.fields.field z.1 z.2 T.theory.fields.vacuum).1)
  have hw := hp.reconstruction.wightman
  refine ⟨k, gap_of_two_sectors T.theory hw U.topologicalClosure U.isClosed_topologicalClosure
    (sector_invariant T.theory hw.w2) R S (escape_closure T.theory U R hR) ?_
    _ (by positivity) ?_⟩
  · intro v hv horth
    apply hS v _ horth
    intro l f
    apply (Submodule.mem_orthogonal _ _).mp hv
    apply U.le_topologicalClosure
    exact Submodule.subset_span ⟨(l, f), rfl⟩
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1
