import OMAStatements.S_mo_231033

/- Crux. For every complex nonunital C⋆-algebra A and every norm-one positive
functional φ on A extreme in the real state space, for every vector v in
the Hilbert completion of A with inner product (a,b) ↦ φ(a⋆ b), there exists
a : A whose canonical image in this completion is v. -/

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open ContinuousLinearMap Set Filter Topology
open UniformSpace
open OMA.S_mo_231033

noncomputable section

namespace OMA.Mo231033

variable {A : Type*} [NonUnitalCStarAlgebra A]

local instance : PartialOrder A := CStarAlgebra.spectralOrder A
local instance : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A

private def positive (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ φ.toLinearMap fun a ha => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact hφ.2 b

private theorem preGNS_bound (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) (a : A) :
    ‖(positive φ hφ).toPreGNS a‖ ≤ ‖a‖ := by
  let f := positive φ hφ
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have he := congrArg Complex.re (f.preGNS_norm_sq (f.toPreGNS a))
  change ((Complex.ofReal ‖f.toPreGNS a‖) ^ 2).re = (φ (star a * a)).re at he
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
  rw [he]
  exact (Complex.re_le_norm _).trans (by
    simpa [hφ.1, CStarRing.norm_star_mul_self, pow_two] using φ.le_opNorm (star a * a))

private def gnsMap (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) :
    A →L[ℂ] (positive φ hφ).GNS := by
  let f := positive φ hφ
  let L : A →ₗ[ℂ] f.GNS :=
    { toFun := fun a => (f.toPreGNS a : f.GNS)
      map_add' := by intro a b; rw [f.toPreGNS.map_add, Completion.coe_add]
      map_smul' := by intro c a; rw [f.toPreGNS.map_smul, Completion.coe_smul]; rfl }
  refine L.mkContinuous 1 fun a => ?_
  change ‖(f.toPreGNS a : f.GNS)‖ ≤ 1 * ‖a‖
  rw [Completion.norm_coe, one_mul]
  exact preGNS_bound φ hφ a

private theorem gnsMap_apply (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) (a : A) :
    gnsMap φ hφ a = ((positive φ hφ).toPreGNS a : (positive φ hφ).GNS) := rfl

private theorem gnsMap_inner (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) (a b : A) :
    ⟪gnsMap φ hφ a, gnsMap φ hφ b⟫_ℂ = φ (star a * b) := by
  rw [gnsMap_apply, gnsMap_apply, Completion.inner_coe]
  rfl

private theorem gnsMap_dense (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) :
    DenseRange (gnsMap φ hφ) := by
  intro v
  refine closure_mono ?_ (Completion.denseRange_coe (α := (positive φ hφ).PreGNS) v)
  rintro _ ⟨a, rfl⟩
  exact ⟨(positive φ hφ).ofPreGNS a, by rw [gnsMap_apply, PositiveLinearMap.toPreGNS_ofPreGNS]⟩

private theorem gnsMap_bound (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) (a : A) :
    ‖gnsMap φ hφ a‖ ≤ ‖a‖ := by
  rw [gnsMap_apply, Completion.norm_coe]
  exact preGNS_bound φ hφ a

private theorem gns_mul (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) (a b : A) :
    (positive φ hφ).gnsNonUnitalStarAlgHom a (gnsMap φ hφ b) = gnsMap φ hφ (a * b) := by
  rw [gnsMap_apply, gnsMap_apply, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
  rfl

private theorem gns_cyclic (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace) :
    ∃ ξ : (positive φ hφ).GNS, ‖ξ‖ = 1 ∧
      (∀ a, ⟪ξ, gnsMap φ hφ a⟫_ℂ = φ a) ∧
      ∀ a, (positive φ hφ).gnsNonUnitalStarAlgHom a ξ = gnsMap φ hφ a := by
  let f := positive φ hφ
  let T := gnsMap φ hφ
  let π := f.gnsNonUnitalStarAlgHom
  have he := CStarAlgebra.increasingApproximateUnit (A := A)
  have hb (a : A) : ‖φ a‖ ≤ ‖T a‖ := by
    apply le_of_tendsto (φ.continuous.continuousAt.norm.tendsto.comp (he.tendsto_mul_right a))
    filter_upwards [he.eventually_norm, he.eventually_isSelfAdjoint] with b hb hb'
    change ‖φ (b * a)‖ ≤ ‖T a‖
    rw [← hb'.star_eq, ← gnsMap_inner]
    exact (norm_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right ((gnsMap_bound φ hφ b).trans hb) (norm_nonneg (T a)))
  let p : f.PreGNS →L[ℂ] ℂ :=
    (φ.toLinearMap.comp f.ofPreGNS.toLinearMap).mkContinuous 1 fun v => by
      simpa [T, gnsMap_apply, f, Completion.norm_coe] using hb (f.ofPreGNS v)
  let ξ := (InnerProductSpace.toDual ℂ f.GNS).symm p.fromCompletion
  have hξ (a : A) : ⟪ξ, T a⟫_ℂ = φ a := by
    rw [InnerProductSpace.toDual_symm_apply, gnsMap_apply, fromCompletion_apply_coe]
    rfl
  have hd : DenseRange T := gnsMap_dense φ hφ
  have hξ' : ‖ξ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have hb' (v : f.GNS) : ‖⟪ξ, v⟫_ℂ‖ ≤ ‖v‖ := by
        apply hd.induction_on v (p := fun w => ‖⟪ξ, w⟫_ℂ‖ ≤ ‖w‖) (isClosed_le (by fun_prop) continuous_norm)
        intro a
        rw [hξ]
        exact hb a
      have hh := hb' ξ
      rw [inner_self_eq_norm_sq_to_K] at hh
      simp only [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hh
      nlinarith [norm_nonneg ξ]
    · rw [← hφ.1]
      exact opNorm_le_bound φ (norm_nonneg _) fun a =>
        calc
          ‖φ a‖ = ‖⟪ξ, T a⟫_ℂ‖ := by rw [hξ]
          _ ≤ ‖ξ‖ * ‖T a‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ‖ * ‖a‖ := mul_le_mul_of_nonneg_left (gnsMap_bound φ hφ a) (norm_nonneg _)
  refine ⟨ξ, hξ', hξ, fun a => ?_⟩
  change π a ξ = T a
  apply ext_inner_right ℂ
  intro v
  apply hd.induction_on v (p := fun w => ⟪π a ξ, w⟫_ℂ = ⟪T a, w⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop))
  intro b
  have hs : star (π a) = π (star a) := (map_star π a).symm
  rw [← (π a).adjoint_inner_right, ← star_eq_adjoint, hs, gns_mul, hξ, gnsMap_inner]


section Representation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def orbit (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (v : H) : A →L[ℂ] H := by
  let L : A →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := π, map_add' := map_add π, map_smul' := map_smul π }
  exact (L.mkContinuous 1 fun a => by
    change ‖π a‖ ≤ 1 * ‖a‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le π a).flip v

private theorem orbit_apply (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (v : H) (a : A) :
    orbit π v a = π a v := rfl

private theorem rep_approx (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbit π ξ)) (v : H) :
    Tendsto (fun a => π a v) (CStarAlgebra.approximateUnit A) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hd v) (ε / 3) (by positivity)
  rw [dist_eq_norm, orbit_apply] at ha
  have he := CStarAlgebra.increasingApproximateUnit (A := A)
  have ht := (orbit π ξ).continuous.continuousAt.tendsto.comp (he.tendsto_mul_right a)
  filter_upwards [he.eventually_norm, (Metric.tendsto_nhds.mp ht) (ε / 3) (by positivity)] with b hb ht
  change dist (orbit π ξ (b * a)) (orbit π ξ a) < ε / 3 at ht
  simp only [orbit_apply, map_mul, mul_apply_eq_comp, comp_apply, dist_eq_norm] at ht
  rw [dist_eq_norm]
  have h₁ : ‖π b (v - π a ξ)‖ ≤ ‖v - π a ξ‖ :=
    ((π b).le_opNorm _).trans (by
      simpa using mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le π b).trans hb) (norm_nonneg (v - π a ξ)))
  calc
    ‖π b v - v‖ = ‖π b (v - π a ξ) + (π b (π a ξ) - π a ξ) - (v - π a ξ)‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖π b (v - π a ξ)‖ + ‖π b (π a ξ) - π a ξ‖ + ‖v - π a ξ‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

private def vectorCoeff (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (v : H) : StrongDual ℂ A :=
  (innerSL ℂ v).comp (orbit π v)

private theorem vectorCoeff_apply (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (v : H) (a : A) :
    vectorCoeff π v a = ⟪v, π a v⟫_ℂ := rfl

private theorem vectorCoeff_pos (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (v : H) (a : A) :
    0 ≤ vectorCoeff π v (star a * a) := by
  rw [vectorCoeff_apply, map_mul, map_star, mul_apply_eq_comp, star_eq_adjoint,
    adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K]
  calc
    0 ≤ Complex.ofReal (‖π a v‖ ^ 2) := Complex.zero_le_real.mpr (sq_nonneg _)
    _ = _ := Complex.ofReal_pow _ _

private theorem vectorCoeff_norm (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbit π ξ)) (v : H) : ‖vectorCoeff π v‖ = ‖v‖ ^ 2 := by
  refine le_antisymm (opNorm_le_bound _ (sq_nonneg _) fun a => ?_) ?_
  · rw [vectorCoeff_apply]
    calc
      _ ≤ ‖v‖ * ‖π a v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ ^ 2 * ‖a‖ := by
        have h := ((π a).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg v))
        rw [pow_two, mul_right_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · have ht := (innerSL ℂ v).continuous.continuousAt.norm.tendsto.comp (rep_approx π ξ hd v)
    have h := le_of_tendsto ht ((CStarAlgebra.increasingApproximateUnit (A := A)).eventually_norm.mono
      fun a ha => by
        change ‖vectorCoeff π v a‖ ≤ ‖vectorCoeff π v‖
        exact ((vectorCoeff π v).le_opNorm a).trans (by
          simpa using mul_le_mul_of_nonneg_left ha (norm_nonneg (vectorCoeff π v))))
    simpa [inner_self_eq_norm_sq_to_K, RCLike.norm_ofReal] using h

private theorem vectorCoeff_decompose (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    {D : H →L[ℂ] H} (hD : 0 ≤ D) (hc : ∀ a, Commute (π a) D) (a : A) :
    vectorCoeff π (CFC.sqrt D ξ) a = ⟪ξ, D (π a ξ)⟫_ℂ := by
  have hS : ∀ a, Commute (π a) (CFC.sqrt D) := fun a =>
    ((hc a).symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hsa : star (CFC.sqrt D) = CFC.sqrt D := (CFC.sqrt_nonneg D).star_eq
  rw [vectorCoeff_apply, show π a (CFC.sqrt D ξ) = CFC.sqrt D (π a ξ) from
    DFunLike.congr_fun (hS a).eq ξ]
  rw [← adjoint_inner_right, ← star_eq_adjoint, hsa]
  change ⟪ξ, (CFC.sqrt D * CFC.sqrt D) (π a ξ)⟫_ℂ = _
  rw [CFC.sqrt_mul_sqrt_self D hD]

-- A positive contraction in the commutant splits the vector state into two positive functionals.
private theorem pure_positive_commutant (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbit π ξ))
    (hφ : vectorCoeff π ξ ∈ (stateSpace (A := A)).extremePoints ℝ)
    (D : H →L[ℂ] H) (hD : 0 ≤ D) (hD' : D ≤ 1)
    (hc : ∀ a, Commute (π a) D) :
    ∃ r : ℂ, D = r • (1 : H →L[ℂ] H) := by
  let u := CFC.sqrt D ξ
  let v := CFC.sqrt (1 - D) ξ
  let F := vectorCoeff π u
  let G := vectorCoeff π v
  let φ := vectorCoeff π ξ
  have hc' (a : A) : Commute (π a) (1 - D) := (Commute.one_right _).sub_right (hc a)
  have hF (a : A) : F a = ⟪ξ, D (π a ξ)⟫_ℂ := vectorCoeff_decompose π ξ hD hc a
  have hG (a : A) : G a = ⟪ξ, (1 - D) (π a ξ)⟫_ℂ :=
    vectorCoeff_decompose π ξ (sub_nonneg.mpr hD') hc' a
  have hsum : F + G = φ := by
    ext a
    change F a + G a = φ a
    rw [hF, hG, ← inner_add_right, ← add_apply, add_sub_cancel, vectorCoeff_apply]
    rfl
  have hn : ‖F‖ + ‖G‖ = 1 := by
    rw [vectorCoeff_norm π ξ hd, vectorCoeff_norm π ξ hd]
    have hh (D : H →L[ℂ] H) (hD : 0 ≤ D) :
        ‖CFC.sqrt D ξ‖ ^ 2 = (⟪ξ, D ξ⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right,
        ← star_eq_adjoint, (CFC.sqrt_nonneg D).star_eq]
      change (⟪ξ, (CFC.sqrt D * CFC.sqrt D) ξ⟫_ℂ).re = _
      rw [CFC.sqrt_mul_sqrt_self D hD]
    change ‖CFC.sqrt D ξ‖ ^ 2 + ‖CFC.sqrt (1 - D) ξ‖ ^ 2 = 1
    rw [hh D hD, hh (1 - D) (sub_nonneg.mpr hD'), ← Complex.add_re, ← inner_add_right,
      ← add_apply, add_sub_cancel]
    have hnorm : ‖ξ‖ = 1 := by
      have hn := hφ.1.1
      rw [vectorCoeff_norm π ξ hd] at hn
      nlinarith [norm_nonneg ξ]
    exact (congrArg Complex.re (inner_self_eq_one_of_norm_eq_one hnorm) : _ = _)
  have hscalar : ∃ t : ℝ, F = t • φ := by
    by_cases hF₀ : F = 0
    · exact ⟨0, hF₀.trans (zero_smul ℝ φ).symm⟩
    by_cases hG₀ : G = 0
    · exact ⟨1, by rw [hG₀, add_zero] at hsum; simpa using hsum⟩
    let t := ‖F‖
    let s := ‖G‖
    have ht : 0 < t := norm_pos_iff.mpr hF₀
    have hs : 0 < s := norm_pos_iff.mpr hG₀
    have mem (w : H) (h : vectorCoeff π w ≠ 0) :
        (‖vectorCoeff π w‖⁻¹ : ℝ) • vectorCoeff π w ∈ stateSpace := by
      have hh := norm_pos_iff.mpr h
      constructor
      · simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), hh.ne']
      · intro a
        change 0 ≤ (‖vectorCoeff π w‖⁻¹ : ℝ) • vectorCoeff π w (star a * a)
        exact smul_nonneg (by positivity) (vectorCoeff_pos π w a)
    have hseg : φ ∈ openSegment ℝ (t⁻¹ • F) (s⁻¹ • G) := by
      refine ⟨t, s, ht, hs, hn, ?_⟩
      simpa [smul_smul, mul_inv_cancel₀ ht.ne', mul_inv_cancel₀ hs.ne'] using hsum
    have h := hφ.2 (mem u hF₀) (mem v hG₀) hseg
    refine ⟨t, ?_⟩
    change t⁻¹ • F = φ at h
    simpa [smul_smul, mul_inv_cancel₀ ht.ne'] using congrArg (fun f : StrongDual ℂ A => t • f) h
  obtain ⟨r, hr⟩ := hscalar
  have hξ : D ξ = (r : ℂ) • ξ := by
    apply ext_inner_right ℂ
    intro w
    apply hd.induction_on w (p := fun w => ⟪D ξ, w⟫_ℂ = ⟪(r : ℂ) • ξ, w⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop))
    intro a
    rw [orbit_apply, inner_smul_left,
      show (starRingEnd ℂ) (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]
    have hstar : D.adjoint = D := hD.star_eq
    rw [show ⟪D ξ, π a ξ⟫_ℂ = F a from by
      rw [hF, ← D.adjoint_inner_left (π a ξ) ξ, hstar]]
    exact DFunLike.congr_fun hr a
  refine ⟨r, ?_⟩
  ext w
  apply hd.induction_on w (p := fun w => D w = ((r : ℂ) • (1 : H →L[ℂ] H)) w)
    (isClosed_eq D.continuous (((r : ℂ) • (1 : H →L[ℂ] H)).continuous))
  intro a
  change D (orbit π ξ a) = (r : ℂ) • orbit π ξ a
  rw [orbit_apply, show D (π a ξ) = π a (D ξ) from
    DFunLike.congr_fun (hc a).eq.symm ξ, hξ, map_smul]

private theorem pure_commutant (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbit π ξ))
    (hφ : vectorCoeff π ξ ∈ (stateSpace (A := A)).extremePoints ℝ)
    (D : H →L[ℂ] H) (hc : ∀ a, Commute (π a) D) :
    ∃ r : ℂ, D = r • (1 : H →L[ℂ] H) := by
  let L := H →L[ℂ] H
  let S : Submodule ℂ L := Submodule.span ℂ {1}
  have hp (D : L) (hD : 0 ≤ D) (hc : ∀ a, Commute (π a) D) : D ∈ S := by
    let c : ℝ := ‖D‖ + 1
    have hc₀ : 0 < c := by dsimp [c]; positivity
    let E : L := c⁻¹ • D
    have hE : 0 ≤ E := smul_nonneg (inv_nonneg.mpr hc₀.le) hD
    have hE' : E ≤ 1 := by
      apply (CStarAlgebra.norm_le_one_iff_of_nonneg E hE).mp
      rw [show E = c⁻¹ • D from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₀.le)]
      rw [inv_mul_le_iff₀ hc₀, mul_one]
      dsimp [c]
      linarith
    obtain ⟨r, hr⟩ := pure_positive_commutant π ξ hd hφ E hE hE'
      fun a => (hc a).smul_right _
    have hm : E ∈ S := Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩
    have he : D = c • E := (smul_inv_smul₀ hc₀.ne' D).symm
    rw [he]
    exact S.smul_mem (c : ℂ) hm
  have hs (D : L) (hD : IsSelfAdjoint D) (hc : ∀ a, Commute (π a) D) : D ∈ S := by
    rw [← CFC.posPart_sub_negPart D hD]
    apply S.sub_mem
    · exact hp _ (CFC.posPart_nonneg _) fun a => ((hc a).symm.cfcₙ_real _).symm
    · exact hp _ (CFC.negPart_nonneg _) fun a => ((hc a).symm.cfcₙ_real _).symm
  have hstar (a : A) : Commute (π a) (star D) := by
    simpa only [← map_star π, star_star] using (hc (star a)).star_star
  have hm : D ∈ S := by
    rw [← realPart_add_I_smul_imaginaryPart D]
    apply S.add_mem
    · apply hs _ (realPart D).property
      intro a
      rw [realPart_apply_coe]
      exact ((hc a).add_right (hstar a)).smul_right _
    · apply S.smul_mem
      apply hs _ (imaginaryPart D).property
      intro a
      rw [imaginaryPart_apply_coe]
      exact (((hc a).sub_right (hstar a)).smul_right _).smul_right _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨r, hr.symm⟩

private def diagonal (S : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((S.comp (WithLp.fstL 2 ℂ H H)).prod (S.comp (WithLp.sndL 2 ℂ H H)))

private theorem diagonal_apply (S : H →L[ℂ] H) (v : WithLp 2 (H × H)) :
    diagonal S v = WithLp.toLp 2 (S v.ofLp.1, S v.ofLp.2) := rfl

-- The projection onto the closed orbit of a pair has scalar entries in its operator matrix.
private theorem two_vector (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbit π ξ))
    (hφ : vectorCoeff π ξ ∈ (stateSpace (A := A)).extremePoints ℝ)
    (u v : H) (S : H →L[ℂ] H) :
    (S u, S v) ∈ closure (range (fun a : A => (π a u, π a v))) := by
  let V := WithLp 2 (H × H)
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let L : A →L[ℂ] V := e.symm.toContinuousLinearMap.comp ((orbit π u).prod (orbit π v))
  let K := L.range.topologicalClosure
  have hK : IsClosed (K : Set V) := L.range.isClosed_topologicalClosure
  letI : CompleteSpace K := hK.isComplete.completeSpace_coe
  let P := K.starProjection
  have hL (a : A) : L a = WithLp.toLp 2 (π a u, π a v) := rfl
  have hleft (a : A) (w : V) (hw : w ∈ K) : diagonal (π a) w ∈ K := by
    refine map_mem_closure (diagonal (π a)).continuous hw ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨a * b, ?_⟩
    change L (a * b) = diagonal (π a) (L b)
    rw [hL, hL, diagonal_apply, map_mul]
    rfl
  have horth (a : A) (w : V) (hw : w ∈ Kᗮ) : diagonal (π a) w ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro z hz
    have hz' := hw (diagonal (π (star a)) z) (hleft (star a) z hz)
    rw [diagonal_apply, WithLp.prod_inner_apply, map_star, star_eq_adjoint] at hz'
    rw [WithLp.prod_inner_apply, diagonal_apply]
    change ⟪z.ofLp.1, π a w.ofLp.1⟫_ℂ + ⟪z.ofLp.2, π a w.ofLp.2⟫_ℂ = 0
    simpa only [adjoint_inner_left] using hz'
  have hP (a : A) (w : V) :
      P (diagonal (π a) w) = diagonal (π a) (P w) := by
    apply K.eq_starProjection_of_mem_orthogonal
    · exact hleft a _ (K.starProjection_apply_mem w)
    · rw [← map_sub]
      exact horth a _ (K.sub_starProjection_mem_orthogonal w)
  let i₁ : H →L[ℂ] V := e.symm.toContinuousLinearMap.comp (inl ℂ H H)
  let i₂ : H →L[ℂ] V := e.symm.toContinuousLinearMap.comp (inr ℂ H H)
  let p₁ := WithLp.fstL 2 ℂ H H
  let p₂ := WithLp.sndL 2 ℂ H H
  have hi₁ (T : H →L[ℂ] H) (z : H) : diagonal T (i₁ z) = i₁ (T z) := by
    change WithLp.toLp 2 (T z, T 0) = WithLp.toLp 2 (T z, 0)
    rw [map_zero]
  have hi₂ (T : H →L[ℂ] H) (z : H) : diagonal T (i₂ z) = i₂ (T z) := by
    change WithLp.toLp 2 (T 0, T z) = WithLp.toLp 2 (0, T z)
    rw [map_zero]
  have hblock (p : V →L[ℂ] H) (i : H →L[ℂ] V)
      (hp : ∀ (T : H →L[ℂ] H) (z : V), p (diagonal T z) = T (p z))
      (hi : ∀ (T : H →L[ℂ] H) (z : H), diagonal T (i z) = i (T z)) :
      ∀ z, p (P (i (S z))) = S (p (P (i z))) := by
    let B := p.comp (P.comp i)
    obtain ⟨c, hc⟩ := pure_commutant π ξ hd hφ B fun a => by
      change π a * B = B * π a
      ext z
      change π a (p (P (i z))) = p (P (i (π a z)))
      rw [← hp, ← hP, hi]
    intro z
    change B (S z) = S (B z)
    rw [hc]
    change c • S z = S (c • z)
    rw [map_smul]
  have hp₁ : ∀ (T : H →L[ℂ] H) (z : V), p₁ (diagonal T z) = T (p₁ z) := fun _ _ => rfl
  have hp₂ : ∀ (T : H →L[ℂ] H) (z : V), p₂ (diagonal T z) = T (p₂ z) := fun _ _ => rfl
  have hdecomp (z : V) : i₁ (p₁ z) + i₂ (p₂ z) = z := by
    apply WithLp.ofLp_injective
    change (z.ofLp.1 + 0, 0 + z.ofLp.2) = z.ofLp
    simp only [add_zero, zero_add]
  have hcomm (z : V) : P (diagonal S z) = diagonal S (P z) := by
    rw [← hdecomp z, map_add, hi₁, hi₂, map_add, map_add, map_add]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change p₁ (P (i₁ (S (p₁ z)))) + p₁ (P (i₂ (S (p₂ z)))) =
        p₁ (diagonal S (P (i₁ (p₁ z)))) + p₁ (diagonal S (P (i₂ (p₂ z))))
      rw [hblock p₁ i₁ hp₁ hi₁, hblock p₁ i₂ hp₁ hi₂, hp₁, hp₁]
    · change p₂ (P (i₁ (S (p₁ z)))) + p₂ (P (i₂ (S (p₂ z)))) =
        p₂ (diagonal S (P (i₁ (p₁ z)))) + p₂ (diagonal S (P (i₂ (p₂ z))))
      rw [hblock p₂ i₁ hp₂ hi₁, hblock p₂ i₂ hp₂ hi₂, hp₂, hp₂]
  let z : V := WithLp.toLp 2 (u, v)
  have hz : z ∈ K := by
    have ht := e.symm.continuous.continuousAt.tendsto.comp
      ((rep_approx π ξ hd u).prodMk_nhds (rep_approx π ξ hd v))
    apply hK.mem_of_tendsto ht
    exact Filter.Eventually.of_forall fun a =>
      L.range.le_topologicalClosure ⟨a, rfl⟩
  have hz' : diagonal S z ∈ K := by
    rw [← Submodule.starProjection_eq_self_iff (K := K), show K.starProjection = P from rfl, hcomm]
    exact congrArg (diagonal S) ((Submodule.starProjection_eq_self_iff (K := K)).mpr hz)
  change e (diagonal S z) ∈ _
  refine map_mem_closure (s := range L) e.continuous hz' ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨a, rfl⟩

-- Real orthogonality converts the adjoint constraint into a two-vector approximation.
private theorem strong_star_pair (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbit π ξ))
    (hφ : vectorCoeff π ξ ∈ (stateSpace (A := A)).extremePoints ℝ)
    (η : H) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    (η, ξ) ∈ closure (range fun a : A => (π a ξ, π (star a) η)) := by
  let V := WithLp 2 (H × H)
  letI : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let L : A →L[ℝ] V := e.symm.toContinuousLinearMap.comp
    (((orbit π ξ).restrictScalars ℝ).prod
      (((orbit π η).restrictScalars ℝ).comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap))
  have hL (a : A) : L a = WithLp.toLp 2 (π a ξ, π (star a) η) := rfl
  let z : V := WithLp.toLp 2 (η, ξ)
  have hz : z ∈ L.range.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    have hzero (a : A) : (⟪w.ofLp.1, π a ξ⟫_ℂ).re + (⟪η, π a w.ofLp.2⟫_ℂ).re = 0 := by
      have hh := (Submodule.mem_orthogonal' _ _).mp hw (L a) ⟨a, rfl⟩
      change RCLike.re ⟪w, L a⟫_ℂ = 0 at hh
      rw [hL, WithLp.prod_inner_apply] at hh
      change (⟪w.ofLp.1, π a ξ⟫_ℂ + ⟪w.ofLp.2, π (star a) η⟫_ℂ).re = 0 at hh
      rw [Complex.add_re, map_star, star_eq_adjoint, adjoint_inner_right] at hh
      rw [← show (⟪π a w.ofLp.2, η⟫_ℂ).re = (⟪η, π a w.ofLp.2⟫_ℂ).re from
        inner_re_symm (𝕜 := ℂ) _ _]
      exact hh
    let S := InnerProductSpace.rankOne ℂ η ξ
    have hS₁ : S ξ = η := by simp [S, hξ]
    have hS₂ : S.adjoint η = ξ := by simp [S, hη]
    have hpair := two_vector π ξ hd hφ ξ w.ofLp.2 S
    have hclosed : IsClosed {p : H × H | (⟪w.ofLp.1, p.1⟫_ℂ).re + (⟪η, p.2⟫_ℂ).re = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have hh := closure_minimal (s := range fun a : A => (π a ξ, π a w.ofLp.2))
      (by rintro _ ⟨a, rfl⟩; exact hzero a) hclosed hpair
    change (⟪w.ofLp.1, S ξ⟫_ℂ).re + (⟪η, S w.ofLp.2⟫_ℂ).re = 0 at hh
    rw [hS₁, ← adjoint_inner_left, hS₂] at hh
    change (⟪w.ofLp.1, η⟫_ℂ + ⟪w.ofLp.2, ξ⟫_ℂ).re = 0
    rw [Complex.add_re, show (⟪w.ofLp.2, ξ⟫_ℂ).re = (⟪ξ, w.ofLp.2⟫_ℂ).re from
      inner_re_symm (𝕜 := ℂ) _ _]
    exact hh
  change e z ∈ _
  refine map_mem_closure (s := range L) e.continuous hz ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨a, rfl⟩

-- The rational cutoff a(1 + a⋆a)⁻¹ preserves control of the two approximation errors.
private theorem compress (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) (ξ η : H) :
    ∃ b : A, ‖b‖ ≤ 1 ∧
      ‖2 • π b ξ - η‖ ≤ ‖π a ξ - η‖ + ‖π (star a) η - ξ‖ := by
  let U := Unitization ℂ A
  let x : U := a
  let D : U := 1 + star x * x
  let E : U := 1 + x * star x
  have hD : 1 ≤ D := le_add_of_nonneg_right (star_mul_self_nonneg _)
  have hE : 1 ≤ E := le_add_of_nonneg_right (mul_star_self_nonneg _)
  have huD : IsUnit D := CStarAlgebra.isUnit_of_le 1 hD
  have huE : IsUnit E := CStarAlgebra.isUnit_of_le 1 hE
  let r : U := ↑huD.unit⁻¹
  let s : U := ↑huE.unit⁻¹
  have hrD : r * D = 1 := huD.val_inv_mul
  have hDr : D * r = 1 := huD.mul_val_inv
  have hsE : s * E = 1 := huE.val_inv_mul
  have hr₀ : 0 ≤ r := CFC.inv_nonneg_of_nonneg huD.unit (zero_le_one.trans hD)
  have hr₁ : r ≤ 1 := CStarAlgebra.inv_le_one (a := huD.unit) hD
  have hs₀ : 0 ≤ s := CFC.inv_nonneg_of_nonneg huE.unit (zero_le_one.trans hE)
  have hs₁ : s ≤ 1 := CStarAlgebra.inv_le_one (a := huE.unit) hE
  have hx : x * r = s * x := by
    have heq : E * x = x * D := by dsimp [E, D]; noncomm_ring
    calc
      x * r = (s * E) * x * r := by rw [hsE, one_mul]
      _ = s * (E * x) * r := by rw [mul_assoc s E]
      _ = s * x := by rw [heq, mul_assoc, mul_assoc, hDr, mul_one]
  have hstar : star (x * r) * (x * r) = r - r * r := by
    rw [star_mul, hr₀.star_eq]
    calc
      r * star x * (x * r) = r * (star x * x) * r := by simp only [mul_assoc]
      _ = r * (D - 1) * r := by simp [D]
      _ = r - r * r := by rw [mul_sub, hrD, mul_one, sub_mul, one_mul]
  have hb₁ : ‖x * r‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self]
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr
    rw [hstar]
    exact (sub_le_self _ (by simpa only [hr₀.star_eq] using star_mul_self_nonneg r)).trans hr₁
  have hb₂ : 1 - (x * r) * star x = s := by
    rw [hx, mul_assoc]
    have heq : s + s * (x * star x) = 1 := by
      simpa only [E, mul_add, mul_one] using hsE
    rw [← heq]
    abel
  let b : A := (x * r).snd
  have hb : (b : U) = x * r := by
    apply Unitization.ext
    · change (b : Unitization ℂ A).fst = (x * r).fst
      rw [Unitization.fst_inr, Unitization.fst_mul, show x.fst = 0 from rfl, zero_mul]
    · rfl
  refine ⟨b, ?_, ?_⟩
  · rw [← Unitization.norm_inr (𝕜 := ℂ), hb]
    exact hb₁
  let ρ := Unitization.starLift π
  have hρ (c : A) : ρ (c : U) = π c := by
    rw [← Unitization.starLift_symm_apply_apply ρ c]
    exact DFunLike.congr_fun (Unitization.starLift.symm_apply_apply π) c
  have hba : π b = ρ s * π a := by
    rw [← hρ b, hb, hx, map_mul, show ρ x = π a from hρ a]
  have hbη : π b * π (star a) = 1 - ρ s := by
    have h := congrArg ρ hb₂
    change ρ (1 - (x * r) * star x) = ρ s at h
    rw [map_sub, map_one, map_mul, ← hb, hρ, ← Unitization.inr_star, hρ] at h
    rw [← h]
    abel
  have heq : 2 • π b ξ - η =
      π b (ξ - π (star a) η) + ρ s (π a ξ - η) := by
    have h₁ := DFunLike.congr_fun hba ξ
    have h₂ := DFunLike.congr_fun hbη η
    change π b ξ = ρ s (π a ξ) at h₁
    change π b (π (star a) η) = η - ρ s η at h₂
    rw [map_sub, map_sub, ← h₁, h₂, two_nsmul]
    abel
  have hbNorm : ‖π b‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le π b).trans
    (by rw [← Unitization.norm_inr (𝕜 := ℂ), hb]; exact hb₁)
  have hsNorm : ‖ρ s‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le ρ.toNonUnitalStarAlgHom s).trans
      ((CStarAlgebra.norm_le_one_iff_of_nonneg s hs₀).mpr hs₁)
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖π b (ξ - π (star a) η)‖ ≤ ‖ξ - π (star a) η‖ :=
    ((π b).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hbNorm (norm_nonneg _))
  have h₂ : ‖ρ s (π a ξ - η)‖ ≤ ‖π a ξ - η‖ :=
    ((ρ s).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hsNorm (norm_nonneg _))
  rw [norm_sub_rev] at h₁
  linarith

-- The successive corrections have geometrically decreasing norms and a telescoping image.
private theorem surjective_of_correction (T : A →L[ℂ] H)
    (h : ∀ y, ∃ a, ‖a‖ ≤ 2 * ‖y‖ ∧ ‖y - T a‖ ≤ (1 / 2) * ‖y‖) :
    Function.Surjective T := by
  choose g hg using h
  let r y := y - T (g y)
  intro y
  have hr (n : ℕ) : ‖r^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hg _).2.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let u n := g (r^[n] y)
  have hu (n : ℕ) : ‖u n‖ ≤ (1 / 2) ^ n * (2 * ‖y‖) := by
    refine (hg _).1.trans ?_
    calc
      2 * ‖r^[n] y‖ ≤ 2 * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hr n
      _ = _ := by ring
  have hsu : Summable u :=
    (Summable.of_nonneg_of_le (fun n => norm_nonneg (u n)) hu
      (Summable.mul_right _ summable_geometric_two)).of_norm
  refine ⟨tsum u, ?_⟩
  have hsum (n : ℕ) : T (∑ i ∈ Finset.range n, u i) = y - r^[n] y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply']
      change y - r^[n] y + T (g (r^[n] y)) = y - (r^[n] y - T (g (r^[n] y)))
      abel
  have hlim : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T (tsum u))) :=
    (T.continuous.tendsto (tsum u)).comp hsu.hasSum.tendsto_sum_nat
  rw [show (fun n => T (∑ i ∈ Finset.range n, u i)) = (fun n => y - r^[n] y) from
    funext hsum] at hlim
  have hr₀ : Tendsto (fun n => r^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hr ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
  simpa only [sub_zero] using tendsto_nhds_unique hlim (tendsto_const_nhds.sub hr₀)

private theorem orbit_surjective (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hd : DenseRange (orbit π ξ))
    (hφ : vectorCoeff π ξ ∈ (stateSpace (A := A)).extremePoints ℝ)
    (hξ : ‖ξ‖ = 1) : Function.Surjective (orbit π ξ) := by
  apply surjective_of_correction
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simp⟩
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let c : ℂ := ‖y‖
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hny.ne'
  let η := c⁻¹ • y
  have hη : ‖η‖ = 1 := by
    simp [η, c, norm_smul, abs_of_pos hny, hny.ne']
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
    Metric.mem_closure_iff.mp (strong_star_pair π ξ hd hφ η hξ hη) (1 / 4) (by norm_num)
  have ha' : ‖π a ξ - η‖ < 1 / 4 ∧ ‖π (star a) η - ξ‖ < 1 / 4 := by
    change dist (η, ξ) (π a ξ, π (star a) η) < 1 / 4 at ha
    rw [dist_comm (η, ξ), Prod.dist_eq, max_lt_iff] at ha
    simpa only [dist_eq_norm] using ha
  obtain ⟨b, hb, hb'⟩ := compress π a ξ η
  have hres : ‖2 • π b ξ - η‖ ≤ 1 / 2 := by linarith [ha'.1, ha'.2]
  refine ⟨c • (2 • b), ?_, ?_⟩
  · rw [norm_smul, show ‖c‖ = ‖y‖ by simp [c], two_nsmul]
    have hh := norm_add_le b b
    nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg y), norm_nonneg y]
  · have he : y = c • η := (smul_inv_smul₀ hc y).symm
    rw [map_smul, map_nsmul, orbit_apply]
    nth_rw 1 [he]
    rw [← smul_sub, norm_smul, norm_sub_rev, show ‖c‖ = ‖y‖ by simp [c]]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hres (norm_nonneg y)

end Representation

private theorem gnsMap_surjective (φ : StrongDual ℂ A)
    (hφ : φ ∈ (stateSpace (A := A)).extremePoints ℝ) :
    Function.Surjective (gnsMap φ hφ.1) := by
  obtain ⟨ξ, hξ, hinner, hcyclic⟩ := gns_cyclic φ hφ.1
  let π := (positive φ hφ.1).gnsNonUnitalStarAlgHom
  have horbit : orbit π ξ = gnsMap φ hφ.1 := by
    ext a
    exact hcyclic a
  have hstate : vectorCoeff π ξ = φ := by
    ext a
    rw [vectorCoeff_apply, show π a ξ = gnsMap φ hφ.1 a from hcyclic a, hinner]
  rw [← horbit]
  apply orbit_surjective π ξ _ _ hξ
  · rw [horbit]
    exact gnsMap_dense φ hφ.1
  · rwa [hstate]
section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def coeff (T : A →L[ℂ] H) (v : H) : StrongDual ℂ A :=
  (innerSL ℂ v).comp T

private def liftVec (T : A →L[ℂ] H) (x : Bidual A) : H :=
  (InnerProductSpace.toDual ℂ H).symm <|
    ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).comp
      ((x.comp ((compL ℂ A H ℂ).flip T)).comp (innerSL ℂ))

private theorem liftVec_inner (T : A →L[ℂ] H) (x : Bidual A) (v : H) :
    ⟪v, liftVec T x⟫_ℂ = x (coeff T v) := by
  rw [← inner_conj_symm]
  rw [liftVec, InnerProductSpace.toDual_symm_apply]
  change star (star (x (coeff T v))) = _
  exact star_star _

private theorem arens_norm (φ : StrongDual ℂ A) (hφ : φ ∈ stateSpace)
    (x : Bidual A) :
    bidualMul (bidualStar x) x φ = (‖liftVec (gnsMap φ hφ) x‖ ^ 2 : ℝ) := by
  let T := gnsMap φ hφ
  let g : StrongDual ℂ A := ((compL ℂ A (StrongDual ℂ A) ℂ x).comp
    (((compL ℂ A A ℂ).flip.comp (mul ℂ A)).flip)) φ
  change star (x (dualStar g)) = _
  have hg (a : A) : g a = ⟪T (star a), liftVec T x⟫_ℂ := by
    rw [liftVec_inner]
    apply congrArg x
    ext b
    change φ (a * b) = ⟪T (star a), T b⟫_ℂ
    rw [gnsMap_inner, star_star]
  have hg' : dualStar g = coeff T (liftVec T x) := by
    ext a
    change star (g (star a)) = ⟪liftVec T x, T a⟫_ℂ
    rw [hg, star_star]
    exact inner_conj_symm _ _
  rw [hg', ← liftVec_inner]
  rw [show star ⟪liftVec T x, liftVec T x⟫_ℂ = _ from inner_conj_symm _ _,
    inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

private theorem factor_coeff (T : A →L[ℂ] H) (hT : Function.Surjective T)
    (f : StrongDual ℂ A) (hf : ∀ a, T a = 0 → f a = 0) :
    ∃ v, f = coeff T v := by
  let g : H →ₗ[ℂ] ℂ := (T.ker.liftQ f.toLinearMap hf).comp
    (T.toLinearMap.quotKerEquivOfSurjective hT).symm.toLinearMap
  have hg (a : A) : g (T a) = f a := by
    change (T.ker.liftQ f.toLinearMap hf) ((T.toLinearMap.quotKerEquivOfSurjective hT).symm
      (T.toLinearMap a)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  have hgc : Continuous g :=
    (T.isQuotientMap hT).continuous_iff.mpr (show Continuous (g ∘ T) by
      convert f.continuous using 1
      exact funext hg)
  let F : StrongDual ℂ H := ⟨g, hgc⟩
  refine ⟨(InnerProductSpace.toDual ℂ H).symm F, ?_⟩
  ext a
  change f a = ⟪(InnerProductSpace.toDual ℂ H).symm F, T a⟫_ℂ
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hg a).symm

set_option maxHeartbeats 800000 in
private theorem weakClosure_ker (T : A →L[ℂ] H) (hT : Function.Surjective T)
    (x : Bidual A) :
    liftVec T x = 0 ↔ x ∈ weakStarClosure
      (NormedSpace.inclusionInDoubleDual ℂ A '' (T.ker : Set A)) := by
  let W := WeakDual ℂ (StrongDual ℂ A)
  letI : IsScalarTower ℝ ℂ W := inferInstanceAs (IsScalarTower ℝ ℂ (Bidual A))
  letI : LocallyConvexSpace ℝ W := (WeakDual.withSeminorms ℂ (StrongDual ℂ A)).toLocallyConvexSpace
  let J : A →ₗ[ℂ] W := (StrongDual.toWeakDual (𝕜 := ℂ)).toLinearMap.comp
    (NormedSpace.inclusionInDoubleDual ℂ A).toLinearMap
  let P : Submodule ℂ W := T.ker.map J
  let Q := P.topologicalClosure
  change liftVec T x = 0 ↔ (x : W) ∈ (Q : Set W)
  constructor
  · intro hx
    by_contra hn
    have hconv : Convex ℝ (Q : Set W) := (Q.restrictScalars ℝ).convex
    obtain ⟨p, r, hr, hp⟩ := RCLike.geometric_hahn_banach_closed_point
      (𝕜 := ℂ) hconv P.isClosed_topologicalClosure hn
    let B := topDualPairing ℂ (StrongDual ℂ A)
    let p' : StrongDual ℂ (WeakBilin B) := p
    obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (𝕜 := ℂ) (E := Bidual A)
      (F := StrongDual ℂ A) B p'
    have hf' (y : W) : p y = y f := by
      have hy := DFunLike.congr_fun hf (show WeakBilin B from y)
      exact hy.symm
    have hz (y : W) (hy : y ∈ Q) : p y = 0 := by
      by_contra hne
      let c : ℂ := ((r + 1 : ℝ) : ℂ) / p y
      have hc := hr (c • y) (Q.smul_mem c hy)
      change (p (c • y)).re < r at hc
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, Complex.ofReal_re] at hc
      linarith
    obtain ⟨v, rfl⟩ := factor_coeff T hT f fun a ha => by
      rw [← show p (J a) = f a from hf' (J a)]
      exact hz (J a) (Submodule.le_topologicalClosure _ ⟨a, ha, rfl⟩)
    have he : x (coeff T v) = 0 := by rw [← liftVec_inner, hx, inner_zero_right]
    change (p (x : W)).re > r at hp
    have hx' : p (x : W) = 0 := (hf' (x : W)).trans he
    rw [hx', Complex.zero_re] at hp
    have hr0 := hr 0 Q.zero_mem
    simp at hr0
    exact (not_lt_of_ge hr0.le) hp
  · intro hx
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [liftVec_inner]
    let f := coeff T (liftVec T x)
    have hclosed : IsClosed { y : W | y f = 0 } :=
      isClosed_eq (WeakDual.eval_continuous f) continuous_const
    apply closure_minimal (s := (P : Set W)) _ hclosed hx
    rintro _ ⟨a, ha, rfl⟩
    change ⟪liftVec T x, T a⟫_ℂ = 0
    change T a = 0 at ha
    rw [ha, inner_zero_right]

end Hilbert

theorem solution_aux (φ : StrongDual ℂ A)
    (hφ : φ ∈ (stateSpace (A := A)).extremePoints ℝ) :
    {x : Bidual A | bidualMul (bidualStar x) x φ = 0} =
      weakStarClosure
        (NormedSpace.inclusionInDoubleDual ℂ A '' {a : A | φ (star a * a) = 0}) := by
  let T := gnsMap φ hφ.1
  have hk : (T.ker : Set A) = {a : A | φ (star a * a) = 0} := by
    ext a
    change T a = 0 ↔ φ (star a * a) = 0
    rw [← gnsMap_inner φ hφ.1, inner_self_eq_zero]
  rw [← hk]
  ext x
  change bidualMul (bidualStar x) x φ = 0 ↔ _
  rw [arens_norm]
  have he : (((‖liftVec T x‖ ^ 2 : ℝ) : ℂ) = 0) ↔ liftVec T x = 0 := by simp
  exact he.trans (weakClosure_ker T (gnsMap_surjective φ hφ) x)

end OMA.Mo231033


theorem OMA.solution : type_of% @OMA.S_mo_231033.main := by
  intro A hA φ hφ
  exact OMA.Mo231033.solution_aux φ hφ
