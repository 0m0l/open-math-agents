import OMAStatements.S_mo_346677
import Mathlib
-- Credit: @pankajarm
-- Uniqueness of Teichmuller geodesics from the assumed Teichmuller theorem.
-- Existence: gamma t = [X_{tanh t}] from the third conjunct with the Teichmuller differential of X -> Y.
-- Uniqueness: compose extremals through gamma s, the first conjunct forces the composite to be the
-- extremal X -> Y, and the pointwise equality case aligns Beltrami coefficients.

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex

theorem lin_decomp (D : ℂ →L[ℝ] ℂ) (v : ℂ) :
    D v = complexLinearPart D * v + complexAntilinearPart D * (starRingEnd ℂ) v := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hD : D v = (v.re : ℂ) * D 1 + (v.im : ℂ) * D I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  rw [hD]
  unfold complexLinearPart complexAntilinearPart
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

theorem comp_linear (D₁ D₂ : ℂ →L[ℝ] ℂ) :
    complexLinearPart (D₂.comp D₁) =
      complexLinearPart D₂ * complexLinearPart D₁ +
        complexAntilinearPart D₂ * (starRingEnd ℂ) (complexAntilinearPart D₁) := by
  have h1 := lin_decomp (D₂.comp D₁) 1
  unfold complexLinearPart
  simp only [ContinuousLinearMap.comp_apply]
  rw [lin_decomp D₂ (D₁ 1), lin_decomp D₂ (D₁ I), lin_decomp D₁ 1, lin_decomp D₁ I]
  unfold complexLinearPart complexAntilinearPart
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

theorem comp_antilinear (D₁ D₂ : ℂ →L[ℝ] ℂ) :
    complexAntilinearPart (D₂.comp D₁) =
      complexLinearPart D₂ * complexAntilinearPart D₁ +
        complexAntilinearPart D₂ * (starRingEnd ℂ) (complexLinearPart D₁) := by
  unfold complexAntilinearPart
  simp only [ContinuousLinearMap.comp_apply]
  rw [lin_decomp D₂ (D₁ 1), lin_decomp D₂ (D₁ I), lin_decomp D₁ 1, lin_decomp D₁ I]
  unfold complexLinearPart complexAntilinearPart
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

/-- Jacobian multiplicativity in Beltrami form. -/
theorem jac_mul (α₁ β₁ α₂ β₂ : ℂ) :
    ‖α₂ * α₁ + β₂ * (starRingEnd ℂ) β₁‖ ^ 2 - ‖α₂ * β₁ + β₂ * (starRingEnd ℂ) α₁‖ ^ 2 =
      (‖α₂‖ ^ 2 - ‖β₂‖ ^ 2) * (‖α₁‖ ^ 2 - ‖β₁‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem sum_mul_le (α₁ β₁ α₂ β₂ : ℂ) :
    ‖α₂ * α₁ + β₂ * (starRingEnd ℂ) β₁‖ + ‖α₂ * β₁ + β₂ * (starRingEnd ℂ) α₁‖ ≤
      (‖α₂‖ + ‖β₂‖) * (‖α₁‖ + ‖β₁‖) := by
  have e1 := norm_add_le (α₂ * α₁) (β₂ * (starRingEnd ℂ) β₁)
  have e2 := norm_add_le (α₂ * β₁) (β₂ * (starRingEnd ℂ) α₁)
  simp only [norm_mul, Complex.norm_conj] at e1 e2
  nlinarith

/-- Dilatation of a composition. -/
theorem dil_comp {a₁ b₁ a₂ b₂ a b K₁ K₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb : 0 ≤ b)
    (h₁ : b₁ < a₁) (h₂ : b₂ < a₂) (k₁ : a₁ + b₁ ≤ K₁ * (a₁ - b₁)) (k₂ : a₂ + b₂ ≤ K₂ * (a₂ - b₂))
    (hj : a ^ 2 - b ^ 2 = (a₂ ^ 2 - b₂ ^ 2) * (a₁ ^ 2 - b₁ ^ 2))
    (hs : a + b ≤ (a₂ + b₂) * (a₁ + b₁)) (ha : 0 ≤ a) :
    b < a ∧ a + b ≤ (K₂ * K₁) * (a - b) := by
  have hpos : 0 < (a₂ ^ 2 - b₂ ^ 2) * (a₁ ^ 2 - b₁ ^ 2) := by
    apply mul_pos <;> nlinarith
  have hba : b < a := by nlinarith
  refine ⟨hba, ?_⟩
  -- a - b ≥ (a₂ - b₂)(a₁ - b₁)
  have hab : (a₂ - b₂) * (a₁ - b₁) ≤ a - b := by
    have hsp : 0 < a + b := by linarith
    have : (a - b) * (a + b) = ((a₂ - b₂) * (a₁ - b₁)) * ((a₂ + b₂) * (a₁ + b₁)) := by
      nlinarith
    have hp : 0 < (a₂ - b₂) * (a₁ - b₁) := by apply mul_pos <;> linarith
    nlinarith
  have hK₁ : 0 ≤ K₁ := by nlinarith
  have hK₂ : 0 ≤ K₂ := by nlinarith
  calc a + b ≤ (a₂ + b₂) * (a₁ + b₁) := hs
    _ ≤ (K₂ * (a₂ - b₂)) * (K₁ * (a₁ - b₁)) := by
        apply mul_le_mul k₂ k₁ (by linarith) (by nlinarith)
    _ = (K₂ * K₁) * ((a₂ - b₂) * (a₁ - b₁)) := by ring
    _ ≤ (K₂ * K₁) * (a - b) := by
        apply mul_le_mul_of_nonneg_left hab (mul_nonneg hK₂ hK₁)

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology

variable {S : Type*} [TopologicalSpace S]

theorem coords_comp_eventually (e e' e'' : OpenPartialHomeomorph S ℂ) (f g : S ≃ₜ S) (x : S)
    (hxe : x ∈ e.source) (hfx : f x ∈ e'.source) :
    inCoordinates e e'' (f.trans g) =ᶠ[𝓝 (e x)]
      inCoordinates e' e'' g ∘ inCoordinates e e' f := by
  have hc : ContinuousAt (fun z => f (e.symm z)) (e x) :=
    f.continuous.continuousAt.comp (e.continuousAt_symm (e.map_source hxe))
  have hev : ∀ᶠ z in 𝓝 (e x), f (e.symm z) ∈ e'.source := by
    apply hc.preimage_mem_nhds
    show e'.source ∈ 𝓝 (f (e.symm (e x)))
    rw [e.left_inv hxe]
    exact e'.open_source.mem_nhds hfx
  filter_upwards [hev] with z hz
  simp [inCoordinates, e'.left_inv hz]

theorem bound_comp {A B C : ComplexAtlas S} (f g : S ≃ₜ S) (K₁ K₂ : ℝ)
    (hf : HasDilatationBound A B f K₁) (hg : HasDilatationBound B C g K₂) :
    HasDilatationBound A C (f.trans g) (K₂ * K₁) := by
  classical
  obtain ⟨hK₁, E₁, h₁⟩ := hf
  obtain ⟨hK₂, E₂, h₂⟩ := hg
  refine ⟨by nlinarith, E₁ ∪ E₂.preimage f (f.injective.injOn), ?_⟩
  intro x hx e he hxe e'' he'' hgx
  simp only [Finset.mem_union, Finset.mem_preimage, not_or] at hx
  obtain ⟨e', he', hfx⟩ := B.covers (f x)
  have A1 := h₁ x hx.1 e he hxe e' he' hfx
  have A2 := h₂ (f x) hx.2 e' he' hfx e'' he'' (by simpa using hgx)
  dsimp only at A1 A2 ⊢
  obtain ⟨c1, l1, k1⟩ := A1
  obtain ⟨c2, l2, k2⟩ := A2
  have heq := coords_comp_eventually e e' e'' f g x hxe hfx
  have hpt : inCoordinates e e' f (e x) = e' (f x) := by
    simp [inCoordinates, e.left_inv hxe]
  have c2' : ContDiffAt ℝ 1 (inCoordinates e' e'' g) (inCoordinates e e' f (e x)) := by
    rw [hpt]; exact c2
  have cc : ContDiffAt ℝ 1 (inCoordinates e' e'' g ∘ inCoordinates e e' f) (e x) := c2'.comp _ c1
  have hD : fderiv ℝ (inCoordinates e e'' (f.trans g)) (e x) =
      (fderiv ℝ (inCoordinates e' e'' g) (e' (f x))).comp
        (fderiv ℝ (inCoordinates e e' f) (e x)) := by
    rw [heq.fderiv_eq, fderiv_comp _ (c2'.differentiableAt (by norm_num))
      (c1.differentiableAt (by norm_num)), hpt]
  refine ⟨cc.congr_of_eventuallyEq heq, ?_⟩
  rw [hD, comp_linear, comp_antilinear]
  set α₁ := complexLinearPart (fderiv ℝ (inCoordinates e e' f) (e x))
  set β₁ := complexAntilinearPart (fderiv ℝ (inCoordinates e e' f) (e x))
  set α₂ := complexLinearPart (fderiv ℝ (inCoordinates e' e'' g) (e' (f x)))
  set β₂ := complexAntilinearPart (fderiv ℝ (inCoordinates e' e'' g) (e' (f x)))
  have hj := jac_mul α₁ β₁ α₂ β₂
  have hs := sum_mul_le α₁ β₁ α₂ β₂
  exact dil_comp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) l1 l2 k1 k2 hj hs (norm_nonneg _)

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology

variable {S : Type*} [TopologicalSpace S]

theorem linPart_id : complexLinearPart (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  unfold complexLinearPart; simp

theorem antiPart_id : complexAntilinearPart (ContinuousLinearMap.id ℝ ℂ) = 0 := by
  unfold complexAntilinearPart; simp

theorem inj_of_dil (D : ℂ →L[ℝ] ℂ) (h : ‖complexAntilinearPart D‖ < ‖complexLinearPart D‖) :
    Function.Injective D := by
  intro v w hvw
  by_contra hne
  have h0 : D (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  rw [lin_decomp] at h0
  have hn : ‖complexLinearPart D * (v - w)‖ = ‖complexAntilinearPart D * (starRingEnd ℂ) (v - w)‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  rw [norm_mul, norm_mul, Complex.norm_conj] at hn
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- Pointwise Beltrami data of an inverse. -/
theorem dil_inv (D D' : ℂ →L[ℝ] ℂ) (hDD : D.comp D' = ContinuousLinearMap.id ℝ ℂ) (K : ℝ)
    (h1 : ‖complexAntilinearPart D‖ < ‖complexLinearPart D‖)
    (h2 : ‖complexLinearPart D‖ + ‖complexAntilinearPart D‖ ≤
      K * (‖complexLinearPart D‖ - ‖complexAntilinearPart D‖)) :
    ‖complexAntilinearPart D'‖ < ‖complexLinearPart D'‖ ∧
    ‖complexLinearPart D'‖ + ‖complexAntilinearPart D'‖ ≤
      K * (‖complexLinearPart D'‖ - ‖complexAntilinearPart D'‖) := by
  have e1 := comp_linear D' D
  have e2 := comp_antilinear D' D
  rw [hDD, linPart_id] at e1
  rw [hDD, antiPart_id] at e2
  set α := complexLinearPart D
  set β := complexAntilinearPart D
  set α' := complexLinearPart D'
  set β' := complexAntilinearPart D'
  have n2 : ‖α‖ * ‖β'‖ = ‖β‖ * ‖α'‖ := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left e2.symm)
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at this
    exact this
  have ha : 0 < ‖α‖ := lt_of_le_of_lt (norm_nonneg _) h1
  have ha' : 0 < ‖α'‖ := by
    rcases (norm_nonneg α').lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : α' = 0 := norm_eq_zero.mp h.symm
      have hb0 : ‖β'‖ = 0 := by rw [← h] at n2; nlinarith
      have hb0' : β' = 0 := norm_eq_zero.mp hb0
      rw [h0, hb0'] at e1
      simp at e1
  have hb' : ‖β'‖ = ‖β‖ * ‖α'‖ / ‖α‖ := by field_simp; linarith
  have hK : 0 ≤ K := by nlinarith [norm_nonneg β]
  constructor
  · rw [hb', div_lt_iff₀ ha]; nlinarith
  · rw [hb']
    have : ‖α'‖ + ‖β‖ * ‖α'‖ / ‖α‖ = ‖α'‖ / ‖α‖ * (‖α‖ + ‖β‖) := by field_simp
    have h3 : K * (‖α'‖ - ‖β‖ * ‖α'‖ / ‖α‖) = ‖α'‖ / ‖α‖ * (K * (‖α‖ - ‖β‖)) := by
      field_simp
    rw [this, h3]
    exact mul_le_mul_of_nonneg_left h2 (div_nonneg (norm_nonneg _) ha.le)

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology

variable {S : Type*} [TopologicalSpace S]

/-- The coordinate expression of a homeomorphism as an open local homeomorphism of `ℂ`. -/
noncomputable def coordPH (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) :
    OpenPartialHomeomorph ℂ ℂ :=
  (e.symm.trans f.toOpenPartialHomeomorph).trans e'

theorem coordPH_coe (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) :
    ⇑(coordPH e e' f) = inCoordinates e e' f := by
  funext z; simp [coordPH, inCoordinates]

theorem coordPH_symm_coe (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) :
    ⇑(coordPH e e' f).symm = inCoordinates e' e f.symm := by
  funext z; simp [coordPH, inCoordinates]

theorem coordPH_mem_source (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) (x : S)
    (hxe : x ∈ e.source) (hfx : f x ∈ e'.source) : e x ∈ (coordPH e e' f).source := by
  simp [coordPH, OpenPartialHomeomorph.trans_source, e.map_source hxe, e.left_inv hxe, hfx]

/-- An `ℝ`-linear map with `|β| < |α|` as a continuous linear equivalence. -/
noncomputable def dilEquiv (D : ℂ →L[ℝ] ℂ)
    (h : ‖complexAntilinearPart D‖ < ‖complexLinearPart D‖) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo (D : ℂ →ₗ[ℝ] ℂ) (inj_of_dil D h)).toContinuousLinearEquiv

theorem dilEquiv_coe (D : ℂ →L[ℝ] ℂ)
    (h : ‖complexAntilinearPart D‖ < ‖complexLinearPart D‖) :
    ((dilEquiv D h : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) = D := by
  ext v <;> rfl

theorem bound_inv {A B : ComplexAtlas S} (f : S ≃ₜ S) (K : ℝ)
    (hf : HasDilatationBound A B f K) : HasDilatationBound B A f.symm K := by
  classical
  obtain ⟨hK, E, h⟩ := hf
  refine ⟨hK, E.image f, ?_⟩
  intro y hy e' he' hye' e he hxe
  have hx : f.symm y ∉ E := by
    intro hm; apply hy; exact Finset.mem_image.mpr ⟨_, hm, by simp⟩
  have hfx : f (f.symm y) ∈ e'.source := by simpa using hye'
  obtain ⟨c1, l1, k1⟩ := h (f.symm y) hx e he hxe e' he' hfx
  dsimp only
  set x := f.symm y
  set D := fderiv ℝ (inCoordinates e e' f) (e x)
  set P := coordPH e e' f
  have hsrc := coordPH_mem_source e e' f x hxe hfx
  have hPx : P (e x) = e' y := by
    rw [coordPH_coe]; simp [inCoordinates, e.left_inv hxe, x]
  have htgt : e' y ∈ P.target := by rw [← hPx]; exact P.map_source hsrc
  have hsymm : P.symm (e' y) = e x := by rw [← hPx]; exact P.left_inv hsrc
  have hdiff : HasFDerivAt P ((dilEquiv D l1 : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (P.symm (e' y)) := by
    rw [dilEquiv_coe, hsymm, coordPH_coe]
    exact (c1.differentiableAt (by norm_num)).hasFDerivAt
  have hcd : ContDiffAt ℝ 1 P (P.symm (e' y)) := by
    rw [hsymm, coordPH_coe]; exact c1
  have cs := P.contDiffAt_symm htgt hdiff hcd
  have ds := P.hasFDerivAt_symm htgt hdiff
  rw [coordPH_symm_coe] at cs ds
  refine ⟨cs, ?_⟩
  rw [ds.fderiv]
  apply dil_inv D _ _ K l1 k1
  have hcoe : ∀ w, D w = dilEquiv D l1 w := fun w => rfl
  refine ContinuousLinearMap.ext (fun v => ?_)
  rw [ContinuousLinearMap.comp_apply, hcoe]
  simp

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology

variable {S : Type*} [TopologicalSpace S]

theorem coordDom_open (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) :
    IsOpen (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) :=
  e.isOpen_inter_preimage_symm (e'.open_source.preimage f.continuous)

theorem coordDom_mem (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) (x : S)
    (hxe : x ∈ e.source) (hfx : f x ∈ e'.source) :
    e x ∈ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source) := by
  refine ⟨e.map_source hxe, ?_⟩
  simp [e.left_inv hxe, hfx]

theorem coordDom_nhds (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) (x : S)
    (hxe : x ∈ e.source) (hfx : f x ∈ e'.source) :
    e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source) ∈ 𝓝 (e x) :=
  (coordDom_open e e' f).mem_nhds (coordDom_mem e e' f x hxe hfx)

theorem parts_restrict (L : ℂ →L[ℂ] ℂ) :
    complexLinearPart (L.restrictScalars ℝ) = L 1 ∧
      complexAntilinearPart (L.restrictScalars ℝ) = 0 := by
  have hI : L I = I * L 1 := by
    rw [show I = I • (1 : ℂ) by simp, map_smul, smul_eq_mul]; simp
  unfold complexLinearPart complexAntilinearPart
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [hI]
  constructor
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring

theorem coords_left_inv (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) (x : S)
    (hxe : x ∈ e.source) (hfx : f x ∈ e'.source) :
    inCoordinates e' e f.symm ∘ inCoordinates e e' f =ᶠ[𝓝 (e x)] id := by
  filter_upwards [coordDom_nhds e e' f x hxe hfx] with z hz
  simp [inCoordinates, e'.left_inv hz.2, e.right_inv hz.1]

theorem bound_one_of_holo {X Y : ComplexAtlas S} (f : S ≃ₜ S)
    (h1 : HolomorphicBetween X Y f) (h2 : HolomorphicBetween Y X f.symm) :
    HasDilatationBound X Y f 1 := by
  refine ⟨le_refl _, ∅, fun x _ e he hxe e' he' hfx => ?_⟩
  dsimp only
  have hU := coordDom_nhds e e' f x hxe hfx
  have hd := h1 e he e' he'
  have hdx : DifferentiableAt ℂ (inCoordinates e e' f) (e x) := hd.differentiableAt hU
  have hfx' : f.symm (f x) ∈ e.source := by simpa using hxe
  have hU2 := coordDom_nhds e' e f.symm (f x) hfx hfx'
  have hdG : DifferentiableAt ℂ (inCoordinates e' e f.symm) (e' (f x)) :=
    (h2 e' he' e he).differentiableAt hU2
  have hpt : inCoordinates e e' f (e x) = e' (f x) := by
    simp [inCoordinates, e.left_inv hxe]
  have cd : ContDiffAt ℝ 1 (inCoordinates e e' f) (e x) :=
    (((hd.contDiffOn (n := 1) (coordDom_open e e' f)).contDiffAt hU)).restrict_scalars ℝ
  refine ⟨cd, ?_⟩
  rw [hdx.fderiv_restrictScalars ℝ]
  obtain ⟨p1, p2⟩ := parts_restrict (fderiv ℂ (inCoordinates e e' f) (e x))
  rw [p1, p2, norm_zero]
  -- nonvanishing derivative via the inverse chart map
  have hne : fderiv ℂ (inCoordinates e e' f) (e x) 1 ≠ 0 := by
    intro h0
    have hc : HasFDerivAt (inCoordinates e' e f.symm ∘ inCoordinates e e' f)
        ((fderiv ℂ (inCoordinates e' e f.symm) (e' (f x))).comp
          (fderiv ℂ (inCoordinates e e' f) (e x))) (e x) := by
      have hG : HasFDerivAt (inCoordinates e' e f.symm)
          (fderiv ℂ (inCoordinates e' e f.symm) (e' (f x))) (inCoordinates e e' f (e x)) := by
        rw [hpt]; exact hdG.hasFDerivAt
      exact hG.comp (e x) hdx.hasFDerivAt
    have hid : HasFDerivAt (inCoordinates e' e f.symm ∘ inCoordinates e e' f)
        (ContinuousLinearMap.id ℂ ℂ) (e x) :=
      (hasFDerivAt_id (e x)).congr_of_eventuallyEq (coords_left_inv e e' f x hxe hfx)
    have := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (hc.unique hid)
    simp [h0] at this
  have hpos : 0 < ‖fderiv ℂ (inCoordinates e e' f) (e x) 1‖ := norm_pos_iff.mpr hne
  constructor
  · exact hpos
  · simp

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology

variable {S : Type*} [TopologicalSpace S]

theorem coords_continuousAt (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) (z : ℂ)
    (hz : z ∈ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) :
    ContinuousAt (inCoordinates e e' f) z :=
  by
    have h0 : ContinuousAt e.symm z := e.continuousAt_symm hz.1
    have h1 : ContinuousAt (fun w => f (e.symm w)) z :=
      ContinuousAt.comp (f.continuous.continuousAt (x := e.symm z)) h0
    have h2 : f (e.symm z) ∈ e'.source := hz.2
    exact ContinuousAt.comp (e'.continuousAt h2) h1

theorem holo_at_good {X Y : ComplexAtlas S} (f : S ≃ₜ S) (E : Finset S)
    (hE : ∀ x : S, x ∉ E →
      ∀ e ∈ X.charts, x ∈ e.source → ∀ e' ∈ Y.charts, f x ∈ e'.source →
        let F := inCoordinates e e' f
        let D := fderiv ℝ F (e x)
        let a := ‖complexLinearPart D‖
        let b := ‖complexAntilinearPart D‖
        ContDiffAt ℝ 1 F (e x) ∧ b < a ∧ a + b ≤ 1 * (a - b))
    (e e' : OpenPartialHomeomorph S ℂ) (he : e ∈ X.charts) (he' : e' ∈ Y.charts) (z : ℂ)
    (hz : z ∈ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) (hzE : e.symm z ∉ E) :
    DifferentiableAt ℂ (inCoordinates e e' f) z := by
  have hxs : e.symm z ∈ e.source := e.map_target hz.1
  obtain ⟨cd, _, k⟩ := hE (e.symm z) hzE e he hxs e' he' hz.2
  rw [e.right_inv hz.1] at cd k
  set D := fderiv ℝ (inCoordinates e e' f) z
  have hb : complexAntilinearPart D = 0 := by
    have : ‖complexAntilinearPart D‖ ≤ 0 := by linarith
    exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
  have hfd : HasFDerivAt (inCoordinates e e' f) D z :=
    (cd.differentiableAt (by norm_num)).hasFDerivAt
  have H : (complexLinearPart D • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ = D := by
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [lin_decomp D v, hb]; ring
  exact (hasFDerivAt_of_restrictScalars ℝ hfd H).differentiableAt

theorem holo_of_bound_one {X Y : ComplexAtlas S} (f : S ≃ₜ S)
    (h : HasDilatationBound X Y f 1) : HolomorphicBetween X Y f := by
  classical
  obtain ⟨_, E, hE⟩ := h
  intro e he e' he'
  set U := e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)
  set bad : Set ℂ := (fun x => e x) '' ((E : Set S) ∩ e.source)
  have hbad : bad.Finite := ((E.finite_toSet).inter_of_left _).image _
  intro z hz
  have hs : U \ (bad \ {z}) ∈ 𝓝 z := by
    apply IsOpen.mem_nhds
    · exact (coordDom_open e e' f).sdiff (hbad.sdiff).isClosed
    · exact ⟨hz, fun h => h.2 rfl⟩
  have hd : DifferentiableOn ℂ (inCoordinates e e' f) ((U \ (bad \ {z})) \ {z}) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply holo_at_good f E hE e e' he he' w hw.1.1
    intro hwE
    apply hw.1.2
    refine ⟨⟨e.symm w, ⟨hwE, e.map_target hw.1.1.1⟩, e.right_inv hw.1.1.1⟩, hw.2⟩
  have hc := coords_continuousAt e e' f z hz
  have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp ⟨hd, hc⟩
  exact ((this z (mem_of_mem_nhds hs)).differentiableAt hs).differentiableWithinAt

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology

variable {S : Type*} [TopologicalSpace S]

/-- Admissible dilatation constants between two atlases. -/
def Kset (A B : ComplexAtlas S) : Set ℝ :=
  {K | ∃ f : S ≃ₜ S, markingHomotopic f ∧ HasDilatationBound A B f K}

theorem hom_refl : markingHomotopic (Homeomorph.refl S) :=
  ContinuousMap.Homotopic.refl _

theorem hom_trans {f g : S ≃ₜ S} (hf : markingHomotopic f) (hg : markingHomotopic g) :
    markingHomotopic (f.trans g) := by
  have := ContinuousMap.Homotopic.comp hg hf
  unfold markingHomotopic
  convert this using 1
  · ext; rfl
  · ext; rfl

theorem hom_symm {f : S ≃ₜ S} (hf : markingHomotopic f) : markingHomotopic f.symm := by
  have h := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨f.symm, f.symm.continuous⟩ : C(S, S))) hf.symm
  unfold markingHomotopic
  have e1 : (⟨f.symm, f.symm.continuous⟩ : C(S, S)).comp (ContinuousMap.id S) =
      ⟨f.symm, f.symm.continuous⟩ := by ext; rfl
  have e2 : (⟨f.symm, f.symm.continuous⟩ : C(S, S)).comp ⟨f, f.continuous⟩ =
      ContinuousMap.id S := by ext; simp
  rw [e1, e2] at h
  exact h

theorem holo_refl (A : ComplexAtlas S) : HolomorphicBetween A A (Homeomorph.refl S) :=
  fun e he e' he' => A.holomorphicTransition e he e' he'

theorem one_mem_Kset (A : ComplexAtlas S) : (1 : ℝ) ∈ Kset A A :=
  ⟨Homeomorph.refl S, hom_refl,
    bound_one_of_holo _ (holo_refl A) (by simpa using holo_refl A)⟩

theorem Kset_ge_one {A B : ComplexAtlas S} {K : ℝ} (h : K ∈ Kset A B) : 1 ≤ K := by
  obtain ⟨_, _, hb⟩ := h; exact hb.1

theorem Kset_comp {A B C : ComplexAtlas S} {K₁ K₂ : ℝ} (h₁ : K₁ ∈ Kset A B)
    (h₂ : K₂ ∈ Kset B C) : K₂ * K₁ ∈ Kset A C := by
  obtain ⟨f, hf, bf⟩ := h₁
  obtain ⟨g, hg, bg⟩ := h₂
  exact ⟨f.trans g, hom_trans hf hg, bound_comp f g K₁ K₂ bf bg⟩

theorem Kset_symm {A B : ComplexAtlas S} {K : ℝ} (h : K ∈ Kset A B) : K ∈ Kset B A := by
  obtain ⟨f, hf, bf⟩ := h
  exact ⟨f.symm, hom_symm hf, bound_inv f K bf⟩

theorem equiv_Kset {base : ComplexAtlas S} {X X' : MarkedStructures base}
    (h : markedEquivalent X X') : (1 : ℝ) ∈ Kset X.val X'.val := by
  obtain ⟨g, hg, h1, h2⟩ := h
  exact ⟨g, hg, bound_one_of_holo g h1 h2⟩

theorem Kset_left_of_one {A A' B : ComplexAtlas S} (h1 : (1 : ℝ) ∈ Kset A' A) {K : ℝ}
    (h : K ∈ Kset A B) : K ∈ Kset A' B := by
  have := Kset_comp h1 h; simpa using this

theorem Kset_right_of_one {A B B' : ComplexAtlas S} (h1 : (1 : ℝ) ∈ Kset B B') {K : ℝ}
    (h : K ∈ Kset A B) : K ∈ Kset A B' := by
  have := Kset_comp h h1; simpa using this

theorem Kset_eqvGen {base : ComplexAtlas S} {X X' : MarkedStructures base}
    (h : Relation.EqvGen markedEquivalent X X') :
    (1 : ℝ) ∈ Kset X.val X'.val ∧ (1 : ℝ) ∈ Kset X'.val X.val := by
  induction h with
  | rel a b hab => exact ⟨equiv_Kset hab, Kset_symm (equiv_Kset hab)⟩
  | refl a => exact ⟨one_mem_Kset _, one_mem_Kset _⟩
  | symm a b _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ ih1 ih2 =>
    exact ⟨by simpa using Kset_comp ih1.1 ih2.1, by simpa using Kset_comp ih2.2 ih1.2⟩

theorem Kset_out {base : ComplexAtlas S} (X Y : MarkedStructures base) :
    Kset (Quot.out (Quot.mk markedEquivalent X)).val (Quot.out (Quot.mk markedEquivalent Y)).val =
      Kset X.val Y.val := by
  have hX := Kset_eqvGen (Quot.eqvGen_exact (Quot.out_eq (Quot.mk markedEquivalent X)))
  have hY := Kset_eqvGen (Quot.eqvGen_exact (Quot.out_eq (Quot.mk markedEquivalent Y)))
  ext K
  constructor
  · intro h
    exact Kset_right_of_one hY.1 (Kset_left_of_one hX.2 h)
  · intro h
    exact Kset_right_of_one hY.2 (Kset_left_of_one hX.1 h)

theorem dist_mk {base : ComplexAtlas S} (X Y : MarkedStructures base) :
    teichmullerDist (Quot.mk markedEquivalent X) (Quot.mk markedEquivalent Y) =
      Real.log (sInf (Kset X.val Y.val)) / 2 := by
  unfold teichmullerDist
  rw [← Kset_out X Y]
  rfl

theorem dist_eq_of_least {base : ComplexAtlas S} (X Y : MarkedStructures base) {K : ℝ}
    (h : IsLeast (Kset X.val Y.val) K) :
    teichmullerDist (Quot.mk markedEquivalent X) (Quot.mk markedEquivalent Y) =
      Real.log K / 2 := by
  rw [dist_mk, h.csInf_eq]

theorem dist_le_of_mem {base : ComplexAtlas S} (X Y : MarkedStructures base) {K : ℝ}
    (h : K ∈ Kset X.val Y.val) :
    teichmullerDist (Quot.mk markedEquivalent X) (Quot.mk markedEquivalent Y) ≤
      Real.log K / 2 := by
  rw [dist_mk]
  have hb : BddBelow (Kset X.val Y.val) := ⟨1, fun L hL => Kset_ge_one hL⟩
  have h1 : 1 ≤ sInf (Kset X.val Y.val) := le_csInf ⟨K, h⟩ (fun L hL => Kset_ge_one hL)
  have := Real.log_le_log (by linarith) (csInf_le hb h)
  linarith

theorem dist_self {base : ComplexAtlas S} (X : MarkedStructures base) :
    teichmullerDist (Quot.mk markedEquivalent X) (Quot.mk markedEquivalent X) = 0 := by
  rw [dist_eq_of_least X X ⟨one_mem_Kset _, fun L hL => Kset_ge_one hL⟩]
  simp

theorem least_of_extremal {base : ComplexAtlas S} (X Y : MarkedStructures base) {f : S ≃ₜ S}
    (h : IsExtremal X.val Y.val f) : ∃ K, HasDilatationBound X.val Y.val f K ∧
      IsLeast (Kset X.val Y.val) K := by
  obtain ⟨hf, K, hb, hmin⟩ := h
  exact ⟨K, hb, ⟨f, hf, hb⟩, fun L ⟨g, hg, hgL⟩ => hmin g L hg hgL⟩

theorem dist_symm {base : ComplexAtlas S} (X Y : MarkedStructures base) :
    teichmullerDist (Quot.mk markedEquivalent Y) (Quot.mk markedEquivalent X) =
      teichmullerDist (Quot.mk markedEquivalent X) (Quot.mk markedEquivalent Y) := by
  rw [dist_mk, dist_mk]
  congr 3
  ext K; exact ⟨Kset_symm, Kset_symm⟩

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology

theorem norm_u {c : ℂ} (hc : c ≠ 0) : ‖star c / (‖c‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.mpr hc)

theorem u_mul_conj {u : ℂ} (hu : ‖u‖ = 1) : u * (starRingEnd ℂ) u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num

theorem ratio_data {α β u : ℂ} {k : ℝ} (hu : ‖u‖ = 1) (hk : 0 < k) (h : β / α = k * u) :
    α ≠ 0 ∧ β = k * u * α ∧ ‖β‖ = k * ‖α‖ := by
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    have := congrArg norm h
    rw [norm_zero, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at this
    linarith
  have hb : β = k * u * α := by rw [← h]; field_simp
  refine ⟨hα, hb, ?_⟩
  rw [hb, norm_mul, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]; ring

theorem td_alg {α β u : ℂ} {k : ℝ} (hu : ‖u‖ = 1) (hk : 0 < k) (hk1 : k < 1)
    (h : β / α = k * u) :
    ‖β‖ < ‖α‖ ∧ ‖α‖ + ‖β‖ = (1 + k) / (1 - k) * (‖α‖ - ‖β‖) := by
  obtain ⟨hα, _, hb⟩ := ratio_data hu hk h
  have ha : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [hb]
  refine ⟨by nlinarith, ?_⟩
  have : (1 - k) ≠ 0 := by linarith
  field_simp

theorem sl_alg (D1 D' D2 : ℂ →L[ℝ] ℂ) (hid : D1.comp D' = ContinuousLinearMap.id ℝ ℂ)
    (u : ℂ) (hu : ‖u‖ = 1) (k1 k2 : ℝ) (hk1 : 0 ≤ k1) (hk2' : k2 < 1) (h12 : k1 ≤ k2)
    (hα1 : complexLinearPart D1 ≠ 0) (hα2 : complexLinearPart D2 ≠ 0)
    (h1 : complexAntilinearPart D1 = k1 * u * complexLinearPart D1)
    (h2 : complexAntilinearPart D2 = k2 * u * complexLinearPart D2) :
    ‖complexAntilinearPart (D2.comp D')‖ < ‖complexLinearPart (D2.comp D')‖ ∧
    ‖complexLinearPart (D2.comp D')‖ + ‖complexAntilinearPart (D2.comp D')‖ ≤
      ((1 + k2) * (1 - k1) / ((1 - k2) * (1 + k1))) *
        (‖complexLinearPart (D2.comp D')‖ - ‖complexAntilinearPart (D2.comp D')‖) := by
  have e1 := comp_linear D' D1
  have e2 := comp_antilinear D' D1
  rw [hid, linPart_id] at e1
  rw [hid, antiPart_id] at e2
  rw [comp_linear D' D2, comp_antilinear D' D2]
  have huu := u_mul_conj hu
  set α1 := complexLinearPart D1
  set β1 := complexAntilinearPart D1
  set α2 := complexLinearPart D2
  set β2 := complexAntilinearPart D2
  set α' := complexLinearPart D'
  set β' := complexAntilinearPart D'
  have hβ' : β' = -((k1 : ℂ) * u * (starRingEnd ℂ) α') := by
    rw [h1] at e2
    have : α1 * (β' + (k1 : ℂ) * u * (starRingEnd ℂ) α') = 0 := by linear_combination -e2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hα1
    · linear_combination h
  have hcβ' : (starRingEnd ℂ) β' = -((k1 : ℂ) * (starRingEnd ℂ) u * α') := by
    rw [hβ']; simp [map_mul, Complex.conj_ofReal]
  have hα' : α' ≠ 0 := by
    intro h0
    rw [hcβ', h0] at e1
    simp at e1
  have hA : α2 * α' + β2 * (starRingEnd ℂ) β' = ((1 - k1 * k2 : ℝ) : ℂ) * (α2 * α') := by
    rw [hcβ', h2]; push_cast
    linear_combination (-(k1 : ℂ) * k2 * α2 * α') * huu
  have hB : α2 * β' + β2 * (starRingEnd ℂ) α' =
      ((k2 - k1 : ℝ) : ℂ) * (u * α2 * (starRingEnd ℂ) α') := by
    rw [hβ', h2]; push_cast; ring
  rw [hA, hB]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, hu, one_mul]
  have hm : 0 < ‖α2‖ * ‖α'‖ := mul_pos (norm_pos_iff.mpr hα2) (norm_pos_iff.mpr hα')
  have hk1' : k1 < 1 := lt_of_le_of_lt h12 hk2'
  rw [abs_of_pos (by nlinarith : (0:ℝ) < 1 - k1 * k2), abs_of_nonneg (by linarith : (0:ℝ) ≤ k2 - k1)]
  set m := ‖α2‖ * ‖α'‖
  have hmm : ‖α2‖ * ‖α'‖ = m := rfl
  have hq : 0 < (1 + k1) * (1 - k2) := mul_pos (by linarith) (by linarith)
  constructor
  · nlinarith [mul_pos hq hm]
  · have h3 : (1 - k2) * (1 + k1) ≠ 0 := by
      apply mul_ne_zero <;> linarith
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff h3]
    ring

theorem ec_real {a1 b1 a2 b2 p q K1 K2 : ℝ} (m1 : 0 ≤ b1) (l1 : b1 < a1) (m2 : 0 ≤ b2)
    (l2 : b2 < a2) (nq : 0 ≤ q) (hp : 0 < p)
    (t1 : p ≤ a2 * a1 + b2 * b1) (t2 : q ≤ a2 * b1 + b2 * a1)
    (hj : p ^ 2 - q ^ 2 = (a2 ^ 2 - b2 ^ 2) * (a1 ^ 2 - b1 ^ 2))
    (hKK : p + q = K1 * K2 * (p - q)) (hb1 : a1 + b1 ≤ K1 * (a1 - b1))
    (hb2 : a2 + b2 ≤ K2 * (a2 - b2)) (hK1 : 1 < K1) :
    a1 + b1 = K1 * (a1 - b1) ∧ p = a2 * a1 + b2 * b1 ∧ q = a2 * b1 + b2 * a1 := by
  have hK2 : 1 ≤ K2 := by nlinarith
  have hsum : p + q ≤ (a2 + b2) * (a1 + b1) := by nlinarith
  have hp1 : 0 < a1 - b1 := by linarith
  have hp2 : 0 < a2 - b2 := by linarith
  have hab : (a2 - b2) * (a1 - b1) ≤ p - q := by
    have hsp : 0 < p + q := by linarith
    have : (p - q) * (p + q) = ((a2 - b2) * (a1 - b1)) * ((a2 + b2) * (a1 + b1)) := by
      linear_combination hj
    have hp : 0 < (a2 - b2) * (a1 - b1) := mul_pos hp2 hp1
    nlinarith
  have c1 : (a2 + b2) * (a1 + b1) ≤ (K2 * (a2 - b2)) * (K1 * (a1 - b1)) :=
    mul_le_mul hb2 hb1 (by linarith) (by nlinarith)
  have c2 : (K2 * (a2 - b2)) * (K1 * (a1 - b1)) ≤ K1 * K2 * (p - q) := by
    have := mul_le_mul_of_nonneg_left hab (by positivity : (0:ℝ) ≤ K1 * K2)
    have e : (K2 * (a2 - b2)) * (K1 * (a1 - b1)) = K1 * K2 * ((a2 - b2) * (a1 - b1)) := by ring
    linarith
  have heq : p + q = (a2 + b2) * (a1 + b1) := by linarith
  refine ⟨?_, by nlinarith, by nlinarith⟩
  by_contra hne
  have hlt : a1 + b1 < K1 * (a1 - b1) := lt_of_le_of_ne hb1 hne
  have hpos : 0 < a2 + b2 := by linarith
  have h3 : (a2 + b2) * (a1 + b1) < (a2 + b2) * (K1 * (a1 - b1)) :=
    mul_lt_mul_of_pos_left hlt hpos
  have h4 : (a2 + b2) * (K1 * (a1 - b1)) ≤ (K2 * (a2 - b2)) * (K1 * (a1 - b1)) :=
    mul_le_mul_of_nonneg_right hb2 (by nlinarith)
  linarith

theorem ec_alg (D1 D2 : ℂ →L[ℝ] ℂ) (u : ℂ) (hu : ‖u‖ = 1) (k K1 K2 : ℝ) (hk : 0 < k)
    (hk' : k < 1) (hK : K1 * K2 = (1 + k) / (1 - k)) (hK1 : 1 < K1)
    (h : complexAntilinearPart (D2.comp D1) / complexLinearPart (D2.comp D1) = k * u)
    (l1 : ‖complexAntilinearPart D1‖ < ‖complexLinearPart D1‖)
    (b1 : ‖complexLinearPart D1‖ + ‖complexAntilinearPart D1‖ ≤
      K1 * (‖complexLinearPart D1‖ - ‖complexAntilinearPart D1‖))
    (l2 : ‖complexAntilinearPart D2‖ < ‖complexLinearPart D2‖)
    (b2 : ‖complexLinearPart D2‖ + ‖complexAntilinearPart D2‖ ≤
      K2 * (‖complexLinearPart D2‖ - ‖complexAntilinearPart D2‖)) :
    complexAntilinearPart D1 / complexLinearPart D1 = (((K1 - 1) / (K1 + 1) : ℝ) : ℂ) * u := by
  obtain ⟨hα, hβ, hb⟩ := ratio_data hu hk h
  have tdd := td_alg hu hk hk' h
  rw [comp_linear] at hα hb tdd
  rw [comp_antilinear] at hb tdd
  have hj := jac_mul (complexLinearPart D1) (complexAntilinearPart D1)
    (complexLinearPart D2) (complexAntilinearPart D2)
  set α1 := complexLinearPart D1
  set β1 := complexAntilinearPart D1
  set α2 := complexLinearPart D2
  set β2 := complexAntilinearPart D2
  set P := α2 * α1 + β2 * (starRingEnd ℂ) β1
  set Q := α2 * β1 + β2 * (starRingEnd ℂ) α1
  have t1 := norm_add_le (α2 * α1) (β2 * (starRingEnd ℂ) β1)
  have t2 := norm_add_le (α2 * β1) (β2 * (starRingEnd ℂ) α1)
  simp only [norm_mul, Complex.norm_conj] at t1 t2
  have hKK : ‖P‖ + ‖Q‖ = K1 * K2 * (‖P‖ - ‖Q‖) := by rw [hK]; exact tdd.2
  obtain ⟨heq1, e1, e2⟩ := ec_real (norm_nonneg β1) l1 (norm_nonneg β2) l2 (norm_nonneg Q)
    (norm_pos_iff.mpr hα) t1 t2 hj hKK b1 b2 hK1
  have hb1 : 0 < ‖β1‖ := by
    rcases (norm_nonneg β1).lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at heq1; nlinarith
  have hα1 : α1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hα2 : α2 ≠ 0 := norm_pos_iff.mp (by linarith [norm_nonneg β2])
  have hβ1 : β1 ≠ 0 := norm_pos_iff.mp hb1
  have s1 : SameRay ℝ (α2 * α1) (β2 * (starRingEnd ℂ) β1) := by
    rw [sameRay_iff_norm_add]; simp only [norm_mul, Complex.norm_conj]; exact e1
  have s2 : SameRay ℝ (α2 * β1) (β2 * (starRingEnd ℂ) α1) := by
    rw [sameRay_iff_norm_add]; simp only [norm_mul, Complex.norm_conj]; exact e2
  obtain ⟨t', ht', ht'e⟩ := s1.exists_nonneg_left (mul_ne_zero hα2 hα1)
  obtain ⟨t, ht, hte⟩ := s2.exists_nonneg_left (mul_ne_zero hα2 hβ1)
  rw [Complex.real_smul] at ht'e hte
  have hP : P = ((1 + t' : ℝ) : ℂ) * (α2 * α1) := by
    simp only [P]; rw [← ht'e]; push_cast; ring
  have hQ : Q = ((1 + t : ℝ) : ℂ) * (α2 * β1) := by
    simp only [Q]; rw [← hte]; push_cast; ring
  -- ratio
  have hr : β1 / α1 = (((1 + t') / (1 + t) * k : ℝ) : ℂ) * u := by
    rw [comp_antilinear, comp_linear] at h
    change Q / P = _ at h
    rw [hP, hQ] at h
    have h1t : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + t : ℝ) ≠ 0)
    have h1t' : ((1 + t' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + t' : ℝ) ≠ 0)
    have : β1 / α1 = ((1 + t' : ℝ) : ℂ) / ((1 + t : ℝ) : ℂ) *
        (((1 + t : ℝ) : ℂ) * (α2 * β1) / (((1 + t' : ℝ) : ℂ) * (α2 * α1))) := by
      field_simp
    rw [this, h]; push_cast; ring
  have hn := congrArg norm hr
  rw [norm_div, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_one] at hn
  rw [hr, ← hn]
  congr 2
  rw [div_eq_div_iff (by linarith) (by linarith)]
  linarith

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology Set

variable {S : Type*} [TopologicalSpace S]

theorem comp_point (e e' e'' : OpenPartialHomeomorph S ℂ) (f g : S ≃ₜ S) (x : S)
    (hxe : x ∈ e.source) (hfx : f x ∈ e'.source)
    (c1 : ContDiffAt ℝ 1 (inCoordinates e e' f) (e x))
    (c2 : ContDiffAt ℝ 1 (inCoordinates e' e'' g) (e' (f x))) :
    ContDiffAt ℝ 1 (inCoordinates e e'' (f.trans g)) (e x) ∧
    fderiv ℝ (inCoordinates e e'' (f.trans g)) (e x) =
      (fderiv ℝ (inCoordinates e' e'' g) (e' (f x))).comp
        (fderiv ℝ (inCoordinates e e' f) (e x)) := by
  have heq := coords_comp_eventually e e' e'' f g x hxe hfx
  have hpt : inCoordinates e e' f (e x) = e' (f x) := by
    simp [inCoordinates, e.left_inv hxe]
  have c2' : ContDiffAt ℝ 1 (inCoordinates e' e'' g) (inCoordinates e e' f (e x)) := by
    rw [hpt]; exact c2
  have cc : ContDiffAt ℝ 1 (inCoordinates e' e'' g ∘ inCoordinates e e' f) (e x) :=
    c2'.comp _ c1
  refine ⟨cc.congr_of_eventuallyEq heq, ?_⟩
  rw [heq.fderiv_eq, fderiv_comp _ (c2'.differentiableAt (by norm_num))
      (c1.differentiableAt (by norm_num)), hpt]

theorem inv_point (e e' : OpenPartialHomeomorph S ℂ) (f : S ≃ₜ S) (x : S)
    (hxe : x ∈ e.source) (hfx : f x ∈ e'.source)
    (c1 : ContDiffAt ℝ 1 (inCoordinates e e' f) (e x))
    (l1 : ‖complexAntilinearPart (fderiv ℝ (inCoordinates e e' f) (e x))‖ <
      ‖complexLinearPart (fderiv ℝ (inCoordinates e e' f) (e x))‖) :
    ContDiffAt ℝ 1 (inCoordinates e' e f.symm) (e' (f x)) ∧
    (fderiv ℝ (inCoordinates e e' f) (e x)).comp
      (fderiv ℝ (inCoordinates e' e f.symm) (e' (f x))) = ContinuousLinearMap.id ℝ ℂ := by
  set D := fderiv ℝ (inCoordinates e e' f) (e x)
  set P := coordPH e e' f
  have hsrc := coordPH_mem_source e e' f x hxe hfx
  have hPx : P (e x) = e' (f x) := by
    rw [coordPH_coe]; simp [inCoordinates, e.left_inv hxe]
  have htgt : e' (f x) ∈ P.target := by rw [← hPx]; exact P.map_source hsrc
  have hsymm : P.symm (e' (f x)) = e x := by rw [← hPx]; exact P.left_inv hsrc
  have hdiff : HasFDerivAt P ((dilEquiv D l1 : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (P.symm (e' (f x))) := by
    rw [dilEquiv_coe, hsymm, coordPH_coe]
    exact (c1.differentiableAt (by norm_num)).hasFDerivAt
  have hcd : ContDiffAt ℝ 1 P (P.symm (e' (f x))) := by
    rw [hsymm, coordPH_coe]; exact c1
  have cs := P.contDiffAt_symm htgt hdiff hcd
  have ds := P.hasFDerivAt_symm htgt hdiff
  rw [coordPH_symm_coe] at cs ds
  refine ⟨cs, ?_⟩
  rw [ds.fderiv]
  have hcoe : ∀ w, D w = dilEquiv D l1 w := fun w => rfl
  refine ContinuousLinearMap.ext (fun v => ?_)
  rw [ContinuousLinearMap.comp_apply, hcoe]
  simp

theorem univ_infinite (A : ComplexAtlas S) [Nonempty S] : (univ : Set S).Infinite := by
  obtain ⟨x0⟩ := ‹Nonempty S›
  obtain ⟨e, -, hx⟩ := A.covers x0
  have h1 : e.target.Infinite :=
    infinite_of_mem_nhds (e x0) (e.open_target.mem_nhds (e.map_source hx))
  exact (h1.image e.symm.injOn).mono (subset_univ _)

theorem td_bound {A B : ComplexAtlas S} [Nonempty S] (f : S ≃ₜ S) (K k : ℝ)
    (q : QuadraticDifferential A) (hk : k ∈ Ioo (0 : ℝ) 1) (hb : HasDilatationBound A B f K)
    (hi : HasInitialDifferential (B := B) f q k) :
    (1 + k) / (1 - k) ≤ K ∧ HasDilatationBound A B f ((1 + k) / (1 - k)) := by
  classical
  obtain ⟨hK, E1, h1⟩ := hb
  obtain ⟨E2, h2⟩ := hi
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  constructor
  · obtain ⟨x, -, hx⟩ := (univ_infinite A).exists_notMem_finset (E1 ∪ E2)
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨e, he, hxe⟩ := A.covers x
    obtain ⟨e', he', hfx⟩ := B.covers (f x)
    have A1 := h1 x hx.1 e he hxe e' he' hfx
    have A2 := h2 x hx.2 e he hxe e' he' hfx
    dsimp only at A1 A2
    obtain ⟨_, l, kb⟩ := A1
    obtain ⟨hc, hr⟩ := A2
    rw [mul_div_assoc] at hr
    obtain ⟨_, td⟩ := td_alg (norm_u hc) hk.1 hk.2 hr
    have hpos : 0 < ‖complexLinearPart (fderiv ℝ (inCoordinates e e' f) (e x))‖ -
        ‖complexAntilinearPart (fderiv ℝ (inCoordinates e e' f) (e x))‖ := by linarith
    rw [td] at kb
    exact le_of_mul_le_mul_right kb hpos
  · refine ⟨?_, E1 ∪ E2, fun x hx e he hxe e' he' hfx => ?_⟩
    · rw [le_div_iff₀ hk1]; linarith [hk.1]
    simp only [Finset.mem_union, not_or] at hx
    have A1 := h1 x hx.1 e he hxe e' he' hfx
    have A2 := h2 x hx.2 e he hxe e' he' hfx
    dsimp only at A1 A2 ⊢
    obtain ⟨cd, l, _⟩ := A1
    obtain ⟨hc, hr⟩ := A2
    rw [mul_div_assoc] at hr
    obtain ⟨l', td⟩ := td_alg (norm_u hc) hk.1 hk.2 hr
    exact ⟨cd, l', td.le⟩

theorem sl_bound {A B C : ComplexAtlas S} (g f : S ≃ₜ S) (q : QuadraticDifferential A)
    (k1 k2 K1 K2 : ℝ) (hk1 : k1 ∈ Ioo (0 : ℝ) 1) (hk2 : k2 ∈ Ioo (0 : ℝ) 1) (h12 : k1 ≤ k2)
    (bg : HasDilatationBound A B g K1) (ig : HasInitialDifferential (B := B) g q k1)
    (bf : HasDilatationBound A C f K2) (iff : HasInitialDifferential (B := C) f q k2) :
    HasDilatationBound B C (g.symm.trans f) ((1 + k2) * (1 - k1) / ((1 - k2) * (1 + k1))) := by
  classical
  obtain ⟨_, E1, h1⟩ := bg
  obtain ⟨E2, h2⟩ := ig
  obtain ⟨_, E3, h3⟩ := bf
  obtain ⟨E4, h4⟩ := iff
  have hq : 0 < (1 - k2) * (1 + k1) := mul_pos (by linarith [hk2.2]) (by linarith [hk1.1])
  refine ⟨?_, (E1 ∪ E2 ∪ E3 ∪ E4).image g, ?_⟩
  · rw [le_div_iff₀ hq]; nlinarith [hk1.1, hk2.1]
  intro y hy eB heB hyB eC heC hhy
  obtain ⟨x, rfl⟩ := g.surjective y
  have hx : x ∉ E1 ∪ E2 ∪ E3 ∪ E4 := fun hm => hy (Finset.mem_image_of_mem g hm)
  simp only [Finset.mem_union, not_or] at hx
  obtain ⟨eA, heA, hxA⟩ := A.covers x
  have hfx : f x ∈ eC.source := by simpa using hhy
  have G1 := h1 x hx.1.1.1 eA heA hxA eB heB hyB
  have G2 := h2 x hx.1.1.2 eA heA hxA eB heB hyB
  have F1 := h3 x hx.1.2 eA heA hxA eC heC hfx
  have F2 := h4 x hx.2 eA heA hxA eC heC hfx
  dsimp only at G1 G2 F1 F2 ⊢
  obtain ⟨cg, lg, _⟩ := G1
  obtain ⟨hc, rg⟩ := G2
  obtain ⟨cf, lf, _⟩ := F1
  obtain ⟨-, rf⟩ := F2
  rw [mul_div_assoc] at rg rf
  have hu := norm_u hc
  obtain ⟨ag, bg', -⟩ := ratio_data hu hk1.1 rg
  obtain ⟨af, bf', -⟩ := ratio_data hu hk2.1 rf
  have inv := inv_point eA eB g x hxA hyB cg lg
  have hxA' : g.symm (g x) ∈ eA.source := by simpa using hxA
  have cf' : ContDiffAt ℝ 1 (inCoordinates eA eC f) (eA (g.symm (g x))) := by
    rw [Homeomorph.symm_apply_apply]; exact cf
  have cp := comp_point eB eA eC g.symm f (g x) hyB hxA' inv.1 cf'
  simp only [Homeomorph.symm_apply_apply] at cp
  refine ⟨cp.1, ?_⟩
  rw [cp.2]
  exact sl_alg _ _ _ inv.2 _ hu k1 k2 hk1.1.le hk2.2 h12 ag af bg' bf'

theorem ec_init {A B C : ComplexAtlas S} (f1 f2 : S ≃ₜ S) (q : QuadraticDifferential A)
    (k K1 K2 : ℝ) (hk : k ∈ Ioo (0 : ℝ) 1) (hK : K1 * K2 = (1 + k) / (1 - k)) (hK1 : 1 < K1)
    (b1 : HasDilatationBound A B f1 K1) (b2 : HasDilatationBound B C f2 K2)
    (hi : HasInitialDifferential (B := C) (f1.trans f2) q k) :
    HasInitialDifferential (B := B) f1 q ((K1 - 1) / (K1 + 1)) := by
  classical
  obtain ⟨_, E1, h1⟩ := b1
  obtain ⟨_, E2, h2⟩ := b2
  obtain ⟨E3, h3⟩ := hi
  refine ⟨E1 ∪ E2.preimage f1 f1.injective.injOn ∪ E3, ?_⟩
  intro x hx e he hxe e' he' hfx
  simp only [Finset.mem_union, Finset.mem_preimage, not_or] at hx
  obtain ⟨e'', he'', h''⟩ := C.covers (f2 (f1 x))
  have A1 := h1 x hx.1.1 e he hxe e' he' hfx
  have A2 := h2 (f1 x) hx.1.2 e' he' hfx e'' he'' h''
  have A3 := h3 x hx.2 e he hxe e'' he'' (by simpa using h'')
  dsimp only at A1 A2 A3 ⊢
  obtain ⟨c1, l1, k1⟩ := A1
  obtain ⟨c2, l2, k2⟩ := A2
  obtain ⟨hc, hr⟩ := A3
  have cp := comp_point e e' e'' f1 f2 x hxe hfx c1 c2
  rw [cp.2, mul_div_assoc] at hr
  refine ⟨hc, ?_⟩
  rw [mul_div_assoc]
  exact ec_alg _ _ _ (norm_u hc) k K1 K2 hk.1 hk.2 hK hK1 hr l1 k1 l2 k2

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Complex Filter Topology Set

noncomputable def kt (t : ℝ) : ℝ := (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1)

theorem kt_mem {t : ℝ} (ht : 0 < t) : kt t ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 1 < Real.exp (2 * t) := by rw [Real.one_lt_exp_iff]; linarith
  have h2 : 0 < Real.exp (2 * t) + 1 := by linarith
  unfold kt
  constructor
  · exact div_pos (by linarith) h2
  · rw [div_lt_one h2]; linarith

theorem kt_K (t : ℝ) : (1 + kt t) / (1 - kt t) = Real.exp (2 * t) := by
  have h0 := Real.exp_pos (2 * t)
  have h2 : Real.exp (2 * t) + 1 ≠ 0 := by linarith
  have h3 : Real.exp (2 * t) + 1 - (Real.exp (2 * t) - 1) = 2 := by ring
  unfold kt
  rw [one_sub_div h2, one_add_div h2, h3, div_div_div_cancel_right₀ h2]
  ring

theorem kt_ratio (s t : ℝ) :
    (1 + kt t) * (1 - kt s) / ((1 - kt t) * (1 + kt s)) = Real.exp (2 * (t - s)) := by
  have hs := kt_K s
  have ht := kt_K t
  have h0 := Real.exp_pos (2 * s)
  have e1 : 1 - kt s ≠ 0 := by
    intro h; rw [h, div_zero] at hs; linarith
  have e2 : 1 - kt t ≠ 0 := by
    intro h; rw [h, div_zero] at ht; linarith [Real.exp_pos (2 * t)]
  have e3 : 1 + kt s ≠ 0 := by
    intro h; rw [h, zero_div] at hs; linarith
  rw [show 2 * (t - s) = 2 * t - 2 * s by ring, Real.exp_sub, ← hs, ← ht]
  field_simp

theorem kt_mono {s t : ℝ} (h : s ≤ t) : kt s ≤ kt t := by
  have hs := Real.exp_pos (2 * s)
  have hst : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
  unfold kt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem kt_of_K {K : ℝ} (hK : 0 < K) : kt (Real.log K / 2) = (K - 1) / (K + 1) := by
  unfold kt
  rw [show 2 * (Real.log K / 2) = Real.log K by ring, Real.exp_log hK]

variable {S : Type*} [TopologicalSpace S]

theorem dist_out {base : ComplexAtlas S} (X Y : TeichmullerSpace base) :
    teichmullerDist X Y = Real.log (sInf (Kset (Quot.out X).val (Quot.out Y).val)) / 2 := rfl

theorem equiv_of_bound_one {base : ComplexAtlas S} (X Y : MarkedStructures base) (h : S ≃ₜ S)
    (hh : markingHomotopic h) (hb : HasDilatationBound X.val Y.val h 1) : markedEquivalent X Y :=
  ⟨h, hh, holo_of_bound_one h hb, holo_of_bound_one h.symm (bound_inv h 1 hb)⟩

theorem least_of_init {base : ComplexAtlas S} [Nonempty S] {X Y : MarkedStructures base}
    (g : S ≃ₜ S) (q : QuadraticDifferential X.val) (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) 1)
    (hx : IsExtremal X.val Y.val g) (hi : HasInitialDifferential (B := Y.val) g q k) :
    IsLeast (Kset X.val Y.val) ((1 + k) / (1 - k)) ∧
      HasDilatationBound X.val Y.val g ((1 + k) / (1 - k)) := by
  obtain ⟨K, hb, hl⟩ := least_of_extremal X Y hx
  obtain ⟨hle, hb'⟩ := td_bound g K k q hk hb hi
  exact ⟨⟨⟨g, hx.1, hb'⟩, fun L hL => le_trans hle (hl.2 hL)⟩, hb'⟩

theorem ratio_one {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 + k) * (1 - k) / ((1 - k) * (1 + k)) = 1 := by
  have : (1 - k) * (1 + k) ≠ 0 := mul_ne_zero (by linarith [hk.2]) (by linarith [hk.1])
  rw [mul_comm (1 + k), div_self this]

end OMA.X209w1C

namespace OMA.X209w1C

open OMA.S_mo_346677 Set

variable {S : Type*} [TopologicalSpace S]

theorem geo_zero {base : ComplexAtlas S} (X Y : TeichmullerSpace base) (hXY : X = Y)
    (hd : teichmullerDist X Y = 0) :
    ∃! γ : Icc (0 : ℝ) (teichmullerDist X Y) → TeichmullerSpace base, GeodesicBetween X Y γ := by
  subst hXY
  have hz : ∀ s : Icc (0 : ℝ) (teichmullerDist X X), (s : ℝ) = 0 := fun s => by
    exact le_antisymm (by linarith [s.2.2]) s.2.1
  refine ⟨fun _ => X, ⟨⟨⟨0, le_rfl, by rw [hd]⟩, rfl, rfl⟩,
    ⟨⟨teichmullerDist X X, by rw [hd], le_rfl⟩, rfl, rfl⟩, fun s t => ?_⟩, ?_⟩
  · rw [hz s, hz t, _root_.dist_self]; exact hd
  · rintro γ ⟨⟨s0, hs0, h0⟩, -, -⟩
    funext s
    have : s = s0 := Subtype.ext (by rw [hz s, hz s0])
    rw [this, h0]

theorem geo_unique [Nonempty S] (base : ComplexAtlas S) (hT : TeichmullerTheorem base)
    (X Y : TeichmullerSpace base) :
    ∃! γ : Icc (0 : ℝ) (teichmullerDist X Y) → TeichmullerSpace base, GeodesicBetween X Y γ := by
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have hX : Quot.mk markedEquivalent (Quot.out X) = X := Quot.out_eq X
  have hY : Quot.mk markedEquivalent (Quot.out Y) = Y := Quot.out_eq Y
  obtain ⟨X0, hX0⟩ : ∃ X0, Quot.out X = X0 := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Quot.out Y = Y0 := ⟨_, rfl⟩
  rw [hX0] at hX
  rw [hY0] at hY
  obtain ⟨f, hf, hfu⟩ := hT1 X0 Y0
  obtain ⟨K, hfK, hKl⟩ := least_of_extremal X0 Y0 hf
  have hd : teichmullerDist X Y = Real.log K / 2 := by
    rw [dist_out, hX0, hY0, hKl.csInf_eq]
  rcases hT2 X0 Y0 f hf with h1 | ⟨q, k, hq, hk, hi⟩
  · have hK1 : K = 1 := le_antisymm (hKl.2 ⟨f, hf.1, h1⟩) (Kset_ge_one hKl.1)
    have hXY : X = Y := by
      rw [← hX, ← hY]; exact Quot.sound (equiv_of_bound_one X0 Y0 f hf.1 h1)
    exact geo_zero X Y hXY (by rw [hd, hK1, Real.log_one, zero_div])
  obtain ⟨hl, -⟩ := least_of_init f q k hk hf hi
  have hKk : K = (1 + k) / (1 - k) := hKl.unique hl
  have h1k : 1 - k ≠ 0 := by linarith [hk.2]
  have hK1 : 1 < K := by rw [hKk, lt_div_iff₀ (by linarith [hk.2])]; linarith [hk.1]
  have hdpos : 0 < teichmullerDist X Y := by rw [hd]; have := Real.log_pos hK1; linarith
  have hkd : kt (teichmullerDist X Y) = k := by
    rw [hd, kt_of_K (by linarith), hKk, div_sub_one h1k, div_add_one h1k,
      div_div_div_cancel_right₀ h1k, show 1 + k - (1 - k) = 2 * k by ring,
      show 1 + k + (1 - k) = 2 by ring]
    ring
  have hKexp : K = Real.exp (2 * teichmullerDist X Y) := by
    rw [hd, show 2 * (Real.log K / 2) = Real.log K by ring, Real.exp_log (by linarith)]
  let W : ℝ → MarkedStructures base := fun t =>
    if h : 0 < t then (hT3 X0 q (kt t) hq (kt_mem h)).choose else X0
  have hW0 : W 0 = X0 := by simp [W]
  have hW : ∀ t (ht : 0 < t), ∃ g : S ≃ₜ S, IsExtremal X0.val (W t).val g ∧
      HasInitialDifferential (B := (W t).val) g q (kt t) := by
    intro t ht
    have := (hT3 X0 q (kt t) hq (kt_mem ht)).choose_spec
    simp only [W, dif_pos ht]
    exact this
  have LW1 : ∀ t (ht : 0 < t), ∃ g : S ≃ₜ S, markingHomotopic g ∧
      HasInitialDifferential (B := (W t).val) g q (kt t) ∧
      HasDilatationBound X0.val (W t).val g (Real.exp (2 * t)) ∧
      IsLeast (Kset X0.val (W t).val) (Real.exp (2 * t)) := by
    intro t ht
    obtain ⟨g, hg, hgi⟩ := hW t ht
    obtain ⟨l, b⟩ := least_of_init g q (kt t) (kt_mem ht) hg hgi
    rw [kt_K] at l b
    exact ⟨g, hg.1, hgi, b, l⟩
  have LW : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      IsLeast (Kset (W s).val (W t).val) (Real.exp (2 * (t - s))) := by
    intro s t hs hst
    rcases hst.lt_or_eq with hst | hst
    · rcases hs.lt_or_eq with hs | hs
      · obtain ⟨gs, hgs, igs, bgs, ls⟩ := LW1 s hs
        obtain ⟨gt, hgt, igt, bgt, lt⟩ := LW1 t (by linarith)
        refine ⟨⟨gs.symm.trans gt, hom_trans (hom_symm hgs) hgt, ?_⟩, fun L hL => ?_⟩
        · rw [← kt_ratio]
          exact sl_bound gs gt q (kt s) (kt t) _ _ (kt_mem hs) (kt_mem (by linarith))
            (kt_mono hst.le) bgs igs bgt igt
        · have := lt.2 (Kset_comp ls.1 hL)
          rw [show 2 * (t - s) = 2 * t - 2 * s by ring, Real.exp_sub,
            div_le_iff₀ (Real.exp_pos _)]
          linarith
      · subst hs
        rw [hW0, sub_zero]; exact (LW1 t hst).choose_spec.2.2.2
    · subst hst
      rw [sub_self, mul_zero, Real.exp_zero]
      exact ⟨one_mem_Kset _, fun L hL => Kset_ge_one hL⟩
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      teichmullerDist (Quot.mk markedEquivalent (W s)) (Quot.mk markedEquivalent (W t)) =
        dist s t := by
    intro s t hs hst
    rw [dist_eq_of_least _ _ (LW s t hs hst), Real.log_exp, Real.dist_eq,
      abs_of_nonpos (by linarith)]
    ring
  have DW : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      teichmullerDist (Quot.mk markedEquivalent (W s)) (Quot.mk markedEquivalent (W t)) =
        dist s t := by
    intro s t hs ht
    rcases le_total s t with h | h
    · exact key s t hs h
    · rw [OMA.X209w1C.dist_symm, dist_comm s t]; exact key t s ht h
  have hΓd : Quot.mk markedEquivalent (W (teichmullerDist X Y)) = Y := by
    obtain ⟨gd, hgd, igd, bgd, -⟩ := LW1 _ hdpos
    rw [hkd] at igd
    have hb := sl_bound gd f q k k _ _ hk hk le_rfl bgd igd hfK hi
    rw [ratio_one hk] at hb
    exact (Quot.sound (equiv_of_bound_one _ _ _ (hom_trans (hom_symm hgd) hf.1) hb)).trans hY
  refine ⟨fun s => Quot.mk markedEquivalent (W s.1),
    ⟨⟨⟨0, le_rfl, hdpos.le⟩, rfl, ?_⟩, ⟨⟨teichmullerDist X Y, hdpos.le, le_rfl⟩, rfl, hΓd⟩,
      fun s t => DW s t s.2.1 t.2.1⟩, ?_⟩
  · show Quot.mk markedEquivalent (W 0) = X
    rw [hW0, hX]
  rintro γ ⟨⟨s0, hs0, h0⟩, ⟨t0, ht0, h1⟩, hγ⟩
  funext s
  show γ s = Quot.mk markedEquivalent (W s.1)
  have hds : teichmullerDist X (γ s) = s.1 := by
    have := hγ s0 s
    rw [h0, Real.dist_eq, hs0, zero_sub, abs_neg, abs_of_nonneg s.2.1] at this
    exact this
  have hds' : teichmullerDist (γ s) Y = teichmullerDist X Y - s.1 := by
    have := hγ s t0
    rw [h1, Real.dist_eq, ht0, abs_of_nonpos (by linarith [s.2.2])] at this
    linarith
  rcases s.2.1.lt_or_eq with hs | hs
  · have hZ : Quot.mk markedEquivalent (Quot.out (γ s)) = γ s := Quot.out_eq _
    obtain ⟨Z0, hZ0⟩ : ∃ Z0, Quot.out (γ s) = Z0 := ⟨_, rfl⟩
    rw [hZ0] at hZ
    obtain ⟨f1, hf1, -⟩ := hT1 X0 Z0
    obtain ⟨K1, b1, l1⟩ := least_of_extremal X0 Z0 hf1
    obtain ⟨f2, hf2, -⟩ := hT1 Z0 Y0
    obtain ⟨K2, b2, l2⟩ := least_of_extremal Z0 Y0 hf2
    have e1 : Real.log K1 / 2 = s.1 := by rw [← hds, dist_out, hX0, hZ0, l1.csInf_eq]
    have e2 : Real.log K2 / 2 = teichmullerDist X Y - s.1 := by
      rw [← hds', dist_out, hY0, hZ0, l2.csInf_eq]
    have hK1e : K1 = Real.exp (2 * s.1) := by
      rw [← e1, show 2 * (Real.log K1 / 2) = Real.log K1 by ring,
        Real.exp_log (by linarith [Kset_ge_one l1.1])]
    have hK2e : K2 = Real.exp (2 * (teichmullerDist X Y - s.1)) := by
      rw [← e2, show 2 * (Real.log K2 / 2) = Real.log K2 by ring,
        Real.exp_log (by linarith [Kset_ge_one l2.1])]
    have hK12 : K1 * K2 = (1 + k) / (1 - k) := by
      rw [hK1e, hK2e, ← Real.exp_add, ← hKk, hKexp]; congr 1; ring
    have hK1' : 1 < K1 := by
      rw [hK1e, Real.one_lt_exp_iff]; linarith
    have hext : IsExtremal X0.val Y0.val (f1.trans f2) := by
      refine ⟨hom_trans hf1.1 hf2.1, K, ?_, fun g L hg hL => hKl.2 ⟨g, hg, hL⟩⟩
      have := bound_comp f1 f2 K1 K2 b1 b2
      rwa [mul_comm, hK12, ← hKk] at this
    have hfeq : f1.trans f2 = f := hfu _ hext
    rw [← hfeq] at hi
    have i1 := ec_init f1 f2 q k K1 K2 hk hK12 hK1' b1 b2 hi
    have hk1 : (K1 - 1) / (K1 + 1) = kt s.1 := by rw [hK1e]; rfl
    rw [hk1] at i1
    obtain ⟨gs, hgs, igs, bgs, -⟩ := LW1 s.1 hs
    have hb := sl_bound gs f1 q (kt s.1) (kt s.1) _ _ (kt_mem hs) (kt_mem hs) le_rfl bgs igs b1 i1
    rw [ratio_one (kt_mem hs)] at hb
    have := Quot.sound (equiv_of_bound_one _ _ _ (hom_trans (hom_symm hgs) hf1.1) hb)
    rw [this, hZ]
  · have hss : s = s0 := Subtype.ext (by rw [hs0, ← hs])
    rw [hss, h0, hs0, hW0, hX]

end OMA.X209w1C

theorem OMA.solution : type_of% @OMA.S_mo_346677.main := by
  intro S _ _ _ _ base _ hT X Y
  exact OMA.X209w1C.geo_unique base hT X Y
