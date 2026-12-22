import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1

open Set Function Manifold
open scoped Manifold ContDiff Topology

private lemma det_ne_zero_continuousLinearEquiv {k : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hdet : LinearMap.det L.toLinearMap ≠ 0) :
    ∃ e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k), (e : _ →L[ℝ] _) = L := by
  have hunit : IsUnit L.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hunit
  have hbij : Function.Bijective L.toLinearMap := by
    let v : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := ↑u⁻¹
    have hinvL : v * L.toLinearMap = 1 := by rw [← hu]; exact u.inv_mul
    have hinvR : L.toLinearMap * v = 1 := by rw [← hu]; exact u.mul_inv
    constructor
    · intro x y hxy
      have h1 := congrArg v hxy
      have hx : v (L.toLinearMap x) = x := by
        simpa using congrArg (fun f : _ →ₗ[ℝ] _ => f x) hinvL
      have hy : v (L.toLinearMap y) = y := by
        simpa using congrArg (fun f : _ →ₗ[ℝ] _ => f y) hinvL
      exact hx.symm.trans (h1.trans hy)
    · intro y
      refine ⟨v y, ?_⟩
      simpa using congrArg (fun f : _ →ₗ[ℝ] _ => f y) hinvR
  let eLin : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearEquiv.ofBijective L.toLinearMap hbij
  refine ⟨eLin.toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1.H1 := by
  intro k M N _ _ _ _ _ _ f hf hinj
  rw [isLocalDiffeomorph_iff]
  intro x
  let E := EuclideanSpace ℝ (Fin k)
  let eM : OpenPartialHomeomorph M E := chartAt E x
  let eN : OpenPartialHomeomorph N E := chartAt E (f x)
  let g : E → E := eN ∘ f ∘ eM.symm
  have hxM : x ∈ eM.source := mem_chart_source E x
  have hfxN : f x ∈ eN.source := mem_chart_source E (f x)
  have heMx : eM x ∈ eM.target := eM.map_source hxM
  -- Open neighborhood U₀ in E where g is C^∞ and equals writtenInExtChartAt
  let U₀ : Set E := eM.target ∩ eM.symm ⁻¹' (f ⁻¹' eN.source)
  have hU₀_open : IsOpen U₀ := by
    have h1 := eM.continuousOn_symm.isOpen_inter_preimage eM.open_target
      (eN.open_source.preimage hf.continuous)
    exact h1
  have heMx_U₀ : eM x ∈ U₀ := by
    refine ⟨heMx, ?_⟩
    simp only [Set.mem_preimage, eM.left_inv hxM]
    exact hfxN
  -- g is ContMDiffOn (𝓡 k) (𝓡 k) ∞ on U₀, hence ContDiffOn ℝ ∞ g U₀
  have hg_mdiff : ContMDiffOn (𝓡 k) (𝓡 k) ∞ g U₀ := by
    have h1 : ContMDiffOn (𝓡 k) (𝓡 k) ∞ eM.symm U₀ :=
      (contMDiffOn_chart_symm (I := 𝓡 k) (x := x)).mono Set.inter_subset_left
    have h2 : ContMDiffOn (𝓡 k) (𝓡 k) ∞ (f ∘ eM.symm) U₀ :=
      (hf.contMDiffOn (s := Set.univ)).comp h1 (Set.mapsTo_univ _ _)
    have h3 : ContMDiffOn (𝓡 k) (𝓡 k) ∞ eN eN.source :=
      contMDiffOn_chart (I := 𝓡 k) (x := f x)
    exact h3.comp h2 (fun u hu => hu.2)
  have hg_diffOn : ContDiffOn ℝ ∞ g U₀ := contMDiffOn_iff_contDiffOn.mp hg_mdiff
  have hg_diffAt : ∀ u ∈ U₀, ContDiffAt ℝ ∞ g u :=
    fun u hu => hg_diffOn.contDiffAt (hU₀_open.mem_nhds hu)
  -- At eM x, fderiv ℝ g (eM x) agrees pointwise with mfderiv (𝓡 k) (𝓡 k) f x
  have hL_pt : ∀ v : E, fderiv ℝ g (eM x) v = mfderiv (𝓡 k) (𝓡 k) f x v := by
    have hmd : MDifferentiableAt (𝓡 k) (𝓡 k) f x := (hf x).mdifferentiableAt (by simp)
    have hfd_mf := hmd.hasMFDerivAt.2
    have hrange : Set.range (𝓡 k) = Set.univ := by simp
    let Lmf := mfderiv (𝓡 k) (𝓡 k) f x
    let L_E : E →L[ℝ] E :=
      { toFun := fun v => Lmf v
        map_add' := fun u v => Lmf.map_add u v
        map_smul' := fun c v => Lmf.map_smul c v
        cont := Lmf.continuous }
    have hfd_L_E : HasFDerivAt g L_E (eM x) := by
      have ho := hasFDerivWithinAt_iff_isLittleO.mp hfd_mf
      rw [hrange, nhdsWithin_univ] at ho
      exact hasFDerivAt_iff_isLittleO.mpr ho
    have hfd_g : HasFDerivAt g (fderiv ℝ g (eM x)) (eM x) :=
      ((hg_diffAt (eM x) heMx_U₀).differentiableAt (by simp)).hasFDerivAt
    have heq : fderiv ℝ g (eM x) = L_E := hfd_g.unique hfd_L_E
    intro v
    exact congrArg (fun T : E →L[ℝ] E => T v) heq
  have hL_inj : Function.Injective (fderiv ℝ g (eM x)) := by
    intro v₁ v₂ hv
    apply hinj x
    rw [← hL_pt v₁, ← hL_pt v₂, hv]
  have hL_bij : Function.Bijective (fderiv ℝ g (eM x)).toLinearMap :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let L₀ : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ g (eM x)).toLinearMap hL_bij).toContinuousLinearEquiv
  have hL₀_fderiv : HasFDerivAt g (L₀ : E →L[ℝ] E) (eM x) := by
    have hd := (hg_diffAt (eM x) heMx_U₀).differentiableAt (by simp)
    have heq : (L₀ : E →L[ℝ] E) = fderiv ℝ g (eM x) := by ext v; rfl
    rw [heq]
    exact hd.hasFDerivAt
  -- Inverse function theorem in E
  let ψ : OpenPartialHomeomorph E E := (hg_diffAt (eM x) heMx_U₀).toOpenPartialHomeomorph g hL₀_fderiv (by simp)
  have heMx_ψ : eM x ∈ ψ.source := (hg_diffAt (eM x) heMx_U₀).mem_toOpenPartialHomeomorph_source hL₀_fderiv (by simp)
  -- Open set U₁ ⊆ U₀ ∩ ψ.source where fderiv ℝ g is invertible
  have hcont_fderiv : ContinuousOn (fderiv ℝ g) U₀ :=
    hg_diffOn.continuousOn_fderiv_of_isOpen hU₀_open (by simp)
  have hcont_det : ContinuousOn (fun u => LinearMap.det (fderiv ℝ g u).toLinearMap) U₀ := by
    have hlin : Continuous (fun A : E →L[ℝ] E => LinearMap.det A.toLinearMap) := by
      let b : Module.Basis (Fin k) ℝ E := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      let toMat : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
        (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
      have h1 : Continuous toMat := LinearMap.continuous_of_finiteDimensional toMat
      have h2 : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := continuous_id.matrix_det
      have heq : (fun A : E →L[ℝ] E => LinearMap.det A.toLinearMap) = fun A => (toMat A).det := by
        ext A
        exact (LinearMap.det_toMatrix b A.toLinearMap).symm
      rw [heq]
      exact h2.comp h1
    exact hlin.comp_continuousOn hcont_fderiv
  let U₁ : Set E := U₀ ∩ ψ.source ∩ {u : E | LinearMap.det (fderiv ℝ g u).toLinearMap ≠ 0}
  have hU₁_open : IsOpen U₁ := by
    have h1 : IsOpen (U₀ ∩ {u : E | LinearMap.det (fderiv ℝ g u).toLinearMap ≠ 0}) :=
      hcont_det.isOpen_inter_preimage hU₀_open isOpen_ne
    have heq : U₁ = (U₀ ∩ {u : E | LinearMap.det (fderiv ℝ g u).toLinearMap ≠ 0}) ∩ ψ.source := by
      ext u; simp [U₁]; tauto
    rw [heq]
    exact h1.inter ψ.open_source
  have heMx_U₁ : eM x ∈ U₁ := by
    refine ⟨⟨heMx_U₀, heMx_ψ⟩, ?_⟩
    have hunit : IsUnit (fderiv ℝ g (eM x)).toLinearMap := by
      let eL : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (fderiv ℝ g (eM x)).toLinearMap hL_bij
      exact ⟨⟨eL.toLinearMap, eL.symm.toLinearMap, eL.comp_symm, eL.symm_comp⟩, rfl⟩
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  let ψ₁ : OpenPartialHomeomorph E E := ψ.restrOpen U₁ hU₁_open
  have hψ₁_symm_diffOn : ContDiffOn ℝ ∞ ψ₁.symm ψ₁.target := by
    intro y hy
    have hu_src : ψ₁.symm y ∈ ψ₁.source := ψ₁.map_target hy
    have hu_U₁ : ψ₁.symm y ∈ U₁ := hu_src.2
    have hu_U₀ : ψ₁.symm y ∈ U₀ := hu_U₁.1.1
    have hu_det : LinearMap.det (fderiv ℝ g (ψ₁.symm y)).toLinearMap ≠ 0 := hu_U₁.2
    obtain ⟨Lu, hLu⟩ := det_ne_zero_continuousLinearEquiv (fderiv ℝ g (ψ₁.symm y)) hu_det
    have hfd_u : HasFDerivAt ψ₁ (Lu : E →L[ℝ] E) (ψ₁.symm y) := by
      rw [hLu]
      exact (hg_diffAt (ψ₁.symm y) hu_U₀).differentiableAt (by simp) |>.hasFDerivAt
    exact (ψ₁.contDiffAt_symm hy hfd_u (hg_diffAt (ψ₁.symm y) hu_U₀)).contDiffWithinAt
  -- Pull back ψ₁ to M → N via eM and eN
  let φ_h : OpenPartialHomeomorph M N := (eM.trans ψ₁).trans eN.symm
  have hx_φ : x ∈ φ_h.source := by
    refine ⟨⟨hxM, ⟨heMx_ψ, heMx_U₁⟩⟩, ?_⟩
    change g (eM x) ∈ eN.target
    simp only [g, Function.comp_apply, eM.left_inv hxM]
    exact eN.map_source hfxN
  have hφ_eq : Set.EqOn φ_h f φ_h.source := by
    intro y hy
    have hyM : y ∈ eM.source := hy.1.1
    have hyU₀ : eM y ∈ U₀ := hy.1.2.2.1.1
    have hfyN : f y ∈ eN.source := by
      have := hyU₀.2
      simp only [Set.mem_preimage, eM.left_inv hyM] at this
      exact this
    change eN.symm (g (eM y)) = f y
    simp only [g, Function.comp_apply, eM.left_inv hyM, eN.left_inv hfyN]
  have hφ_mdiff : ContMDiffOn (𝓡 k) (𝓡 k) ∞ φ_h φ_h.source :=
    hf.contMDiffOn.congr hφ_eq
  have hφ_symm_mdiff : ContMDiffOn (𝓡 k) (𝓡 k) ∞ φ_h.symm φ_h.target := by
    have h1 : ContMDiffOn (𝓡 k) (𝓡 k) ∞ eN φ_h.target :=
      (contMDiffOn_chart (I := 𝓡 k) (x := f x)).mono (fun z hz => hz.1)
    have h2 : ContMDiffOn (𝓡 k) (𝓡 k) ∞ ψ₁.symm ψ₁.target :=
      contMDiffOn_iff_contDiffOn.mpr hψ₁_symm_diffOn
    have h3 : ContMDiffOn (𝓡 k) (𝓡 k) ∞ (ψ₁.symm ∘ eN) φ_h.target :=
      h2.comp h1 (fun z hz => hz.2.1)
    have h4 : ContMDiffOn (𝓡 k) (𝓡 k) ∞ eM.symm eM.target :=
      contMDiffOn_chart_symm (I := 𝓡 k) (x := x)
    exact h4.comp h3 (fun z hz => hz.2.2)
  let Φ : PartialDiffeomorph (𝓡 k) (𝓡 k) M N ∞ :=
    { toPartialEquiv := φ_h.toPartialEquiv
      open_source := φ_h.open_source
      open_target := φ_h.open_target
      contMDiffOn_toFun := hφ_mdiff
      contMDiffOn_invFun := hφ_symm_mdiff }
  exact ⟨Φ, hx_φ, hφ_eq.symm⟩
