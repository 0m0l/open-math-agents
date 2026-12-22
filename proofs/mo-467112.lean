import OMAStatements.S_mo_467112

open scoped ContDiff RealInnerProductSpace Topology
open Filter Set

namespace OMA.S_mo_467112.Proof

variable {n : ℕ}

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private lemma mem_eigenspace_iff {φ : E n → ℝ} {c : ℝ} {x v : E n} :
    v ∈ eigenspace φ c x ↔ v ∈ tangentSpace φ x ∧ shapeOp φ x v = c • v := by
  simp [eigenspace, shapeOp, sub_eq_zero]

private lemma inner_grad_eq_fderiv {φ : E n → ℝ} {x v : E n} :
    ⟪grad φ x, v⟫ = fderiv ℝ φ x v := by
  simp [grad]

private lemma grad_ne_zero {φ : E n → ℝ} {x : E n} (hreg : fderiv ℝ φ x ≠ 0) :
    grad φ x ≠ 0 := by
  intro h
  apply hreg
  have := congrArg (InnerProductSpace.toDual ℝ (E n)) h
  simpa [grad] using this

private lemma contDiffAt_grad {U : Set (E n)} {φ : E n → ℝ} {x : E n}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (grad φ) x := by
  have hφ' : ContDiffAt ℝ ∞ φ x := hφ.contDiffAt (hU.mem_nhds hx)
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hφ'.fderiv_right (m := ∞) (by simp)
  exact ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.contDiff.contDiffAt).comp x hf

private lemma contDiffAt_unitNormal {U : Set (E n)} {φ : E n → ℝ} {x : E n}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) (hreg : fderiv ℝ φ x ≠ 0) :
    ContDiffAt ℝ ∞ (unitNormal φ) x := by
  have hg : ContDiffAt ℝ ∞ (grad φ) x := contDiffAt_grad hU hφ hx
  have hgnz : grad φ x ≠ 0 := grad_ne_zero hreg
  have hnorm : ContDiffAt ℝ ∞ (fun y => ‖grad φ y‖) x := hg.norm ℝ hgnz
  have hinv : ContDiffAt ℝ ∞ (fun y => ‖grad φ y‖⁻¹) x := hnorm.inv (norm_ne_zero_iff.mpr hgnz)
  exact hinv.smul hg

private lemma inner_fderiv_grad_eq_snd_fderiv {U : Set (E n)} {φ : E n → ℝ} {x u v : E n}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) :
    ⟪fderiv ℝ (grad φ) x u, v⟫ = fderiv ℝ (fderiv ℝ φ) x u v := by
  have hg : DifferentiableAt ℝ (grad φ) x :=
    (contDiffAt_grad hU hφ hx).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun y => ⟪grad φ y, v⟫)
      (((innerSL ℝ (E := E n)).flip v).comp (fderiv ℝ (grad φ) x)) x :=
    ((innerSL ℝ (E := E n)).flip v).hasFDerivAt.comp x hg.hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ φ y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hf.hasFDerivAt
  have hfun : (fun y => ⟪grad φ y, v⟫) = (fun y => fderiv ℝ φ y v) := by
    funext y
    exact inner_grad_eq_fderiv
  rw [hfun] at h1
  have heq := h1.unique h2
  have hval := congrArg (fun L => L u) heq
  change ⟪fderiv ℝ (grad φ) x u, v⟫ = _ at hval
  exact hval

private lemma shapeOp_symmetric {U : Set (E n)} {φ : E n → ℝ} {x u v : E n}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) (hreg : fderiv ℝ φ x ≠ 0)
    (hu : u ∈ tangentSpace φ x) (hv : v ∈ tangentSpace φ x) :
    ⟪shapeOp φ x u, v⟫ = ⟪u, shapeOp φ x v⟫ := by
  have hg : ContDiffAt ℝ ∞ (grad φ) x := contDiffAt_grad hU hφ hx
  have hgnz : grad φ x ≠ 0 := grad_ne_zero hreg
  have hinv : DifferentiableAt ℝ (fun y => ‖grad φ y‖⁻¹) x :=
    ((hg.norm ℝ hgnz).inv (norm_ne_zero_iff.mpr hgnz)).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (grad φ) x := hg.differentiableAt (by simp)
  have hN := hinv.hasFDerivAt.smul hgd.hasFDerivAt
  have hN_apply : ∀ w : E n,
      fderiv ℝ (unitNormal φ) x w =
        ‖grad φ x‖⁻¹ • fderiv ℝ (grad φ) x w +
        (fderiv ℝ (fun y => ‖grad φ y‖⁻¹) x w) • grad φ x := by
    intro w
    have hfun : ((fun y => ‖grad φ y‖⁻¹) • grad φ) = unitNormal φ := rfl
    rw [← hfun, hN.fderiv]
    simp
  have hgv : ⟪grad φ x, v⟫ = 0 := by
    rw [inner_grad_eq_fderiv]
    exact hv
  have hgu : ⟪grad φ x, u⟫ = 0 := by
    rw [inner_grad_eq_fderiv]
    exact hu
  have hsym : fderiv ℝ (fderiv ℝ φ) x u v = fderiv ℝ (fderiv ℝ φ) x v u :=
    (hφ.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
      (by simpa [minSmoothness_of_isRCLikeNormedField] using
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) u v
  have h1 : ⟪fderiv ℝ (unitNormal φ) x u, v⟫ =
      ‖grad φ x‖⁻¹ * fderiv ℝ (fderiv ℝ φ) x u v := by
    rw [hN_apply u, inner_add_left, inner_smul_left, inner_smul_left, hgv,
      inner_fderiv_grad_eq_snd_fderiv hU hφ hx]
    simp
  have h2 : ⟪fderiv ℝ (unitNormal φ) x v, u⟫ =
      ‖grad φ x‖⁻¹ * fderiv ℝ (fderiv ℝ φ) x v u := by
    rw [hN_apply v, inner_add_left, inner_smul_left, inner_smul_left, hgu,
      inner_fderiv_grad_eq_snd_fderiv hU hφ hx]
    simp
  rw [shapeOp, shapeOp, inner_neg_left, inner_neg_right, real_inner_comm (fderiv ℝ (unitNormal φ) x v) u,
    h1, h2, hsym]

private lemma exists_curve_in_M {U : Set (E n)} {φ : E n → ℝ} {x v : E n}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) (hφx : φ x = 0)
    (hreg : fderiv ℝ φ x ≠ 0) (hv : v ∈ tangentSpace φ x) :
    ∃ γ : ℝ → E n, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ U ∧ φ (γ t) = 0 := by
  let w : E n := grad φ x
  have hw_ne : w ≠ 0 := grad_ne_zero hreg
  let c : ℝ := ‖w‖ ^ 2
  have hc_ne : c ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
  have hφw : fderiv ℝ φ x w = c := by
    rw [← inner_grad_eq_fderiv]
    exact real_inner_self_eq_norm_sq w
  have hφv : fderiv ℝ φ x v = 0 := hv
  let A : ℝ × ℝ → E n := fun p => x + p.1 • v + p.2 • w
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, φ (A p))
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (fun p => by ext <;> simp [hc_ne])
      (fun p => by ext <;> simp [hc_ne])
  have hA : HasStrictFDerivAt A
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) (0, 0) := by
    have h1 : HasStrictFDerivAt (fun _ : ℝ × ℝ => x) (0 : ℝ × ℝ →L[ℝ] E n) (0, 0) :=
      hasStrictFDerivAt_const x (0, 0)
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.1 • v)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.smul_const v
    have h3 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2 • w)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul_const w
    have h123 := (h1.add h2).add h3
    have h0 : (0 : ℝ × ℝ →L[ℝ] E n) + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w := by simp
    rw [h0] at h123
    exact h123
  have hφ_strict : HasStrictFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt (by simp)
  have hA0 : A (0, 0) = x := by simp [A]
  have hφA : HasStrictFDerivAt (fun p => φ (A p))
      (c • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have hcomp := (hA0 ▸ hφ_strict).comp (0, 0) hA
    have hlin : (fderiv ℝ φ x).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) =
        c • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      rintro ⟨t, s⟩
      simp [hφv, hφw, mul_comm]
    rw [hA0, hlin] at hcomp
    exact hcomp
  have hF : HasStrictFDerivAt F (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk hφA
  let G : ℝ × ℝ → ℝ × ℝ := hF.localInverse F e (0, 0)
  have hF0 : F (0, 0) = (0, 0) := by simp [F, A, hφx]
  have hG0 : G (0, 0) = (0, 0) := by
    simpa [G, hF0] using hF.localInverse_apply_image
  have hFG : ∀ᶠ q in 𝓝 (0, 0), F (G q) = q := by
    simpa [G, hF0] using hF.eventually_right_inverse
  have hG_strict : HasStrictFDerivAt G (e.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) := by
    simpa [G, hF0] using hF.to_localInverse
  let p0 : ℝ → ℝ × ℝ := fun t => (t, (0 : ℝ))
  let g : ℝ → ℝ × ℝ := fun t => G (p0 t)
  let γ : ℝ → E n := fun t => A (g t)
  have hpair : HasDerivAt p0 (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hg : HasDerivAt g (1, 0) 0 := by
    have hG' : HasFDerivAt G (e.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p0 0) := hG_strict.hasFDerivAt
    have h := hG'.comp_hasDerivAt (0 : ℝ) hpair
    have he10 : e.symm (1, 0) = (1, 0) := by simp [e]
    simpa [g, Function.comp_def, he10] using h
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hA' : HasFDerivAt A
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) (g 0) := by
      simpa [g, p0, hG0] using hA.hasFDerivAt
    have h := hA'.comp_hasDerivAt 0 hg
    simpa [γ, Function.comp_def] using h
  refine ⟨γ, ?_, hγ_deriv, ?_⟩
  · simp [γ, g, p0, hG0, A]
  · have hpair_cont : ContinuousAt p0 0 :=
      continuousAt_id.prodMk continuousAt_const
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), F (g t) = (t, 0) :=
      hpair_cont.tendsto.eventually (by simpa [p0] using hFG)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ_deriv.continuousAt.tendsto.eventually (by simpa [γ, g, p0, hG0, A] using hU.mem_nhds hx)
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht2, by simpa [F, γ] using congrArg Prod.snd ht1⟩

private lemma lieBracket_mem_tangentSpace {U : Set (E n)} {φ : E n → ℝ}
    {X Y : E n → E n} {x : E n}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) (hφx : φ x = 0)
    (hreg : fderiv ℝ φ x ≠ 0)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hXT : ∀ y ∈ U, φ y = 0 → X y ∈ tangentSpace φ y)
    (hYT : ∀ y ∈ U, φ y = 0 → Y y ∈ tangentSpace φ y) :
    lieBracket X Y x ∈ tangentSpace φ x := by
  obtain ⟨γX, hγX0, hγX', hγXM⟩ :=
    exists_curve_in_M hU hφ hx hφx hreg (hXT x hx hφx)
  obtain ⟨γY, hγY0, hγY', hγYM⟩ :=
    exists_curve_in_M hU hφ hx hφx hreg (hYT x hx hφx)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hX_diff : DifferentiableAt ℝ X x :=
    (hX.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hY_diff : DifferentiableAt ℝ Y x :=
    (hY.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hFY := hf_diff.hasFDerivAt.clm_apply hY_diff.hasFDerivAt
  have hFX := hf_diff.hasFDerivAt.clm_apply hX_diff.hasFDerivAt
  have hdY : HasDerivAt (fun t => fderiv ℝ φ (γX t) (Y (γX t)))
      (fderiv ℝ φ x (fderiv ℝ Y x (X x)) + fderiv ℝ (fderiv ℝ φ) x (X x) (Y x)) 0 := by
    have h := (hγX0 ▸ hFY).comp_hasDerivAt 0 hγX'
    simpa [Function.comp_def, hγX0] using h
  have hdX : HasDerivAt (fun t => fderiv ℝ φ (γY t) (X (γY t)))
      (fderiv ℝ φ x (fderiv ℝ X x (Y x)) + fderiv ℝ (fderiv ℝ φ) x (Y x) (X x)) 0 := by
    have h := (hγY0 ▸ hFX).comp_hasDerivAt 0 hγY'
    simpa [Function.comp_def, hγY0] using h
  have h0Y : (fun _ => (0 : ℝ)) =ᶠ[𝓝 0] (fun t => fderiv ℝ φ (γX t) (Y (γX t))) := by
    filter_upwards [hγXM] with t ⟨htU, htφ⟩
    exact (hYT (γX t) htU htφ).symm
  have h0X : (fun _ => (0 : ℝ)) =ᶠ[𝓝 0] (fun t => fderiv ℝ φ (γY t) (X (γY t))) := by
    filter_upwards [hγYM] with t ⟨htU, htφ⟩
    exact (hXT (γY t) htU htφ).symm
  have eqY : fderiv ℝ φ x (fderiv ℝ Y x (X x)) + fderiv ℝ (fderiv ℝ φ) x (X x) (Y x) = 0 :=
    (hdY.congr_of_eventuallyEq h0Y).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have eqX : fderiv ℝ φ x (fderiv ℝ X x (Y x)) + fderiv ℝ (fderiv ℝ φ) x (Y x) (X x) = 0 :=
    (hdX.congr_of_eventuallyEq h0X).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hsym : fderiv ℝ (fderiv ℝ φ) x (X x) (Y x) = fderiv ℝ (fderiv ℝ φ) x (Y x) (X x) :=
    (hφ.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
      (by simpa [minSmoothness_of_isRCLikeNormedField] using
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) (X x) (Y x)
  show fderiv ℝ φ x (lieBracket X Y x) = 0
  rw [lieBracket, map_sub]
  linarith

private lemma lieBracket_mem_eigenspace_of_ne_zero {U : Set (E n)} {φ : E n → ℝ}
    {lam : E n → ℝ} {X Y : E n → E n} {x : E n}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U) (hφx : φ x = 0)
    (hreg : fderiv ℝ φ x ≠ 0)
    (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hXE : ∀ y ∈ U, φ y = 0 → X y ∈ eigenspace φ (lam y) y)
    (hYE : ∀ y ∈ U, φ y = 0 → Y y ∈ eigenspace φ (lam y) y)
    (hXx : X x ≠ 0) :
    lieBracket X Y x ∈ eigenspace φ (lam x) x := by
  have hZT : lieBracket X Y x ∈ tangentSpace φ x :=
    lieBracket_mem_tangentSpace hU hφ hx hφx hreg hX hY
      (fun y hyU hyφ => (mem_eigenspace_iff.mp (hXE y hyU hyφ)).1)
      (fun y hyU hyφ => (mem_eigenspace_iff.mp (hYE y hyU hyφ)).1)
  rw [mem_eigenspace_iff]
  refine ⟨hZT, ?_⟩
  have hN_smooth : ContDiffAt ℝ ∞ (unitNormal φ) x := contDiffAt_unitNormal hU hφ hx hreg
  have hdN_diff : DifferentiableAt ℝ (fderiv ℝ (unitNormal φ)) x :=
    (hN_smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hX_diff : DifferentiableAt ℝ X x :=
    (hX.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hY_diff : DifferentiableAt ℝ Y x :=
    (hY.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hAX_diff : DifferentiableAt ℝ (fun y => shapeOp φ y (X y)) x := by
    have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ (unitNormal φ) y (X y)) x :=
      (hdN_diff.hasFDerivAt.clm_apply hX_diff.hasFDerivAt).differentiableAt
    simpa [shapeOp] using h1.neg
  let μ : E n → ℝ := fun y => ⟪shapeOp φ y (X y), X y⟫ / ⟪X y, X y⟫
  have hXX_ne : ⟪X x, X x⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hXx)
  have hμ_diff : DifferentiableAt ℝ μ x := by
    have hnum : DifferentiableAt ℝ (fun y => ⟪shapeOp φ y (X y), X y⟫) x :=
      hAX_diff.inner ℝ hX_diff
    have hden : DifferentiableAt ℝ (fun y => ⟪X y, X y⟫) x :=
      hX_diff.inner ℝ hX_diff
    have hinv : DifferentiableAt ℝ (fun y => (⟪X y, X y⟫)⁻¹) x :=
      (differentiableAt_inv hXX_ne).comp x hden
    have hmul : DifferentiableAt ℝ (fun y => ⟪shapeOp φ y (X y), X y⟫ * (⟪X y, X y⟫)⁻¹) x :=
      hnum.mul hinv
    simpa [μ, div_eq_mul_inv] using hmul
  have hμ_eq : ∀ᶠ y in 𝓝 x, y ∈ U → φ y = 0 → μ y = lam y := by
    have hne : ∀ᶠ y in 𝓝 x, X y ≠ 0 :=
      hX_diff.continuousAt.eventually_ne hXx
    filter_upwards [hne] with y hyX hyU hyφ
    have hAXy : shapeOp φ y (X y) = lam y • X y :=
      (mem_eigenspace_iff.mp (hXE y hyU hyφ)).2
    have hny : ‖X y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hyX)
    simp only [μ, hAXy, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    exact mul_div_cancel_right₀ (lam y) hny
  have hμx : μ x = lam x := by
    have hAXx : shapeOp φ x (X x) = lam x • X x :=
      (mem_eigenspace_iff.mp (hXE x hx hφx)).2
    have hnx : ‖X x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hXx)
    simp only [μ, hAXx, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    exact mul_div_cancel_right₀ (lam x) hnx
  obtain ⟨γX, hγX0, hγX', hγXM⟩ :=
    exists_curve_in_M hU hφ hx hφx hreg (mem_eigenspace_iff.mp (hXE x hx hφx)).1
  obtain ⟨γY, hγY0, hγY', hγYM⟩ :=
    exists_curve_in_M hU hφ hx hφx hreg (mem_eigenspace_iff.mp (hYE x hx hφx)).1
  have hNY_fderiv := (hdN_diff.hasFDerivAt.clm_apply hY_diff.hasFDerivAt).neg
  have hNX_fderiv := (hdN_diff.hasFDerivAt.clm_apply hX_diff.hasFDerivAt).neg
  have hμY_fderiv := hμ_diff.hasFDerivAt.smul hY_diff.hasFDerivAt
  have hμX_fderiv := hμ_diff.hasFDerivAt.smul hX_diff.hasFDerivAt
  have hLHS_Y : HasDerivAt (fun t => shapeOp φ (γX t) (Y (γX t)))
      (-(fderiv ℝ (unitNormal φ) x (fderiv ℝ Y x (X x)) +
        fderiv ℝ (fderiv ℝ (unitNormal φ)) x (X x) (Y x))) 0 := by
    have h := (hγX0 ▸ hNY_fderiv).comp_hasDerivAt 0 hγX'
    simpa [shapeOp, Function.comp_def, hγX0] using h
  have hRHS_Y : HasDerivAt (fun t => μ (γX t) • Y (γX t))
      (μ x • fderiv ℝ Y x (X x) + (fderiv ℝ μ x (X x)) • Y x) 0 := by
    have h := (hγX0 ▸ hμY_fderiv).comp_hasDerivAt 0 hγX'
    simpa [Function.comp_def, hγX0] using h
  have hLHS_X : HasDerivAt (fun t => shapeOp φ (γY t) (X (γY t)))
      (-(fderiv ℝ (unitNormal φ) x (fderiv ℝ X x (Y x)) +
        fderiv ℝ (fderiv ℝ (unitNormal φ)) x (Y x) (X x))) 0 := by
    have h := (hγY0 ▸ hNX_fderiv).comp_hasDerivAt 0 hγY'
    simpa [shapeOp, Function.comp_def, hγY0] using h
  have hRHS_X : HasDerivAt (fun t => μ (γY t) • X (γY t))
      (μ x • fderiv ℝ X x (Y x) + (fderiv ℝ μ x (Y x)) • X x) 0 := by
    have h := (hγY0 ▸ hμX_fderiv).comp_hasDerivAt 0 hγY'
    simpa [Function.comp_def, hγY0] using h
  have heq_Y_ev : (fun t => μ (γX t) • Y (γX t)) =ᶠ[𝓝 0]
      (fun t => shapeOp φ (γX t) (Y (γX t))) := by
    have hμ_γX : ∀ᶠ t in 𝓝 0, γX t ∈ U → φ (γX t) = 0 → μ (γX t) = lam (γX t) :=
      hγX'.continuousAt.tendsto.eventually (by simpa [hγX0] using hμ_eq)
    filter_upwards [hγXM, hμ_γX] with t ⟨htU, htφ⟩ htμ
    rw [htμ htU htφ]
    exact (mem_eigenspace_iff.mp (hYE (γX t) htU htφ)).2.symm
  have heq_X_ev : (fun t => μ (γY t) • X (γY t)) =ᶠ[𝓝 0]
      (fun t => shapeOp φ (γY t) (X (γY t))) := by
    have hμ_γY : ∀ᶠ t in 𝓝 0, γY t ∈ U → φ (γY t) = 0 → μ (γY t) = lam (γY t) :=
      hγY'.continuousAt.tendsto.eventually (by simpa [hγY0] using hμ_eq)
    filter_upwards [hγYM, hμ_γY] with t ⟨htU, htφ⟩ htμ
    rw [htμ htU htφ]
    exact (mem_eigenspace_iff.mp (hXE (γY t) htU htφ)).2.symm
  have eqY := (hLHS_Y.congr_of_eventuallyEq heq_Y_ev).unique hRHS_Y
  have eqX := (hLHS_X.congr_of_eventuallyEq heq_X_ev).unique hRHS_X
  have hsymN : fderiv ℝ (fderiv ℝ (unitNormal φ)) x (X x) (Y x) =
      fderiv ℝ (fderiv ℝ (unitNormal φ)) x (Y x) (X x) :=
    hN_smooth.isSymmSndFDerivAt
      (by simpa [minSmoothness_of_isRCLikeNormedField] using
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) (X x) (Y x)
  let Z : E n := lieBracket X Y x
  let W : E n := (fderiv ℝ μ x (X x)) • Y x - (fderiv ℝ μ x (Y x)) • X x
  have hAZ : shapeOp φ x Z - lam x • Z = W := by
    have hsub := congrArg₂ (· - ·) eqY eqX
    rw [hsymN, hμx] at hsub
    have h1 :
        (-(fderiv ℝ (unitNormal φ) x (fderiv ℝ Y x (X x)) +
            fderiv ℝ (fderiv ℝ (unitNormal φ)) x (Y x) (X x))) -
        (-(fderiv ℝ (unitNormal φ) x (fderiv ℝ X x (Y x)) +
            fderiv ℝ (fderiv ℝ (unitNormal φ)) x (Y x) (X x))) =
        shapeOp φ x Z := by
      simp only [shapeOp, Z, lieBracket, map_sub]
      abel
    rw [h1] at hsub
    have h2 :
        (lam x • fderiv ℝ Y x (X x) + (fderiv ℝ μ x (X x)) • Y x) -
        (lam x • fderiv ℝ X x (Y x) + (fderiv ℝ μ x (Y x)) • X x) =
        W + lam x • Z := by
      simp only [W, Z, lieBracket, smul_sub]
      abel
    rw [h2] at hsub
    rw [hsub, add_sub_cancel_right]
  have hWE : W ∈ eigenspace φ (lam x) x :=
    Submodule.sub_mem _
      (Submodule.smul_mem _ _ (hYE x hx hφx))
      (Submodule.smul_mem _ _ (hXE x hx hφx))
  have ⟨hWT, hAW⟩ := mem_eigenspace_iff.mp hWE
  have hWW : ⟪W, W⟫ = 0 := by
    calc ⟪W, W⟫
        = ⟪shapeOp φ x Z - lam x • Z, W⟫ := by rw [hAZ]
      _ = ⟪shapeOp φ x Z, W⟫ - lam x * ⟪Z, W⟫ := by rw [inner_sub_left, inner_smul_left]; simp
      _ = ⟪Z, shapeOp φ x W⟫ - lam x * ⟪Z, W⟫ := by
            rw [shapeOp_symmetric hU hφ hx hreg hZT hWT]
      _ = ⟪Z, lam x • W⟫ - lam x * ⟪Z, W⟫ := by rw [hAW]
      _ = 0 := by rw [inner_smul_right]; ring
  have hW0 : W = 0 := inner_self_eq_zero.mp hWW
  rw [hW0, sub_eq_zero] at hAZ
  exact hAZ

end OMA.S_mo_467112.Proof

theorem OMA.solution : type_of% @OMA.S_mo_467112.main := by
  intro n _ U hU φ hφ M _ _ hreg k lam m _ _ _ _ i X Y hX hY hXE hYE x hxM
  rcases hxM with ⟨hxU, hφx⟩
  have hXE' : ∀ y ∈ U, φ y = 0 → X y ∈ OMA.S_mo_467112.eigenspace φ (lam i y) y :=
    fun y hyU hyφ => hXE y ⟨hyU, hyφ⟩
  have hYE' : ∀ y ∈ U, φ y = 0 → Y y ∈ OMA.S_mo_467112.eigenspace φ (lam i y) y :=
    fun y hyU hyφ => hYE y ⟨hyU, hyφ⟩
  by_cases hXx : X x ≠ 0
  · exact OMA.S_mo_467112.Proof.lieBracket_mem_eigenspace_of_ne_zero
      hU hφ hxU hφx (hreg x ⟨hxU, hφx⟩) hX hY hXE' hYE' hXx
  · replace hXx : X x = 0 := not_ne_iff.mp hXx
    by_cases hYx : Y x ≠ 0
    · have hYX := OMA.S_mo_467112.Proof.lieBracket_mem_eigenspace_of_ne_zero
        hU hφ hxU hφx (hreg x ⟨hxU, hφx⟩) hY hX hYE' hXE' hYx
      have hneg : OMA.S_mo_467112.lieBracket X Y x = -OMA.S_mo_467112.lieBracket Y X x := by
        simp [OMA.S_mo_467112.lieBracket]
      rw [hneg]
      exact Submodule.neg_mem _ hYX
    · replace hYx : Y x = 0 := not_ne_iff.mp hYx
      have h0 : OMA.S_mo_467112.lieBracket X Y x = 0 := by
        simp [OMA.S_mo_467112.lieBracket, hXx, hYx]
      rw [h0]
      exact Submodule.zero_mem _
