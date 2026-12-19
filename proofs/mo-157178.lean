import OMAStatements.S_mo_157178

namespace MO157178

open scoped Manifold ContDiff Topology Matrix
open OMA.S_mo_157178 (adjoint)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
variable [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem conjugation_smooth (g : G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun h : G => g * h * g⁻¹) :=
  (contMDiff_mul_right (I := 𝓘(ℝ, E)) (a := g⁻¹)).comp
    (contMDiff_mul_left (I := 𝓘(ℝ, E)) (a := g))

theorem adjoint_one :
    adjoint (E := E) (1 : G) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) := by
  unfold adjoint
  have h : (fun x : G => 1 * x * (1 : G)⁻¹) = id := by
    funext x
    simp
  rw [h, mfderiv_id]

theorem adjoint_mul (g k : G) :
    adjoint (E := E) (g * k) = (adjoint (E := E) g).comp (adjoint (E := E) k) := by
  let c (a : G) (h : G) := a * h * a⁻¹
  have hc : c (g * k) = c g ∘ c k := by
    funext h
    simp [c, mul_assoc]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c (g * k)) 1 = _
  rw [hc]
  have hk : c k 1 = (1 : G) := by simp [c]
  ext v
  exact mfderiv_comp_apply_of_eq (f := c k) (g := c g) (x := (1 : G)) (y := (1 : G))
    ((conjugation_smooth (E := E) g).mdifferentiable (by simp) 1)
    ((conjugation_smooth (E := E) k).mdifferentiable (by simp) 1) hk v

theorem adjoint_inverse_comp (g : G) :
    (adjoint (E := E) g⁻¹).comp (adjoint (E := E) g) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) := by
  rw [← adjoint_mul, inv_mul_cancel, adjoint_one]

noncomputable def adjointOperator (g : G) : E →L[ℝ] E :=
  adjoint (E := E) g

theorem adjoint_smooth :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (adjointOperator (E := E) (G := G)) := by
  intro g
  let c (a b : G) := a * b * a⁻¹
  have hc : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (Function.uncurry c) := by
    have hi : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : G × G => p.1⁻¹) :=
      ContMDiff.comp (contMDiff_inv (I := 𝓘(ℝ, E)) ∞) contMDiff_fst
    exact (contMDiff_fst.mul contMDiff_snd).mul hi
  have h := hc.contMDiffAt.mfderiv c (fun _ : G => (1 : G))
    (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ : G => (1 : G)) g)
    (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have heq : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun _ : G => (1 : G)) (fun x => c x 1)
      (fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c x) 1) g =
      adjointOperator (E := E) (G := G) := by
    funext x
    have hc1 : (fun x : G => c x 1) = fun _ => 1 := by
      funext a
      simp [c]
    rw [hc1]
    have hx : (1 : G) ∈ (chartAt E (1 : G)).source := mem_chart_source E 1
    erw [inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (fun _ : G => (1 : G)) (fun _ : G => (1 : G))
      (fun a : G => adjointOperator (E := E) a) (x₀ := g) (x := x) hx hx]
    apply ContinuousLinearMap.ext
    intro v
    change (tangentBundleCore 𝓘(ℝ, E) G).coordChange (achart E (1 : G))
      (achart E (1 : G)) (1 : G)
      ((adjointOperator (E := E) x)
        ((tangentBundleCore 𝓘(ℝ, E) G).coordChange (achart E (1 : G))
          (achart E (1 : G)) (1 : G) v)) = _
    have hbase : (1 : G) ∈ (tangentBundleCore 𝓘(ℝ, E) G).baseSet (achart E (1 : G)) := hx
    have hself := (tangentBundleCore 𝓘(ℝ, E) G).coordChange_self (achart E (1 : G)) (1 : G) hbase
    simp only [hself]
  rw [← heq]
  exact h

noncomputable def infinitesimalAdjoint :
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] (E →L[ℝ] E) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (adjointOperator (E := E) (G := G)) 1

theorem infinitesimalAdjoint_conj (g : G) (X : TangentSpace 𝓘(ℝ, E) (1 : G)) :
    infinitesimalAdjoint (G := G) (adjointOperator (E := E) g X) =
      (adjointOperator (E := E) g).comp
        ((infinitesimalAdjoint (G := G) X).comp (adjointOperator (E := E) g⁻¹)) := by
  let ρ := adjointOperator (E := E) (G := G)
  let c (h : G) := g * h * g⁻¹
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E E (ρ g)).comp
      ((ContinuousLinearMap.compL ℝ E E E).flip (ρ g⁻¹))
  have hc : c 1 = (1 : G) := by simp [c]
  have hfun : ρ ∘ c = L ∘ ρ := by
    funext h
    change adjoint (E := E) (g * h * g⁻¹) =
      (adjoint (E := E) g).comp ((adjoint (E := E) h).comp (adjoint (E := E) g⁻¹))
    rw [mul_assoc, adjoint_mul, adjoint_mul]
  have hρ := (adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp)
  have hc' := (conjugation_smooth (E := E) g).mdifferentiable (by simp)
  change infinitesimalAdjoint (G := G) (ρ g X) = L (infinitesimalAdjoint (G := G) X)
  have hleft :
      infinitesimalAdjoint (G := G) (ρ g X) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (ρ ∘ c) 1 X :=
    (mfderiv_comp_apply_of_eq (f := c) (g := ρ) (x := (1 : G)) (y := (1 : G))
      (hρ 1) (hc' 1) hc X).symm
  rw [hleft, hfun]
  have hL : HasFDerivAt L L (ρ 1) := L.hasFDerivAt
  have hr := mfderiv_comp_apply (f := ρ) (g := L) (x := (1 : G))
    hL.hasMFDerivAt.mdifferentiableAt (hρ 1) X
  erw [hr, hL.hasMFDerivAt.mfderiv]
  rfl

theorem adjoint_derivative_left_translate (g : G) (X : TangentSpace 𝓘(ℝ, E) (1 : G)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E)
        (fun h => adjointOperator (E := E) (g * h)) 1 X =
      (adjointOperator (E := E) g).comp (infinitesimalAdjoint (G := G) X) := by
  let ρ := adjointOperator (E := E) (G := G)
  let L := ContinuousLinearMap.compL ℝ E E E (ρ g)
  have heq : (fun h : G => ρ (g * h)) = L ∘ ρ := by
    funext h
    exact adjoint_mul (E := E) g h
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (fun h : G => ρ (g * h)) 1 X = _
  rw [heq]
  have hL : HasFDerivAt L L (ρ 1) := L.hasFDerivAt
  have hρ := (adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp)
  have hr := mfderiv_comp_apply (f := ρ) (g := L) (x := (1 : G))
    hL.hasMFDerivAt.mdifferentiableAt (hρ 1) X
  erw [hr, hL.hasMFDerivAt.mfderiv]
  rfl

theorem derivative_mul_at_identity (X Y : E) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (fun p : G × G => p.1 * p.2) (1, 1) (X, Y) = X + Y := by
  have hm := (contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞) (G := G)).mdifferentiable
    (by simp) ((1 : G), (1 : G))
  have hl : (fun z : G => z * 1) = id := by funext z; simp
  have hr : (fun z : G => 1 * z) = id := by funext z; simp
  have h := mfderiv_prod_eq_add_apply (v := ((X, Y) : E × E)) hm
  erw [hl, hr, mfderiv_id] at h
  exact h

private theorem derivative_product_at_identity {f h : G → G}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f 1)
    (hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) h 1)
    (hf1 : f 1 = 1) (hh1 : h 1 = 1) (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => f x * h x) 1 X =
      @Add.add E _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 1 X)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h 1 X) := by
  let m (p : G × G) := p.1 * p.2
  let p (x : G) := (f x, h x)
  have hp : p 1 = ((1 : G), (1 : G)) := by simp [p, hf1, hh1]
  have hm := (contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞) (G := G)).mdifferentiable
    (by simp) ((1 : G), (1 : G))
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (m ∘ p) 1 X = _
  have hcomp := mfderiv_comp_apply_of_eq (f := p) (g := m) (x := (1 : G))
    hm (hf.prodMk hh) hp X
  erw [hcomp]
  erw [mfderiv_prodMk hf hh]
  exact derivative_mul_at_identity (G := G) _ _

theorem derivative_inv_at_identity (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h⁻¹) 1 X = -X := by
  have hi := (contMDiff_inv (I := 𝓘(ℝ, E)) ∞ (G := G)).mdifferentiable (by simp) (1 : G)
  have h := derivative_product_at_identity (f := id) (h := fun h : G => h⁻¹)
    mdifferentiableAt_id hi rfl (by simp) X
  have hconst : (fun h : G => id h * h⁻¹) = fun _ => 1 := by funext h; simp
  erw [hconst, mfderiv_const, mfderiv_id] at h
  change (0 : E) = X + _ at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem derivative_commutator_second (g : G) (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h * g⁻¹ * h⁻¹) 1 X =
      adjointOperator (E := E) g X - X := by
  have hc := (conjugation_smooth (E := E) g).mdifferentiable (by simp) 1
  have hi := (contMDiff_inv (I := 𝓘(ℝ, E)) ∞ (G := G)).mdifferentiable (by simp) (1 : G)
  have hp := derivative_product_at_identity hc hi (by simp) (by simp) X
  erw [hp, derivative_inv_at_identity]
  exact (sub_eq_add_neg _ _).symm

theorem derivative_commutator_first (g : G) (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h * g * h⁻¹ * g⁻¹) 1 X =
      X - adjointOperator (E := E) g X := by
  let c (h : G) := g * h * g⁻¹ * h⁻¹
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    (conjugation_smooth (E := E) g).mul (contMDiff_inv (I := 𝓘(ℝ, E)) ∞)
  have hc1 : c 1 = (1 : G) := by simp [c]
  have hi := (contMDiff_inv (I := 𝓘(ℝ, E)) ∞ (G := G)).mdifferentiable (by simp) (1 : G)
  have heq : (fun h : G => h * g * h⁻¹ * g⁻¹) = Inv.inv ∘ c := by
    funext h
    simp [c, mul_assoc]
  have hd := mfderiv_comp_apply_of_eq (f := c) (g := Inv.inv) (x := (1 : G)) (y := (1 : G))
    hi (hc.mdifferentiable (by simp) 1) hc1 X
  erw [heq, hd, derivative_inv_at_identity]
  change -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h * g⁻¹ * h⁻¹) 1 X : E) = _
  erw [derivative_commutator_second]
  exact neg_sub _ _

private theorem left_translate_invariantField (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    (g h : G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => g * k) h
        (mulInvariantVectorField X h) = mulInvariantVectorField X (g * h) := by
  have heq : (fun k : G => (g * h) * k) =
      (fun k : G => g * k) ∘ (fun k : G => h * k) := by
    funext k
    simp [mul_assoc]
  have hg := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := g)).mdifferentiable
    (by simp) h
  have hh := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := h)).mdifferentiable
    (by simp) 1
  unfold mulInvariantVectorField
  rw [heq]
  exact (mfderiv_comp_apply_of_eq (x := (1 : G)) (y := h) hg hh (mul_one h) X).symm

theorem integralCurveOn_left_translate (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {γ : ℝ → G} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (mulInvariantVectorField X) s)
    (g : G) :
    IsMIntegralCurveOn (fun t => g * γ t) (mulInvariantVectorField X) s := by
  intro t ht
  have hg := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := g)).mdifferentiable
    (by simp) (γ t)
  have hc := hg.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  have hd : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => g * k) (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (g * γ t)) := by
    apply ContinuousLinearMap.ext
    intro u
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => g * k) (γ t)
      (u • mulInvariantVectorField X (γ t)) = u • mulInvariantVectorField X (g * γ t)
    rw [map_smul, left_translate_invariantField]
  erw [hd] at hc
  exact hc

private theorem invariantField_smooth_one (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun x : G => (⟨x, mulInvariantVectorField X x⟩ : TangentBundle 𝓘(ℝ, E) G)) := by
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ ⊤ from le_top))
  exact (contMDiff_mulInvariantVectorField X).of_le (by simp)

theorem exists_invariantIntegralCurve [T2Space G] [CompleteSpace E]
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ IsMIntegralCurve γ (mulInvariantVectorField X) := by
  have hv := invariantField_smooth_one X
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (t₀ := 0) (x₀ := (1 : G)) (v := mulInvariantVectorField X) hv.contMDiffAt
  obtain ⟨ε, hε, hball⟩ := isMIntegralCurveAt_iff'.mp hγ
  have hI : IsMIntegralCurveOn γ (mulInvariantVectorField X) (Set.Ioo (-ε) ε) := by
    simpa [Real.ball_eq_Ioo] using hball
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε _ (1 : G)
  intro x
  exact ⟨fun t => x * γ t, by simp [h0], integralCurveOn_left_translate X hI x⟩

theorem invariantIntegralCurve_add [T2Space G] (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {γ : ℝ → G} (h0 : γ 0 = 1) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X))
    (s t : ℝ) :
    γ (s + t) = γ s * γ t := by
  have hleft : IsMIntegralCurve (fun u => γ s * γ u) (mulInvariantVectorField X) :=
    isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      (integralCurveOn_left_translate X (hγ.isMIntegralCurveOn Set.univ) (γ s))
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (invariantField_smooth_one X) (hγ.comp_add s) hleft (by simp [h0])
  simpa only [Function.comp_apply, add_comm t s] using congrFun heq t

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem invariantIntegralCurve_initial_derivative
    (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {γ : ℝ → G} (h0 : γ 0 = 1) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight X) := by
  have h := hγ 0
  have hv : mulInvariantVectorField X (γ 0) = X := by
    erw [h0]
    unfold mulInvariantVectorField
    have hfun : (fun k : G => 1 * k) = id := by funext k; simp
    erw [hfun, mfderiv_id]
    rfl
  erw [hv] at h
  exact h

theorem invariantIntegralCurve_adjoint_fixed [T2Space G]
    (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {γ : ℝ → G} (h0 : γ 0 = 1) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) (t : ℝ) :
    adjointOperator (E := E) (γ t) X = X := by
  let c (g : G) := γ t * g * (γ t)⁻¹
  have heq : c ∘ γ = γ := by
    funext u
    have hu : γ t * γ u = γ u * γ t := by
      rw [← invariantIntegralCurve_add X h0 hγ, ← invariantIntegralCurve_add X h0 hγ,
        add_comm t u]
    change γ t * γ u * (γ t)⁻¹ = γ u
    rw [hu, mul_assoc, mul_inv_cancel, mul_one]
  have hX := invariantIntegralCurve_initial_derivative X h0 hγ
  have hdc := (conjugation_smooth (E := E) (γ t)).mdifferentiable (by simp) (1 : G)
  have hd := mfderiv_comp_apply_of_eq (f := γ) (g := c) (x := (0 : ℝ)) (y := (1 : G))
    hdc hX.mdifferentiableAt h0 (1 : ℝ)
  erw [heq, hX.mfderiv] at hd
  have hone : ((1 : ℝ →L[ℝ] ℝ).smulRight X) 1 = X := by
    change (1 : ℝ) • X = X
    exact one_smul ℝ X
  erw [hone] at hd
  exact hd.symm

theorem infinitesimalAdjoint_self [T2Space G] [CompleteSpace E]
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    infinitesimalAdjoint (G := G) X X = 0 := by
  obtain ⟨γ, h0, hγ⟩ := exists_invariantIntegralCurve X
  let ρ := adjointOperator (E := E) (G := G)
  let L : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E X
  have heq : L ∘ (ρ ∘ γ) = fun _ => X := by
    funext t
    exact invariantIntegralCurve_adjoint_fixed X h0 hγ t
  have hX := invariantIntegralCurve_initial_derivative X h0 hγ
  have hρ := (adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp)
  have hL : HasFDerivAt L L (ρ (γ 0)) := L.hasFDerivAt
  have hchain := hL.hasMFDerivAt.comp 0
    ((hρ (γ 0)).hasMFDerivAt.comp 0 hX)
  have hzero := hchain.mfderiv
  erw [heq, mfderiv_const] at hzero
  have happly := congrArg (fun A : ℝ →L[ℝ] E => A 1) hzero
  have hone : ((1 : ℝ →L[ℝ] ℝ).smulRight X) 1 = X := by
    change (1 : ℝ) • X = X
    exact one_smul ℝ X
  change (0 : E) = L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ρ (γ 0)
    (((1 : ℝ →L[ℝ] ℝ).smulRight X) 1)) at happly
  erw [hone, h0] at happly
  exact happly.symm

theorem infinitesimalAdjoint_antisymm [T2Space G] [CompleteSpace E]
    (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    infinitesimalAdjoint (G := G) X Y = -infinitesimalAdjoint (G := G) Y X := by
  have h := infinitesimalAdjoint_self (G := G) (X + Y)
  have hadd := map_add (infinitesimalAdjoint (G := G)) X Y
  erw [hadd, add_apply, map_add, map_add,
    infinitesimalAdjoint_self, infinitesimalAdjoint_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem representation_derivative_injective [T2Space G] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : G → F →L[ℝ] F) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ∞ ρ)
    (hmul : ∀ g h : G, ρ (g * h) = (ρ g).comp (ρ h))
    (hkernel : ∀ᶠ g in 𝓝 (1 : G), ρ g = ρ 1 → g = 1) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ρ (1 : G)) := by
  apply (injective_iff_map_eq_zero _).2
  intro X hX
  obtain ⟨γ, h0, hγ⟩ := exists_invariantIntegralCurve X
  let η := ρ ∘ γ
  have hγ0 := invariantIntegralCurve_initial_derivative X h0 hγ
  have hq := (hρ.mdifferentiable (by simp) (γ 0)).hasMFDerivAt.comp 0 hγ0
  have hq' : HasFDerivAt η
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ρ (γ 0)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight X)) 0 := hq.hasFDerivAt
  have hη0 : HasFDerivAt η (0 : ℝ →L[ℝ] (F →L[ℝ] F)) 0 := by
    have hz : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ρ (γ 0)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight X) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ρ (γ 0) (u • X) = 0
      erw [h0, map_smul, hX, smul_zero]
    erw [hz] at hq'
    exact hq'
  have hηd (t : ℝ) : HasFDerivAt η (0 : ℝ →L[ℝ] (F →L[ℝ] F)) t := by
    let L := ContinuousLinearMap.compL ℝ F F F (η t)
    have hshift : HasDerivAt (fun u : ℝ => u - t) 1 t :=
      (hasDerivAt_id t).sub_const t
    have ht0 : HasFDerivAt η (0 : ℝ →L[ℝ] (F →L[ℝ] F)) ((fun u : ℝ => u - t) t) := by simpa using hη0
    have hs := ht0.comp (f := fun u : ℝ => u - t) t hshift.hasFDerivAt
    have ht := L.hasFDerivAt.comp t hs
    have heq : L ∘ (η ∘ (fun u => u - t)) = η := by
      funext u
      change (ρ (γ t)).comp (ρ (γ (u - t))) = ρ (γ u)
      rw [← hmul, ← invariantIntegralCurve_add X h0 hγ]
      congr 2
      ring
    rw [heq, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at ht
    exact ht
  have hη (t : ℝ) : η t = ρ 1 := by
    have he := is_const_of_fderiv_eq_zero (fun t => (hηd t).differentiableAt)
      (fun t => (hηd t).fderiv) t 0
    simpa [η, h0] using he
  have hnear : γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : G)) := by
    have hc : ContinuousAt γ 0 := hγ.continuous.continuousAt
    have hk : ∀ᶠ g in 𝓝 (γ 0), ρ g = ρ 1 → g = 1 := by simpa [h0] using hkernel
    filter_upwards [hc.eventually hk] with t ht
    exact ht (hη t)
  have he := hnear.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
  erw [hγ0.mfderiv, mfderiv_const] at he
  have hp := congrArg (fun A : ℝ →L[ℝ] E => A 1) he
  change (1 : ℝ) • (X : E) = 0 at hp
  simpa using hp

theorem representation_derivative_injective_of_discrete [T2Space G] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : G → F →L[ℝ] F) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ∞ ρ)
    (hmul : ∀ g h : G, ρ (g * h) = (ρ g).comp (ρ h))
    (hkernel : IsDiscrete {g : G | ρ g = ρ 1}) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ρ (1 : G)) := by
  apply representation_derivative_injective ρ hρ hmul
  have hn := hkernel.nhdsWithin (1 : G) rfl
  apply eventually_nhdsWithin_iff.mp
  change ∀ᶠ g in 𝓝[{g : G | ρ g = ρ 1}] (1 : G), g = 1
  rw [hn]
  simp

private theorem hom_map_invariantField (φ : G →* G)
    (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (g : G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ g (mulInvariantVectorField X g) =
      mulInvariantVectorField (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 X) (φ g) := by
  have heq : φ ∘ (fun k : G => g * k) = (fun k : G => φ g * k) ∘ φ := by
    funext k
    exact map_mul φ g k
  have hg (a : G) := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := a)).mdifferentiable
    (by simp) (1 : G)
  have hl := mfderiv_comp_apply_of_eq (f := fun k : G => g * k) (g := φ)
    (x := (1 : G)) (y := g) (hφ g) (hg g) (mul_one g) X
  have hr := mfderiv_comp_apply_of_eq (f := φ) (g := fun k : G => φ g * k)
    (x := (1 : G)) (y := (1 : G)) (hg (φ g)) (hφ 1) (map_one φ) X
  unfold mulInvariantVectorField
  exact hl.symm.trans ((congrArg (fun f : G → G => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 1 X) heq).trans hr)

theorem hom_fixes_invariantIntegralCurve [T2Space G]
    (φ : G →* G) (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    (hX : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 X = X)
    {γ : ℝ → G} (h0 : γ 0 = 1) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) :
    φ ∘ γ = γ := by
  have hcurve : IsMIntegralCurve (φ ∘ γ) (mulInvariantVectorField X) := by
    intro t
    have hc := (hφ (γ t)).hasMFDerivAt.comp t (hγ t)
    have hd : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (φ (γ t))) := by
      apply ContinuousLinearMap.ext
      intro u
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (γ t) (u • mulInvariantVectorField X (γ t)) =
        u • mulInvariantVectorField X (φ (γ t))
      erw [map_smul, hom_map_invariantField φ hφ, hX]
    erw [hd] at hc
    exact hc
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (invariantField_smooth_one X) hcurve hγ (by simp [h0])

theorem derivative_hom_defect_eq_zero (φ : G →* G)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (hφ₁ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G))) (g : G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => φ x * x⁻¹) g = 0 := by
  let d (x : G) := φ x * x⁻¹
  have hd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) d :=
    (hφ.mul (contMDiff_inv (I := 𝓘(ℝ, E)) ∞)).mdifferentiable (by simp)
  have hi := (contMDiff_inv (I := 𝓘(ℝ, E)) ∞ (G := G)).mdifferentiable (by simp) (1 : G)
  have hd₁ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d 1 = 0 := by
    apply ContinuousLinearMap.ext
    intro X
    have hp := derivative_product_at_identity (hφ.mdifferentiable (by simp) 1) hi
      (map_one φ) (by simp) X
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d 1 X = 0
    erw [hp, hφ₁, derivative_inv_at_identity]
    exact add_neg_cancel (X : E)
  let L (a x : G) := a * x
  let R (x : G) := φ g * x * g⁻¹
  have hL (a x : G) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (L a) x :=
    (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := a)).mdifferentiable (by simp) x
  have hR : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) R :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := g⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (a := φ g))).mdifferentiable (by simp)
  have heq : d = (R ∘ d) ∘ L g⁻¹ := by
    funext x
    simp [d, R, L, mul_assoc]
  have hg : L g⁻¹ g = 1 := inv_mul_cancel g
  have hRd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (R ∘ d) 1 = 0 := by
    rw [mfderiv_comp _ (hR (d 1)) (hd 1)]
    erw [hd₁]
    exact ContinuousLinearMap.comp_zero _
  apply ContinuousLinearMap.ext
  intro X
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d g X = 0
  erw [heq]
  have hc := mfderiv_comp_apply_of_eq (f := L g⁻¹) (g := R ∘ d) (x := g)
    (y := (1 : G)) (hR.comp hd 1) (hL g⁻¹ g) hg X
  erw [hc, hRd]
  rfl

omit [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] in
theorem eventually_eq_of_mfderiv_eq_zero [IsManifold 𝓘(ℝ, E) 1 G]
    (f : G → G) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) f)
    (hz : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x = 0) (a : G) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  let I := 𝓘(ℝ, E)
  let u := extChartAt I a
  let v := extChartAt I (f a)
  let z := u a
  let F : E → E := v ∘ f ∘ u.symm
  have ha : a ∈ u.source := mem_extChartAt_source a
  have hfa : f a ∈ v.source := mem_extChartAt_source (f a)
  have hzU : z ∈ u.target := u.map_source ha
  have huz : u.symm z = a := u.left_inv ha
  have hcv : ContinuousAt (f ∘ u.symm) z :=
    hf.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' hzU)
  have hsource : (f ∘ u.symm) z ∈ v.source := by simpa [Function.comp_def, huz] using hfa
  have hU : u.target ∩ (f ∘ u.symm) ⁻¹' v.source ∈ 𝓝 z := by
    refine Filter.inter_mem ((isOpen_extChartAt_target a).mem_nhds hzU) ?_
    exact hcv.preimage_mem_nhds ((show IsOpen v.source by simpa [v, extChartAt_source] using (chartAt E (f a)).open_source).mem_nhds hsource)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hD (y : E) (hy : y ∈ Metric.ball z r) : HasFDerivAt F (0 : E →L[ℝ] E) y := by
    have hu := (mdifferentiableWithinAt_extChartAt_symm (hball hy).1).mdifferentiableAt
      (by simp [I] : Set.range I ∈ 𝓝 y)
    have hv : MDifferentiableAt I I v (f (u.symm y)) :=
      mdifferentiableAt_extChartAt (by simpa [v, extChartAt_source] using (hball hy).2)
    have hcomp := hv.hasMFDerivAt.comp y
      ((hf (u.symm y)).hasMFDerivAt.comp y hu.hasMFDerivAt)
    have h' : HasFDerivAt F
        ((mfderiv I I v (f (u.symm y))).comp
          ((mfderiv I I f (u.symm y)).comp (mfderiv I I u.symm y))) y :=
      hcomp.hasFDerivAt
    erw [hz, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at h'
    exact h'
  have heq (y : E) (hy : y ∈ Metric.ball z r) : F y = F z :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
      (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hD x hx).fderiv) hy (Metric.mem_ball_self hr)
  have huBall : u ⁻¹' Metric.ball z r ∈ 𝓝 a :=
    (continuousAt_extChartAt a).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have huOpen : IsOpen u.source := by simpa [u, extChartAt_source] using (chartAt E a).open_source
  filter_upwards [huBall, huOpen.mem_nhds ha] with x hx hxs
  have hh := heq (u x) hx
  have hfx : f x ∈ v.source := by
    have hm := (hball hx).2
    simpa [Function.comp_def, u.left_inv hxs] using hm
  apply v.injOn hfx hfa
  simpa [F, Function.comp_def, u.left_inv hxs, huz] using hh

theorem hom_eq_id_of_derivative_eq_id [ConnectedSpace G] (φ : G →* G)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (hφ₁ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G))) :
    φ = MonoidHom.id G := by
  let d (x : G) := φ x * x⁻¹
  have hd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) d :=
    (hφ.mul (contMDiff_inv (I := 𝓘(ℝ, E)) ∞)).mdifferentiable (by simp)
  have he := eventually_eq_of_mfderiv_eq_zero d hd
    (derivative_hom_defect_eq_zero φ hφ hφ₁) (1 : G)
  let K := φ.eqLocus (MonoidHom.id G)
  have hK : (K : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [he] with g hg
    change φ g = g
    have hu : φ g * g⁻¹ = 1 := by simpa [d] using hg
    exact (mul_inv_eq_one.mp hu)
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) ∞
  have ho := K.isOpen_of_mem_nhds hK
  have htop : (K : Set G) = Set.univ :=
    (show IsClopen (K : Set G) from ⟨K.isClosed_of_isOpen ho, ho⟩).eq_univ ⟨1, K.one_mem⟩
  ext g
  have hm : g ∈ (K : Set G) := htop ▸ Set.mem_univ g
  exact hm

theorem adjoint_eq_id_iff_mem_center [ConnectedSpace G] (g : G) :
    adjointOperator (E := E) g = ContinuousLinearMap.id ℝ E ↔ g ∈ Subgroup.center G := by
  constructor
  · intro hg
    let φ := (MulAut.conj g).toMonoidHom
    have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := conjugation_smooth (E := E) g
    have hφ₁ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) := hg
    have h := hom_eq_id_of_derivative_eq_id φ hφ hφ₁
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hx : g * x * g⁻¹ = x := congrFun (congrArg (fun f : G →* G => (f : G → G)) h) x
    exact ((mul_inv_eq_iff_eq_mul).mp hx).symm
  · intro hg
    have heq : (fun h : G => g * h * g⁻¹) = id := by
      funext h
      rw [← Subgroup.mem_center_iff.mp hg h, mul_assoc, mul_inv_cancel, mul_one]
      rfl
    unfold adjointOperator adjoint
    erw [heq, mfderiv_id]
    rfl

theorem infinitesimalAdjoint_injective [T2Space G] [CompleteSpace E]
    (hs : OMA.S_mo_157178.IsSimpleLieGroup G) :
    Function.Injective (infinitesimalAdjoint (E := E) (G := G)) := by
  let _ : ConnectedSpace G := hs.1
  let ρ := adjointOperator (E := E) (G := G)
  have heq : {g : G | ρ g = ρ 1} = (Subgroup.center G : Set G) := by
    ext g
    change ρ g = ρ 1 ↔ g ∈ Subgroup.center G
    have h1 : ρ 1 = ContinuousLinearMap.id ℝ E := adjoint_one
    rw [h1]
    exact adjoint_eq_id_iff_mem_center g
  have hc : IsClosed (Subgroup.center G : Set G) := by
    rw [← heq]
    exact isClosed_eq adjoint_smooth.continuous continuous_const
  have ht : Subgroup.center G ≠ ⊤ := by
    obtain ⟨x, y, hxy⟩ := hs.2.1
    intro h
    have hy : y ∈ Subgroup.center G := h ▸ Subgroup.mem_top y
    exact hxy ((Subgroup.mem_center_iff.mp hy) x)
  obtain hdisc | htop := hs.2.2 (Subgroup.center G) ⟨inferInstance, hc⟩
  · apply representation_derivative_injective_of_discrete ρ adjoint_smooth
    · exact adjoint_mul (E := E)
    · rw [heq]
      exact isDiscrete_iff_discreteTopology.mpr hdisc
  · exact (ht htop).elim

private noncomputable def continuousBilinForm [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let L : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  LinearMap.toContinuousLinearMap (L.toLinearMap.comp B)

theorem bilinForm_continuous [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) :
    Continuous (fun p : E × E => B p.1 p.2) :=
  (continuousBilinForm B).continuous₂


section HaarForm

open MeasureTheory

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable (μ : Measure G) [IsFiniteMeasure μ]
variable (B : LinearMap.BilinForm ℝ E)
variable (hB : Continuous (fun p : E × E => B p.1 p.2))

include hB

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
private theorem adjointForm_continuous (x y : E) :
    Continuous (fun g : G => B (adjointOperator (E := E) g x) (adjointOperator (E := E) g y)) := by
  have ha (v : E) : Continuous (fun g : G => adjointOperator (E := E) g v) :=
    (ContinuousLinearMap.apply ℝ E v).continuous.comp adjoint_smooth.continuous
  exact hB.comp ((ha x).prodMk (ha y))

private theorem adjointForm_integrable (x y : E) :
    Integrable (fun g : G => B (adjointOperator (E := E) g x) (adjointOperator (E := E) g y)) μ :=
  (adjointForm_continuous B hB x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def averageAdjointForm : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ
    (fun x y => ∫ g : G, B (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) ∂μ)
    (by
      intro x₁ x₂ y
      simp only [map_add, LinearMap.add_apply]
      exact integral_add (adjointForm_integrable μ B hB x₁ y) (adjointForm_integrable μ B hB x₂ y))
    (by intro a x y; simp only [map_smul, LinearMap.smul_apply, integral_smul])
    (by
      intro x y₁ y₂
      simp only [map_add]
      exact integral_add (adjointForm_integrable μ B hB x y₁) (adjointForm_integrable μ B hB x y₂))
    (by intro a x y; simp only [map_smul, integral_smul])

theorem averageAdjointForm_invariant [MeasurableMul G] [Measure.IsMulRightInvariant μ] (k : G) (x y : E) :
    averageAdjointForm μ B hB (adjointOperator (E := E) k x) (adjointOperator (E := E) k y) =
      averageAdjointForm μ B hB x y := by
  have hmul (g : G) (v : E) : adjointOperator (E := E) g (adjointOperator (E := E) k v) =
      adjointOperator (E := E) (g * k) v :=
    (congrArg (fun A : E →L[ℝ] E => A v) (adjoint_mul (E := E) g k)).symm
  simp only [averageAdjointForm, LinearMap.mk₂_apply, hmul]
  exact integral_mul_right_eq_self (fun g : G =>
    B (adjointOperator (E := E) g x) (adjointOperator (E := E) g y)) k

theorem averageAdjointForm_symm (hs : B.IsSymm) :
    (averageAdjointForm μ B hB).IsSymm := by
  constructor
  intro x y
  simp only [averageAdjointForm, LinearMap.mk₂_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun g => hs.eq _ _)

theorem averageAdjointForm_pos [Measure.IsOpenPosMeasure μ]
    (hp : ∀ x : E, x ≠ 0 → 0 < B x x) (x : E) (hx : x ≠ 0) :
    0 < averageAdjointForm μ B hB x x := by
  change 0 < ∫ g : G, B (adjointOperator (E := E) g x) (adjointOperator (E := E) g x) ∂μ
  have hg (g : G) : adjointOperator (E := E) g x ≠ 0 := by
    intro he
    have hh := congrArg (fun A : E →L[ℝ] E => A x) (adjoint_inverse_comp (E := E) g)
    change adjointOperator (E := E) g⁻¹ (adjointOperator (E := E) g x) = x at hh
    rw [he, map_zero] at hh
    exact hx hh.symm
  exact integral_pos_of_integrable_nonneg_nonzero (x := (1 : G))
    (adjointForm_continuous B hB x x) (adjointForm_integrable μ B hB x x)
    (fun g => (hp _ (hg g)).le) (hp _ (hg 1)).ne'

end HaarForm

theorem exists_invariant_positive_form [T2Space G] [CompactSpace G] [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hs : B.IsSymm) (hp : ∀ x : E, x ≠ 0 → 0 < B x x) :
    ∃ C : LinearMap.BilinForm ℝ E, C.IsSymm ∧ (∀ x : E, x ≠ 0 → 0 < C x x) ∧
      ∀ (g : G) (x y : E),
        C (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) = C x y := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) ∞
  let μ : MeasureTheory.Measure G := (MeasureTheory.Measure.haar (G := G)).inv
  exact ⟨averageAdjointForm μ B (bilinForm_continuous B),
    averageAdjointForm_symm μ B (bilinForm_continuous B) hs,
    averageAdjointForm_pos μ B (bilinForm_continuous B) hp,
    averageAdjointForm_invariant μ B (bilinForm_continuous B)⟩

theorem invariant_orthogonal_complement [FiniteDimensional ℝ E]
    (C : LinearMap.BilinForm ℝ E) (hs : C.IsSymm) (hp : ∀ x : E, x ≠ 0 → 0 < C x x)
    (hinv : ∀ (g : G) (x y : E),
      C (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) = C x y)
    (W : Submodule ℝ E)
    (hW : ∀ (g : G) (x : E), x ∈ W → adjointOperator (E := E) g x ∈ W) :
    IsCompl W (C.orthogonal W) ∧
      ∀ (g : G) (x : E), x ∈ C.orthogonal W →
        adjointOperator (E := E) g x ∈ C.orthogonal W := by
  constructor
  · apply C.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl
    constructor
    · intro x hx
      apply Subtype.ext
      by_contra hn
      exact (hp (x : E) hn).ne' (hx x)
    · intro x hx
      apply Subtype.ext
      by_contra hn
      exact (hp (x : E) hn).ne' (hx x)
  · intro g x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro w hw
    have hback : adjointOperator (E := E) g
        (adjointOperator (E := E) g⁻¹ w) = w := by
      have hh := congrArg (fun A : E →L[ℝ] E => A w) (adjoint_inverse_comp (E := E) g⁻¹)
      change adjointOperator (E := E) g⁻¹⁻¹ (adjointOperator (E := E) g⁻¹ w) = w at hh
      rw [inv_inv] at hh
      exact hh
    calc
      C w (adjointOperator (E := E) g x) =
          C (adjointOperator (E := E) g (adjointOperator (E := E) g⁻¹ w))
            (adjointOperator (E := E) g x) := by rw [hback]
      _ = C (adjointOperator (E := E) g⁻¹ w) x := hinv g _ _
      _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) _ (hW g⁻¹ w hw)

section Restriction

variable {W : Submodule ℝ E} (P : E →L[ℝ] W)

private noncomputable def restrictOperator : (E →L[ℝ] E) →L[ℝ] (W →L[ℝ] W) :=
  (ContinuousLinearMap.compL ℝ W E W P).comp
    ((ContinuousLinearMap.compL ℝ W E E).flip W.subtypeL)

noncomputable def adjointRestriction (g : G) : W →L[ℝ] W :=
  restrictOperator P (adjointOperator (E := E) g)

theorem adjointRestriction_smooth :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ (adjointRestriction P (G := G)) := by
  let T : (E →L[ℝ] E) →L[ℝ] (W →L[ℝ] W) := restrictOperator P
  have hd : ContDiff ℝ ∞ (T : (E →L[ℝ] E) → (W →L[ℝ] W)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E) (F := W →L[ℝ] W) T
  exact hd.contMDiff.comp (adjoint_smooth (E := E) (G := G))

variable (hP : ∀ w : W, P w = w)
variable (hW : ∀ (g : G) (x : E), x ∈ W → adjointOperator (E := E) g x ∈ W)

include hP hW in
theorem adjointRestriction_apply (g : G) (w : W) :
    (adjointRestriction P g w : E) = adjointOperator (E := E) g w := by
  let v : W := ⟨adjointOperator (E := E) g w, hW g w w.2⟩
  exact congrArg Subtype.val (hP v)

include hP hW in
theorem adjointRestriction_mul (g k : G) :
    adjointRestriction P (g * k) = (adjointRestriction P g).comp (adjointRestriction P k) := by
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.ext
  change (adjointRestriction P (g * k) w : E) =
    (adjointRestriction P g (adjointRestriction P k w) : E)
  rw [adjointRestriction_apply P hP hW, adjointRestriction_apply P hP hW,
    adjointRestriction_apply P hP hW]
  exact congrArg (fun A : E →L[ℝ] E => A w) (adjoint_mul (E := E) g k)

include hP hW in
theorem adjointRestriction_one :
    adjointRestriction P (1 : G) = ContinuousLinearMap.id ℝ W := by
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.ext
  change (adjointRestriction P (1 : G) w : E) = w
  rw [adjointRestriction_apply P hP hW]
  exact congrArg (fun A : E →L[ℝ] E => A w) (adjoint_one (E := E) (G := G))

include hP hW in
theorem adjointRestriction_derivative_injective_or_trivial [T2Space G] [CompleteSpace E]
    (hs : OMA.S_mo_157178.IsSimpleLieGroup G) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W)
      (adjointRestriction P (G := G)) (1 : G)) ∨
      ∀ g : G, adjointRestriction P g = ContinuousLinearMap.id ℝ W := by
  let ρ : G →* (W →L[ℝ] W) :=
    { toFun := adjointRestriction P
      map_one' := adjointRestriction_one P hP hW
      map_mul' := adjointRestriction_mul P hP hW }
  have hc : IsClosed (ρ.ker : Set G) :=
    isClosed_eq (adjointRestriction_smooth P).continuous continuous_const
  obtain hdisc | htop := hs.2.2 ρ.ker ⟨inferInstance, hc⟩
  · left
    apply representation_derivative_injective_of_discrete (adjointRestriction P)
      (adjointRestriction_smooth P) (adjointRestriction_mul P hP hW)
    have heq : {g : G | adjointRestriction P g = adjointRestriction P (1 : G)} =
        (ρ.ker : Set G) := by
      ext g
      change adjointRestriction P g = adjointRestriction P (1 : G) ↔ ρ g = 1
      rw [adjointRestriction_one P hP hW]
      rfl
    rw [heq]
    exact isDiscrete_iff_discreteTopology.mpr hdisc
  · right
    intro g
    have hg : g ∈ ρ.ker := htop ▸ Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp hg

include hP hW in
theorem adjointRestriction_derivative_apply (X : GroupLieAlgebra 𝓘(ℝ, E) G) (w : W) :
    let D : W →L[ℝ] W :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) (adjointRestriction P (G := G)) 1 X
    (D w : E) = infinitesimalAdjoint (G := G) X w := by
  let r := adjointRestriction P (G := G)
  let a := adjointOperator (E := E) (G := G)
  let L : (W →L[ℝ] W) →L[ℝ] E :=
    W.subtypeL.comp (ContinuousLinearMap.apply ℝ W w)
  let M : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (w : E)
  have heq : L ∘ r = M ∘ a := by
    funext g
    exact adjointRestriction_apply P hP hW g w
  have hL : HasFDerivAt L L (r 1) := L.hasFDerivAt
  have hM : HasFDerivAt M M (a 1) := M.hasFDerivAt
  have hleft := mfderiv_comp_apply (f := r) (g := L) (x := (1 : G))
    hL.hasMFDerivAt.mdifferentiableAt ((adjointRestriction_smooth P).mdifferentiable (by simp) 1) X
  have hright := mfderiv_comp_apply (f := a) (g := M) (x := (1 : G))
    hM.hasMFDerivAt.mdifferentiableAt ((adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp) 1) X
  erw [hL.hasMFDerivAt.mfderiv] at hleft
  erw [hM.hasMFDerivAt.mfderiv] at hright
  erw [heq] at hleft
  exact hleft.symm.trans hright


end Restriction

theorem adjoint_irreducible [T2Space G] [CompleteSpace E] [FiniteDimensional ℝ E]
    (hs : OMA.S_mo_157178.IsSimpleLieGroup G)
    (C : LinearMap.BilinForm ℝ E) (hCs : C.IsSymm) (hCp : ∀ x : E, x ≠ 0 → 0 < C x x)
    (hC : ∀ (g : G) (x y : E),
      C (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) = C x y)
    (W : Submodule ℝ E)
    (hW : ∀ (g : G) (x : E), x ∈ W → adjointOperator (E := E) g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_contra! hproper
  obtain ⟨x, hxW, hx⟩ := W.ne_bot_iff.mp hproper.1
  let Z := C.orthogonal W
  obtain ⟨hcompl, hZ⟩ := invariant_orthogonal_complement C hCs hCp hC W hW
  have hZne : Z ≠ ⊥ := by
    intro he
    apply hproper.2
    have hsup : W ⊔ Z = ⊤ := hcompl.sup_eq_top
    simpa [he] using hsup
  obtain ⟨y, hyZ, hy⟩ := Z.ne_bot_iff.mp hZne
  let P : E →L[ℝ] W := LinearMap.toContinuousLinearMap (W.projectionOnto Z hcompl)
  let Q : E →L[ℝ] Z := LinearMap.toContinuousLinearMap (Z.projectionOnto W hcompl.symm)
  have hP (w : W) : P w = w := Submodule.projectionOnto_apply_left hcompl w
  have hQ (z : Z) : Q z = z := Submodule.projectionOnto_apply_left hcompl.symm z
  let A : E →L[ℝ] (E →L[ℝ] E) := infinitesimalAdjoint (G := G)
  let D : E →L[ℝ] (Z →L[ℝ] Z) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Z →L[ℝ] Z) (adjointRestriction Q (G := G)) 1
  have hDP (u w : E) (hw : w ∈ W) : A u w ∈ W := by
    erw [← adjointRestriction_derivative_apply P hP hW u ⟨w, hw⟩]
    exact Subtype.property _
  have hDQ (u : E) (z : Z) : (D u z : E) = A u z :=
    adjointRestriction_derivative_apply Q hQ hZ u z
  have hcross (w z : E) (hw : w ∈ W) (hz : z ∈ Z) : A w z = 0 := by
    have huZ : A w z ∈ Z := by
      rw [← hDQ w ⟨z, hz⟩]
      exact Subtype.property _
    have huW : A w z ∈ W := by
      erw [infinitesimalAdjoint_antisymm (G := G) w z]
      exact W.neg_mem (hDP z w hw)
    have hm : A w z ∈ W ⊓ Z := ⟨huW, huZ⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hm
  obtain hi | htriv := adjointRestriction_derivative_injective_or_trivial Q hQ hZ hs
  · have hDx : D x = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      apply Subtype.ext
      change (D x z : E) = 0
      rw [hDQ]
      exact hcross x z hxW z.2
    exact hx (hi (hDx.trans (map_zero D).symm))
  · have hDzero : D = 0 := by
      have heq : adjointRestriction Q (G := G) = fun _ => ContinuousLinearMap.id ℝ Z :=
        funext htriv
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Z →L[ℝ] Z) (adjointRestriction Q (G := G)) 1 = 0
      erw [heq, mfderiv_const]
    let K := (A y).toLinearMap.ker
    have hWK : W ≤ K := by
      intro w hw
      apply LinearMap.mem_ker.mpr
      change A y w = 0
      erw [infinitesimalAdjoint_antisymm (G := G) y w, hcross w y hw hyZ, neg_zero]
    have hZK : Z ≤ K := by
      intro z hz
      apply LinearMap.mem_ker.mpr
      change A y z = 0
      rw [← hDQ y ⟨z, hz⟩, hDzero]
      rfl
    have htop : (⊤ : Submodule ℝ E) ≤ K := hcompl.sup_eq_top ▸ sup_le hWK hZK
    have hAy : A y = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      exact LinearMap.mem_ker.mp (htop (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ E)))
    exact hy (infinitesimalAdjoint_injective hs (hAy.trans (map_zero A).symm))

omit [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
theorem exists_normalized_basis [FiniteDimensional ℝ E]
    (C : LinearMap.BilinForm ℝ E) (hs : C.IsSymm) (hp : ∀ x : E, x ≠ 0 → 0 < C x x) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ i j, C (b i) (b j) = if i = j then 1 else 0 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hs)
  have hp' (i : Fin (Module.finrank ℝ E)) : 0 < C (b i) (b i) := hp (b i) (b.ne_zero i)
  let r (i : Fin (Module.finrank ℝ E)) := Real.sqrt (C (b i) (b i))
  have hr (i : Fin (Module.finrank ℝ E)) : r i ≠ 0 := (Real.sqrt_pos.2 (hp' i)).ne'
  let u (i : Fin (Module.finrank ℝ E)) := Units.mk0 ((r i)⁻¹) (inv_ne_zero (hr i))
  refine ⟨b.unitsSMul u, ?_⟩
  intro i j
  have hh (k : Fin (Module.finrank ℝ E)) : (b.unitsSMul u) k = (r k)⁻¹ • b k := by
    rw [Module.Basis.unitsSMul_apply]
    rfl
  simp only [hh, map_smul, LinearMap.smul_apply]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    change (r i)⁻¹ * ((r i)⁻¹ * C (b i) (b i)) = 1
    field_simp [hr i]
    exact (Real.sq_sqrt (hp' i).le).symm
  · rw [if_neg hij, hb hij, smul_zero, smul_zero]

theorem infinitesimalAdjoint_skew [T2Space G] [CompleteSpace E] [FiniteDimensional ℝ E]
    (C : LinearMap.BilinForm ℝ E)
    (hC : ∀ (g : G) (x y : E),
      C (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) = C x y)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (x y : E) :
    C (infinitesimalAdjoint (G := G) X x) y +
      C x (infinitesimalAdjoint (G := G) X y) = 0 := by
  obtain ⟨γ, h0, hγ⟩ := exists_invariantIntegralCurve X
  let ρ := adjointOperator (E := E) (G := G)
  let A : E →L[ℝ] (E →L[ℝ] E) := infinitesimalAdjoint (G := G)
  let Q : E →L[ℝ] E →L[ℝ] ℝ := continuousBilinForm C
  have hγ0 := invariantIntegralCurve_initial_derivative X h0 hγ
  have hρ := (adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp)
  have hc := (hρ (γ 0)).hasMFDerivAt.comp 0 hγ0
  have hcf : HasFDerivAt (ρ ∘ γ)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ρ (γ 0)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight X)) 0 := hc.hasFDerivAt
  have hρd : HasDerivAt (ρ ∘ γ) (A X) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hD : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ρ (γ 0)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight X) = ContinuousLinearMap.toSpanSingleton ℝ (A X) := by
      apply ContinuousLinearMap.ext
      intro t
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ρ (γ 0) (t • X) = t • A X
      erw [h0, map_smul]
      rfl
    erw [hD] at hcf
    exact hcf
  have hd (v : E) : HasDerivAt (fun t => ρ (γ t) v) (A X v) 0 :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt 0 hρd
  have hdx : HasDerivAt (fun t => Q (ρ (γ t) x)) (Q (A X x)) 0 :=
    Q.hasFDerivAt.comp_hasDerivAt 0 (hd x)
  have hh := hdx.clm_apply (hd y)
  have heq : (fun t => Q (ρ (γ t) x) (ρ (γ t) y)) = fun _ => C x y :=
    funext fun t => hC (γ t) x y
  have h1 : ρ (γ 0) = ContinuousLinearMap.id ℝ E := h0 ▸ adjoint_one
  erw [heq, h1] at hh
  exact hh.unique (hasDerivAt_const 0 (C x y))

noncomputable def adjointCasimir {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] {ι : Type*} [Fintype ι] (b : ι → E) : E →L[ℝ] E :=
  ∑ i, (infinitesimalAdjoint (G := G) (b i)).comp (infinitesimalAdjoint (G := G) (b i))

theorem adjointCasimir_symmetric [T2Space G] [CompleteSpace E] [FiniteDimensional ℝ E]
    (C : LinearMap.BilinForm ℝ E)
    (hC : ∀ (g : G) (x y : E),
      C (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) = C x y)
    {ι : Type*} [Fintype ι] (b : ι → E) (x y : E) :
    C (adjointCasimir (G := G) b x) y = C x (adjointCasimir (G := G) b y) := by
  classical
  unfold adjointCasimir
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let A : E →L[ℝ] E := infinitesimalAdjoint (G := G) (b i)
  have h₁ := infinitesimalAdjoint_skew C hC (b i) (A x) y
  have h₂ := infinitesimalAdjoint_skew C hC (b i) x (A y)
  change C (A (A x)) y = C x (A (A y))
  change C (A (A x)) y + C (A x) (A y) = 0 at h₁
  change C (A x) (A y) + C x (A (A y)) = 0 at h₂
  linarith

omit [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
theorem normalized_basis_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LinearMap.BilinForm ℝ E) (b : Module.Basis ι ℝ E)
    (hb : ∀ i j, C (b i) (b j) = if i = j then 1 else 0) (i : ι) (x : E) :
    C (b i) x = b.repr x i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
theorem normalized_basis_change_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : LinearMap.BilinForm ℝ E) (hs : C.IsSymm)
    (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ E)
    (hb : ∀ i j, C (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, C (c i) (c j) = if i = j then 1 else 0) (j k : ι) :
    ∑ i, b.repr (c i) j * b.repr (c i) k = if j = k then 1 else 0 := by
  have he (i : κ) : b.repr (c i) k = c.repr (b k) i := by
    rw [← normalized_basis_coeff C b hb, ← normalized_basis_coeff C c hc, hs.eq]
  calc
    _ = ∑ i, c.repr (b k) i * b.repr (c i) j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he i, mul_comm]
    _ = C (b j) (∑ i, c.repr (b k) i • c i) := by
      simp only [normalized_basis_coeff C b hb, map_sum, map_smul, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul]
    _ = _ := by rw [c.sum_repr, hb]

theorem adjointCasimir_basis_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : LinearMap.BilinForm ℝ E) (hs : C.IsSymm)
    (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ E)
    (hb : ∀ i j, C (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, C (c i) (c j) = if i = j then 1 else 0) :
    adjointCasimir (G := G) c = adjointCasimir (G := G) b := by
  let A : E →L[ℝ] (E →L[ℝ] E) := infinitesimalAdjoint (G := G)
  let q (j : ι) (i : κ) := b.repr (c i) j
  have hexp (i : κ) (v : E) : A (c i) v = ∑ j, q j i • A (b j) v := by
    conv_lhs => rw [← b.sum_repr (c i)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, q]
  have hsq (i : κ) (x : E) :
      A (c i) (A (c i) x) = ∑ j, ∑ k, (q j i * q k i) • A (b j) (A (b k) x) := by
    conv_lhs => rw [hexp i (A (c i) x)]
    simp_rw [hexp i x, map_sum, map_smul, Finset.smul_sum, smul_smul]
  apply ContinuousLinearMap.ext
  intro x
  simp only [adjointCasimir, sum_apply, ContinuousLinearMap.comp_apply]
  change (∑ i, A (c i) (A (c i) x)) = ∑ j, A (b j) (A (b j) x)
  calc
    _ = ∑ i, ∑ j, ∑ k, (q j i * q k i) • A (b j) (A (b k) x) := by
      exact Finset.sum_congr rfl fun i _ => hsq i x
    _ = ∑ j, ∑ k, ∑ i, (q j i * q k i) • A (b j) (A (b k) x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ k, (if j = k then (1 : ℝ) else 0) • A (b j) (A (b k) x) := by
      simp_rw [← Finset.sum_smul, q, normalized_basis_change_rows C hs b c hb hc]
    _ = _ := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem adjointCasimir_equivariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LinearMap.BilinForm ℝ E) (hs : C.IsSymm)
    (hC : ∀ (g : G) (x y : E),
      C (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) = C x y)
    (b : Module.Basis ι ℝ E) (hb : ∀ i j, C (b i) (b j) = if i = j then 1 else 0)
    (g : G) (x : E) :
    adjointCasimir (G := G) b (adjointOperator (E := E) g x) =
      adjointOperator (E := E) g (adjointCasimir (G := G) b x) := by
  let ρ := adjointOperator (E := E) (G := G)
  have hleft (v : E) : ρ g⁻¹ (ρ g v) = v :=
    congrArg (fun A : E →L[ℝ] E => A v) (adjoint_inverse_comp (E := E) g)
  have hright (v : E) : ρ g (ρ g⁻¹ v) = v := by
    have hh := congrArg (fun A : E →L[ℝ] E => A v) (adjoint_inverse_comp (E := E) g⁻¹)
    change ρ g⁻¹⁻¹ (ρ g⁻¹ v) = v at hh
    rwa [inv_inv] at hh
  let e : E ≃ₗ[ℝ] E :=
    { (ρ g).toLinearMap with
      invFun := ρ g⁻¹
      left_inv := hleft
      right_inv := hright }
  let c := b.map e
  have hc (i j : ι) : C (c i) (c j) = if i = j then 1 else 0 := by
    change C (ρ g (b i)) (ρ g (b j)) = _
    rw [hC, hb]
  have hcomm (u v : E) :
      infinitesimalAdjoint (G := G) (ρ g u) (ρ g v) =
        ρ g (infinitesimalAdjoint (G := G) u v) := by
    have hh := congrArg (fun A : E →L[ℝ] E => A (ρ g v))
      (infinitesimalAdjoint_conj g u)
    change infinitesimalAdjoint (G := G) (ρ g u) (ρ g v) =
      ρ g (infinitesimalAdjoint (G := G) u (ρ g⁻¹ (ρ g v))) at hh
    rwa [hleft] at hh
  have heq := adjointCasimir_basis_independent (G := G) C hs b c hb hc
  conv_lhs => rw [← heq]
  simp only [adjointCasimir, sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change infinitesimalAdjoint (G := G) (ρ g (b i))
      (infinitesimalAdjoint (G := G) (ρ g (b i)) (ρ g x)) =
    ρ g (infinitesimalAdjoint (G := G) (b i) (infinitesimalAdjoint (G := G) (b i) x))
  rw [hcomm, hcomm]

theorem adjointCasimir_scalar [T2Space G] [CompleteSpace E] [FiniteDimensional ℝ E]
    (hs : OMA.S_mo_157178.IsSimpleLieGroup G)
    (C : LinearMap.BilinForm ℝ E) (hCs : C.IsSymm) (hCp : ∀ x : E, x ≠ 0 → 0 < C x x)
    (hC : ∀ (g : G) (x y : E),
      C (adjointOperator (E := E) g x) (adjointOperator (E := E) g y) = C x y)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (hb : ∀ i j, C (b i) (b j) = if i = j then 1 else 0) :
    ∃ scalar : ℝ, ∀ x : E, adjointCasimir (G := G) b x = scalar • x := by
  let T := adjointCasimir (G := G) b
  change ∃ scalar : ℝ, ∀ x : E, T x = scalar • x
  by_cases hT : T = 0
  · exact ⟨0, fun x => by simp [hT]⟩
  let M := LinearMap.toMatrix b b T.toLinearMap
  have hM : M.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change Mᵀ = M
    ext i j
    rw [Matrix.transpose_apply]
    unfold M
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    rw [← normalized_basis_coeff C b hb, ← normalized_basis_coeff C b hb]
    have h := adjointCasimir_symmetric C hC b (b i) (b j)
    exact (hCs.eq _ _).trans h
  have hMne : M ≠ 0 := by
    intro he
    apply hT
    have hh : T.toLinearMap = 0 := by
      apply (LinearMap.toMatrix b b).injective
      rw [map_zero]
      exact he
    apply ContinuousLinearMap.ext
    intro z
    exact congrArg (fun L : E →ₗ[ℝ] E => L z) hh
  obtain ⟨v, lam, _, hv, hMv⟩ := hM.exists_eigenvector_of_ne_zero hMne
  let y := b.equivFun.symm v
  have hy : y ≠ 0 := by
    intro he
    exact hv (b.equivFun.symm.injective (he.trans (map_zero _).symm))
  have hyv : (fun i => b.repr y i) = v := b.equivFun.apply_symm_apply v
  have hTy : T y = lam • y := by
    apply b.equivFun.injective
    calc
      b.equivFun (T y) = M *ᵥ (fun i => b.repr y i) :=
        (LinearMap.toMatrix_mulVec_repr b b T.toLinearMap y).symm
      _ = lam • v := by rw [hyv, hMv]
      _ = b.equivFun (lam • y) := by rw [map_smul]; exact congrArg (fun w : ι → ℝ => lam • w) hyv.symm
  let U := (T.toLinearMap - lam • LinearMap.id).ker
  have hmem (z : E) : z ∈ U ↔ T z = lam • z := by
    change T z - lam • z = 0 ↔ _
    exact sub_eq_zero
  have hU (g : G) (z : E) (hz : z ∈ U) : adjointOperator (E := E) g z ∈ U := by
    apply (hmem _).mpr
    change adjointCasimir (G := G) b (adjointOperator (E := E) g z) =
      lam • adjointOperator (E := E) g z
    rw [adjointCasimir_equivariant C hCs hC b hb g z]
    change adjointOperator (E := E) g (T z) = _
    rw [(hmem z).mp hz, map_smul]
  obtain hbot | htop := adjoint_irreducible hs C hCs hCp hC U hU
  · have hyU := (hmem y).mpr hTy
    rw [hbot] at hyU
    exact (hy (by simpa using hyU)).elim
  · exact ⟨lam, fun z => (hmem z).mp (htop ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule ℝ E)))⟩

noncomputable def invariantDerivative (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    (f : G → ℝ) (g : G) : ℝ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f g (mulInvariantVectorField X g)

theorem invariantDerivative_continuous (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    (f : G → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (invariantDerivative X f) := by
  let s (g : G) : TangentBundle 𝓘(ℝ, E) G := ⟨g, mulInvariantVectorField X g⟩
  let F := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)
  have hc : Continuous (e ∘ F ∘ s) :=
    e.continuous.comp ((hf.continuous_tangentMap (by simp)).comp
      (invariantField_smooth_one X).continuous)
  exact continuous_snd.comp hc

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem invariantDerivative_along_curve
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (f : G → ℝ)
    (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f)
    {γ : ℝ → G} (hγ : IsMIntegralCurve γ (mulInvariantVectorField X))
    (t : ℝ) :
    HasDerivAt (fun u => f (γ u)) (invariantDerivative X f (γ t)) t := by
  have hc := (hf (γ t)).hasMFDerivAt.comp t (hγ t)
  have hd : HasFDerivAt (fun u => f (γ u))
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t)))) t :=
    hc.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  have hs : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t))) =
      ContinuousLinearMap.toSpanSingleton ℝ (invariantDerivative X f (γ t)) := by
    apply ContinuousLinearMap.ext
    intro u
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) (u • mulInvariantVectorField X (γ t)) =
      u • invariantDerivative X f (γ t)
    erw [map_smul]
    rfl
  erw [hs] at hd
  exact hd

theorem adjointCoefficient_smooth (ℓ : E →L[ℝ] ℝ) (v : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun g : G => ℓ (adjointOperator (E := E) g v)) := by
  let L := ℓ.comp (ContinuousLinearMap.apply ℝ E v)
  exact L.contDiff.contMDiff.comp adjoint_smooth

theorem invariantDerivative_adjointCoefficient
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (ℓ : E →L[ℝ] ℝ) (v : E) (g : G) :
    invariantDerivative X (fun h => ℓ (adjointOperator (E := E) h v)) g =
      ℓ (adjointOperator (E := E) g (infinitesimalAdjoint (G := G) X v)) := by
  let ρ := adjointOperator (E := E) (G := G)
  let L := ℓ.comp (ContinuousLinearMap.apply ℝ E v)
  let τ (h : G) := g * h
  have ht := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (a := g) (n := ∞)).mdifferentiable
    (by simp) (1 : G)
  have hc := (adjointCoefficient_smooth (G := G) ℓ v).mdifferentiable (by simp) g
  have hρ := (adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp) (τ 1)
  have hL : HasFDerivAt L L (ρ (τ 1)) := L.hasFDerivAt
  have h₁ := mfderiv_comp_apply (f := τ) (g := fun h => ℓ (ρ h v)) (x := (1 : G))
    (by simpa [τ] using hc) ht X
  have h₂ := mfderiv_comp_apply (f := ρ ∘ τ) (g := L) (x := (1 : G))
    hL.hasMFDerivAt.mdifferentiableAt (hρ.comp (1 : G) ht) X
  have h₃ := adjoint_derivative_left_translate g X
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (L ∘ ρ ∘ τ) 1 X = _ at h₁
  erw [h₂, hL.hasMFDerivAt.mfderiv, h₃] at h₁
  have ht1 : τ 1 = g := mul_one g
  erw [ht1] at h₁
  exact h₁.symm

theorem adjointCoefficient_casimir {ι : Type*} [Fintype ι] (b : ι → GroupLieAlgebra 𝓘(ℝ, E) G)
    (ℓ : E →L[ℝ] ℝ) (v : E) (g : G) :
    (∑ i, invariantDerivative (b i)
      (invariantDerivative (b i) (fun h => ℓ (adjointOperator (E := E) h v))) g) =
      ℓ (adjointOperator (E := E) g (adjointCasimir (E := E) (G := G) b v)) := by
  let A := infinitesimalAdjoint (E := E) (G := G)
  have hd (i : ι) :
      invariantDerivative (b i) (fun h => ℓ (adjointOperator (E := E) h v)) =
        fun h => ℓ (adjointOperator (E := E) h (A (b i) v)) :=
    funext (invariantDerivative_adjointCoefficient (b i) ℓ v)
  calc
    _ = ∑ i, ℓ (adjointOperator (E := E) g (A (b i) (A (b i) v))) := by
      apply Finset.sum_congr rfl
      intro i _
      erw [hd i, invariantDerivative_adjointCoefficient]
    _ = _ := by
      let c : ι → E := b
      change (∑ i, ℓ (adjointOperator (E := E) g (A (c i) (A (c i) v)))) =
        ℓ (adjointOperator (E := E) g (adjointCasimir (E := E) (G := G) c v))
      simp [adjointCasimir, A, map_sum]

theorem adjointCoefficient_eigenvalue {ι : Type*} [Fintype ι] (b : ι → GroupLieAlgebra 𝓘(ℝ, E) G)
    (lam : ℝ) (hb : ∀ v, adjointCasimir (E := E) (G := G) b v = lam • v)
    (ℓ : E →L[ℝ] ℝ) (v : E) (g : G) :
    (∑ i, invariantDerivative (b i)
      (invariantDerivative (b i) (fun h => ℓ (adjointOperator (E := E) h v))) g) =
      lam * ℓ (adjointOperator (E := E) g v) := by
  rw [adjointCoefficient_casimir, hb, map_smul, map_smul]
  rfl

section HaarDerivative

open MeasureTheory

variable [T2Space G] [CompactSpace G] [CompleteSpace E]
variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
variable (μ : Measure G) [IsFiniteMeasure μ] [Measure.IsMulRightInvariant μ]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] in
theorem invariantDerivative_mul
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (f h : G → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) (g : G) :
    invariantDerivative X (fun x => f x * h x) g =
      invariantDerivative X f g * h g + f g * invariantDerivative X h g := by
  obtain ⟨γ, h0, hγ⟩ := exists_invariantIntegralCurve X
  have hg : IsMIntegralCurve (fun u => g * γ u) (mulInvariantVectorField X) :=
    isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      (integralCurveOn_left_translate X (hγ.isMIntegralCurveOn Set.univ) g)
  have df := invariantDerivative_along_curve X f (hf.mdifferentiable (by simp)) hg 0
  have dh := invariantDerivative_along_curve X h (hh.mdifferentiable (by simp)) hg 0
  have dp := invariantDerivative_along_curve X (fun x => f x * h x)
    (hf.mul hh |>.mdifferentiable (by simp)) hg 0
  simpa [h0, add_comm] using dp.unique (df.mul dh)

theorem integral_invariantDerivative_eq_zero
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (f : G → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ g : G, invariantDerivative X f g ∂μ = 0 := by
  obtain ⟨γ, h0, hγ⟩ := exists_invariantIntegralCurve X
  let F (t : ℝ) (g : G) := f (g * γ t)
  let F' (t : ℝ) (g : G) := invariantDerivative X f (g * γ t)
  have hF (t : ℝ) : Continuous (F t) :=
    hf.continuous.comp (contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := γ t)).continuous
  have hF' (t : ℝ) : Continuous (F' t) :=
    (invariantDerivative_continuous X f hf).comp
      (contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := γ t)).continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (invariantDerivative_continuous X f hf).continuousOn
  have hD (g : G) (t : ℝ) : HasDerivAt (F · g) (F' t g) t := by
    have hg : IsMIntegralCurve (fun u => g * γ u) (mulInvariantVectorField X) :=
      isMIntegralCurve_iff_isMIntegralCurveOn.mpr
        (integralCurveOn_left_translate X (hγ.isMIntegralCurveOn Set.univ) g)
    exact invariantDerivative_along_curve X f (hf.mdifferentiable (by simp)) hg t
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => B) (μ := μ) (x₀ := 0)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF' 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g t _ => hB (g * γ t) (Set.mem_univ _))
    (integrable_const B)
    (Filter.Eventually.of_forall fun g t _ => hD g t)).2
  have hconst : (fun t => ∫ g : G, F t g ∂μ) = (fun _ => ∫ g : G, f g ∂μ) := by
    funext t
    exact integral_mul_right_eq_self f (γ t)
  rw [hconst] at h
  have hz := h.unique (hasDerivAt_const 0 (∫ g : G, f g ∂μ))
  simpa [F', h0] using hz

theorem integral_invariantDerivative_mul_eq_neg
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (f h : G → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) :
    (∫ g, invariantDerivative X f g * h g ∂μ) =
      -(∫ g, f g * invariantDerivative X h g ∂μ) := by
  have hi := integral_invariantDerivative_eq_zero μ X (fun x => f x * h x) (hf.mul hh)
  simp_rw [invariantDerivative_mul X f h hf hh] at hi
  have h₁ : Integrable (fun g => invariantDerivative X f g * h g) μ :=
    ((invariantDerivative_continuous X f hf).mul hh.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun g => f g * invariantDerivative X h g) μ :=
    (hf.continuous.mul (invariantDerivative_continuous X h hh)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add h₁ h₂] at hi
  exact eq_neg_of_add_eq_zero_left hi

theorem integral_adjointCoefficient_eigenvalue {ι : Type*} [Fintype ι]
    (b : ι → GroupLieAlgebra 𝓘(ℝ, E) G)
    (lam : ℝ) (hb : ∀ v, adjointCasimir (E := E) (G := G) b v = lam • v)
    (ℓ : E →L[ℝ] ℝ) (v : E) (h : G → ℝ)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) :
    (∫ g, ∑ i, invariantDerivative (b i) (fun x => ℓ (adjointOperator (E := E) x v)) g *
      invariantDerivative (b i) h g ∂μ) =
      -lam * (∫ g, ℓ (adjointOperator (E := E) g v) * h g ∂μ) := by
  let f (g : G) := ℓ (adjointOperator (E := E) g v)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := adjointCoefficient_smooth ℓ v
  have hd (i : ι) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (invariantDerivative (b i) f) := by
    have he := funext (invariantDerivative_adjointCoefficient (b i) ℓ v)
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (invariantDerivative (b i) (fun g => ℓ (adjointOperator (E := E) g v)))
    rw [he]
    exact adjointCoefficient_smooth ℓ _
  have int1 (i : ι) : Integrable
      (fun g => invariantDerivative (b i) f g * invariantDerivative (b i) h g) μ :=
    ((invariantDerivative_continuous (b i) f hf).mul
      (invariantDerivative_continuous (b i) h hh)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have int2 (i : ι) : Integrable
      (fun g => invariantDerivative (b i) (invariantDerivative (b i) f) g * h g) μ :=
    ((invariantDerivative_continuous (b i) _ (hd i)).mul
      hh.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ g, ∑ i, invariantDerivative (b i) f g * invariantDerivative (b i) h g ∂μ) =
    -lam * (∫ g, f g * h g ∂μ)
  calc
    _ = ∑ i, ∫ g, invariantDerivative (b i) f g * invariantDerivative (b i) h g ∂μ :=
      integral_finsetSum _ (fun i _ => int1 i)
    _ = -(∑ i, ∫ g, invariantDerivative (b i) (invariantDerivative (b i) f) g * h g ∂μ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := integral_invariantDerivative_mul_eq_neg μ (b i) (invariantDerivative (b i) f) h
        (hd i) hh
      rw [hi, neg_neg]
    _ = -(∫ g, ∑ i, invariantDerivative (b i) (invariantDerivative (b i) f) g * h g ∂μ) := by
      rw [integral_finsetSum _ (fun i _ => int2 i)]
    _ = _ := by
      have he (g : G) : (∑ i, invariantDerivative (b i) (invariantDerivative (b i) f) g) =
          lam * f g := adjointCoefficient_eigenvalue b lam hb ℓ v g
      simp_rw [← Finset.sum_mul, he, mul_assoc, integral_const_mul, neg_mul]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] in
theorem invariantDerivative_regularizedTest
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) (s d : G → ℝ)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s)
    (hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d)
    (δ : ℝ) (hδ : 0 < δ) (g : G) :
    invariantDerivative X (fun x => d x ^ 2 * s x / (s x ^ 2 + δ)) g =
      2 * (d g * s g / (s g ^ 2 + δ)) * invariantDerivative X d g +
      (d g ^ 2 * (δ - s g ^ 2) / (s g ^ 2 + δ) ^ 2) * invariantDerivative X s g := by
  have hn (x : G) : s x ^ 2 + δ ≠ 0 := (by positivity : 0 < s x ^ 2 + δ).ne'
  have ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x => d x ^ 2 * s x / (s x ^ 2 + δ)) :=
    ((hd.pow 2).mul hs).div₀ ((hs.pow 2).add contMDiff_const) hn
  obtain ⟨γ, h0, hγ⟩ := exists_invariantIntegralCurve X
  have hg : IsMIntegralCurve (fun u => g * γ u) (mulInvariantVectorField X) :=
    isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      (integralCurveOn_left_translate X (hγ.isMIntegralCurveOn Set.univ) g)
  have ds := invariantDerivative_along_curve X s (hs.mdifferentiable (by simp)) hg 0
  have dd := invariantDerivative_along_curve X d (hd.mdifferentiable (by simp)) hg 0
  have dt := invariantDerivative_along_curve X _ (ht.mdifferentiable (by simp)) hg 0
  have dq := ((dd.pow 2).mul ds).div ((ds.pow 2).add_const δ) (hn (g * γ 0))
  rw [show g * γ 0 = g by simp [h0]] at *
  convert dt.unique dq using 1
  simp only [Pi.pow_apply, Pi.mul_apply, h0, mul_one]
  field_simp [hn g]
  ring

theorem adjointCoefficient_regularized_energy {ι : Type*} [Fintype ι]
    (b : ι → GroupLieAlgebra 𝓘(ℝ, E) G)
    (lam : ℝ) (hb : ∀ v, adjointCasimir (E := E) (G := G) b v = lam • v)
    (ℓ : E →L[ℝ] ℝ) (u v : E) (δ : ℝ) (hδ : 0 < δ) :
    let s (g : G) := ℓ (adjointOperator (E := E) g u)
    let d (g : G) := ℓ (adjointOperator (E := E) g v)
    (∫ g, ∑ i, (invariantDerivative (b i) d g -
      (d g * s g / (s g ^ 2 + δ)) * invariantDerivative (b i) s g) ^ 2 ∂μ) =
      ∫ g, -lam * (δ * d g ^ 2 / (s g ^ 2 + δ)) +
        (δ * d g ^ 2 / (s g ^ 2 + δ) ^ 2) * ∑ i, invariantDerivative (b i) s g ^ 2 ∂μ := by
  intro s d
  let t (g : G) := d g ^ 2 * s g / (s g ^ 2 + δ)
  have hn (g : G) : s g ^ 2 + δ ≠ 0 := (by positivity : 0 < s g ^ 2 + δ).ne'
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s := adjointCoefficient_smooth ℓ u
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d := adjointCoefficient_smooth ℓ v
  have ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ t :=
    ((hd.pow 2).mul hs).div₀ ((hs.pow 2).add contMDiff_const) hn
  have hi (f : G → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A (g : G) := ∑ i, invariantDerivative (b i) d g ^ 2
  let B (g : G) := ∑ i, invariantDerivative (b i) s g * invariantDerivative (b i) t g
  let R (g : G) := (δ * d g ^ 2 / (s g ^ 2 + δ) ^ 2) * ∑ i, invariantDerivative (b i) s g ^ 2
  have ha : Integrable A μ := hi A (continuous_finsetSum _ fun i _ =>
    (invariantDerivative_continuous (b i) d hd).pow 2)
  have hB : Integrable B μ := hi B (continuous_finsetSum _ fun i _ =>
    (invariantDerivative_continuous (b i) s hs).mul (invariantDerivative_continuous (b i) t ht))
  have hr : Integrable R μ := hi R ((((continuous_const.mul (hd.continuous.pow 2)).div
    (((hs.continuous.pow 2).add continuous_const).pow 2) (fun g => pow_ne_zero 2 (hn g)))).mul
      (continuous_finsetSum _ fun i _ => (invariantDerivative_continuous (b i) s hs).pow 2))
  have he (g : G) : (∑ i, (invariantDerivative (b i) d g -
      (d g * s g / (s g ^ 2 + δ)) * invariantDerivative (b i) s g) ^ 2) = A g - B g + R g := by
    change _ = (∑ i, _) - (∑ i, _) + _ * (∑ i, _)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = _ - _ * invariantDerivative (b i) (fun g => d g ^ 2 * s g / (s g ^ 2 + δ)) g + _
    rw [invariantDerivative_regularizedTest (b i) s d hs hd δ hδ]
    field_simp [hn g]
    ring
  have hA : (∫ g, A g ∂μ) = -lam * (∫ g, d g * d g ∂μ) := by
    simpa only [A, pow_two] using integral_adjointCoefficient_eigenvalue μ b lam hb ℓ v d hd
  have hBt : (∫ g, B g ∂μ) = -lam * (∫ g, s g * t g ∂μ) :=
    integral_adjointCoefficient_eigenvalue μ b lam hb ℓ u t ht
  have hp (g : G) : d g * d g - s g * t g = δ * d g ^ 2 / (s g ^ 2 + δ) := by
    dsimp [t]
    field_simp [hn g]
    ring
  have hdd : Integrable (fun g => d g * d g) μ := hi _ (hd.continuous.mul hd.continuous)
  have hst : Integrable (fun g => s g * t g) μ := hi _ (hs.continuous.mul ht.continuous)
  simp_rw [he]
  let P (g : G) := δ * d g ^ 2 / (s g ^ 2 + δ)
  change (∫ g, (A g - B g) + R g ∂μ) = ∫ g, -lam * P g + R g ∂μ
  have hpInt : Integrable P μ :=
    (hdd.sub hst).congr (Filter.Eventually.of_forall hp)
  have hAB : Integrable (fun g => A g - B g) μ := ha.sub hB
  have hLP : Integrable (fun g => -lam * P g) μ := hpInt.const_mul (-lam)
  have heq : (∫ g, d g * d g ∂μ) - (∫ g, s g * t g ∂μ) = ∫ g, P g ∂μ := by
    calc
      _ = ∫ g, d g * d g - s g * t g ∂μ := (integral_sub hdd hst).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hp)
  rw [integral_add hAB hr, integral_sub ha hB, hA, hBt, ← mul_sub, heq,
    integral_add hLP hr, integral_const_mul]

private theorem regularizedQuotient_bounds
    (s d δ : ℝ) (h : |d| ≤ |s|) (hδ : 0 < δ) :
    |d * s / (s ^ 2 + δ)| ≤ 1 ∧
      0 ≤ δ * d ^ 2 / (s ^ 2 + δ) ∧ δ * d ^ 2 / (s ^ 2 + δ) ≤ δ ∧
      0 ≤ δ * d ^ 2 / (s ^ 2 + δ) ^ 2 ∧ δ * d ^ 2 / (s ^ 2 + δ) ^ 2 ≤ 1 / 4 := by
  have hp : 0 < s ^ 2 + δ := by positivity
  have hsq : d ^ 2 ≤ s ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) h 2
  refine ⟨?_, by positivity, ?_, by positivity, ?_⟩
  · rw [abs_div, abs_of_pos hp, abs_mul, div_le_iff₀ hp]
    have hm := mul_le_mul_of_nonneg_right h (abs_nonneg s)
    rw [← pow_two, sq_abs] at hm
    linarith
  · apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le]
  · apply (div_le_iff₀ (pow_pos hp 2)).mpr
    nlinarith [sq_nonneg (s ^ 2 - δ), mul_le_mul_of_nonneg_left hsq hδ.le]

open Filter in
private theorem regularizedQuotient_limits (s d : ℝ) (h : |d| ≤ |s|) :
    Tendsto (fun δ : ℝ => d * s / (s ^ 2 + δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (d / s)) ∧
      Tendsto (fun δ : ℝ => δ * d ^ 2 / (s ^ 2 + δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Tendsto (fun δ : ℝ => δ * d ^ 2 / (s ^ 2 + δ) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  by_cases hs : s = 0
  · have hd : d = 0 := by
      rw [hs, abs_zero, abs_nonpos_iff] at h
      exact h
    simp [hs, hd]
  · have hδ : Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      nhdsWithin_le_nhds
    have H : Tendsto (fun δ : ℝ => s ^ 2 + δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (s ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδ
    have hnum : Tendsto (fun δ : ℝ => δ * d ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [zero_mul] using hδ.mul_const (d ^ 2)
    have hsq := pow_ne_zero 2 hs
    have he : d * s / s ^ 2 = d / s := by
      field_simp [hs]
    refine ⟨?_, ?_, ?_⟩
    · rw [← he]
      change Tendsto ((fun _ : ℝ => d * s) / (fun δ => s ^ 2 + δ)) _ _
      exact tendsto_const_nhds.div H hsq
    · change Tendsto ((fun δ : ℝ => δ * d ^ 2) / (fun δ => s ^ 2 + δ)) _ _
      simpa only [zero_div] using hnum.div H hsq
    · change Tendsto ((fun δ : ℝ => δ * d ^ 2) / (fun δ => (s ^ 2 + δ) ^ 2)) _ _
      simpa only [zero_div] using hnum.div (H.pow 2) (pow_ne_zero 2 hsq)

open Filter in
omit [Group G] [T2Space G] [MeasurableMul G] [Measure.IsMulRightInvariant μ] in
private theorem integral_regularizedGradient_tendsto
    {ι : Type*} [Fintype ι] (s d : G → ℝ) (S D : ι → G → ℝ)
    (hs : Continuous s) (hd : Continuous d)
    (hS : ∀ i, Continuous (S i)) (hD : ∀ i, Continuous (D i))
    (h : ∀ g, |d g| ≤ |s g|) :
    Tendsto (fun δ => ∫ g, ∑ i, (D i g - (d g * s g / (s g ^ 2 + δ)) * S i g) ^ 2 ∂μ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ g, ∑ i, (D i g - (d g / s g) * S i g) ^ 2 ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun g => ∑ i, (|D i g| + |S i g|) ^ 2)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hq : Continuous (fun g => d g * s g / (s g ^ 2 + δ)) :=
      (hd.mul hs).div ((hs.pow 2).add continuous_const) (fun g => by positivity)
    exact (continuous_finsetSum _ fun i _ =>
      ((hD i).sub (hq.mul (hS i))).pow 2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_le_sum
    intro i _
    have hq := (regularizedQuotient_bounds (s g) (d g) δ (h g) hδ).1
    have hh : |D i g - (d g * s g / (s g ^ 2 + δ)) * S i g| ≤ |D i g| + |S i g| := by
      calc
        _ ≤ |D i g| + |(d g * s g / (s g ^ 2 + δ)) * S i g| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul]
          linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg (S i g))]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  · exact (continuous_finsetSum _ fun i _ =>
      (((hD i).abs.add (hS i).abs).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · filter_upwards with g
    have hq := (regularizedQuotient_limits (s g) (d g) (h g)).1
    exact tendsto_finsetSum _ fun i _ =>
      (tendsto_const_nhds.sub (hq.mul_const (S i g))).pow 2

open Filter in
omit [Group G] [T2Space G] [MeasurableMul G] [Measure.IsMulRightInvariant μ] in
private theorem integral_regularizedRemainder_tendsto
    (s d Q : G → ℝ) (lam : ℝ) (hs : Continuous s) (hd : Continuous d)
    (hQ : Continuous Q) (hQ₀ : ∀ g, 0 ≤ Q g) (h : ∀ g, |d g| ≤ |s g|) :
    Tendsto (fun δ => ∫ g, -lam * (δ * d g ^ 2 / (s g ^ 2 + δ)) +
      (δ * d g ^ 2 / (s g ^ 2 + δ) ^ 2) * Q g ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  suffices Tendsto _ _ (nhds (∫ _ : G, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using this
  apply tendsto_integral_filter_of_dominated_convergence (fun g => |lam| + Q g / 4)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hden := (hs.pow 2).add (continuous_const (y := δ))
    have hn (g : G) : s g ^ 2 + δ ≠ 0 := (by positivity : 0 < s g ^ 2 + δ).ne'
    have hnum := (continuous_const (y := δ)).mul (hd.pow 2)
    exact ((continuous_const.mul (hnum.div hden hn)).add
      ((hnum.div (hden.pow 2) (fun g => pow_ne_zero 2 (hn g))).mul hQ)).aestronglyMeasurable
  · have hsmall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hsmall] with δ (hδ : 0 < δ) hδ₁
    filter_upwards with g
    obtain ⟨_, hp₀, hp, hr₀, hr⟩ := regularizedQuotient_bounds (s g) (d g) δ (h g) hδ
    rw [Real.norm_eq_abs]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hp₀, abs_of_nonneg hr₀, abs_of_nonneg (hQ₀ g)]
    have hb := mul_le_mul_of_nonneg_left (hp.trans hδ₁.le) (abs_nonneg lam)
    have hc := mul_le_mul_of_nonneg_right hr (hQ₀ g)
    linarith
  · exact (continuous_const.add (hQ.div_const 4)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · filter_upwards with g
    obtain ⟨_, hp, hr⟩ := regularizedQuotient_limits (s g) (d g) (h g)
    have hl := (hp.const_mul (-lam)).add (hr.mul_const (Q g))
    convert hl using 1
    simp

open Filter in
theorem adjointCoefficient_gradient_energy_eq_zero {ι : Type*} [Fintype ι]
    (b : ι → GroupLieAlgebra 𝓘(ℝ, E) G)
    (lam : ℝ) (hb : ∀ v, adjointCasimir (E := E) (G := G) b v = lam • v)
    (ℓ : E →L[ℝ] ℝ) (u v : E)
    (h : ∀ g : G, |ℓ (adjointOperator (E := E) g v)| ≤ |ℓ (adjointOperator (E := E) g u)|) :
    let s (g : G) := ℓ (adjointOperator (E := E) g u)
    let d (g : G) := ℓ (adjointOperator (E := E) g v)
    ∫ g, ∑ i, (invariantDerivative (b i) d g -
      (d g / s g) * invariantDerivative (b i) s g) ^ 2 ∂μ = 0 := by
  intro s d
  let S (i : ι) := invariantDerivative (b i) s
  let D (i : ι) := invariantDerivative (b i) d
  let Q (g : G) := ∑ i, S i g ^ 2
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s := adjointCoefficient_smooth ℓ u
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d := adjointCoefficient_smooth ℓ v
  have hS (i : ι) : Continuous (S i) := invariantDerivative_continuous (b i) s hs
  have hD (i : ι) : Continuous (D i) := invariantDerivative_continuous (b i) d hd
  have hQ : Continuous Q := continuous_finsetSum _ fun i _ => (hS i).pow 2
  have hQ₀ (g : G) : 0 ≤ Q g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hleft := integral_regularizedGradient_tendsto μ s d S D hs.continuous hd.continuous hS hD h
  have hright := integral_regularizedRemainder_tendsto μ s d Q lam hs.continuous hd.continuous hQ hQ₀ h
  have he :
      (fun δ => ∫ g, -lam * (δ * d g ^ 2 / (s g ^ 2 + δ)) +
        (δ * d g ^ 2 / (s g ^ 2 + δ) ^ 2) * Q g ∂μ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ => ∫ g, ∑ i, (D i g - (d g * s g / (s g ^ 2 + δ)) * S i g) ^ 2 ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (adjointCoefficient_regularized_energy μ b lam hb ℓ u v δ hδ).symm
  exact tendsto_nhds_unique hleft (hright.congr' he)

open Filter in
omit [Group G] [T2Space G] [MeasurableMul G] [Measure.IsMulRightInvariant μ] in
private theorem crossGradient_eq_of_energy_eq_zero {ι : Type*} [Fintype ι]
    [Measure.IsOpenPosMeasure μ] (s d : G → ℝ) (S D : ι → G → ℝ)
    (hs : Continuous s) (hd : Continuous d)
    (hS : ∀ i, Continuous (S i)) (hD : ∀ i, Continuous (D i))
    (h : ∀ g, |d g| ≤ |s g|)
    (hzero : ∫ g, ∑ i, (D i g - (d g / s g) * S i g) ^ 2 ∂μ = 0)
    (i : ι) (g : G) : s g * D i g = d g * S i g := by
  classical
  let F (g : G) := ∑ j, (D j g - (d g / s g) * S j g) ^ 2
  let B (g : G) := ∑ j, (|D j g| + |S j g|) ^ 2
  have hb : Integrable B μ := (continuous_finsetSum _ fun j _ =>
    (((hD j).abs.add (hS j).abs).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq : Measurable (fun g => d g / s g) := hd.measurable.div hs.measurable
  have hF : Measurable F := Finset.measurable_sum _ fun j _ =>
    ((hD j).measurable.sub (hq.mul (hS j).measurable)).pow_const 2
  have hF₀ (x : G) : 0 ≤ F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab (x : G) : |d x / s x| ≤ 1 := by
    by_cases hz : s x = 0
    · simp [hz]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hz), one_mul]
    exact h x
  have hint : Integrable F μ := by
    apply hb.mono' hF.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ x)]
    apply Finset.sum_le_sum
    intro j _
    have hbound : |D j x - (d x / s x) * S j x| ≤ |D j x| + |S j x| := by
      calc
        _ ≤ |D j x| + |(d x / s x) * S j x| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul]
          linarith [mul_le_mul_of_nonneg_right (hab x) (abs_nonneg (S j x))]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbound 2
  have haz : F =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hF₀ hint).mp hzero
  have hae : (fun x => s x * D i x) =ᵐ[μ] (fun x => d x * S i x) := by
    filter_upwards [haz] with x hx
    by_cases hz : s x = 0
    · have hdx : d x = 0 := by simpa [hz] using h x
      simp [hz, hdx]
    · have hle : (D i x - (d x / s x) * S i x) ^ 2 ≤ F x :=
        Finset.single_le_sum (fun j _ => sq_nonneg (D j x - (d x / s x) * S j x))
          (Finset.mem_univ i)
      change F x = 0 at hx
      have he : D i x = (d x / s x) * S i x := by
        nlinarith [sq_nonneg (D i x - (d x / s x) * S i x)]
      rw [he]
      field_simp [hz]
  exact congrFun (Measure.eq_of_ae_eq hae (hs.mul (hD i)) (hd.mul (hS i))) g

theorem adjointCoefficient_crossGradient_eq {ι : Type*} [Fintype ι]
    [Measure.IsOpenPosMeasure μ] (b : ι → GroupLieAlgebra 𝓘(ℝ, E) G)
    (lam : ℝ) (hb : ∀ v, adjointCasimir (E := E) (G := G) b v = lam • v)
    (ℓ : E →L[ℝ] ℝ) (u v : E)
    (h : ∀ g : G, |ℓ (adjointOperator (E := E) g v)| ≤ |ℓ (adjointOperator (E := E) g u)|)
    (i : ι) (g : G) :
    let s (g : G) := ℓ (adjointOperator (E := E) g u)
    let d (g : G) := ℓ (adjointOperator (E := E) g v)
    s g * invariantDerivative (b i) d g = d g * invariantDerivative (b i) s g := by
  intro s d
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s := adjointCoefficient_smooth ℓ u
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d := adjointCoefficient_smooth ℓ v
  exact crossGradient_eq_of_energy_eq_zero μ s d _ _ hs.continuous hd.continuous
    (fun j => invariantDerivative_continuous (b j) s hs)
    (fun j => invariantDerivative_continuous (b j) d hd) h
    (adjointCoefficient_gradient_energy_eq_zero μ b lam hb ℓ u v h) i g

open Filter in
omit [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [CompactSpace G] [CompleteSpace E]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] in
private theorem eventually_eq_of_scalar_mfderiv_eq_zero [IsManifold 𝓘(ℝ, E) 1 G]
    (f : G → ℝ) {U : Set G} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f U)
    (hz : ∀ x ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0)
    (a : G) (ha : a ∈ U) : ∀ᶠ x in nhds a, f x = f a := by
  let I := 𝓘(ℝ, E)
  let u := extChartAt I a
  let z := u a
  have hau : a ∈ u.source := mem_extChartAt_source a
  have hzu : z ∈ u.target := u.map_source hau
  have huz : u.symm z = a := u.left_inv hau
  have hU' : u.target ∩ u.symm ⁻¹' U ∈ nhds z := by
    refine inter_mem ((isOpen_extChartAt_target a).mem_nhds hzu) ?_
    exact (continuousAt_extChartAt_symm'' hzu).preimage_mem_nhds (hU.mem_nhds (by rw [huz]; exact ha))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU'
  have hD (y : E) (hy : y ∈ Metric.ball z r) :
      HasFDerivAt (f ∘ u.symm) (0 : E →L[ℝ] ℝ) y := by
    have hu := (mdifferentiableWithinAt_extChartAt_symm (hball hy).1).mdifferentiableAt
      (by simp [I] : Set.range I ∈ nhds y)
    have hfy := (hf _ (hball hy).2).mdifferentiableAt (hU.mem_nhds (hball hy).2)
    have h' := (hfy.hasMFDerivAt.comp y hu.hasMFDerivAt).hasFDerivAt
    erw [hz _ (hball hy).2, ContinuousLinearMap.zero_comp] at h'
    exact h'
  have heq (y : E) (hy : y ∈ Metric.ball z r) : (f ∘ u.symm) y = (f ∘ u.symm) z :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
      (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hD x hx).fderiv) hy (Metric.mem_ball_self hr)
  have huBall : u ⁻¹' Metric.ball z r ∈ nhds a :=
    (continuousAt_extChartAt (I := I) a).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have huOpen : IsOpen u.source := by
    simpa [u, extChartAt_source] using (chartAt E a).open_source
  filter_upwards [huBall, huOpen.mem_nhds hau] with x hx hxs
  simpa only [Function.comp_apply, u.left_inv hxs, huz] using heq (u x) hx

omit [T2Space G] [CompactSpace G] [CompleteSpace E]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] in
private theorem eq_zero_of_vanish_transported_basis {ι : Type*}
    (b : Module.Basis ι ℝ E) (g : G) (L : E →L[ℝ] ℝ)
    (h : ∀ i, L (mulInvariantVectorField (I := 𝓘(ℝ, E)) (b i) g) = 0) : L = 0 := by
  let T := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G => g * x) 1
  let U := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G => g⁻¹ * x) g
  have hz : (L.comp T).toLinearMap = 0 := by
    apply b.ext
    intro i
    exact h i
  have ht := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (a := g) (n := ∞)).mdifferentiable
    (by simp) (1 : G)
  have hu := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (a := g⁻¹) (n := ∞)).mdifferentiable
    (by simp) g
  have he : (fun x : G => g * (g⁻¹ * x)) = id := by
    funext x
    simp
  ext x
  have hc := mfderiv_comp_apply (f := fun z : G => g⁻¹ * z) (g := fun z => g * z)
    (x := g) (by simpa using ht) hu x
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : G => g * (g⁻¹ * z)) g x =
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : G => g * z) (g⁻¹ * g)) (U x) at hc
  erw [he, mfderiv_id, inv_mul_cancel] at hc
  change x = T (U x) at hc
  change L x = 0
  rw [hc]
  exact LinearMap.congr_fun hz (U x)

omit [T2Space G] [CompactSpace G] [CompleteSpace E]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] in
private theorem eventually_eq_of_crossGradient_eq {ι : Type*}
    (b : Module.Basis ι ℝ E) (s d : G → ℝ)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s)
    (hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d)
    (h : ∀ i g, s g * invariantDerivative (b i) d g = d g * invariantDerivative (b i) s g)
    (a : G) (ha : s a ≠ 0) :
    ∀ᶠ g in 𝓝 a, d g = (d a / s a) * s g := by
  let U := {x : G | s x ≠ 0}
  let q (x : G) := d x / s x
  have hU : IsOpen U := isOpen_ne_fun hs.continuous continuous_const
  have hq : MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) q U :=
    (hd.contMDiffOn.div₀ hs.contMDiffOn fun _ hx => hx).mdifferentiableOn (by simp)
  have hz (x : G) (hx : x ∈ U) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) q x = 0 := by
    apply eq_zero_of_vanish_transported_basis b x
    intro i
    have H := ((hd.mdifferentiable (by simp) x).hasMFDerivAt.div
      (hs.mdifferentiable (by simp) x).hasMFDerivAt hx).mfderiv
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) q x = _ at H
    erw [H]
    change (1 / s x) * invariantDerivative (b i) d x -
      (d x / s x ^ 2) * invariantDerivative (b i) s x = 0
    have hnx : s x ≠ 0 := hx
    field_simp [hnx]
    nlinarith [h i x]
  filter_upwards [eventually_eq_of_scalar_mfderiv_eq_zero q hU hq hz a ha, hU.mem_nhds ha] with x hx hxs
  exact (div_eq_iff (show s x ≠ 0 from hxs)).mp hx

end HaarDerivative

private theorem adjoint_local_span [ConnectedSpace G] [FiniteDimensional ℝ E]
    (hirr : ∀ W : Submodule ℝ E,
      (∀ (g : G) (x : E), x ∈ W → adjointOperator (E := E) g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (z : E) (hz : z ≠ 0) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    Submodule.span ℝ ((fun g => adjointOperator (E := E) g z) '' U) = ⊤ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) ∞
  let ρ := adjointOperator (E := E) (G := G)
  have hρone (x : E) : ρ 1 x = x := by
    change adjoint (E := E) (1 : G) x = x
    rw [adjoint_one]
    rfl
  have hρmul (g k : G) (x : E) : ρ (g * k) x = ρ g (ρ k x) :=
    congrArg (fun L : E →L[ℝ] E => L x) (adjoint_mul (E := E) g k)
  let W (V : Set G) := Submodule.span ℝ ((fun g => ρ g z) '' V)
  let P (n : ℕ) := ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧ V ⊆ U ∧ Module.finrank ℝ (W V) = n
  have hex : ∃ n, P n := ⟨_, U, hU, Set.Subset.rfl, rfl⟩
  classical
  obtain ⟨V, hV, hVU, hdim⟩ := Nat.find_spec hex
  have hsmall (S : Set G) (hS : S ∈ 𝓝 (1 : G)) (hSV : S ⊆ V) : W S = W V :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hSV))
      (hdim.symm ▸ (Nat.find_min' hex ⟨S, hS, hSV.trans hVU, rfl⟩))
  have hm : (fun p : G × G => p.1 * p.2) ⁻¹' V ∈ 𝓝 ((1 : G), (1 : G)) :=
    (continuous_mul.continuousAt).preimage_mem_nhds (by simpa using hV)
  obtain ⟨A, B, hoA, hA, hoB, hB, hAB⟩ := mem_nhds_prod_iff'.mp hm
  let S := B ∩ V
  have hSV : W S = W V := hsmall S (Filter.inter_mem (hoB.mem_nhds hB) hV) Set.inter_subset_right
  have stable (g : G) (hg : g ∈ A) (x : E) (hx : x ∈ W V) : ρ g x ∈ W V := by
    rw [← hSV] at hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp) (fun x y _ _ hx hy => ?_)
      (fun a x _ hx => ?_) hx
    · obtain ⟨k, hk, rfl⟩ := hy
      have hmem : g * k ∈ V := hAB (show (g, k) ∈ A ×ˢ B from ⟨hg, hk.1⟩)
      change ρ g (ρ k z) ∈ W V
      rw [← hρmul]
      exact Submodule.subset_span ⟨g * k, hmem, rfl⟩
    · rw [map_add]
      exact (W V).add_mem hx hy
    · rw [map_smul]
      exact (W V).smul_mem _ hx
  let K : Subgroup G :=
    { carrier := {g | ∀ x, ρ g x ∈ W V ↔ x ∈ W V}
      one_mem' := by intro x; rw [hρone]
      mul_mem' := by
        intro a b ha hb x
        rw [hρmul]
        exact (ha _).trans (hb _)
      inv_mem' := by
        intro g hg x
        have h := (hg (ρ g⁻¹ x)).symm
        have he : ρ g (ρ g⁻¹ x) = x := by
          rw [← hρmul, mul_inv_cancel, hρone]
        rw [he] at h
        exact h }
  have hK : (K : Set G) ∈ 𝓝 (1 : G) := by
    have hAi : (fun g : G => g⁻¹) ⁻¹' A ∈ 𝓝 (1 : G) :=
      continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hoA.mem_nhds hA)
    filter_upwards [hoA.mem_nhds hA, hAi] with g hg hgi
    change ∀ x, ρ g x ∈ W V ↔ x ∈ W V
    intro x
    refine ⟨fun hx => ?_, stable g hg x⟩
    have h := stable g⁻¹ hgi (ρ g x) hx
    rwa [← hρmul, inv_mul_cancel, hρone] at h
  have ho := K.isOpen_of_mem_nhds hK
  have htop : (K : Set G) = Set.univ :=
    (show IsClopen (K : Set G) from ⟨K.isClosed_of_isOpen ho, ho⟩).eq_univ ⟨1, K.one_mem⟩
  have hW (g : G) (x : E) (hx : x ∈ W V) : ρ g x ∈ W V := by
    have hg : g ∈ K := by
      change g ∈ (K : Set G)
      rw [htop]
      exact Set.mem_univ g
    exact (hg x).mpr hx
  obtain he | he := hirr (W V) hW
  · have hmem : ρ 1 z ∈ W V := Submodule.subset_span ⟨1, mem_of_mem_nhds hV, rfl⟩
    rw [he] at hmem
    exact (hz (by simpa [hρone] using hmem)).elim
  · exact top_unique (he ▸ Submodule.span_mono (Set.image_mono hVU) : ⊤ ≤ W U)


private theorem adjointCoefficient_eq_zero_of_eventually [ConnectedSpace G] [FiniteDimensional ℝ E]
    (hirr : ∀ W : Submodule ℝ E,
      (∀ (g : G) (x : E), x ∈ W → adjointOperator (E := E) g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (z : E) (a : G)
    (h : ∀ᶠ g in 𝓝 a, ℓ (adjointOperator (E := E) g z) = 0) : z = 0 := by
  by_contra hz
  let ρ := adjointOperator (E := E) (G := G)
  let U := {g : G | ℓ (ρ (a * g) z) = 0}
  have hleft := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (a := a) (n := ∞)).continuous
  have hU : U ∈ 𝓝 (1 : G) :=
    (hleft.continuousAt (x := (1 : G))).preimage_mem_nhds
      (show {g : G | ℓ (ρ g z) = 0} ∈ 𝓝 (a * 1) by
        rw [mul_one]
        exact h)
  let L := ℓ.comp (ρ a)
  have hzL : ∀ w ∈ Submodule.span ℝ ((fun k => ρ k z) '' U), L w = 0 := by
    intro w hw
    refine Submodule.span_induction (fun y hy => ?_) (map_zero L)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hw
    obtain ⟨k, hk, rfl⟩ := hy
    change ℓ (ρ a (ρ k z)) = 0
    rw [← show ρ (a * k) z = ρ a (ρ k z) from
      congrArg (fun T : E →L[ℝ] E => T z) (adjoint_mul (E := E) a k)]
    exact hk
  have htop : Submodule.span ℝ ((fun k => ρ k z) '' U) = ⊤ :=
    adjoint_local_span hirr z hz U hU
  apply hℓ
  ext w
  have he := hzL (ρ a⁻¹ w) (htop ▸ Submodule.mem_top)
  change ℓ (ρ a (ρ a⁻¹ w)) = 0 at he
  rw [← show ρ (a * a⁻¹) w = ρ a (ρ a⁻¹ w) from
    congrArg (fun T : E →L[ℝ] E => T w) (adjoint_mul (E := E) a a⁻¹), mul_inv_cancel] at he
  change ℓ (adjoint (E := E) (1 : G) w) = 0 at he
  erw [adjoint_one] at he
  exact he


end MO157178

open scoped Manifold ContDiff Topology
open MO157178 OMA.S_mo_157178

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_157178.main := by
  intro E _ _ _ G _ _ _ _ _ _ hs
  change ∀ B : LinearMap.BilinForm ℝ E, _
  intro B hB u v huv H w hw
  change E at u v w
  change ∃ g : G, B (adjointOperator (E := E) g u) w *
    B (adjointOperator (E := E) g v) w < 0
  classical
  let _ : ConnectedSpace G := hs.1
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) ∞
  let μ : Measure G := (Measure.haar (G := G)).inv
  let ℓ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B w)
  have hℓ : ℓ ≠ 0 := by
    intro he
    have hz := congrArg (fun L : E →L[ℝ] ℝ => L w) he
    exact (hB.2 w hw.1).ne' hz
  obtain ⟨C, hCs, hCp, hC⟩ := exists_invariant_positive_form (G := G) B hB.1 hB.2
  obtain ⟨b, hb⟩ := exists_normalized_basis C hCs hCp
  obtain ⟨lam, hlam⟩ := adjointCasimir_scalar hs C hCs hCp hC b hb
  have hirr := adjoint_irreducible hs C hCs hCp hC
  have hsym (x y : E) : B x y = B y x := hB.1.eq x y
  have hu : B u u = 1 := huv.2.1
  have hv : B v v = 1 := huv.2.2
  let ρ := adjointOperator (E := E) (G := G)
  let s (g : G) := ℓ (ρ g (u + v))
  let d (g : G) := ℓ (ρ g (u - v))
  by_contra hn
  have hprod (g : G) : 0 ≤ ℓ (ρ g u) * ℓ (ρ g v) := by
    apply le_of_not_gt
    intro hg
    apply hn
    refine ⟨g, ?_⟩
    change B (ρ g u) w * B (ρ g v) w < 0
    rw [hsym (ρ g u) w, hsym (ρ g v) w]
    exact hg
  have h (g : G) : |d g| ≤ |s g| := by
    apply sq_le_sq.mp
    dsimp only [s, d]
    rw [map_sub, map_sub, map_add, map_add]
    nlinarith [hprod g]
  have hdiff : u - v ≠ 0 := sub_ne_zero.mpr huv.1
  obtain ⟨a, ha⟩ : ∃ a : G, s a ≠ 0 := by
    by_contra! hz
    have hd0 (g : G) : d g = 0 := by simpa [hz g] using h g
    apply hdiff
    exact adjointCoefficient_eq_zero_of_eventually hirr ℓ hℓ (u - v) (1 : G)
      (Filter.Eventually.of_forall hd0)
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s := adjointCoefficient_smooth ℓ _
  have hdsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ d := adjointCoefficient_smooth ℓ _
  have hgrad := adjointCoefficient_crossGradient_eq μ (fun i => b i) lam hlam ℓ (u + v) (u - v) h
  have hlocal := eventually_eq_of_crossGradient_eq b s d hsmooth hdsmooth hgrad a ha
  let k := d a / s a
  have he : u - v - k • (u + v) = 0 := by
    apply adjointCoefficient_eq_zero_of_eventually hirr ℓ hℓ _ a
    filter_upwards [hlocal] with g hg
    change ℓ (ρ g (u - v - k • (u + v))) = 0
    rw [map_sub, map_sub, map_smul, map_smul]
    exact sub_eq_zero.mpr hg
  have hrel := sub_eq_zero.mp he
  have hsum : u + v ≠ 0 := by
    intro hz
    apply ha
    simp [s, hz]
  have hbzero : B (u - v) (u + v) = 0 := by
    rw [map_sub, LinearMap.sub_apply, map_add, map_add, hu, hv, hsym u v]
    ring
  rw [hrel, map_smul, LinearMap.smul_apply] at hbzero
  change k * B (u + v) (u + v) = 0 at hbzero
  have hk : k = 0 := (mul_eq_zero.mp hbzero).resolve_right (hB.2 _ hsum).ne'
  exact hdiff (by simpa [hk] using hrel)
