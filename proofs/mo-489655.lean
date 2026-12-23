import OMAStatements.S_mo_489655

open OMA.S_mo_489655

namespace OMA.P_mo_489655

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem deriv_apply {A : E → F →L[ℝ] G} {B : E → F} {x : E}
    (a : DifferentiableAt ℝ A x) (b : DifferentiableAt ℝ B x) (u : E) :
    fderiv ℝ (fun y => A y (B y)) x u =
      A x (fderiv ℝ B x u) + fderiv ℝ A x u (B x) := by
  rw [fderiv_clm_apply a b]
  rfl

theorem second_diff {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

variable (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x v : E)

theorem vert_deriv (h : DifferentiableAt ℝ X x) (q : E × E) :
    fderiv ℝ (vertLift X) (x,v) q = (0, fderiv ℝ X x q.1) := by
  have h₁ := h.hasFDerivAt.comp (x,v) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  exact congrArg (fun f : E × E →L[ℝ] E × E => f q)
    ((hasFDerivAt_const (0 : E) (x,v)).prodMk h₁).fderiv

theorem horiz_deriv (h : DifferentiableAt ℝ X x)
    (a : DifferentiableAt ℝ (fun y => Γ y (X y)) x) (q : E × E) :
    fderiv ℝ (horizLift Γ X) (x,v) q =
      (fderiv ℝ X x q.1, -(Γ x (X x) q.2 + fderiv ℝ (fun y => Γ y (X y)) x q.1 v)) := by
  have h₁ := h.hasFDerivAt.comp (x,v) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have h₂ := a.hasFDerivAt.comp (x,v) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  exact congrArg (fun f : E × E →L[ℝ] E × E => f q)
    (h₁.prodMk (h₂.clm_apply (ContinuousLinearMap.snd ℝ E E).hasFDerivAt).neg).fderiv

theorem cov_exp (hz : DifferentiableAt ℝ (fderiv ℝ Z) x)
    (z : DifferentiableAt ℝ Z x) (hy : DifferentiableAt ℝ Y x)
    (a : DifferentiableAt ℝ (fun y => Γ y (Y y)) x) :
    covDeriv Γ X (covDeriv Γ Y Z) x =
      (fderiv ℝ Z x (fderiv ℝ Y x (X x)) + fderiv ℝ (fderiv ℝ Z) x (X x) (Y x)) +
      (Γ x (Y x) (fderiv ℝ Z x (X x)) + fderiv ℝ (fun y => Γ y (Y y)) x (X x) (Z x)) +
      Γ x (X x) (fderiv ℝ Z x (Y x) + Γ x (Y x) (Z x)) := by
  unfold covDeriv
  rw [fderiv_fun_add (hz.clm_apply hy) (a.clm_apply z)]
  simp only [ContinuousLinearMap.add_apply, deriv_apply hz hy, deriv_apply a z]

end OMA.P_mo_489655

open OMA.P_mo_489655

theorem OMA.solution : type_of% @OMA.S_mo_489655.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _
    let V := verticalSubspace E
    have hv (p : E × E) : p ∈ V ↔ p.1 = 0 := Iff.rfl
    have hk (K : E × E →ₗ[ℝ] E)
        (h : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E))
        (y : E) : K (0,y) = y :=
      LinearMap.congr_fun h (y,0)
    refine ⟨ContinuousLinearMap.ext fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · ext p
      rw [hv, LinearMap.mem_range]
      constructor
      · rintro ⟨q, rfl⟩
        rfl
      · intro hp
        exact ⟨(p.2,0), Prod.ext hp.symm rfl⟩
    · ext p
      rw [hv, LinearMap.mem_ker]
      exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
    · intro K h
      let P : E × E →ₗ[ℝ] V := ((LinearMap.inr ℝ E E).comp K).codRestrict V fun _ => rfl
      have idP (p : V) : P p = p := by
        apply Subtype.ext
        exact Prod.ext ((hv p).mp p.property).symm
          (show K p = p.val.2 from
            (Prod.ext ((hv p).mp p.property).symm rfl : (0,p.val.2) = p.val) ▸ hk K h p.val.2)
      have kerP : LinearMap.ker P = LinearMap.ker K := by
        ext p
        rw [LinearMap.mem_ker, LinearMap.mem_ker]
        exact ⟨fun hp => congrArg (fun a : V => a.val.2) hp,
          fun hp => Subtype.ext (Prod.ext rfl hp)⟩
      rw [← kerP]
      exact (LinearMap.isCompl_of_proj idP).symm
    · intro H h
      let P := V.projection H h.symm
      let K := (LinearMap.snd ℝ E E).comp P
      have left (y : E) : P (0,y) = (0,y) :=
        Submodule.projection_apply_left h.symm (⟨(0,y), rfl⟩ : V)
      have right {p : E × E} (hp : p ∈ H) : P p = 0 :=
        Submodule.projection_apply_of_mem_right h.symm hp
      refine ⟨K, ⟨LinearMap.ext fun p => congrArg Prod.snd (left p.1), ?_⟩, ?_⟩
      · ext p
        rw [LinearMap.mem_ker, ← Submodule.projection_apply_eq_zero_iff h.symm]
        exact ⟨fun hp => Prod.ext ((hv _).mp (Submodule.projection_apply_mem h.symm p)) hp,
          fun hp => congrArg Prod.snd hp⟩
      · intro L hL
        apply LinearMap.ext
        intro p
        obtain ⟨a, b, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl h p
        have ha : L a = 0 := LinearMap.mem_ker.mp (hL.2.symm ▸ a.property)
        have hb : (0,b.val.2) = b.val := Prod.ext ((hv b).mp b.property).symm rfl
        simp only [map_add, ha, zero_add, K, LinearMap.comp_apply, right a.property,
          map_zero, Submodule.projection_apply_left]
        rw [← hb, left]
        exact hk L hL.1 b.val.2
  · intro E _ _ Γ X p W
    refine ⟨ContinuousLinearMap.ext (fun q => ?_), rfl, ?_, rfl, ?_, ?_⟩ <;>
      simp [dombrowskiK, almostTangentJ, tauPush, vertLift, horizLift, Prod.ext_iff]
  · intro E _ _ Γ γ h hs
    have d := second_diff h
    unfold partialS partialT
    rw [deriv_apply d (differentiableAt_const (1,0)), deriv_apply d (differentiableAt_const (0,1))]
    simp [dombrowskiK, hs _ _, (h.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)]
  · intro E _ _ Γ X Y Z x v g dx dy dz hv
    subst v
    have a := g.clm_apply dx
    have b := g.clm_apply dy
    have z := dz.differentiableAt (by norm_num)
    have sym := (dz.isSymmSndFDerivAt (by simp)).eq (X x) (Y x)
    have curv : riemannCurv Γ X Y Z x =
        fderiv ℝ (fun y => Γ y (Y y)) x (X x) (Z x) -
        fderiv ℝ (fun y => Γ y (X y)) x (Y x) (Z x) +
        (Γ x (X x) (Γ x (Y x) (Z x)) - Γ x (Y x) (Γ x (X x) (Z x))) -
        Γ x (lieBracket X Y x) (Z x) := by
      unfold riemannCurv
      rw [cov_exp Γ X Y Z x (second_diff dz) z dy b, cov_exp Γ Y X Z x (second_diff dz) z dx a]
      unfold covDeriv lieBracket
      simp only [map_add, map_sub, ContinuousLinearMap.sub_apply, sym]
      abel
    have hh : lieBracket (horizLift Γ X) (horizLift Γ Y) (x,Z x) =
        (lieBracket X Y x, -riemannCurv Γ X Y Z x - Γ x (lieBracket X Y x) (Z x)) := by
      unfold lieBracket at *
      rw [horiz_deriv Γ Y x (Z x) dy b, horiz_deriv Γ X x (Z x) dx a, curv]
      simp only [horizLift, Prod.mk_sub_mk, map_neg, Prod.mk.injEq, true_and]
      abel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [lieBracket, vert_deriv X x (Z x) dx, vert_deriv Y x (Z x) dy, vertLift]
    · rw [hh]
      rfl
    · simp [lieBracket, vert_deriv Y x (Z x) dy, horiz_deriv Γ X x (Z x) dx a,
        vertLift, horizLift, covDeriv]
    · simp [hh, dombrowskiK]
    · rw [hh]
      simp [horizLift, vertLift, sub_eq_add_neg, add_comm]
