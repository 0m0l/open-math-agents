import OMAStatements.S_mo_476982

/-
Crux. For every universe u, every pair of schemes X Y : Scheme.{u},
every morphism f : X ⟶ Y, and every point x : X, let L be the biproduct
of two copies of SheafOfModules.unit X.ringCatSheaf in X.Modules.
Then ¬ Subsingleton (fiberCohomology f L (f x) 0).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_476982

universe u

noncomputable section

private abbrev unitOn (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev doubleUnit (X : Scheme.{u}) : X.Modules := unitOn X ⊞ unitOn X

private theorem globalRing_nontrivial (X : Scheme.{u}) (x : X) : Nontrivial Γ(X, ⊤) :=
  (X.presheaf.Γgerm x).hom.domain_nontrivial

private theorem unit_end_comm (X : Scheme.{u}) (a b : unitOn X ⟶ unitOn X) :
    a ≫ b = b ≫ a := by
  apply Scheme.Modules.hom_ext
  intro U
  let eval (c : unitOn X ⟶ unitOn X) : Γ(X, U) → Γ(X, U) := fun y => c.app U y
  have mul (c : unitOn X ⟶ unitOn X) (y : Γ(X, U)) :
      eval c y = y * eval c 1 := by
    have h := c.app_smul y (1 : Γ(X, U))
    change eval c (y * 1) = y * eval c 1 at h
    simpa using h
  apply ConcreteCategory.hom_ext
  intro x
  change eval b (eval a x) = eval a (eval b x)
  rw [mul b (eval a x), mul a (eval b x), mul a x, mul b x]
  ac_rfl

private theorem unit_id_ne_zero (X : Scheme.{u}) (x : X) : 𝟙 (unitOn X) ≠ 0 := by
  letI := globalRing_nontrivial X x
  intro h
  have hh := congrArg (fun g : unitOn X ⟶ unitOn X => g.app ⊤ (1 : Γ(X, ⊤))) h
  apply (one_ne_zero : (1 : Γ(X, ⊤)) ≠ 0)
  change (1 : Γ(X, ⊤)) = 0 at hh
  exact hh

private theorem doubleUnit_not_line_bundle (X : Scheme.{u}) (x : X) :
    ¬ IsLineBundle (doubleUnit X) := by
  intro h
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  let Z : Scheme := U
  let F : X.Modules ⥤ Z.Modules := Scheme.Modules.restrictFunctor U.ι
  letI : F.IsLeftAdjoint := inferInstanceAs (Scheme.Modules.restrictFunctor U.ι).IsLeftAdjoint
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let e₀ : F.obj (unitOn X) ≅ unitOn Z := Scheme.Modules.restrictUnitIso U.ι
  let e₁ : doubleUnit Z ≅ unitOn Z :=
    (biprod.mapIso e₀ e₀).symm ≪≫ (F.mapBiprod (unitOn X) (unitOn X)).symm ≪≫ e
  let a₁ : unitOn Z ⟶ unitOn Z := biprod.inl ≫ e₁.hom
  let a₂ : unitOn Z ⟶ unitOn Z := biprod.inr ≫ e₁.hom
  let b₁ : unitOn Z ⟶ unitOn Z := e₁.inv ≫ biprod.fst
  let b₂ : unitOn Z ⟶ unitOn Z := e₁.inv ≫ biprod.snd
  have h₁ : a₁ ≫ b₁ = 𝟙 _ := by simp [a₁, b₁]
  have h₂ : a₁ ≫ b₂ = 0 := by simp [a₁, b₂]
  have h₃ : a₂ ≫ b₂ = 𝟙 _ := by simp [a₂, b₂]
  have hz : b₂ = 0 := calc
    b₂ = (a₁ ≫ b₁) ≫ b₂ := by rw [h₁, Category.id_comp]
    _ = (b₁ ≫ a₁) ≫ b₂ := by rw [unit_end_comm Z a₁ b₁]
    _ = 0 := by rw [Category.assoc, h₂, comp_zero]
  exact unit_id_ne_zero Z ⟨x, hx⟩ (by simpa [hz] using h₃.symm)

private theorem doubleUnit_fiber_nontrivial {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    ¬ Subsingleton (fiberCohomology f (doubleUnit X) (f x) 0) := by
  let Z := f.fiber (f x)
  let g : Z ⟶ X := f.fiberι (f x)
  let F := Scheme.Modules.pullback g
  letI : (TopologicalSpace.Opens.map g.base).Final := by
    let W := TopologicalSpace.Opens.map g.base
    let I := Functor.fromPUnit.{0} (⊤ : X.Opens)
    let J := Functor.fromPUnit.{0} (W.obj (⊤ : X.Opens))
    letI : I.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
    letI : J.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
    letI : (I ⋙ W).Final := Functor.final_of_natIso (F := J)
      (Discrete.natIso (fun _ => Iso.refl _))
    exact Functor.final_of_final_comp I W
  letI : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward g).IsRightAdjoint
  let m := SheafOfModules.pullbackObjUnitToUnit.{_, _, _, _, u} g.toRingCatSheafHom
  have hm : IsIso m := by
    dsimp only [m]
    exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (F := TopologicalSpace.Opens.map g.base) (S := X.ringCatSheaf) (R := Z.ringCatSheaf)
      g.toRingCatSheafHom
  let e : F.obj (unitOn X) ≅ unitOn Z := @asIso _ _ _ _ m hm
  let i : unitOn Z ⟶ F.obj (doubleUnit X) := e.inv ≫ F.map biprod.inl
  let r : F.obj (doubleUnit X) ⟶ unitOn Z := F.map biprod.fst ≫ e.hom
  have hir : i ≫ r = 𝟙 _ := by simp [i, r, ← Functor.map_comp_assoc]
  let eH := CategoryTheory.Sheaf.H.equiv₀.{u}
    (underlyingAbelianSheaf (F.obj (doubleUnit X))) (isTerminalTop (α := Z.Opens))
  let forgetAdd {A B : Type u} {a : Add A} {b : Add B}
      (e : @AddEquiv A B a b) : A ≃ B := @AddEquiv.toEquiv A B a b e
  let H := forgetAdd eH
  intro h
  letI : Subsingleton ((underlyingAbelianSheaf (F.obj (doubleUnit X))).H 0) := h
  letI : Subsingleton Γ(F.obj (doubleUnit X), ⊤) := H.symm.injective.subsingleton
  letI := globalRing_nontrivial Z (f.asFiber x)
  have he : i.app ⊤ (1 : Γ(Z, ⊤)) = i.app ⊤ (0 : Γ(Z, ⊤)) := Subsingleton.elim _ _
  have hr := congrArg (fun y => r.app ⊤ y) he
  have happ := congrArg (fun g : unitOn Z ⟶ unitOn Z => g.app ⊤) hir
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at happ
  have hr' : (i.app ⊤ ≫ r.app ⊤) (1 : Γ(Z, ⊤)) =
      (i.app ⊤ ≫ r.app ⊤) (0 : Γ(Z, ⊤)) := hr
  rw [happ] at hr'
  exact (one_ne_zero : (1 : Γ(Z, ⊤)) ≠ 0) hr'

private theorem pointCounterexample (K : Type u) [Field K] :
    ∃ (X Y : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of K))
      (pY : Y ⟶ Spec (CommRingCat.of K)) (f : X ⟶ Y) (x : X),
      IsVariety pX ∧ IsVariety pY ∧ f ≫ pY = pX ∧ IsProper f ∧ ¬ Flat f := by
  let X := Spec (CommRingCat.of K)
  let Y := Spec (CommRingCat.of (Polynomial K))
  let f : X ⟶ Y := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  let p : Y ⟶ X := Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))
  refine ⟨X, Y, 𝟙 X, p, f, IsLocalRing.closedPoint K, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    apply HasRingHomProperty.Spec_iff.mpr
    change (Polynomial.C : K →+* Polynomial K).FiniteType
    rw [← Polynomial.algebraMap_eq, RingHom.finiteType_algebraMap]
    infer_instance
  · change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    have hc : CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) ≫
        CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)) = 𝟙 (CommRingCat.of K) := by
      ext a
      exact Polynomial.eval_C
    rw [hc, Spec.map_id]
  · haveI : IsClosedImmersion f := by
      apply IsClosedImmersion.spec_of_surjective
      intro y
      exact ⟨Polynomial.C y, Polynomial.eval_C⟩
    infer_instance
  · intro hf
    have hflat := Flat.SpecMap_iff.mp hf
    letI : Algebra (Polynomial K) K := (Polynomial.evalRingHom (0 : K)).toAlgebra
    letI : Module.Flat (Polynomial K) K := hflat
    apply (one_ne_zero : (1 : K) ≠ 0)
    have hX : (Polynomial.X : Polynomial K) ≠ 0 := Polynomial.X_ne_zero
    apply smul_right_injective K hX
    change (Polynomial.evalRingHom (0 : K)) Polynomial.X * 1 =
      (Polynomial.evalRingHom (0 : K)) Polynomial.X * 0
    simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476982.main) := by
  intro H
  let K := ULift ℚ
  obtain ⟨X, Y, pX, pY, f, x, hx, hy, hf, hp, hn⟩ := pointCounterexample K
  -- The line bundle hypothesis is the antecedent of the left side of the equivalence.
  have h := H K X Y pX pY hx hy f hf hp hn (doubleUnit X)
  exact doubleUnit_fiber_nontrivial f x
    (h.mp (fun hl => (doubleUnit_not_line_bundle X x hl).elim) (f x) 0)

end
