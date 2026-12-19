import OMAStatements.S_mo_357196

open OMA.S_mo_357196
open AlgebraicGeometry CategoryTheory Limits
open Scheme.Modules

universe u

namespace OMA.P_mo_357196

noncomputable def localPull {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (W : X.Opens) (h : W ≤ f ⁻¹ᵁ U) (r : ℕ)
    (e : M.restrict U.ι ≅ SheafOfModules.free (ULift.{u} (Fin r))) :
    ((Scheme.Modules.pullback f).obj M).restrict W.ι ≅ SheafOfModules.free (ULift.{u} (Fin r)) := by
  let g := f.resLE U W h
  letI : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward g).IsRightAdjoint)
  let H := TopologicalSpace.Opens.map g.base
  letI : (Functor.fromPUnit.{0} (⊤ : U.toScheme.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal (Preorder.isTerminalTop _)
  letI : (Functor.fromPUnit.{0} (⊤ : W.toScheme.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal (Preorder.isTerminalTop _)
  letI : ((Functor.fromPUnit.{0} (⊤ : U.toScheme.Opens)) ⋙ H).Final :=
    Functor.final_of_natIso (F := Functor.fromPUnit.{0} (⊤ : W.toScheme.Opens))
      (Discrete.natIso (fun _ ↦ Iso.refl _))
  letI : H.Final := Functor.final_of_final_comp
    (Functor.fromPUnit.{0} (⊤ : U.toScheme.Opens)) H
  exact (restrictFunctorIsoPullback W.ι).app _ ≪≫
  (pullbackComp W.ι f).app M ≪≫
  (pullbackCongr (f.resLE_comp_ι h).symm).app M ≪≫
  ((pullbackComp (f.resLE U W h) U.ι).app M).symm ≪≫
  (Scheme.Modules.pullback (f.resLE U W h)).mapIso ((restrictFunctorIsoPullback U.ι).app M).symm ≪≫
  (Scheme.Modules.pullback (f.resLE U W h)).mapIso e ≪≫
  SheafOfModules.pullbackObjFreeIso (f.resLE U W h).toRingCatSheafHom _

lemma bundlePull {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (hM : IsVectorBundle M) : IsVectorBundle ((Scheme.Modules.pullback f).obj M) := by
  intro x
  obtain ⟨U, r, hx, ⟨e⟩⟩ := hM (f x)
  exact ⟨f ⁻¹ᵁ U, r, hx, ⟨localPull f M U _ le_rfl r e⟩⟩

noncomputable def mapSum {X Y : Scheme.{u}} (F : X.Modules ⥤ Y.Modules)
    [F.IsLeftAdjoint] (M N : X.Modules) : F.obj (M ⊞ N) ≅ F.obj M ⊞ F.obj N :=
  F.mapIso (biprod.isoCoprod M N) ≪≫
  (PreservesColimitPair.iso F M N).symm ≪≫ (biprod.isoCoprod _ _).symm

lemma bundleSum {Y : Scheme.{u}} (M N : Y.Modules)
    (hM : IsVectorBundle M) (hN : IsVectorBundle N) : IsVectorBundle (M ⊞ N) := by
  classical
  intro y
  obtain ⟨U, r, hy, ⟨e⟩⟩ := hM y
  obtain ⟨V, s, hz, ⟨d⟩⟩ := hN y
  let W := U ⊓ V
  have hU : W ≤ (𝟙 Y) ⁻¹ᵁ U := by simpa [W]
  have hV : W ≤ (𝟙 Y) ⁻¹ᵁ V := by simpa [W]
  let F : W.toScheme.Modules := SheafOfModules.free (ULift.{u} (Fin r))
  let G : W.toScheme.Modules := SheafOfModules.free (ULift.{u} (Fin s))
  let e' : M.restrict W.ι ≅ F := (restrictFunctor W.ι).mapIso ((pullbackId Y).app M).symm ≪≫
    localPull (𝟙 Y) M U W hU r e
  let d' : N.restrict W.ι ≅ G := (restrictFunctor W.ι).mapIso ((pullbackId Y).app N).symm ≪≫
    localPull (𝟙 Y) N V W hV s d
  let I := ULift.{u} (Fin r) ⊕ ULift.{u} (Fin s)
  let t := Fintype.card I
  let E : I ≃ ULift.{u} (Fin t) := (Fintype.equivFin I).trans Equiv.ulift.symm
  refine ⟨W, t, ⟨hy, hz⟩, ⟨?_⟩⟩
  exact mapSum (restrictFunctor W.ι) M N ≪≫ biprod.mapIso e' d' ≪≫
    biprod.isoCoprod F G ≪≫ SheafOfModules.freeSumIso _ _ ≪≫
    (SheafOfModules.freeFunctor (R := W.toScheme.ringCatSheaf)).mapIso E.toIso

lemma endCoord (Y : Scheme.{u}) (n : ℕ) (i : ULift.{u} (Fin 1)) :
    (endpoint Y n).appTop (AffineSpace.coord Y i) = n := by
  unfold endpoint
  exact AffineSpace.homOfVector_appTop_coord _ _ _

noncomputable def pullIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (e : f ≫ g = h) (M : Z.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback h).obj M :=
  (pullbackComp f g).app M ≪≫ (pullbackCongr e).app M

end OMA.P_mo_357196

open OMA.P_mo_357196

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357196.main := by
  intro k fk fin X f int sm proj M N hM hN h0 h1
  let A := AffineLine X
  let B := AffineLine A
  let p : A ⟶ X := A ↘ X
  let q : B ⟶ A := B ↘ A
  let c : A ⟶ A := p ≫ endpoint X 0
  let a : B ⟶ A := AffineSpace.homOfVector (q ≫ p)
    (fun i ↦ q.appTop (AffineSpace.coord X i) * (1 - AffineSpace.coord A i))
  let b : B ⟶ A := AffineSpace.homOfVector (q ≫ p)
    (fun i ↦ q.appTop (AffineSpace.coord X i) * AffineSpace.coord A i)
  have hq0 : endpoint A 0 ≫ q = 𝟙 A :=
    AffineSpace.homOfVector_over _ _
  have hq1 : endpoint A 1 ≫ q = 𝟙 A :=
    AffineSpace.homOfVector_over _ _
  have hap : a ≫ p = q ≫ p := AffineSpace.homOfVector_over _ _
  have hbp : b ≫ p = q ≫ p := AffineSpace.homOfVector_over _ _
  have hcp : c ≫ p = p := by
    change (p ≫ endpoint X 0) ≫ p = p
    rw [Category.assoc, show endpoint X 0 ≫ p = 𝟙 X from
      AffineSpace.homOfVector_over _ _, Category.comp_id]
  have ac (i) : a.appTop (AffineSpace.coord X i) =
      q.appTop (AffineSpace.coord X i) * (1 - AffineSpace.coord A i) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have bc (i) : b.appTop (AffineSpace.coord X i) =
      q.appTop (AffineSpace.coord X i) * AffineSpace.coord A i :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have cc (i) : c.appTop (AffineSpace.coord X i) = 0 := by
    change (p ≫ endpoint X 0).appTop (AffineSpace.coord X i) = 0
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, endCoord, Nat.cast_zero, map_zero]
  have ha0 : endpoint A 0 ≫ a = 𝟙 A := by
    apply AffineSpace.hom_ext
    · change (endpoint A 0 ≫ a) ≫ p = (𝟙 A) ≫ p
      rw [Category.assoc, hap, ← Category.assoc, hq0]
    · intro i
      change (endpoint A 0 ≫ a).appTop (AffineSpace.coord X i) = _
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ac, map_mul, map_sub, map_one]
      rw [show (endpoint A 0).appTop (AffineSpace.coord A i) = 0 by rw [endCoord, Nat.cast_zero]]
      rw [sub_zero, mul_one, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hq0]
  have ha1 : endpoint A 1 ≫ a = c := by
    apply AffineSpace.hom_ext
    · change (endpoint A 1 ≫ a) ≫ p = c ≫ p
      rw [Category.assoc, hap, ← Category.assoc, hq1, hcp, Category.id_comp]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ac, map_mul, map_sub, map_one, cc]
      rw [show (endpoint A 1).appTop (AffineSpace.coord A i) = 1 by rw [endCoord, Nat.cast_one]]
      simp only [sub_self, mul_zero, map_zero]
  have hb0 : endpoint A 0 ≫ b = c := by
    apply AffineSpace.hom_ext
    · change (endpoint A 0 ≫ b) ≫ p = c ≫ p
      rw [Category.assoc, hbp, ← Category.assoc, hq0, hcp, Category.id_comp]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, bc, map_mul, cc]
      rw [show (endpoint A 0).appTop (AffineSpace.coord A i) = 0 by rw [endCoord, Nat.cast_zero]]
      simp only [mul_zero, map_zero]
  have hb1 : endpoint A 1 ≫ b = 𝟙 A := by
    apply AffineSpace.hom_ext
    · change (endpoint A 1 ≫ b) ≫ p = (𝟙 A) ≫ p
      rw [Category.assoc, hbp, ← Category.assoc, hq1]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, bc, map_mul]
      rw [show (endpoint A 1).appTop (AffineSpace.coord A i) = 1 by rw [endCoord, Nat.cast_one], mul_one,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hq1]
  let K := (Scheme.Modules.pullback c).obj M
  let L := (Scheme.Modules.pullback a).obj M
  let R := (Scheme.Modules.pullback b).obj N
  obtain ⟨e⟩ := h0
  have eK : (Scheme.Modules.pullback c).obj N ≅ K :=
    ((pullbackComp p (endpoint X 0)).app N).symm ≪≫
    (Scheme.Modules.pullback p).mapIso e.symm ≪≫ (pullbackComp p (endpoint X 0)).app M
  refine ⟨K, L ⊞ R, bundlePull c M hM, bundleSum L R (bundlePull a M hM)
    (bundlePull b N hN), ⟨?_⟩, ⟨?_⟩⟩
  · exact mapSum (Scheme.Modules.pullback (endpoint A 0)) L R ≪≫
      biprod.mapIso (pullIso _ _ _ ha0 M ≪≫ (pullbackId A).app M)
        (pullIso _ _ _ hb0 N ≪≫ eK)
  · exact mapSum (Scheme.Modules.pullback (endpoint A 1)) L R ≪≫
      biprod.mapIso (pullIso _ _ _ ha1 M)
        (pullIso _ _ _ hb1 N ≪≫ (pullbackId A).app N) ≪≫ biprod.braiding _ _
