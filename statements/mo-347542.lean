import Mathlib

/-!
# Can every functor F: Vect -> Top be lifted to a functor F_tilde: VectBun -> Bun? And if F: Vect -> Man?

Source: https://mathoverflow.net/questions/347542 (CNS709, 3 December 2019).
Credit: @Andyi955

The question asks whether every functor F from real finite-dimensional vector spaces to topological
spaces lifts to a functor from finite-rank real vector bundles to topological fiber bundles, and
likewise whether every functor from real finite-dimensional vector spaces to smooth manifolds lifts
to a functor from smooth finite-rank real vector bundles to smooth fiber bundles.

The answer to both questions is negative: without continuity (respectively smoothness) of F on
morphism spaces, no lift preserving base spaces, fiber inclusions, and the restriction to bundles
over a point can exist in general.
-/

namespace OMA.S_mo_347542

open CategoryTheory
open scoped Manifold ContDiff

/-- The category of finite-dimensional real vector spaces and linear maps. -/
abbrev FinVect : Type 1 := FGModuleCat.{0} ℝ

/-- The canonical finite-dimensional topology on a finite-dimensional real vector space,
induced by any linear isomorphism to a coordinate space. -/
noncomputable abbrev finVectTop (V : FinVect) : TopologicalSpace V :=
  TopologicalSpace.induced (Module.finBasis ℝ V).equivFun inferInstance

/-- The linear equivalence from a finite-dimensional real vector space to its coordinate space,
as a homeomorphism for the canonical topology. -/
noncomputable def finVectHomeo (V : FinVect) :
    letI : TopologicalSpace V := finVectTop V
    V ≃ₜ (Fin (Module.finrank ℝ V) → ℝ) :=
  letI : TopologicalSpace V := finVectTop V
  let e := (Module.finBasis ℝ V).equivFun.toEquiv
  { toEquiv := e
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr (by
      change Continuous (e ∘ e.symm)
      simpa using continuous_id) }

/-- A finite-dimensional smooth (C^infty) Hausdorff second-countable real manifold without
boundary, modeled on a finite-dimensional real normed space. -/
structure SmoothMan where
  carrier : Type
  model : Type
  modelNorm : NormedAddCommGroup model
  modelSpace : NormedSpace ℝ model
  modelFin : FiniteDimensional ℝ model
  top : TopologicalSpace carrier
  t2 : T2Space carrier
  secondCountable : SecondCountableTopology carrier
  charted : ChartedSpace model carrier
  smooth : IsManifold (modelWithCornersSelf ℝ model) (∞ : WithTop ℕ∞) carrier

instance (M : SmoothMan) : NormedAddCommGroup M.model := M.modelNorm
instance (M : SmoothMan) : NormedSpace ℝ M.model := M.modelSpace
instance (M : SmoothMan) : FiniteDimensional ℝ M.model := M.modelFin
instance (M : SmoothMan) : TopologicalSpace M.carrier := M.top
instance (M : SmoothMan) : T2Space M.carrier := M.t2
instance (M : SmoothMan) : SecondCountableTopology M.carrier := M.secondCountable
instance (M : SmoothMan) : ChartedSpace M.model M.carrier := M.charted
instance (M : SmoothMan) :
    IsManifold (modelWithCornersSelf ℝ M.model) (∞ : WithTop ℕ∞) M.carrier := M.smooth

/-- Smooth (C^infty) maps between finite-dimensional smooth manifolds. -/
structure SmoothManHom (M N : SmoothMan) where
  toFun : M.carrier → N.carrier
  contMDiff :
    ContMDiff (modelWithCornersSelf ℝ M.model) (modelWithCornersSelf ℝ N.model)
      (∞ : WithTop ℕ∞) toFun

instance : Category SmoothMan where
  Hom M N := SmoothManHom M N
  id _ := ⟨id, contMDiff_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.contMDiff.comp f.contMDiff⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The zero-dimensional one-point smooth manifold. -/
noncomputable abbrev ptMan : SmoothMan where
  carrier := Fin 0 → ℝ
  model := Fin 0 → ℝ
  modelNorm := inferInstance
  modelSpace := inferInstance
  modelFin := inferInstance
  top := inferInstance
  t2 := inferInstance
  secondCountable := inferInstance
  charted := inferInstance
  smooth := inferInstance

/-- Equip a finite-dimensional real vector space with its canonical smooth manifold structure. -/
noncomputable abbrev SmoothMan.ofFinVect (V : FinVect) : SmoothMan :=
  letI : TopologicalSpace V := finVectTop V
  let h : V ≃ₜ (Fin (Module.finrank ℝ V) → ℝ) := finVectHomeo V
  letI : T2Space V := h.isEmbedding.t2Space
  letI : SecondCountableTopology V := h.isEmbedding.secondCountableTopology
  letI : ChartedSpace (Fin (Module.finrank ℝ V) → ℝ) V :=
    h.toOpenPartialHomeomorph.singletonChartedSpace rfl
  letI : IsManifold (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ)) (∞ : WithTop ℕ∞) V :=
    h.toOpenPartialHomeomorph.isManifold_singleton rfl
  { carrier := V
    model := Fin (Module.finrank ℝ V) → ℝ
    modelNorm := inferInstance
    modelSpace := inferInstance
    modelFin := inferInstance
    top := inferInstance
    t2 := inferInstance
    secondCountable := inferInstance
    charted := inferInstance
    smooth := inferInstance }

/-- A linear map between finite-dimensional real vector spaces is smooth for the canonical
manifold structures. -/
noncomputable def SmoothMan.mapFinVect {V W : FinVect} (T : V ⟶ W) :
    SmoothManHom (SmoothMan.ofFinVect V) (SmoothMan.ofFinVect W) where
  toFun := T.hom.hom
  contMDiff := by
    let MV := SmoothMan.ofFinVect V
    let MW := SmoothMan.ofFinVect W
    let _ : TopologicalSpace V := MV.top
    let _ : TopologicalSpace W := MW.top
    let _ : ChartedSpace (Fin (Module.finrank ℝ V) → ℝ) V := MV.charted
    let _ : ChartedSpace (Fin (Module.finrank ℝ W) → ℝ) W := MW.charted
    let hV := finVectHomeo V
    let hW := finVectHomeo W
    let L : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
      (Module.finBasis ℝ W).equivFun.toLinearMap.comp
        (T.hom.hom.comp (Module.finBasis ℝ V).equivFun.symm.toLinearMap)
    intro x
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun v : V => hW.symm (L (hV v))) :=
        hW.symm.continuous.comp (L.continuous_of_finiteDimensional.comp hV.continuous)
      exact (hc.congr fun v => by
        change (Module.finBasis ℝ W).equivFun.symm
          ((Module.finBasis ℝ W).equivFun (T.hom.hom ((Module.finBasis ℝ V).equivFun.symm
            ((Module.finBasis ℝ V).equivFun v)))) = T.hom.hom v
        simp).continuousAt
    · exact (L.toContinuousLinearMap.contDiff (n := (∞ : WithTop ℕ∞))).contDiffAt.contDiffWithinAt.congr
        (fun _ _ => rfl) rfl

/-- Helper for the preimage of an open set along a smooth map. -/
abbrev smoothPreimage {M N : SmoothMan} (f : SmoothManHom M N)
    (U : TopologicalSpace.Opens N.carrier) : TopologicalSpace.Opens M.carrier :=
  ⟨f.toFun ⁻¹' (U : Set N.carrier), U.isOpen.preimage f.contMDiff.continuous⟩

/-- A locally trivial topological fiber bundle. -/
structure TopBun where
  base : Type
  total : Type
  baseTop : TopologicalSpace base
  totalTop : TopologicalSpace total
  proj : total → base
  continuous_proj : Continuous proj
  locallyTrivial : ∀ b : base,
    ∃ (U : Set base) (F : Type) (_ : TopologicalSpace F),
      IsOpen U ∧ b ∈ U ∧
      ∃ e : (proj ⁻¹' U) ≃ₜ (U × F),
        ∀ x : proj ⁻¹' U, (e x).1.1 = proj x.1

instance (X : TopBun) : TopologicalSpace X.base := X.baseTop
instance (X : TopBun) : TopologicalSpace X.total := X.totalTop

/-- Morphisms of topological fiber bundles. -/
structure TopBunHom (X Y : TopBun) where
  toFun : X.total → Y.total
  baseFun : X.base → Y.base
  continuous_toFun : Continuous toFun
  continuous_baseFun : Continuous baseFun
  comm : ∀ x, Y.proj (toFun x) = baseFun (X.proj x)

instance : Category TopBun where
  Hom X Y := TopBunHom X Y
  id _ := ⟨id, id, continuous_id, continuous_id, fun _ => rfl⟩
  comp f g :=
    ⟨g.toFun ∘ f.toFun, g.baseFun ∘ f.baseFun,
      g.continuous_toFun.comp f.continuous_toFun,
      g.continuous_baseFun.comp f.continuous_baseFun,
      fun x => by simp [Function.comp, f.comm, g.comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A locally trivial smooth (C^infty) fiber bundle. -/
structure SmoothBun where
  base : SmoothMan
  total : SmoothMan
  proj : SmoothManHom total base
  locallyTrivial : ∀ b : base.carrier,
    ∃ (U : TopologicalSpace.Opens base.carrier) (F : SmoothMan),
      b ∈ U ∧
      ∃ e : Diffeomorph
        (modelWithCornersSelf ℝ total.model)
        ((modelWithCornersSelf ℝ base.model).prod (modelWithCornersSelf ℝ F.model))
        (smoothPreimage proj U)
        (U × F.carrier)
        (∞ : WithTop ℕ∞),
        ∀ x : smoothPreimage proj U, (e x).1.1 = proj.toFun x.1

/-- Morphisms of smooth fiber bundles. -/
structure SmoothBunHom (X Y : SmoothBun) where
  toFun : SmoothManHom X.total Y.total
  baseFun : SmoothManHom X.base Y.base
  comm : ∀ x, Y.proj.toFun (toFun.toFun x) = baseFun.toFun (X.proj.toFun x)

instance : Category SmoothBun where
  Hom X Y := SmoothBunHom X Y
  id _ := ⟨⟨id, contMDiff_id⟩, ⟨id, contMDiff_id⟩, fun _ => rfl⟩
  comp f g :=
    ⟨⟨g.toFun.toFun ∘ f.toFun.toFun, g.toFun.contMDiff.comp f.toFun.contMDiff⟩,
      ⟨g.baseFun.toFun ∘ f.baseFun.toFun, g.baseFun.contMDiff.comp f.baseFun.contMDiff⟩,
      fun x => by simp [Function.comp, f.comm, g.comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A locally trivial finite-rank real topological vector bundle. -/
structure TopVectBun where
  base : Type
  total : Type
  baseTop : TopologicalSpace base
  totalTop : TopologicalSpace total
  proj : total → base
  continuous_proj : Continuous proj
  fiberAdd : ∀ b : base, AddCommGroup {x : total // proj x = b}
  fiberMod : ∀ b : base, Module ℝ {x : total // proj x = b}
  fiberFin : ∀ b : base, Module.Finite ℝ {x : total // proj x = b}
  locallyTrivial : ∀ b : base,
    ∃ (U : Set base) (r : ℕ), IsOpen U ∧ b ∈ U ∧
      ∃ e : (proj ⁻¹' U) ≃ₜ (U × (Fin r → ℝ)),
        (∀ x : proj ⁻¹' U, (e x).1.1 = proj x.1) ∧
        (∀ (u : U) (v w : {x : total // proj x = u.1}),
          (e ⟨(v + w).1, by simp [(v + w).2, u.2]⟩).2 =
            (e ⟨v.1, by simp [v.2, u.2]⟩).2 + (e ⟨w.1, by simp [w.2, u.2]⟩).2) ∧
        (∀ (u : U) (c : ℝ) (v : {x : total // proj x = u.1}),
          (e ⟨(c • v).1, by simp [(c • v).2, u.2]⟩).2 =
            c • (e ⟨v.1, by simp [v.2, u.2]⟩).2)

instance (E : TopVectBun) : TopologicalSpace E.base := E.baseTop
instance (E : TopVectBun) : TopologicalSpace E.total := E.totalTop
instance (E : TopVectBun) (b : E.base) : AddCommGroup {x : E.total // E.proj x = b} :=
  E.fiberAdd b
instance (E : TopVectBun) (b : E.base) : Module ℝ {x : E.total // E.proj x = b} :=
  E.fiberMod b
instance (E : TopVectBun) (b : E.base) : Module.Finite ℝ {x : E.total // E.proj x = b} :=
  E.fiberFin b

/-- Morphisms of real topological vector bundles (continuous bundle maps that are linear on each
fiber). -/
structure TopVectBunHom (E₁ E₂ : TopVectBun) where
  toFun : E₁.total → E₂.total
  baseFun : E₁.base → E₂.base
  continuous_toFun : Continuous toFun
  continuous_baseFun : Continuous baseFun
  comm : ∀ x, E₂.proj (toFun x) = baseFun (E₁.proj x)
  fiberLinear : ∀ b : E₁.base,
    ∃ L : {x : E₁.total // E₁.proj x = b} →ₗ[ℝ]
        {y : E₂.total // E₂.proj y = baseFun b},
      ∀ x : {x : E₁.total // E₁.proj x = b}, (L x).1 = toFun x.1

instance : Category TopVectBun where
  Hom E₁ E₂ := TopVectBunHom E₁ E₂
  id _ := ⟨id, id, continuous_id, continuous_id, fun _ => rfl, fun _ => ⟨LinearMap.id, fun _ => rfl⟩⟩
  comp f g :=
    ⟨g.toFun ∘ f.toFun, g.baseFun ∘ f.baseFun,
      g.continuous_toFun.comp f.continuous_toFun,
      g.continuous_baseFun.comp f.continuous_baseFun,
      fun x => by simp [Function.comp, f.comm, g.comm],
      fun b => by
        obtain ⟨L₁, hL₁⟩ := f.fiberLinear b
        obtain ⟨L₂, hL₂⟩ := g.fiberLinear (f.baseFun b)
        exact ⟨L₂.comp L₁, fun x => by simp [hL₂, hL₁]⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The fiber of a topological vector bundle over a point as an object of `FinVect`. -/
abbrev TopVectBun.fiberObj (E : TopVectBun) (b : E.base) : FinVect :=
  FGModuleCat.of ℝ {x : E.total // E.proj x = b}

/-- A finite-dimensional real vector space viewed as a topological vector bundle over a point. -/
noncomputable def TopVectBun.ofFinVectObj (V : FinVect) : TopVectBun :=
  letI : TopologicalSpace V := finVectTop V
  let h := finVectHomeo V
  let fiberEquiv : {x : V // (fun _ : V => ()) x = ()} ≃ V :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, rfl⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  letI : AddCommGroup {x : V // (fun _ : V => ()) x = ()} := fiberEquiv.addCommGroup
  letI : Module ℝ {x : V // (fun _ : V => ()) x = ()} := fiberEquiv.module ℝ
  letI : Module.Finite ℝ {x : V // (fun _ : V => ()) x = ()} :=
    Module.Finite.equiv (fiberEquiv.linearEquiv ℝ).symm
  { base := Unit
    total := V
    baseTop := inferInstance
    totalTop := finVectTop V
    proj := fun _ => ()
    continuous_proj := continuous_const
    fiberAdd := fun _ => inferInstance
    fiberMod := fun _ => inferInstance
    fiberFin := fun _ => inferInstance
    locallyTrivial := fun _ =>
      ⟨Set.univ, Module.finrank ℝ V, isOpen_univ, trivial,
        { toFun := fun x => (⟨(), trivial⟩, h x.1)
          invFun := fun p => ⟨h.symm p.2, trivial⟩
          left_inv := fun x => by ext; simp
          right_inv := fun p => by
            rcases p with ⟨⟨⟨⟩, _⟩, y⟩
            simp
          continuous_toFun := continuous_const.prodMk (h.continuous.comp continuous_subtype_val)
          continuous_invFun := (h.symm.continuous.comp continuous_snd).subtype_mk _ },
        fun _ => rfl,
        fun _ v w => by
          change (Module.finBasis ℝ V).equivFun (v.1 + w.1) = _
          exact map_add _ _ _,
        fun _ c v => by
          change (Module.finBasis ℝ V).equivFun (c • v.1) = _
          exact map_smul _ _ _⟩ }

/-- Embed finite-dimensional real vector spaces into topological vector bundles as bundles over
a point. -/
noncomputable def TopVectBun.ofFinVect : FinVect ⥤ TopVectBun where
  obj := TopVectBun.ofFinVectObj
  map {V W} T :=
    let bW : (TopVectBun.ofFinVectObj W).base := ()
    TopVectBunHom.mk
      (E₁ := TopVectBun.ofFinVectObj V)
      (E₂ := TopVectBun.ofFinVectObj W)
      T.hom.hom
      (fun _ => bW)
      (by
        let _ : TopologicalSpace V := finVectTop V
        let _ : TopologicalSpace W := finVectTop W
        let hV := finVectHomeo V
        let hW := finVectHomeo W
        let L : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
          (Module.finBasis ℝ W).equivFun.toLinearMap.comp
            (T.hom.hom.comp (Module.finBasis ℝ V).equivFun.symm.toLinearMap)
        have hcont : Continuous (fun v : V => hW.symm (L (hV v))) :=
          hW.symm.continuous.comp (L.continuous_of_finiteDimensional.comp hV.continuous)
        refine hcont.congr fun v => ?_
        change (Module.finBasis ℝ W).equivFun.symm
          ((Module.finBasis ℝ W).equivFun (T.hom.hom ((Module.finBasis ℝ V).equivFun.symm
            ((Module.finBasis ℝ V).equivFun v)))) = T.hom.hom v
        simp)
      continuous_const
      (fun _ => rfl)
      (fun _ =>
        ⟨{ toFun := fun x => ⟨T.hom.hom x.1, rfl⟩
           map_add' := fun x y => by
             apply Subtype.ext
             let x' : V := x.1
             let y' : V := y.1
             exact map_add T.hom.hom x' y'
           map_smul' := fun c x => by
             apply Subtype.ext
             let x' : V := x.1
             exact map_smul T.hom.hom c x' },
         fun _ => rfl⟩)
  map_id _ := by
    change TopVectBunHom.mk _ _ _ _ _ _ = TopVectBunHom.mk _ _ _ _ _ _
    congr 1
  map_comp _ _ := rfl

/-- Inclusion of the fiber over `b` into a topological vector bundle. -/
noncomputable def TopVectBun.fiberIncl (E : TopVectBun) (b : E.base) :
    TopVectBun.ofFinVect.obj (E.fiberObj b) ⟶ E :=
  TopVectBunHom.mk
    (E₁ := TopVectBun.ofFinVectObj (E.fiberObj b))
    (E₂ := E)
    (fun (x : {x : E.total // E.proj x = b}) => x.1)
    (fun _ => b)
    (by
      let V := E.fiberObj b
      let _ : TopologicalSpace V := finVectTop V
      obtain ⟨U, r, _, hb, e, he_proj, he_add, he_smul⟩ := E.locallyTrivial b
      let L : V →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun v => (e ⟨v.1, by simp [v.2, hb]⟩).2
          map_add' := fun v w => he_add ⟨b, hb⟩ v w
          map_smul' := fun c v => he_smul ⟨b, hb⟩ c v }
      let hV := finVectHomeo V
      let Lcoord : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
        L.comp (Module.finBasis ℝ V).equivFun.symm.toLinearMap
      have hL : Continuous L := by
        have hc : Continuous (fun v : V => Lcoord (hV v)) :=
          Lcoord.continuous_of_finiteDimensional.comp hV.continuous
        exact hc.congr fun v => by
          change L ((Module.finBasis ℝ V).equivFun.symm ((Module.finBasis ℝ V).equivFun v)) = L v
          simp
      have hpair : Continuous (fun v : V => (⟨b, hb⟩, L v) : V → U × (Fin r → ℝ)) :=
        continuous_const.prodMk hL
      have hcomp : Continuous (fun v : V => (e.symm (⟨b, hb⟩, L v)).1) :=
        continuous_subtype_val.comp (e.symm.continuous.comp hpair)
      refine hcomp.congr fun v => ?_
      have h1 : (⟨b, hb⟩, L v) = e ⟨v.1, by simp [v.2, hb]⟩ := by
        ext
        · exact ((he_proj ⟨v.1, by simp [v.2, hb]⟩).trans v.2).symm
        · rfl
      rw [h1, e.symm_apply_apply])
    continuous_const
    (fun (x : {x : E.total // E.proj x = b}) => x.2)
    (fun _ =>
      ⟨{ toFun := fun x => x.1
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl },
       fun _ => rfl⟩)

/-- A locally trivial finite-rank real smooth (C^infty) vector bundle. -/
structure SmoothVectBun where
  base : SmoothMan
  total : SmoothMan
  proj : SmoothManHom total base
  fiberAdd : ∀ b : base.carrier, AddCommGroup {x : total.carrier // proj.toFun x = b}
  fiberMod : ∀ b : base.carrier, Module ℝ {x : total.carrier // proj.toFun x = b}
  fiberFin : ∀ b : base.carrier, Module.Finite ℝ {x : total.carrier // proj.toFun x = b}
  locallyTrivial : ∀ b : base.carrier,
    ∃ (U : TopologicalSpace.Opens base.carrier) (r : ℕ), b ∈ U ∧
      ∃ e : Diffeomorph
        (modelWithCornersSelf ℝ total.model)
        ((modelWithCornersSelf ℝ base.model).prod (modelWithCornersSelf ℝ (Fin r → ℝ)))
        (smoothPreimage proj U)
        (U × (Fin r → ℝ))
        (∞ : WithTop ℕ∞),
        (∀ x : smoothPreimage proj U, (e x).1.1 = proj.toFun x.1) ∧
        (∀ (u : U) (v w : {x : total.carrier // proj.toFun x = u.1}),
          (e ⟨(v + w).1, show proj.toFun (v + w).1 ∈ U by rw [(v + w).2]; exact u.2⟩).2 =
            (e ⟨v.1, show proj.toFun v.1 ∈ U by rw [v.2]; exact u.2⟩).2 +
            (e ⟨w.1, show proj.toFun w.1 ∈ U by rw [w.2]; exact u.2⟩).2) ∧
        (∀ (u : U) (c : ℝ) (v : {x : total.carrier // proj.toFun x = u.1}),
          (e ⟨(c • v).1, show proj.toFun (c • v).1 ∈ U by rw [(c • v).2]; exact u.2⟩).2 =
            c • (e ⟨v.1, show proj.toFun v.1 ∈ U by rw [v.2]; exact u.2⟩).2)

instance (E : SmoothVectBun) (b : E.base.carrier) :
    AddCommGroup {x : E.total.carrier // E.proj.toFun x = b} := E.fiberAdd b
instance (E : SmoothVectBun) (b : E.base.carrier) :
    Module ℝ {x : E.total.carrier // E.proj.toFun x = b} := E.fiberMod b
instance (E : SmoothVectBun) (b : E.base.carrier) :
    Module.Finite ℝ {x : E.total.carrier // E.proj.toFun x = b} := E.fiberFin b

/-- Morphisms of smooth real vector bundles. -/
structure SmoothVectBunHom (E₁ E₂ : SmoothVectBun) where
  toFun : SmoothManHom E₁.total E₂.total
  baseFun : SmoothManHom E₁.base E₂.base
  comm : ∀ x, E₂.proj.toFun (toFun.toFun x) = baseFun.toFun (E₁.proj.toFun x)
  fiberLinear : ∀ b : E₁.base.carrier,
    ∃ L : {x : E₁.total.carrier // E₁.proj.toFun x = b} →ₗ[ℝ]
        {y : E₂.total.carrier // E₂.proj.toFun y = baseFun.toFun b},
      ∀ x : {x : E₁.total.carrier // E₁.proj.toFun x = b}, (L x).1 = toFun.toFun x.1

instance : Category SmoothVectBun where
  Hom E₁ E₂ := SmoothVectBunHom E₁ E₂
  id _ := ⟨⟨id, contMDiff_id⟩, ⟨id, contMDiff_id⟩, fun _ => rfl,
    fun _ => ⟨LinearMap.id, fun _ => rfl⟩⟩
  comp f g :=
    ⟨⟨g.toFun.toFun ∘ f.toFun.toFun, g.toFun.contMDiff.comp f.toFun.contMDiff⟩,
      ⟨g.baseFun.toFun ∘ f.baseFun.toFun, g.baseFun.contMDiff.comp f.baseFun.contMDiff⟩,
      fun x => by simp [Function.comp, f.comm, g.comm],
      fun b => by
        obtain ⟨L₁, hL₁⟩ := f.fiberLinear b
        obtain ⟨L₂, hL₂⟩ := g.fiberLinear (f.baseFun.toFun b)
        exact ⟨L₂.comp L₁, fun x => by simp [Function.comp, hL₂, hL₁]⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The fiber of a smooth vector bundle over a point as an object of `FinVect`. -/
abbrev SmoothVectBun.fiberObj (E : SmoothVectBun) (b : E.base.carrier) : FinVect :=
  FGModuleCat.of ℝ {x : E.total.carrier // E.proj.toFun x = b}

/-- A finite-dimensional real vector space viewed as a smooth vector bundle over a point. -/
noncomputable def SmoothVectBun.ofFinVectObj (V : FinVect) : SmoothVectBun :=
  let M := SmoothMan.ofFinVect V
  letI : TopologicalSpace V := M.top
  letI : ChartedSpace (Fin (Module.finrank ℝ V) → ℝ) V := M.charted
  let h := finVectHomeo V
  let projHom : SmoothManHom M ptMan := ⟨fun _ => 0, contMDiff_const⟩
  let fiberEquiv : ∀ b : ptMan.carrier, {x : V // projHom.toFun x = b} ≃ V :=
    fun b =>
      { toFun := Subtype.val
        invFun := fun v => ⟨v, Subsingleton.elim _ _⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  letI : ∀ b : ptMan.carrier, AddCommGroup {x : V // projHom.toFun x = b} :=
    fun b => (fiberEquiv b).addCommGroup
  letI : ∀ b : ptMan.carrier, Module ℝ {x : V // projHom.toFun x = b} :=
    fun b => (fiberEquiv b).module ℝ
  letI : ∀ b : ptMan.carrier, Module.Finite ℝ {x : V // projHom.toFun x = b} :=
    fun b => Module.Finite.equiv ((fiberEquiv b).linearEquiv ℝ).symm
  { base := ptMan
    total := M
    proj := projHom
    fiberAdd := fun _ => inferInstance
    fiberMod := fun _ => inferInstance
    fiberFin := fun _ => inferInstance
    locallyTrivial := fun _ =>
      ⟨⊤, Module.finrank ℝ V, trivial,
        { toFun := fun x => (⟨0, trivial⟩, h x.1)
          invFun := fun p => ⟨h.symm p.2, trivial⟩
          left_inv := fun x => by ext; simp
          right_inv := fun p => by
            rcases p with ⟨⟨u, hu⟩, y⟩
            refine Prod.ext (Subtype.ext (funext fun i => Fin.elim0 i)) ?_
            simp
          contMDiff_toFun := by
            refine ContMDiff.prodMk contMDiff_const ?_
            have hh : ContMDiff (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ))
                (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ)) (∞ : WithTop ℕ∞) h := by
              intro x
              rw [contMDiffAt_iff]
              refine ⟨h.continuous.continuousAt, ?_⟩
              exact contDiffWithinAt_id.congr (fun y _ => by
                change h (h.symm y) = y
                simp) (by change h (h.symm (h x)) = h x; simp)
            exact hh.comp contMDiff_subtype_val
          contMDiff_invFun := by
            have hhs : ContMDiff (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ))
                (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ)) (∞ : WithTop ℕ∞) h.symm := by
              intro y
              rw [contMDiffAt_iff]
              refine ⟨h.symm.continuous.continuousAt, ?_⟩
              exact contDiffWithinAt_id.congr (fun z _ => by
                change h (h.symm z) = z
                simp) (by change h (h.symm y) = y; simp)
            rw [← ContMDiff.subtypeVal_comp_iff]
            exact hhs.comp contMDiff_snd },
        fun _ => Subsingleton.elim _ _,
        fun _ v w => by
          change (Module.finBasis ℝ V).equivFun (v.1 + w.1) = _
          exact map_add _ _ _,
        fun _ c v => by
          change (Module.finBasis ℝ V).equivFun (c • v.1) = _
          exact map_smul _ _ _⟩ }

/-- Embed finite-dimensional real vector spaces into smooth vector bundles as bundles over
the one-point manifold. -/
noncomputable def SmoothVectBun.ofFinVect : FinVect ⥤ SmoothVectBun where
  obj := SmoothVectBun.ofFinVectObj
  map {V W} T := SmoothVectBunHom.mk
    (E₁ := SmoothVectBun.ofFinVectObj V)
    (E₂ := SmoothVectBun.ofFinVectObj W)
    (SmoothMan.mapFinVect T)
    ⟨fun (_ : (SmoothVectBun.ofFinVectObj V).base.carrier) =>
      ((0 : Fin 0 → ℝ) : (SmoothVectBun.ofFinVectObj W).base.carrier), contMDiff_const⟩
    (fun _ => funext fun i => Fin.elim0 i)
    (fun _ =>
      ⟨{ toFun := fun x => ⟨T.hom.hom x.1, funext fun i => Fin.elim0 i⟩
         map_add' := fun x y => by
           apply Subtype.ext
           let x' : V := x.1
           let y' : V := y.1
           exact map_add T.hom.hom x' y'
         map_smul' := fun c x => by
           apply Subtype.ext
           let x' : V := x.1
           exact map_smul T.hom.hom c x' },
       fun _ => rfl⟩)
  map_id _ := by
    change SmoothVectBunHom.mk _ _ _ _ = SmoothVectBunHom.mk _ _ _ _
    congr 1
    cases (⟨fun _ => 0, contMDiff_const⟩ : SmoothManHom ptMan ptMan)
    congr 1
    funext b i
    exact Fin.elim0 i
  map_comp _ _ := rfl

/-- Inclusion of the fiber over `b` into a smooth vector bundle. -/
noncomputable def SmoothVectBun.fiberIncl (E : SmoothVectBun) (b : E.base.carrier) :
    SmoothVectBun.ofFinVect.obj (E.fiberObj b) ⟶ E :=
  SmoothVectBunHom.mk
    (E₁ := SmoothVectBun.ofFinVectObj (E.fiberObj b))
    (E₂ := E)
    { toFun := fun (x : {x : E.total.carrier // E.proj.toFun x = b}) => x.1
      contMDiff := by
        let V := E.fiberObj b
        let MV := SmoothMan.ofFinVect V
        let _ : TopologicalSpace V := MV.top
        let _ : ChartedSpace (Fin (Module.finrank ℝ V) → ℝ) V := MV.charted
        let hV := finVectHomeo V
        obtain ⟨U, r, hb, e, he_proj, he_add, he_smul⟩ := E.locallyTrivial b
        let L : V →ₗ[ℝ] (Fin r → ℝ) :=
          { toFun := fun v => (e ⟨v.1, show E.proj.toFun v.1 ∈ U by rw [v.2]; exact hb⟩).2
            map_add' := fun v w => he_add ⟨b, hb⟩ v w
            map_smul' := fun c v => he_smul ⟨b, hb⟩ c v }
        let Lcoord : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
          L.comp (Module.finBasis ℝ V).equivFun.symm.toLinearMap
        have hL : ContMDiff (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ))
            (modelWithCornersSelf ℝ (Fin r → ℝ)) (∞ : WithTop ℕ∞) L := by
          intro v
          rw [contMDiffAt_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous (fun w : V => Lcoord (hV w)) :=
              Lcoord.continuous_of_finiteDimensional.comp hV.continuous
            exact (hc.congr fun w => by
              change L ((Module.finBasis ℝ V).equivFun.symm ((Module.finBasis ℝ V).equivFun w)) = L w
              simp).continuousAt
          · exact (Lcoord.toContinuousLinearMap.contDiff (n := (∞ : WithTop ℕ∞))).contDiffAt.contDiffWithinAt.congr
              (fun _ _ => rfl) rfl
        have hpair : ContMDiff (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ))
            ((modelWithCornersSelf ℝ E.base.model).prod (modelWithCornersSelf ℝ (Fin r → ℝ)))
            (∞ : WithTop ℕ∞) (fun v : V => ((⟨b, hb⟩ : U), L v)) :=
          contMDiff_const.prodMk hL
        have hcomp : ContMDiff (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ V) → ℝ))
            (modelWithCornersSelf ℝ E.total.model) (∞ : WithTop ℕ∞)
            (fun v : V => (e.symm (⟨b, hb⟩, L v)).1) :=
          contMDiff_subtype_val.comp (e.contMDiff_invFun.comp hpair)
        refine hcomp.congr fun v => ?_
        have h1 : ((⟨b, hb⟩ : U), L v) =
            e ⟨v.1, show E.proj.toFun v.1 ∈ U by rw [v.2]; exact hb⟩ := by
          ext
          · exact ((he_proj ⟨v.1, show E.proj.toFun v.1 ∈ U by rw [v.2]; exact hb⟩).trans v.2).symm
          · rfl
        rw [h1, e.symm_apply_apply] }
    ⟨fun _ => b, contMDiff_const⟩
    (fun (x : {x : E.total.carrier // E.proj.toFun x = b}) => x.2)
    (fun _ =>
      ⟨{ toFun := fun x => x.1
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl },
       fun _ => rfl⟩)

/-- A functor `Ftilde : TopVectBun ⥤ TopBun` lifts `F : FinVect ⥤ TopCat` if it preserves base
spaces and base maps up to natural homeomorphism, agrees with `F` on bundles over a point up to
natural homeomorphism, and maps each fiber inclusion surjectively onto the corresponding fiber. -/
def IsTopLift (F : FinVect ⥤ TopCat.{0}) (Ftilde : TopVectBun ⥤ TopBun) : Prop :=
  ∃ (baseEquiv : ∀ E : TopVectBun, (Ftilde.obj E).base ≃ₜ E.base)
    (ptEquiv : ∀ V : FinVect, (F.obj V) ≃ₜ (Ftilde.obj (TopVectBun.ofFinVect.obj V)).total),
    (∀ {E₁ E₂ : TopVectBun} (φ : E₁ ⟶ E₂) (b : (Ftilde.obj E₁).base),
      baseEquiv E₂ (TopBunHom.baseFun (Ftilde.map φ) b) =
        TopVectBunHom.baseFun φ (baseEquiv E₁ b)) ∧
    (∀ {V W : FinVect} (T : V ⟶ W) (x : F.obj V),
      TopBunHom.toFun (Ftilde.map (TopVectBun.ofFinVect.map T)) (ptEquiv V x) =
        ptEquiv W ((F.map T) x)) ∧
    (∀ (E : TopVectBun) (b : E.base) (y : (Ftilde.obj E).total),
      baseEquiv E ((Ftilde.obj E).proj y) = b →
      ∃ u : (Ftilde.obj (TopVectBun.ofFinVect.obj (E.fiberObj b))).total,
        TopBunHom.toFun (Ftilde.map (E.fiberIncl b)) u = y)

/-- A functor `Ftilde : SmoothVectBun ⥤ SmoothBun` lifts `F : FinVect ⥤ SmoothMan` if it preserves
base manifolds and base maps up to natural diffeomorphism, agrees with `F` on bundles over a point
up to natural diffeomorphism, and maps each fiber inclusion surjectively onto the corresponding
fiber. -/
def IsSmoothLift (F : FinVect ⥤ SmoothMan) (Ftilde : SmoothVectBun ⥤ SmoothBun) : Prop :=
  ∃ (baseEquiv : ∀ E : SmoothVectBun,
      Diffeomorph
        (modelWithCornersSelf ℝ (Ftilde.obj E).base.model)
        (modelWithCornersSelf ℝ E.base.model)
        (Ftilde.obj E).base.carrier E.base.carrier (∞ : WithTop ℕ∞))
    (ptEquiv : ∀ V : FinVect,
      Diffeomorph
        (modelWithCornersSelf ℝ (F.obj V).model)
        (modelWithCornersSelf ℝ (Ftilde.obj (SmoothVectBun.ofFinVect.obj V)).total.model)
        (F.obj V).carrier
        (Ftilde.obj (SmoothVectBun.ofFinVect.obj V)).total.carrier (∞ : WithTop ℕ∞)),
    (∀ {E₁ E₂ : SmoothVectBun} (φ : E₁ ⟶ E₂) (b : (Ftilde.obj E₁).base.carrier),
      baseEquiv E₂ ((SmoothBunHom.baseFun (Ftilde.map φ)).toFun b) =
        (SmoothVectBunHom.baseFun φ).toFun (baseEquiv E₁ b)) ∧
    (∀ {V W : FinVect} (T : V ⟶ W) (x : (F.obj V).carrier),
      (SmoothBunHom.toFun (Ftilde.map (SmoothVectBun.ofFinVect.map T))).toFun (ptEquiv V x) =
        ptEquiv W ((SmoothManHom.toFun (F.map T)) x)) ∧
    (∀ (E : SmoothVectBun) (b : E.base.carrier) (y : (Ftilde.obj E).total.carrier),
      baseEquiv E ((Ftilde.obj E).proj.toFun y) = b →
      ∃ u : (Ftilde.obj (SmoothVectBun.ofFinVect.obj (E.fiberObj b))).total.carrier,
        (SmoothBunHom.toFun (Ftilde.map (E.fiberIncl b))).toFun u = y)

/-- Not every functor from finite-dimensional real vector spaces to topological spaces lifts to a
functor from topological vector bundles to topological fiber bundles, and not every functor from
finite-dimensional real vector spaces to smooth manifolds lifts to a functor from smooth vector
bundles to smooth fiber bundles. -/
theorem main :
    (¬ ∀ F : FinVect ⥤ TopCat.{0}, ∃ Ftilde : TopVectBun ⥤ TopBun, IsTopLift F Ftilde) ∧
    (¬ ∀ F : FinVect ⥤ SmoothMan, ∃ Ftilde : SmoothVectBun ⥤ SmoothBun, IsSmoothLift F Ftilde) := by
  sorry

end OMA.S_mo_347542
