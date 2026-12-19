import OMAStatements.S_mo_443379

namespace OMA.S_mo_443379

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Simplicial
open scoped unitInterval

universe u

private lemma isoEndpoint_app (i : Fin 2) (T : SSet.{u}) (t : T _⦋0⦌) :
    (isoEndpoint i T).app _ t = (ComposableArrows.mk₀ (Codiscrete.mk (ULift.up i)), t) := by
  rfl

private def walkingIso_edge {T : SSet.{u}} (t : T _⦋0⦌) (a b : WalkingIso _⦋0⦌) :
    (WalkingIso ⊗ T).Edge (a, t) (b, t) := by
  let e : WalkingIso.Edge a b := nerve.homEquiv.symm (Codiscrete.iso _ _).hom
  let d : T.Edge t t := SSet.Edge.id t
  exact SSet.Edge.mk (e.edge, d.edge)
    (Prod.ext e.src_eq d.src_eq) (Prod.ext e.tgt_eq d.tgt_eq)

private lemma image_walkingIso_vertex {T : SSet.{u}}
    (F : WalkingIso ⊗ T ⟶ nerve (ULift.{u} (Fin 2))) (t : T _⦋0⦌)
    (a b : WalkingIso _⦋0⦌) : F.app _ (a, t) = F.app _ (b, t) := by
  apply nerveEquiv.injective
  exact le_antisymm
    (leOfHom (nerve.homEquiv ((walkingIso_edge t a b).map F)))
    (leOfHom (nerve.homEquiv ((walkingIso_edge t b a).map F)))

private lemma walkingIso_image_constant {T : SSet.{u}}
    (F : WalkingIso ⊗ T ⟶ nerve (ULift.{u} (Fin 2))) (y : nerve (ULift.{u} (Fin 2)) _⦋0⦌)
    (h : isoEndpoint 1 T ≫ F = SSet.const y) : F = SSet.const y := by
  have hv (a : WalkingIso _⦋0⦌) (b : T _⦋0⦌) :
      F.app _ (a, b) = (SSet.const (X := WalkingIso ⊗ T) y).app _ (a, b) := by
    calc
      _ = F.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (Codiscrete.mk (ULift.up (1 : Fin 2))), b) :=
        image_walkingIso_vertex F b _ _
      _ = _ := by
        have e := congrArg (fun k : T ⟶ nerve (ULift.{u} (Fin 2)) => k.app _ b) h
        change F.app _ ((isoEndpoint 1 T).app _ b) = _ at e
        rw [isoEndpoint_app] at e
        exact e
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro q
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  let f : n ⟶ Opposite.op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop i).op
  have e : F.app _ ((WalkingIso ⊗ T).map f q) =
      (SSet.const y).app _ ((WalkingIso ⊗ T).map f q) := by
    obtain ⟨a, b⟩ := (WalkingIso ⊗ T).map f q
    exact hv a b
  rw [NatTrans.naturality_apply F, NatTrans.naturality_apply (SSet.const y)] at e
  exact congrArg (fun z : ComposableArrows (ULift.{u} (Fin 2)) 0 => z.obj 0) e

-- The two endpoints and the ordered interval, as nerves.
private abbrev C₀ : SSet.{u} := nerve (Discrete (ULift.{u} (Fin 2)))
private abbrev D₁ : SSet.{u} := nerve (ULift.{u} (Fin 2))

private def inclusion : C₀.{u} ⟶ D₁.{u} := nerveMap (Discrete.functor id)

private def sourceVertex (i : Fin 2) : C₀.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (Discrete.mk (ULift.up i))

private lemma inclusion_vertex (i : Fin 2) :
    inclusion.app _ (sourceVertex.{u} i) = ComposableArrows.mk₀ (ULift.up i) :=
  nerveMap_app_mk₀ _ _

private lemma inclusion_injective (n : SimplexCategoryᵒᵖ) : Function.Injective (inclusion.app n) := by
  intro a b h
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  exact congrArg Discrete.mk (congrArg (fun z : D₁.obj n => z.obj i) h)

private lemma inclusion_mono : Mono inclusion.{u} := by
  constructor
  intro Z f g h
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  exact inclusion_injective n (congrArg (fun k : Z ⟶ D₁.{u} => k.app n z) h)

private def singleFiberSimplex (y : D₁.{u} _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    (joyalFiber inclusion.{u} y).obj n :=
  ⟨⟨SSet.const (sourceVertex.{u} (nerveEquiv y).down), SSet.const y⟩, by
    constructor
    · rw [SSet.comp_const, SSet.const_comp, inclusion_vertex]
      exact congrArg SSet.const (nerveEquiv.symm_apply_apply y).symm
    · exact SSet.comp_const _ _⟩

private lemma fiberSimplex_eq (y : D₁.{u} _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (q : (joyalFiber inclusion.{u} y).obj n) : q = singleFiberSimplex.{u} y n := by
  have hp : q.1.2 = SSet.const y := walkingIso_image_constant _ _ q.2.2
  have h₀ := q.2.1
  rw [hp, SSet.comp_const] at h₀
  have := inclusion_mono.{u}
  apply Subtype.ext
  refine Prod.ext ?_ hp
  apply (cancel_mono inclusion.{u}).mp
  exact h₀.symm.trans (singleFiberSimplex.{u} y n).2.1

private noncomputable def fiberIsoPoint (y : D₁.{u} _⦋0⦌) : joyalFiber inclusion.{u} y ≅ Δ[0] :=
  (Limits.IsTerminal.ofUniqueHom (Y := joyalFiber inclusion.{u} y)
    (fun T => NatTrans.mk (fun n => ↾fun _ => singleFiberSimplex.{u} y n) (by
      intro n m f
      apply ConcreteCategory.hom_ext
      intro z
      exact (fiberSimplex_eq y m _).trans (fiberSimplex_eq y m _).symm))
    (fun T f => by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      exact fiberSimplex_eq y n _)).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀

private lemma weaklyContractible_of_unique (T : Type*) [TopologicalSpace T] [Unique T] :
    weaklyContractible T := by
  refine ⟨⟨⟨default⟩, fun a b => ?_⟩, fun x n => ⟨?_⟩⟩
  · obtain rfl : b = a := Subsingleton.elim _ _
    exact ⟨Path.refl _⟩
  · rintro ⟨a⟩ ⟨b⟩
    have e : a = b := by
      apply Subtype.ext
      ext v
      exact Subsingleton.elim _ _
    rw [e]

private lemma joyalFibers_contractible (y : D₁.{u} _⦋0⦌) :
    weaklyContractible (|joyalFiber inclusion.{u} y| : Type u) := by
  let : Unique (|joyalFiber inclusion.{u} y| : Type u) :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso (fiberIsoPoint.{u} y))).unique
  exact weaklyContractible_of_unique _

-- Sending a simplex to the label of its unique vertex gives a continuous label after realization.
private noncomputable def labelMap : C₀.{u} ⟶ TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin 2))) where
  app n := ↾fun z => (SSet.const (X := C₀.{u})
    (TopCat.toSSetObj₀Equiv.symm (z.obj 0).as)).app n z
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro z
    let c : C₀.{u} ⟶ TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin 2))) :=
      SSet.const (TopCat.toSSetObj₀Equiv.symm (z.obj 0).as)
    have h : ((C₀.{u}.map f z).obj 0).as = (z.obj 0).as :=
      (z.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).down.down.symm
    change (SSet.const (X := C₀.{u}) (TopCat.toSSetObj₀Equiv.symm ((C₀.{u}.map f z).obj 0).as)).app m
      (C₀.{u}.map f z) = (TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin 2)))).map f (c.app n z)
    rw [h]
    exact c.naturality_apply f z

private noncomputable def label : |C₀.{u}| ⟶ TopCat.of (ULift.{u} (Fin 2)) :=
  (sSetTopAdj.homEquiv _ _).symm labelMap.{u}

private lemma const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (z : X _⦋0⦌) :
    (SSet.const y).app _ z = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id]
  change Y.map (𝟙 (Opposite.op ⦋0⦌)) y = y
  rw [CategoryTheory.Functor.map_id]
  rfl

private lemma labelMap_vertex (i : Fin 2) :
    labelMap.{u}.app (Opposite.op ⦋0⦌) (sourceVertex.{u} i) =
      TopCat.toSSetObj₀Equiv.symm (ULift.up.{u} i) := by
  let T := TopCat.of (ULift.{u} (Fin 2))
  let v := (TopCat.toSSetObj₀Equiv (X := T)).symm (ULift.up i)
  change (TopCat.toSSet.obj T).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
  rw [SimplexCategory.const_eq_id]
  change (TopCat.toSSet.obj T).map (𝟙 (Opposite.op ⦋0⦌)) v = v
  rw [CategoryTheory.Functor.map_id]
  rfl

private lemma label_realizedVertex (i : Fin 2) :
    label.{u} (realizedVertex (sourceVertex.{u} i)) = ULift.up.{u} i := by
  let m : (Δ[0] : SSet.{u}) ⟶ C₀.{u} := SSet.const (sourceVertex.{u} i)
  have h := sSetTopAdj.homEquiv_naturality_left m label.{u}
  rw [sSetTopAdj_homEquiv_stdSimplex_zero] at h
  simp only [label, Equiv.apply_symm_apply] at h
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have e := congrArg (fun k => TopCat.toSSetObj₀Equiv (k.app (Opposite.op ⦋0⦌) z)) h
  simp only [SSet.comp_app, CategoryTheory.comp_apply, m, const_app_vertex,
    labelMap_vertex, Equiv.apply_symm_apply] at e
  exact e

private noncomputable def intervalHomeo : (|D₁.{u}| : Type u) ≃ₜ I :=
  (TopCat.homeoOfIso ((SSet.toTop.mapIso (SSet.stdSimplex.isoNerve 1)).symm ≪≫
    SSet.stdSimplex.toTopObjIsoI)).trans Homeomorph.ulift

private lemma quillenFiber_disconnected (y : D₁.{u} _⦋0⦌) :
    ¬ PathConnectedSpace (quillenFiber inclusion.{u} y) := by
  have : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have : PathConnectedSpace (|D₁.{u}| : Type u) :=
    intervalHomeo.symm.surjective.pathConnectedSpace intervalHomeo.symm.continuous
  let x (i : Fin 2) := realizedVertex (sourceVertex.{u} i)
  let q (i : Fin 2) : quillenFiber inclusion.{u} y :=
    let γ := PathConnectedSpace.somePath (SSet.toTop.map inclusion.{u} (x i)) (realizedVertex y)
    ⟨(x i, γ.toContinuousMap), γ.source, γ.target⟩
  intro H
  obtain ⟨γ⟩ := H.joined (q 0) (q 1)
  let c : quillenFiber inclusion.{u} y → Fin 2 := fun z => (label.{u} z.1.1).down
  have hc : Continuous c :=
    continuous_uliftDown.comp (label.{u}.hom.continuous.comp (continuous_fst.comp continuous_subtype_val))
  have hconst := (isPreconnected_range (hc.comp γ.continuous)).subsingleton
    (Set.mem_range_self (0 : I)) (Set.mem_range_self (1 : I))
  change c (γ 0) = c (γ 1) at hconst
  rw [γ.source, γ.target] at hconst
  change (label.{u} (realizedVertex (sourceVertex.{u} 0))).down =
    (label.{u} (realizedVertex (sourceVertex.{u} 1))).down at hconst
  rw [label_realizedVertex, label_realizedVertex] at hconst
  exact (by decide : (0 : Fin 2) ≠ 1) hconst

end OMA.S_mo_443379

open OMA.S_mo_443379 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443379.main) := by
  intro H
  have h := H C₀ D₁ inclusion joyalFibers_contractible (CategoryTheory.ComposableArrows.mk₀ (ULift.up (0 : Fin 2)))
  exact quillenFiber_disconnected _ h.1
