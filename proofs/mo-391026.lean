import OMAStatements.S_mo_391026
import Mathlib
-- Credit: @pankajarm

namespace OMA.P391026
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open OMA.S_mo_391026

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

theorem cc_nat {F G : C ⥤ D} (α : F ⟶ G) :
    F.mapConnectedComponents = G.mapConnectedComponents := by
  funext x
  induction x using Quotient.inductionOn with
  | h c => exact Quotient.sound (Zigzag.of_hom (α.app c))

theorem cc_comp {E : Type u} [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E)
    (x : ConnectedComponents C) :
    (F ⋙ G).mapConnectedComponents x = G.mapConnectedComponents (F.mapConnectedComponents x) := by
  induction x using Quotient.inductionOn
  rfl

theorem cc_id (x : ConnectedComponents C) : (𝟭 C).mapConnectedComponents x = x := by
  induction x using Quotient.inductionOn
  rfl

theorem adj_bij_left {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    Function.Bijective F.mapConnectedComponents := by
  have h1 : ∀ x, G.mapConnectedComponents (F.mapConnectedComponents x) = x := by
    intro x; rw [← cc_comp, ← cc_nat adj.unit, cc_id]
  have h2 : ∀ y, F.mapConnectedComponents (G.mapConnectedComponents y) = y := by
    intro y; rw [← cc_comp, cc_nat adj.counit, cc_id]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

theorem adj_bij_right {F : C ⥤ D} {G : D ⥤ C} (adj : G ⊣ F) :
    Function.Bijective F.mapConnectedComponents := by
  have h1 : ∀ x, G.mapConnectedComponents (F.mapConnectedComponents x) = x := by
    intro x; rw [← cc_comp, cc_nat adj.counit, cc_id]
  have h2 : ∀ y, F.mapConnectedComponents (G.mapConnectedComponents y) = y := by
    intro y; rw [← cc_comp, ← cc_nat adj.unit, cc_id]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

theorem adj_initial {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (h : HasInitial C) : HasInitial D := by
  have := adj.leftAdjoint_preservesColimits
  exact (IsInitial.isInitialObj F (⊥_ C) initialIsInitial).hasInitial

theorem adj_terminal {F : C ⥤ D} {G : D ⥤ C} (adj : G ⊣ F) (h : HasTerminal C) :
    HasTerminal D := by
  have := adj.rightAdjoint_preservesLimits
  exact (IsTerminal.isTerminalObj F (⊤_ C) terminalIsTerminal).hasTerminal

theorem mapπ₀_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.mapπ₀ f = SSet.mapπ₀ g := by
  funext x
  induction x with
  | mk x =>
    let K := H.toSimplicialObjectHomotopy
    have h0 := ConcreteCategory.congr_hom (K.h_zero_comp_δ_zero 0) x
    have h1 := ConcreteCategory.congr_hom (K.h_last_comp_δ_last 0) x
    simp only [types_comp_apply] at h0 h1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← h0, ← h1]
    exact SSet.π₀.sound (SSet.Edge.mk' _)

theorem mapπ₀_eq' {X Y : SSet.{u}} {f g : X ⟶ Y} (H : DirectHomotopy f g) :
    SSet.mapπ₀ f = SSet.mapπ₀ g := by
  rcases H with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact mapπ₀_eq H
  · exact (mapπ₀_eq H).symm

theorem hinv_bij {X Y : SSet.{u}} (f : X ⟶ Y) (h : HasHomotopyInverse f) :
    Function.Bijective (SSet.mapπ₀ f) := by
  obtain ⟨g, h1, h2⟩ := h
  have e1 := mapπ₀_eq' h1
  have e2 := mapπ₀_eq' h2
  refine ⟨Function.LeftInverse.injective (g := SSet.mapπ₀ g) (fun x => ?_),
    Function.RightInverse.surjective (g := SSet.mapπ₀ g) (fun y => ?_)⟩
  · rw [← SSet.mapπ₀_comp_apply, e1, SSet.mapπ₀_id_apply]
  · rw [← SSet.mapπ₀_comp_apply, e2, SSet.mapπ₀_id_apply]

def toPi (C : Type u) [SmallCategory C] : ConnectedComponents C → SSet.π₀ (nerve C) :=
  Quotient.lift (fun c => SSet.π₀.mk (nerveEquiv.symm c)) (by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hz ih =>
      refine ih.trans ?_
      rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact SSet.π₀.sound (nerve.edgeMk f)
      · exact (SSet.π₀.sound (nerve.edgeMk f)).symm)

def fromPi (C : Type u) [SmallCategory C] : SSet.π₀ (nerve C) → ConnectedComponents C :=
  SSet.π₀.lift (fun x => Quotient.mk _ (nerveEquiv x))
    (fun _ _ e => Quotient.sound (Zigzag.of_hom (nerve.homEquiv e)))

theorem from_to (x : ConnectedComponents C) : fromPi C (toPi C x) = x := by
  induction x using Quotient.inductionOn with
  | h c =>
    show Quotient.mk _ (nerveEquiv (nerveEquiv.symm c)) = _
    rw [Equiv.apply_symm_apply]

theorem to_from (x : SSet.π₀ (nerve C)) : toPi C (fromPi C x) = x := by
  induction x with
  | mk x =>
    exact congrArg (SSet.π₀.mk (X := nerve C)) ((nerveEquiv (C := C)).symm_apply_apply x)

theorem toPi_nat (F : C ⥤ D) (x : ConnectedComponents C) :
    toPi D (F.mapConnectedComponents x) = SSet.mapπ₀ (nerveMap F) (toPi C x) := by
  induction x using Quotient.inductionOn with
  | h c =>
    show SSet.π₀.mk (X := nerve D) (nerveEquiv.symm (F.obj c)) =
      SSet.mapπ₀ (nerveMap F) (SSet.π₀.mk (X := nerve C) (nerveEquiv.symm c))
    exact (congrArg (SSet.π₀.mk (X := nerve D)) (nerveMap_app_mk₀ F c)).symm

theorem bij_of_π₀ (F : C ⥤ D) (h : Function.Bijective (SSet.mapπ₀ (nerveMap F))) :
    Function.Bijective F.mapConnectedComponents := by
  have e : F.mapConnectedComponents = fromPi D ∘ SSet.mapπ₀ (nerveMap F) ∘ toPi C := by
    funext x
    simp only [Function.comp_apply, ← toPi_nat, from_to]
  rw [e]
  have b1 : Function.Bijective (toPi C) :=
    ⟨Function.LeftInverse.injective (g := fromPi C) from_to,
      Function.RightInverse.surjective (g := fromPi C) to_from⟩
  have b2 : Function.Bijective (fromPi D) :=
    ⟨Function.LeftInverse.injective (g := toPi D) to_from,
      Function.RightInverse.surjective (g := toPi D) from_to⟩
  exact b2.comp (h.comp b1)

end OMA.P391026
namespace OMA.P391026
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open OMA.S_mo_391026

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

instance ccTop (C : Type u) [SmallCategory C] :
    TopologicalSpace (CategoryTheory.ConnectedComponents C) := ⊥

instance ccDisc (C : Type u) [SmallCategory C] :
    DiscreteTopology (CategoryTheory.ConnectedComponents C) := ⟨rfl⟩

abbrev discCC (C : Type u) [SmallCategory C] : TopCat.{u} :=
  TopCat.of (CategoryTheory.ConnectedComponents C)

def kappa0 (C : Type u) [SmallCategory C] :
    nerve C ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ((discCC C : TopCat.{u}) : Type u) where
  app n := TypeCat.ofHom (fun s => (Quotient.mk _ (s.obj ⟨0, by omega⟩) :
    CategoryTheory.ConnectedComponents C))
  naturality := by
    intro n m θ
    ext s
    show (Quotient.mk _ (((nerve C).map θ s).obj ⟨0, by omega⟩) :
      CategoryTheory.ConnectedComponents C) = Quotient.mk _ (s.obj ⟨0, by omega⟩)
    exact Quotient.sound (Zigzag.of_inv (s.map (homOfLE (Fin.zero_le _))))

noncomputable def kappa (C : Type u) [SmallCategory C] :
    nerve C ⟶ TopCat.toSSet.obj (discCC C) :=
  kappa0 C ≫ (TopCat.toSSetIsoConst (discCC C)).inv

noncomputable def cmap (C : Type u) [SmallCategory C] : SSet.toTop.obj (nerve C) ⟶ discCC C :=
  (sSetTopAdj.homEquiv _ _).symm (kappa C)

noncomputable def psi (C : Type u) [SmallCategory C] :
    ZerothHomotopy (SSet.toTop.obj (nerve C)) → CategoryTheory.ConnectedComponents C :=
  ZerothHomotopy.lift (fun p => cmap C p) (by
    intro x y γ
    have hc : Continuous (fun t => cmap C (γ t)) := (cmap C).hom.continuous.comp γ.continuous
    have := PreconnectedSpace.constant (Y := CategoryTheory.ConnectedComponents C) inferInstance hc
      (x := 0) (y := 1)
    simpa using this)

noncomputable def pt (c : C) : SSet.toTop.obj (nerve C) :=
  SSet.toTop.map (SSet.yonedaEquiv.symm (nerveEquiv.symm c : (nerve C) _⦋0⦌)) default

theorem psi_pt (c : C) : cmap C (pt c) = Quotient.mk _ c := by
  have h1 := Adjunction.homEquiv_naturality_left_symm sSetTopAdj
    (SSet.yonedaEquiv.symm (nerveEquiv.symm c : (nerve C) _⦋0⦌)) (kappa C)
  have h2 := sSetTopAdj_homEquiv_stdSimplex_zero ((sSetTopAdj.homEquiv _ _).symm
    (SSet.yonedaEquiv.symm (nerveEquiv.symm c : (nerve C) _⦋0⦌) ≫ kappa C))
  rw [Equiv.apply_symm_apply] at h2
  have h3 := congrArg SSet.yonedaEquiv h2
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h3
  simp only [Equiv.apply_symm_apply] at h3
  have h4 : cmap C (pt c) = ((sSetTopAdj.homEquiv _ _).symm
    (SSet.yonedaEquiv.symm (nerveEquiv.symm c : (nerve C) _⦋0⦌) ≫ kappa C)) default := by
    rw [h1]; rfl
  rw [h4]
  apply TopCat.toSSetObj₀Equiv.symm.injective
  rw [← h3]
  rfl

theorem path_mor {x y : C} (f : x ⟶ y) :
    ZerothHomotopy.mk (pt x) = ZerothHomotopy.mk (pt y) := by
  let σ := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  have hx : pt x = SSet.toTop.map σ (SSet.toTop.map (SSet.stdSimplex.δ (n := 0) (1 : Fin 2)) default) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    rw [(nerve.edgeMk f).src_eq]; rfl
  have hy : pt y = SSet.toTop.map σ (SSet.toTop.map (SSet.stdSimplex.δ (n := 0) (0 : Fin 2)) default) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    rw [(nerve.edgeMk f).tgt_eq]; rfl
  rw [hx, hy]
  apply ZerothHomotopy.sound
  apply Joined.somePath
  refine Joined.map ?_ (SSet.toTop.map σ).hom.continuous
  set e := SimplexCategory.toTopHomeo ⦋1⦌
  set a := SSet.toTop.map (SSet.stdSimplex.δ (n := 0) (1 : Fin 2)) default
  set b := SSet.toTop.map (SSet.stdSimplex.δ (n := 0) (0 : Fin 2)) default
  have hS := (convex_stdSimplex ℝ (Fin (⦋1⦌.len + 1))).isPathConnected ⟨_, (e a).2⟩
  have hj := (hS.joinedIn _ (e a).2 _ (e b).2).joined_subtype
  have := hj.map e.symm.continuous
  simpa using this

theorem zig_pt {x y : C} (h : Zigzag x y) :
    ZerothHomotopy.mk (pt x) = ZerothHomotopy.mk (pt y) := by
  induction h with
  | refl => rfl
  | tail _ hz ih =>
    refine ih.trans ?_
    rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact path_mor f
    · exact (path_mor f).symm

theorem pt_nat (F : C ⥤ D) (c : C) : SSet.toTop.map (nerveMap F) (pt c) = pt (F.obj c) := by
  unfold pt
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have e : SSet.yonedaEquiv.symm (nerveEquiv.symm c : (nerve C) _⦋0⦌) ≫ nerveMap F =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (F.obj c) : (nerve D) _⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    simp only [Equiv.apply_symm_apply]
    exact nerveMap_app_mk₀ F c
  rw [e]

theorem cmap_nat (F : C ⥤ D) (p : SSet.toTop.obj (nerve C)) :
    cmap D (SSet.toTop.map (nerveMap F) p) = F.mapConnectedComponents (cmap C p) := by
  let dm : discCC C ⟶ discCC D := TopCat.ofHom ⟨F.mapConnectedComponents, continuous_of_discreteTopology⟩
  have key : SSet.toTop.map (nerveMap F) ≫ cmap D = cmap C ≫ dm := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [cmap, Equiv.apply_symm_apply]
    ext n s
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext z
    rfl
  exact ConcreteCategory.congr_hom key p

theorem bij_of_weak (F : C ⥤ D)
    (h : Function.Bijective (pathComponentMap (SSet.toTop.map (nerveMap F)))) :
    Function.Bijective F.mapConnectedComponents := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    have hz : Zigzag (F.obj x) (F.obj y) := Quotient.exact hab
    have e1 := zig_pt hz
    rw [← pt_nat, ← pt_nat] at e1
    have e2 : ZerothHomotopy.mk (pt x) = ZerothHomotopy.mk (pt y) := h.1 e1
    have := congrArg (psi C) e2
    simp only [psi, ZerothHomotopy.lift_mk] at this
    rw [psi_pt, psi_pt] at this
    exact this
  · intro b
    induction b using Quotient.inductionOn with | h d => ?_
    obtain ⟨z, hz⟩ := h.2 (ZerothHomotopy.mk (pt d))
    induction z with | mk p => ?_
    refine ⟨cmap C p, ?_⟩
    rw [← cmap_nat]
    have := congrArg (psi D) hz
    simp only [psi, pathComponentMap, ZerothHomotopy.lift_mk] at this
    rw [psi_pt] at this
    exact this

end OMA.P391026

open OMA.S_mo_391026 OMA.P391026 in
theorem OMA.solution : type_of% @OMA.S_mo_391026.main := by
  intro C D _ _ F
  refine ⟨fun h => ⟨?_, fun hi ht => ?_⟩, fun h => bij_of_π₀ F (hinv_bij _ h),
    fun h => bij_of_weak F h.1⟩
  · rcases h with ⟨G, ⟨adj⟩⟩ | ⟨G, ⟨adj⟩⟩
    · exact adj_bij_left adj
    · exact adj_bij_right adj
  · rcases h with ⟨G, ⟨adj⟩⟩ | ⟨G, ⟨adj⟩⟩
    · exact Or.inl (adj_initial adj hi)
    · exact Or.inr (adj_terminal adj ht)
