import OMAStatements.S_mo_491318
import Mathlib

open CategoryTheory Opposite AlgebraicTopology TopologicalSpace
namespace OMA_Helpers
open OMA.S_mo_491318

lemma cohom_eq {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) (n : ℕ) :
    (cohom n).map (sing.map f.op) = (cohom n).map (sing.map g.op) := by
  have h := H.congr_homologyMap_singularChainComplexFunctor (C := Vecᵒᵖ) (op (ModuleCat.of ℂ ℂ)) n
  exact congrArg Quiver.Hom.unop h

lemma cohom_id (X : TopCat.{0}) (n : ℕ) : (cohom n).map (sing.map (𝟙 X).op) = 𝟙 _ :=
  (congrArg (cohom n).map (sing.map_id (op X))).trans ((cohom n).map_id _)

lemma cohom_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (cohom n).map (sing.map (f ≫ g).op) =
      (cohom n).map (sing.map g.op) ≫ (cohom n).map (sing.map f.op) :=
  (congrArg (cohom n).map (sing.map_comp g.op f.op)).trans ((cohom n).map_comp _ _)

lemma iso_of_equiv {X Y : TopCat.{0}} (j : X ⟶ Y) (r : Y ⟶ X)
    (H : TopCat.Homotopy (j ≫ r) (𝟙 X)) (K : TopCat.Homotopy (r ≫ j) (𝟙 Y)) (n : ℕ) :
    IsIso ((cohom n).map (sing.map j.op)) :=
  ⟨(cohom n).map (sing.map r.op),
    (cohom_comp r j n).symm.trans ((cohom_eq K n).trans (cohom_id Y n)),
    (cohom_comp j r n).symm.trans ((cohom_eq H n).trans (cohom_id X n))⟩

lemma stalk_iso {X : TopCat.{0}} {F G : X.Presheaf Vec} (a : F ⟶ G) {S : Set (Opens X)}
    (hS : Opens.IsBasis S) (h : ∀ U ∈ S, IsIso (a.app (op U))) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor Vec x).map a) := by
  have hb : ∀ U ∈ S, Function.Bijective (a.app (op U)) := fun U hU => by
    have := h U hU
    exact ConcreteCategory.bijective_of_isIso _
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hS (fun U hU => (hb U hU).1) x, ?_⟩
  intro t
  obtain ⟨U, m, hU, s, rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hS G x t
  obtain ⟨s', rfl⟩ := (hb U hU).2 s
  exact ⟨F.germ U x m s', TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _⟩

variable {B E : Type} [TopologicalSpace B] [TopologicalSpace E]

lemma key (p : C(E, B)) (O : Opens B) (L : ContinuousMap (↥(O : Set B) × ↥(p ⁻¹' (O : Set B))) E)
    (h1 : ∀ (x : (O : Set B)) (y : (p ⁻¹' (O : Set B))), p (L (x,y)) = x.val)
    (h2 : ∀ y : (p ⁻¹' (O : Set B)), L ((⟨p y.val, y.property⟩ : (O : Set B)), y) = y.val)
    (W S : Set B) (T : Set E) (hT : ∀ y, y ∈ T ↔ p y ∈ S) (hWS : W ⊆ S) (hSO : S ⊆ O)
    (b : B) (hb : b ∈ W) (cW : Contracts W) (cS : Contracts S)
    (hj : p ⁻¹' W ⊆ T) (n : ℕ) :
    IsIso ((cohom n).map (sing.map (inclusion hj).op)) := by
  obtain ⟨HW⟩ := cW ⟨b, hb⟩
  obtain ⟨HS⟩ := cS ⟨b, hWS hb⟩
  let r : TopCat.of T ⟶ TopCat.of (p ⁻¹' W) := TopCat.ofHom
    ⟨fun y => ⟨L (⟨b, hSO (hWS hb)⟩, ⟨y.1, hSO ((hT _).1 y.2)⟩), by
      show p _ ∈ W
      rw [h1]; exact hb⟩, by fun_prop⟩
  refine iso_of_equiv (inclusion hj) r (ContinuousMap.Homotopy.symm ?_)
    (ContinuousMap.Homotopy.symm ?_) n
  · exact
      { toFun := fun q => ⟨L (⟨(HW (q.1, ⟨p q.2.1, q.2.2⟩)).1, hSO (hWS (HW (q.1, ⟨p q.2.1, q.2.2⟩)).2)⟩,
            ⟨q.2.1, hSO (hWS q.2.2)⟩), by
              show p _ ∈ W
              rw [h1]; exact (HW (q.1, ⟨p q.2.1, q.2.2⟩)).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y => by
          apply Subtype.ext
          simp only [ContinuousMap.Homotopy.apply_zero]
          exact h2 ⟨y.1, hSO (hWS y.2)⟩
        map_one_left := fun y => by
          apply Subtype.ext
          simp only [ContinuousMap.Homotopy.apply_one]
          rfl }
  · exact
      { toFun := fun q => ⟨L (⟨(HS (q.1, ⟨p q.2.1, (hT _).1 q.2.2⟩)).1, hSO (HS (q.1, ⟨p q.2.1, (hT _).1 q.2.2⟩)).2⟩,
            ⟨q.2.1, hSO ((hT _).1 q.2.2)⟩), by
              rw [hT, h1]; exact (HS (q.1, ⟨p q.2.1, (hT _).1 q.2.2⟩)).2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun y => by
          apply Subtype.ext
          simp only [ContinuousMap.Homotopy.apply_zero]
          exact h2 ⟨y.1, hSO ((hT _).1 y.2)⟩
        map_one_left := fun y => by
          apply Subtype.ext
          simp only [ContinuousMap.Homotopy.apply_one]
          rfl }

end OMA_Helpers

open OMA.S_mo_491318 in
theorem OMA.solution : type_of% @OMA.S_mo_491318.main := by
  intro B E _ _ ι _ p U V hV hG hL b n
  obtain ⟨_, hC, hB⟩ := hG
  refine OMA_Helpers.stalk_iso (X := TopCat.of B) _ hB ?_ b
  rintro W ⟨⟨w, hw⟩, ⟨i, hi⟩, cW⟩
  obtain ⟨L, h1, h2⟩ := hL i
  exact OMA_Helpers.key p (U i) L h1 h2 W (meet (fun i => (U i : Set B)) (indices U W))
    (meet V (indices U W)) (fun y => forall₂_congr fun i _ => hV i y)
    (fun x hx j hj => hj hx) (fun x hx => hx i hi) w hw cW (hC _ ⟨i, hi⟩) _ n
