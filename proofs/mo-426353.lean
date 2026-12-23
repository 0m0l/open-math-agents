import OMAStatements.S_mo_426353
import Mathlib

-- Problem: mo-426353
-- Upstream: https://mathoverflow.net/questions/426353
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




open CategoryTheory MonoidalCategory
namespace OMA.Aux_mo_426353
universe u
open Equiv

lemma collapse {T G : Type u} [Group G] [DecidableEq (Option T)]
    (f : Perm (Option T) →* G) (x y : T) (hne : x ≠ y)
    (h : f (swap none (some x)) = f (swap none (some y))) (z : T) :
    f (swap none (some z)) = f (swap none (some y)) := by
  by_cases hz : z = y
  · rw [hz]
  let s := swap (some x) (some z)
  have e := congrArg (fun a => f s * a) h
  rw [← map_mul, ← map_mul, mul_swap_eq_swap_mul, mul_swap_eq_swap_mul s none (some y),
    map_mul, map_mul] at e
  simpa [s, swap_apply_of_ne_of_ne, Ne.symm hne, Ne.symm hz] using mul_right_cancel e

lemma groups (ι : Type u) (S : ι → GrpCat.{u}) :
    ∃ (A B : GrpCat.{u}) (q : A ⟶ B), ¬ IsIso q ∧
        ∀ i, Function.Bijective (fun f : B ⟶ S i => q ≫ f) := by
  classical
  let D := Option (Σ i, S i)
  let G := Perm (Option (Set D))
  let t : Set D → G := fun z => swap none (some z)
  let N : Subgroup G := ⨅ i, ⨅ f : G →* S i, f.ker
  have : N.Normal := Subgroup.normal_iInf_normal fun _ =>
    Subgroup.normal_iInf_normal fun _ => inferInstance
  let q := QuotientGroup.mk' N
  refine ⟨GrpCat.of G, GrpCat.of (G ⧸ N), GrpCat.ofHom q, ?_, ?_⟩
  · intro hi
    have inj : Function.Injective q := (ConcreteCategory.bijective_of_isIso (GrpCat.ofHom q)).1
    have eq : q (t ∅) = q (t Set.univ) := by
      apply QuotientGroup.eq.mpr
      refine Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mpr fun f => ?_
      have hc := Function.cantor_injective (fun z : Set D => (some ⟨i, f (t z)⟩ : D))
      unfold Function.Injective at hc
      push Not at hc
      obtain ⟨x,y,h,hne⟩ := hc
      have he : f (t x) = f (t y) := by simpa [D] using h
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact (collapse f x y hne he ∅).trans (collapse f x y hne he Set.univ).symm
    have ht := congrArg (fun g : G => g none) (inj eq)
    change swap none (some (∅ : Set D)) none = swap none (some (Set.univ : Set D)) none at ht
    rw [swap_apply_left, swap_apply_left] at ht
    exact Set.empty_ne_univ (Option.some.inj ht)
  · intro i
    constructor
    · intro a b hab
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro z
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
      exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom hab) x
    · intro f
      have h : N ≤ f.hom.ker := iInf_le_of_le i (iInf_le _ f.hom)
      exact ⟨GrpCat.ofHom (QuotientGroup.lift N f.hom h), rfl⟩

lemma transfer {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {R : D ⥤ C}
    (a : F ⊣ R) {X P Y : C} (p : X ⟶ P) (h : IsIso (F.map p))
    (hy : IsIso (a.unit.app Y)) :
    Function.Bijective (fun g : P ⟶ Y => p ≫ g) := by
  let e (Z : C) := (Iso.homCongr (Iso.refl Z) (asIso (a.unit.app Y))).trans
    (a.homEquiv Z (F.obj Y)).symm
  let d := Iso.homCongr (asIso (F.map p)).symm (Iso.refl (F.obj Y))
  have he (g : P ⟶ Y) : e X (p ≫ g) = d (e P g) := by
    simp [e, d, Iso.homCongr, a.homEquiv_naturality_left_symm]
  constructor
  · intro f g hfg
    apply (e P).injective
    apply d.injective
    rw [← he, ← he]
    exact congrArg (e X) hfg
  · intro f
    obtain ⟨g,hg⟩ := ((e P).trans d).surjective (e X f)
    exact ⟨g, (e X).injective ((he g).trans hg)⟩

end OMA.Aux_mo_426353

open OMA.Aux_mo_426353

theorem OMA.solution : type_of% @OMA.S_mo_426353.main := by
  refine ⟨groups, ?_⟩
  intro n X
  let m := n + 1
  let T := SSet.truncation m
  let a := SSet.coskAdj m
  let P := (SSet.cosk m).obj X
  let p : X ⟶ P := a.unit.app X
  have hp : IsIso (T.map p) :=
    isIso_of_comp_hom_eq_id (a.counit.app (T.obj X)) (a.left_triangle_components X)
  constructor
  · apply (SimplicialObject.isCoskeletal_iff_isIso P m).mpr
    exact a.isIso_unit_app_of_iso (X := T.obj X) (Iso.refl _)
  intro Y hY
  have hy : IsIso (a.unit.app Y) := (SimplicialObject.isCoskeletal_iff_isIso Y m).mp hY
  have hk (K : SSet) : Function.Bijective (fun g : P ⊗ K ⟶ Y => (p ▷ K) ≫ g) := by
    apply transfer a _ _ hy
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro i
    change IsIso ((T.map p).app i ▷ (T.obj K).obj i)
    infer_instance
  refine ⟨transfer a p hp hy, hk, ?_⟩
  intro A K L b j f c e hc he
  obtain ⟨g,hg⟩ := (hk K).2 f
  change (p ▷ K) ≫ g = f at hg
  refine ⟨g, ⟨hg, ?_, ?_⟩, fun g' h => (hk K).1 (h.1.trans hg.symm)⟩
  · rw [comp_whiskerRight, Category.assoc, hg, hc]
  · apply (hk L).1
    change (p ▷ L) ≫ (P ◁ j) ≫ g = (p ▷ L) ≫ e
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, hg, he]
