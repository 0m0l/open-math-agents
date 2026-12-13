import OMAStatements.S_mo_350307
import Mathlib

namespace OMA.S_mo_350307_proof

open CategoryTheory CategoryTheory.Limits

private def twoTorSub (A : AddCommGrpCat.{0}) : AddSubgroup A where
  carrier := { x : A | x + x = 0 }
  zero_mem' := zero_add 0
  add_mem' {x y} hx hy := by
    show (x + y) + (x + y) = 0
    calc (x + y) + (x + y) = (x + x) + (y + y) := by abel
      _ = 0 + 0 := by rw [hx, hy]
      _ = 0 := zero_add 0
  neg_mem' {x} hx := by
    show (-x) + (-x) = 0
    calc (-x) + (-x) = -(x + x) := by abel
      _ = -0 := by rw [hx]
      _ = 0 := neg_zero

private def tObj (A : AddCommGrpCat.{0}) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (A × twoTorSub A)

private def tMap {A B : AddCommGrpCat.{0}} (f : A ⟶ B) : tObj A ⟶ tObj B :=
  AddCommGrpCat.ofHom
    { toFun := fun p => (f.hom p.1, ⟨f.hom p.2.1, by
        show f.hom p.2.1 + f.hom p.2.1 = 0
        rw [← map_add, p.2.2, map_zero]⟩)
      map_zero' := Prod.ext (map_zero f.hom) (Subtype.ext (map_zero f.hom))
      map_add' := fun p q =>
        Prod.ext (map_add f.hom p.1 q.1) (Subtype.ext (map_add f.hom p.2.1 q.2.1)) }

private def tFunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj := tObj
  map := tMap
  map_id A := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p =>
    Prod.ext rfl (Subtype.ext rfl)
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p =>
    Prod.ext rfl (Subtype.ext rfl)

private def tEta : 𝟭 AddCommGrpCat.{0} ⟶ tFunctor where
  app A := AddCommGrpCat.ofHom
    { toFun := fun a => (a, 0)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext rfl (Subtype.ext (add_zero 0).symm) }
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a =>
    Prod.ext rfl (Subtype.ext (map_zero f.hom).symm)

private def tMu : tFunctor ⋙ tFunctor ⟶ tFunctor where
  app A := AddCommGrpCat.ofHom
    { toFun := fun p =>
        (p.1.1, p.1.2 + ⟨p.2.1.1, congrArg Prod.fst p.2.2⟩)
      map_zero' := Prod.ext rfl (Subtype.ext (zero_add 0))
      map_add' := fun p q => Prod.ext rfl <| Subtype.ext <| by
        change (p.1.2.1 + q.1.2.1) + (p.2.1.1 + q.2.1.1) =
          (p.1.2.1 + p.2.1.1) + (q.1.2.1 + q.2.1.1)
        abel }
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p =>
    Prod.ext rfl <| Subtype.ext <| by
      dsimp [tFunctor, tMap]
      exact (map_add f.hom _ _).symm

private def tMonad : CategoryTheory.Monad AddCommGrpCat.{0} where
  toFunctor := tFunctor
  η := tEta
  μ := tMu
  assoc A := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p =>
    Prod.ext rfl <| Subtype.ext <| by
      change (p.1.1.2.1 + p.1.2.1.1) + p.2.1.1.1 = p.1.1.2.1 + (p.1.2.1.1 + p.2.1.1.1)
      abel
  left_unit A := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p =>
    Prod.ext rfl <| Subtype.ext <| by
      change p.2.1 + 0 = p.2.1
      exact add_zero _
  right_unit A := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p =>
    Prod.ext rfl <| Subtype.ext <| by
      change 0 + p.2.1 = p.2.1
      exact zero_add _

end OMA.S_mo_350307_proof

theorem OMA.solution : type_of% @OMA.S_mo_350307.main := by
  open OMA.S_mo_350307_proof CategoryTheory CategoryTheory.Limits in
  refine ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, inferInstance, tMonad, ?_, ?_, ?_, ?_⟩
  · intro A
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y h
    exact congrArg Prod.fst h
  · constructor
    intro A B f hf
    rw [AddCommGrpCat.mono_iff_injective] at hf ⊢
    intro p q hpq
    exact Prod.ext (hf (congrArg Prod.fst hpq))
      (Subtype.ext (hf (congrArg (fun z : tObj B => z.2.1) hpq)))
  · constructor
    intro A B f hf
    rw [AddCommGrpCat.mono_iff_injective] at hf ⊢
    intro x y hxy
    have hp : (tMonad.map f).hom (x, 0) = (tMonad.map f).hom (y, 0) :=
      Prod.ext hxy (Subtype.ext (by
        change f.hom (0 : A) = f.hom (0 : A)
        rfl))
    exact congrArg Prod.fst (hf hp)
  · let a : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 4)
    let b : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
    let f : a ⟶ b := AddCommGrpCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
    refine ⟨a, b, f, ⟨AddCommGrpCat.ofHom
      { toFun := fun p => f.hom p.1
        map_zero' := map_zero f.hom
        map_add' := fun p q => map_add f.hom p.1 q.1 }, ?_⟩, ?_⟩
    · refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun p => Prod.ext rfl <| Subtype.ext ?_
      change (0 : ZMod 2) = f.hom p.2.1
      have hp2 : p.2.1 + p.2.1 = 0 := p.2.2
      have hzero : ∀ z : ZMod 4, z + z = 0 →
          (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) z = 0 := by decide
      exact (hzero p.2.1 hp2).symm
    · rintro ⟨c, hc, g, k, hgk⟩
      have htor : ∀ y : c, y + y = 0 → y = 0 := fun y hy => by
        let inv := CategoryTheory.inv (tMonad.η.app c)
        have hinv : inv ≫ tMonad.η.app c = 𝟙 (tMonad.obj c) := IsIso.inv_hom_id _
        have heq := congrArg (fun φ => (φ : tMonad.obj c ⟶ tMonad.obj c).hom (0, ⟨y, hy⟩)) hinv
        have h2 := congrArg (fun p : tObj c => p.2.1) heq
        exact h2.symm
      let x : c := g.hom (1 : ZMod 4)
      have hx4 : (x + x) + (x + x) = 0 := by
        calc (x + x) + (x + x) = g.hom ((1 + 1) + (1 + 1) : ZMod 4) := by
              simp [x, map_add]
          _ = g.hom 0 := by congr 1
          _ = 0 := map_zero g.hom
      have hx2 : x + x = 0 := htor (x + x) hx4
      have hx1 : x = 0 := htor x hx2
      have hf1 : f.hom (1 : ZMod 4) = 0 := by
        have := congrArg (fun (φ : a ⟶ b) => φ.hom (1 : ZMod 4)) hgk
        rw [← this]
        change k.hom x = 0
        rw [hx1, map_zero]
      have hne : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (1 : ZMod 4) ≠ 0 := by decide
      exact hne hf1
