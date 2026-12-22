import OMAStatements.S_mo_435600
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_435600

lemma functor_unit_eq {D : SmallCat} (F G : OMA.S_mo_435600.Functor D unitCat) : F = G := by
  obtain ⟨o1, m1, _, _⟩ := F
  obtain ⟨o2, m2, _, _⟩ := G
  have h1 : o1 = o2 := funext fun _ => rfl
  subst h1
  have h2 : @m1 = @m2 := by
    funext X Y f
    rfl
  subst h2
  rfl

lemma natTrans_unit_eq {D : SmallCat} {F G : OMA.S_mo_435600.Functor D unitCat}
    (a b : NatTrans F G) : a = b := by
  obtain ⟨a1, _⟩ := a
  obtain ⟨b1, _⟩ := b
  have h : a1 = b1 := funext fun _ => rfl
  subst h
  rfl

lemma natIso_unit_eq {D : SmallCat} {F G : OMA.S_mo_435600.Functor D unitCat}
    (a b : NatIso F G) : a = b := by
  obtain ⟨a1, a2, _, _⟩ := a
  obtain ⟨b1, b2, _, _⟩ := b
  obtain rfl := natTrans_unit_eq a1 b1
  obtain rfl := natTrans_unit_eq a2 b2
  rfl

def unitFunctor (D : SmallCat) : OMA.S_mo_435600.Functor D unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def unitNatIso {D : SmallCat} (F G : OMA.S_mo_435600.Functor D unitCat) : NatIso F G where
  hom := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
  inv := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
  hom_inv := fun _ => rfl
  inv_hom := fun _ => rfl

def boolCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => Bool.xor a b
  id_comp := fun f => Bool.false_xor f
  comp_id := fun f => Bool.xor_false f
  assoc := fun f g h => Bool.xor_assoc f g h

def boolStrict : StrictCatFunctor unitCat where
  fiber := fun _ => boolCat
  reidx := fun _ => idFunctor boolCat
  reidx_id := fun _ => rfl
  reidx_comp := fun _ _ => rfl

def boolMod (b : Bool) :
    Modification (promoteNat (idStrictNat boolStrict)) (promoteNat (idStrictNat boolStrict)) where
  app := fun _ => ⟨fun _ => b, fun f => Bool.xor_comm f b⟩
  compat := fun f a => by cases b <;> rfl

end OMA.S_mo_435600

open OMA.S_mo_435600 in
theorem OMA.solution : type_of% @OMA.S_mo_435600.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F₁ F₂ h
    obtain ⟨f1, r1, i1, c1⟩ := F₁
    obtain ⟨f2, r2, i2, c2⟩ := F₂
    simp only [promote, IndexedCat.mk.injEq] at h
    obtain ⟨rfl, h2, -⟩ := h
    have h3 : @r1 = @r2 := eq_of_heq h2
    subst h3
    rfl
  · intro C F G η₁ η₂ h
    obtain ⟨c1, n1⟩ := η₁
    obtain ⟨c2, n2⟩ := η₂
    simp only [promoteNat] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · intro C P
    refine ⟨⟨⟨fun _ => unitFunctor _, fun f => unitNatIso _ _⟩, trivial, ?_⟩, ?_⟩
    · rintro ⟨c, n⟩ -
      have hc : c = fun _ => unitFunctor _ := funext fun x => functor_unit_eq _ _
      subst hc
      have hn : @n = fun {x y} f => unitNatIso _ _ := by
        funext x y f
        exact natIso_unit_eq _ _
      subst hn
      rfl
    · intro η θ
      refine ⟨⟨fun _ => ⟨fun _ => PUnit.unit, fun _ => rfl⟩, fun _ _ => rfl⟩, trivial, ?_⟩
      rintro ⟨a, _⟩ -
      have ha : a = fun _ => ⟨fun _ => PUnit.unit, fun _ => rfl⟩ :=
        funext fun x => natTrans_unit_eq _ _
      subst ha
      rfl
  · refine ⟨unitCat, boolStrict, boolMod false, boolMod true, ?_⟩
    intro h
    have := congrArg (fun m => (m.app PUnit.unit).app ()) h
    exact Bool.false_ne_true this
