import OMAStatements.S_mo_207508
import Mathlib

namespace OMA.Aux207508

open OMA.S_mo_207508

/-- Triples with at most two distinct entries. -/
def Obj (X : Type) : Type := {t : X × X × X // t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2}

def mapF {X Y : Type} (f : X → Y) (t : Obj X) : Obj Y :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), by
    rcases t.2 with h | h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (Or.inl (congrArg f h))
    · exact Or.inr (Or.inr (congrArg f h))⟩

def F : Endofunctor where
  obj := Obj
  map := mapF
  map_id := fun _ => Subtype.ext rfl
  map_comp := fun _ _ _ => Subtype.ext rfl

theorem surj {X Y : Type} (f : X → Y) (hf : Function.Surjective f) :
    Function.Surjective (mapF f) := by
  rintro ⟨⟨a, b, c⟩, h⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  obtain ⟨z, rfl⟩ := hf c
  rcases h with h | h | h
  · exact ⟨⟨(x, x, z), Or.inl rfl⟩, Subtype.ext (Prod.ext rfl (Prod.ext h rfl))⟩
  · exact ⟨⟨(x, y, x), Or.inr (Or.inl rfl)⟩, Subtype.ext (Prod.ext rfl (Prod.ext rfl h))⟩
  · exact ⟨⟨(x, y, y), Or.inr (Or.inr rfl)⟩, Subtype.ext (Prod.ext rfl (Prod.ext rfl h))⟩

theorem inj {X Y : Type} (f : X → Y) (hf : Function.Injective f) :
    Function.Injective (mapF f) := by
  rintro ⟨⟨a, b, c⟩, h⟩ ⟨⟨a', b', c'⟩, h'⟩ e
  have e1 := congrArg Subtype.val e
  simp only [mapF, Prod.mk.injEq] at e1
  obtain ⟨h1, h2, h3⟩ := e1
  exact Subtype.ext (Prod.ext (hf h1) (Prod.ext (hf h2) (hf h3)))

theorem noP (p : Obj (Bool × Bool))
    (hp : mapF Prod.fst p = (⟨(true, true, false), Or.inl rfl⟩ : Obj Bool) ∧
      mapF Prod.snd p = (⟨(true, false, true), Or.inr (Or.inl rfl)⟩ : Obj Bool)) : False := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, h⟩ := p
  obtain ⟨h1, h2⟩ := hp
  have e1 := congrArg Subtype.val h1
  have e2 := congrArg Subtype.val h2
  simp only [mapF, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl, rfl⟩ := e1
  obtain ⟨rfl, rfl, rfl⟩ := e2
  simp at h

end OMA.Aux207508

open OMA.Aux207508 OMA.S_mo_207508 in
theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  refine ⟨F, ?_, ?_, ?_⟩
  · intro X Y f hf
    exact ⟨inj f hf.1, surj f hf.2⟩
  · intro X Y f hf
    exact surj f hf
  · refine ⟨Bool × Bool, Bool, Bool, Unit, Prod.fst, Prod.snd, fun _ => (), fun _ => (),
      ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ => rfl, fun x y _ => ⟨(x, y), ⟨rfl, rfl⟩, ?_⟩⟩
      rintro ⟨p1, p2⟩ ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · rintro ⟨-, h⟩
      obtain ⟨p, hp, -⟩ := h (⟨(true, true, false), Or.inl rfl⟩ : Obj Bool)
        (⟨(true, false, true), Or.inr (Or.inl rfl)⟩ : Obj Bool) (Subtype.ext rfl)
      exact noP p hp
    · exact ⟨fun _ => rfl, fun _ => ⟨true, rfl⟩, fun x y _ => ⟨(x, y), rfl, rfl⟩⟩
    · rintro ⟨-, -, h⟩
      obtain ⟨p, hp⟩ := h (⟨(true, true, false), Or.inl rfl⟩ : Obj Bool)
        (⟨(true, false, true), Or.inr (Or.inl rfl)⟩ : Obj Bool) (Subtype.ext rfl)
      exact noP p hp
