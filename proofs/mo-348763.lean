import OMAStatements.S_mo_348763
import Mathlib

namespace OMA.W297
open CategoryTheory Opposite

def Z : (Bool × Bool)ᵒᵖ ⥤ Type where
  obj p := {z : Bool // (p.unop.1 && p.unop.2) = false → z = true}
  map {p q} _ := TypeCat.ofHom fun z => ⟨z.1 || !(q.unop.1 && q.unop.2), by
    intro hq; simp [hq]⟩
  map_id := by
    intro p
    ext z
    obtain ⟨z, hz⟩ := z
    show (z || !(p.unop.1 && p.unop.2)) = z
    cases hp : (p.unop.1 && p.unop.2)
    · simp [hz hp]
    · simp
  map_comp := by
    intro p q r f g
    ext z
    obtain ⟨z, hz⟩ := z
    show (z || !(r.unop.1 && r.unop.2)) = ((z || !(q.unop.1 && q.unop.2)) || !(r.unop.1 && r.unop.2))
    have h1 : r.unop.1 ≤ q.unop.1 := leOfHom g.unop.1
    have h2 : r.unop.2 ≤ q.unop.2 := leOfHom g.unop.2
    revert h1 h2
    cases r.unop.1 <;> cases r.unop.2 <;> cases q.unop.1 <;> cases q.unop.2 <;> cases z <;> decide

end OMA.W297

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, OMA.W297.Z, ?_⟩
  rintro X Y ⟨e, hinj, hnat⟩
  let f : (false : Bool) ⟶ true := homOfLE (by decide)
  let zt : OMA.W297.Z.obj (op (true, true)) := ⟨true, fun _ => rfl⟩
  let zf : OMA.W297.Z.obj (op (true, true)) := ⟨false, fun h => by simp at h⟩
  have a1 := hnat f (𝟙 true) zt
  have a2 := hnat f (𝟙 true) zf
  have b1 := hnat (𝟙 true) f zt
  have b2 := hnat (𝟙 true) f zf
  have ea : OMA.W297.Z.map (Quiver.Hom.op (show ((false, true) : Bool × Bool) ⟶ (true, true) from (f, 𝟙 true))) zt
      = OMA.W297.Z.map (Quiver.Hom.op (show ((false, true) : Bool × Bool) ⟶ (true, true) from (f, 𝟙 true))) zf :=
    Subtype.ext rfl
  have eb : OMA.W297.Z.map (Quiver.Hom.op (show ((true, false) : Bool × Bool) ⟶ (true, true) from (𝟙 true, f))) zt
      = OMA.W297.Z.map (Quiver.Hom.op (show ((true, false) : Bool × Bool) ⟶ (true, true) from (𝟙 true, f))) zf :=
    Subtype.ext rfl
  have ha : (e true true zt).2 = (e true true zf).2 := by
    have h3 := a1.symm.trans ((congrArg (e false true) ea).trans a2)
    have := congrArg Prod.snd h3
    simpa using this
  have hb : (e true true zt).1 = (e true true zf).1 := by
    have h3 := b1.symm.trans ((congrArg (e true false) eb).trans b2)
    have := congrArg Prod.fst h3
    simpa using this
  have := hinj true true (Prod.ext hb ha)
  have := congrArg Subtype.val this
  simp [zt, zf] at this
