import OMAStatements.S_mo_385381
import Mathlib

open OMA.S_mo_385381 Relation

namespace OMA.Moves
variable {A : Type*} {R : Set (Word A)}
private abbrev E (R : Set (Word A)) := EqvGen (Cut R)

private def eqs (R : Set (Word A)) : Setoid (Word A) where
  r := E R
  iseqv := ⟨EqvGen.refl, fun h => EqvGen.symm _ _ h, fun h k => EqvGen.trans _ _ _ h k⟩

private def read (R : Set (Word A)) : FreeGroup A → Quotient (eqs R) :=
  Quot.lift (fun w => Quotient.mk (eqs R) w) (fun _ _ h => Quotient.sound (EqvGen.rel _ _ (Cut.spur h)))

private theorem freeEq {x y : Word A} (h : FreeGroup.mk x = FreeGroup.mk y) : E R x y :=
  Quotient.exact (congrArg (read R) h)

private theorem reprW (g : FreeGroup A) : ∃ w, FreeGroup.mk w = g :=
  Quot.inductionOn g (fun w => ⟨w,rfl⟩)

private def K (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier := {g | ∀ (t : FreeGroup A) (x y : Word A), FreeGroup.mk x = (t * g * t⁻¹) * FreeGroup.mk y → E R x y}
  one_mem' := by intro t x y h; exact freeEq (by simpa using h)
  inv_mem' := by
    intro g hg t x y h
    apply EqvGen.symm
    apply hg t y x
    rw [h]; group
  mul_mem' := by
    intro g j hg hj t x y h
    obtain ⟨z,hz⟩ := reprW ((t * j * t⁻¹) * FreeGroup.mk y)
    apply EqvGen.trans _ z _ (hg t x z _ ) (hj t z y hz)
    rw [h,hz]; group

private instance knormal (R : Set (Word A)) : (K R).Normal where
  conj_mem := by
    intro g hg a t x y h
    apply hg (t*a) x y
    simpa [mul_assoc] using h

private theorem generators : FreeGroup.mk '' R ⊆ K R := by
  rintro _ ⟨r,hr,rfl⟩ t x y h
  obtain ⟨p,hp⟩ := reprW t
  obtain ⟨s,hs⟩ := reprW (t⁻¹ * FreeGroup.mk y)
  apply EqvGen.trans _ (p ++ r ++ s) _
  · apply freeEq
    simp only [← FreeGroup.mul_mk,hp,hs,h,mul_assoc]
  · apply EqvGen.trans _ (p ++ s) _ (EqvGen.rel _ _ (Cut.face p s r hr))
    apply freeEq
    simp [← FreeGroup.mul_mk,hp,hs]

end OMA.Moves

open OMA.Moves in
theorem OMA.solution : type_of% @OMA.S_mo_385381.main := by
  intro A R w h
  have hn := (QuotientGroup.eq_one_iff (N := Subgroup.normalClosure (FreeGroup.mk '' R)) (FreeGroup.mk w)).mp h
  have hk := Subgroup.normalClosure_le_normal (N := K R) generators hn
  exact hk 1 w [] (by simp)
