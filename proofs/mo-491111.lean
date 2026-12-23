import OMAStatements.S_mo_491111
import Mathlib.Data.Quot

open OMA.S_mo_491111

namespace OMA.P_mo_491111

theorem representatives {α : Type*} (r : α → α → Prop) (h : Equivalence r) :
    ∃ rep : α → α, (∀ a, r a (rep a)) ∧ ∀ a b, r a b → rep a = rep b := by
  let s : Setoid α := ⟨r, h⟩
  let q : α → Quotient s := Quotient.mk s
  refine ⟨fun a => (q a).out, ?_, ?_⟩
  · intro a
    exact @Quotient.exact α s a (q a).out (Quotient.out_eq (q a)).symm
  · intro a b hab
    exact congrArg Quotient.out (@Quotient.sound α s a b hab)

theorem inverseIso {G H : GroupTable} (e : TableIso G H) :
    Nonempty (TableIso H G) := by
  refine ⟨⟨e.toEquiv.symm, ?_, ?_⟩⟩
  · apply e.toEquiv.injective
    rw [Equiv.apply_symm_apply, e.map_one]
  · intro x y
    apply e.toEquiv.injective
    simp only [e.map_mul, Equiv.apply_symm_apply]

theorem composeIso {G H K : GroupTable} (e : TableIso G H) (f : TableIso H K) :
    Nonempty (TableIso G K) := by
  refine ⟨⟨e.toEquiv.trans f.toEquiv, ?_, ?_⟩⟩
  · change f.toEquiv (e.toEquiv G.one) = K.one
    rw [e.map_one, f.map_one]
  · intro x y
    change f.toEquiv (e.toEquiv (G.mul x y)) =
      K.mul (f.toEquiv (e.toEquiv x)) (f.toEquiv (e.toEquiv y))
    rw [e.map_mul, f.map_mul]

end OMA.P_mo_491111

open OMA.P_mo_491111

theorem OMA.solution : type_of% @OMA.S_mo_491111.main := by
  intro _ _
  have hc : HasCardinalReps := representatives Equipotent (by
    constructor
    · intro X
      exact ⟨Equiv.refl X⟩
    · rintro X Y ⟨e⟩
      exact ⟨e.symm⟩
    · rintro X Y Z ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩)
  have hg : HasSymGroupReps := by
    obtain ⟨rep, hrep, heq⟩ :=
      representatives (fun G H => Nonempty (TableIso G H)) (by
        constructor
        · intro G
          exact ⟨⟨Equiv.refl G.carrier, rfl, fun _ _ => rfl⟩⟩
        · rintro G H ⟨e⟩
          exact inverseIso e
        · rintro G H K ⟨e⟩ ⟨f⟩
          exact composeIso e f)
    exact ⟨rep, fun G _ => hrep G, fun G H _ _ => heq G H⟩
  exact ⟨fun _ => hg, fun _ => hc⟩
