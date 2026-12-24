import OMAStatements.S_mo_491111
import Mathlib.Data.Quot
import Mathlib.SetTheory.Cardinal.Basic

open OMA.S_mo_491111

theorem OMA.solution : type_of% @OMA.S_mo_491111.main := by
  intro _ _
  have h : Equivalence fun G H => Nonempty (TableIso G H) :=
    ⟨fun _ => ⟨⟨Equiv.refl _, rfl, fun _ _ => rfl⟩⟩,
     fun ⟨⟨e, a, b⟩⟩ => ⟨⟨e.symm, e.symm_apply_eq.2 a.symm,
       fun _ _ => e.symm_apply_eq.2 (by simp [b])⟩⟩,
     fun ⟨⟨e, a, b⟩⟩ ⟨⟨f, c, d⟩⟩ => ⟨⟨e.trans f, by simp [a, c], by simp [b, d]⟩⟩⟩
  exact ⟨fun _ => ⟨fun G => (Quotient.mk ⟨_, h⟩ G).out,
      fun G _ => h.symm (Quotient.mk_out (s := ⟨_, h⟩) G),
      fun _ _ _ _ e => congrArg Quotient.out (Quotient.sound (s := ⟨_, h⟩) e)⟩,
    fun _ => ⟨fun X => (Cardinal.mk X).out,
      fun _ => ⟨Cardinal.outMkEquiv.symm⟩,
      fun _ _ ⟨e⟩ => congrArg Quotient.out (Cardinal.mk_congr e)⟩⟩
