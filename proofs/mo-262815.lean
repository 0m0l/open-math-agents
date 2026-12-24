import OMAStatements.S_mo_262815
import Mathlib

namespace OMA.P_mo_262815
open OMA.S_mo_262815

theorem cyc_iff (S : Window) (z : Raw S) : differential S z = 0 ↔
    (S.b₁ z.1 + S.e z.2 = S.b₀ z.1 ∧ S.a₀ z.2 = S.a₁ z.2) := by
  rw [differential, Prod.mk_eq_zero]
  simp only [AddMonoidHom.sub_apply]
  rw [sub_sub, sub_eq_zero, sub_eq_zero, eq_comm]

def mkDescent (S : Window) (z : Cycles S) : Descent S :=
  { obj := z.1.1
    iso := ⟨z.1.2, ((cyc_iff S z.1).mp z.2).1⟩
    coherence := ((cyc_iff S z.1).mp z.2).2 }

theorem forget_cyc (S : Window) (x : Descent S) : differential S (forgetData x) = 0 :=
  (cyc_iff S _).mpr ⟨x.iso.target, x.coherence⟩

def descEquiv (S : Window) : Descent S ≃ Cycles S where
  toFun x := ⟨forgetData x, forget_cyc S x⟩
  invFun z := mkDescent S z
  left_inv x := by
    obtain ⟨o, ⟨l, t⟩, c⟩ := x
    rfl
  right_inv z := by
    obtain ⟨⟨a, b⟩, h⟩ := z
    rfl

theorem change_iff (T : Window) (x y : Raw T) :
    Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t := by
  constructor
  · rintro ⟨c⟩
    refine ⟨(c.obj, c.iso.label), Prod.ext ?_ ?_⟩
    · have h := c.iso.target
      simp only [Prod.fst_sub, boundary, AddMonoidHom.sub_apply]
      calc y.1 - x.1 = (y.1 + T.u₁ c.obj) - x.1 - T.u₁ c.obj := by abel
        _ = (x.1 + T.u₀ c.obj + T.d c.iso.label) - x.1 - T.u₁ c.obj := by rw [h]
        _ = _ := by abel
    · have h := c.commutes
      simp only [Prod.snd_sub, boundary, AddMonoidHom.sub_apply]
      calc y.2 - x.2 = (y.2 + T.v₁ c.iso.label) - x.2 - T.v₁ c.iso.label := by abel
        _ = (x.2 + T.v₀ c.iso.label) - x.2 - T.v₁ c.iso.label := by rw [h]
        _ = _ := by abel
  · rintro ⟨⟨o, l⟩, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub, boundary, AddMonoidHom.sub_apply] at h1 h2
    refine ⟨⟨o, ⟨l, ?_⟩, ?_⟩⟩
    · calc x.1 + T.u₀ o + T.d l = x.1 + (T.u₀ o - T.u₁ o + T.d l) + T.u₁ o := by abel
        _ = x.1 + (y.1 - x.1) + T.u₁ o := by rw [h1]
        _ = y.1 + T.u₁ o := by abel
    · calc x.2 + T.v₀ l = x.2 + (T.v₀ l - T.v₁ l) + T.v₁ l := by abel
        _ = x.2 + (y.2 - x.2) + T.v₁ l := by rw [h2]
        _ = y.2 + T.v₁ l := by abel

end OMA.P_mo_262815

open OMA.S_mo_262815 in
/-- Descent data are exactly cycles (forgetData is a bijection onto the kernel of the differential), and changes exist exactly when the difference is a boundary, so the two quotient relations correspond. -/
theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  refine ⟨fun T => ⟨?_, ?_, OMA.P_mo_262815.change_iff T⟩, ?_⟩
  · intro t
    simp only [differential, boundary, map_add, T.squareB, T.naturality, zero_add, sub_self,
      T.squareA]
    rfl
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact OMA.P_mo_262815.forget_cyc T x
    · intro hz
      exact ⟨OMA.P_mo_262815.mkDescent T ⟨z, hz⟩, rfl⟩
  · intro J T r
    let E := Equiv.sigmaCongrRight (fun i => OMA.P_mo_262815.descEquiv (T i))
    refine ⟨Quot.congr E ?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩
      simp only [descRel, cohomRel]
      apply exists_congr; intro k
      apply exists_congr; intro f
      apply exists_congr; intro g
      apply and_congr Iff.rfl
      apply and_congr Iff.rfl
      exact OMA.P_mo_262815.change_iff _ _ _
    · intro i x
      exact ⟨OMA.P_mo_262815.forget_cyc (T i) x, rfl⟩
