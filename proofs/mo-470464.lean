import OMAStatements.S_mo_470464
import Mathlib

namespace Counter
open OMA.S_mo_470464
abbrev A := Multiplicative (ZMod 1)
abbrev B := Multiplicative (ZMod 2)
abbrev C := Multiplicative ℤ

def phi (b : B) : C := Multiplicative.ofAdd (if b = 1 then -1 else 1)
def x : B := Multiplicative.ofAdd 1
def f (b : B) : C := phi (x * b)
def g (b : B) : C := phi x * phi b

lemma invariant (u v : A → C) (h : cohomEqv u v) :
    (u 1).toAdd = 0 ↔ (v 1).toAdd = 0 := by
  induction h with
  | rel u v h =>
    obtain ⟨y, p, hu, hv⟩ := h
    have hy : y = 1 := Subsingleton.elim _ _
    rw [hu, hv, hy, mul_one]
    change (p 1).toAdd = 0 ↔ (p 1).toAdd + (p 1).toAdd = 0
    omega
  | refl u => rfl
  | symm u v h ih => exact ih.symm
  | trans u v w h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
end Counter

theorem OMA.solution : type_of% @OMA.S_mo_470464.main := by
  refine ⟨Counter.A, Counter.B, Counter.C, inferInstance, inferInstance,
    inferInstance, Counter.f, Counter.g, (fun _ => 1), ?_, ?_⟩
  · exact Relation.EqvGen.rel _ _ ⟨Counter.x, Counter.phi, (fun _ => rfl), (fun _ => rfl)⟩
  · intro h
    have hi := Counter.invariant _ _ h
    have hx : Counter.x ≠ 1 := by decide
    norm_num [Counter.f, Counter.g, Counter.phi, hx] at hi
