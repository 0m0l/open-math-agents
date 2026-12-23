import OMAStatements.S_mo_293715
import Mathlib

namespace OMA.MO293715

open OMA.S_mo_293715

open OMA.S_mo_293715

theorem main' : 
    ∀ (M : Type) [Monoid M],
    Function.Bijective (shear (M := M)) ↔ ∀ x : M, ∃ y : M, x * y = 1 ∧ y * x = 1
    := by
  intro M _
  constructor
  · intro hb x
    have hr : ∀ a : M, ∃ b : M, a * b = 1 := by
      intro a
      obtain ⟨p, hp⟩ := hb.2 (a, 1)
      obtain ⟨k1, k2⟩ := Prod.ext_iff.mp hp
      have h1 : p.1 = a := k1
      have h2 : p.1 * p.2 = 1 := k2
      exact ⟨p.2, by rw [← h1]; exact h2⟩
    obtain ⟨y, hy⟩ := hr x
    obtain ⟨z, hz⟩ := hr y
    have hxz : x = z := by
      calc x = x * (y * z) := by rw [hz, mul_one]
        _ = (x * y) * z := (mul_assoc x y z).symm
        _ = z := by rw [hy, one_mul]
    exact ⟨y, hy, by rw [hxz]; exact hz⟩
  · intro h
    constructor
    · intro p q hpq
      obtain ⟨k1, k2⟩ := Prod.ext_iff.mp hpq
      have h1 : p.1 = q.1 := k1
      have h2 : p.1 * p.2 = q.1 * q.2 := k2
      obtain ⟨y, _, hy⟩ := h p.1
      have h3 : p.2 = q.2 := by
        calc p.2 = (y * p.1) * p.2 := by rw [hy, one_mul]
          _ = y * (p.1 * p.2) := mul_assoc y p.1 p.2
          _ = y * (q.1 * q.2) := by rw [h2]
          _ = y * (p.1 * q.2) := by rw [h1]
          _ = (y * p.1) * q.2 := (mul_assoc y p.1 q.2).symm
          _ = q.2 := by rw [hy, one_mul]
      exact Prod.ext h1 h3
    · intro q
      obtain ⟨y, hy, _⟩ := h q.1
      refine ⟨(q.1, y * q.2), Prod.ext rfl ?_⟩
      show q.1 * (y * q.2) = q.2
      rw [← mul_assoc, hy, one_mul]

end OMA.MO293715

theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  exact OMA.MO293715.main'
