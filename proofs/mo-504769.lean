import OMAStatements.S_mo_504769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro hi
    rw [eq_bot_iff]; intro x hx
    rw [Subgroup.mem_inf] at hx
    have := @hi (⟨x, hx.1⟩, ⟨x⁻¹, B.inv_mem hx.2⟩) (1, 1) (by simp)
    simp only [Prod.mk.injEq, Subtype.ext_iff] at this
    simpa using this.1
  · intro h ⟨a, b⟩ ⟨a', b'⟩ e
    simp only at e
    have hm : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]; group
    have : (a' : G)⁻¹ * a ∈ A ⊓ B := ⟨A.mul_mem (A.inv_mem a'.2) a.2, hm ▸ B.mul_mem b'.2 (B.inv_mem b.2)⟩
    rw [h, Subgroup.mem_bot, inv_mul_eq_one] at this
    have hb : (b : G) = b' := by rw [← this] at e; exact mul_left_cancel e
    exact Prod.ext (Subtype.ext this.symm) (Subtype.ext hb)
