-- Upstream: statements/mo-491461.lean (declaration OMA.S_mo_491461.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_491461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491461.main := by
  intro A _ m n h
  obtain ⟨u, v, b⟩ := h.isCoprime
  have k (a : A) : u • m • a + v • n • a = a := by
    simp only [← natCast_zsmul, ← mul_smul, ← add_smul, b, one_smul]
  exact ⟨eq_bot_iff.2 fun a ⟨(c : m • a = 0), (d : n • a = 0)⟩ => (k a).symm.trans (by simp [c, d]), le_antisymm (sup_le (fun a (c : m • a = 0) => (mul_nsmul a m n).trans (by simp [c])) fun a (c : n • a = 0) => (mul_nsmul' a m n).trans (by simp [c])) fun a c => k a ▸ add_mem (zsmul_mem (AddSubgroup.mem_sup_right ((mul_nsmul a m n).symm.trans c)) u) (zsmul_mem (AddSubgroup.mem_sup_left ((mul_nsmul' a m n).symm.trans c)) v)⟩
