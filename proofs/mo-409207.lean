import OMAStatements.S_mo_409207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409207.main := by
  intro A B _ _ f g p d _ ⟨u, v, huv⟩ hgf x hx ⟨y, hy⟩
  apply hx
  refine ⟨u • g y + v • x, ?_⟩
  have h1 : d • x = (p:ℤ) • g y := by rw [← hgf, ← hy, map_zsmul]
  calc (p:ℤ) • (u • g y + v • x) = u • ((p:ℤ) • g y) + (v * p) • x := by rw [smul_add, smul_comm, mul_comm, mul_smul]
    _ = u • (d • x) + (v*p) • x := by rw [h1]
    _ = (u*d + v*p) • x := by rw [smul_smul, add_smul]
    _ = x := by rw [huv, one_smul]
