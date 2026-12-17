import OMAStatements.S_mo_379487
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_379487.main := by
  intro K G V W U _ _ _ _ _ _ _ _ ρV ρW ρU χV χW χU hV hW hU ⟨z, hz⟩ f hf
  have hVz : ρV z.val = ((χV z : K)) • LinearMap.id := by ext v; simp [hV]
  have hWz : ρW z.val = ((χW z : K)) • LinearMap.id := by ext w; simp [hW]
  have htp : ∀ x, (ρV.tprod ρW) z.val x = ((χV z : K) * (χW z : K)) • x := by
    intro x
    rw [Representation.tprod_apply, hVz, hWz, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      TensorProduct.map_id, smul_smul]
    simp [mul_comm]
  ext u
  have h1 := hf z.val u
  rw [hU, map_smul, htp] at h1
  have h2 : ((χU z : K) - (χV z : K) * (χW z : K)) • f u = 0 := by
    rw [sub_smul, h1, sub_self]
  have h3 : (χU z : K) - (χV z : K) * (χW z : K) ≠ 0 := by
    intro h
    apply hz
    ext
    simp only [Units.val_mul]
    exact sub_eq_zero.mp h
  simpa using (smul_eq_zero.mp h2).resolve_left h3
