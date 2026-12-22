import OMAStatements.S_mo_418300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418300.main := by
  intro R _ I _ _ Q _ _ f g hf he hg
  refine ⟨fun x y hxy => ?_, rTensor_exact I he hg, g.rTensor_surjective I hg⟩
  rw [show f = f 1 • .id from LinearMap.ext_ring (by simp), LinearMap.rTensor_smul, LinearMap.rTensor_id] at hxy
  have := congrArg (fun z => (TensorProduct.lid R I z : R)) hxy
  simp at this
  exact (TensorProduct.lid R I).injective (Subtype.ext (hf this))
