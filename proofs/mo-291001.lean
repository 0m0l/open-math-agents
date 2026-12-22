import OMAStatements.S_mo_291001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291001.main := by
  intro K L _ _ _ hfin hrank hdom
  haveI := hfin
  haveI := hdom
  have hfield : IsField (TensorProduct K L L) :=
    isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  have hinj : Function.Injective (Algebra.TensorProduct.lmul' K (S := L)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    obtain ⟨b, hb⟩ := hfield.mul_inv_cancel hne
    have h1 := congrArg (Algebra.TensorProduct.lmul' K (S := L)) hb
    rw [map_mul, ha, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hle : Module.finrank K (TensorProduct K L L) ≤ Module.finrank K L :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (Algebra.TensorProduct.lmul' K (S := L)).toLinearMap) hinj
  have hrk : Module.finrank K (TensorProduct K L L) =
      Module.finrank K L * Module.finrank K L := Module.finrank_tensorProduct
  rw [hrk] at hle
  nlinarith
