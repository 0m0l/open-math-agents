import OMAStatements.S_mo_87150
import Mathlib

-- R = ℤ_[2], as in the merged proof. Every x is n + 2y with n natural, D kills naturals, and
-- D(2y) = 2 • D y + y • D 2 = 0 because 2 maps to 0 in the residue field. The cotangent space is
-- nontrivial since ℤ_[2] is a DVR, hence not a field.

open IsLocalRing

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem OMA.solution : type_of% @OMA.S_mo_87150.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, fun D => ?_, ?_⟩
  · ext x
    obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
    obtain ⟨y, hy⟩ := hn
    rw [← sub_add_cancel x n, hy, D.map_add, D.leibniz, D.map_natCast, D.map_natCast, Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff _).2 (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)]
    simp
  · rw [← not_subsingleton_iff_nontrivial, subsingleton_cotangentSpace_iff, isField_iff_maximalIdeal_eq]
    exact IsDiscreteValuationRing.not_a_field _
