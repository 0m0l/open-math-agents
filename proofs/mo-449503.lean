import OMAStatements.S_mo_449503
import Mathlib

-- Both (2) and (4) satisfy the conditions: a prime containing 4 = 2^2 contains 2. Uniqueness
-- would force (2) = (4), but 4 does not divide 2. Same counterexample as the merged proof.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449503.main) := fun ⟨I, _, h⟩ => by
  have := (h (.span {2}) ⟨Submodule.fg_span (Set.finite_singleton 2), le_rfl, fun _ _ => id⟩).trans (h (.span {4}) ⟨Submodule.fg_span (Set.finite_singleton _), Ideal.span_singleton_le_span_singleton.2 (by norm_num), fun P hp hle => (Ideal.span_singleton_le_iff_mem _).2 (hp.mem_of_pow_mem 2 (hle (Ideal.mem_span_singleton_self _)))⟩).symm
  have := Ideal.mem_span_singleton.1 (this ▸ Ideal.mem_span_singleton_self (2 : ℤ))
  omega
