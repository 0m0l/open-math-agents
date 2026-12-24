import OMAStatements.S_mo_191071
import Mathlib

/-! The algebra on ℕ with one constant for each natural number has no proper subalgebra at all,
so in particular none of size aleph0. -/

theorem OMA.solution : type_of% @OMA.S_mo_191071.main := by
  intro h
  obtain ⟨S, hS, hcl, -⟩ := h ℕ ℕ (fun _ => 0) (fun n _ => n) Cardinal.mk_nat
  apply hS
  ext n
  simp only [Set.mem_univ, iff_true]
  exact hcl n Fin.elim0 (fun j => j.elim0)
