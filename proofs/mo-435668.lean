import OMAStatements.S_mo_435668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435668.main := by
  intro hMA
  exfalso
  have hccc : OMA.S_mo_435668.IsCCC (Fin 0) := fun A _ => A.to_countable
  have hcard : Cardinal.mk (Fin 0) < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_fin]
    exact Cardinal.natCast_lt_aleph0.trans (Cardinal.cantor Cardinal.aleph0)
  obtain ⟨G, ⟨⟨x, _⟩, _⟩, _⟩ :=
    hMA (Fin 0) hccc (Fin 0) hcard (fun i => i.elim0) (fun i => i.elim0)
  exact x.elim0
