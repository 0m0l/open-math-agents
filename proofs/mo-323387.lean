import OMAStatements.S_mo_323387
import Mathlib
open OMA.S_mo_323387
open scoped Classical

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323387.main) := by
  intro h
  let e := OnePoint.isOpenEmbedding_coe (X := ℕ)
  have := e.toIsEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  obtain ⟨p, -, ⟨f⟩⟩ := h ℕ ⟨_, e.isOpen_range⟩ ⟨_, ⟨fun _ => isTrue trivial, Computable.const true⟩, ⟨(Equiv.Set.univ ℕ).symm⟩⟩
  refine Function.cantor_injective (fun s => (f ⟨fun u => if u.1 ∈ (↑) '' s then 1 else 0, .of_discrete _⟩).1) fun s t h => Set.ext fun n => ?_
  have := DFunLike.congr_fun (f.injective (Subtype.ext h)) ⟨n, n, rfl⟩
  by_cases n ∈ s <;> by_cases n ∈ t <;> simp_all
