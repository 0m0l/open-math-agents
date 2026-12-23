import OMAStatements.S_mo_416286
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_416286.main := by
  intro X Y A B _ _ _ _ _ _ _ _ f hf i j hi hdi hj hdj
  let g x := (i x, j (f x))
  have hp : Continuous fun z : closure (range g) => z.1.1 := by fun_prop
  refine ⟨closure (range g), isClosed_closure.isCompact, fun x => ⟨g x, subset_closure ⟨x, rfl⟩⟩, hi.of_comp (g := fun z : closure (range g) => z.1.1) ((hi.continuous.prodMk (hj.continuous.comp hf)).subtype_mk _) hp, Subtype.dense_iff.2 (by rw [← range_comp]; rfl), hp, fun a => ?_, by fun_prop, fun x => ⟨rfl, rfl⟩⟩
  obtain ⟨z, hz, rfl⟩ := ((isClosed_closure (s := range g)).isCompact.image continuous_fst).isClosed.closure_subset_iff.2 (by rintro _ ⟨x, rfl⟩; exact ⟨g x, subset_closure ⟨x, rfl⟩, rfl⟩) (hdi a)
  exact ⟨⟨z, hz⟩, rfl⟩
