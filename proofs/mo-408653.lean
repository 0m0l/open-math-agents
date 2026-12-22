import OMAStatements.S_mo_408653
open Finset Algebra
-- Term-mode strong induction: b n = w n - (lower terms), each of which lies in the adjoin of g.
theorem OMA.solution : type_of% @OMA.S_mo_408653.main := fun b g _ _ hsp hw hrel =>
  have h n : b n ∈ adjoin ℤ (Set.range g) := Nat.strong_induction_on n fun n ih => sub_eq_of_eq_add (hrel n) ▸ sub_mem (hw n) (sum_mem fun j hj => mul_mem (Subalgebra.algebraMap_mem _ _) (ih j (mem_range.1 hj)))
  ⟨h, top_unique (hsp ▸ adjoin_le (Set.range_subset_iff.2 h))⟩
