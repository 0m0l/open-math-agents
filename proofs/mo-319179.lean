import OMAStatements.S_mo_319179

open OMA.S_mo_319179

theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R hR A hA
  choose f hf using hR
  let Bseq : ℕ → Set X := Nat.rec A (fun _ S => S ∪ (fun p : X × X => f p.1 p.2) '' (S ×ˢ S))
  have hmono_succ : ∀ n : ℕ, Bseq n ⊆ Bseq (n + 1) := fun _ => Set.subset_union_left
  have hmono : ∀ {m n : ℕ}, m ≤ n → Bseq m ⊆ Bseq n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (hmono_succ k)
  have hcount : ∀ n : ℕ, (Bseq n).Countable := by
    intro n
    induction n with
    | zero => exact hA
    | succ k ih => exact ih.union ((ih.prod ih).image _)
  refine ⟨⋃ n : ℕ, Bseq n, Set.countable_iUnion hcount, Set.subset_iUnion Bseq 0, ?_⟩
  intro x hx x' hx'
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx'
  let N := max m k
  have hxN : x ∈ Bseq N := hmono (le_max_left m k) hm
  have hx'N : x' ∈ Bseq N := hmono (le_max_right m k) hk
  refine ⟨f x x', ?_, hf x x'⟩
  exact Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨(x, x'), ⟨hxN, hx'N⟩, rfl⟩⟩
