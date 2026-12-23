import OMAStatements.S_mo_464424
import Mathlib

/-!
Pick `a` outside the range of `f`. The iterates `a, f a, f (f a), …` are pairwise distinct: if
`f^[m] a = f^[m + k] a` then `a = f^[k] a` by injectivity, and `k > 0` would put `a` in the range
of `f`. The set of even iterates is infinite, and its complement contains the infinite set of
odd iterates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_464424.main := by
  intro A f hf hns
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, f x ≠ a := by
    by_contra hcon
    exact hns fun a => not_forall_not.mp fun hx => hcon ⟨a, hx⟩
  have key : ∀ m k : ℕ, f^[m] a = f^[m + k] a → k = 0 := by
    intro m k h
    rw [Function.iterate_add_apply] at h
    have h2 := (hf.iterate m) h
    rcases k with _ | k
    · rfl
    · rw [Function.iterate_succ_apply'] at h2
      exact absurd h2.symm (ha _)
  have hinj : ∀ m n : ℕ, f^[m] a = f^[n] a → m = n := by
    intro m n h
    rcases le_total m n with hmn | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h3 := key m k h
      omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h3 := key n k h.symm
      omega
  refine ⟨Set.range fun n : ℕ => f^[2 * n] a, Set.infinite_range_of_injective ?_, ?_⟩
  · intro m n h
    have h3 := hinj (2 * m) (2 * n) h
    omega
  · refine Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun n : ℕ => f^[2 * n + 1] a) ?_)
    · rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
      have h3 := hinj (2 * m) (2 * n + 1) hm
      omega
    · intro m n h
      have h3 := hinj (2 * m + 1) (2 * n + 1) h
      omega
