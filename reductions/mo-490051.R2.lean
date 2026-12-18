import OMAStatements.S_mo_490051

-- Credit: @bigdegenenergy.

open scoped BigOperators

namespace OMA.R_mo_490051_R2

/-- If a union-closed family contains `{k}`, that particular `k` satisfies the inequality.
Neither full support nor a separate positivity assumption on `n` is needed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (k : Fin n),
    ({k} : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card

/-- The remaining case: the family covers the universe but has no singleton member. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0 < n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ k : Fin n, ({k} : Finset (Fin n)) ∉ F) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => k ∈ A), A.card

/-- Insert `k` into each set missing it. Erasing `k` recovers the original set, and
insertion adds exactly one to its cardinality. -/
theorem singleton_case : H1 := by
  intro n F k hk hUnion
  let S := F.filter (fun A => k ∉ A)
  let T := F.filter (fun A => k ∈ A)
  have hmiss (A : Finset (Fin n)) (hA : A ∈ S) : k ∉ A :=
    (Finset.mem_filter.mp hA).2
  have hrecover (A : Finset (Fin n)) (hA : A ∈ S) : (insert k A).erase k = A := by
    ext i
    by_cases hi : i = k
    · subst i
      simp [hmiss A hA]
    · simp [hi]
  have hinj : Set.InjOn (fun A : Finset (Fin n) => insert k A) (S : Set _) := by
    intro A hA B hB hAB
    simpa only [hrecover A (Finset.mem_coe.mp hA), hrecover B (Finset.mem_coe.mp hB)]
      using congrArg (fun C : Finset (Fin n) => C.erase k) hAB
  have hsub : S.image (fun A => insert k A) ⊆ T := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    apply Finset.mem_filter.mpr
    exact ⟨by
      rw [← Finset.union_singleton]
      exact hUnion A (Finset.mem_filter.mp hA).1 {k} hk,
      Finset.mem_insert_self k A⟩
  calc
    (∑ A ∈ S, (A.card + 1)) = ∑ A ∈ S, (insert k A).card := by
      apply Finset.sum_congr rfl
      intro A hA
      exact (Finset.card_insert_of_notMem (hmiss A hA)).symm
    _ = ∑ B ∈ S.image (fun A => insert k A), B.card :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ B ∈ T, B.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => Nat.zero_le B.card)

/-- Use the singleton itself as a witness when available, and otherwise apply
only the singleton-free hypothesis. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_490051.main := by
  intro h₁ h₂ n F hn hCover hUnion
  by_cases h : ∃ k : Fin n, ({k} : Finset (Fin n)) ∈ F
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, h₁ n F k hk hUnion⟩
  · exact h₂ n F hn hCover hUnion (fun k hk => h ⟨k, hk⟩)

end OMA.R_mo_490051_R2
