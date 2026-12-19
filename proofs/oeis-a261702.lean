import OMAStatements.S_oeis_a261702

open OMA.S_oeis_a261702 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261702.main := by
  classical
  have ex (s : Finset ℕ) : ∃ k, eligible s k := by
    by_cases h1 : 1 ∈ s
    · have hex : ∃ j : ℕ, 2 ^ j ∉ s := by
        by_contra hc; push Not at hc
        have hinj : Function.Injective (fun j : ℕ => 2 ^ j) := Nat.pow_right_injective le_rfl
        exact Set.infinite_range_of_injective hinj (s.finite_toSet.subset (by rintro _ ⟨j, rfl⟩; exact hc j))
      let j := Nat.find hex
      have hj : 2 ^ j ∉ s := Nat.find_spec hex
      have hj0 : j ≠ 0 := fun h0 => hj (by simpa [h0] using h1)
      obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hm : 2 ^ i ∈ s := by by_contra hn; exact Nat.find_min hex (show i < j by omega) hn
      refine ⟨2 ^ j, by positivity, hj, Or.inr ?_⟩
      rwa [show step (2 ^ j) = 2 ^ i by unfold step; rw [hi, pow_succ, if_pos (by simp)]; omega]
    · exact ⟨1, by decide, h1, Or.inl rfl⟩
  have pe (s : Finset ℕ) : eligible s (pick s) := by unfold pick; rw [dif_pos (ex s)]; exact Nat.find_spec (ex s)
  have pl (s : Finset ℕ) (k : ℕ) (hk : eligible s k) : pick s ≤ k := by
    unfold pick; rw [dif_pos ⟨k, hk⟩]; exact Nat.find_min' _ hk
  have sm : ∀ {n m}, n ≤ m → seen n ⊆ seen m := fun h => by
    induction h with | refl => exact le_rfl | step _ ih => exact ih.trans (Finset.subset_insert _ _)
  have tm {n m : ℕ} (h : n < m) : term n ∈ seen m := sm h (Finset.mem_insert_self _ _)
  have ti : Function.Injective term := fun a b h => by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have := tm h1; rw [h] at this; exact absurd this (pe (seen b)).2.1
    · exact h1
    · have := tm h1; rw [← h] at this; exact absurd this (pe (seen a)).2.1
  have ms : ∀ n k, k ∈ seen n → ∃ m, term m = k := fun n => by
    induction n with
    | zero => intro _ hk; simp [seen] at hk
    | succ n ih => intro k hk; rcases Finset.mem_insert.1 hk with rfl | hk; exact ⟨n, rfl⟩; exact ih k hk
  have hit (k : ℕ) (hk : 0 < k) (N : ℕ) (h : ∀ n, N ≤ n → k = 1 ∨ step k ∈ seen n) : ∃ m, term m = k := by
    by_contra hc; push Not at hc
    exact (Set.infinite_of_injective_forall_mem (s := Set.Icc 1 k) (f := fun n => term (n + N))
      (fun a b hab => by have := ti hab; omega)
      (fun n => ⟨(pe (seen _)).1, pl _ _ ⟨hk, fun hm => by obtain ⟨m, rfl⟩ := ms _ _ hm; exact hc m rfl, h _ (by omega)⟩⟩))
      (Set.finite_Icc 1 k)
  have reach : ∀ k, ReachesOne k → 0 < k → ∃ n, term n = k := fun k hr => by
    induction hr with
    | one => exact fun _ => hit 1 (by decide) 0 fun _ _ => Or.inl rfl
    | @back k hr ih =>
      intro hk
      obtain ⟨m, hm⟩ := ih (by unfold step; split_ifs <;> omega)
      exact hit k hk (m + 1) fun n hn => Or.inr (sm hn (hm ▸ tm (Nat.lt_succ_self m)))
  exact fun hC => ⟨ti, fun n => (pe (seen n)).1, fun k hk => reach k (hC k hk) hk⟩
