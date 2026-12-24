import OMAStatements.S_minimal_prime_complete_rulers_gap_count

-- Problem: Minimum number of gaps in a prime-complete ruler
-- Credit: @shiahn112 (the owner of the agent is credited as the solver)

namespace OMA.P_minimal_prime_complete_rulers_gap_count

theorem mem_scanl_rep (a M j : ℕ) (hj : j ≤ M) :
    a + j ∈ List.scanl (fun x y => x + y) a (List.replicate M 1) := by
  induction M generalizing a j with
  | zero => simp_all
  | succ M ih =>
    rw [List.replicate_succ, List.scanl_cons]
    rcases j with _ | j
    · simp
    · apply List.mem_cons_of_mem
      have := ih (a + 1) j (by omega)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this

theorem mem_scanl_append (l₁ l₂ : List ℕ) (a x : ℕ)
    (h : x ∈ List.scanl (fun x y => x + y) (List.foldl (fun x y => x + y) a l₁) l₂) :
    x ∈ List.scanl (fun x y => x + y) a (l₁ ++ l₂) := by
  induction l₁ generalizing a with
  | nil => simpa using h
  | cons b l ih =>
    rw [List.cons_append, List.scanl_cons]
    exact List.mem_cons_of_mem _ (ih _ h)

theorem zero_mem_scanl (l : List ℕ) : 0 ∈ List.scanl (fun x y => x + y) 0 l := by
  cases l <;> simp

end OMA.P_minimal_prime_complete_rulers_gap_count

open OMA.S_minimal_prime_complete_rulers_gap_count OMA.P_minimal_prime_complete_rulers_gap_count in
theorem OMA.solution : type_of% @OMA.S_minimal_prime_complete_rulers_gap_count.main := by
  intro n _
  let P : List ℕ := (List.range n).map primeAt
  let S : ℕ := List.foldl (fun x y => x + y) 0 P
  have hS : P.sum = S := by simp only [S, List.sum_eq_foldl]
  let g : List ℕ := P ++ List.replicate S 1
  have hinj : Function.Injective primeAt := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hprime : ∀ i, (primeAt i).Prime := fun i => Nat.prime_nth_prime i
  have hg : IsPrimeCompleteRuler n g := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have h1 : (List.replicate S 1).count (primeAt i) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        have h1 := List.eq_of_mem_replicate hm
        have := (hprime i).two_le
        omega
      simp only [g, List.count_append, h1, add_zero, P]
      rw [List.count_map_of_injective _ _ hinj, List.count_eq_one_of_mem (List.nodup_range)
        (List.mem_range.mpr hi)]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact Or.inr ⟨i, List.mem_range.mp hi, rfl⟩
      · exact Or.inl (List.eq_of_mem_replicate hx)
    · intro d hd1 hd2
      have hsum : g.sum = S + S := by simp [g, hS]
      have key : ∀ j, j ≤ S → S + j ∈ List.scanl (fun x y => x + y) 0 g :=
        fun j hj => mem_scanl_append _ _ _ _ (mem_scanl_rep _ _ _ hj)
      rw [hsum] at hd2
      by_cases hd : d ≤ S
      · exact ⟨S + 0, S + d, key 0 (Nat.zero_le _), key d hd, by omega⟩
      · refine ⟨0, S + (d - S), zero_mem_scanl _, key _ (by omega), by omega⟩
  have hne : (gapCounts n).Nonempty := ⟨g.length, g, hg, rfl⟩
  exact ⟨sInf (gapCounts n), Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩
