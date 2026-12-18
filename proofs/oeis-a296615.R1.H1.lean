import OMAReductions.R_oeis_a296615_R1

namespace A296615FinitePrefixes

open OMA.S_oeis_a296615

private def moves (l : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ l ∧ ∃ j : ℕ, l.headD 0 ^^^ m = j ^ 3}

private theorem moves_nonempty (l : List ℕ) : (moves l).Nonempty := by
  classical
  let f : ℕ → ℕ := fun j => l.headD 0 ^^^ j ^ 3
  have hinj : Function.Injective f := by
    intro j k h
    have hh := congrArg (fun x : ℕ => l.headD 0 ^^^ x) h
    simp only [f, Nat.xor_xor_cancel_left] at hh
    exact Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) hh
  by_contra he
  apply (Set.infinite_range_of_injective hinj)
  have hsub : Set.range f ⊆ (↑(insert 0 l.toFinset : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨j, rfl⟩
    by_cases hz : f j = 0
    · simp [hz]
    by_cases hm : f j ∈ l
    · simp [hm]
    exact (he ⟨f j, Nat.pos_of_ne_zero hz, hm,
      j, by simp only [f, Nat.xor_xor_cancel_left]⟩).elim
  exact (Finset.finite_toSet _).subset hsub

private theorem next_least (l : List ℕ) : IsLeast (moves l) (next l) := by
  change IsLeast (moves l) (sInf (moves l))
  exact isLeast_csInf (moves_nonempty l)

private theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

private theorem reverse_at_end (k : ℕ) : (terms k).reverse.getD k 0 = (terms k).headD 0 := by
  have hrev : k < (terms k).reverse.length := by simp [terms_length]
  have h0 : 0 < (terms k).length := by simp [terms_length]
  rw [List.headD_eq_getD, List.getD_eq_getElem _ _ hrev,
    List.getD_eq_getElem _ _ h0, List.getElem_reverse]
  congr 1
  simp [terms_length]

private theorem a_head (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  rw [a, if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel]
  have hl : k < (terms k).reverse.length := by simp [terms_length]
  rw [show terms (k + 1) = next (terms k) :: terms k from rfl, List.reverse_cons,
    List.getD_append _ _ _ _ hl, reverse_at_end]

private theorem history (i j : ℕ) (h : i ≤ j) : (terms i).headD 0 ∈ terms j := by
  induction h with
  | refl => cases i <;> simp [terms]
  | @step j h ih => exact List.mem_cons_of_mem _ ih

private theorem distinct_heads {i j : ℕ} (h : i < j) :
    (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    change (terms i).headD 0 ≠ next (terms j)
    intro heq
    have hm := history i j (by omega)
    rw [heq] at hm
    exact (next_least (terms j)).1.2.1 hm

private theorem head_of_mem {m k : ℕ} (hm : m ∈ terms k) :
    ∃ i : ℕ, m = (terms i).headD 0 := by
  induction k with
  | zero => exact ⟨0, by simpa [terms] using hm⟩
  | succ k ih =>
    rcases List.mem_cons.mp hm with he | he
    · exact ⟨k + 1, he⟩
    · exact ih he

private theorem positive_head (i : ℕ) : 0 < (terms i).headD 0 := by
  cases i with
  | zero => decide
  | succ i => exact (next_least (terms i)).1.1

end A296615FinitePrefixes

open OMA.S_oeis_a296615 A296615FinitePrefixes in
theorem OMA.solution : OMA.R_oeis_a296615_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by change 1 ≤ i at hi; omega⟩
    rw [a_head]
    exact positive_head k
  · intro i hi j hj heq
    obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by change 1 ≤ i at hi; omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, j = v + 1 := ⟨j - 1, by change 1 ≤ j at hj; omega⟩
    rw [a_head, a_head] at heq
    rcases lt_trichotomy u v with h | h | h
    · exact (distinct_heads h heq).elim
    · exact congrArg (fun x : ℕ => x + 1) h
    · exact (distinct_heads h heq.symm).elim
  · intro n m hn hm hmiss hcube
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [a_head (k + 1)]
    change next (terms k) ≤ m
    have hnot : m ∉ terms k := by
      intro hmem
      obtain ⟨i, hi⟩ := head_of_mem hmem
      exact hmiss ⟨i + 1, (a_head i).trans hi.symm⟩
    exact (next_least (terms k)).2 ⟨hm, hnot, by rwa [a_head] at hcube⟩
