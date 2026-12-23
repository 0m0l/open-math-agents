import OMAStatements.S_oeis_a263716

open OMA.S_oeis_a263716

private def q0 (n : ℕ) := (traversal n).1

private theorem q1 (n : ℕ) : q0 (n + 1) = insert (a n) (q0 n) := rfl

private theorem q2 (n : ℕ) : a (n + 1) =
    if step (a n) ∈ q0 (n + 1) then firstMissing (q0 (n + 1)) else step (a n) := rfl

private theorem q3 (k n : ℕ) :
    k ∈ q0 n ↔ k = 0 ∨ ∃ i < n, a i = k := by
  induction n with
  | zero => simp [q0, traversal]
  | succ n ih =>
    rw [q1, Finset.mem_insert, ih]
    constructor
    · rintro (h | h | ⟨i, hi, he⟩)
      · exact Or.inr ⟨n, by omega, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, he⟩
    · rintro (h | ⟨i, hi, he⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr (Or.inr ⟨i, hlt, he⟩)
        · exact Or.inl he.symm

private theorem q4 (n : ℕ) : a n ∉ q0 n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [q2]
    split
    · exact Nat.find_spec (Infinite.exists_notMem_finset _)
    · assumption

private theorem q5 (n : ℕ) : 0 < a n := by
  have h := q4 n
  rw [q3] at h
  omega

private theorem q6 : Function.Injective a := by
  have different (i j : ℕ) (h : i < j) : a i ≠ a j :=
    fun he => q4 j ((q3 _ _).2 (Or.inr ⟨i, h, he⟩))
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (different i j h he).elim
  · exact h
  · exact (different j i h he.symm).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a263716.main := by
  have tend := q6.nat_tendsto_atTop
  refine ⟨tend, ?_⟩
  intro collatz
  refine ⟨q6, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact q5 n
  · intro k hk
    change 0 < k at hk
    by_contra missing
    have unseen (n : ℕ) : k ∉ q0 n := by
      rw [q3]
      rintro (rfl | ⟨i, _, he⟩)
      · omega
      · exact missing ⟨i, he⟩
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp tend) (k + 1)
    have follows (n : ℕ) (hn : N ≤ n) : a (n + 1) = step (a n) := by
      rw [q2]
      split
      · rename_i repeatStep
        have upper : firstMissing (q0 (n + 1)) ≤ k := Nat.find_min' (Infinite.exists_notMem_finset (q0 (n + 1))) (unseen _)
        have lower := hN (n + 1) (by omega)
        rw [q2, if_pos repeatStep] at lower
        omega
      · rfl
    have orbit (t : ℕ) : a (N + t) = step^[t] (a N) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Nat.add_succ, follows (N + t) (by omega), ih, Function.iterate_succ_apply']
    obtain ⟨t, ht⟩ := collatz (a N) (q5 N)
    have hlarge := hN (N + t) (by omega)
    rw [orbit, ht] at hlarge
    omega
