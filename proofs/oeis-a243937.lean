import OMAStatements.S_oeis_a243937
open OMA.S_oeis_a243937
theorem K (m : ℕ) : m ≠ 1 → 2 ≤ m.minFac ∧ (m % 2 = 0 → m.minFac ≤ 2) ∧ (m % 3 = 0 → m.minFac ≤ 3) ∧
    (m % 5 = 0 → m.minFac ≤ 5) ∧ (m.minFac = 2 → m % 2 = 0) ∧ (m.minFac = 3 → m % 3 = 0) ∧
    m.minFac ≠ 4 ∧ (m.minFac = 5 → m % 5 = 0) ∧ m.minFac ≠ 6 := by
  intro h
  have hp := Nat.minFac_prime h
  have hd := Nat.minFac_dvd m
  refine ⟨hp.two_le,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro e <;>
    first | exact Nat.minFac_le_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero e) | rw [e] at hp hd <;>
      first | omega | exact absurd hp (by decide)
theorem M (z : ℕ) : (z ∈ S → 6 ≤ z ∧ z % 2 = 0 ∧ z % 6 ≠ 4 ∧ z % 30 ≠ 26) ∧
    (6 ≤ z → z % 6 = 0 ∨ z % 30 = 8 → z ∈ S) := by
  simp only [S,Set.mem_setOf_eq,Nat.even_iff]
  have := K (z - 1)
  have := K (z - 3)
  omega
theorem inf : (Set.ofPred (· ∈ S)).Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨B,hB⟩ => by
    have := hB ((M (6 * B + 6)).2 (by omega) (by omega))
    omega
theorem step (n : ℕ) (hn : 1 ≤ n) : 6 ≤ a n ∧ a n % 2 = 0 ∧ a n % 6 ≠ 4 ∧ a n % 30 ≠ 26 ∧
    a (n + 1) = a n + d n ∧ 0 < d n ∧ d n ≤ 6 - a n % 6 ∧ (a n % 30 = 6 → d n ≤ 2) := by
  obtain ⟨i,rfl⟩ : ∃ i,n = i + 1 := ⟨n - 1,by omega⟩
  simp only [d,a,Nat.add_sub_cancel]
  have hl : ∀ z ∈ S,Nat.nth (· ∈ S) i < z → Nat.nth (· ∈ S) (i + 1) ≤ z := fun z hz h =>
    not_lt.1 fun h' => absurd (Nat.le_nth_of_lt_nth_succ h' hz) (not_le.2 h)
  have := (M _).1 (Nat.nth_mem_of_infinite inf i)
  have := (M _).1 (Nat.nth_mem_of_infinite inf (i + 1))
  have := Nat.nth_strictMono inf i.lt_add_one
  have := hl (Nat.nth (· ∈ S) i + 6 - Nat.nth (· ∈ S) i % 6) ((M _).2 (by omega) (by omega)) (by omega)
  have := fun h => hl (Nat.nth (· ∈ S) i + 2) ((M _).2 (by omega) h) (by omega)
  omega
noncomputable def r (n k : ℕ) := (a n + k) % 30
theorem Q (n : ℕ) (hn : 1 ≤ n) : (d n = 6 → r (n + 1) 18 = r n 18 + 6 ∧ r n 18 < 24) ∧
    (d n = 2 → d (n + 1) = 4 → r (n + 2) 0 = r n 0 + 6 ∧ r n 0 < 24) := by
  have := step n hn;have := step (n + 1) (by omega);have := step (n + 2) (by omega)
  unfold r;simp only [add_assoc,Nat.reduceAdd] at *;omega
theorem OMA.solution : type_of% @OMA.S_oeis_a243937.main := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro n hn <;> try intro h
  all_goals have s := fun k => step (n + k) (by omega)
  all_goals have q := fun k => Q (n + k) (by omega)
  · have := s 0;have := s 1;simp only [add_zero] at *;omega
  · have := s 0;have := s 1;have := s 2;simp only [add_assoc,Nat.reduceAdd,add_zero] at *;omega
  · have := s 0;have := s 1;have := s 2;simp only [add_assoc,Nat.reduceAdd,add_zero] at *;omega
  · have := (q 0).1 (h 0 (by omega));have := (q 1).1 (h 1 (by omega));have := (q 2).1 (h 2 (by omega))
    have := (q 3).1 (h 3 (by omega));have := (q 4).1 (h 4 (by omega))
    simp only [add_assoc,Nat.reduceAdd,add_zero] at *
    omega
  · have := (q 0).2 (h 0 (by omega)).1 (h 0 (by omega)).2;have := (q 2).2 (h 1 (by omega)).1 (h 1 (by omega)).2
    have := (q 4).2 (h 2 (by omega)).1 (h 2 (by omega)).2;have := (q 6).2 (h 3 (by omega)).1 (h 3 (by omega)).2
    have := (q 8).2 (h 4 (by omega)).1 (h 4 (by omega)).2
    simp only [add_assoc,Nat.reduceAdd,add_zero] at *
    omega
