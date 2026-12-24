import OMAReductions.R_oeis_a360931_R1_H1_R1

-- Step oeis-a360931.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a360931.R1.H1.R1
-- Credit: @0m0l
-- H1 := Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n}

open OMA.S_oeis_a360931

namespace A360931Forward

-- The next admissible value exists. Add a large multiple of the penultimate
-- term to the last one, making the result larger than every entry so far.
lemma fresh (l : List ℕ) (h : 2 ≤ l.getD 1 0) :
    2 ≤ OMA.S_oeis_a360931.next l ∧ OMA.S_oeis_a360931.next l ∉ l := by
  let t := (l.sum + 2) * l.getD 1 0
  have ht : l.sum + 2 ≤ t := Nat.le_mul_of_pos_right _ (by omega)
  have ex : {m : ℕ | 1 < m ∧ m ∉ l ∧
      1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}.Nonempty := by
    refine ⟨l.getD 0 0 + t, by omega, fun hm => ?_, ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rw [Nat.cast_add, add_sub_cancel_left, Int.natAbs_natCast,
          Nat.gcd_eq_right (show l.getD 1 0 ∣ t from dvd_mul_left _ _)]
      exact h
  have hs := Nat.sInf_mem ex
  exact ⟨hs.1, hs.2.1⟩

lemma len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma good (k : ℕ) : (terms k).Nodup ∧ ∀ x ∈ terms k, 2 ≤ x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have h : 2 ≤ (terms k).getD 1 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [len]; omega)]
      exact ih.2 _ (List.getElem_mem _)
    obtain ⟨hp, hn⟩ := fresh _ h
    rw [terms]
    exact ⟨List.nodup_cons.mpr ⟨hn, ih.1⟩, List.forall_mem_cons.mpr ⟨hp, ih.2⟩⟩

-- Appending to the chronological list leaves all earlier indices unchanged.
lemma stable (n k : ℕ) (h : n ≤ k) :
    (terms k).reverse.getD (n - 1) 0 = a n := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega)]
    exact ih

end A360931Forward

open A360931Forward

theorem OMA.solution : OMA.R_oeis_a360931_R1_H1_R1.H1 := by
  constructor
  · intro n _
    change 2 ≤ (terms n).reverse.getD (n - 1) 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, len]; omega)]
    exact (good n).2 _ (List.mem_reverse.mp (List.getElem_mem _))
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [← stable i (i + j) (by omega), ← stable j (i + j) (by omega),
        List.getD_eq_getElem _ _ (by rw [List.length_reverse, len]; omega),
        List.getD_eq_getElem _ _ (by rw [List.length_reverse, len]; omega),
        (List.nodup_reverse.mpr (good (i + j)).1).getElem_inj_iff] at he
    omega
