import OMAStatements.S_oeis_a273400

open OMA.S_oeis_a273400

private lemma L (n : ℕ) : 2 ^ n ≤ catalan (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc, pow_succ]
    simp
    lia

theorem OMA.solution : type_of% @OMA.S_oeis_a273400.main := by
  have q (m : ℕ) : 4 * m + 25 ≤ 2 ^ (m + 5) := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; lia
  refine (Set.finite_lt_nat 4).subset fun n hn => ?_
  by_contra h
  simp at h hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  have b := (Nat.pow_le_pow_right two_pos (by lia : 3 ≤ k + 3)).trans (L (k + 3))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ catalan (k + 4) by lia)
  have h1 := (q m).trans (L (m + 5))
  have h2 := L (catalan (m + 6) - 1)
  rw [Nat.sub_add_cancel (by lia)] at h2
  have h3 : 10 ^ (m + 6) ≤ 2 ^ (catalan (m + 6) - 1) :=
    (Nat.pow_le_pow_left (by decide : 10 ≤ 2 ^ 4) _).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by lia))
  have h4 := Nat.lt_base_pow_length_digits (b := 10) (m := a (k + 4)) (by decide)
  have h5 := Nat.pow_le_pow_right (by decide : 0 < 10) hn.le
  unfold a at h4 h5
  rw [hm] at h4 h5
  lia
