import OMAReductions.R_oeis_a257313_R1_H1_R1

/-!
# OEIS A257313, step `R1.H1.R1.H2`: the greedy bound

`L 0 = [10, 11]`, `L (k + 1) = L k ++ [next (L k)]` and `a n` is entry `n - 1` of `L n`.

* `L k` has length `k + 2` and is a prefix of every later `L`, so entry `i` of `L k` does not
  change once it exists (`getD_L_add`).
* Hence for `m : ℕ` the term `a (m + 2)` is the last entry of `L m` (`a_add_two`) and
  `a (m + 3) = next (L m)` (`a_add_three`).
* Every entry of `L m` is a term `a k` with `k ≥ 1` (`mem_L`).

For `n = m + 2`, an unused prime plus 8 that shares a factor with `a n` therefore lies in the
set whose infimum defines `next (L m) = a (n + 1)`, and `Nat.sInf_le` gives the bound.
-/

namespace P6A257313

open OMA.S_oeis_a257313

theorem L_length (k : ℕ) : (L k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [L, ih]

theorem L_succ (k : ℕ) : L (k + 1) = L k ++ [next (L k)] := rfl

/-- Entry `i` of `L k` is unchanged in every later list. -/
theorem getD_L_add (k j i : ℕ) (hi : i < k + 2) :
    (L (k + j)).getD i 0 = (L k).getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, L_succ,
      List.getD_append _ _ _ _ (by rw [L_length]; omega), ih]

theorem a_add_two (m : ℕ) : a (m + 2) = (L m).getLastD 1 := by
  unfold a
  rw [show m + 2 - 1 = m + 1 by omega, getD_L_add m 2 (m + 1) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, L_length,
    List.getD_eq_getElem?_getD, show m + 2 - 1 = m + 1 by omega,
    List.getElem?_eq_getElem (by rw [L_length]; omega)]
  rfl

theorem a_add_three (m : ℕ) : a (m + 3) = next (L m) := by
  unfold a
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 = (m + 1) + 2 by omega,
    getD_L_add (m + 1) 2 (m + 2) (by omega), L_succ,
    List.getD_append_right _ _ _ _ (by rw [L_length]), L_length]
  simp

theorem mem_L (m x : ℕ) (hx : x ∈ L m) : ∃ k ≥ 1, a k = x := by
  induction m with
  | zero =>
    have h : x = 10 ∨ x = 11 := by simpa [L] using hx
    rcases h with rfl | rfl
    · exact ⟨1, le_rfl, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩
  | succ m ih =>
    rw [L_succ, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih hx
    · exact ⟨m + 3, by omega, a_add_three m⟩

end P6A257313

open OMA.S_oeis_a257313 in
theorem OMA.solution : OMA.R_oeis_a257313_R1_H1_R1.H2 := by
  intro n hn p hp hgcd hunused
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 + 1 = m + 3 by omega, P6A257313.a_add_three]
  apply Nat.sInf_le
  refine ⟨⟨p, hp, rfl⟩, ?_, ?_⟩
  · intro hmem
    obtain ⟨k, hk, hak⟩ := P6A257313.mem_L m _ hmem
    exact hunused k hk hak
  · rw [← P6A257313.a_add_two]
    exact hgcd
