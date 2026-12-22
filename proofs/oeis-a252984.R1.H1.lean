import OMAReductions.R_oeis_a252984_R1

-- Credit: @qwe75983

/-!
# Distinctness of A252984

If the previous sum is S, then 3S is unused and admissible because the
product contains the initial factor 4. Hence the minimum is always fresh.
-/

open OMA.S_oeis_a252984

namespace A252984

private theorem history (n : ℕ) :
    4 ≤ (tab n).sum ∧ 4 ∣ (tab n).prod ∧ (tab n).Nodup ∧ (tab n).length = n + 1 := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    obtain ⟨hs, hd, nd, len⟩ := ih
    have h : {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ ((tab n).sum + m) ∣ (tab n).prod * m}.Nonempty := by
      refine ⟨3 * (tab n).sum, by omega, fun hm => ?_, ?_⟩
      · have := List.le_sum_of_mem hm
        omega
      · obtain ⟨u, hu⟩ := hd
        refine ⟨3 * u, ?_⟩
        rw [hu]
        ring
    have fresh : OMA.S_oeis_a252984.next (tab n) ∉ tab n := (Nat.sInf_mem h).2.1
    rw [tab]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.sum_append]
      exact Nat.le_trans hs (Nat.le_add_right _ _)
    · rw [List.prod_append]
      exact dvd_mul_of_dvd_left hd _
    · rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
      exact ⟨fresh, nd⟩
    · simp [len]

private theorem stable {i n : ℕ} (h : i ≤ n) : (tab n).getD i 0 = a i := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    have bound : i < (tab n).length := by
      rw [(history n).2.2.2]
      exact Nat.lt_succ_of_le hn
    rw [tab, List.getD_append _ _ _ _ bound]
    exact ih

end A252984

theorem OMA.solution : OMA.R_oeis_a252984_R1.H1 := by
  intro i j he
  obtain ⟨_, _, nd, len⟩ := A252984.history (i + j)
  have bi : i < (tab (i + j)).length := by omega
  have bj : j < (tab (i + j)).length := by omega
  rw [← A252984.stable (Nat.le_add_right i j), ← A252984.stable (Nat.le_add_left j i),
    List.getD_eq_getElem _ 0 bi, List.getD_eq_getElem _ 0 bj] at he
  exact nd.getElem_inj_iff.mp he
