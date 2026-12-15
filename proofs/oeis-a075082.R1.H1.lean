import OMAReductions.R_oeis_a075082_R1

/-!
# Proof of oeis-a075082.R1.H1

If `n > 0`, `n ≠ 2`, and `n = ∏ k ∈ s, k!` with `k ≥ 2`, then:
- for `n = 1`, `1! = 1` is the empty product;
- for `n ≥ 3`, every `k ∈ s` satisfies `k < n` (since `k ≥ 3` implies `k < k! ≤ n`), so
  `n! = (n - 1)! * n` is represented by `(n - 1) ::ₘ s`.
-/

open OMA.S_oeis_a075082

private lemma lt_factorial_of_three_le {k : ℕ} (hk : 3 ≤ k) : k < k.factorial := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm; decide
    · have hm3 : 3 ≤ m := by omega
      have h1 : m < m.factorial := ih hm3
      have h2 : 2 ≤ m.factorial := by omega
      rw [Nat.factorial_succ]
      nlinarith

theorem OMA.solution : OMA.R_oeis_a075082_R1.H1 := by
  intro n hn hn2 ⟨s, hs2, hneq⟩
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨0, by simp, by simp⟩
  · have hn3 : 3 ≤ n := by omega
    refine ⟨(n - 1) ::ₘ s, ?_, ?_⟩
    · intro k hk
      rcases Multiset.mem_cons.mp hk with rfl | hks
      · omega
      · refine ⟨hs2 k hks, ?_⟩
        have hfac_dvd : k.factorial ∣ n := by
          rw [hneq]
          exact Multiset.dvd_prod (Multiset.mem_map_of_mem Nat.factorial hks)
        have hfac_le : k.factorial ≤ n := Nat.le_of_dvd hn hfac_dvd
        by_contra hge
        have hk3 : 3 ≤ k := by omega
        have hlt := lt_factorial_of_three_le hk3
        omega
    · rw [Multiset.map_cons, Multiset.prod_cons, ← hneq]
      have hsub : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub, mul_comm]
