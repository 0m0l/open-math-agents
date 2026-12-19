import OMAStatements.S_oeis_a175073

open OMA.S_oeis_a175073

private lemma step_bounds (n : ℕ) (hn : 3 ≤ n) : 0 < step n ∧ step n < n := by
  have hn2 : n / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hhalf, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hn2
  have hple : p ≤ n := by omega
  have hplt : p < n := hple.lt_of_ne (by
    rintro rfl
    have h2 : p = 2 := (Nat.Prime.even_iff hp).mp (by rw [Nat.even_iff]; omega)
    omega)
  have hg : p ≤ prevPrime n := Nat.le_findGreatest (by omega) hp
  have hgl : prevPrime n < n := (Nat.findGreatest_le (P := Nat.Prime) (n - 1)).trans_lt (by omega)
  have hhigh : n < 2 * prevPrime n := by omega
  have hmod : n % prevPrime n = n - prevPrime n :=
    (Nat.mod_eq_sub_mod (by omega : prevPrime n ≤ n)).trans (Nat.mod_eq_of_lt (by omega))
  simp only [step, if_pos hn, hmod]
  omega

private lemma reaches (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, step^[k] n = 1 ∨ step^[k] n = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 3
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> exact ⟨0, by simp⟩
    · have hb := step_bounds n (by omega)
      obtain ⟨k, hk⟩ := ih (step n) hb.2 hb.1
      refine ⟨k + 1, ?_⟩
      simpa only [Function.iterate_succ_apply] using hk

theorem OMA.solution : type_of% @OMA.S_oeis_a175073.main := by
  intro q hq
  exact reaches q hq.pos