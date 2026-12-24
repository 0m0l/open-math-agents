import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1

namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1

open scoped Nat

-- A nontrivial root of X(X+1) modulo n!, obtainable by CRT on the
-- 2-primary and odd parts (both exceed one).
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ r : ℕ, 0 < r ∧ r + 1 < n ! ∧ n ! ∣ r * (r + 1)

-- Test only exceptional binomial hits. The shorter block starts at a+3
-- and ends at x = a+3+j. The obstruction rules out ending at x-1,
-- so the new block must end at most at x-2.
def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∀ j a q : ℕ, 1 ≤ j → j + 2 < n → a + 3 ≤ n ! →
    (j + 1)! * (a + 3 + j).choose (j + 1) = n ! * q →
    ¬ (a + 3 + j ∣ (a + 1) * (a + 2) * q) →
    ∃ b < a, n ! ∣ (j + 2)! * (b + (j + 2)).choose (j + 2)

theorem main : H1 → H2 → OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1.H2 := by
  classical
  intro hroot htest N
  obtain ⟨n, hn, test⟩ := htest N
  refine ⟨n, hn, ?_⟩
  intro k hk hkn
  simp only [← Nat.ascFactorial_eq_prod_range]
  by_cases htwo : k = 2
  · subst k
    obtain ⟨r, hr, hlt, hd⟩ := hroot n (by omega)
    refine ⟨r, hr, by simpa [Nat.ascFactorial, mul_comm] using hd, ?_⟩
    intro u hu hub hdv
    have d : n ! ∣ u := by simpa [Nat.ascFactorial] using hdv
    exact (not_le.mpr (lt_of_le_of_lt hub hlt)) (Nat.le_of_dvd hu d)
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  change ∃ m : ℕ, 0 < m ∧ n ! ∣ m.ascFactorial (j + 2) ∧
    ∀ u : ℕ, 0 < u → u ≤ m + 1 → ¬ n ! ∣ u.ascFactorial (j + 1)
  let P := fun u : ℕ => 0 < u ∧ n ! ∣ u.ascFactorial (j + 1)
  have base : P (n !) := by
    refine ⟨Nat.factorial_pos _, ?_⟩
    rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    exact dvd_mul_right _ _
  have ex : ∃ u, P u := ⟨_, base⟩
  let s := Nat.find ex
  have hs : P s := Nat.find_spec ex
  have bound : s ≤ n ! := Nat.find_min' ex base
  have lower : 3 ≤ s := by
    have pos := hs.1
    have hd := hs.2
    by_contra bad
    have d : n ! ∣ (j + 2)! := by
      rcases (show s = 1 ∨ s = 2 by omega) with e | e
      · rw [e, Nat.one_ascFactorial] at hd
        exact hd.trans (Nat.factorial_dvd_factorial (by omega))
      · rw [e] at hd
        rw [← Nat.one_ascFactorial (j + 2), Nat.ascFactorial_succ, ← Nat.succ_ascFactorial,
          one_mul]
        exact hd
    exact (Nat.not_le_of_lt (Nat.factorial_lt_of_lt (by omega) hkn))
      (Nat.le_of_dvd (Nat.factorial_pos _) d)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, s = a + 3 := ⟨s - 3, by omega⟩
  obtain ⟨q, hq⟩ := hs.2
  rw [ha] at hq
  suffices ∃ b ≤ a, n ! ∣ (b + 1).ascFactorial (j + 2) by
    obtain ⟨b, hb, hd⟩ := this
    refine ⟨b + 1, by omega, hd, ?_⟩
    intro u hu hub du
    have le : s ≤ u := Nat.find_min' ex ⟨hu, du⟩
    omega
  by_cases shift : a + 3 + j ∣ (a + 1) * (a + 2) * q
  · obtain ⟨t, ht⟩ := shift
    refine ⟨a, le_rfl, t, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a + 3 + j by omega)
    rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    rw [Nat.ascFactorial_succ] at hq
    change (a + 3 + j) * ((a + 1) * ((a + 2) * (a + 3).ascFactorial j)) = _
    calc
      _ = (a + 1) * (a + 2) * ((a + 3 + j) * (a + 3).ascFactorial j) := by ring
      _ = n ! * ((a + 1) * (a + 2) * q) := by rw [hq]; ring
      _ = _ := by rw [ht]; ring
  · rw [Nat.ascFactorial_eq_factorial_mul_choose, show a + 2 + (j + 1) = a + 3 + j by omega] at hq
    obtain ⟨b, hb, hd⟩ := test j a q (by omega) hkn (by omega) hq shift
    exact ⟨b, hb.le, by rw [Nat.ascFactorial_eq_factorial_mul_choose]; exact hd⟩

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1
