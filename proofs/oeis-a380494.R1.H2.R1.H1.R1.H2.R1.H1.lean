import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @1E1E1EE

open OMA.S_oeis_a380494 OMA.T81Permutation OMA.A380494 A380494Crossing

/-- A uniform finite window for all digit sums from 72 through 116.
    Four-digit blocks suffice since 9 * (9 * 18 + 1) < 10^4.
    If one sum is missed, the crossing bound squeezes 10^18 + 1
    distinct sequence terms into the numbers below 10^18. -/
theorem OMA.digitSumWindow (s : ℕ) (hs : 72 ≤ s) (ht : s ≤ 116) :
    ∃ i < 10^18, (Nat.digits 10 (a (i+1))).sum = s := by
  by_contra! missing
  have witnesses (b : ℕ) (hb : 0 < b) (hle : b ≤ 9*18+1) (h3 : ¬3 ∣ b) :
      ∃ w, 0 < w ∧ b ∣ w ∧ w ≤ b * (9 * 10^12) ∧ (Nat.digits 10 w).sum + 1 = s + 1 := by
    have co : b.Coprime 9 := by
      rw [show (9 : ℕ) = 3^2 by decide]
      exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).pow_right 2
    obtain ⟨w, hw, hd, hbound, hsum⟩ :=
      bounded_witness_gcd (s := s) (L := 4) hb (by simp [co.gcd_eq_one])
        (by norm_num; omega) hs
    have hp : (10 : ℕ)^(s/9) ≤ 10^12 := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨w, hw, hd, hbound.trans (Nat.mul_le_mul_left b (Nat.mul_le_mul_left 9 hp)),
      congrArg Nat.succ hsum⟩
  have bound (j : ℕ) (hj : j ≤ 10^18) : a (j+1) < 10^18 := by
    apply prefix_bound (K := 18) (M := 9 * 10^12) (p := s+1) (by decide) (by decide) witnesses
    intro t ht' he
    exact missing t (lt_of_lt_of_le ht' hj) (Nat.succ.inj he)
  exact (lt_irrefl (10^18 : ℕ)) (index_lt_of_bounded_prefix _ xinj bound)

theorem OMA.solution : OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨i, _, hi⟩ := OMA.digitSumWindow 112 (by decide) (by decide)
  exact ⟨i, hi⟩
