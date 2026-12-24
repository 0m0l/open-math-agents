import OMAReductions.R_oeis_a275083_R1_H1_R1

-- Step oeis-a275083.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a275083.R1.H1.R1
-- Credit: @Whiteoak789

open OMA.S_oeis_a275083

theorem OMA.solution : OMA.R_oeis_a275083_R1_H1_R1.H1 := by
  intro n hn hrep
  obtain ⟨x, y, z, h⟩ := hrep
  have hx : x < 37 := by
    by_contra hc
    push Not at hc
    have h1 : 37 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hc 3
    have h2 : n ≤ 47984 := by
      simp only [known, Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    omega
  have key : ∀ n ∈ known, ∀ x < 37, x ^ 3 ≤ n → ¬ ∃ y z : ℕ, n - x ^ 3 = y ^ 2 + z ^ 2 := by
    decide +kernel
  have hle : x ^ 3 ≤ n := by omega
  exact key n hn x hx hle ⟨y, z, by omega⟩
