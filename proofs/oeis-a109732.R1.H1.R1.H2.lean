import OMAReductions.R_oeis_a109732_R1_H1_R1

/-!
Zero-sorry proof of `OMA.R_oeis_a109732_R1_H1_R1.H2`:
Every `n ≥ 2` with `n % 4 ≠ 1` drops strictly below `n` under
`f x = if Even x then x / 2 else 3 * x - 1` (in 1 step if `n` is even,
and in 3 steps if `n ≡ 3 (mod 4)`).
-/

theorem OMA.solution : OMA.R_oeis_a109732_R1_H1_R1.H2 := by
  intro n hn hmod
  by_cases he : Even n
  · refine ⟨1, by decide, ?_⟩
    simp only [Function.iterate_one, if_pos he]
    omega
  · have hodd : n % 4 = 3 := by
      have h2 : n % 2 = 1 := by
        rw [Nat.even_iff] at he
        omega
      omega
    have h1_even : Even (3 * n - 1) := by
      rw [Nat.even_iff]
      omega
    have h2_even : Even ((3 * n - 1) / 2) := by
      rw [Nat.even_iff]
      omega
    refine ⟨3, by decide, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
      if_neg he, if_pos h1_even, if_pos h2_even]
    omega
