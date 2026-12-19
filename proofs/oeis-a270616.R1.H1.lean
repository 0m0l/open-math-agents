import OMAReductions.R_oeis_a270616_R1

-- Step H1 of reduction oeis-a270616.R1 (reductions/oeis-a270616.R1.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a270616
open OMA.R_oeis_a270616_R1

private lemma verify_rep (n x k g : ℕ) (z : ℤ)
    (hx : 0 < x) (hg : (g : ℤ) = z * (3 * z - 1) / 2)
    (hsum : x ^ 2 + (k * (k + 1) / 2) ^ 2 + g = n) :
    ((x ^ 2, (k * (k + 1) / 2) ^ 2, g) : ℕ × ℕ × ℕ) ∈
      {t | P n t.1 t.2.1 t.2.2} :=
  ⟨⟨x, hx, rfl⟩, ⟨k, rfl⟩, ⟨z, hg⟩, hsum⟩

private lemma one_case (n x k g : ℕ) (z : ℤ)
    (hx : 0 < x) (hg : (g : ℤ) = z * (3 * z - 1) / 2)
    (hsum : x ^ 2 + (k * (k + 1) / 2) ^ 2 + g = n)
    (hn : n ∈ ({1, 8, 29, 34, 5949, 10913} : Finset ℕ)) :
    0 < a n ∧ (n ∉ ({1, 8, 29, 34, 5949, 10913} : Finset ℕ) → 1 < a n) :=
  ⟨(Set.ncard_pos (repSet_finite n)).mpr ⟨_, verify_rep n x k g z hx hg hsum⟩,
    fun h => (h hn).elim⟩

private lemma two_cases (n : ℕ) {u v : ℕ × ℕ × ℕ}
    (hu : u ∈ {t | P n t.1 t.2.1 t.2.2}) (hv : v ∈ {t | P n t.1 t.2.1 t.2.2})
    (hne : u ≠ v) :
    0 < a n ∧ (n ∉ ({1, 8, 29, 34, 5949, 10913} : Finset ℕ) → 1 < a n) := by
  have htwo : 1 < a n := (Set.one_lt_ncard (repSet_finite n)).mpr ⟨u, hu, v, hv, hne⟩
  exact ⟨by omega, fun _ => htwo⟩

theorem OMA.solution : OMA.R_oeis_a270616_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply one_case 1 1 0 0 0 <;> norm_num
  · apply two_cases 2 (verify_rep 2 1 0 1 1 _ _ _) (verify_rep 2 1 1 0 0 _ _ _) <;> norm_num
  · apply two_cases 3 (verify_rep 3 1 0 2 (-1) _ _ _) (verify_rep 3 1 1 1 1 _ _ _) <;> norm_num
  · apply two_cases 5 (verify_rep 5 2 0 1 1 _ _ _) (verify_rep 5 2 1 0 0 _ _ _) <;> norm_num
  · apply two_cases 6 (verify_rep 6 2 0 2 (-1) _ _ _) (verify_rep 6 1 0 5 2 _ _ _) <;> norm_num
  · apply two_cases 7 (verify_rep 7 2 1 2 (-1) _ _ _) (verify_rep 7 1 1 5 2 _ _ _) <;> norm_num
  · apply one_case 8 1 0 7 (-2) <;> norm_num
  · apply two_cases 16 (verify_rep 16 1 0 15 (-3) _ _ _) (verify_rep 16 3 0 7 (-2) _ _ _) <;> norm_num
  · apply two_cases 21 (verify_rep 21 4 0 5 2 _ _ _) (verify_rep 21 3 0 12 3 _ _ _) <;> norm_num
  · apply one_case 29 4 1 12 3 <;> norm_num
  · apply one_case 34 5 2 0 0 <;> norm_num
  · apply two_cases 35 (verify_rep 35 3 0 26 (-4) _ _ _) (verify_rep 35 5 2 1 1 _ _ _) <;> norm_num
  · apply two_cases 81 (verify_rep 81 2 0 77 (-7) _ _ _) (verify_rep 81 9 0 0 0 _ _ _) <;> norm_num
  · apply two_cases 146 (verify_rep 146 12 0 2 (-1) _ _ _) (verify_rep 146 1 0 145 10 _ _ _) <;> norm_num
  · apply two_cases 293 (verify_rep 293 16 3 1 1 _ _ _) (verify_rep 293 9 3 176 11 _ _ _) <;> norm_num
  · apply two_cases 354 (verify_rep 354 3 0 345 (-15) _ _ _) (verify_rep 354 12 0 210 12 _ _ _) <;> norm_num
  · apply two_cases 393 (verify_rep 393 1 0 392 (-16) _ _ _) (verify_rep 393 4 1 376 16 _ _ _) <;> norm_num
  · apply two_cases 973 (verify_rep 973 31 0 12 3 _ _ _) (verify_rep 973 21 0 532 19 _ _ _) <;> norm_num
  · apply two_cases 1238 (verify_rep 1238 19 1 876 (-24) _ _ _) (verify_rep 1238 35 1 12 3 _ _ _) <;> norm_num
  · apply two_cases 4128 (verify_rep 4128 44 6 1751 (-34) _ _ _) (verify_rep 4128 56 6 551 (-19) _ _ _) <;> norm_num
  · apply two_cases 5606 (verify_rep 5606 59 9 100 (-8) _ _ _) (verify_rep 5606 2 9 3577 49 _ _ _) <;> norm_num
  · apply one_case 5949 47 10 715 22 <;> norm_num
  · apply one_case 10913 23 2 10375 (-83) <;> norm_num
