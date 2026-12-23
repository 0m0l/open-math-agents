import OMAReductions.R_oeis_a275115_R1

-- Credit: @qwe75983

/-!
# The eleven nonsquare differences in A275115

Every witness has y = 2. For a smaller represented prime, x must be
below 88 and y below 3. Check this small rectangle in the kernel.
-/

open OMA.S_oeis_a275115

namespace A275115

private def box (n p : ℕ) : Bool :=
  (List.range 88).all fun i => (List.range 3).all fun j =>
    let m := i ^ 2 + n * j ^ 2
    decide (i = 0 ∨ j = 0 ∨ p ≤ m) || (List.range 88).any fun d =>
      decide (1 < d ∧ d < m ∧ m % d = 0)

private theorem witness (d n x r : ℕ)
    (hp : (n + d).Prime) (data : 1 ≤ n ∧ 0 < x ∧ n + d = x ^ 2 + n * 2 ^ 2 ∧
      n + d ≤ 88 ^ 2 ∧ n + d ≤ n * 3 ^ 2 ∧ r ^ 2 < d ∧ d < (r + 1) ^ 2)
    (tested : box n (n + d) = true) :
    ∃ m p : ℕ, 1 ≤ m ∧ IsLeast (S m) p ∧ d = p - m ∧ ¬ IsSquare d := by
  obtain ⟨hn, hx, eq, bigX, bigY, lo, hi⟩ := data
  refine ⟨n, n + d, hn, ⟨⟨hp, x, 2, hx, by decide, eq⟩, ?_⟩, by omega, ?_⟩
  · rintro p ⟨prime, i, j, pi, pj, rfl⟩
    by_cases h : 88 ≤ i
    · exact bigX.trans ((Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _))
    by_cases k : 3 ≤ j
    · exact bigY.trans ((Nat.mul_le_mul_left n (Nat.pow_le_pow_left k 2)).trans
        (Nat.le_add_left _ _))
    unfold box at tested
    have row := List.all_eq_true.mp tested i (List.mem_range.mpr (by omega))
    have cell := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp cell with h | h
    · have := of_decide_eq_true h
      omega
    · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
      obtain ⟨l, r, eq⟩ := of_decide_eq_true hd
      have := prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero eq)
      omega
  · rintro ⟨u, hu⟩
    rw [← sq] at hu
    rw [hu] at lo hi
    rcases le_or_gt u r with h | h
    · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) lo
    · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hi

end A275115

theorem OMA.solution : OMA.R_oeis_a275115_R1.H2 := by
  intro d hd
  simp only [known, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A275115.witness 24 5 3 4 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 132 41 3 11 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 258 59 9 16 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 1032 341 3 32 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 1167 314 15 34 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 1518 479 9 38 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 2103 626 15 45 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 2472 749 15 49 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 2652 881 3 51 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 2706 755 21 52 (by norm_num) (by decide) (by decide +kernel)
  · exact A275115.witness 5793 1784 21 76 (by norm_num) (by decide) (by decide +kernel)
