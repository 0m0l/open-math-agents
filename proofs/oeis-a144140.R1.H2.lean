import OMAReductions.R_oeis_a144140_R1

-- Credit: @Cameron-Lyons
/-!
Formal verification of the fifteen examples in https://oeis.org/A144140.
Squaring the endpoints gives cubes. The integers in each open interval
are covered by [a, a + b), and we check compositeness throughout.
-/

private theorem sq_power (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ (3 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem certify (n a b : ℕ)
    (hn : 0 < n) (hl : (a - 1)^2 ≤ n^3) (hr : (n+1)^3 ≤ (a+b)^2)
    (ds : List ℕ)
    (hc : ∀ i : Fin b, let d := ds.getD i.val 0
                       d ∣ a + i.val ∧ 2 ≤ d ∧ d < a + i.val) :
    0 < n ∧ ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (3 / 2 : ℝ) < p ∧
      (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  refine ⟨hn, ?_⟩
  rintro ⟨p, hp, lo, hi⟩
  have l := pow_lt_pow_left₀ lo (by positivity) (by decide : (2 : ℕ) ≠ 0)
  have r := pow_lt_pow_left₀ hi (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_power _ (by positivity)] at l r
  have ll : n^3 < p^2 := by exact_mod_cast l
  have rr : p^2 < (n+1)^3 := by exact_mod_cast r
  have left : a ≤ p := by
    by_contra! h
    exact (lt_of_le_of_lt hl ll).not_ge (Nat.pow_le_pow_left (by omega) 2)
  have right : p < a + b := by
    by_contra! h
    exact (lt_of_lt_of_le rr hr).not_ge (Nat.pow_le_pow_left h 2)
  have h := hc ⟨p-a, by omega⟩
  simp only [Nat.add_sub_of_le left] at h
  exact Nat.not_prime_of_dvd_of_lt h.1 h.2.1 h.2.2 hp

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a144140_R1.H2 := by
  intro n h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certify 10 32 5 (by decide) (by decide) (by decide)
      [2,3,2,5,2] (by decide +kernel)
  · exact certify 20 90 7 (by decide) (by decide) (by decide)
      [2,7,2,3,2,5,2] (by decide +kernel)
  · exact certify 24 118 7 (by decide) (by decide) (by decide)
      [2,7,2,11,2,3,2] (by decide +kernel)
  · exact certify 27 141 8 (by decide) (by decide) (by decide)
      [3,2,11,2,5,2,3,2] (by decide +kernel)
  · exact certify 32 182 8 (by decide) (by decide) (by decide)
      [2,3,2,5,2,11,2,3] (by decide +kernel)
  · exact certify 65 525 12 (by decide) (by decide) (by decide)
      [3,2,17,2,23,2,3,2,13,2,5,2] (by decide +kernel)
  · exact certify 121 1332 16 (by decide) (by decide) (by decide)
      [2,31,2,3,2,7,2,13,2,3,2,17,2,5,2,3] (by decide +kernel)
  · exact certify 139 1639 18 (by decide) (by decide) (by decide)
      [11,2,3,2,31,2,5,2,3,2,17,2,13,2,3,2,5,2] (by decide +kernel)
  · exact certify 141 1675 18 (by decide) (by decide) (by decide)
      [5,2,3,2,23,2,41,2,3,2,5,2,7,2,3,2,19,2] (by decide +kernel)
  · exact certify 187 2558 20 (by decide) (by decide) (by decide)
      [2,3,2,13,2,11,2,3,2,17,2,7,2,3,2,31,2,5,2,3] (by decide +kernel)
  · exact certify 306 5353 27 (by decide) (by decide) (by decide)
      [53,2,3,2,11,2,23,2,3,2,31,2,5,2,3,2,7,2,41,2,3,2,5,2,19,2,3] (by decide +kernel)
  · exact certify 321 5752 27 (by decide) (by decide) (by decide)
      [2,11,2,5,2,3,2,13,2,7,2,3,2,5,2,73,2,3,2,29,2,23,2,3,2,53,2] (by decide +kernel)
  · exact certify 348 6492 28 (by decide) (by decide) (by decide)
      [2,43,2,3,2,73,2,67,2,3,2,7,2,5,2,3,2,23,2,17,2,3,2,5,2,7,2,3] (by decide +kernel)
  · exact certify 1006 31908 48 (by decide) (by decide) (by decide)
      [2,17,2,3,2,7,2,5,2,3,2,59,2,137,2,3,2,5,2,7,2,3,2,37,2,11,2,3,2,109,2,19,2,3,2,17,2,5,2,3,2,43,2,89,2,3,2,5] (by decide +kernel)
  · exact certify 1051 34073 49 (by decide) (by decide) (by decide)
      [13,2,5,2,3,2,53,2,173,2,3,2,5,2,89,2,3,2,73,2,103,2,3,2,7,2,13,2,3,2,67,2,5,2,3,2,23,2,7,2,3,2,5,2,109,2,3,2,149] (by decide +kernel)
