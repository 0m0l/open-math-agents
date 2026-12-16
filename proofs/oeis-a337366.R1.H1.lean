import OMAReductions.R_oeis_a337366_R1

-- OEIS A337366, reduction R1.H1: for n ≤ 48, n ≠ 1, the product cp n of the
-- first n composite numbers is a sum of three nonnegative cubes.
-- Credit: @jeonbik
--
-- Explicit certificate: witnesses (x, y, z) for each n were computed offline
-- (cube-free kernel of cp n, scaled by a cube factor until a representation
-- appeared) and are verified here case by case. The values of the nth
-- composite are pinned down by Nat.nth_count with decidable counts.

theorem OMA.solution : OMA.R_oeis_a337366_R1.H1 := by
  intro n hn hn1
  have hnth0 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 0 = 4 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 4 = 0 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 4) (by decide)
    rw [hc] at h
    exact h
  have hnth1 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 1 = 6 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 6 = 1 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 6) (by decide)
    rw [hc] at h
    exact h
  have hnth2 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 2 = 8 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 8 = 2 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 8) (by decide)
    rw [hc] at h
    exact h
  have hnth3 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 3 = 9 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 9 = 3 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 9) (by decide)
    rw [hc] at h
    exact h
  have hnth4 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 4 = 10 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 10 = 4 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 10) (by decide)
    rw [hc] at h
    exact h
  have hnth5 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 5 = 12 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 12 = 5 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 12) (by decide)
    rw [hc] at h
    exact h
  have hnth6 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 6 = 14 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 14 = 6 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 14) (by decide)
    rw [hc] at h
    exact h
  have hnth7 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 7 = 15 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 15 = 7 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 15) (by decide)
    rw [hc] at h
    exact h
  have hnth8 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 8 = 16 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 16 = 8 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 16) (by decide)
    rw [hc] at h
    exact h
  have hnth9 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 9 = 18 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 18 = 9 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 18) (by decide)
    rw [hc] at h
    exact h
  have hnth10 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 10 = 20 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 20 = 10 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 20) (by decide)
    rw [hc] at h
    exact h
  have hnth11 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 11 = 21 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 21 = 11 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 21) (by decide)
    rw [hc] at h
    exact h
  have hnth12 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 12 = 22 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 22 = 12 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 22) (by decide)
    rw [hc] at h
    exact h
  have hnth13 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 13 = 24 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 24 = 13 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 24) (by decide)
    rw [hc] at h
    exact h
  have hnth14 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 14 = 25 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 25 = 14 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 25) (by decide)
    rw [hc] at h
    exact h
  have hnth15 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 15 = 26 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 26 = 15 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 26) (by decide)
    rw [hc] at h
    exact h
  have hnth16 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 16 = 27 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 27 = 16 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 27) (by decide)
    rw [hc] at h
    exact h
  have hnth17 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 17 = 28 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 28 = 17 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 28) (by decide)
    rw [hc] at h
    exact h
  have hnth18 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 18 = 30 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 30 = 18 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 30) (by decide)
    rw [hc] at h
    exact h
  have hnth19 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 19 = 32 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 32 = 19 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 32) (by decide)
    rw [hc] at h
    exact h
  have hnth20 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 20 = 33 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 33 = 20 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 33) (by decide)
    rw [hc] at h
    exact h
  have hnth21 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 21 = 34 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 34 = 21 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 34) (by decide)
    rw [hc] at h
    exact h
  have hnth22 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 22 = 35 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 35 = 22 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 35) (by decide)
    rw [hc] at h
    exact h
  have hnth23 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 23 = 36 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 36 = 23 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 36) (by decide)
    rw [hc] at h
    exact h
  have hnth24 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 24 = 38 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 38 = 24 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 38) (by decide)
    rw [hc] at h
    exact h
  have hnth25 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 25 = 39 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 39 = 25 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 39) (by decide)
    rw [hc] at h
    exact h
  have hnth26 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 26 = 40 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 40 = 26 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 40) (by decide)
    rw [hc] at h
    exact h
  have hnth27 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 27 = 42 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 42 = 27 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 42) (by decide)
    rw [hc] at h
    exact h
  have hnth28 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 28 = 44 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 44 = 28 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 44) (by decide)
    rw [hc] at h
    exact h
  have hnth29 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 29 = 45 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 45 = 29 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 45) (by decide)
    rw [hc] at h
    exact h
  have hnth30 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 30 = 46 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 46 = 30 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 46) (by decide)
    rw [hc] at h
    exact h
  have hnth31 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 31 = 48 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 48 = 31 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 48) (by decide)
    rw [hc] at h
    exact h
  have hnth32 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 32 = 49 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 49 = 32 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 49) (by decide)
    rw [hc] at h
    exact h
  have hnth33 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 33 = 50 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 50 = 33 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 50) (by decide)
    rw [hc] at h
    exact h
  have hnth34 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 34 = 51 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 51 = 34 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 51) (by decide)
    rw [hc] at h
    exact h
  have hnth35 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 35 = 52 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 52 = 35 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 52) (by decide)
    rw [hc] at h
    exact h
  have hnth36 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 36 = 54 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 54 = 36 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 54) (by decide)
    rw [hc] at h
    exact h
  have hnth37 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 37 = 55 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 55 = 37 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 55) (by decide)
    rw [hc] at h
    exact h
  have hnth38 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 38 = 56 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 56 = 38 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 56) (by decide)
    rw [hc] at h
    exact h
  have hnth39 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 39 = 57 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 57 = 39 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 57) (by decide)
    rw [hc] at h
    exact h
  have hnth40 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 40 = 58 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 58 = 40 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 58) (by decide)
    rw [hc] at h
    exact h
  have hnth41 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 41 = 60 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 60 = 41 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 60) (by decide)
    rw [hc] at h
    exact h
  have hnth42 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 42 = 62 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 62 = 42 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 62) (by decide)
    rw [hc] at h
    exact h
  have hnth43 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 43 = 63 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 63 = 43 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 63) (by decide)
    rw [hc] at h
    exact h
  have hnth44 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 44 = 64 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 64 = 44 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 64) (by decide)
    rw [hc] at h
    exact h
  have hnth45 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 45 = 65 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 65 = 45 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 65) (by decide)
    rw [hc] at h
    exact h
  have hnth46 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 46 = 66 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 66 = 46 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 66) (by decide)
    rw [hc] at h
    exact h
  have hnth47 : Nat.nth (fun m => 1 < m ∧ ¬ m.Prime) 47 = 68 := by
    have hc : Nat.count (fun m => 1 < m ∧ ¬ m.Prime) 68 = 47 := by decide
    have h := Nat.nth_count (p := fun m => 1 < m ∧ ¬ m.Prime) (n := 68) (by decide)
    rw [hc] at h
    exact h
  interval_cases n
  · refine ⟨1, 0, 0, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_zero]
    norm_num
  · exact absurd rfl hn1
  · refine ⟨2, 2, 2, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1]
    norm_num
  · refine ⟨4, 4, 4, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2]
    norm_num
  · refine ⟨12, 0, 0, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3]
    norm_num
  · refine ⟨24, 12, 12, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4]
    norm_num
  · refine ⟨48, 40, 32, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5]
    norm_num
  · refine ⟨112, 104, 72, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6]
    norm_num
  · refine ⟨279, 273, 114, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7]
    norm_num
  · refine ⟨864, 336, 240, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8]
    norm_num
  · refine ⟨2016, 1584, 720, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9]
    norm_num
  · refine ⟨6300, 900, 360, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10]
    norm_num
  · refine ⟨15840, 8880, 8400, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11]
    norm_num
  · refine ⟨40320, 36720, 9360, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12]
    norm_num
  · refine ⟨138240, 51840, 0, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13]
    norm_num
  · refine ⟨384480, 218400, 131520, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14]
    norm_num
  · refine ⟨974820, 958680, 66300, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15]
    norm_num
  · refine ⟨2924460, 2876040, 198900, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16]
    norm_num
  · refine ⟨10368000, 6289920, 1486080, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17]
    norm_num
  · refine ⟨29706880, 22991360, 13802880, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18]
    norm_num
  · refine ⟨101606400, 62899200, 24192000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19]
    norm_num
  · refine ⟨350179200, 70761600, 3628800, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20]
    norm_num
  · refine ⟨1037836800, 703987200, 174182400, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21]
    norm_num
  · refine ⟨3657830400, 1094446080, 1082833920, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22]
    norm_num
  · refine ⟨11786342400, 6009292800, 754790400, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23]
    norm_num
  · refine ⟨34626009600, 28602201600, 17723059200, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24]
    norm_num
  · refine ⟨121622860800, 89137843200, 62270208000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25]
    norm_num
  · refine ⟨453570969600, 236017152000, 151712870400, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26]
    norm_num
  · refine ⟨1340388311040, 1287899688960, 418908672000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27]
    norm_num
  · refine ⟨5599391846400, 2515716403200, 2270741299200, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28]
    norm_num
  · refine ⟨17016749568000, 13374595584000, 12217153536000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29]
    norm_num
  · refine ⟨73354305024000, 23815959552000, 23135777280000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30]
    norm_num
  · refine ⟨229077725184000, 199264665600000, 63458131968000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31]
    norm_num
  · refine ⟨753220435968000, 675967057920000, 632512032768000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32]
    norm_num
  · refine ⟨2939651979264000, 2843487618048000, 1022400175104000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33]
    norm_num
  · refine ⟨10941613208064000, 10212400332288000, 5284748012544000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34]
    norm_num
  · refine ⟨48289799061504000, 25860568301568000, 10838005161984000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35]
    norm_num
  · refine ⟨191900481206353920, 25343356935536640, 6583146610360320, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36]
    norm_num
  · refine ⟨723326999915520000, 182420574336000000, 171828411955200000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37]
    norm_num
  · refine ⟨2662948082995200000, 1281573187614720000, 939171731097600000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38]
    norm_num
  · refine ⟨9016048618536960000, 7986961197895680000, 1051684033720320000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39]
    norm_num
  · refine ⟨36113153802485760000, 29191057995939840000, 5377993912811520000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40]
    norm_num
  · refine ⟨162929112504238080000, 13392259351511040000, 4993851490467840000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40, hnth41]
    norm_num
  · refine ⟨630332521839820800000, 260004162291793920000, 66403913634938880000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40, hnth41, hnth42]
    norm_num
  · refine ⟨2426266136135761920000, 1224063049814212608000, 923180108021563392000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40, hnth41, hnth42, hnth43]
    norm_num
  · refine ⟨9705064544543047680000, 4896252199256850432000, 3692720432086253568000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40, hnth41, hnth42, hnth43, hnth44]
    norm_num
  · refine ⟨40374814771557826560000, 16006175294859509760000, 7384301994873323520000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40, hnth41, hnth42, hnth43, hnth44, hnth45]
    norm_num
  · refine ⟨165671316952240619520000, 44970152393763717120000, 14357345631708119040000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40, hnth41, hnth42, hnth43, hnth44, hnth45, hnth46]
    norm_num
  · refine ⟨614866044051741081600000, 379503518451457720320000, 305384006345089351680000, ?_⟩
    unfold OMA.S_oeis_a337366.cp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4, hnth5, hnth6, hnth7, hnth8, hnth9, hnth10, hnth11, hnth12, hnth13, hnth14, hnth15, hnth16, hnth17, hnth18, hnth19, hnth20, hnth21, hnth22, hnth23, hnth24, hnth25, hnth26, hnth27, hnth28, hnth29, hnth30, hnth31, hnth32, hnth33, hnth34, hnth35, hnth36, hnth37, hnth38, hnth39, hnth40, hnth41, hnth42, hnth43, hnth44, hnth45, hnth46, hnth47]
    norm_num
