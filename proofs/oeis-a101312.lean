import OMAStatements.S_oeis_a101312

-- Adam M. Kalman's Gregorian calendar conjecture, statement #88252.
-- First disproof #88263, including the calendar periodicity below.
-- Over 400 years the two series have different totals, invariant under any shift.

namespace OMA.P_oeis_a101312

open OMA.S_oeis_a101312

theorem isLeap_add (y : ℕ) : isLeap (y + 400) = isLeap y := by
  have h4 : (y + 400) % 4 = y % 4 := by omega
  have h100 : (y + 400) % 100 = y % 100 := by omega
  have h400 : (y + 400) % 400 = y % 400 := by omega
  simp only [isLeap, h4, h100, h400]

theorem daysBeforeMonth_add (y m : ℕ) : daysBeforeMonth (y + 400) m = daysBeforeMonth y m := by
  simp only [daysBeforeMonth, monthLength, isLeap_add]

theorem weekday_add (y m d : ℕ) (hy : 1 ≤ y) : weekday (y + 400) m d = weekday y m d := by
  unfold weekday
  rw [daysBeforeMonth_add]
  unfold daysBeforeYear
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [show z + 1 + 400 - 1 = z + 400 by omega, show z + 1 - 1 = z by omega]
  generalize daysBeforeMonth (z + 1) m = c
  generalize d - 1 = e
  have h1 : (z + 400) / 4 = z / 4 + 100 := by omega
  have h2 : (z + 400) / 100 = z / 100 + 4 := by omega
  have h3 : (z + 400) / 400 = z / 400 + 1 := by omega
  have h4 : z / 100 ≤ z / 4 := Nat.div_le_div_left (by norm_num) (by norm_num)
  rw [h1, h2, h3]
  generalize z / 4 = u at h4 ⊢
  generalize z / 100 = v at h4 ⊢
  generalize z / 400 = t
  omega

theorem count_add (y d w : ℕ) (hy : 1 ≤ y) : count (y + 400) d w = count y d w := by
  unfold count
  congr 1
  apply List.filter_congr
  intro i _
  rw [weekday_add y (i + 1) d hy]

private def series (d w i : ℕ) := count (1901 + i) d w

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total f n + f n

private lemma slide (f : ℕ → ℕ) (n : ℕ) :
    total (fun i => f (i + 1)) n + f 0 = total f n + f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; omega

private lemma cycle (d w k : ℕ) :
    total (fun i => series d w (i + k)) 400 = total (series d w) 400 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := slide (fun i => series d w (i + k)) 400
    have hp : series d w (400 + k) = series d w k := by
      unfold series
      rw [show 1901 + (400 + k) = (1901 + k) + 400 by omega]
      apply count_add
      omega
    change total (fun i => series d w (i + 1 + k)) 400 + series d w (0 + k) =
      total (fun i => series d w (i + k)) 400 + series d w (400 + k) at h
    rw [Nat.zero_add, hp] at h
    have eqn (i : ℕ) : i + (k + 1) = i + 1 + k := by omega
    simpa only [eqn] using (Nat.add_right_cancel h).trans ih

private lemma unequal : total (series 13 4) 400 ≠ total (series 8 2) 400 := by
  decide +kernel

end OMA.P_oeis_a101312

open OMA.S_oeis_a101312 OMA.P_oeis_a101312 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101312.main) := by
  intro h
  obtain ⟨k, hk | hk⟩ := h 8 2 (by decide) (by decide) (by decide)
  · apply unequal
    rw [← cycle 8 2 k]
    congr 1
    funext i
    simpa [a, series, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (hk (i + 1) (by omega)).symm
  · apply unequal
    rw [← cycle 13 4 k]
    congr 1
    funext i
    simpa [a, series, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hk (i + 1) (by omega)
