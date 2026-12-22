import OMAReductions.R_oeis_a356026_R1

/-!
At index `2^(k+3) - 3`, the left-first array follows the right branches until
it reaches the unchanged tail. The right-first array takes a left branch first
and then stays within the interleaved part for at least one additional row.
-/
namespace ExpulsionComparison
open OMA.S_oeis_a356026

theorem row_tail (s : Bool) (m i : ℕ) (hi : 2 * m ≤ i + 2) :
    row s m i = i + m + 1 := by
  induction m generalizing i with
  | zero => simp [row]
  | succ m ih =>
    rw [row, if_neg (show ¬ i < 2 * m by omega), ih (i + 1) (by omega)]
    omega

theorem four_le_power (k : ℕ) : 4 ≤ (2 : ℕ) ^ (k + 2) := by
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ k + 2)

theorem leftFirstRightPath (k r : ℕ) (hr : 0 < r)
    (hi : (2 : ℕ) ^ (k + 2) ≤ 2 * (r + k) + 3) :
    row true (r + k) (2 * (r + k) + 3 - 2 ^ (k + 2)) = 3 * r := by
  induction k with
  | zero =>
    simp only [Nat.add_zero] at hi ⊢
    norm_num at hi ⊢
    rw [row_tail true r (2 * r + 3 - 4) (by omega)]
    omega
  | succ k ih =>
    have hpow : (2 : ℕ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    have hlow := four_le_power k
    rw [hpow] at hi ⊢
    let i := 2 * (r + (k + 1)) + 3 - 2 * 2 ^ (k + 2)
    change row true (r + (k + 1)) i = 3 * r
    have hinterior : i < 2 * (r + k) := by dsimp [i]; omega
    have hodd : i % 2 = 1 := by dsimp [i]; omega
    rw [show r + (k + 1) = r + k + 1 by omega, row, if_pos hinterior,
      if_neg (show ¬ (i % 2 = 0 ↔ (true : Bool) = true) by simp [hodd])]
    rw [show r + k + 1 + i / 2 = 2 * (r + k) + 3 - 2 ^ (k + 2) by
      dsimp [i]
      omega]
    exact ih (by omega)

theorem leftFirstOnDiagonal (k : ℕ) :
    b (2 ^ (k + 3) - 3) = 3 * (2 ^ (k + 3) - 3 - (k + 1)) := by
  let n := (2 : ℕ) ^ (k + 3) - 3
  let r := n - (k + 1)
  have hhalf : k + 2 < (2 : ℕ) ^ (k + 2) := Nat.lt_two_pow_self
  have hpow : (2 : ℕ) ^ (k + 3) = (2 : ℕ) ^ (k + 2) * 2 := by
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
  have hp : k + 4 < (2 : ℕ) ^ (k + 3) := by
    rw [hpow]
    omega
  have hr : 0 < r := by dsimp [r, n]; omega
  have hsum : r + (k + 1) = n := by dsimp [r, n]; omega
  have hpos : 2 * (r + (k + 1)) + 3 - 2 ^ ((k + 1) + 2) = n := by
    rw [hsum, show k + 1 + 2 = k + 3 by omega]
    dsimp [n]
    omega
  have bound : (2 : ℕ) ^ ((k + 1) + 2) ≤ 2 * (r + (k + 1)) + 3 := by
    rw [hsum, show k + 1 + 2 = k + 3 by omega]
    dsimp [n]
    omega
  have h := leftFirstRightPath (k + 1) r hr bound
  rw [hpos, hsum] at h
  exact h
end ExpulsionComparison
namespace OMA.A356026Dyadic
open OMA.S_oeis_a356026
private theorem rowBound (s : Bool) (m i : ℕ) (hi : i ≤ 2 * m) :
    row s m i ≤ 3 * m + 1 := by
  induction m generalizing i with
  | zero => simp [row, show i = 0 by omega]
  | succ m ih =>
    rw [row]
    split
    · split
      · exact (ih _ (by omega)).trans (by omega)
      · exact (ih _ (by omega)).trans (by omega)
    · rw [ExpulsionComparison.row_tail _ _ _ (by omega)]
      omega

-- `2 * m - i` is the distance to the end of the interleaved part, up to two cells.
-- As long as that distance is large enough, at most half of it (plus two) is lost per step.
private theorem interiorBound (k m i : ℕ) (hm : k + 1 ≤ m)
    (hi : i + 8 * 2 ^ k ≤ 2 * m + 4) :
    row false m i ≤ 3 * (m - k - 1) + 1 := by
  induction k generalizing m i with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [pow_zero, mul_one] at hi
      rw [row, if_pos (by omega)]
      split
      · simpa using rowBound false m (m - 1 - i / 2) (by omega)
      · simpa using rowBound false m (m + 1 + i / 2) (by omega)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ] at hi
      have hpow : 0 < (2 : ℕ) ^ k := by positivity
      rw [row, if_pos (by omega)]
      split
      · simpa only [Nat.succ_sub_succ_eq_sub] using
          ih m (m - 1 - i / 2) (by omega) (by omega)
      · simpa only [Nat.succ_sub_succ_eq_sub] using
          ih m (m + 1 + i / 2) (by omega) (by omega)

private theorem rightFirstFirstStep (m : ℕ) (hodd : (m + 1) % 2 = 1) (hm : 2 ≤ m) :
    row false (m + 1) (m + 1) = row false m (m - 1 - (m + 1) / 2) := by
  rw [row, if_pos (by omega)]
  simp [hodd]

theorem rightFirstOnDiagonal (k : ℕ) :
    a (2 ^ (k + 3) - 3) ≤ 3 * (2 ^ (k + 3) - 3 - k - 2) + 1 := by
  let t : ℕ := 2 ^ k
  have hp : 2 ^ (k + 3) = 8 * t := by
    simp only [t, pow_add]
    ring
  rw [hp]
  let n := 8 * t - 3
  let m := n - 1
  have ht : k + 1 ≤ t := Nat.lt_two_pow_self
  have hm : m + 1 = n := by dsimp [m, n]; omega
  change row false n n ≤ 3 * (n - k - 2) + 1
  calc
    row false n n = row false (m + 1) (m + 1) := by rw [hm]
    _ = row false m (m - 1 - (m + 1) / 2) := by
      apply rightFirstFirstStep <;> dsimp [m, n] <;> omega
    _ ≤ 3 * (n - k - 2) + 1 := by
      have h := interiorBound k m (m - 1 - (m + 1) / 2)
        (by dsimp [m, n]; omega) (by change _ + 8 * t ≤ _; dsimp [m, n]; omega)
      convert h using 1 <;> omega

end OMA.A356026Dyadic

open OMA.S_oeis_a356026 in
theorem OMA.solution : OMA.R_oeis_a356026_R1.H2 := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  refine ⟨2 ^ (k + 3) - 3, ?_, ?_⟩
  · change a (2 ^ (k + 3) - 3) < b (2 ^ (k + 3) - 3)
    have ha := OMA.A356026Dyadic.rightFirstOnDiagonal k
    rw [ExpulsionComparison.leftFirstOnDiagonal]
    have ht : k + 1 ≤ (2 : ℕ) ^ k := Nat.lt_two_pow_self
    have hk : k + 5 ≤ (2 : ℕ) ^ (k + 3) := by
      rw [pow_add]
      norm_num
      omega
    omega
  · have hp : k + 4 ≤ (2 : ℕ) ^ (k + 3) := Nat.lt_two_pow_self
    omega
