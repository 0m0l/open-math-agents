import OMAStatements.S_mo_271626
import Mathlib

/-!
The statement is false. Let `y : ℕ → ℝ` be defined by `y 0 = 0`, `y 1 = 1`,
`y (2k+2) = y k`, `y (2k+3) = y (k/2)`; it takes values in `[0,1]`. Put
`x n = y (n/4)` for odd `n` and `x n = 1 - y ((n-1)/4)` for even `n`. Then all pair sums
are `1`, `x 1 = x 3 = y 0 = 0`, `x 7 = y 1 = 1`, and the two families of rows reduce to
`y k = y (2k+2)` and `y (k/2) = y (2k+3)`. So `x` is feasible with `x 3 = 0 < 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro hmain
  let g : ∀ n : ℕ, (∀ m, m < n → ℝ) → ℝ := fun n ih =>
    if hn : n < 2 then (n : ℝ) else
      if n % 2 = 0 then ih ((n - 2) / 2) (by omega) else ih ((n - 2) / 4) (by omega)
  let y : ℕ → ℝ := fun n => Nat.strongRec (motive := fun _ => ℝ) g n
  have hy : ∀ n, y n = g n (fun m _ => y m) := fun n =>
    Nat.strongRec_eq (motive := fun _ => ℝ) g n
  have y0 : y 0 = 0 := by
    rw [hy]
    simp only [g]
    rw [dif_pos (show 0 < 2 by norm_num)]
    norm_num
  have y1 : y 1 = 1 := by
    rw [hy]
    simp only [g]
    rw [dif_pos (show 1 < 2 by norm_num)]
    norm_num
  have y2 : ∀ k, y (2 * k + 2) = y k := by
    intro k
    rw [hy]
    simp only [g]
    rw [dif_neg (show ¬ (2 * k + 2 < 2) by omega), if_pos (show (2 * k + 2) % 2 = 0 by omega),
      show (2 * k + 2 - 2) / 2 = k by omega]
  have y3 : ∀ k, y (2 * k + 3) = y (k / 2) := by
    intro k
    rw [hy]
    simp only [g]
    rw [dif_neg (show ¬ (2 * k + 3 < 2) by omega),
      if_neg (show ¬ ((2 * k + 3) % 2 = 0) by omega),
      show (2 * k + 3 - 2) / 4 = k / 2 by omega]
  have hb : ∀ n, 0 ≤ y n ∧ y n ≤ 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    rw [hy]
    simp only [g]
    split_ifs with h1 h2
    · interval_cases n <;> norm_num
    · exact ih _ (by omega)
    · exact ih _ (by omega)
  let x : ℕ → ℝ := fun n => if n % 2 = 1 then y (n / 4) else 1 - y ((n - 1) / 4)
  have hxo : ∀ n, n % 2 = 1 → x n = y (n / 4) := by
    intro n h
    simp only [x]
    rw [if_pos h]
  have hxe : ∀ n, n % 2 = 0 → x n = 1 - y ((n - 1) / 4) := by
    intro n h
    simp only [x]
    rw [if_neg (show ¬ (n % 2 = 1) by omega)]
  have hx01 : ∀ n, 0 ≤ x n := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [hxe n h]
      exact sub_nonneg.2 (hb _).2
    · rw [hxo n h]
      exact (hb _).1
  have hx : OMA.S_mo_271626.Feasible x := by
    unfold OMA.S_mo_271626.Feasible
    refine ⟨fun n => hx01 (n + 1), ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [hxo (2 * k + 1) (by omega), hxe (2 * k + 2) (by omega),
        show (2 * k + 2 - 1) / 4 = (2 * k + 1) / 4 by omega]
      ring
    · simp only [x]
      norm_num
    · simp only [x]
      norm_num [y1]
    · intro k
      rw [hxo (4 * k + 3) (by omega), hxo (4 * k + 5) (by omega), hxo (4 * k + 7) (by omega),
        hxo (8 * k + 11) (by omega), show (4 * k + 3) / 4 = k by omega,
        show (4 * k + 5) / 4 = k + 1 by omega, show (4 * k + 7) / 4 = k + 1 by omega,
        show (8 * k + 11) / 4 = 2 * k + 2 by omega, y2 k]
      ring
    · intro k
      rw [hxo (2 * k + 1) (by omega), hxo (4 * k + 5) (by omega), hxo (4 * k + 7) (by omega),
        hxo (8 * k + 15) (by omega), show (2 * k + 1) / 4 = k / 2 by omega,
        show (4 * k + 5) / 4 = k + 1 by omega, show (4 * k + 7) / 4 = k + 1 by omega,
        show (8 * k + 15) / 4 = 2 * k + 3 by omega, y3 k]
      ring
  have h3 := hmain x hx
  rw [hxo 3 (by norm_num)] at h3
  norm_num [y0] at h3
