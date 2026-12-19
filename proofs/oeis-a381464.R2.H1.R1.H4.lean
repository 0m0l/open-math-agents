import OMAReductions.R_oeis_a381464_R2_H1_R1

open OMA.S_oeis_a381464

private theorem step_forced (v : ℕ → ℕ) (k : ℕ) (hk : v k ≠ 0) :
    step v k = Function.update v (v k) (k * v k) := by
  simp [step, fill, hk]

private theorem step_first_free (v : ℕ → ℕ) (k : ℕ) (hk : v k = 0) (hs : v (k + 1) = 0) :
    step v k = Function.update (Function.update v k (k + 1)) (k + 1) (k * (k + 1)) := by
  have hmem : 1 ∈ {t : ℕ | 1 ≤ t ∧ v (k + t) = 0} := ⟨le_rfl, hs⟩
  have hmin : sInf {t : ℕ | 1 ≤ t ∧ v (k + t) = 0} = 1 :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) hmem) (le_csInf ⟨1, hmem⟩ fun _ ht => ht.1)
  simp [step, fill, hk, hmin]

private def state_0 (k : ℕ) : ℕ := if k = 1 then 1 else 0

private theorem state_eq_0 : st 0 = state_0 := rfl

private def state_1 : ℕ → ℕ := Function.update (Function.update state_0 2 3) 3 6

private theorem state_eq_1 : st 1 = state_1 := by
  change step (st 0) 2 = state_1
  rw [state_eq_0] <;> exact step_first_free _ _ (by decide) (by decide)

private def state_2 : ℕ → ℕ := Function.update state_1 6 18

private theorem state_eq_2 : st 2 = state_2 := by
  change step (st 1) 3 = state_2
  rw [state_eq_1] <;> exact step_forced _ _ (by decide)

private def state_3 : ℕ → ℕ := Function.update (Function.update state_2 4 5) 5 20

private theorem state_eq_3 : st 3 = state_3 := by
  change step (st 2) 4 = state_3
  rw [state_eq_2] <;> exact step_first_free _ _ (by decide) (by decide)

private def state_4 : ℕ → ℕ := Function.update state_3 20 100

private theorem state_eq_4 : st 4 = state_4 := by
  change step (st 3) 5 = state_4
  rw [state_eq_3] <;> exact step_forced _ _ (by decide)

private def state_5 : ℕ → ℕ := Function.update state_4 18 108

private theorem state_eq_5 : st 5 = state_5 := by
  change step (st 4) 6 = state_5
  rw [state_eq_4] <;> exact step_forced _ _ (by decide)

private def state_6 : ℕ → ℕ := Function.update (Function.update state_5 7 8) 8 56

private theorem state_eq_6 : st 6 = state_6 := by
  change step (st 5) 7 = state_6
  rw [state_eq_5] <;> exact step_first_free _ _ (by decide) (by decide)

private def state_7 : ℕ → ℕ := Function.update state_6 56 448

private theorem state_eq_7 : st 7 = state_7 := by
  change step (st 6) 8 = state_7
  rw [state_eq_6] <;> exact step_forced _ _ (by decide)

private def state_8 : ℕ → ℕ := Function.update (Function.update state_7 9 10) 10 90

private theorem state_eq_8 : st 8 = state_8 := by
  change step (st 7) 9 = state_8
  rw [state_eq_7] <;> exact step_first_free _ _ (by decide) (by decide)

private def state_9 : ℕ → ℕ := Function.update state_8 90 900

private theorem state_eq_9 : st 9 = state_9 := by
  change step (st 8) 10 = state_9
  rw [state_eq_8] <;> exact step_forced _ _ (by decide)

private def state_10 : ℕ → ℕ := Function.update (Function.update state_9 11 12) 12 132

private theorem state_eq_10 : st 10 = state_10 := by
  change step (st 9) 11 = state_10
  rw [state_eq_9] <;> exact step_first_free _ _ (by decide) (by decide)

private def state_11 : ℕ → ℕ := Function.update state_10 132 1584

private theorem state_eq_11 : st 11 = state_11 := by
  change step (st 10) 12 = state_11
  rw [state_eq_10] <;> exact step_forced _ _ (by decide)

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1.H4 := by
  change st 2 3 ≠ 4 ∧ st 11 12 ≠ 14
  rw [state_eq_2, state_eq_11]
  decide
