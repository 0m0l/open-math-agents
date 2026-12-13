import OMAStatements.S_oeis_a001653
-- Adapted from #179909, following #17116 and #170187 (statement #11634).
-- Induct on the determinant against (1,5). Pulling the pair back replaces
-- y - 5x by 5y - 29x, the determinant against (5,29), a drop of 4(6x-y).
open OMA.S_oeis_a001653

theorem OMA.solution : type_of% @OMA.S_oeis_a001653.main := by
  intro x y p q
  constructor
  · intro e
    induction' h : (y - 5 * x).toNat using Nat.strongRecOn with k f generalizing x y
    by_cases t : 6 * x - y < x
    · have : 0 < 6 * x - y := by nlinarith
      obtain ⟨i, _, rfl⟩ := f _ (by omega) (6 * x - y) x this t (by linarith) rfl
      exact ⟨i + 1, rfl, by rw [a]; linarith⟩
    use 0
    simp [a]
    constructor <;> nlinarith
  · rintro ⟨n, rfl, rfl⟩
    clear p q
    induction n <;> simp_all [a]; linarith
