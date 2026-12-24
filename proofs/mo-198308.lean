import OMAStatements.S_mo_198308

open OMA.S_mo_198308 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_198308.main := by
  intro n
  let A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
    fun i j => if i < j then 0 else if i.val ≤ j.val+1 then 1 else -1
  refine ⟨A, fun i j h => if_pos h, fun i => by simp [A], ?_, ?_, ?_⟩
  · intro i j h; simp [A, show ¬i<j by omega, show i.val ≤ j.val+1 by omega]
  · intro i j h; simp [A, show ¬i<j by omega, show ¬i.val ≤ j.val+1 by omega]
  · let t : Fin (n+2) := Fin.last (n+1)
    have col (i) : A i t = (Pi.single t 1 : Fin (n+2) → ℝ) i := by
      rcases eq_or_lt_of_le (Fin.le_last i) with e | e
      · subst i; simp [A, t]
      · simp [A, t, e, Pi.single_apply, e.ne, e.ne.symm]
    refine ⟨Pi.single t 1, Pi.single t 1, Pi.single t (1/2), ?_, ?_, ?_, t, by norm_num⟩
    · intro i; by_cases e : i = t <;> simp [Pi.single_apply, e, eq_comm]
    · rw [Matrix.mulVec_single_one]; exact funext col
    · rw [Matrix.mulVec_single]
      ext i
      change replacement A i t * (1/2) = _
      by_cases e : i = t <;> norm_num [replacement, e, col, Pi.single_apply, eq_comm]
