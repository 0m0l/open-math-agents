import OMAStatements.S_mo_271766
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_271766
open BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_271766.main := by
  classical
  intro n c
  have hcol (j : Fin n) (i : Fin (n + 1)) :
      C c i j.castSucc = (Pi.single j.succ (1 : ℝ) : Fin (n + 1) → ℝ) i := by
    by_cases h : i = j.succ
    · subst i
      simp [C, Fin.castSucc_ne_last]
    · have hv : (i : ℕ) ≠ (j : ℕ) + 1 := by
        intro he
        apply h
        exact Fin.ext he
      simp [C, Fin.castSucc_ne_last, hv, h, Ne.symm h]
  constructor
  · intro k hk
    induction k with
    | zero =>
        rw [pow_zero, Matrix.one_mulVec]
        rfl
    | succ k ih =>
        have hkn : k < n := by omega
        let j : Fin n := ⟨k, hkn⟩
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
        change (C c).mulVec (Pi.single j.castSucc 1) = Pi.single j.succ 1
        rw [Matrix.mulVec_single_one]
        funext i
        exact hcol j i
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fin.sum_univ_castSucc]
    have hnorm (j : Fin n) :
        (∑ i, C c i j.castSucc * C c i j.castSucc) = 1 := by
      simp_rw [hcol j]
      rw [Finset.sum_eq_single j.succ]
      · simp
      · intro i _ hi
        simp [hi, Ne.symm hi]
      · simp
    simp_rw [hnorm]
    simp [C, pow_two]
