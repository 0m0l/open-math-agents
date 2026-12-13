import OMAStatements.S_mo_203065
import Mathlib

/-!
Pauli-type representatives: `R (a, b) = X ^ a * Z ^ b` with `X = !![0, 1; 1, 0]` and
`Z = !![1, 0; 0, -1]`. Each is invertible and `R g * R h = (±1) • R (g * h)`.
A rescaling `s` making `R` multiplicative would give `X * Z = Z * X` up to the nonzero factor
`s X * s Z`, but `X * Z = - Z * X`; the `(0, 1)` entry gives the contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  obtain ⟨R, hR⟩ : ∃ R : OMA.S_mo_203065.G → OMA.S_mo_203065.M, R = fun g =>
      !![if g.1 then 0 else 1, if g.1 then (if g.2 then -1 else 1) else 0;
        if g.1 then 1 else 0, if g.1 then 0 else (if g.2 then -1 else 1)] := ⟨_, rfl⟩
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · subst hR
    rw [Matrix.one_fin_two]
    simp
  · subst hR
    rintro ⟨_ | _, _ | _⟩ <;> simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  · subst hR
    intro g h
    refine ⟨if g.2 && h.1 then -1 else 1, by split_ifs <;> norm_num, ?_⟩
    rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_203065.mul, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨s, hs, hm⟩
    have h := (hm (true, false) (false, true)).trans (hm (false, true) (true, false)).symm
    have h01 := congrFun (congrFun h 0) 1
    have e1 : (R (true, false) * R (false, true)) 0 1 = -1 := by
      rw [hR]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e2 : (R (false, true) * R (true, false)) 0 1 = 1 := by
      rw [hR]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, e1, e2] at h01
    exact mul_ne_zero (hs (true, false)) (hs (false, true)) (by linear_combination (-1 / 2 : ℂ) * h01)
