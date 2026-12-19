import OMAStatements.S_mo_357497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357497.main := by
  intro n v hv k hk hkn
  have h1 := hv k hk (by omega)
  have h2 := hv (k+1) (by omega) hkn
  simp only [Nat.add_sub_cancel] at h2
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = (-1)^k := ⟨_, rfl⟩
  have hs2 : s * s = 1 := by rw [hs, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [pow_succ, ← hs] at h2
  rw [← hs] at h1
  clear hs hv
  generalize v (k - 1) = a at h1 h2 ⊢
  generalize v (k + 1) = c at h1 h2 ⊢
  generalize v k = b at h1 h2 ⊢
  simp only [OMA.S_mo_357497.colMat, Matrix.det_fin_two_of] at h1 h2
  refine ⟨s * (a 0 * c 1 - a 1 * c 0), ?_⟩
  have hinv : (OMA.S_mo_357497.colMat a b)⁻¹
      = s • !![b 1, -b 0; -a 1, a 0] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_357497.colMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination s * h1 + hs2
      | linear_combination s * h1 - hs2
      | linear_combination -s * h1 + hs2
      | linear_combination -s * h1 - hs2
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_357497.colMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination s * h1 + hs2
    | linear_combination s * h1 - hs2
    | linear_combination -s * h1 + hs2
    | linear_combination -s * h1 - hs2
    | linear_combination s * h2 + hs2
    | linear_combination s * h2 - hs2
    | linear_combination -s * h2 + hs2
    | linear_combination -s * h2 - hs2
