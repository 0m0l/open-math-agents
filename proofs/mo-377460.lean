import OMAStatements.S_mo_377460

-- Quasi states vs. states. Adam Wegert, https://mathoverflow.net/questions/377460
-- Statement and first disproof by @AndrewG179 (Left to Solve #170822).
-- The approach in @keeperxy's #251833 also tests both off-diagonal entries.
-- Credit: @science-prince (shorter disproof). SPDX-License-Identifier: Apache-2.0
--
-- Write x = A₀₁, y = B₀₁ and d(A) = A₀₀ - A₁₁. Commutation gives d(A)y = d(B)x.
-- If only x vanishes, d(A) vanishes too, so the diagonal choice on A is immaterial.
-- If x and y cancel but are nonzero, d(A+B) = 0 instead. This proves additivity
-- using only one entry of the commutator. Continuity is not assumed here.
open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377460.main) := by
  classical
  intro h
  let q (A : Matrix (Fin 2) (Fin 2) ℂ) := if A 0 1 = 0 then A 0 0 else A 1 1
  obtain ⟨L, e⟩ := h 2 q
    (by intro c A; by_cases hc : c = 0 <;> simp [q, hc, mul_ite])
    (by intro A ha; unfold q; split <;> exact ha.diag_nonneg)
    (by
      intro A B hab
      have h01 := congrArg (fun C => C 0 1) hab
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
      simp only [q, Matrix.add_apply]
      grind)
  have bad := map_add L !![1, 0; 0, 0] !![0, 1; 0, 0]
  simp [e, q] at bad
