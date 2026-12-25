import OMAStatements.S_mo_184208

/-!
Source: https://mathoverflow.net/questions/184208
Credit: @Kay0k1

Rank one standard lattice in the normalization 2 zeta(2s): every bounded vertical window in Re s >= 1/2 has exactly zero zeros. No higher rank or interior strip estimate.
-/

open OMA.S_mo_184208

theorem OMA.solution : type_of% @OMA.S_mo_184208.main := by
  intro a b T ha
  ext s
  simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
  rintro ⟨hs, _, _, h⟩
  have hr : 1 ≤ (2*s).re := by
    rw [two_mul, Complex.add_re]
    linarith
  exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (riemannZeta_ne_zero_of_one_le_re hr)) h
