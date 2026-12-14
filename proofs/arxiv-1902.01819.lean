import OMAStatements.S_arxiv_1902_01819
import Mathlib

open Polynomial in
theorem inv_aux (q : ℚ) (hq : q ≠ 0) (n : ℕ) :
    aeval q (OMA.S_arxiv_1902_01819.Coef n 0) = q ^ ((2 * n : ℤ) - 3) * q ^ 3 * aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 0) ∧
    aeval q (OMA.S_arxiv_1902_01819.Coef n 1) = -(q ^ ((2 * n : ℤ) - 3) * q ^ 2) * aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 1) ∧
    aeval q (OMA.S_arxiv_1902_01819.Coef n 2) = -(q ^ ((2 * n : ℤ) - 3) * q ^ 2) * aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 2) ∧
    aeval q (OMA.S_arxiv_1902_01819.Coef n 3) = q ^ ((2 * n : ℤ) - 3) * q * aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 3) ∧
    aeval q (OMA.S_arxiv_1902_01819.Coef n 4) = q ^ ((2 * n : ℤ) - 3) * q * aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 4) ∧
    aeval q (OMA.S_arxiv_1902_01819.Coef n 5) = -(q ^ ((2 * n : ℤ) - 3)) * aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 5) := by
  induction n with
  | zero =>
    simp [OMA.S_arxiv_1902_01819.Coef]
    field_simp
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    have hz : q ^ ((2 * ((n + 1 : ℕ) : ℤ)) - 3) = q ^ ((2 * n : ℤ) - 3) * q ^ 2 := by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq]; congr 1; push_cast; ring
    rw [hz]
    simp only [OMA.S_arxiv_1902_01819.Coef, Matrix.cons_val, map_sub, map_mul, map_add, map_neg,
      map_pow, aeval_X, map_one]
    rw [h0, h1, h2, h3, h4, h5]
    generalize q ^ ((2 * n : ℤ) - 3) = z
    generalize aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 0) = b0
    generalize aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 1) = b1
    generalize aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 2) = b2
    generalize aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 3) = b3
    generalize aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 4) = b4
    generalize aeval q⁻¹ (OMA.S_arxiv_1902_01819.Coef n 5) = b5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819.main := by
  intro n hn q hq
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := inv_aux q hq n
  have e : ∀ k j : ℕ, (k : ℤ) = 2 * n - 3 + j → q ^ k = q ^ ((2 * n : ℤ) - 3) * q ^ j := by
    intro k j hk
    rw [← zpow_natCast q k, hk, zpow_add₀ hq, zpow_natCast]
  have e3 := e (2 * n) 3 (by push_cast; ring)
  have e2 := e (2 * n - 1) 2 (by omega)
  have e1 := e (2 * n - 2) 1 (by omega)
  rw [pow_one] at e1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, e3]
  · rw [h1, e2]
  · rw [h2, e2]
  · rw [h3, e1]
  · rw [h4, e1]
