import OMAStatements.S_mo_176987

-- Reduction mo-176987.R1 of A conjecture about the entropy of matrix vector products
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_176987_R1

open OMA.S_mo_176987

/-- The range supplied by anti-concentration of binary projections of the output. -/
def H1 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n), Real.log n ≤ 99 → (n : ℝ) / 10 ≤
  entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
      (fun j => bit (p.1 j)) (fun j => bit (p.2 j)))

/-- The remaining range where the matrix has relatively few rows. -/
def H2 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n), 99 < Real.log n → (n : ℝ) / 10 ≤
  entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
      (fun j => bit (p.1 j)) (fun j => bit (p.2 j)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_176987.main := by
  intro h₁ h₂
  refine ⟨2, fun n hn => ?_⟩
  rcases le_or_gt (Real.log n) 99 with h | h
  · exact h₁ n hn h
  · exact h₂ n hn h

end OMA.R_mo_176987_R1
