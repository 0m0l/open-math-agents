import OMAReductions.R_oeis_a260929_R1

-- Reduction oeis-a260929.R1.H2.R1 of step oeis-a260929.R1.H2
-- Credit: @EN1AK

namespace OMA.R_oeis_a260929_R1_H2_R1

/-- For a prime `p`, a residue is `k + k⁻¹` precisely when its discriminant is a square.
The hypothesis includes the canonical representative needed by the original natural-number
formulation; the algebraic step itself is the identity
`(k + k⁻¹)² - 4 = (k - k⁻¹)²`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 ≤ p → ∀ t : ℕ, t * (t + 1) / 2 < p →
    ((∃ k : Fin p, 0 < k.val ∧
      (k.val + ((k.val : ZMod p)⁻¹).val) % p = t * (t + 1) / 2) ↔
      ∃ a : ZMod p, a ^ 2 = ((t * (t + 1) / 2 : ℕ) : ZMod p) ^ 2 - 4)

/-- The counting core, expressed using quadratic discriminants rather than modular inverses. -/
def H2 : Prop := by
  classical
  exact ∀ p : ℕ, p.Prime → 15000 ≤ p →
    p.sqrt / 8 ≤ ((Finset.range p).filter fun t =>
      p ≤ 2 * (t * (t + 1) / 2) ∧ t * (t + 1) / 2 < p ∧
      ∃ a : ZMod p, a ^ 2 = ((t * (t + 1) / 2 : ℕ) : ZMod p) ^ 2 - 4).card

theorem main : H1 → H2 → OMA.R_oeis_a260929_R1.H2 := by
  classical
  intro halgebra hcount p hp hp15000
  calc
    p.sqrt / 8 ≤ ((Finset.range p).filter fun t =>
        p ≤ 2 * (t * (t + 1) / 2) ∧ t * (t + 1) / 2 < p ∧
        ∃ a : ZMod p, a ^ 2 = ((t * (t + 1) / 2 : ℕ) : ZMod p) ^ 2 - 4).card :=
      hcount p hp hp15000
    _ = ((Finset.range p).filter fun t =>
        p ≤ 2 * (t * (t + 1) / 2) ∧ t * (t + 1) / 2 < p ∧
        ∃ k : Fin p, 0 < k.val ∧
          (k.val + ((k.val : ZMod p)⁻¹).val) % p = t * (t + 1) / 2).card := by
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases htri : t * (t + 1) / 2 < p
      · rw [halgebra p hp hp15000 t htri]
      · simp [htri]

end OMA.R_oeis_a260929_R1_H2_R1
