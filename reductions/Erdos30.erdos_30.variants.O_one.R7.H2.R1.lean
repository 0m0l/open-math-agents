import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R7

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R7_H2_R1

/-- Classical Erdős–Turán bound restricted to fourth powers.
For example, count incidences with translates of a length t³ interval.
The first moment is t³ |B| and the second is at most t³ |B| + t³(t³-1)
by uniqueness of positive differences. Cauchy–Schwarz over t⁴+t³
positions gives the stated bound. -/
def H1 : Prop :=
  ∀ (t : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 (t ^ 4) →
    IsSidon (B : Set ℕ) → B.card ≤ t ^ 2 + 2 * t

/-- Approximate squaring of dense rulers. Only the number of marks needs
to survive up to linear loss. The new ruler may rearrange all the marks.
A naive Cartesian product fails because rectangles repeat sums. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (t : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 (t ^ 2) →
    IsSidon (A : Set ℕ) → t < A.card →
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (t ^ 4) ∧ IsSidon (B : Set ℕ) ∧
      A.card ^ 2 ≤ B.card + c * A.card

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R7.H2 := by
  rintro upper ⟨c, liftRuler⟩
  refine ⟨c + 2, fun t => ?_⟩
  unfold Erdos30.h Finset.maxSidonSubsetCard
  refine Finset.sup_le fun A hA => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  by_contra! h
  obtain ⟨B, hB, hS, hsize⟩ := liftRuler t A hA.1 hA.2 (by omega)
  have hgap : t + (c + 2) < A.card := h
  have hpos : 0 < A.card := by omega
  have hmul := Nat.mul_lt_mul_of_pos_right hgap hpos
  have ht : t ≤ A.card := by omega
  nlinarith [upper t B hB hS, Nat.mul_le_mul_left t ht]

end OMA.R_Erdos30_erdos_30_variants_O_one_R7_H2_R1
