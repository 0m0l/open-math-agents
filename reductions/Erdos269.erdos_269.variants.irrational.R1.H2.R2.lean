import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1

/-!
Clear each finite prefix using its last LCM. Rationality with denominator b
would force the negative of b times the cleared prefix to have a small
nonnegative representative modulo that LCM at every index.

The analytic estimate H1 is deliberately coarse. Splitting the smooth
numbers above the cutoff X into dyadic shells, shell j contains at most
O_P((1 + log X + j)^|P|) points by counting exponent vectors. The LCM
grows by at least 2^j up to a constant, using powers of just one prime.
The resulting polynomial in log X is O_P(n) by counting a box of exponent
vectors below X. H2 isolates the remaining finite arithmetic obstruction.
-/

namespace OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R2

open Erdos269 Finset


/-- A linear bound for the normalized remainder. -/
def H1 : Prop := ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 3 ≤ P.card →
  ∃ C : ℕ, ∀ n : ℕ, 0 < partialLcm P n ∧
    (partialLcm P n : ℝ) * (series P - ∑ i ∈ range n, (1 : ℝ) / partialLcm P i)
      ∈ Set.Icc (0 : ℝ) (C * (n + 1 : ℝ))

/-- For any fixed multiplier and linear budget there is a prefix for which
no correction within budget restores divisibility. -/
def H2 : Prop := ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 3 ≤ P.card →
  ∀ b : ℕ, 0 < b → ∀ K : ℕ, ∃ n : ℕ, ∀ r : ℕ, r ≤ K * (n + 1) →
    ¬ partialLcm P n ∣ b * (∑ i ∈ range n, partialLcm P n / partialLcm P i) + r

theorem main : H1 → H2 → OMA.R_Erdos269_erdos_269_variants_irrational_R1.H2 := by
  intro h₁ h₂ P hp hc
  obtain ⟨C, hC⟩ := h₁ P hp hc
  rintro ⟨q, hq⟩
  obtain ⟨n, hn⟩ := h₂ P hp hc q.den q.den_pos (q.den * C)
  obtain ⟨_, hlo, hhi⟩ := hC n
  let A : ℕ := (∑ i ∈ range n, partialLcm P n / partialLcm P i)
  have clearPrefix : (partialLcm P n : ℝ) *
      (∑ i ∈ range n, (1 : ℝ) / partialLcm P i) = A := by
    unfold A
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hd : partialLcm P i ∣ partialLcm P n := by
      exact Finset.lcm_dvd fun j hj =>
        Finset.dvd_lcm (Finset.mem_range.mpr
          (lt_trans (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)))
    have hne : (partialLcm P i : ℝ) ≠ 0 := by exact_mod_cast (hC i).1.ne'
    rw [Nat.cast_div hd hne, mul_one_div]
  have hq' : (q.den : ℝ) * series P = q.num := by
    rw [← hq, Rat.cast_def]
    have hne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp
  let z : ℤ := (partialLcm P n : ℤ) * q.num - (q.den : ℤ) * A
  have hz : (z : ℝ) = (q.den : ℝ) * ((partialLcm P n : ℝ) *
      (series P - ∑ i ∈ range n, (1 : ℝ) / partialLcm P i)) := by
    dsimp [z]
    push_cast
    rw [mul_sub (partialLcm P n : ℝ), clearPrefix, ← hq']
    ring
  have hz0 : 0 ≤ z := by
    have h : (0 : ℝ) ≤ z := by rw [hz]; exact mul_nonneg (Nat.cast_nonneg _) hlo
    exact_mod_cast h
  apply hn z.toNat
  · have h : (z : ℝ) ≤ (q.den : ℝ) * C * (n + 1 : ℝ) := by
      rw [hz, mul_assoc (q.den : ℝ) (C : ℝ)]
      exact mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
    exact Int.toNat_le.mpr (by exact_mod_cast h)
  · suffices h : (partialLcm P n : ℤ) ∣ ↑(q.den * A + z.toNat) by
      exact_mod_cast h
    refine ⟨q.num, ?_⟩
    rw [Nat.cast_add, Int.toNat_of_nonneg hz0, Nat.cast_mul]
    dsimp [z]
    ring

end OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R2
