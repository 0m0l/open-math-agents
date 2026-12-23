import OMAReductions.R_oeis_a391205_R2

namespace OMA.R_oeis_a391205_R2_H1_R1

/-- Three nonzero digits with both gaps at least one hundred. -/
def H1 : Prop :=
  ∀ a b c p g : ℕ, a ∈ Finset.Icc 1 9 → b ∈ Finset.Icc 1 9 → c ∈ Finset.Icc 1 9 →
    100 ≤ p → 100 ≤ g →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k)

/-- The two inequalities from the parent bound both gaps when one is small. -/
def H2 : Prop :=
  ∀ a b c p g : ℕ, a ∈ Finset.Icc 1 9 → b ∈ Finset.Icc 1 9 → c ∈ Finset.Icc 1 9 →
    0 < p → 0 < g → p ≤ 710 → g ≤ 710 → (p < 100 ∨ g < 100) →
    10 ^ (p + g) ≤ (b * 10 ^ p + c) ^ 8 →
    10 ^ p ≤ 8 * c * (a * 10 ^ g + b + 1) ^ 7 →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R2.H1 := by
  intro large finite a b c p g ha hb hc hp hg trailing leading
  by_cases both : 100 ≤ p ∧ 100 ≤ g
  · exact large a b c p g ha hb hc both.1 both.2
  have small : p < 100 ∨ g < 100 := by omega
  simp only [Finset.mem_Icc] at ha hb hc
  have pToG : p + g < 8 * (p + 1) := by
    have powLarge : 10 ≤ 10 ^ p := (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mpr hp
    have bound : b * 10 ^ p + c < 10 ^ (p + 1) := by
      rw [pow_succ]
      have hh := Nat.mul_le_mul_right (10 ^ p) hb.2
      omega
    have lt : 10 ^ (p + g) < 10 ^ (8 * (p + 1)) := by
      rw [Nat.mul_comm 8, pow_mul]
      exact trailing.trans_lt (Nat.pow_lt_pow_left bound (by decide))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp lt
  have gToP : p < 7 * (g + 1) + 2 := by
    have powLarge : 10 ≤ 10 ^ g := (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mpr hg
    have bound : a * 10 ^ g + b + 1 ≤ 10 ^ (g + 1) := by
      rw [pow_succ]
      have hh := Nat.mul_le_mul_right (10 ^ g) ha.2
      omega
    have lt : 10 ^ p < 10 ^ (7 * (g + 1) + 2) := by
      rw [pow_add, Nat.mul_comm 7, pow_mul]
      have hc' : 8 * c ≤ 72 := by omega
      calc
        _ ≤ 8 * c * (a * 10 ^ g + b + 1) ^ 7 := leading
        _ ≤ 72 * (10 ^ (g + 1)) ^ 7 :=
          Nat.mul_le_mul hc' (Nat.pow_le_pow_left bound 7)
        _ < (10 ^ (g + 1)) ^ 7 * 10 ^ 2 := by
          rw [mul_comm 72]
          exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp lt
  exact finite a b c p g (Finset.mem_Icc.mpr ha) (Finset.mem_Icc.mpr hb) (Finset.mem_Icc.mpr hc)
    hp hg (by omega) (by omega) small trailing leading

end OMA.R_oeis_a391205_R2_H1_R1
