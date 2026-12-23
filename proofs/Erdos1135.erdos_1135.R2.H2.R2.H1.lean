import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2
import Mathlib

/-!
# Step H1 of reduction Erdos1135.erdos_1135.R2.H2.R2

The hypotheses are contradictory. For `95 ≤ s ≤ 134` let `f s = ⌊s · 1.5849625⌋ + 1`; a kernel
computation shows `2 ^ (f s - 1) ≤ 3 ^ s` and `6145 ^ s < 2 ^ f s · 2048 ^ s`. From `3 ^ s < 2 ^ k`
we get `f s ≤ k`, hence `6145 ^ s < 2 ^ k · 2048 ^ s`, against the hypothesis
`2 ^ k · 2048 ^ s ≤ 6145 ^ s`.
-/

namespace OMA.P_Erdos1135_erdos_1135_R2_H2_R2_H1

/-- The least `k` with `3 ^ s < 2 ^ k`, for `95 ≤ s ≤ 134`. -/
def f (s : ℕ) : ℕ := s * 15849625 / 10000000 + 1

theorem tab (s : ℕ) (h1 : 95 ≤ s) (h2 : s ≤ 134) :
    2 ^ (f s - 1) ≤ 3 ^ s ∧ 6145 ^ s < 2 ^ f s * 2048 ^ s := by
  interval_cases s <;> decide +kernel

end OMA.P_Erdos1135_erdos_1135_R2_H2_R2_H1

open OMA.P_Erdos1135_erdos_1135_R2_H2_R2_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1135_erdos_1135_R2_H2_R2.H1
  intro k n S _ _ h95 h134 h3 h6145
  exfalso
  obtain ⟨ha, hb⟩ := tab S.card h95 h134
  have hk : f S.card ≤ k := by
    by_contra hlt
    have hle : 2 ^ k ≤ 2 ^ (f S.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_irrefl _ (lt_of_lt_of_le h3 (hle.trans ha))
  have hm : 2 ^ f S.card * 2048 ^ S.card ≤ 2 ^ k * 2048 ^ S.card :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
  exact lt_irrefl _ (lt_of_lt_of_le hb (hm.trans h6145))
