import OMAReductions.R_mo_315708_R1

namespace OMA.R_mo_315708_R1_H2_R1

open OMA.S_mo_315708 (IsTernaryRoot)

/-- Equal-degree case (`m = n`). -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (d : ℕ) (a b : ℂ),
    IsTernaryRoot d a → IsTernaryRoot d b → a ≠ 0 → b ≠ 0 →
    (∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0) →
    let m := Module.finrank ℚ (IntermediateField.adjoin ℚ ({a} : Set ℂ))
    let n := Module.finrank ℚ (IntermediateField.adjoin ℚ ({b} : Set ℂ))
    let N := Module.finrank ℚ (IntermediateField.adjoin ℚ ({a, b} : Set ℂ))
    m = n → 2 < m → m ≤ K * (N / m)

/-- Distinct-degree case (`m ≠ n`). -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (d : ℕ) (a b : ℂ),
    IsTernaryRoot d a → IsTernaryRoot d b → a ≠ 0 → b ≠ 0 →
    (∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0) →
    let m := Module.finrank ℚ (IntermediateField.adjoin ℚ ({a} : Set ℂ))
    let n := Module.finrank ℚ (IntermediateField.adjoin ℚ ({b} : Set ℂ))
    let N := Module.finrank ℚ (IntermediateField.adjoin ℚ ({a, b} : Set ℂ))
    m ≠ n → 2 < Nat.gcd m n → Nat.gcd m n ≤ K * (N / Nat.lcm m n)

theorem main : H1 → H2 → OMA.R_mo_315708_R1.H2 := by
  intro h1 h2
  obtain ⟨K1, hK1, h1'⟩ := h1
  obtain ⟨K2, hK2, h2'⟩ := h2
  refine ⟨max K1 K2, lt_of_lt_of_le hK1 (le_max_left _ _), ?_⟩
  intro d a b ha hb ha0 hb0 hind m n N hg
  by_cases hmn : m = n
  · have hm2 : 2 < m := by
      have : Nat.gcd m n = m := by rw [hmn, Nat.gcd_self]
      omega
    have hbound := h1' d a b ha hb ha0 hb0 hind hmn hm2
    have hgcd : Nat.gcd m n = m := by rw [hmn, Nat.gcd_self]
    have hlcm : Nat.lcm m n = m := by rw [hmn, Nat.lcm_self]
    rw [hgcd, hlcm]
    exact hbound.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (h2' d a b ha hb ha0 hb0 hind hmn hg).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_mo_315708_R1_H2_R1
