import OMAReductions.R_oeis_a352991_R1_H2_R1

/-!
# OEIS A352991, R1.H2.R1.H2 (fifth powers): mod-100 residue filter

For `x ≥ 10`, the tail `T = concat (List.range' 1 x)` has at least 2 digits and satisfies
`T % 100 = x % 100`. Thus `c ^ 5 % 10^k = T` forces `x % 100` to be a 5th-power residue mod 100:
`x % 100 ∈ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99]`.
This removes 48 of the 63 mod-100 classes left by the parent step (76.2%).
-/

namespace OMA.R_oeis_a352991_R1_H2_R1_H2_R2

/-- Excluded cases: `x ≥ 10` where `x % 100` is not a 5th-power residue mod 100. -/
def H1 : Prop :=
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 5 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    10 ≤ x →
    x % 100 ∉ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99] →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 5

/-- Surviving cases: add the mod-100 5th-power residue condition for `x ≥ 10`. -/
def H2 : Prop :=
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 5 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    (10 ≤ x → x % 100 ∈ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99]) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1_H2_R1.H2 := by
  intro h1 h2 m r x b hm hr hx h9 hA hB hC htail
  by_cases hres : 10 ≤ x → x % 100 ∈ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99]
  · exact h2 m r x b hm hr hx h9 hA hB hC htail hres
  · push_neg at hres
    exact h1 m r x b hm hr hx h9 hA hB hC htail hres.1 hres.2

end OMA.R_oeis_a352991_R1_H2_R1_H2_R2
