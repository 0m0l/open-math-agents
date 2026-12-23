import OMAReductions.R_oeis_a352991_R1_H2_R1

/-!
# OEIS A352991, R1.H2.R1.H3 (prime exponents `p ≥ 7`): mod-16 and mod-625 filters

For `x ≥ 1000`, `x` has at least 4 digits, so `10^4 = 16 * 625` divides `10^d` and
`T = concat (List.range' 1 x)` satisfies `T % 16 = x % 16` and `T % 625 = x % 625`.
Since `p ≥ 7 ≥ 4` is prime, `2 ∣ x` forces `16 ∣ c ^ p` hence `16 ∣ x`, and
`5 ∣ x` forces `625 ∣ c ^ p` hence `625 ∣ x`.
-/

namespace OMA.R_oeis_a352991_R1_H2_R1_H3_R3

/-- Excluded cases: `x ≥ 1000` violating `16 ∣ x` (when even) or `625 ∣ x` (when divisible by 5). -/
def H1 : Prop :=
  ∀ m r x b p : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 7 ≤ p →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    1000 ≤ x →
    ¬ ((x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p

/-- Surviving cases: add the `x ≥ 1000` mod-16 and mod-625 conditions. -/
def H2 : Prop :=
  ∀ m r x b p : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 7 ≤ p →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    (1000 ≤ x → (x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1_H2_R1.H3 := by
  intro h1 h2 m r x b p hm hr hx hp hp7 h9 hA hB hC htail
  by_cases hok : 1000 ≤ x → (x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)
  · exact h2 m r x b p hm hr hx hp hp7 h9 hA hB hC htail hok
  · have hx1000 : 1000 ≤ x := by
      by_contra hlt
      exact hok (fun h => absurd h hlt)
    have hnot : ¬ ((x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)) := by
      intro h
      exact hok (fun _ => h)
    exact h1 m r x b p hm hr hx hp hp7 h9 hA hB hC htail hx1000 hnot

end OMA.R_oeis_a352991_R1_H2_R1_H3_R3
