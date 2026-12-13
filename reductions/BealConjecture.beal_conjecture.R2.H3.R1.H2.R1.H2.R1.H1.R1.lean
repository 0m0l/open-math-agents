import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H1

/-!
# Cyclotomic prime-divisor restriction for the Poonen equation `(v + s³)⁵ - v⁵ = s³ t³`

Applies the classical cyclotomic divisor theorem for `Φ₅(v + d, v) = ((v + d)⁵ - v⁵) / d` to
`BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H1`:

* `H1`: Whenever `0 < v`, `0 < d`, `Nat.Coprime d v`, `¬ 5 ∣ d`, and
  `5*v^4 + d*(10*v^3+10*v^2*d+5*v*d^2+d^3) = t^3`, every prime `p ∣ t` satisfies `p ≡ 1 (mod 5)`,
  whence `t ≡ 1 (mod 10)` and `11 ≤ t`.
* `H2`: The remaining Poonen equation (13) case with these explicit congruence and size
  restrictions on `t`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H1_R1

/-- Cyclotomic prime-divisor restriction for `Φ₅(v + d, v) = t³`: every prime divisor `p` of `t`
satisfies `p ≡ 1 (mod 5)`, whence `t ≡ 1 (mod 10)` and `11 ≤ t`. -/
def H1 : Prop :=
  ∀ {v d t : ℕ}, 0 < v → 0 < d → Nat.Coprime d v → ¬ 5 ∣ d →
    5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) = t ^ 3 →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) ∧ t % 10 = 1 ∧ 11 ≤ t

/-- Remaining Poonen equation (13) case (prime-to-5 cube difference), restricted to cube roots
`t ≥ 11` with `t ≡ 1 (mod 10)` whose prime divisors all satisfy `p ≡ 1 (mod 5)`. -/
def H2 : Prop :=
  ∀ {v s t : ℕ}, 0 < v → 0 < s → 0 < t → Nat.Coprime (s ^ 3) v → ¬ 5 ∣ s →
    (if s % 3 = 0 then v % 9 = 2 ∨ v % 9 = 7
     else v % 9 = 0 ∨ (v + s ^ 3) % 9 = 0) →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) → t % 10 = 1 → 11 ≤ t →
    let d := s ^ 3
    (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3)) ≠ t ^ 3

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro hcyc hrem v s t hv hs ht hcop h5s hmod
  dsimp only
  intro heq
  have hd_pos : 0 < s ^ 3 := pow_pos hs 3
  have h5d : ¬ 5 ∣ s ^ 3 := fun h =>
    h5s ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h)
  obtain ⟨hp5, ht10, ht11⟩ := hcyc hv hd_pos hcop h5d heq
  exact hrem hv hs ht hcop h5s hmod hp5 ht10 ht11 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H1_R1
