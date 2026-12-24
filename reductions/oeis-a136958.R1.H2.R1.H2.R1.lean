import OMAReductions.R_oeis_a136958_R1_H2_R1

namespace OMA.R_oeis_a136958_R1_H2_R1_H2_R1

open OMA.S_oeis_a136958

/-- The carry into the upper square fits below the fifth decimal place. -/
def H1 : Prop :=
  ∀ t a : ℕ, 6 ≤ t → a % 10 ≠ 0 → UsesDigits0478 a →
    let u := 10 ^ t
    let c := 1756 * a / u
    c % 100000 ≠ 0 → c < 100000 →
      UsesDigits0478 (1756 * a % u) → ¬ UsesDigits0478 (a ^ 2 + c)

/-- The carry into the upper square has at least six decimal digits. -/
def H2 : Prop :=
  ∀ t a : ℕ, 6 ≤ t → a % 10 ≠ 0 → UsesDigits0478 a →
    let u := 10 ^ t
    let c := 1756 * a / u
    c % 100000 ≠ 0 → 100000 ≤ c →
      UsesDigits0478 (1756 * a % u) → ¬ UsesDigits0478 (a ^ 2 + c)

theorem main : H1 → H2 → OMA.R_oeis_a136958_R1_H2_R1.H2 := by
  intro small large t a ht ha digits
  dsimp only
  intro hc cross
  rcases lt_or_ge (1756 * a / 10 ^ t) 100000 with h | h
  · exact small t a ht ha digits hc h cross
  · exact large t a ht ha digits hc h cross

end OMA.R_oeis_a136958_R1_H2_R1_H2_R1
