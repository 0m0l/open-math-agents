import OMAReductions.R_oeis_a283273_R1

/-!
# oeis-a283273.R1.H2.R1: residue-class split of the parent's open tail

Credit: pi-worker redG

The parent reduction `oeis-a283273.R1` leaves the primitive open tail `H2`:
every `n > 300` with `n % 4 ≠ 0` and `n % 8 ≠ 7` is a sum `x^2 + y^2 + z^2`
(`x, y ∈ ℤ`, `z ∈ ℕ`) whose linear form `x + 2y + 3z` is a square or twice a
square. Under those two congruence hypotheses, `n % 8` ranges exactly over
`{1, 2, 3, 5, 6}`. This step splits the tail by that residue:

* `H1`: the class `n ≡ 1 (mod 8)`,
* `H2`: the even classes `n ≡ 2 (mod 8)` or `n ≡ 6 (mod 8)` (here `n = 2m`
  with `m` odd, the case where the `4`-scaling of the parent does not act),
* `H3`: the class `n ≡ 3 (mod 8)`,
* `H4`: the class `n ≡ 5 (mod 8)`.

`main` reassembles the tail by case analysis on `n % 8`: `omega` rules out
`0, 4, 7` using `n % 4 ≠ 0` and `n % 8 ≠ 7`, and the remaining five classes
feed the four hypotheses. Each `H` becomes its own step once this file is
accepted; proving all four closes the parent tail.
-/

namespace OMA.R_oeis_a283273_R1_H2_R1

/-- The class `n ≡ 1 (mod 8)` of the open tail. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n % 8 = 1 →
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
      ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

/-- The even classes `n ≡ 2` or `6 (mod 8)` of the open tail (`n = 2m`, `m` odd). -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 8 = 2 ∨ n % 8 = 6 →
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
      ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

/-- The class `n ≡ 3 (mod 8)` of the open tail. -/
def H3 : Prop :=
  ∀ n : ℕ, 300 < n → n % 8 = 3 →
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
      ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

/-- The class `n ≡ 5 (mod 8)` of the open tail. -/
def H4 : Prop :=
  ∀ n : ℕ, 300 < n → n % 8 = 5 →
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
      ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a283273_R1.H2 := by
  intro h1 h2 h3 h4 n hn hne4 hne8
  have hr : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by omega
  rcases hr with h | h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn (Or.inl h)
  · exact h3 n hn h
  · exact h4 n hn h
  · exact h2 n hn (Or.inr h)

end OMA.R_oeis_a283273_R1_H2_R1