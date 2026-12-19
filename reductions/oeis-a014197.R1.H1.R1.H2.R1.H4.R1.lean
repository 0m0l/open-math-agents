import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1

-- Reduction oeis-a014197.R1.H1.R1.H2.R1.H4.R1 of step oeis-a014197.R1.H1.R1.H2.R1.H4
-- Credit: @green1052

/-!
# Carmichael residual case: the switches at 31 and 61 peel off two elementary layers

The step `oeis-a014197.R1.H1.R1.H2.R1.H4` is the residual case of Carmichael's conjecture (no totient value
has a unique preimage) for `x` divisible by `1806 ^ 2 = (2 · 3 · 7 · 43) ^ 2`, by `8`, by `5` and by `11 ^ 2`,
every prime of the list dividing `x` at least squared. The parent file describes its two switches:

* up switch: if `q` is prime, `q ∤ x`, `q - 1 ∣ x` and every prime factor of `q - 1` divides `x / (q - 1)`,
  then `y = q * (x / (q - 1))` has `φ y = φ x` (through `tot_mul_sub`, public in the parent module);
* down switch: if `x = p * m` with `p` prime, `p ∤ m` and every prime factor of `p - 1` divides `m`, then
  `y = (p - 1) * m` has `φ y = φ x`.

Here `8 ∣ x`, `9 ∣ x` (from `1806 ^ 2 ∣ x`) and `5 ^ 2 ∣ x` (5 is listed), so `2 ^ 3 · 3 ^ 2 · 5 ^ 2 ∣ x`, and
the two switches apply at `q = 31` (`q - 1 = 30`) as long as `31 ^ 2 ∤ x`, and at `q = 61`
(`q - 1 = 60 = 2 ^ 2 · 3 · 5`) as long as `61 ^ 2 ∣ x` fails. The three hypotheses follow that regress:

* `H1` (elementary): `31 ^ 2 ∤ x`. If `31 ∤ x` the up switch at `31` gives `y = 31 * (x / 30)` with
  `φ y = 30 * φ (x / 30) = φ x`; if `31 ∥ x` the down switch at `31` gives `y = 30 * (x / 31)` with
  `φ y = 30 * φ (x / 31) = φ x`.
* `H2` (elementary): `31 ^ 2 ∣ x` and `61 ^ 2 ∤ x`. The same two switches at `61` give `y = 61 * (x / 60)`
  or `y = 60 * (x / 61)`, again with `φ y = φ x`.
* `H3` (open core): `31 ^ 2 ∣ x` and `61 ^ 2 ∣ x`. Nothing is known: this is the residual case with two
  further squared prime factors, where neither switch at `31` nor at `61` applies.

`main` is the case analysis on `31 ^ 2 ∣ x` and `61 ^ 2 ∣ x`. No hypothesis mentions the target, another
hypothesis or `main`.
-/

namespace OMA.R_oeis_a014197_R1_H1_R1_H2_R1_H4_R1

/-- First layer: `31 ^ 2 ∤ x`, settled by the up and down switches at `31`. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → 11 ^ 2 ∣ x → ¬ 31 ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Second layer: `31 ^ 2 ∣ x` and `61 ^ 2 ∤ x`, settled by the up and down switches at `61`. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → 11 ^ 2 ∣ x → 31 ^ 2 ∣ x → ¬ 61 ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Open core: `31 ^ 2 ∣ x` and `61 ^ 2 ∣ x`. -/
def H3 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → 11 ^ 2 ∣ x → 31 ^ 2 ∣ x → 61 ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → H3 → OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 x hx hd h8 hL h5 h11
  by_cases h31 : 31 ^ 2 ∣ x
  · by_cases h61 : 61 ^ 2 ∣ x
    · exact h3 x hx hd h8 hL h5 h11 h31 h61
    · exact h2 x hx hd h8 hL h5 h11 h31 h61
  · exact h1 x hx hd h8 hL h5 h11 h31

end OMA.R_oeis_a014197_R1_H1_R1_H2_R1_H4_R1
