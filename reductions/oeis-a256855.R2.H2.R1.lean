import OMAReductions.R_oeis_a256855_R2

/-!
# Reduction `oeis-a256855.R2.H2.R1`: three independent representations

The parent step asks for three different universal mixed-pentagonal
representations at once.  We isolate each representation as a separate open
step; no part of any hypothesis is assumed by another one.
-/

-- Credit: @EN1AK

namespace OMA.R_oeis_a256855_R2_H2_R1

/-- A pentagonal number, a second pentagonal number, and twice a generalized
pentagonal number represent every integer greater than `1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ x y : ℕ, ∃ z : ℤ,
    (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 +
      z * (3 * z + 1)

/-- A pentagonal number, twice a pentagonal number, and a generalized
pentagonal number represent every integer greater than `1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ x y : ℕ, ∃ z : ℤ,
    (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) +
      z * (3 * z + 1) / 2

/-- A second pentagonal number, three times a second pentagonal number, and a
generalized pentagonal number represent every integer greater than `1000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ x y : ℕ, ∃ z : ℤ,
    (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 +
      z * (3 * z + 1) / 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a256855_R2.H2 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a256855_R2_H2_R1
