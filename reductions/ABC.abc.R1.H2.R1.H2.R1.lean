import OMAReductions.R_ABC_abc_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Frey–Vieta Discriminant Parametrization for the Split-Cubic ABC Bound

`ABC.abc.R1.H2.R1.H2` asks that for every integer `m ≥ 1`, there exists `B : ℕ` such that every
split-cubic solution `(X, z, Y)` of `Y ^ 2 + 27 * z ^ 2 = 4 * X ^ 3` with `0 < z`, `X.Coprime z`,
`B < ABC.radical z`, and `∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*X ∧ r*s*t = Y`
satisfies `(2 * X) ^ m ≤ (ABC.radical z) ^ (2 * m + 2)`.

Ordering the three integer roots `r ≤ s ≤ t` and writing `u = s - r ≥ 0`, `v = t - s ≥ 0`,
the depressed cubic identities yield `u ^ 2 + u * v + v ^ 2 = 9 * X` and
`u * v * (u + v) = 27 * z`. Checking modulo `3` forces `3 ∣ u` and `3 ∣ v`, so setting
`u = 3 * a` and `v = 3 * b` produces positive coprime integers `a, b : ℕ` with
`X = a ^ 2 + a * b + b ^ 2` and `z = a * b * (a + b)`:
* `H1`: **Frey–Vieta Discriminant Parametrization**: every coprime split-cubic solution
  `(X, z, Y)` with `0 < z` arises as `X = a ^ 2 + a * b + b ^ 2`, `z = a * b * (a + b)` for
  positive coprime integers `a, b : ℕ`.
* `H2`: **Two-Variable Coprime `ℕ` Height Bound**: for every `m ≥ 1`, there exists `B : ℕ` such
  that for all coprime positive `a, b : ℕ` with `B < ABC.radical (a * b * (a + b))`,
  `(2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)`.
-/

namespace OMA.R_ABC_abc_R1_H2_R1_H2_R1

/-- Frey–Vieta discriminant parametrization: every coprime split-cubic solution of
`Y ^ 2 + 27 * z ^ 2 = 4 * X ^ 3` with `0 < z` satisfies `X = a ^ 2 + a * b + b ^ 2` and
`z = a * b * (a + b)` for some positive coprime integers `a, b : ℕ`. -/
def H1 : Prop :=
  ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧ z = a * b * (a + b)

/-- Two-variable coprime natural-number ABC height bound for `X = a ^ 2 + a * b + b ^ 2` and
`z = a * b * (a + b)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ B : ℕ, ∀ a b : ℕ,
    0 < a → 0 < b → a.Coprime b → B < ABC.radical (a * b * (a + b)) →
    (2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨B, hB⟩ := h2 m hm
  refine ⟨B, fun X z Y hz hcop hrad heq hroots => ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl, rfl⟩ := h1 X z Y hz hcop heq hroots
  exact hB a b ha hb hab hrad

end OMA.R_ABC_abc_R1_H2_R1_H2_R1
