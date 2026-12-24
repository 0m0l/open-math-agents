import OMAReductions.R_erdos_84_R2

-- Reduction erdos-84.R2.H2.R1 of step erdos-84.R2.H2
-- Credit: @green1052

/-!
# Step R2.H2: `f(n) = o(2ⁿ)` and `f(n) / 2 ^ (n / 2) → ∞`

`OMA.R_erdos_84_R2.H2` is the integer core of Erdős 84 for the number `f(n)` of cycle sets of
graphs on `n` vertices: for every `k`, eventually `(k + 1) * f(n) < 2 ^ n`, and for every `M`,
eventually `M ^ 2 * 2 ^ n ≤ f(n) ^ 2`. It is a conjunction of two one-sided statements, so it
splits into

* `H1`: the upper part, `f(n) = o(2ⁿ)`: for every `k`, eventually `(k + 1) * f(n) < 2 ^ n`. The
  statement file records that this part is proved.
* `H2`: the lower part, `f(n) / 2 ^ (n / 2) → ∞`: for every `M`, eventually
  `M ^ 2 * 2 ^ n ≤ f(n) ^ 2`. This is the open part.

`main` pairs the two.
-/

namespace OMA.R_erdos_84_R2_H2_R1

open Filter OMA.S_erdos_84

/-- The proved upper part: for every `k`, eventually `(k + 1) * f(n) < 2 ^ n`. -/
def H1 : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, (k + 1) * numCycleSets n < 2 ^ n

/-- The open lower part: for every `M`, eventually `M ^ 2 * 2 ^ n ≤ f(n) ^ 2`. -/
def H2 : Prop := ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M ^ 2 * 2 ^ n ≤ numCycleSets n ^ 2

theorem main : H1 → H2 → OMA.R_erdos_84_R2.H2 := fun h1 h2 => ⟨h1, h2⟩

end OMA.R_erdos_84_R2_H2_R1
