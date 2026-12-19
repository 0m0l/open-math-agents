import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1

-- Reduction ERH.extended_riemann_hypothesis.R3.H2.R1.H2.R1.H2.R1 of step ERH.extended_riemann_hypothesis.R3.H2.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Rational-Radius and Denominator-Free Taylor Derivative Reduction of ERH

Discretizes the continuous radius `r ∈ (0, 1)` in `ERH.extended_riemann_hypothesis.R3.H2.R1.H2.R1.H2`
to the rational sequence `(k + 1) / (k + 2)`, clears both the `n.factorial` and radius
denominators into a division-free integer-weighted inequality on `‖iteratedDeriv n G 0‖`,
restricts to `1 ≤ n` (absorbing `n = 0` into `max C ‖G 0‖`), and discretizes the bound `C : ℕ`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1

open Complex NumberField

def H1 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2 + w / 16) / (1 - w)
    let G := fun w : ℂ => (((T w) - 1) * dedekindZeta K (T w))⁻¹
    ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n G 0‖ * ((k : ℝ) + 1) ^ n ≤
        (C : ℝ) * (n.factorial : ℝ) * ((k : ℝ) + 2) ^ n) →
  (∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2 + w / 16) / (1 - w)
    let G := fun w : ℂ => (((T w) - 1) * dedekindZeta K (T w))⁻¹
    ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ n : ℕ,
      ‖iteratedDeriv n G 0 / n.factorial‖ * r ^ n ≤ C)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2 + w / 16) / (1 - w)
    let G := fun w : ℂ => (((T w) - 1) * dedekindZeta K (T w))⁻¹
    ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n G 0‖ * ((k : ℝ) + 1) ^ n ≤
        (C : ℝ) * (n.factorial : ℝ) * ((k : ℝ) + 2) ^ n

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1
