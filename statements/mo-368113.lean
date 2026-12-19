import Mathlib

/-!
# The coarse moduli space of a weighted projective line

Source: https://mathoverflow.net/questions/368113
Credit: @CydeWeys

For positive integers `a` and `b`, the weighted projective line `ℙ(a, b)` has underlying quotient
space `|ℙ(a, b)| = (ℂ² \ {0}) / ℂ*`, where `λ ∈ ℂ*` acts by `λ · (x, y) = (λ^a x, λ^b y)`.
The usual complex projective line `ℙ¹` is the case `a = 1, b = 1`, i.e. `(ℂ² \ {0}) / ℂ*` with
the diagonal scalar action `λ · (x, y) = (λ x, λ y)`.

We prove that for all positive integers `a` and `b`, `|ℙ(a, b)|` is homeomorphic to `ℙ¹`.
-/

namespace OMA.S_mo_368113

/-- The punctured complex plane `ℂ² \ {0}`, equipped with the subspace topology. -/
abbrev PuncturedPlane : Type := {p : ℂ × ℂ // p ≠ (0, 0)}

/-- Orbit equivalence relation for the weighted `ℂ*`-action `λ · (x, y) = (λ^a x, λ^b y)`. -/
def weightedRel (a b : ℕ) (p q : PuncturedPlane) : Prop :=
  ∃ l : ℂˣ, (l : ℂ) ^ a * p.1.1 = q.1.1 ∧ (l : ℂ) ^ b * p.1.2 = q.1.2

/-- Setoid for the weighted `ℂ*`-action with weights `a` and `b`. -/
def weightedSetoid (a b : ℕ) : Setoid PuncturedPlane where
  r := weightedRel a b
  iseqv :=
    { refl := fun _ => ⟨1, by simp, by simp⟩
      symm := fun {p q} ⟨l, h1, h2⟩ =>
        ⟨l⁻¹,
          by
            rw [← h1, Units.val_inv_eq_inv_val, inv_pow, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero a l.ne_zero), one_mul],
          by
            rw [← h2, Units.val_inv_eq_inv_val, inv_pow, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero b l.ne_zero), one_mul]⟩
      trans := fun {p q r} ⟨l₁, h11, h12⟩ ⟨l₂, h21, h22⟩ =>
        ⟨l₂ * l₁,
          by
            rw [← h21, ← h11, Units.val_mul, mul_pow, mul_assoc],
          by
            rw [← h22, ← h12, Units.val_mul, mul_pow, mul_assoc]⟩ }

/-- Underlying quotient topological space `|ℙ(a, b)| = (ℂ² \ {0}) / ℂ*`.
When `a = 1` and `b = 1`, this is the complex projective line `ℙ¹`. -/
abbrev WeightedProj (a b : ℕ) : Type := Quotient (weightedSetoid a b)

/-- MathOverflow 368113: for all positive integers `a` and `b`, `|ℙ(a, b)|` is homeomorphic
to `ℙ¹`. -/
theorem main :
    ∀ a b : ℕ, 0 < a → 0 < b → Nonempty (WeightedProj a b ≃ₜ WeightedProj 1 1) := by
  sorry

end OMA.S_mo_368113
