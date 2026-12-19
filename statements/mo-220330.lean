import Mathlib

/-!
# The density of square-free integers represented by a cubic polynomial

Source: https://mathoverflow.net/questions/220330
Credit: @0jz

Let `f` be an irreducible cubic polynomial with integer coefficients such that for every prime `p`
there is an integer `n_p` with `p² ∤ f(n_p)`. For `B > 0` let
`S_f(B) = {t ∈ ℕ : t ≤ B, t square-free, ∃ x ∈ ℤ, f(x) = t}` and
`T_f(B) = {t ∈ ℕ : t ≤ B, ∃ x ∈ ℤ, f(x) = t}`.
The question asks for the relative density `lim_{B → ∞} #S_f(B) / #T_f(B)`, if the limit exists.

Formalization choices:
* "irreducible cubic with integral coefficients" is read as `f ∈ ℤ[X]` of degree 3 that is
  irreducible over `ℚ`;
* the statement below asserts that the limit exists. Its value, which is what the question asks
  for, is the witness `L`.
-/

namespace OMA.S_mo_220330

open Filter Topology Polynomial

/-- `S_f(B)`: the square-free natural numbers `t ≤ B` that are values `f(x)`, `x ∈ ℤ`. -/
def S (f : ℤ[X]) (B : ℝ) : Set ℕ :=
  {t : ℕ | (t : ℝ) ≤ B ∧ Squarefree t ∧ ∃ x : ℤ, f.eval x = t}

/-- `T_f(B)`: the natural numbers `t ≤ B` that are values `f(x)`, `x ∈ ℤ`. -/
def T (f : ℤ[X]) (B : ℝ) : Set ℕ :=
  {t : ℕ | (t : ℝ) ≤ B ∧ ∃ x : ℤ, f.eval x = t}

/-- For an irreducible cubic `f ∈ ℤ[X]` with no fixed square prime divisor, the relative density
`#S_f(B) / #T_f(B)` of square-free values among the positive values of `f` converges as `B → ∞`. -/
theorem main : ∀ f : ℤ[X], f.natDegree = 3 → Irreducible (f.map (Int.castRingHom ℚ)) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ^ 2 ∣ f.eval n)) →
    ∃ L : ℝ, Tendsto (fun B : ℝ => ((S f B).ncard : ℝ) / ((T f B).ncard : ℝ)) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_220330
