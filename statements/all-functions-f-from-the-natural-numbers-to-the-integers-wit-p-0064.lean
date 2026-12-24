import Mathlib

/-!
# All functions f from the natural numbers to the integers with f(x+f(y))² = f(x²) + 2f(x|f(y)|) + f(y²)

Source: https://diendantoanhoc.org/topic/195019-f2xfyfx22fxfyfy2/
Credit: @SkylerIreland

Let `ℕ = {0, 1, 2, …}`. Find all functions `f : ℕ → ℤ` such that for all `x, y ∈ ℕ` with
`x + f(y) ∈ ℕ`,
`f(x + f(y))² = f(x²) + 2 f(x |f(y)|) + f(y²)`.
The functions `f(x) = x`, `f ≡ 0` and `f ≡ 4` are solutions. Are there any others? (Posted on the
Vietnamese forum Diễn đàn Toán học; a partial solution there shows that if `f(a) = 0` for some
`a ∈ ℕ`, then `f` is the identity or the zero function.)

The statement asserts that there are no others: the solutions are exactly these three. A disproof
exhibits a further solution. `x + f(y) ∈ ℕ` is `0 ≤ (x : ℤ) + f y`, and `f` is then evaluated at the
natural number `x + f(y)`; `|f(y)|` is `(f y).natAbs`.
-/

namespace OMA.S_all_functions_f_from_the_natural_numbers_to_the_integers_wit_p_0064

/-- `f` satisfies the equation for all `x, y ∈ ℕ` with `x + f(y) ∈ ℕ`. -/
def Satisfies (f : ℕ → ℤ) : Prop :=
  ∀ x y : ℕ, 0 ≤ (x : ℤ) + f y →
    f ((x : ℤ) + f y).toNat ^ 2 = f (x ^ 2) + 2 * f (x * (f y).natAbs) + f (y ^ 2)

theorem main : ∀ f : ℕ → ℤ,
    Satisfies f ↔ (f = fun x : ℕ => (x : ℤ)) ∨ (f = fun _ : ℕ => (0 : ℤ)) ∨ (f = fun _ : ℕ => (4 : ℤ)) := by
  sorry

end OMA.S_all_functions_f_from_the_natural_numbers_to_the_integers_wit_p_0064
