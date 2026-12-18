import Mathlib

/-!
# The symmetric square of x ↦ x² is not étale: a fibre with three points

Source: https://mathoverflow.net/questions/194242, comment (score 3) by abx on the question (which
has no answer). The question asked whether f^{[n]} : X^{[n]} → Y^{[n]} is étale for an étale map
f of smooth curves; the comment: "This is obviously false. Say f has degree 2, and
f^{-1}(y) = {x_1, x_2}; then the fiber of f^{[2]} above (y, y) consists of 3 points (x_1, x_1),
(x_2, x_2) and (x_1, x_2), while f^{[2]} has degree 4." (The asker then edited the question.)
The comment's computation is stated here for the concrete étale map f : G_m → A¹, x ↦ x², over
a field k with 2 ≠ 0.

Conventions: Sym² A¹ is identified with A² through the elementary symmetric functions
(e_1, e_2) = (x_1 + x_2, x_1 x_2). In these coordinates f^{[2]} is
F(e_1, e_2) = (e_1² - 2e_2, e_2²), since x_1² + x_2² = (x_1 + x_2)² - 2x_1x_2. Stated: (1) this
formula; (2) for a ≠ 0 and y = a² (with f⁻¹(y) = {a, -a}), the fibre of F over the point
(y, y) = (2a², a⁴) of Sym² A¹ is exactly the three images (2a, a²), (-2a, a²), (0, -a²) of
{a, a}, {-a, -a}, {a, -a}, and these three points are distinct.

Credit: @yhay81

Not stated: that F has degree 4 (the generic fibre count), étaleness itself, and the edited
question on smoothness of X^{[n]}.
-/

namespace OMA.S_mo_194242

/-- f^{[2]} for f(x) = x², in the coordinates (e_1, e_2) = (x_1 + x_2, x_1 x_2). -/
def F {k : Type} [Field k] (e : k × k) : k × k := (e.1 ^ 2 - 2 * e.2, e.2 ^ 2)

theorem main : ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
    (∀ x1 x2 : k, F (x1 + x2, x1 * x2) = (x1 ^ 2 + x2 ^ 2, x1 ^ 2 * x2 ^ 2)) ∧
    ∀ a : k, a ≠ 0 →
      {e : k × k | F e = (2 * a ^ 2, a ^ 4)} = {(2 * a, a ^ 2), (-2 * a, a ^ 2), (0, -a ^ 2)} ∧
      (2 * a, a ^ 2) ≠ (-2 * a, a ^ 2) ∧ (2 * a, a ^ 2) ≠ (0, -a ^ 2) ∧
      (-2 * a, a ^ 2) ≠ (0, -a ^ 2) := by
  sorry

end OMA.S_mo_194242
