import Mathlib

/-!
# The Baumslag–Solitar word from a comment: trivial only for `k = 1` as written

Source: https://mathoverflow.net/questions/260694 (no answers), comment by HJRW: "The standard
example occurs in the presentation complex of the `(1,2)`-Baumslag--Solitar group
`⟨a, b ∣ b a b⁻¹ = a²⟩`. The loop corresponding to the word `a⁻¹bᵏab⁻ᵏabᵏa⁻¹b⁻¹` is filled by a disk
with area of the order of `2ᵏ`."

Conventions. `BS12` is `PresentedGroup` on two generators `a = of 0`, `b = of 1` with the single
relator `b a b⁻¹ (a²)⁻¹`; `k : ℕ`.

Stated here: (1) the word as written, `a⁻¹ bᵏ a b⁻ᵏ a bᵏ a⁻¹ b⁻¹`, is trivial in `BS12` (so that
it is a loop that can be filled at all) if and only if `k = 1`: its exponent sum in `b` is
`k - 1`; (2) the word `a⁻¹ bᵏ a b⁻ᵏ a bᵏ a⁻¹ b⁻ᵏ`, with last letter `b⁻ᵏ` (presumably the intended
one, as in Bridson's example), is trivial for every `k`, since `bᵏ a b⁻ᵏ = a^(2^k)`.

Credit: @yhay81

Not stated: the filling area estimate (of order `2ᵏ`) and the question's main problem
(algorithmic construction of null-homotopies).
-/

namespace OMA.S_mo_260694

/-- The relator `b a b⁻¹ (a²)⁻¹` of `BS(1,2)`, with `a = of 0`, `b = of 1`. -/
def rel : FreeGroup (Fin 2) :=
  FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 2)⁻¹

/-- The Baumslag–Solitar group `BS(1,2) = ⟨a, b ∣ b a b⁻¹ = a²⟩`. -/
abbrev BS12 := PresentedGroup ({rel} : Set (FreeGroup (Fin 2)))

/-- The generator `a`. -/
def a : BS12 := PresentedGroup.of 0
/-- The generator `b`. -/
def b : BS12 := PresentedGroup.of 1

theorem main :
    (∀ k : ℕ, a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * b⁻¹ = 1 ↔ k = 1) ∧
    (∀ k : ℕ, a⁻¹ * b ^ k * a * (b ^ k)⁻¹ * a * b ^ k * a⁻¹ * (b ^ k)⁻¹ = 1) := by
  sorry

end OMA.S_mo_260694
