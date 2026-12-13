import Mathlib

/-!
# Character table of a group determines the set of commutators of the group

Source: https://mathoverflow.net/questions/267199
Credit: @Andyi955

Let `G` be a finite group, and write `[x, y] = x⁻¹ * y⁻¹ * x * y` for the commutator of `x` and
`y` in `G`. Let `Irr(G)` denote the set of irreducible complex characters of `G`.

The MathOverflow question asks to prove the two Frobenius character-table criteria for commutators:

(A) For any `g, x ∈ G`, `g` is conjugate to `[x, y]` for some `y ∈ G` if and only if
`∑_{χ ∈ Irr(G)} |χ(x)|² * star (χ(g)) / χ(1) ≠ 0`.

(B) For any `g ∈ G`, `g = [x, y]` for some `x, y ∈ G` if and only if
`∑_{χ ∈ Irr(G)} χ(g) / χ(1) ≠ 0`.

## Encoding

* `irrCharacters G` is the set of characters `V.character : G → ℂ` of simple (irreducible)
  finite-dimensional complex representations `V : FDRep ℂ G`. For a finite group `G`, this set is
  finite and in bijection with the isomorphism classes of irreducible complex representations of
  `G`.
* The finite sums over `Irr(G)` are written with Mathlib's `finsum` (`∑ᶠ`), avoiding any proof of
  finiteness inside the statement file.
* The commutator convention matches the question verbatim: `x⁻¹ * y⁻¹ * x * y`.
* Complex conjugation on `ℂ` is `star`, and `|χ(x)|²` is `(‖χ x‖ : ℂ) ^ 2`.
-/

namespace OMA.S_mo_267199

/-- The set of irreducible complex characters of a group `G`, defined as the characters of simple
finite-dimensional complex representations of `G`. -/
def irrCharacters (G : Type) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (V : FDRep ℂ G), CategoryTheory.Simple V ∧ V.character = χ}

/-- **Frobenius character-table criteria for commutators (MO 267199)**:
(A) For every finite group `G` and `g, x : G`, `g` is conjugate to `x⁻¹ * y⁻¹ * x * y` for some
`y : G` if and only if `∑ᶠ χ : irrCharacters G, ((‖χ.1 x‖ : ℂ) ^ 2 * star (χ.1 g)) / χ.1 1 ≠ 0`.
(B) For every finite group `G` and `g : G`, `g = x⁻¹ * y⁻¹ * x * y` for some `x, y : G` if and
only if `∑ᶠ χ : irrCharacters G, χ.1 g / χ.1 1 ≠ 0`. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (g : G),
      (∀ x : G,
        (∃ y : G, IsConj g (x⁻¹ * y⁻¹ * x * y)) ↔
          (∑ᶠ χ : irrCharacters G, ((‖χ.1 x‖ : ℂ) ^ 2 * star (χ.1 g)) / χ.1 1) ≠ 0) ∧
      ((∃ x y : G, g = x⁻¹ * y⁻¹ * x * y) ↔
        (∑ᶠ χ : irrCharacters G, χ.1 g / χ.1 1) ≠ 0) := by
  sorry

end OMA.S_mo_267199
