import Mathlib

/-!
# Kummer Surface Gysin Sequence for `Br(ℙ³ - K)[2]` and Constant-Algebra Ambiguity

Source: https://mathoverflow.net/questions/506620 (question body studying a
2-torsion Brauer class `α ∈ Br(ℙ³ - K)[2]` ramified along a Kummer surface
`K ⊂ ℙ³`; comment `[0]` writing the Gysin sequence
`Br(ℙ³)[2] → Br(ℙ³ - K)[2] → H¹(K^sm, ℤ/2) → H³(ℙ³, ℤ/2)` and noting that
uniqueness requires trivial constant Brauer group `Br(k)[2] = 0`).

This statement formalizes three exact homological-algebra pillars directly from
the question and comment `[0]`:

1. **Exact Gysin isomorphism criterion (`Br(ℙ³ - K)[2] ≃+ H¹(K^sm, ℤ/2)`):**
   given an exact sequence of abelian groups `B₀ →^i B →^r H₁ →^δ H₃`, if
   `B₀` is subsingleton (`Br(ℙ³)[2] = Br(ℂ)[2] = 0`) and `H₃` is subsingleton
   (`H³(ℙ³, ℤ/2) = 0`), then the residue map `r : B →+ H₁` is a **bijection**
   (giving a unique 2-torsion Brauer class for each double cover of `K^sm`!).
2. **Exact constant-algebra coset fiber (comment `[0]`):**
   over an arbitrary field `k` where `B₀ = Br(k)[2]` may be nonzero, two classes
   `α₁, α₂ ∈ B` have the **same** residue `r α₁ = r α₂` **iff** they differ by
   a constant Brauer class (`∃ β ∈ B₀, α₁ - α₂ = i β`) — explaining why `α` is
   only unique up to translation by `i(Br(k)[2])`!
3. **2-torsion preservation under exact homomorphisms and residue vanishing:**
   if `2 • β = 0` for all `β ∈ H₁` and `i.range = r.ker`, then every class
   `α ∈ B` satisfies `2 • α ∈ i.range` (and when `B₀ = 0`, `2 • α = 0`!).
   Furthermore, if `α` is unramified along a divisor (`r_E α = 0`), then `α`
   lies in the unramified subgroup `r_E.ker` (functorial under birational
   pullback `Br(K(U)) = Br(K(Y))`).

What is not formalized: étale cohomology / purity Gysin sequences for singular
Kummer surfaces or ramification along the exceptional divisor of `Bl_C ℙ³`.

Credit: @yhay81
-/

namespace OMA.S_mo_506620

theorem main :
    (∀ (B₀ B H₁ H₃ : Type) [AddCommGroup B₀] [AddCommGroup B] [AddCommGroup H₁] [AddCommGroup H₃]
        (i : B₀ →+ B) (r : B →+ H₁) (δ : H₁ →+ H₃),
      (∀ x : B, r x = 0 ↔ x ∈ i.range) →
      (∀ y : H₁, δ y = 0 ↔ y ∈ r.range) →
      (Subsingleton B₀ → Subsingleton H₃ → Function.Bijective r) ∧
      (∀ x₁ x₂ : B, r x₁ = r x₂ ↔ ∃ b : B₀, x₁ - x₂ = i b)) ∧
    (∀ (B₀ B H₁ : Type) [AddCommGroup B₀] [AddCommGroup B] [AddCommGroup H₁]
        (i : B₀ →+ B) (r : B →+ H₁),
      (∀ x : B, r x = 0 ↔ x ∈ i.range) →
      (∀ y : H₁, 2 • y = 0) →
      (∀ x : B, 2 • x ∈ i.range) ∧
      (Subsingleton B₀ → ∀ x : B, 2 • x = 0)) ∧
    (∀ (B₀ B H₁ : Type) [AddCommGroup B₀] [AddCommGroup B] [AddCommGroup H₁]
        (i : B₀ →+ B) (r : B →+ H₁),
      (∀ x : B, r x = 0 ↔ x ∈ i.range) →
      (∀ y : H₁, y ∈ r.range → ∀ b : B₀, ∀ x : B, r x = y → r (x + i b) = y)) := by
  sorry

end OMA.S_mo_506620
