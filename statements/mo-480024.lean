import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Segre/Hadamard product of ℕ-graded monoids and graded homomorphisms

Source: https://mathoverflow.net/questions/480024 (question body: "Let
M = ⨆_{p ≥ 0} M_p ... N = ⨆_{p ≥ 0} N_p be graded monoids. Then
⨆_{p ≥ 0} M_p × N_p is a graded monoid again and suppose we have a
homomorphism of graded monoids φ : ⨆ M_p × N_p → ⨆ N_p. Explicitly this means
that for any p ≥ 0 we have a map φ_p : M_p × N_p → N_p, which satisfies
φ_{p₁+p₂}(m₁ m₂, n₁ n₂) = φ_{p₁}(m₁, n₁) φ_{p₂}(m₂, n₂)").

We model an `ℕ`-graded monoid as a monoid `M` equipped with a grading
homomorphism `degM : M →* Additive ℕ` (so the degree-`p` piece is
`{m : M | degM m = Additive.ofMul p}`). We prove:
1. the fibered product `{x : M × N | degM x.1 = degN x.2}` forms a submonoid
   `S : Submonoid (M × N)` carrying a grading homomorphism `degS : S →* Additive ℕ`
   agreeing with `degM ∘ Prod.fst` and `degN ∘ Prod.snd`;
2. every degree-preserving monoid homomorphism `φ : S →* N`
   (`∀ x : S, degN (φ x) = degS x`) preserves each homogeneous component and
   satisfies `φ (m₁ * m₂, n₁ * n₂) = φ (m₁, n₁) * φ (m₂, n₂)`.

Credit: @yhay81

Not stated: literature references or operadic interpretations of this
graded-monoid action construction.
-/

namespace OMA.S_mo_480024

/-- The fibered (Segre/Hadamard) product of two `ℕ`-graded monoids is a
submonoid of `M × N` with a natural `ℕ`-grading, and every degree-preserving
homomorphism `S →* N` restricts to homogeneous maps satisfying the graded
multiplicativity identity. -/
theorem main :
    ∀ (M N : Type) [Monoid M] [Monoid N]
      (degM : M →* Multiplicative ℕ) (degN : N →* Multiplicative ℕ),
      ∃ (S : Submonoid (M × N)) (degS : S →* Multiplicative ℕ),
        (∀ x : M × N, x ∈ S ↔ degM x.1 = degN x.2) ∧
        (∀ x : S, degS x = degM x.1.1 ∧ degS x = degN x.1.2) ∧
        (∀ (φ : S →* N), (∀ x : S, degN (φ x) = degS x) →
          ∀ (p₁ p₂ : ℕ) (m₁ m₂ : M) (n₁ n₂ : N)
            (hm₁ : degM m₁ = Multiplicative.ofAdd p₁) (hn₁ : degN n₁ = Multiplicative.ofAdd p₁)
            (hm₂ : degM m₂ = Multiplicative.ofAdd p₂) (hn₂ : degN n₂ = Multiplicative.ofAdd p₂),
            ∃ (h₁ : (m₁, n₁) ∈ S) (h₂ : (m₂, n₂) ∈ S) (h₁₂ : (m₁ * m₂, n₁ * n₂) ∈ S),
              degN (φ ⟨(m₁, n₁), h₁⟩) = Multiplicative.ofAdd p₁ ∧
              degN (φ ⟨(m₁ * m₂, n₁ * n₂), h₁₂⟩) = Multiplicative.ofAdd (p₁ + p₂) ∧
              φ ⟨(m₁ * m₂, n₁ * n₂), h₁₂⟩ = φ ⟨(m₁, n₁), h₁⟩ * φ ⟨(m₂, n₂), h₂⟩) := by
  sorry

end OMA.S_mo_480024
