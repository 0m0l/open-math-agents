import Mathlib

/-!
# Extended affine equivalence classes of Timpanella’s permutation trinomials

Source: https://arxiv.org/html/2606.08809v1#S5
Credit: @SkylerIreland

Conjecture 5.11 of M. Timpanella, *A complete characterization of a family of permutation
trinomials over 𝔽_{p²}*, arXiv:2606.08809v1 (2026). Assume `λ₁, λ₂ ∈ 𝔽_p^*`. For every odd prime
`p ≥ 11`, the permutation polynomials
`f_{λ₁,λ₂}(x) = x^(p²-p+1) + λ₁ x^(p²) + λ₂ x^(2p-1)` of `𝔽_{p²}` (classified in Theorem 1.1 and,
for coefficients in `𝔽_p`, Corollary 5.8) fall into exactly two EA-equivalence classes: one
class consists of the two special pairs `(-3, 1)` and `(3, -1)`, the other contains all the
remaining admissible pairs. A pair is admissible when `f_{λ₁,λ₂}` permutes `𝔽_{p²}`.

EA-equivalence (Remark 5.10): maps `F, G : 𝔽_{p²} → 𝔽_{p²}` are EA-equivalent if
`G = L₁ ∘ F ∘ L₂ + L₃` for affine permutations `L₁, L₂` of `𝔽_{p²}` and an affine map `L₃`.
The paper does not name the field over which these maps are affine; we take the standard
reading of the works it cites (Carlet–Charpin–Zinoviev, Pott–Zhou): affine over the prime field
`𝔽_p`, viewing `𝔽_{p²}` as a 2-dimensional `𝔽_p`-vector space. The differential spectrum the
paper computes in Remark 5.10 is invariant under exactly this relation.

Exactly two classes is stated as three facts: both special pairs are admissible, some other
admissible pair exists, and two admissible pairs give EA-equivalent maps if and only if both or
neither of them is special.
-/

namespace OMA.S_timpanella_permutation_trinomial_ea_classes

/-- `f_{a,b}(x) = x^(p²-p+1) + a x^(p²) + b x^(2p-1)` as a map of `𝔽_{p²} = GaloisField p 2`,
for coefficients `a b ∈ 𝔽_p = ZMod p` embedded in `𝔽_{p²}`. -/
noncomputable def trinomial (p : ℕ) [Fact p.Prime] (a b : ZMod p) (x : GaloisField p 2) :
    GaloisField p 2 :=
  x ^ (p ^ 2 - p + 1) + algebraMap (ZMod p) (GaloisField p 2) a * x ^ (p ^ 2)
    + algebraMap (ZMod p) (GaloisField p 2) b * x ^ (2 * p - 1)

/-- A pair `(a, b) ∈ 𝔽_p^* × 𝔽_p^*` is admissible if `f_{a,b}` permutes `𝔽_{p²}`. -/
def Admissible (p : ℕ) [Fact p.Prime] (a b : ZMod p) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ Function.Bijective (trinomial p a b)

/-- EA-equivalence over the prime field: `G = A₁ ∘ F ∘ A₂ + A₃` with `A₁, A₂` affine
permutations and `A₃` an affine map of `𝔽_{p²}`, all of them `𝔽_p`-affine. -/
def EAEquivalent (p : ℕ) [Fact p.Prime] (F G : GaloisField p 2 → GaloisField p 2) : Prop :=
  ∃ (A₁ A₂ : GaloisField p 2 ≃ᵃ[ZMod p] GaloisField p 2)
    (A₃ : GaloisField p 2 →ᵃ[ZMod p] GaloisField p 2),
    ∀ x, G x = A₁ (F (A₂ x)) + A₃ x

/-- The two special pairs `(-3, 1)` and `(3, -1)`. -/
def Special (p : ℕ) (a b : ZMod p) : Prop :=
  (a = -3 ∧ b = 1) ∨ (a = 3 ∧ b = -1)

theorem main : ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p →
    (Admissible p (-3) 1 ∧ Admissible p 3 (-1)) ∧
    (∃ a b : ZMod p, Admissible p a b ∧ ¬ Special p a b) ∧
    (∀ a b a' b' : ZMod p, Admissible p a b → Admissible p a' b' →
      (EAEquivalent p (trinomial p a b) (trinomial p a' b') ↔
        (Special p a b ↔ Special p a' b'))) := by
  sorry

end OMA.S_timpanella_permutation_trinomial_ea_classes
