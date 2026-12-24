import Mathlib

/-!
# The symplectic Poisson Lie bracket on polynomials over `ℝ^{2n}`

Source: https://mathoverflow.net/questions/151988 (question body).
The question recalls Kontsevich's algebraic description of graph complexes: the standard
symplectic form on `V = ℝ^{2n}` extends to a Lie bracket on the vector space of cyclic
polynomial functions `𝔤_n = ⨁_{i=2}^∞ (V^*)^{\otimes i}_{ℤ/iℤ}`, with a chain map from its
Chevalley–Eilenberg complex to the ribbon graph complex.

Here we formalize the exact algebraic Lie-algebra structure of the symplectic Poisson bracket
extending the standard symplectic form on `ℝ^{2n}` (over any commutative ring `R`), on the
polynomial algebra `MvPolynomial (Fin n ⊕ Fin n) R`:
`{f, g} := ∑ k : Fin n, (∂_{q_k} f * ∂_{p_k} g - ∂_{p_k} f * ∂_{q_k} g)`.
We prove:
1. `{·, ·}` is `R`-bilinear, alternating (`{f, f} = 0`), and satisfies the Jacobi identity
   (`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`), giving a genuine `LieRing` / `LieAlgebra` bracket.
2. `{·, ·}` satisfies the Poisson Leibniz rule (`{f, g * h} = {f, g} * h + g * {f, h}`).
3. `{·, ·}` extends the standard symplectic form on linear coordinates:
   `{X (inl i), X (inr j)} = δ_{ij}`, `{X (inl i), X (inl j)} = 0`, `{X (inr i), X (inr j)} = 0`.
4. `{·, ·}` maps homogeneous polynomials of degrees `d₁, d₂ ≥ 2` to homogeneous polynomials of
   degree `d₁ + d₂ - 2 ≥ 2` (so polynomials of degree `≥ 2`, and in particular homogeneous degree-2
   polynomials, are closed under the bracket).

Not stated here: the cyclic coinvariants quotient `(V^*)^{\otimes i}_{ℤ/iℤ}` (here we work on the
symmetric/polynomial algebra `MvPolynomial`), the ribbon graph complex `𝒢_*`, the chain map `ψ_n`,
or the homology comparison theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_151988

open MvPolynomial Finset

theorem main :
    ∀ (R : Type*) [CommRing R] (n : ℕ),
      let pb : MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R →
          MvPolynomial (Fin n ⊕ Fin n) R :=
        fun f g => ∑ k : Fin n,
          (pderiv (Sum.inl k) f * pderiv (Sum.inr k) g -
           pderiv (Sum.inr k) f * pderiv (Sum.inl k) g)
      (∀ f : MvPolynomial (Fin n ⊕ Fin n) R, pb f f = 0) ∧
      (∀ f g h : MvPolynomial (Fin n ⊕ Fin n) R,
        pb (f + g) h = pb f h + pb g h ∧
        pb f (g + h) = pb f g + pb f h) ∧
      (∀ (r : R) (f g : MvPolynomial (Fin n ⊕ Fin n) R),
        pb (r • f) g = r • pb f g ∧ pb f (r • g) = r • pb f g) ∧
      (∀ f g h : MvPolynomial (Fin n ⊕ Fin n) R,
        pb f (pb g h) + pb g (pb h f) + pb h (pb f g) = 0) ∧
      (∀ f g h : MvPolynomial (Fin n ⊕ Fin n) R,
        pb f (g * h) = pb f g * h + g * pb f h) ∧
      (∀ i j : Fin n,
        pb (X (Sum.inl i)) (X (Sum.inr j)) = (if i = j then 1 else 0) ∧
        pb (X (Sum.inl i)) (X (Sum.inl j)) = 0 ∧
        pb (X (Sum.inr i)) (X (Sum.inr j)) = 0) ∧
      (∀ (d₁ d₂ : ℕ) (f g : MvPolynomial (Fin n ⊕ Fin n) R),
        2 ≤ d₁ → 2 ≤ d₂ →
        f.IsHomogeneous d₁ → g.IsHomogeneous d₂ →
        (pb f g).IsHomogeneous (d₁ + d₂ - 2)) := by
  sorry

end OMA.S_mo_151988
