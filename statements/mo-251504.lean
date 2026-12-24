import Mathlib

/-!
# Hypersurface containing nondegenerate subvariety of same degree and large dimension

Source: https://mathoverflow.net/questions/251504
Credit: @SirMacke

Question, as the source states it: "Can a smooth hypersurface `X ⊂ ℙⁿ⁺¹_ℂ` of degree `d`
contain a nondegenerate variety `Z` with `dim(Z) > n/2` of degree `d`?"

Conventions:
* Projective space `ℙⁿ⁺¹_ℂ` has homogeneous coordinates `x₀, …, xₙ₊₁`, i.e. `Fin (n + 2)`.
  A projective algebraic set is encoded by its affine cone in `ℂⁿ⁺²`: the common zero set
  of a set `T` of homogeneous polynomials.
* `X = V(F)` with `F` homogeneous of degree `d ≥ 1`. Smoothness of `X` means the partial
  derivatives of `F` have no common zero in `ℂⁿ⁺²` other than the origin (in characteristic
  zero, Euler's formula then puts every such zero on `X`, so this is the Jacobian criterion).
* A variety is irreducible: the vanishing ideal of the cone of `Z` (the kernel of the
  evaluation map) is prime.
* `Z ⊆ X` means `F` vanishes on the cone of `Z`.
* `Z` is nondegenerate: it lies in no hyperplane, i.e. no nonzero linear form vanishes on it.
* Dimension and degree come from the Hilbert function `h(m)` of the homogeneous coordinate
  ring of `Z` (degree-`m` forms modulo those vanishing on `Z`). For large `m`, `h(m)` is a
  polynomial of degree `dim Z` with leading coefficient `deg Z / (dim Z)!`. So
  `h(m) / m^k → d / k!` with `d ≥ 1` says exactly that `dim Z = k` and `deg Z = d`.
* `Z` is a proper subvariety of `X` (`dim Z < n = dim X`). The source says so implicitly by
  talking about the codimension `r` of `Z` in `X` and the class of `Z` in `H^{2r}(X; ℤ)`.
  Without it the question is trivial: `Z = X` is nondegenerate of degree `d` and dimension
  `n > n/2` once `d ≥ 2` and `n ≥ 1`.

`main` states the positive answer: such `n`, `d`, `X` and `Z` exist.
-/

namespace OMA.S_mo_251504

open Filter Topology

/-- Evaluation of polynomials in `n + 2` variables on a set of points of `ℂⁿ⁺²`. -/
noncomputable def evaluationOn (n : ℕ) (S : Set (Fin (n + 2) → ℂ)) :
    MvPolynomial (Fin (n + 2)) ℂ →ₐ[ℂ] (S → ℂ) :=
  MvPolynomial.aeval (fun i x => x.1 i)

/-- The Hilbert function of the cone `S`: the dimension of the space of degree-`m` forms
restricted to `S`, i.e. degree-`m` forms modulo those vanishing on `S`. -/
noncomputable def hilbertFunction (n : ℕ) (S : Set (Fin (n + 2) → ℂ)) (m : ℕ) : ℕ :=
  Module.finrank ℂ
    (((evaluationOn n S).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ m).subtype).range)

/-- The common zero set in `ℂⁿ⁺²` of a set of polynomials. -/
def zeroLocus (n : ℕ) (T : Set (MvPolynomial (Fin (n + 2)) ℂ)) : Set (Fin (n + 2) → ℂ) :=
  {x | ∀ f ∈ T, MvPolynomial.eval x f = 0}

theorem main :
    ∃ (n d : ℕ) (F : MvPolynomial (Fin (n + 2)) ℂ)
      (T : Set (MvPolynomial (Fin (n + 2)) ℂ)) (k : ℕ),
      -- `X = V(F)` is a smooth hypersurface of degree `d`
      1 ≤ d ∧ F.IsHomogeneous d ∧
      (∀ x : Fin (n + 2) → ℂ,
        (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i F) = 0) → x = 0) ∧
      -- `Z = V(T)` is a projective variety (irreducible)
      (∀ f ∈ T, ∃ e : ℕ, f.IsHomogeneous e) ∧
      (RingHom.ker (evaluationOn n (zeroLocus n T)).toRingHom).IsPrime ∧
      -- `Z ⊆ X`
      (∀ x ∈ zeroLocus n T, MvPolynomial.eval x F = 0) ∧
      -- `Z` is nondegenerate: no nonzero linear form vanishes on `Z`
      (∀ ℓ ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ 1,
        (∀ x ∈ zeroLocus n T, MvPolynomial.eval x ℓ = 0) → ℓ = 0) ∧
      -- `dim Z = k` with `n / 2 < k < n`, and `deg Z = d`
      n < 2 * k ∧ k < n ∧
      Tendsto (fun m : ℕ => (hilbertFunction n (zeroLocus n T) m : ℝ) / (m : ℝ) ^ k)
        atTop (𝓝 ((d : ℝ) / (k.factorial : ℝ))) := by
  sorry

end OMA.S_mo_251504
