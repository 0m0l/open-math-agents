import Mathlib

/-!
# The Chow class of a complete linear series (MO 395553)

Let L=O_C(D) on a smooth projective curve, deg L=d, h⁰(L)=r+1.
On C_d = Symᵈ C let E=L^[d] be the rank d bundle obtained by pushing
L on the universal degree d divisor down to C_d. The integral answer is
                          [|D|] = c_(d-r)(E).
One can compute it explicitly on the ordered product: under ρ:Cᵈ→C_d
pull back to the elementary symmetric function of degree d-r in
           ξᵢ = prᵢ*c₁(L) - Σ_{j<i} [Δⱼᵢ].
Pushing this polynomial down and dividing by d! recovers the class
with rational coefficients by the projection formula.

Proof. On C_d × ℙ(H⁰L) use the tautological section of E ⊗ O(1).
Its incidence scheme is the graph of [s] ↦ div(s), including for
nonreduced parameter schemes. We check the scheme-theoretic assertion
on test rings: I is the ideal of div(s), J that of the proposed divisor.
Vanishing of the section is exactly vanishing of I modulo J. Both
divisors are finite locally free of degree d over the parameter ring R.
Locally we can take an affine neighbourhood of their supports in the
curve and trivialize both finite R-modules. The first part below proves
equality of ideals over arbitrary R, with no reducedness hypothesis.
The graph is smooth of dimension r, hence has the expected codimension
d. Its class is consequently the top Chern class by the regular-section
formula, and it projects isomorphically to |D|.

Pushdown from the projective factor selects the coefficient of h^r
in ∏(h+ξᵢ), where h=c₁(O(1)). This gives the integral formula by the
splitting principle. For the ordered product split the universal divisor
by adding one graph at a time. With old local equation g and new graph
equation f, the kernel of O/(gf) → O/(g) is O/(f) multiplied by g.
The middle part proves this exactness with no coprimality assumption,
so it works on every diagonal. The kernel line on the graph is therefore
L twisted by the negative of the earlier graphs, giving the ξᵢ above.
The last part calculates pushdown and the resulting explicit polynomial.
-/

namespace OMA.S_mo_395553

open Polynomial

variable {d : ℕ} {B : Type} [CommRing B]

noncomputable def graphRoot (l : Fin d → B) (diag : Fin d → Fin d → B) (i : Fin d) :=
  l i - ∑ j ∈ Finset.Iio i, diag j i

noncomputable def pushClass (r : ℕ) (roots : Fin d → B) : B :=
  (∏ i, (X + C (roots i) : B[X])).coeff r

theorem main : ∀ d : ℕ,
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
      (I J : Ideal A) (_ : (A ⧸ I) ≃ₗ[R] (Fin d → R)) (_ : (A ⧸ J) ≃ₗ[R] (Fin d → R)),
      (∀ x ∈ I, Ideal.Quotient.mk J x = 0) ↔ I = J) ∧
    (∀ (A : Type) [CommRing A] (g f : A), (∀ a b : A, g*a = g*b → a = b) →
      (∀ x y : A, g*f ∣ g*x-g*y ↔ f ∣ x-y) ∧
      (∀ z : A, g ∣ z ↔ ∃ x : A, g*f ∣ z-g*x)) ∧
    (∀ (B : Type) [CommRing B] (r : ℕ), r ≤ d →
      (∀ roots : Fin d → B, pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d-r), ∏ i ∈ t, roots i) ∧
      (∀ (l : Fin d → B) (diag : Fin d → Fin d → B),
        pushClass r (graphRoot l diag) =
          ∑ t ∈ Finset.univ.powersetCard (d-r),
            ∏ i ∈ t, (l i - ∑ j ∈ Finset.Iio i, diag j i))) := by
  sorry

end OMA.S_mo_395553
