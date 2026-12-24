import Mathlib

/-!
# Holomorphic homomorphisms of complex reductive algebraic groups

Source: https://mathoverflow.net/questions/288517
Asked by Sasha.
Credit: @evnsnclr

Every holomorphic group homomorphism between complex reductive algebraic groups
is an algebraic morphism. This is the assertion for which Sasha asks for a hint
or reference. The comment at
https://mathoverflow.net/questions/288517#comment714464_288517
reduces to the connected case and cites Conrad, *Reductive Group Schemes*,
Proposition D.2.1 (https://math.stanford.edu/~conrad/papers/luminysga3smf.pdf#page=366).

The phrase complex reductive algebraic groups is interpreted as linear algebraic
groups over ℂ with reductive identity component, allowing disconnected groups
as in the comment's reduction to the connected case. We use faithful closed
matrix realizations of both groups in arbitrary finite sizes. The matrix and
inverse matrix entries are affine coordinates. The unipotent radical of the
identity component is characteristic in that component and normal in the
whole group. Thus reductivity is expressed by the absence of a nontrivial
connected normal algebraic subgroup consisting of unipotent matrices.
Connectedness of complex algebraic subgroups can be tested in the complex
topology.

Holomorphic means that the target coordinates locally extend to complex
differentiable functions on open neighborhoods in the source affine space.
This is the local extension description of holomorphic maps on the complex
submanifold of points of a smooth complex algebraic group. Algebraic means
that every target coordinate is regular on the affine source, expressed by a
polynomial in the source's matrix and inverse matrix entries.

For 25 products of upper and lower elementary unipotent matrices in SL₂(ℂ),
we checked determinant one, compared the adjugate with the product of the
inverse factors in reverse order, and checked the coordinate polynomials for
the inclusion into GL₂(ℂ) against the entries of the matrix and its inverse.
The torus controls compared Laurent evaluations with scalar powers of
exponents −2, 0 and 3 at five nonzero complex points. At the 25 pairs of those
points they compared the polynomials with a conjugate of
`diag(x/y, y²/x)` and its inverse, with absolute tolerance `10⁻¹⁰`.
The trivial groups are included.
-/

namespace OMA.S_mo_288517

abbrev ComplexGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ

abbrev CoordinateIndex (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

abbrev CoordinateSpace (n : ℕ) := CoordinateIndex n → ℂ

def coordinates {n : ℕ} (g : ComplexGL n) : CoordinateSpace n
  | Sum.inl (i, j) => g i j
  | Sum.inr (i, j) => g⁻¹ i j

def IsPolynomialZeroLocus {n : ℕ} (X : Set (CoordinateSpace n)) : Prop :=
  ∃ equations : Set (MvPolynomial (CoordinateIndex n) ℂ),
    X = {z | ∀ p ∈ equations, MvPolynomial.eval z p = 0}

def IsUnipotent {n : ℕ} (g : ComplexGL n) : Prop :=
  ((g : Matrix (Fin n) (Fin n) ℂ) - 1) ^ n = 0

def IsReductiveAlgebraic {n : ℕ} (G : Subgroup (ComplexGL n)) : Prop :=
  IsPolynomialZeroLocus (Set.range fun g : G => coordinates g.val) ∧
    ∀ K : Subgroup G, K.Normal →
      IsPolynomialZeroLocus (Set.range fun k : K => coordinates k.val.val) →
      IsConnected (Set.range fun k : K => coordinates k.val.val) →
      (∀ k : K, IsUnipotent k.val.val) →
      K = ⊥

def IsHolomorphic {r n : ℕ} {G : Subgroup (ComplexGL r)} {H : Subgroup (ComplexGL n)}
    (f : G → H) : Prop :=
  ∀ g : G, ∃ U : Set (CoordinateSpace r), IsOpen U ∧ coordinates g.val ∈ U ∧
    ∃ F : CoordinateSpace r → CoordinateSpace n, DifferentiableOn ℂ F U ∧
      ∀ x : G, coordinates x.val ∈ U → F (coordinates x.val) = coordinates (f x).val

def IsAlgebraic {r n : ℕ} {G : Subgroup (ComplexGL r)} {H : Subgroup (ComplexGL n)}
    (f : G → H) : Prop :=
  ∀ i : CoordinateIndex n, ∃ p : MvPolynomial (CoordinateIndex r) ℂ,
    ∀ g : G, MvPolynomial.eval (coordinates g.val) p = coordinates (f g).val i

theorem main :
    ∀ {r n : ℕ} (G : Subgroup (ComplexGL r)) (H : Subgroup (ComplexGL n))
      (f : G →* H), IsReductiveAlgebraic G → IsReductiveAlgebraic H →
      IsHolomorphic f → IsAlgebraic f := by
  sorry

end OMA.S_mo_288517
