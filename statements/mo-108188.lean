import Mathlib

/-!
# Tensorial decomposition of B(H)

Source: https://mathoverflow.net/questions/108188
Asker: TrzyTrypy
Credit: @evnsnclr

For an arbitrary infinite-dimensional Hilbert space H, do there exist infinite-dimensional
Banach algebras A and B whose completed projective tensor product is isomorphic to B(H)
as a Banach algebra?

The opening sentence identifies B(H) as a C*/W*-algebra. Accordingly, H and the algebras
are complex. H is complete, with no separability restriction. The next sentence permits
forgetting the involution, so the isomorphism is complex-linear, multiplicative, bounded
and boundedly invertible. The existence question specifies infinite dimension for both
factors. We use the convention that Banach algebras may be nonunital, following the
unqualified wording of that question. The factors and H are taken in the same universe.
Each factor embeds linearly into the algebraic tensor product by tensoring with a nonzero
element of the other factor, so in any proposed decomposition both factors can be resized
into the universe of B(H).

In the existence question, projective tensor product means completion for the infimum
of the costs of finite elementary-tensor decompositions. The product on elementary
tensors is `(a ⊗ b) * (a' ⊗ b') = (a * a') ⊗ (b * b')`. An isomorphism from the
completion is encoded by its multiplicative linear restriction to the algebraic tensor
product, with dense range and two-sided norm bounds. The bounds extend the map and its
inverse to the completions. The target B(H) already has its complete operator norm.

Not stated here: The last paragraph asks about other reasonable crossnorms. This statement
uses the projective norm specified in the central question.

Controls run in Python. For the finite-dimensional comparison M₂ ⊗ M₃ → M₆, all 36
Kronecker matrix units and all 1296 products matched the target matrix units and their
composition. A sample simple tensor satisfied the product operator-norm formula. For
two copies of ℂ² with the ℓ¹ norm, a sample simple tensor had equal entrywise ℓ¹ and
factor-product costs. A sample two-term tensor had entrywise and matrix-unit costs
34.13346150, below its two-term cost 40.10538570. The triangle inequality gives the
entrywise lower bound for every decomposition in this ℓ¹ control.

Ozawa gives a negative answer at https://mathoverflow.net/questions/108188#comment-401459.
The projective case admits a refutation route using the Dvoretzky–Rogers ellipsoid lemma.
On finite-dimensional real subspaces of the two duals, it gives families with uniform
Euclidean upper estimates and individual norms bounded below. For the required ellipsoid
estimate, use a determinant-maximizing contraction from Euclidean space and perturb it
by `(1 - t) I + 2t P`, where `P` projects orthogonally onto the unused directions.
Pairing the families yields signed sums of tensor functionals bounded uniformly in the
length. In B(H),
testing against products of `1 + (i εⱼ / √n) Tⱼ` for self-adjoint contractions `Tⱼ`
gives a lower bound growing as `√n`. As a control, all eight signed products for the
three Pauli matrices met the operator-norm bound, and their signed averages matched
`i Tⱼ / √3`.
-/

namespace OMA.S_mo_108188

open scoped BigOperators TensorProduct

universe u

structure ComplexBanachAlgebra where
  Carrier : Type u
  [normedRing : NonUnitalNormedRing Carrier]
  [normedSpace : NormedSpace ℂ Carrier]
  [scalarTower : IsScalarTower ℂ Carrier Carrier]
  [smulComm : SMulCommClass ℂ Carrier Carrier]
  [complete : CompleteSpace Carrier]

instance (A : ComplexBanachAlgebra) : NonUnitalNormedRing A.Carrier := A.normedRing
instance (A : ComplexBanachAlgebra) : NormedSpace ℂ A.Carrier := A.normedSpace
instance (A : ComplexBanachAlgebra) : IsScalarTower ℂ A.Carrier A.Carrier := A.scalarTower
instance (A : ComplexBanachAlgebra) : SMulCommClass ℂ A.Carrier A.Carrier := A.smulComm
instance (A : ComplexBanachAlgebra) : CompleteSpace A.Carrier := A.complete

/-- The projective norm on the algebraic tensor product of two complex normed spaces. -/
noncomputable def projectiveNorm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (t : A ⊗[ℂ] B) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
    (∑ j, a j ⊗ₜ[ℂ] b j) = t ∧ r = ∑ j, ‖a j‖ * ‖b j‖}

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬ FiniteDimensional ℂ H →
      ∃ (A B : ComplexBanachAlgebra.{u}),
        ¬ FiniteDimensional ℂ A.Carrier ∧ ¬ FiniteDimensional ℂ B.Carrier ∧
        ∃ f : (A.Carrier ⊗[ℂ] B.Carrier) →ₙₐ[ℂ] (H →L[ℂ] H),
          DenseRange f ∧ ∃ C : ℝ, 0 < C ∧ ∀ t,
            projectiveNorm t ≤ C * ‖f t‖ ∧ ‖f t‖ ≤ C * projectiveNorm t := by
  sorry

end OMA.S_mo_108188
