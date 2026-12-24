import Mathlib

/-!
# Finite interval covers for one-parameter modules
Source: Vladimir Konyshev, 1-Parameter Modules over Finite-Dimensional Local Algebras,
Conjecture 1, https://arxiv.org/abs/2612.14763v1
Credit: @asieke
-/

namespace OMA.S_one_parameter_module_pencils

open Module

universe u v w

variable (K : Type u) (A : Type v) (M : Type w)
  [Field K] [CommRing A] [Algebra K A] [AddCommGroup M]
  [Module K M] [Module A M] [IsScalarTower K A M]

/-- The points of the variety of invariant subspaces of dimension d. -/
abbrev Stratum (d : ℕ) := {N : Submodule A M // finrank K (N.restrictScalars K) = d}

/-- Present a subspace by a projection onto it along any complementary subspace.
Equivalently this is an idempotent endomorphism with image the given subspace. -/
structure Presentation (d : ℕ) where
  pt : Stratum K A M d
  proj : M →ₗ[K] M
  mem : ∀ x : M, proj x ∈ pt.val
  fix : ∀ x ∈ pt.val, proj x = x

variable [FiniteDimensional K M]

/-- The Zariski topology on the affine space of endomorphisms, in linear coordinates. -/
noncomputable def asPoint (P : M →ₗ[K] M) :
    PrimeSpectrum (MvPolynomial (Fin (finrank K (M →ₗ[K] M))) K) :=
  ⟨RingHom.ker (MvPolynomial.eval ((finBasis K (M →ₗ[K] M)).repr P)), RingHom.ker_isPrime _⟩

/-- The usual Grassmannian Zariski topology via the projection presentation.
The map from rank-d idempotents to their images has regular local sections over
the standard charts, given by projection parallel to the complementary coordinates. -/
noncomputable instance stratumTopology (d : ℕ) : TopologicalSpace (Stratum K A M d) :=
  @TopologicalSpace.coinduced (Presentation K A M d) (Stratum K A M d)
    Presentation.pt (TopologicalSpace.induced (fun p => asPoint K M p.proj) inferInstance)

/-- Each fixed-dimension variety has Krull dimension at most one. -/
def OneParameter : Prop :=
  ∀ d : ℕ, topologicalKrullDim (Stratum K A M d) ≤ 1

/-- Conjecture 1. A finite list of intervals of dimension difference two and
a finite set of exceptions suffice to cover all submodules. For N ≤ L,
the dimension difference is precisely the dimension of L/N. -/
theorem main :
    ∀ (k : Type u) (R : Type v) (V : Type w)
      [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [IsLocalRing R]
      [Algebra k R] [FiniteDimensional k R] [AddCommGroup V] [Module k V]
      [Module R V] [IsScalarTower k R V] [FiniteDimensional k V],
      OneParameter k R V →
      ∃ (I : Set (Submodule R V × Submodule R V)) (E : Set (Submodule R V)),
        I.Finite ∧ E.Finite ∧
        (∀ p ∈ I, p.1 ≤ p.2 ∧ finrank k (p.2.restrictScalars k) =
          finrank k (p.1.restrictScalars k) + 2) ∧
        ∀ X : Submodule R V, X ∈ E ∨ ∃ p ∈ I, p.1 ≤ X ∧ X ≤ p.2 := by
  sorry

end OMA.S_one_parameter_module_pencils
