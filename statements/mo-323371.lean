import Mathlib

/-!
# Periodic modules in Frobenius algebras (MathOverflow 323371)

Source: https://mathoverflow.net/questions/323371
Credit: @Andyi955

Let `A` be a finite-dimensional Frobenius algebra over a field `K`, and assume there exists
a finitely generated indecomposable periodic left `A`-module `M`, that is `Omega^n(M) ≅ M`
for some `n ≥ 1`. Does this imply that there exists an indecomposable periodic module `N`
that is a submodule of `A`?

## Encoding

* `IsFrobeniusAlgebra K A` is the standard characterization of a finite-dimensional Frobenius
  algebra: there exists a `K`-linear functional `f : A →ₗ[K] K` whose associative bilinear form
  `(a, b) ↦ f (a * b)` is both left and right non-degenerate.
* `IsIndecomposable A M` asserts that `M` is nontrivial and admits no nontrivial direct sum
  decomposition `L₁ ⊕ L₂ = M`.
* `IsSuperfluous K` means `K ⊔ L = ⊤ → L = ⊤` for all submodules `L`, and `IsProjectiveCover π`
  means `P` is projective, `π : P →ₗ[A] M` is surjective, and `LinearMap.ker π` is superfluous.
* `IsSyzygy A M N` means `N` is isomorphic to `LinearMap.ker π` for some projective cover `π`
  of `M`, and `IsPeriodic A M` is `Relation.TransGen (IsSyzygy A) M M`, i.e. `Omega^n(M) ≅ M`
  for some `n ≥ 1`.
-/

namespace OMA.S_mo_323371

/-- A finite-dimensional `K`-algebra `A` is Frobenius if it admits a `K`-linear functional
`f : A →ₗ[K] K` whose associated bilinear form `(a, b) ↦ f (a * b)` is left and right
non-degenerate. -/
def IsFrobeniusAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ f : A →ₗ[K] K,
    (∀ a : A, (∀ b : A, f (a * b) = 0) → a = 0) ∧
    (∀ b : A, (∀ a : A, f (a * b) = 0) → b = 0)

/-- A left `A`-module `M` is indecomposable if it is nontrivial and has no nontrivial direct sum
decomposition into complementary submodules. -/
def IsIndecomposable (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ L₁ L₂ : Submodule A M, IsCompl L₁ L₂ → L₁ = ⊥ ∨ L₂ = ⊥

/-- A submodule `K` of `P` is superfluous (small) if `K ⊔ L = ⊤` implies `L = ⊤`. -/
def IsSuperfluous {A P : Type} [Ring A] [AddCommGroup P] [Module A P]
    (K : Submodule A P) : Prop :=
  ∀ L : Submodule A P, K ⊔ L = ⊤ → L = ⊤

/-- A surjective `A`-linear map `π : P →ₗ[A] M` from a projective module `P` is a projective
cover if its kernel is superfluous in `P`. -/
def IsProjectiveCover {A P M : Type} [Ring A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (π : P →ₗ[A] M) : Prop :=
  Module.Projective A P ∧ Function.Surjective π ∧ IsSuperfluous (LinearMap.ker π)

/-- `N` is a first syzygy `Omega(M)` of `M` if it is isomorphic to the kernel of a projective
cover of `M`. -/
def IsSyzygy (A : Type) [Ring A] (M N : ModuleCat.{0} A) : Prop :=
  ∃ (P : ModuleCat.{0} A) (π : P →ₗ[A] M),
    IsProjectiveCover π ∧ Nonempty (LinearMap.ker π ≃ₗ[A] N)

/-- A left `A`-module `M` is periodic if `Omega^n(M) ≅ M` for some `n ≥ 1`. -/
def IsPeriodic (A : Type) [Ring A] (M : ModuleCat.{0} A) : Prop :=
  Relation.TransGen (IsSyzygy A) M M

/-- **MathOverflow 323371**: If a finite-dimensional Frobenius algebra `A` has a finitely
generated indecomposable periodic module `M`, must `A` have an indecomposable periodic
submodule `N ⊆ A`? -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      IsFrobeniusAlgebra K A →
      (∃ (M : ModuleCat.{0} A),
        Module.Finite A M ∧ IsIndecomposable A M ∧ IsPeriodic A M) →
      ∃ (N : Submodule A A),
        IsIndecomposable A N ∧ IsPeriodic A (ModuleCat.of A N) := by
  sorry

end OMA.S_mo_323371
