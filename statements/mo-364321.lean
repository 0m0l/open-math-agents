import Mathlib

open TensorProduct

namespace OMA.S_mo_364321

/-- A `K`-algebra `A` is symmetric if there exists a non-degenerate symmetric `K`-linear
functional `φ : A →ₗ[K] K`. -/
def IsSymmetricAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ φ : A →ₗ[K] K,
    (∀ a b : A, φ (a * b) = φ (b * a)) ∧
    (∀ a : A, (∀ b : A, φ (a * b) = 0) → a = 0)

/-- A surjective `R`-linear map `f : P →ₗ[R] M` is a projective cover if `P` is projective
and `ker f` is a superfluous submodule of `P`. -/
def IsProjectiveCover {R P M : Type} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) : Prop :=
  Module.Projective R P ∧
  Function.Surjective f ∧
  ∀ N : Submodule R P, N ⊔ LinearMap.ker f = ⊤ → N = ⊤

/-- `IsSyzygy R M n N` holds when `N` is isomorphic to the `n`-th syzygy `Ω_R^n(M)`
in a minimal projective resolution of `M`. -/
def IsSyzygy (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] :
    ℕ → ∀ (N : Type) [AddCommGroup N] [Module R N], Prop
  | 0, N, _, _ => Nonempty (M ≃ₗ[R] N)
  | n + 1, N, _, _ =>
      ∃ (K : Type) (_ : AddCommGroup K) (_ : Module R K)
        (P : Type) (_ : AddCommGroup P) (_ : Module R P)
        (f : P →ₗ[R] K),
        IsSyzygy R M n K ∧ IsProjectiveCover f ∧ Nonempty (LinearMap.ker f ≃ₗ[R] N)

/-- An `R`-module `M` has period `n` if `n` is the least positive integer with `Ω_R^n(M) ≅ M`. -/
def HasPeriod (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  0 < n ∧ IsSyzygy R M n M ∧ ∀ k : ℕ, 0 < k → k < n → ¬ IsSyzygy R M k M

/-- Right multiplication on `A` as a `K`-algebra map from `Aᵐᵒᵖ` to `End_K(A)`. -/
noncomputable def rmulOp (K A : Type) [Field K] [Ring A] [Algebra K A] :
    Aᵐᵒᵖ →ₐ[K] Module.End K A where
  toFun b := LinearMap.mulRight K b.unop
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [mul_add]
  commutes' r := by ext x; simp [Algebra.smul_def, Algebra.commutes]

/-- Action of the enveloping algebra `A ⊗[K] Aᵐᵒᵖ` on `A`. -/
noncomputable def envAction (K A : Type) [Field K] [Ring A] [Algebra K A] :
    (A ⊗[K] Aᵐᵒᵖ) →ₐ[K] Module.End K A :=
  Algebra.TensorProduct.lift (Algebra.lmul K A) (rmulOp K A) (fun a b => by
    ext x
    simp [rmulOp, mul_assoc])

/-- The algebra `A` has period `n` if `A` has period `n` as a module over its
enveloping algebra `A ⊗[K] Aᵐᵒᵖ`. -/
def HasAlgebraPeriod (K A : Type) [Field K] [Ring A] [Algebra K A] (n : ℕ) : Prop :=
  letI : Module (A ⊗[K] Aᵐᵒᵖ) A := Module.compHom A (envAction K A).toRingHom
  HasPeriod (A ⊗[K] Aᵐᵒᵖ) A n

/-- MathOverflow 364321 (On periods of symmetric algebras):
If `A` is a finite-dimensional symmetric algebra over a field of characteristic 2 such that
every simple `A`-module has the same period `n` and `A` is periodic, must the period of `A`
also be equal to `n`? -/
theorem main :
    ∀ (K : Type) [Field K] [CharP K 2]
      (A : Type) [Ring A] [Nontrivial A] [Algebra K A] [Module.Finite K A]
      (n : ℕ),
      IsSymmetricAlgebra K A →
      (∀ (S : Type) [AddCommGroup S] [Module A S], IsSimpleModule A S → HasPeriod A S n) →
      (∃ m : ℕ, HasAlgebraPeriod K A m) →
      HasAlgebraPeriod K A n := by
  sorry

end OMA.S_mo_364321
