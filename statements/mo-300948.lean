import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Order.Atoms

/-!
# Periodic algebras from periodic simple modules
Source: https://mathoverflow.net/questions/300948
Credit: @titxue

The source explicitly asks for the existence of a counterexample. We use
right modules and kernels of projective covers.
Periodicity of the algebra is bimodule periodicity relative to the ground field.
The post imposes no restriction on that field. The same formulation admits a counterexample over an algebraically closed
field, as in the usual split setting. The construction of W uses
one representative per indecomposable projective isomorphism class. A finite
dependent product is their direct sum, including the empty sum.
-/

namespace OMA.S_mo_300948

open scoped TensorProduct

def covers {R : Type} [Ring R] (P M : ModuleCat.{0} R) (f : P →ₗ[R] M) : Prop :=
  Module.Finite R P ∧ Module.Projective R P ∧ Function.Surjective f ∧
    ∀ U : Submodule R P, U.map f = ⊤ → U = ⊤

def steps {R : Type} [Ring R] (target : ModuleCat.{0} R) : ℕ → ModuleCat.{0} R → Prop
  | 0, X => Nonempty (X ≃ₗ[R] target)
  | n + 1, X => ∃ (P : ModuleCat.{0} R) (f : P →ₗ[R] X),
      covers P X f ∧ steps target n (ModuleCat.of R (LinearMap.ker f))

def periodic (R : Type) [Ring R] (X : Type) [AddCommGroup X] [Module R X] : Prop :=
  ∃ n : ℕ, steps (ModuleCat.of R X) (n + 1) (ModuleCat.of R X)

def symmetric (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ l : A →ₗ[K] K, (∀ x y, l (x*y) = l (y*x)) ∧
    ∀ x : A, x ≠ 0 → ∃ y : A, l (x*y) ≠ 0

def primitive {A : Type} [Ring A] (p : A) : Prop :=
  p ≠ 0 ∧ p*p=p ∧ ∀ a b : A, a*a=a → b*b=b → a*b=0 → b*a=0 →
    a+b=p → a=0 ∨ b=0

abbrev proj {A : Type} [Ring A] (p : A) :=
  ↥(LinearMap.range (LinearMap.mulRight Aᵐᵒᵖ (MulOpposite.op p)))

def representatives {A : Type} [Ring A] {n : ℕ} (e : Fin n → A) : Prop :=
  (∀ i, primitive (e i)) ∧
    (∀ i j, Nonempty (proj (e i) ≃ₗ[Aᵐᵒᵖ] proj (e j)) → i=j) ∧
    ∀ p : A, primitive p → ∃ i, Nonempty (proj p ≃ₗ[Aᵐᵒᵖ] proj (e i))

def socle (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Submodule R M :=
  sSup {U | IsAtom U}

abbrev chosen {A : Type} [Ring A] {n : ℕ} (e : Fin n → A) :=
  {i : Fin n // periodic Aᵐᵒᵖ (socle Aᵐᵒᵖ (proj (e i)))}

abbrev W {A : Type} [Ring A] {n : ℕ} (e : Fin n → A) :=
  (i : chosen e) → proj (e i.val)

def periodicAlgebra (K B : Type) [Field K] [Ring B] [Algebra K B] : Prop :=
  ∃ (_ : Module (B ⊗[K] Bᵐᵒᵖ) B),
    (∀ a b x : B, (a ⊗ₜ[K] MulOpposite.op b) • x = a*x*b) ∧
      periodic (B ⊗[K] Bᵐᵒᵖ) B

theorem main : ∃ (K A : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A)
    (_ : Module.Finite K A) (n : ℕ) (e : Fin n → A), symmetric K A ∧ representatives e ∧
    ¬periodicAlgebra K (Module.End Aᵐᵒᵖ (W e)) := by
  sorry

end OMA.S_mo_300948
