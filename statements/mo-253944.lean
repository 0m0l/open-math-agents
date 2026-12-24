import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.RingQuot
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Morita.Basic
import Mathlib.RingTheory.SimpleModule.Basic

namespace OMA.S_mo_253944

/-- A two-sided ideal `J` of a ring `A` is a heredity ideal (Cline-Parshall-Scott, Dlab-Ringel)
if it is idempotent (`J ^ 2 = J`), satisfies `J * rad(A) * J = ⊥` where `rad(A)` is the Jacobson
radical of `A`, and is projective as a left `A`-module. -/
def IsHeredityIdeal (A : Type) [Ring A] (J : Ideal A) [J.IsTwoSided] : Prop :=
  J ^ 2 = J ∧ J * Ring.jacobson A * J = ⊥ ∧ Module.Projective A J

/-- A ring `A` is quasi-hereditary if it admits a finite heredity chain of two-sided ideals
terminating at `A`; equivalently, either `A` is trivial or `A` has a nonzero heredity ideal `J`
such that the quotient ring `A ⧸ J` is quasi-hereditary. -/
inductive IsQuasiHereditary : (A : Type) → [Ring A] → Prop
  | trivial (A : Type) [Ring A] [Subsingleton A] : IsQuasiHereditary A
  | step (A : Type) [Ring A] (J : Ideal A) [J.IsTwoSided]
      (hne : J ≠ ⊥) (hher : IsHeredityIdeal A J) (hquot : IsQuasiHereditary (A ⧸ J)) :
      IsQuasiHereditary A

/-- A ring `A` has exactly `n` isomorphism classes of simple left `A`-modules. -/
def HasNSimpleModules (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ (S : Fin n → Type) (_ : ∀ i, AddCommGroup (S i)) (_ : ∀ i, Module A (S i)),
    (∀ i, IsSimpleModule A (S i)) ∧
    (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) ∧
    ∀ (M : Type) [AddCommGroup M] [Module A M], IsSimpleModule A M →
      ∃ i, Nonempty (M ≃ₗ[A] S i)

/-- A left `A`-module `M` has dominant dimension at least `d` if there exists an exact sequence
`0 → M → E_0 → E_1 → ... → E_{d-1}` of left `A`-modules with each `E_k` projective and injective. -/
def ModuleDomDimAtLeast (A : Type) [Ring A] :
    ℕ → ∀ (M : Type) [AddCommGroup M] [Module A M], Prop
  | 0, _, _, _ => True
  | d + 1, M, _, _ =>
      ∃ (E : Type) (_ : AddCommGroup E) (_ : Module A E),
        Module.Projective A E ∧ Module.Injective A E ∧
        ∃ f : M →ₗ[A] E, Function.Injective f ∧
          ModuleDomDimAtLeast A d (E ⧸ LinearMap.range f)

/-- The dominant dimension of a ring `A`, valued in `ℕ∞` (`⊤` when the regular left module `A`
admits arbitrarily long projective-injective coresolutions). -/
noncomputable def dominantDim (A : Type) [Ring A] : ℕ∞ :=
  sSup { x : ℕ∞ | ∃ d : ℕ, x = (d : ℕ∞) ∧ ModuleDomDimAtLeast A d A }

/-- Generators of the basic representation-finite Schur block algebra `B(n, 1, ..., 1)` on the
linear doubled quiver with `n` vertices `e 0, ..., e (n - 1)`, forward arrows `a i : i → i + 1`,
and backward arrows `b i : i + 1 → i` for `i : Fin (n - 1)`. -/
inductive SchurBlockGen (n : ℕ) : Type
  | e : Fin n → SchurBlockGen n
  | a : Fin (n - 1) → SchurBlockGen n
  | b : Fin (n - 1) → SchurBlockGen n

/-- Bound-quiver relations defining the basic representation-finite Schur block algebra
`B(n, 1, ..., 1)` (Erdmann, Donkin-Reiten): complete orthogonal vertex idempotents `e i`, arrow
incidences `e i * a i = a i = a i * e (i + 1)` and `e (i + 1) * b i = b i = b i * e i`, zero
relations `a i * a (i + 1) = 0`, `b (i + 1) * b i = 0`, and `b (n - 2) * a (n - 2) = 0`, and
commutativity relations `b i * a i = a (i + 1) * b (i + 1)` for `i + 1 < n - 1`. -/
inductive SchurBlockRel (K : Type) [CommRing K] (n : ℕ) :
    FreeAlgebra K (SchurBlockGen n) → FreeAlgebra K (SchurBlockGen n) → Prop
  | sum_e :
      SchurBlockRel K n (Finset.univ.sum fun i : Fin n => FreeAlgebra.ι K (SchurBlockGen.e i)) 1
  | e_mul_self (i : Fin n) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.e i) * FreeAlgebra.ι K (SchurBlockGen.e i))
        (FreeAlgebra.ι K (SchurBlockGen.e i))
  | e_mul_ne (i j : Fin n) (h : i ≠ j) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.e i) * FreeAlgebra.ι K (SchurBlockGen.e j)) 0
  | e_mul_a (i : Fin (n - 1)) (h : i.1 < n) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.e ⟨i.1, h⟩) * FreeAlgebra.ι K (SchurBlockGen.a i))
        (FreeAlgebra.ι K (SchurBlockGen.a i))
  | a_mul_e (i : Fin (n - 1)) (h : i.1 + 1 < n) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.a i) * FreeAlgebra.ι K (SchurBlockGen.e ⟨i.1 + 1, h⟩))
        (FreeAlgebra.ι K (SchurBlockGen.a i))
  | e_mul_b (i : Fin (n - 1)) (h : i.1 + 1 < n) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.e ⟨i.1 + 1, h⟩) * FreeAlgebra.ι K (SchurBlockGen.b i))
        (FreeAlgebra.ι K (SchurBlockGen.b i))
  | b_mul_e (i : Fin (n - 1)) (h : i.1 < n) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.b i) * FreeAlgebra.ι K (SchurBlockGen.e ⟨i.1, h⟩))
        (FreeAlgebra.ι K (SchurBlockGen.b i))
  | a_mul_a (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.a i) * FreeAlgebra.ι K (SchurBlockGen.a j)) 0
  | b_mul_b (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.b j) * FreeAlgebra.ι K (SchurBlockGen.b i)) 0
  | mesh (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.b i) * FreeAlgebra.ι K (SchurBlockGen.a i))
        (FreeAlgebra.ι K (SchurBlockGen.a j) * FreeAlgebra.ι K (SchurBlockGen.b j))
  | last_cycle (i : Fin (n - 1)) (h : i.1 + 2 = n) :
      SchurBlockRel K n
        (FreeAlgebra.ι K (SchurBlockGen.b i) * FreeAlgebra.ι K (SchurBlockGen.a i)) 0

/-- The basic representation-finite Schur block algebra `B(n, 1, ..., 1)` over `K` with `n` simple
modules, presented as the quotient of `FreeAlgebra K (SchurBlockGen n)` by `SchurBlockRel K n`. -/
abbrev SchurFiniteBlockAlgebra (K : Type) [CommRing K] (n : ℕ) : Type :=
  RingQuot (SchurBlockRel K n)

/-- Up to Morita equivalence, the representation-finite blocks of Schur algebras `B(n, 1, ..., 1)`
are the unique finite-dimensional quasi-hereditary algebras over an algebraically closed field `K`
having `n ≥ 2` simple modules and dominant dimension `2n - 2`. -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ), 2 ≤ n →
      ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
        (IsQuasiHereditary A ∧ HasNSimpleModules A n ∧
            dominantDim A = ((2 * n - 2 : ℕ) : ℕ∞)) ↔
          IsMoritaEquivalent K A (SchurFiniteBlockAlgebra K n) := by
  sorry

end OMA.S_mo_253944
