import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.RingTheory.Finiteness.Defs

namespace OMA.S_mo_361245

open CategoryTheory

universe u

/-- A non-negatively graded commutative differential graded algebra (CDGA) over a field `k`,
built on a `CochainComplex (ModuleCat.{u} k) ℕ` equipped with a graded-commutative,
associative, unital bilinear multiplication satisfying the graded Leibniz rule. -/
structure CDGA (k : Type u) [Field k] where
  toComplex : CochainComplex (ModuleCat.{u} k) ℕ
  mul : ∀ i j : ℕ, toComplex.X i →ₗ[k] toComplex.X j →ₗ[k] toComplex.X (i + j)
  one : toComplex.X 0
  one_mul : ∀ (n : ℕ) (x : toComplex.X n),
    DirectSum.of (fun m => (toComplex.X m : Type u)) (0 + n) (mul 0 n one x) =
      DirectSum.of (fun m => (toComplex.X m : Type u)) n x
  mul_one : ∀ (n : ℕ) (x : toComplex.X n), mul n 0 x one = x
  mul_assoc : ∀ (i j l : ℕ) (x : toComplex.X i) (y : toComplex.X j) (z : toComplex.X l),
    DirectSum.of (fun m => (toComplex.X m : Type u)) ((i + j) + l) (mul (i + j) l (mul i j x y) z) =
      DirectSum.of (fun m => (toComplex.X m : Type u)) (i + (j + l)) (mul i (j + l) x (mul j l y z))
  mul_comm : ∀ (i j : ℕ) (x : toComplex.X i) (y : toComplex.X j),
    DirectSum.of (fun m => (toComplex.X m : Type u)) (i + j) (mul i j x y) =
      ((-1 : k) ^ (i * j)) •
        DirectSum.of (fun m => (toComplex.X m : Type u)) (j + i) (mul j i y x)
  d_mul : ∀ (i j : ℕ) (x : toComplex.X i) (y : toComplex.X j),
    DirectSum.of (fun m => (toComplex.X m : Type u)) (i + j + 1)
        (toComplex.d (i + j) (i + j + 1) (mul i j x y)) =
      DirectSum.of (fun m => (toComplex.X m : Type u)) ((i + 1) + j)
        (mul (i + 1) j (toComplex.d i (i + 1) x) y) +
      ((-1 : k) ^ i) •
        DirectSum.of (fun m => (toComplex.X m : Type u)) (i + (j + 1))
          (mul i (j + 1) x (toComplex.d j (j + 1) y))

/-- A morphism of CDGAs over `k`: a cochain map preserving the unit and graded multiplication. -/
structure CDGAHom {k : Type u} [Field k] (A B : CDGA k) where
  toHom : A.toComplex ⟶ B.toComplex
  map_one : toHom.f 0 A.one = B.one
  map_mul : ∀ (i j : ℕ) (x : A.toComplex.X i) (y : A.toComplex.X j),
    toHom.f (i + j) (A.mul i j x y) = B.mul i j (toHom.f i x) (toHom.f j y)

/--
Every connected finite-type CDGA `A` over a field `k` whose cohomology vanishes above
degree `N` admits a finite-dimensional CDGA model `B` concentrated in degrees `0, ..., N`
together with a degreewise surjective CDGA quasi-isomorphism `φ : A ⟶ B`.
-/
theorem main :
    ∀ (k : Type u) [Field k] (N : ℕ) (A : CDGA k),
      (∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one) →
      (∀ n : ℕ, Module.Finite k (A.toComplex.X n)) →
      (∀ n : ℕ, N < n → Subsingleton (A.toComplex.homology n)) →
      ∃ (B : CDGA k) (φ : CDGAHom A B),
        (∀ n : ℕ, N < n → Subsingleton (B.toComplex.X n)) ∧
        Module.Finite k (DirectSum ℕ (fun n => (B.toComplex.X n : Type u))) ∧
        (∀ n : ℕ, Function.Surjective (φ.toHom.f n)) ∧
        QuasiIso φ.toHom := by
  sorry

end OMA.S_mo_361245
