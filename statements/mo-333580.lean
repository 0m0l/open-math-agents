import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Finiteness.Defs

/-!
The local-global question for finite flat models over a ring of integers.
Use Hopf orders, i.e. the affine coordinate description with generic
fiber identified. Fix the finite-dimensional commutative Hopf algebra H
over the fraction field K of the Dedekind domain R. No condition on
the order of the group or on commutativity of the group law is needed.

A full lattice in H is an order if it contains 1 and is closed under
multiplication, antipode, counit and comultiplication. For comultiplication
use the R-span of the simple tensors in the generic tensor product: this
is the image of the tensor square of the lattice. Flatness gives the
usual injection of the tensor square into its generic fiber.

We classify these orders by local data on any finite principal open
cover. Work inside the generic fiber throughout, so restriction is just
clearing powers of the element inverted. Compatibility on overlaps says
that each element on D(fᵢ) belongs to the order on D(fⱼ) after clearing
a power of fᵢ, for every ordered pair i,j. In particular this covers
one good open and a finite number of opens around bad primes.

This answers the gluing question with fixed generic identification,
not an enumeration up to changing that identification or a theorem
about completions.
-/

namespace OMA.S_mo_333580
open scoped TensorProduct
noncomputable section

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def sat (r : R) (A : Submodule R V) : Submodule R V where
  carrier := {x | ∃ n : ℕ, r^n • x ∈ A}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨n+m,?_⟩
    rw [smul_add]
    apply A.add_mem
    · rw [add_comm,pow_add,mul_smul]
      exact A.smul_mem _ hx
    · rw [pow_add,mul_smul]
      exact A.smul_mem _ hy
  smul_mem' := by
    rintro a x ⟨n,hx⟩
    exact ⟨n,by rw [smul_comm]; exact A.smul_mem _ hx⟩

def Full (A : Submodule R V) : Prop := ∀ x : V, ∃ c : R, c ≠ 0 ∧ c • x ∈ A

variable (K : Type) [Field K] [Algebra R K] {H : Type} [CommRing H] [Algebra R H]
    [HopfAlgebra K H] [IsScalarTower R K H]

def square (A : Submodule R H) : Submodule R (H ⊗[K] H) :=
  Submodule.span R {z | ∃ x ∈ A, ∃ y ∈ A, x ⊗ₜ[K] y = z}

def OrderData (A : Submodule R H) : Prop :=
  A.FG ∧ Module.Flat R A ∧ Full A ∧ 1 ∈ A ∧
  (∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) ∧
  (∀ x ∈ A, HopfAlgebra.antipode K x ∈ A) ∧
  (∀ x ∈ A, Coalgebra.counit (R := K) x ∈ LinearMap.range (Algebra.linearMap R K)) ∧
  (∀ x ∈ A, Coalgebra.comul (R := K) x ∈ square K A)

def Patch (r : R) (L : Submodule R H) : Prop :=
  (∃ s : Finset H, sat r (Submodule.span R (s : Set H)) = L) ∧
  Full L ∧ 1 ∈ L ∧
  (∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) ∧
  (∀ x ∈ L, HopfAlgebra.antipode K x ∈ L) ∧
  (∀ x ∈ L, Coalgebra.counit (R := K) x ∈ sat r (LinearMap.range (Algebra.linearMap R K))) ∧
  (∀ x ∈ L, Coalgebra.comul (R := K) x ∈ sat r (square K L))

theorem main :
    ∀ (R K H : Type) [CommRing R] [IsDedekindDomain R]
      [Field K] [Algebra R K] [IsFractionRing R K] [CommRing H] [Algebra R H]
      [HopfAlgebra K H] [IsScalarTower R K H] [FiniteDimensional K H]
      (I : Type) [Fintype I] [Nonempty I] (f : I → R),
      (∀ i, f i ≠ 0) → Ideal.span (Set.range f) = ⊤ →
      ∀ L : I → Submodule R H,
      ((∀ i, Patch K (f i) (L i)) ∧ (∀ i j, L i ≤ sat (f i) (L j))) ↔
      (∃! A : Submodule R H, OrderData K A ∧ ∀ i, sat (f i) A = L i) := by
  sorry

end
end OMA.S_mo_333580
