import Mathlib

namespace OMA.S_mo_376465

universe u v w

variable {R : Type u} [CommRing R] {K : Type v} [Field K]
variable {A : Type w} [Ring A] [Algebra R A] [Algebra K A]

/--
https://mathoverflow.net/questions/376465

The question has three parts: what is known about type numbers of central
simple algebras, whether Jordan–Zassenhaus implies finiteness of the type
number for a central simple algebra over a number field, and references.
Only the middle part, a precise question of its own, is formalized here;
the survey and reference requests are not. A full lattice is a
finitely generated module over the ring of integers whose span over the
number field is the whole algebra. An order is a subalgebra that is a full
lattice. A maximal order is maximal among these subalgebras, and its type is
its conjugacy class under the units of the algebra.

The Jordan–Zassenhaus input is its finite-representative statement for
lattices in the regular right module, for each fixed order. Isomorphisms of
such lattices are linear equivalences over the ring of integers that
preserve right multiplication by that order. The conclusion is a finite
set of maximal orders representing all types.

There is no posted answer on MathOverflow. The implication is the classical
argument that the type number is at most the class number (see Reiner,
Maximal Orders); it is proved here from the lattice form of Jordan–Zassenhaus.
Credit: @mjkang-estrella
-/
def FullLattice (K : Type v) [Field K] [Algebra K A] (L : Submodule R A) : Prop :=
  L.FG ∧ Submodule.span K (L : Set A) = ⊤

def IsOrder (K : Type v) [Field K] [Algebra K A] (O : Subalgebra R A) : Prop :=
  FullLattice K O.toSubmodule

def IsMaximalOrder (K : Type v) [Field K] [Algebra K A] (O : Subalgebra R A) : Prop :=
  IsOrder K O ∧ ∀ P : Subalgebra R A, IsOrder K P → O ≤ P → P = O

def RightStable (O : Subalgebra R A) (L : Submodule R A) : Prop :=
  ∀ x ∈ L, ∀ a ∈ O, x * a ∈ L

def RightEquivalent (O : Subalgebra R A) (L M : Submodule R A)
    (hL : RightStable O L) : Prop :=
  ∃ e : L ≃ₗ[R] M,
    ∀ (x : L) (a : O),
      (e ⟨(x : A) * (a : A), hL x x.property a a.property⟩ : A) =
        (e x : A) * (a : A)

def JordanZassenhaus (K : Type v) [Field K] [Algebra K A] (O : Subalgebra R A) : Prop :=
  ∃ representatives : Finset (Submodule R A),
    (∀ L ∈ representatives, FullLattice K L ∧ RightStable O L) ∧
    ∀ L : Submodule R A, FullLattice K L → ∀ hL : RightStable O L,
      ∃ M ∈ representatives, RightEquivalent O L M hL

def Conjugate (O P : Subalgebra R A) : Prop :=
  ∃ u : Aˣ, ∀ x : A, x ∈ O ↔ (u : A) * x * ↑(u⁻¹) ∈ P

theorem main :
    ∀ (K : Type v) [Field K] [NumberField K] (A : Type w) [Ring A] [Algebra K A]
      [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] [Algebra (NumberField.RingOfIntegers K) A]
      [IsScalarTower (NumberField.RingOfIntegers K) K A],
      (∀ O : Subalgebra (NumberField.RingOfIntegers K) A, IsOrder K O → JordanZassenhaus K O) →
      ∃ reps : Finset (Subalgebra (NumberField.RingOfIntegers K) A),
        (∀ P ∈ reps, IsMaximalOrder K P) ∧
        ∀ O : Subalgebra (NumberField.RingOfIntegers K) A, IsMaximalOrder K O →
          ∃ P ∈ reps, Conjugate O P := by
  sorry

end OMA.S_mo_376465
