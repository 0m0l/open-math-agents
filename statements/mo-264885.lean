import Mathlib

/-!
# The tangent bundle of the algebraic loop group of GLₙ
Source: https://mathoverflow.net/questions/264885
Credit: @asieke

We use a stagewise version of ampleness for the Tate tangent space. Bound
the poles of a loop and its inverse together. Trivialize the tangent space
by left translation. In this trivialization use the finite free quotients
t^a Mₙ(R[[t]]) / t^(a+d) Mₙ(R[[t]]) for every integer a and positive d.
On each base stage require the tautological O(1) on the projectivization
of every such quotient to be ample. We use the affine basis criterion
for sections of positive tensor powers. No finite rank is asserted for
the original tangent functor.
-/

namespace OMA.S_mo_264885

open AlgebraicGeometry
universe u

noncomputable section

abbrev Mat (n : ℕ) (R : Type u) [CommRing R] :=
  Matrix (Fin n) (Fin n) (LaurentSeries R)

abbrev Loop (n : ℕ) (R : Type u) [CommRing R] := (Mat n R)ˣ

variable {n : ℕ} {R : Type u} [CommRing R]

def starts (a : ℤ) (x : Mat n R) : Prop :=
  ∀ i j k, k < a → (x i j).coeff k = 0

def part (g : Loop n R) (s : Bool) : Mat n R :=
  if s then ↑g else ↑(g⁻¹)

def bounded (N : ℕ) (g : Loop n R) : Prop :=
  ∀ s, starts (-(N : ℤ)) (part g s)

abbrev Vars (n N : ℕ) := Bool × Fin n × Fin n × {k : ℤ // -(N : ℤ) ≤ k}

def coords (N : ℕ) (g : Loop n R) : Vars n N → R :=
  fun v => (part g v.1 v.2.1 v.2.2.1).coeff v.2.2.2.val

/-- Affineness by a common system of polynomial equations, on points over
every algebra including algebras with nilpotents. -/
def Presents (K : Type u) [Field K] (n N : ℕ) (E : Set (MvPolynomial (Vars n N) K)) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra K B],
    Set.InjOn (coords (n := n) (R := B) N) {g | bounded N g} ∧
    ∀ a : Vars n N → B,
      (∃ g : Loop n B, bounded N g ∧ coords N g = a) ↔ ∀ F ∈ E, MvPolynomial.aeval a F = 0

/-- An infinitesimal matrix g + εv must still be invertible. We use
dual numbers of the matrix ring, equivalently matrices of dual numbers. -/
def tangent (g : Loop n R) (v : Mat n R) : Prop :=
  IsUnit (M := DualNumber (Mat n R)) ⟨↑g, v⟩

abbrev Band (n d : ℕ) := Fin n × Fin n × Fin d

def trunc (g : Loop n R) (a : ℤ) (d : ℕ) (v : Mat n R) : Band n d → R :=
  fun i => ((((g⁻¹ : Loop n R) : Mat n R) * v : Mat n R) i.1 i.2.1).coeff (a + i.2.2.val)

/-- Positive-degree sections of powers of O(1) with affine nonvanishing
locus give a basis on the projective bundle of the free coefficient band. -/
def Ample (A : Type u) [CommRing A] (n d : ℕ) : Prop :=
  let G := MvPolynomial.homogeneousSubmodule (Band n d) A
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra (σ := Band n d) (R := A)
  ∀ (U : (Proj G).Opens) (x : Proj G), x ∈ U →
    ∃ (m : ℕ) (s : MvPolynomial (Band n d) A), 0 < m ∧ s ∈ G m ∧
      x ∈ Proj.basicOpen G s ∧ Proj.basicOpen G s ≤ U ∧ IsAffineOpen (Proj.basicOpen G s)

/-- Tangent triviality and identification of the finite free quotients,
including their kernels over arbitrary test rings. -/
def Bands (g : Loop n R) : Prop :=
  (∀ v, tangent g v) ∧
  (∀ v, (g : Mat n R) * (((g⁻¹ : Loop n R) : Mat n R) * v) = v ∧ (↑(g⁻¹) : Mat n R) * (↑g * v) = v) ∧
  ∀ (a : ℤ) (d : ℕ),
    (∀ x : Band n d → R, ∃ v, tangent g v ∧ starts a (((g⁻¹ : Loop n R) : Mat n R) * v) ∧ trunc g a d v = x) ∧
    (∀ v : Mat n R, starts a (((g⁻¹ : Loop n R) : Mat n R) * v) →
      (trunc g a d v = 0 ↔ starts (a + d) (((g⁻¹ : Loop n R) : Mat n R) * v))) ∧
    (∀ v w, trunc g a d (v + w) = trunc g a d v + trunc g a d w) ∧
    (∀ (r : R) v, trunc g a d (r • v) = r • trunc g a d v)

/-- Stagewise ampleness for GLₙ over an arbitrary field. -/
theorem main :
    (∀ (R : Type u) [CommRing R] (n : ℕ) (g : Loop n R),
      (∃ N, bounded N g) ∧ Bands g) ∧
    ∀ (K : Type u) [Field K] (n N : ℕ),
      ∃ E : Set (MvPolynomial (Vars n N) K), Presents K n N E ∧
        ∀ d : ℕ, 0 < d → Ample (MvPolynomial (Vars n N) K ⧸ Ideal.span E) n d := by
  sorry

end
end OMA.S_mo_264885
