import Mathlib

/-!
# A proper flat non-lci map with acyclic cotangent complex
Source: https://mathoverflow.net/questions/372236
Credit: @asieke

No Noetherian or finite-presentation hypothesis is made in the question.
We use the standard simplicial polynomial resolution, with all degrees, on
each map of stalks. For a morphism of schemes the stalk of the relative
cotangent complex is the cotangent complex of the corresponding local ring
map (Stacks, 92.18 and 92.24). Vanishing in this model gives perfectness
by the zero complex. An lci morphism must be locally of finite presentation.
-/

namespace OMA.S_mo_372236

open CategoryTheory AlgebraicGeometry
universe u

noncomputable section

/-- Iterating the free polynomial algebra on the underlying set.
The standard augmented resolution in degree n is P (n+1). -/
def P (R B : CommRingCat.{u}) : ℕ → CommRingCat.{u}
  | 0 => B
  | n+1 => CommRingCat.of (MvPolynomial (P R B n) R)

variable {R B : CommRingCat.{u}} (f : R →+* B)

def base : (n : ℕ) → (R →+* P R B n)
  | 0 => f
  | _+1 => MvPolynomial.C

def augment : (n : ℕ) → (P R B n →+* B)
  | 0 => RingHom.id B
  | n+1 => MvPolynomial.eval₂Hom f (augment n)

/-- Evaluate one polynomial layer at the variables it names.
Only indices from 0 to n are used. -/
def face : (n : ℕ) → ℕ → (P R B (n+1) →+* P R B n)
  | 0, _ => MvPolynomial.eval₂Hom f id
  | n+1, 0 => MvPolynomial.eval₂Hom (base f (n+1)) id
  | n+1, i+1 => (MvPolynomial.rename (face n i)).toRingHom

/-- Evaluate a polynomial and its total differential together in the
square-zero extension by the free B-module on the variables. -/
def jet {σ : Type u} (a : σ → B) :
    MvPolynomial σ R →+* TrivSqZeroExt B (σ →₀ B) :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom B _).comp f)
    (fun i => TrivSqZeroExt.inl (a i) + TrivSqZeroExt.inr (Finsupp.single i 1))

/-- Ω of P (n+1) over R, tensored along the augmentation with B, is
free on symbols dx for x in P n. -/
abbrev L (R B : CommRingCat.{u}) (n : ℕ) := P R B n →₀ B

/-- Faces after taking differentials. The outer evaluation face uses the
Jacobian. Each of the other faces sends variables to variables. -/
def d (n : ℕ) : ℕ → (L R B (n+1) →ₗ[B] L R B n)
  | 0 => Finsupp.linearCombination B fun p => (jet f (augment f n) p).snd
  | i+1 => Finsupp.lmapDomain B B (face f n i)

/-- Vanishing of the homology of the normalized cotangent complex.
Use the Moore convention in which the differential is the last face.
In degree zero there is no cycle condition. -/
def Acyclic : Prop :=
  (∀ z : L R B 0, ∃ w : L R B 1, d f 0 0 w = 0 ∧ d f 0 1 w = z) ∧
  ∀ (n : ℕ) (z : L R B (n+1)), (∀ i ≤ n+1, d f n i z = 0) →
    ∃ w : L R B (n+2), (∀ i ≤ n+1, d f (n+1) i w = 0) ∧ d f (n+1) (n+2) w = z

def Vanishing {X Y : Scheme.{u}} (g : X ⟶ Y) : Prop :=
  ∀ x : X, Acyclic (g.stalkMap x).hom

/-- Every flat closed immersion has acyclic relative cotangent complex.
Some are proper and flat even though they fail local finite presentation
and hence cannot be local complete intersections. -/
theorem main :
    (∀ {X Y : Scheme.{u}} (g : X ⟶ Y), IsClosedImmersion g → Flat g → Vanishing g) ∧
    ∃ (X Y : Scheme.{0}) (g : X ⟶ Y), IsClosedImmersion g ∧ IsProper g ∧ Flat g ∧
      Vanishing g ∧ ¬ LocallyOfFinitePresentation g := by
  sorry

end
end OMA.S_mo_372236
