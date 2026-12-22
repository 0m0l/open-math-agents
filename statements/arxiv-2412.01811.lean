import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Algebraic hyperbolicity of adjoint divisors

Joaquín Moraga and Wern Yeong, Conjecture 1.1 and Definition 2.1,
https://arxiv.org/abs/2412.01811. The analytic description over ℂ uses
local trivializations of the ample line bundle. Chow's theorem and GAGA
identify the embedded manifold and its holomorphic line bundles with
their algebraic counterparts. The genus–degree inequality uses the
restriction of a very ample power of L. Any two ample polarizations
give equivalent bounds after rescaling the positive constant.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2412_01811

open Set
open scoped Manifold ContDiff

universe u v

abbrev Coordinates (n : ℕ) := Fin n → ℂ
noncomputable abbrev ComplexModel (n : ℕ) := 𝓘(ℂ, Coordinates n)
abbrev LocalSection (n : ℕ) (X : Type u) := X → Coordinates n → ℂ
abbrev Transition (n : ℕ) (X : Type u) := X → X → Coordinates n → ℂ

noncomputable section

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]

def IsTrivializingCover (U : X → Set X) : Prop :=
  ∀ a, IsOpen (U a) ∧ a ∈ U a ∧ U a ⊆ (chartAt (Coordinates n) a).source

def IsLineBundleTransition (U : X → Set X) (L : Transition n X) : Prop :=
  (∀ a b, DifferentiableOn ℂ (L a b) (chartAt (Coordinates n) a '' (U a ∩ U b))) ∧
  (∀ a, ∀ x ∈ U a, L a a (chartAt (Coordinates n) a x) = 1) ∧
  (∀ a b, ∀ x ∈ U a ∩ U b, L a b (chartAt (Coordinates n) a x) ≠ 0) ∧
  ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c,
    L a b (chartAt (Coordinates n) a x) * L b c (chartAt (Coordinates n) b x) =
      L a c (chartAt (Coordinates n) a x)

/-- Local coefficients are related by the line bundle's transition functions. -/
def IsSection (U : X → Set X) (L : Transition n X) (s : LocalSection n X) : Prop :=
  (∀ a, DifferentiableOn ℂ (s a) (chartAt (Coordinates n) a '' U a)) ∧
  ∀ a b, ∀ x ∈ U a ∩ U b,
    s a (chartAt (Coordinates n) a x) =
      L a b (chartAt (Coordinates n) a x) * s b (chartAt (Coordinates n) b x)

def atPoint (s : LocalSection n X) (x : X) : ℂ :=
  s x (chartAt (Coordinates n) x x)

def combine {d : ℕ} (s : Fin d → LocalSection n X) (a : Fin d → ℂ) :
    LocalSection n X :=
  fun c z => ∑ i : Fin d, a i * s i c z

def IsSectionBasis {d : ℕ} (U : X → Set X) (L : Transition n X)
    (s : Fin d → LocalSection n X) : Prop :=
  (∀ i, IsSection U L (s i)) ∧ ∀ h : LocalSection n X, IsSection U L h →
    ∃! a : Fin d → ℂ, ∀ c, ∀ z ∈ chartAt (Coordinates n) c '' U c, h c z = combine s a c z

/-- A system of sections of Lᵐ that defines a projective embedding.
The displayed ratios give its local differential in a projective chart. -/
def IsVeryAmpleSystem {d : ℕ} (U : X → Set X) (L : Transition n X) (m : ℕ)
    (s : Fin d → LocalSection n X) : Prop :=
  (∀ i, IsSection U (fun a b z => L a b z ^ m) (s i)) ∧
  (∀ x : X, ∃ j : Fin d, atPoint (s j) x ≠ 0 ∧
    Function.Injective (fderiv ℂ (fun z i => s i x z / s j x z) (chartAt (Coordinates n) x x))) ∧
  ∀ x y : X, x ≠ y → ∃ i j : Fin d,
    atPoint (s i) x * atPoint (s j) y ≠ atPoint (s j) x * atPoint (s i) y

def canonicalTransition (a b : X) (z : Coordinates n) : ℂ :=
  LinearMap.det (fderiv ℂ (fun w =>
    chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm w)) z).toLinearMap

/-- A basis of holomorphic one-forms records the genus of C. -/
def IsGenusBasis {C : Type v} [TopologicalSpace C] [ChartedSpace (Coordinates 1) C]
    {r : ℕ} (forms : Fin r → LocalSection 1 C) : Prop :=
  IsSectionBasis (fun a : C => (chartAt (Coordinates 1) a).source) canonicalTransition forms

/-- Definition 2.1 with polarization Lᵐ. For each nonconstant map, a generic
hyperplane section of the given very ample system pulls back to simple zeros.
Their number is the degree of the pullback. -/
def HasGenusDegreeBound {d : ℕ} (s : Fin d → LocalSection n X)
    (D : LocalSection n X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (C : Type v) [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
      [ConnectedSpace C] [CompactSpace C] [ChartedSpace (Coordinates 1) C]
      [IsManifold (ComplexModel 1) ω C],
    ∀ (r : ℕ) (forms : Fin r → LocalSection 1 C), IsGenusBasis forms →
    ∀ f : C → X, MDifferentiable (ComplexModel 1) (ComplexModel n) f →
      (∃ x y : C, f x ≠ f y) → (∀ x : C, atPoint D (f x) = 0) →
      ∃ a : Fin d → ℂ,
        let h := combine s a
        let Z := {x : C | atPoint h (f x) = 0}
        Z.Finite ∧
        (∀ x ∈ Z,
          mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) (fun y =>
            h (f x) (chartAt (Coordinates n) (f x) (f y))) x ≠ 0) ∧
        ε * (Nat.card Z : ℝ) ≤ 2 * (r : ℝ) - 2

/-- The exceptional loci of a very general projective section can be
enlarged to countably many proper homogeneous hypersurfaces. -/
def VeryGeneralHyperbolicity {d k : ℕ} (s : Fin d → LocalSection n X)
    (a : Fin k → LocalSection n X) : Prop :=
  ∃ bad : ℕ → MvPolynomial (Fin k) ℂ,
    (∀ j, bad j ≠ 0 ∧ ∃ r, (bad j).IsHomogeneous r) ∧
      ∀ c : Fin k → ℂ, c ≠ 0 → (∀ j, MvPolynomial.eval c (bad j) ≠ 0) →
        HasGenusDegreeBound.{u, v} s (combine a c)

/-- Conjecture 1.1 for the adjoint linear system K_X + (3n+1)L. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
      [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
    ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
      IsLineBundleTransition U L →
      ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
      0 < m → IsVeryAmpleSystem U L m s →
      ∃ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k ∧
        IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a ∧
        VeryGeneralHyperbolicity.{u, v} s a := by
  sorry

end

end OMA.S_arxiv_2412_01811
