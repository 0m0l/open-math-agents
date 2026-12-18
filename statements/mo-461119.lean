import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic

/-!
# A Kobayashi isometry need not preserve a common complex geodesic

Source: https://mathoverflow.net/questions/461119/does-kobayashi-isometry-map-preserve-complex-geodesics

We refute the universal assertion in complex dimension two. We use the disk-chain
Kobayashi distance, its metric length, and holomorphic isometric disks for complex
geodesics. The source and target are both the product of two open upper half-planes.
The witnesses are two distinct complete real geodesics in one complex geodesic.
-/

open Set Metric
open scoped UpperHalfPlane ComplexConjugate ENNReal BigOperators

namespace MO461119

noncomputable section

def halfPlane : Set ℂ := {z | 0 < z.im}

def unitDisc : Set ℂ := Metric.ball 0 1

noncomputable def uncayley (w ζ : ℂ) : ℂ := (w - conj w * ζ) / (1 - ζ)

/-- Interpret an upper-half-plane coordinate in the standard metric space. -/
def asHalfPlane (z : ℂ) : ℍ := by
  classical
  exact if h : z ∈ halfPlane then ⟨z, h⟩ else UpperHalfPlane.I

def fromUnitDisc (z : ↥unitDisc) : ℍ := asHalfPlane (uncayley Complex.I z)

/-- The standard disk Poincaré distance via the Cayley transformation. -/
def poincare (a b : ↥unitDisc) : ℝ := dist (fromUnitDisc a) (fromUnitDisc b)

abbrev Point := ℂ × ℂ

def halfPlaneProduct : Set Point := halfPlane ×ˢ halfPlane

/-- A holomorphic map of the open unit disk into the given set. -/
def IsDisc (D : Set Point) (f : ℂ → Point) : Prop :=
  DifferentiableOn ℂ f unitDisc ∧ MapsTo f unitDisc D

/-- A finite chain of holomorphic disks with the sum of the Poincaré costs. -/
inductive DiscChain (D : Set Point) : Point → Point → ℝ → Prop
  | nil (x : Point) : DiscChain D x x 0
  | cons (f : ℂ → Point) (hf : IsDisc D f) (a b : ↥unitDisc) {z : Point} {l : ℝ}
      (tail : DiscChain D (f b) z l) :
      DiscChain D (f a) z (poincare a b + l)

/-- Kobayashi distance defined by the infimum over holomorphic disk chains. -/
def kobayashi (D : Set Point) (x y : Point) : ℝ := sInf {l | DiscChain D x y l}

/-- Length is the supremum of the sums over finite ordered samples of the curve. -/
def kobayashiLength (D : Set Point) (a b : ℝ) (g : Icc a b → Point) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : { p : Fin (n + 1) → Icc a b // Monotone p }),
    ENNReal.ofReal (∑ i : Fin n, kobayashi D (g (t.1 i.castSucc)) (g (t.1 i.succ)))

def PreservesKobayashiLength (D E : Set Point) (F : Point → Point) : Prop :=
  ∀ (a b : ℝ) (g : Icc a b → Point), (∀ t, g t ∈ D) →
    kobayashiLength E a b (F ∘ g) = kobayashiLength D a b g

def IsComplexGeodesic (D : Set Point) (f : ℂ → Point) : Prop :=
  IsDisc D f ∧ ∀ a b : ↥unitDisc, kobayashi D (f a) (f b) = poincare a b

def IsRealGeodesic (D : Set Point) (g : ℝ → Point) : Prop :=
  (∀ t, g t ∈ D) ∧ ∀ s t, kobayashi D (g s) (g t) = dist s t

def RunsIn (g : ℝ → Point) (f : ℂ → Point) : Prop :=
  ∀ t, ∃ z ∈ unitDisc, g t = f z

end

end MO461119

namespace OMA.S_mo_461119

open MO461119

def Claim : Prop :=
    IsOpen halfPlaneProduct ∧ IsConnected halfPlaneProduct ∧
    ∃ (F : Point → Point) (g₀ g₁ : ℝ → Point) (d : ℂ → Point),
      BijOn F halfPlaneProduct halfPlaneProduct ∧
      PreservesKobayashiLength halfPlaneProduct halfPlaneProduct F ∧
      IsRealGeodesic halfPlaneProduct g₀ ∧ IsRealGeodesic halfPlaneProduct g₁ ∧
      g₀ ≠ g₁ ∧ IsComplexGeodesic halfPlaneProduct d ∧ RunsIn g₀ d ∧ RunsIn g₁ d ∧
      ¬ ∃ e, IsComplexGeodesic halfPlaneProduct e ∧ RunsIn (F ∘ g₀) e ∧ RunsIn (F ∘ g₁) e

theorem main : Claim := by
  sorry

end OMA.S_mo_461119
