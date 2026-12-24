import Mathlib

/-!
# Mellin transforms and the direct integral of the induced representations

Source: https://mathoverflow.net/questions/393716
Question (quoted): Do we actually have enough control over the functions $f$ so that their Mellin transforms $\hat{f}(g,iy)$ can together approximate any square-integrable section in $\mathscr L$?

Yes. We work in Iwasawa coordinates, using only the group and compact
slice data below. The norm on a fiber is the L² norm on that slice.
This supplies the missing squared absolute value in the post's integral
for the squared Hilbert norm.

For GL₂ of the rational adeles take H = Z(𝔸)N(𝔸)P(ℚ), with χ(znγ) = ω(z).
Take a u = diag(exp(2πu),1) at the real place, and r equal to 1/(2π)
times the logarithm of the idelic norm of the ratio of the two diagonal
entries in upper triangular times compact decomposition. The slice is
X = (𝔸¹/ℚˣ) × K, with the product measure, represented by diag(x,1) k
using the finite-unit representatives of norm-one idele classes.

In the Mellin integral t = exp(2πu), so d*t = 2π du. The parameter y
itself is unchanged. Sections are measurable, as in the question. This
concerns the density statement, independently of the subsequent
Eisenstein-series embedding into the automorphic spectrum.

The main density assertion is unconditional. The last clause also
allows restricting the choice of inducing functions to any family
giving a dense set of vectors in the fixed fiber.
-/

open Set MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_393716

structure Slice (G X : Type) [Group G] [TopologicalSpace G] [MeasurableSpace X] where
  H : Subgroup G
  χ : H → ℂ
  a : ℝ → G
  r : G → ℝ
  rep : X → G
  μ : Measure X
  continuous_a : Continuous a
  continuous_r : Continuous r
  compact : IsCompact (range rep)
  invariant : ∀ (h : H) g, r (h.val * g) = r g
  translate : ∀ t g, r (a t * g) = t + r g
  normalized : ∀ x, r (rep x) = 0
  decomp : ∀ g, ∃ (h : H) (x : X), g = h.val * (a (r g) * rep x)

variable {G X : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableSpace X] (D : Slice G X)

/-- t^(1/2+iy) at t = exp(2πu). -/
def phase (y u : ℝ) : ℂ :=
  (Real.exp (Real.pi * u) : ℂ) * (Real.fourierChar (u * y) : ℂ)

def Equivariant (f : G → ℂ) : Prop :=
  Measurable f ∧ ∀ (h : D.H) g, f (h.val * g) = D.χ h * f g

def Induced (y : ℝ) (F : G → ℂ) : Prop :=
  Equivariant D F ∧ ∀ u g, F (D.a u * g) = phase y u * F g

/-- The actual measurable representatives on G, restricted in L² to the compact slice. -/
def Represents (y : ℝ) (v : Lp ℂ 2 D.μ) : Prop :=
  ∃ F, Induced D y F ∧ ∀ᵐ x ∂D.μ, F (D.rep x) = v x

/-- The theorem verifies that taking this linear span adds no elements. -/
def Fiber (y : ℝ) : Submodule ℂ (Lp ℂ 2 D.μ) :=
  Submodule.span ℂ {v | Represents D y v}

/-- Compact support modulo H. -/
def Test (f : G → ℂ) : Prop :=
  Equivariant D f ∧ ∃ C : Set G, IsCompact C ∧
    ∀ g, f g ≠ 0 → ∃ (h : D.H) (c : G), c ∈ C ∧ g = h.val * c

def kernel (f : G → ℂ) (y : ℝ) (g : G) (u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ) * phase y (-u) * f (D.a u * g)

def Mellin (f : G → ℂ) (y : ℝ) (g : G) : ℂ := ∫ u, kernel D f y g u

def positiveLine : Measure ℝ := volume.restrict (Ioi 0)

/-- The optional subfamily S can be used to restrict the inducing vectors. -/
def Vectors (S : Set (G → ℂ)) : Set (Fiber D 0) :=
  {v | ∃ F ∈ S, Induced D 0 F ∧ ∀ᵐ x ∂D.μ, F (D.rep x) = v.val x}

/-- Finite sums of compactly supported smooth cutoffs in the height
times induced functions at parameter zero. -/
def Elementary (S : Set (G → ℂ)) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {f | ∃ F ∈ S, Induced D 0 F ∧ ∃ ψ : ℝ → ℂ,
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    f = fun g => ψ (D.r g) / (2 * Real.pi : ℂ) * F g}

def Image (S : Set (G → ℂ)) (A : Lp (Fiber D 0) 2 positiveLine) : Prop :=
  ∃ f ∈ Elementary D S, Test D f ∧ (∀ y g, Integrable (kernel D f y g)) ∧
    (∀ y, Induced D y (Mellin D f y) ∧
      ∃ v : Lp ℂ 2 D.μ, ∀ᵐ x ∂D.μ, Mellin D f y (D.rep x) = v x) ∧
    ∀ᵐ y ∂positiveLine, ∀ᵐ x ∂D.μ, Mellin D f y (D.rep x) = (A y).val x

theorem main :
    ∀ {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableSpace X] (D : Slice G X),
      (∀ (y : ℝ) (v : Lp ℂ 2 D.μ), v ∈ Fiber D y ↔ Represents D y v) ∧
      (∀ y : ℝ, Fiber D y = Fiber D 0) ∧
      Dense {A | Image D univ A} ∧
      ∀ S, Dense (Vectors D S) → Dense {A | Image D S A} := by
  sorry

end OMA.S_mo_393716
