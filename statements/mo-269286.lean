import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# Almost order zero approximations, separability and localization

Source: https://mathoverflow.net/questions/269286
Credit: @samuelkahessay

The question is about the local-to-global step in the proof of
Winter and Zacharias, Proposition 3.2 (https://arxiv.org/abs/0903.4914).
Does that step need separability, and must one test nearly orthogonal
elements instead of just orthogonal ones?

We ask whether the *exact* orthogonality version of the two finite tests
suffices for a net, and whether a sequence is possible precisely in the
separable case. This concerns the sufficiency of the proposed weaker
local estimates, not the quoted result giving estimates from nuclear
dimension. The error variable is ε^(1/16), which takes all positive values
as ε does. Including zero among positive normalized tests is harmless by
linearity. Intersecting an arbitrary finite set with the test set is
equivalent to ranging over finite sets of tests.

One colour records a finite-dimensional summand, its component of ψ and
the restriction of φ to that summand. The direct sum has the maximum
norm. Thus ψ is contractive exactly when each component is. We express
order zero of the induced map on the quotient by its defining condition
on representatives: for each orthogonal positive pair the product tends
to zero in norm, equivalently on each of the fixed n+1 colours.
-/

namespace OMA.S_mo_269286

open Filter TopologicalSpace
open scoped Topology CStarAlgebra

noncomputable section

structure Colour (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] where
  F : Type
  [alg : NonUnitalCStarAlgebra F]
  [order : PartialOrder F]
  [starOrder : StarOrderedRing F]
  [finiteDim : FiniteDimensional ℂ F]
  down : A →CP F
  up : F →CP A
  down_bound : ∀ a, ‖down a‖ ≤ ‖a‖
  up_bound : ∀ x, ‖up x‖ ≤ ‖x‖
  order_zero : ∀ x y, 0 ≤ x → 0 ≤ y → x * y = 0 → up x * up y = 0

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {n : ℕ}

instance colourAlg (p : Colour A) : NonUnitalCStarAlgebra p.F := p.alg
instance colourOrder (p : Colour A) : PartialOrder p.F := p.order
instance colourStar (p : Colour A) : StarOrderedRing p.F := p.starOrder
instance colourDim (p : Colour A) : FiniteDimensional ℂ p.F := p.finiteDim

abbrev Pieces (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) := Fin (n + 1) → Colour A

def rebuild (p : Pieces A n) : A →ₗ[ℂ] A :=
  ∑ j, (p j).up.toLinearMap.comp (p j).down.toLinearMap

def test (x : A) : Prop := 0 ≤ x ∧ (x = 0 ∨ ‖x‖ = 1)

def exactTests (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) : Prop :=
  ∀ (s : Finset A) (δ : ℝ), 0 < δ → ∃ p : Pieces A n,
    (∀ a ∈ s, test a → ‖rebuild p a - a‖ < δ) ∧
    (∀ a ∈ s, ∀ b ∈ s, test a → test b → a * b = 0 →
      ∀ j, ‖(p j).down a * (p j).down b‖ < δ)

def system {ι : Type} [Preorder ι] (p : ι → Pieces A n) : Prop :=
  (∀ a, Tendsto (fun i => rebuild (p i) a) atTop (𝓝 a)) ∧
  ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = 0 →
    ∀ j, Tendsto (fun i => ‖(p i j).down a * (p i j).down b‖) atTop (𝓝 0)

theorem main : ∀ (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ), exactTests A n →
    (∃ p : Finset A × ℕ → Pieces A n, system p) ∧
    (SeparableSpace A ↔ ∃ p : ℕ → Pieces A n, system p) := by
  sorry

end
end OMA.S_mo_269286
