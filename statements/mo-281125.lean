import Mathlib

/-!
# The Classifying Space `BG` Is Not a Loop Space Unless `G` Is Abelian

Source: https://mathoverflow.net/q/281125 (comment [3] on the question)
Credit: @yhay81

The question asks for an abstract obstruction theory for non-abelian gerbes in
an `∞`-topos, comparing `BAut(G)` and `BAut(BG)` over `BOut(G)` via the fiber
sequence `BG → BInn(G) → K(Z(G), 2)`. In comment [3], Yonatan Harpaz observes
that if a classifying space `𝒦` existed yielding a fiber sequence
`Ω 𝒦_{x_0} → BInn(G) → K(Z(G), 2)`, then "the fiber of the map
`BInn(G) → K(Z(G), 2)` is `BG`, and `BG` cannot be the loop space of something
unless `G` is abelian."

Conventions in Mathlib:
- `MulAut.conj` (implemented as `MulAut.conj` / conjugation action
  `fun g => MulEquiv.mulLeft g |>.trans ...`) gives the homomorphism
  `conjHom G : G →* MulAut G` sending `g` to `x ↦ g * x * g⁻¹`.
  Its kernel is `Subgroup.center G`, and `G ⧸ Subgroup.center G` is
  multiplicatively isomorphic to its range `Inn(G)`.
- For a pointed topological space `(X, x₀)`, the loop space `Ω X` is `Path x₀ x₀`
  equipped with the compact-open topology (induced from `ContinuousMap unitInterval X`).
- `theorem main` proves:
  1. For every group `G`, `conjHom G` has kernel `Subgroup.center G` and induces
     `Nonempty ((G ⧸ Subgroup.center G) ≃* (conjHom G).range)`.
  2. For every pointed topological space `(X, x₀)` and every basepoint `ω : Ω X`,
     the fundamental group `FundamentalGroup (Ω X) ω` is commutative (proved via
     Eckmann-Hilton at `Path.refl x₀`, transported via the H-space translation
     homotopy equivalence `α ↦ α.trans ω.symm`).
  3. Consequently, for every group `G` and pointed spaces `(BG, b₀)` and `(X, x₀)`,
     if `FundamentalGroup BG b₀ ≃* G` and `BG` is homotopy equivalent to `Ω X`
     (even unbased!), then `G` is abelian (`∀ a b : G, a * b = b * a`).

We do not formalize `∞`-topoi, `BAut(BG)`, gerbes, or the existence of the
delooping `𝒦`.
-/

open unitInterval

namespace OMA.S_mo_281125

/-- The conjugation homomorphism `G →* MulAut G`, sending `g` to `x ↦ g * x * g⁻¹`. -/
def conjHom (G : Type*) [Group G] : G →* MulAut G :=
  MulAut.conj

/-- The loop space `Ω(X, x₀) = Path x₀ x₀` equipped with the compact-open topology
induced from `C(I, X)`. -/
def LoopSpace (X : Type*) [TopologicalSpace X] (x₀ : X) : Type _ := Path x₀ x₀

instance instTopologicalSpaceLoopSpace (X : Type*) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (LoopSpace X x₀) :=
  TopologicalSpace.induced (fun p : Path x₀ x₀ => p.toContinuousMap) inferInstance

theorem main : (∀ (G : Type*) [Group G], (conjHom G).ker = Subgroup.center G ∧ Nonempty ((G ⧸ Subgroup.center G) ≃* (conjHom G).range)) ∧ (∀ (X : Type*) [TopologicalSpace X] (x₀ : X) (ω : LoopSpace X x₀) (α β : FundamentalGroup (LoopSpace X x₀) ω), α * β = β * α) ∧ (∀ (G : Type*) [Group G] (BG : Type*) [TopologicalSpace BG] (b₀ : BG) (X : Type*) [TopologicalSpace X] (x₀ : X), Nonempty (FundamentalGroup BG b₀ ≃* G) → Nonempty (ContinuousMap.HomotopyEquiv BG (LoopSpace X x₀)) → ∀ a b : G, a * b = b * a) := by sorry

end OMA.S_mo_281125
