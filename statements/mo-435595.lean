import Mathlib

/-!
# Kazhdan's property $T$ implies not virtually indicable

Source: https://mathoverflow.net/questions/435595
Credit: @Yatima1984

The question states (quoted):
`I've read in many places that every compactly generated group $G$ satisfying Kazdhan's property (T)
is not virtually indicable (there is no subgroup $H \leq G$ of finite index which surjects onto
$\mathbb{Z}$). However, it is claimed as an obvious fact and I can't find a proof of this fact.`

Reading choices, all standard (following Bekka, de la Harpe, and Valette, *Kazhdan's Property (T)*):
* `G` is a topological group (`[Group G] [TopologicalSpace G] [IsTopologicalGroup G]`).
* `G` is compactly generated if there exists a compact subset `K ⊆ G` with `Subgroup.closure K = ⊤`.
* A unitary representation of `G` on a complex Hilbert space `ℋ` is a strongly continuous group
  homomorphism `G → (ℋ ≃ₗᵢ[ℂ] ℋ)`.
* `G` has Kazhdan's property (T) if every strongly continuous unitary representation of `G` on a
  complex Hilbert space that has almost invariant vectors (on every compact subset `K ⊆ G`) admits
  a nonzero `G`-invariant vector.
* Virtually indicable in the category of topological groups means admitting a closed finite-index
  subgroup `H ≤ G` and a continuous surjective group homomorphism `H → ℤ` (where `ℤ` carries the
  discrete topology).

There was no posted answer on MathOverflow. The proof in the paired submission is our own.
-/

namespace OMA.S_mo_435595

/-- A strongly continuous unitary representation of a topological group `G` on a complex Hilbert
space `ℋ`. -/
structure UnitaryRep (G : Type) [Group G] [TopologicalSpace G]
    (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
  toFun : G → (ℋ ≃ₗᵢ[ℂ] ℋ)
  map_one' : ∀ v : ℋ, toFun 1 v = v
  map_mul' : ∀ g₁ g₂ : G, ∀ v : ℋ, toFun (g₁ * g₂) v = toFun g₁ (toFun g₂ v)
  continuous_apply : ∀ v : ℋ, Continuous (fun g : G => toFun g v)

/-- A topological group `G` is compactly generated if it is generated as a subgroup by some compact
subset. -/
def CompactlyGenerated (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤

/-- A topological group `G` has Kazhdan's property (T) if every strongly continuous unitary
representation of `G` with almost invariant vectors has a nonzero invariant vector. -/
def HasPropertyT (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : UnitaryRep G ℋ),
    (∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ v : ℋ, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖π.toFun g v - v‖ < ε) →
    ∃ v : ℋ, v ≠ 0 ∧ ∀ g : G, π.toFun g v = v

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    CompactlyGenerated G → HasPropertyT G →
    ¬ ∃ (H : Subgroup G) (_ : H.FiniteIndex), IsClosed (H : Set G) ∧
      ∃ φ : H → ℤ, (∀ a b : H, φ (a * b) = φ a + φ b) ∧ Continuous φ ∧ Function.Surjective φ := by
  sorry

end OMA.S_mo_435595
