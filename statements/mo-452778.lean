import Mathlib

/-!
# Minimal faithful modules over acyclic quiver path algebras

Source: https://mathoverflow.net/questions/452778
Credit: @kent234535

Decompose a module into indecomposable quiver representations. For each
source s and sink t, take the paths s → t as columns and stack their
action matrices on the summands. The minimal faithful modules are precisely
the sums for which all these matrices have full column rank and each
summand has a private witness: some linear combination of paths from one
source to one sink acts nontrivially on that summand and trivially on all
the others. The zero-length path at an isolated vertex participates.

For a path algebra module, the mutually orthogonal vertex idempotents
split the module into vertex spaces, and each path acts from its starting
space to its ending space. Conversely, extend the path maps by zero on
the other vertex spaces and then extend linearly. The identity and
composition laws give the path algebra action, with noncomposable path
products acting by zero. We group coefficients by endpoint pair and
give the full action on each summand by its matrix of vertex blocks.
On a direct sum, a path algebra element acts by zero exactly when it
acts by zero on every summand. The theorem applies to every finite
indecomposable decomposition. For finite-dimensional modules,
Krull–Schmidt makes the deletion test independent of the chosen
decomposition. A finite acyclic quiver admits the height used here by
topological ordering.
-/

namespace OMA.S_mo_452778

open Quiver

universe u v w

structure PathRep (K : Type u) [Field K] (V : Type v) [Quiver V] where
  space : V → ModuleCat.{w} K
  action : ∀ {x y}, Quiver.Path x y → space x →ₗ[K] space y
  identity : ∀ x, action (Quiver.Path.nil : Quiver.Path x x) = LinearMap.id
  compose : ∀ {x y z} (p : Quiver.Path x y) (q : Quiver.Path y z),
    action (p.comp q) = (action q).comp (action p)

def IsSource {V : Type v} [Quiver V] (x : V) : Prop := ∀ y, IsEmpty (y ⟶ x)
def IsSink {V : Type v} [Quiver V] (x : V) : Prop := ∀ y, IsEmpty (x ⟶ y)

def PathColumn {K : Type u} [Field K] {V : Type v} [Quiver V] {ι : Type*}
    (M : ι → PathRep K V) (S : Set ι) {x y : V} (p : Quiver.Path x y) :
    ∀ i : S, (M i).space x →ₗ[K] (M i).space y :=
  fun i => (M i).action p

noncomputable def BlockAction {K : Type u} [Field K] {V : Type v} [Quiver V]
    (M : PathRep K V) {x y : V} : (Quiver.Path x y →₀ K) →ₗ[K] (M.space x →ₗ[K] M.space y) :=
  Finsupp.linearCombination K (fun p => M.action p)

/-- Coefficients of the path algebra grouped by endpoints, for a finite vertex set. -/
abbrev PathCoefficients (K : Type u) [Field K] (V : Type v) [Quiver V] :=
  ∀ x y : V, Quiver.Path x y →₀ K

/-- The linear action of the path algebra on the vertex-space sum of one representation. -/
noncomputable def RepresentationAction {K : Type u} [Field K] {V : Type v} [Quiver V]
    [Fintype V] (M : PathRep K V) :
    PathCoefficients K V →ₗ[K] Module.End K (∀ x : V, M.space x) where
  toFun a := LinearMap.pi fun y =>
    ∑ x : V, (BlockAction M (a x y)).comp (LinearMap.proj x)
  map_add' a b := by
    apply LinearMap.ext
    intro z
    funext y
    simp [Finset.sum_add_distrib]
  map_smul' c a := by
    apply LinearMap.ext
    intro z
    funext y
    simp [Finset.smul_sum]

def Faithful {K : Type u} [Field K] {V : Type v} [Quiver V] [Fintype V] {ι : Type*}
    (M : ι → PathRep K V) (S : Set ι) : Prop :=
  Function.Injective (LinearMap.pi fun i : S => RepresentationAction (M i))

def FullSourceSinkRank {K : Type u} [Field K] {V : Type v} [Quiver V] {ι : Type*}
    (M : ι → PathRep K V) (S : Set ι) : Prop :=
  ∀ x y : V, IsSource x → IsSink y →
    LinearIndependent K (PathColumn M S (x := x) (y := y))

def PrivateWitness {K : Type u} [Field K] {V : Type v} [Quiver V] {ι : Type*}
    (M : ι → PathRep K V) (S : Set ι) (i : ι) : Prop :=
  ∃ x y : V, IsSource x ∧ IsSink y ∧ ∃ c : Quiver.Path x y →₀ K,
    BlockAction (M i) c ≠ 0 ∧ ∀ j ∈ S, j ≠ i → BlockAction (M j) c = 0

/-- For a family of indecomposable summands, this is the minimal-faithfulness test. -/
theorem main : ∀ {K : Type u} [Field K] {V : Type v} [Quiver V] [Fintype V]
    {ι : Type*} {N : ℕ}
    (height : V → Fin (N + 1))
    (increases : ∀ {x y}, (x ⟶ y) → height x < height y)
    (M : ι → PathRep K V) (S : Set ι),
    (Faithful M S ∧ ∀ i ∈ S, ¬ Faithful M (S \ {i})) ↔
      (FullSourceSinkRank M S ∧ ∀ i ∈ S, PrivateWitness M S i) := by
  sorry

end OMA.S_mo_452778
