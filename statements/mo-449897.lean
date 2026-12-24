import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering the Fourier algebra of a group direct limit
Source: https://mathoverflow.net/questions/449897/fourier-algebra-of-the-direct-limit-of-groups
Credit: @Cameron-Lyons

We take the usual locally compact Hausdorff setting for Eymard's A(G).
The motivating case in the comments is a directed union by subgroup
embeddings. We only require every finite set to lift to a common stage.
In particular we need neither a countable system nor open subgroups.

The definition uses the continuous positive definite two-by-two kernel
form of a Fourier–Stieltjes coefficient of norm at most r. Indeed two
vectors of norm at most √r give this kernel by taking the Gram matrix of
their translates. Conversely the translates of the coordinate vectors
in the Gram space give the unitary representation, continuous by the
continuity of the diagonal coefficients. A(G) is the B(G)-norm closure
of the compactly supported members of B(G).

The answer for closed embeddings uses just A(H i) with its norm,
pointwise restriction and the topology on the union. For arbitrary
continuous homomorphisms the same recipe works with B(H i) in place
of A(H i). This variant matters since even the pullback of a constant
on the one-point group need not belong to the source Fourier algebra.
-/

namespace OMA.S_mo_449897

open Function Filter Set
open scoped Classical Topology ComplexOrder ComplexConjugate InnerProductSpace BigOperators

noncomputable section

abbrev Kernel (G : Type*) := Matrix (Bool × G) (Bool × G) ℂ

/-- Invariant Gram matrix with prescribed cross coefficient. -/
def Realizes {G : Type*} [Group G] (u : G → ℂ) (r : ℝ) (K : Kernel G) : Prop :=
  K.PosSemidef ∧ (∀ p q, ‖K p q‖ ≤ r) ∧
    (∀ a b : G, K (false,a) (true,b) = u (a⁻¹ * b)) ∧
    ∀ (t : G) (i j : Bool) (a b : G), K (i,t * a) (j,t * b) = K (i,a) (j,b)

/-- Closed ball about zero for the Fourier–Stieltjes norm.
On A(G) this is the Fourier norm. -/
def Ball {G : Type*} [Group G] [TopologicalSpace G] (u : G → ℂ) (r : ℝ) : Prop :=
  ∃ K : Kernel G, Realizes u r K ∧
    ∀ i j : Bool, Continuous fun x : G => K (i,1) (j,x)

def FS {G : Type*} [Group G] [TopologicalSpace G] : Set (G → ℂ) :=
  {u | ∃ r, Ball u r}

def Fourier {G : Type*} [Group G] [TopologicalSpace G] : Set (G → ℂ) :=
  {u | u ∈ FS ∧ ∀ ε : ℝ, 0 < ε →
    ∃ v ∈ FS, HasCompactSupport v ∧ Ball (u - v) ε}

/-- Compatible bounded families whose common point values are continuous
for the topology of the limit. All coefficient tests are on the stages.
The witness u just assigns the common values on overlaps. -/
def Families {I G : Type*} {H : I → Type*} [Group G] [TopologicalSpace G]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (φ : ∀ i, H i →* G) (E : ∀ i, Set (H i → ℂ)) (F : ∀ i, H i → ℂ) : Prop :=
  (∀ i, F i ∈ E i) ∧ (∃ R : ℝ, ∀ i, Ball (F i) R) ∧
    ∃ u : G → ℂ, Continuous u ∧ ∀ i, u ∘ φ i = F i

/-- Closure in the supremum of the stage norms of those families
whose values vanish off a *single* compact subset of the limit. -/
def Recovered {I G : Type*} {H : I → Type*} [Group G] [TopologicalSpace G]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (φ : ∀ i, H i →* G) (E : ∀ i, Set (H i → ℂ)) (F : ∀ i, H i → ℂ) : Prop :=
  Families φ E F ∧ ∀ ε : ℝ, 0 < ε →
    ∃ W : ∀ i, H i → ℂ, Families φ E W ∧
      (∃ L : Set G, IsCompact L ∧ ∀ i x, φ i x ∉ L → W i x = 0) ∧
      ∀ i, Ball (F i - W i) ε

def Covers {I G : Type*} {H : I → Type*} [Group G] [∀ i, Group (H i)]
    (φ : ∀ i, H i →* G) : Prop :=
  ∀ s : Finset G, ∃ i, ∀ g ∈ s, ∃ x, φ i x = g

theorem main :
    ∀ (I G : Type*) (H : I → Type*) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
      [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
      [∀ i, LocallyCompactSpace (H i)]
      (φ : ∀ i, H i →* G), (∀ i, Continuous (φ i)) → Covers φ →
      (∀ (u : G → ℂ) (r : ℝ), Continuous u →
        (Ball u r ↔ ∀ i, Ball (u ∘ φ i) r)) ∧
      (∀ F, Recovered φ (fun _ => FS) F ↔
        ∃! u : G → ℂ, u ∈ Fourier ∧ ∀ i, u ∘ φ i = F i) ∧
      ((∀ i, Topology.IsClosedEmbedding (φ i)) →
        ∀ F, Recovered φ (fun _ => Fourier) F ↔
          ∃! u : G → ℂ, u ∈ Fourier ∧ ∀ i, u ∘ φ i = F i) := by
  sorry

end

end OMA.S_mo_449897

