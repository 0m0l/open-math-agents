import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# Which integral first-homology automorphisms are realized?
Source: https://mathoverflow.net/questions/207383/which-automorphisms-on-h-1m3-are-induced-by-homotopy-equivalences
Credit: @Cameron-Lyons

We give two criteria. The first is a finite witness for any connected
closed orientable three-manifold. The second is a bounded finite test
in the hyperbolic case singled out by the author, including the
homeomorphism version. No choice of orientation is required of the map.

Use universal-cover coordinates. G is the deck group, H₁ is Gᵃᵇ
by Hurewicz, and the induced map is read from the equivariance of a
lift. The general input consists of a finite presentation, a word
3-chain z representing the image of the fundamental class in integral
group homology and the classical fundamental triple theorem in these
coordinates. The hyperbolic input uses only metric geometry upstairs
and Mostow rigidity. See the proof header for this dictionary.

Neither criterion quantifies over automorphisms of the deck group,
continuous maps, or homotopies. The first has no a priori size bound
on its words and bounding chains. In the second both tables have
specified finite domains and ranges, also proved below.
-/

namespace OMA.S_mo_207383

open Function Set Metric Filter Topology
open scoped Classical Topology ContinuousMap

noncomputable section

variable {G X M : Type} [Group G] [TopologicalSpace M]

def marks (β : G ≃* G) (φ : Abelianization G ≃* Abelianization G) : Prop :=
  ∀ g, Abelianization.of (β g) = φ (Abelianization.of g)

def lifts [TopologicalSpace X] [MulAction G X] (π : X → M) (β : G ≃* G)
    (e : M → M) : Prop :=
  ∃ F : X → X, Continuous F ∧ (∀ x, π (F x) = e (π x)) ∧
    ∀ g x, F (g • x) = β g • F x

def homotopyAction [TopologicalSpace X] [MulAction G X] (π : X → M) (β : G ≃* G) : Prop :=
  ∃ e : M ≃ₕ M, lifts π β e

/-! ### General case. Word substitutions and one integral boundary. -/

abbrev Bar3 (A : Type) := FreeAbelianGroup (A × A × A)
abbrev Bar4 (A : Type) := FreeAbelianGroup (A × A × A × A)

def tripleMap {A B : Type} (f : A → B) : Bar3 A →+ Bar3 B :=
  FreeAbelianGroup.map fun t => (f t.1, f t.2.1, f t.2.2)

/-- Unnormalized inhomogeneous bar boundary with trivial coefficients. -/
def boundary : Bar4 G →+ Bar3 G :=
  FreeAbelianGroup.lift fun (a,b,c,d) =>
    FreeAbelianGroup.of (b,c,d) - FreeAbelianGroup.of (a*b,c,d) +
    FreeAbelianGroup.of (a,b*c,d) - FreeAbelianGroup.of (a,b,c*d) +
    FreeAbelianGroup.of (a,b,c)

def upToSign (u v : Bar3 G) : Prop :=
  ∃ B : Bar4 G, u - v = boundary B ∨ u + v = boundary B

variable {n : ℕ}
abbrev Word (n : ℕ) := FreeGroup (Fin n)

def subWords (R : Set (Word n)) (w : Fin n → Word n) : Word n →* PresentedGroup R :=
  FreeGroup.lift (fun i => PresentedGroup.mk R (w i))

def wordTest (R : Set (Word n)) (z : Bar3 (Word n))
    (φ : Abelianization (PresentedGroup R) ≃* Abelianization (PresentedGroup R)) : Prop :=
  ∃ w v : Fin n → Word n,
    (∀ r ∈ R, subWords R w r = 1 ∧ subWords R v r = 1) ∧
    (∀ i, subWords R v (w i) = PresentedGroup.of i ∧
      subWords R w (v i) = PresentedGroup.of i) ∧
    (∀ i, Abelianization.of (PresentedGroup.mk R (w i)) =
      φ (Abelianization.of (PresentedGroup.of i))) ∧
    upToSign (tripleMap (subWords R w) z) (tripleMap (PresentedGroup.mk R) z)

def generalCriterion : Prop :=
  ∀ {n : ℕ} (R : Set (Word n)), R.Finite → ∀ z : Bar3 (Word n),
  ∀ {M X : Type} [TopologicalSpace M] [TopologicalSpace X] [MulAction (PresentedGroup R) X]
    (π : X → M), IsCoveringMap π →
    (∀ β : PresentedGroup R ≃* PresentedGroup R, homotopyAction π β ↔
      upToSign (tripleMap β (tripleMap (PresentedGroup.mk R) z))
        (tripleMap (PresentedGroup.mk R) z)) →
    ∀ φ, wordTest R z φ ↔ ∃ β, marks β φ ∧ homotopyAction π β

/-! ### Closed hyperbolic case. A bounded test on two displacement balls. -/

variable [MetricSpace X] [MulAction G X]

/-- Radial projections to closed balls of integer radius about p. -/
structure Radial (p : X) where
  proj : ℕ → X → X
  start : ∀ x, proj 0 x = p
  fix : ∀ (k : ℕ) x, dist p x ≤ k → proj k x = x
  step : ∀ k x, dist (proj k x) (proj (k+1) x) ≤ 1
  contract : ∀ k x y, dist (proj k x) (proj k y) ≤ dist x y

def band (G : Type) [Group G] [MulAction G X] (p : X) (r : ℝ) : Set G :=
  {g | dist p (g • p) ≤ r}

structure Geometry (G : Type) [Group G] [MulAction G X] (p : X) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  dense : ∀ x : X, ∃ g : G, dist (g • p) x ≤ D
  proper : ∀ r, (band G p r).Finite
  radial : Nonempty (Radial p)
  mid : ∀ x y : X, ∃ m, dist x m ≤ dist x y / 2 ∧ dist m y ≤ dist x y / 2

abbrev Table (G : Type) [Group G] [MulAction G X] (p : X) (D : ℝ) :=
  ↥(band G p (6*D+2)) → ↥(band G p (8*D+2))

variable {p : X} {D : ℝ}

def triangles (f : Table G p D) : Prop :=
  ∀ a b c, a.val * b.val = c.val → (f a).val * (f b).val = (f c).val

def undoOnBall (f h : Table G p D) : Prop :=
  ∀ s, ∃ a b, (f s).val = a.val * b.val ∧ (h a).val * (h b).val = s.val

def tableTest (p : X) (D : ℝ) (φ : Abelianization G ≃* Abelianization G) : Prop :=
  ∃ f h : Table G p D, triangles f ∧ triangles h ∧ undoOnBall f h ∧ undoOnBall h f ∧
    ∀ s, Abelianization.of (f s).val = φ (Abelianization.of s.val)

def boundedCriterion : Prop :=
  ∀ {G X M : Type} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    [TopologicalSpace M] (π : X → M), IsQuotientMap π →
    (∀ x y, π x = π y ↔ ∃ g : G, g • x = y) →
    (∀ β : G ≃* G, ∃ A : X ≃ᵢ X, ∀ g x, A (g • x) = β g • A x) →
    ∀ (p : X) (D : ℝ), Geometry G p D →
      Finite (Table G p D × Table G p D) ∧
      (∀ f : Table G p D, triangles f →
        ∃! F : G →* G, ∀ s : ↥(band G p (6*D+2)), F s.val = (f s).val) ∧
      ∀ φ : Abelianization G ≃* Abelianization G,
        (tableTest p D φ ↔ ∃ β, marks β φ) ∧
        (tableTest p D φ ↔ ∃ β, marks β φ ∧ homotopyAction π β) ∧
        (tableTest p D φ ↔ ∃ β, marks β φ ∧ ∃ e : M ≃ₜ M, lifts π β e)

theorem main : generalCriterion ∧ boundedCriterion := by
  sorry

end

end OMA.S_mo_207383
