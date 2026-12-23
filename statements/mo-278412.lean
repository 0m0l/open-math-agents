import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Computability.Reduce
import Mathlib.Computability.Primrec.List
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Data.Finsupp.Single
import Mathlib.Tactic.Group
import Mathlib.Tactic.ByContra

/-!
# Undecidable realization with a decidable fundamental group
Source: https://mathoverflow.net/questions/278412/on-decidability-of-a-homeomorphism-with-a-prescribed-pushforward
Credit: @Cameron-Lyons

A negative answer to the proposed word-problem criterion, even for
one fixed closed smooth manifold as both source and target. Use a
direct product of two finite-rank free groups. An input word w on
the old generators specifies the automorphism t ↦ t w, fixing all
other generators. The inverse uses w⁻¹. An induced map on fundamental
groups is specified in universal-cover coordinates: a homeomorphism
with a lift conjugating deck transformations as prescribed. Changing
the lift accounts for the usual inner ambiguity.

We give a uniform reduction from *any* finite presentation R, in
particular one with undecidable word problem (Novikov–Boone).
The geometric input is the universal cover of the handle construction
in the proof header. It consists of the calculation of the second
homotopy module and just finitely many explicit slides. There is no
hypothesis about realizing an arbitrary null word. The reduction
below also checks the word problem of the ambient group directly
on pairs of lists.
-/

namespace OMA.S_mo_278412

open Function Set
open scoped Classical Manifold ContDiff

noncomputable section

variable {n : ℕ}

abbrev Words (α : Type) := List (α × Bool)
abbrev Old (n : ℕ) := FreeGroup (Fin n)
abbrev Wide (n : ℕ) := FreeGroup (Option (Fin n))
abbrev Gamma (n : ℕ) := Wide n × Old n

def old : Old n →* Wide n := FreeGroup.map some

def letter : Wide n := FreeGroup.of none

def subLetter (l r : Old n) : Wide n →* Wide n :=
  FreeGroup.lift (fun a => match a with
    | none => old l * letter * old r
    | some i => FreeGroup.of (some i))

def slide (l r : Old n) : Gamma n →* Gamma n :=
  (subLetter l r).prodMap (MonoidHom.id _)

def change (w : Old n) := slide 1 w

def twist (w : Old n) := slide w⁻¹ w

def ambientWord (n : ℕ) (w : Words (Option (Fin n)) × Words (Fin n)) : Prop :=
  (FreeGroup.mk w.1, FreeGroup.mk w.2) = (1 : Gamma n)

def badWord (R : Set (Old n)) : Prop :=
  ¬ComputablePred (fun w : Words (Fin n) => PresentedGroup.mk R (FreeGroup.mk w) = 1)

def project (R : Set (Old n)) : Wide n →* PresentedGroup R :=
  FreeGroup.lift (fun a => match a with
    | none => 1
    | some i => PresentedGroup.of i)

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
  (p : U → X) (d : Gamma n →* (U ≃ₜ U))

def deck : Prop :=
  IsCoveringMap p ∧ Surjective p ∧
    ∀ u u', p u = p u' ↔ ∃! a, d a u = u'

def realizes (φ : Gamma n →* Gamma n) : Prop :=
  ∃ (h : X ≃ₜ X) (H : U ≃ₜ U), (∀ u, p (H u) = h (p u)) ∧
    ∀ a u, H (d a u) = d (φ a) (H u)

def move (h : U ≃ₜ U) (f : C(Sphere,U)) : C(Sphere,U) :=
  ⟨fun x => h (f x), h.continuous.comp f.continuous⟩

/-- Precisely the attaching list for the 3-handles. -/
def attaching (R : Set (Old n)) : Set (Gamma n) :=
  {(letter,1)} ∪ range (fun i : Fin n => (old (FreeGroup.of i),FreeGroup.of i)) ∪
    (fun r => (old r,1)) '' R

def stabilizer (R : Set (Old n)) := Subgroup.closure (attaching R)

abbrev Cells (R : Set (Old n)) := Gamma n ⧸ stabilizer R

/-- The lifted sphere at each vertex of the universal cover is
identified with its translate by each attaching word. Thus the
free abelian group on the resulting cosets records sphere classes.
All homotopies here are unbased, upstairs in a simply connected space. -/
def sphereClasses (R : Set (Old n)) : Prop :=
  ∃ code : C(Sphere,U) → (Cells R →₀ ℤ), Surjective code ∧
    (∀ f g, f.Homotopic g ↔ code f = code g) ∧
    ∀ a f x, code (move (d a) f)
      (a • x) = code f x

def generatorSlides (R : Set (Old n)) : Prop :=
  (∀ i : Fin n, realizes p d (twist (FreeGroup.of i))) ∧
    ∀ r ∈ R, realizes p d (change r)

theorem main :
    (∀ n, ComputablePred (ambientWord n)) ∧
    (∀ {n : ℕ} (R : Set (Old n)) (g : Gamma n),
      g ∈ stabilizer R ↔ project R g.1 = PresentedGroup.mk R g.2) ∧
    ∀ (n m : ℕ) (_ : 6 ≤ m) (R : Set (Old n)), R.Finite →
    ∀ (X U : Type) [TopologicalSpace X] [TopologicalSpace U]
      [CompactSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
      [SimplyConnectedSpace U] (p : U → X) (d : Gamma n →* (U ≃ₜ U)),
      deck p d → sphereClasses d R → generatorSlides p d R →
      (∀ w, Bijective (change w : Gamma n →* Gamma n) ∧
        (realizes p d (change w) ↔ PresentedGroup.mk R w = 1)) ∧
      (badWord R → ¬ComputablePred
        (fun w : Words (Fin n) => realizes p d (change (FreeGroup.mk w)))) := by
  sorry

end

end OMA.S_mo_278412
