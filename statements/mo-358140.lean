import Mathlib

/-!
# A word-count criterion for preservation of pressure

Source: https://mathoverflow.net/questions/358140

Present the factor as a projection from a subshift over `B × C` onto a
subshift over `B`. This is a general presentation: the graph of a factor,
with the output and original input symbols as its two coordinates, is
conjugate to the original domain. We use right shifts and right Følner sets.

If every output word has at most subexponentially many lifts, uniformly in
the output word, then the factor preserves pressure for every continuous
potential. It suffices that the auxiliary coordinate itself have
subexponential window counts. The theorem also verifies a factor outside
both cases mentioned in the question: project the product of the full
binary shift and the at-most-one-marker shift over the integers onto its
first coordinate. The auxiliary shift has at most `|W| + 1` words on any
finite window `W`, every fiber is infinite, and the target admits two
distinct invariant Borel probability measures.

Pressure uses cylinder partition sums: for each cylinder on the orbit
window `F * (insert 1 D)` use the supremum of the exponential of the
orbit sum, then sum over all cylinders. These windows give the usual
cofinal family of symbolic observations. We express the supremum over
observation windows of the limsup of the normalized logarithmic sums by
its upper growth thresholds. The proof works for any sequence of
nonempty finite sampling sets, in particular for Følner sequences.
-/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace OMA.S_mo_358140

structure Subshift (G A : Type*) [Group G] [TopologicalSpace A] where
  carrier : Set (G → A)
  closed : IsClosed carrier
  shift_mem : ∀ (g : G) (x : G → A), x ∈ carrier → (fun h => x (g * h)) ∈ carrier

variable {G B C : Type*} [Group G] [DecidableEq G]
  [Fintype B] [Fintype C] [TopologicalSpace B] [TopologicalSpace C]

abbrev Subshift.Point {A : Type*} [TopologicalSpace A] (S : Subshift G A) :=
  ↥S.carrier

def Subshift.shift {A : Type*} [TopologicalSpace A] (S : Subshift G A)
    (g : G) (x : S.Point) : S.Point :=
  ⟨fun h => x.1 (g * h), S.shift_mem g x.1 x.2⟩

def window (F D : Finset G) : Finset G :=
  F.biUnion fun g => (insert 1 D).image fun h => g * h

abbrev Word (A : Type*) (W : Finset G) := (i : W) → A

def word {A : Type*} (W : Finset G) (x : G → A) : Word A W := fun i => x i

def first (x : G → B × C) : G → B := fun g => (x g).1

def second (x : G → B × C) : G → C := fun g => (x g).2

def factor (X : Subshift G (B × C)) (Y : Subshift G B)
    (hπ : ∀ x : X.Point, first x.1 ∈ Y.carrier) (x : X.Point) : Y.Point :=
  ⟨first x.1, hπ x⟩

def orbitWeight (Y : Subshift G B) (F : Finset G) (f : Y.Point → ℝ)
    (y : Y.Point) : ℝ :=
  Real.exp (∑ g ∈ F, f (Y.shift g y))

/-- The weight of an empty cylinder is zero. -/
def cylinderWeight {T : Type*} (p : T → Prop) (u : T → ℝ) : ℝ :=
  sSup (insert 0 (u '' {x | p x}))

def lifts (X : Subshift G (B × C)) (W : Finset G) (b : Word B W) :
    Finset (Word C W) := by
  classical
  exact Finset.univ.filter fun c =>
    ∃ x : X.Point, word W (first x.1) = b ∧ word W (second x.1) = c

def auxiliaryWords (Z : Set (G → C)) (W : Finset G) : Finset (Word C W) := by
  classical
  exact Finset.univ.filter fun c => ∃ z ∈ Z, word W z = c

def yCylinder (Y : Subshift G B) (F W : Finset G) (f : Y.Point → ℝ)
    (b : Word B W) : ℝ :=
  cylinderWeight (fun y : Y.Point => word W y.1 = b) (orbitWeight Y F f)

def xCylinder (X : Subshift G (B × C)) (Y : Subshift G B)
    (hπ : ∀ x : X.Point, first x.1 ∈ Y.carrier)
    (F W : Finset G) (f : Y.Point → ℝ) (b : Word B W) (c : Word C W) : ℝ :=
  cylinderWeight (fun x : X.Point => word W (first x.1) = b ∧ word W (second x.1) = c)
    (fun x => orbitWeight Y F f (factor X Y hπ x))

def yPartition (Y : Subshift G B) (f : Y.Point → ℝ) (F W : Finset G) : ℝ :=
  ∑ b : Word B W, yCylinder Y F W f b

/-- Group the source cylinders by their first-coordinate word. -/
def xPartition (X : Subshift G (B × C)) (Y : Subshift G B)
    (hπ : ∀ x : X.Point, first x.1 ∈ Y.carrier)
    (f : Y.Point → ℝ) (F W : Finset G) : ℝ :=
  ∑ b : Word B W, ∑ c ∈ lifts X W b, xCylinder X Y hπ F W f b c

def upperPressure (F : ℕ → Finset G) (partition : Finset G → Finset G → ℝ) : EReal :=
  sInf ((fun r : ℝ => (r : EReal)) '' {r : ℝ |
    ∀ (D : Finset G) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      partition (F n) (window (F n) D) ≤ Real.exp ((r + ε) * (F n).card)})

def SubexponentialLifts (X : Subshift G (B × C)) (F : ℕ → Finset G) : Prop :=
  ∀ (D : Finset G) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ∀ b : Word B (window (F n) D),
      ((lifts X (window (F n) D) b).card : ℝ) ≤ Real.exp (ε * (F n).card)

def SubexponentialAuxiliary (Z : Set (G → C)) (F : ℕ → Finset G) : Prop :=
  ∀ (D : Finset G) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ((auxiliaryWords Z (window (F n) D)).card : ℝ) ≤ Real.exp (ε * (F n).card)

def PressureCriterion (G B C : Type*) [Group G] [DecidableEq G]
    [Fintype B] [Fintype C] [TopologicalSpace B] [TopologicalSpace C] : Prop :=
    ∀ [DiscreteTopology B] [DiscreteTopology C]
      (X : Subshift G (B × C)) (Y : Subshift G B)
      (hπ : ∀ x : X.Point, first x.1 ∈ Y.carrier),
    Function.Surjective (factor X Y hπ) → ∀ F : ℕ → Finset G,
    (SubexponentialLifts X F → ∀ (f : Y.Point → ℝ), Continuous f →
      upperPressure F (xPartition X Y hπ f) = upperPressure F (yPartition Y f)) ∧
    (∀ Z : Set (G → C), (∀ x : X.Point, second x.1 ∈ Z) →
      SubexponentialAuxiliary Z F → SubexponentialLifts X F)

/-- Nonempty finite sampling sets with vanishing normalized right-translation boundary. -/
def RightFolner {H : Type*} [Group H] [DecidableEq H] (F : ℕ → Finset H) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ g : H,
    let shifted := fun n => (F n).image (fun x => x * g)
    Tendsto (fun n => (((F n \ shifted n) ∪ (shifted n \ F n)).card : ℝ) /
      (F n).card) atTop (𝓝 0)

abbrev IntGroup := Multiplicative ℤ

def intInterval (a b : ℤ) : Finset IntGroup :=
  (Finset.Ico a b).map ⟨Multiplicative.ofAdd, fun _ _ h => congrArg Multiplicative.toAdd h⟩

/-- The integer intervals `[0, n + 1)`, viewed in multiplicative notation. -/
def integerWindows (n : ℕ) : Finset IntGroup := intInterval 0 ((n : ℤ) + 1)

scoped instance boolTopology : TopologicalSpace Bool := ⊥
scoped instance boolDiscrete : DiscreteTopology Bool := ⟨rfl⟩

/-- These configurations cannot have two distinct coordinates marked `true`. -/
def markerSet (H : Type*) : Set (H → Bool) :=
  ⋂ (i : H) (j : H) (_ : i ≠ j), ({z | z i = false} ∪ {z | z j = false})

def binaryShift : Subshift IntGroup Bool where
  carrier := Set.univ
  closed := isClosed_univ
  shift_mem _ _ _ := Set.mem_univ _

def markerProduct : Subshift IntGroup (Bool × Bool) where
  carrier := second ⁻¹' markerSet IntGroup
  closed := by
    have h : IsClosed (markerSet IntGroup) := by
      unfold markerSet
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact (isClosed_singleton.preimage (continuous_apply i)).union
        (isClosed_singleton.preimage (continuous_apply j))
    exact h.preimage (continuous_pi fun i => continuous_snd.comp (continuous_apply i))
  shift_mem g x hx := by
    change second x ∈ markerSet IntGroup at hx
    change (fun i => second x (g * i)) ∈ markerSet IntGroup
    simp only [markerSet, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    exact fun i j hij => hx (g * i) (g * j) (fun he => hij (mul_left_cancel he))

def projectMarker : markerProduct.Point → binaryShift.Point :=
  factor markerProduct binaryShift (fun _ => Set.mem_univ _)

scoped instance binaryMeasurableSpace : MeasurableSpace binaryShift.Point := borel _
scoped instance binaryBorelSpace : BorelSpace binaryShift.Point := ⟨rfl⟩

open MeasureTheory

def MarkerExample : Prop :=
  RightFolner integerWindows ∧
  (∀ W : Finset IntGroup,
    (auxiliaryWords (markerSet IntGroup) W).card ≤ W.card + 1) ∧
  SubexponentialAuxiliary (markerSet IntGroup) integerWindows ∧
  SubexponentialLifts markerProduct integerWindows ∧
  Continuous projectMarker ∧ Function.Surjective projectMarker ∧
  (∀ g x, projectMarker (markerProduct.shift g x) = binaryShift.shift g (projectMarker x)) ∧
  (∀ y : binaryShift.Point, Set.Infinite (projectMarker ⁻¹' {y})) ∧
  (∃ μ ν : Measure binaryShift.Point,
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
    ∀ g : IntGroup, MeasurePreserving (binaryShift.shift g) μ μ ∧
      MeasurePreserving (binaryShift.shift g) ν ν) ∧
  upperPressure integerWindows
    (xPartition markerProduct binaryShift (fun _ => Set.mem_univ _) (fun _ => 0)) =
  upperPressure integerWindows (yPartition binaryShift (fun _ => 0))

/-- The word-count criterion and an equal-entropy example outside both named cases. -/
theorem main :
    (∀ (G B C : Type*) [Group G] [DecidableEq G]
      [Fintype B] [Fintype C] [TopologicalSpace B] [TopologicalSpace C],
      PressureCriterion G B C) ∧ MarkerExample := by sorry

end OMA.S_mo_358140
