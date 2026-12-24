import Mathlib

open Set
open scoped unitInterval

namespace OMA.S_mo_362051

section Construction

variable {X ι : Type*} [TopologicalSpace X]

/-- The combinatorial neighborhood relation on the compactification, before taking
closure. Each point of a closed simplex is related to each point of a nearby simplex. -/
def cellPairs (cell : ι → Set X) (near : ι → ι → Prop) : Set (X × X) :=
  {p | ∃ i j, near i j ∧ p.1 ∈ cell i ∧ p.2 ∈ cell j}

/-- The closed simplices of a Rips complex, locally finite away from the boundary. -/
structure RipsData (Z : Set X) (cell : ι → Set X) (near : ι → ι → Prop) : Prop where
  closedCell : ∀ i, IsClosed (cell i)
  cellInInterior : ∀ i, cell i ⊆ Zᶜ
  interiorCovered : ∀ x ∉ Z, ∃ i, x ∈ cell i
  locallyFinite : ∀ x ∉ Z, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    {i | (cell i ∩ U).Nonempty}.Finite
  nearRefl : ∀ i, near i i

/-- The boundary neighborhood basis in terms of vertex Gromov products, and the
uniform variation of those products across a fixed combinatorial neighborhood. -/
structure GromovNeighborhoods {V : Type*} (Z : Set X) (cell : ι → Set X)
    (near : ι → ι → Prop) (vertices : ι → Set V) (overlap : X → V → ℝ) : Prop where
  controlsCells : ∀ z ∈ Z, ∀ U : Set X, IsOpen U → z ∈ U →
    ∃ r : ℝ, ∀ i, (∀ v ∈ vertices i, r < overlap z v) → cell i ⊆ U
  detectsVertex : ∀ z ∈ Z, ∀ r : ℝ, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
    ∀ i, (cell i ∩ U).Nonempty → ∃ v ∈ vertices i, r < overlap z v
  boundedVariation : ∃ L : ℝ, ∀ z ∈ Z, ∀ i j, near i j →
    ∀ v ∈ vertices i, ∀ w ∈ vertices j, |overlap z v - overlap z w| ≤ L

def NearAtBoundary (Z : Set X) (cell : ι → Set X) (near : ι → ι → Prop) : Prop :=
  ∀ z ∈ Z, ∀ U : Set X, IsOpen U → z ∈ U →
    ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ p ∈ cellPairs cell near,
      (p.1 ∈ V → p.2 ∈ U) ∧ (p.2 ∈ V → p.1 ∈ U)

def pushTrace (H : C(I × X, X)) (K : Set X) : Set X := H '' (univ ×ˢ K)

def endImage (H : C(I × X, X)) : Set X := (fun x => H (1, x)) '' univ

structure PushesOff (H : C(I × X, X)) (Z A : Set X) : Prop where
  startsAtId : ∀ x, H (0, x) = x
  fixesA : ∀ t x, x ∈ A → H (t, x) = x
  leavesBoundary : ∀ t, t ≠ 0 → ∀ x ∉ A, H (t, x) ∉ Z

def IsCellUnion (cell : ι → Set X) (S : Set X) : Prop :=
  ∃ J : Set ι, S = ⋃ j ∈ J, cell j

/-- A union of closed simplices with its index set closed under taking faces. -/
def IsCellSubcomplex (cell : ι → Set X) (S : Set X) : Prop :=
  ∃ J : Set ι, S = (⋃ j ∈ J, cell j) ∧
    ∀ i j, j ∈ J → cell i ⊆ cell j → i ∈ J

/-- Closed sets required by part (3) of MO 362051. The track and endpoint conditions
supply the homotopies of pairs used for property (i) of Bestvina–Mess. The compact
space X models the union of the Rips complex with its boundary Z. -/
structure ClosedSets (Z A : Set X) (cell : ι → Set X) (near : ι → ι → Prop)
    (H : C(I × X, X)) where
  B₀ : Set X
  B₁ : Set X
  B₂ : Set X
  closed₀ : IsClosed B₀
  closed₁ : IsClosed B₁
  closed₂ : IsClosed B₂
  nested₀ : B₁ ⊆ B₀
  nested₁ : B₂ ⊆ B₁
  boundary₀ : B₀ ∩ Z = A
  boundary₁ : B₁ ∩ Z = A
  boundary₂ : B₂ ∩ Z = A
  cells₀ : IsCellSubcomplex cell (B₀ \ Z)
  cells₁ : IsCellSubcomplex cell (B₁ \ Z)
  cells₂ : IsCellSubcomplex cell (B₂ \ Z)
  endpoint : endImage H ⊆ B₂
  track₀ : pushTrace H B₁ ⊆ B₀
  track₁ : pushTrace H B₂ ⊆ B₁
  allNearCells : ∀ i j, near i j → (cell i ∩ B₁).Nonempty → cell j ⊆ B₀

end Construction

/-- The compactified coordinate of vertex `n` of the radius-one Rips line of ℤ. -/
noncomputable def lineVertex (n : ℤ) : ℝ := (n : ℝ) / (1 + |(n : ℝ)|)

/-- The integer vertices and closed edges of the Rips line, whose endpoints at infinity
are the two endpoints of the interval [-1,1]. -/
def lineCell (i : ℤ × Bool) : Set ℝ :=
  if i.2 then Icc (lineVertex i.1) (lineVertex (i.1 + 1)) else {lineVertex i.1}

noncomputable def linePush (t x : ℝ) : ℝ := -1 + (1 - 3 * t / 8) * (x + 1)

/-- The literal time-one image proposed in the question. The pushing homotopy takes
the whole compactification interval as its source at time one and fixes A = {-1}. -/
def rawLineImage : Set ℝ := linePush 1 '' Icc (-1) 1

/-- Answer to the construction in part (3). The topological thickening supplies all
three closed sets, including the combinatorial neighborhood in (iii). On the
compactified Rips line, the time-one image still truncates a cell after both
boundary endpoints are removed. -/
theorem main :
    (∀ {X ι V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (Z A : Set X) (cell : ι → Set X) (near : ι → ι → Prop)
      (vertices : ι → Set V) (overlap : X → V → ℝ) (H : C(I × X, X)),
      A ⊆ Z → RipsData Z cell near → GromovNeighborhoods Z cell near vertices overlap →
      PushesOff H Z A →
      Nonempty (ClosedSets Z A cell near H)) ∧
    (Continuous (fun p : ℝ × ℝ => linePush p.1 p.2) ∧
      (∀ x, linePush 0 x = x) ∧ (∀ t, linePush t (-1) = -1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, linePush t x ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioc (-1 : ℝ) 1, linePush t x ∈ Ioo (-1 : ℝ) 1) ∧
      ¬ IsCellUnion lineCell (rawLineImage \ ({-1, 1} : Set ℝ))) := by
  sorry

end OMA.S_mo_362051
