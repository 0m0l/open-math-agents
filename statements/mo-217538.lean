import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pyramidal pieces and the permutation action on an interval power

Source: https://mathoverflow.net/questions/217538

Use the standard geometric model of the interval. The pyramid indexed by a
coordinate has apex the origin and base the facet on which that coordinate is
one. Its points are precisely those for which the indexed coordinate is maximal.
Thus its base is a cube and its other proper faces are obtained by keeping
coordinates zero or identifying them with the maximum coordinate.

A category for the resulting shapes is the opposite of the full subcategory of
finite bounded posets with the following objects: between the two distinguished
bounds, either an antichain, or an antichain with one greatest element adjoined.
Maps preserve the bounds and are monotone. Realize a poset by its monotone
functions to the real unit interval that take the distinguished bounds to zero
and one. Precomposition gives coordinate maps. Inserting zero or one and
identifying a coordinate with the greatest coordinate gives the face inclusions.
Forgetting an unneeded coordinate gives projections, including the retraction
from a pyramid to its cubical base obtained by forgetting the greatest coordinate.
The bounded antichain on n free coordinates is the coproduct of n one-coordinate
objects, so its opposite realizes the ordinary interval power.

For the additional sign-action question, the contradiction already occurs in
dimension three. Each transposition must exchange the interiors of the two
pieces. A full-dimensional cell has a nonempty connected interior, and two
pieces in a decomposition have disjoint interiors. The obstruction is stated
using only these necessary properties.
-/

namespace OMA.S_mo_217538

open Set

abbrev Space (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (Space n) := {x | ∀ i, x i ∈ Icc 0 1}

def pyramid (n : ℕ) (i : Fin n) : Set (Space n) :=
  {x | x ∈ cube n ∧ ∀ j, x j ≤ x i}

def permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Space n) : Space n :=
  x ∘ σ.symm

/-- Bounds and freely named coordinates of a finite coordinate shape. -/
inductive Coord (ι : Type) where
  | zero
  | one
  | var (i : ι)

def value {ι : Type} (x : ι → ℝ) : Coord ι → ℝ
  | .zero => 0
  | .one => 1
  | .var i => x i

/-- With a pivot, all free coordinates lie below it. Without one they form a cube. -/
def admissible {ι : Type} (pivot : Option ι) (x : ι → ℝ) : Prop :=
  (∀ i, x i ∈ Icc 0 1) ∧
  match pivot with
  | none => True
  | some i => ∀ j, x j ≤ x i

/-- The coordinate order of the bounded object, read on its real realization. -/
def coordLE {ι : Type} (p : Option ι) (a b : Coord ι) : Prop :=
  ∀ x, admissible p x → value x a ≤ value x b

abbrev Realization {ι : Type} (p : Option ι) := {x : ι → ℝ // admissible p x}

/-- A map of shapes substitutes constants or source coordinates for target coordinates. -/
structure Substitution {ι κ : Type} (p : Option ι) (q : Option κ) where
  coord : κ → Coord ι
  admissible_pull : ∀ x, admissible p x →
    admissible q (fun k => value x (coord k))

namespace Substitution

def onBounds {ι κ : Type} {p : Option ι} {q : Option κ}
    (s : Substitution p q) : Coord κ → Coord ι
  | .zero => .zero
  | .one => .one
  | .var k => s.coord k

def realize {ι κ : Type} {p : Option ι} {q : Option κ}
    (s : Substitution p q) (x : Realization p) : Realization q :=
  ⟨fun k => value x.val (s.coord k), s.admissible_pull x.val x.property⟩

def id {ι : Type} (p : Option ι) : Substitution p p :=
  ⟨Coord.var, fun _ hx => hx⟩

def comp {ι κ μ : Type} {p : Option ι} {q : Option κ} {r : Option μ}
    (t : Substitution q r) (s : Substitution p q) : Substitution p r :=
  ⟨fun j => s.onBounds (t.coord j), fun x hx => by
    have ht := t.admissible_pull _ (s.admissible_pull x hx)
    have he : (fun j => value x (s.onBounds (t.coord j))) =
        (fun j => value (fun k => value x (s.coord k)) (t.coord j)) := by
      funext j
      cases t.coord j <;> rfl
    rwa [he]⟩

end Substitution

/-- The axis projection and every coordinate-restriction map of a cube. -/
def projection {ι κ : Type} (p : Option ι) (f : κ → ι) :
    Substitution p (none : Option κ) :=
  ⟨fun j => .var (f j), fun _ hx => ⟨fun j => hx.1 (f j), trivial⟩⟩

abbrev Remove {ι : Type} (j : ι) := {k : ι // k ≠ j}

def faceCoords {ι : Type} [DecidableEq ι] (j : ι) (replacement : Coord (Remove j))
    (k : ι) : Coord (Remove j) :=
  if h : k = j then replacement else .var ⟨k, h⟩

/-- The cubical base is obtained by setting the pivot to one. -/
def base {ι : Type} [DecidableEq ι] (i : ι) :
    Substitution (none : Option (Remove i)) (some i) :=
  ⟨faceCoords i .one, fun x hx => by
    have hi : value x (faceCoords i .one i) = 1 := by simp [faceCoords, value]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · by_cases h : k = i
      · subst k
        simp [hi]
      · simpa [faceCoords, h, value] using hx.1 ⟨k, h⟩
    · change value x (faceCoords i .one k) ≤ value x (faceCoords i .one i)
      rw [hi]
      by_cases h : k = i
      · subst k
        simp [hi]
      · simpa [faceCoords, h, value] using (hx.1 ⟨k, h⟩).2⟩

/-- The two side facets set one nonpivot coordinate to zero or to the pivot. -/
def side {ι : Type} [DecidableEq ι] (i j : ι) (hij : i ≠ j) (attached : Bool) :
    Substitution (some (⟨i, hij⟩ : Remove j)) (some i) :=
  let c := if attached then Coord.var ⟨i, hij⟩ else .zero
  ⟨faceCoords j c, fun x hx => by
    have hi : value x (faceCoords j c i) = x ⟨i, hij⟩ := by simp [faceCoords, hij, value]
    have hspecial0 : value x c ∈ Icc 0 1 := by
      cases attached <;> simp [c, value, hx.1]
    have hspecial1 : value x c ≤ x ⟨i, hij⟩ := by
      cases attached <;> simp [c, value, (hx.1 ⟨i, hij⟩).1]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · by_cases h : k = j
      · subst k
        simpa [faceCoords] using hspecial0
      · simpa [faceCoords, h, value] using hx.1 ⟨k, h⟩
    · change value x (faceCoords j c k) ≤ value x (faceCoords j c i)
      rw [hi]
      by_cases h : k = j
      · subst k
        simpa [faceCoords] using hspecial1
      · simpa [faceCoords, h, value] using hx.2 ⟨k, h⟩⟩

/-- Deleting a nonpivot coordinate within a pyramid. -/
def forgetSide {ι : Type} (i j : ι) (hij : i ≠ j) :
    Substitution (some i) (some (⟨i, hij⟩ : Remove j)) :=
  ⟨fun k => .var k, fun _ hx => ⟨fun k => hx.1 k, fun k => hx.2 k⟩⟩

/-- The zero-dimensional bottom face, including the endpoint in dimension one. -/
def apex {ι : Type} (i : ι) : Substitution (none : Option Empty) (some i) :=
  ⟨fun _ => .zero, fun _ _ => ⟨fun _ => by simp [value], fun _ => le_rfl⟩⟩

/-- The cubical faces are obtained by inserting one of the two bounds. -/
def cubeFace {ι : Type} [DecidableEq ι] (i : ι) (upper : Bool) :
    Substitution (none : Option (Remove i)) (none : Option ι) :=
  let c := if upper then Coord.one else Coord.zero
  ⟨faceCoords i c, fun x hx => ⟨fun j => by
    by_cases h : j = i
    · subst j
      cases upper <;> simp [faceCoords, c, value]
    · simpa [faceCoords, h, value] using hx.1 ⟨j, h⟩, trivial⟩⟩

def categoryLaws : Prop :=
  (∀ {ι κ : Type} {p : Option ι} {q : Option κ}
    (s : Substitution p q) {a b : Coord κ},
      coordLE q a b → coordLE p (s.onBounds a) (s.onBounds b)) ∧
  (∀ {ι κ : Type} {p : Option ι} {q : Option κ} (m : Coord κ → Coord ι),
    m .zero = .zero → m .one = .one →
    (∀ a b, coordLE q a b → coordLE p (m a) (m b)) →
    ∃! s : Substitution p q, s.onBounds = m) ∧
  (∀ (n : ℕ) (i : Fin n) (x : Space n),
    (admissible none x ↔ x ∈ cube n) ∧
    (admissible (some i) x ↔ x ∈ pyramid n i)) ∧
  (∀ {ι κ : Type} {p : Option ι} {q : Option κ} (s : Substitution p q),
      (Substitution.id q).comp s = s ∧ s.comp (Substitution.id p) = s) ∧
  (∀ {ι κ μ ν : Type} {p : Option ι} {q : Option κ} {r : Option μ} {v : Option ν}
    (s : Substitution p q) (t : Substitution q r) (u : Substitution r v),
      u.comp (t.comp s) = (u.comp t).comp s) ∧
  (∀ {ι κ μ : Type} {p : Option ι} {q : Option κ} {r : Option μ}
    (s : Substitution p q) (t : Substitution q r) (x : Realization p),
      (t.comp s).realize x = t.realize (s.realize x)) ∧
  (∀ {ι : Type} (p : Option ι) (n : ℕ)
    (f : Fin n → Substitution p (none : Option Unit)),
      ∃! s : Substitution p (none : Option (Fin n)),
        ∀ j, (projection none (fun _ : Unit => j)).comp s = f j) ∧
  (∀ {ι : Type} [DecidableEq ι] (i : ι),
    (projection (some i) (fun k : Remove i => k.val)).comp (base i) =
      Substitution.id none ∧
    ∀ x : Realization (some i), x.val i = 1 ↔
      x ∈ Set.range (base i).realize) ∧
  (∀ {ι : Type} [DecidableEq ι] (i j : ι) (hij : i ≠ j) (attached : Bool),
    (forgetSide i j hij).comp (side i j hij attached) =
      Substitution.id (some (⟨i, hij⟩ : Remove j)) ∧
    ∀ x : Realization (some i), x.val j = (if attached then x.val i else 0) ↔
      x ∈ Set.range (side i j hij attached).realize) ∧
  (∀ {ι : Type} [DecidableEq ι] (i : ι) (upper : Bool),
    (projection (none : Option ι) (fun k : Remove i => k.val)).comp (cubeFace i upper) =
      Substitution.id none ∧
    ∀ x : Realization (none : Option ι), x.val i = (if upper then 1 else 0) ↔
      x ∈ Set.range (cubeFace i upper).realize) ∧
  (∀ {ι : Type} (i : ι) (x : Realization (some i)), x.val i = 0 ↔
    x ∈ Set.range (apex i).realize) ∧
  (∀ (n : ℕ) (i j : Fin n), i ≠ j →
    pyramid n i ∩ pyramid n j = {x ∈ pyramid n i | x j = x i})

theorem main :
    categoryLaws ∧
    (∀ n : ℕ, 0 < n →
      (⋃ i : Fin n, pyramid n i) = cube n ∧
      (∀ i, Convex ℝ (pyramid n i) ∧ (interior (pyramid n i)).Nonempty) ∧
      (∀ i (x : Space n), x ∈ pyramid n i ↔
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ cube n, y i = 1 ∧ x = t • y) ∧
      (∀ i j : Fin n, i ≠ j →
        Disjoint (interior (pyramid n i)) (interior (pyramid n j))) ∧
      (∀ σ : Equiv.Perm (Fin n), ∀ i,
        permute σ '' pyramid n i = pyramid n (σ i))) ∧
    (∀ U V : Set (Space 3), U.Nonempty → IsPreconnected U → Disjoint U V →
      ¬ (∀ i j : Fin 3, i ≠ j →
        permute (Equiv.swap i j) '' U = V ∧
        permute (Equiv.swap i j) '' V = U)) := by
  sorry

end OMA.S_mo_217538
