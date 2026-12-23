import Mathlib

/-!
# Polygon illumination with perturbed reflections

Source: https://mathoverflow.net/questions/74817
Question by Gjergji Zaimi, MathOverflow (2011), CC BY-SA.
Credit: @EHRobinson

We use the ordinary optics convention of measuring incidence from the normal.
The ray keeps its tangential sense. At exact normal incidence the unsigned law
does not distinguish the two outgoing senses, so either is allowed. A vertex
can receive light but has no reflecting normal. The target is the closed room.
-/

namespace OMA.S_mo_74817

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Edges run cyclically from each vertex to the next. -/
noncomputable def edge {n : ℕ} [NeZero n] (v : Fin n → Point) (i : Fin n) (t : ℝ) : Point :=
  AffineMap.lineMap (v i) (v (i + 1)) t

/-- The half-open edges parameterize a simple closed polygonal curve exactly
once. The bounded open room has this curve as its entire boundary. -/
structure Room (n : ℕ) [NeZero n] where
  vertex : Fin n → Point
  simple : ∀ (i j : Fin n) (s t : ℝ), s ∈ Set.Ico 0 1 → t ∈ Set.Ico 0 1 →
    edge vertex i s = edge vertex j t → i = j ∧ s = t
  noncollinear : ∀ i : Fin n,
    ¬ Collinear ℝ ({vertex i, vertex (i + 1), vertex (i + 1 + 1)} : Set Point)
  inside : Set Point
  isOpen_inside : IsOpen inside
  connected_inside : IsConnected inside
  bounded_inside : Bornology.IsBounded inside
  boundary : frontier inside = {p | ∃ i t, t ∈ Set.Ico 0 1 ∧ p = edge vertex i t}

/-- Unsigned angle with the wall normal, computed from the tangential component. -/
noncomputable def incidence (v tangent : Point) : ℝ :=
  Real.arcsin (|inner ℝ v tangent| / (‖v‖ * ‖tangent‖))

noncomputable def reflectedAngle (c α : ℝ) : ℝ :=
  if c ≤ 1 then c * α + (1 - c) * Real.pi / 2 else α / c

def Reflects {n : ℕ} [NeZero n] (P : Room n) (c : Fin n → ℝ)
    (a b d : Point) : Prop :=
  ∃ (i : Fin n) (t : ℝ), t ∈ Set.Ioo 0 1 ∧ b = edge P.vertex i t ∧
    let tangent := P.vertex (i + 1) - P.vertex i
    inner ℝ (b - a) tangent * inner ℝ (d - b) tangent ≥ 0 ∧
      incidence (d - b) tangent = reflectedAngle (c i) (incidence (b - a) tangent)

/-- A nonzero ray segment stays inside the room until it reaches its endpoint. -/
def Leg (U : Set Point) (a b : Point) : Prop :=
  a ≠ b ∧ openSegment ℝ a b ⊆ U

/-- Starting with a leg from a to b, reach z after exactly k reflections. -/
def Ray {n : ℕ} [NeZero n] (P : Room n) (c : Fin n → ℝ) :
    ℕ → Point → Point → Point → Prop
  | 0, a, b, z => Leg P.inside a b ∧ b = z
  | k + 1, a, b, z => Leg P.inside a b ∧
      ∃ d, Reflects P c a b d ∧ Ray P c k b d z

def Illuminable {n : ℕ} [NeZero n] (P : Room n) (c : Fin n → ℝ) : Prop :=
  ∃ s ∈ P.inside, ∀ z ∈ closure P.inside, z = s ∨ ∃ k b, Ray P c k s b z

/-- Arbitrary closeness to ordinary reflection also implies the unrestricted
existence asked for first. The source allows index zero. -/
theorem main :
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P : Room n,
    ∀ ε : ℝ, 0 < ε → ∃ c : Fin n → ℝ,
      (∀ i, 0 ≤ c i ∧ |c i - 1| < ε) ∧ Illuminable P c := by
  sorry

end OMA.S_mo_74817
