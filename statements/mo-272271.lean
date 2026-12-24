import Mathlib

/-!
# Classification of polygonal regions bounded by two of the three hexagonal directions

Source: https://mathoverflow.net/questions/272271 (answer, paragraphs 4–5)

The answer partitions the plane using auxiliary edges in the three hexagonal directions
(at pairwise angles of 60° and 120°), obtaining convex regions each filled with segments
of a single direction ("color") not parallel to any boundary side of the region. It states:
- each 60° or 120° corner of a region uniquely determines the interior color; and
- the only possible shapes of a region are: parallelogram (two 60° and two 120° corners),
  infinite half-strip (one 60° and one 120° corner), infinite 60° sector (one 60° corner),
  infinite 120° sector (one 120° corner), infinite strip (no corners), and half-plane
  (no corners) — plus the whole plane when no boundary edges appear.

We formalize both claims cleanly in `ℝ × ℝ` with the standard Euclidean inner product:
- The three unit direction vectors are `hexDir 0 = (1, 0)`,
  `hexDir 1 = (1/2, √3/2)`, `hexDir 2 = (-1/2, √3/2)`, with unit normals
  `hexNormal i = (-(hexDir i).2, (hexDir i).1)`.
- A region `R` compatible with interior color `c : Fin 3` is an arbitrary intersection
  of closed half-planes whose bounding lines are parallel to `hexDir j` for `j ≠ c`,
  assumed to have nonempty interior.
- Using the intrinsic corner predicate `IsCorner R p` (meaning `p ∈ R` has two
  non-collinear unit outgoing boundary directions `u₁, u₂` that remain in `R` for small
  `t ≥ 0` and immediately leave `R` for all `t > 0`, with cosine `dot u₁ u₂`), we prove:
  1. **Color uniqueness:** for any two non-collinear unit vectors `u₁, u₂` in
     `{±hexDir i}`, `dot u₁ u₂ ∈ {1/2, -1/2}` (60° or 120°) and there is a unique
     color `c : Fin 3` parallel to neither `u₁` nor `u₂`.
  2. **Shape classification:** every such region `R` with nonempty interior has corner
     set and boundedness realizing exactly one of the seven shapes:
     parallelogram (4 corners: two with cosine `1/2`, two with `-1/2`, bounded),
     half-strip (2 corners: one `1/2`, one `-1/2`, unbounded),
     60° sector (1 corner with `1/2`, unbounded),
     120° sector (1 corner with `-1/2`, unbounded),
     strip (0 corners, unbounded, bounded along one normal direction),
     half-plane (0 corners, unbounded, bounded on one side only),
     or whole plane (`R = Set.univ`, 0 corners).

Not stated: the geometric construction of the auxiliary edges from a covering by unit-spaced
line segments (which relies on diagrams in the post), the side-length quantization
`(2k + 1)/2 * √3/2`, the converse reconstruction theorem, or the consequence that no
finite configuration forces periodicity. We also include the boundaryless whole-plane
case `R = Set.univ`, which the answer implicitly excludes.

Credit: @yhay81
-/

namespace OMA.S_mo_272271

abbrev Pt := ℝ × ℝ

/-- Standard Euclidean dot product on `ℝ × ℝ`. -/
def dot (p q : Pt) : ℝ := p.1 * q.1 + p.2 * q.2

/-- The three unit hexagonal line directions (pairwise at 60° / 120°). -/
noncomputable def hexDir : Fin 3 → Pt
  | 0 => (1, 0)
  | 1 => (1 / 2, Real.sqrt 3 / 2)
  | 2 => (-1 / 2, Real.sqrt 3 / 2)

/-- Unit normal obtained by rotating `hexDir i` by 90°. -/
noncomputable def hexNormal (i : Fin 3) : Pt :=
  (-(hexDir i).2, (hexDir i).1)

/-- `v` is parallel to `hexDir i`. -/
def IsParallelDir (v : Pt) (i : Fin 3) : Prop :=
  ∃ r : ℝ, v = (r * (hexDir i).1, r * (hexDir i).2)

/-- `R` is an intersection of closed half-planes with boundary directions in
`{hexDir j | j ≠ c}` (encoded by lower and upper bounds along `hexNormal j`). -/
def IsHexRegion (c : Fin 3) (R : Set Pt) : Prop :=
  ∃ (L U : Fin 3 → Set ℝ),
    R = {p : Pt | ∀ j : Fin 3, j ≠ c →
      (∀ a ∈ L j, a ≤ dot (hexNormal j) p) ∧
      (∀ b ∈ U j, dot (hexNormal j) p ≤ b)}

/-- `R` has nonempty interior (contains an open Euclidean square around some point). -/
def HasNonemptyInt (R : Set Pt) : Prop :=
  ∃ p : Pt, ∃ ε : ℝ, 0 < ε ∧
    ∀ q : Pt, |q.1 - p.1| < ε → |q.2 - p.2| < ε → q ∈ R

/-- `R` is bounded in `ℝ × ℝ`. -/
def IsBoundedPt (R : Set Pt) : Prop :=
  ∃ M : ℝ, ∀ p ∈ R, |p.1| ≤ M ∧ |p.2| ≤ M

/-- `p` is a corner of `R`: an extreme point of `R` with two non-collinear unit
outgoing directions staying in `frontier R` on `[0, ε]`, meeting with angle cosine `cosθ`. -/
def IsCornerWith (R : Set Pt) (p : Pt) (cosθ : ℝ) : Prop :=
  p ∈ R ∧
  (∀ v : Pt, (p.1 + v.1, p.2 + v.2) ∈ R → (p.1 - v.1, p.2 - v.2) ∈ R → v = (0, 0)) ∧
  ∃ u₁ u₂ : Pt,
    dot u₁ u₁ = 1 ∧ dot u₂ u₂ = 1 ∧
    u₁ ≠ u₂ ∧ u₁ ≠ (-u₂.1, -u₂.2) ∧
    dot u₁ u₂ = cosθ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      (p.1 + t * u₁.1, p.2 + t * u₁.2) ∈ frontier R ∧
      (p.1 + t * u₂.1, p.2 + t * u₂.2) ∈ frontier R)

/-- `p` is a corner of `R` (of any angle). -/
def IsCorner (R : Set Pt) (p : Pt) : Prop :=
  ∃ cosθ : ℝ, IsCornerWith R p cosθ

/-- `R` is bounded on both sides along `hexNormal j`. -/
def IsStrip (c : Fin 3) (R : Set Pt) : Prop :=
  (∀ p, ¬ IsCorner R p) ∧
  ¬ IsBoundedPt R ∧
  ∃ j : Fin 3, j ≠ c ∧
    ∃ a b : ℝ, a < b ∧ R = {p : Pt | a ≤ dot (hexNormal j) p ∧ dot (hexNormal j) p ≤ b}

/-- `R` is a closed half-plane bounded by a line parallel to `hexDir j` (`j ≠ c`). -/
def IsHalfPlane (c : Fin 3) (R : Set Pt) : Prop :=
  (∀ p, ¬ IsCorner R p) ∧
  ¬ IsBoundedPt R ∧
  ∃ j : Fin 3, j ≠ c ∧ ∃ a : ℝ,
    (R = {p : Pt | a ≤ dot (hexNormal j) p} ∨ R = {p : Pt | dot (hexNormal j) p ≤ a})

/-- `R` is a parallelogram with 4 distinct corners: two 60° (`cos = 1/2`) and two 120° (`cos = -1/2`). -/
def IsParallelogram (R : Set Pt) : Prop :=
  IsBoundedPt R ∧
  ∃ p₁ p₂ p₃ p₄ : Pt,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
    (∀ p, IsCorner R p ↔ p = p₁ ∨ p = p₂ ∨ p = p₃ ∨ p = p₄) ∧
    IsCornerWith R p₁ (1 / 2) ∧ IsCornerWith R p₂ (1 / 2) ∧
    IsCornerWith R p₃ (-1 / 2) ∧ IsCornerWith R p₄ (-1 / 2)

/-- `R` is an infinite half-strip with 2 distinct corners: one 60° and one 120°. -/
def IsHalfStrip (R : Set Pt) : Prop :=
  ¬ IsBoundedPt R ∧
  ∃ p₁ p₂ : Pt, p₁ ≠ p₂ ∧
    (∀ p, IsCorner R p ↔ p = p₁ ∨ p = p₂) ∧
    IsCornerWith R p₁ (1 / 2) ∧ IsCornerWith R p₂ (-1 / 2)

/-- `R` is an infinite 60° sector with a unique corner of cosine `1/2`. -/
def IsSector60 (R : Set Pt) : Prop :=
  ¬ IsBoundedPt R ∧
  ∃ p₁ : Pt, (∀ p, IsCorner R p ↔ p = p₁) ∧ IsCornerWith R p₁ (1 / 2)

/-- `R` is an infinite 120° sector with a unique corner of cosine `-1/2`. -/
def IsSector120 (R : Set Pt) : Prop :=
  ¬ IsBoundedPt R ∧
  ∃ p₁ : Pt, (∀ p, IsCorner R p ↔ p = p₁) ∧ IsCornerWith R p₁ (-1 / 2)

theorem main :
    (∀ (u₁ u₂ : Pt) (i₁ i₂ : Fin 3),
      (u₁ = hexDir i₁ ∨ u₁ = (-(hexDir i₁).1, -(hexDir i₁).2)) →
      (u₂ = hexDir i₂ ∨ u₂ = (-(hexDir i₂).1, -(hexDir i₂).2)) →
      u₁ ≠ u₂ → u₁ ≠ (-u₂.1, -u₂.2) →
      (dot u₁ u₂ = 1 / 2 ∨ dot u₁ u₂ = -1 / 2) ∧
      ∃! c : Fin 3, ¬ IsParallelDir u₁ c ∧ ¬ IsParallelDir u₂ c) ∧
    (∀ (c : Fin 3) (R : Set Pt),
      IsHexRegion c R → HasNonemptyInt R →
      IsParallelogram R ∨ IsHalfStrip R ∨ IsSector60 R ∨ IsSector120 R ∨
      IsStrip c R ∨ IsHalfPlane c R ∨ R = Set.univ) := by
  sorry

end OMA.S_mo_272271
