import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.S_mo_284323

/-- Euclidean inner product on `ℝ³ = Fin 3 → ℝ`. -/
def dot3 (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Squared Euclidean norm on `ℝ³ = Fin 3 → ℝ`. -/
def normSq3 (x : Fin 3 → ℝ) : ℝ :=
  dot3 x x

/-- A geometric solid torus in `ℝ³` with center `c`, unit axis `u`, major radius `R`,
and tube (minor) radius `r`: the solid swept by revolving a circular disk of radius `r`
at distance `R` around the line through `c` in direction `u`. -/
def solidTorus (c u : Fin 3 → ℝ) (R r : ℝ) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ |
    let d : Fin 3 → ℝ := fun i => p i - c i
    let h : ℝ := dot3 d u
    (Real.sqrt (normSq3 d - h ^ 2) - R) ^ 2 + h ^ 2 ≤ r ^ 2}

/-- Center of the `m`-th link in a round alternating necklace of `2k` links on the core
circle of radius `R` in the equatorial plane `z = 0`. -/
noncomputable def linkCenter (k : ℕ) (R : ℝ) (m : Fin (2 * k)) : Fin 3 → ℝ :=
  let θ : ℝ := (m.1 : ℝ) * Real.pi / (k : ℝ)
  ![R * Real.cos θ, R * Real.sin θ, 0]

/-- Unit revolution axis of the `m`-th link: vertical `(0, 0, 1)` for even (horizontal) links,
and radial `(cos θ, sin θ, 0)` for odd (vertical, tangentially oriented) links. -/
noncomputable def linkAxis (k : ℕ) (m : Fin (2 * k)) : Fin 3 → ℝ :=
  let θ : ℝ := (m.1 : ℝ) * Real.pi / (k : ℝ)
  if m.1 % 2 = 0 then ![0, 0, 1] else ![Real.cos θ, Real.sin θ, 0]

/-- The `m`-th congruent solid torus link in the round alternating necklace. -/
noncomputable def linkTorus (k : ℕ) (R R1 r1 : ℝ) (m : Fin (2 * k)) : Set (Fin 3 → ℝ) :=
  solidTorus (linkCenter k R m) (linkAxis k m) R1 r1

/-- The two equatorial core-circle piercing points of an odd (vertical) link `m`,
shifted by `± R1` along the unit tangent vector `(-sin θ, cos θ, 0)`. -/
noncomputable def linkPierce (k : ℕ) (R R1 : ℝ) (m : Fin (2 * k)) (sign : ℝ) : Fin 3 → ℝ :=
  let θ : ℝ := (m.1 : ℝ) * Real.pi / (k : ℝ)
  ![R * Real.cos θ - sign * R1 * Real.sin θ, R * Real.sin θ + sign * R1 * Real.cos θ, 0]

/-- A valid round, alternating, self-similar Antoine necklace of `2k` congruent solid tori
of radii `(R1, r1)` inside a similar enclosing solid torus of radii `(R, r)`:
- positive radii with non-empty holes (`0 < r1 < R1`, `0 < r < R`) and similarity `R / r = R1 / r1`;
- every link is contained in the enclosing solid torus `solidTorus ![0,0,0] ![0,0,1] R r`;
- all `2k` links are pairwise disjoint in `ℝ³`;
- every adjacent horizontal-vertical pair is linked: the nearer equatorial piercing point of the
  vertical link lies strictly inside the hole of the horizontal link, and its opposite piercing
  point lies strictly outside the horizontal link. -/
def IsRoundAntoineNecklace (k : ℕ) (R r R1 r1 : ℝ) : Prop :=
  1 ≤ k ∧
  0 < r1 ∧ r1 < R1 ∧
  0 < r ∧ r < R ∧
  R * r1 = R1 * r ∧
  (∀ m : Fin (2 * k),
    linkTorus k R R1 r1 m ⊆ solidTorus ![0, 0, 0] ![0, 0, 1] R r) ∧
  (∀ m₁ m₂ : Fin (2 * k), m₁ ≠ m₂ →
    Disjoint (linkTorus k R R1 r1 m₁) (linkTorus k R R1 r1 m₂)) ∧
  (∀ (j : ℕ) (hj0 : 2 * j < 2 * k) (hj1 : 2 * j + 1 < 2 * k),
    let c0 := linkCenter k R ⟨2 * j, hj0⟩
    let pm := linkPierce k R R1 ⟨2 * j + 1, hj1⟩ (-1)
    let pp := linkPierce k R R1 ⟨2 * j + 1, hj1⟩ 1
    normSq3 (fun i => pm i - c0 i) < (R1 - r1) ^ 2 ∧
    (R1 + r1) ^ 2 < normSq3 (fun i => pp i - c0 i))

/-- Sharp minimum link count and aspect ratio for a perfectly round, alternating, self-similar
Antoine necklace of `2k` congruent solid tori in `ℝ³`:
1. Every valid necklace satisfies `R1 > 3 * r1`, equivalently the ratio of tube radius to hole
   radius satisfies `r1 / (R1 - r1) < 1 / 2`.
2. Every valid necklace has at least `20` links (`k ≥ 10`, so `2 * k ≥ 20`).
3. The minimum of `20` links (`k = 10`) is explicitly realized in `ℝ³` by `R = 277 / 20`,
   `r = 277 / 65`, `R1 = 13 / 4`, `r1 = 1` (similarity ratio `R / r = R1 / r1 = 13 / 4`,
   tube-to-hole ratio `r1 / (R1 - r1) = 4 / 9 < 1 / 2`). -/
theorem main :
    (∀ (k : ℕ) (R r R1 r1 : ℝ),
      IsRoundAntoineNecklace k R r R1 r1 →
        3 * r1 < R1 ∧ r1 / (R1 - r1) < 1 / 2 ∧ 10 ≤ k) ∧
    IsRoundAntoineNecklace 10 (277 / 20) (277 / 65) (13 / 4) 1 := by
  sorry

end OMA.S_mo_284323
