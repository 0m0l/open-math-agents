import Mathlib

/-!
# Do the base and top centroids achieve the intrinsic diameter of a tall regular triangular prism?

Source: https://mathoverflow.net/q/428356 (comment [2], which claims that for a tall triangular
prism, the centroids of the base and top determine the intrinsic diameter).

Consider the unit-side regular triangular prism `T × [0, H]` in `ℝ³` (`H > 0`), where `T ⊂ ℝ²`
is the closed equilateral triangle of side length `1` centered at `O = (0, 0)` with vertices
`v₀ = (0, 1/√3)`, `v₁ = (-1/2, -1/(2√3))`, `v₂ = (1/2, -1/(2√3))`. Its five closed faces are:
- bottom face `F_bot = {(x, 0) : x ∈ T}`,
- top face `F_top = {(x, H) : x ∈ T}`,
- three vertical lateral faces `F_k = {(x, z) : x ∈ e_k, z ∈ [0, H]}` (`k ∈ Fin 3`), where
  `e_k = segment ℝ (v k) (v (k + 1))` are the three unit-length edges of `T`.

The intrinsic surface distance `d_surf H p q` between two points `p, q` on the prism boundary is
the infimum of Euclidean lengths of all finite polygonal chains on the surface whose consecutive
vertices lie in a common closed face (the exact intrinsic metric on the convex polyhedral surface).

We state the claim from comment [2] for the regular triangular prism: there exists `H₀ > 0` such
that for every `H ≥ H₀` and every pair of points `p, q` on the prism boundary,
`d_surf H p q ≤ d_surf H ((0, 0), 0) ((0, 0), H)`.
(This statement is false: for every `H > 0`, the nearby non-vertex interior points
`p = ((ε, 0), 0)` and `q = ((-ε, 0), H)` with `ε = min (1/100) (1 / (32 * (H + 1)))` have
strictly larger intrinsic distance than the two centroids `((0, 0), 0)` and `((0, 0), H)`.)

What is not stated: non-regular triangular prisms, proportions of classes `D₀, D₁, D₂` in `P_n`,
or whether some other pair of non-vertices achieves the diameter (class `D₀` itself).

Credit: @yhay81
-/

namespace OMA.S_mo_428356

theorem main :
    let v : Fin 3 → ℝ × ℝ :=
      fun k =>
        if k = 0 then (0, 1 / Real.sqrt 3)
        else if k = 1 then (-(1 / 2 : ℝ), -(1 / (2 * Real.sqrt 3)))
        else ((1 / 2 : ℝ), -(1 / (2 * Real.sqrt 3)))
    let e : Fin 3 → Set (ℝ × ℝ) :=
      fun k => segment ℝ (v k) (v (k + 1))
    let T : Set (ℝ × ℝ) :=
      {x : ℝ × ℝ |
        -x.2 ≤ 1 / (2 * Real.sqrt 3) ∧
        (Real.sqrt 3 / 2) * x.1 + (1 / 2 : ℝ) * x.2 ≤ 1 / (2 * Real.sqrt 3) ∧
        -(Real.sqrt 3 / 2) * x.1 + (1 / 2 : ℝ) * x.2 ≤ 1 / (2 * Real.sqrt 3)}
    let faces : ℝ → List (Set ((ℝ × ℝ) × ℝ)) := fun H =>
      [ {p | p.1 ∈ T ∧ p.2 = 0},
        {p | p.1 ∈ T ∧ p.2 = H},
        {p | p.1 ∈ e 0 ∧ p.2 ∈ Set.Icc 0 H},
        {p | p.1 ∈ e 1 ∧ p.2 ∈ Set.Icc 0 H},
        {p | p.1 ∈ e 2 ∧ p.2 ∈ Set.Icc 0 H} ]
    let onSurface : ℝ → ((ℝ × ℝ) × ℝ) → Prop :=
      fun H p => ∃ F ∈ faces H, p ∈ F
    let validChain : ℝ → List ((ℝ × ℝ) × ℝ) → Prop := fun H ch =>
      ∀ i (hi : i + 1 < ch.length), ∃ F ∈ faces H, ch[i] ∈ F ∧ ch[i + 1] ∈ F
    let segLen : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → ℝ := fun p q =>
      Real.sqrt ((q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 + (q.2 - p.2) ^ 2)
    let chainLen : List ((ℝ × ℝ) × ℝ) → ℝ := fun ch =>
      ((ch.zip ch.tail).map fun pq => segLen pq.1 pq.2).sum
    let dSurf : ℝ → ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) → ℝ := fun H p q =>
      sInf {L : ℝ | ∃ ch : List ((ℝ × ℝ) × ℝ),
        ch.head? = some p ∧ ch.getLast? = some q ∧ validChain H ch ∧ L = chainLen ch}
    ∃ H₀ : ℝ, 0 < H₀ ∧
      ∀ H : ℝ, H₀ ≤ H →
        ∀ p q : (ℝ × ℝ) × ℝ, onSurface H p → onSurface H q →
          dSurf H p q ≤ dSurf H ((0, 0), 0) ((0, 0), H) := by
  sorry

end OMA.S_mo_428356
