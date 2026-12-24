import Mathlib

/-!
# Does a lattice polymer ring with any fixed knot grow at the same rate as an unknotted ring?

Problem page: https://lefttosolve.com/chemistry/p/knotted-polygon-growth-rate-equals-unknot
Credit: @nlhoahiep

For `n` even let `p_n(K)` be the number of polygons of length `n` in `ℤ³`, up to translation, of knot type `K` (a
polygon is a simple closed curve made of `n` lattice edges). With `0_1` the unknot, `μ_0 = lim p_n(0_1)^(1/n)` over even
`n` exists. Prove or disprove: for every knot type `K` the limit of `p_n(K)^(1/n)` over even `n` exists and equals `μ_0`.

Formalisation: polygons are counted rooted and oriented, which multiplies `p_n(K)` by `2n` and changes no `n`-th root
limit. A polygon is the union of its edges, a closed set in `ℝ³ = Fin 3 → ℝ`. Two polygons have the same knot type when
they are ambient isotopic: some continuous `H : [0, 1] × ℝ³ → ℝ³` with every `H_t` a homeomorphism, `H_0 = id`, takes
one onto the other. Every knot type of a polygon is that of some lattice polygon `q`, so `K` ranges over the types of
lattice polygons `q`; the unknot is the type of the unit square. `main` assumes `μ_0` is the limit (known to exist).
-/

namespace OMA.S_knotted_polygon_growth_rate_equals_unknot

open Filter Topology

/-- Lattice neighbours in `ℤ³`: `ℓ¹` distance 1. -/
def Adjacent (x y : Fin 3 → ℤ) : Prop :=
  ∑ k, |x k - y k| = 1

/-- Rooted oriented polygons of length `n` in `ℤ³`: a cyclic sequence `w_0, …, w_{n-1}` of distinct points with
`w_0 = 0` and consecutive points (including `w_{n-1}`, `w_0`) lattice neighbours. Each polygon of length `n` up to
translation gives exactly `2n` of them (choice of the root and of the direction). -/
def polygons (n : ℕ) : Set (Fin n → Fin 3 → ℤ) :=
  {w | 3 ≤ n ∧ Function.Injective w ∧ (∀ i : Fin n, i.val = 0 → w i = 0) ∧
    ∀ i, Adjacent (w i) (w (finRotate n i))}

/-- The polygon as a curve in `ℝ³`: the union of its edges. -/
def curve {n : ℕ} (w : Fin n → Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  ⋃ i, segment ℝ (fun k => (w i k : ℝ)) (fun k => (w (finRotate n i) k : ℝ))

/-- `A` and `B` are ambient isotopic in `ℝ³`. -/
def AmbientIsotopic (A B : Set (Fin 3 → ℝ)) : Prop :=
  ∃ h : unitInterval → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
    Continuous (fun p : unitInterval × (Fin 3 → ℝ) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl (Fin 3 → ℝ) ∧ h 1 '' A = B

/-- `2n p_n(K)`, `K` the knot type of the polygon `q`. -/
noncomputable def knotCount (n : ℕ) {n₀ : ℕ} (q : Fin n₀ → Fin 3 → ℤ) : ℕ :=
  {w ∈ polygons n | AmbientIsotopic (curve w) (curve q)}.ncard

/-- The unit square, a polygon of length 4 of the unknot type. -/
def square : Fin 4 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0]]

/-- Every knot type has the growth rate of the unknot. -/
theorem main : ∀ (n₀ : ℕ) (q : Fin n₀ → Fin 3 → ℤ), q ∈ polygons n₀ → ∀ μ₀ : ℝ,
    Tendsto (fun k : ℕ => (knotCount (2 * k) square : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 μ₀) →
    Tendsto (fun k : ℕ => (knotCount (2 * k) q : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 μ₀) := by
  sorry

end OMA.S_knotted_polygon_growth_rate_equals_unknot
