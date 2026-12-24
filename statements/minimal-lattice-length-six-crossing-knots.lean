import Mathlib

/-!
# Are the six-crossing knots all of minimal cubic-lattice length 40?

Sources: Scharein et al. (2009); Janse van Rensburg and Rechnitzer (2011); Chhabra and Som (2026)
Problem page: https://lefttosolve.com/chemistry/p/minimal-lattice-length-six-crossing-knots
Credit: @nlhoahiep

A polygon of length `n` in `ℤ³` is a simple closed curve made of `n` unit lattice edges. For a knot type `K` (mirror
images identified) let `n(K)` be the least length of a polygon of type `K`. Determine whether
`n(6_1) = n(6_2) = n(6_3) = 40`. Each of the three has a polygon of length 40, and polygons have even length, so the
question is whether no polygon of length at most 38 has type `6_1`, `6_2` or `6_3`; `main` states that none has.

Formalisation: lattice polygons are rooted and oriented (`w_0 = 0`), which loses nothing since knot type is invariant
under translation. A polygon with integer vertices `P_0, …, P_(m-1)` is the curve `⋃ [P_i, P_(i+1)]` in
`ℝ³ = Fin 3 → ℝ`. Two curves have the same knot type when they are ambient isotopic: some continuous
`H : [0, 1] × ℝ³ → ℝ³` with every `H_t` a homeomorphism and `H_0 = id` takes one onto the other. The mirror image is
taken by `z ↦ -z`.

The three knot types are given by explicit polygons, closures of braids drawn with strands moving up in the plane
`z = 0` and leaving it only at crossings (vertices `(2i+1, 2s+1, ±1)`), closed by nested rectangles. Their identity
was checked by computer: the polygons are embedded, their projections have exactly the crossings of the braid words
with the right signs, and the Alexander polynomials computed from the reduced Burau representation are
`2t² - 5t + 2`, `t⁴ - 3t³ + 3t² - 3t + 1` and `t⁴ - 3t³ + 5t² - 3t + 1`. Among the knots with at most seven crossings
these polynomials belong only to `6_1`, `6_2` and `6_3` (up to mirror image), so the diagrams, with 7, 6 and 6
crossings, represent these knots.
-/

namespace OMA.S_minimal_lattice_length_six_crossing_knots

/-- Lattice neighbours in `ℤ³`: `ℓ¹` distance 1. -/
def Adjacent (x y : Fin 3 → ℤ) : Prop :=
  ∑ k, |x k - y k| = 1

/-- Rooted oriented lattice polygons of length `n`: distinct points `w_0 = 0, …, w_(n-1)` with consecutive points
(including `w_(n-1)`, `w_0`) lattice neighbours. -/
def polygons (n : ℕ) : Set (Fin n → Fin 3 → ℤ) :=
  {w | 3 ≤ n ∧ Function.Injective w ∧ (∀ i : Fin n, i.val = 0 → w i = 0) ∧
    ∀ i, Adjacent (w i) (w (finRotate n i))}

/-- The closed polygonal curve through the integer points `P_0, …, P_(m-1)`. -/
def curve {m : ℕ} (P : Fin m → Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  ⋃ i, segment ℝ (fun k => (P i k : ℝ)) (fun k => (P (finRotate m i) k : ℝ))

/-- The mirror image `z ↦ -z`. -/
def mirror {m : ℕ} (P : Fin m → Fin 3 → ℤ) : Fin m → Fin 3 → ℤ :=
  fun i => ![P i 0, P i 1, -P i 2]

/-- `A` and `B` are ambient isotopic in `ℝ³`. -/
def AmbientIsotopic (A B : Set (Fin 3 → ℝ)) : Prop :=
  ∃ h : unitInterval → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
    Continuous (fun p : unitInterval × (Fin 3 → ℝ) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl (Fin 3 → ℝ) ∧ h 1 '' A = B

/-- The polygon `w` has the knot type of `K`, mirror images identified. -/
def HasType {n m : ℕ} (w : Fin n → Fin 3 → ℤ) (K : Fin m → Fin 3 → ℤ) : Prop :=
  AmbientIsotopic (curve w) (curve K) ∨ AmbientIsotopic (curve w) (curve (mirror K))

/-- A polygon of knot type `6_1`: the closure of the braid σ₁ σ₁ σ₂ σ₁⁻¹ σ₃⁻¹ σ₂ σ₃⁻¹ (4 strands, 7 crossings). -/
def knot61 : Fin 49 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![1, 1, 1], ![2, 2, 0], ![1, 3, -1], ![0, 4, 0], ![0, 6, 0], ![1, 7, -1], ![2, 8, 0], ![2, 10, 0],
    ![3, 11, 1], ![5, 13, -1], ![6, 14, 0], ![6, 22, 0], ![-8, 22, 0], ![-8, -8, 0], ![6, -8, 0], ![6, 8, 0],
    ![5, 9, 1], ![3, 11, -1], ![2, 12, 0], ![2, 18, 0], ![-4, 18, 0], ![-4, -4, 0], ![2, -4, 0], ![2, 0, 0],
    ![1, 1, -1], ![0, 2, 0], ![1, 3, 1], ![2, 4, 0], ![3, 5, 1], ![4, 6, 0], ![4, 8, 0], ![5, 9, -1], ![6, 10, 0],
    ![6, 12, 0], ![5, 13, 1], ![4, 14, 0], ![4, 20, 0], ![-6, 20, 0], ![-6, -6, 0], ![4, -6, 0], ![4, 4, 0],
    ![3, 5, -1], ![1, 7, 1], ![0, 8, 0], ![0, 16, 0], ![-2, 16, 0], ![-2, -2, 0], ![0, -2, 0]]

/-- A polygon of knot type `6_2`: the closure of the braid σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ σ₂ σ₂ (3 strands, 6 crossings). -/
def knot62 : Fin 38 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![1, 1, -1], ![3, 3, 1], ![4, 4, 0], ![4, 6, 0], ![3, 7, -1], ![2, 8, 0], ![3, 9, 1], ![4, 10, 0],
    ![3, 11, -1], ![2, 12, 0], ![2, 16, 0], ![-4, 16, 0], ![-4, -4, 0], ![2, -4, 0], ![2, 0, 0], ![1, 1, 1],
    ![0, 2, 0], ![0, 4, 0], ![1, 5, -1], ![3, 7, 1], ![4, 8, 0], ![3, 9, -1], ![2, 10, 0], ![3, 11, 1],
    ![4, 12, 0], ![4, 18, 0], ![-6, 18, 0], ![-6, -6, 0], ![4, -6, 0], ![4, 2, 0], ![3, 3, -1], ![1, 5, 1],
    ![0, 6, 0], ![0, 14, 0], ![-2, 14, 0], ![-2, -2, 0], ![0, -2, 0]]

/-- A polygon of knot type `6_3`: the closure of the braid σ₁⁻¹ σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ σ₂ (3 strands, 6 crossings). -/
def knot63 : Fin 38 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![1, 1, -1], ![2, 2, 0], ![1, 3, 1], ![0, 4, 0], ![0, 6, 0], ![1, 7, -1], ![3, 9, 1], ![4, 10, 0],
    ![3, 11, -1], ![2, 12, 0], ![2, 16, 0], ![-4, 16, 0], ![-4, -4, 0], ![2, -4, 0], ![2, 0, 0], ![1, 1, 1],
    ![0, 2, 0], ![1, 3, -1], ![3, 5, 1], ![4, 6, 0], ![4, 8, 0], ![3, 9, -1], ![2, 10, 0], ![3, 11, 1],
    ![4, 12, 0], ![4, 18, 0], ![-6, 18, 0], ![-6, -6, 0], ![4, -6, 0], ![4, 4, 0], ![3, 5, -1], ![1, 7, 1],
    ![0, 8, 0], ![0, 14, 0], ![-2, 14, 0], ![-2, -2, 0], ![0, -2, 0]]

/-- No lattice polygon of length at most 38 is a six-crossing knot. -/
theorem main : ∀ (n : ℕ) (w : Fin n → Fin 3 → ℤ), w ∈ polygons n → n ≤ 38 →
    ¬ HasType w knot61 ∧ ¬ HasType w knot62 ∧ ¬ HasType w knot63 := by
  sorry

end OMA.S_minimal_lattice_length_six_crossing_knots
