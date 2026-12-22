import Mathlib

/-!
# A least-squares hexagonal cartogram with a distortion certificate

Source: https://mathoverflow.net/questions/49577 (Charles Matthews, CC BY-SA 2.5).
Credit: @sturdy4days

We take the planar version with each observation rounded to a postcode site,
and choose a fixed patch of distinct honeycomb cells. Use the desired spacing
as the unit of length. The origin for rotation in the target grid is a parameter
o. For instance, center the sites and the patch separately at their means.
The Voronoi diagram is recomputed at the destination. Use the full lattice
for the boundary cells, with unoccupied sites outside the patch. Input
adjacencies may change as permitted in the question.

The theorem characterizes those hexagons, minimizes squared displacement over
all assignments and rotations, and gives a certificate for every optimum.
It supplies a symmetric bound on distortion at all scales. The bound depends
on the input. This addresses the question of spurious or hidden clusters by
controlling distances between sites in both directions. The extension even
permits straight-line motion with no collisions throughout the plane.

For background on least-squares registration see K. Zikan, Least-Squares
Image Registration. The midpoint extension argument is classical, see
A. Iriart, Planar matching under monotone pairwise angles, §3.2, v3.1.0.
The strict quantitative angle estimate below allows exact interpolation
without a perturbation.
-/

noncomputable section

namespace OMA.S_mo_49577

/-- The triangular lattice of sites for the honeycomb, in units of the site spacing. -/
def lattice (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) + p.2 / 2, Real.sqrt 3 * p.2 / 2⟩

/-- The regular hexagon with apothem one half in the three lattice directions. -/
def honeycomb (z : ℂ) : Prop :=
  |z.re| ≤ 1 / 2 ∧ |z.re + Real.sqrt 3 * z.im| ≤ 1 ∧ |z.re - Real.sqrt 3 * z.im| ≤ 1

open scoped ComplexConjugate

/-- Complex correlation of two labelled configurations. -/
def score {n : ℕ} (x z : Fin n → ℂ) : ℂ := ∑ i, conj (x i) * z i

/-- Total squared site displacement. -/
def cost {n : ℕ} (x z : Fin n → ℂ) : ℝ := ∑ i, dist (x i) (z i) ^ 2

/-- All assignments of the target sites to the source labels in all orientations. -/
def fits {n : ℕ} (y z : Fin n → ℂ) : Prop :=
  ∃ (r : ℂ) (σ : Equiv.Perm (Fin n)), ‖r‖ = 1 ∧ ∀ i, z i = r * y (σ i)

/-- Minimum among all rotations and assignments of the same patch. -/
def optimal {n : ℕ} (x y z : Fin n → ℂ) : Prop :=
  fits y z ∧ ∀ w, fits y w → cost x z ≤ cost x w

/-- Symmetric pairwise error. The criterion compares a change of displacement
to twice the distance between the midpoints of the two motions. -/
def controlled {ι : Type} (x z : ι → ℂ) (k : ℝ) : Prop :=
  ∀ i j, ‖(x i - x j) - (z i - z j)‖ ≤ k * ‖(x i - x j) + (z i - z j)‖

/-- Quantitative acuteness of pair displacements and a global extension with
the least nonnegative symmetric error attainable even on the sites alone. -/
def guarantee {n : ℕ} (x z : Fin n → ℂ) : Prop :=
  (∀ i j, i ≠ j →
    let d := x i - x j
    let e := z i - z j
    0 < (conj d * e).re ∧
      ‖d‖ ^ 2 * ‖e‖ ^ 2 ≤ 2 * (score x z).re * (conj d * e).re) ∧
  ∃ (k : ℝ) (H : ℂ ≃ₜ ℂ), 0 ≤ k ∧ k < 1 ∧ (∀ i, H (x i) = z i) ∧
    (∀ c : ℝ, 0 ≤ c → controlled x z c → k ≤ c) ∧ controlled id H k ∧
    (∀ p q, dist (H p) (H q) ≤ ((1 + k) / (1 - k)) * dist p q ∧
      dist p q ≤ ((1 + k) / (1 - k)) * dist (H p) (H q)) ∧
    (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      Function.Injective (fun p : ℂ => (1 - t) • p + t • H p))

theorem main :
    ((∀ (z : ℂ) (p : ℤ × ℤ),
      (∀ q, dist z (lattice p) ≤ dist z (lattice q)) ↔ honeycomb (z - lattice p)) ∧
      (∀ z, ∃ p, honeycomb (z - lattice p))) ∧
    (∀ (n : ℕ), 0 < n → ∀ x y : Fin n → ℂ, Function.Injective x → Function.Injective y →
      (∃ z, optimal x y z) ∧ (∀ z, optimal x y z → guarantee x z)) ∧
    (∀ (n : ℕ), 0 < n → ∀ (x : Fin n → ℂ) (P : Fin n → ℤ × ℤ) (o : ℂ),
      Function.Injective x → Function.Injective P →
      ∃ z, optimal x (fun i => lattice (P i) - o) z ∧ guarantee x z) := by
  sorry

end OMA.S_mo_49577

end
