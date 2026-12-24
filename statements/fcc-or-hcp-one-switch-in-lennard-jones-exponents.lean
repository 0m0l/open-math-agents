import Mathlib

-- Problem: Fcc or hcp: is there a single switch when the Lennard-Jones exponents change?
-- Source: L. Bétermin, L. Šamaj, I. Travěnec, arXiv:2107.14020 (numerical study and conjecture)

/-!
`Zf s` and `Zh s` are the sums of `|p| ^ (-s)` over all points `p ≠ 0` of the face-centred cubic lattice and of the ideal
hexagonal close-packed structure, both with nearest-neighbour distance `1`. They converge for `s > 3`.
The question is whether `g s = log (Zh s / Zf s) / s` has a single peak on `(3, ∞)`: is there an `m₀ > 3` such that `g` is
strictly increasing on `(3, m₀]` and strictly decreasing on `[m₀, ∞)`?
-/
namespace OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents

/-- The fcc sum `∑ |p| ^ (-s)` over `p = (a, b, c) / √2 ≠ 0` with `a + b + c` even, written with `|p|² = (a² + b² + c²) / 2`. -/
noncomputable def Zf (s : ℝ) : ℝ :=
  ∑' v : ℤ × ℤ × ℤ, if v = 0 ∨ ¬ Even (v.1 + v.2.1 + v.2.2) then 0 else
    (((v.1:ℝ)^2 + (v.2.1:ℝ)^2 + (v.2.2:ℝ)^2) / 2) ^ (-s/2)

/-- The squared distance from the origin of a point of ideal hcp. For `v = (a, b, c)` the point is
`a (1, 0, 0) + b (1/2, √3/2, 0) + c (0, 0, √(8/3)) + e (1/2, 1/(2√3), √(2/3))`, and `e = 0` or `1` selects the sublattice. -/
noncomputable def hq (v : ℤ × ℤ × ℤ) (e : ℝ) : ℝ :=
  ((v.1:ℝ) + (v.2.1:ℝ)/2 + e/2)^2 + (Real.sqrt 3/2 * (v.2.1:ℝ) + e/(2*Real.sqrt 3))^2 + (8/3:ℝ) * ((v.2.2:ℝ) + e/2)^2

/-- The hcp sum over both sublattices, without the origin. -/
noncomputable def Zh (s : ℝ) : ℝ :=
  (∑' v : ℤ × ℤ × ℤ, if v = 0 then 0 else (hq v 0) ^ (-s/2)) + ∑' v : ℤ × ℤ × ℤ, (hq v 1) ^ (-s/2)

/-- There is a single switch: `g s = log (Zh s / Zf s) / s` increases strictly up to some `m₀ > 3` and then decreases strictly. -/
theorem main : ∃ m₀ > (3:ℝ),
    StrictMonoOn (fun s => Real.log (Zh s / Zf s) / s) (Set.Ioc 3 m₀) ∧
    StrictAntiOn (fun s => Real.log (Zh s / Zf s) / s) (Set.Ici m₀) := by
  sorry

end OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents
