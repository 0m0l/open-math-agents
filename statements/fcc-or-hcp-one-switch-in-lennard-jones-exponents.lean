import Mathlib

/- The normalisation uses unit nearest-neighbour distances in both structures.
The shift has half the vertical period. See https://arxiv.org/abs/2107.14020. -/
namespace OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents

/-- The fcc lattice sum with the origin omitted. -/
noncomputable def Zf (s : ℝ) : ℝ :=
  ∑' v : ℤ × ℤ × ℤ, if v = 0 ∨ ¬ Even (v.1 + v.2.1 + v.2.2) then 0 else
    (((v.1:ℝ)^2 + (v.2.1:ℝ)^2 + (v.2.2:ℝ)^2) / 2) ^ (-s/2)

/-- Squared hcp norm, using e = 0 for the basal coset and e = 1 for its translate. -/
noncomputable def hq (v : ℤ × ℤ × ℤ) (e : ℝ) : ℝ :=
  ((v.1:ℝ) + (v.2.1:ℝ)/2 + e/2)^2 +
  (Real.sqrt 3/2 * (v.2.1:ℝ) + e/(2*Real.sqrt 3))^2 +
  (8/3:ℝ) * ((v.2.2:ℝ) + e/2)^2

/-- The hcp sum includes both cosets and omits the origin. -/
noncomputable def Zh (s : ℝ) : ℝ :=
  (∑' v : ℤ × ℤ × ℤ, if v = 0 then 0 else (hq v 0) ^ (-s/2)) +
  ∑' v : ℤ × ℤ × ℤ, (hq v 1) ^ (-s/2)

/-- The hcp to fcc ratio used in the logarithmic comparison. -/
noncomputable def ratio (s : ℝ) : ℝ := Zh s / Zf s

theorem main : ∃ m₀ > (3:ℝ),
    StrictMonoOn (fun s => Real.log (Zh s / Zf s) / s) (Set.Ioc 3 m₀) ∧
    StrictAntiOn (fun s => Real.log (Zh s / Zf s) / s) (Set.Ici m₀) := by
  sorry

end OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents
