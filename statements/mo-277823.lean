import Mathlib

/-!
Source: https://mathoverflow.net/questions/277823

The question asks how to characterize the horizontal lift of a geodesic on a flat
hyperkähler quotient. On the smooth submersion locus, a horizontal lift projects to
a geodesic if and only if its ambient acceleration is normal to the moment-map
level set. At a regular level, this means perpendicular to the kernel of the
differential of the moment map.

We express this locally in submersion coordinates. The chart F parametrizes the
level set in the flat ambient space, and projection to the first coordinate is the
quotient map. The second coordinate parametrizes the orbits. The two metric
conditions give the submersion metric: projection does not increase squared speed,
and on horizontal vectors it preserves the pairing with every tangent vector.
The base geodesic equation is the Euler–Lagrange equation for its kinetic energy.
The characterization applies to any twice continuously differentiable horizontal
lift on an open interval around zero, including the unit-speed lifts in the source.
-/

namespace OMA.S_mo_277823

open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Metric (n : ℕ) := Space n →L[ℝ] Space n →L[ℝ] ℝ

/-- The Euler–Lagrange geodesic equation in a chart, for the energy density
one half the squared speed. The constant test vector is a chart direction. -/
def GeodesicAt {n : ℕ} (g : Space n → Metric n) (b : ℝ → Space n)
    (t : ℝ) : Prop :=
  ∀ w : Space n,
    deriv (fun r => g (b r) (deriv b r) w) t =
      (1 / 2 : ℝ) * fderiv ℝ (fun y => g y (deriv b t) (deriv b t)) (b t) w

/-- Orthogonality to the tangent directions of the orbit in submersion coordinates. -/
def Horizontal {n k d : ℕ} (F : Space n × Space k → Space d)
    (p v : Space n × Space k) : Prop :=
  ∀ z : Space k, ⟪fderiv ℝ F p v, fderiv ℝ F p (0, z)⟫ = 0

theorem main : ∀ {n k d l : ℕ}
    (U : Set (Space n × Space k)) (hU : IsOpen U)
    (F : Space n × Space k → Space d) (hF : ContDiffOn ℝ 2 F U)
    (μ : Space d → Space (3 * l))
    (hlevel : ∀ p ∈ U, μ (F p) = 0)
    (htangent : ∀ p ∈ U, (fderiv ℝ F p).range = (fderiv ℝ μ (F p)).ker)
    (g : Space n → Metric n)
    (hg : ∀ p ∈ U, ContDiffAt ℝ 1 g p.1)
    (hle : ∀ p ∈ U, ∀ v : Space n × Space k,
      g p.1 v.1 v.1 ≤ ⟪fderiv ℝ F p v, fderiv ℝ F p v⟫)
    (hiso : ∀ p ∈ U, ∀ v : Space n × Space k, Horizontal F p v →
      ∀ w : Space n × Space k,
        ⟪fderiv ℝ F p v, fderiv ℝ F p w⟫ = g p.1 v.1 w.1)
    (ε : ℝ) (hε : 0 < ε)
    (c : ℝ → Space n × Space k)
    (hc : ContDiffOn ℝ 2 c (Set.Ioo (-ε) ε))
    (hcU : Set.MapsTo c (Set.Ioo (-ε) ε) U)
    (hh : ∀ r ∈ Set.Ioo (-ε) ε, Horizontal F (c r) (deriv c r))
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε),
    GeodesicAt g (fun r => (c r).1) t ↔
      ∀ a ∈ (fderiv ℝ μ (F (c t))).ker,
        ⟪deriv (deriv (F ∘ c)) t, a⟫ = 0 := by
  sorry

end OMA.S_mo_277823
