import Mathlib

/-!
# Compact equi-affine equidistant loci

N. Kalinin and M. Shkolnikov, *Limits of Equi-Affine Equi-Distant Loci of
Planar Convex Domains with Two Non-Parallel Asymptotes*, Conjecture 2.3.
https://arxiv.org/abs/2512.21154
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2512_21154

open Set Filter Topology MeasureTheory Classical
open scoped ENNReal

abbrev Plane := ℝ × ℝ
abbrev Coordinates := ℝ × ℝ × ℝ
abbrev Index := {z : ℤ × ℤ // z ≠ 0}

def dot (v w : Plane) : ℝ := v.1 * w.1 + v.2 * w.2

/-- The reduced modular domain, with the last coordinate equal to the tangent
of half the rotation angle. Rotation is taken modulo π. -/
def domain : Set Coordinates :=
  {z | |z.2.1| ≤ 1 / 2 ∧ 0 < z.1 ∧ 1 ≤ z.2.1 ^ 2 + z.1 ^ 2 ∧ 0 ≤ z.2.2}

noncomputable def latticeMeasure : Measure Coordinates :=
  (volume.restrict domain).withDensity fun z =>
    ENNReal.ofReal (6 / (Real.pi ^ 2 * z.1 ^ 2 * (1 + z.2.2 ^ 2)))

/-- The slopes in the covolume-one lattice whose reduced basis has modular
coordinates `x + iy` and whose rotation has tangent half-angle `t`. -/
noncomputable def slope (z : Coordinates) (j : Index) : Plane :=
  let x := z.2.1
  let y := z.1
  let t := z.2.2
  let a := ((j.1.1 : ℝ) + (j.1.2 : ℝ) * x) / Real.sqrt y
  let b := (j.1.2 : ℝ) * Real.sqrt y
  let c := (1 - t ^ 2) / (1 + t ^ 2)
  let s := 2 * t / (1 + t ^ 2)
  (a * c - b * s, a * s + b * c)

/-- The tropical distance, given by the infimum of the supporting affine
functions. Its value on the boundary is zero (Lemma 2.1). -/
noncomputable def tropical (Ω : Set Plane) (z : Coordinates) (p : Plane) : ℝ :=
  if p ∈ interior Ω then
    ⨅ j : Index, sSup ((fun q => dot (slope z j) (p - q)) '' Ω)
  else 0

/-- The normalized quotient-Haar Hölder mean from Definition 2.2. In reduced
coordinates the Haar volume element before normalization is
`dx dy dθ / y²` on a full interval of angles. Using angles modulo π and
`dθ = 2 dt / (1 + t²)` gives the density in `latticeMeasure`. -/
noncomputable def mass (Ω : Set Plane) (h : ℝ) (p : Plane) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (tropical Ω z p ^ h) ∂latticeMeasure

noncomputable def average (Ω : Set Plane) (h : ℝ) (p : Plane) : ℝ :=
  (mass Ω h p).toReal ^ (1 / h)

def IsEllipse (E : Set Plane) : Prop :=
  ∃ (p : Plane) (a b : Plane), a.1 * b.2 - a.2 * b.1 ≠ 0 ∧
    E = (fun z : Plane => p + z.1 • a + z.2 • b) '' {z | z.1 ^ 2 + z.2 ^ 2 = 1}

def rescaledLevel (Ω : Set Plane) (h : ℝ) (p : Plane) (m t : ℝ) : Set Plane :=
  (fun q : Plane => (m - t)⁻¹ • (q - p) + p) '' {q ∈ Ω | average Ω h q = t}

theorem main : ∀ (Ω : Set Plane) (h : ℝ), IsCompact Ω → Convex ℝ Ω →
    (interior Ω).Nonempty → 0 < h →
    ∃ p ∈ Ω, mass Ω h p ≠ ∞ ∧ (∀ q ∈ Ω, mass Ω h q ≤ mass Ω h p) ∧
      (∀ q ∈ Ω, average Ω h q = average Ω h p → q = p) ∧
      ∃ E : Set Plane, IsEllipse E ∧
        Tendsto (fun t =>
          Metric.hausdorffEDist (rescaledLevel Ω h p (average Ω h p) t) E)
          (𝓝[<] (average Ω h p)) (𝓝 0) := by sorry

end OMA.S_arxiv_2512_21154
