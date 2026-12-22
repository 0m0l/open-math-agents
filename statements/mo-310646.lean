import Mathlib

/-!
# Eight equal-area pieces from four concurrent lines

Source: https://mathoverflow.net/questions/310646
Credit: @saphitv

Identify the Euclidean plane with the complex plane. Fix an interior point and
a base ray of angle β. Let F(t) be the area swept out by rotating the ray
counterclockwise through t. The base line must halve the total area A. In the
first half-turn, find the rays where F reaches A/8, 2A/8, and 3A/8. The
criterion checks whether the three corresponding full lines also bisect the
body. A body admits the requested partition exactly when some interior point
and base ray pass this test.

The second conclusion gives a necessary half-plane depth bound at the point.
Starting angles from 0 to π cover one side of every line through it. The
complementary sides satisfy the same bounds. Half-open sectors count each ray
once; their boundaries have planar area zero.
-/

namespace OMA.S_mo_310646
open MeasureTheory Set

/-- Counterclockwise angle from the chosen base ray, represented in [0, 2π). -/
noncomputable def angleFrom (o : ℂ) (β : ℝ) (z : ℂ) : ℝ :=
  let s := Complex.arg ((z-o) * Complex.exp (-((β : ℂ) * Complex.I)))
  if 0 ≤ s then s else s + 2*Real.pi

noncomputable def sectorArea (K : Set ℂ) (o : ℂ) (β a b : ℝ) : ℝ :=
  volume.real (K ∩ (angleFrom o β ⁻¹' Ico a b))

noncomputable def swept (K : Set ℂ) (o : ℂ) (β t : ℝ) : ℝ :=
  volume.real (K ∩ (angleFrom o β ⁻¹' Iio t))

/-- Four ordered ray directions and their opposites form eight equal sectors. -/
def Eight (W : ℝ → ℝ → ℝ) (P d : ℝ) : Prop :=
  ∃ u : Fin 5 → ℝ, u 0 = 0 ∧ u 4 = P ∧ StrictMono u ∧ ∀ i : Fin 4,
    W (u i.castSucc) (u i.succ) = d ∧ W (P+u i.castSucc) (P+u i.succ) = d

/-- Generalized inverse of swept area on the first half-turn. The test below
explicitly checks attainment. -/
noncomputable def cutAtArea (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Icc 0 Real.pi ∧ F t = v}

theorem main : ∀ (K : Set ℂ), IsCompact K → Convex ℝ K →
    ∀ o ∈ interior K, ∀ β : ℝ,
    let A := volume.real K
    let F := swept K o β
    let W := sectorArea K o β
    let d := A/8
    (Eight W Real.pi d ↔ F Real.pi = 4*d ∧
      ∀ v ∈ ({d, 2*d, 3*d} : Finset ℝ),
        let t := cutAtArea F v
        t ∈ Ioo 0 Real.pi ∧ F t = v ∧ W t (Real.pi+t) = 4*d) ∧
    (Eight W Real.pi d → ∀ t ∈ Icc 0 Real.pi,
      3*d ≤ W t (Real.pi+t) ∧ W t (Real.pi+t) ≤ 5*d) := by
  sorry

end OMA.S_mo_310646
