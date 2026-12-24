import FormalConjectures.ErdosProblems.«173»
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Geometry.Euclidean.Congruence
import Mathlib.Geometry.Euclidean.Simplex

/-!
# A rotation-symmetric special case of Erdős Problem 173

A three-point orbit gives a monochromatic equilateral triangle of any prescribed
side length. The reduction isolates the two cases not settled by this construction.
-/

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos173_erdos_173_R2

open Affine Erdos173 EuclideanGeometry
open scoped Congruent EuclideanGeometry

/-- A colouring invariant under a turn of 120 degrees about some centre has
monochromatic copies of every equilateral triangle. The orientation only specifies
which direction to turn; invariance under a rotation also implies invariance under its inverse. -/
def H1 : Prop :=
  ∀ (c : ℝ² → Fin 2) (a : ℝ²) (o : Orientation ℝ ℝ² (Fin 2))
    (T : Triangle ℝ ℝ²),
    (∀ v : ℝ², c (a + o.rotation (↑(2 * Real.pi / 3 : ℝ) : Real.Angle) v) = c (a + v)) →
    T.Equilateral → HasMonochromaticCopy c T

/-- The symmetric remainder: both candidate exceptions are non-equilateral. -/
def H2 : Prop :=
  ∀ (c : ℝ² → Fin 2) (T₁ T₂ : Triangle ℝ ℝ²),
    (∃ (a : ℝ²) (o : Orientation ℝ ℝ² (Fin 2)),
      ∀ v : ℝ², c (a + o.rotation (↑(2 * Real.pi / 3 : ℝ) : Real.Angle) v) = c (a + v)) →
    ¬ T₁.Equilateral → ¬ T₂.Equilateral →
    ¬ HasMonochromaticCopy c T₁ → ¬ HasMonochromaticCopy c T₂ →
    ∃ σ : Equiv.Perm (Fin 3), T₁.points ∘ σ ≅ T₂.points

/-- The remaining colourings have no such rotation symmetry at any centre. -/
def H3 : Prop :=
  ∀ (c : ℝ² → Fin 2) (T₁ T₂ : Triangle ℝ ℝ²),
    (¬ ∃ (a : ℝ²) (o : Orientation ℝ ℝ² (Fin 2)),
      ∀ v : ℝ², c (a + o.rotation (↑(2 * Real.pi / 3 : ℝ) : Real.Angle) v) = c (a + v)) →
    ¬ HasMonochromaticCopy c T₁ → ¬ HasMonochromaticCopy c T₂ →
    ∃ σ : Equiv.Perm (Fin 3), T₁.points ∘ σ ≅ T₂.points

/-- Scale a nonzero vector so that its three-point orbit has the required side length. -/
lemma equilateral_rotation_orbit : H1 := by
  intro c a o T hc hT
  let θ : Real.Angle := ↑(2 * Real.pi / 3 : ℝ)
  let R := o.rotation θ
  change ∀ v : ℝ², c (a + R v) = c (a + v) at hc
  have hθ : θ ≠ 0 := by
    have hval : θ.toReal = 2 * Real.pi / 3 :=
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    intro h
    rw [h, Real.Angle.toReal_zero] at hval
    linarith [Real.pi_pos]
  have hsum : θ + (θ + θ) = 0 := by
    dsimp [θ]
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_add, show
      2 * Real.pi / 3 + (2 * Real.pi / 3 + 2 * Real.pi / 3) = 2 * Real.pi by ring,
      Real.Angle.coe_two_pi]
  have hcycle (v : ℝ²) : R (R (R v)) = v := by
    simp only [R, Orientation.rotation_rotation, hsum, Orientation.rotation_zero]
    rfl
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hs : 0 < dist (T.points 0) (T.points 1) :=
    dist_pos.mpr (T.independent.injective.ne h01)
  let w : ℝ² := T.points 0 - T.points 1
  have hw : w ≠ 0 := sub_ne_zero.mpr (T.independent.injective.ne h01)
  have hd : 0 < dist w (R w) := dist_pos.mpr (fun h =>
    hθ ((o.rotation_eq_self_iff_angle_eq_zero hw θ).mp h.symm))
  let r : ℝ := dist (T.points 0) (T.points 1) / dist w (R w)
  let v : ℝ² := r • w
  have hv : dist v (R v) = dist (T.points 0) (T.points 1) := by
    change dist (r • w) (R (r • w)) = _
    rw [map_smul, dist_smul₀, Real.norm_of_nonneg (div_nonneg hs.le hd.le)]
    exact div_mul_cancel₀ _ hd.ne'
  let p : Fin 3 → ℝ² := ![a + v, a + R v, a + R (R v)]
  have d01 : dist (p 0) (p 1) = dist (T.points 0) (T.points 1) := by
    change dist (a + v) (a + R v) = _
    simpa only [dist_add_left] using hv
  have d12 : dist (p 1) (p 2) = dist (T.points 0) (T.points 1) := by
    change dist (a + R v) (a + R (R v)) = _
    rw [dist_add_left, R.isometry.dist_eq, hv]
  have d20 : dist (p 2) (p 0) = dist (T.points 0) (T.points 1) := by
    change dist (a + R (R v)) (a + v) = _
    rw [dist_add_left]
    calc
      dist (R (R v)) v = dist (R (R (R v))) (R v) := (R.isometry.dist_eq _ _).symm
      _ = dist (T.points 0) (T.points 1) := by rw [hcycle, hv]
  have d02 := (dist_comm (p 0) (p 2)).trans d20
  have he02 := hT.dist_eq h02 h01
  have he12 := hT.dist_eq h12 h01
  have hcon : p ≅ T.points := by
    apply Congruent.of_dist_eq
    intro i j
    fin_cases i <;> fin_cases j
    · simp
    · exact d01
    · exact d02.trans he02.symm
    · exact (dist_comm (p 1) (p 0)).trans (d01.trans (dist_comm (T.points 0) (T.points 1)))
    · simp
    · exact d12.trans he12.symm
    · exact d20.trans (he02.symm.trans (dist_comm (T.points 0) (T.points 2)))
    · exact (dist_comm (p 2) (p 1)).trans
        (d12.trans (he12.symm.trans (dist_comm (T.points 1) (T.points 2))))
    · simp
  have ha : ∠ (p 0) (p 1) (p 2) = Real.pi / 3 :=
    (angle_eq_of_congruent hcon 0 1 2).trans (hT.angle_eq_pi_div_three h01 h02 h12)
  have hi : AffineIndependent ℝ p := by
    apply affineIndependent_iff_not_collinear_of_ne h01 h02 h12 |>.mpr
    rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, ha]
    rintro (h | h | h | h)
    · rw [h, dist_self] at d01
      linarith
    · rw [h, dist_self] at d12
      linarith
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  refine ⟨⟨p, hi⟩, hcon, c (a + v), ?_⟩
  intro j
  fin_cases j
  · rfl
  · exact hc v
  · exact (hc (R v)).trans (hc v)

/-- If a rotation symmetry exists, an omitted triangle cannot be equilateral.
This leaves the symmetric non-equilateral case and the case without the symmetry. -/
theorem main : H1 → H2 → H3 → type_of% @Erdos173.erdos_173 := by
  classical
  intro h₁ h₂ h₃ c T₁ T₂ hn₁ hn₂
  by_cases hs : ∃ (a : ℝ²) (o : Orientation ℝ ℝ² (Fin 2)),
      ∀ v : ℝ², c (a + o.rotation (↑(2 * Real.pi / 3 : ℝ) : Real.Angle) v) = c (a + v)
  · obtain ⟨a, o, hc⟩ := hs
    exact h₂ c T₁ T₂ ⟨a, o, hc⟩ (fun he => hn₁ (h₁ c a o T₁ hc he))
      (fun he => hn₂ (h₁ c a o T₂ hc he)) hn₁ hn₂
  · exact h₃ c T₁ T₂ hs hn₁ hn₂

end OMA.R_Erdos173_erdos_173_R2
