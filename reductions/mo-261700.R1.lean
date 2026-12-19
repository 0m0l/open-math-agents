import OMAStatements.S_mo_261700
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
The figure-eight limit and the uniform upper estimate are independent parts of
MathOverflow 261700. The lower-bound step asks for a sequence of genuine
Jordan regions approaching the area, perimeter and ordered invisible-pair
measure of two unit disks joined by a vanishing connector. The upper-bound
step is an unnormalized geometric inequality for general Jordan regions.

Source: https://mathoverflow.net/questions/261700/shape-that-balances-isoperimetric-ratio-with-invisibility
-/

open Set MeasureTheory Filter Topology OMA.S_mo_261700

namespace OMA.R_mo_261700_R1

/-- Area, perimeter and invisible-pair measure limits for a two-disk approximation. -/
def H1 : Prop :=
  ∃ S : ℕ → Set Plane, ∃ γ : ℕ → Loop,
    (∀ k, IsJordanRegion (S k) (γ k)) ∧
    Tendsto (fun k => (volume (S k)).toReal) atTop (𝓝 (2 * Real.pi)) ∧
    Tendsto (fun k => perimeter (γ k)) atTop (𝓝 (4 * Real.pi)) ∧
    Tendsto (fun k => ((volume.prod volume) (invisiblePairs (S k))).toReal)
      atTop (𝓝 (2 * Real.pi ^ 2))

/-- A uniform inequality between invisible-pair measure, area and perimeter. -/
def H2 : Prop :=
  ∀ (S : Set Plane) (γ : Loop), IsJordanRegion S γ →
    16 * Real.pi * ((volume.prod volume) (invisiblePairs S)).toReal ≤
      perimeter γ ^ 2 * (volume S).toReal

theorem main : H1 → H2 → type_of% @OMA.S_mo_261700.main := by
  intro approximants estimate
  unfold SharpProduct
  constructor
  · rintro z ⟨S, γ, hS, rfl⟩
    have areaPos : 0 < (volume S).toReal :=
      ENNReal.toReal_pos (ne_of_gt (Measure.measure_pos_of_nonempty_interior volume hS.2.1))
        hS.1.measure_lt_top.ne
    have perimeterPos : 0 < perimeter γ := hS.2.2.2.2.2.2.2.2
    unfold score
    rw [div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos perimeterPos) (sq_pos_of_pos areaPos))).2
    have bound := mul_le_mul_of_nonneg_right (estimate S γ hS) areaPos.le
    nlinarith only [bound]
  · intro y hy
    obtain ⟨S, γ, hS, hArea, hPerimeter, hInvisible⟩ := approximants
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    have hp₂ : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) hp
    have hp₄ : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) hp
    have hScore : Tendsto (fun k => score (S k) (γ k)) atTop (𝓝 (1 / 4)) := by
      have h := (((tendsto_const_nhds (x := (4 * Real.pi)) (f := atTop)).mul hArea).div
        (hPerimeter.pow 2) (pow_ne_zero _ hp₄)).mul
          (hInvisible.div (hArea.pow 2) (pow_ne_zero _ hp₂))
      have hval :
          (4 * Real.pi * (2 * Real.pi) / (4 * Real.pi) ^ 2) *
            (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 2) = (1 : ℝ) / 4 := by
        field_simp
      rw [hval] at h
      exact h
    exact le_of_tendsto hScore (Eventually.of_forall fun k => hy ⟨S k, γ k, hS k, rfl⟩)

end OMA.R_mo_261700_R1
