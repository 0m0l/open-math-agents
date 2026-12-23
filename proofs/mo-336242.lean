import OMAStatements.S_mo_336242
import Mathlib

open MeasureTheory
open Measure ENNReal Set
theorem OMA.solution : type_of% @OMA.S_mo_336242.main := by
  intro d α hα hα2 f hf P Q hP hQ hPe hQe
  obtain ⟨hα0, hα1⟩ := hα
  let δ : Set (Fin d → ℝ) → ℝ := fun B => (P B).toReal - (Q B).toReal
  have hrel : ∀ B, MeasurableSet B → (1 - α) * δ B + α * δ (f ⁻¹' B) = 0 := by
    intro B hB
    have h1 := congrArg (fun m : Measure (Fin d → ℝ) => (m B).toReal) hPe
    have h2 := congrArg (fun m : Measure (Fin d → ℝ) => (m B).toReal) hQe
    simp only [add_apply, Measure.smul_apply, smul_eq_mul, map_apply hf hB]
      at h1 h2
    rw [toReal_add (mul_ne_top ofReal_ne_top (measure_ne_top _ _))
      (mul_ne_top ofReal_ne_top (measure_ne_top _ _)),
      toReal_mul, toReal_mul, toReal_ofReal (by linarith),
      toReal_ofReal hα0] at h1 h2
    simp only [δ]
    linear_combination h1 - h2
  have hbound : ∀ B, |δ B| ≤ 1 := by
    intro B
    have hp0 : 0 ≤ (P B).toReal := toReal_nonneg
    have hq0 : 0 ≤ (Q B).toReal := toReal_nonneg
    have hp1 : (P B).toReal ≤ 1 := by
      have := toReal_mono one_ne_top (prob_le_one (μ := P) (s := B))
      simpa using this
    have hq1 : (Q B).toReal ≤ 1 := by
      have := toReal_mono one_ne_top (prob_le_one (μ := Q) (s := B))
      simpa using this
    simp only [δ]
    rw [abs_le]; constructor <;> linarith
  have hstep : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ C, MeasurableSet C →
      ∃ C', MeasurableSet C' ∧ |δ C| ≤ r * |δ C'| := by
    rcases lt_or_gt_of_ne hα2 with hlt | hgt
    · have h1α : 0 < 1 - α := by linarith
      refine ⟨α / (1 - α), div_nonneg hα0 h1α.le, (div_lt_one h1α).2 (by linarith), ?_⟩
      intro C hC
      refine ⟨f ⁻¹' C, hf hC, ?_⟩
      have h := hrel C hC
      have he : δ C = -(α / (1 - α)) * δ (f ⁻¹' C) := by
        field_simp
        linarith
      rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hα0 h1α.le)]
    · have hαpos : 0 < α := by linarith
      refine ⟨(1 - α) / α, div_nonneg (by linarith) hαpos.le, (div_lt_one hαpos).2 (by linarith), ?_⟩
      intro C hC
      have hC' : MeasurableSet (f '' C) :=
        hC.image_of_measurable_injOn hf f.injective.injOn
      refine ⟨f '' C, hC', ?_⟩
      have h := hrel (f '' C) hC'
      rw [preimage_image_eq C f.injective] at h
      have he : δ C = -((1 - α) / α) * δ (f '' C) := by
        field_simp
        linarith
      rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hαpos.le)]
  obtain ⟨r, hr0, hr1, hr⟩ := hstep
  have hbdd : BddAbove (range fun B : {B : Set (Fin d → ℝ) // MeasurableSet B} => |δ B|) :=
    ⟨1, by rintro _ ⟨B, rfl⟩; exact hbound B⟩
  set D : ℝ := ⨆ B : {B : Set (Fin d → ℝ) // MeasurableSet B}, |δ B| with hD
  have hle : ∀ B, MeasurableSet B → |δ B| ≤ D := fun B hB => le_ciSup hbdd ⟨B, hB⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hle ∅ MeasurableSet.empty)
  have hDr : D ≤ r * D := by
    haveI : Nonempty {B : Set (Fin d → ℝ) // MeasurableSet B} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    apply ciSup_le
    rintro ⟨C, hC⟩
    obtain ⟨C', hC', hCC⟩ := hr C hC
    exact hCC.trans (mul_le_mul_of_nonneg_left (hle C' hC') hr0)
  have hDz : D ≤ 0 := by nlinarith
  refine ext fun B hB => ?_
  have hz : δ B = 0 := abs_eq_zero.1 (le_antisymm ((hle B hB).trans hDz) (abs_nonneg _))
  exact (toReal_eq_toReal_iff' (measure_ne_top P B) (measure_ne_top Q B)).1
    (by simp only [δ] at hz; linarith)
