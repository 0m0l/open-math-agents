import OMAStatements.S_mo_84484
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_84484.main := by
  intro ε hε
  rintro ⟨A, ⟨P, hP⟩, hA⟩
  classical
  set Sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 with hSq
  have hvol : volume Sq = 1 := by
    rw [hSq, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hfin : volume Sq < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  let f : (ℝ × ℝ) → ℝ := fun p => if p ∈ P then 0 else 3 * ε
  have hf0 : A f = A 0 := hP f (fun p hp => by simp [f, hp])
  have hP0 : volume (P : Set (ℝ × ℝ)) = 0 := (P.finite_toSet).measure_zero _
  have hae : f =ᵐ[volume.restrict Sq] fun _ => 3 * ε := by
    refine ae_restrict_of_ae ?_
    refine measure_mono_null (fun p hp => ?_) hP0
    by_contra h
    exact hp (by simp [f, show p ∉ P from h])
  have hint : IntegrableOn f Sq := by
    refine (integrable_congr hae).mpr ?_
    exact integrableOn_const hfin.ne
  have h1 := hA f hint
  have h2 := hA 0 (integrableOn_zero)
  rw [integral_congr_ae hae, setIntegral_const, Measure.real, hvol] at h1
  simp only [Pi.zero_apply, integral_zero, zero_sub, abs_neg] at h2
  simp only [ENNReal.toReal_one, smul_eq_mul, one_mul] at h1
  rw [hf0] at h1
  have := abs_le.mp h1
  have := abs_le.mp h2
  linarith
