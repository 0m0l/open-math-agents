import OMAStatements.S_mo_492537
import Mathlib
open MeasureTheory OMA.S_mo_492537
 theorem OMA.solution : type_of% @OMA.S_mo_492537.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simpa [moment] using (hasDerivAt_pow 2 a)
  · intro x y
    simp [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul]
  · rintro ⟨π, hπ, hd⟩
    have hz (s : ℝ) : firstTerm (π s) = 0 := by
      have h : ∀ᵐ x ∂((π s).map Prod.fst), x = (0 : ℝ) := by
        rw [(hπ s).2.1]; simp
      have hp := (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton (0 : ℝ))).1 h
      apply integral_eq_zero_of_ae
      filter_upwards [hp] with p hp
      change p.1 = 0 at hp
      simp [hp]
    have hh := hd 1
    simp_rw [hz] at hh
    have he := hh.unique (hasDerivAt_const (1 : ℝ) (0 : ℝ))
    norm_num at he
