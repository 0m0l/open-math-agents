import OMAStatements.S_mo_118619
import Mathlib
open MeasureTheory Set OMA.S_mo_118619
private lemma k {u d : ℝ → ℝ} (hu : L2half u) (hp : Primitive u d) (hd : ∀ᵐ x ∂volume.restrict (Ioi 0), d x = 0) (x : ℝ) (hx : 0 ≤ x) : u x = 0 := by
  have c (x : ℝ) (hx : 0 ≤ x) : u x = u 0 := by
    have := hp 0 x le_rfl hx
    rw [intervalIntegral.integral_of_le hx, integral_congr_ae (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hd)] at this
    simpa [sub_eq_zero] using this
  have := (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 (hu.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => c x hx.le))
  simp [Real.volume_Ioi] at this
  rw [c x hx, this]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118619.main) := by
  intro sol
  obtain ⟨v, d, e, -, hv, hd, -, -, hp, hq, -, he, hr⟩ := sol 1 one_pos 0 0 MemLp.zero MemLp.zero (by simp [Primitive]) 1
  have := k hd hq (by filter_upwards [he] with x hx; simpa using hx)
  simp [k hv hp (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => this x hx.le) 0 le_rfl, this 0 le_rfl] at hr
