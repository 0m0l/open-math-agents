import OMAStatements.S_mo_406523
import Mathlib
open MeasureTheory OMA.S_mo_406523

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406523.main) := by
  intro H
  set f : ℝ × Space → ℝ := fun z => z.2 0 * z.1⁻¹ with hf
  have hdt : ∀ s x, dt f s x = x 0 * (-(s ^ 2)⁻¹) := by
    intro s x
    show deriv (fun s : ℝ => x 0 * s⁻¹) s = _
    rw [deriv_const_mul_field']
    show x 0 * deriv (fun y : ℝ => y⁻¹) s = _
    rw [deriv_inv]
  have hlap : ∀ t x, lap f t x = 0 := by
    intro t x
    simp only [lap, hf]
    apply Finset.sum_eq_zero
    intro i _
    fin_cases i <;> simp [Function.update_apply]
  have hcd : ContDiffOn ℝ ⊤ f {z | 0 < z.1} := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.mul
    · exact ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd).contDiffAt
    · exact contDiffAt_fst.inv (ne_of_gt hz)
  have heq : ∀ t : ℝ, 0 < t → ∀ x : Space,
      deriv (fun s => dt f s x) t + (2 / t) * dt f t x - t ^ (-4/3 : ℝ) * lap f t x = 0 := by
    intro t ht x
    simp only [hdt, hlap]
    have hd : HasDerivAt (fun s : ℝ => x 0 * -(s ^ 2)⁻¹) _ t :=
      (((hasDerivAt_pow 2 t).inv (by positivity)).neg.const_mul (x 0))
    rw [hd.deriv]
    simp only [Nat.cast_ofNat]
    field_simp
    ring
  obtain ⟨C, hC, T, hT, hb⟩ := H f hcd heq
  have hae := enorm_ae_le_eLpNormEssSup (dt f T) volume
  set c := C * T ^ (-4/3 : ℝ) with hc
  have hae2 : ∀ᵐ x ∂(volume : Measure Space), ‖dt f T x‖ₑ ≤ ENNReal.ofReal c := by
    filter_upwards [hae] with x hx
    exact hx.trans (hb T le_rfl)
  set U : Set Space := {x | c * T ^ 2 < x 0} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hUn : U.Nonempty := ⟨fun _ => c * T ^ 2 + 1, by simp [hU]⟩
  have hpos := hUo.measure_pos (volume : Measure Space) hUn
  rw [ae_iff] at hae2
  apply hpos.ne'
  apply measure_mono_null _ hae2
  intro x hx
  simp only [Set.mem_setOf_eq, not_le]
  have hx' : c * T ^ 2 < x 0 := hx
  have hT2 : 0 < T ^ 2 := by positivity
  have hc0 : 0 ≤ c := by positivity
  rw [hdt, Real.enorm_eq_ofReal_abs]
  have : |x 0 * -(T ^ 2)⁻¹| = x 0 / T ^ 2 := by
    rw [abs_of_nonpos]
    · field_simp
    · have : 0 < x 0 := lt_of_le_of_lt (by positivity) hx'
      have : 0 < (T^2)⁻¹ := by positivity
      nlinarith
  rw [this, ENNReal.ofReal_lt_ofReal_iff (by have := lt_of_le_of_lt (by positivity : 0 ≤ c * T^2) hx'; positivity)]
  rw [lt_div_iff₀ hT2]
  exact hx'
