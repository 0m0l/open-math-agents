import OMAStatements.S_mo_406523

open OMA.S_mo_406523

namespace OMA.P_mo_406523
open MeasureTheory

noncomputable def g : ℝ × Space → ℝ := fun z => z.2 0 * z.1⁻¹

lemma dt_g (s : ℝ) (x : Space) : dt g s x = x 0 * -(s ^ 2)⁻¹ := by
  unfold dt g
  simp only
  rw [deriv_const_mul_field']
  show x 0 * deriv (fun y : ℝ => y⁻¹) s = _
  rw [deriv_inv]

lemma dt_g_fun (x : Space) : (fun s => dt g s x) = fun s => x 0 * -(s ^ 2)⁻¹ := by
  funext s
  exact dt_g s x

lemma ddt_g (t : ℝ) (ht : t ≠ 0) (x : Space) :
    deriv (fun s => dt g s x) t = x 0 * (2 / t ^ 3) := by
  rw [dt_g_fun]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 := (h1.inv (by positivity)).neg.const_mul (x 0)
  have h3 : HasDerivAt (fun s : ℝ => x 0 * -(s ^ 2)⁻¹) (x 0 * -(-(2 * t) / (t ^ 2) ^ 2)) t := h2
  rw [h3.deriv]
  field_simp

lemma lap_g (t : ℝ) (x : Space) : lap g t x = 0 := by
  unfold lap g
  simp [Fin.sum_univ_three, Function.update_apply]

lemma g_smooth : ContDiffOn ℝ ⊤ g {z | 0 < z.1} := by
  unfold g
  exact (ContDiff.contDiffOn ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd)).mul
    (ContDiffOn.inv contDiff_fst.contDiffOn (fun z hz => ne_of_gt hz))

end OMA.P_mo_406523

open OMA.P_mo_406523 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406523.main) := by
  intro h
  obtain ⟨C, _, T, hT, hb⟩ := h g g_smooth (by
    intro t ht x
    rw [ddt_g t ht.ne', dt_g, lap_g]
    field_simp
    ring)
  have hb := hb T le_rfl
  set M := C * T ^ (-4 / 3 : ℝ)
  have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure Space),
      ‖dt g T x‖ₑ ≤ ENNReal.ofReal M :=
    (MeasureTheory.ae_le_eLpNormEssSup).mono (fun x hx => hx.trans hb)
  set U : Set Space := {x | (|M| + 1) * T ^ 2 < x 0}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hne : U.Nonempty := ⟨fun _ => (|M| + 1) * T ^ 2 + 1, by simp [U]⟩
  have hpos := hU.measure_pos (MeasureTheory.volume : MeasureTheory.Measure Space) hne
  have hsub : U ⊆ {x | ¬ (‖dt g T x‖ₑ ≤ ENNReal.ofReal M)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, U] at hx ⊢
    rw [dt_g, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff', not_or, not_le, not_le]
    have hT2 : 0 < T ^ 2 := by positivity
    have habs : |x 0 * -(T ^ 2)⁻¹| = x 0 / T ^ 2 := by
      rw [abs_mul, abs_neg, abs_inv, abs_of_pos hT2, abs_of_pos (by nlinarith [abs_nonneg M])]
      rfl
    rw [habs]
    have hq : |M| + 1 < x 0 / T ^ 2 := by rw [lt_div_iff₀ hT2]; exact hx
    constructor
    · linarith [le_abs_self M]
    · linarith [abs_nonneg M]
  have h0 := MeasureTheory.measure_mono_null hsub (MeasureTheory.ae_iff.1 hae)
  exact hpos.ne' h0
