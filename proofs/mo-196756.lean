import OMAStatements.S_mo_196756
import Mathlib
-- Credit: @pankajarm

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace OMA.X196756
open OMA.S_mo_196756

theorem wave_cont : Continuous wave := by
  unfold wave; fun_prop

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave; exact Complex.norm_exp_ofReal_mul_I x

end OMA.X196756

open OMA.S_mo_196756 OMA.X196756 in
theorem OMA.solution : type_of% @OMA.S_mo_196756.main := by
  intro E _ _ _ _ _ _ m _ p hp _ t ht Ω _ P _ X hid hind
  set μ := m.withDensity p with hμ
  have hwm : Measurable wave := wave_cont.measurable
  have hlim : ∀ i, ∀ᵐ ω ∂P, Tendsto (observed (fun j => X i j ω)) atTop
      (𝓝 (charFun μ (t i))) := by
    intro i
    let Y : ℕ → Ω → ℂ := fun j ω => wave (X i j ω)
    have hident : ∀ j, IdentDistrib (Y j) (Y 0) P P :=
      fun j => ((hid i j).trans (hid i 0).symm).comp hwm
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) Y) := by
      intro j k hjk
      exact (hind i j k hjk).comp hwm hwm
    have hint : Integrable (Y 0) P := by
      refine Integrable.of_bound
        (hwm.comp_aemeasurable (hid i 0).aemeasurable_fst).aestronglyMeasurable 1 ?_
      exact Eventually.of_forall (fun ω => (wave_norm _).le)
    have hE : P[Y 0] = charFun μ (t i) := by
      have h1 := ((hid i 0).comp hwm).integral_eq
      simp only [Function.comp_def] at h1
      change ∫ ω, wave (X i 0 ω) ∂P = _
      rw [h1, charFun_apply]
      congr 1
      funext x
      simp [wave, real_inner_comm]
    have := strong_law_ae Y hint hindep hident
    rw [hE] at this
    exact this
  rw [← ae_all_iff] at hlim
  filter_upwards [hlim] with ω hω
  intro q hq _
  constructor
  · intro h
    have heq : ∀ i, charFun μ (t i) = charFun (m.withDensity q) (t i) :=
      fun i => tendsto_nhds_unique (hω i) (h i)
    have hcf : charFun μ = charFun (m.withDensity q) := by
      apply Continuous.ext_on ht continuous_charFun continuous_charFun
      rintro _ ⟨i, rfl⟩
      exact heq i
    exact (withDensity_eq_iff_of_sigmaFinite hp hq).1 (Measure.ext_of_charFun hcf)
  · intro h i
    have : m.withDensity q = μ := (withDensity_congr_ae h).symm
    rw [this]
    exact hω i
