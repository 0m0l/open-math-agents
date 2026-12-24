import OMAStatements.S_hartree_fock_electron_gas_uniqueness_positive_temperature
import Mathlib

open MeasureTheory Metric Set
open OMA.S_hartree_fock_electron_gas_uniqueness_positive_temperature

namespace OMA_Helpers
noncomputable section

abbrev E := Rd 1

def occ (x : E) := (closedBall x 1).indicator (fun _ => (1 : ℝ))
def mass := volume.real (closedBall (0 : E) 1)
def rho := (2 * Real.pi)⁻¹ * mass

lemma mass_pos : 0 < mass :=
  ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
    measure_closedBall_lt_top.ne

lemma total (x : E) : ∫ k, occ x k = mass := by
  unfold occ mass
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
  unfold Measure.real
  rw [Measure.addHaar_closedBall_center]

lemma admissible (x : E) : IsAdmissible 1 rho (occ x) := by
  refine ⟨measurable_const.indicator measurableSet_closedBall, ?_, ?_, ?_, by rw [total, pow_one]; rfl⟩
  · intro k
    by_cases h : k ∈ closedBall x 1 <;> simp [occ,h]
  · have e : (fun k => ‖k‖ ^ 2 * occ x k) =
        (closedBall x 1).indicator (fun k => ‖k‖ ^ 2) := by
      ext k
      by_cases h : k ∈ closedBall x 1 <;> simp [occ,h]
    rw [e, integrable_indicator_iff measurableSet_closedBall]
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  · rw [occ, integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const measure_closedBall_lt_top.ne

lemma shifted {f : E → ℝ} (hf : Integrable f) {c : ℝ} (hc : c ≠ 0) :
    (∫ k, f k - c) = 0 := by
  apply integral_undef
  intro hi
  have h : Integrable (fun _ : E => c) := by
    exact (hf.sub hi).congr (Filter.Eventually.of_forall fun k => sub_sub_cancel _ _)
  have := (integrable_const_iff_isFiniteMeasure hc).mp h
  exact (measure_ne_top (volume : Measure E) univ) (by simp)

-- In freeEnergy the outer integral includes the subtraction.
-- Its subtracted term is constant in the outer variable.
lemma lower {f : E → ℝ} (hf : IsAdmissible 1 rho f) :
    0 ≤ freeEnergy 1 (fun _ => 1) 1 f := by
  have aux (c : ℝ) : 0 ≤ ∫ k, ‖k‖ ^ 2 * f k - c := by
    by_cases hc : c = 0
    · simp only [hc, sub_zero]
      exact integral_nonneg fun k => mul_nonneg (sq_nonneg _) (hf.2.1 k).1
    rw [shifted hf.2.2.1 hc]
  exact mul_nonneg (by positivity) (aux _)

lemma energy (x : E) : freeEnergy 1 (fun _ => 1) 1 (occ x) = 0 := by
  have ent (k : E) : S (occ x k) = 0 := by
    by_cases h : k ∈ closedBall x 1 <;> simp [occ,h,S]
  unfold freeEnergy
  simp only [ent, integral_zero, mul_zero, sub_zero, one_mul, integral_const_mul,
    total, integral_mul_const, pow_one]
  have := mass_pos
  rw [shifted (admissible x).2.2.1 (by positivity), mul_zero]

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_hartree_fock_electron_gas_uniqueness_positive_temperature.main) := by
  intro H
  have hw : IsAdmissibleInteraction 1 (fun _ => 1) :=
    ⟨fun _ _ => one_pos, fun _ _ _ _ => le_rfl, fun _ => 0, fun _ => 1,
      integrable_zero _ _ _, memLp_top_const _,
      Filter.Eventually.of_forall fun _ => (zero_add _).symm⟩
  obtain ⟨f,_,_,uniq⟩ := H 1 le_rfl _ hw rho
    (mul_nonneg (by positivity) mass_pos.le) 1 zero_lt_one
  have eq (x : E) : occ x =ᵐ[volume] f :=
    uniq _ (admissible x) fun g hg => by rw [energy]; exact lower hg
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ E 2
  have hz : occ x =ᵐ[volume] fun _ => 0 := by
    filter_upwards [(eq x).trans (eq 0).symm] with k hk
    by_cases h : k ∈ closedBall x 1
    · have h0 : k ∉ closedBall (0 : E) 1 := by
        intro h0
        rw [mem_closedBall, dist_comm] at h
        rw [mem_closedBall] at h0
        rw [← dist_zero_right] at hx
        linarith [dist_triangle x k 0]
      rw [hk]; exact indicator_of_notMem h0 _
    exact indicator_of_notMem h _
  exact mass_pos.ne' (by rw [← total x, integral_congr_ae hz, integral_zero])
