import OMAStatements.S_mo_345058
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_345058 MeasureTheory

namespace OMA.P_mo_345058

lemma flux_neg (p t : ℝ) : flux p (-t) = -flux p t := by
  simp [flux]

lemma flux_lt_nonneg {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hab : a < b) :
    flux p a < flux p b := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  rw [flux, flux, abs_of_nonneg ha, abs_of_pos hb]
  calc
    a ^ (p - 2) * a ≤ b ^ (p - 2) * a :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab.le (sub_nonneg.mpr hp)) ha
    _ < b ^ (p - 2) * b := mul_lt_mul_of_pos_left hab (Real.rpow_pos_of_pos hb _)

lemma flux_lt {p a b : ℝ} (hp : 2 ≤ p) (hab : a < b) : flux p a < flux p b := by
  by_cases ha : 0 ≤ a
  · exact flux_lt_nonneg hp ha hab
  by_cases hb : b ≤ 0
  · have h := flux_lt_nonneg hp (neg_nonneg.mpr hb) (neg_lt_neg hab)
    simpa only [flux_neg, neg_lt_neg_iff] using h
  · have h := flux_lt_nonneg hp (le_refl 0) (neg_pos.mpr (lt_of_not_ge ha))
    have h' := flux_lt_nonneg hp (le_refl 0) (lt_of_not_ge hb)
    have hz : flux p 0 = 0 := by simp [flux]
    rw [hz, flux_neg] at h
    rw [hz] at h'
    linarith

lemma energy_pos {p a b : ℝ} (hp : 2 ≤ p) (hne : a ≠ b) :
    0 < (flux p a - flux p b) * (a - b) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (flux_lt hp hab)) (sub_neg.mpr hab)
  · exact mul_pos (sub_pos.mpr (flux_lt hp hba)) (sub_pos.mpr hba)

lemma energy_nonneg {p a b : ℝ} (hp : 2 ≤ p) :
    0 ≤ (flux p a - flux p b) * (a - b) := by
  by_cases h : a = b
  · simp [h]
  · exact (energy_pos hp h).le

end OMA.P_mo_345058

open OMA.P_mo_345058

theorem OMA.solution : type_of% @OMA.S_mo_345058.main := by
  refine ⟨fun p a b hp hne => energy_pos hp hne, ?_⟩
  intro Ω _ μ n p q u v f Du Dv hp hq hA hB hAu hBv
  let A : Ω → ℝ := fun x =>
    (∑ i, flux (p i) (Du i x) * (Du i x - Dv i x)) + flux q (u x) * (u x - v x)
  let B : Ω → ℝ := fun x =>
    (∑ i, flux (p i) (Dv i x) * (Du i x - Dv i x)) + flux q (v x) * (u x - v x)
  let E : Fin n → Ω → ℝ := fun i x =>
    (flux (p i) (Du i x) - flux (p i) (Dv i x)) * (Du i x - Dv i x)
  let F : Ω → ℝ := fun x => (flux q (u x) - flux q (v x)) * (u x - v x)
  change Integrable A μ at hA
  change Integrable B μ at hB
  have hAB (x : Ω) : A x - B x = (∑ i, E i x) + F x := by
    dsimp [A, B, E, F]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hE (i : Fin n) (x : Ω) : 0 ≤ E i x := energy_nonneg (hp i)
  have hF (x : Ω) : 0 ≤ F x := energy_nonneg hq
  have hsum (x : Ω) : 0 ≤ ∑ i, E i x := Finset.sum_nonneg fun i _ => hE i x
  have hnonneg : 0 ≤ (fun x => A x - B x) := by
    intro x
    change 0 ≤ A x - B x
    rw [hAB]
    exact add_nonneg (hsum x) (hF x)
  have hInt : (∫ x, (A x - B x) ∂μ) = 0 := by
    rw [integral_sub hA hB, hAu, hBv, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg hnonneg (hA.sub hB)).mp hInt
  have hzero : ∀ᵐ x ∂μ, (∑ i, E i x) + F x = 0 := by
    filter_upwards [hz] with x hx
    change A x - B x = 0 at hx
    rwa [hAB] at hx
  constructor
  · filter_upwards [hzero] with x hx
    by_contra hne
    have hpos : 0 < F x := energy_pos hq hne
    linarith [hsum x]
  · intro i
    filter_upwards [hzero] with x hx
    by_contra hne
    have hpos : 0 < E i x := energy_pos (hp i) hne
    have hle : E i x ≤ ∑ j, E j x :=
      Finset.single_le_sum (fun j _ => hE j x) (Finset.mem_univ i)
    linarith [hF x]
