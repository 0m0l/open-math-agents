import OMAStatements.S_mo_161503
import Mathlib

namespace OMA_H_S
open OMA.S_mo_161503 Real

lemma dup (s : ℝ) : gammaR s * gammaR (s + 1) = gammaC s := by
  unfold gammaR gammaC
  have h := Real.Gamma_mul_Gamma_add_half (s/2)
  have e1 : (s+1)/2 = s/2 + 1/2 := by ring
  have e2 : 2 * (s/2) = s := by ring
  rw [e1]
  rw [e2] at h
  have p1 : π ^ (-s/2) * π ^ (-(s+1)/2) * sqrt π = π ^ (-s) := by
    rw [sqrt_eq_rpow, ← rpow_add pi_pos, ← rpow_add pi_pos]
    congr 1; ring
  have p2 : (2:ℝ) ^ (1 - s) = 2 * 2 ^ (-s) := by
    rw [sub_eq_add_neg, rpow_add two_pos, rpow_one]
  have p3 : (2 * π) ^ (-s) = 2 ^ (-s) * π ^ (-s) := mul_rpow two_pos.le pi_pos.le
  rw [p3]
  calc _ = π ^ (-s/2) * π ^ (-(s+1)/2) * (Gamma (s/2) * Gamma (s/2 + 1/2)) := by ring
    _ = _ := by rw [h, p2, ← p1]; ring

lemma pos (s : ℝ) (hs : 0 < s) : 0 < gammaR s ∧ 0 < gammaC s := by
  constructor
  · exact mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by positivity))
  · exact mul_pos (mul_pos two_pos (rpow_pos_of_pos (by positivity) _)) (Gamma_pos_of_pos hs)

lemma recR (s : ℝ) (hs : 0 < s) : gammaR (s + 2) = (s / (2 * π)) * gammaR s := by
  unfold gammaR
  have e1 : (s+2)/2 = s/2 + 1 := by ring
  have e2 : -(s+2)/2 = -s/2 + -1 := by ring
  rw [e1, e2, Gamma_add_one (by positivity), rpow_add pi_pos, rpow_neg_one]
  field_simp

lemma recC (s : ℝ) (hs : 0 < s) : gammaC (s + 1) = (s / (2 * π)) * gammaC s := by
  unfold gammaC
  rw [neg_add, rpow_add (by positivity : (0:ℝ) < 2 * π), rpow_neg_one, Gamma_add_one hs.ne']
  field_simp
end OMA_H_S

open OMA.S_mo_161503 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_161503.main := by
  refine ⟨fun s _ => dup s, fun s hs => ⟨recR s hs, recC s hs⟩, ?_, pos⟩
  intro m h s _
  exact Finset.prod_congr rfl (fun p _ => by rw [dup])
