import OMAStatements.S_mo_52975
import Mathlib
namespace OMA_H_O
open OMA.S_mo_52975
theorem dd (a b c : ℚ) (ha : 0 < a) : D a b c ↔ a*c - b^2 ≠ 0 := by
  constructor
  · intro h hd
    have := (h (-b) a (by
      intro u v
      unfold pair
      linear_combination v * hd)).2
    exact ha.ne' this
  · intro hd x y h
    have h1 := h 1 0
    have h2 := h 0 1
    unfold pair at h1 h2
    have hy : y = 0 := by
      have : (a*c - b^2) * y = 0 := by linear_combination a * h2 - b * h1
      exact (mul_eq_zero.mp this).resolve_left hd
    subst hy
    have : a * x = 0 := by linear_combination h1
    exact ⟨(mul_eq_zero.mp this).resolve_left ha.ne', rfl⟩
theorem hh (a b c : ℚ) (ha : 0 < a) : Hodge a b c ↔ a*c - b^2 < 0 := by
  constructor
  · intro h
    have := h (-b) a (by unfold pair; ring) (Or.inr ha.ne')
    have e : pair a b c (-b) a (-b) a = a * (a*c - b^2) := by unfold pair; ring
    rw [e] at this
    by_contra hn
    exact absurd this (not_lt.mpr (mul_nonneg ha.le (not_lt.mp hn)))
  · intro hd x y h hxy
    unfold pair at h
    have hy : y ≠ 0 := by
      intro hy
      subst hy
      have : a * x = 0 := by linear_combination h
      have := (mul_eq_zero.mp this).resolve_left ha.ne'
      simp [this] at hxy
    have e : a * pair a b c x y x y = (a*c - b^2) * y^2 := by
      unfold pair
      linear_combination (a * x + b * y) * h
    have hp : a * pair a b c x y x y < 0 := by
      rw [e]; exact mul_neg_of_neg_of_pos hd (by positivity)
    by_contra hn
    exact absurd hp (not_lt.mpr (mul_nonneg ha.le (not_lt.mp hn)))
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_52975.main := by
  refine ⟨fun a b c ha => ⟨OMA_H_O.dd a b c ha, OMA_H_O.hh a b c ha⟩, ?_, ?_, ?_, ?_⟩
  · rw [OMA_H_O.dd _ _ _ one_pos]; norm_num
  · rw [OMA_H_O.hh _ _ _ one_pos]; norm_num
  · rw [OMA_H_O.dd _ _ _ one_pos]; norm_num
  · rw [OMA_H_O.hh _ _ _ one_pos]; norm_num
