import OMAStatements.S_mo_303320
import Mathlib
open Polynomial OMA.S_mo_303320

theorem OMA.solution : type_of% @OMA.S_mo_303320.main := by
  refine ⟨1, fun I h => ?_, fun ⟨p, q, hp, hq, h⟩ => ?_⟩
  · obtain ⟨g, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    have := Ideal.mem_span_singleton.1 (h g (Ideal.mem_span_singleton_self g))
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    have := eq_zero_of_dvd_of_degree_lt ((dvd_add_left (dvd_mul_left g 1)).1 this) (degree_derivative_lt hg)
    exact .inr (Ideal.span_singleton_eq_top.2 (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hg, Polynomial.derivative_eq_zero.1 this]; rfl)))
  rw [one_mul, add_sub_assoc, degree_mul, degree_X, degree_add_eq_left_of_degree_lt ((degree_sub_le _ _).trans_lt (max_lt (by rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right (degree_ne_bot.2 hq) (degree_derivative_lt hp)) (by rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_left (degree_ne_bot.2 hp) (degree_derivative_lt hq)))), degree_eq_natDegree (mul_ne_zero hp hq)] at h
  norm_cast at h
  omega
