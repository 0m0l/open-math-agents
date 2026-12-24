import OMAStatements.S_mo_79100
import Mathlib.RingTheory.LocalRing.Basic

open OMA.S_mo_79100
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_79100.main := by
  intro h
  letI : IsLocalRing (ℂ ⊗[ℝ] ℂ) := h
  let t : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] Complex.I
  let f := AlgHom.liftEquiv ℝ ℂ ℂ ℂ (AlgHom.id ℝ ℂ)
  let g := AlgHom.liftEquiv ℝ ℂ ℂ ℂ Complex.conjAe.toAlgHom
  have hf : f t = -1 := by
    change Complex.I * Complex.I = -1
    exact Complex.I_mul_I
  have hg : g t = 1 := by
    change Complex.I * (starRingEnd ℂ) Complex.I = 1
    rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  have hp : ¬ IsUnit (1 + t) := by
    intro hu
    have hm := hu.map f.toRingHom
    change IsUnit (f (1 + t)) at hm
    simpa only [map_add, map_one, hf, add_neg_cancel, isUnit_iff_ne_zero, ne_eq, not_true_eq_false] using hm
  have hn : ¬ IsUnit (1 - t) := by
    intro hu
    have hm := hu.map g.toRingHom
    change IsUnit (g (1 - t)) at hm
    simpa only [map_sub, map_one, hg, sub_self, isUnit_iff_ne_zero, ne_eq, not_true_eq_false] using hm
  have hs : (1 + t) + (1 - t) = algebraMap ℝ (ℂ ⊗[ℝ] ℂ) (1 + 1) := by
    rw [map_add, map_one]
    abel
  have hu : IsUnit ((1 + t) + (1 - t)) := by
    rw [hs]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (1 : ℝ) + 1 ≠ 0)).map (algebraMap ℝ _)
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).elim hp hn
