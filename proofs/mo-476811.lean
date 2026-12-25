import OMAStatements.S_mo_476811
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_476811.main := by
  intro n hn
  refine ⟨fun R _ => ⟨fun a => ⟨∑ j : Fin n, C (a j) * X ^ (j : ℕ), fun i => ?_⟩, fun f g => ?_⟩, fun k _ => ⟨?_, dvd_rfl, fun t a b => ?_, fun s t h => ?_⟩⟩
  · simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h).symm
      simp [this]
    · simp
  · rw [X_pow_dvd_iff]
    constructor
    · intro h i
      have := h i i.isLt
      rw [coeff_sub] at this
      exact sub_eq_zero.mp this
    · intro h d hd
      rw [coeff_sub, h ⟨d, hd⟩, sub_self]
  · intro h
    rw [X_pow_dvd_iff] at h
    have := h 1 (by omega)
    simp at this
  · rw [sub_eq_zero, pow_eq_zero_iff (by omega)]
  · by_contra hst
    have h1 := (h (C (X - C t))).mpr (by
      unfold OMA.S_mo_476811.inFiber
      simp)
    unfold OMA.S_mo_476811.inFiber at h1
    rw [Polynomial.map_C, X_pow_dvd_iff] at h1
    have := h1 0 (by omega)
    simp [sub_eq_zero] at this
    exact hst this
