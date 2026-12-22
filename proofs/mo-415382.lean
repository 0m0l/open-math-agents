import OMAStatements.S_mo_415382
import Mathlib

namespace OMA.P_mo_415382
open OMA.S_mo_415382

theorem e6_sos (x : Fin 7 → Int) :
    6 * cartanE6Aff x =
      3 * (2 * x 2 - x 1) ^ 2 + (3 * x 1 - 2 * x 0) ^ 2 +
      3 * (2 * x 4 - x 3) ^ 2 + (3 * x 3 - 2 * x 0) ^ 2 +
      3 * (2 * x 6 - x 5) ^ 2 + (3 * x 5 - 2 * x 0) ^ 2 := by
  unfold cartanE6Aff; ring

theorem e7_sos (x : Fin 8 → Int) :
    12 * cartanE7Aff x =
      6 * (2 * x 3 - x 2) ^ 2 + 2 * (3 * x 2 - 2 * x 1) ^ 2 + (4 * x 1 - 3 * x 0) ^ 2 +
      6 * (2 * x 6 - x 5) ^ 2 + 2 * (3 * x 5 - 2 * x 4) ^ 2 + (4 * x 4 - 3 * x 0) ^ 2 +
      6 * (2 * x 7 - x 0) ^ 2 := by
  unfold cartanE7Aff; ring

theorem e6_proper (T : Fin 7 → Bool) (hT : IsProperSubset T) : IsSpherical cartanE6Aff T := by
  obtain ⟨i, hi⟩ := hT
  intro x hx ⟨j, hj⟩
  by_contra h
  push_neg at h
  have hs := e6_sos x
  have a1 : (2 * x 2 - x 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 2 - x 1), sq_nonneg (3 * x 1 - 2 * x 0), sq_nonneg (2 * x 4 - x 3),
      sq_nonneg (3 * x 3 - 2 * x 0), sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 0)]
  have a2 : (3 * x 1 - 2 * x 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 2 - x 1), sq_nonneg (3 * x 1 - 2 * x 0), sq_nonneg (2 * x 4 - x 3),
      sq_nonneg (3 * x 3 - 2 * x 0), sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 0)]
  have a3 : (2 * x 4 - x 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 2 - x 1), sq_nonneg (3 * x 1 - 2 * x 0), sq_nonneg (2 * x 4 - x 3),
      sq_nonneg (3 * x 3 - 2 * x 0), sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 0)]
  have a4 : (3 * x 3 - 2 * x 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 2 - x 1), sq_nonneg (3 * x 1 - 2 * x 0), sq_nonneg (2 * x 4 - x 3),
      sq_nonneg (3 * x 3 - 2 * x 0), sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 0)]
  have a5 : (2 * x 6 - x 5) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 2 - x 1), sq_nonneg (3 * x 1 - 2 * x 0), sq_nonneg (2 * x 4 - x 3),
      sq_nonneg (3 * x 3 - 2 * x 0), sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 0)]
  have a6 : (3 * x 5 - 2 * x 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 2 - x 1), sq_nonneg (3 * x 1 - 2 * x 0), sq_nonneg (2 * x 4 - x 3),
      sq_nonneg (3 * x 3 - 2 * x 0), sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 0)]
  simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at a1 a2 a3 a4 a5 a6
  have hxi := hx i hi
  fin_cases i <;> fin_cases j <;> simp at hxi hj <;> omega

theorem e7_proper (T : Fin 8 → Bool) (hT : IsProperSubset T) : IsSpherical cartanE7Aff T := by
  obtain ⟨i, hi⟩ := hT
  intro x hx ⟨j, hj⟩
  by_contra h
  push_neg at h
  have hs := e7_sos x
  have a1 : (2 * x 3 - x 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 3 - x 2), sq_nonneg (3 * x 2 - 2 * x 1), sq_nonneg (4 * x 1 - 3 * x 0),
      sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 0),
      sq_nonneg (2 * x 7 - x 0)]
  have a2 : (3 * x 2 - 2 * x 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 3 - x 2), sq_nonneg (3 * x 2 - 2 * x 1), sq_nonneg (4 * x 1 - 3 * x 0),
      sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 0),
      sq_nonneg (2 * x 7 - x 0)]
  have a3 : (4 * x 1 - 3 * x 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 3 - x 2), sq_nonneg (3 * x 2 - 2 * x 1), sq_nonneg (4 * x 1 - 3 * x 0),
      sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 0),
      sq_nonneg (2 * x 7 - x 0)]
  have a4 : (2 * x 6 - x 5) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 3 - x 2), sq_nonneg (3 * x 2 - 2 * x 1), sq_nonneg (4 * x 1 - 3 * x 0),
      sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 0),
      sq_nonneg (2 * x 7 - x 0)]
  have a5 : (3 * x 5 - 2 * x 4) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 3 - x 2), sq_nonneg (3 * x 2 - 2 * x 1), sq_nonneg (4 * x 1 - 3 * x 0),
      sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 0),
      sq_nonneg (2 * x 7 - x 0)]
  have a6 : (4 * x 4 - 3 * x 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 3 - x 2), sq_nonneg (3 * x 2 - 2 * x 1), sq_nonneg (4 * x 1 - 3 * x 0),
      sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 0),
      sq_nonneg (2 * x 7 - x 0)]
  have a7 : (2 * x 7 - x 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * x 3 - x 2), sq_nonneg (3 * x 2 - 2 * x 1), sq_nonneg (4 * x 1 - 3 * x 0),
      sq_nonneg (2 * x 6 - x 5), sq_nonneg (3 * x 5 - 2 * x 4), sq_nonneg (4 * x 4 - 3 * x 0),
      sq_nonneg (2 * x 7 - x 0)]
  simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at a1 a2 a3 a4 a5 a6 a7
  have hxi := hx i hi
  fin_cases i <;> fin_cases j <;> simp at hxi hj <;> omega

theorem e6_sph_proper (T : Fin 7 → Bool) (h : IsSpherical cartanE6Aff T) : IsProperSubset T := by
  by_contra hp
  have hT : ∀ i, T i = true := by
    intro i; by_contra hi; exact hp ⟨i, by simpa using hi⟩
  have := h ![3, 2, 1, 2, 1, 2, 1] (fun i hi => by simp [hT i] at hi) ⟨0, by decide⟩
  revert this; decide

theorem e7_sph_proper (T : Fin 8 → Bool) (h : IsSpherical cartanE7Aff T) : IsProperSubset T := by
  by_contra hp
  have hT : ∀ i, T i = true := by
    intro i; by_contra hi; exact hp ⟨i, by simpa using hi⟩
  have := h ![4, 3, 2, 1, 3, 2, 1, 2] (fun i hi => by simp [hT i] at hi) ⟨0, by decide⟩
  revert this; decide

theorem card7 : ∀ T : Fin 7 → Bool, IsProperSubset T → subsetCard T ≤ 6 := by
  unfold IsProperSubset subsetCard; decide +kernel

theorem card8 : ∀ T : Fin 8 → Bool, IsProperSubset T → subsetCard T ≤ 7 := by
  unfold IsProperSubset subsetCard; decide +kernel

end OMA.P_mo_415382

open OMA.S_mo_415382 OMA.P_mo_415382 in
/-- Sum-of-squares decompositions of the affine Cartan forms show the null vector spans the kernel; a proper subset kills a coordinate of it. -/
theorem OMA.solution : type_of% @OMA.S_mo_415382.main := by
  refine ⟨⟨fun T => ⟨e6_sph_proper T, e6_proper T⟩,
    fun T h => card7 T (e6_sph_proper T h),
    ⟨fun i => decide (i ≠ 0), e6_proper _ ⟨0, rfl⟩, by decide⟩,
    by decide, by decide, by decide⟩,
   ⟨fun T => ⟨e7_sph_proper T, e7_proper T⟩,
    fun T h => card8 T (e7_sph_proper T h),
    ⟨fun i => decide (i ≠ 0), e7_proper _ ⟨0, rfl⟩, by decide⟩,
    by decide, by decide, by decide⟩⟩
