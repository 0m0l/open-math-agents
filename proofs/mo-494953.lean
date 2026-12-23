import OMAStatements.S_mo_494953
import Mathlib
open OMA.S_mo_494953 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_494953.main := by
  intro k q _ _ F initial nonconj u v B M w
  have hk : LinearMap.ker B = ⊥ := LinearMap.ker_eq_bot'.2 nonconj
  have hd0 := ((LinearMap.isUnit_iff_isUnit_det B).1 ((LinearMap.isUnit_iff_ker_eq_bot B).2 hk)).ne_zero
  have hd : M.det ≠ 0 := by rwa [LinearMap.det_toMatrix']
  have split a b : F 1 (a, b) = F 1 (a, 0) + B b := by rw [show B b = F 1 (0, b) from rfl, ← map_add]; simp
  have hw : B w = v - F 1 (u, 0) := by
    rw [← LinearMap.toMatrix'_mulVec]
    simp [w, M, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, smul_smul, hd0]
  refine ⟨hd, initial _ _, by rw [split, hw]; abel, fun a b ha hb => ?_⟩
  rw [initial] at ha
  subst a
  exact ⟨rfl, LinearMap.ker_eq_bot.1 hk (by rw [hw, ← hb, split]; abel)⟩
