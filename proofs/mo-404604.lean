import OMAStatements.S_mo_404604
import Mathlib

-- Credit: @menelikbaye-digitalmethod

-- The linear consistency criterion is Theorem 2 of Tu et al.,
-- On Dynamic Mode Decomposition (2014), doi:10.3934/jcd.2014.1.391.
private theorem extendFactor {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (X Y : V →ₗ[ℝ] W) (h : X.ker ≤ Y.ker) :
    ∃ A : W →ₗ[ℝ] W, A.comp X = Y := by
  let f := (X.ker.liftQ Y h).comp X.quotKerEquivRange.symm.toLinearMap
  obtain ⟨A, hA⟩ := f.exists_extend
  refine ⟨A, LinearMap.ext fun v => ?_⟩
  have eq := LinearMap.congr_fun hA (X.rangeRestrict v)
  change A (X v) = (X.ker.liftQ Y h) (X.quotKerEquivRange.symm ⟨X v, ⟨v,rfl⟩⟩) at eq
  rw [X.quotKerEquivRange_symm_apply_image v ⟨v,rfl⟩] at eq
  exact eq

theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  classical
  intro n m z
  intro X Y
  have synthesis (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (h : ∀ i : Fin m, A (z i.castSucc) = z i.succ) : A.comp X = Y := by
    apply LinearMap.ext
    intro v
    simp [X, Y, LinearMap.sum_apply, LinearMap.smulRight_apply, h]
  constructor
  · constructor
    · rintro ⟨A, ha⟩ v hv
      rw [← synthesis A ha, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero]
    · intro h
      obtain ⟨A, ha⟩ := extendFactor X Y h
      refine ⟨A, fun i => ?_⟩
      have v := LinearMap.congr_fun ha (Pi.single i (1 : ℝ))
      simpa [X, Y, LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.single_apply,
        ite_smul, Finset.sum_ite_eq'] using v
  · intro A P G hA hG hP contract
    have fit : Y.comp G = A.comp P := by rw [← synthesis A hA, LinearMap.comp_assoc, hG]
    refine ⟨fit, ?_⟩
    intro ε hε
    rw [fit]
    constructor
    · intro bound u hu
      simpa [LinearMap.mem_ker.mp hu] using bound u
    · intro bound u
      have proj : P (P u) = P u := LinearMap.congr_fun hP u
      have mem : u - P u ∈ P.ker := by simp [LinearMap.mem_ker, proj]
      simpa only [map_sub, LinearMap.comp_apply] using
        (bound (u-P u) mem).trans (mul_le_mul_of_nonneg_left (contract u) hε)
