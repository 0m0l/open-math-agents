import OMAStatements.S_mo_472823
import Mathlib

open Module

theorem OMA.solution : type_of% @OMA.S_mo_472823.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ H0n H0s OP H1n H1s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      f₁ f₂ δ f₃ hf₁ h12 h2d hd3 hf₃ hOP
    have hr1 : finrank k (LinearMap.range f₁) = finrank k H0n :=
      LinearMap.finrank_range_of_inj hf₁
    have h2 : finrank k (LinearMap.range f₂) + finrank k (LinearMap.ker f₂) = finrank k H0s :=
      LinearMap.finrank_range_add_finrank_ker f₂
    rw [h12, hr1] at h2
    have hd : finrank k (LinearMap.range δ) + finrank k (LinearMap.ker δ) = finrank k OP :=
      LinearMap.finrank_range_add_finrank_ker δ
    rw [h2d, hOP] at hd
    have h3 : finrank k (LinearMap.range f₃) + finrank k (LinearMap.ker f₃) = finrank k H1n :=
      LinearMap.finrank_range_add_finrank_ker f₃
    rw [hd3, LinearMap.range_eq_top.mpr hf₃, finrank_top] at h3
    omega
  · intro h0 h1 hstep
    constructor
    · intro h; exact h 0
    · intro hzero n
      induction n using Int.induction_on with
      | zero => exact hzero
      | succ m ih =>
        have := hstep (m : ℤ)
        omega
      | pred m ih =>
        have := hstep (-(m : ℤ) - 1)
        rw [sub_add_cancel] at this
        omega
  · refine ⟨fun n => (n + 1).toNat, fun n => (-(n + 1)).toNat,
      fun n => by dsimp only; omega,
      fun n => by dsimp only; omega⟩
