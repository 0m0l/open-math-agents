import OMAStatements.S_mo_88468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_88468.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K G _ _ ρ ⟨P, hP⟩ g h
    have hcomm_d : (P⁻¹ * ρ g * P) * (P⁻¹ * ρ h * P) = (P⁻¹ * ρ h * P) * (P⁻¹ * ρ g * P) := by
      apply Units.ext
      set A : Matrix (Fin 2) (Fin 2) K := ↑(P⁻¹ * ρ g * P)
      set B : Matrix (Fin 2) (Fin 2) K := ↑(P⁻¹ * ρ h * P)
      have g01 : A 0 1 = 0 := (hP g).1
      have g10 : A 1 0 = 0 := (hP g).2
      have h01 : B 0 1 = 0 := (hP h).1
      have h10 : B 1 0 = 0 := (hP h).2
      change A * B = B * A
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, g01, g10, h01, h10] <;> ring
    have hconj : P * ((P⁻¹ * ρ g * P) * (P⁻¹ * ρ h * P)) * P⁻¹ =
        P * ((P⁻¹ * ρ h * P) * (P⁻¹ * ρ g * P)) * P⁻¹ := by rw [hcomm_d]
    have hl : P * ((P⁻¹ * ρ g * P) * (P⁻¹ * ρ h * P)) * P⁻¹ = ρ g * ρ h := by group
    have hr : P * ((P⁻¹ * ρ h * P) * (P⁻¹ * ρ g * P)) * P⁻¹ = ρ h * ρ g := by group
    rwa [hl, hr] at hconj
  · intro K _ α β hne B hB
    have h01 := congrFun (congrFun hB 0) 1
    have h10 := congrFun (congrFun hB 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at h01 h10
    have e1 : B 0 1 * (β - α) = 0 := by linear_combination h01
    have e2 : B 1 0 * (α - β) = 0 := by linear_combination h10
    exact ⟨(mul_eq_zero.mp e1).resolve_right (sub_ne_zero.mpr hne.symm),
           (mul_eq_zero.mp e2).resolve_right (sub_ne_zero.mpr hne)⟩
  · intro p m hp
    refine ⟨fun X ↦ by rw [pow_mul]; ring, ?_⟩
    have hpos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by omega) m
    omega
  · intro p k hp hk a d α β hsum hprod ha hd
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hd_lt : ‖d‖ < 1 := by
      rw [hd, zpow_neg, zpow_natCast]
      rw [inv_lt_one_iff₀]; right
      exact one_lt_pow₀ hp1 (by omega)
    have hnm : ‖α‖ * ‖β‖ = ‖d‖ := by rw [← norm_mul, hprod]
    have hult : ‖a‖ ≤ max ‖α‖ ‖β‖ := by
      rw [← hsum]; exact IsUltrametricDist.norm_add_le_max α β
    have hmax_ge : 1 ≤ max ‖α‖ ‖β‖ := by rwa [ha] at hult
    by_cases hcmp : ‖β‖ ≤ ‖α‖
    · left
      have hα_ge : 1 ≤ ‖α‖ := by rwa [max_eq_left hcmp] at hmax_ge
      have hβ_lt : ‖β‖ < ‖α‖ := by
        by_contra hge; push Not at hge
        have heq : ‖β‖ = ‖α‖ := le_antisymm hcmp hge
        have : 1 ≤ ‖d‖ := by rw [← hnm, heq]; nlinarith
        linarith
      have hα_eq : ‖α‖ = 1 := by
        have hstrict : ‖α + β‖ = max ‖α‖ ‖β‖ := by
          exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hβ_lt.ne'
        rw [hsum, ha, max_eq_left hcmp] at hstrict
        exact hstrict.symm
      refine ⟨hα_eq, ?_⟩
      rw [hα_eq, one_mul] at hnm
      exact hnm.trans hd
    · right
      push Not at hcmp
      have hstrict : ‖α + β‖ = max ‖α‖ ‖β‖ :=
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hcmp.ne
      rw [hsum, ha, max_eq_right hcmp.le] at hstrict
      have hβ_eq : ‖β‖ = 1 := hstrict.symm
      refine ⟨hβ_eq, ?_⟩
      rw [hβ_eq, mul_one] at hnm
      exact hnm.trans hd
