import OMAStatements.S_mo_143165
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_143165

theorem OMA.solution : type_of% @OMA.S_mo_143165.main := by
  refine ⟨?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g
      ext n
      simp [thetaOp, mul_add]
    · intro r f
      ext n
      simp only [thetaOp, PowerSeries.coeff_mk, map_smul, smul_eq_mul]
      ring
    · intro f g
      ext n
      simp only [thetaOp, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      have hcast : (n : R) = (p.1 : R) + (p.2 : R) := by
        rw [← hp_eq, Nat.cast_add]
      rw [hcast]
      ring
    · intro n
      ext k
      simp only [thetaOp, PowerSeries.coeff_mk, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
      split_ifs with hk
      · subst hk; ring
      · simp
  · intro R _ _ _ f
    constructor
    · intro h0
      refine ⟨PowerSeries.constantCoeff f, ?_⟩
      ext n
      cases n with
      | zero => simp
      | succ k =>
        have hcoeff := congrArg (PowerSeries.coeff (k + 1)) h0
        simp only [thetaOp, PowerSeries.coeff_mk, map_zero] at hcoeff
        have hne : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hfk : PowerSeries.coeff (k + 1) f = 0 := (mul_eq_zero.mp hcoeff).resolve_left hne
        simp [hfk]
    · rintro ⟨c, rfl⟩
      ext n
      cases n with
      | zero => simp [thetaOp]
      | succ k => simp [thetaOp]
