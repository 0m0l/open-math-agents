import OMAStatements.S_mo_361617
import Mathlib

-- Problem: mo-361617
-- Upstream: https://mathoverflow.net/questions/361617
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_361617

theorem OMA.solution : type_of% @OMA.S_mo_361617.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F inst st d α T
    cases st with
    | split => simp [baseChangeEulerInv, twistedEulerInv, twistChar]
    | inert =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, eulerInv]
      induction d with
      | zero => simp [prodFin]
      | succ n ih =>
        simp only [prodFin, ih]
        ring
    | ramified =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, zero_mul]
      have h : eulerInv d α 0 = 1 := by
        unfold eulerInv
        induction d with
        | zero => rfl
        | succ n ih => rw [prodFin, ih, mul_zero, sub_zero, mul_one]
      rw [h, mul_one]
  · intro F inst st d k α hk
    cases st with
    | split => simp [baseChangeTrace, twistChar, two_mul]
    | inert =>
      simp only [baseChangeTrace, twistChar]
      split
      · next h => rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul, two_mul]
      · next h =>
          have ho : Odd k := Nat.odd_iff.mpr (by omega)
          rw [ho.neg_one_pow]
          ring
    | ramified => simp [baseChangeTrace, twistChar, zero_pow (show k ≠ 0 by omega)]
  · intro F inst m md b bd t td e f s hb hd hm he hn
    rw [hb, hd, hm]
    rw [← mul_right_inj' (mul_ne_zero he hn)]
    have h : e s * md (1 - s) * (f s / e s * td (1 - s)) =
        f s * (md (1 - s) * td (1 - s)) := by
      field_simp
    rw [h]
  · intro F inst e ed f fd s he hf
    rw [div_mul_div_comm, he, hf, div_one]
  · refine ⟨fun _ => 1, fun _ => 1, id, fun _ => 1, id, fun _ => 1,
      fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · intro c
      exact ⟨c + 1, by simp⟩
