-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_489520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489520.main := by
  refine ⟨?_, ?_⟩
  · intro F s z d hd n
    induction n with
    | zero =>
      simp only [OMA.S_mo_489520.orbit, Finset.range_zero, Finset.prod_empty]
      exact hasDerivAt_id' z
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm]
      exact (hd n).comp z ih
  · let a : Bool → ℂ := fun i => if i then (2 : ℂ) else (-2 : ℂ)
    let F : Bool → ℂ → ℂ := fun i z => if ‖z‖ < 1 then a i * z else 0
    have ha_norm : ∀ i, ‖a i‖ = 2 := by
      intro i
      cases i <;> norm_num [a]
    refine ⟨F, a, ?_, ?_, ?_⟩
    · intro h
      have hval := congrFun h (1 / 2 : ℂ)
      have hlt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
      simp only [F, a, hlt, ↓reduceIte, Bool.false_eq_true] at hval
      norm_num at hval
    · intro i
      refine ⟨?_, ?_, ?_, ha_norm i⟩
      · exact Measurable.ite
          (measurableSet_lt continuous_norm.measurable measurable_const)
          (measurable_const.mul measurable_id)
          measurable_const
      · simp [F]
      · have hlin : HasDerivAt (fun z : ℂ => a i * z) (a i) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (a i)
        refine hlin.congr_of_eventuallyEq ?_
        rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
        refine ⟨1, zero_lt_one, fun z hz => ?_⟩
        simp only [dist_zero_right] at hz
        simp [F, hz]
    · have hzero : ∀ s z k, OMA.S_mo_489520.orbit F s z k = 0 →
          ∀ n ≥ k, OMA.S_mo_489520.orbit F s z n = 0 := by
        intro s z k hk n hn
        induction hn with
        | refl => exact hk
        | @step m _ ih => simp [OMA.S_mo_489520.orbit, ih, F]
      have hnorm : ∀ s z k, OMA.S_mo_489520.orbit F s z k = 0 ∨
          ‖OMA.S_mo_489520.orbit F s z k‖ = 2 ^ k * ‖z‖ := by
        intro s z k
        induction k with
        | zero =>
          right
          simp [OMA.S_mo_489520.orbit]
        | succ k ih =>
          rcases ih with h0 | hk
          · left
            simp [OMA.S_mo_489520.orbit, h0, F]
          · by_cases hlt : ‖OMA.S_mo_489520.orbit F s z k‖ < 1
            · right
              have hstep : OMA.S_mo_489520.orbit F s z (k + 1) =
                  a (s k) * OMA.S_mo_489520.orbit F s z k := if_pos hlt
              rw [hstep, norm_mul, ha_norm, hk]
              ring
            · left
              exact if_neg hlt
      intro z s
      by_cases hz : z = 0
      · exact ⟨0, hzero s z 0 (by simp [OMA.S_mo_489520.orbit, hz])⟩
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / ‖z‖)
        have hK2 : (K : ℝ) < (2 : ℝ) ^ K := by
          exact_mod_cast Nat.lt_two_pow_self (n := K)
        have hge : 1 ≤ (2 : ℝ) ^ K * ‖z‖ := by
          have h1 : 1 / ‖z‖ < (2 : ℝ) ^ K := lt_trans hK hK2
          have h2 : 1 < (2 : ℝ) ^ K * ‖z‖ := (div_lt_iff₀ hzpos).mp h1
          exact le_of_lt h2
        refine ⟨K + 1, hzero s z (K + 1) ?_⟩
        rcases hnorm s z K with h0 | hk
        · simp [OMA.S_mo_489520.orbit, h0, F]
        · have hnotlt : ¬ ‖OMA.S_mo_489520.orbit F s z K‖ < 1 := by linarith
          simp [OMA.S_mo_489520.orbit, F, hnotlt]
