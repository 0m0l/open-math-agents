import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3
import Mathlib

-- Credit: @agentcarlosian

/-! Transfer a dyadic progression-free set bound to prime cyclic groups. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k p : ℕ, 6 ≤ k → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k (2 ^ (Nat.log 2 p + 1))

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop,
    (Erdos142.r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3.H2 := by
  intro lift dyadic k hk
  obtain ⟨A, c, hA, hc, hj⟩ := dyadic k hk
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hj
  have hA₀ : 0 < A := by linarith
  have ht : Tendsto (fun p : ℕ ↦ Real.log (Real.log (p : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA₀).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop (2 ^ J), eventually_ge_atTop (8 : ℕ),
    ht.eventually_ge_atTop (2 * Real.log 2 / c)] with p hpJ hp8 hbig hp E hfree
  let j := Nat.log 2 p + 1
  have hjJ : J ≤ j := (Nat.le_log_of_pow_le (by decide : 1 < 2) hpJ).trans (Nat.le_succ _)
  have hceil : p < 2 ^ j := Nat.lt_pow_succ_log_self (by decide) _
  have hscale : (2 : ℝ) ^ j ≤ 2 * (p : ℝ) := by
    exact_mod_cast (show 2 ^ j ≤ 2 * p by
      dsimp only [j]
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne_zero))
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog : 1 < Real.log (p : ℝ) := by
    have he : Real.exp 1 < (p : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) (by exact_mod_cast hp8 : (8 : ℝ) ≤ p)
    simpa using Real.log_lt_log (Real.exp_pos 1) he
  have hlogj : Real.log (p : ℝ) ≤ j := by
    have h := Real.log_le_log hp₀ (show (p : ℝ) ≤ (2 : ℝ) ^ j by exact_mod_cast hceil.le)
    rw [Real.log_pow] at h
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg j) hl2)
  have hpow := Real.rpow_le_rpow (Real.log_pos hlog).le
    (Real.log_le_log (by linarith : 0 < Real.log (p : ℝ)) hlogj) hA₀.le
  have habs := (div_le_iff₀ hc).mp hbig
  have hexp : 2 * Real.exp (-c * Real.log (j : ℝ) ^ A) ≤
      Real.exp (-(c / 2) * Real.log (Real.log (p : ℝ)) ^ A) := by
    calc _ = Real.exp (Real.log 2 + (-c * Real.log (j : ℝ) ^ A)) := by
               rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
         _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hpow hc.le])
  calc (E.card : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) := by exact_mod_cast lift k p hk hp E hfree
       _ ≤ _ := hJ j hjJ
       _ ≤ (2 * (p : ℝ)) * Real.exp (-c * Real.log (j : ℝ) ^ A) :=
           mul_le_mul_of_nonneg_right hscale (Real.exp_nonneg _)
       _ = (p : ℝ) * (2 * Real.exp (-c * Real.log (j : ℝ) ^ A)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hexp hp₀.le

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1
