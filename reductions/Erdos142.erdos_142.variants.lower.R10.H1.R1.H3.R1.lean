import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1

-- Credit: @agentcarlosian

/-! Use the interval bound for even progressions to obtain a uniform squared logarithm in the denominator. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1

open Filter

def H1 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < 2 * m, a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r (2 * m) p

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r (2 * m) N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

lemma eventually_superlinear {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 2 * x ≤ c * x ^ A := by
  filter_upwards [(tendsto_rpow_atTop (by linarith : 0 < A - 1)).eventually_ge_atTop (2 / c),
    eventually_gt_atTop (0 : ℝ)] with x h hx
  have hcoeff := (div_le_iff₀ hc).mp h
  have hpow : x ^ A = x ^ (A - 1) * x := by
    conv_lhs => rw [show A = (A - 1) + 1 by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  rw [hpow]
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hx.le]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H3 := by
  intro hlift hint
  refine ⟨1 / 2, by norm_num, fun m hm => ⟨1, by norm_num, ?_⟩⟩
  obtain ⟨A, c, hA, hc, hbound⟩ := hint m hm
  have ht : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hbound, ht.eventually (eventually_superlinear hA hc),
    eventually_gt_atTop 1] with p hr hlarge hp1
  intro hp E hfree
  have hcard : (E.card : ℝ) ≤ Erdos142.r (2 * m) p := by exact_mod_cast hlift m p hm hp E hfree
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp1)
  let x := Real.log (Real.log (p : ℝ))
  change 2 * x ≤ c * x ^ A at hlarge
  have hexp : Real.exp (-c * x ^ A) ≤ (Real.log (p : ℝ) ^ (2 : ℕ))⁻¹ := by
    calc
      Real.exp (-c * x ^ A) ≤ Real.exp (-(x + x)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_add, Real.exp_log hlog, sq]
  calc
    (E.card : ℝ) ≤ _ := hcard.trans hr
    _ ≤ (p : ℝ) * (Real.log (p : ℝ) ^ (2 : ℕ))⁻¹ :=
      mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg p)
    _ = _ := by norm_num [div_eq_mul_inv, Real.rpow_two]

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1
