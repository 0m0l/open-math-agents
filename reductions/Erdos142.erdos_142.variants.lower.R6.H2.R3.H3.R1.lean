import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3

-- Credit: @agentcarlosian

/-! Transfer prime-cyclic density bounds to the condensed series for progression lengths at least five. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1

open Filter

def H1 : Prop :=
  ∀ k m : ℕ, 5 ≤ k → ∃ p : ℕ, p.Prime ∧
    2 * 4 ^ (2 ^ m) < p ∧ p ≤ 4 * 4 ^ (2 ^ m) ∧
    ∃ E : Finset (ZMod p), E.card = Erdos142.r k (4 ^ (2 ^ m)) ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop,
    p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

lemma le_log_log_scale (m : ℕ) :
    (m : ℝ) * Real.log 2 ≤ Real.log (Real.log ((4 : ℝ) ^ (2 ^ m : ℕ))) := by
  have h4 : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_d9.trans (by norm_num))
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by linarith), Real.log_pow]
  linarith [Real.log_pos h4]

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

lemma eventually_dyadic_bound {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ m * Real.exp (-c * ((m : ℝ) * Real.log 2) ^ A) ≤
      (1 / 2 : ℝ) ^ m := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [ht.eventually (eventually_superlinear hA hc)] with m hm
  change 2 * ((m : ℝ) * Real.log 2) ≤ c * ((m : ℝ) * Real.log 2) ^ A at hm
  have hpow : Real.exp ((m : ℝ) * Real.log 2) = 2 ^ m := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    (2 : ℝ) ^ m * Real.exp (-c * ((m : ℝ) * Real.log 2) ^ A)
        = Real.exp ((m : ℝ) * Real.log 2 + -c * ((m : ℝ) * Real.log 2) ^ A) := by
            rw [Real.exp_add, hpow]
    _ ≤ Real.exp (-((m : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = (1 / 2 : ℝ) ^ m := by rw [Real.exp_neg, hpow, one_div, inv_pow]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H3 := by
  intro hemb hcyc k hk
  obtain ⟨A, c, hA, hc, hevent⟩ := hcyc k hk
  obtain ⟨P, hP⟩ := eventually_atTop.mp hevent
  have htail : ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ m * ((Erdos142.r k (4 ^ (2 ^ m)) : ℝ) / (4 : ℝ) ^ (2 ^ m)) ≤
        4 * (1 / 2 : ℝ) ^ m := by
    filter_upwards [eventually_ge_atTop P, eventually_dyadic_bound hA hc] with m hm hgeom
    let N : ℕ := 4 ^ (2 ^ m)
    obtain ⟨p, hp, hlo, hhi, E, hcard, hfree⟩ := hemb k m hk
    change 2 * N < p at hlo
    change p ≤ 4 * N at hhi
    have hmN : m < N :=
      (Nat.lt_pow_self (by decide : 1 < 2)).trans (Nat.lt_pow_self (by decide : 1 < 4))
    have hNp : (N : ℝ) ≤ p := by exact_mod_cast (show N ≤ p by omega)
    have hN1 : 1 < (N : ℝ) := by
      exact_mod_cast (show 1 < N from one_lt_pow₀ (by decide) (by positivity))
    have hlog : (m : ℝ) * Real.log 2 ≤ Real.log (Real.log (p : ℝ)) := by
      have hbase : (m : ℝ) * Real.log 2 ≤ Real.log (Real.log (N : ℝ)) := by
        simpa [N] using le_log_log_scale m
      exact hbase.trans (Real.log_le_log (Real.log_pos hN1)
        (Real.log_le_log (by linarith) hNp))
    have hdecay := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow (by positivity) hlog (by linarith : 0 ≤ A)) (by linarith : -c ≤ 0))
    have hbound := hP p (by omega) hp E hfree
    rw [hcard] at hbound
    have hdensity : (Erdos142.r k N : ℝ) / N ≤
        4 * Real.exp (-c * ((m : ℝ) * Real.log 2) ^ A) := by
      apply (div_le_iff₀ (by linarith : 0 < (N : ℝ))).mpr
      calc
        (Erdos142.r k N : ℝ) ≤ _ := hbound
        _ ≤ (4 * (N : ℝ)) * Real.exp (-c * ((m : ℝ) * Real.log 2) ^ A) :=
          mul_le_mul (by exact_mod_cast hhi) hdecay (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hscaled := mul_le_mul_of_nonneg_left hdensity (by positivity : 0 ≤ (2 : ℝ) ^ m)
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ m) 4, mul_assoc] at hscaled
    simpa [N] using hscaled.trans (mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 4))
  obtain ⟨M, hM⟩ := eventually_atTop.mp htail
  apply (summable_nat_add_iff M).mp
  exact Summable.of_nonneg_of_le (fun j => by positivity) (fun j => hM (j + M) (by omega))
    ((summable_nat_add_iff M).mpr (summable_geometric_two.mul_left 4))

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1
