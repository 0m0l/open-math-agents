import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2

-- Credit: @agentcarlosian

/-! A cyclic Gowers lower bound supplies the additional hypothesis for the interval increment. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1

open Finset Real Filter BigOperators

def H1 : Prop :=
  ∀ (k q : ℕ) [Fact q.Prime], 7 ≤ k → k ≤ q → ∀ E : Finset (ZMod q),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
    (2 : ℝ) ≤ ((E.card : ℝ) / (q : ℝ)) ^ (k - 1) * (q : ℝ) →
    let α := (E.card : ℝ) / (q : ℝ)
    let δ := α ^ k / (2 * ((k - 1 : ℕ) : ℝ))
    let f : ZMod q → ℝ := fun x ↦ (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤ ∑ x : ZMod q, ∑ h : Fin (k - 1) → ZMod q,
      ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j)

def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ D₀ L₀ T₀ : ℝ, 0 < D₀ ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    (∃ (q : ℕ) (_ : Fact q.Prime), k ≤ q ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      E.card = S.card ∧
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) ∧
      (S.card : ℝ) / (4 * (N : ℝ)) ≤ (E.card : ℝ) / (q : ℝ) ∧
      let α := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x ↦ (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) ^ k * (α ^ k / (2 * ((k - 1 : ℕ) : ℝ))) ^ (2 ^ (k - 1)) ≤ ∑ x : ZMod q, ∑ h : Fin (k - 1) → ZMod q,
        ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j)) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' + 1 ≤ p ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D₀ / Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2.H2 := by
  intro hbox hinc k hk
  obtain ⟨D, L, T, hD, step⟩ := hinc k hk
  refine ⟨D, max L ((k : ℝ) + 4), max T 2, hD, ?_⟩
  intro N S hN hS hpos hfree hprime
  intro p hp hb
  change max T 2 < p at hp
  change max L ((k : ℝ) + 4) * sqrt p ≤ log (log (N : ℝ)) at hb
  have hp2 := (le_max_right T 2).trans_lt hp
  have hpeq : p = log (2 * (N : ℝ) / S.card) := by
    dsimp [p] at hp2 ⊢
    exact max_eq_right ((lt_max_iff.mp hp2).resolve_left (lt_irrefl _)).le
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hpos
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hbudget := (mul_le_mul_of_nonneg_right (le_max_right L ((k : ℝ) + 4)) (sqrt_nonneg p)).trans hb
  let m := k - 1
  have hm : (m : ℝ) + 1 = k := by exact_mod_cast (show m + 1 = k by dsimp [m]; omega)
  have hkr : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hlarge : (2 * (k : ℝ) + 4) * p ≤ log (N : ℝ) := by
    let t := (((k : ℝ) + 4) / 2) * sqrt p
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have he := exp_le_exp.mpr hbudget
    rw [exp_log hlN, show ((k : ℝ) + 4) * sqrt p = t + t by dsimp [t]; ring, exp_add] at he
    have hsquare := (mul_self_le_mul_self ht (show t ≤ exp t by linarith [add_one_le_exp t])).trans he
    have hfac : 2 * (k : ℝ) + 4 ≤ ((k : ℝ) + 4)^2 / 4 := by nlinarith [sq_nonneg (k : ℝ)]
    calc (2 * (k : ℝ) + 4) * p ≤ ((k : ℝ) + 4)^2 / 4 * p := mul_le_mul_of_nonneg_right hfac (by linarith)
         _ = t * t := by dsimp [t]; rw [show (↑k + 4) / 2 * sqrt p * ((↑k + 4) / 2 * sqrt p) = (↑k + 4)^2 / 4 * (sqrt p)^2 by ring, sq_sqrt (by linarith)]
         _ ≤ _ := hsquare
  obtain ⟨q, hq, hlo, hhi, hc, hf, hα⟩ := hprime
  let : Fact q.Prime := ⟨hq⟩
  let E := S.image (fun x : ℕ ↦ (x : ZMod q))
  have hqk : k ≤ q := by
    have hkn : (k : ℝ) ≤ N := by nlinarith [log_le_sub_one_of_pos hn, mul_nonneg (show 0 ≤ 2 * (k : ℝ) + 4 by positivity) (show 0 ≤ p - 2 by linarith)]
    have : k ≤ N := by exact_mod_cast hkn
    omega
  have hdens : 2 ≤ ((E.card : ℝ) / q) ^ m * (q : ℝ) := by
    have heq : (S.card : ℝ) / (4 * N) = exp (-p) / 2 := by
      rw [exp_neg, hpeq, exp_log (by positivity)]
      field_simp
      <;> ring
    have he : (2 : ℝ) ^ m ≤ exp (log (N : ℝ) - (m : ℝ) * p) := by
      calc (2 : ℝ) ^ m ≤ (exp 1) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
           _ = exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
           _ ≤ _ := exp_le_exp.mpr (by rw [← hm] at hlarge; nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (show 0 ≤ p - 1 by linarith)])
    rw [sub_eq_add_neg, exp_add, exp_log hn, ← mul_neg, Real.exp_nat_mul] at he
    calc (2 : ℝ) ≤ (exp (-p) / 2) ^ m * (2 * (N : ℝ)) := by
           rw [div_pow]
           have ht : (0 : ℝ) < 2 ^ m := by positivity
           rw [div_mul_eq_mul_div, le_div_iff₀ ht]
           linarith
         _ ≤ ((E.card : ℝ) / q) ^ m * (q : ℝ) := by
           apply mul_le_mul
           · apply pow_le_pow_left₀ (by positivity)
             rwa [← heq]
           · exact_mod_cast hlo.le
           · positivity
           · positivity
  exact step N S hN hS hpos hfree ⟨q, inferInstance, hqk, hlo, hhi, hc, hf, hα,
    hbox k q hk hqk E hf hdens⟩ ((le_max_left T 2).trans_lt hp)
    ((mul_le_mul_of_nonneg_right (le_max_left L ((k : ℝ) + 4)) (sqrt_nonneg p)).trans hb)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1
