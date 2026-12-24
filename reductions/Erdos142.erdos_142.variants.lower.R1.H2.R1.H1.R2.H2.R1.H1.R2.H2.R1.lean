import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R2

-- Credit: @agentcarlosian

/-! Add the cyclic six-term Gowers bound to the interval density-increment hypothesis. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1

open Finset Real BigOperators

def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 6 ≤ q → ∀ E : Finset (ZMod q),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) →
    (2 : ℝ) ≤ ((E.card : ℝ) / (q : ℝ)) ^ 5 * (q : ℝ) →
    let α := (E.card : ℝ) / (q : ℝ)
    let δ := α ^ 6 / 10
    let f : ZMod q → ℝ := fun x ↦ (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) ^ 6 * δ ^ 32 ≤ ∑ x : ZMod q, ∑ h : Fin 5 → ZMod q,
      ∏ ω : Finset (Fin 5), f (x + ∑ j ∈ ω, h j)

def H2 : Prop :=
  ∃ D₀ L₀ T₀ : ℝ, 0 < D₀ ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, a + i * d ∈ S) →
    (∃ (q : ℕ) (_ : Fact q.Prime), 6 ≤ q ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      E.card = S.card ∧
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
      (S.card : ℝ) / (4 * (N : ℝ)) ≤ (E.card : ℝ) / (q : ℝ) ∧
      let α := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x ↦ (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) ^ 6 * (α ^ 6 / 10) ^ 32 ≤ ∑ x : ZMod q, ∑ h : Fin 5 → ZMod q,
        ∏ ω : Finset (Fin 5), f (x + ∑ j ∈ ω, h j)) →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' + 1 ≤ p ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D₀ / Real.sqrt p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R2.H2 := by
  intro hbox hinc
  obtain ⟨D, L, T, hD, step⟩ := hinc
  refine ⟨D, max L 6, max T 2, hD, ?_⟩
  intro N S hN hS hpos hfree hprime
  intro p hp hb
  change max T 2 < p at hp
  change max L 6 * sqrt p ≤ log (log (N : ℝ)) at hb
  have hp2 := (le_max_right T 2).trans_lt hp
  have hpeq : p = log (2 * (N : ℝ) / S.card) := by
    dsimp [p] at hp2 ⊢
    exact max_eq_right ((lt_max_iff.mp hp2).resolve_left (lt_irrefl _)).le
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hpos
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hbudget := (mul_le_mul_of_nonneg_right (le_max_right L 6) (sqrt_nonneg p)).trans hb
  have hlarge : 9 * p ≤ log (N : ℝ) := by
    have he := exp_le_exp.mpr hbudget
    rw [exp_log hlN, show 6 * sqrt p = 3 * sqrt p + 3 * sqrt p by ring, exp_add] at he
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 3 * sqrt p)
      (show 3 * sqrt p ≤ exp (3 * sqrt p) by linarith [add_one_le_exp (3 * sqrt p)])
    nlinarith [sq_sqrt (by linarith : 0 ≤ p)]
  obtain ⟨q, hq, hlo, hhi, hc, hf, hα⟩ := hprime
  letI : Fact q.Prime := ⟨hq⟩
  let E := S.image (fun x : ℕ ↦ (x : ZMod q))
  have hq6 : 6 ≤ q := by
    have hg := log_le_sub_one_of_pos hn
    have : 3 ≤ N := by exact_mod_cast (show (3 : ℝ) ≤ N by linarith)
    omega
  have hdens : 2 ≤ ((E.card : ℝ) / q) ^ 5 * (q : ℝ) := by
    have heq : (S.card : ℝ) / (4 * N) = exp (-p) / 2 := by
      rw [exp_neg, hpeq, exp_log (by positivity)]
      field_simp
      <;> ring
    have he : 32 ≤ exp (log (N : ℝ) - 5 * p) := by
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
           _ ≤ (exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 _
           _ = exp 5 := by rw [← Real.exp_nat_mul]; norm_num
           _ ≤ _ := exp_le_exp.mpr (by linarith)
    have hh : exp (log (N : ℝ) - 5 * p) = (N : ℝ) * exp (-p) ^ 5 := by
      rw [sub_eq_add_neg, exp_add, exp_log hn, show -(5 * p) = (5 : ℕ) * (-p) by push_cast; ring,
        Real.exp_nat_mul]
    rw [hh] at he
    calc (2 : ℝ) ≤ (exp (-p) / 2) ^ 5 * (2 * (N : ℝ)) := by linarith
         _ ≤ ((E.card : ℝ) / q) ^ 5 * (q : ℝ) := by
           apply mul_le_mul
           · apply pow_le_pow_left₀ (by positivity)
             rwa [← heq]
           · exact_mod_cast hlo.le
           · positivity
           · positivity
  exact step N S hN hS hpos hfree ⟨q, inferInstance, hq6, hlo, hhi, hc, hf, hα,
    hbox q hq6 E hf hdens⟩ ((le_max_left T 2).trans_lt hp)
    ((mul_le_mul_of_nonneg_right (le_max_left L 6) (sqrt_nonneg p)).trans hb)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1
