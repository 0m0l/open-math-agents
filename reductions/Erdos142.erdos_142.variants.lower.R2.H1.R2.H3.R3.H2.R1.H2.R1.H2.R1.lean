import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H2.R1.H2
-- Credit: @agentcarlosian

/-!
# Triply-Exponential Sparse-Scale Transfer for Prime-Cyclic 4-AP-Free Density

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H2.R1.H2` (`|E| ≤ p * exp (-c * (log (log p)) ^ A)` for 4-AP-free
subsets `E ⊆ ZMod p`) to two self-contained hypotheses:

- `H1`: Exact cyclic window averaging `M * |E| ≤ q * r 4 M` (`1 ≤ M ≤ q`) and interval
  block-partition transfer `r 4 N * M ≤ 2 * N * r 4 M` (`1 ≤ M ≤ N`).
- `H2`: Super-polylogarithmic 4-AP-free interval density bound restricted solely to the
  triply-exponential checkpoint sequence `M_j = 2 ^ (2 ^ (2 ^ j))`.

In `main`, each sufficiently large `p` is bracketed inside `[M_j, M_(j+1))` using the
threefold binary logarithm `j = Nat.log 2 (Nat.log 2 (Nat.log 2 p))`, yielding
`log (log p) < 2 * 2 ^ j` and transferring `H2` directly to `ZMod p` via `H1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real

/-- Cyclic length-`M` window averaging and interval block-partition scale transfer for `r 4`. -/
def H1 : Prop :=
  (∀ (q M : ℕ), 1 ≤ M → M ≤ q →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) →
      M * E.card ≤ q * Erdos142.r 4 M) ∧
  (∀ (N M : ℕ), 1 ≤ M → M ≤ N →
    Erdos142.r 4 N * M ≤ 2 * N * Erdos142.r 4 M)

/-- Super-polylogarithmic 4-AP-free density bound on the triply-exponential checkpoints `2^(2^(2^j))`. -/
def H2 : Prop :=
  ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ j : ℕ in Filter.atTop,
      (Erdos142.r 4 (2 ^ (2 ^ (2 ^ j))) : ℝ) ≤
        C * ((2 ^ (2 ^ (2 ^ j)) : ℕ) : ℝ) * Real.exp (-c * ((2 : ℝ) ^ j) ^ A)

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  exact h

lemma triply_exp_bracket {q J₀ : ℕ} (hq : 2 ^ (2 ^ (2 ^ J₀)) ≤ q) :
    let j := Nat.log 2 (Nat.log 2 (Nat.log 2 q))
    J₀ ≤ j ∧ 2 ^ (2 ^ (2 ^ j)) ≤ q ∧ q < 2 ^ (2 ^ (2 ^ (j + 1))) := by
  intro j
  have h1 : 1 < 2 := by decide
  have hq_pos : 0 < q := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hq
  have ha_ge : 2 ^ (2 ^ J₀) ≤ Nat.log 2 q := by
    have h := Nat.log_mono_right hq (b := 2)
    rwa [Nat.log_pow h1] at h
  have ha_pos : 0 < Nat.log 2 q := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) ha_ge
  have hb_ge : 2 ^ J₀ ≤ Nat.log 2 (Nat.log 2 q) := by
    have h := Nat.log_mono_right ha_ge (b := 2)
    rwa [Nat.log_pow h1] at h
  have hb_pos : 0 < Nat.log 2 (Nat.log 2 q) := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hb_ge
  have hj_ge : J₀ ≤ j := by
    have h := Nat.log_mono_right hb_ge (b := 2)
    rwa [Nat.log_pow h1] at h
  have h2j_le_b : 2 ^ j ≤ Nat.log 2 (Nat.log 2 q) := Nat.pow_log_le_self 2 hb_pos.ne'
  have hb_lt_2j1 : Nat.log 2 (Nat.log 2 q) < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self h1 _
  have h2b_le_a : 2 ^ (Nat.log 2 (Nat.log 2 q)) ≤ Nat.log 2 q := Nat.pow_log_le_self 2 ha_pos.ne'
  have ha_lt_2b1 : Nat.log 2 q < 2 ^ (Nat.log 2 (Nat.log 2 q) + 1) := Nat.lt_pow_succ_log_self h1 _
  have h2a_le_q : 2 ^ (Nat.log 2 q) ≤ q := Nat.pow_log_le_self 2 hq_pos.ne'
  have hq_lt_2a1 : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self h1 _
  have hlo : 2 ^ (2 ^ (2 ^ j)) ≤ q := by
    have h1' : 2 ^ (2 ^ j) ≤ 2 ^ (Nat.log 2 (Nat.log 2 q)) := Nat.pow_le_pow_right (by decide) h2j_le_b
    have h2' : 2 ^ (2 ^ j) ≤ Nat.log 2 q := h1'.trans h2b_le_a
    exact (Nat.pow_le_pow_right (by decide) h2').trans h2a_le_q
  have hhi : q < 2 ^ (2 ^ (2 ^ (j + 1))) := by
    have hb1 : Nat.log 2 (Nat.log 2 q) + 1 ≤ 2 ^ (j + 1) := hb_lt_2j1
    have ha1 : Nat.log 2 q + 1 ≤ 2 ^ (Nat.log 2 (Nat.log 2 q) + 1) := ha_lt_2b1
    have ha2 : Nat.log 2 q + 1 ≤ 2 ^ (2 ^ (j + 1)) :=
      ha1.trans (Nat.pow_le_pow_right (by decide) hb1)
    exact lt_of_lt_of_le hq_lt_2a1 (Nat.pow_le_pow_right (by decide) ha2)
  exact ⟨hj_ge, hlo, hhi⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨havg, _⟩ := h1
  obtain ⟨C, c, A, hC, hc, hA, hEv⟩ := h2
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hEv
  have hApos : 0 < A := by linarith
  let c' : ℝ := c / (2 * (2 : ℝ) ^ A)
  have hc' : 0 < c' := div_pos hc (by positivity)
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow_top : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ A) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hApos).comp hloglog_top
  refine ⟨A, c', hA, hc', ?_⟩
  let J₁ : ℕ := max J₀ 1
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (2 ^ (2 ^ J₁))),
    hpow_top.eventually (Filter.eventually_ge_atTop (Real.log (max C 1) / c')),
    hloglog_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with p hq hpow hllpos
  intro _hp E hEfree
  have hbr := triply_exp_bracket hq
  set j : ℕ := Nat.log 2 (Nat.log 2 (Nat.log 2 p))
  obtain ⟨hj_ge, hlo, hhi⟩ := hbr
  have hj_J₀ : J₀ ≤ j := (le_max_left J₀ 1).trans hj_ge
  set M : ℕ := 2 ^ (2 ^ (2 ^ j))
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ 2 (by decide)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have havgE : M * E.card ≤ p * Erdos142.r 4 M := havg p M hM_pos hlo E hEfree
  have havgR : (M : ℝ) * (E.card : ℝ) ≤ (p : ℝ) * (Erdos142.r 4 M : ℝ) := by
    exact_mod_cast havgE
  have hchk : (Erdos142.r 4 M : ℝ) ≤ C * (M : ℝ) * Real.exp (-c * ((2 : ℝ) ^ j) ^ A) := hJ₀ j hj_J₀
  have hE_le : (E.card : ℝ) ≤ (p : ℝ) * (C * Real.exp (-c * ((2 : ℝ) ^ j) ^ A)) := by
    have hmul : (M : ℝ) * (E.card : ℝ) ≤ (M : ℝ) * ((p : ℝ) * (C * Real.exp (-c * ((2 : ℝ) ^ j) ^ A))) := by
      calc (M : ℝ) * (E.card : ℝ)
          ≤ (p : ℝ) * (Erdos142.r 4 M : ℝ) := havgR
        _ ≤ (p : ℝ) * (C * (M : ℝ) * Real.exp (-c * ((2 : ℝ) ^ j) ^ A)) :=
            mul_le_mul_of_nonneg_left hchk (Nat.cast_nonneg _)
        _ = (M : ℝ) * ((p : ℝ) * (C * Real.exp (-c * ((2 : ℝ) ^ j) ^ A))) := by ring
    exact le_of_mul_le_mul_left hmul hM_posR
  have hq_posR : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hM_posR (by exact_mod_cast hlo)
  have hhiR : (p : ℝ) < (2 : ℝ) ^ (2 ^ (2 ^ (j + 1))) := by exact_mod_cast hhi
  have hlogq_lt : Real.log (p : ℝ) < ((2 ^ (2 ^ (j + 1)) : ℕ) : ℝ) := by
    have h1 := Real.log_lt_log hq_posR hhiR
    rw [Real.log_pow] at h1
    have h2 : ((2 ^ (2 ^ (j + 1)) : ℕ) : ℝ) * Real.log 2 < ((2 ^ (2 ^ (j + 1)) : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left log_two_lt_one (by positivity)
    linarith
  have hlogq_pos : 0 < Real.log (p : ℝ) := by
    have h1 : (1 : ℝ) < (p : ℝ) := by
      have : 2 ≤ M := by
        have h1j : 1 ≤ 2 ^ (2 ^ j) := Nat.one_le_pow _ 2 (by decide)
        exact (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by decide) h1j)
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this.trans hlo
      linarith
    exact Real.log_pos h1
  have hllq_lt : Real.log (Real.log (p : ℝ)) < 2 * (2 : ℝ) ^ j := by
    have h1 := Real.log_lt_log hlogq_pos hlogq_lt
    have hcast : ((2 ^ (2 ^ (j + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (j + 1)) := by norm_cast
    rw [hcast, Real.log_pow] at h1
    have h2 : ((2 ^ (j + 1) : ℕ) : ℝ) * Real.log 2 < ((2 ^ (j + 1) : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left log_two_lt_one (by positivity)
    have h3 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
      push_cast [pow_succ]
      ring
    linarith
  have hll_rpow_le : Real.log (Real.log (p : ℝ)) ^ A ≤ (2 : ℝ) ^ A * ((2 : ℝ) ^ j) ^ A := by
    have h1 : Real.log (Real.log (p : ℝ)) ^ A ≤ (2 * (2 : ℝ) ^ j) ^ A :=
      Real.rpow_le_rpow hllpos.le hllq_lt.le hApos.le
    rwa [Real.mul_rpow (by norm_num) (by positivity)] at h1
  have hc_ineq : 2 * c' * Real.log (Real.log (p : ℝ)) ^ A ≤ c * ((2 : ℝ) ^ j) ^ A := by
    have hmul := mul_le_mul_of_nonneg_left hll_rpow_le hc'.le
    have hid : 2 * c' * ((2 : ℝ) ^ A * ((2 : ℝ) ^ j) ^ A) = c * ((2 : ℝ) ^ j) ^ A := by
      dsimp only [c']
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) A)]
    linarith [mul_le_mul_of_nonneg_left hll_rpow_le (by positivity : 0 ≤ 2 * c')]
  have hC_absorb : Real.log (max C 1) ≤ c' * Real.log (Real.log (p : ℝ)) ^ A := by
    have h := (div_le_iff₀ hc').mp hpow
    linarith
  have hC_le_exp : C ≤ Real.exp (c' * Real.log (Real.log (p : ℝ)) ^ A) := by
    calc C ≤ max C 1 := le_max_left _ _
      _ = Real.exp (Real.log (max C 1)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
      _ ≤ Real.exp (c' * Real.log (Real.log (p : ℝ)) ^ A) := Real.exp_le_exp.mpr hC_absorb
  have hexp_comb : C * Real.exp (-c * ((2 : ℝ) ^ j) ^ A) ≤
      Real.exp (-c' * Real.log (Real.log (p : ℝ)) ^ A) := by
    calc C * Real.exp (-c * ((2 : ℝ) ^ j) ^ A)
        ≤ Real.exp (c' * Real.log (Real.log (p : ℝ)) ^ A) * Real.exp (-c * ((2 : ℝ) ^ j) ^ A) :=
          mul_le_mul_of_nonneg_right hC_le_exp (Real.exp_nonneg _)
      _ = Real.exp (c' * Real.log (Real.log (p : ℝ)) ^ A + (-c * ((2 : ℝ) ^ j) ^ A)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-c' * Real.log (Real.log (p : ℝ)) ^ A) :=
          Real.exp_le_exp.mpr (by linarith)
  exact hE_le.trans (mul_le_mul_of_nonneg_left hexp_comb (Nat.cast_nonneg _))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1_H2_R1
