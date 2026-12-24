import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H1_R1
import Mathlib

-- Step ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H1.R1
-- Proof: ε = 1/2; σ(m)/m ≤ H_m and 8 H_m² ≤ 9 m give 8 σ(m)² ≤ 9 m³, i.e. σ(m)/m^{3/2} ≤ 3/2^{3/2}.

open scoped ArithmeticFunction.sigma

namespace CAX

lemma rpow32_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1:ℝ) + 1/2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma harm (m : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ Finset.range m, (1:ℝ) / (i + 1)) ≤ ((m:ℝ) + 1) / 2 ∧
    8 * (∑ i ∈ Finset.range m, (1:ℝ) / (i + 1)) ^ 2 ≤ 9 * m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ m hm ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    set H := ∑ i ∈ Finset.range m, (1:ℝ) / (i + 1)
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hpos : (0:ℝ) < (m:ℝ) + 1 := by linarith
    have hinv : (1:ℝ) / ((m:ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have hinv0 : (0:ℝ) ≤ (1:ℝ) / ((m:ℝ) + 1) := by positivity
    have hH0 : 0 ≤ H := Finset.sum_nonneg (fun i _ => by positivity)
    have key : H * (1 / ((m:ℝ) + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hpos]; linarith
    push_cast
    constructor
    · linarith
    · nlinarith

lemma sigma_le (m : ℕ) (hm : 1 ≤ m) :
    (σ 1 m : ℝ) ≤ m * ∑ i ∈ Finset.range m, (1:ℝ) / (i + 1) := by
  rw [ArithmeticFunction.sigma_one_apply]
  push_cast
  rw [← Nat.sum_div_divisors m (fun d => (d:ℝ))]
  have : ∀ d ∈ m.divisors, (((m / d : ℕ)) : ℝ) = m * (1 / (d:ℝ)) := by
    intro d hd
    have hdm := Nat.dvd_of_mem_divisors hd
    have hd0 : (d:ℝ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors hd; positivity
    rw [Nat.cast_div hdm hd0]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  calc ∑ d ∈ m.divisors, (1 / (d:ℝ)) ≤ ∑ d ∈ Finset.Icc 1 m, (1 / (d:ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range m, (1:ℝ) / (i + 1) := by
        clear this hsub hm
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
          push_cast; ring

lemma main_ineq (m : ℕ) (hm : 2 ≤ m) : 8 * (σ 1 m : ℝ) ^ 2 ≤ 9 * (m:ℝ) ^ 3 := by
  have h1 := sigma_le m (by omega)
  have h2 := (harm m hm).2
  have hs0 : (0:ℝ) ≤ σ 1 m := by positivity
  set H := ∑ i ∈ Finset.range m, (1:ℝ) / (i + 1)
  have hm0 : (0:ℝ) ≤ m := by positivity
  have : (σ 1 m : ℝ) ^ 2 ≤ (m * H) ^ 2 := pow_le_pow_left₀ hs0 h1 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (m:ℝ))]

end CAX

theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have h2p : (0:ℝ) < (2:ℝ) ^ ((1:ℝ) + 1/2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2sq := CAX.rpow32_sq 2 (by norm_num)
  refine ⟨by norm_num, 1/2, by norm_num, ?_, ?_⟩
  · intro m hm1 hm2
    have hm : m = 1 := by omega
    subst hm
    rw [show σ 1 2 = 3 by decide, show σ 1 1 = 1 by decide]
    push_cast
    rw [Real.one_rpow, div_one, lt_div_iff₀ h2p, one_mul]
    have : ((2:ℝ) ^ ((1:ℝ) + 1/2)) ^ 2 < (3:ℝ) ^ 2 := by rw [h2sq]; norm_num
    exact (pow_lt_pow_iff_left₀ h2p.le (by norm_num) (by norm_num)).mp this
  · intro m hm
    rw [show σ 1 2 = 3 by decide]
    push_cast
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmp : (0:ℝ) < (m:ℝ) ^ ((1:ℝ) + 1/2) := Real.rpow_pos_of_pos hm0 _
    rw [div_le_div_iff₀ hmp h2p]
    have hmsq := CAX.rpow32_sq m hm0.le
    have key := CAX.main_ineq m (by omega)
    have hs0 : (0:ℝ) ≤ σ 1 m := by positivity
    have : ((σ 1 m : ℝ) * (2:ℝ) ^ ((1:ℝ) + 1/2)) ^ 2 ≤ (3 * (m:ℝ) ^ ((1:ℝ) + 1/2)) ^ 2 := by
      rw [mul_pow, mul_pow, h2sq, hmsq]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
