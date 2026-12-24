import OMAStatements.S_mo_470851
import Mathlib

open Real Filter OMA.S_mo_470851
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_470851.main := by
  have part1 : ∀ p : ℝ, 1 < p →
      Summable (sawinInner p) ∧
      (∑' m : ℕ, sawinInner p m) = sawinPrimeTerm p ∧
      sawinPrimeTerm p = Real.log ((1 - p ^ (-2 : ℤ)) ^ (p - 1) / (1 - p⁻¹)) := by
    intro p hp
    have hp0 : p ≠ 0 := by positivity
    have h1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    have h0 : 0 < p⁻¹ := by positivity
    have e2 : p ^ (-2 : ℤ) = (p⁻¹)^2 := by
      rw [zpow_neg, inv_pow]; norm_cast
    have h2 : (p⁻¹)^2 < 1 := by nlinarith
    have a := Real.hasSum_pow_div_log_of_abs_lt_one (x := p⁻¹) (by rw [abs_of_pos h0]; exact h1)
    have b := Real.hasSum_pow_div_log_of_abs_lt_one (x := (p⁻¹)^2) (by rw [abs_of_nonneg (sq_nonneg _)]; exact h2)
    have c := (a.add b).sub (b.mul_left p)
    have hf : HasSum (sawinInner p) (sawinPrimeTerm p) := by
      have hv : sawinPrimeTerm p = -log (1 - p⁻¹) + -log (1 - p⁻¹ ^ 2) - p * -log (1 - p⁻¹ ^ 2) := by
        unfold sawinPrimeTerm; rw [e2]; ring
      rw [hv]
      refine c.congr_fun fun m => ?_
      unfold sawinInner
      have e3 : p ^ (-(m + 1 : ℤ)) = (p⁻¹)^(m+1) := by
        rw [zpow_neg, inv_pow]; norm_cast
      have e4 : p ^ (1 - (m + 1 : ℤ)) = p * (p⁻¹)^(m+1) := by
        rw [sub_eq_add_neg, zpow_add₀ hp0, zpow_one, e3]
      have e5 : ((p⁻¹)^2)^(m+1) = (p⁻¹)^(m+1) * (p⁻¹)^(m+1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [e3, e4, e5]
      have : p^(m+1) ≠ 0 := pow_ne_zero _ hp0
      have : ((m:ℝ)+1) ≠ 0 := by positivity
      push_cast
      rw [inv_pow]
      field_simp
    refine ⟨hf.summable, hf.tsum_eq, ?_⟩
    have hb : 0 < 1 - p ^ (-2 : ℤ) := by rw [e2]; linarith
    have hc : 0 < 1 - p⁻¹ := by linarith
    rw [Real.log_div (Real.rpow_pos_of_pos hb _).ne' hc.ne', Real.log_rpow hb]
    unfold sawinPrimeTerm; ring
  have part2 : ∀ p : ℕ, 2 ≤ p →
      0 < sawinPrimeTerm (p : ℝ) ∧
      sawinPrimeTerm (p : ℝ) ≤ 3 / (p : ℝ) ^ 2 := by
    intro p hp
    have hP : (2:ℝ) ≤ p := by exact_mod_cast hp
    set P : ℝ := (p:ℝ) with hPd
    have hp0 : P ≠ 0 := by positivity
    have h0 : 0 < P⁻¹ := by positivity
    have h1 : P⁻¹ ≤ 1/2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hP
    have e2 : P ^ (-2 : ℤ) = (P⁻¹)^2 := by
      rw [zpow_neg, inv_pow]; norm_cast
    have h2 : (P⁻¹)^2 ≤ 1/4 := by nlinarith
    have hb : 0 < 1 - (P⁻¹)^2 := by linarith
    have hc : 0 < 1 - P⁻¹ := by linarith
    unfold sawinPrimeTerm
    rw [e2]
    constructor
    · have B := one_add_mul_le_pow (a := -(P⁻¹)^2) (by linarith) (p-1)
      have hn : ((p-1 : ℕ) : ℝ) = P - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hn, ← sub_eq_add_neg] at B
      have hq : (P - 1) * (P⁻¹)^2 = P⁻¹ - (P⁻¹)^2 := by field_simp
      have h3 : 1 - P⁻¹ < (1 - (P⁻¹)^2)^(p-1) := by
        have : 0 < (P⁻¹)^2 := by positivity
        nlinarith
      have := Real.log_lt_log hc h3
      rw [Real.log_pow, hn] at this
      linarith
    · have l1 := Real.log_le_sub_one_of_pos hb
      have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 hc)
      rw [Real.log_inv] at l2
      have l3 : (1 - P⁻¹)⁻¹ - 1 ≤ P⁻¹ + 2 * (P⁻¹)^2 := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hc]
        nlinarith [mul_nonneg (sq_nonneg P⁻¹) (by linarith : 0 ≤ 1 - 2 * P⁻¹)]
      have l4 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ P - 1)
      have hq : (P - 1) * (1 - (P⁻¹)^2 - 1) = -P⁻¹ + (P⁻¹)^2 := by field_simp; ring
      have : 3 / P^2 = 3 * (P⁻¹)^2 := by rw [inv_pow]; ring
      linarith
  have hnn : ∀ n, 0 ≤ sawinAtNat n := by
    intro n
    unfold sawinAtNat
    split_ifs with h
    · exact (part2 n h.two_le).1.le
    · exact le_rfl
  have hs : Summable sawinAtNat := by
    have h3 : Summable (fun n : ℕ => 3 * (1 / (n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left 3
    refine Summable.of_nonneg_of_le hnn (fun n => ?_) h3
    rw [mul_one_div]
    unfold sawinAtNat
    split_ifs with h
    · exact (part2 n h.two_le).2
    · positivity
  refine ⟨part1, part2, ⟨hs, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine hs.tsum_pos hnn 2 ?_
    unfold sawinAtNat
    rw [if_pos Nat.prime_two]
    exact (part2 2 le_rfl).1
  · rw [(part1 2 (by norm_num)).2.2]
    have : (2:ℝ) - 1 = 1 := by norm_num
    rw [this, Real.rpow_one]
    congr 1
    norm_num [zpow_neg]
  · rw [(part1 3 (by norm_num)).2.2]
    have : (3:ℝ) - 1 = ((2:ℕ):ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
    congr 1
    norm_num [zpow_neg]
  · intro x hx c
    have key : ∀ k : ℕ, (∏ i : Fin k, x k i) ^ ((k : ℝ)⁻¹) = Real.exp ((k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (x k i)) := by
      intro k
      have hpos : 0 < ∏ i : Fin k, x k i := Finset.prod_pos fun i _ => hx k i
      rw [Real.rpow_def_of_pos hpos, Real.log_prod (fun i _ => (hx k i).ne'), mul_comm]
    simp only [key]
    constructor
    · intro h
      exact (Real.continuous_exp.tendsto c).comp h
    · intro h
      have := h.log (Real.exp_pos c).ne'
      simpa only [Real.log_exp] using this
  · intro p α β _ hab hq
    have hA : 1 - (α ^ 2 + β ^ 2) * p⁻¹ + (p⁻¹) ^ 2 = (1 - α ^ 2 * p⁻¹) * (1 - β ^ 2 * p⁻¹) := by
      have : α^2 * β^2 = 1 := by rw [← mul_pow, hab, one_pow]
      linear_combination (-(p⁻¹)^2) * this
    have hB : 1 - (p⁻¹)^2 = (1 + p⁻¹) * (1 - p⁻¹) := by ring
    have hC : (1 - α ^ 2 * p⁻¹) * (1 - p⁻¹) * (1 - β ^ 2 * p⁻¹) = ((1 - α ^ 2 * p⁻¹) * (1 - β ^ 2 * p⁻¹)) * (1 - p⁻¹) := by ring
    rw [hA, hB, hC, mul_div_mul_right _ _ hq]
