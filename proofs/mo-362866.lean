import OMAStatements.S_mo_362866
import Mathlib

namespace P362866
open OMA.S_mo_362866 Real Filter

theorem moment_eq (q : ℝ) (n : ℕ) :
    moment q n = ∑ j ∈ Finset.range n, ((j:ℝ) + 1) ^ q := by
  unfold moment
  rw [Finset.range_eq_Ico]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast; rfl

theorem moment_ge_one (q : ℝ) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ moment q n := by
  rw [moment_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  have : 0 ≤ ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) + 1) ^ q :=
    Finset.sum_nonneg (fun j _ => by positivity)
  linarith

theorem moment_le (q : ℝ) (hq : -1 < q) (hq0 : q < 0) (n : ℕ) (hn : 1 ≤ n) :
    moment q n ≤ 1 + (n:ℝ) ^ (q + 1) / (q + 1) := by
  rw [moment_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  have hanti : AntitoneOn (fun x : ℝ => x ^ q) (Set.Icc 1 (1 + (m:ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy hq0.le
  have h := hanti.sum_le_integral
  have hint : ∫ x in (1:ℝ)..1 + (m:ℝ), x ^ q = ((1 + (m:ℝ)) ^ (q + 1) - 1 ^ (q + 1)) / (q + 1) :=
    integral_rpow (Or.inl hq)
  rw [hint] at h
  have hs : ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) + 1) ^ q =
      ∑ i ∈ Finset.range m, (1 + ((i + 1 : ℕ) : ℝ)) ^ q := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [add_comm]
  rw [hs]
  have hq1 : 0 < q + 1 := by linarith
  have e : ((m + 1 : ℕ) : ℝ) = 1 + (m:ℝ) := by push_cast; ring
  rw [e]
  have : ((1 + (m:ℝ)) ^ (q + 1) - 1 ^ (q + 1)) / (q + 1) ≤ (1 + (m:ℝ)) ^ (q + 1) / (q + 1) := by
    apply div_le_div_of_nonneg_right _ hq1.le
    rw [Real.one_rpow]; linarith
  linarith

end P362866

open OMA.S_mo_362866 P362866 Real Filter in
theorem OMA.solution : type_of% @OMA.S_mo_362866.main := by
  intro q hq hq0
  have hq1 : 0 < q + 1 := by linarith
  set c : ℝ := (q + 1) / 2 with hc_def
  have hc : 0 < c := by positivity
  have hδ : 0 < -q := by linarith
  have e1 : ∀ᶠ n : ℕ in atTop, 2 * Real.log n < c * (n:ℝ) ^ (-q) := by
    have hb := (isLittleO_log_rpow_atTop hδ).bound (show 0 < c / 4 by positivity)
    have hb' := tendsto_natCast_atTop_atTop.eventually hb
    filter_upwards [hb', eventually_ge_atTop 1] with n hn h1
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
    have hpos : 0 < (n:ℝ) ^ (-q) := Real.rpow_pos_of_pos (by linarith) _
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpos.le] at hn
    nlinarith
  have e2 : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ c * (n:ℝ) ^ (-q) := by
    have ht : Tendsto (fun x : ℝ => c * x ^ (-q)) atTop atTop :=
      (tendsto_rpow_atTop hδ).const_mul_atTop hc
    exact tendsto_natCast_atTop_atTop.eventually (ht.eventually_ge_atTop (Real.exp 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨max N 2, by omega, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  have hMq1 := moment_ge_one (q - 1) n hn1
  have hMq := moment_ge_one q n hn1
  have hMqle := moment_le q hq hq0 n hn1
  have hpow1 : 1 ≤ (n:ℝ) ^ (q + 1) := Real.one_le_rpow hnr hq1.le
  have hdiv : (n:ℝ) ^ (q + 1) ≤ (n:ℝ) ^ (q + 1) / (q + 1) := by
    rw [le_div_iff₀ hq1]; nlinarith
  have hMqle2 : moment q n ≤ 2 * (n:ℝ) ^ (q + 1) / (q + 1) := by
    have : 1 + (n:ℝ) ^ (q + 1) / (q + 1) ≤ 2 * (n:ℝ) ^ (q + 1) / (q + 1) := by
      rw [mul_div_assoc]; linarith
    linarith
  set X := (n:ℝ) / lehmer q n with hX
  have hXeq : X = (n:ℝ) * moment (q - 1) n / moment q n := by
    rw [hX, lehmer, div_div_eq_mul_div]
  have hnpow : (n:ℝ) / (n:ℝ) ^ (q + 1) = (n:ℝ) ^ (-q) := by
    rw [show -q = 1 - (q + 1) by ring, Real.rpow_sub hn0, Real.rpow_one]
  have hMqpos : 0 < moment q n := by linarith
  have hX1 : (n:ℝ) / moment q n ≤ X := by
    rw [hXeq]
    apply div_le_div_of_nonneg_right _ hMqpos.le
    exact le_mul_of_one_le_right hn0.le hMq1
  have hp : 0 < (n:ℝ) ^ (q + 1) := by positivity
  have hX2 : c * (n:ℝ) ^ (-q) ≤ (n:ℝ) / moment q n := by
    rw [← hnpow, le_div_iff₀ hMqpos]
    calc c * ((n:ℝ) / (n:ℝ) ^ (q + 1)) * moment q n
        ≤ c * ((n:ℝ) / (n:ℝ) ^ (q + 1)) * (2 * (n:ℝ) ^ (q + 1) / (q + 1)) := by
          apply mul_le_mul_of_nonneg_left hMqle2 (by positivity)
      _ = n := by rw [hc_def]; field_simp
  have hXge : c * (n:ℝ) ^ (-q) ≤ X := le_trans hX2 hX1
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hXge
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]; linarith
  have hσ : (∑ d ∈ n.divisors, (d:ℝ)) ≤ (n:ℝ) ^ 2 := by
    calc (∑ d ∈ n.divisors, (d:ℝ)) ≤ ∑ d ∈ n.divisors, (n:ℝ) :=
          Finset.sum_le_sum (fun d hd => by exact_mod_cast Nat.divisor_le hd)
      _ = (n.divisors.card : ℝ) * n := by simp
      _ ≤ (n:ℝ) * n := by
          apply mul_le_mul_of_nonneg_right _ hn0.le
          exact_mod_cast Nat.card_divisors_le_self n
      _ = (n:ℝ) ^ 2 := by ring
  have hexp : (n:ℝ) ^ 2 < Real.exp (c * (n:ℝ) ^ (-q)) := by
    have e : Real.exp (2 * Real.log n) = (n:ℝ) ^ 2 := by
      rw [show (2:ℝ) * Real.log n = ((2:ℕ):ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
        Real.exp_log hn0]
    rw [← e]
    exact Real.exp_lt_exp.2 h1
  have hexpX : Real.exp (c * (n:ℝ) ^ (-q)) ≤ Real.exp X := Real.exp_le_exp.2 hXge
  have hfin : Real.exp X ≤ Real.exp X * Real.log X := by
    have := Real.exp_pos X
    nlinarith
  linarith
