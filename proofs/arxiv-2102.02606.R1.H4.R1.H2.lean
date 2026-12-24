import OMAReductions.R_arxiv_2102_02606_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2102_02606 Finset Filter
open scoped ENNReal Topology

private theorem subpower (q : ℝ) (hq : 0 < q) (hl : q ≤ 1) (W : ℕ → ℝ)
    (N : ℕ) (hw : ∀ i < N, 0 ≤ W i) :
    (∑ i ∈ range N, W i) ^ q ≤ ∑ i ∈ range N, (W i)^q := by
  induction N with
  | zero => simp [Real.zero_rpow hq.ne']
  | succ n ih =>
    have hp : ∀ i < n, 0 ≤ W i := fun i hi => hw i (by omega)
    rw [sum_range_succ,sum_range_succ]
    exact (Real.rpow_add_le_add_rpow (sum_nonneg fun i hi => hp i (mem_range.mp hi))
      (hw n (by omega)) hq.le hl).trans (add_le_add (ih hp) le_rfl)

private theorem convertPower {x q a b N : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (hn : 1 ≤ N)
    (he : x ^ q ≤ N ^ a) (hab : a/q ≤ b) : x ≤ N ^ b := by
  have hn0 := zero_le_one.trans hn
  calc
    _ = (x ^ q) ^ (1/q) := by
      rw [← Real.rpow_mul hx, mul_one_div_cancel hq.ne', Real.rpow_one]
    _ ≤ (N ^ a) ^ (1/q) := Real.rpow_le_rpow (by positivity) he (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul hn0, ← div_eq_mul_one_div]
      exact Real.rpow_le_rpow_of_exponent_le hn hab

private theorem powerSum {q a b : ℝ} (hq : 0 < q) (N : ℕ) (hn : 1 ≤ (N:ℝ))
    (W : ℕ → ℝ) (hw : ∀ i < N, 0 ≤ W i)
    (he : (∑ i ∈ range N, (W i)^q) ≤ (N:ℝ)^a)
    (hab : a / q ≤ b) (ha : a ≤ b) (hb : 1 ≤ b) :
    (∑ i ∈ range N, W i) ≤ 2 * (N:ℝ)^b := by
  have pp := sum_nonneg (s := range N) fun i hi => hw i (mem_range.mp hi)
  rcases le_total q 1 with h|h
  · have := convertPower pp hq hn ((subpower q hq h W N hw).trans he) hab
    linarith
  have one : ∀ i < N, W i ≤ 1 + (W i)^q := by
    intro i hi
    have hh := hw i hi
    rcases le_total (W i) 1 with h1|h1
    · exact h1.trans (le_add_of_nonneg_right (by positivity))
    have hr := Real.rpow_le_rpow_of_exponent_le h1 h
    rw [Real.rpow_one] at hr
    linarith
  have hc := sum_le_sum (s := range N) fun i hi => one i (mem_range.mp hi)
  rw [sum_add_distrib] at hc
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hc
  have h1 := Real.rpow_le_rpow_of_exponent_le hn hb
  rw [Real.rpow_one] at h1
  linarith [Real.rpow_le_rpow_of_exponent_le hn ha]

theorem OMA.solution : OMA.R_arxiv_2102_02606_R1_H4_R1.H2 := by
  intro q hq k β hk hb ε he
  let δ := min (1/2:ℝ) (min (ε/8) (ε*q/8))
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hd2 : δ ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ / q ≤ ε/8 := (div_le_iff₀ hq).mpr (by
    have hh : δ ≤ ε*q/8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith)
  refine ⟨δ,hd,hd1,?_⟩
  let a := max 1 (max (1 / q) (β + 1 / (2 * q)))
  have ha : 1 ≤ a := le_max_left _ _
  have hap : 1 / q ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hag : β + 1 / (2*q) ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have hs : (1 + δ) / q ≤ a + ε/2 := by rw [add_div]; linarith
  have hh : (1 + δ) / (2*q) ≤ 1 / (2*q) + ε/8 := by
    rw [add_div, show δ/(2*q) = (δ/q)/2 by ring]
    linarith
  have hx := ((tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_gt_atTop 24)
  filter_upwards [hk,hb.eventually (gt_mem_nhds (show β < β+ε/8 by linarith)),
    eventually_gt_atTop 1,hx] with N hn hb' hN hx' K g W t hK hg hw hgq hwq ht hu
  have hn1 : 1 < (N:ℝ) := by exact_mod_cast hN
  have hln := Real.log_pos hn1
  have hkn : 0 < (k N:ℝ) := by exact_mod_cast hn.1
  have hk' : (k N:ℝ) ≤ (N:ℝ)^(β+ε/8) := by
    rw [← Real.log_le_log_iff hkn (by positivity), Real.log_rpow (by positivity)]
    exact ((div_lt_iff₀ hln).mp hb').le
  have huW := powerSum hq N hn1.le W hw hwq hs (by linarith) (by linarith)
  have hug := convertPower hg (show 0 < 2*q by positivity) hn1.le hgq hh
  have hkg : K * g ≤ (N:ℝ)^(a+ε/2) := by
    calc
      _ ≤ ((N:ℝ)^(β+ε/8) * (N:ℝ)^δ) * (N:ℝ)^(1/(2*q)+ε/8) :=
        mul_le_mul (hK.trans (mul_le_mul_of_nonneg_right hk' (by positivity)))
          hug hg (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
  change 24 < (N:ℝ)^(ε/2) at hx'
  change Real.log t / Real.log N < a+ε
  rw [div_lt_iff₀ hln, ← Real.log_rpow (by positivity),
    Real.log_lt_log_iff ht (by positivity)]
  calc
    t ≤ 24 * (N:ℝ)^(a+ε/2) := by linarith
    _ < (N:ℝ)^(ε/2) * (N:ℝ)^(a+ε/2) :=
      mul_lt_mul_of_pos_right hx' (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; ring_nf
