import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R4

/-
# Proof of Hypothesis 4 of Erdős Problem 542 (asymptotic `1 + o(1)` form)

Constructs an explicit monotone decaying tail-drive envelope `Z : ℕ → ℝ` and verifies the
headroom budget (Condition A) and rough-window excess inequalities (Condition B) via
explicit Chebyshev/Buchstab/Mertens bounds combined with a pure-kernel arithmetic certificate.
-/

open Finset Filter
open scoped Classical BigOperators

namespace Erdos542H4

/- ### Section 1: Elementary Real Numeric Bounds -/

noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

noncomputable def mD (x : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))

def mTier (X E : ℝ) : Prop :=
  (∀ y x : ℝ, X ≤ y → y ≤ x →
    |Real.log ((mD x * Real.log x) / (mD y * Real.log y))| ≤ E / Real.log y) ∧
  (∀ y : ℝ, X ≤ y →
    |Real.log (mD y * Real.log y) + Real.eulerMascheroniConstant| ≤ E / Real.log y)

noncomputable def winU (P : ℕ) (x : ℝ) : ℝ :=
  ∑ u ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ P ≤ u.minFac ∧ x < 4 * (u : ℝ)), 1 / (u : ℝ)

noncomputable def Qp (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x < 4 * (p : ℝ)), 1 / (p : ℝ)

noncomputable def R1 : ℝ := Real.log (125000000 : ℝ)

noncomputable def tP (ℓ : ℕ) : ℕ :=
  ⌈Real.exp (R1 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊

noncomputable def tL (b : ℕ) : ℕ :=
  ((Finset.Icc 1 (b / 2)).filter (fun ℓ ↦ tP ℓ ≤ b / 2)).sup id

lemma log4_bounds : (138629 / 100000 : ℝ) < Real.log 4 ∧ Real.log 4 < (138630 / 100000 : ℝ) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  rw [h4]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma exp_lb_of_sum {x q : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hq : q ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) : q ≤ Real.exp x :=
  hq.trans (Real.sum_le_exp_of_nonneg hx n)

lemma exp_ub_of_bound {x q : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 0 < n)
    (hq : (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) +
      x ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) ≤ q) : Real.exp x ≤ q :=
  (Real.exp_bound' hx0 hx1 hn).trans hq

lemma exp_one_hundredth_bounds :
    (101005016 / 100000000 : ℝ) ≤ Real.exp (1 / 100) ∧
    Real.exp (1 / 100) ≤ (101005017 / 100000000 : ℝ) := by
  constructor
  · apply exp_lb_of_sum (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply exp_ub_of_bound (n := 5) (by norm_num) (by norm_num) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_pow_ub {x y : ℝ} {k : ℕ} (hk : 0 < k)
    (hstep : Real.exp (x / (k : ℝ)) ≤ y) : Real.exp x ≤ y ^ k := by
  have hx : Real.exp x = (Real.exp (x / (k : ℝ))) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hx]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hstep k

lemma exp_pow_lb {x y : ℝ} {k : ℕ} (hk : 0 < k) (h0 : 0 ≤ y)
    (hstep : y ≤ Real.exp (x / (k : ℝ))) : y ^ k ≤ Real.exp x := by
  have hx : Real.exp x = (Real.exp (x / (k : ℝ))) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hx]
  exact pow_le_pow_left₀ h0 hstep k

lemma R1_bounds : (186438 / 10000 : ℝ) < R1 ∧ R1 < (186439 / 10000 : ℝ) := by
  unfold R1
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp ((186438 / 10000 : ℝ) / 32) ≤ (17907222 / 10000000 : ℝ) := by
      apply exp_ub_of_bound (n := 11) (by norm_num) (by norm_num) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc Real.exp (186438 / 10000 : ℝ)
        ≤ (17907222 / 10000000 : ℝ) ^ 32 := exp_pow_ub (k := 32) (by decide) h1
      _ < 125000000 := by norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (1790727 / 1000000 : ℝ) ≤ Real.exp ((186439 / 10000 : ℝ) / 32) := by
      apply exp_lb_of_sum (n := 11) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc (125000000 : ℝ)
        < (1790727 / 1000000 : ℝ) ^ 32 := by norm_num
      _ ≤ Real.exp (186439 / 10000 : ℝ) := exp_pow_lb (k := 32) (by decide) (by norm_num) h1

lemma log_1e14_lt : Real.log ((10 : ℝ) ^ 14) < (3224 / 100 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have h1 : (165491 / 100000 : ℝ) ≤ Real.exp ((3224 / 100 : ℝ) / 64) := by
    apply exp_lb_of_sum (n := 10) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc ((10 : ℝ) ^ 14) < (165491 / 100000 : ℝ) ^ 64 := by norm_num
    _ ≤ Real.exp (3224 / 100 : ℝ) := exp_pow_lb (k := 64) (by decide) (by norm_num) h1

lemma log_4e14_lt : Real.log (4 * (10 : ℝ) ^ 14) < (3363 / 100 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have h1 : (169125 / 100000 : ℝ) ≤ Real.exp ((3363 / 100 : ℝ) / 64) := by
    apply exp_lb_of_sum (n := 10) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc (4 * (10 : ℝ) ^ 14) < (169125 / 100000 : ℝ) ^ 64 := by norm_num
    _ ≤ Real.exp (3363 / 100 : ℝ) := exp_pow_lb (k := 64) (by decide) (by norm_num) h1

lemma log_4e15_lt : Real.log (4 * (10 : ℝ) ^ 15) < (3593 / 100 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have h1 : (175313 / 100000 : ℝ) ≤ Real.exp ((3593 / 100 : ℝ) / 64) := by
    apply exp_lb_of_sum (n := 10) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc (4 * (10 : ℝ) ^ 15) < (175313 / 100000 : ℝ) ^ 64 := by norm_num
    _ ≤ Real.exp (3593 / 100 : ℝ) := exp_pow_lb (k := 64) (by decide) (by norm_num) h1

lemma two_mul_lt_log_div {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u < Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) u, HasDerivAt f (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1.ne'
      simpa using this
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub 1).log h2.ne'
      simpa [neg_div] using this
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hsub := (hd1.sub hd2).sub hd3
    refine hsub.congr_deriv ?_
    have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1.ne', h2.ne', h12]
    ring
  have hcont : ContinuousOn f (Set.Icc 0 u) := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    exact (((continuousAt_const.add continuousAt_id).log h1).sub
      ((continuousAt_const.sub continuousAt_id).log h2)).sub
      (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have ht0 : 0 < t := ht.1
    have hnum : 0 < 2 * t ^ 2 := by positivity
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact div_pos hnum hden
  have hlt : f 0 < f u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : f u = Real.log ((1 + u) / (1 - u)) - 2 * u := by
    simp only [f]
    rw [Real.log_div (by linarith) (by linarith)]
  linarith

lemma eulerMascheroni_lt : Real.eulerMascheroniConstant < (57728 / 100000 : ℝ) := by
  let g : ℕ → ℝ := fun n ↦ (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)
  have hdec : ∀ n : ℕ, 1 ≤ n → g (n + 1) < g n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hu0 : (0 : ℝ) < 1 / (2 * (n : ℝ) + 2) := by positivity
    have hu1 : (1 : ℝ) / (2 * (n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hlog := two_mul_lt_log_div hu0 hu1
    have hrat : (1 + 1 / (2 * (n : ℝ) + 2)) / (1 - 1 / (2 * (n : ℝ) + 2)) =
        (((n + 1 : ℕ) : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) := by
      push_cast
      have h1 : (1 : ℝ) + 1 / (2 * (n : ℝ) + 2) = (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) := by
        field_simp; ring
      have h2 : (1 : ℝ) - 1 / (2 * (n : ℝ) + 2) = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
        field_simp; ring
      rw [h1, h2, div_div_div_cancel_right₀ (by positivity)]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hrat, Real.log_div (by positivity) (by positivity)] at hlog
    have h2u : 2 * (1 / (2 * (n : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
      field_simp
    rw [h2u] at hlog
    have hharm : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
      rw [harmonic_succ]
      push_cast
      ring
    simp only [g, hharm]
    linarith
  have hanti : ∀ n : ℕ, 26 ≤ n → g n ≤ g 26 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hdec k (by omega)).le.trans ih
  have htend : Tendsto g atTop (nhds Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have hdiff : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (2 * (n : ℝ)))) atTop (nhds (Real.log 1)) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (nhds 0) := by
          have := tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)
          refine this.congr fun n ↦ ?_
          ring
        have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (2 * (n : ℝ))) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add hinv
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
      rw [Real.log_one] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [← Real.log_div (by positivity) hn_pos.ne']
      congr 1
      field_simp
    have hsub := h1.sub hdiff
    simp only [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    simp only [g]
    ring
  have hle : Real.eulerMascheroniConstant ≤ g 26 :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨26, hanti⟩)
  have hH26 : (harmonic 26 : ℝ) ≤ (3854420 / 1000000 : ℝ) := by
    norm_num [harmonic_succ, harmonic_zero]
  have hlog53 : (3277144 / 1000000 : ℝ) < Real.log (53 / 2 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp ((3277144 / 1000000 : ℝ) / 8) ≤ (1506280 / 1000000 : ℝ) := by
      apply exp_ub_of_bound (n := 8) (by norm_num) (by norm_num) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc Real.exp (3277144 / 1000000 : ℝ)
        ≤ (1506280 / 1000000 : ℝ) ^ 8 := exp_pow_ub (k := 8) (by decide) h1
      _ < 53 / 2 := by norm_num
  have hg26 : g 26 = (harmonic 26 : ℝ) - Real.log (53 / 2 : ℝ) := by
    simp only [g]; norm_num
  linarith

lemma log_one_add_le_rat {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (2 + u) / (2 * (1 + u)) := by
  let f : ℝ → ℝ := fun t ↦ t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
    have hnum : HasDerivAt (fun s : ℝ ↦ s * (2 + s)) (2 + 2 * t) t := by
      have := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)
      exact this.congr_deriv (by simp only [id]; ring)
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s)) 2 t := by
      have := ((hasDerivAt_id t).const_add 1).const_mul 2
      exact this.congr_deriv (by ring)
    have hq := hnum.div hden (by linarith)
    have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1.ne'
      simpa using this
    refine (hq.sub hl).congr_deriv ?_
    field_simp [h1.ne']
    ring
  have hcont : ContinuousOn f (Set.Ici 0) := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    exact (((continuousAt_id.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (mul_ne_zero two_ne_zero h1)).sub
      ((continuousAt_const.add continuousAt_id).log h1)).continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t ht).deriv]
      positivity
  have hle : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [f, zero_mul, zero_div, add_zero, Real.log_one, sub_zero] at hle
  linarith

lemma log_div_sub_le {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.log (b / (b - a)) ≤ (a / b) * (1 + a / (2 * (b - a))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := ha.trans hab
  have hu : 0 ≤ a / (b - a) := (div_pos ha hba).le
  have h1 : 1 + a / (b - a) = b / (b - a) := by field_simp; ring
  have hle := log_one_add_le_rat hu
  rw [h1] at hle
  refine hle.trans_eq ?_
  field_simp [hba.ne', hb.ne']

lemma log_113_le : Real.log (113 / 100 : ℝ) ≤ (12222 / 100000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply exp_lb_of_sum (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_126_le : Real.log (126 / 100 : ℝ) ≤ (23112 / 100000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply exp_lb_of_sum (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_156_le : Real.log (156 / 100 : ℝ) ≤ (44469 / 100000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply exp_lb_of_sum (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_177_le : Real.log (177 / 100 : ℝ) ≤ (57099 / 100000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply exp_lb_of_sum (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_1775_le : Real.log (1775 / 1000 : ℝ) ≤ (57381 / 100000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  apply exp_lb_of_sum (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_tier0_le :
    Real.exp ((57728 / 100000 : ℝ) + (23 / 100 : ℝ) / (186438 / 10000 : ℝ)) ≤ (180330 / 100000 : ℝ) := by
  apply exp_ub_of_bound (n := 9) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_tier1_le :
    Real.exp ((57728 / 100000 : ℝ) + (19 / 100 : ℝ) / (375439 / 10000 : ℝ)) ≤ (179023 / 100000 : ℝ) := by
  apply exp_ub_of_bound (n := 9) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_tier2_le :
    Real.exp ((57728 / 100000 : ℝ) + (19 / 100 : ℝ) / (827242 / 10000 : ℝ)) ≤ (178529 / 100000 : ℝ) := by
  apply exp_ub_of_bound (n := 9) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_tier3_le :
    Real.exp ((57728 / 100000 : ℝ) + (19 / 100 : ℝ) / (2485170 / 10000 : ℝ)) ≤ (178255 / 100000 : ℝ) := by
  apply exp_ub_of_bound (n := 9) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_R1_div_100_ge : (6 / 5 : ℝ) ≤ Real.exp (R1 / 100) := by
  have h100 : (6 / 5 : ℝ) ^ 100 ≤ (125000000 : ℝ) := by norm_num
  have hR : (125000000 : ℝ) = Real.exp R1 := (Real.exp_log (by norm_num)).symm
  have hpow : Real.exp R1 = (Real.exp (R1 / 100)) ^ 100 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, hpow] at h100
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide : 100 ≠ 0)
  linarith

lemma sieve_tail_bound {k : ℕ} (hk : 180 ≤ k) :
    (1070 : ℝ) * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) *
      (Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹)) ≤
    (24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (k - 180) := by
  have hR1_lo : (186438 / 10000 : ℝ) < R1 := R1_bounds.1
  have hR1_pos : (0 : ℝ) < R1 := by linarith
  -- 1. exp(-(23/100)/R1) >= 9877/10000
  have he1 : (9877 / 10000 : ℝ) ≤ Real.exp (-(23 / 100 : ℝ) / R1) := by
    have hdiv : (23 / 100 : ℝ) / R1 ≤ (1234 / 100000 : ℝ) := by
      rw [div_le_iff₀ hR1_pos]; linarith
    have hub : Real.exp (1234 / 100000 : ℝ) ≤ (10000 / 9877 : ℝ) := by
      apply exp_ub_of_bound (n := 4) (by norm_num) (by norm_num) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hinv : (9877 / 10000 : ℝ) ≤ Real.exp (-(1234 / 100000 : ℝ)) := by
      rw [Real.exp_neg]
      have := inv_anti₀ (Real.exp_pos _) hub
      simpa using this
    exact hinv.trans (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
  -- 2. (1 + 1/(125e6 * R1))⁻¹ >= 999999999 / 1000000000
  have hs : (999999999 / 1000000000 : ℝ) ≤ (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ := by
    have hpos : (0 : ℝ) < 1 + 1 / ((125000000 : ℝ) * R1) := by positivity
    rw [le_inv_comm₀ (by norm_num) hpos]
    have h1 : 1 / ((125000000 : ℝ) * R1) ≤ 1 / 1000000000 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  -- 3. exp(k/100) >= 6049/1000 * (1 + (k - 180)/100)
  have hexp180 : (6049 / 1000 : ℝ) ≤ Real.exp (180 / 100 : ℝ) := by
    have hstep : (125232 / 100000 : ℝ) ≤ Real.exp ((180 / 100 : ℝ) / 8) := by
      apply exp_lb_of_sum (n := 7) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc (6049 / 1000 : ℝ) ≤ (125232 / 100000 : ℝ) ^ 8 := by norm_num
      _ ≤ Real.exp (180 / 100 : ℝ) := exp_pow_lb (k := 8) (by decide) (by norm_num) hstep
  have hexpk : (6049 / 1000 : ℝ) * (1 + ((k - 180 : ℕ) : ℝ) / 100) ≤ Real.exp ((k : ℝ) / 100) := by
    have hk_eq : (k : ℝ) / 100 = (180 / 100 : ℝ) + ((k - 180 : ℕ) : ℝ) / 100 := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [hk_eq, Real.exp_add]
    have hlin : 1 + ((k - 180 : ℕ) : ℝ) / 100 ≤ Real.exp (((k - 180 : ℕ) : ℝ) / 100) := by
      linarith [Real.add_one_le_exp (((k - 180 : ℕ) : ℝ) / 100)]
    have hlin_nn : (0 : ℝ) ≤ 1 + ((k - 180 : ℕ) : ℝ) / 100 := by
      have : (0 : ℝ) ≤ ((k - 180 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact mul_le_mul hexp180 hlin hlin_nn (Real.exp_pos _).le
  -- 4. Combine coefficient >= 1777/1000
  have hcoef : (1777 / 1000 : ℝ) ≤
      (9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ := by
    have hprod : (9 / 5 : ℝ) * (9877 / 10000 : ℝ) * (999999999 / 1000000000 : ℝ) ≤
        (9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ := by
      gcongr
    linarith
  have hexp_arg : (10749 / 1000 : ℝ) + (1074 / 10000 : ℝ) * ((k - 180 : ℕ) : ℝ) ≤
      (9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) *
        (Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹) := by
    have hrearr : (9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) *
        (Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹) =
        ((9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹) *
        Real.exp ((k : ℝ) / 100) := by ring
    rw [hrearr]
    have hnn : (0 : ℝ) ≤ ((k - 180 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hhexp_nn : (0 : ℝ) ≤ (6049 / 1000 : ℝ) * (1 + ((k - 180 : ℕ) : ℝ) / 100) := by linarith
    have hcoef_nn : (0 : ℝ) ≤ (9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) *
        (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ := by linarith
    have hm := mul_le_mul hcoef hexpk hhexp_nn hcoef_nn
    nlinarith
  have hmain : Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) *
        (Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹)) ≤
      Real.exp (-(10749 / 1000 : ℝ)) * (Real.exp (-(1074 / 10000 : ℝ))) ^ (k - 180) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  -- 5. exp(-10749/1000) <= (24/1000)/1070 and exp(-1074/10000) <= 9/10
  have hbase : Real.exp (-(10749 / 1000 : ℝ)) ≤ (24 / 1000 : ℝ) / 1070 := by
    have hstep : (19576 / 10000 : ℝ) ≤ Real.exp ((10749 / 1000 : ℝ) / 16) := by
      apply exp_lb_of_sum (n := 10) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hbig : (1070 / (24 / 1000 : ℝ)) ≤ Real.exp (10749 / 1000 : ℝ) := by
      calc (1070 / (24 / 1000 : ℝ)) ≤ (19576 / 10000 : ℝ) ^ 16 := by norm_num
        _ ≤ Real.exp (10749 / 1000 : ℝ) := exp_pow_lb (k := 16) (by decide) (by norm_num) hstep
    rw [Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1070 / (24 / 1000 : ℝ)) hbig
    simpa [inv_div] using this
  have hratio : Real.exp (-(1074 / 10000 : ℝ)) ≤ (9 / 10 : ℝ) := by
    have hbig : (10 / 9 : ℝ) ≤ Real.exp (1074 / 10000 : ℝ) := by
      apply exp_lb_of_sum (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 10 / 9) hbig
    simpa [inv_div] using this
  calc (1070 : ℝ) * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) *
          (Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹))
      ≤ (1070 : ℝ) * (Real.exp (-(10749 / 1000 : ℝ)) * (Real.exp (-(1074 / 10000 : ℝ))) ^ (k - 180)) := by
        gcongr
    _ ≤ (1070 : ℝ) * (((24 / 1000 : ℝ) / 1070) * (9 / 10 : ℝ) ^ (k - 180)) := by
        gcongr
    _ = (24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (k - 180) := by ring

/- ### Section 2: Finite Abel Summation, Chebyshev, Buchstab, and Mertens Propagation -/

lemma abel_sum_id (S f : ℕ → ℝ) {A B : ℕ} (hAB : A < B) :
    ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * f n =
      S B * f B - S A * f (A + 1) +
        ∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty]
    simp only [Nat.add_sub_cancel]
    ring
  | succ k hk ih =>
    have h1 : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h2 : Finset.Ico (A + 1) (k + 1) = insert k (Finset.Ico (A + 1) k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih, h2, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    ring

lemma psi_nat_eq (n : ℕ) : psi (n : ℝ) = ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m := by
  simp [psi]

lemma psi_sub_pred {n : ℕ} (hn : 1 ≤ n) :
    psi (n : ℝ) - psi ((n - 1 : ℕ) : ℝ) = ArithmeticFunction.vonMangoldt n := by
  rw [psi_nat_eq, psi_nat_eq]
  have h1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

lemma abel_chebyshev_le {A B : ℕ} {a b : ℝ} {f : ℕ → ℝ}
    (hA : 1 ≤ A) (hAB : A ≤ B) (hab : a ≤ b)
    (hf_nn : ∀ n, A < n → n ≤ B + 1 → 0 ≤ f n)
    (hf_anti : ∀ n, A < n → n < B → f (n + 1) ≤ f n)
    (hpsi : ∀ n : ℕ, A ≤ n → n ≤ B → a * (n : ℝ) ≤ psi (n : ℝ) ∧ psi (n : ℝ) ≤ b * (n : ℝ)) :
    ∑ n ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt n * f n ≤
      b * (∑ n ∈ Finset.Ioc A B, f n) + (b - a) * (A : ℝ) * f (A + 1) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, zero_add]
    have hf1 : 0 ≤ f (A + 1) := hf_nn (A + 1) (by omega) le_rfl
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  · have hlhs : ∑ n ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt n * f n =
        ∑ n ∈ Finset.Ioc A B, (psi (n : ℝ) - psi ((n - 1 : ℕ) : ℝ)) * f n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ioc] at hn
      rw [psi_sub_pred (by omega)]
    have hnat : ∑ n ∈ Finset.Ioc A B, f n =
        ∑ n ∈ Finset.Ioc A B, (((n : ℕ) : ℝ) - (((n - 1 : ℕ) : ℕ) : ℝ)) * f n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ioc] at hn
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [hlhs, abel_sum_id (fun n ↦ psi (n : ℝ)) f hlt]
    rw [hnat, abel_sum_id (fun n ↦ (n : ℝ)) f hlt]
    have hB := (hpsi B hlt.le le_rfl).2
    have hA_lo := (hpsi A le_rfl hlt.le).1
    have hsum : ∑ n ∈ Finset.Ico (A + 1) B, psi (n : ℝ) * (f n - f (n + 1)) ≤
        ∑ n ∈ Finset.Ico (A + 1) B, (b * (n : ℝ)) * (f n - f (n + 1)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n (by omega) hn.2)
      exact mul_le_mul_of_nonneg_right (hpsi n (by omega) hn.2.le).2 hdiff
    have hsum' : ∑ n ∈ Finset.Ico (A + 1) B, (b * (n : ℝ)) * (f n - f (n + 1)) =
        b * ∑ n ∈ Finset.Ico (A + 1) B, (n : ℝ) * (f n - f (n + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hfB : 0 ≤ f B := hf_nn B hlt (by omega)
    have hfA1 : 0 ≤ f (A + 1) := hf_nn (A + 1) (by omega) (by omega)
    have h1 : psi (B : ℝ) * f B ≤ b * (B : ℝ) * f B := mul_le_mul_of_nonneg_right hB hfB
    have h2 : a * (A : ℝ) * f (A + 1) ≤ psi (A : ℝ) * f (A + 1) := mul_le_mul_of_nonneg_right hA_lo hfA1
    linarith

lemma inv_mul_log_le_sub_log_log {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n - 1))
  have hstep1 : (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h
    have hsub : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -((1 : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; field_simp; ring
    rw [hsub] at h
    linarith
  have hstep2 : (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hlogn1_pos hlogn_pos)
    rw [Real.log_div hlogn1_pos.ne' hlogn_pos.ne'] at h
    have hsub : Real.log ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
        -((Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ)) := by
      field_simp; ring
    rw [hsub] at h
    linarith
  have hstep3 : (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) := by
    rw [show (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) = ((1 : ℝ) / (n : ℝ)) / Real.log (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hstep1 hlogn_pos.le
  exact hstep3.trans hstep2

lemma sum_Ioc_sub {A B : ℕ} (hAB : A ≤ B) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc A B, (F n - F (n - 1)) = F B - F A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma Qp_le_chebyshev {x a b : ℝ} (hx : 125000000 ≤ x) (hab : a ≤ b) (hb : 0 ≤ b)
    (hpsi : ∀ t : ℝ, (⌊x / 4⌋₊ : ℝ) ≤ t → a * t ≤ psi t ∧ psi t ≤ b * t) :
    Qp x ≤ b * Real.log (Real.log x / Real.log (x / 4)) + (b - a) / Real.log (x / 4) +
      4 * b / (x * Real.log (x / 4)) := by
  set A := ⌊x / 4⌋₊
  set B := ⌊x⌋₊
  have hA_ge : 31250000 ≤ A := Nat.le_floor (by linarith)
  have hA_lo : x / 4 - 1 ≤ (A : ℝ) := by linarith [Nat.lt_floor_add_one (x / 4)]
  have hA1_gt : x / 4 < ((A + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (x / 4)
  have hB_le : (B : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hAB : A ≤ B := Nat.floor_mono (by linarith)
  have hlogx4_pos : 0 < Real.log (x / 4) := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  -- 1. Qp x <= sum_{n in Ioc A B} Lambda(n) / (n * log n)
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))
  have hQp_le : Qp x ≤ ∑ n ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt n * f n := by
    unfold Qp
    have hsub : (Finset.Icc 2 B).filter (fun p : ℕ ↦ p.Prime ∧ x < 4 * (p : ℝ)) ⊆
        Finset.Ioc A B := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      refine ⟨?_, hp.1.2⟩
      by_contra! hle
      have : (p : ℝ) ≤ x / 4 := (Nat.le_floor_iff (by linarith)).mp hle
      linarith
    calc ∑ p ∈ (Finset.Icc 2 B).filter (fun p : ℕ ↦ p.Prime ∧ x < 4 * (p : ℝ)), (1 : ℝ) / (p : ℝ)
        = ∑ p ∈ (Finset.Icc 2 B).filter (fun p : ℕ ↦ p.Prime ∧ x < 4 * (p : ℝ)),
            ArithmeticFunction.vonMangoldt p * f p := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
          rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
          have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hprime.one_lt)).ne'
          simp only [f]
          field_simp [hlp]
      _ ≤ ∑ n ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt n * f n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ ?_
          rw [Finset.mem_Ioc] at hn
          have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by simp only [f]; positivity)
  -- 2. Apply abel_chebyshev_le
  have habel : ∑ n ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt n * f n ≤
      b * (∑ n ∈ Finset.Ioc A B, f n) + (b - a) * (A : ℝ) * f (A + 1) := by
    apply abel_chebyshev_le (by omega) hAB hab
    · intro n hn _; simp only [f]
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    · intro n hn _
      simp only [f]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      apply one_div_le_one_div_of_le (mul_pos hn_pos hlogn)
      exact mul_le_mul (by exact_mod_cast Nat.le_succ n)
        (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
        hlogn.le (by positivity)
    · intro n hnA _
      exact hpsi (n : ℝ) (by exact_mod_cast hnA)
  -- 3. Bound (b - a) * A * f (A + 1) <= (b - a) / log(x / 4)
  have hlogA1 : Real.log (x / 4) ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hA1_gt.le
  have hrem : (b - a) * (A : ℝ) * f (A + 1) ≤ (b - a) / Real.log (x / 4) := by
    simp only [f]
    have hA_le_A1 : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ A
    have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
    have hlogA1_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) := hlogx4_pos.trans_le hlogA1
    have h1 : (A : ℝ) / (((A + 1 : ℕ) : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)) ≤ 1 / Real.log (x / 4) := by
      rw [div_le_div_iff₀ (mul_pos hA1_pos hlogA1_pos) hlogx4_pos]
      have := mul_le_mul hA_le_A1 hlogA1 hlogx4_pos.le (by positivity)
      linarith
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    calc (b - a) * (A : ℝ) * (1 / (((A + 1 : ℕ) : ℝ) * Real.log ((A + 1 : ℕ) : ℝ)))
        = (b - a) * ((A : ℝ) / (((A + 1 : ℕ) : ℝ) * Real.log ((A + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (b - a) * (1 / Real.log (x / 4)) := mul_le_mul_of_nonneg_left h1 hba
      _ = (b - a) / Real.log (x / 4) := by ring
  -- 4. Bound sum_{n in Ioc A B} f n <= 4 / (x * log(x/4)) + log(log x / log(x/4))
  have hsum_f : ∑ n ∈ Finset.Ioc A B, f n ≤
      Real.log (Real.log x / Real.log (x / 4)) + 4 / (x * Real.log (x / 4)) := by
    have hAB_lt : A + 1 ≤ B := by
      have : x / 4 + 1 ≤ x := by linarith
      have : A + 1 ≤ ⌊x / 4 + 1⌋₊ := by
        rw [Nat.floor_add_one (by linarith)]
      exact this.trans (Nat.floor_mono (by linarith))
    have hsplit : Finset.Ioc A B = insert (A + 1) (Finset.Ioc (A + 1) B) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hfA1 : f (A + 1) ≤ 4 / (x * Real.log (x / 4)) := by
      simp only [f]
      rw [show 4 / (x * Real.log (x / 4)) = 1 / ((x / 4) * Real.log (x / 4)) by field_simp]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul hA1_gt.le hlogA1 hlogx4_pos.le (by positivity)
    have htail : ∑ n ∈ Finset.Ioc (A + 1) B, f n ≤ Real.log (Real.log x / Real.log (x / 4)) := by
      calc ∑ n ∈ Finset.Ioc (A + 1) B, f n
          ≤ ∑ n ∈ Finset.Ioc (A + 1) B,
              (Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_Ioc] at hn
            exact inv_mul_log_le_sub_log_log (by omega)
        _ = Real.log (Real.log (B : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) :=
            sum_Ioc_sub hAB_lt (fun n ↦ Real.log (Real.log (n : ℝ)))
        _ ≤ Real.log (Real.log x) - Real.log (Real.log (x / 4)) := by
            have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
            have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
            have h1 : Real.log (Real.log (B : ℝ)) ≤ Real.log (Real.log x) :=
              Real.log_le_log hlogB_pos (Real.log_le_log hB_pos hB_le)
            have h2 : Real.log (Real.log (x / 4)) ≤ Real.log (Real.log ((A + 1 : ℕ) : ℝ)) :=
              Real.log_le_log hlogx4_pos hlogA1
            linarith
        _ = Real.log (Real.log x / Real.log (x / 4)) :=
            (Real.log_div hlogx_pos.ne' hlogx4_pos.ne').symm
    linarith
  calc Qp x
      ≤ b * (∑ n ∈ Finset.Ioc A B, f n) + (b - a) * (A : ℝ) * f (A + 1) := hQp_le.trans habel
    _ ≤ b * (Real.log (Real.log x / Real.log (x / 4)) + 4 / (x * Real.log (x / 4))) +
        (b - a) / Real.log (x / 4) := by
          have := mul_le_mul_of_nonneg_left hsum_f hb
          linarith
    _ = b * Real.log (Real.log x / Real.log (x / 4)) + (b - a) / Real.log (x / 4) +
        4 * b / (x * Real.log (x / 4)) := by ring

lemma Qp_le_CQ_rat {x a b ly_min : ℝ} (hx : 125000000 ≤ x) (hly : ly_min ≤ Real.log x)
    (hly_lo : 18 ≤ ly_min) (hab : a ≤ b) (hb : 0 ≤ b) (hb2 : b ≤ 2)
    (hpsi : ∀ t : ℝ, (⌊x / 4⌋₊ : ℝ) ≤ t → a * t ≤ psi t ∧ psi t ≤ b * t) :
    Qp x ≤ (b * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) +
      ((b - a) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) +
      (1 / 100000 : ℝ)) * (Real.log 4 / Real.log x) := by
  have hl4_lo : (138629 / 100000 : ℝ) < Real.log 4 := log4_bounds.1
  have hl4_hi : Real.log 4 < (138630 / 100000 : ℝ) := log4_bounds.2
  have hlogx : 18 ≤ Real.log x := hly_lo.trans hly
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx4 : Real.log (x / 4) = Real.log x - Real.log 4 := Real.log_div (by linarith) (by norm_num)
  have hlogx4_pos : 0 < Real.log x - Real.log 4 := by linarith
  have h1 := Qp_le_chebyshev hx hab hb hpsi
  rw [hlogx4] at h1
  -- Term 1: log(log x / (log x - log 4)) <= (log 4 / log x) * (1 + log 4 / (2 * (log x - log 4)))
  have ht1 : Real.log (Real.log x / (Real.log x - Real.log 4)) ≤
      (Real.log 4 / Real.log x) * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) := by
    have hdiv := log_div_sub_le (a := Real.log 4) (b := Real.log x) (by linarith) (by linarith)
    refine hdiv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hd : Real.log 4 / (2 * (Real.log x - Real.log 4)) ≤
        (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ))) := by
      apply div_le_div₀ (by norm_num) hl4_hi.le (by linarith) (by linarith)
    linarith
  -- Term 2: (b - a) / (log x - log 4) <= ((b - a) / 1.38629) * (ly_min / (ly_min - 1.38630)) * (log 4 / log x)
  have ht2 : (b - a) / (Real.log x - Real.log 4) ≤
      ((b - a) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) *
        (Real.log 4 / Real.log x) := by
    have hrat : Real.log x / (Real.log x - Real.log 4) ≤
        ly_min / (ly_min - (138630 / 100000 : ℝ)) := by
      rw [div_le_div_iff₀ hlogx4_pos (by linarith)]
      nlinarith
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hl4_rat : (1 : ℝ) ≤ Real.log 4 / (138629 / 100000 : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have heq : (b - a) / (Real.log x - Real.log 4) =
        (b - a) * (Real.log x / (Real.log x - Real.log 4)) * (1 / Real.log x) := by
      field_simp [hlogx_pos.ne', hlogx4_pos.ne']
    rw [heq]
    calc (b - a) * (Real.log x / (Real.log x - Real.log 4)) * (1 / Real.log x)
        ≤ (b - a) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) * (1 / Real.log x) := by
          gcongr
      _ ≤ (b - a) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) *
          ((Real.log 4 / (138629 / 100000 : ℝ)) / Real.log x) := by
          have hfac_nn : 0 ≤ (b - a) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) :=
            mul_nonneg hba (div_nonneg (by linarith) (by linarith))
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl4_rat hlogx_pos.le) hfac_nn
      _ = ((b - a) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) *
          (Real.log 4 / Real.log x) := by ring
  -- Term 3: 4 * b / (x * (log x - log 4)) <= (1 / 100000) * (Real.log 4 / Real.log x)
  have ht3 : 4 * b / (x * (Real.log x - Real.log 4)) ≤ (1 / 100000 : ℝ) * (Real.log 4 / Real.log x) := by
    have hlogx_le_x : Real.log x ≤ x / 1000000 := by
      have h1 : Real.log (x / 125000000) ≤ x / 125000000 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      have hR1 : Real.log 125000000 < 19 := by
        have := R1_bounds.2; unfold R1 at this; linarith
      linarith
    have hnum : 4 * b * Real.log x ≤ (1 / 100000 : ℝ) * Real.log 4 * x * (Real.log x - Real.log 4) := by
      have h1 : (16 : ℝ) ≤ Real.log x - Real.log 4 := by linarith
      have hx_nn : 0 ≤ x := by linarith
      calc 4 * b * Real.log x
          ≤ 4 * 2 * (x / 1000000) := by nlinarith
        _ ≤ (1 / 100000 : ℝ) * (138629 / 100000 : ℝ) * x * 16 := by linarith
        _ ≤ (1 / 100000 : ℝ) * Real.log 4 * x * (Real.log x - Real.log 4) := by
            have hl4_nn : 0 ≤ (138629 / 100000 : ℝ) := by norm_num
            have hA : (1 / 100000 : ℝ) * (138629 / 100000 : ℝ) * x ≤ (1 / 100000 : ℝ) * Real.log 4 * x := by
              nlinarith
            have hB : 0 ≤ (1 / 100000 : ℝ) * Real.log 4 * x := by nlinarith
            nlinarith
    rw [show (1 / 100000 : ℝ) * (Real.log 4 / Real.log x) =
        ((1 / 100000 : ℝ) * Real.log 4) / Real.log x by ring]
    rw [div_le_div_iff₀ (by positivity) hlogx_pos]
    linarith
  have := mul_le_mul_of_nonneg_left ht1 hb
  linarith

lemma winU_le_Qp_add_sq {P : ℕ} {x : ℝ} (hP : 2 ≤ P) (hx : x ≤ (P : ℝ) ^ 2) :
    winU P x ≤ Qp x + 1 / ((P : ℝ) ^ 2) := by
  unfold winU Qp
  set S := (Finset.Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ P ≤ u.minFac ∧ x < 4 * (u : ℝ))
  set Spr := (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x < 4 * (p : ℝ))
  have hsub : S ⊆ insert (P ^ 2) Spr := by
    intro u hu
    simp only [S, Spr, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hu ⊢
    by_cases hp : u.Prime
    · right; exact ⟨hu.1, hp, hu.2.2⟩
    · left
      have hmf_prime : u.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : u.minFac ∣ u := Nat.minFac_dvd u
      obtain ⟨q, hq⟩ := hmf_dvd
      have hq_ge : u.minFac ≤ q := by
        by_contra! hlt
        have hq1 : 1 < q := by
          by_contra! hq1
          interval_cases q
          · omega
          · rw [mul_one] at hq; rw [hq] at hp; exact hp hmf_prime
        have hqmf : q.minFac ≤ q := Nat.minFac_le (by omega)
        have hqdvd : q.minFac ∣ u := (Nat.minFac_dvd q).trans ⟨u.minFac, by rw [mul_comm]; exact hq⟩
        have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hqdvd
        omega
      have hu_ge : P ^ 2 ≤ u := by
        calc P ^ 2 = P * P := by ring
          _ ≤ u.minFac * q := Nat.mul_le_mul hu.2.1 (hu.2.1.trans hq_ge)
          _ = u := hq.symm
      have hx_nn : 0 ≤ x := by
        by_contra hlt
        push Not at hlt
        have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      have hu_le : u ≤ P ^ 2 := by
        have h1 : (u : ℝ) ≤ x := (Nat.le_floor_iff hx_nn).mp hu.1.2
        have h2 : (u : ℝ) ≤ ((P ^ 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      omega
  calc ∑ u ∈ S, (1 : ℝ) / (u : ℝ)
      ≤ ∑ u ∈ insert (P ^ 2) Spr, (1 : ℝ) / (u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (1 : ℝ) / ((P ^ 2 : ℕ) : ℝ) + ∑ p ∈ Spr, (1 : ℝ) / (p : ℝ) := by
        by_cases hmem : P ^ 2 ∈ Spr
        · rw [Finset.insert_eq_of_mem hmem]; linarith [show (0 : ℝ) ≤ 1 / ((P ^ 2 : ℕ) : ℝ) by positivity]
        · rw [Finset.sum_insert hmem]
    _ = ∑ p ∈ Spr, (1 : ℝ) / (p : ℝ) + 1 / ((P : ℝ) ^ 2) := by push_cast; ring

lemma winU_le_Qp_of_lt_sq {P : ℕ} {x : ℝ} (hx : x < (P : ℝ) ^ 2) :
    winU P x ≤ Qp x := by
  unfold winU Qp
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
  refine ⟨hu.1, ?_, hu.2.2⟩
  by_contra hp
  have hmf_prime : u.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd u
  have hq_ge : u.minFac ≤ q := by
    by_contra! hlt
    have hq1 : 1 < q := by
      by_contra! hq1
      interval_cases q
      · omega
      · rw [mul_one] at hq; rw [hq] at hp; exact hp hmf_prime
    have hqdvd : q.minFac ∣ u := (Nat.minFac_dvd q).trans ⟨u.minFac, by rw [mul_comm]; exact hq⟩
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hqdvd
    have := Nat.minFac_le (by omega : 0 < q)
    omega
  have hu_ge : P ^ 2 ≤ u := by
    calc P ^ 2 = P * P := by ring
      _ ≤ u.minFac * q := Nat.mul_le_mul hu.2.1 (hu.2.1.trans hq_ge)
      _ = u := hq.symm
  have hx_nn : 0 ≤ x := by
    by_contra hlt
    push Not at hlt
    have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  have h1 : (u : ℝ) ≤ x := (Nat.le_floor_iff hx_nn).mp hu.1.2
  have h2 : ((P ^ 2 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
  push_cast at h2
  linarith

lemma winU_buchstab_eq {P Q : ℕ} {x : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQx : (Q : ℝ) ≤ x / 4) :
    winU P x = winU Q x +
      ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * winU p (x / (p : ℝ)) := by
  have hx_pos : 0 < x := by linarith [show (2 : ℝ) ≤ Q by exact_mod_cast (hP.trans hPQ)]
  unfold winU
  set S_P := (Finset.Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ P ≤ u.minFac ∧ x < 4 * (u : ℝ))
  set S_Q := (Finset.Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ Q ≤ u.minFac ∧ x < 4 * (u : ℝ))
  set S_mid := S_P.filter (fun u : ℕ ↦ u.minFac < Q)
  have hpart : S_P = S_Q ∪ S_mid := by
    ext u
    simp only [S_P, S_Q, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h
      by_cases hQ : Q ≤ u.minFac
      · left; exact ⟨h.1, hQ, h.2.2⟩
      · right; exact ⟨h, by omega⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h, _⟩)
      · exact ⟨h1, hPQ.trans h2, h3⟩
      · exact h
  have hdisj : Disjoint S_Q S_mid := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [S_Q, S_mid, Finset.mem_filter] at h1 h2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  -- Partition S_mid by u.minFac = p in (Ico P Q).filter Nat.Prime
  set Pr := (Finset.Ico P Q).filter Nat.Prime
  have hfib : S_mid = Pr.biUnion (fun p ↦
      ((Finset.Icc 2 ⌊x / (p : ℝ)⌋₊).filter (fun v : ℕ ↦ p ≤ v.minFac ∧ x / (p : ℝ) < 4 * (v : ℝ))).image
        (fun v ↦ p * v)) := by
    ext u
    simp only [S_mid, S_P, Pr, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨hu2, hu_fl⟩, hP_mf, hx_u⟩, hmf_Q⟩
      refine ⟨u.minFac, ⟨⟨hP_mf, hmf_Q⟩, Nat.minFac_prime (by omega)⟩, u / u.minFac, ?_,
        Nat.mul_div_cancel' (Nat.minFac_dvd u)⟩
      have hp_pos : (0 : ℝ) < (u.minFac : ℝ) := Nat.cast_pos.mpr (Nat.minFac_pos u)
      have hu_eq : u = u.minFac * (u / u.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd u)).symm
      have hu_le_x : (u : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hu_fl
      have hv_ge2 : 2 ≤ u / u.minFac := by
        by_contra! hv
        interval_cases h : u / u.minFac
        · rw [mul_zero] at hu_eq; omega
        · rw [mul_one] at hu_eq
          have hmf_lt : (u.minFac : ℝ) < (Q : ℝ) := by exact_mod_cast hmf_Q
          rw [← hu_eq] at hmf_lt
          linarith
      have hv_fl : u / u.minFac ≤ ⌊x / (u.minFac : ℝ)⌋₊ := by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hp_pos]
        have : ((u / u.minFac : ℕ) : ℝ) * (u.minFac : ℝ) = (u : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact hu_eq.symm : (u / u.minFac) * u.minFac = u)
        linarith
      have hv_mf : u.minFac ≤ (u / u.minFac).minFac := by
        have hdvd : (u / u.minFac).minFac ∣ u :=
          (Nat.minFac_dvd _).trans ⟨u.minFac, by rw [mul_comm, ← hu_eq]⟩
        exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hdvd
      have hv_gt : x / (u.minFac : ℝ) < 4 * ((u / u.minFac : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hp_pos]
        have : 4 * ((u / u.minFac : ℕ) : ℝ) * (u.minFac : ℝ) = 4 * (u : ℝ) := by
          have : ((u / u.minFac : ℕ) : ℝ) * (u.minFac : ℝ) = (u : ℝ) := by
            exact_mod_cast (by rw [mul_comm]; exact hu_eq.symm : (u / u.minFac) * u.minFac = u)
          linarith
        linarith
      exact ⟨⟨hv_ge2, hv_fl⟩, hv_mf, hv_gt⟩
    · rintro ⟨p, ⟨⟨hPp, hpQ⟩, hp_pr⟩, v, ⟨⟨hv2, hv_fl⟩, hp_vmf, hxv⟩, rfl⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hmf_eq : (p * v).minFac = p := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd hp_pr.two_le (dvd_mul_right p v)
        · have hpr : (p * v).minFac.Prime := Nat.minFac_prime (by nlinarith [hp_pr.two_le])
          rcases hpr.dvd_mul.mp (Nat.minFac_dvd (p * v)) with hd | hd
          · exact ((Nat.prime_dvd_prime_iff_eq hpr hp_pr).mp hd).ge
          · exact hp_vmf.trans (Nat.minFac_le_of_dvd hpr.two_le hd)
      have hpv_le : p * v ≤ ⌊x⌋₊ := by
        rw [Nat.le_floor_iff hx_pos.le]
        have hv_le : (v : ℝ) ≤ x / (p : ℝ) := (Nat.le_floor_iff (by positivity)).mp hv_fl
        have := (le_div_iff₀ hp_pos).mp hv_le
        push_cast; linarith
      have hpv_gt : x < 4 * ((p * v : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hp_pos).mp hxv
        push_cast; linarith
      exact ⟨⟨⟨by nlinarith [hp_pr.two_le], hpv_le⟩, by omega, hpv_gt⟩, by omega⟩
  rw [hfib, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      push_cast; ring
    · intro a _ b _ hab
      exact mul_left_cancel₀ hp_pr.ne_zero hab
  · intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_image.mp hu₂
    have hp₁_pr : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hp₂_pr : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hv₁_data := Finset.mem_filter.mp hv₁
    have hv₂_data := Finset.mem_filter.mp hv₂
    have hm1 : (p₁ * v₁).minFac = p₁ := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp₁_pr.two_le (dvd_mul_right p₁ v₁))
      have hv1_2 : 2 ≤ v₁ := (Finset.mem_Icc.mp hv₁_data.1).1
      have hpr : (p₁ * v₁).minFac.Prime := Nat.minFac_prime (by nlinarith [hp₁_pr.two_le])
      rcases hpr.dvd_mul.mp (Nat.minFac_dvd (p₁ * v₁)) with hd | hd
      · exact ((Nat.prime_dvd_prime_iff_eq hpr hp₁_pr).mp hd).ge
      · exact hv₁_data.2.1.trans (Nat.minFac_le_of_dvd hpr.two_le hd)
    have hm2 : (p₂ * v₂).minFac = p₂ := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp₂_pr.two_le (dvd_mul_right p₂ v₂))
      have hv2_2 : 2 ≤ v₂ := (Finset.mem_Icc.mp hv₂_data.1).1
      have hpr : (p₂ * v₂).minFac.Prime := Nat.minFac_prime (by nlinarith [hp₂_pr.two_le])
      rcases hpr.dvd_mul.mp (Nat.minFac_dvd (p₂ * v₂)) with hd | hd
      · exact ((Nat.prime_dvd_prime_iff_eq hpr hp₂_pr).mp hd).ge
      · exact hv₂_data.2.1.trans (Nat.minFac_le_of_dvd hpr.two_le hd)
    exact hne (by rw [← hm1, ← hm2, heq])

lemma mD_nat_pos (N : ℕ) : 0 < mD (N : ℝ) := by
  unfold mD
  apply Finset.prod_pos
  intro p hp
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

lemma mD_telescope {P Q : ℕ} (hPQ : P ≤ Q) :
    mD (Q : ℝ) + ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * mD (p : ℝ) = mD (P : ℝ) := by
  induction Q, hPQ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico P (k + 1) = insert k (Finset.Ico P k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hceil_k : ⌈(k : ℝ)⌉₊ = k := Nat.ceil_natCast k
    have hceil_k1 : ⌈((k + 1 : ℕ) : ℝ)⌉₊ = k + 1 := Nat.ceil_natCast (k + 1)
    by_cases hk_pr : k.Prime
    · have hfilt : (Finset.Ico P (k + 1)).filter Nat.Prime =
          insert k ((Finset.Ico P k).filter Nat.Prime) := by
        rw [hIco, Finset.filter_insert, if_pos hk_pr]
      have hmD_step : mD ((k + 1 : ℕ) : ℝ) = mD (k : ℝ) * (1 - 1 / (k : ℝ)) := by
        unfold mD
        rw [hceil_k, hceil_k1, Finset.range_add_one, Finset.filter_insert, if_pos hk_pr,
          Finset.prod_insert (by simp)]
        ring
      rw [hfilt, Finset.sum_insert (by simp), hmD_step]
      linarith
    · have hfilt : (Finset.Ico P (k + 1)).filter Nat.Prime = (Finset.Ico P k).filter Nat.Prime := by
        rw [hIco, Finset.filter_insert, if_neg hk_pr]
      have hmD_step : mD ((k + 1 : ℕ) : ℝ) = mD (k : ℝ) := by
        unfold mD
        rw [hceil_k, hceil_k1, Finset.range_add_one, Finset.filter_insert, if_neg hk_pr]
      rw [hfilt, hmD_step, ih]

lemma winU_convex_prop {P₀ : ℕ} {M : ℝ} (hP₀ : 100 ≤ P₀)
    (hbase : ∀ P : ℕ, P₀ ≤ P → ∀ x : ℝ, (P : ℝ) ^ 2 ≤ x → x ≤ (P : ℝ) ^ 3 →
      winU P x ≤ M * (mD (P : ℝ) * Real.log 4)) :
    ∀ n : ℕ, ∀ P : ℕ, P₀ ≤ P → ∀ x : ℝ, (P : ℝ) ^ 2 ≤ x → x ≤ (P : ℝ) ^ (n + 3) →
      winU P x ≤ M * (mD (P : ℝ) * Real.log 4) := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro P hP x hxlo hxhi
    by_cases h3 : x ≤ (P : ℝ) ^ 3
    · exact hbase P hP x hxlo h3
    · push Not at h3
      have hP_pos : (100 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hP₀.trans hP)
      have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hxlo
      set r := x ^ (1 / 3 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hx_pos _
      have hr_cube : r ^ (3 : ℕ) = x := by
        simp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      have hP_lt_r : (P : ℝ) < r := by
        by_contra! hle
        have := pow_le_pow_left₀ hr_pos.le hle 3
        rw [hr_cube] at this
        linarith
      set Q := ⌈r⌉₊
      have hPQ : P ≤ Q := by
        have h1 : (P : ℝ) ≤ (Q : ℝ) := hP_lt_r.le.trans (Nat.le_ceil r)
        exact_mod_cast h1
      have hP₀Q : P₀ ≤ Q := hP.trans hPQ
      have hr_le_Q : r ≤ (Q : ℝ) := Nat.le_ceil r
      have hQ_lt : (Q : ℝ) < r + 1 := Nat.ceil_lt_add_one hr_pos.le
      have hQ_ge : (100 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hP₀.trans hP₀Q)
      have hx_le_Q3 : x ≤ (Q : ℝ) ^ 3 := by
        rw [← hr_cube]
        exact pow_le_pow_left₀ hr_pos.le hr_le_Q 3
      have hQ2_le_x : (Q : ℝ) ^ 2 ≤ x := by
        rw [← hr_cube]
        have hr100 : (100 : ℝ) ≤ r := hP_pos.trans hP_lt_r.le
        nlinarith [sq_nonneg (r - 1)]
      have hQ_le_x4 : (Q : ℝ) ≤ x / 4 := by
        nlinarith
      rw [winU_buchstab_eq (by omega) hPQ hQ_le_x4]
      have hQ_bound : winU Q x ≤ M * (mD (Q : ℝ) * Real.log 4) :=
        hbase Q hP₀Q x hQ2_le_x hx_le_Q3
      have hsum_bound : ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * winU p (x / (p : ℝ)) ≤
          ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * (M * (mD (p : ℝ) * Real.log 4)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_Ico := (Finset.mem_filter.mp hp).1
        rw [Finset.mem_Ico] at hp_Ico
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp_lt_r : (p : ℝ) < r := (Nat.lt_ceil).mp hp_Ico.2
        have hp3_lt_x : (p : ℝ) ^ 3 < x := by
          rw [← hr_cube]
          exact pow_lt_pow_left₀ hp_lt_r hp_pos.le (by decide)
        have hp2_le : (p : ℝ) ^ 2 ≤ x / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]; linarith
        have hxp_le : x / (p : ℝ) ≤ (p : ℝ) ^ (n + 3) := by
          rw [div_le_iff₀ hp_pos]
          calc x ≤ (P : ℝ) ^ (n + 1 + 3) := hxhi
            _ = (P : ℝ) ^ (n + 3) * (P : ℝ) := by rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]
            _ ≤ (p : ℝ) ^ (n + 3) * (p : ℝ) := by
                have hPp : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_Ico.1
                exact mul_le_mul (pow_le_pow_left₀ (by positivity) hPp _) hPp (by positivity) (by positivity)
        have hih := ih p (hP.trans hp_Ico.1) (x / (p : ℝ)) hp2_le hxp_le
        exact mul_le_mul_of_nonneg_left hih (by positivity)
      have hfac : M * (mD (Q : ℝ) * Real.log 4) +
          ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * (M * (mD (p : ℝ) * Real.log 4)) =
          M * (mD (P : ℝ) * Real.log 4) := by
        have hpull : ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * (M * (mD (p : ℝ) * Real.log 4)) =
            M * Real.log 4 * ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * mD (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hpull]
        have htel := mD_telescope hPQ
        linear_combination M * Real.log 4 * htel
      linarith

lemma inv_mD_le_of_mTier {X E : ℝ} {P : ℕ} (hX : 2 ≤ X) (hP : X ≤ (P : ℝ))
    (hm : mTier X E) :
    1 / mD (P : ℝ) ≤ Real.exp (Real.eulerMascheroniConstant + E / Real.log (P : ℝ)) * Real.log (P : ℝ) := by
  have hm_pos : 0 < mD (P : ℝ) := mD_nat_pos P
  have hlog_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have h2 := hm.2 (P : ℝ) hP
  have hlo : -(E / Real.log (P : ℝ)) ≤ Real.log (mD (P : ℝ) * Real.log (P : ℝ)) +
      Real.eulerMascheroniConstant := (abs_le.mp h2).1
  have hexp : Real.exp (-(Real.eulerMascheroniConstant + E / Real.log (P : ℝ))) ≤
      mD (P : ℝ) * Real.log (P : ℝ) := by
    rw [← Real.exp_log (mul_pos hm_pos hlog_pos)]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg] at hexp
  have hinv := inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) hexp
  rw [inv_inv] at hinv
  rw [div_le_iff₀ hm_pos]
  have h1 : 1 / (mD (P : ℝ) * Real.log (P : ℝ)) ≤
      Real.exp (Real.eulerMascheroniConstant + E / Real.log (P : ℝ)) := by
    simpa [one_div] using hinv
  have h2' := (div_le_iff₀ (mul_pos hm_pos hlog_pos)).mp h1
  linarith

/- ### Section 3: R23 Prime-Sum Bound, Tier Bounds, Certificate Bridges, and Final H4 Proof -/

lemma sum_prime_inv_log_div_le {P : ℕ} {x aP bP : ℝ}
    (hP : 125000000 ≤ P) (hxlo : (P : ℝ) ^ 2 ≤ x) (hxhi : x ≤ (P : ℝ) ^ 3)
    (hab : aP ≤ bP) (hb : 0 ≤ bP)
    (hpsi : ∀ t : ℝ, (P : ℝ) ≤ t → aP * t ≤ psi t ∧ psi t ≤ bP * t) :
    ∑ p ∈ (Finset.Ico P (⌊Real.sqrt x⌋₊ + 1)).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ))) ≤
      (bP * Real.log (Real.log x / Real.log (P : ℝ) - 1)) / Real.log x +
      (bP - aP) / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) +
      1 / ((P : ℝ) * Real.log (P : ℝ)) := by
  have hP_real : (125000000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hxlo
  have hsqrt_ge : (P : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq hP_pos.le]
    exact Real.sqrt_le_sqrt hxlo
  have hsqrt_pos : (0 : ℝ) < Real.sqrt x := lt_of_lt_of_le hP_pos hsqrt_ge
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlogP_ge18 : (18 : ℝ) < Real.log (P : ℝ) := by
    have h1 : (18 : ℝ) < Real.log (125000000 : ℝ) := by
      have := R1_bounds.1; unfold R1 at this; linarith
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hP_real)
  have hlogx_pos : 0 < Real.log x := by
    have h1 : (2 : ℝ) * Real.log (P : ℝ) ≤ Real.log x := by
      rw [show (2 : ℝ) * Real.log (P : ℝ) = Real.log ((P : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; ring]
      exact Real.log_le_log (by positivity) hxlo
    linarith
  have hxP_ge : (P : ℝ) ≤ x / (P : ℝ) := by
    rw [le_div_iff₀ hP_pos]; nlinarith
  have hlogxP_ge : Real.log (P : ℝ) ≤ Real.log (x / (P : ℝ)) :=
    Real.log_le_log hP_pos hxP_ge
  have hlogxP_pos : 0 < Real.log (x / (P : ℝ)) := lt_of_lt_of_le hlogP_pos hlogxP_ge
  set B := ⌊Real.sqrt x⌋₊
  have hPB : P ≤ B := Nat.le_floor hsqrt_ge
  have hB_le : (B : ℝ) ≤ Real.sqrt x := Nat.floor_le hsqrt_pos.le
  -- Split p = P out of Ico P (B + 1) = insert P (Ioc P B)
  have hIco_eq : Finset.Ico P (B + 1) = insert P (Finset.Ioc P B) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]; omega
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ) * Real.log (x / (n : ℝ)))
  have hstep_n : ∀ t : ℝ, (P : ℝ) ≤ t → t ≤ Real.sqrt x →
      (18 : ℝ) < Real.log t ∧ (18 : ℝ) < Real.log (x / t) := by
    intro t ht1 ht2
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht1
    have hxt : Real.sqrt x ≤ x / t := by
      rw [le_div_iff₀ ht_pos]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      nlinarith
    exact ⟨lt_of_lt_of_le hlogP_ge18 (Real.log_le_log hP_pos ht1),
      lt_of_lt_of_le hlogP_ge18 (Real.log_le_log hP_pos (hsqrt_ge.trans hxt))⟩
  -- Monotonicity of t ↦ t * log t * log(x / t) on [P, sqrt x]
  let D : ℝ → ℝ := fun t ↦ t * Real.log t * Real.log (x / t)
  have hD_deriv : ∀ t ∈ Set.Ioo (P : ℝ) (Real.sqrt x),
      HasDerivAt D (Real.log t * Real.log (x / t) + Real.log (x / t) - Real.log t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hP_pos ht.1
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := by
      have := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
      exact this.congr_deriv (by simp only [id]; field_simp [ht_pos.ne'])
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (x / s)) (-1 / t) t := by
      have hdiv : (fun s : ℝ ↦ Real.log (x / s)) =ᶠ[nhds t] (fun s : ℝ ↦ Real.log x - Real.log s) := by
        filter_upwards [eventually_gt_nhds ht_pos] with s hs
        exact Real.log_div hx_pos.ne' hs.ne'
      have hsub := (hasDerivAt_const t (Real.log x)).sub (Real.hasDerivAt_log ht_pos.ne')
      exact (hsub.congr_of_eventuallyEq hdiv).congr_deriv (by ring)
    have hmul := hd1.mul hd2
    refine hmul.congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  have hD_cont : ContinuousOn D (Set.Icc (P : ℝ) (Real.sqrt x)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have hxt_pos : 0 < x / t := div_pos hx_pos ht_pos
    exact ((continuousAt_id.mul (Real.continuousAt_log ht_pos.ne')).mul
      ((continuousAt_const.div continuousAt_id ht_pos.ne').log hxt_pos.ne')).continuousWithinAt
  have hD_mono : MonotoneOn D (Set.Icc (P : ℝ) (Real.sqrt x)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hD_cont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD_deriv t ht).deriv]
      have ⟨hl1, hl2⟩ := hstep_n t ht.1.le ht.2.le
      nlinarith
  have hD_pos : ∀ t ∈ Set.Icc (P : ℝ) (Real.sqrt x), 0 < D t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have ⟨hl1, hl2⟩ := hstep_n t ht.1 ht.2
    simp only [D]; positivity
  -- Split off p = P
  have hsplit : ∑ p ∈ (Finset.Ico P (B + 1)).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ))) ≤
      1 / ((P : ℝ) * Real.log (P : ℝ)) +
        ∑ n ∈ Finset.Ioc P B, ArithmeticFunction.vonMangoldt n * g n := by
    rw [hIco_eq, Finset.filter_insert]
    have htail : ∑ p ∈ (Finset.Ioc P B).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ))) ≤
        ∑ n ∈ Finset.Ioc P B, ArithmeticFunction.vonMangoldt n * g n := by
      calc ∑ p ∈ (Finset.Ioc P B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ)))
          = ∑ p ∈ (Finset.Ioc P B).filter Nat.Prime, ArithmeticFunction.vonMangoldt p * g p := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hpr : p.Prime := (Finset.mem_filter.mp hp).2
            rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
            have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
            simp only [g]
            field_simp [hlp]
        _ ≤ ∑ n ∈ Finset.Ioc P B, ArithmeticFunction.vonMangoldt n * g n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦ ?_
            rw [Finset.mem_Ioc] at hn
            have hn_mem : (n : ℝ) ∈ Set.Icc (P : ℝ) (Real.sqrt x) :=
              ⟨by exact_mod_cast hn.1.le, (by exact_mod_cast hn.2 : (n : ℝ) ≤ (B : ℝ)).trans hB_le⟩
            have hDp := hD_pos (n : ℝ) hn_mem
            exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by simp only [g]; exact div_nonneg zero_le_one hDp.le)
    split_ifs with hP_pr
    · rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Ioc]; omega)]
      have hP_term : (1 : ℝ) / ((P : ℝ) * Real.log (x / (P : ℝ))) ≤ 1 / ((P : ℝ) * Real.log (P : ℝ)) := by
        apply one_div_le_one_div_of_le (mul_pos hP_pos hlogP_pos)
        exact mul_le_mul_of_nonneg_left hlogxP_ge hP_pos.le
      linarith
    · linarith [show (0 : ℝ) ≤ 1 / ((P : ℝ) * Real.log (P : ℝ)) by positivity]
  -- If P = B, the Ioc P B sum is 0 and we are done!
  rcases eq_or_lt_of_le hPB with rfl | hPB_lt
  · rw [Finset.Ioc_self, Finset.sum_empty] at hsplit
    have hs_ge2 : (2 : ℝ) ≤ Real.log x / Real.log (B : ℝ) := by
      rw [le_div_iff₀ hlogP_pos]
      have : (2 : ℝ) * Real.log (B : ℝ) = Real.log ((B : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; ring
      rw [this]; exact Real.log_le_log (by positivity) hxlo
    have hlog_s1_nn : 0 ≤ Real.log (Real.log x / Real.log (B : ℝ) - 1) :=
      Real.log_nonneg (by linarith)
    have hba : 0 ≤ bP - aP := sub_nonneg.mpr hab
    have h1 : 0 ≤ (bP * Real.log (Real.log x / Real.log (B : ℝ) - 1)) / Real.log x := by positivity
    have h2 : 0 ≤ (bP - aP) / (Real.log (B : ℝ) * Real.log (x / (B : ℝ))) := by positivity
    linarith
  -- Otherwise P < B, apply Abel summation + Chebyshev + MVT!
  have habel : ∑ n ∈ Finset.Ioc P B, ArithmeticFunction.vonMangoldt n * g n ≤
      bP * (∑ n ∈ Finset.Ioc P B, g n) + (bP - aP) * (P : ℝ) * g (P + 1) := by
    apply abel_chebyshev_le (by omega) hPB hab
    · intro n hn1 hn2
      by_cases hnB : n ≤ B
      · have hmem : (n : ℝ) ∈ Set.Icc (P : ℝ) (Real.sqrt x) :=
          ⟨by exact_mod_cast hn1.le, (by exact_mod_cast hnB : (n : ℝ) ≤ (B : ℝ)).trans hB_le⟩
        simp only [g]; exact div_nonneg zero_le_one (hD_pos (n : ℝ) hmem).le
      · have hn_eq : n = B + 1 := by omega
        subst hn_eq
        have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ Real.sqrt x + 1 := by push_cast; linarith
        have hB1_lt_x : ((B + 1 : ℕ) : ℝ) < x := by
          have : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
          nlinarith
        have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
        have hl1 : 0 < Real.log ((B + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B + 1))
        have hl2 : 0 < Real.log (x / ((B + 1 : ℕ) : ℝ)) :=
          Real.log_pos (by rw [one_lt_div hB1_pos]; exact hB1_lt_x)
        simp only [g]; positivity
    · intro n hn1 hn2
      have hmem1 : (n : ℝ) ∈ Set.Icc (P : ℝ) (Real.sqrt x) :=
        ⟨by exact_mod_cast hn1.le, (by exact_mod_cast hn2.le : (n : ℝ) ≤ (B : ℝ)).trans hB_le⟩
      have hmem2 : ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (P : ℝ) (Real.sqrt x) :=
        ⟨by exact_mod_cast (by omega : P ≤ n + 1),
          (by exact_mod_cast (by omega : n + 1 ≤ B) : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ)).trans hB_le⟩
      have hle : D (n : ℝ) ≤ D ((n + 1 : ℕ) : ℝ) := hD_mono hmem1 hmem2 (by exact_mod_cast Nat.le_succ n)
      exact one_div_le_one_div_of_le (hD_pos (n : ℝ) hmem1) hle
    · intro n hnP _
      exact hpsi (n : ℝ) (by exact_mod_cast hnP)
  -- Remainder bound: P * g(P + 1) <= 1 / (log P * log(x / P)) using D(P) <= D(P + 1)!
  have hrem : (bP - aP) * (P : ℝ) * g (P + 1) ≤ (bP - aP) / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) := by
    have hmemP : (P : ℝ) ∈ Set.Icc (P : ℝ) (Real.sqrt x) := ⟨le_rfl, hsqrt_ge⟩
    have hmemP1 : ((P + 1 : ℕ) : ℝ) ∈ Set.Icc (P : ℝ) (Real.sqrt x) :=
      ⟨by exact_mod_cast Nat.le_succ P,
        (by exact_mod_cast (by omega : P + 1 ≤ B) : ((P + 1 : ℕ) : ℝ) ≤ (B : ℝ)).trans hB_le⟩
    have hDP_le : D (P : ℝ) ≤ D ((P + 1 : ℕ) : ℝ) := hD_mono hmemP hmemP1 (by exact_mod_cast Nat.le_succ P)
    have hDP_pos : 0 < D (P : ℝ) := hD_pos (P : ℝ) hmemP
    have h1 : (P : ℝ) * g (P + 1) ≤ 1 / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) := by
      have hg : g (P + 1) ≤ 1 / D (P : ℝ) := one_div_le_one_div_of_le hDP_pos hDP_le
      calc (P : ℝ) * g (P + 1)
          ≤ (P : ℝ) * (1 / D (P : ℝ)) := mul_le_mul_of_nonneg_left hg hP_pos.le
        _ = 1 / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) := by
            simp only [D]; field_simp [hP_pos.ne', hlogP_pos.ne', hlogxP_pos.ne']
    have hba : 0 ≤ bP - aP := sub_nonneg.mpr hab
    calc (bP - aP) * (P : ℝ) * g (P + 1)
        = (bP - aP) * ((P : ℝ) * g (P + 1)) := by ring
      _ ≤ (bP - aP) * (1 / (Real.log (P : ℝ) * Real.log (x / (P : ℝ)))) := mul_le_mul_of_nonneg_left h1 hba
      _ = (bP - aP) / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) := by ring
  -- Integral bound via MVT on H(t) = (1 / log x) * (log(log t) - log(log(x / t)))
  let H : ℝ → ℝ := fun t ↦ (1 / Real.log x) * (Real.log (Real.log t) - Real.log (Real.log (x / t)))
  have hH_deriv : ∀ t ∈ Set.Icc (P : ℝ) (Real.sqrt x), HasDerivAt H (1 / D t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have ⟨hl1, hl2⟩ := hstep_n t ht.1 ht.2
    have hlt_pos : 0 < Real.log t := by linarith
    have hlxt_pos : 0 < Real.log (x / t) := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.log s)) (1 / (t * Real.log t)) t := by
      have := (Real.hasDerivAt_log ht_pos.ne').log hlt_pos.ne'
      exact this.congr_deriv (by field_simp [ht_pos.ne', hlt_pos.ne'])
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.log (x / s))) (-1 / (t * Real.log (x / t))) t := by
      have hlogxt : HasDerivAt (fun s : ℝ ↦ Real.log (x / s)) (-1 / t) t := by
        have hdiv : (fun s : ℝ ↦ Real.log (x / s)) =ᶠ[nhds t] (fun s : ℝ ↦ Real.log x - Real.log s) := by
          filter_upwards [eventually_gt_nhds ht_pos] with s hs
          exact Real.log_div hx_pos.ne' hs.ne'
        have hsub := (hasDerivAt_const t (Real.log x)).sub (Real.hasDerivAt_log ht_pos.ne')
        exact (hsub.congr_of_eventuallyEq hdiv).congr_deriv (by ring)
      have := hlogxt.log hlxt_pos.ne'
      exact this.congr_deriv (by field_simp [ht_pos.ne', hlxt_pos.ne'])
    have hsub := (hd1.sub hd2).const_mul (1 / Real.log x)
    refine hsub.congr_deriv ?_
    have hlx_eq : Real.log (x / t) = Real.log x - Real.log t := Real.log_div hx_pos.ne' ht_pos.ne'
    simp only [D]
    field_simp [hlogx_pos.ne', ht_pos.ne', hlt_pos.ne', hlxt_pos.ne']
    linarith
  have hg_le_diff : ∀ n ∈ Finset.Ioc P B, g n ≤ H (n : ℝ) - H ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
    have hsub_Icc : Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ) ⊆ Set.Icc (P : ℝ) (Real.sqrt x) := by
      intro t ht
      exact ⟨(by exact_mod_cast (by omega : P ≤ n - 1) : (P : ℝ) ≤ ((n - 1 : ℕ) : ℝ)).trans ht.1,
        ht.2.trans ((by exact_mod_cast hn.2 : (n : ℝ) ≤ (B : ℝ)).trans hB_le)⟩
    have hcont : ContinuousOn H (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := fun t ht ↦
      (hH_deriv t (hsub_Icc ht)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ H (Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ)) := fun t ht ↦
      (hH_deriv t (hsub_Icc ⟨ht.1.le, ht.2.le⟩)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope H hlt hcont hdiff
    have hden : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [hden, div_one] at hξ_eq
    have hξ_Icc : ξ ∈ Set.Icc (P : ℝ) (Real.sqrt x) := hsub_Icc ⟨hξ_mem.1.le, hξ_mem.2.le⟩
    have hn_Icc : (n : ℝ) ∈ Set.Icc (P : ℝ) (Real.sqrt x) := hsub_Icc ⟨hlt.le, le_rfl⟩
    rw [(hH_deriv ξ hξ_Icc).deriv] at hξ_eq
    rw [← hξ_eq]
    exact one_div_le_one_div_of_le (hD_pos ξ hξ_Icc) (hD_mono hξ_Icc hn_Icc hξ_mem.2.le)
  have hsum_g : ∑ n ∈ Finset.Ioc P B, g n ≤
      Real.log (Real.log x / Real.log (P : ℝ) - 1) / Real.log x := by
    have hH_mono : MonotoneOn H (Set.Icc (P : ℝ) (Real.sqrt x)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht; exact (hH_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hH_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hH_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact div_nonneg zero_le_one (hD_pos t ⟨ht.1.le, ht.2.le⟩).le
    have hH_sqrt : H (Real.sqrt x) = 0 := by
      simp only [H]
      have h1 : x / Real.sqrt x = Real.sqrt x := by
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hx_pos.le]
      rw [h1, sub_self, mul_zero]
    have hHP : -H (P : ℝ) = Real.log (Real.log x / Real.log (P : ℝ) - 1) / Real.log x := by
      simp only [H]
      have hdiv : Real.log (x / (P : ℝ)) / Real.log (P : ℝ) = Real.log x / Real.log (P : ℝ) - 1 := by
        rw [Real.log_div hx_pos.ne' hP_pos.ne', sub_div, div_self hlogP_pos.ne']
      rw [← hdiv, Real.log_div hlogxP_pos.ne' hlogP_pos.ne']
      ring
    calc ∑ n ∈ Finset.Ioc P B, g n
        ≤ ∑ n ∈ Finset.Ioc P B, (H (n : ℝ) - H ((n - 1 : ℕ) : ℝ)) := Finset.sum_le_sum hg_le_diff
      _ = H (B : ℝ) - H (P : ℝ) := sum_Ioc_sub hPB (fun n ↦ H (n : ℝ))
      _ ≤ H (Real.sqrt x) - H (P : ℝ) := by
          have h1 : H (B : ℝ) ≤ H (Real.sqrt x) :=
            hH_mono ⟨by exact_mod_cast hPB, hB_le⟩ ⟨hsqrt_ge, le_rfl⟩ hB_le
          linarith
      _ = Real.log (Real.log x / Real.log (P : ℝ) - 1) / Real.log x := by rw [hH_sqrt, zero_sub, hHP]
  have hbm := mul_le_mul_of_nonneg_left hsum_g hb
  have hbm' : bP * (Real.log (Real.log x / Real.log (P : ℝ) - 1) / Real.log x) =
      (bP * Real.log (Real.log x / Real.log (P : ℝ) - 1)) / Real.log x := by ring
  linarith

lemma log_le_div_million {x : ℝ} (hx : 125000000 ≤ x) : Real.log x ≤ x / 1000000 := by
  have h1 : Real.log (x / 125000000) ≤ x / 125000000 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have hR1 : Real.log 125000000 < 19 := by
    have := R1_bounds.2; unfold R1 at this; linarith
  linarith

lemma winU_R12_bound {P : ℕ} {x a b ly_min ef C12 : ℝ}
    (hP : 125000000 ≤ P) (hxlo : (P : ℝ) ≤ x) (hxhi : x < (P : ℝ) ^ 2)
    (hly : ly_min ≤ Real.log x) (hly_lo : 18 ≤ ly_min)
    (hab : a ≤ b) (hb : 0 ≤ b) (hb2 : b ≤ 2)
    (hpsi : ∀ t : ℝ, (⌊x / 4⌋₊ : ℝ) ≤ t → a * t ≤ psi t ∧ psi t ≤ b * t)
    (hef : 1 / mD (P : ℝ) ≤ ef * Real.log (P : ℝ))
    (hC12 : (b * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) +
      ((b - a) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) +
      (1 / 100000 : ℝ)) * ef ≤ C12) :
    winU P x / (mD (P : ℝ) * Real.log 4) ≤ C12 / (Real.log x / Real.log (P : ℝ)) := by
  have hP_real : (125000000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hx125 : (125000000 : ℝ) ≤ x := hP_real.trans hxlo
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hmD_pos : 0 < mD (P : ℝ) := mD_nat_pos P
  have hl4_pos : 0 < Real.log 4 := lt_trans (by norm_num) log4_bounds.1
  have hwin : winU P x ≤ Qp x := winU_le_Qp_of_lt_sq hxhi
  set CQ := b * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) +
      ((b - a) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) +
      (1 / 100000 : ℝ)
  have hCQ_nn : 0 ≤ CQ := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hden : 0 < ly_min - 138630 / 100000 := by linarith
    have h1 : 0 ≤ (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ))) := by positivity
    have h2 : 0 ≤ ((b - a) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) := by positivity
    have h3 : 0 ≤ b * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) := by positivity
    simp only [CQ]; linarith
  have hQp : Qp x ≤ CQ * (Real.log 4 / Real.log x) :=
    Qp_le_CQ_rat hx125 hly hly_lo hab hb hb2 hpsi
  have hwin_div : winU P x / (mD (P : ℝ) * Real.log 4) ≤ CQ * (1 / mD (P : ℝ)) / Real.log x := by
    rw [div_le_iff₀ (mul_pos hmD_pos hl4_pos)]
    have heq : CQ * (1 / mD (P : ℝ)) / Real.log x * (mD (P : ℝ) * Real.log 4) =
        CQ * (Real.log 4 / Real.log x) := by field_simp [hmD_pos.ne', hlogx_pos.ne']
    rw [heq]
    exact hwin.trans hQp
  have hstep : CQ * (1 / mD (P : ℝ)) / Real.log x ≤ CQ * ef * (Real.log (P : ℝ) / Real.log x) := by
    have h1 : CQ * (1 / mD (P : ℝ)) ≤ CQ * (ef * Real.log (P : ℝ)) :=
      mul_le_mul_of_nonneg_left hef hCQ_nn
    calc CQ * (1 / mD (P : ℝ)) / Real.log x
        ≤ CQ * (ef * Real.log (P : ℝ)) / Real.log x := div_le_div_of_nonneg_right h1 hlogx_pos.le
      _ = CQ * ef * (Real.log (P : ℝ) / Real.log x) := by ring
  have hstep2 : CQ * ef * (Real.log (P : ℝ) / Real.log x) ≤ C12 / (Real.log x / Real.log (P : ℝ)) := by
    rw [div_div_eq_mul_div, show C12 * Real.log (P : ℝ) / Real.log x = C12 * (Real.log (P : ℝ) / Real.log x) by ring]
    exact mul_le_mul_of_nonneg_right hC12 (div_nonneg hlogP_pos.le hlogx_pos.le)
  exact hwin_div.trans (hstep.trans hstep2)

lemma winU_R23_bound {P : ℕ} {x aQ bQ aP bP ly_min lP_min s_lo s_hi c lc_hi ef M23 : ℝ}
    (hP : 125000000 ≤ P) (hlP : lP_min ≤ Real.log (P : ℝ)) (hlP_lo : 18 ≤ lP_min)
    (hxlo : (P : ℝ) ^ 2 ≤ x) (hxhi : x ≤ (P : ℝ) ^ 3)
    (hs_lo_ge : 2 ≤ s_lo) (hs_lo : s_lo ≤ Real.log x / Real.log (P : ℝ))
    (hs_hi : Real.log x / Real.log (P : ℝ) ≤ s_hi) (hs_hi_le : s_hi ≤ 3)
    (hly_eq : ly_min ≤ (s_lo / 2) * lP_min) (hly_lo : 18 ≤ ly_min)
    (habQ : aQ ≤ bQ) (hbQ1 : 1 ≤ bQ) (hbQ2 : bQ ≤ 2)
    (hpsiQ : ∀ y : ℝ, 125000000 ≤ y → ly_min ≤ Real.log y → ∀ t : ℝ, (⌊y / 4⌋₊ : ℝ) ≤ t → aQ * t ≤ psi t ∧ psi t ≤ bQ * t)
    (habP : aP ≤ bP) (hbP : 0 ≤ bP)
    (hpsiP : ∀ t : ℝ, (P : ℝ) ≤ t → aP * t ≤ psi t ∧ psi t ≤ bP * t)
    (hc_pos : 0 < c) (hlc : Real.log c ≤ lc_hi) (hA_nonpos : 1 + bP * (lc_hi - 1 - 1 / c) ≤ 0)
    (hef : 1 / mD (P : ℝ) ≤ ef * Real.log (P : ℝ))
    (hM23 : (bQ * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) +
      ((bQ - aQ) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) +
      (1 / 100000 : ℝ)) * ef *
      (((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
        (bP - aP) / (lP_min * (s_lo - 1)) + (2 / 10000 : ℝ)) ≤ M23) :
    winU P x ≤ M23 * (mD (P : ℝ) * Real.log 4) := by
  have hP_real : (125000000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hxlo
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hmD_pos : 0 < mD (P : ℝ) := mD_nat_pos P
  have hl4_pos : 0 < Real.log 4 := lt_trans (by norm_num) log4_bounds.1
  have hl4_gt1 : (1 : ℝ) < Real.log 4 := lt_trans (by norm_num) log4_bounds.1
  set s := Real.log x / Real.log (P : ℝ)
  have hs2 : 2 ≤ s := hs_lo_ge.trans hs_lo
  have hs3 : s ≤ 3 := hs_hi.trans hs_hi_le
  have hlogx_eq : Real.log x = s * Real.log (P : ℝ) := (div_mul_cancel₀ _ hlogP_pos.ne').symm
  have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; positivity
  have hsqrt_ge : (P : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq hP_pos.le]; exact Real.sqrt_le_sqrt hxlo
  have hsqrt_pos : 0 < Real.sqrt x := lt_of_lt_of_le hP_pos hsqrt_ge
  set Q := ⌊Real.sqrt x⌋₊ + 1
  have hQ_gt : Real.sqrt x < (Q : ℝ) := by
    simp only [Q]; push_cast; exact Nat.lt_floor_add_one _
  have hQ_le : (Q : ℝ) ≤ Real.sqrt x + 1 := by
    simp only [Q]; push_cast; linarith [Nat.floor_le hsqrt_pos.le]
  have hPQ : P ≤ Q := by
    have : (P : ℝ) ≤ (Q : ℝ) := hsqrt_ge.trans hQ_gt.le
    exact_mod_cast this
  have hx_lt_Q2 : x < (Q : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt hx_pos.le]
    exact pow_lt_pow_left₀ hQ_gt hsqrt_pos.le (by decide)
  have hQ_le_x4 : (Q : ℝ) ≤ x / 4 := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have h8 : (8 : ℝ) ≤ Real.sqrt x := by linarith only [hP_real, hsqrt_ge]
    have h8mul : 8 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_right h8 hsqrt_pos.le
    linarith only [hQ_le, hsq, h8, h8mul]
  set CQ := bQ * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) +
      ((bQ - aQ) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) +
      (1 / 100000 : ℝ)
  have hCQ_ge1 : 1 ≤ CQ := by
    have hba : 0 ≤ bQ - aQ := sub_nonneg.mpr habQ
    have hden : 0 < ly_min - 138630 / 100000 := by linarith only [hly_lo]
    have h1 : 0 ≤ (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ))) :=
      div_nonneg (by norm_num) (by linarith only [hden])
    have h2 : 0 ≤ ((bQ - aQ) / (138629 / 100000 : ℝ)) * (ly_min / (ly_min - (138630 / 100000 : ℝ))) :=
      mul_nonneg (div_nonneg hba (by norm_num)) (div_nonneg (by linarith only [hly_lo]) hden.le)
    have h3 : (1 : ℝ) ≤ bQ * (1 + (138630 / 100000 : ℝ) / (2 * (ly_min - (138630 / 100000 : ℝ)))) :=
      le_trans hbQ1 (le_mul_of_one_le_right (by linarith only [hbQ1]) (by linarith only [h1]))
    simp only [CQ]; linarith only [h2, h3]
  have hly_le_half : ly_min ≤ (1 / 2 : ℝ) * Real.log x := by
    have h1 : (s_lo / 2) * lP_min ≤ (s / 2) * Real.log (P : ℝ) :=
      mul_le_mul (by linarith) hlP (by linarith) (by linarith)
    calc ly_min ≤ (s_lo / 2) * lP_min := hly_eq
      _ ≤ (s / 2) * Real.log (P : ℝ) := h1
      _ = (1 / 2 : ℝ) * Real.log x := by rw [hlogx_eq]; ring
  -- 1. Buchstab split at Q
  rw [winU_buchstab_eq (by omega) hPQ hQ_le_x4]
  -- 2. Bound winU Q x <= CQ * (log 4 / log x)
  have hx125 : (125000000 : ℝ) ≤ x := by
    have hP2 : (P : ℝ) ≤ (P : ℝ) ^ 2 := by
      calc (P : ℝ) = (P : ℝ) * 1 := (mul_one _).symm
        _ ≤ (P : ℝ) * (P : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hP_pos.le
        _ = (P : ℝ) ^ 2 := (sq _).symm
    exact (hP_real.trans hP2).trans hxlo
  have hQ_win : winU Q x ≤ CQ * (Real.log 4 / Real.log x) := by
    have h1 : winU Q x ≤ Qp x := winU_le_Qp_of_lt_sq hx_lt_Q2
    have hly_x : ly_min ≤ Real.log x := by linarith
    have h2 : Qp x ≤ CQ * (Real.log 4 / Real.log x) :=
      Qp_le_CQ_rat hx125 hly_x hly_lo habQ (by linarith) hbQ2 (hpsiQ x hx125 hly_x)
    exact h1.trans h2
  -- 3. Bound each prime term in Ico P Q
  have hsum_split : ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * winU p (x / (p : ℝ)) ≤
      CQ * Real.log 4 *
        (∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ)))) +
      ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    have hp_ge : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_Ico.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hP_pos hp_ge
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt x := by
      have hfl : p ≤ ⌊Real.sqrt x⌋₊ := by omega
      exact (by exact_mod_cast hfl : (p : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans (Nat.floor_le hsqrt_pos.le)
    have hxp_ge_sqrt : Real.sqrt x ≤ x / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      exact (mul_le_mul_of_nonneg_left hp_le_sqrt hsqrt_pos.le).trans_eq hsq
    have hxp_le_p2 : x / (p : ℝ) ≤ (p : ℝ) ^ 2 := by
      rw [div_le_iff₀ hp_pos]
      calc x ≤ (P : ℝ) ^ 3 := hxhi
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ hP_pos.le hp_ge 3
        _ = (p : ℝ) ^ 2 * (p : ℝ) := by ring
    have hwin_p : winU p (x / (p : ℝ)) ≤ Qp (x / (p : ℝ)) + 1 / ((p : ℝ) ^ 2) :=
      winU_le_Qp_add_sq hp_pr.two_le hxp_le_p2
    have hlog_xp_ge : ly_min ≤ Real.log (x / (p : ℝ)) := by
      have hsqrt_log : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
        rw [Real.log_sqrt hx_pos.le]; ring
      exact hly_le_half.trans (hsqrt_log ▸ Real.log_le_log hsqrt_pos hxp_ge_sqrt)
    have hxp_exp : Real.exp ly_min ≤ x / (p : ℝ) := by
      rw [← Real.exp_log (div_pos hx_pos hp_pos)]; exact Real.exp_le_exp.mpr hlog_xp_ge
    have hQp_p : Qp (x / (p : ℝ)) ≤ CQ * (Real.log 4 / Real.log (x / (p : ℝ))) :=
      Qp_le_CQ_rat (hP_real.trans (hsqrt_ge.trans hxp_ge_sqrt)) hlog_xp_ge hly_lo habQ (by linarith) hbQ2
        (hpsiQ (x / (p : ℝ)) (hP_real.trans (hsqrt_ge.trans hxp_ge_sqrt)) hlog_xp_ge)
    have h1 : (1 / (p : ℝ)) * winU p (x / (p : ℝ)) ≤
        (1 / (p : ℝ)) * (CQ * (Real.log 4 / Real.log (x / (p : ℝ))) + 1 / ((p : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hwin_p.trans (add_le_add hQp_p le_rfl)) (by positivity)
    refine h1.trans_eq ?_
    ring
  -- 4. Bound sum 1/p^3 <= 1/P
  have hsum_cube : ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 3) ≤ 1 / (P : ℝ) := by
    have hcard : (((Finset.Ico P Q).filter Nat.Prime).card : ℝ) ≤ (Q : ℝ) := by
      have h1 : ((Finset.Ico P Q).filter Nat.Prime).card ≤ (Finset.Ico P Q).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Ico] at h1
      exact_mod_cast (h1.trans (Nat.sub_le Q P))
    have hQ_le_P2 : (Q : ℝ) ≤ (P : ℝ) ^ 2 := by
      have hsqrt_le : Real.sqrt x ≤ (P : ℝ) ^ 2 - 1 := by
        rw [Real.sqrt_le_iff]
        have hP2_ge : (1 : ℝ) ≤ (P : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (P : ℝ) := by linarith only [hP_real]
          exact one_le_pow₀ this
        have hP4 : (P : ℝ) ^ 3 ≤ ((P : ℝ) ^ 2 - 1) ^ 2 := by
          have hPge3 : (3 : ℝ) ≤ (P : ℝ) := by linarith only [hP_real]
          have hstep1 : (P : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 * ((P : ℝ) - 2) :=
            le_mul_of_one_le_right (pow_nonneg hP_pos.le 3) (by linarith only [hPge3])
          have hstep2 : (P : ℝ) ^ 3 * ((P : ℝ) - 2) = (P : ℝ) ^ 4 - 2 * (P : ℝ) ^ 3 := by ring
          have hstep3 : 2 * (P : ℝ) ^ 2 ≤ 2 * (P : ℝ) ^ 3 := by
            have : (P : ℝ) ^ 2 ≤ (P : ℝ) ^ 3 := by
              rw [show (P : ℝ) ^ 3 = (P : ℝ) ^ 2 * (P : ℝ) by ring]
              exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hP_real])
            linarith only [this]
          have hstep4 : ((P : ℝ) ^ 2 - 1) ^ 2 = (P : ℝ) ^ 4 - 2 * (P : ℝ) ^ 2 + 1 := by ring
          linarith only [hstep1, hstep2, hstep3, hstep4]
        exact ⟨by linarith only [hP2_ge], hxhi.trans hP4⟩
      linarith only [hQ_le, hsqrt_le]
    calc ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 3)
        ≤ ∑ _p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((P : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_ge : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hP_pos.le hp_ge 3)
      _ = (((Finset.Ico P Q).filter Nat.Prime).card : ℝ) * ((1 : ℝ) / ((P : ℝ) ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P : ℝ) ^ 2 * ((1 : ℝ) / ((P : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right (hcard.trans hQ_le_P2) (by positivity)
      _ = 1 / (P : ℝ) := by field_simp [hP_pos.ne']
  -- 5. Bound prime sum using sum_prime_inv_log_div_le
  have hpr := sum_prime_inv_log_div_le hP hxlo hxhi habP hbP hpsiP
  -- 6. Bound (1 + bP * log(s - 1)) / s <= A / s_hi + bP / c
  have htang : (1 + bP * Real.log (s - 1)) / s ≤
      (1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c := by
    have hlog_s1 : Real.log (s - 1) ≤ lc_hi + (s - 1) / c - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < s - 1 by linarith) hc_pos)
      rw [Real.log_div (by linarith) hc_pos.ne'] at h1
      linarith
    have hnum : 1 + bP * Real.log (s - 1) ≤ (1 + bP * (lc_hi - 1 - 1 / c)) + (bP / c) * s := by
      have hm := mul_le_mul_of_nonneg_left hlog_s1 hbP
      have heq : bP * (lc_hi + (s - 1) / c - 1) = bP * (lc_hi - 1 - 1 / c) + (bP / c) * s := by
        field_simp [hc_pos.ne']; ring
      linarith
    have hdiv : (1 + bP * Real.log (s - 1)) / s ≤
        (1 + bP * (lc_hi - 1 - 1 / c)) / s + bP / c := by
      calc (1 + bP * Real.log (s - 1)) / s
          ≤ ((1 + bP * (lc_hi - 1 - 1 / c)) + (bP / c) * s) / s :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ = (1 + bP * (lc_hi - 1 - 1 / c)) / s + bP / c := by field_simp [show s ≠ 0 by linarith]
    have hA_div : (1 + bP * (lc_hi - 1 - 1 / c)) / s ≤ (1 + bP * (lc_hi - 1 - 1 / c)) / s_hi := by
      have hinv : 1 / s_hi ≤ 1 / s := one_div_le_one_div_of_le (by linarith) hs_hi
      have hneg : 0 ≤ -(1 + bP * (lc_hi - 1 - 1 / c)) := by linarith
      have hm := mul_le_mul_of_nonneg_left hinv hneg
      have heq1 : -(1 + bP * (lc_hi - 1 - 1 / c)) * (1 / s_hi) = -((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi) := by ring
      have heq2 : -(1 + bP * (lc_hi - 1 - 1 / c)) * (1 / s) = -((1 + bP * (lc_hi - 1 - 1 / c)) / s) := by ring
      linarith
    linarith
  -- 7. Bound remainder term (bP - aP) / (log P * log(x / P)) <= ((bP - aP) / (lP_min * (s_lo - 1))) / log P
  have hlogxP_eq : Real.log (x / (P : ℝ)) = (s - 1) * Real.log (P : ℝ) := by
    rw [Real.log_div hx_pos.ne' hP_pos.ne', hlogx_eq]; ring
  have hrem_bd : (bP - aP) / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) ≤
      ((bP - aP) / (lP_min * (s_lo - 1))) / Real.log (P : ℝ) := by
    have hden_le : lP_min * (s_lo - 1) ≤ Real.log (x / (P : ℝ)) := by
      rw [hlogxP_eq, mul_comm lP_min]
      exact mul_le_mul (by linarith only [hs_lo]) hlP (by linarith only [hlP_lo]) (by linarith only [hs2])
    have hba : 0 ≤ bP - aP := sub_nonneg.mpr habP
    have hden_pos : 0 < lP_min * (s_lo - 1) := mul_pos (by linarith only [hlP_lo]) (by linarith only [hs_lo_ge])
    have h1 : (bP - aP) / Real.log (x / (P : ℝ)) ≤ (bP - aP) / (lP_min * (s_lo - 1)) :=
      div_le_div_of_nonneg_left hba hden_pos hden_le
    calc (bP - aP) / (Real.log (P : ℝ) * Real.log (x / (P : ℝ)))
        = ((bP - aP) / Real.log (x / (P : ℝ))) / Real.log (P : ℝ) := by ring
      _ ≤ ((bP - aP) / (lP_min * (s_lo - 1))) / Real.log (P : ℝ) := div_le_div_of_nonneg_right h1 hlogP_pos.le
  -- 8. Combine tiny error terms: 1/(P*log P) and 1/P <= CQ * log 4 * (1/1000000) / log P
  have htiny1 : 1 / ((P : ℝ) * Real.log (P : ℝ)) ≤ (1 / 10000 : ℝ) / Real.log (P : ℝ) := by
    rw [show 1 / ((P : ℝ) * Real.log (P : ℝ)) = (1 / (P : ℝ)) / Real.log (P : ℝ) by ring]
    apply div_le_div_of_nonneg_right _ hlogP_pos.le
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have htiny2 : 1 / (P : ℝ) ≤ CQ * Real.log 4 * ((1 / 10000 : ℝ) / Real.log (P : ℝ)) := by
    have hlp : Real.log (P : ℝ) ≤ (P : ℝ) / 1000000 := log_le_div_million hP_real
    have h1 : 1 / (P : ℝ) ≤ (1 / 10000 : ℝ) / Real.log (P : ℝ) := by
      rw [div_le_div_iff₀ hP_pos hlogP_pos]; linarith
    have h2 : (1 : ℝ) ≤ CQ * Real.log 4 := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ CQ * Real.log 4 := mul_le_mul hCQ_ge1 hl4_gt1.le zero_le_one (by linarith only [hCQ_ge1])
    calc 1 / (P : ℝ) ≤ 1 * ((1 / 10000 : ℝ) / Real.log (P : ℝ)) := by linarith
      _ ≤ CQ * Real.log 4 * ((1 / 10000 : ℝ) / Real.log (P : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  -- 9. Put everything together!
  have hmain : 1 / Real.log x + (bP * Real.log (s - 1)) / Real.log x =
      ((1 + bP * Real.log (s - 1)) / s) / Real.log (P : ℝ) := by
    rw [hlogx_eq]; field_simp [show s ≠ 0 by linarith, hlogP_pos.ne']
  have hbracket : 1 / Real.log x +
        ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ))) ≤
      (((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
        (bP - aP) / (lP_min * (s_lo - 1)) + (1 / 10000 : ℝ)) / Real.log (P : ℝ) := by
    have h1 : ((1 + bP * Real.log (s - 1)) / s) / Real.log (P : ℝ) ≤
        ((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) / Real.log (P : ℝ) :=
      div_le_div_of_nonneg_right htang hlogP_pos.le
    calc 1 / Real.log x +
            ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ)))
        ≤ 1 / Real.log x + ((bP * Real.log (s - 1)) / Real.log x +
            (bP - aP) / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) +
            1 / ((P : ℝ) * Real.log (P : ℝ))) := add_le_add le_rfl hpr
      _ = ((1 + bP * Real.log (s - 1)) / s) / Real.log (P : ℝ) +
            (bP - aP) / (Real.log (P : ℝ) * Real.log (x / (P : ℝ))) +
            1 / ((P : ℝ) * Real.log (P : ℝ)) := by linarith
      _ ≤ ((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) / Real.log (P : ℝ) +
            ((bP - aP) / (lP_min * (s_lo - 1))) / Real.log (P : ℝ) +
            (1 / 10000 : ℝ) / Real.log (P : ℝ) := by linarith
      _ = _ := by ring
  have hCQ_log4_nn : 0 ≤ CQ * Real.log 4 := by positivity
  have hwin_tot : winU Q x + ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * winU p (x / (p : ℝ)) ≤
      CQ * Real.log 4 *
        ((((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
          (bP - aP) / (lP_min * (s_lo - 1)) + (2 / 10000 : ℝ)) / Real.log (P : ℝ)) := by
    have hA := mul_le_mul_of_nonneg_left hbracket hCQ_log4_nn
    have hrearr : CQ * (Real.log 4 / Real.log x) +
        CQ * Real.log 4 * (∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ)))) =
        CQ * Real.log 4 * (1 / Real.log x +
          ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log (x / (p : ℝ)))) := by ring
    have hsum_eq : CQ * Real.log 4 *
          ((((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
            (bP - aP) / (lP_min * (s_lo - 1)) + (1 / 10000 : ℝ)) / Real.log (P : ℝ)) +
        CQ * Real.log 4 * ((1 / 10000 : ℝ) / Real.log (P : ℝ)) =
        CQ * Real.log 4 *
          ((((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
            (bP - aP) / (lP_min * (s_lo - 1)) + (2 / 10000 : ℝ)) / Real.log (P : ℝ)) := by ring
    linarith
  have hinv_logP : 1 / Real.log (P : ℝ) ≤ ef * mD (P : ℝ) := by
    have h1 := (div_le_iff₀ hmD_pos).mp hef
    rw [div_le_iff₀ hlogP_pos]
    linarith
  have hpos_inner : 0 ≤ (((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
      (bP - aP) / (lP_min * (s_lo - 1)) + (2 / 10000 : ℝ)) := by
    have hba : 0 ≤ bP - aP := sub_nonneg.mpr habP
    have hrem_nn : 0 ≤ (bP - aP) / (lP_min * (s_lo - 1)) :=
      div_nonneg hba (mul_pos (by linarith only [hlP_lo]) (by linarith only [hs_lo_ge])).le
    have htang_nn : 0 ≤ (1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c := by
      have hlog_nn : 0 ≤ Real.log (s - 1) := Real.log_nonneg (by linarith only [hs2])
      have hlhs_nn : 0 ≤ (1 + bP * Real.log (s - 1)) / s :=
        div_nonneg (add_nonneg zero_le_one (mul_nonneg hbP hlog_nn)) (by linarith only [hs2])
      exact hlhs_nn.trans htang
    linarith
  calc winU Q x + ∑ p ∈ (Finset.Ico P Q).filter Nat.Prime, (1 / (p : ℝ)) * winU p (x / (p : ℝ))
      ≤ CQ * Real.log 4 *
          ((((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
            (bP - aP) / (lP_min * (s_lo - 1)) + (2 / 10000 : ℝ)) * (1 / Real.log (P : ℝ))) := by
        simpa only [div_eq_mul_inv, one_mul] using hwin_tot
    _ ≤ CQ * Real.log 4 *
          ((((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
            (bP - aP) / (lP_min * (s_lo - 1)) + (2 / 10000 : ℝ)) * (ef * mD (P : ℝ))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_logP hpos_inner) hCQ_log4_nn
    _ = (CQ * ef *
          (((1 + bP * (lc_hi - 1 - 1 / c)) / s_hi + bP / c) +
            (bP - aP) / (lP_min * (s_lo - 1)) + (2 / 10000 : ℝ))) * (mD (P : ℝ) * Real.log 4) := by ring
    _ ≤ M23 * (mD (P : ℝ) * Real.log 4) :=
        mul_le_mul_of_nonneg_right hM23 (mul_pos hmD_pos hl4_pos).le

namespace Cert

inductive NatTree where
  | l (v : Nat)
  | n (left right : NatTree)

def NatTree.get : Nat → NatTree → Nat → Nat
  | _, .l v, _ => v
  | 0, .n left _, _ => left.get 0 0
  | d + 1, .n left right, i =>
    if (i >>> d) &&& 1 = 0 then left.get d i else right.get d i

def checkAll (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | d + 1 => checkAll f lo d && checkAll f (lo + (1 <<< d)) d

def sumTree (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => f lo
  | d + 1 => sumTree f lo d + sumTree f (lo + (1 <<< d)) d

def expLoT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l 100000000) (.l 101005016)) (.n (.l 102020132) (.l 103045450))) (.n (.n (.l 104081073) (.l 105127104)) (.n (.l 106183648) (.l 107250810)))) (.n (.n (.n (.l 108328697) (.l 109417417)) (.n (.l 110517079) (.l 111627793))) (.n (.n (.l 112749670) (.l 113882822)) (.n (.l 115027362) (.l 116183405))))) (.n (.n (.n (.n (.l 117351066) (.l 118530462)) (.n (.l 119721712) (.l 120924934))) (.n (.n (.l 122140248) (.l 123367777)) (.n (.l 124607642) (.l 125859968)))) (.n (.n (.n (.l 127124880) (.l 128402505)) (.n (.l 129692970) (.l 130996405))) (.n (.n (.l 132312939) (.l 133642705)) (.n (.l 134985835) (.l 136342464)))))) (.n (.n (.n (.n (.n (.l 137712727) (.l 139096761)) (.n (.l 140494705) (.l 141906699))) (.n (.n (.l 143332884) (.l 144773402)) (.n (.l 146228397) (.l 147698015)))) (.n (.n (.n (.l 149182403) (.l 150681710)) (.n (.l 152196085) (.l 153725680))) (.n (.n (.l 155270647) (.l 156831141)) (.n (.l 158407319) (.l 159999337))))) (.n (.n (.n (.n (.l 161607355) (.l 163231534)) (.n (.l 164872037) (.l 166529027))) (.n (.n (.l 168202670) (.l 169893133)) (.n (.l 171600586) (.l 173325199)))) (.n (.n (.n (.l 175067144) (.l 176826596)) (.n (.l 178603731) (.l 180398727))) (.n (.n (.l 182211763) (.l 184043020)) (.n (.l 185892681) (.l 187760932))))))) (.n (.n (.n (.n (.n (.n (.l 189647959) (.l 191553951)) (.n (.l 193479098) (.l 195423593))) (.n (.n (.l 197387631) (.l 199371408)) (.n (.l 201375122) (.l 203398974)))) (.n (.n (.n (.l 205443166) (.l 207507902)) (.n (.l 209593389) (.l 211699836))) (.n (.n (.l 213827453) (.l 215976453)) (.n (.l 218147050) (.l 220339462))))) (.n (.n (.n (.n (.l 222553908) (.l 224790610)) (.n (.l 227049791) (.l 229331677))) (.n (.n (.l 231636497) (.l 233964480)) (.n (.l 236315860) (.l 238690872)))) (.n (.n (.n (.l 241089753) (.l 243512743)) (.n (.l 245960085) (.l 248432023))) (.n (.n (.l 250928804) (.l 253450678)) (.n (.l 255997897) (.l 258570716)))))) (.n (.n (.n (.n (.n (.l 261169393) (.l 263794187)) (.n (.l 266445360) (.l 269123178))) (.n (.n (.l 271827908) (.l 274559821)) (.n (.l 277319191) (.l 280106293)))) (.n (.n (.n (.l 282921406) (.l 285764811)) (.n (.l 288636793) (.l 291537638))) (.n (.n (.l 294467637) (.l 297427083)) (.n (.l 300416272) (.l 303435503))))) (.n (.n (.n (.n (.l 306485078) (.l 309565302)) (.n (.l 312676482) (.l 315818930))) (.n (.n (.l 318992960) (.l 322198890)) (.n (.l 325437040) (.l 328707734)))) (.n (.n (.n (.l 332011299) (.l 335348065)) (.n (.l 338718366) (.l 342122539))) (.n (.n (.l 345560925) (.l 349033867)) (.n (.l 352541713) (.l 356084813)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 359663522) (.l 363278197)) (.n (.l 366929201) (.l 370616898))) (.n (.n (.l 374341657) (.l 378103850)) (.n (.l 381903854) (.l 385742048)))) (.n (.n (.n (.l 389618817) (.l 393534548)) (.n (.l 397489633) (.l 401484467))) (.n (.n (.l 405519450) (.l 409594985)) (.n (.l 413711480) (.l 417869346))))) (.n (.n (.n (.n (.l 422068999) (.l 426310859)) (.n (.l 430595351) (.l 434922903))) (.n (.n (.l 439293947) (.l 443708921)) (.n (.l 448168266) (.l 452672428)))) (.n (.n (.n (.l 457221858) (.l 461817010)) (.n (.l 466458344) (.l 471146324))) (.n (.n (.l 475881419) (.l 480664103)) (.n (.l 485494854) (.l 490374154)))))) (.n (.n (.n (.n (.n (.l 495302492) (.l 500280361)) (.n (.l 505308258) (.l 510386686))) (.n (.n (.l 515516153) (.l 520697172)) (.n (.l 525930261) (.l 531215944)))) (.n (.n (.n (.l 536554749) (.l 541947210)) (.n (.l 547393866) (.l 552895261))) (.n (.n (.l 558451946) (.l 564064477)) (.n (.l 569733415) (.l 575459326))))) (.n (.n (.n (.n (.l 581242784) (.l 587084366)) (.n (.l 592984657) (.l 598944247))) (.n (.n (.l 604963732) (.l 611043714)) (.n (.l 617184801) (.l 623387606)))) (.n (.n (.n (.l 629652751) (.l 635980861)) (.n (.l 642372570) (.l 648828517))) (.n (.n (.l 655349347) (.l 661935712)) (.n (.l 668588271) (.l 675307690))))))) (.n (.n (.n (.n (.n (.n (.l 682094640) (.l 688949800)) (.n (.l 695873855) (.l 702867498))) (.n (.n (.l 709931428) (.l 717066352)) (.n (.l 724272983) (.l 731552042)))) (.n (.n (.n (.l 738904257) (.l 746330363)) (.n (.l 753831102) (.l 761407225))) (.n (.n (.l 769059489) (.l 776788659)) (.n (.l 784595509) (.l 792480819))))) (.n (.n (.n (.n (.l 800445378) (.l 808489982)) (.n (.l 816615435) (.l 824822550))) (.n (.n (.l 833112148) (.l 841485058)) (.n (.l 849942117) (.l 858484171)))) (.n (.n (.n (.l 867112074) (.l 875826689)) (.n (.l 884628887) (.l 893519548))) (.n (.n (.l 902499562) (.l 911569826)) (.n (.l 920731248) (.l 929984744)))))) (.n (.n (.n (.n (.n (.l 939331239) (.l 948771668)) (.n (.l 958306975) (.l 967938113))) (.n (.n (.l 977666045) (.l 987491745)) (.n (.l 997416195) (.l 1007440387)))) (.n (.n (.n (.l 1017565324) (.l 1027792018)) (.n (.l 1038121492) (.l 1048554779))) (.n (.n (.l 1059092922) (.l 1069736975)) (.n (.l 1080488002) (.l 1091347079))))) (.n (.n (.n (.n (.l 1102315291) (.l 1113393736)) (.n (.l 1124583521) (.l 1135885765))) (.n (.n (.l 1147301598) (.l 1158832162)) (.n (.l 1170478610) (.l 1182242107)))) (.n (.n (.n (.l 1194123829) (.l 1206124964)) (.n (.l 1218246712) (.l 1230490286))) (.n (.n (.l 1242856910) (.l 1255347820)) (.n (.l 1267964266) (.l 1280707509))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.l 1293578824) (.l 1306579498)) (.n (.l 1319710831) (.l 1332974136))) (.n (.n (.l 1346370739) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))))
def expHiT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l 100000000) (.l 101005017)) (.n (.l 102020135) (.l 103045455))) (.n (.n (.l 104081080) (.l 105127113)) (.n (.l 106183659) (.l 107250823)))) (.n (.n (.n (.l 108328713) (.l 109417435)) (.n (.l 110517099) (.l 111627815))) (.n (.n (.l 112749694) (.l 113882848)) (.n (.l 115027390) (.l 116183435))))) (.n (.n (.n (.n (.l 117351099) (.l 118530498)) (.n (.l 119721750) (.l 120924974))) (.n (.n (.l 122140291) (.l 123367822)) (.n (.l 124607690) (.l 125860019)))) (.n (.n (.n (.l 127124934) (.l 128402562)) (.n (.l 129693030) (.l 130996467))) (.n (.n (.l 132313004) (.l 133642773)) (.n (.l 134985906) (.l 136342538)))))) (.n (.n (.n (.n (.n (.l 137712804) (.l 139096842)) (.n (.l 140494789) (.l 141906786))) (.n (.n (.l 143332974) (.l 144773495)) (.n (.l 146228494) (.l 147698116)))) (.n (.n (.n (.l 149182508) (.l 150681818)) (.n (.l 152196196) (.l 153725794))) (.n (.n (.l 155270765) (.l 156831263)) (.n (.l 158407444) (.l 159999466))))) (.n (.n (.n (.n (.l 161607488) (.l 163231671)) (.n (.l 164872178) (.l 166529172))) (.n (.n (.l 168202819) (.l 169893286)) (.n (.l 171600743) (.l 173325360)))) (.n (.n (.n (.l 175067310) (.l 176826767)) (.n (.l 178603907) (.l 180398907))) (.n (.n (.l 182211947) (.l 184043209)) (.n (.l 185892875) (.l 187761130))))))) (.n (.n (.n (.n (.n (.n (.l 189648162) (.l 191554159)) (.n (.l 193479311) (.l 195423811))) (.n (.n (.l 197387854) (.l 199371636)) (.n (.l 201375355) (.l 203399212)))) (.n (.n (.n (.l 205443409) (.l 207508151)) (.n (.l 209593644) (.l 211700096))) (.n (.n (.l 213827718) (.l 215976723)) (.n (.l 218147326) (.l 220339744))))) (.n (.n (.n (.n (.l 222554196) (.l 224790904)) (.n (.l 227050091) (.l 229331984))) (.n (.n (.l 231636810) (.l 233964800)) (.n (.l 236316187) (.l 238691205)))) (.n (.n (.n (.l 241090093) (.l 243513090)) (.n (.l 245960438) (.l 248432383))) (.n (.n (.l 250929171) (.l 253451052)) (.n (.l 255998279) (.l 258571106)))))) (.n (.n (.n (.n (.n (.l 261169790) (.l 263794591)) (.n (.l 266445772) (.l 269123598))) (.n (.n (.l 271828336) (.l 274560257)) (.n (.l 277319635) (.l 280106745)))) (.n (.n (.n (.l 282921866) (.l 285765279)) (.n (.l 288637269) (.l 291538123))) (.n (.n (.l 294468131) (.l 297427586)) (.n (.l 300416784) (.l 303436024))))) (.n (.n (.n (.n (.l 306485608) (.l 309565841)) (.n (.l 312677031) (.l 315819489))) (.n (.n (.l 318993529) (.l 322199469)) (.n (.l 325437629) (.l 328708333)))) (.n (.n (.n (.l 332011908) (.l 335348685)) (.n (.l 338718997) (.l 342123181))) (.n (.n (.l 345561578) (.l 349034531)) (.n (.l 352542388) (.l 356085499)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 359664219) (.l 363278906)) (.n (.l 366929921) (.l 370617630))) (.n (.n (.l 374342401) (.l 378104606)) (.n (.l 381904622) (.l 385742829)))) (.n (.n (.n (.l 389619611) (.l 393535355)) (.n (.l 397490453) (.l 401485300))) (.n (.n (.l 405520296) (.l 409595844)) (.n (.l 413712352) (.l 417870232))))) (.n (.n (.n (.n (.l 422069899) (.l 426311774)) (.n (.l 430596280) (.l 434923846))) (.n (.n (.l 439294905) (.l 443709894)) (.n (.l 448169254) (.l 452673432)))) (.n (.n (.n (.l 457222877) (.l 461818045)) (.n (.l 466459395) (.l 471147392))) (.n (.n (.l 475882504) (.l 480665205)) (.n (.l 485495973) (.l 490375291)))))) (.n (.n (.n (.n (.n (.l 495303647) (.l 500281533)) (.n (.l 505309448) (.l 510387894))) (.n (.n (.l 515517380) (.l 520698418)) (.n (.l 525931526) (.l 531217228)))) (.n (.n (.n (.l 536556052) (.l 541948532)) (.n (.l 547395207) (.l 552896622))) (.n (.n (.l 558453328) (.l 564065879)) (.n (.l 569734837) (.l 575460769))))) (.n (.n (.n (.n (.l 581244248) (.l 587085852)) (.n (.l 592986165) (.l 598945777))) (.n (.n (.l 604965284) (.l 611045288)) (.n (.l 617186398) (.l 623389227)))) (.n (.n (.n (.l 629654395) (.l 635982529)) (.n (.l 642374262) (.l 648830233))) (.n (.n (.l 655351088) (.l 661937478)) (.n (.l 668590063) (.l 675309507))))))) (.n (.n (.n (.n (.n (.n (.l 682096483) (.l 688951669)) (.n (.l 695875751) (.l 702869421))) (.n (.n (.l 709933379) (.l 717068331)) (.n (.l 724274990) (.l 731554077)))) (.n (.n (.n (.l 738906320) (.l 746332455)) (.n (.l 753833224) (.l 761409377))) (.n (.n (.l 769061671) (.l 776790872)) (.n (.l 784597753) (.l 792483094))))) (.n (.n (.n (.n (.l 800447684) (.l 808492320)) (.n (.l 816617806) (.l 824824954))) (.n (.n (.l 833114586) (.l 841487530)) (.n (.l 849944623) (.l 858486711)))) (.n (.n (.n (.l 867114649) (.l 875829299)) (.n (.l 884631533) (.l 893522231))) (.n (.n (.l 902502282) (.l 911572584)) (.n (.l 920734044) (.l 929987578)))))) (.n (.n (.n (.n (.n (.l 939334112) (.l 948774580)) (.n (.l 958309926) (.l 967941104))) (.n (.n (.l 977669077) (.l 987494818)) (.n (.l 997419309) (.l 1007443543)))) (.n (.n (.n (.l 1017568522) (.l 1027795259)) (.n (.l 1038124777) (.l 1048558108))) (.n (.n (.l 1059096296) (.l 1069740394)) (.n (.l 1080491467) (.l 1091350590))))) (.n (.n (.n (.n (.l 1102318849) (.l 1113397341)) (.n (.l 1124587174) (.l 1135889467))) (.n (.n (.l 1147305350) (.l 1158835964)) (.n (.l 1170482463) (.l 1182246011)))) (.n (.n (.n (.l 1194127785) (.l 1206128973)) (.n (.l 1218250775) (.l 1230494403))) (.n (.n (.l 1242861081) (.l 1255352047)) (.n (.l 1267968549) (.l 1280711849))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.l 1293583221) (.l 1306583953)) (.n (.l 1319715344) (.l 1332978708))) (.n (.n (.l 1346375371) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))))
def rPowLoT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l 1000000000) (.l 985800000)) (.n (.l 971801640) (.l 958002056))) (.n (.n (.l 944398426) (.l 930987968)) (.n (.l 917767938) (.l 904735633)))) (.n (.n (.n (.l 891888387) (.l 879223571)) (.n (.l 866738596) (.l 854430907))) (.n (.n (.l 842297988) (.l 830337356)) (.n (.l 818546565) (.l 806923203))))) (.n (.n (.n (.n (.l 795464893) (.l 784169291)) (.n (.l 773034087) (.l 762057002))) (.n (.n (.l 751235792) (.l 740568243)) (.n (.l 730052173) (.l 719685432)))) (.n (.n (.n (.l 709465898) (.l 699391482)) (.n (.l 689460122) (.l 679669788))) (.n (.n (.l 670018477) (.l 660504214)) (.n (.l 651125054) (.l 641879078)))))) (.n (.n (.n (.n (.n (.l 632764395) (.l 623779140)) (.n (.l 614921476) (.l 606189591))) (.n (.n (.l 597581698) (.l 589096037)) (.n (.l 580730873) (.l 572484494)))) (.n (.n (.n (.l 564355214) (.l 556341369)) (.n (.l 548441321) (.l 540653454))) (.n (.n (.l 532976174) (.l 525407912)) (.n (.l 517947119) (.l 510592269))))) (.n (.n (.n (.n (.l 503341858) (.l 496194403)) (.n (.l 489148442) (.l 482202534))) (.n (.n (.l 475355258) (.l 468605213)) (.n (.l 461951018) (.l 455391313)))) (.n (.n (.n (.l 448924756) (.l 442550024)) (.n (.l 436265813) (.l 430070838))) (.n (.n (.l 423963832) (.l 417943545)) (.n (.l 412008746) (.l 406158221))))))) (.n (.n (.n (.n (.n (.n (.l 400390774) (.l 394705225)) (.n (.l 389100410) (.l 383575184))) (.n (.n (.l 378128416) (.l 372758992)) (.n (.l 367465814) (.l 362247799)))) (.n (.n (.n (.l 357103880) (.l 352033004)) (.n (.l 347034135) (.l 342106250))) (.n (.n (.l 337248341) (.l 332459414)) (.n (.l 327738490) (.l 323084603))))) (.n (.n (.n (.n (.l 318496801) (.l 313974146)) (.n (.l 309515713) (.l 305120589))) (.n (.n (.l 300787876) (.l 296516688)) (.n (.l 292306151) (.l 288155403)))) (.n (.n (.n (.l 284063596) (.l 280029892)) (.n (.l 276053467) (.l 272133507))) (.n (.n (.l 268269211) (.l 264459788)) (.n (.l 260704459) (.l 257002455)))))) (.n (.n (.n (.n (.n (.l 253353020) (.l 249755407)) (.n (.l 246208880) (.l 242712713))) (.n (.n (.l 239266192) (.l 235868612)) (.n (.l 232519277) (.l 229217503)))) (.n (.n (.n (.l 225962614) (.l 222753944)) (.n (.l 219590837) (.l 216472647))) (.n (.n (.l 213398735) (.l 210368472)) (.n (.l 207381239) (.l 204436425))))) (.n (.n (.n (.n (.l 201533427) (.l 198671652)) (.n (.l 195850514) (.l 193069436))) (.n (.n (.l 190327850) (.l 187625194)) (.n (.l 184960916) (.l 182334470)))) (.n (.n (.n (.l 179745320) (.l 177192936)) (.n (.l 174676796) (.l 172196385))) (.n (.n (.l 169751196) (.l 167340729)) (.n (.l 164964490) (.l 162621994)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 160312761) (.l 158036319)) (.n (.l 155792203) (.l 153579953))) (.n (.n (.l 151399117) (.l 149249249)) (.n (.l 147129909) (.l 145040664)))) (.n (.n (.n (.l 142981086) (.l 140950754)) (.n (.l 138949253) (.l 136976173))) (.n (.n (.l 135031111) (.l 133113669)) (.n (.l 131223454) (.l 129360080))))) (.n (.n (.n (.n (.l 127523166) (.l 125712337)) (.n (.l 123927221) (.l 122167454))) (.n (.n (.l 120432676) (.l 118722532)) (.n (.l 117036672) (.l 115374751)))) (.n (.n (.n (.l 113736429) (.l 112121371)) (.n (.l 110529247) (.l 108959731))) (.n (.n (.l 107412502) (.l 105887244)) (.n (.l 104383645) (.l 102901397)))))) (.n (.n (.n (.n (.n (.l 101440197) (.l 99999746)) (.n (.l 98579749) (.l 97179916))) (.n (.n (.l 95799961) (.l 94439601)) (.n (.l 93098558) (.l 91776558)))) (.n (.n (.n (.l 90473330) (.l 89188608)) (.n (.l 87922129) (.l 86673634))) (.n (.n (.l 85442868) (.l 84229579)) (.n (.l 83033518) (.l 81854442))))) (.n (.n (.n (.n (.l 80692108) (.l 79546280)) (.n (.l 78416722) (.l 77303204))) (.n (.n (.l 76205498) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))))))
def rPowHiT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l 1000000000) (.l 985800000)) (.n (.l 971801640) (.l 958002057))) (.n (.n (.l 944398428) (.l 930987971)) (.n (.l 917767942) (.l 904735638)))) (.n (.n (.n (.l 891888392) (.l 879223577)) (.n (.l 866738603) (.l 854430915))) (.n (.n (.l 842297997) (.l 830337366)) (.n (.l 818546576) (.l 806923215))))) (.n (.n (.n (.n (.l 795464906) (.l 784169305)) (.n (.l 773034101) (.l 762057017))) (.n (.n (.l 751235808) (.l 740568260)) (.n (.l 730052191) (.l 719685450)))) (.n (.n (.n (.l 709465917) (.l 699391501)) (.n (.l 689460142) (.l 679669808))) (.n (.n (.l 670018497) (.l 660504235)) (.n (.l 651125075) (.l 641879099)))))) (.n (.n (.n (.n (.n (.l 632764416) (.l 623779162)) (.n (.l 614921498) (.l 606189613))) (.n (.n (.l 597581721) (.l 589096061)) (.n (.l 580730897) (.l 572484519)))) (.n (.n (.n (.l 564355239) (.l 556341395)) (.n (.l 548441348) (.l 540653481))) (.n (.n (.l 532976202) (.l 525407940)) (.n (.l 517947148) (.l 510592299))))) (.n (.n (.n (.n (.l 503341889) (.l 496194435)) (.n (.l 489148475) (.l 482202567))) (.n (.n (.l 475355291) (.l 468605246)) (.n (.l 461951052) (.l 455391348)))) (.n (.n (.n (.l 448924791) (.l 442550059)) (.n (.l 436265849) (.l 430070874))) (.n (.n (.l 423963868) (.l 417943582)) (.n (.l 412008784) (.l 406158260))))))) (.n (.n (.n (.n (.n (.n (.l 400390813) (.l 394705264)) (.n (.l 389100450) (.l 383575224))) (.n (.n (.l 378128456) (.l 372759032)) (.n (.l 367465854) (.l 362247839)))) (.n (.n (.n (.l 357103920) (.l 352033045)) (.n (.l 347034176) (.l 342106291))) (.n (.n (.l 337248382) (.l 332459455)) (.n (.l 327738531) (.l 323084644))))) (.n (.n (.n (.n (.l 318496843) (.l 313974188)) (.n (.l 309515755) (.l 305120632))) (.n (.n (.l 300787920) (.l 296516732)) (.n (.l 292306195) (.l 288155448)))) (.n (.n (.n (.l 284063641) (.l 280029938)) (.n (.l 276053513) (.l 272133554))) (.n (.n (.l 268269258) (.l 264459835)) (.n (.l 260704506) (.l 257002503)))))) (.n (.n (.n (.n (.n (.l 253353068) (.l 249755455)) (.n (.l 246208928) (.l 242712762))) (.n (.n (.l 239266241) (.l 235868661)) (.n (.l 232519327) (.l 229217553)))) (.n (.n (.n (.l 225962664) (.l 222753995)) (.n (.l 219590889) (.l 216472699))) (.n (.n (.l 213398787) (.l 210368525)) (.n (.l 207381292) (.l 204436478))))) (.n (.n (.n (.n (.l 201533481) (.l 198671706)) (.n (.l 195850568) (.l 193069490))) (.n (.n (.l 190327904) (.l 187625248)) (.n (.l 184960970) (.l 182334525)))) (.n (.n (.n (.l 179745375) (.l 177192991)) (.n (.l 174676851) (.l 172196440))) (.n (.n (.l 169751251) (.l 167340784)) (.n (.l 164964545) (.l 162622049)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 160312816) (.l 158036375)) (.n (.l 155792259) (.l 153580009))) (.n (.n (.l 151399173) (.l 149249305)) (.n (.l 147129965) (.l 145040720)))) (.n (.n (.n (.l 142981142) (.l 140950810)) (.n (.l 138949309) (.l 136976229))) (.n (.n (.l 135031167) (.l 133113725)) (.n (.l 131223511) (.l 129360138))))) (.n (.n (.n (.n (.l 127523225) (.l 125712396)) (.n (.l 123927280) (.l 122167513))) (.n (.n (.l 120432735) (.l 118722591)) (.n (.l 117036731) (.l 115374810)))) (.n (.n (.n (.l 113736488) (.l 112121430)) (.n (.l 110529306) (.l 108959790))) (.n (.n (.l 107412561) (.l 105887303)) (.n (.l 104383704) (.l 102901456)))))) (.n (.n (.n (.n (.n (.l 101440256) (.l 99999805)) (.n (.l 98579808) (.l 97179975))) (.n (.n (.l 95800020) (.l 94439660)) (.n (.l 93098617) (.l 91776617)))) (.n (.n (.n (.l 90473390) (.l 89188668)) (.n (.l 87922189) (.l 86673694))) (.n (.n (.l 85442928) (.l 84229639)) (.n (.l 83033579) (.l 81854503))))) (.n (.n (.n (.n (.l 80692170) (.l 79546342)) (.n (.l 78416784) (.l 77303266))) (.n (.n (.l 76205560) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))))))
def invRPowHiT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l 1000000000) (.l 1014404545)) (.n (.l 1029016581) (.l 1043839097))) (.n (.n (.l 1058875124) (.l 1074127738)) (.n (.l 1089600059) (.l 1105295252)))) (.n (.n (.n (.l 1121216527) (.l 1137367141)) (.n (.l 1153750397) (.l 1170369646))) (.n (.n (.l 1187228288) (.l 1204329771)) (.n (.l 1221677593) (.l 1239275303))))) (.n (.n (.n (.n (.l 1257126500) (.l 1275234835)) (.n (.l 1293604012) (.l 1312237789))) (.n (.n (.l 1331139977) (.l 1350314443)) (.n (.l 1369765108) (.l 1389495951)))) (.n (.n (.n (.l 1409511008) (.l 1429814373)) (.n (.l 1450410198) (.l 1471302697))) (.n (.n (.l 1492496143) (.l 1513994871)) (.n (.l 1535803278) (.l 1557925825)))))) (.n (.n (.n (.n (.n (.l 1580367037) (.l 1603131505)) (.n (.l 1626223885) (.l 1649648900))) (.n (.n (.l 1673411342) (.l 1697516071)) (.n (.l 1721968017) (.l 1746772182)))) (.n (.n (.n (.l 1771933640) (.l 1797457538)) (.n (.l 1823349096) (.l 1849613610))) (.n (.n (.l 1876256452) (.l 1903283072)) (.n (.l 1930698998) (.l 1958509838))))) (.n (.n (.n (.n (.l 1986721281) (.l 2015339097)) (.n (.l 2044369139) (.l 2073817346))) (.n (.n (.l 2103689741) (.l 2133992434)) (.n (.l 2164731624) (.l 2195913598)))) (.n (.n (.n (.l 2227544734) (.l 2259631502)) (.n (.l 2292180465) (.l 2325198281))) (.n (.n (.l 2358691704) (.l 2392667584)) (.n (.l 2427132871) (.l 2462094615))))))) (.n (.n (.n (.n (.n (.n (.l 2497559967) (.l 2533536181)) (.n (.l 2570030616) (.l 2607050737))) (.n (.n (.l 2644604116) (.l 2682698434)) (.n (.l 2721341484) (.l 2760541169)))) (.n (.n (.n (.l 2800305508) (.l 2840642634)) (.n (.l 2881560798) (.l 2923068369))) (.n (.n (.l 2965173838) (.l 3007885817)) (.n (.l 3051213043) (.l 3095164378))))) (.n (.n (.n (.n (.l 3139748812) (.l 3184975464)) (.n (.l 3230853585) (.l 3277392560))) (.n (.n (.l 3324601908) (.l 3372491285)) (.n (.l 3421070486) (.l 3470349449)))) (.n (.n (.n (.l 3520338253) (.l 3571047123)) (.n (.l 3622486431) (.l 3674666699))) (.n (.n (.l 3727598600) (.l 3781292961)) (.n (.l 3835760764) (.l 3891013151)))))) (.n (.n (.n (.n (.n (.l 3947061424) (.l 4003917047)) (.n (.l 4061591649) (.l 4120097027))) (.n (.n (.l 4179445149) (.l 4239648153)) (.n (.l 4300718354) (.l 4362668244)))) (.n (.n (.n (.l 4425510494) (.l 4489257957)) (.n (.l 4553923674) (.l 4619520871))) (.n (.n (.l 4686062966) (.l 4753563569)) (.n (.l 4822036488) (.l 4891495728))))) (.n (.n (.n (.n (.l 4961955497) (.l 5033430206)) (.n (.l 5105934476) (.l 5179483137))) (.n (.n (.l 5254091233) (.l 5329774025)) (.n (.l 5406546993) (.l 5484425840)))) (.n (.n (.n (.l 5563426497) (.l 5643565122)) (.n (.l 5724858108) (.l 5807322082))) (.n (.n (.l 5890973912) (.l 5975830709)) (.n (.l 6061909829) (.l 6149228880)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 6237805722) (.l 6327658473)) (.n (.l 6418805512) (.l 6511265482))) (.n (.n (.l 6605057296) (.l 6700200138)) (.n (.l 6796713470) (.l 6894617032)))) (.n (.n (.n (.l 6993930851) (.l 7094675240)) (.n (.l 7196870806) (.l 7300538453))) (.n (.n (.l 7405699385) (.l 7512375112)) (.n (.l 7620587454) (.l 7730358546))))) (.n (.n (.n (.n (.l 7841710840) (.l 7954667114)) (.n (.l 8069250471) (.l 8185484349))) (.n (.n (.l 8303392523) (.l 8422999111)) (.n (.l 8544328577) (.l 8667405739)))) (.n (.n (.n (.l 8792255771) (.l 8918904211)) (.n (.l 9047376964) (.l 9177700309))) (.n (.n (.l 9309900902) (.l 9444005785)) (.n (.l 9580042387) (.l 9718038535)))))) (.n (.n (.n (.n (.n (.l 9858022454) (.l 10000022778)) (.n (.l 10144068552) (.l 10290189240))) (.n (.n (.l 10438414730) (.l 10588775340)) (.n (.l 10741301826) (.l 10896025387)))) (.n (.n (.n (.l 11052977670) (.l 11212190780)) (.n (.l 11373697282) (.l 11537530211))) (.n (.n (.l 11703723079) (.l 11872309880)) (.n (.l 12043325097) (.l 12216803710))))) (.n (.n (.n (.n (.l 12392781204) (.l 12571293573)) (.n (.l 12752377332) (.l 12936069520))) (.n (.n (.l 13122407710) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))))))
def sieveNumT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l 24000) (.l 21600)) (.n (.l 19440) (.l 17496))) (.n (.n (.l 15747) (.l 14173)) (.n (.l 12756) (.l 11481)))) (.n (.n (.n (.l 10333) (.l 9300)) (.n (.l 8370) (.l 7533))) (.n (.n (.l 6780) (.l 6102)) (.n (.l 5492) (.l 4943))))) (.n (.n (.n (.n (.l 4449) (.l 4005)) (.n (.l 3605) (.l 3245))) (.n (.n (.l 2921) (.l 2629)) (.n (.l 2367) (.l 2131)))) (.n (.n (.n (.l 1918) (.l 1727)) (.n (.l 1555) (.l 1400))) (.n (.n (.l 1260) (.l 1134)) (.n (.l 1021) (.l 919)))))) (.n (.n (.n (.n (.n (.l 828) (.l 746)) (.n (.l 672) (.l 605))) (.n (.n (.l 545) (.l 491)) (.n (.l 442) (.l 398)))) (.n (.n (.n (.l 359) (.l 324)) (.n (.l 292) (.l 263))) (.n (.n (.l 237) (.l 214)) (.n (.l 193) (.l 174))))) (.n (.n (.n (.n (.l 157) (.l 142)) (.n (.l 128) (.l 116))) (.n (.n (.l 105) (.l 95)) (.n (.l 86) (.l 78)))) (.n (.n (.n (.l 71) (.l 64)) (.n (.l 58) (.l 53))) (.n (.n (.l 48) (.l 44)) (.n (.l 40) (.l 36))))))) (.n (.n (.n (.n (.n (.n (.l 33) (.l 30)) (.n (.l 27) (.l 25))) (.n (.n (.l 23) (.l 21)) (.n (.l 19) (.l 18)))) (.n (.n (.n (.l 17) (.l 16)) (.n (.l 15) (.l 14))) (.n (.n (.l 13) (.l 12)) (.n (.l 11) (.l 10))))) (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))))) (.n (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))))) (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))))) (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))))) (.n (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))))) (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))))))) (.n (.n (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))))) (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))))) (.n (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))))) (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9)))) (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.l 9) (.l 9)) (.n (.l 9) (.l 9))) (.n (.n (.l 9) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))))
def errNumT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l 0) (.l 109000)) (.n (.l 90834) (.l 75695))) (.n (.n (.l 63080) (.l 52567)) (.n (.l 43806) (.l 36505)))) (.n (.n (.n (.l 30421) (.l 25351)) (.n (.l 21126) (.l 17605))) (.n (.n (.l 14671) (.l 12226)) (.n (.l 10189) (.l 8491))))) (.n (.n (.n (.n (.l 7076) (.l 5897)) (.n (.l 4915) (.l 4096))) (.n (.n (.l 3414) (.l 2845)) (.n (.l 2371) (.l 1976)))) (.n (.n (.n (.l 1647) (.l 1373)) (.n (.l 1145) (.l 955))) (.n (.n (.l 796) (.l 664)) (.n (.l 554) (.l 462)))))) (.n (.n (.n (.n (.n (.l 385) (.l 321)) (.n (.l 268) (.l 224))) (.n (.n (.l 187) (.l 156)) (.n (.l 130) (.l 109)))) (.n (.n (.n (.l 91) (.l 76)) (.n (.l 64) (.l 54))) (.n (.n (.l 45) (.l 38)) (.n (.l 32) (.l 27))))) (.n (.n (.n (.n (.l 23) (.l 20)) (.n (.l 17) (.l 15))) (.n (.n (.l 13) (.l 11)) (.n (.l 10) (.l 9)))) (.n (.n (.n (.l 8) (.l 7)) (.n (.l 6) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))))) (.n (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))) (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))) (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))))) (.n (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))) (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))) (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))))) (.n (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))) (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))))) (.n (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))))) (.n (.n (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5))) (.n (.n (.l 5) (.l 5)) (.n (.l 5) (.l 5)))) (.n (.n (.n (.l 5) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))))
def zNumT : NatTree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l 1000000) (.l 541246)) (.n (.l 527272) (.l 514771))) (.n (.n (.l 503499) (.l 493252)) (.n (.l 483861) (.l 475159)))) (.n (.n (.n (.l 467077) (.l 459469)) (.n (.l 452276) (.l 445431))) (.n (.n (.l 438854) (.l 432544)) (.n (.l 426415) (.l 420435))))) (.n (.n (.n (.n (.l 414623) (.l 408910)) (.n (.l 403301) (.l 397757))) (.n (.n (.l 392288) (.l 386883)) (.n (.l 381510) (.l 376186)))) (.n (.n (.n (.l 370881) (.l 365614)) (.n (.l 360356) (.l 355128))) (.n (.n (.l 349903) (.l 344704)) (.n (.l 339504) (.l 334325)))))) (.n (.n (.n (.n (.n (.l 329144) (.l 323983)) (.n (.l 318817) (.l 309779))) (.n (.n (.l 304493) (.l 299238)) (.n (.l 293988) (.l 288741)))) (.n (.n (.n (.l 283518) (.l 278296)) (.n (.l 273074) (.l 267873))) (.n (.n (.l 262671) (.l 257467)) (.n (.l 252260) (.l 247074))))) (.n (.n (.n (.n (.l 241886) (.l 236670)) (.n (.l 231499) (.l 226301))) (.n (.n (.l 221100) (.l 215920)) (.n (.l 210737) (.l 205552)))) (.n (.n (.n (.l 200365) (.l 195175)) (.n (.l 189983) (.l 184790))) (.n (.n (.l 179618) (.l 171599)) (.n (.l 166334) (.l 161079))))))) (.n (.n (.n (.n (.n (.n (.l 155807) (.l 151015)) (.n (.l 148145) (.l 145350))) (.n (.n (.l 143373) (.l 143373)) (.n (.l 143373) (.l 140974)))) (.n (.n (.n (.l 138604) (.l 138297)) (.n (.l 138297) (.l 138297))) (.n (.n (.l 138297) (.l 136426)) (.n (.l 135883) (.l 135883))))) (.n (.n (.n (.n (.l 135883) (.l 135883)) (.n (.l 135883) (.l 134426))) (.n (.n (.l 132965) (.l 131505)) (.n (.l 130050) (.l 128606)))) (.n (.n (.n (.l 127176) (.l 125761)) (.n (.l 124364) (.l 122988))) (.n (.n (.l 121634) (.l 120303)) (.n (.l 118996) (.l 117666)))))) (.n (.n (.n (.n (.n (.l 116409) (.l 115180)) (.n (.l 113977) (.l 112810))) (.n (.n (.l 111706) (.l 110630)) (.n (.l 109591) (.l 108599)))) (.n (.n (.n (.l 107689) (.l 106749)) (.n (.l 105838) (.l 104966))) (.n (.n (.l 104124) (.l 103312)) (.n (.l 102604) (.l 101848))))) (.n (.n (.n (.n (.l 101126) (.l 100436)) (.n (.l 99777) (.l 99147))) (.n (.n (.l 98619) (.l 98047)) (.n (.l 97504) (.l 96991)))) (.n (.n (.n (.l 96508) (.l 96038)) (.n (.l 95614) (.l 95221))) (.n (.n (.l 94858) (.l 94531)) (.n (.l 94259) (.l 94018)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 93813) (.l 93650)) (.n (.l 93552) (.l 93431))) (.n (.n (.l 93327) (.l 93238)) (.n (.l 93159) (.l 93068)))) (.n (.n (.n (.l 93034) (.l 92937)) (.n (.l 92818) (.l 92702))) (.n (.n (.l 92589) (.l 92444)) (.n (.l 92352) (.l 92192))))) (.n (.n (.n (.n (.l 91997) (.l 91802)) (.n (.l 91640) (.l 91450))) (.n (.n (.l 91241) (.l 91020)) (.n (.l 90768) (.l 90523)))) (.n (.n (.n (.l 90363) (.l 90192)) (.n (.l 89978) (.l 89765))) (.n (.n (.l 89560) (.l 89362)) (.n (.l 89230) (.l 89078)))))) (.n (.n (.n (.n (.n (.l 88922) (.l 88773)) (.n (.l 88630) (.l 88493))) (.n (.n (.l 88393) (.l 88299)) (.n (.l 88211) (.l 88128)))) (.n (.n (.n (.l 88050) (.l 87977)) (.n (.l 87909) (.l 87845))) (.n (.n (.l 87784) (.l 87728)) (.n (.l 87674) (.l 87624))))) (.n (.n (.n (.n (.l 87578) (.l 87534)) (.n (.l 87492) (.l 87452))) (.n (.n (.l 87416) (.l 69511)) (.n (.l 68158) (.l 66895)))) (.n (.n (.n (.l 65711) (.l 64594)) (.n (.l 63539) (.l 62537))) (.n (.n (.l 61583) (.l 60667)) (.n (.l 59788) (.l 58938))))))) (.n (.n (.n (.n (.n (.n (.l 58118) (.l 57321)) (.n (.l 56545) (.l 55785))) (.n (.n (.l 55043) (.l 54311)) (.n (.l 53594) (.l 52885)))) (.n (.n (.n (.l 52187) (.l 51494)) (.n (.l 50809) (.l 50129))) (.n (.n (.l 49453) (.l 48781)) (.n (.l 48111) (.l 47444))))) (.n (.n (.n (.n (.l 46780) (.l 46118)) (.n (.l 45457) (.l 44796))) (.n (.n (.l 44139) (.l 43484)) (.n (.l 42829) (.l 41992)))) (.n (.n (.n (.l 41324) (.l 40657)) (.n (.l 39993) (.l 39329))) (.n (.n (.l 38667) (.l 38003)) (.n (.l 37340) (.l 36676)))))) (.n (.n (.n (.n (.n (.l 36014) (.l 35349)) (.n (.l 34683) (.l 34015))) (.n (.n (.l 33346) (.l 32675)) (.n (.l 32006) (.l 31333)))) (.n (.n (.n (.l 30659) (.l 29982)) (.n (.l 29302) (.l 28622))) (.n (.n (.l 27939) (.l 27254)) (.n (.l 26583) (.l 26583))))) (.n (.n (.n (.n (.l 26583) (.l 26583)) (.n (.l 26583) (.l 26583))) (.n (.n (.l 26583) (.l 26583)) (.n (.l 26583) (.l 26583)))) (.n (.n (.n (.l 26583) (.l 26583)) (.n (.l 26583) (.l 26583))) (.n (.n (.l 26583) (.l 26583)) (.n (.l 26583) (.l 26583))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.l 26583) (.l 26583)) (.n (.l 26583) (.l 26583))) (.n (.n (.l 26583) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))))
def exc0T : NatTree := (.n (.n (.n (.n (.n (.n (.n (.l 9375) (.l 9182)) (.n (.l 8991) (.l 8802))) (.n (.n (.l 8615) (.l 8430)) (.n (.l 8246) (.l 8065)))) (.n (.n (.n (.l 7885) (.l 7707)) (.n (.l 7531) (.l 7356))) (.n (.n (.l 7184) (.l 7013)) (.n (.l 6843) (.l 6676))))) (.n (.n (.n (.n (.l 6510) (.l 6346)) (.n (.l 6183) (.l 6022))) (.n (.n (.l 5863) (.l 5705)) (.n (.l 5549) (.l 5394)))) (.n (.n (.n (.l 5241) (.l 5089)) (.n (.l 4939) (.l 4790))) (.n (.n (.l 4643) (.l 4497)) (.n (.l 4353) (.l 4210)))))) (.n (.n (.n (.n (.n (.l 4069) (.l 3929)) (.n (.l 3627) (.l 3491))) (.n (.n (.l 3357) (.l 3224)) (.n (.l 3092) (.l 2962)))) (.n (.n (.n (.l 2833) (.l 2705)) (.n (.l 2579) (.l 2454))) (.n (.n (.l 2330) (.l 2207)) (.n (.l 2086) (.l 1966))))) (.n (.n (.n (.n (.l 1846) (.l 1729)) (.n (.l 1612) (.l 1496))) (.n (.n (.l 1382) (.l 1269)) (.n (.l 1157) (.l 1046)))) (.n (.n (.n (.l 936) (.l 827)) (.n (.l 719) (.l 613))) (.n (.n (.l 388) (.l 285)) (.n (.l 183) (.l 81))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))
def exc1T : NatTree := (.n (.n (.n (.n (.n (.n (.n (.l 8749) (.l 8562)) (.n (.l 8377) (.l 8194))) (.n (.n (.l 8013) (.l 7834)) (.n (.l 7657) (.l 7481)))) (.n (.n (.n (.l 7307) (.l 7135)) (.n (.l 6964) (.l 6796))) (.n (.n (.l 6628) (.l 6463)) (.n (.l 6299) (.l 6137))))) (.n (.n (.n (.n (.l 5976) (.l 5818)) (.n (.l 5660) (.l 5504))) (.n (.n (.l 5350) (.l 5197)) (.n (.l 5046) (.l 4896)))) (.n (.n (.n (.l 4748) (.l 4601)) (.n (.l 4456) (.l 4312))) (.n (.n (.l 4170) (.l 4029)) (.n (.l 3889) (.l 3751)))))) (.n (.n (.n (.n (.n (.l 3614) (.l 3479)) (.n (.l 3270) (.l 3138))) (.n (.n (.l 3007) (.l 2878)) (.n (.l 2750) (.l 2623)))) (.n (.n (.n (.l 2497) (.l 2373)) (.n (.l 2250) (.l 2128))) (.n (.n (.l 2007) (.l 1888)) (.n (.l 1770) (.l 1652))))) (.n (.n (.n (.n (.l 1536) (.l 1422)) (.n (.l 1308) (.l 1196))) (.n (.n (.l 1084) (.l 974)) (.n (.l 865) (.l 757)))) (.n (.n (.n (.l 650) (.l 544)) (.n (.l 439) (.l 335))) (.n (.n (.l 200) (.l 99)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))
def exc2T : NatTree := (.n (.n (.n (.n (.n (.n (.n (.l 8499) (.l 8314)) (.n (.l 8132) (.l 7952))) (.n (.n (.l 7773) (.l 7596)) (.n (.l 7421) (.l 7248)))) (.n (.n (.n (.l 7076) (.l 6906)) (.n (.l 6738) (.l 6572))) (.n (.n (.l 6407) (.l 6244)) (.n (.l 6082) (.l 5922))))) (.n (.n (.n (.n (.l 5763) (.l 5607)) (.n (.l 5451) (.l 5298))) (.n (.n (.l 5145) (.l 4995)) (.n (.l 4845) (.l 4698)))) (.n (.n (.n (.l 4552) (.l 4407)) (.n (.l 4263) (.l 4121))) (.n (.n (.l 3981) (.l 3842)) (.n (.l 3704) (.l 3568)))))) (.n (.n (.n (.n (.n (.l 3433) (.l 3299)) (.n (.l 3134) (.l 3003))) (.n (.n (.l 2874) (.l 2746)) (.n (.l 2619) (.l 2494)))) (.n (.n (.n (.l 2369) (.l 2246)) (.n (.l 2124) (.l 2004))) (.n (.n (.l 1884) (.l 1766)) (.n (.l 1649) (.l 1533))))) (.n (.n (.n (.n (.l 1418) (.l 1305)) (.n (.l 1192) (.l 1081))) (.n (.n (.l 971) (.l 861)) (.n (.l 753) (.l 646)))) (.n (.n (.n (.l 540) (.l 436)) (.n (.l 332) (.l 229))) (.n (.n (.l 113) (.l 13)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))
def exc3T : NatTree := (.n (.n (.n (.n (.n (.n (.n (.l 8365) (.l 8182)) (.n (.l 8001) (.l 7822))) (.n (.n (.l 7644) (.l 7469)) (.n (.l 7295) (.l 7123)))) (.n (.n (.n (.l 6953) (.l 6784)) (.n (.l 6617) (.l 6452))) (.n (.n (.l 6288) (.l 6126)) (.n (.l 5965) (.l 5807))))) (.n (.n (.n (.n (.l 5649) (.l 5494)) (.n (.l 5339) (.l 5187))) (.n (.n (.l 5036) (.l 4886)) (.n (.l 4738) (.l 4591)))) (.n (.n (.n (.l 4446) (.l 4302)) (.n (.l 4160) (.l 4019))) (.n (.n (.l 3880) (.l 3742)) (.n (.l 3605) (.l 3470)))))) (.n (.n (.n (.n (.n (.l 3336) (.l 3203)) (.n (.l 3061) (.l 2931))) (.n (.n (.l 2802) (.l 2675)) (.n (.l 2549) (.l 2424)))) (.n (.n (.n (.l 2300) (.l 2178)) (.n (.l 2057) (.l 1937))) (.n (.n (.l 1818) (.l 1700)) (.n (.l 1584) (.l 1469))))) (.n (.n (.n (.n (.l 1355) (.l 1242)) (.n (.l 1130) (.l 1019))) (.n (.n (.l 909) (.l 801)) (.n (.l 693) (.l 587)))) (.n (.n (.n (.l 482) (.l 377)) (.n (.l 274) (.l 172))) (.n (.n (.l 66) (.l 0)) (.n (.l 0) (.l 0))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))) (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))))))))

def expLo (k : Nat) : Nat := expLoT.get 9 k
def expHi (k : Nat) : Nat := expHiT.get 9 k
def rPowLo (d : Nat) : Nat := rPowLoT.get 8 d
def rPowHi (d : Nat) : Nat := rPowHiT.get 8 d
def invRPowHi (d : Nat) : Nat := invRPowHiT.get 8 d
def sieveNum (j : Nat) : Nat := sieveNumT.get 9 j
def errNum (L : Nat) : Nat := errNumT.get 9 L
def zNum (m : Nat) : Nat := zNumT.get 9 m

def dzList : List Nat := [458754, 13974, 12501, 11272, 10247, 9391, 8702, 8082, 7608, 7193, 6845, 6577, 6310, 6129, 5980, 5812, 5713, 5609, 5544, 5469, 5405, 5373, 5324, 5305, 5267, 5258, 5228, 5225, 5199, 5200, 5179, 5181, 5161, 5166, 9038, 5286, 5255, 5250, 5247, 5223, 5222, 5222, 5201, 5202, 5204, 5207, 5186, 5188, 5216, 5171, 5198, 5201, 5180, 5183, 5185, 5187, 5190, 5192, 5193, 5172, 8019, 5265, 5255, 5272, 4792, 2870, 2795, 1977, 0, 0, 2399, 2370, 307, 0, 0, 0, 1871, 543, 0, 0, 0, 0, 1457, 1461, 1460, 1455, 1444, 1430, 1415, 1397, 1376, 1354, 1331, 1307, 1330, 1257, 1229, 1203, 1167, 1104, 1076, 1039, 992, 910, 940, 911, 872, 842, 812, 708, 756, 722, 690, 659, 630, 528, 572, 543, 513, 483, 470, 424, 393, 363, 327, 272, 241, 205, 163, 98, 121, 104, 89, 79, 91, 34, 97, 119, 116, 113, 145, 92, 160, 195, 195, 162, 190, 209, 221, 252, 245, 160, 171, 214, 213, 205, 198, 132, 152, 156, 149, 143, 137, 100, 94, 88, 83, 78, 73, 68, 64, 61, 56, 54, 50, 46, 44, 42, 40, 36, 17905, 1353, 1263, 1184, 1117, 1055, 1002, 954, 916, 879, 850, 820, 797, 776, 760, 742, 732, 717, 709, 698, 693, 685, 680, 676, 672, 670, 667, 664, 662, 661, 661, 657, 655, 655, 837, 668, 667, 664, 664, 662, 664, 663, 664, 662, 665, 666, 668, 669, 671, 669, 673, 674, 677, 680, 680, 683, 685, 671, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rPowHiList : List Nat := [1000000000, 985800000, 971801640, 958002057, 944398428, 930987971, 917767942, 904735638, 891888392, 879223577, 866738603, 854430915, 842297997, 830337366, 818546576, 806923215, 795464906, 784169305, 773034101, 762057017, 751235808, 740568260, 730052191, 719685450, 709465917, 699391501, 689460142, 679669808, 670018497, 660504235, 651125075, 641879099, 632764416, 623779162, 614921498, 606189613, 597581721, 589096061, 580730897, 572484519, 564355239, 556341395, 548441348, 540653481, 532976202, 525407940, 517947148, 510592299, 503341889, 496194435, 489148475, 482202567, 475355291, 468605246, 461951052, 455391348, 448924791, 442550059, 436265849, 430070874, 423963868, 417943582, 412008784, 406158260, 400390813, 394705264, 389100450, 383575224, 378128456, 372759032, 367465854, 362247839, 357103920, 352033045, 347034176, 342106291, 337248382, 332459455, 327738531, 323084644, 318496843, 313974188, 309515755, 305120632, 300787920, 296516732, 292306195, 288155448, 284063641, 280029938, 276053513, 272133554, 268269258, 264459835, 260704506, 257002503, 253353068, 249755455, 246208928, 242712762, 239266241, 235868661, 232519327, 229217553, 225962664, 222753995, 219590889, 216472699, 213398787, 210368525, 207381292, 204436478, 201533481, 198671706, 195850568, 193069490, 190327904, 187625248, 184960970, 182334525, 179745375, 177192991, 174676851, 172196440, 169751251, 167340784, 164964545, 162622049, 160312816, 158036375, 155792259, 153580009, 151399173, 149249305, 147129965, 145040720, 142981142, 140950810, 138949309, 136976229, 135031167, 133113725, 131223511, 129360138, 127523225, 125712396, 123927280, 122167513, 120432735, 118722591, 117036731, 115374810, 113736488, 112121430, 110529306, 108959790, 107412561, 105887303, 104383704, 102901456, 101440256, 99999805, 98579808, 97179975, 95800020, 94439660, 93098617, 91776617, 90473390, 89188668, 87922189, 86673694, 85442928, 84229639, 83033579, 81854503, 80692170, 79546342, 78416784, 77303266]

def tierOf (ℓ : Nat) : Nat :=
  if 260 ≤ ℓ then 3 else if 150 ≤ ℓ then 2 else if 71 ≤ ℓ then 1 else 0

def expFacTier (t : Nat) : Nat :=
  match t with
  | 0 => 180330
  | 1 => 179023
  | 2 => 178529
  | _ => 178255

def c12Val (t k : Nat) : Nat :=
  if k < 34 then
    match t with | 0 => 19374 | 1 => 18748 | 2 => 18498 | _ => 18364
  else if k < 60 then
    match t with | 0 => 19144 | 1 => 18643 | 2 => 18452 | _ => 18349
  else
    match t with | 0 => 18928 | 1 => 18585 | 2 => 18427 | _ => 18340

def excNum (t k : Nat) : Nat :=
  if k ≤ 68 then
    match t with
    | 0 => exc0T.get 7 k
    | 1 => exc1T.get 7 k
    | 2 => exc2T.get 7 k
    | _ => exc3T.get 7 k
  else if k ≤ 74 then
    match t with
    | 0 => 254
    | 1 => 0
    | 2 => 0
    | _ => 0
  else if k ≤ 80 then
    match t with
    | 0 => 611
    | 1 => 249
    | 2 => 106
    | _ => 28
  else
    match t with
    | 0 => 959
    | 1 => 641
    | 2 => 520
    | _ => 455

def eScaled (ℓ L : Nat) : Nat :=
  let k := L - ℓ
  if k < 180 then excNum (tierOf ℓ) k * 100 else sieveNum (k - 180)

-- Fast tail-recursive list walk matching sum over ℓ ∈ [a, a + len - 1] with weight from list
def sumListAux (f : Nat → Nat) : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | _, _, 0, acc => acc
  | w :: ws, idx, n + 1, acc => sumListAux f ws (idx + 1) n (acc + w * f idx)

def checkListMatches (f : Nat → Nat) : List Nat → Nat → Bool
  | [], _ => true
  | w :: ws, idx => decide (w = f idx) && checkListMatches f ws (idx + 1)

theorem check_dzList : checkListMatches (fun ℓ => zNum (ℓ - 1) - zNum ℓ) dzList 1 = true := by
  decide +kernel

theorem check_dzList_len : dzList.length = 260 := by decide +kernel

theorem check_rPowHiList : checkListMatches rPowHi rPowHiList 0 = true := by
  decide +kernel

theorem check_rPowHiList_len : rPowHiList.length = 180 := by decide +kernel

theorem check_expLo_step : checkAll (fun k =>
    if k < 260 then decide (expLo (k + 1) * 100000000 ≤ expLo k * 101005016) else true) 0 9 = true := by
  decide +kernel

theorem check_expHi_step : checkAll (fun k =>
    if k < 260 then decide (expHi k * 101005017 ≤ expHi (k + 1) * 100000000) else true) 0 9 = true := by
  decide +kernel

theorem check_rPowLo_step : checkAll (fun d =>
    if d < 180 then decide (rPowLo (d + 1) * 10000 ≤ rPowLo d * 9858) else true) 0 8 = true := by
  decide +kernel

theorem check_rPowHi_step : checkAll (fun d =>
    if d < 180 then decide (rPowHi d * 9858 ≤ rPowHi (d + 1) * 10000) else true) 0 8 = true := by
  decide +kernel

theorem check_invRPowHi_step : checkAll (fun d =>
    if d < 180 then decide (invRPowHi d * 10000 ≤ invRPowHi (d + 1) * 9858) else true) 0 8 = true := by
  decide +kernel

theorem check_sieve_step : checkAll (fun j =>
    if j < 260 then decide (sieveNum j * 9 ≤ sieveNum (j + 1) * 10) else true) 0 9 = true := by
  decide +kernel

theorem check_err_step : checkAll (fun L =>
    if 1 ≤ L ∧ L < 440 then decide (errNum L * 5 ≤ errNum (L + 1) * 6) else true) 0 9 = true := by
  decide +kernel

theorem check_zNum_mono : checkAll (fun m =>
    if m < 260 then decide (0 < zNum (m + 1) ∧ zNum (m + 1) ≤ zNum m) else true) 0 9 = true := by
  decide +kernel

theorem check_exc_69 : checkAll (fun k =>
    if k ≤ 68 then
      decide (c12Val 0 k * 100000000 * 1000000000 ≤ (10000 + excNum 0 k) * expLo k * 999999999) &&
      decide (c12Val 1 k * 100000000 * 1000000000 ≤ (10000 + excNum 1 k) * expLo k * 999999999) &&
      decide (c12Val 2 k * 100000000 * 1000000000 ≤ (10000 + excNum 2 k) * expLo k * 999999999) &&
      decide (c12Val 3 k * 100000000 * 1000000000 ≤ (10000 + excNum 3 k) * expLo k * 999999999)
    else true) 0 7 = true := by
  decide +kernel

theorem check_condA_fin :
    sumTree (fun ℓ =>
      if 1 ≤ ℓ ∧ ℓ ≤ 260 then
        3155 * (zNum (ℓ - 1) - zNum ℓ) * expFacTier (tierOf ℓ) * (186439 * expHi (ℓ - 1) + 100000)
      else 0) 0 9 = 17084416539051764957795589665 := by
  decide +kernel

def condBLoOk (L : Nat) : Bool :=
  if 1 ≤ L ∧ L ≤ 260 then
    let s := sumListAux (fun ℓ => eScaled ℓ L) dzList 1 L 0
    decide (errNum L * 1000000 + s ≤ zNum L * 1000000)
  else true

def condBMidOk (L : Nat) : Bool :=
  if 261 ≤ L ∧ L ≤ 440 then
    let s1 := sumListAux (fun ℓ => eScaled ℓ L) dzList 1 260 0 * 10000000000000
    let s2 := sumListAux (fun ℓ => eScaled ℓ L) rPowHiList 261 (L - 260) 0 * (zNum 260 * 142)
    decide (errNum L * 10000000000000000000 + s1 + s2 ≤ zNum 260 * rPowLo (L - 260) * 10000000000)
  else true

theorem check_condB_lo_0 : checkAll condBLoOk 1 6 = true := by decide +kernel
theorem check_condB_lo_1 : checkAll condBLoOk 65 6 = true := by decide +kernel
theorem check_condB_lo_2 : checkAll condBLoOk 129 6 = true := by decide +kernel
theorem check_condB_lo_3 : checkAll condBLoOk 193 7 = true := by decide +kernel

theorem check_condB_mid_0 : checkAll condBMidOk 261 5 = true := by decide +kernel
theorem check_condB_mid_1 : checkAll condBMidOk 293 5 = true := by decide +kernel
theorem check_condB_mid_2 : checkAll condBMidOk 325 5 = true := by decide +kernel
theorem check_condB_mid_3 : checkAll condBMidOk 357 5 = true := by decide +kernel
theorem check_condB_mid_4 : checkAll condBMidOk 389 5 = true := by decide +kernel
theorem check_condB_mid_5 : checkAll condBMidOk 421 5 = true := by decide +kernel

theorem check_near_inf :
    sumTree (fun k => if k < 180 then invRPowHi k * excNum 3 k else 0) 0 8 = 625302348747107 := by
  decide +kernel

theorem check_P2_440 :
    sumTree (fun ℓ => if 1 ≤ ℓ ∧ ℓ ≤ 260 then (zNum (ℓ - 1) - zNum ℓ) * sieveNum (260 - ℓ) else 0) 0 9 = 24544608 := by
  decide +kernel


theorem check_vals :
    expLo 0 = 100000000 ∧ expHi 0 = 100000000 ∧
    rPowLo 0 = 1000000000 ∧ rPowHi 0 = 1000000000 ∧ invRPowHi 0 = 1000000000 ∧
    sieveNum 0 = 24000 ∧ errNum 1 = 109000 ∧ zNum 0 = 1000000 ∧ zNum 260 = 26583 ∧
    expLo 34 = 140494705 ∧ expLo 60 = 182211763 ∧ expLo 69 = 199371408 ∧ expLo 70 = 201375122 ∧
    expLo 149 = 443708921 ∧ expLo 180 = 604963732 ∧ expLo 259 = 1332974136 ∧
    expHi 69 = 199371636 ∧ expHi 75 = 211700096 ∧ expHi 81 = 224790904 ∧ expHi 260 = 1346375371 ∧
    rPowLo 180 = 76205498 ∧ invRPowHi 180 = 13122407710 := by
  decide +kernel

end Cert

/- ### Section 4: Certificate Bridges to Real Bounds -/

lemma checkAll_true {f : ℕ → Bool} {lo d i : ℕ} (h : Cert.checkAll f lo d = true)
    (h1 : lo ≤ i) (h2 : i < lo + 2 ^ d) : f i = true := by
  induction d generalizing lo with
  | zero =>
    simp only [Cert.checkAll, pow_zero] at h h2
    have hi : i = lo := by omega
    subst hi; exact h
  | succ d ih =>
    simp only [Cert.checkAll, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    rw [pow_succ, mul_two] at h2
    by_cases hmid : i < lo + 2 ^ d
    · exact ih h.1 h1 hmid
    · exact ih h.2 (by omega) (by omega)

lemma sumTree_eq (f : ℕ → ℕ) (lo d : ℕ) :
    Cert.sumTree f lo d = ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i := by
  induction d generalizing lo with
  | zero =>
    simp only [Cert.sumTree, pow_zero]
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ d ih =>
    simp only [Cert.sumTree, Nat.shiftLeft_eq, one_mul]
    rw [ih lo, ih (lo + 2 ^ d)]
    have hsplit : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_union]
      rw [pow_succ, mul_two]; omega
    have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d)) (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]

lemma sumListAux_eq {f w : ℕ → ℕ} {ws : List ℕ} {idx n acc : ℕ}
    (hm : Cert.checkListMatches w ws idx = true) (hlen : n ≤ ws.length) :
    Cert.sumListAux f ws idx n acc = acc + ∑ i ∈ Finset.Ico idx (idx + n), w i * f i := by
  induction ws generalizing idx n acc with
  | nil =>
    simp only [List.length_nil] at hlen
    have hn : n = 0 := by omega
    subst hn; simp [Cert.sumListAux]
  | cons a tl ih =>
    cases n with
    | zero => simp [Cert.sumListAux]
    | succ k =>
      simp only [Cert.checkListMatches, Bool.and_eq_true, decide_eq_true_eq] at hm
      simp only [List.length_cons] at hlen
      simp only [Cert.sumListAux]
      rw [ih (idx := idx + 1) (n := k) (acc := acc + a * f idx) hm.2 (by omega)]
      have hsplit : Finset.Ico idx (idx + (k + 1)) = insert idx (Finset.Ico (idx + 1) (idx + 1 + k)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), hm.1]
      omega

lemma expLo_le_exp {k : ℕ} (hk : k ≤ 260) :
    (Cert.expLo k : ℝ) / 100000000 ≤ Real.exp ((k : ℝ) / 100) := by
  induction k with
  | zero =>
    rw [Cert.check_vals.1]; norm_num
  | succ j ih =>
    have hstep := checkAll_true Cert.check_expLo_step (Nat.zero_le j) (by omega)
    simp only [show j < 260 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    have hstepR : (Cert.expLo (j + 1) : ℝ) * 100000000 ≤ (Cert.expLo j : ℝ) * 101005016 := by
      exact_mod_cast hstep
    have he1 := exp_one_hundredth_bounds.1
    have hadd : ((j + 1 : ℕ) : ℝ) / 100 = (j : ℝ) / 100 + 1 / 100 := by push_cast; ring
    rw [hadd, Real.exp_add]
    have h1 : (Cert.expLo (j + 1) : ℝ) / 100000000 ≤
        ((Cert.expLo j : ℝ) / 100000000) * (101005016 / 100000000 : ℝ) := by linarith
    have h2 : ((Cert.expLo j : ℝ) / 100000000) * (101005016 / 100000000 : ℝ) ≤
        Real.exp ((j : ℝ) / 100) * Real.exp (1 / 100) :=
      mul_le_mul (ih (by omega)) he1 (by norm_num) (Real.exp_pos _).le
    exact h1.trans h2

lemma exp_le_expHi {k : ℕ} (hk : k ≤ 260) :
    Real.exp ((k : ℝ) / 100) ≤ (Cert.expHi k : ℝ) / 100000000 := by
  induction k with
  | zero =>
    rw [Cert.check_vals.2.1]; norm_num
  | succ j ih =>
    have hstep := checkAll_true Cert.check_expHi_step (Nat.zero_le j) (by omega)
    simp only [show j < 260 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    have hstepR : (Cert.expHi j : ℝ) * 101005017 ≤ (Cert.expHi (j + 1) : ℝ) * 100000000 := by
      exact_mod_cast hstep
    have he2 := exp_one_hundredth_bounds.2
    have hadd : ((j + 1 : ℕ) : ℝ) / 100 = (j : ℝ) / 100 + 1 / 100 := by push_cast; ring
    rw [hadd, Real.exp_add]
    have h1 : Real.exp ((j : ℝ) / 100) * Real.exp (1 / 100) ≤
        ((Cert.expHi j : ℝ) / 100000000) * (101005017 / 100000000 : ℝ) :=
      mul_le_mul (ih (by omega)) he2 (Real.exp_pos _).le (by positivity)
    have h2 : ((Cert.expHi j : ℝ) / 100000000) * (101005017 / 100000000 : ℝ) ≤
        (Cert.expHi (j + 1) : ℝ) / 100000000 := by linarith
    exact h1.trans h2

lemma rPowLo_le {d : ℕ} (hd : d ≤ 180) :
    (Cert.rPowLo d : ℝ) / 1000000000 ≤ (9858 / 10000 : ℝ) ^ d := by
  induction d with
  | zero => rw [Cert.check_vals.2.2.1]; norm_num
  | succ j ih =>
    have hstep := checkAll_true Cert.check_rPowLo_step (Nat.zero_le j) (by omega)
    simp only [show j < 180 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    have hstepR : (Cert.rPowLo (j + 1) : ℝ) * 10000 ≤ (Cert.rPowLo j : ℝ) * 9858 := by
      exact_mod_cast hstep
    rw [pow_succ]
    have h1 : (Cert.rPowLo (j + 1) : ℝ) / 1000000000 ≤
        ((Cert.rPowLo j : ℝ) / 1000000000) * (9858 / 10000 : ℝ) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num))

lemma rPowHi_ge {d : ℕ} (hd : d ≤ 180) :
    (9858 / 10000 : ℝ) ^ d ≤ (Cert.rPowHi d : ℝ) / 1000000000 := by
  induction d with
  | zero => rw [Cert.check_vals.2.2.2.1]; norm_num
  | succ j ih =>
    have hstep := checkAll_true Cert.check_rPowHi_step (Nat.zero_le j) (by omega)
    simp only [show j < 180 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    have hstepR : (Cert.rPowHi j : ℝ) * 9858 ≤ (Cert.rPowHi (j + 1) : ℝ) * 10000 := by
      exact_mod_cast hstep
    rw [pow_succ]
    have h1 : (9858 / 10000 : ℝ) ^ j * (9858 / 10000 : ℝ) ≤
        ((Cert.rPowHi j : ℝ) / 1000000000) * (9858 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)
    linarith

lemma invRPowHi_ge {d : ℕ} (hd : d ≤ 180) :
    (10000 / 9858 : ℝ) ^ d ≤ (Cert.invRPowHi d : ℝ) / 1000000000 := by
  induction d with
  | zero => rw [Cert.check_vals.2.2.2.2.1]; norm_num
  | succ j ih =>
    have hstep := checkAll_true Cert.check_invRPowHi_step (Nat.zero_le j) (by omega)
    simp only [show j < 180 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    have hstepR : (Cert.invRPowHi j : ℝ) * 10000 ≤ (Cert.invRPowHi (j + 1) : ℝ) * 9858 := by
      exact_mod_cast hstep
    rw [pow_succ]
    have h1 : (10000 / 9858 : ℝ) ^ j * (10000 / 9858 : ℝ) ≤
        ((Cert.invRPowHi j : ℝ) / 1000000000) * (10000 / 9858 : ℝ) :=
      mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)
    linarith

lemma sieveNum_ge {j : ℕ} (hj : j ≤ 260) :
    (24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ j ≤ (Cert.sieveNum j : ℝ) / 1000000 := by
  induction j with
  | zero => rw [Cert.check_vals.2.2.2.2.2.1]; norm_num
  | succ k ih =>
    have hstep := checkAll_true Cert.check_sieve_step (Nat.zero_le k) (by omega)
    simp only [show k < 260 by omega, ↓reduceIte, decide_eq_true_eq] at hstep
    have hstepR : (Cert.sieveNum k : ℝ) * 9 ≤ (Cert.sieveNum (k + 1) : ℝ) * 10 := by
      exact_mod_cast hstep
    rw [pow_succ]
    have h1 : (24 / 1000 : ℝ) * ((9 / 10 : ℝ) ^ k * (9 / 10 : ℝ)) =
        ((24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ k) * (9 / 10 : ℝ) := by ring
    rw [h1]
    have h2 : ((24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ k) * (9 / 10 : ℝ) ≤
        ((Cert.sieveNum k : ℝ) / 1000000) * (9 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)
    linarith

lemma errNum_ge {L : ℕ} (hL1 : 1 ≤ L) (hL2 : L ≤ 440) :
    (109 / 1000 : ℝ) * (5 / 6 : ℝ) ^ (L - 1) ≤ (Cert.errNum L : ℝ) / 1000000 := by
  induction L, hL1 using Nat.le_induction with
  | base =>
    rw [Cert.check_vals.2.2.2.2.2.2.1]; norm_num
  | succ k hk ih =>
    have hstep := checkAll_true Cert.check_err_step (Nat.zero_le k) (by omega)
    simp only [show 1 ≤ k ∧ k < 440 by omega, and_self, ↓reduceIte, decide_eq_true_eq] at hstep
    have hstepR : (Cert.errNum k : ℝ) * 5 ≤ (Cert.errNum (k + 1) : ℝ) * 6 := by
      exact_mod_cast hstep
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    have h1 : (109 / 1000 : ℝ) * ((5 / 6 : ℝ) ^ (k - 1) * (5 / 6 : ℝ)) =
        ((109 / 1000 : ℝ) * (5 / 6 : ℝ) ^ (k - 1)) * (5 / 6 : ℝ) := by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0 : ℝ) ≤ 5 / 6)
    linarith

lemma zNum_step {m : ℕ} (hm : m < 260) :
    0 < Cert.zNum (m + 1) ∧ Cert.zNum (m + 1) ≤ Cert.zNum m := by
  have h := checkAll_true Cert.check_zNum_mono (Nat.zero_le m) (by omega)
  simp only [hm, ↓reduceIte, decide_eq_true_eq] at h
  exact h

/- ### Section 5: Grid `tP`, `tL`, Tier Bounds, and Universal Window Excess Bound -/

noncomputable def tR (ℓ : ℕ) : ℝ := R1 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100))

lemma tP_ge_125M {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) : 125000000 ≤ tP ℓ := by
  have hR1_pos : 0 < R1 := lt_trans (by norm_num) R1_bounds.1
  have htR : R1 ≤ tR ℓ := le_mul_of_one_le_right hR1_pos.le (Real.one_le_exp (by positivity))
  have hexp : (125000000 : ℝ) ≤ Real.exp (tR ℓ) := by
    calc (125000000 : ℝ) = Real.exp R1 := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (tR ℓ) := Real.exp_le_exp.mpr htR
  have hceil : Real.exp (tR ℓ) ≤ (tP ℓ : ℝ) := Nat.le_ceil _
  exact_mod_cast hexp.trans hceil

lemma log_tP_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    tR ℓ ≤ Real.log (tP ℓ : ℝ) ∧
    Real.log (tP ℓ : ℝ) ≤ tR ℓ + 1 / 125000000 ∧
    Real.log (tP ℓ : ℝ) ≤ tR ℓ * (1 + 1 / ((125000000 : ℝ) * R1)) := by
  have hR1_pos : 0 < R1 := lt_trans (by norm_num) R1_bounds.1
  have htR : R1 ≤ tR ℓ := le_mul_of_one_le_right hR1_pos.le (Real.one_le_exp (by positivity))
  have hexp_ge : (125000000 : ℝ) ≤ Real.exp (tR ℓ) := by
    calc (125000000 : ℝ) = Real.exp R1 := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (tR ℓ) := Real.exp_le_exp.mpr htR
  have hlo : tR ℓ ≤ Real.log (tP ℓ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) (tP_ge_125M hℓ))]
    exact Nat.le_ceil _
  have hhi1 : Real.log (tP ℓ : ℝ) ≤ tR ℓ + 1 / 125000000 := by
    have hceil : (tP ℓ : ℝ) < Real.exp (tR ℓ) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hmul : (tP ℓ : ℝ) ≤ Real.exp (tR ℓ) * (1 + 1 / 125000000) := by
      have : Real.exp (tR ℓ) + 1 ≤ Real.exp (tR ℓ) * (1 + 1 / 125000000) := by linarith
      linarith
    have hlog := Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) (tP_ge_125M hℓ)) hmul
    rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 125000000 by norm_num)
    linarith
  have hhi2 : Real.log (tP ℓ : ℝ) ≤ tR ℓ * (1 + 1 / ((125000000 : ℝ) * R1)) := by
    have h1 : (1 : ℝ) / 125000000 ≤ tR ℓ * (1 / ((125000000 : ℝ) * R1)) := by
      rw [show tR ℓ * (1 / ((125000000 : ℝ) * R1)) = (tR ℓ / R1) * (1 / 125000000) by ring]
      have hge1 : 1 ≤ tR ℓ / R1 := (one_le_div hR1_pos).mpr htR
      linarith
    linarith
  exact ⟨hlo, hhi1, hhi2⟩

lemma tP_strictMono' {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) : tP ℓ₁ < tP ℓ₂ := by
  have hR1 : (18 : ℝ) < R1 := lt_trans (by norm_num) R1_bounds.1
  have hstep : ∀ ℓ ≥ 1, tP ℓ < tP (ℓ + 1) := by
    intro ℓ hℓ
    have hrℓ_ge : R1 ≤ tR ℓ :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
    have hexp_ge : (125000000 : ℝ) ≤ Real.exp (tR ℓ) := by
      calc (125000000 : ℝ) = Real.exp R1 := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (tR ℓ) := Real.exp_le_exp.mpr hrℓ_ge
    have hr_succ : tR (ℓ + 1) = tR ℓ * Real.exp (1 / 100) := by
      simp only [tR, Nat.add_sub_cancel]
      have : (ℓ : ℝ) * (1 / 100) = ((ℓ - 1 : ℕ) : ℝ) * (1 / 100) + 1 / 100 := by
        rw [Nat.cast_sub hℓ]; ring
      rw [this, Real.exp_add, mul_assoc]
    have heh : (101 / 100 : ℝ) ≤ Real.exp (1 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 100 : ℝ)]
    have hr_diff : tR ℓ + 9 / 50 ≤ tR (ℓ + 1) := by
      rw [hr_succ]
      have hle : tR ℓ * (101 / 100) ≤ tR ℓ * Real.exp (1 / 100) :=
        mul_le_mul_of_nonneg_left heh (by linarith)
      linarith
    have he9 : (59 / 50 : ℝ) ≤ Real.exp (9 / 50 : ℝ) := by
      linarith [Real.add_one_le_exp (9 / 50 : ℝ)]
    have hexp_gap : Real.exp (tR ℓ) + 1 < Real.exp (tR (ℓ + 1)) := by
      have ha : Real.exp (tR ℓ + 9 / 50) ≤ Real.exp (tR (ℓ + 1)) := Real.exp_le_exp.mpr hr_diff
      rw [Real.exp_add] at ha
      have hb : Real.exp (tR ℓ) * (59 / 50) ≤ Real.exp (tR ℓ) * Real.exp (9 / 50) :=
        mul_le_mul_of_nonneg_left he9 (Real.exp_pos _).le
      linarith
    have hceil_lt : (tP ℓ : ℝ) < Real.exp (tR ℓ) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hle_ceil : Real.exp (tR (ℓ + 1)) ≤ (tP (ℓ + 1) : ℝ) := Nat.le_ceil _
    exact_mod_cast lt_of_lt_of_le (lt_trans hceil_lt hexp_gap) hle_ceil
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  clear hlt
  induction d with
  | zero => exact hstep ℓ₁ h1
  | succ k ih => exact lt_trans ih (hstep (ℓ₁ + 1 + k) (by omega))

lemma tP_one' : tP 1 = 125000000 := by
  unfold tP R1
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one,
    Real.exp_log (show (0 : ℝ) < (125000000 : ℝ) by norm_num)]
  norm_num

lemma tP_ge_self' {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ℓ ≤ tP ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => rw [tP_one']; decide
  | succ k hk ih => have := tP_strictMono' hk (show k < k + 1 by omega); omega

lemma tL_spec' {b : ℕ} (hb : 250000000 ≤ b) :
    1 ≤ tL b ∧ tP (tL b) ≤ b / 2 ∧ b / 2 < tP (tL b + 1) := by
  set F := (Finset.Icc 1 (b / 2)).filter fun ℓ ↦ tP ℓ ≤ b / 2
  have h1F : 1 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [tP_one']; omega⟩
  have h1le : 1 ≤ F.sup id := Finset.le_sup (f := id) h1F
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup F ⟨1, h1F⟩ id
  have hmem : tL b ∈ F := by simpa only [tL, F, id] using hsup.symm ▸ hm
  have hPle : tP (tL b) ≤ b / 2 := (Finset.mem_filter.mp hmem).2
  have hPlt : b / 2 < tP (tL b + 1) := by
    by_contra! hle
    have hself : tL b + 1 ≤ b / 2 := (tP_ge_self' (by omega)).trans hle
    have hin : tL b + 1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hself⟩, hle⟩
    have : tL b + 1 ≤ tL b := Finset.le_sup (f := id) hin
    omega
  exact ⟨h1le, hPle, hPlt⟩

lemma s_bounds_of_tL {b ℓ : ℕ} (hb : 250000000 ≤ b) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ tL b) :
    let x := (b : ℝ) / 2
    let k := tL b - ℓ
    let s := Real.log x / Real.log (tP ℓ : ℝ)
    (tP ℓ : ℝ) ≤ x ∧
    Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ ≤ s ∧
    s ≤ Real.exp (((k + 1 : ℕ) : ℝ) / 100) + 1 / 1000000000 := by
  obtain ⟨hL1, hPle, hPlt⟩ := tL_spec' hb
  set L := tL b
  set x := (b : ℝ) / 2
  set k := L - ℓ
  have hPℓ_le_PL : tP ℓ ≤ tP L := by
    rcases eq_or_lt_of_le hℓL with rfl | hlt
    · exact le_rfl
    · exact (tP_strictMono' hℓ1 hlt).le
  have hPL_le_x : (tP L : ℝ) ≤ x := by
    have h1 : 2 * tP L ≤ b := by omega
    have h2 : (2 : ℝ) * (tP L : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
    dsimp only [x]; linarith
  have hx_lt_PL1 : x < (tP (L + 1) : ℝ) := by
    have h1 : b < 2 * tP (L + 1) := by omega
    have h2 : (b : ℝ) < 2 * (tP (L + 1) : ℝ) := by exact_mod_cast h1
    dsimp only [x]; linarith
  have hPℓ_le_x : (tP ℓ : ℝ) ≤ x := (by exact_mod_cast hPℓ_le_PL : (tP ℓ : ℝ) ≤ (tP L : ℝ)).trans hPL_le_x
  have hR1_lo : (186438 / 10000 : ℝ) < R1 := R1_bounds.1
  have hR1_pos : 0 < R1 := by linarith
  have htRℓ_ge : R1 ≤ tR ℓ := le_mul_of_one_le_right hR1_pos.le (Real.one_le_exp (by positivity))
  have htRℓ_pos : 0 < tR ℓ := lt_of_lt_of_le hR1_pos htRℓ_ge
  have hlogPℓ_lo := (log_tP_bounds hℓ1).1
  have hlogPℓ_hi := (log_tP_bounds hℓ1).2.2
  have hlogPℓ_pos : 0 < Real.log (tP ℓ : ℝ) := lt_of_lt_of_le htRℓ_pos hlogPℓ_lo
  have htRL_eq : tR L = tR ℓ * Real.exp ((k : ℝ) / 100) := by
    simp only [tR]
    have hsub : ((L - 1 : ℕ) : ℝ) * (1 / 100) = ((ℓ - 1 : ℕ) : ℝ) * (1 / 100) + (k : ℝ) / 100 := by
      have hk_nat : L - 1 = (ℓ - 1) + k := by omega
      rw [hk_nat]; push_cast; ring
    rw [hsub, Real.exp_add, mul_assoc]
  have htRL1_eq : tR (L + 1) = tR ℓ * Real.exp (((k + 1 : ℕ) : ℝ) / 100) := by
    simp only [tR, Nat.add_sub_cancel]
    have hsub : (L : ℝ) * (1 / 100) = ((ℓ - 1 : ℕ) : ℝ) * (1 / 100) + ((k + 1 : ℕ) : ℝ) / 100 := by
      have hk_nat : L = (ℓ - 1) + (k + 1) := by omega
      rw [hk_nat]; push_cast; ring
    rw [hsub, Real.exp_add, mul_assoc]
  have hs_lo : Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ ≤
      Real.log x / Real.log (tP ℓ : ℝ) := by
    have hlogx_ge : tR L ≤ Real.log x := (log_tP_bounds hL1).1.trans (Real.log_le_log
      (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) (tP_ge_125M hL1)) hPL_le_x)
    have hfac_pos : 0 < 1 + 1 / ((125000000 : ℝ) * R1) := by positivity
    rw [le_div_iff₀ hlogPℓ_pos]
    calc Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ * Real.log (tP ℓ : ℝ)
        ≤ Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ *
            (tR ℓ * (1 + 1 / ((125000000 : ℝ) * R1))) := by
          gcongr
      _ = tR ℓ * Real.exp ((k : ℝ) / 100) := by field_simp [hfac_pos.ne']
      _ = tR L := htRL_eq.symm
      _ ≤ Real.log x := hlogx_ge
  have hs_hi : Real.log x / Real.log (tP ℓ : ℝ) ≤
      Real.exp (((k + 1 : ℕ) : ℝ) / 100) + 1 / 1000000000 := by
    have hx_pos : 0 < x := lt_of_lt_of_le
      (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) (tP_ge_125M hℓ1)) hPℓ_le_x
    have hlogx_le : Real.log x ≤ tR (L + 1) + 1 / 125000000 :=
      (Real.log_le_log hx_pos hx_lt_PL1.le).trans (log_tP_bounds (by omega)).2.1
    rw [div_le_iff₀ hlogPℓ_pos]
    calc Real.log x ≤ tR ℓ * Real.exp (((k + 1 : ℕ) : ℝ) / 100) + 1 / 125000000 := by
          rw [← htRL1_eq]; exact hlogx_le
      _ ≤ tR ℓ * Real.exp (((k + 1 : ℕ) : ℝ) / 100) + tR ℓ * (1 / 1000000000) := by
          have : (1 / 125000000 : ℝ) ≤ tR ℓ * (1 / 1000000000) := by linarith
          linarith
      _ = (Real.exp (((k + 1 : ℕ) : ℝ) / 100) + 1 / 1000000000) * tR ℓ := by ring
      _ ≤ (Real.exp (((k + 1 : ℕ) : ℝ) / 100) + 1 / 1000000000) * Real.log (tP ℓ : ℝ) := by
          gcongr
  exact ⟨hPℓ_le_x, hs_lo, hs_hi⟩

lemma inv_one_add_R1_ge : (999999999 / 1000000000 : ℝ) ≤ (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ := by
  have hR1_lo : (186438 / 10000 : ℝ) < R1 := R1_bounds.1
  have hpos : (0 : ℝ) < 1 + 1 / ((125000000 : ℝ) * R1) := by positivity
  rw [le_inv_comm₀ (by norm_num) hpos]
  have h1 : 1 / ((125000000 : ℝ) * R1) ≤ 1 / 1000000000 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  linarith

noncomputable def tierL (t : ℕ) : ℝ :=
  match t with
  | 0 => 186438 / 10000
  | 1 => 375439 / 10000
  | 2 => 827242 / 10000
  | _ => 2485170 / 10000

lemma tierL_le_log_tP {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : tierL (Cert.tierOf ℓ) ≤ Real.log (tP ℓ : ℝ) := by
  have hR1_lo : (186438 / 10000 : ℝ) < R1 := R1_bounds.1
  have hlo := (log_tP_bounds hℓ).1
  unfold Cert.tierOf
  split_ifs with h260 h150 h71
  · simp only [tierL]
    have hexp : (1332974136 / 100000000 : ℝ) ≤ Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) := by
      have h1 : (Cert.expLo 259 : ℝ) / 100000000 ≤ Real.exp ((259 : ℝ) / 100) := expLo_le_exp (by decide)
      rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have : (259 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 259 ≤ ℓ - 1)
      linarith
    have hmul : (186438 / 10000 : ℝ) * (1332974136 / 100000000 : ℝ) ≤ tR ℓ :=
      mul_le_mul hR1_lo.le hexp (by norm_num) (by linarith)
    linarith
  · simp only [tierL]
    have hexp : (443708921 / 100000000 : ℝ) ≤ Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) := by
      have h1 : (Cert.expLo 149 : ℝ) / 100000000 ≤ Real.exp ((149 : ℝ) / 100) := expLo_le_exp (by decide)
      rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have : (149 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 149 ≤ ℓ - 1)
      linarith
    have hmul : (186438 / 10000 : ℝ) * (443708921 / 100000000 : ℝ) ≤ tR ℓ :=
      mul_le_mul hR1_lo.le hexp (by norm_num) (by linarith)
    linarith
  · simp only [tierL]
    have hexp : (201375122 / 100000000 : ℝ) ≤ Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) := by
      have h1 : (Cert.expLo 70 : ℝ) / 100000000 ≤ Real.exp ((70 : ℝ) / 100) := expLo_le_exp (by decide)
      rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have : (70 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 70 ≤ ℓ - 1)
      linarith
    have hmul : (186438 / 10000 : ℝ) * (201375122 / 100000000 : ℝ) ≤ tR ℓ :=
      mul_le_mul hR1_lo.le hexp (by norm_num) (by linarith)
    linarith
  · simp only [tierL]
    have hexp : (1 : ℝ) ≤ Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) := Real.one_le_exp (by positivity)
    have hmul : R1 * 1 ≤ tR ℓ := mul_le_mul_of_nonneg_left hexp (by linarith)
    linarith

lemma inv_mD_le_tier {P : ℕ} {t : ℕ} (hP : 125000000 ≤ P) (ht : tierL t ≤ Real.log (P : ℝ))
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100)) :
    1 / mD (P : ℝ) ≤ ((Cert.expFacTier t : ℝ) / 100000) * Real.log (P : ℝ) := by
  have hgam := eulerMascheroni_lt
  have hP_real : (125000000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hP_ge_4e15 : (3593 / 100 : ℝ) ≤ Real.log (P : ℝ) → (4000000000000000 : ℝ) ≤ (P : ℝ) := by
    intro hlog
    have h1 : Real.log (4 * (10 : ℝ) ^ 15) < Real.log (P : ℝ) := lt_of_lt_of_le log_4e15_lt hlog
    have h2 : 4 * (10 : ℝ) ^ 15 < (P : ℝ) := (Real.log_lt_log_iff (by positivity) (by linarith)).mp h1
    linarith
  match t with
  | 0 =>
    simp only [tierL, Cert.expFacTier] at ht ⊢
    have h1 := inv_mD_le_of_mTier (by norm_num) hP_real hm1
    have h2 : Real.exp (Real.eulerMascheroniConstant + (23 / 100 : ℝ) / Real.log (P : ℝ)) ≤
        (180330 / 100000 : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans exp_tier0_le
      have : (23 / 100 : ℝ) / Real.log (P : ℝ) ≤ (23 / 100 : ℝ) / (186438 / 10000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogP_pos.le)
  | 1 =>
    simp only [tierL, Cert.expFacTier] at ht ⊢
    have h1 := inv_mD_le_of_mTier (by norm_num) (hP_ge_4e15 (by linarith)) hm2
    have h2 : Real.exp (Real.eulerMascheroniConstant + (19 / 100 : ℝ) / Real.log (P : ℝ)) ≤
        (179023 / 100000 : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans exp_tier1_le
      have : (19 / 100 : ℝ) / Real.log (P : ℝ) ≤ (19 / 100 : ℝ) / (375439 / 10000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogP_pos.le)
  | 2 =>
    simp only [tierL, Cert.expFacTier] at ht ⊢
    have h1 := inv_mD_le_of_mTier (by norm_num) (hP_ge_4e15 (by linarith)) hm2
    have h2 : Real.exp (Real.eulerMascheroniConstant + (19 / 100 : ℝ) / Real.log (P : ℝ)) ≤
        (178529 / 100000 : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans exp_tier2_le
      have : (19 / 100 : ℝ) / Real.log (P : ℝ) ≤ (19 / 100 : ℝ) / (827242 / 10000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogP_pos.le)
  | t + 3 =>
    simp only [tierL, Cert.expFacTier] at ht ⊢
    have h1 := inv_mD_le_of_mTier (by norm_num) (hP_ge_4e15 (by linarith)) hm2
    have h2 : Real.exp (Real.eulerMascheroniConstant + (19 / 100 : ℝ) / Real.log (P : ℝ)) ≤
        (178255 / 100000 : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans exp_tier3_le
      have : (19 / 100 : ℝ) / Real.log (P : ℝ) ≤ (19 / 100 : ℝ) / (2485170 / 10000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogP_pos.le)

lemma psi_weak_floor {x : ℝ}
    (hpsi1 : ∀ t : ℝ, 31250000 ≤ t → (9849 / 10000 : ℝ) * t ≤ psi t ∧ psi t ≤ (10123 / 10000 : ℝ) * t)
    (hx : 125000000 ≤ x) :
    ∀ t : ℝ, (⌊x / 4⌋₊ : ℝ) ≤ t → (9849 / 10000 : ℝ) * t ≤ psi t ∧ psi t ≤ (10123 / 10000 : ℝ) * t := by
  intro t ht
  have h1 : (31250000 : ℝ) ≤ (⌊x / 4⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by linarith : (31250000 : ℝ) ≤ x / 4)
  exact hpsi1 t (h1.trans ht)

lemma psi_strong_floor {x : ℝ}
    (hpsi2 : ∀ t : ℝ, (10 : ℝ) ^ 14 ≤ t → (9871 / 10000 : ℝ) * t ≤ psi t ∧ psi t ≤ (10104 / 10000 : ℝ) * t)
    (hlog : 3368 / 100 ≤ Real.log x) (hx : 0 < x) :
    ∀ t : ℝ, (⌊x / 4⌋₊ : ℝ) ≤ t → (9871 / 10000 : ℝ) * t ≤ psi t ∧ psi t ≤ (10104 / 10000 : ℝ) * t := by
  intro t ht
  have h1 : Real.log (4 * (10 : ℝ) ^ 14) + 5 / 100 ≤ Real.log x := by linarith [log_4e14_lt]
  have h2 : 4 * (10 : ℝ) ^ 14 * Real.exp (5 / 100) ≤ x := by
    rw [← Real.exp_log (show (0 : ℝ) < 4 * (10 : ℝ) ^ 14 by positivity), ← Real.exp_add, ← Real.exp_log hx]
    exact Real.exp_le_exp.mpr h1
  have he : (105 / 100 : ℝ) ≤ Real.exp (5 / 100) := by linarith [Real.add_one_le_exp (5 / 100 : ℝ)]
  have hx_big : 4 * (10 : ℝ) ^ 14 + 4 ≤ x := by nlinarith
  have hfl : (10 : ℝ) ^ 14 ≤ (⌊x / 4⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (x / 4)]
  exact hpsi2 t (hfl.trans ht)

lemma psi_strong_P {P : ℕ}
    (hpsi2 : ∀ t : ℝ, (10 : ℝ) ^ 14 ≤ t → (9871 / 10000 : ℝ) * t ≤ psi t ∧ psi t ≤ (10104 / 10000 : ℝ) * t)
    (hlog : 3229 / 100 ≤ Real.log (P : ℝ)) (hP : 125000000 ≤ P) :
    ∀ t : ℝ, (P : ℝ) ≤ t → (9871 / 10000 : ℝ) * t ≤ psi t ∧ psi t ≤ (10104 / 10000 : ℝ) * t := by
  intro t ht
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) hP
  have h1 : Real.log ((10 : ℝ) ^ 14) ≤ Real.log (P : ℝ) :=
    log_1e14_lt.le.trans (by linarith)
  have h2 : (10 : ℝ) ^ 14 ≤ (P : ℝ) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ 14), ← Real.exp_log hP_pos]
    exact Real.exp_le_exp.mpr h1
  exact hpsi2 t (h2.trans ht)

lemma tier_R12_bound {P : ℕ} {x : ℝ} {t k : ℕ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hP : 125000000 ≤ P) (ht : tierL t ≤ Real.log (P : ℝ))
    (hxlo : (P : ℝ) ≤ x) (hxhi : x < (P : ℝ) ^ 2)
    (hs34 : 34 ≤ k → (14 / 10 : ℝ) ≤ Real.log x / Real.log (P : ℝ))
    (hs60 : 60 ≤ k → (181 / 100 : ℝ) ≤ Real.log x / Real.log (P : ℝ)) :
    winU P x / (mD (P : ℝ) * Real.log 4) ≤
      ((Cert.c12Val t k : ℝ) / 10000) / (Real.log x / Real.log (P : ℝ)) := by
  have hP_real : (125000000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hx125 : (125000000 : ℝ) ≤ x := hP_real.trans hxlo
  have hx_pos : 0 < x := by linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hlogP_le_x : Real.log (P : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hxlo
  have hef := inv_mD_le_tier hP ht hm1 hm2
  have hlogx_of_s : ∀ s_min : ℝ, 0 ≤ s_min → s_min ≤ Real.log x / Real.log (P : ℝ) →
      s_min * tierL t ≤ Real.log x := by
    intro s_min hs0 hs
    have h1 : s_min * Real.log (P : ℝ) ≤ Real.log x := (le_div_iff₀ hlogP_pos).mp hs
    have h2 : s_min * tierL t ≤ s_min * Real.log (P : ℝ) := mul_le_mul_of_nonneg_left ht hs0
    linarith
  unfold Cert.c12Val
  split_ifs with h34 h60
  · match t with
    | 0 =>
      simp only [tierL, Cert.expFacTier] at ht hef ⊢
      exact winU_R12_bound hP hxlo hxhi (ht.trans hlogP_le_x) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_weak_floor hpsi1 hx125) hef (by norm_num)
    | 1 =>
      simp only [tierL, Cert.expFacTier] at ht hef ⊢
      have hly : (375439 / 10000 : ℝ) ≤ Real.log x := ht.trans hlogP_le_x
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
    | 2 =>
      simp only [tierL, Cert.expFacTier] at ht hef ⊢
      have hly : (827242 / 10000 : ℝ) ≤ Real.log x := ht.trans hlogP_le_x
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
    | t + 3 =>
      simp only [tierL, Cert.expFacTier] at ht hef ⊢
      have hly : (2485170 / 10000 : ℝ) ≤ Real.log x := ht.trans hlogP_le_x
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
  · have hs := hs34 (by omega)
    have hly := hlogx_of_s (14 / 10) (by norm_num) hs
    match t with
    | 0 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_weak_floor hpsi1 hx125) hef (by norm_num)
    | 1 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
    | 2 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
    | t + 3 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
  · have hs := hs60 (by omega)
    have hly := hlogx_of_s (181 / 100) (by norm_num) hs
    match t with
    | 0 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
    | 1 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
    | 2 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)
    | t + 3 =>
      simp only [tierL, Cert.expFacTier] at hly hef ⊢
      exact winU_R12_bound hP hxlo hxhi hly (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (psi_strong_floor hpsi2 (by linarith) hx_pos) hef (by norm_num)

lemma tier_R23_segment {P : ℕ} {x s_lo s_hi c lc_hi M : ℝ} {t : ℕ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hP : 125000000 ≤ P) (ht : tierL t ≤ Real.log (P : ℝ))
    (hxlo : (P : ℝ) ^ 2 ≤ x) (hxhi : x ≤ (P : ℝ) ^ 3)
    (hs_lo_ge : 2 ≤ s_lo) (hs_lo : s_lo ≤ Real.log x / Real.log (P : ℝ))
    (hs_hi : Real.log x / Real.log (P : ℝ) ≤ s_hi) (hs_hi_le : s_hi ≤ 3)
    (hc_pos : 0 < c) (hlc : Real.log c ≤ lc_hi)
    (hcase :
      if t = 0 then
        1 + (10123 / 10000 : ℝ) * (lc_hi - 1 - 1 / c) ≤ 0 ∧
        ((10123 / 10000 : ℝ) * (1 + (138630 / 100000 : ℝ) / (2 * ((s_lo / 2) * (186438 / 10000 : ℝ) - (138630 / 100000 : ℝ)))) +
          (((10123 / 10000 : ℝ) - (9849 / 10000 : ℝ)) / (138629 / 100000 : ℝ)) *
            (((s_lo / 2) * (186438 / 10000 : ℝ)) / ((s_lo / 2) * (186438 / 10000 : ℝ) - (138630 / 100000 : ℝ))) +
          (1 / 100000 : ℝ)) * ((180330 : ℝ) / 100000) *
          (((1 + (10123 / 10000 : ℝ) * (lc_hi - 1 - 1 / c)) / s_hi + (10123 / 10000 : ℝ) / c) +
            ((10123 / 10000 : ℝ) - (9849 / 10000 : ℝ)) / ((186438 / 10000 : ℝ) * (s_lo - 1)) + (2 / 10000 : ℝ)) ≤ M
      else
        1 + (10104 / 10000 : ℝ) * (lc_hi - 1 - 1 / c) ≤ 0 ∧
        ((10104 / 10000 : ℝ) * (1 + (138630 / 100000 : ℝ) / (2 * ((s_lo / 2) * tierL t - (138630 / 100000 : ℝ)))) +
          (((10104 / 10000 : ℝ) - (9871 / 10000 : ℝ)) / (138629 / 100000 : ℝ)) *
            (((s_lo / 2) * tierL t) / ((s_lo / 2) * tierL t - (138630 / 100000 : ℝ))) +
          (1 / 100000 : ℝ)) * ((Cert.expFacTier t : ℝ) / 100000) *
          (((1 + (10104 / 10000 : ℝ) * (lc_hi - 1 - 1 / c)) / s_hi + (10104 / 10000 : ℝ) / c) +
            ((10104 / 10000 : ℝ) - (9871 / 10000 : ℝ)) / (tierL t * (s_lo - 1)) + (2 / 10000 : ℝ)) ≤ M) :
    winU P x ≤ M * (mD (P : ℝ) * Real.log 4) := by
  have hef := inv_mD_le_tier hP ht hm1 hm2
  have hP_real : (125000000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  by_cases ht0 : t = 0
  · subst ht0
    simp only [↓reduceIte, tierL, Cert.expFacTier] at ht hef hcase ⊢
    exact winU_R23_bound hP ht (by norm_num) hxlo hxhi hs_lo_ge hs_lo hs_hi hs_hi_le
      le_rfl (by nlinarith) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy _ ↦ psi_weak_floor hpsi1 hy)
      (by norm_num) (by norm_num)
      (fun u hu ↦ hpsi1 u (by linarith))
      hc_pos hlc hcase.1 hef hcase.2
  · simp only [ht0, ↓reduceIte] at hcase
    have hlP_ge37 : (375439 / 10000 : ℝ) ≤ tierL t := by
      match t with
      | 0 => contradiction
      | 1 => simp only [tierL]; norm_num
      | 2 => simp only [tierL]; norm_num
      | t + 3 => simp only [tierL]; norm_num
    have hly_ge : (375439 / 10000 : ℝ) ≤ (s_lo / 2) * tierL t := by nlinarith
    exact winU_R23_bound hP ht (by linarith) hxlo hxhi hs_lo_ge hs_lo hs_hi hs_hi_le
      le_rfl (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hly ↦ psi_strong_floor hpsi2 (by linarith) (by linarith))
      (by norm_num) (by norm_num)
      (psi_strong_P hpsi2 (by linarith) hP)
      hc_pos hlc hcase.1 hef hcase.2

lemma tier_R23_1_bound {P : ℕ} {x : ℝ} {t : ℕ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hP : 125000000 ≤ P) (ht : tierL t ≤ Real.log (P : ℝ))
    (hxlo : (P : ℝ) ^ 2 ≤ x) (hxhi : x ≤ (P : ℝ) ^ 3)
    (hs_lo : (2 : ℝ) ≤ Real.log x / Real.log (P : ℝ))
    (hs_hi : Real.log x / Real.log (P : ℝ) ≤ 213 / 100) :
    winU P x ≤ ((10000 + Cert.excNum t 69 : ℕ) : ℝ) / 10000 * (mD (P : ℝ) * Real.log 4) := by
  apply tier_R23_segment hpsi1 hpsi2 hm1 hm2 hP ht hxlo hxhi le_rfl hs_lo hs_hi (by norm_num)
    (c := 113 / 100) (lc_hi := 12222 / 100000) (by norm_num) log_113_le
  match t with
  | 0 =>
    rw [show Cert.excNum 0 69 = 254 from rfl]
    simp only [↓reduceIte]; norm_num
  | 1 =>
    rw [show Cert.excNum 1 69 = 0 from rfl]
    simp only [Nat.one_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
  | 2 =>
    rw [show Cert.excNum 2 69 = 0 from rfl]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
  | t + 3 =>
    rw [show Cert.excNum (t + 3) 69 = 0 from rfl]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, tierL, Cert.expFacTier]; norm_num

lemma tier_R23_2_bound {P : ℕ} {x : ℝ} {t : ℕ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hP : 125000000 ≤ P) (ht : tierL t ≤ Real.log (P : ℝ))
    (hxlo : (P : ℝ) ^ 2 ≤ x) (hxhi : x ≤ (P : ℝ) ^ 3)
    (hs_lo : (2 : ℝ) ≤ Real.log x / Real.log (P : ℝ))
    (hs_hi : Real.log x / Real.log (P : ℝ) ≤ 226 / 100) :
    winU P x ≤ ((10000 + Cert.excNum t 75 : ℕ) : ℝ) / 10000 * (mD (P : ℝ) * Real.log 4) := by
  apply tier_R23_segment hpsi1 hpsi2 hm1 hm2 hP ht hxlo hxhi le_rfl hs_lo hs_hi (by norm_num)
    (c := 126 / 100) (lc_hi := 23112 / 100000) (by norm_num) log_126_le
  match t with
  | 0 =>
    rw [show Cert.excNum 0 75 = 611 from rfl]
    simp only [↓reduceIte]; norm_num
  | 1 =>
    rw [show Cert.excNum 1 75 = 249 from rfl]
    simp only [Nat.one_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
  | 2 =>
    rw [show Cert.excNum 2 75 = 106 from rfl]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
  | t + 3 =>
    rw [show Cert.excNum (t + 3) 75 = 28 from rfl]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, tierL, Cert.expFacTier]; norm_num

lemma tier_R23_all_base {P : ℕ} {x : ℝ} {t : ℕ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hP : 125000000 ≤ P) (ht : tierL t ≤ Real.log (P : ℝ))
    (hxlo : (P : ℝ) ^ 2 ≤ x) (hxhi : x ≤ (P : ℝ) ^ 3) :
    winU P x ≤ ((10000 + Cert.excNum t 81 : ℕ) : ℝ) / 10000 * (mD (P : ℝ) * Real.log 4) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) hP
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 125000000) hP)
  have hs2 : (2 : ℝ) ≤ Real.log x / Real.log (P : ℝ) := by
    rw [le_div_iff₀ hlogP_pos]
    have : (2 : ℝ) * Real.log (P : ℝ) = Real.log ((P : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; ring
    rw [this]; exact Real.log_le_log (by positivity) hxlo
  have hs3 : Real.log x / Real.log (P : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hlogP_pos]
    have : (3 : ℝ) * Real.log (P : ℝ) = Real.log ((P : ℝ) ^ (3 : ℕ)) := by rw [Real.log_pow]; ring
    rw [this]; exact Real.log_le_log (lt_of_lt_of_le (by positivity) hxlo) hxhi
  by_cases h226 : Real.log x / Real.log (P : ℝ) ≤ 226 / 100
  · apply tier_R23_segment hpsi1 hpsi2 hm1 hm2 hP ht hxlo hxhi le_rfl hs2 h226 (by norm_num)
      (c := 126 / 100) (lc_hi := 23112 / 100000) (by norm_num) log_126_le
    match t with
    | 0 =>
      rw [show Cert.excNum 0 81 = 959 from rfl]
      simp only [↓reduceIte]; norm_num
    | 1 =>
      rw [show Cert.excNum 1 81 = 641 from rfl]
      simp only [Nat.one_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
    | 2 =>
      rw [show Cert.excNum 2 81 = 520 from rfl]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
    | t + 3 =>
      rw [show Cert.excNum (t + 3) 81 = 455 from rfl]
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
  · by_cases h256 : Real.log x / Real.log (P : ℝ) ≤ 256 / 100
    · apply tier_R23_segment hpsi1 hpsi2 hm1 hm2 hP ht hxlo hxhi (s_lo := 226 / 100)
        (by norm_num) (by linarith) h256 (by norm_num)
        (c := 156 / 100) (lc_hi := 44469 / 100000) (by norm_num) log_156_le
      match t with
      | 0 =>
        rw [show Cert.excNum 0 81 = 959 from rfl]
        simp only [↓reduceIte]; norm_num
      | 1 =>
        rw [show Cert.excNum 1 81 = 641 from rfl]
        simp only [Nat.one_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
      | 2 =>
        rw [show Cert.excNum 2 81 = 520 from rfl]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
      | t + 3 =>
        rw [show Cert.excNum (t + 3) 81 = 455 from rfl]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
    · by_cases ht0 : t = 0
      · subst ht0
        apply tier_R23_segment hpsi1 hpsi2 hm1 hm2 hP ht hxlo hxhi (s_lo := 256 / 100)
          (by norm_num) (by linarith) hs3 le_rfl
          (c := 1775 / 1000) (lc_hi := 57381 / 100000) (by norm_num) log_1775_le
        rw [show Cert.excNum 0 81 = 959 from rfl]
        simp only [↓reduceIte]; norm_num
      · apply tier_R23_segment hpsi1 hpsi2 hm1 hm2 hP ht hxlo hxhi (s_lo := 256 / 100)
          (by norm_num) (by linarith) hs3 le_rfl
          (c := 177 / 100) (lc_hi := 57099 / 100000) (by norm_num) log_177_le
        match t with
        | 0 => contradiction
        | 1 =>
          rw [show Cert.excNum 1 81 = 641 from rfl]
          simp only [Nat.one_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
        | 2 =>
          rw [show Cert.excNum 2 81 = 520 from rfl]
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, tierL, Cert.expFacTier]; norm_num
        | t + 3 =>
          rw [show Cert.excNum (t + 3) 81 = 455 from rfl]
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, tierL, Cert.expFacTier]; norm_num

lemma tier_R23_all_ge2 {P : ℕ} {x : ℝ} {t : ℕ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hP : 125000000 ≤ P) (ht : tierL t ≤ Real.log (P : ℝ))
    (hxlo : (P : ℝ) ^ 2 ≤ x) :
    winU P x ≤ ((10000 + Cert.excNum t 81 : ℕ) : ℝ) / 10000 * (mD (P : ℝ) * Real.log 4) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) hP
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 125000000) hP)
  set n := ⌈Real.log x / Real.log (P : ℝ)⌉₊
  have hx_le : x ≤ (P : ℝ) ^ (n + 3) := by
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hxlo
    have hn : Real.log x / Real.log (P : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
    have h1 : Real.log x ≤ ((n + 3 : ℕ) : ℝ) * Real.log (P : ℝ) := by
      have := (div_le_iff₀ hlogP_pos).mp hn
      push_cast; linarith
    rw [← Real.log_pow] at h1
    rw [← Real.exp_log hx_pos, ← Real.exp_log (pow_pos hP_pos (n + 3))]
    exact Real.exp_le_exp.mpr h1
  refine winU_convex_prop (P₀ := P) (by omega) (fun P' hPP' y hylo hyhi ↦ ?_) n P le_rfl x hxlo hx_le
  have hP'_125 : 125000000 ≤ P' := hP.trans hPP'
  have ht' : tierL t ≤ Real.log (P' : ℝ) := ht.trans (Real.log_le_log hP_pos (by exact_mod_cast hPP'))
  exact tier_R23_all_base hpsi1 hpsi2 hm1 hm2 hP'_125 ht' hylo hyhi

lemma winU_exc_bound {b ℓ : ℕ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hsieve : ∀ P : ℕ, 125000000 ≤ P → ∀ s : ℝ, 6 * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ ≤ s →
      winU P ((P : ℝ) ^ s) / (mD (P : ℝ) * Real.log 4) - 1 ≤
        1070 * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * s))
    (hb : 250000000 ≤ b) (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ tL b) :
    let x := (b : ℝ) / 2
    let k := tL b - ℓ
    let val := max 0 (winU (tP ℓ) x / (mD (tP ℓ : ℝ) * Real.log 4) - 1)
    (k < 180 → val ≤ (Cert.excNum (Cert.tierOf ℓ) k : ℝ) / 10000) ∧
    (180 ≤ k → val ≤ (24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (k - 180)) := by
  intro x k val
  obtain ⟨hPx, hs_lo, hs_hi⟩ := s_bounds_of_tL hb hℓ1 hℓL
  have hP125 : 125000000 ≤ tP ℓ := tP_ge_125M hℓ1
  have hP_pos : (0 : ℝ) < (tP ℓ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 125000000) hP125
  have hx_pos : 0 < x := lt_of_lt_of_le hP_pos hPx
  have hlogP_pos : 0 < Real.log (tP ℓ : ℝ) := Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 125000000) hP125)
  have hmD_pos : 0 < mD (tP ℓ : ℝ) := mD_nat_pos (tP ℓ)
  have hl4_pos : 0 < Real.log 4 := lt_trans (by norm_num) log4_bounds.1
  have htier := tierL_le_log_tP hℓ1
  set s := Real.log x / Real.log (tP ℓ : ℝ)
  have hinv_ge := inv_one_add_R1_ge
  have hs_lo_rat : ∀ m : ℕ, m ≤ k → m ≤ 260 →
      ((Cert.expLo m : ℝ) / 100000000) * (999999999 / 1000000000 : ℝ) ≤ s := by
    intro m hmk hm260
    have h1 : (Cert.expLo m : ℝ) / 100000000 ≤ Real.exp ((k : ℝ) / 100) :=
      (expLo_le_exp hm260).trans (Real.exp_le_exp.mpr (by
        have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
        linarith))
    exact (mul_le_mul h1 hinv_ge (by norm_num) (Real.exp_pos _).le).trans hs_lo
  have hs_hi_rat : ∀ m : ℕ, k + 1 ≤ m → m ≤ 260 →
      s ≤ (Cert.expHi m : ℝ) / 100000000 + 1 / 1000000000 := by
    intro m hkm hm260
    have h1 : Real.exp (((k + 1 : ℕ) : ℝ) / 100) ≤ (Cert.expHi m : ℝ) / 100000000 :=
      (Real.exp_le_exp.mpr (by
        have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        linarith)).trans (exp_le_expHi hm260)
    linarith
  have hx_lt_P2_of_s : s < 2 → x < (tP ℓ : ℝ) ^ 2 := by
    intro hs2
    have h1 : Real.log x < Real.log ((tP ℓ : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; push_cast; linarith [(div_lt_iff₀ hlogP_pos).mp hs2]
    exact (Real.log_lt_log_iff hx_pos (pow_pos hP_pos 2)).mp h1
  have hP2_le_x_of_s : 2 ≤ s → (tP ℓ : ℝ) ^ 2 ≤ x := by
    intro hs2
    have h1 : Real.log ((tP ℓ : ℝ) ^ (2 : ℕ)) ≤ Real.log x := by
      rw [Real.log_pow]; push_cast; linarith [(le_div_iff₀ hlogP_pos).mp hs2]
    rw [← Real.exp_log (pow_pos hP_pos 2), ← Real.exp_log hx_pos]
    exact Real.exp_le_exp.mpr h1
  have hx_le_P3_of_s : s ≤ 3 → x ≤ (tP ℓ : ℝ) ^ 3 := by
    intro hs3
    have h1 : Real.log x ≤ Real.log ((tP ℓ : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; push_cast; linarith [(div_le_iff₀ hlogP_pos).mp hs3]
    rw [← Real.exp_log hx_pos, ← Real.exp_log (pow_pos hP_pos 3)]
    exact Real.exp_le_exp.mpr h1
  constructor
  · intro hk180
    refine max_le (by positivity) ?_
    by_cases hk68 : k ≤ 68
    · have hs_lt2 : s < 2 := by
        have h := hs_hi_rat 69 (by omega) (by decide)
        rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
        linarith
      have hR12 := tier_R12_bound hpsi1 hpsi2 hm1 hm2 hP125 htier hPx (hx_lt_P2_of_s hs_lt2)
        (fun h34 ↦ by
          have h := hs_lo_rat 34 h34 (by decide)
          rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.1] at h; linarith)
        (fun h60 ↦ by
          have h := hs_lo_rat 60 h60 (by decide)
          rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.1] at h; linarith)
      have hchk := checkAll_true Cert.check_exc_69 (Nat.zero_le k) (by omega)
      simp only [hk68, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hineq : Cert.c12Val (Cert.tierOf ℓ) k * 100000000 * 1000000000 ≤
          (10000 + Cert.excNum (Cert.tierOf ℓ) k) * Cert.expLo k * 999999999 := by
        unfold Cert.tierOf
        split_ifs
        · exact hchk.2
        · exact hchk.1.2
        · exact hchk.1.1.2
        · exact hchk.1.1.1
      have hineqR : (Cert.c12Val (Cert.tierOf ℓ) k : ℝ) * 100000000 * 1000000000 ≤
          ((10000 + Cert.excNum (Cert.tierOf ℓ) k : ℕ) : ℝ) * (Cert.expLo k : ℝ) * 999999999 := by
        exact_mod_cast hineq
      have hlo_k := hs_lo_rat k le_rfl (by omega)
      have hexpLo_pos : (0 : ℝ) < (Cert.expLo k : ℝ) := by
        by_contra h0
        push Not at h0
        have heq0 : Cert.expLo k = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
        rw [heq0] at hineq
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.le_zero] at hineq
        have hc12_pos : 0 < Cert.c12Val (Cert.tierOf ℓ) k := by
          unfold Cert.tierOf
          split_ifs <;> (unfold Cert.c12Val; split_ifs <;> decide)
        omega
      have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hlo_k
      have hdiv_le : ((Cert.c12Val (Cert.tierOf ℓ) k : ℝ) / 10000) / s ≤
          ((10000 + Cert.excNum (Cert.tierOf ℓ) k : ℕ) : ℝ) / 10000 := by
        rw [div_le_iff₀ hs_pos]
        have h1 : (Cert.c12Val (Cert.tierOf ℓ) k : ℝ) / 10000 ≤
            (((10000 + Cert.excNum (Cert.tierOf ℓ) k : ℕ) : ℝ) / 10000) *
              (((Cert.expLo k : ℝ) / 100000000) * (999999999 / 1000000000 : ℝ)) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hlo_k (by positivity))
      have hfin : winU (tP ℓ) x / (mD (tP ℓ : ℝ) * Real.log 4) ≤
          1 + (Cert.excNum (Cert.tierOf ℓ) k : ℝ) / 10000 := by
        have h2 : ((10000 + Cert.excNum (Cert.tierOf ℓ) k : ℕ) : ℝ) / 10000 =
            1 + (Cert.excNum (Cert.tierOf ℓ) k : ℝ) / 10000 := by push_cast; ring
        exact (hR12.trans hdiv_le).trans_eq h2
      linarith
    · by_cases hk74 : k ≤ 74
      · have hs_le213 : s ≤ 213 / 100 := by
          have h := hs_hi_rat 75 (by omega) (by decide)
          rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
          linarith
        have hexc_eq : Cert.excNum (Cert.tierOf ℓ) k = Cert.excNum (Cert.tierOf ℓ) 69 := by
          unfold Cert.excNum
          simp only [show ¬ k ≤ 68 by omega, hk74, ↓reduceIte]
          rfl
        by_cases hs2 : s < 2
        · have hs199 : (199 / 100 : ℝ) ≤ s := by
            have h := hs_lo_rat 69 (by omega) (by decide)
            rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.1] at h; linarith
          have hR12 := tier_R12_bound (k := k) hpsi1 hpsi2 hm1 hm2 hP125 htier hPx (hx_lt_P2_of_s hs2)
            (fun _ ↦ by linarith) (fun _ ↦ by linarith)
          have hc12_le : (Cert.c12Val (Cert.tierOf ℓ) k : ℝ) ≤ 18928 := by
            unfold Cert.c12Val Cert.tierOf
            simp only [show ¬ k < 34 by omega, show ¬ k < 60 by omega, ↓reduceIte]
            split_ifs <;> norm_num
          have hle1 : ((Cert.c12Val (Cert.tierOf ℓ) k : ℝ) / 10000) / s ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          have hle1' : winU (tP ℓ) x / (mD (tP ℓ : ℝ) * Real.log 4) ≤ 1 := hR12.trans hle1
          have : winU (tP ℓ) x / (mD (tP ℓ : ℝ) * Real.log 4) - 1 ≤ 0 := by linarith
          exact this.trans (by positivity)
        · push Not at hs2
          have hbound := tier_R23_1_bound hpsi1 hpsi2 hm1 hm2 hP125 htier
            (hP2_le_x_of_s hs2) (hx_le_P3_of_s (by linarith)) hs2 hs_le213
          rw [← hexc_eq] at hbound
          have hdiv := (div_le_iff₀ (mul_pos hmD_pos hl4_pos)).mpr hbound
          have hcast : ((10000 + Cert.excNum (Cert.tierOf ℓ) k : ℕ) : ℝ) / 10000 =
              1 + (Cert.excNum (Cert.tierOf ℓ) k : ℝ) / 10000 := by push_cast; ring
          linarith
      · have hs2 : 2 ≤ s := by
          have h := hs_lo_rat 70 (by omega) (by decide)
          rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; linarith
        by_cases hk80 : k ≤ 80
        · have hs_le226 : s ≤ 226 / 100 := by
            have h := hs_hi_rat 81 (by omega) (by decide)
            rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
            linarith
          have hexc_eq : Cert.excNum (Cert.tierOf ℓ) k = Cert.excNum (Cert.tierOf ℓ) 75 := by
            unfold Cert.excNum
            simp only [show ¬ k ≤ 68 by omega, show ¬ k ≤ 74 by omega, hk80, ↓reduceIte]
            rfl
          have hbound := tier_R23_2_bound hpsi1 hpsi2 hm1 hm2 hP125 htier
            (hP2_le_x_of_s hs2) (hx_le_P3_of_s (by linarith)) hs2 hs_le226
          rw [← hexc_eq] at hbound
          have hdiv := (div_le_iff₀ (mul_pos hmD_pos hl4_pos)).mpr hbound
          have hcast : ((10000 + Cert.excNum (Cert.tierOf ℓ) k : ℕ) : ℝ) / 10000 =
              1 + (Cert.excNum (Cert.tierOf ℓ) k : ℝ) / 10000 := by push_cast; ring
          linarith
        · have hexc_eq : Cert.excNum (Cert.tierOf ℓ) k = Cert.excNum (Cert.tierOf ℓ) 81 := by
            unfold Cert.excNum
            simp only [show ¬ k ≤ 68 by omega, show ¬ k ≤ 74 by omega, show ¬ k ≤ 80 by omega, ↓reduceIte]
            rfl
          have hbound := tier_R23_all_ge2 hpsi1 hpsi2 hm1 hm2 hP125 htier (hP2_le_x_of_s hs2)
          rw [← hexc_eq] at hbound
          have hdiv := (div_le_iff₀ (mul_pos hmD_pos hl4_pos)).mpr hbound
          have hcast : ((10000 + Cert.excNum (Cert.tierOf ℓ) k : ℕ) : ℝ) / 10000 =
              1 + (Cert.excNum (Cert.tierOf ℓ) k : ℝ) / 10000 := by push_cast; ring
          linarith
  · intro hk180
    refine max_le (by positivity) ?_
    have hexp180 : (6 : ℝ) ≤ Real.exp ((k : ℝ) / 100) := by
      have h1 : (Cert.expLo 180 : ℝ) / 100000000 ≤ Real.exp ((180 : ℝ) / 100) := expLo_le_exp (by decide)
      rw [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
      have hk_real : (180 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk180
      have h2 : Real.exp ((180 : ℝ) / 100) ≤ Real.exp ((k : ℝ) / 100) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hs6 : 6 * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ ≤ s :=
      (mul_le_mul_of_nonneg_right hexp180 (by positivity)).trans hs_lo
    have hpow_eq : ((tP ℓ : ℝ) ^ s) = x := by
      rw [Real.rpow_def_of_pos hP_pos]
      have : Real.log (tP ℓ : ℝ) * s = Real.log x := mul_div_cancel₀ _ hlogP_pos.ne'
      rw [this, Real.exp_log hx_pos]
    have hsv := hsieve (tP ℓ) hP125 s hs6
    rw [hpow_eq] at hsv
    have hexp_mono : (1070 : ℝ) * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * s) ≤
        (1070 : ℝ) * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) *
          (Real.exp ((k : ℝ) / 100) * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ (9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) := by positivity
      have hm := mul_le_mul_of_nonneg_left hs_lo hcoef
      linarith
    exact (hsv.trans hexp_mono).trans (sieve_tail_bound hk180)

/- ### Section 6: Construction of `Z`, Condition A, Condition B, and Final Theorem -/

noncomputable def Z (m : ℕ) : ℝ :=
  if m ≤ 260 then (Cert.zNum m : ℝ) / 1000000
  else ((Cert.zNum 260 : ℝ) / 1000000) * (9858 / 10000 : ℝ) ^ (m - 260)

lemma Z_zero : Z 0 = 1 := by
  simp only [Z, Nat.zero_le, ↓reduceIte, Cert.check_vals.2.2.2.2.2.2.2.1]; norm_num

lemma Z_pos (m : ℕ) : 0 < Z m := by
  unfold Z
  split_ifs with hm
  · cases m with
    | zero => rw [Cert.check_vals.2.2.2.2.2.2.2.1]; norm_num
    | succ k =>
      have hk := (zNum_step (m := k) (by omega)).1
      have : (0 : ℝ) < (Cert.zNum (k + 1) : ℝ) := by exact_mod_cast hk
      positivity
  · rw [Cert.check_vals.2.2.2.2.2.2.2.2.1]; positivity

lemma Z_anti (m : ℕ) : Z (m + 1) ≤ Z m := by
  unfold Z
  split_ifs with h1 h2 h3
  · have h := (zNum_step (m := m) (by omega)).2
    have hR : (Cert.zNum (m + 1) : ℝ) ≤ (Cert.zNum m : ℝ) := by exact_mod_cast h
    linarith
  · omega
  · have hm : m = 260 := by omega
    subst hm
    simp only [Nat.add_sub_cancel_left, pow_one]
    have : (0 : ℝ) ≤ (Cert.zNum 260 : ℝ) / 1000000 := by positivity
    linarith
  · have hsub : m + 1 - 260 = (m - 260) + 1 := by omega
    rw [hsub, pow_succ]
    have hnn : 0 ≤ ((Cert.zNum 260 : ℝ) / 1000000) * (9858 / 10000 : ℝ) ^ (m - 260) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_nonneg (by norm_num) _)
    linarith

lemma Z_tendsto : Filter.Tendsto Z Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ ((Cert.zNum 260 : ℝ) / 1000000) * (9858 / 10000 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9858 / 10000)
      (by norm_num : (9858 / 10000 : ℝ) < 1)).const_mul ((Cert.zNum 260 : ℝ) / 1000000)
  have hshift : Filter.Tendsto (fun m : ℕ ↦ ((Cert.zNum 260 : ℝ) / 1000000) * (9858 / 10000 : ℝ) ^ (m - 260))
      Filter.atTop (nhds 0) :=
    hgeom.comp (Filter.tendsto_sub_atTop_nat 260)
  refine hshift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 261] with m hm
  simp only [Z, show ¬ m ≤ 260 by omega, ↓reduceIte]

lemma Z_sub_le {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 260) :
    Z (ℓ - 1) - Z ℓ = ((Cert.zNum (ℓ - 1) - Cert.zNum ℓ : ℕ) : ℝ) / 1000000 := by
  simp only [Z, show ℓ - 1 ≤ 260 by omega, h2, ↓reduceIte]
  have hmono : Cert.zNum ℓ ≤ Cert.zNum (ℓ - 1) := by
    have := (zNum_step (m := ℓ - 1) (by omega)).2
    rwa [show ℓ - 1 + 1 = ℓ by omega] at this
  rw [Nat.cast_sub hmono]; ring

lemma Z_sub_gt {ℓ : ℕ} (h : 261 ≤ ℓ) :
    Z (ℓ - 1) - Z ℓ = ((Cert.zNum 260 : ℝ) / 1000000) * (142 / 10000 : ℝ) * (9858 / 10000 : ℝ) ^ (ℓ - 261) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  cases m with
  | zero =>
    simp only [Nat.add_zero, Z, show 261 - 1 ≤ 260 by decide, show ¬ 261 ≤ 260 by decide, ↓reduceIte]
    have h1 : 261 - 260 = 1 := rfl
    have h0 : 261 - 261 = 0 := rfl
    rw [h1, h0, pow_one, pow_zero]; ring
  | succ k =>
    have h1 : ¬ 261 + (k + 1) - 1 ≤ 260 := by
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
      exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 260 < 261) (Nat.le_add_right 261 k))
    have h2 : ¬ 261 + (k + 1) ≤ 260 :=
      Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 260 < 261) (Nat.le_add_right 261 (k + 1)))
    have hs1 : 261 + (k + 1) - 1 - 260 = k + 1 := by
      rw [← Nat.add_assoc, Nat.add_sub_cancel,
          show 261 + k = 260 + (k + 1) by ring, Nat.add_sub_cancel_left]
    have hs2 : 261 + (k + 1) - 260 = (k + 1) + 1 := by
      rw [show 261 + (k + 1) = 260 + ((k + 1) + 1) by ring, Nat.add_sub_cancel_left]
    have hs3 : 261 + (k + 1) - 261 = k + 1 := Nat.add_sub_cancel_left 261 (k + 1)
    simp only [Z, h1, h2, ↓reduceIte]
    rw [hs1, hs2, hs3, pow_succ]; ring

lemma condA_proof {ε₀ : ℝ}
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hε_hi : ε₀ < 3155 / 10000000) (N : ℕ) (_hN : 1 ≤ N) :
    ∑ ℓ ∈ Finset.Icc 1 N, ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤ 11 / 512 := by
  have hl4_lo : (138629 / 100000 : ℝ) < Real.log 4 := log4_bounds.1
  have hl4_pos : 0 < Real.log 4 := lt_trans (by norm_num) hl4_lo
  have hR1_hi : R1 < 186439 / 10000 := R1_bounds.2
  have hterm_nn : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 ≤ (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) := by
    intro ℓ hℓ
    have hZ : Z ℓ ≤ Z (ℓ - 1) := by
      have := Z_anti (ℓ - 1); rwa [show ℓ - 1 + 1 = ℓ by omega] at this
    exact div_nonneg (sub_nonneg.mpr hZ) (mul_pos (mD_nat_pos _) hl4_pos).le
  -- Bound each term by replacing ε₀ with 3155/10^7, log 4 with 138629/10^5, 1/mD with expFacTier * log(tP)
  have hterm_le : ∀ ℓ : ℕ, 1 ≤ ℓ →
      ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤
      (3155 / 10000000 : ℝ) * (Z (ℓ - 1) - Z ℓ) *
        ((Cert.expFacTier (Cert.tierOf ℓ) : ℝ) / 100000) * Real.log (tP ℓ : ℝ) / (138629 / 100000 : ℝ) := by
    intro ℓ hℓ
    have hZ_nn : 0 ≤ Z (ℓ - 1) - Z ℓ := by
      have := Z_anti (ℓ - 1); rw [show ℓ - 1 + 1 = ℓ by omega] at this; linarith
    have hmD_pos : 0 < mD (tP ℓ : ℝ) := mD_nat_pos (tP ℓ)
    have hinv := inv_mD_le_tier (tP_ge_125M hℓ) (tierL_le_log_tP hℓ) hm1 hm2
    have h1 : ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤
        (3155 / 10000000 : ℝ) * ((Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hε_hi.le (hterm_nn ℓ hℓ)
    have h2 : (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤
        (Z (ℓ - 1) - Z ℓ) * ((Cert.expFacTier (Cert.tierOf ℓ) : ℝ) / 100000 * Real.log (tP ℓ : ℝ)) /
          (138629 / 100000 : ℝ) := by
      have hdiv_mD : 1 / (mD (tP ℓ : ℝ) * Real.log 4) ≤
          ((Cert.expFacTier (Cert.tierOf ℓ) : ℝ) / 100000 * Real.log (tP ℓ : ℝ)) / (138629 / 100000 : ℝ) := by
        rw [show 1 / (mD (tP ℓ : ℝ) * Real.log 4) = (1 / mD (tP ℓ : ℝ)) / Real.log 4 by ring]
        exact div_le_div₀ (by positivity) hinv (by norm_num) hl4_lo.le
      calc (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4)
          = (Z (ℓ - 1) - Z ℓ) * (1 / (mD (tP ℓ : ℝ) * Real.log 4)) := by ring
        _ ≤ (Z (ℓ - 1) - Z ℓ) * (((Cert.expFacTier (Cert.tierOf ℓ) : ℝ) / 100000 * Real.log (tP ℓ : ℝ)) /
              (138629 / 100000 : ℝ)) := mul_le_mul_of_nonneg_left hdiv_mD hZ_nn
        _ = _ := by ring
    calc ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4)
        ≤ (3155 / 10000000 : ℝ) * ((Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4)) := h1
      _ ≤ (3155 / 10000000 : ℝ) * ((Z (ℓ - 1) - Z ℓ) *
            ((Cert.expFacTier (Cert.tierOf ℓ) : ℝ) / 100000 * Real.log (tP ℓ : ℝ)) / (138629 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  -- Split Icc 1 N into (Icc 1 (min N 260)) and (Icc 261 N)
  have hpart : Finset.Icc 1 N = Finset.Icc 1 (min N 260) ∪ Finset.Icc 261 N := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min N 260)) (Finset.Icc 261 N) := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  -- Part 1: ℓ ∈ [1, min N 260] ⊆ [1, 260]
  have hfin : ∑ ℓ ∈ Finset.Icc 1 (min N 260),
        ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤
      (17084416539051764957795589665 : ℝ) / (138629 * 10 ^ 25) := by
    calc ∑ ℓ ∈ Finset.Icc 1 (min N 260), ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4)
        ≤ ∑ ℓ ∈ Finset.Icc 1 (min N 260),
            (((3155 * (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.expFacTier (Cert.tierOf ℓ) *
              (186439 * Cert.expHi (ℓ - 1) + 100000) : ℕ) : ℝ) / (138629 * 10 ^ 25)) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          rw [Finset.mem_Icc] at hℓ
          have hℓ260 : ℓ ≤ 260 := hℓ.2.trans (min_le_right _ _)
          refine (hterm_le ℓ hℓ.1).trans ?_
          rw [Z_sub_le hℓ.1 hℓ260]
          have hlog_le : Real.log (tP ℓ : ℝ) ≤
              (186439 / 10000 : ℝ) * ((Cert.expHi (ℓ - 1) : ℝ) / 100000000) + 1 / 10000000 := by
            have h1 := (log_tP_bounds hℓ.1).2.1
            have h2 : Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) ≤ (Cert.expHi (ℓ - 1) : ℝ) / 100000000 := by
              rw [show ((ℓ - 1 : ℕ) : ℝ) * (1 / 100) = ((ℓ - 1 : ℕ) : ℝ) / 100 by ring]
              exact exp_le_expHi (by omega)
            have h3 : tR ℓ ≤ (186439 / 10000 : ℝ) * ((Cert.expHi (ℓ - 1) : ℝ) / 100000000) :=
              mul_le_mul hR1_hi.le h2 (Real.exp_pos _).le (by norm_num)
            linarith
          have hmul : (3155 / 10000000 : ℝ) * (((Cert.zNum (ℓ - 1) - Cert.zNum ℓ : ℕ) : ℝ) / 1000000) *
                ((Cert.expFacTier (Cert.tierOf ℓ) : ℝ) / 100000) * Real.log (tP ℓ : ℝ) / (138629 / 100000 : ℝ) ≤
              (3155 / 10000000 : ℝ) * (((Cert.zNum (ℓ - 1) - Cert.zNum ℓ : ℕ) : ℝ) / 1000000) *
                ((Cert.expFacTier (Cert.tierOf ℓ) : ℝ) / 100000) *
                ((186439 / 10000 : ℝ) * ((Cert.expHi (ℓ - 1) : ℝ) / 100000000) + 1 / 10000000) /
                (138629 / 100000 : ℝ) := by
            gcongr
          refine hmul.trans_eq ?_
          push_cast; ring
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 260,
            (((3155 * (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.expFacTier (Cert.tierOf ℓ) *
              (186439 * Cert.expHi (ℓ - 1) + 100000) : ℕ) : ℝ) / (138629 * 10 ^ 25)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
            (fun _ _ _ ↦ by positivity)
      _ = ((∑ ℓ ∈ Finset.Icc 1 260,
            3155 * (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.expFacTier (Cert.tierOf ℓ) *
              (186439 * Cert.expHi (ℓ - 1) + 100000) : ℕ) : ℝ) / (138629 * 10 ^ 25) := by
          rw [← Finset.sum_div, Nat.cast_sum]
      _ = (17084416539051764957795589665 : ℝ) / (138629 * 10 ^ 25) := by
          have htree := sumTree_eq (fun ℓ ↦
            if 1 ≤ ℓ ∧ ℓ ≤ 260 then
              3155 * (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.expFacTier (Cert.tierOf ℓ) *
                (186439 * Cert.expHi (ℓ - 1) + 100000)
            else 0) 0 9
          rw [Cert.check_condA_fin] at htree
          have hsum_eq : ∑ ℓ ∈ Finset.Icc 1 260,
              3155 * (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.expFacTier (Cert.tierOf ℓ) *
                (186439 * Cert.expHi (ℓ - 1) + 100000) = 17084416539051764957795589665 := by
            rw [htree]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext ℓ; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]; norm_num; omega
          rw [hsum_eq]; norm_num
  -- Part 2: ℓ ∈ [261, N] geometric tail
  set qA : ℝ := (9858 / 10000 : ℝ) * (101005017 / 100000000 : ℝ)
  have htail : ∑ ℓ ∈ Finset.Icc 261 N,
        ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤
      (3155 / 10000000 : ℝ) * ((26583 : ℝ) / 1000000) * (142 / 10000 : ℝ) *
        ((178255 : ℝ) / 100000) * (186439 / 10000 + 1 / 10000000 : ℝ) *
        ((1346375371 : ℝ) / 100000000) / (138629 / 100000 : ℝ) / (1 - qA) := by
    set Ctail : ℝ := (3155 / 10000000 : ℝ) * ((26583 : ℝ) / 1000000) * (142 / 10000 : ℝ) *
        ((178255 : ℝ) / 100000) * (186439 / 10000 + 1 / 10000000 : ℝ) *
        ((1346375371 : ℝ) / 100000000) / (138629 / 100000 : ℝ)
    have hterm_tail : ∀ ℓ ∈ Finset.Icc 261 N,
        ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤ Ctail * qA ^ (ℓ - 261) := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      refine (hterm_le ℓ (by omega)).trans ?_
      rw [Z_sub_gt hℓ.1, Cert.check_vals.2.2.2.2.2.2.2.2.1]
      have htier3 : Cert.expFacTier (Cert.tierOf ℓ) = 178255 := by
        unfold Cert.tierOf Cert.expFacTier; simp only [show 260 ≤ ℓ by omega, ↓reduceIte]
      rw [htier3]
      have hexp_le : Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) ≤
          ((1346375371 : ℝ) / 100000000) * (101005017 / 100000000 : ℝ) ^ (ℓ - 261) := by
        have hsplit : ((ℓ - 1 : ℕ) : ℝ) * (1 / 100) = (260 : ℝ) / 100 + ((ℓ - 261 : ℕ) : ℝ) * (1 / 100) := by
          have : ℓ - 1 = 260 + (ℓ - 261) := by omega
          rw [this]; push_cast; ring
        rw [hsplit, Real.exp_add, Real.exp_nat_mul]
        have h260 : Real.exp ((260 : ℝ) / 100) ≤ (1346375371 : ℝ) / 100000000 := by
          have := exp_le_expHi (k := 260) le_rfl
          rwa [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at this
        have hpow : (Real.exp (1 / 100)) ^ (ℓ - 261) ≤ (101005017 / 100000000 : ℝ) ^ (ℓ - 261) :=
          pow_le_pow_left₀ (Real.exp_pos _).le exp_one_hundredth_bounds.2 _
        exact mul_le_mul h260 hpow (pow_nonneg (Real.exp_pos _).le _) (by norm_num)
      have hlog_le : Real.log (tP ℓ : ℝ) ≤
          (186439 / 10000 + 1 / 10000000 : ℝ) *
            (((1346375371 : ℝ) / 100000000) * (101005017 / 100000000 : ℝ) ^ (ℓ - 261)) := by
        have h1 := (log_tP_bounds (by omega : 1 ≤ ℓ)).2.1
        have he1 : (1 : ℝ) ≤ Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) := Real.one_le_exp (by positivity)
        have h2 : tR ℓ + 1 / 125000000 ≤ (186439 / 10000 + 1 / 10000000 : ℝ) *
            Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)) := by
          simp only [tR]; nlinarith
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
      have hmul : (3155 / 10000000 : ℝ) *
            (((26583 : ℝ) / 1000000) * (142 / 10000 : ℝ) * (9858 / 10000 : ℝ) ^ (ℓ - 261)) *
            ((178255 : ℝ) / 100000) * Real.log (tP ℓ : ℝ) / (138629 / 100000 : ℝ) ≤
          (3155 / 10000000 : ℝ) *
            (((26583 : ℝ) / 1000000) * (142 / 10000 : ℝ) * (9858 / 10000 : ℝ) ^ (ℓ - 261)) *
            ((178255 : ℝ) / 100000) *
            ((186439 / 10000 + 1 / 10000000 : ℝ) *
              (((1346375371 : ℝ) / 100000000) * (101005017 / 100000000 : ℝ) ^ (ℓ - 261))) /
            (138629 / 100000 : ℝ) := by
        gcongr
      refine hmul.trans_eq ?_
      simp only [Ctail, qA, mul_pow]
      ring
    calc ∑ ℓ ∈ Finset.Icc 261 N, ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4)
        ≤ ∑ ℓ ∈ Finset.Icc 261 N, Ctail * qA ^ (ℓ - 261) := Finset.sum_le_sum hterm_tail
      _ = Ctail * ∑ j ∈ Finset.range (N + 1 - 261), qA ^ j := by
          rw [← Finset.mul_sum]
          refine congrArg (Ctail * ·) ?_
          refine Finset.sum_nbij (fun ℓ ↦ ℓ - 261) ?_ ?_ ?_ ?_
          · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
          · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
          · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨j + 261, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
          · intro _ _; rfl
      _ ≤ Ctail * (1 / (1 - qA)) := by
          apply mul_le_mul_of_nonneg_left _ (by simp only [Ctail]; positivity)
          have hqA_lt : qA < 1 := by simp only [qA]; norm_num
          have hqA_nn : 0 ≤ qA := by simp only [qA]; positivity
          rw [geom_sum_eq hqA_lt.ne]
          have hpow_nn : 0 ≤ qA ^ (N + 1 - 261) := pow_nonneg hqA_nn _
          have h1 : (qA ^ (N + 1 - 261) - 1) / (qA - 1) = (1 - qA ^ (N + 1 - 261)) / (1 - qA) := by
            rw [← neg_div_neg_eq]; ring_nf
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = Ctail / (1 - qA) := by ring
  have hcomb : (17084416539051764957795589665 : ℝ) / (138629 * 10 ^ 25) +
      (3155 / 10000000 : ℝ) * ((26583 : ℝ) / 1000000) * (142 / 10000 : ℝ) *
        ((178255 : ℝ) / 100000) * (186439 / 10000 + 1 / 10000000 : ℝ) *
        ((1346375371 : ℝ) / 100000000) / (138629 / 100000 : ℝ) / (1 - qA) ≤ 11 / 512 := by
    simp only [qA]; norm_num
  linarith

lemma err_div_eps_le {b : ℕ} {ε₀ : ℝ} (hb : 250000000 ≤ b) (hε_lo : 3145 / 10000000 < ε₀) :
    (8500 / (b : ℝ)) / ε₀ ≤ (109 / 1000 : ℝ) * (5 / 6 : ℝ) ^ (tL b - 1) := by
  obtain ⟨hL1, hPle, _⟩ := tL_spec' hb
  set L := tL b
  have hR1_pos : 0 < R1 := lt_trans (by norm_num) R1_bounds.1
  have htRL_ge : R1 + (R1 / 100) * ((L - 1 : ℕ) : ℝ) ≤ tR L := by
    simp only [tR]
    have h1 := Real.add_one_le_exp (((L - 1 : ℕ) : ℝ) * (1 / 100))
    have h2 : R1 * (1 + ((L - 1 : ℕ) : ℝ) * (1 / 100)) ≤ R1 * Real.exp (((L - 1 : ℕ) : ℝ) * (1 / 100)) :=
      mul_le_mul_of_nonneg_left (by linarith) hR1_pos.le
    linarith
  have hPL_ge : (125000000 : ℝ) * (6 / 5 : ℝ) ^ (L - 1) ≤ (tP L : ℝ) := by
    calc (125000000 : ℝ) * (6 / 5 : ℝ) ^ (L - 1)
        ≤ Real.exp R1 * (Real.exp (R1 / 100)) ^ (L - 1) := by
          have h125 : Real.exp R1 = 125000000 := Real.exp_log (by norm_num : (0 : ℝ) < 125000000)
          rw [h125]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) exp_R1_div_100_ge _) (by norm_num)
      _ = Real.exp (R1 + (R1 / 100) * ((L - 1 : ℕ) : ℝ)) := by
          rw [Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ Real.exp (tR L) := Real.exp_le_exp.mpr htRL_ge
      _ ≤ (tP L : ℝ) := Nat.le_ceil _
  have hb_ge : (250000000 : ℝ) * (6 / 5 : ℝ) ^ (L - 1) ≤ (b : ℝ) := by
    have h1 : 2 * tP L ≤ b := by omega
    have h2 : (2 : ℝ) * (tP L : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
    linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hε_pos : 0 < ε₀ := by linarith
  have h1 : (8500 / (b : ℝ)) / ε₀ ≤ 8500 / ((250000000 : ℝ) * (6 / 5 : ℝ) ^ (L - 1) * (3145 / 10000000)) := by
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul hb_ge hε_lo.le (by norm_num) hb_pos.le
  refine h1.trans ?_
  have hpow : 1 / (6 / 5 : ℝ) ^ (L - 1) = (5 / 6 : ℝ) ^ (L - 1) := by
    rw [one_div, ← inv_pow]; norm_num
  have h2 : 8500 / ((250000000 : ℝ) * (6 / 5 : ℝ) ^ (L - 1) * (3145 / 10000000)) =
      (8500 / ((250000000 : ℝ) * (3145 / 10000000))) * (5 / 6 : ℝ) ^ (L - 1) := by
    rw [← hpow]; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma condB_proof {ε₀ : ℝ}
    (hpsi1 : ∀ y : ℝ, 31250000 ≤ y → (9849 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10123 / 10000 : ℝ) * y)
    (hpsi2 : ∀ y : ℝ, (10 : ℝ) ^ 14 ≤ y → (9871 / 10000 : ℝ) * y ≤ psi y ∧ psi y ≤ (10104 / 10000 : ℝ) * y)
    (hm1 : mTier 125000000 (23 / 100)) (hm2 : mTier 4000000000000000 (19 / 100))
    (hsieve : ∀ P : ℕ, 125000000 ≤ P → ∀ s : ℝ, 6 * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ ≤ s →
      winU P ((P : ℝ) ^ s) / (mD (P : ℝ) * Real.log 4) - 1 ≤
        1070 * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * s))
    (hε_lo : 3145 / 10000000 < ε₀) (b : ℕ) (hb : 250000000 ≤ b) :
    8500 / (b : ℝ) + ∑ ℓ ∈ Finset.Icc 1 (tL b),
        ε₀ * (Z (ℓ - 1) - Z ℓ) *
          max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
      ε₀ * Z (tL b) := by
  have hε_pos : 0 < ε₀ := lt_trans (by norm_num) hε_lo
  obtain ⟨hL1, _, _⟩ := tL_spec' hb
  set L := tL b
  -- Factor out ε₀ > 0
  suffices hmain : (8500 / (b : ℝ)) / ε₀ + ∑ ℓ ∈ Finset.Icc 1 L,
      (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤ Z L by
    have hm := mul_le_mul_of_nonneg_left hmain hε_pos.le
    rw [mul_add, mul_div_cancel₀ _ hε_pos.ne', Finset.mul_sum] at hm
    refine (le_of_eq ?_).trans hm
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have herr := err_div_eps_le hb hε_lo
  have hZ_diff_nn : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 ≤ Z (ℓ - 1) - Z ℓ := by
    intro ℓ hℓ; have := Z_anti (ℓ - 1); rw [show ℓ - 1 + 1 = ℓ by omega] at this; linarith
  have heScaled_le : ∀ ℓ ∈ Finset.Icc 1 L, L - ℓ ≤ 440 →
      max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
        (Cert.eScaled ℓ L : ℝ) / 1000000 := by
    intro ℓ hℓ hk440
    rw [Finset.mem_Icc] at hℓ
    obtain ⟨h180, hge180⟩ := winU_exc_bound hpsi1 hpsi2 hm1 hm2 hsieve hb hℓ.1 hℓ.2
    unfold Cert.eScaled
    dsimp only
    split_ifs with hlt
    · have h := h180 hlt
      push_cast; linarith
    · have h := hge180 (by omega)
      exact h.trans (sieveNum_ge (by omega))
  by_cases hL260 : L ≤ 260
  · -- Case 1: 1 ≤ L ≤ 260
    have hchk : Cert.condBLoOk L = true := by
      by_cases h65 : L < 65
      · exact checkAll_true Cert.check_condB_lo_0 hL1 (by omega)
      · by_cases h129 : L < 129
        · exact checkAll_true Cert.check_condB_lo_1 (by omega) (by omega)
        · by_cases h193 : L < 193
          · exact checkAll_true Cert.check_condB_lo_2 (by omega) (by omega)
          · exact checkAll_true Cert.check_condB_lo_3 (by omega) (by omega)
    simp only [Cert.condBLoOk, hL1, hL260, and_self, ↓reduceIte, decide_eq_true_eq] at hchk
    rw [sumListAux_eq Cert.check_dzList (by rw [Cert.check_dzList_len]; omega), zero_add] at hchk
    have hchkR : (Cert.errNum L : ℝ) * 1000000 +
        ((∑ ℓ ∈ Finset.Ico 1 (1 + L), (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.eScaled ℓ L : ℕ) : ℝ) ≤
        (Cert.zNum L : ℝ) * 1000000 := by exact_mod_cast hchk
    have hIcc_eq : Finset.Icc 1 L = Finset.Ico 1 (1 + L) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hsum_le : ∑ ℓ ∈ Finset.Icc 1 L,
          (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
        ((∑ ℓ ∈ Finset.Ico 1 (1 + L), (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.eScaled ℓ L : ℕ) : ℝ) /
          1000000000000 := by
      rw [hIcc_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Ico] at hℓ
      have hℓIcc : ℓ ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr (by omega)
      rw [Z_sub_le hℓ.1 (by omega)]
      have hdz_nn : (0 : ℝ) ≤ ((Cert.zNum (ℓ - 1) - Cert.zNum ℓ : ℕ) : ℝ) / 1000000 :=
        div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left (heScaled_le ℓ hℓIcc (by omega)) hdz_nn
      refine hm.trans_eq ?_
      push_cast; ring
    have herr_L : (8500 / (b : ℝ)) / ε₀ ≤ (Cert.errNum L : ℝ) / 1000000 :=
      herr.trans (errNum_ge hL1 (by omega))
    have hZL : Z L = (Cert.zNum L : ℝ) / 1000000 := by simp only [Z, hL260, ↓reduceIte]
    rw [hZL]
    linarith
  · by_cases hL440 : L ≤ 440
    · -- Case 2: 261 ≤ L ≤ 440
      have hchk : Cert.condBMidOk L = true := by
        by_cases h293 : L < 293
        · exact checkAll_true Cert.check_condB_mid_0 (by omega) (by omega)
        · by_cases h325 : L < 325
          · exact checkAll_true Cert.check_condB_mid_1 (by omega) (by omega)
          · by_cases h357 : L < 357
            · exact checkAll_true Cert.check_condB_mid_2 (by omega) (by omega)
            · by_cases h389 : L < 389
              · exact checkAll_true Cert.check_condB_mid_3 (by omega) (by omega)
              · by_cases h421 : L < 421
                · exact checkAll_true Cert.check_condB_mid_4 (by omega) (by omega)
                · exact checkAll_true Cert.check_condB_mid_5 (by omega) (by omega)
      simp only [Cert.condBMidOk, show 261 ≤ L by omega, hL440, and_self, ↓reduceIte, decide_eq_true_eq] at hchk
      rw [sumListAux_eq Cert.check_dzList (by rw [Cert.check_dzList_len]), zero_add] at hchk
      have hrList_shift : Cert.checkListMatches (fun ℓ ↦ Cert.rPowHi (ℓ - 261)) Cert.rPowHiList 261 = true := by
        have hgen : ∀ (ws : List ℕ) (idx : ℕ),
            Cert.checkListMatches Cert.rPowHi ws idx =
              Cert.checkListMatches (fun ℓ ↦ Cert.rPowHi (ℓ - 261)) ws (idx + 261) := by
          intro ws; induction ws with
          | nil => intro _; simp [Cert.checkListMatches]
          | cons a tl ih =>
            intro idx
            simp only [Cert.checkListMatches, Nat.add_sub_cancel]
            rw [show idx + 261 + 1 = idx + 1 + 261 by omega, ih (idx + 1)]
        simpa using (hgen Cert.rPowHiList 0).symm.trans Cert.check_rPowHiList
      rw [sumListAux_eq hrList_shift (by rw [Cert.check_rPowHiList_len]; omega), zero_add] at hchk
      have hchkR : (Cert.errNum L : ℝ) * 10000000000000000000 +
          ((∑ ℓ ∈ Finset.Ico 1 (1 + 260), (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.eScaled ℓ L : ℕ) : ℝ) *
            10000000000000 +
          ((∑ ℓ ∈ Finset.Ico 261 (261 + (L - 260)), Cert.rPowHi (ℓ - 261) * Cert.eScaled ℓ L : ℕ) : ℝ) *
            ((Cert.zNum 260 : ℝ) * 142) ≤
          (Cert.zNum 260 : ℝ) * (Cert.rPowLo (L - 260) : ℝ) * 10000000000 := by exact_mod_cast hchk
      have hpart : Finset.Icc 1 L = Finset.Ico 1 (1 + 260) ∪ Finset.Ico 261 (261 + (L - 260)) := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico 1 (1 + 260)) (Finset.Ico 261 (261 + (L - 260))) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hs1 : ∑ ℓ ∈ Finset.Ico 1 (1 + 260),
            (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
          ((∑ ℓ ∈ Finset.Ico 1 (1 + 260), (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.eScaled ℓ L : ℕ) : ℝ) /
            1000000000000 := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Ico] at hℓ
        rw [Z_sub_le hℓ.1 (by omega)]
        have hdz_nn : (0 : ℝ) ≤ ((Cert.zNum (ℓ - 1) - Cert.zNum ℓ : ℕ) : ℝ) / 1000000 :=
          div_nonneg (Nat.cast_nonneg _) (by norm_num)
        have hm := mul_le_mul_of_nonneg_left (heScaled_le ℓ (Finset.mem_Icc.mpr (by omega)) (by omega)) hdz_nn
        refine hm.trans_eq ?_; push_cast; ring
      have hs2 : ∑ ℓ ∈ Finset.Ico 261 (261 + (L - 260)),
            (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
          ((∑ ℓ ∈ Finset.Ico 261 (261 + (L - 260)), Cert.rPowHi (ℓ - 261) * Cert.eScaled ℓ L : ℕ) : ℝ) *
            ((Cert.zNum 260 : ℝ) * 142) / 10000000000000000000000000 := by
        rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Ico] at hℓ
        rw [Z_sub_gt hℓ.1]
        have hr_le : (9858 / 10000 : ℝ) ^ (ℓ - 261) ≤ (Cert.rPowHi (ℓ - 261) : ℝ) / 1000000000 :=
          rPowHi_ge (by omega)
        have hz260_nn : (0 : ℝ) ≤ (Cert.zNum 260 : ℝ) / 1000000 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
        have hZ_le : ((Cert.zNum 260 : ℝ) / 1000000) * (142 / 10000 : ℝ) * (9858 / 10000 : ℝ) ^ (ℓ - 261) ≤
            ((Cert.zNum 260 : ℝ) / 1000000) * (142 / 10000 : ℝ) * ((Cert.rPowHi (ℓ - 261) : ℝ) / 1000000000) :=
          mul_le_mul_of_nonneg_left hr_le (mul_nonneg hz260_nn (by norm_num))
        have hZ_rhs_nn : 0 ≤ ((Cert.zNum 260 : ℝ) / 1000000) * (142 / 10000 : ℝ) *
            ((Cert.rPowHi (ℓ - 261) : ℝ) / 1000000000) :=
          mul_nonneg (mul_nonneg hz260_nn (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        have he_le := heScaled_le ℓ (Finset.mem_Icc.mpr (by omega)) (by omega)
        have hm := mul_le_mul hZ_le he_le (le_max_left _ _) hZ_rhs_nn
        refine hm.trans_eq ?_; push_cast; ring
      have herr_L : (8500 / (b : ℝ)) / ε₀ ≤ (Cert.errNum L : ℝ) / 1000000 := herr.trans (errNum_ge hL1 hL440)
      have hZL : ((Cert.zNum 260 : ℝ) / 1000000) * ((Cert.rPowLo (L - 260) : ℝ) / 1000000000) ≤ Z L := by
        simp only [Z, hL260, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (rPowLo_le (by omega)) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      linarith
    · -- Case 3: L ≥ 441!
      have hL441 : 441 ≤ L := by omega
      set r : ℝ := 9858 / 10000
      have hr_pos : 0 < r := by simp only [r]; norm_num
      have hZL_eq : Z L = ((Cert.zNum 260 : ℝ) / 1000000) * r ^ (L - 260) := by
        simp only [Z, hL260, ↓reduceIte, r]
      have hZL_pos : 0 < Z L := Z_pos L
      -- Split Icc 1 L into P2 (Icc 1 260) ∪ P1 (Icc 261 (L - 180)) ∪ Near (Icc (L - 179) L)
      have hpart1 : Finset.Icc 1 L = Finset.Icc 1 260 ∪ Finset.Icc 261 L := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 260) (Finset.Icc 261 L) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hpart2 : Finset.Icc 261 L = Finset.Icc 261 (L - 180) ∪ Finset.Icc (L - 179) L := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj2 : Disjoint (Finset.Icc 261 (L - 180)) (Finset.Icc (L - 179) L) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2]
      -- Sub-bound 3a: Err ≤ (1 / 10^6) * Z L
      have herr_tail : (8500 / (b : ℝ)) / ε₀ ≤ (1 / 1000000 : ℝ) * Z L := by
        rw [hZL_eq, Cert.check_vals.2.2.2.2.2.2.2.2.1]
        have hpow_split : (5 / 6 : ℝ) ^ (L - 1) = (5 / 6 : ℝ) ^ 259 * (5 / 6 : ℝ) ^ (L - 260) := by
          rw [← pow_add, show L - 1 = 259 + (L - 260) by omega]
        have h1 : (5 / 6 : ℝ) ^ 259 ≤ (5 / 6 : ℝ) ^ 100 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
        have h2 : (5 / 6 : ℝ) ^ (L - 260) ≤ r ^ (L - 260) :=
          pow_le_pow_left₀ (by norm_num) (by simp only [r]; norm_num) _
        calc (8500 / (b : ℝ)) / ε₀
            ≤ (109 / 1000 : ℝ) * ((5 / 6 : ℝ) ^ 259 * (5 / 6 : ℝ) ^ (L - 260)) := by rw [← hpow_split]; exact herr
          _ ≤ (109 / 1000 : ℝ) * ((5 / 6 : ℝ) ^ 100 * r ^ (L - 260)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)) (by norm_num)
          _ = ((109 / 1000 : ℝ) * (5 / 6 : ℝ) ^ 100) * r ^ (L - 260) := by ring
          _ ≤ ((1 / 1000000 : ℝ) * ((26583 : ℝ) / 1000000)) * r ^ (L - 260) :=
              mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr_pos.le _)
          _ = (1 / 1000000 : ℝ) * (((26583 : ℝ) / 1000000) * r ^ (L - 260)) := by ring
      -- Helper: for 261 ≤ ℓ ≤ L, (Z (ℓ - 1) - Z ℓ) = Z L * ((142 / 9858) * (10000 / 9858) ^ (L - ℓ))
      have hZ_ratio : ∀ ℓ : ℕ, 261 ≤ ℓ → ℓ ≤ L →
          Z (ℓ - 1) - Z ℓ = Z L * ((142 / 9858 : ℝ) * (10000 / 9858 : ℝ) ^ (L - ℓ)) := by
        intro ℓ hℓ1 hℓ2
        rw [Z_sub_gt hℓ1, hZL_eq]
        have hpow_r : r ^ (L - 260) = r ^ (ℓ - 261) * r * r ^ (L - ℓ) := by
          rw [← pow_succ, ← pow_add, show L - 260 = (ℓ - 261) + 1 + (L - ℓ) by omega]
        rw [hpow_r]
        have hinv : r ^ (L - ℓ) * (10000 / 9858 : ℝ) ^ (L - ℓ) = 1 := by
          rw [← mul_pow]; simp only [r]; norm_num
        calc ((Cert.zNum 260 : ℝ) / 1000000) * (142 / 10000 : ℝ) * r ^ (ℓ - 261)
            = ((Cert.zNum 260 : ℝ) / 1000000) * (r ^ (ℓ - 261) * r) * (142 / 9858 : ℝ) * 1 := by
              simp only [r]; ring
          _ = ((Cert.zNum 260 : ℝ) / 1000000) * (r ^ (ℓ - 261) * r) * (142 / 9858 : ℝ) *
                (r ^ (L - ℓ) * (10000 / 9858 : ℝ) ^ (L - ℓ)) := by rw [hinv]
          _ = ((Cert.zNum 260 : ℝ) / 1000000) * (r ^ (ℓ - 261) * r * r ^ (L - ℓ)) *
                ((142 / 9858 : ℝ) * (10000 / 9858 : ℝ) ^ (L - ℓ)) := by ring
      -- Sub-bound 3b: Near tail (Icc (L - 179) L) ≤ near_inf * Z L
      have hnear : ∑ ℓ ∈ Finset.Icc (L - 179) L,
            (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
          ((142 / 9858 : ℝ) * (625302348747107 : ℝ) / 10000000000000) * Z L := by
        have hsum : ∑ ℓ ∈ Finset.Icc (L - 179) L,
              (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
            Z L * ((142 / 9858 : ℝ) * (((∑ k ∈ Finset.range 180, Cert.invRPowHi k * Cert.excNum 3 k : ℕ) : ℝ) /
              10000000000000)) := by
          calc ∑ ℓ ∈ Finset.Icc (L - 179) L,
                (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1)
              ≤ ∑ ℓ ∈ Finset.Icc (L - 179) L,
                  Z L * ((142 / 9858 : ℝ) * (((Cert.invRPowHi (L - ℓ) * Cert.excNum 3 (L - ℓ) : ℕ) : ℝ) /
                    10000000000000)) := by
                refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
                rw [Finset.mem_Icc] at hℓ
                rw [hZ_ratio ℓ (by omega) hℓ.2]
                have htier3 : Cert.tierOf ℓ = 3 := by unfold Cert.tierOf; simp only [show 260 ≤ ℓ by omega, ↓reduceIte]
                have he := (winU_exc_bound (ℓ := ℓ) hpsi1 hpsi2 hm1 hm2 hsieve hb (by omega) hℓ.2).1 (by omega)
                rw [htier3] at he
                have hinv := invRPowHi_ge (d := L - ℓ) (by omega)
                have hZ_fac : Z L * ((142 / 9858 : ℝ) * (10000 / 9858 : ℝ) ^ (L - ℓ)) ≤
                    Z L * ((142 / 9858 : ℝ) * ((Cert.invRPowHi (L - ℓ) : ℝ) / 1000000000)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num)) hZL_pos.le
                have hZ_fac_nn : 0 ≤ Z L * ((142 / 9858 : ℝ) * ((Cert.invRPowHi (L - ℓ) : ℝ) / 1000000000)) :=
                  mul_nonneg hZL_pos.le (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
                have hm := mul_le_mul hZ_fac he (le_max_left _ _) hZ_fac_nn
                refine hm.trans_eq ?_; push_cast; ring
            _ = Z L * ((142 / 9858 : ℝ) * (((∑ k ∈ Finset.range 180, Cert.invRPowHi k * Cert.excNum 3 k : ℕ) : ℝ) /
                  10000000000000)) := by
                rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_nbij (fun ℓ ↦ L - ℓ) ?_ ?_ ?_ ?_
                · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
                · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
                · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
                  exact ⟨L - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
                · intro _ _; rfl
        have htree := sumTree_eq (fun k ↦ if k < 180 then Cert.invRPowHi k * Cert.excNum 3 k else 0) 0 8
        rw [Cert.check_near_inf] at htree
        have hnat : ∑ k ∈ Finset.range 180, Cert.invRPowHi k * Cert.excNum 3 k = 625302348747107 := by
          rw [htree, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext k; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]; norm_num; omega
        rw [hnat] at hsum
        linarith
      -- Sub-bound 3c: Part 1 (Icc 261 (L - 180)) ≤ G_tail * (1 - q^(L - 440)) * Z L
      set q : ℝ := (9 / 10 : ℝ) / r
      set G_tail : ℝ := (142 / 9858 : ℝ) * ((13122407710 : ℝ) / 1000000000) * (24 / 1000 : ℝ) / (1 - q)
      have hq_pos : 0 < q := by simp only [q, r]; norm_num
      have hq_lt1 : q < 1 := by simp only [q, r]; norm_num
      have hP1 : ∑ ℓ ∈ Finset.Icc 261 (L - 180),
            (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
          G_tail * (1 - q ^ (L - 440)) * Z L := by
        have hterm : ∀ ℓ ∈ Finset.Icc 261 (L - 180),
            (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
            (Z L * ((142 / 9858 : ℝ) * ((13122407710 : ℝ) / 1000000000) * (24 / 1000 : ℝ))) *
              q ^ (L - 180 - ℓ) := by
          intro ℓ hℓ
          rw [Finset.mem_Icc] at hℓ
          rw [hZ_ratio ℓ hℓ.1 (by omega)]
          have he := (winU_exc_bound (ℓ := ℓ) hpsi1 hpsi2 hm1 hm2 hsieve hb (by omega) (by omega)).2 (by omega)
          have hpow : (10000 / 9858 : ℝ) ^ (L - ℓ) = (10000 / 9858 : ℝ) ^ 180 * (10000 / 9858 : ℝ) ^ (L - 180 - ℓ) := by
            rw [← pow_add, show L - ℓ = 180 + (L - 180 - ℓ) by omega]
          have hinv180 : (10000 / 9858 : ℝ) ^ 180 ≤ (13122407710 : ℝ) / 1000000000 := by
            have := invRPowHi_ge (d := 180) le_rfl
            rwa [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at this
          have hsub_eq : L - ℓ - 180 = L - 180 - ℓ := by omega
          change max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
            (24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (L - ℓ - 180) at he
          rw [hsub_eq] at he
          have hZ_fac : Z L * ((142 / 9858 : ℝ) * (10000 / 9858 : ℝ) ^ (L - ℓ)) ≤
              Z L * ((142 / 9858 : ℝ) * (((13122407710 : ℝ) / 1000000000) *
                (10000 / 9858 : ℝ) ^ (L - 180 - ℓ))) := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv180 (pow_nonneg (by norm_num) _)) (by norm_num)) hZL_pos.le
          have hZ_fac_nn : 0 ≤ Z L * ((142 / 9858 : ℝ) * (((13122407710 : ℝ) / 1000000000) *
              (10000 / 9858 : ℝ) ^ (L - 180 - ℓ))) :=
            mul_nonneg hZL_pos.le (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)))
          have hm := mul_le_mul hZ_fac he (le_max_left _ _) hZ_fac_nn
          refine hm.trans_eq ?_
          have hq_pow : (10000 / 9858 : ℝ) ^ (L - 180 - ℓ) * (9 / 10 : ℝ) ^ (L - 180 - ℓ) =
              q ^ (L - 180 - ℓ) := by
            rw [← mul_pow]; exact congrArg (· ^ (L - 180 - ℓ)) (by simp only [q, r]; ring)
          calc Z L * ((142 / 9858 : ℝ) * (((13122407710 : ℝ) / 1000000000) * (10000 / 9858 : ℝ) ^ (L - 180 - ℓ))) *
                ((24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (L - 180 - ℓ))
              = (Z L * ((142 / 9858 : ℝ) * ((13122407710 : ℝ) / 1000000000) * (24 / 1000 : ℝ))) *
                ((10000 / 9858 : ℝ) ^ (L - 180 - ℓ) * (9 / 10 : ℝ) ^ (L - 180 - ℓ)) := by ring
            _ = _ := by rw [hq_pow]
        set C1 : ℝ := Z L * ((142 / 9858 : ℝ) * ((13122407710 : ℝ) / 1000000000) * (24 / 1000 : ℝ))
        calc ∑ ℓ ∈ Finset.Icc 261 (L - 180),
              (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1)
            ≤ ∑ ℓ ∈ Finset.Icc 261 (L - 180), C1 * q ^ (L - 180 - ℓ) := Finset.sum_le_sum hterm
          _ = C1 * ∑ j ∈ Finset.range (L - 440), q ^ j := by
              rw [← Finset.mul_sum]
              refine congrArg (C1 * ·) ?_
              refine Finset.sum_nbij (fun ℓ ↦ L - 180 - ℓ) ?_ ?_ ?_ ?_
              · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
              · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
              · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
                exact ⟨L - 180 - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
              · intro _ _; rfl
          _ = C1 * ((1 - q ^ (L - 440)) / (1 - q)) := by
              rw [geom_sum_eq hq_lt1.ne]
              refine congrArg (C1 * ·) ?_
              rw [← neg_div_neg_eq]; ring_nf
          _ = G_tail * (1 - q ^ (L - 440)) * Z L := by simp only [C1, G_tail]; ring
      -- Sub-bound 3d: Part 2 (Icc 1 260) ≤ G_tail * q^(L - 440) * Z L
      have hP2 : ∑ ℓ ∈ Finset.Icc 1 260,
            (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
          G_tail * q ^ (L - 440) * Z L := by
        have hsum : ∑ ℓ ∈ Finset.Icc 1 260,
              (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
            (9 / 10 : ℝ) ^ (L - 440) *
              (((∑ ℓ ∈ Finset.Icc 1 260, (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.sieveNum (260 - ℓ) : ℕ) : ℝ) /
                1000000000000) := by
          rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          rw [Finset.mem_Icc] at hℓ
          rw [Z_sub_le hℓ.1 hℓ.2]
          have he := (winU_exc_bound (ℓ := ℓ) hpsi1 hpsi2 hm1 hm2 hsieve hb hℓ.1 (by omega)).2 (by omega)
          change max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
            (24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (L - ℓ - 180) at he
          have hpow : (9 / 10 : ℝ) ^ (L - ℓ - 180) = (9 / 10 : ℝ) ^ (L - 440) * (9 / 10 : ℝ) ^ (260 - ℓ) := by
            rw [← pow_add, show L - ℓ - 180 = (L - 440) + (260 - ℓ) by omega]
          have hsiv : (24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (L - ℓ - 180) ≤
              (9 / 10 : ℝ) ^ (L - 440) * ((Cert.sieveNum (260 - ℓ) : ℝ) / 1000000) := by
            rw [hpow, show (24 / 1000 : ℝ) * ((9 / 10 : ℝ) ^ (L - 440) * (9 / 10 : ℝ) ^ (260 - ℓ)) =
                (9 / 10 : ℝ) ^ (L - 440) * ((24 / 1000 : ℝ) * (9 / 10 : ℝ) ^ (260 - ℓ)) by ring]
            exact mul_le_mul_of_nonneg_left (sieveNum_ge (by omega)) (pow_nonneg (by norm_num) _)
          have hdz_nn : (0 : ℝ) ≤ ((Cert.zNum (ℓ - 1) - Cert.zNum ℓ : ℕ) : ℝ) / 1000000 :=
            div_nonneg (Nat.cast_nonneg _) (by norm_num)
          have hm := mul_le_mul_of_nonneg_left (he.trans hsiv) hdz_nn
          refine hm.trans_eq ?_; push_cast; ring
        have htree := sumTree_eq (fun ℓ ↦ if 1 ≤ ℓ ∧ ℓ ≤ 260 then (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.sieveNum (260 - ℓ) else 0) 0 9
        rw [Cert.check_P2_440] at htree
        have hnat : ∑ ℓ ∈ Finset.Icc 1 260, (Cert.zNum (ℓ - 1) - Cert.zNum ℓ) * Cert.sieveNum (260 - ℓ) = 24544608 := by
          rw [htree, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]; norm_num; omega
        rw [hnat] at hsum
        have hZL_lo : ((26583 : ℝ) / 1000000) * ((76205498 : ℝ) / 1000000000) * r ^ (L - 440) ≤ Z L := by
          rw [hZL_eq, Cert.check_vals.2.2.2.2.2.2.2.2.1]
          have hpow : r ^ (L - 260) = r ^ 180 * r ^ (L - 440) := by
            rw [← pow_add, show L - 260 = 180 + (L - 440) by omega]
          rw [hpow]
          have hr180 : (76205498 : ℝ) / 1000000000 ≤ r ^ 180 := by
            have := rPowLo_le (d := 180) le_rfl
            rwa [Cert.check_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at this
          calc ((26583 : ℝ) / 1000000) * ((76205498 : ℝ) / 1000000000) * r ^ (L - 440)
              ≤ ((26583 : ℝ) / 1000000) * r ^ 180 * r ^ (L - 440) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr180 (by norm_num)) (pow_nonneg hr_pos.le _)
            _ = _ := by ring
        have hP2_le_G : (24544608 : ℝ) / 1000000000000 ≤
            G_tail * (((26583 : ℝ) / 1000000) * ((76205498 : ℝ) / 1000000000)) := by
          simp only [G_tail, q, r]; norm_num
        have hq_eq : (9 / 10 : ℝ) ^ (L - 440) = q ^ (L - 440) * r ^ (L - 440) := by
          rw [← mul_pow]; exact congrArg (· ^ (L - 440)) (by simp only [q]; field_simp [hr_pos.ne'])
        have hG_nn : 0 ≤ G_tail := by simp only [G_tail, q, r]; norm_num
        calc ∑ ℓ ∈ Finset.Icc 1 260,
              (Z (ℓ - 1) - Z ℓ) * max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1)
            ≤ q ^ (L - 440) * r ^ (L - 440) * ((24544608 : ℝ) / 1000000000000) := by rw [← hq_eq]; exact hsum
          _ ≤ q ^ (L - 440) * r ^ (L - 440) *
                (G_tail * (((26583 : ℝ) / 1000000) * ((76205498 : ℝ) / 1000000000))) :=
              mul_le_mul_of_nonneg_left hP2_le_G (mul_nonneg (pow_nonneg hq_pos.le _) (pow_nonneg hr_pos.le _))
          _ = G_tail * q ^ (L - 440) *
                (((26583 : ℝ) / 1000000) * ((76205498 : ℝ) / 1000000000) * r ^ (L - 440)) := by ring
          _ ≤ G_tail * q ^ (L - 440) * Z L :=
              mul_le_mul_of_nonneg_left hZL_lo (mul_nonneg hG_nn (pow_nonneg hq_pos.le _))
      -- Combine 3a + 3b + 3c + 3d!
      have htot_coef : (1 / 1000000 : ℝ) + (142 / 9858 : ℝ) * (625302348747107 : ℝ) / 10000000000000 + G_tail ≤ 1 := by
        simp only [G_tail, q, r]; norm_num
      have hsum_P12 : G_tail * (1 - q ^ (L - 440)) * Z L + G_tail * q ^ (L - 440) * Z L = G_tail * Z L := by ring
      have hfinal : ((1 / 1000000 : ℝ) + (142 / 9858 : ℝ) * (625302348747107 : ℝ) / 10000000000000 + G_tail) * Z L ≤
          1 * Z L := mul_le_mul_of_nonneg_right htot_coef hZL_pos.le
      linarith

end Erdos542H4

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R4.H4 := by
  intro hpsi1 hpsi2 hm1 hm2 hsieve ε₀ hε_lo hε_hi
  exact ⟨Erdos542H4.Z, Erdos542H4.Z_zero, Erdos542H4.Z_pos, Erdos542H4.Z_anti, Erdos542H4.Z_tendsto,
    Erdos542H4.condA_proof hm1 hm2 hε_hi,
    Erdos542H4.condB_proof hpsi1 hpsi2 hm1 hm2 hsieve hε_lo⟩
