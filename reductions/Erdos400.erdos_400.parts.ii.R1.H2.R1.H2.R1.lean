import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

-- Credit: @William7743
/-!
# Prime digit tests for concentration of the factorial excess

For a proposed tuple, Legendre's formula gives an integer test at each
prime up to n, as in Eric Li, Lemma 3.1 (https://arxiv.org/abs/2606.23661).
The first step identifies the thresholds attained by these
tuples. The second asks how often two tests two grid steps apart give the same
answer. A bounded normalized excess turns exceptional-set counts into
a variance estimate, allowing the center to vary with the sample size.

The logarithmic upper bound used below is due to Erdős and Graham;
the Lean proof is adapted from @jonas-klesen's merged proof of the upper
bound variant in proofs/Erdos400.erdos_400.variants.upper_bound.lean.
-/
open Filter Finset Nat
open scoped Topology Classical

namespace OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1

/-
Binary-digit and factorial estimates adapted from the merged proof of Erdős Problem 400's
upper bound by @jonas-klesen.
Upstream license: Apache-2.0.
Source: https://github.com/lefttosolve2/open-math-agents/blob/31dcb624fe0798da7a8dce98871e7a88fb3ad97a/proofs/Erdos400.erdos_400.variants.upper_bound.lean
-/

open Nat Finset

private lemma digit_sum_le_log (m n : ℕ) (hmn : m ≤ n) : (Nat.digits 2 m).sum ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : (Nat.digits 2 m).sum ≤ (Nat.digits 2 m).length • 1 :=
      List.sum_le_card_nsmul _ _ (fun d hd => by
        have := Nat.digits_lt_base (by norm_num : 1 < 2) hd
        omega)
    rw [Nat.digits_len 2 m (by norm_num) (by omega), smul_eq_mul, mul_one] at h1
    have h2 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hmn
    omega

private lemma legendre_two (m : ℕ) : m = padicValNat 2 (m !) + (Nat.digits 2 m).sum := by
  have h : 1 * padicValNat 2 (m !) = m - (Nat.digits 2 m).sum :=
    sub_one_mul_padicValNat_factorial (p := 2) m
  have h2 := Nat.digit_sum_le 2 m
  omega

private lemma le_of_factorial_dvd (a n : ℕ) (hn : 0 < n) (h : a ! ∣ n !) : a ≤ n := by
  by_contra hlt
  have h1 : n ! < a ! := (Nat.factorial_lt hn).2 (by omega)
  have h2 : a ! ≤ n ! := Nat.le_of_dvd (Nat.factorial_pos n) h
  omega

private lemma factorial_product_bound (k n : ℕ) (hn : 0 < n) (a : Fin k → ℕ) (h : (∏ i, (a i)!) ∣ n !) :
    (∑ i, a i) - n ≤ k * (Nat.log 2 n + 1) := by
  have hle : ∀ i, a i ≤ n := fun i =>
    le_of_factorial_dvd _ _ hn
      ((Finset.dvd_prod_of_mem (fun i => (a i)!) (Finset.mem_univ i)).trans h)
  have hpow : 2 ^ (∑ i, padicValNat 2 ((a i)!)) ∣ n ! := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_padicValNat_dvd)).trans h
  have hv : ∑ i, padicValNat 2 ((a i)!) ≤ padicValNat 2 (n !) :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).1 hpow
  have hn' := legendre_two n
  have hsum : ∑ i, a i ≤ ∑ i, (padicValNat 2 ((a i)!) + (Nat.log 2 n + 1)) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := legendre_two (a i)
    have h2 := digit_sum_le_log (a i) n (hle i)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

lemma g_ratio_bounded (k : ℕ) (hk : 2 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 2 ≤ n → |(Erdos400.g k n : ℝ) / Real.log (n : ℝ)| ≤ M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨(k : ℝ) * (2 / Real.log 2), mul_nonneg (by linarith) (by positivity), ?_⟩
  intro n hn
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2n : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h2n
  have hlogn : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog2n
  have hg : Erdos400.g k n ≤ k * (Nat.log 2 n + 1) := by
    unfold Erdos400.g
    apply csSup_le'
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact factorial_product_bound k n (by omega) a ha
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hone : 1 ≤ Real.log n / Real.log 2 := by
    rwa [le_div_iff₀ hlog2, one_mul]
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogn.le), div_le_iff₀ hlogn]
  calc
    (Erdos400.g k n : ℝ) ≤ (k : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hg
    _ ≤ (k : ℝ) * (Real.log n / Real.log 2 + Real.log n / Real.log 2) := by gcongr
    _ = (k : ℝ) * (2 / Real.log 2) * Real.log n := by ring

private theorem sum_sq_center_le (s : Finset ℕ) (u : ℕ → ℝ) (X c : ℝ)
    (hX : 0 < X) (hcard : (s.card : ℝ) = X - 1) :
    (∑ n ∈ s, (u n - (∑ j ∈ s, u j) / X)^2) ≤ (∑ n ∈ s, (u n - c)^2) + c^2 := by
  let m := (∑ j ∈ s, u j) / X
  have hm : (∑ j ∈ s, u j) = X * m := by
    dsimp only [m]
    rw [mul_comm X, div_mul_cancel₀ _ hX.ne']
  have expand (a : ℝ) : (∑ n ∈ s, (u n - a)^2) =
      (∑ n ∈ s, (u n)^2) - (2 * a) * (∑ n ∈ s, u n) + (s.card : ℝ) * a^2 := by
    have term (n : ℕ) : (u n - a)^2 = (u n)^2 - (2 * a) * u n + a^2 := by ring
    simp_rw [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  change (∑ n ∈ s, (u n - m)^2) ≤ _
  have identity : (∑ n ∈ s, (u n - c)^2) + c^2 =
      (∑ n ∈ s, (u n - m)^2) + m^2 + X * (c - m)^2 := by
    rw [expand c, expand m, hm, hcard]
    ring
  rw [identity]
  exact (le_add_of_nonneg_right (sq_nonneg m)).trans
    (le_add_of_nonneg_right (mul_nonneg hX.le (sq_nonneg _)))

open scoped Classical in
theorem variance_of_bands (u : ℕ → ℝ) (M K L : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hL : 0 < L) (hu : ∀ n, 2 ≤ n → |u n| ≤ M)
    (hb : ∀ q : ℕ, 1 ≤ q → ∀ᶠ x : ℕ in atTop, ∃ c : ℝ, 0 ≤ c ∧ c ≤ K ∧
      (((Finset.Icc 2 x).filter (fun n => ¬ (c ≤ u n ∧ u n < c + L / (q : ℝ)))).card : ℝ)
      ≤ (x : ℝ) / (q : ℝ)) :
    Tendsto (fun x : ℕ =>
      (∑ n ∈ Finset.Icc 2 x, (u n - (∑ j ∈ Finset.Icc 2 x, u j) / (x : ℝ))^2) / (x : ℝ))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := L^2 + (M + K)^2 + K^2
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨q, hq⟩ := exists_nat_gt (C / ε)
  have hqpos : 0 < (q : ℝ) := (div_pos hC hε).trans hq
  have hqnat : 1 ≤ q := by exact_mod_cast hqpos
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hqnat
  have hCq : C / (q : ℝ) < ε := by
    apply (div_lt_iff₀ hqpos).mpr
    simpa only [mul_comm ε] using (div_lt_iff₀ hε).mp hq
  filter_upwards [hb q hqnat, eventually_ge_atTop (max 2 q)] with x hxband hxlarge
  obtain ⟨c, hc0, hcK, hbad⟩ := hxband
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hxlarge
  have hqx : (q : ℝ) ≤ x := by exact_mod_cast (le_max_right 2 q).trans hxlarge
  have hxpos : 0 < (x : ℝ) := hqpos.trans_le hqx
  let s := Finset.Icc 2 x
  have hs : (s.card : ℝ) = (x : ℝ) - 1 := by
    have hnat : s.card = x - 1 := by dsimp only [s]; rw [Nat.card_Icc]; omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
  have hsle : (s.card : ℝ) ≤ (x : ℝ) := by linarith only [hs]
  let good := fun n : ℕ => c ≤ u n ∧ u n < c + L / (q : ℝ)
  have hgoodcard : ((s.filter good).card : ℝ) ≤ (x : ℝ) :=
    (by exact_mod_cast Finset.card_filter_le s good : ((s.filter good).card : ℝ) ≤ s.card).trans hsle
  have hwide : (L / (q : ℝ))^2 ≤ L^2 / (q : ℝ) := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg L) hqpos
    nlinarith only [mul_nonneg hqpos.le (sub_nonneg.mpr hqone)]
  have hgoodsum : (∑ n ∈ s.filter good, (u n - c)^2) ≤ (x : ℝ) * (L^2 / (q : ℝ)) := by
    calc
      (∑ n ∈ s.filter good, (u n - c)^2) ≤ ∑ _n ∈ s.filter good, L^2 / (q : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have h := (Finset.mem_filter.mp hn).2
        have hu0 : 0 ≤ u n - c := sub_nonneg.mpr h.1
        have hul : u n - c ≤ L / (q : ℝ) := (sub_lt_iff_lt_add.mpr (by simpa [add_comm] using h.2)).le
        exact (pow_le_pow_left₀ hu0 hul 2).trans hwide
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hgoodcard (div_nonneg (sq_nonneg _) hqpos.le)
  have hbadsum : (∑ n ∈ s.filter (fun n => ¬ good n), (u n - c)^2) ≤
      ((x : ℝ) / (q : ℝ)) * (M + K)^2 := by
    calc
      (∑ n ∈ s.filter (fun n => ¬ good n), (u n - c)^2) ≤
          ∑ _n ∈ s.filter (fun n => ¬ good n), (M + K)^2 := by
        apply Finset.sum_le_sum
        intro n hn
        have hn2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        obtain ⟨hunl, hunu⟩ := abs_le.mp (hu n hn2)
        have habs : |u n - c| ≤ M + K := abs_le.mpr
          ⟨by linarith only [hunl, hcK], by linarith only [hunu, hc0, hK]⟩
        exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (add_nonneg hM hK)] using habs)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hbad (sq_nonneg _)
  have hc2 : c^2 ≤ ((x : ℝ) / (q : ℝ)) * K^2 := by
    have hratio : (1 : ℝ) ≤ (x : ℝ) / (q : ℝ) := (le_div_iff₀ hqpos).mpr (by simpa using hqx)
    calc
      c^2 ≤ K^2 := pow_le_pow_left₀ hc0 hcK 2
      _ = 1 * K^2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  let numerator := ∑ n ∈ s, (u n - (∑ j ∈ s, u j) / (x : ℝ))^2
  have hnum0 : 0 ≤ numerator := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change dist (numerator / (x : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum0 hxpos.le)]
  calc
    numerator / (x : ℝ) ≤ C / (q : ℝ) := by
      apply (div_le_iff₀ hxpos).mpr
      calc
        numerator ≤ (∑ n ∈ s, (u n - c)^2) + c^2 := sum_sq_center_le s u x c hxpos hs
        _ ≤ (x : ℝ) * (L^2 / (q : ℝ)) + ((x : ℝ) / (q : ℝ)) * (M + K)^2 +
            ((x : ℝ) / (q : ℝ)) * K^2 := by
          rw [← Finset.sum_filter_add_sum_filter_not s good (fun n => (u n - c)^2)]
          exact add_le_add (add_le_add hgoodsum hbadsum) hc2
        _ = C / (q : ℝ) * (x : ℝ) := by dsimp only [C]; ring
    _ < ε := hCq

theorem hit_power_iff (g n q t : ℕ) (hn : 2 ≤ n) (hq : 1 ≤ q) :
    n ^ t ≤ 2 ^ (q * g) ↔
      (t : ℝ) / ((q : ℝ) * Real.log 2) ≤ (g : ℝ) / Real.log (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn'
  have hq_pos : 0 < (q : ℝ) := lt_of_lt_of_le (by norm_num) hq'
  have hn_log : 0 < Real.log (n : ℝ) := Real.log_pos (lt_of_lt_of_le (by norm_num) hn')
  have h2_log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log_iff (pow_pos hn_pos t)
    (pow_pos (by norm_num : (0 : ℝ) < 2) (q * g))
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul] at hlog
  rw [div_le_div_iff₀ (mul_pos hq_pos h2_log) hn_log]
  have hcast : n ^ t ≤ 2 ^ (q * g) ↔ (n : ℝ) ^ t ≤ (2 : ℝ) ^ (q * g) := by
    exact_mod_cast (Iff.rfl : n ^ t ≤ 2 ^ (q * g) ↔ n ^ t ≤ 2 ^ (q * g))
  rw [hcast, ← hlog]
  rw [mul_comm (q : ℝ) (g : ℝ), mul_assoc]

theorem band_iff (g n q t : ℕ) (hn : 2 ≤ n) (hq : 1 ≤ q) :
    (n ^ t ≤ 2 ^ (q * g) ∧ ¬ n ^ (t + 2) ≤ 2 ^ (q * g)) ↔
      (t : ℝ) / ((q : ℝ) * Real.log 2) ≤ (g : ℝ) / Real.log (n : ℝ) ∧
      (g : ℝ) / Real.log (n : ℝ) <
        (t : ℝ) / ((q : ℝ) * Real.log 2) + (2 / Real.log 2) / (q : ℝ) := by
  rw [hit_power_iff g n q t hn hq, hit_power_iff g n q (t + 2) hn hq, not_le]
  rw [Nat.cast_add, Nat.cast_ofNat, add_div]
  rw [div_div, mul_comm (Real.log 2) (q : ℝ)]

/-- Each threshold for the maximal factorial excess is a finite digit-sum feasibility test. -/
def H1 : Prop :=
  ∀ k n q t : ℕ, 2 ≤ n →
    (n ^ t ≤ 2 ^ (q * Erdos400.g k n) ↔
      ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧
        (∀ p : ℕ, p.Prime → p ≤ n →
          (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum) ∧
        n ^ t ≤ 2 ^ (q * ((∑ i, a i) - n)))

/-- At every resolution q, all but x/q indices lie in a common band of two grid cells. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ K : ℕ, ∀ q : ℕ, 1 ≤ q → ∀ᶠ x : ℕ in atTop,
    let hit (n t : ℕ) := ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ≤ n →
        (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum) ∧
      n ^ t ≤ 2 ^ (q * ((∑ i, a i) - n))
    ∃ t : ℕ, t ≤ K * q ∧
      q * ((Icc 2 x).filter (fun n => ¬ (hit n t ∧ ¬ hit n (t + 2)))).card ≤ x

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1.H2 := by
  classical
  intro hDigits hRows k hk
  obtain ⟨M, hM, hBound⟩ := g_ratio_bounded k hk
  obtain ⟨K, hK⟩ := hRows k hk
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u (n : ℕ) : ℝ := (Erdos400.g k n : ℝ) / Real.log (n : ℝ)
  let hit (n t q : ℕ) := ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧
    (∀ p : ℕ, p.Prime → p ≤ n →
      (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum) ∧
    n ^ t ≤ 2 ^ (q * ((∑ i, a i) - n))
  apply variance_of_bands u M ((K : ℝ) / Real.log 2) (2 / Real.log 2) hM
      (by positivity) (by positivity) hBound
  intro q hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  filter_upwards [hK q hq] with x hx
  obtain ⟨t, ht, hcount⟩ := hx
  let c : ℝ := (t : ℝ) / ((q : ℝ) * Real.log 2)
  refine ⟨c, by dsimp [c]; positivity, ?_, ?_⟩
  · dsimp only [c]
    rw [div_le_div_iff₀ (mul_pos hqr hlog) hlog]
    have htr : (t : ℝ) ≤ (K : ℝ) * (q : ℝ) := by exact_mod_cast ht
    nlinarith [mul_le_mul_of_nonneg_right htr hlog.le]
  · have hEq : ((Icc 2 x).filter (fun n => ¬ (c ≤ u n ∧ u n < c + (2 / Real.log 2) / (q : ℝ)))) =
        ((Icc 2 x).filter (fun n => ¬ (hit n t q ∧ ¬ hit n (t + 2) q))) := by
      apply Finset.filter_congr
      intro n hn
      have hn2 := (Finset.mem_Icc.mp hn).1
      have he (s : ℕ) : hit n s q ↔ n^s ≤ 2^(q*Erdos400.g k n) := (hDigits k n q s hn2).symm
      rw [he t, he (t+2)]
      exact not_congr (band_iff (Erdos400.g k n) n q t hn2 hq).symm
    rw [hEq]
    apply (le_div_iff₀ hqr).mpr
    rw [mul_comm]
    exact_mod_cast hcount


end OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1
