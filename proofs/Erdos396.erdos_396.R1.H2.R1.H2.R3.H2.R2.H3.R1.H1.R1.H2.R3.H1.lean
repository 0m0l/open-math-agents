import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R3
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace Erdos396MertensMangoldt

theorem sum_log_eq_floor_weighted (N : ℕ) :
    (∑ n ∈ Ioc 0 N, Real.log (n : ℝ)) =
      ∑ d ∈ Ioc 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  simpa only [vonMangoldt_mul_zeta, log_apply] using
    (sum_Ioc_mul_zeta_eq_sum vonMangoldt N)

theorem floor_weight_error (N : ℕ) :
    let E := (N : ℝ) * (∑ d ∈ Ioc 0 N, vonMangoldt d / (d : ℝ)) -
      (∑ n ∈ Ioc 0 N, Real.log (n : ℝ))
    0 ≤ E ∧ E ≤ ∑ d ∈ Ioc 0 N, vonMangoldt d := by
  dsimp only
  rw [sum_log_eq_floor_weighted, mul_sum, ← sum_sub_distrib]
  have hstep (d : ℕ) (hd : d ∈ Ioc 0 N) :
      0 ≤ (N : ℝ) * (vonMangoldt d / (d : ℝ)) -
        vonMangoldt d * ((N / d : ℕ) : ℝ) ∧
      (N : ℝ) * (vonMangoldt d / (d : ℝ)) -
        vonMangoldt d * ((N / d : ℕ) : ℝ) ≤ vonMangoldt d := by
    have hdpos := (mem_Ioc.mp hd).1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hlo : (((N / d : ℕ) : ℝ) * d) ≤ N := by
      exact_mod_cast (Nat.div_mul_le_self N d)
    have hhi : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by
      have h := Nat.lt_mul_div_succ N hdpos
      rw [Nat.mul_succ, Nat.mul_comm d (N / d)] at h
      exact_mod_cast h
    have hnonneg : 0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) :=
      sub_nonneg.mpr ((le_div_iff₀ hdr).mpr hlo)
    have hone : (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
      have hle := (div_le_iff₀ hdr).mpr (show (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) * d by
        linarith)
      linarith
    have heq : (N : ℝ) * (vonMangoldt d / (d : ℝ)) -
        vonMangoldt d * ((N / d : ℕ) : ℝ) =
        vonMangoldt d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by ring
    rw [heq]
    exact ⟨mul_nonneg vonMangoldt_nonneg hnonneg,
      (mul_le_mul_of_nonneg_left hone vonMangoldt_nonneg).trans_eq (mul_one _)⟩
  exact ⟨sum_nonneg (fun d hd => (hstep d hd).1),
    sum_le_sum (fun d hd => (hstep d hd).2)⟩


theorem log_sum_error (N : ℕ) :
    let E := (N : ℝ) * Real.log (N : ℝ) -
      (∑ n ∈ Ioc 0 N, Real.log (n : ℝ))
    0 ≤ E ∧ E ≤ (N : ℝ) := by
  dsimp only
  constructor
  · apply sub_nonneg.mpr
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, Real.log (N : ℝ) :=
        sum_le_sum (fun n hn => by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
          exact Real.log_le_log hn0 (by exact_mod_cast (mem_Ioc.mp hn).2))
      _ = _ := by simp [Nat.card_Ioc, nsmul_eq_mul]
  · induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.cast_succ]
      by_cases hz : N = 0
      · subst N
        simp
      have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hinc := Real.log_le_sub_one_of_pos (div_pos hN1 hN)
      rw [Real.log_div hN1.ne' hN.ne'] at hinc
      have hratio : ((N : ℝ) + 1) / N - 1 = 1 / (N : ℝ) := by
        field_simp
        ring
      rw [hratio] at hinc
      have hmul := mul_le_mul_of_nonneg_left hinc hN.le
      rw [mul_one_div_cancel hN.ne'] at hmul
      linarith

/-- A linear upper bound for the Chebyshev sum gives a uniform error for
the corresponding finite von Mangoldt sum. -/
theorem bounded_mangoldt_error {N : ℕ} (hN : 0 < N) {C : ℝ}
    (hChebyshev : (∑ d ∈ Ioc 0 N, vonMangoldt d) ≤ C * (N : ℝ)) :
    let A := (∑ d ∈ Ioc 0 N, vonMangoldt d / (d : ℝ))
    (-1 : ℝ) ≤ A - Real.log (N : ℝ) ∧ A - Real.log (N : ℝ) ≤ C := by
  dsimp only
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have ⟨hfloor_lower, hfloor_upper⟩ := floor_weight_error N
  have ⟨hlog_lower, hlog_upper⟩ := log_sum_error N
  constructor
  · apply le_of_mul_le_mul_left _ hnr
    linarith
  · apply le_of_mul_le_mul_left _ hnr
    linarith

end Erdos396MertensMangoldt

open Finset Filter
open scoped Topology

namespace Erdos396MertensDiscrete

/-- Discrete summation by parts with a uniform upper bound for the sequence. -/
theorem sum_delta_weight_upper (u w : ℕ → ℝ) (a b : ℕ) (C : ℝ)
    (hab : a ≤ b) (hu : ∀ n ≥ a, u n ≤ C)
    (hw : ∀ n ≥ a, w (n + 1) ≤ w n) :
    ∑ n ∈ Ioc a b, (u n - u (n - 1)) * w n ≤
      u b * w b - u a * w a + C * (w a - w b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst a
      simp
    have hle : a ≤ b := by omega
    have hind := ih hle
    have hstep :=
      mul_le_mul_of_nonneg_right (hu b hle) (sub_nonneg.mpr (hw b hle))
    rw [sum_Ioc_succ_top hle, Nat.succ_sub_one]
    linarith

/-- If the sequence is uniformly bounded, the right-hand side has a simple
endpoint bound for nonnegative weights. -/
theorem sum_delta_weight_abs_upper (u w : ℕ → ℝ) (a b : ℕ) (C : ℝ)
    (hab : a ≤ b) (hu : ∀ n ≥ a, |u n| ≤ C)
    (hw : ∀ n ≥ a, w (n + 1) ≤ w n) (hwa : 0 ≤ w a) (hwb : 0 ≤ w b) :
    ∑ n ∈ Ioc a b, (u n - u (n - 1)) * w n ≤ 2 * C * w a := by
  have hs := sum_delta_weight_upper u w a b C hab (fun n hn => (abs_le.mp (hu n hn)).2) hw
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp (hu a le_rfl)).1 hwa
  have hr := mul_le_mul_of_nonneg_right (abs_le.mp (hu b hab)).2 hwb
  linarith

theorem log_increment_weight_bound {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (Real.log b - Real.log a) / Real.log b ≤
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have ha' := Real.log_pos ha
  have hb' := Real.log_pos (ha.trans_le hab)
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb' ha')
  rw [inv_div, Real.log_div hb'.ne' ha'.ne'] at h
  rw [sub_div, div_self hb'.ne']
  exact h


noncomputable def primeSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, f p

private theorem primeSum_succ (f : ℕ → ℝ) (n : ℕ) :
    primeSum f (n + 1) = primeSum f n + if (n + 1).Prime then f (n + 1) else 0 := by
  simp [primeSum, Nat.primesLE_eq_filter_range, sum_filter, sum_range_succ]

noncomputable def reciprocalSum (n : ℕ) : ℝ :=
  primeSum (fun p => (p : ℝ)⁻¹) n

noncomputable def weightedSum (n : ℕ) : ℝ :=
  primeSum (fun p => Real.log (p : ℝ) / p) n

private theorem sum_delta_eq (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (F n - F (n - 1)) = F b - F a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst a
      simp
    have hle : a ≤ b := by omega
    rw [sum_Ioc_succ_top hle, Nat.succ_sub_one, ih hle]
    ring

/-- A bounded first-Mertens error controls the prime-reciprocal sum between
two natural cutoffs, with no use of improper integration. -/
theorem reciprocal_band_upper {a b : ℕ} {C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hError : ∀ n ≥ a, |weightedSum n - Real.log (n : ℝ)| ≤ C) :
    reciprocalSum b - reciprocalSum a ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) +
        2 * C * (Real.log (a : ℝ))⁻¹ := by
  let L (n : ℕ) := Real.log (n : ℝ)
  let w (n : ℕ) := (L n)⁻¹
  let u (n : ℕ) := weightedSum n - L n
  have hLp (n : ℕ) (hn : a ≤ n) : 0 < L n := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  have hMono : ∀ n ≥ a, w (n + 1) ≤ w n := by
    intro n hn
    apply inv_anti₀ (hLp n hn)
    apply Real.log_le_log
    · exact_mod_cast (show 0 < n by omega)
    · exact_mod_cast (Nat.le_succ n)
  have herr := sum_delta_weight_abs_upper u w a b C hab hError hMono
    (inv_nonneg.mpr (hLp a le_rfl).le) (inv_nonneg.mpr (hLp b hab).le)
  have hpoint (n : ℕ) (hn : n ∈ Ioc a b) :
      reciprocalSum n - reciprocalSum (n - 1) =
        (L n - L (n - 1)) * w n + (u n - u (n - 1)) * w n := by
    have hna := (mem_Ioc.mp hn).1
    have hn1 : n - 1 + 1 = n := by omega
    have rwgt := primeSum_succ (fun p => Real.log (p : ℝ) / p) (n - 1)
    have rrec := primeSum_succ (fun p => (p : ℝ)⁻¹) (n - 1)
    rw [hn1] at rwgt rrec
    change weightedSum n = _ at rwgt
    change reciprocalSum n = _ at rrec
    dsimp [u, w, L]
    unfold weightedSum at *
    by_cases hp : n.Prime
    · simp only [hp, if_true] at rwgt rrec
      rw [show reciprocalSum n = reciprocalSum (n - 1) + (n : ℝ)⁻¹ from rrec, rwgt]
      have hlog0 : Real.log (n : ℝ) ≠ 0 := (hLp n hna.le).ne'
      field_simp
      ring
    · simp only [hp, if_false, add_zero] at rwgt rrec
      rw [show reciprocalSum n = reciprocalSum (n - 1) from rrec, rwgt]
      ring
  have hmain :
      (∑ n ∈ Ioc a b, (L n - L (n - 1)) * w n) ≤
        Real.log (L b) - Real.log (L a) := by
    rw [← sum_delta_eq (fun n => Real.log (L n)) hab]
    apply sum_le_sum
    intro n hn
    have hna := (mem_Ioc.mp hn).1
    have hpos : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < n - 1 by omega)
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    simpa only [L, w, div_eq_mul_inv] using log_increment_weight_bound hpos hle
  rw [← sum_delta_eq reciprocalSum hab, sum_congr rfl hpoint, sum_add_distrib]
  linarith


private theorem sqrt_band_eq (N : ℕ) :
    (∑ p ∈ N.primesLE.filter (fun p => N < p ^ 2), (p : ℝ)⁻¹) =
      reciprocalSum N - reciprocalSum N.sqrt := by
  classical
  have hsub : N.sqrt.primesLE ⊆ N.primesLE := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.sqrt_le_self N), hprime⟩
  have heq : N.primesLE.filter (fun p => N < p ^ 2) =
      N.primesLE \ N.sqrt.primesLE := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpN, hlt⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨hpN, fun hpS => hlt.not_ge
        (Nat.le_sqrt'.mp (Nat.mem_primesLE.mp hpS).1)⟩
    · intro hp
      obtain ⟨hpN, hpS⟩ := mem_sdiff.mp hp
      exact mem_filter.mpr ⟨hpN, lt_of_not_ge (fun hle =>
        hpS (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr hle, (Nat.mem_primesLE.mp hpN).2⟩))⟩
  rw [heq]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff hsub)

private theorem sqrt_log_upper {N : ℕ} (h : 2 ≤ N.sqrt) :
    Real.log (Real.log (N : ℝ)) - Real.log (Real.log (N.sqrt : ℝ)) ≤
      Real.log 2 + (Real.log (N.sqrt : ℝ))⁻¹ := by
  let a : ℝ := N.sqrt
  have ha : (2 : ℝ) ≤ a := by
    dsimp only [a]
    exact_mod_cast h
  have hapos : 0 < a := by linarith
  have ha1pos : 0 < a + 1 := by linarith
  have hn : 0 < N := (show 0 < N.sqrt by omega).trans_le (Nat.sqrt_le_self N)
  have hnpos : (0 : ℝ) < N := by exact_mod_cast hn
  have hlogn : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < N from (show 1 < N.sqrt by omega).trans_le (Nat.sqrt_le_self N))
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log (a + 1) := Real.log_pos (by linarith)
  have hpow : (N : ℝ) ≤ (a + 1) ^ 2 := by
    dsimp only [a]
    exact_mod_cast (show N ≤ (N.sqrt + 1) ^ 2 from (Nat.lt_succ_sqrt' N).le)
  have hupper := Real.log_le_log hnpos hpow
  rw [Real.log_pow] at hupper
  have hnext := Real.log_le_log hlogn (show Real.log (N : ℝ) ≤
    2 * Real.log (a + 1) by simpa using hupper)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogb.ne'] at hnext
  have hinc := Real.log_le_sub_one_of_pos (div_pos ha1pos hapos)
  rw [Real.log_div ha1pos.ne' hapos.ne'] at hinc
  have hinc' : Real.log (a + 1) - Real.log a ≤ 1 := by
    refine hinc.trans ?_
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hapos).mpr
    linarith
  have hw := Real.log_le_sub_one_of_pos (div_pos hlogb hloga)
  rw [Real.log_div hlogb.ne' hloga.ne'] at hw
  have hq : Real.log (a + 1) / Real.log a - 1 ≤ (Real.log a)⁻¹ := by
    calc
      _ = (Real.log (a + 1) - Real.log a) * (Real.log a)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ hloga.ne', div_eq_mul_inv]
      _ ≤ 1 * (Real.log a)⁻¹ :=
        mul_le_mul_of_nonneg_right hinc' (inv_nonneg.mpr hloga.le)
      _ = _ := one_mul _
  change Real.log (Real.log (N : ℝ)) - Real.log (Real.log a) ≤ _
  linarith

/-- The reciprocal sum on the square-root cutoff band is eventually below
any real number strictly above log 2, assuming a bounded first Mertens error. -/
theorem eventually_sqrt_band_lt {C cap : ℝ} {K : ℕ} (hcap : Real.log 2 < cap)
    (hError : ∀ n ≥ K, |weightedSum n - Real.log (n : ℝ)| ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∑ p ∈ N.primesLE.filter (fun p => N < p ^ 2), (p : ℝ)⁻¹ < cap := by
  have hs : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.2 <| fun m =>
    eventually_atTop.2 ⟨m ^ 2, fun _ hn => Nat.le_sqrt'.mpr hn⟩
  have hr : Tendsto (fun N : ℕ => (N.sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hi := (Real.tendsto_log_atTop.comp hr).inv_tendsto_atTop
  have he := (tendsto_const_nhds (x := 2 * C + 1)).mul hi
  have ht : Tendsto (fun N : ℕ => Real.log 2 + (2 * C + 1) * (Real.log (N.sqrt : ℝ))⁻¹)
      atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).add he
  filter_upwards [hs.eventually_ge_atTop (max 2 K), ht.eventually_lt_const hcap] with N hN hLt
  have htwo : 2 ≤ N.sqrt := (le_max_left 2 K).trans hN
  have hk : K ≤ N.sqrt := (le_max_right 2 K).trans hN
  have hband := reciprocal_band_upper htwo (Nat.sqrt_le_self N) (fun n hn => hError n (hk.trans hn))
  have hlog := sqrt_log_upper htwo
  rw [sqrt_band_eq]
  linarith

end Erdos396MertensDiscrete

namespace Erdos396MertensBand

theorem log_two_lt_cap : Real.log 2 < (12476649250100 : ℝ) / 18000000000000 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 3) (by norm_num) 14
  rw [show (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 by norm_num] at h
  have hle := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hle
  linarith

end Erdos396MertensBand

open Finset ArithmeticFunction

namespace Erdos396MertensPrimePower

private theorem finite_geom_le_two {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (M : ℕ) :
    (∑ k ∈ range M, x ^ k) ≤ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ', pow_zero]
    simp_rw [pow_succ, ← sum_mul]
    have h := mul_le_mul_of_nonneg_right ih hx
    linarith

private theorem finite_powers_le {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    (∑ k ∈ range M, Real.log (p : ℝ) / (p : ℝ) ^ (k + 2))
      ≤ 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hgeom := finite_geom_le_two (inv_nonneg.mpr hp0.le)
    (show (p : ℝ)⁻¹ ≤ 1 / 2 by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpr) M
  have hlog' := Real.log_natCast_le_rpow_div p (by norm_num : (0 : ℝ) < 1 / 2)
  calc
    _ = (Real.log (p : ℝ) / (p : ℝ) ^ 2) * ∑ k ∈ range M, ((p : ℝ)⁻¹) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (Real.log (p : ℝ) / (p : ℝ) ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left hgeom (div_nonneg hlog (by positivity))
    _ ≤ (((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / (p : ℝ) ^ 2) * 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlog' (by positivity)) (by norm_num)
    _ = 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hp0.le]
      have h : ((1 : ℝ) / 2) + -(↑(2 : ℕ) : ℝ) = -3 / 2 := by norm_num
      rw [← h, Real.rpow_add hp0]
      ring

private theorem index_prime_power {n : ℕ} (hn : IsPrimePow n) (hn' : ¬ n.Prime) :
    ∃ p k, p.Prime ∧ 2 ≤ k ∧ p ^ k = n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  refine ⟨p, k, hp, ?_, rfl⟩
  by_contra h
  have he : k = 1 := by omega
  apply hn'
  simpa [he] using hp

/-- A uniform bound for the contribution of the higher prime powers to the weighted
von Mangoldt sum. The constant does not depend on the truncation. -/
theorem prime_power_correction : ∃ C : ℝ, ∀ N : ℕ,
    0 ≤ (∑ n ∈ Ioc 0 N, vonMangoldt n / (n : ℝ)) -
      (∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ∧
    (∑ n ∈ Ioc 0 N, vonMangoldt n / (n : ℝ)) -
      (∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤ C := by
  classical
  refine ⟨∑' p : ℕ, 4 * (p : ℝ) ^ (-3 / 2 : ℝ), fun N => ?_⟩
  let S := (Ioc 0 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  let index (n : ℕ) := (n.minFac, n.factorization n.minFac - 2)
  let f (q : ℕ × ℕ) := Real.log (q.1 : ℝ) / (q.1 : ℝ) ^ (q.2 + 2)
  have hsplit : (∑ n ∈ Ioc 0 N, vonMangoldt n / (n : ℝ)) -
      (∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) =
      ∑ n ∈ S, vonMangoldt n / (n : ℝ) := by
    have h := sum_filter_add_sum_filter_not (Ioc 0 N) Nat.Prime
      (fun n => vonMangoldt n / (n : ℝ))
    rw [← h]
    have hprime : (∑ n ∈ (Ioc 0 N).filter Nat.Prime, vonMangoldt n / (n : ℝ)) =
        (∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
      refine sum_congr rfl fun p hp => ?_
      rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
    rw [hprime, add_sub_cancel_left]
    symm
    refine sum_subset (fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,
      (mem_filter.mp hn).2.1⟩) fun n hn hn' => ?_
    have hnot : ¬ IsPrimePow n := fun hpow => hn' (mem_filter.mpr
      ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2, hpow⟩)
    rw [vonMangoldt_eq_zero_iff.mpr hnot, zero_div]
  rw [hsplit]
  refine ⟨sum_nonneg (fun n _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)), ?_⟩
  have hindex {n : ℕ} (hn : n ∈ S) : (index n).1 ^ ((index n).2 + 2) = n := by
    obtain ⟨p, k, hp, hk, rfl⟩ := index_prime_power (mem_filter.mp hn).2.2 (mem_filter.mp hn).2.1
    simp only [index, Nat.pow_minFac (by omega : k ≠ 0), hp.minFac_eq, Nat.factorization_pow_self hp]
    rw [Nat.sub_add_cancel hk]
  have hsubset : S.image index ⊆ Icc 2 N ×ˢ range (N + 1) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    have hnN := (mem_Ioc.mp (mem_filter.mp hn).1).2
    obtain ⟨p, k, hp, hk, rfl⟩ := index_prime_power (mem_filter.mp hn).2.2 (mem_filter.mp hn).2.1
    simp only [index, Nat.pow_minFac (by omega : k ≠ 0), hp.minFac_eq, Nat.factorization_pow_self hp]
    have hpN : p ≤ N := (Nat.le_pow (by omega : 0 < k)).trans hnN
    have hkN : k ≤ N := (Nat.le_log_of_pow_le hp.one_lt hnN).trans (Nat.log_le_self p N)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpN⟩, mem_range.mpr (by omega)⟩
  calc
    _ = ∑ q ∈ S.image index, f q := by
      rw [sum_image (fun n hn m hm he => (hindex hn).symm.trans
        ((congrArg (fun q : ℕ × ℕ => q.1 ^ (q.2 + 2)) he).trans (hindex hm)))]
      refine sum_congr rfl fun n hn => ?_
      have h := (mem_filter.mp hn).2.2
      rw [vonMangoldt_apply, if_pos h]
      change Real.log (n.minFac : ℝ) / (n : ℝ) =
        Real.log (n.minFac : ℝ) / ((index n).1 : ℝ) ^ ((index n).2 + 2)
      rw [← Nat.cast_pow, hindex hn]
    _ ≤ ∑ q ∈ Icc 2 N ×ˢ range (N + 1), f q := by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro q hq _
      have hp : (2 : ℝ) ≤ q.1 := by exact_mod_cast (mem_Icc.mp (mem_product.mp hq).1).1
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    _ = ∑ p ∈ Icc 2 N, ∑ k ∈ range (N + 1), Real.log (p : ℝ) / (p : ℝ) ^ (k + 2) :=
      sum_product _ _ _
    _ ≤ ∑ p ∈ Icc 2 N, 4 * (p : ℝ) ^ (-3 / 2 : ℝ) :=
      sum_le_sum fun p hp => finite_powers_le (mem_Icc.mp hp).1 (N + 1)
    _ ≤ _ := (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 4
      |>.sum_le_tsum _ (fun p _ => mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- A uniform error range for the weighted von Mangoldt sum transfers to the
prime sum, with only a constant loss at the lower endpoint. -/
theorem transfer_mangoldt_error : ∃ D : ℝ, ∀ (N : ℕ) (lo hi : ℝ),
    let A := ∑ n ∈ Ioc 0 N, vonMangoldt n / (n : ℝ)
    let P := ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
    lo ≤ A - Real.log (N : ℝ) → A - Real.log (N : ℝ) ≤ hi →
    lo - D ≤ P - Real.log (N : ℝ) ∧ P - Real.log (N : ℝ) ≤ hi := by
  obtain ⟨D, hD⟩ := prime_power_correction
  refine ⟨D, fun N lo hi => ?_⟩
  dsimp only
  intro hlo hhi
  obtain ⟨hD_nonneg, hD_bound⟩ := hD N
  exact ⟨by linarith, by linarith⟩

/-- `Ioc 0 N` and `Nat.primesLE` index the same primes. -/
theorem filter_Ioc_eq_primesLE (N : ℕ) : (Ioc 0 N).filter Nat.Prime = N.primesLE := by
  ext p
  simp only [mem_filter, mem_Ioc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

/-- Transfer the Mangoldt error range to the `Nat.primesLE` weighted sum. -/
theorem transfer_mangoldt_error_primesLE : ∃ D : ℝ, ∀ (N : ℕ) (lo hi : ℝ),
    let A := ∑ n ∈ Ioc 0 N, vonMangoldt n / (n : ℝ)
    let P := ∑ p ∈ N.primesLE, Real.log (p : ℝ) / (p : ℝ)
    lo ≤ A - Real.log (N : ℝ) → A - Real.log (N : ℝ) ≤ hi →
    lo - D ≤ P - Real.log (N : ℝ) ∧ P - Real.log (N : ℝ) ≤ hi := by
  simpa only [filter_Ioc_eq_primesLE] using transfer_mangoldt_error

end Erdos396MertensPrimePower

namespace Erdos396MertensChebyshev

open Erdos396MertensMangoldt

private noncomputable def psi (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, vonMangoldt d

private theorem psi_monotone : Monotone psi := by
  intro M N hMN
  apply sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => vonMangoldt n) ?_
    (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hMN⟩

private theorem floor_double {n d : ℕ} (hd : 0 < d) :
    2 * (n / d) ≤ (2 * n) / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  calc
    _ = 2 * ((n / d) * d) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n d)

private theorem floor_upper_half {n d : ℕ} (hd : n < d) (hd' : d ≤ 2 * n) :
    (2 * n) / d = 1 := by
  have hd0 : 0 < d := by omega
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd0).mpr (by omega : 2 * n < 2 * d))
  · exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa using hd')

private theorem extend_small (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 n, f d) = ∑ d ∈ Ioc 0 (2 * n), if d ≤ n then f d else 0 := by
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_Ioc, mem_filter]
  omega

private theorem psi_double_sub_le_log_sum_gap (n : ℕ) :
    psi (2 * n) - psi n ≤
      (∑ d ∈ Ioc 0 (2 * n), Real.log (d : ℝ)) - 2 * ∑ d ∈ Ioc 0 n, Real.log (d : ℝ) := by
  rw [sum_log_eq_floor_weighted (2 * n), sum_log_eq_floor_weighted n]
  have hextend : (∑ d ∈ Ioc 0 n, vonMangoldt d * ((n / d : ℕ) : ℝ)) =
      ∑ d ∈ Ioc 0 (2 * n), vonMangoldt d * ((n / d : ℕ) : ℝ) := by
    rw [extend_small n]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d ≤ n
    · rw [if_pos hd]
    · rw [if_neg hd, Nat.div_eq_of_lt (by omega : n < d), Nat.cast_zero, mul_zero]
  rw [hextend, mul_sum, ← sum_sub_distrib]
  rw [psi, psi, extend_small n, ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases hdn : d ≤ n
  · rw [if_pos hdn, sub_self]
    have hd0 := (mem_Ioc.mp hd).1
    have hfloor : (2 : ℝ) * ((n / d : ℕ) : ℝ) ≤ (((2 * n) / d : ℕ) : ℝ) := by
      exact_mod_cast (floor_double (n := n) hd0)
    calc
      0 ≤ vonMangoldt d * ((((2 * n) / d : ℕ) : ℝ) - 2 * ((n / d : ℕ) : ℝ)) :=
        mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr hfloor)
      _ = _ := by ring
  · have hd' := (mem_Ioc.mp hd).2
    have hnd : n < d := by omega
    rw [if_neg hdn, floor_upper_half hnd hd', Nat.div_eq_of_lt hnd]
    simp

private theorem psi_double_gap {n : ℕ} (hn : 0 < n) :
    psi (2 * n) - psi n ≤ 2 * (n : ℝ) * (1 + Real.log 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'
  obtain ⟨hlarge, _⟩ := log_sum_error (2 * n)
  obtain ⟨_, hsmall⟩ := log_sum_error n
  push_cast at hlarge
  rw [hlog] at hlarge
  have hgap := psi_double_sub_le_log_sum_gap n
  linarith

/-- An elementary linear Chebyshev bound using only the divisor-floor identity and the
log-sum error estimate. No analytic Chebyshev module is needed. -/
theorem linear_chebyshev_sum (N : ℕ) :
    (∑ d ∈ Ioc 0 N, vonMangoldt d) ≤ (6 * (1 + Real.log 2)) * (N : ℝ) := by
  change psi N ≤ _
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ 1 + Real.log (2 : ℝ) := by linarith
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : 2 ≤ N
    · let M := (N + 1) / 2
      have hM0 : 0 < M := by dsimp [M]; omega
      have hMN : M < N := by dsimp [M]; omega
      have hN2M : N ≤ 2 * M := by dsimp [M]; omega
      have hratio : 8 * (M : ℝ) ≤ 6 * (N : ℝ) := by
        exact_mod_cast (show 8 * M ≤ 6 * N by dsimp [M]; omega)
      have hgap := psi_double_gap hM0
      calc
        _ ≤ psi (2 * M) := psi_monotone hN2M
        _ ≤ psi M + 2 * (M : ℝ) * (1 + Real.log 2) := by linarith
        _ ≤ (6 * (1 + Real.log 2)) * (M : ℝ) + 2 * (M : ℝ) * (1 + Real.log 2) :=
          add_le_add (ih M hMN) le_rfl
        _ = (1 + Real.log 2) * (8 * (M : ℝ)) := by ring
        _ ≤ (1 + Real.log 2) * (6 * (N : ℝ)) := mul_le_mul_of_nonneg_left hratio hK
        _ = _ := by ring
    · have hN01 : N = 0 ∨ N = 1 := by omega
      rcases hN01 with rfl | rfl
      · simp [psi]
      · have hset : Ioc (0 : ℕ) 1 = {1} := by decide
        simpa [psi, hset] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hK

end Erdos396MertensChebyshev

open Finset Filter ArithmeticFunction

namespace Erdos396MertensAssembly

theorem rational_band_of_chebyshev {C : ℝ}
    (hCheb : ∀ N : ℕ, 0 < N → ∑ d ∈ Ioc 0 N, vonMangoldt d ≤ C * (N : ℝ)) :
    ∃ L : ℕ, ∀ N ≥ L,
      ∑ p ∈ N.primesLE.filter (fun p => N < p ^ 2), (1 / (p : ℚ)) ≤
        12476649250100 / 18000000000000 := by
  obtain ⟨D, hD⟩ := Erdos396MertensPrimePower.transfer_mangoldt_error_primesLE
  have hError (N : ℕ) (hN : 1 ≤ N) :
      |Erdos396MertensDiscrete.weightedSum N - Real.log (N : ℝ)| ≤ |(-1 : ℝ) - D| + |C| := by
    have ⟨hlo, hhi⟩ := Erdos396MertensMangoldt.bounded_mangoldt_error
      hN (hCheb N hN)
    have ⟨hpLo, hpHi⟩ := hD N (-1) C hlo hhi
    apply abs_le.mpr
    change -(|(-1 : ℝ) - D| + |C|) ≤
      (∑ p ∈ N.primesLE, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ) ∧
      (∑ p ∈ N.primesLE, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ) ≤
        |(-1 : ℝ) - D| + |C|
    exact ⟨by linarith [neg_abs_le ((-1 : ℝ) - D), abs_nonneg C],
      by linarith [le_abs_self C, abs_nonneg ((-1 : ℝ) - D)]⟩
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (Erdos396MertensDiscrete.eventually_sqrt_band_lt
      Erdos396MertensBand.log_two_lt_cap hError)
  refine ⟨L, fun N hN => ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  simpa only [one_div] using (hL N hN).le

end Erdos396MertensAssembly

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R3.H1 := by
  exact Erdos396MertensAssembly.rational_band_of_chebyshev
    (fun N _ => Erdos396MertensChebyshev.linear_chebyshev_sum N)
