import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (LTS 47458ff). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47458ff0bea1ce1778099e98bd8b652995a1c6bf/proofs/Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

/-!
# Proof of Euler–Maclaurin Truncation (`Richert_R1.H2`)
(`Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`)

Proves `‖ζ(σ + iτ) - ∑_{1 ≤ n ≤ ⌊|τ|^2⌋₊} n^{-(σ + iτ)}‖ ≤ 6` for `1/2 ≤ σ ≤ 2`, `3 ≤ |τ|`,
by first-order Euler–Maclaurin summation and analytic continuation from `Re(s) > 1` to
`{s : ℂ | 0 < s.re} \ {1}`.
-/

open Finset Real Complex MeasureTheory Filter Metric Set Topology
open scoped BigOperators

namespace EulerMaclaurinZeta

private noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
    ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

private lemma hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1)) (x : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id (x : ℂ)).cpow_const (c := c) (Or.inl (by simpa using hx))
  exact h1.comp_ofReal

private lemma emTerm_eq (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs1 : s ≠ 1) :
    (n : ℂ) ^ (-s) - (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) =
      s * emTerm n s := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℂ := fun x =>
    ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s) + (x : ℂ) ^ (1 - s) / (1 - s)
  let f : ℝ → ℂ := fun x =>
    -s * (((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hx.1
    have hlin : HasDerivAt (fun y : ℝ => ((((n + 1 : ℕ) : ℝ) - y : ℝ) : ℂ)) (-1 : ℂ) x := by
      have hsub : HasDerivAt (fun y : ℝ => ((n + 1 : ℕ) : ℝ) - y) (-1 : ℝ) x := by
        have h := (hasDerivAt_const x ((n + 1 : ℕ) : ℝ)).sub (hasDerivAt_id x)
        rwa [zero_sub] at h
      simpa using hsub.ofReal_comp
    have hpow1 := hasDerivAt_ofReal_cpow_const hx_pos (-s)
    have hpow2 := hasDerivAt_ofReal_cpow_const hx_pos (1 - s)
    have hG : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      have h := hpow2.div_const (1 - s)
      have heq : (1 - s) * (x : ℂ) ^ (1 - s - 1) / (1 - s) = (x : ℂ) ^ (-s) := by
        rw [show (1 - s) - 1 = -s by ring]; field_simp [h1s]
      rwa [heq] at h
    have hprod := (hlin.mul hpow1).add hG
    have heq : (-1 : ℂ) * (x : ℂ) ^ (-s) + ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) +
        (x : ℂ) ^ (-s) = f x := by
      dsimp only [f]; ring
    rwa [heq] at hprod
  have hint : IntervalIntegrable f MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hx.1
    have hcp : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s - 1)) x :=
      (hasDerivAt_ofReal_cpow_const hx_pos (-s - 1)).continuousAt
    have hlin : ContinuousAt (fun y : ℝ => ((((n + 1 : ℕ) : ℝ) - y : ℝ) : ℂ)) x := by fun_prop
    exact (continuousAt_const.mul (hlin.mul hcp)).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF1 : F ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) := by
    simp [F]
  have hF0 : F (n : ℝ) = (n : ℂ) ^ (-s) + (n : ℂ) ^ (1 - s) / (1 - s) := by
    simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, Complex.ofReal_one, one_mul,
      Complex.ofReal_natCast]
  have hLHS : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f x = -(s * emTerm n s) := by
    simp only [f, emTerm, intervalIntegral.integral_const_mul]; ring
  rw [hLHS, hF1, hF0] at hFTC
  have hdiv : ((n + 1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) - (n : ℂ) ^ (1 - s) / (1 - s) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) := by rw [sub_div]
  linear_combination hFTC - hdiv

private lemma norm_emTerm_le_rpow_diff (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hint_r : IntervalIntegrable (fun x : ℝ => x ^ (-s.re - 1)) MeasureTheory.volume
      (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact (Real.continuousAt_rpow_const x (-s.re - 1) (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hbound : ‖emTerm n s‖ ≤ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-s.re - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle (Filter.Eventually.of_forall fun x hx => ?_) hint_r
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2]),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hcoeff : ((n + 1 : ℕ) : ℝ) - x ≤ 1 := by
      push_cast; linarith [hx.1]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le _) hcoeff
  have hint_eq : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-s.re - 1) =
      ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h0 => by
      rw [Set.uIcc_of_le hle] at h0; linarith [h0.1]⟩)]
    have hadd : -s.re - 1 + 1 = -s.re := by ring
    rw [hadd]
    field_simp [hs.ne']
    ring
  linarith

private lemma norm_emTerm_le_rpow (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ (n : ℝ) ^ (-s.re - 1) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbound : ‖emTerm n s‖ ≤ ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (-s.re - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hle (Filter.Eventually.of_forall fun x hx => ?_)
      intervalIntegrable_const
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2]),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hcoeff : ((n + 1 : ℕ) : ℝ) - x ≤ 1 := by push_cast; linarith [hx.1]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hx_pos.le _) hcoeff).trans
      (Real.rpow_le_rpow_of_nonpos hn_pos hx.1.le (by linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
  push_cast at hbound
  linarith

private lemma summable_emTerm (N : ℕ) (s : ℂ) (hs : 0 < s.re) :
    Summable (fun n : ℕ => if N < n then emTerm n s else 0) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) ^ (s.re + 1))⁻¹) ?_ ?_
  · exact Real.summable_nat_rpow_inv.mpr (by linarith)
  · intro n
    split_ifs with h
    · have hn1 : 1 ≤ n := by omega
      have h1 := norm_emTerm_le_rpow n hn1 s hs
      rwa [← Real.rpow_neg (Nat.cast_nonneg n), show -(s.re + 1) = -s.re - 1 by ring]
    · simp; positivity

private lemma norm_tsum_emTerm_le (N : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖∑' n : ℕ, if N < n then emTerm n s else 0‖ ≤ ((N + 1 : ℕ) : ℝ) ^ (-s.re) / s.re := by
  have hsum := summable_emTerm N s hs
  have h1 : ‖∑' n : ℕ, if N < n then emTerm n s else 0‖ ≤
      ∑' n : ℕ, ‖if N < n then emTerm n s else 0‖ := norm_tsum_le_tsum_norm hsum.norm
  refine h1.trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun M => ?_)
  have hsub : (Finset.range M).filter (fun n => N < n) ⊆ Finset.Ioc N (max N M) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.2, le_trans hn.1.le (le_max_right N M)⟩
  have htel : ∀ K : ℕ, N ≤ K →
      ∑ n ∈ Finset.Ioc N K, (((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) =
        (((N + 1 : ℕ) : ℝ) ^ (-s.re) - ((K + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
    intro K hNK
    induction K, hNK using Nat.le_induction with
    | base => simp
    | succ k hNk ih =>
      have hIoc : Finset.Ioc N (k + 1) = insert (k + 1) (Finset.Ioc N k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
      ring
  calc ∑ n ∈ Finset.range M, ‖if N < n then emTerm n s else 0‖
      = ∑ n ∈ (Finset.range M).filter (fun n => N < n), ‖emTerm n s‖ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
    _ ≤ ∑ n ∈ Finset.Ioc N (max N M), ‖emTerm n s‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ ≤ ∑ n ∈ Finset.Ioc N (max N M), (((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
        Finset.sum_le_sum fun n hn => norm_emTerm_le_rpow_diff n (by have := (Finset.mem_Ioc.mp hn).1; omega) s hs
    _ = (((N + 1 : ℕ) : ℝ) ^ (-s.re) - ((max N M + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re :=
        htel (max N M) (le_max_left N M)
    _ ≤ ((N + 1 : ℕ) : ℝ) ^ (-s.re) / s.re := by
        apply div_le_div_of_nonneg_right _ hs.le
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (max N M + 1)) (-s.re)]

private lemma em_identity_re_gt_one (N : ℕ) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) +
        s * ∑' n : ℕ, if N < n then emTerm n s else 0 := by
  have hs1 : s ≠ 1 := by intro h; subst h; simp at hs
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hs; linarith
  have hzeta : riemannZeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    refine tsum_congr fun n => ?_
    rw [one_div, Complex.cpow_neg]
  have hsum_cpow : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹)
      (Real.summable_nat_rpow_inv.mpr hs) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]; positivity
    · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re,
        Real.rpow_neg (Nat.cast_nonneg n)]
  have hsplit : ∑' n : ℕ, (n : ℂ) ^ (-s) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      ∑' n : ℕ, if N < n then (n : ℂ) ^ (-s) else 0 := by
    have h0 : (0 : ℂ) ^ (-s) = 0 := Complex.zero_cpow (neg_ne_zero.mpr hs0)
    have hfin : ∑ n ∈ Finset.range (N + 1), (n : ℂ) ^ (-s) = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) := by
      have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp), Nat.cast_zero, h0, zero_add]
    rw [← hfin, ← hsum_cpow.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
    -- Show ∑' k, ((k + (N + 1)) : ℂ)^(-s) = ∑' n, if N < n then n^(-s) else 0
    have hsum_tail : Summable (fun n : ℕ => if N < n then (n : ℂ) ^ (-s) else 0) :=
      (hsum_cpow.indicator {n | N < n}).congr fun n => by simp [Set.indicator]
    rw [← hsum_tail.sum_add_tsum_nat_add (N + 1)]
    have hzero : ∑ n ∈ Finset.range (N + 1), (if N < n then (n : ℂ) ^ (-s) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => if_neg (by rw [Finset.mem_range] at hn; omega)
    rw [hzero, zero_add]
    refine tsum_congr fun k => ?_
    rw [if_pos (by omega)]
  rw [hzeta, hsplit]
  -- Finite identity for M ≥ N
  have hfin_id : ∀ M : ℕ, N ≤ M →
      ∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-s) =
        (((M + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) +
          s * ∑ n ∈ Finset.Ioc N M, emTerm n s := by
    intro M hNM
    have htel : ∑ n ∈ Finset.Ioc N M,
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) =
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + 1 : ℕ) : ℂ) ^ (1 - s) := by
      induction M, hNM using Nat.le_induction with
      | base => simp
      | succ k hNk ih =>
        have hIoc : Finset.Ioc N (k + 1) = insert (k + 1) (Finset.Ioc N k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]; ring
    have hstep : ∑ n ∈ Finset.Ioc N M, ((n : ℂ) ^ (-s) -
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)) =
        s * ∑ n ∈ Finset.Ioc N M, emTerm n s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => emTerm_eq n (by have := (Finset.mem_Ioc.mp hn).1; omega) s hs1
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, htel] at hstep
    linear_combination hstep
  -- Take limit as M → ∞
  have hlim1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-s)) atTop
      (𝓝 (∑' n : ℕ, if N < n then (n : ℂ) ^ (-s) else 0)) := by
    have hsum_t : Summable (fun n : ℕ => if N < n then (n : ℂ) ^ (-s) else 0) :=
      (hsum_cpow.indicator {n | N < n}).congr fun n => by simp [Set.indicator]
    have h := hsum_t.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr' (Filter.eventually_atTop.mpr ⟨N, fun M hNM => ?_⟩)
    simp only [Function.comp_apply]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
  have hlim2 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ioc N M, emTerm n s) atTop
      (𝓝 (∑' n : ℕ, if N < n then emTerm n s else 0)) := by
    have hsum_t := summable_emTerm N s (by linarith)
    have h := hsum_t.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr' (Filter.eventually_atTop.mpr ⟨N, fun M hNM => ?_⟩)
    simp only [Function.comp_apply]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
  have hlim3 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : (1 - s).re = 1 - s.re := by simp
    have hneg : 1 - s.re < 0 := by linarith
    have h0 := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine h0.congr fun M => ?_
    simp only [Function.comp_apply]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M), hre, show -(s.re - 1) = 1 - s.re by ring]
  have hlim_rhs : Tendsto (fun M : ℕ =>
      (((M + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) +
        s * ∑ n ∈ Finset.Ioc N M, emTerm n s) atTop
      (𝓝 (((0 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s)) +
        s * ∑' n : ℕ, if N < n then emTerm n s else 0)) :=
    ((hlim3.sub tendsto_const_nhds).div_const (1 - s)).add (tendsto_const_nhds.mul hlim2)
  have heq := tendsto_nhds_unique hlim1 (hlim_rhs.congr' (Filter.eventually_atTop.mpr ⟨N, fun M hNM => (hfin_id M hNM).symm⟩))
  rw [heq]
  congr 1
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [h1s, hs1']; ring

private lemma differentiable_emTerm (n : ℕ) (hn : 1 ≤ n) : Differentiable ℂ (emTerm n) := by
  intro s₀
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let F : ℂ → ℝ → ℂ := fun s x => ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s x =>
    -((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * Complex.log (x : ℂ) * (x : ℂ) ^ (-s - 1)
  let bound : ℝ → ℝ := fun _ =>
    |Real.log ((n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ (|s₀.re| + 2)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (s := Metric.ball s₀ 1) (F := F) (F' := F') (bound := bound)
    (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (x₀ := s₀) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall fun s => by
      refine (ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_uIoc)
      rw [Set.uIoc_of_le hle] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
      have hcp : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s - 1)) x :=
        (hasDerivAt_ofReal_cpow_const hx_pos (-s - 1)).continuousAt
      exact ((Continuous.continuousAt (by fun_prop : Continuous fun y : ℝ => ((((n + 1 : ℕ) : ℝ) - y : ℝ) : ℂ))).mul hcp).continuousWithinAt)
    (by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [Set.uIcc_of_le hle] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have hcp : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s₀ - 1)) x :=
        (hasDerivAt_ofReal_cpow_const hx_pos (-s₀ - 1)).continuousAt
      exact ((Continuous.continuousAt (by fun_prop : Continuous fun y : ℝ => ((((n + 1 : ℕ) : ℝ) - y : ℝ) : ℂ))).mul hcp).continuousWithinAt)
    (by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le hle] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
      have hcp : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s₀ - 1)) x :=
        (hasDerivAt_ofReal_cpow_const hx_pos (-s₀ - 1)).continuousAt
      have hlog : ContinuousAt (fun y : ℝ => Complex.log (y : ℂ)) x :=
        ((Complex.hasDerivAt_log (Or.inl (by simpa using hx_pos))).comp_ofReal).continuousAt
      have hlin : ContinuousAt (fun y : ℝ => -((((n + 1 : ℕ) : ℝ) - y : ℝ) : ℂ)) x := by fun_prop
      exact ((hlin.mul hlog).mul hcp).continuousWithinAt)
    (Filter.Eventually.of_forall fun x hx s hs => by
      rw [Set.uIoc_of_le hle] at hx
      have hx_ge1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hn) hx.1.le
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
      have hx_le : x ≤ ((n + 1 : ℕ) : ℝ) := hx.2
      simp only [F', bound, norm_mul, norm_neg, Complex.norm_real]
      have h1 : |((n + 1 : ℕ) : ℝ) - x| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; push_cast; linarith [hx.1]
      have h2 : ‖Complex.log (x : ℂ)‖ ≤ |Real.log ((n + 1 : ℕ) : ℝ)| := by
        rw [← Complex.ofReal_log hx_pos.le, Complex.norm_real]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx_ge1),
          abs_of_nonneg (Real.log_nonneg (le_trans hx_ge1 hx_le))]
        exact Real.log_le_log hx_pos hx_le
      have hs_re : -s.re - 1 ≤ |s₀.re| + 2 := by
        have hd : ‖s - s₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
        have hre : |s.re - s₀.re| ≤ 1 := by simpa using (Complex.abs_re_le_norm (s - s₀)).trans hd.le
        have := (abs_le.mp hre).1
        have := neg_abs_le s₀.re
        linarith
      have h3 : ‖(x : ℂ) ^ (-s - 1)‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (|s₀.re| + 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-s - 1).re = -s.re - 1 by simp]
        calc x ^ (-s.re - 1)
            ≤ x ^ (|s₀.re| + 2) := Real.rpow_le_rpow_of_exponent_le hx_ge1 hs_re
          _ ≤ ((n + 1 : ℕ) : ℝ) ^ (|s₀.re| + 2) := Real.rpow_le_rpow hx_pos.le hx_le (by positivity)
      have h12 : ‖((n + 1 : ℕ) : ℝ) - x‖ * ‖Complex.log (x : ℂ)‖ ≤ |Real.log ((n + 1 : ℕ) : ℝ)| := by
        rw [Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
      exact mul_le_mul h12 h3 (norm_nonneg _) (abs_nonneg _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x hx s _ => by
      rw [Set.uIoc_of_le hle] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
      have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
      have hsub : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) s := by
        simpa using (hasDerivAt_id s).neg.sub_const 1
      have hcp := hsub.const_cpow (Or.inl hx_ne)
      have hmul := hcp.const_mul ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ)
      have heq : ((((n + 1 : ℕ) : ℝ) - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) = F' s x := by
        dsimp only [F']; ring
      rwa [heq] at hmul)
  exact h.2.differentiableAt

private lemma differentiableOn_tsum_emTerm (N : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, if N < n then emTerm n s else 0) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hδ : 0 < s₀.re / 2 := half_pos hs₀
  set r : ℝ := s₀.re / 2 with hr_def
  have hr_pos : 0 < r := half_pos hs₀
  have hdiff_on : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, if N < n then emTerm n s else 0)
      (Metric.ball s₀ r) := by
    have hunif : TendstoUniformlyOn
        (fun M : ℕ => fun s : ℂ => ∑ n ∈ Finset.range M, if N < n then emTerm n s else 0)
        (fun s : ℂ => ∑' n : ℕ, if N < n then emTerm n s else 0) atTop (Metric.ball s₀ r) := by
      refine tendstoUniformlyOn_tsum_nat (u := fun n : ℕ => ((n : ℝ) ^ (r + 1))⁻¹)
        (Real.summable_nat_rpow_inv.mpr (by linarith)) fun n s hs => ?_
      split_ifs with h
      · have hs_ge : r ≤ s.re := by
          have hd : ‖s - s₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
          have hre : |s.re - s₀.re| < r := by simpa using (Complex.abs_re_le_norm (s - s₀)).trans_lt hd
          linarith [(abs_lt.mp hre).1]
        have hn1 : 1 ≤ n := by omega
        calc ‖emTerm n s‖ ≤ (n : ℝ) ^ (-s.re - 1) := norm_emTerm_le_rpow n hn1 s (by linarith)
          _ ≤ (n : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
          _ = ((n : ℝ) ^ (r + 1))⁻¹ := by rw [← Real.rpow_neg (Nat.cast_nonneg n)]; congr 1; ring
      · simp; positivity
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall fun M => by
      intro s _
      refine (DifferentiableAt.fun_sum fun n _ => ?_).differentiableWithinAt
      split_ifs with h
      · exact differentiable_emTerm n (by omega) s
      · exact differentiableAt_const 0) Metric.isOpen_ball
  exact (hdiff_on.differentiableAt (Metric.ball_mem_nhds s₀ hr_pos)).differentiableWithinAt

private lemma isPreconnected_re_pos_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2 : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hjoined : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hseg : ∀ w ∈ U, (w.im ≠ 0 ∨ 1 < w.re) → JoinedIn U w (2 : ℂ) := by
      intro w hw hcase
      refine JoinedIn.of_segment_subset ?_
      intro u hu
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      have hre : 0 < (a • w + b • (2 : ℂ)).re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        have hwre : 0 < w.re := hw.1
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; norm_num
        · nlinarith
      refine ⟨hre, ?_⟩
      intro heq
      rcases hcase with him | hgt
      · have him0 : (a • w + b • (2 : ℂ)).im = 0 := by rw [heq]; simp
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero] at him0
        have ha0 : a = 0 := (mul_eq_zero.mp him0).resolve_right him
        have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_smul, one_smul, zero_add] at heq
        norm_num at heq
      · have hre1 : (a • w + b • (2 : ℂ)).re = 1 := by rw [heq]; simp
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre1
        rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith
    by_cases hcase : z.im ≠ 0 ∨ 1 < z.re
    · exact hseg z hz hcase
    · push_neg at hcase
      have hz_lt1 : z.re < 1 := by
        rcases lt_or_eq_of_le hcase.2 with h | h
        · exact h
        · exfalso; apply hz.2; exact Complex.ext h hcase.1
      have hw : z + Complex.I ∈ U := by
        refine ⟨show 0 < (z + Complex.I).re by simp [Complex.add_re]; exact hz.1, fun heq => ?_⟩
        have := congrArg Complex.re heq; simp at this; linarith
      have h1 : JoinedIn U z (z + Complex.I) := by
        refine JoinedIn.of_segment_subset ?_
        intro u hu
        rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
        have hre_eq : (a • z + b • (z + Complex.I)).re = z.re := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, zero_mul, sub_zero, add_zero]
          nlinarith
        refine ⟨show 0 < (a • z + b • (z + Complex.I)).re by rw [hre_eq]; exact hz.1, fun heq => ?_⟩
        have hre_one : (a • z + b • (z + Complex.I)).re = 1 := by rw [heq]; simp
        linarith
      exact h1.trans (hseg (z + Complex.I) hw (Or.inl (by simp [hcase.1])))
  have hpc : IsPathConnected U := ⟨2, h2, fun z hz => (hjoined z hz).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma em_identity_re_pos (N : ℕ) (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) +
        s * ∑' n : ℕ, if N < n then emTerm n s else 0 := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  let LHS : ℂ → ℂ := fun z => riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)
  let RHS : ℂ → ℂ := fun z =>
    ((N + 1 : ℕ) : ℂ) ^ (1 - z) / (z - 1) + z * ∑' n : ℕ, if N < n then emTerm n z else 0
  have hLHS_diff : DifferentiableOn ℂ LHS U := by
    intro z hz
    have h1 : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz.2
    have h2 : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum fun n hn => ?_
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact ((hasDerivAt_id z).neg.const_cpow (Or.inl hn_ne)).differentiableAt
    exact (h1.sub h2).differentiableWithinAt
  have hRHS_diff : DifferentiableOn ℂ RHS U := by
    intro z hz
    have hN1_ne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => ((N + 1 : ℕ) : ℂ) ^ (1 - w)) z :=
      (((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).const_cpow (Or.inl hN1_ne)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w - 1) z := (differentiableAt_id).sub (differentiableAt_const 1)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => ∑' n : ℕ, if N < n then emTerm n w else 0) z :=
      (differentiableOn_tsum_emTerm N).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    exact ((h1.div h2 (sub_ne_zero.mpr hz.2)).add (differentiableAt_id.mul h3)).differentiableWithinAt
  have hLHS_an : AnalyticOnNhd ℂ LHS U := hLHS_diff.analyticOnNhd hU_open
  have hRHS_an : AnalyticOnNhd ℂ RHS U := hRHS_diff.analyticOnNhd hU_open
  have hev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hz_re : 1 < z.re := by
      have hd : ‖z - 2‖ < 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have hre : |z.re - 2| < 1 / 2 := by simpa using (Complex.abs_re_le_norm (z - 2)).trans_lt hd
      linarith [(abs_lt.mp hre).1]
    exact em_identity_re_gt_one N z hz_re
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_re_pos_diff_one
    ⟨by simp, by norm_num⟩ hev ⟨hs, hs1⟩

end EulerMaclaurinZeta

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨6, by norm_num, ?_⟩
  intro σ τ hσ_lo hσ_hi hτ
  set s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = τ := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hs_im] at this; simp at this
    rw [this] at hτ; norm_num at hτ
  set N : ℕ := ⌊|τ| ^ 2⌋₊
  rw [EulerMaclaurinZeta.em_identity_re_pos N s hs_pos hs1]
  have hN1_gt : |τ| ^ 2 < ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (|τ| ^ 2)
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * |τ| ^ 2 := by
    have h1 : (N : ℝ) ≤ |τ| ^ 2 := Nat.floor_le (by positivity)
    push_cast; nlinarith
  have hterm1 : ‖((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), show (1 - s).re = 1 - σ by simp [hs_re]]
    have hden : |τ| ≤ ‖s - 1‖ := by
      have : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
      simpa [hs_im] using this
    have hnum : ((N + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ 2 * |τ| := by
      have h1 : ((N + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos N) (by linarith)
      have h2 : ((N + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * |τ| ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hN1_le (by norm_num)
      have h3 : (2 * |τ| ^ 2) ^ (1 / 2 : ℝ) ≤ (4 * |τ| ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
      have h4 : (4 * |τ| ^ 2) ^ (1 / 2 : ℝ) = 2 * |τ| := by
        rw [show 4 * |τ| ^ 2 = (2 * |τ|) ^ (2 : ℕ) by ring, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    calc ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / ‖s - 1‖
        ≤ (2 * |τ|) / |τ| := div_le_div₀ (by positivity) hnum (by linarith) hden
      _ = 2 := by field_simp [(by linarith : |τ| ≠ 0)]
  have hterm2 : ‖s * ∑' n : ℕ, if N < n then EulerMaclaurinZeta.emTerm n s else 0‖ ≤ 4 := by
    rw [norm_mul]
    have hs_norm : ‖s‖ ≤ 2 * |τ| := by
      calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ := norm_add_le _ _
        _ = |σ| + |τ| := by simp [norm_mul]
        _ ≤ 2 + |τ| := by rw [abs_of_nonneg (by linarith)]; linarith
        _ ≤ 2 * |τ| := by linarith
    have htsum := EulerMaclaurinZeta.norm_tsum_emTerm_le N s hs_pos
    rw [hs_re] at htsum
    have hrpow : ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 / |τ| := by
      calc ((N + 1 : ℕ) : ℝ) ^ (-σ)
          ≤ (|τ| ^ 2) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by positivity) hN1_gt.le (by linarith)
        _ ≤ (|τ| ^ 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
        _ = 1 / |τ| := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    have hdiv : ((N + 1 : ℕ) : ℝ) ^ (-σ) / σ ≤ 2 / |τ| := by
      calc ((N + 1 : ℕ) : ℝ) ^ (-σ) / σ
          ≤ (1 / |τ|) / (1 / 2) := div_le_div₀ (by positivity) hrpow (by norm_num) hσ_lo
        _ = 2 / |τ| := by ring
    calc ‖s‖ * ‖∑' n : ℕ, if N < n then EulerMaclaurinZeta.emTerm n s else 0‖
        ≤ (2 * |τ|) * (2 / |τ|) := mul_le_mul hs_norm (htsum.trans hdiv) (norm_nonneg _) (by positivity)
      _ = 4 := by field_simp [(by linarith : |τ| ≠ 0)]; ring
  calc ‖((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) +
        s * ∑' n : ℕ, if N < n then EulerMaclaurinZeta.emTerm n s else 0‖
      ≤ ‖((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∑' n : ℕ, if N < n then EulerMaclaurinZeta.emTerm n s else 0‖ := norm_add_le _ _
    _ ≤ 2 + 4 := add_le_add hterm1 hterm2
    _ = 6 := by norm_num
