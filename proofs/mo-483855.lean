import OMAStatements.S_mo_483855
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.MetricSpace.HausdorffDistance

-- Original proof by @tnr00071, https://github.com/lefttosolve2/open-math-agents/pull/294478
-- Revision: share the finite union estimate for both sample and net events,
-- and use one effective sample size identity for all three concentration bounds.
namespace OMA.P_mo_483855

open Filter MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

open OMA.S_mo_483855 Real
open Finset (card_univ mul_sum prod_le_prod' sum_add_distrib sum_comm
  sum_congr sum_const sum_eq_single sum_eq_zero sum_le_sum sum_mul sum_mul_sq_le_sq_mul_sq
  sum_mul_sum sum_neg_distrib sum_nonneg sum_sub_distrib)

noncomputable section

/-! ### Section 1: Parameters, arithmetic bounds, and 1D standard Gaussian lemmas -/

def K0 : ℕ := 64

def M (k : ℕ) : ℕ := 2 ^ (k + 1)

def q (k : ℕ) : ℕ := (k + 1).sqrt

def eps (k : ℕ) : ℝ := ((2 ^ q k : ℕ) : ℝ)⁻¹

def stdPhi (t : ℝ) : ℝ := (gaussianReal 0 1 (Iic t)).toReal

lemma M_pos (k : ℕ) : 0 < M k := by
  unfold M
  positivity

lemma M_ne_zero (k : ℕ) : M k ≠ 0 := (M_pos k).ne'

lemma q_ge_eight {k : ℕ} (hk : K0 ≤ k) : 8 ≤ q k := by
  unfold q K0 at *
  exact Nat.le_sqrt.mpr (by omega)

lemma lt_q_add_one_sq (k : ℕ) : k + 1 < (q k + 1) ^ 2 := by
  simpa [q, sq] using Nat.lt_succ_sqrt (k + 1)

lemma eps_pos (k : ℕ) : 0 < eps k := by
  unfold eps
  positivity

lemma eps_le_quarter {k : ℕ} (hk : K0 ≤ k) : eps k ≤ 1 / 4 := by
  have hq : 8 ≤ q k := q_ge_eight hk
  have hpow : (4 : ℕ) ≤ 2 ^ q k := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpowR : (4 : ℝ) ≤ (2 ^ q k : ℕ) := by exact_mod_cast hpow
  unfold eps
  rw [one_div]
  exact inv_anti₀ (by norm_num) hpowR

lemma nat_poly_lt_two_pow : ∀ m : ℕ, 24 ≤ m → 12800 * m ^ 2 < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : 12800 * (n + 1) ^ 2 ≤ 2 * (12800 * n ^ 2) := by
      have : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      nlinarith
    calc 12800 * (n + 1) ^ 2 ≤ 2 * (12800 * n ^ 2) := hstep
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

lemma nat_two_q_le {d : ℕ} (hd : 65 ≤ d) : 8 * d.sqrt ≤ d := by
  have hq : 8 ≤ d.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsq : d.sqrt * d.sqrt ≤ d := Nat.sqrt_le d
  nlinarith

lemma nat_bound_cov_lt_pow {d : ℕ} (hd : 65 ≤ d) :
    3200 * d ^ 2 < 2 ^ (d - 2 * d.sqrt) := by
  have h8q : 8 * d.sqrt ≤ d := nat_two_q_le hd
  set m := d - 2 * d.sqrt
  have hm_ge : 24 ≤ m := by omega
  have hd_le : d ≤ 2 * m := by omega
  have h1 : 3200 * d ^ 2 ≤ 12800 * m ^ 2 := by nlinarith
  exact lt_of_le_of_lt h1 (nat_poly_lt_two_pow m hm_ge)

lemma two_pow_le_exp (n : ℕ) : ((2 ^ n : ℕ) : ℝ) ≤ exp n := by
  have h2 : (2 : ℝ) ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ)
    linarith
  calc ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    _ ≤ (exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = exp n := by rw [← exp_nat_mul]; simp

lemma nat_bound_norm_lt_exp {d : ℕ} (hd : 65 ≤ d) :
    ((2 ^ d * (16 * d) : ℕ) : ℝ) < exp (50 * (d : ℝ)) := by
  have h1 : 2 ^ d * (16 * d) < 2 ^ (50 * d) := by
    have hd2 : 16 * d < 2 ^ d := by
      have : 16 * d ≤ 3200 * d ^ 2 := by nlinarith
      have hcov := nat_bound_cov_lt_pow hd
      have hle : 2 ^ (d - 2 * d.sqrt) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      omega
    calc 2 ^ d * (16 * d) < 2 ^ d * 2 ^ d := Nat.mul_lt_mul_of_pos_left hd2 (by positivity)
      _ = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (50 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : ((2 ^ d * (16 * d) : ℕ) : ℝ) < ((2 ^ (50 * d) : ℕ) : ℝ) := by exact_mod_cast h1
  refine lt_of_lt_of_le h2 ?_
  simpa [Nat.cast_mul, Nat.cast_ofNat] using two_pow_le_exp (50 * d)

lemma nat_bound_net_lt_exp {d : ℕ} (hd : 65 ≤ d) :
    ((16 * (32 * d ^ 2 * 2 ^ d.sqrt + 1) ^ d * (24 * d * 2 ^ d.sqrt + 1) : ℕ) : ℝ) <
      exp (2 * ((2 ^ (d - 2 * d.sqrt) : ℕ) : ℝ)) := by
  set qd := d.sqrt
  have hqd_le : qd ≤ d := Nat.sqrt_le_self d
  have hd_lt_pow : d < 2 ^ d := Nat.lt_two_pow_self
  have hbase : 32 * d ^ 2 * 2 ^ qd + 1 ≤ 2 ^ (3 * d + 6) := by
    have hqpow : 2 ^ qd ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hqd_le
    have hd2 : d ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left hd_lt_pow.le 2
    have h64 : 32 * d ^ 2 * 2 ^ qd + 1 ≤ 64 * d ^ 2 * 2 ^ qd := by
      have hpos1 : 1 ≤ d ^ 2 * 2 ^ qd := Nat.mul_pos (by positivity) (by positivity)
      nlinarith
    calc 32 * d ^ 2 * 2 ^ qd + 1 ≤ 64 * d ^ 2 * 2 ^ qd := h64
      _ ≤ 64 * (2 ^ d) ^ 2 * 2 ^ d := by
        have hmul1 : 64 * d ^ 2 ≤ 64 * (2 ^ d) ^ 2 := Nat.mul_le_mul_left 64 hd2
        exact Nat.mul_le_mul hmul1 hqpow
      _ = 2 ^ (3 * d + 6) := by
        have : (64 : ℕ) = 2 ^ 6 := by norm_num
        rw [this, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  have hthr : 24 * d * 2 ^ qd + 1 ≤ 2 ^ (3 * d + 6) := by
    refine le_trans ?_ hbase
    have : 24 * d ≤ 32 * d ^ 2 := by nlinarith
    have : 24 * d * 2 ^ qd ≤ 32 * d ^ 2 * 2 ^ qd := Nat.mul_le_mul_right _ this
    omega
  have hexp_lt : 4 + (3 * d + 6) * (d + 1) < 2 * 2 ^ (d - 2 * qd) := by
    have hcov : 3200 * d ^ 2 < 2 ^ (d - 2 * qd) := nat_bound_cov_lt_pow hd
    have : 4 + (3 * d + 6) * (d + 1) ≤ 3200 * d ^ 2 := by nlinarith
    omega
  have hnat : 16 * (32 * d ^ 2 * 2 ^ qd + 1) ^ d * (24 * d * 2 ^ qd + 1) <
      2 ^ (2 * 2 ^ (d - 2 * qd)) := by
    calc 16 * (32 * d ^ 2 * 2 ^ qd + 1) ^ d * (24 * d * 2 ^ qd + 1)
        ≤ 2 ^ 4 * (2 ^ (3 * d + 6)) ^ d * 2 ^ (3 * d + 6) := by
          have h1 : (32 * d ^ 2 * 2 ^ qd + 1) ^ d ≤ (2 ^ (3 * d + 6)) ^ d :=
            Nat.pow_le_pow_left hbase d
          have h2 : 16 * (32 * d ^ 2 * 2 ^ qd + 1) ^ d ≤ 2 ^ 4 * (2 ^ (3 * d + 6)) ^ d :=
            Nat.mul_le_mul_left 16 h1
          exact Nat.mul_le_mul h2 hthr
      _ = 2 ^ (4 + (3 * d + 6) * (d + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
      _ < 2 ^ (2 * 2 ^ (d - 2 * qd)) := Nat.pow_lt_pow_right (by norm_num) hexp_lt
  have hreal : ((16 * (32 * d ^ 2 * 2 ^ qd + 1) ^ d * (24 * d * 2 ^ qd + 1) : ℕ) : ℝ) <
      ((2 ^ (2 * 2 ^ (d - 2 * qd)) : ℕ) : ℝ) := by exact_mod_cast hnat
  refine lt_of_lt_of_le hreal ?_
  simpa [Nat.cast_mul, Nat.cast_ofNat] using two_pow_le_exp (2 * 2 ^ (d - 2 * qd))

lemma hasSubgaussianMGF_stdNormal : HasSubgaussianMGF id 1 (gaussianReal 0 1) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_id_gaussianReal]
    simp

lemma gaussianReal_ge_le_exp {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1 {x : ℝ | a ≤ x}).toReal ≤ exp (-(a ^ 2) / 2) := by
  have h := hasSubgaussianMGF_stdNormal.measure_ge_le ha
  simpa [Measure.real, neg_div] using h

lemma gaussianReal_le_neg_le_exp {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1 {x : ℝ | x ≤ -a}).toReal ≤ exp (-(a ^ 2) / 2) := by
  have h := hasSubgaussianMGF_stdNormal.neg.measure_ge_le ha
  have heq : {x : ℝ | a ≤ (-id) x} = {x : ℝ | x ≤ -a} := by
    ext x
    simp [le_neg]
  rw [heq] at h
  simpa [Measure.real, neg_div] using h

lemma gaussianReal_abs_gt_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1 {x : ℝ | a < |x|}).toReal ≤ 2 * exp (-(a ^ 2) / 2) := by
  have hsub : {x : ℝ | a < |x|} ⊆ {x : ℝ | a ≤ x} ∪ {x : ℝ | x ≤ -a} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases le_or_gt 0 x with h0 | h0
    · left
      rw [abs_of_nonneg h0] at hx
      linarith
    · right
      rw [abs_of_neg h0] at hx
      linarith
  have h1 : (gaussianReal 0 1 {x : ℝ | a < |x|}).toReal ≤
      (gaussianReal 0 1 ({x : ℝ | a ≤ x} ∪ {x : ℝ | x ≤ -a})).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have h2 : (gaussianReal 0 1 ({x : ℝ | a ≤ x} ∪ {x : ℝ | x ≤ -a})).toReal ≤
      (gaussianReal 0 1 {x : ℝ | a ≤ x}).toReal + (gaussianReal 0 1 {x : ℝ | x ≤ -a}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_union_le _ _)
  linarith [gaussianReal_ge_le_exp ha, gaussianReal_le_neg_le_exp ha]

lemma one_sub_stdPhi_le_exp {a : ℝ} (ha : 0 ≤ a) :
    1 - stdPhi a ≤ exp (-(a ^ 2) / 2) := by
  unfold stdPhi
  have hcompl : (Iic a)ᶜ = Ioi a := compl_Iic
  have hprob : (gaussianReal 0 1 (Iic a)).toReal + (gaussianReal 0 1 (Ioi a)).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hcompl,
      measure_add_measure_compl measurableSet_Iic, measure_univ, ENNReal.toReal_one]
  have hmono : (gaussianReal 0 1 (Ioi a)).toReal ≤ (gaussianReal 0 1 {x : ℝ | a ≤ x}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hx => le_of_lt (show a < _ from hx))
  linarith [gaussianReal_ge_le_exp ha]

lemma gaussianPDFReal_zero_one_le_half (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [two_le_pi]
  have hsqrt : (2 : ℝ) ≤ sqrt (2 * Real.pi) := le_sqrt_of_sq_le (by linarith)
  have hinv : (sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hsqrt
  have hexp : exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [exp_le_one_iff]
    nlinarith [sq_nonneg x]
  have hexp_pos : 0 ≤ exp (-(x ^ 2) / 2) := (exp_pos _).le
  calc (sqrt (2 * Real.pi))⁻¹ * exp (-(x ^ 2) / 2)
      ≤ (sqrt (2 * Real.pi))⁻¹ * 1 := by gcongr
    _ = (sqrt (2 * Real.pi))⁻¹ := mul_one _
    _ ≤ 1 / 2 := hinv

lemma gaussianPDFReal_zero_one_le_exp (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ exp (-(x ^ 2) / 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : (1 : ℝ) ≤ sqrt (2 * Real.pi) := le_sqrt_of_sq_le (by linarith [two_le_pi])
  have hinv : (sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
  have hexp_pos : 0 ≤ exp (-(x ^ 2) / 2) := (exp_pos _).le
  calc (sqrt (2 * Real.pi))⁻¹ * exp (-(x ^ 2) / 2)
      ≤ 1 * exp (-(x ^ 2) / 2) := by gcongr
    _ = exp (-(x ^ 2) / 2) := one_mul _

lemma stdPhi_sub_eq_integral {a b : ℝ} (hab : a ≤ b) :
    stdPhi b - stdPhi a = ∫ x in Ioc a b, gaussianPDFReal 0 1 x := by
  unfold stdPhi
  have hdisj : Disjoint (Iic a) (Ioc a b) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1 hx2.1
  have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
  have hadd : gaussianReal 0 1 (Iic b) =
      gaussianReal 0 1 (Iic a) + gaussianReal 0 1 (Ioc a b) := by
    rw [← hunion, measure_union hdisj measurableSet_Ioc]
  have hsub : (gaussianReal 0 1 (Iic b)).toReal - (gaussianReal 0 1 (Iic a)).toReal =
      (gaussianReal 0 1 (Ioc a b)).toReal := by
    rw [hadd, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  rw [hsub, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg 0 1 x

lemma stdPhi_lipschitz (a b : ℝ) : |stdPhi a - stdPhi b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  have hdiff := stdPhi_sub_eq_integral hab
  have hnonneg : 0 ≤ stdPhi b - stdPhi a := by
    rw [hdiff]
    exact setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg 0 1 x
  rw [abs_of_nonneg hnonneg, hdiff]
  have hle : ∫ x in Ioc a b, gaussianPDFReal 0 1 x ≤
      ∫ _ in Ioc a b, (1 : ℝ) := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc ?_
    intro x _
    exact (gaussianPDFReal_zero_one_le_half x).trans (by norm_num)
  refine hle.trans ?_
  simp [Measure.real, volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma stdPhi_scale_bound {α t : ℝ} (hα : 1 / 2 ≤ α) :
    |stdPhi (α * t) - stdPhi t| ≤ 2 * |α - 1| := by
  set a := min (α * t) t
  set b := max (α * t) t
  have hab : a ≤ b := min_le_max
  have hba : b - a = |α - 1| * |t| := by
    have : b - a = |α * t - t| := by
      rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [this, show α * t - t = (α - 1) * t by ring, abs_mul]
  have habs_eq : |stdPhi (α * t) - stdPhi t| = stdPhi b - stdPhi a := by
    have hmono : Monotone stdPhi := fun x y hxy =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hxy))
    rcases le_total (α * t) t with h | h
    · have ha : a = α * t := min_eq_left h
      have hb : b = t := max_eq_right h
      rw [ha, hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono h))]
    · have ha : a = t := min_eq_right h
      have hb : b = α * t := max_eq_left h
      rw [ha, hb, abs_of_nonneg (sub_nonneg.mpr (hmono h))]
  rw [habs_eq, stdPhi_sub_eq_integral hab]
  have hx_bound : ∀ x ∈ Ioc a b, gaussianPDFReal 0 1 x ≤ exp (-(t ^ 2) / 8) := by
    intro x hx
    refine (gaussianPDFReal_zero_one_le_exp x).trans ?_
    apply exp_le_exp.mpr
    have hsq : t ^ 2 / 4 ≤ x ^ 2 := by
      rcases le_or_gt 0 t with ht | ht
      · have h1 : t / 2 ≤ a := le_min (by nlinarith) (by linarith)
        have h2 : t / 2 ≤ x := h1.trans (le_of_lt hx.1)
        nlinarith
      · have h1 : b ≤ t / 2 := max_le (by nlinarith) (by linarith)
        have h2 : x ≤ t / 2 := hx.2.trans h1
        nlinarith
    linarith
  have hint : ∫ x in Ioc a b, gaussianPDFReal 0 1 x ≤
      ∫ _ in Ioc a b, exp (-(t ^ 2) / 8) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc hx_bound
  have hconst : ∫ _ in Ioc a b, exp (-(t ^ 2) / 8) =
      (b - a) * exp (-(t ^ 2) / 8) := by
    simp [Measure.real, volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hconst, hba] at hint
  have hte : |t| * exp (-(t ^ 2) / 8) ≤ 2 := by
    have hexp_ge : 1 + t ^ 2 / 8 ≤ exp (t ^ 2 / 8) := by
      linarith [add_one_le_exp (t ^ 2 / 8)]
    have hquad : |t| / 2 ≤ 1 + t ^ 2 / 8 := by
      have : (|t| - 2) ^ 2 ≥ 0 := sq_nonneg _
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    have h1 : |t| / 2 ≤ exp (t ^ 2 / 8) := hquad.trans hexp_ge
    have hpos : 0 < exp (t ^ 2 / 8) := exp_pos _
    rw [show -(t ^ 2) / 8 = -(t ^ 2 / 8) by ring, exp_neg]
    calc |t| * (exp (t ^ 2 / 8))⁻¹
        ≤ (2 * exp (t ^ 2 / 8)) * (exp (t ^ 2 / 8))⁻¹ := by gcongr; linarith
      _ = 2 := by field_simp
  calc ∫ x in Ioc a b, gaussianPDFReal 0 1 x
      ≤ |α - 1| * |t| * exp (-(t ^ 2) / 8) := hint
    _ = |α - 1| * (|t| * exp (-(t ^ 2) / 8)) := mul_assoc _ _ _
    _ ≤ |α - 1| * 2 := by gcongr
    _ = 2 * |α - 1| := mul_comm _ _

lemma gaussianReal_fourth_moment_le :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) ≤ 96 := by
  have hpoint : ∀ x : ℝ, x ^ 4 ≤ 24 * (exp x + exp (-x)) := by
    intro x
    have h1 : |x| ^ 4 / (Nat.factorial 4 : ℝ) ≤ exp |x| :=
      pow_div_factorial_le_exp |x| (abs_nonneg x) 4
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    have hsq4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hfact, hsq4] at h1
    have h2 : exp |x| ≤ exp x + exp (-x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [exp_pos (-x)]
      · rw [abs_of_neg hx]; linarith [exp_pos x]
    linarith
  have hint4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have hmem : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
    have hnorm := hmem.integrable_norm_pow (by norm_num)
    have heq4 : (fun x : ℝ => ‖(id : ℝ → ℝ) x‖ ^ 4) = fun x => x ^ 4 := by
      ext x
      rw [id, norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rwa [heq4] at hnorm
  have hint_exp : Integrable (fun x : ℝ => 24 * (exp x + exp (-x))) (gaussianReal 0 1) := by
    have h1 : Integrable (fun x : ℝ => exp (1 * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal 1
    have h2 : Integrable (fun x : ℝ => exp ((-1) * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (-1)
    have h1' : Integrable (fun x : ℝ => exp x) (gaussianReal 0 1) := by simpa using h1
    have h2' : Integrable (fun x : ℝ => exp (-x)) (gaussianReal 0 1) := by simpa using h2
    exact (h1'.add h2').const_mul 24
  have hle : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) ≤
      ∫ x : ℝ, 24 * (exp x + exp (-x)) ∂(gaussianReal 0 1) :=
    integral_mono hint4 hint_exp hpoint
  have h1 : ∫ x : ℝ, exp x ∂(gaussianReal 0 1) = exp (1 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 1
    simpa [mgf] using this
  have h2 : ∫ x : ℝ, exp (-x) ∂(gaussianReal 0 1) = exp (1 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-1)
    simpa [mgf] using this
  have hint_e1 : Integrable (fun x : ℝ => exp x) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have hint_e2 : Integrable (fun x : ℝ => exp (-x)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have heval : ∫ x : ℝ, 24 * (exp x + exp (-x)) ∂(gaussianReal 0 1) =
      48 * exp (1 / 2) := by
    rw [integral_const_mul, integral_add hint_e1 hint_e2, h1, h2]
    ring
  have hexp_half : exp (1 / 2) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by
      linarith [add_one_le_exp (-(1 / 2 : ℝ))]
    rw [exp_neg] at h1
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    simpa using hinv
  linarith

lemma gaussianReal_Icc_quarter_le (y : ℝ) :
    gaussianReal 0 1 (Icc (y - 1 / 4) (y + 1 / 4)) ≤ (4 : ENNReal)⁻¹ := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  have hle : ∫ x in Icc (y - 1 / 4) (y + 1 / 4), gaussianPDFReal 0 1 x ≤
      ∫ _ in Icc (y - 1 / 4) (y + 1 / 4), (1 / 2 : ℝ) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc
      (fun x _ => gaussianPDFReal_zero_one_le_half x)
  have hconst : ∫ _ in Icc (y - 1 / 4) (y + 1 / 4), (1 / 2 : ℝ) = 1 / 4 := by
    simp only [setIntegral_const, smul_eq_mul, Measure.real, volume_Icc]
    have hlen : (y + 1 / 4) - (y - 1 / 4) = (1 / 2 : ℝ) := by ring
    rw [hlen, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hconst] at hle
  calc ENNReal.ofReal (∫ x in Icc (y - 1 / 4) (y + 1 / 4), gaussianPDFReal 0 1 x)
      ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hle
    _ = (4 : ENNReal)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num

/-! ### Section 2: Standard Gaussian on `Space k` -/

def nu (k : ℕ) : Measure (Space k) := stdGaussian (Space k)

instance instIsProbabilityMeasure_nu (k : ℕ) : IsProbabilityMeasure (nu k) :=
  isProbabilityMeasure_stdGaussian

instance instIsGaussian_nu (k : ℕ) : IsGaussian (nu k) :=
  isGaussian_stdGaussian

lemma nu_coord_law (k : ℕ) (i : Fin (k + 1)) :
    (nu k).map (fun x : Space k => x i) = gaussianReal 0 1 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (ι := Fin (k + 1)) (μ := 0) (S := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))
    Matrix.PosSemidef.one (i := i)
  simpa [nu, multivariateGaussian_zero_one] using hmp.map_eq

lemma nu_integrable_coord_sq (k : ℕ) (i : Fin (k + 1)) :
    Integrable (fun x : Space k => (x i) ^ 2) (nu k) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hlaw := nu_coord_law k i
  rw [← hlaw, integrable_map_measure (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def] using h

lemma integral_eval_pi {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {g : α → ℝ}
    (hg : AEStronglyMeasurable g (μ i)) :
    ∫ ω : ι → α, g (ω i) ∂(Measure.pi μ) = ∫ x : α, g x ∂(μ i) := by
  have hmp := measurePreserving_eval μ i
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by rwa [hmp.map_eq])]

lemma nu_integrable_coord_fourth (k : ℕ) (i : Fin (k + 1)) :
    Integrable (fun x : Space k => (x i) ^ 4) (nu k) := by
  have h : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have hmem : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
    have hnorm := hmem.integrable_norm_pow (by norm_num)
    have heq4 : (fun x : ℝ => ‖(id : ℝ → ℝ) x‖ ^ 4) = fun x => x ^ 4 := by
      ext x
      rw [id, norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rwa [heq4] at hnorm
  have hlaw := nu_coord_law k i
  rw [← hlaw, integrable_map_measure (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def] using h

lemma nu_integral_coord (k : ℕ) (i : Fin (k + 1)) :
    ∫ x : Space k, x i ∂(nu k) = 0 := by
  have hlaw := nu_coord_law k i
  have h : ∫ y : ℝ, y ∂((nu k).map (fun x : Space k => x i)) = 0 := by
    rw [hlaw, integral_id_gaussianReal]
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

lemma nu_coordProduct (k : ℕ) (i j : Fin (k + 1)) :
    coordProduct (nu k) i j = if i = j then 1 else 0 := by
  have hcov := covariance_eval_multivariateGaussian
    (ι := Fin (k + 1)) (μ := 0) (S := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))
    Matrix.PosSemidef.one i j
  rw [multivariateGaussian_zero_one] at hcov
  change cov[fun x : Space k => x i, fun x : Space k => x j; nu k] =
    (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i j at hcov
  have hmem : ∀ l : Fin (k + 1), MemLp (fun x : Space k => x l) 2 (nu k) := by
    intro l
    have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    rw [← nu_coord_law k l, memLp_map_measure_iff (by fun_prop) (by fun_prop)] at h
    simpa [Function.comp_def] using h
  rw [covariance_eq_sub (hmem i) (hmem j)] at hcov
  rw [nu_integral_coord, nu_integral_coord, mul_zero, sub_zero] at hcov
  simpa [coordProduct, Matrix.one_apply] using hcov

lemma nu_integral_coord_sq_mul_sq (k : ℕ) (a b : Fin (k + 1)) :
    ∫ x : Space k, ((x a * x b) - (if a = b then 1 else 0)) ^ 2 ∂(nu k) ≤ 96 := by
  by_cases hab : a = b
  · subst hab
    have hlaw := nu_coord_law k a
    have h : ∫ x : Space k, (x a * x a - 1) ^ 2 ∂(nu k) =
        ∫ y : ℝ, (y ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hlaw, integral_map (by fun_prop) (by fun_prop)]
      congr 1; ext x; ring
    simp only [↓reduceIte, h]
    have hint4 : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 1) := by
      have hmem : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
      have hnorm := hmem.integrable_norm_pow (by norm_num)
      have heq4 : (fun x : ℝ => ‖(id : ℝ → ℝ) x‖ ^ 4) = fun x => x ^ 4 := by
        ext x
        rw [id, norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rwa [heq4] at hnorm
    have hint2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hexpand : (fun y : ℝ => (y ^ 2 - 1) ^ 2) = fun y => (y ^ 4 - 2 * y ^ 2) + 1 := by
      ext y; ring
    have hsub2 : Integrable (fun y : ℝ => y ^ 4 - 2 * y ^ 2) (gaussianReal 0 1) :=
      hint4.sub (hint2.const_mul 2)
    rw [hexpand, integral_add hsub2 (integrable_const 1),
      integral_sub hint4 (hint2.const_mul 2), integral_const_mul, integral_const]
    have hvar : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral (by fun_prop)] at this
      simpa using this
    rw [hvar]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    linarith [gaussianReal_fourth_moment_le]
  · simp only [hab, ↓reduceIte, sub_zero]
    rw [show nu k = (Measure.pi (fun _ : Fin (k + 1) => gaussianReal 0 1)).map (toLp 2) from
      map_pi_eq_stdGaussian.symm]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have heq : (fun x : Fin (k + 1) → ℝ => ((toLp 2 x) a * (toLp 2 x) b) ^ 2) =
        fun x => (x a) ^ 2 * (x b) ^ 2 := by
      ext x; simp [mul_pow]
    rw [heq]
    have hind : IndepFun (fun x : Fin (k + 1) → ℝ => (x a) ^ 2)
        (fun x : Fin (k + 1) → ℝ => (x b) ^ 2)
        (Measure.pi (fun _ : Fin (k + 1) => gaussianReal 0 1)) := by
      have hpi := iIndepFun_pi (μ := fun _ : Fin (k + 1) => gaussianReal 0 1)
        (X := fun _ (r : ℝ) => r ^ 2) (fun _ => by fun_prop)
      exact hpi.indepFun hab
    rw [hind.integral_fun_mul_eq_mul_integral
      (((measurable_pi_apply a).pow_const 2).aestronglyMeasurable)
      (((measurable_pi_apply b).pow_const 2).aestronglyMeasurable)]
    have heval : ∀ l : Fin (k + 1),
        ∫ x : Fin (k + 1) → ℝ, (x l) ^ 2 ∂(Measure.pi (fun _ : Fin (k + 1) => gaussianReal 0 1)) = 1 := by
      intro l
      rw [integral_eval_pi l (g := fun y : ℝ => y ^ 2) (by fun_prop)]
      have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral (by fun_prop)] at this
      simpa using this
    rw [heval a, heval b]
    norm_num

lemma nu_halfspace_eq_stdPhi {k : ℕ} {c : Space k} (hc : ‖c‖ = 1) (t : ℝ) :
    (nu k (halfspace c t)).toReal = stdPhi t := by
  let L : StrongDual ℝ (Space k) := innerSL ℝ c
  have hpre : halfspace c t = L ⁻¹' Iic t := by
    ext x
    simp only [halfspace, mem_ofPred_eq, mem_preimage, mem_Iic, L, innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ i : Fin (k + 1), c i * x i = ∑ i : Fin (k + 1), x i * c i :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum]
  have hmap : (nu k).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, nu, integral_strongDual_stdGaussian L,
      variance_dual_stdGaussian L]
    have hnorm : ‖L‖ = 1 := by
      simp [L, innerSL_apply_norm, hc]
    simp [hnorm]
  rw [hpre, ← Measure.map_apply L.continuous.measurable measurableSet_Iic, hmap, stdPhi]

lemma nu_halfspace_eq_stdPhi_div {k : ℕ} {c : Space k} (hc : c ≠ 0) (t : ℝ) :
    (nu k (halfspace c t)).toReal = stdPhi (t / ‖c‖) := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : Space k := ‖c‖⁻¹ • c
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hset : halfspace c t = halfspace u (t / ‖c‖) := by
    ext x
    simp only [halfspace, mem_ofPred_eq, u, PiLp.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin (k + 1), ‖c‖⁻¹ * c i * x i = ‖c‖⁻¹ * ∑ i : Fin (k + 1), c i * x i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _; ring
    rw [hsum, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hpos)]
  rw [hset, nu_halfspace_eq_stdPhi hu]

lemma nu_ball_quarter_le (k : ℕ) (y : Space k) :
    nu k (Metric.ball y (1 / 4)) ≤ ((4 : ENNReal) ^ (k + 1))⁻¹ := by
  rw [nu, ← map_pi_eq_stdGaussian]
  have hmeas : Measurable (toLp 2 : (Fin (k + 1) → ℝ) → Space k) := by fun_prop
  rw [Measure.map_apply hmeas Metric.isOpen_ball.measurableSet]
  let box : Set (Fin (k + 1) → ℝ) :=
    Set.univ.pi (fun i => Icc (y i - 1 / 4) (y i + 1 / 4))
  have hsub : (toLp 2) ⁻¹' Metric.ball y (1 / 4) ⊆ box := by
    intro x hx i _
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : |x i - y i| ≤ ‖toLp 2 x - y‖ := by
      have := PiLp.norm_apply_le (toLp 2 x - y) i
      simpa [norm_eq_abs] using this
    have hlt : |x i - y i| < 1 / 4 := lt_of_le_of_lt hcoord hx
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  calc Measure.pi (fun _ : Fin (k + 1) => gaussianReal 0 1) ((toLp 2) ⁻¹' Metric.ball y (1 / 4))
      ≤ Measure.pi (fun _ : Fin (k + 1) => gaussianReal 0 1) box := measure_mono hsub
    _ = ∏ i : Fin (k + 1), gaussianReal 0 1 (Icc (y i - 1 / 4) (y i + 1 / 4)) :=
      Measure.pi_pi _ _
    _ ≤ ∏ _ : Fin (k + 1), (4 : ENNReal)⁻¹ :=
      prod_le_prod' (fun i _ => gaussianReal_Icc_quarter_le (y i))
    _ = ((4 : ENNReal) ^ (k + 1))⁻¹ := by
      simp [ENNReal.inv_pow]

/-! ### Section 3: Empirical measures and probabilistic existence of a good sample -/

def empMeasure {k : ℕ} (ω : Fin (M k) → Space k) : Measure (Space k) :=
  ((M k : ENNReal)⁻¹) • ∑ j : Fin (M k), Measure.dirac (ω j)

instance instIsProbabilityMeasure_empMeasure {k : ℕ} (ω : Fin (M k) → Space k) :
    IsProbabilityMeasure (empMeasure ω) where
  measure_univ := by
    simp [empMeasure, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (M_ne_zero k))
      (ENNReal.natCast_ne_top _)]

lemma empMeasure_apply_toReal {k : ℕ} (ω : Fin (M k) → Space k) {s : Set (Space k)}
    (hs : MeasurableSet s) :
    (empMeasure ω s).toReal = ((M k : ℝ)⁻¹) * ∑ j : Fin (M k), s.indicator (1 : Space k → ℝ) (ω j) := by
  simp only [empMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply' _ hs]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ => by by_cases h : ω j ∈ s <;> simp [indicator, h])]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : ω j ∈ s <;> simp [indicator, h]

lemma integrable_empMeasure {k : ℕ} (ω : Fin (M k) → Space k) (f : Space k → ℝ) :
    Integrable f (empMeasure ω) := by
  unfold empMeasure
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (M_ne_zero k)))
  rw [integrable_finsetSum_measure]
  intro j _
  exact integrable_dirac (by simp)

lemma integral_empMeasure {k : ℕ} (ω : Fin (M k) → Space k) (f : Space k → ℝ) :
    ∫ x, f x ∂(empMeasure ω) = ((M k : ℝ)⁻¹) * ∑ j : Fin (M k), f (ω j) := by
  unfold empMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun j _ => integrable_dirac (by simp))]
  simp only [smul_eq_mul, integral_dirac]

def P (k : ℕ) : Measure (Fin (M k) → Space k) :=
  Measure.pi (fun _ : Fin (M k) => nu k)

instance instIsProbabilityMeasure_P (k : ℕ) : IsProbabilityMeasure (P k) := by
  unfold P
  infer_instance

def empMean {k : ℕ} (ω : Fin (M k) → Space k) : Space k :=
  ((M k : ℝ)⁻¹) • ∑ j : Fin (M k), ω j

def empSecond {k : ℕ} (ω : Fin (M k) → Space k) (a b : Fin (k + 1)) : ℝ :=
  ((M k : ℝ)⁻¹) * ∑ j : Fin (M k), ω j a * ω j b

def gridG (k : ℕ) : ℕ := 16 * (k + 1) ^ 2 * 2 ^ q k

def gridL (k : ℕ) : ℕ := 12 * (k + 1) * 2 ^ q k

def gridVec (k : ℕ) (idx : Fin (k + 1) → Fin (2 * gridG k + 1)) : Space k :=
  toLp 2 (fun i => (((idx i : ℕ) : ℝ) - (gridG k : ℝ)) / (gridG k : ℝ))

def gridThr (k : ℕ) (idx : Fin (2 * gridL k + 1)) : ℝ :=
  (((idx : ℕ) : ℝ) - (gridL k : ℝ)) * eps k

def badNorm (k : ℕ) : Set (Fin (M k) → Space k) :=
  {ω | ∃ j : Fin (M k), 10 * ((k + 1 : ℕ) : ℝ) < ‖ω j‖}

def badMean (k : ℕ) : Set (Fin (M k) → Space k) :=
  {ω | eps k < ‖empMean ω‖}

def badCov (k : ℕ) : Set (Fin (M k) → Space k) :=
  {ω | (eps k / 2) ^ 2 < ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
    (empSecond ω a b - (if a = b then 1 else 0)) ^ 2}

def badNet (k : ℕ) : Set (Fin (M k) → Space k) :=
  {ω | ∃ (ic : Fin (k + 1) → Fin (2 * gridG k + 1)) (it : Fin (2 * gridL k + 1)),
    eps k < |(empMeasure ω (halfspace (gridVec k ic) (gridThr k it))).toReal -
      (nu k (halfspace (gridVec k ic) (gridThr k it))).toReal|}

lemma measurableSet_halfspace {k : ℕ} (c : Space k) (t : ℝ) :
    MeasurableSet (halfspace c t) := by
  have hcont : Continuous (fun x : Space k => ∑ i : Fin (k + 1), c i * x i) := by
    fun_prop
  exact measurableSet_le hcont.measurable measurable_const

-- A common bound on a doubly indexed family controls the entire bad event.
lemma prob_union_bound {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} {E : I → J → Set Ω} {b : ℝ}
    (h : s ⊆ ⋃ i, ⋃ j, E i j) (hE : ∀ i j, (μ (E i j)).toReal ≤ b) :
    (μ s).toReal ≤ (Fintype.card I : ℝ) * Fintype.card J * b := by
  refine (measureReal_mono (μ := μ) h).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [mul_assoc]
  have total : ∀ i, μ.real (⋃ j, E i j) ≤ Fintype.card J * b := by
    intro i
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simpa [Measure.real] using (sum_le_sum (s := Finset.univ) (fun j _ => hE i j))
  simpa using (sum_le_sum (s := Finset.univ) (fun i _ => total i))

lemma prob_badNorm_lt {k : ℕ} (hk : K0 ≤ k) :
    (P k (badNorm k)).toReal < 1 / 8 := by
  set d := k + 1
  have hd : 65 ≤ d := by unfold K0 at hk; omega
  have hsub : badNorm k ⊆
      ⋃ j : Fin (M k), ⋃ i : Fin d, {ω | 10 * sqrt (d : ℝ) < |ω j i|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    rcases hω with ⟨j, hj⟩
    have hsq : ‖ω j‖ ^ 2 ≤ (10 * (d : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖ω j i‖ ^ 2
          = ∑ i : Fin d, |ω j i| ^ 2 := by simp [norm_eq_abs]
        _ ≤ ∑ _ : Fin d, (10 * sqrt (d : ℝ)) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hnot j i) 2
        _ = (d : ℝ) * (100 * (d : ℝ)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
            sq_sqrt (Nat.cast_nonneg d)]
          ring
        _ = (10 * (d : ℝ)) ^ 2 := by ring
    have hle : ‖ω j‖ ≤ 10 * (d : ℝ) := by
      nlinarith [norm_nonneg (ω j)]
    linarith
  have hsingle : ∀ (j : Fin (M k)) (i : Fin d),
      (P k {ω | 10 * sqrt (d : ℝ) < |ω j i|}).toReal ≤ 2 * exp (-50 * (d : ℝ)) := by
    intro j i
    have hmp1 := measurePreserving_eval (fun _ : Fin (M k) => nu k) j
    have heq1 : P k {ω | 10 * sqrt (d : ℝ) < |ω j i|} =
        nu k {x : Space k | 10 * sqrt (d : ℝ) < |x i|} := by
      have hms : MeasurableSet {x : Space k | 10 * sqrt (d : ℝ) < |x i|} :=
        measurableSet_lt measurable_const (by fun_prop)
      simpa [P] using hmp1.measure_preimage hms.nullMeasurableSet
    have heq2 : nu k {x : Space k | 10 * sqrt (d : ℝ) < |x i|} =
        gaussianReal 0 1 {r : ℝ | 10 * sqrt (d : ℝ) < |r|} := by
      rw [← nu_coord_law k i, Measure.map_apply (by fun_prop)
        (measurableSet_lt measurable_const (by fun_prop))]
      rfl
    rw [heq1, heq2]
    have htail := gaussianReal_abs_gt_le (a := 10 * sqrt (d : ℝ)) (by positivity)
    have hsq : -((10 * sqrt (d : ℝ)) ^ 2) / 2 = -50 * (d : ℝ) := by
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg d)]
      ring
    rwa [hsq] at htail
  have hsum : (P k (badNorm k)).toReal ≤
      (M k : ℝ) * (d : ℝ) * (2 * exp (-50 * (d : ℝ))) := by
    simpa using prob_union_bound (P k) hsub hsingle
  refine lt_of_le_of_lt hsum ?_
  have hexp := nat_bound_norm_lt_exp hd
  have hpos : 0 < exp (50 * (d : ℝ)) := exp_pos _
  rw [show -50 * (d : ℝ) = -(50 * (d : ℝ)) by ring, exp_neg]
  rw [show (M k : ℝ) * (d : ℝ) * (2 * (exp (50 * (d : ℝ)))⁻¹) =
    ((M k : ℝ) * (16 * (d : ℝ))) / (8 * exp (50 * (d : ℝ))) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hcast : ((2 ^ d * (16 * d) : ℕ) : ℝ) = (M k : ℝ) * (16 * (d : ℝ)) := by
    simp [M, d]
  linarith

lemma effective_sample_size {k : ℕ} (hd : 65 ≤ k + 1) :
    (M k : ℝ) * (eps k) ^ 2 = ((2 ^ (k + 1 - 2 * q k) : ℕ) : ℝ) := by
  set d := k + 1
  have h2q : 2 * q k ≤ d := by
    have := nat_two_q_le hd
    change 8 * q k ≤ d at this
    omega
  unfold M eps
  rw [inv_pow]
  have hpow : (2 ^ d : ℕ) = 2 ^ (d - 2 * q k) * (2 ^ q k) ^ 2 := by
    rw [← pow_mul, mul_comm (q k) 2, ← pow_add, Nat.sub_add_cancel h2q]
  have hpowR : ((2 ^ d : ℕ) : ℝ) = ((2 ^ (d - 2 * q k) : ℕ) : ℝ) * ((2 ^ q k : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hpow
  change ((2 ^ d : ℕ) : ℝ) * (((2 ^ q k : ℕ) : ℝ) ^ 2)⁻¹ = _
  rw [hpowR]
  field_simp

lemma prob_badMean_lt {k : ℕ} (hk : K0 ≤ k) :
    (P k (badMean k)).toReal < 1 / 8 := by
  set d := k + 1
  have hd : 65 ≤ d := by unfold K0 at hk; omega
  have hMpos : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  have hint_prod : ∀ (i : Fin d) (j₁ j₂ : Fin (M k)),
      Integrable (fun ω : Fin (M k) → Space k => ω j₁ i * ω j₂ i) (P k) := by
    intro i j₁ j₂
    have hmem : ∀ j : Fin (M k), MemLp (fun ω : Fin (M k) → Space k => ω j i) 2 (P k) := by
      intro j
      have hmp := measurePreserving_eval (fun _ : Fin (M k) => nu k) j
      have hnu : MemLp (fun x : Space k => x i) 2 (nu k) := by
        have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
        rw [← nu_coord_law k i, memLp_map_measure_iff (by fun_prop) (by fun_prop)] at h
        simpa [Function.comp_def] using h
      exact hnu.comp_measurePreserving hmp
    exact (hmem j₁).integrable_mul (hmem j₂)
  have hnorm_sq : ∀ ω : Fin (M k) → Space k,
      ‖empMean ω‖ ^ 2 = ((M k : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin d, ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), ω j₁ i * ω j₂ i := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin d, ‖empMean ω i‖ ^ 2 =
        ((M k : ℝ) ^ 2)⁻¹ * ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), ω j₁ i * ω j₂ i := by
      intro i
      simp only [norm_eq_abs, sq_abs, empMean, PiLp.smul_apply, smul_eq_mul]
      have hsum_apply : (∑ j : Fin (M k), ω j) i = ∑ j : Fin (M k), ω j i := by
        simp
      rw [hsum_apply, mul_pow, inv_pow, sq (∑ j : Fin (M k), ω j i), sum_mul_sum]
    simp_rw [hcoord]
    rw [← mul_sum]
  have hint_sq : Integrable (fun ω : Fin (M k) → Space k => ‖empMean ω‖ ^ 2) (P k) := by
    simp_rw [hnorm_sq]
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j₁ _ =>
      integrable_finsetSum _ fun j₂ _ => hint_prod i j₁ j₂
  have hexp_eq : ∫ ω, ‖empMean ω‖ ^ 2 ∂(P k) = (d : ℝ) / (M k : ℝ) := by
    simp_rw [hnorm_sq]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j₁ _ =>
      integrable_finsetSum _ fun j₂ _ => hint_prod i j₁ j₂)]
    have hinner : ∀ i : Fin d,
        ∫ ω, (∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), ω j₁ i * ω j₂ i) ∂(P k) = (M k : ℝ) := by
      intro i
      rw [integral_finsetSum _ (fun j₁ _ =>
        integrable_finsetSum _ fun j₂ _ => hint_prod i j₁ j₂)]
      have hterm : ∀ j₁ : Fin (M k),
          ∫ ω, (∑ j₂ : Fin (M k), ω j₁ i * ω j₂ i) ∂(P k) = 1 := by
        intro j₁
        rw [integral_finsetSum _ (fun j₂ _ => hint_prod i j₁ j₂)]
        rw [sum_eq_single j₁]
        · rw [P, integral_eval_pi j₁ (g := fun x : Space k => x i * x i) (by fun_prop)]
          simpa [coordProduct] using nu_coordProduct k i i
        · intro j₂ _ hne
          have hpi := iIndepFun_pi (μ := fun _ : Fin (M k) => nu k)
            (X := fun _ (x : Space k) => x i) (fun _ => by fun_prop)
          have hind := hpi.indepFun hne.symm
          have hmeas_eval : ∀ j : Fin (M k),
              AEStronglyMeasurable (fun ω : Fin (M k) → Space k => ω j i) (P k) := fun j =>
            ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_apply j)).aestronglyMeasurable
          rw [P]
          rw [hind.integral_fun_mul_eq_mul_integral (hmeas_eval j₁) (hmeas_eval j₂)]
          rw [integral_eval_pi j₁ (g := fun x : Space k => x i) (by fun_prop),
            nu_integral_coord, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      simp [hterm]
    simp_rw [hinner]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => sq_nonneg ‖empMean ω‖) hint_sq ((eps k) ^ 2)
  have hsub : badMean k ⊆ {ω | (eps k) ^ 2 ≤ ‖empMean ω‖ ^ 2} := by
    intro ω hω
    simp only [badMean, mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ (eps_pos k).le hω.le 2
  have hmeas : (P k (badMean k)).toReal ≤ (P k {ω | (eps k) ^ 2 ≤ ‖empMean ω‖ ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hbound : (eps k) ^ 2 * (P k {ω | (eps k) ^ 2 ≤ ‖empMean ω‖ ^ 2}).toReal ≤
      (d : ℝ) / (M k : ℝ) := by
    rw [← hexp_eq]
    simpa [Measure.real] using hmarkov
  have heps2 : 0 < (eps k) ^ 2 := pow_pos (eps_pos k) 2
  have hle : (P k (badMean k)).toReal ≤ (d : ℝ) / ((M k : ℝ) * (eps k) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc (P k (badMean k)).toReal * ((M k : ℝ) * (eps k) ^ 2)
        = (M k : ℝ) * ((eps k) ^ 2 * (P k (badMean k)).toReal) := by ring
      _ ≤ (M k : ℝ) * ((eps k) ^ 2 * (P k {ω | (eps k) ^ 2 ≤ ‖empMean ω‖ ^ 2}).toReal) := by gcongr
      _ ≤ (M k : ℝ) * ((d : ℝ) / (M k : ℝ)) := by gcongr
      _ = (d : ℝ) := by field_simp
  refine lt_of_le_of_lt hle ?_
  have hcov := nat_bound_cov_lt_pow hd
  have hMeps := effective_sample_size hd
  rw [hMeps, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hnat : 8 * d < 2 ^ (d - 2 * q k) := by
    have h8le : 8 * d ≤ 3200 * d ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_right d (by omega))
    exact lt_of_le_of_lt h8le hcov
  have hreal : (8 * (d : ℝ)) < ((2 ^ (d - 2 * q k) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

lemma prob_badCov_lt {k : ℕ} (hk : K0 ≤ k) :
    (P k (badCov k)).toReal < 1 / 8 := by
  set d := k + 1
  have hd : 65 ≤ d := by unfold K0 at hk; omega
  have hMpos : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  let Z : Fin d → Fin d → Fin (M k) → (Fin (M k) → Space k) → ℝ :=
    fun a b j ω => ω j a * ω j b - (if a = b then 1 else 0)
  have hZmem : ∀ (a b : Fin d) (j : Fin (M k)), MemLp (Z a b j) 2 (P k) := by
    intro a b j
    have hmp := measurePreserving_eval (fun _ : Fin (M k) => nu k) j
    have hprod : MemLp (fun x : Space k => x a * x b) 2 (nu k) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine Integrable.mono' ((nu_integrable_coord_fourth k a).add (nu_integrable_coord_fourth k b))
        (by fun_prop) (ae_of_all _ fun x => ?_)
      have hnn : 0 ≤ (x a * x b) ^ 2 := sq_nonneg _
      rw [norm_eq_abs, abs_of_nonneg hnn, mul_pow]
      change (x a) ^ 2 * (x b) ^ 2 ≤ (x a) ^ 4 + (x b) ^ 4
      nlinarith [sq_nonneg ((x a) ^ 2 - (x b) ^ 2)]
    have hnuZ : MemLp (fun x : Space k => x a * x b - (if a = b then 1 else 0)) 2 (nu k) :=
      hprod.sub (memLp_const _)
    exact hnuZ.comp_measurePreserving hmp
  have hint_prod : ∀ (a b : Fin d) (j₁ j₂ : Fin (M k)),
      Integrable (fun ω => Z a b j₁ ω * Z a b j₂ ω) (P k) :=
    fun a b j₁ j₂ => (hZmem a b j₁).integrable_mul (hZmem a b j₂)
  let F : (Fin (M k) → Space k) → ℝ := fun ω =>
    ∑ a : Fin d, ∑ b : Fin d, (empSecond ω a b - (if a = b then 1 else 0)) ^ 2
  have hF_eq : ∀ ω, F ω = ((M k : ℝ) ^ 2)⁻¹ *
      ∑ a : Fin d, ∑ b : Fin d, ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω := by
    intro ω
    have hterm : ∀ a b : Fin d,
        (empSecond ω a b - (if a = b then 1 else 0)) ^ 2 =
        ((M k : ℝ) ^ 2)⁻¹ * ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω := by
      intro a b
      have hdiff : empSecond ω a b - (if a = b then 1 else 0) =
          (M k : ℝ)⁻¹ * ∑ j : Fin (M k), Z a b j ω := by
        unfold empSecond
        simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [hdiff, mul_pow, inv_pow, sq (∑ j : Fin (M k), Z a b j ω), sum_mul_sum]
    simp only [F]
    simp_rw [hterm, ← mul_sum]
  have hint_F : Integrable F (P k) := by
    have hFeq' : F = fun ω => ((M k : ℝ) ^ 2)⁻¹ *
        ∑ a : Fin d, ∑ b : Fin d, ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω :=
      funext hF_eq
    rw [hFeq']
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun j₁ _ =>
      integrable_finsetSum _ fun j₂ _ => hint_prod a b j₁ j₂
  have hF_int : ∫ ω, F ω ∂(P k) ≤ 96 * (d : ℝ) ^ 2 / (M k : ℝ) := by
    simp_rw [hF_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun a _ =>
      integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun j₁ _ =>
      integrable_finsetSum _ fun j₂ _ => hint_prod a b j₁ j₂)]
    have hab_bound : ∀ a b : Fin d,
        ∫ ω, (∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω) ∂(P k) ≤
          96 * (M k : ℝ) := by
      intro a b
      rw [integral_finsetSum _ (fun j₁ _ =>
        integrable_finsetSum _ fun j₂ _ => hint_prod a b j₁ j₂)]
      have hj1 : ∀ j₁ : Fin (M k),
          ∫ ω, (∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω) ∂(P k) ≤ 96 := by
        intro j₁
        rw [integral_finsetSum _ (fun j₂ _ => hint_prod a b j₁ j₂)]
        rw [sum_eq_single j₁]
        · rw [P, integral_eval_pi j₁
            (g := fun x : Space k => (x a * x b - (if a = b then 1 else 0)) *
              (x a * x b - (if a = b then 1 else 0))) (by fun_prop)]
          simp_rw [← sq]
          exact nu_integral_coord_sq_mul_sq k a b
        · intro j₂ _ hne
          have hpi := iIndepFun_pi (μ := fun _ : Fin (M k) => nu k)
            (X := fun _ (x : Space k) => x a * x b - (if a = b then 1 else 0))
            (fun _ => by fun_prop)
          have hind := hpi.indepFun hne.symm
          have hmeasZ : ∀ j : Fin (M k),
              AEStronglyMeasurable (fun ω : Fin (M k) → Space k =>
                ω j a * ω j b - (if a = b then 1 else 0)) (P k) := fun j =>
            ((((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) a).comp (continuous_apply j)).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) b).comp (continuous_apply j))).sub
              continuous_const).aestronglyMeasurable
          change ∫ ω, (ω j₁ a * ω j₁ b - (if a = b then 1 else 0)) *
            (ω j₂ a * ω j₂ b - (if a = b then 1 else 0)) ∂(Measure.pi fun _ : Fin (M k) => nu k) = 0
          rw [hind.integral_fun_mul_eq_mul_integral (hmeasZ j₁) (hmeasZ j₂)]
          have hzero : ∫ ω, (ω j₁ a * ω j₁ b - (if a = b then 1 else 0)) ∂(Measure.pi fun _ : Fin (M k) => nu k) = 0 := by
            rw [integral_eval_pi j₁
              (g := fun x : Space k => x a * x b - (if a = b then 1 else 0)) (by fun_prop)]
            have hintab : Integrable (fun x : Space k => x a * x b) (nu k) := by
              have hmem : ∀ l : Fin d, MemLp (fun x : Space k => x l) 2 (nu k) := by
                intro l
                have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
                rw [← nu_coord_law k l, memLp_map_measure_iff (by fun_prop) (by fun_prop)] at h
                simpa [Function.comp_def] using h
              exact (hmem a).integrable_mul (hmem b)
            rw [integral_sub hintab (integrable_const _), integral_const]
            simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
            change coordProduct (nu k) a b - (if a = b then 1 else 0) = 0
            rw [nu_coordProduct, sub_self]
          rw [hzero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      calc ∑ j₁ : Fin (M k), ∫ ω, (∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω) ∂(P k)
          ≤ ∑ _ : Fin (M k), (96 : ℝ) := sum_le_sum fun j₁ _ => hj1 j₁
        _ = 96 * (M k : ℝ) := by simp [mul_comm]
    have hsum_le : ∑ a : Fin d, ∫ ω, (∑ b : Fin d, ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k),
        Z a b j₁ ω * Z a b j₂ ω) ∂(P k) ≤ (d : ℝ) ^ 2 * (96 * (M k : ℝ)) := by
      have ha_le : ∀ a : Fin d,
          ∫ ω, (∑ b : Fin d, ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω) ∂(P k) ≤
            (d : ℝ) * (96 * (M k : ℝ)) := by
        intro a
        rw [integral_finsetSum _ (fun b _ =>
          integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun j₂ _ => hint_prod a b j₁ j₂)]
        calc ∑ b : Fin d, ∫ ω, (∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k), Z a b j₁ ω * Z a b j₂ ω) ∂(P k)
            ≤ ∑ _ : Fin d, (96 * (M k : ℝ)) := sum_le_sum fun b _ => hab_bound a b
          _ = (d : ℝ) * (96 * (M k : ℝ)) := by simp
      calc ∑ a : Fin d, ∫ ω, (∑ b : Fin d, ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k),
            Z a b j₁ ω * Z a b j₂ ω) ∂(P k)
          ≤ ∑ _ : Fin d, ((d : ℝ) * (96 * (M k : ℝ))) := sum_le_sum fun a _ => ha_le a
        _ = (d : ℝ) ^ 2 * (96 * (M k : ℝ)) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc ((M k : ℝ) ^ 2)⁻¹ * ∑ a : Fin d, ∫ ω, (∑ b : Fin d, ∑ j₁ : Fin (M k), ∑ j₂ : Fin (M k),
          Z a b j₁ ω * Z a b j₂ ω) ∂(P k)
        ≤ ((M k : ℝ) ^ 2)⁻¹ * ((d : ℝ) ^ 2 * (96 * (M k : ℝ))) := by gcongr
      _ = 96 * (d : ℝ) ^ 2 / (M k : ℝ) := by field_simp
  have hF_nonneg : ∀ ω, 0 ≤ F ω := fun ω =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ hF_nonneg) hint_F ((eps k / 2) ^ 2)
  have hsub : badCov k ⊆ {ω | (eps k / 2) ^ 2 ≤ F ω} :=
    fun ω hω => le_of_lt (show (eps k / 2) ^ 2 < F ω from hω)
  have hmeas : (P k (badCov k)).toReal ≤ (P k {ω | (eps k / 2) ^ 2 ≤ F ω}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hbound : (eps k / 2) ^ 2 * (P k {ω | (eps k / 2) ^ 2 ≤ F ω}).toReal ≤
      96 * (d : ℝ) ^ 2 / (M k : ℝ) := by
    have hm' : (eps k / 2) ^ 2 * (P k {ω | (eps k / 2) ^ 2 ≤ F ω}).toReal ≤ ∫ ω, F ω ∂(P k) := by
      simpa [Measure.real] using hmarkov
    exact hm'.trans hF_int
  have heps_gt : 0 < eps k := eps_pos k
  have hle : (P k (badCov k)).toReal ≤ 384 * (d : ℝ) ^ 2 / ((M k : ℝ) * (eps k) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (eps k / 2) ^ 2 * (P k (badCov k)).toReal ≤ 96 * (d : ℝ) ^ 2 / (M k : ℝ) := by
      calc (eps k / 2) ^ 2 * (P k (badCov k)).toReal
          ≤ (eps k / 2) ^ 2 * (P k {ω | (eps k / 2) ^ 2 ≤ F ω}).toReal := by gcongr
        _ ≤ 96 * (d : ℝ) ^ 2 / (M k : ℝ) := hbound
    have h2 : (M k : ℝ) * ((eps k / 2) ^ 2 * (P k (badCov k)).toReal) ≤ 96 * (d : ℝ) ^ 2 := by
      calc (M k : ℝ) * ((eps k / 2) ^ 2 * (P k (badCov k)).toReal)
          ≤ (M k : ℝ) * (96 * (d : ℝ) ^ 2 / (M k : ℝ)) := by gcongr
        _ = 96 * (d : ℝ) ^ 2 := by field_simp
    linarith
  refine lt_of_le_of_lt hle ?_
  have hcov := nat_bound_cov_lt_pow hd
  have hMeps := effective_sample_size hd
  rw [hMeps, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hnat : 8 * 384 * d ^ 2 < 2 ^ (d - 2 * q k) := by
    have hle3 : 8 * 384 * d ^ 2 ≤ 3200 * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) (by norm_num)
    exact lt_of_le_of_lt hle3 hcov
  have hreal : (8 * 384 * (d : ℝ) ^ 2) < ((2 ^ (d - 2 * q k) : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

lemma hoeffding_halfspace (k : ℕ) (c : Space k) (t : ℝ) :
    (P k {ω | eps k < |(empMeasure ω (halfspace c t)).toReal -
      (nu k (halfspace c t)).toReal|}).toReal ≤
      2 * exp (-2 * (M k : ℝ) * (eps k) ^ 2) := by
  set H := halfspace c t
  have hH : MeasurableSet H := measurableSet_halfspace c t
  set p := (nu k H).toReal
  let f : Space k → ℝ := H.indicator (1 : Space k → ℝ)
  have hf_meas : Measurable f := measurable_const.indicator hH
  have hf_int : ∫ x, f x ∂(nu k) = p := by
    simp [f, p, integral_indicator hH, Measure.real]
  let X : Fin (M k) → (Fin (M k) → Space k) → ℝ := fun j ω => f (ω j) - p
  have hX_indep : iIndepFun X (P k) :=
    iIndepFun_pi (μ := fun _ : Fin (M k) => nu k)
      (X := fun _ x => f x - p) (fun _ => (hf_meas.sub measurable_const).aemeasurable)
  have hX_subG : ∀ j ∈ (Finset.univ : Finset (Fin (M k))),
      HasSubgaussianMGF (X j) ((1 / 2 : ℝ≥0) ^ 2) (P k) := by
    intro j _
    have hmean : (P k)[fun ω => f (ω j)] = p := by
      rw [P, integral_eval_pi j hf_meas.aestronglyMeasurable, hf_int]
    have hmem : ∀ᵐ ω ∂(P k), f (ω j) ∈ Icc (0 : ℝ) 1 := ae_of_all _ fun ω => by
      by_cases h : ω j ∈ H <;> simp [f, h]
    have hsub := hasSubgaussianMGF_of_mem_Icc
      (μ := P k) (X := fun ω => f (ω j)) (a := 0) (b := 1)
      (hf_meas.comp (measurable_pi_apply j)).aemeasurable hmem
    simpa [X, hmean] using hsub
  have hsum_eq : ∀ ω, (empMeasure ω H).toReal - p =
      (M k : ℝ)⁻¹ * ∑ j : Fin (M k), X j ω := by
    intro ω
    rw [empMeasure_apply_toReal ω hH]
    simp only [X, f, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hM : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_ne_zero k)
    field_simp
  have hpos_tail : (P k {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), X j ω}).toReal ≤
      exp (-2 * (M k : ℝ) * (eps k) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep hX_subG
      (ε := (M k : ℝ) * eps k) (mul_nonneg (Nat.cast_nonneg _) (eps_pos k).le)
    have hcoeff : -((M k : ℝ) * eps k) ^ 2 /
        (2 * ((∑ _ : Fin (M k), ((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
        -2 * (M k : ℝ) * (eps k) ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      have hM : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_ne_zero k)
      field_simp
    rw [Measure.real, hcoeff] at h
    exact h
  have hneg_indep : iIndepFun (fun j => -X j) (P k) :=
    iIndepFun_pi (μ := fun _ : Fin (M k) => nu k)
      (X := fun _ x => -(f x - p)) (fun _ => ((hf_meas.sub measurable_const).neg).aemeasurable)
  have hneg_subG : ∀ j ∈ (Finset.univ : Finset (Fin (M k))),
      HasSubgaussianMGF (-X j) ((1 / 2 : ℝ≥0) ^ 2) (P k) :=
    fun j hj => (hX_subG j hj).neg
  have hneg_tail : (P k {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), (-X j) ω}).toReal ≤
      exp (-2 * (M k : ℝ) * (eps k) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hneg_indep hneg_subG
      (ε := (M k : ℝ) * eps k) (mul_nonneg (Nat.cast_nonneg _) (eps_pos k).le)
    have hcoeff : -((M k : ℝ) * eps k) ^ 2 /
        (2 * ((∑ _ : Fin (M k), ((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
        -2 * (M k : ℝ) * (eps k) ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      have hM : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_ne_zero k)
      field_simp
    rw [Measure.real, hcoeff] at h
    exact h
  have hsub : {ω | eps k < |(empMeasure ω H).toReal - p|} ⊆
      {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), X j ω} ∪
      {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), (-X j) ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    rw [hsum_eq ω] at hω
    have hMpos : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
    have hmul : (M k : ℝ) * eps k < |∑ j : Fin (M k), X j ω| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hMpos)] at hω
      calc (M k : ℝ) * eps k < (M k : ℝ) * ((M k : ℝ)⁻¹ * |∑ j : Fin (M k), X j ω|) := by gcongr
        _ = |∑ j : Fin (M k), X j ω| := by field_simp
    rcases le_or_gt 0 (∑ j : Fin (M k), X j ω) with h0 | h0
    · left
      rw [abs_of_nonneg h0] at hmul
      linarith
    · right
      rw [abs_of_neg h0] at hmul
      simp only [Pi.neg_apply, sum_neg_distrib]
      linarith
  have h1 : (P k {ω | eps k < |(empMeasure ω H).toReal - p|}).toReal ≤
      (P k ({ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), X j ω} ∪
        {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), (-X j) ω})).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have h2 : (P k ({ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), X j ω} ∪
        {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), (-X j) ω})).toReal ≤
      (P k {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), X j ω}).toReal +
      (P k {ω | (M k : ℝ) * eps k ≤ ∑ j : Fin (M k), (-X j) ω}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_union_le _ _)
  linarith

lemma prob_badNet_lt {k : ℕ} (hk : K0 ≤ k) :
    (P k (badNet k)).toReal < 1 / 8 := by
  set d := k + 1
  have hd : 65 ≤ d := by unfold K0 at hk; omega
  have hsub : badNet k ⊆
      ⋃ ic : Fin d → Fin (2 * gridG k + 1), ⋃ it : Fin (2 * gridL k + 1),
        {ω | eps k < |(empMeasure ω (halfspace (gridVec k ic) (gridThr k it))).toReal -
          (nu k (halfspace (gridVec k ic) (gridThr k it))).toReal|} := by
    intro ω ⟨ic, it, h⟩
    exact mem_iUnion.mpr ⟨ic, mem_iUnion.mpr ⟨it, h⟩⟩
  have hsum : (P k (badNet k)).toReal ≤
      (((2 * gridG k + 1) ^ d * (2 * gridL k + 1) : ℕ) : ℝ) *
        (2 * exp (-2 * (M k : ℝ) * (eps k) ^ 2)) := by
    simpa using prob_union_bound (P k) hsub
      (fun ic it => hoeffding_halfspace k (gridVec k ic) (gridThr k it))
  refine lt_of_le_of_lt hsum ?_
  have hMeps := effective_sample_size hd
  rw [show -2 * (M k : ℝ) * (eps k) ^ 2 = -(2 * ((M k : ℝ) * (eps k) ^ 2)) by ring, hMeps,
    exp_neg]
  have hnet := nat_bound_net_lt_exp hd
  have hcard : 16 * (32 * d ^ 2 * 2 ^ d.sqrt + 1) ^ d * (24 * d * 2 ^ d.sqrt + 1) =
      16 * (2 * gridG k + 1) ^ d * (2 * gridL k + 1) := by
    unfold gridG gridL q
    change 16 * (32 * d ^ 2 * 2 ^ d.sqrt + 1) ^ d * (24 * d * 2 ^ d.sqrt + 1) =
      16 * (2 * (16 * d ^ 2 * 2 ^ d.sqrt) + 1) ^ d * (2 * (12 * d * 2 ^ d.sqrt) + 1)
    ring
  rw [hcard] at hnet
  have hpos : 0 < exp (2 * ((2 ^ (d - 2 * q k) : ℕ) : ℝ)) := exp_pos _
  have hcast : ((16 * (2 * gridG k + 1) ^ d * (2 * gridL k + 1) : ℕ) : ℝ) =
      16 * (((2 * gridG k + 1) ^ d * (2 * gridL k + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast] at hnet
  change 16 * (((2 * gridG k + 1) ^ d * (2 * gridL k + 1) : ℕ) : ℝ) <
    exp (2 * ((2 ^ (d - 2 * q k) : ℕ) : ℝ)) at hnet
  rw [show (((2 * gridG k + 1) ^ d * (2 * gridL k + 1) : ℕ) : ℝ) *
      (2 * (exp (2 * ((2 ^ (d - 2 * q k) : ℕ) : ℝ)))⁻¹) =
    (16 * (((2 * gridG k + 1) ^ d * (2 * gridL k + 1) : ℕ) : ℝ)) /
      (8 * exp (2 * ((2 ^ (d - 2 * q k) : ℕ) : ℝ))) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

def GoodSample {k : ℕ} (ω : Fin (M k) → Space k) : Prop :=
  (∀ j : Fin (M k), ‖ω j‖ ≤ 10 * ((k + 1 : ℕ) : ℝ)) ∧
  ‖empMean ω‖ ≤ eps k ∧
  ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
    (empSecond ω a b - (if a = b then 1 else 0)) ^ 2 ≤ (eps k / 2) ^ 2 ∧
  ∀ (ic : Fin (k + 1) → Fin (2 * gridG k + 1)) (it : Fin (2 * gridL k + 1)),
    |(empMeasure ω (halfspace (gridVec k ic) (gridThr k it))).toReal -
      (nu k (halfspace (gridVec k ic) (gridThr k it))).toReal| ≤ eps k

lemma exists_goodSample {k : ℕ} (hk : K0 ≤ k) : ∃ ω : Fin (M k) → Space k, GoodSample ω := by
  let bad := badNorm k ∪ badMean k ∪ badCov k ∪ badNet k
  have hbad_lt : (P k bad).toReal < 1 := by
    have h1 : P k bad ≤ P k (badNorm k) + P k (badMean k) + P k (badCov k) + P k (badNet k) := by
      have ha : P k (badNorm k ∪ badMean k ∪ badCov k ∪ badNet k) ≤
          P k (badNorm k ∪ badMean k ∪ badCov k) + P k (badNet k) := measure_union_le _ _
      have hb : P k (badNorm k ∪ badMean k ∪ badCov k) ≤
          P k (badNorm k ∪ badMean k) + P k (badCov k) := measure_union_le _ _
      have hc : P k (badNorm k ∪ badMean k) ≤ P k (badNorm k) + P k (badMean k) := measure_union_le _ _
      calc P k bad ≤ P k (badNorm k ∪ badMean k ∪ badCov k) + P k (badNet k) := ha
        _ ≤ (P k (badNorm k ∪ badMean k) + P k (badCov k)) + P k (badNet k) := by gcongr
        _ ≤ (P k (badNorm k) + P k (badMean k) + P k (badCov k)) + P k (badNet k) := by gcongr
    have hne : P k (badNorm k) + P k (badMean k) + P k (badCov k) + P k (badNet k) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩, measure_ne_top _ _⟩
    have h2 : (P k bad).toReal ≤
        (P k (badNorm k)).toReal + (P k (badMean k)).toReal +
        (P k (badCov k)).toReal + (P k (badNet k)).toReal := by
      calc (P k bad).toReal
          ≤ (P k (badNorm k) + P k (badMean k) + P k (badCov k) + P k (badNet k)).toReal :=
            ENNReal.toReal_mono hne h1
        _ = (P k (badNorm k)).toReal + (P k (badMean k)).toReal +
            (P k (badCov k)).toReal + (P k (badNet k)).toReal := by
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
                ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩) (measure_ne_top _ _),
              ENNReal.toReal_add (ENNReal.add_ne_top.mpr
                ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
              ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith [prob_badNorm_lt hk, prob_badMean_lt hk, prob_badCov_lt hk, prob_badNet_lt hk]
  have hne_univ : bad ≠ Set.univ := by
    intro h
    rw [h, measure_univ, ENNReal.toReal_one] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨ω, hω⟩ := nonempty_compl.mpr hne_univ
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · intro j
    by_contra hlt
    exact hω (Or.inl (Or.inl (Or.inl ⟨j, lt_of_not_ge hlt⟩)))
  · by_contra hlt
    exact hω (Or.inl (Or.inl (Or.inr (lt_of_not_ge hlt))))
  · by_contra hlt
    exact hω (Or.inl (Or.inr (lt_of_not_ge hlt)))
  · intro ic it
    by_contra hlt
    exact hω (Or.inr ⟨ic, it, lt_of_not_ge hlt⟩)

/-! ### Section 4: Affine whitening and construction of `mu k` -/

def empCov {k : ℕ} (ω : Fin (M k) → Space k) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun a b => ((M k : ℝ)⁻¹) * ∑ j : Fin (M k), (ω j a - empMean ω a) * (ω j b - empMean ω b)

lemma empCov_eq_sub {k : ℕ} (ω : Fin (M k) → Space k) (a b : Fin (k + 1)) :
    empCov ω a b = empSecond ω a b - empMean ω a * empMean ω b := by
  have hM : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_ne_zero k)
  have hma : ∑ j : Fin (M k), ω j a = (M k : ℝ) * empMean ω a := by
    have : empMean ω a = (M k : ℝ)⁻¹ * ∑ j : Fin (M k), ω j a := by
      simp [empMean]
    rw [this]; field_simp
  have hmb : ∑ j : Fin (M k), ω j b = (M k : ℝ) * empMean ω b := by
    have : empMean ω b = (M k : ℝ)⁻¹ * ∑ j : Fin (M k), ω j b := by
      simp [empMean]
    rw [this]; field_simp
  unfold empCov empSecond
  simp only [Matrix.of_apply]
  have hexpand : ∑ j : Fin (M k), (ω j a - empMean ω a) * (ω j b - empMean ω b) =
      (∑ j : Fin (M k), ω j a * ω j b) -
      (∑ j : Fin (M k), ω j a) * empMean ω b -
      empMean ω a * (∑ j : Fin (M k), ω j b) +
      (M k : ℝ) * (empMean ω a * empMean ω b) := by
    have h1 : ∀ j : Fin (M k), (ω j a - empMean ω a) * (ω j b - empMean ω b) =
        ω j a * ω j b - ω j a * empMean ω b - empMean ω a * ω j b +
        empMean ω a * empMean ω b := fun j => by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexpand, hma, hmb]
  field_simp
  ring

lemma empCov_isHermitian {k : ℕ} (ω : Fin (M k) → Space k) : (empCov ω).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, empCov, Matrix.of_apply]
  congr 1
  apply sum_congr rfl
  intro j _; ring

lemma empCov_frob_le {k : ℕ} (hk : K0 ≤ k) {ω : Fin (M k) → Space k} (hω : GoodSample ω) :
    ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
      (empCov ω a b - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) a b) ^ 2 ≤ (eps k) ^ 2 := by
  have heps : eps k ≤ 1 / 4 := eps_le_quarter hk
  have hmean2 : ∑ a : Fin (k + 1), (empMean ω a) ^ 2 ≤ (eps k) ^ 2 := by
    have h := hω.2.1
    have hsq : ‖empMean ω‖ ^ 2 ≤ (eps k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [norm_eq_abs, sq_abs] using hsq
  have hm4 : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (empMean ω a * empMean ω b) ^ 2 ≤ (eps k) ^ 4 := by
    have hprod : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (empMean ω a * empMean ω b) ^ 2 =
        (∑ a : Fin (k + 1), (empMean ω a) ^ 2) ^ 2 := by
      simp_rw [mul_pow, ← mul_sum, ← sum_mul, sq]
    rw [hprod]
    calc (∑ a : Fin (k + 1), (empMean ω a) ^ 2) ^ 2
        ≤ ((eps k) ^ 2) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hmean2 2
      _ = (eps k) ^ 4 := by ring
  have hpoint : ∀ a b : Fin (k + 1),
      (empCov ω a b - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) a b) ^ 2 ≤
      2 * (empSecond ω a b - (if a = b then 1 else 0)) ^ 2 +
      2 * (empMean ω a * empMean ω b) ^ 2 := by
    intro a b
    rw [empCov_eq_sub, Matrix.one_apply]
    nlinarith [sq_nonneg ((empSecond ω a b - (if a = b then 1 else 0)) + empMean ω a * empMean ω b)]
  calc ∑ a, ∑ b, (empCov ω a b - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) a b) ^ 2
      ≤ ∑ a, ∑ b, (2 * (empSecond ω a b - (if a = b then 1 else 0)) ^ 2 +
          2 * (empMean ω a * empMean ω b) ^ 2) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => hpoint a b
    _ = 2 * (∑ a, ∑ b, (empSecond ω a b - (if a = b then 1 else 0)) ^ 2) +
        2 * (∑ a, ∑ b, (empMean ω a * empMean ω b) ^ 2) := by
        simp_rw [sum_add_distrib, ← mul_sum]
    _ ≤ 2 * (eps k / 2) ^ 2 + 2 * (eps k) ^ 4 := by
        linarith [hω.2.2.1, hm4]
    _ ≤ (eps k) ^ 2 := by
        have hpos := eps_pos k
        have hsq_le : (eps k) ^ 2 ≤ 1 / 16 := by nlinarith
        have h4 : (eps k) ^ 4 ≤ (eps k) ^ 2 / 4 := by
          have : (eps k) ^ 4 = (eps k) ^ 2 * (eps k) ^ 2 := by ring
          nlinarith [sq_nonneg (eps k)]
        linarith

lemma empCov_eig_bound {k : ℕ} (hk : K0 ≤ k) {ω : Fin (M k) → Space k} (hω : GoodSample ω)
    (i : Fin (k + 1)) :
    |(empCov_isHermitian ω).eigenvalues i - 1| ≤ eps k := by
  let hSig := empCov_isHermitian ω
  let v := hSig.eigenvectorBasis i
  have hv_norm : ∑ a : Fin (k + 1), (v a) ^ 2 = 1 := by
    have h1 : ‖v‖ = 1 := hSig.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖v‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [norm_eq_abs, sq_abs] using h2
  have heig : hSig.eigenvalues i - 1 =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
        (empCov ω a b - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) a b) * (v a * v b) := by
    have h1 : hSig.eigenvalues i = dotProduct (⇑v) (empCov ω *ᵥ ⇑v) := by
      simpa using hSig.eigenvalues_eq i
    have h2 : (1 : ℝ) = dotProduct (⇑v) ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ ⇑v) := by
      simp only [Matrix.one_mulVec, dotProduct]
      simpa [sq] using hv_norm.symm
    rw [h1, h2]
    simp only [dotProduct, Matrix.mulVec, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  have hcs : (hSig.eigenvalues i - 1) ^ 2 ≤ (eps k) ^ 2 := by
    rw [heig]
    have h := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1)))
      (fun p => empCov ω p.1 p.2 - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) p.1 p.2)
      (fun p => v p.1 * v p.2)
    simp only [Fintype.sum_prod_type] at h
    have hv4 : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (v a * v b) ^ 2 = 1 := by
      simp_rw [mul_pow, ← mul_sum, ← sum_mul, hv_norm, mul_one]
    rw [hv4, mul_one] at h
    exact h.trans (empCov_frob_le hk hω)
  have heps_pos : 0 ≤ eps k := (eps_pos k).le
  rw [abs_le]
  constructor <;> nlinarith

def whitenMatrix {k : ℕ} (ω : Fin (M k) → Space k) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let hSig := empCov_isHermitian ω
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := hSig.eigenvectorUnitary
  U * Matrix.diagonal (fun i => (sqrt (hSig.eigenvalues i))⁻¹) * Uᵀ

lemma whitenMatrix_transpose {k : ℕ} (ω : Fin (M k) → Space k) :
    (whitenMatrix ω)ᵀ = whitenMatrix ω := by
  unfold whitenMatrix
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma whitenMatrix_mul_empCov_mul {k : ℕ} (hk : K0 ≤ k) {ω : Fin (M k) → Space k}
    (hω : GoodSample ω) :
    whitenMatrix ω * empCov ω * whitenMatrix ω = 1 := by
  let hSig := empCov_isHermitian ω
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := hSig.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hSig.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hSig.eigenvectorUnitary
  have hspec : empCov ω = U * Matrix.diagonal hSig.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hSig.spectral_theorem
  have hdiag : Matrix.diagonal (fun i => (sqrt (hSig.eigenvalues i))⁻¹) *
      Matrix.diagonal hSig.eigenvalues *
      Matrix.diagonal (fun i => (sqrt (hSig.eigenvalues i))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    have hpos : 0 < hSig.eigenvalues i := by
      have hb := empCov_eig_bound hk hω i
      have he := eps_le_quarter hk
      rw [abs_le] at hb
      linarith
    have hsq : sqrt (hSig.eigenvalues i) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    calc (sqrt (hSig.eigenvalues i))⁻¹ * hSig.eigenvalues i * (sqrt (hSig.eigenvalues i))⁻¹
        = hSig.eigenvalues i / (sqrt (hSig.eigenvalues i)) ^ 2 := by ring
      _ = hSig.eigenvalues i / hSig.eigenvalues i := by rw [sq_sqrt hpos.le]
      _ = 1 := div_self hpos.ne'
  let D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.diagonal (fun i => (sqrt (hSig.eigenvalues i))⁻¹)
  let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.diagonal hSig.eigenvalues
  have hrep : (U * D * Uᵀ) * empCov ω * (U * D * Uᵀ) = (U * D * Uᵀ) * (U * E * Uᵀ) * (U * D * Uᵀ) :=
    congrArg (fun X => (U * D * Uᵀ) * X * (U * D * Uᵀ)) hspec
  change (U * D * Uᵀ) * empCov ω * (U * D * Uᵀ) = 1
  rw [hrep]
  calc U * D * Uᵀ * (U * E * Uᵀ) * (U * D * Uᵀ)
      = U * D * (Uᵀ * U) * E * (Uᵀ * U) * D * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * (D * E * D) * Uᵀ := by rw [hUtU]; simp [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := hUUt

lemma whitenMatrix_norm_bound {k : ℕ} (hk : K0 ≤ k) {ω : Fin (M k) → Space k}
    (hω : GoodSample ω) (c : Space k) :
    (1 - 2 * eps k) * ‖c‖ ≤ ‖toLp 2 (whitenMatrix ω *ᵥ ofLp c)‖ ∧
    ‖toLp 2 (whitenMatrix ω *ᵥ ofLp c)‖ ≤ (1 + 2 * eps k) * ‖c‖ := by
  let hSig := empCov_isHermitian ω
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := hSig.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hSig.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hSig.eigenvectorUnitary
  let w : Fin (k + 1) → ℝ := Uᵀ *ᵥ ofLp c
  have hw_sq : ∑ i : Fin (k + 1), (w i) ^ 2 = ‖c‖ ^ 2 := by
    have hdot : dotProduct w w = dotProduct (ofLp c) (ofLp c) := by
      calc dotProduct (Uᵀ *ᵥ ofLp c) (Uᵀ *ᵥ ofLp c)
          = dotProduct ((Uᵀ *ᵥ ofLp c) ᵥ* Uᵀ) (ofLp c) := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (U *ᵥ (Uᵀ *ᵥ ofLp c)) (ofLp c) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct ((U * Uᵀ) *ᵥ ofLp c) (ofLp c) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct (ofLp c) (ofLp c) := by rw [hUUt, Matrix.one_mulVec]
    rw [EuclideanSpace.norm_sq_eq]
    simpa [dotProduct, sq, norm_eq_abs, sq_abs] using hdot
  let z : Fin (k + 1) → ℝ := Matrix.diagonal (fun i => (sqrt (hSig.eigenvalues i))⁻¹) *ᵥ w
  have hAc_sq : ‖toLp 2 (whitenMatrix ω *ᵥ ofLp c)‖ ^ 2 =
      ∑ i : Fin (k + 1), (hSig.eigenvalues i)⁻¹ * (w i) ^ 2 := by
    have hAc_eq : whitenMatrix ω *ᵥ ofLp c = U *ᵥ z := by
      simp only [whitenMatrix, z, w, U, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hdot : dotProduct (U *ᵥ z) (U *ᵥ z) = dotProduct z z := by
      calc dotProduct (U *ᵥ z) (U *ᵥ z)
          = dotProduct ((U *ᵥ z) ᵥ* U) z := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (Uᵀ *ᵥ (U *ᵥ z)) z := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct ((Uᵀ * U) *ᵥ z) z := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct z z := by rw [hUtU, Matrix.one_mulVec]
    rw [hAc_eq, EuclideanSpace.norm_sq_eq]
    have hnormz : ∑ i : Fin (k + 1), ‖(toLp 2 (U *ᵥ z)) i‖ ^ 2 = dotProduct z z := by
      rw [← hdot]
      simp [dotProduct, sq, norm_eq_abs]
    rw [hnormz]
    simp only [dotProduct, z, Matrix.mulVec_diagonal]
    apply sum_congr rfl
    intro i _
    have hpos : 0 < hSig.eigenvalues i := by
      have hb := empCov_eig_bound hk hω i
      have he := eps_le_quarter hk
      rw [abs_le] at hb
      linarith
    calc (sqrt (hSig.eigenvalues i))⁻¹ * w i * ((sqrt (hSig.eigenvalues i))⁻¹ * w i)
        = ((sqrt (hSig.eigenvalues i)) ^ 2)⁻¹ * (w i) ^ 2 := by ring
      _ = (hSig.eigenvalues i)⁻¹ * (w i) ^ 2 := by rw [sq_sqrt hpos.le]
  have he := eps_le_quarter hk
  have hepos := eps_pos k
  have hlo : (1 - 2 * eps k) ^ 2 * ‖c‖ ^ 2 ≤ ‖toLp 2 (whitenMatrix ω *ᵥ ofLp c)‖ ^ 2 := by
    rw [hAc_sq, ← hw_sq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hb := empCov_eig_bound hk hω i
    rw [abs_le] at hb
    have hlam_pos : 0 < hSig.eigenvalues i := by linarith
    have h1 : (1 - 2 * eps k) ^ 2 ≤ (hSig.eigenvalues i)⁻¹ := by
      rw [← one_div, le_div_iff₀ hlam_pos]
      have hmul : (1 - 2 * eps k) ^ 2 * (1 + eps k) ≤ 1 := by nlinarith [sq_nonneg (eps k)]
      have hle : (1 - 2 * eps k) ^ 2 * hSig.eigenvalues i ≤ (1 - 2 * eps k) ^ 2 * (1 + eps k) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      linarith
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hhi : ‖toLp 2 (whitenMatrix ω *ᵥ ofLp c)‖ ^ 2 ≤ (1 + 2 * eps k) ^ 2 * ‖c‖ ^ 2 := by
    rw [hAc_sq, ← hw_sq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hb := empCov_eig_bound hk hω i
    rw [abs_le] at hb
    have hlam_pos : 0 < hSig.eigenvalues i := by linarith
    have h1 : (hSig.eigenvalues i)⁻¹ ≤ (1 + 2 * eps k) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hlam_pos]
      have hmul : 1 ≤ (1 - eps k) * (1 + 2 * eps k) ^ 2 := by nlinarith [sq_nonneg (eps k)]
      have hle : (1 - eps k) * (1 + 2 * eps k) ^ 2 ≤ hSig.eigenvalues i * (1 + 2 * eps k) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hcn := norm_nonneg c
  have hAcn := norm_nonneg (toLp 2 (whitenMatrix ω *ᵥ ofLp c))
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * eps k) hcn]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 * eps k) hcn]

def chosenSample (k : ℕ) (hk : K0 ≤ k) : Fin (M k) → Space k :=
  Classical.choose (exists_goodSample hk)

lemma chosenSample_good (k : ℕ) (hk : K0 ≤ k) : GoodSample (chosenSample k hk) :=
  Classical.choose_spec (exists_goodSample hk)

def whitenedPoints (k : ℕ) (hk : K0 ≤ k) : Fin (M k) → Space k :=
  fun j => toLp 2 (whitenMatrix (chosenSample k hk) *ᵥ ofLp (chosenSample k hk j - empMean (chosenSample k hk)))

def mu (k : ℕ) : Measure (Space k) :=
  if hk : K0 ≤ k then empMeasure (whitenedPoints k hk) else nu k

instance instIsProbabilityMeasure_mu (k : ℕ) : IsProbabilityMeasure (mu k) := by
  unfold mu
  split_ifs with hk
  · exact instIsProbabilityMeasure_empMeasure _
  · exact instIsProbabilityMeasure_nu k

lemma mu_integral_coord (k : ℕ) (i : Fin (k + 1)) :
    ∫ x : Space k, x i ∂(mu k) = 0 := by
  unfold mu
  split_ifs with hk
  · rw [integral_empMeasure]
    set ω := chosenSample k hk
    set A := whitenMatrix ω
    have hzero : ∀ l : Fin (k + 1), ∑ j : Fin (M k), (ω j l - empMean ω l) = 0 := by
      intro l
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, empMean, PiLp.smul_apply, smul_eq_mul]
      have hsum : (∑ j : Fin (M k), ω j) l = ∑ j : Fin (M k), ω j l := by simp
      rw [hsum]
      have hM : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_ne_zero k)
      field_simp
      ring
    have hsum_eq : ∑ j : Fin (M k), whitenedPoints k hk j i = 0 := by
      simp only [whitenedPoints, ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.sub_apply]
      rw [sum_comm]
      apply sum_eq_zero
      intro l _
      rw [← mul_sum, hzero l, mul_zero]
    rw [hsum_eq, mul_zero]
  · exact nu_integral_coord k i

lemma mu_coordProduct (k : ℕ) (a b : Fin (k + 1)) :
    coordProduct (mu k) a b = if a = b then 1 else 0 := by
  by_cases hk : K0 ≤ k
  · unfold mu coordProduct
    rw [dif_pos hk, integral_empMeasure]
    set ω := chosenSample k hk
    set A := whitenMatrix ω
    have hmul : (M k : ℝ)⁻¹ * ∑ j : Fin (M k), whitenedPoints k hk j a * whitenedPoints k hk j b =
        (A * empCov ω * Aᵀ) a b := by
      simp only [whitenedPoints, ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.sub_apply,
        Matrix.mul_apply, Matrix.transpose_apply, empCov, Matrix.of_apply]
      have h1 : ∀ j : Fin (M k),
          (∑ r : Fin (k + 1), A a r * (ω j r - empMean ω r)) *
          (∑ s : Fin (k + 1), A b s * (ω j s - empMean ω s)) =
          ∑ s : Fin (k + 1), ∑ r : Fin (k + 1),
            A a r * ((ω j r - empMean ω r) * (ω j s - empMean ω s)) * A b s := by
        intro j
        rw [sum_mul_sum, sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring
      change (M k : ℝ)⁻¹ * ∑ j : Fin (M k),
          (∑ r : Fin (k + 1), A a r * (ω j r - empMean ω r)) *
          (∑ s : Fin (k + 1), A b s * (ω j s - empMean ω s)) =
          ∑ s : Fin (k + 1),
            (∑ r : Fin (k + 1), A a r * ((M k : ℝ)⁻¹ * ∑ j : Fin (M k), (ω j r - empMean ω r) * (ω j s - empMean ω s))) *
            A b s
      calc (M k : ℝ)⁻¹ * ∑ j : Fin (M k),
            (∑ r : Fin (k + 1), A a r * (ω j r - empMean ω r)) *
            (∑ s : Fin (k + 1), A b s * (ω j s - empMean ω s))
          = (M k : ℝ)⁻¹ * ∑ j : Fin (M k), ∑ s : Fin (k + 1), ∑ r : Fin (k + 1),
              A a r * ((ω j r - empMean ω r) * (ω j s - empMean ω s)) * A b s := by
            congr 1; exact sum_congr rfl fun j _ => h1 j
        _ = ∑ s : Fin (k + 1), ∑ r : Fin (k + 1), ∑ j : Fin (M k),
              (M k : ℝ)⁻¹ * (A a r * ((ω j r - empMean ω r) * (ω j s - empMean ω s)) * A b s) := by
            simp_rw [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun s _ => sum_comm
        _ = ∑ s : Fin (k + 1),
              (∑ r : Fin (k + 1), A a r * ((M k : ℝ)⁻¹ * ∑ j : Fin (M k), (ω j r - empMean ω r) * (ω j s - empMean ω s))) *
              A b s := by
            refine sum_congr rfl fun s _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun r _ => ?_
            rw [mul_sum, mul_sum, sum_mul]
            refine sum_congr rfl fun j _ => by ring
    rw [hmul, whitenMatrix_transpose, whitenMatrix_mul_empCov_mul hk (chosenSample_good k hk),
      Matrix.one_apply]
  · unfold mu
    rw [dif_neg hk]
    exact nu_coordProduct k a b

lemma mu_matchingCovariance (k : ℕ) : MatchingCovariance (mu k) (nu k) := by
  refine ⟨fun i => ⟨?_, nu_integrable_coord_sq k i, mu_integral_coord k i, nu_integral_coord k i, ?_⟩,
    fun i j => by rw [mu_coordProduct, nu_coordProduct]⟩
  · unfold mu
    split_ifs with hk
    · exact integrable_empMeasure _ _
    · exact nu_integrable_coord_sq k i
  · simp [mu_coordProduct]

lemma mu_vanishingCorrelations : VanishingCorrelations mu := by
  intro ε hε
  refine Filter.Eventually.of_forall fun k i j hij => ?_
  rw [mu_coordProduct, if_neg hij, abs_zero]
  exact hε.le

/-! ### Section 5: Superpolynomial 1D projection bound -/

lemma exists_gridVec_approx {k : ℕ} (u : Space k) (hu : ‖u‖ = 1) :
    ∃ ic : Fin (k + 1) → Fin (2 * gridG k + 1),
      ‖u - gridVec k ic‖ ≤ sqrt ((k + 1 : ℕ) : ℝ) / (gridG k : ℝ) := by
  have hGpos : 0 < gridG k := by unfold gridG; positivity
  have hGposR : (0 : ℝ) < gridG k := Nat.cast_pos.mpr hGpos
  have hcoord : ∀ i : Fin (k + 1), ∃ idx : Fin (2 * gridG k + 1),
      |u i - (((idx : ℕ) : ℝ) - (gridG k : ℝ)) / (gridG k : ℝ)| ≤ (gridG k : ℝ)⁻¹ := by
    intro i
    have hui : |u i| ≤ 1 := by
      have := PiLp.norm_apply_le u i
      rw [hu, norm_eq_abs] at this
      exact this
    rw [abs_le] at hui
    set y : ℝ := (u i + 1) * (gridG k : ℝ)
    have hy0 : 0 ≤ y := by nlinarith
    have hy_le : y ≤ (2 * gridG k : ℕ) := by
      have : ((2 * gridG k : ℕ) : ℝ) = 2 * (gridG k : ℝ) := by push_cast; ring
      rw [this]
      nlinarith
    set m : ℕ := Nat.floor y
    have hm_le : m ≤ 2 * gridG k := Nat.floor_le_of_le hy_le
    refine ⟨⟨m, by omega⟩, ?_⟩
    have hm1 : (m : ℝ) ≤ y := Nat.floor_le hy0
    have hm2 : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
    have hdiff : u i - ((m : ℝ) - (gridG k : ℝ)) / (gridG k : ℝ) = (y - (m : ℝ)) / (gridG k : ℝ) := by
      field_simp [y]
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) hGposR.le), div_eq_mul_inv]
    calc (y - (m : ℝ)) * (gridG k : ℝ)⁻¹ ≤ 1 * (gridG k : ℝ)⁻¹ := by gcongr; linarith
      _ = (gridG k : ℝ)⁻¹ := one_mul _
  choose ic hic using hcoord
  refine ⟨ic, ?_⟩
  have hsq : ‖u - gridVec k ic‖ ^ 2 ≤ (sqrt ((k + 1 : ℕ) : ℝ) / (gridG k : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, div_pow, sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : Fin (k + 1), ‖(u - gridVec k ic) i‖ ^ 2
        = ∑ i : Fin (k + 1), |u i - (((ic i : ℕ) : ℝ) - (gridG k : ℝ)) / (gridG k : ℝ)| ^ 2 := by
          simp [gridVec, norm_eq_abs]
      _ ≤ ∑ _ : Fin (k + 1), ((gridG k : ℝ)⁻¹) ^ 2 :=
          sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hic i) 2
      _ = ((k + 1 : ℕ) : ℝ) / (gridG k : ℝ) ^ 2 := by
          simp [div_eq_mul_inv, inv_pow]
  have hrhs : 0 ≤ sqrt ((k + 1 : ℕ) : ℝ) / (gridG k : ℝ) := by positivity
  nlinarith [norm_nonneg (u - gridVec k ic)]

lemma exists_gridThr_approx {k : ℕ} (hk : K0 ≤ k) {s : ℝ}
    (hs : |s| ≤ 11 * ((k + 1 : ℕ) : ℝ)) :
    (∃ it : Fin (2 * gridL k + 1), s - 2 * eps k ≤ gridThr k it ∧ gridThr k it ≤ s - eps k) ∧
    (∃ it : Fin (2 * gridL k + 1), s + eps k ≤ gridThr k it ∧ gridThr k it ≤ s + 2 * eps k) := by
  have hepos : 0 < eps k := eps_pos k
  have heq : eps k ≤ 1 / 4 := eps_le_quarter hk
  have hd_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hcover : ∀ r : ℝ, |r| ≤ 12 * ((k + 1 : ℕ) : ℝ) - eps k →
      ∃ it : Fin (2 * gridL k + 1), r ≤ gridThr k it ∧ gridThr k it ≤ r + eps k := by
    intro r hr
    rw [abs_le] at hr
    set y : ℝ := (r + (gridL k : ℝ) * eps k) / eps k
    have hLeps : (gridL k : ℝ) * eps k = 12 * ((k + 1 : ℕ) : ℝ) := by
      unfold gridL eps
      push_cast
      have hne : ((2 ^ q k : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hy0 : 0 ≤ y := by
      apply div_nonneg _ hepos.le
      linarith
    have hy_le : y ≤ (2 * gridL k : ℕ) - 1 := by
      have hcast : ((2 * gridL k : ℕ) : ℝ) = 2 * (gridL k : ℝ) := by push_cast; ring
      rw [hcast, div_le_iff₀ hepos]
      linarith
    set m : ℕ := Nat.ceil y
    have hm_le : m ≤ 2 * gridL k := by
      have hy_le' : y ≤ (2 * gridL k : ℕ) := by linarith
      exact Nat.ceil_le.mpr hy_le'
    refine ⟨⟨m, by omega⟩, ?_, ?_⟩
    · have h1 : y ≤ (m : ℝ) := Nat.le_ceil y
      have h2 : r + (gridL k : ℝ) * eps k ≤ (m : ℝ) * eps k := (div_le_iff₀ hepos).mp h1
      simp only [gridThr]
      linarith
    · have h1 : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
      have h2 : ((m : ℝ) - 1) * eps k < r + (gridL k : ℝ) * eps k := by
        have : (m : ℝ) - 1 < y := by linarith
        exact (lt_div_iff₀ hepos).mp this
      simp only [gridThr]
      linarith
  rw [abs_le] at hs
  constructor
  · obtain ⟨it, h1, h2⟩ := hcover (s - 2 * eps k) (by rw [abs_le]; constructor <;> linarith)
    exact ⟨it, h1, by linarith⟩
  · obtain ⟨it, h1, h2⟩ := hcover (s + eps k) (by rw [abs_le]; constructor <;> linarith)
    exact ⟨it, h1, by linarith⟩

lemma goodSample_projection_bound {k : ℕ} (hk : K0 ≤ k) {ω : Fin (M k) → Space k}
    (hω : GoodSample ω) {u : Space k} (hu : ‖u‖ = 1) (s : ℝ) :
    |(empMeasure ω (halfspace u s)).toReal - (nu k (halfspace u s)).toReal| ≤ 5 * eps k := by
  set d := k + 1
  have hd : 65 ≤ d := by unfold K0 at hk; omega
  have hepos : 0 < eps k := eps_pos k
  have heq : eps k ≤ 1 / 4 := eps_le_quarter hk
  have htail_le : exp (-((11 * (d : ℝ)) ^ 2) / 2) ≤ eps k := by
    have hq_le : q k ≤ d := Nat.sqrt_le_self d
    have h1 : ((2 ^ q k : ℕ) : ℝ) ≤ exp (q k) := two_pow_le_exp (q k)
    have h2 : (q k : ℝ) ≤ (11 * (d : ℝ)) ^ 2 / 2 := by
      have hqd : (q k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hq_le
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith
    have h3 : ((2 ^ q k : ℕ) : ℝ) ≤ exp ((11 * (d : ℝ)) ^ 2 / 2) :=
      h1.trans (exp_le_exp.mpr h2)
    unfold eps
    rw [show -((11 * (d : ℝ)) ^ 2) / 2 = -((11 * (d : ℝ)) ^ 2 / 2) by ring, exp_neg]
    exact inv_anti₀ (by positivity) h3
  by_cases hs : |s| ≤ 11 * (d : ℝ)
  · obtain ⟨ic, hic⟩ := exists_gridVec_approx u hu
    obtain ⟨⟨itm, htm1, htm2⟩, ⟨itp, htp1, htp2⟩⟩ := exists_gridThr_approx hk hs
    set c0 := gridVec k ic
    set tm := gridThr k itm
    set tp := gridThr k itp
    have hdiff_c : ‖u - c0‖ ≤ eps k / (16 * (d : ℝ)) := by
      refine hic.trans ?_
      have hsqrt_le : sqrt (d : ℝ) ≤ (d : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        rw [sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      unfold gridG eps
      have hGeq : ((16 * d ^ 2 * 2 ^ q k : ℕ) : ℝ) = 16 * (d : ℝ) ^ 2 * ((2 ^ q k : ℕ) : ℝ) := by
        push_cast; ring
      rw [hGeq]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc sqrt (d : ℝ) * (16 * (d : ℝ))
          ≤ (d : ℝ) * (16 * (d : ℝ)) := by gcongr
        _ = ((2 ^ q k : ℕ) : ℝ)⁻¹ * (16 * (d : ℝ) ^ 2 * ((2 ^ q k : ℕ) : ℝ)) := by
            have hne : ((2 ^ q k : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    have hinner_diff : ∀ j : Fin (M k),
        |∑ i : Fin d, u i * ω j i - ∑ i : Fin d, c0 i * ω j i| ≤ eps k := by
      intro j
      have h1 : ∑ i : Fin d, u i * ω j i - ∑ i : Fin d, c0 i * ω j i =
          ⟪u - c0, ω j⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
          ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _; ring
      rw [h1]
      calc |⟪u - c0, ω j⟫| ≤ ‖u - c0‖ * ‖ω j‖ := abs_real_inner_le_norm _ _
        _ ≤ (eps k / (16 * (d : ℝ))) * (10 * (d : ℝ)) :=
          mul_le_mul hdiff_c (hω.1 j) (norm_nonneg _) (by positivity)
        _ ≤ eps k := by
          have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
          rw [show eps k / (16 * (d : ℝ)) * (10 * (d : ℝ)) = (10 / 16) * eps k by field_simp]
          linarith
    have hlow_emp : (empMeasure ω (halfspace c0 tm)).toReal ≤ (empMeasure ω (halfspace u s)).toReal := by
      rw [empMeasure_apply_toReal ω (measurableSet_halfspace _ _),
        empMeasure_apply_toReal ω (measurableSet_halfspace _ _)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
      by_cases hj : ω j ∈ halfspace c0 tm
      · have hj' : ω j ∈ halfspace u s := by
          simp only [halfspace, mem_ofPred_eq] at hj ⊢
          have hd_j := hinner_diff j
          rw [abs_le] at hd_j
          linarith
        simp [indicator, hj, hj']
      · simp only [indicator, hj, ↓reduceIte]
        by_cases hj' : ω j ∈ halfspace u s <;> simp [hj']
    have hhi_emp : (empMeasure ω (halfspace u s)).toReal ≤ (empMeasure ω (halfspace c0 tp)).toReal := by
      rw [empMeasure_apply_toReal ω (measurableSet_halfspace _ _),
        empMeasure_apply_toReal ω (measurableSet_halfspace _ _)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
      by_cases hj : ω j ∈ halfspace u s
      · have hj' : ω j ∈ halfspace c0 tp := by
          simp only [halfspace, mem_ofPred_eq] at hj ⊢
          have hd_j := hinner_diff j
          rw [abs_le] at hd_j
          linarith
        simp [indicator, hj, hj']
      · simp only [indicator, hj, ↓reduceIte]
        by_cases hj' : ω j ∈ halfspace c0 tp <;> simp [hj']
    have hc0_norm : |‖c0‖ - 1| ≤ eps k / (16 * (d : ℝ)) := by
      rw [← hu]
      calc |‖c0‖ - ‖u‖| ≤ ‖c0 - u‖ := abs_norm_sub_norm_le c0 u
        _ = ‖u - c0‖ := norm_sub_rev c0 u
        _ ≤ eps k / (16 * (d : ℝ)) := hdiff_c
    have hc0_ge : 1 / 2 ≤ ‖c0‖ := by
      rw [abs_le] at hc0_norm
      have : eps k / (16 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        linarith
      linarith
    have hc0_ne : c0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hnu_diff : ∀ t0 : ℝ, |t0 - s| ≤ 2 * eps k →
        |(nu k (halfspace c0 t0)).toReal - (nu k (halfspace u s)).toReal| ≤ 4 * eps k := by
      intro t0 ht0
      rw [nu_halfspace_eq_stdPhi_div hc0_ne t0, nu_halfspace_eq_stdPhi hu s]
      refine (stdPhi_lipschitz _ _).trans ?_
      have ht0_abs : |t0| ≤ 12 * (d : ℝ) := by
        have : |t0| ≤ |t0 - s| + |s| := by
          calc |t0| = |(t0 - s) + s| := by ring_nf
            _ ≤ |t0 - s| + |s| := abs_add_le _ _
        have : 2 * eps k ≤ (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
          linarith
        linarith
      have h1 : |t0 / ‖c0‖ - t0| ≤ 2 * eps k := by
        have heq : t0 / ‖c0‖ - t0 = t0 * (1 - ‖c0‖) / ‖c0‖ := by
          have : ‖c0‖ ≠ 0 := by linarith
          field_simp
        rw [heq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < ‖c0‖), abs_sub_comm]
        rw [div_le_iff₀ (by linarith : 0 < ‖c0‖)]
        calc |t0| * |‖c0‖ - 1|
            ≤ (12 * (d : ℝ)) * (eps k / (16 * (d : ℝ))) :=
              mul_le_mul ht0_abs hc0_norm (abs_nonneg _) (by positivity)
          _ = (12 / 16) * eps k := by
              have : (d : ℝ) ≠ 0 := by positivity
              field_simp
          _ ≤ 2 * eps k * ‖c0‖ := by nlinarith
      calc |t0 / ‖c0‖ - s| = |(t0 / ‖c0‖ - t0) + (t0 - s)| := by ring_nf
        _ ≤ |t0 / ‖c0‖ - t0| + |t0 - s| := abs_add_le _ _
        _ ≤ 4 * eps k := by linarith
    have hnet_m := hω.2.2.2 ic itm
    have hnet_p := hω.2.2.2 ic itp
    have hnu_m := hnu_diff tm (by rw [abs_le]; constructor <;> linarith)
    have hnu_p := hnu_diff tp (by rw [abs_le]; constructor <;> linarith)
    rw [abs_le] at hnet_m hnet_p hnu_m hnu_p ⊢
    constructor <;> linarith
  · push Not at hs
    rcases lt_or_ge 0 s with hspos | hsneg
    · rw [abs_of_pos hspos] at hs
      have hemp1 : (empMeasure ω (halfspace u s)).toReal = 1 := by
        rw [empMeasure_apply_toReal ω (measurableSet_halfspace _ _)]
        have hall : ∀ j : Fin (M k), ω j ∈ halfspace u s := by
          intro j
          simp only [halfspace, mem_ofPred_eq]
          have h1 : ∑ i : Fin d, u i * ω j i = ⟪u, ω j⟫ := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            refine sum_congr rfl fun i _ => by ring
          rw [h1]
          calc ⟪u, ω j⟫ ≤ |⟪u, ω j⟫| := le_abs_self _
            _ ≤ ‖u‖ * ‖ω j‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (10 * (d : ℝ)) := by rw [hu]; gcongr; exact hω.1 j
            _ ≤ s := by linarith
        simp [indicator, hall, Nat.cast_ne_zero.mpr (M_ne_zero k)]
      rw [hemp1, nu_halfspace_eq_stdPhi hu s]
      have hphi_le : stdPhi s ≤ 1 := by
        unfold stdPhi
        calc (gaussianReal 0 1 (Iic s)).toReal
            ≤ (gaussianReal 0 1 Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
          _ = 1 := by simp
      have h1 : 1 - stdPhi s ≤ 1 - stdPhi (11 * (d : ℝ)) := by
        have hmono : stdPhi (11 * (d : ℝ)) ≤ stdPhi s :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hs.le))
        linarith
      have h2 : 1 - stdPhi (11 * (d : ℝ)) ≤ eps k :=
        (one_sub_stdPhi_le_exp (by positivity)).trans htail_le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos hsneg] at hs
      have hemp0 : (empMeasure ω (halfspace u s)).toReal = 0 := by
        rw [empMeasure_apply_toReal ω (measurableSet_halfspace _ _)]
        have hnone : ∀ j : Fin (M k), ω j ∉ halfspace u s := by
          intro j hj
          simp only [halfspace, mem_ofPred_eq] at hj
          have h1 : ∑ i : Fin d, u i * ω j i = ⟪u, ω j⟫ := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            refine sum_congr rfl fun i _ => by ring
          rw [h1] at hj
          have h2 : -⟪u, ω j⟫ ≤ 10 * (d : ℝ) := by
            calc -⟪u, ω j⟫ ≤ |⟪u, ω j⟫| := neg_le_abs _
              _ ≤ ‖u‖ * ‖ω j‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 * (10 * (d : ℝ)) := by rw [hu]; gcongr; exact hω.1 j
              _ = 10 * (d : ℝ) := one_mul _
          linarith
        simp [indicator, hnone]
      rw [hemp0, nu_halfspace_eq_stdPhi hu s, zero_sub, abs_neg]
      have hphi_nn : 0 ≤ stdPhi s := ENNReal.toReal_nonneg
      have h1 : stdPhi s ≤ stdPhi (-(11 * (d : ℝ))) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr (by linarith)))
      have h2 : stdPhi (-(11 * (d : ℝ))) ≤ eps k :=
        (gaussianReal_le_neg_le_exp (a := 11 * (d : ℝ)) (by positivity)).trans htail_le
      rw [abs_of_nonneg hphi_nn]
      linarith

lemma mu_projection_bound (k : ℕ) (hk : K0 ≤ k) (c : Space k) (t : ℝ) :
    |(mu k (halfspace c t)).toReal - (nu k (halfspace c t)).toReal| ≤ 14 * eps k := by
  by_cases hc : c = 0
  · subst hc
    have hset : halfspace (0 : Space k) t = if (0 : ℝ) ≤ t then Set.univ else ∅ := by
      ext x
      by_cases ht : (0 : ℝ) ≤ t <;> simp [halfspace, ht]
    rw [hset]
    split_ifs <;> simp [(eps_pos k).le]
  · wlog hcnorm : ‖c‖ = 1 generalizing c t
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let c1 : Space k := ‖c‖⁻¹ • c
      have hc1 : ‖c1‖ = 1 := by
        simp [c1, norm_smul, inv_mul_cancel₀ hpos.ne']
      have hc1_ne : c1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hc1]; norm_num)
      have hset : halfspace c t = halfspace c1 (t / ‖c‖) := by
        ext x
        simp only [halfspace, mem_ofPred_eq, c1, PiLp.smul_apply, smul_eq_mul]
        have hsum : ∑ i : Fin (k + 1), ‖c‖⁻¹ * c i * x i = ‖c‖⁻¹ * ∑ i : Fin (k + 1), c i * x i := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => by ring
        rw [hsum, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hpos)]
      rw [hset]
      exact this c1 (t / ‖c‖) hc1_ne hc1
    set ω := chosenSample k hk
    have hω := chosenSample_good k hk
    set A := whitenMatrix ω
    set c' : Space k := toLp 2 (A *ᵥ ofLp c)
    have hc'_bounds := whitenMatrix_norm_bound hk hω c
    rw [hcnorm, mul_one, mul_one] at hc'_bounds
    have heq := eps_le_quarter hk
    have hc'_pos : 0 < ‖c'‖ := by linarith [hc'_bounds.1]
    let u : Space k := ‖c'‖⁻¹ • c'
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hc'_pos.ne']
    let α : ℝ := ‖c'‖⁻¹
    let β : ℝ := ∑ i : Fin (k + 1), u i * empMean ω i
    let s : ℝ := α * t + β
    have hmu_eq : (mu k (halfspace c t)).toReal = (empMeasure ω (halfspace u s)).toReal := by
      unfold mu
      rw [dif_pos hk, empMeasure_apply_toReal _ (measurableSet_halfspace _ _),
        empMeasure_apply_toReal _ (measurableSet_halfspace _ _)]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      have hiff : whitenedPoints k hk j ∈ halfspace c t ↔ ω j ∈ halfspace u s := by
        simp only [halfspace, mem_ofPred_eq]
        have hsymm : ∑ i : Fin (k + 1), c i * whitenedPoints k hk j i =
            ∑ l : Fin (k + 1), c' l * (ω j l - empMean ω l) := by
          simp only [whitenedPoints, c', ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.sub_apply]
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun i _ => ?_
          have hAt : A i l = A l i := by
            have := congrFun (congrFun (whitenMatrix_transpose ω) l) i
            simpa [A, Matrix.transpose_apply] using this
          change c i * (A i l * (ω j l - empMean ω l)) = A l i * c i * (ω j l - empMean ω l)
          rw [hAt]
          ring
        rw [hsymm]
        have hsplit : ∑ l : Fin (k + 1), c' l * (ω j l - empMean ω l) =
            (∑ l : Fin (k + 1), c' l * ω j l) - ∑ l : Fin (k + 1), c' l * empMean ω l := by
          simp_rw [mul_sub, sum_sub_distrib]
        rw [hsplit]
        have hu_sum : ∑ l : Fin (k + 1), u l * ω j l = α * ∑ l : Fin (k + 1), c' l * ω j l := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ => by simp [u, α, mul_assoc]
        have hβ_eq : β = α * ∑ l : Fin (k + 1), c' l * empMean ω l := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ => by simp [u, α, mul_assoc]
        rw [hu_sum]
        have hαpos : 0 < α := inv_pos.mpr hc'_pos
        constructor <;> intro h
        · have := mul_le_mul_of_nonneg_left h hαpos.le
          linarith [hβ_eq]
        · have : α * ((∑ l, c' l * ω j l) - ∑ l, c' l * empMean ω l) ≤ α * t := by
            linarith [hβ_eq]
          exact le_of_mul_le_mul_left this hαpos
      by_cases h : whitenedPoints k hk j ∈ halfspace c t
      · simp [indicator, h, hiff.mp h]
      · simp [indicator, h, mt hiff.mpr h]
    rw [hmu_eq]
    have h1 := goodSample_projection_bound hk hω hu s
    have h2 : |(nu k (halfspace u s)).toReal - (nu k (halfspace c t)).toReal| ≤ 9 * eps k := by
      rw [nu_halfspace_eq_stdPhi hu s, nu_halfspace_eq_stdPhi hcnorm t]
      have hα_ge : 1 / 2 ≤ α := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ hc'_pos (by linarith [hc'_bounds.2])
      have hα_diff : |α - 1| ≤ 4 * eps k := by
        have heq_α : α - 1 = (1 - ‖c'‖) / ‖c'‖ := by
          unfold α
          field_simp [hc'_pos.ne']
        rw [heq_α, abs_div, abs_of_pos hc'_pos, div_le_iff₀ hc'_pos]
        have h1c : |1 - ‖c'‖| ≤ 2 * eps k := by
          rw [abs_le]
          constructor <;> linarith [hc'_bounds.1, hc'_bounds.2]
        have hc_half : 1 / 2 ≤ ‖c'‖ := by linarith [hc'_bounds.1]
        nlinarith [eps_pos k]
      have hβ_abs : |β| ≤ eps k := by
        have hβ_inner : β = ⟪u, empMean ω⟫ := by
          simp only [β, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine sum_congr rfl fun i _ => by ring
        rw [hβ_inner]
        calc |⟪u, empMean ω⟫| ≤ ‖u‖ * ‖empMean ω‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * eps k := by rw [hu]; gcongr; exact hω.2.1
          _ = eps k := one_mul _
      have hstep1 : |stdPhi (α * t + β) - stdPhi (α * t)| ≤ eps k := by
        calc |stdPhi (α * t + β) - stdPhi (α * t)| ≤ |(α * t + β) - α * t| := stdPhi_lipschitz _ _
          _ = |β| := by ring_nf
          _ ≤ eps k := hβ_abs
      have hstep2 : |stdPhi (α * t) - stdPhi t| ≤ 8 * eps k :=
        (stdPhi_scale_bound hα_ge).trans (by linarith)
      change |stdPhi (α * t + β) - stdPhi t| ≤ 9 * eps k
      calc |stdPhi (α * t + β) - stdPhi t|
          = |(stdPhi (α * t + β) - stdPhi (α * t)) + (stdPhi (α * t) - stdPhi t)| := by ring_nf
        _ ≤ |stdPhi (α * t + β) - stdPhi (α * t)| + |stdPhi (α * t) - stdPhi t| := abs_add_le _ _
        _ ≤ 9 * eps k := by linarith
    calc |(empMeasure ω (halfspace u s)).toReal - (nu k (halfspace c t)).toReal|
        = |((empMeasure ω (halfspace u s)).toReal - (nu k (halfspace u s)).toReal) +
          ((nu k (halfspace u s)).toReal - (nu k (halfspace c t)).toReal)| := by ring_nf
      _ ≤ |(empMeasure ω (halfspace u s)).toReal - (nu k (halfspace u s)).toReal| +
          |(nu k (halfspace u s)).toReal - (nu k (halfspace c t)).toReal| := abs_add_le _ _
      _ ≤ 14 * eps k := by linarith

lemma mu_superpolynomialProjections : SuperpolynomialProjections mu nu := by
  intro A hA
  set N : ℕ := Nat.ceil A
  have hAN : A ≤ (N : ℝ) := Nat.le_ceil A
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  set C : ℝ := 14 * (2 : ℝ) ^ (2 * N) * ((Nat.factorial (2 * N) : ℝ) / (log 2) ^ (2 * N))
  have hC : 0 < C := by
    have hfact : 0 < (Nat.factorial (2 * N) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  refine ⟨C, hC, fun k c t => ?_⟩
  by_cases hk : K0 ≤ k
  · refine (mu_projection_bound k hk c t).trans ?_
    have h1k_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have h1k_ge1 : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [le_div_iff₀ (rpow_pos_of_pos h1k_pos A)]
    have hrpow_le : (1 + (k : ℝ)) ^ A ≤ (1 + (k : ℝ)) ^ N := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le h1k_ge1 hAN
    have hq_ge1 : 1 ≤ q k := le_trans (by norm_num) (q_ge_eight hk)
    have h1k_le_q : 1 + (k : ℝ) ≤ (2 * (q k : ℝ)) ^ 2 := by
      have hlt : k + 1 < (q k + 1) ^ 2 := lt_q_add_one_sq k
      have hle : k + 1 ≤ (2 * q k) ^ 2 := by
        have : q k + 1 ≤ 2 * q k := by omega
        calc k + 1 ≤ (q k + 1) ^ 2 := hlt.le
          _ ≤ (2 * q k) ^ 2 := Nat.pow_le_pow_left this 2
      have hR : ((k + 1 : ℕ) : ℝ) ≤ ((2 * q k) ^ 2 : ℕ) := by exact_mod_cast hle
      simpa [add_comm] using hR
    have hpow_le : (1 + (k : ℝ)) ^ N ≤ (2 : ℝ) ^ (2 * N) * (q k : ℝ) ^ (2 * N) := by
      calc (1 + (k : ℝ)) ^ N
          ≤ ((2 * (q k : ℝ)) ^ 2) ^ N := pow_le_pow_left₀ (by positivity) h1k_le_q N
        _ = (2 : ℝ) ^ (2 * N) * (q k : ℝ) ^ (2 * N) := by
            rw [← pow_mul, mul_pow]
    have hq_exp : (q k : ℝ) ^ (2 * N) / ((2 ^ q k : ℕ) : ℝ) ≤
        (Nat.factorial (2 * N) : ℝ) / (log 2) ^ (2 * N) := by
      have hterm := pow_div_factorial_le_exp ((q k : ℝ) * log 2) (by positivity) (2 * N)
      have hexp2 : exp ((q k : ℝ) * log 2) = ((2 ^ q k : ℕ) : ℝ) := by
        rw [mul_comm, exp_mul, exp_log (by norm_num : (0 : ℝ) < 2), rpow_natCast]
        norm_cast
      rw [hexp2, mul_pow] at hterm
      have hfact_pos : 0 < (Nat.factorial (2 * N) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ hfact_pos] at hterm
      nlinarith
    have heps_nn : 0 ≤ 14 * eps k := mul_nonneg (by norm_num) (eps_pos k).le
    have hmain : 14 * eps k * (1 + (k : ℝ)) ^ A ≤ C := by
      calc 14 * eps k * (1 + (k : ℝ)) ^ A
          ≤ 14 * eps k * (1 + (k : ℝ)) ^ N := mul_le_mul_of_nonneg_left hrpow_le heps_nn
        _ ≤ 14 * eps k * ((2 : ℝ) ^ (2 * N) * (q k : ℝ) ^ (2 * N)) :=
            mul_le_mul_of_nonneg_left hpow_le heps_nn
        _ = 14 * (2 : ℝ) ^ (2 * N) * ((q k : ℝ) ^ (2 * N) / ((2 ^ q k : ℕ) : ℝ)) := by
            unfold eps; ring
        _ ≤ 14 * (2 : ℝ) ^ (2 * N) * ((Nat.factorial (2 * N) : ℝ) / (log 2) ^ (2 * N)) := by
            gcongr
        _ = C := rfl
    exact hmain
  · unfold mu
    rw [dif_neg hk, sub_self, abs_zero]
    positivity

/-! ### Section 6: Refuting `JointConvergence mu nu` via cube-packing -/

lemma not_jointConvergence : ¬ JointConvergence mu nu := by
  intro hJ
  have hev := hJ (1 / 16) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  set k := max K0 N0
  have hk : K0 ≤ k := le_max_left _ _
  have hkN : N0 ≤ k := le_max_right _ _
  let Y := whitenedPoints k hk
  let S : Set (Space k) := (Finset.image Y Finset.univ : Set (Space k))
  let f : Space k → ℝ := fun x => min (1 / 4) (Metric.infDist x S)
  have hf_lip : LipschitzWith 1 f := by
    have h := (LipschitzWith.const (1 / 4 : ℝ)).min (Metric.lipschitz_infDist_pt S)
    rw [max_eq_right zero_le_one] at h
    exact h
  have hf_bdd : ∀ x, |f x| ≤ 1 := by
    intro x
    have h0 : 0 ≤ f x := le_min (by norm_num) Metric.infDist_nonneg
    have h1 : f x ≤ 1 / 4 := min_le_left _ _
    rw [abs_of_nonneg h0]
    linarith
  have hf_mu : ∫ x, f x ∂(mu k) = 0 := by
    unfold mu
    rw [dif_pos hk, integral_empMeasure]
    have hzero : ∀ j : Fin (M k), f (whitenedPoints k hk j) = 0 := by
      intro j
      have hmem : whitenedPoints k hk j ∈ S := by
        simp [S, Y]
      have hinf : Metric.infDist (whitenedPoints k hk j) S = 0 := Metric.infDist_zero_of_mem hmem
      simp [f, hinf]
    simp [hzero]
  let B : Set (Space k) := ⋃ j : Fin (M k), Metric.ball (Y j) (1 / 4)
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet
  have hB_le : nu k B ≤ (2 : ENNReal)⁻¹ := by
    calc nu k B
        ≤ ∑ j : Fin (M k), nu k (Metric.ball (Y j) (1 / 4)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin (M k), ((4 : ENNReal) ^ (k + 1))⁻¹ :=
          sum_le_sum fun j _ => nu_ball_quarter_le k (Y j)
      _ = (M k : ENNReal) * ((4 : ENNReal) ^ (k + 1))⁻¹ := by simp
      _ = ((2 : ENNReal) ^ (k + 1))⁻¹ := by
          unfold M
          have h4 : (4 : ENNReal) ^ (k + 1) = (2 : ENNReal) ^ (k + 1) * (2 : ENNReal) ^ (k + 1) := by
            rw [← mul_pow]; norm_num
          rw [Nat.cast_pow, Nat.cast_ofNat, h4, ENNReal.mul_inv (Or.inl (by positivity))
            (Or.inl (ENNReal.pow_ne_top (by norm_num))), ← mul_assoc,
            ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
      _ ≤ (2 : ENNReal)⁻¹ := by
          rw [ENNReal.inv_le_inv]
          calc (2 : ENNReal) = 2 ^ 1 := by simp
            _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
  have hf_ge_ind : ∀ x : Space k, (Bᶜ).indicator (fun _ => (1 / 4 : ℝ)) x ≤ f x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [indicator, mem_compl_iff, hx, not_true_eq_false, ↓reduceIte]
      exact le_min (by norm_num) Metric.infDist_nonneg
    · simp only [indicator, mem_compl_iff, hx, not_false_eq_true, ↓reduceIte]
      have hS_ne : S.Nonempty := by
        refine ⟨Y ⟨0, M_pos k⟩, ?_⟩
        simp [S]
      have hdist : 1 / 4 ≤ Metric.infDist x S := by
        rw [Metric.le_infDist hS_ne]
        intro y hy
        simp only [S, Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hy
        rcases hy with ⟨j, rfl⟩
        by_contra hlt
        push Not at hlt
        exact hx (mem_iUnion.mpr ⟨j, hlt⟩)
      exact le_min le_rfl hdist
  have hf_int : Integrable f (nu k) := by
    refine Integrable.of_bound hf_lip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    simpa [norm_eq_abs] using hf_bdd x
  have hind_int : Integrable ((Bᶜ).indicator (fun _ => (1 / 4 : ℝ))) (nu k) :=
    (integrable_const (1 / 4 : ℝ)).indicator hB_meas.compl
  have hf_nu : 1 / 8 ≤ ∫ x, f x ∂(nu k) := by
    have h1 : ∫ x, (Bᶜ).indicator (fun _ => (1 / 4 : ℝ)) x ∂(nu k) ≤ ∫ x, f x ∂(nu k) :=
      integral_mono hind_int hf_int hf_ge_ind
    have h2 : ∫ x, (Bᶜ).indicator (fun _ => (1 / 4 : ℝ)) x ∂(nu k) =
        (nu k Bᶜ).toReal * (1 / 4 : ℝ) := by
      rw [integral_indicator hB_meas.compl, setIntegral_const, smul_eq_mul, Measure.real]
    have h3 : 1 / 2 ≤ (nu k Bᶜ).toReal := by
      have hprob : (nu k B).toReal + (nu k Bᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl hB_meas, measure_univ, ENNReal.toReal_one]
      have hBle : (nu k B).toReal ≤ 1 / 2 := by
        have := ENNReal.toReal_mono (by simp) hB_le
        simpa [one_div] using this
      linarith
    linarith
  have hcontra := hN0 k hkN f hf_lip hf_bdd
  rw [hf_mu, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hcontra
  linarith

end

end OMA.P_mo_483855

theorem OMA.solution : type_of% @OMA.S_mo_483855.main := by
  intro hall
  exact OMA.P_mo_483855.not_jointConvergence
    (hall OMA.P_mo_483855.mu OMA.P_mo_483855.nu
      (fun k => ⟨OMA.P_mo_483855.instIsProbabilityMeasure_mu k,
        OMA.P_mo_483855.instIsGaussian_nu k,
        OMA.P_mo_483855.mu_matchingCovariance k⟩)
      OMA.P_mo_483855.mu_vanishingCorrelations
      OMA.P_mo_483855.mu_superpolynomialProjections)
