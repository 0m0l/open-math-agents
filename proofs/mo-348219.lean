import OMAStatements.S_mo_348219
import Mathlib

/-!
# Disproof of MathOverflow 348219

We construct a connected complete smooth two-dimensional Riemannian manifold without boundary
`(ℝ × S¹, dr² + σ(r)² dθ²)` whose smooth positive warping profile `σ ≤ 1` has exponentially narrow
pinches `σ(r) = exp(-n⁴)` near integers `n ≥ 4` with summable speed spikes in Feller scale. For a
smooth compactly supported radial `1`-form `f` and the self-adjoint Hodge-de Rham `L²` heat
semigroup `P_t`, Chernov implicit Euler convergence and a one-dimensional discrete Green-function
subsolution propagation estimate force `‖P_t f‖_{L^∞} = ∞` for every `t ∈ (0, 1]`.
-/

namespace MO348219Disproof

open scoped ContDiff Manifold
open MeasureTheory Filter Topology Set OMA.S_mo_348219

noncomputable section

-- Section 1: Warped profile sigmaR, scale diffeomorphism scaleS, and speed density rhoY

def stdBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma stdBump_smooth : ContDiff ℝ ∞ (stdBump : ℝ → ℝ) := stdBump.contDiff

lemma stdBump_nonneg (x : ℝ) : 0 ≤ stdBump x := stdBump.nonneg' x

lemma stdBump_le_one (x : ℝ) : stdBump x ≤ 1 := stdBump.le_one

lemma stdBump_eq_one {x : ℝ} (hx : |x| ≤ 1 / 2) : stdBump x = 1 :=
  stdBump.one_of_mem_closedBall (by simpa [stdBump, Real.dist_eq] using hx)

lemma stdBump_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : stdBump x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (stdBump : ℝ → ℝ) := hne
  rw [stdBump.support_eq] at hmem
  simp only [stdBump, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  linarith

def epsN (n : ℕ) : ℝ := (1 / 4) * Real.exp (-2 * (n : ℝ) ^ 4)

lemma epsN_pos (n : ℕ) : 0 < epsN n := by
  unfold epsN; positivity

lemma epsN_le_quarter (n : ℕ) : epsN n ≤ 1 / 4 := by
  unfold epsN
  have h1 : Real.exp (-2 * (n : ℝ) ^ 4) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4])
  linarith

def phiTerm (n : ℕ) (r : ℝ) : ℝ :=
  if 4 ≤ n then ((n : ℝ) ^ 4) * stdBump ((r - (n : ℝ)) / epsN n) else 0

lemma phiTerm_nonneg (n : ℕ) (r : ℝ) : 0 ≤ phiTerm n r := by
  unfold phiTerm
  split_ifs
  · exact mul_nonneg (by positivity) (stdBump_nonneg _)
  · exact le_rfl

lemma phiTerm_support {n : ℕ} {r : ℝ} (h : phiTerm n r ≠ 0) :
    4 ≤ n ∧ |r - (n : ℝ)| < epsN n := by
  unfold phiTerm at h
  split_ifs at h with hn
  · refine ⟨hn, ?_⟩
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ |(r - (n : ℝ)) / epsN n| := by
      rw [abs_div, abs_of_pos (epsN_pos n), one_le_div (epsN_pos n)]
      exact hge
    exact h (by rw [stdBump_eq_zero h1, mul_zero])
  · exact absurd rfl h

lemma phiTerm_eq_zero_of_dist {n : ℕ} {r : ℝ} (h : epsN n ≤ |r - (n : ℝ)|) :
    phiTerm n r = 0 := by
  by_contra hne
  exact not_lt_of_ge h (phiTerm_support hne).2

lemma phiTerm_unique {n m : ℕ} {r s : ℝ} (hn : phiTerm n r ≠ 0) (hm : phiTerm m s ≠ 0)
    (hrs : |r - s| < 1 / 2) : n = m := by
  have h1 := (phiTerm_support hn).2.trans_le (epsN_le_quarter n)
  have h2 := (phiTerm_support hm).2.trans_le (epsN_le_quarter m)
  have hnm : |(n : ℝ) - (m : ℝ)| < 1 := by
    have htri : |(n : ℝ) - (m : ℝ)| ≤ |r - (n : ℝ)| + |r - s| + |s - (m : ℝ)| := by
      rw [abs_sub_comm r (n : ℝ)]
      calc |(n : ℝ) - (m : ℝ)|
          = |((n : ℝ) - r) + (r - s) + (s - (m : ℝ))| := by ring_nf
        _ ≤ |(n : ℝ) - r| + |r - s| + |s - (m : ℝ)| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith
  have hlt1 : (n : ℤ) - (m : ℤ) < 1 ∧ -1 < (n : ℤ) - (m : ℤ) := by
    have habs : |((n : ℤ) - (m : ℤ) : ℝ)| < 1 := by simpa using hnm
    have hlt := abs_lt.1 habs
    exact ⟨by exact_mod_cast hlt.2, by exact_mod_cast hlt.1⟩
  omega

lemma phiTerm_smooth (n : ℕ) : ContDiff ℝ ∞ (phiTerm n) := by
  unfold phiTerm
  split_ifs
  · refine contDiff_const.mul (stdBump_smooth.comp ?_)
    exact (contDiff_id.sub contDiff_const).div_const (epsN n)
  · exact contDiff_const

def phiR (r : ℝ) : ℝ := - ∑' n : ℕ, phiTerm n r

lemma phiR_local_eq (r₀ : ℝ) :
    ∃ n₀ : ℕ, ∀ r, |r - r₀| < 1 / 4 → phiR r = - phiTerm n₀ r := by
  by_cases hex : ∃ n r, |r - r₀| < 1 / 4 ∧ phiTerm n r ≠ 0
  · rcases hex with ⟨n₀, r₁, hr₁, hn₀⟩
    refine ⟨n₀, fun r hr => ?_⟩
    unfold phiR
    rw [tsum_eq_single n₀]
    intro m hm
    by_contra hne
    have hrs : |r₁ - r| < 1 / 2 := by
      calc |r₁ - r| = |(r₁ - r₀) - (r - r₀)| := by ring_nf
        _ ≤ |r₁ - r₀| + |r - r₀| := abs_sub _ _
        _ < 1 / 2 := by linarith
    exact hm (phiTerm_unique hn₀ hne hrs).symm
  · push Not at hex
    refine ⟨0, fun r hr => ?_⟩
    unfold phiR
    have hz : ∀ n, phiTerm n r = 0 := fun n => hex n r hr
    simp [hz]

lemma phiR_smooth : ContDiff ℝ ∞ phiR := by
  rw [contDiff_iff_contDiffAt]
  intro r₀
  obtain ⟨n₀, hn₀⟩ := phiR_local_eq r₀
  refine (phiTerm_smooth n₀).neg.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds r₀ (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
  simp only [Metric.mem_ball, Real.dist_eq] at hr
  exact hn₀ r hr

lemma phiR_nonpos (r : ℝ) : phiR r ≤ 0 := by
  obtain ⟨n₀, hn₀⟩ := phiR_local_eq r
  rw [hn₀ r (by simp)]
  linarith [phiTerm_nonneg n₀ r]

lemma phiR_eq_zero_of_le_three {r : ℝ} (hr : r ≤ 3) : phiR r = 0 := by
  unfold phiR
  have hz : ∀ n : ℕ, phiTerm n r = 0 := fun n => by
    by_contra hne
    obtain ⟨hn4, hdist⟩ := phiTerm_support hne
    have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hq := epsN_le_quarter n
    rw [abs_lt] at hdist
    linarith
  simp [hz]

lemma phiR_eq_at_pinch {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : |r - (n : ℝ)| ≤ epsN n / 2) :
    phiR r = - ((n : ℝ) ^ 4) := by
  unfold phiR
  rw [tsum_eq_single n]
  · have harg : |(r - (n : ℝ)) / epsN n| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (epsN_pos n), div_le_iff₀ (epsN_pos n)]
      linarith
    simp [phiTerm, hn, stdBump_eq_one harg]
  · intro m hm
    by_contra hne
    obtain ⟨_, hdm⟩ := phiTerm_support hne
    have h1 : |r - (n : ℝ)| < 1 / 4 := by linarith [epsN_le_quarter n, epsN_pos n]
    have h2 : |r - (m : ℝ)| < 1 / 4 := hdm.trans_le (epsN_le_quarter m)
    have hnm : |(n : ℝ) - (m : ℝ)| < 1 := by
      calc |(n : ℝ) - (m : ℝ)| = |(r - (m : ℝ)) - (r - (n : ℝ))| := by ring_nf
        _ ≤ |r - (m : ℝ)| + |r - (n : ℝ)| := abs_sub _ _
        _ < 1 := by linarith
    have habs : |((n : ℤ) - (m : ℤ) : ℝ)| < 1 := by simpa using hnm
    have hlt := abs_lt.1 habs
    have h1z : (n : ℤ) - (m : ℤ) < 1 := by exact_mod_cast hlt.2
    have h2z : -1 < (n : ℤ) - (m : ℤ) := by exact_mod_cast hlt.1
    omega

def sigmaR (r : ℝ) : ℝ := Real.exp (phiR r)

lemma sigmaR_smooth : ContDiff ℝ ∞ sigmaR := Real.contDiff_exp.comp phiR_smooth

lemma sigmaR_pos (r : ℝ) : 0 < sigmaR r := Real.exp_pos (phiR r)

lemma sigmaR_le_one (r : ℝ) : sigmaR r ≤ 1 := Real.exp_le_one_iff.2 (phiR_nonpos r)

lemma sigmaR_eq_one_of_le_three {r : ℝ} (hr : r ≤ 3) : sigmaR r = 1 := by
  simp [sigmaR, phiR_eq_zero_of_le_three hr]

lemma sigmaR_eq_at_pinch {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : |r - (n : ℝ)| ≤ epsN n / 2) :
    sigmaR r = Real.exp (- ((n : ℝ) ^ 4)) := by
  rw [sigmaR, phiR_eq_at_pinch hn hr]

lemma sigmaR_ge_on_pinch (n : ℕ) {r : ℝ} (hr : |r - (n : ℝ)| < epsN n) :
    Real.exp (- ((n : ℝ) ^ 4)) ≤ sigmaR r := by
  apply Real.exp_le_exp.2
  unfold phiR
  rw [tsum_eq_single n]
  · unfold phiTerm
    split_ifs
    · have hle : ((n : ℝ) ^ 4) * stdBump ((r - (n : ℝ)) / epsN n) ≤ (n : ℝ) ^ 4 :=
        mul_le_of_le_one_right (by positivity) (stdBump_le_one _)
      linarith
    · nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]
  · intro m hm
    by_contra hne
    obtain ⟨_, hdm⟩ := phiTerm_support hne
    have h1 : |r - (n : ℝ)| < 1 / 4 := hr.trans_le (epsN_le_quarter n)
    have h2 : |r - (m : ℝ)| < 1 / 4 := hdm.trans_le (epsN_le_quarter m)
    have hnm : |(n : ℝ) - (m : ℝ)| < 1 := by
      calc |(n : ℝ) - (m : ℝ)| = |(r - (m : ℝ)) - (r - (n : ℝ))| := by ring_nf
        _ ≤ |r - (m : ℝ)| + |r - (n : ℝ)| := abs_sub _ _
        _ < 1 := by linarith
    have habs : |((n : ℤ) - (m : ℤ) : ℝ)| < 1 := by simpa using hnm
    have hlt := abs_lt.1 habs
    have h1z : (n : ℤ) - (m : ℤ) < 1 := by exact_mod_cast hlt.2
    have h2z : -1 < (n : ℤ) - (m : ℤ) := by exact_mod_cast hlt.1
    omega

lemma sigmaR_inv_sub_sigmaR_bound (r : ℝ) :
    (sigmaR r)⁻¹ - sigmaR r ≤
      ∑' n : ℕ, if 4 ≤ n then
        (Set.Ioo ((n : ℝ) - epsN n) ((n : ℝ) + epsN n)).indicator
          (fun _ => Real.exp ((n : ℝ) ^ 4)) r
      else 0 := by
  let term : ℕ → ℝ := fun n =>
    if 4 ≤ n then
      (Set.Ioo ((n : ℝ) - epsN n) ((n : ℝ) + epsN n)).indicator
        (fun _ => Real.exp ((n : ℝ) ^ 4)) r
    else 0
  have hterm_nn : ∀ n, 0 ≤ term n := fun n => by
    dsimp only [term]
    split_ifs
    · exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) r
    · exact le_rfl
  by_cases hex : ∃ n : ℕ, phiTerm n r ≠ 0
  · rcases hex with ⟨n, hn⟩
    obtain ⟨hn4, hdist⟩ := phiTerm_support hn
    have hmem : r ∈ Set.Ioo ((n : ℝ) - epsN n) ((n : ℝ) + epsN n) := by
      have h := abs_lt.1 hdist
      exact ⟨by linarith, by linarith⟩
    have hsum : Summable term := by
      refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm
      dsimp only [term]
      split_ifs with hm4
      · refine Set.indicator_of_notMem (fun hmem' => hm ?_) _
        have h1 : |r - (n : ℝ)| < 1 / 4 := hdist.trans_le (epsN_le_quarter n)
        have h2 : |r - (m : ℝ)| < 1 / 4 :=
          (abs_lt.2 ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩).trans_le (epsN_le_quarter m)
        have habs : |((m : ℤ) - (n : ℤ) : ℝ)| < 1 := by
          have h3 : |(m : ℝ) - (n : ℝ)| < 1 := by
            calc |(m : ℝ) - (n : ℝ)| = |(r - (n : ℝ)) - (r - (m : ℝ))| := by ring_nf
              _ ≤ |r - (n : ℝ)| + |r - (m : ℝ)| := abs_sub _ _
              _ < 1 := by linarith
          simpa using h3
        have hlt := abs_lt.1 habs
        have h1z : (m : ℤ) - (n : ℤ) < 1 := by exact_mod_cast hlt.2
        have h2z : -1 < (m : ℤ) - (n : ℤ) := by exact_mod_cast hlt.1
        omega
      · rfl
    have hge : term n ≤ ∑' m, term m := hsum.le_tsum n (fun m _ => hterm_nn m)
    have htn : term n = Real.exp ((n : ℝ) ^ 4) := by
      simp [term, hn4, Set.indicator_of_mem hmem]
    have hpos := sigmaR_pos r
    have hinv' : (sigmaR r)⁻¹ ≤ Real.exp ((n : ℝ) ^ 4) := by
      have hsig := sigmaR_ge_on_pinch n hdist
      calc (sigmaR r)⁻¹ ≤ (Real.exp (- ((n : ℝ) ^ 4)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) hsig
        _ = Real.exp ((n : ℝ) ^ 4) := by rw [← Real.exp_neg, neg_neg]
    linarith
  · push Not at hex
    have hpr : phiR r = 0 := by unfold phiR; simp [hex]
    have hsr : sigmaR r = 1 := by simp [sigmaR, hpr]
    rw [hsr, inv_one, sub_self]
    exact tsum_nonneg hterm_nn

lemma tsum_exp_neg_pow4_le : (∑' n : ℕ, if 4 ≤ n then Real.exp (- ((n : ℝ) ^ 4)) else 0) ≤ 1 := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
  have hle : ∀ n : ℕ, (if 4 ≤ n then Real.exp (- ((n : ℝ) ^ 4)) else 0) ≤
      if 4 ≤ n then (Real.exp (-1)) ^ n else 0 := fun n => by
    split_ifs with hn
    · rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hp : (n : ℝ) ≤ (n : ℝ) ^ 4 := by exact le_self_pow₀ hn1 (by norm_num)
      linarith
    · exact le_rfl
  have hle2 : ∀ n : ℕ, (if 4 ≤ n then (Real.exp (-1)) ^ n else 0) ≤ (Real.exp (-1)) ^ n :=
    fun n => by split_ifs <;> [exact le_rfl; exact pow_nonneg (Real.exp_pos _).le n]
  have hs1 : Summable (fun n : ℕ => if 4 ≤ n then (Real.exp (-1)) ^ n else 0) :=
    hgeom.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hle2
  have hs0 : Summable (fun n : ℕ => if 4 ≤ n then Real.exp (- ((n : ℝ) ^ 4)) else 0) :=
    hs1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hle
  have htail : (∑' n : ℕ, if 4 ≤ n then (Real.exp (-1)) ^ n else 0) =
      (Real.exp (-1)) ^ 4 / (1 - Real.exp (-1)) := by
    have hshift := hs1.sum_add_tsum_nat_add 4
    have hzero : ∑ i ∈ Finset.range 4,
        (if 4 ≤ i then (Real.exp (-1)) ^ i else (0 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (by simp at hi; omega)
    rw [← hshift, hzero, zero_add]
    have hcongr : (fun k : ℕ => if 4 ≤ k + 4 then (Real.exp (-1)) ^ (k + 4) else (0 : ℝ)) =
        fun k : ℕ => (Real.exp (-1)) ^ 4 * (Real.exp (-1)) ^ k := by
      ext k; rw [if_pos (by omega), pow_add, mul_comm]
    rw [hcongr, tsum_mul_left,
      tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num)), div_eq_mul_inv]
  refine (Summable.tsum_le_tsum hle hs0 hs1).trans ?_
  rw [htail]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).2 (by norm_num; linarith)
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hp4 : (Real.exp (-1)) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hpos.le he 4
  rw [div_le_one (by linarith)]
  linarith

lemma integrable_sigmaR_inv_sub_sigmaR :
    Integrable (fun r : ℝ => (sigmaR r)⁻¹ - sigmaR r) volume ∧
      (∫ r : ℝ, ((sigmaR r)⁻¹ - sigmaR r)) ≤ 1 := by
  have hnn : ∀ r, 0 ≤ (sigmaR r)⁻¹ - sigmaR r := fun r => by
    have h1 := sigmaR_le_one r
    have h2 : 1 ≤ (sigmaR r)⁻¹ := one_le_inv₀ (sigmaR_pos r) |>.2 h1
    linarith
  have hcont : Continuous (fun r : ℝ => (sigmaR r)⁻¹ - sigmaR r) :=
    (sigmaR_smooth.continuous.inv₀ fun r => (sigmaR_pos r).ne').sub sigmaR_smooth.continuous
  let g : ℕ → ℝ → ENNReal := fun n r =>
    if 4 ≤ n then
      (Set.Ioo ((n : ℝ) - epsN n) ((n : ℝ) + epsN n)).indicator
        (fun _ => ENNReal.ofReal (Real.exp ((n : ℝ) ^ 4))) r
    else 0
  have hg_meas : ∀ n, Measurable (g n) := fun n => by
    dsimp only [g]
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioo
    · exact measurable_const
  have hpt : ∀ r, ENNReal.ofReal ((sigmaR r)⁻¹ - sigmaR r) ≤ ∑' n, g n r := fun r => by
    refine (ENNReal.ofReal_le_ofReal (sigmaR_inv_sub_sigmaR_bound r)).trans ?_
    let fn : ℕ → ℝ := fun n =>
      if 4 ≤ n then
        (Set.Ioo ((n : ℝ) - epsN n) ((n : ℝ) + epsN n)).indicator
          (fun _ => Real.exp ((n : ℝ) ^ 4)) r
      else 0
    have hfn_nn : ∀ n, 0 ≤ fn n := fun n => by
      dsimp only [fn]
      split_ifs
      · exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) r
      · exact le_rfl
    by_cases hsum : Summable fn
    · have heq : ∀ n, ENNReal.ofReal (fn n) = g n r := fun n => by
        dsimp only [fn, g]
        split_ifs
        · by_cases hm : r ∈ Set.Ioo ((n : ℝ) - epsN n) ((n : ℝ) + epsN n) <;> simp [hm]
        · simp
      exact (ENNReal.ofReal_tsum_of_nonneg hfn_nn hsum).le.trans_eq (tsum_congr heq)

    · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]; exact zero_le
  have hlint_g : ∀ n, (∫⁻ r, g n r ∂volume) =
      ENNReal.ofReal (if 4 ≤ n then (1 / 2) * Real.exp (- ((n : ℝ) ^ 4)) else 0) := fun n => by
    dsimp only [g]
    split_ifs with hn
    · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      have hlen : ((n : ℝ) + epsN n) - ((n : ℝ) - epsN n) = 2 * epsN n := by ring
      rw [hlen, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      unfold epsN
      calc Real.exp ((n : ℝ) ^ 4) * (2 * (1 / 4 * Real.exp (-2 * (n : ℝ) ^ 4)))
          = (1 / 2) * (Real.exp ((n : ℝ) ^ 4) * Real.exp (-2 * (n : ℝ) ^ 4)) := by ring
        _ = (1 / 2) * Real.exp (- ((n : ℝ) ^ 4)) := by
            rw [← Real.exp_add]; congr 2; ring
    · simp
  have hlint : (∫⁻ r, ENNReal.ofReal ((sigmaR r)⁻¹ - sigmaR r) ∂volume) ≤
      ENNReal.ofReal 1 := by
    calc (∫⁻ r, ENNReal.ofReal ((sigmaR r)⁻¹ - sigmaR r) ∂volume)
        ≤ ∫⁻ r, ∑' n, g n r ∂volume := lintegral_mono hpt
      _ = ∑' n, ∫⁻ r, g n r ∂volume := lintegral_tsum fun n => (hg_meas n).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal
            (if 4 ≤ n then (1 / 2) * Real.exp (- ((n : ℝ) ^ 4)) else 0) := by
          simp_rw [hlint_g]
      _ ≤ ENNReal.ofReal 1 := by
          have hsum_e : Summable (fun n : ℕ =>
              if 4 ≤ n then (1 / 2) * Real.exp (- ((n : ℝ) ^ 4)) else (0 : ℝ)) := by
            refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
              (fun n => show _ ≤ if 4 ≤ n then Real.exp (- ((n : ℝ) ^ 4)) else 0 by
                split_ifs <;> linarith [Real.exp_pos (- ((n : ℝ) ^ 4))]) ?_
            have hg0 : Summable (fun n : ℕ => (Real.exp (-1)) ^ n) :=
              summable_geometric_of_lt_one (Real.exp_pos _).le
                (Real.exp_lt_one_iff.2 (by norm_num))
            refine hg0.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
            split_ifs with hn
            · rw [← Real.exp_nat_mul]
              apply Real.exp_le_exp.2
              have hp : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
              linarith
            · positivity
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by split_ifs <;> positivity) hsum_e]
          apply ENNReal.ofReal_le_ofReal
          have h12 : (fun n : ℕ =>
              if 4 ≤ n then (1 / 2) * Real.exp (- ((n : ℝ) ^ 4)) else (0 : ℝ)) =
              fun n : ℕ => (1 / 2) * (if 4 ≤ n then Real.exp (- ((n : ℝ) ^ 4)) else 0) := by
            ext n; split_ifs <;> ring
          rw [h12, tsum_mul_left]
          linarith [tsum_exp_neg_pow4_le]
  have hint : Integrable (fun r : ℝ => (sigmaR r)⁻¹ - sigmaR r) volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (fun r => ENNReal.ofReal ‖(sigmaR r)⁻¹ - sigmaR r‖) =
        fun r => ENNReal.ofReal ((sigmaR r)⁻¹ - sigmaR r) := by
      ext r; rw [Real.norm_of_nonneg (hnn r)]
    rw [heq]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  exact hlint

def scaleS (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, sigmaR x

lemma scaleS_hasDerivAt (r : ℝ) : HasDerivAt scaleS (sigmaR r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (sigmaR_smooth.continuous.intervalIntegrable 0 r)
    (sigmaR_smooth.continuous.stronglyMeasurableAtFilter volume (𝓝 r))
    sigmaR_smooth.continuous.continuousAt

lemma scaleS_deriv (r : ℝ) : deriv scaleS r = sigmaR r := (scaleS_hasDerivAt r).deriv

lemma scaleS_smooth : ContDiff ℝ ∞ scaleS := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun r => (scaleS_hasDerivAt r).differentiableAt, by
    have heq : deriv scaleS = sigmaR := funext scaleS_deriv
    rw [heq]; exact sigmaR_smooth⟩

lemma scaleS_strictMono : StrictMono scaleS :=
  strictMono_of_deriv_pos fun r => by rw [scaleS_deriv]; exact sigmaR_pos r

lemma scaleS_eq_self_of_le_three {r : ℝ} (hr : r ≤ 3) : scaleS r = r := by
  unfold scaleS
  have h1 : ∀ x ∈ Set.uIcc (0 : ℝ) r, sigmaR x = 1 := fun x hx =>
    sigmaR_eq_one_of_le_three (hx.2.trans (max_le (by norm_num) hr))
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero]

lemma scaleS_le_self_of_nonneg {r : ℝ} (hr : 0 ≤ r) : scaleS r ≤ r := by
  unfold scaleS
  calc (∫ x in (0 : ℝ)..r, sigmaR x)
      ≤ ∫ _x in (0 : ℝ)..r, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hr
          (sigmaR_smooth.continuous.intervalIntegrable 0 r)
          intervalIntegrable_const (fun x _ => sigmaR_le_one x)
    _ = r := by simp

lemma sub_one_le_scaleS_of_nonneg {r : ℝ} (hr : 0 ≤ r) : r - 1 ≤ scaleS r := by
  have hdiff : r - scaleS r = ∫ x in (0 : ℝ)..r, (1 - sigmaR x) := by
    unfold scaleS
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (sigmaR_smooth.continuous.intervalIntegrable 0 r)]
    simp
  have hle : ∀ x : ℝ, 1 - sigmaR x ≤ (sigmaR x)⁻¹ - sigmaR x := fun x =>
    sub_le_sub_right (one_le_inv₀ (sigmaR_pos x) |>.2 (sigmaR_le_one x)) _
  obtain ⟨hint, hint_le⟩ := integrable_sigmaR_inv_sub_sigmaR
  have h1 : (∫ x in (0 : ℝ)..r, (1 - sigmaR x)) ≤ 1 := by
    calc (∫ x in (0 : ℝ)..r, (1 - sigmaR x))
        ≤ ∫ x in (0 : ℝ)..r, ((sigmaR x)⁻¹ - sigmaR x) :=
          intervalIntegral.integral_mono_on hr
            ((continuous_const.sub sigmaR_smooth.continuous).intervalIntegrable 0 r)
            (hint.intervalIntegrable) (fun x _ => hle x)
      _ = ∫ x in Set.Ioc 0 r, ((sigmaR x)⁻¹ - sigmaR x) :=
          intervalIntegral.integral_of_le hr
      _ ≤ ∫ x : ℝ, ((sigmaR x)⁻¹ - sigmaR x) :=
          setIntegral_le_integral hint
            (Eventually.of_forall fun x => (sub_nonneg.2 (sigmaR_le_one x)).trans (hle x))
      _ ≤ 1 := hint_le
  linarith

lemma scaleS_surjective : Function.Surjective scaleS := by
  intro y
  have ha : scaleS (min y 0) ≤ y := by
    rw [scaleS_eq_self_of_le_three ((min_le_right y 0).trans (by norm_num))]
    exact min_le_left y 0
  have hb : y ≤ scaleS (max (y + 1) 0) := by
    have h1 := sub_one_le_scaleS_of_nonneg (le_max_right (y + 1) 0)
    linarith [le_max_left (y + 1) 0]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc
    ((min_le_right y 0).trans (le_max_right (y + 1) 0))
    scaleS_smooth.continuous.continuousOn ⟨ha, hb⟩
  exact ⟨r, hr⟩

def scaleInv : ℝ → ℝ := Function.surjInv scaleS_surjective

lemma scaleS_scaleInv (y : ℝ) : scaleS (scaleInv y) = y :=
  Function.surjInv_eq scaleS_surjective y

lemma scaleInv_scaleS (r : ℝ) : scaleInv (scaleS r) = r :=
  scaleS_strictMono.injective (scaleS_scaleInv (scaleS r))

def scaleOrderIso : ℝ ≃o ℝ where
  toFun := scaleS
  invFun := scaleInv
  left_inv := scaleInv_scaleS
  right_inv := scaleS_scaleInv
  map_rel_iff' := scaleS_strictMono.le_iff_le

lemma scaleInv_continuous : Continuous scaleInv := scaleOrderIso.toHomeomorph.symm.continuous

lemma scaleInv_strictMono : StrictMono scaleInv := scaleOrderIso.symm.strictMono

lemma scaleInv_hasDerivAt (y : ℝ) : HasDerivAt scaleInv (sigmaR (scaleInv y))⁻¹ y := by
  have h1 : HasDerivAt scaleS (sigmaR (scaleInv y)) (scaleInv y) :=
    scaleS_hasDerivAt (scaleInv y)
  exact h1.of_local_left_inverse scaleInv_continuous.continuousAt
    (ne_of_gt (sigmaR_pos _)) (Eventually.of_forall scaleS_scaleInv)

lemma scaleInv_smooth : ContDiff ℝ ∞ scaleInv := by
  refine contDiff_infty.2 fun m => ?_
  induction m with
  | zero => exact contDiff_zero.2 scaleInv_continuous
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y => (scaleInv_hasDerivAt y).differentiableAt, by simp, ?_⟩
    have hder : deriv scaleInv = fun y => (sigmaR (scaleInv y))⁻¹ :=
      funext fun y => (scaleInv_hasDerivAt y).deriv
    rw [hder]
    exact ((sigmaR_smooth.of_le (WithTop.coe_le_coe.2 le_top)).comp ih).inv fun _ => (sigmaR_pos _).ne'

lemma scaleInv_eq_self_of_le_three {y : ℝ} (hy : y ≤ 3) : scaleInv y = y := by
  conv_lhs => rw [← scaleS_eq_self_of_le_three hy, scaleInv_scaleS]

def rhoY (y : ℝ) : ℝ := (sigmaR (scaleInv y))⁻¹ ^ 2

lemma rhoY_smooth : ContDiff ℝ ∞ rhoY :=
  ((sigmaR_smooth.comp scaleInv_smooth).inv fun _ => (sigmaR_pos _).ne').pow 2

lemma rhoY_one_le (y : ℝ) : 1 ≤ rhoY y := by
  unfold rhoY
  have h1 : 1 ≤ (sigmaR (scaleInv y))⁻¹ :=
    one_le_inv₀ (sigmaR_pos _) |>.2 (sigmaR_le_one _)
  nlinarith

lemma rhoY_pos (y : ℝ) : 0 < rhoY y := lt_of_lt_of_le zero_lt_one (rhoY_one_le y)

lemma rhoY_eq_one_of_le_three {y : ℝ} (hy : y ≤ 3) : rhoY y = 1 := by
  unfold rhoY
  rw [scaleInv_eq_self_of_le_three hy, sigmaR_eq_one_of_le_three hy]
  norm_num

lemma rhoY_sub_one_nonneg (y : ℝ) : 0 ≤ rhoY y - 1 := sub_nonneg.2 (rhoY_one_le y)

lemma intervalIntegral_rhoY_sub_one_le (a b : ℝ) (hab : a ≤ b) :
    (∫ y in a..b, (rhoY y - 1)) ≤ 1 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := scaleS) (f' := sigmaR) (g := fun y => rhoY y - 1)
    (a := scaleInv a) (b := scaleInv b)
    (fun r _ => scaleS_hasDerivAt r) sigmaR_smooth.continuous.continuousOn
    (rhoY_smooth.continuous.sub continuous_const)
  rw [scaleS_scaleInv, scaleS_scaleInv] at hsub
  rw [← hsub]
  have hsimp : ∀ r : ℝ, (rhoY (scaleS r) - 1) * sigmaR r = (sigmaR r)⁻¹ - sigmaR r := fun r => by
    unfold rhoY
    rw [scaleInv_scaleS]
    have hpos := (sigmaR_pos r).ne'
    field_simp [hpos]
  rw [intervalIntegral.integral_congr fun r _ =>
    show ((fun y => rhoY y - 1) ∘ scaleS) r * sigmaR r = _ from hsimp r]
  obtain ⟨hint, hint_le⟩ := integrable_sigmaR_inv_sub_sigmaR
  rw [intervalIntegral.integral_of_le (scaleInv_strictMono.monotone hab)]
  refine (setIntegral_le_integral hint (Eventually.of_forall fun r => ?_)).trans hint_le
  have h1 : 1 ≤ (sigmaR r)⁻¹ := one_le_inv₀ (sigmaR_pos r) |>.2 (sigmaR_le_one r)
  show 0 ≤ (sigmaR r)⁻¹ - sigmaR r
  linarith [sigmaR_le_one r]

-- Section 2: Self-adjoint Friedrichs/Yosida heat semigroup and Chernov Euler convergence

/-- Closed nonnegative symmetric form data `(H, K, j, B)` encoded as a closed graph subspace
`G ≤ H ×_2 K` of pairs `(u, B u)` with `j : G → H` the first projection. -/
structure ClosedFormData (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] where
  graph : Submodule ℝ (WithLp 2 (H × K))
  isClosed : IsClosed (graph : Set (WithLp 2 (H × K)))
  core : Set (H × H)
  core_mem : ∀ p ∈ core, ∃ k : K, WithLp.toLp 2 (p.1, k) ∈ graph ∧
    ∀ q : WithLp 2 (H × K), q ∈ graph → inner ℝ k q.ofLp.2 = inner ℝ p.2 q.ofLp.1
  core_dense : Dense (Prod.fst '' core)

section Semigroup

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

lemma riesz_closedSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S] (ell : S →L[ℝ] ℝ) :
    ∃ z : S, ∀ w : S, inner ℝ z w = ell w :=
  ⟨(InnerProductSpace.toDual ℝ S).symm ell, fun _ => InnerProductSpace.toDual_symm_apply⟩

lemma clm_hasSum_exp (A : H →L[ℝ] H) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ • (A ^ m)) (NormedSpace.exp A) := by
  simpa [NormedSpace.exp_eq_tsum (𝕂 := ℝ)] using
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum

lemma clm_exp_add_of_commute {A B : H →L[ℝ] H} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  @NormedSpace.exp_add_of_commute (H →L[ℝ] H) _
    (NormedAlgebra.restrictScalars ℚ ℝ _) _ A B h

omit [CompleteSpace H] in
lemma clm_norm_pow_le_of_nonneg (A : H →L[ℝ] H) (m : ℕ) :
    ‖A ^ m‖ ≤ max ‖A‖ 0 ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | succ m ih =>
    rw [pow_succ', pow_succ']
    rw [max_eq_left (norm_nonneg A)] at ih ⊢
    exact (ContinuousLinearMap.opNorm_comp_le A (A ^ m)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

lemma clm_norm_exp_le (A : H →L[ℝ] H) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hsum := clm_hasSum_exp A
  have hexp : HasSum (fun m : ℕ => ‖A‖ ^ m / (m.factorial : ℝ)) (Real.exp ‖A‖) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_summable ‖A‖).hasSum
  have hpt : ∀ m : ℕ, ‖(m.factorial : ℝ)⁻¹ • (A ^ m)‖ ≤ ‖A‖ ^ m / (m.factorial : ℝ) := fun m => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [max_eq_left (norm_nonneg A)] using clm_norm_pow_le_of_nonneg A m
  have hns : Summable (fun m : ℕ => ‖(m.factorial : ℝ)⁻¹ • (A ^ m)‖) :=
    hexp.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  rw [← hsum.tsum_eq, ← hexp.tsum_eq]
  exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hpt hns hexp.summable)

lemma clm_hasDerivAt_exp (A : H →L[ℝ] H) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • A))
      (-(A.comp (NormedSpace.exp ((-s) • A)))) s := by
  have hrem : ∀ u : ℝ, ‖NormedSpace.exp (u • A) - 1 - u • A‖ ≤
      (u * ‖A‖) ^ 2 * Real.exp (|u| * ‖A‖) := fun u => by
    have hs0 := clm_hasSum_exp (u • A)
    rw [← hasSum_nat_add_iff' 2] at hs0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, one_smul, zero_add, Nat.factorial_one, pow_one, ← sub_sub] at hs0
    have hexp : HasSum (fun m : ℕ => (|u| * ‖A‖) ^ m / (m.factorial : ℝ))
        (Real.exp (|u| * ‖A‖)) := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (NormedSpace.expSeries_div_summable (|u| * ‖A‖)).hasSum
    have hdom := hexp.mul_left ((u * ‖A‖) ^ 2)
    have hpt : ∀ m : ℕ, ‖((m + 2).factorial : ℝ)⁻¹ • ((u • A) ^ (m + 2))‖ ≤
        (u * ‖A‖) ^ 2 * ((|u| * ‖A‖) ^ m / (m.factorial : ℝ)) := fun m => by
      have hp : ‖(u • A) ^ (m + 2)‖ ≤ (|u| * ‖A‖) ^ (m + 2) := by
        have h1 := clm_norm_pow_le_of_nonneg (u • A) (m + 2)
        rw [max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs] at h1
        exact h1
      have hf : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right m 2)
      have hfinv : (((m + 2).factorial : ℝ))⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos m)) hf
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (((m + 2).factorial : ℝ))⁻¹ * ‖(u • A) ^ (m + 2)‖
          ≤ (m.factorial : ℝ)⁻¹ * (|u| * ‖A‖) ^ (m + 2) :=
            mul_le_mul hfinv hp (norm_nonneg _) (by positivity)
        _ = (u * ‖A‖) ^ 2 * ((|u| * ‖A‖) ^ m / (m.factorial : ℝ)) := by
            rw [pow_add, div_eq_inv_mul, mul_pow, mul_pow, sq_abs]; ring
    have hns : Summable (fun m : ℕ => ‖((m + 2).factorial : ℝ)⁻¹ • ((u • A) ^ (m + 2))‖) :=
      hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    rw [← hs0.tsum_eq, ← hdom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hpt hns hdom.summable)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let B : ℝ := ‖A‖ ^ 2 * Real.exp (‖A‖) * max ‖NormedSpace.exp ((-s) • A)‖ 1 + 1
  have hB : 0 < B := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (div_pos hc hB))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hhc : |h| ≤ c / B := (lt_of_lt_of_le hh (min_le_right _ _)).le
  have hsplit : NormedSpace.exp ((-(s + h)) • A) - NormedSpace.exp ((-s) • A) -
      h • (-(A.comp (NormedSpace.exp ((-s) • A)))) =
      (NormedSpace.exp ((-h) • A) - 1 - (-h) • A) * NormedSpace.exp ((-s) • A) := by
    have hadd : (-(s + h)) • A = (-h) • A + (-s) • A := by
      rw [neg_add, add_smul, add_comm]
    have hcomm : Commute ((-h) • A) ((-s) • A) :=
      ((Commute.refl A).smul_left (-h)).smul_right (-s)
    rw [hadd, clm_exp_add_of_commute hcomm, sub_mul, sub_mul, one_mul, smul_mul_assoc,
      smul_neg, sub_neg_eq_add]
    rw [show (-h) • (A * NormedSpace.exp ((-s) • A)) = -(h • (A * NormedSpace.exp ((-s) • A))) from neg_smul _ _,
      sub_neg_eq_add]
    rfl
  rw [hsplit, Real.norm_eq_abs]
  calc ‖(NormedSpace.exp ((-h) • A) - 1 - (-h) • A) * NormedSpace.exp ((-s) • A)‖
      ≤ ‖NormedSpace.exp ((-h) • A) - 1 - (-h) • A‖ * ‖NormedSpace.exp ((-s) • A)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((-h * ‖A‖) ^ 2 * Real.exp (|-h| * ‖A‖)) * max ‖NormedSpace.exp ((-s) • A)‖ 1 :=
        mul_le_mul (hrem (-h)) (le_max_left _ _) (norm_nonneg _) (by positivity)
    _ ≤ |h| * (|h| * B) := by
        have he : Real.exp (|-h| * ‖A‖) ≤ Real.exp ‖A‖ :=
          Real.exp_le_exp.2 (by rw [abs_neg]; exact mul_le_of_le_one_left (norm_nonneg A) hh1.le)
        have hsq : (-h * ‖A‖) ^ 2 = |h| * |h| * ‖A‖ ^ 2 := by
          rw [neg_mul, neg_sq, mul_pow, ← sq_abs h, sq]
        rw [hsq]
        have hm : ‖A‖ ^ 2 * Real.exp (|-h| * ‖A‖) * max ‖NormedSpace.exp ((-s) • A)‖ 1 ≤ B := by
          have h0 : ‖A‖ ^ 2 * Real.exp (|-h| * ‖A‖) * max ‖NormedSpace.exp ((-s) • A)‖ 1 ≤
              ‖A‖ ^ 2 * Real.exp ‖A‖ * max ‖NormedSpace.exp ((-s) • A)‖ 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity)
          dsimp only [B]; linarith
        nlinarith [abs_nonneg h]
    _ ≤ c * |h| := by
        have h1 : |h| * B ≤ c := (le_div_iff₀ hB).1 hhc
        nlinarith [abs_nonneg h]

def scaledGraph (D : ClosedFormData H K) (lam : ℝ) :
    Submodule ℝ (WithLp 2 (H × K)) where
  carrier := {z | ∃ q ∈ D.graph, z = WithLp.toLp 2 (q.ofLp.1, Real.sqrt lam • q.ofLp.2)}
  zero_mem' := ⟨0, D.graph.zero_mem, by apply (WithLp.equiv 2 (H × K)).injective; ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
    refine ⟨q₁ + q₂, D.graph.add_mem hq₁ hq₂, ?_⟩
    apply (WithLp.equiv 2 (H × K)).injective
    ext <;> simp [smul_add]
  smul_mem' := by
    rintro c _ ⟨q, hq, rfl⟩
    refine ⟨c • q, D.graph.smul_mem c hq, ?_⟩
    apply (WithLp.equiv 2 (H × K)).injective
    ext <;> simp [smul_comm c (Real.sqrt lam)]

lemma scaledGraph_isClosed (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) :
    IsClosed (scaledGraph D lam : Set (WithLp 2 (H × K))) := by
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
  let invMap : WithLp 2 (H × K) → WithLp 2 (H × K) := fun z =>
    WithLp.toLp 2 (z.ofLp.1, (Real.sqrt lam)⁻¹ • z.ofLp.2)
  have hcont : Continuous invMap := by
    refine (WithLp.prod_continuous_toLp 2 H K).comp ?_
    exact ((WithLp.prod_continuous_ofLp 2 H K).fst).prodMk
      (continuous_const.smul (WithLp.prod_continuous_ofLp 2 H K).snd)
  have heq : (scaledGraph D lam : Set (WithLp 2 (H × K))) = invMap ⁻¹' (D.graph : Set _) := by
    ext z
    simp only [scaledGraph, Submodule.coe_set_mk, Set.mem_preimage]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : invMap (WithLp.toLp 2 (q.ofLp.1, Real.sqrt lam • q.ofLp.2)) = q := by
        apply (WithLp.equiv 2 (H × K)).injective
        ext <;> simp [invMap, inv_smul_smul₀ hs]
      rwa [hq']
    · intro hz
      refine ⟨invMap z, hz, ?_⟩
      apply (WithLp.equiv 2 (H × K)).injective
      ext <;> simp [invMap, smul_inv_smul₀ hs]
  rw [heq]
  exact D.isClosed.preimage hcont

lemma formResolvent_exists (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ∃ u : WithLp 2 (H × K), u ∈ D.graph ∧
      ∀ v : WithLp 2 (H × K), v ∈ D.graph →
        inner ℝ u.ofLp.1 v.ofLp.1 + lam * inner ℝ u.ofLp.2 v.ofLp.2 = inner ℝ x v.ofLp.1 := by
  have hI_closed : CompleteSpace (scaledGraph D lam) :=
    (scaledGraph_isClosed D hlam).completeSpace_coe
  let proj1 : scaledGraph D lam →L[ℝ] H :=
    { toLinearMap :=
        { toFun := fun z => z.1.ofLp.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := ((WithLp.prod_continuous_ofLp 2 H K).fst).comp continuous_subtype_val }
  let ell : scaledGraph D lam →L[ℝ] ℝ := (innerSL ℝ x).comp proj1
  obtain ⟨z, hz⟩ := @riesz_closedSubmodule _ _ _ (scaledGraph D lam) hI_closed ell
  obtain ⟨u, hu, hzu⟩ := z.2
  refine ⟨u, hu, fun v hv => ?_⟩
  let w : scaledGraph D lam :=
    ⟨WithLp.toLp 2 (v.ofLp.1, Real.sqrt lam • v.ofLp.2), ⟨v, hv, rfl⟩⟩
  have hzw := hz w
  change inner ℝ z.1 w.1 = inner ℝ x v.ofLp.1 at hzw
  rw [hzu, WithLp.prod_inner_apply] at hzw
  simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hzw
  rw [← mul_assoc, Real.mul_self_sqrt hlam.le] at hzw
  exact hzw

lemma formResolvent_unique (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (x : H)
    {u₁ u₂ : WithLp 2 (H × K)} (hu₁ : u₁ ∈ D.graph) (hu₂ : u₂ ∈ D.graph)
    (h₁ : ∀ v ∈ D.graph,
      inner ℝ u₁.ofLp.1 v.ofLp.1 + lam * inner ℝ u₁.ofLp.2 v.ofLp.2 = inner ℝ x v.ofLp.1)
    (h₂ : ∀ v ∈ D.graph,
      inner ℝ u₂.ofLp.1 v.ofLp.1 + lam * inner ℝ u₂.ofLp.2 v.ofLp.2 = inner ℝ x v.ofLp.1) :
    u₁.ofLp.1 = u₂.ofLp.1 := by
  have hd : u₁ - u₂ ∈ D.graph := D.graph.sub_mem hu₁ hu₂
  have heq : inner ℝ (u₁ - u₂).ofLp.1 (u₁ - u₂).ofLp.1 +
      lam * inner ℝ (u₁ - u₂).ofLp.2 (u₁ - u₂).ofLp.2 = 0 := by
    have ha := h₁ (u₁ - u₂) hd
    have hb := h₂ (u₁ - u₂) hd
    have hsub : inner ℝ (u₁ - u₂).ofLp.1 (u₁ - u₂).ofLp.1 +
        lam * inner ℝ (u₁ - u₂).ofLp.2 (u₁ - u₂).ofLp.2 =
        (inner ℝ u₁.ofLp.1 (u₁ - u₂).ofLp.1 + lam * inner ℝ u₁.ofLp.2 (u₁ - u₂).ofLp.2) -
        (inner ℝ u₂.ofLp.1 (u₁ - u₂).ofLp.1 + lam * inner ℝ u₂.ofLp.2 (u₁ - u₂).ofLp.2) := by
      change inner ℝ (u₁.ofLp.1 - u₂.ofLp.1) _ + lam * inner ℝ (u₁.ofLp.2 - u₂.ofLp.2) _ = _
      simp only [inner_sub_left]; ring
    rw [hsub, ha, hb, sub_self]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at heq
  have hn2 : 0 ≤ lam * ‖(u₁ - u₂).ofLp.2‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  have hn1 : ‖u₁.ofLp.1 - u₂.ofLp.1‖ ^ 2 = 0 := by
    have h0 : ‖(u₁ - u₂).ofLp.1‖ ^ 2 ≤ 0 := by linarith
    exact le_antisymm h0 (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hn1))

def resGraph (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (x : H) : WithLp 2 (H × K) :=
  (formResolvent_exists D hlam x).choose

lemma resGraph_mem (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    resGraph D hlam x ∈ D.graph :=
  (formResolvent_exists D hlam x).choose_spec.1

lemma resGraph_eq (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (x : H)
    (v : WithLp 2 (H × K)) (hv : v ∈ D.graph) :
    inner ℝ (resGraph D hlam x).ofLp.1 v.ofLp.1 +
      lam * inner ℝ (resGraph D hlam x).ofLp.2 v.ofLp.2 = inner ℝ x v.ofLp.1 :=
  (formResolvent_exists D hlam x).choose_spec.2 v hv

lemma resGraph_norm_le (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ‖(resGraph D hlam x).ofLp.1‖ ≤ ‖x‖ := by
  set u := resGraph D hlam x
  have h := resGraph_eq D hlam x u (resGraph_mem D hlam x)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have hsq : ‖u.ofLp.1‖ ^ 2 ≤ ‖x‖ * ‖u.ofLp.1‖ := by
    have hnn : 0 ≤ lam * ‖u.ofLp.2‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith [real_inner_le_norm x u.ofLp.1]
  by_cases h0 : ‖u.ofLp.1‖ = 0
  · rw [h0]; exact norm_nonneg x
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

def formRes (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => (resGraph D hlam x).ofLp.1
      map_add' := fun x y =>
        formResolvent_unique D hlam (x + y) (resGraph_mem D hlam (x + y))
          (D.graph.add_mem (resGraph_mem D hlam x) (resGraph_mem D hlam y))
          (resGraph_eq D hlam (x + y))
          (fun v hv => by
            change inner ℝ ((resGraph D hlam x).ofLp.1 + (resGraph D hlam y).ofLp.1) v.ofLp.1 +
              lam * inner ℝ ((resGraph D hlam x).ofLp.2 + (resGraph D hlam y).ofLp.2) v.ofLp.2 = _
            rw [inner_add_left, inner_add_left, inner_add_left,
              ← resGraph_eq D hlam x v hv, ← resGraph_eq D hlam y v hv]; ring)
      map_smul' := fun c x =>
        formResolvent_unique D hlam (c • x) (resGraph_mem D hlam (c • x))
          (D.graph.smul_mem c (resGraph_mem D hlam x))
          (resGraph_eq D hlam (c • x))
          (fun v hv => by
            change inner ℝ (c • (resGraph D hlam x).ofLp.1) v.ofLp.1 +
              lam * inner ℝ (c • (resGraph D hlam x).ofLp.2) v.ofLp.2 = _
            rw [inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              ← resGraph_eq D hlam x v hv]; ring) }
    1 (fun x => by rw [one_mul]; exact resGraph_norm_le D hlam x)

lemma formRes_opNorm_le (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) :
    ‖formRes D hlam‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma formRes_eq_of_variational (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam)
    (x : H) (u : WithLp 2 (H × K)) (hu : u ∈ D.graph)
    (heq : ∀ v ∈ D.graph,
      inner ℝ u.ofLp.1 v.ofLp.1 + lam * inner ℝ u.ofLp.2 v.ofLp.2 = inner ℝ x v.ofLp.1) :
    formRes D hlam x = u.ofLp.1 :=
  formResolvent_unique D hlam x (resGraph_mem D hlam x) hu (resGraph_eq D hlam x) heq

lemma formRes_selfAdjoint (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (x y : H) :
    inner ℝ (formRes D hlam x) y = inner ℝ x (formRes D hlam y) := by
  have hx := resGraph_eq D hlam x (resGraph D hlam y) (resGraph_mem D hlam y)
  have hy := resGraph_eq D hlam y (resGraph D hlam x) (resGraph_mem D hlam x)
  change inner ℝ (resGraph D hlam x).ofLp.1 y = inner ℝ x (resGraph D hlam y).ofLp.1
  rw [real_inner_comm y (resGraph D hlam x).ofLp.1, ← hy, ← hx,
    real_inner_comm (resGraph D hlam y).ofLp.1, real_inner_comm (resGraph D hlam y).ofLp.2]

lemma formRes_first_id (D : ClosedFormData H K) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu)
    (x : H) :
    (lam - nu) • formRes D hnu (formRes D hlam x) =
      lam • formRes D hlam x - nu • formRes D hnu x := by
  let w : WithLp 2 (H × K) :=
    lam • resGraph D hlam x - nu • resGraph D hnu x
  have hw : w ∈ D.graph :=
    D.graph.sub_mem (D.graph.smul_mem lam (resGraph_mem D hlam x))
      (D.graph.smul_mem nu (resGraph_mem D hnu x))
  have hvar : ∀ v ∈ D.graph,
      inner ℝ w.ofLp.1 v.ofLp.1 + nu * inner ℝ w.ofLp.2 v.ofLp.2 =
        inner ℝ ((lam - nu) • formRes D hlam x) v.ofLp.1 := fun v hv => by
    have h1 := resGraph_eq D hlam x v hv
    have h2 := resGraph_eq D hnu x v hv
    have hk : lam * inner ℝ (resGraph D hlam x).ofLp.2 v.ofLp.2 =
        inner ℝ x v.ofLp.1 - inner ℝ (resGraph D hlam x).ofLp.1 v.ofLp.1 := by linarith
    change inner ℝ (lam • (resGraph D hlam x).ofLp.1 - nu • (resGraph D hnu x).ofLp.1) v.ofLp.1 +
      nu * inner ℝ (lam • (resGraph D hlam x).ofLp.2 - nu • (resGraph D hnu x).ofLp.2) v.ofLp.2 =
      inner ℝ ((lam - nu) • (resGraph D hlam x).ofLp.1) v.ofLp.1
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    nlinarith
  have heq := formRes_eq_of_variational D hnu ((lam - nu) • formRes D hlam x) w hw hvar
  rwa [map_smul] at heq

lemma formRes_commute (D : ClosedFormData H K) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    Commute (formRes D hlam) (formRes D hnu) := by
  by_cases h : lam = nu
  · subst h; exact Commute.refl _
  · have hne : lam - nu ≠ 0 := sub_ne_zero.2 h
    ext x
    have h1 := formRes_first_id D hlam hnu x
    have h2 := formRes_first_id D hnu hlam x
    have hsum : (lam - nu) • (formRes D hnu (formRes D hlam x) -
        formRes D hlam (formRes D hnu x)) = 0 := by
      rw [smul_sub, h1]
      have h2' : (lam - nu) • formRes D hlam (formRes D hnu x) =
          -(nu - lam) • formRes D hlam (formRes D hnu x) := by
        congr 1; ring
      rw [h2', neg_smul, h2]; abel
    exact (sub_eq_zero.1 ((smul_eq_zero.1 hsum).resolve_left hne)).symm

lemma formRes_core (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) {phi psi : H}
    (hp : (phi, psi) ∈ D.core) :
    formRes D hlam phi = phi - lam • formRes D hlam psi := by
  obtain ⟨k, hk_mem, hk_eq⟩ := D.core_mem (phi, psi) hp
  let u : WithLp 2 (H × K) := WithLp.toLp 2 (phi, k) - lam • resGraph D hlam psi
  have hu : u ∈ D.graph :=
    D.graph.sub_mem hk_mem (D.graph.smul_mem lam (resGraph_mem D hlam psi))
  refine formRes_eq_of_variational D hlam phi u hu fun v hv => ?_
  have h1 : inner ℝ k v.ofLp.2 = inner ℝ psi v.ofLp.1 := hk_eq v hv
  have h2 := resGraph_eq D hlam psi v hv
  change inner ℝ (phi - lam • (resGraph D hlam psi).ofLp.1) v.ofLp.1 +
    lam * inner ℝ (k - lam • (resGraph D hlam psi).ofLp.2) v.ofLp.2 = inner ℝ phi v.ofLp.1
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  nlinarith

lemma formRes_tendsto_id (D : ClosedFormData H K) (x : H) :
    Tendsto (fun lam : ℝ => if h : 0 < lam then formRes D h x else x) (𝓝[>] 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (D.core_dense x) (eps / 3) (by linarith)
  rcases hy with ⟨⟨phi, psi⟩, hp, rfl⟩
  have hpos : (0 : ℝ) < eps / (3 * (‖psi‖ + 1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with lam hlam
  rw [dif_pos hlam.1, dist_eq_norm]
  have hphi : ‖formRes D hlam.1 phi - phi‖ ≤ lam * ‖psi‖ := by
    rw [formRes_core D hlam.1 hp, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hlam.1.le]
    exact mul_le_mul_of_nonneg_left
      ((formRes D hlam.1).le_opNorm psi |>.trans
        (mul_le_of_le_one_left (norm_nonneg _) (formRes_opNorm_le D hlam.1)))
      hlam.1.le
  have hphi' : lam * ‖psi‖ < eps / 3 := by
    calc lam * ‖psi‖ ≤ lam * (‖psi‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam.1.le
      _ < (eps / (3 * (‖psi‖ + 1))) * (‖psi‖ + 1) :=
          mul_lt_mul_of_pos_right hlam.2 (by positivity)
      _ = eps / 3 := by field_simp [show ‖psi‖ + 1 ≠ 0 by positivity]
  have hdiff : ‖formRes D hlam.1 (x - phi)‖ ≤ ‖x - phi‖ :=
    ((formRes D hlam.1).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (formRes_opNorm_le D hlam.1))
  rw [dist_eq_norm] at hxy
  calc ‖formRes D hlam.1 x - x‖
      = ‖formRes D hlam.1 (x - phi) + (formRes D hlam.1 phi - phi) + (phi - x)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖formRes D hlam.1 (x - phi)‖ + ‖formRes D hlam.1 phi - phi‖ + ‖phi - x‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < eps := by rw [norm_sub_rev phi x]; linarith

def yosidaGen (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) : H →L[ℝ] H :=
  lam⁻¹ • (ContinuousLinearMap.id ℝ H - formRes D hlam)

def yosidaExp (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : H →L[ℝ] H :=
  NormedSpace.exp ((-t) • yosidaGen D hlam)

lemma yosidaExp_eq_smul (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    yosidaExp D hlam t =
      Real.exp (-t / lam) • NormedSpace.exp ((t / lam) • formRes D hlam) := by
  unfold yosidaExp yosidaGen
  have hsplit : (-t) • (lam⁻¹ • (ContinuousLinearMap.id ℝ H - formRes D hlam)) =
      (-t / lam) • ContinuousLinearMap.id ℝ H + (t / lam) • formRes D hlam := by
    ext x; simp [div_eq_mul_inv, smul_sub]; ring_nf; module
  rw [hsplit]
  have hcomm : Commute ((-t / lam) • ContinuousLinearMap.id ℝ H)
      ((t / lam) • formRes D hlam) :=
    ((Commute.one_left (formRes D hlam)).smul_left (-t / lam)).smul_right (t / lam)
  rw [clm_exp_add_of_commute hcomm]
  have hid : NormedSpace.exp ((-t / lam) • (1 : H →L[ℝ] H)) =
      Real.exp (-t / lam) • (1 : H →L[ℝ] H) := by
    have h1 := clm_hasSum_exp ((-t / lam) • (1 : H →L[ℝ] H))
    have hexp : HasSum (fun m : ℕ => ((-t / lam) ^ m / (m.factorial : ℝ)))
        (Real.exp (-t / lam)) := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (NormedSpace.expSeries_div_summable (-t / lam)).hasSum
    have h2 : HasSum (fun m : ℕ => ((-t / lam) ^ m / (m.factorial : ℝ)) • (1 : H →L[ℝ] H))
        (Real.exp (-t / lam) • (1 : H →L[ℝ] H)) := hexp.smul_const _
    refine h1.unique (h2.congr_fun fun m => ?_)
    rw [smul_pow, one_pow, smul_smul, mul_comm, ← div_eq_mul_inv]
  change NormedSpace.exp ((-t / lam) • (1 : H →L[ℝ] H)) * _ = _
  rw [hid, smul_mul_assoc, one_mul]

lemma yosidaExp_opNorm_le (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) {t : ℝ}
    (ht : 0 ≤ t) : ‖yosidaExp D hlam t‖ ≤ 1 := by
  rw [yosidaExp_eq_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-t / lam) * ‖NormedSpace.exp ((t / lam) • formRes D hlam)‖
      ≤ Real.exp (-t / lam) * Real.exp ‖(t / lam) • formRes D hlam‖ :=
        mul_le_mul_of_nonneg_left (clm_norm_exp_le _)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-t / lam) * Real.exp (t / lam) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht hlam.le)]
        exact mul_le_of_le_one_right (div_nonneg ht hlam.le) (formRes_opNorm_le D hlam)
    _ = 1 := by rw [← Real.exp_add]; simp [neg_div]

lemma yosidaExp_zero (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) :
    yosidaExp D hlam 0 = ContinuousLinearMap.id ℝ H := by
  simp [yosidaExp, NormedSpace.exp_zero]; rfl

lemma yosidaExp_add (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) :
    yosidaExp D hlam (s + t) = (yosidaExp D hlam s).comp (yosidaExp D hlam t) := by
  unfold yosidaExp
  have h : (-(s + t)) • yosidaGen D hlam =
      (-s) • yosidaGen D hlam + (-t) • yosidaGen D hlam := by
    rw [neg_add, add_smul]
  rw [h, clm_exp_add_of_commute
    (((Commute.refl _).smul_left (-s)).smul_right (-t))]
  rfl

lemma yosidaExp_selfAdjoint (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (t : ℝ)
    (x y : H) : inner ℝ (yosidaExp D hlam t x) y = inner ℝ x (yosidaExp D hlam t y) := by
  let A := (-t) • yosidaGen D hlam
  have hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v) := fun u v => by
    simp only [A, yosidaGen, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, RCLike.conj_to_real, formRes_selfAdjoint D hlam u v]
  have hpow : ∀ m : ℕ, ∀ u v, inner ℝ ((A ^ m) u) v = inner ℝ u ((A ^ m) v) := by
    intro m; induction m with
    | zero => intro u v; rfl
    | succ m ih =>
      intro u v
      rw [pow_succ', mul_apply_eq_comp, hA, ih, ← pow_succ', pow_succ, mul_apply_eq_comp]
  have hsum := clm_hasSum_exp A
  have h1 : HasSum (fun m : ℕ => inner ℝ (((m.factorial : ℝ)⁻¹ • (A ^ m)) x) y)
      (inner ℝ (NormedSpace.exp A x) y) :=
    (hsum.map (ContinuousLinearMap.apply ℝ H x)
      (ContinuousLinearMap.apply ℝ H x).continuous).map
      ((innerSL ℝ).flip y) ((innerSL ℝ).flip y).continuous
  have h2 : HasSum (fun m : ℕ => inner ℝ x (((m.factorial : ℝ)⁻¹ • (A ^ m)) y))
      (inner ℝ x (NormedSpace.exp A y)) :=
    (hsum.map (ContinuousLinearMap.apply ℝ H y)
      (ContinuousLinearMap.apply ℝ H y).continuous).map
      (innerSL ℝ x) (innerSL ℝ x).continuous
  have hterm : ∀ m : ℕ, inner ℝ (((m.factorial : ℝ)⁻¹ • (A ^ m)) x) y =
      inner ℝ x (((m.factorial : ℝ)⁻¹ • (A ^ m)) y) := fun m => by
    simp only [smul_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hpow m x y]
  exact h1.unique (h2.congr_fun fun m => hterm m)

lemma yosidaExp_hasDerivAt (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (yosidaExp D hlam) (-(yosidaGen D hlam).comp (yosidaExp D hlam s)) s :=
  clm_hasDerivAt_exp (yosidaGen D hlam) s

lemma yosidaGen_commute (D : ClosedFormData H K) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    Commute (yosidaGen D hlam) (yosidaGen D hnu) := by
  unfold yosidaGen
  exact (((Commute.one_left _).sub_left
    ((Commute.one_right _).sub_right (formRes_commute D hlam hnu))).smul_left _).smul_right _

lemma yosidaGen_commute_exp (D : ClosedFormData H K) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (t : ℝ) :
    Commute (yosidaGen D hlam) (yosidaExp D hnu t) :=
  ((yosidaGen_commute D hlam hnu).smul_right (-t)).exp_right

lemma yosidaExp_diff_le (D : ClosedFormData H K) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖yosidaExp D hlam t x - yosidaExp D hnu t x‖ ≤
      t * ‖yosidaGen D hlam x - yosidaGen D hnu x‖ := by
  let F : ℝ → H := fun s => yosidaExp D hlam s (yosidaExp D hnu (t - s) x)
  let F' : ℝ → H := fun s =>
    (yosidaExp D hlam s) ((yosidaExp D hnu (t - s))
      (yosidaGen D hnu x - yosidaGen D hlam x))
  have hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s => by
    have hd1 := yosidaExp_hasDerivAt D hlam s
    have hd2 : HasDerivAt (fun r => yosidaExp D hnu (t - r))
        ((yosidaGen D hnu).comp (yosidaExp D hnu (t - s))) s := by
      have h0 := HasDerivAt.scomp s (yosidaExp_hasDerivAt D hnu (t - s))
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      simp only [zero_sub, neg_smul, one_smul, neg_neg] at h0
      exact h0
    have hprod : HasDerivAt (fun r => (yosidaExp D hlam r).comp (yosidaExp D hnu (t - r)))
        ((-(yosidaGen D hlam).comp (yosidaExp D hlam s)).comp (yosidaExp D hnu (t - s)) +
          (yosidaExp D hlam s).comp ((yosidaGen D hnu).comp (yosidaExp D hnu (t - s)))) s :=
      hd1.clm_comp hd2
    have happ := hprod.clm_apply (hasDerivAt_const s x)
    simp only [map_zero, add_zero, add_apply, ContinuousLinearMap.comp_apply,
      neg_apply] at happ
    convert happ using 1
    dsimp only [F']
    rw [map_sub, map_sub]
    have hc1 : yosidaGen D hlam (yosidaExp D hlam s (yosidaExp D hnu (t - s) x)) =
        yosidaExp D hlam s (yosidaExp D hnu (t - s) (yosidaGen D hlam x)) := by
      have h1 := congr_arg (fun T : H →L[ℝ] H => T (yosidaExp D hnu (t - s) x))
        (yosidaGen_commute_exp D hlam hlam s).eq
      have h2 := congr_arg (fun T : H →L[ℝ] H => yosidaExp D hlam s (T x))
        (yosidaGen_commute_exp D hlam hnu (t - s)).eq
      exact h1.trans h2
    have hc2 : yosidaGen D hnu (yosidaExp D hnu (t - s) x) =
        yosidaExp D hnu (t - s) (yosidaGen D hnu x) :=
      congr_arg (fun T : H →L[ℝ] H => T x) (yosidaGen_commute_exp D hnu hnu (t - s)).eq
    rw [hc1, hc2]; abel
  have hnorm : ∀ s ∈ Set.Icc 0 t, ‖F' s‖ ≤ ‖yosidaGen D hlam x - yosidaGen D hnu x‖ := by
    intro s hs
    dsimp only [F']
    have h1 := yosidaExp_opNorm_le D hlam hs.1
    have h2 := yosidaExp_opNorm_le D hnu (sub_nonneg.2 hs.2)
    calc ‖yosidaExp D hlam s (yosidaExp D hnu (t - s)
            (yosidaGen D hnu x - yosidaGen D hlam x))‖
        ≤ ‖yosidaExp D hnu (t - s) (yosidaGen D hnu x - yosidaGen D hlam x)‖ :=
          ((yosidaExp D hlam s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)
      _ ≤ ‖yosidaGen D hnu x - yosidaGen D hlam x‖ :=
          ((yosidaExp D hnu (t - s)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h2)
      _ = ‖yosidaGen D hlam x - yosidaGen D hnu x‖ := norm_sub_rev _ _
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (s := Set.Icc 0 t)
    (fun s hs => (hderiv s).hasDerivWithinAt) hnorm (convex_Icc 0 t)
    (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
  have hFt : F t = yosidaExp D hlam t x := by
    simp [F, yosidaExp_zero]
  have hF0 : F 0 = yosidaExp D hnu t x := by
    simp [F, yosidaExp_zero]
  rw [hFt, hF0, Real.norm_of_nonneg (sub_nonneg.2 ht), sub_zero, mul_comm] at hmv
  exact hmv

lemma yosidaGen_core (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam) {phi psi : H}
    (hp : (phi, psi) ∈ D.core) :
    yosidaGen D hlam phi = formRes D hlam psi := by
  simp only [yosidaGen, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, formRes_core D hlam hp, sub_sub_cancel,
    inv_smul_smul₀ hlam.ne']

lemma yosidaExp_converges (D : ClosedFormData H K) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ∃ y : H, Tendsto
      (fun lam : ℝ => if h : 0 < lam then yosidaExp D h t x else x) (𝓝[>] 0) (𝓝 y) := by
  refine cauchy_map_iff_exists_tendsto.1 ?_
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun eps heps => ?_⟩
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (D.core_dense x) (eps / 4) (by linarith)
  rcases hz with ⟨⟨phi, psi⟩, hp, rfl⟩
  rw [dist_eq_norm] at hxz
  have htend := formRes_tendsto_id D psi
  rw [Metric.tendsto_nhds] at htend
  have hrad : (0 : ℝ) < eps / (4 * (t + 1)) := by positivity
  have hev := htend (eps / (4 * (t + 1))) hrad
  refine ⟨(fun lam : ℝ => if h : 0 < lam then yosidaExp D h t x else x) ''
    ({lam | dist (if h : 0 < lam then formRes D h psi else psi) psi < eps / (4 * (t + 1))} ∩
      Set.Ioi 0),
    Filter.image_mem_map (Filter.inter_mem hev self_mem_nhdsWithin), ?_⟩
  rintro _ ⟨lam, ⟨hlam_psi, hlam_pos⟩, rfl⟩ _ ⟨nu, ⟨hnu_psi, hnu_pos⟩, rfl⟩
  change 0 < lam at hlam_pos
  change 0 < nu at hnu_pos
  change dist _ _ < _ at hlam_psi hnu_psi
  simp only [dif_pos hlam_pos] at hlam_psi ⊢
  simp only [dif_pos hnu_pos] at hnu_psi ⊢
  rw [dist_eq_norm] at hlam_psi hnu_psi ⊢
  have hphi : ‖yosidaExp D hlam_pos t phi - yosidaExp D hnu_pos t phi‖ < eps / 2 := by
    have h1 := yosidaExp_diff_le D hlam_pos hnu_pos ht phi
    rw [yosidaGen_core D hlam_pos hp, yosidaGen_core D hnu_pos hp] at h1
    have h2 : ‖formRes D hlam_pos psi - formRes D hnu_pos psi‖ <
        2 * (eps / (4 * (t + 1))) := by
      calc ‖formRes D hlam_pos psi - formRes D hnu_pos psi‖
          ≤ ‖formRes D hlam_pos psi - psi‖ + ‖formRes D hnu_pos psi - psi‖ := by
            have h0 := norm_add_le (formRes D hlam_pos psi - psi) (psi - formRes D hnu_pos psi)
            rwa [sub_add_sub_cancel, norm_sub_rev psi] at h0
        _ < 2 * (eps / (4 * (t + 1))) := by linarith
    calc ‖yosidaExp D hlam_pos t phi - yosidaExp D hnu_pos t phi‖
        ≤ (t + 1) * ‖formRes D hlam_pos psi - formRes D hnu_pos psi‖ :=
          h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ < (t + 1) * (2 * (eps / (4 * (t + 1)))) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = eps / 2 := by field_simp [show t + 1 ≠ 0 by positivity]; ring
  have hxl : ‖yosidaExp D hlam_pos t (x - phi)‖ ≤ ‖x - phi‖ :=
    ((yosidaExp D hlam_pos t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (yosidaExp_opNorm_le D hlam_pos ht))
  have hxn : ‖yosidaExp D hnu_pos t (x - phi)‖ ≤ ‖x - phi‖ :=
    ((yosidaExp D hnu_pos t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (yosidaExp_opNorm_le D hnu_pos ht))
  calc ‖yosidaExp D hlam_pos t x - yosidaExp D hnu_pos t x‖
      = ‖yosidaExp D hlam_pos t (x - phi) +
          (yosidaExp D hlam_pos t phi - yosidaExp D hnu_pos t phi) -
          yosidaExp D hnu_pos t (x - phi)‖ := by
        rw [map_sub, map_sub]; abel_nf
    _ ≤ ‖yosidaExp D hlam_pos t (x - phi)‖ +
          ‖yosidaExp D hlam_pos t phi - yosidaExp D hnu_pos t phi‖ +
          ‖yosidaExp D hnu_pos t (x - phi)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < eps := by linarith

def formSemigroupFun (D : ClosedFormData H K) (t : ℝ) (x : H) : H :=
  if ht : 0 ≤ t then (yosidaExp_converges D ht x).choose else x

lemma yosidaExp_tendsto (D : ClosedFormData H K) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    Tendsto (fun lam : ℝ => if h : 0 < lam then yosidaExp D h t x else x)
      (𝓝[>] 0) (𝓝 (formSemigroupFun D t x)) := by
  simp only [formSemigroupFun, dif_pos ht]
  exact (yosidaExp_converges D ht x).choose_spec

def formSemigroup (D : ClosedFormData H K) (t : ℝ) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := formSemigroupFun D t
      map_add' := fun x y => by
        by_cases ht : 0 ≤ t
        · refine tendsto_nhds_unique (yosidaExp_tendsto D ht (x + y)) ?_
          refine ((yosidaExp_tendsto D ht x).add (yosidaExp_tendsto D ht y)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
          simp [dif_pos hlam]
        · simp [formSemigroupFun, dif_neg ht]
      map_smul' := fun c x => by
        by_cases ht : 0 ≤ t
        · refine tendsto_nhds_unique (yosidaExp_tendsto D ht (c • x)) ?_
          refine ((yosidaExp_tendsto D ht x).const_smul c).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
          simp [dif_pos hlam]
        · simp [formSemigroupFun, dif_neg ht] }
    1 (fun x => by
      rw [one_mul]
      by_cases ht : 0 ≤ t
      · refine le_of_tendsto (yosidaExp_tendsto D ht x).norm ?_
        filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
        rw [dif_pos hlam]
        exact ((yosidaExp D hlam t).le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg x) (yosidaExp_opNorm_le D hlam ht))
      · simp [formSemigroupFun, dif_neg ht])

lemma formSemigroup_opNorm_le (D : ClosedFormData H K) (t : ℝ) :
    ‖formSemigroup D t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma formSemigroup_zero (D : ClosedFormData H K) :
    formSemigroup D 0 = ContinuousLinearMap.id ℝ H := by
  ext x
  refine tendsto_nhds_unique (yosidaExp_tendsto D le_rfl x) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  simp [dif_pos hlam, yosidaExp_zero]

lemma formSemigroup_add (D : ClosedFormData H K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    formSemigroup D (s + t) = (formSemigroup D s).comp (formSemigroup D t) := by
  ext x
  change formSemigroupFun D (s + t) x = formSemigroup D s (formSemigroupFun D t x)
  have h1 := yosidaExp_tendsto D (add_nonneg hs ht) x
  have h2 := yosidaExp_tendsto D hs (formSemigroupFun D t x)
  have h3 := yosidaExp_tendsto D ht x
  refine tendsto_nhds_unique h1 ?_
  rw [Metric.tendsto_nhds] at h2 h3 ⊢
  intro eps heps
  filter_upwards [h2 (eps / 2) (half_pos heps), h3 (eps / 2) (half_pos heps),
    self_mem_nhdsWithin] with lam hl2 hl3 (hlam : 0 < lam)
  simp only [dif_pos hlam, dist_eq_norm] at hl2 hl3 ⊢
  rw [yosidaExp_add D hlam s t, ContinuousLinearMap.comp_apply]
  have hle : ‖yosidaExp D hlam s (yosidaExp D hlam t x - formSemigroupFun D t x)‖ ≤
      ‖yosidaExp D hlam t x - formSemigroupFun D t x‖ :=
    ((yosidaExp D hlam s).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (yosidaExp_opNorm_le D hlam hs))
  calc ‖yosidaExp D hlam s (yosidaExp D hlam t x) -
          formSemigroup D s (formSemigroupFun D t x)‖
      ≤ ‖yosidaExp D hlam s (yosidaExp D hlam t x - formSemigroupFun D t x)‖ +
          ‖yosidaExp D hlam s (formSemigroupFun D t x) -
            formSemigroupFun D s (formSemigroupFun D t x)‖ := by
        have htri := norm_add_le
          (yosidaExp D hlam s (yosidaExp D hlam t x) - yosidaExp D hlam s (formSemigroupFun D t x))
          (yosidaExp D hlam s (formSemigroupFun D t x) - formSemigroupFun D s (formSemigroupFun D t x))
        rw [sub_add_sub_cancel, ← map_sub] at htri
        exact htri
    _ < eps := by linarith

lemma formSemigroup_selfAdjoint (D : ClosedFormData H K) {t : ℝ} (ht : 0 ≤ t) (x y : H) :
    inner ℝ (formSemigroup D t x) y = inner ℝ x (formSemigroup D t y) := by
  have h1 : Tendsto
      (fun lam : ℝ => inner ℝ (if h : 0 < lam then yosidaExp D h t x else x) y)
      (𝓝[>] 0) (𝓝 (inner ℝ (formSemigroup D t x) y)) :=
    (yosidaExp_tendsto D ht x).inner tendsto_const_nhds
  have h2 : Tendsto
      (fun lam : ℝ => inner ℝ x (if h : 0 < lam then yosidaExp D h t y else y))
      (𝓝[>] 0) (𝓝 (inner ℝ x (formSemigroup D t y))) :=
    tendsto_const_nhds.inner (yosidaExp_tendsto D ht y)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  simp [dif_pos hlam, yosidaExp_selfAdjoint D hlam t x y]

lemma yosidaExp_lip_core (D : ClosedFormData H K) {lam : ℝ} (hlam : 0 < lam)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {phi psi : H} (hp : (phi, psi) ∈ D.core) :
    ‖yosidaExp D hlam t phi - yosidaExp D hlam s phi‖ ≤ |t - s| * ‖psi‖ := by
  have hnorm : ∀ r ∈ Set.uIcc s t,
      ‖(-(yosidaGen D hlam).comp (yosidaExp D hlam r)) phi‖ ≤ ‖psi‖ := fun r hr => by
    have hr0 : 0 ≤ r := (le_min hs ht).trans hr.1
    have hce : yosidaGen D hlam (yosidaExp D hlam r phi) =
        yosidaExp D hlam r (yosidaGen D hlam phi) :=
      congr_arg (fun T : H →L[ℝ] H => T phi) (yosidaGen_commute_exp D hlam hlam r).eq
    rw [neg_apply, norm_neg, ContinuousLinearMap.comp_apply, hce, yosidaGen_core D hlam hp]
    calc ‖yosidaExp D hlam r (formRes D hlam psi)‖
        ≤ ‖formRes D hlam psi‖ :=
          ((yosidaExp D hlam r).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (yosidaExp_opNorm_le D hlam hr0))
      _ ≤ ‖psi‖ :=
          ((formRes D hlam).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (formRes_opNorm_le D hlam))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => yosidaExp D hlam r phi)
    (f' := fun r => (-(yosidaGen D hlam).comp (yosidaExp D hlam r)) phi)
    (s := Set.uIcc s t)
    (fun r _ => ((yosidaExp_hasDerivAt D hlam r).clm_apply
      (hasDerivAt_const r phi)).hasDerivWithinAt.congr_deriv (by simp))
    hnorm (convex_uIcc s t) Set.left_mem_uIcc Set.right_mem_uIcc
  rwa [Real.norm_eq_abs, mul_comm] at hmv

lemma formSemigroup_continuousOn (D : ClosedFormData H K) (x : H) :
    ContinuousOn (fun t => formSemigroup D t x) (Set.Ici 0) := by
  intro s (hs : 0 ≤ s)
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (D.core_dense x) (eps / 3) (by linarith)
  rcases hz with ⟨⟨phi, psi⟩, hp, rfl⟩
  rw [dist_eq_norm] at hxz
  refine ⟨eps / (3 * (‖psi‖ + 1)), by positivity, fun t (ht : 0 ≤ t) hts => ?_⟩
  rw [Real.dist_eq] at hts
  have hlip : ‖formSemigroup D t phi - formSemigroup D s phi‖ ≤ |t - s| * ‖psi‖ := by
    refine le_of_tendsto ((yosidaExp_tendsto D ht phi).sub (yosidaExp_tendsto D hs phi)).norm ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    simp only [dif_pos hlam]
    exact yosidaExp_lip_core D hlam hs ht hp
  have hlt : |t - s| * ‖psi‖ < eps / 3 := by
    calc |t - s| * ‖psi‖ ≤ |t - s| * (‖psi‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (eps / (3 * (‖psi‖ + 1))) * (‖psi‖ + 1) :=
          mul_lt_mul_of_pos_right hts (by positivity)
      _ = eps / 3 := by field_simp [show ‖psi‖ + 1 ≠ 0 by positivity]
  have h1 : ‖formSemigroup D t (x - phi)‖ ≤ ‖x - phi‖ :=
    ((formSemigroup D t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (formSemigroup_opNorm_le D t))
  have h2 : ‖formSemigroup D s (x - phi)‖ ≤ ‖x - phi‖ :=
    ((formSemigroup D s).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (formSemigroup_opNorm_le D s))
  rw [dist_eq_norm]
  calc ‖formSemigroup D t x - formSemigroup D s x‖
      = ‖formSemigroup D t (x - phi) + (formSemigroup D t phi - formSemigroup D s phi) -
          formSemigroup D s (x - phi)‖ := by rw [map_sub, map_sub]; abel_nf
    _ ≤ ‖formSemigroup D t (x - phi)‖ + ‖formSemigroup D t phi - formSemigroup D s phi‖ +
          ‖formSemigroup D s (x - phi)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < eps := by linarith

lemma formSemigroup_generator (D : ClosedFormData H K) (x : H) {phi psi : H}
    (hp : (phi, psi) ∈ D.core) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ (formSemigroup D t x) phi - inner ℝ x phi =
      - ∫ s in (0 : ℝ)..t, inner ℝ (formSemigroup D s x) psi := by
  have hlam_eq : ∀ {lam : ℝ} (hlam : 0 < lam),
      inner ℝ (yosidaExp D hlam t x) phi - inner ℝ x phi =
        - ∫ s in (0 : ℝ)..t, inner ℝ (yosidaExp D hlam s x) (formRes D hlam psi) := by
    intro lam hlam
    let g : ℝ → ℝ := fun s => inner ℝ x (yosidaExp D hlam s phi)
    have hg' : ∀ s : ℝ, HasDerivAt g
        (- inner ℝ (yosidaExp D hlam s x) (formRes D hlam psi)) s := fun s => by
      have hd : HasDerivAt (fun r => yosidaExp D hlam r phi)
          (- yosidaExp D hlam s (formRes D hlam psi)) s := by
        have h0 := (yosidaExp_hasDerivAt D hlam s).clm_apply (hasDerivAt_const s phi)
        simp only [map_zero, add_zero, neg_apply, ContinuousLinearMap.comp_apply] at h0
        have hce : yosidaGen D hlam (yosidaExp D hlam s phi) =
            yosidaExp D hlam s (yosidaGen D hlam phi) :=
          congr_arg (fun T : H →L[ℝ] H => T phi) (yosidaGen_commute_exp D hlam hlam s).eq
        rwa [hce, yosidaGen_core D hlam hp] at h0
      have hi := (hasDerivAt_const s x).inner ℝ hd
      simpa [inner_neg_right, yosidaExp_selfAdjoint D hlam s x] using hi
    have hcont : Continuous (fun s => - inner ℝ (yosidaExp D hlam s x) (formRes D hlam psi)) := by
      have hc : Continuous (yosidaExp D hlam) := continuous_iff_continuousAt.2 fun s =>
        (yosidaExp_hasDerivAt D hlam s).continuousAt
      exact ((hc.clm_apply continuous_const).inner continuous_const).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hg' s) (hcont.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg] at hftc
    simp only [g, yosidaExp_zero, ContinuousLinearMap.id_apply,
      ← yosidaExp_selfAdjoint D hlam t x phi] at hftc
    exact hftc.symm
  let lamSeq : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hpos : ∀ m, 0 < lamSeq m := fun m => by unfold lamSeq; positivity
  have htend0 : Tendsto lamSeq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hpos)
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs : Tendsto
      (fun m : ℕ => inner ℝ (yosidaExp D (hpos m) t x) phi - inner ℝ x phi)
      atTop (𝓝 (inner ℝ (formSemigroup D t x) phi - inner ℝ x phi)) := by
    have h1 : Tendsto (fun m : ℕ => inner ℝ (if h : 0 < lamSeq m then yosidaExp D h t x else x) phi)
        atTop (𝓝 (inner ℝ (formSemigroup D t x) phi)) :=
      ((yosidaExp_tendsto D ht x).comp htend0).inner tendsto_const_nhds
    refine (h1.sub tendsto_const_nhds).congr fun m => ?_
    simp [dif_pos (hpos m)]
  have hrhs : Tendsto
      (fun m : ℕ => - ∫ s in (0 : ℝ)..t,
        inner ℝ (yosidaExp D (hpos m) s x) (formRes D (hpos m) psi))
      atTop (𝓝 (- ∫ s in (0 : ℝ)..t, inner ℝ (formSemigroup D s x) psi)) := by
    refine Tendsto.neg ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖x‖ * ‖psi‖) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun m => Continuous.aestronglyMeasurable ?_
      have hc : Continuous (yosidaExp D (hpos m)) := continuous_iff_continuousAt.2 fun s =>
        (yosidaExp_hasDerivAt D (hpos m) s).continuousAt
      exact (hc.clm_apply continuous_const).inner continuous_const
    · refine Eventually.of_forall fun m => Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le ht] at hs
      calc ‖inner ℝ (yosidaExp D (hpos m) s x) (formRes D (hpos m) psi)‖
          ≤ ‖yosidaExp D (hpos m) s x‖ * ‖formRes D (hpos m) psi‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * ‖psi‖ := mul_le_mul
            (((yosidaExp D (hpos m) s).le_opNorm x).trans
              (mul_le_of_le_one_left (norm_nonneg x)
                (yosidaExp_opNorm_le D (hpos m) hs.1.le)))
            (((formRes D (hpos m)).le_opNorm psi).trans
              (mul_le_of_le_one_left (norm_nonneg psi) (formRes_opNorm_le D (hpos m))))
            (norm_nonneg _) (norm_nonneg _)
    · refine Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le ht] at hs
      have ha := (yosidaExp_tendsto D hs.1.le x).comp htend0
      have hb := (formRes_tendsto_id D psi).comp htend0
      exact (ha.inner hb).congr fun m => by simp [dif_pos (hpos m)]
  exact tendsto_nhds_unique hlhs (hrhs.congr fun m => (hlam_eq (hpos m)).symm)

-- Chernov's contraction lemma and implicit Euler convergence (R_{t/m})^m phi -> P_t phi

lemma poisson_abs_le_sqrt (m : ℕ) :
    Real.exp (-(m : ℝ)) * (∑' j : ℕ, ((m : ℝ) ^ j / (j.factorial : ℝ)) * |(j : ℝ) - (m : ℝ)|) ≤
      Real.sqrt (m : ℝ) := by
  let p : ℕ → ℝ := fun j => Real.exp (-(m : ℝ)) * ((m : ℝ) ^ j / (j.factorial : ℝ))
  have hp_nn : ∀ j, 0 ≤ p j := fun j => by dsimp only [p]; positivity
  have hexp : HasSum (fun j : ℕ => (m : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (m : ℝ)) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_summable (m : ℝ)).hasSum
  have hp_sum : HasSum p 1 := by
    simpa [p, ← Real.exp_add] using hexp.mul_left (Real.exp (-(m : ℝ)))
  have h1 : HasSum (fun j : ℕ => (j : ℝ) * ((m : ℝ) ^ j / (j.factorial : ℝ)))
      ((m : ℝ) * Real.exp (m : ℝ)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine (hexp.mul_left (m : ℝ)).congr_fun fun k => ?_
    rw [Nat.factorial_succ, pow_succ']
    push_cast
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]
  have h2 : HasSum (fun j : ℕ => (j : ℝ) * ((j : ℝ) - 1) * ((m : ℝ) ^ j / (j.factorial : ℝ)))
      ((m : ℝ) ^ 2 * Real.exp (m : ℝ)) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul,
      Nat.cast_one, sub_self, mul_zero, add_zero, sub_zero]
    refine (hexp.mul_left ((m : ℝ) ^ 2)).congr_fun fun k => ?_
    rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ', pow_succ']
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hk1, hk2]; ring
  have hvar : HasSum (fun j : ℕ => p j * ((j : ℝ) - (m : ℝ)) ^ 2) (m : ℝ) := by
    have hcomb := (h2.add h1).sub (h1.mul_left (2 * (m : ℝ)))
      |>.add (hexp.mul_left ((m : ℝ) ^ 2))
    have hmul := hcomb.mul_left (Real.exp (-(m : ℝ)))
    have hval : Real.exp (-(m : ℝ)) *
        (((m : ℝ) ^ 2 * Real.exp (m : ℝ) + (m : ℝ) * Real.exp (m : ℝ)) -
          2 * (m : ℝ) * ((m : ℝ) * Real.exp (m : ℝ)) + (m : ℝ) ^ 2 * Real.exp (m : ℝ)) =
        (m : ℝ) := by
      have hring : ((m : ℝ) ^ 2 * Real.exp (m : ℝ) + (m : ℝ) * Real.exp (m : ℝ)) -
          2 * (m : ℝ) * ((m : ℝ) * Real.exp (m : ℝ)) + (m : ℝ) ^ 2 * Real.exp (m : ℝ) =
          (m : ℝ) * Real.exp (m : ℝ) := by ring
      rw [hring, ← mul_assoc, mul_comm (Real.exp _) (m : ℝ), mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hval] at hmul
    exact hmul.congr_fun fun j => by dsimp only [p]; ring
  have hfin : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, p j * |(j : ℝ) - (m : ℝ)|) ≤ Real.sqrt (m : ℝ) := fun N => by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
      (fun j => Real.sqrt (p j)) (fun j => Real.sqrt (p j) * |(j : ℝ) - (m : ℝ)|)
    have hL : (∑ j ∈ Finset.range N, p j * |(j : ℝ) - (m : ℝ)|) =
        ∑ j ∈ Finset.range N, Real.sqrt (p j) * (Real.sqrt (p j) * |(j : ℝ) - (m : ℝ)|) :=
      Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hp_nn j)]
    have hA : (∑ j ∈ Finset.range N, Real.sqrt (p j) ^ 2) ≤ 1 := by
      simp_rw [Real.sq_sqrt (hp_nn _)]
      exact hp_sum.summable.sum_le_tsum _ (fun j _ => hp_nn j) |>.trans_eq hp_sum.tsum_eq
    have hB : (∑ j ∈ Finset.range N, (Real.sqrt (p j) * |(j : ℝ) - (m : ℝ)|) ^ 2) ≤ (m : ℝ) := by
      have hsq : ∀ j, (Real.sqrt (p j) * |(j : ℝ) - (m : ℝ)|) ^ 2 =
          p j * ((j : ℝ) - (m : ℝ)) ^ 2 := fun j => by
        rw [mul_pow, Real.sq_sqrt (hp_nn j), sq_abs]
      simp_rw [hsq]
      exact hvar.summable.sum_le_tsum _ (fun j _ => mul_nonneg (hp_nn j) (sq_nonneg _))
        |>.trans_eq hvar.tsum_eq
    rw [hL]
    refine hcs.trans ?_
    calc _ ≤ Real.sqrt 1 * Real.sqrt (m : ℝ) :=
          mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (m : ℝ) := by simp
  have hsub : Summable (fun j : ℕ => p j * |(j : ℝ) - (m : ℝ)|) := by
    refine (hp_sum.summable.add hvar.summable).of_nonneg_of_le
      (fun j => mul_nonneg (hp_nn j) (abs_nonneg _)) fun j => ?_
    have hle : |(j : ℝ) - (m : ℝ)| ≤ 1 + ((j : ℝ) - (m : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (|(j : ℝ) - (m : ℝ)| - 1), sq_abs ((j : ℝ) - (m : ℝ))]
    calc p j * |(j : ℝ) - (m : ℝ)| ≤ p j * (1 + ((j : ℝ) - (m : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hle (hp_nn j)
      _ = p j + p j * ((j : ℝ) - (m : ℝ)) ^ 2 := by ring
  have htsum : (∑' j : ℕ, p j * |(j : ℝ) - (m : ℝ)|) ≤ Real.sqrt (m : ℝ) :=
    hsub.tsum_le_of_sum_range_le hfin
  have hfactor : Real.exp (-(m : ℝ)) *
      (∑' j : ℕ, ((m : ℝ) ^ j / (j.factorial : ℝ)) * |(j : ℝ) - (m : ℝ)|) =
      ∑' j : ℕ, p j * |(j : ℝ) - (m : ℝ)| := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by dsimp only [p]; ring
  rwa [hfactor]

omit [CompleteSpace H] in
lemma contraction_pow_diff_le (R : H →L[ℝ] H) (hR : ‖R‖ ≤ 1) (x : H) :
    ∀ j m : ℕ, ‖(R ^ j) x - (R ^ m) x‖ ≤ |(j : ℝ) - (m : ℝ)| * ‖R x - x‖ := by
  have hstep : ∀ k : ℕ, ‖(R ^ k) x - x‖ ≤ (k : ℝ) * ‖R x - x‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (R ^ (k + 1)) x - x = R ((R ^ k) x - x) + (R x - x) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub]; abel
      have h2 : ‖R ((R ^ k) x - x)‖ ≤ ‖(R ^ k) x - x‖ :=
        (R.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hR)
      calc ‖(R ^ (k + 1)) x - x‖
          ≤ ‖R ((R ^ k) x - x)‖ + ‖R x - x‖ := by rw [h1]; exact norm_add_le _ _
        _ ≤ ‖(R ^ k) x - x‖ + ‖R x - x‖ := add_le_add_left h2 _
        _ ≤ (k : ℝ) * ‖R x - x‖ + ‖R x - x‖ := add_le_add_left ih _
        _ = ((k + 1 : ℕ) : ℝ) * ‖R x - x‖ := by push_cast; ring
  have hpow_le : ∀ k : ℕ, ∀ y : H, ‖(R ^ k) y‖ ≤ ‖y‖ := by
    intro k; induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y; rw [pow_succ', mul_apply_eq_comp]
      exact (R.le_opNorm ((R ^ k) y)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hR).trans (ih y))
  intro j m
  rcases le_total m j with hmj | hjm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmj
    have heq : (R ^ (m + k)) x - (R ^ m) x = (R ^ m) ((R ^ k) x - x) := by
      rw [pow_add, mul_apply_eq_comp, map_sub]
    have habs : |((m + k : ℕ) : ℝ) - (m : ℝ)| = (k : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [heq, habs]
    exact (hpow_le m _).trans (hstep k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
    have heq : (R ^ (j + k)) x - (R ^ j) x = (R ^ j) ((R ^ k) x - x) := by
      rw [pow_add, mul_apply_eq_comp, map_sub]
    have habs : |(j : ℝ) - ((j + k : ℕ) : ℝ)| = (k : ℝ) := by
      push_cast; rw [show (j : ℝ) - ((j : ℝ) + (k : ℝ)) = -(k : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)]
    rw [norm_sub_rev, heq, habs]
    exact (hpow_le j _).trans (hstep k)

lemma chernov_contraction_le (R : H →L[ℝ] H) (hR : ‖R‖ ≤ 1) (m : ℕ) (x : H) :
    ‖Real.exp (-(m : ℝ)) • (NormedSpace.exp ((m : ℝ) • R) x) - (R ^ m) x‖ ≤
      Real.sqrt (m : ℝ) * ‖R x - x‖ := by
  let p : ℕ → ℝ := fun j => Real.exp (-(m : ℝ)) * ((m : ℝ) ^ j / (j.factorial : ℝ))
  have hp_nn : ∀ j, 0 ≤ p j := fun j => by dsimp only [p]; positivity
  have hexpR : HasSum (fun j : ℕ => ((m : ℝ) ^ j / (j.factorial : ℝ)) • (R ^ j) x)
      (NormedSpace.exp ((m : ℝ) • R) x) := by
    have h0 := clm_hasSum_exp ((m : ℝ) • R)
    refine (h0.map (ContinuousLinearMap.apply ℝ H x)
      (ContinuousLinearMap.apply ℝ H x).continuous).congr_fun fun j => ?_
    simp [smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
  have h1 : HasSum (fun j : ℕ => p j • (R ^ j) x)
      (Real.exp (-(m : ℝ)) • NormedSpace.exp ((m : ℝ) • R) x) := by
    simpa [p, smul_smul] using hexpR.const_smul (Real.exp (-(m : ℝ)))
  have h2 : HasSum (fun j : ℕ => p j • (R ^ m) x) ((R ^ m) x) := by
    have hexp : HasSum (fun j : ℕ => (m : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (m : ℝ)) := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (NormedSpace.expSeries_div_summable (m : ℝ)).hasSum
    have hp1 : HasSum p 1 := by
      simpa [p, ← Real.exp_add] using hexp.mul_left (Real.exp (-(m : ℝ)))
    simpa using hp1.smul_const ((R ^ m) x)
  have hdiff : HasSum (fun j : ℕ => p j • ((R ^ j) x - (R ^ m) x))
      (Real.exp (-(m : ℝ)) • NormedSpace.exp ((m : ℝ) • R) x - (R ^ m) x) := by
    simpa [smul_sub] using h1.sub h2
  have hnorm_sum : Summable (fun j : ℕ => ‖p j • ((R ^ j) x - (R ^ m) x)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => show ‖p j • ((R ^ j) x - (R ^ m) x)‖ ≤ p j * (2 * ‖x‖) by
        rw [norm_smul, Real.norm_of_nonneg (hp_nn j)]
        refine mul_le_mul_of_nonneg_left ?_ (hp_nn j)
        have hpl : ∀ k : ℕ, ‖(R ^ k) x‖ ≤ ‖x‖ := by
          intro k; induction k with
          | zero => exact le_rfl
          | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp]
            exact (R.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans ih)
        have ha := hpl j
        have hb := hpl m
        linarith [norm_sub_le ((R ^ j) x) ((R ^ m) x)])
      (by
        have hexp := (NormedSpace.expSeries_div_summable (m : ℝ)).mul_left
          (Real.exp (-(m : ℝ)))
        exact hexp.mul_right (2 * ‖x‖))
  have hdom : Summable (fun j : ℕ => p j * |(j : ℝ) - (m : ℝ)| * ‖R x - x‖) := by
    have hpb : Summable (fun j : ℕ => p j * ((1 : ℝ) + ((j : ℝ) + (m : ℝ)))) := by
      have hexp := (NormedSpace.expSeries_div_summable (m : ℝ)).mul_left
        (Real.exp (-(m : ℝ)))
      have hj : Summable (fun j : ℕ => p j * (j : ℝ)) := by
        rw [← summable_nat_add_iff 1]
        refine (hexp.mul_right (m : ℝ)).congr fun k => ?_
        dsimp only [p]
        rw [Nat.factorial_succ, pow_succ']; push_cast
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk]
      exact (hexp.add (hj.add (hexp.mul_right (m : ℝ)))).congr fun j => by ring
    refine (hpb.mul_right ‖R x - x‖).of_nonneg_of_le
      (fun j => mul_nonneg (mul_nonneg (hp_nn j) (abs_nonneg _)) (norm_nonneg _)) fun j => ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hp_nn j)) (norm_nonneg _)
    have htri : |(j : ℝ) - (m : ℝ)| ≤ (j : ℝ) + (m : ℝ) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg j), abs_of_nonneg (Nat.cast_nonneg m)]
    linarith
  rw [← hdiff.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  calc (∑' j : ℕ, ‖p j • ((R ^ j) x - (R ^ m) x)‖)
      ≤ ∑' j : ℕ, p j * |(j : ℝ) - (m : ℝ)| * ‖R x - x‖ := by
        refine Summable.tsum_le_tsum (fun j => ?_) hnorm_sum hdom
        rw [norm_smul, Real.norm_of_nonneg (hp_nn j)]
        have hc := mul_le_mul_of_nonneg_left (contraction_pow_diff_le R hR x j m) (hp_nn j)
        rwa [← mul_assoc] at hc
    _ = (Real.exp (-(m : ℝ)) *
          ∑' j : ℕ, ((m : ℝ) ^ j / (j.factorial : ℝ)) * |(j : ℝ) - (m : ℝ)|) * ‖R x - x‖ := by
        rw [tsum_mul_right, ← tsum_mul_left]
        congr 1; exact tsum_congr fun j => by dsimp only [p]; ring
    _ ≤ Real.sqrt (m : ℝ) * ‖R x - x‖ :=
        mul_le_mul_of_nonneg_right (poisson_abs_le_sqrt m) (norm_nonneg _)

lemma formEuler_tendsto_core (D : ClosedFormData H K) {phi psi : H} (hp : (phi, psi) ∈ D.core)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ =>
      if hm : 0 < m then ((formRes D (div_pos ht (Nat.cast_pos.2 hm))) ^ m) phi else phi)
      atTop (𝓝 (formSemigroup D t phi)) := by
  have hstep : Tendsto (fun m : ℕ => t / ((m : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (Eventually.of_forall fun m : ℕ => div_pos ht (by positivity))
  rw [← tendsto_add_atTop_iff_nat 1]
  have hyos : Tendsto
      (fun k : ℕ => yosidaExp D (by positivity : 0 < t / ((k : ℝ) + 1)) t phi)
      atTop (𝓝 (formSemigroup D t phi)) := by
    refine ((yosidaExp_tendsto D ht.le phi).comp hstep).congr fun k => ?_
    have hk : 0 < t / ((k : ℝ) + 1) := by positivity
    simp [Function.comp_apply, dif_pos hk]
  have hdiff : Tendsto (fun k : ℕ =>
      yosidaExp D (by positivity : 0 < t / ((k : ℝ) + 1)) t phi -
        ((formRes D (div_pos ht (Nat.cast_pos.2 (Nat.succ_pos k)))) ^ (k + 1)) phi)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_)
      (show Tendsto (fun k : ℕ => (t * ‖psi‖) / Real.sqrt ((k : ℝ) + 1)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    set m : ℕ := k + 1
    have hm : 0 < m := Nat.succ_pos k
    have hmR : (m : ℝ) = (k : ℝ) + 1 := by push_cast [m]; ring
    have htau : 0 < t / (m : ℝ) := div_pos ht (Nat.cast_pos.2 hm)
    have hdiv : t / (t / (m : ℝ)) = (m : ℝ) := by
      field_simp [ht.ne', (Nat.cast_pos.2 hm : (0 : ℝ) < m).ne']
    have hndiv : -t / (t / (m : ℝ)) = -(m : ℝ) := by rw [neg_div, hdiv]
    have htau' : 0 < t / ((k : ℝ) + 1) := by simpa [hmR] using htau
    have hexp_eq : yosidaExp D htau' t phi =
        Real.exp (-(m : ℝ)) • NormedSpace.exp ((m : ℝ) • formRes D htau) phi := by
      have h1 : yosidaExp D htau t phi =
          Real.exp (-(m : ℝ)) • NormedSpace.exp ((m : ℝ) • formRes D htau) phi := by
        have h0 := yosidaExp_eq_smul D htau t
        rw [hdiv, hndiv] at h0
        simpa [smul_apply] using congr_arg (fun T : H →L[ℝ] H => T phi) h0
      have h2 : yosidaExp D htau' t = yosidaExp D htau t := by
        revert htau'; rw [← hmR]; intro _; rfl
      rwa [h2]
    rw [hexp_eq]
    have hc := chernov_contraction_le (formRes D htau) (formRes_opNorm_le D htau) m phi
    have hr : ‖formRes D htau phi - phi‖ ≤ (t / (m : ℝ)) * ‖psi‖ := by
      rw [formRes_core D htau hp, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg htau.le]
      exact mul_le_mul_of_nonneg_left
        (((formRes D htau).le_opNorm psi).trans
          (mul_le_of_le_one_left (norm_nonneg psi) (formRes_opNorm_le D htau)))
        htau.le
    calc _ ≤ Real.sqrt (m : ℝ) * ((t / (m : ℝ)) * ‖psi‖) :=
          hc.trans (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))
      _ = (t * ‖psi‖) / Real.sqrt ((k : ℝ) + 1) := by
          have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg m)
          rw [← hmR]
          field_simp [hs.ne', (Nat.cast_pos.2 hm : (0 : ℝ) < m).ne']
          rw [sq, hsq]
  have hsub := hyos.sub hdiff
  rw [sub_zero] at hsub
  exact hsub.congr fun k => by simp

end Semigroup

-- Section 3: 1D weighted elliptic resolvent ODE & 3-line discrete subsolution propagation

def RhoValid (rho : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ rho ∧
  (∀ y : ℝ, 1 ≤ rho y) ∧
  (∀ y : ℝ, y ≤ 3 → rho y = 1) ∧
  (∀ a b : ℝ, a ≤ b → (∫ y in a..b, (rho y - 1)) ≤ 1)

lemma rho_pos {rho : ℝ → ℝ} (hr : RhoValid rho) (y : ℝ) : 0 < rho y :=
  lt_of_lt_of_le zero_lt_one (hr.2.1 y)

def muRho (rho : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (rho y))

-- 1D Du Bois-Reymond lemma

def unitBump0 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma unitBump0_integral_pos : 0 < ∫ x : ℝ, (unitBump0 : ℝ → ℝ) x := by
  have hint : Integrable (unitBump0 : ℝ → ℝ) volume :=
    (unitBump0.contDiff (n := (1 : ℕ))).continuous.integrable_of_hasCompactSupport unitBump0.hasCompactSupport
  have h1 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), (unitBump0 : ℝ → ℝ) x = 1 := fun x hx =>
    unitBump0.one_of_mem_closedBall (by
      simp only [unitBump0, Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg hx.1]; exact hx.2)
  have hsub : (1 / 2 : ℝ) = ∫ x in Icc (0 : ℝ) (1 / 2), (unitBump0 : ℝ → ℝ) x := by
    rw [setIntegral_congr_fun measurableSet_Icc h1]; simp
  have hle : (∫ x in Icc (0 : ℝ) (1 / 2), (unitBump0 : ℝ → ℝ) x) ≤
      ∫ x : ℝ, (unitBump0 : ℝ → ℝ) x :=
    setIntegral_le_integral hint (Eventually.of_forall unitBump0.nonneg')
  linarith

def normBump (x : ℝ) : ℝ := (∫ t : ℝ, (unitBump0 : ℝ → ℝ) t)⁻¹ * unitBump0 x

lemma normBump_smooth : ContDiff ℝ ∞ normBump := contDiff_const.mul unitBump0.contDiff

lemma normBump_compact : HasCompactSupport normBump := unitBump0.hasCompactSupport.mul_left

lemma normBump_integral : (∫ x : ℝ, normBump x) = 1 := by
  unfold normBump
  rw [integral_const_mul, inv_mul_cancel₀ unitBump0_integral_pos.ne']

lemma antideriv_zero_mean {eta : ℝ → ℝ} (hs : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (hmean : (∫ x : ℝ, eta x) = 0) :
    ∃ phi : ℝ → ℝ, ContDiff ℝ ∞ phi ∧ HasCompactSupport phi ∧ deriv phi = eta := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  let A : ℝ := -(max R 0 + 1)
  let B : ℝ := max R 0 + 1
  have hsupp : ∀ x : ℝ, x ∉ Ioo A B → eta x = 0 := fun x hx => by
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport eta hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
    have h1 : -max R 0 ≤ x := (neg_le_neg (le_max_left R 0)).trans hmem.1
    have h2 : x ≤ max R 0 := hmem.2.trans (le_max_left R 0)
    exact hx ⟨by dsimp only [A]; linarith, by dsimp only [B]; linarith⟩
  let phi : ℝ → ℝ := fun x => ∫ t in A..x, eta t
  have hderiv : ∀ x, HasDerivAt phi (eta x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable A x)
      (hs.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hs.continuous.continuousAt
  have hdeq : deriv phi = eta := funext fun x => (hderiv x).deriv
  have hsmooth : ContDiff ℝ ∞ phi :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hderiv x).differentiableAt, hdeq.symm ▸ hs⟩
  have hzero_left : ∀ x ≤ A, phi x = 0 := fun x hx => by
    dsimp only [phi]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx, neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
      hsupp t fun h => by linarith [ht.2, h.1]
  have hAB : (∫ t in A..B, eta t) = 0 := by
    have hle : A ≤ B := by dsimp only [A, B]; linarith [le_max_right R 0]
    rw [intervalIntegral.integral_of_le hle, ← hmean]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      hsupp t fun h => ht (Set.mem_Ioc.2 ⟨h.1, h.2.le⟩)
  have hzero_right : ∀ x ≥ B, phi x = 0 := fun x hx => by
    dsimp only [phi]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hs.continuous.intervalIntegrable A B) (hs.continuous.intervalIntegrable B x),
      hAB, zero_add, intervalIntegral.integral_of_le hx]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
      hsupp t fun h => by linarith [ht.1, h.2]
  have hcomp : HasCompactSupport phi := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := A) (b := B)) ?_
    intro x hx
    by_contra hnot
    rcases lt_or_ge x A with hlt | hge
    · exact hx (hzero_left x hlt.le)
    · exact hx (hzero_right x (lt_of_not_ge fun hle => hnot ⟨hge, hle⟩).le)
  exact ⟨phi, hsmooth, hcomp, hdeq⟩

lemma setIntegral_Icc_zero_of_smooth_compact {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hzero : ∀ psi : ℝ → ℝ, ContDiff ℝ ∞ psi → HasCompactSupport psi →
      (∫ x : ℝ, f x * psi x) = 0)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y in Metric.closedBall x r, f y) = 0 := by
  let bk : ℕ → ContDiffBump x := fun k =>
    { rIn := r
      rOut := r + ((k : ℝ) + 1)⁻¹
      rIn_pos := hr
      rIn_lt_rOut := by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity] }
  have hlim : Tendsto (fun k : ℕ => ∫ y : ℝ, f y * (bk k : ℝ → ℝ) y) atTop
      (𝓝 (∫ y : ℝ, (Metric.closedBall x r).indicator f y)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y => (Metric.closedBall x (r + 1)).indicator (fun z => ‖f z‖) y) ?_ ?_ ?_ ?_
    · intro k
      have hint := (hf.integrableOn_isCompact (isCompact_closedBall x (r + 1))).mul_continuousOn
        ((bk k).contDiff (n := (1 : ℕ))).continuous.continuousOn (isCompact_closedBall x (r + 1))
      refine (integrable_indicator_iff measurableSet_closedBall).2 hint |>.1.congr ?_
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ Metric.closedBall x (r + 1)
      · simp [hy]
      · have hnot : y ∉ Function.support (bk k : ℝ → ℝ) := by
          rw [(bk k).support_eq, Metric.mem_ball]; push Not
          rw [Metric.mem_closedBall] at hy; push Not at hy
          have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          dsimp only [bk]; linarith
        simp [hy, Function.notMem_support.1 hnot]
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (hf.integrableOn_isCompact (isCompact_closedBall x (r + 1))).norm
    · intro k; refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ Metric.closedBall x (r + 1)
      · rw [indicator_of_mem hy, norm_mul, Real.norm_of_nonneg ((bk k).nonneg' y)]
        exact mul_le_of_le_one_right (norm_nonneg _) (bk k).le_one
      · have hnot : y ∉ Function.support (bk k : ℝ → ℝ) := by
          rw [(bk k).support_eq, Metric.mem_ball]; push Not
          rw [Metric.mem_closedBall] at hy; push Not at hy
          have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          dsimp only [bk]; linarith
        rw [Function.notMem_support.1 hnot, mul_zero, norm_zero, indicator_of_notMem hy]
    · refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ Metric.closedBall x r
      · rw [indicator_of_mem hy]
        exact tendsto_const_nhds.congr fun k => by
          rw [(bk k).one_of_mem_closedBall hy, mul_one]
      · rw [indicator_of_notMem hy]
        have hgt : r < dist y x := lt_of_not_ge (by rwa [Metric.mem_closedBall] at hy)
        obtain ⟨N, hN⟩ := exists_nat_gt (dist y x - r)⁻¹
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with k hk
        have hnot : y ∉ Function.support (bk k : ℝ → ℝ) := by
          rw [(bk k).support_eq, Metric.mem_ball]; push Not
          have h1 : ((k : ℝ) + 1)⁻¹ ≤ dist y x - r :=
            inv_le_of_inv_le₀ (sub_pos.2 hgt)
              (hN.le.trans (by linarith [show (N : ℝ) ≤ k from Nat.cast_le.2 hk]))
          dsimp only [bk]; linarith
        rw [Function.notMem_support.1 hnot, mul_zero]
  have h0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun k =>
      (hzero (bk k) (bk k).contDiff (bk k).hasCompactSupport).symm)
  rwa [integral_indicator measurableSet_closedBall] at h0

lemma ae_eq_zero_of_smooth_compact_zero {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hzero : ∀ psi : ℝ → ℝ, ContDiff ℝ ∞ psi → HasCompactSupport psi →
      (∫ x : ℝ, f x * psi x) = 0) :
    f =ᵐ[volume] 0 := by
  have hIoc : ∀ a b : ℝ, a < b → (∫ y in Ioc a b, f y) = 0 := fun a b hab => by
    have hmid : Metric.closedBall ((a + b) / 2) ((b - a) / 2) = Icc a b := by
      ext y; simp only [Metric.mem_closedBall, Real.dist_eq, mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← integral_Icc_eq_integral_Ioc, ← hmid]
    exact setIntegral_Icc_zero_of_smooth_compact hf hzero ((a + b) / 2) (by linarith)
  have hIoc' : ∀ a b : ℝ, (∫ y in Ioc a b, f y) = 0 := fun a b => by
    rcases lt_or_ge a b with hab | hba
    · exact hIoc a b hab
    · simp [Ioc_eq_empty_of_le hba]
  have hsub : ∀ N : ℕ, ∀ᵐ y ∂(volume.restrict (Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1))), f y = 0 := by
    intro N
    let A : ℝ := -(N : ℝ) - 1
    let B : ℝ := (N : ℝ) + 1
    let μN : Measure ℝ := volume.restrict (Ioc A B)
    have hfN : Integrable f μN :=
      (hf.integrableOn_isCompact (isCompact_Icc (a := A) (b := B))).mono_set Ioc_subset_Icc_self
    have hgen : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom {s : Set ℝ | ∃ a b : ℝ, s = Ioc a b} := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨a, b, h⟩ => h ▸ measurableSet_Ioc)
      rw [Real.measurableSpace, borel_eq_generateFrom_Ioc (α := ℝ)]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨a, b, -, rfl⟩
      exact ⟨a, b, rfl⟩
    have hpi : IsPiSystem {s : Set ℝ | ∃ a b : ℝ, s = Ioc a b} := by
      rintro _ ⟨a₁, b₁, rfl⟩ _ ⟨a₂, b₂, rfl⟩ -
      exact ⟨max a₁ a₂, min b₁ b₂, Ioc_inter_Ioc⟩
    have hset : ∀ s : Set ℝ, MeasurableSet s → (∫ y in s, f y ∂μN) = 0 := fun s hs => by
      refine MeasurableSpace.induction_on_inter hgen hpi (by simp) ?_ ?_ ?_ s hs
      · rintro _ ⟨a, b, rfl⟩
        rw [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
        exact hIoc' _ _
      · intro t ht htz
        have htot : (∫ y, f y ∂μN) = 0 := hIoc' A B
        have hadd := integral_add_compl ht hfN
        linarith
      · intro g hdisj hgm hgz
        rw [integral_iUnion hgm hdisj hfN.integrableOn]
        simp [hgz]
    exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => hfN.integrableOn) (fun s hs _ => hset s hs)
  have hcov : ∀ᵐ y ∂volume, ∀ N : ℕ, y ∈ Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) → f y = 0 :=
    ae_all_iff.2 fun N => (ae_restrict_iff' measurableSet_Ioc).1 (hsub N)
  filter_upwards [hcov] with y hy
  obtain ⟨N, hN⟩ := exists_nat_gt |y|
  have habs := abs_lt.1 hN
  exact hy N ⟨by linarith, by linarith⟩

lemma du_bois_reymond {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hzero : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      (∫ x : ℝ, f x * deriv phi x) = 0) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  have hint_fnb : Integrable (fun x => f x * normBump x) volume := by
    obtain ⟨R, hR⟩ := normBump_compact.isBounded.subset_closedBall (0 : ℝ)
    have h1 := (hf.integrableOn_isCompact (isCompact_closedBall 0 R)).mul_continuousOn
      normBump_smooth.continuous.continuousOn (isCompact_closedBall 0 R)
    refine ((integrable_indicator_iff measurableSet_closedBall).2 h1).congr ?_
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
    · simp [hx]
    · have hz : normBump x = 0 := by
        by_contra hne; exact hx (hR (subset_tsupport _ hne))
      simp [hx, hz]
  let c : ℝ := ∫ x : ℝ, f x * normBump x
  refine ⟨c, ?_⟩
  have hae : (fun x => f x - c) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_smooth_compact_zero (hf.sub (locallyIntegrable_const c)) ?_
    intro psi hpsi hcomp
    let Ipsi : ℝ := ∫ x : ℝ, psi x
    have hpsi_int : Integrable psi volume :=
      hpsi.continuous.integrable_of_hasCompactSupport hcomp
    have hnb_int : Integrable normBump volume :=
      normBump_smooth.continuous.integrable_of_hasCompactSupport normBump_compact
    let eta : ℝ → ℝ := fun x => psi x - Ipsi * normBump x
    have hmean : (∫ x : ℝ, eta x) = 0 := by
      change (∫ x, (psi x - Ipsi * normBump x)) = 0
      rw [integral_sub hpsi_int (hnb_int.const_mul Ipsi), integral_const_mul,
        normBump_integral, mul_one, sub_self]
    obtain ⟨phi, hphi_s, hphi_c, hphi_d⟩ := antideriv_zero_mean
      (hpsi.sub (contDiff_const.mul normBump_smooth))
      (hcomp.sub (normBump_compact.mul_left)) hmean
    have h0 := hzero phi hphi_s hphi_c
    rw [hphi_d] at h0
    have hfpsi : Integrable (fun x => f x * psi x) volume := by
      obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
      have h1 := (hf.integrableOn_isCompact (isCompact_closedBall 0 R)).mul_continuousOn
        hpsi.continuous.continuousOn (isCompact_closedBall 0 R)
      refine ((integrable_indicator_iff measurableSet_closedBall).2 h1).congr
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
      · simp [hx]
      · have hz : psi x = 0 := by by_contra hne; exact hx (hR (subset_tsupport _ hne))
        simp [hx, hz]
    have hsplit : (∫ x, f x * eta x) = (∫ x, f x * psi x) - c * Ipsi := by
      have heq : (fun x => f x * eta x) = fun x => f x * psi x - Ipsi * (f x * normBump x) := by
        ext x; dsimp only [eta]; ring
      rw [heq, integral_sub hfpsi (hint_fnb.const_mul Ipsi), integral_const_mul]
      dsimp only [c]; ring
    have hlhs : (∫ x, (f x - c) * psi x) = (∫ x, f x * psi x) - c * Ipsi := by
      have heq : (fun x => (f x - c) * psi x) = fun x => f x * psi x - c * psi x := by
        ext x; ring
      rw [heq, integral_sub hfpsi (hpsi_int.const_mul c), integral_const_mul]
    rw [hlhs, ← hsplit, h0]
  filter_upwards [hae] with x hx using sub_eq_zero.1 hx

lemma ibp_antideriv_compact {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ ∞ phi) (hcomp : HasCompactSupport phi) :
    (∫ x : ℝ, (∫ s in (0 : ℝ)..x, g s) * deriv phi x) = - ∫ x : ℝ, g x * phi x := by
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  let A : ℝ := -(max R 0 + 1)
  let B : ℝ := max R 0 + 1
  have hA0 : A ≤ 0 := by dsimp only [A]; linarith [le_max_right R 0]
  have h0B : 0 ≤ B := by dsimp only [B]; linarith [le_max_right R 0]
  have hAB : A ≤ B := hA0.trans h0B
  have hphi_zero : ∀ x, x ∉ Ioo A B → phi x = 0 := fun x hx => by
    by_contra hne
    have hm := hR (subset_tsupport phi hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    exact hx ⟨by dsimp only [A]; linarith [le_max_left R 0],
      by dsimp only [B]; linarith [le_max_left R 0]⟩
  have hdphi_zero : ∀ x, x ∉ Ioo A B → deriv phi x = 0 := fun x hx => by
    by_contra hne
    have hts : tsupport (deriv phi) ⊆ tsupport phi :=
      isClosed_tsupport phi |>.closure_subset_iff.2 fun y hy => by
        by_contra hpy
        have hev : phi =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_iff_exists_mem.2
          ⟨(tsupport phi)ᶜ, (isClosed_tsupport phi).isOpen_compl.mem_nhds hpy,
            fun z hz => Function.notMem_support.1 fun hsz => hz (subset_tsupport phi hsz)⟩
        exact hy (by simpa using hev.deriv_eq)
    have hm : x ∈ Metric.closedBall (0 : ℝ) R := hR (hts (subset_tsupport _ hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    exact hx ⟨by dsimp only [A]; linarith [le_max_left R 0],
      by dsimp only [B]; linarith [le_max_left R 0]⟩
  let G : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, g s
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0
  have hdphi_cont : Continuous (deriv phi) := (hphi.continuous_deriv (by simp))
  have hlhs : (∫ x : ℝ, G x * deriv phi x) = ∫ x in A..B, G x * deriv phi x := by
    rw [intervalIntegral.integral_of_le hAB]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdphi_zero x fun h => hx ⟨h.1, h.2.le⟩, mul_zero]
  have hrhs : (∫ x : ℝ, g x * phi x) = ∫ x in A..B, g x * phi x := by
    rw [intervalIntegral.integral_of_le hAB]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hphi_zero x fun h => hx ⟨h.1, h.2.le⟩, mul_zero]
  rw [hlhs, hrhs]
  have hA0 : A ≤ 0 := by dsimp only [A]; linarith [le_max_right R 0]
  have h0B : 0 ≤ B := by dsimp only [B]; linarith [le_max_right R 0]
  have hphiA : phi A = 0 := hphi_zero A fun h => by linarith [h.1]
  have hphiB : phi B = 0 := hphi_zero B fun h => by linarith [h.2]
  have hgAB : IntegrableOn g (Icc A B) volume := hg.integrableOn_isCompact isCompact_Icc
  have hpos_part : (∫ x in (0 : ℝ)..B, G x * deriv phi x) = - ∫ s in (0 : ℝ)..B, g s * phi s := by
    rw [intervalIntegral.integral_of_le h0B, intervalIntegral.integral_of_le h0B]
    have hgB : IntegrableOn g (Ioc (0 : ℝ) B) volume :=
      hgAB.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hA0 le_rfl))
    have hdB : IntegrableOn (deriv phi) (Ioc (0 : ℝ) B) volume :=
      (hdphi_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hprod_int : Integrable
        (Function.uncurry fun x s : ℝ => if s ≤ x then g s * deriv phi x else 0)
        ((volume.restrict (Ioc (0 : ℝ) B)).prod (volume.restrict (Ioc (0 : ℝ) B))) := by
      have hdom : Integrable (fun p : ℝ × ℝ => ‖deriv phi p.1‖ * ‖g p.2‖)
          ((volume.restrict (Ioc (0 : ℝ) B)).prod (volume.restrict (Ioc (0 : ℝ) B))) :=
        hdB.norm.mul_prod hgB.norm
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun x s : ℝ => if s ≤ x then g s * deriv phi x else 0)
          ((volume.restrict (Ioc (0 : ℝ) B)).prod (volume.restrict (Ioc (0 : ℝ) B))) := by
        have hi : AEStronglyMeasurable
            ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p : ℝ × ℝ => g p.2 * deriv phi p.1)
            ((volume.restrict (Ioc (0 : ℝ) B)).prod (volume.restrict (Ioc (0 : ℝ) B))) :=
          (hgB.aestronglyMeasurable.comp_snd.mul hdB.aestronglyMeasurable.comp_fst).indicator
            (isClosed_le continuous_snd continuous_fst).measurableSet
        exact hi.congr (Eventually.of_forall fun ⟨x, s⟩ => by
          by_cases h : s ≤ x <;> simp [Set.indicator, h])
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      split_ifs
      · rw [norm_mul, mul_comm]
      · rw [norm_zero]; positivity
    have hL : (∫ x in Ioc (0 : ℝ) B, G x * deriv phi x) =
        ∫ x in Ioc (0 : ℝ) B, ∫ s in Ioc (0 : ℝ) B,
          (if s ≤ x then g s * deriv phi x else 0) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      dsimp only [G]
      rw [intervalIntegral.integral_of_le hx.1.le, ← integral_mul_const]
      have heq : (fun s => if s ≤ x then g s * deriv phi x else 0) =
          (Iic x).indicator (fun s => g s * deriv phi x) := by
        ext s; simp [Set.indicator, mem_Iic]
      rw [heq, setIntegral_indicator measurableSet_Iic,
        show Ioc (0 : ℝ) B ∩ Iic x = Ioc 0 x from by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩]
    rw [hL, integral_integral_swap hprod_int, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hae : (fun x => if s ≤ x then g s * deriv phi x else 0) =ᵐ[volume.restrict (Ioc (0 : ℝ) B)]
        (Ioi s).indicator (fun x => g s * deriv phi x) := by
      refine ae_restrict_of_ae ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ s := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      by_cases h : s < x
      · simp [h, h.le]
      · have hnl : ¬ s ≤ x := fun hle => hx (le_antisymm (not_lt.1 h) hle)
        simp [h, hnl]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
      show Ioc (0 : ℝ) B ∩ Ioi s = Ioc s B from by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩,
      integral_const_mul, ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hphi.differentiable (by simp) x).hasDerivAt)
        (hdphi_cont.intervalIntegrable s B),
      hphiB, zero_sub, mul_neg]
  have hneg_part : (∫ x in A..(0 : ℝ), G x * deriv phi x) = - ∫ s in A..(0 : ℝ), g s * phi s := by
    rw [intervalIntegral.integral_of_le hA0, intervalIntegral.integral_of_le hA0]
    have hgA : IntegrableOn g (Ioc A (0 : ℝ)) volume :=
      hgAB.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl h0B))
    have hdA : IntegrableOn (deriv phi) (Ioc A (0 : ℝ)) volume :=
      (hdphi_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hprod_int : Integrable
        (Function.uncurry fun x s : ℝ => if x < s then -(g s * deriv phi x) else 0)
        ((volume.restrict (Ioc A 0)).prod (volume.restrict (Ioc A 0))) := by
      have hdom : Integrable (fun p : ℝ × ℝ => ‖deriv phi p.1‖ * ‖g p.2‖)
          ((volume.restrict (Ioc A 0)).prod (volume.restrict (Ioc A 0))) :=
        hdA.norm.mul_prod hgA.norm
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun x s : ℝ => if x < s then -(g s * deriv phi x) else 0)
          ((volume.restrict (Ioc A 0)).prod (volume.restrict (Ioc A 0))) := by
        have hi : AEStronglyMeasurable
            ({p : ℝ × ℝ | p.1 < p.2}.indicator fun p : ℝ × ℝ => -(g p.2 * deriv phi p.1))
            ((volume.restrict (Ioc A 0)).prod (volume.restrict (Ioc A 0))) :=
          (hgA.aestronglyMeasurable.comp_snd.mul hdA.aestronglyMeasurable.comp_fst).neg.indicator
            (isOpen_lt continuous_fst continuous_snd).measurableSet
        exact hi.congr (Eventually.of_forall fun ⟨x, s⟩ => by
          by_cases h : x < s <;> simp [Set.indicator, h])
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      split_ifs
      · rw [norm_neg, norm_mul, mul_comm]
      · rw [norm_zero]; positivity
    have hL : (∫ x in Ioc A 0, G x * deriv phi x) =
        ∫ x in Ioc A 0, ∫ s in Ioc A 0,
          (if x < s then -(g s * deriv phi x) else 0) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      dsimp only [G]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.2,
        neg_mul, ← integral_mul_const, ← integral_neg]
      have heq : (fun s => if x < s then -(g s * deriv phi x) else 0) =
          (Ioi x).indicator (fun s => -(g s * deriv phi x)) := by
        ext s; simp [Set.indicator, mem_Ioi]
      rw [heq, setIntegral_indicator measurableSet_Ioi,
        show Ioc A (0 : ℝ) ∩ Ioi x = Ioc x 0 from by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩]
    rw [hL, integral_integral_swap hprod_int, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hae : (fun x => if x < s then -(g s * deriv phi x) else 0) =ᵐ[volume.restrict (Ioc A 0)]
        (Iic s).indicator (fun x => -(g s * deriv phi x)) := by
      refine ae_restrict_of_ae ?_
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ s := by rw [ae_iff]; simp
      filter_upwards [hne] with x hx
      by_cases h : x < s
      · simp [h, h.le]
      · have hnl : ¬ x ≤ s := fun hle => hx (le_antisymm hle (not_lt.1 h))
        simp [h, hnl]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Iic,
      show Ioc A (0 : ℝ) ∩ Iic s = Ioc A s from by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩,
      integral_neg, integral_const_mul, ← intervalIntegral.integral_of_le hs.1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hphi.differentiable (by simp) x).hasDerivAt)
        (hdphi_cont.intervalIntegrable A s),
      hphiA, sub_zero]
  have hiG1 : IntervalIntegrable (fun x => G x * deriv phi x) volume A 0 :=
    (hG_cont.mul hdphi_cont).intervalIntegrable A 0
  have hiG2 : IntervalIntegrable (fun x => G x * deriv phi x) volume 0 B :=
    (hG_cont.mul hdphi_cont).intervalIntegrable 0 B
  have hig1 : IntervalIntegrable (fun x => g x * phi x) volume A 0 :=
    ((intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)).mul_continuousOn
      hphi.continuous.continuousOn)
  have hig2 : IntervalIntegrable (fun x => g x * phi x) volume 0 B :=
    ((intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)).mul_continuousOn
      hphi.continuous.continuousOn)
  rw [← intervalIntegral.integral_add_adjacent_intervals hiG1 hiG2,
    ← intervalIntegral.integral_add_adjacent_intervals hig1 hig2,
    hneg_part, hpos_part, neg_add]

-- 1D weighted H^1 space and elliptic resolvent w - τ ρ⁻¹ w'' = g

lemma volume_le_muRho {rho : ℝ → ℝ} (hr : RhoValid rho) :
    (volume : Measure ℝ) ≤ muRho rho := by
  intro s
  rw [muRho, withDensity_apply' _ s]
  calc volume s = ∫⁻ _ in s, (1 : ENNReal) ∂volume := by simp
    _ ≤ ∫⁻ y in s, ENNReal.ofReal (rho y) ∂volume :=
        lintegral_mono fun y => ENNReal.one_le_ofReal.2 (hr.2.1 y)

lemma memLp2_vol_of_muRho {rho : ℝ → ℝ} (hr : RhoValid rho) (u : Lp ℝ 2 (muRho rho)) :
    MemLp (u : ℝ → ℝ) 2 volume :=
  (Lp.memLp u).mono_measure (volume_le_muRho hr)

lemma ae_vol_of_muRho {rho : ℝ → ℝ} (hr : RhoValid rho) {P : ℝ → Prop}
    (h : ∀ᵐ y ∂muRho rho, P y) : ∀ᵐ y ∂volume, P y :=
  Measure.AbsolutelyContinuous.ae_le
    (Measure.absolutelyContinuous_of_le (volume_le_muRho hr)) h

lemma ae_muRho_iff_vol {rho : ℝ → ℝ} (hr : RhoValid rho) {P : ℝ → Prop} :
    (∀ᵐ y ∂muRho rho, P y) ↔ ∀ᵐ y ∂volume, P y := by
  rw [muRho, ae_withDensity_iff hr.1.continuous.measurable.ennreal_ofReal]
  exact eventually_congr (Eventually.of_forall fun y =>
    ⟨fun h => h (ENNReal.ofReal_pos.2 (rho_pos hr y)).ne', fun h _ => h⟩)

lemma integrable_mul_compact_of_memLp2 {u phi : ℝ → ℝ} (hu : MemLp u 2 volume)
    (hphi : Continuous phi) (hcomp : HasCompactSupport phi) :
    Integrable (fun y => u y * phi y) volume :=
  hu.integrable_mul (hphi.memLp_of_hasCompactSupport (μ := volume) (p := 2) hcomp)

lemma inner_lp2_muRho {rho : ℝ → ℝ} (hr : RhoValid rho) (u v : Lp ℝ 2 (muRho rho)) :
    inner ℝ u v = ∫ y : ℝ, u y * v y * rho y := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  change (∫ y : ℝ, (v : ℝ → ℝ) y * (u : ℝ → ℝ) y ∂(volume.withDensity fun y => ENNReal.ofReal (rho y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    hr.1.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (rho_pos hr y).le]
  ring

def h1Space {rho : ℝ → ℝ} (hr : RhoValid rho) (tau : ℝ) :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 (muRho rho) × Lp ℝ 2 (volume : Measure ℝ))) where
  carrier := {z | ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
    (∫ y : ℝ, z.ofLp.1 y * deriv phi y) =
      - (Real.sqrt tau)⁻¹ * ∫ y : ℝ, z.ofLp.2 y * phi y}
  zero_mem' := fun phi _ _ => by
    have h1 : (∫ y : ℝ, ((0 : Lp ℝ 2 (muRho rho)) : ℝ → ℝ) y * deriv phi y) = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [ae_vol_of_muRho hr (Lp.coeFn_zero ℝ 2 (muRho rho))] with y hy
        rw [hy, Pi.zero_apply, zero_mul])
    have h2 : (∫ y : ℝ, ((0 : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) y * phi y) = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y hy
        rw [hy, Pi.zero_apply, zero_mul])
    change (∫ y : ℝ, ((0 : Lp ℝ 2 (muRho rho)) : ℝ → ℝ) y * deriv phi y) =
      -(Real.sqrt tau)⁻¹ * ∫ y : ℝ, ((0 : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) y * phi y
    rw [h1, h2, mul_zero]
  add_mem' := fun {a b} ha hb phi hps hpc => by
    have hdp : Continuous (deriv phi) := (hps.continuous_deriv (by simp))
    have hdpc : HasCompactSupport (deriv phi) := hpc.deriv
    have hL : (∫ y, ((a + b).ofLp.1 : ℝ → ℝ) y * deriv phi y) =
        (∫ y, a.ofLp.1 y * deriv phi y) + ∫ y, b.ofLp.1 y * deriv phi y := by
      rw [← integral_add
        (integrable_mul_compact_of_memLp2 (memLp2_vol_of_muRho hr a.ofLp.1) hdp hdpc)
        (integrable_mul_compact_of_memLp2 (memLp2_vol_of_muRho hr b.ofLp.1) hdp hdpc)]
      refine integral_congr_ae ?_
      filter_upwards [ae_vol_of_muRho hr (Lp.coeFn_add a.ofLp.1 b.ofLp.1)] with y hy
      change ((a.ofLp.1 + b.ofLp.1 : Lp ℝ 2 (muRho rho)) : ℝ → ℝ) y * _ = _
      rw [hy, Pi.add_apply, add_mul]
    have hR : (∫ y, ((a + b).ofLp.2 : ℝ → ℝ) y * phi y) =
        (∫ y, a.ofLp.2 y * phi y) + ∫ y, b.ofLp.2 y * phi y := by
      rw [← integral_add
        (integrable_mul_compact_of_memLp2 (Lp.memLp a.ofLp.2) hps.continuous hpc)
        (integrable_mul_compact_of_memLp2 (Lp.memLp b.ofLp.2) hps.continuous hpc)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add a.ofLp.2 b.ofLp.2] with y hy
      change ((a.ofLp.2 + b.ofLp.2 : Lp ℝ 2 volume) : ℝ → ℝ) y * _ = _
      rw [hy, Pi.add_apply, add_mul]
    rw [hL, hR, ha phi hps hpc, hb phi hps hpc]; ring
  smul_mem' := fun c {a} ha phi hps hpc => by
    have hL : (∫ y, ((c • a).ofLp.1 : ℝ → ℝ) y * deriv phi y) =
        c * ∫ y, a.ofLp.1 y * deriv phi y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_vol_of_muRho hr (Lp.coeFn_smul c a.ofLp.1)] with y hy
      change ((c • a.ofLp.1 : Lp ℝ 2 (muRho rho)) : ℝ → ℝ) y * _ = _
      rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hR : (∫ y, ((c • a).ofLp.2 : ℝ → ℝ) y * phi y) =
        c * ∫ y, a.ofLp.2 y * phi y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c a.ofLp.2] with y hy
      change ((c • a.ofLp.2 : Lp ℝ 2 volume) : ℝ → ℝ) y * _ = _
      rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hL, hR, ha phi hps hpc]; ring

lemma integral_mul_le_lp2_muRho {rho : ℝ → ℝ} (hr : RhoValid rho)
    (u : Lp ℝ 2 (muRho rho)) {psi : ℝ → ℝ} (hpsi : Continuous psi) (hc : HasCompactSupport psi) :
    |∫ y : ℝ, u y * psi y| ≤ ‖u‖ * ‖(hpsi.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp psi‖ := by
  have h1 : |∫ y : ℝ, u y * psi y| ≤ ‖(memLp2_vol_of_muRho hr u).toLp u‖ *
      ‖(hpsi.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp psi‖ := by
    have heq : (∫ y : ℝ, u y * psi y) =
        inner ℝ ((memLp2_vol_of_muRho hr u).toLp u)
          ((hpsi.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp psi) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp2_vol_of_muRho hr u).coeFn_toLp,
        (hpsi.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).coeFn_toLp] with y hy1 hy2
      simp [hy1, hy2, mul_comm]
    rw [heq, ← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).2.ne
    (eLpNorm_mono_measure (u : ℝ → ℝ) (volume_le_muRho hr))

lemma h1Space_isClosed {rho : ℝ → ℝ} (hr : RhoValid rho) (tau : ℝ) :
    IsClosed (h1Space hr tau :
      Set (WithLp 2 (Lp ℝ 2 (muRho rho) × Lp ℝ 2 (volume : Measure ℝ)))) := by
  have hfix : ∀ (phi : ℝ → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
      IsClosed {z : WithLp 2 (Lp ℝ 2 (muRho rho) × Lp ℝ 2 (volume : Measure ℝ)) |
        (∫ y : ℝ, z.ofLp.1 y * deriv phi y) =
          - (Real.sqrt tau)⁻¹ * ∫ y : ℝ, z.ofLp.2 y * phi y} := by
    intro phi hps hpc
    have hdp : Continuous (deriv phi) := (hps.continuous_deriv (by simp))
    have hdpc : HasCompactSupport (deriv phi) := hpc.deriv
    have hc1 : Continuous (fun u : Lp ℝ 2 (muRho rho) => ∫ y : ℝ, u y * deriv phi y) := by
      let C := ‖(hdp.memLp_of_hasCompactSupport (μ := volume) (p := 2) hdpc).toLp (deriv phi)‖
      refine continuous_iff_continuousAt.2 fun u => Metric.continuousAt_iff.2 fun eps heps => ?_
      refine ⟨eps / (C + 1), by positivity, fun v huv => ?_⟩
      rw [Real.dist_eq]
      rw [dist_eq_norm] at huv
      have hsub : (∫ y, v y * deriv phi y) - (∫ y, u y * deriv phi y) =
          ∫ y, ((v - u : Lp ℝ 2 (muRho rho)) : ℝ → ℝ) y * deriv phi y := by
        rw [← integral_sub
          (integrable_mul_compact_of_memLp2 (memLp2_vol_of_muRho hr v) hdp hdpc)
          (integrable_mul_compact_of_memLp2 (memLp2_vol_of_muRho hr u) hdp hdpc)]
        refine integral_congr_ae ?_
        filter_upwards [ae_vol_of_muRho hr (Lp.coeFn_sub v u)] with y hy
        rw [hy, Pi.sub_apply, sub_mul]
      rw [hsub]
      calc |∫ y, ((v - u : Lp ℝ 2 (muRho rho)) : ℝ → ℝ) y * deriv phi y|
          ≤ ‖v - u‖ * C := integral_mul_le_lp2_muRho hr (v - u) hdp hdpc
        _ ≤ ‖v - u‖ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (eps / (C + 1)) * (C + 1) :=
            mul_lt_mul_of_pos_right huv (by dsimp only [C]; positivity)
        _ = eps := by field_simp [show C + 1 ≠ 0 by dsimp only [C]; positivity]
    have hc2 : Continuous (fun v : Lp ℝ 2 (volume : Measure ℝ) => ∫ y : ℝ, v y * phi y) := by
      let phiLp := (hps.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hpc).toLp phi
      have heq : (fun v : Lp ℝ 2 (volume : Measure ℝ) => ∫ y : ℝ, v y * phi y) =
          fun v => inner ℝ v phiLp := by
        ext v; rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hps.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hpc).coeFn_toLp] with y hy
        simp [phiLp, hy, mul_comm]
      rw [heq]; exact continuous_id.inner continuous_const
    exact isClosed_eq
      (hc1.comp (WithLp.prod_continuous_ofLp 2 _ _).fst)
      (continuous_const.mul (hc2.comp (WithLp.prod_continuous_ofLp 2 _ _).snd))
  have heq : (h1Space hr tau :
      Set (WithLp 2 (Lp ℝ 2 (muRho rho) × Lp ℝ 2 (volume : Measure ℝ)))) =
      ⋂ (phi : ℝ → ℝ) (_ : ContDiff ℝ ∞ phi) (_ : HasCompactSupport phi),
        {z : WithLp 2 (Lp ℝ 2 (muRho rho) × Lp ℝ 2 (volume : Measure ℝ)) |
          (∫ y : ℝ, z.ofLp.1 y * deriv phi y) =
            - (Real.sqrt tau)⁻¹ * ∫ y : ℝ, z.ofLp.2 y * phi y} := by
    ext z; simp [h1Space]
  rw [heq]
  exact isClosed_iInter fun phi => isClosed_iInter fun hps => isClosed_iInter fun hpc =>
    hfix phi hps hpc

lemma riesz_sub1D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [CompleteSpace S] (ell : S →L[ℝ] ℝ) :
    ∃ z : S, ∀ w : S, inner ℝ z w = ell w :=
  ⟨(InnerProductSpace.toDual ℝ S).symm ell, fun _ => InnerProductSpace.toDual_symm_apply⟩

lemma smooth_compact_mem_h1Space {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {psi : ℝ → ℝ} (hpsi : ContDiff ℝ ∞ psi) (hcomp : HasCompactSupport psi) :
    ∃ (uLp : Lp ℝ 2 (muRho rho)) (vLp : Lp ℝ 2 (volume : Measure ℝ)),
      (uLp : ℝ → ℝ) =ᵐ[volume] psi ∧
      (vLp : ℝ → ℝ) =ᵐ[volume] (fun y => Real.sqrt tau * deriv psi y) ∧
      WithLp.toLp 2 (uLp, vLp) ∈ h1Space hr tau := by
  have hu : MemLp psi 2 (muRho rho) := by
    refine ⟨hpsi.continuous.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    unfold muRho
    rw [lintegral_withDensity_eq_lintegral_mul _ hr.1.continuous.measurable.ennreal_ofReal
      (hpsi.continuous.measurable.enorm.pow_const 2)]
    have hint : Integrable (fun y => rho y * psi y ^ 2) volume :=
      (hr.1.continuous.mul (hpsi.continuous.pow 2)).integrable_of_hasCompactSupport
        ((hcomp.mul_left).mul_left)
    have heq : (fun y => ENNReal.ofReal (rho y) * ‖psi y‖ₑ ^ (2 : ℝ)) =
        fun y => ENNReal.ofReal (rho y * psi y ^ 2) := funext fun y => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two, Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (rho_pos hr y).le]
    change (∫⁻ y, ENNReal.ofReal (rho y) * ‖psi y‖ₑ ^ (2 : ℝ)) < ⊤
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y => mul_nonneg (rho_pos hr y).le (sq_nonneg _))]
    exact ENNReal.ofReal_lt_top
  have hdv : Continuous (fun y => Real.sqrt tau * deriv psi y) :=
    continuous_const.mul (hpsi.continuous_deriv (by simp))
  have hv : MemLp (fun y => Real.sqrt tau * deriv psi y) 2 volume :=
    hdv.memLp_of_hasCompactSupport (μ := volume) (p := 2) (hcomp.deriv.mul_left)
  refine ⟨hu.toLp psi, hv.toLp _, ae_vol_of_muRho hr hu.coeFn_toLp, hv.coeFn_toLp, ?_⟩
  intro phi hps hpc
  have hL : (∫ y, (hu.toLp psi : ℝ → ℝ) y * deriv phi y) = ∫ y, psi y * deriv phi y := by
    refine integral_congr_ae ?_
    filter_upwards [ae_vol_of_muRho hr hu.coeFn_toLp] with y hy; rw [hy]
  have hR : (∫ y, (hv.toLp _ : ℝ → ℝ) y * phi y) =
      Real.sqrt tau * ∫ y, deriv psi y * phi y := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with y hy; rw [hy, mul_assoc]
  rw [hL, hR, neg_mul, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 htau).ne', one_mul]
  obtain ⟨R, hR0⟩ := (hcomp.isBounded.union hpc.isBounded).subset_closedBall (0 : ℝ)
  let A := -(max R 0 + 1)
  let B := max R 0 + 1
  have hAB : A ≤ B := by dsimp only [A, B]; linarith [le_max_right R 0]
  have hz1 : ∀ y, y ∉ Ioo A B → psi y = 0 := fun y hy => by
    by_contra hne
    have hm := hR0 (Or.inl (subset_tsupport psi hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    exact hy ⟨by dsimp only [A]; linarith [le_max_left R 0],
      by dsimp only [B]; linarith [le_max_left R 0]⟩
  have hz2 : ∀ y, y ∉ Ioo A B → phi y = 0 := fun y hy => by
    by_contra hne
    have hm := hR0 (Or.inr (subset_tsupport phi hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    exact hy ⟨by dsimp only [A]; linarith [le_max_left R 0],
      by dsimp only [B]; linarith [le_max_left R 0]⟩
  have hi1 : (∫ y, psi y * deriv phi y) = ∫ y in A..B, psi y * deriv phi y := by
    rw [intervalIntegral.integral_of_le hAB]; symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hz1 y fun h => hy ⟨h.1, h.2.le⟩, zero_mul]
  have hi2 : (∫ y, deriv psi y * phi y) = ∫ y in A..B, deriv psi y * phi y := by
    rw [intervalIntegral.integral_of_le hAB]; symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hz2 y fun h => hy ⟨h.1, h.2.le⟩, mul_zero]
  rw [hi1, hi2, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ => (hpsi.differentiable (by simp) y).hasDerivAt)
    (fun y _ => (hps.differentiable (by simp) y).hasDerivAt)
    ((hpsi.continuous_deriv (by simp)).intervalIntegrable A B)
    ((hps.continuous_deriv (by simp)).intervalIntegrable A B),
    hz1 A (by simp), hz1 B (by simp), zero_mul, zero_mul, sub_zero, zero_sub]

lemma tendsto_zero_cocompact_of_l2_h1 {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hl2 : Integrable (fun y => w y ^ 2) volume)
    (hd2 : Integrable (fun y => deriv w y ^ 2) volume) :
    Tendsto w (cocompact ℝ) (𝓝 0) := by
  have hprod : Integrable (fun y => 2 * w y * deriv w y) volume := by
    refine ((hl2.add hd2).mono' ?_ (Eventually.of_forall fun y => ?_))
    · exact ((continuous_const.mul hw.continuous).mul
        (hw.continuous_deriv le_rfl)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have h1 : |2 * w y * deriv w y| ≤ w y ^ 2 + deriv w y ^ 2 := by
        rw [abs_le]; constructor <;>
          nlinarith [sq_nonneg (w y - deriv w y), sq_nonneg (w y + deriv w y)]
      exact h1
  have hftc : ∀ a b : ℝ, w b ^ 2 - w a ^ 2 = ∫ s in a..b, (2 * w s * deriv w s) := fun a b =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => by
        have h0 := ((hw.differentiable one_ne_zero s).hasDerivAt).pow 2
        exact h0.congr_deriv (by ring))
      hprod.intervalIntegrable).symm
  have hlim_top : Tendsto (fun y => w y ^ 2) atTop (𝓝 0) := by
    have hprim : Tendsto (fun y => w 0 ^ 2 + ∫ s in (0 : ℝ)..y, (2 * w s * deriv w s))
        atTop (𝓝 (w 0 ^ 2 + ∫ s in Ioi (0 : ℝ), (2 * w s * deriv w s))) :=
      tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hprod.integrableOn tendsto_id)
    set L := w 0 ^ 2 + ∫ s in Ioi (0 : ℝ), (2 * w s * deriv w s)
    have htL : Tendsto (fun y => w y ^ 2) atTop (𝓝 L) :=
      hprim.congr fun y => by linarith [hftc 0 y]
    have hL0 : L = 0 := by
      have hnn : 0 ≤ L := ge_of_tendsto' htL fun y => sq_nonneg (w y)
      by_contra hne
      have hpos : 0 < L := lt_of_le_of_ne hnn (Ne.symm hne)
      obtain ⟨M, hM⟩ := (tendsto_order.1 htL).1 (L / 2) (half_lt_self hpos) |>
        eventually_atTop.1
      have hbad : ∀ K : ℝ, M ≤ K → (L / 2) * (K - M) ≤ ∫ y : ℝ, w y ^ 2 := fun K hK => by
        calc (L / 2) * (K - M) = ∫ _y in Icc M K, (L / 2) := by simp [sub_nonneg.2 hK, mul_comm]
          _ ≤ ∫ y in Icc M K, w y ^ 2 := setIntegral_mono_on
              (integrableOn_const (hs := by simp [Real.volume_Icc]))
              hl2.integrableOn measurableSet_Icc (fun y hy => (hM y hy.1).le)
          _ ≤ ∫ y : ℝ, w y ^ 2 :=
              setIntegral_le_integral hl2 (Eventually.of_forall fun y => sq_nonneg _)
      have hK := hbad (M + (2 / L) * (|∫ y : ℝ, w y ^ 2| + 1))
        (le_add_of_nonneg_right (by positivity))
      have hsimp : (L / 2) * ((M + (2 / L) * (|∫ y : ℝ, w y ^ 2| + 1)) - M) =
          |∫ y : ℝ, w y ^ 2| + 1 := by field_simp [hpos.ne']; ring
      rw [hsimp] at hK
      linarith [le_abs_self (∫ y : ℝ, w y ^ 2)]
    rwa [hL0] at htL
  have hlim_bot : Tendsto (fun y => w y ^ 2) atBot (𝓝 0) := by
    have hprim : Tendsto (fun y => w 0 ^ 2 - ∫ s in y..(0 : ℝ), (2 * w s * deriv w s))
        atBot (𝓝 (w 0 ^ 2 - ∫ s in Iic (0 : ℝ), (2 * w s * deriv w s))) :=
      tendsto_const_nhds.sub (intervalIntegral_tendsto_integral_Iic 0 hprod.integrableOn tendsto_id)
    set L := w 0 ^ 2 - ∫ s in Iic (0 : ℝ), (2 * w s * deriv w s)
    have htL : Tendsto (fun y => w y ^ 2) atBot (𝓝 L) :=
      hprim.congr fun y => by linarith [hftc y 0]
    have hL0 : L = 0 := by
      have hnn : 0 ≤ L := ge_of_tendsto' htL fun y => sq_nonneg (w y)
      by_contra hne
      have hpos : 0 < L := lt_of_le_of_ne hnn (Ne.symm hne)
      obtain ⟨M, hM⟩ := (tendsto_order.1 htL).1 (L / 2) (half_lt_self hpos) |>
        eventually_atBot.1
      have hbad : ∀ K : ℝ, K ≤ M → (L / 2) * (M - K) ≤ ∫ y : ℝ, w y ^ 2 := fun K hK => by
        calc (L / 2) * (M - K) = ∫ _y in Icc K M, (L / 2) := by simp [sub_nonneg.2 hK, mul_comm]
          _ ≤ ∫ y in Icc K M, w y ^ 2 := setIntegral_mono_on
              (integrableOn_const (hs := by simp [Real.volume_Icc]))
              hl2.integrableOn measurableSet_Icc (fun y hy => (hM y hy.2).le)
          _ ≤ ∫ y : ℝ, w y ^ 2 :=
              setIntegral_le_integral hl2 (Eventually.of_forall fun y => sq_nonneg _)
      have hK := hbad (M - (2 / L) * (|∫ y : ℝ, w y ^ 2| + 1)) (by
        linarith [show (0 : ℝ) < (2 / L) * (|∫ y : ℝ, w y ^ 2| + 1) by positivity])
      have hsimp : (L / 2) * (M - (M - (2 / L) * (|∫ y : ℝ, w y ^ 2| + 1))) =
          |∫ y : ℝ, w y ^ 2| + 1 := by field_simp [hpos.ne']; ring
      rw [hsimp] at hK
      linarith [le_abs_self (∫ y : ℝ, w y ^ 2)]
    rwa [hL0] at htL
  have hsq : Tendsto (fun y => w y ^ 2) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]; exact Filter.tendsto_sup.2 ⟨hlim_bot, hlim_top⟩
  have tabs : Tendsto (fun y => |w y|) (cocompact ℝ) (𝓝 0) := by
    have h0 : Tendsto (fun y => Real.sqrt (w y ^ 2)) (cocompact ℝ) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at h0
    exact h0.congr fun y => Real.sqrt_sq_eq_abs (w y)
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using tabs)

lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : DifferentiableAt ℝ (deriv f) x)
    (hmax : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  have h0 : deriv f x = 0 := hmax.deriv_eq_zero
  obtain ⟨d, hd, hle⟩ := Metric.eventually_nhds_iff.1 hmax
  by_contra hpos
  push Not at hpos
  have hlim : Tendsto (fun h : ℝ => h⁻¹ * (deriv f (x + h) - deriv f x))
      (𝓝[>] 0) (𝓝 (deriv (deriv f) x)) :=
    hf2.hasDerivAt.tendsto_slope_zero_right
  have hev := (tendsto_order.1 hlim).1 0 hpos
  have hpos_d : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < deriv f (x + h) := by
    filter_upwards [hev, self_mem_nhdsWithin] with h hh (hh0 : 0 < h)
    rw [h0, sub_zero] at hh
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hh0)).1 hh
  obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1 hpos_d
  let s := min (d / 2) (r / 2)
  have hs : 0 < s := lt_min (half_pos hd) (half_pos hr0)
  have hderiv_pos : ∀ y ∈ Ioo x (x + s), 0 < deriv f y := fun y hy => by
    have hmem : y - x ∈ Metric.ball (0 : ℝ) r ∩ Ioi 0 := by
      refine ⟨?_, sub_pos.2 hy.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hy.1)]
      linarith [hy.2, min_le_right (d / 2) (r / 2)]
    simpa using hr_sub hmem
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f (by linarith : x < x + s)
    hf1.continuous.continuousOn (fun y _ => (hf1 y).differentiableWithinAt)
  have hgt : 0 < (f (x + s) - f x) / s := by
    rw [show x + s - x = s by ring] at hmv; rw [← hmv]; exact hderiv_pos c hc
  have hfx : f x < f (x + s) := by
    have := (div_pos_iff_of_pos_right hs).1 hgt; linarith
  have hxd : dist (x + s) x < d := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs]
    linarith [min_le_left (d / 2) (r / 2)]
  linarith [hle hxd]

structure Good1D (rho : ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  nonneg : ∀ y, 0 ≤ g y
  le_one : ∀ y, g y ≤ 1
  l2_rho : Integrable (fun y => g y ^ 2 * rho y) volume

lemma res1D_exists {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {g : ℝ → ℝ} (hg : Good1D rho g) :
    ∃ w : ℝ → ℝ, Good1D rho w ∧
      Integrable (fun y => deriv w y ^ 2) volume ∧
      (∀ y, deriv (deriv w) y = (rho y / tau) * (w y - g y)) := by
  have hg_mem : MemLp g 2 (muRho rho) := by
    have hmeas : Measurable (fun y => ENNReal.ofReal (rho y)) :=
      hr.1.continuous.measurable.ennreal_ofReal
    refine ⟨hg.smooth.continuous.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [muRho, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun y => ENNReal.ofReal (rho y) * ‖g y‖ₑ ^ (2 : ℝ)) =
        fun y => ENNReal.ofReal (g y ^ 2 * rho y) := by
      ext y
      rw [← ofReal_norm, Real.norm_of_nonneg (hg.nonneg y),
        ENNReal.ofReal_rpow_of_nonneg (hg.nonneg y) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, ← ENNReal.ofReal_mul (rho_pos hr y).le, mul_comm]
    simp_rw [Pi.mul_apply, heq]
    exact (ofReal_integral_eq_lintegral_ofReal hg.l2_rho
      (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (rho_pos hr y).le)) ▸
      ENNReal.ofReal_lt_top
  let gLp : Lp ℝ 2 (muRho rho) := hg_mem.toLp g
  have hcomp : CompleteSpace (h1Space hr tau) := (h1Space_isClosed hr tau).completeSpace_coe
  let proj1 : h1Space hr tau →L[ℝ] Lp ℝ 2 (muRho rho) :=
    { toLinearMap :=
        { toFun := fun z => z.1.ofLp.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      cont := (WithLp.prod_continuous_ofLp 2 _ _).fst.comp continuous_subtype_val }
  obtain ⟨z, hz⟩ := @riesz_sub1D _ _ _ (h1Space hr tau) hcomp ((innerSL ℝ gLp).comp proj1)
  let uLp : Lp ℝ 2 (muRho rho) := z.1.ofLp.1
  let vLp : Lp ℝ 2 (volume : Measure ℝ) := z.1.ofLp.2
  let w' : ℝ → ℝ := fun y => (Real.sqrt tau)⁻¹ * vLp y
  have hw'_l2 : MemLp w' 2 volume := (Lp.memLp vLp).const_mul (Real.sqrt tau)⁻¹
  have hw'_loc : LocallyIntegrable w' volume := hw'_l2.locallyIntegrable (by norm_num)
  have hu_loc : LocallyIntegrable (uLp : ℝ → ℝ) volume :=
    (memLp2_vol_of_muRho hr uLp).locallyIntegrable (by norm_num)
  have hu_weak : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      (∫ y, uLp y * deriv phi y) = - ∫ y, w' y * phi y := fun phi hps hpc => by
    have hm := z.2 phi hps hpc
    dsimp only [uLp, vLp, w'] at hm ⊢
    simp_rw [mul_assoc]
    rw [integral_const_mul, hm, neg_mul]
  let W : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, w' s
  have hW_cont : Continuous W :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_iff.2 ((hw'_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0
  obtain ⟨c₀, hc₀⟩ := du_bois_reymond (hu_loc.sub hW_cont.locallyIntegrable) fun phi hps hpc => by
    have heq : (fun y => ((uLp : ℝ → ℝ) - W) y * deriv phi y) =
        fun y => uLp y * deriv phi y - (W * deriv phi) y := funext fun y => sub_mul _ _ _
    have hd : Continuous (deriv phi) := (hps.continuous_deriv (by simp))
    rw [heq, integral_sub
      (integrable_mul_compact_of_memLp2 (memLp2_vol_of_muRho hr uLp) hd hpc.deriv)
      ((hW_cont.mul hd).integrable_of_hasCompactSupport (hpc.deriv.mul_left)),
      hu_weak phi hps hpc]
    change (-∫ y, w' y * phi y) - ∫ y, W y * deriv phi y = 0
    rw [ibp_antideriv_compact hw'_loc hps hpc, sub_self]
  let w : ℝ → ℝ := fun y => W y + c₀
  have hw_cont : Continuous w := hW_cont.add continuous_const
  have hu_ae : (uLp : ℝ → ℝ) =ᵐ[volume] w := by
    filter_upwards [hc₀] with y hy
    have h0 : uLp y - W y = c₀ := hy
    change uLp y = W y + c₀; linarith
  have hw_l2_rho : Integrable (fun y => w y ^ 2 * rho y) volume := by
    have hu_int : Integrable (fun y => (uLp y) ^ 2 * rho y) volume := by
      have hm : Integrable (fun y => (uLp : ℝ → ℝ) y ^ 2)
          (volume.withDensity fun y => ENNReal.ofReal (rho y)) := (Lp.memLp uLp).integrable_sq
      rw [integrable_withDensity_iff hr.1.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hm
      exact hm.congr (Eventually.of_forall fun y => by
        dsimp only; rw [ENNReal.toReal_ofReal (rho_pos hr y).le])
    refine hu_int.congr ?_
    filter_upwards [hu_ae] with y hy; rw [hy]
  have hw_var : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      (∫ y, w y * phi y * rho y) + tau * (∫ y, w' y * deriv phi y) =
        ∫ y, g y * phi y * rho y := fun phi hps hpc => by
    obtain ⟨pU, pV, hpU, hpV, hp_mem⟩ := smooth_compact_mem_h1Space hr htau hps hpc
    have hzp := hz ⟨WithLp.toLp 2 (pU, pV), hp_mem⟩
    change inner ℝ z.1 (WithLp.toLp 2 (pU, pV)) = inner ℝ gLp pU at hzp
    rw [WithLp.prod_inner_apply, inner_lp2_muRho hr uLp pU,
      inner_lp2_muRho hr gLp pU, L2.inner_def] at hzp
    have h1 : (∫ y, uLp y * pU y * rho y) = ∫ y, w y * phi y * rho y := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hpU] with y hy1 hy2; rw [hy1, hy2]
    have h2 : (∫ y, gLp y * pU y * rho y) = ∫ y, g y * phi y * rho y := by
      refine integral_congr_ae ?_
      filter_upwards [ae_vol_of_muRho hr hg_mem.coeFn_toLp, hpU] with y hy1 hy2; rw [hy1, hy2]
    have h3 : (∫ y, inner ℝ (vLp y) (pV y)) = tau * ∫ y, w' y * deriv phi y := by
      have hs : Real.sqrt tau ≠ 0 := (Real.sqrt_pos.2 htau).ne'
      have hsq : Real.sqrt tau * Real.sqrt tau = tau := Real.mul_self_sqrt htau.le
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hpV] with y hy
      simp only [RCLike.inner_apply, conj_trivial, hy, w']
      change Real.sqrt tau * deriv phi y * vLp y = _
      have : Real.sqrt tau * deriv phi y * vLp y =
          tau * ((Real.sqrt tau)⁻¹ * vLp y * deriv phi y) := by
        calc Real.sqrt tau * deriv phi y * vLp y
            = (Real.sqrt tau * Real.sqrt tau) * ((Real.sqrt tau)⁻¹ * vLp y * deriv phi y) := by
              field_simp [hs]
          _ = tau * ((Real.sqrt tau)⁻¹ * vLp y * deriv phi y) := by rw [hsq]
      exact this
    linarith
  let F : ℝ → ℝ := fun y => (rho y / tau) * (w y - g y)
  have hF_cont : Continuous F :=
    (hr.1.continuous.div_const tau).mul (hw_cont.sub hg.smooth.continuous)
  let J : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, F s
  have hJ_deriv : ∀ y, HasDerivAt J (F y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 y)
      (hF_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hF_cont.continuousAt
  have hJ_cont : Continuous J := continuous_iff_continuousAt.2 fun y => (hJ_deriv y).continuousAt
  obtain ⟨c₁, hc₁⟩ := du_bois_reymond (hw'_loc.sub hJ_cont.locallyIntegrable) fun phi hps hpc => by
    have hd : Continuous (deriv phi) := (hps.continuous_deriv (by simp))
    have heq : (fun y => (w' - J) y * deriv phi y) =
        fun y => w' y * deriv phi y - (J * deriv phi) y := funext fun y => sub_mul _ _ _
    rw [heq, integral_sub
      (integrable_mul_compact_of_memLp2 hw'_l2 hd hpc.deriv)
      ((hJ_cont.mul hd).integrable_of_hasCompactSupport (hpc.deriv.mul_left))]
    change (∫ y, w' y * deriv phi y) - ∫ y, J y * deriv phi y = 0
    rw [ibp_antideriv_compact hF_cont.locallyIntegrable hps hpc]
    have hv := hw_var phi hps hpc
    have hFi : (∫ y, F y * phi y) =
        tau⁻¹ * ((∫ y, w y * phi y * rho y) - ∫ y, g y * phi y * rho y) := by
      change (∫ y, F y * phi y) = tau⁻¹ * ((∫ y, (w * phi * rho) y) - ∫ y, (g * phi * rho) y)
      rw [← integral_sub
        ((hw_cont.mul hps.continuous |>.mul hr.1.continuous).integrable_of_hasCompactSupport
          (hpc.mul_left.mul_right))
        ((hg.smooth.continuous.mul hps.continuous |>.mul hr.1.continuous).integrable_of_hasCompactSupport
          (hpc.mul_left.mul_right)),
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [F, Pi.mul_apply]; field_simp [htau.ne'])
    rw [hFi]
    have hmul : tau * (∫ y, w' y * deriv phi y) =
        -((∫ y, w y * phi y * rho y) - ∫ y, g y * phi y * rho y) := by linarith
    have hw'i : (∫ y, w' y * deriv phi y) =
        -(tau⁻¹ * ((∫ y, w y * phi y * rho y) - ∫ y, g y * phi y * rho y)) := by
      field_simp [htau.ne'] at hmul ⊢; linarith
    linarith
  have hW_eq : ∀ y, W y = ∫ s in (0 : ℝ)..y, (J s + c₁) := fun y =>
    intervalIntegral.integral_congr_ae (by
      filter_upwards [hc₁] with s hs; intro _
      have h0 : w' s - J s = c₁ := hs; linarith)
  have hw_d1 : ∀ y, HasDerivAt w (J y + c₁) y := fun y => by
    have heq : w = fun x => (∫ s in (0 : ℝ)..x, (J s + c₁)) + c₀ :=
      funext fun x => by dsimp only [w]; rw [hW_eq x]
    rw [heq]
    have hc : Continuous (fun s => J s + c₁) := hJ_cont.add continuous_const
    simpa using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
      (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).add_const c₀
  have hdw_eq : deriv w = fun y => J y + c₁ := funext fun y => (hw_d1 y).deriv
  have hw_d2 : ∀ y, HasDerivAt (deriv w) (F y) y := fun y => by
    rw [hdw_eq]; simpa using (hJ_deriv y).add_const c₁
  have hddw : ∀ y, deriv (deriv w) y = (rho y / tau) * (w y - g y) :=
    fun y => (hw_d2 y).deriv
  have hw_smooth : ContDiff ℝ ∞ w := by
    refine contDiff_infty.2 fun m => ?_
    induction m with
    | zero => exact contDiff_zero.2 hw_cont
    | succ m ih =>
      cases m with
      | zero =>
        rw [show ((0 + 1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
        exact ⟨fun y => (hw_d1 y).differentiableAt, by simp,
          contDiff_zero.2 (hdw_eq.symm ▸ (hJ_cont.add continuous_const))⟩
      | succ k =>
        rw [show ((k + 1 + 1 : ℕ) : WithTop ℕ∞) = (k + 1 : ℕ) + 1 from rfl,
          contDiff_succ_iff_deriv]
        refine ⟨fun y => (hw_d1 y).differentiableAt, by simp, ?_⟩
        rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
        refine ⟨fun y => (hw_d2 y).differentiableAt, by simp, ?_⟩
        rw [show deriv (deriv w) = F from funext hddw]
        have hwk : ContDiff ℝ (k : ℕ) w :=
          ih.of_le (by exact_mod_cast Nat.le_succ k)
        exact (((hr.1.of_le (WithTop.coe_le_coe.2 le_top)).div_const tau).mul
          (hwk.sub (hg.smooth.of_le (WithTop.coe_le_coe.2 le_top))))
  have hdw_l2 : Integrable (fun y => deriv w y ^ 2) volume :=
    hw'_l2.integrable_sq.congr (by
      filter_upwards [hc₁] with y hy
      have h0 : w' y - J y = c₁ := hy
      have hw'y : w' y = J y + c₁ := by linarith
      have hdwy : deriv w y = J y + c₁ := congr_fun hdw_eq y
      change w' y ^ 2 = deriv w y ^ 2
      rw [hw'y, hdwy])
  have hw_l2 : Integrable (fun y => w y ^ 2) volume :=
    hw_l2_rho.mono' (hw_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_mul_of_one_le_right (sq_nonneg _) (hr.2.1 y))
  have hw_zero : Tendsto w (cocompact ℝ) (𝓝 0) :=
    tendsto_zero_cocompact_of_l2_h1 (hw_smooth.of_le (WithTop.coe_le_coe.2 le_top)) hw_l2 hdw_l2
  -- prove 0 ≤ w y ≤ 1 via global extremum & second derivative test!
  have hw_nn : ∀ y, 0 ≤ w y := fun y₀ => by
    by_contra hlt; push Not at hlt
    have hev : ∀ᶠ y in cocompact ℝ, |w y| < -w y₀ / 2 := by
      have h := (Metric.tendsto_nhds.1 hw_zero) (-w y₀ / 2) (by linarith)
      filter_upwards [h] with y hy; simpa [Real.dist_eq] using hy
    obtain ⟨K, hKc, hK⟩ := Filter.mem_cocompact.1 hev
    let S := K ∪ {y₀}
    have hSc : IsCompact S := hKc.union isCompact_singleton
    obtain ⟨ym, hym, hmin⟩ := hSc.exists_isMinOn ⟨y₀, Or.inr rfl⟩ hw_cont.continuousOn
    have hwym : w ym < 0 := (hmin (Or.inr rfl)).trans_lt hlt
    have hglob : IsLocalMin w ym := Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ S
      · exact hmin hy
      · have hny : y ∈ Kᶜ := fun hk => hy (Or.inl hk)
        have hk' : |w y| < -w y₀ / 2 := hK hny
        have habs := (abs_lt.1 hk').1
        have hle0 : w ym ≤ w y₀ := hmin (Or.inr rfl)
        linarith
    have hmax_neg : IsLocalMax (fun y => -w y) ym := hglob.neg
    have hd2_le := second_deriv_nonpos_of_isLocalMax
      (fun y => (hw_d1 y).neg.differentiableAt)
      (by
        have heq : deriv (fun y => -w y) = fun y => -deriv w y :=
          funext fun y => by
            have h1 := (hw_d1 y).neg.deriv
            rwa [← (hw_d1 y).deriv] at h1
        change DifferentiableAt ℝ (deriv (fun y => -w y)) ym
        rw [heq]; exact (hw_d2 ym).neg.differentiableAt) hmax_neg
    have hd2_val : deriv (deriv (fun y => -w y)) ym = -deriv (deriv w) ym := by
      have heq : deriv (fun y => -w y) = fun y => -deriv w y :=
        funext fun y => by
          have h1 := (hw_d1 y).neg.deriv
          rwa [← (hw_d1 y).deriv] at h1
      rw [heq]
      have h2 := (hw_d2 ym).neg.deriv
      rwa [← (hw_d2 ym).deriv] at h2
    change deriv (deriv (fun y => -w y)) ym ≤ 0 at hd2_le
    rw [hd2_val, hddw ym] at hd2_le
    have hneg : (rho ym / tau) * (w ym - g ym) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (rho_pos hr ym) htau) (by linarith [hg.nonneg ym])
    linarith
  have hw_le1 : ∀ y, w y ≤ 1 := fun y₀ => by
    by_contra hgt; push Not at hgt
    have hev : ∀ᶠ y in cocompact ℝ, |w y| < 1 := by
      filter_upwards [(Metric.tendsto_nhds.1 hw_zero) 1 zero_lt_one] with y hy
      simpa [Real.dist_eq] using hy
    obtain ⟨K, hKc, hK⟩ := Filter.mem_cocompact.1 hev
    let S := K ∪ {y₀}
    obtain ⟨ym, _, hmax⟩ := (hKc.union isCompact_singleton).exists_isMaxOn
      ⟨y₀, Or.inr rfl⟩ hw_cont.continuousOn
    have hwym : 1 < w ym := hgt.trans_le (hmax (Or.inr rfl))
    have hglob : IsLocalMax w ym := Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ S
      · exact hmax hy
      · have hk' : |w y| < 1 := hK fun hk => hy (Or.inl hk)
        linarith [(abs_lt.1 hk').2]
    have hd2_le := second_deriv_nonpos_of_isLocalMax
      (fun y => (hw_d1 y).differentiableAt) (hw_d2 ym).differentiableAt hglob
    rw [hddw ym] at hd2_le
    have hpos : 0 < (rho ym / tau) * (w ym - g ym) :=
      mul_pos (div_pos (rho_pos hr ym) htau) (by linarith [hg.le_one ym])
    linarith
  exact ⟨w, ⟨hw_smooth, hw_nn, hw_le1, hw_l2_rho⟩, hdw_l2, hddw⟩

def res1D {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {g : ℝ → ℝ} (hg : Good1D rho g) : ℝ → ℝ :=
  (res1D_exists hr htau hg).choose

lemma res1D_good {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {g : ℝ → ℝ} (hg : Good1D rho g) : Good1D rho (res1D hr htau hg) :=
  (res1D_exists hr htau hg).choose_spec.1

lemma res1D_deriv_l2 {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {g : ℝ → ℝ} (hg : Good1D rho g) :
    Integrable (fun y => deriv (res1D hr htau hg) y ^ 2) volume :=
  (res1D_exists hr htau hg).choose_spec.2.1

lemma res1D_ode {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {g : ℝ → ℝ} (hg : Good1D rho g) (y : ℝ) :
    deriv (deriv (res1D hr htau hg)) y = (rho y / tau) * (res1D hr htau hg y - g y) :=
  (res1D_exists hr htau hg).choose_spec.2.2 y

def euler1DPair {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {w₀ : ℝ → ℝ} (hw₀ : Good1D rho w₀) : ℕ → {w : ℝ → ℝ // Good1D rho w}
  | 0 => ⟨w₀, hw₀⟩
  | k + 1 => ⟨res1D hr htau (euler1DPair hr htau hw₀ k).2,
      res1D_good hr htau (euler1DPair hr htau hw₀ k).2⟩

def euler1D {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {w₀ : ℝ → ℝ} (hw₀ : Good1D rho w₀) (k : ℕ) : ℝ → ℝ :=
  (euler1DPair hr htau hw₀ k).1

lemma euler1D_good {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {w₀ : ℝ → ℝ} (hw₀ : Good1D rho w₀) (k : ℕ) :
    Good1D rho (euler1D hr htau hw₀ k) :=
  (euler1DPair hr htau hw₀ k).2

lemma euler1D_ode {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {w₀ : ℝ → ℝ} (hw₀ : Good1D rho w₀) (k : ℕ) (y : ℝ) :
    deriv (deriv (euler1D hr htau hw₀ (k + 1))) y =
      (rho y / tau) * (euler1D hr htau hw₀ (k + 1) y - euler1D hr htau hw₀ k y) :=
  res1D_ode hr htau (euler1DPair hr htau hw₀ k).2 y

-- 3-line discrete elliptic comparison principle on [a, b]

lemma discrete_subsol_step {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {a b : ℝ} (hab : a < b) {w_prev w_cur V_prev V_cur : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w_cur) (hV : ContDiff ℝ 2 V_cur)
    (hw_ode : ∀ y ∈ Ioo a b, deriv (deriv w_cur) y = (rho y / tau) * (w_cur y - w_prev y))
    (hV_sub : ∀ y ∈ Ioo a b, (rho y / tau) * (V_cur y - V_prev y) ≤ deriv (deriv V_cur) y)
    (hprev : ∀ y ∈ Icc a b, V_prev y ≤ w_prev y)
    (ha : V_cur a ≤ w_cur a) (hb : V_cur b ≤ w_cur b) :
    ∀ y ∈ Icc a b, V_cur y ≤ w_cur y := by
  intro y₀ hy₀
  by_contra hlt; push Not at hlt
  let d : ℝ → ℝ := fun y => V_cur y - w_cur y
  have hd_c2 : ContDiff ℝ 2 d := hV.sub hw
  obtain ⟨ym, hym, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y₀, hy₀⟩ hd_c2.continuous.continuousOn
  have hd_pos : 0 < d ym := (sub_pos.2 hlt).trans_le (hmax hy₀)
  have hne_a : ym ≠ a := fun h => by subst h; dsimp only [d] at hd_pos; linarith
  have hne_b : ym ≠ b := fun h => by subst h; dsimp only [d] at hd_pos; linarith
  have hint : ym ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hym.1 (Ne.symm hne_a), lt_of_le_of_ne hym.2 hne_b⟩
  have hloc : IsLocalMax d ym := by
    filter_upwards [Ioo_mem_nhds hint.1 hint.2] with y hy using hmax ⟨hy.1.le, hy.2.le⟩
  have hd1 : ∀ y, HasDerivAt d (deriv V_cur y - deriv w_cur y) y := fun y =>
    (hV.differentiable (by norm_num) y).hasDerivAt.sub
      (hw.differentiable (by norm_num) y).hasDerivAt
  have hdeq : deriv d = fun y => deriv V_cur y - deriv w_cur y :=
    funext fun y => (hd1 y).deriv
  have hdV2 : Differentiable ℝ (deriv V_cur) :=
    (contDiff_succ_iff_deriv.1 hV).2.2.differentiable one_ne_zero
  have hdw2 : Differentiable ℝ (deriv w_cur) :=
    (contDiff_succ_iff_deriv.1 hw).2.2.differentiable one_ne_zero
  have hd2_le : deriv (deriv d) ym ≤ 0 := second_deriv_nonpos_of_isLocalMax
    (fun y => (hd1 y).differentiableAt)
    (by rw [hdeq]; exact (hdV2 ym).sub (hdw2 ym)) hloc
  have hd2_eq : deriv (deriv d) ym = deriv (deriv V_cur) ym - deriv (deriv w_cur) ym := by
    rw [hdeq]; exact ((hdV2 ym).hasDerivAt.sub (hdw2 ym).hasDerivAt).deriv
  rw [hd2_eq, hw_ode ym hint] at hd2_le
  have hsub := hV_sub ym hint
  have hp := hprev ym hym
  have hpos_diff : 0 < (rho ym / tau) * ((V_cur ym - V_prev ym) - (w_cur ym - w_prev ym)) :=
    mul_pos (div_pos (rho_pos hr ym) htau) (by dsimp only [d] at hd_pos; linarith)
  linarith

-- Base lower bound: w_k(0) ≥ 1/2 for all k with k * τ ≤ 1

lemma euler1D_base_zero {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {w₀ : ℝ → ℝ} (hw₀ : Good1D rho w₀) (hone : ∀ y ∈ Icc (-2 : ℝ) 2, w₀ y = 1) :
    ∀ k : ℕ, (k : ℝ) * tau ≤ 1 → (1 / 2 : ℝ) ≤ euler1D hr htau hw₀ k 0 := by
  let V : ℕ → ℝ → ℝ := fun k y => 1 - (y ^ 2 + 2 * (k : ℝ) * tau) / 4
  have hall : ∀ k : ℕ, ∀ y ∈ Icc (-2 : ℝ) 2, V k y ≤ euler1D hr htau hw₀ k y := by
    intro k; induction k with
    | zero =>
      intro y hy; change V 0 y ≤ w₀ y; rw [hone y hy]
      dsimp only [V]; nlinarith [sq_nonneg y]
    | succ k ih =>
      refine discrete_subsol_step hr htau (by norm_num : (-2 : ℝ) < 2)
        ((euler1D_good hr htau hw₀ (k + 1)).smooth.of_le (WithTop.coe_le_coe.2 le_top))
        (by dsimp only [V]; fun_prop)
        (fun y _ => euler1D_ode hr htau hw₀ k y)
        (fun y hy => ?_) ih ?_ ?_
      · have hrho1 : rho y = 1 := hr.2.2.1 y (by linarith [hy.2])
        have hd1 : deriv (V (k + 1)) = fun z => -z / 2 := funext fun z => by
          dsimp only [V]
          exact (((hasDerivAt_const z (1 : ℝ)).sub
            (((hasDerivAt_pow 2 z).add_const _).div_const 4)).deriv).trans (by ring)
        have hd2 : deriv (deriv (V (k + 1))) y = -(1 / 2 : ℝ) := by
          rw [hd1]
          exact (((hasDerivAt_id y).neg.div_const 2).deriv).trans (by ring)
        rw [hrho1, hd2]
        dsimp only [V]; push_cast
        have hsimp : (1 / tau) *
            ((1 - (y ^ 2 + 2 * ((k : ℝ) + 1) * tau) / 4) -
              (1 - (y ^ 2 + 2 * (k : ℝ) * tau) / 4)) = -(1 / 2 : ℝ) := by
          field_simp [htau.ne']; ring
        linarith
      · have hnn := (euler1D_good hr htau hw₀ (k + 1)).nonneg (-2)
        dsimp only [V]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · have hnn := (euler1D_good hr htau hw₀ (k + 1)).nonneg 2
        dsimp only [V]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  intro k hk
  have h0 := hall k 0 ⟨by norm_num, by norm_num⟩
  dsimp only [V] at h0; linarith

-- Explicit Green function auxiliary zetaAux on [a, a + 2h]

def zetaAux (rho : ℝ → ℝ) (a h y : ℝ) : ℝ :=
  (∫ s in a..y, (y - s) * rho s) -
    ((y - a) / (2 * h)) * ∫ s in a..(a + 2 * h), (a + 2 * h - s) * rho s

lemma zetaAux_left (rho : ℝ → ℝ) (a h : ℝ) : zetaAux rho a h a = 0 := by
  simp [zetaAux]

lemma zetaAux_right (rho : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    zetaAux rho a h (a + 2 * h) = 0 := by
  unfold zetaAux
  have h1 : (a + 2 * h - a) / (2 * h) = 1 := by
    rw [add_sub_cancel_left]; exact div_self (by positivity)
  rw [h1, one_mul, sub_self]

lemma zetaAux_derivs {rho : ℝ → ℝ} (hr : RhoValid rho) (a h : ℝ) :
    ContDiff ℝ 2 (zetaAux rho a h) ∧
      ∀ y : ℝ, deriv (deriv (zetaAux rho a h)) y = rho y := by
  let I1 : ℝ → ℝ := fun y => ∫ s in a..y, rho s
  let I2 : ℝ → ℝ := fun y => ∫ s in a..y, s * rho s
  let C : ℝ := ((2 * h)⁻¹) * ∫ s in a..(a + 2 * h), (a + 2 * h - s) * rho s
  have hrc : Continuous rho := hr.1.continuous
  have hsrc : Continuous (fun s => s * rho s) := continuous_id.mul hrc
  have hI1' : ∀ y, HasDerivAt I1 (rho y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hrc.intervalIntegrable a y)
      (hrc.stronglyMeasurableAtFilter volume (𝓝 y)) hrc.continuousAt
  have hI2' : ∀ y, HasDerivAt I2 (y * rho y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hsrc.intervalIntegrable a y)
      (hsrc.stronglyMeasurableAtFilter volume (𝓝 y)) hsrc.continuousAt
  have heq : zetaAux rho a h = fun y => y * I1 y - I2 y - (y - a) * C := by
    ext y; unfold zetaAux
    have hsplit : (∫ s in a..y, (y - s) * rho s) = y * I1 y - I2 y := by
      have hfn : (fun s => (y - s) * rho s) = fun s => y * rho s - s * rho s := by ext s; ring
      rw [hfn, intervalIntegral.integral_sub ((hrc.intervalIntegrable a y).const_mul y)
        (hsrc.intervalIntegrable a y), intervalIntegral.integral_const_mul]
    rw [hsplit]; dsimp only [C]; ring
  have hd1 : ∀ y, HasDerivAt (zetaAux rho a h) (I1 y - C) y := fun y => by
    rw [heq]
    have h0 := (((hasDerivAt_id y).mul (hI1' y)).sub (hI2' y)).sub
      (((hasDerivAt_id y).sub_const a).mul_const C)
    exact h0.congr_deriv (by simp only [id_eq]; ring)
  have hd1_eq : deriv (zetaAux rho a h) = fun y => I1 y - C :=
    funext fun y => (hd1 y).deriv
  have hd2 : ∀ y, HasDerivAt (deriv (zetaAux rho a h)) (rho y) y := fun y => by
    rw [hd1_eq]; simpa using (hI1' y).sub_const C
  have hc2 : ContDiff ℝ 2 (zetaAux rho a h) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hd1 y).differentiableAt, by simp, ?_⟩
    rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hd2 y).differentiableAt, by simp, ?_⟩
    rw [show deriv (deriv (zetaAux rho a h)) = rho from funext fun y => (hd2 y).deriv]
    exact contDiff_zero.2 hrc
  exact ⟨hc2, fun y => (hd2 y).deriv⟩

lemma zetaAux_bounds {rho : ℝ → ℝ} (hr : RhoValid rho) (a : ℝ) {h : ℝ} (hh : 0 < h)
    {y : ℝ} (hy : y ∈ Icc a (a + 2 * h)) :
    -(h ^ 2 + (h / 2) * ∫ s in a..(a + 2 * h), (rho s - 1)) ≤ zetaAux rho a h y ∧
      zetaAux rho a h y ≤ 0 := by
  let th : ℝ := (y - a) / (2 * h)
  have hth0 : 0 ≤ th := div_nonneg (sub_nonneg.2 hy.1) (by positivity)
  have hth1 : th ≤ 1 := (div_le_one (by positivity)).2 (by linarith [hy.2])
  have hrc : Continuous rho := hr.1.continuous
  let K : ℝ → ℝ := fun s => (if s ≤ y then y - s else 0) - th * (a + 2 * h - s)
  have hK_int : IntervalIntegrable (fun s => K s * rho s) volume a (a + 2 * h) := by
    have h1 : Continuous (fun s => max (y - s) 0 - th * (a + 2 * h - s)) := by fun_prop
    refine (h1.mul hrc).intervalIntegrable a (a + 2 * h) |>.congr fun s _ => ?_
    dsimp only [K]
    change (max (y - s) 0 - th * (a + 2 * h - s)) * rho s = K s * rho s
    dsimp only [K]
    by_cases hs : s ≤ y
    · rw [if_pos hs, max_eq_left (sub_nonneg.2 hs)]
    · rw [if_neg hs, max_eq_right (by linarith)]
  have hzeta : zetaAux rho a h y = ∫ s in a..(a + 2 * h), K s * rho s := by
    unfold zetaAux
    have hsplit : (∫ s in a..(a + 2 * h), (if s ≤ y then y - s else 0) * rho s) =
        ∫ s in a..y, (y - s) * rho s := by
      have hiL : IntervalIntegrable (fun s => (if s ≤ y then y - s else 0) * rho s)
          volume a y :=
        (((continuous_const.sub continuous_id).mul hrc).intervalIntegrable a y).congr
          fun s hs => by
            rw [uIoc_of_le hy.1] at hs
            change (y - s) * rho s = (if s ≤ y then y - s else 0) * rho s
            rw [if_pos hs.2]
      have hiR : IntervalIntegrable (fun s => (if s ≤ y then y - s else 0) * rho s)
          volume y (a + 2 * h) :=
        (IntervalIntegrable.zero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume y (a + 2 * h)).congr
          fun s hs => by
            rw [uIoc_of_le hy.2] at hs
            change (0 : ℝ) = (if s ≤ y then y - s else 0) * rho s
            rw [if_neg (not_le.2 hs.1), zero_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
      have hL : (∫ s in a..y, (if s ≤ y then y - s else 0) * rho s) =
          ∫ s in a..y, (y - s) * rho s :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
          rw [uIoc_of_le hy.1] at hs; simp [hs.2])
      have hR : (∫ s in y..(a + 2 * h), (if s ≤ y then y - s else 0) * rho s) = 0 := by
        have hcon : (∫ s in y..(a + 2 * h), (if s ≤ y then y - s else 0) * rho s) =
            ∫ _ in y..(a + 2 * h), (0 : ℝ) :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
            rw [uIoc_of_le hy.2] at hs
            rw [if_neg (not_le.2 hs.1), zero_mul])
        rw [hcon, intervalIntegral.integral_zero]
      rw [hL, hR, add_zero]
    have hi1 : IntervalIntegrable (fun s => (if s ≤ y then y - s else 0) * rho s)
        volume a (a + 2 * h) := by
      have hc : Continuous (fun s => max (y - s) 0 * rho s) := by fun_prop
      refine (hc.intervalIntegrable a (a + 2 * h)).congr fun s _ => ?_
      by_cases hs : s ≤ y
      · simp [hs]
      · simp [hs, (not_le.1 hs).le]
    have hi2 : IntervalIntegrable (fun s => th * ((a + 2 * h - s) * rho s))
        volume a (a + 2 * h) :=
      (((continuous_const.sub continuous_id).mul hrc).const_mul th).intervalIntegrable
        a (a + 2 * h)
    rw [← hsplit, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ => by dsimp only [K, th]; ring
  have hK_bd : ∀ s ∈ Icc a (a + 2 * h), -(h / 2) ≤ K s ∧ K s ≤ 0 := fun s hs => by
    have hy_eq : y - a = 2 * h * th := by dsimp only [th]; field_simp [hh.ne']
    have hprod : th * (1 - th) ≤ 1 / 4 := by nlinarith [sq_nonneg (th - 1 / 2)]
    dsimp only [K]
    by_cases hsy : s ≤ y
    · rw [if_pos hsy]
      have hval : (y - s) - th * (a + 2 * h - s) = -(1 - th) * (s - a) := by linarith
      rw [hval]
      have hle : s - a ≤ 2 * h * th := by linarith
      constructor
      · have h1 : (1 - th) * (s - a) ≤ (1 - th) * (2 * h * th) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
        nlinarith
      · nlinarith [hs.1]
    · rw [if_neg hsy]
      have hle : a + 2 * h - s ≤ 2 * h * (1 - th) := by linarith
      constructor
      · have h1 : th * (a + 2 * h - s) ≤ th * (2 * h * (1 - th)) :=
          mul_le_mul_of_nonneg_left hle hth0
        nlinarith
      · nlinarith [hs.2]
  rw [hzeta]
  have hab : a ≤ a + 2 * h := by linarith
  have h_le : (∫ s in a..(a + 2 * h), K s * rho s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_nonpos measurableSet_Ioc fun s hs =>
      mul_nonpos_of_nonpos_of_nonneg (hK_bd s ⟨hs.1.le, hs.2⟩).2 (rho_pos hr s).le
  have h_ge : (∫ s in a..(a + 2 * h), (-(h / 2)) * rho s) ≤
      ∫ s in a..(a + 2 * h), K s * rho s :=
    intervalIntegral.integral_mono_on hab
      ((hrc.const_mul (-(h / 2))).intervalIntegrable a (a + 2 * h)) hK_int
      fun s hs => mul_le_mul_of_nonneg_right (hK_bd s hs).1 (rho_pos hr s).le
  have hrho_int : (∫ s in a..(a + 2 * h), rho s) =
      2 * h + ∫ s in a..(a + 2 * h), (rho s - 1) := by
    rw [intervalIntegral.integral_sub (hrc.intervalIntegrable a (a + 2 * h))
      intervalIntegrable_const]
    simp [add_sub_cancel_left]
  rw [intervalIntegral.integral_const_mul, hrho_int] at h_ge
  exact ⟨by linarith, h_le⟩

-- One spatial hop: w_l(a) ≥ μ on [k₁, k₁ + d] ==> w_{k₁ + d}(y) ≥ μ / 4 on [a + h/2, a + h]

lemma euler1D_hop {rho : ℝ → ℝ} (hr : RhoValid rho) {tau : ℝ} (htau : 0 < tau)
    {w₀ : ℝ → ℝ} (hw₀ : Good1D rho w₀)
    {a h mu : ℝ} (hh : 0 < h) (hmu : 0 ≤ mu)
    {k₁ d : ℕ} (hd : 1 ≤ d)
    (hdt : 8 * h ^ 2 + 4 * h * (∫ s in a..(a + 2 * h), (rho s - 1)) ≤ (d : ℝ) * tau)
    (hleft : ∀ l : ℕ, k₁ ≤ l → l ≤ k₁ + d → mu ≤ euler1D hr htau hw₀ l a) :
    ∀ y ∈ Icc (a + h / 2) (a + h),
      (1 / 4 : ℝ) * mu ≤ euler1D hr htau hw₀ (k₁ + d) y := by
  let del : ℝ := (d : ℝ) * tau
  have hdel : 0 < del := mul_pos (Nat.cast_pos.2 (by omega)) htau
  let psi : ℝ → ℝ := fun y => 1 - (y - a) / (2 * h)
  let V : ℕ → ℝ → ℝ := fun j y =>
    mu * (((j : ℝ) * tau / del) * psi y + del⁻¹ * zetaAux rho a h y)
  obtain ⟨hz_c2, hz_d2⟩ := zetaAux_derivs hr a h
  have hall : ∀ j : ℕ, j ≤ d →
      ∀ y ∈ Icc a (a + 2 * h), V j y ≤ euler1D hr htau hw₀ (k₁ + j) y := by
    intro j; induction j with
    | zero =>
      intro _ y hy
      dsimp only [V]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      have hz0 := (zetaAux_bounds hr a hh hy).2
      have hneg : mu * (del⁻¹ * zetaAux rho a h y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hmu (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hdel.le) hz0)
      simpa using hneg.trans ((euler1D_good hr htau hw₀ k₁).nonneg y)
    | succ j ih =>
      intro hjd
      have hj_le : j ≤ d := by omega
      refine discrete_subsol_step hr htau (by linarith : a < a + 2 * h)
        ((euler1D_good hr htau hw₀ (k₁ + j + 1)).smooth.of_le (WithTop.coe_le_coe.2 le_top))
        (contDiff_const.mul
          ((contDiff_const.mul (by dsimp only [psi]; fun_prop)).add
            (contDiff_const.mul hz_c2)))
        (fun y _ => euler1D_ode hr htau hw₀ (k₁ + j) y)
        (fun y hy => ?_) (ih hj_le) ?_ ?_
      · have hpsi_le : psi y ≤ 1 := by
          dsimp only [psi]
          have hnn : 0 ≤ (y - a) / (2 * h) := div_nonneg (by linarith [hy.1]) (by positivity)
          linarith
        have hVdiff : V (j + 1) y - V j y = mu * (tau / del) * psi y := by
          dsimp only [V]; push_cast; ring
        have hVd2 : deriv (deriv (V (j + 1))) y = mu * del⁻¹ * rho y := by
          let c1 := ((j + 1 : ℕ) : ℝ) * tau / del
          have hd1 : deriv (V (j + 1)) =
              fun z => mu * (c1 * (-(2 * h)⁻¹) + del⁻¹ * deriv (zetaAux rho a h) z) :=
            funext fun z => by
              have hp : HasDerivAt psi (-(2 * h)⁻¹) z := by
                dsimp only [psi]
                have h0 := (hasDerivAt_const z (1 : ℝ)).sub
                  (((hasDerivAt_id z).sub_const a).div_const (2 * h))
                exact h0.congr_deriv (by ring)
              have hza : HasDerivAt (zetaAux rho a h) (deriv (zetaAux rho a h) z) z :=
                (hz_c2.differentiable (by norm_num) z).hasDerivAt
              exact (((hp.const_mul c1).add (hza.const_mul del⁻¹)).const_mul mu).deriv
          rw [hd1]
          have hza2 : HasDerivAt (deriv (zetaAux rho a h)) (rho y) y := by
            rw [← hz_d2 y]
            exact ((contDiff_succ_iff_deriv.1 hz_c2).2.2.differentiable one_ne_zero y).hasDerivAt
          have h0 := (((hza2.const_mul del⁻¹).const_add (c1 * (-(2 * h)⁻¹))).const_mul mu).deriv
          rw [h0]; ring
        rw [hVdiff, hVd2]
        have hlhs : (rho y / tau) * (mu * (tau / del) * psi y) =
            (mu * del⁻¹ * rho y) * psi y := by field_simp [htau.ne', hdel.ne']
        rw [hlhs]
        have hmnn : 0 ≤ mu * del⁻¹ * rho y := mul_nonneg (mul_nonneg hmu (inv_nonneg.2 hdel.le)) (rho_pos hr y).le
        exact mul_le_of_le_one_right hmnn hpsi_le
      · dsimp only [V, psi]
        rw [zetaAux_left, mul_zero, add_zero, sub_self, zero_div, sub_zero, mul_one]
        have hle1 : ((j + 1 : ℕ) : ℝ) * tau / del ≤ 1 :=
          (div_le_one hdel).2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hjd) htau.le)
        exact (mul_le_of_le_one_right hmu hle1).trans
          (hleft (k₁ + j + 1) (by omega) (by omega))
      · dsimp only [V, psi]
        rw [zetaAux_right rho a hh, mul_zero, add_zero,
          add_sub_cancel_left, div_self (by positivity : (2 : ℝ) * h ≠ 0), sub_self, mul_zero, mul_zero]
        exact (euler1D_good hr htau hw₀ (k₁ + j + 1)).nonneg _
  intro y hy
  have hy_big : y ∈ Icc a (a + 2 * h) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine le_trans ?_ (hall d le_rfl y hy_big)
  dsimp only [V, psi]
  have h1 : (d : ℝ) * tau / del = 1 := div_self hdel.ne'
  rw [h1, one_mul]
  have hpsi_ge : (1 / 2 : ℝ) ≤ 1 - (y - a) / (2 * h) := by
    have hle : (y - a) / (2 * h) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hy.2]
    linarith
  have hz_ge : -(1 / 8 : ℝ) ≤ del⁻¹ * zetaAux rho a h y := by
    have hb := (zetaAux_bounds hr a hh hy_big).1
    have hle : h ^ 2 + (h / 2) * (∫ s in a..(a + 2 * h), (rho s - 1)) ≤ del / 8 := by
      dsimp only [del] at hdt ⊢; linarith
    have h2 : -(del / 8) ≤ zetaAux rho a h y := by linarith
    calc -(1 / 8 : ℝ) = del⁻¹ * (-(del / 8)) := by field_simp [hdel.ne']
      _ ≤ del⁻¹ * zetaAux rho a h y := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hdel.le)
  nlinarith

-- K-step propagation from y = 0 to any yn > 0 for every t ∈ (0, 1]

theorem euler1D_propagate {rho : ℝ → ℝ} (hr : RhoValid rho)
    {w₀ : ℝ → ℝ} (hw₀ : Good1D rho w₀) (hone : ∀ y ∈ Icc (-2 : ℝ) 2, w₀ y = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {yn : ℝ} (hyn : 0 < yn) :
    let K : ℕ := Nat.ceil (16 * yn * (yn + 2) / t) + 1
    let h : ℝ := yn / (K : ℝ)
    ∀ m : ℕ, (hm : 2 * K + 1 ≤ m) →
      ∀ y ∈ Icc (yn - h / 2) yn,
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ K ≤
          euler1D hr (div_pos ht0 (Nat.cast_pos.2 (by omega : 0 < m))) hw₀ m y := by
  intro K h m hm
  have hK_pos : 0 < K := Nat.succ_pos _
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK_pos
  have hh : 0 < h := div_pos hyn hKR_pos
  have hK_gt : 16 * yn * (yn + 2) / t < (K : ℝ) := by
    dsimp only [K]; push_cast; linarith [Nat.le_ceil (16 * yn * (yn + 2) / t)]
  have hh_lt : h < t / (16 * (yn + 2)) := by
    dsimp only [h]
    rw [div_lt_div_iff₀ hKR_pos (by positivity)]
    have h1 := (div_lt_iff₀ ht0).1 hK_gt
    nlinarith
  have hm_pos : 0 < m := by omega
  have htau : 0 < t / (m : ℝ) := div_pos ht0 (Nat.cast_pos.2 hm_pos)
  set tau : ℝ := t / (m : ℝ)
  let a : ℕ → ℝ := fun j => (j : ℝ) * h
  let qInt : ℕ → ℝ := fun j => ∫ s in (a j)..(a j + 2 * h), (rho s - 1)
  have hq_nn : ∀ j, 0 ≤ qInt j := fun j =>
    intervalIntegral.integral_nonneg (by linarith) fun s _ => sub_nonneg.2 (hr.2.1 s)
  let delJ : ℕ → ℝ := fun j => 8 * h ^ 2 + 4 * h * qInt j
  have hdelJ_pos : ∀ j, 0 < delJ j := fun j => by
    dsimp only [delJ]; nlinarith [hq_nn j, sq_pos_of_pos hh]
  let dJ : ℕ → ℕ := fun j => Nat.ceil (delJ j / tau)
  have hdJ_ge1 : ∀ j, 1 ≤ dJ j := fun j =>
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos (hdelJ_pos j) htau)).ne'
  have hdJ_tau : ∀ j, delJ j ≤ (dJ j : ℝ) * tau := fun j =>
    (div_le_iff₀ htau).1 (Nat.le_ceil (delJ j / tau))
  have hq_sum : (∑ j ∈ Finset.range K, qInt j) ≤ 2 := by
    have hcont : Continuous (fun s => rho s - 1) := hr.1.continuous.sub continuous_const
    have hsplit : ∀ j, qInt j =
        (∫ s in (a j)..(a (j + 1)), (rho s - 1)) +
          ∫ s in (a (j + 1))..(a (j + 2)), (rho s - 1) := fun j => by
      dsimp only [qInt, a]; push_cast
      have h1 : (j : ℝ) * h + 2 * h = ((j : ℝ) + 2) * h := by ring
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable ((j : ℝ) * h) (((j : ℝ) + 1) * h))
        (hcont.intervalIntegrable (((j : ℝ) + 1) * h) (((j : ℝ) + 2) * h))]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hS1 : (∑ j ∈ Finset.range K, ∫ s in (a j)..(a (j + 1)), (rho s - 1)) =
        ∫ s in (a 0)..(a K), (rho s - 1) :=
      intervalIntegral.sum_integral_adjacent_intervals fun j _ => hcont.intervalIntegrable _ _
    have hS2 : (∑ j ∈ Finset.range K, ∫ s in (a (j + 1))..(a (j + 2)), (rho s - 1)) =
        ∫ s in (a 1)..(a (K + 1)), (rho s - 1) :=
      intervalIntegral.sum_integral_adjacent_intervals (f := fun s => rho s - 1)
        (a := fun j => a (j + 1)) fun j _ => hcont.intervalIntegrable _ _
    rw [hS1, hS2]
    have hle1 : (∫ s in (a 0)..(a K), (rho s - 1)) ≤ 1 :=
      hr.2.2.2 _ _ (by dsimp only [a]; rw [Nat.cast_zero, zero_mul]; positivity)
    have hle2 : (∫ s in (a 1)..(a (K + 1)), (rho s - 1)) ≤ 1 :=
      hr.2.2.2 _ _ (by dsimp only [a]; push_cast; nlinarith)
    linarith
  have hdel_sum : (∑ j ∈ Finset.range K, delJ j) ≤ t / 2 := by
    have heq : (∑ j ∈ Finset.range K, delJ j) =
        (K : ℝ) * (8 * h ^ 2) + 4 * h * ∑ j ∈ Finset.range K, qInt j := by
      simp only [delJ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
    have hKh : (K : ℝ) * h = yn := mul_div_cancel₀ yn hKR_pos.ne'
    rw [heq]
    calc (K : ℝ) * (8 * h ^ 2) + 4 * h * ∑ j ∈ Finset.range K, qInt j
        ≤ 8 * h * ((K : ℝ) * h) + 4 * h * 2 := by
          have : (K : ℝ) * (8 * h ^ 2) = 8 * h * ((K : ℝ) * h) := by ring
          rw [this]; linarith [mul_le_mul_of_nonneg_left hq_sum (by positivity : 0 ≤ 4 * h)]
      _ = 8 * h * (yn + 1) := by rw [hKh]; ring
      _ ≤ 8 * (t / (16 * (yn + 2))) * (yn + 2) := by nlinarith
      _ = t / 2 := by field_simp [show (16 * (yn + 2) : ℝ) ≠ 0 by positivity]; ring
  let DJ : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, dJ i
  have hDK_le : DJ K ≤ m := by
    have hd_upper : ∀ i, (dJ i : ℝ) < delJ i / tau + 1 :=
      fun i => Nat.ceil_lt_add_one (div_pos (hdelJ_pos i) htau).le
    have hsumR : ((DJ K : ℕ) : ℝ) < (m : ℝ) + 1 := by
      dsimp only [DJ]; push_cast
      calc (∑ i ∈ Finset.range K, (dJ i : ℝ))
          ≤ ∑ i ∈ Finset.range K, (delJ i / tau + 1) :=
            Finset.sum_le_sum fun i _ => (hd_upper i).le
        _ = (∑ i ∈ Finset.range K, delJ i) / tau + (K : ℝ) := by
            simp [Finset.sum_add_distrib, ← Finset.sum_div]
        _ ≤ (t / 2) / tau + (K : ℝ) :=
            add_le_add_left (div_le_div_of_nonneg_right hdel_sum htau.le) _
        _ = (m : ℝ) / 2 + (K : ℝ) := by
            dsimp only [tau]
            have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm_pos).ne'
            field_simp [ht0.ne', hm0]
        _ < (m : ℝ) + 1 := by
            have hmR : (2 : ℝ) * (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
    have hnat : DJ K < m + 1 := by exact_mod_cast hsumR
    omega
  -- Inductive propagation on j = 0 .. K
  have hind : ∀ j : ℕ, j ≤ K →
      (∀ k : ℕ, DJ j ≤ k → k ≤ m →
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j ≤ euler1D hr htau hw₀ k (a j)) ∧
      (1 ≤ j → ∀ k : ℕ, DJ j ≤ k → k ≤ m →
        ∀ y ∈ Icc (a j - h / 2) (a j),
          (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j ≤ euler1D hr htau hw₀ k y) := by
    intro j; induction j with
    | zero =>
      intro _
      refine ⟨fun k _ hkm => ?_, fun h1 => absurd h1 (by omega)⟩
      simp only [pow_zero, mul_one, a, Nat.cast_zero, zero_mul]
      refine euler1D_base_zero hr htau hw₀ hone k ?_
      calc (k : ℝ) * tau ≤ (m : ℝ) * (t / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkm) htau.le
        _ = t := mul_div_cancel₀ t (Nat.cast_pos.2 hm_pos).ne'
        _ ≤ 1 := ht1
    | succ j ih =>
      intro hjK
      obtain ⟨ih_pt, _⟩ := ih (by omega)
      have hinterval : ∀ k : ℕ, DJ (j + 1) ≤ k → k ≤ m →
          ∀ y ∈ Icc (a (j + 1) - h / 2) (a (j + 1)),
            (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) ≤ euler1D hr htau hw₀ k y := by
        intro k hDk hkm y hy
        have hDj1 : DJ (j + 1) = DJ j + dJ j := Finset.sum_range_succ dJ j
        let k₁ : ℕ := k - dJ j
        have hk_eq : k = k₁ + dJ j := by omega
        have hy' : y ∈ Icc (a j + h / 2) (a j + h) := by
          have ha1 : a (j + 1) = a j + h := by dsimp only [a]; push_cast; ring
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hhop := euler1D_hop hr htau hw₀ hh (by positivity) (hdJ_ge1 j) (hdJ_tau j)
          (k₁ := k₁) (mu := (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j)
          (fun l hl1 hl2 => ih_pt l (by omega) (by omega)) y hy'
        rw [hk_eq]
        calc (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)
            = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j) := by ring
          _ ≤ euler1D hr htau hw₀ (k₁ + dJ j) y := hhop
      exact ⟨fun k hDk hkm => hinterval k hDk hkm (a (j + 1)) ⟨by linarith, le_rfl⟩,
        fun _ => hinterval⟩
  have haK : a K = yn := mul_div_cancel₀ yn hKR_pos.ne'
  have hfin := (hind K le_rfl).2 (by omega) m hDK_le le_rfl
  rwa [haK] at hfin

/-! ### Section 4: Smooth connected complete warped cylinder `(Cyl, gCyl, μCyl)` -/

abbrev P2 : ℝ := 2 * Real.pi

lemma P2_pos : 0 < P2 := by unfold P2; positivity

instance instFactP2Pos : Fact (0 < P2) := ⟨P2_pos⟩

abbrev Cyl : Type := ℝ × AddCircle P2

def eCoord (i : Fin 2) (u : Euc 2) : ℝ := u.ofLp i

def mkEuc2 (r θ : ℝ) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r, θ]

lemma mkEuc2_zero (r θ : ℝ) : mkEuc2 r θ 0 = r := rfl

lemma mkEuc2_one (r θ : ℝ) : mkEuc2 r θ 1 = θ := rfl

lemma mkEuc2_eta (u : Euc 2) : mkEuc2 (u 0) (u 1) = u := by
  ext i; fin_cases i <;> rfl

lemma mkEuc2_add (r₁ θ₁ r₂ θ₂ : ℝ) :
    mkEuc2 (r₁ + r₂) (θ₁ + θ₂) = mkEuc2 r₁ θ₁ + mkEuc2 r₂ θ₂ := by
  ext i; fin_cases i <;> rfl

lemma contDiff_euc2_coord (i : Fin 2) : ContDiff ℝ ∞ (fun u : Euc 2 => u i) :=
  (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).contDiff

lemma contDiff_mkEuc2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun x => mkEuc2 (f₁ x) (f₂ x)) := by
  rw [show (fun x => mkEuc2 (f₁ x) (f₂ x)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun x (i : Fin 2) => ![f₁ x, f₂ x] i from rfl]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact h₁
  · exact h₂

lemma continuous_mkEuc2 : Continuous (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) :=
  (contDiff_mkEuc2 contDiff_fst contDiff_snd).continuous

def cylMk (p : ℝ × ℝ) : Cyl := (p.1, (p.2 : AddCircle P2))

def cylEuc (u : Euc 2) : Cyl := (u 0, (u 1 : AddCircle P2))

lemma continuous_cylMk : Continuous cylMk :=
  continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)

lemma isOpenMap_cylMk : IsOpenMap cylMk :=
  IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe

lemma continuous_cylEuc : Continuous cylEuc :=
  ((contDiff_euc2_coord 0).continuous).prodMk
    (QuotientAddGroup.continuous_mk.comp (contDiff_euc2_coord 1).continuous)

lemma isOpenMap_cylEuc : IsOpenMap cylEuc := by
  let hhomeo : Homeomorph (Euc 2) (ℝ × ℝ) :=
    { toFun := fun u => (u 0, u 1)
      invFun := fun p => mkEuc2 p.1 p.2
      left_inv := mkEuc2_eta
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((contDiff_euc2_coord 0).continuous).prodMk ((contDiff_euc2_coord 1).continuous)
      continuous_invFun := continuous_mkEuc2 }
  intro U hU
  have : cylEuc '' U = (cylMk ∘ hhomeo) '' U := image_congr fun u _ => Prod.ext rfl rfl
  rw [this]; exact (isOpenMap_cylMk.comp hhomeo.isOpenMap) U hU

instance instConnectedCyl : ConnectedSpace Cyl where
  toNonempty := inferInstance
  isPreconnected_univ := by
    have hsurj : Set.range cylMk = (Set.univ : Set Cyl) :=
      Set.eq_univ_of_forall fun ⟨r, z⟩ => by
        obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective z
        exact ⟨(r, θ), rfl⟩
    rw [← hsurj]
    exact (isConnected_range continuous_cylMk).isPreconnected

lemma addCircle_eq_iff_int_mul (θ₁ θ₂ : ℝ) :
    (θ₁ : AddCircle P2) = (θ₂ : AddCircle P2) ↔ ∃ m : ℤ, θ₂ = θ₁ + (m : ℝ) * P2 := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [zsmul_eq_mul] at hm; linarith⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by rw [zsmul_eq_mul]; linarith⟩

lemma addCircle_eq_on_Ico {a θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Ico a (a + P2))
    (h₂ : θ₂ ∈ Ico a (a + P2)) (heq : (θ₁ : AddCircle P2) = (θ₂ : AddCircle P2)) :
    θ₁ = θ₂ := by
  obtain ⟨m, rfl⟩ := (addCircle_eq_iff_int_mul θ₁ θ₂).1 heq
  have hP := P2_pos
  have hm1 : (-1 : ℝ) < (m : ℝ) := by
    have : -(1 * P2) < (m : ℝ) * P2 := by linarith [h₁.2, h₂.1]
    exact (mul_lt_mul_iff_left₀ hP).1 (by linarith)
  have hm2 : (m : ℝ) < 1 := by
    have : (m : ℝ) * P2 < 1 * P2 := by linarith [h₁.1, h₂.2]
    exact (mul_lt_mul_iff_left₀ hP).1 this
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by exact_mod_cast hm1
    have h2 : m < (1 : ℤ) := by exact_mod_cast hm2
    omega
  simp [hm0]

lemma equivIco_of_mem (a : ℝ) {θ : ℝ} (hθ : θ ∈ Ico a (a + P2)) :
    ((AddCircle.equivIco P2 a (θ : AddCircle P2)) : ℝ) = θ :=
  addCircle_eq_on_Ico (AddCircle.equivIco P2 a (θ : AddCircle P2)).2 hθ
    ((AddCircle.equivIco P2 a).symm_apply_apply (θ : AddCircle P2))

def cylChart (a : ℝ) : OpenPartialHomeomorph Cyl (Euc 2) where
  toFun x := mkEuc2 x.1 (AddCircle.equivIco P2 a x.2).1
  invFun := cylEuc
  source := {x : Cyl | x.2 ≠ (a : AddCircle P2)}
  target := {u : Euc 2 | u 1 ∈ Ioo a (a + P2)}
  map_source' := by
    intro x (hx : x.2 ≠ (a : AddCircle P2))
    have hmem := (AddCircle.equivIco P2 a x.2).2
    refine ⟨lt_of_le_of_ne hmem.1 fun heq => hx ?_, hmem.2⟩
    have hcoe : (((AddCircle.equivIco P2 a x.2).1 : ℝ) : AddCircle P2) = x.2 :=
      (AddCircle.equivIco P2 a).symm_apply_apply x.2
    change a = (AddCircle.equivIco P2 a x.2).1 at heq
    rw [← heq] at hcoe
    exact hcoe.symm
  map_target' := by
    intro u (hu : u 1 ∈ Ioo a (a + P2))
    change ((u 1 : ℝ) : AddCircle P2) ≠ (a : AddCircle P2)
    intro heq
    have := addCircle_eq_on_Ico ⟨hu.1.le, hu.2⟩ ⟨le_rfl, by linarith [P2_pos]⟩ heq
    linarith [hu.1]
  left_inv' := by
    rintro ⟨r, z⟩ _
    change (r, (((AddCircle.equivIco P2 a z).1 : ℝ) : AddCircle P2)) = (r, z)
    congr 1
    exact (AddCircle.equivIco P2 a).symm_apply_apply z
  right_inv' := by
    intro u (hu : u 1 ∈ Ioo a (a + P2))
    change mkEuc2 (u 0) ((AddCircle.equivIco P2 a (u 1 : AddCircle P2)).1) = u
    rw [equivIco_of_mem a ⟨hu.1.le, hu.2⟩, mkEuc2_eta]
  open_source := isOpen_ne.preimage continuous_snd
  open_target := isOpen_Ioo.preimage (contDiff_euc2_coord 1).continuous
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_def.2 fun U hU => ?_
    let S := {x : Cyl | x.2 ≠ (a : AddCircle P2)}
    let T := {u : Euc 2 | u 1 ∈ Ioo a (a + P2)}
    have hopenT : IsOpen (U ∩ T) := hU.inter (isOpen_Ioo.preimage (contDiff_euc2_coord 1).continuous)
    have himg : IsOpen (cylEuc '' (U ∩ T)) := isOpenMap_cylEuc _ hopenT
    have hpre : (Set.domRestrict S fun x : Cyl => mkEuc2 x.1 (AddCircle.equivIco P2 a x.2).1) ⁻¹' U =
        Subtype.val ⁻¹' (cylEuc '' (U ∩ T)) := by
      ext ⟨⟨r, z⟩, (hz : z ≠ (a : AddCircle P2))⟩
      simp only [Set.domRestrict_apply, mem_preimage, mem_image, mem_inter_iff]
      constructor
      · intro hUmem
        have hmem := (AddCircle.equivIco P2 a z).2
        have hgt : a < (AddCircle.equivIco P2 a z).1 := lt_of_le_of_ne hmem.1 fun heq => hz <| by
          have hc : (((AddCircle.equivIco P2 a z).1 : ℝ) : AddCircle P2) = z :=
            (AddCircle.equivIco P2 a).symm_apply_apply z
          rw [← heq] at hc; exact hc.symm
        refine ⟨mkEuc2 r (AddCircle.equivIco P2 a z).1, ⟨hUmem, ⟨hgt, hmem.2⟩⟩, ?_⟩
        change (r, (((AddCircle.equivIco P2 a z).1 : ℝ) : AddCircle P2)) = (r, z)
        congr 1; exact (AddCircle.equivIco P2 a).symm_apply_apply z
      · rintro ⟨u, ⟨huU, huT⟩, heq⟩
        have hr : u 0 = r := congr_arg Prod.fst heq
        have hz' : (u 1 : AddCircle P2) = z := congr_arg Prod.snd heq
        rw [← hr, ← hz', equivIco_of_mem a ⟨huT.1.le, huT.2⟩, mkEuc2_eta]
        exact huU
    rw [hpre]
    exact himg.preimage continuous_subtype_val
  continuousOn_invFun := continuous_cylEuc.continuousOn

lemma zero_ne_neg_pi_addCircle : ((0 : ℝ) : AddCircle P2) ≠ ((-Real.pi : ℝ) : AddCircle P2) := by
  intro heq
  have h1 : (0 : ℝ) ∈ Ico (-Real.pi) (-Real.pi + P2) := by
    unfold P2; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 : (-Real.pi : ℝ) ∈ Ico (-Real.pi) (-Real.pi + P2) := by
    unfold P2; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have := addCircle_eq_on_Ico h1 h2 heq
  linarith [Real.pi_pos]

lemma cylChart_transition_local (b : ℝ) {u : Euc 2}
    (hb : ((u 1 : ℝ) : AddCircle P2) ≠ (b : AddCircle P2)) :
    ∃ c : ℝ, (fun w : Euc 2 => cylChart b (cylEuc w)) =ᶠ[𝓝 u]
      fun w : Euc 2 => w + mkEuc2 0 c := by
  let θ' : ℝ := (AddCircle.equivIco P2 b (u 1 : AddCircle P2)).1
  have hmem : θ' ∈ Ico b (b + P2) := (AddCircle.equivIco P2 b (u 1 : AddCircle P2)).2
  have hcoe : (θ' : AddCircle P2) = (u 1 : AddCircle P2) :=
    (AddCircle.equivIco P2 b).symm_apply_apply _
  have hgt : b < θ' := lt_of_le_of_ne hmem.1 fun heq => hb (by rw [← hcoe, ← heq])
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_int_mul (u 1) θ').1 hcoe.symm
  refine ⟨(m : ℝ) * P2, ?_⟩
  let δ : ℝ := min (θ' - b) (b + P2 - θ')
  have hδ : 0 < δ := lt_min (sub_pos.2 hgt) (sub_pos.2 hmem.2)
  have hev : ∀ᶠ w : Euc 2 in 𝓝 u, |w 1 - u 1| < δ := by
    have hc : ContinuousAt (fun w : Euc 2 => |w 1 - u 1|) u :=
      (((contDiff_euc2_coord 1).continuous.sub continuous_const).abs).continuousAt
    exact hc.eventually (Iio_mem_nhds (by simpa using hδ))
  filter_upwards [hev] with w hw
  have habs := abs_lt.1 hw
  have hd1 : δ ≤ θ' - b := min_le_left _ _
  have hd2 : δ ≤ b + P2 - θ' := min_le_right _ _
  have hw_mem : w 1 + (m : ℝ) * P2 ∈ Ico b (b + P2) :=
    ⟨by linarith, by linarith⟩
  have hw_coe : ((w 1 + (m : ℝ) * P2 : ℝ) : AddCircle P2) = (w 1 : AddCircle P2) :=
    ((addCircle_eq_iff_int_mul (w 1) (w 1 + (m : ℝ) * P2)).2 ⟨m, rfl⟩).symm
  change mkEuc2 (w 0) (AddCircle.equivIco P2 b (w 1 : AddCircle P2)).1 = w + mkEuc2 0 ((m : ℝ) * P2)
  rw [← hw_coe, equivIco_of_mem b hw_mem]
  ext i; fin_cases i <;> simp [mkEuc2]

instance instChartedCyl : ChartedSpace (Euc 2) Cyl where
  atlas := {cylChart 0, cylChart (-Real.pi)}
  chartAt x :=
    @dite _ (x.2 ≠ ((0 : ℝ) : AddCircle P2)) (Classical.propDecidable _)
      (fun _ => cylChart 0) (fun _ => cylChart (-Real.pi))
  mem_chart_source x := by
    split_ifs with h
    · exact h
    · push Not at h
      change x.2 ≠ ((-Real.pi : ℝ) : AddCircle P2)
      rw [h]; exact zero_ne_neg_pi_addCircle
  chart_mem_atlas x := by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma chartAt_cyl_eq (x : Cyl) : ∃ a : ℝ, chartAt (Euc 2) x = cylChart a := by
  change ∃ a : ℝ, (@dite _ (x.2 ≠ ((0 : ℝ) : AddCircle P2)) (Classical.propDecidable _)
    (fun _ => cylChart 0) (fun _ => cylChart (-Real.pi))) = cylChart a
  split_ifs
  · exact ⟨0, rfl⟩
  · exact ⟨-Real.pi, rfl⟩

lemma chartAt_cyl_symm (x : Cyl) : ((chartAt (Euc 2) x).symm : Euc 2 → Cyl) = cylEuc := by
  obtain ⟨a, ha⟩ := chartAt_cyl_eq x; rw [ha]; rfl

instance instIsManifoldCyl : IsManifold (RModel 2) ∞ Cyl where
  compatible := by
    intro e e' he he'
    have hea : ∃ a : ℝ, e = cylChart a := by
      rcases he with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨-Real.pi, rfl⟩
    have heb : ∃ b : ℝ, e' = cylChart b := by
      rcases he' with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨-Real.pi, rfl⟩
    rcases hea with ⟨a, rfl⟩
    rcases heb with ⟨b, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    have hdir : ∀ p q : ℝ, ContDiffOn ℝ ∞ ((cylChart p).symm ≫ₕ cylChart q)
        ((cylChart p).symm ≫ₕ cylChart q).source := fun p q u hu => by
      obtain ⟨c, hev⟩ := cylChart_transition_local q hu.2
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt
    exact ⟨by simpa [contDiffPregroupoid] using hdir a b, by simpa [contDiffPregroupoid] using hdir b a⟩

lemma contMDiffAt_cylEuc (u : Euc 2) : ContMDiffAt (RModel 2) (RModel 2) ∞ cylEuc u := by
  obtain ⟨b, hb⟩ := chartAt_cyl_eq (cylEuc u)
  have hmem : cylEuc u ∈ (chartAt (Euc 2) (cylEuc u)).source := mem_chart_source (Euc 2) (cylEuc u)
  rw [contMDiffAt_iff]
  refine ⟨continuous_cylEuc.continuousAt, ?_⟩
  rw [hb] at hmem
  obtain ⟨c, hev⟩ := cylChart_transition_local b hmem
  have hext : (extChartAt (RModel 2) (cylEuc u) ∘ cylEuc) =ᶠ[𝓝 u]
      fun w : Euc 2 => w + mkEuc2 0 c := by
    filter_upwards [hev] with w hw; simpa [Function.comp_apply, hb] using hw
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hext).contDiffWithinAt

lemma contMDiff_cylEuc : ContMDiff (RModel 2) (RModel 2) ∞ cylEuc :=
  fun u => contMDiffAt_cylEuc u

lemma mfderiv_cylEuc (u : Euc 2) :
    mfderiv (RModel 2) (RModel 2) cylEuc u = ContinuousLinearMap.id ℝ (Euc 2) := by
  have hmd : MDifferentiableAt (RModel 2) (RModel 2) cylEuc u :=
    (contMDiffAt_cylEuc u).mdifferentiableAt (by simp)
  simp only [mfderiv, hmd, ↓reduceIte]
  obtain ⟨b, hb⟩ := chartAt_cyl_eq (cylEuc u)
  have hmem : cylEuc u ∈ (chartAt (Euc 2) (cylEuc u)).source := mem_chart_source (Euc 2) (cylEuc u)
  rw [hb] at hmem
  obtain ⟨c, hev⟩ := cylChart_transition_local b hmem
  have hw : writtenInExtChartAt (RModel 2) (RModel 2) u cylEuc =ᶠ[𝓝 u]
      fun w : Euc 2 => w + mkEuc2 0 c := by
    filter_upwards [hev] with w hw
    simpa [writtenInExtChartAt, Function.comp_apply, hb, chartAt_self_eq] using hw
  have hfd : HasFDerivAt (writtenInExtChartAt (RModel 2) (RModel 2) u cylEuc)
      (ContinuousLinearMap.id ℝ (Euc 2)) u := by
    simpa using ((hasFDerivAt_id u).add (hasFDerivAt_const (mkEuc2 0 c) u)).congr_of_eventuallyEq hw
  have hfe := hfd.fderiv
  simp only [range_id, fderivWithin_univ, extChartAt, OpenPartialHomeomorph.extend,
    chartAt_self_eq, modelWithCornersSelf_coe]
  exact hfe

lemma mfderiv_chartAt_symm (x : Cyl) (u : Euc 2) :
    mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u =
      ContinuousLinearMap.id ℝ (Euc 2) := by
  rw [chartAt_cyl_symm x]; exact mfderiv_cylEuc u

lemma mfderiv_chartAt (x y : Cyl) (hy : y ∈ (chartAt (Euc 2) x).source) :
    mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x) y =
      ContinuousLinearMap.id ℝ (Euc 2) := by
  obtain ⟨b, hb⟩ := chartAt_cyl_eq x
  obtain ⟨a, ha⟩ := chartAt_cyl_eq y
  have hmd : MDifferentiableAt (RModel 2) (RModel 2) (chartAt (Euc 2) x) y :=
    (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := RModel 2) x) hy).mdifferentiableAt (by simp)
  simp only [mfderiv, hmd, ↓reduceIte]
  let u : Euc 2 := chartAt (Euc 2) y y
  have hinv : cylEuc u = y := by
    rw [← chartAt_cyl_symm y]
    exact (chartAt (Euc 2) y).left_inv (mem_chart_source (Euc 2) y)
  have hub : ((u 1 : ℝ) : AddCircle P2) ≠ (b : AddCircle P2) := by
    rw [hb] at hy
    change (cylEuc u).2 ≠ (b : AddCircle P2)
    rw [hinv]; exact hy
  obtain ⟨c, hev⟩ := cylChart_transition_local b hub
  have hw : writtenInExtChartAt (RModel 2) (RModel 2) y (chartAt (Euc 2) x) =ᶠ[𝓝 u]
      fun w : Euc 2 => w + mkEuc2 0 c := by
    filter_upwards [hev] with w hw
    simpa [writtenInExtChartAt, Function.comp_apply, hb, ha, u, chartAt_self_eq, cylChart] using hw
  have hfd : HasFDerivAt (writtenInExtChartAt (RModel 2) (RModel 2) y (chartAt (Euc 2) x))
      (ContinuousLinearMap.id ℝ (Euc 2)) u := by
    simpa using ((hasFDerivAt_id u).add (hasFDerivAt_const (mkEuc2 0 c) u)).congr_of_eventuallyEq hw
  have hfe := hfd.fderiv
  simp only [range_id, fderivWithin_univ, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe]
  exact hfe

lemma contMDiff_cyl_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Cyl → F) :
    ContMDiff (RModel 2) 𝓘(ℝ, F) ∞ f ↔ ContDiff ℝ ∞ (f ∘ cylEuc) := by
  constructor
  · intro hf
    exact contMDiff_iff_contDiff.1 (hf.comp contMDiff_cylEuc)
  · intro hf x
    have hmem := mem_chart_source (Euc 2) x
    have hcomp : ContMDiffAt (RModel 2) 𝓘(ℝ, F) ∞ ((f ∘ cylEuc) ∘ chartAt (Euc 2) x) x :=
      (contMDiff_iff_contDiff.2 hf).contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hmem)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Euc 2) x).open_source.mem_nhds hmem] with y hy
    simp only [Function.comp_apply]
    have hinv : cylEuc (chartAt (Euc 2) x y) = y := by
      rw [← chartAt_cyl_symm x]; exact (chartAt (Euc 2) x).left_inv hy
    rw [hinv]

lemma isSmoothVectorField_cyl_iff (V : ∀ x : Cyl, TangentSpace (RModel 2) x) :
    IsSmoothVectorField V ↔ ContDiff ℝ ∞ (fun u : Euc 2 => (V (cylEuc u) : Euc 2)) := by
  constructor
  · intro hV
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    let x := cylEuc u
    have hx := hV x
    have heq : (fun y : Cyl => mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x) y (V y)) =ᶠ[𝓝 x]
        fun y : Cyl => (V y : Euc 2) := by
      filter_upwards [(chartAt (Euc 2) x).open_source.mem_nhds (mem_chart_source (Euc 2) x)]
        with y hy
      exact congr_arg (fun L : Euc 2 →L[ℝ] Euc 2 => L (V y)) (mfderiv_chartAt x y hy)
    have hvx : ContMDiffAt (RModel 2) (RModel 2) ∞ (fun y : Cyl => (V y : Euc 2)) x :=
      hx.congr_of_eventuallyEq heq.symm
    exact contMDiffAt_iff_contDiffAt.1 (hvx.comp u (contMDiffAt_cylEuc u))
  · intro hV x
    have hv : ContMDiff (RModel 2) (RModel 2) ∞ (fun y : Cyl => (V y : Euc 2)) :=
      (contMDiff_cyl_iff (fun y : Cyl => (V y : Euc 2))).2 hV
    refine (hv x).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Euc 2) x).open_source.mem_nhds (mem_chart_source (Euc 2) x)]
      with y hy
    exact congr_arg (fun L : Euc 2 →L[ℝ] Euc 2 => L (V y)) (mfderiv_chartAt x y hy)

lemma contMDiff_fst_cyl : ContMDiff (RModel 2) RealModel ∞ (Prod.fst : Cyl → ℝ) :=
  (contMDiff_cyl_iff Prod.fst).2 (contDiff_euc2_coord 0)

lemma mfderiv_curve_fst {γ : ℝ → Cyl} (hγ : ContMDiff RealModel (RModel 2) ∞ γ) (t : ℝ) :
    eCoord 0 (mfderiv RealModel (RModel 2) γ t (1 : ℝ)) = deriv (fun s => (γ s).1) t := by
  have h1 : MDifferentiableAt (RModel 2) RealModel Prod.fst (γ t) :=
    (contMDiff_fst_cyl (γ t)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt RealModel (RModel 2) γ t :=
    (hγ t).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp t h1 h2
  have hfst : mfderiv (RModel 2) RealModel (Prod.fst : Cyl → ℝ) (γ t) =
      EuclideanSpace.proj (0 : Fin 2) := by
    simp only [mfderiv, h1, ↓reduceIte]
    have hw : writtenInExtChartAt (RModel 2) RealModel (γ t) (Prod.fst : Cyl → ℝ) =
        fun u : Euc 2 => u 0 := by
      ext u
      simp [writtenInExtChartAt, chartAt_cyl_symm (γ t), cylEuc, chartAt_self_eq]
    rw [hw]
    have hfe := (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt (x := chartAt (Euc 2) (γ t) (γ t)) |>.fderiv
    simp only [range_id, fderivWithin_univ, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe]
    exact hfe
  have hd : deriv (Prod.fst ∘ γ) t = mfderiv RealModel RealModel (Prod.fst ∘ γ) t 1 := by
    have hcd : ContDiff ℝ ∞ (Prod.fst ∘ γ) :=
      contMDiff_iff_contDiff.1 (contMDiff_fst_cyl.comp hγ)
    have hfd := (hcd.differentiable (by simp) t).hasFDerivAt
    simp only [mfderiv, h1.comp t h2, ↓reduceIte]
    simp only [range_id, fderivWithin_univ, writtenInExtChartAt, extChartAt,
      OpenPartialHomeomorph.extend, chartAt_self_eq, modelWithCornersSelf_coe]
    exact (hfd.hasDerivAt.deriv).symm
  rw [show (fun s => (γ s).1) = Prod.fst ∘ γ from rfl, hd, hcomp, hfst]
  rfl

-- Warped metric g = dr^2 + σ(r)^2 dθ^2 for any smooth σ : ℝ → (0, 1]

def warpedInner (σ : ℝ → ℝ) (x : Cyl) :
    TangentSpace (RModel 2) x →ₗ[ℝ] TangentSpace (RModel 2) x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v =>
        eCoord 0 u * eCoord 0 v + σ x.1 ^ 2 * (eCoord 1 u * eCoord 1 v)
      map_add' := fun v₁ v₂ => by
        change eCoord 0 u * (eCoord 0 v₁ + eCoord 0 v₂) +
            σ x.1 ^ 2 * (eCoord 1 u * (eCoord 1 v₁ + eCoord 1 v₂)) = _
        ring
      map_smul' := fun c v => by
        change eCoord 0 u * (c * eCoord 0 v) +
            σ x.1 ^ 2 * (eCoord 1 u * (c * eCoord 1 v)) = _
        simp only [RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    ext v
    change (eCoord 0 u₁ + eCoord 0 u₂) * eCoord 0 v +
        σ x.1 ^ 2 * ((eCoord 1 u₁ + eCoord 1 u₂) * eCoord 1 v) =
      (eCoord 0 u₁ * eCoord 0 v + σ x.1 ^ 2 * (eCoord 1 u₁ * eCoord 1 v)) +
        (eCoord 0 u₂ * eCoord 0 v + σ x.1 ^ 2 * (eCoord 1 u₂ * eCoord 1 v))
    ring
  map_smul' c u := by
    ext v
    change (c * eCoord 0 u) * eCoord 0 v +
        σ x.1 ^ 2 * ((c * eCoord 1 u) * eCoord 1 v) =
      c * (eCoord 0 u * eCoord 0 v + σ x.1 ^ 2 * (eCoord 1 u * eCoord 1 v))
    ring

def warpedMetric (σ : ℝ → ℝ) (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r) :
    RiemannianMetric 2 Cyl where
  inner := warpedInner σ
  symm x u v := by simp only [warpedInner, LinearMap.coe_mk, AddHom.coe_mk]; ring
  pos x u hu := by
    simp only [warpedInner, LinearMap.coe_mk, AddHom.coe_mk]
    have hne : eCoord 0 u ≠ 0 ∨ eCoord 1 u ≠ 0 := by
      by_contra hall; push Not at hall
      apply hu
      exact PiLp.ext fun i => by fin_cases i; exact hall.1; exact hall.2
    have hsp : 0 < σ x.1 ^ 2 := sq_pos_of_pos (hσ_pos x.1)
    rcases hne with h0 | h1
    · have : 0 < eCoord 0 u * eCoord 0 u := mul_self_pos.2 h0
      nlinarith [mul_self_nonneg (eCoord 1 u)]
    · have : 0 < eCoord 1 u * eCoord 1 u := mul_self_pos.2 h1
      nlinarith [mul_self_nonneg (eCoord 0 u)]
  smooth V W hV hW := by
    rw [contMDiff_cyl_iff]
    have hVc := (isSmoothVectorField_cyl_iff V).1 hV
    have hWc := (isSmoothVectorField_cyl_iff W).1 hW
    have hV0 : ContDiff ℝ ∞ (fun u : Euc 2 => eCoord 0 (V (cylEuc u))) :=
      (contDiff_euc2_coord 0).comp hVc
    have hV1 : ContDiff ℝ ∞ (fun u : Euc 2 => eCoord 1 (V (cylEuc u))) :=
      (contDiff_euc2_coord 1).comp hVc
    have hW0 : ContDiff ℝ ∞ (fun u : Euc 2 => eCoord 0 (W (cylEuc u))) :=
      (contDiff_euc2_coord 0).comp hWc
    have hW1 : ContDiff ℝ ∞ (fun u : Euc 2 => eCoord 1 (W (cylEuc u))) :=
      (contDiff_euc2_coord 1).comp hWc
    have hσ0 : ContDiff ℝ ∞ (fun u : Euc 2 => σ (u 0) ^ 2) :=
      (hσ_smooth.comp (contDiff_euc2_coord 0)).pow 2
    exact (hV0.mul hW0).add (hσ0.mul (hV1.mul hW1))

-- Completeness of warpedMetric σ when 0 < σ ≤ 1

lemma curveSpeed_continuous {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {γ : ℝ → Cyl} (hγ : ContMDiff RealModel (RModel 2) ∞ γ) :
    Continuous (curveSpeed (warpedMetric σ hσ_smooth hσ_pos) γ) := by
  refine Continuous.sqrt ?_
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  let e := chartAt (Euc 2) (γ t₀)
  have hmem : γ t₀ ∈ e.source := mem_chart_source (Euc 2) (γ t₀)
  have hev : ∀ᶠ t in 𝓝 t₀, γ t ∈ e.source :=
    hγ.continuous.continuousAt.eventually (e.open_source.mem_nhds hmem)
  have hcd : ContDiffAt ℝ ∞ (e ∘ γ) t₀ := by
    have hm : ContMDiffAt RealModel (RModel 2) ∞ (e ∘ γ) t₀ :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hmem).comp t₀ (hγ t₀)
    exact contMDiffAt_iff_contDiffAt.1 hm
  obtain ⟨U, hU_nhds, hU_cd⟩ := hcd.contDiffOn (m := (1 : ℕ)) (by simp) (by simp)
  have hder_eq : ∀ᶠ t in 𝓝 t₀,
      (mfderiv RealModel (RModel 2) γ t 1 : Euc 2) = deriv (e ∘ γ) t := by
    filter_upwards [hev] with t ht
    have h1 : MDifferentiableAt (RModel 2) (RModel 2) e (γ t) :=
      (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := RModel 2) (γ t₀)) ht).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt RealModel (RModel 2) γ t :=
      (hγ t).mdifferentiableAt (by simp)
    have hcomp := congr_arg (fun L => L (1 : ℝ)) (mfderiv_comp t h1 h2)
    have hcomp' : (mfderiv RealModel (RModel 2) (e ∘ γ) t 1 : Euc 2) =
        (mfderiv RealModel (RModel 2) γ t 1 : Euc 2) := by
      have hc : (mfderiv RealModel (RModel 2) (e ∘ γ) t 1 : Euc 2) =
          mfderiv (RModel 2) (RModel 2) e (γ t) (mfderiv RealModel (RModel 2) γ t 1) := hcomp
      rw [hc]
      exact congr_arg (fun L : Euc 2 →L[ℝ] Euc 2 => L (mfderiv RealModel (RModel 2) γ t 1))
        (mfderiv_chartAt (γ t₀) (γ t) ht)
    rw [← hcomp']
    simp only [mfderiv, h1.comp t h2, ↓reduceIte, range_id, fderivWithin_univ,
      writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      modelWithCornersSelf_coe]
    rfl
  have hd_cont : ContinuousAt (deriv (e ∘ γ)) t₀ := by
    obtain ⟨V, hVU, hV_open, htV⟩ := mem_nhds_iff.1 hU_nhds
    have hc1 : ContDiffOn ℝ 1 (e ∘ γ) V := hU_cd.mono hVU
    have hdc : ContinuousOn (deriv (e ∘ γ)) V := by
      have hf : ContinuousOn (fderiv ℝ (e ∘ γ)) V :=
        (hc1.continuousOn_fderivWithin hV_open.uniqueDiffOn le_rfl).congr fun t ht =>
          (fderivWithin_of_isOpen hV_open ht).symm
      exact (hf.clm_apply continuousOn_const).congr fun t _ => rfl
    exact hdc.continuousAt (hV_open.mem_nhds htV)
  have hd0 : ContinuousAt (fun t => (deriv (e ∘ γ) t : Euc 2) 0) t₀ :=
    (contDiff_euc2_coord 0).continuous.continuousAt.comp hd_cont
  have hd1 : ContinuousAt (fun t => (deriv (e ∘ γ) t : Euc 2) 1) t₀ :=
    (contDiff_euc2_coord 1).continuous.continuousAt.comp hd_cont
  have hσc : ContinuousAt (fun t => σ (γ t).1 ^ 2) t₀ :=
    ((hσ_smooth.continuous.pow 2).comp (continuous_fst.comp hγ.continuous)).continuousAt
  refine ((hd0.mul hd0).add (hσc.mul (hd1.mul hd1))).congr ?_
  filter_upwards [hder_eq] with t ht
  change (deriv (e ∘ γ) t 0) * (deriv (e ∘ γ) t 0) +
      σ (γ t).1 ^ 2 * (deriv (e ∘ γ) t 1 * deriv (e ∘ γ) t 1) =
    eCoord 0 (mfderiv RealModel (RModel 2) γ t 1) *
        eCoord 0 (mfderiv RealModel (RModel 2) γ t 1) +
      σ (γ t).1 ^ 2 * (eCoord 1 (mfderiv RealModel (RModel 2) γ t 1) *
        eCoord 1 (mfderiv RealModel (RModel 2) γ t 1))
  rw [ht]; rfl

lemma warpedDist_upper {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (hσ_le : ∀ r, σ r ≤ 1) (r₁ θ₁ r₂ θ₂ : ℝ) :
    ∃ γ : ℝ → Cyl, ContMDiff RealModel (RModel 2) ∞ γ ∧
      γ 0 = cylMk (r₁, θ₁) ∧ γ 1 = cylMk (r₂, θ₂) ∧
      (∫ t in (0 : ℝ)..1, curveSpeed (warpedMetric σ hσ_smooth hσ_pos) γ t) ≤
        Real.sqrt ((r₂ - r₁) ^ 2 + (θ₂ - θ₁) ^ 2) := by
  let L : ℝ → Euc 2 := fun t => mkEuc2 (r₁ + t * (r₂ - r₁)) (θ₁ + t * (θ₂ - θ₁))
  have hL : ContDiff ℝ ∞ L :=
    contDiff_mkEuc2 (contDiff_const.add (contDiff_id.mul contDiff_const))
      (contDiff_const.add (contDiff_id.mul contDiff_const))
  let γ : ℝ → Cyl := cylEuc ∘ L
  have hγ : ContMDiff RealModel (RModel 2) ∞ γ :=
    contMDiff_cylEuc.comp (contMDiff_iff_contDiff.2 hL)
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · simp [γ, L, cylEuc, cylMk, mkEuc2]
  · simp [γ, L, cylEuc, cylMk, mkEuc2]
  · have hsp : ∀ t : ℝ, curveSpeed (warpedMetric σ hσ_smooth hσ_pos) γ t ≤
        Real.sqrt ((r₂ - r₁) ^ 2 + (θ₂ - θ₁) ^ 2) := fun t => by
      have hcomp := mfderiv_comp t (contMDiff_cylEuc (L t) |>.mdifferentiableAt (by simp))
        ((contMDiff_iff_contDiff.2 hL t).mdifferentiableAt (by simp))
      have hv : (mfderiv RealModel (RModel 2) γ t 1 : Euc 2) = mkEuc2 (r₂ - r₁) (θ₂ - θ₁) := by
        change (mfderiv RealModel (RModel 2) (cylEuc ∘ L) t) 1 = _
        rw [hcomp, ContinuousLinearMap.comp_apply]
        have hid : (mfderiv (RModel 2) (RModel 2) cylEuc (L t)
            (mfderiv RealModel (RModel 2) L t 1) : Euc 2) = mfderiv RealModel (RModel 2) L t 1 :=
          congr_arg (fun L' : Euc 2 →L[ℝ] Euc 2 => L' _) (mfderiv_cylEuc (L t))
        rw [hid]
        have hd : HasDerivAt L (mkEuc2 (r₂ - r₁) (θ₂ - θ₁)) t := by
          have hd0 : HasDerivAt (fun s : ℝ => r₁ + s * (r₂ - r₁)) (r₂ - r₁) t := by
            simpa using (hasDerivAt_id t).mul_const (r₂ - r₁) |>.const_add r₁
          have hd1 : HasDerivAt (fun s : ℝ => θ₁ + s * (θ₂ - θ₁)) (θ₂ - θ₁) t := by
            simpa using (hasDerivAt_id t).mul_const (θ₂ - θ₁) |>.const_add θ₁
          have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 2 =>
              ![r₁ + s * (r₂ - r₁), θ₁ + s * (θ₂ - θ₁)] i) ![r₂ - r₁, θ₂ - θ₁] t :=
            hasDerivAt_pi.2 fun i => by fin_cases i; exact hd0; exact hd1
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
            t hpi
        have hm : MDifferentiableAt RealModel (RModel 2) L t :=
          (contMDiff_iff_contDiff.2 hL t).mdifferentiableAt (by simp)
        simp only [mfderiv, hm, ↓reduceIte]
        have hfeq : fderiv ℝ L t 1 = mkEuc2 (r₂ - r₁) (θ₂ - θ₁) := by
          rw [hd.hasFDerivAt.fderiv]; simp
        simp only [range_id, fderivWithin_univ, writtenInExtChartAt, extChartAt,
          OpenPartialHomeomorph.extend, chartAt_self_eq, modelWithCornersSelf_coe]
        exact hfeq
      unfold curveSpeed
      refine Real.sqrt_le_sqrt ?_
      change eCoord 0 (mfderiv RealModel (RModel 2) γ t 1) *
          eCoord 0 (mfderiv RealModel (RModel 2) γ t 1) +
        σ (γ t).1 ^ 2 * (eCoord 1 (mfderiv RealModel (RModel 2) γ t 1) *
          eCoord 1 (mfderiv RealModel (RModel 2) γ t 1)) ≤ _
      rw [hv]; change (r₂ - r₁) * (r₂ - r₁) + σ (γ t).1 ^ 2 * ((θ₂ - θ₁) * (θ₂ - θ₁)) ≤ _
      have hsq : σ (γ t).1 ^ 2 ≤ 1 := by
        nlinarith [hσ_pos (γ t).1, hσ_le (γ t).1]
      nlinarith [sq_nonneg (θ₂ - θ₁)]
    calc (∫ t in (0 : ℝ)..1, curveSpeed (warpedMetric σ hσ_smooth hσ_pos) γ t)
        ≤ ∫ _ in (0 : ℝ)..1, Real.sqrt ((r₂ - r₁) ^ 2 + (θ₂ - θ₁) ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((curveSpeed_continuous hσ_smooth hσ_pos hγ).intervalIntegrable 0 1)
            intervalIntegrable_const fun t _ => hsp t
      _ = Real.sqrt ((r₂ - r₁) ^ 2 + (θ₂ - θ₁) ^ 2) := by simp

lemma warpedDist_set_nonempty {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (hσ_le : ∀ r, σ r ≤ 1) (x y : Cyl) :
    {L : ℝ | ∃ γ : ℝ → Cyl, ContMDiff RealModel (RModel 2) ∞ γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∫ t in (0 : ℝ)..1, curveSpeed (warpedMetric σ hσ_smooth hσ_pos) γ t) = L}.Nonempty := by
  obtain ⟨θ₁, hθ₁⟩ := QuotientAddGroup.mk_surjective x.2
  obtain ⟨θ₂, hθ₂⟩ := QuotientAddGroup.mk_surjective y.2
  obtain ⟨γ, hγ, h0, h1, _⟩ := warpedDist_upper hσ_smooth hσ_pos hσ_le x.1 θ₁ y.1 θ₂
  refine ⟨_, γ, hγ, ?_, ?_, rfl⟩
  · rw [h0]; exact Prod.ext rfl hθ₁
  · rw [h1]; exact Prod.ext rfl hθ₂

lemma warpedDist_set_bddBelow {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x y : Cyl) :
    BddBelow {L : ℝ | ∃ γ : ℝ → Cyl, ContMDiff RealModel (RModel 2) ∞ γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∫ t in (0 : ℝ)..1, curveSpeed (warpedMetric σ hσ_smooth hσ_pos) γ t) = L} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, _, _, _, rfl⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_nonneg measurableSet_Ioc fun t _ => Real.sqrt_nonneg _

lemma warpedDist_fst_le {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (hσ_le : ∀ r, σ r ≤ 1) (x y : Cyl) :
    |y.1 - x.1| ≤ riemannianDist (warpedMetric σ hσ_smooth hσ_pos) x y := by
  refine le_csInf (warpedDist_set_nonempty hσ_smooth hσ_pos hσ_le x y) ?_
  rintro _ ⟨γ, hγ, h0, h1, rfl⟩
  let g := warpedMetric σ hσ_smooth hσ_pos
  have hf : ContDiff ℝ ∞ (fun s => (γ s).1) :=
    contMDiff_iff_contDiff.1 (contMDiff_fst_cyl.comp hγ)
  have hdf : Continuous (deriv (fun s => (γ s).1)) :=
    hf.continuous_deriv (by simp)
  have hftc : y.1 - x.1 = ∫ t in (0 : ℝ)..1, deriv (fun s => (γ s).1) t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt) (hdf.intervalIntegrable 0 1)
    rw [h, h0, h1]
  have hpt : ∀ t : ℝ, |deriv (fun s => (γ s).1) t| ≤ curveSpeed g γ t := fun t => by
    rw [← mfderiv_curve_fst hγ t, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    change (eCoord 0 (mfderiv RealModel (RModel 2) γ t 1)) ^ 2 ≤
      eCoord 0 (mfderiv RealModel (RModel 2) γ t 1) *
          eCoord 0 (mfderiv RealModel (RModel 2) γ t 1) +
        σ (γ t).1 ^ 2 * (eCoord 1 (mfderiv RealModel (RModel 2) γ t 1) *
          eCoord 1 (mfderiv RealModel (RModel 2) γ t 1))
    nlinarith [sq_nonneg (σ (γ t).1),
      mul_self_nonneg (eCoord 1 (mfderiv RealModel (RModel 2) γ t 1))]
  rw [hftc]
  calc |∫ t in (0 : ℝ)..1, deriv (fun s => (γ s).1) t|
      ≤ ∫ t in (0 : ℝ)..1, |deriv (fun s => (γ s).1) t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, curveSpeed g γ t :=
        intervalIntegral.integral_mono_on zero_le_one
          (hdf.abs.intervalIntegrable 0 1)
          ((curveSpeed_continuous hσ_smooth hσ_pos hγ).intervalIntegrable 0 1)
          fun t _ => hpt t

def stepBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma stepBump_int_pos : 0 < ∫ s in (0 : ℝ)..1, (stepBump : ℝ → ℝ) s := by
  have hc : Continuous (stepBump : ℝ → ℝ) := (stepBump.contDiff (n := (1 : ℕ))).continuous
  have h1 : ∀ s ∈ Icc (1 / 2 : ℝ) (5 / 8), (stepBump : ℝ → ℝ) s = 1 := fun s hs =>
    stepBump.one_of_mem_closedBall (by
      simp only [stepBump, Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hs.1, hs.2])
  have hsub : (1 / 8 : ℝ) ≤ ∫ s in (1 / 2 : ℝ)..(5 / 8), (stepBump : ℝ → ℝ) s := by
    have heq : (∫ s in (1 / 2 : ℝ)..(5 / 8), (stepBump : ℝ → ℝ) s) =
        ∫ _ in (1 / 2 : ℝ)..(5 / 8), (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs =>
        h1 s (by rwa [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8)] at hs)
    rw [heq]; norm_num
  have hle : (∫ s in (1 / 2 : ℝ)..(5 / 8), (stepBump : ℝ → ℝ) s) ≤
      ∫ s in (0 : ℝ)..1, (stepBump : ℝ → ℝ) s := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun s => stepBump.nonneg' s)
      (Eventually.of_forall fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  linarith

def smoothStep (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, (stepBump : ℝ → ℝ) s)⁻¹ * ∫ s in (0 : ℝ)..t, (stepBump : ℝ → ℝ) s

lemma smoothStep_props :
    ContDiff ℝ ∞ smoothStep ∧
    (∀ t, 0 ≤ deriv smoothStep t) ∧
    (∀ t ≤ (1 / 4 : ℝ), smoothStep t = 0) ∧
    (∀ t ≥ (3 / 4 : ℝ), smoothStep t = 1) := by
  let C : ℝ := ∫ s in (0 : ℝ)..1, (stepBump : ℝ → ℝ) s
  have hC : 0 < C := stepBump_int_pos
  have hb : ContDiff ℝ ∞ (stepBump : ℝ → ℝ) := by
    rw [contDiff_infty]; exact fun m => stepBump.contDiff (n := m)
  have hzero : ∀ s : ℝ, |s - 1 / 2| ≥ 1 / 4 → (stepBump : ℝ → ℝ) s = 0 := fun s hs => by
    by_contra hne
    have hmem : s ∈ Function.support (stepBump : ℝ → ℝ) := hne
    rw [stepBump.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
    change |s - 1 / 2| < 1 / 4 at hmem
    linarith
  have hd : ∀ t : ℝ, HasDerivAt smoothStep (C⁻¹ * (stepBump : ℝ → ℝ) t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right
      (hb.continuous.intervalIntegrable 0 t)
      (hb.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hb.continuous.continuousAt).const_mul C⁻¹
  have hdeq : deriv smoothStep = fun t => C⁻¹ * (stepBump : ℝ → ℝ) t :=
    funext fun t => (hd t).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_infty]
    intro m
    induction m with
    | zero =>
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)
    | succ m _ =>
      refine (contDiff_succ_iff_deriv (n := (m : ℕ∞))).2 ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
      rw [hdeq]
      exact contDiff_const.mul (hb.of_le (WithTop.coe_le_coe.2 le_top))
  · intro t; rw [hdeq]; exact mul_nonneg (inv_nonneg.2 hC.le) (stepBump.nonneg' t)
  · intro t ht
    unfold smoothStep
    suffices (∫ s in (0 : ℝ)..t, (stepBump : ℝ → ℝ) s) = 0 by rw [this, mul_zero]
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    have hle : s ≤ 1 / 4 := by
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs; linarith [hs.2]
      · rw [uIcc_of_ge ht0] at hs; linarith [hs.2]
    exact hzero s (by rw [abs_of_nonpos (by linarith)]; linarith)
  · intro t ht
    unfold smoothStep
    change C⁻¹ * (∫ s in (0 : ℝ)..t, (stepBump : ℝ → ℝ) s) = 1
    have htail : (∫ s in (3 / 4 : ℝ)..t, (stepBump : ℝ → ℝ) s) = 0 :=
      (intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs
        exact hzero s (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])).trans
        intervalIntegral.integral_zero
    have htail1 : (∫ s in (3 / 4 : ℝ)..1, (stepBump : ℝ → ℝ) s) = 0 :=
      (intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le (by norm_num)] at hs
        exact hzero s (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])).trans
        intervalIntegral.integral_zero
    have heq : (∫ s in (0 : ℝ)..t, (stepBump : ℝ → ℝ) s) = C := by
      dsimp only [C]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hb.continuous.intervalIntegrable 0 (3 / 4))
          (hb.continuous.intervalIntegrable (3 / 4) t),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hb.continuous.intervalIntegrable 0 (3 / 4))
          (hb.continuous.intervalIntegrable (3 / 4) 1),
        htail, htail1]
    rw [heq, inv_mul_cancel₀ hC.ne']

lemma curveSpeed_reparam {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {γ : ℝ → Cyl} (hγ : ContMDiff RealModel (RModel 2) ∞ γ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    curveSpeed (warpedMetric σ hσ_smooth hσ_pos) (γ ∘ φ) t =
      |deriv φ t| * curveSpeed (warpedMetric σ hσ_smooth hσ_pos) γ (φ t) := by
  have h1 : MDifferentiableAt RealModel (RModel 2) γ (φ t) :=
    (hγ (φ t)).mdifferentiableAt (by simp)
  have hφm : ContMDiff RealModel RealModel ∞ φ := contMDiff_iff_contDiff.2 hφ
  have h2 : MDifferentiableAt RealModel RealModel φ t := (hφm t).mdifferentiableAt (by simp)
  have hcomp := congr_arg (fun L => L (1 : ℝ)) (mfderiv_comp t h1 h2)
  have hφd : (mfderiv RealModel RealModel φ t (1 : ℝ) : ℝ) = deriv φ t := by
    simp only [mfderiv, h2, ↓reduceIte, range_id, fderivWithin_univ, writtenInExtChartAt,
      extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, modelWithCornersSelf_coe]
    rfl
  have hv : (mfderiv RealModel (RModel 2) (γ ∘ φ) t 1 : TangentSpace (RModel 2) (γ (φ t))) =
      deriv φ t • mfderiv RealModel (RModel 2) γ (φ t) 1 := by
    have hc : (mfderiv RealModel (RModel 2) (γ ∘ φ) t 1 : TangentSpace (RModel 2) (γ (φ t))) =
        mfderiv RealModel (RModel 2) γ (φ t) (mfderiv RealModel RealModel φ t 1) := hcomp
    rw [hc]
    have h1eq : (mfderiv RealModel RealModel φ t 1 : TangentSpace RealModel (φ t)) =
        deriv φ t • (1 : TangentSpace RealModel (φ t)) :=
      hφd.trans (mul_one (deriv φ t)).symm
    rw [h1eq]
    exact (mfderiv RealModel (RModel 2) γ (φ t)).map_smul (deriv φ t) 1
  unfold curveSpeed
  have hinn : (warpedMetric σ hσ_smooth hσ_pos).inner (γ (φ t))
      (mfderiv RealModel (RModel 2) (γ ∘ φ) t 1)
      (mfderiv RealModel (RModel 2) (γ ∘ φ) t 1) =
      deriv φ t * (deriv φ t * (warpedMetric σ hσ_smooth hσ_pos).inner (γ (φ t))
        (mfderiv RealModel (RModel 2) γ (φ t) 1)
        (mfderiv RealModel (RModel 2) γ (φ t) 1)) := by
    rw [hv, map_smul, map_smul]; simp only [LinearMap.smul_apply, smul_eq_mul]
  have hmul : deriv φ t * (deriv φ t *
      (warpedMetric σ hσ_smooth hσ_pos).inner (γ (φ t))
        (mfderiv RealModel (RModel 2) γ (φ t) 1)
        (mfderiv RealModel (RModel 2) γ (φ t) 1)) =
      deriv φ t ^ 2 *
        (warpedMetric σ hσ_smooth hσ_pos).inner (γ (φ t))
          (mfderiv RealModel (RModel 2) γ (φ t) 1)
          (mfderiv RealModel (RModel 2) γ (φ t) 1) := by ring
  exact (congr_arg Real.sqrt (hinn.trans hmul)).trans
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; rfl)

lemma warpedDist_symm {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x y : Cyl) :
    riemannianDist (warpedMetric σ hσ_smooth hσ_pos) x y =
      riemannianDist (warpedMetric σ hσ_smooth hσ_pos) y x := by
  let g := warpedMetric σ hσ_smooth hσ_pos
  have hset : ∀ a b : Cyl,
      {L : ℝ | ∃ γ : ℝ → Cyl, ContMDiff RealModel (RModel 2) ∞ γ ∧ γ 0 = a ∧ γ 1 = b ∧
        (∫ t in (0 : ℝ)..1, curveSpeed g γ t) = L} ⊆
      {L : ℝ | ∃ γ : ℝ → Cyl, ContMDiff RealModel (RModel 2) ∞ γ ∧ γ 0 = b ∧ γ 1 = a ∧
        (∫ t in (0 : ℝ)..1, curveSpeed g γ t) = L} := by
    rintro a b _ ⟨γ, hγ, h0, h1, rfl⟩
    let φ : ℝ → ℝ := fun t => 1 - t
    have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub contDiff_id
    refine ⟨γ ∘ φ, hγ.comp (contMDiff_iff_contDiff.2 hφ), by simp [φ, h1], by simp [φ, h0], ?_⟩
    have hd : ∀ t, deriv φ t = -1 := fun t =>
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)).deriv
    have hsp : ∀ t, curveSpeed g (γ ∘ φ) t = curveSpeed g γ (1 - t) := fun t => by
      rw [curveSpeed_reparam hσ_smooth hσ_pos hγ hφ t, hd t, abs_neg, abs_one, one_mul]
    simp_rw [hsp]
    simp [intervalIntegral.integral_comp_sub_left (curveSpeed g γ) (1 : ℝ)]
  unfold riemannianDist
  rw [Set.Subset.antisymm (hset x y) (hset y x)]

lemma warpedDist_triangle {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (hσ_le : ∀ r, σ r ≤ 1) (x y z : Cyl) :
    riemannianDist (warpedMetric σ hσ_smooth hσ_pos) x z ≤
      riemannianDist (warpedMetric σ hσ_smooth hσ_pos) x y +
        riemannianDist (warpedMetric σ hσ_smooth hσ_pos) y z := by
  let g := warpedMetric σ hσ_smooth hσ_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨L₁, ⟨γ₁, hγ₁, h10, h11, rfl⟩, hL₁⟩ :=
    exists_lt_of_csInf_lt (warpedDist_set_nonempty hσ_smooth hσ_pos hσ_le x y)
      (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨L₂, ⟨γ₂, hγ₂, h20, h21, rfl⟩, hL₂⟩ :=
    exists_lt_of_csInf_lt (warpedDist_set_nonempty hσ_smooth hσ_pos hσ_le y z)
      (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨hτ, hτ_nn, hτ0, hτ1⟩ := smoothStep_props
  let φ₁ : ℝ → ℝ := fun t => smoothStep (2 * t)
  let φ₂ : ℝ → ℝ := fun t => smoothStep (2 * t - 1)
  have hφ₁ : ContDiff ℝ ∞ φ₁ := hτ.comp (contDiff_const.mul contDiff_id)
  have hφ₂ : ContDiff ℝ ∞ φ₂ := hτ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let γ : ℝ → Cyl := fun t => if t ≤ 1 / 2 then γ₁ (φ₁ t) else γ₂ (φ₂ t)
  have hγ : ContMDiff RealModel (RModel 2) ∞ γ := fun t => by
    rcases lt_or_ge t (9 / 16 : ℝ) with hlt | hge
    · refine ((hγ₁.comp (contMDiff_iff_contDiff.2 hφ₁)) t).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 9 / 16)
      dsimp only [γ]
      split_ifs with hle
      · rfl
      · push Not at hle
        dsimp only [φ₁, φ₂]
        dsimp only [Function.comp_apply, φ₁, φ₂]; rw [hτ1 (2 * s) (by linarith), hτ0 (2 * s - 1) (by linarith), h11, h20]
    · have hgt : (7 / 16 : ℝ) < t := by linarith
      refine ((hγ₂.comp (contMDiff_iff_contDiff.2 hφ₂)) t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : 7 / 16 < s)
      dsimp only [γ]
      split_ifs with hle
      · dsimp only [φ₁, φ₂]
        dsimp only [Function.comp_apply, φ₁, φ₂]; rw [hτ1 (2 * s) (by linarith), hτ0 (2 * s - 1) (by linarith), h11, h20]
      · rfl
  have hγ0 : γ 0 = x := by
    simp only [γ, show (0 : ℝ) ≤ 1 / 2 by norm_num, ite_true, φ₁, mul_zero,
      hτ0 0 (by norm_num), h10]
  have hγ1 : γ 1 = z := by
    simp only [γ, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ite_false, φ₂,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, hτ1 1 (by norm_num), h21]
  have hint1 : (∫ t in (0 : ℝ)..(1 / 2), curveSpeed g γ t) =
      ∫ s in (0 : ℝ)..1, curveSpeed g γ₁ s := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), curveSpeed g γ t) =
        ∫ t in (0 : ℝ)..(1 / 2), (curveSpeed g γ₁ ∘ φ₁) t * deriv φ₁ t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have hlt : t < 9 / 16 := by linarith [ht.2]
      have hev : γ =ᶠ[𝓝 t] γ₁ ∘ φ₁ := by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 9 / 16)
        dsimp only [γ]; split_ifs with hle
        · rfl
        · dsimp only [φ₁, φ₂]; dsimp only [Function.comp_apply, φ₁, φ₂]; rw [hτ1 (2 * s) (by linarith), hτ0 (2 * s - 1) (by linarith), h11, h20]
      have hmd : mfderiv RealModel (RModel 2) γ t = mfderiv RealModel (RModel 2) (γ₁ ∘ φ₁) t :=
        hev.mfderiv_eq
      have hsp : curveSpeed g γ t = curveSpeed g (γ₁ ∘ φ₁) t := by
        unfold curveSpeed; rw [hev.eq_of_nhds, hmd]
      have hd_nn : 0 ≤ deriv φ₁ t := by
        have h2d : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
          ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
        have h1d : HasDerivAt smoothStep (deriv smoothStep (2 * t)) (2 * t) :=
          (hτ.differentiable (by simp) (2 * t)).hasDerivAt
        have hd : HasDerivAt φ₁ (deriv smoothStep (2 * t) * 2) t :=
          HasDerivAt.comp (h₂ := smoothStep) (h := fun s => 2 * s) t h1d h2d
        rw [hd.deriv]; exact mul_nonneg (hτ_nn _) zero_le_two
      rw [hsp, curveSpeed_reparam hσ_smooth hσ_pos hγ₁ hφ₁ t, abs_of_nonneg hd_nn,
        mul_comm, Function.comp_apply]
    rw [hcongr, intervalIntegral.integral_comp_mul_deriv
      (fun t _ => ((hφ₁.of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero t).hasDerivAt)
      ((hφ₁.continuous_deriv (by simp)).continuousOn)
      (curveSpeed_continuous hσ_smooth hσ_pos hγ₁)]
    have h0' : φ₁ 0 = 0 := by dsimp only [φ₁]; rw [mul_zero]; exact hτ0 0 (by norm_num)
    have h1' : φ₁ (1 / 2) = 1 := by dsimp only [φ₁]; rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact hτ1 1 (by norm_num)
    rw [h0', h1']
  have hint2 : (∫ t in (1 / 2 : ℝ)..1, curveSpeed g γ t) =
      ∫ s in (0 : ℝ)..1, curveSpeed g γ₂ s := by
    have hcongr : (∫ t in (1 / 2 : ℝ)..1, curveSpeed g γ t) =
        ∫ t in (1 / 2 : ℝ)..1, (curveSpeed g γ₂ ∘ φ₂) t * deriv φ₂ t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have hgt : (7 / 16 : ℝ) < t := by linarith [ht.1]
      have hev : γ =ᶠ[𝓝 t] γ₂ ∘ φ₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : 7 / 16 < s)
        dsimp only [γ]; split_ifs with hle
        · dsimp only [φ₁, φ₂]; dsimp only [Function.comp_apply, φ₁, φ₂]; rw [hτ1 (2 * s) (by linarith), hτ0 (2 * s - 1) (by linarith), h11, h20]
        · rfl
      have hsp : curveSpeed g γ t = curveSpeed g (γ₂ ∘ φ₂) t := by
        unfold curveSpeed; rw [hev.eq_of_nhds, hev.mfderiv_eq]
      have hd_nn : 0 ≤ deriv φ₂ t := by
        have h2d : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t :=
          (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
        have h1d : HasDerivAt smoothStep (deriv smoothStep (2 * t - 1)) (2 * t - 1) :=
          (hτ.differentiable (by simp) (2 * t - 1)).hasDerivAt
        have hd : HasDerivAt φ₂ (deriv smoothStep (2 * t - 1) * 2) t :=
          HasDerivAt.comp (h₂ := smoothStep) (h := fun s => 2 * s - 1) t h1d h2d
        rw [hd.deriv]; exact mul_nonneg (hτ_nn _) zero_le_two
      rw [hsp, curveSpeed_reparam hσ_smooth hσ_pos hγ₂ hφ₂ t, abs_of_nonneg hd_nn,
        mul_comm, Function.comp_apply]
    rw [hcongr, intervalIntegral.integral_comp_mul_deriv
      (fun t _ => ((hφ₂.of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero t).hasDerivAt)
      ((hφ₂.continuous_deriv (by simp)).continuousOn)
      (curveSpeed_continuous hσ_smooth hσ_pos hγ₂)]
    have h21' : φ₂ 1 = 1 := by
      dsimp only [φ₂]; rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]; exact hτ1 1 (by norm_num)
    have h20' : φ₂ (1 / 2) = 0 := by
      dsimp only [φ₂]; rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]; exact hτ0 0 (by norm_num)
    rw [h20', h21']
  have htot : (∫ t in (0 : ℝ)..1, curveSpeed g γ t) =
      (∫ s in (0 : ℝ)..1, curveSpeed g γ₁ s) + ∫ s in (0 : ℝ)..1, curveSpeed g γ₂ s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((curveSpeed_continuous hσ_smooth hσ_pos hγ).intervalIntegrable 0 (1 / 2))
      ((curveSpeed_continuous hσ_smooth hσ_pos hγ).intervalIntegrable (1 / 2) 1),
      hint1, hint2]
  have hle : riemannianDist g x z ≤ ∫ t in (0 : ℝ)..1, curveSpeed g γ t :=
    csInf_le (warpedDist_set_bddBelow hσ_smooth hσ_pos x z) ⟨γ, hγ, hγ0, hγ1, rfl⟩
  change riemannianDist g x z ≤ riemannianDist g x y + riemannianDist g y z + ε
  change (∫ t in (0 : ℝ)..1, curveSpeed g γ₁ t) < riemannianDist g x y + ε / 2 at hL₁
  change (∫ t in (0 : ℝ)..1, curveSpeed g γ₂ t) < riemannianDist g y z + ε / 2 at hL₂
  linarith

lemma warpedMetric_isComplete {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (hσ_le : ∀ r, σ r ≤ 1) :
    IsCompleteRiemannian (warpedMetric σ hσ_smooth hσ_pos) := by
  let g := warpedMetric σ hσ_smooth hσ_pos
  intro x R
  have hcont : Continuous (fun y : Cyl => riemannianDist g x y) := by
    refine continuous_iff_continuousAt.2 fun y₀ => Metric.continuousAt_iff.2 fun ε hε => ?_
    let e := chartAt (Euc 2) y₀
    have hmem : y₀ ∈ e.source := mem_chart_source (Euc 2) y₀
    have hce : ContinuousAt e y₀ := (e.continuousOn y₀ hmem).continuousAt (e.open_source.mem_nhds hmem)
    have hev : ∀ᶠ y in 𝓝 y₀, y ∈ e.source ∧ ‖e y - e y₀‖ < ε :=
      Filter.inter_mem (e.open_source.mem_nhds hmem)
        (by
          have hmb : {u : Euc 2 | ‖u - e y₀‖ < ε} ∈ 𝓝 (e y₀) := by
            filter_upwards [Metric.ball_mem_nhds (e y₀) hε] with u hu
            rwa [Metric.mem_ball, dist_eq_norm] at hu
          exact hce.preimage_mem_nhds hmb)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨hys, hnorm⟩ := hball hy
    have h1 := warpedDist_triangle hσ_smooth hσ_pos hσ_le x y₀ y
    have h2 := warpedDist_triangle hσ_smooth hσ_pos hσ_le x y y₀
    rw [warpedDist_symm hσ_smooth hσ_pos y y₀] at h2
    have hdy : riemannianDist g y₀ y ≤ ‖e y - e y₀‖ := by
      obtain ⟨γ, hγ, h0, h1', hlen⟩ :=
        warpedDist_upper hσ_smooth hσ_pos hσ_le (e y₀ 0) (e y₀ 1) (e y 0) (e y 1)
      have hy0_eq : cylMk (e y₀ 0, e y₀ 1) = y₀ := by
        change cylEuc (e y₀) = y₀; rw [← chartAt_cyl_symm y₀]; exact e.left_inv hmem
      have hy_eq : cylMk (e y 0, e y 1) = y := by
        change cylEuc (e y) = y; rw [← chartAt_cyl_symm y₀]; exact e.left_inv hys
      have hcs : riemannianDist g y₀ y ≤ ∫ t in (0 : ℝ)..1, curveSpeed g γ t :=
        csInf_le (warpedDist_set_bddBelow hσ_smooth hσ_pos y₀ y)
          ⟨γ, hγ, h0.trans hy0_eq, h1'.trans hy_eq, rfl⟩
      have hne : Real.sqrt ((e y 0 - e y₀ 0) ^ 2 + (e y 1 - e y₀ 1) ^ 2) = ‖e y - e y₀‖ := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]
      exact (hcs.trans hlen).trans_eq hne
    rw [Real.dist_eq]
    have habs : |riemannianDist g x y - riemannianDist g x y₀| ≤ riemannianDist g y₀ y :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact (habs.trans hdy).trans_lt hnorm
  let M : ℝ := max R 0
  have hcomp : IsCompact (Icc (x.1 - M) (x.1 + M) ×ˢ (univ : Set (AddCircle P2))) :=
    isCompact_Icc.prod isCompact_univ
  refine hcomp.of_isClosed_subset (isClosed_le hcont continuous_const) fun y hy => ?_
  change riemannianDist g x y ≤ R at hy
  have hfst := (warpedDist_fst_le hσ_smooth hσ_pos hσ_le x y).trans (hy.trans (le_max_left R 0))
  rw [abs_le] at hfst
  exact ⟨⟨by linarith, by linarith⟩, trivial⟩

-- Riemannian volume measure μCyl and Fubini identity

def warpedMeasure (σ : ℝ → ℝ) : Measure Cyl :=
  Measure.map cylMk
    ((volume.withDensity (fun r : ℝ => ENNReal.ofReal (σ r))).prod
      (volume.restrict (Ico (0 : ℝ) P2)))

lemma warpedMetricDet {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x : Cyl) (u : Euc 2) :
    Real.sqrt (metricDet (warpedMetric σ hσ_smooth hσ_pos) (chartAt (Euc 2) x) u) = σ (u 0) := by
  have hms : ∀ i : Fin 2, ((mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u
      (EuclideanSpace.single i (1 : ℝ)) : TangentSpace (RModel 2) ((chartAt (Euc 2) x).symm u)) : Euc 2) =
      EuclideanSpace.single i (1 : ℝ) := fun i =>
    congr_arg (fun L : Euc 2 →L[ℝ] Euc 2 => L (EuclideanSpace.single i (1 : ℝ)))
      (mfderiv_chartAt_symm x u)
  have h0x : ((chartAt (Euc 2) x).symm u).1 = u 0 := by rw [chartAt_cyl_symm x]; rfl
  have hval : ∀ i j : Fin 2,
      (warpedMetric σ hσ_smooth hσ_pos).inner ((chartAt (Euc 2) x).symm u)
        (mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u (EuclideanSpace.single i 1))
        (mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u (EuclideanSpace.single j 1)) =
      (EuclideanSpace.single i (1 : ℝ) : Euc 2) 0 * (EuclideanSpace.single j (1 : ℝ) : Euc 2) 0 +
        σ (u 0) ^ 2 * ((EuclideanSpace.single i (1 : ℝ) : Euc 2) 1 *
          (EuclideanSpace.single j (1 : ℝ) : Euc 2) 1) := fun i j => by
    change eCoord 0 _ * eCoord 0 _ + σ (((chartAt (Euc 2) x).symm u).1) ^ 2 *
      (eCoord 1 _ * eCoord 1 _) = _
    have hc : ∀ k : Fin 2, ∀ w : TangentSpace (RModel 2) ((chartAt (Euc 2) x).symm u),
        eCoord k w = (w : Euc 2).ofLp k := fun _ _ => rfl
    have hi : ((mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u
        (EuclideanSpace.single i 1) : TangentSpace _ _) : Euc 2) = EuclideanSpace.single i 1 := hms i
    have hj : ((mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u
        (EuclideanSpace.single j 1) : TangentSpace _ _) : Euc 2) = EuclideanSpace.single j 1 := hms j
    rw [h0x, hc, hc, hc, hc, hi, hj]
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
    (EuclideanSpace.single i (1 : ℝ) : Euc 2) 0 * (EuclideanSpace.single j (1 : ℝ) : Euc 2) 0 +
      σ (u 0) ^ 2 * ((EuclideanSpace.single i (1 : ℝ) : Euc 2) 1 *
        (EuclideanSpace.single j (1 : ℝ) : Euc 2) 1)
  have hdet_eq : metricDet (warpedMetric σ hσ_smooth hσ_pos) (chartAt (Euc 2) x) u = M.det :=
    congr_arg Matrix.det (funext fun i => funext fun j => hval i j)
  rw [hdet_eq, Matrix.det_fin_two]
  dsimp only [M]
  have he00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have he01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  rw [he00, he01, he10, he11]
  have hsimp : (1 * 1 + σ (u 0) ^ 2 * (0 * 0)) * (0 * 0 + σ (u 0) ^ 2 * (1 * 1)) -
      (1 * 0 + σ (u 0) ^ 2 * (0 * 1)) * (0 * 1 + σ (u 0) ^ 2 * (1 * 0)) = σ (u 0) ^ 2 := by ring
  rw [hsimp, Real.sqrt_sq (hσ_pos (u 0)).le]

lemma measurePreserving_euc2ToProd :
    MeasurePreserving (fun u : Euc 2 => (u 0, u 1)) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _) volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

lemma lintegral_Ico_periodic (a : ℝ) {g : ℝ → ENNReal}
    (hper : ∀ θ : ℝ, g (θ + P2) = g θ) :
    (∫⁻ θ in Ico (0 : ℝ) P2, g θ) = ∫⁻ θ in Ico a (a + P2), g θ := by
  -- general shift to [0, P2) via floor
  let k : ℤ := Int.floor (a / P2)
  have hP := P2_pos
  have hk1 : (k : ℝ) * P2 ≤ a := (le_div_iff₀ hP).1 (Int.floor_le (a / P2))
  have hk2 : a < ((k : ℝ) + 1) * P2 := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (a / P2))
  let c : ℝ := a - (k : ℝ) * P2
  have hc0 : 0 ≤ c := sub_nonneg.2 hk1
  have hcP : c < P2 := by dsimp only [c]; linarith
  have hper_z : ∀ (j : ℤ) (θ : ℝ), g (θ + (j : ℝ) * P2) = g θ := by
    intro j
    have hnat : ∀ (m : ℕ) (θ : ℝ), g (θ + (m : ℝ) * P2) = g θ := by
      intro m; induction m with
      | zero => intro θ; simp
      | succ m ih =>
        intro θ; push_cast
        have he : θ + ((m : ℝ) + 1) * P2 = (θ + (m : ℝ) * P2) + P2 := by ring
        rw [he, hper, ih]
    intro θ
    rcases Int.eq_nat_or_neg j with ⟨m, rfl | rfl⟩
    · simpa using hnat m θ
    · have h0 := hnat m (θ - (m : ℝ) * P2)
      rw [sub_add_cancel] at h0
      have he : θ + ((-(m : ℤ) : ℤ) : ℝ) * P2 = θ - (m : ℝ) * P2 := by push_cast; ring
      rw [he, ← h0]
  have hshift : (∫⁻ θ in Ico a (a + P2), g θ) = ∫⁻ θ in Ico c (c + P2), g θ := by
    -- use lintegral_add_right_eq_self (μ := volume) on indicator
    have h1 := lintegral_add_right_eq_self (μ := volume)
      (fun θ : ℝ => (Ico a (a + P2)).indicator g θ) ((k : ℝ) * P2)
    rw [← lintegral_indicator measurableSet_Ico, ← h1, ← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Ico c (c + P2)
    · have ha : θ + (k : ℝ) * P2 ∈ Ico a (a + P2) := by
        dsimp only [c] at hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [indicator_of_mem ha, indicator_of_mem hθ, hper_z k θ]
    · have ha : θ + (k : ℝ) * P2 ∉ Ico a (a + P2) := by
        intro hm'; apply hθ; dsimp only [c]; exact ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
      rw [indicator_of_notMem ha, indicator_of_notMem hθ]
  rw [hshift]
  have hsplit1 : Ico (0 : ℝ) P2 = Ico 0 c ∪ Ico c P2 :=
    (Ico_union_Ico_eq_Ico hc0 hcP.le).symm
  have hsplit2 : Ico c (c + P2) = Ico c P2 ∪ Ico P2 (c + P2) :=
    (Ico_union_Ico_eq_Ico hcP.le (by linarith)).symm
  have hd1 : Disjoint (Ico (0 : ℝ) c) (Ico c P2) := Ico_disjoint_Ico_same
  have hd2 : Disjoint (Ico c P2) (Ico P2 (c + P2)) := Ico_disjoint_Ico_same
  rw [hsplit1, lintegral_union measurableSet_Ico hd1,
    hsplit2, lintegral_union measurableSet_Ico hd2, add_comm]
  congr 1
  have h1 := lintegral_add_right_eq_self (μ := volume)
    (fun θ : ℝ => (Ico P2 (c + P2)).indicator g θ) P2
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico, ← h1]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : θ ∈ Ico (0 : ℝ) c
  · have ha : θ + P2 ∈ Ico P2 (c + P2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [indicator_of_mem hθ, indicator_of_mem ha, hper θ]
  · have ha : θ + P2 ∉ Ico P2 (c + P2) := fun hm' => hθ ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
    rw [indicator_of_notMem hθ, indicator_of_notMem ha]

lemma warpedMeasure_lintegral {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {F : Cyl → ENNReal} (hF : Measurable F) :
    (∫⁻ x, F x ∂warpedMeasure σ) =
      ∫⁻ r : ℝ, ENNReal.ofReal (σ r) * ∫⁻ θ in Ico (0 : ℝ) P2, F (cylMk (r, θ)) := by
  have hσm : Measurable (fun r : ℝ => ENNReal.ofReal (σ r)) :=
    hσ_smooth.continuous.measurable.ennreal_ofReal
  have hfin : SigmaFinite (volume.withDensity (fun r : ℝ => ENNReal.ofReal (σ r))) := by
    refine ⟨⟨{ set := fun k : ℕ => Icc (-(k : ℝ) - 1) ((k : ℝ) + 1)
               set_mem := fun _ => trivial
               finite := fun k => by
                 rw [withDensity_apply _ measurableSet_Icc]
                 exact (ofReal_integral_eq_lintegral_ofReal (hσ_smooth.continuous.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -(k : ℝ) - 1) (b := (k : ℝ) + 1))) (Eventually.of_forall fun r => (hσ_pos r).le)) ▸ ENNReal.ofReal_lt_top
               spanning := eq_univ_of_forall fun r => by
                 obtain ⟨k, hk⟩ := exists_nat_gt |r|
                 have := abs_lt.1 hk
                 exact mem_iUnion.2 ⟨k, by linarith, by linarith⟩ }⟩⟩
  unfold warpedMeasure
  have hlprod : ∀ (ν₁ ν₂ : Measure ℝ) [SigmaFinite ν₁] [SigmaFinite ν₂]
      (G : ℝ × ℝ → ENNReal), Measurable G →
      (∫⁻ p, G p ∂ν₁.prod ν₂) = ∫⁻ r, ∫⁻ θ, G (r, θ) ∂ν₂ ∂ν₁ := fun _ _ _ _ G hG =>
    lintegral_prod G hG.aemeasurable
  rw [lintegral_map hF continuous_cylMk.measurable,
    @hlprod _ _ hfin inferInstance (fun p => F (cylMk p)) (hF.comp continuous_cylMk.measurable),
    lintegral_withDensity_eq_lintegral_mul₀ hσm.aemeasurable
      (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => F (cylMk p))
        (hF.comp continuous_cylMk.measurable)).aemeasurable]
  rfl

lemma warpedMeasure_isRiemannianVolume {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_pos : ∀ r, 0 < σ r) :
    IsRiemannianVolume (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) := by
  let g := warpedMetric σ hσ_smooth hσ_pos
  intro x s hs hsub
  obtain ⟨a, ha⟩ := chartAt_cyl_eq x
  have hmeas_img : MeasurableSet (chartAt (Euc 2) x '' s) := by
    have heq : chartAt (Euc 2) x '' s = (chartAt (Euc 2) x).target ∩ cylEuc ⁻¹' s := by
      ext u
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, hys, rfl⟩
        refine ⟨(chartAt (Euc 2) x).map_source (hsub hys), ?_⟩
        rw [← chartAt_cyl_symm x, (chartAt (Euc 2) x).left_inv (hsub hys)]
        exact hys
      · rintro ⟨hut, hus⟩
        refine ⟨cylEuc u, hus, ?_⟩
        rw [← chartAt_cyl_symm x]
        exact (chartAt (Euc 2) x).right_inv hut
    rw [heq]
    exact (chartAt (Euc 2) x).open_target.measurableSet.inter (hs.preimage continuous_cylEuc.measurable)
  have hRHS : (∫⁻ u in chartAt (Euc 2) x '' s,
      ENNReal.ofReal (Real.sqrt (metricDet g (chartAt (Euc 2) x) u))) =
      ∫⁻ r : ℝ, ENNReal.ofReal (σ r) *
        ∫⁻ θ in Ico a (a + P2), s.indicator (fun _ => (1 : ENNReal)) (cylMk (r, θ)) := by
    have hdet : ∀ u, Real.sqrt (metricDet g (chartAt (Euc 2) x) u) = σ (u 0) :=
      warpedMetricDet hσ_smooth hσ_pos x
    simp_rw [hdet]
    rw [← lintegral_indicator hmeas_img]
    have hmp := measurePreserving_euc2ToProd
    let H : ℝ × ℝ → ENNReal := fun p =>
      (Ioo a (a + P2)).indicator (fun _ =>
        s.indicator (fun _ => ENNReal.ofReal (σ p.1)) (cylMk p)) p.2
    have hHm : Measurable H := by
      refine Measurable.ite (measurableSet_Ioo.preimage measurable_snd) ?_ measurable_const
      exact Measurable.indicator
        (hσ_smooth.continuous.measurable.ennreal_ofReal.comp measurable_fst)
        (hs.preimage continuous_cylMk.measurable)
    have hcongr : (fun u : Euc 2 => (chartAt (Euc 2) x '' s).indicator
        (fun w => ENNReal.ofReal (σ (w 0))) u) = fun u => H (u 0, u 1) := by
      ext u
      have hmem_iff : u ∈ chartAt (Euc 2) x '' s ↔ u 1 ∈ Ioo a (a + P2) ∧ cylEuc u ∈ s := by
        constructor
        · rintro ⟨y, hys, rfl⟩
          have h1 : (chartAt (Euc 2) x y) 1 ∈ Ioo a (a + P2) := by
            have ht := (chartAt (Euc 2) x).map_source (hsub hys)
            rw [ha] at ht ⊢; exact ht
          have h2 : cylEuc (chartAt (Euc 2) x y) = y := by
            rw [← chartAt_cyl_symm x]; exact (chartAt (Euc 2) x).left_inv (hsub hys)
          exact ⟨h1, h2.symm ▸ hys⟩
        · rintro ⟨hu1, hus⟩
          refine ⟨cylEuc u, hus, ?_⟩
          rw [ha]; exact (cylChart a).right_inv hu1
      by_cases hu1 : u 1 ∈ Ioo a (a + P2)
      · by_cases hus : cylEuc u ∈ s
        · have hm : u ∈ chartAt (Euc 2) x '' s := hmem_iff.2 ⟨hu1, hus⟩
          simp [H, hm, hu1, show cylMk (u 0, u 1) = cylEuc u from rfl, hus]
        · have hm : u ∉ chartAt (Euc 2) x '' s := fun h => hus (hmem_iff.1 h).2
          simp [H, hm, hu1, show cylMk (u 0, u 1) = cylEuc u from rfl, hus]
      · have hm : u ∉ chartAt (Euc 2) x '' s := fun h => hu1 (hmem_iff.1 h).1
        simp [H, hm, hu1]
    rw [hcongr, ← lintegral_map hHm hmp.measurable, hmp.map_eq]
    change (∫⁻ p : ℝ × ℝ, H p ∂((volume : Measure ℝ).prod volume)) = _
    rw [lintegral_prod H hHm.aemeasurable]
    refine lintegral_congr fun r => ?_
    have hinner : (∫⁻ θ : ℝ, H (r, θ)) =
        ∫⁻ θ in Ico a (a + P2), ENNReal.ofReal (σ r) *
          s.indicator (fun _ => (1 : ENNReal)) (cylMk (r, θ)) := by
      have ha_not : cylMk (r, a) ∉ s := fun has => by
        have := hsub has; rw [ha] at this; exact this rfl
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun θ => ?_
      by_cases hθ : θ ∈ Ioo a (a + P2)
      · have hco : θ ∈ Ico a (a + P2) := ⟨hθ.1.le, hθ.2⟩
        by_cases hs' : cylMk (r, θ) ∈ s <;> simp [H, hθ, hco, hs']
      · by_cases hco : θ ∈ Ico a (a + P2)
        · have heq : θ = a := le_antisymm (not_lt.1 fun hlt => hθ ⟨hlt, hco.2⟩) hco.1
          subst heq
          simp [H, hθ, hco, ha_not]
        · simp [H, hθ, hco]
    have hm_ind : Measurable fun θ : ℝ => s.indicator (fun _ => (1 : ENNReal)) (cylMk (r, θ)) :=
      (measurable_const.indicator hs).comp (continuous_cylMk.comp (Continuous.prodMk_right r)).measurable
    rw [hinner, lintegral_const_mul _ hm_ind]
  rw [hRHS, ← lintegral_indicator_one hs, warpedMeasure_lintegral hσ_smooth hσ_pos
    (measurable_one.indicator hs)]
  refine lintegral_congr fun r => ?_
  congr 1
  refine lintegral_Ico_periodic a fun θ => ?_
  have hper : cylMk (r, θ + P2) = cylMk (r, θ) := by
    simp only [cylMk, Prod.mk.injEq, true_and]
    exact ((addCircle_eq_iff_int_mul θ (θ + P2)).2 ⟨1, by simp⟩).symm
  rw [hper]

lemma warpedMeasure_sigmaFinite {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r) :
    SigmaFinite (warpedMeasure σ) := by
  refine ⟨⟨{ set := fun k : ℕ => Icc (-(k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ (univ : Set (AddCircle P2))
             set_mem := fun _ => trivial
             finite := fun k => by
               have hm : MeasurableSet
                   (Icc (-(k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ (univ : Set (AddCircle P2))) :=
                 measurableSet_Icc.prod MeasurableSet.univ
               rw [← lintegral_indicator_one hm,
                 warpedMeasure_lintegral hσ_smooth hσ_pos (measurable_one.indicator hm)]
               have hle : (∫⁻ r : ℝ, ENNReal.ofReal (σ r) *
                   ∫⁻ θ in Ico (0 : ℝ) P2,
                     (Icc (-(k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ (univ : Set (AddCircle P2))).indicator
                       1 (cylMk (r, θ))) ≤
                   ENNReal.ofReal P2 *
                     ∫⁻ r in Icc (-(k : ℝ) - 1) ((k : ℝ) + 1), ENNReal.ofReal (σ r) := by
                 rw [← lintegral_const_mul _ hσ_smooth.continuous.measurable.ennreal_ofReal,
                   ← lintegral_indicator measurableSet_Icc]
                 refine lintegral_mono fun r => ?_
                 by_cases hr : r ∈ Icc (-(k : ℝ) - 1) ((k : ℝ) + 1)
                 · rw [indicator_of_mem hr]
                   have hi : (∫⁻ θ in Ico (0 : ℝ) P2,
                       (Icc (-(k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ (univ : Set (AddCircle P2))).indicator
                         1 (cylMk (r, θ))) = ENNReal.ofReal P2 := by
                     have h1 : ∀ θ, (Icc (-(k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ
                         (univ : Set (AddCircle P2))).indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 1 :=
                       fun θ => indicator_of_mem (Set.mk_mem_prod hr (mem_univ _)) _
                     simp_rw [h1]
                     simp [Real.volume_Ico]
                   rw [hi, mul_comm]
                 · rw [indicator_of_notMem hr]
                   have h0 : ∀ θ, (Icc (-(k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ
                       (univ : Set (AddCircle P2))).indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 0 :=
                     fun θ => indicator_of_notMem (fun h => hr h.1) _
                   simp_rw [h0]; simp
               refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
               exact (ofReal_integral_eq_lintegral_ofReal (hσ_smooth.continuous.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -(k : ℝ) - 1) (b := (k : ℝ) + 1))) (Eventually.of_forall fun r => (hσ_pos r).le)) ▸ ENNReal.ofReal_lt_top
             spanning := eq_univ_of_forall fun ⟨r, z⟩ => by
               obtain ⟨k, hk⟩ := exists_nat_gt |r|
               have := abs_lt.1 hk
               exact mem_iUnion.2 ⟨k, ⟨by linarith, by linarith⟩, trivial⟩ }⟩⟩

lemma warpedMeasure_integral {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {F : Cyl → ℝ} (hF : Integrable F (warpedMeasure σ)) :
    (∫ x, F x ∂warpedMeasure σ) =
      ∫ r : ℝ, (∫ θ in (0 : ℝ)..P2, F (cylMk (r, θ))) * σ r := by
  let μ₁ : Measure ℝ := volume.withDensity fun r => ENNReal.ofReal (σ r)
  let μ₂ : Measure ℝ := volume.restrict (Ico (0 : ℝ) P2)
  have hfin₁ : SigmaFinite μ₁ := by
    refine ⟨⟨{ set := fun k : ℕ => Icc (-(k : ℝ) - 1) ((k : ℝ) + 1)
               set_mem := fun _ => trivial
               finite := fun k => by
                 rw [withDensity_apply _ measurableSet_Icc]
                 exact (ofReal_integral_eq_lintegral_ofReal (hσ_smooth.continuous.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -(k : ℝ) - 1) (b := (k : ℝ) + 1))) (Eventually.of_forall fun r => (hσ_pos r).le)) ▸ ENNReal.ofReal_lt_top
               spanning := eq_univ_of_forall fun r => by
                 obtain ⟨k, hk⟩ := exists_nat_gt |r|
                 have := abs_lt.1 hk
                 exact mem_iUnion.2 ⟨k, by linarith, by linarith⟩ }⟩⟩
  have hfin₂ : SigmaFinite μ₂ := inferInstance
  have hFp : Integrable (F ∘ cylMk) (μ₁.prod μ₂) :=
    (integrable_map_measure hF.aestronglyMeasurable continuous_cylMk.aemeasurable).1 hF
  have hiprod : ∀ (ν₁ ν₂ : Measure ℝ) [SigmaFinite ν₁] [SigmaFinite ν₂]
      (G : ℝ × ℝ → ℝ), Integrable G (ν₁.prod ν₂) →
      (∫ p, G p ∂ν₁.prod ν₂) = ∫ r, ∫ θ, G (r, θ) ∂ν₂ ∂ν₁ := fun _ _ _ _ G hG =>
    integral_prod G hG
  rw [warpedMeasure, integral_map continuous_cylMk.aemeasurable hF.aestronglyMeasurable,
    @hiprod μ₁ μ₂ hfin₁ hfin₂ (fun p => F (cylMk p)) hFp,
    integral_withDensity_eq_integral_toReal_smul
      hσ_smooth.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hσ_pos r).le, mul_comm,
    intervalIntegral.integral_of_le P2_pos.le, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]

/-! ### Section 5: Differential forms, Hodge Laplacian, and `L^2` heat semigroup on `Cyl` -/

section Forms

def stdFrame (σ : ℝ → ℝ) (x : Cyl) : Fin 2 → TangentSpace (RModel 2) x :=
  ![(mkEuc2 1 0 : Euc 2), (mkEuc2 0 (σ x.1)⁻¹ : Euc 2)]

lemma stdFrame_orthonormal {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x : Cyl) :
    IsOrthonormalFrame (warpedMetric σ hσ_smooth hσ_pos) x (stdFrame σ x) := by
  intro i j
  have hs : σ x.1 ≠ 0 := (hσ_pos x.1).ne'
  fin_cases i <;> fin_cases j
  · change (1 : ℝ) * 1 + σ x.1 ^ 2 * (0 * 0) = if (0 : Fin 2) = 0 then 1 else 0; simp
  · change (1 : ℝ) * 0 + σ x.1 ^ 2 * (0 * (σ x.1)⁻¹) = if (0 : Fin 2) = 1 then 1 else 0; simp
  · change (0 : ℝ) * 1 + σ x.1 ^ 2 * ((σ x.1)⁻¹ * 0) = if (1 : Fin 2) = 0 then 1 else 0; simp
  · change (0 : ℝ) * 0 + σ x.1 ^ 2 * ((σ x.1)⁻¹ * (σ x.1)⁻¹) = if (1 : Fin 2) = 1 then 1 else 0
    simp only [↓reduceIte, mul_zero, zero_add]; field_simp [hs]

lemma tangent_expand_stdFrame {σ : ℝ → ℝ} (hσ_pos : ∀ r, 0 < σ r) (x : Cyl)
    (v : TangentSpace (RModel 2) x) :
    v = eCoord 0 v • stdFrame σ x 0 + (σ x.1 * eCoord 1 v) • stdFrame σ x 1 := by
  have hs : σ x.1 ≠ 0 := (hσ_pos x.1).ne'
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change eCoord 0 v = eCoord 0 v * 1 + (σ x.1 * eCoord 1 v) * 0; ring
  · change eCoord 1 v = eCoord 0 v * 0 + (σ x.1 * eCoord 1 v) * (σ x.1)⁻¹
    field_simp [hs]; ring

lemma orthonormalFrame_rows {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x : Cyl) {e : Fin 2 → TangentSpace (RModel 2) x}
    (he : IsOrthonormalFrame (warpedMetric σ hσ_smooth hσ_pos) x e) :
    let a00 := eCoord 0 (e 0)
    let a10 := σ x.1 * eCoord 1 (e 0)
    let a01 := eCoord 0 (e 1)
    let a11 := σ x.1 * eCoord 1 (e 1)
    a00 ^ 2 + a01 ^ 2 = 1 ∧ a10 ^ 2 + a11 ^ 2 = 1 ∧
      a00 * a10 + a01 * a11 = 0 ∧ (a00 * a11 - a01 * a10) ^ 2 = 1 := by
  intro a00 a10 a01 a11
  have hc00 : a00 ^ 2 + a10 ^ 2 = 1 := by
    have h := he 0 0; simp only [↓reduceIte] at h
    change eCoord 0 (e 0) * eCoord 0 (e 0) +
      σ x.1 ^ 2 * (eCoord 1 (e 0) * eCoord 1 (e 0)) = 1 at h
    dsimp only [a00, a10]; linarith
  have hc11 : a01 ^ 2 + a11 ^ 2 = 1 := by
    have h := he 1 1; simp only [↓reduceIte] at h
    change eCoord 0 (e 1) * eCoord 0 (e 1) +
      σ x.1 ^ 2 * (eCoord 1 (e 1) * eCoord 1 (e 1)) = 1 at h
    dsimp only [a01, a11]; linarith
  have hc01 : a00 * a01 + a10 * a11 = 0 := by
    have h := he 0 1; simp only [show (0 : Fin 2) ≠ 1 by omega, ↓reduceIte] at h
    change eCoord 0 (e 0) * eCoord 0 (e 1) +
      σ x.1 ^ 2 * (eCoord 1 (e 0) * eCoord 1 (e 1)) = 0 at h
    dsimp only [a00, a10, a01, a11]; linarith
  have hdet : (a00 * a11 - a01 * a10) ^ 2 = 1 := by
    calc (a00 * a11 - a01 * a10) ^ 2
        = (a00 ^ 2 + a10 ^ 2) * (a01 ^ 2 + a11 ^ 2) - (a00 * a01 + a10 * a11) ^ 2 := by ring
      _ = 1 := by rw [hc00, hc11, hc01]; ring
  have hid : (a00 * a10 + a01 * a11) ^ 2 + (a00 * a11 - a01 * a10) ^ 2 =
      (a00 ^ 2 + a01 ^ 2) * (a10 ^ 2 + a11 ^ 2) := by ring
  have htr : (a00 ^ 2 + a01 ^ 2) + (a10 ^ 2 + a11 ^ 2) = 2 := by linarith
  have hzero : (a00 * a10 + a01 * a11) ^ 2 + (a00 ^ 2 + a01 ^ 2 - 1) ^ 2 = 0 := by nlinarith
  exact ⟨by nlinarith [sq_nonneg (a00 * a10 + a01 * a11), sq_nonneg (a00 ^ 2 + a01 ^ 2 - 1)],
    by nlinarith [sq_nonneg (a00 * a10 + a01 * a11), sq_nonneg (a00 ^ 2 + a01 ^ 2 - 1)],
    by nlinarith [sq_nonneg (a00 * a10 + a01 * a11), sq_nonneg (a00 ^ 2 + a01 ^ 2 - 1)], hdet⟩

lemma formInner_zero_eq {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x : Cyl) (α β : TangentSpace (RModel 2) x [⋀^Fin 0]→ₗ[ℝ] ℝ) :
    formInner (warpedMetric σ hσ_smooth hσ_pos) x α β = α 0 * β 0 := by
  have hex : ∃ e, IsOrthonormalFrame (warpedMetric σ hσ_smooth hσ_pos) x e :=
    ⟨stdFrame σ x, stdFrame_orthonormal hσ_smooth hσ_pos x⟩
  unfold formInner
  rw [dif_pos hex, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton]
  congr 2 <;> exact Subsingleton.elim _ _

lemma formInner_one_eq {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x : Cyl) (α β : TangentSpace (RModel 2) x [⋀^Fin 1]→ₗ[ℝ] ℝ) :
    formInner (warpedMetric σ hσ_smooth hσ_pos) x α β =
      α (fun _ => stdFrame σ x 0) * β (fun _ => stdFrame σ x 0) +
        α (fun _ => stdFrame σ x 1) * β (fun _ => stdFrame σ x 1) := by
  have hex : ∃ e, IsOrthonormalFrame (warpedMetric σ hσ_smooth hσ_pos) x e :=
    ⟨stdFrame σ x, stdFrame_orthonormal hσ_smooth hσ_pos x⟩
  unfold formInner
  rw [dif_pos hex, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  let e := hex.choose
  have he : IsOrthonormalFrame (warpedMetric σ hσ_smooth hσ_pos) x e := hex.choose_spec
  obtain ⟨hr00, hr11, hr01, _⟩ := orthonormalFrame_rows hσ_smooth hσ_pos x he
  have hlin : ∀ (γ : TangentSpace (RModel 2) x [⋀^Fin 1]→ₗ[ℝ] ℝ) (j : Fin 2),
      γ (fun _ => e j) = eCoord 0 (e j) * γ (fun _ => stdFrame σ x 0) +
        (σ x.1 * eCoord 1 (e j)) * γ (fun _ => stdFrame σ x 1) := fun γ j => by
    have h1 := γ.map_update_add (fun _ => e j) 0
      (eCoord 0 (e j) • stdFrame σ x 0) ((σ x.1 * eCoord 1 (e j)) • stdFrame σ x 1)
    have h2 := γ.map_update_smul (fun _ => e j) 0 (eCoord 0 (e j)) (stdFrame σ x 0)
    have h3 := γ.map_update_smul (fun _ => e j) 0 (σ x.1 * eCoord 1 (e j)) (stdFrame σ x 1)
    have hupd : ∀ w : TangentSpace (RModel 2) x,
        Function.update (fun _ : Fin 1 => e j) 0 w = fun _ => w := fun w => by
      ext i; fin_cases i; rfl
    simp only [hupd, smul_eq_mul] at h1 h2 h3
    rw [← tangent_expand_stdFrame hσ_pos x (e j)] at h1
    rw [h1, h2, h3]
  have hsum : (∑ τ : Fin 1 → Fin 2, α (e ∘ τ) * β (e ∘ τ)) =
      α (fun _ => e 0) * β (fun _ => e 0) + α (fun _ => e 1) * β (fun _ => e 1) := by
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    have hmk : ∀ j : Fin 2, e ∘ (Equiv.funUnique (Fin 1) (Fin 2)).symm j = fun _ => e j :=
      fun j => funext fun i => by fin_cases i; rfl
    simp only [hmk]
  change (∑ τ : Fin 1 → Fin 2, α (e ∘ τ) * β (e ∘ τ)) = _
  rw [hsum, hlin α 0, hlin β 0, hlin α 1, hlin β 1]
  set p0 := α (fun _ => stdFrame σ x 0)
  set p1 := α (fun _ => stdFrame σ x 1)
  set q0 := β (fun _ => stdFrame σ x 0)
  set q1 := β (fun _ => stdFrame σ x 1)
  calc (eCoord 0 (e 0) * p0 + σ x.1 * eCoord 1 (e 0) * p1) *
          (eCoord 0 (e 0) * q0 + σ x.1 * eCoord 1 (e 0) * q1) +
        (eCoord 0 (e 1) * p0 + σ x.1 * eCoord 1 (e 1) * p1) *
          (eCoord 0 (e 1) * q0 + σ x.1 * eCoord 1 (e 1) * q1)
      = (eCoord 0 (e 0) ^ 2 + eCoord 0 (e 1) ^ 2) * (p0 * q0) +
        ((σ x.1 * eCoord 1 (e 0)) ^ 2 + (σ x.1 * eCoord 1 (e 1)) ^ 2) * (p1 * q1) +
        (eCoord 0 (e 0) * (σ x.1 * eCoord 1 (e 0)) +
          eCoord 0 (e 1) * (σ x.1 * eCoord 1 (e 1))) * (p0 * q1 + p1 * q0) := by ring
    _ = p0 * q0 + p1 * q1 := by rw [hr00, hr11, hr01]; ring

lemma alt2_expand {σ : ℝ → ℝ} (hσ_pos : ∀ r, 0 < σ r) (x : Cyl)
    (γ : TangentSpace (RModel 2) x [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (u v : TangentSpace (RModel 2) x) :
    γ ![u, v] = (eCoord 0 u * (σ x.1 * eCoord 1 v) - (σ x.1 * eCoord 1 u) * eCoord 0 v) *
      γ (stdFrame σ x) := by
  let f := stdFrame σ x
  have hpair : ∀ a b : TangentSpace (RModel 2) x,
      Function.update (![a, v] : Fin 2 → TangentSpace (RModel 2) x) 0 b = ![b, v] := fun a b => by
    ext i; fin_cases i <;> rfl
  have hpair1 : ∀ (a b c : TangentSpace (RModel 2) x),
      Function.update (![a, b] : Fin 2 → TangentSpace (RModel 2) x) 1 c = ![a, c] :=
    fun a b c => by ext i; fin_cases i <;> rfl
  have hexp0 : ∀ w : TangentSpace (RModel 2) x,
      γ ![u, w] = eCoord 0 u * γ ![f 0, w] + (σ x.1 * eCoord 1 u) * γ ![f 1, w] := fun w => by
    have hu := tangent_expand_stdFrame hσ_pos x u
    have h1 := γ.map_update_add ![u, w] 0
      (eCoord 0 u • f 0) ((σ x.1 * eCoord 1 u) • f 1)
    have h2 := γ.map_update_smul ![u, w] 0 (eCoord 0 u) (f 0)
    have h3 := γ.map_update_smul ![u, w] 0 (σ x.1 * eCoord 1 u) (f 1)
    have hp : ∀ b, Function.update (![u, w] : Fin 2 → TangentSpace (RModel 2) x) 0 b = ![b, w] :=
      fun b => by ext i; fin_cases i <;> rfl
    simp only [hp, smul_eq_mul] at h1 h2 h3
    rw [← hu] at h1; rw [h1, h2, h3]
  have hexp1 : ∀ a : TangentSpace (RModel 2) x,
      γ ![a, v] = eCoord 0 v * γ ![a, f 0] + (σ x.1 * eCoord 1 v) * γ ![a, f 1] := fun a => by
    have hv := tangent_expand_stdFrame hσ_pos x v
    have h1 := γ.map_update_add ![a, v] 1
      (eCoord 0 v • f 0) ((σ x.1 * eCoord 1 v) • f 1)
    have h2 := γ.map_update_smul ![a, v] 1 (eCoord 0 v) (f 0)
    have h3 := γ.map_update_smul ![a, v] 1 (σ x.1 * eCoord 1 v) (f 1)
    simp only [hpair1, smul_eq_mul] at h1 h2 h3
    rw [← hv] at h1; rw [h1, h2, h3]
  have h00 : γ ![f 0, f 0] = 0 := γ.map_eq_zero_of_eq ![f 0, f 0] (i := 0) (j := 1) rfl (by omega)
  have h11 : γ ![f 1, f 1] = 0 := γ.map_eq_zero_of_eq ![f 1, f 1] (i := 0) (j := 1) rfl (by omega)
  have h10 : γ ![f 1, f 0] = -γ ![f 0, f 1] := by
    have hsw := γ.map_swap ![f 0, f 1] (show (0 : Fin 2) ≠ 1 by omega)
    have heq : ![f 0, f 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![f 1, f 0] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hsw
  have hfeq : (![f 0, f 1] : Fin 2 → TangentSpace (RModel 2) x) = f := by
    ext i; fin_cases i <;> rfl
  rw [hexp0 v, hexp1 (f 0), hexp1 (f 1), h00, h11, h10, hfeq]
  ring

lemma formInner_two_eq {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (x : Cyl) (α β : TangentSpace (RModel 2) x [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    formInner (warpedMetric σ hσ_smooth hσ_pos) x α β =
      α (stdFrame σ x) * β (stdFrame σ x) := by
  have hex : ∃ e, IsOrthonormalFrame (warpedMetric σ hσ_smooth hσ_pos) x e :=
    ⟨stdFrame σ x, stdFrame_orthonormal hσ_smooth hσ_pos x⟩
  unfold formInner
  rw [dif_pos hex, show (Nat.factorial 2 : ℝ) = 2 by norm_num]
  let e := hex.choose
  have he : IsOrthonormalFrame (warpedMetric σ hσ_smooth hσ_pos) x e := hex.choose_spec
  obtain ⟨_, _, _, hdet⟩ := orthonormalFrame_rows hσ_smooth hσ_pos x he
  have hsum : (∑ τ : Fin 2 → Fin 2, α (e ∘ τ) * β (e ∘ τ)) =
      α ![e 0, e 0] * β ![e 0, e 0] + α ![e 0, e 1] * β ![e 0, e 1] +
        α ![e 1, e 0] * β ![e 1, e 0] + α ![e 1, e 1] * β ![e 1, e 1] := by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    have hmk : ∀ i j : Fin 2, e ∘ (finTwoArrowEquiv (Fin 2)).symm (i, j) = ![e i, e j] :=
      fun i j => by funext m; fin_cases m <;> rfl
    simp only [Fin.sum_univ_two, hmk]; ring
  change (2 : ℝ)⁻¹ * (∑ τ : Fin 2 → Fin 2, α (e ∘ τ) * β (e ∘ τ)) = _
  rw [hsum, alt2_expand hσ_pos x α (e 0) (e 0), alt2_expand hσ_pos x α (e 1) (e 1),
    alt2_expand hσ_pos x α (e 0) (e 1), alt2_expand hσ_pos x β (e 0) (e 1),
    alt2_expand hσ_pos x α (e 1) (e 0), alt2_expand hσ_pos x β (e 1) (e 0)]
  set d := eCoord 0 (e 0) * (σ x.1 * eCoord 1 (e 1)) - (σ x.1 * eCoord 1 (e 0)) * eCoord 0 (e 1)
  calc (2 : ℝ)⁻¹ *
      ((eCoord 0 (e 0) * (σ x.1 * eCoord 1 (e 0)) - σ x.1 * eCoord 1 (e 0) * eCoord 0 (e 0)) *
          α (stdFrame σ x) * β ![e 0, e 0] +
        d * α (stdFrame σ x) * (d * β (stdFrame σ x)) +
        (eCoord 0 (e 1) * (σ x.1 * eCoord 1 (e 0)) - σ x.1 * eCoord 1 (e 1) * eCoord 0 (e 0)) *
          α (stdFrame σ x) *
          ((eCoord 0 (e 1) * (σ x.1 * eCoord 1 (e 0)) - σ x.1 * eCoord 1 (e 1) * eCoord 0 (e 0)) *
            β (stdFrame σ x)) +
        (eCoord 0 (e 1) * (σ x.1 * eCoord 1 (e 1)) - σ x.1 * eCoord 1 (e 1) * eCoord 0 (e 1)) *
          α (stdFrame σ x) * β ![e 1, e 1])
      = d ^ 2 * (α (stdFrame σ x) * β (stdFrame σ x)) := by ring
    _ = α (stdFrame σ x) * β (stdFrame σ x) := by
        have hd : d ^ 2 = 1 := by
          have : d = eCoord 0 (e 0) * (σ x.1 * eCoord 1 (e 1)) -
              eCoord 0 (e 1) * (σ x.1 * eCoord 1 (e 0)) := by dsimp only [d]; ring
          rwa [this]
        rw [hd, one_mul]

-- Orthonormal components & constructors for 0-, 1-, 2-forms on Cyl

def comp0 (α : DiffForm 2 0 Cyl) (x : Cyl) : ℝ := α x 0

def comp1r (σ : ℝ → ℝ) (η : DiffForm 2 1 Cyl) (x : Cyl) : ℝ :=
  η x (fun _ => stdFrame σ x 0)

def comp1t (σ : ℝ → ℝ) (η : DiffForm 2 1 Cyl) (x : Cyl) : ℝ :=
  η x (fun _ => stdFrame σ x 1)

def comp2 (σ : ℝ → ℝ) (η : DiffForm 2 2 Cyl) (x : Cyl) : ℝ :=
  η x (stdFrame σ x)

def mk0Form (f : Cyl → ℝ) : DiffForm 2 0 Cyl :=
  fun x => AlternatingMap.constOfIsEmpty ℝ (TangentSpace (RModel 2) x) (Fin 0) (f x)

lemma eCoord_add (i : Fin 2) {x : Cyl} (u v : TangentSpace (RModel 2) x) :
    eCoord i (u + v) = eCoord i u + eCoord i v := rfl

lemma eCoord_smul (i : Fin 2) {x : Cyl} (c : ℝ) (u : TangentSpace (RModel 2) x) :
    eCoord i (c • u) = c * eCoord i u := rfl

def mk1Form (σ : ℝ → ℝ) (a b : Cyl → ℝ) : DiffForm 2 1 Cyl := fun x =>
  { toFun := fun v => a x * eCoord 0 (v 0) + σ x.1 * b x * eCoord 1 (v 0)
    map_update_add' := fun v i u₁ u₂ => by
      fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, Function.update_self, eCoord_add]; ring
    map_update_smul' := fun v i c u => by
      fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, Function.update_self, eCoord_smul, smul_eq_mul]; ring
    map_eq_zero_of_eq' := fun _ i j _ hij => absurd (Subsingleton.elim i j) hij }

def mk2Form (σ : ℝ → ℝ) (q : Cyl → ℝ) : DiffForm 2 2 Cyl := fun x =>
  { toFun := fun v =>
      σ x.1 * q x * (eCoord 0 (v 0) * eCoord 1 (v 1) - eCoord 1 (v 0) * eCoord 0 (v 1))
    map_update_add' := fun v i u₁ u₂ => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self,
          Function.update_of_ne (show (1 : Fin 2) ≠ 0 by omega),
          Function.update_of_ne (show (0 : Fin 2) ≠ 1 by omega), eCoord_add] <;> ring
    map_update_smul' := fun v i c u => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Function.update_self,
          Function.update_of_ne (show (1 : Fin 2) ≠ 0 by omega),
          Function.update_of_ne (show (0 : Fin 2) ≠ 1 by omega), eCoord_smul, smul_eq_mul] <;> ring
    map_eq_zero_of_eq' := fun v i j hv hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have h0 : eCoord 0 (v 0) = eCoord 0 (v 1) := congr_arg (eCoord 0) hv
        have h1 : eCoord 1 (v 0) = eCoord 1 (v 1) := congr_arg (eCoord 1) hv
        change σ x.1 * q x * (eCoord 0 (v 0) * eCoord 1 (v 1) - eCoord 1 (v 0) * eCoord 0 (v 1)) = 0
        rw [h0, h1]; ring
      · have h0 : eCoord 0 (v 1) = eCoord 0 (v 0) := congr_arg (eCoord 0) hv
        have h1 : eCoord 1 (v 1) = eCoord 1 (v 0) := congr_arg (eCoord 1) hv
        change σ x.1 * q x * (eCoord 0 (v 0) * eCoord 1 (v 1) - eCoord 1 (v 0) * eCoord 0 (v 1)) = 0
        rw [h0, h1]; ring
      · exact absurd rfl hij }

lemma comp1r_mk1Form (σ : ℝ → ℝ) (a b : Cyl → ℝ) (x : Cyl) :
    comp1r σ (mk1Form σ a b) x = a x := by
  change a x * 1 + σ x.1 * b x * 0 = a x; ring

lemma comp1t_mk1Form {σ : ℝ → ℝ} (hσ_pos : ∀ r, 0 < σ r) (a b : Cyl → ℝ) (x : Cyl) :
    comp1t σ (mk1Form σ a b) x = b x := by
  change a x * 0 + σ x.1 * b x * (σ x.1)⁻¹ = b x
  have hs := (hσ_pos x.1).ne'; field_simp [hs]; ring

lemma comp2_mk2Form {σ : ℝ → ℝ} (hσ_pos : ∀ r, 0 < σ r) (q : Cyl → ℝ) (x : Cyl) :
    comp2 σ (mk2Form σ q) x = q x := by
  change σ x.1 * q x * (1 * (σ x.1)⁻¹ - 0 * 0) = q x
  have hs := (hσ_pos x.1).ne'; field_simp [hs]; ring

lemma isCompact_form_support {k : ℕ} {η : DiffForm 2 k Cyl} {K : Set Cyl}
    (hK : IsCompact K) (h : {x | η x ≠ 0} ⊆ K) :
    IsCompact (closure {x | η x ≠ 0}) :=
  hK.of_isClosed_subset isClosed_closure (closure_minimal h hK.isClosed)

lemma stdFrame_isSmooth {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (i : Fin 2) : IsSmoothVectorField (fun x : Cyl => stdFrame σ x i) := by
  rw [isSmoothVectorField_cyl_iff]
  fin_cases i
  · exact contDiff_const
  · exact contDiff_mkEuc2 contDiff_const
      ((hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne')

def IsSmoothCylFun (f : Cyl → ℝ) : Prop := ContDiff ℝ ∞ (f ∘ cylEuc)

def IsSmoothCompactCylFun (f : Cyl → ℝ) : Prop :=
  IsSmoothCylFun f ∧ HasCompactSupport f

lemma smoothCylFun_mk {f : Cyl → ℝ} (hf : IsSmoothCylFun f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylMk p)) :=
  hf.comp (contDiff_mkEuc2 contDiff_fst contDiff_snd)

lemma smoothCylFun_continuous {f : Cyl → ℝ} (hf : IsSmoothCylFun f) : Continuous f :=
  ((contMDiff_cyl_iff f).2 hf).continuous

def dR (f : Cyl → ℝ) (x : Cyl) : ℝ :=
  deriv (fun s : ℝ => f (s, x.2)) x.1

def dTheta (f : Cyl → ℝ) (x : Cyl) : ℝ :=
  deriv (fun s : ℝ => f (x.1, ((s : ℝ) : AddCircle P2)))
    ((AddCircle.equivIco P2 0 x.2).1)

lemma dR_cylMk (f : Cyl → ℝ) (r θ : ℝ) :
    dR f (cylMk (r, θ)) = deriv (fun s : ℝ => f (cylMk (s, θ))) r := rfl

lemma dTheta_cylMk (f : Cyl → ℝ) (r θ : ℝ) :
    dTheta f (cylMk (r, θ)) = deriv (fun s : ℝ => f (cylMk (r, s))) θ := by
  unfold dTheta cylMk
  dsimp only
  let θ₀ : ℝ := (AddCircle.equivIco P2 0 (θ : AddCircle P2)).1
  have hcoe : (θ₀ : AddCircle P2) = (θ : AddCircle P2) :=
    (AddCircle.equivIco P2 0).symm_apply_apply _
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_int_mul θ θ₀).1 hcoe.symm
  have hshift : (fun s : ℝ => f (r, (s : AddCircle P2))) =
      fun s : ℝ => f (r, ((s - (m : ℝ) * P2 : ℝ) : AddCircle P2)) := funext fun s => by
    congr 2
    exact (addCircle_eq_iff_int_mul s (s - (m : ℝ) * P2)).2 ⟨-m, by push_cast; ring⟩
  conv_lhs => rw [hshift]
  rw [deriv_comp_sub_const (f := fun s : ℝ => f (r, (s : AddCircle P2))),
    show θ₀ - (m : ℝ) * P2 = θ by linarith]

lemma dR_smooth {f : Cyl → ℝ} (hf : IsSmoothCylFun f) : IsSmoothCylFun (dR f) := by
  have hF : ContDiff ℝ ∞ (fun u : Euc 2 => f (cylEuc u)) := hf
  have heq : dR f ∘ cylEuc =
      fun u : Euc 2 => fderiv ℝ (f ∘ cylEuc) u (mkEuc2 1 0) := funext fun u => by
    have h1 : HasDerivAt (fun s : ℝ => mkEuc2 s (u 1)) (mkEuc2 1 0) (u 0) := by
      have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 2 => ![s, u 1] i) ![1, 0] (u 0) :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i
          · exact hasDerivAt_id (u 0)
          · exact hasDerivAt_const (u 0) (u 1)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (u 0) hpi
    have h2 : HasFDerivAt (f ∘ cylEuc) (fderiv ℝ (f ∘ cylEuc) u) u :=
      (hF.differentiable (by simp) u).hasFDerivAt
    have h2' : HasFDerivAt (f ∘ cylEuc) (fderiv ℝ (f ∘ cylEuc) u) (mkEuc2 (u 0) (u 1)) := by
      rwa [mkEuc2_eta u]
    exact (h2'.comp_hasDerivAt (u 0) h1).deriv
  rw [IsSmoothCylFun, heq]
  exact contDiff_infty.2 fun m =>
    ((hF.fderiv_right (m := (m : ℕ∞)) (WithTop.coe_le_coe.2 (le_top : (m : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiff_const)

lemma dTheta_smooth {f : Cyl → ℝ} (hf : IsSmoothCylFun f) : IsSmoothCylFun (dTheta f) := by
  have hF : ContDiff ℝ ∞ (fun u : Euc 2 => f (cylEuc u)) := hf
  have heq : dTheta f ∘ cylEuc =
      fun u : Euc 2 => fderiv ℝ (f ∘ cylEuc) u (mkEuc2 0 1) := funext fun u => by
    change dTheta f (cylMk (u 0, u 1)) = _
    rw [dTheta_cylMk]
    have h1 : HasDerivAt (fun s : ℝ => mkEuc2 (u 0) s) (mkEuc2 0 1) (u 1) := by
      have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 2 => ![u 0, s] i) ![0, 1] (u 1) :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i
          · exact hasDerivAt_const (u 1) (u 0)
          · exact hasDerivAt_id (u 1)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (u 1) hpi
    have h2 : HasFDerivAt (f ∘ cylEuc) (fderiv ℝ (f ∘ cylEuc) u) u :=
      (hF.differentiable (by simp) u).hasFDerivAt
    have h2' : HasFDerivAt (f ∘ cylEuc) (fderiv ℝ (f ∘ cylEuc) u) (mkEuc2 (u 0) (u 1)) := by
      rwa [mkEuc2_eta u]
    exact (h2'.comp_hasDerivAt (u 1) h1).deriv
  rw [IsSmoothCylFun, heq]
  exact contDiff_infty.2 fun m =>
    ((hF.fderiv_right (m := (m : ℕ∞)) (WithTop.coe_le_coe.2 (le_top : (m : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiff_const)

lemma tsupport_dR_subset (f : Cyl → ℝ) : tsupport (dR f) ⊆ tsupport f :=
  (isClosed_tsupport f).closure_subset_iff.2 fun x hx => by
    by_contra hnx
    have hev : (fun s : ℝ => f (s, x.2)) =ᶠ[𝓝 x.1] 0 :=
      (Continuous.prodMk_left x.2).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport f).isOpen_compl.mem_nhds hnx) |>
        fun hm => by filter_upwards [hm] with s hs; exact Function.notMem_support.1 fun h => hs (subset_tsupport f h)
    exact hx (by simpa [dR] using hev.deriv_eq)

lemma tsupport_dTheta_subset (f : Cyl → ℝ) : tsupport (dTheta f) ⊆ tsupport f :=
  (isClosed_tsupport f).closure_subset_iff.2 fun x hx => by
    by_contra hnx
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
    have hxmk : x = cylMk (x.1, θ) := Prod.ext rfl hθ.symm
    have hc : Continuous (fun s : ℝ => cylMk (x.1, s)) :=
      continuous_cylMk.comp (Continuous.prodMk_right x.1)
    have hm := hc.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport f).isOpen_compl.mem_nhds (hxmk ▸ hnx))
    have hev : (fun s : ℝ => f (cylMk (x.1, s))) =ᶠ[𝓝 θ] 0 := by
      filter_upwards [hm] with s hs
      exact Function.notMem_support.1 fun h => hs (subset_tsupport f h)
    rw [hxmk, Function.mem_support, dTheta_cylMk] at hx
    exact hx (by simpa using hev.deriv_eq)

lemma isSmoothForm_mk0 {f : Cyl → ℝ} (hf : IsSmoothCylFun f) : IsSmoothForm (mk0Form f) :=
  fun _ _ => (contMDiff_cyl_iff f).2 hf

lemma isSmoothForm_mk1 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) {a b : Cyl → ℝ}
    (ha : IsSmoothCylFun a) (hb : IsSmoothCylFun b) : IsSmoothForm (mk1Form σ a b) := by
  intro V hV
  rw [contMDiff_cyl_iff]
  have hV0 := (isSmoothVectorField_cyl_iff (V 0)).1 (hV 0)
  have hc0 : ContDiff ℝ ∞ (fun u : Euc 2 => eCoord 0 (V 0 (cylEuc u))) :=
    (contDiff_euc2_coord 0).comp hV0
  have hc1 : ContDiff ℝ ∞ (fun u : Euc 2 => eCoord 1 (V 0 (cylEuc u))) :=
    (contDiff_euc2_coord 1).comp hV0
  have hσc : ContDiff ℝ ∞ (fun u : Euc 2 => σ (u 0)) :=
    hσ_smooth.comp (contDiff_euc2_coord 0)
  exact (ha.mul hc0).add ((hσc.mul hb).mul hc1)

lemma isSmoothForm_mk2 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) {q : Cyl → ℝ}
    (hq : IsSmoothCylFun q) : IsSmoothForm (mk2Form σ q) := by
  intro V hV
  rw [contMDiff_cyl_iff]
  have hV0 := (isSmoothVectorField_cyl_iff (V 0)).1 (hV 0)
  have hV1 := (isSmoothVectorField_cyl_iff (V 1)).1 (hV 1)
  have hσc : ContDiff ℝ ∞ (fun u : Euc 2 => σ (u 0)) :=
    hσ_smooth.comp (contDiff_euc2_coord 0)
  exact (hσc.mul hq).mul
    ((((contDiff_euc2_coord 0).comp hV0).mul ((contDiff_euc2_coord 1).comp hV1)).sub
      (((contDiff_euc2_coord 1).comp hV0).mul ((contDiff_euc2_coord 0).comp hV1)))

lemma isSmoothForm_comp0 {α : DiffForm 2 0 Cyl} (hα : IsSmoothForm α) :
    IsSmoothCylFun (comp0 α) := by
  have h := hα (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [contMDiff_cyl_iff] at h
  have heq : comp0 α ∘ cylEuc =
      (fun x => α x fun i : Fin 0 => (Fin.elim0 i : Cyl → TangentSpace (RModel 2) x) x) ∘ cylEuc :=
    funext fun u => by
      change α (cylEuc u) 0 = α (cylEuc u) _; congr 1; exact Subsingleton.elim _ _
  rwa [IsSmoothCylFun, heq]

lemma isSmoothForm_comp1 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {η : DiffForm 2 1 Cyl} (hη : IsSmoothForm η) :
    IsSmoothCylFun (comp1r σ η) ∧ IsSmoothCylFun (comp1t σ η) := by
  refine ⟨?_, ?_⟩
  · exact (contMDiff_cyl_iff _).1 (hη (fun _ x => stdFrame σ x 0)
      fun _ => stdFrame_isSmooth hσ_smooth hσ_pos 0)
  · exact (contMDiff_cyl_iff _).1 (hη (fun _ x => stdFrame σ x 1)
      fun _ => stdFrame_isSmooth hσ_smooth hσ_pos 1)

lemma isSmoothForm_comp2 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {η : DiffForm 2 2 Cyl} (hη : IsSmoothForm η) :
    IsSmoothCylFun (comp2 σ η) :=
  (contMDiff_cyl_iff _).1 (hη (fun i x => stdFrame σ x i)
    fun i => stdFrame_isSmooth hσ_smooth hσ_pos i)

lemma chartPullback_cyl {k : ℕ} (x : Cyl) (η : DiffForm 2 k Cyl) (u : Euc 2)
    (v : Fin k → Euc 2) :
    chartPullbackForm (chartAt (Euc 2) x) η u v =
      η (cylEuc u) (fun i => (v i : TangentSpace (RModel 2) (cylEuc u))) := by
  unfold chartPullbackForm
  have hval : ∀ i : Fin k,
      ((mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u) (v i) :
        TangentSpace (RModel 2) ((chartAt (Euc 2) x).symm u)) = v i := fun i =>
    congr_arg (fun L : Euc 2 →L[ℝ] Euc 2 => L (v i)) (mfderiv_chartAt_symm x u)
  have h1 : (η ((chartAt (Euc 2) x).symm u))
      (fun i => (mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u) (v i)) =
      (η ((chartAt (Euc 2) x).symm u)) v := congr_arg _ (funext hval)
  change (η ((chartAt (Euc 2) x).symm u))
    (fun i => (mfderiv (RModel 2) (RModel 2) (chartAt (Euc 2) x).symm u) (v i)) = _
  rw [h1]
  obtain ⟨a, ha⟩ := chartAt_cyl_eq x
  rw [ha]; rfl

-- Explicit exterior derivative formulas (k = 0 and k = 1)

def gradForm (σ : ℝ → ℝ) (f : Cyl → ℝ) : DiffForm 2 1 Cyl :=
  mk1Form σ (dR f) (fun x => (σ x.1)⁻¹ * dTheta f x)

def rotForm (σ : ℝ → ℝ) (f : Cyl → ℝ) : DiffForm 2 1 Cyl :=
  mk1Form σ (fun x => (σ x.1)⁻¹ * dTheta f x) (fun x => -dR f x)

def curlScalar (σ : ℝ → ℝ) (a b : Cyl → ℝ) (x : Cyl) : ℝ :=
  (σ x.1)⁻¹ * (dR (fun y => σ y.1 * b y) x - dTheta a x)

def divScalar (σ : ℝ → ℝ) (a b : Cyl → ℝ) (x : Cyl) : ℝ :=
  -(σ x.1)⁻¹ * (dR (fun y => σ y.1 * a y) x + dTheta b x)

lemma fderiv_cylEuc_apply {f : Cyl → ℝ} (hf : IsSmoothCylFun f) (u v : Euc 2) :
    fderiv ℝ (f ∘ cylEuc) u v =
      dR f (cylEuc u) * v 0 + dTheta f (cylEuc u) * v 1 := by
  have hd : v = v 0 • mkEuc2 1 0 + v 1 • mkEuc2 0 1 := by
    refine PiLp.ext fun i => ?_; fin_cases i <;> simp [mkEuc2]
  conv_lhs => rw [hd]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hr : fderiv ℝ (f ∘ cylEuc) u (mkEuc2 1 0) = dR f (cylEuc u) := by
    have h1 : HasDerivAt (fun s : ℝ => mkEuc2 s (u 1)) (mkEuc2 1 0) (u 0) := by
      have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 2 => ![s, u 1] i) ![1, 0] (u 0) :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i; exact hasDerivAt_id (u 0); exact hasDerivAt_const (u 0) (u 1)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (u 0) hpi
    have h2 := (hf.differentiable (by simp) u).hasFDerivAt
    have h2' : HasFDerivAt (f ∘ cylEuc) (fderiv ℝ (f ∘ cylEuc) u) (mkEuc2 (u 0) (u 1)) := by
      rwa [mkEuc2_eta u]
    exact (h2'.comp_hasDerivAt (u 0) h1).deriv.symm
  have ht : fderiv ℝ (f ∘ cylEuc) u (mkEuc2 0 1) = dTheta f (cylEuc u) := by
    change _ = dTheta f (cylMk (u 0, u 1))
    rw [dTheta_cylMk]
    have h1 : HasDerivAt (fun s : ℝ => mkEuc2 (u 0) s) (mkEuc2 0 1) (u 1) := by
      have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 2 => ![u 0, s] i) ![0, 1] (u 1) :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i; exact hasDerivAt_const (u 1) (u 0); exact hasDerivAt_id (u 1)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (u 1) hpi
    have h2 := (hf.differentiable (by simp) u).hasFDerivAt
    have h2' : HasFDerivAt (f ∘ cylEuc) (fderiv ℝ (f ∘ cylEuc) u) (mkEuc2 (u 0) (u 1)) := by
      rwa [mkEuc2_eta u]
    exact (h2'.comp_hasDerivAt (u 1) h1).deriv.symm
  rw [hr, ht]; ring

lemma isExtDeriv_mk0 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {f : Cyl → ℝ} (hf : IsSmoothCylFun f) :
    IsExtDeriv (mk0Form f) (gradForm σ f) := by
  have hσi : IsSmoothCylFun (fun x : Cyl => (σ x.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  refine ⟨isSmoothForm_mk1 hσ_smooth (dR_smooth hf) (hσi.mul (dTheta_smooth hf)), fun x v => ?_⟩
  have hinv : cylEuc (chartAt (Euc 2) x x) = x := by
    rw [← chartAt_cyl_symm x]; exact (chartAt (Euc 2) x).left_inv (mem_chart_source (Euc 2) x)
  simp only [chartPullback_cyl]
  rw [Fin.sum_univ_one]
  have hfn : (fun u : Euc 2 => mk0Form f (cylEuc u) (fun i => Fin.removeNth (0 : Fin 1) v i)) =
      f ∘ cylEuc := rfl
  change gradForm σ f (cylEuc (chartAt (Euc 2) x x)) (fun i => v i) =
    (-1 : ℝ) ^ (0 : ℕ) *
      fderiv ℝ (fun u => mk0Form f (cylEuc u) (fun i => Fin.removeNth (0 : Fin 1) v i))
        (chartAt (Euc 2) x x) (v 0)
  rw [pow_zero, one_mul, hfn, fderiv_cylEuc_apply hf (chartAt (Euc 2) x x) (v 0), hinv]
  change dR f x * (v 0) 0 + σ x.1 * ((σ x.1)⁻¹ * dTheta f x) * (v 0) 1 = _
  have hs := (hσ_pos x.1).ne'; field_simp [hs]

lemma isExtDeriv_zero_eq {σ : ℝ → ℝ} (_hσ_pos : ∀ r, 0 < σ r)
    {α : DiffForm 2 0 Cyl} {dα : DiffForm 2 1 Cyl}
    (hα : IsSmoothForm α) (hd : IsExtDeriv α dα) (x : Cyl) :
    comp1r σ dα x = dR (comp0 α) x ∧ comp1t σ dα x = (σ x.1)⁻¹ * dTheta (comp0 α) x := by
  have hf := isSmoothForm_comp0 hα
  have hinv : cylEuc (chartAt (Euc 2) x x) = x := by
    rw [← chartAt_cyl_symm x]; exact (chartAt (Euc 2) x).left_inv (mem_chart_source (Euc 2) x)
  have happ : ∀ w : Euc 2, dα x (fun _ => w) =
      dR (comp0 α) x * w 0 + dTheta (comp0 α) x * w 1 := fun w => by
    have h := hd.2 x (fun _ => w)
    simp only [chartPullback_cyl] at h
    rw [Fin.sum_univ_one] at h
    have hfn : (fun u : Euc 2 =>
        α (cylEuc u) (fun i => Fin.removeNth (0 : Fin 1) (fun _ : Fin 1 => w) i)) =
        comp0 α ∘ cylEuc := funext fun u => by
      change α (cylEuc u) _ = α (cylEuc u) 0; congr 1; exact Subsingleton.elim _ _
    have h' : dα (cylEuc (chartAt (Euc 2) x x)) (fun _ => w) =
        fderiv ℝ (comp0 α ∘ cylEuc) (chartAt (Euc 2) x x) w := by
      simpa only [Fin.val_zero, pow_zero, one_mul, hfn] using h
    rw [fderiv_cylEuc_apply hf (chartAt (Euc 2) x x) w, hinv] at h'
    exact h'
  refine ⟨?_, ?_⟩
  · simpa [comp1r, stdFrame, mkEuc2] using happ (mkEuc2 1 0)
  · have h := happ (mkEuc2 0 (σ x.1)⁻¹)
    simp only [mkEuc2_zero, mkEuc2_one, mul_zero, zero_add] at h
    simpa [comp1t, stdFrame, mul_comm] using h

lemma isExtDeriv_one_comp2 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {η : DiffForm 2 1 Cyl} {dη : DiffForm 2 2 Cyl}
    (hη : IsSmoothForm η) (hd : IsExtDeriv η dη) (x : Cyl) :
    comp2 σ dη x = curlScalar σ (comp1r σ η) (comp1t σ η) x := by
  obtain ⟨ha, hb⟩ := isSmoothForm_comp1 hσ_smooth hσ_pos hη
  have hσb : IsSmoothCylFun (fun y : Cyl => σ y.1 * comp1t σ η y) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).mul hb
  have hinv : cylEuc (chartAt (Euc 2) x x) = x := by
    rw [← chartAt_cyl_symm x]; exact (chartAt (Euc 2) x).left_inv (mem_chart_source (Euc 2) x)
  let vv : Fin 2 → Euc 2 := ![mkEuc2 1 0, mkEuc2 0 (σ x.1)⁻¹]
  have h := hd.2 x vv
  simp only [chartPullback_cyl] at h
  rw [Fin.sum_univ_two] at h
  have hrem0 : (fun u : Euc 2 => η (cylEuc u) (fun i => Fin.removeNth (0 : Fin 2) vv i)) =
      fun u : Euc 2 => (σ x.1)⁻¹ * (σ (cylEuc u).1 * comp1t σ η (cylEuc u)) := funext fun u => by
    have harg : (fun i : Fin 1 => (Fin.removeNth (0 : Fin 2) vv i :
        TangentSpace (RModel 2) (cylEuc u))) =
        fun _ => ((σ x.1)⁻¹ * σ (cylEuc u).1) • stdFrame σ (cylEuc u) 1 := by
      funext i; fin_cases i
      refine PiLp.ext fun m => ?_; fin_cases m
      · change (0 : ℝ) = ((σ x.1)⁻¹ * σ (u 0)) * 0; ring
      · change (σ x.1)⁻¹ = ((σ x.1)⁻¹ * σ (u 0)) * (σ (u 0))⁻¹
        field_simp [(hσ_pos (u 0)).ne']
    have hsm := (η (cylEuc u)).map_update_smul
      (fun _ => stdFrame σ (cylEuc u) 1) 0 ((σ x.1)⁻¹ * σ (cylEuc u).1) (stdFrame σ (cylEuc u) 1)
    have hup : ∀ w, Function.update (fun _ : Fin 1 => stdFrame σ (cylEuc u) 1) 0 w = fun _ => w :=
      fun w => by funext i; fin_cases i; rfl
    simp only [hup, smul_eq_mul] at hsm
    change η (cylEuc u) _ = _
    rw [harg, hsm]; dsimp only [comp1t]; ring
  have hrem1 : (fun u : Euc 2 => η (cylEuc u) (fun i => Fin.removeNth (1 : Fin 2) vv i)) =
      comp1r σ η ∘ cylEuc := funext fun u => by
    change η (cylEuc u) _ = η (cylEuc u) _
    congr 1; funext i; fin_cases i; rfl
  replace h : dη (cylEuc (chartAt (Euc 2) x x)) (fun i => vv i) =
      fderiv ℝ (fun u => (σ x.1)⁻¹ * (σ (cylEuc u).1 * comp1t σ η (cylEuc u)))
        (chartAt (Euc 2) x x) (mkEuc2 1 0) +
      -(fderiv ℝ (comp1r σ η ∘ cylEuc) (chartAt (Euc 2) x x) (mkEuc2 0 (σ x.1)⁻¹)) := by
    simpa only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
      hrem0, hrem1, vv, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hf0 : fderiv ℝ (fun u : Euc 2 => (σ x.1)⁻¹ * ((fun y : Cyl => σ y.1 * comp1t σ η y) (cylEuc u)))
      (chartAt (Euc 2) x x) (mkEuc2 1 0) =
      (σ x.1)⁻¹ * dR (fun y => σ y.1 * comp1t σ η y) x := by
    have hd := ((hσb.differentiable (by simp) (chartAt (Euc 2) x x)).hasFDerivAt.const_mul
      (σ x.1)⁻¹).fderiv
    change (fderiv ℝ (fun u : Euc 2 => (σ x.1)⁻¹ *
      ((fun y : Cyl => σ y.1 * comp1t σ η y) ∘ cylEuc) u) (chartAt (Euc 2) x x)) (mkEuc2 1 0) = _
    rw [hd, smul_apply, smul_eq_mul,
      fderiv_cylEuc_apply hσb (chartAt (Euc 2) x x) (mkEuc2 1 0), hinv]
    simp [mkEuc2]
  have hf1 : fderiv ℝ (comp1r σ η ∘ cylEuc) (chartAt (Euc 2) x x) (mkEuc2 0 (σ x.1)⁻¹) =
      (σ x.1)⁻¹ * dTheta (comp1r σ η) x := by
    rw [fderiv_cylEuc_apply ha (chartAt (Euc 2) x x) (mkEuc2 0 (σ x.1)⁻¹), hinv]
    simp [mkEuc2, mul_comm]
  rw [hf0, hf1, hinv] at h
  have hst : (fun i : Fin 2 => (vv i : TangentSpace (RModel 2) x)) =
      stdFrame σ x := by funext i; fin_cases i <;> rfl
  rw [hst] at h
  unfold comp2 curlScalar
  rw [h]; ring

lemma isExtDeriv_mk1 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {a b : Cyl → ℝ} (ha : IsSmoothCylFun a) (hb : IsSmoothCylFun b) :
    IsExtDeriv (mk1Form σ a b) (mk2Form σ (curlScalar σ a b)) := by
  have hσi : IsSmoothCylFun (fun x : Cyl => (σ x.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hσb : IsSmoothCylFun (fun y : Cyl => σ y.1 * b y) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).mul hb
  have hcs : IsSmoothCylFun (curlScalar σ a b) :=
    hσi.mul ((dR_smooth hσb).sub (dTheta_smooth ha))
  refine ⟨isSmoothForm_mk2 hσ_smooth hcs, fun x v => ?_⟩
  have hinv : cylEuc (chartAt (Euc 2) x x) = x := by
    rw [← chartAt_cyl_symm x]; exact (chartAt (Euc 2) x).left_inv (mem_chart_source (Euc 2) x)
  simp only [chartPullback_cyl]
  rw [Fin.sum_univ_two]
  have hr0 : (fun u => mk1Form σ a b (cylEuc u) (fun i => Fin.removeNth (0 : Fin 2) v i)) =
      fun u => (v 1) 0 * (a ∘ cylEuc) u + (v 1) 1 * ((fun y : Cyl => σ y.1 * b y) ∘ cylEuc) u := by
    ext u
    change a (cylEuc u) * (v 1) 0 + σ (u 0) * b (cylEuc u) * (v 1) 1 =
      (v 1) 0 * a (cylEuc u) + (v 1) 1 * (σ (u 0) * b (cylEuc u))
    ring
  have hr1 : (fun u => mk1Form σ a b (cylEuc u) (fun i => Fin.removeNth (1 : Fin 2) v i)) =
      fun u => (v 0) 0 * (a ∘ cylEuc) u + (v 0) 1 * ((fun y : Cyl => σ y.1 * b y) ∘ cylEuc) u := by
    ext u
    change a (cylEuc u) * (v 0) 0 + σ (u 0) * b (cylEuc u) * (v 0) 1 =
      (v 0) 0 * a (cylEuc u) + (v 0) 1 * (σ (u 0) * b (cylEuc u))
    ring
  have hfd : ∀ w z : Euc 2,
      fderiv ℝ (fun u => w 0 * (a ∘ cylEuc) u +
        w 1 * ((fun y : Cyl => σ y.1 * b y) ∘ cylEuc) u) (chartAt (Euc 2) x x) z =
      (dR a x * z 0 + dTheta a x * z 1) * w 0 +
        (dR (fun y => σ y.1 * b y) x * z 0 + dTheta (fun y => σ y.1 * b y) x * z 1) * w 1 :=
    fun w z => by
      have h1a := (ha.differentiable (by simp) (chartAt (Euc 2) x x)).hasFDerivAt.const_mul (w 0)
      have h1b := (hσb.differentiable (by simp) (chartAt (Euc 2) x x)).hasFDerivAt.const_mul (w 1)
      have h1 := (h1a.add h1b).fderiv
      change fderiv ℝ ((fun u => w 0 * (a ∘ cylEuc) u) +
        (fun u => w 1 * ((fun y : Cyl => σ y.1 * b y) ∘ cylEuc) u)) (chartAt (Euc 2) x x) z = _
      rw [h1]
      simp only [add_apply, smul_apply, smul_eq_mul,
        fderiv_cylEuc_apply ha (chartAt (Euc 2) x x) z,
        fderiv_cylEuc_apply hσb (chartAt (Euc 2) x x) z, hinv]
      ring
  trans fderiv ℝ (fun u => (v 1) 0 * (a ∘ cylEuc) u +
      (v 1) 1 * ((fun y : Cyl => σ y.1 * b y) ∘ cylEuc) u) (chartAt (Euc 2) x x) (v 0) +
    -(fderiv ℝ (fun u => (v 0) 0 * (a ∘ cylEuc) u +
      (v 0) 1 * ((fun y : Cyl => σ y.1 * b y) ∘ cylEuc) u) (chartAt (Euc 2) x x) (v 1))
  · rw [hfd (v 1) (v 0), hfd (v 0) (v 1), hinv]
    change σ x.1 * ((σ x.1)⁻¹ * (dR (fun y => σ y.1 * b y) x - dTheta a x)) *
      ((v 0) 0 * (v 1) 1 - (v 0) 1 * (v 1) 0) = _
    have hs := (hσ_pos x.1).ne'; field_simp [hs]; ring
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, hr0, hr1]

-- Integration by parts on Cyl for smooth compactly supported test functions

lemma cyl_compact_r_bound {K : Set Cyl} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, x.1 ∈ Ioo (-R) R := by
  obtain ⟨M, hM⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M 0 + 1, by positivity, fun x hx => ?_⟩
  have hm := hM ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
  exact ⟨by linarith [le_max_left M 0], by linarith [le_max_left M 0]⟩

lemma cyl_integrable_of_smooth_compact {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_pos : ∀ r, 0 < σ r) {F : Cyl → ℝ} (hFc : Continuous F) (hcomp : HasCompactSupport F) :
    Integrable F (warpedMeasure σ) := by
  obtain ⟨R, hR, hsub⟩ := cyl_compact_r_bound hcomp
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuous hFc
  let B : Set Cyl := Icc (-R) R ×ˢ (univ : Set (AddCircle P2))
  have hBm : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  have hBfin : warpedMeasure σ B < ⊤ := by
    rw [← lintegral_indicator_one hBm,
      warpedMeasure_lintegral hσ_smooth hσ_pos (measurable_one.indicator hBm)]
    have hle : (∫⁻ r : ℝ, ENNReal.ofReal (σ r) *
        ∫⁻ θ in Ico (0 : ℝ) P2, B.indicator 1 (cylMk (r, θ))) ≤
        ENNReal.ofReal P2 * ∫⁻ r in Icc (-R) R, ENNReal.ofReal (σ r) := by
      rw [← lintegral_const_mul _ hσ_smooth.continuous.measurable.ennreal_ofReal,
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun r => ?_
      by_cases hr : r ∈ Icc (-R) R
      · rw [indicator_of_mem hr]
        have h1 : ∀ θ, B.indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 1 :=
          fun θ => indicator_of_mem (mk_mem_prod hr (mem_univ _)) _
        simp_rw [h1]; simp [Real.volume_Ico, mul_comm]
      · rw [indicator_of_notMem hr]
        have h0 : ∀ θ, B.indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 0 :=
          fun θ => indicator_of_notMem (fun h => hr h.1) _
        simp_rw [h0]; simp
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hσ_smooth.continuous.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -R) (b := R)))
      (Eventually.of_forall fun r => (hσ_pos r).le)]
    exact ENNReal.ofReal_lt_top
  have hdom : Integrable (B.indicator fun _ => max C 0) (warpedMeasure σ) :=
    (integrableOn_const hBfin.ne).integrable_indicator hBm
  refine hdom.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]; exact (hC x).trans (le_max_left C 0)
  · have h0 : F x = 0 := Function.notMem_support.1 fun hs =>
      hx ⟨⟨(hsub x (subset_tsupport F hs)).1.le, (hsub x (subset_tsupport F hs)).2.le⟩, trivial⟩
    rw [h0, norm_zero, indicator_of_notMem hx]

lemma cyl_ibp_dR {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ g : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ) (hg : IsSmoothCylFun g) :
    (∫ x, dR ψ x * g x ∂warpedMeasure σ) =
      - ∫ x, ψ x * ((σ x.1)⁻¹ * dR (fun y => σ y.1 * g y) x) ∂warpedMeasure σ := by
  have hσg : IsSmoothCylFun (fun y : Cyl => σ y.1 * g y) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).mul hg
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hiL : Integrable (fun x => dR ψ x * g x) (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dR_smooth hψ.1)).mul (smoothCylFun_continuous hg))
      ((HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dR_subset ψ))).mul_right)
  have hiR : Integrable (fun x => ψ x * ((σ x.1)⁻¹ * dR (fun y => σ y.1 * g y) x))
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous hψ.1).mul
        (smoothCylFun_continuous (hσi.mul (dR_smooth hσg))))
      hψ.2.mul_right
  obtain ⟨R, hR, hsub⟩ := cyl_compact_r_bound hψ.2
  have hψ_out : ∀ r θ : ℝ, r ∉ Ioo (-R) R → ψ (cylMk (r, θ)) = 0 := fun r θ hr =>
    Function.notMem_support.1 fun hs => hr (hsub _ (subset_tsupport ψ hs))
  have hdψ_out : ∀ r θ : ℝ, r ∉ Ioo (-R) R → dR ψ (cylMk (r, θ)) = 0 := fun r θ hr =>
    Function.notMem_support.1 fun hs => hr (hsub _ (tsupport_dR_subset ψ (subset_tsupport _ hs)))
  rw [warpedMeasure_integral hσ_smooth hσ_pos hiL, warpedMeasure_integral hσ_smooth hσ_pos hiR]
  have hcut : ∀ (F : Cyl → ℝ), IsSmoothCylFun F →
      (∀ r θ, r ∉ Ioo (-R) R → F (cylMk (r, θ)) = 0) →
      (∫ r : ℝ, (∫ θ in (0 : ℝ)..P2, F (cylMk (r, θ))) * σ r) =
        ∫ θ in (0 : ℝ)..P2, ∫ r in (-R)..R, F (cylMk (r, θ)) * σ r := fun F hFs hFo => by
    have hFm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F (cylMk p) * σ p.1) :=
      (smoothCylFun_mk hFs).mul (hσ_smooth.comp contDiff_fst)
    have hstep1 : (∫ r : ℝ, (∫ θ in (0 : ℝ)..P2, F (cylMk (r, θ))) * σ r) =
        ∫ r in (-R)..R, ∫ θ in (0 : ℝ)..P2, F (cylMk (r, θ)) * σ r := by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      have hmul : ∀ r, (∫ θ in (0 : ℝ)..P2, F (cylMk (r, θ))) * σ r =
          ∫ θ in (0 : ℝ)..P2, F (cylMk (r, θ)) * σ r := fun r =>
        (intervalIntegral.integral_mul_const _ _).symm
      simp_rw [hmul]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_
      have hnr : r ∉ Ioo (-R) R := fun h => hr ⟨h.1, h.2.le⟩
      simp [hFo r, hnr]
    rw [hstep1]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_of_le P2_pos.le]
    refine MeasureTheory.integral_integral_swap ?_
    have hKint : IntegrableOn (fun p : ℝ × ℝ => F (cylMk p) * σ p.1)
        (Icc (-R) R ×ˢ Icc (0 : ℝ) P2) (volume.prod volume) :=
      hFm.continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact Integrable.mono_measure hKint (by
      rw [Measure.prod_restrict]
      exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl)
  have h1 := hcut (fun x => dR ψ x * g x) ((dR_smooth hψ.1).mul hg)
    (fun r θ hr => by rw [hdψ_out r θ hr, zero_mul])
  have h2 := hcut (fun x => ψ x * ((σ x.1)⁻¹ * dR (fun y => σ y.1 * g y) x))
    (hψ.1.mul (hσi.mul (dR_smooth hσg)))
    (fun r θ hr => by rw [hψ_out r θ hr, zero_mul])
  rw [h1, h2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun r => ψ (cylMk (r, θ)))
    (u' := fun r => dR ψ (cylMk (r, θ)))
    (v := fun r => σ r * g (cylMk (r, θ)))
    (v' := fun r => dR (fun y => σ y.1 * g y) (cylMk (r, θ)))
    (a := -R) (b := R)
    (fun r _ => (((smoothCylFun_mk hψ.1).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r).hasDerivAt)
    (fun r _ => (((smoothCylFun_mk hσg).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r).hasDerivAt)
    (((smoothCylFun_mk (dR_smooth hψ.1)).comp
      (contDiff_id.prodMk contDiff_const)).continuous.intervalIntegrable (-R) R)
    (((smoothCylFun_mk (dR_smooth hσg)).comp
      (contDiff_id.prodMk contDiff_const)).continuous.intervalIntegrable (-R) R)
  have hl : (∫ r in (-R)..R, dR ψ (cylMk (r, θ)) * g (cylMk (r, θ)) * σ r) =
      ∫ r in (-R)..R, dR ψ (cylMk (r, θ)) * (σ r * g (cylMk (r, θ))) :=
    intervalIntegral.integral_congr fun r _ => by ring
  have hr : (∫ r in (-R)..R,
      ψ (cylMk (r, θ)) * ((σ r)⁻¹ * dR (fun y => σ y.1 * g y) (cylMk (r, θ))) * σ r) =
      ∫ r in (-R)..R, ψ (cylMk (r, θ)) * dR (fun y => σ y.1 * g y) (cylMk (r, θ)) :=
    intervalIntegral.integral_congr fun r _ => by field_simp [(hσ_pos r).ne']
  rw [hψ_out R θ (by simp), hψ_out (-R) θ (by simp), zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hr' : (∫ r in (-R)..R,
      ψ (cylMk (r, θ)) * ((σ (cylMk (r, θ)).1)⁻¹ * dR (fun y => σ y.1 * g y) (cylMk (r, θ))) * σ r) =
      ∫ r in (-R)..R, ψ (cylMk (r, θ)) * dR (fun y => σ y.1 * g y) (cylMk (r, θ)) := hr
  rw [hl, hr']; linarith

lemma cyl_ibp_dTheta {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ g : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ) (hg : IsSmoothCylFun g) :
    (∫ x, dTheta ψ x * g x ∂warpedMeasure σ) =
      - ∫ x, ψ x * dTheta g x ∂warpedMeasure σ := by
  have hiL : Integrable (fun x => dTheta ψ x * g x) (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dTheta_smooth hψ.1)).mul (smoothCylFun_continuous hg))
      ((HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_right)
  have hiR : Integrable (fun x => ψ x * dTheta g x) (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous (dTheta_smooth hg)))
      hψ.2.mul_right
  rw [warpedMeasure_integral hσ_smooth hσ_pos hiL, warpedMeasure_integral hσ_smooth hσ_pos hiR,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hper : ∀ F : Cyl → ℝ, F (cylMk (r, P2)) = F (cylMk (r, 0)) := fun F => by
    congr 1; simp only [cylMk, Prod.mk.injEq, true_and]
    exact ((addCircle_eq_iff_int_mul 0 P2).2 ⟨1, by simp⟩).symm
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ => ψ (cylMk (r, θ)))
    (u' := fun θ => dTheta ψ (cylMk (r, θ)))
    (v := fun θ => g (cylMk (r, θ)))
    (v' := fun θ => dTheta g (cylMk (r, θ)))
    (a := 0) (b := P2)
    (fun θ _ => by
      rw [dTheta_cylMk]
      exact (((smoothCylFun_mk hψ.1).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt)
    (fun θ _ => by
      rw [dTheta_cylMk]
      exact (((smoothCylFun_mk hg).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt)
    (((smoothCylFun_mk (dTheta_smooth hψ.1)).comp
      (contDiff_const.prodMk contDiff_id)).continuous.intervalIntegrable 0 P2)
    (((smoothCylFun_mk (dTheta_smooth hg)).comp
      (contDiff_const.prodMk contDiff_id)).continuous.intervalIntegrable 0 P2)
  rw [hper ψ, hper g, sub_self, zero_sub] at hibp
  have hneg : (∫ θ in (0 : ℝ)..P2, dTheta ψ (cylMk (r, θ)) * g (cylMk (r, θ))) =
      - ∫ θ in (0 : ℝ)..P2, ψ (cylMk (r, θ)) * dTheta g (cylMk (r, θ)) := by linarith
  dsimp only; rw [hneg, neg_mul]

lemma ibp_rotForm {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ)
    {η : DiffForm 2 1 Cyl} {dη : DiffForm 2 2 Cyl}
    (hη : IsSmoothForm η) (hd : IsExtDeriv η dη) :
    (∫ x, formInner (warpedMetric σ hσ_smooth hσ_pos) x (rotForm σ ψ x) (η x)
        ∂warpedMeasure σ) =
      ∫ x, ψ x * comp2 σ dη x ∂warpedMeasure σ := by
  obtain ⟨ha, hb⟩ := isSmoothForm_comp1 hσ_smooth hσ_pos hη
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hσb : IsSmoothCylFun (fun y : Cyl => σ y.1 * comp1t σ η y) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).mul hb
  have hsupp_dt : HasCompactSupport (dTheta ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ.2
      ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))
  have hsupp_dr : HasCompactSupport (dR ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ.2
      ((subset_tsupport _).trans (tsupport_dR_subset ψ))
  have h1 : Integrable (fun x => dTheta ψ x * ((σ x.1)⁻¹ * comp1r σ η x)) (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dTheta_smooth hψ.1)).mul
        (smoothCylFun_continuous (hσi.mul ha))) hsupp_dt.mul_right
  have h2 : Integrable (fun x => dR ψ x * comp1t σ η x) (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dR_smooth hψ.1)).mul (smoothCylFun_continuous hb))
      hsupp_dr.mul_right
  have hL : (fun x => formInner (warpedMetric σ hσ_smooth hσ_pos) x (rotForm σ ψ x) (η x)) =
      fun x => dTheta ψ x * ((σ x.1)⁻¹ * comp1r σ η x) - dR ψ x * comp1t σ η x := funext fun x => by
    rw [formInner_one_eq hσ_smooth hσ_pos x]
    change comp1r σ (rotForm σ ψ) x * comp1r σ η x +
      comp1t σ (rotForm σ ψ) x * comp1t σ η x = _
    unfold rotForm
    rw [comp1r_mk1Form, comp1t_mk1Form hσ_pos]; ring
  have hdt_eq : ∀ x, dTheta (fun y => (σ y.1)⁻¹ * comp1r σ η y) x =
      (σ x.1)⁻¹ * dTheta (comp1r σ η) x := fun x => by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
    have hx : x = cylMk (x.1, θ) := Prod.ext rfl hθ.symm
    rw [hx, dTheta_cylMk, dTheta_cylMk]
    exact deriv_const_mul (σ x.1)⁻¹
      (((smoothCylFun_mk ha).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ)
  rw [hL, integral_sub h1 h2,
    cyl_ibp_dTheta hσ_smooth hσ_pos hψ
      (show IsSmoothCylFun (fun y => (σ y.1)⁻¹ * comp1r σ η y) from hσi.mul ha),
    cyl_ibp_dR hσ_smooth hσ_pos hψ hb]
  have hiA : Integrable (fun x => ψ x * dTheta (fun y => (σ y.1)⁻¹ * comp1r σ η y) x)
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous (dTheta_smooth (hσi.mul ha))))
      hψ.2.mul_right
  have hiB : Integrable (fun x => ψ x * ((σ x.1)⁻¹ * dR (fun y => σ y.1 * comp1t σ η y) x))
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous (hσi.mul (dR_smooth hσb))))
      hψ.2.mul_right
  rw [sub_neg_eq_add, neg_add_eq_sub, ← integral_sub hiB hiA]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hdt_eq x, isExtDeriv_one_comp2 hσ_smooth hσ_pos hη hd x]
  unfold curlScalar; ring

lemma isCodiff_mk2 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {q : Cyl → ℝ} (hq : IsSmoothCylFun q) :
    IsCodiff (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ)
      (mk2Form σ q) (rotForm σ q) := by
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  refine ⟨isSmoothForm_mk1 hσ_smooth (hσi.mul (dTheta_smooth hq)) (dR_smooth hq).neg,
    fun α dα hα hdα => ?_⟩
  obtain ⟨ha, hb⟩ := isSmoothForm_comp1 hσ_smooth hσ_pos hα.1
  have hac : HasCompactSupport (comp1r σ α) :=
    HasCompactSupport.of_support_subset_isCompact hα.2 fun x hx =>
      subset_closure fun h0 => hx (by simp [comp1r, h0])
  have hbc : HasCompactSupport (comp1t σ α) :=
    HasCompactSupport.of_support_subset_isCompact hα.2 fun x hx =>
      subset_closure fun h0 => hx (by simp [comp1t, h0])
  have hσb_c : HasCompactSupport (fun y : Cyl => σ y.1 * comp1t σ α y) := hbc.mul_left
  have hσb_s : IsSmoothCylFun (fun y : Cyl => σ y.1 * comp1t σ α y) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).mul hb
  have hL : (fun x => formInner (warpedMetric σ hσ_smooth hσ_pos) x (dα x) (mk2Form σ q x)) =
      fun x => dR (fun y => σ y.1 * comp1t σ α y) x * ((σ x.1)⁻¹ * q x) -
        dTheta (comp1r σ α) x * ((σ x.1)⁻¹ * q x) := funext fun x => by
    rw [formInner_two_eq hσ_smooth hσ_pos x]
    change comp2 σ dα x * comp2 σ (mk2Form σ q) x = _
    rw [comp2_mk2Form hσ_pos, isExtDeriv_one_comp2 hσ_smooth hσ_pos hα.1 hdα x]
    unfold curlScalar; ring
  have hi1 : Integrable (fun x => dR (fun y => σ y.1 * comp1t σ α y) x * ((σ x.1)⁻¹ * q x))
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dR_smooth hσb_s)).mul (smoothCylFun_continuous (hσi.mul hq)))
      ((HasCompactSupport.of_support_subset_isCompact hσb_c
        ((subset_tsupport _).trans (tsupport_dR_subset _))).mul_right)
  have hi2 : Integrable (fun x => dTheta (comp1r σ α) x * ((σ x.1)⁻¹ * q x))
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dTheta_smooth ha)).mul (smoothCylFun_continuous (hσi.mul hq)))
      ((HasCompactSupport.of_support_subset_isCompact hac
        ((subset_tsupport _).trans (tsupport_dTheta_subset _))).mul_right)
  have hσiq : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹ * q y) := hσi.mul hq
  rw [hL, integral_sub hi1 hi2,
    cyl_ibp_dR hσ_smooth hσ_pos ⟨hσb_s, hσb_c⟩ hσiq,
    cyl_ibp_dTheta hσ_smooth hσ_pos ⟨ha, hac⟩ hσiq, sub_neg_eq_add]
  have hσq : (fun y : Cyl => σ y.1 * ((σ y.1)⁻¹ * q y)) = q := funext fun y => by
    rw [← mul_assoc, mul_inv_cancel₀ (hσ_pos y.1).ne', one_mul]
  have hdt_eq : ∀ x, dTheta (fun y => (σ y.1)⁻¹ * q y) x = (σ x.1)⁻¹ * dTheta q x := fun x => by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
    have hx : x = cylMk (x.1, θ) := Prod.ext rfl hθ.symm
    rw [hx, dTheta_cylMk, dTheta_cylMk]
    exact deriv_const_mul (σ x.1)⁻¹
      (((smoothCylFun_mk hq).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ)
  rw [hσq]
  have hj1 : Integrable (fun x => (σ x.1 * comp1t σ α x) * ((σ x.1)⁻¹ * dR q x))
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous hσb_s).mul (smoothCylFun_continuous (hσi.mul (dR_smooth hq))))
      hσb_c.mul_right
  have hj2 : Integrable (fun x => comp1r σ α x * dTheta (fun y => (σ y.1)⁻¹ * q y) x)
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous ha).mul (smoothCylFun_continuous (dTheta_smooth (hσi.mul hq))))
      hac.mul_right
  rw [neg_add_eq_sub, ← integral_sub hj2 hj1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hdt_eq x, formInner_one_eq hσ_smooth hσ_pos x]
  change _ = comp1r σ α x * comp1r σ (rotForm σ q) x +
    comp1t σ α x * comp1t σ (rotForm σ q) x
  unfold rotForm
  rw [comp1r_mk1Form, comp1t_mk1Form hσ_pos]
  have hs : σ x.1 ≠ 0 := (hσ_pos x.1).ne'
  field_simp [hs]; ring

lemma isCodiff_mk1 {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {a b : Cyl → ℝ} (ha : IsSmoothCylFun a) (hb : IsSmoothCylFun b) :
    IsCodiff (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ)
      (mk1Form σ a b) (mk0Form (divScalar σ a b)) := by
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hσa : IsSmoothCylFun (fun y : Cyl => σ y.1 * a y) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).mul ha
  have hds : IsSmoothCylFun (divScalar σ a b) :=
    hσi.neg.mul ((dR_smooth hσa).add (dTheta_smooth hb))
  refine ⟨isSmoothForm_mk0 hds, fun α dα hα hdα => ?_⟩
  have hf : IsSmoothCylFun (comp0 α) := isSmoothForm_comp0 hα.1
  have hfc : HasCompactSupport (comp0 α) :=
    HasCompactSupport.of_support_subset_isCompact hα.2 fun x hx =>
      subset_closure fun h0 => hx (by simp [comp0, h0])
  have hL : (fun x => formInner (warpedMetric σ hσ_smooth hσ_pos) x (dα x) (mk1Form σ a b x)) =
      fun x => dR (comp0 α) x * a x + dTheta (comp0 α) x * ((σ x.1)⁻¹ * b x) := funext fun x => by
    rw [formInner_one_eq hσ_smooth hσ_pos x]
    obtain ⟨hdr, hdt⟩ := isExtDeriv_zero_eq hσ_pos hα.1 hdα x
    change comp1r σ dα x * comp1r σ (mk1Form σ a b) x +
      comp1t σ dα x * comp1t σ (mk1Form σ a b) x = _
    rw [hdr, hdt, comp1r_mk1Form, comp1t_mk1Form hσ_pos]; ring
  have hi1 : Integrable (fun x => dR (comp0 α) x * a x) (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dR_smooth hf)).mul (smoothCylFun_continuous ha))
      ((HasCompactSupport.of_support_subset_isCompact hfc
        ((subset_tsupport _).trans (tsupport_dR_subset _))).mul_right)
  have hi2 : Integrable (fun x => dTheta (comp0 α) x * ((σ x.1)⁻¹ * b x)) (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous (dTheta_smooth hf)).mul (smoothCylFun_continuous (hσi.mul hb)))
      ((HasCompactSupport.of_support_subset_isCompact hfc
        ((subset_tsupport _).trans (tsupport_dTheta_subset _))).mul_right)
  have hdt_eq : ∀ x, dTheta (fun y => (σ y.1)⁻¹ * b y) x = (σ x.1)⁻¹ * dTheta b x := fun x => by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
    have hx : x = cylMk (x.1, θ) := Prod.ext rfl hθ.symm
    rw [hx, dTheta_cylMk, dTheta_cylMk]
    exact deriv_const_mul (σ x.1)⁻¹
      (((smoothCylFun_mk hb).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ)
  rw [hL, integral_add hi1 hi2,
    cyl_ibp_dR hσ_smooth hσ_pos ⟨hf, hfc⟩ ha,
    cyl_ibp_dTheta hσ_smooth hσ_pos ⟨hf, hfc⟩
      (show IsSmoothCylFun (fun y => (σ y.1)⁻¹ * b y) from hσi.mul hb)]
  have hj1 : Integrable (fun x => comp0 α x * ((σ x.1)⁻¹ * dR (fun y => σ y.1 * a y) x))
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous hf).mul (smoothCylFun_continuous (hσi.mul (dR_smooth hσa))))
      hfc.mul_right
  have hj2 : Integrable (fun x => comp0 α x * dTheta (fun y => (σ y.1)⁻¹ * b y) x)
      (warpedMeasure σ) :=
    cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
      ((smoothCylFun_continuous hf).mul (smoothCylFun_continuous (dTheta_smooth (hσi.mul hb))))
      hfc.mul_right
  rw [← neg_add, ← integral_add hj1 hj2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hdt_eq x, formInner_zero_eq hσ_smooth hσ_pos x]
  change _ = comp0 α x * divScalar σ a b x
  unfold divScalar; ring

lemma mk1Form_eq_self {σ : ℝ → ℝ} (hσ_pos : ∀ r, 0 < σ r) (η : DiffForm 2 1 Cyl) :
    mk1Form σ (comp1r σ η) (comp1t σ η) = η := by
  funext x; ext v
  have h1 := (η x).map_update_add v 0
    (eCoord 0 (v 0) • stdFrame σ x 0) ((σ x.1 * eCoord 1 (v 0)) • stdFrame σ x 1)
  have h2 := (η x).map_update_smul v 0 (eCoord 0 (v 0)) (stdFrame σ x 0)
  have h3 := (η x).map_update_smul v 0 (σ x.1 * eCoord 1 (v 0)) (stdFrame σ x 1)
  have hup : ∀ w, Function.update v 0 w = fun _ => w := fun w => by ext i; fin_cases i; rfl
  have hveq : Function.update v 0 (v 0) = v := Function.update_eq_self 0 v
  rw [← tangent_expand_stdFrame hσ_pos x (v 0), hveq, hup, hup] at h1
  rw [hup, hup, smul_eq_mul] at h2 h3
  rw [h1, h2, h3]
  change comp1r σ η x * eCoord 0 (v 0) + σ x.1 * comp1t σ η x * eCoord 1 (v 0) = _
  unfold comp1r comp1t; ring

lemma mk2Form_eq_self {σ : ℝ → ℝ} (hσ_pos : ∀ r, 0 < σ r) (η : DiffForm 2 2 Cyl) :
    mk2Form σ (comp2 σ η) = η := by
  funext x; ext v
  have hv : (![v 0, v 1] : Fin 2 → TangentSpace (RModel 2) x) = v := by ext i; fin_cases i <;> rfl
  rw [← hv, alt2_expand hσ_pos x (η x) (v 0) (v 1)]
  change σ x.1 * comp2 σ η x *
    (eCoord 0 (v 0) * eCoord 1 (v 1) - eCoord 1 (v 0) * eCoord 0 (v 1)) = _
  unfold comp2; ring

lemma smooth_cyl_bump_at (x₀ : Cyl) {U : Set Cyl} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ ψ : Cyl → ℝ, IsSmoothCompactCylFun ψ ∧ (∀ x, 0 ≤ ψ x) ∧ 0 < ψ x₀ ∧
      (∀ x, x ∉ U → ψ x = 0) := by
  let e := chartAt (Euc 2) x₀
  have hmem : x₀ ∈ e.source := mem_chart_source (Euc 2) x₀
  have hsymm : (e.symm : Euc 2 → Cyl) = cylEuc := chartAt_cyl_symm x₀
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (U ∩ e.source)) :=
    e.open_target.inter (by rw [hsymm]; exact (hU.inter e.open_source).preimage continuous_cylEuc)
  have hu₀ : e x₀ ∈ e.target ∩ e.symm ⁻¹' (U ∩ e.source) :=
    ⟨e.map_source hmem, show e.symm (e x₀) ∈ U ∩ e.source by
      rw [e.left_inv hmem]; exact ⟨hx₀, hmem⟩⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (e x₀) hu₀
  let B : ContDiffBump (e x₀) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hBc : Metric.closedBall (e x₀) (δ / 2) ⊆ e.target ∩ e.symm ⁻¹' (U ∩ e.source) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let ψ : Cyl → ℝ := fun x =>
    @dite ℝ (x ∈ e.source) (Classical.propDecidable _) (fun _ => (B : Euc 2 → ℝ) (e x)) (fun _ => 0)
  have hK : IsCompact (e.symm '' Metric.closedBall (e x₀) (δ / 2)) := by
    rw [hsymm]; exact (isCompact_closedBall (e x₀) (δ / 2)).image continuous_cylEuc
  have hzero_out : ∀ x, x ∉ e.symm '' Metric.closedBall (e x₀) (δ / 2) → ψ x = 0 := fun x hx => by
    dsimp only [ψ]; split_ifs with hs
    · by_contra hne
      have hm : e x ∈ Metric.ball (e x₀) (δ / 2) := by
        have : e x ∈ Function.support (B : Euc 2 → ℝ) := hne
        rwa [B.support_eq] at this
      exact hx ⟨e x, Metric.ball_subset_closedBall hm, e.left_inv hs⟩
    · rfl
  have hmd : ContMDiff (RModel 2) RealModel ∞ ψ := fun x => by
    by_cases hs : x ∈ e.source
    · have hBinf : ContDiff ℝ ∞ (B : Euc 2 → ℝ) :=
        contDiff_infty.2 fun m => B.contDiff (n := m)
      have hc : ContMDiffAt (RModel 2) RealModel ∞ ((B : Euc 2 → ℝ) ∘ e) x :=
        (contMDiff_iff_contDiff.2 hBinf).contMDiffAt.comp x
          (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hs)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hs] with y hy
      simp [ψ, hy]
    · have hnot : x ∉ e.symm '' Metric.closedBall (e x₀) (δ / 2) := by
        rintro ⟨u, hu, rfl⟩; exact hs (hBc hu).2.2
      refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with y hy
      exact hzero_out y hy
  refine ⟨ψ, ⟨(contMDiff_cyl_iff ψ).1 hmd,
    HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
      by_contra hnx; exact hx (hzero_out x hnx)⟩, ?_, ?_, ?_⟩
  · intro x; dsimp only [ψ]; split_ifs; exact B.nonneg; exact le_rfl
  · dsimp only [ψ]; rw [dif_pos hmem, B.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    exact zero_lt_one
  · intro x hxU; refine hzero_out x ?_; rintro ⟨u, hu, rfl⟩; exact hxU (hBc hu).2.1

lemma cyl_measure_open_pos {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {U : Set Cyl} (hU : IsOpen U) {x₀ : Cyl} (hx₀ : x₀ ∈ U) :
    0 < warpedMeasure σ U := by
  let e := chartAt (Euc 2) x₀
  have hmem : x₀ ∈ e.source := mem_chart_source (Euc 2) x₀
  have hsub : U ∩ e.source ⊆ e.source := inter_subset_right
  have hm : MeasurableSet (U ∩ e.source) := (hU.inter e.open_source).measurableSet
  refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_left : U ∩ e.source ⊆ U))
  rw [warpedMeasure_isRiemannianVolume hσ_smooth hσ_pos x₀ (U ∩ e.source) hm hsub]
  have hopen_img : IsOpen (e '' (U ∩ e.source)) := by
    have heq : e '' (U ∩ e.source) = e.target ∩ cylEuc ⁻¹' (U ∩ e.source) := by
      ext u; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e.map_source hy.2, show cylEuc (e y) ∈ U ∩ e.source by
          rw [← chartAt_cyl_symm x₀, e.left_inv hy.2]; exact hy⟩
      · rintro ⟨hut, hu⟩
        exact ⟨cylEuc u, hu, by rw [← chartAt_cyl_symm x₀]; exact e.right_inv hut⟩
    rw [heq]; exact e.open_target.inter ((hU.inter e.open_source).preimage continuous_cylEuc)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_img (e x₀) ⟨x₀, ⟨hx₀, hmem⟩, rfl⟩
  let K := Metric.closedBall (e x₀) (δ / 2)
  have hKsub : K ⊆ e '' (U ∩ e.source) := (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨u_min, _, hmin⟩ := (isCompact_closedBall (e x₀) (δ / 2)).exists_isMinOn
    ⟨e x₀, Metric.mem_closedBall_self (by positivity)⟩
    (hσ_smooth.continuous.comp (contDiff_euc2_coord 0).continuous).continuousOn
  have hc_pos : 0 < ENNReal.ofReal (σ (u_min 0)) := ENNReal.ofReal_pos.2 (hσ_pos _)
  have hK_pos : 0 < (volume : Measure (Euc 2)) K :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (e x₀) (by positivity : 0 < δ / 2))
      (measure_mono Metric.ball_subset_closedBall)
  calc (0 : ENNReal) < ENNReal.ofReal (σ (u_min 0)) * volume K :=
        ENNReal.mul_pos hc_pos.ne' hK_pos.ne'
    _ = ∫⁻ _ in K, ENNReal.ofReal (σ (u_min 0)) := by simp
    _ ≤ ∫⁻ u in K, ENNReal.ofReal (Real.sqrt (metricDet (warpedMetric σ hσ_smooth hσ_pos) e u)) :=
        setLIntegral_mono' measurableSet_closedBall fun u hu => by
          rw [warpedMetricDet hσ_smooth hσ_pos x₀ u]
          exact ENNReal.ofReal_le_ofReal (hmin hu)
    _ ≤ _ := lintegral_mono_set hKsub

lemma cyl_eq_zero_of_forall_bump {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {F : Cyl → ℝ} (hFc : Continuous F)
    (hzero : ∀ ψ : Cyl → ℝ, IsSmoothCompactCylFun ψ → (∫ x, ψ x * F x ∂warpedMeasure σ) = 0) :
    F = 0 := by
  funext x₀
  by_contra hne
  have hcase : ∀ G : Cyl → ℝ, Continuous G →
      (∀ ψ : Cyl → ℝ, IsSmoothCompactCylFun ψ → (∫ x, ψ x * G x ∂warpedMeasure σ) = 0) →
      ¬ 0 < G x₀ := fun G hGc hGz hpos => by
    let U := {x : Cyl | G x₀ / 2 < G x}
    have hU : IsOpen U := isOpen_lt continuous_const hGc
    obtain ⟨ψ, hψ, hψ_nn, hψ_pos, hψ_out⟩ := smooth_cyl_bump_at x₀ hU (half_lt_self hpos)
    let V := {x : Cyl | ψ x₀ / 2 < ψ x} ∩ U
    have hV : IsOpen V := (isOpen_lt continuous_const (smoothCylFun_continuous hψ.1)).inter hU
    have hxV : x₀ ∈ V := ⟨half_lt_self hψ_pos, half_lt_self hpos⟩
    have hVpos : 0 < warpedMeasure σ V := cyl_measure_open_pos hσ_smooth hσ_pos hV hxV
    have hint : Integrable (fun x => ψ x * G x) (warpedMeasure σ) :=
      cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
        ((smoothCylFun_continuous hψ.1).mul hGc) hψ.2.mul_right
    have hnn : ∀ x, 0 ≤ ψ x * G x := fun x => by
      by_cases hxU : x ∈ U
      · exact mul_nonneg (hψ_nn x) (by change G x₀ / 2 < G x at hxU; linarith)
      · rw [hψ_out x hxU, zero_mul]
    obtain ⟨x₁, hx₁V⟩ := nonempty_of_measure_ne_zero hVpos.ne'
    let W := V ∩ (Ioo (x₁.1 - 1) (x₁.1 + 1) ×ˢ (univ : Set (AddCircle P2)))
    have hW : IsOpen W := hV.inter (isOpen_Ioo.prod isOpen_univ)
    have hxW : x₁ ∈ W := ⟨hx₁V, ⟨by linarith, by linarith⟩, trivial⟩
    have hWpos : 0 < warpedMeasure σ W := cyl_measure_open_pos hσ_smooth hσ_pos hW hxW
    have hWsub : W ⊆ Icc (x₁.1 - 1) (x₁.1 + 1) ×ˢ (univ : Set (AddCircle P2)) :=
      fun y hy => ⟨⟨hy.2.1.1.le, hy.2.1.2.le⟩, trivial⟩
    have hWfin : warpedMeasure σ W < ⊤ := by
      let B : Set Cyl := Icc (x₁.1 - 1) (x₁.1 + 1) ×ˢ (univ : Set (AddCircle P2))
      have hBm : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
      refine lt_of_le_of_lt (measure_mono hWsub) ?_
      rw [← lintegral_indicator_one hBm,
        warpedMeasure_lintegral hσ_smooth hσ_pos (measurable_one.indicator hBm)]
      have hle : (∫⁻ r : ℝ, ENNReal.ofReal (σ r) *
          ∫⁻ θ in Ico (0 : ℝ) P2, B.indicator 1 (cylMk (r, θ))) ≤
          ENNReal.ofReal P2 * ∫⁻ r in Icc (x₁.1 - 1) (x₁.1 + 1), ENNReal.ofReal (σ r) := by
        rw [← lintegral_const_mul _ hσ_smooth.continuous.measurable.ennreal_ofReal,
          ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ Icc (x₁.1 - 1) (x₁.1 + 1)
        · rw [indicator_of_mem hr]
          have h1 : ∀ θ, B.indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 1 :=
            fun θ => indicator_of_mem (mk_mem_prod hr (mem_univ _)) _
          simp_rw [h1]; simp [Real.volume_Ico, mul_comm]
        · rw [indicator_of_notMem hr]
          have h0 : ∀ θ, B.indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 0 :=
            fun θ => indicator_of_notMem (fun h => hr h.1) _
          simp_rw [h0]; simp
      refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hσ_smooth.continuous.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
        (Eventually.of_forall fun r => (hσ_pos r).le)]
      exact ENNReal.ofReal_lt_top
    let c : ℝ := (ψ x₀ / 2) * (G x₀ / 2)
    have hc : 0 < c := by positivity
    have hlow : c * (warpedMeasure σ W).toReal ≤ ∫ x, ψ x * G x ∂warpedMeasure σ := by
      calc c * (warpedMeasure σ W).toReal
          = ∫ _ in W, c ∂warpedMeasure σ := by simp [mul_comm, Measure.real]
        _ ≤ ∫ x in W, ψ x * G x ∂warpedMeasure σ :=
            setIntegral_mono_on (integrableOn_const hWfin.ne) hint.integrableOn hW.measurableSet
              fun x hx => mul_le_mul hx.1.1.le hx.1.2.le (by positivity) (hψ_nn x)
        _ ≤ ∫ x, ψ x * G x ∂warpedMeasure σ :=
            setIntegral_le_integral hint (Eventually.of_forall hnn)
    have hgt : 0 < c * (warpedMeasure σ W).toReal :=
      mul_pos hc (ENNReal.toReal_pos hWpos.ne' hWfin.ne)
    linarith [hGz ψ hψ]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcase (-F) hFc.neg (fun ψ hψ => by
      simpa [Pi.neg_apply, mul_neg, integral_neg] using hzero ψ hψ) (neg_pos.2 hlt)
  · exact hcase F hFc hzero hgt

lemma isCodiff_zero_unique {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {η : DiffForm 2 1 Cyl} {δ₁ δ₂ : DiffForm 2 0 Cyl}
    (h₁ : IsCodiff (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η δ₁)
    (h₂ : IsCodiff (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η δ₂) :
    comp0 δ₁ = comp0 δ₂ := by
  have hdiff : comp0 δ₁ - comp0 δ₂ = 0 := by
    refine cyl_eq_zero_of_forall_bump hσ_smooth hσ_pos
      ((smoothCylFun_continuous (isSmoothForm_comp0 h₁.1)).sub
        (smoothCylFun_continuous (isSmoothForm_comp0 h₂.1))) fun ψ hψ => ?_
    have hαc : IsSmoothCompactForm (mk0Form ψ) :=
      ⟨isSmoothForm_mk0 hψ.1, isCompact_form_support hψ.2 fun x hx =>
        subset_tsupport ψ fun h0 => hx (AlternatingMap.ext fun _ => h0)⟩
    have hdα := isExtDeriv_mk0 hσ_smooth hσ_pos hψ.1
    have he1 := h₁.2 (mk0Form ψ) (gradForm σ ψ) hαc hdα
    have he2 := h₂.2 (mk0Form ψ) (gradForm σ ψ) hαc hdα
    have hi1 : Integrable (fun x => ψ x * comp0 δ₁ x) (warpedMeasure σ) :=
      cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
        ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous (isSmoothForm_comp0 h₁.1)))
        hψ.2.mul_right
    have hi2 : Integrable (fun x => ψ x * comp0 δ₂ x) (warpedMeasure σ) :=
      cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
        ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous (isSmoothForm_comp0 h₂.1)))
        hψ.2.mul_right
    have hsub : (fun x => ψ x * (comp0 δ₁ - comp0 δ₂) x) =
        fun x => ψ x * comp0 δ₁ x - ψ x * comp0 δ₂ x := funext fun x => mul_sub _ _ _
    simp_rw [formInner_zero_eq hσ_smooth hσ_pos] at he1 he2
    change _ = ∫ x, ψ x * comp0 δ₁ x ∂warpedMeasure σ at he1
    change _ = ∫ x, ψ x * comp0 δ₂ x ∂warpedMeasure σ at he2
    rw [hsub, integral_sub hi1 hi2, ← he1, ← he2, sub_self]
  exact sub_eq_zero.1 hdiff

lemma isCodiff_one_unique {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {η : DiffForm 2 2 Cyl} {δ₁ δ₂ : DiffForm 2 1 Cyl}
    (h₁ : IsCodiff (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η δ₁)
    (h₂ : IsCodiff (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η δ₂) :
    δ₁ = δ₂ := by
  obtain ⟨ha1, hb1⟩ := isSmoothForm_comp1 hσ_smooth hσ_pos h₁.1
  obtain ⟨ha2, hb2⟩ := isSmoothForm_comp1 hσ_smooth hσ_pos h₂.1
  have hr : comp1r σ δ₁ = comp1r σ δ₂ := sub_eq_zero.1 <|
    cyl_eq_zero_of_forall_bump hσ_smooth hσ_pos
      ((smoothCylFun_continuous ha1).sub (smoothCylFun_continuous ha2)) fun ψ hψ => by
        let α := mk1Form σ ψ 0
        have hαc : IsSmoothCompactForm α :=
          ⟨isSmoothForm_mk1 hσ_smooth hψ.1 contDiff_const,
            isCompact_form_support hψ.2 fun x hx =>
              subset_tsupport ψ fun h0 => hx (AlternatingMap.ext fun v => by
                change ψ x * _ + σ x.1 * 0 * _ = 0; simp [h0])⟩
        have hdα := isExtDeriv_mk1 hσ_smooth hσ_pos hψ.1 (b := 0) contDiff_const
        have he1 := h₁.2 α _ hαc hdα
        have he2 := h₂.2 α _ hαc hdα
        have hf1 : (fun x => formInner (warpedMetric σ hσ_smooth hσ_pos) x (α x) (δ₁ x)) =
            fun x => ψ x * comp1r σ δ₁ x := funext fun x => by
          rw [formInner_one_eq hσ_smooth hσ_pos x]
          change comp1r σ α x * comp1r σ _ x + comp1t σ α x * comp1t σ _ x = _
          simp only [α, comp1r_mk1Form, comp1t_mk1Form hσ_pos, Pi.zero_apply, zero_mul, add_zero]
        have hf2 : (fun x => formInner (warpedMetric σ hσ_smooth hσ_pos) x (α x) (δ₂ x)) =
            fun x => ψ x * comp1r σ δ₂ x := funext fun x => by
          rw [formInner_one_eq hσ_smooth hσ_pos x]
          change comp1r σ α x * comp1r σ _ x + comp1t σ α x * comp1t σ _ x = _
          simp only [α, comp1r_mk1Form, comp1t_mk1Form hσ_pos, Pi.zero_apply, zero_mul, add_zero]
        rw [hf1] at he1; rw [hf2] at he2
        have hi1 : Integrable (fun x => ψ x * comp1r σ δ₁ x) (warpedMeasure σ) :=
          cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
            ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous ha1)) hψ.2.mul_right
        have hi2 : Integrable (fun x => ψ x * comp1r σ δ₂ x) (warpedMeasure σ) :=
          cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
            ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous ha2)) hψ.2.mul_right
        rw [show (fun x => ψ x * (comp1r σ δ₁ - comp1r σ δ₂) x) =
            fun x => ψ x * comp1r σ δ₁ x - ψ x * comp1r σ δ₂ x from funext fun _ => mul_sub _ _ _,
          integral_sub hi1 hi2, ← he1, ← he2, sub_self]
  have ht : comp1t σ δ₁ = comp1t σ δ₂ := sub_eq_zero.1 <|
    cyl_eq_zero_of_forall_bump hσ_smooth hσ_pos
      ((smoothCylFun_continuous hb1).sub (smoothCylFun_continuous hb2)) fun ψ hψ => by
        let α := mk1Form σ 0 ψ
        have hαc : IsSmoothCompactForm α :=
          ⟨isSmoothForm_mk1 hσ_smooth contDiff_const hψ.1,
            isCompact_form_support hψ.2 fun x hx =>
              subset_tsupport ψ fun h0 => hx (AlternatingMap.ext fun v => by
                change 0 * _ + σ x.1 * ψ x * _ = 0; simp [h0])⟩
        have hdα := isExtDeriv_mk1 hσ_smooth hσ_pos (a := 0) contDiff_const hψ.1
        have he1 := h₁.2 α _ hαc hdα
        have he2 := h₂.2 α _ hαc hdα
        have hf1 : (fun x => formInner (warpedMetric σ hσ_smooth hσ_pos) x (α x) (δ₁ x)) =
            fun x => ψ x * comp1t σ δ₁ x := funext fun x => by
          rw [formInner_one_eq hσ_smooth hσ_pos x]
          change comp1r σ α x * comp1r σ _ x + comp1t σ α x * comp1t σ _ x = _
          simp only [α, comp1r_mk1Form, comp1t_mk1Form hσ_pos, Pi.zero_apply, zero_mul, zero_add]
        have hf2 : (fun x => formInner (warpedMetric σ hσ_smooth hσ_pos) x (α x) (δ₂ x)) =
            fun x => ψ x * comp1t σ δ₂ x := funext fun x => by
          rw [formInner_one_eq hσ_smooth hσ_pos x]
          change comp1r σ α x * comp1r σ _ x + comp1t σ α x * comp1t σ _ x = _
          simp only [α, comp1r_mk1Form, comp1t_mk1Form hσ_pos, Pi.zero_apply, zero_mul, zero_add]
        rw [hf1] at he1; rw [hf2] at he2
        have hi1 : Integrable (fun x => ψ x * comp1t σ δ₁ x) (warpedMeasure σ) :=
          cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
            ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous hb1)) hψ.2.mul_right
        have hi2 : Integrable (fun x => ψ x * comp1t σ δ₂ x) (warpedMeasure σ) :=
          cyl_integrable_of_smooth_compact hσ_smooth hσ_pos
            ((smoothCylFun_continuous hψ.1).mul (smoothCylFun_continuous hb2)) hψ.2.mul_right
        rw [show (fun x => ψ x * (comp1t σ δ₁ - comp1t σ δ₂) x) =
            fun x => ψ x * comp1t σ δ₁ x - ψ x * comp1t σ δ₂ x from funext fun _ => mul_sub _ _ _,
          integral_sub hi1 hi2, ← he1, ← he2, sub_self]
  rw [← mk1Form_eq_self hσ_pos δ₁, ← mk1Form_eq_self hσ_pos δ₂, hr, ht]

-- Density of smooth compactly supported functions in Lp ℝ 2 (warpedMeasure σ)

lemma warpedMeasure_locallyFinite {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_pos : ∀ r, 0 < σ r) : IsLocallyFiniteMeasure (warpedMeasure σ) := by
  refine ⟨fun x => ⟨Ioo (x.1 - 1) (x.1 + 1) ×ˢ (univ : Set (AddCircle P2)),
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩⟩
  let B : Set Cyl := Icc (x.1 - 1) (x.1 + 1) ×ˢ (univ : Set (AddCircle P2))
  have hBm : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  refine lt_of_le_of_lt (measure_mono (t := B) fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, trivial⟩) ?_
  rw [← lintegral_indicator_one hBm,
    warpedMeasure_lintegral hσ_smooth hσ_pos (measurable_one.indicator hBm)]
  have hle : (∫⁻ r : ℝ, ENNReal.ofReal (σ r) *
      ∫⁻ θ in Ico (0 : ℝ) P2, B.indicator 1 (cylMk (r, θ))) ≤
      ENNReal.ofReal P2 * ∫⁻ r in Icc (x.1 - 1) (x.1 + 1), ENNReal.ofReal (σ r) := by
    rw [← lintegral_const_mul _ hσ_smooth.continuous.measurable.ennreal_ofReal,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun r => ?_
    by_cases hr : r ∈ Icc (x.1 - 1) (x.1 + 1)
    · rw [indicator_of_mem hr]
      have h1 : ∀ θ, B.indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 1 :=
        fun θ => indicator_of_mem (mk_mem_prod hr (mem_univ _)) _
      simp_rw [h1]; simp [Real.volume_Ico, mul_comm]
    · rw [indicator_of_notMem hr]
      have h0 : ∀ θ, B.indicator (1 : Cyl → ENNReal) (cylMk (r, θ)) = 0 :=
        fun θ => indicator_of_notMem (fun h => hr h.1) _
      simp_rw [h0]; simp
  refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hσ_smooth.continuous.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
    (Eventually.of_forall fun r => (hσ_pos r).le)]
  exact ENNReal.ofReal_lt_top

lemma memLp2_cyl_of_smooth_compact {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_pos : ∀ r, 0 < σ r) {f : Cyl → ℝ} (hf : IsSmoothCompactCylFun f) :
    MemLp f 2 (warpedMeasure σ) := by
  have hfc := smoothCylFun_continuous hf.1
  have hsq : Integrable (fun x => f x ^ 2) (warpedMeasure σ) := by
    simpa only [sq] using
      (cyl_integrable_of_smooth_compact hσ_smooth hσ_pos (hfc.mul hfc) hf.2.mul_right :
        Integrable (fun x => f x * f x) (warpedMeasure σ))
  exact (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).2 hsq

lemma exists_compact_lp2_approx_cyl {μ : Measure Cyl} [IsLocallyFiniteMeasure μ]
    (u : Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Cyl → ℝ, HasCompactSupport g ∧
      eLpNorm ((u : Cyl → ℝ) - g) 2 μ ≤ ENNReal.ofReal (ε / 3) ∧
      Continuous g ∧ MemLp g 2 μ :=
  (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.2 (by positivity)).ne'

lemma dense_smooth_compact_lp2_cyl {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_pos : ∀ r, 0 < σ r) (u : Lp ℝ 2 (warpedMeasure σ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Cyl → ℝ) (ha : IsSmoothCompactCylFun a),
      ‖u - (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ha).toLp a‖ < ε := by
  have hlf : IsLocallyFiniteMeasure (warpedMeasure σ) :=
    warpedMeasure_locallyFinite hσ_smooth hσ_pos
  have hstep1 : ∃ g : Cyl → ℝ, HasCompactSupport g ∧
      eLpNorm ((u : Cyl → ℝ) - g) 2 (warpedMeasure σ) ≤ ENNReal.ofReal (ε / 3) ∧
      Continuous g ∧ MemLp g 2 (warpedMeasure σ) :=
    @exists_compact_lp2_approx_cyl (warpedMeasure σ) hlf u ε hε
  obtain ⟨g, hgc, hdist1, hg_cont, hg_mem⟩ := hstep1
  obtain ⟨R, hR, hgsub⟩ := cyl_compact_r_bound hgc
  let B : Set Cyl := Icc (-(R + 1)) (R + 1) ×ˢ (univ : Set (AddCircle P2))
  have hBm : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  have hBfin : warpedMeasure σ B < ⊤ := by
    have h1 : Integrable (fun x : Cyl => (1 : ℝ)) ((warpedMeasure σ).restrict B) := by
      have : ∀ {μ : Measure Cyl} [IsLocallyFiniteMeasure μ], IsCompact B → μ B < ⊤ :=
        fun hK => hK.measure_lt_top
      exact integrableOn_const (@this (warpedMeasure σ) hlf (isCompact_Icc.prod isCompact_univ)).ne
    exact lt_top_iff_ne_top.2 fun htop => by
      have := h1.2; rw [hasFiniteIntegral_iff_enorm] at this
      simp [htop] at this
  let Mvol : ℝ := Real.sqrt ((warpedMeasure σ B).toReal) + 1
  have hMvol : 0 < Mvol := by positivity
  let η : ℝ := (ε / 3) / Mvol
  have hη : 0 < η := div_pos (by positivity) hMvol
  let G : ℝ × ℝ → ℝ := g ∘ cylMk
  have hG_cont : Continuous G := hg_cont.comp continuous_cylMk
  have hG_per : ∀ r θ : ℝ, G (r, θ + P2) = G (r, θ) := fun r θ => by
    dsimp only [G, Function.comp_apply, cylMk]
    congr 2
    exact ((addCircle_eq_iff_int_mul θ (θ + P2)).2 ⟨1, by simp⟩).symm
  have hG_out : ∀ r θ : ℝ, R ≤ |r| → G (r, θ) = 0 := fun r θ hr =>
    Function.notMem_support.1 fun hs => by
      have hm := hgsub _ (subset_tsupport g hs)
      exact (abs_lt.2 hm).not_ge hr
  -- Uniform continuity of G on compact box [-R-2, R+2] × [-1, P2 + 1]
  have huc : UniformContinuousOn G (Icc (-(R + 2)) (R + 2) ×ˢ Icc (-1 : ℝ) (P2 + 1)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont.continuousOn
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hδ₀)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hG_diff : ∀ p q : ℝ × ℝ, ‖q‖ < δ → |G (p - q) - G p| ≤ η := fun p q hq => by
    have hq1 : |q.1| < δ := (le_max_left |q.1| |q.2|).trans_lt hq
    have hq2 : |q.2| < δ := (le_max_right |q.1| |q.2|).trans_lt hq
    by_cases hpr : |p.1| ≤ R + 1
    · let k : ℤ := Int.floor (p.2 / P2)
      have hP := P2_pos
      have hk1 : (k : ℝ) * P2 ≤ p.2 := (le_div_iff₀ hP).1 (Int.floor_le (p.2 / P2))
      have hk2 : p.2 < ((k : ℝ) + 1) * P2 := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (p.2 / P2))
      let θ' : ℝ := p.2 - (k : ℝ) * P2
      have hperz : ∀ r t : ℝ, G (r, t - (k : ℝ) * P2) = G (r, t) := fun r t => by
        dsimp only [G, Function.comp_apply, cylMk]; congr 2
        exact (addCircle_eq_iff_int_mul (t - (k : ℝ) * P2) t).2 ⟨k, by ring⟩
      have hp' : (p.1, θ') ∈ Icc (-(R + 2)) (R + 2) ×ˢ Icc (-1 : ℝ) (P2 + 1) := by
        have := abs_le.1 hpr
        exact ⟨⟨by linarith, by linarith⟩, ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩⟩
      have hpq' : (p.1 - q.1, θ' - q.2) ∈ Icc (-(R + 2)) (R + 2) ×ˢ Icc (-1 : ℝ) (P2 + 1) := by
        have := abs_le.1 hpr; have := abs_lt.1 hq1; have := abs_lt.1 hq2
        exact ⟨⟨by linarith, by linarith⟩,
          ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩⟩
      have hd : dist (p.1 - q.1, θ' - q.2) (p.1, θ') < δ₀ := by
        rw [Prod.dist_eq]
        simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact (max_lt hq1 hq2).trans_le ((min_le_right _ _).trans (by linarith))
      have hlt := hδ₀_spec _ hpq' _ hp' hd
      rw [Real.dist_eq] at hlt
      have he1 : G (p.1 - q.1, θ' - q.2) = G (p - q) := by
        dsimp only [θ']; rw [show p.2 - (k : ℝ) * P2 - q.2 = (p.2 - q.2) - (k : ℝ) * P2 by ring,
          hperz]; rfl
      have he2 : G (p.1, θ') = G p := hperz p.1 p.2
      rw [← he1, ← he2]; exact hlt.le
    · push Not at hpr
      have := abs_lt.1 hq1
      have hpq_r : R ≤ |p.1 - q.1| := by
        rcases le_or_gt 0 p.1 with hp0 | hp0
        · rw [abs_of_nonneg hp0] at hpr
          exact (by linarith : R ≤ p.1 - q.1).trans (le_abs_self _)
        · rw [abs_of_neg hp0] at hpr
          exact (by linarith : R ≤ -(p.1 - q.1)).trans (neg_le_abs _)
      rw [show p - q = (p.1 - q.1, p.2 - q.2) from rfl, show p = (p.1, p.2) from rfl,
        hG_out _ _ hpq_r, hG_out _ _ (by linarith), sub_self, abs_zero]
      exact hη.le
  let K : ContDiffBump (0 : ℝ × ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let kfn : ℝ × ℝ → ℝ := K.normed volume
  let A : ℝ × ℝ → ℝ :=
    MeasureTheory.convolution kfn G (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hA_smooth : ContDiff ℝ ∞ A :=
    K.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (K.contDiff_normed (n := ⊤)) hG_cont.locallyIntegrable
  have hA_eq : ∀ p : ℝ × ℝ, A p = ∫ q : ℝ × ℝ, kfn q * G (p - q) := fun _ => rfl
  have hA_per : ∀ (r θ : ℝ) (m : ℤ), A (r, θ + (m : ℝ) * P2) = A (r, θ) := fun r θ m => by
    simp only [hA_eq]
    congr 1; ext q; congr 1
    dsimp only [G, Function.comp_apply, cylMk]; congr 2
    exact ((addCircle_eq_iff_int_mul (θ - q.2) (θ + (m : ℝ) * P2 - q.2)).2
      ⟨m, by ring⟩).symm
  let a : Cyl → ℝ := fun x => A (x.1, (AddCircle.equivIco P2 0 x.2).1)
  have ha_mk : ∀ p : ℝ × ℝ, a (cylMk p) = A p := fun ⟨r, θ⟩ => by
    dsimp only [a, cylMk]
    have hcoe : (((AddCircle.equivIco P2 0 (θ : AddCircle P2)).1 : ℝ) : AddCircle P2) =
        (θ : AddCircle P2) := (AddCircle.equivIco P2 0).symm_apply_apply _
    obtain ⟨m, hm⟩ := (addCircle_eq_iff_int_mul θ _).1 hcoe.symm
    rw [hm, hA_per]
  have ha_smooth : IsSmoothCylFun a := by
    have heq : a ∘ cylEuc = fun u : Euc 2 => A (u 0, u 1) := funext fun u => ha_mk (u 0, u 1)
    rw [IsSmoothCylFun, heq]
    exact hA_smooth.comp ((contDiff_euc2_coord 0).prodMk (contDiff_euc2_coord 1))
  have hk_supp : ∀ q : ℝ × ℝ, kfn q ≠ 0 → ‖q‖ < δ := fun q hq => by
    have hm : q ∈ Function.support kfn := hq
    rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at hm
    exact hm
  have ha_out : ∀ x : Cyl, x ∉ B → a x = 0 := fun ⟨r, z⟩ hx => by
    have hr : R + 1 < |r| := by
      by_contra hle; push Not at hle; rw [abs_le] at hle; exact hx ⟨hle, trivial⟩
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective z
    change a (cylMk (r, θ)) = 0
    rw [ha_mk, hA_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hq : kfn q = 0
    · rw [hq, zero_mul]
    · have hqn : |q.1| < 1 := ((le_max_left |q.1| |q.2|).trans_lt (hk_supp q hq)).trans hδ_lt1
      have := abs_lt.1 hqn
      have hrg : R ≤ |r - q.1| := by
        rcases le_or_gt 0 r with hr0 | hr0
        · rw [abs_of_nonneg hr0] at hr; exact (by linarith : R ≤ r - q.1).trans (le_abs_self _)
        · rw [abs_of_neg hr0] at hr; exact (by linarith : R ≤ -(r - q.1)).trans (neg_le_abs _)
      rw [show (r, θ) - q = (r - q.1, θ - q.2) from rfl, hG_out _ _ hrg, mul_zero]
  have ha_comp : HasCompactSupport a :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_univ)
      fun x hx => by by_contra hnx; exact hx (ha_out x hnx)
  have ha_sc : IsSmoothCompactCylFun a := ⟨ha_smooth, ha_comp⟩
  have hk_int : Integrable kfn volume :=
    (K.contDiff_normed (n := (1 : ℕ))).continuous.integrable_of_hasCompactSupport
      K.hasCompactSupport_normed
  have hag_pt : ∀ x : Cyl, |a x - g x| ≤ η := fun ⟨r, z⟩ => by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective z
    change |a (cylMk (r, θ)) - G (r, θ)| ≤ η
    rw [ha_mk, hA_eq]
    have h1 : G (r, θ) = ∫ q : ℝ × ℝ, kfn q * G (r, θ) := by
      rw [integral_mul_const, K.integral_normed, one_mul]
    have hi1 : Integrable (fun q : ℝ × ℝ => kfn q * G ((r, θ) - q)) volume := by
      refine Continuous.integrable_of_hasCompactSupport
        ((K.contDiff_normed (n := (1 : ℕ))).continuous.mul
          (hG_cont.comp (continuous_const.sub continuous_id)))
        K.hasCompactSupport_normed.mul_right
    have hi2 : Integrable (fun q : ℝ × ℝ => kfn q * G (r, θ)) volume :=
      hk_int.mul_const _
    conv_lhs => rw [h1]
    rw [← integral_sub hi1 hi2]
    calc |∫ q : ℝ × ℝ, (kfn q * G ((r, θ) - q) - kfn q * G (r, θ))|
        ≤ ∫ q : ℝ × ℝ, ‖kfn q * G ((r, θ) - q) - kfn q * G (r, θ)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × ℝ, kfn q * η := by
          refine integral_mono (hi1.sub hi2).norm (hk_int.mul_const η) fun q => ?_
          dsimp only
          rw [← mul_sub, norm_mul, show ‖kfn q‖ = kfn q from Real.norm_of_nonneg (K.nonneg_normed q)]
          by_cases hq : kfn q = 0
          · rw [hq, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hG_diff (r, θ) q (hk_supp q hq)) (K.nonneg_normed q)
      _ = η := by rw [integral_mul_const, K.integral_normed, one_mul]
  have hag_B : ∀ x : Cyl, x ∉ B → g x - a x = 0 := fun x hx => by
    have hg0 : g x = 0 := Function.notMem_support.1 fun hs => by
      have hm := hgsub x (subset_tsupport g hs)
      exact hx ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, trivial⟩
    rw [hg0, ha_out x hx, sub_self]
  let ha_mem := memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ha_sc
  have hnorm2 : ‖hg_mem.toLp g - ha_mem.toLp a‖ ≤ ε / 3 := by
    have hsq_eq : ‖hg_mem.toLp g - ha_mem.toLp a‖ ^ 2 =
        ∫ x, (g x - a x) ^ 2 ∂warpedMeasure σ := by
      have hsub_ae : ((hg_mem.toLp g - ha_mem.toLp a : Lp ℝ 2 (warpedMeasure σ)) : Cyl → ℝ)
          =ᵐ[warpedMeasure σ] fun x => g x - a x := by
        filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) (ha_mem.toLp a),
          hg_mem.coeFn_toLp, ha_mem.coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with x hx
      rw [Real.inner_apply, hx, sq]
    have hint_sq : Integrable (fun x => (g x - a x) ^ 2) (warpedMeasure σ) :=
      (hg_mem.sub ha_mem).integrable_sq
    have hsq_le : (∫ x, (g x - a x) ^ 2 ∂warpedMeasure σ) ≤
        η ^ 2 * (warpedMeasure σ B).toReal := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hag_B x hx]; norm_num]
      calc (∫ x in B, (g x - a x) ^ 2 ∂warpedMeasure σ)
          ≤ ∫ _ in B, η ^ 2 ∂warpedMeasure σ :=
            setIntegral_mono_on hint_sq.integrableOn (integrableOn_const hBfin.ne) hBm
              fun x _ => by
                have h := hag_pt x; rw [abs_sub_comm] at h
                exact sq_le_sq.2 (by rwa [abs_of_nonneg hη.le])
        _ = η ^ 2 * (warpedMeasure σ B).toReal := by simp [Measure.real, mul_comm]
    have hn : ‖hg_mem.toLp g - ha_mem.toLp a‖ ≤ η * Real.sqrt ((warpedMeasure σ B).toReal) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le])
    have hltM : Real.sqrt ((warpedMeasure σ B).toReal) ≤ Mvol := by dsimp only [Mvol]; linarith
    calc ‖hg_mem.toLp g - ha_mem.toLp a‖
        ≤ η * Mvol := hn.trans (mul_le_mul_of_nonneg_left hltM hη.le)
      _ = ε / 3 := div_mul_cancel₀ _ hMvol.ne'
  have hnorm1 : ‖u - hg_mem.toLp g‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have hae : ((u - hg_mem.toLp g : Lp ℝ 2 (warpedMeasure σ)) : Cyl → ℝ) =ᵐ[warpedMeasure σ]
        (u : Cyl → ℝ) - g := by
      filter_upwards [Lp.coeFn_sub u (hg_mem.toLp g), hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist1).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨a, ha_sc, ?_⟩
  have htri := norm_add_le (u - hg_mem.toLp g) (hg_mem.toLp g - ha_mem.toLp a)
  rw [sub_add_sub_cancel] at htri
  linarith

-- Hilbert space H1, isometry ι1, closed form D1, and heat semigroup on 1-forms

abbrev CylL2 (σ : ℝ → ℝ) : Type := Lp ℝ 2 (warpedMeasure σ)
abbrev CylH1 (σ : ℝ → ℝ) : Type := WithLp 2 (CylL2 σ × CylL2 σ)

lemma isL2Form_one_components {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {η : DiffForm 2 1 Cyl}
    (hη : IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η) :
    MemLp (comp1r σ η) 2 (warpedMeasure σ) ∧ MemLp (comp1t σ η) 2 (warpedMeasure σ) := by
  have hmr : AEStronglyMeasurable (comp1r σ η) (warpedMeasure σ) :=
    hη.1 (fun _ x => stdFrame σ x 0) fun _ => stdFrame_isSmooth hσ_smooth hσ_pos 0
  have hmt : AEStronglyMeasurable (comp1t σ η) (warpedMeasure σ) :=
    hη.1 (fun _ x => stdFrame σ x 1) fun _ => stdFrame_isSmooth hσ_smooth hσ_pos 1
  have htot : Integrable (fun x => comp1r σ η x ^ 2 + comp1t σ η x ^ 2) (warpedMeasure σ) :=
    hη.2.congr (Eventually.of_forall fun x => by
      dsimp only; rw [formInner_one_eq hσ_smooth hσ_pos x]; dsimp only [comp1r, comp1t]; ring)
  refine ⟨(memLp_two_iff_integrable_sq hmr).2 ?_, (memLp_two_iff_integrable_sq hmt).2 ?_⟩
  · exact htot.mono' (hmr.pow 2) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (comp1t σ η x)])
  · exact htot.mono' (hmt.pow 2) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (comp1r σ η x)])

lemma isL2Form_mk1_of_memLp {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {a b : Cyl → ℝ} (ha : MemLp a 2 (warpedMeasure σ)) (hb : MemLp b 2 (warpedMeasure σ)) :
    IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) (mk1Form σ a b) := by
  refine ⟨fun V hV => ?_, ?_⟩
  · have hVc : Continuous (fun x : Cyl => (V 0 x : Euc 2)) :=
      ((contMDiff_cyl_iff (fun x : Cyl => (V 0 x : Euc 2))).2
        ((isSmoothVectorField_cyl_iff (V 0)).1 (hV 0))).continuous
    have hc0 : Continuous (fun x : Cyl => eCoord 0 (V 0 x)) :=
      (contDiff_euc2_coord 0).continuous.comp hVc
    have hc1 : Continuous (fun x : Cyl => eCoord 1 (V 0 x)) :=
      (contDiff_euc2_coord 1).continuous.comp hVc
    have hσc : Continuous (fun x : Cyl => σ x.1) := hσ_smooth.continuous.comp continuous_fst
    exact (ha.1.mul hc0.aestronglyMeasurable).add
      ((hσc.aestronglyMeasurable.mul hb.1).mul hc1.aestronglyMeasurable)
  · refine (ha.integrable_sq.add hb.integrable_sq).congr (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [formInner_one_eq hσ_smooth hσ_pos x]
    change _ = comp1r σ (mk1Form σ a b) x * comp1r σ (mk1Form σ a b) x +
      comp1t σ (mk1Form σ a b) x * comp1t σ (mk1Form σ a b) x
    rw [comp1r_mk1Form, comp1t_mk1Form hσ_pos]; ring

lemma isL2Form_of_smooth_compact {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_pos : ∀ r, 0 < σ r) {η : DiffForm 2 1 Cyl} (hη : IsSmoothCompactForm η) :
    IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η := by
  refine ⟨fun V hV => (hη.1 V hV).continuous.aestronglyMeasurable, ?_⟩
  obtain ⟨ha, hb⟩ := isSmoothForm_comp1 hσ_smooth hσ_pos hη.1
  have hac : HasCompactSupport (comp1r σ η) :=
    HasCompactSupport.of_support_subset_isCompact hη.2 fun x hx =>
      subset_closure fun h0 => hx (by simp [comp1r, h0])
  have hbc : HasCompactSupport (comp1t σ η) :=
    HasCompactSupport.of_support_subset_isCompact hη.2 fun x hx =>
      subset_closure fun h0 => hx (by simp [comp1t, h0])
  exact ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ⟨ha, hac⟩).integrable_sq.add
    (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ⟨hb, hbc⟩).integrable_sq).congr
    (Eventually.of_forall fun x => by
      dsimp only [Pi.add_apply]; rw [formInner_one_eq hσ_smooth hσ_pos x]; unfold comp1r comp1t; ring)

def cylIota {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (u : {η : DiffForm 2 1 Cyl //
      IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η}) : CylH1 σ :=
  WithLp.toLp 2
    ((isL2Form_one_components hσ_smooth hσ_pos u.2).1.toLp (comp1r σ u.1),
     (isL2Form_one_components hσ_smooth hσ_pos u.2).2.toLp (comp1t σ u.1))

lemma cylIota_surjective {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r) :
    Function.Surjective (cylIota hσ_smooth hσ_pos) := fun z => by
  have h := isL2Form_mk1_of_memLp hσ_smooth hσ_pos (Lp.memLp z.ofLp.1) (Lp.memLp z.ofLp.2)
  refine ⟨⟨mk1Form σ z.ofLp.1 z.ofLp.2, h⟩, ?_⟩
  apply (WithLp.equiv 2 (CylL2 σ × CylL2 σ)).injective
  ext1
  · rw [Lp.ext_iff]
    refine ((isL2Form_one_components hσ_smooth hσ_pos h).1.coeFn_toLp).trans
      (Eventually.of_forall fun x => comp1r_mk1Form σ _ _ x)
  · rw [Lp.ext_iff]
    refine ((isL2Form_one_components hσ_smooth hσ_pos h).2.coeFn_toLp).trans
      (Eventually.of_forall fun x => comp1t_mk1Form hσ_pos _ _ x)

lemma cylIota_add {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (u v : {η : DiffForm 2 1 Cyl //
      IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η})
    (h : IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) (u.1 + v.1)) :
    cylIota hσ_smooth hσ_pos ⟨u.1 + v.1, h⟩ =
      cylIota hσ_smooth hσ_pos u + cylIota hσ_smooth hσ_pos v := by
  apply (WithLp.equiv 2 (CylL2 σ × CylL2 σ)).injective
  ext1
  · rw [Lp.ext_iff]
    filter_upwards [(isL2Form_one_components hσ_smooth hσ_pos h).1.coeFn_toLp,
      Lp.coeFn_add (cylIota hσ_smooth hσ_pos u).ofLp.1 (cylIota hσ_smooth hσ_pos v).ofLp.1,
      (isL2Form_one_components hσ_smooth hσ_pos u.2).1.coeFn_toLp,
      (isL2Form_one_components hσ_smooth hσ_pos v.2).1.coeFn_toLp] with x h1 h2 h3 h4
    exact h1.trans ((h2.trans (by dsimp only [Pi.add_apply, cylIota]; rw [h3, h4]; rfl)).symm)
  · rw [Lp.ext_iff]
    filter_upwards [(isL2Form_one_components hσ_smooth hσ_pos h).2.coeFn_toLp,
      Lp.coeFn_add (cylIota hσ_smooth hσ_pos u).ofLp.2 (cylIota hσ_smooth hσ_pos v).ofLp.2,
      (isL2Form_one_components hσ_smooth hσ_pos u.2).2.coeFn_toLp,
      (isL2Form_one_components hσ_smooth hσ_pos v.2).2.coeFn_toLp] with x h1 h2 h3 h4
    exact h1.trans ((h2.trans (by dsimp only [Pi.add_apply, cylIota]; rw [h3, h4]; rfl)).symm)

lemma cylIota_smul {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (c : ℝ) (u : {η : DiffForm 2 1 Cyl //
      IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η})
    (h : IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) (c • u.1)) :
    cylIota hσ_smooth hσ_pos ⟨c • u.1, h⟩ = c • cylIota hσ_smooth hσ_pos u := by
  apply (WithLp.equiv 2 (CylL2 σ × CylL2 σ)).injective
  ext1
  · rw [Lp.ext_iff]
    filter_upwards [(isL2Form_one_components hσ_smooth hσ_pos h).1.coeFn_toLp,
      Lp.coeFn_smul c (cylIota hσ_smooth hσ_pos u).ofLp.1,
      (isL2Form_one_components hσ_smooth hσ_pos u.2).1.coeFn_toLp] with x h1 h2 h3
    exact h1.trans ((h2.trans (by dsimp only [Pi.smul_apply, cylIota]; rw [h3]; rfl)).symm)
  · rw [Lp.ext_iff]
    filter_upwards [(isL2Form_one_components hσ_smooth hσ_pos h).2.coeFn_toLp,
      Lp.coeFn_smul c (cylIota hσ_smooth hσ_pos u).ofLp.2,
      (isL2Form_one_components hσ_smooth hσ_pos u.2).2.coeFn_toLp] with x h1 h2 h3
    exact h1.trans ((h2.trans (by dsimp only [Pi.smul_apply, cylIota]; rw [h3]; rfl)).symm)

lemma cylIota_inner {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    (u v : {η : DiffForm 2 1 Cyl //
      IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) η}) :
    inner ℝ (cylIota hσ_smooth hσ_pos u) (cylIota hσ_smooth hσ_pos v) =
      ∫ x, formInner (warpedMetric σ hσ_smooth hσ_pos) x (u.1 x) (v.1 x) ∂warpedMeasure σ := by
  have hu := isL2Form_one_components hσ_smooth hσ_pos u.2
  have hv := isL2Form_one_components hσ_smooth hσ_pos v.2
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
  have h1 : (∫ x, inner ℝ ((cylIota hσ_smooth hσ_pos u).ofLp.1 x)
      ((cylIota hσ_smooth hσ_pos v).ofLp.1 x) ∂warpedMeasure σ) =
      ∫ x, comp1r σ u.1 x * comp1r σ v.1 x ∂warpedMeasure σ := by
    refine integral_congr_ae ?_
    filter_upwards [hu.1.coeFn_toLp, hv.1.coeFn_toLp] with x hx1 hx2
    change (hv.1.toLp _ x) * (hu.1.toLp _ x) = _
    rw [hx1, hx2, mul_comm]
  have h2 : (∫ x, inner ℝ ((cylIota hσ_smooth hσ_pos u).ofLp.2 x)
      ((cylIota hσ_smooth hσ_pos v).ofLp.2 x) ∂warpedMeasure σ) =
      ∫ x, comp1t σ u.1 x * comp1t σ v.1 x ∂warpedMeasure σ := by
    refine integral_congr_ae ?_
    filter_upwards [hu.2.coeFn_toLp, hv.2.coeFn_toLp] with x hx1 hx2
    change (hv.2.toLp _ x) * (hu.2.toLp _ x) = _
    rw [hx1, hx2, mul_comm]
  have hi1 : Integrable (fun x => comp1r σ u.1 x * comp1r σ v.1 x) (warpedMeasure σ) := hu.1.integrable_mul hv.1
  have hi2 : Integrable (fun x => comp1t σ u.1 x * comp1t σ v.1 x) (warpedMeasure σ) := hu.2.integrable_mul hv.2
  rw [h1, h2, ← integral_add hi1 hi2]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (formInner_one_eq hσ_smooth hσ_pos x (u.1 x) (v.1 x)).symm)

-- Closed form domain d1Graph using exact L^2 inner products (1-line linearity & closedness!)

def rotVec {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ) : CylH1 σ :=
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hc1 : IsSmoothCompactCylFun (fun x => (σ x.1)⁻¹ * dTheta ψ x) :=
    ⟨hσi.mul (dTheta_smooth hψ.1),
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_left⟩
  have hc2 : IsSmoothCompactCylFun (fun x => -dR ψ x) :=
    ⟨(dR_smooth hψ.1).neg,
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dR_subset ψ))).neg⟩
  WithLp.toLp 2
    ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc1).toLp _,
     (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc2).toLp _)

def gradVec {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ) : CylH1 σ :=
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hc1 : IsSmoothCompactCylFun (dR ψ) :=
    ⟨dR_smooth hψ.1, HasCompactSupport.of_support_subset_isCompact hψ.2
      ((subset_tsupport _).trans (tsupport_dR_subset ψ))⟩
  have hc2 : IsSmoothCompactCylFun (fun x => (σ x.1)⁻¹ * dTheta ψ x) :=
    ⟨hσi.mul (dTheta_smooth hψ.1),
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_left⟩
  WithLp.toLp 2
    ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc1).toLp _,
     (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc2).toLp _)

def d1Graph {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r) :
    Submodule ℝ (WithLp 2 (CylH1 σ × CylH1 σ)) where
  carrier := {z | ∀ (ψ : Cyl → ℝ) (hψ : IsSmoothCompactCylFun ψ),
    inner ℝ z.ofLp.1 (rotVec hσ_smooth hσ_pos hψ) =
      inner ℝ z.ofLp.2.ofLp.1 ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).toLp ψ) ∧
    inner ℝ z.ofLp.1 (gradVec hσ_smooth hσ_pos hψ) =
      inner ℝ z.ofLp.2.ofLp.2 ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).toLp ψ)}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {a b} ha hb ψ hψ => by
    refine ⟨?_, ?_⟩
    · change inner ℝ (a.ofLp.1 + b.ofLp.1) _ = inner ℝ (a.ofLp.2.ofLp.1 + b.ofLp.2.ofLp.1) _
      rw [inner_add_left, inner_add_left, (ha ψ hψ).1, (hb ψ hψ).1]
    · change inner ℝ (a.ofLp.1 + b.ofLp.1) _ = inner ℝ (a.ofLp.2.ofLp.2 + b.ofLp.2.ofLp.2) _
      rw [inner_add_left, inner_add_left, (ha ψ hψ).2, (hb ψ hψ).2]
  smul_mem' := fun c {a} ha ψ hψ => by
    refine ⟨?_, ?_⟩
    · change inner ℝ (c • a.ofLp.1) _ = inner ℝ (c • a.ofLp.2.ofLp.1) _
      rw [inner_smul_left, inner_smul_left, (ha ψ hψ).1]
    · change inner ℝ (c • a.ofLp.1) _ = inner ℝ (c • a.ofLp.2.ofLp.2) _
      rw [inner_smul_left, inner_smul_left, (ha ψ hψ).2]

lemma d1Graph_isClosed {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r) :
    IsClosed (d1Graph hσ_smooth hσ_pos : Set (WithLp 2 (CylH1 σ × CylH1 σ))) := by
  have heq : (d1Graph hσ_smooth hσ_pos : Set (WithLp 2 (CylH1 σ × CylH1 σ))) =
      ⋂ (ψ : Cyl → ℝ) (hψ : IsSmoothCompactCylFun ψ),
        {z : WithLp 2 (CylH1 σ × CylH1 σ) |
          inner ℝ z.ofLp.1 (rotVec hσ_smooth hσ_pos hψ) =
            inner ℝ z.ofLp.2.ofLp.1 ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).toLp ψ)} ∩
        {z : WithLp 2 (CylH1 σ × CylH1 σ) |
          inner ℝ z.ofLp.1 (gradVec hσ_smooth hσ_pos hψ) =
            inner ℝ z.ofLp.2.ofLp.2 ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).toLp ψ)} := by
    ext z; simp [d1Graph]
  rw [heq]
  have hc1 : Continuous (fun z : WithLp 2 (CylH1 σ × CylH1 σ) => z.ofLp.1) :=
    (WithLp.prod_continuous_ofLp 2 (CylH1 σ) (CylH1 σ)).fst
  have hc21 : Continuous (fun z : WithLp 2 (CylH1 σ × CylH1 σ) => z.ofLp.2.ofLp.1) :=
    ((WithLp.prod_continuous_ofLp 2 (CylL2 σ) (CylL2 σ)).comp
      (WithLp.prod_continuous_ofLp 2 (CylH1 σ) (CylH1 σ)).snd).fst
  have hc22 : Continuous (fun z : WithLp 2 (CylH1 σ × CylH1 σ) => z.ofLp.2.ofLp.2) :=
    ((WithLp.prod_continuous_ofLp 2 (CylL2 σ) (CylL2 σ)).comp
      (WithLp.prod_continuous_ofLp 2 (CylH1 σ) (CylH1 σ)).snd).snd
  refine isClosed_iInter fun ψ => isClosed_iInter fun hψ => IsClosed.inter ?_ ?_
  · exact isClosed_eq (hc1.inner continuous_const) (hc21.inner continuous_const)
  · exact isClosed_eq (hc1.inner continuous_const) (hc22.inner continuous_const)

lemma rotVec_eq_iota {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ)
    (hL : IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) (rotForm σ ψ)) :
    rotVec hσ_smooth hσ_pos hψ = cylIota hσ_smooth hσ_pos ⟨rotForm σ ψ, hL⟩ := by
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hc1 : IsSmoothCompactCylFun (fun x => (σ x.1)⁻¹ * dTheta ψ x) :=
    ⟨hσi.mul (dTheta_smooth hψ.1),
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_left⟩
  have hc2 : IsSmoothCompactCylFun (fun x => -dR ψ x) :=
    ⟨(dR_smooth hψ.1).neg,
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dR_subset ψ))).neg⟩
  apply (WithLp.equiv 2 (CylL2 σ × CylL2 σ)).injective
  ext1 <;> rw [Lp.ext_iff]
  · dsimp only [rotVec, cylIota]
    filter_upwards [(memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc1).coeFn_toLp,
      (isL2Form_one_components hσ_smooth hσ_pos hL).1.coeFn_toLp] with x h1 h2
    exact h1.trans ((h2.trans (comp1r_mk1Form σ _ _ x)).symm)
  · dsimp only [rotVec, cylIota]
    filter_upwards [(memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc2).coeFn_toLp,
      (isL2Form_one_components hσ_smooth hσ_pos hL).2.coeFn_toLp] with x h1 h2
    exact h1.trans ((h2.trans (comp1t_mk1Form hσ_pos _ _ x)).symm)

lemma gradVec_eq_iota {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ)
    (hL : IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) (gradForm σ ψ)) :
    gradVec hσ_smooth hσ_pos hψ = cylIota hσ_smooth hσ_pos ⟨gradForm σ ψ, hL⟩ := by
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hc1 : IsSmoothCompactCylFun (dR ψ) :=
    ⟨dR_smooth hψ.1, HasCompactSupport.of_support_subset_isCompact hψ.2
      ((subset_tsupport _).trans (tsupport_dR_subset ψ))⟩
  have hc2 : IsSmoothCompactCylFun (fun x => (σ x.1)⁻¹ * dTheta ψ x) :=
    ⟨hσi.mul (dTheta_smooth hψ.1),
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_left⟩
  apply (WithLp.equiv 2 (CylL2 σ × CylL2 σ)).injective
  ext1 <;> rw [Lp.ext_iff]
  · dsimp only [gradVec, cylIota]
    filter_upwards [(memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc1).coeFn_toLp,
      (isL2Form_one_components hσ_smooth hσ_pos hL).1.coeFn_toLp] with x h1 h2
    exact h1.trans ((h2.trans (comp1r_mk1Form σ _ _ x)).symm)
  · dsimp only [gradVec, cylIota]
    filter_upwards [(memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc2).coeFn_toLp,
      (isL2Form_one_components hσ_smooth hσ_pos hL).2.coeFn_toLp] with x h1 h2
    exact h1.trans ((h2.trans (comp1t_mk1Form hσ_pos _ _ x)).symm)

lemma rotVec_fst_ae {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ) :
    ((rotVec hσ_smooth hσ_pos hψ).ofLp.1 : Cyl → ℝ) =ᵐ[warpedMeasure σ]
      fun x => (σ x.1)⁻¹ * dTheta ψ x := by
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hc1 : IsSmoothCompactCylFun (fun x => (σ x.1)⁻¹ * dTheta ψ x) :=
    ⟨hσi.mul (dTheta_smooth hψ.1),
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_left⟩
  exact (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc1).coeFn_toLp

lemma gradVec_fst_ae {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ) :
    ((gradVec hσ_smooth hσ_pos hψ).ofLp.1 : Cyl → ℝ) =ᵐ[warpedMeasure σ] dR ψ :=
  (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos
    ⟨dR_smooth hψ.1, HasCompactSupport.of_support_subset_isCompact hψ.2
      ((subset_tsupport _).trans (tsupport_dR_subset ψ))⟩).coeFn_toLp

lemma gradVec_snd_ae {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r)
    {ψ : Cyl → ℝ} (hψ : IsSmoothCompactCylFun ψ) :
    ((gradVec hσ_smooth hσ_pos hψ).ofLp.2 : Cyl → ℝ) =ᵐ[warpedMeasure σ]
      fun x => (σ x.1)⁻¹ * dTheta ψ x := by
  have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
    (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
  have hc2 : IsSmoothCompactCylFun (fun x => (σ x.1)⁻¹ * dTheta ψ x) :=
    ⟨hσi.mul (dTheta_smooth hψ.1),
      (HasCompactSupport.of_support_subset_isCompact hψ.2
        ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_left⟩
  exact (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hc2).coeFn_toLp

def cylFormData {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r) :
    ClosedFormData (CylH1 σ) (CylH1 σ) where
  graph := d1Graph hσ_smooth hσ_pos
  isClosed := d1Graph_isClosed hσ_smooth hσ_pos
  core := {p : CylH1 σ × CylH1 σ |
    ∃ (φ Δφ : DiffForm 2 1 Cyl)
      (hφ : IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) φ)
      (hΔφ : IsL2Form (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) Δφ),
      IsSmoothCompactForm φ ∧
      IsHodgeLaplacian (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) φ Δφ ∧
      p = (cylIota hσ_smooth hσ_pos ⟨φ, hφ⟩, cylIota hσ_smooth hσ_pos ⟨Δφ, hΔφ⟩)}
  core_mem := by
    rintro _ ⟨φ, Δφ, hφ, hΔφ, hφc, ⟨dφ, δdφ, δφ, dδφ, hdφ, hδdφ, hδφ, hdδφ, rfl⟩, rfl⟩
    obtain ⟨ha, hb⟩ := isSmoothForm_comp1 hσ_smooth hσ_pos hφc.1
    have hac : HasCompactSupport (comp1r σ φ) :=
      HasCompactSupport.of_support_subset_isCompact hφc.2 fun x hx =>
        subset_closure fun h0 => hx (by simp [comp1r, h0])
    have hbc : HasCompactSupport (comp1t σ φ) :=
      HasCompactSupport.of_support_subset_isCompact hφc.2 fun x hx =>
        subset_closure fun h0 => hx (by simp [comp1t, h0])
    have hcurl_sc : IsSmoothCompactCylFun (comp2 σ dφ) := by
      refine ⟨isSmoothForm_comp2 hσ_smooth hσ_pos hdφ.1, ?_⟩
      have hσb_c : HasCompactSupport (fun y : Cyl => σ y.1 * comp1t σ φ y) := hbc.mul_left
      have hc1 : HasCompactSupport (dR (fun y => σ y.1 * comp1t σ φ y)) :=
        HasCompactSupport.of_support_subset_isCompact hσb_c
          ((subset_tsupport _).trans (tsupport_dR_subset _))
      have hc2 : HasCompactSupport (dTheta (comp1r σ φ)) :=
        HasCompactSupport.of_support_subset_isCompact hac
          ((subset_tsupport _).trans (tsupport_dTheta_subset _))
      have heq : comp2 σ dφ = curlScalar σ (comp1r σ φ) (comp1t σ φ) :=
        funext (isExtDeriv_one_comp2 hσ_smooth hσ_pos hφc.1 hdφ)
      rw [heq]; exact (hc1.sub hc2).mul_left
    have hdiv_eq : comp0 δφ = divScalar σ (comp1r σ φ) (comp1t σ φ) := by
      have hstd := isCodiff_mk1 hσ_smooth hσ_pos ha hb
      rw [mk1Form_eq_self hσ_pos φ] at hstd
      exact isCodiff_zero_unique hσ_smooth hσ_pos hδφ hstd
    have hdiv_sc : IsSmoothCompactCylFun (comp0 δφ) := by
      refine ⟨isSmoothForm_comp0 hδφ.1, ?_⟩
      have hc1 : HasCompactSupport (dR (fun y => σ y.1 * comp1r σ φ y)) :=
        HasCompactSupport.of_support_subset_isCompact hac.mul_left
          ((subset_tsupport _).trans (tsupport_dR_subset _))
      have hc2 : HasCompactSupport (dTheta (comp1t σ φ)) :=
        HasCompactSupport.of_support_subset_isCompact hbc
          ((subset_tsupport _).trans (tsupport_dTheta_subset _))
      rw [hdiv_eq]; exact (hc1.add hc2).mul_left
    let k1 := (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hcurl_sc).toLp (comp2 σ dφ)
    let k2 := (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hdiv_sc).toLp (comp0 δφ)
    have hδdφ_eq : δdφ = rotForm σ (comp2 σ dφ) := by
      have hstd := isCodiff_mk2 hσ_smooth hσ_pos hcurl_sc.1
      rw [mk2Form_eq_self hσ_pos dφ] at hstd
      exact isCodiff_one_unique hσ_smooth hσ_pos hδdφ hstd
    have hdδφ_eq : dδφ = gradForm σ (comp0 δφ) := by
      rw [← mk1Form_eq_self hσ_pos dδφ]
      have hc := fun x => isExtDeriv_zero_eq hσ_pos hδφ.1 hdδφ x
      have h1 : comp1r σ dδφ = dR (comp0 δφ) := funext fun x => (hc x).1
      have h2 : comp1t σ dδφ = fun x => (σ x.1)⁻¹ * dTheta (comp0 δφ) x := funext fun x => (hc x).2
      rw [h1, h2]; rfl
    have hrot_c : IsSmoothCompactForm (rotForm σ (comp2 σ dφ)) := by
      have hstd := isCodiff_mk2 hσ_smooth hσ_pos hcurl_sc.1
      have hc1 : HasCompactSupport (dTheta (comp2 σ dφ)) :=
        HasCompactSupport.of_support_subset_isCompact hcurl_sc.2
          ((subset_tsupport _).trans (tsupport_dTheta_subset _))
      have hc2 : HasCompactSupport (dR (comp2 σ dφ)) :=
        HasCompactSupport.of_support_subset_isCompact hcurl_sc.2
          ((subset_tsupport _).trans (tsupport_dR_subset _))
      refine ⟨hstd.1, isCompact_form_support (hc1.union hc2) fun x hx => ?_⟩
      by_contra hnx
      have h1 : dTheta (comp2 σ dφ) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inl (subset_tsupport _ h))
      have h2 : dR (comp2 σ dφ) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inr (subset_tsupport _ h))
      exact hx (AlternatingMap.ext fun v => by
        change ((σ x.1)⁻¹ * dTheta (comp2 σ dφ) x) * _ + σ x.1 * (-dR (comp2 σ dφ) x) * _ = 0
        simp [h1, h2])
    have hgrad_c : IsSmoothCompactForm (gradForm σ (comp0 δφ)) := by
      have hstd := isExtDeriv_mk0 hσ_smooth hσ_pos hdiv_sc.1
      have hc1 : HasCompactSupport (dR (comp0 δφ)) :=
        HasCompactSupport.of_support_subset_isCompact hdiv_sc.2
          ((subset_tsupport _).trans (tsupport_dR_subset _))
      have hc2 : HasCompactSupport (dTheta (comp0 δφ)) :=
        HasCompactSupport.of_support_subset_isCompact hdiv_sc.2
          ((subset_tsupport _).trans (tsupport_dTheta_subset _))
      refine ⟨hstd.1, isCompact_form_support (hc1.union hc2) fun x hx => ?_⟩
      by_contra hnx
      have h1 : dR (comp0 δφ) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inl (subset_tsupport _ h))
      have h2 : dTheta (comp0 δφ) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inr (subset_tsupport _ h))
      exact hx (AlternatingMap.ext fun v => by
        change dR (comp0 δφ) x * _ + σ x.1 * ((σ x.1)⁻¹ * dTheta (comp0 δφ) x) * _ = 0
        simp [h1, h2])
    refine ⟨WithLp.toLp 2 (k1, k2), ?_, ?_⟩
    · intro ψ hψ
      have hrot_psi : IsSmoothCompactForm (rotForm σ ψ) := by
        have hstd := isCodiff_mk2 hσ_smooth hσ_pos hψ.1
        have hc1 : HasCompactSupport (dTheta ψ) :=
          HasCompactSupport.of_support_subset_isCompact hψ.2
            ((subset_tsupport _).trans (tsupport_dTheta_subset _))
        have hc2 : HasCompactSupport (dR ψ) :=
          HasCompactSupport.of_support_subset_isCompact hψ.2
            ((subset_tsupport _).trans (tsupport_dR_subset _))
        refine ⟨hstd.1, isCompact_form_support (hc1.union hc2) fun x hx => ?_⟩
        by_contra hnx
        have h1 : dTheta ψ x = 0 :=
          Function.notMem_support.1 fun h => hnx (Or.inl (subset_tsupport _ h))
        have h2 : dR ψ x = 0 :=
          Function.notMem_support.1 fun h => hnx (Or.inr (subset_tsupport _ h))
        exact hx (AlternatingMap.ext fun v => by
          change ((σ x.1)⁻¹ * dTheta ψ x) * _ + σ x.1 * (-dR ψ x) * _ = 0
          simp [h1, h2])
      have hgrad_psi : IsSmoothCompactForm (gradForm σ ψ) := by
        have hstd := isExtDeriv_mk0 hσ_smooth hσ_pos hψ.1
        have hc1 : HasCompactSupport (dR ψ) :=
          HasCompactSupport.of_support_subset_isCompact hψ.2
            ((subset_tsupport _).trans (tsupport_dR_subset _))
        have hc2 : HasCompactSupport (dTheta ψ) :=
          HasCompactSupport.of_support_subset_isCompact hψ.2
            ((subset_tsupport _).trans (tsupport_dTheta_subset _))
        refine ⟨hstd.1, isCompact_form_support (hc1.union hc2) fun x hx => ?_⟩
        by_contra hnx
        have h1 : dR ψ x = 0 :=
          Function.notMem_support.1 fun h => hnx (Or.inl (subset_tsupport _ h))
        have h2 : dTheta ψ x = 0 :=
          Function.notMem_support.1 fun h => hnx (Or.inr (subset_tsupport _ h))
        exact hx (AlternatingMap.ext fun v => by
          change dR ψ x * _ + σ x.1 * ((σ x.1)⁻¹ * dTheta ψ x) * _ = 0
          simp [h1, h2])
      refine ⟨?_, ?_⟩
      · rw [rotVec_eq_iota hσ_smooth hσ_pos hψ (isL2Form_of_smooth_compact hσ_smooth hσ_pos hrot_psi),
          real_inner_comm, cylIota_inner]
        rw [ibp_rotForm hσ_smooth hσ_pos hψ hφc.1 hdφ]
        change _ = inner ℝ k1 ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).toLp ψ)
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hcurl_sc).coeFn_toLp,
          (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).coeFn_toLp] with x h1 h2
        rw [Real.inner_apply, h1, h2, mul_comm]
      · rw [gradVec_eq_iota hσ_smooth hσ_pos hψ (isL2Form_of_smooth_compact hσ_smooth hσ_pos hgrad_psi),
          real_inner_comm, cylIota_inner]
        have h0c : IsSmoothCompactForm (mk0Form ψ) :=
          ⟨isSmoothForm_mk0 hψ.1, isCompact_form_support hψ.2 fun x hx =>
            subset_tsupport ψ fun h0 => hx (AlternatingMap.ext fun _ => h0)⟩
        rw [hδφ.2 (mk0Form ψ) (gradForm σ ψ) h0c (isExtDeriv_mk0 hσ_smooth hσ_pos hψ.1)]
        change _ = inner ℝ k2 ((memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).toLp ψ)
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hdiv_sc).coeFn_toLp,
          (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hψ).coeFn_toLp] with x h1 h2
        rw [formInner_zero_eq hσ_smooth hσ_pos x, Real.inner_apply, h1, h2]
        change ψ x * comp0 δφ x = comp0 δφ x * ψ x; ring
    · intro z hz
      have h1 := (hz (comp2 σ dφ) hcurl_sc).1
      have h2 := (hz (comp0 δφ) hdiv_sc).2
      have hL1 := isL2Form_of_smooth_compact hσ_smooth hσ_pos (hδdφ_eq ▸ hrot_c)
      have hL2 := isL2Form_of_smooth_compact hσ_smooth hσ_pos (hdδφ_eq ▸ hgrad_c)
      rw [WithLp.prod_inner_apply]
      change inner ℝ k1 z.ofLp.2.ofLp.1 + inner ℝ k2 z.ofLp.2.ofLp.2 = _
      rw [real_inner_comm z.ofLp.2.ofLp.1 k1, ← h1, real_inner_comm z.ofLp.2.ofLp.2 k2, ← h2,
        rotVec_eq_iota hσ_smooth hσ_pos hcurl_sc (isL2Form_of_smooth_compact hσ_smooth hσ_pos hrot_c),
        gradVec_eq_iota hσ_smooth hσ_pos hdiv_sc (isL2Form_of_smooth_compact hσ_smooth hσ_pos hgrad_c),
        ← inner_add_right]
      have hadd := cylIota_add hσ_smooth hσ_pos ⟨δdφ, hL1⟩ ⟨dδφ, hL2⟩ hΔφ
      have he1 : cylIota hσ_smooth hσ_pos ⟨rotForm σ (comp2 σ dφ),
          isL2Form_of_smooth_compact hσ_smooth hσ_pos hrot_c⟩ =
          cylIota hσ_smooth hσ_pos ⟨δdφ, hL1⟩ := by subst hδdφ_eq; rfl
      have he2 : cylIota hσ_smooth hσ_pos ⟨gradForm σ (comp0 δφ),
          isL2Form_of_smooth_compact hσ_smooth hσ_pos hgrad_c⟩ =
          cylIota hσ_smooth hσ_pos ⟨dδφ, hL2⟩ := by subst hdδφ_eq; rfl
      rw [he1, he2, ← hadd, real_inner_comm]
  core_dense := fun z => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨a, ha, hda⟩ := dense_smooth_compact_lp2_cyl hσ_smooth hσ_pos z.ofLp.1
      (show 0 < ε / 2 by positivity)
    obtain ⟨b, hb, hdb⟩ := dense_smooth_compact_lp2_cyl hσ_smooth hσ_pos z.ofLp.2
      (show 0 < ε / 2 by positivity)
    let φ := mk1Form σ a b
    have hφc : IsSmoothCompactForm φ := by
      refine ⟨isSmoothForm_mk1 hσ_smooth ha.1 hb.1,
        isCompact_form_support (ha.2.union hb.2) fun x hx => ?_⟩
      by_contra hnx
      have h1 : a x = 0 := Function.notMem_support.1 fun h => hnx (Or.inl (subset_tsupport _ h))
      have h2 : b x = 0 := Function.notMem_support.1 fun h => hnx (Or.inr (subset_tsupport _ h))
      exact hx (AlternatingMap.ext fun v => by change a x * _ + σ x.1 * b x * _ = 0; simp [h1, h2])
    have hdφ := isExtDeriv_mk1 hσ_smooth hσ_pos ha.1 hb.1
    have hσi : IsSmoothCylFun (fun y : Cyl => (σ y.1)⁻¹) :=
      (hσ_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (hσ_pos (u 0)).ne'
    have hσb_s : IsSmoothCylFun (fun y : Cyl => σ y.1 * b y) :=
      (hσ_smooth.comp (contDiff_euc2_coord 0)).mul hb.1
    have hσa_s : IsSmoothCylFun (fun y : Cyl => σ y.1 * a y) :=
      (hσ_smooth.comp (contDiff_euc2_coord 0)).mul ha.1
    have hcurl_s : IsSmoothCylFun (curlScalar σ a b) :=
      hσi.mul ((dR_smooth hσb_s).sub (dTheta_smooth ha.1))
    have hdiv_s : IsSmoothCylFun (divScalar σ a b) :=
      hσi.neg.mul ((dR_smooth hσa_s).add (dTheta_smooth hb.1))
    have hδdφ := isCodiff_mk2 hσ_smooth hσ_pos hcurl_s
    have hδφ := isCodiff_mk1 hσ_smooth hσ_pos ha.1 hb.1
    have hdδφ := isExtDeriv_mk0 hσ_smooth hσ_pos hdiv_s
    let Δφ := rotForm σ (curlScalar σ a b) + gradForm σ (divScalar σ a b)
    have hlap : IsHodgeLaplacian (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ) φ Δφ :=
      ⟨_, _, _, _, hdφ, hδdφ, hδφ, hdδφ, rfl⟩
    have hcurl_c : HasCompactSupport (curlScalar σ a b) :=
      ((HasCompactSupport.of_support_subset_isCompact hb.2.mul_left
          ((subset_tsupport _).trans (tsupport_dR_subset _))).sub
        (HasCompactSupport.of_support_subset_isCompact ha.2
          ((subset_tsupport _).trans (tsupport_dTheta_subset _)))).mul_left
    have hdiv_c : HasCompactSupport (divScalar σ a b) :=
      ((HasCompactSupport.of_support_subset_isCompact ha.2.mul_left
          ((subset_tsupport _).trans (tsupport_dR_subset _))).add
        (HasCompactSupport.of_support_subset_isCompact hb.2
          ((subset_tsupport _).trans (tsupport_dTheta_subset _)))).mul_left
    have hΔc : IsSmoothCompactForm Δφ := by
      have hsm : IsSmoothForm Δφ := fun V hV => (hδdφ.1 V hV).add (hdδφ.1 V hV)
      have hc1 := HasCompactSupport.of_support_subset_isCompact hcurl_c
        ((subset_tsupport _).trans (tsupport_dTheta_subset _))
      have hc2 := HasCompactSupport.of_support_subset_isCompact hcurl_c
        ((subset_tsupport _).trans (tsupport_dR_subset _))
      have hc3 := HasCompactSupport.of_support_subset_isCompact hdiv_c
        ((subset_tsupport _).trans (tsupport_dR_subset _))
      have hc4 := HasCompactSupport.of_support_subset_isCompact hdiv_c
        ((subset_tsupport _).trans (tsupport_dTheta_subset _))
      refine ⟨hsm, isCompact_form_support
        ((hc1.union hc2).union (hc3.union hc4)) fun x hx => ?_⟩
      by_contra hnx
      have z1 : dTheta (curlScalar σ a b) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inl (Or.inl (subset_tsupport _ h)))
      have z2 : dR (curlScalar σ a b) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inl (Or.inr (subset_tsupport _ h)))
      have z3 : dR (divScalar σ a b) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inr (Or.inl (subset_tsupport _ h)))
      have z4 : dTheta (divScalar σ a b) x = 0 :=
        Function.notMem_support.1 fun h => hnx (Or.inr (Or.inr (subset_tsupport _ h)))
      exact hx (AlternatingMap.ext fun v => by
        change (((σ x.1)⁻¹ * dTheta (curlScalar σ a b) x) * _ +
            σ x.1 * (-dR (curlScalar σ a b) x) * _) +
          (dR (divScalar σ a b) x * _ +
            σ x.1 * ((σ x.1)⁻¹ * dTheta (divScalar σ a b) x) * _) = 0
        simp [z1, z2, z3, z4])
    have hφL := isL2Form_of_smooth_compact hσ_smooth hσ_pos hφc
    have hΔL := isL2Form_of_smooth_compact hσ_smooth hσ_pos hΔc
    refine ⟨cylIota hσ_smooth hσ_pos ⟨φ, hφL⟩,
      ⟨(_, _), ⟨φ, Δφ, hφL, hΔL, hφc, hlap, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have he1 : (cylIota hσ_smooth hσ_pos ⟨φ, hφL⟩).ofLp.1 =
        (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ha).toLp a := by
      rw [Lp.ext_iff]
      filter_upwards [(isL2Form_one_components hσ_smooth hσ_pos hφL).1.coeFn_toLp,
        (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ha).coeFn_toLp] with x h1 h2
      dsimp only [cylIota]; rw [h1, h2]; exact comp1r_mk1Form σ a b x
    have he2 : (cylIota hσ_smooth hσ_pos ⟨φ, hφL⟩).ofLp.2 =
        (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hb).toLp b := by
      rw [Lp.ext_iff]
      filter_upwards [(isL2Form_one_components hσ_smooth hσ_pos hφL).2.coeFn_toLp,
        (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hb).coeFn_toLp] with x h1 h2
      dsimp only [cylIota]; rw [h1, h2]; exact comp1t_mk1Form hσ_pos a b x
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖z.ofLp.1 - (cylIota hσ_smooth hσ_pos ⟨φ, hφL⟩).ofLp.1‖ ^ 2 +
      ‖z.ofLp.2 - (cylIota hσ_smooth hσ_pos ⟨φ, hφL⟩).ofLp.2‖ ^ 2) < ε
    rw [he1, he2]
    have hsq : ‖z.ofLp.1 - (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ha).toLp a‖ ^ 2 +
        ‖z.ofLp.2 - (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hb).toLp b‖ ^ 2 < ε ^ 2 := by
      nlinarith [norm_nonneg (z.ofLp.1 - (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos ha).toLp a),
        norm_nonneg (z.ofLp.2 - (memLp2_cyl_of_smooth_compact hσ_smooth hσ_pos hb).toLp b)]
    exact (Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq hε.le)

lemma cyl_isFormHeatSemigroup {σ : ℝ → ℝ} (hσ_smooth : ContDiff ℝ ∞ σ) (hσ_pos : ∀ r, 0 < σ r) :
    IsFormHeatSemigroup (warpedMetric σ hσ_smooth hσ_pos) (warpedMeasure σ)
      (cylIota hσ_smooth hσ_pos) (formSemigroup (cylFormData hσ_smooth hσ_pos)) := by
  let D := cylFormData hσ_smooth hσ_pos
  refine ⟨cylIota_surjective hσ_smooth hσ_pos,
    cylIota_add hσ_smooth hσ_pos,
    cylIota_smul hσ_smooth hσ_pos,
    cylIota_inner hσ_smooth hσ_pos,
    formSemigroup_zero D,
    fun s t hs ht => formSemigroup_add D hs ht,
    fun t ht x y => formSemigroup_selfAdjoint D ht x y,
    fun t _ => formSemigroup_opNorm_le D t,
    fun x => formSemigroup_continuousOn D x,
    fun x φ Δφ hφ hΔφ hφc hlap t ht =>
      formSemigroup_generator D x ⟨φ, Δφ, hφ, hΔφ, hφc, hlap, rfl⟩ ht⟩

end Forms

/-! ### Section 6: Radial implicit-Euler identification and `L^∞` blowup disproof -/

section Disproof

lemma rhoY_valid : RhoValid rhoY :=
  ⟨rhoY_smooth, rhoY_one_le, fun _ hy => rhoY_eq_one_of_le_three hy,
    intervalIntegral_rhoY_sub_one_le⟩

abbrev gCyl : RiemannianMetric 2 Cyl := warpedMetric sigmaR sigmaR_smooth sigmaR_pos
abbrev μCyl : Measure Cyl := warpedMeasure sigmaR
def D1 : ClosedFormData (CylH1 sigmaR) (CylH1 sigmaR) :=
  cylFormData sigmaR_smooth sigmaR_pos

def radForm (w : ℝ → ℝ) : DiffForm 2 1 Cyl :=
  mk1Form sigmaR (fun x => (sigmaR x.1)⁻¹ * w (scaleS x.1)) 0

lemma integrable_scale_change {f : ℝ → ℝ} (hfc : Continuous f)
    (hf : Integrable f volume) :
    Integrable (fun r : ℝ => f (scaleS r) * sigmaR r) volume ∧
      (∫ r : ℝ, f (scaleS r) * sigmaR r) = ∫ y : ℝ, f y := by
  have hsub_int : ∀ a b : ℝ,
      (∫ r in a..b, f (scaleS r) * sigmaR r) = ∫ y in (scaleS a)..(scaleS b), f y := fun a b =>
    intervalIntegral.integral_comp_mul_deriv (f := scaleS) (f' := sigmaR) (g := f)
      (fun r _ => scaleS_hasDerivAt r) sigmaR_smooth.continuous.continuousOn hfc

  have hbot : Tendsto (fun k : ℕ => -(k : ℝ) - 1) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
      fun k => by dsimp only [Function.comp_apply]; ring
  have htop : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcont_r : Continuous (fun r : ℝ => f (scaleS r) * sigmaR r) :=
    (hfc.comp scaleS_smooth.continuous).mul sigmaR_smooth.continuous
  have hint : Integrable (fun r : ℝ => f (scaleS r) * sigmaR r) volume := by
    refine integrable_of_intervalIntegral_norm_bounded (∫ y : ℝ, ‖f y‖)
      (fun k => hcont_r.integrableOn_Ioc) hbot htop
      (Eventually.of_forall fun k => ?_)
    have hle : (-(k : ℝ) - 1) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcon : (∫ r in (-(k : ℝ) - 1)..((k : ℝ) + 1), ‖f (scaleS r) * sigmaR r‖) =
        ∫ y in scaleS (-(k : ℝ) - 1)..scaleS ((k : ℝ) + 1), ‖f y‖ := by
      have heq : (fun r => ‖f (scaleS r) * sigmaR r‖) =
          fun r => ((fun y => ‖f y‖) ∘ scaleS) r * sigmaR r := funext fun r => by
        rw [norm_mul, Real.norm_of_nonneg (sigmaR_pos r).le, Function.comp_apply]
      rw [heq]
      exact intervalIntegral.integral_comp_mul_deriv
        (fun r _ => scaleS_hasDerivAt r) sigmaR_smooth.continuous.continuousOn hfc.norm
    rw [hcon, intervalIntegral.integral_of_le (scaleS_strictMono.monotone hle)]
    exact setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _)
  refine ⟨hint, ?_⟩
  have h1 : Tendsto (fun k : ℕ => ∫ r in (-(k : ℝ) - 1)..((k : ℝ) + 1), f (scaleS r) * sigmaR r)
      atTop (𝓝 (∫ r : ℝ, f (scaleS r) * sigmaR r)) :=
    intervalIntegral_tendsto_integral hint hbot htop
  have hs_bot : Tendsto scaleS atBot atBot := tendsto_atBot.2 fun b =>
    eventually_atBot.2 ⟨scaleInv b, fun r hr => by
      simpa only [scaleS_scaleInv] using scaleS_strictMono.monotone hr⟩
  have hs_top : Tendsto scaleS atTop atTop := tendsto_atTop.2 fun b =>
    eventually_atTop.2 ⟨scaleInv b, fun r hr => by
      simpa only [scaleS_scaleInv] using scaleS_strictMono.monotone hr⟩
  have h2 : Tendsto (fun k : ℕ => ∫ y in scaleS (-(k : ℝ) - 1)..scaleS ((k : ℝ) + 1), f y)
      atTop (𝓝 (∫ y : ℝ, f y)) :=
    intervalIntegral_tendsto_integral hf (hs_bot.comp hbot) (hs_top.comp htop)
  exact tendsto_nhds_unique h1 (h2.congr fun k => (hsub_int _ _).symm)

lemma cyl_radial_memLp2 {h : ℝ → ℝ} (hhc : Continuous h)
    (hint : Integrable (fun r : ℝ => h r ^ 2 * sigmaR r) volume) :
    MemLp (fun x : Cyl => h x.1) 2 μCyl := by
  have hm : Continuous (fun x : Cyl => h x.1) := hhc.comp continuous_fst
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ⟨(hm.pow 2).aestronglyMeasurable, ?_⟩
  have hmeas : Measurable (fun x : Cyl => ‖h x.1 ^ 2‖ₑ) := (hm.pow 2).measurable.enorm
  rw [hasFiniteIntegral_iff_enorm,
    warpedMeasure_lintegral sigmaR_smooth sigmaR_pos hmeas]
  have heq : (fun r : ℝ => ENNReal.ofReal (sigmaR r) *
      ∫⁻ _ in Ico (0 : ℝ) P2, ‖h r ^ 2‖ₑ) =
      fun r : ℝ => ENNReal.ofReal P2 * ENNReal.ofReal (h r ^ 2 * sigmaR r) := funext fun r => by
    simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
      Real.volume_Ico, sub_zero, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sigmaR_pos r).le,
      mul_comm (sigmaR r) (h r ^ 2), mul_comm _ (ENNReal.ofReal P2)]
  change (∫⁻ r : ℝ, ENNReal.ofReal (sigmaR r) * ∫⁻ _ in Ico (0 : ℝ) P2, ‖h r ^ 2‖ₑ) < ⊤
  rw [heq]
  have hmf : Measurable (fun r : ℝ => ENNReal.ofReal (h r ^ 2 * sigmaR r)) :=
    ((hhc.pow 2).mul sigmaR_smooth.continuous).measurable.ennreal_ofReal
  rw [lintegral_const_mul _ hmf,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun r => mul_nonneg (sq_nonneg _) (sigmaR_pos r).le)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma radForm_isL2 {w : ℝ → ℝ} (hw : Good1D rhoY w) : IsL2Form gCyl μCyl (radForm w) := by
  have hint1 : Integrable (fun r : ℝ => ((sigmaR r)⁻¹ * w (scaleS r)) ^ 2 * sigmaR r) volume := by
    have h0 := (integrable_scale_change
      ((hw.smooth.continuous.pow 2).mul rhoY_smooth.continuous) hw.l2_rho).1
    refine h0.congr (Eventually.of_forall fun r => ?_)
    dsimp only [Pi.mul_apply, Pi.pow_apply, rhoY]
    rw [scaleInv_scaleS]
    have hs := (sigmaR_pos r).ne'
    field_simp [hs]
  exact isL2Form_mk1_of_memLp sigmaR_smooth sigmaR_pos
    (cyl_radial_memLp2 ((sigmaR_smooth.continuous.inv₀ fun r => (sigmaR_pos r).ne').mul
      (hw.smooth.continuous.comp scaleS_smooth.continuous)) hint1)
    (MemLp.zero : MemLp (0 : Cyl → ℝ) 2 μCyl)

def radIota {w : ℝ → ℝ} (hw : Good1D rhoY w) : CylH1 sigmaR :=
  cylIota sigmaR_smooth sigmaR_pos ⟨radForm w, radForm_isL2 hw⟩

def cutBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma formRes_radForm {tau : ℝ} (htau : 0 < tau) {g : ℝ → ℝ} (hg : Good1D rhoY g) :
    formRes D1 htau (radIota hg) = radIota (res1D_good rhoY_valid htau hg) := by
  set w := res1D rhoY_valid htau hg
  have hw : Good1D rhoY w := res1D_good rhoY_valid htau hg
  have hdw_l2 : Integrable (fun y => deriv w y ^ 2) volume := res1D_deriv_l2 rhoY_valid htau hg
  have hode : ∀ y : ℝ, deriv (deriv w) y = (rhoY y / tau) * (w y - g y) :=
    res1D_ode rhoY_valid htau hg
  have hdw_s : ContDiff ℝ ∞ (deriv w) := contDiff_infty.2 fun m =>
    ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).1
      (hw.smooth.of_le (WithTop.coe_le_coe.2 (le_top : (m : ℕ∞) + 1 ≤ ⊤)))).2.2
  have hdw_r_int : Integrable (fun r : ℝ => (-deriv w (scaleS r)) ^ 2 * sigmaR r) volume :=
    ((integrable_scale_change (hdw_s.continuous.pow 2) hdw_l2).1).congr
      (Eventually.of_forall fun r => by dsimp only [Pi.pow_apply]; ring)
  have hq_mem : MemLp (fun x : Cyl => -deriv w (scaleS x.1)) 2 μCyl :=
    cyl_radial_memLp2 (hdw_s.continuous.comp scaleS_smooth.continuous).neg hdw_r_int
  let kVec : CylH1 sigmaR := WithLp.toLp 2 (0, hq_mem.toLp _)
  -- 1. Show (radIota hw, kVec) ∈ D1.graph
  have hmem : WithLp.toLp 2 (radIota hw, kVec) ∈ D1.graph := by
    intro ψ hψ
    have hw1 := isL2Form_one_components sigmaR_smooth sigmaR_pos (radForm_isL2 hw)
    refine ⟨?_, ?_⟩
    · -- weak d (radForm w) = 0
      change inner ℝ (radIota hw) (rotVec sigmaR_smooth sigmaR_pos hψ) =
        inner ℝ (0 : CylL2 sigmaR) _
      rw [inner_zero_left, WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
      have h2z : (∫ x, inner ℝ ((radIota hw).ofLp.2 x)
          ((rotVec sigmaR_smooth sigmaR_pos hψ).ofLp.2 x) ∂μCyl) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hw1.2.coeFn_toLp] with x hx
        change _ * (hw1.2.toLp _ x) = 0
        rw [hx, show comp1t sigmaR (radForm w) x = 0 from comp1t_mk1Form sigmaR_pos _ _ x, mul_zero]
      have h1eq : (∫ x, inner ℝ ((radIota hw).ofLp.1 x)
          ((rotVec sigmaR_smooth sigmaR_pos hψ).ofLp.1 x) ∂μCyl) =
          ∫ x, ((sigmaR x.1)⁻¹ * w (scaleS x.1)) * ((sigmaR x.1)⁻¹ * dTheta ψ x) ∂μCyl := by
        refine integral_congr_ae ?_
        dsimp only [radIota, cylIota]
        filter_upwards [hw1.1.coeFn_toLp,
          rotVec_fst_ae sigmaR_smooth sigmaR_pos hψ] with x hx1 hx2
        rw [Real.inner_apply, hx1, hx2,
          show comp1r sigmaR (radForm w) x = _ from comp1r_mk1Form _ _ _ x, mul_comm]
      have hint : Integrable (fun x : Cyl =>
          ((sigmaR x.1)⁻¹ * w (scaleS x.1)) * ((sigmaR x.1)⁻¹ * dTheta ψ x)) μCyl :=
        cyl_integrable_of_smooth_compact sigmaR_smooth sigmaR_pos
          (((sigmaR_smooth.continuous.inv₀ fun r => (sigmaR_pos r).ne').mul
              (hw.smooth.continuous.comp scaleS_smooth.continuous)).comp continuous_fst |>.mul
            (((sigmaR_smooth.continuous.inv₀ fun r => (sigmaR_pos r).ne').comp continuous_fst).mul
              (smoothCylFun_continuous (dTheta_smooth hψ.1))))
          ((HasCompactSupport.of_support_subset_isCompact hψ.2
            ((subset_tsupport _).trans (tsupport_dTheta_subset ψ))).mul_left.mul_left)
      rw [h2z, add_zero, h1eq, warpedMeasure_integral sigmaR_smooth sigmaR_pos hint]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
      have hfactor : (∫ θ in (0 : ℝ)..P2,
          ((sigmaR r)⁻¹ * w (scaleS r)) * ((sigmaR r)⁻¹ * dTheta ψ (cylMk (r, θ)))) =
          ((sigmaR r)⁻¹ * w (scaleS r) * (sigmaR r)⁻¹) *
            ∫ θ in (0 : ℝ)..P2, dTheta ψ (cylMk (r, θ)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ => by ring
      have hftc : (∫ θ in (0 : ℝ)..P2, dTheta ψ (cylMk (r, θ))) =
          ψ (cylMk (r, P2)) - ψ (cylMk (r, 0)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => ψ (cylMk (r, θ)))
          (f' := fun θ => dTheta ψ (cylMk (r, θ)))
          (fun θ _ => by
            rw [dTheta_cylMk]
            exact (((smoothCylFun_mk hψ.1).comp
              (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt)
          (((smoothCylFun_mk (dTheta_smooth hψ.1)).comp
            (contDiff_const.prodMk contDiff_id)).continuous.intervalIntegrable 0 P2)
      have hper : ψ (cylMk (r, P2)) = ψ (cylMk (r, 0)) := by
        congr 1; simp only [cylMk, Prod.mk.injEq, true_and]
        exact ((addCircle_eq_iff_int_mul 0 P2).2 ⟨1, by simp⟩).symm
      dsimp only; change (∫ θ in (0 : ℝ)..P2, (sigmaR r)⁻¹ * w (scaleS r) * ((sigmaR r)⁻¹ * dTheta ψ (cylMk (r, θ)))) * sigmaR r = 0
      rw [hfactor, hftc, hper, sub_self, mul_zero, zero_mul]
    · -- weak δ (radForm w) = -w'(scaleS r)
      change inner ℝ (radIota hw) (gradVec sigmaR_smooth sigmaR_pos hψ) =
        inner ℝ (hq_mem.toLp _) ((memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos hψ).toLp ψ)
      rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def, L2.inner_def]
      have h2z : (∫ x, inner ℝ ((radIota hw).ofLp.2 x)
          ((gradVec sigmaR_smooth sigmaR_pos hψ).ofLp.2 x) ∂μCyl) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hw1.2.coeFn_toLp] with x hx
        change _ * (hw1.2.toLp _ x) = 0
        rw [hx, show comp1t sigmaR (radForm w) x = 0 from comp1t_mk1Form sigmaR_pos _ _ x, mul_zero]
      have h1eq : (∫ x, inner ℝ ((radIota hw).ofLp.1 x)
          ((gradVec sigmaR_smooth sigmaR_pos hψ).ofLp.1 x) ∂μCyl) =
          ∫ x, dR ψ x * ((sigmaR x.1)⁻¹ * w (scaleS x.1)) ∂μCyl := by
        refine integral_congr_ae ?_
        dsimp only [radIota, cylIota]
        filter_upwards [hw1.1.coeFn_toLp,
          gradVec_fst_ae sigmaR_smooth sigmaR_pos hψ] with x hx1 hx2
        rw [Real.inner_apply, hx1, hx2,
          show comp1r sigmaR (radForm w) x = _ from comp1r_mk1Form _ _ _ x, mul_comm]
      have hrhs : (∫ x, inner ℝ (hq_mem.toLp _ x)
          ((memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos hψ).toLp ψ x) ∂μCyl) =
          ∫ x, ψ x * (-deriv w (scaleS x.1)) ∂μCyl := by
        refine integral_congr_ae ?_
        filter_upwards [hq_mem.coeFn_toLp,
          (memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos hψ).coeFn_toLp] with x hx1 hx2
        rw [Real.inner_apply, hx1, hx2, mul_comm]
      have ha_s : IsSmoothCylFun (fun x : Cyl => (sigmaR x.1)⁻¹ * w (scaleS x.1)) :=
        ((sigmaR_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (sigmaR_pos (u 0)).ne').mul
          (hw.smooth.comp (scaleS_smooth.comp (contDiff_euc2_coord 0)))
      rw [h2z, add_zero, h1eq, hrhs, cyl_ibp_dR sigmaR_smooth sigmaR_pos hψ ha_s, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hcan : (fun y : Cyl => sigmaR y.1 * ((sigmaR y.1)⁻¹ * w (scaleS y.1))) =
          fun y : Cyl => w (scaleS y.1) := funext fun y => by
        rw [← mul_assoc, mul_inv_cancel₀ (sigmaR_pos y.1).ne', one_mul]
      have hdr : dR (fun y : Cyl => w (scaleS y.1)) x = deriv w (scaleS x.1) * sigmaR x.1 :=
        (HasDerivAt.comp x.1 ((hw.smooth.differentiable (by simp) (scaleS x.1)).hasDerivAt)
          (scaleS_hasDerivAt x.1)).deriv
      dsimp only
      rw [hcan, hdr]
      have hs := (sigmaR_pos x.1).ne'
      field_simp [hs]
  -- 2. Show variational equation against every v ∈ D1.graph via radial cutoff R = m + 1 → ∞
  refine formRes_eq_of_variational D1 htau (radIota hg)
    (WithLp.toLp 2 (radIota hw, kVec)) hmem fun v hv => ?_
  have hk_in : inner ℝ kVec v.ofLp.2 = inner ℝ (hq_mem.toLp _) v.ofLp.2.ofLp.2 := by
    rw [WithLp.prod_inner_apply]; dsimp only [kVec]; rw [inner_zero_left, zero_add]
  change inner ℝ (radIota hw) v.ofLp.1 + tau * inner ℝ kVec v.ofLp.2 = inner ℝ (radIota hg) v.ofLp.1
  rw [hk_in]
  suffices hkey : inner ℝ (hq_mem.toLp _) v.ofLp.2.ofLp.2 =
      tau⁻¹ * inner ℝ (radIota hg - radIota hw) v.ofLp.1 by
    rw [hkey, ← mul_assoc, mul_inv_cancel₀ htau.ne', one_mul, inner_sub_left]; linarith
  have hcb_s : ContDiff ℝ ∞ (cutBump : ℝ → ℝ) :=
    contDiff_infty.2 fun m => cutBump.contDiff (n := m)
  obtain ⟨M, hM⟩ := cutBump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hcb_s.continuous_deriv (by simp))
  let ψSeq : ℕ → Cyl → ℝ := fun m x =>
    -(cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * deriv w (scaleS x.1)
  have hψ_sc : ∀ m : ℕ, IsSmoothCompactCylFun (ψSeq m) := fun m => by
    have hR : 0 < (m : ℝ) + 1 := by positivity
    refine ⟨(((hcb_s.comp ((contDiff_euc2_coord 0).div_const ((m : ℝ) + 1))).neg).mul
      (hdw_s.comp (scaleS_smooth.comp (contDiff_euc2_coord 0)))), ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(2 * ((m : ℝ) + 1))) (b := 2 * ((m : ℝ) + 1))).prod isCompact_univ)
      fun ⟨r, z⟩ hx => ⟨?_, trivial⟩
    by_contra hnr
    have hcb0 : (cutBump : ℝ → ℝ) (r / ((m : ℝ) + 1)) = 0 := Function.notMem_support.1 fun hs => by
      rw [cutBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      change |r / ((m : ℝ) + 1)| < 2 at hs
      rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR] at hs
      exact hnr (abs_le.1 hs.le)
    exact hx (by simp [ψSeq, hcb0])

  have hcb_ev1 : ∀ r : ℝ, ∀ᶠ m : ℕ in atTop,
      (cutBump : ℝ → ℝ) (r / ((m : ℝ) + 1)) = 1 := fun r => by
    have ht0 : Tendsto (fun m : ℕ => r / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul r
    filter_upwards [ht0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with m hm
    exact cutBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hm)
  -- Eq for each m from hv:
  have heqm : ∀ m : ℕ,
      inner ℝ ((memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos (hψ_sc m)).toLp (ψSeq m))
        v.ofLp.2.ofLp.2 =
      inner ℝ (gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)) v.ofLp.1 := fun m => by
    rw [real_inner_comm, ← (hv (ψSeq m) (hψ_sc m)).2, real_inner_comm]
  -- LHS → inner ℝ (hq_mem.toLp _) v.ofLp.2.ofLp.2
  have hlhs : Tendsto (fun m : ℕ =>
      inner ℝ ((memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos (hψ_sc m)).toLp (ψSeq m))
        v.ofLp.2.ofLp.2) atTop (𝓝 (inner ℝ (hq_mem.toLp _) v.ofLp.2.ofLp.2)) := by
    have hlp : Tendsto (fun m : ℕ =>
        ‖(memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos (hψ_sc m)).toLp (ψSeq m) -
          hq_mem.toLp _‖ ^ 2) atTop (𝓝 0) := by
      have heq_sq : ∀ m : ℕ,
          ‖(memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos (hψ_sc m)).toLp (ψSeq m) -
            hq_mem.toLp _‖ ^ 2 =
          ∫ x, (ψSeq m x - (-deriv w (scaleS x.1))) ^ 2 ∂μCyl := fun m => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub
            ((memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos (hψ_sc m)).toLp (ψSeq m))
            (hq_mem.toLp _),
          (memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos (hψ_sc m)).coeFn_toLp,
          hq_mem.coeFn_toLp] with x h1 h2 h3
        rw [Real.inner_apply, h1, Pi.sub_apply, h2, h3, sq]
      simp_rw [heq_sq]
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun m (x : Cyl) => (ψSeq m x - (-deriv w (scaleS x.1))) ^ 2)
        (f := fun _ : Cyl => (0 : ℝ))
        (fun x : Cyl => 4 * (-deriv w (scaleS x.1)) ^ 2)
        (fun m => (((smoothCylFun_continuous (hψ_sc m).1).sub
          ((hdw_s.continuous.comp scaleS_smooth.continuous).neg.comp
            continuous_fst)).pow 2).aestronglyMeasurable)
        (hq_mem.integrable_sq.const_mul 4)
        (fun m => Eventually.of_forall fun x => by
          dsimp only [ψSeq]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h0 := cutBump.nonneg' (x.1 / ((m : ℝ) + 1))
          have h1 : (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) ≤ 1 := cutBump.le_one
          have hsq : (-((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1))) + 1) ^ 2 ≤ 4 := by nlinarith
          have hfac : (-(cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * deriv w (scaleS x.1) -
              -deriv w (scaleS x.1)) ^ 2 =
              (-((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1))) + 1) ^ 2 *
                (-deriv w (scaleS x.1)) ^ 2 := by ring
          rw [hfac]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
        (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
          filter_upwards [hcb_ev1 x.1] with m hm; dsimp only [ψSeq]; simp [hm]))
      simpa only [integral_zero] using hdom
    have hnorm : Tendsto (fun m : ℕ =>
        (memLp2_cyl_of_smooth_compact sigmaR_smooth sigmaR_pos (hψ_sc m)).toLp (ψSeq m))
        atTop (𝓝 (hq_mem.toLp _)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hlp).congr
        fun m => Real.sqrt_sq (norm_nonneg _)
    exact hnorm.inner tendsto_const_nhds
  -- RHS → tau⁻¹ * inner ℝ (radIota hg - radIota hw) v.ofLp.1
  have hrhs : Tendsto (fun m : ℕ =>
      inner ℝ (gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)) v.ofLp.1)
      atTop (𝓝 (tau⁻¹ * inner ℝ (radIota hg - radIota hw) v.ofLp.1)) := by
    have hdψ_r : ∀ (m : ℕ) (x : Cyl), dR (ψSeq m) x =
        (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) *
          (tau⁻¹ * ((sigmaR x.1)⁻¹ * (g (scaleS x.1) - w (scaleS x.1)))) -
        (((m : ℝ) + 1)⁻¹ * deriv (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1))) *
          deriv w (scaleS x.1) := fun m x => by
      have hd1 : HasDerivAt (fun r : ℝ => -(cutBump : ℝ → ℝ) (r / ((m : ℝ) + 1)))
          (-(deriv (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1)⁻¹)) x.1 := by
        have hc : HasDerivAt (fun r : ℝ => (cutBump : ℝ → ℝ) (r / ((m : ℝ) + 1)))
            (deriv (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1)⁻¹) x.1 :=
          HasDerivAt.comp (h₂ := (cutBump : ℝ → ℝ)) (h := fun r : ℝ => r / ((m : ℝ) + 1)) x.1
            ((hcb_s.differentiable (by simp) (x.1 / ((m : ℝ) + 1))).hasDerivAt)
            (((hasDerivAt_id x.1).div_const ((m : ℝ) + 1)).congr_deriv (one_div _))
        exact hc.neg
      have hd2 : HasDerivAt (fun r : ℝ => deriv w (scaleS r))
          (deriv (deriv w) (scaleS x.1) * sigmaR x.1) x.1 :=
        HasDerivAt.comp x.1 ((hdw_s.differentiable (by simp) (scaleS x.1)).hasDerivAt)
          (scaleS_hasDerivAt x.1)
      have hmul : deriv (fun r : ℝ =>
          -(cutBump : ℝ → ℝ) (r / ((m : ℝ) + 1)) * deriv w (scaleS r)) x.1 =
          -(deriv (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1)⁻¹) *
            deriv w (scaleS x.1) +
          -(cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) *
            (deriv (deriv w) (scaleS x.1) * sigmaR x.1) := (hd1.mul hd2).deriv
      change deriv (fun r : ℝ => -(cutBump : ℝ → ℝ) (r / ((m : ℝ) + 1)) * deriv w (scaleS r)) x.1 = _
      rw [hmul, hode (scaleS x.1)]
      dsimp only [rhoY]
      rw [scaleInv_scaleS]
      have hs := (sigmaR_pos x.1).ne'
      field_simp [htau.ne', hs]; ring
    have hdψ_t : ∀ (m : ℕ) (x : Cyl), dTheta (ψSeq m) x = 0 := fun m x => by
      obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
      rw [show x = cylMk (x.1, θ) from Prod.ext rfl hθ.symm, dTheta_cylMk]
      exact deriv_const θ (-(cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * deriv w (scaleS x.1))
    let target : CylH1 sigmaR := tau⁻¹ • (radIota hg - radIota hw)
    have hconv : Tendsto (fun m : ℕ => gradVec sigmaR_smooth sigmaR_pos (hψ_sc m))
        atTop (𝓝 target) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2z : ∀ m : ℕ, (gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.2 = target.ofLp.2 :=
        fun m => by
          rw [Lp.ext_iff]
          have hg1 := isL2Form_one_components sigmaR_smooth sigmaR_pos (radForm_isL2 hg)
          have hw1 := isL2Form_one_components sigmaR_smooth sigmaR_pos (radForm_isL2 hw)
          filter_upwards [gradVec_snd_ae sigmaR_smooth sigmaR_pos (hψ_sc m),
            Lp.coeFn_smul tau⁻¹ ((radIota hg).ofLp.2 - (radIota hw).ofLp.2),
            Lp.coeFn_sub (radIota hg).ofLp.2 (radIota hw).ofLp.2,
            hg1.2.coeFn_toLp, hw1.2.coeFn_toLp] with x h1 h2 h3 h4 h5
          change _ = (tau⁻¹ • ((radIota hg).ofLp.2 - (radIota hw).ofLp.2)) x
          rw [h1, h2, Pi.smul_apply, h3, Pi.sub_apply]
          dsimp only [radIota, cylIota]; rw [h4, h5]
          simp [hdψ_t m x, radForm, comp1t_mk1Form sigmaR_pos]
      let fDiff : Cyl → ℝ := fun x =>
        tau⁻¹ * ((sigmaR x.1)⁻¹ * (g (scaleS x.1) - w (scaleS x.1)))
      have hf_ae : (target.ofLp.1 : Cyl → ℝ) =ᵐ[μCyl] fDiff := by
        have hg1 := isL2Form_one_components sigmaR_smooth sigmaR_pos (radForm_isL2 hg)
        have hw1 := isL2Form_one_components sigmaR_smooth sigmaR_pos (radForm_isL2 hw)
        filter_upwards [Lp.coeFn_smul tau⁻¹ ((radIota hg).ofLp.1 - (radIota hw).ofLp.1),
          Lp.coeFn_sub (radIota hg).ofLp.1 (radIota hw).ofLp.1,
          hg1.1.coeFn_toLp, hw1.1.coeFn_toLp] with x h1 h2 h3 h4
        change (tau⁻¹ • ((radIota hg).ofLp.1 - (radIota hw).ofLp.1)) x = _
        rw [h1, Pi.smul_apply, h2, Pi.sub_apply]
        dsimp only [radIota, cylIota]; rw [h3, h4]
        simp only [smul_eq_mul, radForm, comp1r_mk1Form, fDiff]; ring
      have hf_int : Integrable (fun x => fDiff x ^ 2) μCyl :=
        (Lp.memLp target.ofLp.1).integrable_sq.congr
          (by filter_upwards [hf_ae] with x hx; rw [hx])
      have hsq : Tendsto (fun m : ℕ =>
          ‖gradVec sigmaR_smooth sigmaR_pos (hψ_sc m) - target‖ ^ 2) atTop (𝓝 0) := by
        have hle : ∀ m : ℕ, ‖gradVec sigmaR_smooth sigmaR_pos (hψ_sc m) - target‖ ^ 2 ≤
            2 * (∫ x, (((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x) ^ 2 ∂μCyl) +
            2 * (((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2) *
              ∫ x, (-deriv w (scaleS x.1)) ^ 2 ∂μCyl) := fun m => by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖(gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.1 - target.ofLp.1‖ ^ 2 +
            ‖(gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.2 - target.ofLp.2‖ ^ 2 ≤ _
          rw [h2z m, sub_self, norm_zero, sq (0 : ℝ), mul_zero, add_zero,
            ← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq_int : (∫ x, inner ℝ
              (((gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.1 - target.ofLp.1) x)
              (((gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.1 - target.ofLp.1) x) ∂μCyl) =
              ∫ x, (dR (ψSeq m) x - fDiff x) ^ 2 ∂μCyl := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.1
              target.ofLp.1, gradVec_fst_ae sigmaR_smooth sigmaR_pos (hψ_sc m), hf_ae]
              with x h1 h2 h3
            rw [Real.inner_apply, h1, Pi.sub_apply, h2, h3, sq]
          rw [heq_int]
          have hi1 : Integrable (fun x : Cyl =>
              (((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x) ^ 2) μCyl := by
            refine (hf_int.const_mul 4).mono' ?_ (Eventually.of_forall fun x => ?_)
            · exact ((((hcb_s.continuous.comp (continuous_fst.div_const _)).sub continuous_const).mul
                (continuous_const.mul (((sigmaR_smooth.continuous.inv₀ fun r => (sigmaR_pos r).ne').mul
                  ((hg.smooth.continuous.sub hw.smooth.continuous).comp scaleS_smooth.continuous)).comp
                  continuous_fst))).pow 2).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
              have h0 := cutBump.nonneg' (x.1 / ((m : ℝ) + 1))
              have h1 : (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) ≤ 1 := cutBump.le_one
              have hsq : ((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) ^ 2 ≤ 4 := by nlinarith
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          have hi2 : Integrable (fun x : Cyl =>
              ((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2) * (-deriv w (scaleS x.1)) ^ 2) μCyl :=
            hq_mem.integrable_sq.const_mul ((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2)
          have hrhs_eq :
              2 * (∫ x, (((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x) ^ 2 ∂μCyl) +
              2 * (((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2) *
                ∫ x, (-deriv w (scaleS x.1)) ^ 2 ∂μCyl) =
              ∫ x, (2 * (((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x) ^ 2 +
                2 * (((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2) * (-deriv w (scaleS x.1)) ^ 2)) ∂μCyl := by
            rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2),
              integral_const_mul, integral_const_mul, integral_const_mul]
          rw [hrhs_eq]
          have hintL : Integrable (fun x => (dR (ψSeq m) x - fDiff x) ^ 2) μCyl :=
            (Lp.memLp ((gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.1 -
              target.ofLp.1)).integrable_sq.congr (by
                filter_upwards [Lp.coeFn_sub (gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)).ofLp.1
                  target.ofLp.1, gradVec_fst_ae sigmaR_smooth sigmaR_pos (hψ_sc m), hf_ae]
                  with x h1 h2 h3
                rw [h1, Pi.sub_apply, h2, h3])
          refine integral_mono hintL ((hi1.const_mul 2).add (hi2.const_mul 2)) fun x => ?_
          dsimp only
          rw [hdψ_r m x]
          set A1 := ((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x
          set B1 := (((m : ℝ) + 1)⁻¹ * deriv (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1))) *
            deriv w (scaleS x.1)
          have hsplit : (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * fDiff x - B1 - fDiff x =
              A1 - B1 := by dsimp only [A1]; ring
          have hB1 : B1 ^ 2 ≤ ((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2) * (-deriv w (scaleS x.1)) ^ 2 := by
            dsimp only [B1]
            rw [mul_pow, mul_pow, neg_sq, inv_pow,
              div_eq_inv_mul ((max M 0) ^ 2) (((m : ℝ) + 1) ^ 2)]
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg ((m : ℝ) + 1))))
              (sq_nonneg _)
            have hbd : |deriv (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1))| ≤ max M 0 :=
              (Real.norm_eq_abs _ ▸ hM _).trans (le_max_left M 0)
            exact sq_le_sq.2 (by rwa [abs_of_nonneg (le_max_right M 0)])
          change ((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) * fDiff x - B1 - fDiff x) ^ 2 ≤ _
          rw [hsplit]
          nlinarith [sq_nonneg (A1 + B1)]
        have ht1 : Tendsto (fun m : ℕ =>
            ∫ x, (((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x) ^ 2 ∂μCyl)
            atTop (𝓝 0) := by
          have hdom := tendsto_integral_of_dominated_convergence
            (F := fun m (x : Cyl) =>
              (((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x) ^ 2)
            (f := fun _ : Cyl => (0 : ℝ))
            (fun x : Cyl => 4 * fDiff x ^ 2)
            (fun m => (((((hcb_s.continuous.comp
              (continuous_fst.div_const ((m : ℝ) + 1))).sub continuous_const).mul
              (continuous_const.mul (((sigmaR_smooth.continuous.inv₀ fun r => (sigmaR_pos r).ne').mul
                ((hg.smooth.continuous.sub hw.smooth.continuous).comp scaleS_smooth.continuous)).comp
                continuous_fst))).pow 2).aestronglyMeasurable))
            (hf_int.const_mul 4)
            (fun m => Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
              have h0 := cutBump.nonneg' (x.1 / ((m : ℝ) + 1))
              have h1 : (cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) ≤ 1 := cutBump.le_one
              have hsq : ((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) ^ 2 ≤ 4 := by nlinarith
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
            (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
              filter_upwards [hcb_ev1 x.1] with m hm; simp [hm]))
          simpa only [integral_zero] using hdom
        have ht2 : Tendsto (fun m : ℕ =>
            ((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2) * ∫ x, (-deriv w (scaleS x.1)) ^ 2 ∂μCyl)
            atTop (𝓝 0) := by
          have hinv0 : Tendsto (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
            have h1 := (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
            simpa only [Function.comp_apply, inv_pow, zero_pow two_ne_zero] using h1
          simpa only [div_eq_mul_inv, mul_assoc, mul_zero, zero_mul] using
            (hinv0.const_mul ((max M 0) ^ 2)).mul_const (∫ x, (-deriv w (scaleS x.1)) ^ 2 ∂μCyl)
        have hsum0 : Tendsto (fun m : ℕ =>
            2 * (∫ x, (((cutBump : ℝ → ℝ) (x.1 / ((m : ℝ) + 1)) - 1) * fDiff x) ^ 2 ∂μCyl) +
            2 * (((max M 0) ^ 2 / ((m : ℝ) + 1) ^ 2) *
              ∫ x, (-deriv w (scaleS x.1)) ^ 2 ∂μCyl)) atTop (𝓝 0) := by
          simpa using (ht1.const_mul 2).add (ht2.const_mul 2)
        exact squeeze_zero (fun _ => sq_nonneg _) hle hsum0
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr
        fun m => Real.sqrt_sq (norm_nonneg _)
    have hin : Tendsto (fun m => inner ℝ (gradVec sigmaR_smooth sigmaR_pos (hψ_sc m)) v.ofLp.1)
        atTop (𝓝 (inner ℝ target v.ofLp.1)) := hconv.inner tendsto_const_nhds
    rwa [show inner ℝ target v.ofLp.1 = tau⁻¹ * inner ℝ (radIota hg - radIota hw) v.ofLp.1 from
      real_inner_smul_left _ _ _] at hin
  exact tendsto_nhds_unique hlhs (hrhs.congr fun m => (heqm m).symm)

lemma formRes_pow_radForm {tau : ℝ} (htau : 0 < tau) {w₀ : ℝ → ℝ} (hw₀ : Good1D rhoY w₀) :
    ∀ m : ℕ, ((formRes D1 htau) ^ m) (radIota hw₀) =
      radIota (euler1D_good rhoY_valid htau hw₀ m)
  | 0 => rfl
  | m + 1 => by
      rw [pow_succ', mul_apply_eq_comp, formRes_pow_radForm htau hw₀ m,
        formRes_radForm htau (euler1D_good rhoY_valid htau hw₀ m)]
      rfl

-- Initial smooth compactly supported 1-form f = initW0(r) dr supported in (-3, 3)

def initBump : ContDiffBump (0 : ℝ) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def initW0 : ℝ → ℝ := (initBump : ℝ → ℝ)

lemma initW0_smooth : ContDiff ℝ ∞ initW0 :=
  contDiff_infty.2 fun m => initBump.contDiff (n := m)

lemma initW0_zero_of_three_le {y : ℝ} (hy : 3 ≤ |y|) : initW0 y = 0 :=
  Function.notMem_support.1 fun hs => by
    rw [initW0, initBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    change |y| < 3 at hs; linarith

lemma initW0_one_on_Icc : ∀ y ∈ Icc (-2 : ℝ) 2, initW0 y = 1 := fun y hy =>
  initBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact abs_le.2 hy)

lemma initW0_good : Good1D rhoY initW0 := by
  refine ⟨initW0_smooth, fun y => initBump.nonneg' y, fun _ => initBump.le_one, ?_⟩
  have hc : HasCompactSupport (fun y : ℝ => initW0 y ^ 2 * rhoY y) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-3 : ℝ)) (b := 3))
      fun y hy => by
        by_contra hny
        have h0 : initW0 y = 0 := initW0_zero_of_three_le (by
          by_contra hlt; push Not at hlt; exact hny (abs_le.1 hlt.le))
        exact hy (by simp [h0])
  exact ((initW0_smooth.continuous.pow 2).mul rhoY_smooth.continuous).integrable_of_hasCompactSupport hc

lemma initForm_eq : radForm initW0 = mk1Form sigmaR (fun x => initW0 x.1) 0 := by
  unfold radForm
  congr 1; funext x
  by_cases hx : x.1 ≤ 3
  · rw [sigmaR_eq_one_of_le_three hx, inv_one, one_mul, scaleS_eq_self_of_le_three hx]
  · push Not at hx
    have hs : 3 < scaleS x.1 := by
      have h3 : scaleS 3 = 3 := scaleS_eq_self_of_le_three le_rfl
      rw [← h3]; exact scaleS_strictMono hx
    rw [initW0_zero_of_three_le (le_trans (by linarith) (le_abs_self _)),
      initW0_zero_of_three_le (le_trans (by linarith) (le_abs_self _)), mul_zero]

lemma initForm_smoothCompact : IsSmoothCompactForm (radForm initW0) := by
  rw [initForm_eq]
  refine ⟨isSmoothForm_mk1 sigmaR_smooth (initW0_smooth.comp (contDiff_euc2_coord 0))
    contDiff_const, ?_⟩
  refine isCompact_form_support
    ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).prod isCompact_univ) fun ⟨r, z⟩ hx => ⟨?_, trivial⟩
  by_contra hnr
  have h0 : initW0 r = 0 := initW0_zero_of_three_le (by
    by_contra hlt; push Not at hlt; exact hnr (abs_le.1 hlt.le))
  exact hx (AlternatingMap.ext fun v => by change initW0 r * _ + sigmaR r * 0 * _ = 0; simp [h0])

lemma initForm_in_core : ∃ psi : CylH1 sigmaR, (radIota initW0_good, psi) ∈ D1.core := by
  have ha : IsSmoothCylFun (fun x : Cyl => initW0 x.1) :=
    initW0_smooth.comp (contDiff_euc2_coord 0)
  have hb : IsSmoothCylFun (0 : Cyl → ℝ) := contDiff_const
  have hσi : IsSmoothCylFun (fun y : Cyl => (sigmaR y.1)⁻¹) :=
    (sigmaR_smooth.comp (contDiff_euc2_coord 0)).inv fun u => (sigmaR_pos (u 0)).ne'
  have hσb : IsSmoothCylFun (fun y : Cyl => sigmaR y.1 * (0 : Cyl → ℝ) y) :=
    (sigmaR_smooth.comp (contDiff_euc2_coord 0)).mul hb
  have hσa : IsSmoothCylFun (fun y : Cyl => sigmaR y.1 * initW0 y.1) :=
    (sigmaR_smooth.comp (contDiff_euc2_coord 0)).mul ha
  have hcurl_s : IsSmoothCylFun (curlScalar sigmaR (fun x => initW0 x.1) 0) :=
    hσi.mul ((dR_smooth hσb).sub (dTheta_smooth ha))
  have hdiv_s : IsSmoothCylFun (divScalar sigmaR (fun x => initW0 x.1) 0) :=
    hσi.neg.mul ((dR_smooth hσa).add (dTheta_smooth hb))
  have hdφ := isExtDeriv_mk1 sigmaR_smooth sigmaR_pos ha hb
  have hδdφ := isCodiff_mk2 sigmaR_smooth sigmaR_pos hcurl_s
  have hδφ := isCodiff_mk1 sigmaR_smooth sigmaR_pos ha hb
  have hdδφ := isExtDeriv_mk0 sigmaR_smooth sigmaR_pos hdiv_s
  let Δφ := rotForm sigmaR (curlScalar sigmaR (fun x => initW0 x.1) 0) +
    gradForm sigmaR (divScalar sigmaR (fun x => initW0 x.1) 0)
  have hlap : IsHodgeLaplacian gCyl μCyl (radForm initW0) Δφ := by
    rw [initForm_eq]; exact ⟨_, _, _, _, hdφ, hδdφ, hδφ, hdδφ, rfl⟩
  have hac : HasCompactSupport (fun x : Cyl => initW0 x.1) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).prod isCompact_univ) fun ⟨r, _⟩ hx =>
      ⟨by by_contra hnr; exact hx (initW0_zero_of_three_le (by
            by_contra hlt; push Not at hlt; exact hnr (abs_le.1 hlt.le))), trivial⟩
  have hcurl_zero : curlScalar sigmaR (fun x => initW0 x.1) 0 = 0 := funext fun x => by
    unfold curlScalar
    have h1 : (fun y : Cyl => sigmaR y.1 * (0 : Cyl → ℝ) y) = 0 := funext fun _ => mul_zero _
    have h2 : dR (0 : Cyl → ℝ) x = 0 := deriv_const x.1 (0 : ℝ)
    have h3 : dTheta (fun y : Cyl => initW0 y.1) x = 0 := by
      obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
      rw [show x = cylMk (x.1, θ) from Prod.ext rfl hθ.symm, dTheta_cylMk]
      exact deriv_const θ (initW0 x.1)
    rw [h1, h2, h3, sub_self, mul_zero]; rfl
  have hdiv_c : HasCompactSupport (divScalar sigmaR (fun x => initW0 x.1) 0) := by
    have h1 := HasCompactSupport.of_support_subset_isCompact
      (hac.mul_left (f := fun x : Cyl => sigmaR x.1))
      ((subset_tsupport _).trans (tsupport_dR_subset _))
    have h2 : dTheta (0 : Cyl → ℝ) = 0 := funext fun x => by
      obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
      rw [show x = cylMk (x.1, θ) from Prod.ext rfl hθ.symm, dTheta_cylMk]
      exact deriv_const θ (0 : ℝ)
    have heq : divScalar sigmaR (fun x => initW0 x.1) 0 =
        fun x => -(sigmaR x.1)⁻¹ * dR (fun y => sigmaR y.1 * initW0 y.1) x := funext fun x => by
      unfold divScalar; rw [show dTheta (0 : Cyl → ℝ) x = 0 from congr_fun h2 x, add_zero]
    rw [heq]; exact h1.mul_left
  have hΔc : IsSmoothCompactForm Δφ := by
    refine ⟨fun V hV => (hδdφ.1 V hV).add (hdδφ.1 V hV), ?_⟩
    have hc1 := HasCompactSupport.of_support_subset_isCompact hdiv_c
      ((subset_tsupport _).trans (tsupport_dR_subset _))
    have hc2 := HasCompactSupport.of_support_subset_isCompact hdiv_c
      ((subset_tsupport _).trans (tsupport_dTheta_subset _))
    refine isCompact_form_support (hc1.union hc2) fun x hx => ?_
    by_contra hnx
    have z1 : dR (divScalar sigmaR (fun x => initW0 x.1) 0) x = 0 :=
      Function.notMem_support.1 fun h => hnx (Or.inl (subset_tsupport _ h))
    have z2 : dTheta (divScalar sigmaR (fun x => initW0 x.1) 0) x = 0 :=
      Function.notMem_support.1 fun h => hnx (Or.inr (subset_tsupport _ h))
    have z3 : dTheta (0 : Cyl → ℝ) x = 0 := by
      obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
      rw [show x = cylMk (x.1, θ) from Prod.ext rfl hθ.symm, dTheta_cylMk]; exact deriv_const θ 0
    have z4 : dR (0 : Cyl → ℝ) x = 0 := deriv_const x.1 0
    exact hx (AlternatingMap.ext fun v => by
      dsimp only [Δφ]
      rw [hcurl_zero]
      change (((sigmaR x.1)⁻¹ * dTheta 0 x) * _ + sigmaR x.1 * (-dR 0 x) * _) +
        (dR (divScalar sigmaR (fun x => initW0 x.1) 0) x * _ +
          sigmaR x.1 * ((sigmaR x.1)⁻¹ * dTheta (divScalar sigmaR (fun x => initW0 x.1) 0) x) * _) = 0
      simp [z1, z2, z3, z4])
  have hΔL := isL2Form_of_smooth_compact sigmaR_smooth sigmaR_pos hΔc
  exact ⟨cylIota sigmaR_smooth sigmaR_pos ⟨Δφ, hΔL⟩,
    radForm initW0, Δφ, radForm_isL2 initW0_good, hΔL, initForm_smoothCompact, hlap, rfl⟩

lemma heat_collar_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (u : {η : DiffForm 2 1 Cyl // IsL2Form gCyl μCyl η})
    (hu_eq : cylIota sigmaR_smooth sigmaR_pos u = formSemigroup D1 t (radIota initW0_good))
    (C : ℝ) (hu_ae_bd : ∀ᵐ x ∂μCyl, |comp1r sigmaR u.1 x| ≤ C)
    {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ 4 -
      ((Nat.ceil (16 * scaleS (n : ℝ) * (scaleS (n : ℝ) + 2) / t) + 1 : ℕ) : ℝ) *
        Real.log 4) ≤ C := by
  obtain ⟨_, hcore⟩ := initForm_in_core
  have heuler := formEuler_tendsto_core D1 hcore ht0
  let yn : ℝ := scaleS (n : ℝ)
  have hyn_ge3 : 3 ≤ yn := by
    have h3 : scaleS 3 = 3 := scaleS_eq_self_of_le_three le_rfl
    rw [← h3]; exact scaleS_strictMono.monotone (by exact_mod_cast (by omega : 3 ≤ n))
  have hyn_pos : 0 < yn := by linarith
  let K : ℕ := Nat.ceil (16 * yn * (yn + 2) / t) + 1
  let h : ℝ := yn / (K : ℝ)
  have hh_pos : 0 < h := div_pos hyn_pos (by positivity)
  let η : ℝ := min (epsN n / 2) (h / 2)
  have hη_pos : 0 < η := lt_min (half_pos (epsN_pos n)) (half_pos hh_pos)
  let U : Set Cyl := Ioo ((n : ℝ) - η) (n : ℝ) ×ˢ (univ : Set (AddCircle P2))
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUpos : 0 < μCyl U := cyl_measure_open_pos sigmaR_smooth sigmaR_pos hUo
    (x₀ := ((n : ℝ) - η / 2, 0)) ⟨⟨by linarith, by linarith⟩, trivial⟩
  have hUfin : μCyl U < ⊤ := by
    have hlf := warpedMeasure_locallyFinite sigmaR_smooth sigmaR_pos
    have hKfin : ∀ {μ : Measure Cyl} [IsLocallyFiniteMeasure μ],
        μ (Icc ((n : ℝ) - η) (n : ℝ) ×ˢ (univ : Set (AddCircle P2))) < ⊤ :=
      (isCompact_Icc.prod isCompact_univ).measure_lt_top
    exact lt_of_le_of_lt
      (measure_mono (t := Icc ((n : ℝ) - η) (n : ℝ) ×ˢ (univ : Set (AddCircle P2)))
        fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, trivial⟩)
      (@hKfin μCyl hlf)
  let indU : Cyl → ℝ := U.indicator fun _ => (1 : ℝ)
  have hindU_mem : MemLp indU 2 μCyl :=
    (memLp_indicator_const 2 hUm (1 : ℝ) (Or.inr hUfin.ne))
  let testV : CylH1 sigmaR := WithLp.toLp 2 (hindU_mem.toLp indU, 0)
  let Lval : ℝ := (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ 4 - (K : ℝ) * Real.log 4)
  have hLval_eq : Lval = Real.exp ((n : ℝ) ^ 4) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ K) := by
    have h4 : Real.exp ((K : ℝ) * Real.log 4) = (4 : ℝ) ^ K := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
    dsimp only [Lval]
    rw [Real.exp_sub, h4, div_eq_mul_inv, one_div, inv_pow]; ring
  have hpt_low : ∀ (k : ℕ), 2 * K + 1 ≤ k + 1 → ∀ x ∈ U,
      Lval ≤ comp1r sigmaR (radForm (euler1D rhoY_valid
        (div_pos ht0 (by positivity : (0 : ℝ) < (k + 1 : ℕ))) initW0_good (k + 1))) x :=
    fun k hk x hx => by
      have hrx : x.1 ∈ Ioo ((n : ℝ) - η) (n : ℝ) := hx.1
      have hsig : sigmaR x.1 = Real.exp (-((n : ℝ) ^ 4)) := by
        refine sigmaR_eq_at_pinch hn ?_
        rw [abs_of_neg (by linarith [hrx.2])]
        linarith [hrx.1, min_le_left (epsN n / 2) (h / 2)]
      have hy_mem : scaleS x.1 ∈ Icc (yn - h / 2) yn := by
        refine ⟨?_, scaleS_strictMono.monotone hrx.2.le⟩
        have hdiff : yn - scaleS x.1 ≤ (n : ℝ) - x.1 := by
          dsimp only [yn]
          have h1 : scaleS (n : ℝ) - scaleS x.1 = ∫ s in x.1..(n : ℝ), sigmaR s :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s _ => scaleS_hasDerivAt s)
              (sigmaR_smooth.continuous.intervalIntegrable _ _)).symm
          rw [h1]
          calc (∫ s in x.1..(n : ℝ), sigmaR s)
              ≤ ∫ _ in x.1..(n : ℝ), (1 : ℝ) :=
                intervalIntegral.integral_mono_on hrx.2.le
                  (sigmaR_smooth.continuous.intervalIntegrable _ _)
                  intervalIntegrable_const fun s _ => sigmaR_le_one s
            _ = (n : ℝ) - x.1 := by simp
        linarith [hrx.1, min_le_right (epsN n / 2) (h / 2)]
      have hprop := euler1D_propagate rhoY_valid initW0_good initW0_one_on_Icc ht0 ht1
        hyn_pos (k + 1) hk (scaleS x.1) hy_mem
      unfold radForm
      rw [comp1r_mk1Form, hsig, ← Real.exp_neg, neg_neg, hLval_eq]
      exact mul_le_mul_of_nonneg_left hprop (Real.exp_pos _).le
  have hlow_k : ∀ k : ℕ, 2 * K + 1 ≤ k + 1 →
      Lval * (μCyl U).toReal ≤
        inner ℝ (((formRes D1 (div_pos ht0 (Nat.cast_pos.2 (Nat.succ_pos k)))) ^ (k + 1))
          (radIota initW0_good)) testV := fun k hk => by
    have htau' : 0 < t / ((k + 1 : ℕ) : ℝ) := div_pos ht0 (Nat.cast_pos.2 (Nat.succ_pos k))
    rw [formRes_pow_radForm htau' initW0_good (k + 1)]
    set wk := euler1D rhoY_valid htau' initW0_good (k + 1)
    have hwk := euler1D_good rhoY_valid htau' initW0_good (k + 1)
    rw [WithLp.prod_inner_apply, inner_zero_right, add_zero, L2.inner_def]
    have hwk1 := isL2Form_one_components sigmaR_smooth sigmaR_pos (radForm_isL2 hwk)
    have hint_eq : (∫ x, inner ℝ ((radIota hwk).ofLp.1 x) (hindU_mem.toLp indU x) ∂μCyl) =
        ∫ x in U, comp1r sigmaR (radForm wk) x ∂μCyl := by
      rw [← integral_indicator hUm]
      refine integral_congr_ae ?_
      dsimp only [radIota, cylIota]
      filter_upwards [hwk1.1.coeFn_toLp, hindU_mem.coeFn_toLp] with x h1 h2
      rw [Real.inner_apply, h1, h2]
      by_cases hx : x ∈ U <;> simp [indU, wk, hx]
    rw [hint_eq]
    have hwk_int : IntegrableOn (comp1r sigmaR (radForm wk)) U μCyl := by
      have hmul := hwk1.1.integrable_mul hindU_mem
      rw [← integrable_indicator_iff hUm]
      exact hmul.congr (Eventually.of_forall fun x => by
        by_cases hx : x ∈ U <;> simp [indU, wk, hx])
    calc Lval * (μCyl U).toReal
        = ∫ _ in U, Lval ∂μCyl := by simp [Measure.real, mul_comm]
      _ ≤ ∫ x in U, comp1r sigmaR (radForm wk) x ∂μCyl :=
          setIntegral_mono_on (integrableOn_const hUfin.ne) hwk_int hUm
            fun x hx => hpt_low k hk x hx
  have heuler1 : Tendsto (fun k : ℕ =>
      ((formRes D1 (div_pos ht0 (Nat.cast_pos.2 (Nat.succ_pos k)))) ^ (k + 1))
        (radIota initW0_good))
      atTop (𝓝 (formSemigroup D1 t (radIota initW0_good))) :=
    (heuler.comp (tendsto_add_atTop_nat 1)).congr fun k => by
      dsimp only [Function.comp_apply]; rw [dif_pos (Nat.succ_pos k)]
  have hlow_lim : Lval * (μCyl U).toReal ≤
      inner ℝ (formSemigroup D1 t (radIota initW0_good)) testV :=
    ge_of_tendsto (heuler1.inner tendsto_const_nhds)
      (eventually_atTop.2 ⟨2 * K, fun k hk => hlow_k k (by omega)⟩)
  have hupp_lim : inner ℝ (formSemigroup D1 t (radIota initW0_good)) testV ≤
      C * (μCyl U).toReal := by
    rw [← hu_eq, WithLp.prod_inner_apply, inner_zero_right, add_zero, L2.inner_def]
    have hu1 := isL2Form_one_components sigmaR_smooth sigmaR_pos u.2
    have hint_eq : (∫ x, inner ℝ ((cylIota sigmaR_smooth sigmaR_pos u).ofLp.1 x)
        (hindU_mem.toLp indU x) ∂μCyl) = ∫ x in U, comp1r sigmaR u.1 x ∂μCyl := by
      rw [← integral_indicator hUm]
      refine integral_congr_ae ?_
      dsimp only [cylIota]
      filter_upwards [hu1.1.coeFn_toLp, hindU_mem.coeFn_toLp] with x h1 h2
      rw [Real.inner_apply, h1, h2]
      by_cases hx : x ∈ U <;> simp [indU, hx]
    have hu_int : IntegrableOn (comp1r sigmaR u.1) U μCyl := by
      rw [← integrable_indicator_iff hUm]
      exact (hu1.1.integrable_mul hindU_mem).congr (Eventually.of_forall fun x => by
        by_cases hx : x ∈ U <;> simp [indU, hx])
    rw [hint_eq]
    calc (∫ x in U, comp1r sigmaR u.1 x ∂μCyl)
        ≤ ∫ _ in U, C ∂μCyl :=
          setIntegral_mono_ae_restrict hu_int (integrableOn_const hUfin.ne)
            (ae_restrict_of_ae (by
              filter_upwards [hu_ae_bd] with x hx; exact (le_abs_self _).trans hx))
      _ = C * (μCyl U).toReal := by simp [Measure.real, mul_comm]
  have hvol_pos : 0 < (μCyl U).toReal := ENNReal.toReal_pos hUpos.ne' hUfin.ne
  exact le_of_mul_le_mul_right (hlow_lim.trans hupp_lim) hvol_pos

lemma heat_no_finite_linfty {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ¬ HasFiniteLinftyNorm gCyl μCyl (cylIota sigmaR_smooth sigmaR_pos)
        (formSemigroup D1 t (radIota initW0_good)) := by
  rintro ⟨u, hu_eq, hu_top⟩
  let C : ℝ := (eLpNorm (fun x => formNorm gCyl x (u.1 x)) ⊤ μCyl).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hu_ae_bd : ∀ᵐ x ∂μCyl, |comp1r sigmaR u.1 x| ≤ C := by
    have hae := ae_le_eLpNormEssSup (f := fun x => formNorm gCyl x (u.1 x)) (μ := μCyl)
    filter_upwards [hae] with x hx
    have hle : ENNReal.ofReal (formNorm gCyl x (u.1 x)) ≤
        eLpNorm (fun y => formNorm gCyl y (u.1 y)) ⊤ μCyl := by
      rw [eLpNorm_exponent_top]
      have hnn : 0 ≤ formNorm gCyl x (u.1 x) := Real.sqrt_nonneg _
      rwa [← Real.enorm_eq_ofReal hnn]
    have hfn : formNorm gCyl x (u.1 x) ≤ C :=
      (ENNReal.ofReal_le_iff_le_toReal hu_top.ne).1 hle
    have hcr : |comp1r sigmaR u.1 x| ≤ formNorm gCyl x (u.1 x) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [formInner_one_eq sigmaR_smooth sigmaR_pos x]
      change comp1r sigmaR u.1 x ^ 2 ≤
        comp1r sigmaR u.1 x * comp1r sigmaR u.1 x + comp1t sigmaR u.1 x * comp1t sigmaR u.1 x
      nlinarith [sq_nonneg (comp1t sigmaR u.1 x)]
    exact hcr.trans hfn

  have hbound : ∀ n : ℕ, 4 ≤ n →
      (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ 4 -
        ((Nat.ceil (16 * scaleS (n : ℝ) * (scaleS (n : ℝ) + 2) / t) + 1 : ℕ) : ℝ) *
          Real.log 4) ≤ C := fun n hn =>
    heat_collar_bound ht0 ht1 u hu_eq C hu_ae_bd hn
  -- Choose n ≥ 4 large enough that (1/2) * exp(n^4 - K_n * log 4) > C: contradiction!
  let Acoef : ℝ := (96 / t + 2) * Real.log 4
  have hA_pos : 0 < Acoef := mul_pos (by positivity) (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (max Acoef (Real.log (2 * (C + 1)) + 1)))
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
    exact_mod_cast this.le
  have hNA : Acoef < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hNC : Real.log (2 * (C + 1)) + 1 < (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have hNR4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hyn_le : scaleS (N : ℝ) ≤ (N : ℝ) := by
    have h1 : scaleS (N : ℝ) = ∫ s in (0 : ℝ)..(N : ℝ), sigmaR s := rfl
    rw [h1]
    calc (∫ s in (0 : ℝ)..(N : ℝ), sigmaR s)
        ≤ ∫ _ in (0 : ℝ)..(N : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith)
            (sigmaR_smooth.continuous.intervalIntegrable _ _)
            intervalIntegrable_const fun s _ => sigmaR_le_one s
      _ = (N : ℝ) := by simp
  have hyn_nn : 0 ≤ scaleS (N : ℝ) := by
    rw [← scaleS_eq_self_of_le_three (r := 0) (by norm_num)]; exact scaleS_strictMono.monotone (by linarith)
  let KN : ℕ := Nat.ceil (16 * scaleS (N : ℝ) * (scaleS (N : ℝ) + 2) / t) + 1
  have hKN_le : (KN : ℝ) ≤ (96 / t + 2) * (N : ℝ) ^ 2 := by
    have hceil : (Nat.ceil (16 * scaleS (N : ℝ) * (scaleS (N : ℝ) + 2) / t) : ℝ) <
        16 * scaleS (N : ℝ) * (scaleS (N : ℝ) + 2) / t + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hnum : 16 * scaleS (N : ℝ) * (scaleS (N : ℝ) + 2) ≤ 96 * (N : ℝ) ^ 2 := by
      have h2 : scaleS (N : ℝ) + 2 ≤ 6 * (N : ℝ) := by linarith
      nlinarith
    have hdiv : 16 * scaleS (N : ℝ) * (scaleS (N : ℝ) + 2) / t ≤ (96 / t) * (N : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum ht0.le
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hKp : (KN : ℝ) = (Nat.ceil (16 * scaleS (N : ℝ) * (scaleS (N : ℝ) + 2) / t) : ℝ) + 1 := by
      dsimp only [KN]; push_cast; rfl
    rw [hKp, add_mul]; linarith
  have hexp_low : Real.log (2 * (C + 1)) < (N : ℝ) ^ 4 - (KN : ℝ) * Real.log 4 := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hklog : (KN : ℝ) * Real.log 4 ≤ Acoef * (N : ℝ) ^ 2 := by
      dsimp only [Acoef]
      calc (KN : ℝ) * Real.log 4 ≤ ((96 / t + 2) * (N : ℝ) ^ 2) * Real.log 4 :=
            mul_le_mul_of_nonneg_right hKN_le hlog4.le
        _ = (96 / t + 2) * Real.log 4 * (N : ℝ) ^ 2 := by ring
    have hAN : Acoef * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
      simpa only [show (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 by ring] using
        mul_le_mul_of_nonneg_right hNA.le (sq_nonneg (N : ℝ))
    have hgap : (N : ℝ) ≤ (N : ℝ) ^ 4 - (N : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * ((N : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (N : ℝ))
      linarith [show (N : ℝ) * ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) = (N : ℝ) ^ 4 - (N : ℝ) ^ 3 by ring]
    linarith
  have hgt : C + 1 < (1 / 2 : ℝ) * Real.exp ((N : ℝ) ^ 4 - (KN : ℝ) * Real.log 4) := by
    have h1 := Real.exp_lt_exp.2 hexp_low
    rw [Real.exp_log (by positivity : 0 < 2 * (C + 1))] at h1
    linarith
  have hle := hbound N hN4
  linarith

theorem main_disproof : ¬ (type_of% @OMA.S_mo_348219.main) := by
  intro hmain
  obtain ⟨t₀, ht₀, hsmall⟩ := hmain 2 1 Cyl gCyl μCyl
    (warpedMetric_isComplete sigmaR_smooth sigmaR_pos sigmaR_le_one)
    (warpedMeasure_isRiemannianVolume sigmaR_smooth sigmaR_pos)
    (CylH1 sigmaR) (cylIota sigmaR_smooth sigmaR_pos) (formSemigroup D1)
    (cyl_isFormHeatSemigroup sigmaR_smooth sigmaR_pos)
    (radForm initW0) (radForm_isL2 initW0_good) initForm_smoothCompact
  let t : ℝ := min (t₀ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos ht₀) (by norm_num)
  have ht_lt : t < t₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht₀)
  have ht_le1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  exact heat_no_finite_linfty ht_pos ht_le1 (hsmall t ht_pos ht_lt)

end Disproof

end

end MO348219Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348219.main) :=
  MO348219Disproof.main_disproof
