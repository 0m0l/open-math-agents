import OMAStatements.S_mo_245300
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open OMA.S_mo_245300

namespace OMA.P_mo_245300

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff ENNReal

def tail (k : ℕ) : ℝ :=
  (1 + Real.log ((k : ℝ) + 1))⁻¹

def weight (k : ℕ) : ℝ :=
  tail k - tail (k + 1)

lemma tail_zero : tail 0 = 1 := by
  simp [tail]

lemma one_add_log_pos (x : ℝ) (hx : 0 ≤ x) : 0 < 1 + Real.log (x + 1) := by
  have h1 : (1 : ℝ) ≤ x + 1 := by linarith
  have hlog : 0 ≤ Real.log (x + 1) := Real.log_nonneg h1
  linarith

lemma tail_pos (k : ℕ) : 0 < tail k := by
  unfold tail
  exact inv_pos.mpr (one_add_log_pos k (Nat.cast_nonneg k))

lemma tail_antitone : Antitone tail := by
  intro a b hab
  unfold tail
  have ha : 0 < 1 + Real.log ((a : ℝ) + 1) := one_add_log_pos a (Nat.cast_nonneg a)
  have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
  have hlog : Real.log ((a : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) :=
    Real.log_le_log (by positivity) hle
  exact inv_anti₀ ha (by linarith)

lemma weight_nonneg (k : ℕ) : 0 ≤ weight k := by
  unfold weight
  have h : tail (k + 1) ≤ tail k := tail_antitone (Nat.le_succ k)
  linarith

lemma sum_range_weight (n : ℕ) : ∑ k ∈ Finset.range n, weight k = 1 - tail n := by
  unfold weight
  rw [Finset.sum_range_sub' tail n, tail_zero]

lemma tendsto_tail : Tendsto tail atTop (𝓝 0) := by
  unfold tail
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ => 1 + Real.log ((k : ℝ) + 1)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp h1)
  exact tendsto_inv_atTop_zero.comp h2

lemma hasSum_weight : HasSum weight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg weight_nonneg]
  simp_rw [sum_range_weight]
  have h : Tendsto (fun n : ℕ => (1 : ℝ) - tail n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_tail
  simpa using h

lemma hasDerivAt_tailFun {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => (1 + Real.log (t + 1))⁻¹)
      (-(((x + 1) * (1 + Real.log (x + 1)) ^ 2)⁻¹)) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hden : 1 + Real.log (x + 1) ≠ 0 := (one_add_log_pos x hx).ne'
  have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have h2 : HasDerivAt (fun t : ℝ => Real.log (t + 1)) ((x + 1)⁻¹ * 1) x := by
    simpa [div_eq_mul_inv, mul_comm] using h1.log hx1
  have h3 : HasDerivAt (fun t : ℝ => 1 + Real.log (t + 1)) ((x + 1)⁻¹) x := by
    simpa using h2.const_add 1
  have h4 := h3.inv hden
  have heq : -(x + 1)⁻¹ / (1 + Real.log (x + 1)) ^ 2 =
      -(((x + 1) * (1 + Real.log (x + 1)) ^ 2)⁻¹) := by
    rw [mul_inv, div_eq_mul_inv, neg_mul]
  rwa [heq] at h4

lemma weight_antitone : Antitone weight := by
  refine antitone_nat_of_succ_le (fun k => ?_)
  let g : ℝ → ℝ := fun t => (1 + Real.log (t + 1))⁻¹
  have hg_cont : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ContinuousOn g (Icc a b) := by
    intro a b ha _
    intro t ht
    exact (hasDerivAt_tailFun (le_trans ha ht.1)).continuousAt.continuousWithinAt
  have hg_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → DifferentiableOn ℝ g (Ioo a b) := by
    intro a b ha _
    intro t ht
    exact (hasDerivAt_tailFun (le_trans ha ht.1.le)).differentiableAt.differentiableWithinAt
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (k : ℝ) < (k : ℝ) + 1 := by linarith
  have hk2 : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
  obtain ⟨c₁, hc₁, hderiv₁⟩ := exists_deriv_eq_slope g hk1
    (hg_cont k (k + 1) hk0 hk1.le) (hg_diff k (k + 1) hk0 hk1.le)
  obtain ⟨c₂, hc₂, hderiv₂⟩ := exists_deriv_eq_slope g hk2
    (hg_cont (k + 1) (k + 2) (by linarith) hk2.le) (hg_diff (k + 1) (k + 2) (by linarith) hk2.le)
  have hc₁0 : 0 ≤ c₁ := le_trans hk0 hc₁.1.le
  have hc₂0 : 0 ≤ c₂ := le_trans (by linarith) hc₂.1.le
  have heq₁ : deriv g c₁ = -(((c₁ + 1) * (1 + Real.log (c₁ + 1)) ^ 2)⁻¹) :=
    (hasDerivAt_tailFun hc₁0).deriv
  have heq₂ : deriv g c₂ = -(((c₂ + 1) * (1 + Real.log (c₂ + 1)) ^ 2)⁻¹) :=
    (hasDerivAt_tailFun hc₂0).deriv
  have hw₁ : weight k = ((c₁ + 1) * (1 + Real.log (c₁ + 1)) ^ 2)⁻¹ := by
    have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
    have hval : g ((k : ℝ) + 1) - g (k : ℝ) = deriv g c₁ := by
      rw [hderiv₁, hsub, div_one]
    have htail : weight k = -(g ((k : ℝ) + 1) - g (k : ℝ)) := by
      unfold weight tail g
      push_cast
      ring
    rw [htail, hval, heq₁, neg_neg]
  have hw₂ : weight (k + 1) = ((c₂ + 1) * (1 + Real.log (c₂ + 1)) ^ 2)⁻¹ := by
    have hsub : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
    have hval : g ((k : ℝ) + 2) - g ((k : ℝ) + 1) = deriv g c₂ := by
      rw [hderiv₂, hsub, div_one]
    have htail : weight (k + 1) = -(g ((k : ℝ) + 2) - g ((k : ℝ) + 1)) := by
      unfold weight tail g
      push_cast
      ring
    rw [htail, hval, heq₂, neg_neg]
  rw [hw₁, hw₂]
  have hc12 : c₁ ≤ c₂ := le_trans hc₁.2.le hc₂.1.le
  have hlog12 : 1 + Real.log (c₁ + 1) ≤ 1 + Real.log (c₂ + 1) := by
    have := Real.log_le_log (by linarith) (show c₁ + 1 ≤ c₂ + 1 by linarith)
    linarith
  have hpos₁ : 0 < 1 + Real.log (c₁ + 1) := one_add_log_pos c₁ hc₁0
  have hprod_pos : 0 < (c₁ + 1) * (1 + Real.log (c₁ + 1)) ^ 2 := by positivity
  have hprod_le : (c₁ + 1) * (1 + Real.log (c₁ + 1)) ^ 2 ≤
      (c₂ + 1) * (1 + Real.log (c₂ + 1)) ^ 2 := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    exact pow_le_pow_left₀ hpos₁.le hlog12 2
  exact inv_anti₀ hprod_pos hprod_le

lemma sum_weight_le_sum_range (s : Finset ℕ) (n : ℕ) (hcard : s.card ≤ n) :
    ∑ k ∈ s, weight k ≤ ∑ k ∈ Finset.range n, weight k := by
  have hs_union : (s ∩ Finset.range n) ∪ (s \ Finset.range n) = s := by
    ext k
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range]
    by_cases hk : k < n <;> simp [hk]
  have hr_union : (s ∩ Finset.range n) ∪ (Finset.range n \ s) = Finset.range n := by
    ext k; simp; tauto
  have hs : ∑ k ∈ s, weight k =
      ∑ k ∈ s ∩ Finset.range n, weight k + ∑ k ∈ s \ Finset.range n, weight k := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun a ha hb => by simp_all)), hs_union]
  have hr : ∑ k ∈ Finset.range n, weight k =
      ∑ k ∈ s ∩ Finset.range n, weight k + ∑ k ∈ Finset.range n \ s, weight k := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun a ha hb => by simp_all)), hr_union]
  rw [hs, hr]
  refine add_le_add le_rfl ?_
  have hcard_le : (s \ Finset.range n).card ≤ (Finset.range n \ s).card := by
    have h1 : (s ∩ Finset.range n).card + (s \ Finset.range n).card = s.card :=
      Finset.card_inter_add_card_sdiff s (Finset.range n)
    have h2 : (Finset.range n ∩ s).card + (Finset.range n \ s).card = (Finset.range n).card :=
      Finset.card_inter_add_card_sdiff (Finset.range n) s
    rw [Finset.inter_comm, Finset.card_range] at h2
    omega
  have hleft : ∑ k ∈ s \ Finset.range n, weight k ≤ ((s \ Finset.range n).card : ℝ) * weight n := by
    calc ∑ k ∈ s \ Finset.range n, weight k
        ≤ ∑ _k ∈ s \ Finset.range n, weight n := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkn : n ≤ k := by
            simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
            exact hk.2
          exact weight_antitone hkn
      _ = ((s \ Finset.range n).card : ℝ) * weight n := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hright : ((Finset.range n \ s).card : ℝ) * weight n ≤ ∑ k ∈ Finset.range n \ s, weight k := by
    calc ((Finset.range n \ s).card : ℝ) * weight n
        = ∑ _k ∈ Finset.range n \ s, weight n := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n \ s, weight k := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkn : k ≤ n := by
            simp only [Finset.mem_sdiff, Finset.mem_range] at hk
            exact hk.1.le
          exact weight_antitone hkn
  have hmid : ((s \ Finset.range n).card : ℝ) * weight n ≤
      ((Finset.range n \ s).card : ℝ) * weight n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (weight_nonneg n)
  exact le_trans hleft (le_trans hmid hright)

lemma exists_tail_sq_gt (a C : ℝ) (ha : 0 < a) (hC : 0 < C) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ C * (n : ℝ) ^ (-a) < (tail n) ^ 2 := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ (a / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha2).tendsto_div_nhds_zero
  have hrpow : Tendsto (fun x : ℝ => x ^ (a / 2)) atTop atTop :=
    tendsto_rpow_atTop ha2
  have hconst : Tendsto (fun x : ℝ => (1 + Real.log 2) / x ^ (a / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrpow
  have hsum : Tendsto (fun x : ℝ => ((1 + Real.log 2) + Real.log x) / x ^ (a / 2)) atTop (𝓝 0) := by
    have := hconst.add hlog
    simp_rw [← add_div, zero_add] at this
    exact this
  have hsq : Tendsto (fun x : ℝ => C * (((1 + Real.log 2) + Real.log x) / x ^ (a / 2)) ^ 2)
      atTop (𝓝 0) := by
    have := (hsum.pow 2).const_mul C
    simpa using this
  have hnat := hsq.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      C * (((1 + Real.log 2) + Real.log (n : ℝ)) / (n : ℝ) ^ (a / 2)) ^ 2 < 1 :=
    hnat.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let n : ℕ := max (max N 1) M
  have hNn : N ≤ n := le_trans (le_max_left N 1) (le_max_left _ M)
  have h1n : 1 ≤ n := le_trans (le_max_right N 1) (le_max_left _ M)
  have hMn : M ≤ n := le_max_right _ M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt1 : C * (((1 + Real.log 2) + Real.log (n : ℝ)) / (n : ℝ) ^ (a / 2)) ^ 2 < 1 := hM n hMn
  have hlog_le : 1 + Real.log ((n : ℝ) + 1) ≤ (1 + Real.log 2) + Real.log (n : ℝ) := by
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
      linarith
    have hlog2n : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by linarith) h2n
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at hlog2n
    linarith
  have hpos_lhs : 0 < 1 + Real.log ((n : ℝ) + 1) := one_add_log_pos n (Nat.cast_nonneg n)
  have hrpow_pos : 0 < (n : ℝ) ^ (a / 2) := Real.rpow_pos_of_pos hn_pos (a / 2)
  have hdiv_le : (1 + Real.log ((n : ℝ) + 1)) / (n : ℝ) ^ (a / 2) ≤
      ((1 + Real.log 2) + Real.log (n : ℝ)) / (n : ℝ) ^ (a / 2) :=
    div_le_div_of_nonneg_right hlog_le hrpow_pos.le
  have hlt2 : C * ((1 + Real.log ((n : ℝ) + 1)) / (n : ℝ) ^ (a / 2)) ^ 2 < 1 := by
    refine lt_of_le_of_lt ?_ hlt1
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    exact pow_le_pow_left₀ (by positivity) hdiv_le 2
  have hrpow_sq : ((n : ℝ) ^ (a / 2)) ^ 2 = (n : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hlt3 : C * (1 + Real.log ((n : ℝ) + 1)) ^ 2 < (n : ℝ) ^ a := by
    rw [div_pow, hrpow_sq, mul_div_assoc'] at hlt2
    exact (div_lt_one (Real.rpow_pos_of_pos hn_pos a)).mp hlt2
  refine ⟨n, hNn, by omega, ?_⟩
  unfold tail
  rw [Real.rpow_neg hn_pos.le, inv_pow]
  have hna_pos : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
  have hden_pos : 0 < (1 + Real.log ((n : ℝ) + 1)) ^ 2 := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_lt_div_iff₀ hna_pos hden_pos]
  linarith

def bumpPhi : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def phi (x : ℝ) : ℝ := bumpPhi.normed volume x

def bumpPsi : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def psi (x : ℝ) : ℝ := bumpPsi x

lemma phi_contDiff : ContDiff ℝ ∞ phi := bumpPhi.contDiff_normed

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := bumpPhi.nonneg_normed x

lemma phi_integrable : Integrable phi volume := bumpPhi.integrable_normed

lemma phi_integral : ∫ x, phi x = 1 := bumpPhi.integral_normed

lemma phi_eq_zero_of_le_abs {x : ℝ} (hx : 1 / 2 ≤ |x|) : phi x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support phi := hne
  change x ∈ Function.support (bumpPhi.normed volume) at hmem
  rw [bumpPhi.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |x| < 1 / 2 at hmem
  linarith

lemma psi_contDiff : ContDiff ℝ ∞ psi := bumpPsi.contDiff

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := bumpPsi.nonneg

lemma psi_le_one (x : ℝ) : psi x ≤ 1 := bumpPsi.le_one

lemma psi_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : psi x = 1 := by
  apply bumpPsi.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

lemma psi_eq_zero_of_le_abs {x : ℝ} (hx : 1 ≤ |x|) : psi x = 0 := by
  apply bumpPsi.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact hx

lemma deriv_psi_eq_zero_of_lt_abs {x : ℝ} (hx : 1 < |x|) : deriv psi x = 0 := by
  have hev : psi =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    have hopen : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact psi_eq_zero_of_le_abs hy.le
  rw [hev.deriv_eq, deriv_const]

lemma exists_deriv_psi_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv psi x| ≤ M := by
  have hcont : Continuous (fun x : ℝ => |deriv psi x|) :=
    (psi_contDiff.continuous_deriv (by simp)).abs
  have hcomp : IsCompact (closedBall (0 : ℝ) 1) := isCompact_closedBall 0 1
  have hne : (closedBall (0 : ℝ) 1).Nonempty := Metric.nonempty_closedBall.mpr (by norm_num)
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨|deriv psi x₀|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · exact hx₀ (by simpa [Metric.mem_closedBall, Real.dist_eq] using hx)
  · rw [deriv_psi_eq_zero_of_lt_abs (not_le.mp hx), abs_zero]
    exact abs_nonneg _

def p (x : ℝ) : ℝ :=
  ∑' k : ℕ, weight k * phi (x - 4 * (k : ℝ))

def f (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, psi (x - 4 * (k : ℝ))

lemma unique_center_lt {x : ℝ} {k₁ k₂ : ℕ}
    (h₁ : |x - 4 * (k₁ : ℝ)| < 3 / 2) (h₂ : |x - 4 * (k₂ : ℝ)| < 3 / 2) : k₁ = k₂ := by
  have hdiff : |(4 * (k₁ : ℝ)) - (4 * (k₂ : ℝ))| < 3 := by
    have h1 := abs_sub_le (4 * (k₁ : ℝ)) x (4 * (k₂ : ℝ))
    rw [abs_sub_comm (4 * (k₁ : ℝ)) x] at h1
    linarith
  have h4 : 4 * |(k₁ : ℝ) - (k₂ : ℝ)| < 3 := by
    have : (4 * (k₁ : ℝ)) - (4 * (k₂ : ℝ)) = 4 * ((k₁ : ℝ) - (k₂ : ℝ)) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hdiff
    exact hdiff
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  linarith

lemma p_eventuallyEq (x : ℝ) :
    ∃ k : ℕ, p =ᶠ[𝓝 x] (fun y => weight k * phi (y - 4 * (k : ℝ))) := by
  by_cases hex : ∃ k : ℕ, |x - 4 * (k : ℝ)| < 3 / 2
  · obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    unfold p
    refine tsum_eq_single k (fun j hj => ?_)
    have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
      by_contra hlt
      exact hj (unique_center_lt (not_le.mp hlt) hk)
    have hyj : 1 / 2 ≤ |y - 4 * (j : ℝ)| := by
      have htri := abs_sub_le x y (4 * (j : ℝ))
      rw [abs_sub_comm x y] at htri
      linarith
    rw [phi_eq_zero_of_le_abs hyj, mul_zero]
  · push_neg at hex
    refine ⟨0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hall : ∀ j : ℕ, weight j * phi (y - 4 * (j : ℝ)) = 0 := by
      intro j
      have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := hex j
      have hyj : 1 / 2 ≤ |y - 4 * (j : ℝ)| := by
        have htri := abs_sub_le x y (4 * (j : ℝ))
        rw [abs_sub_comm x y] at htri
        linarith
      rw [phi_eq_zero_of_le_abs hyj, mul_zero]
    unfold p
    simp only [hall, tsum_zero]

lemma p_eq_single {x : ℝ} {k : ℕ} (hx : |x - 4 * (k : ℝ)| < 1 / 2) :
    p x = weight k * phi (x - 4 * (k : ℝ)) := by
  unfold p
  refine tsum_eq_single k (fun j hj => ?_)
  have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
    by_contra hlt
    exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
  rw [phi_eq_zero_of_le_abs (by linarith), mul_zero]

lemma p_eq_zero_of_forall {x : ℝ} (hx : ∀ k : ℕ, 1 / 2 ≤ |x - 4 * (k : ℝ)|) : p x = 0 := by
  unfold p
  have hall : ∀ k : ℕ, weight k * phi (x - 4 * (k : ℝ)) = 0 := by
    intro k
    rw [phi_eq_zero_of_le_abs (hx k), mul_zero]
  simp [hall]

lemma p_contDiff : ContDiff ℝ ∞ p := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨k, hk⟩ := p_eventuallyEq x
  have hsmooth : ContDiff ℝ ∞ (fun y : ℝ => weight k * phi (y - 4 * (k : ℝ))) :=
    contDiff_const.mul (phi_contDiff.comp (contDiff_id.sub contDiff_const))
  exact hsmooth.contDiffAt.congr_of_eventuallyEq hk

lemma p_nonneg (x : ℝ) : 0 ≤ p x := by
  obtain ⟨k, hk⟩ := p_eventuallyEq x
  rw [hk.self_of_nhds]
  exact mul_nonneg (weight_nonneg k) (phi_nonneg _)

lemma ofReal_p_eq_tsum (x : ℝ) :
    ENNReal.ofReal (p x) = ∑' k : ℕ, ENNReal.ofReal (weight k * phi (x - 4 * (k : ℝ))) := by
  by_cases hex : ∃ k : ℕ, |x - 4 * (k : ℝ)| < 1 / 2
  · obtain ⟨k, hk⟩ := hex
    rw [p_eq_single hk]
    symm
    refine tsum_eq_single k (fun j hj => ?_)
    have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
      by_contra hlt
      exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
    rw [phi_eq_zero_of_le_abs (by linarith), mul_zero, ENNReal.ofReal_zero]
  · push_neg at hex
    rw [p_eq_zero_of_forall hex, ENNReal.ofReal_zero]
    symm
    have hall : ∀ k : ℕ, ENNReal.ofReal (weight k * phi (x - 4 * (k : ℝ))) = 0 := by
      intro k
      rw [phi_eq_zero_of_le_abs (hex k), mul_zero, ENNReal.ofReal_zero]
    simp [hall]

def mu : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (p x))

lemma isProb_mu : IsProbabilityMeasure mu := by
  constructor
  rw [mu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [ofReal_p_eq_tsum]
  have hmeas : ∀ k : ℕ, AEMeasurable (fun x : ℝ => ENNReal.ofReal (weight k * phi (x - 4 * (k : ℝ)))) volume := by
    intro k
    have hc : Continuous (fun x : ℝ => weight k * phi (x - 4 * (k : ℝ))) :=
      continuous_const.mul (phi_contDiff.continuous.comp (continuous_id.sub continuous_const))
    exact (ENNReal.continuous_ofReal.comp hc).aemeasurable
  rw [lintegral_tsum hmeas]
  have hterm : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (weight k * phi (x - 4 * (k : ℝ))) =
      ENNReal.ofReal (weight k) := by
    intro k
    simp_rw [ENNReal.ofReal_mul (weight_nonneg k)]
    have hmeas_phi : Measurable (fun x : ℝ => ENNReal.ofReal (phi (x - 4 * (k : ℝ)))) :=
      (ENNReal.continuous_ofReal.comp
        (phi_contDiff.continuous.comp (continuous_id.sub continuous_const))).measurable
    rw [lintegral_const_mul (ENNReal.ofReal (weight k)) hmeas_phi]
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (phi x)) (4 * (k : ℝ))]
    rw [← ofReal_integral_eq_lintegral_ofReal phi_integrable (ae_of_all _ phi_nonneg),
      phi_integral, ENNReal.ofReal_one, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg weight_nonneg hasSum_weight.summable,
    hasSum_weight.tsum_eq, ENNReal.ofReal_one]

lemma f_contDiff (s : Finset ℕ) : ContDiff ℝ ∞ (f s) := by
  unfold f
  exact ContDiff.sum (fun k _ => psi_contDiff.comp (contDiff_id.sub contDiff_const))

lemma f_mem_Icc (s : Finset ℕ) (x : ℝ) : f s x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hex : ∃ k ∈ s, |x - 4 * (k : ℝ)| < 1
  · obtain ⟨k, hks, hk⟩ := hex
    have heq : f s x = psi (x - 4 * (k : ℝ)) := by
      unfold f
      refine Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => absurd hks h)
      have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
        by_contra hlt
        exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
      exact psi_eq_zero_of_le_abs (by linarith)
    rw [heq]
    exact ⟨psi_nonneg _, psi_le_one _⟩
  · push_neg at hex
    have heq : f s x = 0 := by
      unfold f
      refine Finset.sum_eq_zero (fun k hks => psi_eq_zero_of_le_abs (hex k hks))
    rw [heq]
    exact ⟨le_rfl, zero_le_one⟩

lemma exists_deriv_f_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s x, |deriv (f s) x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_psi_bound
  refine ⟨M, hM0, fun s x => ?_⟩
  have hderiv : deriv (f s) x = ∑ k ∈ s, deriv psi (x - 4 * (k : ℝ)) := by
    have hdiff : ∀ k ∈ s, DifferentiableAt ℝ (fun y : ℝ => psi (y - 4 * (k : ℝ))) x := fun k _ =>
      (psi_contDiff.differentiable (by simp) _).comp x ((differentiableAt_id).sub_const _)
    unfold f
    rw [deriv_fun_sum hdiff]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact deriv_comp_sub_const psi (4 * (k : ℝ)) x
  rw [hderiv]
  by_cases hex : ∃ k ∈ s, |x - 4 * (k : ℝ)| ≤ 1
  · obtain ⟨k, hks, hk⟩ := hex
    have heq : ∑ j ∈ s, deriv psi (x - 4 * (j : ℝ)) = deriv psi (x - 4 * (k : ℝ)) := by
      refine Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => absurd hks h)
      have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
        by_contra hlt
        exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
      exact deriv_psi_eq_zero_of_lt_abs (by linarith)
    rw [heq]
    exact hM _
  · push_neg at hex
    have heq : ∑ k ∈ s, deriv psi (x - 4 * (k : ℝ)) = 0 :=
      Finset.sum_eq_zero (fun k hks => deriv_psi_eq_zero_of_lt_abs (hex k hks))
    rw [heq, abs_zero]
    exact hM0

lemma f_eq_one_of_mem {s : Finset ℕ} {k : ℕ} {x : ℝ} (hk : k ∈ s)
    (hx : |x - 4 * (k : ℝ)| < 1 / 2) : f s x = 1 := by
  unfold f
  rw [Finset.sum_eq_single k]
  · exact psi_eq_one_of_abs_le hx.le
  · intro j _ hj
    have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
      by_contra hlt
      exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
    exact psi_eq_zero_of_le_abs (by linarith)
  · intro h
    exact absurd hk h

lemma f_eq_zero_of_not_mem {s : Finset ℕ} {k : ℕ} {x : ℝ} (hk : k ∉ s)
    (hx : |x - 4 * (k : ℝ)| < 1 / 2) : f s x = 0 := by
  unfold f
  refine Finset.sum_eq_zero (fun j hjs => ?_)
  have hj : j ≠ k := fun h => hk (h ▸ hjs)
  have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
    by_contra hlt
    exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
  exact psi_eq_zero_of_le_abs (by linarith)

lemma p_mul_f_eq (s : Finset ℕ) (x : ℝ) :
    p x * f s x = ∑ k ∈ s, weight k * phi (x - 4 * (k : ℝ)) := by
  by_cases hex : ∃ k : ℕ, |x - 4 * (k : ℝ)| < 1 / 2
  · obtain ⟨k, hk⟩ := hex
    rw [p_eq_single hk]
    by_cases hks : k ∈ s
    · rw [f_eq_one_of_mem hks hk, mul_one]
      symm
      refine Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => absurd hks h)
      have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
        by_contra hlt
        exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
      rw [phi_eq_zero_of_le_abs (by linarith), mul_zero]
    · rw [f_eq_zero_of_not_mem hks hk, mul_zero]
      symm
      refine Finset.sum_eq_zero (fun j hjs => ?_)
      have hj : j ≠ k := fun h => hks (h ▸ hjs)
      have hxj : 3 / 2 ≤ |x - 4 * (j : ℝ)| := by
        by_contra hlt
        exact hj (unique_center_lt (not_le.mp hlt) (by linarith))
      rw [phi_eq_zero_of_le_abs (by linarith), mul_zero]
  · push_neg at hex
    rw [p_eq_zero_of_forall hex, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [phi_eq_zero_of_le_abs (hex j), mul_zero]

lemma integral_f (s : Finset ℕ) : ∫ y, f s y ∂mu = ∑ k ∈ s, weight k := by
  have hp_meas : Measurable (fun x : ℝ => ENNReal.ofReal (p x)) :=
    (ENNReal.continuous_ofReal.comp p_contDiff.continuous).measurable
  have hp_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < (⊤ : ℝ≥0∞) :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [mu, integral_withDensity_eq_integral_toReal_smul hp_meas hp_lt]
  have hcongr : (fun x : ℝ => (ENNReal.ofReal (p x)).toReal • f s x) =
      (fun x : ℝ => ∑ k ∈ s, weight k * phi (x - 4 * (k : ℝ))) := by
    ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (p_nonneg x), p_mul_f_eq]
  rw [hcongr]
  have hint : ∀ k ∈ s, Integrable (fun x : ℝ => weight k * phi (x - 4 * (k : ℝ))) volume := by
    intro k _
    exact (phi_integrable.comp_sub_right (4 * (k : ℝ))).const_mul (weight k)
  rw [integral_finset_sum s hint]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_const_mul, integral_sub_right_eq_self phi (4 * (k : ℝ)), phi_integral, mul_one]

def activeSet : Set ℝ :=
  ⋃ k : ℕ, Metric.ball (4 * (k : ℝ)) (1 / 2)

lemma measurableSet_activeSet : MeasurableSet activeSet :=
  MeasurableSet.iUnion (fun _ => Metric.isOpen_ball.measurableSet)

lemma mu_activeSet_eq_one : mu activeSet = 1 := by
  haveI : IsProbabilityMeasure mu := isProb_mu
  have hcompl : mu activeSetᶜ = 0 := by
    rw [mu, withDensity_apply _ measurableSet_activeSet.compl]
    have hzero : ∀ x ∈ activeSetᶜ, ENNReal.ofReal (p x) = 0 := by
      intro x hx
      have hall : ∀ k : ℕ, 1 / 2 ≤ |x - 4 * (k : ℝ)| := by
        intro k
        by_contra hlt
        apply hx
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq]
        exact not_le.mp hlt
      rw [p_eq_zero_of_forall hall, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_activeSet.compl hzero, lintegral_zero]
  have hadd := measure_add_measure_compl (μ := mu) measurableSet_activeSet
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

lemma uniformMSE_ge (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((tail n) ^ 2) ≤ uniformMSE mu f n := by
  haveI : IsProbabilityMeasure mu := isProb_mu
  let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => mu)
  let E : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => activeSet)
  have hE_meas : μn E = 1 := by
    rw [Measure.pi_pi]
    simp [mu_activeSet_eq_one]
  have hpt : ∀ x ∈ E, ENNReal.ofReal ((tail n) ^ 2) ≤
      ⨆ s : Finset ℕ,
        ENNReal.ofReal (((∑ i, f s (x i)) / (n : ℝ) - ∫ y, f s y ∂mu) ^ 2) := by
    intro x hx
    have hxi : ∀ i : Fin n, ∃ k : ℕ, |x i - 4 * (k : ℝ)| < 1 / 2 := by
      intro i
      have hi := hx i (Set.mem_univ i)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
      rw [Metric.mem_ball, Real.dist_eq] at hk
      exact ⟨k, hk⟩
    choose k hk using hxi
    let s : Finset ℕ := Finset.univ.image k
    refine le_iSup_of_le s ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_f : ∑ i : Fin n, f s (x i) = (n : ℝ) := by
      have h1 : ∀ i : Fin n, f s (x i) = 1 := fun i =>
        f_eq_one_of_mem (Finset.mem_image_of_mem k (Finset.mem_univ i)) (hk i)
      simp [h1]
    have hmean : (∑ i : Fin n, f s (x i)) / (n : ℝ) = 1 := by
      rw [hsum_f, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    have hcard : s.card ≤ n := by
      calc s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    have hint_le : ∫ y, f s y ∂mu ≤ 1 - tail n := by
      rw [integral_f s, ← sum_range_weight n]
      exact sum_weight_le_sum_range s n hcard
    have hdiff : tail n ≤ (∑ i : Fin n, f s (x i)) / (n : ℝ) - ∫ y, f s y ∂mu := by
      rw [hmean]
      linarith
    exact pow_le_pow_left₀ (tail_pos n).le hdiff 2
  calc ENNReal.ofReal ((tail n) ^ 2)
      = ENNReal.ofReal ((tail n) ^ 2) * μn E := by rw [hE_meas, mul_one]
    _ = ∫⁻ _x in E, ENNReal.ofReal ((tail n) ^ 2) ∂μn := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ x in E,
          (⨆ s : Finset ℕ,
            ENNReal.ofReal (((∑ i, f s (x i)) / (n : ℝ) - ∫ y, f s y ∂mu) ^ 2)) ∂μn :=
        setLIntegral_mono' (MeasurableSet.univ_pi (fun _ => measurableSet_activeSet)) hpt
    _ ≤ uniformMSE mu f n := setLIntegral_le_lintegral E _

end

end OMA.P_mo_245300

theorem OMA.solution : type_of% @OMA.S_mo_245300.main := by
  refine ⟨OMA.P_mo_245300.p, OMA.P_mo_245300.f,
    OMA.P_mo_245300.p_contDiff, OMA.P_mo_245300.p_nonneg,
    OMA.P_mo_245300.isProb_mu, OMA.P_mo_245300.f_contDiff,
    OMA.P_mo_245300.f_mem_Icc, OMA.P_mo_245300.exists_deriv_f_bound, ?_⟩
  intro a C ha hC N
  obtain ⟨n, hNn, hn, hlt⟩ := OMA.P_mo_245300.exists_tail_sq_gt a C ha hC N
  refine ⟨n, hNn, hn, ?_⟩
  have hpos : 0 < (OMA.P_mo_245300.tail n) ^ 2 :=
    pow_pos (OMA.P_mo_245300.tail_pos n) 2
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt)
    (OMA.P_mo_245300.uniformMSE_ge n hn)
