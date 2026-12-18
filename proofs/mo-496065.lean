import OMAStatements.S_mo_496065

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

open Set Filter FormalMultilinearSeries
open scoped Topology BigOperators ENNReal

namespace OMA.P496065

open OMA.S_mo_496065

noncomputable section

private abbrev coeff (l v : ℝ) (n : ℕ) :=
  ordinaryHypergeometricCoefficient (-v) (2 * l + v) (l + 1 / 2) n

private abbrev hg (l v : ℝ) : ℝ → ℝ :=
  ordinaryHypergeometric (-v) (2 * l + v) (l + 1 / 2)

private abbrev ps (l v : ℝ) := ordinaryHypergeometricSeries ℝ (-v) (2 * l + v) (l + 1 / 2)

private lemma ps_radius (l v : ℝ) : 1 ≤ (ps l v).radius := by
  by_cases h : ∀ n : ℕ, (n : ℝ) ≠ -(-v) ∧ (n : ℝ) ≠ -(2 * l + v) ∧
      (n : ℝ) ≠ -(l + 1 / 2)
  · rw [show (ps l v).radius = 1 from ordinaryHypergeometricSeries_radius_eq_one _ _ _ _ h]
  · push Not at h
    obtain ⟨n, hn⟩ := h
    have he : (n : ℝ) = -(-v) ∨ (n : ℝ) = -(2 * l + v) ∨
        (n : ℝ) = -(l + 1 / 2) := by tauto
    rcases he with hn' | hn' | hn'
    · have h' : -v = -(n : ℝ) := by linarith [hn']
      unfold ps
      rw [h', ordinaryHypergeometric_radius_top_of_neg_nat₁]
      exact le_top
    · have h' : 2 * l + v = -(n : ℝ) := by linarith [hn']
      unfold ps
      rw [h', ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    · have h' : l + 1 / 2 = -(n : ℝ) := by linarith [hn']
      unfold ps
      rw [h', ordinaryHypergeometric_radius_top_of_neg_nat₃]
      exact le_top

private lemma sum_hasSeries {l v z : ℝ} (hz : |z| < 1) :
    z ∈ Metric.eball (0 : ℝ) (ps l v).radius := by
  apply Metric.eball_subset_eball (ps_radius l v)
  simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hz

private lemma ps_coeff (l v : ℝ) (n : ℕ) : (ps l v).coeff n = coeff l v n :=
  coeff_ofScalars

private lemma hg_series (l v : ℝ) :
    HasFPowerSeriesOnBall (hg l v) (ps l v) 0 (ps l v).radius :=
  (ps l v).hasFPowerSeriesOnBall (zero_lt_one.trans_le (ps_radius l v))

private lemma hg_analytic {l v z : ℝ} (hz : z ∈ Metric.eball (0 : ℝ) (ps l v).radius) : AnalyticAt ℝ (hg l v) z :=
  (hg_series l v).analyticAt_of_mem hz

private abbrev scalarDerivSeries (p : FormalMultilinearSeries ℝ ℝ ℝ) :=
  ((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries p.derivSeries

private lemma scalarDerivSeries_coeff (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) :
    (scalarDerivSeries p).coeff n = ((n : ℝ) + 1) * p.coeff (n + 1) := by
  change p.derivSeries.coeff n 1 = _
  rw [derivSeries_coeff_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma scalar_deriv_series {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall f p 0 r) :
    HasFPowerSeriesOnBall (deriv f) (scalarDerivSeries p) 0 r :=
  ((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).comp_hasFPowerSeriesOnBall h.fderiv

private lemma scalar_sum {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall f p 0 r) {z : ℝ}
    (hz : z ∈ Metric.eball (0 : ℝ) r) :
    HasSum (fun n : ℕ => p.coeff n * z ^ n) (f z) := by
  simpa only [zero_add, apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using h.hasSum hz

private lemma sum_coeff {l v z : ℝ} (hz : z ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    HasSum (fun n : ℕ => coeff l v n * z ^ n) (hg l v z) := by
  simpa only [ps_coeff] using scalar_sum (hg_series l v) hz

private lemma sum_deriv {l v z : ℝ} (hz : z ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * coeff l v (n + 1) * z ^ n)
      (deriv (hg l v) z) := by
  simpa only [scalarDerivSeries_coeff, ps_coeff] using
    scalar_sum (scalar_deriv_series (hg_series l v)) hz

private lemma sum_deriv2 {l v z : ℝ} (hz : z ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (n + 2) * coeff l v (n + 2) * z ^ n)
      (deriv (deriv (hg l v)) z) := by
  simpa only [scalarDerivSeries_coeff, ps_coeff, Nat.cast_add, Nat.cast_one, ← mul_assoc,
    add_assoc, one_add_one_eq_two] using
    scalar_sum (scalar_deriv_series (scalar_deriv_series (hg_series l v))) hz

private lemma poch_pos {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma coeff_succ {l v : ℝ} (hl : 0 ≤ l) (n : ℕ) :
    ((n : ℝ) + (l + 1 / 2)) * (n + 1) * coeff l v (n + 1) =
      ((n : ℝ) - v) * (n + (2 * l + v)) * coeff l v n := by
  have h1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2 := (poch_pos (show 0 < l + 1 / 2 by linarith) n).ne'
  have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h4 : l + 1 / 2 + (n : ℝ) ≠ 0 := by positivity
  unfold coeff ordinaryHypergeometricCoefficient
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ascPochhammer_succ_eval]
  field_simp
  ring

private lemma hasSum_shift_mul {a : ℕ → ℝ} {z S : ℝ}
    (h : HasSum (fun n : ℕ => a (n + 1) * z ^ n) S) :
    HasSum (fun n : ℕ => (if n = 0 then 0 else a n) * z ^ n) (z * S) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero, Nat.add_one_ne_zero,
    if_false, pow_succ]
  exact (h.mul_left z).congr_fun fun n => by ring

-- The coefficient recurrence gives the hypergeometric differential equation.
private lemma hg_ode {l v z : ℝ} (hl : 0 ≤ l)
    (hz : z ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    z * (1 - z) * deriv (deriv (hg l v)) z +
      (l + 1 / 2 - (2 * l + 1) * z) * deriv (hg l v) z +
      v * (2 * l + v) * hg l v z = 0 := by
  have hd := sum_deriv hz
  have hd2 := sum_deriv2 hz
  have h₁ : HasSum (fun n : ℕ => (n : ℝ) * (n + 1) * coeff l v (n + 1) * z ^ n)
      (z * deriv (deriv (hg l v)) z) := by
    refine (hasSum_shift_mul (a := fun n => (n : ℝ) * (n + 1) * coeff l v (n + 1)) ?_).congr_fun ?_
    · simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hd2
    · intro n
      split_ifs with h
      · simp [h]
      · rfl
  have h₂ : HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * coeff l v n * z ^ n)
      (z * (z * deriv (deriv (hg l v)) z)) := by
    refine (hasSum_shift_mul (a := fun n => (n : ℝ) * (n - 1) * coeff l v n) ?_).congr_fun ?_
    · refine h₁.congr_fun fun n => ?_
      push_cast
      ring
    · intro n
      split_ifs with h
      · simp [h]
      · rfl
  have h₃ : HasSum (fun n : ℕ => (n : ℝ) * coeff l v n * z ^ n) (z * deriv (hg l v) z) := by
    refine (hasSum_shift_mul (a := fun n => (n : ℝ) * coeff l v n) ?_).congr_fun ?_
    · simpa only [Nat.cast_add, Nat.cast_one] using hd
    · intro n
      split_ifs with h
      · simp [h]
      · rfl
  have hs := (((h₁.add (hd.mul_left (l + 1 / 2))).sub h₂).sub
    (h₃.mul_left (2 * l + 1))).add ((sum_coeff hz).mul_left (v * (2 * l + v)))
  have hzsum := hs.congr_fun (g := fun _ => (0 : ℝ)) fun n => by
    have hc := congrArg (fun r : ℝ => r * z ^ n) (coeff_succ (v := v) hl n)
    linear_combination -hc
  have h := hzsum.unique (hasSum_zero (β := ℕ) (α := ℝ))
  linear_combination h

private lemma coeff_zero (l v : ℝ) : coeff l v 0 = 1 := by simp [coeff, ordinaryHypergeometricCoefficient]

-- After index `2 * m`, the coefficients have a fixed negative sign.
private lemma coeff_tail_neg {l v : ℝ} (hl : 0 ≤ l) (m : ℕ)
    (hv₁ : 2 * (m : ℝ) < v) (hv₂ : v < 2 * (m : ℝ) + 1) :
    ∀ n : ℕ, 2 * m + 1 ≤ n → coeff l v n < 0 := by
  have hv : 0 < v := lt_of_le_of_lt (by positivity) hv₁
  have hfirst (n : ℕ) (hn : n ≤ 2 * m + 1) : 0 < (-1 : ℝ) ^ n * coeff l v n := by
    induction n with
    | zero => simp [coeff_zero]
    | succ n ih =>
      have hn' : n ≤ 2 * m := by omega
      have hnv : (n : ℝ) < v := (by exact_mod_cast hn' : (n : ℝ) ≤ 2 * (m : ℝ)).trans_lt hv₁
      have hpos : 0 < ((n : ℝ) + (l + 1 / 2)) * (n + 1) := by positivity
      have h := coeff_succ (v := v) hl n
      apply pos_of_mul_pos_left (b := ((n : ℝ) + (l + 1 / 2)) * (n + 1)) ?_ hpos.le
      have he :
          (-1 : ℝ) ^ (n + 1) * coeff l v (n + 1) * (((n : ℝ) + (l + 1 / 2)) * (n + 1)) =
            ((-1 : ℝ) ^ n * coeff l v n) * (v - n) * (n + (2 * l + v)) := by
        rw [pow_succ]
        linear_combination -((-1 : ℝ) ^ n) * h
      rw [he]
      exact mul_pos (mul_pos (ih (by omega)) (sub_pos.mpr hnv)) (by positivity)
  have hstart := hfirst (2 * m + 1) le_rfl
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow, neg_one_mul] at hstart
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact neg_pos.mp hstart
  | succ n hn ih =>
    have hnv : v < (n : ℝ) := hv₂.trans_le (by exact_mod_cast hn)
    have hpos : 0 < ((n : ℝ) + (l + 1 / 2)) * (n + 1) := by positivity
    have hneg : ((n : ℝ) + (l + 1 / 2)) * (n + 1) * coeff l v (n + 1) < 0 := by
      rw [coeff_succ hl]
      exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hnv) (by positivity)) ih
    exact neg_of_mul_neg_right hneg hpos.le

-- The differentiated tail is bounded above by a negative multiple of the logarithm series coefficients.
private lemma hg_deriv_neg_near_one {l v : ℝ} (hl : 0 ≤ l) (m : ℕ)
    (hv₁ : 2 * (m : ℝ) < v) (hv₂ : v < 2 * (m : ℝ) + 1)
    {t : ℝ} (ht : t < 1) :
    ∃ z ∈ Ioo (max t 0) 1, deriv (hg l v) z < 0 := by
  let K := v * (2 * l + v)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (K + 1))
  let N := max N₀ (2 * m + 1)
  have hNm : 2 * m + 1 ≤ N := le_max_right _ _
  let d := fun n : ℕ => ((n : ℝ) + 1) * coeff l v (n + 1)
  let r := fun n : ℕ => -(((n : ℝ) + 1) * d n)
  have hnc (n : ℕ) (hn : N ≤ n) : coeff l v (n + 1) < 0 :=
    coeff_tail_neg hl m hv₁ hv₂ _ (hNm.trans (hn.trans (Nat.le_succ n)))
  have hr_mono (n : ℕ) (hn : N ≤ n) : r n ≤ r (n + 1) := by
    let u : ℝ := (n : ℝ) + 1
    have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hNu : 2 * (K + 1) ≤ u := by
      have h : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_left N₀ (2 * m + 1)).trans hn
      dsimp [u]
      linarith
    have hK : 0 ≤ K := by
      have hv : 0 ≤ v := le_of_lt (lt_of_le_of_lt (by positivity) hv₁)
      dsimp [K]
      positivity
    have hpoly : u ^ 2 * (u + (l + 1 / 2)) ≤ (u + 1) * (u - v) * (u + (2 * l + v)) := by
      have he₁ := mul_nonneg (show 0 ≤ u / 2 - (K + 1) by linarith) (show 0 ≤ u by linarith)
      have he₂ : 0 ≤ u - K := by linarith
      have he₃ := mul_nonneg hl (sq_nonneg u)
      have he₄ := mul_nonneg hl (show 0 ≤ u by linarith)
      have heq : (u + 1) * (u - v) * (u + (2 * l + v)) - u ^ 2 * (u + (l + 1 / 2)) =
          (l + 1 / 2) * u ^ 2 + (2 * l - K) * u - K := by dsimp [K]; ring
      nlinarith only [he₁, he₂, he₃, he₄, heq]
    have hc := coeff_succ (v := v) hl (n + 1)
    push_cast at hc
    change (u + (l + 1 / 2)) * (u + 1) * coeff l v (n + 2) =
      (u - v) * (u + (2 * l + v)) * coeff l v (n + 1) at hc
    have hu' : 0 < u + (l + 1 / 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (neg_nonneg.mpr (hnc n hn).le)
    apply (mul_le_mul_iff_right₀ hu').1
    dsimp only [r, d]
    push_cast
    change (u + (l + 1 / 2)) * -(u * (u * coeff l v (n + 1))) ≤
      (u + (l + 1 / 2)) * -((u + 1) * ((u + 1) * coeff l v (n + 2)))
    linear_combination hmul + (u + 1) * hc
  let c := r N
  have hc : 0 < c := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (by positivity) (hnc N le_rfl)))
  have hd (n : ℕ) (hn : N ≤ n) : d n + c / (n + 1) ≤ 0 := by
    have hr : r N ≤ r n := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (hr_mono n hn)
    have hn' : 0 < (n : ℝ) + 1 := by positivity
    apply (mul_le_mul_iff_right₀ hn').1
    rw [mul_zero, mul_add, mul_div_cancel₀ _ hn'.ne']
    change c ≤ -(((n : ℝ) + 1) * d n) at hr
    linarith only [hr]
  let M := ∑ n ∈ Finset.range N, |d n + c / (n + 1)|
  let s := max (M / c) (-Real.log (1 - max t 0)) + 1
  let z := 1 - Real.exp (-s)
  have ht' : 0 < 1 - max t 0 := sub_pos.mpr (max_lt ht zero_lt_one)
  have hst : -s < Real.log (1 - max t 0) := by
    dsimp [s]
    linarith [le_max_right (M / c) (-Real.log (1 - max t 0))]
  have hzlo : max t 0 < z := by
    have h := Real.exp_lt_exp.mpr hst
    rw [Real.exp_log ht'] at h
    dsimp [z]
    linarith
  have hzpos : 0 < z := (le_max_right t 0).trans_lt hzlo
  have hzone : z < 1 := sub_lt_self _ (Real.exp_pos _)
  have hzser := sum_hasSeries (l := l) (v := v) (show |z| < 1 by rw [abs_of_pos hzpos]; exact hzone)
  have hs₁ := (sum_deriv hzser).mul_left z
  have hs₂ := (Real.hasSum_pow_div_log_of_abs_lt_one (show |z| < 1 by simpa [abs_of_pos hzpos])).mul_left c
  have hsum : HasSum (fun n : ℕ => (d n + c / (n + 1)) * z ^ (n + 1))
      (z * deriv (hg l v) z + c * -Real.log (1 - z)) := by
    refine (hs₁.add hs₂).congr_fun fun n => ?_
    dsimp only [d]
    rw [pow_succ]
    ring
  have hle : z * deriv (hg l v) z + c * -Real.log (1 - z) ≤ M := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N]
    have htail : (∑' n : ℕ, (d (n + N) + c / ((n + N : ℕ) + 1)) * z ^ (n + N + 1)) ≤ 0 := by
      apply tsum_nonpos
      intro n
      exact mul_nonpos_of_nonpos_of_nonneg (by simpa only [Nat.cast_add] using hd (n + N) (by omega))
        (pow_nonneg hzpos.le _)
    have hprefix : (∑ n ∈ Finset.range N, (d n + c / (n + 1)) * z ^ (n + 1)) ≤ M := by
      apply Finset.sum_le_sum
      intro n _
      calc
        _ ≤ |d n + c / (n + 1)| * z ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hzpos.le _)
        _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hzpos.le hzone.le)
    push_cast at htail ⊢
    linarith
  have hlog : Real.log (1 - z) = -s := by simp [z, Real.log_exp]
  have hMs : M < c * s := by
    have h := le_max_left (M / c) (-Real.log (1 - max t 0))
    have hh : M / c < s := by dsimp [s]; linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hc).1 hh
  refine ⟨z, ⟨hzlo, hzone⟩, neg_of_mul_neg_right ?_ hzpos.le⟩
  rw [hlog, neg_neg] at hle
  linarith


section
open Real

private lemma monotone_of_hasDeriv {a b : ℝ} {f d : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ d t) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    exact hn t ht

private lemma const_of_hasDeriv {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : f s = f t := by
  have hm := monotone_of_hasDeriv (d := fun _ => 0) hc hd (fun _ _ => le_rfl)
  have hn := monotone_of_hasDeriv (f := fun t => -f t) (d := fun _ => 0) hc.neg
    (fun z hz => by simpa using (hd z hz).fun_neg) (fun _ _ => le_rfl)
  rcases le_total s t with h | h
  · exact le_antisymm (hm hs ht h) (by linarith [hn hs ht h])
  · exact (le_antisymm (hm ht hs h) (by linarith [hn ht hs h])).symm

private lemma positive_of_crossings {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (ha : 0 < f a)
    (hd : ∀ t ∈ Ioc a b, f t = 0 → 0 < deriv f t) : 0 < f b := by
  by_contra! hb
  let Z := Icc a b ∩ f ⁻¹' ({0} : Set ℝ)
  have hZ : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hne : Z.Nonempty := by
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hab hc (show 0 ∈ Icc (f b) (f a) from ⟨hb, ha.le⟩)
    exact ⟨x, hx, he⟩
  obtain ⟨x, hx, hxmin⟩ := hZ.exists_isLeast hne
  have hx0 : f x = 0 := hx.2
  have hax : a < x := lt_of_le_of_ne hx.1.1 (by rintro rfl; linarith)
  have H := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd x ⟨hax, hx.1.2⟩ hx0) hx0
  have HI : Ioo a x ∈ 𝓝[<] x := by rw [← nhdsWithin_Ioo_eq_nhdsLT hax]; exact self_mem_nhdsWithin
  obtain ⟨u, hsu, hu⟩ := ((H.filter_mono nhdsWithin_le_nhds).and HI).exists
  have hfu : f u < 0 :=
    sign_eq_neg_one_iff.mp (hsu.trans (sign_eq_neg_one_iff.mpr (sub_neg.mpr hu.2)))
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hu.1.le
    (hc.mono (Icc_subset_Icc_right (hu.2.le.trans hx.1.2)))
    (show 0 ∈ Icc (f u) (f a) from ⟨hfu.le, ha.le⟩)
  exact (not_lt_of_ge (hxmin (show v ∈ Z from ⟨⟨hv.1, hv.2.trans (hu.2.le.trans hx.1.2)⟩, he⟩)))
    (hv.2.trans_lt hu.2)

private lemma negative_crossings {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hb : 0 < f b)
    (hd : ∀ t ∈ Ico a b, f t = 0 → deriv f t < 0) : 0 < f a := by
  let g := fun t : ℝ => f (-t)
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := positive_of_crossings (f := g) (show -b ≤ -a by linarith)
    (hc.comp continuous_neg.continuousOn hm) (by simpa [g] using hb) ?_
  · simpa [g] using h
  · intro t ht he
    have hm' : -t ∈ Ico a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hneg := hd (-t) hm' he
    have hdiff := (differentiableAt_of_deriv_ne_zero hneg.ne).hasDerivAt
    have heq := (hdiff.comp t (hasDerivAt_neg' t)).deriv
    change 0 < deriv (f ∘ Neg.neg) t
    rw [heq]
    linarith

private abbrev damping (l t : ℝ) := 2 * l * cos t / sin t

private lemma damping_deriv (l : ℝ) {t : ℝ} (hs : sin t ≠ 0) :
    HasDerivAt (damping l) (-(2 * l) / sin t ^ 2) t := by
  convert! ((Real.hasDerivAt_cos t).const_mul (2 * l)).div (Real.hasDerivAt_sin t) hs using 1
  apply (div_left_inj' (pow_ne_zero _ hs)).2
  nlinarith [congrArg (fun x : ℝ => 2 * l * x) (Real.cos_sq_add_sin_sq t)]

private lemma damping_neg (l t : ℝ) : damping l (π - t) = - damping l t := by
  simp [damping, Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, neg_div]

private lemma damping_anti {l : ℝ} (hl : 0 ≤ l) : AntitoneOn (damping l) (Ioo 0 π) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) :=
    damping_deriv l (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro t ht
    rw [(hd t ht).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private abbrev energy (y p : ℝ → ℝ) (t : ℝ) := y t ^ 2 + p t ^ 2
private abbrev angleSpeed (y p dp : ℝ → ℝ) (k t : ℝ) :=
  (y t * dp t + k * p t ^ 2) / energy y p t

private lemma energy_deriv {y p : ℝ → ℝ} {k d t : ℝ}
    (hy : HasDerivAt y (-k * p t) t) (hp : HasDerivAt p d t) :
    HasDerivAt (energy y p) (2 * (y t * (-k * p t) + p t * d)) t := by
  convert! (hy.pow 2).add (hp.pow 2) using 1
  ring

private lemma polar_deriv {y p dp : ℝ → ℝ} {k t : ℝ}
    (hy : HasDerivAt y (-k * p t) t) (hp : HasDerivAt p (dp t) t)
    (he : 0 < energy y p t) :
    HasDerivAt (fun x => y x / √(energy y p x))
      (-angleSpeed y p dp k t * (p t / √(energy y p t))) t ∧
    HasDerivAt (fun x => p x / √(energy y p x))
      (angleSpeed y p dp k t * (y t / √(energy y p t))) t := by
  have hrp := Real.sqrt_pos.2 he
  have hrs := Real.sq_sqrt he.le
  have he' : HasDerivAt (fun x => √(energy y p x))
      ((y t * (-k * p t) + p t * dp t) / √(energy y p t)) t := by
    convert! (Real.hasDerivAt_sqrt he.ne').comp t (energy_deriv hy hp) using 1
    field_simp
  constructor
  · convert! hy.div he' hrp.ne' using 1
    unfold angleSpeed
    field_simp
    rw [hrs]; ring
  · convert! hp.div he' hrp.ne' using 1
    unfold angleSpeed
    field_simp
    rw [hrs]; ring

private lemma sinpow_deriv {a t : ℝ} (ht : t ∈ Ioo 0 π) :
    HasDerivAt (fun s => sin s ^ a) ((a * cos t / sin t) * sin t ^ a) t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  convert! (Real.hasDerivAt_sin t).rpow_const (p := a) (.inl hs.ne') using 1
  rw [Real.rpow_sub_one hs.ne']
  ring

private lemma phase_representation {y p dp : ℝ → ℝ} {k b : ℝ}
    (hb : 0 < b) (h0 : y 0 = 1) (hp0 : p 0 = 0)
    (hy : ∀ t ∈ Icc 0 b, HasDerivAt y (-k * p t) t)
    (hp : ∀ t ∈ Icc 0 b, HasDerivAt p (dp t) t)
    (hdp : ContinuousOn dp (Icc 0 b))
    (he : ∀ t ∈ Icc 0 b, 0 < energy y p t) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContinuousOn φ (Icc 0 b) ∧
      (∀ t ∈ Ioo 0 b, HasDerivAt φ (angleSpeed y p dp k t) t) ∧
      ∀ t ∈ Icc 0 b, y t / √(energy y p t) = cos (φ t) ∧
        p t / √(energy y p t) = sin (φ t) := by
  let A := angleSpeed y p dp k
  let C := fun t => y t / √(energy y p t)
  let S := fun t => p t / √(energy y p t)
  have hyc : ContinuousOn y (Icc 0 b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc 0 b) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have hec : ContinuousOn (energy y p) (Icc 0 b) := (hyc.pow 2).add (hpc.pow 2)
  have hAc : ContinuousOn A (Icc 0 b) :=
    ((hyc.mul hdp).add ((hpc.pow 2).const_mul k)).div hec (fun t ht => (he t ht).ne')
  have hCc : ContinuousOn C (Icc 0 b) :=
    hyc.div (Real.continuous_sqrt.comp_continuousOn hec) (fun t ht => (Real.sqrt_pos.2 (he t ht)).ne')
  have hSc : ContinuousOn S (Icc 0 b) :=
    hpc.div (Real.continuous_sqrt.comp_continuousOn hec) (fun t ht => (Real.sqrt_pos.2 (he t ht)).ne')
  let φ := fun t : ℝ => ∫ s in (0 : ℝ)..t, A s
  have hint : ∀ t ∈ Icc 0 b, IntervalIntegrable A MeasureTheory.volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hAc.mono (Icc_subset_Icc_right ht.2)
  have hφc : ContinuousOn φ (Icc 0 b) := by
    simpa [φ, uIcc_of_le hb.le] using intervalIntegral.continuousOn_primitive_interval' (hint b ⟨hb.le, le_rfl⟩) left_mem_uIcc
  have hφd : ∀ t ∈ Ioo 0 b, HasDerivAt φ (A t) t := by
    intro t ht
    have hAc' := hAc.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := b))
    exact intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht))
      (hAc'.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hAc'.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hφ0 : φ 0 = 0 := by simp [φ]
  refine ⟨φ, hφ0, hφc, hφd, fun t ht => ?_⟩
  let U := fun t => C t * cos (φ t) + S t * sin (φ t)
  let V := fun t => S t * cos (φ t) - C t * sin (φ t)
  have hcos := continuous_cos.comp_continuousOn hφc
  have hsin := continuous_sin.comp_continuousOn hφc
  have hu : U t = 1 := by
    have hu' (s : ℝ) (hs : s ∈ Ioo 0 b) : HasDerivAt U 0 s := by
      have hsc := Ioo_subset_Icc_self hs
      obtain ⟨hC, hS⟩ := polar_deriv (hy s hsc) (hp s hsc) (he s hsc)
      convert! (hC.mul (hφd s hs).cos).add (hS.mul (hφd s hs).sin) using 1
      ring
    have hU : ContinuousOn U (Icc 0 b) := (hCc.mul hcos).add (hSc.mul hsin)
    rw [const_of_hasDeriv hU hu' ht ⟨le_rfl, hb.le⟩]
    simp [U, C, S, hφ0, energy, h0, hp0]
  have hv : V t = 0 := by
    have hv' (s : ℝ) (hs : s ∈ Ioo 0 b) : HasDerivAt V 0 s := by
      have hsc := Ioo_subset_Icc_self hs
      obtain ⟨hC, hS⟩ := polar_deriv (hy s hsc) (hp s hsc) (he s hsc)
      convert! (hS.mul (hφd s hs).cos).sub (hC.mul (hφd s hs).sin) using 1
      ring
    have hV : ContinuousOn V (Icc 0 b) := (hSc.mul hcos).sub (hCc.mul hsin)
    rw [const_of_hasDeriv hV hv' ht ⟨le_rfl, hb.le⟩]
    simp [V, C, S, hφ0, hp0]
  change C t = cos (φ t) ∧ S t = sin (φ t)
  dsimp only [U] at hu
  dsimp only [V] at hv
  have hh := Real.cos_sq_add_sin_sq (φ t)
  constructor
  · linear_combination cos (φ t) * hu - sin (φ t) * hv - C t * hh
  · linear_combination sin (φ t) * hu + cos (φ t) * hv - S t * hh

private lemma energy_pos {l k b : ℝ} (hl : 0 ≤ l) (hb : 0 < b) (hbπ : b ≤ π)
    {y p dp : ℝ → ℝ} (h0 : y 0 = 1)
    (hy : ∀ t ∈ Icc 0 b, HasDerivAt y (-k * p t) t)
    (hp : ∀ t ∈ Icc 0 b, HasDerivAt p (dp t) t)
    (hode : ∀ t ∈ Icc 0 b, t ∈ Ioo 0 π → dp t = k * y t - damping l t * p t) :
    ∀ t ∈ Icc 0 b, 0 < energy y p t := by
  let E := energy y p
  have hc : ContinuousOn E (Icc 0 b) := fun t ht =>
    (energy_deriv (hy t ht) (hp t ht)).continuousAt.continuousWithinAt
  have hE0 : 0 < E 0 := by simp [E, h0, add_pos_of_pos_of_nonneg, sq_nonneg]
  have hEd (s : ℝ) (hs : s ∈ Icc 0 b) (hsπ : s ∈ Ioo 0 π) :
      HasDerivAt E (-2 * damping l s * p s ^ 2) s := by
    convert! energy_deriv (hy s hs) (hp s hs) using 1
    rw [hode s hs hsπ]
    ring
  have hnear (T : ℝ) (hT : 0 < T) (hTb : T ≤ b) (hTm : T ≤ π / 2) : 0 < E T := by
    have hE : ContinuousAt E 0 := (energy_deriv (hy 0 ⟨le_rfl, hb.le⟩)
      (hp 0 ⟨le_rfl, hb.le⟩)).continuousAt
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < E s :=
      ((hE.eventually (eventually_gt_nhds hE0))).filter_mono nhdsWithin_le_nhds
    have hmem : Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
      exact self_mem_nhdsWithin
    obtain ⟨a, haE, ha⟩ := (hev.and hmem).exists
    let W := fun s => sin s ^ (4 * l) * E s
    have hm : MonotoneOn W (Icc a T) := by
      apply monotone_of_hasDeriv (d := fun s => sin s ^ (4 * l) * (2 * damping l s) * y s ^ 2)
      · exact (((Real.continuous_rpow_const (by positivity)).comp continuous_sin).continuousOn.mul
          (hc.mono (Icc_subset_Icc ha.1.le hTb)))
      · intro s hs
        have hsπ : s ∈ Ioo 0 π := ⟨ha.1.trans hs.1, by linarith [hs.2, hTm, Real.pi_pos]⟩
        have hsc : s ∈ Icc 0 b := ⟨hsπ.1.le, hs.2.le.trans hTb⟩
        convert! (sinpow_deriv (a := 4 * l) hsπ).mul (hEd s hsc hsπ) using 1
        unfold E energy damping
        ring
      · intro s hs
        have hsin := sin_pos_of_pos_of_lt_pi (ha.1.trans hs.1)
          (show s < π by linarith [hs.2, hTm, Real.pi_pos])
        have hcos := cos_nonneg_of_mem_Icc (show s ∈ Icc (-(π / 2)) (π / 2) from
          ⟨by linarith [ha.1, hs.1, Real.pi_pos], hs.2.le.trans hTm⟩)
        positivity
    have hWa : 0 < W a := mul_pos
      (Real.rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, hTm, Real.pi_pos])) _)
      haE
    have hWT := hWa.trans_le (hm ⟨le_rfl, ha.2.le⟩ ⟨ha.2.le, le_rfl⟩ ha.2.le)
    exact pos_of_mul_pos_right hWT
      (Real.rpow_nonneg (sin_pos_of_pos_of_lt_pi hT (by linarith [hTm, Real.pi_pos])).le _)
  intro t ht
  rcases ht.1.eq_or_lt with he | htp
  · simpa [← he] using hE0
  by_cases hm : t ≤ π / 2
  · exact hnear t htp ht.2 hm
  have hmb : π / 2 ≤ b := (lt_of_not_ge hm).le.trans ht.2
  have hstart := hnear (π / 2) (by linarith [Real.pi_pos]) hmb le_rfl
  have hmono : MonotoneOn E (Icc (π / 2) b) := by
    apply monotone_of_hasDeriv (d := fun s => -2 * damping l s * p s ^ 2)
      (hc.mono (Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl))
    · intro s hs
      exact hEd s ⟨by linarith [hs.1, Real.pi_pos], hs.2.le⟩
        ⟨by linarith [hs.1, Real.pi_pos], hs.2.trans_le hbπ⟩
    · intro s hs
      have hcos := cos_neg_of_pi_div_two_lt_of_lt hs.1
        (by linarith [hs.2, hbπ, Real.pi_pos])
      have hsin := sin_pos_of_pos_of_lt_pi (by linarith [hs.1, Real.pi_pos]) (hs.2.trans_le hbπ)
      have hd : damping l s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos.le) hsin.le
      exact mul_nonneg (by linarith) (sq_nonneg _)
  exact hstart.trans_le (hmono ⟨le_rfl, hmb⟩ ⟨le_of_not_ge hm, ht.2⟩ (le_of_not_ge hm))

private lemma phase_order {l k b : ℝ} (hl : 0 ≤ l) (hk : 0 < k) (hb : 0 < b) (hbπ : b ≤ π)
    {φ A : ℝ → ℝ} (hφc : ContinuousOn φ (Icc 0 b))
    (hφd : ∀ t ∈ Ioo 0 b, HasDerivAt φ (A t) t)
    (hAc : ContinuousOn A (Icc 0 b)) (hA0 : 0 < A 0) (hAb : 0 < A b)
    (hAf : ∀ t ∈ Ioo 0 b, A t = k - damping l t * (sin (φ t) * cos (φ t))) :
    (∀ t ∈ Ioo 0 b, 0 < A t) ∧ StrictMonoOn φ (Icc 0 b) := by
  have hzero (s : ℝ) (hs : s ∈ Ioo 0 b) (hz : A s = 0) :
      HasDerivAt A (2 * l / sin s ^ 2 * (sin (φ s) * cos (φ s))) s := by
    have hd := damping_deriv l (sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans_le hbπ)).ne'
    have hφ := hφd s hs
    have hh := (hasDerivAt_const s k).sub (hd.mul (hφ.sin.mul hφ.cos))
    have hEq : EqOn A (fun t => k - damping l t * (sin (φ t) * cos (φ t))) (Ioo 0 b) := hAf
    have hh' := hh.congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs))
    simpa [hz, neg_div, neg_mul] using hh'
  have hpositive (t : ℝ) (ht : t ∈ Ioo 0 b) : 0 < A t := by
    by_cases hlt : t ≤ π / 2
    · apply positive_of_crossings ht.1.le (hAc.mono (Icc_subset_Icc_right ht.2.le)) hA0
      intro s hs hz
      have hs' : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hsin := sin_pos_of_pos_of_lt_pi hs.1 (hs'.2.trans_le hbπ)
      have hcos := cos_nonneg_of_mem_Icc (show s ∈ Icc (-(π / 2)) (π / 2) from
        ⟨by linarith [hs.1, Real.pi_pos], hs.2.trans hlt⟩)
      have hprod : 0 < damping l s * (sin (φ s) * cos (φ s)) := by
        linarith [hAf s hs']
      have hq : 0 ≤ damping l s := by positivity
      have hqp : 0 < damping l s := lt_of_le_of_ne hq (by rintro he; simp [← he] at hprod)
      have hl' : 0 < l := lt_of_le_of_ne hl (by rintro he; simp [damping, ← he] at hqp)
      rw [(hzero s hs' hz).deriv]
      exact mul_pos (by positivity) (pos_of_mul_pos_right hprod hq)
    · apply negative_crossings ht.2.le (hAc.mono (Icc_subset_Icc_left ht.1.le)) hAb
      intro s hs hz
      have hs' : s ∈ Ioo 0 b := ⟨ht.1.trans_le hs.1, hs.2⟩
      have hsin := sin_pos_of_pos_of_lt_pi hs'.1 (hs'.2.trans_le hbπ)
      have hcos := cos_neg_of_pi_div_two_lt_of_lt ((lt_of_not_ge hlt).trans_le hs.1)
        (by linarith [hs.2, hbπ, Real.pi_pos])
      have hprod : 0 < damping l s * (sin (φ s) * cos (φ s)) := by
        linarith [hAf s hs']
      have hq : damping l s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos.le) hsin.le
      have hqn : damping l s < 0 := lt_of_le_of_ne hq (by intro he; simp [he] at hprod)
      have hl' : 0 < l := lt_of_le_of_ne hl (by rintro he; simp [damping, ← he] at hqn)
      rw [(hzero s hs' hz).deriv]
      exact mul_neg_of_pos_of_neg (by positivity) (neg_of_mul_pos_right hprod hq)
  refine ⟨hpositive, strictMonoOn_of_deriv_pos (convex_Icc _ _) hφc ?_⟩
  rw [interior_Icc]
  intro t ht
  rw [(hφd t ht).deriv]
  exact hpositive t ht

private lemma phase_inverse {b : ℝ} {φ A : ℝ → ℝ} (hb : 0 < b) (hφ0 : φ 0 = 0)
    (hc : ContinuousOn φ (Icc 0 b)) (hm : StrictMonoOn φ (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt φ (A t) t) (hA : ∀ t ∈ Ioo 0 b, 0 < A t) :
    ∃ T : ℝ → ℝ, T 0 = 0 ∧ T (φ b) = b ∧ ContinuousOn T (Icc 0 (φ b)) ∧
      (∀ u ∈ Ioo 0 (φ b), T u ∈ Ioo 0 b) ∧
      (∀ u ∈ Icc 0 (φ b), φ (T u) = u) ∧
      ∀ u ∈ Ioo 0 (φ b), HasDerivAt T (A (T u))⁻¹ u := by
  classical
  have hb' : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hpb : 0 < φ b := hφ0 ▸ hm h0' hb' hb
  have hmaps : MapsTo φ (Icc 0 b) (Icc 0 (φ b)) := fun t ht =>
    ⟨hφ0 ▸ hm.monotoneOn h0' ht ht.1, hm.monotoneOn ht hb' ht.2⟩
  have hsurj : SurjOn φ (Icc 0 b) (Icc 0 (φ b)) := by
    intro u hu
    apply intermediate_value_Icc hb.le hc
    simpa only [hφ0] using hu
  let e := (show BijOn φ (Icc 0 b) (Icc 0 (φ b)) from ⟨hmaps, hm.injOn, hsurj⟩).equiv φ
  have hec : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  let : CompactSpace (Icc (0 : ℝ) b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H := e.toHomeomorphOfContinuousClosed hec hec.isClosedMap
  let T := fun u : ℝ => if h : u ∈ Icc 0 (φ b) then (H.symm ⟨u, h⟩).val else 0
  have hTe (u : Icc (0 : ℝ) (φ b)) : T u = (H.symm u).val := dif_pos u.property
  have hTc : ContinuousOn T (Icc 0 (φ b)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp H.symm.continuous).congr (fun u => (hTe u).symm)
  have hT (u : ℝ) (hu : u ∈ Icc 0 (φ b)) : T u ∈ Icc 0 b := by
    rw [hTe ⟨u, hu⟩]
    exact (H.symm ⟨u, hu⟩).property
  have hφT (u : ℝ) (hu : u ∈ Icc 0 (φ b)) : φ (T u) = u := by
    rw [hTe ⟨u, hu⟩]
    exact congrArg Subtype.val (H.apply_symm_apply ⟨u, hu⟩)
  have hT0 := hm.injOn (hT 0 ⟨le_rfl, hpb.le⟩) h0' ((hφT 0 ⟨le_rfl, hpb.le⟩).trans hφ0.symm)
  have hTb := hm.injOn (hT (φ b) ⟨hpb.le, le_rfl⟩) hb' (hφT _ ⟨hpb.le, le_rfl⟩)
  have hTi (u : ℝ) (hu : u ∈ Ioo 0 (φ b)) : T u ∈ Ioo 0 b := by
    have ht := hT u (Ioo_subset_Icc_self hu)
    have hφ := hφT u (Ioo_subset_Icc_self hu)
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro he
      rw [← he, hφ0] at hφ
      linarith [hu.1]
    · intro he
      rw [he] at hφ
      linarith [hu.2]
  refine ⟨T, hT0, hTb, hTc, hTi, hφT, fun u hu => ?_⟩
  have hnb := isOpen_Ioo.mem_nhds hu
  exact HasDerivAt.of_local_left_inverse (hTc.continuousAt (mem_of_superset hnb Ioo_subset_Icc_self))
    (hd _ (hTi _ hu)) (hA _ (hTi _ hu)).ne'
    (Filter.Eventually.mono hnb fun v hv => hφT v (Ioo_subset_Icc_self hv))


-- The weighted Wronskian of a solution and its reflection is constant on their common interval.
private lemma phase_reflection {l k b : ℝ} (hl : 0 ≤ l) (hbπ : b ≤ π)
    {y p dp φ : ℝ → ℝ} (hpb : p b = 0) (hφ0 : φ 0 = 0)
    (hy : ∀ t ∈ Icc 0 b, HasDerivAt y (-k * p t) t)
    (hp : ∀ t ∈ Icc 0 b, HasDerivAt p (dp t) t)
    (hode : ∀ t ∈ Icc 0 b, t ∈ Ioo 0 π → dp t = k * y t - damping l t * p t)
    (hφc : ContinuousOn φ (Icc 0 b)) (hφm : StrictMonoOn φ (Icc 0 b))
    (he : ∀ t ∈ Icc 0 b, 0 < energy y p t)
    (hφr : ∀ t ∈ Icc 0 b, y t = √(energy y p t) * cos (φ t) ∧
      p t = √(energy y p t) * sin (φ t)) :
    ∀ t ∈ Icc (π - b) b, φ b ≤ φ t + φ (π - t) := by
  intro t ht
  let a := π - b
  have ha0 : 0 ≤ a := sub_nonneg.mpr hbπ
  have hab : a ≤ b := ht.1.trans ht.2
  have hsub : Icc a b ⊆ Icc (0 : ℝ) b := Icc_subset_Icc ha0 le_rfl
  have href : MapsTo (fun s : ℝ => π - s) (Icc a b) (Icc 0 b) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let D := fun s => φ s + φ (π - s) - φ b
  have hDc : ContinuousOn D (Icc a b) :=
    ((hφc.mono hsub).add (hφc.comp (continuous_const.sub continuous_id).continuousOn href)).sub
      continuousOn_const
  have hDa : D a = φ a := by simp [D, a]
  have hDa0 : 0 ≤ D a := by
    rw [hDa, ← hφ0]
    exact hφm.monotoneOn ⟨le_rfl, ha0.trans hab⟩ ⟨ha0, hab⟩ ha0
  have hsb : sin (φ b) = 0 := by
    have hh := (hφr b ⟨ha0.trans hab, le_rfl⟩).2
    rw [hpb] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Real.sqrt_pos.2 (he b ⟨ha0.trans hab, le_rfl⟩)).ne'
  let W := fun s => y s * p (π - s) + p s * y (π - s)
  let V := fun s => sin s ^ (2 * l) * W s
  have hyc : ContinuousOn y (Icc 0 b) := fun s hs => (hy s hs).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc 0 b) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have hWc : ContinuousOn W (Icc a b) :=
    ((hyc.mono hsub).mul (hpc.comp (continuous_const.sub continuous_id).continuousOn href)).add
      ((hpc.mono hsub).mul (hyc.comp (continuous_const.sub continuous_id).continuousOn href))
  have hVc : ContinuousOn V (Icc a b) :=
    (((Real.continuous_rpow_const (by positivity)).comp continuous_sin).continuousOn.mul hWc)
  have hVd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt V 0 s := by
    have hs' := Ioo_subset_Icc_self hs
    have hπ : s ∈ Ioo 0 π := ⟨ha0.trans_lt hs.1, hs.2.trans_le hbπ⟩
    have hπ' : π - s ∈ Ioo 0 π := ⟨sub_pos.mpr hπ.2, by linarith [hπ.1]⟩
    have hd := (hasDerivAt_const s π).sub (hasDerivAt_id s)
    have hwd : HasDerivAt W (-damping l s * W s) s := by
      convert! ((hy s (hsub hs')).mul ((hp (π - s) (href hs')).comp s hd)).add
        ((hp s (hsub hs')).mul ((hy (π - s) (href hs')).comp s hd)) using 1
      simp only [Function.comp_apply, zero_sub]
      rw [hode s (hsub hs') hπ, hode (π - s) (href hs') hπ', damping_neg]
      dsimp only [W]
      ring
    convert! (sinpow_deriv (a := 2 * l) hπ).mul hwd using 1
    ring
  have hW (s : ℝ) (hs : s ∈ Icc a b) :
      W s = √(energy y p s) * √(energy y p (π - s)) * sin (φ s + φ (π - s)) := by
    nth_rw 1 [show W s = y s * p (π - s) + p s * y (π - s) by rfl]
    rw [(hφr s (hsub hs)).1, (hφr s (hsub hs)).2,
      (hφr (π - s) (href hs)).1, (hφr (π - s) (href hs)).2, Real.sin_add]
    ring
  have hsinD (s : ℝ) : sin (D s) = sin (φ s + φ (π - s)) * cos (φ b) := by
    dsimp only [D]
    rw [Real.sin_sub, hsb, mul_zero, sub_zero]
  by_contra! hbad
  have hDt : D t < 0 := sub_neg.mpr hbad
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' ht.1
    (hDc.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (D t) (D a) from ⟨hDt.le, hDa0⟩)
  have hzb : z ∈ Icc a b := ⟨hz.1, hz.2.trans ht.2⟩
  have hVz : V z = 0 := by
    have heq : φ z + φ (π - z) = φ b := sub_eq_zero.mp hz0
    simp [V, hW z hzb, heq, hsb]
  let d := max (D t / 2) (-(π / 2))
  have hdneg : d < 0 := max_lt (by linarith) (by linarith [Real.pi_pos])
  have hdπ : -π < d := lt_of_lt_of_le (by linarith [Real.pi_pos]) (le_max_right _ _)
  have htd : D t < d := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨s, hs, hsd⟩ := intermediate_value_Icc' ht.1 (hDc.mono (Icc_subset_Icc_right ht.2))
    (show d ∈ Icc (D t) (D a) from ⟨htd.le, hdneg.le.trans hDa0⟩)
  have hsc : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
  have hsπ : s ∈ Ioo 0 π := by
    have has : a < s := lt_of_le_of_ne hs.1 (by intro h; rw [← h] at hsd; linarith)
    have hst : s < t := lt_of_le_of_ne hs.2 (by intro h; rw [h] at hsd; linarith)
    exact ⟨ha0.trans_lt has, hst.trans_le (ht.2.trans hbπ)⟩
  have hv := (const_of_hasDeriv hVc hVd hsc hzb).trans hVz
  have hws : W s = 0 := (mul_eq_zero.mp hv).resolve_left
    (Real.rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi hsπ.1 hsπ.2) _).ne'
  rw [hW s hsc] at hws
  have hss := (mul_eq_zero.mp hws).resolve_left (mul_pos
    (Real.sqrt_pos.2 (he s (hsub hsc))) (Real.sqrt_pos.2 (he (π - s) (href hsc)))).ne'
  have hsd0 := hsinD s
  rw [hsd, hss, zero_mul] at hsd0
  exact (sin_neg_of_neg_of_neg_pi_lt hdneg hdπ).ne hsd0

/-- At each stationary point the energy is bounded by the energy at the regular endpoint. -/
private lemma angular_critical_bound {l k b : ℝ} (hl : 0 ≤ l) (hk : 0 < k)
    (hb : 0 < b) (hbπ : b ≤ π) {y p dp : ℝ → ℝ}
    (h0 : y 0 = 1) (hp0 : p 0 = 0) (hpb : p b = 0)
    (hy : ∀ t ∈ Icc 0 b, HasDerivAt y (-k * p t) t)
    (hp : ∀ t ∈ Icc 0 b, HasDerivAt p (dp t) t)
    (hdp : ContinuousOn dp (Icc 0 b))
    (hode : ∀ t ∈ Icc 0 b, t ∈ Ioo 0 π → dp t = k * y t - damping l t * p t)
    (hA0 : 0 < angleSpeed y p dp k 0) (hAb : 0 < angleSpeed y p dp k b) :
    y b ≤ 1 := by
  let E := energy y p
  let A := angleSpeed y p dp k
  have he := energy_pos hl hb hbπ h0 hy hp hode
  obtain ⟨φ, hφ0, hφc, hφd, hrep⟩ := phase_representation hb h0 hp0 hy hp hdp he
  have hrepr (t : ℝ) (ht : t ∈ Icc 0 b) :
      y t = √(E t) * cos (φ t) ∧ p t = √(E t) * sin (φ t) := by
    have hn := (Real.sqrt_pos.2 (he t ht)).ne'
    obtain ⟨hy', hp'⟩ := hrep t ht
    exact ⟨by simpa only [mul_comm] using (div_eq_iff hn).1 hy',
      by simpa only [mul_comm] using (div_eq_iff hn).1 hp'⟩
  have hA (t : ℝ) (ht : t ∈ Ioo 0 b) :
      A t = k - damping l t * (sin (φ t) * cos (φ t)) := by
    have htc := Ioo_subset_Icc_self ht
    have hR := Real.sq_sqrt (he t htc).le
    have ⟨hyr, hpr⟩ := hrepr t htc
    have hprod : y t * p t = E t * (sin (φ t) * cos (φ t)) := by
      calc
        y t * p t = (√(E t) * cos (φ t)) * (√(E t) * sin (φ t)) := congrArg₂ (· * ·) hyr hpr
        _ = _ := by linear_combination (sin (φ t) * cos (φ t)) * hR
    change (y t * dp t + k * p t ^ 2) / E t = _
    apply (div_eq_iff (he t htc).ne').2
    rw [hode t htc ⟨ht.1, ht.2.trans_le hbπ⟩]
    linear_combination -damping l t * hprod
  have hyc : ContinuousOn y (Icc 0 b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc 0 b) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have hec : ContinuousOn E (Icc 0 b) := (hyc.pow 2).add (hpc.pow 2)
  have hac : ContinuousOn A (Icc 0 b) :=
    ((hyc.mul hdp).add ((hpc.pow 2).const_mul k)).div hec (fun t ht => (he t ht).ne')
  obtain ⟨hAp, hφm⟩ := phase_order hl hk hb hbπ hφc hφd hac hA0 hAb hA
  have href := phase_reflection hl hbπ hpb hφ0 hy hp hode hφc hφm he hrepr
  obtain ⟨T, hT0, hTb, hTc, hTi, hφT, hTd⟩ := phase_inverse hb hφ0 hφc hφm hφd hAp
  let B := φ b
  have hB : 0 < B := hφ0 ▸ hφm ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
  have hsb : sin B = 0 := by simpa [B, hpb] using (hrep b ⟨hb.le, le_rfl⟩).2.symm
  have hcb : cos B ^ 2 = 1 := by simpa [hsb] using Real.cos_sq_add_sin_sq B
  have hreflect (u : ℝ) : B - u ∈ Ioo 0 B ↔ u ∈ Ioo 0 B := by
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have ht_le (u : ℝ) (hu : u ∈ Ioo 0 B) : T u ≤ π - T (B - u) := by
    have hi := hTi u hu
    have hj := hTi (B - u) ((hreflect u).2 hu)
    by_contra! hbad
    have hc : π - T u ∈ Icc 0 b := ⟨by linarith [hi.2], by linarith [hj.2]⟩
    have hh := href (T u) ⟨by linarith [hj.2], hi.2.le⟩
    have hh' := hφm hc (Ioo_subset_Icc_self hj) (by linarith)
    rw [hφT u (Ioo_subset_Icc_self hu)] at hh
    rw [hφT (B - u) (Ioo_subset_Icc_self ((hreflect u).2 hu))] at hh'
    change B ≤ u + φ (π - T u) at hh
    linarith
  have hlogd (t : ℝ) (ht : t ∈ Ioo 0 b) :
      HasDerivAt (fun s => log (E s)) (-2 * damping l t * sin (φ t) ^ 2) t := by
    have ht' := Ioo_subset_Icc_self ht
    have hh : HasDerivAt E (-2 * damping l t * p t ^ 2) t := by
      convert! energy_deriv (hy t ht') (hp t ht') using 1
      rw [hode t ht' ⟨ht.1, ht.2.trans_le hbπ⟩]
      ring
    convert! hh.log (he t ht').ne' using 1
    symm
    apply (div_eq_iff (he t ht').ne').2
    have hh := congrArg (fun p : ℝ => p ^ 2) (hrepr t ht').2
    rw [mul_pow, Real.sq_sqrt (he t ht').le] at hh
    linear_combination (-2 * damping l t) * hh
  -- Compare the log energies at equal phase increments from the two ends.
  let L := fun u => log (E (T u)) - log (E (T (B - u)))
  have hTm : MapsTo T (Icc 0 B) (Icc 0 b) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · simp [← h, hT0, hb.le]
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · simpa [h', B, hTb] using (show b ∈ Icc 0 b from ⟨hb.le, le_rfl⟩)
    exact Ioo_subset_Icc_self (hTi u ⟨h, h'⟩)
  have hlc : ContinuousOn (fun s => log (E s)) (Icc 0 b) :=
    hec.log (fun t ht => (he t ht).ne')
  have hLt : ContinuousOn (fun u => log (E (T u))) (Icc 0 B) := hlc.comp hTc hTm
  have hLc : ContinuousOn L (Icc 0 B) :=
    hLt.sub (hLt.comp (continuous_const.sub continuous_id).continuousOn
      (fun u hu => ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩))
  have hLd (u : ℝ) (hu : u ∈ Ioo 0 B) : HasDerivAt L
      ((-2 * damping l (T u) * sin (φ (T u)) ^ 2) * (A (T u))⁻¹ -
        (-2 * damping l (T (B - u)) * sin (φ (T (B - u))) ^ 2) *
          ((A (T (B - u)))⁻¹ * (0 - 1))) u := by
    have hu' := (hreflect u).2 hu
    have hlin : HasDerivAt (fun v : ℝ => B - v) (0 - 1) u :=
      (hasDerivAt_const u B).sub (hasDerivAt_id u)
    have h₁ := (hlogd (T u) (hTi u hu)).comp u (hTd u hu)
    have h₂ := (hlogd (T (B - u)) (hTi (B - u) hu')).comp u ((hTd (B - u) hu').comp u hlin)
    exact h₁.sub h₂
  have hmono : AntitoneOn L (Icc 0 B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hLc
    · rw [interior_Icc]
      exact fun u hu => (hLd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      have hu' := (hreflect u).2 hu
      let r := T u
      let s := T (B - u)
      have hr : r ∈ Ioo 0 b := hTi _ hu
      have hs : s ∈ Ioo 0 b := hTi _ hu'
      have hfr : φ r = u := hφT _ (Ioo_subset_Icc_self hu)
      have hfs : φ s = B - u := hφT _ (Ioo_subset_Icc_self hu')
      have hsin : sin (B - u) = -(cos B * sin u) := by simp [Real.sin_sub, hsb]
      have hcos : cos (B - u) = cos B * cos u := by simp [Real.cos_sub, hsb]
      have hsin2 : sin (B - u) ^ 2 = sin u ^ 2 := by rw [hsin, neg_sq, mul_pow, hcb, one_mul]
      have hsc : sin (B - u) * cos (B - u) = -(sin u * cos u) := by
        rw [hsin, hcos]
        linear_combination -(sin u * cos u) * hcb
      have ha₁ : A r = k - damping l r * (sin u * cos u) := by rw [hA _ hr, hfr]
      have ha₂ : A s = k + damping l s * (sin u * cos u) := by rw [hA _ hs, hfs, hsc]; ring
      have hq : -damping l s ≤ damping l r := by
        rw [← damping_neg]
        exact damping_anti hl ⟨hr.1, hr.2.trans_le hbπ⟩
          ⟨sub_pos.mpr (hs.2.trans_le hbπ), by linarith [hs.1]⟩ (ht_le u hu)
      have hqsum : 0 ≤ damping l r / A r + damping l s / A s := by
        have hle : (-damping l s) / A s ≤ damping l r / A r := by
          apply (div_le_div_iff₀ (hAp _ hs) (hAp _ hr)).2
          change -damping l s * A r ≤ damping l r * A s
          rw [ha₁, ha₂]
          nlinarith [mul_nonneg hk.le (show 0 ≤ damping l r + damping l s by linarith)]
        rw [neg_div] at hle
        linarith
      rw [(hLd u hu).deriv]
      change (-2 * damping l r * sin (φ r) ^ 2) * (A r)⁻¹ -
        (-2 * damping l s * sin (φ s) ^ 2) * ((A s)⁻¹ * (0 - 1)) ≤ 0
      rw [hfr, hfs, hsin2]
      have h := mul_nonpos_of_nonpos_of_nonneg (show -2 * sin u ^ 2 ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hqsum
      simp only [div_eq_mul_inv] at h
      linear_combination h
  have hL := hmono ⟨le_rfl, hB.le⟩ ⟨hB.le, le_rfl⟩ hB.le
  change L B ≤ L 0 at hL
  have hL' : log (E b) ≤ log (E 0) := by
    simp only [L, sub_self, sub_zero, hT0, show T B = b from hTb] at hL
    linarith
  have hbound := (log_le_log_iff (he b ⟨hb.le, le_rfl⟩) (he 0 ⟨le_rfl, hb.le⟩)).1 hL'
  dsimp only [E, energy] at hbound
  rw [h0, hp0, hpb] at hbound
  nlinarith [sq_nonneg (y b - 1)]


end
open Real in
private abbrev argument (t : ℝ) := (1 - cos t) / 2

open Real in
private abbrev angularY (l v : ℝ) := hg l v ∘ argument

open Real in
private abbrev angularP (l v k : ℝ) (t : ℝ) :=
  -(sin t * deriv (hg l v) (argument t)) / (2 * k)

open Real in
private abbrev angularDP (l v k : ℝ) (t : ℝ) :=
  -(cos t * deriv (hg l v) (argument t) / 2 +
      sin t ^ 2 * deriv (deriv (hg l v)) (argument t) / 4) / k

open Real in
private lemma argument_deriv (t : ℝ) : HasDerivAt argument (sin t / 2) t := by
  convert! ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).div_const 2 using 1
  ring

open Real in
private lemma argument_hasSeries {l v t : ℝ} (ht : t ∈ Icc 0 π)
    (h : t < π ∨ ∃ n : ℕ, v = n) :
    argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius := by
  rcases h with h | ⟨n, rfl⟩
  · apply sum_hasSeries
    have hcos := cos_lt_cos_of_nonneg_of_le_pi ht.1 le_rfl h
    rw [cos_pi] at hcos
    rw [abs_of_nonneg (by dsimp [argument]; linarith [cos_le_one t])]
    dsimp [argument]
    linarith
  · rw [show (ps l (n : ℝ)).radius = ⊤ from ordinaryHypergeometric_radius_top_of_neg_nat₁ _ _ _]
    exact Metric.mem_eball.mpr (edist_lt_top _ _)

open Real in
private lemma angularY_deriv {l v k t : ℝ} (hk : k ≠ 0)
    (ht : argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    HasDerivAt (angularY l v) (-k * angularP l v k t) t := by
  convert! (hg_analytic ht).differentiableAt.hasDerivAt.comp t (argument_deriv t) using 1
  dsimp only [angularP]
  field_simp

open Real in
private lemma angularP_deriv {l v k t : ℝ} (hk : k ≠ 0)
    (ht : argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    HasDerivAt (angularP l v k) (angularDP l v k t) t := by
  have hd := ((scalar_deriv_series (hg_series l v)).analyticAt_of_mem ht).differentiableAt.hasDerivAt
  convert! (((Real.hasDerivAt_sin t).mul (hd.comp t (argument_deriv t))).neg).div_const
    (2 * k) using 1
  dsimp only [angularDP, Function.comp_apply]
  field_simp
  ring

open Real in
private lemma angularDP_cont {l v k t : ℝ}
    (ht : argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    ContinuousAt (angularDP l v k) t := by
  have h₁ := ((scalar_deriv_series (hg_series l v)).analyticAt_of_mem ht).continuousAt
  have h₂ := ((scalar_deriv_series (scalar_deriv_series (hg_series l v))).analyticAt_of_mem ht).continuousAt
  have ha := (argument_deriv t).continuousAt
  exact ((((continuous_cos.continuousAt.mul (h₁.comp ha)).div_const 2).add
    (((continuous_sin.continuousAt.pow 2).mul (h₂.comp ha)).div_const 4)).neg).div_const k

open Real in
private lemma angularDP_id {l v k t : ℝ} (hl : 0 ≤ l) (hk : k ≠ 0)
    (hk₂ : k ^ 2 = v * (2 * l + v))
    (ht : argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius) :
    k * angularDP l v k t =
      l * cos t * deriv (hg l v) (argument t) + k ^ 2 * angularY l v t := by
  have h := hg_ode hl ht
  have hz : argument t * (1 - argument t) = sin t ^ 2 / 4 := by
    dsimp only [argument]
    nlinarith [cos_sq_add_sin_sq t]
  have hc : l + 1 / 2 - (2 * l + 1) * argument t = (2 * l + 1) * cos t / 2 := by
    dsimp only [argument]
    ring
  rw [hz, hc, ← hk₂] at h
  dsimp only [angularDP, angularY, Function.comp_apply]
  rw [mul_div_cancel₀ _ hk]
  linear_combination -h

open Real in
private lemma angular_ode {l v k t : ℝ} (hl : 0 ≤ l) (hk : k ≠ 0)
    (hk₂ : k ^ 2 = v * (2 * l + v))
    (ht : argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius) (hs : sin t ≠ 0) :
    angularDP l v k t = k * angularY l v t - damping l t * angularP l v k t := by
  have h := angularDP_id hl hk hk₂ ht
  have hq : damping l t * angularP l v k t = -(l * cos t * deriv (hg l v) (argument t)) / k := by
    unfold damping angularP
    field_simp [hk, hs]
  rw [hq]
  apply (mul_left_cancel₀ hk)
  refine h.trans ?_
  rw [mul_sub, mul_div_cancel₀ _ hk]
  ring

open Real in
private lemma angularDP_endpoint {l v k t : ℝ} (hl : 0 ≤ l) (hk : k ≠ 0)
    (hk₂ : k ^ 2 = v * (2 * l + v))
    (ht : argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius) (hs : sin t = 0) :
    angularDP l v k t = k / (2 * l + 1) * angularY l v t := by
  have h := angularDP_id hl hk hk₂ ht
  have he : k * angularDP l v k t = -(cos t * deriv (hg l v) (argument t) / 2) := by
    simp [angularDP, hs, mul_div_cancel₀ _ hk]
  have hp : 2 * l + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div₀, eq_div_iff hp]
  apply (mul_left_cancel₀ hk)
  linear_combination h + 2 * l * he

open Real in
private lemma angularY_zero (l v : ℝ) : angularY l v 0 = 1 := by
  simp [angularY, argument]

open Real in
private lemma gegenbauer_critical {l v k b : ℝ} (hl : 0 ≤ l) (hk : 0 < k)
    (hk₂ : k ^ 2 = v * (2 * l + v)) (hb : 0 < b) (hbπ : b ≤ π)
    (hz : ∀ t ∈ Icc 0 b, argument t ∈ Metric.eball (0 : ℝ) (ps l v).radius)
    (hpb : angularP l v k b = 0) : angularY l v b ≤ 1 := by
  let y := angularY l v
  let p := angularP l v k
  let dp := angularDP l v k
  have h0 : y 0 = 1 := angularY_zero _ _
  have hp0 : p 0 = 0 := by simp [p, angularP]
  have hy (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt y (-k * p t) t :=
    angularY_deriv hk.ne' (hz t ht)
  have hp (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt p (dp t) t :=
    angularP_deriv hk.ne' (hz t ht)
  have hdc : ContinuousOn dp (Icc 0 b) := fun t ht =>
    (angularDP_cont (k := k) (hz t ht)).continuousWithinAt
  have ho (t : ℝ) (ht : t ∈ Icc 0 b) (hi : t ∈ Ioo 0 π) :
      dp t = k * y t - damping l t * p t :=
    angular_ode hl hk.ne' hk₂ (hz t ht) (sin_pos_of_pos_of_lt_pi hi.1 hi.2).ne'
  have he := energy_pos hl hb hbπ h0 hy hp ho
  have hd0 : dp 0 = k / (2 * l + 1) * y 0 :=
    angularDP_endpoint hl hk.ne' hk₂ (hz 0 ⟨le_rfl, hb.le⟩) Real.sin_zero
  have hA0 : 0 < angleSpeed y p dp k 0 := by
    simp only [angleSpeed, energy, hd0, h0, hp0]
    positivity
  have hAb : 0 < angleSpeed y p dp k b := by
    have hE := he b ⟨hb.le, le_rfl⟩
    change p b = 0 at hpb
    have key : ∃ c : ℝ, 0 < c ∧ dp b = c * y b := by
      rcases hbπ.eq_or_lt with heq | hlt
      · refine ⟨k / (2 * l + 1), by positivity, ?_⟩
        exact angularDP_endpoint hl hk.ne' hk₂ (hz b ⟨hb.le, le_rfl⟩) (by simpa only [heq] using Real.sin_pi)
      · exact ⟨k, hk, by simpa [hpb] using ho b ⟨hb.le, le_rfl⟩ ⟨hb, hlt⟩⟩
    obtain ⟨c, hc, hdpb⟩ := key
    dsimp only [angleSpeed, energy] at hE ⊢
    rw [hpb] at hE ⊢
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hE ⊢
    rw [hdpb, show y b * (c * y b) = c * y b ^ 2 by ring]
    exact div_pos (mul_pos hc hE) hE
  exact angular_critical_bound hl hk hb hbπ h0 hp0 hpb hy hp hdc ho hA0 hAb

private lemma max_not_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hf : HasDerivAt f d b) (hd : d < 0) : ¬ IsMaxOn f (Icc a b) b := by
  intro hm
  have ht := hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  have he := ht.eventually (eventually_lt_nhds hd)
  have hmem : Ioo a b ∈ 𝓝[<] b := by rw [← nhdsWithin_Ioo_eq_nhdsLT hab]; exact self_mem_nhdsWithin
  obtain ⟨u, hu, hus⟩ := (he.and hmem).exists
  have hf' : f b < f u := by
    rw [slope_comm] at hu
    exact (slope_neg_iff_of_le hus.2.le).mp hu
  exact (not_lt_of_ge (hm (Ioo_subset_Icc_self hus))) hf'

open Real in
private lemma hg_upper {l v x : ℝ} (hl : 0 ≤ l) (m : ℕ)
    (hv : v ∈ Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 1)) (hx : x ∈ Ioc (-1 : ℝ) 1) :
    gegenbauer l v x ≤ 1 := by
  by_cases hv0 : v = 0
  · subst v
    have hz : |(1 - x) / 2| < 1 := by
      rw [abs_of_nonneg (by linarith [hx.2])]
      linarith [hx.1]
    have hs := sum_coeff (l := l) (v := 0) (sum_hasSeries hz)
    change hg l 0 ((1 - x) / 2) ≤ 1
    rw [← hs.tsum_eq, tsum_eq_single 0]
    · simp [coeff_zero]
    · intro n hn
      have hp : (ascPochhammer ℝ n).eval (-(0 : ℝ)) = 0 := by
        rw [neg_zero, ascPochhammer_eval_zero, if_neg hn]
      unfold coeff ordinaryHypergeometricCoefficient
      simp only [hp, mul_zero, zero_mul]
  have hvp : 0 < v := lt_of_le_of_ne ((show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity).trans hv.1)
    (Ne.symm hv0)
  let k := √(v * (2 * l + v))
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hk₂ : k ^ 2 = v * (2 * l + v) := Real.sq_sqrt (by positivity)
  let t := arccos x
  have ht : t ∈ Ico 0 π := ⟨arccos_nonneg x, arccos_lt_pi.2 hx.1⟩
  have htx : cos t = x := cos_arccos hx.1.le hx.2
  change hg l v ((1 - x) / 2) ≤ 1
  rw [← htx]
  change angularY l v t ≤ 1
  obtain ⟨b, htb, hbπ, hz, hright⟩ :
      ∃ b : ℝ, t < b ∧ b ≤ π ∧
        (∀ s ∈ Icc 0 b, argument s ∈ Metric.eball (0 : ℝ) (ps l v).radius) ∧
        (angularP l v k b = 0 ∨ 0 < angularP l v k b) := by
    by_cases hnat : ∃ n : ℕ, v = n
    · refine ⟨π, ht.2, le_rfl, fun s hs => argument_hasSeries hs (.inr hnat), .inl ?_⟩
      simp [angularP]
    have hvl : 2 * (m : ℝ) < v := lt_of_le_of_ne hv.1 (by
      intro he
      exact hnat ⟨2 * m, by push_cast; exact he.symm⟩)
    have hvu : v < 2 * (m : ℝ) + 1 := lt_of_le_of_ne hv.2 (by
      intro he
      exact hnat ⟨2 * m + 1, by push_cast; exact he⟩)
    have ha : argument t < 1 := by dsimp [argument]; rw [htx]; linarith [hx.1]
    obtain ⟨z, hz, hd⟩ := hg_deriv_neg_near_one hl m hvl hvu ha
    have hz0 : 0 < z := (le_max_right _ _).trans_lt hz.1
    let b := arccos (1 - 2 * z)
    have hb : b ∈ Ioo 0 π := ⟨arccos_pos.2 (by linarith), arccos_lt_pi.2 (by linarith [hz.2])⟩
    have hcosb : cos b = 1 - 2 * z := cos_arccos (by linarith [hz.2]) (by linarith)
    have hab : argument b = z := by dsimp [argument]; rw [hcosb]; ring
    have hbgt : t < b := by
      by_contra! hbt
      have hh := strictAntiOn_cos.antitoneOn (Ioo_subset_Icc_self hb) ⟨ht.1, ht.2.le⟩ hbt
      rw [hcosb, htx] at hh
      have h := (le_max_left (argument t) 0).trans_lt hz.1
      dsimp [argument] at h
      rw [htx] at h
      linarith
    refine ⟨b, hbgt, hb.2.le, fun s hs =>
      argument_hasSeries ⟨hs.1, hs.2.trans hb.2.le⟩ (.inl (hs.2.trans_lt hb.2)), .inr ?_⟩
    have hsin := sin_pos_of_pos_of_lt_pi hb.1 hb.2
    unfold angularP
    rw [hab]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hsin hd)) (by positivity)
  have hb : 0 < b := ht.1.trans_lt htb
  have hyc : ContinuousOn (angularY l v) (Icc 0 b) := fun s hs =>
    (angularY_deriv (k := k) hk.ne' (hz s hs)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) b).Nonempty from ⟨0, le_rfl, hb.le⟩) hyc
  apply le_trans (hmax (show t ∈ Icc 0 b from ⟨ht.1, htb.le⟩))
  rcases hs.1.eq_or_lt with he | hs0
  · simpa [← he] using (angularY_zero l v).le
  have hps : angularP l v k s = 0 := by
    rcases hs.2.eq_or_lt with he | hsb
    · subst s
      rcases hright with h | h
      · exact h
      · exact (max_not_right hb (angularY_deriv hk.ne' (hz b ⟨hb.le, le_rfl⟩))
          (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) h) hmax).elim
    · have hloc := hmax.localize.isLocalMax
        (mem_of_superset (isOpen_Ioo.mem_nhds (show s ∈ Ioo 0 b from ⟨hs0, hsb⟩)) Ioo_subset_Icc_self)
      exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (angularY_deriv hk.ne' (hz s hs)))).resolve_left
        (neg_ne_zero.mpr hk.ne')
  exact gegenbauer_critical hl hk hk₂ hs0 (hs.2.trans hbπ)
    (fun u hu => hz u ⟨hu.1, hu.2.trans hs.2⟩) hps

end

end OMA.P496065

theorem OMA.solution : type_of% @OMA.S_mo_496065.main := by
  intro l hl m v hv
  have h1 : OMA.S_mo_496065.gegenbauer l v 1 = 1 := by
    simp [OMA.S_mo_496065.gegenbauer]
  refine ⟨h1, ⟨1, ⟨by norm_num, le_rfl⟩, h1⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact OMA.P496065.hg_upper hl m hv hx
