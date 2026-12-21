import FormalConjectures.Wikipedia.SkewesNumber
import Mathlib

/-! Littlewood's two strict sign changes, proved by a discrete Landau argument. -/

section

/- Riemann sums for the logarithmic integral and the prime-counting increment. -/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LittlewoodLocal

noncomputable section

def lnInv (x : ℝ) : ℝ := (Real.log x)⁻¹

theorem lnInv_antitoneOn : AntitoneOn lnInv (Ioi 1) := by
  intro a ha b hb hab
  exact inv_anti₀ (Real.log_pos ha) (Real.log_le_log (by linarith [mem_Ioi.mp ha]) hab)

theorem lnInv_intervalIntegrable {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable lnInv volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx => ?_
  have hx' : 1 < x := (lt_min ha hb).trans_le hx.1
  exact ((Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos hx').ne').continuousWithinAt

def intLi (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, lnInv t

theorem logIntegral_eq_intLi (x : ℝ) :
    Real.logIntegral x = Real.logIntegralTwo + intLi x := by
  simp only [Real.logIntegral, intLi, lnInv, one_div]

def invLogSum (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), lnInv k

theorem invLogSum_succ (n : ℕ) : invLogSum (n + 1) = invLogSum n + lnInv (n + 1 : ℕ) :=
  Finset.sum_range_succ _ _

theorem intLi_succ_bounds {n : ℕ} (hn : 2 ≤ n) :
    lnInv (n + 1 : ℕ) ≤ intLi (n + 1 : ℕ) - intLi n ∧
      intLi (n + 1 : ℕ) - intLi n ≤ lnInv n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn1 : (1 : ℝ) < n := by linarith
  have hs1 := hn1.trans_le hle
  have hi := lnInv_intervalIntegrable hn1 hs1
  have hstep : intLi (n + 1 : ℕ) - intLi n = ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), lnInv t := by
    have hp := intervalIntegral.integral_add_adjacent_intervals
      (lnInv_intervalIntegrable (by norm_num : (1 : ℝ) < 2) hn1) hi
    unfold intLi
    linarith
  rw [hstep]
  constructor
  · have h := intervalIntegral.integral_mono_on hle
        (intervalIntegrable_const (c := lnInv (n + 1 : ℕ))) hi
        (fun t ht => lnInv_antitoneOn (hn1.trans_le ht.1) hs1 ht.2)
    simpa using h
  · have h := intervalIntegral.integral_mono_on hle hi
        (intervalIntegrable_const (c := lnInv n))
        (fun t ht => lnInv_antitoneOn hn1 (hn1.trans_le ht.1) ht.1)
    simpa using h

theorem invLogSum_bounds {n : ℕ} (hn : 2 ≤ n) :
    lnInv n ≤ invLogSum n - intLi n ∧ invLogSum n - intLi n ≤ lnInv 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [invLogSum, Finset.sum_range_succ, lnInv, intLi]
  | succ n hn ih =>
    rw [invLogSum_succ]
    obtain ⟨ha, hb⟩ := intLi_succ_bounds hn
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem sum_primeIndicator (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), primeIndicator i = (n.primeCounting : ℝ) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  simp [primeIndicator]

def increment (n : ℕ) : ℂ := ((primeIndicator n - lnInv n : ℝ) : ℂ)

def discreteError (n : ℕ) : ℝ := n.primeCounting - invLogSum n

theorem increment_zero : increment 0 = 0 := by
  simp [increment, primeIndicator, lnInv]

theorem norm_increment_le (n : ℕ) : ‖increment n‖ ≤ 1 + lnInv 2 := by
  have hi : 0 ≤ lnInv 2 := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  by_cases hn : 2 ≤ n
  · rw [increment, Complex.norm_real]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · unfold primeIndicator
      split_ifs <;> simp
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 ≤ lnInv n := inv_nonneg.mpr (Real.log_nonneg (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg hn0]
    exact lnInv_antitoneOn (show (1 : ℝ) < 2 by norm_num) (show (1 : ℝ) < (n : ℝ) by linarith) hn'
  · interval_cases n <;> simpa [increment, primeIndicator, lnInv] using
      (show (0 : ℝ) ≤ 1 + lnInv 2 by linarith)

theorem discreteError_vs_logIntegral {n : ℕ} (hn : 2 ≤ n) :
    discreteError n + 0 ≤ (n.primeCounting : ℝ) - Real.logIntegral n + Real.logIntegralTwo ∧
      (n.primeCounting : ℝ) - Real.logIntegral n + Real.logIntegralTwo ≤
        discreteError n + lnInv 2 := by
  rw [logIntegral_eq_intLi]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : 0 ≤ lnInv n := inv_nonneg.mpr (Real.log_nonneg hn1)
  obtain ⟨ha, hb⟩ := invLogSum_bounds hn
  unfold discreteError
  exact ⟨by linarith, by linarith⟩

theorem sign_changes_of_discrete
    (hpos : ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C < discreteError n)
    (hneg : ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, discreteError n < C) :
    {m : ℕ | 2 ≤ m ∧ Real.logIntegral (m : ℝ) < (Nat.primeCounting m : ℝ)}.Infinite ∧
    {n : ℕ | 2 ≤ n ∧ (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)}.Infinite := by
  constructor <;> rw [← Nat.frequently_atTop_iff_infinite]
  · refine ((hpos Real.logIntegralTwo).and_eventually (eventually_ge_atTop 2)).mono ?_
    intro n ⟨hh, hn⟩
    exact ⟨hn, by linarith [(discreteError_vs_logIntegral hn).1]⟩
  · refine ((hneg (Real.logIntegralTwo - lnInv 2)).and_eventually (eventually_ge_atTop 2)).mono ?_
    intro n ⟨hh, hn⟩
    exact ⟨hn, by linarith [(discreteError_vs_logIntegral hn).2]⟩

end
end LittlewoodLocal

end

section

/- Discrete summation by parts with a summable holomorphic correction. -/

open Set Filter Topology Complex MeasureTheory Asymptotics LSeries
open scoped Real

namespace LittlewoodLocal.Discrete

noncomputable section

def pref (u : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range (n + 1), u k

theorem pref_bound {u : ℕ → ℂ} {C : ℝ} (hu0 : u 0 = 0)
    (_hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C) (n : ℕ) :
    ‖pref u n‖ ≤ C * n := by
  unfold pref
  rw [Finset.sum_range_succ', hu0, add_zero]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖u (k + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, C := Finset.sum_le_sum (fun k _ => hu _)
    _ = _ := by simp [mul_comm]

theorem pref_zero {u : ℕ → ℂ} (hu0 : u 0 = 0) : pref u 0 = 0 := by
  simp [pref, hu0]

def delta (s : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s) - s * (n : ℂ) ^ (-s - 1)

def corr (U : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else U n * delta s n

theorem hasDerivAt_cpow_real (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  simpa using (((hasDerivAt_id (x : ℂ)).cpow_const
    (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal : HasDerivAt _ _ x)

theorem norm_delta_le {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖delta s n‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let f (t : ℝ) := (t : ℂ) ^ (-s - 1)
  have hpos : ∀ t ∈ Icc (n : ℝ) (↑n + 1), 0 < t := fun t ht => hn'.trans_le ht.1
  have hder : ∀ t ∈ Icc (n : ℝ) (↑n + 1),
      HasDerivAt f ((-s - 1) * (t : ℂ) ^ (-s - 1 - 1)) t :=
    fun t ht => hasDerivAt_cpow_real _ (hpos t ht)
  have hab : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hfint : IntervalIntegrable f volume (n : ℝ) (↑n + 1) :=
    (show ContinuousOn f (uIcc (n : ℝ) (↑n + 1)) by
      rw [uIcc_of_le hab]
      exact fun t ht => (hder t ht).continuousAt.continuousWithinAt).intervalIntegrable
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (f' := fun t => -s * f t)
    (a := (n : ℝ)) (b := (n : ℝ) + 1) (fun t ht => by
      rw [uIcc_of_le hab] at ht
      exact hasDerivAt_cpow_real _ (hpos t ht))
    (hfint.const_mul (-s))
  have hd : delta s n = s * ∫ t in (n : ℝ)..(↑n + 1), f t - f n := by
    rw [intervalIntegral.integral_sub hfint intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    rw [intervalIntegral.integral_const_mul, neg_mul] at hi
    push_cast at hi ⊢
    unfold delta f at *
    push_cast
    linear_combination hi
  have hLip : ∀ t ∈ Icc (n : ℝ) (↑n + 1), ‖deriv f t‖ ≤
      ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
    intro t ht
    rw [(hder t ht).deriv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hpos t ht)]
    rw [show -s - 1 = -(s + 1) by ring, norm_neg]
    simp only [sub_re, neg_re, add_re, one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    convert (Real.rpow_le_rpow_of_nonpos hn' ht.1
      (show -s.re - 2 ≤ 0 by linarith)) using 1
    congr 1
    ring_nf
  rw [hd, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hB := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => f t - f n) (a := (n : ℝ)) (b := (n : ℝ) + 1)
    (C := ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) (fun t ht => by
      rw [uIoc_of_le hab] at ht
      have ht' : t ∈ Icc (n : ℝ) (↑n + 1) := ⟨ht.1.le, ht.2⟩
      have h := (convex_Icc (n : ℝ) (↑n + 1)).norm_image_sub_le_of_norm_deriv_le
        (fun t ht => (hder t ht).differentiableAt) hLip ⟨le_rfl, hab⟩ ht'
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'.1)] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [ht'.2])))
  simpa using hB

theorem corrTerm_bound {C : ℝ} {U : ℕ → ℂ} (hC : 0 ≤ C)
    (hU : ∀ n, ‖U n‖ ≤ C * n) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖(if n = 0 then 0 else U n * delta s n : ℂ)‖ ≤
      C * ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [if_pos, norm_zero]
    positivity
  simp only [if_neg hn, norm_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    _ ≤ (C * n) * (‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) :=
      mul_le_mul (hU n) (norm_delta_le hs hn) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show -s.re - 1 = 1 + (-s.re - 2) by ring, Real.rpow_add hn', Real.rpow_one]
      ring

theorem corr_summable {C : ℝ} {U : ℕ → ℂ} (hC : 0 ≤ C)
    (hU : ∀ n, ‖U n‖ ≤ C * n) {s : ℂ} (hs : 0 < s.re) :
    Summable fun n : ℕ => (if n = 0 then 0 else U n * delta s n : ℂ) :=
  ((Real.summable_nat_rpow.mpr (by linarith : -s.re - 1 < -1)).mul_left
    (C * ‖s‖ * ‖s + 1‖)).of_norm_bounded (corrTerm_bound hC hU hs)

theorem corr_differentiableAt {C : ℝ} {U : ℕ → ℂ} (hC : 0 ≤ C)
    (hU : ∀ n, ‖U n‖ ≤ C * n) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (corr U) s := by
  let r := s.re / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let W := ‖s‖ + r
  have hnorm : ∀ z ∈ Metric.ball s r, ‖z‖ ≤ W := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖z - s + s‖ := by rw [sub_add_cancel]
         _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
         _ ≤ W := by dsimp [W]; linarith
  have hre : ∀ z ∈ Metric.ball s r, r ≤ z.re := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hb := Complex.re_le_norm (s - z)
    rw [sub_re, norm_sub_rev] at hb
    dsimp [r] at *
    linarith
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (U := Metric.ball s r) (u := fun n : ℕ => C * W * (W + 1) * (n : ℝ) ^ (-r - 1))
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _) ?_ Metric.isOpen_ball ?_).differentiableAt (Metric.ball_mem_nhds s hr)
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    simp only [if_neg hn, delta]
    have ha : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hb : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hneg : Differentiable ℂ (fun z : ℂ => -z) := differentiable_id.neg
    exact ((differentiable_const (𝕜 := ℂ) (U n)).mul
      (((hneg.const_cpow (.inl ha)).sub (hneg.const_cpow (.inl hb))).sub
        (differentiable_id.mul ((hneg.sub_const 1).const_cpow (.inl ha))))).differentiableOn
  · intro n z hz
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hzn : ‖z + 1‖ ≤ W + 1 := (norm_add_le _ _).trans (by simpa using hnorm z hz)
    by_cases hn : n = 0
    · simp only [if_pos hn, norm_zero]
      positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine (corrTerm_bound hC hU (hr.trans_le (hre z hz)) n).trans ?_
    apply mul_le_mul
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hnorm z hz) hC) hzn
        (norm_nonneg _) (mul_nonneg hC hW)
    · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hre z hz])
    · positivity
    · positivity

theorem pref_series_summable {U : ℕ → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (hU : ∀ n, ‖U n‖ ≤ C * n) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable U s := by
  apply LSeriesSummable_of_isBigO_rpow hs
  rw [isBigO_iff]
  exact ⟨C, Eventually.of_forall fun n => by simpa [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hU n⟩

theorem discreteAbel {u : ℕ → ℂ} (hu0 : u 0 = 0)
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries u s = s * LSeries (pref u) (s + 1) + corr (pref u) s := by
  let U := pref u
  have hU := pref_bound hu0 hC hu
  have hU0 : U 0 = 0 := pref_zero hu0
  let v (n : ℕ) := (n : ℂ) ^ (-s)
  have hvterm : ∀ n, term u s n = v n * u n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hu0]
    dsimp [v]
    rw [term_of_ne_zero hn, cpow_neg, div_eq_mul_inv, mul_comm]
  have hvterm' : ∀ n, term U (s + 1) n = U n * (n : ℂ) ^ (-s - 1) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hU0]
    rw [term_of_ne_zero hn, div_eq_mul_inv, show -s - 1 = -(s + 1) by ring, cpow_neg]
  have htel : ∀ n, (∑ k ∈ Finset.range (n + 1), term u s k) =
      v (n + 1) * U n +
      ∑ k ∈ Finset.range (n + 1), (s * term U (s + 1) k +
        (if k = 0 then 0 else U k * delta s k)) := by
    intro n
    simp_rw [hvterm]
    change (∑ k ∈ Finset.range (n + 1), v k • u k) = _
    rw [Finset.sum_range_by_parts]
    simp only [Nat.add_sub_cancel, smul_eq_mul]
    change v n * U n - ∑ k ∈ Finset.range n, (v (k + 1) - v k) * U k = _
    have hk (k : ℕ) :
        s * term U (s + 1) k + (if k = 0 then 0 else U k * delta s k) =
          -((v (k + 1) - v k) * U k) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [hU0]
      rw [if_neg hk, hvterm']
      dsimp [delta, v]
      ring
    simp_rw [hk, Finset.sum_neg_distrib]
    rw [Finset.sum_range_succ]
    ring
  have hlim₁ := (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hu n) hs).hasSum.tendsto_sum_nat
  have hsum₂ := pref_series_summable hC hU (s := s + 1) (by simp; linarith)
  have hc := corr_summable hC hU (lt_trans zero_lt_one hs)
  have hlim₂ := (hsum₂.hasSum.mul_left s |>.add hc.hasSum).tendsto_sum_nat
  have hbound : Tendsto (fun n : ℕ => v (n + 1) * U n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => C * ((n : ℝ) + 1) ^ (1 - s.re))
    · refine Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [norm_mul]
      dsimp only [v]
      rw [Nat.cast_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_cpow_eq_rpow_re_of_pos hpos, neg_re,
        Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      calc
       _ ≤ (((n : ℝ) + 1) ^ (-s.re)) * (C * n) :=
         mul_le_mul_of_nonneg_left (hU n) (by positivity)
       _ ≤ _ := by
         rw [show C * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s.re)) =
           ((n : ℝ) + 1) ^ (-s.re) * (C * ((n : ℝ) + 1)) by ring]
         gcongr
         linarith
    · have h := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa [Function.comp_def, show -(s.re - 1) = 1 - s.re by ring] using h.const_mul C
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h' := hbound.add (hlim₂.comp hsucc)
  simp only [zero_add] at h'
  exact tendsto_nhds_unique (hlim₁.comp hsucc) (h'.congr (fun n => (htel n).symm))

end
end LittlewoodLocal.Discrete

end

section

/- Landau's theorem for a series with nonnegative coefficients. -/

-- Proof adapted and backported from Sky, rh-lab-skewes, LeanClassics/LandauNonneg.lean,
-- d80661d0bf8b4f503f2dceca9ccbf6ea91bda32e (Apache-2.0).
-- https://github.com/ChironTheCentaur/rh-lab-skewes/blob/d80661d0bf8b4f503f2dceca9ccbf6ea91bda32e/LeanClassics/LandauNonneg.lean
-- Mathematical source: Landau (1905), Taylor expansion at a real point and positivity.

open Complex Filter Topology LSeries

noncomputable section

namespace LittlewoodLocal.Landau

open scoped Nat

/-- The iterated `logMul` of a real sequence. -/
lemma logMul_iterate (a : ℕ → ℝ) (n : ℕ) :
    logMul^[n] (fun k => (a k : ℂ)) = fun k : ℕ => ((Real.log k ^ n * a k : ℝ) : ℂ) := by
  induction n with
  | zero => funext k; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    simp only [logMul, ← natCast_log]
    push_cast; ring

/-- The terms of a real L-series at a real point. -/
lemma term_ofReal (b : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    term (fun k => (b k : ℂ)) x k = ((if k = 0 then 0 else b k * (k : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [term_def]
  split_ifs with hk
  · simp
  · rw [Real.rpow_neg (Nat.cast_nonneg k), ← div_eq_mul_inv]
    push_cast
    rw [ofReal_cpow (Nat.cast_nonneg k)]
    simp

lemma summable_of_LSeriesSummable {b : ℕ → ℝ} {x : ℝ}
    (h : LSeriesSummable (fun k => (b k : ℂ)) x) :
    Summable fun k => if k = 0 then 0 else b k * (k : ℝ) ^ (-x) := by
  have : Summable fun k => ((if k = 0 then 0 else b k * (k : ℝ) ^ (-x) : ℝ) : ℂ) := by
    have e := funext (term_ofReal b x)
    unfold LSeriesSummable at h
    rwa [e] at h
  exact Complex.summable_ofReal.mp this

lemma LSeriesSummable_of_summable {b : ℕ → ℝ} {x : ℝ}
    (h : Summable fun k => if k = 0 then 0 else b k * (k : ℝ) ^ (-x)) :
    LSeriesSummable (fun k => (b k : ℂ)) x := by
  unfold LSeriesSummable
  rw [funext (term_ofReal b x)]
  exact Complex.summable_ofReal.mpr h

lemma LSeries_ofReal (b : ℕ → ℝ) (x : ℝ) :
    LSeries (fun k => (b k : ℂ)) x =
      ((∑' k, if k = 0 then 0 else b k * (k : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  simp only [term_ofReal]

/-- A ball of radius `1 + η` about `σ + 1` lies in `{Re s > σ} ∪ B(σ, r)` once `3η < r²`. -/
lemma ball_subset {σ r η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηr : 3 * η < r ^ 2) (hr : 0 < r) :
    Metric.ball ((σ + 1 : ℝ) : ℂ) (1 + η) ⊆ {s : ℂ | σ < s.re} ∪ Metric.ball (σ : ℂ) r := by
  intro z hz
  by_cases hre : σ < z.re
  · exact Or.inl hre
  right
  rw [Metric.mem_ball, dist_eq] at hz ⊢
  push Not at hre
  have h1 : ‖z - ((σ + 1 : ℝ) : ℂ)‖ ^ 2 = (z.re - σ - 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : ‖z - (σ : ℂ)‖ ^ 2 = (z.re - σ) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h3 : ‖z - ((σ + 1 : ℝ) : ℂ)‖ ^ 2 < (1 + η) ^ 2 :=
    pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
  have h4 : ‖z - (σ : ℂ)‖ ^ 2 < r ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hr.le h4

/-- The core of Landau's theorem: an extension past the real point `σ` forces absolute
convergence at some real `y < σ`. -/
theorem exists_summable_lt {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {σ : ℝ}
    (hsum : ∀ x : ℝ, σ < x → LSeriesSummable (fun k => (a k : ℂ)) x)
    {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F ({s : ℂ | σ < s.re} ∪ Metric.ball (σ : ℂ) r))
    (hFL : Set.EqOn F (LSeries fun k => (a k : ℂ)) {s : ℂ | σ < s.re}) :
    ∃ y : ℝ, y < σ ∧ LSeriesSummable (fun k => (a k : ℂ)) y := by
  set A : ℕ → ℂ := fun k => (a k : ℂ) with hA
  set η : ℝ := min 1 (r ^ 2 / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηr : 3 * η < r ^ 2 := by
    have : η ≤ r ^ 2 / 4 := min_le_right _ _
    nlinarith [pow_pos hr 2]
  set p : ℝ := σ + 1 with hp
  set y : ℝ := σ - η / 2 with hy
  set c : ℝ := 1 + η / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hyp : y - p = -c := by rw [hy, hp, hc]; ring
  refine ⟨y, by rw [hy]; linarith, ?_⟩
  -- abscissa of `A` is below `p`
  have habs : abscissaOfAbsConv A < (p : ℂ).re := by
    have hle : abscissaOfAbsConv A ≤ σ :=
      abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hsum
    refine hle.trans_lt ?_
    simp only [ofReal_re]
    exact_mod_cast (show σ < p by rw [hp]; linarith)
  have hHalf : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpmem : (p : ℂ) ∈ {s : ℂ | σ < s.re} := by simp [hp]
  -- Taylor expansion at `p`
  have hball := ball_subset (σ := σ) hη0 hη1 hηr hr
  have hymem : (y : ℂ) ∈ Metric.ball ((σ + 1 : ℝ) : ℂ) (1 + η) := by
    rw [Metric.mem_ball, dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, hy]
    rw [show σ - η / 2 - (σ + 1) = -(1 + η / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball (hF.mono hball) hymem
  -- the real coefficient sums
  set u : ℕ → ℕ → ℝ := fun n k =>
    if k = 0 then 0 else Real.log k ^ n * a k * (k : ℝ) ^ (-p) with hu
  have hu_nonneg : ∀ n k, 0 ≤ u n k := by
    intro n k
    simp only [hu]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg k) n) (ha k))
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hu_summable : ∀ n, Summable (u n) := by
    intro n
    have hs : LSeriesSummable (logMul^[n] A) p :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using habs)
    rw [hA, logMul_iterate] at hs
    simpa [hu] using summable_of_LSeriesSummable hs
  have hderiv : ∀ n, iteratedDeriv n F p = (-1) ^ n * ((∑' k, u n k : ℝ) : ℂ) := by
    intro n
    rw [hFL.iteratedDeriv_of_isOpen hHalf n hpmem, LSeries_iteratedDeriv _ habs, hA,
      logMul_iterate, LSeries_ofReal]
  -- the double series
  set t : ℕ → ℕ → ℝ := fun n k => c ^ n / n ! * u n k with ht
  have ht_nonneg : ∀ n k, 0 ≤ t n k := fun n k =>
    mul_nonneg (div_nonneg (pow_nonneg hc0 n) (Nat.cast_nonneg _)) (hu_nonneg n k)
  have htaylor' : HasSum (fun n => ((c ^ n / n ! * ∑' k, u n k : ℝ) : ℂ)) (F y) := by
    have e : (fun n : ℕ => ((c ^ n / n ! * ∑' k, u n k : ℝ) : ℂ)) = fun n : ℕ =>
        ((n ! : ℂ))⁻¹ • ((y : ℂ) - ((σ + 1 : ℝ) : ℂ)) ^ n • iteratedDeriv n F ((σ + 1 : ℝ) : ℂ) := by
      funext n
      rw [show ((σ + 1 : ℝ) : ℂ) = (p : ℂ) from rfl, hderiv, ← ofReal_sub, hyp, smul_eq_mul,
        smul_eq_mul]
      set S : ℂ := ((∑' k, u n k : ℝ) : ℂ)
      rw [ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast, ofReal_neg, neg_pow]
      have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-(n ! : ℂ)⁻¹ * (c : ℂ) ^ n * S) * h1
    rw [e]
    exact htaylor
  have hrow : HasSum (fun n => ∑' k, t n k) (F y).re := by
    have := Complex.reCLM.hasSum htaylor'
    simp only [Complex.reCLM_apply, ofReal_re] at this
    simpa only [ht, tsum_mul_left] using this
  have hprod : Summable fun q : ℕ × ℕ => t q.1 q.2 :=
    (summable_prod_of_nonneg fun q => ht_nonneg q.1 q.2).mpr
      ⟨fun n => by simpa only [ht] using (hu_summable n).mul_left (c ^ n / n !), hrow.summable⟩
  have hcol := ((summable_prod_of_nonneg fun q => ht_nonneg q.2 q.1).mp hprod.prod_symm).2
  -- sum over `n` first
  have hcol_eq : ∀ k, ∑' n, t n k = if k = 0 then 0 else a k * (k : ℝ) ^ (-y) := by
    intro k
    by_cases hk : k = 0
    · simp [ht, hu, hk]
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hexp : HasSum (fun n : ℕ => (c * Real.log k) ^ n / n !) ((k : ℝ) ^ c) := by
      rw [Real.rpow_def_of_pos hk0, mul_comm (Real.log k), Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have : (fun n => t n k) = fun n => a k * (k : ℝ) ^ (-p) * ((c * Real.log k) ^ n / n !) := by
      funext n
      simp only [ht, hu, hk, if_false]
      rw [mul_pow]; ring
    rw [this, tsum_mul_left, hexp.tsum_eq, if_neg hk, mul_assoc, ← Real.rpow_add hk0]
    congr 2
    rw [hy, hp, hc]; ring
  exact LSeriesSummable_of_summable (by simpa [hcol_eq] using hcol)

/-- **Landau's theorem.** A Dirichlet series with nonnegative coefficients whose abscissa of
absolute convergence is a real number `σ` has no holomorphic extension to `{Re s > σ} ∪ B(σ, r)`
for any `r > 0`. -/
theorem landau_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {σ : ℝ}
    (hσ : abscissaOfAbsConv (fun k => (a k : ℂ)) = σ)
    {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F ({s : ℂ | σ < s.re} ∪ Metric.ball (σ : ℂ) r))
    (hFL : Set.EqOn F (LSeries fun k => (a k : ℂ)) {s : ℂ | σ < s.re}) : False := by
  obtain ⟨y, hyσ, hy⟩ := exists_summable_lt ha
    (fun x hx => LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simp [hσ]; exact_mod_cast hx))
    hr hF hFL
  have := hy.abscissaOfAbsConv_le
  rw [hσ] at this
  simp only [ofReal_re] at this
  exact absurd (EReal.coe_le_coe_iff.mp this) (not_le.mpr hyσ)


end LittlewoodLocal.Landau
end

end

section

/- Removing even prime powers from the logarithmic derivative of zeta. -/

open Complex ArithmeticFunction Set Filter Topology LSeries
open scoped Real

namespace LittlewoodLocal.PrimeSeries

noncomputable section

def v (p : Nat.Primes) (s : ℂ) : ℂ := (p : ℂ) ^ (-s)

def logWeight (p : Nat.Primes) : ℂ := Real.log (p : ℕ)

theorem norm_v (p : Nat.Primes) (s : ℂ) : ‖v p s‖ = (p : ℝ) ^ (-s.re) := by
  rw [v, norm_natCast_cpow_of_pos p.prop.pos, neg_re]

theorem norm_v_le {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : r ≤ s.re) (p : Nat.Primes) :
    ‖v p s‖ ≤ (2 : ℝ) ^ (-r) := by
  rw [norm_v]
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -s.re ≤ -r)).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (neg_nonpos.mpr hr.le))

theorem norm_v_lt_one {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) : ‖v p s‖ < 1 :=
  (norm_v_le hs le_rfl p).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs))

theorem log_primes_rpow_summable {b : ℝ} (hb : 1 < b) :
    Summable fun p : Nat.Primes => Real.log (p : ℕ) * (p : ℝ) ^ (-b) := by
  let d := (b - 1) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hp : Summable fun n : ℕ => (n : ℝ) ^ (d - b) :=
    Real.summable_nat_rpow.mpr (by dsimp [d]; linarith)
  apply (hp.subtype (fun n => n.Prime) |>.mul_left d⁻¹).of_nonneg_of_le
  · intro p; positivity
  · intro p
    have hpos : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.pos
    calc
      _ ≤ ((p : ℕ) : ℝ) ^ d / d * ((p : ℕ) : ℝ) ^ (-b) := by
        gcongr
        exact Real.log_le_rpow_div hpos.le hd
      _ = _ := by
        change (p : ℝ) ^ d / d * (p : ℝ) ^ (-b) = d⁻¹ * (p : ℝ) ^ (d - b)
        rw [sub_eq_add_neg, Real.rpow_add hpos]
        ring

theorem norm_logWeight (p : Nat.Primes) : ‖logWeight p‖ = Real.log (p : ℕ) := by
  rw [logWeight, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]

def oddsTerm (p : Nat.Primes) (s : ℂ) : ℂ := logWeight p * v p s ^ 3 / (1 - v p s ^ 2)

def odds (s : ℂ) : ℂ := ∑' p, oddsTerm p s

theorem norm_oddsTerm_le {r : ℝ} (hr : 1 / 3 < r) {s : ℂ} (hs : r ≤ s.re)
    (p : Nat.Primes) : ‖oddsTerm p s‖ ≤
      (1 - ((2 : ℝ) ^ (-r)) ^ 2)⁻¹ *
        (Real.log (p : ℕ) * (p : ℝ) ^ (-(3 * r))) := by
  have hr0 : 0 < r := by linarith
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hr0)
  have hq0 : 0 ≤ (2 : ℝ) ^ (-r) := by positivity
  have hqd : 0 < 1 - ((2 : ℝ) ^ (-r)) ^ 2 := by nlinarith
  have hdin : 1 - ((2 : ℝ) ^ (-r)) ^ 2 ≤ ‖1 - v p s ^ 2‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (v p s ^ 2)
    simp only [norm_one, norm_pow] at hh
    have hv := pow_le_pow_left₀ (norm_nonneg _) (norm_v_le hr0 hs p) 2
    linarith
  have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.pos
  have hp0 : (0 : ℝ) ≤ (p : ℕ) := by positivity
  have hnum : ‖v p s‖ ^ 3 ≤ (p : ℝ) ^ (-(3 * r)) := by
    rw [norm_v, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 3, ← Real.rpow_mul hp0]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
  rw [oddsTerm, norm_div, norm_mul, norm_pow, norm_logWeight, mul_comm _ (_ * _), ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hnum (Real.log_natCast_nonneg _)) hqd hdin

theorem odds_differentiableAt {s : ℂ} (hs : 1 / 3 < s.re) : DifferentiableAt ℂ odds s := by
  let r := (1 / 3 + s.re) / 2
  have hr : 1 / 3 < r := by dsimp [r]; linarith
  have hrs : r < s.re := by dsimp [r]; linarith
  have hopen : IsOpen {z : ℂ | r < z.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((log_primes_rpow_summable (by linarith : 1 < 3 * r)).mul_left
      (1 - ((2 : ℝ) ^ (-r)) ^ 2)⁻¹) (F := oddsTerm)
    (U := {z : ℂ | r < z.re}) (fun p z hz => by
      have hre : r < z.re := hz
      have hpos : 0 < z.re := by linarith
      have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      have hd : DifferentiableAt ℂ (v p) z := differentiableAt_id.neg.const_cpow (.inl hn)
      have hd0 : 1 - v p z ^ 2 ≠ 0 := by
        apply sub_ne_zero.mpr
        intro h
        have hh := congrArg (fun w : ℂ => ‖w‖) h
        simp only [norm_one, norm_pow] at hh
        nlinarith [norm_v_lt_one hpos p, norm_nonneg (v p z)]
      exact ((hd.pow 3).const_mul (logWeight p)).div
        ((hd.pow 2).const_sub 1) hd0 |>.differentiableWithinAt)
    hopen (fun p z hz => norm_oddsTerm_le hr (le_of_lt hz) p)).differentiableAt
      (hopen.mem_nhds hrs)

theorem oddsTerm_summable {s : ℂ} (hs : 1 / 3 < s.re) : Summable fun p => oddsTerm p s :=
  ((log_primes_rpow_summable (by linarith : 1 < 3 * s.re)).mul_left
    (1 - ((2 : ℝ) ^ (-s.re)) ^ 2)⁻¹).of_norm_bounded
      (norm_oddsTerm_le hs le_rfl)

theorem geometricPrime_sum {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    (∑' k : ℕ, logWeight p * v p s ^ (k + 1)) = logWeight p * v p s / (1 - v p s) := by
  have hx := hasSum_geometric_of_norm_lt_one (norm_v_lt_one hs p)
  calc
    _ = ∑' k : ℕ, (logWeight p * v p s) * v p s ^ k := by
      refine tsum_congr fun k => ?_
      rw [pow_succ', mul_assoc]
    _ = _ := by rw [tsum_mul_left, hx.tsum_eq, div_eq_mul_inv]

def primeLog (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

theorem primeLog_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable primeLog s := by
  have hl : Summable (term (fun n => (vonMangoldt n : ℂ)) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  exact hl.norm.of_norm_bounded fun n => norm_term_le s (n := n) (by
    by_cases hp : n.Prime
    · simp only [primeLog, hp, if_pos, vonMangoldt_apply_prime hp, le_refl]
    · simp [primeLog, hp])

theorem primeLog_eq {s : ℂ} :
    LSeries primeLog s = ∑' p : Nat.Primes, logWeight p * v p s := by
  rw [LSeries_def₀ (by simp [primeLog])]
  simp_rw [div_eq_mul_inv, ← cpow_neg]
  let f (n : ℕ) : ℂ := primeLog n * (n : ℂ) ^ (-s)
  change (∑' n, f n) = _
  rw [← tsum_subtype_eq_of_support_subset (f := f)
    (s := {n | n.Prime}) (by intro n hn; contrapose! hn; change ¬n.Prime at hn; simp [f, primeLog, hn])]
  exact tsum_congr fun p => by
    have hp : (p : ℕ).Prime := p.prop
    simp [f, logWeight, v, primeLog, hp]

theorem mangoldt_geo {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) =
      ∑' p : Nat.Primes, logWeight p * v p s / (1 - v p s) := by
  rw [logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  let f (n : ℕ) : ℂ := (vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)
  rw [LSeries_def₀ (by simp)]
  simp_rw [div_eq_mul_inv, ← cpow_neg]
  change (∑' n, f n) = _
  have hf : Summable f := by
    have h : Summable (term (fun n => (vonMangoldt n : ℂ)) s) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    exact h.congr fun n => by
      rw [term_of_ne_zero' (s := s) (by rintro rfl; norm_num at hs), div_eq_mul_inv, ← cpow_neg]
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hf
    (by intro n hn; contrapose! hn; simp [f, vonMangoldt_eq_zero_iff.mpr hn])]
  refine tsum_congr fun p => ?_
  rw [← div_eq_mul_inv, ← geometricPrime_sum (zero_lt_one.trans hs) p]
  refine tsum_congr fun k => ?_
  simp only [f, vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime p.prop,
    logWeight, v, Nat.cast_pow]
  rw [← natCast_cpow_natCast_mul, cpow_nat_mul]

theorem geo_summable {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => logWeight p * v p s / (1 - v p s) := by
  let C : ℝ := (1 - (2 : ℝ) ^ (-s.re))⁻¹
  apply ((log_primes_rpow_summable hs).mul_left C).of_norm_bounded
  intro p
  have hq : 0 < 1 - (2 : ℝ) ^ (-s.re) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hdin : 1 - (2 : ℝ) ^ (-s.re) ≤ ‖1 - v p s‖ := by
    have hv := norm_sub_norm_le (1 : ℂ) (v p s)
    simp only [norm_one] at hv
    linarith [norm_v_le (zero_lt_one.trans hs) le_rfl p]
  rw [norm_div, norm_mul, norm_logWeight, norm_v, mul_comm C, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) hq hdin

theorem v_double (p : Nat.Primes) (s : ℂ) : v p (2 * s) = v p s ^ 2 := by
  unfold v
  rw [show -(2 * s) = (2 : ℕ) * (-s) by push_cast; ring, cpow_nat_mul]

theorem primeLog_eq_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries primeLog s =
      -logDeriv riemannZeta s + logDeriv riemannZeta (2 * s) - odds s := by
  have hs2 : 1 < (2 * s).re := by simp [mul_re]; linarith
  rw [primeLog_eq, mangoldt_geo hs, ← neg_neg (logDeriv riemannZeta (2 * s)),
    mangoldt_geo hs2, odds, ← tsum_neg,
    ← (geo_summable hs).tsum_add (geo_summable hs2).neg,
    ← ((geo_summable hs).add (geo_summable hs2).neg).tsum_sub
      (oddsTerm_summable (by linarith))]
  refine tsum_congr fun p => ?_
  simp only [oddsTerm, v_double]
  have hq := norm_v_lt_one (zero_lt_one.trans hs) p
  have h1 : 1 - v p s ≠ 0 := by
    intro h
    have e := sub_eq_zero.mp h
    simpa [← e] using hq
  have h2 : 1 - v p s ^ 2 ≠ 0 := by
    intro h
    have e := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h)
    simp only [norm_one, norm_pow] at e
    nlinarith [norm_nonneg (v p s)]
  have he : 1 - v p s ^ 2 = (1 - v p s) * (1 + v p s) := by ring
  have h3 : 1 + v p s ≠ 0 := by intro h; apply h2; rw [he, h, mul_zero]
  rw [he]
  field_simp
  <;> ring

end
end LittlewoodLocal.PrimeSeries

end

section

/- A polynomial bound and real-axis nonvanishing for regularized zeta. -/

open Set Filter Topology Complex MeasureTheory LSeries
open scoped Real

namespace LittlewoodLocal.Zeta

open Discrete

theorem rePos_open : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem reg_eq {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

theorem reg_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h
  · simp
  rw [reg_eq h]
  exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

def oneSeq (n : ℕ) : ℂ := if n = 0 then 0 else 1

theorem pref_oneSeq : pref oneSeq = fun n : ℕ => (n : ℂ) := by
  funext n
  simp [pref, oneSeq, Finset.sum_range_succ']

theorem reg_eq_corr {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = -corr (fun n : ℕ => (n : ℂ)) s := by
  have hd : DifferentiableOn ℂ (fun s => -corr (fun n : ℕ => (n : ℂ)) s) {s : ℂ | 0 < s.re} := by
    intro z hz
    exact (corr_differentiableAt (C := 1) zero_le_one (by simp) hz).neg.differentiableWithinAt
  have h := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd rePos_open
  refine h.eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd rePos_open)
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected (by norm_num : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with z hz
  have hz' : (1 : ℝ) < z.re := hz
  have H := discreteAbel (u := oneSeq) (by simp [oneSeq])
    (C := 1) zero_le_one (by intro n; unfold oneSeq; split_ifs <;> simp) hz'
  rw [pref_oneSeq] at H
  have h1 : LSeries oneSeq z = riemannZeta z := by
    rw [← LSeries_one_eq_riemannZeta hz']
    exact LSeries_congr (fun {n} hn => by simp [oneSeq, hn]) z
  have h2 : LSeries (fun n : ℕ => (n : ℂ)) (z + 1) = riemannZeta z := by
    rw [← LSeries_one_eq_riemannZeta hz']
    unfold LSeries
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [term_of_ne_zero hn, Pi.one_apply, cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
      cpow_one]
    field_simp
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
  rw [h1, h2] at H
  rw [reg_eq hz1]
  linear_combination -H

theorem norm_reg_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤
      (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)) * ‖s‖ * ‖s + 1‖ := by
  have hpos : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  rw [reg_eq_corr hpos, norm_neg, corr]
  let C := ‖s‖ * ‖s + 1‖
  have hb := corrTerm_bound (U := fun n : ℕ => (n : ℂ)) (C := 1) zero_le_one (by simp) hpos
  have hu := (Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2) : ℝ) < -1)).mul_left C
  have hb' (n : ℕ) : ‖(if n = 0 then 0 else (n : ℂ) * delta s n : ℂ)‖ ≤
      C * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · refine (hb n).trans ?_
      simp only [one_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn)
        (by linarith)
  refine (norm_tsum_le_tsum_norm (hu.of_nonneg_of_le (fun _ => norm_nonneg _) hb')).trans ?_
  calc
    _ ≤ ∑' n : ℕ, C * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
      Summable.tsum_le_tsum hb' (hu.of_nonneg_of_le (fun _ => norm_nonneg _) hb') hu
    _ = _ := by rw [tsum_mul_left]; dsimp [C]; ring

theorem delta_ofReal {x : ℝ} (n : ℕ) :
    delta (x : ℂ) n =
      (((n : ℝ) ^ (-x) - ((n + 1 : ℕ) : ℝ) ^ (-x) -
        x * (n : ℝ) ^ (-x - 1) : ℝ) : ℂ) := by
  unfold Discrete.delta
  push_cast
  rw [ofReal_cpow (by positivity), ofReal_cpow (by positivity),
    ofReal_cpow (by positivity)]
  push_cast
  rfl

theorem delta_ofReal_re_neg {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    (delta (x : ℂ) n).re < 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hle : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  have hd : ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun y : ℝ => y ^ (-x)) (-x * t ^ (-x - 1)) t :=
    fun t ht => Real.hasDerivAt_rpow_const (.inl (hn'.trans_le ht.1).ne')
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (fun y : ℝ => y ^ (-x)) hle
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv, Nat.cast_succ, add_sub_cancel_left, div_one] at he
  rw [delta_ofReal, ofReal_re, Nat.cast_succ]
  have hb := Real.rpow_lt_rpow_of_neg hn' ht.1 (show -x - 1 < 0 by linarith)
  nlinarith [mul_lt_mul_of_pos_left hb hx]

theorem reg_re_pos {x : ℝ} (hx : 0 < x) : 0 < (riemannZeta₁ (x : ℂ)).re := by
  have hx' : 0 < (x : ℂ).re := by simpa
  rw [reg_eq_corr hx', neg_re]
  let f (n : ℕ) := if n = 0 then 0 else (n : ℂ) * delta (x : ℂ) n
  have hs : Summable f := corr_summable (C := 1) zero_le_one (by simp) hx'
  change 0 < -(∑' n, f n).re
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs, ← tsum_neg]
  apply (lt_of_lt_of_le (b := -(f 1).re) ?_ ((hs.map Complex.reCLM Complex.reCLM.continuous).neg.le_tsum 1 ?_))
  · simpa [f] using neg_pos.mpr (delta_ofReal_re_neg hx one_ne_zero)
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f]
    simpa [f, hn0, Complex.mul_re, ← neg_mul] using
      mul_nonneg (Nat.cast_nonneg n) (neg_nonneg.mpr (delta_ofReal_re_neg hx hn0).le)

theorem reg_ne_zero_real {x : ℝ} (hx : 0 < x) : riemannZeta₁ (x : ℂ) ≠ 0 :=
  fun h => (reg_re_pos hx).ne' (by simpa [h])

theorem logDeriv_zeta_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
  have hF : riemannZeta₁ =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    (eventually_ne_nhds hs).mono (fun z h => reg_eq h)
  have hD := ((hasDerivAt_id s).sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta hs).hasDerivAt
  change HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z) _ s at hD
  rw [logDeriv_apply, logDeriv_apply, hF.deriv_eq, hD.deriv, reg_eq hs]
  dsimp
  field_simp [sub_ne_zero.mpr hs]
  ring

end LittlewoodLocal.Zeta

end

section

/- The derivative form of Landau's singularity principle. -/

open Complex Filter Topology Set Metric LSeries

namespace LittlewoodLocal

def rightOf (r : ℝ) : Set ℂ := {z : ℂ | r < z.re}

theorem rightOf_open (r : ℝ) : IsOpen (rightOf r) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem rightOf_convex (r : ℝ) : Convex ℝ (rightOf r) := convex_halfSpace_re_gt r

theorem diffOn_near_of_diffAt {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
  hf.eventually_analyticAt.mono fun _ h => h.differentiableAt

theorem deriv_landau {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {σ R : ℝ}
    (hσ : abscissaOfAbsConv (fun n => (a n : ℂ)) = σ)
    (hσ1 : 1 < σ) (hR : 0 < R) (hR' : R < σ - 1)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball (σ : ℂ) R))
    (hEq : ∀ z ∈ ball (σ : ℂ) R, σ < z.re →
      deriv (fun z => (z - 1) * LSeries (fun n => (a n : ℂ)) z) z = G z) : False := by
  classical
  let F := fun z : ℂ => (z - 1) * LSeries (fun n => (a n : ℂ)) z
  let B := ball (σ : ℂ) R
  let x : ℂ := ((σ + R / 2 : ℝ) : ℂ)
  have hxB : x ∈ B := by
    change dist x (σ : ℂ) < R
    rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [show σ + R / 2 - σ = R / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hxS : x ∈ rightOf σ := by
    change σ < (↑(σ + R / 2) : ℂ).re
    simp; linarith
  obtain ⟨P, hPx, hP⟩ := hG.isExactOn_ball.with_val_at x (F x)
  have hFa (z : ℂ) (hz : z ∈ rightOf σ) :
      DifferentiableAt ℂ (LSeries fun n => (a n : ℂ)) z := by
    apply (LSeries_hasDerivAt ?_).differentiableAt
    rw [hσ]
    exact EReal.coe_lt_coe_iff.mpr hz
  have hFB : EqOn F P (B ∩ rightOf σ) := by
    refine (Metric.isOpen_ball.inter (rightOf_open σ)).eqOn_of_deriv_eq
      ((convex_ball _ _).inter (rightOf_convex σ)).isPreconnected
      (fun z hz => ((differentiableAt_id.sub_const (1 : ℂ)).mul
        (hFa z hz.2)).differentiableWithinAt)
      (fun z hz => (hP z hz.1).differentiableAt.differentiableWithinAt)
      (fun z hz => (hEq z hz.1 hz.2).trans (hP z hz.1).deriv.symm) ⟨hxB, hxS⟩ hPx.symm
  have hB1 (z : ℂ) (hz : z ∈ B) : z - 1 ≠ 0 := by
    intro he
    have h : z = 1 := sub_eq_zero.mp he
    change dist z (σ : ℂ) < R at hz
    rw [dist_eq_norm] at hz
    rw [h, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hz
    linarith
  let E := fun z : ℂ => if z ∈ B then P z / (z - 1) else LSeries (fun n => (a n : ℂ)) z
  have hEB : EqOn E (fun z => P z / (z - 1)) B := fun _ hz => if_pos hz
  have hES : EqOn E (LSeries fun n => (a n : ℂ)) (rightOf σ) := by
    intro z hz
    by_cases h : z ∈ B
    · rw [hEB h]
      change P z / (z - 1) = _
      rw [← hFB ⟨h, hz⟩, div_eq_iff (hB1 z h)]
      unfold F
      ring
    · exact if_neg h
  refine Landau.landau_nonneg ha hσ hR ?_ hES
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rcases hz with hz | hz
  · exact (hFa z hz).congr_of_eventuallyEq
      (eventually_of_mem ((rightOf_open σ).mem_nhds hz) (fun _ hy => hES hy))
  · have hd : DifferentiableAt ℂ (fun y => P y / (y - 1)) z :=
      (hP z hz).differentiableAt.div (differentiableAt_id.sub_const _) (hB1 z hz)
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) (fun _ hy => hEB hy))

end LittlewoodLocal

end

section

/- Local logarithmic singularities obtained from derivatives. -/

open Complex Filter Set Topology Metric

namespace LittlewoodLocal

noncomputable section

theorem logDeriv_split {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (htop : analyticOrderAt f x ≠ ⊤) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧
      ∀ᶠ z in 𝓝[≠] x,
        logDeriv f z = (analyticOrderNatAt f x : ℂ) / (z - x) + H z := by
  have hnat := Nat.cast_analyticOrderNatAt htop
  obtain ⟨g, hga, hg0, he⟩ := (hf.analyticOrderAt_eq_natCast).mp hnat.symm
  refine ⟨logDeriv g, hga.deriv.div hga hg0, ?_⟩
  filter_upwards [(logDeriv_congr_nhds he).filter_mono nhdsWithin_le_nhds,
    hga.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hga.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with z hz hgz hgn hne
  rw [hz]
  simp only [smul_eq_mul]
  have hD : DifferentiableAt ℂ (fun w : ℂ => w - x) z := differentiableAt_id.sub_const x
  have h₀ : z - x ≠ 0 := sub_ne_zero.mpr hne
  rw [logDeriv_mul (f := fun w : ℂ => (w - x) ^ analyticOrderNatAt f x)
    (g := g) z (pow_ne_zero _ h₀) hgn (hD.fun_pow _) hgz.differentiableAt,
    logDeriv_fun_pow hD, logDeriv_apply (fun w : ℂ => w - x)]
  rw [show deriv (fun w : ℂ => w - x) z = 1 from ((hasDerivAt_id z).sub_const x).deriv]
  ring

theorem deriv_eq_pole_limit {F H : ℂ → ℂ} {x c : ℂ}
    (hH : ContinuousAt H x)
    (hEq : ∀ᶠ z in 𝓝 x, x.re < z.re → deriv F z = c / (z - x) + H z) :
    Tendsto (fun u : ℝ => (u : ℂ) * deriv F (x + u)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have hline : Tendsto (fun u : ℝ => x + (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  have hmul : Tendsto (fun u : ℝ => (u : ℂ) * H (x + u)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))).mul (hH.tendsto.comp hline)
  have hsum : Tendsto (fun u : ℝ => c + (u : ℂ) * H (x + u)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa using hmul.const_add c
  refine hsum.congr' ?_
  filter_upwards [hline.eventually hEq, eventually_mem_nhdsWithin] with u hu hu0
  have hu1 : 0 < u := hu0
  have hne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu1.ne'
  rw [hu (by simp; linarith)]
  rw [add_comm x, add_sub_cancel_right]
  field_simp

theorem value_eq_pole_limit {F H : ℂ → ℂ} {x c : ℂ}
    (hF : ∀ z, x.re < z.re → DifferentiableAt ℂ F z)
    (hH : AnalyticAt ℂ H x)
    (hEq : ∀ᶠ z in 𝓝 x, x.re < z.re → deriv F z = c / (z - x) + H z) :
    Tendsto (fun u : ℝ => (u : ℂ) * F (x + u)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((diffOn_near_of_diffAt hH).and hEq)
  let D := ball x r ∩ rightOf x.re
  let y : ℂ := x + (r / 2 : ℝ)
  let L (z : ℂ) := c * Complex.log (z - x)
  have hy : y ∈ D := by
    constructor
    · rw [mem_ball, dist_eq_norm]
      dsimp [y]
      rw [add_comm x, add_sub_cancel_right, norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    · change x.re < y.re
      simp [y]; linarith
  obtain ⟨P, hPy, hP⟩ := DifferentiableOn.isExactOn_ball
    (fun z hz => (hb hz).1.differentiableWithinAt : DifferentiableOn ℂ H (ball x r))
      |>.with_val_at y (F y - L y)
  have hL (z : ℂ) (hz : z ∈ D) : HasDerivAt L (c / (z - x)) z := by
    have hz' : 0 < (z - x).re := by rw [sub_re]; exact sub_pos.mpr (show x.re < z.re from hz.2)
    simpa [L, div_eq_mul_inv] using
      ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl hz'))).comp z
      ((hasDerivAt_id z).sub_const x)).const_mul c
  have hE : EqOn F (fun z => L z + P z) D := by
    refine (isOpen_ball.inter (rightOf_open _)).eqOn_of_deriv_eq
      ((convex_ball _ _).inter (rightOf_convex _)).isPreconnected
      (fun z hz => (hF z hz.2).differentiableWithinAt)
      (fun z hz => ((hL z hz).add (hP z hz.1)).differentiableAt.differentiableWithinAt)
      (fun z hz => ((hb hz.1).2 hz.2).trans (((hL z hz).add (hP z hz.1)).deriv.symm))
      hy ?_
    rw [hPy]
    ring
  have hline : Tendsto (fun u : ℝ => x + (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  have hm : Tendsto (fun u : ℝ => (u : ℂ) * P (x + u)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))).mul
      ((hP x (mem_ball_self hr)).continuousAt.tendsto.comp hline)
  have hlog : Tendsto (fun u : ℝ => (u * Real.log u : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    by simpa only [Real.rpow_one, mul_comm] using
      tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one
  have hlog' : Tendsto (fun u : ℝ => c * ((u * Real.log u : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt.tendsto.comp hlog).const_mul c
  have hsum : Tendsto (fun u : ℝ => c * ((u * Real.log u : ℝ) : ℂ) + (u : ℂ) * P (x + u))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hlog'.add hm
  refine hsum.congr' ?_
  filter_upwards [hline.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)),
    eventually_mem_nhdsWithin] with u hu hu0
  have hu' : 0 < u := hu0
  have hx : x + (u : ℂ) ∈ D := ⟨hu, by change x.re < (x + (u : ℂ)).re; simp; linarith⟩
  rw [hE hx]
  change c * ((u * Real.log u : ℝ) : ℂ) + (u : ℂ) * P (x + u) =
    (u : ℂ) * (L (x + u) + P (x + u))
  unfold L
  rw [add_comm x, add_sub_cancel_right, ← Complex.ofReal_log hu'.le, ofReal_mul]
  ring

end
end LittlewoodLocal

end

section

/- Dirichlet transforms of eventual one-sided bounds for the prime-counting error. -/

open Complex Set Filter Topology LSeries MeasureTheory
open scoped Real

namespace LittlewoodLocal.ErrorTransform

open Discrete Zeta PrimeSeries

noncomputable section

def A : ℕ → ℂ := pref increment

theorem A_eq (n : ℕ) : A n = (discreteError n : ℂ) := by
  simp only [A, pref, increment, ofReal_sub, Finset.sum_sub_distrib, ← ofReal_sum,
    sum_primeIndicator, discreteError, invLogSum]

theorem C0_nonneg : 0 ≤ 1 + lnInv 2 :=
  add_nonneg zero_le_one (inv_nonneg.mpr (Real.log_natCast_nonneg 2))

theorem A_bound (n : ℕ) : ‖A n‖ ≤ (1 + lnInv 2) * n :=
  pref_bound increment_zero C0_nonneg norm_increment_le n

theorem A_summable {w : ℂ} (hw : 2 < w.re) : LSeriesSummable A w :=
  pref_series_summable C0_nonneg A_bound hw

theorem corrA_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (corr A) s :=
  corr_differentiableAt C0_nonneg A_bound hs

theorem logMul_increment {n : ℕ} (hn : n ≠ 0) :
    logMul increment n = (primeLog - 1 + LSeries.delta) n := by
  by_cases h1 : n = 1
  · subst n
    simp [LSeries.logMul, LSeries.delta, primeLog]
  have hn2 : 2 ≤ n := by omega
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : (Real.log (n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hnreal).ne'
  simp only [LSeries.logMul, increment, ← natCast_log, ofReal_sub, primeIndicator, lnInv,
    ofReal_inv, Pi.add_apply, Pi.sub_apply, Pi.one_apply, LSeries.delta, if_neg h1, add_zero]
  by_cases hp : n.Prime
  · simp only [primeLog, hp, if_pos, ofReal_one]
    field_simp
  · simp [primeLog, hp, field]
    simpa only [← natCast_log] using hlog

theorem LSeries_logMul_increment {s : ℂ} (hs : 1 < s.re) :
    LSeries (logMul increment) s = LSeries primeLog s - riemannZeta s + 1 := by
  rw [LSeries_congr (fun {_} hn => logMul_increment hn) s, LSeries_add,
    LSeries_sub (primeLog_summable hs) (LSeriesSummable_one_iff.mpr hs),
    LSeries_delta, Pi.one_apply, LSeries_one_eq_riemannZeta hs]
  · exact (primeLog_summable hs).sub (LSeriesSummable_one_iff.mpr hs)
  · unfold LSeriesSummable
    change Summable fun n => term LSeries.delta s n
    simp only [LSeries.term_delta]
    exact (hasSum_ite_eq 1 (1 : ℂ)).summable

def regularPart (s : ℂ) : ℂ :=
  riemannZeta₀ s - 1 + odds s - deriv (corr A) s - logDeriv riemannZeta₁ (2 * s)

theorem regularPart_diff_of {s : ℂ} (hs : 1 / 3 < s.re) (hz : riemannZeta₁ (2 * s) ≠ 0) :
    DifferentiableAt ℂ regularPart s := by
  have hc : DifferentiableOn ℂ (corr A) (rightOf 0) :=
    fun _ hz => (corrA_diff hz).differentiableWithinAt
  have ha : AnalyticAt ℂ (corr A) s :=
    hc.analyticOnNhd (rightOf_open 0) s (show 0 < s.re by linarith)
  have hrd : Differentiable ℂ (deriv riemannZeta₁) :=
    fun z => (differentiable_riemannZeta₁.analyticAt z).deriv.differentiableAt
  have hL : DifferentiableAt ℂ (logDeriv riemannZeta₁) (2 * s) :=
    (hrd (2 * s)).div (differentiable_riemannZeta₁ _) hz
  exact ((((differentiable_riemannZeta₀ s).sub_const 1).add
    (odds_differentiableAt (by linarith))).sub ha.deriv.differentiableAt).sub
    (hL.comp s (differentiableAt_id.const_mul 2))

theorem regularPart_diff {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    DifferentiableAt ℂ regularPart s :=
  regularPart_diff_of (by linarith) (reg_ne_zero_of_one_le_re (by simp [mul_re]; linarith))

theorem regularPart_analytic {s : ℂ} (hs : 1 / 2 ≤ s.re) : AnalyticAt ℂ regularPart s := by
  let D := rightOf (1 / 3) ∩ {z : ℂ | riemannZeta₁ (2 * z) ≠ 0}
  have ho : IsOpen D := (rightOf_open _).inter
    ((differentiable_riemannZeta₁.continuous.comp (continuous_const.mul continuous_id)).isOpen_preimage
      _ isOpen_compl_singleton)
  have hd : DifferentiableOn ℂ regularPart D := fun _ hz =>
    (regularPart_diff_of hz.1 hz.2).differentiableWithinAt
  exact hd.analyticOnNhd ho s ⟨show 1 / 3 < s.re by linarith,
    reg_ne_zero_of_one_le_re (by simp [mul_re]; linarith)⟩

def mainPart (s : ℂ) : ℂ := (2 * s - 1)⁻¹ + regularPart s

theorem mainPart_diff {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ mainPart s := by
  have h0 : 2 * s - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [mul_re] at hh
    linarith
  exact (((differentiableAt_id.const_mul (2 : ℂ)).sub_const 1).inv h0).add
    (regularPart_diff hs.le)

def F0 (s : ℂ) : ℂ := s * LSeries A (s + 1)

theorem F0_eq {s : ℂ} (hs : 1 < s.re) :
    F0 s = LSeries increment s - corr A s := by
  unfold F0 A
  linear_combination -(discreteAbel increment_zero C0_nonneg norm_increment_le hs)

theorem F0_hasDerivAt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt F0 (logDeriv riemannZeta₁ s + mainPart s) s := by
  have ha : abscissaOfAbsConv increment ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨_, fun n _ => norm_increment_le n⟩
  have hb : abscissaOfAbsConv increment < (s.re : EReal) :=
    ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  have hd := (LSeries_hasDerivAt hb).sub
    (corrA_diff (by linarith : 0 < s.re)).hasDerivAt
  have hd' : HasDerivAt F0 (-LSeries (logMul increment) s - deriv (corr A) s) s :=
    hd.congr_of_eventuallyEq
      (eventually_of_mem ((rightOf_open 1).mem_nhds hs) (fun _ hz => F0_eq hz))
  convert hd' using 1
  have h2 : 1 < (2 * s).re := by simp [mul_re]; linarith
  have hne : s ≠ 1 := fun h => by simpa [h] using hs
  have hne' : 2 * s ≠ 1 := fun h => by simpa [h] using h2
  rw [LSeries_logMul_increment hs, primeLog_eq_logDeriv hs,
      logDeriv_zeta_eq hne (riemannZeta_ne_zero_of_one_le_re hs.le),
      logDeriv_zeta_eq hne' (riemannZeta_ne_zero_of_one_le_re h2.le),
      riemannZeta_eq_inv_sub_add hne]
  unfold mainPart regularPart
  ring

def tail (q C : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  if n < N then 0 else q * discreteError n + C

def B (q C : ℝ) (N : ℕ) : ℕ → ℂ := fun n => (tail q C N n : ℂ)

def offset (q C : ℝ) (N : ℕ) (n : ℕ) : ℂ :=
  if n < N then -((q : ℂ) * A n + (C : ℂ)) else 0

theorem offset_abscissa (q C : ℝ) (N : ℕ) :
    abscissaOfAbsConv (offset q C N) = ⊥ := by
  rw [LSeries.abscissaOfAbsConv_congr' (g := 0) ?_]
  · apply le_antisymm _ bot_le
    apply abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
    intro w _
    change Summable (term (0 : ℕ → ℂ) (w : ℂ))
    refine (summable_zero : Summable (0 : ℕ → ℂ)).congr ?_
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [term_of_ne_zero hn]
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [offset, not_lt.mpr hn]

theorem offset_summable (q C : ℝ) (N : ℕ) (w : ℂ) :
    LSeriesSummable (offset q C N) w := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [offset_abscissa]
  simp

theorem B_eq (q C : ℝ) (N : ℕ) : B q C N = ((q : ℂ) • A + (C : ℂ) • 1) + offset q C N := by
  funext n
  simp only [B, tail, offset, A_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  split_ifs <;> push_cast <;> ring

theorem B_summable (q C : ℝ) (N : ℕ) {w : ℂ} (hw : 2 < w.re) :
    LSeriesSummable (B q C N) w := by
  rw [B_eq]
  exact (((A_summable hw).smul q).add ((LSeriesSummable_one_iff.mpr
    (by linarith : 1 < w.re)).smul C)).add (offset_summable q C N w)

theorem B_abscissa_le_two (q C : ℝ) (N : ℕ) :
    abscissaOfAbsConv (B q C N) ≤ ((2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hw => B_summable q C N (by simpa using hw)

def K (q C : ℝ) (N : ℕ) (w : ℂ) : ℂ :=
  (w - 1) * ((C : ℂ) * riemannZeta w + LSeries (offset q C N) w)

theorem K_diff (q C : ℝ) (N : ℕ) {w : ℂ} (hw : w ≠ 1) :
    DifferentiableAt ℂ (K q C N) w := by
  have ho := LSeries_hasDerivAt (f := offset q C N) (s := w) (by simp [offset_abscissa])
  exact (differentiableAt_id.sub_const 1).mul
    (((differentiableAt_riemannZeta hw).const_mul C).add ho.differentiableAt)

def F (q C : ℝ) (N : ℕ) (w : ℂ) : ℂ := (w - 1) * LSeries (B q C N) w

theorem F_eq (q C : ℝ) (N : ℕ) {w : ℂ} (hw : 2 < w.re) :
    F q C N w = (q : ℂ) * F0 (w - 1) + K q C N w := by
  simp only [F, F0, K, B_eq]
  rw [LSeries_add, LSeries_add, LSeries_smul, LSeries_smul,
    LSeries_one_eq_riemannZeta (by linarith), sub_add_cancel]
  · ring
  · exact (A_summable hw).smul q
  · exact (LSeriesSummable_one_iff.mpr (by linarith : 1 < w.re)).smul C
  · exact ((A_summable hw).smul q).add ((LSeriesSummable_one_iff.mpr (by linarith : 1 < w.re)).smul C)
  · exact offset_summable q C N w

def Z (w : ℂ) : ℂ := riemannZeta₁ (w - 1)

theorem Z_diff : Differentiable ℂ Z :=
  differentiable_riemannZeta₁.comp (differentiable_id.sub_const 1)

theorem deriv_Z (w : ℂ) : deriv Z w = deriv riemannZeta₁ (w - 1) :=
  (((differentiable_riemannZeta₁ (w - 1)).hasDerivAt.comp w
    ((hasDerivAt_id w).sub_const 1)).deriv.trans (mul_one _))

def V (q C : ℝ) (N : ℕ) (w : ℂ) : ℂ :=
  (q : ℂ) * mainPart (w - 1) + deriv (K q C N) w

theorem V_diff (q C : ℝ) (N : ℕ) {w : ℂ} (hw : 3 / 2 < w.re) :
    DifferentiableAt ℂ (V q C N) w := by
  have hd : DifferentiableOn ℂ (K q C N) ({1}ᶜ : Set ℂ) :=
    fun z hz => (K_diff q C N hz).differentiableWithinAt
  have hK : AnalyticAt ℂ (K q C N) w := hd.analyticOnNhd isOpen_compl_singleton w
    (by intro h; simp at h; subst w; norm_num at hw)
  have hw' : 1 / 2 < (w - 1).re := by simp; linarith
  exact (((mainPart_diff hw').comp w (differentiableAt_id.sub_const 1)).const_mul (q : ℂ)).add
    hK.deriv.differentiableAt

theorem F_diff (q C : ℝ) (N : ℕ) {w : ℂ}
    (hw : abscissaOfAbsConv (B q C N) < (w.re : EReal)) :
    DifferentiableAt ℂ (F q C N) w :=
  (differentiableAt_id.sub_const 1).mul (LSeries_hasDerivAt hw).differentiableAt

theorem F_deriv_large (q C : ℝ) (N : ℕ) {w : ℂ} (hw : 2 < w.re) :
    Z w * deriv (F q C N) w = (q : ℂ) * deriv Z w + Z w * V q C N w := by
  have hw' : 1 < (w - 1).re := by simp; linarith
  have hw0 : w ≠ 1 := fun h => by simpa [h] using hw
  have hd := (((F0_hasDerivAt hw').comp w ((hasDerivAt_id w).sub_const 1)).const_mul
    (q : ℂ)).add (K_diff q C N hw0).hasDerivAt
  have hE : F q C N =ᶠ[𝓝 w] (fun y => (q : ℂ) * F0 (y - 1) + K q C N y) :=
    eventually_of_mem ((rightOf_open 2).mem_nhds hw) fun z hz => F_eq q C N hz
  have hh := hd.congr_of_eventuallyEq hE
  rw [hh.deriv, V, deriv_Z]
  simp only [Z, logDeriv_apply, id_eq, mul_one]
  have hn : riemannZeta₁ (w - 1) ≠ 0 := reg_ne_zero_of_one_le_re hw'.le
  field_simp
  ring

theorem F_deriv_identity (q C : ℝ) (N : ℕ) {a : ℝ} (ha : 3 / 2 ≤ a)
    (hB : abscissaOfAbsConv (B q C N) ≤ (a : EReal)) {w : ℂ} (hw : a < w.re) :
    Z w * deriv (F q C N) w = (q : ℂ) * deriv Z w + Z w * V q C N w := by
  have hFdiff : DifferentiableOn ℂ (F q C N) (rightOf a) := fun z hz =>
    (F_diff q C N (hB.trans_lt (EReal.coe_lt_coe_iff.mpr hz))).differentiableWithinAt
  have hVdiff : DifferentiableOn ℂ (V q C N) (rightOf a) := fun z hz =>
    (V_diff q C N (ha.trans_lt hz)).differentiableWithinAt
  have hFa := hFdiff.analyticOnNhd (rightOf_open a)
  have hVa := hVdiff.analyticOnNhd (rightOf_open a)
  have hZ : AnalyticOnNhd ℂ Z (rightOf a) := fun z _ => Z_diff.analyticAt z
  have hFD : AnalyticOnNhd ℂ (deriv (F q C N)) (rightOf a) := fun z hz => (hFa z hz).deriv
  have hZD : AnalyticOnNhd ℂ (deriv Z) (rightOf a) := fun z hz => (hZ z hz).deriv
  have h1 := hZ.mul hFD
  have hq : AnalyticOnNhd ℂ (fun _ : ℂ => (q : ℂ)) (rightOf a) := analyticOnNhd_const
  have h2 := (hq.mul hZD).add (hZ.mul hVa)
  change AnalyticOnNhd ℂ (fun z => (q : ℂ) * deriv Z z + Z z * V q C N z) (rightOf a) at h2
  let v : ℂ := ((max a 2 + 1 : ℝ) : ℂ)
  have hv : v ∈ rightOf a := by
    change a < (↑(max a 2 + 1) : ℂ).re
    simp only [ofReal_re]
    linarith [le_max_left a (2 : ℝ)]
  have hv2 : v ∈ rightOf 2 := by
    change 2 < (↑(max a 2 + 1) : ℂ).re
    simp only [ofReal_re]
    linarith [le_max_right a (2 : ℝ)]
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (rightOf_convex a).isPreconnected hv
    (eventually_of_mem ((rightOf_open 2).mem_nhds hv2) fun z hz => F_deriv_large q C N hz) hw

theorem B_abscissa_le (q C : ℝ) (N : ℕ) (h : ∀ n, 0 ≤ tail q C N n) :
    abscissaOfAbsConv (B q C N) ≤ ((3 / 2 : ℝ) : EReal) := by
  by_contra hle
  push Not at hle
  obtain ⟨a, ha⟩ : ∃ a : ℝ, abscissaOfAbsConv (B q C N) = a := by
    have hB := B_abscissa_le_two q C N
    induction hA : abscissaOfAbsConv (B q C N) with
    | bot => rw [hA] at hle; exact False.elim (not_lt_of_ge bot_le hle)
    | top => rw [hA] at hB; exact False.elim (not_le_of_gt (EReal.coe_lt_top _) hB)
    | coe b => exact ⟨b, rfl⟩
  have ha0 : 3 / 2 < a := by rw [ha] at hle; exact EReal.coe_lt_coe_iff.mp hle
  have ha1 : 1 < a := by linarith
  have haZ : Z (a : ℂ) ≠ 0 := by
    rw [Z, ← ofReal_one, ← ofReal_sub]
    exact reg_ne_zero_real (by linarith)
  let G (z : ℂ) := (q : ℂ) * deriv Z z / Z z + V q C N z
  have hO : ∀ᶠ w in 𝓝 (a : ℂ), 3 / 2 < w.re := (rightOf_open _).mem_nhds
    (show (a : ℂ) ∈ rightOf (3 / 2) from ha0)
  have hN : ∀ᶠ z in 𝓝 (a : ℂ), Z z ≠ 0 := Z_diff.continuous.continuousAt.eventually_ne haZ
  have hD : ∀ᶠ w in 𝓝 (a : ℂ), DifferentiableAt ℂ G w := by
    filter_upwards [hO, hN] with w hw hwZ
    exact ((((Z_diff.analyticAt w).deriv.differentiableAt).const_mul (q : ℂ)).div
      (Z_diff _) hwZ).add (V_diff q C N hw)
  have hboth := hD.and hN
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp hboth
  let R := min r ((a - 1) / 2)
  have hR : 0 < R := lt_min hr (by linarith)
  have hR' : R < a - 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hBR : Metric.ball (a : ℂ) R ⊆ Metric.ball (a : ℂ) r := Metric.ball_subset_ball (min_le_left _ _)
  apply deriv_landau h ha ha1 hR hR'
  · exact fun z hz => (hrb (hBR hz)).1.differentiableWithinAt
  · intro z hz hza
    have hm := F_deriv_identity q C N ha0.le ha.le hza
    have hn := (hrb (hBR hz)).2
    change deriv (F q C N) z = G z
    dsimp [G]
    rw [← sub_eq_iff_eq_add, eq_div_iff hn]
    linear_combination hm

end
end LittlewoodLocal.ErrorTransform

end

section

/- Boundary residues forced by a signed prime-counting error. -/

open Complex LSeries Filter Set Topology

namespace LittlewoodLocal.ErrorTransform

open Zeta

noncomputable section

theorem Z_order_finite (w : ℂ) : analyticOrderAt Z w ≠ ⊤ := by
  have hZ : AnalyticOnNhd ℂ Z (Set.univ : Set ℂ) := fun z _ => Z_diff.analyticAt z
  have hZ2 : Z (2 : ℂ) ≠ 0 := by norm_num [Z]
  exact hZ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial
    (((Z_diff.analyticAt 2).analyticOrderAt_eq_zero.mpr hZ2).trans_ne (by simp))

theorem Z_ne_zero_of_tail {q C : ℝ} {N : ℕ} (hq : q ≠ 0)
    (hn : ∀ n, 0 ≤ tail q C N n) {w : ℂ} (hw : 3 / 2 < w.re) : Z w ≠ 0 := by
  let a : ℝ := 3 / 2
  have hab := B_abscissa_le q C N hn
  let G (z : ℂ) := (deriv (F q C N) z - V q C N z) / (q : ℂ)
  have hD : DifferentiableOn ℂ (F q C N) (rightOf a) := fun z hz =>
    (F_diff q C N (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hz))).differentiableWithinAt
  have hV : DifferentiableOn ℂ (V q C N) (rightOf a) := fun _ hz =>
    (V_diff q C N hz).differentiableWithinAt
  have hG : AnalyticAt ℂ G w :=
    ((hD.analyticOnNhd (rightOf_open a) w hw).deriv.sub
      (hV.analyticOnNhd (rightOf_open a) w hw)).div analyticAt_const
        (ofReal_ne_zero.mpr hq)
  have he : deriv Z =ᶠ[𝓝 w] Z * G := by
    filter_upwards [(rightOf_open a).mem_nhds (show w ∈ rightOf a from hw)] with z hz
    have h := F_deriv_identity q C N (by rfl : 3 / 2 ≤ a) hab hz
    change deriv Z z = Z z * ((deriv (F q C N) z - V q C N z) / (q : ℂ))
    rw [← mul_div_assoc, eq_div_iff (ofReal_ne_zero.mpr hq)]
    linear_combination -h
  intro hz
  have hZ := Z_diff.analyticAt w
  have h := hZ.analyticOrderAt_deriv_add_one
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hZ hG] at h
  simp only [hz, sub_zero] at h
  have hab' := (ENat.lt_add_one_iff (Z_order_finite w)).mpr le_rfl
  exact (not_lt_of_ge (show analyticOrderAt Z w + 1 ≤ analyticOrderAt Z w by
    calc
      _ ≤ (analyticOrderAt Z w + analyticOrderAt G w) + 1 := by
        have hle : analyticOrderAt Z w ≤ analyticOrderAt Z w + analyticOrderAt G w := le_self_add
        exact add_le_add_left hle 1
      _ = _ := h)) hab'

def line (t : ℝ) : ℂ := (3 / 2 : ℂ) + (t : ℂ) * I

theorem line_re (t : ℝ) : (line t).re = 3 / 2 := by simp [line, add_re]

theorem line_im (t : ℝ) : (line t).im = t := by simp [line, add_im]

def mult (t : ℝ) : ℕ := analyticOrderNatAt Z (line t)

def squareMass (t : ℝ) : ℂ := if t = 0 then 1 / 2 else 0

theorem mult_zero : mult 0 = 0 := by
  have hZ : Z (line 0) ≠ 0 := by
    have he : line 0 - 1 = ((1 / 2 : ℝ) : ℂ) := by norm_num [line]
    exact (show riemannZeta₁ (line 0 - 1) ≠ 0 by rw [he]; exact reg_ne_zero_real (by norm_num))
  simp [mult, analyticOrderNatAt, (Z_diff.analyticAt _).analyticOrderAt_eq_zero.mpr hZ]

theorem K_analytic (q C : ℝ) (N : ℕ) {w : ℂ} (h : w ≠ 1) : AnalyticAt ℂ (K q C N) w := by
  have hd : DifferentiableOn ℂ (K q C N) ({1}ᶜ : Set ℂ) :=
    fun z hz => (K_diff q C N hz).differentiableWithinAt
  exact hd.analyticOnNhd isOpen_compl_singleton w h

theorem V_split (q C : ℝ) (N : ℕ) (t : ℝ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (line t) ∧
      ∀ᶠ z in 𝓝 (line t),
        V q C N z = (q : ℂ) * squareMass t / (z - line t) + H z := by
  have hr : 1 / 2 ≤ (line t - 1).re := by rw [sub_re, line_re, one_re]; norm_num
  have hne : line t ≠ 1 := by intro h; have := line_re t; rw [h, one_re] at this; norm_num at this
  let J (w : ℂ) := (q : ℂ) * regularPart (w - 1) + deriv (K q C N) w
  have hsub : AnalyticAt ℂ (fun w : ℂ => w - 1) (line t) :=
    analyticAt_id.sub analyticAt_const
  have hR : AnalyticAt ℂ (fun w : ℂ => regularPart (w - 1)) (line t) :=
    (regularPart_analytic hr).comp (f := fun w : ℂ => w - 1) hsub
  have hJ : AnalyticAt ℂ J (line t) :=
    (analyticAt_const.mul hR).add (K_analytic q C N hne).deriv
  by_cases ht : t = 0
  · subst t
    refine ⟨J, hJ, Eventually.of_forall fun z => ?_⟩
    simp only [J, V, mainPart, squareMass, if_true]
    have hz : 2 * (z - 1) - 1 = 2 * (z - line 0) := by simp [line]; ring
    rw [hz, mul_inv, div_eq_mul_inv, one_div]
    ring
  · have hn : 2 * (line t - 1) - 1 ≠ 0 := by
      intro h
      apply ht
      have hi := congrArg Complex.im h
      simp [mul_im, line_im] at hi
      linarith
    refine ⟨fun w => (q : ℂ) * (2 * (w - 1) - 1)⁻¹ + J w, ?_, ?_⟩
    · have hP : AnalyticAt ℂ (fun w : ℂ => 2 * (w - 1) - 1) (line t) :=
        (analyticAt_const.mul hsub).sub analyticAt_const
      exact (analyticAt_const.mul (hP.inv hn)).add hJ
    · exact Eventually.of_forall fun z => by simp only [V, mainPart, squareMass, J, ht,
        if_false, mul_zero, zero_div, zero_add, mul_add, add_assoc]

theorem F_pole {q C : ℝ} {N : ℕ} (hq : q ≠ 0)
    (hb : ∀ n, 0 ≤ tail q C N n) (t : ℝ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (line t) ∧
      ∀ᶠ z in 𝓝 (line t), (line t).re < z.re →
        deriv (F q C N) z =
          (q : ℂ) * ((mult t : ℂ) + squareMass t) / (z - line t) + H z := by
  obtain ⟨H₁, h₁, he₁⟩ := logDeriv_split (Z_diff.analyticAt (line t)) (Z_order_finite _)
  obtain ⟨H₂, h₂, he₂⟩ := V_split q C N t
  let H (z : ℂ) := (q : ℂ) * H₁ z + H₂ z
  refine ⟨H, (analyticAt_const.mul h₁).add h₂, ?_⟩
  rw [eventually_nhdsWithin_iff] at he₁
  filter_upwards [he₁, he₂] with z hz₁ hz₂ hz
  have hzr : 3 / 2 < z.re := by rwa [← line_re t]
  have hn : Z z ≠ 0 := Z_ne_zero_of_tail hq hb hzr
  have hz' : z ∈ ({line t}ᶜ : Set ℂ) := by
    intro hz'; have h' := congrArg Complex.re hz'
    linarith
  have hid := F_deriv_identity q C N le_rfl (B_abscissa_le q C N hb) hzr
  have hD : deriv (F q C N) z = (q : ℂ) * logDeriv Z z + V q C N z := by
    rw [← sub_eq_iff_eq_add, logDeriv_apply, ← mul_div_assoc, eq_div_iff hn]
    linear_combination hid
  rw [hD, hz₁ hz', hz₂]
  simp only [H, mult]
  ring

def boundaryCoeff (q : ℝ) (t : ℝ) : ℂ :=
  -((q : ℂ) * ((mult t : ℂ) + squareMass t)) / (line t - 1)

theorem profile_limit {q C : ℝ} {N : ℕ} (hq : q ≠ 0)
    (hb : ∀ n, 0 ≤ tail q C N n) (t : ℝ) :
    Tendsto (fun u : ℝ => (u : ℂ) * LSeries (logMul (B q C N)) (line t + u))
      (𝓝[>] (0 : ℝ)) (𝓝 (boundaryCoeff q t)) := by
  obtain ⟨H, hH, hEq⟩ := F_pole hq hb t
  have hab := B_abscissa_le q C N hb
  have hFD := fun (z : ℂ) (hz : (line t).re < z.re) => F_diff q C N
    (hab.trans_lt (EReal.coe_lt_coe_iff.mpr (by rwa [← line_re t])))
  have hd := deriv_eq_pole_limit hH.continuousAt hEq
  have hv := value_eq_pole_limit hFD hH hEq
  have hline : Tendsto (fun u : ℝ => line t + (u : ℂ) - 1) (𝓝[>] (0 : ℝ))
      (𝓝 (line t - 1)) := by
    simpa using ((tendsto_const_nhds (x := line t)).add
      (continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))).sub_const 1
  have hzero : line t - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [sub_re, one_re, zero_re, line_re] at h'
    norm_num at h'
  have ht := hv.div hline hzero
  have h := (ht.sub hd).div hline hzero
  simp only [zero_div, zero_sub, boundaryCoeff] at h ⊢
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  let w := line t + (u : ℂ)
  have hw : 3 / 2 < w.re := by simp [w, add_re, line_re]; exact hu
  have hun : w - 1 ≠ 0 := by
    intro e
    have er := congrArg Complex.re e
    simp [sub_re] at er
    linarith
  have hD := ((hasDerivAt_id w).sub_const (1 : ℂ)).mul
    (LSeries_hasDerivAt (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hw)))
  have hdf : HasDerivAt (F q C N) _ w := hD
  change (((u : ℂ) * F q C N w) / (w - 1) - (u : ℂ) * deriv (F q C N) w) /
    (w - 1) = (u : ℂ) * LSeries (logMul (B q C N)) w
  rw [hdf.deriv]
  simp only [F, id_eq, one_mul]
  field_simp
  ring

theorem boundaryCoeff_zero (q : ℝ) : boundaryCoeff q 0 = -(q : ℂ) := by
  norm_num [boundaryCoeff, mult_zero, squareMass, line]
  ring

theorem frequently_discrete_lt (a : ℝ) : ∃ᶠ n : ℕ in atTop, discreteError n < a := by
  by_contra he
  have hE : ∀ᶠ n : ℕ in atTop, a ≤ discreteError n :=
    (not_frequently.mp he).mono fun _ h => le_of_not_gt h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hE
  have hb : ∀ n, 0 ≤ tail 1 (-a) N n := by
    intro n
    unfold tail
    split_ifs with hn
    · exact le_rfl
    · linarith [hN n (le_of_not_gt hn)]
  have h := profile_limit (one_ne_zero : (1 : ℝ) ≠ 0) hb 0
  rw [boundaryCoeff_zero] at h
  have hnonneg : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ((u : ℂ) * LSeries (logMul (B 1 (-a) N)) (line 0 + u)).re := by
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    have hu' : 0 ≤ u := le_of_lt (show 0 < u from hu)
    have eqp : line 0 + (u : ℂ) = ((3 / 2 + u : ℝ) : ℂ) := by norm_num [line]
    simp only [eqp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have e : logMul (B 1 (-a) N) =
        fun n : ℕ => ((Real.log n * tail 1 (-a) N n : ℝ) : ℂ) := by
      funext n
      simp only [logMul, B, ← natCast_log, ofReal_mul]
    rw [e, Landau.LSeries_ofReal, ofReal_re]
    refine mul_nonneg hu' (tsum_nonneg fun n => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (hb _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h) hnonneg
  norm_num at this

end
end LittlewoodLocal.ErrorTransform

end

section

/- Finite positive test polynomials with controlled Fourier coefficients. -/

open Finset Function Complex

namespace LittlewoodLocal.Spectral

noncomputable section

def Positive (f : ℝ → ℂ) : Prop :=
  ∀ (s : Finset ℝ) (v : ℝ → ℂ),
    0 ≤ (∑ a ∈ s, ∑ b ∈ s, v a * (starRingEnd ℂ) (v b) * f (a - b)).re

def corr (p : ℝ →₀ ℝ) (t : ℝ) : ℝ := ∑' x : ℝ, p x * p (x - t)

theorem summable_finsupp_mul (p : ℝ →₀ ℝ) (f : ℝ → ℝ) :
    Summable fun x : ℝ => p x * f x := by
  apply summable_of_hasFiniteSupport
  exact p.hasFiniteSupport.subset fun x hx => fun h => hx (by simp [h])

theorem corr_eq_sum (p : ℝ →₀ ℝ) (t : ℝ) :
    corr p t = ∑ x ∈ p.support, p x * p (x - t) := by
  rw [corr, tsum_eq_sum]
  intro x hx
  rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

theorem corr_nonneg {p : ℝ →₀ ℝ} (hp : ∀ x, 0 ≤ p x) (t : ℝ) : 0 ≤ corr p t :=
  tsum_nonneg fun x => mul_nonneg (hp x) (hp (x - t))

theorem corr_le_zero (p : ℝ →₀ ℝ) (t : ℝ) : corr p t ≤ corr p 0 := by
  unfold corr
  simp only [sub_zero]
  have hs := summable_finsupp_mul p p
  have ht := summable_finsupp_mul p (fun x => p (x - t))
  have hT : Summable (fun x : ℝ => p (x - t) * p (x - t)) :=
    (Equiv.subRight t).summable_iff.mpr hs
  have he : (∑' x : ℝ, p (x - t) * p (x - t)) = ∑' x : ℝ, p x * p x :=
    (Equiv.subRight t).tsum_eq (fun x => p x * p x)
  have hle := Summable.tsum_le_tsum (fun x : ℝ =>
    show 2 * (p x * p (x - t)) ≤ p x * p x + p (x - t) * p (x - t) by
      nlinarith [sq_nonneg (p x - p (x - t))]) (ht.mul_left 2) (hs.add hT)
  simp only [tsum_mul_left, Summable.tsum_add hs hT, he] at hle
  linarith

def testPoly (s : Finset ℝ) : ℝ →₀ ℝ :=
  ∑ j ∈ s.powerset, Finsupp.single (∑ a ∈ j, a) 1

theorem testPoly_nonneg (s : Finset ℝ) (x : ℝ) : 0 ≤ testPoly s x := by
  simp only [testPoly, Finsupp.finsetSum_apply, Finsupp.single_apply]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem testPoly_one_le (s : Finset ℝ) : 1 ≤ testPoly s 0 := by
  simp only [testPoly, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simpa using Finset.single_le_sum
    (f := fun j : Finset ℝ => if (∑ a ∈ j, a) = 0 then (1 : ℝ) else 0)
    (fun j (_ : j ∈ s.powerset) => by split_ifs <;> norm_num)
    (Finset.empty_mem_powerset s)

theorem testPoly_insert {s : Finset ℝ} {t : ℝ} (ht : t ∉ s) (x : ℝ) :
    testPoly (insert t s) x = testPoly s x + testPoly s (x - t) := by
  classical
  have hi (j : Finset ℝ) (hj : j ∈ s.powerset) : t ∉ j := fun h => ht ((mem_powerset.mp hj) h)
  have hd : Disjoint s.powerset (s.powerset.image (insert t)) := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj'
    exact hi (insert t k) hj (mem_insert_self _ _)
  have hj : Set.InjOn (insert t) (↑s.powerset : Set (Finset ℝ)) := by
    intro s₁ h₁ s₂ h₂ h
    have h₁' := hi s₁ h₁
    have h₂' := hi s₂ h₂
    ext a
    by_cases ha : a = t
    · simp [ha, h₁', h₂']
    · have hh := congrArg (fun u : Finset ℝ => a ∈ u) h
      simpa [ha] using hh
  unfold testPoly
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hj,
    Finsupp.add_apply]
  simp only [Finsupp.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_insert (hi j hj), Finsupp.single_apply, Finsupp.single_apply]
  congr 1
  exact propext ⟨by intro he; linarith, by intro he; linarith⟩

theorem corr_addShift (P p : ℝ →₀ ℝ) (t u : ℝ)
    (hp : ∀ x, P x = p x + p (x - t)) :
    corr P u = 2 * corr p u + corr p (u - t) + corr p (u + t) := by
  have hs (a : ℝ) := summable_finsupp_mul p (fun x => p (x - a))
  have hshift (a : ℝ) : Summable (fun x => p (x - t) * p ((x - t) - a)) :=
    (Equiv.subRight t).summable_iff.mpr (hs a)
  have he (a : ℝ) : (∑' x, p (x - t) * p ((x - t) - a)) = corr p a :=
    (Equiv.subRight t).tsum_eq (fun x => p x * p (x - a))
  have hpt : (fun x => P x * P (x - u)) = fun x =>
      (p x * p (x - u) + p x * p (x - (u + t))) +
        (p (x - t) * p ((x - t) - (u - t)) + p (x - t) * p ((x - t) - u)) := by
    funext x
    rw [hp x, hp (x - u)]
    rw [show x - (u + t) = x - u - t by ring,
      show x - t - (u - t) = x - u by ring,
      show x - t - u = x - u - t by ring]
    ring
  unfold corr at *
  rw [hpt, Summable.tsum_add ((hs u).add (hs (u + t))) ((hshift (u - t)).add (hshift u)),
    Summable.tsum_add (hs u) (hs (u + t)),
    Summable.tsum_add (hshift (u - t)) (hshift u), he, he]
  ring

theorem corr_testPoly_pos (s : Finset ℝ) : 0 < corr (testPoly s) 0 := by
  unfold corr
  simp only [sub_zero]
  have h := (summable_finsupp_mul (testPoly s) (testPoly s)).le_tsum 0
    (fun x _ => mul_nonneg (testPoly_nonneg s x) (testPoly_nonneg s x))
  exact (mul_pos (zero_lt_one.trans_le (testPoly_one_le s)) (zero_lt_one.trans_le
    (testPoly_one_le s))).trans_le h

theorem corr_testPoly_lower {s : Finset ℝ} {t : ℝ} (ht : t ∈ s) :
    corr (testPoly s) 0 ≤ 4 * corr (testPoly s) t := by
  classical
  let S := s.erase t
  have htS : t ∉ S := Finset.notMem_erase _ _
  have he : insert t S = s := insert_erase ht
  have hp u := corr_addShift (testPoly s) (testPoly S) t u
    (fun x => by simpa only [he] using testPoly_insert htS x)
  have h0 := hp 0
  have ht' := hp t
  rw [sub_self] at ht'
  linarith [corr_le_zero (testPoly S) (0 - t), corr_le_zero (testPoly S) (0 + t),
    corr_nonneg (testPoly_nonneg S) t, corr_nonneg (testPoly_nonneg S) (t + t)]

def shifts (p : ℝ →₀ ℝ) : Finset ℝ :=
  (p.support ×ˢ p.support).image fun q : ℝ × ℝ => q.1 - q.2

theorem corr_zero_off {p : ℝ →₀ ℝ} {t : ℝ} (ht : t ∉ shifts p) : corr p t = 0 := by
  rw [corr_eq_sum]
  apply Finset.sum_eq_zero
  intro x hx
  have h : x - t ∉ p.support := by
    intro h
    refine ht (mem_image.mpr ⟨(x, x - t), mem_product.mpr ⟨hx, h⟩, ?_⟩)
    ring
  rw [Finsupp.notMem_support_iff.mp h, mul_zero]

theorem sum_corr_nonneg {f : ℝ → ℂ} (hf : Positive f) (p : ℝ →₀ ℝ)
    (T : Finset ℝ) (hT : shifts p ⊆ T) :
    0 ≤ ∑ t ∈ T, corr p t * (f t).re := by
  classical
  have h := hf p.support (fun x => (p x : ℂ))
  simp only [Complex.re_sum, ← Complex.ofReal_mul, conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  convert h using 1
  simp_rw [corr_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  let Y := p.support.image (fun y => x - y)
  have hYT : Y ⊆ T := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact hT (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  rw [← Finset.sum_subset hYT (fun t ht hn => ?_), Finset.sum_image (fun a _ b _ h => by linarith)]
  · simp
  · have hb : x - t ∉ p.support := by
      intro h
      exact hn (mem_image.mpr ⟨x - t, h, by ring⟩)
    rw [Finsupp.notMem_support_iff.mp hb, mul_zero, zero_mul]

theorem exists_test {f : ℝ → ℂ} (hf : Positive f) (S L : Finset ℝ) :
    ∃ T : Finset ℝ, S ⊆ T ∧ L ⊆ T ∧
      ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧ (∀ t ∈ S, 1 / 4 ≤ w t) ∧
        0 ≤ ∑ t ∈ T, w t * (f t).re := by
  let p := testPoly S
  let T := shifts p ∪ (S ∪ L)
  let w (t : ℝ) := corr p t / corr p 0
  have hp := corr_testPoly_pos S
  refine ⟨T, subset_union_left.trans subset_union_right,
    subset_union_right.trans subset_union_right, w, ?_, ?_, ?_⟩
  · intro t
    exact ⟨div_nonneg (corr_nonneg (testPoly_nonneg S) t) hp.le,
      (div_le_one hp).mpr (corr_le_zero p t)⟩
  · intro t ht
    apply (le_div_iff₀ hp).mpr
    linarith [corr_testPoly_lower ht]
  · have h := sum_corr_nonneg hf p T subset_union_left
    simp only [w]
    simpa only [div_mul_eq_mul_div, Finset.sum_div] using div_nonneg h hp.le

end
end LittlewoodLocal.Spectral

end

section

/- Growth bounds for the centered completed Riemann zeta function. -/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace LittlewoodLocal.Xi

open Zeta

noncomputable section

def xi (s : ℂ) : ℂ := 1 + s * (s - 1) * completedRiemannZeta₀ s

def f (z : ℂ) : ℂ := xi (z + 1 / 2)

theorem xi_diff : Differentiable ℂ xi := by
  unfold xi
  exact (differentiable_const (c := (1 : ℂ))).add
    ((differentiable_id.mul (differentiable_id.sub_const _)).mul differentiable_completedZeta₀)

theorem f_diff : Differentiable ℂ f := xi_diff.comp (differentiable_id.add_const _)

theorem xi_reflect (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem f_even (z : ℂ) : f (-z) = f z := by
  unfold f
  rw [show -z + 1 / 2 = 1 - (z + 1 / 2) by ring, xi_reflect]

theorem xi_eq_reg {s : ℂ} (hs : 0 < s.re) :
    xi s = s * Gammaℝ s * riemannZeta₁ s := by
  rcases eq_or_ne s 1 with rfl | h1
  · simp [xi]
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [reg_eq h1, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, xi]
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  field_simp
  ring

theorem f_zero_re (hz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta₁ s ≠ 0)
    {z : ℂ} (h : f z = 0) : z.re = 0 := by
  have h₁ (w : ℂ) (hw : 0 < w.re) : f w ≠ 0 := by
    have hs : 1 / 2 < (w + 1 / 2).re := by simp [add_re]; exact hw
    have hs' : 0 < (w + 1 / 2).re := by linarith
    have hn : w + 1 / 2 ≠ 0 := by intro h; rw [h, zero_re] at hs'; exact lt_irrefl _ hs'
    exact (xi_eq_reg hs').trans_ne
      (mul_ne_zero (mul_ne_zero hn (Gammaℝ_ne_zero_of_re_pos hs')) (hz _ hs))
  rcases lt_trichotomy z.re 0 with hn | he | hp
  · exact False.elim (h₁ (-z) (by simp [hn]) ((f_even z).trans h))
  · exact he
  · exact False.elim (h₁ z hp h)

theorem f_zero_ne : f 0 ≠ 0 := by
  have he : (0 : ℂ) + 1 / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
  unfold f
  rw [he, xi_eq_reg (by norm_num)]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Gammaℝ_ne_zero_of_re_pos (by norm_num)))
    (reg_ne_zero_real (by norm_num))

theorem norm_Gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0))
    (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), sub_re, one_re]

theorem log_Gamma_le {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Set.Icc (1 / 4 : ℝ) (R + 1)) :
    Real.log (Real.Gamma y) ≤
      |Real.log (Real.Gamma (1 / 4))| + 2 * (R + 2) * Real.sqrt (R + 2) := by
  let n : ℕ := ⌊R⌋₊ + 1
  have hR' : 0 ≤ R := by linarith
  have hn : R ≤ n := by
    rw [show (n : ℝ) = (⌊R⌋₊ : ℝ) + 1 by simp [n]]
    exact (Nat.lt_floor_add_one R).le
  have hn' : (n : ℝ) ≤ R + 1 := by
    rw [show (n : ℝ) = (⌊R⌋₊ : ℝ) + 1 by simp [n]]
    linarith [Nat.floor_le hR']
  have hn0 : 0 < (n : ℝ) := by linarith
  have H := Real.convexOn_log_Gamma.le_max_of_mem_Icc
    (show (1 / 4 : ℝ) ∈ Ioi 0 by norm_num)
    (show (n : ℝ) + 1 ∈ Ioi 0 by change 0 < (n : ℝ) + 1; linarith)
    (show y ∈ Icc (1 / 4 : ℝ) ((n : ℝ) + 1) from ⟨hy.1, by linarith [hy.2]⟩)
  refine H.trans (max_le ?_ ?_)
  · simp only [Function.comp_apply]
    linarith [le_abs_self (Real.log (Real.Gamma (1 / 4))),
      mul_nonneg (show 0 ≤ 2 * (R + 2) by linarith) (Real.sqrt_nonneg (R + 2))]
  · simp only [Function.comp_apply]
    rw [Real.Gamma_nat_eq_factorial]
    have hf0 : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have hl := Real.log_le_log hf0 hf
    rw [Real.log_pow] at hl
    refine hl.trans ?_
    have hlog := Real.log_le_rpow_div (show 0 ≤ (n : ℝ) by positivity)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlog
    calc
      (n : ℝ) * Real.log n ≤ (n : ℝ) * (2 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left (by linarith) hn0.le
      _ ≤ (R + 2) * (2 * Real.sqrt (R + 2)) := by gcongr <;> linarith
      _ ≤ _ := by linarith [abs_nonneg (Real.log (Real.Gamma (1 / 4)))]

theorem xi_log_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (z : ℂ), 1 ≤ R → ‖z‖ = R → f z ≠ 0 →
      Real.log ‖f z‖ ≤ C * R * Real.sqrt R := by
  let B := 1 + ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)
  have hB : 1 ≤ B := by dsimp [B]; exact le_add_of_nonneg_right (tsum_nonneg fun _ => by positivity)
  let C := |Real.log B| + |Real.log (Real.Gamma (1 / 4))| + 24
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun R z hR hz hf => ?_⟩
  let w := if 0 ≤ z.re then z else -z
  have hw : ‖w‖ = R := by dsimp [w]; split_ifs <;> simpa using hz
  have hre : 0 ≤ w.re := by dsimp [w]; split_ifs <;> simp_all <;> linarith
  have he : f w = f z := by dsimp [w]; split_ifs <;> simp [f_even]
  let s := w + 1 / 2
  have hs : 1 / 2 ≤ s.re := by simp [s, add_re]; linarith
  have hs' : 0 < s.re := by linarith
  have hR2 : 0 < R + 2 := by linarith
  have hnorm : ‖s‖ ≤ R + 2 := calc
    _ ≤ R + 1 / 2 := by
      unfold s
      have h := norm_add_le w (1 / 2 : ℂ)
      simpa [hw, norm_div] using h
    _ ≤ _ := by linarith
  have hnorm1 : ‖s + 1‖ ≤ R + 2 := by
    have h := norm_add_le w (1 / 2 + 1 : ℂ)
    have hn : ‖(1 / 2 + 1 : ℂ)‖ = (3 / 2 : ℝ) := by
      rw [show (1 / 2 + 1 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [hw, hn] at h
    change ‖w + 1 / 2 + 1‖ ≤ R + 2
    rw [add_assoc]
    linarith
  have hgamma : ‖Gammaℝ s‖ ≤ Real.Gamma (s.re / 2) := by
    rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have h := norm_Gamma_le (s := s / 2) (by rw [div_ofNat_re]; positivity)
    rw [div_ofNat_re] at h
    have hpi : (Real.pi ^ (-s / 2).re) ≤ 1 := by
      rw [div_ofNat_re, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_d2]) (by linarith)
    exact (mul_le_of_le_one_left (norm_nonneg _) hpi).trans h
  have hb := norm_reg_le hs
  have hsum : (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)) ≤ B := by dsimp [B]; linarith
  have hreg : ‖riemannZeta₁ s‖ ≤ B * (R + 2) * (R + 2) := by
    refine hb.trans ?_
    exact mul_le_mul (mul_le_mul hsum hnorm (norm_nonneg _) (by linarith))
      hnorm1 (norm_nonneg _) (by positivity)
  have hnorm' : ‖f z‖ ≤ (R + 2) * Real.Gamma (s.re / 2) *
      (B * (R + 2) * (R + 2)) := by
    rw [← he, show f w = xi s from rfl, xi_eq_reg hs', norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hnorm hgamma (norm_nonneg _) hR2.le) hreg
      (norm_nonneg _) (by positivity)
  have hlog := Real.log_le_log (norm_pos_iff.mpr hf) hnorm'
  have hgpos : 0 < Real.Gamma (s.re / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hR2.ne' hgpos.ne', Real.log_mul (by positivity) hR2.ne',
    Real.log_mul (by positivity) hR2.ne'] at hlog
  have hG := log_Gamma_le hR (y := s.re / 2)
    ⟨by linarith, by linarith [(re_le_norm s).trans hnorm]⟩
  have hlogR := Real.log_le_rpow_div hR2.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at hlogR
  have hsq : Real.sqrt (R + 2) ≤ 2 * Real.sqrt R := by
    have h4 : R + 2 ≤ 4 * R := by linarith
    exact (Real.sqrt_le_sqrt h4).trans_eq (by rw [Real.sqrt_mul (by norm_num)]; norm_num)
  have hRs : 1 ≤ R * Real.sqrt R :=
    calc
      (1 : ℝ) = 1 * Real.sqrt 1 := by simp
      _ ≤ _ := by gcongr
  have ha := mul_le_mul (show R + 2 ≤ 3 * R by linarith) hsq
    (Real.sqrt_nonneg _) (by positivity : 0 ≤ 3 * R)
  have hb' : Real.sqrt (R + 2) ≤ 2 * (R * Real.sqrt R) :=
    hsq.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (Real.sqrt_nonneg R)])
  dsimp [C]
  nlinarith [le_abs_self (Real.log B),
    mul_le_mul_of_nonneg_left hRs (abs_nonneg (Real.log B)),
    mul_le_mul_of_nonneg_left hRs (abs_nonneg (Real.log (Real.Gamma (1 / 4))))]

theorem riemannZeta_real_re_ge_one {x : ℝ} (hx : 1 < x) :
    1 ≤ (riemannZeta (x : ℂ)).re := by
  have hx' : 1 < (x : ℂ).re := by simpa
  rw [← LSeries_one_eq_riemannZeta hx']
  change 1 ≤ (LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) (x : ℂ)).re
  rw [Landau.LSeries_ofReal, ofReal_re]
  have h := Landau.summable_of_LSeriesSummable
    (show LSeriesSummable (fun _ : ℕ => ((1 : ℝ) : ℂ)) x from LSeriesSummable_one_iff.mpr hx')
  simpa using h.le_tsum 1 (fun n _ => by split_ifs <;> positivity)

theorem xi_not_linear (C D : ℝ) :
    ¬ ∀ x : ℝ, 1 ≤ x → Real.log ‖f (x : ℂ)‖ ≤ C * x + D := by
  intro h
  let E := 6 * |C| + |D| + 3 * Real.log Real.pi + 1
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (Real.exp E))
  have hn1 : (1 : ℝ) ≤ n := le_of_lt ((le_max_left _ _).trans_lt hn)
  have hle : Real.exp E < (n : ℝ) + 1 := by linarith [(le_max_right _ _).trans_lt hn]
  have hnlog := (Real.lt_log_iff_exp_lt (show 0 < (n : ℝ) + 1 by positivity)).mpr hle
  let x : ℝ := 4 * (n : ℝ) + 3 / 2
  let y : ℝ := 4 * (n : ℝ) + 2
  have hy : 1 < y := by dsimp [y]; linarith
  have hpos : 0 < y := by linarith
  have hy0 : (y : ℂ) ≠ 1 := by intro hh; have h' := congrArg Complex.re hh; simp at h'; linarith
  have hxn : 1 ≤ x := by dsimp [x]; linarith
  have hyx : (x : ℂ) + 1 / 2 = (y : ℂ) := by push_cast [x, y]; ring
  have hf : f (x : ℂ) = (y : ℂ) * Gammaℝ (y : ℂ) *
      (((y : ℂ) - 1) * riemannZeta (y : ℂ)) := by
    rw [f, hyx, xi_eq_reg (by simpa), reg_eq hy0]
  have hΓ : ‖Gammaℝ (y : ℂ)‖ =
      Real.pi ^ (-(2 * (n : ℝ) + 1)) * ((2 * n).factorial : ℝ) := by
    rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have h' : (y : ℂ) / 2 = (↑(2 * n : ℕ) : ℂ) + 1 := by push_cast [y]; ring
    rw [neg_div, h', neg_re, add_re, natCast_re, one_re, Complex.Gamma_nat_eq_factorial,
      Complex.norm_natCast]
    push_cast
    rfl
  have hπ := Real.log_nonneg (show 1 ≤ Real.pi by linarith [Real.pi_gt_d2])
  have hΓpos : 0 < Real.pi ^ (-(2 * (n : ℝ) + 1)) * ((2 * n).factorial : ℝ) := by positivity
  have hζ : 1 ≤ ‖riemannZeta (y : ℂ)‖ :=
    (riemannZeta_real_re_ge_one hy).trans (re_le_norm _)
  have hfactor : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
  have hfac := @Nat.factorial_mul_pow_le_factorial n n
  have hfac' : (n + 1) ^ n ≤ (2 * n).factorial := by
    have hh : (n + 1) ^ n ≤ n.factorial * (n + 1) ^ n := by
      simpa using Nat.mul_le_mul_right ((n + 1) ^ n) (Nat.factorial_pos n)
    simpa only [two_mul] using hh.trans hfac
  have hlow : Real.pi ^ (-(2 * (n : ℝ) + 1)) * ((2 * n).factorial : ℝ) ≤ ‖f (x : ℂ)‖ := by
    rw [hf, norm_mul, norm_mul, norm_mul, hΓ, norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hy)]
    calc
      _ = 1 * (Real.pi ^ (-(2 * (n : ℝ) + 1)) * ((2 * n).factorial : ℝ)) * (1 * 1) := by ring
      _ ≤ _ := by
        gcongr
        dsimp [y]; linarith
  have he : Real.log (Real.pi ^ (-(2 * (n : ℝ) + 1)) * ((2 * n).factorial : ℝ)) ≤
      C * x + D := (Real.log_le_log hΓpos hlow).trans (h x hxn)
  rw [Real.log_mul (by positivity) hfactor.ne', Real.log_rpow Real.pi_pos] at he
  have hfacR : ((n : ℝ) + 1) ^ n ≤ ((2 * n).factorial : ℝ) := by exact_mod_cast hfac'
  have hnfac := Real.log_le_log (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ n) hfacR
  rw [Real.log_pow] at hnfac
  have hnLog := mul_lt_mul_of_pos_left hnlog (show (0 : ℝ) < n by linarith)
  have hw : C * x ≤ |C| * (6 * n) := by
    apply mul_le_mul (le_abs_self _) (by dsimp [x]; linarith) (by dsimp [x]; positivity) (abs_nonneg _)
  dsimp [E] at hnLog
  nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (abs_nonneg D),
    mul_nonneg (sub_nonneg.mpr hn1) hπ, le_abs_self D]

end
end LittlewoodLocal.Xi

end

section

/- A symmetric Poisson estimate for the zero-free part of a disk factorization. -/

open Complex Filter Topology Metric Set InnerProductSpace

namespace LittlewoodLocal.Disk

open Real

theorem norm_sub_real_sq (z : ℂ) (x : ℝ) :
    ‖z - (x : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * x * z.re + x ^ 2 := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  ring

theorem poisson_pair_bounds {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R / 2)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) :
    let K : ℝ := (poissonKernel 0 (x : ℂ) z + poissonKernel 0 (-(x : ℂ)) z) / 2
    1 - 4 * x ^ 2 / R ^ 2 ≤ K ∧ K ≤ 1 + 4 * x ^ 2 / R ^ 2 := by
  have hz' : ‖z‖ = R := by simpa using hz
  have hx2 : x ^ 2 ≤ R ^ 2 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h
    nlinarith
  have hr2 : 0 < R ^ 2 := by positivity
  have hA : 0 < R ^ 2 + x ^ 2 := by positivity
  have hB : 0 < R ^ 2 - x ^ 2 := by linarith
  have hz2 : z.re ^ 2 ≤ R ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg z.re) ((abs_re_le_norm z).trans_eq hz') 2
    rwa [sq_abs] at hh
  let A := R ^ 2 + x ^ 2
  let B := R ^ 2 - x ^ 2
  let C := 2 * x * z.re
  have hden : B ^ 2 ≤ A ^ 2 - C ^ 2 := by
    dsimp [A, B, C]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hz2)]
  have hp : 0 < A ^ 2 - C ^ 2 := (sq_pos_of_pos hB).trans_le hden
  have h₁ : A - C ≠ 0 := by
    intro h
    have hc : A = C := sub_eq_zero.mp h
    simp [hc] at hp
  have h₂ : A + C ≠ 0 := by
    intro h
    have hc : A = -C := eq_neg_of_add_eq_zero_left h
    simp [hc, neg_sq] at hp
  have hK : (poissonKernel 0 (x : ℂ) z + poissonKernel 0 (-(x : ℂ)) z) / 2 =
      (B * A) / (A ^ 2 - C ^ 2) := by
    simp only [poissonKernel_def, sub_zero, hz', norm_real, Real.norm_eq_abs, sq_abs, norm_neg]
    rw [← ofReal_neg, norm_sub_real_sq, norm_sub_real_sq, hz', neg_sq]
    change ((R ^ 2 - x ^ 2) / (R ^ 2 - 2 * x * z.re + x ^ 2) +
      (R ^ 2 - x ^ 2) / (R ^ 2 - 2 * -x * z.re + x ^ 2)) / 2 = _
    rw [show R ^ 2 - 2 * x * z.re + x ^ 2 = A - C by dsimp [A, C]; ring,
      show R ^ 2 - 2 * -x * z.re + x ^ 2 = A + C by dsimp [A, C]; ring]
    change (B / (A - C) + B / (A + C)) / 2 = _
    field_simp
    ring
  dsimp only
  rw [hK]
  have hb : B / A ≤ B * A / (A ^ 2 - C ^ 2) := by
    rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ hA]
    nlinarith [mul_nonneg hB.le (sq_nonneg C)]
  have ha : B * A / (A ^ 2 - C ^ 2) ≤ A / B := by
    rw [div_le_div_iff₀ hp hB]
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hden)]
  constructor
  · refine le_trans ?_ hb
    dsimp [A, B]
    rw [le_div_iff₀ hA]
    field_simp
    nlinarith [sq_nonneg (x ^ 2), mul_nonneg (sq_nonneg x) hr2.le]
  · refine ha.trans ?_
    dsimp [A, B]
    rw [div_le_iff₀ hB]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ R ^ 2 / 4 - x ^ 2 by linarith)]

theorem poissonKernel_cont_sphere {R : ℝ} {w : ℂ} (hR : 0 < R)
    (hw : w ∈ ball (0 : ℂ) R) : ContinuousOn (poissonKernel 0 w) (sphere 0 R) := by
  unfold poissonKernel
  have hc : ContinuousOn (fun z : ℂ => ‖z - w‖ ^ 2) (sphere 0 R) := by fun_prop
  refine ((continuousOn_const (c := R ^ 2 - ‖w‖ ^ 2)).div hc (fun z hz => ?_)).congr ?_
  · have h : z ≠ w := sphere_disjoint_ball.ne_of_mem hz hw
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  · intro z hz
    have hz' : ‖z‖ = R := by simpa using hz
    simp [hz']

theorem harmonic_symmetric_bound {R x M : ℝ} (hR : 0 < R) (hx : |x| ≤ R / 2)
    {h : ℂ → ℝ} (hh : HarmonicOnNhd h (closedBall (0 : ℂ) R))
    (he : h (x : ℂ) = h (-(x : ℂ))) (hM : ∀ z ∈ sphere (0 : ℂ) R, h z ≤ M) :
    |h (x : ℂ) - h 0| ≤ (4 * x ^ 2 / R ^ 2) * (M - h 0) := by
  let d := 4 * x ^ 2 / R ^ 2
  let g (z : ℂ) := M - h z
  have hg : HarmonicOnNhd g (closedBall (0 : ℂ) R) := (harmonicOnNhd_const M).sub hh
  have hx' : (x : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]
    linarith
  have hnx' : -(x : ℂ) ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using hx'
  let F₁ : ℂ → ℝ := fun z => poissonKernel 0 (x : ℂ) z * g z
  let F₂ : ℂ → ℝ := fun z => poissonKernel 0 (-(x : ℂ)) z * g z
  let F₃ : ℂ → ℝ := fun z => (1 / 2 : ℝ) * (F₁ z + F₂ z)
  have hgs : ContinuousOn g (sphere 0 R) := hg.continuousOn.mono sphere_subset_closedBall
  have hcont₁ : ContinuousOn F₁ (sphere 0 R) :=
    (poissonKernel_cont_sphere hR hx').mul hgs
  have hcont₂ : ContinuousOn F₂ (sphere 0 R) :=
    (poissonKernel_cont_sphere hR hnx').mul hgs
  have hcont₃ : ContinuousOn F₃ (sphere 0 R) := continuousOn_const.mul (hcont₁.add hcont₂)
  have hca : circleAverage F₃ 0 R = g (x : ℂ) := by
    change circleAverage ((1 / 2 : ℝ) • (F₁ + F₂)) 0 R = g (x : ℂ)
    rw [circleAverage_smul,
      circleAverage_add (hcont₁.circleIntegrable hR.le) (hcont₂.circleIntegrable hR.le)]
    have h₁ : circleAverage F₁ 0 R = g (x : ℂ) := hg.circleAverage_poissonKernel_smul hx'
    have h₂ : circleAverage F₂ 0 R = g (-(x : ℂ)) := hg.circleAverage_poissonKernel_smul hnx'
    rw [h₁, h₂, show g (-(x : ℂ)) = g (x : ℂ) by simp only [g, he]]
    rw [smul_eq_mul]
    ring
  have hi := hcont₃.circleIntegrable hR.le
  have hcent : circleAverage g 0 R = g 0 :=
    (show HarmonicOnNhd g (closedBall 0 |R|) by
      simpa only [abs_of_pos hR] using hg).circleAverage_eq
  have hlow : (1 - d) * g 0 ≤ g (x : ℂ) := by
    rw [← hcent, ← hca, ← smul_eq_mul, ← circleAverage_smul]
    refine circleAverage_mono ((continuousOn_const.mul hgs).circleIntegrable hR.le) hi ?_
    intro z hz
    rw [abs_of_pos hR] at hz
    change (1 - d) * g z ≤ F₃ z
    have hf : F₃ z = (poissonKernel 0 (x : ℂ) z + poissonKernel 0 (-(x : ℂ)) z) / 2 * g z := by
      dsimp [F₃, F₁, F₂]
      ring
    rw [hf]
    exact mul_le_mul_of_nonneg_right (poisson_pair_bounds hR hx hz).1 (sub_nonneg.mpr (hM z hz))
  have hupp : g (x : ℂ) ≤ (1 + d) * g 0 := by
    rw [← hcent, ← hca, ← smul_eq_mul, ← circleAverage_smul]
    refine circleAverage_mono hi ((continuousOn_const.mul hgs).circleIntegrable hR.le) ?_
    intro z hz
    rw [abs_of_pos hR] at hz
    change F₃ z ≤ (1 + d) * g z
    have hf : F₃ z = (poissonKernel 0 (x : ℂ) z + poissonKernel 0 (-(x : ℂ)) z) / 2 * g z := by
      dsimp [F₃, F₁, F₂]
      ring
    rw [hf]
    exact mul_le_mul_of_nonneg_right (poisson_pair_bounds hR hx hz).2 (sub_nonneg.mpr (hM z hz))
  change |h (x : ℂ) - h 0| ≤ d * (M - h 0)
  rw [abs_le]
  dsimp only [g] at hlow hupp
  constructor <;> linarith

end LittlewoodLocal.Disk

end

section

/- Finiteness of the zeros of a nonzero entire function on a compact disk. -/

open Complex Metric Set MeromorphicOn

namespace LittlewoodLocal

theorem order_finite {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) {z₀ : ℂ}
    (h₀ : F z₀ ≠ 0) (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  have h : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF w
  exact h.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial
    (((hF z₀).analyticOrderAt_eq_zero.mpr h₀).trans_ne (by simp))

theorem entire_divisor {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) {z₀ : ℂ}
    (h₀ : F z₀ ≠ 0) {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    divisor F U z = (analyticOrderNatAt F z : ℤ) := by
  have h : AnalyticOnNhd ℂ F U := fun w _ => hF w
  rw [h.divisor_apply hz, ← Nat.cast_analyticOrderNatAt (order_finite hF h₀ z)]
  simp

theorem orderNat_eq_zero_iff {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) {z₀ : ℂ}
    (h₀ : F z₀ ≠ 0) {z : ℂ} : analyticOrderNatAt F z = 0 ↔ F z ≠ 0 := by
  rw [← (hF z).analyticOrderAt_eq_zero, ← Nat.cast_analyticOrderNatAt (order_finite hF h₀ z)]
  simp

theorem finite_zeros_disk {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) {z₀ : ℂ}
    (h₀ : F z₀ ≠ 0) (R : ℝ) : {z : ℂ | ‖z‖ ≤ R ∧ F z = 0}.Finite := by
  refine ((divisor F (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)).subset ?_
  rintro z ⟨hz, hzf⟩
  have hzc : z ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr hz
  change divisor F (closedBall 0 R) z ≠ 0
  rw [entire_divisor hF h₀ hzc]
  have h : analyticOrderNatAt F z ≠ 0 := fun h => (orderNat_eq_zero_iff hF h₀).mp h hzf
  exact_mod_cast h

theorem exists_zero_free_sphere {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) {z₀ : ℂ}
    (h₀ : F z₀ ≠ 0) (M : ℝ) :
    ∃ R > M, ∀ z ∈ sphere (0 : ℂ) R, F z ≠ 0 := by
  classical
  let S := norm '' {z : ℂ | ‖z‖ ≤ M + 1 ∧ F z = 0}
  have hS : S.Finite := (finite_zeros_disk hF h₀ (M + 1)).image norm
  have hi : (Ioo M (M + 1)).Infinite := Ioo_infinite (by linarith)
  have hsub : ¬ Ioo M (M + 1) ⊆ S := fun h => hi (hS.subset h)
  obtain ⟨R, hR, hRS⟩ := not_subset_iff_exists_mem_notMem.mp hsub
  refine ⟨R, hR.1, fun z hz hZ => hRS ?_⟩
  have hr : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
  exact ⟨z, ⟨hr.trans_le hR.2.le, hZ⟩, hr⟩

noncomputable def logFactor (x t : ℝ) : ℝ :=
  (Real.log (x ^ 2 + t ^ 2) - Real.log (t ^ 2)) / 2

theorem logFactor_nonneg (x t : ℝ) (ht : t ≠ 0) : 0 ≤ logFactor x t := by
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (le_add_of_nonneg_left (sq_nonneg x)))) (by norm_num)

theorem hasDerivAt_logFactor (x t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun y => logFactor y t) (x / (x ^ 2 + t ^ 2)) x := by
  have hd : HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (t ^ 2)
  have hp : 0 < x ^ 2 + t ^ 2 := by positivity
  have h := ((hd.log hp.ne').sub_const (Real.log (t ^ 2))).div_const 2
  convert h using 1 <;> first | rfl | ring

theorem logFactor_one_le (t : ℝ) (ht : t ≠ 0) :
    logFactor 1 t ≤ (1 / 2) / t ^ 2 := by
  have hp : 0 < t ^ 2 := by positivity
  have hp' : 0 < 1 + t ^ 2 := by positivity
  unfold logFactor
  rw [one_pow, ← Real.log_div hp'.ne' hp.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hp' hp)
  rw [add_div, div_self hp.ne', add_sub_cancel_right] at h
  rw [add_div, div_self hp.ne']
  calc
    _ ≤ (1 / t ^ 2) / 2 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

end LittlewoodLocal

end

section

/- Positivity for the Abel limits and for an exponential average of their translates. -/

open Complex Filter Set Topology MeasureTheory LSeries

namespace LittlewoodLocal.Spectral

noncomputable section

def phase (t x : ℝ) : ℂ := Complex.exp (-(t : ℂ) * I * (x : ℂ))

theorem phase_sub (a b x : ℝ) :
    phase (a - b) x = phase a x * (starRingEnd ℂ) (phase b x) := by
  simp only [phase, ofReal_sub, ← exp_conj, map_mul, map_neg, conj_ofReal, conj_I,
    ← Complex.exp_add]
  congr 1
  ring

theorem Positive.phase_mul {f : ℝ → ℂ} (hf : Positive f) (x : ℝ) :
    Positive (fun t => f t * phase t x) := by
  intro s v
  have he (a b : ℝ) :
      v a * (starRingEnd ℂ) (v b) * (f (a - b) * phase (a - b) x) =
        (v a * phase a x) * (starRingEnd ℂ) (v b * phase b x) * f (a - b) := by
    rw [phase_sub, map_mul]
    ring
  simp_rw [he]
  exact hf s (fun a => v a * phase a x)

theorem positive_one : Positive (fun _ => 1) := by
  intro s v
  simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, Complex.mul_conj',
    ← ofReal_pow, ofReal_re]
  positivity

theorem Positive.ofReal_mul {f : ℝ → ℂ} (hf : Positive f) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun t => (c : ℂ) * f t) := by
  intro s v
  have he (a b : ℝ) : v a * (starRingEnd ℂ) (v b) * ((c : ℂ) * f (a - b)) =
      (c : ℂ) * (v a * (starRingEnd ℂ) (v b) * f (a - b)) := by ring
  simp_rw [he, ← Finset.mul_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hc (hf s v)

theorem positive_tsum {a : ℕ → ℝ → ℂ} (hp : ∀ n, Positive (a n))
    (hs : ∀ t, Summable (fun n => a n t)) :
    Positive (fun t => ∑' n, a n t) := by
  intro s v
  let g (a' b : ℝ) (n : ℕ) := v a' * (starRingEnd ℂ) (v b) * a n (a' - b)
  have hG (a' b : ℝ) : Summable (g a' b) := (hs _).mul_left _
  have hsum : (∑' n, ∑ a' ∈ s, ∑ b ∈ s, g a' b n) =
      ∑ a' ∈ s, ∑ b ∈ s, ∑' n, g a' b n := by
    rw [Summable.tsum_finsetSum (fun a' _ => summable_sum (s := s) fun b _ => hG a' b)]
    exact Finset.sum_congr rfl fun a' _ => Summable.tsum_finsetSum fun b _ => hG a' b
  simp_rw [← tsum_mul_left]
  change 0 ≤ (∑ a' ∈ s, ∑ b ∈ s, ∑' n, g a' b n).re
  rw [← hsum]
  have h := summable_sum (s := s) fun a' _ => summable_sum (s := s) fun b _ => hG a' b
  rw [Complex.re_tsum h]
  exact tsum_nonneg fun n => hp n s v

theorem positive_of_limits {α : Type*} {l : Filter α} [l.NeBot]
    {a : α → ℝ → ℂ} {f : ℝ → ℂ} (hp : ∀ᶠ u in l, Positive (a u))
    (hlim : ∀ t, Tendsto (fun u => a u t) l (𝓝 (f t))) : Positive f := by
  intro s v
  have h := tendsto_finsetSum s fun p _ => tendsto_finsetSum s fun q _ =>
    (hlim (p - q)).const_mul (v p * (starRingEnd ℂ) (v q))
  exact ge_of_tendsto (continuous_re.continuousAt.tendsto.comp h) (hp.mono fun u hu => hu s v)

theorem term_phase (a : ℕ → ℂ) (r t : ℝ) (n : ℕ) :
    LSeries.term a ((r : ℂ) + (t : ℂ) * I) n =
      LSeries.term a (r : ℂ) n * phase t (Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hphase : ((n : ℂ) ^ ((t : ℂ) * I))⁻¹ = phase t (Real.log n) := by
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.exp_neg, ← natCast_log, phase]
    congr 1
    ring
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn',
    div_eq_mul_inv, mul_inv, hphase]
  simp only [div_eq_mul_inv]
  ring

theorem positive_LSeries {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {r : ℝ}
    (h : ∀ t : ℝ, LSeriesSummable (fun n => (b n : ℂ)) ((r : ℂ) + (t : ℂ) * I)) :
    Positive (fun t => LSeries (fun n => (b n : ℂ)) ((r : ℂ) + (t : ℂ) * I)) := by
  apply positive_tsum (hs := h)
  intro n
  simp_rw [term_phase, Landau.term_ofReal]
  have hp : 0 ≤ (if n = 0 then 0 else b n * (n : ℝ) ^ (-r)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simpa only [one_mul] using (positive_one.phase_mul (Real.log n)).ofReal_mul hp

open ErrorTransform

theorem positive_boundary {q C : ℝ} {N : ℕ} (hq : q ≠ 0)
    (h : ∀ n, 0 ≤ tail q C N n) : Positive (boundaryCoeff q) := by
  refine positive_of_limits (hlim := profile_limit hq h) ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  let b (n : ℕ) := Real.log n * tail q C N n
  have hb (n : ℕ) : 0 ≤ b n := mul_nonneg (Real.log_natCast_nonneg _) (h n)
  have he : logMul (B q C N) = fun n => (b n : ℂ) := by
    funext n
    simp [logMul, B, b, ← natCast_log]
  have hl (t : ℝ) : line t + (u : ℂ) = ((3 / 2 + u : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast [line]
    ring
  simp_rw [he, hl]
  apply (positive_LSeries hb ?_).ofReal_mul hu'.le
  intro t
  rw [← he, ← hl]
  apply LSeriesSummable_logMul_of_lt_re
  apply (B_abscissa_le q C N h).trans_lt
  apply EReal.coe_lt_coe_iff.mpr
  simpa [add_re, line_re] using hu'

-- The exponential average of translates preserves the finite quadratic-form inequality.
theorem Positive.resolvent {f : ℝ → ℂ} (hf : Positive f) {T : ℝ} (hT : 0 < T) :
    Positive (fun t => f t / ((T : ℂ) + (t : ℂ) * I)) := by
  intro s v
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (a b x : ℝ) :=
    (v a * (starRingEnd ℂ) (v b) * f (a - b)) *
      Complex.exp ((-((T : ℂ) + ((a - b : ℝ) : ℂ) * I)) * (x : ℂ))
  have hr (t : ℝ) : (-((T : ℂ) + (t : ℂ) * I)).re < 0 := by
    simpa [neg_re, add_re, mul_re] using neg_neg_of_pos hT
  have hI (a b : ℝ) : Integrable (F a b) μ :=
    (integrableOn_exp_mul_complex_Ioi (hr (a - b)) 0).const_mul _
  have hFin (a : ℝ) : Integrable (fun x => ∑ b ∈ s, F a b x) μ :=
    integrable_finsetSum _ fun b _ => hI a b
  have he (a b : ℝ) :
      (∫ x, F a b x ∂μ) = v a * (starRingEnd ℂ) (v b) *
        (f (a - b) / ((T : ℂ) + ((a - b : ℝ) : ℂ) * I)) := by
    rw [show (∫ x, F a b x ∂μ) =
      (v a * (starRingEnd ℂ) (v b) * f (a - b)) *
      ∫ x : ℝ in Ioi 0, Complex.exp (-((T : ℂ) + ((a - b : ℝ) : ℂ) * I) * (x : ℂ)) by
        exact integral_const_mul _ _,
      integral_exp_mul_complex_Ioi (hr _) 0]
    simp only [ofReal_zero, mul_zero, exp_zero, div_eq_mul_inv, inv_neg]
    ring
  have hinner (a : ℝ) :
      (∑ b ∈ s, ∫ x, F a b x ∂μ) = ∫ x, ∑ b ∈ s, F a b x ∂μ :=
    (integral_finsetSum s fun b _ => hI a b).symm
  simp only [← he]
  simp_rw [hinner]
  rw [← integral_finsetSum s fun a _ => hFin a]
  have hRe := integral_re (integrable_finsetSum s fun a _ => hFin a)
  change (∫ x, (∑ a ∈ s, ∑ b ∈ s, F a b x).re ∂μ) =
    (∫ x, ∑ a ∈ s, ∑ b ∈ s, F a b x ∂μ).re at hRe
  rw [← hRe]
  apply integral_nonneg
  intro x
  have hF (a b : ℝ) : F a b x =
      (Real.exp (-T * x) : ℂ) *
        (v a * (starRingEnd ℂ) (v b) * (f (a - b) * phase (a - b) x)) := by
    dsimp only [F, phase]
    rw [ofReal_exp]
    push_cast
    rw [show -((T : ℂ) + (((a : ℂ) - (b : ℂ)) * I)) * (x : ℂ) =
      -(T : ℂ) * (x : ℂ) + (-((a : ℂ) - (b : ℂ)) * I * (x : ℂ)) by ring,
      Complex.exp_add]
    ring
  simp_rw [hF, ← Finset.mul_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (Real.exp_pos _).le ((hf.phase_mul x) s v)

end
end LittlewoodLocal.Spectral

end

section

/- The first smoothed test bounds the inverse-square mass of the zeros.
Further tests bound the same mass with a variable Poisson weight. -/

open Complex Set Filter Topology

namespace LittlewoodLocal.Spectral

open ErrorTransform

noncomputable section

theorem sum_le_of_positive {f : ℝ → ℂ} (hf : Positive f)
    {a b : ℝ → ℝ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    {M : ℝ} (hM : ∀ s : Finset ℝ, ∑ t ∈ s, a t ≤ M)
    (h : ∀ t, (f t).re ≤ a t - b t) (s : Finset ℝ) :
    ∑ t ∈ s, b t ≤ 4 * M := by
  obtain ⟨S, hs, _, w, hw, hw', hS⟩ := exists_test hf s ∅
  have hup : ∑ t ∈ S, w t * a t ≤ M :=
    (Finset.sum_le_sum fun t _ => (mul_le_of_le_one_left (ha t) (hw t).2)).trans (hM S)
  have hle : ∑ t ∈ S, w t * b t ≤ ∑ t ∈ S, w t * a t := by
    apply sub_nonneg.mp
    rw [← Finset.sum_sub_distrib]
    exact hS.trans (Finset.sum_le_sum fun t _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h t) (hw t).1)
  have hquarter : (1 / 4 : ℝ) * (∑ t ∈ s, b t) ≤ ∑ t ∈ s, w t * b t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hw' t ht) (hb t)
  have hmono : ∑ t ∈ s, w t * b t ≤ ∑ t ∈ S, w t * b t :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun t _ _ => mul_nonneg (hw t).1 (hb t)
  linarith [hquarter.trans (hmono.trans (hle.trans hup))]

def weight (T t : ℝ) : ℝ := T / (T ^ 2 + t ^ 2)
def mass (t : ℝ) : ℝ := (mult t : ℝ) * weight (1 / 2) t
def deltaZero (t : ℝ) : ℝ := if t = 0 then 1 else 0
def spectralPoint (T t : ℝ) : ℂ := (T : ℂ) + (t : ℂ) * I
def damped (T t : ℝ) : ℂ :=
  ((T - 1 / 2 : ℝ) : ℂ) * (boundaryCoeff (-1) t / spectralPoint T t)

theorem weight_nonneg {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : 0 ≤ weight T t := by
  unfold weight
  positivity

theorem mass_nonneg (t : ℝ) : 0 ≤ mass t :=
  mul_nonneg (Nat.cast_nonneg _) (weight_nonneg (by norm_num) _)

theorem spectralPoint_ne {T : ℝ} (hT : 0 < T) (t : ℝ) : spectralPoint T t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp [spectralPoint, add_re, mul_re] at e
  exact hT.ne' e

theorem spectralPoint_inv_re (T t : ℝ) : ((spectralPoint T t)⁻¹).re = weight T t := by
  simp [spectralPoint, weight, inv_re, normSq_apply, add_re, add_im, mul_re, mul_im, pow_two]

theorem damped_positive (hp : Positive (boundaryCoeff (-1))) {T : ℝ} (hT : 1 ≤ T) :
    Positive (damped T) :=
  (hp.resolvent (by linarith)).ofReal_mul (by linarith)

theorem damped_re {T t : ℝ} (hT : 1 ≤ T) (ht : t ≠ 0) :
    (damped T t).re = mass t - (mult t : ℝ) * weight T t := by
  have hl : line t - 1 = spectralPoint (1 / 2) t := by
    unfold spectralPoint line
    push_cast
    ring
  have h1 := spectralPoint_ne (by norm_num : (0 : ℝ) < 1 / 2) t
  have h2 := spectralPoint_ne (show 0 < T by linarith) t
  have he : damped T t =
      (mult t : ℂ) * ((spectralPoint (1 / 2) t)⁻¹ - (spectralPoint T t)⁻¹) := by
    unfold damped
    simp only [boundaryCoeff, squareMass, if_neg ht, neg_mul, neg_neg, one_mul, add_zero, hl]
    field_simp [h1, h2]
    unfold spectralPoint
    push_cast
    ring
  rw [he, mul_re, sub_re, natCast_im, zero_mul, sub_zero, natCast_re,
    spectralPoint_inv_re, spectralPoint_inv_re, mass, mul_sub]

theorem damped_zero_le {T : ℝ} (hT : 1 ≤ T) : (damped T 0).re ≤ 1 := by
  have he : damped T 0 = (((T - 1 / 2) / T : ℝ) : ℂ) := by
    simp [damped, boundaryCoeff_zero, spectralPoint, div_eq_mul_inv]
  rw [he, ofReal_re]
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem damped_re_le {T : ℝ} (hT : 1 ≤ T) (t : ℝ) :
    (damped T t).re ≤ deltaZero t + mass t - (mult t : ℝ) * weight T t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [deltaZero, mass, mult_zero] using damped_zero_le hT
  · rw [damped_re hT ht, deltaZero, if_neg ht, zero_add]

theorem sum_indicator_le (s K : Finset ℝ) (a : ℝ → ℝ) (ha : ∀ t, 0 ≤ a t) :
    (∑ t ∈ s, if t ∈ K then a t else 0) ≤ ∑ t ∈ K, a t := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => (Finset.mem_filter.mp ht).2)
    (fun t _ _ => ha t)

theorem deltaZero_nonneg (t : ℝ) : 0 ≤ deltaZero t := by simp [deltaZero]; split_ifs <;> norm_num

theorem sum_deltaZero_le (s : Finset ℝ) : ∑ t ∈ s, deltaZero t ≤ 1 := by
  classical
  simpa [deltaZero] using sum_indicator_le s {0} (fun _ => (1 : ℝ)) (fun _ => zero_le_one)

theorem finite_small_multiplicities :
    ∃ K : Finset ℝ, ∀ t : ℝ, |t| ≤ 1 → mult t ≠ 0 → t ∈ K := by
  classical
  have hZ2 : Z (2 : ℂ) ≠ 0 := by norm_num [Z]
  have hA := fun z => Z_diff.analyticAt z
  let H := (finite_zeros_disk hA hZ2 3).image Complex.im
  refine ⟨H.toFinset, fun t ht hm => H.mem_toFinset.mpr ?_⟩
  refine ⟨line t, ⟨?_, ?_⟩, line_im t⟩
  · calc
      ‖line t‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ ≤ 3 := by
        rw [norm_div, norm_mul, norm_I, norm_real, Real.norm_eq_abs]
        norm_num
        linarith
  · by_contra ht'
    exact hm ((orderNat_eq_zero_iff hA hZ2).mpr ht')

theorem weight_one_large {t : ℝ} (ht : 1 ≤ |t|) :
    (5 / 4) * weight (1 / 2) t ≤ weight 1 t := by
  have ht2 : 1 ≤ t ^ 2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 2
  unfold weight
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem sum_mass_bounded (hp : Positive (boundaryCoeff (-1))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : Finset ℝ, ∑ t ∈ s, mass t ≤ M := by
  classical
  obtain ⟨K, hK⟩ := finite_small_multiplicities
  let a (t : ℝ) := deltaZero t + 2 * (if t ∈ K then mass t else 0)
  let B : ℝ := 1 + 2 * ∑ t ∈ K, mass t
  have hB : 0 ≤ B := by
    have hp' : 0 ≤ ∑ t ∈ K, mass t := Finset.sum_nonneg fun t _ => mass_nonneg t
    dsimp only [B]
    linarith
  have ha (t : ℝ) : 0 ≤ a t := by
    unfold a
    split_ifs <;> linarith [mass_nonneg t, deltaZero_nonneg t]
  have hsum (s : Finset ℝ) : ∑ t ∈ s, a t ≤ B := by
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, B]
    linarith [sum_deltaZero_le s, sum_indicator_le s K mass mass_nonneg]
  have hf (t : ℝ) : (damped 1 t).re ≤ a t - mass t / 4 := by
    have h := damped_re_le (T := 1) le_rfl t
    have h₀ := mul_nonneg (Nat.cast_nonneg (mult t)) (weight_nonneg zero_le_one t)
    dsimp only [a]
    by_cases ht : t ∈ K
    · rw [if_pos ht]
      linarith [mass_nonneg t]
    · rw [if_neg ht, mul_zero, add_zero]
      by_cases hm : mult t = 0
      · simpa [hm, mass] using h
      · have ht' : 1 ≤ |t| := le_of_lt (lt_of_not_ge fun h => ht (hK t h hm))
        have h' := mul_le_mul_of_nonneg_left (weight_one_large ht') (Nat.cast_nonneg (mult t))
        rw [← mul_left_comm] at h'
        change (5 / 4) * mass t ≤ _ at h'
        linarith
  refine ⟨16 * B, by positivity, fun s => ?_⟩
  have h := sum_le_of_positive (damped_positive hp le_rfl) ha
    (fun t => div_nonneg (mass_nonneg t) (by norm_num)) hsum hf s
  rw [← Finset.sum_div] at h
  linarith

theorem sum_weight_bounded (hp : Positive (boundaryCoeff (-1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ℝ,
      ∑ t ∈ s, (mult t : ℝ) * weight T t ≤ C := by
  obtain ⟨M, hM, hm⟩ := sum_mass_bounded hp
  refine ⟨4 * (1 + M), by positivity, fun T hT s => ?_⟩
  have hsum (s : Finset ℝ) : ∑ t ∈ s, (deltaZero t + mass t) ≤ 1 + M := by
    rw [Finset.sum_add_distrib]
    exact add_le_add (sum_deltaZero_le s) (hm s)
  exact sum_le_of_positive (damped_positive hp hT)
    (fun t => add_nonneg (deltaZero_nonneg t) (mass_nonneg t))
    (fun t => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg (by linarith) t))
    hsum (damped_re_le hT) s

theorem sum_logFactor_bounded (hp : Positive (boundaryCoeff (-1))) :
    ∃ C D : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ s : Finset ℝ,
      ∑ t ∈ s, (mult t : ℝ) * logFactor x t ≤ C * x + D := by
  classical
  obtain ⟨K, hK⟩ := finite_small_multiplicities
  obtain ⟨M, _, hm⟩ := sum_mass_bounded hp
  obtain ⟨C, hC, hsum⟩ := sum_weight_bounded hp
  let a (t : ℝ) := (mult t : ℝ) * logFactor 1 t
  have ha (t : ℝ) : 0 ≤ a t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [a, mult_zero]
    · exact mul_nonneg (Nat.cast_nonneg _) (logFactor_nonneg _ _ ht)
  refine ⟨C, 2 * M + ∑ t ∈ K, a t, fun x hx s => ?_⟩
  have hone (t : ℝ) : a t ≤ 2 * mass t + (if t ∈ K then a t else 0) := by
    by_cases ht : t ∈ K
    · simp only [if_pos ht, le_add_iff_nonneg_left]
      positivity [mass_nonneg t]
    simp only [if_neg ht, add_zero]
    by_cases hm0 : mult t = 0
    · simp [a, mass, hm0]
    have ht' : 1 ≤ |t| := le_of_lt (lt_of_not_ge fun h => ht (hK t h hm0))
    have hn : t ≠ 0 := fun he => hm0 (he.symm ▸ mult_zero)
    have hp : (1 / 2) / t ^ 2 ≤ 2 * weight (1 / 2) t := by
      have hp' : 1 ≤ t ^ 2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht' 2
      rw [weight, ← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    have hf := mul_le_mul_of_nonneg_left ((logFactor_one_le t hn).trans hp)
      (Nat.cast_nonneg (mult t))
    simpa only [a, mass, mul_left_comm] using hf
  have hs1 : ∑ t ∈ s, a t ≤ 2 * M + ∑ t ∈ K, a t := by
    refine (Finset.sum_le_sum fun t _ => hone t).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hm s, sum_indicator_le s K a ha]
  let G (x : ℝ) := ∑ t ∈ s, (mult t : ℝ) * logFactor x t
  have hD (x : ℝ) : HasDerivAt G (∑ t ∈ s, (mult t : ℝ) * weight x t) x := by
    apply HasDerivAt.fun_sum
    intro t _
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [mult_zero, Nat.cast_zero, zero_mul]
      exact hasDerivAt_const x 0
    · exact (hasDerivAt_logFactor x t ht).const_mul (mult t : ℝ)
  have hbound : ‖G x - G 1‖ ≤ C * ‖x - 1‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hD y).differentiableAt) (fun y hy => ?_) (convex_Icc 1 x)
      ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
    rw [(hD y).deriv, Real.norm_of_nonneg]
    · exact hsum y hy.1 s
    · exact Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _)
        (weight_nonneg (zero_le_one.trans hy.1) _)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx)] at hbound
  have hs1' : G 1 ≤ 2 * M + ∑ t ∈ K, a t := hs1
  have htop := (le_abs_self (G x - G 1)).trans hbound
  change G x ≤ C * x + (2 * M + ∑ t ∈ K, a t)
  linarith

end
end LittlewoodLocal.Spectral

end

section

/- The even case of the Poisson–Jensen argument behind Hadamard factorization. -/

open Complex Metric Set Filter Topology MeromorphicOn InnerProductSpace

namespace LittlewoodLocal.Disk

noncomputable section

theorem canonical_norm_sq (R t x : ℝ) :
    ‖canonicalFactor R ((t : ℂ) * I) (x : ℂ)‖ ^ 2 =
      (R ^ 4 + (t * x) ^ 2) / (R ^ 2 * (x ^ 2 + t ^ 2)) := by
  rw [canonicalFactor_apply, norm_div, norm_mul, div_pow, mul_pow, norm_real,
    Real.norm_eq_abs, sq_abs]
  congr 2
  · rw [← normSq_eq_norm_sq, normSq_apply]
    simp [pow_two, map_mul, conj_ofReal, conj_I, sub_re, sub_im, mul_re, mul_im]
    ring
  · rw [← normSq_eq_norm_sq, normSq_apply]
    simp [sub_re, sub_im, mul_re, mul_im, pow_two]

theorem canonical_log {R t : ℝ} (hR : 0 < R) (ht : t ≠ 0) (x : ℝ) :
    Real.log ‖canonicalFactor R ((t : ℂ) * I) (x : ℂ)‖ =
      (Real.log (R ^ 4 + (t * x) ^ 2) - Real.log (R ^ 2 * (x ^ 2 + t ^ 2))) / 2 := by
  have h := congrArg Real.log (canonical_norm_sq R t x)
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity)] at h
  norm_num at h
  linarith

theorem canonical_log_zero_nonneg {R t : ℝ} (hR : 0 < R) (ht : t ≠ 0)
    (h : |t| ≤ R) : 0 ≤ Real.log ‖canonicalFactor R ((t : ℂ) * I) 0‖ := by
  have hs : t ^ 2 ≤ R ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq : (R ^ 4 : ℝ) = R ^ 2 * R ^ 2 := by ring
  have h' := canonical_log hR ht 0
  simp only [ofReal_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, add_zero] at h'
  rw [h', hsq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_log (by positivity : (0 : ℝ) < t ^ 2) hs]

theorem canonical_log_sub_le {R t : ℝ} (hR : 0 < R) (ht : t ≠ 0) (x : ℝ) :
    Real.log ‖canonicalFactor R ((t : ℂ) * I) 0‖ -
      Real.log ‖canonicalFactor R ((t : ℂ) * I) (x : ℂ)‖ ≤ logFactor x t := by
  have h := canonical_log hR ht 0
  simp only [ofReal_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, add_zero] at h
  rw [h, canonical_log hR ht x, logFactor, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_log (by positivity : (0 : ℝ) < R ^ 4)
    (le_add_of_nonneg_right (sq_nonneg (t * x)))]

theorem canonical_log_even {R t : ℝ} (hR : 0 < R) (ht : t ≠ 0) (x : ℝ) :
    Real.log ‖canonicalFactor R ((t : ℂ) * I) (-(x : ℂ))‖ =
      Real.log ‖canonicalFactor R ((t : ℂ) * I) (x : ℂ)‖ := by
  rw [← ofReal_neg, canonical_log hR ht (-x), canonical_log hR ht x]
  simp

theorem paired_error_bound {A R x L H : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hL : L ≤ H) (h : 4 * x ^ 2 * (A + |L|) + 1 ≤ Real.sqrt R) :
    (4 * x ^ 2 / R ^ 2) * (A * R * Real.sqrt R - H) ≤ 1 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < Real.sqrt R := Real.sqrt_pos_of_pos hR0
  have hRs : 1 ≤ R * Real.sqrt R := by
    calc
      (1 : ℝ) = 1 * Real.sqrt 1 := by simp
      _ ≤ _ := by gcongr
  have hM : A * R * Real.sqrt R - H ≤ (A + |L|) * (R * Real.sqrt R) := by
    nlinarith [neg_abs_le L, mul_le_mul_of_nonneg_left hRs (abs_nonneg L)]
  have he : (R * Real.sqrt R) / R ^ 2 = (Real.sqrt R)⁻¹ := by
    rw [pow_two, mul_div_mul_left _ _ hR0.ne', div_eq_iff hR0.ne']
    conv_rhs => rw [← Real.mul_self_sqrt hR0.le]
    simp [inv_mul_cancel_left₀ hs.ne']
  calc
    _ ≤ (4 * x ^ 2 / R ^ 2) * ((A + |L|) * (R * Real.sqrt R)) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (4 * x ^ 2 * (A + |L|)) * ((R * Real.sqrt R) / R ^ 2) := by ring
    _ ≤ _ := by
      rw [he, ← div_eq_mul_inv]
      exact (div_le_one hs).mpr (by linarith)

theorem logNorm_le_of_zeros {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) (h₀ : F 0 ≠ 0)
    (hEven : ∀ z, F (-z) = F z) (hAxis : ∀ z, F z = 0 → z.re = 0)
    {A : ℝ} (hA : 0 ≤ A)
    (hGrowth : ∀ R z, 1 ≤ R → ‖z‖ = R → F z ≠ 0 → Real.log ‖F z‖ ≤ A * R * Real.sqrt R)
    {C D : ℝ}
    (hZeros : ∀ (s : Finset ℂ), (∀ w ∈ s, F w = 0) → ∀ x : ℝ, 1 ≤ x →
      ∑ w ∈ s, (analyticOrderNatAt F w : ℝ) * logFactor x w.im ≤ C * x + D) :
    ∀ x : ℝ, 1 ≤ x → Real.log ‖F (x : ℂ)‖ ≤ C * x + (D + Real.log ‖F 0‖ + 1) := by
  classical
  intro x hx
  let L := Real.log ‖F 0‖
  let B := 4 * x ^ 2 * (A + |L|) + 1
  obtain ⟨R, hR, hsphere⟩ := exists_zero_free_sphere hF h₀ (max (2 * x) (B ^ 2))
  have hxR : 2 * x < R := (le_max_left _ _).trans_lt hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hB : B ≤ Real.sqrt R := by
    have h := Real.sqrt_le_sqrt ((le_max_right _ _).trans hR.le)
    rwa [Real.sqrt_sq (by dsimp [B]; positivity)] at h
  let U := closedBall (0 : ℂ) R
  let V := ball (0 : ℂ) R
  let d := divisor F V
  have hFU : AnalyticOnNhd ℂ F U := fun z _ => hF z
  obtain ⟨G, hdec⟩ := hFU.meromorphicOn.exists_canonicalDecomp (fun z => by
    rw [(hF z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (order_finite hF h₀ z)]
    simp)
  have hfin : d.support.Finite := hFU.meromorphicOn.divisor_ball_support_finite
  let S := hfin.toFinset
  have hS {w : ℂ} (hw : w ∈ S) : w ∈ V ∧ F w = 0 := by
    have hs : w ∈ d.support := hfin.mem_toFinset.mp hw
    have hV := d.supportWithinDomain hs
    refine ⟨hV, ?_⟩
    by_contra hn
    apply hs
    change d w = 0
    rw [entire_divisor hF h₀ hV, (orderNat_eq_zero_iff hF h₀).mpr hn, Nat.cast_zero]
  have hd {w : ℂ} (hw : w ∈ S) : d w = (analyticOrderNatAt F w : ℤ) :=
    entire_divisor hF h₀ (hS hw).1
  have hrep {w : ℂ} (hw : w ∈ S) : ((w.im : ℝ) : ℂ) * I = w := by
    simpa [hAxis w (hS hw).2] using re_add_im w
  have htim {w : ℂ} (hw : w ∈ S) : w.im ≠ 0 := by
    intro h
    have e := hrep hw
    simp [h] at e
    exact h₀ (e ▸ (hS hw).2)
  have hG : AnalyticOnNhd ℂ G U := hdec.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp (by
    intro z
    rw [hdec.divisor_eq_divisor hR0]
    exact (show AnalyticOnNhd ℂ F (sphere 0 R) from fun w _ => hF w).divisor_nonneg z)
  let Q : ℂ → ℂ := ∏ w ∈ S, canonicalFactor R w ^ (-d w)
  have hQeq : F =ᶠ[codiscreteWithin U] Q * G := by
    have hsup : Function.mulSupport (fun w => canonicalFactor R w ^ (-d w)) ⊆ d.support := by
      intro w hw hd
      exact hw (by simp [show d w = 0 from hd])
    simpa only [Q, U, V, d, S, smul_eq_mul,
      finprod_eq_prod_of_mulSupport_subset_of_finite _ hsup hfin] using hdec.eventuallyEq
  have hQ {z : ℂ} (hz : z ∈ U) (hn : F z ≠ 0) :
      AnalyticAt ℂ Q z ∧ ∀ w ∈ S, canonicalFactor R w z ≠ 0 := by
    have hne (w) (hw : w ∈ S) : z ≠ w := fun he => hn (he ▸ (hS hw).2)
    have hcan (w) (hw : w ∈ S) : canonicalFactor R w z ≠ 0 :=
      canonicalFactor_ne_zero (hS hw).1 hz (hne w hw)
    refine ⟨Finset.analyticAt_prod S fun w hw => ?_, hcan⟩
    exact (analyticOnNhd_canonicalFactor R w z (hne w hw)).zpow (hcan w hw)
  have hEq {z : ℂ} (hz : z ∈ U) (hn : F z ≠ 0) : F z = Q z * G z := by
    have hp : Preperfect U := by
      dsimp only [U]
      rw [← closure_ball 0 hR0.ne']
      exact isOpen_ball.perfect_closure.2
    have hQa := (hQ hz hn).1.mul (hG z hz)
    have he := (hF z).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hQa.meromorphicAt hz hp hQeq
    exact tendsto_nhds_unique ((hF z).continuousAt.continuousWithinAt)
      (hQa.continuousAt.continuousWithinAt.congr' he.symm)
  let H (z : ℂ) := Real.log ‖G z‖
  have hGn {z : ℂ} (hz : z ∈ U) (hn : F z ≠ 0) : G z ≠ 0 := by
    intro he
    exact hn (by rw [hEq hz hn, he, mul_zero])
  have log_eq {z : ℂ} (hz : z ∈ U) (hn : F z ≠ 0) :
      Real.log ‖F z‖ = H z - ∑ w ∈ S, (analyticOrderNatAt F w : ℝ) *
        Real.log ‖canonicalFactor R w z‖ := by
    have hQN (w) (hw : w ∈ S) : (‖canonicalFactor R w z ^ (-d w)‖ : ℝ) ≠ 0 :=
      norm_ne_zero_iff.mpr (zpow_ne_zero _ ((hQ hz hn).2 w hw))
    have hnq : ‖Q z‖ ≠ 0 := by
      simp only [Q, Finset.prod_apply, Pi.pow_apply, norm_prod]
      exact Finset.prod_ne_zero_iff.mpr hQN
    have log_Q : Real.log ‖Q z‖ =
        -∑ w ∈ S, (analyticOrderNatAt F w : ℝ) * Real.log ‖canonicalFactor R w z‖ := by
      simp only [Q, Finset.prod_apply, Pi.pow_apply, norm_prod]
      rw [Real.log_prod hQN, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      rw [norm_zpow, Real.log_zpow, hd hw]
      push_cast
      ring
    rw [hEq hz hn, norm_mul, Real.log_mul hnq (norm_ne_zero_iff.mpr (hGn hz hn)), log_Q]
    unfold H
    ring
  have hHar : HarmonicOnNhd H U := by
    intro z hz
    apply (hG z hz).harmonicAt_log_norm
    by_cases h : z ∈ V
    · exact hdec.ne_zero z h
    · have hr : ‖z‖ = R :=
        le_antisymm (mem_closedBall_zero_iff.mp hz)
          (le_of_not_gt fun h' => h (mem_ball_zero_iff.mpr h'))
      exact hGn hz (hsphere z (mem_sphere_zero_iff_norm.mpr hr))
  have hM : ∀ z ∈ sphere 0 R, H z ≤ A * R * Real.sqrt R := by
    intro z hz
    have hzU := sphere_subset_closedBall hz
    have hsum : (∑ w ∈ S, (analyticOrderNatAt F w : ℝ) * Real.log ‖canonicalFactor R w z‖) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [norm_canonicalFactor_eval_circle_eq_one (hS hw).1 hz, Real.log_one, mul_zero]
    simpa only [log_eq hzU (hsphere z hz), hsum, sub_zero] using
      hGrowth R z hR1 (mem_sphere_zero_iff_norm.mp hz) (hsphere z hz)
  have hpos : |x| ≤ R / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hxU : (x : ℂ) ∈ U := mem_closedBall_zero_iff.mpr (by
    rw [norm_real, Real.norm_eq_abs]; linarith)
  have hnxU : -(x : ℂ) ∈ U := mem_closedBall_zero_iff.mpr (by
    rw [norm_neg, norm_real, Real.norm_eq_abs]; linarith)
  have hxF : F (x : ℂ) ≠ 0 := by
    intro h
    have he := hAxis (x : ℂ) h
    simp at he
    linarith
  have hnxF : F (-(x : ℂ)) ≠ 0 := by rwa [hEven]
  have hzeroU : (0 : ℂ) ∈ U := mem_closedBall_self hR0.le
  have log0 := log_eq hzeroU h₀
  have logx := log_eq hxU hxF
  have lognx := log_eq hnxU hnxF
  have logEven : H (x : ℂ) = H (-(x : ℂ)) := by
    have he : (∑ w ∈ S, (analyticOrderNatAt F w : ℝ) * Real.log ‖canonicalFactor R w (-(x : ℂ))‖) =
         ∑ w ∈ S, (analyticOrderNatAt F w : ℝ) * Real.log ‖canonicalFactor R w (x : ℂ)‖ := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← hrep hw, canonical_log_even hR0 (htim hw)]
    rw [hEven, he] at lognx
    linarith
  have hbig : L ≤ H 0 := by
    have hsum : 0 ≤ ∑ w ∈ S,
        (analyticOrderNatAt F w : ℝ) * Real.log ‖canonicalFactor R w 0‖ := by
      refine Finset.sum_nonneg fun w hw => mul_nonneg (Nat.cast_nonneg _) ?_
      have ht : |w.im| ≤ R := (abs_im_le_norm w).trans (mem_ball_zero_iff.mp (hS hw).1).le
      rw [← hrep hw]
      exact canonical_log_zero_nonneg hR0 (htim hw) ht
    change Real.log ‖F 0‖ ≤ H 0
    linarith
  have hAb := harmonic_symmetric_bound hR0 hpos hHar logEven hM
  have hH : H (x : ℂ) - H 0 ≤ 1 :=
    (le_abs_self _).trans (hAb.trans (paired_error_bound hA hR1 hbig hB))
  have hsum : (∑ w ∈ S, (analyticOrderNatAt F w : ℝ) *
    (Real.log ‖canonicalFactor R w 0‖ - Real.log ‖canonicalFactor R w (x : ℂ)‖)) ≤ C * x + D := by
    refine (Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg (analyticOrderNatAt F w)))).trans (hZeros S (fun w hw => (hS hw).2) x hx)
    simpa only [hrep hw] using canonical_log_sub_le hR0 (htim hw) x
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  linarith

end
end LittlewoodLocal.Disk

end

section

/- Match the boundary orders to the completed zeta and rule out the last eventual sign. -/

open Complex Filter Topology Set

namespace LittlewoodLocal

open ErrorTransform

theorem xi_order_eq (w : ℂ) (hw : w.re = 0) :
    analyticOrderNatAt Xi.f w = mult w.im := by
  let E (z : ℂ) := z + 3 / 2
  let e (z : ℂ) := z + 1 / 2
  let g (z : ℂ) := e z * Gammaℝ (e z)
  have hE : HasDerivAt E 1 w := (hasDerivAt_id w).add_const _
  have hEa : AnalyticAt ℂ E w := analyticAt_id.add analyticAt_const
  have hea : AnalyticAt ℂ e w := analyticAt_id.add analyticAt_const
  have hre : 0 < (e w).re := by simp [e, add_re, hw]
  have hΓ0 := Gammaℝ_ne_zero_of_re_pos hre
  have hΓ : AnalyticAt ℂ Gammaℝ (e w) := by
    have h := (differentiable_Gammaℝ_inv.analyticAt (e w)).inv (inv_ne_zero hΓ0)
    have he : (fun z : ℂ => (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by
      funext z
      simp only [Pi.inv_apply, inv_inv]
    rwa [he] at h
  have hg : AnalyticAt ℂ g w := hea.mul (hΓ.comp (f := e) hea)
  have hg0 : g w ≠ 0 := mul_ne_zero (fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre) hΓ0
  have hnear : ∀ᶠ z in 𝓝 w, e z ∈ {s : ℂ | 0 < s.re} :=
    (Zeta.rePos_open.preimage (continuous_id.add_const (1 / 2 : ℂ))).mem_nhds hre
  have heq : Xi.f =ᶠ[𝓝 w] g * (Z ∘ E) := by
    filter_upwards [hnear] with z hz
    change Xi.xi (e z) = g z * Z (E z)
    rw [Xi.xi_eq_reg hz]
    have h : E z - 1 = e z := by dsimp [E, e]; ring
    simp only [g, Z, h]
  have hline : E w = line w.im := by
    have hw' : (w.im : ℂ) * I = w := by simpa [hw] using re_add_im w
    unfold E line
    linear_combination -hw'
  rw [analyticOrderNatAt, mult, analyticOrderNatAt, analyticOrderAt_congr heq,
    analyticOrderAt_mul hg ((Z_diff.analyticAt (E w)).comp hEa),
    hg.analyticOrderAt_eq_zero.mpr hg0, zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hEa (by rw [hE.deriv]; exact one_ne_zero), hline]

-- Background: A. E. Ingham, On the difference between the number of primes and
-- the logarithmic integral, Quart. J. Math. 7 (1936), 249–266.
theorem frequently_discrete_gt (a : ℝ) : ∃ᶠ n : ℕ in atTop, a < discreteError n := by
  by_contra he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((not_frequently.mp he).mono fun _ h => le_of_not_gt h)
  have hb : ∀ n, 0 ≤ tail (-1) a N n := by
    intro n
    unfold tail
    split_ifs with hn
    · exact le_rfl
    · linarith [hN n (le_of_not_gt hn)]
  have hq : (-1 : ℝ) ≠ 0 := by norm_num
  have hNo : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta₁ s ≠ 0 := by
    intro s hs
    have h := Z_ne_zero_of_tail hq hb (w := s + 1) (by simp [add_re]; linarith)
    simpa only [Z, add_sub_cancel_right] using h
  have hAxis (z : ℂ) (h : Xi.f z = 0) : z.re = 0 := Xi.f_zero_re hNo h
  obtain ⟨C, D, hs⟩ := Spectral.sum_logFactor_bounded (Spectral.positive_boundary hq hb)
  have hZ (s : Finset ℂ) (h : ∀ w ∈ s, Xi.f w = 0) (x : ℝ) (hx : 1 ≤ x) :
      ∑ w ∈ s, (analyticOrderNatAt Xi.f w : ℝ) * logFactor x w.im ≤ C * x + D := by
    have hi : Set.InjOn Complex.im (s : Set ℂ) := by
      intro w hw z hz heq
      exact Complex.ext ((hAxis w (h w hw)).trans (hAxis z (h z hz)).symm) heq
    refine le_trans ?_ (hs x hx (s.image Complex.im))
    rw [Finset.sum_image hi]
    apply Finset.sum_le_sum
    intro w hw
    rw [xi_order_eq w (hAxis w (h w hw))]
  obtain ⟨A, hA, hGrowth⟩ := Xi.xi_log_bound
  exact Xi.xi_not_linear C (D + Real.log ‖Xi.f 0‖ + 1)
    (Disk.logNorm_le_of_zeros (fun z => Xi.f_diff.analyticAt z)
      Xi.f_zero_ne Xi.f_even hAxis hA hGrowth hZ)

end LittlewoodLocal

-- Problem: SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes (known)
-- Credit: @apullin

theorem OMA.solution : type_of% @SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes := by
  exact LittlewoodLocal.sign_changes_of_discrete LittlewoodLocal.frequently_discrete_gt
    LittlewoodLocal.ErrorTransform.frequently_discrete_lt

end
