import OMAReductions.R_oeis_a351509_R1
import Mathlib

/-!
The normalized square-root iterates converge holomorphically on a neighborhood of the
closed unit disk punctured at (1). Logarithmic coordinates bound the remainder near (1).
Cauchy's formula and dominated convergence identify the Fourier coefficients of its
integrable derivative trace.
-/

open Complex Filter MeasureTheory Set Metric
open scoped Topology FourierTransform NNReal ENNReal Interval

noncomputable section

namespace A351509

private def q (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => Complex.sqrt (1 + z * (q z k - 1))

/-- The product normalization extends the normalized iterates through (z=0). -/
private def v (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => v z k * (2 / (1 + q z (k + 1)))

private lemma sqrt_sq' (x : ℂ) : (Complex.sqrt x)^2 = x :=
  Complex.cpow_nat_inv_pow x (by decide : (2 : ℕ) ≠ 0)

private lemma sqrt_re_nonneg' (x : ℂ) : 0 ≤ (Complex.sqrt x).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  positivity

private lemma sqrt_re_pos' {x : ℂ} (hx : x ∈ slitPlane) :
    0 < (Complex.sqrt x).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re, Real.sqrt_pos]
  rcases hx with hx | hx
  · linarith [norm_nonneg x]
  · have hh : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [Complex.abs_re_le_norm x, sq_pos_of_ne_zero hx, abs_nonneg x.re,
      sq_abs x.re, norm_nonneg x]

private lemma q_re (z : ℂ) (k : ℕ) : 0 ≤ (q z k).re := by
  cases k with
  | zero => simp [q]
  | succ k => exact sqrt_re_nonneg' _

private lemma q_denom (z : ℂ) (k : ℕ) : 1 + (q z k).re ≤ ‖1 + q z k‖ := by
  simpa only [add_re, one_re] using Complex.re_le_norm (1 + q z k)

private lemma q_denom_ne (z : ℂ) (k : ℕ) : 1 + q z k ≠ 0 := by
  have h := q_denom z k
  intro e
  rw [e, norm_zero] at h
  linarith [q_re z k]

private lemma q_step (z : ℂ) (k : ℕ) :
    1 - q z (k + 1) = z * (1 - q z k) / (1 + q z (k + 1)) := by
  apply (eq_div_iff (q_denom_ne z _)).2
  have hs : (q z (k + 1))^2 = 1 + z * (q z k - 1) := sqrt_sq' _
  linear_combination -hs

private lemma v_eq (z : ℂ) (k : ℕ) :
    (z / 2)^k * v z k = 1 - q z k := by
  induction k with
  | zero => simp [q, v]
  | succ k ih =>
    rw [q_step, v, pow_succ]
    calc
      (z / 2)^k * (z / 2) * (v z k * (2 / (1 + q z (k + 1)))) =
          z * ((z / 2)^k * v z k) / (1 + q z (k + 1)) := by ring
      _ = _ := by rw [ih]

private lemma v_sub (z : ℂ) (k : ℕ) :
    v z (k + 1) - v z k = v z (k + 1) * (1 - q z (k + 1)) / 2 := by
  rw [v]
  field_simp [q_denom_ne]
  ring

private lemma q_step_norm (z : ℂ) (k : ℕ) :
    ‖1 - q z (k + 1)‖ ≤ ‖z‖ * ‖1 - q z k‖ := by
  rw [q_step, norm_div, norm_mul]
  exact div_le_self (by positivity) (by linarith [q_denom z (k + 1), q_re z (k + 1)])

private lemma q_rad_mem {z : ℂ} {k : ℕ} (h : ‖z‖ * ‖1 - q z k‖ < 1) :
    1 + z * (q z k - 1) ∈ slitPlane := by
  apply Or.inl
  have hr := Complex.re_le_norm (-(z * (q z k - 1)))
  rw [neg_re, norm_neg, norm_mul, norm_sub_rev (q z k) 1] at hr
  simp only [add_re, one_re]
  linarith

/-- The domain on which the first (k) square roots avoid the branch cut. -/
private def dom : ℕ → Set ℂ
  | 0 => univ
  | k + 1 => dom k ∩ {z | 1 + z * (q z k - 1) ∈ slitPlane}

private lemma dom_succ_sub (k : ℕ) : dom (k + 1) ⊆ dom k := inter_subset_left

private lemma dom_antitone : Antitone dom := antitone_nat_of_succ_le dom_succ_sub

private lemma dom_open_diff (k : ℕ) : IsOpen (dom k) ∧ DifferentiableOn ℂ (fun z => q z k) (dom k) := by
  induction k with
  | zero => exact ⟨isOpen_univ, differentiableOn_const _⟩
  | succ k ih =>
    have hrad : DifferentiableOn ℂ (fun z => 1 + z * (q z k - 1)) (dom k) := by
      exact (differentiableOn_const _).add (differentiableOn_id.mul (ih.2.sub (differentiableOn_const _)))
    refine ⟨hrad.continuousOn.isOpen_inter_preimage ih.1 isOpen_slitPlane, ?_⟩
    exact differentiableOn_sqrt.comp (hrad.mono (dom_succ_sub k)) fun _ hz => hz.2

private lemma v_diff (k : ℕ) : DifferentiableOn ℂ (fun z => v z k) (dom k) := by
  induction k with
  | zero => exact differentiableOn_const _
  | succ k ih =>
    rw [show (fun z => v z (k+1)) = fun z => v z k * (2 / (1 + q z (k+1))) from rfl]
    exact (ih.mono (dom_succ_sub k)).mul
      ((differentiableOn_const _).div ((differentiableOn_const _).add (dom_open_diff _).2)
        fun z _ => q_denom_ne z _)

/-- After entry into the disk of radius (1/4) about (1), the iterates contract geometrically. -/
private def trap (k : ℕ) : Set ℂ :=
  dom k ∩ {z | ‖1 - q z k‖ < 1/4} ∩ {z | ‖z‖ < 9/8}

private def region : Set ℂ := ⋃ k, trap k

private lemma trap_open (k : ℕ) : IsOpen (trap k) := by
  have hc : ContinuousOn (fun z => ‖1 - q z k‖) (dom k) :=
    (continuousOn_const.sub (dom_open_diff k).2.continuousOn).norm
  exact (hc.isOpen_inter_preimage (dom_open_diff k).1 isOpen_Iio).inter
    (isOpen_lt continuous_norm continuous_const)

private lemma region_open : IsOpen region := isOpen_iUnion trap_open

private lemma trap_basic {z : ℂ} {k : ℕ}
    (hz : ‖z‖ < 9/8) (hw : ‖1 - q z k‖ < 1/4) :
    ‖1 - q z (k + 1)‖ ≤ (3/4) * ‖1 - q z k‖ ∧
    ‖2 / (1 + q z (k + 1))‖ ≤ 6/5 := by
  have hw' : ‖1 - q z (k + 1)‖ ≤ 9/32 :=
    (q_step_norm z k).trans (by
      nlinarith [mul_le_mul hz.le hw.le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 9/8)])
  have hden : 5/3 ≤ ‖1 + q z (k + 1)‖ := by
    have h := norm_sub_norm_le (2:ℂ) (1 + q z (k + 1))
    rw [show (2:ℂ) - (1 + q z (k + 1)) = 1 - q z (k + 1) by ring] at h
    norm_num at h
    linarith
  constructor
  · rw [q_step, norm_div, norm_mul, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hz.le (norm_nonneg (1 - q z k)),
      mul_le_mul_of_nonneg_right hden (norm_nonneg (1 - q z k))]
  · rw [norm_div, div_le_iff₀ (by linarith)]
    norm_num
    linarith

private lemma trap_next {z : ℂ} {k : ℕ} (h : z ∈ trap k) : z ∈ trap (k+1) := by
  obtain ⟨⟨hd, hw⟩, hz⟩ := h
  have hd' := q_rad_mem (z := z) (k := k) (by
    nlinarith [mul_le_mul hz.le hw.le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 9/8)])
  have hh := (trap_basic hz hw).1
  exact ⟨⟨⟨hd, hd'⟩, by change ‖1-q z (k+1)‖ < 1/4; linarith [show ‖1-q z k‖ < 1/4 from hw]⟩, hz⟩

private lemma trap_mono : Monotone trap := monotone_nat_of_le_succ fun _ _ h => trap_next h

private lemma v_bound (z : ℂ) (k : ℕ) : ‖v z k‖ ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp [v]
  | succ k ih =>
    rw [v, norm_mul, pow_succ]
    gcongr
    rw [norm_div]
    norm_num
    exact div_le_self (by norm_num) (by linarith [q_re z (k+1), q_denom z (k+1)])

private lemma trap_bounds {z : ℂ} {N : ℕ} (hz : z ∈ trap N) (k : ℕ) :
    ‖1 - q z (N+k)‖ ≤ (3/4:ℝ)^k * (1/4) ∧
    ‖v z (N+k)‖ ≤ (6/5:ℝ)^k * 2^N := by
  induction k with
  | zero => simpa using And.intro (show ‖1 - q z N‖ < 1/4 from hz.1.2).le (v_bound z N)
  | succ k ih =>
    have h := trap_mono (Nat.le_add_right N k) hz
    obtain ⟨ha,hb⟩ := trap_basic h.2 h.1.2
    rw [Nat.add_succ, pow_succ, pow_succ]
    constructor
    · exact ha.trans (by
        rw [mul_comm ((3/4:ℝ)^k) (3/4), mul_assoc]
        gcongr
        exact ih.1)
    · rw [v, norm_mul]
      calc
        _ ≤ ((6/5:ℝ)^k * 2^N) * (6/5) := mul_le_mul ih.2 hb (norm_nonneg _) (by positivity)
        _ = _ := by ring

private def inc (k : ℕ) (z : ℂ) : ℂ := v z (k+1) - v z k

private lemma inc_bound {z : ℂ} {N : ℕ} (hz : z ∈ trap N) (k : ℕ) :
    ‖inc (N+k) z‖ ≤ (2:ℝ)^N * (9/10:ℝ)^(k+1) := by
  obtain ⟨h₁, h₂⟩ := trap_bounds hz (k+1)
  rw [inc, v_sub, norm_div, norm_mul]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (((6/5:ℝ)^(k+1) * 2^N) * ((3/4:ℝ)^(k+1) * (1/4))) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^N * (9/10:ℝ)^(k+1) / 8 := by
      rw [show (9/10:ℝ) = (6/5)*(3/4) by norm_num, mul_pow]
      ring
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

private lemma inc_majorant (N : ℕ) :
    Summable (fun k : ℕ => (2:ℝ)^N * (9/10:ℝ)^(k+1)) := by
  apply ((summable_geometric_of_norm_lt_one
    (show ‖(9/10:ℝ)‖ < 1 by norm_num)).mul_left ((2:ℝ)^N * (9/10))).congr
  intro k
  rw [pow_succ]
  ring

private lemma summable_inc {z : ℂ} {N : ℕ} (hz : z ∈ trap N) :
    Summable fun k => inc k z := by
  apply (summable_nat_add_iff N).1
  apply Summable.of_norm_bounded (inc_majorant N)
  intro k
  simpa only [add_comm N k] using inc_bound hz k

private def B (z : ℂ) : ℂ := 1 + ∑' k, inc k z

private lemma sum_inc (z : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, inc k z) = v z n - 1 := by
  induction n with
  | zero => simp [v]
  | succ n ih => rw [Finset.sum_range_succ, ih, inc]; ring

private lemma v_tendsto {z : ℂ} (hz : z ∈ region) : Tendsto (v z) atTop (𝓝 (B z)) := by
  obtain ⟨N, hN⟩ := mem_iUnion.mp hz
  have hh := (summable_inc hN).hasSum.tendsto_sum_nat
  apply (tendsto_const_nhds.add hh).congr
  intro n
  rw [sum_inc]
  ring

private lemma q_tendsto {z : ℂ} (hz : z ∈ region) : Tendsto (q z) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := mem_iUnion.mp hz
  rw [← tendsto_add_atTop_iff_nat N]
  have h : Tendsto (fun k : ℕ => ‖1 - q z (k+N)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) < 1)).mul_const (1/4:ℝ))
    simpa [add_comm k N] using (trap_bounds hN k).1
  simpa [tendsto_iff_norm_sub_tendsto_zero, norm_sub_rev] using h

private lemma quotient_tendsto {z : ℂ} (hz : z ∈ region) (hn : z ≠ 0) :
    Tendsto (fun k => ((q z k)⁻¹ - 1) / (z/2)^k) atTop (𝓝 (B z)) := by
  have hq := q_tendsto hz
  have hv := (v_tendsto hz).div hq one_ne_zero
  apply (by simpa only [div_one, Pi.div_def] using hv :
    Tendsto (fun k => v z k / q z k) atTop (𝓝 (B z))).congr'
  have he : ∀ᶠ k in atTop, q z k ≠ 0 := hq.eventually_ne one_ne_zero
  filter_upwards [he] with k hk
  have hlam : z / 2 ≠ 0 := div_ne_zero hn (by norm_num)
  field_simp [hk, hlam]
  linear_combination v_eq z k

private lemma B_diff : DifferentiableOn ℂ B region := by
  refine DifferentiableOn.iUnion_of_isOpen ?_ trap_open
  intro N
  have hi (k : ℕ) : DifferentiableOn ℂ (inc (N+k)) (trap N) :=
    ((v_diff (N+k+1)).mono fun _ hz => (trap_mono (by omega : N ≤ N+k+1) hz).1.1).sub
      ((v_diff (N+k)).mono fun _ hz => (trap_mono (by omega : N ≤ N+k) hz).1.1)
  have ht := differentiableOn_tsum_of_summable_norm (inc_majorant N) hi (trap_open N)
    (fun k _ hz => inc_bound hz k)
  apply (((v_diff N).mono (fun _ hz => hz.1.1)).add ht).congr
  intro z hz
  rw [B, ← (summable_inc hz).sum_add_tsum_nat_add N, sum_inc]
  simp only [Pi.add_apply, add_comm _ N]
  ring

private lemma disk_re {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) : 0 < (1-z).re := by
  simp only [sub_re, one_re]
  by_contra! h
  have hre : z.re = 1 := le_antisymm ((re_le_norm z).trans hz) (by linarith)
  have he := Complex.sq_norm z
  rw [Complex.normSq_apply, hre] at he
  have him : z.im = 0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1 + ‖z‖ by positivity)]
  exact hne (Complex.ext (by simpa) (by simpa))

private lemma enter_region {z : ℂ} (hz : ‖z‖ < 9/8)
    (hd : ∀ k, z ∈ dom k) (hq : Tendsto (q z) atTop (𝓝 1)) : z ∈ region := by
  have he := (tendsto_const_nhds.sub hq).norm.eventually_lt_const
    (show ‖(1:ℂ)-1‖ < 1/4 by norm_num)
  obtain ⟨N, hN⟩ := he.exists
  exact mem_iUnion.mpr ⟨N, ⟨⟨hd N,hN⟩,hz⟩⟩

private lemma disk_region {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) : z ∈ region := by
  have hr : 1 + z * (q z 0 - 1) ∈ slitPlane := by
    have := disk_re hz hne
    apply Or.inl
    simpa [q, sub_eq_add_neg] using this
  have hqr : 0 < (q z 1).re := sqrt_re_pos' hr
  have hfirst : ‖1 - q z 1‖ < 1 := by
    rw [show (1:ℕ) = 0+1 by rfl, q_step, norm_div, norm_mul]
    apply (div_lt_iff₀ (by linarith [q_denom z 1])).2
    simpa [q] using hz.trans_lt (show 1 < ‖1 + q z 1‖ by linarith [q_denom z 1])
  let d := ‖1 - q z 1‖
  let c := (1 + Real.sqrt (1-d))⁻¹
  have hc : 0 ≤ c := by positivity
  have hc' : c < 1 := by
    rw [show c = 1 / (1 + Real.sqrt (1-d)) by simp [c, one_div] ]
    apply (div_lt_iff₀ (by positivity)).2
    have := Real.sqrt_pos.2 (show 0 < 1-d by dsimp [d]; linarith)
    linarith
  have hstep (n : ℕ) (hw : ‖1-q z n‖ ≤ d) :
      ‖1-q z (n+1)‖ ≤ c * ‖1-q z n‖ := by
    have hre : 1-d ≤ (1+z*(q z n-1)).re := by
      have hh := Complex.re_le_norm (-(z*(q z n-1)))
      rw [neg_re, norm_neg, norm_mul, norm_sub_rev (q z n) 1] at hh
      have hm := mul_le_mul_of_nonneg_right hz (norm_nonneg (1-q z n))
      simp only [add_re, one_re]
      linarith
    have hq : Real.sqrt (1-d) ≤ (q z (n+1)).re := by
      rw [q, Complex.sqrt, Complex.cpow_inv_two_re]
      apply Real.sqrt_le_sqrt
      have := Complex.re_le_norm (1+z*(q z n-1))
      linarith
    rw [q_step, norm_div, norm_mul, div_le_iff₀ (by linarith [q_denom z (n+1), q_re z (n+1)])]
    calc
      _ ≤ ‖1-q z n‖ := by simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg (1-q z n))
      _ = c * ‖1-q z n‖ * (1 + Real.sqrt (1-d)) := by
        dsimp [c]
        field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (norm_nonneg _))
        linarith [q_denom z (n+1)]
  have hi (n : ℕ) : z ∈ dom (n+1) ∧ ‖1 - q z (n+1)‖ ≤ c^n*d := by
    induction n with
    | zero => exact ⟨⟨mem_univ _,hr⟩, by simp [d]⟩
    | succ n ih =>
      have hpow : c^n ≤ 1 := pow_le_one₀ hc hc'.le
      have hd : ‖1-q z (n+1)‖ ≤ d := ih.2.trans (by
        simpa using mul_le_mul_of_nonneg_right hpow (show 0 ≤ d from norm_nonneg _))
      refine ⟨⟨ih.1, q_rad_mem ?_⟩,?_⟩
      · exact (by simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg (1-q z (n+1))) :
          ‖z‖ * ‖1-q z (n+1)‖ ≤ ‖1-q z (n+1)‖).trans_lt (hd.trans_lt hfirst)
      · exact (hstep (n+1) hd).trans
          (by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 hc)
  apply enter_region (hz.trans_lt (by norm_num))
  · intro k
    cases k with
    | zero => exact mem_univ _
    | succ k => exact (hi k).1
  · rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa only [norm_sub_rev (q z (n+1)) 1] using (hi n).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const d

private def E (z : ℂ) := B z + Complex.log (1-z)

private lemma region_slit {z : ℂ} (hz : z ∈ region) : 1-z ∈ slitPlane := by
  obtain ⟨N, hN⟩ := mem_iUnion.mp hz
  have h := (trap_mono (show N ≤ N+1 by omega) hN).1.1
  have h' := (dom_antitone (show 1 ≤ N+1 by omega) h).2
  simpa [q,sub_eq_add_neg] using h'

private lemma E_diff : DifferentiableOn ℂ E region := by
  refine B_diff.add (fun z hz => ?_)
  exact ((Complex.hasDerivAt_log (region_slit hz)).differentiableAt.comp z
    ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)).differentiableWithinAt

/- The logarithmic coordinate near the singular point. -/

private def U (s : ℝ) : ℝ := (2/3) * (-Real.log s)

private lemma rpow_log_poly_zero (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Tendsto (fun s : ℝ => (-Real.log s)^n * s^a) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => -Real.log s) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) a ha).comp ht
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_apply]
  rw [Real.rpow_natCast, Real.rpow_def_of_pos hs]
  congr 2
  ring

private lemma near_parameters :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧
      ∀ s : ℝ, 0 < s → s < δ →
        Real.pi ≤ (-Real.log s)/3 ∧ s^(1/3:ℝ) ≤ 1/8 ∧
        s^(1/3:ℝ) * U s ≤ 1/8 ∧ s^(1/6:ℝ) * (U s)^2 ≤ 1 := by
  have hL : Tendsto (fun s : ℝ => -Real.log s) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), 3 * Real.pi ≤ -Real.log s :=
    hL.eventually_ge_atTop _
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ), s^(1/3:ℝ) < 1/8 := by
    apply (show Tendsto (fun s : ℝ => s^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) by
      simpa using rpow_log_poly_zero (1/3) (by norm_num) 0).eventually_lt_const
    norm_num
  have h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ), s^(1/3:ℝ) * U s < 1/8 := by
    have ht := (rpow_log_poly_zero (1/3) (by norm_num) 1).mul_const (2/3:ℝ)
    have h' := (show Tendsto (fun s : ℝ => s^(1/3:ℝ) * U s) (𝓝[>] 0) (𝓝 0) by
      simpa [U, mul_assoc, mul_comm, mul_left_comm] using ht)
    exact h'.eventually_lt_const (by norm_num)
  have h₃ : ∀ᶠ s in 𝓝[>] (0:ℝ), s^(1/6:ℝ) * (U s)^2 < 1 := by
    have ht := (rpow_log_poly_zero (1/6) (by norm_num) 2).mul_const ((2/3:ℝ)^2)
    have h' := (show Tendsto (fun s : ℝ => s^(1/6:ℝ) * (U s)^2) (𝓝[>] 0) (𝓝 0) by
      simpa [U, mul_pow, mul_assoc, mul_comm, mul_left_comm] using ht)
    exact h'.eventually_lt_const zero_lt_one
  obtain ⟨d, hd, he⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (h₀.and (h₁.and (h₂.and h₃))))
  refine ⟨min d (1/8), lt_min hd (by norm_num), min_le_right _ _, ?_⟩
  intro s hs hs'
  have hb : s ∈ Metric.ball (0:ℝ) d := by
    simpa [Real.dist_eq, abs_of_pos hs] using hs'.trans_le (min_le_left d (1/8))
  obtain ⟨ha,hb,hc,hd⟩ := he s hb hs
  exact ⟨by linarith, hb.le, hc.le, hd.le⟩

private lemma log_norm_bound (x : ℂ) : ‖Complex.log x‖ ≤ |Real.log ‖x‖| + Real.pi := by
  rw [← Complex.re_add_im (Complex.log x), Complex.log_re, Complex.log_im]
  have h := norm_add_le (↑(Real.log ‖x‖) : ℂ) (↑x.arg * I)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one] at h
  exact h.trans (add_le_add_right (abs_arg_le_pi x) _)

private def logInput (eps u : ℂ) := eps * (Complex.exp (-u) - 1)

private def logNext (eps u : ℂ) := (u + Complex.log (1 + logInput eps u)) / 2

private def defect (eps u : ℂ) := (Complex.log (1 + logInput eps u) + eps*u) / 2

private lemma logNext_eq (eps u : ℂ) :
    logNext eps u = ((1-eps)/2) * u + defect eps u := by
  unfold logNext defect
  ring

private lemma exp_sub_linear (x : ℂ) : ‖exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp x 1

private lemma exp_sub_quadratic (x : ℂ) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 * Real.exp ‖x‖ := by
  simpa [Finset.sum_range_succ, sub_add_eq_sub_sub] using
    Complex.norm_exp_sub_sum_le_norm_mul_exp x 2

private lemma log_sub_quadratic {x : ℂ} (hx : ‖x‖ ≤ 1/2) :
    ‖Complex.log (1+x)-x‖ ≤ ‖x‖^2 := by
  have h := Complex.norm_log_one_add_sub_self_le (show ‖x‖ < 1 by linarith)
  apply h.trans
  have h' : (1-‖x‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg ‖x‖)]

private lemma log_step_bounds {eps u : ℂ} (hs : 0 < ‖eps‖)
    (hu : ‖u‖ ≤ U ‖eps‖)
    (hsmall : ‖eps‖^(1/3:ℝ) ≤ 1/8)
    (hU : ‖eps‖^(1/3:ℝ) * U ‖eps‖ ≤ 1/8) :
    ‖logInput eps u‖ ≤ (1/8:ℝ) ∧
    ‖logNext eps u‖ ≤ (5/8:ℝ) * ‖u‖ ∧
    ‖defect eps u‖ ≤ ‖eps‖^(1/3:ℝ) * ‖u‖^2 := by
  let s := ‖eps‖
  let a := s^(1/3:ℝ)
  have ha : 0 ≤ a := by positivity
  have hex : s * Real.exp ‖u‖ ≤ a := by
    calc
      _ ≤ s * Real.exp (U s) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hs.le
      _ = a := by
        change s * Real.exp ((2/3)*(-Real.log s)) = s^(1/3:ℝ)
        rw [Real.rpow_def_of_pos hs]
        conv_lhs => lhs; rw [← Real.exp_log (show 0 < s from hs)]
        rw [← Real.exp_add]
        congr 1
        ring
  have hv : ‖logInput eps u‖ ≤ a * ‖u‖ := by
    rw [logInput, norm_mul]
    have h := exp_sub_linear (-u)
    rw [norm_neg] at h
    calc
      _ ≤ s * (‖u‖ * Real.exp ‖u‖) := mul_le_mul_of_nonneg_left h hs.le
      _ = (s * Real.exp ‖u‖) * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hex (norm_nonneg _)
  have hv' : ‖logInput eps u‖ ≤ 1/8 :=
    hv.trans ((mul_le_mul_of_nonneg_left hu ha).trans hU)
  have hl := Complex.norm_log_one_add_half_le_self (hv'.trans (by norm_num))
  refine ⟨hv', ?_, ?_⟩
  · rw [logNext, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    apply (norm_add_le _ _).trans
    have hl' : ‖Complex.log (1+logInput eps u)‖ ≤ (3/2:ℝ) * (a * ‖u‖) :=
      hl.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
    calc
      _ ≤ ‖u‖ + (3/2:ℝ) * (a * ‖u‖) := add_le_add_right hl' _
      _ ≤ ‖u‖ + (3/2:ℝ) * ((1/8:ℝ) * ‖u‖) := by gcongr
      _ ≤ _ := by linarith [norm_nonneg u]
  · have hq : ‖logInput eps u + eps * u‖ ≤ a * ‖u‖^2 := by
      rw [show logInput eps u + eps*u = eps*(exp (-u) - 1 - (-u)) by unfold logInput; ring,
        norm_mul]
      have h := exp_sub_quadratic (-u)
      rw [norm_neg] at h
      calc
        _ ≤ s * (‖u‖^2 * Real.exp ‖u‖) := mul_le_mul_of_nonneg_left h hs.le
        _ = (s * Real.exp ‖u‖) * ‖u‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hex (sq_nonneg _)
    have hb : ‖logInput eps u‖^2 ≤ a * ‖u‖^2 := by
      calc
        _ ≤ (a * ‖u‖)^2 := by gcongr
        _ = a^2 * ‖u‖^2 := mul_pow _ _ _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left ((show a ≤ 1/8 from hsmall).trans (by norm_num : (1:ℝ)/8 ≤ 1)) ha]
    rw [defect, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    rw [show Complex.log (1+logInput eps u) + eps*u =
        (Complex.log (1+logInput eps u) - logInput eps u) + (logInput eps u + eps*u) by ring]
    exact (norm_add_le _ _).trans (by
      linarith [log_sub_quadratic (hv'.trans (by norm_num))])

private lemma half_im (z : ℂ) : (z / 2).im = z.im / 2 := by
  rw [div_eq_mul_inv, show (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℂ) by simp,
    Complex.mul_im]
  simp [div_eq_mul_inv]

private lemma square_slit {z : ℂ} (hz : 0 < z.re) : z^2 ∈ slitPlane := by
  by_cases hi : z.im = 0
  · apply Or.inl
    rw [pow_two, mul_re, hi]
    simpa using mul_pos hz hz
  · apply Or.inr
    rw [pow_two, mul_im, mul_comm z.im z.re, ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hz.ne' hi)

private lemma logNext_exp {eps u : ℂ} (hu : |u.im| ≤ Real.pi/2)
    (hv : ‖logInput eps u‖ ≤ 1/8) :
    0 < (exp (logNext eps u)).re ∧
    (exp (logNext eps u))^2 = 1 + (1-eps)*(exp u-1) ∧
    |(logNext eps u).im| ≤ Real.pi/2 := by
  have hn : 1 + logInput eps u ≠ 0 := by
    intro hi
    have hh : logInput eps u = -1 := by linear_combination hi
    rw [hh, norm_neg, norm_one] at hv
    norm_num at hv
  have hlog := (Complex.norm_log_one_add_half_le_self (hv.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3/2))
  have him : |(logNext eps u).im| < Real.pi/2 := by
    rw [logNext, half_im, add_im, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hi := abs_add_le u.im (Complex.log (1+logInput eps u)).im
    have h := (Complex.abs_im_le_norm (Complex.log (1+logInput eps u))).trans hlog
    linarith [Real.pi_gt_three]
  refine ⟨?_, ?_, him.le⟩
  · rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp him))
  · rw [pow_two, ← Complex.exp_add, logNext,
      show (u + Complex.log (1+logInput eps u))/2 + (u + Complex.log (1+logInput eps u))/2 =
        u + Complex.log (1+logInput eps u) by ring,
      Complex.exp_add, Complex.exp_log hn, logInput, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
    ring

private lemma normalized_geom {d : ℝ} (hd : 7/16 ≤ d) (hu : d ≤ 1) (k : ℕ) :
    (5/8:ℝ)^(2*k)/d^(k+2) ≤ 6*(9/10:ℝ)^k ∧
    (5/8:ℝ)^(2*k)/d^(k+1) ≤ 6*(9/10:ℝ)^k := by
  have hp : 0 < d := by linarith
  have hpow : (5/8:ℝ)^2/d ≤ 9/10 := by
    rw [div_le_iff₀ hp]
    linarith
  have hc : 1/d^2 ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d + 7/16 by positivity)]
  have he : (5/8:ℝ)^(2*k)/d^(k+2) ≤ 6*(9/10:ℝ)^k := by
    rw [pow_mul, pow_add d k 2, ← div_div, ← div_pow, div_eq_mul_inv, mul_comm]
    have hpp : ((5/8:ℝ)^2/d)^k ≤ (9/10:ℝ)^k := pow_le_pow_left₀ (by positivity) hpow k
    exact mul_le_mul (by simpa [one_div] using hc) hpp (by positivity) (by norm_num)
  refine ⟨he, ?_⟩
  apply le_trans _ he
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [show k+2 = (k+1)+1 by omega, pow_succ]
  exact mul_le_of_le_one_right (by positivity) hu

private lemma norm_limit_of_geom {f : ℕ → ℂ} {C : ℝ}
    (h : ∀ k, ‖f k‖ ≤ C * (9/10:ℝ)^k) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) h
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9/10:ℝ)<1)).const_mul C

private lemma norm_limit_sub_le {p : ℕ → ℂ} {b : ℂ} {C : ℝ}
    (hp : Tendsto p atTop (𝓝 b)) (hn : ∀ k, ‖p (k+1)-p k‖ ≤ C*(9/10:ℝ)^k) :
    ‖b-p 0‖ ≤ 10*C := by
  have hGeom := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num : (9/10:ℝ) < 1)).mul_left C
  have hs : Summable fun k => ‖p (k+1)-p k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hGeom
  have hcs : Summable fun k => p (k+1)-p k := hs.of_norm
  have hts : (∑' k, (p (k+1)-p k)) = b-p 0 := by
    apply tendsto_nhds_unique hcs.hasSum.tendsto_sum_nat
    apply (hp.sub_const (p 0)).congr
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  rw [← hts]
  calc
    _ ≤ ∑' k, ‖p (k+1)-p k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, C*(9/10:ℝ)^k := hs.tsum_le_tsum hn hGeom
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        show ((1:ℝ) - 9/10)⁻¹ = 10 by norm_num]
      ring

private lemma near_bound :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧
      ∀ z : ℂ, 1-z ∈ slitPlane → ‖1-z‖ < δ →
        z ∈ region ∧ ‖E z‖ ≤ 61 * ‖1-z‖^(1/6:ℝ) := by
  obtain ⟨δ, hδ, hδ', hpar⟩ := near_parameters
  refine ⟨δ,hδ,hδ',?_⟩
  intro z hz hsmall
  let eps := 1-z
  let s := ‖eps‖
  let l := z/2
  have hne : eps ≠ 0 := slitPlane_ne_zero hz
  have hs : 0 < s := norm_pos_iff.mpr hne
  have hs1 : s < 1 := lt_trans hsmall (hδ'.trans_lt (by norm_num))
  have hs8 : s < 1/8 := hsmall.trans_le hδ'
  obtain ⟨hpi, h3, hU, h6⟩ := hpar s hs hsmall
  have hzlo : (7/8:ℝ) ≤ ‖z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at hh
    change 1 - ‖z‖ ≤ s at hh
    linarith
  have hzhi : ‖z‖ < (9/8:ℝ) := by
    have hh := norm_sub_norm_le z (1:ℂ)
    rw [norm_one, norm_sub_rev z 1] at hh
    change ‖z‖ - 1 ≤ s at hh
    linarith
  have hl' : 7/16 ≤ ‖l‖ := by
    dsimp [l]
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hl1 : ‖l‖ ≤ 1 := by
    dsimp [l]
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hl : l ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzn : z ≠ 0 := by intro e; norm_num [e] at hzlo
  let u : ℕ → ℂ := Nat.rec (Complex.log eps / 2) (fun _ w => logNext eps w)
  have hu0 : ‖u 0‖ ≤ U s := by
    have h := log_norm_bound eps
    rw [abs_of_neg (Real.log_neg hs hs1)] at h
    change ‖Complex.log eps‖ ≤ -Real.log s + Real.pi at h
    change ‖Complex.log eps / 2‖ ≤ U s
    rw [norm_div, Complex.norm_ofNat, U]
    linarith
  have hUn : 0 ≤ U s := (norm_nonneg _).trans hu0
  have hu (k : ℕ) : ‖u k‖ ≤ (5/8:ℝ)^k * U s := by
    induction k with
    | zero => simpa using hu0
    | succ k ih =>
      have hpow : (5/8:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hus : ‖u k‖ ≤ U s := ih.trans (by
        simpa using mul_le_mul_of_nonneg_right hpow hUn)
      exact (log_step_bounds hs hus h3 hU).2.1.trans
        (by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by norm_num))
  have hus (k : ℕ) : ‖u k‖ ≤ U s := (hu k).trans (by
    have hpow : (5/8:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hpow hUn)
  have hi (k : ℕ) : q z (k+1) = exp (u k) ∧ |(u k).im| ≤ Real.pi/2 ∧ z ∈ dom (k+1) := by
    induction k with
    | zero =>
      have he : 1+z*(q z 0-1) = eps := by simp [eps,q,sub_eq_add_neg]
      refine ⟨?_, ?_, ⟨mem_univ _, ?_⟩⟩
      · rw [q, he, Complex.sqrt, Complex.cpow_def_of_ne_zero hne]
        change exp (Complex.log eps * 2⁻¹) = exp (Complex.log eps / 2)
        rw [div_eq_mul_inv]
      · change |(Complex.log eps / 2).im| ≤ Real.pi/2
        rw [half_im, Complex.log_im, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact div_le_div_of_nonneg_right (abs_arg_le_pi eps) (by norm_num)
      · change 1 + z * (q z 0 - 1) ∈ slitPlane
        rwa [he]
    | succ k ih =>
      obtain ⟨hr, hsq, him⟩ := logNext_exp ih.2.1 (log_step_bounds hs (hus k) h3 hU).1
      have he : (exp (u (k+1)))^2 = 1 + z*(q z (k+1)-1) := by
        change (exp (logNext eps (u k)))^2 = _
        rw [hsq, ih.1]
        congr 2
        dsimp [eps]
        ring
      refine ⟨?_, him, ⟨ih.2.2, ?_⟩⟩
      · rw [q, ← he, Complex.sqrt]
        exact Complex.sq_cpow_two_inv hr
      · change 1+z*(q z (k+1)-1) ∈ slitPlane
        rw [← he]
        exact square_slit hr
  have hlimu : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hu
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num : (5/8:ℝ) < 1)).mul_const (U s)
  have hzR : z ∈ region := by
    apply enter_region hzhi
    · intro k
      cases k with
      | zero => exact mem_univ _
      | succ k => exact (hi k).2.2
    · apply (tendsto_add_atTop_iff_nat 1).1
      simpa only [← funext (fun k => (hi k).1), Complex.exp_zero] using hlimu.cexp
  refine ⟨hzR, ?_⟩
  let p := fun k : ℕ => -u k / l^(k+1)
  have hv (k : ℕ) : v z (k+1) = (1 - exp (u k)) / l^(k+1) :=
    (eq_div_iff (pow_ne_zero _ hl)).2 (by rw [mul_comm, v_eq, (hi k).1])
  have hdif (k : ℕ) : ‖v z (k+1) - p k‖ ≤
      (6*(U s)^2 * Real.exp (U s))*(9/10:ℝ)^k := by
    rw [hv k]
    change ‖(1-exp (u k))/l^(k+1) - (-u k)/l^(k+1)‖ ≤ _
    rw [← sub_div,
      show 1 - exp (u k) - -u k = -(exp (u k)-1-u k) by ring,
      norm_div, norm_neg, norm_pow]
    calc
      _ ≤ (‖u k‖^2 * Real.exp ‖u k‖)/‖l‖^(k+1) := by
        exact div_le_div_of_nonneg_right (exp_sub_quadratic _) (by positivity)
      _ ≤ (((5/8:ℝ)^k * U s)^2 * Real.exp (U s))/‖l‖^(k+1) := by
        gcongr
        · exact hu k
        · exact hus k
      _ = ((U s)^2 * Real.exp (U s)) * ((5/8:ℝ)^(2*k)/‖l‖^(k+1)) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
        ring
      _ ≤ _ := by
        calc
          _ ≤ ((U s)^2 * Real.exp (U s)) * (6*(9/10:ℝ)^k) :=
            mul_le_mul_of_nonneg_left (normalized_geom hl' hl1 k).2 (by positivity)
          _ = _ := by ring
  have hp : Tendsto p atTop (𝓝 (B z)) := by
    have ht := norm_limit_of_geom hdif
    have hvlim := (tendsto_add_atTop_iff_nat 1).2 (v_tendsto hzR)
    apply (show Tendsto (fun k => v z (k+1) - (v z (k+1) - p k)) atTop (𝓝 (B z)) by
      simpa only [sub_zero, Pi.sub_def] using hvlim.sub ht).congr
    intro k
    ring
  have hinc (k : ℕ) : ‖p (k+1)-p k‖ ≤ (6*s^(1/6:ℝ))*(9/10:ℝ)^k := by
    have he : p (k+1) - p k = -defect eps (u k) / l^(k+2) := by
      have hnext : u (k+1) = l*u k + defect eps (u k) := by
        change logNext eps (u k) = _
        rw [logNext_eq]
        congr 2
        dsimp [l,eps]
        ring
      dsimp [p]
      rw [hnext, show k+1+1 = k+2 by omega, show k+2 = (k+1)+1 by omega, pow_succ]
      field_simp [hl]
      ring
    rw [he, norm_div, norm_neg, norm_pow]
    have hdef := (log_step_bounds hs (hus k) h3 hU).2.2
    calc
      _ ≤ (s^(1/3:ℝ) * ‖u k‖^2)/‖l‖^(k+2) := by gcongr
      _ ≤ (s^(1/3:ℝ) * ((5/8:ℝ)^k * U s)^2)/‖l‖^(k+2) := by gcongr; exact hu k
      _ = (s^(1/6:ℝ)) * (s^(1/6:ℝ)*(U s)^2) *
          ((5/8:ℝ)^(2*k)/‖l‖^(k+2)) := by
        rw [show s^(1/3:ℝ) = s^(1/6:ℝ)*s^(1/6:ℝ) by
          rw [← Real.rpow_add hs]; norm_num, mul_pow, ← pow_mul, Nat.mul_comm k 2]
        ring
      _ ≤ _ := by
        calc
          _ ≤ s^(1/6:ℝ) * 1 * (6*(9/10:ℝ)^k) := by
            gcongr
            exact (normalized_geom hl' hl1 k).1
          _ = _ := by ring
  have htail : ‖B z-p 0‖ ≤ 60*s^(1/6:ℝ) := by
    have h := norm_limit_sub_le hp hinc
    linarith
  have hp0 : p 0 + Complex.log eps = -eps * Complex.log eps / z := by
    dsimp [p,u,l,eps]
    simp only [pow_one]
    field_simp [hzn]
    ring
  have hsmall' : ‖p 0 + Complex.log eps‖ ≤ s^(1/6:ℝ) := by
    rw [hp0, norm_div, norm_mul, norm_neg]
    apply (div_le_iff₀ (by positivity : 0 < ‖z‖)).2
    have hlog : ‖Complex.log eps‖ ≤ 2*U s := by
      change ‖Complex.log eps / 2‖ ≤ U s at hu0
      rw [norm_div, Complex.norm_ofNat] at hu0
      linarith
    have hex : s ≤ s^(1/6:ℝ)*s^(1/3:ℝ) := by
      rw [← Real.rpow_add hs]
      norm_num
      exact (Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq' (Real.rpow_one s)
    calc
      _ ≤ (s^(1/6:ℝ)*s^(1/3:ℝ))*(2*U s) := mul_le_mul hex hlog (norm_nonneg _) (by positivity)
      _ = s^(1/6:ℝ)*(2*(s^(1/3:ℝ)*U s)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
  change ‖B z + Complex.log eps‖ ≤ 61*s^(1/6:ℝ)
  rw [show B z + Complex.log eps = (B z - p 0) + (p 0 + Complex.log eps) by ring]
  exact (norm_add_le _ _).trans (by linarith)

/- Cauchy's estimate around each point of the closed disk other than (1). -/

private lemma near_disk_slit {z w : ℂ} (hz : 0 < (1-z).re)
    (hw : ‖w-z‖ ≤ ‖1-z‖/2) : 1-w ∈ slitPlane := by
  by_contra hn
  have hre : (1-w).re ≤ 0 := le_of_not_gt fun h => hn (.inl h)
  have him : (1-w).im = 0 := not_ne_iff.mp fun h => hn (.inr h)
  have hsq := Complex.sq_norm (w-z)
  have hsq' := Complex.sq_norm (1-z)
  rw [Complex.normSq_apply, show w-z = (1-z)-(1-w) by ring, sub_re, sub_im, him, sub_zero] at hsq
  rw [show 1-z-(1-w) = w-z by ring] at hsq
  rw [Complex.normSq_apply] at hsq'
  have ht : ‖1-z‖ ≤ ‖w-z‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by norm_num)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hre, sq_nonneg (1-w).re]
  have hp := (Complex.re_le_norm (1-z)).trans ht
  linarith [Complex.re_le_norm (1-z)]

private lemma near_deriv {δ : ℝ}
    (hnear : ∀ w : ℂ, 1-w ∈ slitPlane → ‖1-w‖ < δ →
      w ∈ region ∧ ‖E w‖ ≤ 61 * ‖1-w‖^(1/6:ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) (hs : ‖1-z‖ < δ/2) :
    ‖deriv E z‖ ≤ 244 * ‖1-z‖^(-(5/6:ℝ)) := by
  let s := ‖1-z‖
  have hp : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hW (w : ℂ) (hw : w ∈ closedBall z (s/2)) :
      w ∈ region ∧ ‖E w‖ ≤ 122*s^(1/6:ℝ) := by
    have hw' : ‖w-z‖ ≤ s/2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hslit := near_disk_slit (disk_re hz hne) hw'
    have hws : ‖1-w‖ ≤ 2*s := by
      have hh := norm_sub_le (1-z:ℂ) (w-z)
      rw [show 1-z-(w-z) = 1-w by ring] at hh
      change ‖1-w‖ ≤ s+‖w-z‖ at hh
      linarith
    have hh := hnear w hslit (hws.trans_lt (by linarith))
    refine ⟨hh.1, hh.2.trans ?_⟩
    calc
      _ ≤ 61 * (2*s)^(1/6:ℝ) := by gcongr
      _ = 61 * (2:ℝ)^(1/6:ℝ) * s^(1/6:ℝ) := by rw [Real.mul_rpow (by norm_num) hp.le]; ring
      _ ≤ _ := by
        have h : (2:ℝ)^(1/6:ℝ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
            (by norm_num : (1/6:ℝ) ≤ 1)
        nlinarith [mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (1/6:ℝ))]
  rw [← Complex.cderiv_eq_deriv region_open E_diff (by positivity : 0 < s/2)
    (fun w hw => (hW w hw).1)]
  calc
    _ ≤ (122*s^(1/6:ℝ))/(s/2) :=
      Complex.norm_cderiv_le (by positivity) fun w hw => (hW w (sphere_subset_closedBall hw)).2
    _ = _ := by
      change (122*s^(1/6:ℝ))/(s/2) = 244 * s^(-(5/6:ℝ))
      rw [show -(5/6:ℝ) = 1/6-1 by norm_num, Real.rpow_sub_one hp.ne']
      ring

private lemma deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
      ‖deriv E z‖ ≤ C + 244*‖1-z‖^(-(5/6:ℝ)) := by
  obtain ⟨δ, hδ, _, hnear⟩ := near_bound
  let K := closedBall (0:ℂ) 1 \ ball 1 (δ/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hKR : K ⊆ region := by
    intro z hz
    have hn : z ≠ 1 := fun e => hz.2 (e ▸ mem_ball_self (by positivity))
    exact disk_region (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1) hn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((E_diff.deriv region_open).continuousOn.mono hKR)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z hz hne
  by_cases hs : ‖1-z‖ < δ/2
  · exact (near_deriv hnear hz hne hs).trans (le_add_of_nonneg_left (le_max_right _ _))
  · have hm : z ∈ K := by
      refine ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hz,?_⟩
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev z 1] using hs
    exact (hC z hm).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))

private lemma normBall_region {r : ℝ} (hr : r ≤ 1) : ball (0:ℂ) r ⊆ region := by
  intro z hz
  have hn : ‖z‖ < 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hz :
    ‖z‖ < r).trans_le hr
  exact disk_region hn.le (fun e => by simp [e] at hn)

private lemma powerSeries_germ {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ContinuousAt f 0)
    (hs : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1/8 → HasSum (fun n => a n * z^n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let r : ℝ≥0 := 1/16
  have hsum := hs (1/16) (by norm_num [norm_div]) (by norm_num [norm_div])
  have hr : (r:ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto
    have h := hsum.summable.tendsto_atTop_zero.norm
    simpa [p, r, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_div] using h
  have hr0 : 0 < (r:ℝ≥0∞) := by
    rw [ENNReal.coe_pos]
    norm_num [r]
  have hp := p.hasFPowerSeriesOnBall (hr0.trans_le hr)
  have he : p.sum =ᶠ[𝓝[≠] (0:ℂ)] f := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ)
      (show 0 < (r:ℝ) by norm_num [r])), self_mem_nhdsWithin] with z hz hne
    have hn : z ≠ 0 := hne
    have hb : ‖z‖ < (r:ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hh := hs z (norm_pos_iff.mpr hn)
      (hb.trans (by norm_num [r] : (r:ℝ) < 1/8))
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact hh.tsum_eq
  have hzero : p.sum 0 = f 0 := tendsto_nhds_unique
    (hp.hasFPowerSeriesAt.continuousAt.continuousWithinAt.tendsto.congr' he)
    hf.continuousWithinAt.tendsto
  refine hp.hasFPowerSeriesAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < (r:ℝ) by norm_num [r])] with z hz
  by_cases h : z = 0
  · simpa only [h] using hzero
  · have hb : ‖z‖ < (r:ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hh := hs z (norm_pos_iff.mpr h) (hb.trans (by norm_num [r] : (r:ℝ) < 1/8))
    simpa only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul] using hh.tsum_eq

private lemma E_iteratedDeriv (b : ℕ → ℂ)
    (hb : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1/8 →
      ∃ S : ℂ, HasSum (fun n => b n*z^n) S ∧
        Tendsto (fun k => ((q z k)⁻¹-1)/(z/2)^k) atTop (𝓝 S))
    (n : ℕ) :
    iteratedDeriv n E 0 = (n.factorial:ℂ) * (b n - (n:ℂ)⁻¹) := by
  have hc : ContinuousAt E 0 :=
    (E_diff.continuousOn.continuousAt (region_open.mem_nhds (disk_region (by simp) (by simp))))
  have hser : HasFPowerSeriesAt E (FormalMultilinearSeries.ofScalars ℂ
      (fun n => b n - (n:ℂ)⁻¹)) 0 := by
    apply powerSeries_germ hc
    intro z hz hz'
    have hr : ‖z‖ < 1 := hz'.trans (by norm_num)
    have hlim := quotient_tendsto (disk_region hr.le (fun e => by simp [e] at hr))
      (norm_pos_iff.mp hz)
    obtain ⟨S, hsum, hS⟩ := hb z hz hz'
    have he := tendsto_nhds_unique hS hlim
    subst S
    have hlog := Complex.hasSum_taylorSeries_neg_log hr
    have hh := hsum.sub hlog
    rw [sub_neg_eq_add] at hh
    have he : (fun k : ℕ => (b k - (k:ℂ)⁻¹)*z^k) =
        (fun k : ℕ => b k*z^k) - (fun k : ℕ => z^k/(k:ℂ)) := by
      funext k
      change (b k - (k:ℂ)⁻¹)*z^k = b k*z^k-z^k/(k:ℂ)
      rw [div_eq_mul_inv]
      ring
    rw [he]
    exact hh
  obtain ⟨r, hr⟩ := hser
  rw [iteratedDeriv_eq_iteratedFDeriv, hr.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [Fintype.card_perm, smul_eq_mul, mul_sub]

/- The radial traces and their common integrable bound. -/

private def angle (x : ℝ) : ℝ := 2 * Real.pi * x

private def point (r x : ℝ) : ℂ := circleMap 0 r (angle x)

private def arc : Set ℝ := Ioc (-(1/2:ℝ)) (1/2) \ {0}

private lemma arc_measurable : MeasurableSet arc := measurableSet_Ioc.diff (measurableSet_singleton 0)

private lemma norm_point (r x : ℝ) : ‖point r x‖ = |r| := norm_circleMap_zero _ _

private lemma point_mul (r x : ℝ) : point r x = (r:ℂ) * point 1 x := by
  simp [point, circleMap]

private lemma endpoint_dist (x : ℝ) (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖1-point 1 x‖ := by
  rw [norm_sub_rev, point, circleMap, ofReal_one, one_mul, zero_add, mul_comm _ I,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [angle, show 2*Real.pi*x/2 = Real.pi*x by ring, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hs : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have h := Real.mul_abs_le_abs_sin hs
  have he : 2 / Real.pi * |Real.pi*x| = 2*|x| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  rw [he] at h
  linarith

private lemma radial_dist (r x : ℝ) (hr : (1/2:ℝ) ≤ r) (hx : |x| ≤ 1/2) :
    |x| ≤ ‖1-point r x‖ := by
  let w := point 1 x
  have hw : w.re^2 + w.im^2 = 1 := by
    have h := Complex.sq_norm w
    have hn : ‖w‖ = 1 := by simp [w, norm_point]
    rw [hn, Complex.normSq_apply] at h
    nlinarith
  have hrel : ‖1-point r x‖^2 = (1-r)^2 + r*‖1-w‖^2 := by
    rw [point_mul, ← show w = point 1 x from rfl, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination (r^2-r)*hw
  have hb : 4*|x| ≤ ‖1-w‖ := endpoint_dist x hx
  have h1 : |x|^2 ≤ ‖1-w‖^2/2 := by
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 4*|x|) hb 2
    nlinarith [sq_nonneg |x|]
  have h2 : (1/2:ℝ)*‖1-w‖^2 ≤ r*‖1-w‖^2 :=
    mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by norm_num)
  nlinarith [sq_nonneg (1-r)]

private lemma arc_abs {x : ℝ} (hx : x ∈ arc) : |x| ≤ 1/2 :=
  abs_le.mpr ⟨hx.1.1.le, hx.1.2⟩

private lemma arc_ne {x : ℝ} (hx : x ∈ arc) : x ≠ 0 := hx.2

private lemma point_region {r x : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hx : x ∈ arc) :
    point r x ∈ region := by
  apply disk_region
  · rw [norm_point, abs_of_nonneg (by linarith : 0 ≤ r)]
    exact hr'
  · intro hn
    have hh := radial_dist r x hr (arc_abs hx)
    simp only [hn, sub_self, norm_zero] at hh
    exact (arc_ne hx) (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

private def trace (r : ℝ) : ℝ → ℂ :=
  arc.indicator (fun x => point r x * deriv E (point r x))

private lemma trace_measurable {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) :
    Measurable (trace r) := by
  classical
  have hc : Continuous (point r) := by
    unfold point angle
    exact (continuous_circleMap _ _).comp (by fun_prop)
  have he := (E_diff.deriv region_open).continuousOn
  have h : ContinuousOn (fun x => point r x * deriv E (point r x)) arc :=
    hc.continuousOn.mul (he.comp hc.continuousOn fun _ hx => point_region hr hr' hx)
  have hm := h.measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) arcᶜ) arc_measurable
  convert hm using 1
  funext x
  by_cases hx : x ∈ arc <;> simp [trace,hx]

private def majorant (C : ℝ) : ℝ → ℝ :=
  arc.indicator (fun x => C + 244*|x|^(-(5/6:ℝ)))

private lemma majorant_integrable (C : ℝ) : Integrable (majorant C) := by
  rw [majorant, integrable_indicator_iff arc_measurable]
  have hp : IntervalIntegrable (fun x : ℝ => |x|^(-(5/6:ℝ))) volume 0 (1/2:ℝ) := by
    apply (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(5/6:ℝ))).congr_uIoo
    intro x hx
    rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    simp only [abs_of_pos hx.1]
  have hh := (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hp
  have hn : IntervalIntegrable (fun x : ℝ => |x|^(-(5/6:ℝ))) volume (-(1/2)) 0 := by
    simpa only [abs_neg, neg_zero] using hh.symm
  have hi := (intervalIntegrable_const (c := C)).add ((hn.trans hp).smul (244:ℝ))
  have hi' : IntegrableOn (fun x : ℝ => C + 244*|x|^(-(5/6:ℝ)))
      (Ioc (-(1/2:ℝ)) (1/2)) := by
    simpa only [intervalIntegrable_iff, uIoc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
  exact hi'.mono_set sdiff_subset

private lemma trace_bound {C : ℝ}
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖deriv E z‖ ≤ C + 244*‖1-z‖^(-(5/6:ℝ)))
    {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) (x : ℝ) :
    ‖trace r x‖ ≤ majorant C x := by
  by_cases hx : x ∈ arc
  · simp only [trace, majorant, indicator_of_mem hx, norm_mul]
    have hrn : ‖point r x‖ ≤ 1 := by rw [norm_point, abs_of_nonneg (by linarith)]; exact hr'
    have hdist := radial_dist r x hr (arc_abs hx)
    have hpositive : 0 < |x| := abs_pos.mpr (arc_ne hx)
    have hne : point r x ≠ 1 := by
      intro he
      simp only [he, sub_self, norm_zero] at hdist
      linarith
    calc
      _ ≤ ‖deriv E (point r x)‖ := mul_le_of_le_one_left (norm_nonneg _) hrn
      _ ≤ _ := (h _ hrn hne).trans (by
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (z := -(5/6:ℝ)) hpositive hdist (by norm_num))
          (by norm_num)) C)
  · simp [trace, majorant, hx]

private def kernel (n : ℕ) (x : ℝ) : ℂ := exp (↑(-2 * Real.pi * x * n) * I)

private lemma norm_kernel (n : ℕ) (x : ℝ) : ‖kernel n x‖ = 1 :=
  norm_exp_ofReal_mul_I _

private lemma kernel_continuous (n : ℕ) : Continuous (kernel n) := by
  unfold kernel
  fun_prop

private lemma fourier_trace (r : ℝ) (n : ℕ) :
    (𝓕 (trace r)) (n:ℝ) = ∫ x, kernel n x * trace r x := by
  simp only [Real.fourier_real_eq_integral_exp_smul, kernel, smul_eq_mul]

/- Cauchy's coefficient formula on the radial circles. -/

private lemma circle_average_interval (f : ℂ → ℂ) (r : ℝ) :
    (∫ x in -(1/2:ℝ)..1/2, f (point r x)) = Real.circleAverage f 0 r := by
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ : ℝ => f (circleMap 0 r θ))]
  unfold point angle
  rw [intervalIntegral.integral_comp_mul_left (fun θ : ℝ => f (circleMap 0 r θ))
    Real.two_pi_pos.ne']
  simp only [zero_add]
  rw [show 2*Real.pi * (-(1/2:ℝ)) = -Real.pi by ring,
    show 2*Real.pi * (1/2:ℝ) = Real.pi by ring,
    show 2*Real.pi + (-Real.pi) = Real.pi by ring]

private lemma kernel_times_pow (r x : ℝ) (n : ℕ) :
    kernel n x * (point r x)^n = (r:ℂ)^n := by
  rw [point, circleMap_zero, mul_pow, ← Complex.exp_nat_mul, kernel,
    mul_left_comm, ← Complex.exp_add]
  have he : (↑(-2 * Real.pi * x * n) : ℂ) * I + (n:ℂ) * ((angle x:ℂ) * I) = 0 := by
    unfold angle
    push_cast
    ring
  rw [he, Complex.exp_zero, mul_one]

private lemma radial_kernel {r : ℝ} (hr : 0 < r) (x : ℝ) (k : ℕ) :
    kernel (k+1) x * point r x = (r:ℂ)^(k+1) * ((point r x)^k)⁻¹ := by
  have hn : point r x ≠ 0 := by
    apply norm_pos_iff.mp
    rwa [norm_point, abs_of_pos hr]
  have he := kernel_times_pow r x (k+1)
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hn)).2
  rw [mul_assoc, mul_comm (point r x), ← pow_succ]
  exact he

private lemma arc_ae : arc =ᵐ[volume] Ioc (-(1/2:ℝ)) (1/2) := by
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  apply propext
  change x ∈ arc ↔ x ∈ Ioc (-(1/2:ℝ)) (1/2)
  simp [arc, hx]

private lemma trace_average {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (𝓕 (trace r)) ((k+1:ℕ):ℝ) =
      (r:ℂ)^(k+1) * Real.circleAverage (fun z => (z^k)⁻¹ * deriv E z) 0 r := by
  rw [fourier_trace]
  have he : (fun x => kernel (k+1) x * trace r x) =
      arc.indicator (fun x => (r:ℂ)^(k+1) * (((point r x)^k)⁻¹ * deriv E (point r x))) := by
    funext x
    by_cases hx : x ∈ arc
    · simp only [trace, indicator_of_mem hx, ← mul_assoc, radial_kernel hr x k]
    · simp [trace,hx]
  rw [he, integral_indicator arc_measurable, setIntegral_congr_set arc_ae,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    intervalIntegral.integral_const_mul,
    circle_average_interval (fun z : ℂ => (z^k)⁻¹ * deriv E z) r]

private lemma average_deriv {r : ℝ} (hr : 0 < r) (hr' : r < 1) (k : ℕ) :
    Real.circleAverage (fun z => (z^k)⁻¹ * deriv E z) 0 r =
      (k.factorial:ℂ)⁻¹ * iteratedDeriv (k+1) E 0 := by
  obtain ⟨rho, h₁, h₂⟩ := exists_between hr'
  have hd : DifferentiableOn ℂ (deriv E) (closedBall 0 r) :=
    (E_diff.deriv region_open).mono ((closedBall_subset_ball h₁).trans (normBall_region h₂.le))
  rw [Real.circleAverage_eq_circleIntegral hr.ne', iteratedDeriv_succ']
  have he : (fun z : ℂ => (z - 0)⁻¹ • ((z^k)⁻¹ * deriv E z)) =
      (fun z : ℂ => (1 / (z - 0)^(k+1)) • deriv E z) := by
    funext z
    simp [pow_succ, one_div, smul_eq_mul, mul_left_comm, mul_comm]
  rw [he, hd.circleIntegral_one_div_sub_center_pow_smul hr k]
  have hn : 2 * (Real.pi:ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  simp only [smul_eq_mul]
  field_simp [hn, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma trace_tendsto_fourier (n : ℕ) :
    Tendsto (fun r : ℝ => (𝓕 (trace r)) (n:ℝ)) (𝓝[<] 1) (𝓝 ((𝓕 (trace 1)) (n:ℝ))) := by
  obtain ⟨C, _, h⟩ := deriv_bound
  have hrad : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), (1/2:ℝ) ≤ r ∧ r < 1 := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (1/2:ℝ) < 1)),
      self_mem_nhdsWithin] with r hr hlt
    exact ⟨hr.le,hlt⟩
  simp_rw [fourier_trace]
  refine tendsto_integral_filter_of_dominated_convergence (majorant C) ?_ ?_
    (majorant_integrable C) ?_
  · filter_upwards [hrad] with r hr
    exact ((kernel_continuous n).measurable.mul (trace_measurable hr.1 hr.2.le)).aestronglyMeasurable
  · filter_upwards [hrad] with r hr
    exact ae_of_all _ fun x => by
      rw [norm_mul, norm_kernel, one_mul]
      exact trace_bound h hr.1 hr.2.le x
  · apply ae_of_all
    intro x
    by_cases hx : x ∈ arc
    · simp only [trace, indicator_of_mem hx]
      have hR : point 1 x ∈ region := point_region (by norm_num) le_rfl hx
      have hD := ((E_diff.deriv region_open).continuousOn.continuousAt (region_open.mem_nhds hR))
      have ht : Tendsto (fun r : ℝ => point r x) (𝓝[<] 1) (𝓝 (point 1 x)) := by
        have hcont : Continuous (fun r : ℝ => point r x) := by
          rw [show (fun r : ℝ => point r x) = (fun r : ℝ => (r:ℂ) * point 1 x) from
            funext (fun r => point_mul r x)]
          fun_prop
        exact hcont.continuousAt.continuousWithinAt
      exact (ht.mul (hD.tendsto.comp ht)).const_mul _
    · simp [trace,hx]

private lemma q_rec (z : ℂ) :
    q z = Nat.rec 0 (fun _ (w : ℂ) => (1+z*(w-1))^((1:ℂ)/2)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [q, Complex.sqrt, one_div, ih]

private theorem boundary : OMA.R_oeis_a351509_R1.H2 := by
  intro b hb
  have hb' : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1/8 →
      ∃ S : ℂ, HasSum (fun n => b n*z^n) S ∧
        Tendsto (fun k => ((q z k)⁻¹-1)/(z/2)^k) atTop (𝓝 S) := by
    intro z hz hz'
    simpa only [q_rec z] using hb z hz hz'
  refine ⟨trace 1, ?_, ?_⟩
  · obtain ⟨C, _, h⟩ := deriv_bound
    exact (majorant_integrable C).mono' (trace_measurable (by norm_num) le_rfl).aestronglyMeasurable
      (ae_of_all _ (trace_bound h (by norm_num) le_rfl))
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hrad : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 0 < r ∧ r < 1 := by
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (0:ℝ) < 1)),
        self_mem_nhdsWithin] with r hr hlt
      exact ⟨hr,hlt⟩
    have hc : (fun r : ℝ => (𝓕 (trace r)) ((k+1:ℕ):ℝ)) =ᶠ[𝓝[<] (1:ℝ)]
        (fun r : ℝ => (r:ℂ)^(k+1) * (((k+1:ℕ):ℂ)*b (k+1)-1)) := by
      filter_upwards [hrad] with r hr
      rw [trace_average hr.1 k, average_deriv hr.1 hr.2 k, E_iteratedDeriv b hb' (k+1)]
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk : ((k+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hfac, hk]
    have ht : Tendsto (fun r : ℝ => (r:ℂ)^(k+1) * (((k+1:ℕ):ℂ)*b (k+1)-1))
        (𝓝[<] 1) (𝓝 (((k+1:ℕ):ℂ)*b (k+1)-1)) := by
      have hcont : Continuous (fun r : ℝ => (r:ℂ)^(k+1) * (((k+1:ℕ):ℂ)*b (k+1)-1)) := by
        fun_prop
      have hlim := hcont.continuousAt (x := (1:ℝ))
      simpa using hlim.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    exact tendsto_nhds_unique (trace_tendsto_fourier (k+1)) (ht.congr' hc.symm)

end A351509

theorem OMA.solution : OMA.R_oeis_a351509_R1.H2 := A351509.boundary
