import OMAStatements.S_mo_37446

open OMA.S_mo_37446
open MeasureTheory Filter
open scoped ENNReal
namespace MO37446

/-- Integral Cauchy–Schwarz against the constant function, by integrating
the square of the centered function multiplied by the interval length. -/
private theorem integral_square {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  let I := ∫ t in a..b, g t
  have h (t : ℝ) : 0 ≤ (b - a) ^ 2 * g t ^ 2 - (2 * (b - a) * I) * g t + I ^ 2 := by
    nlinarith only [sq_nonneg ((b - a) * g t - I)]
  have hp := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le h
  have h1 : Continuous (fun t => (b - a) ^ 2 * g t ^ 2) := continuous_const.mul (hg.pow _)
  have h2 : Continuous (fun t => (2 * (b - a) * I) * g t) := continuous_const.mul hg
  have h12 : Continuous (fun t => (b - a) ^ 2 * g t ^ 2 - (2 * (b - a) * I) * g t) := h1.sub h2
  rw [intervalIntegral.integral_add (h12.intervalIntegrable a b)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  unfold I at hp
  nlinarith only [hp]

private theorem endpoint_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (ha : f a = 0) (hb : f b = 0) :
    4 * (∫ t in a..b, ‖f t‖ ^ 2) ≤
      (b - a) ^ 2 * ∫ t in a..b, ‖deriv f t‖ ^ 2 := by
  have hd := hf.continuous_deriv_one
  have hder (u v : ℝ) : (∫ t in u..v, deriv f t) = f v - f u :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable one_ne_zero x)
      (hd.intervalIntegrable _ _)
  have hp (x : ℝ) (hx : x ∈ Set.Icc a b) :
      4 * ‖f x‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖deriv f t‖ ^ 2 := by
    have hl := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := deriv f) hx.1
    have hr := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := deriv f) hx.2
    rw [hder, ha, sub_zero] at hl
    rw [hder, hb, zero_sub, norm_neg] at hr
    have h := add_le_add hl hr
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hd.norm.intervalIntegrable _ _) (hd.norm.intervalIntegrable _ _), ← two_mul] at h
    have hsq := sq_le_sq' (by linarith [norm_nonneg (f x)]) h
    nlinarith only [hsq, integral_square hab hd.norm]
  have hc : Continuous (fun t => 4 * ‖f t‖ ^ 2) := continuous_const.mul (hf.continuous.norm.pow 2)
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hh
  nlinarith only [hh]

private theorem block_bound {γ : ℕ → ℝ} (hγ : StrictMono γ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hz : ∀ n, f (γ n) = 0)
    {i j : ℕ} (hij : i ≤ j) {L : ℝ}
    (hL : ∀ n, i ≤ n → n < j → γ (n + 1) - γ n ≤ L) :
    4 * (∫ t in γ i..γ j, ‖f t‖ ^ 2) ≤
      L ^ 2 * ∫ t in γ i..γ j, ‖deriv f t‖ ^ 2 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hd := hf.continuous_deriv_one
    have ht := hγ (Nat.lt_succ_self j)
    have hp := endpoint_bound ht hf (hz j) (hz (j + 1))
    have hgap := hL j hij (Nat.lt_succ_self j)
    have he : 0 ≤ ∫ t in γ j..γ (j + 1), ‖deriv f t‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall ht.le fun t => sq_nonneg _
    have hl := sq_le_sq₀ (sub_nonneg.mpr ht.le) ((sub_nonneg.mpr ht.le).trans hgap)
    have he' := hp.trans (mul_le_mul_of_nonneg_right (hl.mpr hgap) he)
    have hi := ih (fun n h hn => hL n h (Nat.lt_succ_of_lt hn))
    have hs := add_le_add hi he'
    have hf2 : Continuous (fun t => ‖f t‖ ^ 2) := hf.continuous.norm.pow 2
    have hd2 : Continuous (fun t => ‖deriv f t‖ ^ 2) := hd.norm.pow 2
    rw [← mul_add, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (hf2.intervalIntegrable _ _)
      (hf2.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hd2.intervalIntegrable _ _) (hd2.intervalIntegrable _ _)] at hs
    exact hs

private theorem mass_eq (f : ℝ → ℂ) (k : ℕ) (a b : ℝ) :
    mass f k a b = ∫ t in a..b, ‖f t ^ k‖ ^ 2 := by
  unfold mass
  simp only [norm_pow, ← pow_mul, mul_comm k 2]

private theorem energy_eq {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (k : ℕ) (a b : ℝ) :
    energy f k a b = ∫ t in a..b, ‖deriv (fun x => f x ^ k) t‖ ^ 2 := by
  unfold energy
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [deriv_fun_pow (hf.differentiable one_ne_zero t), norm_mul, norm_mul,
    Complex.norm_natCast, norm_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) 2]

private theorem finite_gap {γ : ℕ → ℝ} (hγ : StrictMono γ) (hpos : ∀ i, 1 < γ i)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hz : ∀ n, f (γ n) = 0)
    {k : ℕ} (hk : 0 < k) {i j : ℕ} (hij : i < j) :
    ∃ n, i ≤ n ∧ n < j ∧ blockBound γ f k i j ≤ spacing γ n := by
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Ico i j)
    (fun r => γ (r + 1) - γ r) (Finset.nonempty_Ico.mpr hij)
  obtain ⟨hin, hnj⟩ := Finset.mem_Ico.mp hn
  let L := γ (n + 1) - γ n
  have hL : 0 < L := sub_pos.mpr (hγ (Nat.lt_succ_self n))
  have hi := Real.log_pos (hpos i)
  have hz' (m : ℕ) : f (γ m) ^ k = 0 := by rw [hz m, zero_pow hk.ne']
  have hbound : 4 * mass f k (γ i) (γ j) ≤ L ^ 2 * energy f k (γ i) (γ j) := by
    rw [mass_eq, energy_eq hf]
    exact block_bound hγ (hf.pow k) hz' hij.le fun r h hr =>
      hmax r (Finset.mem_Ico.mpr ⟨h, hr⟩)
  have he : 0 ≤ energy f k (γ i) (γ j) := by
    rw [energy_eq hf]
    exact intervalIntegral.integral_nonneg_of_forall (hγ hij).le fun _ => sq_nonneg _
  have hr : Real.sqrt (4 * mass f k (γ i) (γ j) / energy f k (γ i) (γ j)) ≤ L := by
    rcases he.eq_or_lt with he | he
    · simpa [← he] using hL.le
    · exact Real.sqrt_le_iff.mpr ⟨hL.le, (div_le_iff₀ he).mpr hbound⟩
  refine ⟨n, hin, hnj, ?_⟩
  have hm := Real.log_le_log (lt_trans zero_lt_one (hpos i)) (hγ.monotone hin)
  exact div_le_div_of_nonneg_right (mul_le_mul hr hm hi.le hL.le)
    (mul_nonneg zero_le_two Real.pi_pos.le)

private theorem order_le {γ : ℕ → ℝ} (hγ : StrictMono γ) (hpos : ∀ i, 1 < γ i)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hz : ∀ n, f (γ n) = 0) {k : ℕ} (hk : 0 < k) :
    orderBound γ f k ≤ gapLimsup γ := by
  rw [orderBound, gapLimsup, limsup_eq_iInf_iSup_of_nat, limsup_eq_iInf_iSup_of_nat]
  refine iInf_mono fun m => iSup_le fun i => iSup_le fun hi =>
    iSup_le fun j => iSup_le fun hj => ?_
  obtain ⟨n, hn, _, h⟩ := finite_gap hγ hpos hf hz hk hj
  exact le_iSup_of_le n (le_iSup_of_le (hi.trans hn) (ENNReal.ofReal_le_ofReal h))

private theorem often {γ : ℕ → ℝ} (hγ : StrictMono γ) (hpos : ∀ i, 1 < γ i)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hz : ∀ n, f (γ n) = 0)
    {k : ℕ} (hk : 0 < k) {c : ℝ}
    (he : ∀ m : ℕ, ∃ i j : ℕ, m ≤ i ∧ i < j ∧ c < blockBound γ f k i j) :
    (∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ c < spacing γ n) ∧
      ENNReal.ofReal c ≤ gapLimsup γ := by
  have h (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ c < spacing γ n := by
    obtain ⟨i, j, hi, hj, h⟩ := he m
    obtain ⟨n, hn, _, hb⟩ := finite_gap hγ hpos hf hz hk hj
    exact ⟨n, hi.trans hn, h.trans_le hb⟩
  refine ⟨h, ?_⟩
  rw [gapLimsup, limsup_eq_iInf_iSup_of_nat]
  apply le_iInf
  intro m
  obtain ⟨n, hn, hh⟩ := h m
  exact le_iSup_of_le n (le_iSup_of_le hn (ENNReal.ofReal_le_ofReal hh.le))

private theorem line_smooth {Z : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z {1}ᶜ) :
    ContDiff ℝ 1 (fun t : ℝ => Z (1 / 2 + (t : ℂ) * Complex.I)) := by
  let line : ℝ → ℂ := fun t => 1 / 2 + (t : ℂ) * Complex.I
  have hl : ContDiff ℝ 1 line :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro t
  have hs : line t ∈ ({1} : Set ℂ)ᶜ := by
    change line t ≠ 1
    intro he
    have h := congrArg Complex.re he
    norm_num [line] at h
  have ho : IsOpen ({1} : Set ℂ)ᶜ := isClosed_singleton.isOpen_compl
  have hc : ContDiffAt ℂ 1 Z (line t) :=
    (hZ.contDiffOn ho).contDiffAt (ho.mem_nhds hs)
  exact (hc.restrict_scalars ℝ).comp t hl.contDiffAt

private theorem bound_rewrite {γ : ℕ → ℝ} (hpos : ∀ i, 1 < γ i)
    (f : ℝ → ℂ) (k i j : ℕ) {w : ℝ} (hw : 0 < w) :
    Real.sqrt (4 * (w * (Real.log (γ i) ^ 2 * mass f k (γ i) (γ j))) /
      (w * energy f k (γ i) (γ j))) / (2 * Real.pi) = blockBound γ f k i j := by
  let M := mass f k (γ i) (γ j)
  let E := energy f k (γ i) (γ j)
  let l := Real.log (γ i)
  have hl : 0 ≤ l := (Real.log_pos (hpos i)).le
  have he : 4 * (w * (l ^ 2 * M)) / (w * E) = l ^ 2 * (4 * M / E) := by
    rw [show 4 * (w * (l ^ 2 * M)) = w * (l ^ 2 * (4 * M)) by ring,
      mul_div_mul_left _ _ hw.ne', mul_div_assoc]
  change Real.sqrt (4 * (w * (l ^ 2 * M)) / (w * E)) / (2 * Real.pi) =
    Real.sqrt (4 * M / E) * l / (2 * Real.pi)
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl, mul_comm l]

private theorem limit_bound {γ : ℕ → ℝ} (hpos : ∀ i, 1 < γ i)
    {f : ℝ → ℂ} {k : ℕ} {a b : ℝ} (hb : 0 < b) (h : momentLimits γ f k a b) :
    ENNReal.ofReal (Real.sqrt (4 * a / b) / (2 * Real.pi)) ≤ orderBound γ f k := by
  obtain ⟨i, j, w, hi, hij, hM, hE⟩ := h
  have ht := ((((tendsto_const_nhds (x := (4 : ℝ))).mul hM).div hE hb.ne').sqrt).div_const
    (2 * Real.pi)
  have hB : Tendsto (fun n => blockBound γ f k (i n) (j n)) atTop
      (nhds (Real.sqrt (4 * a / b) / (2 * Real.pi))) := by
    apply ht.congr'
    exact Filter.Eventually.of_forall fun n => bound_rewrite hpos f k (i n) (j n) (hij n).2
  rw [orderBound, limsup_eq_iInf_iSup_of_nat]
  apply le_iInf
  intro m
  apply le_of_tendsto (ENNReal.tendsto_ofReal hB)
  filter_upwards [hi.eventually (eventually_ge_atTop m)] with n hn
  exact le_iSup_of_le (i n) (le_iSup_of_le hn (le_iSup_of_le (j n)
    (le_iSup_of_le (hij n).1 le_rfl)))

end MO37446

open MO37446

theorem OMA.solution : type_of% @OMA.S_mo_37446.main := by
  refine ⟨line_smooth differentiableOn_riemannZeta, ?_⟩
  rintro γ ⟨hγ, hpos, _, hz, _⟩ f hf hnorm
  have hz' (n : ℕ) : f (γ n) = 0 := by
    apply norm_eq_zero.mp
    rw [hnorm, hz, norm_zero]
  constructor
  · intro k hk
    refine ⟨fun i j hij => finite_gap hγ hpos hf hz' hk hij,
      fun c he => often hγ hpos hf hz' hk he, fun a b hb h => limit_bound hpos hb h,
      order_le hγ hpos hf hz' hk⟩
  · exact iSup_le fun k => order_le hγ hpos hf hz' (Nat.succ_pos k)
