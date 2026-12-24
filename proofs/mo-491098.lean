import OMAStatements.S_mo_491098
import Mathlib

/-!
# A disproof of flat-norm stability for curve shortening flow

Question: MathOverflow 491098, "Does curve shortening flow turn closeness in flat norm
to closeness in C^infty?" (https://mathoverflow.net/questions/491098).

Counterexample. `F 0` is a blob in the lower part of an annulus about the origin. `G 0` is
almost the same blob, slit along the downward vertical ray and reconnected by a thin arch
through the top of the annulus. The flat distance tends to zero, but a shrinking round disc
about the origin separates the two extinction points.

Attribution of known ideas used below (all proofs are written out here):
* long time existence and shrinking to a round point: Gage-Hamilton, Grayson; the
  distance-comparison route is due to Huisken, and the sharp chord-arc comparison function
  `2 arctan (a sin (l/2)) / a` to Andrews-Bryan ("Curvature bound for curve shortening
  flow via distance comparison and a direct proof of Grayson's theorem");
* avoidance of shrinking circles: the standard maximum principle.
-/

open Set Filter Topology
open scoped ContDiff

namespace CSF

/-! ## Sequence space estimates -/

/-- polynomial weight -/
noncomputable def q (s : ℝ) (n : ℤ) : ℝ := (1 + |(n:ℝ)|) ^ (-s)

lemma base_pos (n : ℤ) : 0 < 1 + |(n:ℝ)| := by positivity
lemma q_pos (s : ℝ) (n : ℤ) : 0 < q s n := Real.rpow_pos_of_pos (base_pos n) _
lemma q_le_one {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : q s n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (n:ℝ)]) (by linarith)
lemma q_anti {s t : ℝ} (h : s ≤ t) (n : ℤ) : q t n ≤ q s n :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (n:ℝ)]) (by linarith)
lemma q_neg (s : ℝ) (n : ℤ) : q s (-n) = q s n := by simp [q]
lemma q_add (s t : ℝ) (n : ℤ) : q (s+t) n = q s n * q t n := by
  unfold q; rw [← Real.rpow_add (base_pos n)]; ring_nf
lemma q_one (n : ℤ) : q 1 n = (1 + |(n:ℝ)|)⁻¹ := by unfold q; rw [Real.rpow_neg_one]
lemma q_neg_one (n : ℤ) : q (-1) n = 1 + |(n:ℝ)| := by unfold q; simp
lemma q_zero (n : ℤ) : q 0 n = 1 := by unfold q; simp

lemma summable_q {s : ℝ} (hs : 1 < s) : Summable (q s) := by
  have h : Summable fun n : ℤ => |(n:ℝ)| ^ (-s) := Real.summable_abs_int_rpow hs
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => |(n:ℝ)| ^ (-s)) h ?_
  have : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0:ℤ)).compl_mem_cofinite
  filter_upwards [this] with n hn
  rw [Real.norm_of_nonneg (q_pos s n).le]
  have : 0 < |(n:ℝ)| := by positivity
  exact Real.rpow_le_rpow_of_nonpos this (by linarith) (by linarith)

lemma q_shift (t : ℝ) (n : ℤ) (ht : 1 < t) : Summable fun m : ℤ => q t (n - m) :=
  (Equiv.subLeft n).summable_iff.2 (summable_q ht)
lemma tsum_shift (n : ℤ) (f : ℤ → ℝ) : ∑' m : ℤ, f (n - m) = ∑' m, f m :=
  (Equiv.subLeft n).tsum_eq f

lemma half_le (n m : ℤ) : (1 + |(n:ℝ)|)/2 ≤ 1 + |(m:ℝ)| ∨ (1 + |(n:ℝ)|)/2 ≤ 1 + |((n-m:ℤ):ℝ)| := by
  by_contra h
  push Not at h
  have : |(n:ℝ)| ≤ |(m:ℝ)| + |((n-m:ℤ):ℝ)| := by
    have := abs_add_le (m:ℝ) ((n-m:ℤ):ℝ)
    push_cast at this ⊢
    simpa using this
  linarith [h.1, h.2]

lemma q_half {s : ℝ} (hs : 0 ≤ s) {n m : ℤ} (h : (1 + |(n:ℝ)|)/2 ≤ 1 + |(m:ℝ)|) :
    q s m ≤ 2^s * q s n := by
  have h1 := Real.rpow_le_rpow_of_nonpos (by have := base_pos n; linarith) h (by linarith : -s ≤ 0)
  refine h1.trans (le_of_eq ?_)
  rw [Real.div_rpow (base_pos n).le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  unfold q; field_simp

lemma q_mul_le {s : ℝ} (hs : 0 ≤ s) (n m : ℤ) :
    q s m * q s (n-m) ≤ 2^s * q s n * (q s m + q s (n-m)) := by
  have a := q_pos s m
  have b := q_pos s (n-m)
  have c := q_pos s n
  have d : (0:ℝ) < 2^s := by positivity
  rcases half_le n m with h | h
  · have := q_half hs h
    nlinarith [mul_le_mul_of_nonneg_right this b.le, mul_pos (mul_pos d c) a]
  · have := q_half hs h
    nlinarith [mul_le_mul_of_nonneg_left this a.le, mul_pos (mul_pos d c) b]

noncomputable def conv (a b : ℤ → ℝ) (n : ℤ) : ℝ := ∑' m, a m * b (n - m)

noncomputable def Cq (s : ℝ) : ℝ := 2^s * (2 * ∑' n, q s n)

lemma Cq_nonneg (s : ℝ) : 0 ≤ Cq s := by
  have h : 0 ≤ ∑' n, q s n := tsum_nonneg (fun n => (q_pos s n).le)
  unfold Cq; positivity

lemma conv_term {s A B : ℝ} {a b : ℤ → ℝ}
    (ha : ∀ n, |a n| ≤ A * q s n) (hb : ∀ n, |b n| ≤ B * q s n) (n m : ℤ) :
    |a m * b (n-m)| ≤ A * B * (q s m * q s (n-m)) := by
  rw [abs_mul]
  calc _ ≤ (A * q s m) * (B * q s (n-m)) :=
        mul_le_mul (ha m) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha m))
    _ = _ := by ring

lemma nonneg_of_bd {s A : ℝ} {a : ℤ → ℝ} (ha : ∀ n, |a n| ≤ A * q s n) : 0 ≤ A := by
  have := (abs_nonneg _).trans (ha 0)
  exact nonneg_of_mul_nonneg_left this (q_pos s 0)

lemma summable_qq {s : ℝ} (hs : 1 < s) (n : ℤ) : Summable fun m => q s m * q s (n-m) :=
  Summable.of_nonneg_of_le (fun m => mul_nonneg (q_pos _ _).le (q_pos _ _).le)
    (fun m => mul_le_of_le_one_right (q_pos _ _).le (q_le_one (by linarith) _)) (summable_q hs)

lemma conv_summable {s A B : ℝ} (hs : 1 < s) {a b : ℤ → ℝ}
    (ha : ∀ n, |a n| ≤ A * q s n) (hb : ∀ n, |b n| ≤ B * q s n) (n : ℤ) :
    Summable fun m => a m * b (n-m) :=
  Summable.of_norm_bounded ((summable_qq hs n).mul_left (A*B)) (fun m => conv_term ha hb n m)

lemma conv_bd {s A B : ℝ} (hs : 1 < s) {a b : ℤ → ℝ}
    (ha : ∀ n, |a n| ≤ A * q s n) (hb : ∀ n, |b n| ≤ B * q s n) (n : ℤ) :
    |conv a b n| ≤ Cq s * A * B * q s n := by
  have hA := nonneg_of_bd ha
  have hB := nonneg_of_bd hb
  have h1 : |conv a b n| ≤ ∑' m, A * B * (q s m * q s (n-m)) :=
    tsum_of_norm_bounded (f := fun m => a m * b (n-m))
      ((summable_qq hs n).mul_left (A*B)).hasSum (fun m => conv_term ha hb n m)
  have h2 : ∑' m, (q s m * q s (n-m)) ≤ ∑' m, 2^s * q s n * (q s m + q s (n-m)) :=
    (summable_qq hs n).tsum_le_tsum (fun m => q_mul_le (by linarith) n m)
      (((summable_q hs).add (q_shift s n hs)).mul_left _)
  rw [tsum_mul_left, (summable_q hs).tsum_add (q_shift s n hs), tsum_shift n (q s)] at h2
  rw [tsum_mul_left] at h1
  calc _ ≤ _ := h1
    _ ≤ A * B * _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA hB)
    _ = _ := by unfold Cq; ring

/-- division by the frequency -/
noncomputable def dd (b : ℤ → ℝ) (n : ℤ) : ℝ := b n / n

lemma dd_le (b : ℤ → ℝ) (n : ℤ) : |dd b n| ≤ |b n| := by
  unfold dd; rw [abs_div]
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · refine div_le_self (abs_nonneg _) ?_
    exact_mod_cast Int.one_le_abs h

lemma dd_le' (b : ℤ → ℝ) (n : ℤ) : |dd b n| ≤ 2 * |b n| * q 1 n := by
  unfold dd; rw [abs_div]
  rcases eq_or_ne n 0 with rfl | h
  · simp [q]
  · have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [q_one, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [abs_nonneg (b n)]

noncomputable def NN (a : ℤ → ℝ) : ℤ → ℝ := conv a (dd (conv a a))

lemma dd_bd {s A : ℝ} {b : ℤ → ℝ} (hb : ∀ n, |b n| ≤ A * q s n) (n : ℤ) : |dd b n| ≤ A * q s n :=
  (dd_le b n).trans (hb n)

lemma NN_bd {s A : ℝ} (hs : 1 < s) {a : ℤ → ℝ} (ha : ∀ n, |a n| ≤ A * q s n) (n : ℤ) :
    |NN a n| ≤ Cq s ^2 * A^3 * q s n := by
  refine (conv_bd hs ha (dd_bd (conv_bd hs ha ha)) n).trans (le_of_eq (by ring))

lemma conv_sub_bd {s A B D E : ℝ} (hs : 1 < s) {a b a' b' : ℤ → ℝ}
    (ha' : ∀ n, |a' n| ≤ A * q s n) (hb : ∀ n, |b n| ≤ B * q s n) (hb' : ∀ n, |b' n| ≤ B * q s n)
    (hd : ∀ n, |a n - a' n| ≤ D * q s n) (he : ∀ n, |b n - b' n| ≤ E * q s n) (n : ℤ) :
    |conv a b n - conv a' b' n| ≤ Cq s * (D * B + A * E) * q s n := by
  have ha : ∀ n, |a n| ≤ (A + D) * q s n := fun n => by
    have := abs_add_le (a' n) (a n - a' n)
    simp only [add_sub_cancel] at this
    linarith [ha' n, hd n]
  have e : conv a b n - conv a' b' n = conv (fun n => a n - a' n) b n
      + conv a' (fun n => b n - b' n) n := by
    unfold conv
    rw [← (conv_summable hs ha hb n).tsum_sub (conv_summable hs ha' hb' n),
      ← (conv_summable hs hd hb n).tsum_add (conv_summable hs ha' he n)]
    exact tsum_congr fun m => by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 := conv_bd hs hd hb n
  have h2 := conv_bd hs ha' he n
  linarith

lemma NN_sub_bd {s A D : ℝ} (hs : 1 < s) {a a' : ℤ → ℝ}
    (ha : ∀ n, |a n| ≤ A * q s n) (ha' : ∀ n, |a' n| ≤ A * q s n)
    (hd : ∀ n, |a n - a' n| ≤ D * q s n) (n : ℤ) :
    |NN a n - NN a' n| ≤ 3 * Cq s ^2 * A^2 * D * q s n := by
  have h1 := conv_sub_bd hs ha' ha ha' hd hd
  have h2 : ∀ n, |dd (conv a a) n - dd (conv a' a') n| ≤ Cq s * (D * A + A * D) * q s n := by
    intro n
    have : dd (conv a a) n - dd (conv a' a') n = dd (fun n => conv a a n - conv a' a' n) n := by
      unfold dd; ring
    rw [this]; exact dd_bd h1 n
  refine (conv_sub_bd hs ha' (dd_bd (conv_bd hs ha ha)) (dd_bd (conv_bd hs ha' ha')) hd h2 n).trans
    (le_of_eq (by ring))

lemma conv_even {a b : ℤ → ℝ} (ha : ∀ n, a (-n) = a n) {e : ℝ} (hb : ∀ n, b (-n) = e * b n) (n : ℤ) :
    conv a b (-n) = e * conv a b n := by
  unfold conv
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [Equiv.neg_apply]
  rw [ha, show -n - -m = -(n-m) by ring, hb]; ring

lemma NN_odd {a : ℤ → ℝ} (ha : ∀ n, a (-n) = a n) (n : ℤ) : NN a (-n) = - NN a n := by
  have h1 : ∀ n, conv a a (-n) = 1 * conv a a n := conv_even ha (by simpa using ha)
  have := conv_even ha (b := dd (conv a a)) (e := -1) (fun n => by
    unfold dd; rw [h1]; push_cast; rw [div_neg]; ring) n
  unfold NN; rw [this]; ring

/-! ## Scalar Duhamel operator -/

noncomputable def duh (n : ℤ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..t, Real.exp (-(n:ℝ)^2*(t-r)) * (n * f r)

lemma duh_eq (n : ℤ) (f : ℝ → ℝ) (t : ℝ) :
    duh n f t = Real.exp (-(n:ℝ)^2*t) * ∫ r in (0:ℝ)..t, Real.exp ((n:ℝ)^2*r) * (n * f r) := by
  unfold duh
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  beta_reduce
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]; ring_nf

lemma duh_hasDeriv (n : ℤ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (duh n f) (-(n:ℝ)^2 * duh n f t + n * f t) t := by
  have h1 : HasDerivAt (fun t => ∫ r in (0:ℝ)..t, Real.exp ((n:ℝ)^2*r) * (n * f r))
      (Real.exp ((n:ℝ)^2*t) * (n * f t)) t :=
    (by fun_prop : Continuous fun r => Real.exp ((n:ℝ)^2*r) * (n * f r)).integral_hasStrictDerivAt
      0 t |>.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(n:ℝ)^2*t)) (Real.exp (-(n:ℝ)^2*t) * (-(n:ℝ)^2)) t := by
    have := ((hasDerivAt_id t).const_mul (-(n:ℝ)^2)).exp
    simpa using this
  have h3 := h2.mul h1
  rw [show duh n f = _ from funext (duh_eq n f)]
  refine h3.congr_deriv ?_
  have : Real.exp (-(n:ℝ)^2*t) * Real.exp ((n:ℝ)^2*t) = 1 := by
    rw [← Real.exp_add]; simp
  beta_reduce
  linear_combination (n * f t) * this

lemma duh_cont (n : ℤ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (duh n f) :=
  continuous_iff_continuousAt.2 fun t => (duh_hasDeriv n hf t).continuousAt


noncomputable def duhS (n : ℤ) (f : ℝ → ℝ) (S t : ℝ) : ℝ :=
  ∫ r in S..t, Real.exp (-(n:ℝ)^2*(t-r)) * (n * f r)

lemma duhS_int (n : ℤ) {f : ℝ → ℝ} (hf : Continuous f) (t a b : ℝ) :
    IntervalIntegrable (fun r => Real.exp (-(n:ℝ)^2*(t-r)) * (n * f r)) MeasureTheory.volume a b :=
  (by fun_prop : Continuous fun r => Real.exp (-(n:ℝ)^2*(t-r)) * (n * f r)).intervalIntegrable a b

lemma duh_split (n : ℤ) {f : ℝ → ℝ} (hf : Continuous f) (S t : ℝ) :
    duh n f t = Real.exp (-(n:ℝ)^2*(t-S)) * duh n f S + duhS n f S t := by
  unfold duh duhS
  rw [← intervalIntegral.integral_add_adjacent_intervals (duhS_int n hf t 0 S) (duhS_int n hf t S t)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  beta_reduce
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]; ring_nf

lemma duhS_sub (n : ℤ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (S t : ℝ) :
    duhS n f S t - duhS n g S t = duhS n (fun r => f r - g r) S t := by
  have h := intervalIntegral.integral_sub (duhS_int n hf t S t) (duhS_int n hg t S t)
  unfold duhS
  rw [← h]
  congr 1; funext r; ring

lemma duhS_zero (n : ℤ) (f : ℝ → ℝ) (t : ℝ) : duhS n f 0 t = duh n f t := rfl

lemma duhS_bd (n : ℤ) {f : ℝ → ℝ} (hf : Continuous f) {S t M : ℝ} (hSt : S ≤ t)
    (hM : ∀ r ∈ Icc S t, |f r| ≤ M) :
    |(n:ℝ)| * |duhS n f S t| ≤ M ∧ |duhS n f S t| ≤ |(n:ℝ)| * (t - S) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM S ⟨le_rfl, hSt⟩)
  constructor
  · have hd : ∀ r, HasDerivAt (fun r => M * Real.exp (-(n:ℝ)^2*(t-r)))
        (M * (Real.exp (-(n:ℝ)^2*(t-r)) * (n:ℝ)^2)) r := by
      intro r
      have : HasDerivAt (fun r => -(n:ℝ)^2*(t-r)) ((n:ℝ)^2) r := by
        have := ((hasDerivAt_id r).const_sub t).const_mul (-(n:ℝ)^2)
        simpa using this
      exact (this.exp).const_mul M
    have hc : IntervalIntegrable (fun r => M * (Real.exp (-(n:ℝ)^2*(t-r)) * (n:ℝ)^2))
      MeasureTheory.volume S t := (by fun_prop : Continuous fun r =>
        M * (Real.exp (-(n:ℝ)^2*(t-r)) * (n:ℝ)^2)).intervalIntegrable _ _
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := S) (b := t) (fun r _ => hd r) hc
    have : |∫ r in S..t, |(n:ℝ)| * (Real.exp (-(n:ℝ)^2*(t-r)) * (n * f r))| ≤
        ∫ r in S..t, M * (Real.exp (-(n:ℝ)^2*(t-r)) * (n:ℝ)^2) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hSt ?_ hc
      refine MeasureTheory.ae_of_all _ fun r hr => ?_
      have := hM r ⟨hr.1.le, hr.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
      have h2 : |(n:ℝ)| * |(n:ℝ)| = (n:ℝ)^2 := by rw [← sq, sq_abs]
      calc _ = (Real.exp (-(n:ℝ)^2*(t-r)) * (n:ℝ)^2) * |f r| := by rw [← h2]; ring
        _ ≤ (Real.exp (-(n:ℝ)^2*(t-r)) * (n:ℝ)^2) * M := by gcongr
        _ = _ := by ring
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_abs, hi] at this
    refine this.trans ?_
    have := Real.exp_pos (-(n:ℝ)^2*(t-S))
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    nlinarith
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := S) (b := t)
      (C := |(n:ℝ)| * M) (f := fun r => Real.exp (-(n:ℝ)^2*(t-r)) * (n * f r)) (fun r hr => by
        rw [uIoc_of_le hSt] at hr
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := hM r ⟨hr.1.le, hr.2⟩
        have h2 : Real.exp (-(n:ℝ)^2*(t-r)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hr.2, sq_nonneg (n:ℝ)])
        calc _ ≤ 1 * (|(n:ℝ)| * M) := by gcongr
          _ = _ := one_mul _)
    rw [abs_of_nonneg (sub_nonneg.2 hSt)] at this
    exact this.trans (le_of_eq (by ring))

lemma duhS_bd_sqrt (n : ℤ) {f : ℝ → ℝ} (hf : Continuous f) {S t M h : ℝ} (hSt : S ≤ t)
    (hh : t - S ≤ h) (hM : ∀ r ∈ Icc S t, |f r| ≤ M) :
    |duhS n f S t| ≤ Real.sqrt h * M := by
  obtain ⟨h1, h2⟩ := duhS_bd n hf hSt hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM S ⟨le_rfl, hSt⟩)
  have h3 : |duhS n f S t|^2 ≤ h * M^2 := by
    calc |duhS n f S t|^2 = |duhS n f S t| * |duhS n f S t| := sq _
      _ ≤ (|(n:ℝ)| * (t - S) * M) * |duhS n f S t| := by gcongr
      _ = ((t-S) * M) * (|(n:ℝ)| * |duhS n f S t|) := by ring
      _ ≤ ((t-S) * M) * M := by
        refine mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hM0)
      _ ≤ (h * M) * M := by gcongr
      _ = _ := by ring
  have hh0 : 0 ≤ h := by linarith
  rw [← Real.sqrt_sq hM0, ← Real.sqrt_mul hh0]
  exact Real.le_sqrt_of_sq_le h3

lemma duhS_bd_q (n : ℤ) {f : ℝ → ℝ} (hf : Continuous f) {S t M : ℝ} (hSt : S ≤ t)
    (hM : ∀ r ∈ Icc S t, |f r| ≤ M) : |duhS n f S t| ≤ 2 * M * q 1 n := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM S ⟨le_rfl, hSt⟩)
  rcases eq_or_ne n 0 with rfl | h
  · have : duhS 0 f S t = 0 := by simp [duhS]
    rw [this, abs_zero]; have := q_pos 1 0; positivity
  · have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 := (duhS_bd n hf hSt hM).1
    rw [q_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    nlinarith [abs_nonneg (duhS n f S t)]

/-! ## Solutions in Fourier space -/

structure Sol (a0 : ℤ → ℝ) (T : ℝ) (a : ℤ → ℝ → ℝ) : Prop where
  cont : ∀ n, Continuous (a n)
  even : ∀ n t, a (-n) t = a n t
  bd : ∃ C, ∀ n t, |a n t| ≤ C * q (3/2) n
  eq : ∀ n, ∀ t ∈ Icc 0 T, a n t = Real.exp (-(n:ℝ)^2*t) * a0 n + duh n (fun r => NN (a · r) n) t

lemma conv_cont {s A B : ℝ} (hs : 1 < s) {a b : ℤ → ℝ → ℝ} (ca : ∀ n, Continuous (a n))
    (cb : ∀ n, Continuous (b n)) (ha : ∀ n t, |a n t| ≤ A * q s n) (hb : ∀ n t, |b n t| ≤ B * q s n)
    (n : ℤ) : Continuous fun t => conv (a · t) (b · t) n := by
  unfold conv
  exact continuous_tsum (fun m => (ca m).mul (cb _)) ((summable_qq hs n).mul_left (A*B))
    (fun m t => conv_term (ha · t) (hb · t) n m)

lemma NN_cont {s A : ℝ} (hs : 1 < s) {a : ℤ → ℝ → ℝ} (ca : ∀ n, Continuous (a n))
    (ha : ∀ n t, |a n t| ≤ A * q s n) (n : ℤ) : Continuous fun t => NN (a · t) n := by
  unfold NN
  refine conv_cont hs ca (b := fun n t => dd (conv (a · t) (a · t)) n) ?_ ha
    (fun n t => dd_bd (conv_bd hs (ha · t) (ha · t)) n) n
  intro n; unfold dd
  exact (conv_cont hs ca ca ha ha n).div_const _

lemma Sol.contN {a0 T a} (h : Sol a0 T a) (n : ℤ) : Continuous fun t => NN (a · t) n := by
  obtain ⟨C, hC⟩ := h.bd
  exact NN_cont (by norm_num) h.cont hC n

lemma Sol.mono {a0 T a} (h : Sol a0 T a) {T'} (hT : T' ≤ T) : Sol a0 T' a :=
  ⟨h.cont, h.even, h.bd, fun n t ht => h.eq n t ⟨ht.1, ht.2.trans hT⟩⟩

lemma duh_congr (n : ℤ) {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ r ∈ Icc 0 t, f r = g r) :
    duh n f t = duh n g t := by
  unfold duh
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht] at hr
  beta_reduce; rw [h r hr]

noncomputable def clamp (T t : ℝ) : ℝ := max 0 (min t T)
lemma clamp_cont (T : ℝ) : Continuous (clamp T) := by unfold clamp; fun_prop
lemma clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
lemma clamp_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp T t = t := by
  unfold clamp; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma Sol.freeze {a0 T a} (h : Sol a0 T a) (hT : 0 ≤ T) {B : ℝ}
    (hB : ∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ B * q (3/2) n) :
    Sol a0 T (fun n t => a n (clamp T t)) ∧ ∀ n t, |a n (clamp T t)| ≤ B * q (3/2) n := by
  have hb : ∀ n t, |a n (clamp T t)| ≤ B * q (3/2) n := fun n t => hB n _ (clamp_mem hT t)
  refine ⟨⟨fun n => (h.cont n).comp (clamp_cont T), fun n t => h.even n _, ⟨B, hb⟩, ?_⟩, hb⟩
  intro n t ht
  simp only [clamp_eq ht]
  rw [h.eq n t ht]
  congr 1
  refine duh_congr n ht.1 fun r hr => ?_
  simp only [clamp_eq (⟨hr.1, hr.2.trans ht.2⟩ : r ∈ Icc 0 T)]

abbrev XX := BoundedContinuousFunction (ℤ × ℝ) ℝ

noncomputable def aV (V : XX) (n : ℤ) (t : ℝ) : ℝ := q (3/2) n * V (n,t)
lemma aV_cont (V : XX) (n : ℤ) : Continuous (aV V n) := by unfold aV; fun_prop
lemma aV_bd (V : XX) (n : ℤ) (t : ℝ) : |aV V n t| ≤ ‖V‖ * q (3/2) n := by
  unfold aV; rw [abs_mul, abs_of_pos (q_pos _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm (n,t)) (q_pos _ _).le
lemma aV_sub (V V' : XX) (n : ℤ) (t : ℝ) : |aV V n t - aV V' n t| ≤ dist V V' * q (3/2) n := by
  unfold aV; rw [← mul_sub, abs_mul, abs_of_pos (q_pos _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist (f := V) (g := V') (n,t))
    (q_pos _ _).le

noncomputable def ph (a0 : ℤ → ℝ) (V : XX) (n : ℤ) (t : ℝ) : ℝ :=
  Real.exp (-(n:ℝ)^2*t) * a0 n + duh n (fun r => NN (aV V · r) n) t

lemma aV_contN (V : XX) (n : ℤ) : Continuous fun t => NN (aV V · t) n :=
  NN_cont (by norm_num) (aV_cont V) (aV_bd V) n

lemma ph_split (a0 : ℤ → ℝ) (V : XX) (n : ℤ) (S t : ℝ) :
    ph a0 V n t = Real.exp (-(n:ℝ)^2*(t-S)) * ph a0 V n S + duhS n (fun r => NN (aV V · r) n) S t := by
  unfold ph
  rw [duh_split n (aV_contN V n) S t, mul_add, ← mul_assoc, ← Real.exp_add]
  ring_nf

lemma exp_le (n : ℤ) {t : ℝ} (ht : 0 ≤ t) : Real.exp (-(n:ℝ)^2*t) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (n:ℝ)])

lemma ph_step (a0 : ℤ → ℝ) (V : XX) (n : ℤ) {S t h R : ℝ} (hSt : S ≤ t) (hh : t - S ≤ h)
    (hR : ‖V‖ ≤ R) :
    |ph a0 V n t| ≤ |ph a0 V n S| + Real.sqrt h * (Cq (3/2)^2 * R^3 * q (3/2) n) := by
  rw [ph_split a0 V n S t]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le n (by linarith))
  · refine duhS_bd_sqrt n (aV_contN V n) hSt hh fun r _ => ?_
    refine NN_bd (by norm_num) (fun n => (aV_bd V n r).trans ?_) n
    exact mul_le_mul_of_nonneg_right hR (q_pos _ _).le

lemma ph_sub_step (a0 : ℤ → ℝ) (V V' : XX) (n : ℤ) {S t h R : ℝ} (hSt : S ≤ t) (hh : t - S ≤ h)
    (hR : ‖V‖ ≤ R) (hR' : ‖V'‖ ≤ R) (hS : ph a0 V n S = ph a0 V' n S) :
    |ph a0 V n t - ph a0 V' n t| ≤
      Real.sqrt h * (3 * Cq (3/2)^2 * R^2 * dist V V' * q (3/2) n) := by
  rw [ph_split a0 V n S t, ph_split a0 V' n S t, hS, add_sub_add_left_eq_sub,
    duhS_sub n (aV_contN V n) (aV_contN V' n)]
  refine duhS_bd_sqrt n ((aV_contN V n).sub (aV_contN V' n)) hSt hh fun r _ => ?_
  exact NN_sub_bd (by norm_num)
    (fun n => (aV_bd V n r).trans (mul_le_mul_of_nonneg_right hR (q_pos _ _).le))
    (fun n => (aV_bd V' n r).trans (mul_le_mul_of_nonneg_right hR' (q_pos _ _).le))
    (fun n => aV_sub V V' n r) n

lemma ph_cont (a0 : ℤ → ℝ) (V : XX) (n : ℤ) : Continuous (ph a0 V n) := by
  unfold ph
  have := duh_cont n (aV_contN V n)
  fun_prop

/-- Local continuation with time step depending only on the bound. -/
theorem Sol.extend {a0 : ℤ → ℝ} {A0 : ℝ} (h0 : ∀ n, |a0 n| ≤ A0 * q (3/2) n)
    (h0e : ∀ n, a0 (-n) = a0 n) {B : ℝ} (hB0 : 0 ≤ B) :
    ∃ h > 0, ∀ T ≥ 0, ∀ a, Sol a0 T a → (∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ B * q (3/2) n) →
      ∃ a', Sol a0 (T+h) a' ∧ ∀ n, ∀ t ∈ Icc 0 T, a' n t = a n t := by
  set c := Cq (3/2) with hc
  have hc0 : 0 ≤ c := Cq_nonneg _
  set R := 2*B+1 with hR
  have hR1 : 1 ≤ R := by linarith
  set e : ℝ := 1/(6*(c+1)^2*R^3) with he
  have he0 : 0 < e := by positivity
  have he1 : e * (c^2*R^3) ≤ 1/6 := by
    rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hc0 (pow_nonneg (by linarith : 0 ≤ R) 3), pow_pos (by linarith : 0 < R) 3]
  have he2 : e * (3*c^2*R^2) ≤ 1/2 := by
    have : R^2 ≤ R^3 := pow_le_pow_right₀ hR1 (by norm_num)
    have : e * (c^2*R^2) ≤ e * (c^2*R^3) := by gcongr
    linarith
  refine ⟨e^2, by positivity, ?_⟩
  intro T hT a' ha' hB'
  obtain ⟨ha, hB⟩ := ha'.freeze hT hB'
  have hag : ∀ n, ∀ t ∈ Icc 0 T, a' n (clamp T t) = a' n t := fun n t ht => by rw [clamp_eq ht]
  suffices H : ∃ b, Sol a0 (T+e^2) b ∧ ∀ n, ∀ t ∈ Icc 0 T, b n t = a' n (clamp T t) by
    obtain ⟨b, h1, h2⟩ := H
    exact ⟨b, h1, fun n t ht => (h2 n t ht).trans (hag n t ht)⟩
  generalize hgen : (fun n t => a' n (clamp T t)) = a at ha
  have hB : ∀ n t, |a n t| ≤ B * q (3/2) n := by subst hgen; exact hB
  suffices H : ∃ b, Sol a0 (T+e^2) b ∧ ∀ n, ∀ t ∈ Icc 0 T, b n t = a n t by
    subst hgen; exact H
  clear hgen hag hB' ha'
  have hs : Real.sqrt (e^2) = e := Real.sqrt_sq he0.le
  have hTe : 0 ≤ T + e^2 := by positivity
  -- the map
  have hbase : ∀ V : XX, ∀ n, |ph a0 V n 0| ≤ A0 * q (3/2) n := by
    intro V n
    have : ph a0 V n 0 = a0 n := by simp [ph, duh]
    rw [this]; exact h0 n
  let Φ : XX → XX := fun V => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℤ × ℝ => (q (3/2) p.1)⁻¹ * ph a0 V p.1 (clamp (T+e^2) p.2))
    (continuous_prod_of_discrete_left.2 fun n =>
      (continuous_const.mul ((ph_cont a0 V n).comp (clamp_cont _)) :
        Continuous fun t => (q (3/2) n)⁻¹ * ph a0 V n (clamp (T+e^2) t)))
    (A0 + Real.sqrt (T+e^2) * (c^2 * ‖V‖^3)) (by
      rintro ⟨n, t⟩
      have hm := clamp_mem hTe t
      have := ph_step a0 V n hm.1 (h := T+e^2) (by linarith [hm.2]) le_rfl
      have h2 := hbase V n
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (q_pos _ _)),
        inv_mul_le_iff₀ (q_pos _ _)]
      linarith)
  have hΦ : ∀ V n t, aV (Φ V) n t = ph a0 V n (clamp (T+e^2) t) := by
    intro V n t
    show q (3/2) n * ((q (3/2) n)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ (q_pos _ _).ne']
  let S : Set XX := {V | (∀ n, ∀ t ∈ Icc 0 T, aV V n t = a n t) ∧ (∀ n t, V (-n,t) = V (n,t)) ∧ ‖V‖ ≤ R}
  have evc : ∀ p : ℤ × ℝ, Continuous fun V : XX => V p := fun p =>
    (BoundedContinuousFunction.evalCLM ℝ p).continuous
  have Sc : IsClosed S := by
    have e : S = (⋂ n, ⋂ t, ⋂ (_ : t ∈ Icc 0 T), {V : XX | aV V n t = a n t}) ∩
        ((⋂ n, ⋂ t, {V : XX | V (-n,t) = V (n,t)}) ∩ {V : XX | ‖V‖ ≤ R}) := by
      ext V; simp only [S, mem_inter_iff, mem_iInter, mem_setOf_eq]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · refine isClosed_iInter fun n => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
      exact isClosed_eq (continuous_const.mul (evc _)) continuous_const
    · exact isClosed_iInter fun n => isClosed_iInter fun t => isClosed_eq (evc _) (evc _)
    · exact isClosed_le continuous_norm continuous_const
  -- on `[0,T]` the map reproduces `a`
  have hrep : ∀ V ∈ S, ∀ n, ∀ t ∈ Icc 0 T, ph a0 V n t = a n t := by
    intro V hV n t ht
    rw [ha.eq n t ht]; unfold ph
    congr 1
    refine duh_congr n ht.1 fun r hr => ?_
    congr 1; funext m; exact hV.1 m r ⟨hr.1, hr.2.trans ht.2⟩
  have hnorm : ∀ (W : XX) (D : ℝ), 0 ≤ D → (∀ n t, |aV W n t| ≤ D * q (3/2) n) → ‖W‖ ≤ D := by
    intro W D hD hW
    rw [BoundedContinuousFunction.norm_le hD]
    rintro ⟨n, t⟩
    have := hW n t
    unfold aV at this
    rw [abs_mul, abs_of_pos (q_pos _ _), mul_comm] at this
    exact le_of_mul_le_mul_right this (q_pos _ _)
  have hmaps : MapsTo Φ S S := by
    intro V hV
    refine ⟨?_, ?_, ?_⟩
    · intro n t ht
      rw [hΦ, clamp_eq ⟨ht.1, ht.2.trans (by linarith [sq_nonneg e])⟩]
      exact hrep V hV n t ht
    · intro n t
      show (q (3/2) (-n))⁻¹ * ph a0 V (-n) _ = (q (3/2) n)⁻¹ * ph a0 V n _
      rw [q_neg]; congr 1
      unfold ph duh
      rw [h0e]
      have : ∀ r, NN (aV V · r) (-n) = - NN (aV V · r) n := fun r => NN_odd (fun m => by
        unfold aV; rw [q_neg, hV.2.1]) n
      simp only [this]; push_cast; ring_nf
    · refine hnorm _ _ (by linarith) fun n t => ?_
      rw [hΦ]
      have hm := clamp_mem hTe t
      have hqp := q_pos (3/2) n
      by_cases hc1 : clamp (T+e^2) t ≤ T
      · rw [hrep V hV n _ ⟨hm.1, hc1⟩]
        refine (hB n _).trans (mul_le_mul_of_nonneg_right (by linarith) hqp.le)
      · have h1 := ph_step a0 V n (not_le.1 hc1).le (h := e^2) (by linarith [hm.2]) hV.2.2
        rw [hrep V hV n T ⟨hT, le_rfl⟩, hs] at h1
        have h2 := hB n T
        have h3 : e * (c^2*R^3*q (3/2) n) ≤ 1/6 * q (3/2) n := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he1 hqp.le
        rw [hR]
        nlinarith
  have hcontr : ContractingWith (1/2 : NNReal) (hmaps.restrict Φ S S) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨V, hV⟩ ⟨V', hV'⟩
    show dist (Φ V) (Φ V') ≤ ((1/2:NNReal):ℝ) * dist V V'
    rw [dist_eq_norm]
    refine hnorm _ _ (by positivity) fun n t => ?_
    have : aV (Φ V - Φ V') n t = aV (Φ V) n t - aV (Φ V') n t := by
      unfold aV; simp [mul_sub]
    rw [this, hΦ, hΦ]
    have hm := clamp_mem hTe t
    have hqp := q_pos (3/2) n
    have hdp : 0 ≤ dist V V' := dist_nonneg
    by_cases hc1 : clamp (T+e^2) t ≤ T
    · rw [hrep V hV n _ ⟨hm.1, hc1⟩, hrep V' hV' n _ ⟨hm.1, hc1⟩, sub_self, abs_zero]
      positivity
    · have h1 := ph_sub_step a0 V V' n (not_le.1 hc1).le (h := e^2) (by linarith [hm.2]) hV.2.2 hV'.2.2
        (by rw [hrep V hV n T ⟨hT, le_rfl⟩, hrep V' hV' n T ⟨hT, le_rfl⟩])
      rw [hs] at h1
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_right he2 (mul_nonneg hdp hqp.le)
      push_cast
      calc _ = e * (3*c^2*R^2) * (dist V V' * q (3/2) n) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
  let V0 : XX := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℤ × ℝ => (q (3/2) p.1)⁻¹ * a p.1 p.2)
    (continuous_prod_of_discrete_left.2 fun n => (continuous_const.mul (ha.cont n) :
      Continuous fun t => (q (3/2) n)⁻¹ * a n t)) B (by
      rintro ⟨n, t⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (q_pos _ _)), inv_mul_le_iff₀ (q_pos _ _),
        mul_comm]
      exact hB n t)
  have hV0 : V0 ∈ S := by
    refine ⟨fun n t _ => ?_, fun n t => ?_, ?_⟩
    · show q (3/2) n * ((q (3/2) n)⁻¹ * _) = _
      rw [mul_inv_cancel_left₀ (q_pos _ _).ne']
    · show (q (3/2) (-n))⁻¹ * a (-n) t = (q (3/2) n)⁻¹ * a n t
      rw [q_neg, ha.even]
    · exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hB0 _).trans (by linarith)
  obtain ⟨V, hV, hfix, -⟩ := ContractingWith.exists_fixedPoint' Sc.isComplete hmaps hcontr hV0
    (edist_ne_top _ _)
  refine ⟨aV V, ⟨aV_cont V, fun n t => ?_, ⟨_, aV_bd V⟩, ?_⟩, hV.1⟩
  · unfold aV; rw [q_neg, hV.2.1]
  · intro n t ht
    have := hΦ V n t
    rw [hfix, clamp_eq ht] at this
    exact this

lemma Sol.zero {a0 : ℤ → ℝ} {A0 : ℝ} (h0 : ∀ n, |a0 n| ≤ A0 * q (3/2) n)
    (h0e : ∀ n, a0 (-n) = a0 n) : Sol a0 0 (fun n _ => a0 n) :=
  ⟨fun n => continuous_const, fun n _ => h0e n, ⟨A0, fun n _ => h0 n⟩, fun n t ht => by
    have : t = 0 := le_antisymm ht.2 ht.1
    subst this; simp [duh]⟩

/-- Global existence from an a priori bound. -/
theorem globalSol {a0 : ℤ → ℝ} {A0 : ℝ} (h0 : ∀ n, |a0 n| ≤ A0 * q (3/2) n)
    (h0e : ∀ n, a0 (-n) = a0 n) {B : ℝ} (hB0 : 0 ≤ B)
    (hap : ∀ T ≥ 0, ∀ a, Sol a0 T a → ∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ B * q (3/2) n) :
    ∃ a : ℤ → ℝ → ℝ, ∀ T ≥ 0, ∃ b, Sol a0 T b ∧ ∀ n, ∀ t ∈ Icc 0 T, a n t = b n t := by
  obtain ⟨h, hh, H⟩ := Sol.extend h0 h0e hB0
  have step : ∀ k : ℕ, ∀ b : {b // Sol a0 (k*h) b}, ∃ b' : {b // Sol a0 ((k+1:ℕ)*h) b},
      ∀ n, ∀ t ∈ Icc 0 (k*h), b'.1 n t = b.1 n t := by
    rintro k ⟨b, hb⟩
    obtain ⟨b', h1, h2⟩ := H (k*h) (by positivity) b hb (hap _ (by positivity) b hb)
    refine ⟨⟨b', ?_⟩, h2⟩
    have : ((k+1:ℕ):ℝ)*h = k*h+h := by push_cast; ring
    rw [this]; exact h1
  choose F hF using step
  let bs : ∀ k : ℕ, {b // Sol a0 (k*h) b} := fun k =>
    Nat.rec ⟨fun n _ => a0 n, by simpa using Sol.zero h0 h0e⟩ (fun k b => F k b) k
  have hbs : ∀ k : ℕ, ∀ n, ∀ t ∈ Icc 0 (k*h), (bs (k+1)).1 n t = (bs k).1 n t := fun k => hF k (bs k)
  have hmono : ∀ j k : ℕ, j ≤ k → ∀ n, ∀ t ∈ Icc 0 (j*h), (bs k).1 n t = (bs j).1 n t := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intros; rfl
    | succ k hk ih =>
      intro n t ht
      rw [hbs k n t ⟨ht.1, ht.2.trans (by gcongr)⟩, ih n t ht]
  refine ⟨fun n t => (bs ⌈t/h⌉₊).1 n t, fun T hT => ⟨(bs ⌈T/h⌉₊).1, ?_, ?_⟩⟩
  · exact (bs ⌈T/h⌉₊).2.mono (by rw [← div_le_iff₀ hh]; exact Nat.le_ceil _)
  · intro n t ht
    refine (hmono _ _ (Nat.ceil_mono (by have := ht.2; gcongr)) n t ⟨ht.1, ?_⟩).symm
    rw [← div_le_iff₀ hh]; exact Nat.le_ceil _


/-! ## Regularity and the a priori estimate in Fourier space -/

lemma Sol.gain {a0 T a} (h : Sol a0 T a) {σ A M : ℝ} (hA : ∀ n, |a0 n| ≤ A * q (σ+1) n)
    (hM : ∀ n, ∀ t ∈ Icc 0 T, |NN (a · t) n| ≤ M * q σ n) (n : ℤ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |a n t| ≤ (A + 2*M) * q (σ+1) n := by
  rw [h.eq n t ht]
  refine (abs_add_le _ _).trans ?_
  have h1 : |Real.exp (-(n:ℝ)^2*t) * a0 n| ≤ A * q (σ+1) n := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le n ht.1)).trans (hA n)
  have h2 := duhS_bd_q n (h.contN n) ht.1 (fun r hr => hM n r ⟨hr.1, hr.2.trans ht.2⟩)
  rw [duhS_zero] at h2
  rw [q_add] at h1 ⊢
  linarith

lemma Sol.decay {a0 T a} (h : Sol a0 T a) (h0 : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n) :
    ∀ s, ∃ C, ∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ C * q s n := by
  have key : ∀ k : ℕ, ∃ C, ∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ C * q (3/2+k) n := by
    intro k
    induction k with
    | zero => obtain ⟨C, hC⟩ := h.bd; exact ⟨C, fun n t _ => by simpa using hC n t⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨A, hA⟩ := h0 (3/2+k+1)
      refine ⟨A + 2*(Cq (3/2+k)^2*C^3), fun n t ht => ?_⟩
      have := h.gain hA (fun n t ht => NN_bd (by have : (0:ℝ) ≤ k := k.cast_nonneg; linarith)
        (fun n => hC n t ht) n) n ht
      push_cast; rw [← add_assoc]; exact this
  intro s
  obtain ⟨k, hk⟩ := exists_nat_ge s
  obtain ⟨C, hC⟩ := key k
  refine ⟨C, fun n t ht => (hC n t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (q_anti (by linarith) n) (nonneg_of_bd (fun n => hC n t ht))

lemma q_mixed (n m : ℤ) : q (1/2) n * q 1 m ≤ q (3/2) n + q (3/2) m := by
  have a := q_pos (3/2) n
  have b := q_pos (3/2) m
  rcases le_total (q (1:ℝ) m) (q 1 n) with h | h
  · have := mul_le_mul_of_nonneg_left h (q_pos (1/2) n).le
    rw [← q_add] at this; norm_num at this ⊢; linarith
  · have h2 : q (1/2) n ≤ q (1/2) m := by
      rw [q_one, q_one, inv_le_inv₀ (base_pos _) (base_pos _)] at h
      exact Real.rpow_le_rpow_of_nonpos (base_pos _) h (by norm_num)
    have := mul_le_mul_of_nonneg_right h2 (q_pos 1 m).le
    rw [← q_add] at this; norm_num at this ⊢; linarith

noncomputable def Q2 : ℝ := 2^(1/2:ℝ) * (4 * ∑' n, q (3/2) n)

lemma qq_term (n m : ℤ) : q 1 m * q 1 (n-m) ≤
    2^(1/2:ℝ) * q (1/2) n * (2 * (q (3/2) m + q (3/2) (n-m))) := by
  have e1 : ∀ k, q 1 k = q (1/2) k * q (1/2) k := fun k => by rw [← q_add]; norm_num
  have d : (0:ℝ) < 2^(1/2:ℝ) := by positivity
  have c := q_pos (1/2) n
  have a := q_mixed m (n-m)
  have b := q_mixed (n-m) m
  have p1 := q_pos (1/2) m
  have p2 := q_pos (1/2) (n-m)
  have p3 := q_pos 1 m
  have p4 := q_pos 1 (n-m)
  have p5 := q_pos (3/2) m
  have p6 := q_pos (3/2) (n-m)
  have dc := mul_pos d c
  rcases half_le n m with h | h
  · have h1 := q_half (s := 1/2) (by norm_num) h
    calc q 1 m * q 1 (n-m) = q (1/2) m * (q (1/2) m * q 1 (n-m)) := by rw [e1 m]; ring
      _ ≤ (2^(1/2:ℝ) * q (1/2) n) * (q (3/2) m + q (3/2) (n-m)) :=
        mul_le_mul h1 a (by positivity) dc.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) dc.le
  · have h1 := q_half (s := 1/2) (by norm_num) h
    calc q 1 m * q 1 (n-m) = q (1/2) (n-m) * (q (1/2) (n-m) * q 1 m) := by rw [e1 (n-m)]; ring
      _ ≤ (2^(1/2:ℝ) * q (1/2) n) * (q (3/2) (n-m) + q (3/2) m) :=
        mul_le_mul h1 b (by positivity) dc.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) dc.le

lemma qq_sum (n : ℤ) : Summable (fun m => q 1 m * q 1 (n-m)) ∧
    ∑' m, q 1 m * q 1 (n-m) ≤ Q2 * q (1/2) n := by
  have hs : Summable (fun m => q (3/2) m + q (3/2) (n-m)) :=
    (summable_q (by norm_num)).add (q_shift (3/2) n (by norm_num))
  have hs2 := ((hs.mul_left 2).mul_left (2^(1/2:ℝ) * q (1/2) n))
  have h1 : Summable (fun m => q 1 m * q 1 (n-m)) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (q_pos _ _).le (q_pos _ _).le) (qq_term n) hs2
  refine ⟨h1, (h1.tsum_le_tsum (qq_term n) hs2).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_mul_left, (summable_q (by norm_num)).tsum_add (q_shift (3/2) n (by norm_num)),
    tsum_shift n (q (3/2))]
  unfold Q2; ring

/-- A priori bound: control of the `ℓ²` norm controls the weighted sup norm. -/
theorem apriori {a0 : ℤ → ℝ} (h0 : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n) (K : ℝ) :
    ∃ B ≥ 0, ∀ T ≥ 0, ∀ a, Sol a0 T a → (∀ t ∈ Icc 0 T, ∑' n, (a n t)^2 ≤ K) →
      ∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ B * q (3/2) n := by
  obtain ⟨A1, hA1⟩ := h0 1
  obtain ⟨A2, hA2⟩ := h0 (1/2+1)
  set N1 : ℝ := (K + ∑' n, (2*K*q 1 n)^2)/2 with hN1
  set C1 := A1 + 2*N1 with hC1
  set N2 := C1 * (2*K) * Q2 with hN2
  refine ⟨max 0 (A2 + 2*N2), le_max_left _ _, ?_⟩
  intro T hT a h hK
  obtain ⟨C, hC⟩ := h.bd
  have sq1 : ∀ t, Summable fun n => (a n t)^2 := fun t =>
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
      have h1 := hC n t
      have h2 : |a n t| ≤ C := h1.trans (mul_le_of_le_one_right
        (nonneg_of_bd (hC · t)) (q_le_one (by norm_num) n))
      calc (a n t)^2 = |a n t| * |a n t| := by rw [← sq, sq_abs]
        _ ≤ C * (C * q (3/2) n) := mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2)
        ) (((summable_q (by norm_num)).mul_left C).mul_left C)
  have sq2 : Summable fun n : ℤ => (2*K*q 1 n)^2 := by
    have : (fun n : ℤ => (2*K*q 1 n)^2) = fun n => (2*K)^2 * q 2 n := by
      funext n
      rw [mul_pow, show q 2 n = q 1 n * q 1 n by rw [← q_add]; norm_num]; ring
    rw [this]; exact (summable_q (by norm_num)).mul_left _
  -- Cauchy–Schwarz by AM-GM
  have cs : ∀ (f g : ℤ → ℝ) (n : ℤ), Summable (fun m => (f m)^2) → Summable (fun m => (g m)^2) →
      |conv f g n| ≤ (∑' m, (f m)^2 + ∑' m, (g m)^2)/2 := by
    intro f g n hf hg
    have hg' : Summable fun m => (g (n-m))^2 := (Equiv.subLeft n).summable_iff.2 hg
    have := tsum_of_norm_bounded (f := fun m => f m * g (n-m))
      ((hf.add hg').div_const 2).hasSum (fun m => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (f m + g (n-m)), sq_nonneg (f m - g (n-m))])
    rw [tsum_div_const, hf.tsum_add hg', tsum_shift n (fun m => (g m)^2)] at this
    exact this
  have b1 : ∀ t ∈ Icc 0 T, ∀ n, |dd (conv (a · t) (a · t)) n| ≤ 2*K*q 1 n := by
    intro t ht n
    have h1 := cs (a · t) (a · t) n (sq1 t) (sq1 t)
    have h2 := hK t ht
    refine (dd_le' _ n).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (q_pos _ _).le
  have hn1 : ∀ t ∈ Icc 0 T, ∀ n, |NN (a · t) n| ≤ N1 := by
    intro t ht n
    have hle : ∀ m, (dd (conv (a · t) (a · t)) m)^2 ≤ (2*K*q 1 m)^2 := fun m =>
      sq_le_sq' (abs_le.1 (b1 t ht m)).1 (abs_le.1 (b1 t ht m)).2
    have s3 : Summable fun m => (dd (conv (a · t) (a · t)) m)^2 :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle sq2
    have h1 := cs (a · t) (dd (conv (a · t) (a · t))) n (sq1 t) s3
    have h2 := s3.tsum_le_tsum hle sq2
    have h3 := hK t ht
    unfold NN
    linarith
  have c1 : ∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ C1 * q 1 n := by
    intro n t ht
    have := h.gain (σ := 0) (A := A1) (M := N1) (by simpa using hA1)
      (fun n t ht => by rw [q_zero, mul_one]; exact hn1 t ht n) n ht
    simpa using this
  have hn2 : ∀ n, ∀ t ∈ Icc 0 T, |NN (a · t) n| ≤ N2 * q (1/2) n := by
    intro n t ht
    obtain ⟨s1, s2⟩ := qq_sum n
    have h1 := tsum_of_norm_bounded (f := fun m => a m t * dd (conv (a · t) (a · t)) (n-m))
      (s1.mul_left (C1*(2*K))).hasSum (fun m => conv_term (c1 · t ht) (b1 t ht) n m)
    rw [tsum_mul_left] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ C1 * (2*K) := mul_nonneg (nonneg_of_bd (c1 · t ht)) (nonneg_of_bd (b1 t ht))
    calc _ ≤ _ := mul_le_mul_of_nonneg_left s2 h2
      _ = _ := by rw [hN2]; ring
  intro n t ht
  have := h.gain (σ := 1/2) hA2 hn2 n ht
  rw [show (1/2+1:ℝ) = 3/2 by norm_num] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (q_pos _ _).le)

/-! ## Classes of smooth coefficient families -/

def RR (T : ℝ) (p : ℤ → ℝ → ℝ) : Prop :=
  (∀ n, ContinuousOn (p n) (Ioo 0 T)) ∧ ∀ s, ∃ C, ∀ n, ∀ t ∈ Ioo 0 T, |p n t| ≤ C * q s n

def DJ (T : ℝ) : ℕ → (ℤ → ℝ → ℝ) → Prop
  | 0, p => RR T p
  | j+1, p => RR T p ∧ ∃ p', (∀ n, ∀ t ∈ Ioo 0 T, HasDerivAt (p n) (p' n t) t) ∧ DJ T j p'

lemma DJ.rr {T j p} (h : DJ T j p) : RR T p := by cases j with
  | zero => exact h
  | succ j => exact h.1

lemma DJ.down {T j p} (h : DJ T (j+1) p) : DJ T j p := by
  induction j generalizing p with
  | zero => exact h.1
  | succ j ih => obtain ⟨h1, p', h2, h3⟩ := h; exact ⟨h1, p', h2, ih h3⟩

lemma RR.add {T p r} (hp : RR T p) (hr : RR T r) : RR T (fun n t => p n t + r n t) := by
  refine ⟨fun n => (hp.1 n).add (hr.1 n), fun s => ?_⟩
  obtain ⟨A, hA⟩ := hp.2 s
  obtain ⟨B, hB⟩ := hr.2 s
  exact ⟨A+B, fun n t ht => (abs_add_le _ _).trans (by linarith [hA n t ht, hB n t ht])⟩

lemma DJ.add {T j p r} (hp : DJ T j p) (hr : DJ T j r) : DJ T j (fun n t => p n t + r n t) := by
  induction j generalizing p r with
  | zero => exact RR.add hp hr
  | succ j ih =>
    obtain ⟨h1, p', h2, h3⟩ := hp
    obtain ⟨k1, r', k2, k3⟩ := hr
    exact ⟨h1.add k1, _, fun n t ht => (h2 n t ht).add (k2 n t ht), ih h3 k3⟩

/-- multiplication by a symbol of at most linear growth -/
lemma RR.symb {T p} (hp : RR T p) {c : ℤ → ℝ} (hc : ∀ n, |c n| ≤ 1 + |(n:ℝ)|) :
    RR T (fun n t => c n * p n t) := by
  refine ⟨fun n => continuousOn_const.mul (hp.1 n), fun s => ?_⟩
  obtain ⟨A, hA⟩ := hp.2 (s+1)
  refine ⟨A, fun n t ht => ?_⟩
  rw [abs_mul]
  have h1 := hA n t ht
  have h2 : q (s+1) n * (1 + |(n:ℝ)|) = q s n := by rw [← q_neg_one, ← q_add]; ring_nf
  calc _ ≤ (1 + |(n:ℝ)|) * (A * q (s+1) n) := mul_le_mul (hc n) h1 (abs_nonneg _) (base_pos n).le
    _ = _ := by rw [← h2]; ring

lemma DJ.symb {T j p} (hp : DJ T j p) {c : ℤ → ℝ} (hc : ∀ n, |c n| ≤ 1 + |(n:ℝ)|) :
    DJ T j (fun n t => c n * p n t) := by
  induction j generalizing p with
  | zero => exact RR.symb hp hc
  | succ j ih =>
    obtain ⟨h1, p', h2, h3⟩ := hp
    exact ⟨h1.symb hc, _, fun n t ht => (h2 n t ht).const_mul (c n), ih h3⟩

lemma RR.conv {T p r} (hp : RR T p) (hr : RR T r) :
    RR T (fun n t => conv (p · t) (r · t) n) := by
  refine ⟨fun n => ?_, fun s => ?_⟩
  · obtain ⟨A, hA⟩ := hp.2 2
    obtain ⟨B, hB⟩ := hr.2 2
    exact continuousOn_tsum (fun m => (hp.1 m).mul (hr.1 _))
      ((summable_qq (by norm_num) n).mul_left (A*B))
      (fun m t ht => conv_term (hA · t ht) (hB · t ht) n m)
  · obtain ⟨A, hA⟩ := hp.2 (max s 2)
    obtain ⟨B, hB⟩ := hr.2 (max s 2)
    refine ⟨Cq (max s 2) * A * B, fun n t ht => ?_⟩
    have h1 : (1:ℝ) < max s 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine (conv_bd h1 (hA · t ht) (hB · t ht) n).trans ?_
    exact mul_le_mul_of_nonneg_left (q_anti (le_max_left _ _) n)
      (mul_nonneg (mul_nonneg (Cq_nonneg _) (nonneg_of_bd (hA · t ht))) (nonneg_of_bd (hB · t ht)))

lemma DJ.conv {T j p r} (hp : DJ T j p) (hr : DJ T j r) :
    DJ T j (fun n t => conv (p · t) (r · t) n) := by
  induction j generalizing p r with
  | zero => exact RR.conv hp hr
  | succ j ih =>
    have hp0 := hp.down
    have hr0 := hr.down
    obtain ⟨h1, p', h2, h3⟩ := hp
    obtain ⟨k1, r', k2, k3⟩ := hr
    refine ⟨h1.conv k1, fun n t => CSF.conv (p' · t) (r · t) n + CSF.conv (p · t) (r' · t) n, ?_,
      (ih h3 hr0).add (ih hp0 k3)⟩
    intro n t ht
    obtain ⟨A, hA⟩ := h1.2 2
    obtain ⟨B, hB⟩ := k1.2 2
    obtain ⟨A', hA'⟩ := h3.rr.2 2
    obtain ⟨B', hB'⟩ := k3.rr.2 2
    have hs := summable_qq (s := 2) (by norm_num) n
    have := hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 T)
      (g := fun m t => p m t * r (n-m) t) (g' := fun m t => p' m t * r (n-m) t + p m t * r' (n-m) t)
      (u := fun m => A'*B*(q 2 m * q 2 (n-m)) + A*B'*(q 2 m * q 2 (n-m)))
      ((hs.mul_left _).add (hs.mul_left _)) isOpen_Ioo isPreconnected_Ioo
      (fun m t ht => (h2 m t ht).mul (k2 _ t ht))
      (fun m t ht => (norm_add_le _ _).trans (add_le_add (conv_term (hA' · t ht) (hB · t ht) n m)
        (conv_term (hA · t ht) (hB' · t ht) n m))) ht
      (conv_summable (by norm_num) (hA · t ht) (hB · t ht) n) ht
    refine this.congr_deriv ?_
    exact (conv_summable (by norm_num) (hA' · t ht) (hB · t ht) n).tsum_add
      (conv_summable (by norm_num) (hA · t ht) (hB' · t ht) n)

noncomputable def da (a : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) : ℝ := -(n:ℝ)^2 * a n t + n * NN (a · t) n

lemma Sol.hasDeriv {a0 T a} (h : Sol a0 T a) (n : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (a n) (da a n t) t := by
  have h1 := duh_hasDeriv n (h.contN n) t
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(n:ℝ)^2*t) * a0 n)
      (Real.exp (-(n:ℝ)^2*t) * (-(n:ℝ)^2) * a0 n) t := by
    have := (((hasDerivAt_id t).const_mul (-(n:ℝ)^2)).exp).mul_const (a0 n)
    simpa using this
  have h3 := h2.add h1
  have h4 : a n =ᶠ[𝓝 t] fun t => Real.exp (-(n:ℝ)^2*t) * a0 n + duh n (fun r => NN (a · r) n) t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h.eq n s ⟨hs.1.le, hs.2.le⟩
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  unfold da
  rw [h.eq n t ⟨ht.1.le, ht.2.le⟩]; ring

lemma abs_inv_int_le (n : ℤ) : |((n:ℝ))⁻¹| ≤ 1 + |(n:ℝ)| := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [abs_inv]
    have := inv_le_one_of_one_le₀ h1
    linarith

lemma DJ.ddiv {T j p} (hp : DJ T j p) : DJ T j (fun n t => dd (p · t) n) := by
  have := hp.symb abs_inv_int_le
  have e : (fun n t => dd (p · t) n) = fun (n:ℤ) t => ((n:ℝ))⁻¹ * p n t := by
    funext n t; unfold dd; rw [div_eq_inv_mul]
  rw [e]; exact this

lemma DJ.nmul {T j p} (hp : DJ T j p) : DJ T j (fun (n:ℤ) t => (n:ℝ) * p n t) :=
  hp.symb (fun n => by linarith)

lemma DJ.NN {T j p} (hp : DJ T j p) : DJ T j (fun n t => NN (p · t) n) :=
  hp.conv (r := fun n t => dd (CSF.conv (p · t) (p · t)) n) ((hp.conv hp).ddiv)

theorem Sol.smooth {a0 T a} (h : Sol a0 T a) (h0 : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n) (j : ℕ) :
    DJ T j a := by
  have hr : RR T a := ⟨fun n => (h.cont n).continuousOn, fun s => by
    obtain ⟨C, hC⟩ := h.decay h0 s
    exact ⟨C, fun n t ht => hC n t ⟨ht.1.le, ht.2.le⟩⟩⟩
  induction j with
  | zero => exact hr
  | succ j ih =>
    refine ⟨hr, da a, fun n t ht => h.hasDeriv n ht, ?_⟩
    have e : da a = fun (n:ℤ) t => (n:ℝ) * ((n:ℝ) * ((-1) * a n t)) + (n:ℝ) * CSF.NN (a · t) n := by
      funext n t; unfold da; ring
    rw [e]
    exact ((ih.symb (c := fun _ => -1) (fun n => by simp)).nmul.nmul).add ih.NN.nmul


/-! ## Back to functions -/

noncomputable def T1 (φ : ℝ) (p : ℤ → ℝ) (x : ℝ) : ℝ := ∑' n : ℤ, p n * Real.cos (n*x+φ)
noncomputable def TT (φ : ℝ) (p : ℤ → ℝ → ℝ) (t x : ℝ) : ℝ := T1 φ (p · t) x

lemma trig_term {s C : ℝ} {p : ℤ → ℝ} (h : ∀ n, |p n| ≤ C * q s n) (φ x : ℝ) (n : ℤ) :
    ‖p n * Real.cos (n*x+φ)‖ ≤ C * q s n := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (h n)

lemma T1_summable {s C : ℝ} (hs : 1 < s) {p : ℤ → ℝ} (h : ∀ n, |p n| ≤ C * q s n) (φ x : ℝ) :
    Summable fun n : ℤ => p n * Real.cos (n*x+φ) :=
  Summable.of_norm_bounded ((summable_q hs).mul_left C) (trig_term h φ x)

lemma T1_congr {p r : ℤ → ℝ} (h : ∀ n, p n = r n) (φ x : ℝ) : T1 φ p x = T1 φ r x := by
  rw [show p = r from funext h]

lemma T1_add {s A B : ℝ} (hs : 1 < s) {p r : ℤ → ℝ} (h : ∀ n, |p n| ≤ A * q s n)
    (h' : ∀ n, |r n| ≤ B * q s n) (φ x : ℝ) :
    T1 φ (fun n => p n + r n) x = T1 φ p x + T1 φ r x := by
  unfold T1
  rw [← (T1_summable hs h φ x).tsum_add (T1_summable hs h' φ x)]
  exact tsum_congr fun n => by ring

lemma T1_per (φ : ℝ) (p : ℤ → ℝ) (x : ℝ) : T1 φ p (x + 2*Real.pi) = T1 φ p x := by
  unfold T1
  refine tsum_congr fun n => ?_
  rw [show (n:ℝ)*(x+2*Real.pi)+φ = (n*x+φ) + n*(2*Real.pi) by ring, Real.cos_add_int_mul_two_pi]

lemma T1_reflect {p : ℤ → ℝ} (e : ℝ) (hp : ∀ n, p (-n) = e * p n) (φ x : ℝ) :
    T1 φ p (-x) = e * T1 φ p x := by
  unfold T1
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [Equiv.neg_apply]
  rw [hp]; push_cast; ring_nf

/-- even coefficients have vanishing sine series -/
lemma T1_sin_zero {p : ℤ → ℝ} (hp : ∀ n, p (-n) = p n) (x : ℝ) :
    ∑' n : ℤ, p n * Real.sin (n*x) = 0 := by
  have : ∑' n : ℤ, p n * Real.sin (n*x) = - ∑' n : ℤ, p n * Real.sin (n*x) := by
    conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
    rw [← tsum_neg]
    refine tsum_congr fun m => ?_
    simp only [Equiv.neg_apply]
    rw [hp]; push_cast; rw [neg_mul, Real.sin_neg]; ring
  linarith

def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma T1_conv {A B : ℝ} {a b : ℤ → ℝ} (ha : ∀ n, |a n| ≤ A * q 2 n) (hb : ∀ n, |b n| ≤ B * q 2 n)
    (he : ∀ n, a (-n) = a n) (φ x : ℝ) : T1 φ (conv a b) x = T1 0 a x * T1 φ b x := by
  have hs2 : (1:ℝ) < 2 := by norm_num
  have S0 : Summable fun p : ℤ × ℤ => (A * q 2 p.1) * (B * q 2 p.2) := by
    refine Summable.mul_of_nonneg ((summable_q hs2).mul_left A) ((summable_q hs2).mul_left B) ?_ ?_
    · intro n; exact mul_nonneg (nonneg_of_bd ha) (q_pos _ _).le
    · intro n; exact mul_nonneg (nonneg_of_bd hb) (q_pos _ _).le
  have S1 : Summable fun p : ℤ × ℤ => a p.1 * b p.2 * Real.cos ((p.1+p.2:ℤ)*x+φ) := by
    refine Summable.of_norm_bounded S0 fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))
  have S2 : Summable (Function.uncurry fun n m : ℤ => a m * b (n-m) * Real.cos (n*x+φ)) := by
    refine (shear.summable_iff.2 S1).congr fun p => ?_
    simp [shear, Function.uncurry]
  have e1 : T1 φ (conv a b) x = ∑' m, ∑' n, a m * b (n-m) * Real.cos (n*x+φ) := by
    rw [S2.tsum_comm]
    unfold T1 conv
    exact tsum_congr fun n => tsum_mul_right.symm
  have ss : ∀ m : ℤ, Summable fun l : ℤ => b l * Real.sin (l*x+φ) := fun _ => by
    refine Summable.of_norm_bounded ((summable_q hs2).mul_left B) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hb n)
  have e2 : ∀ m : ℤ, ∑' n, a m * b (n-m) * Real.cos (n*x+φ) =
      (a m * Real.cos (m*x+0)) * T1 φ b x - (a m * Real.sin (m*x)) * ∑' l : ℤ, b l * Real.sin (l*x+φ) := by
    intro m
    rw [← (Equiv.addRight m).tsum_eq]
    unfold T1
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((T1_summable hs2 hb φ x).mul_left _).tsum_sub ((ss 0).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, add_zero]
    push_cast
    rw [show ((l:ℝ)+m)*x+φ = m*x + (l*x+φ) by ring, Real.cos_add]; ring
  have sa : Summable fun m : ℤ => a m * Real.sin (m*x) := by
    refine Summable.of_norm_bounded ((summable_q hs2).mul_left A) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (ha n)
  rw [e1, tsum_congr e2, ((T1_summable hs2 ha 0 x).mul_right _).tsum_sub (sa.mul_right _),
    tsum_mul_right, tsum_mul_right, T1_sin_zero he, zero_mul, sub_zero]
  rfl

/-- `C^k` partial derivatives imply `C^{k+1}`. -/
lemma contDiffOn_of_partials {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f ft fx : ℝ × ℝ → ℝ} {k : ℕ}
    (h1 : ∀ z ∈ Ω, HasDerivAt (fun t => f (t, z.2)) (ft z) z.1)
    (h2 : ∀ z ∈ Ω, HasDerivAt (fun x => f (z.1, x)) (fx z) z.2)
    (c1 : ContDiffOn ℝ k ft Ω) (c2 : ContDiffOn ℝ k fx Ω) : ContDiffOn ℝ (k+1:ℕ) f Ω := by
  let D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun z =>
    ((ContinuousLinearMap.toSpanSingleton ℝ (ft z))).coprod (ContinuousLinearMap.toSpanSingleton ℝ (fx z))
  have key : ∀ z ∈ Ω, HasFDerivAt f (D z) z := by
    intro z hz
    have := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z) (f := fun t x => f (t,x))
      (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (ft (t,x)))
      (f₂ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (fx (t,x)))
      (by filter_upwards [hΩ.mem_nhds hz] with v hv using (h1 v hv).hasFDerivAt)
      (by filter_upwards [hΩ.mem_nhds hz] with v hv using (h2 v hv).hasFDerivAt)
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
        (c1.continuousOn.continuousAt (hΩ.mem_nhds hz)))
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
        (c2.continuousOn.continuousAt (hΩ.mem_nhds hz)))
    exact this.hasFDerivAt
  push_cast
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun z hz => (key z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hD : ContDiffOn ℝ k D Ω := by
    have e : D = fun z => (ft z) • ContinuousLinearMap.fst ℝ ℝ ℝ + (fx z) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      funext z; ext <;> simp [D]
    rw [e]
    exact (c1.smul contDiffOn_const).add (c2.smul contDiffOn_const)
  exact hD.congr fun z hz => (key z hz).fderiv

lemma TT_x {T p} (hp : RR T p) (φ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (TT φ p t) (TT (φ+Real.pi/2) (fun (n:ℤ) t => (n:ℝ) * p n t) t x) x := by
  obtain ⟨A, hA⟩ := hp.2 2
  obtain ⟨B, hB⟩ := (hp.symb (c := fun n => (n:ℝ)) (fun n => by linarith)).2 2
  have := hasDerivAt_tsum (u := fun n => B * q 2 n) (g := fun (n:ℤ) x => p n t * Real.cos (n*x+φ))
    (g' := fun (n:ℤ) x => (n:ℝ) * p n t * Real.cos (n*x+(φ+Real.pi/2)))
    ((summable_q (by norm_num)).mul_left B) (fun n y => by
      have h1 : HasDerivAt (fun y => (n:ℝ)*y+φ) n y := by
        simpa using ((hasDerivAt_id y).const_mul (n:ℝ)).add_const φ
      refine ((h1.cos).const_mul (p n t)).congr_deriv ?_
      rw [← add_assoc, Real.cos_add_pi_div_two]; ring)
    (fun n y => trig_term (hB · t ht) _ y n) (T1_summable (by norm_num) (hA · t ht) φ 0) x
  exact this

lemma TT_t {T p p'} (hp : RR T p) (hp' : RR T p')
    (hd : ∀ n, ∀ t ∈ Ioo 0 T, HasDerivAt (p n) (p' n t) t) (φ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun t => TT φ p t x) (TT φ p' t x) t := by
  obtain ⟨A, hA⟩ := hp.2 2
  obtain ⟨B, hB⟩ := hp'.2 2
  exact hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 T) (u := fun n => B * q 2 n)
    (g := fun (n:ℤ) t => p n t * Real.cos (n*x+φ)) (g' := fun (n:ℤ) t => p' n t * Real.cos (n*x+φ))
    ((summable_q (by norm_num)).mul_left B) isOpen_Ioo isPreconnected_Ioo
    (fun n t ht => (hd n t ht).mul_const _) (fun n t ht => trig_term (hB · t ht) _ x n) ht
    (T1_summable (by norm_num) (hA · t ht) φ x) ht

lemma TT_smooth {T : ℝ} (k : ℕ) : ∀ {p : ℤ → ℝ → ℝ}, DJ T k p → ∀ φ,
    ContDiffOn ℝ k (fun z : ℝ × ℝ => TT φ p z.1 z.2) (Ioo 0 T ×ˢ univ) := by
  induction k with
  | zero =>
    intro p hp φ
    obtain ⟨A, hA⟩ := hp.rr.2 2
    simp only [Nat.cast_zero, contDiffOn_zero]
    refine continuousOn_tsum (fun n => ?_) ((summable_q (by norm_num)).mul_left A)
      (fun n z hz => trig_term (hA · z.1 hz.1) φ z.2 n)
    exact ((hp.rr.1 n).comp continuous_fst.continuousOn (fun z hz => hz.1)).mul (by fun_prop)
  | succ k ih =>
    intro p hp φ
    have hp0 := hp.down
    have hr := hp.rr
    obtain ⟨-, p', h2, h3⟩ := hp
    exact contDiffOn_of_partials (isOpen_Ioo.prod isOpen_univ)
      (ft := fun z => TT φ p' z.1 z.2)
      (fx := fun z => TT (φ+Real.pi/2) (fun (n:ℤ) t => (n:ℝ) * p n t) z.1 z.2)
      (fun z hz => TT_t hr h3.rr h2 φ hz.1 z.2) (fun z hz => TT_x hr φ hz.1 z.2)
      (ih h3 φ) (ih hp0.nmul _)

lemma TT_continuous {s C : ℝ} (hs : 1 < s) {p : ℤ → ℝ → ℝ} (hc : ∀ n, Continuous (p n))
    (h : ∀ n t, |p n t| ≤ C * q s n) (φ : ℝ) : Continuous fun z : ℝ × ℝ => TT φ p z.1 z.2 := by
  refine continuous_tsum (fun n => ?_) ((summable_q hs).mul_left C)
    (fun n z => trig_term (h · z.1) φ z.2 n)
  have := hc n
  fun_prop

/-- The scalar data of a (rescaled) curve shortening flow in constant-speed gauge. -/
structure Flow (T : ℝ) (u ux W θ : ℝ → ℝ → ℝ) (m : ℝ → ℝ) : Prop where
  u_per : ∀ t x, u t (x + 2*Real.pi) = u t x
  W_per : ∀ t x, W t (x + 2*Real.pi) = W t x
  θ_per : ∀ t x, θ t (x + 2*Real.pi) = θ t x + 2*Real.pi
  u_even : ∀ t x, u t (-x) = u t x
  W_odd : ∀ t x, W t (-x) = - W t x
  θ_odd : ∀ t x, θ t (-x) = - θ t x
  θ_x : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (θ t) (u t x) x
  u_x : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (u t) (ux t x) x
  W_x : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (W t) (u t x ^2 - m t) x
  θ_t : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun t => θ t x) (ux t x + W t x * u t x) t
  u_smooth : ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => u z.1 z.2) (Ioo 0 T ×ˢ univ)
  ux_smooth : ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => ux z.1 z.2) (Ioo 0 T ×ˢ univ)
  W_smooth : ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => W z.1 z.2) (Ioo 0 T ×ˢ univ)
  θ_smooth : ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => θ z.1 z.2) (Ioo 0 T ×ˢ univ)
  m_smooth : ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => m z.1) (Ioo 0 T ×ˢ univ)

noncomputable def uF (a : ℤ → ℝ → ℝ) : ℝ → ℝ → ℝ := TT 0 a
noncomputable def uxF (a : ℤ → ℝ → ℝ) : ℝ → ℝ → ℝ := TT (0+Real.pi/2) (fun (n:ℤ) t => (n:ℝ) * a n t)
noncomputable def WF (a : ℤ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  TT (-(Real.pi/2)) (fun n t => dd (conv (a · t) (a · t)) n)
noncomputable def θF (a : ℤ → ℝ → ℝ) (t x : ℝ) : ℝ := x + TT (-(Real.pi/2)) (fun n t => dd (a · t) n) t x
noncomputable def mF (a : ℤ → ℝ → ℝ) (t : ℝ) : ℝ := ∑' n, (a n t)^2

lemma T1_nonzero_modes {s C : ℝ} (hs : 1 < s) {p : ℤ → ℝ} (h : ∀ n, |p n| ≤ C * q s n) (x : ℝ) :
    T1 0 (fun n : ℤ => (n:ℝ) * dd p n) x = T1 0 p x - p 0 := by
  unfold T1
  rw [(T1_summable hs h 0 x).tsum_eq_add_tsum_ite 0]
  simp only [Int.cast_zero, zero_mul, add_zero, Real.cos_zero, mul_one]
  rw [add_sub_cancel_left]
  refine tsum_congr fun n => ?_
  unfold dd
  split_ifs with h
  · simp [h]
  · have : (n:ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem Sol.flow {a0 T a} (h : Sol a0 T a) (h0 : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n)
    (h01 : a0 0 = 1) : Flow T (uF a) (uxF a) (WF a) (θF a) (mF a) := by
  have hS := h.smooth h0
  have hr := (hS 0).rr
  have hb : ∀ j, DJ T j (fun n t => conv (a · t) (a · t) n) := fun j => (hS j).conv (hS j)
  have he1 : ∀ t n, conv (a · t) (a · t) (-n) = conv (a · t) (a · t) n := fun t n => by
    simpa using conv_even (e := 1) (h.even · t) (by simpa using (h.even · t)) n
  have hm : ∀ t, conv (a · t) (a · t) 0 = mF a t := fun t => tsum_congr fun n => by
    show a n t * a (0-n) t = (a n t)^2
    rw [zero_sub, h.even]; ring
  have hWx : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (WF a t) (uF a t x ^2 - mF a t) x := fun t ht x => by
    obtain ⟨A, hA⟩ := hr.2 2
    obtain ⟨B, hB⟩ := (hb 0).rr.2 2
    refine (TT_x (hb 0).ddiv.rr _ ht x).congr_deriv ?_
    rw [neg_add_cancel]
    have := T1_nonzero_modes (p := conv (a · t) (a · t)) (by norm_num) (hB · t ht) x
    refine this.trans ?_
    rw [hm, T1_conv (hA · t ht) (hA · t ht) (h.even · t), sq]
    rfl
  have a00 : ∀ t ∈ Ioo 0 T, a 0 t = 1 := fun t ht => by
    rw [h.eq 0 t ⟨ht.1.le, ht.2.le⟩]; simp [duh, h01]
  have hθs : ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => θF a z.1 z.2) (Ioo 0 T ×ˢ univ) := fun k =>
    contDiffOn_snd.add (TT_smooth k (hS k).ddiv _)
  have cp : ∀ y : ℝ, Real.cos (y + (-(Real.pi/2) + Real.pi/2)) = Real.cos (y+0) := fun y => by ring_nf
  have hphi : ∀ (p : ℤ → ℝ → ℝ) t x, TT (-(Real.pi/2) + Real.pi/2) p t x = TT 0 p t x := fun p t x => by
    rw [neg_add_cancel]
  refine ⟨fun t x => T1_per _ _ _, fun t x => T1_per _ _ _, fun t x => ?_, fun t x => ?_,
    fun t x => ?_, fun t x => ?_, fun t ht x => ?_, fun t ht x => TT_x hr 0 ht x, fun t ht x => ?_,
    fun t ht x => ?_, fun k => TT_smooth k (hS k) _, fun k => TT_smooth k (hS k).nmul _,
    fun k => TT_smooth k (hb k).ddiv _, hθs, fun k => ?_⟩
  · unfold θF TT; rw [T1_per]; ring
  · have := T1_reflect (p := (a · t)) 1 (by simpa using (h.even · t)) 0 x
    rw [one_mul] at this; exact this
  · have := T1_reflect (p := fun n => dd (conv (a · t) (a · t)) n) (-1) (fun n => by
      unfold dd; rw [he1]; push_cast; rw [div_neg]; ring) (-(Real.pi/2)) x
    unfold WF TT; rw [this]; ring
  · have := T1_reflect (p := fun n => dd (a · t) n) (-1) (fun n => by
      unfold dd; beta_reduce; rw [h.even]; push_cast; rw [div_neg]; ring) (-(Real.pi/2)) x
    unfold θF TT; rw [this]; ring
  · -- θ_x = u
    obtain ⟨A, hA⟩ := hr.2 2
    refine ((hasDerivAt_id x).add (TT_x (hS 0).ddiv.rr _ ht x)).congr_deriv ?_
    rw [hphi]
    have := T1_nonzero_modes (by norm_num) (hA · t ht) x
    unfold TT uF
    rw [this, a00 t ht]; unfold TT; ring
  · exact hWx t ht x
  · -- θ_t
    obtain ⟨A, hA⟩ := hr.2 2
    obtain ⟨A', hA'⟩ := (hS 0).nmul.rr.2 2
    obtain ⟨B, hB⟩ := (hb 0).ddiv.rr.2 2
    obtain ⟨N, hN⟩ := (hS 0).NN.rr.2 2
    obtain ⟨-, p', h2, h3⟩ := hS 1
    have hp' : ∀ n, ∀ t ∈ Ioo 0 T, p' n t = da a n t := fun n t ht =>
      (h2 n t ht).unique (h.hasDeriv n ht)
    have h4 := TT_t (p := fun n t => dd (a · t) n) (p' := fun n t => dd (p' · t) n) (hS 0).ddiv.rr
      (DJ.ddiv (j := 0) h3).rr (fun n t ht => (h2 n t ht).div_const _) (-(Real.pi/2)) ht x
    refine (h4.const_add x).congr_deriv ?_
    have nn0 : NN (a · t) 0 = 0 := by
      have := NN_odd (a := (a · t)) (fun n => h.even n t) 0
      rw [neg_zero] at this; linarith
    have e1 : TT (-(Real.pi/2)) (fun n t => dd (p' · t) n) t x =
        T1 (-(Real.pi/2)) (fun n => (-((n:ℝ) * a n t)) + NN (a · t) n) x := by
      refine T1_congr (fun n => ?_) _ _
      unfold dd; beta_reduce
      rw [hp' n t ht]; unfold da
      rcases eq_or_ne n 0 with rfl | hn
      · simp [nn0]
      · have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
        field_simp
    rw [e1, T1_add (A := A') (B := N) (s := 2) (by norm_num)
      (fun n => by rw [abs_neg]; exact hA' n t ht) (hN · t ht)]
    have e2 : T1 (-(Real.pi/2)) (fun n : ℤ => -((n:ℝ) * a n t)) x = uxF a t x := by
      unfold uxF TT T1
      refine tsum_congr fun n => ?_
      rw [zero_add, Real.cos_add_pi_div_two, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]; ring
    have e3 : T1 (-(Real.pi/2)) (NN (a · t)) x = uF a t x * WF a t x :=
      T1_conv (hA · t ht) (hB · t ht) (h.even · t) _ _
    rw [e2, show (fun n => NN (a · t) n) = NN (a · t) from rfl, e3]; ring
  · -- m
    have g : ContDiffOn ℝ k (fun z : ℝ × ℝ => ((z.1, 0) : ℝ × ℝ)) (Ioo 0 T ×ˢ univ) := by
      fun_prop
    have mt : MapsTo (fun z : ℝ × ℝ => ((z.1, 0) : ℝ × ℝ)) (Ioo 0 T ×ˢ univ) (Ioo 0 T ×ˢ univ) :=
      fun z hz => ⟨hz.1, mem_univ _⟩
    have c1 := (TT_smooth k (hS k) 0).comp g mt
    have c2 := (TT_smooth k (hb k).ddiv.nmul (-(Real.pi/2) + Real.pi/2)).comp g mt
    refine ((c1.pow 2).sub c2).congr fun z hz => ?_
    have e := (hWx z.1 hz.1 0).unique (TT_x (hb 0).ddiv.rr _ hz.1 0)
    have h5 : mF a z.1 = uF a z.1 0 ^ 2 - (uF a z.1 0 ^2 - mF a z.1) := by ring
    rw [h5, e]; rfl


/-! ## The normalized curve -/

noncomputable def XF (θ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ r in (0:ℝ)..x, Real.cos (θ t r)
noncomputable def YF (θ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ r in (0:ℝ)..x, Real.sin (θ t r)

structure FlowB (T : ℝ) (u ux W θ : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (K : ℝ) : Prop
    extends Flow T u ux W θ m where
  cont : Continuous fun z : ℝ × ℝ => θ z.1 z.2
  u_bd : ∀ t ∈ Ioo 0 T, ∀ x, |u t x| ≤ K
  m_bd : ∀ t ∈ Ioo 0 T, m t ≤ K
  m_one : ∀ t ∈ Ioo 0 T, 1 ≤ m t
  closed : XF θ 0 (2*Real.pi) = 0

lemma param_deriv {T : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (Ioo 0 T ×ˢ univ))
    (hF' : ContinuousOn (fun z : ℝ × ℝ => F' z.1 z.2) (Ioo 0 T ×ˢ univ))
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun t => F t x) (F' t x) t) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun t => ∫ r in (0:ℝ)..x, F t r) (∫ r in (0:ℝ)..x, F' t r) t := by
  obtain ⟨e, he, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds ht)
  have hc : IsCompact (Metric.closedBall t e ×ˢ uIcc 0 x) := (isCompact_closedBall t e).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hF'.mono (prod_mono hsub (subset_univ _)))
  have slice : ∀ (H : ℝ → ℝ → ℝ), ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Ioo 0 T ×ˢ univ) →
      ∀ s ∈ Ioo 0 T, Continuous (H s) := by
    intro H hH s hs
    rw [← continuousOn_univ]
    exact hH.comp (f := fun r : ℝ => ((s, r) : ℝ × ℝ)) (by fun_prop) (fun r _ => ⟨hs, mem_univ _⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.closedBall t e)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds t he) ?_ ((slice F hF t ht).intervalIntegrable _ _)
    (slice F' hF' t ht).aestronglyMeasurable ?_ (by simp) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (slice F hF s hs).aestronglyMeasurable
  · exact MeasureTheory.ae_of_all _ fun r hr s hs => hC (s, r) ⟨hs, uIoc_subset_uIcc hr⟩
  · exact MeasureTheory.ae_of_all _ fun r _ s hs => hd s (hsub hs) r

section
variable {T K : ℝ} {u ux W θ : ℝ → ℝ → ℝ} {m : ℝ → ℝ}

lemma θ_slice (hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2) (t : ℝ) : Continuous (θ t) :=
  hc.comp (f := fun r : ℝ => ((t, r) : ℝ × ℝ)) (by fun_prop)

lemma XF_x (hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2) (t x : ℝ) :
    HasDerivAt (XF θ t) (Real.cos (θ t x)) x :=
  ((Real.continuous_cos.comp (θ_slice hc t)).integral_hasStrictDerivAt 0 x).hasDerivAt
lemma YF_x (hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2) (t x : ℝ) :
    HasDerivAt (YF θ t) (Real.sin (θ t x)) x :=
  ((Real.continuous_sin.comp (θ_slice hc t)).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma XF_cont (hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2) :
    Continuous fun z : ℝ × ℝ => XF θ z.1 z.2 :=
  intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun t r => Real.cos (θ t r)) (Real.continuous_cos.comp hc)
lemma YF_cont (hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2) :
    Continuous fun z : ℝ × ℝ => YF θ z.1 z.2 :=
  intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun t r => Real.sin (θ t r)) (Real.continuous_sin.comp hc)

lemma Flow.zero_vals (h : Flow T u ux W θ m) (t : ℝ) : θ t 0 = 0 ∧ W t 0 = 0 ∧
    θ t (2*Real.pi) = 2*Real.pi ∧ W t (2*Real.pi) = 0 := by
  have h1 : θ t 0 = 0 := by have := h.θ_odd t 0; rw [neg_zero] at this; linarith
  have h2 : W t 0 = 0 := by have := h.W_odd t 0; rw [neg_zero] at this; linarith
  have h3 := h.θ_per t 0
  have h4 := h.W_per t 0
  rw [zero_add] at h3 h4
  exact ⟨h1, h2, by rw [h3, h1, zero_add], by rw [h4, h2]⟩

lemma u_slice (h : Flow T u ux W θ m) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Continuous (u t) ∧ Continuous (ux t) ∧ Continuous (W t) := by
  have sl : ∀ (H : ℝ → ℝ → ℝ), ContDiffOn ℝ (0:ℕ) (fun z : ℝ × ℝ => H z.1 z.2) (Ioo 0 T ×ˢ univ) →
      Continuous (H t) := by
    intro H hH
    rw [← continuousOn_univ]
    exact hH.continuousOn.comp (f := fun r : ℝ => ((t, r) : ℝ × ℝ)) (by fun_prop)
      (fun r _ => ⟨ht, mem_univ _⟩)
  exact ⟨sl _ (h.u_smooth 0), sl _ (h.ux_smooth 0), sl _ (h.W_smooth 0)⟩

lemma XF_t (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun t => XF θ t x)
      (-u t x * Real.sin (θ t x) + W t x * Real.cos (θ t x) + m t * XF θ t x) t := by
  have c0 := (h.u_smooth 0).continuousOn
  have c1 := (h.ux_smooth 0).continuousOn
  have c2 := (h.W_smooth 0).continuousOn
  have c3 := (h.θ_smooth 0).continuousOn
  have h1 := param_deriv (T := T) (F := fun t r => Real.cos (θ t r))
    (F' := fun t r => -Real.sin (θ t r) * (ux t r + W t r * u t r))
    (Real.continuous_cos.comp_continuousOn c3)
    ((Real.continuous_sin.comp_continuousOn c3).neg.mul (c1.add (c2.mul c0)))
    (fun t ht x => (h.θ_t t ht x).cos) ht x
  refine h1.congr_deriv ?_
  obtain ⟨s0, s1, s2⟩ := u_slice h.toFlow ht
  have s3 := θ_slice h.cont t
  have hd : ∀ r, HasDerivAt (fun r => -u t r * Real.sin (θ t r) + W t r * Real.cos (θ t r) + m t * XF θ t r)
      (-Real.sin (θ t r) * (ux t r + W t r * u t r)) r := by
    intro r
    have := (((h.u_x t ht r).neg.mul (h.θ_x t ht r).sin).add
      ((h.W_x t ht r).mul (h.θ_x t ht r).cos)).add ((XF_x h.cont t r).const_mul (m t))
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((by fun_prop : Continuous fun r => -Real.sin (θ t r) * (ux t r + W t r * u t r)).intervalIntegrable _ _)]
  obtain ⟨z1, z2, -, -⟩ := h.zero_vals t
  simp [z1, z2, XF]

lemma YF_t (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    HasDerivAt (fun t => YF θ t x)
      (u t x * Real.cos (θ t x) + W t x * Real.sin (θ t x) + m t * YF θ t x - u t 0) t := by
  have c0 := (h.u_smooth 0).continuousOn
  have c1 := (h.ux_smooth 0).continuousOn
  have c2 := (h.W_smooth 0).continuousOn
  have c3 := (h.θ_smooth 0).continuousOn
  have h1 := param_deriv (T := T) (F := fun t r => Real.sin (θ t r))
    (F' := fun t r => Real.cos (θ t r) * (ux t r + W t r * u t r))
    (Real.continuous_sin.comp_continuousOn c3)
    ((Real.continuous_cos.comp_continuousOn c3).mul (c1.add (c2.mul c0)))
    (fun t ht x => (h.θ_t t ht x).sin) ht x
  refine h1.congr_deriv ?_
  obtain ⟨s0, s1, s2⟩ := u_slice h.toFlow ht
  have s3 := θ_slice h.cont t
  have hd : ∀ r, HasDerivAt (fun r => u t r * Real.cos (θ t r) + W t r * Real.sin (θ t r) + m t * YF θ t r)
      (Real.cos (θ t r) * (ux t r + W t r * u t r)) r := by
    intro r
    have := (((h.u_x t ht r).mul (h.θ_x t ht r).cos).add
      ((h.W_x t ht r).mul (h.θ_x t ht r).sin)).add ((YF_x h.cont t r).const_mul (m t))
    refine this.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((by fun_prop : Continuous fun r => Real.cos (θ t r) * (ux t r + W t r * u t r)).intervalIntegrable _ _)]
  obtain ⟨z1, z2, -, -⟩ := h.zero_vals t
  simp [z1, z2, YF]

lemma per_of_deriv {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, g (x+2*Real.pi) = g x)
    (h0 : f 0 = 0) (h1 : f (2*Real.pi) = 0) (x : ℝ) : f (x + 2*Real.pi) = f x := by
  have hd : ∀ x, HasDerivAt (fun x => f (x+2*Real.pi) - f x) 0 x := fun x => by
    have := ((hf (x+2*Real.pi)).comp_add_const x (2*Real.pi)).sub (hf x)
    rw [hg, sub_self] at this; exact this
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  simp only [zero_add, h0, h1, sub_self] at this
  linarith

/-- closedness persists -/
lemma closedX (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ico 0 T) : XF θ t (2*Real.pi) = 0 := by
  have hc : Continuous fun t => XF θ t (2*Real.pi) :=
    (XF_cont h.cont).comp (f := fun t : ℝ => ((t, 2*Real.pi) : ℝ × ℝ)) (by fun_prop)
  have hd : ∀ s ∈ Ioo 0 T, HasDerivAt (fun t => XF θ t (2*Real.pi)) (m s * XF θ s (2*Real.pi)) s := by
    intro s hs
    refine (XF_t h hs _).congr_deriv ?_
    obtain ⟨-, -, z1, z2⟩ := h.zero_vals s
    rw [z1, z2]; simp
  let g : ℝ → ℝ := fun s => (XF θ s (2*Real.pi))^2 * Real.exp (-(2*K)*s)
  have hg : ∀ s ∈ Ioo 0 T, HasDerivAt g (2*(m s - K) * (XF θ s (2*Real.pi))^2 * Real.exp (-(2*K)*s)) s := by
    intro s hs
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(2*K)*s)) (Real.exp (-(2*K)*s) * (-(2*K))) s := by
      simpa using ((hasDerivAt_id s).const_mul (-(2*K))).exp
    refine (((hd s hs).pow 2).mul h2).congr_deriv ?_
    simp; ring
  have anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hg s ⟨hs.1, hs.2.trans ht.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [(hg s hs').deriv]
      have := h.m_bd s hs'
      have : 0 ≤ (K - m s) * ((XF θ s (2*Real.pi))^2 * Real.exp (-(2*K)*s)) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
  have := anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only [g, h.closed] at this
  have e := Real.exp_pos (-(2*K)*t)
  have : (XF θ t (2*Real.pi))^2 ≤ 0 := by
    by_contra hh
    push Not at hh
    have := mul_pos hh e
    simp at *; linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))

lemma closedY (h : Flow T u ux W θ m) (hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2) (t : ℝ) :
    YF θ t (2*Real.pi) = 0 := by
  have hs := Real.continuous_sin.comp (θ_slice hc t)
  have h1 : YF θ t (2*Real.pi) = ∫ r in (0:ℝ)..2*Real.pi, Real.sin (θ t (2*Real.pi - r)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun r => Real.sin (θ t r)) (2*Real.pi)]
    simp [YF]
  have h2 : ∀ r, Real.sin (θ t (2*Real.pi - r)) = - Real.sin (θ t r) := by
    intro r
    rw [show 2*Real.pi - r = -r + 2*Real.pi by ring, h.θ_per, h.θ_odd, Real.sin_add_two_pi, Real.sin_neg]
  simp only [h2, intervalIntegral.integral_neg] at h1
  have : YF θ t (2*Real.pi) = - YF θ t (2*Real.pi) := h1
  linarith

lemma XF_per (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    XF θ t (x+2*Real.pi) = XF θ t x :=
  per_of_deriv (XF_x h.cont t) (fun x => by rw [h.θ_per, Real.cos_add_two_pi]) (by simp [XF])
    (closedX h ht) x
lemma YF_per (h : FlowB T u ux W θ m K) (t x : ℝ) : YF θ t (x+2*Real.pi) = YF θ t x :=
  per_of_deriv (YF_x h.cont t) (fun x => by rw [h.θ_per, Real.sin_add_two_pi]) (by simp [YF])
    (closedY h.toFlow h.cont t) x

/-! ## The two-point estimate (after Andrews–Bryan) -/

noncomputable def dsq (θ : ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  (XF θ t y - XF θ t x)^2 + (YF θ t y - YF θ t x)^2

noncomputable def ff (α l : ℝ) : ℝ := 2/α * Real.arctan (α * Real.sin (l/2))

/-- The key scalar inequality. -/
lemma key_ineq {α l m Δ I J : ℝ} (hα : 0 < α) (hl : 0 < l) (hlp : l ≤ Real.pi) (hm : 1 ≤ m)
    (hI : Δ^2 / l ≤ I)
    (hJ : (Real.cos Δ = 1 ∧ 0 ≤ J) ∨
      (Real.cos Δ = 2*(Real.cos (l/2)/(1+α^2*Real.sin (l/2)^2))^2 - 1 ∧
        4*(-(Real.sin (l/2)/2)/(1+α^2*Real.sin (l/2)^2)
          - α^2*Real.sin (l/2)*Real.cos (l/2)^2/(1+α^2*Real.sin (l/2)^2)^2) ≤ J)) :
    0 ≤ J + Real.cos (l/2)/(1+α^2*Real.sin (l/2)^2) * (I - m*l) + m * ff α l
      - (ff α l - 2*Real.sin (l/2)/(1+α^2*Real.sin (l/2)^2)) := by
  set β := l/2 with hβ
  have hl2 : l = 2*β := by rw [hβ]; ring
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβp : β ≤ Real.pi/2 := by rw [hβ]; linarith
  have hS : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
  have hC : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβp⟩
  have hSC := Real.sin_sq_add_cos_sq β
  have hC1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have htan : β * Real.cos β ≤ Real.sin β := by
    rcases hβp.lt_or_eq with h | h
    · have h1 := Real.le_tan hβ0.le h
      have hcp : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hcp] at h1
    · rw [h]; simp
  generalize hSd : Real.sin β = S at *
  generalize hCd : Real.cos β = C at *
  set Q := 1 + α^2*S^2 with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith [mul_pos (pow_pos hα 2) (pow_pos hS 2)]
  have hQ0 : 0 < Q := by linarith
  set p := C/Q with hp
  have hp0 : 0 ≤ p := div_nonneg hC hQ0.le
  have hpC : p ≤ C := div_le_self hC hQ1
  -- arctan z ≥ z/(1+z²)
  have hat : 2*S/Q ≤ ff α l := by
    have hz : 0 ≤ α*S := by positivity
    have h1 : α*S/(1+(α*S)^2) ≤ Real.arctan (α*S) := by
      have hmono : MonotoneOn (fun z : ℝ => Real.arctan z - z/(1+z^2)) (Ici 0) := by
        have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => Real.arctan z - z/(1+z^2)) (2*z^2/(1+z^2)^2) z := by
          intro z
          have hz : (1+z^2) ≠ 0 := by positivity
          have h2 : HasDerivAt (fun z : ℝ => 1+z^2) (2*z) z := by
            simpa using ((hasDerivAt_id z).pow 2).const_add 1
          refine ((Real.hasDerivAt_arctan z).sub ((hasDerivAt_id z).div h2 hz)).congr_deriv ?_
          simp only [id]; field_simp; ring
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun z _ => (hd z).continuousAt.continuousWithinAt)
          (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun z _ => ?_)
        rw [(hd z).deriv]; positivity
      have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
      simp at this; linarith
    unfold ff
    rw [← hβ, hSd]
    calc 2*S/Q = 2/α * (α*S/(1+(α*S)^2)) := by rw [hQ, mul_pow]; field_simp
      _ ≤ _ := by gcongr
  have hfpl : p * l ≤ 2*S/Q := by
    rw [hp, hl2, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hQ0.le
  have hm2 : ff α l - p*l ≤ m * (ff α l - p*l) := by nlinarith
  have hpI : p * (Δ^2/l) ≤ p * I := mul_le_mul_of_nonneg_left hI hp0
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : 0 ≤ p * (Δ^2/l) := by positivity
    nlinarith
  · -- reflected tangents
    have hp1 : p ≤ 1 := hpC.trans hC1
    set A := Real.arccos p with hA
    have hcA : Real.cos A = p := Real.cos_arccos (by linarith) hp1
    have hA2 : A ≤ Real.pi/2 := Real.arccos_le_pi_div_two.2 hp0
    have hA0 : 0 ≤ A := Real.arccos_nonneg p
    have hβA : β ≤ A := by
      by_contra hcon
      push Not at hcon
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hA0 (by linarith [Real.pi_pos]) hcon
      rw [hcA, hCd] at this; linarith
    have hΔ : (2*A)^2 ≤ Δ^2 := by
      by_contra hcon
      push Not at hcon
      have h3 : |Δ| < 2*A := by
        have := abs_lt_of_sq_lt_sq hcon (by linarith)
        exact this
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg Δ) (by linarith) h3
      rw [Real.cos_abs, h1, Real.cos_two_mul, hcA] at this
      linarith
    -- sin β (A² - β²) ≥ 2β (cos β - cos A)
    have hg : 2*β*(C - p) ≤ S*(A^2-β^2) := by
      have hd : ∀ z, HasDerivAt (fun z => S*(z^2-β^2) + 2*β*(Real.cos z - C))
          (2*z*S - 2*β*Real.sin z) z := by
        intro z
        have h3 : HasDerivAt (fun z : ℝ => z^2-β^2) (2*z) z := by
          simpa using ((hasDerivAt_id z).pow 2).sub_const (β^2)
        exact ((h3.const_mul S).add (((Real.hasDerivAt_cos z).sub_const C).const_mul (2*β))).congr_deriv
          (by ring)
      have hmono : MonotoneOn (fun z => S*(z^2-β^2) + 2*β*(Real.cos z - C)) (Icc β A) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ => (hd z).continuousAt.continuousWithinAt)
          (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
        rw [interior_Icc] at hz
        rw [(hd z).deriv]
        -- β sin z ≤ z sin β by concavity
        have hz0 : 0 < z := hβ0.trans hz.1
        have hc : (1-β/z) • Real.sin 0 + (β/z) • Real.sin z ≤
            Real.sin ((1-β/z) • (0:ℝ) + (β/z) • z) := strictConcaveOn_sin_Icc.concaveOn.2
          ⟨le_rfl, Real.pi_pos.le⟩ ⟨hz0.le, by linarith [hz.2, Real.pi_pos]⟩ (by
            rw [sub_nonneg, div_le_one hz0]; exact hz.1.le) (by positivity) (by ring)
        have e : β/z*z = β := by field_simp
        simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add, e, hSd] at hc
        rw [div_mul_eq_mul_div, div_le_iff₀ hz0] at hc
        linarith
      have := hmono ⟨le_rfl, hβA⟩ ⟨hβA, le_rfl⟩ hβA
      simp only [hCd, hcA, sub_self, mul_zero, add_zero] at this
      linarith
    have hCp : C - p = p * (α^2*S^2) := by rw [hp, hQ]; field_simp; ring
    -- A² - β² ≥ 2 β p α² S
    have hg2 : 2*β*(p*(α^2*S)) ≤ A^2-β^2 := by
      rw [hCp] at hg
      have : S*(2*β*(p*(α^2*S))) ≤ S*(A^2-β^2) := by linarith
      exact le_of_mul_le_mul_left this hS
    have hg3 : 4*α^2*S*p ≤ (2*A)^2/l - l := by
      rw [hl2, le_sub_iff_add_le, le_div_iff₀ (by linarith)]
      linarith
    have h3 : p * (4*α^2*S*p) ≤ p * ((2*A)^2/l - l) := mul_le_mul_of_nonneg_left hg3 hp0
    have h4 : p * ((2*A)^2/l) ≤ p * (Δ^2/l) := by gcongr
    have h5 : 4*(-(S/2)/Q - α^2*S*C^2/Q^2) = -(2*S/Q) - p*(4*α^2*S*p) := by
      rw [hp]; field_simp; ring
    rw [h5] at h2
    nlinarith

lemma ff_l (α l : ℝ) (hα : 0 < α) :
    HasDerivAt (ff α) (Real.cos (l/2)/(1+α^2*Real.sin (l/2)^2)) l := by
  have h1 : HasDerivAt (fun l : ℝ => l/2) (1/2) l := (hasDerivAt_id l).div_const 2
  refine (((h1.sin.const_mul α).arctan).const_mul (2/α)).congr_deriv ?_
  have : 1 + (α*Real.sin (l/2))^2 ≠ 0 := by positivity
  have : 1 + α^2*Real.sin (l/2)^2 ≠ 0 := by positivity
  rw [mul_pow]; field_simp

lemma ff_ll (α l : ℝ) :
    HasDerivAt (fun l => Real.cos (l/2)/(1+α^2*Real.sin (l/2)^2))
      (-(Real.sin (l/2)/2)/(1+α^2*Real.sin (l/2)^2)
          - α^2*Real.sin (l/2)*Real.cos (l/2)^2/(1+α^2*Real.sin (l/2)^2)^2) l := by
  have h1 : HasDerivAt (fun l : ℝ => l/2) (1/2) l := (hasDerivAt_id l).div_const 2
  have hq : 1 + α^2*Real.sin (l/2)^2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun l => 1+α^2*Real.sin (l/2)^2)
      (α^2*(2*Real.sin (l/2)*(Real.cos (l/2)*(1/2)))) l :=
    (((h1.sin.pow 2).const_mul (α^2)).const_add 1).congr_deriv (by simp)
  refine (h1.cos.div h2 hq).congr_deriv ?_
  field_simp

lemma ff_t {A : ℝ} (hA : 0 < A) (l t : ℝ) :
    HasDerivAt (fun t => ff (A*Real.exp (-t)) l)
      (ff (A*Real.exp (-t)) l - 2*Real.sin (l/2)/(1+(A*Real.exp (-t))^2*Real.sin (l/2)^2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => A*Real.exp (-t)) (-(A*Real.exp (-t))) t := by
    refine ((hasDerivAt_neg t).exp.const_mul A).congr_deriv (by ring)
  have h0 : A*Real.exp (-t) ≠ 0 := by positivity
  unfold ff
  have h2 : HasDerivAt (fun t => 2/(A*Real.exp (-t))) (2/(A*Real.exp (-t))) t :=
    ((hasDerivAt_const t (2:ℝ)).div h1 h0).congr_deriv (by field_simp; ring)
  refine (h2.mul ((h1.mul_const (Real.sin (l/2))).arctan)).congr_deriv ?_
  generalize A*Real.exp (-t) = α at *
  have : 1 + (α*Real.sin (l/2))^2 ≠ 0 := by positivity
  have : 1 + α^2*Real.sin (l/2)^2 ≠ 0 := by positivity
  rw [mul_pow]; field_simp; ring
end


lemma second_deriv_nonneg {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x) (hc : ContinuousAt f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra hn
  push Not at hn
  have hM := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h, hM] with y h1 h2 using le_antisymm h2 h1
  have h3 := he.deriv.deriv_eq
  simp at h3
  linarith

lemma left_deriv_nonpos' {f : ℝ → ℝ} {t f' : ℝ} (hf : HasDerivAt f f' t)
    (h : ∀ᶠ u in 𝓝[<] t, f t ≤ f u) : f' ≤ 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (by simp)).1
    (hf.hasDerivWithinAt (s := Iio t))
  refine le_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with u hu hu2
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [mem_Iio.1 hu2])

lemma hcomp {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f (g x)) (f'*g') x := hf.comp x hg

lemma alg1 {a b cx sx cy sy kx ky d p fll : ℝ} (hx : cx^2+sx^2=1) (hy : cy^2+sy^2=1)
    (hk : cy*cx+sy*sx = 1)
    (h : 0 ≤ 2*((cy+(-1)*cx)^2 + a*(-sy*ky+(-1)^2*sx*kx)) +
      2*((sy+(-1)*sx)^2 + b*(cy*ky-(-1)^2*cx*kx)) - 2*((p*(1+(-1)))^2 + d*(fll*(1+(-1))*(1+(-1))))) :
    0 ≤ a*(-sy*ky+sx*kx) + b*(cy*ky-cx*kx) := by
  have e : 2*((cy+(-1)*cx)^2 + a*(-sy*ky+(-1)^2*sx*kx)) +
      2*((sy+(-1)*sx)^2 + b*(cy*ky-(-1)^2*cx*kx)) - 2*((p*(1+(-1)))^2 + d*(fll*(1+(-1))*(1+(-1))))
      = 2*((cy^2+sy^2)+(cx^2+sx^2)-2*(cy*cx+sy*sx)) + 2*(a*(-sy*ky+sx*kx) + b*(cy*ky-cx*kx)) := by ring
  rw [e, hx, hy, hk] at h
  linarith

lemma alg2 {a b cx sx cy sy kx ky d p fll : ℝ} (hx : cx^2+sx^2=1) (hy : cy^2+sy^2=1)
    (hk : cy*cx+sy*sx = 2*p^2-1)
    (h : 0 ≤ 2*((cy+1*cx)^2 + a*(-sy*ky+1^2*sx*kx)) +
      2*((sy+1*sx)^2 + b*(cy*ky-1^2*cx*kx)) - 2*((p*(1+1))^2 + d*(fll*(1+1)*(1+1)))) :
    4*fll*d ≤ a*(-sy*ky+sx*kx) + b*(cy*ky-cx*kx) := by
  have e : 2*((cy+1*cx)^2 + a*(-sy*ky+1^2*sx*kx)) +
      2*((sy+1*sx)^2 + b*(cy*ky-1^2*cx*kx)) - 2*((p*(1+1))^2 + d*(fll*(1+1)*(1+1)))
      = 2*((cy^2+sy^2)+(cx^2+sx^2)+2*(cy*cx+sy*sx)) + 2*(a*(-sy*ky+sx*kx) + b*(cy*ky-cx*kx))
        - 8*p^2 - 8*(fll*d) := by ring
  rw [e, hx, hy, hk] at h
  linarith

lemma alg3 {J d p w f S M lam Z0 : ℝ} (hd : 0 < d) (hdd : d = f + Z0) (hZ : Z0 < 0) (hM : M < lam)
    (e5 : J + d*p*w + M*d^2 ≤ d*(f - S + lam*Z0)) (e6 : 0 ≤ J/d + p*w + M*f - (f-S)) : False := by
  have h1 := mul_nonneg hd.le e6
  have h2 : d*(J/d + p*w + M*f - (f-S)) = J + d*p*w + M*f*d - d*(f-S) := by field_simp
  rw [h2] at h1
  have h3 : M*d^2 = M*f*d + d*(M*Z0) := by rw [hdd]; ring
  have h4 : d*(f - S + lam*Z0) = d*(f-S) + d*(lam*Z0) := by ring
  have h5 : 0 < d*((M - lam)*Z0) := mul_pos hd (mul_pos_of_neg_of_neg (by linarith) hZ)
  have h6 : d*((M-lam)*Z0) = d*(M*Z0) - d*(lam*Z0) := by ring
  linarith

lemma alg4 {a b cx sx cy sy kx ky d p Wx Wy M X1 X0 Y1 Y0 v : ℝ} (ha : a = X1 - X0) (hb : b = Y1-Y0)
    (hab : a^2+b^2 = d^2) (hTx : a*cx+b*sx = d*p) (hTy : a*cy+b*sy = d*p) :
    a*(-ky*sy + Wy*cy + M*X1 - (-kx*sx + Wx*cx + M*X0)) +
      b*(ky*cy + Wy*sy + M*Y1 - v - (kx*cx + Wx*sx + M*Y0 - v))
      = a*(-sy*ky+sx*kx) + b*(cy*ky-cx*kx) + d*p*(Wy-Wx) + M*d^2 := by
  have : a*(-ky*sy + Wy*cy + M*X1 - (-kx*sx + Wx*cx + M*X0)) +
      b*(ky*cy + Wy*sy + M*Y1 - v - (kx*cx + Wx*sx + M*Y0 - v))
      = a*(-sy*ky+sx*kx) + b*(cy*ky-cx*kx) + Wy*(a*cy+b*sy) - Wx*(a*cx+b*sx)
        + M*(a*(X1-X0)+b*(Y1-Y0)) := by ring
  rw [this, hTx, hTy, ← ha, ← hb, ← hab]; ring

section
variable {T K : ℝ} {u ux W θ : ℝ → ℝ → ℝ} {m : ℝ → ℝ}

lemma cs_W (h : Flow T u ux W θ m) {t : ℝ} (ht : t ∈ Ioo 0 T) {x l : ℝ} (hl : 0 < l) :
    (θ t (x+l) - θ t x)^2/l ≤ W t (x+l) - W t x + m t * l := by
  set k := (θ t (x+l) - θ t x)/l with hk
  have hd : ∀ r, HasDerivAt (fun r => W t r + m t * r - 2*k*θ t r + k^2*r) ((u t r - k)^2) r := by
    intro r
    refine ((((h.W_x t ht r).add ((hasDerivAt_id r).const_mul (m t))).sub
      ((h.θ_x t ht r).const_mul (2*k))).add ((hasDerivAt_id r).const_mul (k^2))).congr_deriv ?_
    ring
  have mono : Monotone (fun r => W t r + m t * r - 2*k*θ t r + k^2*r) :=
    monotone_of_deriv_nonneg (fun r => (hd r).differentiableAt) (fun r => by rw [(hd r).deriv]; positivity)
  have h1 := mono (show x ≤ x + l by linarith)
  have h2 : k * l = θ t (x+l) - θ t x := by rw [hk]; field_simp
  have h3 : (θ t (x+l) - θ t x)^2/l = k^2*l := by rw [hk]; field_simp
  rw [h3]
  simp only at h1
  have h4 : θ t (x+l) = θ t x + k*l := by linarith
  rw [h4] at h1
  nlinarith

lemma cos_dichotomy {D1 D2 cx sx cy sy d p : ℝ} (hd : 0 < d) (h : D1^2+D2^2 = d^2)
    (hx : cx^2+sx^2=1) (hy : cy^2+sy^2=1) (h1 : D1*cx+D2*sx = d*p) (h2 : D1*cy+D2*sy = d*p) :
    cy*cx+sy*sx = 1 ∨ cy*cx+sy*sx = 2*p^2-1 := by
  have e1 : (D1*sx-D2*cx)^2 = d^2*(1-p^2) := by
    have : (D1*sx-D2*cx)^2 = (D1^2+D2^2)*(cx^2+sx^2) - (D1*cx+D2*sx)^2 := by ring
    rw [this, h, hx, h1]; ring
  have e2 : (D1*sy-D2*cy)^2 = d^2*(1-p^2) := by
    have : (D1*sy-D2*cy)^2 = (D1^2+D2^2)*(cy^2+sy^2) - (D1*cy+D2*sy)^2 := by ring
    rw [this, h, hy, h2]; ring
  have e3 : d^2*(cy*cx+sy*sx) = (d*p)*(d*p) + (D1*sx-D2*cx)*(D1*sy-D2*cy) := by
    rw [← h]; nth_rewrite 1 [← h1]; rw [← h2]; ring
  have hd2 : d^2 ≠ 0 := by positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e1.trans e2.symm) with e | e
  · left
    apply mul_left_cancel₀ hd2
    rw [e3, e, ← sq (D1*sy-D2*cy), e2]; ring
  · right
    apply mul_left_cancel₀ hd2
    rw [e3, e, neg_mul, ← sq (D1*sy-D2*cy), e2]; ring

lemma time_ineq (h : FlowB T u ux W θ m K) {A0 : ℝ} (hA0 : 0 < A0) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {x l Z0 lam t1 : ℝ} (hd2 : dsq θ t x (x+l) = (ff (A0*Real.exp (-t)) l + Z0)^2)
    (hpos : 0 < ff (A0*Real.exp (-t)) l + Z0) (ht1 : t1 < t) (htime : ∀ s ∈ Ioo t1 t,
      ff (A0*Real.exp (-s)) l + Real.exp (lam*(s-t)) * Z0 ≤ Real.sqrt (dsq θ s x (x+l))) :
    (XF θ t (x+l) - XF θ t x)*(-u t (x+l)*Real.sin (θ t (x+l)) + W t (x+l)*Real.cos (θ t (x+l))
        + m t*XF θ t (x+l) - (-u t x*Real.sin (θ t x) + W t x*Real.cos (θ t x) + m t*XF θ t x)) +
      (YF θ t (x+l) - YF θ t x)*(u t (x+l)*Real.cos (θ t (x+l)) + W t (x+l)*Real.sin (θ t (x+l))
        + m t*YF θ t (x+l) - u t 0
        - (u t x*Real.cos (θ t x) + W t x*Real.sin (θ t x) + m t*YF θ t x - u t 0))
      ≤ (ff (A0*Real.exp (-t)) l + Z0) * (ff (A0*Real.exp (-t)) l
        - 2*Real.sin (l/2)/(1+(A0*Real.exp (-t))^2*Real.sin (l/2)^2) + lam*Z0) := by
  have hdn : ∀ s a b, 0 ≤ dsq θ s a b := fun s a b => by unfold dsq; positivity
  have tX := (XF_t h ht (x+l)).fun_sub (XF_t h ht x)
  have tY := (YF_t h ht (x+l)).fun_sub (YF_t h ht x)
  have tf := (ff_t hA0 l t)
  have te : HasDerivAt (fun s => Real.exp (lam*(s-t)) * Z0) (lam*Z0) t := by
    have h1 : HasDerivAt (fun s => lam*(s-t)) lam t := by
      simpa using ((hasDerivAt_id t).sub_const t).const_mul lam
    refine (h1.exp.mul_const Z0).congr_deriv ?_
    simp
  have tg := tf.fun_add te
  have tk := ((tX.fun_pow 2).fun_add (tY.fun_pow 2)).fun_sub (tg.fun_pow 2)
  have hev : ∀ᶠ s in 𝓝[<] t, 0 < ff (A0*Real.exp (-s)) l + Real.exp (lam*(s-t)) * Z0 := by
    refine (tg.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simpa using hpos
  have tn := left_deriv_nonpos' tk (by
    filter_upwards [hev, Ioo_mem_nhdsLT ht1] with s h1 h2
    have h3 := pow_le_pow_left₀ h1.le (htime s h2) 2
    rw [Real.sq_sqrt (hdn _ _ _)] at h3
    have e0 : dsq θ t x (x+l) - (ff (A0*Real.exp (-t)) l + Real.exp (lam*(t-t))*Z0)^2 = 0 := by
      rw [hd2]; simp
    exact le_trans (le_of_eq e0) (sub_nonneg.2 h3))
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at tn
  linarith

set_option maxHeartbeats 1000000 in
-- long computation
/-- No negative interior minimum of (chord − comparison) can occur. -/
lemma core (h : FlowB T u ux W θ m K) {A0 : ℝ} (hA0 : 0 < A0) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {x l Z0 lam t1 : ℝ} (hl : 0 < l) (hlp : l ≤ Real.pi) (hlam : K < lam) (hZ : Z0 < 0)
    (hd : Real.sqrt (dsq θ t x (x+l)) = ff (A0*Real.exp (-t)) l + Z0)
    (hpos : 0 < ff (A0*Real.exp (-t)) l + Z0)
    (hmin : ∀ x' l', l' ∈ Icc 0 (2*Real.pi) →
      ff (A0*Real.exp (-t)) l' + Z0 ≤ Real.sqrt (dsq θ t x' (x'+l')))
    (ht1 : t1 < t) (htime : ∀ s ∈ Ioo t1 t,
      ff (A0*Real.exp (-s)) l + Real.exp (lam*(s-t)) * Z0 ≤ Real.sqrt (dsq θ s x (x+l))) : False := by
  set α := A0*Real.exp (-t) with hα
  have hα0 : 0 < α := by positivity
  set d := ff α l + Z0 with hdd
  have hdn : ∀ s a b, 0 ≤ dsq θ s a b := fun s a b => by unfold dsq; positivity
  have hd2 : dsq θ t x (x+l) = d^2 := by rw [← hd, Real.sq_sqrt (hdn _ _ _)]
  have hpi := Real.pi_pos
  -- one-parameter families
  let P : ℝ → ℝ := fun l => Real.cos (l/2)/(1+α^2*Real.sin (l/2)^2)
  let D1 : ℝ → ℝ → ℝ := fun σ e => XF θ t (x+l+e) - XF θ t (x-σ*e)
  let D2 : ℝ → ℝ → ℝ := fun σ e => YF θ t (x+l+e) - YF θ t (x-σ*e)
  let g : ℝ → ℝ → ℝ := fun σ e => (D1 σ e)^2 + (D2 σ e)^2 - (ff α (l+(1+σ)*e) + Z0)^2
  let g1 : ℝ → ℝ → ℝ := fun σ e =>
    2*(D1 σ e)*(Real.cos (θ t (x+l+e)) + σ*Real.cos (θ t (x-σ*e))) +
    2*(D2 σ e)*(Real.sin (θ t (x+l+e)) + σ*Real.sin (θ t (x-σ*e))) -
    2*(ff α (l+(1+σ)*e) + Z0)*(P (l+(1+σ)*e)*(1+σ))
  have dy : ∀ e, HasDerivAt (fun e : ℝ => x+l+e) 1 e := fun e => (hasDerivAt_id e).const_add _
  have dx : ∀ σ e, HasDerivAt (fun e : ℝ => x-σ*e) (-σ) e := fun σ e => by
    simpa using ((hasDerivAt_id e).const_mul σ).const_sub x
  have dl : ∀ σ e, HasDerivAt (fun e : ℝ => l+(1+σ)*e) (1+σ) e := fun σ e => by
    simpa using ((hasDerivAt_id e).const_mul (1+σ)).const_add l
  have dD1 : ∀ σ e, HasDerivAt (D1 σ) (Real.cos (θ t (x+l+e)) + σ*Real.cos (θ t (x-σ*e))) e := by
    intro σ e
    refine ((hcomp (XF_x h.cont t (x+l+e)) (dy e)).sub
      (hcomp (XF_x h.cont t (x-σ*e)) (dx σ e))).congr_deriv ?_
    ring
  have dD2 : ∀ σ e, HasDerivAt (D2 σ) (Real.sin (θ t (x+l+e)) + σ*Real.sin (θ t (x-σ*e))) e := by
    intro σ e
    refine ((hcomp (YF_x h.cont t (x+l+e)) (dy e)).sub
      (hcomp (YF_x h.cont t (x-σ*e)) (dx σ e))).congr_deriv ?_
    ring
  have dF : ∀ σ e, HasDerivAt (fun e => ff α (l+(1+σ)*e) + Z0) (P (l+(1+σ)*e)*(1+σ)) e := fun σ e =>
    (hcomp (g := fun e => l+(1+σ)*e) (ff_l α (l+(1+σ)*e) hα0) (dl σ e)).add_const Z0
  have dg : ∀ σ e, HasDerivAt (g σ) (g1 σ e) e := by
    intro σ e
    refine ((((dD1 σ e).pow 2).add ((dD2 σ e).pow 2)).sub ((dF σ e).pow 2)).congr_deriv ?_
    simp only [g1]; push_cast; ring
  have ty : HasDerivAt (fun e => θ t (x+l+e)) (u t (x+l)) 0 := by
    have := hcomp (g := fun e => x+l+e) (h.θ_x t ht (x+l+0)) (dy 0)
    simpa using this
  have tx : ∀ σ, HasDerivAt (fun e => θ t (x-σ*e)) (-σ*u t x) 0 := fun σ => by
    have := hcomp (g := fun e => x-σ*e) (h.θ_x t ht (x-σ*0)) (dx σ 0)
    refine this.congr_deriv ?_
    simp; ring
  have dP : ∀ σ, HasDerivAt (fun e => P (l+(1+σ)*e)) ((-(Real.sin (l/2)/2)/(1+α^2*Real.sin (l/2)^2)
          - α^2*Real.sin (l/2)*Real.cos (l/2)^2/(1+α^2*Real.sin (l/2)^2)^2)*(1+σ)) 0 := fun σ => by
    have h0 := ff_ll α (l+(1+σ)*0)
    have := hcomp (g := fun e => l+(1+σ)*e) h0 (dl σ 0)
    refine this.congr_deriv ?_
    simp
  set fll := -(Real.sin (l/2)/2)/(1+α^2*Real.sin (l/2)^2)
          - α^2*Real.sin (l/2)*Real.cos (l/2)^2/(1+α^2*Real.sin (l/2)^2)^2 with hfll
  set p := Real.cos (l/2)/(1+α^2*Real.sin (l/2)^2) with hp
  set cy := Real.cos (θ t (x+l)) with hcy
  set sy := Real.sin (θ t (x+l)) with hsy
  set cx := Real.cos (θ t x) with hcx
  set sx := Real.sin (θ t x) with hsx
  set a := XF θ t (x+l) - XF θ t x with ha
  set b := YF θ t (x+l) - YF θ t x with hb
  set ky := u t (x+l) with hky
  set kx := u t x with hkx
  have hab : a^2+b^2 = d^2 := hd2
  have dg1 : ∀ σ, HasDerivAt (g1 σ) (2*((cy+σ*cx)^2 + a*(-sy*ky+σ^2*sx*kx)) +
      2*((sy+σ*sx)^2 + b*(cy*ky-σ^2*cx*kx)) - 2*((p*(1+σ))^2 + d*(fll*(1+σ)*(1+σ)))) 0 := by
    intro σ
    have e1 := ((dD1 σ 0).const_mul 2).mul (ty.cos.add ((tx σ).cos.const_mul σ))
    have e2 := ((dD2 σ 0).const_mul 2).mul (ty.sin.add ((tx σ).sin.const_mul σ))
    have e3 := ((dF σ 0).const_mul 2).mul ((dP σ).mul_const (1+σ))
    refine ((e1.add e2).sub e3).congr_deriv ?_
    simp only [D1, D2, P, mul_zero, add_zero, sub_zero, Pi.add_apply]
    rw [← hp, ← hcy, ← hsy, ← hcx, ← hsx, ← ha, ← hb, ← hdd]
    ring
  have hloc : ∀ σ, IsLocalMin (g σ) 0 := by
    intro σ
    have g0 : g σ 0 = 0 := by
      simp only [g, D1, D2, mul_zero, add_zero, sub_zero]
      rw [← ha, ← hb, ← hdd, hab, sub_self]
    have c1 : ∀ᶠ e in 𝓝 (0:ℝ), 0 < ff α (l+(1+σ)*e) + Z0 := by
      refine (dF σ 0).continuousAt.eventually (lt_mem_nhds ?_)
      simpa using hpos
    have c2 : ∀ᶠ e in 𝓝 (0:ℝ), l+(1+σ)*e ∈ Icc 0 (2*Real.pi) := by
      refine (dl σ 0).continuousAt.eventually (Icc_mem_nhds ?_ ?_)
      · simpa using hl
      · simp; linarith
    filter_upwards [c1, c2] with e h1 h2
    rw [g0]
    have h3 := hmin (x-σ*e) _ h2
    rw [show x-σ*e+(l+(1+σ)*e) = x+l+e by ring] at h3
    have h4 := pow_le_pow_left₀ h1.le h3 2
    rw [Real.sq_sqrt (hdn _ _ _)] at h4
    exact sub_nonneg.2 h4
  have first : ∀ σ, g1 σ 0 = 0 := fun σ => by
    rw [← (dg σ 0).deriv]; exact (hloc σ).deriv_eq_zero
  have second : ∀ σ, 0 ≤ 2*((cy+σ*cx)^2 + a*(-sy*ky+σ^2*sx*kx)) +
      2*((sy+σ*sx)^2 + b*(cy*ky-σ^2*cx*kx)) - 2*((p*(1+σ))^2 + d*(fll*(1+σ)*(1+σ))) := fun σ => by
    have := second_deriv_nonneg (hloc σ) (dg σ 0).continuousAt
    rw [show deriv (g σ) = g1 σ from funext fun e => (dg σ e).deriv, (dg1 σ).deriv] at this
    exact this
  have first' : ∀ σ, 2*a*(cy+σ*cx) + 2*b*(sy+σ*sx) - 2*d*(p*(1+σ)) = 0 := fun σ => by
    have := first σ
    simp only [g1, D1, D2, P, mul_zero, add_zero, sub_zero] at this
    exact this
  have f1 := first' 1
  have f2 := first' (-1)
  have s1 := second 1
  have s2 := second (-1)
  have hTx : a*cx+b*sx = d*p := by linarith
  have hTy : a*cy+b*sy = d*p := by linarith
  have ux1 : cx^2+sx^2 = 1 := Real.cos_sq_add_sin_sq _
  have uy1 : cy^2+sy^2 = 1 := Real.cos_sq_add_sin_sq _
  have dich := cos_dichotomy hpos hab ux1 uy1 hTx hTy
  have hcosΔ : Real.cos (θ t (x+l) - θ t x) = cy*cx+sy*sx := Real.cos_sub _ _
  set J' := a*(-sy*ky+sx*kx) + b*(cy*ky-cx*kx) with hJ'
  have tn := time_ineq h hA0 ht (x := x) (l := l) (lam := lam) (Z0 := Z0) hd2 hpos ht1 htime
  rw [← ha, ← hb, ← hα, ← hdd, ← hcy, ← hsy, ← hcx, ← hsx, ← hky, ← hkx] at tn
  set S := 2*Real.sin (l/2)/(1+α^2*Real.sin (l/2)^2) with hS
  have hm1 := h.m_one t ht
  have hm2 := h.m_bd t ht
  have csw := cs_W h.toFlow ht (x := x) hl
  have hkey := key_ineq (J := J'/d) hα0 hl hlp hm1 csw (by
    rw [hcosΔ, ← hp, ← hfll]
    rcases dich with hk | hk
    · left
      exact ⟨hk, div_nonneg (alg1 ux1 uy1 hk s2) hpos.le⟩
    · right
      refine ⟨hk, ?_⟩
      rw [le_div_iff₀ hpos]
      exact alg2 ux1 uy1 hk s1)
  rw [← hp, ← hS] at hkey
  rw [alg4 ha hb hab hTx hTy] at tn
  refine alg3 hpos hdd hZ (hm2.trans_lt hlam) tn ?_
  rw [add_sub_cancel_right] at hkey
  exact hkey

end


section
variable {T K : ℝ} {u ux W θ : ℝ → ℝ → ℝ} {m : ℝ → ℝ}

lemma dsq_nonneg (t a b : ℝ) : 0 ≤ dsq θ t a b := by unfold dsq; positivity

lemma dsq_per (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ico 0 T) (l : ℝ) :
    Function.Periodic (fun x => dsq θ t x (x+l)) (2*Real.pi) := by
  intro x
  show dsq θ t (x+2*Real.pi) (x+2*Real.pi+l) = dsq θ t x (x+l)
  unfold dsq
  rw [show x+2*Real.pi+l = (x+l)+2*Real.pi by ring, XF_per h ht, XF_per h ht, YF_per h, YF_per h]

lemma dsq_flip (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ico 0 T) (x l : ℝ) :
    dsq θ t (x+l) (x+l+(2*Real.pi-l)) = dsq θ t x (x+l) := by
  unfold dsq
  rw [show x+l+(2*Real.pi-l) = x+2*Real.pi by ring, XF_per h ht, YF_per h]; ring

lemma θ_lip (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ioo 0 T) (x r : ℝ) :
    |θ t (x+r) - θ t x| ≤ K * |r| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := θ t) (f' := u t) (s := univ) (C := K)
    (fun x _ => (h.θ_x t ht x).hasDerivWithinAt) (fun x _ => h.u_bd t ht x) convex_univ
    (mem_univ x) (mem_univ (x+r))
  simpa using this

lemma le_sqrt_dsq (t a b φ : ℝ) :
    (XF θ t b - XF θ t a)*Real.cos φ + (YF θ t b - YF θ t a)*Real.sin φ ≤ Real.sqrt (dsq θ t a b) := by
  apply Real.le_sqrt_of_sq_le
  unfold dsq
  have := Real.sin_sq_add_cos_sq φ
  set c := Real.cos φ
  set s := Real.sin φ
  set D1 := XF θ t b - XF θ t a
  set D2 := YF θ t b - YF θ t a
  have e : D1^2+D2^2 = (D1*c+D2*s)^2 + (D1*s-D2*c)^2 := by
    calc D1^2+D2^2 = (D1^2+D2^2)*(s^2+c^2) := by rw [this, mul_one]
      _ = _ := by ring
  rw [e]; nlinarith [sq_nonneg (D1*s-D2*c)]

lemma short_chord (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) {l : ℝ}
    (hl : 0 ≤ l) (hK : K*l ≤ 1) : l/2 ≤ Real.sqrt (dsq θ t x (x+l)) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (h.u_bd t ht x)
  refine le_trans ?_ (le_sqrt_dsq t x (x+l) (θ t x))
  have hd : ∀ r, HasDerivAt (fun r => (XF θ t (x+r) - XF θ t x)*Real.cos (θ t x)
      + (YF θ t (x+r) - YF θ t x)*Real.sin (θ t x) - r/2) (Real.cos (θ t (x+r) - θ t x) - 1/2) r := by
    intro r
    have h1 := hcomp (g := fun r => x+r) (XF_x h.cont t (x+r)) ((hasDerivAt_id r).const_add x)
    have h2 := hcomp (g := fun r => x+r) (YF_x h.cont t (x+r)) ((hasDerivAt_id r).const_add x)
    refine ((((h1.sub_const _).mul_const _).add ((h2.sub_const _).mul_const _)).sub
      ((hasDerivAt_id r).div_const 2)).congr_deriv ?_
    rw [Real.cos_sub]; ring
  have mono : MonotoneOn (fun r => (XF θ t (x+r) - XF θ t x)*Real.cos (θ t x)
      + (YF θ t (x+r) - YF θ t x)*Real.sin (θ t x) - r/2) (Icc 0 l) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
    rw [interior_Icc] at hr
    rw [(hd r).deriv]
    have h1 := θ_lip h ht x r
    rw [abs_of_pos hr.1] at h1
    have h2 : |θ t (x+r) - θ t x| ≤ 1 := h1.trans (le_trans (by gcongr; exact hr.2.le) hK)
    have h3 := Real.one_sub_sq_div_two_le_cos (x := θ t (x+r) - θ t x)
    have h4 : (θ t (x+r) - θ t x)^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
    linarith
  have := mono ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
  simp only [add_zero, sub_self, zero_mul, zero_div] at this
  linarith

lemma ff_pos {α l : ℝ} (hα : 0 < α) (hl : l ∈ Ioo 0 (2*Real.pi)) : 0 < ff α l := by
  have h1 : 0 < Real.sin (l/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hl.1]) (by linarith [hl.2])
  have := Real.arctan_pos.2 (mul_pos hα h1)
  unfold ff; positivity

lemma ff_zero (α : ℝ) : ff α 0 = 0 ∧ ff α (2*Real.pi) = 0 := by
  constructor
  · simp [ff]
  · unfold ff; rw [show 2*Real.pi/2 = Real.pi by ring]; simp

lemma ff_symm (α l : ℝ) : ff α (2*Real.pi-l) = ff α l := by
  unfold ff; rw [show (2*Real.pi-l)/2 = Real.pi - l/2 by ring, Real.sin_pi_sub]

noncomputable def GG (θ : ℝ → ℝ → ℝ) (A0 t x l : ℝ) : ℝ :=
  Real.sqrt (dsq θ t x (x+l)) - ff (A0*Real.exp (-t)) l

lemma GG_cont (hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2) {A0 : ℝ} (hA0 : 0 < A0) :
    Continuous fun p : ℝ × ℝ × ℝ => GG θ A0 p.1 p.2.1 p.2.2 := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => XF θ p.1 (p.2.1+p.2.2) :=
    (XF_cont hc).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1+p.2.2)) (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => XF θ p.1 (p.2.1) :=
    (XF_cont hc).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)
  have h3 : Continuous fun p : ℝ × ℝ × ℝ => YF θ p.1 (p.2.1+p.2.2) :=
    (YF_cont hc).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1+p.2.2)) (by fun_prop)
  have h4 : Continuous fun p : ℝ × ℝ × ℝ => YF θ p.1 (p.2.1) :=
    (YF_cont hc).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)
  unfold GG dsq ff
  refine (((h1.sub h2).pow 2).add ((h3.sub h4).pow 2)).sqrt.sub ?_
  refine (continuous_const.div (by fun_prop) (fun p => by positivity)).mul ?_
  exact Real.continuous_arctan.comp (by fun_prop)

/-- The chord-arc estimate is preserved. -/
theorem chord (h : FlowB T u ux W θ m K) (hK0 : 0 ≤ K) {A0 : ℝ} (hA0 : 0 < A0)
    (h0 : ∀ x, ∀ l ∈ Icc 0 (2*Real.pi), ff A0 l ≤ Real.sqrt (dsq θ 0 x (x+l)))
    {T1 : ℝ} (hT0 : 0 ≤ T1) (hT1 : T1 < T) :
    ∀ t ∈ Icc 0 T1, ∀ x, ∀ l ∈ Icc 0 (2*Real.pi),
      ff (A0*Real.exp (-t)) l ≤ Real.sqrt (dsq θ t x (x+l)) := by
  have hpi := Real.pi_pos
  have hGc := GG_cont h.cont hA0
  let S : Set ℝ := {t | ∀ x, ∀ l ∈ Icc 0 (2*Real.pi), 0 ≤ GG θ A0 t x l}
  have hSc : IsClosed S := by
    have e : S = ⋂ x, ⋂ l, ⋂ (_ : l ∈ Icc 0 (2*Real.pi)), {t | 0 ≤ GG θ A0 t x l} := by
      ext t; simp only [S, mem_iInter, mem_ofPred_eq]
    rw [e]
    refine isClosed_iInter fun x => isClosed_iInter fun l => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (hGc.comp (f := fun t : ℝ => (t, x, l)) (by fun_prop))
  suffices H : Icc 0 T1 ⊆ S from fun t ht x l hl => sub_nonneg.1 (H ht x l hl)
  refine IsClosed.Icc_subset_of_forall_exists_gt (hSc.inter isClosed_Icc)
    (fun x l hl => by simpa [GG] using h0 x l hl) ?_
  rintro t1 ⟨ht1S, ht1⟩ y hy
  have ht1T : t1 ∈ Ico 0 T := ⟨ht1.1, ht1.2.trans hT1⟩
  set l0 := 1/(K+1) with hl0
  have hl00 : 0 < l0 := by positivity
  have hl01 : K*l0 ≤ 1 := by rw [hl0, mul_one_div, div_le_one (by linarith)]; linarith
  -- positivity near t1
  have hcd : Continuous fun p : ℝ × ℝ × ℝ => dsq θ p.1 p.2.1 (p.2.1+p.2.2) := by
    have h1 : Continuous fun p : ℝ × ℝ × ℝ => XF θ p.1 (p.2.1+p.2.2) :=
      (XF_cont h.cont).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1+p.2.2)) (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℝ × ℝ => XF θ p.1 (p.2.1) :=
      (XF_cont h.cont).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)
    have h3 : Continuous fun p : ℝ × ℝ × ℝ => YF θ p.1 (p.2.1+p.2.2) :=
      (YF_cont h.cont).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1+p.2.2)) (by fun_prop)
    have h4 : Continuous fun p : ℝ × ℝ × ℝ => YF θ p.1 (p.2.1) :=
      (YF_cont h.cont).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)
    unfold dsq
    exact ((h1.sub h2).pow 2).add ((h3.sub h4).pow 2)
  have hcomp : IsCompact (Icc (0:ℝ) (2*Real.pi) ×ˢ Icc l0 (2*Real.pi-l0)) :=
    isCompact_Icc.prod isCompact_Icc
  have hev : ∀ᶠ s in 𝓝 t1, ∀ p ∈ Icc (0:ℝ) (2*Real.pi) ×ˢ Icc l0 (2*Real.pi-l0),
      0 < dsq θ s p.1 (p.1+p.2) := by
    refine hcomp.eventually_forall_of_forall_eventually fun p hp => ?_
    refine (hcd.continuousAt (x := (t1, p))).eventually (lt_mem_nhds ?_)
    have hpl : p.2 ∈ Ioo 0 (2*Real.pi) := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have h1 := ht1S p.1 p.2 ⟨hpl.1.le, hpl.2.le⟩
    have h2 := ff_pos (α := A0*Real.exp (-t1)) (by positivity) hpl
    exact Real.sqrt_pos.1 (h2.trans_le (sub_nonneg.1 h1))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t2 := min (min y T1) (t1+e/2) with ht2
  have h12 : t1 < t2 := lt_min (lt_min hy ht1.2) (by linarith)
  have h2T : t2 ≤ T1 := (min_le_left _ _).trans (min_le_right _ _)
  have h2y : t2 ≤ y := (min_le_left _ _).trans (min_le_left _ _)
  have h2e : t2 ≤ t1+e/2 := min_le_right _ _
  have hIoo : ∀ t ∈ Ioc t1 t2, t ∈ Ioo 0 T := fun t ht =>
    ⟨ht1.1.trans_lt ht.1, (ht.2.trans h2T).trans_lt hT1⟩
  have hpos : ∀ t ∈ Ioc t1 t2, ∀ x, ∀ l ∈ Ioo 0 (2*Real.pi), 0 < Real.sqrt (dsq θ t x (x+l)) := by
    intro t ht x l hl
    have htI := hIoo t ht
    have htI' : t ∈ Ico 0 T := ⟨htI.1.le, htI.2⟩
    rcases lt_or_ge l l0 with h1 | h1
    · exact lt_of_lt_of_le (by linarith [hl.1]) (short_chord h htI x hl.1.le
        (le_trans (by gcongr) hl01))
    rcases lt_or_ge (2*Real.pi-l0) l with h2 | h2
    · rw [← dsq_flip h htI']
      have h3 : 0 < 2*Real.pi - l := by linarith [hl.2]
      exact lt_of_lt_of_le (by linarith) (short_chord h htI (x+l) h3.le
        (le_trans (mul_le_mul_of_nonneg_left (by linarith) hK0) hl01))
    · obtain ⟨x', hx', hxe⟩ := (dsq_per h htI' l).exists_mem_Ico₀ (by linarith) x
      rw [hxe, Real.sqrt_pos]
      refine hball ?_ (x', l) ⟨⟨hx'.1, hx'.2.le⟩, h1, h2⟩
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
      linarith [ht.2]
  refine ⟨t2, ?_, h12, h2y⟩
  by_contra hcon
  have hcon' : ∃ x, ∃ l ∈ Icc 0 (2*Real.pi), GG θ A0 t2 x l < 0 := by
    by_contra hh; push Not at hh; exact hcon hh
  obtain ⟨x0, l1, hl1, hneg⟩ := hcon'
  have hGper : ∀ s ∈ Ico 0 T, ∀ x l, ∃ x' ∈ Icc 0 (2*Real.pi), GG θ A0 s x l = GG θ A0 s x' l := by
    intro s hs x l
    obtain ⟨x', hx', hxe⟩ := (dsq_per h hs l).exists_mem_Ico₀ (by linarith) x
    exact ⟨x', ⟨hx'.1, hx'.2.le⟩, by unfold GG; rw [hxe]⟩
  have hIco : ∀ t ∈ Icc t1 t2, t ∈ Ico 0 T := fun t ht =>
    ⟨ht1.1.trans ht.1, (ht.2.trans h2T).trans_lt hT1⟩
  let V : ℝ × ℝ × ℝ → ℝ := fun p => Real.exp (-(K+1)*p.1) * GG θ A0 p.1 p.2.1 p.2.2
  have hVc : Continuous V := (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-(K+1)*p.1)).mul hGc
  obtain ⟨⟨t, x, l⟩, ⟨ht, hx, hl⟩, hVm⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    : IsCompact (Icc t1 t2 ×ˢ Icc (0:ℝ) (2*Real.pi) ×ˢ Icc (0:ℝ) (2*Real.pi))).exists_isMinOn
    ⟨(t1, 0, 0), ⟨le_rfl, h12.le⟩, ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩ hVc.continuousOn
  simp only at ht hx hl
  have hall : ∀ s ∈ Icc t1 t2, ∀ x', ∀ l' ∈ Icc 0 (2*Real.pi),
      Real.exp (-(K+1)*t) * GG θ A0 t x l ≤ Real.exp (-(K+1)*s) * GG θ A0 s x' l' := by
    intro s hs x' l' hl'
    obtain ⟨x'', hx'', e1⟩ := hGper s (hIco s hs) x' l'
    rw [e1]
    exact hVm (show (s, x'', l') ∈ Icc t1 t2 ×ˢ Icc (0:ℝ) (2*Real.pi) ×ˢ Icc (0:ℝ) (2*Real.pi)
      from ⟨hs, hx'', hl'⟩)
  have hZ : GG θ A0 t x l < 0 := by
    have h1 := hall t2 ⟨h12.le, le_rfl⟩ x0 l1 hl1
    have h2 := mul_neg_of_pos_of_neg (Real.exp_pos (-(K+1)*t2)) hneg
    have h3 := h1.trans_lt h2
    by_contra hh; push Not at hh
    exact absurd h3 (not_lt.2 (mul_nonneg (Real.exp_pos _).le hh))
  have htne : t1 < t := by
    rcases ht.1.eq_or_lt with h1 | h1
    · subst h1; exact absurd hZ (not_lt.2 (ht1S x l hl))
    · exact h1
  have hlI : l ∈ Ioo 0 (2*Real.pi) := by
    obtain ⟨z1, z2⟩ := ff_zero (A0*Real.exp (-t))
    constructor
    · rcases hl.1.eq_or_lt with h1 | h1
      · subst h1
        refine absurd hZ (not_lt.2 ?_); unfold GG; rw [z1, sub_zero]; exact Real.sqrt_nonneg _
      · exact h1
    · rcases hl.2.eq_or_lt with h1 | h1
      · subst h1
        refine absurd hZ (not_lt.2 ?_); unfold GG; rw [z2, sub_zero]; exact Real.sqrt_nonneg _
      · exact h1
  have htI : t ∈ Ioo 0 T := hIoo t ⟨htne, ht.2⟩
  -- main contradiction for a representative with `l ≤ π`
  have fin : ∀ x' l', 0 < l' → l' ≤ Real.pi → (∀ s ∈ Ico 0 T, GG θ A0 s x' l' = GG θ A0 s x l) →
      False := by
    intro x' l' h1 h2 h3
    have h4 := h3 t ⟨htI.1.le, htI.2⟩
    have hl' : l' ∈ Ioo 0 (2*Real.pi) := ⟨h1, by linarith⟩
    have h5 : Real.sqrt (dsq θ t x' (x'+l')) = ff (A0*Real.exp (-t)) l' + GG θ A0 t x l := by
      rw [← h4]; unfold GG; ring
    refine core h hA0 htI h1 h2 (lam := K+1) (by linarith) hZ h5 ?_ ?_ htne ?_
    · rw [← h5]; exact hpos t ⟨htne, ht.2⟩ x' l' hl'
    · intro x'' l'' hl''
      have := le_of_mul_le_mul_left (hall t ht x'' l'' hl'') (Real.exp_pos _)
      unfold GG at this ⊢; linarith
    · intro s hs
      have h6 := hall s ⟨hs.1.le, hs.2.le.trans ht.2⟩ x' l' ⟨h1.le, hl'.2.le⟩
      have h7 : Real.exp ((K+1)*(s-t)) * GG θ A0 t x l ≤ GG θ A0 s x' l' := by
        have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos ((K+1)*s)).le
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at h8
        rw [show (K+1)*s + -(K+1)*t = (K+1)*(s-t) by ring,
          show (K+1)*s + -(K+1)*s = 0 by ring, Real.exp_zero, one_mul] at h8
        exact h8
      have h9 : GG θ A0 s x' l' = Real.sqrt (dsq θ s x' (x'+l')) - ff (A0*Real.exp (-s)) l' := rfl
      linarith
  rcases le_or_gt l Real.pi with h1 | h1
  · exact fin x l hlI.1 h1 (fun _ _ => rfl)
  · refine fin (x+l) (2*Real.pi-l) (by linarith [hlI.2]) (by linarith) fun s hs => ?_
    unfold GG; rw [dsq_flip h hs, ff_symm]

lemma arctan_lower {z : ℝ} (hz : 0 ≤ z) : z - z^3/3 ≤ Real.arctan z := by
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => Real.arctan z - (z - z^3/3)) (z^4/(1+z^2)) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => z - z^3/3) (1 - z^2) z := by
      refine ((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 3).div_const 3)).congr_deriv ?_
      simp
    refine ((Real.hasDerivAt_arctan z).sub h1).congr_deriv ?_
    have : 1+z^2 ≠ 0 := by positivity
    field_simp; ring
  have mono : Monotone (fun z : ℝ => Real.arctan z - (z - z^3/3)) :=
    monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt) (fun z => by rw [(hd z).deriv]; positivity)
  have := mono hz
  simp at this; linarith

lemma ff_lower {α l : ℝ} (hα : 0 < α) (hl : 0 < l) (hl1 : l ≤ 1) :
    l - (1+2*α^2)*l^3/16 ≤ ff α l := by
  have h1 := Real.sin_gt_sub_cube (x := l/2) (by linarith)
  have h2 := Real.sin_lt (x := l/2) (by linarith)
  have h0 : 0 < Real.sin (l/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  set S := Real.sin (l/2)
  have h3 := arctan_lower (z := α*S) (by positivity)
  have h4 : 2/α*(α*S - (α*S)^3/3) ≤ ff α l := by unfold ff; gcongr
  have h5 : 2/α*(α*S - (α*S)^3/3) = 2*S - 2*α^2*S^3/3 := by field_simp
  have h6 : S^3 ≤ (l/2)^3 := pow_le_pow_left₀ h0.le h2.le 3
  have h7 : α^2*S^3 ≤ α^2*(l/2)^3 := by gcongr
  have h8 : 0 ≤ α^2*l^3 := by positivity
  nlinarith

set_option maxHeartbeats 1600000 in
-- long computation
/-- The chord-arc estimate bounds the curvature. -/
theorem curv_bound (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ioo 0 T) {α : ℝ} (hα : 0 < α)
    (hch : ∀ x, ∀ l ∈ Icc 0 (2*Real.pi), ff α l ≤ Real.sqrt (dsq θ t x (x+l))) (x : ℝ) :
    (u t x)^2 ≤ 6*(1+2*α^2) := by
  have hpi := Real.pi_gt_three
  set κ := u t x with hκ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (h.u_bd t ht x)
  -- quadratic control of the angle
  obtain ⟨L, hL0, r0, hr0, hu⟩ : ∃ L ≥ 0, ∃ r0 > 0, ∀ r, |r| < r0 → |u t (x+r) - κ| ≤ L*|r| := by
    have h1 := (h.u_x t ht x).isBigO_sub
    obtain ⟨L, hL, h2⟩ := h1.exists_nonneg
    obtain ⟨r0, hr0, h3⟩ := Metric.eventually_nhds_iff.1 h2.bound
    refine ⟨L, hL, r0, hr0, fun r hr => ?_⟩
    have := h3 (y := x+r) (by simpa [Real.dist_eq] using hr)
    simpa using this
  have hφ : ∀ r, |r| < r0 → |θ t (x+r) - θ t x - κ*r| ≤ L*r^2 := by
    intro r hr
    have hd : ∀ s ∈ uIcc 0 r, HasDerivWithinAt (fun s => θ t (x+s) - κ*s) (u t (x+s) - κ) (uIcc 0 r) s := by
      intro s _
      have h1 := hcomp (g := fun s => x+s) (h.θ_x t ht (x+s)) ((hasDerivAt_id s).const_add x)
      exact ((h1.sub ((hasDerivAt_id s).const_mul κ)).congr_deriv (by ring)).hasDerivWithinAt
    have hb : ∀ s ∈ uIcc 0 r, ‖u t (x+s) - κ‖ ≤ L*|r| := by
      intro s hs
      have hsr : |s| ≤ |r| := by simpa using abs_sub_left_of_mem_uIcc hs
      exact (hu s (hsr.trans_lt hr)).trans (by gcongr)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 r)
      left_mem_uIcc right_mem_uIcc
    simp only [add_zero, mul_zero, sub_zero, Real.norm_eq_abs] at this
    rw [show θ t (x+r) - θ t x - κ*r = θ t (x+r) - κ*r - θ t x by ring]
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc, ← sq, sq_abs]
  set c := Real.cos (θ t x) with hc
  set s := Real.sin (θ t x) with hs
  let DX : ℝ → ℝ := fun r => XF θ t (x+r) - XF θ t (x-r)
  let DY : ℝ → ℝ := fun r => YF θ t (x+r) - YF θ t (x-r)
  let f : ℝ → ℝ := fun r => θ t (x+r) - θ t x
  have dp : ∀ r, HasDerivAt (fun r : ℝ => x+r) 1 r := fun r => (hasDerivAt_id r).const_add x
  have dm : ∀ r, HasDerivAt (fun r : ℝ => x-r) (-1) r := fun r => (hasDerivAt_id r).const_sub x
  have dDX : ∀ r, HasDerivAt DX (Real.cos (θ t (x+r)) + Real.cos (θ t (x-r))) r := fun r =>
    ((hcomp (XF_x h.cont t (x+r)) (dp r)).sub (hcomp (XF_x h.cont t (x-r)) (dm r))).congr_deriv (by ring)
  have dDY : ∀ r, HasDerivAt DY (Real.sin (θ t (x+r)) + Real.sin (θ t (x-r))) r := fun r =>
    ((hcomp (YF_x h.cont t (x+r)) (dp r)).sub (hcomp (YF_x h.cont t (x-r)) (dm r))).congr_deriv (by ring)
  have fm : ∀ r, f (-r) = θ t (x-r) - θ t x := fun r => by simp only [f]; rw [← sub_eq_add_neg]
  have dA : ∀ r, HasDerivAt (fun r => DX r*c + DY r*s) (Real.cos (f r) + Real.cos (f (-r))) r := fun r => by
    refine (((dDX r).mul_const c).add ((dDY r).mul_const s)).congr_deriv ?_
    rw [fm]; simp only [f]; rw [Real.cos_sub, Real.cos_sub]; ring
  have dB : ∀ r, HasDerivAt (fun r => DY r*c - DX r*s) (Real.sin (f r) + Real.sin (f (-r))) r := fun r => by
    refine (((dDY r).mul_const c).sub ((dDX r).mul_const s)).congr_deriv ?_
    rw [fm]; simp only [f]; rw [Real.sin_sub, Real.sin_sub]; ring
  set h0 := min (min (r0/2) (1/(K+1))) (1/2) with hh0
  have hh00 : 0 < h0 := by positivity
  have hsmall : ∀ r, |r| ≤ h0 → |r| < r0 ∧ |f r| ≤ 1 ∧ |f r - κ*r| ≤ L*r^2 := by
    intro r hr
    have h1 : |r| < r0 := by
      have : h0 ≤ r0/2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    refine ⟨h1, ?_, hφ r h1⟩
    have h2 : |r| ≤ 1/(K+1) := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
    refine (θ_lip h ht x r).trans ?_
    calc K*|r| ≤ K*(1/(K+1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hcosb : ∀ r, |r| ≤ h0 → 0 ≤ Real.cos (f r) ∧ Real.cos (f r) ≤ 1 - κ^2*r^2/8 + L^2*r^4/4 := by
    intro r hr
    obtain ⟨-, h2, h3⟩ := hsmall r hr
    have h4 : (f r)^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
    have h5 := (abs_le.1 (Real.cos_bound h2))
    have h6 : |f r|^4 = (f r)^2*(f r)^2 := by rw [← sq_abs]; ring
    rw [h6] at h5
    have h7 : (f r - κ*r)^2 ≤ (L*r^2)^2 := by rw [← sq_abs]; gcongr
    have h8 : 0 ≤ (f r)^2 := sq_nonneg _
    have h9 : (f r)^2*(f r)^2 ≤ (f r)^2 := by nlinarith
    constructor
    · nlinarith [h5.1]
    · have : κ^2*r^2/2 - (L*r^2)^2 ≤ (f r)^2 := by nlinarith [sq_nonneg (2*f r - κ*r)]
      nlinarith [h5.2]
  have key : ∀ r, 0 < r → r ≤ h0 →
      κ^2 ≤ 6*(1+2*α^2) + 3*(4*L^2 + (κ^2+L^2)^2 + L^2)*r := by
    intro r hr hrh
    have hr1 : r ≤ 1/2 := hrh.trans (min_le_right _ _)
    have ab : ∀ z ∈ Icc 0 r, |z| ≤ h0 ∧ |-z| ≤ h0 := fun z hz => by
      rw [abs_neg, abs_of_nonneg hz.1]; exact ⟨hz.2.trans hrh, hz.2.trans hrh⟩
    -- A
    have A0 : 0 ≤ DX r*c + DY r*s := by
      have mono : MonotoneOn (fun r => DX r*c + DY r*s) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ => (dA z).continuousAt.continuousWithinAt)
          (fun z _ => (dA z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
        rw [interior_Icc] at hz
        rw [(dA z).deriv]
        have := ab z ⟨hz.1.le, hz.2.le⟩
        exact add_nonneg (hcosb _ this.1).1 (hcosb _ this.2).1
      have := mono ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
      simpa [DX, DY] using this
    have A1 : DX r*c + DY r*s ≤ 2*r - κ^2*r^3/12 + L^2*r^5/10 := by
      have dd : ∀ z, HasDerivAt (fun z : ℝ => 2*z - κ^2*z^3/12 + L^2*z^5/10 - (DX z*c + DY z*s))
          (2 - κ^2*z^2/4 + L^2*z^4/2 - (Real.cos (f z) + Real.cos (f (-z)))) z := fun z => by
        have p3 : HasDerivAt (fun z : ℝ => z^3) (3*z^2) z := by simpa using hasDerivAt_pow 3 z
        have p5 : HasDerivAt (fun z : ℝ => z^5) (5*z^4) z := by simpa using hasDerivAt_pow 5 z
        refine (((((hasDerivAt_id z).const_mul 2).sub ((p3.const_mul (κ^2)).div_const 12)).add
          ((p5.const_mul (L^2)).div_const 10)).sub (dA z)).congr_deriv ?_
        ring
      have mono : MonotoneOn (fun z : ℝ => 2*z - κ^2*z^3/12 + L^2*z^5/10 - (DX z*c + DY z*s)) (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ => (dd z).continuousAt.continuousWithinAt)
          (fun z _ => (dd z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
        rw [interior_Icc] at hz
        rw [(dd z).deriv]
        have := ab z ⟨hz.1.le, hz.2.le⟩
        have h1 := (hcosb _ this.1).2
        have h2 := (hcosb _ this.2).2
        rw [show (-z)^2 = z^2 by ring, show (-z)^4 = z^4 by ring] at h2
        linarith
      have := mono ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
      simp [DX, DY] at this
      simp only [DX, DY]; linarith
    -- B
    have B1 : |DY r*c - DX r*s| ≤ 2*L*r^3 := by
      have hb : ∀ z ∈ Icc 0 r, ‖Real.sin (f z) + Real.sin (f (-z))‖ ≤ 2*L*r^2 := by
        intro z hz
        have h0' := ab z hz
        have h1 := (hsmall _ h0'.1).2.2
        have h2 := (hsmall _ h0'.2).2.2
        have h3 : |Real.sin (f z) + Real.sin (f (-z))| ≤ |f z + f (-z)| := by
          have := Real.abs_sin_sub_sin_le (f z) (-f (-z))
          rwa [Real.sin_neg, sub_neg_eq_add, sub_neg_eq_add] at this
        have h4 : |f z + f (-z)| ≤ L*z^2 + L*z^2 := by
          have e : f z + f (-z) = (f z - κ*z) + (f (-z) - κ*(-z)) := by ring
          rw [e]; refine (abs_add_le _ _).trans (add_le_add h1 ?_)
          rwa [neg_sq] at h2
        have h5 : z^2 ≤ r^2 := pow_le_pow_left₀ hz.1 hz.2 2
        rw [Real.norm_eq_abs]
        nlinarith
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => DY r*c - DX r*s)
        (fun z _ => (dB z).hasDerivWithinAt) hb (convex_Icc 0 r) ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩
      simp only [DX, DY, add_zero, sub_zero, sub_self, zero_mul, Real.norm_eq_abs, abs_of_pos hr] at this
      refine this.trans (le_of_eq (by ring))
    have hdsq : dsq θ t (x-r) (x+r) = (DX r*c + DY r*s)^2 + (DY r*c - DX r*s)^2 := by
      have : s^2+c^2 = 1 := Real.sin_sq_add_cos_sq _
      calc _ = ((DX r)^2+(DY r)^2)*(s^2+c^2) := by rw [this, mul_one]; rfl
        _ = _ := by ring
    have h1 := hch (x-r) (2*r) ⟨by linarith, by linarith⟩
    rw [show x-r+2*r = x+r by ring] at h1
    have h2 := ff_lower hα (l := 2*r) (by linarith) (by linarith)
    have h3 := (h2.trans h1)
    have hB2 : (DY r*c - DX r*s)^2 ≤ (2*L*r^3)^2 := by rw [← sq_abs]; gcongr
    have hA2 : (DX r*c + DY r*s)^2 ≤ (2*r - κ^2*r^3/12 + L^2*r^5/10)^2 := by gcongr
    have hsq : (2*r)^2 - 2*(2*r)*((1+2*α^2)*(2*r)^3/16) ≤ dsq θ t (x-r) (x+r) := by
      set S := Real.sqrt (dsq θ t (x-r) (x+r)) with hS
      have hS0 : 0 ≤ S := Real.sqrt_nonneg _
      have e : dsq θ t (x-r) (x+r) = S^2 := (Real.sq_sqrt (dsq_nonneg _ _ _)).symm
      rw [e]
      -- S ≥ 2r - b ⇒ S² ≥ (2r)² - 2(2r) b
      nlinarith [sq_nonneg (S - 2*r)]
    rw [hdsq] at hsq
    have r2 : r^2 ≤ r := by nlinarith
    -- divide by r^4
    have e1 : (2*r - κ^2*r^3/12 + L^2*r^5/10)^2 ≤ 4*r^2 - κ^2*r^4/3 + r^4*((L^2 + (κ^2+L^2)^2)*r) := by
      have e2 : (2*r - κ^2*r^3/12 + L^2*r^5/10)^2 = 4*r^2 - κ^2*r^4/3 +
        r^4*((2/5*L^2)*r^2 + (L^2*r^2/10 - κ^2/12)^2*r^2) := by ring
      rw [e2]
      have e3 : (L^2*r^2/10 - κ^2/12)^2 ≤ (κ^2+L^2)^2 := by
        apply sq_le_sq'
        · nlinarith [sq_nonneg L, sq_nonneg κ, sq_nonneg (L*r)]
        · have : L^2*r^2 ≤ L^2*1 := by gcongr; nlinarith
          nlinarith [sq_nonneg L, sq_nonneg κ]
      have e4 : (2/5*L^2)*r^2 ≤ L^2*r := by
        calc _ ≤ (1*L^2)*r := by gcongr; norm_num
          _ = _ := by ring
      have e5 : (L^2*r^2/10 - κ^2/12)^2*r^2 ≤ (κ^2+L^2)^2*r := by gcongr
      have : 0 < r^4 := by positivity
      nlinarith
    have e6 : (2*L*r^3)^2 ≤ r^4*(4*L^2*r) := by
      have : (2*L*r^3)^2 = r^4*(4*L^2*r^2) := by ring
      rw [this]; gcongr
    have r4 : 0 < r^4 := by positivity
    have e7 : r^4*(κ^2) ≤ r^4*(6*(1+2*α^2) + 3*(4*L^2 + (κ^2+L^2)^2 + L^2)*r) := by nlinarith
    exact le_of_mul_le_mul_left e7 r4
  set M := 3*(4*L^2 + (κ^2+L^2)^2 + L^2) with hM
  have lim : Tendsto (fun r : ℝ => 6*(1+2*α^2) + M*r) (𝓝[>] 0) (𝓝 (6*(1+2*α^2) + M*0)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (by fun_prop : Continuous fun r : ℝ => 6*(1+2*α^2) + M*r).tendsto 0
  rw [mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT hh00] with r hr using key r hr.1 hr.2

end


/-! ## Global normalized flow -/

noncomputable def SQ : ℝ := ∑' n, q (3/2) n
noncomputable def KK (C : ℝ) : ℝ := C*SQ + (C*SQ)^2

lemma Flow.m_eq {T : ℝ} {u ux W θ : ℝ → ℝ → ℝ} {m : ℝ → ℝ} (h : Flow T u ux W θ m) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : ∃ c, m t = (u t c)^2 := by
  obtain ⟨-, z1, -, z2⟩ := h.zero_vals t
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero (f := W t) (f' := fun x => u t x^2 - m t) (a := 0)
    (b := 2*Real.pi) (by positivity) (fun x _ => (h.W_x t ht x).continuousAt.continuousWithinAt)
    (by rw [z1, z2]) (fun x _ => h.W_x t ht x)
  exact ⟨c, by linarith⟩

lemma T1_bd {C : ℝ} {p : ℤ → ℝ} (h : ∀ n, |p n| ≤ C * q (3/2) n) (φ x : ℝ) : |T1 φ p x| ≤ C*SQ := by
  have := tsum_of_norm_bounded ((summable_q (s := 3/2) (by norm_num)).mul_left C).hasSum
    (trig_term h φ x)
  rw [tsum_mul_left] at this
  exact this

lemma mF_cont {a : ℤ → ℝ → ℝ} (hc : ∀ n, Continuous (a n)) {C : ℝ}
    (hC : ∀ n t, |a n t| ≤ C * q (3/2) n) : Continuous (mF a) := by
  unfold mF
  refine continuous_tsum (u := fun n => C*(C*q (3/2) n)) (fun n => (hc n).pow 2)
    (((summable_q (by norm_num)).mul_left C).mul_left C) (fun n t => ?_)
  have h1 := hC n t
  have h2 : |a n t| ≤ C := h1.trans (mul_le_of_le_one_right
    (nonneg_of_bd (hC · t)) (q_le_one (by norm_num) n))
  rw [Real.norm_eq_abs, abs_pow, sq]
  exact mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2)

lemma mF_summable {a : ℤ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ n t, |a n t| ≤ C * q (3/2) n) (t : ℝ) : Summable fun n => (a n t)^2 := by
  refine Summable.of_norm_bounded (g := fun n => C*(C*q (3/2) n))
    (((summable_q (by norm_num)).mul_left C).mul_left C) (fun n => ?_)
  have h1 := hC n t
  have h2 : |a n t| ≤ C := h1.trans (mul_le_of_le_one_right
    (nonneg_of_bd (hC · t)) (q_le_one (by norm_num) n))
  rw [Real.norm_eq_abs, abs_pow, sq]
  exact mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2)

noncomputable def th0 (a0 : ℤ → ℝ) (x : ℝ) : ℝ := x + T1 (-(Real.pi/2)) (dd a0) x

lemma Sol.at_zero {a0 T a} (h : Sol a0 T a) (hT : 0 ≤ T) (n : ℤ) : a n 0 = a0 n := by
  rw [h.eq n 0 ⟨le_rfl, hT⟩]; simp [duh]

lemma Sol.θ_zero {a0 T a} (h : Sol a0 T a) (hT : 0 ≤ T) (x : ℝ) : θF a 0 x = th0 a0 x := by
  unfold θF th0 TT
  congr 1
  refine T1_congr (fun n => ?_) _ _
  unfold dd; beta_reduce; rw [h.at_zero hT]

theorem Sol.flowB {a0 T a} (h : Sol a0 T a) (hT : 0 < T) (h0 : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n)
    (h01 : a0 0 = 1) (hcl : XF (fun _ => th0 a0) 0 (2*Real.pi) = 0) {C : ℝ}
    (hC : ∀ n t, |a n t| ≤ C * q (3/2) n) :
    FlowB T (uF a) (uxF a) (WF a) (θF a) (mF a) (KK C) := by
  have hf := h.flow h0 h01
  have hS : 0 ≤ SQ := tsum_nonneg (fun n => (q_pos _ n).le)
  have hC0 : 0 ≤ C := nonneg_of_bd (hC · 0)
  have hu : ∀ t x, |uF a t x| ≤ C*SQ := fun t x => T1_bd (hC · t) 0 x
  refine ⟨hf, ?_, fun t _ x => (hu t x).trans ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact continuous_snd.add (TT_continuous (p := fun n t => dd (a · t) n) (s := 3/2) (C := C) (by norm_num)
      (fun n => (h.cont n).div_const _) (fun n t => dd_bd (hC · t) n) _)
  · unfold KK; nlinarith [sq_nonneg (C*SQ)]
  · obtain ⟨c, hc⟩ := hf.m_eq ht
    rw [hc, ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (hu t c) 2
    have h3 : 0 ≤ C*SQ := by positivity
    unfold KK; linarith
  · have h1 : a 0 t = 1 := by
      rw [h.eq 0 t ⟨ht.1.le, ht.2.le⟩]; simp [duh, h01]
    have := (mF_summable hC t).le_tsum 0 (fun n _ => sq_nonneg _)
    rw [h1] at this
    unfold mF; linarith
  · have : XF (θF a) 0 (2*Real.pi) = XF (fun _ => th0 a0) 0 (2*Real.pi) := by
      unfold XF
      refine intervalIntegral.integral_congr fun r _ => ?_
      beta_reduce; rw [h.θ_zero hT.le]
    rw [this, hcl]

lemma dsq_congr {θ θ' : ℝ → ℝ → ℝ} {t t' : ℝ} (h : ∀ x, θ t x = θ' t' x) (a b : ℝ) :
    dsq θ t a b = dsq θ' t' a b := by
  unfold dsq XF YF
  simp only [h]

lemma KK_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ KK C := by
  have hS : 0 ≤ SQ := tsum_nonneg (fun n => (q_pos _ n).le)
  unfold KK; positivity

/-- chord-arc bound along any solution -/
lemma Sol.chord {a0 T a} (h : Sol a0 T a) (h0 : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n)
    (h01 : a0 0 = 1) (hcl : XF (fun _ => th0 a0) 0 (2*Real.pi) = 0) {A0 : ℝ} (hA0 : 0 < A0)
    (hch : ∀ x, ∀ l ∈ Icc 0 (2*Real.pi), ff A0 l ≤ Real.sqrt (dsq (fun _ => th0 a0) 0 x (x+l)))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) {l : ℝ} (hl : l ∈ Icc 0 (2*Real.pi)) :
    ff (A0*Real.exp (-t)) l ≤ Real.sqrt (dsq (θF a) t x (x+l)) := by
  obtain ⟨C, hC⟩ := h.bd
  have hT : 0 < T := ht.1.trans_lt ht.2
  refine CSF.chord (h.flowB hT h0 h01 hcl hC) (KK_nonneg (nonneg_of_bd (hC · 0))) hA0 ?_ ht.1 ht.2
    t ⟨ht.1, le_rfl⟩ x l hl
  intro x l hl
  rw [dsq_congr (θ' := fun _ => th0 a0) (t' := 0) (h.θ_zero hT.le)]
  exact hch x l hl

/-- The global normalized flow with all its properties. -/
theorem global_flow {a0 : ℤ → ℝ} (h0 : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n)
    (h0e : ∀ n, a0 (-n) = a0 n) (h01 : a0 0 = 1)
    (hcl : XF (fun _ => th0 a0) 0 (2*Real.pi) = 0) {A0 : ℝ} (hA0 : 0 < A0)
    (hch : ∀ x, ∀ l ∈ Icc 0 (2*Real.pi), ff A0 l ≤ Real.sqrt (dsq (fun _ => th0 a0) 0 x (x+l))) :
    ∃ (u ux W θ : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (K : ℝ), (∀ T > 0, FlowB T u ux W θ m K) ∧
      (∀ x, θ 0 x = th0 a0 x) ∧ Continuous m ∧ (Continuous fun t => u t 0) ∧
      (∀ t ≥ 0, ∀ x, ∀ l ∈ Ioo 0 (2*Real.pi), 0 < dsq θ t x (x+l)) := by
  obtain ⟨A1, hA1⟩ := h0 (3/2)
  set K2 := max (6*(1+2*A0^2)) (∑' n, (a0 n)^2) with hK2
  obtain ⟨B, hB0, hB⟩ := apriori h0 K2
  have hl2 : ∀ T ≥ 0, ∀ a, Sol a0 T a → ∀ t ∈ Icc 0 T, ∑' n, (a n t)^2 ≤ K2 := by
    intro T hT a h
    obtain ⟨C, hC⟩ := h.bd
    have inner : ∀ t ∈ Ioo 0 T, mF a t ≤ K2 := by
      intro t ht
      have hF := h.flowB (ht.1.trans ht.2) h0 h01 hcl hC
      obtain ⟨c, hc⟩ := hF.m_eq ht
      rw [hc]
      refine (curv_bound hF ht (α := A0*Real.exp (-t)) (by positivity)
        (fun x l hl => h.chord h0 h01 hcl hA0 hch ⟨ht.1.le, ht.2⟩ x hl) c).trans
        (le_trans ?_ (le_max_left _ _))
      have h1 : A0*Real.exp (-t) ≤ A0 := mul_le_of_le_one_right hA0.le
        (Real.exp_le_one_iff.2 (by linarith [ht.1]))
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    have hmc := mF_cont h.cont hC
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · subst h1
      simp only [h.at_zero hT]
      exact le_max_right _ _
    · refine le_of_tendsto ((hmc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
      filter_upwards [Ioo_mem_nhdsLT h1] with s hs using inner s ⟨hs.1, hs.2.trans_le ht.2⟩
  have hap : ∀ T ≥ 0, ∀ a, Sol a0 T a → ∀ n, ∀ t ∈ Icc 0 T, |a n t| ≤ B * q (3/2) n :=
    fun T hT a h => hB T hT a h (hl2 T hT a h)
  obtain ⟨a1, ha1⟩ := globalSol hA1 h0e hB0 hap
  -- freeze for negative times
  let a : ℤ → ℝ → ℝ := fun n t => a1 n (max t 0)
  have hab : ∀ n t, |a n t| ≤ B * q (3/2) n := by
    intro n t
    obtain ⟨b, hb, hb2⟩ := ha1 (max t 0) (le_max_right _ _)
    show |a1 n (max t 0)| ≤ _
    rw [hb2 n _ ⟨le_max_right _ _, le_rfl⟩]
    exact hap _ (le_max_right _ _) b hb n _ ⟨le_max_right _ _, le_rfl⟩
  have hsol : ∀ T ≥ 0, Sol a0 T a := by
    intro T hT
    refine ⟨fun n => ?_, fun n t => ?_, ⟨B, hab⟩, fun n t ht => ?_⟩
    · rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨b, hb, hb2⟩ := ha1 (max (t+1) 0) (le_max_right _ _)
      have e : a n =ᶠ[𝓝 t] fun s => b n (max s 0) := by
        filter_upwards [Iio_mem_nhds (show t < t+1 by linarith)] with s hs
        exact hb2 n _ ⟨le_max_right _ _, max_le_max_right _ (mem_Iio.1 hs).le⟩
      exact ((hb.cont n).comp (by fun_prop : Continuous fun s : ℝ => max s 0)).continuousAt.congr e.symm
    · obtain ⟨b, hb, hb2⟩ := ha1 (max t 0) (le_max_right _ _)
      show a1 (-n) (max t 0) = a1 n (max t 0)
      rw [hb2 n _ ⟨le_max_right _ _, le_rfl⟩, hb2 (-n) _ ⟨le_max_right _ _, le_rfl⟩, hb.even]
    · obtain ⟨b, hb, hb2⟩ := ha1 T hT
      have hbt : ∀ k, ∀ s ∈ Icc 0 T, a k s = b k s := fun k s hs => by
        show a1 k (max s 0) = _
        rw [max_eq_left hs.1]; exact hb2 k s hs
      rw [hbt n t ht, hb.eq n t ht]
      congr 1
      refine duh_congr n ht.1 fun r hr => ?_
      congr 1; funext k; exact (hbt k r ⟨hr.1, hr.2.trans ht.2⟩).symm
  refine ⟨uF a, uxF a, WF a, θF a, mF a, KK B, fun T hT => (hsol T hT.le).flowB hT h0 h01 hcl hab,
    (hsol 0 le_rfl).θ_zero le_rfl, mF_cont (hsol 0 le_rfl).cont hab, ?_, ?_⟩
  · exact (TT_continuous (s := 3/2) (by norm_num) (hsol 0 le_rfl).cont hab 0).comp
      (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (by fun_prop)
  · intro t ht x l hl
    have h1 := (hsol (t+1) (by linarith)).chord h0 h01 hcl hA0 hch (t := t) ⟨ht, by linarith⟩ x
      ⟨hl.1.le, hl.2.le⟩
    exact Real.sqrt_pos.1 ((ff_pos (by positivity) hl).trans_le h1)

/-! ## Inverse of an increasing function -/

lemma inv_fn {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hpos : ∀ x, 0 < f' x) : ∃ g : ℝ → ℝ, (∀ x, g (f x) = x) ∧
      (∀ x, HasDerivAt g (f' x)⁻¹ (f x)) ∧
      (∀ x, ∀ k : ℕ, ContDiffAt ℝ k f x → ContDiffAt ℝ k g (f x)) := by
  have hmono : StrictMono f := strictMono_of_deriv_pos (fun x => by rw [(hd x).deriv]; exact hpos x)
  have hg : ∀ x, Function.invFun f (f x) = x := Function.leftInverse_invFun hmono.injective
  have h1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hd x).differentiableAt, by rw [show deriv f = f' from funext fun x => (hd x).deriv]; exact hc⟩
  have hfd : ∀ x, HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (f' x) (hpos x).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) x := by
    intro x
    have := (hd x).hasFDerivAt
    refine this.congr_fderiv ?_
    ext; simp
  have hev : ∀ x, ∀ n : WithTop ℕ∞, ∀ (hn : n ≠ 0) (hf : ContDiffAt ℝ n f x),
      Function.invFun f =ᶠ[𝓝 (f x)] hf.localInverse (hfd x) hn := by
    intro x n hn hf
    have := (hf.hasStrictFDerivAt' (hfd x) hn).eventually_right_inverse
    filter_upwards [this] with y hy
    conv_lhs => rw [← hy]
    exact hg _
  refine ⟨Function.invFun f, hg, fun x => ?_, fun x k hk => ?_⟩
  · have hs : HasStrictDerivAt f (f' x) x :=
      (h1.contDiffAt.hasStrictDerivAt' (hd x) one_ne_zero)
    have h2 := hs.to_local_left_inverse (g := Function.invFun f) (hpos x).ne'
      (Eventually.of_forall hg)
    exact h2.hasDerivAt
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h3 := (h1.contDiffAt (x := x)).to_localInverse (hfd x) one_ne_zero
      exact (h3.congr_of_eventuallyEq (hev x 1 one_ne_zero h1.contDiffAt)).of_le (by simp)
    · have hn : ((k:ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hk0.ne'
      exact (hk.to_localInverse (hfd x) hn).congr_of_eventuallyEq (hev x k hn hk)


/-! ## Reconstruction of the curve shortening flow -/

section
open OMA.S_mo_491098
variable {K : ℝ} {u ux W θ : ℝ → ℝ → ℝ} {m : ℝ → ℝ}

lemma XY_bd (hF : ∀ T > 0, FlowB T u ux W θ m K) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |XF θ t x| ≤ 2*Real.pi ∧ |YF θ t x| ≤ 2*Real.pi := by
  have h := hF (t+1) (by linarith)
  have hI : t ∈ Ico 0 (t+1) := ⟨ht, by linarith⟩
  have b : ∀ (f : ℝ → ℝ), (∀ r, |f r| ≤ 1) → ∀ x ∈ Ico 0 (2*Real.pi), |∫ r in (0:ℝ)..x, f r| ≤ 2*Real.pi := by
    intro f hf x hx
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1) (f := f)
      (fun r _ => hf r)
    rw [sub_zero, one_mul, abs_of_nonneg hx.1] at this
    exact this.trans hx.2.le
  constructor
  · obtain ⟨y, hy, e⟩ := (show Function.Periodic (XF θ t) (2*Real.pi) from XF_per h hI).exists_mem_Ico₀
      (by positivity) x
    rw [e]; exact b _ (fun r => Real.abs_cos_le_one _) y hy
  · obtain ⟨y, hy, e⟩ := (show Function.Periodic (YF θ t) (2*Real.pi) from YF_per h t).exists_mem_Ico₀
      (by positivity) x
    rw [e]; exact b _ (fun r => Real.abs_sin_le_one _) y hy

/-- Twice the (normalized) enclosed area. -/
noncomputable def ar (θ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..2*Real.pi, (XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x))

lemma one_cont {f : ℝ → ℝ} {T : ℝ} {k : ℕ} (h : ContDiffOn ℝ k (fun z : ℝ × ℝ => f z.1) (Ioo 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ k f t := by
  have h1 : ContDiffAt ℝ k (fun z : ℝ × ℝ => f z.1) (t, 0) :=
    h.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  exact h1.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) t (by fun_prop)

lemma smooth_time {T : ℝ} {f f' : ℝ → ℝ} (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (k : ℕ)
    (h : ContDiffOn ℝ k (fun z : ℝ × ℝ => f' z.1) (Ioo 0 T ×ˢ univ)) :
    ContDiffOn ℝ (k+1:ℕ) (fun z : ℝ × ℝ => f z.1) (Ioo 0 T ×ˢ univ) :=
  contDiffOn_of_partials (isOpen_Ioo.prod isOpen_univ) (ft := fun z => f' z.1) (fx := fun _ => 0)
    (fun z hz => hd z.1 hz.1) (fun z _ => hasDerivAt_const z.2 (f z.1)) h contDiffOn_const

lemma u0_smooth {T : ℝ} (h : FlowB T u ux W θ m K) (k : ℕ) :
    ContDiffOn ℝ k (fun z : ℝ × ℝ => u z.1 0) (Ioo 0 T ×ˢ univ) :=
  (h.u_smooth k).comp (f := fun z : ℝ × ℝ => ((z.1, 0) : ℝ × ℝ)) (by fun_prop)
    (fun z hz => ⟨hz.1, mem_univ _⟩)

lemma XY_smooth {T : ℝ} (h : FlowB T u ux W θ m K) (k : ℕ) :
    ContDiffOn ℝ k (fun z : ℝ × ℝ => XF θ z.1 z.2) (Ioo 0 T ×ˢ univ) ∧
    ContDiffOn ℝ k (fun z : ℝ × ℝ => YF θ z.1 z.2) (Ioo 0 T ×ˢ univ) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact ⟨(XF_cont h.cont).continuousOn, (YF_cont h.cont).continuousOn⟩
  | succ k ih =>
    have hu := h.u_smooth k
    have hW := h.W_smooth k
    have hθ := h.θ_smooth k
    have hm := h.m_smooth k
    constructor
    · exact contDiffOn_of_partials (isOpen_Ioo.prod isOpen_univ)
        (ft := fun z => -u z.1 z.2 * Real.sin (θ z.1 z.2) + W z.1 z.2 * Real.cos (θ z.1 z.2) + m z.1 * XF θ z.1 z.2)
        (fx := fun z => Real.cos (θ z.1 z.2))
        (fun z hz => XF_t h hz.1 z.2) (fun z _ => XF_x h.cont z.1 z.2)
        (((hu.neg.mul hθ.sin).add (hW.mul hθ.cos)).add (hm.mul ih.1)) hθ.cos
    · exact contDiffOn_of_partials (isOpen_Ioo.prod isOpen_univ)
        (ft := fun z => u z.1 z.2 * Real.cos (θ z.1 z.2) + W z.1 z.2 * Real.sin (θ z.1 z.2) + m z.1 * YF θ z.1 z.2 - u z.1 0)
        (fx := fun z => Real.sin (θ z.1 z.2))
        (fun z hz => YF_t h hz.1 z.2) (fun z _ => YF_x h.cont z.1 z.2)
        ((((hu.mul hθ.cos).add (hW.mul hθ.sin)).add (hm.mul ih.2)).sub (u0_smooth h k)) hθ.sin

lemma ar_deriv {T : ℝ} (h : FlowB T u ux W θ m K) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (ar θ) (2*m t*ar θ t - 4*Real.pi) t := by
  have hu := (h.u_smooth 0).continuousOn
  have hux := (h.ux_smooth 0).continuousOn
  have hW := (h.W_smooth 0).continuousOn
  have hθ := (h.θ_smooth 0).continuousOn
  have hm := (h.m_smooth 0).continuousOn
  have hX := (XF_cont h.cont).continuousOn (s := Ioo 0 T ×ˢ univ)
  have hY := (YF_cont h.cont).continuousOn (s := Ioo 0 T ×ˢ univ)
  have hu0 := (u0_smooth h 0).continuousOn
  have hsin := Real.continuous_sin.comp_continuousOn hθ
  have hcos := Real.continuous_cos.comp_continuousOn hθ
  let F' : ℝ → ℝ → ℝ := fun t x =>
    ((-u t x * Real.sin (θ t x) + W t x * Real.cos (θ t x) + m t * XF θ t x) * Real.sin (θ t x)
      + XF θ t x * (Real.cos (θ t x) * (ux t x + W t x * u t x))) -
    ((u t x * Real.cos (θ t x) + W t x * Real.sin (θ t x) + m t * YF θ t x - u t 0) * Real.cos (θ t x)
      + YF θ t x * (-Real.sin (θ t x) * (ux t x + W t x * u t x)))
  have hd := param_deriv (T := T) (F := fun t x => XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x))
    (F' := F') ((hX.mul hsin).sub (hY.mul hcos))
    ((((((hu.neg.mul hsin).add (hW.mul hcos)).add (hm.mul hX)).mul hsin).add
      (hX.mul (hcos.mul (hux.add (hW.mul hu))))).sub
      (((((hu.mul hcos).add (hW.mul hsin)).add (hm.mul hY)).sub hu0).mul hcos |>.add
      (hY.mul (hsin.neg.mul (hux.add (hW.mul hu))))))
    (fun t ht x => ((XF_t h ht x).mul (h.θ_t t ht x).sin).sub ((YF_t h ht x).mul (h.θ_t t ht x).cos))
    ht (2*Real.pi)
  refine hd.congr_deriv ?_
  obtain ⟨s0, s1, s2⟩ := u_slice h.toFlow ht
  have s3 := θ_slice h.cont t
  have s4 : Continuous (XF θ t) := continuous_iff_continuousAt.2 fun x => (XF_x h.cont t x).continuousAt
  have s5 : Continuous (YF θ t) := continuous_iff_continuousAt.2 fun x => (YF_x h.cont t x).continuousAt
  let H : ℝ → ℝ := fun x => (XF θ t x * Real.cos (θ t x) + YF θ t x * Real.sin (θ t x)) * u t x
    + W t x * (XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x)) - 2*θ t x + u t 0 * XF θ t x
  have hH : ∀ x, HasDerivAt H (F' t x - 2*m t*(XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x))) x := by
    intro x
    have a1 := XF_x h.cont t x
    have a2 := YF_x h.cont t x
    have a3 := h.θ_x t ht x
    have a4 := h.u_x t ht x
    have a5 := h.W_x t ht x
    refine ((((((a1.mul a3.cos).add (a2.mul a3.sin)).mul a4).add
      (a5.mul ((a1.mul a3.sin).sub (a2.mul a3.cos)))).sub (a3.const_mul 2)).add
      (a1.const_mul (u t 0))).congr_deriv ?_
    have sc := Real.sin_sq_add_cos_sq (θ t x)
    simp only [F', Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    linear_combination (2*u t x) * sc
  have cF' : Continuous (F' t) := by simp only [F']; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*Real.pi) (fun x _ => hH x)
    ((by fun_prop : Continuous fun x => F' t x - 2*m t*(XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (cF'.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => 2*m t*(XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hi
  obtain ⟨z1, z2, z3, z4⟩ := h.zero_vals t
  have z5 := closedX h ⟨ht.1.le, ht.2⟩
  have z6 := closedY h.toFlow h.cont t
  have z7 : XF θ t 0 = 0 := by simp [XF]
  have z8 : YF θ t 0 = 0 := by simp [YF]
  simp only [H, z1, z2, z3, z4, z5, z6, z7, z8] at hi
  unfold ar
  linarith

lemma eucl_le (x : Plane) : euclideanLength x ≤ |x.1| + |x.2| := by
  unfold euclideanLength
  rw [Real.sqrt_le_left (by positivity)]
  unfold dot
  nlinarith [abs_nonneg x.1, abs_nonneg x.2, sq_abs x.1, sq_abs x.2]

lemma curvature_formula {E b ub : ℝ} (hE : 0 < E) {th : ℝ → ℝ} {X Y : ℝ → ℝ} {us : ℝ → ℝ}
    (hX : ∀ x, HasDerivAt X (Real.cos (th x)) x) (hY : ∀ x, HasDerivAt Y (Real.sin (th x)) x)
    (hth : ∀ x, HasDerivAt th (us x) x) (s : ℝ) (hub : ub = us (2*Real.pi*s)) :
    deriv (fun s : ℝ => ((E*X (2*Real.pi*s), b+E*Y (2*Real.pi*s)) : Plane)) s =
      (2*Real.pi*E*Real.cos (th (2*Real.pi*s)), 2*Real.pi*E*Real.sin (th (2*Real.pi*s))) ∧
    curvature (fun s : ℝ => ((E*X (2*Real.pi*s), b+E*Y (2*Real.pi*s)) : Plane)) s =
      (-(ub/E)*Real.sin (th (2*Real.pi*s)), (ub/E)*Real.cos (th (2*Real.pi*s))) := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2*Real.pi*s) (2*Real.pi) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2*Real.pi)
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((E*X (2*Real.pi*s), b+E*Y (2*Real.pi*s)) : Plane))
      (2*Real.pi*E*Real.cos (th (2*Real.pi*s)), 2*Real.pi*E*Real.sin (th (2*Real.pi*s))) s := fun s => by
    refine (((hcomp (hX _) (hl s)).const_mul E).prodMk (((hcomp (hY _) (hl s)).const_mul E).const_add b)).congr_deriv ?_
    ext <;> simp <;> ring
  have d2 : HasDerivAt (fun s : ℝ => ((2*Real.pi*E*Real.cos (th (2*Real.pi*s)), 2*Real.pi*E*Real.sin (th (2*Real.pi*s))) : Plane))
      (-((2*Real.pi)^2*E*ub*Real.sin (th (2*Real.pi*s))), (2*Real.pi)^2*E*ub*Real.cos (th (2*Real.pi*s))) s := by
    have := hcomp (hth _) (hl s)
    refine ((this.cos.const_mul (2*Real.pi*E)).prodMk (this.sin.const_mul (2*Real.pi*E))).congr_deriv ?_
    rw [hub]
    ext <;> simp <;> ring
  refine ⟨(d1 s).deriv, ?_⟩
  unfold curvature
  rw [show deriv (fun s : ℝ => ((E*X (2*Real.pi*s), b+E*Y (2*Real.pi*s)) : Plane)) = _ from
    funext fun s => (d1 s).deriv, d2.deriv]
  have sc := Real.sin_sq_add_cos_sq (th (2*Real.pi*s))
  simp only [dot]
  generalize Real.sin (th (2*Real.pi*s)) = S at *
  generalize Real.cos (th (2*Real.pi*s)) = C at *
  have hpi := Real.pi_pos
  have q1 : 2*Real.pi*E*C*(2*Real.pi*E*C) + 2*Real.pi*E*S*(2*Real.pi*E*S) = (2*Real.pi)^2*E^2 := by
    linear_combination (2*Real.pi)^2*E^2*sc
  have q2 : 2*Real.pi*E*C*(-((2*Real.pi)^2*E*ub*S)) + 2*Real.pi*E*S*((2*Real.pi)^2*E*ub*C) = 0 := by ring
  rw [q1, q2]
  ext <;> simp <;> field_simp

theorem reconstruct (hF : ∀ T > 0, FlowB T u ux W θ m K) (hm : Continuous m)
    (hu0 : Continuous fun t => u t 0)
    (hpos : ∀ t ≥ 0, ∀ x, ∀ l ∈ Ioo 0 (2*Real.pi), 0 < dsq θ t x (x+l))
    (hθ0 : ContDiff ℝ ∞ (θ 0)) {e0 : ℝ} (he0 : 0 < e0) (y0 : ℝ) :
    ∃ (G : Evolution) (σ : ℝ) (q : Plane), IsShortening G σ ∧ ExtinguishesAt G σ q ∧
      (∀ t ∈ Ico 0 σ, ∀ s, G t (-s) = (-(G t s).1, (G t s).2)) ∧
      (∀ s, G 0 s = (e0*XF θ 0 (2*Real.pi*s), y0 + e0*YF θ 0 (2*Real.pi*s))) ∧
      4*Real.pi*σ = e0^2 * ar θ 0 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun z : ℝ × ℝ => θ z.1 z.2 := (hF 1 one_pos).cont
  have hIco : ∀ t : ℝ, 0 ≤ t → t ∈ Ico 0 (t+1) := fun t ht => ⟨ht, by linarith⟩
  have hIoo : ∀ t : ℝ, 0 < t → t ∈ Ioo 0 (t+1) := fun t ht => ⟨ht, by linarith⟩
  have hm1 : ∀ t ≥ 0, 1 ≤ m t := by
    intro t ht
    refine ge_of_tendsto ((hm.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := ht.trans_lt hs
    exact (hF (s+1) (by linarith)).m_one s (hIoo s hs')
  let Mi : ℝ → ℝ := fun t => ∫ r in (0:ℝ)..t, m r
  let el : ℝ → ℝ := fun t => e0 * Real.exp (-Mi t)
  have elpos : ∀ t, 0 < el t := fun t => by positivity
  have dMi : ∀ t, HasDerivAt Mi (m t) t := fun t => (hm.integral_hasStrictDerivAt 0 t).hasDerivAt
  have del : ∀ t, HasDerivAt el (-m t * el t) t := fun t =>
    (((dMi t).neg.exp).const_mul e0).congr_deriv (by simp only [el]; simp; ring)
  have elc : Continuous el := continuous_iff_continuousAt.2 fun t => (del t).continuousAt
  have el0 : el 0 = e0 := by simp [el, Mi]
  have elle : ∀ t ≥ 0, el t ≤ e0 * Real.exp (-t) := by
    intro t ht
    have : t ≤ Mi t := by
      have h1 : ∫ r in (0:ℝ)..t, (1:ℝ) ≤ ∫ r in (0:ℝ)..t, m r :=
        intervalIntegral.integral_mono_on ht (by simp) (hm.intervalIntegrable _ _)
          (fun r hr => hm1 r hr.1)
      simpa using h1
    show e0 * Real.exp (-Mi t) ≤ _
    gcongr
  have el_lim : Tendsto el atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => e0*Real.exp (-t)) atTop (𝓝 (e0*0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul e0
    rw [mul_zero] at h1
    exact squeeze_zero' (Eventually.of_forall fun t => (elpos t).le)
      (by filter_upwards [eventually_ge_atTop 0] with t ht using elle t ht) h1
  let tm : ℝ → ℝ := fun t => ∫ r in (0:ℝ)..t, (el r)^2
  have dtm : ∀ t, HasDerivAt tm ((el t)^2) t := fun t =>
    ((elc.pow 2).integral_hasStrictDerivAt 0 t).hasDerivAt
  have tm0 : tm 0 = 0 := by simp [tm]
  let yb : ℝ → ℝ := fun t => y0 + ∫ r in (0:ℝ)..t, el r * u r 0
  have dyb : ∀ t, HasDerivAt yb (el t * u t 0) t := fun t =>
    (((elc.mul hu0).integral_hasStrictDerivAt 0 t).hasDerivAt).const_add y0
  have ybc : Continuous yb := continuous_iff_continuousAt.2 fun t => (dyb t).continuousAt
  have yb0 : yb 0 = y0 := by simp [yb]
  obtain ⟨g, hg, dg, sg⟩ := inv_fn dtm (elc.pow 2) (fun t => pow_pos (elpos t) 2)
  have tmono : StrictMono tm := strictMono_of_deriv_pos (fun t => by
    rw [(dtm t).deriv]; exact pow_pos (elpos t) 2)
  -- the area identity
  have arb : ∀ t ≥ 0, |ar θ t| ≤ (4*Real.pi)*(2*Real.pi) := by
    intro t ht
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi) (C := 4*Real.pi)
      (f := fun x => XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x)) (fun x _ => by
        obtain ⟨b1, b2⟩ := XY_bd hF ht x
        have h1 := Real.abs_sin_le_one (θ t x)
        have h2 := Real.abs_cos_le_one (θ t x)
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h3 : |XF θ t x| * |Real.sin (θ t x)| ≤ 2*Real.pi*1 := by gcongr
        have h4 : |YF θ t x| * |Real.cos (θ t x)| ≤ 2*Real.pi*1 := by gcongr
        linarith)
    rw [sub_zero, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)] at this
    exact this
  have arc : Continuous (ar θ) := by
    unfold ar
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x => XF θ t x * Real.sin (θ t x) - YF θ t x * Real.cos (θ t x)) ?_ _ _
    exact ((XF_cont hc).mul (Real.continuous_sin.comp hc)).sub ((YF_cont hc).mul (Real.continuous_cos.comp hc))
  have tmc : Continuous tm := continuous_iff_continuousAt.2 fun t => (dtm t).continuousAt
  have hQ : ∀ t ≥ 0, (el t)^2 * ar θ t + 4*Real.pi*tm t = e0^2 * ar θ 0 := by
    intro t ht
    rcases ht.eq_or_lt with h1 | h1
    · rw [← h1, tm0, el0]; ring
    obtain ⟨c, -, hc'⟩ := exists_hasDerivAt_eq_slope (fun t => (el t)^2 * ar θ t + 4*Real.pi*tm t)
      (fun _ => 0) h1 (by fun_prop) (fun s hs => by
        refine (((del s).pow 2).mul (ar_deriv (hF (s+1) (by linarith [hs.1])) (hIoo s hs.1)) |>.add
          ((dtm s).const_mul (4*Real.pi))).congr_deriv ?_
        simp only [Pi.pow_apply]; push_cast; ring)
    have h2 : (el t)^2 * ar θ t + 4*Real.pi*tm t - ((el 0)^2 * ar θ 0 + 4*Real.pi*tm 0) = 0 := by
      rcases div_eq_zero_iff.1 hc'.symm with h | h
      · exact h
      · linarith
    rw [tm0, el0] at h2; linarith
  set σ := e0^2 * ar θ 0 / (4*Real.pi) with hσ
  have tm_lim : Tendsto tm atTop (𝓝 σ) := by
    have h1 : Tendsto (fun t => (el t)^2 * ar θ t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => (el t)^2 * ((4*Real.pi)*(2*Real.pi))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (elpos t) 2)]
        exact mul_le_mul_of_nonneg_left (arb t ht) (by positivity)
      · have := (el_lim.pow 2).mul_const ((4*Real.pi)*(2*Real.pi))
        simpa using this
    have h2 : Tendsto (fun t => (e0^2 * ar θ 0 - (el t)^2 * ar θ t)/(4*Real.pi)) atTop
        (𝓝 ((e0^2 * ar θ 0 - 0)/(4*Real.pi))) := (tendsto_const_nhds.sub h1).div_const _
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← hQ t ht]; field_simp; ring
  have tmlt : ∀ t, tm t < σ := fun t =>
    (tmono (show t < t+1 by linarith)).trans_le (tmono.monotone.ge_of_tendsto tm_lim _)
  have hσ0 : 0 < σ := by have := tmlt 0; rwa [tm0] at this
  have hsurj : ∀ t ∈ Ico 0 σ, ∃ r ≥ 0, tm r = t := by
    intro t ht
    obtain ⟨R, hR, hR0⟩ := ((tm_lim.eventually (lt_mem_nhds ht.2)).and (eventually_ge_atTop 0)).exists
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc hR0 tmc.continuousOn
      (show t ∈ Icc (tm 0) (tm R) from ⟨by rw [tm0]; exact ht.1, hR.le⟩)
    exact ⟨r, hr.1, e⟩
  have hsurj' : ∀ t ∈ Ioo 0 σ, ∃ r > 0, tm r = t := by
    intro t ht
    obtain ⟨r, hr, e⟩ := hsurj t ⟨ht.1.le, ht.2⟩
    refine ⟨r, lt_of_le_of_ne hr ?_, e⟩
    rintro rfl; rw [tm0] at e; exact ht.1.ne e
  -- smoothness in time
  have elsm : ∀ T > 0, ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => el z.1) (Ioo 0 T ×ˢ univ) := by
    intro T hT k
    induction k with
    | zero => simp only [Nat.cast_zero, contDiffOn_zero]; fun_prop
    | succ k ih => exact smooth_time (fun t _ => del t) k (((hF T hT).m_smooth k).neg.mul ih)
  have ybsm : ∀ T > 0, ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => yb z.1) (Ioo 0 T ×ˢ univ) := by
    intro T hT k
    have := smooth_time (fun t _ => dyb t) k ((elsm T hT k).mul (u0_smooth (hF T hT) k))
    exact this.of_le (by exact_mod_cast Nat.le_succ k)
  have tmsm : ∀ T > 0, ∀ k : ℕ, ContDiffOn ℝ k (fun z : ℝ × ℝ => tm z.1) (Ioo 0 T ×ˢ univ) := by
    intro T hT k
    have := smooth_time (fun t _ => dtm t) k ((elsm T hT k).pow 2)
    exact this.of_le (by exact_mod_cast Nat.le_succ k)
  let c : ℝ × ℝ → Plane := fun z => (el z.1 * XF θ z.1 z.2, yb z.1 + el z.1 * YF θ z.1 z.2)
  have ccont : Continuous c := by
    have := XF_cont hc
    have := YF_cont hc
    exact ((elc.comp continuous_fst).mul (XF_cont hc)).prodMk
      ((ybc.comp continuous_fst).add ((elc.comp continuous_fst).mul (YF_cont hc)))
  have csm : ∀ T > 0, ∀ k : ℕ, ContDiffOn ℝ k c (Ioo 0 T ×ˢ univ) := fun T hT k =>
    ((elsm T hT k).mul (XY_smooth (hF T hT) k).1).prodMk
      ((ybsm T hT k).add ((elsm T hT k).mul (XY_smooth (hF T hT) k).2))
  let G : Evolution := fun t s => c (g t, 2*Real.pi*s)
  have hG : ∀ r s, G (tm r) s = (el r * XF θ r (2*Real.pi*s), yb r + el r * YF θ r (2*Real.pi*s)) := by
    intro r s; simp only [G, c, hg]
  have hθsm : ∀ r ≥ 0, ContDiff ℝ ∞ (θ r) := by
    intro r hr
    rcases hr.eq_or_lt with h1 | h1
    · rw [← h1]; exact hθ0
    · rw [contDiff_infty]
      intro k
      rw [← contDiffOn_univ]
      exact ((hF (r+1) (by linarith)).θ_smooth k).comp (f := fun x : ℝ => ((r, x) : ℝ × ℝ)) (by fun_prop)
        (fun x _ => ⟨hIoo r h1, mem_univ _⟩)
  have hXsm : ∀ r ≥ 0, ContDiff ℝ ∞ (XF θ r) ∧ ContDiff ℝ ∞ (YF θ r) := by
    intro r hr
    constructor
    · rw [contDiff_infty_iff_deriv]
      exact ⟨fun x => (XF_x hc r x).differentiableAt, by
        rw [show deriv (XF θ r) = fun x => Real.cos (θ r x) from funext fun x => (XF_x hc r x).deriv]
        exact (hθsm r hr).cos⟩
    · rw [contDiff_infty_iff_deriv]
      exact ⟨fun x => (YF_x hc r x).differentiableAt, by
        rw [show deriv (YF θ r) = fun x => Real.sin (θ r x) from funext fun x => (YF_x hc r x).deriv]
        exact (hθsm r hr).sin⟩
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2*Real.pi*s) (2*Real.pi) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2*Real.pi)
  have hjord : ∀ r ≥ 0, IsJordan (G (tm r)) := by
    intro r hr
    have hGr : G (tm r) = fun s => (el r * XF θ r (2*Real.pi*s), yb r + el r * YF θ r (2*Real.pi*s)) :=
      funext (hG r)
    rw [hGr]
    have hFr := hF (r+1) (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := (hXsm r hr).1.comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun s : ℝ => 2*Real.pi*s)
      have h2 := (hXsm r hr).2.comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun s : ℝ => 2*Real.pi*s)
      exact (contDiff_const.mul h1).prodMk (contDiff_const.add (contDiff_const.mul h2))
    · intro s
      simp only [mul_add, mul_one]
      rw [XF_per hFr (hIco r hr), YF_per hFr]
    · have key : ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ico (0:ℝ) 1, a < b →
          (el r * XF θ r (2*Real.pi*a), yb r + el r * YF θ r (2*Real.pi*a)) ≠
          (el r * XF θ r (2*Real.pi*b), yb r + el r * YF θ r (2*Real.pi*b)) := by
        intro a ha b hb hab he
        rw [Prod.mk.injEq] at he
        have h1 := mul_left_cancel₀ (elpos r).ne' he.1
        have h2 := mul_left_cancel₀ (elpos r).ne' (add_left_cancel he.2)
        have h3 := hpos r hr (2*Real.pi*a) (2*Real.pi*(b-a)) ⟨by
          have := sub_pos.2 hab; positivity, by
          have : b - a < 1 := by linarith [hb.2, ha.1]
          nlinarith⟩
        rw [show 2*Real.pi*a+2*Real.pi*(b-a) = 2*Real.pi*b by ring] at h3
        unfold dsq at h3
        rw [h1, h2] at h3; simp at h3
      intro a ha b hb hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (key a ha b hb h)
      · exact h
      · exact absurd hab.symm (key b hb a ha h)
    · intro s hs
      have h1 : HasDerivAt (fun s : ℝ => ((el r * XF θ r (2*Real.pi*s), yb r + el r * YF θ r (2*Real.pi*s)) : Plane))
          (el r * (Real.cos (θ r (2*Real.pi*s)) * (2*Real.pi)), el r * (Real.sin (θ r (2*Real.pi*s)) * (2*Real.pi))) s :=
        ((hcomp (XF_x hc r _) (hl s)).const_mul _).prodMk (((hcomp (YF_x hc r _) (hl s)).const_mul _).const_add _)
      rw [h1.deriv, Prod.mk_eq_zero] at hs
      have h2 : Real.cos (θ r (2*Real.pi*s)) = 0 := by
        have := hs.1
        simpa [(elpos r).ne', hpi.ne'] using this
      have h3 : Real.sin (θ r (2*Real.pi*s)) = 0 := by
        have := hs.2
        simpa [(elpos r).ne', hpi.ne'] using this
      have := Real.sin_sq_add_cos_sq (θ r (2*Real.pi*s))
      rw [h2, h3] at this; norm_num at this
  -- limit of the base point
  have hK : ∀ t > 0, |u t 0| ≤ K := fun t ht => (hF (t+1) (by linarith)).u_bd t (hIoo t ht) 0
  obtain ⟨Yi, hYi⟩ : ∃ Yi, Tendsto yb atTop (𝓝 Yi) := by
    have hint : MeasureTheory.IntegrableOn (fun r => el r * u r 0) (Ioi 0) := by
      have h1 : MeasureTheory.IntegrableOn (fun r : ℝ => (e0*K) * Real.exp (-r)) (Ioi 0) :=
        (integrableOn_exp_neg_Ioi 0).const_mul (e0*K)
      refine MeasureTheory.Integrable.mono' h1 (elc.mul hu0).aestronglyMeasurable ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (MeasureTheory.ae_of_all _ fun r hr => ?_)
      have hr' : 0 < r := hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (elpos r)]
      calc _ ≤ (e0*Real.exp (-r)) * K := mul_le_mul (elle r hr'.le) (hK r hr') (abs_nonneg _) (by positivity)
        _ = _ := by ring
    exact ⟨_, (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_add y0⟩
  refine ⟨G, σ, (0, Yi), ⟨hσ0, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hr, e⟩ := hsurj p.1 hp.1
    have h1 : ContinuousAt g p.1 := by rw [← e]; exact (dg r).continuousAt
    have h2 : ContinuousAt (fun p : Plane => ((g p.1, 2*Real.pi*p.2) : ℝ × ℝ)) p :=
      (h1.comp continuousAt_fst).prodMk (by fun_prop)
    exact (ccont.continuousAt.comp h2).continuousWithinAt
  · rw [contDiffOn_infty]
    intro k p hp
    obtain ⟨r, hr, e⟩ := hsurj' p.1 hp.1
    have h1 : ContDiffAt ℝ k g p.1 := by
      rw [← e]; exact sg r k (one_cont (tmsm (r+1) (by linarith) k) (hIoo r hr))
    have h2 : ContDiffAt ℝ k (fun p : Plane => ((g p.1, 2*Real.pi*p.2) : ℝ × ℝ)) p :=
      (h1.comp p contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd)
    have h3 : ContDiffAt ℝ k c (g p.1, 2*Real.pi*p.2) := by
      rw [← e, hg]
      exact (csm (r+1) (by linarith) k).contDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hIoo r hr, mem_univ _⟩)
    exact (h3.comp p h2).contDiffWithinAt
  · intro t ht
    obtain ⟨r, hr, e⟩ := hsurj t ht
    rw [← e]; exact hjord r hr
  · intro t ht s
    obtain ⟨r, hr, e⟩ := hsurj' t ht
    have hFr := hF (r+1) (by linarith)
    have hrI := hIoo r hr
    set x := 2*Real.pi*s with hx
    have d1 : HasDerivAt (fun r => el r * XF θ r x)
        (el r * (-u r x * Real.sin (θ r x) + W r x * Real.cos (θ r x))) r :=
      ((del r).mul (XF_t hFr hrI x)).congr_deriv (by ring)
    have d2 : HasDerivAt (fun r => yb r + el r * YF θ r x)
        (el r * (u r x * Real.cos (θ r x) + W r x * Real.sin (θ r x))) r :=
      ((dyb r).add ((del r).mul (YF_t hFr hrI x))).congr_deriv (by ring)
    have hgt : g t = r := by rw [← e, hg]
    have d3 : HasDerivAt g (((el r)^2)⁻¹) t := by rw [← e]; exact dg r
    have d4 : HasDerivAt (fun t => G t s)
        (el r * (-u r x * Real.sin (θ r x) + W r x * Real.cos (θ r x)) * ((el r)^2)⁻¹,
         el r * (u r x * Real.cos (θ r x) + W r x * Real.sin (θ r x)) * ((el r)^2)⁻¹) t := by
      refine HasDerivAt.prodMk ?_ ?_
      · exact hcomp (f := fun r => el r * XF θ r x) (g := g) (by rw [hgt]; exact d1) d3
      · exact hcomp (f := fun r => yb r + el r * YF θ r x) (g := g) (by rw [hgt]; exact d2) d3
    have hGt : G t = fun s => (el r * XF θ r (2*Real.pi*s), yb r + el r * YF θ r (2*Real.pi*s)) := by
      rw [← e]; exact funext (hG r)
    obtain ⟨c1, c2⟩ := curvature_formula (b := yb r) (elpos r) (XF_x hc r) (YF_x hc r)
      (hFr.θ_x r hrI) s rfl
    refine ⟨W r x/(2*Real.pi*(el r)^2), ?_⟩
    rw [d4.deriv, hGt, c1, c2]
    have he := (elpos r).ne'
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      rw [← hx] <;> field_simp <;> ring
  · intro ε hε
    have lim : Tendsto (fun r => el r * (2*Real.pi) + (|yb r - Yi| + el r * (2*Real.pi))) atTop (𝓝 0) := by
      have h1 := el_lim.mul_const (2*Real.pi)
      have h2 : Tendsto (fun r => |yb r - Yi|) atTop (𝓝 0) := by
        have := (hYi.sub_const Yi).abs
        simpa using this
      simpa using h1.add (h2.add h1)
    obtain ⟨R, hR⟩ := ((lim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists_forall_of_atTop
    have hR1 : 1 ≤ R := (hR R le_rfl).2
    refine ⟨tm R, ⟨by rw [← tm0]; exact tmono (by linarith), tmlt R⟩, fun t ht s => ?_⟩
    have ht0 : 0 ≤ t := by
      have : tm 0 < tm R := tmono (by linarith)
      rw [tm0] at this; linarith [ht.1]
    obtain ⟨r, hr, e⟩ := hsurj t ⟨ht0, ht.2⟩
    have hrR : R ≤ r := by
      have : tm R < tm r := by rw [e]; exact ht.1
      exact (tmono.lt_iff_lt.1 this).le
    rw [← e, hG]
    refine (eucl_le _).trans_lt (lt_of_le_of_lt ?_ (hR r hrR).1)
    obtain ⟨b1, b2⟩ := XY_bd hF hr (2*Real.pi*s)
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    refine add_le_add ?_ ?_
    · rw [abs_mul, abs_of_pos (elpos r)]
      exact mul_le_mul_of_nonneg_left b1 (elpos r).le
    · rw [show yb r + el r * YF θ r (2*Real.pi*s) - Yi = (yb r - Yi) + el r * YF θ r (2*Real.pi*s) by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos (elpos r)]
      exact mul_le_mul_of_nonneg_left b2 (elpos r).le
  · intro t ht s
    obtain ⟨r, hr, e⟩ := hsurj t ht
    have hFr := hF (r+1) (by linarith)
    have ho : ∀ x, XF θ r (-x) = - XF θ r x ∧ YF θ r (-x) = YF θ r x := by
      intro x
      constructor
      · unfold XF
        have := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun y => Real.cos (θ r y))
        simp only [hFr.θ_odd, Real.cos_neg, neg_zero] at this
        rw [this, ← intervalIntegral.integral_symm]
      · unfold YF
        have := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun y => Real.sin (θ r y))
        simp only [hFr.θ_odd, Real.sin_neg, neg_zero, intervalIntegral.integral_neg] at this
        rw [intervalIntegral.integral_symm, ← this, neg_neg]
    rw [← e, hG, hG, show 2*Real.pi*(-s) = -(2*Real.pi*s) by ring, (ho _).1, (ho _).2]
    ext <;> simp
  · intro s
    have := hG 0 s
    rw [tm0, el0, yb0] at this
    exact this
  · rw [hσ]; field_simp

end


/-! ## Fourier coefficients of smooth periodic functions -/

noncomputable def cf (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..2*Real.pi, Complex.exp (-(n*x*Complex.I)) * f x

lemma exp_norm (n : ℤ) (x : ℝ) : ‖Complex.exp (-(n*x*Complex.I))‖ = 1 := by
  rw [show -((n:ℂ)*x*Complex.I) = ((-(n*x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma cf_parts {f f' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hp : ∀ x, f (x+2*Real.pi) = f x) (n : ℤ) : cf f' n = n*Complex.I*cf f n := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (-(n*x*Complex.I)))
      (Complex.exp (-(n*x*Complex.I)) * (-(n*Complex.I))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -((n:ℂ)*x*Complex.I)) (-(n*Complex.I)) x := by
      refine (((hasDerivAt_id x).ofReal_comp.const_mul (n:ℂ)).mul_const Complex.I).fun_neg.congr_deriv ?_
      simp
    exact h1.cexp
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*Real.pi)
    (fun x _ => (he x).mul (hd x)) ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (-(n*x*Complex.I)) * (-(n*Complex.I)) * f x + Complex.exp (-(n*x*Complex.I)) * f' x).intervalIntegrable _ _)
  have h2 : f (2*Real.pi) = f 0 := by have := hp 0; rwa [zero_add] at this
  have h3 : Complex.exp (-((n:ℂ)*((2*Real.pi:ℝ):ℂ)*Complex.I)) = 1 := by
    rw [show -((n:ℂ)*((2*Real.pi:ℝ):ℂ)*Complex.I) = ((-n:ℤ):ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  simp only [Pi.mul_apply] at h1
  rw [h2, h3] at h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, sub_self] at h1
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (-(n*x*Complex.I)) * (-(n*Complex.I)) * f x).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => Complex.exp (-(n*x*Complex.I)) * f' x).intervalIntegrable _ _)] at h1
  have h4 : ∫ x in (0:ℝ)..2*Real.pi, Complex.exp (-(n*x*Complex.I)) * (-(n*Complex.I)) * f x
      = -(n*Complex.I) * cf f n := by
    unfold cf
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [h4] at h1
  unfold cf at *
  linear_combination h1

lemma cf_decay (k : ℕ) : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → (∀ x, f (x+2*Real.pi) = f x) →
    ∃ C, ∀ n : ℤ, |(n:ℝ)|^k * ‖cf f n‖ ≤ C := by
  induction k with
  | zero =>
    intro f hf hp
    obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := 2*Real.pi)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨M*|2*Real.pi-0|, fun n => ?_⟩
    rw [pow_zero, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [norm_mul, exp_norm, one_mul]
    exact hM x (uIoc_subset_uIcc hx)
  | succ k ih =>
    intro f hf hp
    have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
      (hf.differentiable (by simp) x).hasDerivAt
    have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    have hp' : ∀ x, deriv f (x+2*Real.pi) = deriv f x := by
      intro x
      have h1 := (hd (x+2*Real.pi)).comp_add_const x (2*Real.pi)
      rw [show (fun x => f (x+2*Real.pi)) = f from funext hp] at h1
      exact h1.unique (hd x)
    obtain ⟨C, hC⟩ := ih hf' hp'
    refine ⟨C, fun n => ?_⟩
    have h2 := hC n
    rw [cf_parts hd hf'.continuous hp n, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_intCast] at h2
    calc _ = |(n:ℝ)|^k * (|(n:ℝ)| * ‖cf f n‖) := by ring
      _ ≤ C := h2

lemma cf_rapid {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, f (x+2*Real.pi) = f x) (s : ℝ) :
    ∃ C, ∀ n : ℤ, ‖cf f n‖ ≤ C * q s n := by
  obtain ⟨k, hk⟩ := exists_nat_ge s
  obtain ⟨C, hC⟩ := cf_decay k hf hp
  obtain ⟨C0, hC0⟩ := cf_decay 0 hf hp
  have hC' : 0 ≤ C := le_trans (by positivity) (hC 0)
  have hC0' : 0 ≤ C0 := le_trans (by positivity) (hC0 0)
  refine ⟨2^k*C + C0, fun n => ?_⟩
  have hq : q k n ≤ q s n := q_anti hk n
  have hqp := q_pos (k:ℝ) n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity))
  have e : q k n * (1+|(n:ℝ)|)^k = 1 := by
    unfold q; rw [Real.rpow_neg (base_pos n).le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_pos (base_pos n) k).ne'
  have h1 : (1+|(n:ℝ)|)^k * ‖cf f n‖ ≤ 2^k*C + C0 := by
    rcases eq_or_ne n 0 with rfl | h
    · have := hC0 0
      simp only [pow_zero, one_mul, Int.cast_zero, abs_zero, add_zero, one_pow] at this ⊢
      have : 0 ≤ 2^k*C := by positivity
      linarith
    · have h2 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h
      have h3 : (1+|(n:ℝ)|)^k ≤ (2*|(n:ℝ)|)^k := pow_le_pow_left₀ (by positivity) (by linarith) k
      calc _ ≤ (2*|(n:ℝ)|)^k * ‖cf f n‖ := by gcongr
        _ = 2^k * (|(n:ℝ)|^k * ‖cf f n‖) := by rw [mul_pow]; ring
        _ ≤ 2^k * C := by gcongr; exact hC n
        _ ≤ _ := by linarith
  calc ‖cf f n‖ = q k n * ((1+|(n:ℝ)|)^k * ‖cf f n‖) := by rw [← mul_assoc, e, one_mul]
    _ ≤ q k n * (2^k*C+C0) := by gcongr
    _ = _ := mul_comm _ _

lemma cf_sum {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : ∀ x, f (x+2*Real.pi) = f x) (x : ℝ) :
    HasSum (fun n : ℤ => (1/(2*Real.pi) : ℂ) * cf f n * Complex.exp (n*x*Complex.I)) (f x) := by
  have : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  have hper : Function.Periodic f (2*Real.pi) := hp
  let F : C(AddCircle (2*Real.pi), ℂ) := ⟨hper.lift, by
    refine continuous_coinduced_dom.2 ?_
    exact hf.continuous⟩
  have hF : ∀ x : ℝ, F (x : AddCircle (2*Real.pi)) = f x := fun x => rfl
  have hfou : ∀ (n : ℤ) (x : ℝ), fourier n (x : AddCircle (2*Real.pi)) = Complex.exp (n*x*Complex.I) := by
    intro n x
    rw [fourier_coe_apply]
    congr 1
    have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have hco : ∀ n, fourierCoeff F n = (1/(2*Real.pi) : ℂ) * cf f n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add]
    unfold cf
    rw [Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [hfou, hF, smul_eq_mul]
    push_cast; ring_nf
  have hs : Summable (fourierCoeff F) := by
    obtain ⟨C, hC⟩ := cf_rapid hf hp 2
    refine Summable.of_norm_bounded (((summable_q (s := 2) (by norm_num)).mul_left C).mul_left ‖(1/(2*Real.pi) : ℂ)‖) (fun n => ?_)
    rw [hco, norm_mul]; gcongr; exact hC n
  have := has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle (2*Real.pi))
  rw [hF] at this
  refine this.congr_fun ?_ |> id
  intro n
  rw [hco, hfou, smul_eq_mul]

/-- sine series of a smooth odd periodic function -/
lemma sine_series {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hp : ∀ x, η (x+2*Real.pi) = η x)
    (ho : ∀ x, η (-x) = - η x) : ∃ β : ℤ → ℝ, (∀ s, ∃ C, ∀ n, |β n| ≤ C * q s n) ∧
      (∀ n, β (-n) = - β n) ∧ ∀ x, η x = T1 (-(Real.pi/2)) β x := by
  let f : ℝ → ℂ := fun x => (η x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hη
  have hfp : ∀ x, f (x+2*Real.pi) = f x := fun x => by simp only [f]; rw [hp]
  let β : ℤ → ℝ := fun n => 1/(2*Real.pi) * ∫ x in (0:ℝ)..2*Real.pi, Real.sin (n*x) * η x
  have hηc := hη.continuous
  -- the cosine part vanishes
  have hA : ∀ n : ℤ, ∫ x in (0:ℝ)..2*Real.pi, Real.cos (n*x) * η x = 0 := by
    intro n
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*Real.pi)
      (fun x => Real.cos (n*x) * η x) (2*Real.pi)
    rw [sub_self, sub_zero] at h1
    have h2 : ∀ x, Real.cos (n*(2*Real.pi-x)) * η (2*Real.pi-x) = -(Real.cos (n*x) * η x) := by
      intro x
      rw [show 2*Real.pi - x = -x + 2*Real.pi by ring, hp, ho,
        show (n:ℝ)*(-x+2*Real.pi) = -(n*x) + n*(2*Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      ring
    simp only [h2, intervalIntegral.integral_neg] at h1
    linarith
  have hcf : ∀ n : ℤ, (1/(2*Real.pi) : ℂ) * cf f n = -(Complex.I * β n) := by
    intro n
    have e : cf f n = ((∫ x in (0:ℝ)..2*Real.pi, Real.cos (n*x) * η x : ℝ) : ℂ)
        - Complex.I * ((∫ x in (0:ℝ)..2*Real.pi, Real.sin (n*x) * η x : ℝ) : ℂ) := by
      unfold cf
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [f]
        rw [show -((n:ℂ)*x*Complex.I) = ((-(n*x):ℝ):ℂ)*Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      · exact (by fun_prop : Continuous fun x : ℝ => ((Real.cos (n*x) * η x : ℝ) : ℂ)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x : ℝ => Complex.I * ((Real.sin (n*x) * η x : ℝ) : ℂ)).intervalIntegrable _ _
    rw [e, hA]
    simp only [β]; push_cast; ring
  refine ⟨β, fun s => ?_, fun n => ?_, fun x => ?_⟩
  · obtain ⟨C, hC⟩ := cf_rapid hf hfp s
    refine ⟨‖(1/(2*Real.pi) : ℂ)‖ * C, fun n => ?_⟩
    have h1 : |β n| = ‖(1/(2*Real.pi) : ℂ) * cf f n‖ := by
      rw [hcf, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, norm_mul, mul_assoc]; gcongr; exact hC n
  · simp only [β]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce; push_cast; rw [neg_mul, Real.sin_neg]; ring
  · have h1 := (cf_sum hf hfp x).mapL Complex.reCLM
    have h2 : ∀ n : ℤ, Complex.reCLM ((1/(2*Real.pi) : ℂ) * cf f n * Complex.exp (n*x*Complex.I))
        = β n * Real.cos (n*x + -(Real.pi/2)) := by
      intro n
      rw [hcf, show (n:ℂ)*x*Complex.I = ((n*x:ℝ):ℂ)*Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← sub_eq_add_neg,
        Real.cos_sub_pi_div_two]
      have : -(Complex.I * (β n:ℂ)) * (((Real.cos (n*x):ℝ):ℂ) + ((Real.sin (n*x):ℝ):ℂ)*Complex.I)
        = ((β n * Real.sin (n*x) : ℝ):ℂ) + ((-(β n * Real.cos (n*x)) : ℝ):ℂ) * Complex.I := by
        push_cast; linear_combination (-(β n:ℂ) * Complex.sin (n*x)) * Complex.I_sq
      rw [this]
      simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    simp only [h2] at h1
    have h3 : Complex.reCLM (f x) = η x := by simp [f]
    rw [h3] at h1
    exact h1.tsum_eq.symm


/-! ## From a symmetric embedded curve to its flow -/

lemma arctan_upper {z : ℝ} (hz : 0 ≤ z) : Real.arctan z ≤ z - z^3/(3*(1+z^2)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x - x^3/(3*(1+z^2)) - Real.arctan x)
      (1 - x^2/(1+z^2) - 1/(1+x^2)) x := by
    intro x
    have h3 : HasDerivAt (fun x : ℝ => x^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
    refine (((hasDerivAt_id x).sub (h3.div_const (3*(1+z^2)))).sub (Real.hasDerivAt_arctan x)).congr_deriv ?_
    have : 1+z^2 ≠ 0 := by positivity
    field_simp
  have mono : MonotoneOn (fun x : ℝ => x - x^3/(3*(1+z^2)) - Real.arctan x) (Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have h1 : x^2 ≤ z^2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
    have h2 : x^2/(1+z^2) ≤ x^2/(1+x^2) := by gcongr
    have h3 : 1 - x^2/(1+x^2) - 1/(1+x^2) = 0 := by field_simp; ring
    linarith
  have := mono ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
  simp at this; linarith

lemma ff_upper {a K l : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (haK : Real.pi*K ≤ a) (hl : 0 ≤ l) (hlp : l ≤ Real.pi)
    (hKl : K*l ≤ 1) : ff a l ≤ l - K^2*l^3/6 := by
  have hpi := Real.pi_pos
  set S := Real.sin (l/2) with hS
  have h1 : l/Real.pi ≤ S := by
    have := Real.mul_le_sin (x := l/2) (by linarith) (by linarith)
    calc l/Real.pi = 2/Real.pi*(l/2) := by field_simp
      _ ≤ _ := this
  have h2 : S ≤ l/2 := Real.sin_le (by linarith)
  have hS0 : 0 ≤ S := le_trans (by positivity) h1
  set z := a*S with hz
  have hz0 : 0 ≤ z := by positivity
  have h3 := arctan_upper hz0
  have h4 : ff a l ≤ 2/a*(z - z^3/(3*(1+z^2))) := by unfold ff; gcongr
  have h5 : 2/a*(z - z^3/(3*(1+z^2))) = 2*S*(1 - z^2/(3*(1+z^2))) := by rw [hz]; field_simp
  have hKlz : K*l ≤ z := by
    have : l ≤ Real.pi*S := by rwa [div_le_iff₀ hpi, mul_comm] at h1
    calc K*l ≤ K*(Real.pi*S) := by gcongr
      _ = (Real.pi*K)*S := by ring
      _ ≤ _ := by rw [hz]; gcongr
  have hKl0 : 0 ≤ K*l := by positivity
  have h6 : (K*l)^2/6 ≤ z^2/(3*(1+z^2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have a1 : (K*l)^2 ≤ z^2 := pow_le_pow_left₀ hKl0 hKlz 2
    have a2 : (K*l)^2 ≤ 1 := pow_le_one₀ hKl0 hKl
    nlinarith [sq_nonneg z]
  have h7 : 0 ≤ 1 - z^2/(3*(1+z^2)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith [sq_nonneg z]
  calc ff a l ≤ 2*S*(1 - z^2/(3*(1+z^2))) := h4.trans (le_of_eq h5)
    _ ≤ l*(1 - z^2/(3*(1+z^2))) := by gcongr; linarith
    _ ≤ l*(1-(K*l)^2/6) := by gcongr
    _ = _ := by ring

section
open OMA.S_mo_491098

structure InitC (c1 c2 v th : ℝ → ℝ) : Prop where
  v_smooth : ContDiff ℝ ∞ v
  th_smooth : ContDiff ℝ ∞ th
  v_pos : ∀ s, 0 < v s
  v_per : ∀ s, v (s+2*Real.pi) = v s
  v_even : ∀ s, v (-s) = v s
  th_per : ∀ s, th (s+2*Real.pi) = th s + 2*Real.pi
  th_odd : ∀ s, th (-s) = - th s
  d1 : ∀ s, HasDerivAt c1 (v s * Real.cos (th s)) s
  d2 : ∀ s, HasDerivAt c2 (v s * Real.sin (th s)) s
  c1_zero : c1 0 = 0
  per1 : ∀ s, c1 (s+2*Real.pi) = c1 s
  per2 : ∀ s, c2 (s+2*Real.pi) = c2 s
  inj : ∀ s, ∀ l ∈ Ioo 0 (2*Real.pi), c1 (s+l) = c1 s → c2 (s+l) = c2 s → False

/-- the chord-arc condition holds initially for a large parameter -/
lemma init_chord {θ0 X Y : ℝ → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hX : ∀ x, HasDerivAt X (Real.cos (θ0 x)) x)
    (hY : ∀ x, HasDerivAt Y (Real.sin (θ0 x)) x) (hlip : ∀ x r, |θ0 (x+r) - θ0 x| ≤ K*|r|)
    (pX : ∀ x, X (x+2*Real.pi) = X x) (pY : ∀ x, Y (x+2*Real.pi) = Y x)
    (hinj : ∀ x, ∀ l ∈ Ioo 0 (2*Real.pi), 0 < (X (x+l) - X x)^2 + (Y (x+l) - Y x)^2) :
    ∃ A0 > 0, ∀ x, ∀ l ∈ Icc 0 (2*Real.pi), ff A0 l ≤ Real.sqrt ((X (x+l) - X x)^2 + (Y (x+l) - Y x)^2) := by
  have hpi := Real.pi_pos
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun x => (hX x).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun x => (hY x).continuousAt
  let D : ℝ → ℝ → ℝ := fun x l => (X (x+l) - X x)^2 + (Y (x+l) - Y x)^2
  have hDp : ∀ l, Function.Periodic (fun x => D x l) (2*Real.pi) := by
    intro l x
    show D (x+2*Real.pi) l = D x l
    simp only [D]
    rw [show x+2*Real.pi+l = (x+l)+2*Real.pi by ring, pX, pX, pY, pY]
  have hDf : ∀ x l, D (x+l) (2*Real.pi-l) = D x l := by
    intro x l
    simp only [D]
    rw [show x+l+(2*Real.pi-l) = x+2*Real.pi by ring, pX, pY]; ring
  -- short chords
  have short : ∀ x l, 0 ≤ l → l - K^2*l^3/6 ≤ Real.sqrt (D x l) := by
    intro x l hl
    set c := Real.cos (θ0 x)
    set s := Real.sin (θ0 x)
    have hd : ∀ r, HasDerivAt (fun r => (X (x+r) - X x)*c + (Y (x+r) - Y x)*s - (r - K^2*r^3/6))
        (Real.cos (θ0 (x+r) - θ0 x) - (1 - K^2*r^2/2)) r := by
      intro r
      have h1 := hcomp (g := fun r => x+r) (hX (x+r)) ((hasDerivAt_id r).const_add x)
      have h2 := hcomp (g := fun r => x+r) (hY (x+r)) ((hasDerivAt_id r).const_add x)
      have h3 : HasDerivAt (fun x : ℝ => x^3) (3*r^2) r := by simpa using hasDerivAt_pow 3 r
      refine ((((h1.sub_const _).mul_const _).add ((h2.sub_const _).mul_const _)).sub
        ((hasDerivAt_id r).sub ((h3.const_mul (K^2)).div_const 6))).congr_deriv ?_
      rw [Real.cos_sub]; ring
    have mono : MonotoneOn (fun r => (X (x+r) - X x)*c + (Y (x+r) - Y x)*s - (r - K^2*r^3/6)) (Icc 0 l) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun r _ => ?_)
      rw [(hd r).deriv]
      have h1 := hlip x r
      have h3 := Real.one_sub_sq_div_two_le_cos (x := θ0 (x+r) - θ0 x)
      have h4 : (θ0 (x+r) - θ0 x)^2 ≤ (K*|r|)^2 := by rw [← sq_abs]; gcongr
      rw [mul_pow, sq_abs] at h4
      linarith
    have h1 := mono ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
    simp at h1
    have h2 : (X (x+l) - X x)*c + (Y (x+l) - Y x)*s ≤ Real.sqrt (D x l) := by
      apply Real.le_sqrt_of_sq_le
      have hsc : s^2+c^2 = 1 := Real.sin_sq_add_cos_sq _
      have e : D x l = ((X (x+l) - X x)*c + (Y (x+l) - Y x)*s)^2 + ((X (x+l) - X x)*s - (Y (x+l) - Y x)*c)^2 := by
        calc D x l = D x l*(s^2+c^2) := by rw [hsc, mul_one]
          _ = _ := by simp only [D]; ring
      rw [e]; nlinarith [sq_nonneg ((X (x+l) - X x)*s - (Y (x+l) - Y x)*c)]
    linarith
  set l0 := min (1/(K+1)) 1 with hl0
  have hl00 : 0 < l0 := by positivity
  have hl0p : l0 ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_gt_three])
  have hl0K : K*l0 ≤ 1 := by
    calc K*l0 ≤ K*(1/(K+1)) := by gcongr; exact min_le_left _ _
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hDc : Continuous fun p : ℝ × ℝ => D p.1 p.2 := by simp only [D]; fun_prop
  obtain ⟨p, hp, hpm⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) (2*Real.pi) ×ˢ Icc l0 (2*Real.pi-l0))).exists_isMinOn
    ⟨(0, l0), ⟨le_rfl, by linarith⟩, le_rfl, by linarith⟩ hDc.continuousOn
  have hpd : 0 < D p.1 p.2 := hinj p.1 p.2 ⟨hl00.trans_le hp.2.1, by linarith [hp.2.2]⟩
  set d0 := Real.sqrt (D p.1 p.2) with hd0
  have hd00 : 0 < d0 := Real.sqrt_pos.2 hpd
  set A0 := max (Real.pi*K) (max (Real.pi/d0) 1) with hA0
  have hA1 : 1 ≤ A0 := (le_max_right _ _).trans (le_max_right _ _)
  have hA00 : 0 < A0 := by linarith
  refine ⟨A0, hA00, fun x l hl => ?_⟩
  have near : ∀ x l, 0 ≤ l → l ≤ l0 → ff A0 l ≤ Real.sqrt (D x l) := by
    intro x l h1 h2
    exact (ff_upper hA00 hK0 (le_max_left _ _) h1 (h2.trans hl0p)
      (le_trans (by gcongr) hl0K)).trans (short x l h1)
  show ff A0 l ≤ Real.sqrt (D x l)
  rcases le_total l l0 with h1 | h1
  · exact near x l hl.1 h1
  rcases le_total (2*Real.pi-l0) l with h2 | h2
  · rw [← hDf x l, ← ff_symm]
    exact near (x+l) _ (by linarith [hl.2]) (by linarith)
  · obtain ⟨x', hx', e⟩ := (hDp l).exists_mem_Ico₀ (by linarith) x
    rw [e]
    have h3 : D p.1 p.2 ≤ D x' l := hpm (show (x', l) ∈ _ from ⟨⟨hx'.1, hx'.2.le⟩, h1, h2⟩)
    refine le_trans ?_ (Real.sqrt_le_sqrt h3)
    have h4 : ff A0 l ≤ 2/A0*(Real.pi/2) := by
      unfold ff; gcongr; exact (Real.arctan_lt_pi_div_two _).le
    have h5 : Real.pi/d0 ≤ A0 := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hd00] at h5
    refine h4.trans ?_
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    linarith

theorem exists_flow {c1 c2 v th : ℝ → ℝ} (h : InitC c1 c2 v th) :
    ∃ (G : Evolution) (σ : ℝ) (q : Plane), IsShortening G σ ∧ ExtinguishesAt G σ q ∧
      (∀ t ∈ Ico 0 σ, ∀ s, G t (-s) = (-(G t s).1, (G t s).2)) ∧
      (∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ g (2*Real.pi) = 2*Real.pi ∧
        ∀ s, G 0 s = (c1 (g (2*Real.pi*s)), c2 (g (2*Real.pi*s)))) ∧
      4*Real.pi*σ = ∫ s in (0:ℝ)..2*Real.pi,
        (c1 s * (v s * Real.sin (th s)) - (c2 s - c2 0) * (v s * Real.cos (th s))) := by
  have hpi := Real.pi_pos
  have hvc := h.v_smooth.continuous
  have hthc := h.th_smooth.continuous
  set e0 := (∫ r in (0:ℝ)..2*Real.pi, v r)/(2*Real.pi) with he0
  have he : 0 < e0 := div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on
    (hvc.intervalIntegrable _ _) (fun x _ => h.v_pos x) (by linarith)) (by linarith)
  let φ : ℝ → ℝ := fun s => (∫ r in (0:ℝ)..s, v r)/e0
  have dφ : ∀ s, HasDerivAt φ (v s/e0) s := fun s =>
    ((hvc.integral_hasStrictDerivAt 0 s).hasDerivAt).div_const e0
  have φ0 : φ 0 = 0 := by simp [φ]
  have φ1 : φ (2*Real.pi) = 2*Real.pi := by
    simp only [φ]; rw [div_eq_iff he.ne', he0]; field_simp
  have φp : ∀ s, φ (s+2*Real.pi) = φ s + 2*Real.pi := by
    intro s
    have hd : ∀ x, HasDerivAt (fun x => φ (x+2*Real.pi) - φ x) 0 x := fun x => by
      have := ((dφ (x+2*Real.pi)).comp_add_const x (2*Real.pi)).sub (dφ x)
      rw [h.v_per, sub_self] at this; exact this
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s 0
    simp only [zero_add, φ0, φ1] at this
    linarith
  have φo : ∀ s, φ (-s) = - φ s := by
    intro s
    have hd : ∀ x, HasDerivAt (fun x => φ (-x) + φ x) 0 x := fun x => by
      have := (hcomp (dφ (-x)) (hasDerivAt_neg x)).add (dφ x)
      rw [h.v_even] at this; exact this.congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s 0
    simp only [neg_zero, φ0] at this
    linarith
  have φc : Continuous φ := continuous_iff_continuousAt.2 fun s => (dφ s).continuousAt
  have φn : ∀ n : ℕ, φ (2*Real.pi*n) = 2*Real.pi*n := by
    intro n
    induction n with
    | zero => simpa using φ0
    | succ n ih => push_cast; rw [mul_add, mul_one, φp, ih]
  have φs : ∀ y, ∃ s, φ s = y := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_ge (|y|/(2*Real.pi))
    rw [div_le_iff₀ (by positivity)] at hn
    have h1 := abs_le.1 (hn.trans (le_of_eq (mul_comm _ _)))
    have h2 : -(2*Real.pi*n) ≤ 2*Real.pi*n := by
      have : 0 ≤ 2*Real.pi*n := by positivity
      linarith
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc h2 φc.continuousOn
      (show y ∈ Icc _ _ by rw [φo, φn]; exact h1)
    exact ⟨s, hs⟩
  obtain ⟨g, hg, dg, sg⟩ := inv_fn dφ (hvc.div_const e0) (fun s => div_pos (h.v_pos s) he)
  have φsm : ContDiff ℝ ∞ φ := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun s => (dφ s).differentiableAt, by
      rw [show deriv φ = fun s => v s/e0 from funext fun s => (dφ s).deriv]
      exact h.v_smooth.div_const e0⟩
  have gsm : ContDiff ℝ ∞ g := by
    rw [contDiff_infty]
    intro k
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨s, rfl⟩ := φs y
    exact sg s k ((contDiff_infty.1 φsm k).contDiffAt)
  have hφg : ∀ y, φ (g y) = y := fun y => by obtain ⟨s, rfl⟩ := φs y; rw [hg]
  have gp : ∀ y, g (y+2*Real.pi) = g y + 2*Real.pi := fun y => by
    obtain ⟨s, rfl⟩ := φs y; rw [← φp, hg, hg]
  have go : ∀ y, g (-y) = - g y := fun y => by obtain ⟨s, rfl⟩ := φs y; rw [← φo, hg, hg]
  have g0 : g 0 = 0 := by rw [← φ0, hg, φ0]
  have g1 : g (2*Real.pi) = 2*Real.pi := by have := gp 0; rwa [zero_add, g0, zero_add] at this
  have dg' : ∀ y, HasDerivAt g (e0/v (g y)) y := fun y => by
    have := dg (g y); rw [hφg] at this; rwa [inv_div] at this
  have gmono : StrictMono g := strictMono_of_deriv_pos fun y => by
    rw [(dg' y).deriv]; exact div_pos he (h.v_pos _)
  let θ0 : ℝ → ℝ := fun y => th (g y)
  have θsm : ContDiff ℝ ∞ θ0 := h.th_smooth.comp gsm
  obtain ⟨β, hβr, hβo, hβs⟩ := sine_series (η := fun y => θ0 y - y) (θsm.sub contDiff_id)
    (fun y => by simp only [θ0]; rw [gp, h.th_per]; ring)
    (fun y => by simp only [θ0]; rw [go, h.th_odd]; ring)
  let a0 : ℤ → ℝ := fun n => if n = 0 then 1 else n * β n
  have hβ0 : β 0 = 0 := by have := hβo 0; rw [neg_zero] at this; linarith
  have hdd : ∀ n, dd a0 n = β n := by
    intro n
    unfold dd; simp only [a0]
    split_ifs with hn
    · subst hn; simp [hβ0]
    · have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp
  have hth0 : ∀ x, th0 a0 x = θ0 x := by
    intro x
    unfold th0
    rw [T1_congr hdd, ← hβs]; ring
  have ha0r : ∀ s, ∃ C, ∀ n, |a0 n| ≤ C * q s n := by
    intro s
    obtain ⟨C, hC⟩ := hβr (s+1)
    have hC0 : 0 ≤ C := nonneg_of_bd hC
    refine ⟨C+1, fun n => ?_⟩
    simp only [a0]
    split_ifs with hn
    · subst hn; simp [q]; exact hC0
    · rw [abs_mul]
      have h1 : q (s+1) n * (1 + |(n:ℝ)|) = q s n := by rw [← q_neg_one, ← q_add]; ring_nf
      have h2 := q_pos s n
      calc _ ≤ (1+|(n:ℝ)|) * (C*q (s+1) n) := by gcongr; linarith; exact hC n
        _ = C * q s n := by rw [← h1]; ring
        _ ≤ _ := by nlinarith
  have ha0e : ∀ n, a0 (-n) = a0 n := by
    intro n
    simp only [a0, neg_eq_zero]
    split_ifs with hn
    · rfl
    · rw [hβo]; push_cast; ring
  have ha00 : a0 0 = 1 := by simp [a0]
  -- the normalized curve
  let X : ℝ → ℝ := fun x => (c1 (g x))/e0
  let Y : ℝ → ℝ := fun x => (c2 (g x) - c2 0)/e0
  have dX : ∀ x, HasDerivAt X (Real.cos (θ0 x)) x := fun x => by
    refine ((hcomp (h.d1 (g x)) (dg' x)).div_const e0).congr_deriv ?_
    have := (h.v_pos (g x)).ne'
    simp only [θ0]; field_simp
  have dY : ∀ x, HasDerivAt Y (Real.sin (θ0 x)) x := fun x => by
    refine (((hcomp (h.d2 (g x)) (dg' x)).sub_const (c2 0)).div_const e0).congr_deriv ?_
    have := (h.v_pos (g x)).ne'
    simp only [θ0]; field_simp
  have θ0c := θsm.continuous
  have hXF : ∀ x, XF (fun _ => th0 a0) 0 x = X x := by
    intro x
    unfold XF
    simp only [hth0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dX x)
      ((Real.continuous_cos.comp θ0c).intervalIntegrable _ _)]
    simp [X, g0, h.c1_zero]
  have hYF : ∀ x, YF (fun _ => th0 a0) 0 x = Y x := by
    intro x
    unfold YF
    simp only [hth0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dY x)
      ((Real.continuous_sin.comp θ0c).intervalIntegrable _ _)]
    simp [Y, g0]
  have pX : ∀ x, X (x+2*Real.pi) = X x := fun x => by simp only [X]; rw [gp, h.per1]
  have pY : ∀ x, Y (x+2*Real.pi) = Y x := fun x => by simp only [Y]; rw [gp, h.per2]
  -- Lipschitz bound
  obtain ⟨K, hK0, hlip⟩ : ∃ K ≥ 0, ∀ x r, |θ0 (x+r) - θ0 x| ≤ K*|r| := by
    have hdθ : ∀ x, HasDerivAt θ0 (deriv θ0 x) x := fun x => (θsm.differentiable (by simp) x).hasDerivAt
    have hdc : Continuous (deriv θ0) := (contDiff_infty_iff_deriv.1 θsm).2.continuous
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*Real.pi)).exists_bound_of_continuousOn hdc.continuousOn
    have hper : Function.Periodic (deriv θ0) (2*Real.pi) := by
      intro x
      have h1 := (hdθ (x+2*Real.pi)).comp_add_const x (2*Real.pi)
      have h2 : (fun x => θ0 (x+2*Real.pi)) = fun x => θ0 x + 2*Real.pi := funext fun y => by
        simp only [θ0]; rw [gp, h.th_per]
      rw [h2] at h1
      exact h1.unique ((hdθ x).add_const _)
    have hMa : ∀ x, ‖deriv θ0 x‖ ≤ M := fun x => by
      obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ (by linarith) x
      rw [e]; exact hM y ⟨hy.1, hy.2.le⟩
    refine ⟨M, (norm_nonneg _).trans (hMa 0), fun x r => ?_⟩
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := θ0) (s := univ) (C := M)
      (fun x _ => (hdθ x).hasDerivWithinAt) (fun x _ => hMa x) convex_univ (mem_univ x) (mem_univ (x+r))
    simpa using this
  have hemb : ∀ x, ∀ l ∈ Ioo 0 (2*Real.pi), 0 < (X (x+l) - X x)^2 + (Y (x+l) - Y x)^2 := by
    intro x l hl
    by_contra hcon
    have h1 : (X (x+l) - X x)^2 = 0 := by nlinarith [sq_nonneg (X (x+l) - X x), sq_nonneg (Y (x+l) - Y x)]
    have h2 : (Y (x+l) - Y x)^2 = 0 := by nlinarith [sq_nonneg (X (x+l) - X x), sq_nonneg (Y (x+l) - Y x)]
    have h3 : c1 (g (x+l)) = c1 (g x) := by
      have := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
      exact (div_left_inj' he.ne').1 this
    have h4 : c2 (g (x+l)) = c2 (g x) := by
      have := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
      exact sub_left_inj.1 ((div_left_inj' he.ne').1 this)
    refine h.inj (g x) (g (x+l) - g x) ⟨sub_pos.2 (gmono (by linarith [hl.1])), ?_⟩ ?_ ?_
    · have := gmono (show x+l < x+2*Real.pi by linarith [hl.2])
      rw [gp] at this; linarith
    · rw [add_sub_cancel]; exact h3
    · rw [add_sub_cancel]; exact h4
  obtain ⟨A0, hA0, hch⟩ := init_chord hK0 dX dY hlip pX pY hemb
  have hcl : XF (fun _ => th0 a0) 0 (2*Real.pi) = 0 := by
    rw [hXF]; have := pX 0; rw [zero_add] at this; rw [this]; simp [X, g0, h.c1_zero]
  obtain ⟨u, ux, W, θ, m, Kf, hF, hθ0, hm, hu0, hpos⟩ := global_flow ha0r ha0e ha00 hcl hA0
    (fun x l hl => by unfold dsq; rw [hXF, hXF, hYF, hYF]; exact hch x l hl)
  have hθ0' : θ 0 = θ0 := funext fun x => (hθ0 x).trans (hth0 x)
  have eX : ∀ x, XF θ 0 x = X x := fun x => by
    rw [← hXF]; unfold XF; rw [hθ0']; simp only [hth0]
  have eY : ∀ x, YF θ 0 x = Y x := fun x => by
    rw [← hYF]; unfold YF; rw [hθ0']; simp only [hth0]
  obtain ⟨G, σ, q', hS, hE, hsym, hG0, hσ⟩ := reconstruct hF hm hu0 hpos (by rw [hθ0']; exact θsm) he (c2 0)
  refine ⟨G, σ, q', hS, hE, hsym, ⟨g, gsm, g0, g1, fun s => ?_⟩, ?_⟩
  · rw [hG0, eX, eY]
    simp only [X, Y]
    ext
    · show e0*(c1 _/e0) = c1 _
      field_simp
    · show c2 0 + e0*((c2 _ - c2 0)/e0) = c2 _
      field_simp; ring
  · rw [hσ]
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2*Real.pi) (f := g)
      (f' := fun y => e0/v (g y))
      (g := fun s => (c1 s * (v s * Real.sin (th s)) - (c2 s - c2 0) * (v s * Real.cos (th s))))
      (fun y _ => dg' y)
      ((continuous_const.div (hvc.comp gsm.continuous) (fun y => (h.v_pos _).ne')).continuousOn)
      (by
        have h1 : Continuous c1 := continuous_iff_continuousAt.2 fun s => (h.d1 s).continuousAt
        have h2 : Continuous c2 := continuous_iff_continuousAt.2 fun s => (h.d2 s).continuousAt
        fun_prop)
    rw [g0, g1] at hsub
    rw [← hsub]
    unfold ar
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [eX, eY, hθ0']
    have := (h.v_pos (g x)).ne'
    simp only [X, Y, θ0, Function.comp]
    field_simp

end


/-! ## Tangent angles of explicit curves -/

lemma two_arctan {R JJ V : ℝ} (hV : 0 < V) (hV2 : V^2 = R^2+JJ^2) (hp : 0 < V+R) :
    V*Real.cos (2*Real.arctan (JJ/(V+R))) = R ∧ V*Real.sin (2*Real.arctan (JJ/(V+R))) = JJ := by
  set t := JJ/(V+R) with ht
  have h1 := Real.cos_sq_arctan t
  have hs : Real.sin (Real.arctan t) = t*Real.cos (Real.arctan t) := by
    rw [← Real.tan_mul_cos (Real.cos_arctan_pos t).ne', Real.tan_arctan]
  have hD : 1+t^2 = 2*V/(V+R) := by
    rw [ht]; field_simp; nlinarith
  have h2 : Real.cos (Real.arctan t)^2 = (V+R)/(2*V) := by rw [h1, hD, one_div, inv_div]
  constructor
  · rw [Real.cos_two_mul, h2]; field_simp; ring
  · rw [Real.sin_two_mul, hs]
    have : V*(2*(t*Real.cos (Real.arctan t))*Real.cos (Real.arctan t)) = V*2*t*Real.cos (Real.arctan t)^2 := by ring
    rw [this, h2, ht]; field_simp

section
open OMA.S_mo_491098

lemma mkInit {c1 c2 w α g h : ℝ → ℝ} (sw : ContDiff ℝ ∞ w) (sα : ContDiff ℝ ∞ α) (sg : ContDiff ℝ ∞ g)
    (sh : ContDiff ℝ ∞ h) (α_pos : ∀ s, 0 < α s) (g_pos : ∀ s, 0 < g s)
    (wp : ∀ s, w (s+2*Real.pi) = w s) (αp : ∀ s, α (s+2*Real.pi) = α s) (gp : ∀ s, g (s+2*Real.pi) = g s)
    (hp : ∀ s, h (s+2*Real.pi) = h s) (wo : ∀ s, w (-s) = - w s) (αe : ∀ s, α (-s) = α s)
    (ge : ∀ s, g (-s) = g s) (ho : ∀ s, h (-s) = - h s)
    (d1 : ∀ s, HasDerivAt c1 ((α s*Real.cos s)*Real.cos (w s) - (g s*Real.sin s - h s*Real.cos s)*Real.sin (w s)) s)
    (d2 : ∀ s, HasDerivAt c2 ((α s*Real.cos s)*Real.sin (w s) + (g s*Real.sin s - h s*Real.cos s)*Real.cos (w s)) s)
    (c10 : c1 0 = 0) (p1 : ∀ s, c1 (s+2*Real.pi) = c1 s) (p2 : ∀ s, c2 (s+2*Real.pi) = c2 s)
    (inj : ∀ s, ∀ l ∈ Ioo 0 (2*Real.pi), c1 (s+l) = c1 s → c2 (s+l) = c2 s → False) :
    ∃ v th, InitC c1 c2 v th := by
  let R : ℝ → ℝ := fun s => α s*Real.cos s^2 + g s*Real.sin s^2 - h s*(Real.sin s*Real.cos s)
  let JJ : ℝ → ℝ := fun s => (g s - α s)*(Real.sin s*Real.cos s) - h s*Real.cos s^2
  let V : ℝ → ℝ := fun s => Real.sqrt (R s^2 + JJ s^2)
  have slit : ∀ s, JJ s = 0 → 0 < R s := by
    intro s hI
    have sc := Real.sin_sq_add_cos_sq s
    have e : Real.cos s * ((g s - α s)*Real.sin s - h s*Real.cos s) = 0 := by
      rw [← hI]; simp only [JJ]; ring
    rcases mul_eq_zero.1 e with h1 | h1
    · simp only [R]; rw [h1] at sc ⊢
      have : Real.sin s^2 = 1 := by linarith
      rw [this]; have := g_pos s; simp; exact this
    · have : R s = α s := by
        simp only [R]
        linear_combination (α s)*sc + Real.sin s*h1
      rw [this]; exact α_pos s
  have hpos : ∀ s, 0 < R s^2 + JJ s^2 := by
    intro s
    rcases eq_or_ne (JJ s) 0 with h1 | h1
    · have := slit s h1; positivity
    · positivity
  have Vpos : ∀ s, 0 < V s := fun s => Real.sqrt_pos.2 (hpos s)
  have V2 : ∀ s, V s^2 = R s^2 + JJ s^2 := fun s => Real.sq_sqrt (hpos s).le
  have VR : ∀ s, 0 < V s + R s := by
    intro s
    by_contra hcon
    push Not at hcon
    have h1 := Vpos s
    have h2 := V2 s
    have h3 : JJ s^2 ≤ 0 := by nlinarith
    have h4 : JJ s = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    have := slit s h4
    linarith
  let φ : ℝ → ℝ := fun s => 2*Real.arctan (JJ s/(V s+R s))
  have ang := fun s => two_arctan (Vpos s) (V2 s) (VR s)
  have sR : ContDiff ℝ ∞ R := by simp only [R]; fun_prop
  have sI : ContDiff ℝ ∞ JJ := by simp only [JJ]; fun_prop
  have sV : ContDiff ℝ ∞ V := ((sR.pow 2).add (sI.pow 2)).sqrt (fun s => (hpos s).ne')
  have sφ : ContDiff ℝ ∞ φ := contDiff_const.mul
    (Real.contDiff_arctan.comp (sI.div (sV.add sR) (fun s => (VR s).ne')))
  have Rp : ∀ s, R (s+2*Real.pi) = R s := fun s => by
    simp only [R]; rw [αp, gp, hp, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have Ip : ∀ s, JJ (s+2*Real.pi) = JJ s := fun s => by
    simp only [JJ]; rw [αp, gp, hp, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have Re : ∀ s, R (-s) = R s := fun s => by
    simp only [R]; rw [αe, ge, ho, Real.cos_neg, Real.sin_neg]; ring
  have Io : ∀ s, JJ (-s) = - JJ s := fun s => by
    simp only [JJ]; rw [αe, ge, ho, Real.cos_neg, Real.sin_neg]; ring
  have Vp : ∀ s, V (s+2*Real.pi) = V s := fun s => by simp only [V]; rw [Rp, Ip]
  have Ve : ∀ s, V (-s) = V s := fun s => by simp only [V]; rw [Re, Io, neg_sq]
  have cs : ∀ s, V s*Real.cos (s+φ s) = α s*Real.cos s ∧ V s*Real.sin (s+φ s) = g s*Real.sin s - h s*Real.cos s := by
    intro s
    obtain ⟨a1, a2⟩ := ang s
    have a1' : V s*Real.cos (φ s) = R s := a1
    have a2' : V s*Real.sin (φ s) = JJ s := a2
    have sc := Real.sin_sq_add_cos_sq s
    constructor
    · rw [Real.cos_add, show V s*(Real.cos s*Real.cos (φ s) - Real.sin s*Real.sin (φ s)) =
        Real.cos s*(V s*Real.cos (φ s)) - Real.sin s*(V s*Real.sin (φ s)) by ring, a1', a2']
      simp only [R, JJ]
      linear_combination (α s*Real.cos s)*sc
    · rw [Real.sin_add, show V s*(Real.sin s*Real.cos (φ s) + Real.cos s*Real.sin (φ s)) =
        Real.sin s*(V s*Real.cos (φ s)) + Real.cos s*(V s*Real.sin (φ s)) by ring, a1', a2']
      simp only [R, JJ]
      linear_combination (g s*Real.sin s - h s*Real.cos s)*sc
  refine ⟨V, fun s => s + φ s + w s, sV, (contDiff_id.add sφ).add sw, Vpos, Vp, Ve, fun s => ?_, fun s => ?_,
    fun s => ?_, fun s => ?_, c10, p1, p2, inj⟩
  · simp only [φ]; rw [Ip, Vp, Rp, wp]; ring
  · simp only [φ]; rw [Io, Ve, Re, wo, neg_div, Real.arctan_neg]; ring
  · refine (d1 s).congr_deriv ?_
    rw [Real.cos_add, ← (cs s).1, ← (cs s).2]; ring
  · refine (d2 s).congr_deriv ?_
    rw [Real.sin_add, ← (cs s).1, ← (cs s).2]; ring

/-! ## A Green formula for curves in polar coordinates -/

lemma swap_cont {f : ℝ → ℝ → ℝ} (hf : Continuous fun z : ℝ × ℝ => f z.1 z.2) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) : ∫ s in a..b, ∫ l in c..d, f s l = ∫ l in c..d, ∫ s in a..b, f s l := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [MeasureTheory.Measure.prod_restrict]
  have h1 : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => f z.1 z.2) (Icc a b ×ˢ Icc c d)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

noncomputable def kap (A B : Plane → ℝ) (z : Plane) : ℝ := fderiv ℝ B z (1,0) - fderiv ℝ A z (0,1)
noncomputable def Phi (p r : ℝ) : Plane := ((20+r)*Real.sin p, (20+r)*Real.cos p)
noncomputable def Psi (A B : Plane → ℝ) (p r : ℝ) : ℝ :=
  ∫ l in (0:ℝ)..1, kap A B (Phi p (l*r)) * (r*(20+l*r))

lemma chain2 {A : Plane → ℝ} (hA : Differentiable ℝ A) {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => A (x t, y t))
      (fderiv ℝ A (x t, y t) (1,0) * x' + fderiv ℝ A (x t, y t) (0,1) * y') t := by
  have h1 := (hA (x t, y t)).hasFDerivAt.comp_hasDerivAt t (hx.prodMk hy)
  refine h1.congr_deriv ?_
  have : ((x', y') : Plane) = x' • ((1,0) : Plane) + y' • ((0,1) : Plane) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul]; simp [mul_comm]

lemma fd_cont {A : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (v : Plane) : Continuous fun z => fderiv ℝ A z v :=
  (hA.continuous_fderiv (by simp)).clm_apply continuous_const

theorem green {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {p r p' r' : ℝ → ℝ}
    (dp : ∀ s, HasDerivAt p (p' s) s) (dr : ∀ s, HasDerivAt r (r' s) s) (cp' : Continuous p')
    (cr' : Continuous r') (hp : p (2*Real.pi) = p 0) (hr : r (2*Real.pi) = r 0) :
    ∫ s in (0:ℝ)..2*Real.pi, (A (Phi (p s) (r s)) * (r' s*Real.sin (p s) + (20+r s)*p' s*Real.cos (p s)) +
      B (Phi (p s) (r s)) * (r' s*Real.cos (p s) - (20+r s)*p' s*Real.sin (p s))) =
    - ∫ s in (0:ℝ)..2*Real.pi, Psi A B (p s) (r s) * p' s := by
  have hpi := Real.pi_pos
  have cA := hA.continuous
  have cB := hB.continuous
  have dA := hA.differentiable (by simp)
  have dB := hB.differentiable (by simp)
  have cAx := fd_cont hA (1,0)
  have cAy := fd_cont hA (0,1)
  have cBx := fd_cont hB (1,0)
  have cBy := fd_cont hB (0,1)
  have cp : Continuous p := continuous_iff_continuousAt.2 fun s => (dp s).continuousAt
  have cr : Continuous r := continuous_iff_continuousAt.2 fun s => (dr s).continuousAt
  let Z : ℝ → ℝ → Plane := fun l s => ((20+l*r s)*Real.sin (p s), (20+l*r s)*Real.cos (p s))
  let xs : ℝ → ℝ → ℝ := fun l s => l*r' s*Real.sin (p s) + (20+l*r s)*p' s*Real.cos (p s)
  let ys : ℝ → ℝ → ℝ := fun l s => l*r' s*Real.cos (p s) - (20+l*r s)*p' s*Real.sin (p s)
  let f : ℝ → ℝ → ℝ := fun l s => A (Z l s) * xs l s + B (Z l s) * ys l s
  let E : ℝ → ℝ → ℝ := fun l s => r s*(A (Z l s)*Real.sin (p s) + B (Z l s)*Real.cos (p s))
  let dE : ℝ → ℝ → ℝ := fun l s => r' s*(A (Z l s)*Real.sin (p s) + B (Z l s)*Real.cos (p s)) +
    r s*(((fderiv ℝ A (Z l s) (1,0) * xs l s + fderiv ℝ A (Z l s) (0,1) * ys l s)*Real.sin (p s)
      + A (Z l s)*(Real.cos (p s)*p' s)) +
      ((fderiv ℝ B (Z l s) (1,0) * xs l s + fderiv ℝ B (Z l s) (0,1) * ys l s)*Real.cos (p s)
      + B (Z l s)*(-Real.sin (p s)*p' s)))
  let Q : ℝ → ℝ → ℝ := fun l s => kap A B (Z l s) * (r s*(20+l*r s)) * p' s
  have hE : ∀ l s, HasDerivAt (E l) (dE l s) s := by
    intro l s
    have h1 : HasDerivAt (fun s => (20+l*r s)*Real.sin (p s)) (xs l s) s :=
      ((((dr s).const_mul l).const_add 20).mul (dp s).sin).congr_deriv (by simp only [xs]; ring)
    have h2 : HasDerivAt (fun s => (20+l*r s)*Real.cos (p s)) (ys l s) s :=
      ((((dr s).const_mul l).const_add 20).mul (dp s).cos).congr_deriv (by simp only [ys]; ring)
    exact (dr s).mul (((chain2 dA h1 h2).mul (dp s).sin).add ((chain2 dB h1 h2).mul (dp s).cos))
  have hf : ∀ s l, HasDerivAt (fun l => f l s) (dE l s - Q l s) l := by
    intro s l
    have hl : HasDerivAt (fun l : ℝ => 20+l*r s) (r s) l := by
      simpa using ((hasDerivAt_id l).mul_const (r s)).const_add 20
    have h1 : HasDerivAt (fun l => (20+l*r s)*Real.sin (p s)) (r s*Real.sin (p s)) l := hl.mul_const _
    have h2 : HasDerivAt (fun l => (20+l*r s)*Real.cos (p s)) (r s*Real.cos (p s)) l := hl.mul_const _
    have hi := hasDerivAt_id l
    have h3 : HasDerivAt (fun l => xs l s) (r' s*Real.sin (p s) + r s*p' s*Real.cos (p s)) l :=
      (((hi.mul_const (r' s)).mul_const (Real.sin (p s))).add ((hl.mul_const (p' s)).mul_const _)).congr_deriv
        (by ring)
    have h4 : HasDerivAt (fun l => ys l s) (r' s*Real.cos (p s) - r s*p' s*Real.sin (p s)) l :=
      (((hi.mul_const (r' s)).mul_const (Real.cos (p s))).sub ((hl.mul_const (p' s)).mul_const _)).congr_deriv
        (by ring)
    refine (((chain2 dA h1 h2).mul h3).add ((chain2 dB h1 h2).mul h4)).congr_deriv ?_
    have sc := Real.sin_sq_add_cos_sq (p s)
    simp only [dE, Q, kap, Z, xs, ys]
    linear_combination ((fderiv ℝ B ((20+l*r s)*Real.sin (p s), (20+l*r s)*Real.cos (p s)) (1,0)
      - fderiv ℝ A ((20+l*r s)*Real.sin (p s), (20+l*r s)*Real.cos (p s)) (0,1)) * (-(r s*(20+l*r s)*p' s))) * sc
  have cdE : Continuous fun z : ℝ × ℝ => dE z.1 z.2 := by simp only [dE, Z, xs, ys]; fun_prop
  have cQ : Continuous fun z : ℝ × ℝ => Q z.1 z.2 := by simp only [Q, kap, Z]; fun_prop
  have cf : Continuous fun z : ℝ × ℝ => f z.1 z.2 := by simp only [f, Z, xs, ys]; fun_prop
  have sl : ∀ {H : ℝ → ℝ → ℝ}, Continuous (fun z : ℝ × ℝ => H z.1 z.2) → ∀ s, Continuous fun l => H l s :=
    fun {H} hH s => hH.comp (f := fun l : ℝ => ((l, s) : ℝ × ℝ)) (by fun_prop)
  have sl' : ∀ {H : ℝ → ℝ → ℝ}, Continuous (fun z : ℝ × ℝ => H z.1 z.2) → ∀ l, Continuous fun s => H l s :=
    fun {H} hH l => hH.comp (f := fun s : ℝ => ((l, s) : ℝ × ℝ)) (by fun_prop)
  have sw : ∀ {H : ℝ → ℝ → ℝ}, Continuous (fun z : ℝ × ℝ => H z.1 z.2) →
      Continuous fun z : ℝ × ℝ => H z.2 z.1 := fun {H} hH => hH.comp (f := fun z : ℝ × ℝ => (z.2, z.1)) (by fun_prop)
  have pc : ∀ {H : ℝ → ℝ → ℝ}, Continuous (fun z : ℝ × ℝ => H z.1 z.2) →
      Continuous fun s => ∫ l in (0:ℝ)..1, H l s := fun {H} hH =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s l => H l s) (sw hH) _ _
  have h1 : ∀ s, f 1 s - f 0 s = (∫ l in (0:ℝ)..1, dE l s) - ∫ l in (0:ℝ)..1, Q l s := by
    intro s
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun l _ => hf s l)
      (((sl cdE s).sub (sl cQ s)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub ((sl cdE s).intervalIntegrable _ _) ((sl cQ s).intervalIntegrable _ _)] at h5
    exact h5.symm
  have h2 : ∫ s in (0:ℝ)..2*Real.pi, ∫ l in (0:ℝ)..1, dE l s = 0 := by
    rw [swap_cont (f := fun s l => dE l s) (sw cdE) (by linarith) zero_le_one]
    have : ∀ l, ∫ s in (0:ℝ)..2*Real.pi, dE l s = 0 := by
      intro l
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hE l s) ((sl' cdE l).intervalIntegrable _ _)]
      simp only [E, Z, hp, hr, sub_self]
    simp only [this, intervalIntegral.integral_zero]
  have h3 : ∫ s in (0:ℝ)..2*Real.pi, f 0 s = 0 := by
    let a : ℝ → ℝ := fun y => A (20*Real.sin y, 20*Real.cos y)*(20*Real.cos y) - B (20*Real.sin y, 20*Real.cos y)*(20*Real.sin y)
    have ca : Continuous a := by simp only [a]; fun_prop
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2*Real.pi) (f := p) (f' := p') (g := a)
      (fun s _ => dp s) cp'.continuousOn ca
    rw [hp, intervalIntegral.integral_same] at this
    refine Eq.trans (intervalIntegral.integral_congr fun s _ => ?_) this
    simp only [f, a, Z, xs, ys, Function.comp]; ring_nf
  have h4 : ∫ s in (0:ℝ)..2*Real.pi, f 1 s = -∫ s in (0:ℝ)..2*Real.pi, ∫ l in (0:ℝ)..1, Q l s := by
    have h5 : ∫ s in (0:ℝ)..2*Real.pi, (f 1 s - f 0 s) = ∫ s in (0:ℝ)..2*Real.pi,
      ((∫ l in (0:ℝ)..1, dE l s) - ∫ l in (0:ℝ)..1, Q l s) := intervalIntegral.integral_congr fun s _ => h1 s
    rw [intervalIntegral.integral_sub ((sl' cf 1).intervalIntegrable _ _) ((sl' cf 0).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((pc cdE).intervalIntegrable _ _) ((pc cQ).intervalIntegrable _ _), h2, h3] at h5
    linarith
  have e1 : ∀ s, f 1 s = A (Phi (p s) (r s)) * (r' s*Real.sin (p s) + (20+r s)*p' s*Real.cos (p s)) +
      B (Phi (p s) (r s)) * (r' s*Real.cos (p s) - (20+r s)*p' s*Real.sin (p s)) := fun s => by
    simp only [f, Z, xs, ys, Phi, one_mul]
  have e2 : ∀ s, ∫ l in (0:ℝ)..1, Q l s = Psi A B (p s) (r s) * p' s := fun s => by
    unfold Psi; rw [← intervalIntegral.integral_mul_const]; rfl
  simp only [e1, e2] at h4
  exact h4

lemma Psi_eq (A B : Plane → ℝ) (p r : ℝ) : Psi A B p r = ∫ y in (0:ℝ)..r, kap A B (Phi p y)*(20+y) := by
  have := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := fun y => kap A B (Phi p y)*(20+y)) r
  rw [zero_mul, one_mul] at this
  rw [← this]; unfold Psi
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun l _ => by ring

lemma kap_cont {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) : Continuous (kap A B) :=
  (fd_cont hB _).sub (fd_cont hA _)

lemma Psi_lip {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {M : ℝ}
    (hM : ∀ z, |kap A B z| ≤ M) (p : ℝ) {r r' : ℝ} (hr : |r| ≤ 2) (hr' : |r'| ≤ 2) :
    |Psi A B p r - Psi A B p r'| ≤ 22*M*|r-r'| := by
  have hk := kap_cont hA hB
  have hc : Continuous fun y => kap A B (Phi p y)*(20+y) := by unfold Phi; fun_prop
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [Psi_eq, Psi_eq, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := r') (b := r) (C := 22*M)
    (f := fun y => kap A B (Phi p y)*(20+y)) (fun y hy => by
      have h1 := uIoc_subset_uIcc hy
      have h2 : |y| ≤ 2 := by
        have h3 := (convex_Icc (-2:ℝ) 2).ordConnected.uIcc_subset (abs_le.1 hr') (abs_le.1 hr) h1
        exact abs_le.2 h3
      rw [Real.norm_eq_abs, abs_mul]
      have h4 : |20+y| ≤ 22 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by norm_num : (0:ℝ) < 20)]; linarith
      calc _ ≤ M*22 := mul_le_mul (hM _) h4 (abs_nonneg _) hM0
        _ = _ := by ring)
  exact this

lemma Psi_cont {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous fun p => Psi A B p (h p) := by
  have hk := kap_cont hA hB
  unfold Psi
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p l => kap A B (Phi p (l*h p)) * (h p*(20+l*h p))) ?_ _ _
  unfold Phi; fun_prop

lemma Psi_zero (A B : Plane → ℝ) (p : ℝ) : Psi A B p 0 = 0 := by simp [Psi]

lemma Psi_per (A B : Plane → ℝ) (p r : ℝ) : Psi A B (p+2*Real.pi) r = Psi A B p r := by
  unfold Psi Phi; simp only [Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Converting the boundary integral into an integral over the angle. -/
lemma sweep {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {p r p' : ℝ → ℝ}
    (dp : ∀ s, HasDerivAt p (p' s) s) (cp' : Continuous p') (cr : Continuous r)
    (pp : ∀ s, p (s+2*Real.pi) = p s) (rp : ∀ s, r (s+2*Real.pi) = r s) (pp' : ∀ s, p' (s+2*Real.pi) = p' s)
    {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} (ha : p (-(Real.pi/2)) = a) (hb : p (Real.pi/2) = b)
    (h1 : ∀ s, 0 ≤ Real.cos s → r s = - h (p s)) (h2 : ∀ s, Real.cos s ≤ 0 → r s = h (p s)) :
    - ∫ s in (0:ℝ)..2*Real.pi, Psi A B (p s) (r s) * p' s =
      ∫ y in a..b, (Psi A B y (h y) - Psi A B y (-h y)) := by
  have hpi := Real.pi_pos
  have cp : Continuous p := continuous_iff_continuousAt.2 fun s => (dp s).continuousAt
  have hk := kap_cont hA hB
  have hn : Continuous fun y => -h y := hh.neg
  have cF : Continuous fun s => Psi A B (p s) (r s) * p' s := by
    refine Continuous.mul ?_ cp'
    unfold Psi
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s l => kap A B (Phi (p s) (l*r s)) * (r s*(20+l*r s))) ?_ _ _
    unfold Phi; fun_prop
  have per : Function.Periodic (fun s => Psi A B (p s) (r s) * p' s) (2*Real.pi) := fun s => by
    show Psi A B (p (s+2*Real.pi)) (r (s+2*Real.pi)) * p' (s+2*Real.pi) = _
    rw [pp, rp, pp']
  have e1 := per.intervalIntegral_add_eq 0 (-(Real.pi/2))
  rw [zero_add] at e1
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi/2)
    (cF.intervalIntegrable _ _) (cF.intervalIntegrable _ _)]
  have i1 : ∫ s in (-(Real.pi/2))..(Real.pi/2), Psi A B (p s) (r s) * p' s = ∫ y in a..b, Psi A B y (-h y) := by
    rw [← ha, ← hb, ← intervalIntegral.integral_comp_mul_deriv (fun s _ => dp s) cp'.continuousOn
      (Psi_cont hA hB hn)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    simp only [Function.comp]
    rw [h1 s (Real.cos_nonneg_of_mem_Icc hs)]
  have hend : p (-(Real.pi/2)+2*Real.pi) = a := by rw [pp, ha]
  have i2 : ∫ s in (Real.pi/2)..(-(Real.pi/2)+2*Real.pi), Psi A B (p s) (r s) * p' s =
      ∫ y in b..a, Psi A B y (h y) := by
    rw [← hend, ← hb, ← intervalIntegral.integral_comp_mul_deriv (fun s _ => dp s) cp'.continuousOn
      (Psi_cont hA hB hh)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    simp only [Function.comp]
    rw [h2 s (Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2]))]
  rw [i1, i2, intervalIntegral.integral_sub ((Psi_cont hA hB hh).intervalIntegrable _ _)
    ((Psi_cont hA hB hn).intervalIntegrable _ _), intervalIntegral.integral_symm a b]
  ring

end


/-! ## The two explicit families of curves -/

section
open OMA.S_mo_491098

lemma no_period {s l : ℝ} (hl : l ∈ Ioo 0 (2*Real.pi)) (h1 : Real.sin (s+l) = Real.sin s)
    (h2 : Real.cos (s+l) = Real.cos s) : False := by
  have h3 : Real.cos l = 1 := by
    have : l = (s+l) - s := by ring
    rw [this, Real.cos_sub, h1, h2]
    have := Real.sin_sq_add_cos_sq s
    linarith
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hl.1, Real.pi_pos]) hl.2).1 h3
  linarith [hl.1]

lemma polar_inj {r r' w w' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h1 : r*Real.sin w = r'*Real.sin w')
    (h2 : r*Real.cos w = r'*Real.cos w') (hw : |w| < Real.pi) (hw' : |w'| < Real.pi) : r = r' ∧ w = w' := by
  have s1 := Real.sin_sq_add_cos_sq w
  have s2 := Real.sin_sq_add_cos_sq w'
  have h3 : r^2 = r'^2 := by
    calc r^2 = (r*Real.sin w)^2 + (r*Real.cos w)^2 := by linear_combination (-r^2)*s1
      _ = (r'*Real.sin w')^2 + (r'*Real.cos w')^2 := by rw [h1, h2]
      _ = r'^2 := by linear_combination (r'^2)*s2
  have h4 : r = r' := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 h3
  subst h4
  refine ⟨rfl, ?_⟩
  have e1 := mul_left_cancel₀ hr.ne' h1
  have e2 := mul_left_cancel₀ hr.ne' h2
  have h5 : Real.cos (w-w') = 1 := by rw [Real.cos_sub, e1, e2]; linarith
  rw [abs_lt] at hw hw'
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hw.1, hw'.2]) (by linarith [hw.2, hw'.1])).1 h5
  linarith

noncomputable def Om (A B : Plane → ℝ) (p r : ℝ) : ℝ := Psi A B p r - Psi A B p (-r)

/-- first curve: a blob below the origin -/
noncomputable def wF (s : ℝ) : ℝ := 2*Real.arcsin (Real.sin s/Real.sqrt 2)
noncomputable def aF (s : ℝ) : ℝ := 2/Real.sqrt 2/Real.sqrt (1-(Real.sin s/Real.sqrt 2)^2)

lemma arg_sq (s : ℝ) : (Real.sin s/Real.sqrt 2)^2 = Real.sin s^2/2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
lemma arg_lt (s : ℝ) : |Real.sin s/Real.sqrt 2| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, arg_sq]
  have := Real.sin_sq_le_one s
  linarith
lemma arg_pos (s : ℝ) : 0 < 1-(Real.sin s/Real.sqrt 2)^2 := by
  rw [arg_sq]; have := Real.sin_sq_le_one s; linarith

lemma wF_deriv (s : ℝ) : HasDerivAt wF (aF s*Real.cos s) s := by
  have h := abs_lt.1 (arg_lt s)
  have h1 := (Real.hasDerivAt_arcsin h.1.ne' h.2.ne).comp s ((Real.hasDerivAt_sin s).div_const (Real.sqrt 2))
  refine (h1.const_mul 2).congr_deriv ?_
  unfold aF; ring

lemma wF_smooth : ContDiff ℝ ∞ wF := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have h := abs_lt.1 (arg_lt s)
  have h1 : ContDiffAt ℝ ∞ (fun s => Real.sin s/Real.sqrt 2) s := by fun_prop
  exact contDiffAt_const.mul (ContDiffAt.comp (g := Real.arcsin) (f := fun s => Real.sin s/Real.sqrt 2) s
    (Real.contDiffAt_arcsin h.1.ne' h.2.ne) h1)

lemma aF_smooth : ContDiff ℝ ∞ aF := by
  unfold aF
  refine contDiff_const.div (ContDiff.sqrt (by fun_prop) (fun s => (arg_pos s).ne')) (fun s => ?_)
  exact (Real.sqrt_pos.2 (arg_pos s)).ne'

lemma aF_pos (s : ℝ) : 0 < aF s := by
  have := Real.sqrt_pos.2 (arg_pos s)
  unfold aF; positivity

lemma wF_cos (s : ℝ) : Real.cos (wF s) = Real.cos s^2 := by
  have h := abs_lt.1 (arg_lt s)
  unfold wF
  rw [Real.cos_two_mul', Real.cos_sq', Real.sin_arcsin h.1.le h.2.le, arg_sq, Real.cos_sq']; ring

lemma wF_lt (s : ℝ) : |wF s| < Real.pi := by
  have h := abs_lt.1 (arg_lt s)
  have h1 := Real.arcsin_lt_pi_div_two.2 h.2
  have h2 := Real.neg_pi_div_two_lt_arcsin.2 h.1
  unfold wF; rw [abs_lt]; constructor <;> linarith

lemma wF_per (s : ℝ) : wF (s+2*Real.pi) = wF s := by unfold wF; rw [Real.sin_add_two_pi]
lemma wF_odd (s : ℝ) : wF (-s) = - wF s := by
  unfold wF; rw [Real.sin_neg, neg_div, Real.arcsin_neg]; ring
lemma wF_half : wF (Real.pi/2) = Real.pi/2 := by
  unfold wF
  rw [Real.sin_pi_div_two, show 1/Real.sqrt 2 = Real.sin (Real.pi/4) by
    rw [Real.sin_pi_div_four, div_eq_div_iff (by positivity) (by norm_num), Real.mul_self_sqrt (by norm_num)]
    norm_num, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

noncomputable def F1 (s : ℝ) : ℝ := (20+Real.cos s)*Real.sin (wF s)
noncomputable def F2 (s : ℝ) : ℝ := -((20+Real.cos s)*Real.cos (wF s))

lemma F1_deriv (s : ℝ) : HasDerivAt F1 (((20+Real.cos s)*aF s*Real.cos s)*Real.cos (wF s)
    - (1*Real.sin s - 0*Real.cos s)*Real.sin (wF s)) s :=
  (((Real.hasDerivAt_cos s).const_add 20).mul (wF_deriv s).sin).congr_deriv (by ring)
lemma F2_deriv (s : ℝ) : HasDerivAt F2 (((20+Real.cos s)*aF s*Real.cos s)*Real.sin (wF s)
    + (1*Real.sin s - 0*Real.cos s)*Real.cos (wF s)) s :=
  (((Real.hasDerivAt_cos s).const_add 20).mul (wF_deriv s).cos).neg.congr_deriv (by ring)

lemma rF_pos (s : ℝ) : 0 < 20 + Real.cos s := by linarith [Real.neg_one_le_cos s]

lemma initF : ∃ v th, InitC F1 F2 v th := by
  refine mkInit (w := wF) (α := fun s => (20+Real.cos s)*aF s) (g := fun _ => 1) (h := fun _ => 0)
    wF_smooth ((contDiff_const.add Real.contDiff_cos).mul aF_smooth) contDiff_const contDiff_const
    (fun s => mul_pos (rF_pos s) (aF_pos s)) (fun _ => one_pos) wF_per (fun s => ?_) (fun _ => rfl)
    (fun _ => rfl) wF_odd (fun s => ?_) (fun _ => rfl) (fun _ => by simp) F1_deriv F2_deriv ?_
    (fun s => ?_) (fun s => ?_) ?_
  · unfold aF; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · unfold aF; rw [Real.sin_neg, Real.cos_neg, neg_div, neg_sq]
  · simp [F1, wF]
  · unfold F1; rw [wF_per, Real.cos_add_two_pi]
  · unfold F2; rw [wF_per, Real.cos_add_two_pi]
  · intro s l hl h1 h2
    obtain ⟨e1, e2⟩ := polar_inj (rF_pos _) (rF_pos _) h1 (neg_injective h2) (wF_lt _) (wF_lt _)
    have hc : Real.cos (s+l) = Real.cos s := by linarith
    have ha : Real.arcsin (Real.sin (s+l)/Real.sqrt 2) = Real.arcsin (Real.sin s/Real.sqrt 2) := by
      unfold wF at e2; linarith
    have h3 := abs_lt.1 (arg_lt (s+l))
    have h4 := abs_lt.1 (arg_lt s)
    have h5 := congrArg Real.sin ha
    rw [Real.sin_arcsin h3.1.le h3.2.le, Real.sin_arcsin h4.1.le h4.2.le] at h5
    exact no_period hl ((div_left_inj' (by positivity)).1 h5) hc

/-- second family: the blob slit along the axis, reconnected through the top -/
noncomputable def sg (ε x : ℝ) : ℝ := (x + Real.sqrt (x^2+ε^2))/2

lemma sg_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < sg ε x := by
  have : |x| < Real.sqrt (x^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := pow_pos hε 2; linarith)
  have := neg_abs_le x
  unfold sg; linarith

lemma sg_le {ε x : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hx : |x| ≤ 1) : sg ε x ≤ 2 := by
  have h1 : x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  have h2 : ε^2 ≤ 1 := pow_le_one₀ hε hε1
  have h3 : Real.sqrt (x^2+ε^2) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have := (abs_le.1 hx).2
  unfold sg; linarith

noncomputable def pG (ε s : ℝ) : ℝ := (Real.pi-ε)*Real.sin s
noncomputable def gG (ε s : ℝ) : ℝ := Real.sqrt (sg ε (-Real.cos (pG ε s))/(Real.cos s^2+ε))
noncomputable def qG (ε s : ℝ) : ℝ := -(Real.cos s*gG ε s)
noncomputable def G1 (ε s : ℝ) : ℝ := (20+qG ε s)*Real.sin (pG ε s)
noncomputable def G2 (ε s : ℝ) : ℝ := (20+qG ε s)*Real.cos (pG ε s)

lemma gG_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < gG ε s :=
  Real.sqrt_pos.2 (div_pos (sg_pos hε _) (by positivity))

lemma gG_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (gG ε) := by
  have h1 : ContDiff ℝ ∞ (pG ε) := by unfold pG; fun_prop
  have h2 : ContDiff ℝ ∞ (fun s => -Real.cos (pG ε s)) := by fun_prop
  have h3 : ContDiff ℝ ∞ (fun s => sg ε (-Real.cos (pG ε s))) := by
    unfold sg
    exact (h2.add (ContDiff.sqrt ((h2.pow 2).add contDiff_const) (fun s => by positivity))).div_const 2
  unfold gG
  refine ContDiff.sqrt (h3.div (by fun_prop) (fun s => by positivity)) (fun s => ?_)
  exact (div_pos (sg_pos hε _) (by positivity)).ne'

noncomputable def hG (ε p : ℝ) : ℝ :=
  Real.sqrt (max (1-(p/(Real.pi-ε))^2) 0) *
    Real.sqrt (sg ε (-Real.cos p)/(max (1-(p/(Real.pi-ε))^2) 0+ε))
noncomputable def hF (p : ℝ) : ℝ := Real.sqrt (max (-Real.cos p) 0)

lemma hG_eq {ε : ℝ} (hε1 : ε ≤ 1) (s : ℝ) :
    hG ε (pG ε s) = |Real.cos s| * gG ε s := by
  have hA : Real.pi - ε ≠ 0 := by linarith [Real.pi_gt_three]
  have h1 : max (1-(pG ε s/(Real.pi-ε))^2) 0 = Real.cos s^2 := by
    unfold pG; rw [mul_div_cancel_left₀ _ hA, ← Real.cos_sq']; exact max_eq_left (sq_nonneg _)
  unfold hG; rw [h1, Real.sqrt_sq_eq_abs]; rfl

lemma hF_eq (s : ℝ) : hF (Real.pi - wF s) = |Real.cos s| := by
  unfold hF; rw [Real.cos_pi_sub, neg_neg, wF_cos, max_eq_left (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma hG_cont {ε : ℝ} (hε : 0 < ε) : Continuous (hG ε) := by
  unfold hG sg
  refine Continuous.mul (by fun_prop) (Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) (fun p => ?_)))
  have : 0 ≤ max (1-(p/(Real.pi-ε))^2) 0 := le_max_right _ _
  positivity
lemma hF_cont : Continuous hF := by unfold hF; fun_prop

lemma hF_bd (p : ℝ) : |hF p| ≤ 2 := by
  unfold hF
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]
  refine max_le (by linarith [Real.neg_one_le_cos p]) (by norm_num)

lemma hG_bd {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : ℝ) : |hG ε p| ≤ 2 := by
  unfold hG
  set b := max (1-(p/(Real.pi-ε))^2) 0 with hb
  have hb0 : 0 ≤ b := le_max_right _ _
  rw [← Real.sqrt_mul hb0, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]
  have h1 := sg_le hε.le hε1 (x := -Real.cos p) (by rw [abs_neg]; exact Real.abs_cos_le_one p)
  have h0 := sg_pos hε (-Real.cos p)
  have : b*(sg ε (-Real.cos p)/(b+ε)) ≤ sg ε (-Real.cos p) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

lemma qG_bd {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ) : |qG ε s| ≤ 2 := by
  have h1 := hG_bd hε hε1 (pG ε s)
  rw [hG_eq hε1, abs_mul, abs_abs] at h1
  unfold qG; rw [abs_neg, abs_mul]; exact h1

lemma rG_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ) : 0 < 20 + qG ε s := by
  have := (abs_le.1 (qG_bd hε hε1 s)).1; linarith

lemma pG_deriv (ε s : ℝ) : HasDerivAt (pG ε) ((Real.pi-ε)*Real.cos s) s :=
  (Real.hasDerivAt_sin s).const_mul _
lemma qG_deriv {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (qG ε) (gG ε s*Real.sin s - deriv (gG ε) s*Real.cos s) s := by
  have h1 : HasDerivAt (gG ε) (deriv (gG ε) s) s := ((gG_smooth hε).differentiable (by simp) s).hasDerivAt
  exact ((Real.hasDerivAt_cos s).mul h1).neg.congr_deriv (by ring)

lemma G1_deriv {ε : ℝ} (hε : 0 < ε) (s : ℝ) : HasDerivAt (G1 ε) (((20+qG ε s)*(Real.pi-ε)*Real.cos s)*Real.cos (-pG ε s)
    - (gG ε s*Real.sin s - deriv (gG ε) s*Real.cos s)*Real.sin (-pG ε s)) s :=
  (((qG_deriv hε s).const_add 20).mul (pG_deriv ε s).sin).congr_deriv (by
    rw [Real.cos_neg, Real.sin_neg]; ring)
lemma G2_deriv {ε : ℝ} (hε : 0 < ε) (s : ℝ) : HasDerivAt (G2 ε) (((20+qG ε s)*(Real.pi-ε)*Real.cos s)*Real.sin (-pG ε s)
    + (gG ε s*Real.sin s - deriv (gG ε) s*Real.cos s)*Real.cos (-pG ε s)) s :=
  (((qG_deriv hε s).const_add 20).mul (pG_deriv ε s).cos).congr_deriv (by
    rw [Real.cos_neg, Real.sin_neg]; ring)

lemma pG_per (ε s : ℝ) : pG ε (s+2*Real.pi) = pG ε s := by unfold pG; rw [Real.sin_add_two_pi]
lemma gG_per (ε s : ℝ) : gG ε (s+2*Real.pi) = gG ε s := by unfold gG; rw [pG_per, Real.cos_add_two_pi]
lemma qG_per (ε s : ℝ) : qG ε (s+2*Real.pi) = qG ε s := by unfold qG; rw [gG_per, Real.cos_add_two_pi]
lemma pG_odd (ε s : ℝ) : pG ε (-s) = - pG ε s := by unfold pG; rw [Real.sin_neg]; ring
lemma gG_even (ε s : ℝ) : gG ε (-s) = gG ε s := by unfold gG; rw [pG_odd, Real.cos_neg, Real.cos_neg]
lemma qG_even (ε s : ℝ) : qG ε (-s) = qG ε s := by unfold qG; rw [gG_even, Real.cos_neg]

lemma pG_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ) : |pG ε s| < Real.pi := by
  have hA : 0 < Real.pi - ε := by linarith [Real.pi_gt_three]
  unfold pG; rw [abs_mul, abs_of_pos hA]
  calc _ ≤ (Real.pi-ε)*1 := by gcongr; exact Real.abs_sin_le_one s
    _ < _ := by linarith

lemma dgG_per {ε : ℝ} (hε : 0 < ε) (s : ℝ) : deriv (gG ε) (s+2*Real.pi) = deriv (gG ε) s := by
  have hd := fun s => ((gG_smooth hε).differentiable (by simp) s).hasDerivAt
  have h1 := (hd (s+2*Real.pi)).comp_add_const s (2*Real.pi)
  rw [show (fun x => gG ε (x+2*Real.pi)) = gG ε from funext (gG_per ε)] at h1
  exact h1.unique (hd s)
lemma dgG_odd {ε : ℝ} (hε : 0 < ε) (s : ℝ) : deriv (gG ε) (-s) = - deriv (gG ε) s := by
  have hd := fun s => ((gG_smooth hε).differentiable (by simp) s).hasDerivAt
  have h1 := hcomp (hd (-s)) (hasDerivAt_neg s)
  rw [show (fun x => gG ε (-x)) = gG ε from funext (gG_even ε)] at h1
  have := h1.unique (hd s)
  linarith

lemma initG {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ v th, InitC (G1 ε) (G2 ε) v th := by
  have hA : 0 < Real.pi - ε := by linarith [Real.pi_gt_three]
  have sg' := gG_smooth hε
  have sp : ContDiff ℝ ∞ (pG ε) := by unfold pG; fun_prop
  have sq' : ContDiff ℝ ∞ (qG ε) := by unfold qG; fun_prop
  refine mkInit (w := fun s => -pG ε s) (α := fun s => (20+qG ε s)*(Real.pi-ε)) (g := gG ε) (h := deriv (gG ε))
    sp.neg ((contDiff_const.add sq').mul contDiff_const) sg' (contDiff_infty_iff_deriv.1 sg').2
    (fun s => mul_pos (rG_pos hε hε1 s) hA) (gG_pos hε) (fun s => by rw [pG_per]) (fun s => by rw [qG_per])
    (gG_per ε) (dgG_per hε) (fun s => by rw [pG_odd]) (fun s => by rw [qG_even]) (gG_even ε) (dgG_odd hε)
    (G1_deriv hε) (G2_deriv hε) (by simp [G1, pG]) (fun s => ?_) (fun s => ?_) ?_
  · unfold G1; rw [pG_per, qG_per]
  · unfold G2; rw [pG_per, qG_per]
  · intro s l hl h1 h2
    obtain ⟨e1, e2⟩ := polar_inj (rG_pos hε hε1 _) (rG_pos hε hε1 _) h1 h2 (pG_lt hε hε1 _) (pG_lt hε hε1 _)
    have h3 : Real.sin (s+l) = Real.sin s := mul_left_cancel₀ hA.ne' e2
    have h4 : gG ε (s+l) = gG ε s := by
      unfold gG; rw [e2, Real.cos_sq', Real.cos_sq', h3]
    have h5 : Real.cos (s+l)*gG ε (s+l) = Real.cos s*gG ε s := by unfold qG at e1; linarith
    rw [h4] at h5
    exact no_period hl h3 (mul_right_cancel₀ (gG_pos hε s).ne' h5)

/-! ## Line integrals -/

noncomputable def LI (A B : Plane → ℝ) (c1 c2 : ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..2*Real.pi, (A (c1 s, c2 s) * deriv c1 s + B (c1 s, c2 s) * deriv c2 s)

lemma Om_per (A B : Plane → ℝ) {h : ℝ → ℝ} (hh : ∀ p, h (p+2*Real.pi) = h p) :
    Function.Periodic (fun p => Om A B p (h p)) (2*Real.pi) := fun p => by
  show Om A B (p+2*Real.pi) (h (p+2*Real.pi)) = _
  rw [hh]; unfold Om; rw [Psi_per, Psi_per]

lemma Om_cont {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous fun p => Om A B p (h p) :=
  (Psi_cont hA hB hh).sub (Psi_cont hA hB (h := fun p => -h p) hh.neg)

lemma Om_zero (A B : Plane → ℝ) (p : ℝ) : Om A B p 0 = 0 := by unfold Om; rw [neg_zero, sub_self]

lemma LI_F {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    LI A B F1 F2 = ∫ p in (-Real.pi)..Real.pi, Om A B p (hF p) := by
  have hpi := Real.pi_pos
  have dp : ∀ s, HasDerivAt (fun s => Real.pi - wF s) (-(aF s*Real.cos s)) s := fun s =>
    (wF_deriv s).const_sub _
  have cp' : Continuous fun s => -(aF s*Real.cos s) := (aF_smooth.continuous.mul Real.continuous_cos).neg
  have e1 := green hA hB dp (fun s => Real.hasDerivAt_cos s) cp' Real.continuous_sin.neg
    (by have := wF_per 0; rw [zero_add] at this; rw [this]) (by simp)
  have e2 := sweep hA hB (p := fun s => Real.pi - wF s) (r := Real.cos) dp cp' Real.continuous_cos
    (fun s => by rw [wF_per]) Real.cos_add_two_pi
    (fun s => by unfold aF; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]) (h := fun p => -hF p) hF_cont.neg
    (a := 3*Real.pi/2) (b := Real.pi/2) (by rw [wF_odd, wF_half]; ring) (by rw [wF_half]; ring)
    (fun s hs => by beta_reduce; rw [hF_eq, abs_of_nonneg hs, neg_neg])
    (fun s hs => by beta_reduce; rw [hF_eq, abs_of_nonpos hs, neg_neg])
  have e3 : LI A B F1 F2 = ∫ y in (Real.pi/2)..(3*Real.pi/2), Om A B y (hF y) := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have e4 : ∫ y in (3*Real.pi/2)..(Real.pi/2), -Om A B y (hF y) =
        ∫ y in (3*Real.pi/2)..(Real.pi/2), (Psi A B y (-hF y) - Psi A B y (- -hF y)) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      unfold Om; beta_reduce; rw [neg_neg]; ring
    rw [e4, ← e2, ← e1]
    unfold LI
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [(F1_deriv s).deriv, (F2_deriv s).deriv]
    unfold Phi F1 F2
    rw [Real.sin_pi_sub, Real.cos_pi_sub, mul_neg]
    ring
  have hcO := Om_cont hA hB hF_cont
  have per := Om_per A B (h := hF) (fun p => by unfold hF; rw [Real.cos_add_two_pi])
  have e5 : ∫ y in (-(Real.pi/2))..(Real.pi/2), Om A B y (hF y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have h1 := Real.cos_nonneg_of_mem_Icc hy
      have h2 : hF y = 0 := by unfold hF; rw [max_eq_right (by linarith)]; simp
      beta_reduce; rw [h2, Om_zero]
  have e6 := per.intervalIntegral_add_eq (-(Real.pi/2)) (-Real.pi)
  rw [show -(Real.pi/2)+2*Real.pi = 3*Real.pi/2 by ring, show -Real.pi+2*Real.pi = Real.pi by ring] at e6
  rw [← e6, ← intervalIntegral.integral_add_adjacent_intervals (hcO.intervalIntegrable _ (Real.pi/2))
    (hcO.intervalIntegrable _ _), e5, zero_add, e3]

lemma LI_G {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    LI A B (G1 ε) (G2 ε) = ∫ p in (-Real.pi)..Real.pi, Om A B p (hG ε p) := by
  have hpi := Real.pi_gt_three
  have hAp : 0 < Real.pi - ε := by linarith
  have cp' : Continuous fun s => (Real.pi-ε)*Real.cos s := by fun_prop
  have sg' := gG_smooth hε
  have cg := sg'.continuous
  have cdg := (contDiff_infty_iff_deriv.1 sg').2.continuous
  have cq : Continuous (qG ε) := by unfold qG; fun_prop
  have e1 := green hA hB (pG_deriv ε) (qG_deriv hε) cp' (by fun_prop)
    (by have := pG_per ε 0; rwa [zero_add] at this) (by have := qG_per ε 0; rwa [zero_add] at this)
  have e2 := sweep hA hB (pG_deriv ε) cp' cq (pG_per ε) (qG_per ε) (fun s => by rw [Real.cos_add_two_pi])
    (hG_cont hε) (a := -(Real.pi-ε)) (b := Real.pi-ε) (by rw [pG_odd]; simp [pG]) (by simp [pG])
    (fun s hs => by rw [hG_eq hε1, abs_of_nonneg hs]; rfl)
    (fun s hs => by rw [hG_eq hε1, abs_of_nonpos hs]; unfold qG; ring)
  have hcO := Om_cont hA hB (hG_cont hε)
  have hz : ∀ y, Real.pi-ε ≤ |y| → Om A B y (hG ε y) = 0 := by
    intro y hy
    have h1 : 1 ≤ (y/(Real.pi-ε))^2 := by
      rw [div_pow, one_le_div (by positivity), ← sq_abs y]; gcongr
    have : hG ε y = 0 := by unfold hG; rw [max_eq_right (by linarith)]; simp
    rw [this, Om_zero]
  have e3 : LI A B (G1 ε) (G2 ε) = ∫ y in (-(Real.pi-ε))..(Real.pi-ε), Om A B y (hG ε y) := by
    have : ∫ y in (-(Real.pi-ε))..(Real.pi-ε), Om A B y (hG ε y) =
      ∫ y in (-(Real.pi-ε))..(Real.pi-ε), (Psi A B y (hG ε y) - Psi A B y (-hG ε y)) := rfl
    rw [this, ← e2, ← e1]
    unfold LI
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [(G1_deriv hε s).deriv, (G2_deriv hε s).deriv]
    unfold Phi G1 G2
    rw [Real.sin_neg, Real.cos_neg]
    ring
  have z1 : ∫ y in (-Real.pi)..(-(Real.pi-ε)), Om A B y (hG ε y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      exact hz y (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
  have z2 : ∫ y in (Real.pi-ε)..Real.pi, Om A B y (hG ε y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      exact hz y (by rw [abs_of_nonneg (by linarith [hy.1])]; exact hy.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcO.intervalIntegrable _ (-(Real.pi-ε)))
    (hcO.intervalIntegrable _ _), z1, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hcO.intervalIntegrable _ (Real.pi-ε))
    (hcO.intervalIntegrable _ _), z2, add_zero, e3]

lemma Om_bd {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {M : ℝ}
    (hM : ∀ z, |kap A B z| ≤ M) {h h' : ℝ} (hh : |h| ≤ 2) (hh' : |h'| ≤ 2) (p : ℝ) :
    |Om A B p h - Om A B p h'| ≤ 44*M*|h-h'| := by
  have h1 := Psi_lip hA hB hM p hh hh'
  have h2 := Psi_lip hA hB hM p (r := -h) (r' := -h') (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [show -h - -h' = -(h-h') by ring, abs_neg] at h2
  unfold Om
  rw [show Psi A B p h - Psi A B p (-h) - (Psi A B p h' - Psi A B p (-h')) =
    (Psi A B p h - Psi A B p h') - (Psi A B p (-h) - Psi A B p (-h')) by ring]
  refine (abs_sub _ _).trans ?_
  linarith

lemma int_bd {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {M : ℝ}
    (hM : ∀ z, |kap A B z| ≤ M) {h : ℝ → ℝ} (hb : ∀ p, |h p| ≤ 2) :
    |∫ p in (-Real.pi)..Real.pi, Om A B p (h p)| ≤ 176*Real.pi*M := by
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi) (C := 88*M)
    (f := fun p => Om A B p (h p)) (fun p _ => by
      have h1 := Om_bd hA hB hM (hb p) (h' := 0) (by simp) p
      rw [Om_zero, sub_zero, sub_zero] at h1
      rw [Real.norm_eq_abs]
      have : 44*M*|h p| ≤ 44*M*2 := by gcongr; exact hb p
      linarith)
  rw [abs_of_pos (by linarith : 0 < Real.pi - -Real.pi)] at this
  refine this.trans (le_of_eq (by ring))

/-- the L¹ distance of the profiles tends to zero -/
lemma profile_lim : Tendsto (fun ε => ∫ p in (-Real.pi)..Real.pi, |hF p - hG ε p|) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_gt_three
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := -Real.pi) (b := Real.pi) (l := 𝓝[>] (0:ℝ)) (F := fun ε p => |hF p - hG ε p|) (f := fun _ => (0:ℝ))
    (fun _ => 4) ?_ ?_ (by simp) ?_
  · simpa using key
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hF_cont.sub (hG_cont hε)).abs.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    refine MeasureTheory.ae_of_all _ fun p _ => ?_
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans ?_
    linarith [hF_bd p, hG_bd hε.1 hε.2 p]
  · have hne : ∀ᵐ p : ℝ ∂MeasureTheory.volume, p ≠ Real.pi := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with p hp1 hp
    rw [uIoc_of_le (by linarith)] at hp
    have hp2 : p < Real.pi := lt_of_le_of_ne hp.2 hp1
    have hb : 0 < 1-(p/Real.pi)^2 := by
      rw [div_pow, sub_pos, div_lt_one (by positivity)]
      exact sq_lt_sq' hp.1 hp2
    have hc : ContinuousAt (fun ε => |hF p - hG ε p|) 0 := by
      unfold hG sg
      refine (continuousAt_const.sub (ContinuousAt.mul ?_ ?_)).abs
      · refine ContinuousAt.sqrt (Filter.Tendsto.max (continuousAt_const.sub (ContinuousAt.pow ?_ 2)) continuousAt_const)
        exact continuousAt_const.div (by fun_prop) (by linarith)
      · refine ContinuousAt.sqrt (ContinuousAt.div (by fun_prop) ?_ ?_)
        · refine ContinuousAt.add (Filter.Tendsto.max (continuousAt_const.sub (ContinuousAt.pow ?_ 2)) continuousAt_const) continuousAt_id
          exact continuousAt_const.div (by fun_prop) (by linarith)
        · rw [sub_zero, add_zero]; exact (lt_max_of_lt_left hb).ne'
    have h0 : |hF p - hG 0 p| = 0 := by
      have h1 : sg 0 (-Real.cos p) = max (-Real.cos p) 0 := by
        unfold sg
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
        rcases le_total 0 (-Real.cos p) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      have h2 : hG 0 p = hF p := by
        unfold hG hF
        rw [sub_zero, add_zero, h1, max_eq_left hb.le, ← Real.sqrt_mul hb.le]
        congr 1; rw [mul_div_assoc', mul_div_cancel_left₀ _ hb.ne']
      rw [h2, sub_self, abs_zero]
    have := hc.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds

end


/-! ## The disc barrier -/

section
open OMA.S_mo_491098

/-- squared distance to b -/
def N (b x : Plane) : ℝ := (x.1-b.1)^2 + (x.2-b.2)^2

lemma left_deriv_nonpos {f : ℝ → ℝ} {t f' : ℝ} (ht : 0 < t) (hf : HasDerivAt f f' t)
    (h : ∀ u ∈ Ioo 0 t, f t ≤ f u) : f' ≤ 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (by simp)).1
    (hf.hasDerivWithinAt (s := Iio t))
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith [h u hu]) (by linarith [hu.2])

lemma N_deriv {c : ℝ → Plane} {v : Plane} {x : ℝ} (b : Plane) (h : HasDerivAt c v x) :
    HasDerivAt (fun s => N b (c s))
      (2 * (((c x).1-b.1) * v.1 + ((c x).2-b.2) * v.2)) x := by
  have h1 : HasDerivAt (fun s => (c s).1) v.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h
  have h2 : HasDerivAt (fun s => (c s).2) v.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h
  have := ((h1.sub_const b.1).pow 2).add ((h2.sub_const b.2).pow 2)
  refine this.congr_deriv ?_
  simp; ring

/-- At a spatial minimum of the distance to `b`, the inward component of the velocity
is controlled (weighted by the distance) by 1. -/
lemma curvature_at_min {c : Curve} (hc : IsJordan c) (b : Plane) (x : ℝ)
    (hm : ∀ s, N b (c x) ≤ N b (c s)) (l : ℝ) :
    -1 ≤ ((c x).1-b.1) * (curvature c x + l • deriv c x).1
        + ((c x).2-b.2) * (curvature c x + l • deriv c x).2 := by
  obtain ⟨hs, -, -, hv⟩ := hc
  have hd : Differentiable ℝ c := hs.differentiable (by simp)
  have hs' : ContDiff ℝ ∞ (deriv c) := by
    have := hs.iterate_deriv 1
    simpa using this
  have hd' : Differentiable ℝ (deriv c) := hs'.differentiable (by simp)
  have hmin : IsLocalMin (fun s => N b (c s)) x := Eventually.of_forall hm
  have D1 : deriv (fun s => N b (c s)) =
      fun s => 2 * (((c s).1-b.1) * (deriv c s).1 + ((c s).2-b.2) * (deriv c s).2) :=
    funext fun s => (N_deriv b (hd s).hasDerivAt).deriv
  have e1 := hmin.deriv_eq_zero
  have e2 := second_deriv_nonneg hmin (N_deriv b (hd x).hasDerivAt).continuousAt
  rw [D1] at e1 e2
  have a1 : HasDerivAt (fun s => (c s).1) (deriv c x).1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
  have a2 : HasDerivAt (fun s => (c s).2) (deriv c x).2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt
  have b1 : HasDerivAt (fun s => (deriv c s).1) (deriv (deriv c) x).1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hd' x).hasDerivAt
  have b2 : HasDerivAt (fun s => (deriv c s).2) (deriv (deriv c) x).2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hd' x).hasDerivAt
  have D2 : deriv (fun s => 2 * (((c s).1-b.1) * (deriv c s).1 + ((c s).2-b.2) * (deriv c s).2)) x
    = 2 * ((deriv c x).1 * (deriv c x).1 + ((c x).1-b.1) * (deriv (deriv c) x).1 +
      ((deriv c x).2 * (deriv c x).2 + ((c x).2-b.2) * (deriv (deriv c) x).2)) :=
    ((((a1.sub_const b.1).mul b1).add ((a2.sub_const b.2).mul b2)).const_mul 2).deriv
  rw [D2] at e2; beta_reduce at e1
  have hpos : 0 < (deriv c x).1 * (deriv c x).1 + (deriv c x).2 * (deriv c x).2 := by
    rcases (add_nonneg (mul_self_nonneg (deriv c x).1) (mul_self_nonneg (deriv c x).2)).lt_or_eq
      with h | h
    · exact h
    · exfalso
      apply hv x
      ext
      · show (deriv c x).1 = 0
        nlinarith [mul_self_nonneg (deriv c x).1, mul_self_nonneg (deriv c x).2]
      · show (deriv c x).2 = 0
        nlinarith [mul_self_nonneg (deriv c x).1, mul_self_nonneg (deriv c x).2]
  simp only [curvature, dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  generalize (deriv c x).1 = v1 at *
  generalize (deriv c x).2 = v2 at *
  generalize (deriv (deriv c) x).1 = w1 at *
  generalize (deriv (deriv c) x).2 = w2 at *
  generalize (c x).1 - b.1 = p at *
  generalize (c x).2 - b.2 = q at *
  have key : p * (1 / (v1*v1+v2*v2) * w1 - (v1*w1+v2*w2)/(v1*v1+v2*v2)^2 * v1 + l * v1)
      + q * (1 / (v1*v1+v2*v2) * w2 - (v1*w1+v2*w2)/(v1*v1+v2*v2)^2 * v2 + l * v2)
      = (p*w1+q*w2) / (v1*v1+v2*v2) + (p*v1+q*v2) * (l - (v1*w1+v2*w2)/(v1*v1+v2*v2)^2) := by
    ring
  rw [key]
  have z : p*v1+q*v2 = 0 := by linarith
  rw [z, zero_mul, add_zero, le_div_iff₀ hpos]
  linarith

/-- Avoidance of a shrinking round disc (maximum principle). -/
theorem avoid {G : Evolution} {τ : ℝ} (h : IsShortening G τ) (b : Plane) (R : ℝ)
    (h0 : ∀ s, R < N b (G 0 s)) : ∀ t ∈ Ico 0 τ, ∀ s, R - 2*t < N b (G t s) := by
  obtain ⟨hτ, hcont, hsm, hJ, hv⟩ := h
  intro t1 ht1 s1
  by_contra hcon
  push Not at hcon
  have cN : Continuous (N b) := by unfold N; fun_prop
  have per : ∀ t ∈ Ico 0 τ, ∀ s, ∃ s' ∈ Icc (0:ℝ) 1, G t s' = G t s := by
    intro t ht s
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have := (hJ t ht).2.1.sub_int_mul_eq (x := s) ⌊s⌋
    rw [← this, mul_one]; rfl
  have c0 : ContinuousOn (fun s => N b (G 0 s)) (Icc 0 1) :=
    cN.comp_continuousOn ((hJ 0 ⟨le_rfl, hτ⟩).1.continuous.continuousOn)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) c0
  obtain ⟨e, he, het⟩ : ∃ e > 0, e * t1 < N b (G 0 m) - R := by
    have hp : 0 < N b (G 0 m) - R := sub_pos.2 (h0 m)
    refine ⟨(N b (G 0 m) - R) / (t1 + 1), div_pos hp (by linarith [ht1.1]), ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [ht1.1])]
    nlinarith [ht1.1]
  let v : Plane → ℝ := fun p => N b (G p.1 p.2) + (2+e) * p.1
  have cv : ContinuousOn v (Icc 0 t1 ×ˢ Icc 0 1) := by
    have : ContinuousOn (fun p : Plane => G p.1 p.2) (Icc 0 t1 ×ˢ Icc 0 1) :=
      hcont.mono (prod_mono (fun t ht => ⟨ht.1, ht.2.trans_lt ht1.2⟩) (subset_univ _))
    exact (cN.comp_continuousOn this).add (by fun_prop)
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hmin2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (⟨(0,0), by simp [ht1.1]⟩ : (Icc (0:ℝ) t1 ×ˢ Icc (0:ℝ) 1).Nonempty) cv
  have hall : ∀ t' ∈ Icc 0 t1, ∀ s', v (t, s) ≤ v (t', s') := by
    intro t' ht' s'
    obtain ⟨s'', hs'', e2⟩ := per t' ⟨ht'.1, ht'.2.trans_lt ht1.2⟩ s'
    have := hmin2 (show (t', s'') ∈ Icc (0:ℝ) t1 ×ˢ Icc (0:ℝ) 1 from ⟨ht', hs''⟩)
    simp only [mem_setOf_eq, v] at this ⊢
    rwa [e2] at this
  have hA := hall t1 ⟨ht1.1, le_rfl⟩ s1
  simp only at ht hs
  rcases ht.1.eq_or_lt with h00 | hpos
  · subst h00
    have := hmin hs
    simp only [mem_setOf_eq] at this
    simp only [v] at hA
    nlinarith
  · have htτ : t ∈ Ioo 0 τ := ⟨hpos, ht.2.trans_lt ht1.2⟩
    obtain ⟨l, hl⟩ := hv t htτ s
    have hG : DifferentiableAt ℝ (fun u => G u s) t := by
      have h1 : ContDiffAt ℝ ∞ (fun p : Plane => G p.1 p.2) (t, s) :=
        hsm.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htτ, mem_univ _⟩)
      have h2 : DifferentiableAt ℝ (fun p : Plane => G p.1 p.2) (t, s) :=
        h1.differentiableAt (by simp)
      exact h2.comp (f := fun u : ℝ => ((u, s) : Plane)) t (by fun_prop)
    have hd := (N_deriv b hG.hasDerivAt).add ((hasDerivAt_id t).const_mul (2+e))
    have hn := left_deriv_nonpos hpos hd (fun u hu => by
      have := hall u ⟨hu.1.le, hu.2.le.trans ht.2⟩ s
      simpa [v] using this)
    have hc := curvature_at_min (hJ t ⟨hpos.le, htτ.2⟩) b s (fun s' => by
      have := hall t ht s'
      simpa [v] using this) l
    rw [hl] at hn
    linarith

lemma abs_snd_le (x : Plane) : |x.2| ≤ euclideanLength x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]; simp only [dot]; nlinarith [mul_self_nonneg x.1]

/-- the point on the symmetry axis cannot cross the shrinking disc about the origin -/
lemma axis_barrier {G : Evolution} {σ : ℝ} (h : IsShortening G σ)
    (hsym : ∀ t ∈ Ico 0 σ, ∀ s, G t (-s) = (-(G t s).1, (G t s).2)) (hσ : σ ≤ 88)
    (h0 : ∀ s, 300 < N (0,0) (G 0 s)) {e : ℝ} (he : e^2 = 1) (hy : 10 < e*(G 0 0).2) :
    ∀ t ∈ Ico 0 σ, 10 < e*(G t 0).2 := by
  have hav := avoid h (0,0) 300 h0
  have hne : ∀ t ∈ Ico 0 σ, e*(G t 0).2 ≠ 10 := by
    intro t ht hh
    have h1 := hav t ht 0
    have h2 := congrArg Prod.fst (hsym t ht 0)
    simp only [neg_zero] at h2
    have h3 : (G t 0).1 = 0 := by linarith
    have h4 : (G t 0).2^2 = 100 := by
      calc (G t 0).2^2 = (e*(G t 0).2)^2 := by rw [mul_pow, he, one_mul]
        _ = 100 := by rw [hh]; norm_num
    simp only [N, h3, sub_zero, h4] at h1
    linarith [ht.2]
  intro t ht
  by_contra hn
  push Not at hn
  have cont : ContinuousOn (fun u => e*(G u 0).2) (Icc 0 t) := by
    have := h.2.1.comp (f := fun u : ℝ => ((u, 0) : Plane)) (s := Icc 0 t) (by fun_prop)
      (fun u hu => ⟨⟨hu.1, hu.2.trans_lt ht.2⟩, mem_univ _⟩)
    exact continuousOn_const.mul (continuous_snd.comp_continuousOn this)
  obtain ⟨u, hu, hu2⟩ := intermediate_value_Icc' ht.1 cont ⟨hn, hy.le⟩
  exact hne u ⟨hu.1, hu.2.trans_lt ht.2⟩ hu2

lemma extinct_side {G : Evolution} {σ : ℝ} {q : Plane} (h : IsShortening G σ)
    (hq : ExtinguishesAt G σ q)
    (hsym : ∀ t ∈ Ico 0 σ, ∀ s, G t (-s) = (-(G t s).1, (G t s).2)) (hσ : σ ≤ 88)
    (h0 : ∀ s, 300 < N (0,0) (G 0 s)) {e : ℝ} (he : e^2 = 1) (hy : 10 < e*(G 0 0).2) :
    9 ≤ e*q.2 := by
  obtain ⟨a, ha, H⟩ := hq 1 one_pos
  have hm : (a+σ)/2 ∈ Ioo a σ := ⟨by linarith [ha.2], by linarith [ha.2]⟩
  have h1 := H _ hm 0
  have h2 := axis_barrier h hsym hσ h0 he hy ((a+σ)/2) ⟨by linarith [ha.1, hm.1], hm.2⟩
  have h3 := (abs_snd_le (G ((a+σ)/2) 0 - q)).trans_lt h1
  simp only [Prod.snd_sub] at h3
  have h4 : |e*((G ((a+σ)/2) 0).2 - q.2)| < 1 := by
    rw [abs_mul, show |e| = 1 from (pow_eq_one_iff_of_nonneg (abs_nonneg e) two_ne_zero).1 (by rw [sq_abs, he]), one_mul]
    exact h3
  have := (abs_lt.1 h4).2
  linarith

/-! ## From initial curves to flows -/

lemma LI_eq {c1 c2 v th : ℝ → ℝ} (h : InitC c1 c2 v th) (A B : Plane → ℝ) : LI A B c1 c2 =
    ∫ s in (0:ℝ)..2*Real.pi, (A (c1 s, c2 s)*(v s*Real.cos (th s)) + B (c1 s, c2 s)*(v s*Real.sin (th s))) := by
  unfold LI
  refine intervalIntegral.integral_congr fun s _ => ?_
  beta_reduce
  rw [(h.d1 s).deriv, (h.d2 s).deriv]

lemma form_eq {c1 c2 v th : ℝ → ℝ} (h : InitC c1 c2 v th) {A B : Plane → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (g0 : g 0 = 0) (g1 : g (2*Real.pi) = 2*Real.pi)
    {c : Curve} (hc : ∀ s, c s = (c1 (g (2*Real.pi*s)), c2 (g (2*Real.pi*s)))) :
    integrateForm c A B = LI A B c1 c2 := by
  have dg : ∀ s, HasDerivAt (fun s => g (2*Real.pi*s)) (deriv g (2*Real.pi*s)*(2*Real.pi)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => 2*Real.pi*s) (2*Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2*Real.pi)
    exact hcomp ((hg.differentiable (by simp) _).hasDerivAt) h1
  have cdg : Continuous fun s => deriv g (2*Real.pi*s)*(2*Real.pi) :=
    ((contDiff_infty_iff_deriv.1 hg).2.continuous.comp (by fun_prop)).mul continuous_const
  have cc1 : Continuous c1 := continuous_iff_continuousAt.2 fun s => (h.d1 s).continuousAt
  have cc2 : Continuous c2 := continuous_iff_continuousAt.2 fun s => (h.d2 s).continuousAt
  have cv := h.v_smooth.continuous
  have ct := h.th_smooth.continuous
  have cA := hA.continuous
  have cB := hB.continuous
  have key := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := fun s => g (2*Real.pi*s))
    (f' := fun s => deriv g (2*Real.pi*s)*(2*Real.pi))
    (g := fun s => A (c1 s, c2 s)*(v s*Real.cos (th s)) + B (c1 s, c2 s)*(v s*Real.sin (th s)))
    (fun s _ => dg s) cdg.continuousOn (by fun_prop)
  beta_reduce at key
  rw [mul_zero, mul_one, g0, g1] at key
  rw [LI_eq h, ← key]
  unfold integrateForm
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hd : deriv c s = (v (g (2*Real.pi*s))*Real.cos (th (g (2*Real.pi*s)))*(deriv g (2*Real.pi*s)*(2*Real.pi)),
      v (g (2*Real.pi*s))*Real.sin (th (g (2*Real.pi*s)))*(deriv g (2*Real.pi*s)*(2*Real.pi))) := by
    rw [show c = fun s => (c1 (g (2*Real.pi*s)), c2 (g (2*Real.pi*s))) from funext hc]
    exact ((hcomp (h.d1 _) (dg s)).prodMk (hcomp (h.d2 _) (dg s))).deriv
  beta_reduce
  simp only [hd, hc, Function.comp]
  ring

lemma kap_area (k : ℝ) (z : Plane) : kap (fun z => -(z.2-k)) (fun z => z.1) z = 2 := by
  unfold kap
  have h1 : HasFDerivAt (fun z : Plane => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : Plane => -(z.2-k)) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hasFDerivAt_snd.sub_const k).neg
  rw [h1.fderiv, h2.fderiv]; simp; norm_num

/-- Everything needed from the flow of one of the explicit curves. -/
lemma flow_pack {c1 c2 v th hh : ℝ → ℝ} (h : InitC c1 c2 v th) (hb : ∀ p, |hh p| ≤ 2)
    (hLI : ∀ A B : Plane → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      LI A B c1 c2 = ∫ p in (-Real.pi)..Real.pi, Om A B p (hh p))
    (hN : ∀ s, 300 < N (0,0) (c1 s, c2 s)) {e : ℝ} (he : e^2 = 1) (hy : 10 < e*c2 0) :
    ∃ G σ q, IsShortening G σ ∧ ExtinguishesAt G σ q ∧ 9 ≤ e*q.2 ∧
      (∀ t ∈ Ico 0 σ, 10 < e*(G t 0).2) ∧
      ∀ A B : Plane → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
        integrateForm (G 0) A B = ∫ p in (-Real.pi)..Real.pi, Om A B p (hh p) := by
  obtain ⟨G, σ, q, h1, h2, h3, ⟨g, hg, g0, g1, hG⟩, har⟩ := exists_flow h
  suffices hσ : σ ≤ 88 by
    have n0 : ∀ s, 300 < N (0,0) (G 0 s) := fun s => by rw [hG]; exact hN _
    have y0 : 10 < e*(G 0 0).2 := by rw [hG, mul_zero, g0]; exact hy
    exact ⟨G, σ, q, h1, h2, extinct_side h1 h2 h3 hσ n0 he y0, axis_barrier h1 h3 hσ n0 he y0, fun A B hA hB => by rw [form_eq h hA hB hg g0 g1 hG, hLI A B hA hB]⟩
  have hA : ContDiff ℝ ∞ (fun z : Plane => -(z.2-c2 0)) := by fun_prop
  have hB : ContDiff ℝ ∞ (fun z : Plane => z.1) := by fun_prop
  have b1 := int_bd hA hB (M := 2) (fun z => by rw [kap_area]; norm_num) hb
  rw [← hLI _ _ hA hB, LI_eq h] at b1
  have b2 := (abs_le.1 b1).2
  have b3 : 4*Real.pi*σ ≤ 176*Real.pi*2 := by
    rw [har]; refine le_trans (le_of_eq ?_) b2
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce; ring
  have := Real.pi_pos
  by_contra hn
  push Not at hn
  nlinarith

lemma N_polar (r w : ℝ) : N (0,0) (r*Real.sin w, r*Real.cos w) = r^2 := by
  unfold N; have := Real.sin_sq_add_cos_sq w
  simp only [sub_zero]; linear_combination r^2*this

theorem flowF : ∃ G σ q, IsShortening G σ ∧ ExtinguishesAt G σ q ∧ 9 ≤ (-1)*q.2 ∧
      (∀ t ∈ Ico 0 σ, 10 < (-1)*(G t 0).2) ∧
      ∀ A B : Plane → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
        integrateForm (G 0) A B = ∫ p in (-Real.pi)..Real.pi, Om A B p (hF p) := by
  obtain ⟨v, th, h⟩ := initF
  refine flow_pack h hF_bd (fun A B hA hB => LI_F hA hB) (fun s => ?_) (by norm_num) ?_
  · have h1 : N (0,0) (F1 s, F2 s) = (20+Real.cos s)^2 := by
      rw [← N_polar _ (wF s)]; unfold N F1 F2; ring
    rw [h1]; nlinarith [Real.neg_one_le_cos s]
  · simp [F2, wF]; norm_num

theorem flowG {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ G σ q, IsShortening G σ ∧ ExtinguishesAt G σ q ∧ 9 ≤ 1*q.2 ∧
      (∀ t ∈ Ico 0 σ, 10 < 1*(G t 0).2) ∧
      ∀ A B : Plane → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
        integrateForm (G 0) A B = ∫ p in (-Real.pi)..Real.pi, Om A B p (hG ε p) := by
  obtain ⟨v, th, h⟩ := initG hε hε1
  have hq := fun s => (abs_le.1 (qG_bd hε hε1 s)).1
  refine flow_pack h (hG_bd hε hε1) (fun A B hA hB => LI_G hA hB hε hε1) (fun s => ?_) (by norm_num) ?_
  · have h1 : N (0,0) (G1 ε s, G2 ε s) = (20+qG ε s)^2 := N_polar _ _
    rw [h1]; nlinarith [hq s]
  · have h1 : G2 ε 0 = 20+qG ε 0 := by simp [G2, pG]
    rw [h1]; linarith [hq 0]

/-- The two families are arbitrarily close in the flat norm. -/
lemma flat_close {c : Curve} (hc : ∀ A B : Plane → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      integrateForm c A B = ∫ p in (-Real.pi)..Real.pi, Om A B p (hF p)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G σ q, IsShortening G σ ∧ ExtinguishesAt G σ q ∧ 9 ≤ 1*q.2 ∧
      (∀ t ∈ Ico 0 σ, 10 < 1*(G t 0).2) ∧ FlatClose c (G 0) δ := by
  have lim := profile_lim.const_mul 44
  rw [mul_zero] at lim
  obtain ⟨ε, hb, hε⟩ := ((lim.eventually (gt_mem_nhds hδ)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨G, σ, q, g1, g2, g3, g5, g4⟩ := flowG hε.1 hε.2
  refine ⟨G, σ, q, g1, g2, g3, g5, _, hb, fun A B hAB => ?_⟩
  obtain ⟨hA, hB, -, -, hk⟩ := hAB
  have hpi := Real.pi_pos
  have cF := Om_cont hA hB hF_cont
  have cG := Om_cont hA hB (hG_cont hε.1)
  rw [hc A B hA hB, g4 A B hA hB, ← intervalIntegral.integral_sub (cF.intervalIntegrable _ _)
    (cG.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (MeasureTheory.ae_of_all _ fun y _ => ?_)
    ((continuous_const.mul (hF_cont.sub (hG_cont hε.1)).abs).intervalIntegrable _ _)
  have := Om_bd hA hB (M := 1) (fun z => (hk z).2) (hF_bd y) (hG_bd hε.1 hε.2 y) y
  rw [Real.norm_eq_abs]; linarith

/-- The extinction point is not continuous in the flat norm. -/
theorem not_extinction : ¬ ExtinctionStability := by
  intro hE
  obtain ⟨F, τ, p, f1, f2, f3, -, f4⟩ := flowF
  obtain ⟨δ, hδ, H⟩ := hE F τ p f1 f2 1 one_pos
  obtain ⟨G, σ, q, g1, g2, g3, -, hcl⟩ := flat_close f4 hδ
  have a := H G σ q g1 g2 hcl
  have c := (le_abs_self _).trans (abs_snd_le (q - p))
  simp only [Prod.snd_sub] at c
  linarith

/-- The fixed-time question also has a negative answer, already for uniform closeness. -/
theorem not_fixed_time : ¬ FixedTimeStability := by
  intro hE
  obtain ⟨F, τ, p, f1, f2, f3, -, f4⟩ := flowF
  obtain ⟨a, ha, hT⟩ := f2 1 one_pos
  have hm : (a+τ)/2 ∈ Ioo a τ := ⟨by linarith [ha.2], by linarith [ha.2]⟩
  have hF := hT _ hm
  set T := (a+τ)/2
  obtain ⟨δ, hδ, H⟩ := hE F τ p f1 f2 T ⟨ha.1.trans hm.1, hm.2⟩ 0 1 one_pos
  obtain ⟨G, σ, q, g1, g2, -, g5, hcl⟩ := flat_close f4 hδ
  obtain ⟨hTσ, ψ, ⟨hψ, hper, -⟩, hc⟩ := H G σ q g1 g2 hcl
  have ht : T ∈ Ico 0 σ := ⟨(ha.1.trans hm.1).le, hTσ⟩
  have hb := g5 T ht
  -- the lift hits an integer on [0,1]
  have hψ1 : ψ 1 = ψ 0 + 1 := by simpa using hper 0
  obtain ⟨s, hs, hs2⟩ := intermediate_value_Icc zero_le_one hψ.continuous.continuousOn
    (show ((⌈ψ 0⌉ : ℤ) : ℝ) ∈ Icc (ψ 0) (ψ 1) from
      ⟨Int.le_ceil _, by rw [hψ1]; exact (Int.ceil_lt_add_one _).le⟩)
  have hc := hc 0 le_rfl s hs
  simp only [iteratedDeriv_zero, Function.comp] at hc
  have hG : G T (ψ s) = G T 0 := by
    have := (g1.2.2.2.1 _ ht).2.1.int_mul ⌈ψ 0⌉ 0
    rw [hs2]; simpa using this
  rw [hG] at hc
  have h1 := (abs_lt.1 ((abs_snd_le _).trans_lt hc)).1
  have h2 := (abs_lt.1 ((abs_snd_le _).trans_lt (hF s))).2
  simp only [Prod.snd_sub] at h1 h2
  linarith

end

end CSF

/-- Both halves of the statement fail: see `CSF.not_fixed_time` and `CSF.not_extinction`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491098.main) := by
  exact fun h => CSF.not_extinction h.2
