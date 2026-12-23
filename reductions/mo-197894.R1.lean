import OMAStatements.S_mo_197894

-- Credit: @UlteriorAI

/-!
# Recovering the increment from the mean expansion

Discrete concavity lets us bound an increment by backward and forward secants
of signed length asymptotic to c n^(2/3). After normalizing and subtracting the
leading term, each secant tends to a/6 - c/4, where a is the coefficient of
n^(1/6) in the mean expansion. The two signs of c give the increment limit as
c approaches zero. The expansion also determines the first scaled moment.

The secant argument formalizes an approach in @strickvl'scale Left to Solve note.
Baik–Deift–Johansson prove convergence of moments (arXiv:math/9810105, Theorem 1.2).
Marciniak–Maślanka–Śniady prove the needed first-row growth monotonicity
(arXiv:2005.13824, Lemma 2.4), which gives concavity via Schensted'scale theorem.
Bornemann'scale Theorem 7.1 (arXiv:2301.02022) gives the fixed-size mean coefficients
under additional hypotheses.
-/

namespace OMA.R_mo_197894_R1

open Filter OMA.S_mo_197894
open scoped Topology

private lemma scale_pow (n k : ℕ) : scale n ^ k = (n : ℝ) ^ (1/6 * k : ℝ) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]

private lemma scale_six (n : ℕ) : scale n ^ 6 = n := by
  rw [scale_pow]
  norm_num

private lemma scale_three (n : ℕ) : scale n ^ 3 = Real.sqrt n := by
  rw [scale_pow, Real.sqrt_eq_rpow]
  norm_num

private lemma scale_five (n : ℕ) : scale n ^ 5 = (n : ℝ) ^ (5/6 : ℝ) := by
  rw [scale_pow]
  congr 1
  norm_num

private lemma scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

private lemma tendsto_scale_inv_pow (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (scale n ^ k)⁻¹) atTop (𝓝 0) := by
  have h : (0 : ℝ) < 1 / 6 * k := by positivity
  simpa only [scale_pow, ← Real.rpow_neg (Nat.cast_nonneg _), Function.comp_def] using
    ((tendsto_rpow_neg_atTop h).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

private noncomputable def nearby (c : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) + c * scale n ^ 4⌋₊

private noncomputable def step (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((m n : ℝ) - n) / scale n ^ 4

private lemma nearby_step (c : ℝ) :
    Tendsto (step (nearby c)) atTop (𝓝 c) := by
  let y := fun n : ℕ => (n : ℝ) + c * scale n ^ 4
  have hfac : Tendsto (fun n => 1 + c * (scale n ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_scale_inv_pow 2 (by decide)).const_mul c)
  have hy : ∀ᶠ n in atTop, 0 ≤ y n := by
    filter_upwards [hfac.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
      eventually_gt_atTop 0] with n hfac hn
    have hs := scale_pos hn
    have heq : y n = scale n ^ 6 * (1 + c * (scale n ^ 2)⁻¹) := by
      dsimp [y]
      rw [← scale_six n]
      field_simp
    rw [heq]
    positivity
  have hlow : Tendsto (fun n => c - (scale n ^ 4)⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub (tendsto_scale_inv_pow 4 (by decide))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hy, eventually_gt_atTop 0] with n hyn hn
    have hs : 0 < scale n ^ 4 := pow_pos (scale_pos hn) _
    have hf := Nat.lt_floor_add_one (y n)
    change y n < (nearby c n : ℝ) + 1 at hf
    apply le_of_lt
    apply (lt_div_iff₀ hs).2
    rw [sub_mul, inv_mul_cancel₀ hs.ne']
    dsimp [y] at hf
    linarith
  · filter_upwards [hy, eventually_gt_atTop 0] with n hyn hn
    have hf : (nearby c n : ℝ) ≤ y n := Nat.floor_le hyn
    apply (div_le_iff₀ (pow_pos (scale_pos hn) _)).2
    dsimp [y] at hf
    linarith

private lemma normalized_nearby {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (step m) atTop (𝓝 c)) :
    Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 1 + step m n * (scale n ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hm.mul (tendsto_scale_inv_pow 2 (by decide)))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs := (scale_pos hn).ne'
  unfold step
  rw [← scale_six n]
  field_simp
  ring

private lemma nearby_tendsto_atTop {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto m atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hm.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)),
    eventually_gt_atTop 0] with n h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  linarith [(lt_div_iff₀ hn').mp h]

private lemma ratio_tendsto {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n => scale (m n) / scale n) atTop (𝓝 1) := by
  have h := (Real.continuousAt_rpow_const (1 : ℝ) (1/6 : ℝ)
    (Or.inl one_ne_zero)).tendsto.comp hm
  rw [Real.one_rpow] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) _

private noncomputable def geometric (t : ℝ) : ℝ :=
  1 + t + t^2 + t^3 + t^4 + t^5

private lemma geometric_mul (t : ℝ) : (t - 1) * geometric t = t ^ 6 - 1 := by
  unfold geometric
  ring

-- Algebraic identity for the normalized secant between the sixth powers of x and t*x.
private lemma secant_identity (x t a u v : ℝ) (hx : 0 < x) (ht : 0 < t)
    (hne : t ^ 6 ≠ 1) :
    x^5 * ((2 * (t*x)^3 + a*(t*x) + 1/2 + v/(t*x) -
        (2*x^3 + a*x + 1/2 + u/x)) / (x^6 * (t^6-1)) - (x^3)⁻¹) =
      a / geometric t - (x^6 * (t^6-1) / x^4)/(1+t^3)^2 +
        (v/t - u)/(x^6 * (t^6-1) / x^4) := by
  have hg : geometric t ≠ 0 := by unfold geometric; positivity
  have hsum : (1 + t ^ 3) ≠ 0 := by positivity
  have hden : t ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hne
  have ht3 : 2 * (t^3 - 1) / (t^6 - 1) = 2 / (1+t^3) := by
    field_simp
    ring
  have ht1 : (t - 1) / (t^6 - 1) = 1 / geometric t := by
    field_simp
    exact geometric_mul t
  have hlin : x^5 * (a*(t*x)-a*x) / (x^6*(t^6-1)) = a / geometric t := by
    calc
      _ = a * ((t - 1) / (t^6 - 1)) := by field_simp
      _ = _ := by rw [ht1]; ring
  have hroot : x^5 * (2*(t*x)^3-2*x^3) / (x^6*(t^6-1)) - x^5 * (x^3)⁻¹ =
      -(x^6 * (t^6-1) / x^4)/(1+t^3)^2 := by
    calc
      _ = x^2 * (2 * (t^3 - 1)/(t^6-1) - 1) := by
        field_simp
      _ = _ := by
        rw [ht3]
        field_simp
        ring
  have herr : x^5 * (v/(t*x)-u/x) / (x^6*(t^6-1)) =
      (v/t-u)/(x^6*(t^6-1)/x^4) := by
    field_simp
  calc
    _ = x^5 * (a*(t*x)-a*x) / (x^6*(t^6-1)) +
        (x^5 * (2*(t*x)^3-2*x^3) / (x^6*(t^6-1)) - x^5 * (x^3)⁻¹) +
        x^5 * (v/(t*x)-u/x) / (x^6*(t^6-1)) := by ring
    _ = _ := by rw [hlin, hroot, herr, neg_div, ← sub_eq_add_neg]

private lemma secant_limit (f : ℕ → ℝ) (a b c : ℝ) (hc : c ≠ 0) {m : ℕ → ℕ}
    (hm : Tendsto (step m) atTop (𝓝 c))
    (hr : Tendsto (fun n => scale n * (f n - 2 * Real.sqrt n - a * scale n - 1/2))
      atTop (𝓝 b)) :
    Tendsto (fun n => scale n ^ 5 *
      ((f (m n) - f n) / ((m n : ℝ) - n) - (Real.sqrt n)⁻¹))
      atTop (𝓝 (a / 6 - c / 4)) := by
  let r := fun n => scale n * (f n - 2 * Real.sqrt n - a * scale n - 1/2)
  let t := fun n => scale (m n) / scale n
  have hratio := normalized_nearby hm
  have hmtop := nearby_tendsto_atTop hratio
  have ht : Tendsto t atTop (𝓝 1) := ratio_tendsto hratio
  have hg : Tendsto (fun n => geometric (t n)) atTop (𝓝 6) := by
    have hcont : Continuous geometric := by unfold geometric; fun_prop
    have h := (hcont.continuousAt (x := (1 : ℝ))).tendsto.comp ht
    norm_num [geometric] at h
    exact h
  have hden : Tendsto (fun n => (1 + t n ^ 3) ^ 2) atTop (𝓝 4) := by
    have hz := ((tendsto_const_nhds (x := (1 : ℝ))).add (ht.pow 3)).pow 2
    norm_num at hz
    exact hz
  have herror : Tendsto (fun n => (r (m n) / t n - r n) / step m n) atTop (𝓝 0) := by
    have hz := (((hr.comp hmtop).div ht one_ne_zero).sub hr).div hm hc
    simpa [Function.comp_def, r, Pi.div_def] using hz
  have h := (((tendsto_const_nhds (x := a)).div hg (by norm_num : (6:ℝ) ≠ 0)).sub
      (hm.div hden (by norm_num : (4:ℝ) ≠ 0))).add herror
  simp only [add_zero] at h
  refine h.congr' ?_
  have hc' : ∀ᶠ n in atTop, step m n ≠ 0 :=
    hm.eventually (isOpen_ne.mem_nhds hc)
  filter_upwards [eventually_gt_atTop 0, hmtop.eventually_gt_atTop 0, hc'] with n hn hmn hstep
  have hs := scale_pos hn
  have hsm := scale_pos hmn
  have htpos : 0 < t n := div_pos hsm hs
  have hx : t n * scale n = scale (m n) := div_mul_cancel₀ _ hs.ne'
  have hd : scale n ^ 6 * (t n ^ 6 - 1) = (m n : ℝ) - n := by
    calc
      _ = (t n * scale n)^6 - scale n ^ 6 := by ring
      _ = _ := by rw [hx, scale_six, scale_six]
  have hne : t n ^ 6 ≠ 1 := by
    intro he
    apply hstep
    unfold step
    rw [← hd, he, sub_self, mul_zero, zero_div]
  have hf (k : ℕ) (hk : 0 < k) :
      f k = 2 * scale k ^ 3 + a * scale k + 1/2 + r k / scale k := by
    have hs' := (scale_pos hk).ne'
    dsimp [r]
    rw [mul_div_cancel_left₀ _ hs', scale_three]
    ring
  symm
  rw [hf (m n) hmn, hf n hn, ← scale_three, ← hd, ← hx]
  have hident := secant_identity (scale n) (t n) a (r n) (r (m n)) hs htpos hne
  rw [hident]
  simp only [Pi.div_apply, step, hd]

private lemma secant_bounds (f : ℕ → ℝ)
    (hconc : Antitone fun n => f (n + 1) - f n) (i k : ℕ) :
    (k : ℝ) * (f (i + k + 1) - f (i + k)) ≤ f (i + k) - f i ∧
    f (i + k) - f i ≤ (k : ℝ) * (f (i + 1) - f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl := hconc (Nat.le_succ (i + k))
    have hr := hconc (Nat.le_add_right i k)
    have hkl := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    simp only [Nat.add_succ, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

private lemma increment_limit (f : ℕ → ℝ) (a b : ℝ)
    (hconc : Antitone fun n => f (n + 1) - f n)
    (hr : Tendsto (fun n => scale n * (f n - 2 * Real.sqrt n - a * scale n - 1/2))
      atTop (𝓝 b)) :
    Tendsto (fun n => scale n ^ 5 * (f (n+1)-f n-(Real.sqrt n)⁻¹))
      atTop (𝓝 (a/6)) := by
  apply tendsto_order.2
  constructor
  · intro lower hlo
    let c := 2 * (a/6-lower)
    have hc : 0 < c := by dsimp [c]; linarith
    have htarget : lower < a/6-c/4 := by dsimp [c]; linarith
    have hs := secant_limit f a b c hc.ne' (nearby_step c) hr
    filter_upwards [hs.eventually (lt_mem_nhds htarget),
        (nearby_step c).eventually (lt_mem_nhds hc)] with n hs hn
    let m := nearby c n
    have hh : 0 < (m : ℝ) - n := (div_pos_iff.mp hn).resolve_right
      (fun h => (not_lt_of_ge (pow_nonneg (scale_nonneg n) 4)) h.2) |>.1
    have hnm : n ≤ m := by exact_mod_cast (le_of_lt (sub_pos.mp hh))
    have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := Nat.cast_sub hnm
    have hupper := (secant_bounds f hconc n (m - n)).2
    rw [Nat.add_sub_of_le hnm, hcast] at hupper
    have hdiv : (f m - f n) / ((m : ℝ) - n) ≤ f (n + 1) - f n :=
      (div_le_iff₀ hh).2 (by simpa only [mul_comm] using hupper)
    exact hs.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hdiv _)
      (pow_nonneg (scale_nonneg n) 5))
  · intro upper hup
    let c := 2 * (a/6-upper)
    have hc : c < 0 := by dsimp [c]; linarith
    have htarget : a/6-c/4 < upper := by dsimp [c]; linarith
    have hs := secant_limit f a b c hc.ne (nearby_step c) hr
    filter_upwards [hs.eventually (gt_mem_nhds htarget),
        (nearby_step c).eventually (gt_mem_nhds hc)] with n hs hn
    let m := nearby c n
    have hh : (m : ℝ) - n < 0 := (div_neg_iff.mp hn).resolve_left
      (fun h => (not_lt_of_ge (pow_nonneg (scale_nonneg n) 4)) h.2) |>.1
    have hmn : m ≤ n := by exact_mod_cast (le_of_lt (sub_neg.mp hh))
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hmn
    have hlower := (secant_bounds f hconc m (n - m)).1
    rw [Nat.add_sub_of_le hmn, hcast] at hlower
    have hdiv : f (n + 1) - f n ≤ (f m - f n) / ((m : ℝ) - n) := by
      apply (le_div_iff_of_neg hh).2
      calc
        f m - f n = -(f n - f m) := by ring
        _ ≤ -(((n : ℝ) - m) * (f (n + 1) - f n)) := neg_le_neg hlower
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hdiv _)
      (pow_nonneg (scale_nonneg n) 5)).trans_lt hs

private lemma average_scaled_eq (n : ℕ) :
    average n (scaled n) = (mean n - 2 * Real.sqrt n) / scale n := by
  classical
  unfold mean average scaled
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma first_moment_limit (a b : ℝ)
    (hr : Tendsto (fun n => scale n * (mean n - 2 * Real.sqrt n - a * scale n - 1/2))
      atTop (𝓝 b)) :
    Tendsto (fun n => average n (scaled n)) atTop (𝓝 a) := by
  let r := fun n => scale n * (mean n - 2 * Real.sqrt n - a * scale n - 1/2)
  have hs : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_scale_inv_pow 1 (by decide)
  have hb := (tendsto_scale_inv_pow 2 (by decide)).mul hr
  have h := (tendsto_const_nhds (x := a)).add
    ((hs.const_mul (1/2 : ℝ)).add hb)
  simp only [mul_zero, zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [average_scaled_eq]
  have hs0 := (scale_pos hn).ne'
  change a + (1/2 * (scale n)⁻¹ + (scale n ^ 2)⁻¹ * r n) =
    (mean n - 2 * Real.sqrt n) / scale n
  dsimp [r]
  field_simp
  ring

/-- The second raw moment of the centered and scaled length converges. -/
def H1 : Prop :=
  ∃ b : ℝ, Tendsto (fun n => average n (fun π => (scaled n π)^2)) atTop (𝓝 b)

/-- The mean expansion with the limiting second moment as its last coefficient. -/
def H2 : Prop :=
  ∀ b : ℝ, Tendsto (fun n => average n (fun π => (scaled n π)^2)) atTop (𝓝 b) →
    ∃ a : ℝ, Tendsto (fun n => scale n * (mean n - 2 * Real.sqrt n -
      a * scale n - 1/2)) atTop (𝓝 (b / 60))

/-- The expected length is discretely concave. -/
def H3 : Prop :=
  Antitone (fun n => mean (n + 1) - mean n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_197894.main := by
  intro h1 h2 h3
  obtain ⟨b, hb⟩ := h1
  obtain ⟨a, ha⟩ := h2 b hb
  refine ⟨a, b, first_moment_limit a (b / 60) ha, hb, ha, ?_⟩
  simpa only [scale_five] using increment_limit mean a (b / 60) h3 ha

end OMA.R_mo_197894_R1
