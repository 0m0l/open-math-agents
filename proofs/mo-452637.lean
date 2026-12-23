import OMAStatements.S_mo_452637

namespace OMA.Mo452637

open Real Set MeasureTheory Filter
open scoped ENNReal

noncomputable abbrev pp452 (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

lemma pp452_succ (a : ℝ) (n : ℕ) : pp452 a (n+1) = pp452 a n * (a+n) :=
  ascPochhammer_succ_eval n a

lemma pp452_first (a : ℝ) (n : ℕ) : pp452 a (n+1) = a * pp452 (a+1) n := by
  induction n with
  | zero => simp [pp452_succ, pp452, ascPochhammer_zero]
  | succ n ih =>
    rw [pp452_succ, ih, pp452_succ]
    push_cast
    ring

lemma ig452_succ (a : ℝ) : (Gamma a)⁻¹ = a * (Gamma (a+1))⁻¹ := by
  by_cases h : a = 0
  · subst a
    simp [Real.Gamma_zero]
  rw [Real.Gamma_add_one h]
  by_cases hg : Gamma a = 0
  · simp [hg]
  · field_simp

lemma hg452_coeff_recurrence (a b c : ℝ) (n : ℕ) (hc : pp452 c (n+1) ≠ 0) :
    (n + 1 : ℝ) * (c + n) * ordinaryHypergeometricCoefficient a b c (n+1) =
      (a+n)*(b+n)*ordinaryHypergeometricCoefficient a b c n := by
  rw [pp452_succ] at hc
  change _ * _ * (((n+1).factorial : ℝ)⁻¹ * pp452 a (n+1) * pp452 b (n+1) *
    (pp452 c (n+1))⁻¹) = _ * _ * ((n.factorial : ℝ)⁻¹ * pp452 a n * pp452 b n *
    (pp452 c n)⁻¹)
  have hc' := (mul_ne_zero_iff.mp hc)
  simp only [pp452_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hc'.1, hc'.2]

lemma pp452_zero (a : ℝ) : pp452 a 0 = 1 := by
  simp [pp452, ascPochhammer_zero]

lemma pp452_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < pp452 a n := by
  induction n with
  | zero => simp [pp452_zero]
  | succ n ih =>
    rw [pp452_succ]
    exact mul_pos ih (by positivity)

lemma pp452_ne {a : ℝ} (ha : ∀ n : ℕ, a ≠ -(n : ℝ)) (n : ℕ) : pp452 a n ≠ 0 := by
  induction n with
  | zero => simp [pp452_zero]
  | succ n ih =>
    rw [pp452_succ]
    exact mul_ne_zero ih (by intro h; exact ha n (eq_neg_of_add_eq_zero_left h))

lemma g452_add_nat (a : ℝ) (n : ℕ) :
    (Gamma a)⁻¹ = pp452 a n * (Gamma (a+n))⁻¹ := by
  induction n with
  | zero => simp [pp452_zero]
  | succ n ih =>
    rw [pp452_succ, Nat.cast_succ, ← add_assoc, mul_assoc, ← ig452_succ, ← ih]

lemma gamma452_add_nat {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Gamma (a+n) = Gamma a * pp452 a n := by
  induction n with
  | zero => simp [pp452_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, pp452_succ]
    ring

noncomputable abbrev g452 (a : ℝ) := (Gamma a)⁻¹

-- The reciprocal Gamma factor regularizes the lower parameter of the left series.
-- The coefficients of the right series include both parities in one sequence.
noncomputable def L452 (a b c : ℝ) (n : ℕ) :=
  pp452 a n * pp452 b n * g452 (c+n) / (n.factorial : ℝ)

noncomputable def R452 (a b : ℝ) (n : ℕ) :=
  pp452 a n * pp452 b n * g452 ((a+n+1)/2) * g452 ((b+n+1)/2) * √π /
    ((2 : ℝ)^n * (n.factorial : ℝ))

lemma L452_hg {a b c : ℝ} (hc : ∀ n : ℕ, c ≠ -(n : ℝ)) (n : ℕ) :
    L452 a b c n = g452 c * ordinaryHypergeometricCoefficient a b c n := by
  change _ = _ * ((↑n.factorial : ℝ)⁻¹ * pp452 a n * pp452 b n * (pp452 c n)⁻¹)
  have he : g452 (c+n) = g452 c * (pp452 c n)⁻¹ := by
    change (Gamma (c+n))⁻¹ = (Gamma c)⁻¹ * _
    rw [g452_add_nat c n]
    field_simp [pp452_ne hc n]
  rw [L452, he]
  ring

lemma L452_eval {a b c : ℝ} (hc : ∀ n : ℕ, c ≠ -(n : ℝ)) (z : ℝ) :
    (∑' n, L452 a b c n * z^n) = g452 c * ₂F₁ a b c z := by
  rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  congr 1
  funext n
  rw [L452_hg hc, smul_eq_mul, mul_assoc]


lemma pp452_terminate (m : ℕ) : ∀ n : ℕ, m < n → pp452 (-(m : ℝ)) n = 0 := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro h
    rw [pp452_succ]
    by_cases hn : m = n
    · subst n
      simp
    · rw [ih (by omega), zero_mul]

lemma hg452_summable {a b c z : ℝ} (hc : ∀ n : ℕ, c ≠ -(n : ℝ)) (hz : |z| < 1) :
    Summable (fun n => ordinaryHypergeometricCoefficient a b c n * z^n) := by
  by_cases ha : ∃ n : ℕ, a = -(n : ℝ)
  · obtain ⟨m, rfl⟩ := ha
    apply (summable_nat_add_iff (m+1)).mp
    have h : (fun n => ordinaryHypergeometricCoefficient (-(m : ℝ)) b c (n+(m+1)) *
        z^(n+(m+1))) = fun _ : ℕ => 0 := by
      funext n
      change ((_:ℝ) * pp452 (-(m : ℝ)) (n+(m+1)) * _ * _) * _ = 0
      rw [pp452_terminate m _ (by omega)]
      simp
    rw [h]
    exact summable_zero
  by_cases hb : ∃ n : ℕ, b = -(n : ℝ)
  · obtain ⟨m, rfl⟩ := hb
    apply (summable_nat_add_iff (m+1)).mp
    have h : (fun n => ordinaryHypergeometricCoefficient a (-(m : ℝ)) c (n+(m+1)) *
        z^(n+(m+1))) = fun _ : ℕ => 0 := by
      funext n
      change ((_:ℝ) * _ * pp452 (-(m : ℝ)) (n+(m+1)) * _) * _ = 0
      rw [pp452_terminate m _ (by omega)]
      simp
    rw [h]
    exact summable_zero
  have hr : (ordinaryHypergeometricSeries ℝ a b c).radius = 1 :=
    ordinaryHypergeometricSeries_radius_eq_one ℝ a b c fun n =>
      ⟨by intro h; exact ha ⟨n, by linarith⟩,
       by intro h; exact hb ⟨n, by linarith⟩,
       by intro h; exact hc n (by linarith)⟩
  have hm : z ∈ Metric.eball 0 (ordinaryHypergeometricSeries ℝ a b c).radius := by
    rw [hr, Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.mpr hz
  simpa only [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] using (ordinaryHypergeometricSeries ℝ a b c).summable hm

lemma L452_summable {a b c z : ℝ} (hc : ∀ n : ℕ, c ≠ -(n : ℝ)) (hz : |z| < 1) :
    Summable (fun n => L452 a b c n * z^n) := by
  simpa only [L452_hg hc, mul_assoc] using (hg452_summable (a := a) (b := b) hc hz).mul_left (g452 c)

lemma pp452_one_nat (n : ℕ) : pp452 1 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [pp452_zero]
  | succ n ih =>
    rw [pp452_succ, ih, Nat.factorial_succ]
    push_cast
    ring

lemma bin452_summable (a : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ => (pp452 a n / (n.factorial : ℝ)) * z^n) := by
  convert hg452_summable (a := a) (b := 1) (c := 1) (by intro n; have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
    hz using 1
  funext n
  change _ = ((n.factorial : ℝ)⁻¹ * pp452 a n * pp452 1 n * (pp452 1 n)⁻¹) * z^n
  rw [pp452_one_nat]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn]

lemma R452_two (a b : ℝ) (n : ℕ) :
    (n+1 : ℝ) * (n+2) * R452 a b (n+2) = (a+n)*(b+n)*R452 a b n := by
  have ha : g452 ((a + ↑n + 1) / 2) =
      ((a + ↑n + 1) / 2) * g452 ((a + ↑(n+2) + 1) / 2) := by
    convert ig452_succ ((a + ↑n + 1) / 2) using 2 <;> push_cast <;> ring
  have hb : g452 ((b + ↑n + 1) / 2) =
      ((b + ↑n + 1) / 2) * g452 ((b + ↑(n+2) + 1) / 2) := by
    convert ig452_succ ((b + ↑n + 1) / 2) using 2 <;> push_cast <;> ring
  simp only [R452, ha, hb]
  rw [show n + 2 = (n+1)+1 from rfl]
  simp only [pp452_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (n+1 : ℝ) ≠ 0 := by positivity
  have h2 : (n+1+1 : ℝ) ≠ 0 := by positivity
  field_simp [hn, h1, h2]
  <;> ring

lemma R452_zero (a b : ℝ) :
    R452 a b 0 = √π * g452 ((a+1)/2) * g452 ((b+1)/2) := by
  simp [R452, pp452_zero]
  ring

lemma R452_one (a b : ℝ) :
    R452 a b 1 = 2 * √π * g452 (a/2) * g452 (b/2) := by
  rw [show g452 (a/2) = (a/2) * g452 ((a+1+1)/2) by
        convert ig452_succ (a/2) using 2 <;> ring,
      show g452 (b/2) = (b/2) * g452 ((b+1+1)/2) by
        convert ig452_succ (b/2) using 2 <;> ring]
  norm_num [R452, pp452, ascPochhammer_one]
  ring

lemma R452_parity (a b : ℝ) {j : ℕ} (hj : j = 0 ∨ j = 1) (n : ℕ) :
    R452 a b (2*n+j) = R452 a b j *
      ordinaryHypergeometricCoefficient ((a+j)/2) ((b+j)/2) (j+1/2) n := by
  let A := (a+(j : ℝ))/2
  let B := (b+(j : ℝ))/2
  let C := (j : ℝ)+1/2
  change _ = _ * ordinaryHypergeometricCoefficient A B C n
  have hC : 0 < C := by dsimp [C]; positivity
  induction n with
  | zero =>
    simp [ordinaryHypergeometricCoefficient, ascPochhammer_zero]
  | succ n ih =>
    have h := R452_two a b (2*n+j)
    rw [show 2*n+j+2 = 2*(n+1)+j by omega, ih] at h
    have hh := hg452_coeff_recurrence A B C n (pp452_pos hC (n+1)).ne'
    have hmul := congrArg (fun t : ℝ => (4 * R452 a b j) * t) hh
    push_cast at h
    have hj' : (j : ℝ) * (j : ℝ) = j := by rcases hj with rfl | rfl <;> norm_num
    have hfac : ((2 : ℝ)*n+j+1)*(2*n+j+2) = 4*(n+1)*(C+n) := by
      dsimp [C]
      linear_combination hj'
    have hab : (a+(2*(n : ℝ)+j))*(b+(2*n+j)) = 4*(A+n)*(B+n) := by
      dsimp [A, B]
      ring
    simp only [← add_assoc] at hab h
    rw [hfac, hab] at h
    apply (mul_left_cancel₀ (show (4*(↑n+1)*(C+↑n) : ℝ) ≠ 0 by positivity))
    linear_combination h - hmul

lemma hg452_hasSum {A B C z : ℝ} (hC : 0 < C) (hz : |z| < 1) :
    HasSum (fun n => ordinaryHypergeometricCoefficient A B C n * z^n) (₂F₁ A B C z) := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  exact (hg452_summable (by intro n; have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) hz).hasSum

lemma R452_hasSum_parity (a b x : ℝ) (hx : |x| < 1) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    HasSum (fun n => R452 a b (2*n+j) * x^(2*n+j))
      (R452 a b j * x^j * ₂F₁ ((a+j)/2) ((b+j)/2) (j+1/2) (x^2)) := by
  have hq : |x^2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by decide)
  have hc : 0 < (j : ℝ)+1/2 := by positivity
  have h := (hg452_hasSum (A := (a+j)/2) (B := (b+j)/2) hc hq).mul_left (R452 a b j * x^j)
  refine h.congr_fun ?_
  intro n
  rw [R452_parity a b hj, pow_add, pow_mul]
  ring

lemma R452_hasSum {a b x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => R452 a b n * x^n)
      (R452 a b 0 * ₂F₁ (a/2) (b/2) (1/2) (x^2) +
        R452 a b 1 * x * ₂F₁ ((a+1)/2) ((b+1)/2) (3/2) (x^2)) := by
  have he := R452_hasSum_parity a b x hx 0 (Or.inl rfl)
  have ho := R452_hasSum_parity a b x hx 1 (Or.inr rfl)
  simp only [Nat.cast_zero, add_zero, zero_add, pow_zero, mul_one] at he
  simp only [Nat.cast_one, pow_one, show (1 : ℝ) + 1/2 = 3/2 by norm_num] at ho
  exact HasSum.even_add_odd (f := fun n => R452 a b n * x^n) he ho

lemma bin452_hasSum (a : ℝ) (_ : 0 < a) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => (pp452 a n / (n.factorial : ℝ)) * z^n) ((1-z)^(-a)) := by
  have hm : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum hm
  have h1 (n : ℕ) : (n : ℝ) ≠ -(1 : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  rw [binomialSeries_eq_ordinaryHypergeometricSeries (b := (1 : ℝ)) h1, neg_neg, zero_add,
    ← sub_eq_add_neg] at h
  apply h.congr_fun
  intro n
  rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
  change _ = (ordinaryHypergeometricSeries ℝ a 1 1 n) (fun _ => - -z)
  rw [neg_neg, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
  change _ = ((n.factorial : ℝ)⁻¹ * pp452 a n * pp452 1 n * (pp452 1 n)⁻¹) * z^n
  rw [pp452_one_nat]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn]

lemma bin452_integral (a : ℝ) (ha : 0 < a) {z : ℝ} (hz : |z| < 1)
    {w t : ℝ → ℝ} (hw : IntegrableOn w (Ioo 0 1))
    (hwn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ w u)
    (ht : Measurable t) (htb : ∀ u ∈ Ioo (0 : ℝ) 1, |t u| ≤ 1) :
    HasSum (fun n : ℕ => (pp452 a n / (n.factorial : ℝ)) * z^n *
      (∫ u in Ioo (0 : ℝ) 1, w u * t u ^ n))
      (∫ u in Ioo (0 : ℝ) 1, w u * (1 - z * t u) ^ (-a)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let k : ℕ → ℝ := fun n => pp452 a n / (n.factorial : ℝ)
  let F : ℕ → ℝ → ℝ := fun n u => k n * z^n * (w u * t u ^ n)
  let B : ℕ → ℝ → ℝ := fun n u => (k n * |z|^n) * w u
  have hn (n : ℕ) : 0 ≤ k n := div_nonneg (pp452_pos ha n).le (by positivity)
  have hk : Summable (fun n => k n * |z|^n) := bin452_summable a (by simpa using hz)
  have hmem : ∀ᵐ u : ℝ ∂μ, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun u => w u * (1 - z * t u) ^ (-a)) B
    (by intro n; exact (hw.aestronglyMeasurable.mul
      ((ht.pow_const n).aestronglyMeasurable)).const_mul _)
    (by
      intro n
      filter_upwards [hmem] with u hu
      simp only [F, B, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hn n),
        abs_of_nonneg (hwn u hu)]
      have hp : |t u| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (htb u hu)
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hn n) (by positivity)) (hwn u hu)) hp)
    (Eventually.of_forall fun u => hk.mul_right (w u))
    (by
      change Integrable (fun u => ∑' n, (k n * |z|^n) * w u) μ
      simp_rw [tsum_mul_right]
      exact hw.const_mul _)
    (by
      filter_upwards [hmem] with u hu
      have hzu : |z * t u| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg z) (htb u hu)).trans_lt hz
      rw [mul_comm (w u)]
      apply ((bin452_hasSum a ha hzu).mul_right (w u)).congr_fun
      intro n
      simp only [F, k, mul_pow]
      ring)
  simpa only [F, integral_const_mul, μ] using h

noncomputable def bw452 (b d u : ℝ) := u ^ (b-1) * (1-u) ^ (d-1)
noncomputable def qw452 (b d u : ℝ) := u ^ (b-1) * (1-u^2) ^ (d-1)

-- Substitute t = 2u / (1 + u) in the Euler beta integral.
lemma change452 (a b d x : ℝ) (hd : a = b+2*d-1) (hx : |x| < 1) :
    (∫ t in Ioo (0 : ℝ) 1, bw452 b d t * (1-((x+1)/2)*t) ^ (-a)) =
      (2 : ℝ)^b * (∫ u in Ioo (0 : ℝ) 1, qw452 b d u * (1-x*u) ^ (-a)) := by
  let f : ℝ → ℝ := fun u => 2*u/(1+u)
  let f' : ℝ → ℝ := fun u => 2/(1+u)^2
  have hder (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt f (f' u) (Ioo 0 1) u := by
    have hu1 : 0 < 1+u := by linarith [hu.1]
    have h := (((hasDerivAt_id u).const_mul 2).div ((hasDerivAt_id u).const_add 1) hu1.ne')
    convert h.hasDerivWithinAt (s := Ioo 0 1) using 1 <;> first | rfl | (dsimp [f', f, id]; ring)
  have hi : InjOn f (Ioo 0 1) := by
    intro u hu v hv he
    have hu1 : 0 < 1+u := by linarith [hu.1]
    have hv1 : 0 < 1+v := by linarith [hv.1]
    have h := (div_eq_div_iff hu1.ne' hv1.ne').mp he
    linarith [show 2*u*(1+v) - 2*v*(1+u) = 2*(u-v) by ring]
  have himg : f '' Ioo 0 1 = Ioo 0 1 := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu1 : 0 < 1+u := by linarith [hu.1]
      exact ⟨div_pos (by linarith [hu.1]) hu1, (div_lt_one hu1).2 (by linarith [hu.2])⟩
    · intro hv
      have hv2 : 0 < 2-v := by linarith [hv.2]
      refine ⟨v/(2-v), ⟨div_pos hv.1 hv2, (div_lt_one hv2).2 (by linarith [hv.2])⟩, ?_⟩
      dsimp [f]
      have hv0 := hv.1
      have h : 0 < 1 + v/(2-v) := by positivity
      apply (div_eq_iff h.ne').2
      field_simp [hv2.ne']
      <;> ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hi
    (fun t => bw452 b d t * (1-((x+1)/2)*t) ^ (-a))
  rw [himg] at h
  rw [h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hu0 := hu.1
  have hu1 := hu.2
  have hp : 0 < 1+u := by positivity
  have hm : 0 < 1-u := by linarith
  have hxu : 0 < 1-x*u := by
    have hx1 := (abs_lt.mp hx).2
    nlinarith [mul_pos (sub_pos.mpr hx1) hu0]
  have hf' : 0 ≤ f' u := by dsimp [f']; positivity
  simp only [smul_eq_mul, abs_of_nonneg hf']
  change 2/(1+u)^2 * (bw452 b d (2*u/(1+u)) *
    (1-(x+1)/2*(2*u/(1+u)))^(-a)) = _
  rw [bw452, qw452,
    show 1 - 2*u/(1+u) = (1-u)/(1+u) by field_simp; ring,
    show 1 - (x+1)/2*(2*u/(1+u)) = (1-x*u)/(1+u) by field_simp; ring,
    show 1-u^2 = (1-u)*(1+u) by ring]
  rw [Real.div_rpow (by positivity : 0 ≤ 2*u) hp.le,
    Real.div_rpow hm.le hp.le, Real.div_rpow hxu.le hp.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu0.le,
    Real.mul_rpow hm.le hp.le]
  conv_lhs =>
    rw [show (1+u)^2 = (1+u)^(2 : ℝ) by norm_num]
  calc
    _ = (2 * (2 : ℝ)^(b-1) * u^(b-1) * (1-u)^(d-1) * (1-x*u)^(-a)) /
        ((1+u)^(b-1) * (1+u)^(d-1) * (1+u)^(-a) * (1+u)^(2 : ℝ)) := by
      field_simp
      <;> ring
    _ = _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp,
        show b-1+(d-1)+(-a)+2 = -(d-1) by linarith,
        Real.rpow_neg hp.le,
        show (2 : ℝ)^b = 2 * (2 : ℝ)^(b-1) by
          conv_lhs => rw [show b = 1+(b-1) by ring]
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
      rw [div_inv_eq_mul]
      ring

lemma beta452 {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    IntegrableOn (bw452 b d) (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, bw452 b d u) = Gamma b * Gamma d / Gamma (b+d) := by
  let f : ℝ → ℂ := fun u => (u : ℂ)^((b : ℂ)-1) * (1-(u : ℂ))^((d : ℂ)-1)
  have hi : IntervalIntegrable f volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hb) (by simpa using hd)
  have hi' : IntegrableOn f (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi
  have he : (Complex.reCLM ∘ f) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] bw452 b d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 := hu.1
    have hu1 := hu.2
    have h : 0 ≤ 1-u := by linarith
    simp only [Function.comp_apply, Complex.reCLM_apply, f, bw452]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hu0.le, ← Complex.ofReal_cpow h,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨(Complex.reCLM.integrable_comp hi').congr he, ?_⟩
  rw [← integral_congr_ae he]
  change (∫ u in Ioo (0 : ℝ) 1, Complex.reCLM (f u)) = _
  rw [Complex.reCLM.integral_comp_comm hi']
  have h := Complex.betaIntegral_eq_Gamma_mul_div (b : ℂ) (d : ℂ)
    (by simpa using hb) (by simpa using hd)
  unfold Complex.betaIntegral at h
  change (∫ u in (0 : ℝ)..1, f u) = _ at h
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h
  rw [h, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]

lemma beta452_moment {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (n : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, bw452 b d u * u^n) =
      Gamma (b+n) * Gamma d / Gamma (b+n+d) := by
  rw [← (beta452 (b := b+n) (d := d) (by positivity) hd).2]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [bw452]
  rw [← Real.rpow_natCast, mul_right_comm, ← Real.rpow_add hu.1]
  congr 2
  ring

lemma square452_image : (fun u : ℝ => u^2) '' Ioo 0 1 = Ioo 0 1 := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨pow_pos hu.1 _, pow_lt_one₀ hu.1.le hu.2 (by decide)⟩
  · intro hv
    refine ⟨√v, ⟨Real.sqrt_pos.2 hv.1, ?_⟩, Real.sq_sqrt hv.1.le⟩
    simpa using (Real.sqrt_lt_sqrt hv.1.le hv.2)

lemma qw452_point (b d : ℝ) (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |2*u| * bw452 ((b+n)/2) d (u^2) = 2 * (qw452 b d u * u^n) := by
  have hu0 := hu.1
  rw [abs_of_nonneg (by positivity), bw452, qw452,
    show (u^2)^((b+(n : ℝ))/2-1) = u^(2*((b+↑n)/2-1)) by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
      norm_num]
  have he : u * u^(2*((b+↑n)/2-1)) = u^(b-1) * u^n := by
    nth_rw 1 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]
    rw [← Real.rpow_natCast u n, ← Real.rpow_add hu0]
    congr 1
    ring
  linear_combination (2*(1-u^2)^(d-1)) * he

lemma qw452_moment {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (n : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, qw452 b d u * u^n) =
      Gamma ((b+n)/2) * Gamma d / Gamma ((b+n)/2+d) / 2 := by
  have hder (u : ℝ) (_ : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun v : ℝ => v^2) (2*u) (Ioo 0 1) u := by
    convert ((hasDerivAt_id u).pow 2).hasDerivWithinAt using 1 <;> first | rfl | norm_num [id]
  have hi : InjOn (fun u : ℝ => u^2) (Ioo 0 1) := by
    intro u hu v hv he
    have h : (u-v)*(u+v) = 0 := by dsimp at he; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by have := hu.1; have := hv.1; positivity))
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hi
    (bw452 ((b+n)/2) d)
  rw [square452_image, (beta452 (by positivity : 0 < (b+(n : ℝ))/2) hd).2] at h
  have hh : (∫ u in Ioo (0 : ℝ) 1, |2*u| • bw452 ((b+n)/2) d (u^2)) =
      2 * (∫ u in Ioo (0 : ℝ) 1, qw452 b d u * u^n) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => qw452_point b d n hu)
  rw [hh] at h
  linarith

lemma qw452_integrable {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    IntegrableOn (qw452 b d) (Ioo 0 1) := by
  have hder (u : ℝ) (_ : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun v : ℝ => v^2) (2*u) (Ioo 0 1) u := by
    convert ((hasDerivAt_id u).pow 2).hasDerivWithinAt using 1 <;> first | rfl | norm_num [id]
  have hi : InjOn (fun u : ℝ => u^2) (Ioo 0 1) := by
    intro u hu v hv he
    have h : (u-v)*(u+v) = 0 := by dsimp at he; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by have := hu.1; have := hv.1; positivity))
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hi
    (bw452 (b/2) d)
  rw [square452_image] at h
  have hh := h.mp (beta452 (by positivity : 0 < b/2) hd).1
  have he : (fun u => |2*u| • bw452 (b/2) d (u^2)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun u => 2 * qw452 b d u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simpa using qw452_point b d 0 hu
  have h' := (hh.congr he).const_mul (1/2 : ℝ)
  change Integrable (fun u => qw452 b d u) (volume.restrict (Ioo 0 1))
  simpa only [← mul_assoc, show (1/2 : ℝ)*2 = 1 by norm_num, one_mul] using h'

-- Integrate the binomial series and use Gamma duplication on the square moments.
lemma positive452 {a b d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (had : a = b+2*d-1) (hx : |x| < 1) :
    (∑' n, L452 a b (b+d) n * ((x+1)/2)^n) = ∑' n, R452 a b n * x^n := by
  let z := (x+1)/2
  have hz : |z| < 1 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hx
    dsimp [z]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hbw : ∀ u ∈ Ioo (0 : ℝ) 1, |u| ≤ 1 := by
    intro u hu
    rw [abs_of_pos hu.1]
    exact hu.2.le
  have hL := bin452_integral a ha hz (beta452 hb hd).1
    (by intro u hu; have := hu.1; have := hu.2; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
    measurable_id hbw
  have hR := bin452_integral a ha hx (qw452_integrable hb hd)
    (by intro u hu; have := hu.1; have := hu.2; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)]) _))
    measurable_id hbw
  simp only [id_eq] at hL hR
  let K := (Gamma b * Gamma d)⁻¹
  have hL' := hL.mul_left K
  have hR' := hR.mul_left (K*(2 : ℝ)^b)
  dsimp only [z] at hL'
  rw [change452 a b d x had hx, ← mul_assoc] at hL'
  have eL : HasSum (fun n => L452 a b (b+d) n * z^n) _ := hL'.congr_fun (by
    intro n
    symm
    change K * (pp452 a n / ↑n.factorial * z^n *
      (∫ u in Ioo (0 : ℝ) 1, bw452 b d u * u^n)) = _
    rw [beta452_moment hb hd, gamma452_add_nat hb n]
    have h : b + ↑n + d = b + d + ↑n := by ring
    rw [h]
    dsimp [K, L452, g452]
    field_simp [(Real.Gamma_pos_of_pos hb).ne', (Real.Gamma_pos_of_pos hd).ne']
    <;> ring)
  have eR : HasSum (fun n => R452 a b n * x^n) _ := hR'.congr_fun (by
    intro n
    symm
    change (K*(2 : ℝ)^b) * (pp452 a n / ↑n.factorial * x^n *
      (∫ u in Ioo (0 : ℝ) 1, qw452 b d u * u^n)) = _
    rw [qw452_moment hb hd]
    have hh := Real.Gamma_mul_Gamma_add_half ((b+(n : ℝ))/2)
    rw [show (b+↑n)/2+1/2 = (b+↑n+1)/2 by ring,
      show 2*((b+↑n)/2) = b+↑n by ring, gamma452_add_nat hb n] at hh
    have hg : Gamma ((b+↑n)/2) =
        Gamma b * pp452 b n * (2 : ℝ)^(1-(b+↑n)) * √π / Gamma ((b+↑n+1)/2) :=
      (eq_div_iff (Real.Gamma_pos_of_pos (by positivity)).ne').2 hh
    rw [hg, show (b+↑n)/2+d = (a+↑n+1)/2 by linarith]
    have hp : (2 : ℝ)^b * (2 : ℝ)^(1-(b+↑n)) * (2 : ℝ)^n = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b+(1-(b+↑n))+↑n = (1 : ℝ) by ring, Real.rpow_one]
    have hpow : (2 : ℝ)^b * (2 : ℝ)^(1-(b+↑n)) / 2 = ((2 : ℝ)^n)⁻¹ := by
      have hh : ((2 : ℝ)^n) ≠ 0 := by positivity
      apply mul_right_cancel₀ hh
      rw [inv_mul_cancel₀ hh]
      calc
        _ = ((2 : ℝ)^b * (2 : ℝ)^(1-(b+↑n)) * (2 : ℝ)^n) / 2 := by ring
        _ = 1 := by rw [hp]; norm_num
    have hK : K * (Gamma b * Gamma d) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero (Real.Gamma_pos_of_pos hb).ne' (Real.Gamma_pos_of_pos hd).ne')
    unfold R452
    rw [show ∀ u v : ℝ, u / (2^n * v) = (u / v) * ((2:ℝ)^n)⁻¹ by
      intro u v
      by_cases hv : v = 0
      · simp [hv]
      have hp : ((2 : ℝ)^n) ≠ 0 := by positivity
      field_simp [hv, hp], ← hpow]
    simp only [g452, div_eq_mul_inv] at *
    linear_combination
      ((2 : ℝ)^b * pp452 a n * (↑n.factorial : ℝ)⁻¹ * x^n * pp452 b n *
        (2 : ℝ)^(1-(b+↑n)) * √π * (Gamma ((b+↑n+1)*(2 : ℝ)⁻¹))⁻¹ *
        (Gamma ((a+↑n+1)*(2 : ℝ)⁻¹))⁻¹ * (2 : ℝ)⁻¹) * hK)
  exact eL.tsum_eq.trans eR.tsum_eq.symm

noncomputable def sh452 (u : ℕ → ℝ) (k n : ℕ) :=
  if k ≤ n then u (n-k) else 0

lemma sh452_hasSum {u : ℕ → ℝ} {x s : ℝ} (h : HasSum (fun n => u n * x^n) s) (k : ℕ) :
    HasSum (fun n => sh452 u k n * x^n) (s*x^k) := by
  have he : (fun n : ℕ => sh452 u k (n+k) * x^(n+k)) =
      fun n : ℕ => u n * x^n * x^k := by
    funext n
    simp [sh452, pow_add, mul_assoc]
  have hz : (∑ n ∈ Finset.range k, sh452 u k n * x^n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [sh452, Nat.not_le.mpr (Finset.mem_range.mp hn)]
  have hs : HasSum (fun n : ℕ => sh452 u k (n+k) * x^(n+k)) (s*x^k) := by
    rw [he]
    exact h.mul_right _
  have H := (hasSum_nat_add_iff (f := fun n => sh452 u k n * x^n) (g := s*x^k) k).mp hs
  rw [hz, add_zero] at H
  exact H

lemma pp452_shift_mul (a : ℝ) (n : ℕ) :
    a * pp452 (a+1) n = (a+n) * pp452 a n := by
  rw [← pp452_first, pp452_succ, mul_comm]

lemma L452_scaled (a b c : ℝ) (n : ℕ) :
    (a+1)*(b+1)*L452 (a+2) (b+2) (c+2) n =
      pp452 (a+1) (n+1) * pp452 (b+1) (n+1) * g452 (c+2+n) / (n.factorial : ℝ) := by
  simp only [L452]
  rw [pp452_first (a+1), pp452_first (b+1)]
  simp only [show ∀ x : ℝ, x+1+1=x+2 by intro x; ring]
  ring

-- Coefficient recurrences express each series in terms of two upward shifts.
lemma L452_recCoeff (a b c : ℝ) (n : ℕ) :
    L452 a b c n =
      c * L452 (a+1) (b+1) (c+1) n -
      (a+b+1) * sh452 (L452 (a+1) (b+1) (c+1)) 1 n +
      ((a+1)*(b+1)) * sh452 (L452 (a+2) (b+2) (c+2)) 1 n -
      ((a+1)*(b+1)) * sh452 (L452 (a+2) (b+2) (c+2)) 2 n := by
  rcases n with _ | _ | n
  · have hg : g452 c = c * g452 (c+1) := ig452_succ c
    norm_num [L452, sh452, pp452_zero, hg]
  · have hg : g452 (c+1) = (c+1) * g452 (c+1+1) := ig452_succ (c+1)
    have h : c+1+1 = c+2 := by ring
    simp only [sh452]
    norm_num [L452, pp452, ascPochhammer_zero, ascPochhammer_one] at *
    rw [hg, h]
    ring
  · have hpre : n+1+1-1 = n+1 := by omega
    have hpre2 : n+1+1-2 = n := by omega
    simp only [sh452, show 1 ≤ n+1+1 by omega, show 2 ≤ n+1+1 by omega, if_true, hpre, hpre2]
    rw [L452_scaled, L452_scaled, L452, L452, L452]
    rw [pp452_first a (n+1), pp452_first b (n+1)]
    rw [pp452_succ (a+1) (n+1), pp452_succ (b+1) (n+1)]
    simp only [Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul]
    have h1 : c+1+(↑n+1) = c+(↑n+1+1) := by ring
    have h2 : c+2+↑n = c+(↑n+1+1) := by ring
    have h3 : c+2+(↑n+1) = c+1+(↑n+1+1) := by ring
    rw [h1, h2, h3]
    rw [show g452 (c+(↑n+1+1)) = (c+(↑n+1+1))*g452 (c+1+(↑n+1+1)) by
      convert ig452_succ (c+(↑n+1+1)) using 2 <;> ring]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n+1 : ℝ) ≠ 0 := by positivity
    have hn2 : (n+1+1 : ℝ) ≠ 0 := by positivity
    field_simp [hn, hn1, hn2]
    <;> ring

lemma R452_scaled (a b : ℝ) (n : ℕ) :
    ((a+1)*(b+1)/4) * R452 (a+2) (b+2) n =
      pp452 (a+1) n * pp452 (b+1) n * g452 ((a+n+1)/2) * g452 ((b+n+1)/2) * √π /
        ((2 : ℝ)^n * (n.factorial : ℝ)) := by
  have hg (u : ℝ) : g452 ((u+↑n+1)/2) =
      ((u+↑n+1)/2) * g452 ((u+2+↑n+1)/2) := by
    convert ig452_succ ((u+↑n+1)/2) using 2 <;> ring
  rw [hg a, hg b, R452]
  have h (u : ℝ) : (u+1)*pp452 (u+2) n = (u+↑n+1)*pp452 (u+1) n := by
    convert pp452_shift_mul (u+1) n using 2 <;> ring
  linear_combination
    (g452 ((a+2+↑n+1)/2) * g452 ((b+2+↑n+1)/2) * √π /
      (4 * ((2 : ℝ)^n * (n.factorial : ℝ)))) *
    ((b+1)*pp452 (b+2) n * h a + (a+↑n+1)*pp452 (a+1) n * h b)

lemma R452_recCoeff (a b : ℝ) (n : ℕ) :
    R452 a b n =
      ((a+1)*(b+1)/4) * R452 (a+2) (b+2) n -
      ((a+b+1)/2) * sh452 (R452 (a+1) (b+1)) 1 n -
      ((a+1)*(b+1)/4) * sh452 (R452 (a+2) (b+2)) 2 n := by
  rcases n with _ | _ | n
  · rw [R452_scaled]
    norm_num [R452, sh452, pp452_zero]
  · norm_num [sh452]
    rw [R452_scaled]
    simp only [R452, pp452_zero, pp452_first _ 0, Nat.cast_zero, Nat.cast_one, pow_zero,
      pow_one, Nat.factorial_zero, Nat.factorial_one, mul_one, div_one, add_zero]
    ring
  · have hpre : n+1+1-1 = n+1 := by omega
    have hpre2 : n+1+1-2 = n := by omega
    simp only [sh452, show 1 ≤ n+1+1 by omega, show 2 ≤ n+1+1 by omega, if_true, hpre, hpre2]
    rw [R452_scaled, R452_scaled, R452, R452]
    rw [pp452_first a (n+1), pp452_first b (n+1)]
    rw [pp452_succ (a+1) (n+1), pp452_succ (b+1) (n+1)]
    rw [pp452_succ (a+1) n, pp452_succ (b+1) n]
    simp only [Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul, pow_succ]
    have he (u : ℝ) : (u+1+(↑n+1)+1)/2 = (u+(↑n+1+1)+1)/2 := by ring
    have hf (u : ℝ) : (u+↑n+1)/2+1 = (u+(↑n+1+1)+1)/2 := by ring
    rw [he a, he b, show g452 ((a+↑n+1)/2) = _ from (ig452_succ ((a+↑n+1)/2)).trans (by rw [hf a]),
      show g452 ((b+↑n+1)/2) = _ from (ig452_succ ((b+↑n+1)/2)).trans (by rw [hf b])]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n+1 : ℝ) ≠ 0 := by positivity
    have hn2 : (n+1+1 : ℝ) ≠ 0 := by positivity
    field_simp [hn, hn1, hn2]
    <;> ring

noncomputable abbrev lsum452 (a b c z : ℝ) := ∑' n, L452 a b c n * z^n
noncomputable abbrev rsum452 (a b x : ℝ) := ∑' n, R452 a b n * x^n

lemma L452_rec {a b c z : ℝ} (hz : |z| < 1)
    (hc : ∀ n : ℕ, c+1 ≠ -(n : ℝ)) (hc' : ∀ n : ℕ, c+2 ≠ -(n : ℝ)) :
    lsum452 a b c z =
      (c-(a+b+1)*z)*lsum452 (a+1) (b+1) (c+1) z +
      ((a+1)*(b+1))*(z-z^2)*lsum452 (a+2) (b+2) (c+2) z := by
  have h := (L452_summable (a := a+1) (b := b+1) hc hz).hasSum
  have h' := (L452_summable (a := a+2) (b := b+2) hc' hz).hasSum
  have H := (((h.mul_left c).sub ((sh452_hasSum h 1).mul_left (a+b+1))).add
    ((sh452_hasSum h' 1).mul_left ((a+1)*(b+1)))).sub
    ((sh452_hasSum h' 2).mul_left ((a+1)*(b+1)))
  have hf : HasSum (fun n => L452 a b c n * z^n) _ := H.congr_fun (by
    intro n
    rw [L452_recCoeff a b c n]
    ring)
  change (∑' n, L452 a b c n * z^n) = _
  rw [hf.tsum_eq]
  ring

lemma R452_rec {a b x : ℝ} (hx : |x| < 1) :
    rsum452 a b x =
      (-(a+b+1)*x/2)*rsum452 (a+1) (b+1) x +
      ((a+1)*(b+1))*(1-x^2)/4*rsum452 (a+2) (b+2) x := by
  have h := (R452_hasSum (a := a+1) (b := b+1) hx).summable.hasSum
  have h' := (R452_hasSum (a := a+2) (b := b+2) hx).summable.hasSum
  have H := (((h'.mul_left ((a+1)*(b+1)/4)).sub
    ((sh452_hasSum h 1).mul_left ((a+b+1)/2))).sub
    ((sh452_hasSum h' 2).mul_left ((a+1)*(b+1)/4)))
  have hf : HasSum (fun n => R452 a b n * x^n) _ := H.congr_fun (by
    intro n
    rw [R452_recCoeff a b n]
    ring)
  change (∑' n, R452 a b n * x^n) = _
  rw [hf.tsum_eq]
  ring

-- Move both upper parameters into the positive range and apply the recurrences.
lemma all452 (N : ℕ) {a b x : ℝ} (hab : b ≤ a) (hN : 0 < b+N)
    (hc : ∀ k : ℕ, (a+b+1)/2 ≠ -(k : ℝ)) (hx : |x| < 1) :
    lsum452 a b ((a+b+1)/2) ((x+1)/2) = rsum452 a b x := by
  induction N generalizing a b with
  | zero =>
    have hb : 0 < b := by simpa using hN
    let d := (a-b+1)/2
    have e : b+d = (a+b+1)/2 := by dsimp [d]; ring
    rw [← e]
    exact positive452 (by linarith) hb (by dsimp [d]; linarith) (by dsimp [d]; ring) hx
  | succ N ih =>
    let c := (a+b+1)/2
    let z := (x+1)/2
    have hz : |z| < 1 := by
      obtain ⟨hl, hr⟩ := abs_lt.mp hx
      dsimp [z]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hcs (t k : ℕ) : c+t ≠ -(k : ℝ) := by
      intro h
      apply hc (k+t)
      push_cast
      change c = _
      linarith
    have e1 : (a+1+(b+1)+1)/2 = c+1 := by dsimp [c]; ring
    have e2 : (a+2+(b+2)+1)/2 = c+2 := by dsimp [c]; ring
    have hc1 : ∀ k : ℕ, c+1 ≠ -(k : ℝ) := by simpa using hcs 1
    have hc2 : ∀ k : ℕ, c+2 ≠ -(k : ℝ) := by simpa using hcs 2
    have b1 := ih (a := a+1) (b := b+1) (by linarith)
      (by push_cast at hN; linarith) (by rw [e1]; exact hc1)
    have b2 := ih (a := a+2) (b := b+2) (by linarith)
      (by push_cast at hN; linarith) (by rw [e2]; exact hc2)
    rw [e1] at b1
    rw [e2] at b2
    change lsum452 a b c z = rsum452 a b x
    rw [L452_rec hz hc1 hc2, R452_rec hx]
    rw [b1, b2]
    have h1 : c-(a+b+1)*z = -(a+b+1)*x/2 := by dsimp [c,z]; ring
    have h2 : (a+1)*(b+1)*(z-z^2) = (a+1)*(b+1)*(1-x^2)/4 := by dsimp [z]; ring
    rw [h1,h2]

lemma normalized452 {a b x : ℝ} (hc : ∀ k : ℕ, (a+b+1)/2 ≠ -(k : ℝ)) (hx : |x| < 1) :
    lsum452 a b ((a+b+1)/2) ((x+1)/2) = rsum452 a b x := by
  by_cases hab : b ≤ a
  · obtain ⟨N, hN⟩ := exists_nat_gt (-b)
    exact all452 N hab (by linarith) hc hx
  · obtain ⟨N, hN⟩ := exists_nat_gt (-a)
    have e : (b+a+1)/2 = (a+b+1)/2 := by ring
    have h := all452 N (a := b) (b := a) (le_of_not_ge hab) (by linarith) (by rwa [e]) hx
    rw [e] at h
    calc
      _ = lsum452 b a ((a+b+1)/2) ((x+1)/2) := by
        apply tsum_congr
        intro n
        simp only [L452]
        ring
      _ = rsum452 b a x := h
      _ = _ := by
        apply tsum_congr
        intro n
        simp only [R452]
        ring

lemma g452_mul (p q : ℝ) : g452 p * g452 q = (Gamma p * Gamma q)⁻¹ := by
  by_cases h : Gamma p = 0
  · simp [g452, h]
  by_cases h' : Gamma q = 0
  · simp [g452, h']
  dsimp [g452]
  field_simp

end OMA.Mo452637

open Real OMA.Mo452637 in
theorem OMA.solution : type_of% @OMA.S_mo_452637.main := by
  intro a b x hc hl hr
  have hx : |x| < 1 := abs_lt.mpr ⟨hl, hr⟩
  have h := normalized452 hc hx
  let c := (a+b+1)/2
  change lsum452 a b c ((x+1)/2) = rsum452 a b x at h
  have hL : lsum452 a b c ((x+1)/2) = g452 c * ₂F₁ a b c ((x+1)/2) := L452_eval hc _
  have hR := (R452_hasSum (a := a) (b := b) hx).tsum_eq
  change rsum452 a b x = _ at hR
  rw [hL, hR, R452_zero, R452_one] at h
  have hg : Gamma c ≠ 0 := Real.Gamma_ne_zero hc
  have he := congrArg (fun y : ℝ => Gamma c * y) h
  change Gamma c * ((Gamma c)⁻¹ * ₂F₁ a b c ((x+1)/2)) = _ at he
  rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul] at he
  change ₂F₁ a b c ((x+1)/2) = _
  rw [he]
  dsimp only [c]
  simp only [div_eq_mul_inv, ← g452_mul]
  ring
