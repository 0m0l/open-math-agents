import OMAStatements.S_mo_291587
import Mathlib

namespace OMA_mo_291587

open scoped BigOperators Topology
open Set Filter Complex Real OMA.S_mo_291587

/-!
### Section 1: Power series infrastructure and Euler transformation on (-1, 1)
-/

lemma ascPochhammer_eval_zero {R : Type*} [Semiring R] (a : R) :
    (ascPochhammer R 0).eval a = 1 := by
  simp

lemma ascPochhammer_eval_succ {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    (ascPochhammer R (n + 1)).eval a = (ascPochhammer R n).eval a * (a + n) := by
  rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast]

lemma ascPochhammer_eval_one_nat (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 : ℂ) = (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ, ih, Nat.factorial_succ]
    push_cast
    ring

lemma ascPochhammer_eval_two_nat (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ, ih, show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.factorial_succ (n + 1)]
    push_cast
    ring

lemma ascPochhammer_eval_conj (a : ℂ) (n : ℕ) :
    starRingEnd ℂ ((ascPochhammer ℂ n).eval a) = (ascPochhammer ℂ n).eval (starRingEnd ℂ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ, map_mul, ih, map_add, map_natCast, ascPochhammer_eval_succ]

lemma ascPochhammer_eval_real (a : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ, ih, ascPochhammer_eval_succ]
    push_cast
    rfl

lemma ascPochhammer_eval_pos_nat (c : ℕ) (hc : 0 < c) (n : ℕ) :
    (ascPochhammer ℂ n).eval (c : ℂ) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ]
    refine mul_ne_zero ih ?_
    exact_mod_cast (show c + n ≠ 0 by omega)

lemma hyp_coeff_zero (a b c : ℂ) :
    ordinaryHypergeometricCoefficient a b c 0 = 1 := by
  simp [ordinaryHypergeometricCoefficient]

lemma hyp_coeff_succ (a b : ℂ) (c : ℕ) (hc : 0 < c) (n : ℕ) :
    ((n + 1 : ℂ) * ((c : ℂ) + n)) * ordinaryHypergeometricCoefficient a b (c : ℂ) (n + 1) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b (c : ℂ) n := by
  unfold ordinaryHypergeometricCoefficient
  rw [ascPochhammer_eval_succ a n, ascPochhammer_eval_succ b n,
    ascPochhammer_eval_succ (c : ℂ) n, Nat.factorial_succ]
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have h2 : ((c : ℂ) + n) ≠ 0 := by exact_mod_cast (show c + n ≠ 0 by omega)
  have h3 : (ascPochhammer ℂ n).eval (c : ℂ) ≠ 0 := ascPochhammer_eval_pos_nat c hc n
  have h4 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  push_cast
  field_simp [h1, h2, h3, h4]

lemma hyp_series_radius_ge_one (a b : ℂ) (c : ℕ) (hc : 0 < c) :
    (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℂ a b (c : ℂ)).radius := by
  by_cases ha : ∃ k : ℕ, (k : ℂ) = -a
  · rcases ha with ⟨k, hk⟩
    have ha' : a = -(k : ℂ) := by rw [hk, neg_neg]
    rw [ha', ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  · by_cases hb : ∃ k : ℕ, (k : ℂ) = -b
    · rcases hb with ⟨k, hk⟩
      have hb' : b = -(k : ℂ) := by rw [hk, neg_neg]
      rw [hb', ordinaryHypergeometric_radius_top_of_neg_nat₂]
      exact le_top
    · have hc' : ∀ k : ℕ, (k : ℂ) ≠ -(c : ℂ) := by
        intro k hk
        have h0 : ((k + c : ℕ) : ℂ) = 0 := by
          push_cast
          linear_combination hk
        have : k + c = 0 := by exact_mod_cast h0
        omega
      have hrad := ordinaryHypergeometricSeries_radius_eq_one ℂ a b (c : ℂ)
        (fun k => ⟨fun hk => ha ⟨k, hk⟩, fun hk => hb ⟨k, hk⟩, hc' k⟩)
      rw [hrad]

lemma hyp_eq_tsum (a b c z : ℂ) :
    ₂F₁ a b c z = ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * z ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n => ?_
  simp [smul_eq_mul]

lemma hyp_conj (a b c : ℂ) (z : ℝ) :
    starRingEnd ℂ (₂F₁ a b c (z : ℂ)) =
      ₂F₁ (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (z : ℂ) := by
  rw [hyp_eq_tsum, hyp_eq_tsum, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_conj]

lemma hyp_summable_norm_mul_pow (a b : ℂ) (c : ℕ) (hc : 0 < c) :
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => ‖ordinaryHypergeometricCoefficient a b (c : ℂ) n‖ * r ^ n) := by
  intro r hr0 hr1
  have hrad := hyp_series_radius_ge_one a b c hc
  have hlt : (r : ℂ) ∈ Metric.eball 0 (ordinaryHypergeometricSeries ℂ a b (c : ℂ)).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    calc ENNReal.ofReal r < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr1
      _ = 1 := by simp
      _ ≤ _ := hrad
  have hs := (ordinaryHypergeometricSeries ℂ a b (c : ℂ)).summable_norm_apply hlt
  refine hs.congr fun n => ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hr0]

/-!
#### Term-by-term differentiation and uniqueness for power series on (-1, 1)
-/

def IsUnitDiskSeries (u : ℕ → ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => ‖u n‖ * r ^ n)

lemma isUnitDiskSeries_summable {u : ℕ → ℂ} (hu : IsUnitDiskSeries u) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ => u n * (z : ℂ) ^ n) := by
  refine Summable.of_norm ?_
  have hs := hu |z| (abs_nonneg z) hz
  refine hs.congr fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

lemma isUnitDiskSeries_shift {u : ℕ → ℂ} (hu : IsUnitDiskSeries u) :
    IsUnitDiskSeries (fun n => ((n + 1 : ℕ) : ℂ) * u (n + 1)) := by
  intro r hr0 hr1
  let R : ℝ := (r + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hratio : r / R < 1 := (div_lt_one hR0).2 hrR
  have hratio0 : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hbd : ∀ n : ℕ, ((n + 1 : ℝ) * (r / R) ^ n) ≤ (1 - r / R)⁻¹ ^ 2 := by
    intro n
    have hpos : 0 < 1 - r / R := sub_pos.2 hratio
    by_cases hr_zero : r = 0
    · subst hr_zero
      simp only [zero_div, sub_zero, inv_one, one_pow]
      cases n with
      | zero => simp
      | succ k => simp
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      let d : ℝ := (R - r) / r
      have hdpos : 0 < d := div_pos (by linarith) hrpos
      have h1d : 1 + d = R / r := by
        dsimp [d]
        field_simp [hrpos.ne']
        ring
      have hbern : 1 + (n : ℝ) * d ≤ (1 + d) ^ n := one_add_mul_le_pow (by linarith) n
      have hinv : (r / R) ^ n = ((1 + d) ^ n)⁻¹ := by
        rw [h1d, ← inv_pow, inv_div]
      rw [hinv]
      have hden_pos : 0 < 1 + (n : ℝ) * d := by positivity
      have hle1 : ((1 + d) ^ n)⁻¹ ≤ (1 + (n : ℝ) * d)⁻¹ := inv_anti₀ hden_pos hbern
      have hmul : (n + 1 : ℝ) * ((1 + d) ^ n)⁻¹ ≤ (n + 1 : ℝ) / (1 + (n : ℝ) * d) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hle1 (by positivity)
      have hstep : (n + 1 : ℝ) / (1 + (n : ℝ) * d) ≤ 1 + 1 / d := by
        rw [div_le_iff₀ hden_pos]
        have h1 : (n : ℝ) * d * (1 / d) = n := by field_simp [hdpos.ne']
        nlinarith [div_pos one_pos hdpos]
      have h1d_eq : 1 + 1 / d = (1 - r / R)⁻¹ := by
        dsimp [d]
        field_simp [hrpos.ne', hR0.ne', (show R - r ≠ 0 by linarith)]
        ring
      have hge1 : 1 ≤ (1 - r / R)⁻¹ := (one_le_inv₀ hpos).2 (by linarith)
      calc (n + 1 : ℝ) * ((1 + d) ^ n)⁻¹ ≤ (n + 1 : ℝ) / (1 + (n : ℝ) * d) := hmul
        _ ≤ 1 + 1 / d := hstep
        _ = (1 - r / R)⁻¹ := h1d_eq
        _ ≤ (1 - r / R)⁻¹ ^ 2 := by nlinarith
  have hsR : Summable (fun n : ℕ => ‖u (n + 1)‖ * R ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (hu R hR0.le hR1)
  have hC : Summable (fun n : ℕ => ((1 - r / R)⁻¹ ^ 2 / R) * (‖u (n + 1)‖ * R ^ (n + 1))) :=
    hsR.mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hC
  rw [norm_mul, Complex.norm_natCast]
  have hr_eq : r ^ n = (r / R) ^ n * R ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hR0.ne')]
  have h1 : ((n + 1 : ℕ) : ℝ) * (r / R) ^ n ≤ (1 - r / R)⁻¹ ^ 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using hbd n
  have h2 : 0 ≤ ‖u (n + 1)‖ * R ^ n := by positivity
  calc ((n + 1 : ℕ) : ℝ) * ‖u (n + 1)‖ * r ^ n
      = ((n + 1 : ℕ) : ℝ) * (r / R) ^ n * (‖u (n + 1)‖ * R ^ n) := by rw [hr_eq]; ring
    _ ≤ (1 - r / R)⁻¹ ^ 2 * (‖u (n + 1)‖ * R ^ n) := mul_le_mul_of_nonneg_right h1 h2
    _ = (1 - r / R)⁻¹ ^ 2 / R * (‖u (n + 1)‖ * R ^ (n + 1)) := by
        rw [pow_succ]; field_simp [hR0.ne']; ring

lemma real_power_series_hasDerivAt {u : ℕ → ℂ} (hu : IsUnitDiskSeries u)
    {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, u n * (x : ℂ) ^ n)
      (∑' n : ℕ, ((n + 1 : ℂ) * u (n + 1)) * (z : ℂ) ^ n) z := by
  let R : ℝ := (|z| + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [abs_nonneg z]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hzR : z ∈ Ioo (-R) R := by
    rw [mem_Ioo, ← abs_lt]
    dsimp [R]; linarith
  have hsu : Summable (fun n : ℕ => ‖((n : ℂ) * u n)‖ * R ^ (n - 1)) := by
    have hshift := isUnitDiskSeries_shift hu R hR0.le hR1
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun n => ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hderiv_raw := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (x : ℝ) => u n * (x : ℂ) ^ n)
    (g' := fun (n : ℕ) (x : ℝ) => u n * ((n : ℂ) * (x : ℂ) ^ (n - 1)))
    (u := fun n : ℕ => ‖((n : ℂ) * u n)‖ * R ^ (n - 1))
    (t := Ioo (-R) R) (y₀ := (0 : ℝ)) (y := z)
    hsu isOpen_Ioo isPreconnected_Ioo
    (fun (n : ℕ) (y : ℝ) _ => by
      have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ n) ((n : ℂ) * (y : ℂ) ^ (n - 1)) y := by
        simpa using (hasDerivAt_pow n (y : ℂ)).comp_ofReal
      exact hpow.const_mul (u n))
    (fun (n : ℕ) (y : ℝ) hy => by
      have hyR : |y| ≤ R := (abs_lt.2 hy).le
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        norm_mul (n : ℂ) (u n), mul_left_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyR _) (by positivity))
    ⟨by linarith, hR0⟩
    (by
      have := isUnitDiskSeries_summable hu (z := 0) (by simp)
      simpa using this)
    hzR
  have htsum_eq :
      (∑' n : ℕ, u n * ((n : ℂ) * (z : ℂ) ^ (n - 1))) =
        ∑' n : ℕ, ((n + 1 : ℂ) * u (n + 1)) * (z : ℂ) ^ n := by
    have hs : Summable (fun n : ℕ => u n * ((n : ℂ) * (z : ℂ) ^ (n - 1))) := by
      refine Summable.of_norm_bounded hsu fun n => ?_
      have hzRle : |z| ≤ R := (abs_lt.2 hzR).le
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        norm_mul (n : ℂ) (u n), mul_left_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hzRle _) (by positivity)
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun n => ?_
    simp [Nat.cast_add, Nat.cast_one]
    ring
  rwa [htsum_eq] at hderiv_raw

lemma real_power_series_eq_zero_iff {u : ℕ → ℂ} (hu : IsUnitDiskSeries u)
    (h0 : ∀ z : ℝ, |z| < 1 → ∑' n : ℕ, u n * (z : ℂ) ^ n = 0) :
    ∀ n : ℕ, u n = 0 := by
  intro n
  induction n generalizing u with
  | zero =>
    have hz := h0 0 (by simp)
    rw [tsum_eq_single 0 (fun b hb => by simp [hb])] at hz
    simpa using hz
  | succ n ih =>
    have hshift : IsUnitDiskSeries (fun k => ((k + 1 : ℕ) : ℂ) * u (k + 1)) :=
      isUnitDiskSeries_shift hu
    have h0' : ∀ z : ℝ, |z| < 1 →
        ∑' k : ℕ, (((k + 1 : ℕ) : ℂ) * u (k + 1)) * (z : ℂ) ^ k = 0 := by
      intro z hz
      have hd1 := real_power_series_hasDerivAt hu hz
      have h_eq : (fun x : ℝ => ∑' k : ℕ, u k * (x : ℂ) ^ k) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hz] with x hx
        exact h0 x hx
      have hd2 : HasDerivAt (fun x : ℝ => ∑' k : ℕ, u k * (x : ℂ) ^ k) 0 z :=
        (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq h_eq
      have heq := hd1.unique hd2
      simpa [Nat.cast_add, Nat.cast_one] using heq
    have hres := ih hshift h0'
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    exact (mul_eq_zero.1 hres).resolve_left hne

/-!
#### Binomial series for `(1 - z)^w = exp (w * log (1 - z))`
-/

noncomputable def binomCoeff (w : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval (-w) / (n.factorial : ℂ)

lemma binomCoeff_eq_hyp (w : ℂ) (n : ℕ) :
    binomCoeff w n = ordinaryHypergeometricCoefficient (-w) 1 ((1 : ℕ) : ℂ) n := by
  unfold binomCoeff ordinaryHypergeometricCoefficient
  simp only [Nat.cast_one]
  rw [ascPochhammer_eval_one_nat]
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp [hne]

lemma isUnitDiskSeries_binom (w : ℂ) : IsUnitDiskSeries (binomCoeff w) := by
  intro r hr0 hr1
  simpa only [binomCoeff_eq_hyp] using hyp_summable_norm_mul_pow (-w) 1 1 one_pos r hr0 hr1

lemma binomCoeff_succ (w : ℂ) (n : ℕ) :
    ((n + 1 : ℂ)) * binomCoeff w (n + 1) = (-w + n) * binomCoeff w n := by
  unfold binomCoeff
  rw [ascPochhammer_eval_succ, Nat.factorial_succ]
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  push_cast
  field_simp [h1, h2]

lemma hasDerivAt_exp_log_one_sub (w : ℂ) {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun x : ℝ => Complex.exp (w * (Real.log (1 - x) : ℂ)))
      ((-w / (1 - (z : ℂ))) * Complex.exp (w * (Real.log (1 - z) : ℂ))) z := by
  have hpos : 0 < 1 - z := sub_pos.2 hz
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - z)) z := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℝ)
    have h2 := h1.log hpos.ne'
    simpa [div_eq_mul_inv] using h2
  have hlogC : HasDerivAt (fun x : ℝ => (Real.log (1 - x) : ℂ)) ((-1 / (1 - z) : ℝ) : ℂ) z :=
    hlog.ofReal_comp
  have hmul : HasDerivAt (fun x : ℝ => w * (Real.log (1 - x) : ℂ))
      (w * ((-1 / (1 - z) : ℝ) : ℂ)) z := hlogC.const_mul w
  have hexp := hmul.cexp
  convert hexp using 1
  have hne : (1 - (z : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp [hne]

lemma binom_series_eq (w : ℂ) {z : ℝ} (hz : |z| < 1) :
    Complex.exp (w * (Real.log (1 - z) : ℂ)) = ∑' n : ℕ, binomCoeff w n * (z : ℂ) ^ n := by
  let S : ℝ → ℂ := fun x => ∑' n : ℕ, binomCoeff w n * (x : ℂ) ^ n
  let E : ℝ → ℂ := fun x => Complex.exp (-w * (Real.log (1 - x) : ℂ))
  have hS_ode : ∀ x : ℝ, |x| < 1 →
      (1 - (x : ℂ)) * (∑' n : ℕ, ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n) =
        (-w) * S x := by
    intro x hx
    have hs1 : Summable (fun n : ℕ => ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n) := by
      have := isUnitDiskSeries_summable (isUnitDiskSeries_shift (isUnitDiskSeries_binom w)) hx
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hs0 : Summable (fun n : ℕ => binomCoeff w n * (x : ℂ) ^ n) :=
      isUnitDiskSeries_summable (isUnitDiskSeries_binom w) hx
    have hts1 : ∑' n : ℕ, ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n =
        ∑' n : ℕ, ((-w + n) * binomCoeff w n) * (x : ℂ) ^ n := by
      refine tsum_congr fun n => ?_
      rw [binomCoeff_succ]
    have hsplit : ∑' n : ℕ, ((-w + n) * binomCoeff w n) * (x : ℂ) ^ n =
        (-w) * S x + (x : ℂ) * ∑' n : ℕ, ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n := by
      have hterm1 : Summable (fun n : ℕ => (-w) * (binomCoeff w n * (x : ℂ) ^ n)) := hs0.mul_left _
      have hterm2 : Summable (fun n : ℕ => ((n : ℂ) * binomCoeff w n) * (x : ℂ) ^ n) := by
        rw [← summable_nat_add_iff 1]
        have := hs1.mul_left (x : ℂ)
        refine this.congr fun n => ?_
        simp [Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      have hsum : (∑' n : ℕ, ((-w + n) * binomCoeff w n) * (x : ℂ) ^ n) =
          (∑' n : ℕ, (-w) * (binomCoeff w n * (x : ℂ) ^ n)) +
          (∑' n : ℕ, ((n : ℂ) * binomCoeff w n) * (x : ℂ) ^ n) := by
        rw [← hterm1.tsum_add hterm2]
        refine tsum_congr fun n => ?_
        ring
      rw [hsum, tsum_mul_left, hterm2.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left (a := (x : ℂ))]
      congr 1
      refine tsum_congr fun n => ?_
      simp [Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    linear_combination hts1 + hsplit
  have hderiv_zero : ∀ x ∈ Ioo (-1 : ℝ) 1, deriv (fun t => E t * S t) x = 0 := by
    intro x hx
    have hxabs : |x| < 1 := abs_lt.2 hx
    have hE : HasDerivAt E ((-(-w) / (1 - (x : ℂ))) * E x) x :=
      hasDerivAt_exp_log_one_sub (-w) hx.2
    have hS : HasDerivAt S (∑' n : ℕ, ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n) x :=
      real_power_series_hasDerivAt (isUnitDiskSeries_binom w) hxabs
    have hmul : HasDerivAt (fun t => E t * S t)
        (((-(-w) / (1 - (x : ℂ))) * E x) * S x +
          E x * ∑' n : ℕ, ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n) x :=
      hE.mul hS
    rw [hmul.deriv]
    have hode := hS_ode x hxabs
    have hne : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.2 hx.2).ne'
    have h1 : E x * ((1 - (x : ℂ)) * ∑' n : ℕ, ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n) =
        E x * ((-w) * S x) := by rw [hode]
    have h2 : (-(-w) / (1 - (x : ℂ)) * E x * S x +
        E x * ∑' n : ℕ, ((n + 1 : ℂ) * binomCoeff w (n + 1)) * (x : ℂ) ^ n) * (1 - (x : ℂ)) = 0 := by
      have : (-(-w) / (1 - (x : ℂ))) * (1 - (x : ℂ)) = w := by field_simp [hne]
      linear_combination h1 + congrArg (fun t => t * E x * S x) this
    exact (mul_eq_zero.1 h2).resolve_right hne
  have hconst : E z * S z = E 0 * S 0 := by
    have hdiff : DifferentiableOn ℝ (fun t => E t * S t) (Ioo (-1 : ℝ) 1) := fun x hx =>
      ((hasDerivAt_exp_log_one_sub (-w) hx.2).mul
        (real_power_series_hasDerivAt (isUnitDiskSeries_binom w) (abs_lt.2 hx))).differentiableAt.differentiableWithinAt
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv_zero
      (abs_lt.1 hz) ⟨by norm_num, by norm_num⟩
  have h0 : E 0 * S 0 = 1 := by
    have hS0 : S 0 = 1 := by
      dsimp [S]
      rw [tsum_eq_single 0 (fun b hb => by simp [hb])]
      simp [binomCoeff]
    simp [E, hS0]
  rw [h0] at hconst
  have hinv : Complex.exp (w * (Real.log (1 - z) : ℂ)) * E z = 1 := by
    dsimp [E]
    rw [← Complex.exp_add]
    have : w * (Real.log (1 - z) : ℂ) + -w * (Real.log (1 - z) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc Complex.exp (w * (Real.log (1 - z) : ℂ))
      = Complex.exp (w * (Real.log (1 - z) : ℂ)) * (E z * S z) := by rw [hconst, mul_one]
    _ = (Complex.exp (w * (Real.log (1 - z) : ℂ)) * E z) * S z := by ring
    _ = S z := by rw [hinv, one_mul]

/-!
#### Hypergeometric ODE and Euler transformation
-/

lemma tsum_five_comb {A B C D E R : ℕ → ℂ}
    (hA : Summable A) (hB : Summable B) (hC : Summable C) (hD : Summable D) (hE : Summable E)
    (heq : ∀ n, ((A n - B n) + (C n - D n)) - E n = R n) :
    ((∑' n, A n) - (∑' n, B n)) + ((∑' n, C n) - (∑' n, D n)) - (∑' n, E n) = ∑' n, R n := by
  have h1 := hA.tsum_sub hB
  have h2 := hC.tsum_sub hD
  have h3 := (hA.sub hB).tsum_add (hC.sub hD)
  have h4 := ((hA.sub hB).add (hC.sub hD)).tsum_sub hE
  rw [← h1, ← h2, ← h3, ← h4]
  exact tsum_congr heq

lemma tsum_x_mul_deriv2 {u : ℕ → ℂ} (hu : IsUnitDiskSeries u) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℂ) * (n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n) ∧
    (x : ℂ) * (∑' n : ℕ, ((n + 2 : ℂ) * (n + 1 : ℂ) * u (n + 2)) * (x : ℂ) ^ n) =
      ∑' n : ℕ, ((n : ℂ) * (n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n := by
  have hu2 := isUnitDiskSeries_shift (isUnitDiskSeries_shift hu)
  have hs2 : Summable (fun n : ℕ => ((n + 2 : ℂ) * (n + 1 : ℂ) * u (n + 2)) * (x : ℂ) ^ n) := by
    refine (isUnitDiskSeries_summable hu2 hx).congr fun n => ?_
    push_cast; ring
  have hsA : Summable (fun n : ℕ => ((n : ℂ) * (n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hs2.mul_left (x : ℂ)).congr fun n => ?_
    push_cast; rw [pow_succ]; ring
  refine ⟨hsA, ?_⟩
  rw [hsA.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [← tsum_mul_left (a := (x : ℂ))]
  refine tsum_congr fun n => ?_
  push_cast; rw [pow_succ]; ring

lemma tsum_x2_mul_deriv2 {u : ℕ → ℂ} (hu : IsUnitDiskSeries u) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℂ) * ((n : ℂ) - 1) * u n) * (x : ℂ) ^ n) ∧
    (x : ℂ) ^ 2 * (∑' n : ℕ, ((n + 2 : ℂ) * (n + 1 : ℂ) * u (n + 2)) * (x : ℂ) ^ n) =
      ∑' n : ℕ, ((n : ℂ) * ((n : ℂ) - 1) * u n) * (x : ℂ) ^ n := by
  have hu2 := isUnitDiskSeries_shift (isUnitDiskSeries_shift hu)
  have hs2 : Summable (fun n : ℕ => ((n + 2 : ℂ) * (n + 1 : ℂ) * u (n + 2)) * (x : ℂ) ^ n) := by
    refine (isUnitDiskSeries_summable hu2 hx).congr fun n => ?_
    push_cast; ring
  have hsB : Summable (fun n : ℕ => ((n : ℂ) * ((n : ℂ) - 1) * u n) * (x : ℂ) ^ n) := by
    rw [← summable_nat_add_iff 2]
    refine (hs2.mul_left ((x : ℂ) ^ 2)).congr fun n => ?_
    push_cast; rw [pow_add]; ring
  refine ⟨hsB, ?_⟩
  rw [hsB.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hsB1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) * u (n + 1)) * (x : ℂ) ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 hsB
  rw [hsB1.tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul]
  rw [← tsum_mul_left (a := (x : ℂ) ^ 2)]
  refine tsum_congr fun n => ?_
  push_cast; rw [pow_add]; ring

lemma tsum_x_mul_deriv1 {u : ℕ → ℂ} (hu : IsUnitDiskSeries u) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℂ) * u n) * (x : ℂ) ^ n) ∧
    (x : ℂ) * (∑' n : ℕ, ((n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n) =
      ∑' n : ℕ, ((n : ℂ) * u n) * (x : ℂ) ^ n := by
  have hu1 := isUnitDiskSeries_shift hu
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n) := by
    refine (isUnitDiskSeries_summable hu1 hx).congr fun n => ?_
    push_cast; ring
  have hsF1x : Summable (fun n : ℕ => ((n : ℂ) * u n) * (x : ℂ) ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left (x : ℂ)).congr fun n => ?_
    push_cast; rw [pow_succ]; ring
  refine ⟨hsF1x, ?_⟩
  rw [hsF1x.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [← tsum_mul_left (a := (x : ℂ))]
  refine tsum_congr fun n => ?_
  push_cast; rw [pow_succ]; ring

lemma power_series_ode_identity {u : ℕ → ℂ} (hu : IsUnitDiskSeries u)
    (α β γ : ℂ) {x : ℝ} (hx : |x| < 1) :
    (x : ℂ) * (1 - (x : ℂ)) * (∑' n : ℕ, ((n + 2 : ℂ) * (n + 1 : ℂ) * u (n + 2)) * (x : ℂ) ^ n) +
      (γ - (α + β + 1) * (x : ℂ)) * (∑' n : ℕ, ((n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n) -
      α * β * (∑' n : ℕ, u n * (x : ℂ) ^ n) =
      ∑' n : ℕ, (((n + 1 : ℂ) * (γ + n) * u (n + 1) - (α + n) * (β + n) * u n)) * (x : ℂ) ^ n := by
  have hs0 : Summable (fun n : ℕ => u n * (x : ℂ) ^ n) := isUnitDiskSeries_summable hu hx
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n) := by
    refine (isUnitDiskSeries_summable (isUnitDiskSeries_shift hu) hx).congr fun n => ?_
    push_cast; ring
  obtain ⟨hsA, hxF2⟩ := tsum_x_mul_deriv2 hu hx
  obtain ⟨hsB, hx2F2⟩ := tsum_x2_mul_deriv2 hu hx
  obtain ⟨hsF1x, hxF1⟩ := tsum_x_mul_deriv1 hu hx
  have hcomb := tsum_five_comb hsA hsB (hs1.mul_left γ) (hsF1x.mul_left (α + β + 1))
    (hs0.mul_left (α * β))
    (R := fun n => (((n + 1 : ℂ) * (γ + n) * u (n + 1) - (α + n) * (β + n) * u n)) * (x : ℂ) ^ n)
    (fun n => by ring)
  rw [← hcomb, tsum_mul_left (a := γ), tsum_mul_left (a := α + β + 1),
    tsum_mul_left (a := α * β), ← hxF2, ← hx2F2, ← hxF1]
  generalize (∑' n : ℕ, u n * (x : ℂ) ^ n) = s0
  generalize (∑' n : ℕ, ((n + 1 : ℂ) * u (n + 1)) * (x : ℂ) ^ n) = s1
  generalize (∑' n : ℕ, ((n + 2 : ℂ) * (n + 1 : ℂ) * u (n + 2)) * (x : ℂ) ^ n) = s2
  ring

lemma cauchy_prod_isUnitDiskSeries {g f : ℕ → ℂ} (hg : IsUnitDiskSeries g) (hf : IsUnitDiskSeries f) :
    IsUnitDiskSeries (fun n => ∑ k ∈ Finset.range (n + 1), g k * f (n - k)) := by
  intro r hr0 hr1
  let a : ℕ → ℝ := fun n => ‖g n‖ * r ^ n
  let b : ℕ → ℝ := fun n => ‖f n‖ * r ^ n
  have ha : Summable a := hg r hr0 hr1
  have hb : Summable b := hf r hr0 hr1
  have hprod : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity)
  have hs_anti : Summable (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) :=
    summable_sum_mul_range_of_summable_mul hprod
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs_anti
  calc ‖∑ k ∈ Finset.range (n + 1), g k * f (n - k)‖ * r ^ n
      ≤ (∑ k ∈ Finset.range (n + 1), ‖g k * f (n - k)‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr0 n)
    _ = ∑ k ∈ Finset.range (n + 1), ‖g k * f (n - k)‖ * r ^ n := Finset.sum_mul _ _ _
    _ = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        dsimp [a, b]
        rw [norm_mul, show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
        ring

lemma cauchy_prod_tsum_eq {g f : ℕ → ℂ} (hg : IsUnitDiskSeries g) (hf : IsUnitDiskSeries f)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, g n * (x : ℂ) ^ n) * (∑' n : ℕ, f n * (x : ℂ) ^ n) =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), g k * f (n - k)) * (x : ℂ) ^ n := by
  have hsg : Summable (fun n => ‖g n * (x : ℂ) ^ n‖) := by
    refine (hg |x| (abs_nonneg x) hx).congr fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hsf : Summable (fun n => ‖f n * (x : ℂ) ^ n‖) := by
    refine (hf |x| (abs_nonneg x) hx).congr fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsg hsf]
  refine tsum_congr fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => (g k * (x : ℂ) ^ k) * (f l * (x : ℂ) ^ l)) n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show (x : ℂ) ^ n = (x : ℂ) ^ k * (x : ℂ) ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
  ring

lemma ode_residual_isUnitDiskSeries {h : ℕ → ℂ} (hh : IsUnitDiskSeries h) (α β : ℂ) (c : ℕ) :
    IsUnitDiskSeries (fun n => (n + 1 : ℂ) * ((c : ℂ) + n) * h (n + 1) - (α + n) * (β + n) * h n) := by
  intro r hr0 hr1
  have h1 : Summable (fun n : ℕ => ‖((n + 1 : ℂ) * ((c : ℂ) + n) * h (n + 1))‖ * r ^ n) := by
    have hs1 := isUnitDiskSeries_shift hh
    have hs2 := isUnitDiskSeries_shift hs1
    have hA := hs1 r hr0 hr1
    have hB' : Summable (fun n : ℕ => (‖((n + 1 : ℕ) : ℂ) * h (n + 1)‖ * r ^ n) * (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      by_cases hr_z : r = 0
      · subst hr_z
        simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul]
        exact summable_zero
      · have hC := (hs2 r hr0 hr1).mul_left r
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hC
        have h1' : ‖((n + 1 + 1 : ℕ) : ℂ) * h (n + 1 + 1)‖ * r ^ (n + 1) * ((n + 1 : ℕ) : ℝ) =
            r * (‖((n + 1 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) * h (n + 2))‖ * r ^ n) := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_succ]
          ring
        rw [h1']
    have hsum := (hA.mul_left (c : ℝ)).add hB'
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum
    have hnorm : ‖(n + 1 : ℂ) * ((c : ℂ) + n) * h (n + 1)‖ =
        ((c : ℝ) + n) * ‖((n + 1 : ℕ) : ℂ) * h (n + 1)‖ := by
      have hcn : ‖((c : ℂ) + n)‖ = (c : ℝ) + n := by
        have : ((c : ℂ) + n) = (((c : ℝ) + n : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_mul, norm_mul, norm_mul, hcn, show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl]
      ring
    rw [hnorm]
    ring_nf
    exact le_rfl
  have h2 : Summable (fun n : ℕ => ‖(α + n) * (β + n) * h n‖ * r ^ n) := by
    let R : ℝ := (r + 1) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hhr := hh R hR0.le hR1
    have hpoly : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ((n + 1 : ℝ) ^ 2) * (r / R) ^ n ≤ M := by
      have h1s : IsUnitDiskSeries (fun _ : ℕ => (1 : ℂ)) := by
        intro t ht0 ht1
        simpa using summable_geometric_of_lt_one ht0 ht1
      have h2s := isUnitDiskSeries_shift (isUnitDiskSeries_shift h1s) (r / R)
        (div_nonneg hr0 hR0.le) ((div_lt_one hR0).2 (by dsimp [R]; linarith))
      refine ⟨∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) * 1)‖ * (r / R) ^ k,
        tsum_nonneg (fun _ => by positivity), fun n => ?_⟩
      have hle : ((n + 1 : ℝ) ^ 2) * (r / R) ^ n ≤
          ‖((n + 1 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) * 1)‖ * (r / R) ^ n := by
        rw [mul_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have : (n + 1 : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact mul_le_mul_of_nonneg_right this (pow_nonneg (div_nonneg hr0 hR0.le) n)
      exact le_trans hle (h2s.le_tsum n (fun _ _ => by positivity))
    obtain ⟨M, hM0, hM⟩ := hpoly
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (hhr.mul_left ((‖α‖ + 1) * (‖β‖ + 1) * M))
    have ha_le : ‖α + n‖ ≤ (‖α‖ + 1) * (n + 1 : ℝ) := by
      calc ‖α + n‖ ≤ ‖α‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ = ‖α‖ + n := by rw [Complex.norm_natCast]
        _ ≤ (‖α‖ + 1) * (n + 1 : ℝ) := by nlinarith [norm_nonneg α]
    have hb_le : ‖β + n‖ ≤ (‖β‖ + 1) * (n + 1 : ℝ) := by
      calc ‖β + n‖ ≤ ‖β‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ = ‖β‖ + n := by rw [Complex.norm_natCast]
        _ ≤ (‖β‖ + 1) * (n + 1 : ℝ) := by nlinarith [norm_nonneg β]
    have hr_eq : r ^ n = (r / R) ^ n * R ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hR0.ne')]
    rw [norm_mul, norm_mul, hr_eq]
    have hprod_le : ‖α + n‖ * ‖β + n‖ ≤ (‖α‖ + 1) * (‖β‖ + 1) * (n + 1 : ℝ) ^ 2 := by
      have := mul_le_mul ha_le hb_le (norm_nonneg _) (by positivity)
      linarith
    calc ‖α + n‖ * ‖β + n‖ * ‖h n‖ * ((r / R) ^ n * R ^ n)
        ≤ ((‖α‖ + 1) * (‖β‖ + 1) * (n + 1 : ℝ) ^ 2) * ‖h n‖ * ((r / R) ^ n * R ^ n) := by
          have hnn : 0 ≤ ‖h n‖ * ((r / R) ^ n * R ^ n) := by positivity
          have := mul_le_mul_of_nonneg_right hprod_le hnn
          linarith
      _ = (‖α‖ + 1) * (‖β‖ + 1) * ((n + 1 : ℝ) ^ 2 * (r / R) ^ n) * (‖h n‖ * R ^ n) := by ring
      _ ≤ (‖α‖ + 1) * (‖β‖ + 1) * M * (‖h n‖ * R ^ n) := by
          gcongr
          exact hM n
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.add h2)
  calc ‖(n + 1 : ℂ) * ((c : ℂ) + n) * h (n + 1) - (α + n) * (β + n) * h n‖ * r ^ n
      ≤ (‖(n + 1 : ℂ) * ((c : ℂ) + n) * h (n + 1)‖ + ‖(α + n) * (β + n) * h n‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hr0 n)
    _ = ‖(n + 1 : ℂ) * ((c : ℂ) + n) * h (n + 1)‖ * r ^ n +
        ‖(α + n) * (β + n) * h n‖ * r ^ n := add_mul _ _ _

lemma euler_transform (a b : ℂ) (c : ℕ) (hc : 0 < c) {z : ℝ} (hz : |z| < 1) :
    Complex.exp ((a + b - (c : ℂ)) * (Real.log (1 - z) : ℂ)) * ₂F₁ a b (c : ℂ) (z : ℂ) =
      ₂F₁ ((c : ℂ) - a) ((c : ℂ) - b) (c : ℂ) (z : ℂ) := by
  let w : ℂ := a + b - (c : ℂ)
  let α : ℂ := (c : ℂ) - a
  let β : ℂ := (c : ℂ) - b
  let f : ℕ → ℂ := ordinaryHypergeometricCoefficient a b (c : ℂ)
  let g : ℕ → ℂ := binomCoeff w
  let h : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), g k * f (n - k)
  have hf : IsUnitDiskSeries f := hyp_summable_norm_mul_pow a b c hc
  have hg : IsUnitDiskSeries g := isUnitDiskSeries_binom w
  have hh : IsUnitDiskSeries h := cauchy_prod_isUnitDiskSeries hg hf
  let E : ℝ → ℂ := fun x => Complex.exp (w * (Real.log (1 - x) : ℂ))
  let F : ℝ → ℂ := fun x => ∑' n : ℕ, f n * (x : ℂ) ^ n
  let H : ℝ → ℂ := fun x => ∑' n : ℕ, h n * (x : ℂ) ^ n
  have hH_eq : ∀ x : ℝ, |x| < 1 → E x * F x = H x := fun x hx => by
    dsimp [E, F, H]
    rw [binom_series_eq w hx]
    exact cauchy_prod_tsum_eq hg hf hx
  let F1 : ℝ → ℂ := fun x => ∑' n : ℕ, ((n + 1 : ℂ) * f (n + 1)) * (x : ℂ) ^ n
  let F2 : ℝ → ℂ := fun x => ∑' n : ℕ, ((n + 2 : ℂ) * (n + 1 : ℂ) * f (n + 2)) * (x : ℂ) ^ n
  let H1 : ℝ → ℂ := fun x => ∑' n : ℕ, ((n + 1 : ℂ) * h (n + 1)) * (x : ℂ) ^ n
  let H2 : ℝ → ℂ := fun x => ∑' n : ℕ, ((n + 2 : ℂ) * (n + 1 : ℂ) * h (n + 2)) * (x : ℂ) ^ n
  have hF_ode : ∀ x : ℝ, |x| < 1 →
      (x : ℂ) * (1 - (x : ℂ)) * F2 x + ((c : ℂ) - (a + b + 1) * (x : ℂ)) * F1 x - a * b * F x = 0 := by
    intro x hx
    rw [power_series_ode_identity hf a b (c : ℂ) hx]
    convert tsum_zero with n
    have hrec := hyp_coeff_succ a b c hc n
    change ((n + 1 : ℂ) * ((c : ℂ) + n) * f (n + 1) - (a + n) * (b + n) * f n) * (x : ℂ) ^ n = 0
    rw [hrec, sub_self, zero_mul]
  have hH_ode : ∀ x : ℝ, |x| < 1 →
      (x : ℂ) * (1 - (x : ℂ)) * H2 x + ((c : ℂ) - (α + β + 1) * (x : ℂ)) * H1 x - α * β * H x = 0 := by
    intro x hx
    have hx1 : x < 1 := (abs_lt.1 hx).2
    have hne : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.2 hx1).ne'
    have hopen : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
    have hdF : ∀ t : ℝ, |t| < 1 → HasDerivAt F (F1 t) t := fun t ht =>
      real_power_series_hasDerivAt hf ht
    have hdF1 : ∀ t : ℝ, |t| < 1 → HasDerivAt F1 (F2 t) t := by
      intro t ht
      have := real_power_series_hasDerivAt (isUnitDiskSeries_shift hf) ht
      convert this using 1
      · ext y; dsimp [F1]; refine tsum_congr fun n => ?_; simp only [Nat.cast_add, Nat.cast_one]
      · dsimp [F2]; refine tsum_congr fun n => ?_; simp only [Nat.cast_add, Nat.cast_one]; ring
    have hdH : ∀ t : ℝ, |t| < 1 → HasDerivAt H (H1 t) t := fun t ht =>
      real_power_series_hasDerivAt hh ht
    have hdH1 : ∀ t : ℝ, |t| < 1 → HasDerivAt H1 (H2 t) t := by
      intro t ht
      have := real_power_series_hasDerivAt (isUnitDiskSeries_shift hh) ht
      convert this using 1
      · ext y; dsimp [H1]; refine tsum_congr fun n => ?_; simp only [Nat.cast_add, Nat.cast_one]
      · dsimp [H2]; refine tsum_congr fun n => ?_; simp only [Nat.cast_add, Nat.cast_one]; ring
    have hH1_eq : ∀ t : ℝ, |t| < 1 →
        H1 t = (-w / (1 - (t : ℂ))) * E t * F t + E t * F1 t := by
      intro t ht
      have h1 := ((hasDerivAt_exp_log_one_sub w (abs_lt.1 ht).2).mul (hdF t ht))
      have h2 := (hdH t ht).congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds ht] with y hy
        exact hH_eq y hy)
      exact h2.unique h1
    have hinv_deriv : HasDerivAt (fun t : ℝ => (-w / (1 - (t : ℂ))))
        (-w / (1 - (x : ℂ)) ^ 2) x := by
      have hsub : HasDerivAt (fun t : ℝ => (1 - (t : ℂ))) (-1) x := by
        simpa using (hasDerivAt_id' x).ofReal_comp.const_sub (1 : ℂ)
      have hinv := hsub.inv hne
      have hcm : HasDerivAt (fun t : ℝ => -w * (1 - (t : ℂ))⁻¹) (-w * (-(-1) / (1 - (x : ℂ)) ^ 2)) x :=
        hinv.const_mul (-w)
      convert hcm using 1
      · ext t; rw [div_eq_mul_inv]
      · field_simp [hne]
    have hdH1_rhs : HasDerivAt
        (fun t : ℝ => (-w / (1 - (t : ℂ))) * E t * F t + E t * F1 t)
        (((-w / (1 - (x : ℂ)) ^ 2) * E x +
            (-w / (1 - (x : ℂ))) * ((-w / (1 - (x : ℂ))) * E x)) * F x +
          ((-w / (1 - (x : ℂ))) * E x) * F1 x +
          (((-w / (1 - (x : ℂ))) * E x) * F1 x + E x * F2 x)) x := by
      have hdE := hasDerivAt_exp_log_one_sub w hx1
      exact ((hinv_deriv.mul hdE).mul (hdF x hx)).add (hdE.mul (hdF1 x hx))
    have hH1_ev : H1 =ᶠ[𝓝 x] (fun t => (-w / (1 - (t : ℂ))) * E t * F t + E t * F1 t) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact hH1_eq t ht
    have hH2_val : H2 x =
        ((-w / (1 - (x : ℂ)) ^ 2) * E x +
            (-w / (1 - (x : ℂ))) * ((-w / (1 - (x : ℂ))) * E x)) * F x +
          ((-w / (1 - (x : ℂ))) * E x) * F1 x +
          (((-w / (1 - (x : ℂ))) * E x) * F1 x + E x * F2 x) :=
      (hdH1 x hx).unique (hdH1_rhs.congr_of_eventuallyEq hH1_ev)
    have hH0_val : H x = E x * F x := (hH_eq x hx).symm
    have hH1_val : H1 x = (-w / (1 - (x : ℂ))) * E x * F x + E x * F1 x := hH1_eq x hx
    rw [hH2_val, hH1_val, hH0_val]
    have hodeF := hF_ode x hx
    have hclear :
        (((x : ℂ) * (1 - (x : ℂ)) *
            (((-w / (1 - (x : ℂ)) ^ 2) * E x +
                (-w / (1 - (x : ℂ))) * ((-w / (1 - (x : ℂ))) * E x)) * F x +
              ((-w / (1 - (x : ℂ))) * E x) * F1 x +
              (((-w / (1 - (x : ℂ))) * E x) * F1 x + E x * F2 x)) +
          ((c : ℂ) - (α + β + 1) * (x : ℂ)) *
            ((-w / (1 - (x : ℂ))) * E x * F x + E x * F1 x) -
          α * β * (E x * F x)) * (1 - (x : ℂ))) =
        E x * (1 - (x : ℂ)) *
          ((x : ℂ) * (1 - (x : ℂ)) * F2 x + ((c : ℂ) - (a + b + 1) * (x : ℂ)) * F1 x -
            a * b * F x) := by
      dsimp only [w, α, β]
      field_simp [hne]
      ring
    rw [hodeF, mul_zero] at hclear
    exact (mul_eq_zero.1 hclear).resolve_right hne
  have hd_ser := ode_residual_isUnitDiskSeries hh α β c
  have hd_zero : ∀ x : ℝ, |x| < 1 →
      ∑' n : ℕ, ((n + 1 : ℂ) * ((c : ℂ) + n) * h (n + 1) - (α + n) * (β + n) * h n) * (x : ℂ) ^ n = 0 := by
    intro x hx
    rw [← power_series_ode_identity hh α β (c : ℂ) hx]
    exact hH_ode x hx
  have hrec := real_power_series_eq_zero_iff hd_ser hd_zero
  have hh_eq_coeff : ∀ n : ℕ, h n = ordinaryHypergeometricCoefficient α β (c : ℂ) n := by
    intro n
    induction n with
    | zero =>
      simp [h, g, f, binomCoeff, ordinaryHypergeometricCoefficient]
    | succ n ih =>
      have h0 := sub_eq_zero.1 (hrec n)
      have h1 := hyp_coeff_succ α β c hc n
      rw [ih] at h0
      have hne1 : ((n + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hne2 : ((c : ℂ) + n) ≠ 0 := by exact_mod_cast (show c + n ≠ 0 by omega)
      have hne : (n + 1 : ℂ) * ((c : ℂ) + n) ≠ 0 := mul_ne_zero hne1 hne2
      have hdiff : ((n + 1 : ℂ) * ((c : ℂ) + n)) *
          (h (n + 1) - ordinaryHypergeometricCoefficient α β (c : ℂ) (n + 1)) = 0 := by
        linear_combination h0 - h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hne)
  rw [hyp_eq_tsum, hyp_eq_tsum]
  change E z * F z = _
  rw [hH_eq z hz]
  dsimp [H]
  refine tsum_congr fun n => ?_
  rw [hh_eq_coeff n]

/-!
### Section 2: Consequences for `denominator`, `quotient`, and `value`
-/

lemma x_div_x_sub_one_mem {x : ℝ} (hx : x ≤ 0) :
    0 ≤ x / (x - 1) ∧ x / (x - 1) < 1 := by
  have hden : x - 1 < 0 := by linarith
  constructor
  · exact div_nonneg_of_nonpos hx hden.le
  · rw [div_lt_one_of_neg hden]
    linarith

lemma quadraticRoot_conj_of_lt {t : ℝ} (ht : 1 - 4 * t < 0) :
    starRingEnd ℂ (quadraticRoot t) = 1 - quadraticRoot t := by
  unfold quadraticRoot
  have hnot : ¬ (0 ≤ 1 - 4 * t) := not_le.2 ht
  simp only [hnot, ↓reduceIte]
  rw [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  ring

lemma quadraticRoot_pos_real_of_neg {t : ℝ} (ht : t < 0) :
    quadraticRoot t = (((1 + Real.sqrt (1 - 4 * t)) / 2 : ℝ) : ℂ) := by
  unfold quadraticRoot
  have hd : 0 ≤ 1 - 4 * t := by linarith
  simp only [hd, ↓reduceIte]
  push_cast
  rfl

lemma quadraticRoot_pos_real_of_le {t : ℝ} (ht : 4 * t ≤ 1) :
    quadraticRoot t = (((1 + Real.sqrt (1 - 4 * t)) / 2 : ℝ) : ℂ) := by
  unfold quadraticRoot
  have hd : 0 ≤ 1 - 4 * t := by linarith
  simp only [hd, ↓reduceIte]
  push_cast
  rfl

lemma quadraticRoot_of_gt {c : ℝ} (hc : 1 / 2 < c) :
    quadraticRoot (c ^ 2) = (1 + Complex.I * (Real.sqrt (4 * c ^ 2 - 1) : ℂ)) / 2 := by
  unfold quadraticRoot
  have hd : ¬ (0 ≤ 1 - 4 * c ^ 2) := by nlinarith
  simp only [hd, ↓reduceIte]
  congr 3
  ring

lemma quotient_eq_div_hyp (r : ℂ) {x : ℝ} (hx : x ≤ 0) :
    quotient r x =
      ((1 - x : ℝ) : ℂ)⁻¹ *
        (₂F₁ (1 + r) r 2 ((x / (x - 1) : ℝ) : ℂ) / ₂F₁ r r 1 ((x / (x - 1) : ℝ) : ℂ)) := by
  unfold quotient denominator hypergeometric
  have h1 : (2 : ℂ) - (2 - r) = r := by ring
  have h2 : (1 : ℂ) - (1 - r) = r := by ring
  rw [h1, h2]
  have hpos : 0 < 1 - x := by linarith
  have hexp : Complex.exp (-(1 + r) * (Real.log (1 - x) : ℂ)) =
      ((1 - x : ℝ) : ℂ)⁻¹ * Complex.exp (-r * (Real.log (1 - x) : ℂ)) := by
    rw [show -(1 + r) * (Real.log (1 - x) : ℂ) =
        (-(Real.log (1 - x) : ℂ)) + (-r * (Real.log (1 - x) : ℂ)) by ring,
      Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hpos]
  rw [hexp]
  have hne : Complex.exp (-r * (Real.log (1 - x) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  ring_nf
  field_simp [hne]

lemma denominator_ne_zero_iff (r : ℂ) (x : ℝ) :
    denominator r x ≠ 0 ↔ ₂F₁ r r 1 ((x / (x - 1) : ℝ) : ℂ) ≠ 0 := by
  unfold denominator hypergeometric
  have h2 : (1 : ℂ) - (1 - r) = r := by ring
  rw [h2]
  simp [Complex.exp_ne_zero]

lemma quotient_im_eq_zero_of_conj {r : ℂ} (hr : starRingEnd ℂ r = 1 - r) {x : ℝ} (hx : x ≤ 0) :
    (quotient r x).im = 0 := by
  rw [quotient_eq_div_hyp r hx]
  let z : ℝ := x / (x - 1)
  have hz_mem := x_div_x_sub_one_mem hx
  have hz_abs : |z| < 1 := abs_lt.2 ⟨by dsimp [z]; linarith, hz_mem.2⟩
  have heul1 := euler_transform r r 1 one_pos hz_abs
  have heul2 := euler_transform (1 + r) r 2 (by norm_num) hz_abs
  have h1 : r + r - ((1 : ℕ) : ℂ) = 2 * r - 1 := by push_cast; ring
  have h2 : (1 + r) + r - ((2 : ℕ) : ℂ) = 2 * r - 1 := by push_cast; ring
  rw [h1] at heul1
  rw [h2] at heul2
  have hconj1 : starRingEnd ℂ (₂F₁ r r 1 (z : ℂ)) =
      Complex.exp ((2 * r - 1) * (Real.log (1 - z) : ℂ)) * ₂F₁ r r 1 (z : ℂ) := by
    rw [hyp_conj, hr, map_one]
    simpa using heul1.symm
  have hconj2 : starRingEnd ℂ (₂F₁ (1 + r) r 2 (z : ℂ)) =
      Complex.exp ((2 * r - 1) * (Real.log (1 - z) : ℂ)) * ₂F₁ (1 + r) r 2 (z : ℂ) := by
    rw [hyp_conj, map_add, map_one, hr, map_ofNat]
    have hsymm : ₂F₁ (1 + (1 - r)) (1 - r) 2 (z : ℂ) = ₂F₁ (1 - r) (2 - r) 2 (z : ℂ) := by
      rw [hyp_eq_tsum, hyp_eq_tsum]
      refine tsum_congr fun n => ?_
      unfold ordinaryHypergeometricCoefficient
      have : (1 + (1 - r)) = 2 - r := by ring
      rw [this]
      ring
    rw [hsymm]
    have h2' : ((2 : ℕ) : ℂ) - (1 + r) = 1 - r := by push_cast; ring
    have h2'' : ((2 : ℕ) : ℂ) - r = 2 - r := by push_cast; ring
    rw [h2', h2''] at heul2
    simpa using heul2.symm
  have hrat_conj : starRingEnd ℂ (₂F₁ (1 + r) r 2 (z : ℂ) / ₂F₁ r r 1 (z : ℂ)) =
      ₂F₁ (1 + r) r 2 (z : ℂ) / ₂F₁ r r 1 (z : ℂ) := by
    rw [map_div₀, hconj1, hconj2]
    exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
  have htot_conj :
      starRingEnd ℂ (((1 - x : ℝ) : ℂ)⁻¹ * (₂F₁ (1 + r) r 2 (z : ℂ) / ₂F₁ r r 1 (z : ℂ))) =
        ((1 - x : ℝ) : ℂ)⁻¹ * (₂F₁ (1 + r) r 2 (z : ℂ) / ₂F₁ r r 1 (z : ℂ)) := by
    rw [map_mul, map_inv₀, Complex.conj_ofReal, hrat_conj]
  exact Complex.conj_eq_iff_im.1 htot_conj

lemma quotient_im_eq_zero_of_real (r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    (quotient (r : ℂ) x).im = 0 := by
  rw [quotient_eq_div_hyp (r : ℂ) hx]
  let z : ℝ := x / (x - 1)
  have hconj1 : starRingEnd ℂ (₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ)) = ₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ) := by
    rw [hyp_conj, Complex.conj_ofReal, map_one]
  have hconj2 : starRingEnd ℂ (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ)) =
      ₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ) := by
    rw [hyp_conj, map_add, map_one, Complex.conj_ofReal, map_ofNat]
  have htot :
      starRingEnd ℂ (((1 - x : ℝ) : ℂ)⁻¹ *
        (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ) / ₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ))) =
      ((1 - x : ℝ) : ℂ)⁻¹ *
        (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ) / ₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ)) := by
    rw [map_mul, map_inv₀, Complex.conj_ofReal, map_div₀, hconj1, hconj2]
  exact Complex.conj_eq_iff_im.1 htot

lemma value_im_eq_zero {L a c : ℝ} (ha : a ≤ 0) (hb : L - a ≤ 0) (hc : 1 / 2 < c) :
    (value L a c).im = 0 := by
  unfold value
  dsimp only
  have hp : starRingEnd ℂ (quadraticRoot (c ^ 2)) = 1 - quadraticRoot (c ^ 2) :=
    quadraticRoot_conj_of_lt (by nlinarith)
  have hq : quadraticRoot (-(c ^ 2)) = (((1 + Real.sqrt (1 - 4 * -(c ^ 2))) / 2 : ℝ) : ℂ) :=
    quadraticRoot_pos_real_of_neg (by nlinarith)
  have hpa := quotient_im_eq_zero_of_conj hp ha
  have hpb := quotient_im_eq_zero_of_conj hp hb
  have hqa : (quotient (quadraticRoot (-(c ^ 2))) a).im = 0 := by
    rw [hq]; exact quotient_im_eq_zero_of_real _ ha
  have hqb : (quotient (quadraticRoot (-(c ^ 2))) (L - a)).im = 0 := by
    rw [hq]; exact quotient_im_eq_zero_of_real _ hb
  rw [Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.add_im, Complex.add_im,
    Complex.ofReal_im, Complex.ofReal_im, hpa, hpb, hqa, hqb]
  ring

lemma value_eq_simplified (L a c : ℝ) (ha : a ≤ 0) (hb : L - a ≤ 0) :
    let b := L - a
    let p := quadraticRoot (c ^ 2)
    let q := quadraticRoot (-(c ^ 2))
    let za : ℝ := a / (a - 1)
    let zb : ℝ := b / (b - 1)
    value L a c =
      (-(a : ℂ)) * (₂F₁ (1 + p) p 2 (za : ℂ) / ₂F₁ p p 1 (za : ℂ) +
                    ₂F₁ (1 + q) q 2 (za : ℂ) / ₂F₁ q q 1 (za : ℂ)) +
      (-(b : ℂ)) * (₂F₁ (1 + p) p 2 (zb : ℂ) / ₂F₁ p p 1 (zb : ℂ) +
                    ₂F₁ (1 + q) q 2 (zb : ℂ) / ₂F₁ q q 1 (zb : ℂ)) := by
  intro b p q za zb
  unfold value
  dsimp only
  rw [quotient_eq_div_hyp p ha, quotient_eq_div_hyp q ha,
    quotient_eq_div_hyp p hb, quotient_eq_div_hyp q hb]
  have hna : (1 - (a : ℂ)) ≠ 0 := by exact_mod_cast (show 1 - a ≠ 0 by linarith)
  have hnb : (1 - (b : ℂ)) ≠ 0 := by exact_mod_cast (show 1 - b ≠ 0 by linarith)
  have hca : ((a ^ 2 - a : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)⁻¹ = -(a : ℂ) := by
    push_cast
    field_simp [hna]
    ring
  have hcb : ((b ^ 2 - b : ℝ) : ℂ) * ((1 - b : ℝ) : ℂ)⁻¹ = -(b : ℂ) := by
    push_cast
    field_simp [hnb]
    ring
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hca, hcb]
  ring

/-!
### Section 3: Explicit term recurrences, uniform tail bounds, and continuity
-/

noncomputable def termF (r : ℂ) (z : ℝ) (n : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient r r 1 n * (z : ℂ) ^ n

noncomputable def termG (r : ℂ) (z : ℝ) (n : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient (1 + r) r 2 n * (z : ℂ) ^ n

lemma hyp_F_eq_tsum (r : ℂ) (z : ℝ) : ₂F₁ r r 1 (z : ℂ) = ∑' n : ℕ, termF r z n :=
  hyp_eq_tsum r r 1 (z : ℂ)

lemma hyp_G_eq_tsum (r : ℂ) (z : ℝ) : ₂F₁ (1 + r) r 2 (z : ℂ) = ∑' n : ℕ, termG r z n :=
  hyp_eq_tsum (1 + r) r 2 (z : ℂ)

lemma termF_zero (r : ℂ) (z : ℝ) : termF r z 0 = 1 := by
  simp [termF, ordinaryHypergeometricCoefficient]

lemma termG_zero (r : ℂ) (z : ℝ) : termG r z 0 = 1 := by
  simp [termG, ordinaryHypergeometricCoefficient]

lemma termF_succ (r : ℂ) (z : ℝ) (n : ℕ) :
    termF r z (n + 1) = termF r z n * (((r + n) / ((n + 1 : ℕ) : ℂ)) ^ 2 * (z : ℂ)) := by
  unfold termF
  have h := hyp_coeff_succ r r 1 one_pos n
  simp only [Nat.cast_one] at h
  have hne : ((n + 1 : ℂ) * (1 + n)) ≠ 0 := by
    have h1 : ((n + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : (1 + (n : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + n ≠ 0 by omega)
    exact mul_ne_zero h1 h2
  have hcoeff : ordinaryHypergeometricCoefficient r r 1 (n + 1) =
      ordinaryHypergeometricCoefficient r r 1 n * ((r + n) / ((n + 1 : ℕ) : ℂ)) ^ 2 := by
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have heq : ((n + 1 : ℕ) : ℂ) ^ 2 * ordinaryHypergeometricCoefficient r r 1 (n + 1) =
        (r + n) ^ 2 * ordinaryHypergeometricCoefficient r r 1 n := by
      push_cast
      linear_combination h
    field_simp [h1]
    linear_combination heq
  rw [hcoeff, pow_succ]
  ring

lemma termG_succ (r : ℂ) (z : ℝ) (n : ℕ) :
    termG r z (n + 1) =
      termG r z n * (((r + n + 1) / ((n + 2 : ℕ) : ℂ)) * ((r + n) / ((n + 1 : ℕ) : ℂ)) * (z : ℂ)) := by
  unfold termG
  have h := hyp_coeff_succ (1 + r) r 2 (by norm_num) n
  have hcoeff : ordinaryHypergeometricCoefficient (1 + r) r 2 (n + 1) =
      ordinaryHypergeometricCoefficient (1 + r) r 2 n *
        (((r + n + 1) / ((n + 2 : ℕ) : ℂ)) * ((r + n) / ((n + 1 : ℕ) : ℂ))) := by
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have h2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero (n + 1))
    have heq : ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) *
        ordinaryHypergeometricCoefficient (1 + r) r 2 (n + 1) =
        (r + n + 1) * (r + n) * ordinaryHypergeometricCoefficient (1 + r) r 2 n := by
      push_cast at h ⊢
      linear_combination h
    field_simp [h1, h2]
    linear_combination heq
  rw [hcoeff, pow_succ]
  ring

lemma norm_p_factor_le_one {τ : ℝ} (hτ : 1 + τ ^ 2 ≤ 25 / 4) {k : ℕ} (hk : 1 ≤ k) :
    ‖(((1 + Complex.I * (τ : ℂ)) / 2 + (k : ℂ)) / ((k + 1 : ℕ) : ℂ))‖ ≤ 1 := by
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [norm_div, Complex.norm_natCast, div_le_one hkpos]
  rw [← sq_le_sq₀ (norm_nonneg _) hkpos.le, Complex.sq_norm, Complex.normSq_apply]
  have hre : (((1 + Complex.I * (τ : ℂ)) / 2 + (k : ℂ)).re) = (2 * (k : ℝ) + 1) / 2 := by
    simp; ring
  have him : (((1 + Complex.I * (τ : ℂ)) / 2 + (k : ℂ)).im) = τ / 2 := by
    simp
  rw [hre, him]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast
  nlinarith

lemma norm_p_le {τ : ℝ} (hτ : 1 + τ ^ 2 ≤ 25 / 4) :
    ‖(1 + Complex.I * (τ : ℂ)) / 2‖ ≤ 5 / 4 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith

lemma norm_termF_p_le {τ z : ℝ} (hτ : 1 + τ ^ 2 ≤ 25 / 4) (hz : 0 ≤ z) (n : ℕ) :
    ‖termF ((1 + Complex.I * (τ : ℂ)) / 2) z n‖ ≤ (25 / 16 : ℝ) * z ^ n := by
  set p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
  induction n with
  | zero =>
    rw [termF_zero, norm_one, pow_zero, mul_one]
    norm_num
  | succ n ih =>
    cases n with
    | zero =>
      rw [termF_succ, termF_zero, one_mul, Nat.cast_zero, add_zero, Nat.cast_one, div_one,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz, pow_one]
      have hp : ‖p‖ ≤ 5 / 4 := norm_p_le hτ
      have hp2 : ‖p‖ ^ 2 ≤ 25 / 16 := by nlinarith [norm_nonneg p]
      exact mul_le_mul_of_nonneg_right hp2 hz
    | succ m =>
      rw [termF_succ, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz,
        pow_succ]
      have hfac : ‖(p + ((m + 1 : ℕ) : ℂ)) / ((m + 1 + 1 : ℕ) : ℂ)‖ ≤ 1 :=
        norm_p_factor_le_one hτ (Nat.succ_pos m)
      have hfac2 : ‖(p + ((m + 1 : ℕ) : ℂ)) / ((m + 1 + 1 : ℕ) : ℂ)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg ((p + ((m + 1 : ℕ) : ℂ)) / ((m + 1 + 1 : ℕ) : ℂ))]
      calc ‖termF p z (m + 1)‖ * (‖(p + ↑(m + 1)) / ↑(m + 1 + 1)‖ ^ 2 * z)
          ≤ ((25 / 16 : ℝ) * z ^ (m + 1)) * (1 * z) := by
            gcongr
        _ = (25 / 16 : ℝ) * (z ^ (m + 1) * z) := by ring

lemma norm_termG_p_le {τ z : ℝ} (hτ : 1 + τ ^ 2 ≤ 25 / 4) (hz : 0 ≤ z) (n : ℕ) :
    ‖termG ((1 + Complex.I * (τ : ℂ)) / 2) z n‖ ≤ (5 / 4 : ℝ) * z ^ n := by
  set p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
  induction n with
  | zero =>
    rw [termG_zero, norm_one, pow_zero, mul_one]
    norm_num
  | succ n ih =>
    cases n with
    | zero =>
      rw [termG_succ, termG_zero, one_mul, Nat.cast_zero, add_zero, Nat.cast_one, div_one,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz, pow_one]
      have hp : ‖p‖ ≤ 5 / 4 := norm_p_le hτ
      have hfac : ‖(p + 1) / ((2 : ℕ) : ℂ)‖ ≤ 1 := by
        simpa using norm_p_factor_le_one hτ (k := 1) le_rfl
      have hprod : ‖(p + 1) / ((2 : ℕ) : ℂ)‖ * ‖p‖ ≤ 5 / 4 := by
        calc ‖(p + 1) / ((2 : ℕ) : ℂ)‖ * ‖p‖ ≤ 1 * (5 / 4) :=
              mul_le_mul hfac hp (norm_nonneg p) zero_le_one
          _ = 5 / 4 := one_mul _
      exact mul_le_mul_of_nonneg_right hprod hz
    | succ m =>
      rw [termG_succ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz,
        pow_succ]
      have h1 : ‖(p + ((m + 1 : ℕ) : ℂ) + 1) / ((m + 1 + 2 : ℕ) : ℂ)‖ ≤ 1 := by
        have := norm_p_factor_le_one hτ (k := m + 2) (by omega)
        convert this using 2
        push_cast; ring
      have h2 : ‖(p + ((m + 1 : ℕ) : ℂ)) / ((m + 1 + 1 : ℕ) : ℂ)‖ ≤ 1 :=
        norm_p_factor_le_one hτ (Nat.succ_pos m)
      have h12 : ‖(p + ((m + 1 : ℕ) : ℂ) + 1) / ((m + 1 + 2 : ℕ) : ℂ)‖ *
          ‖(p + ((m + 1 : ℕ) : ℂ)) / ((m + 1 + 1 : ℕ) : ℂ)‖ ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc ‖termG p z (m + 1)‖ * (‖(p + ↑(m + 1) + 1) / ↑(m + 1 + 2)‖ *
            ‖(p + ↑(m + 1)) / ↑(m + 1 + 1)‖ * z)
          ≤ ((5 / 4 : ℝ) * z ^ (m + 1)) * (1 * z) := by
            gcongr
        _ = (5 / 4 : ℝ) * (z ^ (m + 1) * z) := by ring

lemma termF_real_nonneg {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (n : ℕ) :
    (termF (r : ℂ) z n).im = 0 ∧ 0 ≤ (termF (r : ℂ) z n).re := by
  induction n with
  | zero => rw [termF_zero]; simp
  | succ n ih =>
    rw [termF_succ]
    have hfac : (((r : ℂ) + (n : ℂ)) / ((n + 1 : ℕ) : ℂ)) ^ 2 * (z : ℂ) =
        ((((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2 * z : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hfac]
    have hpos : 0 ≤ ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2 * z := by positivity
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, ih.1]
    exact ⟨by ring, by nlinarith [ih.2]⟩

lemma termG_real_nonneg {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (n : ℕ) :
    (termG (r : ℂ) z n).im = 0 ∧ 0 ≤ (termG (r : ℂ) z n).re := by
  induction n with
  | zero => rw [termG_zero]; simp
  | succ n ih =>
    rw [termG_succ]
    have hfac : (((r : ℂ) + (n : ℂ) + 1) / ((n + 2 : ℕ) : ℂ)) *
        (((r : ℂ) + (n : ℂ)) / ((n + 1 : ℕ) : ℂ)) * (z : ℂ) =
        ((((r + (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) * ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) * z : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hfac]
    have hpos : 0 ≤ ((r + (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) *
        ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) * z := by positivity
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, ih.1]
    exact ⟨by ring, by nlinarith [ih.2]⟩

lemma termF_real_le_sq {r z : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hz : 0 ≤ z) (n : ℕ) :
    (termF (r : ℂ) z n).re ≤ ((n + 1 : ℝ) ^ 2) * z ^ n := by
  induction n with
  | zero => rw [termF_zero]; simp
  | succ n ih =>
    rw [termF_succ]
    have hfac : (((r : ℂ) + (n : ℂ)) / ((n + 1 : ℕ) : ℂ)) ^ 2 * (z : ℂ) =
        ((((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2 * z : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hle_fac : (r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ (n + 2 : ℝ) / (n + 1 : ℝ) := by
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      push_cast
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hle_sq : ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((n + 2 : ℝ) / (n + 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle_fac 2
    have hnn := (termF_real_nonneg hr0 hz n).2
    calc (termF (r : ℂ) z n).re * (((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ 2 * z)
        ≤ (((n + 1 : ℝ) ^ 2) * z ^ n) * (((n + 2 : ℝ) / (n + 1 : ℝ)) ^ 2 * z) := by
          gcongr
      _ = (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * z ^ (n + 1) := by
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          field_simp [hne]
          ring

lemma termG_real_le_sq {r z : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hz : 0 ≤ z) (n : ℕ) :
    (termG (r : ℂ) z n).re ≤ ((n + 1 : ℝ) ^ 2) * z ^ n := by
  induction n with
  | zero => rw [termG_zero]; simp
  | succ n ih =>
    rw [termG_succ]
    have hfac : (((r : ℂ) + (n : ℂ) + 1) / ((n + 2 : ℕ) : ℂ)) *
        (((r : ℂ) + (n : ℂ)) / ((n + 1 : ℕ) : ℂ)) * (z : ℂ) =
        ((((r + (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) * ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) * z : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h1 : (r + (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ) ≤ (n + 3 : ℝ) / (n + 2 : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ (n + 2 : ℝ) / (n + 1 : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h12 : ((r + (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) *
        ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) ≤ ((n + 2 : ℝ) / (n + 1 : ℝ)) ^ 2 := by
      have hprod : ((r + (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) *
          ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) ≤
          ((n + 3 : ℝ) / (n + 2 : ℝ)) * ((n + 2 : ℝ) / (n + 1 : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hcmp : ((n + 3 : ℝ) / (n + 2 : ℝ)) * ((n + 2 : ℝ) / (n + 1 : ℝ)) ≤
          ((n + 2 : ℝ) / (n + 1 : ℝ)) ^ 2 := by
        have hne1 : (n + 1 : ℝ) ≠ 0 := by positivity
        have hne2 : (n + 2 : ℝ) ≠ 0 := by positivity
        rw [div_pow, div_mul_div_cancel₀ hne2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hprod.trans hcmp
    have hnn := (termG_real_nonneg hr0 hz n).2
    calc (termG (r : ℂ) z n).re *
          (((r + (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) * ((r + (n : ℝ)) / ((n + 1 : ℕ) : ℝ)) * z)
        ≤ (((n + 1 : ℝ) ^ 2) * z ^ n) * (((n + 2 : ℝ) / (n + 1 : ℝ)) ^ 2 * z) := by
          gcongr
      _ = (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * z ^ (n + 1) := by
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          field_simp [hne]
          ring

lemma hyp_F_summable (r : ℂ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ => termF r z n) := by
  have hu : IsUnitDiskSeries (ordinaryHypergeometricCoefficient r r 1) := by
    intro t ht0 ht1
    simpa only [Nat.cast_one] using hyp_summable_norm_mul_pow r r 1 one_pos t ht0 ht1
  exact isUnitDiskSeries_summable hu hz

lemma hyp_G_summable (r : ℂ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ => termG r z n) := by
  have hu : IsUnitDiskSeries (ordinaryHypergeometricCoefficient (1 + r) r 2) := by
    intro t ht0 ht1
    simpa only [Nat.cast_ofNat] using hyp_summable_norm_mul_pow (1 + r) r 2 (by norm_num) t ht0 ht1
  exact isUnitDiskSeries_summable hu hz

lemma hyp_F_real_ge_one {r z : ℝ} (hr : 0 ≤ r) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ)).im = 0 ∧ 1 ≤ (₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ)).re := by
  rw [hyp_F_eq_tsum]
  have hs : Summable (fun n : ℕ => termF (r : ℂ) z n) :=
    hyp_F_summable (r : ℂ) (abs_lt.2 ⟨by linarith, hz1⟩)
  constructor
  · rw [Complex.im_tsum hs]
    convert tsum_zero with n
    exact (termF_real_nonneg hr hz0 n).1
  · rw [Complex.re_tsum hs]
    have hsr : Summable (fun n : ℕ => (termF (r : ℂ) z n).re) := Complex.reCLM.summable hs
    have h0 := hsr.le_tsum 0 (fun n _ => (termF_real_nonneg hr hz0 n).2)
    simpa [termF_zero] using h0

lemma hyp_G_real_ge_one {r z : ℝ} (hr : 0 ≤ r) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ)).im = 0 ∧ 1 ≤ (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ)).re := by
  rw [hyp_G_eq_tsum]
  have hs : Summable (fun n : ℕ => termG (r : ℂ) z n) :=
    hyp_G_summable (r : ℂ) (abs_lt.2 ⟨by linarith, hz1⟩)
  constructor
  · rw [Complex.im_tsum hs]
    convert tsum_zero with n
    exact (termG_real_nonneg hr hz0 n).1
  · rw [Complex.re_tsum hs]
    have hsr : Summable (fun n : ℕ => (termG (r : ℂ) z n).re) := Complex.reCLM.summable hs
    have h0 := hsr.le_tsum 0 (fun n _ => (termG_real_nonneg hr hz0 n).2)
    simpa [termG_zero] using h0

/-!
#### Closed-form geometric and polynomial-geometric tail sums
-/

lemma tsum_nat_mul_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun k : ℕ => (k : ℝ) * z ^ k) ∧
    (∑' k : ℕ, (k : ℝ) * z ^ k) = z / (1 - z) ^ 2 := by
  have h1s : IsUnitDiskSeries (fun _ : ℕ => (1 : ℂ)) := fun t ht0 ht1 => by
    simpa using summable_geometric_of_lt_one ht0 ht1
  have hshift := isUnitDiskSeries_shift h1s z hz0 hz1
  have hs : Summable (fun k : ℕ => (k : ℝ) * z ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine (hshift.mul_left z).congr fun k => ?_
    dsimp only
    rw [mul_one, Complex.norm_natCast, pow_succ]
    ring
  refine ⟨hs, ?_⟩
  have hgeom := summable_geometric_of_lt_one hz0 hz1
  have hsplit : (∑' k : ℕ, (k : ℝ) * z ^ k) = z * ((∑' k : ℕ, (k : ℝ) * z ^ k) + ∑' k : ℕ, z ^ k) := by
    conv_lhs => rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [← hs.tsum_add hgeom, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [tsum_geometric_of_lt_one hz0 hz1] at hsplit
  have hne : 1 - z ≠ 0 := by linarith
  field_simp [hne] at hsplit ⊢
  linarith

lemma tsum_sq_mul_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * z ^ k) ∧
    (∑' k : ℕ, (k : ℝ) ^ 2 * z ^ k) = z * (1 + z) / (1 - z) ^ 3 := by
  have h1s : IsUnitDiskSeries (fun _ : ℕ => (1 : ℂ)) := fun t ht0 ht1 => by
    simpa using summable_geometric_of_lt_one ht0 ht1
  have hshift2 := isUnitDiskSeries_shift (isUnitDiskSeries_shift h1s) z hz0 hz1
  have hs : Summable (fun k : ℕ => (k : ℝ) ^ 2 * z ^ k) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hshift2
    dsimp only
    rw [mul_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hle : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hz0 k)
  refine ⟨hs, ?_⟩
  obtain ⟨hs1, hsum1⟩ := tsum_nat_mul_pow hz0 hz1
  have hgeom := summable_geometric_of_lt_one hz0 hz1
  have hsplit : (∑' k : ℕ, (k : ℝ) ^ 2 * z ^ k) =
      z * ((∑' k : ℕ, (k : ℝ) ^ 2 * z ^ k) + 2 * (∑' k : ℕ, (k : ℝ) * z ^ k) + ∑' k : ℕ, z ^ k) := by
    conv_lhs => rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add]
    rw [← tsum_mul_left (a := (2 : ℝ)), ← hs.tsum_add (hs1.mul_left 2),
      ← (hs.add (hs1.mul_left 2)).tsum_add hgeom, ← tsum_mul_left (a := z)]
    refine tsum_congr fun k => ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [hsum1, tsum_geometric_of_lt_one hz0 hz1] at hsplit
  have hne : 1 - z ≠ 0 := by linarith
  field_simp [hne] at hsplit ⊢
  linarith

lemma tsum_tail_sq_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    Summable (fun k : ℕ => ((N + k + 1 : ℝ) ^ 2) * z ^ (N + k)) ∧
    (∑' k : ℕ, ((N + k + 1 : ℝ) ^ 2) * z ^ (N + k)) =
      z ^ N * ((N + 1 : ℝ) ^ 2 * (1 - z) ^ 2 + (2 * N + 3 : ℝ) * z * (1 - z) + 2 * z ^ 2) /
        (1 - z) ^ 3 := by
  have hgeom := summable_geometric_of_lt_one hz0 hz1
  obtain ⟨hs1, hsum1⟩ := tsum_nat_mul_pow hz0 hz1
  obtain ⟨hs2, hsum2⟩ := tsum_sq_mul_pow hz0 hz1
  have hA := hgeom.mul_left (z ^ N * (N + 1 : ℝ) ^ 2)
  have hB := hs1.mul_left (z ^ N * (2 * (N + 1 : ℝ)))
  have hC := hs2.mul_left (z ^ N)
  have hsum : Summable (fun k : ℕ => ((N + k + 1 : ℝ) ^ 2) * z ^ (N + k)) := by
    refine ((hA.add hB).add hC).congr fun k => ?_
    rw [pow_add]; ring
  refine ⟨hsum, ?_⟩
  have heq : (∑' k : ℕ, ((N + k + 1 : ℝ) ^ 2) * z ^ (N + k)) =
      (∑' k : ℕ, z ^ N * (N + 1 : ℝ) ^ 2 * z ^ k) +
      (∑' k : ℕ, z ^ N * (2 * (N + 1 : ℝ)) * ((k : ℝ) * z ^ k)) +
      (∑' k : ℕ, z ^ N * ((k : ℝ) ^ 2 * z ^ k)) := by
    rw [← hA.tsum_add hB, ← (hA.add hB).tsum_add hC]
    refine tsum_congr fun k => ?_
    rw [pow_add]; ring
  rw [heq, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hz0 hz1, hsum1, hsum2]
  have hne : 1 - z ≠ 0 := by linarith
  field_simp [hne]
  ring

lemma hyp_F_p_tail_bound {τ z : ℝ} (hτ : 1 + τ ^ 2 ≤ 25 / 4) (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    let p := (1 + Complex.I * (τ : ℂ)) / 2
    ‖₂F₁ p p 1 (z : ℂ) - ∑ n ∈ Finset.range N, termF p z n‖ ≤ (25 / 16 : ℝ) * z ^ N / (1 - z) := by
  intro p
  rw [hyp_F_eq_tsum]
  have hs : Summable (fun n : ℕ => termF p z n) := hyp_F_summable p (abs_lt.2 ⟨by linarith, hz1⟩)
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hs_shift : Summable (fun k : ℕ => ‖termF p z (k + N)‖) :=
    ((summable_nat_add_iff N).2 hs).norm
  have hsb : Summable (fun k : ℕ => (25 / 16 : ℝ) * z ^ (N + k)) := by
    have := (summable_geometric_of_lt_one hz0 hz1).mul_left ((25 / 16 : ℝ) * z ^ N)
    refine this.congr fun k => ?_
    rw [pow_add]; ring
  have hle := norm_tsum_le_tsum_norm hs_shift
  have hle2 : (∑' k : ℕ, ‖termF p z (k + N)‖) ≤ ∑' k : ℕ, (25 / 16 : ℝ) * z ^ (N + k) := by
    refine Summable.tsum_le_tsum (fun k => ?_) hs_shift hsb
    have h := norm_termF_p_le hτ hz0 (k + N)
    rw [add_comm k N] at h
    simpa [p, add_comm] using h
  have hval : (∑' k : ℕ, (25 / 16 : ℝ) * z ^ (N + k)) = (25 / 16 : ℝ) * z ^ N / (1 - z) := by
    have : (∑' k : ℕ, (25 / 16 : ℝ) * z ^ (N + k)) =
        ((25 / 16 : ℝ) * z ^ N) * ∑' k : ℕ, z ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_add]; ring
    rw [this, tsum_geometric_of_lt_one hz0 hz1]
    ring
  exact (hle.trans hle2).trans_eq hval

lemma hyp_G_p_tail_bound {τ z : ℝ} (hτ : 1 + τ ^ 2 ≤ 25 / 4) (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    let p := (1 + Complex.I * (τ : ℂ)) / 2
    ‖₂F₁ (1 + p) p 2 (z : ℂ) - ∑ n ∈ Finset.range N, termG p z n‖ ≤ (5 / 4 : ℝ) * z ^ N / (1 - z) := by
  intro p
  rw [hyp_G_eq_tsum]
  have hs : Summable (fun n : ℕ => termG p z n) := hyp_G_summable p (abs_lt.2 ⟨by linarith, hz1⟩)
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hs_shift : Summable (fun k : ℕ => ‖termG p z (k + N)‖) :=
    ((summable_nat_add_iff N).2 hs).norm
  have hsb : Summable (fun k : ℕ => (5 / 4 : ℝ) * z ^ (N + k)) := by
    have := (summable_geometric_of_lt_one hz0 hz1).mul_left ((5 / 4 : ℝ) * z ^ N)
    refine this.congr fun k => ?_
    rw [pow_add]; ring
  have hle := norm_tsum_le_tsum_norm hs_shift
  have hle2 : (∑' k : ℕ, ‖termG p z (k + N)‖) ≤ ∑' k : ℕ, (5 / 4 : ℝ) * z ^ (N + k) := by
    refine Summable.tsum_le_tsum (fun k => ?_) hs_shift hsb
    have h := norm_termG_p_le hτ hz0 (k + N)
    rw [add_comm k N] at h
    simpa [p, add_comm] using h
  have hval : (∑' k : ℕ, (5 / 4 : ℝ) * z ^ (N + k)) = (5 / 4 : ℝ) * z ^ N / (1 - z) := by
    have : (∑' k : ℕ, (5 / 4 : ℝ) * z ^ (N + k)) =
        ((5 / 4 : ℝ) * z ^ N) * ∑' k : ℕ, z ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_add]; ring
    rw [this, tsum_geometric_of_lt_one hz0 hz1]
    ring
  exact (hle.trans hle2).trans_eq hval

lemma hyp_F_real_tail_bounds {r z : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, (termF (r : ℂ) z n).re) ≤ (₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ)).re ∧
    (₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ)).re ≤ (∑ n ∈ Finset.range N, (termF (r : ℂ) z n).re) +
      z ^ N * ((N + 1 : ℝ) ^ 2 * (1 - z) ^ 2 + (2 * N + 3 : ℝ) * z * (1 - z) + 2 * z ^ 2) /
        (1 - z) ^ 3 := by
  rw [hyp_F_eq_tsum]
  have hs : Summable (fun n : ℕ => termF (r : ℂ) z n) :=
    hyp_F_summable (r : ℂ) (abs_lt.2 ⟨by linarith, hz1⟩)
  have hsr : Summable (fun n : ℕ => (termF (r : ℂ) z n).re) := Complex.reCLM.summable hs
  rw [Complex.re_tsum hs, ← hsr.sum_add_tsum_nat_add N]
  obtain ⟨hst, hval⟩ := tsum_tail_sq_pow hz0 hz1 N
  constructor
  · have hnn : (0 : ℝ) ≤ ∑' k : ℕ, (termF (r : ℂ) z (k + N)).re :=
      tsum_nonneg (fun k : ℕ => (termF_real_nonneg hr0 hz0 (k + N)).2)
    linarith
  · have hle : (∑' k : ℕ, (termF (r : ℂ) z (k + N)).re) ≤
        ∑' k : ℕ, ((N + k + 1 : ℝ) ^ 2) * z ^ (N + k) := by
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff N).2 hsr) hst
      have h := termF_real_le_sq hr0 hr2 hz0 (k + N)
      simpa [add_comm, Nat.cast_add] using h
    linarith [hle.trans_eq hval]

lemma hyp_G_real_tail_bounds {r z : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, (termG (r : ℂ) z n).re) ≤ (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ)).re ∧
    (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ)).re ≤ (∑ n ∈ Finset.range N, (termG (r : ℂ) z n).re) +
      z ^ N * ((N + 1 : ℝ) ^ 2 * (1 - z) ^ 2 + (2 * N + 3 : ℝ) * z * (1 - z) + 2 * z ^ 2) /
        (1 - z) ^ 3 := by
  rw [hyp_G_eq_tsum]
  have hs : Summable (fun n : ℕ => termG (r : ℂ) z n) :=
    hyp_G_summable (r : ℂ) (abs_lt.2 ⟨by linarith, hz1⟩)
  have hsr : Summable (fun n : ℕ => (termG (r : ℂ) z n).re) := Complex.reCLM.summable hs
  rw [Complex.re_tsum hs, ← hsr.sum_add_tsum_nat_add N]
  obtain ⟨hst, hval⟩ := tsum_tail_sq_pow hz0 hz1 N
  constructor
  · have hnn : (0 : ℝ) ≤ ∑' k : ℕ, (termG (r : ℂ) z (k + N)).re :=
      tsum_nonneg (fun k : ℕ => (termG_real_nonneg hr0 hz0 (k + N)).2)
    linarith
  · have hle : (∑' k : ℕ, (termG (r : ℂ) z (k + N)).re) ≤
        ∑' k : ℕ, ((N + k + 1 : ℝ) ^ 2) * z ^ (N + k) := by
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff N).2 hsr) hst
      have h := termG_real_le_sq hr0 hr2 hz0 (k + N)
      simpa [add_comm, Nat.cast_add] using h
    linarith [hle.trans_eq hval]

/-!
#### Continuity of `r ↦ ₂F₁ r r 1 z` and `r ↦ ₂F₁ (1 + r) r 2 z` on bounded balls
-/

lemma norm_ascPochhammer_le_real (r : ℂ) (R : ℝ) (hr : ‖r‖ ≤ R) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval r‖ ≤ (ascPochhammer ℝ n).eval R := by
  have hR0 : 0 ≤ R := (norm_nonneg r).trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ, ascPochhammer_eval_succ, norm_mul]
    have hstep : ‖r + (n : ℂ)‖ ≤ R + (n : ℝ) := by
      calc ‖r + (n : ℂ)‖ ≤ ‖r‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ = ‖r‖ + (n : ℝ) := by rw [Complex.norm_natCast]
        _ ≤ R + (n : ℝ) := by linarith
    exact mul_le_mul ih hstep (norm_nonneg _) (by
      have : 0 ≤ (ascPochhammer ℝ n).eval R := (norm_nonneg _).trans ih
      exact this)

lemma continuousOn_hyp_F {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (R : ℝ) :
    ContinuousOn (fun r : ℂ => ₂F₁ r r 1 (z : ℂ)) (Metric.closedBall 0 R) := by
  have hsum : Summable (fun n : ℕ => ‖ordinaryHypergeometricCoefficient (R : ℂ) (R : ℂ) 1 n‖ * z ^ n) := by
    simpa only [Nat.cast_one] using hyp_summable_norm_mul_pow (R : ℂ) (R : ℂ) 1 one_pos z hz0 hz1
  have heq : (fun r : ℂ => ₂F₁ r r 1 (z : ℂ)) = fun r : ℂ => ∑' n : ℕ, termF r z n := by
    ext r; exact hyp_F_eq_tsum r z
  rw [heq]
  refine continuousOn_tsum (u := fun n : ℕ => ‖ordinaryHypergeometricCoefficient (R : ℂ) (R : ℂ) 1 n‖ * z ^ n)
    (fun n => ?_) hsum (fun n r hr => ?_)
  · unfold termF ordinaryHypergeometricCoefficient
    fun_prop
  · have hr' : ‖r‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hr
    unfold termF ordinaryHypergeometricCoefficient
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz0]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0 n)
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖(ascPochhammer ℂ n).eval r‖ ≤ ‖(ascPochhammer ℂ n).eval (R : ℂ)‖ := by
      rw [ascPochhammer_eval_real, Complex.norm_real, Real.norm_of_nonneg
        ((norm_nonneg _).trans (norm_ascPochhammer_le_real r R hr' n))]
      exact norm_ascPochhammer_le_real r R hr' n
    gcongr

lemma continuousOn_hyp_G {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (R : ℝ) :
    ContinuousOn (fun r : ℂ => ₂F₁ (1 + r) r 2 (z : ℂ)) (Metric.closedBall 0 R) := by
  have hsum : Summable (fun n : ℕ =>
      ‖ordinaryHypergeometricCoefficient ((1 + R : ℝ) : ℂ) (R : ℂ) 2 n‖ * z ^ n) := by
    simpa only [Nat.cast_ofNat] using
      hyp_summable_norm_mul_pow ((1 + R : ℝ) : ℂ) (R : ℂ) 2 (by norm_num) z hz0 hz1
  have heq : (fun r : ℂ => ₂F₁ (1 + r) r 2 (z : ℂ)) = fun r : ℂ => ∑' n : ℕ, termG r z n := by
    ext r; exact hyp_G_eq_tsum r z
  rw [heq]
  refine continuousOn_tsum
    (u := fun n : ℕ => ‖ordinaryHypergeometricCoefficient ((1 + R : ℝ) : ℂ) (R : ℂ) 2 n‖ * z ^ n)
    (fun n => ?_) hsum (fun n r hr => ?_)
  · unfold termG ordinaryHypergeometricCoefficient
    fun_prop
  · have hr' : ‖r‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hr
    have h1r' : ‖1 + r‖ ≤ 1 + R := by
      calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
        _ = 1 + ‖r‖ := by rw [norm_one]
        _ ≤ 1 + R := by linarith
    unfold termG ordinaryHypergeometricCoefficient
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz0]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0 n)
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖(ascPochhammer ℂ n).eval r‖ ≤ ‖(ascPochhammer ℂ n).eval (R : ℂ)‖ := by
      rw [ascPochhammer_eval_real, Complex.norm_real, Real.norm_of_nonneg
        ((norm_nonneg _).trans (norm_ascPochhammer_le_real r R hr' n))]
      exact norm_ascPochhammer_le_real r R hr' n
    have h2 : ‖(ascPochhammer ℂ n).eval (1 + r)‖ ≤ ‖(ascPochhammer ℂ n).eval ((1 + R : ℝ) : ℂ)‖ := by
      rw [ascPochhammer_eval_real, Complex.norm_real, Real.norm_of_nonneg
        ((norm_nonneg _).trans (norm_ascPochhammer_le_real (1 + r) (1 + R) h1r' n))]
      exact norm_ascPochhammer_le_real (1 + r) (1 + R) h1r' n
    gcongr

/-!
### Section 4: Pure-Int fixed-point interval arithmetic and certified disproof
-/

def S : ℤ := 1073741824

def flDiv (a b : ℤ) : ℤ := Int.ediv a b
def ceDiv (a b : ℤ) : ℤ := -Int.ediv (-a) b

def imin (a b : ℤ) : ℤ := if a < b then a else b
def imax (a b : ℤ) : ℤ := if a < b then b else a

structure Iv where
  lo : ℤ
  hi : ℤ

structure CIv where
  re : Iv
  im : Iv

def Iv.mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (I.hi : ℝ)

def CIv.mem (A : CIv) (w : ℂ) : Prop :=
  A.re.mem w.re ∧ A.im.mem w.im

def ivAdd (x y : Iv) : Iv := ⟨x.lo + y.lo, x.hi + y.hi⟩
def ivSub (x y : Iv) : Iv := ⟨x.lo - y.hi, x.hi - y.lo⟩

def ivMul (x y : Iv) : Iv :=
  let p1 := x.lo * y.lo
  let p2 := x.lo * y.hi
  let p3 := x.hi * y.lo
  let p4 := x.hi * y.hi
  let mn := imin (imin p1 p2) (imin p3 p4)
  let mx := imax (imax p1 p2) (imax p3 p4)
  ⟨flDiv mn S, ceDiv mx S⟩

def ivScale (x : Iv) (num den : ℤ) : Iv :=
  ⟨flDiv (x.lo * num) den, ceDiv (x.hi * num) den⟩

def ratIv (num den : ℤ) : Iv :=
  ⟨flDiv (num * S) den, ceDiv (num * S) den⟩

def ivDivPos (a b : Iv) : Iv :=
  let p1 := flDiv (a.lo * S) b.lo
  let p2 := flDiv (a.lo * S) b.hi
  let p3 := flDiv (a.hi * S) b.lo
  let p4 := flDiv (a.hi * S) b.hi
  let q1 := ceDiv (a.lo * S) b.lo
  let q2 := ceDiv (a.lo * S) b.hi
  let q3 := ceDiv (a.hi * S) b.lo
  let q4 := ceDiv (a.hi * S) b.hi
  ⟨imin (imin p1 p2) (imin p3 p4), imax (imax q1 q2) (imax q3 q4)⟩

def civAdd (A B : CIv) : CIv := ⟨ivAdd A.re B.re, ivAdd A.im B.im⟩
def civMul (A B : CIv) : CIv :=
  ⟨ivSub (ivMul A.re B.re) (ivMul A.im B.im),
   ivAdd (ivMul A.re B.im) (ivMul A.im B.re)⟩
def civScale (A : CIv) (num den : ℤ) : CIv :=
  ⟨ivScale A.re num den, ivScale A.im num den⟩

def seqIv (x : Iv) : Bool := (x.lo == x.lo) && (x.hi == x.hi)
def seqCIv (x : CIv) : Bool := seqIv x.re && seqIv x.im

lemma seqIv_eq_true (x : Iv) : seqIv x = true := by simp [seqIv]
lemma seqCIv_eq_true (x : CIv) : seqCIv x = true := by simp [seqCIv, seqIv]

lemma S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
lemma S_int_pos : (0 : ℤ) < S := by decide

lemma flDiv_le (a b : ℤ) (hb : 0 < b) : ((flDiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : b * Int.ediv a b ≤ a := by
    have hmod := Int.emod_nonneg a (ne_of_gt hb)
    have hdiv := Int.mul_ediv_add_emod a b
    change b * (a / b) ≤ a
    linarith
  have h1R : ((b : ℝ) * ((Int.ediv a b : ℤ) : ℝ)) ≤ (a : ℝ) := by exact_mod_cast h1
  unfold flDiv
  linarith

lemma le_ceDiv (a b : ℤ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((ceDiv a b : ℤ) : ℝ) := by
  have h := flDiv_le (-a) b hb
  unfold flDiv at h
  unfold ceDiv
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

lemma imin_le_left (a b : ℤ) : imin a b ≤ a := by
  unfold imin; split_ifs with h <;> omega

lemma imin_le_right (a b : ℤ) : imin a b ≤ b := by
  unfold imin; split_ifs with h <;> omega

lemma left_le_imax (a b : ℤ) : a ≤ imax a b := by
  unfold imax; split_ifs with h <;> omega

lemma right_le_imax (a b : ℤ) : b ≤ imax a b := by
  unfold imax; split_ifs with h <;> omega

lemma ivAdd_mem {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (ivAdd I J).mem (x + y) := by
  constructor <;> dsimp [ivAdd] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma ivSub_mem {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (ivSub I J).mem (x - y) := by
  constructor <;> dsimp [ivSub] <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma prod_bounds_four {a1 a2 b1 b2 u v : ℝ}
    (hu1 : a1 ≤ u) (hu2 : u ≤ a2) (hv1 : b1 ≤ v) (hv2 : v ≤ b2)
    {mn mx : ℝ}
    (hmn1 : mn ≤ a1 * b1) (hmn2 : mn ≤ a1 * b2) (hmn3 : mn ≤ a2 * b1) (hmn4 : mn ≤ a2 * b2)
    (hmx1 : a1 * b1 ≤ mx) (hmx2 : a1 * b2 ≤ mx) (hmx3 : a2 * b1 ≤ mx) (hmx4 : a2 * b2 ≤ mx) :
    mn ≤ u * v ∧ u * v ≤ mx := by
  have h1 : mn ≤ a1 * v ∧ a1 * v ≤ mx := by
    by_cases ha : 0 ≤ a1
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have h2 : mn ≤ a2 * v ∧ a2 * v ≤ mx := by
    by_cases ha : 0 ≤ a2
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  by_cases hv : 0 ≤ v
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

lemma ivMul_mem {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (ivMul I J).mem (x * y) := by
  set p1 := I.lo * J.lo
  set p2 := I.lo * J.hi
  set p3 := I.hi * J.lo
  set p4 := I.hi * J.hi
  set mn := imin (imin p1 p2) (imin p3 p4)
  set mx := imax (imax p1 p2) (imax p3 p4)
  have hmn1 : (mn : ℝ) ≤ (I.lo : ℝ) * (J.lo : ℝ) := by
    exact_mod_cast (imin_le_left (imin p1 p2) (imin p3 p4)).trans (imin_le_left p1 p2)
  have hmn2 : (mn : ℝ) ≤ (I.lo : ℝ) * (J.hi : ℝ) := by
    exact_mod_cast (imin_le_left (imin p1 p2) (imin p3 p4)).trans (imin_le_right p1 p2)
  have hmn3 : (mn : ℝ) ≤ (I.hi : ℝ) * (J.lo : ℝ) := by
    exact_mod_cast (imin_le_right (imin p1 p2) (imin p3 p4)).trans (imin_le_left p3 p4)
  have hmn4 : (mn : ℝ) ≤ (I.hi : ℝ) * (J.hi : ℝ) := by
    exact_mod_cast (imin_le_right (imin p1 p2) (imin p3 p4)).trans (imin_le_right p3 p4)
  have hmx1 : (I.lo : ℝ) * (J.lo : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast (left_le_imax p1 p2).trans (left_le_imax (imax p1 p2) (imax p3 p4))
  have hmx2 : (I.lo : ℝ) * (J.hi : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast (right_le_imax p1 p2).trans (left_le_imax (imax p1 p2) (imax p3 p4))
  have hmx3 : (I.hi : ℝ) * (J.lo : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast (left_le_imax p3 p4).trans (right_le_imax (imax p1 p2) (imax p3 p4))
  have hmx4 : (I.hi : ℝ) * (J.hi : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast (right_le_imax p3 p4).trans (right_le_imax (imax p1 p2) (imax p3 p4))
  have hpb := prod_bounds_four hx.1 hx.2 hy.1 hy.2 hmn1 hmn2 hmn3 hmn4 hmx1 hmx2 hmx3 hmx4
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hdiv1 : (mn : ℝ) / (S : ℝ) ≤ x * y * (S : ℝ) := by
    rw [div_le_iff₀ hS]
    linarith [hpb.1]
  have hdiv2 : x * y * (S : ℝ) ≤ (mx : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hS]
    linarith [hpb.2]
  constructor
  · exact (flDiv_le mn S S_int_pos).trans hdiv1
  · exact hdiv2.trans (le_ceDiv mx S S_int_pos)

lemma ivScale_mem {I : Iv} {x : ℝ} (hx : I.mem x) {num den : ℤ} (hnum : 0 ≤ num) (hden : 0 < den) :
    (ivScale I num den).mem (x * ((num : ℝ) / (den : ℝ))) := by
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  constructor
  · refine (flDiv_le (I.lo * num) den hden).trans ?_
    push_cast
    rw [div_le_iff₀ hdenR]
    have hmul : (I.lo : ℝ) * (num : ℝ) ≤ (x * (S : ℝ)) * (num : ℝ) :=
      mul_le_mul_of_nonneg_right hx.1 hnumR
    have heq : x * ((num : ℝ) / (den : ℝ)) * (S : ℝ) * (den : ℝ) = (x * (S : ℝ)) * (num : ℝ) := by
      field_simp [hdenR.ne']
    linarith
  · refine LE.le.trans ?_ (le_ceDiv (I.hi * num) den hden)
    push_cast
    rw [le_div_iff₀ hdenR]
    have hmul : (x * (S : ℝ)) * (num : ℝ) ≤ (I.hi : ℝ) * (num : ℝ) :=
      mul_le_mul_of_nonneg_right hx.2 hnumR
    have heq : x * ((num : ℝ) / (den : ℝ)) * (S : ℝ) * (den : ℝ) = (x * (S : ℝ)) * (num : ℝ) := by
      field_simp [hdenR.ne']
    linarith

lemma ratIv_mem (num den : ℤ) (hden : 0 < den) :
    (ratIv num den).mem ((num : ℝ) / (den : ℝ)) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have heq : ((num : ℝ) * (S : ℝ)) / (den : ℝ) = (num : ℝ) / (den : ℝ) * (S : ℝ) := by
    field_simp [hdenR.ne']
  constructor
  · have h := flDiv_le (num * S) den hden
    push_cast at h
    exact h.trans_eq heq
  · have h := le_ceDiv (num * S) den hden
    push_cast at h
    exact heq.symm.trans_le h

lemma ivDivPos_mem {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) (hJ : 0 < J.lo) :
    (ivDivPos I J).mem (x / y) := by
  have hJloR : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
  have hyS : (0 : ℝ) < y * (S : ℝ) := lt_of_lt_of_le hJloR hy.1
  have hJhi : 0 < J.hi := by
    have : (J.lo : ℝ) ≤ (J.hi : ℝ) := hy.1.trans hy.2
    have : J.lo ≤ J.hi := by exact_mod_cast this
    omega
  have hJhiR : (0 : ℝ) < (J.hi : ℝ) := by exact_mod_cast hJhi
  have hy_pos : 0 < y := pos_of_mul_pos_left hyS S_pos.le
  have hinv_lo : (1 : ℝ) / (J.hi : ℝ) ≤ 1 / (y * (S : ℝ)) :=
    one_div_le_one_div_of_le hyS hy.2
  have hinv_hi : 1 / (y * (S : ℝ)) ≤ 1 / (J.lo : ℝ) :=
    one_div_le_one_div_of_le hJloR hy.1
  set p1 := flDiv (I.lo * S) J.lo
  set p2 := flDiv (I.lo * S) J.hi
  set p3 := flDiv (I.hi * S) J.lo
  set p4 := flDiv (I.hi * S) J.hi
  set q1 := ceDiv (I.lo * S) J.lo
  set q2 := ceDiv (I.lo * S) J.hi
  set q3 := ceDiv (I.hi * S) J.lo
  set q4 := ceDiv (I.hi * S) J.hi
  set mn := imin (imin p1 p2) (imin p3 p4)
  set mx := imax (imax q1 q2) (imax q3 q4)
  have hmn1 : (mn : ℝ) ≤ (I.lo : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) := by
    have h1 : (mn : ℝ) ≤ (p1 : ℝ) := by
      exact_mod_cast (imin_le_left (imin p1 p2) (imin p3 p4)).trans (imin_le_left p1 p2)
    have h2 := flDiv_le (I.lo * S) J.lo hJ
    push_cast at h2
    linarith [h1, h2, show ((I.lo : ℝ) * (S : ℝ)) / (J.lo : ℝ) = (I.lo : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) by ring]
  have hmn2 : (mn : ℝ) ≤ (I.lo : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) := by
    have h1 : (mn : ℝ) ≤ (p2 : ℝ) := by
      exact_mod_cast (imin_le_left (imin p1 p2) (imin p3 p4)).trans (imin_le_right p1 p2)
    have h2 := flDiv_le (I.lo * S) J.hi hJhi
    push_cast at h2
    linarith [h1, h2, show ((I.lo : ℝ) * (S : ℝ)) / (J.hi : ℝ) = (I.lo : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) by ring]
  have hmn3 : (mn : ℝ) ≤ (I.hi : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) := by
    have h1 : (mn : ℝ) ≤ (p3 : ℝ) := by
      exact_mod_cast (imin_le_right (imin p1 p2) (imin p3 p4)).trans (imin_le_left p3 p4)
    have h2 := flDiv_le (I.hi * S) J.lo hJ
    push_cast at h2
    linarith [h1, h2, show ((I.hi : ℝ) * (S : ℝ)) / (J.lo : ℝ) = (I.hi : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) by ring]
  have hmn4 : (mn : ℝ) ≤ (I.hi : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) := by
    have h1 : (mn : ℝ) ≤ (p4 : ℝ) := by
      exact_mod_cast (imin_le_right (imin p1 p2) (imin p3 p4)).trans (imin_le_right p3 p4)
    have h2 := flDiv_le (I.hi * S) J.hi hJhi
    push_cast at h2
    linarith [h1, h2, show ((I.hi : ℝ) * (S : ℝ)) / (J.hi : ℝ) = (I.hi : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) by ring]
  have hmx1 : (I.lo : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) ≤ (mx : ℝ) := by
    have h1 : (q1 : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (left_le_imax q1 q2).trans (left_le_imax (imax q1 q2) (imax q3 q4))
    have h2 := le_ceDiv (I.lo * S) J.lo hJ
    push_cast at h2
    linarith [h1, h2, show ((I.lo : ℝ) * (S : ℝ)) / (J.lo : ℝ) = (I.lo : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) by ring]
  have hmx2 : (I.lo : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) ≤ (mx : ℝ) := by
    have h1 : (q2 : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (right_le_imax q1 q2).trans (left_le_imax (imax q1 q2) (imax q3 q4))
    have h2 := le_ceDiv (I.lo * S) J.hi hJhi
    push_cast at h2
    linarith [h1, h2, show ((I.lo : ℝ) * (S : ℝ)) / (J.hi : ℝ) = (I.lo : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) by ring]
  have hmx3 : (I.hi : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) ≤ (mx : ℝ) := by
    have h1 : (q3 : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (left_le_imax q3 q4).trans (right_le_imax (imax q1 q2) (imax q3 q4))
    have h2 := le_ceDiv (I.hi * S) J.lo hJ
    push_cast at h2
    linarith [h1, h2, show ((I.hi : ℝ) * (S : ℝ)) / (J.lo : ℝ) = (I.hi : ℝ) * (S : ℝ) * (1 / (J.lo : ℝ)) by ring]
  have hmx4 : (I.hi : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) ≤ (mx : ℝ) := by
    have h1 : (q4 : ℝ) ≤ (mx : ℝ) := by
      exact_mod_cast (right_le_imax q3 q4).trans (right_le_imax (imax q1 q2) (imax q3 q4))
    have h2 := le_ceDiv (I.hi * S) J.hi hJhi
    push_cast at h2
    linarith [h1, h2, show ((I.hi : ℝ) * (S : ℝ)) / (J.hi : ℝ) = (I.hi : ℝ) * (S : ℝ) * (1 / (J.hi : ℝ)) by ring]
  have hpb := prod_bounds_four
    (mul_le_mul_of_nonneg_right hx.1 S_pos.le)
    (mul_le_mul_of_nonneg_right hx.2 S_pos.le)
    hinv_lo hinv_hi
    hmn2 hmn1 hmn4 hmn3
    hmx2 hmx1 hmx4 hmx3
  have heq : (x * (S : ℝ) * (S : ℝ)) * (1 / (y * (S : ℝ))) = (x / y) * (S : ℝ) := by
    field_simp [hy_pos.ne', S_pos.ne']
  rw [heq] at hpb
  exact hpb

lemma civAdd_mem {A B : CIv} {u v : ℂ} (hu : A.mem u) (hv : B.mem v) :
    (civAdd A B).mem (u + v) :=
  ⟨by simpa [civAdd, Complex.add_re] using ivAdd_mem hu.1 hv.1,
   by simpa [civAdd, Complex.add_im] using ivAdd_mem hu.2 hv.2⟩

lemma civMul_mem {A B : CIv} {u v : ℂ} (hu : A.mem u) (hv : B.mem v) :
    (civMul A B).mem (u * v) :=
  ⟨by simpa [civMul, Complex.mul_re] using ivSub_mem (ivMul_mem hu.1 hv.1) (ivMul_mem hu.2 hv.2),
   by simpa [civMul, Complex.mul_im] using ivAdd_mem (ivMul_mem hu.1 hv.2) (ivMul_mem hu.2 hv.1)⟩

lemma civScale_mem {A : CIv} {u : ℂ} (hu : A.mem u) {num den : ℤ} (hnum : 0 ≤ num) (hden : 0 < den) :
    (civScale A num den).mem (u * ((((num : ℝ) / (den : ℝ)) : ℝ) : ℂ)) :=
  ⟨by simpa [civScale, Complex.mul_re] using ivScale_mem hu.1 hnum hden,
   by simpa [civScale, Complex.mul_im] using ivScale_mem hu.2 hnum hden⟩

def evalFGLoop (znum zden : ℤ) (tau : Iv) : ℕ → ℕ → CIv → CIv → CIv → CIv → CIv × CIv
  | 0, _, _, sF, _, sG => (sF, sG)
  | n + 1, k, tF, sF, tG, sG =>
    let d1 : ℤ := 2 * k + 2
    let d2 : ℤ := 2 * k + 4
    let fac1 : CIv := ⟨ratIv (2 * k + 1) d1, ivScale tau 1 d1⟩
    let fac2 : CIv := ⟨ratIv (2 * k + 3) d2, ivScale tau 1 d2⟩
    let tF' := civMul tF (civScale (civMul fac1 fac1) znum zden)
    let sF' := civAdd sF tF'
    let tG' := civMul tG (civScale (civMul fac2 fac1) znum zden)
    let sG' := civAdd sG tG'
    if seqCIv tF' && seqCIv sF' && seqCIv tG' && seqCIv sG' then
      evalFGLoop znum zden tau n (k + 1) tF' sF' tG' sG'
    else (sF', sG')

def evalFG (znum zden : ℤ) (tau : Iv) (N : ℕ) : CIv × CIv :=
  let one : CIv := ⟨⟨S, S⟩, ⟨0, 0⟩⟩
  let (sF, sG) := evalFGLoop znum zden tau (N - 1) 0 one one one one
  let zn := znum ^ N
  let zd := zden ^ N
  let d := zden - znum
  let tFb := ceDiv (25 * zn * zden * S) (16 * zd * d)
  let tGb := ceDiv (5 * zn * zden * S) (4 * zd * d)
  (⟨⟨sF.re.lo - tFb, sF.re.hi + tFb⟩, ⟨sF.im.lo - tFb, sF.im.hi + tFb⟩⟩,
   ⟨⟨sG.re.lo - tGb, sG.re.hi + tGb⟩, ⟨sG.im.lo - tGb, sG.im.hi + tGb⟩⟩)

def evalQLoop (znum zden : ℤ) (q : Iv) : ℕ → ℕ → Iv → Iv → Iv → Iv → Iv × Iv
  | 0, _, _, sD, _, sN => (sD, sN)
  | n + 1, k, tD, sD, tN, sN =>
    let f1 := ivScale ⟨q.lo + k * S, q.hi + k * S⟩ 1 (k + 1)
    let f2 := ivScale ⟨q.lo + (k + 1) * S, q.hi + (k + 1) * S⟩ 1 (k + 2)
    let tD' := ivScale (ivMul tD (ivMul f1 f1)) znum zden
    let sD' := ivAdd sD tD'
    let tN' := ivScale (ivMul tN (ivMul f2 f1)) znum zden
    let sN' := ivAdd sN tN'
    if seqIv tD' && seqIv sD' && seqIv tN' && seqIv sN' then
      evalQLoop znum zden q n (k + 1) tD' sD' tN' sN'
    else (sD', sN')

def evalQ (znum zden : ℤ) (q : Iv) (N : ℕ) : Iv × Iv :=
  let one : Iv := ⟨S, S⟩
  let (sD, sN) := evalQLoop znum zden q (N - 1) 0 one one one one
  let d := zden - znum
  let num := (znum ^ N) * ((N + 1 : ℤ) ^ 2 * d ^ 2 + (2 * N + 3 : ℤ) * znum * d + 2 * znum ^ 2) * zden
  let den := (zden ^ N) * d ^ 3
  let tb := ceDiv (num * S) den
  (⟨sD.lo, sD.hi + tb⟩, ⟨sN.lo, sN.hi + tb⟩)

lemma evalFGLoop_mem {znum zden : ℤ} (hzn : 0 ≤ znum) (hzd : 0 < zden)
    {tau : Iv} {τ : ℝ} (htau : tau.mem τ) :
    ∀ (n k : ℕ) (tF sF tG sG : CIv),
      let z : ℝ := (znum : ℝ) / (zden : ℝ)
      let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
      tF.mem (termF p z k) →
      sF.mem (∑ i ∈ Finset.range (k + 1), termF p z i) →
      tG.mem (termG p z k) →
      sG.mem (∑ i ∈ Finset.range (k + 1), termG p z i) →
      (evalFGLoop znum zden tau n k tF sF tG sG).1.mem
        (∑ i ∈ Finset.range (k + n + 1), termF p z i) ∧
      (evalFGLoop znum zden tau n k tF sF tG sG).2.mem
        (∑ i ∈ Finset.range (k + n + 1), termG p z i) := by
  intro n
  induction n with
  | zero =>
    intro k tF sF tG sG z p _ hsF _ hsG
    simpa [evalFGLoop] using ⟨hsF, hsG⟩
  | succ n ih =>
    intro k tF sF tG sG z p htF hsF htG hsG
    unfold evalFGLoop
    dsimp only
    rw [seqCIv_eq_true, seqCIv_eq_true, seqCIv_eq_true, seqCIv_eq_true]
    simp only [Bool.and_self, ↓reduceIte]
    have hd1 : (0 : ℤ) < 2 * (k : ℤ) + 2 := by omega
    have hd2 : (0 : ℤ) < 2 * (k : ℤ) + 4 := by omega
    let fac1 : CIv := ⟨ratIv (2 * (k : ℤ) + 1) (2 * (k : ℤ) + 2),
        ivScale tau 1 (2 * (k : ℤ) + 2)⟩
    let fac2 : CIv := ⟨ratIv (2 * (k : ℤ) + 3) (2 * (k : ℤ) + 4),
        ivScale tau 1 (2 * (k : ℤ) + 4)⟩
    have hfac1 : fac1.mem ((p + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) := by
      have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hre : (((p + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)).re) =
          (((2 * (k : ℤ) + 1 : ℤ) : ℝ) / ((2 * (k : ℤ) + 2 : ℤ) : ℝ)) := by
        dsimp [p]
        have h1 : (((k + 1 : ℕ) : ℂ)) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.div_ofReal_re]
        simp; push_cast; field_simp [hk1ne]; ring
      have him : (((p + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)).im) =
          τ * ((1 : ℤ) : ℝ) / ((2 * (k : ℤ) + 2 : ℤ) : ℝ) := by
        dsimp [p]
        have h1 : (((k + 1 : ℕ) : ℂ)) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.div_ofReal_im]
        simp; push_cast; field_simp [hk1ne]
      refine ⟨?_, ?_⟩
      · rw [hre]; exact ratIv_mem _ _ hd1
      · rw [him, mul_div_assoc]; exact ivScale_mem htau zero_le_one hd1
    have hfac2 : fac2.mem ((p + (k : ℂ) + 1) / ((k + 2 : ℕ) : ℂ)) := by
      have hk2ne : (k : ℝ) + 2 ≠ 0 := by positivity
      have hre : (((p + (k : ℂ) + 1) / ((k + 2 : ℕ) : ℂ)).re) =
          (((2 * (k : ℤ) + 3 : ℤ) : ℝ) / ((2 * (k : ℤ) + 4 : ℤ) : ℝ)) := by
        dsimp [p]
        have h1 : (((k + 2 : ℕ) : ℂ)) = (((k + 2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.div_ofReal_re]
        simp; push_cast; field_simp [hk2ne]; ring
      have him : (((p + (k : ℂ) + 1) / ((k + 2 : ℕ) : ℂ)).im) =
          τ * ((1 : ℤ) : ℝ) / ((2 * (k : ℤ) + 4 : ℤ) : ℝ) := by
        dsimp [p]
        have h1 : (((k + 2 : ℕ) : ℂ)) = (((k + 2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.div_ofReal_im]
        simp; push_cast; field_simp [hk2ne]; ring
      refine ⟨?_, ?_⟩
      · rw [hre]; exact ratIv_mem _ _ hd2
      · rw [him, mul_div_assoc]; exact ivScale_mem htau zero_le_one hd2
    have htF' : (civMul tF (civScale (civMul fac1 fac1) znum zden)).mem (termF p z (k + 1)) := by
      rw [termF_succ, sq]
      exact civMul_mem htF (civScale_mem (civMul_mem hfac1 hfac1) hzn hzd)
    have hsF' : (civAdd sF (civMul tF (civScale (civMul fac1 fac1) znum zden))).mem
        (∑ i ∈ Finset.range (k + 1 + 1), termF p z i) := by
      rw [Finset.sum_range_succ]
      exact civAdd_mem hsF htF'
    have htG' : (civMul tG (civScale (civMul fac2 fac1) znum zden)).mem (termG p z (k + 1)) := by
      rw [termG_succ]
      exact civMul_mem htG (civScale_mem (civMul_mem hfac2 hfac1) hzn hzd)
    have hsG' : (civAdd sG (civMul tG (civScale (civMul fac2 fac1) znum zden))).mem
        (∑ i ∈ Finset.range (k + 1 + 1), termG p z i) := by
      rw [Finset.sum_range_succ]
      exact civAdd_mem hsG htG'
    have hrec := ih (k + 1) _ _ _ _ htF' hsF' htG' hsG'
    have hidx : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [hidx] at hrec
    exact hrec

lemma evalFG_mem {znum zden : ℤ} (hzn : 0 ≤ znum) (hzlt : znum < zden)
    {tau : Iv} {τ : ℝ} (htau : tau.mem τ) (hτ : 1 + τ ^ 2 ≤ 25 / 4) {N : ℕ} (hN : 1 ≤ N) :
    let z : ℝ := (znum : ℝ) / (zden : ℝ)
    let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
    (evalFG znum zden tau N).1.mem (₂F₁ p p 1 (z : ℂ)) ∧
    (evalFG znum zden tau N).2.mem (₂F₁ (1 + p) p 2 (z : ℂ)) := by
  intro z p
  have hzd : 0 < zden := by omega
  have hzdR : (0 : ℝ) < (zden : ℝ) := by exact_mod_cast hzd
  have hz0 : 0 ≤ z := div_nonneg (by exact_mod_cast hzn) hzdR.le
  have hz1 : z < 1 := (div_lt_one hzdR).2 (by exact_mod_cast hzlt)
  let one : CIv := ⟨⟨S, S⟩, ⟨0, 0⟩⟩
  have honeF : one.mem (termF p z 0) := by
    rw [termF_zero]; constructor <;> constructor <;> simp [one]
  have honeSF : one.mem (∑ i ∈ Finset.range 1, termF p z i) := by
    simpa using honeF
  have honeG : one.mem (termG p z 0) := by
    rw [termG_zero]; constructor <;> constructor <;> simp [one]
  have honeSG : one.mem (∑ i ∈ Finset.range 1, termG p z i) := by
    simpa using honeG
  have hloop := evalFGLoop_mem hzn hzd htau (N - 1) 0 one one one one honeF honeSF honeG honeSG
  have hlen : 0 + (N - 1) + 1 = N := by omega
  rw [hlen] at hloop
  have htailF := hyp_F_p_tail_bound hτ hz0 hz1 N
  have htailG := hyp_G_p_tail_bound hτ hz0 hz1 N
  have hd_pos : 0 < zden - znum := by omega
  have hdenF_pos : (0 : ℤ) < 16 * zden ^ N * (zden - znum) := by positivity
  have hdenG_pos : (0 : ℤ) < 4 * zden ^ N * (zden - znum) := by positivity
  have htbF : (25 / 16 : ℝ) * z ^ N / (1 - z) * (S : ℝ) ≤
      ((ceDiv (25 * znum ^ N * zden * S) (16 * zden ^ N * (zden - znum)) : ℤ) : ℝ) := by
    have hce := le_ceDiv (25 * znum ^ N * zden * S) (16 * zden ^ N * (zden - znum)) hdenF_pos
    have heq : (25 / 16 : ℝ) * z ^ N / (1 - z) * (S : ℝ) =
        ((25 * znum ^ N * zden * S : ℤ) : ℝ) / ((16 * zden ^ N * (zden - znum) : ℤ) : ℝ) := by
      dsimp [z]
      rw [div_pow]
      push_cast
      have hne1 : (zden : ℝ) ≠ 0 := hzdR.ne'
      have hne2 : (zden : ℝ) - (znum : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      field_simp [hne1, hne2]
    rw [heq]; exact hce
  have htbG : (5 / 4 : ℝ) * z ^ N / (1 - z) * (S : ℝ) ≤
      ((ceDiv (5 * znum ^ N * zden * S) (4 * zden ^ N * (zden - znum)) : ℤ) : ℝ) := by
    have hce := le_ceDiv (5 * znum ^ N * zden * S) (4 * zden ^ N * (zden - znum)) hdenG_pos
    have heq : (5 / 4 : ℝ) * z ^ N / (1 - z) * (S : ℝ) =
        ((5 * znum ^ N * zden * S : ℤ) : ℝ) / ((4 * zden ^ N * (zden - znum) : ℤ) : ℝ) := by
      dsimp [z]
      rw [div_pow]
      push_cast
      have hne1 : (zden : ℝ) ≠ 0 := hzdR.ne'
      have hne2 : (zden : ℝ) - (znum : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      field_simp [hne1, hne2]
    rw [heq]; exact hce
  have hreF := (abs_re_le_norm _).trans htailF
  have himF := (abs_im_le_norm _).trans htailF
  have hreG := (abs_re_le_norm _).trans htailG
  have himG := (abs_im_le_norm _).trans htailG
  rw [Complex.sub_re, abs_le] at hreF hreG
  rw [Complex.sub_im, abs_le] at himF himG
  unfold evalFG
  dsimp only
  constructor
  · constructor
    · constructor <;> push_cast <;> nlinarith [hloop.1.1.1, hloop.1.1.2, hreF.1, hreF.2, htbF, S_pos]
    · constructor <;> push_cast <;> nlinarith [hloop.1.2.1, hloop.1.2.2, himF.1, himF.2, htbF, S_pos]
  · constructor
    · constructor <;> push_cast <;> nlinarith [hloop.2.1.1, hloop.2.1.2, hreG.1, hreG.2, htbG, S_pos]
    · constructor <;> push_cast <;> nlinarith [hloop.2.2.1, hloop.2.2.2, himG.1, himG.2, htbG, S_pos]

lemma evalQLoop_mem {znum zden : ℤ} (hzn : 0 ≤ znum) (hzd : 0 < zden)
    {q : Iv} {r : ℝ} (hq : q.mem r) :
    ∀ (n k : ℕ) (tD sD tN sN : Iv),
      let z : ℝ := (znum : ℝ) / (zden : ℝ)
      tD.mem (termF (r : ℂ) z k).re →
      sD.mem (∑ i ∈ Finset.range (k + 1), (termF (r : ℂ) z i).re) →
      tN.mem (termG (r : ℂ) z k).re →
      sN.mem (∑ i ∈ Finset.range (k + 1), (termG (r : ℂ) z i).re) →
      (evalQLoop znum zden q n k tD sD tN sN).1.mem
        (∑ i ∈ Finset.range (k + n + 1), (termF (r : ℂ) z i).re) ∧
      (evalQLoop znum zden q n k tD sD tN sN).2.mem
        (∑ i ∈ Finset.range (k + n + 1), (termG (r : ℂ) z i).re) := by
  intro n
  induction n with
  | zero =>
    intro k tD sD tN sN z _ hsD _ hsN
    simpa [evalQLoop] using ⟨hsD, hsN⟩
  | succ n ih =>
    intro k tD sD tN sN z htD hsD htN hsN
    unfold evalQLoop
    dsimp only
    rw [seqIv_eq_true, seqIv_eq_true, seqIv_eq_true, seqIv_eq_true]
    simp only [Bool.and_self, ↓reduceIte]
    have hk1 : (0 : ℤ) < (k : ℤ) + 1 := by omega
    have hk2 : (0 : ℤ) < (k : ℤ) + 2 := by omega
    have hq_k : (⟨q.lo + (k : ℤ) * S, q.hi + (k : ℤ) * S⟩ : Iv).mem (r + (k : ℝ)) := by
      constructor <;> push_cast <;> linarith [hq.1, hq.2]
    have hq_k1 : (⟨q.lo + ((k : ℤ) + 1) * S, q.hi + ((k : ℤ) + 1) * S⟩ : Iv).mem (r + (k : ℝ) + 1) := by
      constructor <;> push_cast <;> linarith [hq.1, hq.2]
    let f1 := ivScale ⟨q.lo + (k : ℤ) * S, q.hi + (k : ℤ) * S⟩ 1 ((k : ℤ) + 1)
    let f2 := ivScale ⟨q.lo + ((k : ℤ) + 1) * S, q.hi + ((k : ℤ) + 1) * S⟩ 1 ((k : ℤ) + 2)
    have hf1 : f1.mem ((r + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
      have h := ivScale_mem hq_k zero_le_one hk1
      have heq : (r + (k : ℝ)) * (((1 : ℤ) : ℝ) / (((k : ℤ) + 1 : ℤ) : ℝ)) =
          (r + (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq] at h
    have hf2 : f2.mem ((r + (k : ℝ) + 1) / ((k + 2 : ℕ) : ℝ)) := by
      have h := ivScale_mem hq_k1 zero_le_one hk2
      have heq : (r + (k : ℝ) + 1) * (((1 : ℤ) : ℝ) / (((k : ℤ) + 2 : ℤ) : ℝ)) =
          (r + (k : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq] at h
    have htD' : (ivScale (ivMul tD (ivMul f1 f1)) znum zden).mem (termF (r : ℂ) z (k + 1)).re := by
      rw [termF_succ]
      have hfac : (((r : ℂ) + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) ^ 2 * (z : ℂ) =
          ((((r + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) ^ 2 * z : ℝ) : ℂ) := by push_cast; rfl
      rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sq,
        ← mul_assoc]
      exact ivScale_mem (ivMul_mem htD (ivMul_mem hf1 hf1)) hzn hzd
    have hsD' : (ivAdd sD (ivScale (ivMul tD (ivMul f1 f1)) znum zden)).mem
        (∑ i ∈ Finset.range (k + 1 + 1), (termF (r : ℂ) z i).re) := by
      rw [Finset.sum_range_succ]
      exact ivAdd_mem hsD htD'
    have htN' : (ivScale (ivMul tN (ivMul f2 f1)) znum zden).mem (termG (r : ℂ) z (k + 1)).re := by
      rw [termG_succ]
      have hfac : (((r : ℂ) + (k : ℂ) + 1) / ((k + 2 : ℕ) : ℂ)) *
          (((r : ℂ) + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) * (z : ℂ) =
          ((((r + (k : ℝ) + 1) / ((k + 2 : ℕ) : ℝ)) * ((r + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) * z : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← mul_assoc]
      exact ivScale_mem (ivMul_mem htN (ivMul_mem hf2 hf1)) hzn hzd
    have hsN' : (ivAdd sN (ivScale (ivMul tN (ivMul f2 f1)) znum zden)).mem
        (∑ i ∈ Finset.range (k + 1 + 1), (termG (r : ℂ) z i).re) := by
      rw [Finset.sum_range_succ]
      exact ivAdd_mem hsN htN'
    have hrec := ih (k + 1) _ _ _ _ htD' hsD' htN' hsN'
    have hidx : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [hidx] at hrec
    exact hrec

lemma evalQ_mem {znum zden : ℤ} (hzn : 0 ≤ znum) (hzlt : znum < zden)
    {q : Iv} {r : ℝ} (hq : q.mem r) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) {N : ℕ} (hN : 1 ≤ N) :
    let z : ℝ := (znum : ℝ) / (zden : ℝ)
    (evalQ znum zden q N).1.mem (₂F₁ (r : ℂ) (r : ℂ) 1 (z : ℂ)).re ∧
    (evalQ znum zden q N).2.mem (₂F₁ (1 + (r : ℂ)) (r : ℂ) 2 (z : ℂ)).re := by
  intro z
  have hzd : 0 < zden := by omega
  have hzdR : (0 : ℝ) < (zden : ℝ) := by exact_mod_cast hzd
  have hz0 : 0 ≤ z := div_nonneg (by exact_mod_cast hzn) hzdR.le
  have hz1 : z < 1 := (div_lt_one hzdR).2 (by exact_mod_cast hzlt)
  let one : Iv := ⟨S, S⟩
  have honeD : one.mem (termF (r : ℂ) z 0).re := by
    rw [termF_zero]; constructor <;> simp [one]
  have honeSD : one.mem (∑ i ∈ Finset.range 1, (termF (r : ℂ) z i).re) := by simpa using honeD
  have honeN : one.mem (termG (r : ℂ) z 0).re := by
    rw [termG_zero]; constructor <;> simp [one]
  have honeSN : one.mem (∑ i ∈ Finset.range 1, (termG (r : ℂ) z i).re) := by simpa using honeN
  have hloop := evalQLoop_mem hzn hzd hq (N - 1) 0 one one one one honeD honeSD honeN honeSN
  have hlen : 0 + (N - 1) + 1 = N := by omega
  rw [hlen] at hloop
  have htF := hyp_F_real_tail_bounds hr0 hr2 hz0 hz1 N
  have htG := hyp_G_real_tail_bounds hr0 hr2 hz0 hz1 N
  have hd_pos : 0 < zden - znum := by omega
  let d := zden - znum
  let num := (znum ^ N) * ((N + 1 : ℤ) ^ 2 * d ^ 2 + (2 * N + 3 : ℤ) * znum * d + 2 * znum ^ 2) * zden
  let den := (zden ^ N) * d ^ 3
  have hden_pos : (0 : ℤ) < den := by dsimp [den, d]; positivity
  have htb : z ^ N * ((N + 1 : ℝ) ^ 2 * (1 - z) ^ 2 + (2 * N + 3 : ℝ) * z * (1 - z) + 2 * z ^ 2) /
      (1 - z) ^ 3 * (S : ℝ) ≤ ((ceDiv (num * S) den : ℤ) : ℝ) := by
    have hce := le_ceDiv (num * S) den hden_pos
    have heq : z ^ N * ((N + 1 : ℝ) ^ 2 * (1 - z) ^ 2 + (2 * N + 3 : ℝ) * z * (1 - z) + 2 * z ^ 2) /
        (1 - z) ^ 3 * (S : ℝ) = ((num * S : ℤ) : ℝ) / (den : ℝ) := by
      dsimp [z, num, den, d]
      rw [div_pow]
      push_cast
      have hne1 : (zden : ℝ) ≠ 0 := hzdR.ne'
      have hne2 : (zden : ℝ) - (znum : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      field_simp [hne1, hne2]
    rw [heq]; exact hce
  unfold evalQ
  dsimp only
  constructor
  · constructor
    · nlinarith [hloop.1.1, htF.1, S_pos]
    · push_cast; nlinarith [hloop.1.2, htF.2, htb, S_pos]
  · constructor
    · nlinarith [hloop.2.1, htG.1, S_pos]
    · push_cast; nlinarith [hloop.2.2, htG.2, htb, S_pos]

/-!
#### Certified checker functions and kernel `decide` proofs
-/

def checkCoverEntry (a b : ℤ) (Np Nq : ℕ) (rlo rhi : ℤ) : Bool :=
  let tau : Iv := ⟨flDiv (a * S) 400, ceDiv (b * S) 400⟩
  let t2 := ivMul tau tau
  let sqrtOk := decide (0 ≤ rlo) && decide (rlo * rlo ≤ (2 * S + t2.lo) * S) &&
                decide ((2 * S + t2.hi) * S ≤ rhi * rhi) && decide (0 ≤ rhi)
  let q : Iv := ⟨flDiv (S + rlo) 2, ceDiv (S + rhi) 2⟩
  let (sF, sG) := evalFG 4 5 tau Np
  let (Dq, Nq_iv) := evalQ 4 5 q Nq
  let Wre := ivAdd (ivMul sG.re Dq) (ivMul Nq_iv sF.re)
  let Wim := ivAdd (ivMul sG.im Dq) (ivMul Nq_iv sF.im)
  sqrtOk && (decide (0 < Wre.lo) || decide (0 < Wim.lo))

def coverPart1 : List (ℤ × ℤ × ℕ × ℕ × ℤ × ℤ) :=
  [(0, 455, 20, 28, 1518500249, 1948747124),
   (455, 575, 20, 28, 1948747122, 2165236064),
   (575, 644, 20, 28, 2165236063, 2300941296),
   (644, 688, 20, 28, 2300941293, 2390950856),
   (688, 717, 20, 28, 2390950854, 2451580033),
   (717, 738, 20, 28, 2451580031, 2496080255),
   (738, 754, 20, 28, 2496080253, 2530302853),
   (754, 777, 36, 44, 2530302851, 2579955220),
   (777, 792, 28, 36, 2579955217, 2612614874),
   (792, 804, 28, 36, 2612614872, 2638893932)]

def coverPart2 : List (ℤ × ℤ × ℕ × ℕ × ℤ × ℤ) :=
  [(804, 814, 28, 36, 2638893930, 2660892777),
   (814, 822, 28, 36, 2660892775, 2678555460),
   (822, 828, 28, 36, 2678555458, 2691838845),
   (828, 833, 28, 36, 2691838843, 2702931779),
   (833, 838, 28, 36, 2702931777, 2714045748),
   (838, 842, 28, 36, 2714045746, 2722951895),
   (842, 845, 28, 36, 2722951893, 2729640155),
   (845, 848, 28, 36, 2729640153, 2736335766),
   (848, 852, 36, 44, 2736335764, 2745274593),
   (852, 854, 28, 36, 2745274591, 2749748832)]

def coverPart3 : List (ℤ × ℤ × ℕ × ℕ × ℤ × ℤ) :=
  [(854, 857, 36, 44, 2749748830, 2756466180),
   (857, 859, 36, 44, 2756466178, 2760948383),
   (859, 861, 36, 44, 2760948381, 2765433742),
   (861, 863, 36, 44, 2765433740, 2769922245),
   (863, 865, 44, 54, 2769922243, 2774413874),
   (865, 866, 36, 44, 2774413872, 2776660857),
   (866, 867, 36, 44, 2776660854, 2778908616),
   (867, 868, 36, 44, 2778908614, 2781157150),
   (868, 869, 36, 44, 2781157147, 2783406455),
   (869, 870, 36, 44, 2783406452, 2785656531)]

lemma coverPart1_ok :
    coverPart1.all (fun e => checkCoverEntry e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) = true := by
  decide

lemma coverPart2_ok :
    coverPart2.all (fun e => checkCoverEntry e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) = true := by
  decide

lemma coverPart3_ok :
    coverPart3.all (fun e => checkCoverEntry e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) = true := by
  decide

def checkDenoms : Bool :=
  let tau : Iv := ⟨flDiv (864 * S) 400, ceDiv (870 * S) 400⟩
  let (sFa, _) := evalFG 3 5 tau 25
  let (sFb, _) := evalFG 5 7 tau 35
  decide (0 < sFa.re.lo) && decide (sFb.im.hi < 0)

lemma denoms_ok : checkDenoms = true := by decide

def checkEndpoint (num rlo rhi : ℤ) (wantPos : Bool) : Bool :=
  let tau : Iv := ⟨flDiv (num * S) 400, ceDiv (num * S) 400⟩
  let t2 := ivMul tau tau
  let sqrtOk := decide (0 ≤ rlo) && decide (rlo * rlo ≤ (2 * S + t2.lo) * S) &&
                decide ((2 * S + t2.hi) * S ≤ rhi * rhi) && decide (0 ≤ rhi)
  let q : Iv := ⟨flDiv (S + rlo) 2, ceDiv (S + rhi) 2⟩
  let (sFa, sGa) := evalFG 3 5 tau 25
  let (sFb, sGb) := evalFG 5 7 tau 35
  let (Dqa, Nqa) := evalQ 3 5 q 32
  let (Dqb, Nqb) := evalQ 5 7 q 42
  let dena := ivAdd (ivMul sFa.re sFa.re) (ivMul sFa.im sFa.im)
  let denb := ivAdd (ivMul sFb.re sFb.re) (ivMul sFb.im sFb.im)
  let numa := ivAdd (ivMul sGa.re sFa.re) (ivMul sGa.im sFa.im)
  let numb := ivAdd (ivMul sGb.re sFb.re) (ivMul sGb.im sFb.im)
  let denOk := decide (0 < dena.lo) && decide (0 < denb.lo) && decide (0 < Dqa.lo) && decide (0 < Dqb.lo)
  let Qpa := ivDivPos numa dena
  let Qpb := ivDivPos numb denb
  let Qqa := ivDivPos Nqa Dqa
  let Qqb := ivDivPos Nqb Dqb
  let val := ivAdd (ivScale (ivAdd Qpa Qqa) 3 2) (ivScale (ivAdd Qpb Qqb) 5 2)
  sqrtOk && denOk && (if wantPos then decide (0 < val.lo) else decide (val.hi < 0))

lemma endpoint_lo_ok : checkEndpoint 864 2772167667 2772167669 false = true := by decide
lemma endpoint_hi_ok : checkEndpoint 870 2785656529 2785656531 true = true := by decide

/-!
#### Soundness of the three checkers and final disproof
-/

lemma q_mem_of_sqrt_check {tau : Iv} {τ : ℝ} (htau : tau.mem τ) {rlo rhi : ℤ}
    (hrlo0 : 0 ≤ rlo) (hrhi0 : 0 ≤ rhi)
    (hlo : rlo * rlo ≤ (2 * S + (ivMul tau tau).lo) * S)
    (hhi : (2 * S + (ivMul tau tau).hi) * S ≤ rhi * rhi) :
    (⟨flDiv (S + rlo) 2, ceDiv (S + rhi) 2⟩ : Iv).mem ((1 + Real.sqrt (2 + τ ^ 2)) / 2) := by
  have ht2 := ivMul_mem htau htau
  rw [← sq] at ht2
  have h1 : ((rlo : ℝ) / (S : ℝ)) ≤ Real.sqrt (2 + τ ^ 2) := by
    rw [Real.le_sqrt (div_nonneg (by exact_mod_cast hrlo0) S_pos.le) (by positivity)]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos S_pos)]
    have hloR : (rlo : ℝ) * (rlo : ℝ) ≤ (2 * (S : ℝ) + ((ivMul tau tau).lo : ℝ)) * (S : ℝ) := by
      exact_mod_cast hlo
    nlinarith [ht2.1, S_pos]
  have h2 : Real.sqrt (2 + τ ^ 2) ≤ ((rhi : ℝ) / (S : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (by exact_mod_cast hrhi0) S_pos.le, ?_⟩
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos S_pos)]
    have hhiR : (2 * (S : ℝ) + ((ivMul tau tau).hi : ℝ)) * (S : ℝ) ≤ (rhi : ℝ) * (rhi : ℝ) := by
      exact_mod_cast hhi
    nlinarith [ht2.2, S_pos]
  constructor
  · have hfl := flDiv_le (S + rlo) 2 (by norm_num)
    push_cast at hfl
    have hmul : (rlo : ℝ) ≤ Real.sqrt (2 + τ ^ 2) * (S : ℝ) := (div_le_iff₀ S_pos).1 h1
    linarith
  · have hce := le_ceDiv (S + rhi) 2 (by norm_num)
    push_cast at hce
    have hmul : Real.sqrt (2 + τ ^ 2) * (S : ℝ) ≤ (rhi : ℝ) := (le_div_iff₀ S_pos).1 h2
    linarith

lemma checkCoverEntry_sound {a b : ℤ} {Np Nq : ℕ} {rlo rhi : ℤ}
    (hNp : 1 ≤ Np) (hNq : 1 ≤ Nq)
    (hok : checkCoverEntry a b Np Nq rlo rhi = true)
    {τ : ℝ} (hτ1 : (a : ℝ) / 400 ≤ τ) (hτ2 : τ ≤ (b : ℝ) / 400)
    (hτ0 : 0 ≤ τ) (hτ_max : τ ≤ 870 / 400) :
    let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
    let q : ℝ := (1 + Real.sqrt (2 + τ ^ 2)) / 2
    ₂F₁ (1 + p) p 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ (q : ℂ) (q : ℂ) 1 ((4 / 5 : ℝ) : ℂ) +
      ₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ p p 1 ((4 / 5 : ℝ) : ℂ) ≠ 0 := by
  intro p q
  unfold checkCoverEntry at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hrlo0, hlo⟩, hhi⟩, hrhi0⟩, hpos⟩
  let tau : Iv := ⟨flDiv (a * S) 400, ceDiv (b * S) 400⟩
  have htau : tau.mem τ := by
    constructor
    · have hfl := flDiv_le (a * S) 400 (by norm_num)
      push_cast at hfl
      nlinarith [S_pos]
    · have hce := le_ceDiv (b * S) 400 (by norm_num)
      push_cast at hce
      nlinarith [S_pos]
  have hτ_sq : 1 + τ ^ 2 ≤ 25 / 4 := by nlinarith
  have hq_mem := q_mem_of_sqrt_check htau hrlo0 hrhi0 hlo hhi
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ 2 := by
    dsimp [q]
    have hsq : Real.sqrt (2 + τ ^ 2) ≤ 3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith⟩
    linarith
  have hFG := evalFG_mem (znum := 4) (zden := 5) (by norm_num) (by norm_num) htau hτ_sq hNp
  have hQ := evalQ_mem (znum := 4) (zden := 5) (by norm_num) (by norm_num) hq_mem hq0 hq2 hNq
  have hz45 : (((4 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)) = (4 / 5 : ℝ) := by norm_num
  dsimp only at hFG hQ
  rw [hz45] at hFG hQ
  have hq_im1 := (hyp_F_real_ge_one hq0 (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)).1
  have hq_im2 := (hyp_G_real_ge_one hq0 (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)).1
  set W : ℂ := ₂F₁ (1 + p) p 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ (q : ℂ) (q : ℂ) 1 ((4 / 5 : ℝ) : ℂ) +
      ₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ p p 1 ((4 / 5 : ℝ) : ℂ)
  have hWre_eq : W.re = (₂F₁ (1 + p) p 2 ((4 / 5 : ℝ) : ℂ)).re * (₂F₁ (q : ℂ) (q : ℂ) 1 ((4 / 5 : ℝ) : ℂ)).re +
      (₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((4 / 5 : ℝ) : ℂ)).re * (₂F₁ p p 1 ((4 / 5 : ℝ) : ℂ)).re := by
    rw [show W = _ from rfl, Complex.add_re, Complex.mul_re, Complex.mul_re, hq_im1, hq_im2]
    ring
  have hWim_eq : W.im = (₂F₁ (1 + p) p 2 ((4 / 5 : ℝ) : ℂ)).im * (₂F₁ (q : ℂ) (q : ℂ) 1 ((4 / 5 : ℝ) : ℂ)).re +
      (₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((4 / 5 : ℝ) : ℂ)).re * (₂F₁ p p 1 ((4 / 5 : ℝ) : ℂ)).im := by
    rw [show W = _ from rfl, Complex.add_im, Complex.mul_im, Complex.mul_im, hq_im1, hq_im2]
    ring
  have hWre_mem := ivAdd_mem (ivMul_mem hFG.2.1 hQ.1) (ivMul_mem hQ.2 hFG.1.1)
  have hWim_mem := ivAdd_mem (ivMul_mem hFG.2.2 hQ.1) (ivMul_mem hQ.2 hFG.1.2)
  rw [← hWre_eq] at hWre_mem
  rw [← hWim_eq] at hWim_mem
  intro hzero
  rcases hpos with hre_pos | him_pos
  · have h1 : (0 : ℝ) < W.re * (S : ℝ) := lt_of_lt_of_le (by exact_mod_cast hre_pos) hWre_mem.1
    rw [hzero, Complex.zero_re, zero_mul] at h1
    exact lt_irrefl 0 h1
  · have h1 : (0 : ℝ) < W.im * (S : ℝ) := lt_of_lt_of_le (by exact_mod_cast him_pos) hWim_mem.1
    rw [hzero, Complex.zero_im, zero_mul] at h1
    exact lt_irrefl 0 h1

lemma cover_list_sound (L : List (ℤ × ℤ × ℕ × ℕ × ℤ × ℤ))
    (hall : L.all (fun e => checkCoverEntry e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) = true)
    (e : ℤ × ℤ × ℕ × ℕ × ℤ × ℤ) (he : e ∈ L)
    (hNp : 1 ≤ e.2.2.1) (hNq : 1 ≤ e.2.2.2.1)
    {τ : ℝ} (hτ1 : (e.1 : ℝ) / 400 ≤ τ) (hτ2 : τ ≤ (e.2.1 : ℝ) / 400)
    (hτ0 : 0 ≤ τ) (hτ_max : τ ≤ 870 / 400) :
    let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
    let q : ℝ := (1 + Real.sqrt (2 + τ ^ 2)) / 2
    ₂F₁ (1 + p) p 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ (q : ℂ) (q : ℂ) 1 ((4 / 5 : ℝ) : ℂ) +
      ₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ p p 1 ((4 / 5 : ℝ) : ℂ) ≠ 0 := by
  have hok := List.all_eq_true.1 hall e he
  exact checkCoverEntry_sound hNp hNq hok hτ1 hτ2 hτ0 hτ_max

lemma cover_all_sound {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ_max : τ ≤ 870 / 400) :
    let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
    let q : ℝ := (1 + Real.sqrt (2 + τ ^ 2)) / 2
    ₂F₁ (1 + p) p 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ (q : ℂ) (q : ℂ) 1 ((4 / 5 : ℝ) : ℂ) +
      ₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((4 / 5 : ℝ) : ℂ) * ₂F₁ p p 1 ((4 / 5 : ℝ) : ℂ) ≠ 0 := by
  let allL := coverPart1 ++ coverPart2 ++ coverPart3
  have hall : allL.all (fun e => checkCoverEntry e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) = true := by
    simp only [allL, List.all_append, coverPart1_ok, coverPart2_ok, coverPart3_ok, Bool.and_self]
  have hfind : ∃ e ∈ allL, 1 ≤ e.2.2.1 ∧ 1 ≤ e.2.2.2.1 ∧ (e.1 : ℝ) / 400 ≤ τ ∧ τ ≤ (e.2.1 : ℝ) / 400 := by
    -- Find integer k = floor(400 * τ) in [0, 870], or walk through the contiguous list!
    have hwalk : ∀ (L : List (ℤ × ℤ × ℕ × ℕ × ℤ × ℤ)) (lo hi : ℤ),
        (L.foldl (fun (acc : Bool × ℤ) e => (acc.1 && decide (acc.2 = e.1) && decide (1 ≤ e.2.2.1) && decide (1 ≤ e.2.2.2.1), e.2.1)) (true, lo)) = (true, hi) →
        (lo : ℝ) / 400 ≤ τ → τ ≤ (hi : ℝ) / 400 → (L ≠ [] ∨ (lo : ℝ) / 400 < τ) →
        ∃ e ∈ L, 1 ≤ e.2.2.1 ∧ 1 ≤ e.2.2.2.1 ∧ (e.1 : ℝ) / 400 ≤ τ ∧ τ ≤ (e.2.1 : ℝ) / 400 := by
      intro L
      induction L with
      | nil =>
        intro lo hi hfold _ h2 hne
        simp only [List.foldl_nil, Prod.mk.injEq, true_and] at hfold
        rcases hne with hne | hlt
        · exact absurd rfl hne
        · rw [hfold] at hlt; linarith
      | cons hd tl ih =>
        intro lo hi hfold h1 h2 _
        simp only [List.foldl_cons, Bool.true_and] at hfold
        have hfalse_fold : ∀ (M : List (ℤ × ℤ × ℕ × ℕ × ℤ × ℤ)) (x : ℤ),
            (M.foldl (fun (acc : Bool × ℤ) e => (acc.1 && decide (acc.2 = e.1) && decide (1 ≤ e.2.2.1) && decide (1 ≤ e.2.2.2.1), e.2.1)) (false, x)).1 = false := by
          intro M; induction M with
          | nil => intro x; rfl
          | cons m ms ihm => intro x; simp [List.foldl_cons, ihm]
        have hok_head : (decide (lo = hd.1) && decide (1 ≤ hd.2.2.1) && decide (1 ≤ hd.2.2.2.1)) = true := by
          by_contra hfalse
          have hff : (decide (lo = hd.1) && decide (1 ≤ hd.2.2.1) && decide (1 ≤ hd.2.2.2.1)) = false :=
            Bool.eq_false_iff.2 hfalse
          rw [hff] at hfold
          have hbad := congrArg Prod.fst hfold
          rw [hfalse_fold] at hbad
          cases hbad
        by_cases hstep : τ ≤ (hd.2.1 : ℝ) / 400
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_head
          rcases hok_head with ⟨⟨hlo_eq, hNp⟩, hNq⟩
          exact ⟨hd, List.mem_cons_self, hNp, hNq, by rw [← hlo_eq]; exact h1, hstep⟩
        · push Not at hstep
          rw [hok_head] at hfold
          obtain ⟨e, he, hNp, hNq, he1, he2⟩ := ih hd.2.1 hi hfold hstep.le h2 (Or.inr hstep)
          exact ⟨e, List.mem_cons_of_mem _ he, hNp, hNq, he1, he2⟩
    have hcontig : allL.foldl (fun (acc : Bool × ℤ) e => (acc.1 && decide (acc.2 = e.1) && decide (1 ≤ e.2.2.1) && decide (1 ≤ e.2.2.2.1), e.2.1)) (true, 0) = (true, 870) := by
      decide
    exact hwalk allL 0 870 hcontig (by simpa using hτ0) (by simpa using hτ_max) (Or.inl (by decide))
  obtain ⟨e, he, hNp, hNq, he1, he2⟩ := hfind
  exact cover_list_sound allL hall e he hNp hNq he1 he2 hτ0 hτ_max

lemma denoms_nonzero_on_interval_gen {sFa sFb : CIv}
    (h1_ok : 0 < sFa.re.lo) (h2_ok : sFb.im.hi < 0)
    {τ : ℝ} (hFa : sFa.mem (₂F₁ ((1 + Complex.I * (τ : ℂ)) / 2) ((1 + Complex.I * (τ : ℂ)) / 2) 1 ((3 / 5 : ℝ) : ℂ)))
    (hFb : sFb.mem (₂F₁ ((1 + Complex.I * (τ : ℂ)) / 2) ((1 + Complex.I * (τ : ℂ)) / 2) 1 ((5 / 7 : ℝ) : ℂ))) :
    let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
    ₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ) ≠ 0 ∧ ₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ) ≠ 0 := by
  intro p
  constructor
  · intro hz
    have hpos : (0 : ℝ) < (₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ)).re * (S : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast h1_ok) hFa.1.1
    rw [hz, Complex.zero_re, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · intro hz
    have hneg : (₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ)).im * (S : ℝ) < 0 :=
      lt_of_le_of_lt hFb.2.2 (by exact_mod_cast h2_ok)
    rw [hz, Complex.zero_im, zero_mul] at hneg
    exact lt_irrefl 0 hneg

lemma denoms_nonzero_on_interval {τ : ℝ} (h1 : 864 / 400 ≤ τ) (h2 : τ ≤ 870 / 400) :
    let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
    ₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ) ≠ 0 ∧ ₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ) ≠ 0 := by
  have hok := denoms_ok
  unfold checkDenoms at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  let tau : Iv := ⟨flDiv (864 * S) 400, ceDiv (870 * S) 400⟩
  have htau : tau.mem τ := by
    constructor
    · have hfl := flDiv_le (864 * S) 400 (by norm_num); push_cast at hfl; nlinarith [S_pos]
    · have hce := le_ceDiv (870 * S) 400 (by norm_num); push_cast at hce; nlinarith [S_pos]
  have hτ_sq : 1 + τ ^ 2 ≤ 25 / 4 := by nlinarith
  have hz35 : (((3 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)) = 3 / 5 := by norm_num
  have hz57 : (((5 : ℤ) : ℝ) / ((7 : ℤ) : ℝ)) = 5 / 7 := by norm_num
  have hFa := (evalFG_mem (znum := 3) (zden := 5) (by norm_num) (by norm_num) htau hτ_sq (by norm_num : 1 ≤ 25)).1
  have hFb := (evalFG_mem (znum := 5) (zden := 7) (by norm_num) (by norm_num) htau hτ_sq (by norm_num : 1 ≤ 35)).1
  rw [hz35] at hFa
  rw [hz57] at hFb
  exact denoms_nonzero_on_interval_gen hok.1 hok.2 hFa hFb

lemma checkEndpoint_sound {num rlo rhi : ℤ} {wantPos : Bool}
    (hok : checkEndpoint num rlo rhi wantPos = true)
    (hnum_lo : 0 ≤ num) (hnum_hi : num ≤ 870) :
    let τ : ℝ := (num : ℝ) / 400
    let c : ℝ := Real.sqrt (1 + τ ^ 2) / 2
    if wantPos then 0 < (value (-4) (-3 / 2) c).re else (value (-4) (-3 / 2) c).re < 0 := by
  intro τ c
  unfold checkEndpoint at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hrlo0, hlo⟩, hhi⟩, hrhi0⟩, ⟨⟨⟨hdena, hdenb⟩, hDqa⟩, hDqb⟩⟩, hsign⟩
  have hτ0 : 0 ≤ τ := div_nonneg (by exact_mod_cast hnum_lo) (by norm_num)
  have hτ_le : τ ≤ 870 / 400 := div_le_div_of_nonneg_right (by exact_mod_cast hnum_hi) (by norm_num)
  have hτ_sq : 1 + τ ^ 2 ≤ 25 / 4 := by nlinarith
  have hc_gt : 1 / 2 < c ∨ τ = 0 := by
    by_cases h0 : τ = 0
    · exact Or.inr h0
    · left
      dsimp [c]
      have hτpos : 0 < τ ^ 2 := sq_pos_of_ne_zero h0
      have h1 : 1 < Real.sqrt (1 + τ ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith
      linarith
  let tau : Iv := ⟨flDiv (num * S) 400, ceDiv (num * S) 400⟩
  have htau : tau.mem τ := by
    constructor
    · have hfl := flDiv_le (num * S) 400 (by norm_num); push_cast at hfl; dsimp [tau, τ]; nlinarith [S_pos]
    · have hce := le_ceDiv (num * S) 400 (by norm_num); push_cast at hce; dsimp [tau, τ]; nlinarith [S_pos]
  let p : ℂ := (1 + Complex.I * (τ : ℂ)) / 2
  let q : ℝ := (1 + Real.sqrt (2 + τ ^ 2)) / 2
  have hq_mem := q_mem_of_sqrt_check htau hrlo0 hrhi0 hlo hhi
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ 2 := by
    dsimp [q]
    have hsq : Real.sqrt (2 + τ ^ 2) ≤ 3 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith⟩
    linarith
  have hz35 : (((3 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)) = 3 / 5 := by norm_num
  have hz57 : (((5 : ℤ) : ℝ) / ((7 : ℤ) : ℝ)) = 5 / 7 := by norm_num
  have hFGa := evalFG_mem (znum := 3) (zden := 5) (by norm_num) (by norm_num) htau hτ_sq (by norm_num : 1 ≤ 25)
  have hFGb := evalFG_mem (znum := 5) (zden := 7) (by norm_num) (by norm_num) htau hτ_sq (by norm_num : 1 ≤ 35)
  have hQa := evalQ_mem (znum := 3) (zden := 5) (by norm_num) (by norm_num) hq_mem hq0 hq2 (by norm_num : 1 ≤ 32)
  have hQb := evalQ_mem (znum := 5) (zden := 7) (by norm_num) (by norm_num) hq_mem hq0 hq2 (by norm_num : 1 ≤ 42)
  dsimp only at hFGa hFGb hQa hQb
  rw [hz35] at hFGa hQa
  rw [hz57] at hFGb hQb
  -- Check that quadraticRoot(c^2) = p and quadraticRoot(-c^2) = q
  have hc2 : 4 * c ^ 2 = 1 + τ ^ 2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hp_eq : quadraticRoot (c ^ 2) = p := by
    unfold quadraticRoot
    by_cases h0 : τ = 0
    · have h1 : 1 - 4 * c ^ 2 = 0 := by linarith [hc2, show τ ^ 2 = 0 by simp [h0]]
      simp [h1, p, h0]
    · have hlt : ¬ (0 ≤ 1 - 4 * c ^ 2) := by
        have : 0 < τ ^ 2 := sq_pos_of_ne_zero h0
        linarith
      simp only [hlt, ↓reduceIte]
      have hneg : -(1 - 4 * c ^ 2) = τ ^ 2 := by linarith
      rw [hneg, Real.sqrt_sq hτ0]
  have hq_eq : quadraticRoot (-(c ^ 2)) = (q : ℂ) := by
    rw [quadraticRoot_pos_real_of_neg (by
      have : 0 < 4 * c ^ 2 := by linarith [sq_nonneg τ]
      linarith)]
    have heq : 1 - 4 * -(c ^ 2) = 2 + τ ^ 2 := by linarith
    rw [heq]
  -- Evaluate (value (-4) (-3/2) c).re using value_eq_simplified
  have hval := value_eq_simplified (-4) (-3 / 2) c (by norm_num) (by norm_num)
  dsimp only at hval
  have hza : (-3 / 2 : ℝ) / (-3 / 2 - 1) = 3 / 5 := by norm_num
  have hzb : (-4 - -3 / 2 : ℝ) / (-4 - -3 / 2 - 1) = 5 / 7 := by norm_num
  rw [hp_eq, hq_eq, hza, hzb] at hval
  have hq_ima1 := (hyp_F_real_ge_one hq0 (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)).1
  have hq_ima2 := (hyp_G_real_ge_one hq0 (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)).1
  have hq_imb1 := (hyp_F_real_ge_one hq0 (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num : (5 / 7 : ℝ) < 1)).1
  have hq_imb2 := (hyp_G_real_ge_one hq0 (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num : (5 / 7 : ℝ) < 1)).1
  have hdiv_re : ∀ u v : ℂ, (u / v).re = (u.re * v.re + u.im * v.im) / (v.re * v.re + v.im * v.im) := by
    intro u v
    rw [Complex.div_re, Complex.normSq_apply]
    ring
  have hdiv_real : ∀ u v : ℂ, u.im = 0 → v.im = 0 → (u / v).re = u.re / v.re := by
    intro u v hu hv
    rw [Complex.div_re, Complex.normSq_apply, hu, hv]
    by_cases h0 : v.re = 0
    · simp [h0]
    · field_simp [h0]; ring
  have hre_val : (value (-4) (-3 / 2) c).re =
      (((₂F₁ (1 + p) p 2 ((3 / 5 : ℝ) : ℂ)).re * (₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ)).re +
        (₂F₁ (1 + p) p 2 ((3 / 5 : ℝ) : ℂ)).im * (₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ)).im) /
       ((₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ)).re * (₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ)).re +
        (₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ)).im * (₂F₁ p p 1 ((3 / 5 : ℝ) : ℂ)).im) +
       (₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((3 / 5 : ℝ) : ℂ)).re /
        (₂F₁ (q : ℂ) (q : ℂ) 1 ((3 / 5 : ℝ) : ℂ)).re) * ((3 : ℤ) / (2 : ℤ) : ℝ) +
      (((₂F₁ (1 + p) p 2 ((5 / 7 : ℝ) : ℂ)).re * (₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ)).re +
        (₂F₁ (1 + p) p 2 ((5 / 7 : ℝ) : ℂ)).im * (₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ)).im) /
       ((₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ)).re * (₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ)).re +
        (₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ)).im * (₂F₁ p p 1 ((5 / 7 : ℝ) : ℂ)).im) +
       (₂F₁ (1 + (q : ℂ)) (q : ℂ) 2 ((5 / 7 : ℝ) : ℂ)).re /
        (₂F₁ (q : ℂ) (q : ℂ) 1 ((5 / 7 : ℝ) : ℂ)).re) * ((5 : ℤ) / (2 : ℤ) : ℝ) := by
    rw [hval, Complex.add_re, Complex.mul_re, Complex.mul_re]
    have hc1 : (-((-3 / 2 : ℝ) : ℂ)) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hc2 : (-((-4 - -3 / 2 : ℝ) : ℂ)) = ((5 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hc2, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_mul, sub_zero, Complex.add_re, Complex.add_re,
      hdiv_real _ _ hq_ima2 hq_ima1, hdiv_real _ _ hq_imb2 hq_imb1, hdiv_re, hdiv_re]
    push_cast
    ring
  have hQpa := ivDivPos_mem
    (ivAdd_mem (ivMul_mem hFGa.2.1 hFGa.1.1) (ivMul_mem hFGa.2.2 hFGa.1.2))
    (ivAdd_mem (ivMul_mem hFGa.1.1 hFGa.1.1) (ivMul_mem hFGa.1.2 hFGa.1.2))
    hdena
  have hQpb := ivDivPos_mem
    (ivAdd_mem (ivMul_mem hFGb.2.1 hFGb.1.1) (ivMul_mem hFGb.2.2 hFGb.1.2))
    (ivAdd_mem (ivMul_mem hFGb.1.1 hFGb.1.1) (ivMul_mem hFGb.1.2 hFGb.1.2))
    hdenb
  have hQqa := ivDivPos_mem hQa.2 hQa.1 hDqa
  have hQqb := ivDivPos_mem hQb.2 hQb.1 hDqb
  have hval_mem := ivAdd_mem
    (ivScale_mem (ivAdd_mem hQpa hQqa) (by norm_num : (0 : ℤ) ≤ 3) (by norm_num : (0 : ℤ) < 2))
    (ivScale_mem (ivAdd_mem hQpb hQqb) (by norm_num : (0 : ℤ) ≤ 5) (by norm_num : (0 : ℤ) < 2))
  rw [← hre_val] at hval_mem
  cases wantPos with
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq] at hsign ⊢
    have hpos : (0 : ℝ) < (value (-4) (-3 / 2) c).re * (S : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hsign) hval_mem.1
    exact pos_of_mul_pos_left hpos S_pos.le
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign ⊢
    have hneg : (value (-4) (-3 / 2) c).re * (S : ℝ) < 0 :=
      lt_of_le_of_lt hval_mem.2 (by exact_mod_cast hsign)
    nlinarith [S_pos]

lemma value_re_continuousOn_counterexample :
    let c_lo : ℝ := Real.sqrt (1 + (864 / 400 : ℝ) ^ 2) / 2
    let c_hi : ℝ := Real.sqrt (1 + (870 / 400 : ℝ) ^ 2) / 2
    ContinuousOn (fun c : ℝ => (value (-4) (-3 / 2) c).re) (Icc c_lo c_hi) := by
  intro c_lo c_hi
  have hc_lo_gt : 1 / 2 < c_lo := by
    dsimp [c_lo]
    have h1 : 1 < Real.sqrt (1 + (864 / 400 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hR : ∀ c ∈ Icc c_lo c_hi,
      ‖quadraticRoot (c ^ 2)‖ ≤ 3 ∧ ‖quadraticRoot (-(c ^ 2))‖ ≤ 3 := by
    intro c hc
    have hc1 : 1 / 2 < c := lt_of_lt_of_le hc_lo_gt hc.1
    have hc2 : c ≤ 2 := by
      refine hc.2.trans ?_
      dsimp [c_hi]
      have : Real.sqrt (1 + (870 / 400 : ℝ) ^ 2) ≤ 4 := by
        rw [Real.sqrt_le_iff]; norm_num
      linarith
    constructor
    · rw [quadraticRoot_of_gt hc1]
      have hτ : 1 + (Real.sqrt (4 * c ^ 2 - 1)) ^ 2 ≤ 25 / 4 := by
        rw [Real.sq_sqrt (by nlinarith)]
        have hc_sq : c ^ 2 ≤ (1 + (870 / 400 : ℝ) ^ 2) / 4 := by
          have : c ≤ c_hi := hc.2
          have hsq := sq_le_sq' (by linarith) this
          dsimp [c_hi] at hsq
          rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
          nlinarith
        linarith
      exact (norm_p_le hτ).trans (by norm_num)
    · rw [quadraticRoot_pos_real_of_neg (by nlinarith), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hsq : Real.sqrt (1 - 4 * -(c ^ 2)) ≤ 5 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith⟩
      linarith
  have hcont_p : ContinuousOn (fun c : ℝ => quadraticRoot (c ^ 2)) (Icc c_lo c_hi) := by
    refine ContinuousOn.congr (f := fun c : ℝ => (1 + Complex.I * (Real.sqrt (4 * c ^ 2 - 1) : ℂ)) / 2) ?_ ?_
    · fun_prop
    · intro c hc; exact quadraticRoot_of_gt (lt_of_lt_of_le hc_lo_gt hc.1)
  have hcont_q : ContinuousOn (fun c : ℝ => quadraticRoot (-(c ^ 2))) (Icc c_lo c_hi) := by
    refine ContinuousOn.congr
      (f := fun c : ℝ => (((1 + Real.sqrt (1 - 4 * -(c ^ 2))) / 2 : ℝ) : ℂ)) ?_ ?_
    · fun_prop
    · intro c hc; exact quadraticRoot_pos_real_of_neg (by have := lt_of_lt_of_le hc_lo_gt hc.1; nlinarith)
  have hmap_p : MapsTo (fun c : ℝ => quadraticRoot (c ^ 2)) (Icc c_lo c_hi) (Metric.closedBall 0 3) := by
    intro c hc; rw [Metric.mem_closedBall, dist_zero_right]; exact (hR c hc).1
  have hmap_q : MapsTo (fun c : ℝ => quadraticRoot (-(c ^ 2))) (Icc c_lo c_hi) (Metric.closedBall 0 3) := by
    intro c hc; rw [Metric.mem_closedBall, dist_zero_right]; exact (hR c hc).2
  have hden_ne : ∀ c ∈ Icc c_lo c_hi,
      ₂F₁ (quadraticRoot (c ^ 2)) (quadraticRoot (c ^ 2)) 1 ((3 / 5 : ℝ) : ℂ) ≠ 0 ∧
      ₂F₁ (quadraticRoot (c ^ 2)) (quadraticRoot (c ^ 2)) 1 ((5 / 7 : ℝ) : ℂ) ≠ 0 ∧
      ₂F₁ (quadraticRoot (-(c ^ 2))) (quadraticRoot (-(c ^ 2))) 1 ((3 / 5 : ℝ) : ℂ) ≠ 0 ∧
      ₂F₁ (quadraticRoot (-(c ^ 2))) (quadraticRoot (-(c ^ 2))) 1 ((5 / 7 : ℝ) : ℂ) ≠ 0 := by
    intro c hc
    have hc1 : 1 / 2 < c := lt_of_lt_of_le hc_lo_gt hc.1
    have hτ1 : 864 / 400 ≤ Real.sqrt (4 * c ^ 2 - 1) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith)]
      have hsq : c_lo ^ 2 ≤ c ^ 2 := by nlinarith [hc.1]
      dsimp [c_lo] at hsq
      rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hτ2 : Real.sqrt (4 * c ^ 2 - 1) ≤ 870 / 400 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hsq : c ^ 2 ≤ c_hi ^ 2 := by nlinarith [hc.2]
      dsimp [c_hi] at hsq
      rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hdn := denoms_nonzero_on_interval hτ1 hτ2
    rw [quadraticRoot_of_gt hc1, quadraticRoot_pos_real_of_neg (by nlinarith)]
    refine ⟨hdn.1, hdn.2, ?_, ?_⟩
    · intro h0
      have hge := (hyp_F_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * -(c ^ 2))) / 2)
        (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)).2
      rw [h0, Complex.zero_re] at hge; linarith
    · intro h0
      have hge := (hyp_F_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * -(c ^ 2))) / 2)
        (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num : (5 / 7 : ℝ) < 1)).2
      rw [h0, Complex.zero_re] at hge; linarith
  have hza : (-3 / 2 : ℝ) / (-3 / 2 - 1) = 3 / 5 := by norm_num
  have hzb : (-4 - -3 / 2 : ℝ) / (-4 - -3 / 2 - 1) = 5 / 7 := by norm_num
  have hcont_val : ContinuousOn (fun c : ℝ => value (-4) (-3 / 2) c) (Icc c_lo c_hi) := by
    refine ContinuousOn.congr (f := fun c : ℝ =>
      (-((-3 / 2 : ℝ) : ℂ)) *
        (₂F₁ (1 + quadraticRoot (c ^ 2)) (quadraticRoot (c ^ 2)) 2 ((3 / 5 : ℝ) : ℂ) /
         ₂F₁ (quadraticRoot (c ^ 2)) (quadraticRoot (c ^ 2)) 1 ((3 / 5 : ℝ) : ℂ) +
         ₂F₁ (1 + quadraticRoot (-(c ^ 2))) (quadraticRoot (-(c ^ 2))) 2 ((3 / 5 : ℝ) : ℂ) /
         ₂F₁ (quadraticRoot (-(c ^ 2))) (quadraticRoot (-(c ^ 2))) 1 ((3 / 5 : ℝ) : ℂ)) +
      (-((-4 - -3 / 2 : ℝ) : ℂ)) *
        (₂F₁ (1 + quadraticRoot (c ^ 2)) (quadraticRoot (c ^ 2)) 2 ((5 / 7 : ℝ) : ℂ) /
         ₂F₁ (quadraticRoot (c ^ 2)) (quadraticRoot (c ^ 2)) 1 ((5 / 7 : ℝ) : ℂ) +
         ₂F₁ (1 + quadraticRoot (-(c ^ 2))) (quadraticRoot (-(c ^ 2))) 2 ((5 / 7 : ℝ) : ℂ) /
         ₂F₁ (quadraticRoot (-(c ^ 2))) (quadraticRoot (-(c ^ 2))) 1 ((5 / 7 : ℝ) : ℂ))) ?_ ?_
    · have hF3 := continuousOn_hyp_F (z := 3 / 5) (by norm_num) (by norm_num) 3
      have hG3 := continuousOn_hyp_G (z := 3 / 5) (by norm_num) (by norm_num) 3
      have hF5 := continuousOn_hyp_F (z := 5 / 7) (by norm_num) (by norm_num) 3
      have hG5 := continuousOn_hyp_G (z := 5 / 7) (by norm_num) (by norm_num) 3
      refine (continuousOn_const.mul
        (((hG3.comp hcont_p hmap_p).div (hF3.comp hcont_p hmap_p) (fun c hc => (hden_ne c hc).1)).add
         ((hG3.comp hcont_q hmap_q).div (hF3.comp hcont_q hmap_q) (fun c hc => (hden_ne c hc).2.2.1)))).add
        (continuousOn_const.mul
        (((hG5.comp hcont_p hmap_p).div (hF5.comp hcont_p hmap_p) (fun c hc => (hden_ne c hc).2.1)).add
         ((hG5.comp hcont_q hmap_q).div (hF5.comp hcont_q hmap_q) (fun c hc => (hden_ne c hc).2.2.2))))
    · intro c _
      have h := value_eq_simplified (-4) (-3 / 2) c (by norm_num) (by norm_num)
      dsimp only at h
      rw [hza, hzb] at h
      exact h
  exact Complex.continuous_re.comp_continuousOn hcont_val

end OMA_mo_291587

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291587.main) := by
  open OMA.S_mo_291587 OMA_mo_291587 in
  intro hmain
  obtain ⟨c₀, hc₀, hmin⟩ := hmain (-4) (by norm_num)
  obtain ⟨c_a, hc_a, hc₀_le⟩ := hmin (-3 / 2) ⟨by norm_num, by norm_num⟩
  let c_lo : ℝ := Real.sqrt (1 + (864 / 400 : ℝ) ^ 2) / 2
  let c_hi : ℝ := Real.sqrt (1 + (870 / 400 : ℝ) ^ 2) / 2
  have hc_lo_gt : 1 / 2 < c_lo := by
    dsimp [c_lo]
    have h1 : 1 < Real.sqrt (1 + (864 / 400 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hc_le : c_lo ≤ c_hi := by
    dsimp [c_lo, c_hi]
    have h1 : Real.sqrt (1 + (864 / 400 : ℝ) ^ 2) ≤ Real.sqrt (1 + (870 / 400 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hlo_neg : (value (-4) (-3 / 2) c_lo).re < 0 := by
    simpa [c_lo] using checkEndpoint_sound endpoint_lo_ok (by norm_num) (by norm_num)
  have hhi_pos : 0 < (value (-4) (-3 / 2) c_hi).re := by
    simpa [c_hi] using checkEndpoint_sound endpoint_hi_ok (by norm_num) (by norm_num)
  have hcont := value_re_continuousOn_counterexample
  have h0_mem : (0 : ℝ) ∈ Set.Icc (value (-4) (-3 / 2) c_lo).re (value (-4) (-3 / 2) c_hi).re :=
    ⟨hlo_neg.le, hhi_pos.le⟩
  obtain ⟨c₁, hc₁_mem, hc₁_re⟩ := intermediate_value_Icc hc_le hcont h0_mem
  have hc₁_gt : 1 / 2 < c₁ := lt_of_lt_of_le hc_lo_gt hc₁_mem.1
  have hc₁_im : (value (-4) (-3 / 2) c₁).im = 0 :=
    value_im_eq_zero (by norm_num) (by norm_num) hc₁_gt
  have hc₁_val : value (-4) (-3 / 2) c₁ = 0 := Complex.ext hc₁_re hc₁_im
  have hτ1 : 864 / 400 ≤ Real.sqrt (4 * c₁ ^ 2 - 1) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    have hsq : c_lo ^ 2 ≤ c₁ ^ 2 := by nlinarith [hc₁_mem.1]
    dsimp [c_lo] at hsq
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hτ2 : Real.sqrt (4 * c₁ ^ 2 - 1) ≤ 870 / 400 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hsq : c₁ ^ 2 ≤ c_hi ^ 2 := by nlinarith [hc₁_mem.2]
    dsimp [c_hi] at hsq
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hdn := denoms_nonzero_on_interval hτ1 hτ2
  have hc₁_in : c₁ ∈ positiveZeros (-4) (-3 / 2) := by
    refine ⟨by linarith, ?_, ?_, ?_, ?_, hc₁_val⟩
    · rw [denominator_ne_zero_iff, quadraticRoot_of_gt hc₁_gt,
        show (-3 / 2 : ℝ) / (-3 / 2 - 1) = 3 / 5 by norm_num]
      exact hdn.1
    · rw [denominator_ne_zero_iff, quadraticRoot_pos_real_of_neg (by nlinarith),
        show (-3 / 2 : ℝ) / (-3 / 2 - 1) = 3 / 5 by norm_num]
      intro h0
      have hge := (hyp_F_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * -(c₁ ^ 2))) / 2)
        (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)).2
      rw [h0, Complex.zero_re] at hge; linarith
    · rw [denominator_ne_zero_iff, quadraticRoot_of_gt hc₁_gt,
        show (-4 - -3 / 2 : ℝ) / (-4 - -3 / 2 - 1) = 5 / 7 by norm_num]
      exact hdn.2
    · rw [denominator_ne_zero_iff, quadraticRoot_pos_real_of_neg (by nlinarith),
        show (-4 - -3 / 2 : ℝ) / (-4 - -3 / 2 - 1) = 5 / 7 by norm_num]
      intro h0
      have hge := (hyp_F_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * -(c₁ ^ 2))) / 2)
        (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num : (5 / 7 : ℝ) < 1)).2
      rw [h0, Complex.zero_re] at hge; linarith
  have hc₀_le_hi : c₀ ≤ c_hi := (hc₀_le.trans (hc_a.2 hc₁_in)).trans hc₁_mem.2
  -- Extract zero condition for (L = -4, a = 0) at c₀
  rcases hc₀.1 with ⟨hc₀_pos, _, _, hdpL, hdqL, hval0⟩
  have hsim := value_eq_simplified (-4) 0 c₀ le_rfl (by norm_num)
  dsimp only at hsim
  rw [hval0] at hsim
  have h45 : (-4 - 0 : ℝ) / (-4 - 0 - 1) = 4 / 5 := by norm_num
  rw [h45] at hsim
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_add] at hsim
  have hsum_zero :
      ₂F₁ (1 + quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 2 ((4 / 5 : ℝ) : ℂ) /
        ₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ) +
      ₂F₁ (1 + quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 2 ((4 / 5 : ℝ) : ℂ) /
        ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ) = 0 := by
    have h4ne : (-((-4 - 0 : ℝ) : ℂ)) ≠ 0 := by push_cast; norm_num
    exact (mul_eq_zero.1 hsim.symm).resolve_left h4ne
  have hFp_ne : ₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ) ≠ 0 := by
    rw [← h45]; exact (denominator_ne_zero_iff _ _).1 hdpL
  have hFq_ne : ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ) ≠ 0 := by
    rw [← h45]; exact (denominator_ne_zero_iff _ _).1 hdqL
  have hW_zero :
      ₂F₁ (1 + quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 2 ((4 / 5 : ℝ) : ℂ) *
        ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ) +
      ₂F₁ (1 + quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 2 ((4 / 5 : ℝ) : ℂ) *
        ₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ) = 0 := by
    have hmul := congrArg (fun t => t *
      (₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ) *
       ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ))) hsum_zero
    simp only [zero_mul] at hmul
    rw [add_mul] at hmul
    have ht1 : (₂F₁ (1 + quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 2 ((4 / 5 : ℝ) : ℂ) /
        ₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ)) *
        (₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ) *
         ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ)) =
        ₂F₁ (1 + quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 2 ((4 / 5 : ℝ) : ℂ) *
        ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ) := by
      field_simp [hFp_ne]
    have ht2 : (₂F₁ (1 + quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 2 ((4 / 5 : ℝ) : ℂ) /
        ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ)) *
        (₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ) *
         ₂F₁ (quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 1 ((4 / 5 : ℝ) : ℂ)) =
        ₂F₁ (1 + quadraticRoot (-(c₀ ^ 2))) (quadraticRoot (-(c₀ ^ 2))) 2 ((4 / 5 : ℝ) : ℂ) *
        ₂F₁ (quadraticRoot (c₀ ^ 2)) (quadraticRoot (c₀ ^ 2)) 1 ((4 / 5 : ℝ) : ℂ) := by
      field_simp [hFq_ne]
    rw [ht1, ht2] at hmul
    exact hmul
  by_cases hhalf : c₀ ≤ 1 / 2
  · have hpR : quadraticRoot (c₀ ^ 2) = (((1 + Real.sqrt (1 - 4 * c₀ ^ 2)) / 2 : ℝ) : ℂ) :=
      quadraticRoot_pos_real_of_le (by nlinarith)
    have hqR : quadraticRoot (-(c₀ ^ 2)) = (((1 + Real.sqrt (1 - 4 * -(c₀ ^ 2))) / 2 : ℝ) : ℂ) :=
      quadraticRoot_pos_real_of_neg (by nlinarith)
    rw [hpR, hqR] at hW_zero
    have h1 := hyp_F_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * c₀ ^ 2)) / 2)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    have h2 := hyp_G_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * c₀ ^ 2)) / 2)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    have h3 := hyp_F_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * -(c₀ ^ 2))) / 2)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    have h4 := hyp_G_real_ge_one (by positivity : 0 ≤ (1 + Real.sqrt (1 - 4 * -(c₀ ^ 2))) / 2)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    have hre0 := congrArg Complex.re hW_zero
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re, h1.1, h2.1, h3.1, h4.1, Complex.zero_re] at hre0
    nlinarith [h1.2, h2.2, h3.2, h4.2]
  · push Not at hhalf
    let τ₀ : ℝ := Real.sqrt (4 * c₀ ^ 2 - 1)
    have hτ₀_0 : 0 ≤ τ₀ := Real.sqrt_nonneg _
    have hτ₀_max : τ₀ ≤ 870 / 400 := by
      dsimp [τ₀]
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hsq : c₀ ^ 2 ≤ c_hi ^ 2 := by nlinarith
      dsimp [c_hi] at hsq
      rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hne := cover_all_sound hτ₀_0 hτ₀_max
    have hp_eq : quadraticRoot (c₀ ^ 2) = (1 + Complex.I * (τ₀ : ℂ)) / 2 :=
      quadraticRoot_of_gt hhalf
    have hq_eq : quadraticRoot (-(c₀ ^ 2)) = (((1 + Real.sqrt (2 + τ₀ ^ 2)) / 2 : ℝ) : ℂ) := by
      rw [quadraticRoot_pos_real_of_neg (by nlinarith)]
      have hsq : 1 - 4 * -(c₀ ^ 2) = 2 + τ₀ ^ 2 := by
        dsimp [τ₀]
        rw [Real.sq_sqrt (by nlinarith)]
        ring
      rw [hsq]
    rw [hp_eq, hq_eq] at hW_zero
    exact hne hW_zero
