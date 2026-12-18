import OMAStatements.S_mo_333592
import Mathlib

namespace OMA.S_mo_333592

open MeasureTheory Set Filter Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

private noncomputable def period : ℝ := 2 * Real.pi

private lemma period_pos : 0 < period := by
  unfold period
  positivity

private noncomputable def wave (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))

private noncomputable def sawtooth (t : ℝ) : ℂ :=
  ((Real.pi - t : ℝ) : ℂ) * Complex.I

private lemma wave_deriv (k : ℤ) (t : ℝ) :
    HasDerivAt (wave k) (((k : ℂ) * Complex.I) * wave k t) t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [id, Complex.ofReal_one] using! (hasDerivAt_id t).ofReal_comp
  have hw : HasDerivAt (wave k) (wave k t * ((k : ℂ) * Complex.I)) t := by
    simpa only [mul_one] using! (h.const_mul ((k : ℂ) * Complex.I)).cexp
  rwa [mul_comm] at hw

private lemma sawtooth_deriv (t : ℝ) : HasDerivAt sawtooth (-Complex.I) t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [id, Complex.ofReal_one] using! (hasDerivAt_id t).ofReal_comp
  unfold sawtooth
  simp only [Complex.ofReal_sub]
  simpa only [zero_sub, neg_mul, one_mul, Pi.sub_apply] using!
    (((hasDerivAt_const t (Real.pi : ℂ)).sub h).mul_const Complex.I)

private lemma wave_continuous (k : ℤ) : Continuous (wave k) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv k t).continuousAt

private lemma sawtooth_continuous : Continuous sawtooth :=
  continuous_iff_continuousAt.mpr fun t => (sawtooth_deriv t).continuousAt

private lemma wave_zero_time (k : ℤ) : wave k 0 = 1 := by simp [wave]

private lemma wave_period (k : ℤ) : wave k period = 1 := by
  unfold wave period
  push_cast
  rw [mul_assoc, mul_comm Complex.I]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma wave_zero_freq (t : ℝ) : wave 0 t = 1 := by simp [wave]

private lemma wave_mul (k l : ℤ) (t : ℝ) :
    wave k t * wave l t = wave (k + l) t := by
  simp only [wave, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private lemma conj_wave (k : ℤ) (t : ℝ) : conj (wave k t) = wave (-k) t := by
  simp only [wave, ← Complex.exp_conj, map_mul, map_intCast, Complex.conj_I,
    Complex.conj_ofReal, Int.cast_neg, mul_neg, neg_mul]

private lemma integral_wave_nonzero (k : ℤ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..period, wave k t) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := period) (fun t _ => wave_deriv k t)
    ((continuous_const.mul (wave_continuous k)).intervalIntegrable 0 period)
  rw [intervalIntegral.integral_const_mul, wave_period, wave_zero_time, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)

private lemma integral_wave (k : ℤ) :
    (∫ t in (0 : ℝ)..period, wave k t) = if k = 0 then (period : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [wave_zero_freq, intervalIntegral.integral_const, Complex.real_smul]
  · simp [hk, integral_wave_nonzero k hk]

private lemma integral_sawtooth :
    (∫ t in (0 : ℝ)..period, sawtooth t) = 0 := by
  have hcst : Continuous (fun _ : ℝ => Real.pi) := continuous_const
  have hid : Continuous (fun t : ℝ => t) := continuous_id
  have hidIntegral : (∫ t in (0 : ℝ)..period, t) = period ^ 2 / 2 := by
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      have hval : ((2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ) * 1 / 2 = t := by
        norm_num
      simpa only [id, hval] using! ((hasDerivAt_id t).pow 2).div_const 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := period) (fun t _ => hd t) (hid.intervalIntegrable 0 period)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] using hftc
  have h : (∫ t in (0 : ℝ)..period, Real.pi - t) = 0 := by
    rw [intervalIntegral.integral_sub (hcst.intervalIntegrable 0 period)
      (hid.intervalIntegrable 0 period), intervalIntegral.integral_const, hidIntegral]
    simp [period]
    ring
  unfold sawtooth
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, h]
  simp

-- The nonzero coefficients follow by integrating the derivative of the product.
private lemma integral_sawtooth_wave (k : ℤ) :
    (∫ t in (0 : ℝ)..period, sawtooth t * wave k t) = (period : ℂ) * (-(k : ℂ))⁻¹ := by
  by_cases hk : k = 0
  · subst k
    simp [wave_zero_freq, integral_sawtooth]
  have hcast : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hd (t : ℝ) : HasDerivAt (fun u => sawtooth u * wave k u)
      ((-Complex.I) * wave k t + ((k : ℂ) * Complex.I) * (sawtooth t * wave k t)) t := by
    have he : ((k : ℂ) * Complex.I) * (sawtooth t * wave k t) =
        sawtooth t * (((k : ℂ) * Complex.I) * wave k t) := by ring
    rw [he]
    exact (sawtooth_deriv t).mul (wave_deriv k t)
  have h₁ : Continuous (fun t => (-Complex.I) * wave k t) :=
    continuous_const.mul (wave_continuous k)
  have h₂ : Continuous (fun t => ((k : ℂ) * Complex.I) * (sawtooth t * wave k t)) :=
    continuous_const.mul (sawtooth_continuous.mul (wave_continuous k))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((h₁.add h₂).intervalIntegrable 0 period)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable 0 period)
      (h₂.intervalIntegrable 0 period), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_wave_nonzero k hk, mul_zero, zero_add,
    wave_zero_time, wave_period, mul_one, mul_one] at h
  apply mul_left_cancel₀ (mul_ne_zero hcast Complex.I_ne_zero)
  rw [h]
  simp only [sawtooth, Complex.ofReal_sub, sub_zero]
  field_simp
  ring

private lemma sawtooth_norm_le {t : ℝ} (ht : t ∈ Icc 0 period) :
    ‖sawtooth t‖ ≤ Real.pi := by
  rw [sawtooth, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_le]
  have h₀ := ht.1
  have h₁ := ht.2
  unfold period at h₁
  constructor <;> linarith

private noncomputable def poly {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℂ :=
  ∑ j, (x j : ℂ) * wave (j.val : ℤ) t

private lemma poly_continuous {n : ℕ} (x : Fin n → ℝ) : Continuous (poly x) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (wave_continuous (j.val : ℤ))

private lemma poly_pair_expand {n : ℕ} (x y : Fin n → ℝ) (t : ℝ) :
    conj (poly y t) * poly x t =
      ∑ i, ∑ j, (y i : ℂ) * (x j : ℂ) * wave ((j.val : ℤ) - i.val) t := by
  simp only [poly, map_sum, map_mul, Complex.conj_ofReal, conj_wave, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (y i : ℂ) * (x j : ℂ) * (wave (-(i.val : ℤ)) t * wave (j.val : ℤ) t) := by ring
    _ = _ := by rw [wave_mul, neg_add_eq_sub]

private lemma integral_poly_pair {n : ℕ} (x y : Fin n → ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) :
    (∫ t in (0 : ℝ)..period, f t * (conj (poly y t) * poly x t)) =
      ∑ i, ∑ j, (y i : ℂ) * (x j : ℂ) *
        (∫ t in (0 : ℝ)..period, f t * wave ((j.val : ℤ) - i.val) t) := by
  let term : Fin n → Fin n → ℝ → ℂ := fun i j t =>
    ((y i : ℂ) * (x j : ℂ)) * (f t * wave ((j.val : ℤ) - i.val) t)
  have ht (i j) : Continuous (term i j) :=
    continuous_const.mul (hf.mul (wave_continuous _))
  calc
    _ = ∫ t in (0 : ℝ)..period, ∑ i, ∑ j, term i j t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [poly_pair_expand]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold term
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [intervalIntegral.integral_finsetSum]
        · simp only [term, intervalIntegral.integral_const_mul]
        · exact fun j _ => (ht i j).intervalIntegrable 0 period
      · exact fun i _ => (continuous_finsetSum _ fun j _ => ht i j).intervalIntegrable 0 period

private lemma period_integral_re (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..period, (f t).re) = (∫ t in (0 : ℝ)..period, f t).re :=
  Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable 0 period)

private lemma norm_sq_euclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i, x i * x i := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [pow_two]

private lemma integral_poly_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (∫ t in (0 : ℝ)..period, ‖poly (WithLp.ofLp x) t‖ ^ 2) = period * ‖x‖ ^ 2 := by
  let f : ℝ → ℂ := fun t => conj (poly (WithLp.ofLp x) t) * poly (WithLp.ofLp x) t
  have hf : Continuous f :=
    (Complex.continuous_conj.comp (poly_continuous _)).mul (poly_continuous _)
  have hnorm (t : ℝ) : ‖poly (WithLp.ofLp x) t‖ ^ 2 = (f t).re := by
    unfold f
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  simp_rw [hnorm]
  rw [period_integral_re f hf]
  have hp := integral_poly_pair (WithLp.ofLp x) (WithLp.ofLp x) (fun _ => 1) continuous_const
  simp only [one_mul] at hp
  unfold f
  rw [hp, norm_sq_euclidean, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [sub_self, integral_wave, if_true, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · intro j _ hji
    have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hsub : (j.val : ℤ) - i.val ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hval
    simp [integral_wave, hsub]
  · simp

private noncomputable def hilbert (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((i.val : ℝ) - (j.val : ℝ))⁻¹

private lemma integral_sawtooth_poly_pair {n : ℕ} (x y : Fin n → ℝ) :
    (∫ t in (0 : ℝ)..period, (sawtooth t * (conj (poly y t) * poly x t)).re) =
      period * ∑ i, y i * ((hilbert n) *ᵥ x) i := by
  have hf : Continuous (fun t => sawtooth t * (conj (poly y t) * poly x t)) :=
    sawtooth_continuous.mul
      ((Complex.continuous_conj.comp (poly_continuous y)).mul (poly_continuous x))
  rw [period_integral_re _ hf, integral_poly_pair x y sawtooth sawtooth_continuous,
    Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hentry : (-(((j.val : ℤ) - i.val : ℤ) : ℂ))⁻¹ = (hilbert n i j : ℂ) := by
    simp only [hilbert, Matrix.of_apply, Int.cast_sub, Int.cast_natCast,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_natCast, neg_sub]
  rw [integral_sawtooth_wave, hentry]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma sawtooth_pair_le {n : ℕ} (x y : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 period) :
    2 * (sawtooth t * (conj (poly y t) * poly x t)).re ≤
      ‖poly y t‖ ^ 2 + Real.pi ^ 2 * ‖poly x t‖ ^ 2 := by
  have hRe := Complex.re_le_norm (sawtooth t * (conj (poly y t) * poly x t))
  have hnorm : ‖sawtooth t * (conj (poly y t) * poly x t)‖ ≤
      Real.pi * (‖poly y t‖ * ‖poly x t‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (sawtooth_norm_le ht) (by positivity)
  nlinarith [sq_nonneg (‖poly y t‖ - Real.pi * ‖poly x t‖)]

-- With the second vector equal to Hx, the integrated cross term is proportional
-- to the squared Euclidean norm of Hx.
private lemma hilbert_norm_le (n : ℕ) : ‖hilbert n‖ ≤ Real.pi := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ Real.pi_nonneg
  intro x
  change ‖(hilbert n).toEuclideanLin x‖ ≤ Real.pi * ‖x‖
  let z := (hilbert n).toEuclideanLin x
  let p := poly (WithLp.ofLp x)
  let q := poly (WithLp.ofLp z)
  have hp : Continuous p := poly_continuous _
  have hq : Continuous q := poly_continuous _
  have hleft : Continuous (fun t => 2 * (sawtooth t * (conj (q t) * p t)).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      (sawtooth_continuous.mul ((Complex.continuous_conj.comp hq).mul hp)))
  have hright₁ : Continuous (fun t => ‖q t‖ ^ 2) := hq.norm.pow _
  have hright₂ : Continuous (fun t => Real.pi ^ 2 * ‖p t‖ ^ 2) :=
    continuous_const.mul (hp.norm.pow _)
  have h := intervalIntegral.integral_mono_on (μ := volume) period_pos.le
    (hleft.intervalIntegrable 0 period) ((hright₁.add hright₂).intervalIntegrable 0 period)
    (fun _ ht => sawtooth_pair_le (WithLp.ofLp x) (WithLp.ofLp z) ht)
  change _ ≤ (∫ t in (0 : ℝ)..period, ‖q t‖ ^ 2 + Real.pi ^ 2 * ‖p t‖ ^ 2) at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hright₁.intervalIntegrable 0 period)
      (hright₂.intervalIntegrable 0 period), intervalIntegral.integral_const_mul] at h
  dsimp only [p, q] at h
  rw [integral_sawtooth_poly_pair, integral_poly_norm_sq, integral_poly_norm_sq] at h
  have hz : WithLp.ofLp z = (hilbert n) *ᵥ WithLp.ofLp x := rfl
  rw [← hz, ← norm_sq_euclidean z] at h
  apply (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ Real.pi * ‖x‖)).mp
  apply le_of_mul_le_mul_left _ period_pos
  linarith only [h]

private noncomputable def geometric (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((2 : ℝ) ^ i.val - 2 ^ j.val) / (2 ^ i.val + 2 ^ j.val)

private noncomputable def weightedHilbert (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.hadamard (geometric n) (hilbert n)

private lemma weightedHilbert_symm {n : ℕ} (i j : Fin n) :
    weightedHilbert n j i = weightedHilbert n i j := by
  simp only [weightedHilbert, Matrix.hadamard_apply, geometric, hilbert, Matrix.of_apply]
  rw [show ((j.val : ℝ) - i.val) = -((i.val : ℝ) - j.val) by ring, inv_neg,
    show (2 : ℝ) ^ j.val - 2 ^ i.val = -((2 : ℝ) ^ i.val - 2 ^ j.val) by ring,
    add_comm ((2 : ℝ) ^ j.val) ((2 : ℝ) ^ i.val), neg_div, neg_mul_neg]

private lemma weightedHilbert_entry_lower {n : ℕ} {i j : Fin n} (h : j.val < i.val) :
    1 / (3 * ((i.val - j.val : ℕ) : ℝ)) ≤ weightedHilbert n i j := by
  let d := i.val - j.val
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hcast : (d : ℝ) = (i.val : ℝ) - (j.val : ℝ) := Nat.cast_sub h.le
  have hp : (2 : ℝ) ^ i.val = 2 ^ j.val * 2 ^ d := by
    rw [← pow_add]
    congr 1
    dsimp [d]
    omega
  have hpow : (2 : ℝ) ≤ 2 ^ d := by
    calc
      (2 : ℝ) = 2 ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  have hratio : (1 : ℝ) / 3 ≤ (2 ^ d - 1) / (2 ^ d + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  calc
    _ = (1 / 3 : ℝ) * (d : ℝ)⁻¹ := by
      change 1 / (3 * (d : ℝ)) = _
      field_simp
    _ ≤ ((2 ^ d - 1) / (2 ^ d + 1)) * (d : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hratio (inv_nonneg.mpr hdpos.le)
    _ = _ := by
      simp only [weightedHilbert, Matrix.hadamard_apply, geometric, hilbert, Matrix.of_apply]
      rw [← hcast, hp]
      let s : ℝ := 2 ^ j.val
      let r : ℝ := 2 ^ d
      change (r - 1) / (r + 1) * (d : ℝ)⁻¹ = (s * r - s) / (s * r + s) * (d : ℝ)⁻¹
      rw [show s * r - s = s * (r - 1) by ring, show s * r + s = s * (r + 1) by ring,
        mul_div_mul_left _ _ (by dsimp [s]; positivity : s ≠ 0)]

private lemma weightedHilbert_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ weightedHilbert n i j := by
  rcases lt_trichotomy j.val i.val with h | h | h
  · exact (by positivity : (0 : ℝ) ≤ 1 / (3 * ((i.val - j.val : ℕ) : ℝ))).trans
      (weightedHilbert_entry_lower h)
  · have he : j = i := Fin.ext h
    subst j
    simp [weightedHilbert, Matrix.hadamard_apply, hilbert]
  · rw [weightedHilbert_symm j i]
    exact (by positivity : (0 : ℝ) ≤ 1 / (3 * ((j.val - i.val : ℕ) : ℝ))).trans
      (weightedHilbert_entry_lower h)

private noncomputable def harmonic (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (1 / (k + 1) : ℝ)

private lemma harmonic_nonneg (m : ℕ) : 0 ≤ harmonic m :=
  Finset.sum_nonneg fun _ _ => by positivity

-- In size 2m, every row has the first m distances available on one side.
private lemma row_columns {m : ℕ} (i : Fin (2 * m)) :
    ∃ f : Fin m → Fin (2 * m), Function.Injective f ∧
      ∀ k : Fin m, 1 / (3 * ((k.val : ℝ) + 1)) ≤ weightedHilbert (2 * m) i (f k) := by
  have hi := i.isLt
  by_cases hside : m ≤ i.val
  · let f (k : Fin m) : Fin (2 * m) := ⟨i.val - (k.val + 1), by omega⟩
    refine ⟨f, ?_, ?_⟩
    · intro k l h
      have hval := congrArg Fin.val h
      have hk := k.isLt
      have hl := l.isLt
      dsimp [f] at hval
      exact Fin.ext (by omega)
    · intro k
      have hk := k.isLt
      have hlt : (f k).val < i.val := by dsimp [f]; omega
      have hd : i.val - (f k).val = k.val + 1 := by dsimp [f]; omega
      simpa only [hd, Nat.cast_add, Nat.cast_one] using weightedHilbert_entry_lower hlt
  · let f (k : Fin m) : Fin (2 * m) := ⟨i.val + (k.val + 1), by
      have hk := k.isLt
      omega⟩
    refine ⟨f, ?_, ?_⟩
    · intro k l h
      have hval := congrArg Fin.val h
      dsimp [f] at hval
      exact Fin.ext (by omega)
    · intro k
      have hlt : i.val < (f k).val := by dsimp [f]; omega
      have hd : (f k).val - i.val = k.val + 1 := by dsimp [f]; omega
      rw [weightedHilbert_symm (f k) i]
      simpa only [hd, Nat.cast_add, Nat.cast_one] using weightedHilbert_entry_lower hlt

private lemma weightedHilbert_row_sum {m : ℕ} (i : Fin (2 * m)) :
    harmonic m / 3 ≤ ∑ j, weightedHilbert (2 * m) i j := by
  obtain ⟨f, hf, hdist⟩ := row_columns i
  calc
    harmonic m / 3 = ∑ k : Fin m, 1 / (3 * ((k.val : ℝ) + 1)) := by
      have hsum := Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 : ℝ) / (3 * ((k : ℝ) + 1))) m
      rw [harmonic, Finset.sum_div, hsum]
      apply Finset.sum_congr rfl
      intro k _
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    _ ≤ ∑ k : Fin m, weightedHilbert (2 * m) i (f k) :=
      Finset.sum_le_sum fun k _ => hdist k
    _ = ∑ j ∈ (Finset.univ : Finset (Fin m)).image f, weightedHilbert (2 * m) i j := by
      rw [Finset.sum_image (fun _ _ _ _ e => hf e)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => weightedHilbert_nonneg i j)

private lemma weightedHilbert_norm_lower {m : ℕ} (hm : 0 < m) :
    harmonic m / 3 ≤ ‖weightedHilbert (2 * m)‖ := by
  let G := weightedHilbert (2 * m)
  let v : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 (fun _ => 1)
  let y := (EuclideanSpace.equiv (Fin (2 * m)) ℝ).symm (G *ᵥ v)
  have hv : ‖v‖ ^ 2 = ((2 * m : ℕ) : ℝ) := by
    simp [norm_sq_euclidean, v]
  have hy (i : Fin (2 * m)) : harmonic m / 3 ≤ y i := by
    change harmonic m / 3 ≤ (G *ᵥ (fun _ => 1)) i
    simpa [G, Matrix.mulVec, dotProduct] using weightedHilbert_row_sum i
  have hb : 0 ≤ harmonic m / 3 := div_nonneg (harmonic_nonneg m) (by norm_num)
  have hs : ((2 * m : ℕ) : ℝ) * (harmonic m / 3) ^ 2 ≤ ‖y‖ ^ 2 := by
    calc
      _ = ∑ _ : Fin (2 * m), (harmonic m / 3) ^ 2 := by simp
      _ ≤ ∑ i, y i * y i := by
        apply Finset.sum_le_sum
        intro i _
        rw [← pow_two]
        exact (sq_le_sq₀ hb (hb.trans (hy i))).mpr (hy i)
      _ = _ := (norm_sq_euclidean y).symm
  have hop : ‖y‖ ≤ ‖G‖ * ‖v‖ := G.l2_opNorm_mulVec v
  have hsqop : ‖y‖ ^ 2 ≤ ((2 * m : ℕ) : ℝ) * ‖G‖ ^ 2 := by
    calc
      _ ≤ (‖G‖ * ‖v‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hop
      _ = _ := by rw [mul_pow, hv, mul_comm]
  have hn : 0 < ((2 * m : ℕ) : ℝ) := by positivity
  exact (sq_le_sq₀ hb (norm_nonneg _)).mp (le_of_mul_le_mul_left (hs.trans hsqop) hn)

theorem main_proof : ¬ ∃ C : ℝ, ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (a : Fin m → ℝ) (b : Fin n → ℝ),
      (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      ∀ X : Matrix (Fin m) (Fin n) ℝ, ‖X‖ ≤ 1 →
        ‖Matrix.hadamard (fun i j => (a i - b j) / (a i + b j)) X‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (3 * Real.pi * C + 1))
  let m := N + 1
  have hm : 0 < m := by omega
  have hlarge : 3 * Real.pi * C + 1 ≤ harmonic m := hN m (by omega)
  let a (i : Fin (2 * m)) : ℝ := 2 ^ i.val
  have ha (i : Fin (2 * m)) : 0 < a i := by dsimp [a]; positivity
  let X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Real.pi⁻¹ • hilbert (2 * m)
  have hX : ‖X‖ ≤ 1 := by
    dsimp only [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    calc
      _ ≤ Real.pi⁻¹ * Real.pi :=
        mul_le_mul_of_nonneg_left (hilbert_norm_le _) (inv_nonneg.mpr Real.pi_nonneg)
      _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'
  have hsize : 0 < 2 * m := by omega
  have hbound := hC (2 * m) (2 * m) hsize hsize a a ha ha X hX
  change ‖Matrix.hadamard (geometric (2 * m)) (Real.pi⁻¹ • hilbert (2 * m))‖ ≤ C at hbound
  rw [Matrix.hadamard_smul, ← weightedHilbert, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr Real.pi_pos)] at hbound
  have hG : ‖weightedHilbert (2 * m)‖ ≤ Real.pi * C := by
    rw [mul_comm Real.pi C, ← div_le_iff₀ Real.pi_pos]
    simpa only [div_eq_inv_mul] using hbound
  have hsmall := (weightedHilbert_norm_lower hm).trans hG
  linarith only [hsmall, hlarge]

end OMA.S_mo_333592

theorem OMA.solution : type_of% @OMA.S_mo_333592.main := OMA.S_mo_333592.main_proof
