import OMAStatements.S_mo_350888
import Mathlib

namespace OMA.P_mo_350888

/-- The unit-modulus complex number `(3 + 4i) / 5`. -/
noncomputable def ζ : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5

/-- The counterexample coefficient sequence `a_n = Re(ζ^n)` viewed in `ℂ`. -/
noncomputable def a : ℕ → ℂ := fun n => (((ζ ^ n).re : ℝ) : ℂ)

private lemma zeta_re : ζ.re = 3 / 5 := by
  simp [ζ, div_eq_mul_inv]

private lemma zeta_im : ζ.im = 4 / 5 := by
  simp [ζ, div_eq_mul_inv]

private lemma norm_zeta : ‖ζ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, zeta_re, zeta_im]
  norm_num

private lemma norm_zeta_pow (n : ℕ) : ‖ζ ^ n‖ = 1 := by
  rw [norm_pow, norm_zeta, one_pow]

private lemma zeta_ne_zero : ζ ≠ 0 := by
  intro h
  have := norm_zeta
  rw [h, norm_zero] at this
  norm_num at this

private lemma zeta_mul_conj : ζ * starRingEnd ℂ ζ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zeta]
  norm_num

private lemma conj_mul_zeta : starRingEnd ℂ ζ * ζ = 1 := by
  rw [mul_comm, zeta_mul_conj]

private lemma zeta_quad : ζ ^ 2 - (6 / 5 : ℂ) * ζ + 1 = 0 := by
  apply Complex.ext
  · simp [pow_two, zeta_re, zeta_im]; ring
  · simp [pow_two, zeta_re, zeta_im]; ring

/-- By induction on `n ≥ 1`, `(3 + 4i)^n = x + y i` with `x ≡ 3 (mod 5)` and `y ≡ 4 (mod 5)`. -/
private lemma gaussian_pow_mod_five :
    ∀ n : ℕ, 1 ≤ n →
      ∃ x y : ℤ, ((3 : ℂ) + 4 * Complex.I) ^ n = (x : ℂ) + (y : ℂ) * Complex.I ∧
        x % 5 = 3 ∧ y % 5 = 4 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨3, 4, by norm_num, by omega, by omega⟩
  | succ k hk ih =>
    rcases ih with ⟨x, y, hxy, hx, hy⟩
    refine ⟨3 * x - 4 * y, 4 * x + 3 * y, ?_, by omega, by omega⟩
    rw [pow_succ, hxy]
    push_cast
    linear_combination (y : ℂ) * 4 * Complex.I_sq

private lemma im_zeta_pow_ne_zero (n : ℕ) (hn : 1 ≤ n) : (ζ ^ n).im ≠ 0 := by
  rcases gaussian_pow_mod_five n hn with ⟨x, y, hxy, _, hy⟩
  have hpow : ζ ^ n = ((x : ℂ) + (y : ℂ) * Complex.I) / (5 : ℂ) ^ n := by
    rw [← hxy, ζ, div_pow]
  have him : (ζ ^ n).im = (y : ℝ) / (5 : ℝ) ^ n := by
    rw [hpow]
    have h5 : ((5 : ℂ) ^ n) = (((5 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [h5, Complex.div_ofReal_im]
    simp
  rw [him]
  have hy0 : (y : ℝ) ≠ 0 := by
    exact_mod_cast (show y ≠ 0 by omega)
  exact div_ne_zero hy0 (pow_ne_zero n (by norm_num))

private lemma zeta_pow_ne_one (n : ℕ) (hn : 1 ≤ n) : ζ ^ n ≠ 1 := by
  intro h
  have := im_zeta_pow_ne_zero n hn
  rw [h, Complex.one_im] at this
  exact this rfl

private lemma a_zero : a 0 = 1 := by
  simp [a]

private lemma a_one : a 1 = 3 / 5 := by
  simp [a, zeta_re]

private lemma a_recurrence (n : ℕ) : a (n + 2) - (6 / 5 : ℂ) * a (n + 1) + a n = 0 := by
  have h1 : ζ ^ (n + 2) - (6 / 5 : ℂ) * ζ ^ (n + 1) + ζ ^ n = 0 := by
    have : ζ ^ (n + 2) - (6 / 5 : ℂ) * ζ ^ (n + 1) + ζ ^ n =
        ζ ^ n * (ζ ^ 2 - (6 / 5 : ℂ) * ζ + 1) := by ring
    rw [this, zeta_quad, mul_zero]
  have hre : (ζ ^ (n + 2)).re - (6 / 5 : ℝ) * (ζ ^ (n + 1)).re + (ζ ^ n).re = 0 := by
    have := congr_arg Complex.re h1
    simpa [Complex.sub_re, Complex.add_re, Complex.mul_re] using this
  have hcast : (((ζ ^ (n + 2)).re - (6 / 5 : ℝ) * (ζ ^ (n + 1)).re + (ζ ^ n).re : ℝ) : ℂ) = 0 := by
    exact_mod_cast hre
  simpa [a] using hcast

private lemma a_isRational : OMA.S_mo_350888.IsRationalPowerSeries a := by
  refine ⟨1 - Polynomial.C (3 / 5 : ℂ) * Polynomial.X,
    1 - Polynomial.C (6 / 5 : ℂ) * Polynomial.X + Polynomial.X ^ 2, ?_, ?_⟩
  · intro hQ
    have h0 := congr_arg (fun p : Polynomial ℂ => p.coeff 0) hQ
    simp at h0
  · ext n
    have hQcoe : ((1 - Polynomial.C (6 / 5 : ℂ) * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℂ) :
        PowerSeries ℂ) =
        1 - PowerSeries.C (6 / 5 : ℂ) * PowerSeries.X + PowerSeries.X * PowerSeries.X := by
      simp [pow_two]
    have hPcoe : ((1 - Polynomial.C (3 / 5 : ℂ) * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
        1 - PowerSeries.C (3 / 5 : ℂ) * PowerSeries.X := by
      simp
    rw [hQcoe, hPcoe]
    cases n with
    | zero =>
      simp [sub_mul, add_mul, mul_assoc, a_zero]
    | succ m =>
      cases m with
      | zero =>
        simp [sub_mul, add_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, a_zero, a_one]
        ring
      | succ k =>
        simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub]
        rw [PowerSeries.coeff_X]
        simp only [show k + 1 + 1 ≠ 1 by omega, ↓reduceIte, mul_zero, neg_zero]
        exact a_recurrence k

private lemma norm_a (n : ℕ) : ‖a n‖ = |(ζ ^ n).re| := by
  simp [a, Complex.norm_real]

private lemma a_radius_eq_one : (FormalMultilinearSeries.ofScalars ℂ a).radius = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hlt : ((1 : NNReal) : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      simpa using hgt
    rcases FormalMultilinearSeries.norm_mul_pow_le_mul_pow_of_lt_radius _ hlt with
      ⟨r, hr, C, hC, hbound⟩
    have htend : Filter.Tendsto (fun n : ℕ => C * r ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
    have hev : ∀ᶠ n : ℕ in Filter.atTop, C * r ^ n < 1 / 4 :=
      htend.eventually (gt_mem_nhds (by norm_num))
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    have ha0 : |(ζ ^ N).re| < 1 / 4 := by
      have h1 := hbound N
      rw [FormalMultilinearSeries.ofScalars_norm, norm_a] at h1
      simp only [NNReal.coe_one, one_pow, mul_one] at h1
      linarith [hN N le_rfl]
    have ha1 : |(ζ ^ (N + 1)).re| < 1 / 4 := by
      have h1 := hbound (N + 1)
      rw [FormalMultilinearSeries.ofScalars_norm, norm_a] at h1
      simp only [NNReal.coe_one, one_pow, mul_one] at h1
      linarith [hN (N + 1) (Nat.le_succ N)]
    have hstep : (ζ ^ (N + 1)).re = (3 / 5 : ℝ) * (ζ ^ N).re - (4 / 5 : ℝ) * (ζ ^ N).im := by
      rw [pow_succ, Complex.mul_re, zeta_re, zeta_im]
      ring
    have him : |(ζ ^ N).im| < 1 / 2 := by
      have heq : (ζ ^ N).im = (3 / 4 : ℝ) * (ζ ^ N).re - (5 / 4 : ℝ) * (ζ ^ (N + 1)).re := by
        linarith
      rw [heq]
      have h1 := abs_sub ((3 / 4 : ℝ) * (ζ ^ N).re) ((5 / 4 : ℝ) * (ζ ^ (N + 1)).re)
      rw [abs_mul, abs_mul] at h1
      have h34 : |(3 / 4 : ℝ)| = 3 / 4 := by norm_num
      have h54 : |(5 / 4 : ℝ)| = 5 / 4 := by norm_num
      rw [h34, h54] at h1
      linarith
    have hsq : (ζ ^ N).re ^ 2 + (ζ ^ N).im ^ 2 = 1 := by
      have hnorm := norm_zeta_pow N
      have := Complex.normSq_eq_norm_sq (ζ ^ N)
      rw [Complex.normSq_apply, hnorm] at this
      nlinarith
    have hre_sq : (ζ ^ N).re ^ 2 < 1 / 16 := by
      have := abs_lt.mp ha0
      nlinarith
    have him_sq : (ζ ^ N).im ^ 2 < 1 / 4 := by
      have := abs_lt.mp him
      nlinarith
    linarith
  · have hle : ((1 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      apply FormalMultilinearSeries.le_radius_of_bound _ 1
      intro n
      rw [FormalMultilinearSeries.ofScalars_norm, norm_a]
      simp only [NNReal.coe_one, one_pow, mul_one]
      calc
        |(ζ ^ n).re| ≤ ‖ζ ^ n‖ := Complex.abs_re_le_norm (ζ ^ n)
        _ = 1 := norm_zeta_pow n
    simpa using hle

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hle_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]) hsin
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfact : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_sub_one_le (x - y)

private lemma eq_exp_arg_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) :
    w = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at this
  exact this.symm

private lemma arg_zeta_pow_lt_pi (n : ℕ) : Complex.arg (ζ ^ n) < Real.pi := by
  have hle := Complex.arg_le_pi (ζ ^ n)
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hne : ζ ^ n ≠ 0 := pow_ne_zero n zeta_ne_zero
    have hneg : (ζ ^ n).re < 0 ∧ (ζ ^ n).im = 0 := (Complex.arg_eq_pi_iff).mp heq
    cases n with
    | zero =>
      simp at hneg
      norm_num at hneg
    | succ k =>
      exact im_zeta_pow_ne_zero (k + 1) (Nat.succ_pos k) hneg.2
  · exact hlt

/-- For every `ε > 0`, there exists `p ≥ 1` and `α ≠ 0` with `|α| < ε` and `ζ ^ p = exp (α i)`. -/
private lemma exists_small_rotation (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ α : ℝ, α ≠ 0 ∧ |α| < ε ∧ ζ ^ p = Complex.exp ((α : ℂ) * Complex.I) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / ε)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < 2 * Real.pi / ε := div_pos (by positivity) hε
    exact_mod_cast (this.trans hM)
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hstep : 2 * Real.pi / M < ε :=
    (div_lt_iff₀ hMreal).mpr (by linarith [(div_lt_iff₀ hε).mp hM])
  let bucket : Fin (M + 1) → Fin M := fun k =>
    ⟨Nat.floor (((Complex.arg (ζ ^ (k : ℕ)) + Real.pi) / (2 * Real.pi)) * M), by
      have harg1 : -Real.pi < Complex.arg (ζ ^ (k : ℕ)) := Complex.neg_pi_lt_arg _
      have harg2 : Complex.arg (ζ ^ (k : ℕ)) < Real.pi := arg_zeta_pow_lt_pi k
      have hlt1 : (Complex.arg (ζ ^ (k : ℕ)) + Real.pi) / (2 * Real.pi) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hltM : ((Complex.arg (ζ ^ (k : ℕ)) + Real.pi) / (2 * Real.pi)) * M < M := by
        nlinarith
      exact (Nat.floor_lt (by
        apply mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity))).mpr hltM⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hfl : Nat.floor (((Complex.arg (ζ ^ (i : ℕ)) + Real.pi) / (2 * Real.pi)) * M) =
      Nat.floor (((Complex.arg (ζ ^ (j : ℕ)) + Real.pi) / (2 * Real.pi)) * M) :=
    congr_arg Fin.val hbeq
  wlog hlt_ij : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hbeq.symm hfl.symm (by omega)
  let p : ℕ := (j : ℕ) - (i : ℕ)
  have hp : 1 ≤ p := by omega
  let α : ℝ := Complex.arg (ζ ^ (j : ℕ)) - Complex.arg (ζ ^ (i : ℕ))
  refine ⟨p, hp, α, ?_, ?_, ?_⟩
  · intro hα
    have harg_eq : Complex.arg (ζ ^ (j : ℕ)) = Complex.arg (ζ ^ (i : ℕ)) := sub_eq_zero.mp hα
    have hpow_eq : ζ ^ (j : ℕ) = ζ ^ (i : ℕ) := by
      rw [eq_exp_arg_of_norm_one (norm_zeta_pow j),
        eq_exp_arg_of_norm_one (norm_zeta_pow i), harg_eq]
    have hpow_one : ζ ^ p = 1 := by
      have hj : (j : ℕ) = (i : ℕ) + p := by omega
      rw [hj, pow_add] at hpow_eq
      exact mul_left_cancel₀ (pow_ne_zero _ zeta_ne_zero) (by simpa using hpow_eq)
    exact zeta_pow_ne_one p hp hpow_one
  · set u := ((Complex.arg (ζ ^ (i : ℕ)) + Real.pi) / (2 * Real.pi)) * M
    set v := ((Complex.arg (ζ ^ (j : ℕ)) + Real.pi) / (2 * Real.pi)) * M
    have hu0 : 0 ≤ u := by
      apply mul_nonneg (div_nonneg _ (by positivity)) (by positivity)
      linarith [Complex.neg_pi_lt_arg (ζ ^ (i : ℕ))]
    have hv0 : 0 ≤ v := by
      apply mul_nonneg (div_nonneg _ (by positivity)) (by positivity)
      linarith [Complex.neg_pi_lt_arg (ζ ^ (j : ℕ))]
    have hu_lo : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
    have hu_hi : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
    have hv_lo : (Nat.floor v : ℝ) ≤ v := Nat.floor_le hv0
    have hv_hi : v < (Nat.floor v : ℝ) + 1 := Nat.lt_floor_add_one v
    have hfl' : (Nat.floor u : ℝ) = (Nat.floor v : ℝ) := by exact_mod_cast hfl
    have hdiff : |v - u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hvu : v - u = α * (M / (2 * Real.pi)) := by
      simp only [u, v, α]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hvu, abs_mul, abs_of_pos (div_pos hMreal (by positivity))] at hdiff
    have h1 : |α| < 2 * Real.pi / M := by
      rw [lt_div_iff₀ hMreal]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hmul : |α| * M / (2 * Real.pi) < 1 := by
        convert hdiff using 1
        ring
      linarith [(div_lt_one h2pi).mp hmul]
    exact h1.trans hstep
  · have hj : (j : ℕ) = (i : ℕ) + p := by omega
    have hzi := eq_exp_arg_of_norm_one (norm_zeta_pow i)
    have hzj := eq_exp_arg_of_norm_one (norm_zeta_pow j)
    apply mul_left_cancel₀ (pow_ne_zero (i : ℕ) zeta_ne_zero)
    rw [← pow_add, ← hj, hzj, hzi, ← Complex.exp_add]
    congr 1
    simp only [α]
    push_cast
    ring

/-- The tail `{ζ ^ n : n ≥ N}` is dense in the unit circle `{w : ℂ | ‖w‖ = 1}`. -/
private lemma dense_tail_unit_circle (N : ℕ) {w : ℂ} (hw : ‖w‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, N ≤ n ∧ ‖ζ ^ n - w‖ < ε := by
  obtain ⟨p, hp, α, hα0, hαε, hζp⟩ := exists_small_rotation ε hε
  let u : ℂ := w * (starRingEnd ℂ ζ) ^ N
  have hu : ‖u‖ = 1 := by
    simp [u, hw, norm_zeta]
  let φ : ℝ := Complex.arg u
  have hu_exp : u = Complex.exp ((φ : ℂ) * Complex.I) := eq_exp_arg_of_norm_one hu
  have hcase : ∃ m : ℕ, |((m : ℝ) * α) - (if 0 < α then (if 0 ≤ φ then φ else φ + 2 * Real.pi)
      else (if φ ≤ 0 then φ else φ - 2 * Real.pi))| < ε := by
    by_cases hpos : 0 < α
    · set ψ : ℝ := if 0 ≤ φ then φ else φ + 2 * Real.pi
      have hψ0 : 0 ≤ ψ := by
        simp only [ψ]
        split_ifs with h
        · exact h
        · linarith [Complex.neg_pi_lt_arg u]
      let m : ℕ := Nat.floor (ψ / α)
      refine ⟨m, ?_⟩
      simp only [hpos, ↓reduceIte, ψ]
      have hm1 : (m : ℝ) ≤ ψ / α := Nat.floor_le (div_nonneg hψ0 hpos.le)
      have hm2 : ψ / α < (m : ℝ) + 1 := Nat.lt_floor_add_one (ψ / α)
      have h1 : (m : ℝ) * α ≤ ψ := (le_div_iff₀ hpos).mp hm1
      have h2 : ψ < ((m : ℝ) + 1) * α := (div_lt_iff₀ hpos).mp hm2
      have hα_lt : α < ε := by rwa [abs_of_pos hpos] at hαε
      rw [abs_lt]
      constructor <;> linarith
    · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα0
      set ψ : ℝ := if φ ≤ 0 then φ else φ - 2 * Real.pi
      have hψ0 : ψ ≤ 0 := by
        simp only [ψ]
        split_ifs with h
        · exact h
        · linarith [Complex.arg_le_pi u]
      let m : ℕ := Nat.floor ((-ψ) / (-α))
      refine ⟨m, ?_⟩
      simp only [hpos, ↓reduceIte, ψ]
      have hna : 0 < -α := neg_pos.mpr hneg
      have hm1 : (m : ℝ) ≤ (-ψ) / (-α) := Nat.floor_le (div_nonneg (neg_nonneg.mpr hψ0) hna.le)
      have hm2 : (-ψ) / (-α) < (m : ℝ) + 1 := Nat.lt_floor_add_one ((-ψ) / (-α))
      have h1 : (m : ℝ) * (-α) ≤ -ψ := (le_div_iff₀ hna).mp hm1
      have h2 : -ψ < ((m : ℝ) + 1) * (-α) := (div_lt_iff₀ hna).mp hm2
      have hα_lt : -α < ε := by rwa [abs_of_neg hneg] at hαε
      rw [abs_lt]
      constructor <;> linarith
  rcases hcase with ⟨m, hm⟩
  set ψ : ℝ := if 0 < α then (if 0 ≤ φ then φ else φ + 2 * Real.pi)
      else (if φ ≤ 0 then φ else φ - 2 * Real.pi)
  have hψ_exp : Complex.exp ((ψ : ℂ) * Complex.I) = u := by
    rw [hu_exp]
    simp only [ψ]
    split_ifs <;> simp [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub,
      Complex.exp_two_pi_mul_I]
  refine ⟨N + m * p, Nat.le_add_right N (m * p), ?_⟩
  have hmul : ζ ^ (N + m * p) - w = ζ ^ N * (ζ ^ (m * p) - u) := by
    rw [pow_add, mul_sub]
    congr 1
    simp only [u]
    calc
      w = w * 1 := (mul_one w).symm
      _ = w * (ζ * starRingEnd ℂ ζ) ^ N := by rw [zeta_mul_conj, one_pow]
      _ = ζ ^ N * (w * (starRingEnd ℂ ζ) ^ N) := by rw [mul_pow]; ring
  rw [hmul, norm_mul, norm_zeta_pow, one_mul]
  have hmp : ζ ^ (m * p) = Complex.exp ((((m : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    rw [mul_comm, pow_mul, hζp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hmp, ← hψ_exp]
  exact (norm_exp_I_sub_exp_I_le ((m : ℝ) * α) ψ).trans_lt hm

private lemma cos_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 1 / 2 ≤ Real.cos x := by
  have hpi : x < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
  have hsin : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hx0] at hsin
  have hsin_sq : Real.sin x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (Real.sin x)]
    nlinarith [abs_nonneg (Real.sin x)]
  have hsc := Real.sin_sq_add_cos_sq x
  nlinarith

private lemma abs_a_not_rational : ¬ OMA.S_mo_350888.IsRationalPowerSeries (fun n => (‖a n‖ : ℂ)) := by
  rintro ⟨R, S, hS, hEq⟩
  let k : ℕ := S.natTrailingDegree
  let d : ℕ := S.natDegree
  have hck : S.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hS
  have hkd : k ≤ d := Polynomial.le_natDegree_of_ne_zero hck
  let F : ℂ → ℂ := fun w =>
    ∑ j ∈ Finset.Icc k d, S.coeff j * ((|(w * ζ ^ (d - j)).re| : ℝ) : ℂ)
  have hF_tail : ∀ n : ℕ, R.natDegree + 1 ≤ n → F (ζ ^ n) = 0 := by
    intro n hn
    have hcoeff := congr_arg (PowerSeries.coeff (n + d)) hEq
    have hR0 : PowerSeries.coeff (n + d) (R : PowerSeries ℂ) = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hR0, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    have hsum1 :
        ∑ j ∈ Finset.range (n + d + 1),
          PowerSeries.coeff j (S : PowerSeries ℂ) *
            PowerSeries.coeff (n + d - j) (PowerSeries.mk fun m => (‖a m‖ : ℂ)) =
        ∑ j ∈ Finset.Icc k d, S.coeff j * ((|(ζ ^ (n + d - j)).re| : ℝ) : ℂ) := by
      have hsub : Finset.Icc k d ⊆ Finset.range (n + d + 1) := by
        intro j hj
        simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro j _
        rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, norm_a]
      · intro j hj hnot
        rw [Polynomial.coeff_coe]
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with hlt | hgt
        · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    rw [hsum1] at hcoeff
    have hsum2 : F (ζ ^ n) =
        ∑ j ∈ Finset.Icc k d, S.coeff j * ((|(ζ ^ (n + d - j)).re| : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
      have hexp : n + (d - j) = n + d - j := by omega
      rw [← pow_add, hexp]
    rw [hsum2, hcoeff]
  have hF_cont : Continuous F := by
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul continuous_const
    exact Complex.continuous_ofReal.comp
      (continuous_abs.comp (Complex.continuous_re.comp (continuous_id.mul continuous_const)))
  have hF_zero : ∀ w : ℂ, ‖w‖ = 1 → F w = 0 := by
    intro w hw
    by_contra hne
    have hpos : 0 < ‖F w‖ := norm_pos_iff.mpr hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := w)) (‖F w‖) hpos
    obtain ⟨n, hn, hnear⟩ := dense_tail_unit_circle (R.natDegree + 1) hw hδ
    have h1 := hball (show dist (ζ ^ n) w < δ by simpa [dist_eq_norm] using hnear)
    rw [hF_tail n hn, dist_eq_norm, zero_sub, norm_neg] at h1
    exact lt_irrefl _ h1
  let w₀ : ℂ := Complex.I * (starRingEnd ℂ ζ) ^ (d - k)
  have hw₀ : ‖w₀‖ = 1 := by
    simp [w₀, norm_zeta]
  let z : ℕ → ℂ := fun j => w₀ * ζ ^ (d - j)
  have hzk : z k = Complex.I := by
    simp only [z, w₀]
    rw [mul_assoc, ← mul_pow, conj_mul_zeta, one_pow, mul_one]
  have hz_norm : ∀ j, ‖z j‖ = 1 := by
    intro j
    simp [z, hw₀, norm_zeta]
  have hz_re_ne : ∀ j ∈ Finset.Ioc k d, (z j).re ≠ 0 := by
    intro j hj
    rcases Finset.mem_Ioc.mp hj with ⟨hkj, hjd⟩
    have hzj : z j = Complex.I * (starRingEnd ℂ ζ) ^ (j - k) := by
      simp only [z, w₀]
      have hexp : d - k = (j - k) + (d - j) := by omega
      rw [hexp, pow_add, mul_assoc, mul_assoc, ← mul_pow, conj_mul_zeta, one_pow, mul_one]
    have hre : (z j).re = (ζ ^ (j - k)).im := by
      rw [hzj, ← map_pow, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hre]
    exact im_zeta_pow_ne_zero (j - k) (by omega)
  let vals : Finset ℝ := insert (1 / 2 : ℝ) ((Finset.Ioc k d).image (fun j => |(z j).re| / 2))
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := vals.min' hvals_ne
  have hδ_pos : 0 < δ := by
    apply (Finset.lt_min'_iff vals hvals_ne).mpr
    intro y hy
    simp only [vals, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨j, hj, rfl⟩
    · norm_num
    · exact half_pos (abs_pos.mpr (hz_re_ne j hj))
  have hδ_half : δ ≤ 1 / 2 := Finset.min'_le vals (1 / 2) (Finset.mem_insert_self _ _)
  have hδ_re : ∀ j ∈ Finset.Ioc k d, δ ≤ |(z j).re| / 2 := by
    intro j hj
    exact Finset.min'_le vals (|(z j).re| / 2)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
  let A : ℂ := S.coeff k
  let B : ℂ := ∑ j ∈ Finset.Ioc k d, S.coeff j * ((|(z j).re| : ℝ) : ℂ)
  have hAB : ∀ h : ℝ, 0 < h → h < δ →
      A * ((Real.sin h : ℝ) : ℂ) + B * (((Real.cos h - 1 : ℝ) : ℂ)) = 0 := by
    intro h hh0 hhδ
    have h1 : ‖w₀ * Complex.exp ((h : ℂ) * Complex.I)‖ = 1 := by
      rw [norm_mul, hw₀, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : ‖w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [norm_mul, hw₀, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcomb : F (w₀ * Complex.exp ((h : ℂ) * Complex.I)) +
        F (w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I)) - 2 * F w₀ = 0 := by
      rw [hF_zero _ h1, hF_zero _ h2, hF_zero _ hw₀]
      ring
    have hsplit : ∀ f : ℕ → ℂ, ∑ j ∈ Finset.Icc k d, f j = f k + ∑ j ∈ Finset.Ioc k d, f j := by
      intro f
      have hdisj : Disjoint ({k} : Finset ℕ) (Finset.Ioc k d) := by
        simp [Finset.disjoint_singleton_left]
      have hunion : ({k} : Finset ℕ) ∪ Finset.Ioc k d = Finset.Icc k d := by
        ext j
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    have hsin_pos : 0 < Real.sin h :=
      Real.sin_pos_of_pos_of_lt_pi hh0 (by linarith [Real.pi_gt_three])
    have hcos_ge : 1 / 2 ≤ Real.cos h := cos_ge_half hh0.le (hhδ.le.trans hδ_half)
    have hsin_le : Real.sin h ≤ h := by
      have := Real.abs_sin_le_abs (x := h)
      rwa [abs_of_pos hsin_pos, abs_of_pos hh0] at this
    have hk_term :
        (|(w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - k)).re| : ℝ) +
        (|(w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - k)).re| : ℝ) -
        2 * |(w₀ * ζ ^ (d - k)).re| = 2 * Real.sin h := by
      have ha1 : w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - k) =
          Complex.I * Complex.exp ((h : ℂ) * Complex.I) := by
        calc
          w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - k)
              = z k * Complex.exp ((h : ℂ) * Complex.I) := by simp only [z]; ring
          _ = Complex.I * Complex.exp ((h : ℂ) * Complex.I) := by rw [hzk]
      have ha2 : w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - k) =
          Complex.I * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) := by
        calc
          w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - k)
              = z k * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) := by simp only [z]; ring
          _ = Complex.I * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) := by rw [hzk]
      rw [ha1, ha2, show w₀ * ζ ^ (d - k) = Complex.I from hzk]
      have hr1 : (Complex.I * Complex.exp ((h : ℂ) * Complex.I)).re = -Real.sin h := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hr2 : (Complex.I * Complex.exp (((-h : ℝ) : ℂ) * Complex.I)).re = Real.sin h := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Real.cos_neg, Real.sin_neg]
        ring
      rw [hr1, hr2, Complex.I_re, abs_neg, abs_of_pos hsin_pos, abs_zero]
      ring
    have hj_term : ∀ j ∈ Finset.Ioc k d,
        (|(w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - j)).re| : ℝ) +
        (|(w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - j)).re| : ℝ) -
        2 * |(w₀ * ζ ^ (d - j)).re| = 2 * |(z j).re| * (Real.cos h - 1) := by
      intro j hj
      have hb1 : (w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - j)).re =
          (z j).re * Real.cos h - (z j).im * Real.sin h := by
        have : w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - j) =
            z j * Complex.exp ((h : ℂ) * Complex.I) := by simp only [z]; ring
        rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hb2 : (w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - j)).re =
          (z j).re * Real.cos h + (z j).im * Real.sin h := by
        have : w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - j) =
            z j * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) := by simp only [z]; ring
        rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Real.cos_neg, Real.sin_neg]
        ring
      rw [hb1, hb2]
      have him_le : |(z j).im| ≤ 1 := by
        calc
          |(z j).im| ≤ ‖z j‖ := Complex.abs_im_le_norm (z j)
          _ = 1 := hz_norm j
      have hdom : |(z j).im * Real.sin h| < |(z j).re| * Real.cos h := by
        rw [abs_mul, abs_of_pos hsin_pos]
        have h1 : |(z j).im| * Real.sin h ≤ 1 * h := by
          nlinarith [abs_nonneg (z j).im]
        have h2 : δ ≤ |(z j).re| / 2 := hδ_re j hj
        have h3 : |(z j).re| / 2 ≤ |(z j).re| * Real.cos h := by
          nlinarith [abs_nonneg (z j).re]
        linarith
      rcases lt_or_gt_of_ne (hz_re_ne j hj) with hneg | hpos
      · rw [abs_of_neg hneg] at hdom ⊢
        have hlt1 : (z j).re * Real.cos h - (z j).im * Real.sin h < 0 := by
          linarith [(abs_lt.mp hdom).1]
        have hlt2 : (z j).re * Real.cos h + (z j).im * Real.sin h < 0 := by
          linarith [(abs_lt.mp hdom).2]
        rw [abs_of_neg hlt1, abs_of_neg hlt2]
        ring
      · rw [abs_of_pos hpos] at hdom ⊢
        have hgt1 : 0 < (z j).re * Real.cos h - (z j).im * Real.sin h := by
          linarith [(abs_lt.mp hdom).2]
        have hgt2 : 0 < (z j).re * Real.cos h + (z j).im * Real.sin h := by
          linarith [(abs_lt.mp hdom).1]
        rw [abs_of_pos hgt1, abs_of_pos hgt2]
        ring
    have hcomb2 : F (w₀ * Complex.exp ((h : ℂ) * Complex.I)) +
        F (w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I)) - 2 * F w₀ =
        2 * (A * ((Real.sin h : ℝ) : ℂ) + B * (((Real.cos h - 1 : ℝ) : ℂ))) := by
      simp only [F, A, B]
      rw [hsplit, hsplit, hsplit]
      have htail :
          (∑ j ∈ Finset.Ioc k d, S.coeff j * ((|(w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - j)).re| : ℝ) : ℂ)) +
          (∑ j ∈ Finset.Ioc k d, S.coeff j * ((|(w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - j)).re| : ℝ) : ℂ)) -
          2 * (∑ j ∈ Finset.Ioc k d, S.coeff j * ((|(w₀ * ζ ^ (d - j)).re| : ℝ) : ℂ)) =
          2 * ((∑ j ∈ Finset.Ioc k d, S.coeff j * ((|(z j).re| : ℝ) : ℂ)) * (((Real.cos h - 1 : ℝ) : ℂ))) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hjt : (((|(w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - j)).re| : ℝ) +
            (|(w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - j)).re| : ℝ) -
            2 * |(w₀ * ζ ^ (d - j)).re| : ℝ) : ℂ) =
            ((2 * |(z j).re| * (Real.cos h - 1) : ℝ) : ℂ) := by
          exact_mod_cast hj_term j hj
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at hjt
        have hrc : ((Real.cos h - 1 : ℝ) : ℂ) = ((Real.cos h : ℝ) : ℂ) - 1 := by
          simp only [Complex.ofReal_sub, Complex.ofReal_one]
        rw [hrc]
        simp only [Complex.ofReal_one] at hjt
        linear_combination S.coeff j * hjt
      have hhead :
          S.coeff k * ((|(w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - k)).re| : ℝ) : ℂ) +
          S.coeff k * ((|(w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - k)).re| : ℝ) : ℂ) -
          2 * (S.coeff k * ((|(w₀ * ζ ^ (d - k)).re| : ℝ) : ℂ)) =
          2 * (S.coeff k * ((Real.sin h : ℝ) : ℂ)) := by
        have hkt : (((|(w₀ * Complex.exp ((h : ℂ) * Complex.I) * ζ ^ (d - k)).re| : ℝ) +
            (|(w₀ * Complex.exp (((-h : ℝ) : ℂ) * Complex.I) * ζ ^ (d - k)).re| : ℝ) -
            2 * |(w₀ * ζ ^ (d - k)).re| : ℝ) : ℂ) =
            ((2 * Real.sin h : ℝ) : ℂ) := by
          exact_mod_cast hk_term
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at hkt
        linear_combination S.coeff k * hkt
      linear_combination hhead + htail
    rw [hcomb2] at hcomb
    exact (mul_eq_zero.mp hcomb).resolve_left (by norm_num)
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hck
  let h : ℝ := min (δ / 2) (‖A‖ / (2 * (‖B‖ + 1)))
  have hh0 : 0 < h := lt_min (half_pos hδ_pos) (div_pos hApos (by positivity))
  have hhδ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hh_half : h / 2 ≤ 1 / 2 := by linarith [hhδ, hδ_half]
  have heq := hAB h hh0 hhδ
  have heq' : A * ((Real.sin h : ℝ) : ℂ) = B * (((1 - Real.cos h : ℝ) : ℂ)) := by
    have : ((1 - Real.cos h : ℝ) : ℂ) = -(((Real.cos h - 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [this]
    linear_combination heq
  have hnorm_eq := congr_arg norm heq'
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  have hsin_half_pos : 0 < Real.sin (h / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hh0) (by linarith [Real.pi_gt_three])
  have hcos_half_ge : 1 / 2 ≤ Real.cos (h / 2) := cos_ge_half (half_pos hh0).le hh_half
  have hsin_h : Real.sin h = 2 * Real.sin (h / 2) * Real.cos (h / 2) := by
    have := Real.sin_two_mul (h / 2)
    have h2 : 2 * (h / 2) = h := by ring
    rwa [h2] at this
  have hcos_h : 1 - Real.cos h = 2 * Real.sin (h / 2) ^ 2 := by
    have := Real.cos_two_mul' (h / 2)
    have h2 : 2 * (h / 2) = h := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (h / 2)
    linarith
  rw [hsin_h, hcos_h, abs_of_pos (by positivity), abs_of_pos (by positivity)] at hnorm_eq
  have hcancel : ‖A‖ * Real.cos (h / 2) = ‖B‖ * Real.sin (h / 2) := by
    have h2s : 2 * Real.sin (h / 2) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2s
    linarith
  have hsin_le_half : Real.sin (h / 2) ≤ h / 2 := by
    have := Real.abs_sin_le_abs (x := h / 2)
    rwa [abs_of_pos hsin_half_pos, abs_of_pos (half_pos hh0)] at this
  have hupper : ‖B‖ * Real.sin (h / 2) < ‖A‖ / 2 := by
    have hh_le : h ≤ ‖A‖ / (2 * (‖B‖ + 1)) := min_le_right _ _
    have h1 : ‖B‖ * Real.sin (h / 2) ≤ ‖B‖ * (h / 2) := by
      nlinarith [norm_nonneg B]
    have h2 : ‖B‖ * (h / 2) ≤ ‖B‖ * (‖A‖ / (4 * (‖B‖ + 1))) := by
      have hdiv : ‖A‖ / (2 * (‖B‖ + 1)) / 2 = ‖A‖ / (4 * (‖B‖ + 1)) := by
        rw [div_div]
        congr 1
        ring
      have : h / 2 ≤ ‖A‖ / (4 * (‖B‖ + 1)) := by linarith
      nlinarith [norm_nonneg B]
    have h3 : ‖B‖ * (‖A‖ / (4 * (‖B‖ + 1))) < (‖B‖ + 1) * (‖A‖ / (4 * (‖B‖ + 1))) := by
      have hpos_frac : 0 < ‖A‖ / (4 * (‖B‖ + 1)) := div_pos hApos (by positivity)
      nlinarith
    have h4 : (‖B‖ + 1) * (‖A‖ / (4 * (‖B‖ + 1))) = ‖A‖ / 4 := by
      have hne : ‖B‖ + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hlower : ‖A‖ / 2 ≤ ‖A‖ * Real.cos (h / 2) := by nlinarith
  linarith

end OMA.P_mo_350888

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350888.main) := by
  intro hmain
  exact OMA.P_mo_350888.abs_a_not_rational
    (hmain OMA.P_mo_350888.a OMA.P_mo_350888.a_isRational OMA.P_mo_350888.a_radius_eq_one)
