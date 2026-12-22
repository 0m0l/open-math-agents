import OMAStatements.S_mo_69641

namespace OMA.P_mo_69641

open scoped Real
open MeasureTheory OMA.S_mo_69641

local instance positivePeriod : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

private abbrev Torus := AddCircle (2 * π)

private lemma characterNorm (n : ℤ) (t : Torus) :
    ‖fourier n t‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma integrateCharacter (n : ℤ) :
    (∫ t : Torus, fourier n t ∂AddCircle.haarAddCircle) =
      if n = 0 then 1 else 0 := by
  classical
  have h := congrFun (fourierCoeff_fourier (T := 2 * π) n) 0
  simpa [fourierCoeff, fourier_zero, Pi.single_apply, eq_comm, -fourier_apply] using h

private lemma coefficientOfSeries {α : Type*} [Countable α]
    (a : α → ℂ) (d : α → ℤ) (ha : Summable fun i => ‖a i‖)
    (f : Torus → ℂ) (hf : ∀ t, f t = ∑' i, a i * fourier (d i) t) (n : ℤ) :
    fourierCoeff f n = ∑' i : ({i | d i = n} : Set α), a i.1 := by
  classical
  let F (i : α) (t : Torus) := a i * fourier (d i - n) t
  have hcont (i : α) : Continuous (F i) :=
    continuous_const.mul (map_continuous (fourier (d i - n)))
  have hnorm (i : α) (t : Torus) : ‖F i t‖ = ‖a i‖ := by
    simp only [F, norm_mul, characterNorm, mul_one]
  have hpoint (t : Torus) : fourier (-n) t • f t = ∑' i, F i t := by
    rw [hf t, smul_eq_mul, ← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [F]
    rw [sub_eq_add_neg, fourier_add]
    ring
  have hterm (i : α) :
      (∫ t : Torus, F i t ∂AddCircle.haarAddCircle) = if d i = n then a i else 0 := by
    dsimp only [F]
    rw [integral_const_mul, integrateCharacter]
    simp only [sub_eq_zero]
    split_ifs <;> simp
  rw [fourierCoeff, show (fun t : Torus => fourier (-n) t • f t) =
      (fun t => ∑' i, F i t) from funext hpoint]
  rw [← integral_tsum_of_summable_integral_norm
      (fun i => (hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (by simpa only [hnorm, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using ha)]
  rw [show (fun i : α => ∫ t : Torus, F i t ∂AddCircle.haarAddCircle) = _ from funext hterm]
  calc
    (∑' i, if d i = n then a i else 0) =
        ∑' i, ({i | d i = n} : Set α).indicator a i := by
      apply tsum_congr
      intro i
      by_cases hi : d i = n <;> simp [hi]
    _ = _ := (tsum_subtype ({i | d i = n} : Set α) a).symm

private lemma summableCoefficients {α : Type*} [Countable α]
    (a : α → ℂ) (d : α → ℤ) (ha : Summable fun i => ‖a i‖)
    (f : Torus → ℂ) (hf : ∀ t, f t = ∑' i, a i * fourier (d i) t) :
    Summable fun n => ‖fourierCoeff f n‖ := by
  have hpartition : ∀ i : α, ∃! n : ℤ, i ∈ ({j | d j = n} : Set α) := by
    intro i
    exact ⟨d i, rfl, fun _ h => h.symm⟩
  have h := ((summable_partition (fun i => norm_nonneg (a i)) hpartition).mp ha).2
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [coefficientOfSeries a d ha f hf n]
  exact norm_tsum_le_tsum_norm (ha.subtype _)

private noncomputable def expTerm (z : ℂ) (k : ℕ) : ℂ := z ^ k / (Nat.factorial k : ℂ)

private lemma normExpTerm (z : ℂ) (k : ℕ) :
    ‖expTerm z k‖ = ‖z‖ ^ k / (Nat.factorial k : ℝ) := by
  simp [expTerm, norm_pow]

private lemma expTermSummable (z : ℂ) : Summable fun k => ‖expTerm z k‖ := by
  simpa only [normExpTerm] using Real.summable_pow_div_factorial ‖z‖

private lemma expTermSum (z : ℂ) : Complex.exp z = ∑' k, expTerm z k := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rfl

private lemma characterPow (n : ℤ) (k : ℕ) (t : Torus) :
    fourier n t ^ k = fourier (n * (k : ℤ)) t := by
  induction k with
  | zero => simp [fourier_zero, -fourier_apply]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, fourier_add]

private lemma expCharacter (z : ℂ) (n : ℤ) (t : Torus) (k : ℕ) :
    expTerm (z * fourier n t) k = expTerm z k * fourier (n * (k : ℤ)) t := by
  rw [expTerm, expTerm, mul_pow, characterPow]
  ring

private lemma waveTaylor (z : ℂ) (t : Torus) :
    wave z t = ∑' p : ℕ × ℕ, (expTerm (z / 2) p.1 * expTerm (z / 2) p.2) *
      fourier ((p.1 : ℤ) - p.2) t := by
  rw [wave, mul_add, Complex.exp_add, expTermSum, expTermSum,
    tsum_mul_tsum_of_summable_norm (expTermSummable _) (expTermSummable _)]
  apply tsum_congr
  intro p
  rw [expCharacter, expCharacter, one_mul, neg_one_mul, sub_eq_add_neg, fourier_add]
  ring

private lemma besselNormSummable (z : ℂ) : Summable fun n : ℤ => ‖besselI n z‖ :=
  summableCoefficients _ _ ((expTermSummable (z / 2)).mul_norm (expTermSummable (z / 2)))
    (wave z) (waveTaylor z)

private lemma waveSeries (z : ℂ) (t : Torus) :
    wave z t = ∑' n : ℤ, besselI n z * fourier n t := by
  let f : C(Torus, ℂ) := ⟨wave z, Complex.continuous_exp.comp
    (continuous_const.mul ((map_continuous (fourier 1)).add (map_continuous (fourier (-1)))))⟩
  have h : Summable (fourierCoeff f) := (besselNormSummable z).of_norm
  exact (has_pointwise_sum_fourier_series_of_summable h t).tsum_eq.symm

private lemma characterReal (n : ℤ) (t : ℝ) :
    fourier n (t : Torus) = Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I)) := by
  rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private lemma waveReal (z : ℂ) (t : ℝ) :
    wave z (t : Torus) = Complex.exp (z * (Real.cos t : ℂ)) := by
  rw [wave, characterReal, characterReal, Complex.ofReal_cos]
  congr 1
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, ← neg_mul, ← Complex.two_cos]
  ring

private lemma characterReflect (n : ℤ) (t : Torus) :
    fourier n (-t) = fourier (-n) t := by
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

private lemma characterPi (n : ℤ) : fourier n (π : Torus) = (-1 : ℂ) ^ n := by
  rw [characterReal, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma characterShift (n : ℤ) (t : Torus) :
    fourier n ((2 : ℤ) • t + (π : Torus)) = (-1 : ℂ) ^ n * fourier (2 * n) t := by
  rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
    smul_smul, ← fourier_apply, ← fourier_apply, characterPi, mul_comm n 2, mul_comm]

private noncomputable def weight (x y : ℂ) (p : ℤ × ℤ) :=
  besselI p.1 x * (fourier p.2 (π : Torus) * besselI p.2 y)

private lemma weightNormSummable (x y : ℂ) : Summable fun p => ‖weight x y p‖ := by
  have h : Summable fun p : ℤ × ℤ => ‖besselI p.1 x‖ * ‖besselI p.2 y‖ :=
    (besselNormSummable x).mul_of_nonneg (besselNormSummable y)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  simpa only [weight, Complex.norm_mul, characterNorm, one_mul] using h

private def freq (p : ℤ × ℤ) : ℤ := -p.1 + 2 * p.2

private noncomputable def combined (x y : ℂ) (t : Torus) : ℂ :=
  wave x (-t) * wave y ((2 : ℤ) • t + (π : Torus))

private lemma combinedSeries (x y : ℂ) (t : Torus) :
    combined x y t = ∑' p : ℤ × ℤ, weight x y p * fourier (freq p) t := by
  have h (z : ℂ) (u : Torus) : Summable fun n : ℤ => ‖besselI n z * fourier n u‖ := by
    simpa only [norm_mul, characterNorm, mul_one] using besselNormSummable z
  rw [combined, waveSeries x, waveSeries y, tsum_mul_tsum_of_summable_norm (h _ _) (h _ _)]
  apply tsum_congr
  intro p
  rw [characterReflect, characterShift, freq, fourier_add, weight, characterPi]
  ring

private def zeroFiberEquiv : ℤ ≃ {p : ℤ × ℤ // freq p = 0} where
  toFun n := ⟨(2 * n, n), by simp [freq]⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · have hp := p.2
      simp only [freq] at hp
      dsimp
      omega
    · rfl

private lemma combinedReal (x y : ℂ) (t : ℝ) :
    combined x y (t : Torus) = Complex.exp (x * (Real.cos t : ℂ) -
      y * (Real.cos (2 * t) : ℂ)) := by
  rw [combined, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_zsmul,
    ← QuotientAddGroup.mk_add, waveReal, waveReal, ← Complex.exp_add, Real.cos_neg]
  have ht : (2 : ℤ) • t = 2 * t := by simp [zsmul_eq_mul]
  rw [ht, Real.cos_add_pi, Complex.ofReal_neg]
  congr 1
  ring

theorem evaluate (x y : ℂ) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * besselI (2 * n) x * besselI n y)
      ((1 / (2 * π) : ℝ) • ∫ t in (0 : ℝ)..2 * π,
        Complex.exp (x * (Real.cos t : ℂ) - y * (Real.cos (2 * t) : ℂ))) := by
  have h := (weightNormSummable x y).of_norm.subtype {p | freq p = 0}
  have hs := zeroFiberEquiv.hasSum_iff.mpr h.hasSum
  have he := coefficientOfSeries _ _ (weightNormSummable x y) _ (combinedSeries x y) 0
  change HasSum (fun n : ℤ => weight x y (2 * n, n))
    (∑' p : ({p | freq p = 0} : Set (ℤ × ℤ)), weight x y p.1) at hs
  rw [← he, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add] at hs
  simpa only [weight, characterPi, mul_assoc, mul_left_comm, neg_zero, fourier_zero, one_smul,
    combinedReal] using hs

end OMA.P_mo_69641

theorem OMA.solution : type_of% @OMA.S_mo_69641.main := OMA.P_mo_69641.evaluate
