import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# From weight-two Fourier coefficients to Hasse–Weil continuation

Credit: @kumagi

Use Parseval at height 1/N to control the first N squared coefficients.
This obtains absolute convergence on the required half-plane from the
cusp form alone. We prove the Fourier transfer identities for the Hecke
operator and use the quadratic Euler recurrence to recover every positive
coefficient. The two inputs are modularity statements about rational curves.
No summability or continuation is assumed.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H2_R1_H2_R1

open Finset Filter Asymptotics UpperHalfPlane MeasureTheory Complex MatrixGroups
open scoped Real Topology

section Fourier

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

omit [Γ.IsArithmetic] in
/-- Coefficients on a horizontal line at height t differ from the
q-expansion coefficients by an exponential factor. -/
private lemma horizontal_coeff (f : CuspForm Γ 2) (hw : Γ.strictWidthInfty = 1)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (qExpansion 1 f).coeff n = (Real.exp (2*π*n*t) : ℂ) *
      fourierCoeffOn (show (0:ℝ) < 1 by norm_num)
        (fun u => f ⟨u+t*Complex.I, by simpa using ht⟩) n := by
  have hΓ : (1:ℝ) ∈ Γ.strictPeriods := hw ▸ Γ.strictWidthInfty_mem_strictPeriods
  rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral f zero_lt_one hΓ n ht,
    fourierCoeffOn_eq_integral]
  simp only [sub_zero,ofReal_one,div_one,one_mul,one_smul,smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  rw [← mul_assoc, fourier_coe_apply, ofReal_exp]
  simp only [Function.Periodic.qParam,ofReal_one,div_one,one_div,← Complex.exp_nat_mul,
    ← Complex.exp_neg,← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (-2 * π * (n:ℂ) * t) * Complex.I_sq

private lemma parseval_bound (g : ℝ → ℂ) (hg : Continuous g) (B : ℝ)
    (hb : ∀ u, ‖g u‖ ≤ B) (S : Finset ℕ) :
    (∑ n ∈ S, ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) g n‖^2) ≤ B^2 := by
  have ht : MemLp g 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    MemLp.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hb)
  have hs := hasSum_sq_fourierCoeffOn zero_lt_one ht
  have le := hs.summable.sum_le_tsum (S.image (Nat.cast : ℕ → ℤ))
    (fun _ _ => sq_nonneg _)
  rw [sum_image (Nat.cast_injective.injOn), hs.tsum_eq] at le
  simp only [sub_zero, inv_one, one_smul] at le
  refine le.trans ?_
  calc
    _ ≤ ∫ _ : ℝ in (0:ℝ)..1, B^2 := by
      exact intervalIntegral.integral_mono_on zero_le_one
        ((hg.norm.pow 2).intervalIntegrable _ _) (intervalIntegrable_const)
        (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
    _ = _ := by simp

/-- A mean-square bound with a constant independent of N. -/
theorem horizontal_parseval (f : CuspForm Γ 2) (hw : Γ.strictWidthInfty = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 0 < N →
      (∑ n ∈ Icc 1 N, ‖(qExpansion 1 f).coeff n‖^2) ≤ (B*N)^2 := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound f
  refine ⟨Real.exp (2*π)*|C|,by positivity,?_⟩
  intro N hn
  let t : ℝ := 1 / (N : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  let g := fun u : ℝ => f ⟨u+t*Complex.I,by simpa using ht⟩
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have bound (u : ℝ) : ‖g u‖ ≤ |C| * N := by
    have hh := hC ⟨u+t*Complex.I, by simpa using ht⟩
    have im : (⟨u+t*Complex.I, by simpa using ht⟩ : ℍ).im = t := by
      change ((u:ℂ)+t*Complex.I).im = t
      simp
    rw [im] at hh
    change ‖g u‖ ≤ C / t ^ ((↑(2 : ℤ) : ℝ) / 2) at hh
    norm_num only [Int.cast_ofNat, div_self (by norm_num : (2:ℝ) ≠ 0), Real.rpow_one] at hh
    rw [show C/t = C * N by simp [t,div_eq_mul_inv]] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hp := parseval_bound g hg (|C| * N) bound (Icc 1 N)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, Real.exp (2*π)^2 *
        ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) g n‖^2 := by
      apply sum_le_sum
      intro n h
      have hle : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp h).2
      have ht' : (n:ℝ)*t ≤ 1 := by
        dsimp only [t]
        rw [mul_one_div,div_le_one (by positivity : (0:ℝ) < N)]
        exact hle
      rw [horizontal_coeff f hw n ht, norm_mul, norm_real, Real.norm_of_nonneg
        (Real.exp_pos _).le, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_le_exp, mul_assoc (2*π)]
      exact mul_le_of_le_one_right (by positivity) ht'
    _ ≤ Real.exp (2*π)^2 * (|C| * N)^2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by ring


/-- The mean-square estimate gives the exponent 3/2 for the absolute
first moment, without a pointwise bound for individual eigenvalues. -/
theorem cusp_coeff_sum (f : CuspForm Γ 2) (hw : Γ.strictWidthInfty = 1) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, ‖(qExpansion 1 f).coeff n‖)
      =O[atTop] fun N => (N : ℝ) ^ (3/2 : ℝ) := by
  obtain ⟨B,hB,mean⟩ := horizontal_parseval f hw
  refine Asymptotics.isBigO_iff.mpr ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  have cs := sum_mul_sq_le_sq_mul_sq (Icc 1 N) (fun _ => (1:ℝ))
    (fun n => ‖(qExpansion 1 f).coeff n‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
    Nat.add_sub_cancel] at cs
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  refine cs.trans ((mul_le_mul_of_nonneg_left (mean N hn) (Nat.cast_nonneg N)).trans_eq ?_)
  rw [mul_pow B, mul_pow B, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
    show (3/2 : ℝ) * ↑(2:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  ring

theorem cusp_abscissa (f : CuspForm Γ 2) (hw : Γ.strictWidthInfty = 1) :
    LSeries.abscissaOfAbsConv (fun n => (qExpansion 1 f).coeff n) ≤
      ((3/2 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact LSeriesSummable_of_sum_norm_bigO (cusp_coeff_sum f hw) (by norm_num)
    (by simpa using hy)

/-- Hecke's formula starts on Re s > 2. Both functions are holomorphic
on the larger half-plane by the mean-square argument, so agree there. -/
theorem cusp_series (f : CuspForm Γ 2) (hw : Γ.strictWidthInfty = 1)
    (s : ℂ) (hs : 3/2 < s.re) :
    ModularForm.L (two_pos : (0:ℤ) < 2) f s =
      LSeries (fun n => (qExpansion 1 f).coeff n) s := by
  let a := fun n => (qExpansion 1 f).coeff n
  let F := ModularForm.L (two_pos : (0:ℤ) < 2) f
  let U := {z : ℂ | 3/2 < z.re}
  have hF : AnalyticOnNhd ℂ F U := fun z _ =>
    (CuspForm.differentiable_L (two_pos : (0:ℤ) < 2) f).analyticAt z
  have hA : AnalyticOnNhd ℂ (LSeries a) U := by
    intro z hz
    exact LSeries_analyticOnNhd a z (lt_of_le_of_lt (cusp_abscissa f hw)
      (EReal.coe_lt_coe_iff.mpr hz))
  have hU : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (3/2)).isPreconnected
  have h₀ : (3:ℂ) ∈ U := by norm_num [U]
  refine hF.eqOn_of_preconnected_of_eventuallyEq hA hU h₀ ?_ hs
  filter_upwards [(Complex.isOpen_re_gt 2).mem_nhds
    (show (3:ℂ) ∈ {z : ℂ | 2 < z.re} by norm_num)] with z hz
  change 2 < z.re at hz
  have h := CuspForm.hasSum_L (two_pos : (0:ℤ) < 2) f (s := z) (by norm_num; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hne : z ≠ 0 := by rintro rfl; norm_num at hz
  have term : LSeries.term a z = fun n => a n / (n:ℂ)^z := by
    funext n
    by_cases hn : n = 0
    · subst n; simp [Complex.zero_cpow hne]
    · exact LSeries.term_of_ne_zero hn a z
  change F z = ∑' n, LSeries.term a z n
  rw [term]
  exact h.tsum_eq.symm

end Fourier


/- Arithmetic ingredients from LaplaceCMBridge in the merged CM sibling.
The sibling credits the following earlier reduction. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7228037465ed5627b50dadee03aecc5d05c1429/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.lean (via LTS Wiki)
namespace LocalData
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R1.H1.R1.lean
section PrimePowers

/- ### Prime power coefficients of the L-function

The prime-power argument comes from OMAHecke via the merged CM sibling. -/

open IsDedekindDomain NumberField ArithmeticFunction

/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

/-- A local factor at a prime `q` looks like the unit on the powers of another prime `p`. -/
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- The residue field at a finite place of the rationals has as many elements as the prime. -/
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- Only finitely many finite places of the rationals have a residue field of bounded size. -/
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

/-- The coefficients of the inverse of `1 - a T + c T ^ 2`. -/
theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of the local power series. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The coefficient of the L-function at a prime power is the coefficient of the local power
series at that prime. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end PrimePowers

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R1.H1.R1.lean
section LocalFactor

/- ### The local factor at a prime -/

/-- A Weierstrass curve over a finite ring has finitely many points: a point is determined by its
coordinates, the point at infinity being sent to `none`. -/
theorem finite_affinePoint {k : Type*} [CommRing k] [Finite k] (W : WeierstrassCurve.Affine k) :
    Finite W.Point := by
  refine Finite.of_injective (fun P : W.Point ↦ (match P with
    | .zero => none
    | .some x y _ => some (x, y) : Option (k × k))) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simp at hPQ
  · simp at hPQ
  · simp only [Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

/-- The number of points of a Weierstrass curve over a finite ring is positive: there is the
point at infinity. -/
theorem card_affinePoint_pos {k : Type*} [CommRing k] [Finite k]
    (W : WeierstrassCurve.Affine k) : 0 < Nat.card W.Point := by
  have hfin : Finite W.Point := finite_affinePoint W
  have hne : Nonempty W.Point := ⟨WeierstrassCurve.Affine.Point.zero⟩
  exact Nat.card_pos

/-- The value of `T ^ 2 - a T + q` at `T = q`, when `a = q + 1 - N` with `N` positive: it is
`N * q`. -/
theorem quadratic_good_ne_zero {q N : ℤ} (hq : 1 < q) (hN : 0 < N) :
    q ^ 2 - (q + 1 - N) * q + q ≠ 0 := by
  have h : q ^ 2 - (q + 1 - N) * q + q = N * q := by ring
  rw [h]
  exact mul_ne_zero hN.ne' (by omega)

/-- The value of `T ^ 2 - a T` at `T = q`, when `a < q`: it is `(q - a) * q`. -/
theorem quadratic_bad_ne_zero {q a : ℤ} (hq : 1 < q) (ha : a < q) :
    q ^ 2 - a * q + 0 ≠ 0 := by
  have h : q ^ 2 - a * q + 0 = (q - a) * q := by ring
  rw [h]
  exact mul_ne_zero (by omega) (by omega)

/-- The local polynomial is `1 - a T + c T ^ 2`, with `c` the size `q` of the residue field or
`c = 0`, and it does not vanish at `T = 1 / q`, that is, `q ^ 2 - a q + c` is not zero. -/
theorem exists_localPolynomial_eq_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ a c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      W.localPolynomial R =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        a * (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  have hq' : (1 : ℤ) < (Nat.card (IsLocalRing.ResidueField R) : ℤ) := by exact_mod_cast hq
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · -- good reduction: `a = q + 1 - N` and `c = q`, with `N` the number of points
    have hN : (0 : ℤ) < (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) := by
      exact_mod_cast card_affinePoint_pos ((W.minimal R).reduction R).toAffine
    exact ⟨_, _, Or.inl rfl, rfl, quadratic_good_ne_zero hq' hN⟩
  · -- split multiplicative reduction: `a = 1` and `c = 0`
    exact ⟨1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' hq'⟩
  · -- nonsplit multiplicative reduction: `a = -1` and `c = 0`
    exact ⟨-1, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩
  · -- additive reduction: `a = 0` and `c = 0`
    exact ⟨0, 0, Or.inr rfl, by simp, quadratic_bad_ne_zero hq' (by omega)⟩

/-- The coefficients of the local power series satisfy a recurrence of order two, whose
characteristic polynomial `T ^ 2 - a T + c` does not vanish at the size `q` of the residue field;
here `a` is the coefficient of index one and `c = q` or `c = 0`. -/
theorem exists_localPowerSeries_recurrence_of_card (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      (∀ k, PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          PowerSeries.coeff (k + 1) (W.localPowerSeries R)
            - c * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ 2 -
        PowerSeries.coeff 1 (W.localPowerSeries R) *
          (Nat.card (IsLocalRing.ResidueField R) : ℤ) + c ≠ 0 := by
  obtain ⟨a, c, hc, hP, hne⟩ := exists_localPolynomial_eq_of_card R W hq
  have hmul : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
    rw [← hP]
    unfold WeierstrassCurve.localPowerSeries
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    rw [hP]
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a c _ hmul
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [h1]
    exact hrec k
  · rw [h1]
    exact hne

/-- The local factor of the L-function of a Weierstrass curve over the rationals at a prime p is 1 - a T + c T ^ 2 with c = p or c = 0, and it does not vanish at T = 1 / p. -/
theorem LFunction_local (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      (∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - c * E.LFunction (p ^ k)) ∧
      (p : ℤ) ^ 2 - E.LFunction p * p + c ≠ 0 := by
  set P : Nat.Primes := ⟨p, hp⟩
  set v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm P with hv₀
  have hcard : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [card_residueField, hv₀, Equiv.apply_symm_apply]
  obtain ⟨c, hc, hrec, hne⟩ := exists_localPowerSeries_recurrence_of_card
    (v₀.adicCompletionIntegers ℚ) (E.baseChange (v₀.adicCompletion ℚ))
    (by rw [hcard]; exact hp.one_lt)
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E P k
  have h1 : E.LFunction p = PowerSeries.coeff 1
      ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
    have h := hpow 1
    rwa [pow_one] at h
  rw [hcard] at hc hne
  refine ⟨c, hc, fun k ↦ ?_, ?_⟩
  · rw [hpow, hpow, hpow, h1]
    exact hrec k
  · rw [h1]
    exact hne

end LocalFactor




-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R1.H1.R1.lean
/-- The local factors of the L-function are multiplicative. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _

end LocalData

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

/-- Matching the Hecke relation with the first two local coefficients
determines every positive coefficient. -/
private lemma identify (E : WeierstrassCurve ℚ) (a : ℕ → ℂ)
    (h1 : a 1 = 1)
    (h : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      (E.LFunction p : ℂ) * a n = a (p*n) +
        ((E.LFunction p : ℂ)^2 - E.LFunction (p^2)) * (if p ∣ n then a (n/p) else 0)) :
    ∀ n : ℕ, n ≠ 0 → a n = (E.LFunction n : ℂ) := by
  have mult := LocalData.isMultiplicative_LFunction E
  intro n
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp [h1,mult.map_one]
  | prime_pow_mul m p r hp hpm _ ih =>
    intro hn
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    obtain ⟨c,_,recp,_⟩ := LocalData.LFunction_local E hp
    have cval : (E.LFunction p : ℂ)^2 - E.LFunction (p^2) = c := by
      have h0 := recp 0
      simp only [zero_add,pow_one,pow_zero,mult.map_one,mul_one] at h0
      rw [h0]
      push_cast
      ring
    have power (k : ℕ) : a (p^k*m) = (E.LFunction (p^k) : ℂ) * a m := by
      induction k using Nat.twoStepInduction with
      | zero => simp [mult.map_one]
      | one =>
        have he := h p hp m (Nat.pos_of_ne_zero hm)
        rw [if_neg hpm, mul_zero, add_zero] at he
        simpa using he.symm
      | more i hi hi' =>
        have eq : p^(i+1)*m = p*(p^i*m) := by rw [pow_succ',mul_assoc]
        have dv : p ∣ p^(i+1)*m := eq.symm ▸ Nat.dvd_mul_right p (p^i*m)
        have div : p^(i+1)*m/p = p^i*m := by rw [eq,Nat.mul_div_cancel_left _ hp.pos]
        have pos := hp.pos
        have hm' := Nat.pos_of_ne_zero hm
        have he := h p hp (p^(i+1)*m) (by positivity)
        rw [if_pos dv, div, hi, hi', cval] at he
        rw [recp i, pow_succ' p (i+1),mul_assoc]
        push_cast
        linear_combination -he
    rw [power, ih hm, mult.map_mul_of_coprime
      ((hp.coprime_iff_not_dvd.mpr hpm).pow_left r), Int.cast_mul]

-- Adapted from the degree transport in the ancestor reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R4.lean
private lemma torsion_transport {K : Type} [Field K] [DecidableEq K]
    (e : K ≃+* ℚ) (E : WeierstrassCurve.Affine K)
    (h : ∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) :
    ∀ P : (E.map e.toRingHom).Point, (2 : ℕ) • P = 0 → P = 0 := by
  let _ : Algebra K ℚ := e.toRingHom.toAlgebra
  let eAlg : K ≃ₐ[K] ℚ := { e with commutes' := fun _ ↦ rfl }
  have hbase : ∀ P : (E.baseChange K).Point, (2 : ℕ) • P = 0 → P = 0 := by
    rw [show E.baseChange K = E from WeierstrassCurve.map_id E]
    exact h
  change ∀ P : (E.baseChange ℚ).Point, (2 : ℕ) • P = 0 → P = 0
  intro P hP
  let φ : (E.baseChange ℚ).Point →+ (E.baseChange K).Point :=
    WeierstrassCurve.Affine.Point.map eAlg.symm.toAlgHom
  have inj : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective _
  apply inj
  rw [map_zero]
  exact hbase _ (by rw [← map_nsmul, hP, map_zero])



section Hecke

open intervalIntegral

private lemma coeff_integral (g : ℝ → ℂ) (n : ℕ) :
    fourierCoeffOn (show (0:ℝ) < 1 by norm_num) g n =
      ∫ x : ℝ in (0:ℝ)..1, Complex.exp (-(n:ℂ)*(2*π*Complex.I)*x) * g x := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul,smul_eq_mul,fourier_coe_apply,ofReal_one]
  congr 1
  funext x
  push_cast
  ring_nf

private lemma shift_phase (n b : ℕ) :
    Complex.exp (-(n:ℂ)*(2*π*Complex.I)*b) = 1 := by
  rw [show -(n:ℂ)*(2*π*Complex.I)*b = -(↑(n*b : ℕ)*(2*π*Complex.I)) by push_cast; ring,
    Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

/-- Averaging over the p branches of the covering x ↦ px picks out
the coefficients at indices divisible by p. -/
theorem coeff_trace (g : ℝ → ℂ) (hg : Continuous g) (p n : ℕ) (hp : 0 < p) :
    fourierCoeffOn (show (0:ℝ) < 1 by norm_num)
      (fun x => (p:ℂ)⁻¹ * ∑ b ∈ range p, g ((x+b)/p)) n =
      fourierCoeffOn (show (0:ℝ) < 1 by norm_num) g ↑(p*n : ℕ) := by
  let F := fun x : ℝ => Complex.exp (-↑(p*n : ℕ)*(2*π*Complex.I)*x) * g x
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have changeVar (b : ℕ) (x : ℝ) :
      Complex.exp (-(n:ℂ)*(2*π*Complex.I)*x) * g ((x+b)/p) =
      F ((b:ℝ)/p+x/p) := by
    dsimp [F]
    rw [show (x+(b:ℝ))/p = (b:ℝ)/p+x/p by rw [add_comm, add_div]]
    congr 1
    rw [show -↑(p*n : ℕ)*(2*π*Complex.I)*↑((b:ℝ)/p+x/p) =
        -(n:ℂ)*(2*π*Complex.I)*x + -(n:ℂ)*(2*π*Complex.I)*b by
          push_cast; field_simp; ring,
      Complex.exp_add, shift_phase, mul_one]
  rw [fourierCoeffOn.const_mul,coeff_integral,coeff_integral]
  simp_rw [mul_sum, changeVar]
  rw [integral_finsetSum (fun b _ => Continuous.intervalIntegrable (by fun_prop) _ _),mul_sum]
  let a := fun b : ℕ => (b:ℝ)/p
  have sum := sum_integral_adjacent_intervals (μ := volume) (a := a)
    (n := p) (fun i _ => hF.intervalIntegrable (a i) (a (i+1)))
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a p = 1 := div_self (by positivity)
  rw [h0,h1] at sum
  refine Eq.trans ?_ sum
  apply sum_congr rfl
  intro b _
  have hsub := inv_smul_integral_comp_add_div (a := 0) (b := 1) F (p:ℝ) ((b:ℝ)/p)
  simpa only [a,real_smul,ofReal_inv,ofReal_natCast,zero_div,add_zero,Nat.cast_add,
    Nat.cast_one,add_div] using hsub

private lemma coeff_vanish (g : ℝ → ℂ) (p n : ℕ) (hp : 0 < p)
    (hg : Function.Periodic g 1) (hn : ¬ p ∣ n) :
    fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (fun x => g (p*x)) n = 0 := by
  let K := fun x : ℝ => Complex.exp (-(n:ℂ)*(2*π*Complex.I)*x)
  let F := fun x : ℝ => K x * g (p*x)
  have hadd (x y : ℝ) : K (x+y) = K x * K y := by
    simp only [K,ofReal_add,mul_add,Complex.exp_add]
  have per : Function.Periodic F 1 := by
    intro x
    have hk : K 1 = 1 := by simpa [K] using shift_phase n 1
    have hgp : Function.Periodic g (p:ℝ) := by simpa using hg.nat_mul p
    dsimp only [F]
    rw [hadd,hk,mul_one,mul_add,mul_one,hgp]
  let u := 1/(p:ℝ)
  have scale (x : ℝ) : F (x+u) = K u * F x := by
    have hpu : (p:ℝ)*u=1 := by dsimp [u]; field_simp
    dsimp only [F]
    rw [hadd,mul_add,hpu,hg]
    ring
  have hne : K u ≠ 1 := by
    intro he
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
    have hc : (2*π*Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have eq : -(n:ℂ) * (u:ℂ) = k := by
      apply mul_right_cancel₀ hc
      rw [← hk]; ring
    dsimp [u] at eq
    push_cast at eq
    have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp at eq
    apply hn
    apply Int.natCast_dvd_natCast.mp
    refine ⟨-k,?_⟩
    have ee : (n:ℂ) = (p:ℂ)*(-k) := by linear_combination -eq
    exact_mod_cast ee
  have hi : K u * (∫ x in (0:ℝ)..1, F x) = 1 * (∫ x in (0:ℝ)..1, F x) := by
    rw [← intervalIntegral.integral_const_mul,one_mul]
    simp_rw [← scale]
    rw [integral_comp_add_right,zero_add,add_comm (1:ℝ) u]
    simpa only [zero_add] using per.intervalIntegral_add_eq u 0
  rw [coeff_integral]
  exact (mul_eq_mul_right_iff.mp hi).resolve_left hne


theorem coeff_dilate (h : ℝ → ℂ) (hc : Continuous h) (hh : Function.Periodic h 1)
    (p n : ℕ) (hp : 0 < p) :
    fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (fun x => h (p*x)) n =
      if p ∣ n then fourierCoeffOn (show (0:ℝ) < 1 by norm_num) h ↑(n/p : ℕ) else 0 := by
  split
  · rename_i hd
    have he := coeff_trace (fun x => h (p*x)) (by fun_prop) p (n/p) hp
    rw [Nat.mul_div_cancel' hd] at he
    have hi (x : ℝ) : (p:ℂ)⁻¹ * (∑ b ∈ range p, h ((p:ℝ) * ((x+b)/p))) = h x := by
      have aux (b : ℕ) : h ((p:ℝ) * ((x+b)/p)) = h x := by
        have hper : Function.Periodic h (b:ℝ) := by simpa using hh.nat_mul b
        rw [mul_div_cancel₀ _ (by positivity : (p : ℝ) ≠ 0)]
        exact hper x
      simp_rw [aux]
      rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne')]
    simp_rw [hi] at he
    exact he.symm
  · exact coeff_vanish h p n hp hh (by assumption)

theorem transfer (g h : ℝ → ℂ) (hg : Continuous g) (hc : Continuous h)
    (hh : Function.Periodic h 1) (p : ℕ) (hp : p.Prime) (δ : ℂ) (n : ℕ) (_hn : 0 < n) :
    let C := fourierCoeffOn (E := ℂ) (show (0:ℝ) < 1 by norm_num)
    C (fun x => (p:ℂ)⁻¹ * (∑ b ∈ range p, g ((x+b)/p)) + δ*h (p*x)) n =
      C g (↑(p*n : ℕ)) + δ * (if p ∣ n then C h (↑(n/p : ℕ)) else 0) := by
  dsimp only
  rw [← coeff_trace g hg p n hp.pos,← coeff_dilate h hc hh p n hp.pos,
    ← fourierCoeffOn.const_mul,coeff_integral,coeff_integral,coeff_integral]
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

end Hecke


/-- The modularity input in the absence of trivial local Euler factors.
Only the Hecke identity on the line of height one is required. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    (∀ p : ℕ, p.Prime → E.LFunction p ≠ 0 ∨ E.LFunction (p^2) ≠ 0) →
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
      ∃ f : CuspForm Γ 2, (qExpansion 1 f).coeff 1 = 1 ∧
      let F := fun (t x : ℝ) => f (ofComplex (x+t*Complex.I))
      ∀ p : ℕ, p.Prime → ∀ x : ℝ,
        (E.LFunction p : ℂ) * F 1 x =
          (p:ℂ)⁻¹ * (∑ b ∈ range p, F (1/p) ((x+b)/p)) +
          ((E.LFunction p : ℂ)^2 - E.LFunction (p^2)) * F p (p*x)

/-- Modularity in the presence of a trivial local factor. In the local
quadratic recurrence this is detected by two consecutive zero coefficients. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    (∃ p : ℕ, p.Prime ∧ E.LFunction p = 0 ∧ E.LFunction (p^2) = 0) →
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
      ∃ f : CuspForm Γ 2, (qExpansion 1 f).coeff 1 = 1 ∧
      let F := fun (t x : ℝ) => f (ofComplex (x+t*Complex.I))
      ∀ p : ℕ, p.Prime → ∀ x : ℝ,
        (E.LFunction p : ℂ) * F 1 x =
          (p:ℂ)⁻¹ * (∑ b ∈ range p, F (1/p) ((x+b)/p)) +
          ((E.LFunction p : ℂ)^2 - E.LFunction (p^2)) * F p (p*x)

lemma coeff_mul (r : ℂ) (g : ℝ → ℂ) (n : ℕ) :
    fourierCoeffOn (show (0:ℝ) < 1 by norm_num) (fun x => r * g x) n =
    r * fourierCoeffOn (show (0:ℝ) < 1 by norm_num) g n := by
  exact fourierCoeffOn.const_mul g r n zero_lt_one

private lemma modular_coeffs (E : WeierstrassCurve ℚ)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    (f : CuspForm Γ 2) (h1 : (qExpansion 1 f).coeff 1 = 1)
    (he : let F := fun (t x : ℝ) => f (ofComplex (x+t*Complex.I))
          ∀ p : ℕ, p.Prime → ∀ x : ℝ,
            (E.LFunction p : ℂ) * F 1 x =
              (p:ℂ)⁻¹ * (∑ b ∈ range p, F (1/p) ((x+b)/p)) +
              ((E.LFunction p : ℂ)^2 - E.LFunction (p^2)) * F p (p*x)) :
    ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  let F := fun (t x : ℝ) => f (ofComplex (x+t*Complex.I))
  have line (t : ℝ) (ht : 0 < t) : F t = fun x : ℝ => f ⟨x+t*Complex.I,by simpa using ht⟩ := by
    funext x
    exact congrArg f (ofComplex_apply_of_im_pos (by simpa using ht))
  have cont (t : ℝ) (ht : 0 < t) : Continuous (F t) := by
    rw [line t ht]
    fun_prop
  have per (t : ℝ) : Function.Periodic (F t) 1 := by
    have hΓ : (1:ℝ) ∈ Γ.strictPeriods := hw ▸ Γ.strictWidthInfty_mem_strictPeriods
    have hh := SlashInvariantFormClass.periodic_comp_ofComplex f hΓ
    intro x
    dsimp [F]
    rw [ofReal_add, add_right_comm]
    exact hh _
  let C := fourierCoeffOn (E := ℂ) (show (0:ℝ) < 1 by norm_num)
  have coef (n : ℕ) (t : ℝ) (ht : 0 < t) :
      (qExpansion 1 f).coeff n = (Real.exp (2*π*n*t) : ℂ) * C (F t) n := by
    rw [line t ht]
    exact horizontal_coeff f hw n ht
  apply identify E (fun n => (qExpansion 1 f).coeff n) h1
  intro p hp n hn
  let δ := (E.LFunction p : ℂ)^2 - E.LFunction (p^2)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hdiv := one_div_pos.mpr hp0
  have hline : (E.LFunction p : ℂ) * C (F 1) n =
      C (F (1/p)) ↑(p*n : ℕ) + δ * (if p ∣ n then C (F p) ↑(n/p : ℕ) else 0) := by
    have hfun : (fun x => (E.LFunction p : ℂ) * F 1 x) =
        fun x => (p:ℂ)⁻¹ * (∑ b ∈ range p, F (1/p) ((x+b)/p)) + δ*F p (p*x) :=
      funext (he p hp)
    dsimp only [C]
    rw [← coeff_mul, hfun]
    exact transfer _ _ (cont _ hdiv) (cont _ hp0) (per _) p hp δ n hn
  have eq : 2*π*↑(p*n : ℕ)*(1/(p:ℝ)) = 2*π*n*1 := by
    push_cast
    field_simp
  rw [coef n 1 one_pos, coef (p*n) _ hdiv,eq]
  by_cases hpn : p ∣ n
  · have eq' : 2*π*↑(n/p : ℕ)*(p:ℝ) = 2*π*n*1 := by
      rw [mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hpn,mul_one]
    rw [if_pos hpn,coef (n/p) _ hp0,eq']
    rw [if_pos hpn] at hline
    dsimp only [δ] at hline
    linear_combination (Real.exp (2*π*n*1) : ℂ) * hline
  · rw [if_neg hpn] at hline ⊢
    dsimp only [δ] at hline
    linear_combination (Real.exp (2*π*n*1) : ℂ) * hline


/-- The resulting continuation is entire. -/
theorem entire_of_inputs (h₁ : H1) (h₂ : H2)
    {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hd : Module.finrank ℚ K = 1) (hj : E.j ≠ 0) (hj' : E.j ≠ 1728)
    (ht : ∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) :
    ∃ L, HasseWeil.HasAnalyticContinuation E L := by
  let e := (RingEquiv.ofBijective (algebraMap ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)).symm
  let W := E.map e.toRingHom
  have h0 : W.j ≠ 0 := by
    unfold W
    rw [WeierstrassCurve.map_j]
    exact fun h => hj (e.injective (h.trans (map_zero e).symm))
  have h1728 : W.j ≠ 1728 := by
    unfold W
    rw [WeierstrassCurve.map_j]
    exact fun h => hj' (e.injective (h.trans (map_natCast e 1728).symm))
  have tors := torsion_transport e E ht
  have modular :
      ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
        ∃ f : CuspForm Γ 2, (qExpansion 1 f).coeff 1 = 1 ∧
        let F := fun (t x : ℝ) => f (ofComplex (x+t*Complex.I))
        ∀ p : ℕ, p.Prime → ∀ x : ℝ,
          (W.LFunction p : ℂ) * F 1 x =
            (p:ℂ)⁻¹ * (∑ b ∈ range p, F (1/p) ((x+b)/p)) +
            ((W.LFunction p : ℂ)^2 - W.LFunction (p^2)) * F p (p*x) := by
    by_cases h : ∀ p : ℕ, p.Prime → W.LFunction p ≠ 0 ∨ W.LFunction (p^2) ≠ 0
    · exact h₁ W h0 h1728 tors h
    · push Not at h
      exact h₂ W h0 h1728 tors h
  obtain ⟨Γ,hΓ,hw,f,h1,he⟩ := modular
  let _ : Γ.IsArithmetic := hΓ
  have eq := modular_coeffs W hw f h1 he
  refine ⟨ModularForm.L (two_pos : (0:ℤ) < 2) f,
    fun s => (CuspForm.differentiable_L (two_pos : (0:ℤ) < 2) f).analyticAt s,?_⟩
  intro s hs
  rw [cusp_series f hw s hs]
  unfold WeierstrassCurve.LSeries
  rw [OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.LFunction_eq_of_ringEquiv e E]
  exact LSeries_congr (fun {n} hn => eq n hn) s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ K _ _ _ E _ hd hj hj' ht
  obtain ⟨L,hL⟩ := entire_of_inputs h₁ h₂ E hd hj hj' ht
  exact ⟨L,hL.hasMeromorphicContinuation⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1_H2_R1_H2_R1
