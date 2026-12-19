import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1
import Mathlib

/-! The gamma kernel admits a holomorphic extension on the right half-plane.
At positive arguments a coarse polynomial bound on the Euler coefficients
suffices, so no Hasse estimate or functional equation is needed. -/

section

open Filter Set

/- Residue-field comparison for completions. The three lemmas below are from
Michael Stoll and contributors, EllipticCurves c4c72f486112ab61eca3b1a69135ec06789897f8
(Mathlib/Basic.lean and Mathlib/AdicCompletionExtension.lean, Apache-2.0), as
assembled by carterleffen in the merged R3.H1.R1.H1 convergence proof. -/

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end IsDedekindDomain.HeightOneSpectrum

end

namespace BSDEulerConvergence3

open ArithmeticFunction Filter Finset
open scoped Topology BigOperators

noncomputable def weight (σ : ℝ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℝ where
  toFun n := |(f n : ℝ)| * (n : ℝ)^(-σ)
  map_zero' := by simp

lemma weight_nonneg (σ : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : 0 ≤ weight σ f n := by
  change 0 ≤ |(f n : ℝ)| * (n : ℝ)^(-σ)
  positivity

private lemma weight_one (σ : ℝ) : weight σ 1 = 1 := by
  ext n
  by_cases h : n = 1
  · simp [h, weight]
  · simp [weight, one_apply_ne h]

private lemma weight_mul_le (σ : ℝ) (f g : ArithmeticFunction ℤ) (n : ℕ) :
    weight σ (f * g) n ≤ (weight σ f * weight σ g) n := by
  change |(((f * g) n : ℤ) : ℝ)| * (n : ℝ)^(-σ) ≤ _
  rw [mul_apply, mul_apply, Int.cast_sum]
  simp only [Int.cast_mul]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hn : i.1 * i.2 = n := (Nat.mem_divisorsAntidiagonal.mp hi).1
  conv_lhs => rw [← hn, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), abs_mul]
  change _ ≤ |(f i.1 : ℝ)| * (i.1 : ℝ)^(-σ) * (|(g i.2 : ℝ)| * (i.2 : ℝ)^(-σ))
  exact le_of_eq (by ring)

private lemma mul_ineq {A B C D : ArithmeticFunction ℝ}
    (hA : ∀ n, 0 ≤ A n) (hD : ∀ n, 0 ≤ D n)
    (hAB : ∀ n, A n ≤ B n) (hCD : ∀ n, C n ≤ D n) (n : ℕ) :
    (A * C) n ≤ (B * D) n := by
  rw [mul_comm A C, mul_comm B D, mul_apply, mul_apply]
  exact sum_le_sum fun i _ ↦ mul_le_mul (hCD _) (hAB _) (hA _) (hD _)

private lemma mul_nonneg_coeff {A B : ArithmeticFunction ℝ}
    (ha : ∀ n, 0 ≤ A n) (hb : ∀ n, 0 ≤ B n) (n : ℕ) : 0 ≤ (A * B) n := by
  rw [mul_apply]
  exact sum_nonneg fun i _ ↦ mul_nonneg (ha _) (hb _)

private lemma prod_nonneg_coeff {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℝ)
    (hf : ∀ i n, 0 ≤ F i n) (n : ℕ) : 0 ≤ (∏ i ∈ s, F i) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact mul_nonneg_coeff (hf i) ih n

private lemma weight_prod_le {ι : Type*} (σ : ℝ) (s : Finset ι)
    (F : ι → ArithmeticFunction ℤ) (n : ℕ) :
    weight σ (∏ i ∈ s, F i) n ≤ (∏ i ∈ s, weight σ (F i)) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [weight_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (weight_mul_le σ _ _ n).trans (mul_ineq (weight_nonneg _ _)
      (prod_nonneg_coeff s _ (fun j ↦ weight_nonneg _ _)) (fun _ ↦ le_rfl) ih n)

private lemma hasSum_arithmetic_mul {A B : ArithmeticFunction ℝ} {a b : ℝ}
    (ha : HasSum (fun n ↦ A n) a) (hb : HasSum (fun n ↦ B n) b) :
    HasSum (fun n ↦ (A * B) n) (a*b) := by
  classical
  have hh := (ha.mul hb (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm)).tsum_fiberwise
    (fun p : ℕ × ℕ ↦ p.1 * p.2)
  apply hh.congr_fun
  intro n
  by_cases hn : n = 0
  · subst n
    have h₀ (z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' ({0} : Set ℕ)) : A z.val.1 * B z.val.2 = 0 := by
      have hz : z.val.1 * z.val.2 = 0 := z.property
      rcases mul_eq_zero.mp hz with h | h <;> simp [h]
    simp [h₀]
  · have he : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' ({n} : Set ℕ) = ↑n.divisorsAntidiagonal := by
      ext p
      simp [hn]
    rw [mul_apply, ← Finset.tsum_subtype', ← he]

private lemma hasSum_arithmetic_prod {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℝ)
    (u : ι → ℝ) (h : ∀ i, HasSum (fun n ↦ F i n) (u i)) :
    HasSum (fun n ↦ (∏ i ∈ s, F i) n) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [prod_empty, one_apply] using (hasSum_ite_eq (1 : ℕ) (1 : ℝ))
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using hasSum_arithmetic_mul (h i) ih

lemma euler_summable_of_mass {ι : Type*} (q : ι → ℕ) [Northcott q]
    (F : ι → PowerSeries ℤ) (hF : ∀ i, (F i).constantCoeff = 1) (σ : ℝ)
    (u r : ι → ℝ) (hr : Summable r) (hr0 : ∀ i, 0 ≤ r i)
    (hMass : ∀ i, HasSum (fun n ↦ weight σ (ofPowerSeries (q i) (F i)) n) (u i))
    (hu : ∀ i, u i ≤ 1 + r i) :
    LSeriesSummable (fun n ↦ (eulerProduct (fun i ↦ ofPowerSeries (q i) (F i)) n : ℂ)) (σ : ℂ) := by
  classical
  let f (i : ι) := ofPowerSeries (q i) (F i)
  let e := eulerProduct f
  have hu0 (i : ι) : 0 ≤ u i := (hMass i).tsum_eq ▸ tsum_nonneg (weight_nonneg _ _)
  have hSummable : Summable (fun n ↦ weight σ e n) := by
    apply summable_of_sum_le (c := Real.exp (∑' i, r i)) (weight_nonneg _ _)
    intro s
    have hs : ∀ᶠ t : Finset ι in atTop, ∀ n ∈ s, (∏ i ∈ t, f i) n = e n :=
      (eventually_all_finset s).mpr (fun n _ ↦ tendsTo_eulerProduct_ofPowerSeries q F hF n)
    obtain ⟨t, ht⟩ := hs.exists
    have hpt := hasSum_arithmetic_prod t (fun i ↦ weight σ (f i)) u hMass
    calc
      _ ≤ ∑ n ∈ s, (∏ i ∈ t, weight σ (f i)) n := by
        apply sum_le_sum
        intro n hn
        have he : weight σ e n = weight σ (∏ i ∈ t, f i) n := by
          change |(e n : ℝ)| * _ = |(((∏ i ∈ t, f i) n : ℤ) : ℝ)| * _
          rw [ht n hn]
        rw [he]
        exact weight_prod_le σ t f n
      _ ≤ ∏ i ∈ t, u i := by
        rw [← hpt.tsum_eq]
        exact hpt.summable.sum_le_tsum s (fun n _ ↦ prod_nonneg_coeff t _ (fun _ ↦ weight_nonneg _ _) n)
      _ ≤ ∏ i ∈ t, (1 + r i) := prod_le_prod (fun i _ ↦ hu0 i) (fun i _ ↦ hu i)
      _ ≤ Real.exp (∑ i ∈ t, r i) := Real.prod_one_add_le_exp_sum t hr0
      _ ≤ _ := Real.exp_le_exp.mpr (hr.sum_le_tsum t (fun i _ ↦ hr0 i))
  apply Summable.of_norm
  have hnorm (n : ℕ) : ‖LSeries.term (fun m ↦ (e m : ℂ)) (σ : ℂ) n‖ = weight σ e n := by
    by_cases hn : n = 0
    · simp [hn, weight]
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_intCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
    simp [weight, div_eq_mul_inv, Real.rpow_neg (by positivity : (0 : ℝ) ≤ n)]
  change Summable (fun n ↦ ‖LSeries.term (fun m ↦ (e m : ℂ)) (σ : ℂ) n‖)
  simpa only [hnorm] using hSummable

private lemma weight_ofPowerSeries_hasSum {q : ℕ} (hq : 1 < q) (F : PowerSeries ℤ) (σ u : ℝ)
    (hu : HasSum (fun k : ℕ ↦ |(F.coeff k : ℝ)| * ((q : ℝ)^(-σ))^k) u) :
    HasSum (fun n ↦ weight σ (ofPowerSeries q F) n) u := by
  classical
  have hh := (hasSum_extend_zero (Nat.pow_right_injective hq)).mpr hu
  apply hh.congr_fun
  intro n
  by_cases hn : ∃ k : ℕ, q^k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [(Nat.pow_right_injective hq).extend_apply]
    change |((ofPowerSeries q F (q^k) : ℤ) : ℝ)| * (((q^k : ℕ) : ℝ)^(-σ)) = _
    rw [ofPowerSeries_apply_pow hq, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (q : ℝ)),
      mul_comm (k : ℝ), Real.rpow_mul_natCast (by positivity : 0 ≤ (q : ℝ))]
  · rw [Function.extend_apply' _ _ _ hn]
    change |((ofPowerSeries q F n : ℤ) : ℝ)| * (n : ℝ)^(-σ) = 0
    rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
    simp

lemma euler_summable_of_geometric {ι : Type*} (q : ι → ℕ) [Northcott q] (hq : ∀ i, 1 < q i)
    (F : ι → PowerSeries ℤ) (hF : ∀ i, (F i).constantCoeff = 1) (σ : ℝ)
    (r : ι → ℝ) (hr : Summable r) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (h : ∀ i (k : ℕ), |((F i).coeff k : ℝ)| * ((q i : ℝ)^(-σ))^k ≤ (r i)^k) :
    LSeriesSummable (fun n ↦ (eulerProduct (fun i ↦ ofPowerSeries (q i) (F i)) n : ℂ)) (σ : ℂ) := by
  let a (i : ι) (k : ℕ) := |((F i).coeff k : ℝ)| * ((q i : ℝ)^(-σ))^k
  let u (i : ι) := ∑' k, a i k
  let b (i : ι) := r i / (1-r i)
  have hn (i : ι) (k : ℕ) : 0 ≤ a i k := by dsimp [a]; positivity
  have hb0 (i : ι) : 0 ≤ b i := div_nonneg (hr0 i) (sub_nonneg.mpr (hr1 i).le)
  have hb : Summable b := by
    apply (hr.mul_left 2).of_norm_bounded_eventually
    filter_upwards [hr.tendsto_cofinite_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
    have hi' : r i < 1 / 2 := hi
    rw [Real.norm_of_nonneg (hb0 i)]
    change r i / (1-r i) ≤ 2*r i
    rw [div_le_iff₀ (sub_pos.mpr (hr1 i))]
    nlinarith [mul_nonneg (hr0 i) (show 0 ≤ 1-2*r i by linarith)]
  refine euler_summable_of_mass q F hF σ u b hb hb0 ?_ ?_
  · intro i
    apply weight_ofPowerSeries_hasSum (hq i)
    exact ((summable_geometric_of_lt_one (hr0 i) (hr1 i)).of_nonneg_of_le (hn i) (h i)).hasSum
  · intro i
    have hh := summable_geometric_of_lt_one (hr0 i) (hr1 i)
    calc
      u i ≤ ∑' k, r i ^ k := ((hh.of_nonneg_of_le (hn i) (h i))).tsum_le_tsum (h i) hh
      _ = 1 + b i := by
        rw [tsum_geometric_of_lt_one (hr0 i) (hr1 i)]
        change _ = 1 + r i/(1-r i)
        field_simp [(sub_pos.mpr (hr1 i)).ne']
        ring

end BSDEulerConvergence3

namespace BSDThetaCrude3

open ArithmeticFunction

/-- The inverse Euler polynomial has a very coarse geometric coefficient bound.
For positive real theta arguments, no square-root cancellation is needed. -/
lemma coefficient_bound (a b B : ℤ) (hB : 1 ≤ B) (hab : |a| + |b| ≤ B)
    (k : ℕ) :
    |PowerSeries.coeff k (PowerSeries.invOfUnit
      (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) 1)| ≤ B ^ k := by
  let P : PowerSeries ℤ := 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2
  let G := PowerSeries.invOfUnit P 1
  have hP : PowerSeries.constantCoeff P = (1 : ℤˣ) := by simp [P]
  have hG := PowerSeries.mul_invOfUnit P 1 hP
  have CX (j : ℕ) : PowerSeries.coeff j (PowerSeries.X * G) =
      if 1 ≤ j then PowerSeries.coeff (j - 1) G else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_X_pow_mul' G 1 j
  have rec1 : PowerSeries.coeff 1 G = a * PowerSeries.coeff 0 G := by
    have h := congrArg (PowerSeries.coeff 1) hG
    change PowerSeries.coeff 1 (P * G) = _ at h
    dsimp only [P] at h
    rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, CX,
      PowerSeries.coeff_X_pow_mul'] at h
    norm_num at h
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact sub_eq_zero.mp h
  have rec2 (k : ℕ) : PowerSeries.coeff (k + 2) G =
      a * PowerSeries.coeff (k + 1) G - b * PowerSeries.coeff k G := by
    have h := congrArg (PowerSeries.coeff (k + 2)) hG
    change PowerSeries.coeff (k + 2) (P * G) = _ at h
    dsimp only [P] at h
    rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, CX,
      PowerSeries.coeff_X_pow_mul'] at h
    simp only [if_pos (show 1 ≤ k + 2 by omega), if_pos (show 2 ≤ k + 2 by omega),
      show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, PowerSeries.coeff_one,
      if_neg (show k + 2 ≠ 0 by omega)] at h
    linarith
  change |PowerSeries.coeff k G| ≤ B ^ k
  induction k using Nat.twoStepInduction with
  | zero => simp [G, PowerSeries.coeff_zero_eq_constantCoeff]
  | one =>
    rw [rec1]
    simp only [G, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit,
      inv_one, Units.val_one, mul_one, pow_one]
    exact (le_add_of_nonneg_right (abs_nonneg b)).trans hab
  | more k hk hkn =>
    rw [rec2]
    calc
      _ ≤ |a * PowerSeries.coeff (k+1) G| + |b * PowerSeries.coeff k G| := abs_sub _ _
      _ ≤ |a| * B ^ (k + 1) + |b| * B ^ k := by
        rw [abs_mul, abs_mul]
        gcongr
      _ ≤ (|a| + |b|) * B ^ (k + 1) := by
        rw [add_mul]
        gcongr
        omega
      _ ≤ B ^ (k + 2) := by
        rw [show B ^ (k+2) = B * B ^ (k+1) by rw [pow_succ, mul_comm]]
        exact mul_le_mul_of_nonneg_right hab (by positivity)

lemma points_le {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) :
    Nat.card W.toAffine.Point ≤ Nat.card F ^ 2 + 1 := by
  classical
  let e : W.toAffine.Point → Option (F × F) := fun P ↦
    match P with
    | .zero => none
    | .some x y _ => some (x,y)
  have he : Function.Injective e := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨x',y',h'⟩) hEq
    · rfl
    · cases hEq
    · cases hEq
    · have hxy : (x,y) = (x',y') := Option.some.inj hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      rfl
  simpa only [Finite.card_option, Nat.card_prod, pow_two] using Nat.card_le_card_of_injective e he

open WeierstrassCurve

lemma local_coeff_bound {R V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field V] [Algebra R V] [IsFractionRing R V] [Finite (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve V) (k : ℕ) :
    |(W.localPowerSeries R).coeff k| ≤ (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ (3*k) := by
  classical
  let q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq : 2 ≤ q := Finite.one_lt_card
  have hqI : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hBI : 1 ≤ (q : ℤ)^3 := one_le_pow₀ (show 1 ≤ (q : ℤ) by omega)
  let C := (W.minimal R).reduction R
  let a : ℤ := (q : ℤ) + 1 - (Nat.card C.toAffine.Point : ℤ)
  have hpts : (Nat.card C.toAffine.Point : ℤ) ≤ (q : ℤ)^2 + 1 := by exact_mod_cast points_le C
  have ha : |a| + |(q : ℤ)| ≤ (q : ℤ)^3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (q : ℤ))]
    have h₁ : 2 * (q : ℤ) + 1 ≤ (q : ℤ) ^ 3 := by
      nlinarith [mul_nonneg (show 0 ≤ (q : ℤ) - 2 by omega) (sq_nonneg (q : ℤ)),
        mul_nonneg (show 0 ≤ (q : ℤ) - 2 by omega) (show 0 ≤ (q : ℤ) + 1 by positivity)]
    have h₂ : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := pow_le_pow_right₀ (by omega) (by decide)
    have hC : (0 : ℤ) ≤ Nat.card C.toAffine.Point := by positivity
    dsimp [a]
    rw [← le_sub_iff_add_le, abs_le]
    constructor
    · linarith
    · linarith
  have hsmall : ∀ a : ℤ, |a| ≤ 1 → |a| + |(0 : ℤ)| ≤ (q : ℤ)^3 := by
    intro c hc
    rw [abs_zero, add_zero]
    exact hc.trans hBI
  have hbound (c b : ℤ) (hcb : |c| + |b| ≤ (q : ℤ)^3)
      (hpoly : W.localPolynomial R = 1 - Polynomial.C c * Polynomial.X + Polynomial.C b * Polynomial.X^2) :
      |(W.localPowerSeries R).coeff k| ≤ (q : ℤ) ^ (3*k) := by
    rw [localPowerSeries, hpoly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_C, Polynomial.coe_X, pow_mul]
    exact coefficient_bound _ _ _ hBI hcb k
  by_cases hg : (W.minimal R).HasGoodReduction R
  · exact hbound a q ha (if_pos hg)
  · by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
    · exact hbound 1 0 (hsmall 1 (by norm_num)) (by simp [localPolynomial, hg, hs])
    · by_cases hm : (W.minimal R).HasMultiplicativeReduction R
      · refine hbound (-1) 0 (hsmall (-1) (by norm_num)) ?_
        simp [localPolynomial, hg, hs, hm, sub_neg_eq_add]
      · exact hbound 0 0 (hsmall 0 (by norm_num)) (by simp [localPolynomial, hg, hs, hm])

open NumberField IsDedekindDomain

lemma summable_inverse_prime_norm_sq {K : Type*} [Field K] [NumberField K] :
    Summable fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ)^2)⁻¹ := by
  classical
  have hs : Summable (fun I : Ideal (𝓞 K) ↦ ((I.absNorm : ℝ)^2)⁻¹) := by
    let A (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
    have hn : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
        (by exact_mod_cast dedekindZeta_residue_ne_zero K)
    obtain ⟨x, hx, hxt⟩ := (hn.and ((eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono
      nhdsWithin_le_nhds)).exists
    have hxS : LSeriesSummable A x := by
      by_contra h
      exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
    have htS : LSeriesSummable A (2 : ℂ) := hxS.of_re_le_re (by simpa using hxt.le)
    have hnorm := (summable_norm_iff.mpr htS)
    let F (I : Ideal (𝓞 K)) := ((I.absNorm : ℝ)^2)⁻¹
    apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I : Ideal (𝓞 K) | I.absNorm = n})
      (fun I ↦ by dsimp [F]; positivity)
      (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
    have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    constructor
    · intro n
      let _ := @Fintype.ofFinite _ (hfin n)
      change Summable (fun i : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ F i.val)
      exact (hasSum_fintype _).summable
    · apply hnorm.congr
      intro n
      let _ := @Fintype.ofFinite _ (hfin n)
      change ‖LSeries.term A (2 : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) // I.absNorm = n}), F i.val
      rw [LSeries.norm_term_eq]
      have he (i : {I : Ideal (𝓞 K) // I.absNorm = n}) : F i.val = ((n : ℝ)^2)⁻¹ :=
        congrArg (fun a : ℕ ↦ ((a : ℝ)^2)⁻¹) i.property
      simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h : n = 0
      · simp [h]
      · simp [h, A, div_eq_mul_inv]
  exact hs.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

lemma summable_at_five {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ)^5) := by
  classical
  let q (v : HeightOneSpectrum (𝓞 K)) := v.asIdeal.absNorm
  let G (v : HeightOneSpectrum (𝓞 K)) := (W.baseChange (v.adicCompletion K)).localPowerSeries
    (v.adicCompletionIntegers K)
  have hq (v : HeightOneSpectrum (𝓞 K)) : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = q v :=
    Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).symm.toEquiv
  let _ : Northcott q := ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩
  have qgt (v : HeightOneSpectrum (𝓞 K)) : 1 < q v := by
    let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
    rw [← hq]
    exact Finite.one_lt_card
  let r (v : HeightOneSpectrum (𝓞 K)) : ℝ := ((q v : ℝ)^2)⁻¹
  have hconst (v : HeightOneSpectrum (𝓞 K)) : (G v).constantCoeff = 1 := by simp [G, localPowerSeries]
  have hs : LSeriesSummable (fun n ↦ (eulerProduct (fun v ↦ ofPowerSeries (q v) (G v)) n : ℂ)) (5 : ℂ) := by
    have ht := BSDEulerConvergence3.euler_summable_of_geometric q qgt G hconst 5 r
      summable_inverse_prime_norm_sq (fun v ↦ by dsimp [r]; positivity) (fun v ↦ ?_) ?_
    · simpa only [Complex.ofReal_ofNat] using ht
    · have hv : 1 < (q v : ℝ) := by exact_mod_cast qgt v
      dsimp [r]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hv (by decide : (2:ℕ) ≠ 0))
    · intro v k
      let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
        Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
      have h := local_coeff_bound (R := v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K)) k
      change |(G v).coeff k| ≤ _ at h
      rw [hq, pow_mul] at h
      have hr : |((G v).coeff k : ℝ)| ≤ ((q v : ℝ)^3)^k := by exact_mod_cast h
      have he : ((q v : ℝ)^3) * (q v : ℝ) ^ (-(5:ℝ)) = r v := by
        rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        unfold r
        have hne : (q v : ℝ) ≠ 0 := by exact_mod_cast (qgt v).ne_zero
        field_simp
      rw [← he, mul_pow]
      exact mul_le_mul_of_nonneg_right hr (by positivity)
  have hh : W.LFunction = eulerProduct (fun v ↦ ofPowerSeries (q v) (G v)) := by
    unfold LFunction localEulerFactor G
    simp only [hq]
  apply (summable_norm_iff.mpr hs).congr
  intro n
  rw [← hh, LSeries.norm_term_eq]
  by_cases h : n = 0
  · simp [h]
  · simp [h]


end BSDThetaCrude3

/- The logarithmic gamma kernel and its coefficient sums are holomorphic on the right half-plane. -/

namespace BSDComplexTheta3

open MeasureTheory Set Filter
open scoped Topology

noncomputable def rate {m : ℕ} (u : Fin m → ℝ) : ℝ := Real.exp (-(∑ i, u i))

noncomputable def cost {m : ℕ} (u : Fin m → ℝ) : ℝ := ∑ i, Real.exp (u i)

noncomputable def integrand {m : ℕ} (z : ℂ) (u : Fin m → ℝ) : ℂ :=
  Complex.exp (-(rate u : ℂ) * z - (cost u : ℂ))

noncomputable def kernel (m : ℕ) (z : ℂ) : ℂ := ∫ u : Fin m → ℝ, integrand z u

noncomputable def envelope {m : ℕ} (p : ℕ) (u : Fin m → ℝ) : ℝ :=
  ∏ i, (Real.exp (u i)) ^ p * Real.exp (-Real.exp (u i))

lemma continuous_rate (m : ℕ) : Continuous (@rate m) := by unfold rate; fun_prop

lemma continuous_cost (m : ℕ) : Continuous (@cost m) := by unfold cost; fun_prop

lemma continuous_integrand (m : ℕ) (z : ℂ) : Continuous (@integrand m z) := by
  have hra := continuous_rate m
  have hco := continuous_cost m
  unfold integrand
  fun_prop

lemma integrable_envelope {m p : ℕ} (hp : 0 < p) : Integrable (@envelope m p) := by
  unfold envelope
  refine Integrable.fintype_prod (f := fun (_ : Fin m) (u : ℝ) ↦
    Real.exp u ^ p * Real.exp (-Real.exp u)) (μ := fun _ ↦ volume) ?_
  intro i
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsub : (p : ℝ) - 1 = (↑(p - 1) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
  have he : Real.exp '' (univ : Set ℝ) = Set.Ioi 0 := by rw [image_univ, Real.range_exp]
  have hi : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (p - 1)) (Real.exp '' univ) := by
    rw [he]
    simpa only [hsub, Real.rpow_natCast] using Real.GammaIntegral_convergent hpR
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ Real.exp (-y) * y ^ (p - 1))).mp hi
  have hh (u : ℝ) : Real.exp u * (Real.exp (-Real.exp u) * Real.exp u ^ (p - 1)) =
      Real.exp u ^ p * Real.exp (-Real.exp u) := by
    conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  simpa only [integrableOn_univ, abs_of_pos (Real.exp_pos _), smul_eq_mul, hh] using h

lemma envelope_identity {m : ℕ} (p : ℕ) (u : Fin m → ℝ) :
    envelope p u = (rate u)⁻¹ ^ p * Real.exp (-cost u) := by
  unfold envelope rate cost
  rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum,
    ← Real.exp_sum]
  simp only [Finset.sum_neg_distrib, Real.exp_neg, inv_inv]

lemma integrand_norm {m : ℕ} (z : ℂ) (u : Fin m → ℝ) :
    ‖integrand z u‖ = Real.exp (-z.re * rate u) * Real.exp (-cost u) := by
  rw [integrand, Complex.norm_exp, Complex.sub_re, Complex.mul_re]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_eq_add_neg, Real.exp_add, Real.exp_zero, mul_one, neg_mul]
  rw [mul_comm (rate u)]

lemma exponential_bound (p : ℕ) {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ (p.factorial : ℝ) / y ^ p := by
  rw [Real.exp_neg, inv_eq_one_div]
  have h := Real.pow_div_factorial_le_exp y hy.le p
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  exact (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hy _)).2
    (by simpa only [one_mul, mul_comm (Real.exp y)] using (div_le_iff₀ hp).1 h)

lemma phase_bound {m : ℕ} (p : ℕ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : c ≤ z.re)
    (u : Fin m → ℝ) : ‖integrand z u‖ ≤ ((p.factorial : ℝ) / c ^ p) * envelope p u := by
  have hrate : 0 < rate u := Real.exp_pos _
  rw [integrand_norm, envelope_identity]
  calc
    _ ≤ Real.exp (-(c * rate u)) * Real.exp (-cost u) := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hz hrate.le]
    _ ≤ ((p.factorial : ℝ) / (c * rate u) ^ p) * Real.exp (-cost u) :=
      mul_le_mul_of_nonneg_right (exponential_bound p (mul_pos hc hrate)) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, inv_pow]; ring

lemma kernel_bound (m : ℕ) {p : ℕ} (hp : 0 < p) {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : c ≤ z.re) : ‖kernel m z‖ ≤ ((p.factorial : ℝ) / c^p) * ∫ u : Fin m → ℝ, envelope p u := by
  change ‖∫ u : Fin m → ℝ, integrand z u‖ ≤ _
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_envelope hp).const_mul _)
    (Eventually.of_forall (phase_bound p hc hz))

lemma differentiableAt_kernel (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (kernel m) z := by
  let c := z.re / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let s : Set ℂ := {w | c < w.re}
  have hs : s ∈ 𝓝 z := (Complex.isOpen_re_gt c).mem_nhds (by change c < z.re; dsimp [c]; linarith)
  let d (w : ℂ) (u : Fin m → ℝ) : ℂ := -(rate u : ℂ) * integrand w u
  have hmeas (w : ℂ) : AEStronglyMeasurable (@integrand m w) volume :=
    (continuous_integrand m w).aestronglyMeasurable
  have hint : Integrable (@integrand m z) :=
    ((integrable_envelope (m := m) (p := 1) one_pos).const_mul _).mono' (hmeas z)
      (Eventually.of_forall (phase_bound 1 hc (by dsimp [c]; linarith)))
  have hder_meas : AEStronglyMeasurable (d z) volume := by
    apply Continuous.aestronglyMeasurable
    exact ((Complex.continuous_ofReal.comp (continuous_rate m)).neg).mul (continuous_integrand m z)
  have hder (u : Fin m → ℝ) (w : ℂ) : HasDerivAt (fun w ↦ integrand w u) (d w u) w := by
    have hlin : HasDerivAt (fun z : ℂ ↦ -(rate u : ℂ) * z - (cost u : ℂ)) (-(rate u : ℂ)) w := by
      simpa only [mul_one, id_eq] using (((hasDerivAt_id w).const_mul (-(rate u : ℂ))).sub_const (cost u : ℂ))
    simpa only [integrand, d, mul_comm (Complex.exp _)] using hlin.cexp
  have hbound (u : Fin m → ℝ) (w : ℂ) (hw : w ∈ s) :
      ‖d w u‖ ≤ ((2 : ℝ) / c^2) * envelope 1 u := by
    have hrate : 0 < rate u := Real.exp_pos _
    have hw' : c ≤ w.re := le_of_lt hw
    dsimp [d]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hrate.le]
    refine (mul_le_mul_of_nonneg_left (phase_bound 2 hc hw' u) hrate.le).trans_eq ?_
    rw [envelope_identity, envelope_identity]
    norm_num
    field_simp [hrate.ne', hc.ne']
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    hs (Eventually.of_forall hmeas) hint hder_meas
    (Eventually.of_forall hbound) ((integrable_envelope (m := m) (p := 1) one_pos).const_mul _)
    (Eventually.of_forall fun u w _ ↦ hder u w)
  exact h.2.differentiableAt

lemma kernel_ofReal (m : ℕ) (t : ℝ) : kernel m (t : ℂ) =
    (↑(∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) : ℂ) := by
  unfold kernel
  change _ = Complex.ofRealCLM (∫ u : Fin m → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))
  rw [← Complex.ofRealCLM.integral_comp_comm' Complex.isometry_ofReal.antilipschitz]
  apply integral_congr_ae
  refine Eventually.of_forall fun u ↦ ?_
  have hh : Complex.ofRealCLM (Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) =
      Complex.exp ((-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) : ℝ) : ℂ) := by
    rw [Complex.ofRealCLM_apply, Complex.ofReal_exp]
  refine Eq.trans ?_ hh.symm
  unfold integrand rate cost
  push_cast
  congr 1
  ring

lemma analytic_theta_of_summable (m : ℕ) {p : ℕ} (hp : 0 < p) {a : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^p))
    {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun y : ℝ ↦ ∑' n : ℕ, a n *
      (↑(∫ u : Fin m → ℝ, Real.exp (-((n*y) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) : ℂ)) x := by
  let c := x / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let s : Set ℂ := {w | c < w.re}
  have hs : IsOpen s := Complex.isOpen_re_gt c
  have hxs : (x : ℂ) ∈ s := by change c < x; dsimp [c]; linarith
  let F (n : ℕ) (z : ℂ) : ℂ := a n * kernel m ((n : ℂ) * z)
  let C : ℝ := (p.factorial : ℝ) / c^p * ∫ u : Fin m → ℝ, envelope p u
  have hd : ∀ n, DifferentiableOn ℂ (F n) s := by
    intro n z hz
    by_cases hn : n = 0
    · simp [F, hn, ha0, differentiableWithinAt_const]
    · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hz' : 0 < z.re := hc.trans hz
      have hpos : 0 < ((n : ℂ) * z).re := by simpa using mul_pos hnR hz'
      exact (DifferentiableAt.const_mul ((differentiableAt_kernel m hpos).comp z
        ((differentiableAt_id (𝕜 := ℂ) (x := z)).const_mul (n : ℂ))) (a n)).differentiableWithinAt
  have hF : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, F n z) s := by
    apply Complex.differentiableOn_tsum_of_summable_norm (u := fun n ↦ C * (‖a n‖ / (n : ℝ)^p))
      (ha.mul_left C) hd hs
    intro n z hz
    by_cases hn : n = 0
    · simp [F, hn, ha0]
    · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hab : c * n ≤ ((n : ℂ) * z).re := by
        simpa [mul_comm c] using mul_le_mul_of_nonneg_left (le_of_lt hz : c ≤ z.re) hnR.le
      unfold F
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (kernel_bound m hp (mul_pos hc hnR) hab) (norm_nonneg _)).trans_eq ?_
      unfold C
      rw [mul_pow]
      ring
  have Han := (hF.analyticAt (hs.mem_nhds hxs)).restrictScalars (𝕜 := ℝ)
  have hcomp := Han.comp (Complex.ofRealCLM.analyticAt x)
  convert hcomp using 1
  ext y
  apply tsum_congr
  intro n
  change _ = a n * kernel m ((n : ℂ) * (y : ℂ))
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, kernel_ofReal]


end BSDComplexTheta3

open MeasureTheory in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro K _ _ _ E _ W theta x hx
  exact BSDComplexTheta3.analytic_theta_of_summable (Module.finrank ℚ K - 1)
    (p := 5) (by decide) (a := fun n ↦ (E.LFunction n : ℂ)) (by simp)
    (BSDThetaCrude3.summable_at_five E) hx

/-
The residue-field comparison incorporates work from EllipticCurves, by
Michael Stoll and contributors, under Apache-2.0. The following is a copy of
the Apache License with quotation marks omitted to satisfy file linting.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      License shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      Licensor shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      Legal Entity shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      control means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      You (or Your) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      Source form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      Object form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      Work shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      Derivative Works shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      Contribution shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, submitted
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as Not a Contribution.

      Contributor shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a NOTICE text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an AS IS BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets []
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same printed page as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the License);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an AS IS BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
