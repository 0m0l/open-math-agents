import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R3
import Mathlib

/-!
# Regularized power sums on the open half-strip

The BN2 lemmas below are adapted from @vailKAKO's proof (PR #152333),
whose analytic inputs come from @mattdorman's forward proof (PR #21702).
https://github.com/lefttosolve2/open-math-agents/blob/e7317f3ffab6f61b75e71e9bec7cf9781948610d/proofs/RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1.R1.H1.R1.H1.lean

For the target of @zxcipo753's reduction #287804 we retain the unit-interval
Mellin calculation and analytic continuation. At cutoff M + 1 the extra
summand combines exactly with the boundary term in the truncated integral.
-/

namespace BN2
open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace ENNReal

/-- The reciprocal fractional-part function `x ↦ {1 / x}`. -/
noncomputable def recipFract (x : ℝ) : ℝ := Int.fract (1 / x)

/-- The `k`-th dilated reciprocal fractional-part function `x ↦ {1 / (k * x)}`. -/
noncomputable def recipFractScaled (k : ℝ) (x : ℝ) : ℝ := Int.fract (1 / (k * x))

/-- The `n`-th harmonic sub-interval summand for Titchmarsh (2.1.5). -/
noncomputable def harmonicUnitSummand (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) -
    ((n : ℂ) / s) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

lemma norm_recipFractScaled_le_one (k : ℝ) (x : ℝ) :
    ‖(recipFractScaled k x : ℂ)‖ ≤ 1 := by
  unfold recipFractScaled
  rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

lemma norm_recipFract_le_one (x : ℝ) : ‖(recipFract x : ℂ)‖ ≤ 1 := by
  simpa [recipFract, recipFractScaled] using norm_recipFractScaled_le_one 1 x

lemma measurable_recipFractScaled (k : ℝ) : Measurable (recipFractScaled k) :=
  measurable_fract.comp (measurable_const.div (measurable_const.mul measurable_id))

lemma measurable_recipFract : Measurable recipFract :=
  measurable_fract.comp (measurable_const.div measurable_id)

lemma integrableOn_Ioc_recipFract_cpow (s : ℂ) (hs_pos : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc (0 : ℝ) 1) := by
  have hrpow : IntegrableOn (fun x : ℝ => x ^ (s.re - 1)) (Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s.re - 1)
  refine hrpow.mono' ?_ ?_
  · refine measurable_recipFract.complex_ofReal.aestronglyMeasurable.restrict.mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).continuousWithinAt
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
    exact (mul_le_mul_of_nonneg_right (norm_recipFract_le_one x)
      (Real.rpow_nonneg hx.1.le _)).trans (one_mul _).le

private lemma floor_one_div_eq_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) : ⌊1 / x⌋ = (n : ℤ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx_pos : 0 < x := lt_trans (one_div_pos.mpr hn1_pos) hx.1
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · have h1 : (n : ℝ) = 1 / (1 / (n : ℝ)) := by rw [one_div_one_div]
    rw [Int.cast_natCast, h1]
    exact one_div_le_one_div_of_le hx_pos hx.2.le
  · have h2 : (n : ℝ) + 1 = 1 / (1 / ((n : ℝ) + 1)) := by rw [one_div_one_div]
    rw [Int.cast_natCast, h2]
    exact one_div_lt_one_div_of_lt (one_div_pos.mpr hn1_pos) hx.1

private lemma abel_harmonic_telescope (s : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 (M + 1), (n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      (∑ n ∈ Finset.Ico 1 (M + 1), (n : ℂ) ^ (-s)) - (M : ℂ) * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), ih]
    push_cast
    ring

private lemma sum_harmonic_floor_integral_eq (s : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 (M + 1), (n : ℂ) / s * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      (1 / s) * ((∑ n ∈ Finset.Ico 1 (M + 1), (n : ℂ) ^ (-s)) -
        (M : ℂ) * ((M + 1 : ℕ) : ℂ) ^ (-s)) := by
  have hterm : (∑ n ∈ Finset.Ico 1 (M + 1),
      (n : ℂ) / s * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))) =
      (1 / s) * ∑ n ∈ Finset.Ico 1 (M + 1),
        (n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hterm, abel_harmonic_telescope]

private lemma inv_cpow_nat (m : ℕ) (w : ℂ) : ((1 / (m : ℝ) : ℝ) : ℂ) ^ w = (m : ℂ) ^ (-w) := by
  push_cast
  have harg : (m : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg m)]
    exact Real.pi_ne_zero.symm
  rw [one_div, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h => absurd h harg),
    Complex.cpow_neg]

private lemma integral_Ioc_harmonic_cpow (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs_pos : 0 < s.re) :
    ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), (x : ℂ) ^ (s - 1) =
      ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) / s := by
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by linarith)
  rw [← intervalIntegral.integral_of_le hle,
    integral_cpow (Or.inl (by simp [Complex.sub_re]; linarith))]
  have hs1 : s - 1 + 1 = s := by ring
  rw [hs1, inv_cpow_nat n s, show ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ^ s = ((n + 1 : ℕ) : ℂ) ^ (-s)
    from by simpa [Nat.cast_add, Nat.cast_one] using inv_cpow_nat (n + 1) s]

private lemma floor_cpow_ae_const (n : ℕ) (hn : 1 ≤ n) (s : ℂ) :
    ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)))),
      ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1) = (n : ℂ) * (x : ℂ) ^ (s - 1) := by
  have hdiff : ∀ᵐ x ∂volume, x ∈ Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) →
      x ∈ Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
    have hne : ∀ᵐ x ∂volume, x ≠ (1 / (n : ℝ)) := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with x hne hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hdiff] with x hx_imp hx_ioc
  rw [floor_one_div_eq_of_mem_Ioo hn (hx_imp hx_ioc)]
  simp

private lemma integral_Ioc_harmonic_floor_cpow (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs_pos : 0 < s.re) :
    ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1) =
      (n : ℂ) / s * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  rw [integral_congr_ae (floor_cpow_ae_const n hn s), integral_const_mul,
    integral_Ioc_harmonic_cpow n hn s hs_pos]
  ring

private lemma integrableOn_Ioc_harmonic_floor_cpow (n : ℕ) (hn : 1 ≤ n) (s : ℂ) :
    IntegrableOn (fun x : ℝ => ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcont : ContinuousOn (fun x : ℝ => (n : ℂ) * (x : ℂ) ^ (s - 1))
      (Icc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := by
    refine ContinuousOn.mul continuousOn_const fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hx.1
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx_pos.ne')).continuousWithinAt
  exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
    ((floor_cpow_ae_const n hn s).mono fun _ h => h.symm)

private lemma truncated_floor_partition_aux (M : ℕ) (s : ℂ) :
    IntegrableOn (fun x : ℝ => ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Ioc (1 / ((M : ℝ) + 1)) 1) ∧
    ∫ x in Ioc (1 / ((M : ℝ) + 1)) 1, ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1) =
      ∑ n ∈ Finset.Ico 1 (M + 1),
        ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1) := by
  induction M with
  | zero =>
    have hIoc : Ioc (1 / (((0 : ℕ) : ℝ) + 1)) 1 = ∅ := by norm_num
    rw [hIoc]
    simp
  | succ M ih =>
    rcases ih with ⟨ih_int, ih_eq⟩
    have ha : 1 / (((M + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have hb : 1 / ((M : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
    have hunion : Ioc (1 / (((M + 1 : ℕ) : ℝ) + 1)) 1 =
        Ioc (1 / (((M + 1 : ℕ) : ℝ) + 1)) (1 / ((M : ℝ) + 1)) ∪ Ioc (1 / ((M : ℝ) + 1)) 1 :=
      (Ioc_union_Ioc_eq_Ioc ha hb).symm
    have hdisj : Disjoint (Ioc (1 / (((M + 1 : ℕ) : ℝ) + 1)) (1 / ((M : ℝ) + 1)))
        (Ioc (1 / ((M : ℝ) + 1)) 1) := by
      rw [disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    have hleft_int : IntegrableOn (fun x : ℝ => ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1))
        (Ioc (1 / (((M + 1 : ℕ) : ℝ) + 1)) (1 / ((M : ℝ) + 1))) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        integrableOn_Ioc_harmonic_floor_cpow (M + 1) (by omega) s
    refine ⟨by rw [hunion]; exact hleft_int.union ih_int, ?_⟩
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hleft_int ih_int, ih_eq,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), add_comm]
    congr 1
    simp [Nat.cast_add, Nat.cast_one]

private lemma integrableOn_Ioc_truncated_inv_mul_cpow (a : ℝ) (ha : 0 < a) (b : ℝ) (_hab : a ≤ b)
    (s : ℂ) :
    IntegrableOn (fun x : ℝ => ((1 / x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc a b) := by
  have hcont : ContinuousOn (fun x : ℝ => ((1 / x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Icc a b) := by
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le ha hx.1).ne')) ?_
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
  exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma integral_Ioc_inv_mul_cpow (a : ℝ) (ha : 0 < a) (b : ℝ) (hab : a ≤ b)
    (s : ℂ) (hs_ne_one : s ≠ 1) :
    ∫ x in Ioc a b, ((1 / x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      ((b : ℂ) ^ (s - 1) - (a : ℂ) ^ (s - 1)) / (s - 1) := by
  have hcongr : ∫ x in Ioc a b, ((1 / x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      ∫ x in Ioc a b, (x : ℂ) ^ (s - 2) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le ha hx.1.le).ne'
    push_cast
    rw [one_div, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hx_ne]
    congr 1
    ring
  have hs2_ne : s - 2 ≠ -1 := fun h => hs_ne_one (by linear_combination h)
  have h0_not_mem : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab, mem_Icc]
    intro h0
    linarith [h0.1]
  rw [hcongr, ← intervalIntegral.integral_of_le hab, integral_cpow (Or.inr ⟨hs2_ne, h0_not_mem⟩)]
  have hs21 : s - 2 + 1 = s - 1 := by ring
  rw [hs21]

private noncomputable def truncatedTitchmarshRHS (s : ℂ) (M : ℕ) : ℂ :=
  (1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) -
    (1 / s) * ((∑ n ∈ Finset.Ico 1 (M + 1), (n : ℂ) ^ (-s)) -
      (M : ℂ) * ((M + 1 : ℕ) : ℂ) ^ (-s))

private lemma integral_Ioc_truncated_recipFract_cpow (M : ℕ) (s : ℂ)
    (hs_pos : 0 < s.re) (hs_ne_one : s ≠ 1) :
    ∫ x in Ioc (1 / ((M : ℝ) + 1)) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) =
      truncatedTitchmarshRHS s M := by
  have ha : 0 < 1 / ((M : ℝ) + 1) := by positivity
  have hab : 1 / ((M : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
  have hdecomp : (fun x : ℝ => (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) =
      fun x : ℝ => ((1 / x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) -
        ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    ext x
    unfold recipFract Int.fract
    push_cast
    ring
  rw [hdecomp, integral_sub (integrableOn_Ioc_truncated_inv_mul_cpow _ ha 1 hab s)
      (truncated_floor_partition_aux M s).1,
    integral_Ioc_inv_mul_cpow _ ha 1 hab s hs_ne_one, (truncated_floor_partition_aux M s).2]
  have hsum :
      (∑ n ∈ Finset.Ico 1 (M + 1),
        ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)),
          ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1)) =
        ∑ n ∈ Finset.Ico 1 (M + 1),
          (n : ℂ) / s * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    Finset.sum_congr rfl fun n hn =>
      integral_Ioc_harmonic_floor_cpow n (Finset.mem_Ico.mp hn).1 s hs_pos
  rw [hsum, sum_harmonic_floor_integral_eq, Complex.ofReal_one, Complex.one_cpow]
  have hinv : (((1 / ((M : ℝ) + 1) : ℝ) : ℂ)) ^ (s - 1) = ((M + 1 : ℕ) : ℂ) ^ (1 - s) := by
    have heq : (1 / ((M : ℝ) + 1) : ℝ) = 1 / ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, inv_cpow_nat (M + 1) (s - 1)]
    congr 1
    ring
  rw [hinv]
  rfl

private lemma tendsto_truncatedTitchmarshRHS_eq_unit (s : ℂ)
    (hs_pos : 0 < s.re) (hs_ne_one : s ≠ 1) :
    Tendsto (truncatedTitchmarshRHS s) atTop
      (nhds (∫ x in Ioc (0 : ℝ) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1))) := by
  have heq : truncatedTitchmarshRHS s = fun M : ℕ =>
      ∫ x in Ioc (1 / ((M : ℝ) + 1)) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) := by
    ext M
    exact (integral_Ioc_truncated_recipFract_cpow M s hs_pos hs_ne_one).symm
  rw [heq]
  have hsub : (fun M : ℕ => ∫ x in Ioc (1 / ((M : ℝ) + 1)) 1,
      (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) = fun M : ℕ =>
      (∫ x in Ioc (0 : ℝ) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) -
      (∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) := by
    ext M
    have h0 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    have h1 : 1 / ((M : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
    have hint := integrableOn_Ioc_recipFract_cpow s hs_pos
    have hsplit : ∫ x in Ioc (0 : ℝ) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) =
        (∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) +
        (∫ x in Ioc (1 / ((M : ℝ) + 1)) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) := by
      rw [(Ioc_union_Ioc_eq_Ioc h0 h1).symm]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right h1)) (hint.mono_set (Ioc_subset_Ioc_left h0))
    linear_combination -hsplit
  have hnorm_le : ∀ M : ℕ,
      ‖∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤
        ((M : ℝ) + 1) ^ (-s.re) / s.re := fun M => by
    have h0 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    have h1 : 1 / ((M : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
    have hint_fn := (integrableOn_Ioc_recipFract_cpow s hs_pos).mono_set (Ioc_subset_Ioc_right h1)
    have hint_rpow : IntegrableOn (fun x : ℝ => x ^ (s.re - 1))
        (Ioc (0 : ℝ) (1 / ((M : ℝ) + 1))) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h0]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s.re - 1)
    have hle_int : ∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)),
        ‖(recipFract x : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤
        ∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), x ^ (s.re - 1) := by
      refine setIntegral_mono_on hint_fn.norm hint_rpow measurableSet_Ioc fun x hx => ?_
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
      exact (mul_le_mul_of_nonneg_right (norm_recipFract_le_one x)
        (Real.rpow_nonneg hx.1.le _)).trans (one_mul _).le
    have hval : ∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), x ^ (s.re - 1) =
        ((M : ℝ) + 1) ^ (-s.re) / s.re := by
      rw [← intervalIntegral.integral_of_le h0,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s.re - 1))]
      have hs1 : s.re - 1 + 1 = s.re := by ring
      rw [hs1, Real.zero_rpow hs_pos.ne', sub_zero, one_div,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    exact (norm_integral_le_integral_norm _).trans (hle_int.trans hval.le)
  have ht_zero : Tendsto (fun M : ℕ =>
      ∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1))
      atTop (nhds 0) := by
    have hm : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-s.re) / s.re) atTop (nhds (0 / s.re)) :=
      ((tendsto_rpow_neg_atTop hs_pos).comp hm).div_const s.re
    rw [zero_div] at ht
    exact squeeze_zero_norm hnorm_le ht
  rw [hsub]
  simpa using tendsto_const_nhds.sub ht_zero

private lemma sum_harmonicUnitSummand_eq_truncatedTitchmarshRHS (s : ℂ)
    (_hs_ne_zero : s ≠ 0) (hs_ne_one : s ≠ 1) (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 (M + 1), harmonicUnitSummand s n = truncatedTitchmarshRHS s M := by
  have htelesc : ∑ n ∈ Finset.Ico 1 (M + 1),
      ((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) =
      (1 - ((M + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), ih]
      have hcast : ((M + 1 : ℕ) : ℂ) + 1 = ((M + 1 + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [← hcast]
      field_simp [sub_ne_zero.mpr hs_ne_one]
      ring
  unfold harmonicUnitSummand
  rw [Finset.sum_sub_distrib, htelesc, sum_harmonic_floor_integral_eq s M]
  rfl

private lemma mellin_recipFract_unit_interval_of_one_lt_re (s : ℂ) (hs_gt_one : 1 < s.re) :
    ∫ x in Ioc (0 : ℝ) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) =
      1 / (s - 1) - riemannZeta s / s := by
  have hs_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h => by rw [h] at hs_gt_one; simp at hs_gt_one; linarith
  have hs_ne_one : s ≠ 1 := fun h => by rw [h] at hs_gt_one; simp at hs_gt_one
  have hm : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpow0 : Tendsto (fun t : ℝ => t ^ (1 - s.re)) atTop (nhds 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)
  have hpow : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (1 - s.re)) atTop (nhds 0) := hpow0.comp hm
  have h_succ : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hpow.congr fun M => ?_
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hcast : ((M + 1 : ℕ) : ℂ) = (((M : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.one_re]
  have h_mul : Tendsto (fun M : ℕ => (M : ℂ) * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun M => ?_) hpow
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hcast : ((M + 1 : ℕ) : ℂ) = (((M : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_natCast,
      Complex.neg_re]
    calc (M : ℝ) * ((M : ℝ) + 1) ^ (-s.re)
        ≤ ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hpos.le _)
      _ = ((M : ℝ) + 1) ^ (1 : ℝ) * ((M : ℝ) + 1) ^ (-s.re) := by rw [Real.rpow_one]
      _ = ((M : ℝ) + 1) ^ (1 - s.re) := by rw [← Real.rpow_add hpos, sub_eq_add_neg]
  have h_zeta : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ico 1 (M + 1), (n : ℂ) ^ (-s))
      atTop (nhds (riemannZeta s)) := by
    have hsum := Complex.summable_one_div_nat_cpow.mpr hs_gt_one
    have hhas : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs_gt_one]
      exact hsum.hasSum
    have ht : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), 1 / (n : ℂ) ^ s)
        atTop (nhds (riemannZeta s)) := hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have heq : (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), 1 / (n : ℂ) ^ s) =
        fun M : ℕ => ∑ n ∈ Finset.Ico 1 (M + 1), (n : ℂ) ^ (-s) := by
      ext M
      induction M with
      | zero => simp [Complex.zero_cpow hs_ne]
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), ih,
          one_div, Complex.cpow_neg]
    rwa [heq] at ht
  have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).sub h_succ).div_const (s - 1)
  have h2 := (tendsto_const_nhds (x := 1 / s)).mul (h_zeta.sub h_mul)
  have h12 : Tendsto (truncatedTitchmarshRHS s) atTop (nhds (1 / (s - 1) - riemannZeta s / s)) := by
    convert h1.sub h2 using 1
    · ext M; unfold truncatedTitchmarshRHS; push_cast; ring
    · simp [sub_zero, one_mul, div_eq_mul_inv, mul_comm]
  exact tendsto_nhds_unique (tendsto_truncatedTitchmarshRHS_eq_unit s hs_pos hs_ne_one) h12

private lemma integral_Ioc_harmonic_recipFract_cpow (n : ℕ) (hn : 1 ≤ n) (s : ℂ)
    (hs_pos : 0 < s.re) (hs_ne_one : s ≠ 1) :
    ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) =
      harmonicUnitSummand s n := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by linarith)
  have hdecomp : (fun x : ℝ => (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) =
      fun x : ℝ => ((1 / x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) -
        ((⌊1 / x⌋ : ℤ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    ext x
    unfold recipFract Int.fract
    push_cast
    ring
  rw [hdecomp, integral_sub (integrableOn_Ioc_truncated_inv_mul_cpow _ (one_div_pos.mpr hn1_pos)
      (1 / (n : ℝ)) hle s) (integrableOn_Ioc_harmonic_floor_cpow n hn s),
    integral_Ioc_inv_mul_cpow _ (one_div_pos.mpr hn1_pos) (1 / (n : ℝ)) hle s hs_ne_one,
    integral_Ioc_harmonic_floor_cpow n hn s hs_pos]
  rw [inv_cpow_nat n (s - 1),
    show ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ^ (s - 1) = ((n + 1 : ℕ) : ℂ) ^ (1 - s) from by
      simpa [Nat.cast_add, Nat.cast_one, neg_sub] using inv_cpow_nat (n + 1) (s - 1)]
  simp only [neg_sub]
  rfl

private lemma norm_harmonicUnitSummand_le_of_le_re (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (s : ℂ) (hs_ge : δ ≤ s.re) (hs_ne_one : s ≠ 1) :
    ‖harmonicUnitSummand s n‖ ≤ ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le hδ hs_ge
  rw [← integral_Ioc_harmonic_recipFract_cpow n hn s hs_pos hs_ne_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by linarith)
  have hsub : Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) ⊆ Ioc (0 : ℝ) 1 :=
    Ioc_subset_Ioc (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity))
  have hint_fn := (integrableOn_Ioc_recipFract_cpow s hs_pos).mono_set hsub
  have hint_rpow : IntegrableOn (fun x : ℝ => x ^ (δ - 1))
      (Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := by
    have hcont : ContinuousOn (fun x : ℝ => x ^ (δ - 1))
        (Icc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := fun x hx =>
      (Real.continuousAt_rpow_const _ _
        (Or.inl (lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hx.1).ne')).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hle_int : ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)),
      ‖(recipFract x : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤
      ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), x ^ (δ - 1) := by
    refine setIntegral_mono_on hint_fn.norm hint_rpow measurableSet_Ioc fun x hx => ?_
    have hx_mem := hsub hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_mem.1, Complex.sub_re, Complex.one_re]
    calc ‖(recipFract x : ℂ)‖ * x ^ (s.re - 1)
        ≤ 1 * x ^ (s.re - 1) :=
          mul_le_mul_of_nonneg_right (norm_recipFract_le_one x) (Real.rpow_nonneg hx_mem.1.le _)
      _ = x ^ (s.re - 1) := one_mul _
      _ ≤ x ^ (δ - 1) := Real.rpow_le_rpow_of_exponent_ge hx_mem.1 hx_mem.2 (by linarith)
  have hval : ∫ x in Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), x ^ (δ - 1) =
      ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ := by
    rw [← intervalIntegral.integral_of_le hle,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < δ - 1))]
    have hδ1 : δ - 1 + 1 = δ := by ring
    have inv_rpow : ∀ m : ℕ, (1 / (m : ℝ)) ^ δ = (m : ℝ) ^ (-δ) := fun m => by
      rw [one_div, Real.inv_rpow (Nat.cast_nonneg m), Real.rpow_neg (Nat.cast_nonneg m)]
    rw [hδ1, inv_rpow n, show (1 / ((n : ℝ) + 1)) ^ δ = ((n + 1 : ℕ) : ℝ) ^ (-δ) from by
      simpa [Nat.cast_add, Nat.cast_one] using inv_rpow (n + 1)]
  exact (norm_integral_le_integral_norm _).trans (hle_int.trans hval.le)

private lemma summable_rpow_diff_div (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-δ) - ((n + 1 + 1 : ℕ) : ℝ) ^ (-δ)) / δ) := by
  let g : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (-δ) / δ
  have hg_nn : ∀ n : ℕ, 0 ≤ g n - g (n + 1) := fun n => by
    have hle : (((n + 1 + 1 : ℕ) : ℝ) ^ (-δ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.le_succ (n + 1)) (by linarith)
    simpa [g, sub_div, Nat.cast_add, Nat.cast_one] using div_nonneg (sub_nonneg.mpr hle) hδ.le
  have hg_tz : Tendsto g atTop (nhds 0) := by
    have hm : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hpow : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-δ)) atTop (nhds 0) := by
      convert (tendsto_rpow_neg_atTop hδ).comp hm using 1
      ext M
      simp [Nat.cast_add, Nat.cast_one]
    simpa [g, zero_div] using hpow.div_const δ
  have hg_t : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (g n - g (n + 1))) atTop
      (nhds (g 0)) := by
    simp_rw [Finset.sum_range_sub' g]
    simpa [sub_zero] using tendsto_const_nhds.sub hg_tz
  simpa [g, sub_div, Nat.cast_add, Nat.cast_one] using
    ((hasSum_iff_tendsto_nat_of_nonneg hg_nn (g 0)).mpr hg_t).summable

private lemma summable_harmonicUnitSummand (s : ℂ) (hs_pos : 0 < s.re) (hs_ne_one : s ≠ 1) :
    Summable (fun n : ℕ => harmonicUnitSummand s (n + 1)) := by
  refine (summable_rpow_diff_div s.re hs_pos).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_harmonicUnitSummand_le_of_le_re (n + 1) (by omega)
      s.re hs_pos s le_rfl hs_ne_one) |>.of_norm

private lemma tsum_harmonicUnitSummand_eq_unit_integral (s : ℂ)
    (hs_pos : 0 < s.re) (hs_ne_one : s ≠ 1) :
    (∑' n : ℕ, harmonicUnitSummand s (n + 1)) =
      ∫ x in Ioc (0 : ℝ) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) := by
  have hs_ne : s ≠ 0 := fun h => by rw [h] at hs_pos; simp at hs_pos
  have ht1 := (summable_harmonicUnitSummand s hs_pos hs_ne_one).hasSum.tendsto_sum_nat
  have heq : (fun M : ℕ => ∑ n ∈ Finset.range M, harmonicUnitSummand s (n + 1)) =
      truncatedTitchmarshRHS s := by
    ext M
    rw [← sum_harmonicUnitSummand_eq_truncatedTitchmarshRHS s hs_ne hs_ne_one M]
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), ih]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 (tendsto_truncatedTitchmarshRHS_eq_unit s hs_pos hs_ne_one)

private lemma analyticOnNhd_tsum_harmonicUnitSummand :
    AnalyticOnNhd ℂ (fun s : ℂ => ∑' n : ℕ, harmonicUnitSummand s (n + 1))
      {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hS_open : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hS_open
  let δ : ℝ := s.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hs.1]
  let Uδ : Set ℂ := {w : ℂ | δ < w.re ∧ w ≠ 1}
  have hUδ_open : IsOpen Uδ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have h_diff_term : ∀ n : ℕ,
      DifferentiableOn ℂ (fun w : ℂ => harmonicUnitSummand w (n + 1)) Uδ := by
    intro n w hw
    have hw_ne_zero : w ≠ 0 := fun h0 => by
      rw [h0] at hw
      simp only [Uδ, Set.mem_ofPred_eq, Complex.zero_re] at hw
      linarith [hw.1, hδ]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2 : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - z)) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hn1)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 + 1 : ℕ) : ℂ) ^ (1 - z)) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hn2)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-z)) w :=
      differentiableAt_id.neg.const_cpow (Or.inl hn1)
    have h4 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 + 1 : ℕ) : ℂ) ^ (-z)) w :=
      differentiableAt_id.neg.const_cpow (Or.inl hn2)
    have h_all : DifferentiableAt ℂ (fun z : ℂ => harmonicUnitSummand z (n + 1)) w := by
      unfold harmonicUnitSummand
      exact ((h1.sub h2).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hw.2)).sub
          (((differentiableAt_const _).div differentiableAt_id hw_ne_zero).mul (h3.sub h4))
    exact h_all.differentiableWithinAt
  have h_diff_Uδ := Complex.differentiableOn_tsum_of_summable_norm (summable_rpow_diff_div δ hδ)
    h_diff_term hUδ_open fun n w hw =>
      norm_harmonicUnitSummand_le_of_le_re (n + 1) (by omega) δ hδ w hw.1.le hw.2
  exact (h_diff_Uδ.differentiableAt
    (hUδ_open.mem_nhds ⟨by dsimp [δ]; linarith [hs.1], hs.2⟩)).differentiableWithinAt

private lemma convex_linear_gt (f : ℂ →ₗ[ℝ] ℝ) (r : ℝ) : Convex ℝ {s : ℂ | r < f s} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  by_cases ha0 : 0 < a
  · calc r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      _ < a * f x + b * f y := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx ha0) (mul_le_mul_of_nonneg_left hy.le hb)
  · have ha0' : a = 0 := le_antisymm (not_lt.mp ha0) ha
    have hb1 : b = 1 := by linarith
    rw [ha0', hb1]
    linarith

private lemma convex_linear_lt (f : ℂ →ₗ[ℝ] ℝ) (r : ℝ) : Convex ℝ {s : ℂ | f s < r} := by
  simpa [neg_lt_neg_iff] using convex_linear_gt (-f) (-r)

theorem riemannZeta_eq_tsum_harmonicUnitSummand (s : ℂ) (hs_pos : 0 < s.re) (hs_ne_one : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * ∑' n : ℕ, harmonicUnitSummand s (n + 1) := by
  let S : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  let F : ℂ → ℂ := fun z =>
    riemannZeta z - z * (1 / (z - 1) - ∑' n : ℕ, harmonicUnitSummand z (n + 1))
  have hS_open : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hF_ana : AnalyticOnNhd ℂ F S := by
    have h_zeta : AnalyticOnNhd ℂ riemannZeta S :=
      DifferentiableOn.analyticOnNhd
        (fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt) hS_open
    have h_pole : AnalyticOnNhd ℂ (fun z : ℂ => (1 : ℂ) / (z - 1)) S :=
      DifferentiableOn.analyticOnNhd (fun z hz => ((differentiableAt_const (1 : ℂ)).div
        (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz.2)).differentiableWithinAt) hS_open
    exact h_zeta.sub (analyticOnNhd_id.mul (h_pole.sub analyticOnNhd_tsum_harmonicUnitSummand))
  have hF_gt_one : ∀ z : ℂ, 1 < z.re → F z = 0 := fun z hz => by
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz; linarith
    have hz1 : z ≠ 1 := fun h1 => by rw [h1] at hz; simp at hz
    have htsum : (∑' n : ℕ, harmonicUnitSummand z (n + 1)) = 1 / (z - 1) - riemannZeta z / z := by
      rw [tsum_harmonicUnitSummand_eq_unit_integral z (by linarith) hz1,
        mellin_recipFract_unit_interval_of_one_lt_re z hz]
    dsimp [F]
    rw [htsum]
    field_simp [hz_ne]
    ring
  let U_top : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
  let U_bot : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0}
  let U_left : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
  have hre0 : Convex ℝ {z : ℂ | 0 < z.re} := convex_linear_gt Complex.reLm 0
  have hright_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have htop_open : IsOpen U_top :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hU_top_sub : U_top ⊆ S := fun z ⟨hz_re, hz_im⟩ =>
    ⟨hz_re, fun h1 => by subst h1; simp at hz_im⟩
  have hU_bot_sub : U_bot ⊆ S := fun z ⟨hz_re, hz_im⟩ =>
    ⟨hz_re, fun h1 => by subst h1; simp at hz_im⟩
  have hU_left_sub : U_left ⊆ S := fun z ⟨hz_re, hz_lt⟩ =>
    ⟨hz_re, fun h1 => by subst h1; simp at hz_lt⟩
  have hzero_top : Set.EqOn F 0 U_top := by
    refine (hF_ana.mono hU_top_sub).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (hre0.inter (convex_linear_gt Complex.imLm 0)).isPreconnected
      (z₀ := (2 : ℂ) + Complex.I) (by simp [U_top]) ?_
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, hright_open.mem_nhds (by simp), fun z hz => hF_gt_one z hz⟩
  have hzero_bot : Set.EqOn F 0 U_bot := by
    refine (hF_ana.mono hU_bot_sub).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (hre0.inter (convex_linear_lt Complex.imLm 0)).isPreconnected
      (z₀ := (2 : ℂ) - Complex.I) (by simp [U_bot]) ?_
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, hright_open.mem_nhds (by simp), fun z hz => hF_gt_one z hz⟩
  have hzero_left : Set.EqOn F 0 U_left := by
    refine (hF_ana.mono hU_left_sub).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (hre0.inter (convex_linear_lt Complex.reLm 1)).isPreconnected
      (z₀ := (1 / 2 : ℂ) + Complex.I) (by simp [U_left]; norm_num) ?_
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U_top, htop_open.mem_nhds (by simp [U_top]), fun z hz => hzero_top hz⟩
  have hFs : F s = 0 := by
    rcases lt_trichotomy s.re 1 with hlt | heq | hgt
    · exact hzero_left ⟨hs_pos, hlt⟩
    · have him : s.im ≠ 0 := fun h0 => hs_ne_one (Complex.ext heq h0)
      rcases lt_or_gt_of_ne him with hneg | hpos
      · exact hzero_bot ⟨hs_pos, hneg⟩
      · exact hzero_top ⟨hs_pos, hpos⟩
    · exact hF_gt_one s hgt
  have h_eq := sub_eq_zero.mp hFs
  rw [h_eq]
  ring

/-- Titchmarsh (1986, Eq. 2.1.5) on `(0, 1]`. -/
theorem mellin_recipFract_unit_interval (s : ℂ) (hs_pos : 0 < s.re) (hs_ne_one : s ≠ 1) :
    ∫ x in Set.Ioc (0 : ℝ) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) =
      1 / (s - 1) - riemannZeta s / s := by
  have hs_ne : s ≠ 0 := fun h => by rw [h] at hs_pos; simp at hs_pos
  rw [← tsum_harmonicUnitSummand_eq_unit_integral s hs_pos hs_ne_one,
    riemannZeta_eq_tsum_harmonicUnitSummand s hs_pos hs_ne_one]
  field_simp [hs_ne]
  ring

end BN2

open BN2 Finset Filter
open scoped Topology

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R3.H1 := by
  intro s hs h1
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hone : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
  have ht := tendsto_truncatedTitchmarshRHS_eq_unit s hs0 hone
  rw [mellin_recipFract_unit_interval s hs0 hone] at ht
  have hv := (tendsto_const_nhds (x := s)).mul ((tendsto_const_nhds (x := 1 / (s - 1))).sub ht)
  rw [show s * (1 / (s - 1) - (1 / (s - 1) - riemannZeta s / s)) = riemannZeta s by
    rw [sub_sub_cancel]; field_simp] at hv
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hv.congr (fun M => ?_)
  have hsum : (∑ n ∈ Finset.Ico 1 (M+1), (n : ℂ) ^ (-s)) =
      ∑ j ∈ Finset.range M, ((j : ℂ) + 1) ^ (-s) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m+1), Finset.sum_range_succ, ih]
      simp
  dsimp only [truncatedTitchmarshRHS]
  rw [hsum, Finset.sum_range_succ]
  push_cast
  have hm : (M : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  rw [show ((M : ℂ)+1)^(1-s) = ((M : ℂ)+1)*((M : ℂ)+1)^(-s) by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hm, Complex.cpow_one]]
  rw [show 1-s = -(s-1) by ring]
  field_simp [h0, sub_ne_zero.mpr hone]
  <;> ring
