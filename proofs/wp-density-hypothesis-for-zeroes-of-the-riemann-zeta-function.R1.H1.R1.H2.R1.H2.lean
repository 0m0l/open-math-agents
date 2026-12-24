import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H2_R1
import Mathlib

/-!
# A signed vertical mean of mollified zeta

For H2 of @zxcipo753's reduction #289076, shift the integral from the
line at σ to the line at 2. On the two horizontal edges, cut the Mellin
integral at 1/(⌊T⌋+1), bounding both factors by constants times T^(1-σ).
On the right edge the constant term cancels. Each remaining frequency
is at least log 2 and the coefficients there are absolutely summable.

The BN2 lemmas below are adapted from @vailKAKO's proof (PR #152333),
whose analytic inputs come from @mattdorman's forward proof (PR #21702).
https://github.com/lefttosolve2/open-math-agents/blob/e7317f3ffab6f61b75e71e9bec7cf9781948610d/proofs/RiemannHypothesis.beurling_nyman_criterion.R1.H1.R1.H1.R1.H1.R1.H1.lean

We reuse their Mellin continuation via the earlier ERH step
R2.H2.R2.H1.R1.H2.R3.H1. Here the cutoff also needs a uniform tail bound.
-/

namespace BN2
open MeasureTheory Set Filter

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
namespace SignedMean

open MeasureTheory Complex

theorem small_weight (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ s : ℂ, σ ≤ s.re → ∀ a : ℕ → ℂ,
      (∀ n, ‖a n‖ ≤ 1) →
      ‖∑ n ∈ Finset.range ⌊T⌋₊, a n * ((n : ℂ) + 1) ^ (-s)‖ ≤ C * T ^ (1 - σ) := by
  have hp : 0 < 1 - σ := sub_pos.mpr hσ'
  refine ⟨(1 - σ)⁻¹, by positivity, ?_⟩
  intro T hT s hs a ha
  rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  calc
    _ ≤ (1 - σ) * ∑ n ∈ Finset.range ⌊T⌋₊, ‖a n * ((n : ℂ) + 1) ^ (-s)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp.le
    _ ≤ ∑ n ∈ Finset.range ⌊T⌋₊,
          (((n + 1 : ℕ) : ℝ) ^ (1 - σ) - (n : ℝ) ^ (1 - σ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [norm_mul, ← Nat.cast_add_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),
        Complex.neg_re]
      calc
        _ ≤ (1 - σ) * ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
          apply mul_le_mul_of_nonneg_left _ hp.le
          exact (mul_le_of_le_one_left (by positivity) (ha n)).trans
            (Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg hs))
        _ ≤ _ := by
          have h := Real.geom_mean_le_arith_mean2_weighted hp.le hσ.le
            (Nat.cast_nonneg n) hn.le (sub_add_cancel 1 σ)
          apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn σ)
          rw [mul_assoc, ← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero, mul_one,
            sub_mul, ← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
          rw [Nat.cast_add_one] at h ⊢
          linarith only [h]
    _ ≤ T ^ (1 - σ) := by
      rw [Finset.sum_range_sub (fun n : ℕ => (n : ℝ) ^ (1 - σ)),
        Nat.cast_zero, Real.zero_rpow hp.ne', sub_zero]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) hp.le

theorem small_sum (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ s : ℂ, σ ≤ s.re →
      ‖∑ n ∈ Finset.range ⌊T⌋₊, ((n : ℂ) + 1) ^ (-s)‖ ≤ C * T ^ (1 - σ) := by
  obtain ⟨C, hC, h⟩ := small_weight σ hσ hσ'
  refine ⟨C, hC, ?_⟩
  intro T hT s hs
  simpa only [one_mul] using h T hT s hs (fun _ => 1) (by simp)

end SignedMean
namespace SignedMean
open BN2 MeasureTheory Set

/-- Bound the omitted part of the Mellin integral uniformly for `σ ≤ s.re`. -/
theorem tail_bound (σ : ℝ) (hσ : 0 < σ) (T : ℝ) (hT : 2 ≤ T) (s : ℂ) (hs : σ ≤ s.re) :
    ‖∫ x in Ioc (0 : ℝ) (1 / ((⌊T⌋₊ : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤
      T ^ (-σ) / σ := by
  have h0 : (0 : ℝ) ≤ 1 / ((⌊T⌋₊ : ℝ) + 1) := by positivity
  have h1 : 1 / ((⌊T⌋₊ : ℝ) + 1) ≤ (1 : ℝ) :=
    div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  have hp : -1 < σ - 1 := by linarith
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) (1 / ((⌊T⌋₊ : ℝ) + 1)), x ^ (σ - 1) := by
      refine norm_integral_le_of_norm_le ?_ ?_
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp (intervalIntegral.intervalIntegrable_rpow' hp)
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
        apply (mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) (norm_recipFract_le_one x)).trans
        exact Real.rpow_le_rpow_of_exponent_ge hx.1 (hx.2.trans h1) (sub_le_sub hs (le_refl 1))
    _ = ((⌊T⌋₊ : ℝ) + 1) ^ (-σ) / σ := by
      rw [← intervalIntegral.integral_of_le h0, integral_rpow (Or.inl hp),
        sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, one_div,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by linarith) (Nat.lt_floor_add_one T).le (neg_nonpos.mpr hσ.le)) hσ.le

end SignedMean

namespace SignedMean
open BN2 MeasureTheory Set

/- Splitting Titchmarsh's integral at 1/(M+1) isolates a short Dirichlet sum. -/
set_option maxHeartbeats 600000 in
private theorem zeta_cutoff (M : ℕ) (s : ℂ) (hs_pos : 0 < s.re) (hone : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.range M, ((n : ℂ) + 1) ^ (-s)) +
      (s + M) / (s - 1) * ((M + 1 : ℕ) : ℂ) ^ (-s) -
      s * ∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) := by
  have hsum : (∑ n ∈ Finset.Ico 1 (M+1), (n : ℂ) ^ (-s)) =
      ∑ j ∈ Finset.range M, ((j : ℂ) + 1) ^ (-s) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m+1), Finset.sum_range_succ, ih]
      simp
  have h0 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
  have h1 : 1 / ((M : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
  have hint := integrableOn_Ioc_recipFract_cpow s hs_pos
  have hsplit : ∫ x in Ioc (0 : ℝ) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1) =
      (∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) +
      (∫ x in Ioc (1 / ((M : ℝ) + 1)) 1, (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) := by
    rw [(Ioc_union_Ioc_eq_Ioc h0 h1).symm]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right h1)) (hint.mono_set (Ioc_subset_Ioc_left h0))
  rw [mellin_recipFract_unit_interval s hs_pos hone,
    integral_Ioc_truncated_recipFract_cpow M s hs_pos hone] at hsplit
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs_pos; simp at hs_pos
  have hz : riemannZeta s = s * (1 / (s - 1) -
      ((∫ x in Ioc (0 : ℝ) (1 / ((M : ℝ) + 1)), (recipFract x : ℂ) * (x : ℂ) ^ (s - 1)) +
      truncatedTitchmarshRHS s M)) := by
    rw [← hsplit, sub_sub_cancel]
    field_simp
  rw [hz]
  unfold truncatedTitchmarshRHS
  rw [hsum]
  push_cast
  have hm : (M : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  rw [show ((M : ℂ)+1)^(1-s) = ((M : ℂ)+1)*((M : ℂ)+1)^(-s) by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hm, Complex.cpow_one]]
  field_simp [hs0, sub_ne_zero.mpr hone]
  ring

theorem zeta_bound (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 →
    1 ≤ s.im → s.im ≤ T → ‖riemannZeta s‖ ≤ C * T ^ (1 - σ) := by
  obtain ⟨C, hC, hsum⟩ := small_sum σ hσ hσ'
  refine ⟨C + 3 + 2 / σ, by positivity, ?_⟩
  intro T hT s hs hs' hi hi'
  have hs_pos := hσ.trans_le hs
  have hTp : 0 < T := by linarith
  have hone : s ≠ 1 := fun h => by rw [h] at hi; norm_num at hi
  have hsN : ‖s‖ ≤ 2 * T := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hs_pos, abs_of_nonneg (by linarith : 0 ≤ s.im)]
    linarith
  have hden : 1 ≤ ‖s - 1‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    simpa using hi
  have hquot : ‖(s + (⌊T⌋₊ : ℂ)) / (s - 1)‖ ≤ 3 * T := by
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hden).trans ((norm_add_le _ _).trans ?_)
    rw [Complex.norm_natCast]
    linarith [Nat.floor_le hTp.le]
  have hpow : ‖((⌊T⌋₊ + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ T ^ (-σ) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _) _, Complex.neg_re, Nat.cast_add_one]
    exact (Real.rpow_le_rpow_of_nonpos hTp (Nat.lt_floor_add_one T).le (neg_nonpos.mpr hs_pos.le)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs))
  rw [zeta_cutoff ⌊T⌋₊ s hs_pos hone]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul]
  refine (add_le_add (add_le_add (hsum T hT s hs)
    (mul_le_mul hquot hpow (norm_nonneg _) (by positivity)))
    (mul_le_mul hsN (tail_bound σ hσ T hT s hs) (norm_nonneg _) (by positivity))).trans ?_
  rw [sub_eq_add_neg, Real.rpow_add hTp, Real.rpow_one]
  exact le_of_eq (by ring)

end SignedMean

namespace SignedMean
open MeasureTheory Complex

noncomputable def moll (T : ℝ) (s : ℂ) :=
  ∑ n ∈ Finset.range ⌊T⌋₊, (ArithmeticFunction.moebius (n + 1) : ℂ) * ((n : ℂ) + 1) ^ (-s)

-- On the line Re(s) = 2 the Dirichlet series has a summable majorant.
noncomputable def rterm (n : ℕ) (t : ℝ) := ((n:ℂ)+1) ^ (-((2:ℂ) + (t:ℂ) * I))
noncomputable def rwgt (n : ℕ) := 1 / ((n:ℝ) + 1)^2

lemma rwgt_pos (n : ℕ) : 0 < rwgt n := by
  unfold rwgt
  positivity

lemma rterm_norm (n : ℕ) (t : ℝ) : ‖rterm n t‖ = rwgt n := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  unfold rterm rwgt
  rw [show (n:ℂ) + 1 = ((n : ℝ) + 1 : ℝ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos hn]
  simp only [neg_re, add_re, re_ofNat, mul_I_re, ofReal_im, neg_zero, add_zero,
    Real.rpow_neg hn.le, Real.rpow_two, one_div]

lemma rterm_cont (n : ℕ) : Continuous (rterm n) := by
  unfold rterm
  apply Continuous.const_cpow
  · fun_prop
  · exact Or.inl (by exact_mod_cast Nat.succ_ne_zero n)

lemma rwgt_sum : Summable rwgt := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
  unfold rwgt
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

lemma rterm_sum (t : ℝ) :
    HasSum (fun n => rterm n t) (riemannZeta ((2 : ℂ) + (t:ℂ) * I)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp)]
  simp only [one_div, ← Complex.cpow_neg]
  exact (rwgt_sum.of_norm_bounded (f := fun n => rterm n t)
    fun n => (rterm_norm n t).le).hasSum

-- The term with n = m = 0 contributes exactly 1. Remove it before integrating.
noncomputable def rpair (n m : ℕ) (t : ℝ) :=
  if n + m = 0 then 0 else rterm n t * rterm m t

lemma rpair_cont (n m : ℕ) : Continuous (rpair n m) := by
  unfold rpair
  by_cases h : n + m = 0
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    exact (rterm_cont n).mul (rterm_cont m)

noncomputable def rrow (T : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ m ∈ Finset.range ⌊T⌋₊, (ArithmeticFunction.moebius (m + 1) : ℂ) * rpair n m t

lemma rrow_sum (T : ℝ) (hT : 2 ≤ T) (t : ℝ) :
    HasSum (fun n => rrow T n t)
      (riemannZeta ((2:ℂ) + (t:ℂ) * I) * moll T ((2:ℂ) + (t:ℂ) * I) - 1) := by
  have h0 : 0 ∈ Finset.range ⌊T⌋₊ :=
    Finset.mem_range.mpr (Nat.floor_pos.mpr (by linarith))
  refine (((rterm_sum t).mul_right _).sub (hasSum_ite_eq (0:ℕ) (1:ℂ))).congr_fun ?_
  intro n
  have hpair (m : ℕ) :
      (ArithmeticFunction.moebius (m + 1) : ℂ) * rpair n m t =
      rterm n t * ((ArithmeticFunction.moebius (m + 1) : ℂ) * rterm m t) -
      (if m = 0 then (if n = 0 then (1:ℂ) else 0) else 0) := by
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
      simp [rpair, hn, hm, rterm]
    ring
  unfold rrow
  simp_rw [hpair]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', h0, if_true, ← Finset.mul_sum]
  rfl

lemma rrow_cont (T : ℝ) (n : ℕ) : Continuous (rrow T n) := by
  unfold rrow
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (rpair_cont n m)

lemma rsum_bound (T : ℝ) (c : ℝ) (hc : 0 ≤ c) (v : ℕ → ℂ)
    (hv : ∀ m, ‖v m‖ ≤ c * rwgt m) :
    ‖∑ m ∈ Finset.range ⌊T⌋₊, (ArithmeticFunction.moebius (m + 1) : ℂ) * v m‖ ≤
      c * ∑' m, rwgt m := by
  calc
    _ ≤ ∑ m ∈ Finset.range ⌊T⌋₊, c * rwgt m := by
      refine norm_sum_le_of_le _ fun m _ => ?_
      have hm : ‖(ArithmeticFunction.moebius (m + 1) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m+1))
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (hv m)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rwgt_sum.sum_le_tsum _
        (fun m _ => (rwgt_pos m).le)) hc

lemma rrow_le (T : ℝ) (n : ℕ) (t : ℝ) :
    ‖rrow T n t‖ ≤ rwgt n * ∑' m, rwgt m := by
  refine rsum_bound T _ (rwgt_pos n).le (fun m => rpair n m t) fun m => ?_
  unfold rpair
  split
  · rw [norm_zero]
    exact mul_nonneg (rwgt_pos n).le (rwgt_pos m).le
  · rw [norm_mul, rterm_norm, rterm_norm]

lemma rrow_integral_sum (T : ℝ) (hT : 2 ≤ T) :
    HasSum (fun n => ∫ t in (1:ℝ)..T, rrow T n t)
      (∫ t in (1:ℝ)..T,
        (riemannZeta ((2:ℂ) + (t:ℂ) * I) * moll T ((2:ℂ) + (t:ℂ) * I) - 1)) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := rrow T) (fun n _ => rwgt n * ∑' m, rwgt m)
    (fun n => (rrow_cont T n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t _ => rrow_le T n t)
    (ae_of_all _ fun _ _ => rwgt_sum.mul_right _) intervalIntegrable_const
    (ae_of_all _ fun t _ => rrow_sum T hT t)

-- Every remaining frequency has magnitude at least log 2. Integrate each
-- exponential by dividing it by its constant logarithmic derivative.
lemma rterm_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (rterm n) (rterm n t * Complex.log (n + 1 : ℂ) * (-I)) t := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hd : HasDerivAt (fun z : ℂ => -(2 + z * I)) (-I) (t : ℂ) := by
    simpa only [one_mul] using! (((hasDerivAt_id' (t : ℂ)).mul_const I).const_add 2).neg
  exact (hd.const_cpow (Or.inl hn)).comp_ofReal

lemma osc_bound (n m : ℕ) (h : 0 < n + m) (T : ℝ) :
    ‖∫ t in (1:ℝ)..T, rterm n t * rterm m t‖ ≤
      2 / Real.log 2 * (rwgt n * rwgt m) := by
  let q := (Complex.log (n + 1 : ℂ) + Complex.log (m + 1 : ℂ)) * (-I)
  have hq : Real.log 2 ≤ ‖q‖ := by
    unfold q
    rw [norm_mul, norm_neg, norm_I, mul_one]
    refine le_trans ?_ (Complex.re_le_norm _)
    have he (k : ℕ) : (k : ℂ) + 1 = ((k : ℝ) + 1 : ℝ) := by simp
    rw [add_re, he n, he m, log_ofReal_re, log_ofReal_re,
      ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by norm_num)
    have hx : (1 : ℝ) ≤ n + m := by exact_mod_cast h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) m)]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnq : q ≠ 0 := norm_pos_iff.mp (hl.trans_le hq)
  let f (t : ℝ) := rterm n t * rterm m t
  have hd (t : ℝ) : HasDerivAt f (f t * q) t := by
    convert! (rterm_deriv n t).mul (rterm_deriv m t) using 1
    unfold f q
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have ha (t : ℝ) : HasDerivAt (fun u => f u / q) (f t) t := by
    simpa only [mul_div_cancel_right₀ _ hnq] using (hd t).div_const q
  change ‖∫ t in (1:ℝ)..T, f t‖ ≤ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ha t)
    (hc.intervalIntegrable _ _), ← sub_div, norm_div]
  have hf (t : ℝ) : ‖f t‖ = rwgt n * rwgt m := by
    unfold f; rw [norm_mul, rterm_norm, rterm_norm]
  calc
    _ ≤ (‖f T‖ + ‖f 1‖) / Real.log 2 :=
      div_le_div₀ (by positivity) (norm_sub_le _ _) hl hq
    _ = _ := by rw [hf, hf]; ring

lemma rrow_integral_le (T : ℝ) (n : ℕ) :
    ‖∫ t in (1:ℝ)..T, rrow T n t‖ ≤ 2 / Real.log 2 * rwgt n * ∑' m, rwgt m := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ 2 / Real.log 2 * rwgt n := mul_nonneg (by positivity) (rwgt_pos n).le
  unfold rrow
  rw [intervalIntegral.integral_finsetSum
    (f := fun m t => (ArithmeticFunction.moebius (m + 1) : ℂ) * rpair n m t) (fun m _ =>
    (continuous_const.mul (rpair_cont n m)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  refine rsum_bound T _ hc (fun m => ∫ t in (1:ℝ)..T, rpair n m t) fun m => ?_
  by_cases h : n + m = 0
  · simp only [rpair, if_pos h, intervalIntegral.integral_zero, norm_zero]
    exact mul_nonneg hc (rwgt_pos m).le
  · simp only [rpair, if_neg h, mul_assoc]
    exact osc_bound n m (Nat.pos_of_ne_zero h) T

theorem right_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ‖∫ t in (1:ℝ)..T, (riemannZeta ((2:ℂ) + (t:ℂ) * I) *
      moll T ((2:ℂ) + (t:ℂ) * I) - 1)‖ ≤ C := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : 0 < ∑' m, rwgt m :=
    rwgt_sum.tsum_pos (fun m => (rwgt_pos m).le) 0 (rwgt_pos 0)
  refine ⟨2 / Real.log 2 * (∑' m, rwgt m) * ∑' m, rwgt m, by positivity, ?_⟩
  intro T hT
  exact (rrow_integral_sum T hT).norm_le_of_bounded
    ((rwgt_sum.hasSum.mul_left _).mul_right _) (rrow_integral_le T)

end SignedMean

namespace SignedMean
open MeasureTheory Complex

theorem edges_bound (σ T M : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ht : 2 ≤ T)
    (f : ℂ → ℂ)
    (hf : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → s.im ≤ T → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → s.im ≤ T → ‖f s‖ ≤ M) :
    (∫ t in Set.Icc (1:ℝ) T, (f ((σ:ℂ)+(t:ℂ)*I)).re) ≤
      ‖∫ t in (1:ℝ)..T, f ((2:ℂ)+(t:ℂ)*I)‖ + 4*M := by
  have hs : σ ≤ 2 := by linarith
  have hT : 1 ≤ T := by linarith
  let g (x y : ℝ) := f ((x : ℂ) + (y : ℂ) * I)
  let V (x : ℝ) := ∫ y in (1 : ℝ)..T, g x y
  let H (y : ℝ) := ∫ x in σ..(2 : ℝ), g x y
  have heq : H 1 - H T + I • V 2 - I • V σ = 0 := by
    refine integral_boundary_rect_eq_zero_of_differentiableOn f ⟨σ, 1⟩ ⟨2, T⟩ ?_
    intro s h
    change s.re ∈ Set.uIcc σ 2 ∧ s.im ∈ Set.uIcc 1 T at h
    rw [Set.uIcc_of_le hs, Set.uIcc_of_le hT] at h
    exact (hf s h.1.1 h.1.2 h.2.1 h.2.2).differentiableWithinAt
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb ⟨σ, 1⟩ le_rfl hs le_rfl hT)
  have hH (y : ℝ) (hy : 1 ≤ y) (hy' : y ≤ T) : ‖H y‖ ≤ 2 * M := by
    calc
      ‖H y‖ ≤ M * |2 - σ| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        rw [Set.uIoc_of_le hs] at hx
        exact hb _ (by simp [hx.1.le]) (by simp [hx.2]) (by simp [hy]) (by simp [hy'])
      _ ≤ 2 * M := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs), mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) hM
  have hV : ‖V σ‖ ≤ ‖V 2‖ + 4 * M := by
    have h := (norm_add_le (H 1 - H T) (I • V 2)).trans
      (add_le_add_left (norm_sub_le (H 1) (H T)) _)
    rw [sub_eq_zero.mp heq, norm_smul, norm_smul, norm_I, one_mul, one_mul] at h
    linarith only [h, hH 1 le_rfl hT, hH T hT le_rfl]
  have hc : ContinuousOn (g σ) (Set.Icc 1 T) := by
    intro t ht'
    have hf' := hf ((σ : ℂ) + (t : ℂ)*I) (by simp) (by simp [hs])
      (by simp [ht'.1]) (by simp [ht'.2])
    exact (hf'.continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I)
      (by fun_prop)).continuousWithinAt
  have hr : (∫ t in Set.Icc (1 : ℝ) T, (g σ t).re) = (V σ).re := by
    unfold V
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    exact integral_re hc.integrableOn_Icc
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  exact hr.le.trans ((re_le_norm _).trans hV)

end SignedMean

open SignedMean

theorem OMA.solution : OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H2_R1.H2 := by
  intro σ η hσ₀ hσ₁ hη
  have hs : 0 < σ := by linarith
  have hs' : σ < 1 := by linarith
  obtain ⟨A, ha, hA⟩ := zeta_bound σ hs hs'
  obtain ⟨B, hb, hB⟩ := small_weight σ hs hs'
  obtain ⟨C, hc, hC⟩ := right_bound
  refine ⟨C + 4 * (A * B + 1), by positivity, ?_⟩
  intro T ht
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ : 0 < T := by linarith
  let f : ℂ → ℂ := fun s => riemannZeta s * moll T s - 1
  have diff : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → s.im ≤ T →
      DifferentiableAt ℂ f s := by
    intro s _ _ hi _
    have hne : s ≠ 1 := by
      intro h
      rw [h, Complex.one_im] at hi
      norm_num at hi
    refine ((differentiableAt_riemannZeta hne).mul ?_).sub_const 1
    unfold moll
    apply DifferentiableAt.fun_sum
    intro n _
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (.inl hn))
  have bound : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → s.im ≤ T →
      ‖f s‖ ≤ A * B * T ^ (2 * (1 - σ)) + 1 := by
    intro s h1 h2 h3 h4
    have hm : ‖moll T s‖ ≤ B * T ^ (1 - σ) := by
      refine hB T ht s h1 (fun n => (ArithmeticFunction.moebius (n+1) : ℂ)) ?_
      intro n
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    calc
      ‖f s‖ ≤ ‖riemannZeta s * moll T s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ A * T ^ (1 - σ) * (B * T ^ (1 - σ)) + 1 := by
        rw [norm_mul, norm_one]
        exact add_le_add_left (mul_le_mul (hA T ht s h1 h2 h3 h4) hm
          (norm_nonneg _) (by positivity)) _
      _ = _ := by rw [two_mul, Real.rpow_add ht₀]; ring
  have hp : 0 ≤ 2 * (1 - σ) := by linarith
  have ht' := Real.one_le_rpow ht₁ hp
  refine (edges_bound σ T _ hs hs' ht f diff bound).trans ?_
  have hr : ‖∫ t in (1:ℝ)..T, f ((2:ℂ)+(t:ℂ)*Complex.I)‖ ≤ C := hC T ht
  calc
    _ ≤ (C + 4 * (A * B + 1)) * T ^ (2 * (1 - σ)) := by
      nlinarith [mul_le_mul_of_nonneg_left ht' hc.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith)) (by positivity)
