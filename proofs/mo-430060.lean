import OMAStatements.S_mo_430060
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Algebra.Field.GeomSum

open scoped BigOperators Topology
open Filter Finset
open OMA.S_mo_430060

namespace ToddProof

private lemma difference {t : ℝ} (ht : t ≠ 0) : Real.exp t - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h => ht (Real.exp_injective (h.trans Real.exp_zero.symm))

private lemma factor {a b : ℝ} (h : a ≠ b) :
    toddFunc (a - b) / (a - b) = Real.exp a / (Real.exp a - Real.exp b) := by
  have hd : a - b ≠ 0 := sub_ne_zero.mpr h
  have he : Real.exp a - Real.exp b ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_injective.ne h)
  rw [toddFunc, neg_sub, Real.exp_sub]
  have hz : 1 - Real.exp b / Real.exp a ≠ 0 := by
    intro hz
    apply he
    have := (div_eq_iff (Real.exp_ne_zero a)).mp (sub_eq_zero.mp hz).symm
    exact sub_eq_zero.mpr (by simpa only [one_mul] using this.symm)
  field_simp

private lemma todd_eq {t : ℝ} (ht : t ≠ 0) :
    toddFunc t = t + t / (Real.exp t - 1) := by
  have h := factor (a := t) (b := 0) (by exact ht)
  rw [sub_zero, Real.exp_zero, div_eq_iff ht] at h
  rw [h]
  field_simp [difference ht]
  ring

private lemma functional (t : ℝ) (ht : t ≠ 0) :
    toddFunc t - toddFunc (-t) = t := by
  have h := factor (a := 0) (b := t) (Ne.symm ht)
  rw [zero_sub, Real.exp_zero, div_eq_iff (neg_ne_zero.mpr ht)] at h
  rw [h, todd_eq ht]
  have he := difference ht
  have he' : 1 - Real.exp t ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp he).symm
  field_simp [he, he']
  ring

private noncomputable def mat {n : ℕ} (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.projVandermonde (fun _ => 1) (fun i => Real.exp (x i))

private lemma mat_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    mat x i j = Real.exp (weylRho n j * x i) := by
  simp only [mat, Matrix.projVandermonde, Matrix.rectVandermonde, one_pow, one_mul,
    weylRho, Real.exp_nat_mul, Nat.sub_sub, Nat.add_comm 1]
  rfl

private lemma det_product {n : ℕ} (x : Fin n → ℝ) :
    (mat x).det = Real.exp (∑ i, weylRho n i * x i) * weylDenom x := by
  rw [mat, Matrix.det_projVandermonde, Real.exp_sum, weylDenom, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [one_mul]
  rw [weylRho, Real.exp_nat_mul, ← Fin.card_Ioi, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [neg_sub, Real.exp_sub]
  field_simp [Real.exp_ne_zero (x i)]

private lemma denominator {n : ℕ} (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i, weylRho n i * x (σ i))) =
      Real.exp (∑ i, weylRho n i * x i) * weylDenom x := by
  rw [← det_product, Matrix.det_apply']
  simp_rw [mat_apply, Real.exp_sum]

private lemma det_nonzero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    (mat x).det ≠ 0 := by
  rw [mat, Matrix.det_projVandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  simpa only [one_mul] using
    sub_ne_zero.mpr (Real.exp_injective.ne (hx.ne (Finset.mem_Ioi.mp hj).ne))

private lemma localization {n : ℕ} (μ x : Fin n → ℝ)
    (hx : Function.Injective x) (σ : Equiv.Perm (Fin n)) :
    toddLocalizationTerm μ x σ =
      ((Equiv.Perm.sign σ : ℝ) *
        Real.exp (∑ i, (μ i + weylRho n i) * x (σ i))) /
        (Real.exp (∑ i, weylRho n i * x i) * weylDenom x) := by
  let y : Fin n → ℝ := x ∘ σ
  have hy : Function.Injective y := hx.comp σ.injective
  have hdet : (mat y).det = (Equiv.Perm.sign σ : ℝ) * (mat x).det := by
    exact Matrix.det_permute σ (mat x)
  have hp :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (toddFunc (y i - y j) / (y i - y j))) =
        Real.exp (∑ i, weylRho n i * y i) / (mat y).det := by
    rw [mat, Matrix.det_projVandermonde, Real.exp_sum, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [one_mul]
    rw [weylRho, Real.exp_nat_mul, ← Fin.card_Ioi, ← Finset.prod_const,
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    exact factor (hy.ne (Finset.mem_Ioi.mp hj).ne)
  have hs : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  change Real.exp (∑ i, μ i * y i) *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (toddFunc (y i - y j) / (y i - y j))) = _
  rw [hp, hdet, ← det_product]
  simp only [add_mul, Finset.sum_add_distrib, Real.exp_add]
  change Real.exp (∑ i, μ i * y i) * _ =
    (Equiv.Perm.sign σ : ℝ) *
      (Real.exp (∑ i, μ i * y i) * Real.exp (∑ i, weylRho n i * y i)) / (mat x).det
  have hinv : (Equiv.Perm.sign σ : ℝ)⁻¹ = (Equiv.Perm.sign σ : ℝ) :=
    inv_eq_of_mul_eq_one_right hs
  simp only [div_eq_mul_inv, mul_inv, hinv]
  ring

private lemma summed {n : ℕ} (μ x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm μ x σ) = weylCharSum μ x := by
  rw [weylCharSum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [localization μ x hx, div_eq_mul_inv]

private lemma genus {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm (fun _ => 0) x σ) = 1 := by
  rw [summed _ _ hx, weylCharSum]
  simp only [zero_add]
  rw [denominator, ← det_product, div_self (det_nonzero hx)]

private lemma rank_two (m : ℕ) (a b : ℝ) (h : a ≠ b) :
    Real.exp ((m : ℝ) * a) * (toddFunc (a - b) / (a - b)) +
        Real.exp ((m : ℝ) * b) * (toddFunc (b - a) / (b - a)) =
      ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) := by
  have he := Real.exp_injective.ne h
  rw [factor h, factor h.symm]
  simp_rw [Real.exp_add, Real.exp_nat_mul]
  rw [show (∑ k ∈ Finset.range (m + 1), Real.exp a ^ k * Real.exp b ^ (m - k)) =
      (Real.exp a ^ (m + 1) - Real.exp b ^ (m + 1)) / (Real.exp a - Real.exp b) by
    simpa only [Nat.add_sub_cancel] using
      (Commute.all (Real.exp a) (Real.exp b)).geom_sum₂ he (m + 1)]
  simp only [pow_succ]
  field_simp [sub_ne_zero.mpr he, sub_ne_zero.mpr he.symm]
  ring

private lemma exp_slope :
    Tendsto (fun t : ℝ => (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
  simpa only [slope_fun_def_field, sub_zero, Real.exp_zero] using
    (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0))

private lemma exp_remainder :
    Tendsto (fun t : ℝ => (Real.exp t - 1 - t) / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hf (t : ℝ) : HasDerivAt (fun x : ℝ => Real.exp x - 1 - x) (Real.exp t - 1) t := by
    exact ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
  have hg (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    have h : HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    simpa only [pow_two, two_mul, one_mul, mul_one] using h
  have hf0 : Tendsto (fun t : ℝ => Real.exp t - 1 - t) (𝓝 0) (𝓝 0) := by
    simpa using (hf 0).continuousAt.tendsto
  have hg0 : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (hg 0).continuousAt.tendsto
  have hdiv : Tendsto (fun t : ℝ => (Real.exp t - 1) / (2 * t))
      (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h : Tendsto (fun t : ℝ => ((Real.exp t - 1) / t) / 2)
        (𝓝[≠] 0) (𝓝 (1 / 2)) :=
      exp_slope.div tendsto_const_nhds (by norm_num : (2 : ℝ) ≠ 0)
    convert h using 1
    funext t
    rw [div_div, mul_comm t 2]
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · exact HasDerivAt.lhopital_zero_left_on_Ioo (a := -1) (by norm_num)
      (fun t _ => hf t) (fun t _ => hg t)
      (fun t ht => mul_ne_zero (by norm_num) ht.2.ne)
      (hf0.mono_left nhdsWithin_le_nhds) (hg0.mono_left nhdsWithin_le_nhds)
      (hdiv.mono_left (nhdsLT_le_nhdsNE 0))
  · exact HasDerivAt.lhopital_zero_right_on_Ioo (b := 1) (by norm_num)
      (fun t _ => hf t) (fun t _ => hg t)
      (fun t ht => mul_ne_zero (by norm_num) ht.1.ne.symm)
      (hf0.mono_left nhdsWithin_le_nhds) (hg0.mono_left nhdsWithin_le_nhds)
      (hdiv.mono_left (nhdsGT_le_nhdsNE 0))

private lemma todd_limit : Tendsto toddFunc (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => t + ((Real.exp t - 1) / t)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).add (exp_slope.inv₀ one_ne_zero)
  refine tendsto_nhdsWithin_congr (fun t ht => ?_) h
  rw [todd_eq (by simpa using ht), inv_div]

private lemma todd_slope :
    Tendsto (fun t : ℝ => (toddFunc t - 1) / t) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h : Tendsto (fun t : ℝ => 1 - ((Real.exp t - 1 - t) / t ^ 2) / ((Real.exp t - 1) / t))
      (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h' : Tendsto
        (fun t : ℝ => 1 - ((Real.exp t - 1 - t) / t ^ 2) / ((Real.exp t - 1) / t))
        (𝓝[≠] 0) (𝓝 (1 - (1 / 2) / 1)) :=
      tendsto_const_nhds.sub (exp_remainder.div exp_slope one_ne_zero)
    convert h' using 1
    norm_num
  refine tendsto_nhdsWithin_congr (fun t ht => ?_) h
  have ht' : t ≠ 0 := by simpa using ht
  rw [todd_eq ht']
  field_simp [ht', difference ht']
  ring

private lemma rank_two_limit (m : ℕ) :
    Tendsto (fun t : ℝ => Real.exp ((m : ℝ) * t) * (toddFunc t / t) +
      toddFunc (-t) / (-t)) (𝓝[≠] 0) (𝓝 ((m : ℝ) + 1)) := by
  have hcont : Continuous fun t : ℝ => ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * t) := by
    exact continuous_finsetSum _ fun _ _ => by fun_prop
  have h := (hcont.continuousAt (x := 0)).tendsto.mono_left
    (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simp only [mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one] at h
  refine tendsto_nhdsWithin_congr (fun t ht => ?_) h
  simpa only [sub_zero, zero_sub, mul_zero, Real.exp_zero, one_mul, add_zero] using
    (rank_two m t 0 (by simpa using ht)).symm

end ToddProof

open ToddProof in
theorem OMA.solution : type_of% @OMA.S_mo_430060.main := by
  exact ⟨⟨functional, todd_limit, todd_slope⟩,
    fun _ μ x hx => ⟨localization μ x hx, summed μ x hx⟩,
    fun _ x => denominator x, fun _ x hx => genus x hx,
    fun m => ⟨rank_two m, rank_two_limit m⟩⟩
