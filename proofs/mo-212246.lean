import OMAStatements.S_mo_212246

-- Problem: mo-212246
-- Credit: @apullin

/- A standard Gaussian gives a vector lift of scalar functions on the sign cube.
   The lift preserves the first correlations and contracts both the supremum norm
   and the sum of squares. Applying it to the clipped scalar sum proves the
   squared hinge comparison proposed by Iosif Pinelis in MathOverflow 212246.
   An integral of these hinge functions yields every exponent above two. -/

open scoped BigOperators RealInnerProductSpace Interval
open MeasureTheory ProbabilityTheory

namespace MomentLift212246

noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

noncomputable def gaussAbs : ℝ := ∫ z : ℝ, |z| ∂(gaussianReal 0 1)

theorem gaussAbs_pos : 0 < gaussAbs := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hi : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := IsGaussian.integrable_id.abs
  unfold gaussAbs
  rw [integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _) hi]
  have hs : Function.support (fun z : ℝ => |z|) = ({0} : Set ℝ)ᶜ := by
    ext z; simp [Function.mem_support]
  rw [hs, measure_compl (measurableSet_singleton _)] <;> simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_abs_inner (v : E) :
    (∫ z : E, |⟪v, z⟫| ∂(stdGaussian E)) = ‖v‖ * gaussAbs := by
  let L : E →L[ℝ] ℝ := innerSL ℝ v
  have hlaw : (stdGaussian E).map L = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm]
  have hscale : (gaussianReal 0 1).map (fun z => ‖v‖ * z) =
      gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    have he : (⟨‖v‖ ^ 2, sq_nonneg ‖v‖⟩ : NNReal) = (‖v‖ ^ 2).toNNReal := by
      ext; simp [Real.toNNReal_of_nonneg (sq_nonneg ‖v‖)]
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  change (∫ z : E, |L z| ∂(stdGaussian E)) = _
  calc
    _ = ∫ z : ℝ, |z| ∂((stdGaussian E).map L) :=
      (integral_map L.continuous.measurable.aemeasurable continuous_abs.aestronglyMeasurable).symm
    _ = ∫ z : ℝ, |z| ∂((gaussianReal 0 1).map (fun z => ‖v‖ * z)) := by rw [hlaw, hscale]
    _ = ∫ z : ℝ, |‖v‖ * z| ∂(gaussianReal 0 1) :=
      integral_map (Measurable.aemeasurable (by fun_prop)) continuous_abs.aestronglyMeasurable
    _ = _ := by simp_rw [abs_mul, abs_of_nonneg (norm_nonneg v), integral_const_mul, gaussAbs]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cell integrals of the Gaussian give a contraction on bounded scalar
    functions of the sign pattern, with the indicated first correlations. -/
theorem gaussian_sign_kernel (x : ι → E) :
    ∃ k : (ι → Bool) → E,
      (∀ (f : (ι → Bool) → ℝ) (C : ℝ), (∀ s, |f s| ≤ C) → ‖∑ s, f s • k s‖ ≤ C) ∧
      (∀ i, ⟪x i, ∑ s : ι → Bool, sgn (s i) • k s⟫ = ‖x i‖) := by
  classical
  let μ := stdGaussian E
  let polar (z : E) (i : ι) : Bool := decide (0 ≤ ⟪x i, z⟫)
  let cell (s : ι → Bool) : Set E := {z | polar z = s}
  have hcell (s : ι → Bool) : MeasurableSet (cell s) := by
    have he : cell s = ⋂ i, {z : E | polar z i = s i} := by
      ext z; simp only [cell, Set.mem_ofPred_eq, Set.mem_iInter]; exact funext_iff
    rw [he]
    apply MeasurableSet.iInter
    intro i
    cases hi : s i with
    | false =>
      have hh : {z : E | polar z i = false} = {z : E | ⟪x i, z⟫ < 0} := by
        ext z; simp [polar, not_le]
      rw [hh]; exact measurableSet_lt (by fun_prop) measurable_const
    | true =>
      have hh : {z : E | polar z i = true} = {z : E | 0 ≤ ⟪x i, z⟫} := by
        ext z; simp [polar]
      rw [hh]; exact measurableSet_le measurable_const (by fun_prop)
  have hId : Integrable (fun z : E => z) μ := IsGaussian.integrable_id
  have hcellInt (s : ι → Bool) : Integrable ((cell s).indicator (fun z : E => z)) μ :=
    hId.indicator (hcell s)
  let k (s : ι → Bool) : E := gaussAbs⁻¹ • ∫ z, (cell s).indicator (fun z => z) z ∂μ
  have hsum (f : (ι → Bool) → ℝ) (z : E) :
      (∑ s, f s • (cell s).indicator (fun z => z) z) = f (polar z) • z := by
    rw [Finset.sum_eq_single (polar z)]
    · rw [Set.indicator_of_mem (show z ∈ cell (polar z) from rfl)]
    · intro s _ hs
      rw [Set.indicator_of_notMem (show z ∉ cell s from fun h => hs h.symm), smul_zero]
    · simp
  have hInt (f : (ι → Bool) → ℝ) : Integrable (fun z => f (polar z) • z) μ := by
    simp_rw [← hsum f]
    exact integrable_finsetSum _ (fun s _ => (hcellInt s).smul (f s))
  have hk (f : (ι → Bool) → ℝ) :
      (∑ s, f s • k s) = gaussAbs⁻¹ • ∫ z, f (polar z) • z ∂μ := by
    simp_rw [← hsum f, k, smul_comm (f _) gaussAbs⁻¹, ← Finset.smul_sum]
    rw [integral_finsetSum]
    · simp_rw [integral_smul]
    · exact fun s _ => (hcellInt s).smul (f s)
  have hinner (f : (ι → Bool) → ℝ) (v : E) :
      ⟪v, ∑ s, f s • k s⟫ = gaussAbs⁻¹ * ∫ z, f (polar z) * ⟪v, z⟫ ∂μ := by
    rw [hk, real_inner_smul_right]
    congr 1
    exact ((innerSL ℝ v).integral_comp_comm (hInt f)).symm.trans (by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => real_inner_smul_right _ _ _))
  refine ⟨k, ?_, ?_⟩
  · intro f C hC
    let v := ∑ s, f s • k s
    change ‖v‖ ≤ C
    have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => true))
    have hi₁ : Integrable (fun z => f (polar z) * ⟪v, z⟫) μ := by
      simpa only [innerSL_apply_apply, real_inner_smul_right] using (innerSL ℝ v).integrable_comp (hInt f)
    have hi₂ : Integrable (fun z => C * |⟪v, z⟫|) μ :=
      ((innerSL ℝ v).integrable_comp hId).abs.const_mul C
    have hle : (∫ z, f (polar z) * ⟪v, z⟫ ∂μ) ≤ ∫ z, C * |⟪v, z⟫| ∂μ :=
      integral_mono hi₁ hi₂ (fun z => (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)))
    have hv : ‖v‖ ^ 2 ≤ C * ‖v‖ := calc
      _ = ⟪v, v⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = gaussAbs⁻¹ * ∫ z, f (polar z) * ⟪v, z⟫ ∂μ := hinner f v
      _ ≤ gaussAbs⁻¹ * ∫ z, C * |⟪v, z⟫| ∂μ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr gaussAbs_pos.le)
      _ = _ := by
        rw [integral_const_mul, show (∫ z, |⟪v, z⟫| ∂μ) = ‖v‖ * gaussAbs from stdGaussian_abs_inner v]
        field_simp [gaussAbs_pos.ne']
    rcases eq_or_lt_of_le (norm_nonneg v) with hz | hz
    · simpa [← hz] using hC₀
    · apply le_of_mul_le_mul_right _ hz
      simpa only [pow_two] using hv
  · intro i
    rw [hinner (fun s => sgn (s i))]
    have h (z : E) : sgn (polar z i) * ⟪x i, z⟫ = |⟪x i, z⟫| := by
      by_cases hz : 0 ≤ ⟪x i, z⟫
      · simp [sgn, polar, hz, abs_of_nonneg hz]
      · simp [sgn, polar, hz, abs_of_neg (lt_of_not_ge hz)]
    simp_rw [h]
    rw [show (∫ z, |⟪x i, z⟫| ∂μ) = ‖x i‖ * gaussAbs from stdGaussian_abs_inner (x i)]
    field_simp [gaussAbs_pos.ne']

end MomentLift212246

namespace MomentLift212246

abbrev Cube (ι : Type*) := ι → Bool

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def walsh (e a : Cube ι) : ℝ := ∏ i, if a i then 1 else sgn (e i)

def twist (e s : Cube ι) : Cube ι := fun i => !(e i ^^ s i)

def singleMask (i : ι) : Cube ι := fun j => decide (j ≠ i)

noncomputable def cubeCard (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ := Fintype.card (Cube ι)

theorem cubeCard_pos : 0 < cubeCard ι := by
  unfold cubeCard
  exact_mod_cast Fintype.card_pos (α := Cube ι)

omit [DecidableEq ι] in
theorem abs_walsh (e a : Cube ι) : |walsh e a| = 1 := by
  rw [walsh, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases he : e i <;> cases ha : a i <;> norm_num [he, ha, sgn]

omit [DecidableEq ι] in
theorem walsh_symm (e a : Cube ι) : walsh e a = walsh a e := by
  apply Finset.prod_congr rfl
  intro i _
  cases he : e i <;> cases ha : a i <;> simp_all [sgn]

omit [DecidableEq ι] in
theorem walsh_twist (e s a : Cube ι) : walsh (twist e s) a = walsh e a * walsh s a := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases he : e i <;> cases hs : s i <;> cases ha : a i <;> norm_num [he, hs, ha, sgn, twist]

theorem walsh_single (e : Cube ι) (i : ι) : walsh e (singleMask i) = sgn (e i) := by
  unfold walsh
  rw [Finset.prod_eq_single i]
  · simp [singleMask]
  · intro j _ hj; simp [singleMask, hj]
  · simp

/-- Unnormalized orthogonality of the Walsh characters on the finite cube. -/
theorem walsh_orthogonal (a b : Cube ι) :
    (∑ e : Cube ι, walsh e a * walsh e b) = if a = b then cubeCard ι else 0 := by
  classical
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i z =>
    (if a i then 1 else sgn z) * (if b i then 1 else sgn z))]
  have h (i : ι) : (∑ z : Bool, (if a i then 1 else sgn z) * (if b i then 1 else sgn z)) =
        if a i = b i then (2 : ℝ) else 0 := by
    cases ha : a i <;> cases hb : b i <;> norm_num [ha, hb, sgn, Fintype.sum_bool]
  simp_rw [h]
  by_cases hab : a = b
  · subst b; simp [cubeCard, Cube]
  · rw [if_neg hab]
    have hex : ∃ i, a i ≠ b i := by by_contra! hn; exact hab (funext hn)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

noncomputable def coeff (f : Cube ι → ℝ) (a : Cube ι) : ℝ :=
  (cubeCard ι)⁻¹ * ∑ e, walsh e a * f e

theorem walsh_inv (f : Cube ι → ℝ) (e : Cube ι) :
    (∑ a, walsh e a * coeff f a) = f e := by
  classical
  have h (q : Cube ι) : (∑ a, walsh e a * walsh q a) = if e = q then cubeCard ι else 0 := by
    simpa only [walsh_symm e, walsh_symm q] using walsh_orthogonal e q
  calc
    _ = (cubeCard ι)⁻¹ * ∑ a, ∑ q, (walsh e a * walsh q a) * f q := by
      simp only [coeff, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro q _; ring
    _ = (cubeCard ι)⁻¹ * ∑ q, (∑ a, walsh e a * walsh q a) * f q := by
      rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = _ := by
      simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← mul_assoc, inv_mul_cancel₀ (cubeCard_pos (ι := ι)).ne', one_mul]

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parseval for vector-valued functions expanded in the Walsh characters. -/
private theorem ortho_norm_sq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (χ : B → A → ℝ) (d : ℝ) (hχ : ∀ a b, (∑ e, χ e a * χ e b) = if a = b then d else 0)
    (v : A → E) : (∑ e, ‖∑ a, χ e a • v a‖ ^ 2) = d * ∑ a, ‖v a‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)), ← mul_assoc,
    ← Finset.sum_mul, hχ, ite_mul, zero_mul]
  simp [Finset.mul_sum]

theorem walsh_sum_norm_sq (v : Cube ι → E) :
    (∑ e : Cube ι, ‖∑ a, walsh e a • v a‖ ^ 2) = cubeCard ι * ∑ a, ‖v a‖ ^ 2 :=
  ortho_norm_sq walsh (cubeCard ι) walsh_orthogonal v

theorem signed_sum_norm_sq (x : ι → E) :
    (∑ e : Cube ι, ‖∑ i, sgn (e i) • x i‖ ^ 2) = cubeCard ι * ∑ i, ‖x i‖ ^ 2 := by
  classical
  have horth (i j : ι) : (∑ e : Cube ι, sgn (e i) * sgn (e j)) = if i = j then cubeCard ι else 0 := by
    have hinj : Function.Injective (singleMask : ι → Cube ι) := by
      intro a b h
      by_contra hn
      have ha := congrFun h a
      simp [singleMask, hn] at ha
    simpa [walsh_single, hinj.eq_iff] using walsh_orthogonal (singleMask i) (singleMask j)
  exact ortho_norm_sq (A := ι) (B := Cube ι) (E := E) (fun e i => sgn (e i)) (cubeCard ι) horth x

noncomputable def lift (k : Cube ι → E) (f : Cube ι → ℝ) (e : Cube ι) : E :=
  ∑ s, f (twist e s) • k s

noncomputable def multVec (k : Cube ι → E) (a : Cube ι) : E := ∑ s, walsh s a • k s

theorem lift_walsh (k : Cube ι → E) (f : Cube ι → ℝ) (e : Cube ι) :
    lift k f e = ∑ a, walsh e a • (coeff f a • multVec k a) := by
  unfold lift multVec
  calc
    _ = ∑ s, (∑ a, walsh (twist e s) a * coeff f a) • k s := by simp only [walsh_inv]
    _ = _ := by
      simp only [Finset.sum_smul, walsh_twist, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro s _
      simp only [smul_smul]
      congr 1
      ring

theorem lift_sq_le (k : Cube ι → E) (f : Cube ι → ℝ) (h : ∀ a, ‖multVec k a‖ ≤ 1) :
    (∑ e, ‖lift k f e‖ ^ 2) ≤ ∑ e, (f e) ^ 2 := by
  simp_rw [lift_walsh]
  rw [walsh_sum_norm_sq]
  have hf : (∑ e : Cube ι, (f e) ^ 2) = cubeCard ι * ∑ a, (coeff f a) ^ 2 := by
    have h := walsh_sum_norm_sq (E := ℝ) (coeff f)
    simpa only [smul_eq_mul, walsh_inv, Real.norm_eq_abs, sq_abs] using h
  rw [hf]
  apply mul_le_mul_of_nonneg_left _ (cubeCard_pos (ι := ι)).le
  apply Finset.sum_le_sum
  intro a _
  rw [norm_smul, Real.norm_eq_abs]
  have hb : |coeff f a| * ‖multVec k a‖ ≤ |coeff f a| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h a) (abs_nonneg (coeff f a))
  simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hb 2

private theorem walsh_corr (v : Cube ι → E) (x : E) (i : ι) :
    (∑ e : Cube ι, sgn (e i) * ⟪x, ∑ a, walsh e a • v a⟫) =
      cubeCard ι * ⟪x, v (singleMask i)⟫ := by
  classical
  simp_rw [inner_sum, real_inner_smul_right, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← walsh_single (i := i), ← Finset.sum_mul, walsh_orthogonal, ite_mul, zero_mul]
  simp

theorem lift_pairing (k : Cube ι → E) (x : ι → E) (f : Cube ι → ℝ)
    (h : ∀ i, ⟪x i, multVec k (singleMask i)⟫ = ‖x i‖) :
    (∑ e : Cube ι, ⟪∑ i, sgn (e i) • x i, lift k f e⟫) =
      ∑ e : Cube ι, (∑ i, sgn (e i) * ‖x i‖) * f e := by
  simp_rw [lift_walsh, sum_inner, real_inner_smul_left, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Cube ι)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [walsh_corr, real_inner_smul_right, h, coeff]
  simp_rw [walsh_single, mul_right_comm (sgn (_) : ℝ) ‖x i‖, ← Finset.sum_mul]
  rw [← mul_assoc (cubeCard ι), mul_inv_cancel_left₀ (cubeCard_pos (ι := ι)).ne']

end Inner

end MomentLift212246

namespace MomentLift212246

noncomputable def hinge (c r : ℝ) : ℝ := max 0 (r - c) ^ (2 : ℕ)

noncomputable def clip (c t : ℝ) : ℝ := max (-c) (min c t)

theorem abs_clip_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : |clip c t| ≤ c := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem scalar_clip_identity {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    2 * t * clip c t - (clip c t)^2 = t^2 - hinge c |t| := by
  unfold clip hinge
  rcases le_or_gt t (-c) with ht | ht
  · rw [min_eq_right (by linarith : t ≤ c), max_eq_left ht,
      abs_of_nonpos (by linarith : t ≤ 0), max_eq_right (by linarith : 0 ≤ -t - c)]
    ring
  rcases le_or_gt t c with ht' | ht'
  · rw [min_eq_right ht', max_eq_right ht.le, max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨ht.le, ht'⟩))]
    ring
  · rw [min_eq_left ht'.le, max_eq_right (by linarith : -c ≤ c),
      abs_of_nonneg (by linarith : 0 ≤ t), max_eq_right (sub_nonneg.mpr ht'.le)]
    ring

theorem vector_clip_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) {c : ℝ} (hv : ‖v‖ ≤ c) :
    2 * inner ℝ x v - ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 - hinge c ‖x‖ := by
  have hb : max 0 (‖x‖ - c) ≤ ‖x - v‖ := by
    refine max_le (norm_nonneg _) ?_
    have ht : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by simpa only [sub_add_cancel] using norm_add_le (x - v) v
    linarith only [ht, hv]
  have hsq := pow_le_pow_left₀ (le_max_left (0 : ℝ) (‖x‖ - c)) hb 2
  rw [norm_sub_sq_real] at hsq
  unfold hinge
  linarith only [hsq]

theorem hinge_weight_integrable {p : ℝ} (hp : 2 < p) (a b r : ℝ) :
    IntervalIntegrable (fun c => hinge c r * c ^ (p - 3)) volume a b := by
  apply (intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
    (r := p - 3) (by linarith)).continuousOn_mul
  unfold hinge
  fun_prop

private theorem integral_rpow_from_zero (a s : ℝ) (hs : -1 < s) :
    (∫ c in 0..a, c ^ s) = a ^ (s + 1) / (s + 1) := by
  rw [integral_rpow (Or.inl hs), Real.zero_rpow (by linarith : s + 1 ≠ 0), sub_zero]

/-- An explicit integral of squared hinges gives each power strictly above two. -/
theorem integral_hinge_eq {p r B : ℝ} (hp : 2 < p) (hr : 0 ≤ r) (hB : r ≤ B) :
    (∫ c in 0..B, hinge c r * c ^ (p - 3)) = (2 / (p * (p - 1) * (p - 2))) * r ^ p := by
  have htail : (∫ c in r..B, hinge c r * c ^ (p - 3)) = 0 := by
    calc
      _ = ∫ _ : ℝ in r..B, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hB]
        intro c hc
        simp only [hinge, max_eq_left (sub_nonpos.mpr hc.1), zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hinge_weight_integrable hp 0 r r)
    (hinge_weight_integrable hp r B r), htail, add_zero]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hp₁ : -1 < p - 1 := by linarith
  have hp₂ : -1 < p - 2 := by linarith
  have hp₃ : -1 < p - 3 := by linarith
  have hi₁ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) hp₁
  have hi₂ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) hp₂
  have hi₃ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) hp₃
  calc
    _ = ∫ c in 0..r, (r ^ 2 * c ^ (p - 3) - (2 * r) * c ^ (p - 2)) + c ^ (p - 1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hr
      intro c hc
      have h₁ : c ^ (p - 2) = c ^ (p - 3) * c := by
        rw [← Real.rpow_add_one hc.1.ne']; congr 1; ring
      have h₂ : c ^ (p - 1) = (c ^ (p - 3) * c) * c := by
        rw [← Real.rpow_add_one hc.1.ne', ← Real.rpow_add_one hc.1.ne']; congr 1; ring
      simp only [hinge, max_eq_right (sub_nonneg.mpr hc.2.le), h₁, h₂]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi₃.const_mul _).sub (hi₂.const_mul _)) hi₁,
        intervalIntegral.integral_sub (hi₃.const_mul _) (hi₂.const_mul _)]
      simp only [intervalIntegral.integral_const_mul, integral_rpow_from_zero r _ hp₁,
        integral_rpow_from_zero r _ hp₂, integral_rpow_from_zero r _ hp₃]
      rw [show p - 3 + 1 = p - 2 by ring, show p - 2 + 1 = p - 1 by ring,
        show p - 1 + 1 = p by ring]
      have hh₁ : r ^ p = r ^ (p - 1) * r := by
        rw [← Real.rpow_add_one hrpos.ne', show p - 1 + 1 = p by ring]
      have hh₂ : r ^ (p - 1) = r ^ (p - 2) * r := by
        rw [← Real.rpow_add_one hrpos.ne', show p - 2 + 1 = p - 1 by ring]
      rw [hh₁, hh₂]
      field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]
      ring

/-- The weighted hinge comparison implies the power comparison on a finite set. -/
theorem sum_rpow_of_hinges {I : Type*} [Fintype I] (a b : I → ℝ) {p B : ℝ} (hp : 2 < p)
    (hB₀ : 0 ≤ B) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i)
    (haB : ∀ i, a i ≤ B) (hbB : ∀ i, b i ≤ B)
    (h : ∀ c ≥ 0, (∑ i, hinge c (a i)) ≤ ∑ i, hinge c (b i)) :
    (∑ i, a i ^ p) ≤ ∑ i, b i ^ p := by
  have hI (g : I → ℝ) (i : I) : IntervalIntegrable (fun c => hinge c (g i) * c ^ (p - 3)) volume 0 B :=
    hinge_weight_integrable hp 0 B (g i)
  have hsum (g : I → ℝ) : IntervalIntegrable
      (fun c => ∑ i, hinge c (g i) * c ^ (p - 3)) volume 0 B :=
    by
      have he : (∑ i, (fun c => hinge c (g i) * c ^ (p - 3))) =
          (fun c => ∑ i, hinge c (g i) * c ^ (p - 3)) := by
        funext c
        simp only [Finset.sum_apply]
      rw [← he]
      exact IntervalIntegrable.sum Finset.univ (fun i _ => hI g i)
  have hmono := intervalIntegral.integral_mono_on hB₀ (hsum a) (hsum b) (fun c hc => by
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h c hc.1) (Real.rpow_nonneg hc.1 _))
  rw [intervalIntegral.integral_finsetSum (fun i _ => hI a i),
    intervalIntegral.integral_finsetSum (fun i _ => hI b i)] at hmono
  simp only [integral_hinge_eq hp (ha₀ _) (haB _), integral_hinge_eq hp (hb₀ _) (hbB _),
    ← Finset.mul_sum] at hmono
  exact le_of_mul_le_mul_left hmono
    (div_pos (by norm_num) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)))

end MomentLift212246

namespace MomentLift212246

section Comparison

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian lift of the clipped scalar test proves the squared hinge comparison. -/
theorem sum_hinge_le (x : ι → E) (c : ℝ) (hc : 0 ≤ c) :
    (∑ e : Cube ι, hinge c ‖∑ i, sgn (e i) • x i‖) ≤
      ∑ e : Cube ι, hinge c |∑ i, sgn (e i) * ‖x i‖| := by
  obtain ⟨k, hk, hcorr⟩ := gaussian_sign_kernel x
  let S (e : Cube ι) : E := ∑ i, sgn (e i) • x i
  let T (e : Cube ι) : ℝ := ∑ i, sgn (e i) * ‖x i‖
  let f (e : Cube ι) : ℝ := clip c (T e)
  let g (e : Cube ι) : E := lift k f e
  have hgb (e : Cube ι) : ‖g e‖ ≤ c :=
    hk (fun s => f (twist e s)) c (fun _ => abs_clip_le hc _)
  have hm (a : Cube ι) : ‖multVec k a‖ ≤ 1 := hk (fun s => walsh s a) 1 (fun s => (abs_walsh s a).le)
  have hlsq : (∑ e, ‖g e‖ ^ 2) ≤ ∑ e, (f e) ^ 2 := lift_sq_le k f hm
  have hpair : (∑ e, inner ℝ (S e) (g e)) = ∑ e, T e * f e := by
    apply lift_pairing k x f
    intro i
    simpa only [multVec, walsh_single] using hcorr i
  have hsq : (∑ e, ‖S e‖ ^ 2) = ∑ e, (T e) ^ 2 := by
    dsimp only [S, T]
    rw [signed_sum_norm_sq]
    symm
    simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs, abs_of_nonneg (norm_nonneg _)] using
      signed_sum_norm_sq (fun i => ‖x i‖)
  have hS : (∑ e, (2 * inner ℝ (S e) (g e) - ‖g e‖ ^ 2)) ≤
      ∑ e, (‖S e‖ ^ 2 - hinge c ‖S e‖) :=
    Finset.sum_le_sum (fun e _ => vector_clip_bound (S e) (g e) (hgb e))
  have hT : (∑ e, (2 * (T e * f e) - (f e) ^ 2)) = ∑ e, ((T e) ^ 2 - hinge c |T e|) := by
    apply Finset.sum_congr rfl
    intro e _
    simpa only [mul_assoc] using scalar_clip_identity hc (T e)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hpair, hsq] at hS hT
  change (∑ e, hinge c ‖S e‖) ≤ ∑ e, hinge c |T e|
  linarith only [hS, hT, hlsq]

theorem sum_moment_le (x : ι → E) {p : ℝ} (hp : 2 < p) :
    (∑ e : Cube ι, ‖∑ i, sgn (e i) • x i‖ ^ p) ≤
      ∑ e : Cube ι, |∑ i, sgn (e i) * ‖x i‖| ^ p := by
  let S (e : Cube ι) : ℝ := ‖∑ i, sgn (e i) • x i‖
  let T (e : Cube ι) : ℝ := |∑ i, sgn (e i) * ‖x i‖|
  let B : ℝ := ∑ e, (S e + T e)
  have hS (e : Cube ι) : 0 ≤ S e := norm_nonneg _
  have hT (e : Cube ι) : 0 ≤ T e := abs_nonneg _
  have ht (e : Cube ι) : S e + T e ≤ B :=
    Finset.single_le_sum (fun e _ => add_nonneg (hS e) (hT e)) (Finset.mem_univ e)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun e _ => add_nonneg (hS e) (hT e))
  exact sum_rpow_of_hinges S T hp hB hS hT
    (fun e => (le_add_of_nonneg_right (hT e)).trans (ht e))
    (fun e => (le_add_of_nonneg_left (hS e)).trans (ht e)) (sum_hinge_le x)

end Comparison

end MomentLift212246

theorem OMA.solution : type_of% @OMA.S_mo_212246.main := by
  intro p n m x hp _
  exact MomentLift212246.sum_moment_le x hp
