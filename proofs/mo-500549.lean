import OMAStatements.S_mo_500549

noncomputable section

namespace OMA.P_mo_500549

open OMA.S_mo_500549
open scoped ENNReal BigOperators Topology ComplexConjugate InnerProductSpace
open Topology

private lemma two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private lemma summable_abs_geom {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n : ℤ => r ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro (summable_geometric_of_lt_one hr hr')
    (summable_geometric_of_lt_one hr hr')

private def ev (n : ℤ) : H →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n

private lemma ev_apply (n : ℤ) (x : H) : ev n x = x n := rfl

private lemma ev_norm (n : ℤ) : ‖ev n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [ev_apply, one_mul] using lp.norm_apply_le_norm (by norm_num) x n

private def diagonal (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => d n * x n, (lp.memℓp ((C : ℂ) • x)).mono'
        (fun n => by
          change ‖d n * x n‖ ≤ ‖(C : ℂ) • x n‖
          rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _))⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext n
        change d n * (c * x n) = c * (d n * x n)
        ring }
    C
    (fun x => by
      calc
        _ ≤ ‖(C : ℂ) • x‖ := lp.norm_mono (by norm_num) (fun n => by
          change ‖d n * x n‖ ≤ ‖(C : ℂ) • x n‖
          rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _))
        _ = C * ‖x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC])

private lemma diagonal_apply (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℤ) :
    diagonal d C hC hd x n = d n * x n := rfl

private def translateEquiv (k : ℤ) : ℤ ≃ ℤ where
  toFun n := n + k
  invFun n := n - k
  left_inv n := add_sub_cancel_right n k
  right_inv n := sub_add_cancel n k

private lemma translateEquiv_apply (k n : ℤ) : translateEquiv k n = n + k := rfl

private def translateLinear (k : ℤ) : H →ₗ[ℂ] H where
  toFun x := ⟨fun n => x (n + k), by
    change Memℓp (fun n => x (n + k)) 2
    rw [memℓp_gen_iff two_pos]
    exact (translateEquiv k).summable_iff.mpr ((lp.memℓp x).summable two_pos)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma translateLinear_apply (k : ℤ) (x : H) (n : ℤ) :
    translateLinear k x n = x (n + k) := rfl

private lemma translateLinear_norm (k : ℤ) (x : H) : ‖translateLinear k x‖ = ‖x‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) two_pos.ne').mp
  rw [lp.norm_rpow_eq_tsum two_pos, lp.norm_rpow_eq_tsum two_pos]
  exact (translateEquiv k).tsum_eq (fun n => ‖x n‖ ^ (2 : ℝ≥0∞).toReal)

private def shift (k : ℤ) : H →L[ℂ] H :=
  (translateLinear k).mkContinuous 1 fun x => by rw [translateLinear_norm, one_mul]

private lemma shift_apply (k : ℤ) (x : H) (n : ℤ) : shift k x n = x (n + k) := rfl

private lemma shift_norm (k : ℤ) : ‖shift k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖translateLinear k x‖ ≤ 1 * ‖x‖
  rw [translateLinear_norm, one_mul]

private def baseWeight (n : ℤ) : ℝ := 4 ^ n.natAbs

private def weight (m : ℕ) (n : ℤ) : ℂ := (baseWeight n : ℂ) ^ m

private lemma baseWeight_pos (n : ℤ) : 0 < baseWeight n := by
  unfold baseWeight
  positivity

private lemma weight_ne (m : ℕ) (n : ℤ) : weight m n ≠ 0 := by
  simp [weight, (baseWeight_pos n).ne']

private lemma weight_succ (m : ℕ) (n : ℤ) :
    weight (m + 1) n = weight m n * (baseWeight n : ℂ) := pow_succ _ _

private lemma weight_ratio_bound (m : ℕ) (k n : ℤ) :
    ‖weight m n / weight m (n + k)‖ ≤ baseWeight k ^ m := by
  simp only [weight, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (baseWeight_pos _)]
  apply (div_le_iff₀ (pow_pos (baseWeight_pos _) _)).mpr
  rw [← mul_pow]
  apply pow_le_pow_left₀ (baseWeight_pos n).le
  unfold baseWeight
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
  calc
    n.natAbs = ((n + k) + -k).natAbs := by congr 1; omega
    _ ≤ (n + k).natAbs + (-k).natAbs := Int.natAbs_add_le _ _
    _ = k.natAbs + (n + k).natAbs := by simp [add_comm]

private def weightedShift (m : ℕ) (k : ℤ) : H →L[ℂ] H :=
  (diagonal (fun n => weight m n / weight m (n + k)) (baseWeight k ^ m)
    (pow_nonneg (baseWeight_pos k).le _) (weight_ratio_bound m k)).comp (shift k)

private lemma weightedShift_apply (m : ℕ) (k : ℤ) (x : H) (n : ℤ) :
    weightedShift m k x n = (weight m n / weight m (n + k)) * x (n + k) := rfl

/-- A test sequence belongs to every weighted Hilbert space with weights
`4 ^ (m * n.natAbs)`. Store all its weighted copies in a closed subspace. -/
private def testSubspace : Submodule ℂ (ℕ → H) where
  carrier := {x | ∀ m n, x m n = weight m n * x 0 n}
  add_mem' := by
    intro x y hx hy m n
    change x m n + y m n = weight m n * (x 0 n + y 0 n)
    rw [hx m n, hy m n, mul_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx m n
    change c * x m n = weight m n * (c * x 0 n)
    rw [hx m n]
    ring

private abbrev Test := ↥testSubspace

private lemma test_eq (x : Test) (m : ℕ) (n : ℤ) :
    x.val m n = weight m n * x.val 0 n := x.property m n

private def projection (m : ℕ) : Test →L[ℂ] H :=
  (ContinuousLinearMap.proj m).comp testSubspace.subtypeL

private lemma projection_apply (m : ℕ) (x : Test) : projection m x = x.val m := rfl

private lemma projection_inj : Function.Injective (projection 0) := by
  intro x y h
  apply Subtype.ext
  funext m
  apply Subtype.ext
  funext n
  have hn : x.val 0 n = y.val 0 n := congrArg (fun a : H => a n) h
  rw [test_eq x, test_eq y, hn]

private def testSingle (n : ℤ) (z : ℂ) : Test :=
  ⟨fun m => lp.single 2 n (weight m n * z), by
    intro m k
    by_cases h : k = n
    · subst k
      simp [weight]
    · simp [h]⟩

private lemma projection_testSingle (n : ℤ) (z : ℂ) :
    projection 0 (testSingle n z) = lp.single 2 n z := by
  change (lp.single 2 n (weight 0 n * z) : H) = _
  simp [weight]

private lemma projection_dense : DenseRange (projection 0) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
  exact Filter.Eventually.of_forall fun s => by
    refine ⟨∑ n ∈ s, testSingle n (x n), ?_⟩
    simp only [map_sum, projection_testSingle]

private lemma test_closed : IsClosed (testSubspace : Set (ℕ → H)) := by
  change IsClosed {x : ℕ → H | ∀ m n, x m n = weight m n * x 0 n}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro m
  apply isClosed_iInter
  intro n
  have h (k : ℕ) : Continuous (fun x : ℕ → H => x k n) :=
    (ev n).continuous.comp (continuous_apply k)
  exact isClosed_eq (h m) (continuous_const.mul (h 0))

private def transition : H →L[ℂ] H :=
  diagonal (fun n => (baseWeight n : ℂ)⁻¹) 1 zero_le_one (fun n => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (baseWeight_pos n)]
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num))

private lemma transition_apply (x : H) (n : ℤ) :
    transition x n = (baseWeight n : ℂ)⁻¹ * x n := rfl

/-- Each inclusion is diagonal with summable entries, giving its rank-one expansion. -/
private lemma transition_nuclear : Nuclear transition := by
  refine ⟨ev, fun n => lp.single 2 n ((baseWeight n : ℂ)⁻¹), ?_, ?_⟩
  · apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (f := fun n : ℤ => (1 / 4 : ℝ) ^ n.natAbs)
    · intro n
      rw [lp.norm_single (by norm_num), norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (baseWeight_pos _)]
      calc
        _ ≤ 1 * (baseWeight n)⁻¹ := mul_le_mul_of_nonneg_right (ev_norm _) (inv_nonneg.mpr (baseWeight_pos n).le)
        _ = _ := by simp only [baseWeight, div_eq_mul_inv, one_mul, inv_pow]
    · exact summable_abs_geom (by norm_num) (by norm_num)
  · intro x
    convert lp.hasSum_single (by norm_num) (transition x) using 1
    funext n
    rw [transition_apply, ← lp.single_smul]
    congr 1
    simp [ev_apply, mul_comm]

private lemma test_nuclear : HasNuclearPresentation Test := by
  refine ⟨projection, ?_, ?_, ?_⟩
  · exact IsEmbedding.subtypeVal
  · change IsClosed (Set.range (Subtype.val : Test → (ℕ → H)))
    rw [Subtype.range_coe_subtype]
    exact test_closed
  · intro m
    refine ⟨transition, transition_nuclear, ?_⟩
    ext x n
    change x.val m n = transition (x.val (m + 1)) n
    rw [transition_apply, test_eq x m, test_eq x (m + 1), weight_succ]
    field_simp [(baseWeight_pos n).ne']

private def testShift (k : ℤ) : Test →L[ℂ] Test :=
  (ContinuousLinearMap.pi (fun m => (weightedShift m k).comp (projection m))).codRestrict
    testSubspace (fun x m n => by
      change weightedShift m k (x.val m) n = weight m n * weightedShift 0 k (x.val 0) n
      rw [weightedShift_apply, weightedShift_apply, test_eq x m]
      simp only [weight, pow_zero, div_one, one_mul]
      field_simp [(baseWeight_pos (n + k)).ne'])

private lemma testShift_apply (k : ℤ) (x : Test) (m : ℕ) (n : ℤ) :
    (testShift k x).val m n = (weight m n / weight m (n + k)) * x.val m (n + k) := rfl

/-- The two shifts are adjoints. Their sum has norm at most two. -/
private def operator : H →L[ℂ] H := shift 1 + shift (-1)

private def testOperator : Test →L[ℂ] Test := testShift 1 + testShift (-1)

private lemma operator_intertwines (x : Test) :
    projection 0 (testOperator x) = operator (projection 0 x) := by
  apply Subtype.ext
  funext n
  change (testShift 1 x).val 0 n + (testShift (-1) x).val 0 n =
    shift 1 (x.val 0) n + shift (-1) (x.val 0) n
  simp [testShift_apply, shift_apply, weight]

private lemma shift_inner (k : ℤ) (x y : H) :
    inner ℂ (shift k x) y = inner ℂ x (shift (-k) y) := by
  simp only [lp.inner_eq_tsum, shift_apply]
  rw [← (translateEquiv k).tsum_eq (fun n : ℤ => inner ℂ (x n) (y (n + -k)))]
  simp [translateEquiv_apply]

private lemma operator_selfAdjoint : IsSelfAdjoint operator := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (shift 1 x + shift (-1) x) y =
    inner ℂ x (shift 1 y + shift (-1) y)
  simp only [inner_add_left, inner_add_right, shift_inner, neg_neg]
  abel

private def alpha : ℝ := 5 / 2

private lemma alpha_outside : alpha ∉ spectrum ℝ operator := by
  intro ha
  have hop : ‖operator‖ ≤ 2 := by
    calc
      ‖operator‖ ≤ ‖shift 1‖ + ‖shift (-1)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [shift_norm 1, shift_norm (-1)]
  have h := (spectrum.norm_le_norm_of_mem ha).trans hop
  norm_num [alpha, Real.norm_eq_abs] at h

private def coefficient (n : ℤ) : ℝ := (2 : ℝ) ^ n / baseWeight n

private lemma coefficient_nonneg (n : ℤ) : 0 ≤ coefficient n := by
  exact div_nonneg (zpow_nonneg (by norm_num) _) (baseWeight_pos n).le

private lemma coefficient_le (n : ℤ) : coefficient n ≤ (1 / 2 : ℝ) ^ n.natAbs := by
  unfold coefficient baseWeight
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← mul_pow]
  norm_num
  have h : n ≤ (n.natAbs : ℤ) := Int.le_natAbs
  simpa only [zpow_natCast] using zpow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) h

private def coefficientVector : H :=
  ⟨fun n => (coefficient n : ℂ), by
    apply (memℓp_gen_iff two_pos).mpr
    norm_num
    apply Summable.of_nonneg_of_le (fun n => sq_nonneg _)
      (f := fun n : ℤ => (1 / 4 : ℝ) ^ n.natAbs)
    · intro n
      calc
        coefficient n ^ 2 ≤ ((1 / 2 : ℝ) ^ n.natAbs) ^ 2 :=
          pow_le_pow_left₀ (coefficient_nonneg n) (coefficient_le n) _
        _ = _ := by rw [pow_right_comm]; norm_num
    · exact summable_abs_geom (by norm_num) (by norm_num)⟩

/-- Evaluation of the Laurent series at two. The first weighted copy makes
this functional continuous. -/
private def functional : Test →L[ℂ] ℂ := (innerSL ℂ coefficientVector).comp (projection 1)

private lemma functional_formula (x : Test) :
    functional x = ∑' n : ℤ, ((2 : ℂ) ^ n) * x.val 0 n := by
  change inner ℂ coefficientVector (x.val 1) = _
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [RCLike.inner_apply']
  change conj ((coefficient n : ℝ) : ℂ) * x.val 1 n = _
  rw [Complex.conj_ofReal, test_eq x 1]
  simp only [weight, pow_one, coefficient, Complex.ofReal_div, Complex.ofReal_zpow,
    Complex.ofReal_ofNat]
  field_simp [(baseWeight_pos n).ne']

private lemma functional_shift (k : ℤ) (x : Test) :
    functional (testShift k x) = ((2 : ℂ) ^ (-k)) * functional x := by
  rw [functional_formula, functional_formula, ← tsum_mul_left]
  rw [← (translateEquiv k).tsum_eq (f := fun n : ℤ => (2 : ℂ) ^ (-k) *
    ((2 : ℂ) ^ n * x.val 0 n))]
  apply tsum_congr
  intro n
  simp only [translateEquiv_apply, testShift_apply, weight, pow_zero, div_one, one_mul]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  congr 2
  omega

private lemma functional_eigen (x : Test) :
    functional (testOperator x) = (alpha : ℂ) * functional x := by
  change functional (testShift 1 x + testShift (-1) x) = _
  rw [map_add, functional_shift, functional_shift, ← add_mul]
  congr 1
  norm_num [alpha]

private lemma functional_unit : functional (testSingle 0 1) = 1 := by
  rw [functional_formula, tsum_eq_single 0]
  · simp [testSingle, weight]
  · intro n hn
    change (2 : ℂ) ^ n * (lp.single 2 0 (weight 0 0 * 1) : H) n = 0
    rw [lp.single_apply_ne _ _ _ hn, mul_zero]

private lemma functional_nonzero : functional ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun h (testSingle 0 1)
  rw [functional_unit] at h'
  simp at h'

end OMA.P_mo_500549

open OMA.S_mo_500549 OMA.P_mo_500549

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500549.main) := by
  intro h
  obtain ⟨f, hs, hcomp, hsmooth, -, hf⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      ((spectrum.isClosed operator).isOpen_compl.mem_nhds alpha_outside)
  have hcfc : cfc f operator = 0 := by
    rw [← cfc_zero ℝ operator]
    apply cfc_congr
    intro y hy
    by_contra hn
    exact (hs (subset_closure hn)) hy
  obtain ⟨ψ, hψ, hpair⟩ :=
    @h Test _ _ _ test_nuclear (projection 0) projection_inj projection_dense operator
      testOperator operator_selfAdjoint operator_intertwines functional functional_nonzero
      alpha alpha_outside functional_eigen f hsmooth hcomp (testSingle 0 1)
  have ψzero : ψ = 0 := projection_inj (by simpa [hcfc] using hψ)
  rw [ψzero, map_zero, hf, functional_unit] at hpair
  norm_num at hpair
