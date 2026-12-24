import OMAStatements.S_mo_418506

-- Problem: mo-418506
/- Crux (smooth hairy-ball obstruction in dimension four).
Let E be EuclideanSpace ℝ (Fin 5), S be Metric.sphere (0 : E) 1, and
I be 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), with the stereographic atlas on S.
For every v : S → E,
  ContMDiff I 𝓘(ℝ, E) 1 v →
    (∀ x : S, ‖v x‖ = 1) →
    (∀ x : S, inner ℝ (x : E) (v x) = 0) → False.
The change-of-variables proof uses a compactly supported radial extension
near the annulus with radii 1 and 2 and compares polynomial volume with
the scaling factor (1 + t ^ 2) ^ (5 / 2).
-/

open Bundle Filter Function Manifold MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Topology Pointwise Polynomial InnerProductSpace unitInterval ContinuousMap
open OMA.S_mo_418506
noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 5)
private abbrev S := sphere (0 : E) 1
private abbrev C4 := Coord 4
private abbrev SI := 𝓘(ℝ, C4)
private instance : Fact (Module.finrank ℝ E = 4 + 1) := ⟨by simp [E]⟩

private abbrev C3 := Coord 3

private lemma contradiction_poly (p : ℝ[X]) (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ t : ℝ in 𝓝 0, p.eval t = c * Real.sqrt (1 + t ^ 2) ^ 5) : False := by
  let q : ℝ[X] := Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 2) ^ 5
  have hh : ∀ᶠ t : ℝ in 𝓝 0, (p ^ 2).eval t = q.eval t := by
    filter_upwards [h] with t ht
    simp only [q, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, ht]
    rw [mul_pow, ← pow_mul, show 5 * 2 = 2 * 5 by norm_num, pow_mul,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
  obtain ⟨e, he, hh⟩ := Metric.mem_nhds_iff.mp hh
  have hpq : p ^ 2 = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact (Set.Ioo_infinite (a := -e) (b := e) (by linarith)).mono (by
      intro t ht
      apply hh
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo] using ht)
  have hdeg : q.natDegree = 10 := by
    have hd : (1 + (Polynomial.X : ℝ[X]) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt] <;> simp
    rw [show q = (1 + Polynomial.X ^ 2) ^ 5 * Polynomial.C (c ^ 2) by
      dsimp [q]; ac_rfl, Polynomial.natDegree_mul_C (by positivity),
      Polynomial.natDegree_pow, hd]
  have hpdeg := congrArg Polynomial.natDegree hpq
  rw [Polynomial.natDegree_pow, hdeg] at hpdeg
  have hp5 : p.natDegree = 5 := by omega
  have hn (t : ℝ) : ¬ p.IsRoot t := by
    intro ht
    have hzero := congrArg (Polynomial.eval t) hpq
    simp only [Polynomial.IsRoot.def] at ht
    simp only [q, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, ht, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hzero
    have hpos : 0 < c ^ 2 * (1 + t ^ 2) ^ 5 := by positivity
    linarith
  rcases le_total 0 p.leadingCoeff with hl | hl
  · have h₁ := p.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (x := 0) (fun y hy => (hn y hy).elim) hl
    have h₂ := p.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (x := 0) (fun y hy => (hn y hy).elim) hl
    norm_num [hp5, Int.negOnePow_def] at h₂
    linarith
  · have h₁ := p.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (x := 0) (fun y hy => (hn y hy).elim) hl
    have h₂ := p.negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos
      (x := 0) (fun y hy => (hn y hy).elim) hl
    norm_num [hp5, Int.negOnePow_def] at h₂
    linarith

private lemma exists_perturbation (v : S → E)
    (hv : ContMDiff SI 𝓘(ℝ, E) 1 v)
    (hvnorm : ∀ x, ‖v x‖ = 1) (hvorth : ∀ x : S, ⟪(x : E), v x⟫_ℝ = 0) :
    ∃ F : E → E, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      (∀ x, ‖F x‖ ≤ ‖x‖) ∧ (∀ x, ⟪x, F x⟫_ℝ = 0) ∧
      (∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ 3 → ‖F x‖ = ‖x‖) := by
  let A : ContDiffBump (0 : E) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let B : ContDiffBump (0 : E) := ⟨3, 4, by norm_num, by norm_num⟩
  let s (x : E) := B x * (1 - A x)
  let u (x : E) : S :=
    if hx : x = 0 then
      ⟨EuclideanSpace.single 0 1, by simp [mem_sphere_zero_iff_norm]⟩
    else
      ⟨‖x‖⁻¹ • x, by simp [mem_sphere_zero_iff_norm, norm_smul, inv_mul_cancel₀, hx]⟩
  have hu (x : E) (hx : x ≠ 0) : ((u x : S) : E) = ‖x‖⁻¹ • x := by
    simp [u, hx]
  let F (x : E) := (s x * ‖x‖) • v (u x)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [A.eventuallyEq_one] with y hy
      simp [F, s, hy]
    · have hnorm : ContDiffAt ℝ 1 (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
      have hn : ContDiffAt ℝ 1 (fun y : E => ‖y‖⁻¹ • y) x :=
        (hnorm.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
      have huc : ContMDiffAt 𝓘(ℝ, E) SI 1 u x := by
        let U : TopologicalSpace.Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
        have hxU : x ∈ U := hx
        have hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun y : U => (u y : E)) := by
          intro y
          apply (contMDiffAt_subtype_iff (U := U) (f := fun z : E => (u z : E))).mpr
          have hy : (y : E) ≠ 0 := y.property
          have hn' := (contDiffAt_norm ℝ (n := 1) hy).inv (norm_ne_zero_iff.mpr hy)
          apply ((hn'.smul contDiffAt_id).congr_of_eventuallyEq _).contMDiffAt
          filter_upwards [isOpen_compl_singleton.mem_nhds y.property] with z hz
          exact hu z hz
        letI : Fact (Module.finrank ℝ E = 4 + 1) := ⟨by simp [E]⟩
        apply (contMDiffAt_subtype_iff (U := U) (f := u) (x := ⟨x, hxU⟩)).mp
        exact hU.codRestrict_sphere (n := 4) (fun y => (u y).property) ⟨x, hxU⟩
      have hvu := ((hv (u x)).comp x huc).contDiffAt
      exact (((B.contDiff.contDiffAt.mul (contDiffAt_const.sub A.contDiff.contDiffAt)).mul hnorm).smul hvu)
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 4)
    intro x hx
    have hb : B x = 0 := B.zero_of_le_dist (le_of_not_ge hx)
    simp [F, s, hb]
  · intro x
    have hs₀ : 0 ≤ s x := mul_nonneg B.nonneg (sub_nonneg.mpr A.le_one)
    have hs₁ : s x ≤ 1 := by
      simpa using mul_le_mul B.le_one (show 1 - A x ≤ 1 by linarith [A.nonneg' x])
        (sub_nonneg.mpr A.le_one) (by norm_num : (0 : ℝ) ≤ 1)
    simp only [F, norm_smul, Real.norm_eq_abs, hvnorm, mul_one,
      abs_of_nonneg (mul_nonneg hs₀ (norm_nonneg x))]
    exact mul_le_of_le_one_left (norm_nonneg x) hs₁
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    have hh := hvorth (u x)
    rw [hu x hx, real_inner_smul_left, mul_eq_zero] at hh
    simp [F, real_inner_smul_right, hh.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))]
  · intro x hx₁ hx₃
    have ha : A x = 0 := A.zero_of_le_dist (by change 1/2 ≤ dist x 0; rw [dist_zero_right]; linarith)
    have hb : B x = 1 := B.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hx₃)
    simp [F, s, ha, hb, norm_smul, hvnorm]


private lemma integral_det_polynomial {K : Set E} (hK : IsCompact K)
    (L : E → E →L[ℝ] E) (hL : Continuous L) :
    ∃ p : ℝ[X], ∀ t : ℝ,
      p.eval t = ∫ x in K, (ContinuousLinearMap.id ℝ E + t • L x).det := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let b := e.toBasis
  let A (x : E) := LinearMap.toMatrix b b (L x).toLinearMap
  let D (s : Finset (Fin (Module.finrank ℝ E))) (x : E) :=
    Matrix.det (s.piecewise (A x) (1 : Matrix _ _ ℝ))
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    simp only [A, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
    fun_prop
  have hD (s) : Continuous (D s) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    by_cases hi : i ∈ s <;> simp only [Finset.piecewise, hi, if_true, if_false]
    · exact (continuous_apply j).comp ((continuous_apply i).comp hA)
    · exact continuous_const
  let p : ℝ[X] := ∑ s : Finset (Fin (Module.finrank ℝ E)),
    Polynomial.C (∫ x in K, D s x) * Polynomial.X ^ s.card
  refine ⟨p, fun t => ?_⟩
  have hdet (x : E) : (ContinuousLinearMap.id ℝ E + t • L x).det =
      ∑ s : Finset (Fin (Module.finrank ℝ E)), t ^ s.card * D s x := by
    change LinearMap.det (LinearMap.id + t • (L x).toLinearMap) = _
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id]
    change Matrix.det ((1 : Matrix _ _ ℝ) + t • A x) = _
    rw [add_comm]
    let B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
      (1 : Matrix _ _ ℝ)
    change Matrix.detRowAlternating ((fun i => t • (A x i)) + B) = _
    rw [AlternatingMap.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    have he :
        s.piecewise (t • A x) (1 : Matrix _ _ ℝ) =
        s.piecewise (fun i => t • (s.piecewise (A x) (1 : Matrix _ _ ℝ) i))
          (s.piecewise (A x) (1 : Matrix _ _ ℝ)) := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi] <;> rfl
    change Matrix.detRowAlternating (s.piecewise (t • A x) (1 : Matrix _ _ ℝ)) = _
    rw [he]
    change Matrix.detRowAlternating.toMultilinearMap _ = _
    rw [MultilinearMap.map_piecewise_smul]
    simp [D, Matrix.det, mul_comm]
  simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hdet]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, mul_comm]
  · intro s _
    exact (ContinuousOn.integrableOn_compact hK (hD s).continuousOn).const_mul _

private lemma milnor (F : E → E) (hF : ContDiff ℝ 1 F) (hcomp : HasCompactSupport F)
    (hle : ∀ x, ‖F x‖ ≤ ‖x‖) (horth : ∀ x, ⟪x, F x⟫_ℝ = 0)
    (heq : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ 3 → ‖F x‖ = ‖x‖) : False := by
  let K : Set E := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  have hKcl : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall (0 : E) 2).of_isClosed_subset hKcl
    (fun x hx => by simpa [mem_closedBall, dist_zero_right] using hx.2)
  have hvol : 0 < (volume : Measure E).real K := by
    have hsmall : {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ K := fun _ hx => ⟨hx.1.le,hx.2.le⟩
    have hopen : IsOpen {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hnon : ({x : E | 1 < ‖x‖ ∧ ‖x‖ < 2} : Set E).Nonempty :=
      ⟨EuclideanSpace.single 0 (3/2), by simp; norm_num⟩
    exact ENNReal.toReal_pos (ne_of_gt ((hopen.measure_pos volume hnon).trans_le (measure_mono hsmall)))
      hK.measure_lt_top.ne
  let L := fderiv ℝ F
  have hL : Continuous L := hF.continuous_fderiv (by norm_num)
  obtain ⟨p, hp⟩ := integral_det_polynomial hK L hL
  apply contradiction_poly p ((volume : Measure E).real K) hvol
  let J (t : ℝ) (x : E) := ContinuousLinearMap.id ℝ E + t • L x
  have hJ : Continuous (fun z : ℝ × E => (J z.1 z.2).det) :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_fst.smul (hL.comp continuous_snd)))
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < (J t x).det := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hJ.continuousAt.eventually (lt_mem_nhds (by simp [J, ContinuousLinearMap.det, LinearMap.det_id] : (0 : ℝ) < (J 0 x).det))
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hF (by norm_num)
  have ht₀ : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 2 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1/2))
  have ht₁ : ∀ᶠ t : ℝ in 𝓝 0, |t| * (C : ℝ) < 1 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp : |(0 : ℝ)| * (C : ℝ) < 1))
  filter_upwards [hpos, ht₀, ht₁] with t hd ht₀ ht₁
  let r := Real.sqrt (1 + t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr₂ : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hrange : 2 * r < 3 := by
    have : t ^ 2 < (1/2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg t) (by norm_num)).2 ht₀
    by_contra! hn
    have : (3/2 : ℝ) ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (by norm_num) hr.le).2 (by linarith)
    linarith
  let G (x : E) := x + t • F x
  let W (y x : E) := y - t • F x
  have hct (y : E) : ContractingWith (⟨|t|, abs_nonneg t⟩ * C) (W y) := by
    refine ⟨by exact_mod_cast ht₁, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    have hdist : dist (W y x) (W y z) = |t| * dist (F x) (F z) := by
      simp only [W, dist_eq_norm]
      have he : y - t • F x - (y - t • F z) = -(t • (F x - F z)) := by
        rw [smul_sub]
        abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
    rw [hdist]
    change |t| * dist (F x) (F z) ≤ (|t| * (C : ℝ)) * dist x z
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x z) (abs_nonneg t)
  have hfixed (x y : E) : IsFixedPt (W y) x ↔ G x = y := by
    change y - t • F x = x ↔ x + t • F x = y
    rw [sub_eq_iff_eq_add, eq_comm]
  have hGinj : Injective G := by
    intro x z hxz
    exact (hct (G z)).fixedPoint_unique' ((hfixed x _).2 hxz) ((hfixed z _).2 rfl)
  have hGsurj : Surjective G := by
    intro y
    obtain ⟨x, hx⟩ := (hct y).exists_fixedPoint (0 : E) (edist_ne_top _ _)
    exact ⟨x, (hfixed x y).1 hx.1⟩
  have hsq (x : E) : ‖G x‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 * ‖F x‖ ^ 2 := by
    change ‖x + t • F x‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_smul_right, horth, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hbounds (x : E) : ‖x‖ ≤ ‖G x‖ ∧ ‖G x‖ ≤ r * ‖x‖ := by
    constructor
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hsq]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mp
      rw [hsq, mul_pow, hr₂, add_mul, one_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hle x)) (sq_nonneg t))
  have hexact (x : E) (hx₁ : 1 ≤ ‖x‖) (hx₃ : ‖x‖ ≤ 3) : ‖G x‖ = r * ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).1
    rw [hsq, heq x hx₁ hx₃, mul_pow, hr₂]
    ring
  have hscale (y : E) : y ∈ r • K ↔ r ≤ ‖y‖ ∧ ‖y‖ ≤ r * 2 := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 at hx
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact ⟨by simpa using mul_le_mul_of_nonneg_left hx.1 hr.le,
        mul_le_mul_of_nonneg_left hx.2 hr.le⟩
    · intro hy
      refine ⟨r⁻¹ • y, ?_, ?_⟩
      swap
      · change r • (r⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      change 1 ≤ ‖r⁻¹ • y‖ ∧ ‖r⁻¹ • y‖ ≤ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div]
      exact ⟨(le_div_iff₀ hr).2 (by simpa using hy.1),
        (div_le_iff₀ hr).2 (by simpa [mul_comm] using hy.2)⟩
  have himage : G '' K = r • K := by
    ext y
    rw [hscale]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hexact x hx.1 (hx.2.trans (by norm_num))]
      exact ⟨by simpa using mul_le_mul_of_nonneg_left hx.1 hr.le,
        mul_le_mul_of_nonneg_left hx.2 hr.le⟩
    · intro hy
      obtain ⟨x, rfl⟩ := hGsurj y
      refine ⟨x, ?_, rfl⟩
      have hx₁ : 1 ≤ ‖x‖ := by
        apply le_of_not_gt
        intro hx
        have := calc r ≤ ‖G x‖ := hy.1
          _ ≤ r * ‖x‖ := (hbounds x).2
          _ < r * 1 := mul_lt_mul_of_pos_left hx hr
        linarith
      have hx₃ : ‖x‖ ≤ 3 := by
        have := (hbounds x).1.trans hy.2
        linarith
      refine ⟨hx₁, (le_of_mul_le_mul_left ?_ hr)⟩
      simpa only [hexact x hx₁ hx₃] using hy.2
  have hder (x : E) : HasFDerivWithinAt G (J t x) K x :=
    ((hasFDerivAt_id x).add (((hF.differentiable one_ne_zero) x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
    hKcl.measurableSet (fun x _ => hder x) hGinj.injOn (fun _ => (1 : ℝ))
  have habs : (∫ x in K, |(J t x).det|) = ∫ x in K, (J t x).det :=
    setIntegral_congr_fun hKcl.measurableSet fun x hx => abs_of_pos (hd x hx)
  simp only [himage, smul_eq_mul, mul_one, habs, setIntegral_const, smul_eq_mul, mul_one] at hcov
  rw [hp, ← hcov, measureReal_def, Measure.addHaar_smul_of_nonneg volume hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [r, E, measureReal_def, mul_comm]

private lemma hairy_ball (v : S → E) (hv : ContMDiff SI 𝓘(ℝ, E) 1 v)
    (hvnorm : ∀ x, ‖v x‖ = 1) (hvorth : ∀ x : S, ⟪(x : E), v x⟫_ℝ = 0) : False := by
  obtain ⟨F, hF, hcomp, hle, horth, heq⟩ := exists_perturbation v hv hvnorm hvorth
  exact milnor F hF hcomp hle horth heq

private def normalized (x : E) (hx : x ≠ 0) : S :=
  ⟨‖x‖⁻¹ • x, by simp [mem_sphere_zero_iff_norm, norm_smul, inv_mul_cancel₀, hx]⟩

private lemma normalized_unit (x : S) : normalized (x : E) (ne_zero_of_mem_unit_sphere x) = x := by
  apply Subtype.ext
  change ‖(x : E)‖⁻¹ • (x : E) = x.val
  simp [norm_eq_of_mem_sphere x]

private lemma equator_infinite : {x : S | (x : E) 0 = 0}.Infinite := by
  let v (t : ℝ) : E := EuclideanSpace.single 1 1 + EuclideanSpace.single 2 t
  have hv1 (t : ℝ) : v t 1 = 1 := by simp [v]
  have hv2 (t : ℝ) : v t 2 = t := by simp [v]
  have hv0 (t : ℝ) : v t 0 = 0 := by simp [v]
  have hv (t : ℝ) : v t ≠ 0 := by
    intro h
    simpa [hv1] using congrArg (fun z : E => z 1) h
  let w (t : ℝ) : S := normalized (v t) (hv t)
  have hinj : Injective w := by
    intro x y h
    have h1 := congrArg (fun z : S => (z : E) 1) h
    have h2 := congrArg (fun z : S => (z : E) 2) h
    change (‖v x‖⁻¹ • v x) 1 = (‖v y‖⁻¹ • v y) 1 at h1
    change (‖v x‖⁻¹ • v x) 2 = (‖v y‖⁻¹ • v y) 2 at h2
    simp only [PiLp.smul_apply, smul_eq_mul, hv1, hv2, mul_one] at h1 h2
    rw [← h1] at h2
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (hv x))) h2
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨t, rfl⟩
  change (‖v t‖⁻¹ • v t) 0 = 0
  simp [hv0]

private lemma polynomial_coord (n : ℕ) (f : C(I, E)) :
    ∃ p : ℝ[X], ∀ t : I, p.eval (t : ℝ) = bernsteinApproximation n f t 0 := by
  let a (k : Fin (n + 1)) : ℝ := f ⟨(k : ℝ) / n, by
    constructor
    · positivity
    · by_cases hn : n = 0
      · simp [hn]
      · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0 : ℝ) < n)).2
        simpa only [one_mul] using (show ((k : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩ 0
  refine ⟨∑ k : Fin (n + 1), Polynomial.C (a k) * bernsteinPolynomial ℝ n k, ?_⟩
  intro t
  rw [bernsteinApproximation.apply]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
  change (∑ k : Fin (n + 1), _) = (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 5 => ℝ) (0 : Fin 5)) (∑ k, _)
  rw [_root_.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma exists_omitted_point (p : C(I, E)) (hp : ∀ t, p t ≠ 0)
    (hpoly : ∃ q : ℝ[X], ∀ t : I, q.eval (t : ℝ) = p t 0) :
    ∃ x : S, x ∉ Set.range (fun t => normalized (p t) (hp t)) := by
  obtain ⟨q, hq⟩ := hpoly
  let P (t : I) := normalized (p t) (hp t)
  have hzero (t : I) : ((P t : S) : E) 0 = 0 ↔ q.eval (t : ℝ) = 0 := by
    change (‖p t‖⁻¹ • p t) 0 = 0 ↔ q.eval (t : ℝ) = 0
    rw [PiLp.smul_apply, smul_eq_mul, hq, mul_eq_zero]
    simp [hp t]
  by_cases hq0 : q = 0
  · let z : S := ⟨EuclideanSpace.single 0 1, by simp [mem_sphere_zero_iff_norm]⟩
    refine ⟨z, ?_⟩
    rintro ⟨t, ht⟩
    have hz := (hzero t).2 (by simp [hq0])
    change P t = z at ht
    simpa [ht, z] using hz
  · have hfin : {t : I | q.IsRoot (t : ℝ)}.Finite :=
      (Polynomial.finite_setOfPred_isRoot hq0).preimage Subtype.val_injective.injOn
    have hfin' : (P '' {t : I | q.IsRoot (t : ℝ)}).Finite := hfin.image _
    obtain ⟨x, hx, hx'⟩ := equator_infinite.exists_notMem_finite hfin'
    refine ⟨x, ?_⟩
    rintro ⟨t, rfl⟩
    exact hx' ⟨t, (hzero t).1 hx, rfl⟩

private lemma sphere_simply_connected : SimplyConnectedSpace S := by
  rw [simply_connected_iff_loops_nullhomotopic]
  have hs : IsPathConnected S := isPathConnected_sphere (by
    rw [← Module.finrank_eq_rank]
    norm_num [E]) 0 (by norm_num)
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp hs, ?_⟩
  intro x γ
  let f : C(I, E) := ⟨fun t => (γ t : E), continuous_subtype_val.comp γ.continuous⟩
  have hnear : ∀ᶠ n in atTop, dist (bernsteinApproximation n f) f < 1 :=
    (bernsteinApproximation_uniform f).eventually
      (show {p : C(I, E) | dist p f < 1} ∈ 𝓝 f from Metric.ball_mem_nhds f zero_lt_one)
  have hne : ∀ᶠ n : ℕ in atTop, n ≠ 0 := eventually_ne_atTop 0
  obtain ⟨n, hnear, hn⟩ := (hnear.and hne).exists
  let p := bernsteinApproximation n f
  have hp (t : I) : ‖p t - f t‖ < 1 := (ContinuousMap.dist_apply_le_dist t).trans_lt hnear
  have hfn (t : I) : ‖f t‖ = 1 := norm_eq_of_mem_sphere (γ t)
  have hp0 : p 0 = f 0 := bernsteinApproximation.apply_zero _ _
  have hp1 : p 1 = f 1 := bernsteinApproximation.apply_one hn _
  let B (st : I × I) := f st.2 + (st.1 : ℝ) • (p st.2 - f st.2)
  have hB (st : I × I) : B st ≠ 0 := by
    have he : ‖B st - f st.2‖ < 1 := by
      have hdiff : B st - f st.2 = (st.1 : ℝ) • (p st.2 - f st.2) := by dsimp [B]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg st.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) st.1.property.2).trans_lt (hp st.2)
    intro h
    simpa [h, hfn] using he
  have hpn (t : I) : p t ≠ 0 := by simpa [B] using hB (1,t)
  let η : Path x x :=
    { toFun := fun t => normalized (p t) (hpn t)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact ((p.continuous.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hpn t))).smul p.continuous)
      source' := by simpa [hp0, f] using normalized_unit (γ 0)
      target' := by simpa [hp1, f] using normalized_unit (γ 1) }
  have hhom : γ.Homotopic η := by
    refine ⟨{
      toFun := fun st => normalized (B st) (hB st)
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · apply Continuous.subtype_mk
      have hBc : Continuous B := by dsimp [B]; fun_prop
      exact (hBc.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hB t))).smul hBc
    · intro t
      simpa [B, f] using normalized_unit (γ t)
    · intro t
      apply Subtype.ext
      simp [B, η, normalized]
    · intro s t ht
      rcases ht with rfl | rfl
      · simpa [B, hp0, f] using normalized_unit (γ 0)
      · simpa [B, hp1, f] using normalized_unit (γ 1)
  obtain ⟨z, hz⟩ := exists_omitted_point p hpn (polynomial_coord n f)
  letI : Fact (Module.finrank ℝ E = 4 + 1) := ⟨by simp [E]⟩
  let e := stereographic' 4 z
  have htar : e.target = univ := stereographic'_target z
  let H := e.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr htar).trans (Homeomorph.Set.univ _))
  have hsc : IsSimplyConnected e.source := H.toHomotopyEquiv.simplyConnectedSpace
  have hrange (t : I) : η t ∈ e.source := by
    rw [show e.source = {z}ᶜ from stereographic'_source z]
    intro ht
    exact hz ⟨t, ht⟩
  obtain ⟨hη, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hsc).2 x η hrange
  exact hhom.trans ⟨hη⟩

private def ambientD (x : S) : TangentSpace SI x →L[ℝ] E :=
  mvfderiv SI ((↑) : S → E) x

private lemma ambientD_inj (x : S) : Injective (ambientD x) :=
  injective_mvfderiv_subtypeVal_sphere (n := 4) x

private lemma ambientD_tangent (x : S) (v : TangentSpace SI x) :
    ⟪(x : E), ambientD x v⟫_ℝ = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := 4) x]
  exact ⟨v, rfl⟩

private abbrev sphereTriv (x : S) := trivializationAt C4 (TangentSpace SI : S → Type) x

private def ambientDCoord (x y : S) : C4 →L[ℝ] E :=
  (ambientD y).comp ((sphereTriv x).symmL ℝ y)

private lemma smooth_ambientDCoord_self (x : S) :
    ContMDiffAt SI 𝓘(ℝ, C4 →L[ℝ] E) ∞ (ambientDCoord x) x := by
  have hsm := (contMDiff_coe_sphere (n := 4) (m := ∞) x).mfderiv_const
    (m := ∞) (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))
  apply hsm.congr_of_eventuallyEq
  filter_upwards with y
  have heq : (mfderiv SI 𝓘(ℝ, E) ((↑) : S → E) y :
      TangentSpace SI y →L[ℝ] E) = ambientD y := by
    have hd := (contMDiff_coe_sphere (n := 4) (m := 1) y).mdifferentiableAt one_ne_zero
    rw [ambientD, hd.mvfderiv, hd.mfderiv]
  change ambientDCoord x y = ContinuousLinearMap.inCoordinates C4 (TangentSpace SI)
    E (TangentSpace 𝓘(ℝ, E)) x y (x : E) (y : E) (mfderiv SI 𝓘(ℝ, E) ((↑) : S → E) y)
  rw [heq]
  have hcl : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (x : E)).continuousLinearMapAt ℝ
      (y : E) = ContinuousLinearMap.id ℝ E := by
    ext : 1
    rw [Trivialization.continuousLinearMapAt_apply_of_mem]
    · simp
      rfl
    · exact Set.mem_univ _
  simp only [ContinuousLinearMap.inCoordinates, ambientDCoord, hcl]
  ext v
  rfl

private def innerCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (innerₗ E) 1 (fun x y => by simpa using norm_inner_le_norm (𝕜 := ℝ) x y)

private def roundInner (x : S) : TangentSpace SI x →L[ℝ] TangentSpace SI x →L[ℝ] ℝ :=
  show C4 →L[ℝ] C4 →L[ℝ] ℝ from
    let D : C4 →L[ℝ] E := ambientD x
    innerCLM.bilinearComp D D

private lemma smooth_bilinearComp (A : S → C4 →L[ℝ] E) (x : S)
    (hA : ContMDiffAt SI 𝓘(ℝ, C4 →L[ℝ] E) ∞ A x) :
    ContMDiffAt SI 𝓘(ℝ, C4 →L[ℝ] C4 →L[ℝ] ℝ) ∞
      (fun y => innerCLM.bilinearComp (A y) (A y)) x := by
  let P := ContinuousLinearMap.precompL C4 innerCLM
  have h := (P.contDiff.contMDiff.contMDiffAt.comp x hA).clm_comp hA
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  ext v w : 2
  change ⟪A y v, A y w⟫_ℝ = ⟪A y w, A y v⟫_ℝ
  exact real_inner_comm _ _

private def roundMetric : ContMDiffRiemannianMetric SI ∞ C4 (TangentSpace SI : S → Type) where
  inner := roundInner
  symm x v w := by
    change ⟪ambientD x v, ambientD x w⟫_ℝ = ⟪ambientD x w, ambientD x v⟫_ℝ
    exact real_inner_comm _ _
  pos x v hv := real_inner_self_pos.mpr (fun h => hv ((ambientD_inj x) (by simpa using h)))
  isVonNBounded x := by
    let D : C4 →L[ℝ] E := ambientD x
    have hi : Injective D := ambientD_inj x
    obtain ⟨c, hc⟩ := D.antilipschitz_of_injective_of_isClosed_range
      hi D.range.closed_of_finiteDimensional
    change Bornology.IsVonNBounded ℝ {v : C4 | roundInner x v v < 1}
    apply (NormedSpace.isVonNBounded_iff' ℝ).2
    refine ⟨c, fun v hv => ?_⟩
    change ⟪ambientD x v, ambientD x v⟫_ℝ < 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    have hnorm : ‖ambientD x v‖ ≤ 1 := by nlinarith [norm_nonneg (ambientD x v)]
    have hh := hc.le_mul_dist v 0
    simp only [dist_zero_right, map_zero] at hh
    change ‖D v‖ ≤ 1 at hnorm
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_left hnorm c.coe_nonneg)
  contMDiff := by
    intro x
    apply (contMDiffAt_hom_bundle _).2
    refine ⟨contMDiffAt_id, ?_⟩
    apply (smooth_bilinearComp _ _ (smooth_ambientDCoord_self x)).congr_of_eventuallyEq
    let ev := sphereTriv x
    filter_upwards [ev.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with y hy
    have hh : y ∈ (trivializationAt (C4 →L[ℝ] ℝ)
        (fun b => TangentSpace SI b →L[ℝ] ℝ) x).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hy, by simp⟩
    ext v w : 2
    change (ContinuousLinearMap.inCoordinates C4 (TangentSpace SI)
      (C4 →L[ℝ] ℝ) (fun b => TangentSpace SI b →L[ℝ] ℝ) x y x y
        (roundInner y)) v w = _
    rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hh,
      hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Bundle.Trivial.continuousLinearMapAt_trivialization]
    change (Bundle.Trivial.trivialization S ℝ).continuousLinearMapAt ℝ y _ = _
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
    rfl

private lemma ambient_field_smooth (v : Field (M := S) SI)
    (hv : ContMDiff SI (SI.prod 𝓘(ℝ, C4)) ∞
      (fun x => TotalSpace.mk' C4 x (v x))) :
    ContMDiff SI 𝓘(ℝ, E) 1 (fun x => ambientD x (v x)) := by
  intro x
  have hV := (contMDiffAt_totalSpace.1 (hv x)).2
  apply ((smooth_ambientDCoord_self x).clm_apply hV).of_le (by simp)
    |>.congr_of_eventuallyEq
  let e := sphereTriv x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with y hy
  change _ = ambientD y (e.symmL ℝ y (e (TotalSpace.mk' C4 y (v y))).2)
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy, e.symmL_continuousLinearMapAt hy]

private lemma product_ibp {f d φ dφ : C3 × ℝ → ℝ} {P : Set C3} (hP : P.Finite)
    (hf : ∀ y ∉ P, ∀ t ∈ tsupport (fun t => φ (y,t)),
      HasDerivAt (fun s => f (y,s)) (d (y,t)) t)
    (hφ : ∀ y t, HasDerivAt (fun s => φ (y,s)) (dφ (y,t)) t)
    (hint₁ : Integrable (fun x => f x * dφ x) (volume.prod volume))
    (hint₂ : Integrable (fun x => d x * φ x) (volume.prod volume))
    (hint₃ : Integrable (fun x => f x * φ x) (volume.prod volume)) :
    ∫ x, f x * dφ x ∂(volume.prod volume) = - ∫ x, d x * φ x ∂(volume.prod volume) := by
  rw [integral_prod _ hint₁, integral_prod _ hint₂, ← integral_neg]
  apply integral_congr_ae
  have hP' : ∀ᵐ y : C3 ∂volume, y ∉ P := by
    rw [ae_iff]
    simpa using hP.measure_zero (volume : Measure C3)
  filter_upwards [hP', hint₁.prod_right_ae, hint₂.prod_right_ae, hint₃.prod_right_ae]
    with y hy h₁ h₂ h₃
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (hf y hy) (fun t _ => hφ y t) h₁ h₂ h₃

private lemma chart_ibp {f φ : C4 → ℝ} {P : Set C4} (hP : P.Finite)
    (hf : ∀ x ∈ tsupport φ \ P, DifferentiableAt ℝ f x)
    (hφ : Differentiable ℝ φ) {v : C4} (hv : v ≠ 0)
    (hint₁ : Integrable (fun x => f x * fderiv ℝ φ x v) volume)
    (hint₂ : Integrable (fun x => fderiv ℝ f x v * φ x) volume)
    (hint₃ : Integrable (fun x => f x * φ x) volume) :
    ∫ x, f x * fderiv ℝ φ x v = - ∫ x, fderiv ℝ f x v * φ x := by
  obtain ⟨L, hL⟩ : ∃ L : C4 ≃L[ℝ] (C3 × ℝ), L v = (0, 1) := by
    let L₀ : C4 ≃L[ℝ] (C3 × ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [C3, C4, Coord])
    obtain ⟨A, hA⟩ : ∃ A : (C3 × ℝ) ≃L[ℝ] (C3 × ℝ), A (L₀ v) = (0, 1) := by
      apply SeparatingDual.exists_continuousLinearEquiv_apply_eq
      · simpa using hv
      · simp
    exact ⟨L₀.trans A, hA⟩
  let ν := Measure.map L (volume : Measure C4)
  let ρ : Measure (C3 × ℝ) := volume.prod volume
  let A := (Prod.fst ∘ L) '' P
  let F : C3 × ℝ → ℝ := f ∘ L.symm
  let G : C3 × ℝ → ℝ := φ ∘ L.symm
  let D (z : C3 × ℝ) := fderiv ℝ f (L.symm z) v
  let DG (z : C3 × ℝ) := fderiv ℝ φ (L.symm z) v
  have hν : ν = (addHaarScalarFactor ν ρ) • ρ := isAddLeftInvariant_eq_smul _ _
  have hρ : ρ = (addHaarScalarFactor ρ ν) • ν := isAddLeftInvariant_eq_smul _ _
  have hchange (g : C4 → ℝ) : ∫ x, g x = ∫ z, g (L.symm z) ∂ν := by
    have hmap : Measure.map L.symm ν = volume := by
      simp [ν, Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
    rw [← hmap]
    exact L.symm.toHomeomorph.isClosedEmbedding.integral_map g
  have hint (g : C4 → ℝ) (hg : Integrable g volume) :
      Integrable (g ∘ L.symm) ρ := by
    have hg' : Integrable (g ∘ L.symm) ν := by
      change Integrable (g ∘ L.symm) (Measure.map L volume)
      exact (L.toHomeomorph.measurableEmbedding.integrable_map_iff (g := g ∘ L.symm)).2
        (by simpa [Function.comp_def] using hg)
    rw [hρ]
    exact hg'.smul_measure_nnreal
  have hdir (y : C3) (t : ℝ) :
      HasDerivAt (fun s : ℝ => L.symm (y,s)) v t := by
    have hd := L.symm.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    change HasDerivAt (L.symm ∘ fun s : ℝ => (y,s)) v t
    have he : L.symm (0, (1 : ℝ)) = v := by rw [← hL, L.symm_apply_apply]
    rw [← he]
    exact hd
  have hFP : ∀ y ∉ A, ∀ t ∈ tsupport (fun t => G (y,t)),
      HasDerivAt (fun s => F (y,s)) (D (y,t)) t := by
    intro y hy t ht
    have ht' := tsupport_comp_subset_preimage
      (f := fun s : ℝ => L.symm (y,s)) φ (by fun_prop) ht
    have hp' : L.symm (y,t) ∉ P := by
      intro hp
      exact hy ⟨_, hp, by simp [Function.comp_def]⟩
    exact ((hf _ ⟨ht', hp'⟩).hasFDerivAt.comp_hasDerivAt t (hdir y t))
  have hGD (y : C3) (t : ℝ) :
      HasDerivAt (fun s => G (y,s)) (DG (y,t)) t :=
    (hφ _).hasFDerivAt.comp_hasDerivAt t (hdir y t)
  have hprod := product_ibp (hP.image (Prod.fst ∘ L)) hFP hGD
    (hint _ hint₁) (hint _ hint₂) (hint _ hint₃)
  rw [hchange, hchange (fun x => fderiv ℝ f x v * φ x)]
  change (∫ z, F z * DG z ∂ν) = -(∫ z, D z * G z ∂ν)
  rw [hν]
  change (∫ z, F z * DG z ∂ρ) = -(∫ z, D z * G z ∂ρ) at hprod
  simp only [integral_smul_nnreal_measure, hprod, smul_neg]

private lemma weakPartials_of_punctured {U P : Set C4} {f : C4 → ℝ}
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hP : P.Finite)
    (hf : ∀ x ∈ U \ P, DifferentiableAt ℝ f x)
    (hL : MemLp f 2 (volume.restrict U))
    (hd : ∀ j : Fin 4, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
      2 (volume.restrict U)) :
    HasWeakPartials U f (fun j x => fderiv ℝ f x (EuclideanSpace.single j 1)) := by
  refine ⟨hL, fun j => ⟨hd j, ?_⟩⟩
  intro φ hφ hφc hsub
  let v : C4 := EuclideanSpace.single j 1
  let d (x : C4) := fderiv ℝ f x v
  let e (x : C4) := fderiv ℝ φ x v
  have hec : HasCompactSupport e := hφc.fderiv_apply ℝ v
  have hecont : Continuous e := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  have bounded_mul (g b : C4 → ℝ) (hg : MemLp g 2 (volume.restrict U))
      (hb : Continuous b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ U) :
      Integrable (fun x => g x * b x) volume := by
    have hsup : support (fun x => g x * b x) ⊆ U := by
      intro x hx
      exact hbs (subset_tsupport _ (show b x ≠ 0 from fun h => hx (by simp [h])))
    apply (integrableOn_iff_integrable_of_support_subset hsup).mp
    obtain ⟨M, hM⟩ := (hbc.isCompact.image hb).isBounded.exists_norm_le
    have hM' (x : C4) : ‖b x‖ ≤ max M 0 := by
      by_cases hx : x ∈ tsupport b
      · exact (hM _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hg₁ : Integrable g (volume.restrict U) := hg.integrable one_le_two
    apply (hg₁.norm.const_mul (max M 0)).mono' (hg.aestronglyMeasurable.mul hb.aestronglyMeasurable)
    filter_upwards with x
    change ‖g x * b x‖ ≤ _
    rw [norm_mul]
    exact mul_comm (max M 0) ‖g x‖ ▸ mul_le_mul_of_nonneg_left (hM' x) (norm_nonneg _)
  have hes : tsupport e ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hsub
  have h₁ := bounded_mul f e hL hecont hec hes
  have h₂ := bounded_mul d φ (hd j) hφ.continuous hφc hsub
  have h₃ := bounded_mul f φ hL hφ.continuous hφc hsub
  have hz {b : C4 → ℝ} (hb : tsupport b ⊆ U) (x : C4) (hx : x ∉ U) : b x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hb h))
  change (∫ x in U, f x * e x) = -(∫ x in U, d x * φ x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz hes x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz hsub x hx])]
  exact chart_ibp hP (fun x hx => hf x ⟨hsub hx.1,hx.2⟩)
    (hφ.differentiable (by simp)) (by simp [v]) h₁ h₂ h₃

private lemma locally_integrable_inverse_norm_sq (a : C4) :
    LocallyIntegrable (fun y : C4 => ‖y - a‖⁻¹ ^ 2) volume := by
  let e : C4 ≃ₜ C4 := Homeomorph.addRight (-a)
  have he : Measure.map e volume = volume := map_add_right_eq_self _ _
  change LocallyIntegrable ((fun y : C4 => ‖y‖⁻¹ ^ 2) ∘ e) volume
  rw [← locallyIntegrable_map_homeomorph e, he]
  intro x
  let r := ‖x‖ + 1
  refine ⟨ball 0 r, Metric.isOpen_ball.mem_nhds (by simp [r, mem_ball, dist_zero_right]), ?_⟩
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (α := 2) (C := 1)
    (by norm_num [C4, Coord]) (by norm_num [C4, Coord]) ?_ (by fun_prop)
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul,
    show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  simp [zpow_neg, inv_pow]

private def unitNormalize (x : E) : E := ‖x‖⁻¹ • x

private lemma norm_unitNormalize_le (x : E) : ‖unitNormalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [unitNormalize, hx]
  · simp [unitNormalize, norm_smul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

private lemma norm_fderiv_unitNormalize (x : E) (hx : x ≠ 0) :
    ‖fderiv ℝ unitNormalize x‖ ≤ 2 * ‖x‖⁻¹ := by
  have hd := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have hn := norm_pos_iff.2 hx
  have hD := (((hasDerivAt_inv (ne_of_gt hn)).comp_hasFDerivAt x hd.hasFDerivAt).smul (hasFDerivAt_id x)).fderiv
  rw [show fderiv ℝ unitNormalize x = _ from hD]
  have heq : (-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) x).smulRight x =
      (fderiv ℝ (fun x : E => ‖x‖) x).smulRight (-(‖x‖ ^ 2)⁻¹ • x) := by
    ext y
    simp [smul_smul, mul_comm]
  change ‖‖x‖⁻¹ • ContinuousLinearMap.id ℝ E +
    (-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) x).smulRight x‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖‖x‖⁻¹ • ContinuousLinearMap.id ℝ E‖ +
        ‖(fderiv ℝ (fun x : E => ‖x‖) x).smulRight (-(‖x‖ ^ 2)⁻¹ • x)‖ :=
      norm_add_le _ _
    _ ≤ 2 * ‖x‖⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hn.le),
        ContinuousLinearMap.norm_id, mul_one, ContinuousLinearMap.norm_smulRight_apply,
        norm_fderiv_norm hd, one_mul, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
      field_simp
      <;> norm_num <;> ring

private lemma normalized_components_weak {W : C4 → E} {B : C4 → E →L[ℝ] ℝ}
    (hW : ContDiff ℝ 1 W) (hB : ContDiff ℝ 1 B)
    (hP : {y | W y = 0}.Finite)
    (hInv : LocallyIntegrable (fun y => ‖W y‖⁻¹ ^ 2) volume)
    {U : Set C4} (hU : IsOpen U) (hUc : IsCompact (closure U)) :
    ∃ d, HasWeakPartials U (fun y => B y (unitNormalize (W y))) d := by
  let P := {y | W y = 0}
  let f (y : C4) := B y (unitNormalize (W y))
  let d (j : Fin 4) (y : C4) := fderiv ℝ f y (EuclideanSpace.single j 1)
  have hf (y : C4) (hy : y ∉ P) : DifferentiableAt ℝ f y := by
    have hw := (hW.differentiable one_ne_zero) y
    have hn := (contDiffAt_norm ℝ (n := 1) hy).differentiableAt one_ne_zero
    have hu := (hn.inv (norm_ne_zero_iff.2 hy)).smul differentiableAt_id
    exact ((hB.differentiable one_ne_zero) y).clm_apply (hu.comp y hw)
  have hfm : Measurable f := by
    have hnorm : Measurable (fun y => ‖W y‖) := hW.continuous.measurable.norm
    have hn := hnorm.inv.smul hW.continuous.measurable
    exact (show Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) by fun_prop).measurable.comp (hB.continuous.measurable.prodMk hn)
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  have hbounded {F : Type} [NormedAddCommGroup F] {g : C4 → F} (hg : Continuous g) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ‖g y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hUc.image hg).isBounded.exists_norm_le
    exact ⟨max M 0, le_max_right _ _, fun y hy => (hM _ ⟨y,subset_closure hy,rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨A, hA, hAB⟩ := hbounded hB.continuous
  obtain ⟨C, hC, hCB⟩ := hbounded (hB.continuous_fderiv one_ne_zero)
  obtain ⟨K, hK, hKW⟩ := hbounded (hW.continuous_fderiv one_ne_zero)
  refine ⟨d, weakPartials_of_punctured hU hUc hP (fun y hy => hf y hy.2) ?_ ?_⟩
  · apply MemLp.of_bound hfm.aestronglyMeasurable A
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact ((B y).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_unitNormalize_le (W y)) |>.trans (hAB y hy))
  · intro j
    have hInv' : MemLp (fun y => ‖W y‖⁻¹) 2 (volume.restrict U) :=
      (memLp_two_iff_integrable_sq hW.continuous.measurable.norm.inv.aestronglyMeasurable).2
        ((hInv.integrableOn_isCompact hUc).mono_set subset_closure)
    have hdom := (memLp_const (μ := volume.restrict U) (p := 2) C).add
      (hInv'.const_mul (A * (2 * K)))
    apply hdom.mono' (measurable_fderiv_apply_const ℝ f (EuclideanSpace.single j 1)).aestronglyMeasurable
    have hae : ∀ᵐ y : C4 ∂volume, y ∉ P := by
      rw [ae_iff]
      simpa using hP.measure_zero (volume : Measure C4)
    filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae hae] with y hy hp
    let v : C4 := EuclideanSpace.single j 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hw := (hW.differentiable one_ne_zero) y
    have hn : DifferentiableAt ℝ unitNormalize (W y) :=
      (((contDiffAt_norm ℝ (n := 1) hp).differentiableAt one_ne_zero).inv
        (norm_ne_zero_iff.2 hp)).smul differentiableAt_id
    have hu := hn.comp y hw
    let T := unitNormalize ∘ W
    have hD : fderiv ℝ f y v =
        fderiv ℝ B y v (T y) + B y (fderiv ℝ T y v) := by
      rw [show fderiv ℝ f y = _ from fderiv_clm_apply ((hB.differentiable one_ne_zero) y) hu]
      exact add_comm _ _
    have hT : ‖fderiv ℝ T y v‖ ≤ 2 * ‖W y‖⁻¹ * K := by
      rw [show fderiv ℝ T y = _ from (hn.hasFDerivAt.comp y hw.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      calc
        _ ≤ ‖fderiv ℝ unitNormalize (W y)‖ * ‖fderiv ℝ W y v‖ := (fderiv ℝ unitNormalize (W y)).le_opNorm _
        _ ≤ _ := mul_le_mul (norm_fderiv_unitNormalize (W y) hp)
          (((fderiv ℝ W y).le_opNorm v).trans (by simpa [hv] using hKW y hy))
          (norm_nonneg _) (by positivity)
    change ‖fderiv ℝ f y v‖ ≤ C + (A * (2 * K)) * ‖W y‖⁻¹
    rw [hD]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact ((fderiv ℝ B y v).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_unitNormalize_le _)).trans
        (((fderiv ℝ B y).le_opNorm v).trans (by simpa [hv] using hCB y hy)))
    · apply ((B y).le_opNorm _).trans
      convert mul_le_mul (hAB y hy) hT (norm_nonneg _) hA using 1 <;> ring

private def pole : S := ⟨EuclideanSpace.single 0 1, by simp [mem_sphere_zero_iff_norm]⟩

private def heightVec (z : E) : E :=
  (pole : E) - ⟪(pole : E), z⟫_ℝ • z

private lemma heightVec_smooth : ContDiff ℝ ∞ heightVec :=
  contDiff_const.sub ((innerSL ℝ (pole : E)).contDiff.smul contDiff_id)

private lemma heightVec_tangent (x : S) : ⟪(x : E), heightVec (x : E)⟫_ℝ = 0 := by
  rw [heightVec, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, real_inner_comm (x : E) (pole : E)]
  ring

private lemma heightVec_norm (x : S) :
    ‖heightVec (x : E)‖ = ‖(x : E) - pole‖ * ‖(x : E) + pole‖ / 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [heightVec, div_pow, mul_pow, norm_sub_sq_real (x : E), norm_add_sq_real,
    norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm (x : E) (pole : E), norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere pole]
  ring

private lemma heightVec_zeros (x : S) :
    heightVec (x : E) = 0 ↔ x = pole ∨ x = -pole := by
  rw [← norm_eq_zero, heightVec_norm, div_eq_zero_iff, mul_eq_zero]
  simp only [norm_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, OfNat.ofNat_ne_zero, or_false]
  exact or_congr Subtype.ext_iff.symm (show (x : E) = ((-pole : S) : E) ↔ x = -pole from Subtype.ext_iff.symm)

private lemma exists_heightLift (x : S) : ∃ v, ambientD x v = heightVec (x : E) := by
  change heightVec (x : E) ∈ (ambientD x).range
  rw [ambientD, range_mvfderiv_subtypeVal (n := 4) x]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (heightVec_tangent x)

private def heightLift (x : S) : TangentSpace SI x := (exists_heightLift x).choose

private lemma ambientD_heightLift (x : S) : ambientD x (heightLift x) = heightVec (x : E) :=
  (exists_heightLift x).choose_spec

private def heightField (x : S) : TangentSpace SI x := ‖heightVec (x : E)‖⁻¹ • heightLift x

private lemma ambientD_heightField (x : S) :
    ambientD x (heightField x) = unitNormalize (heightVec (x : E)) := by
  rw [heightField, map_smul, ambientD_heightLift, unitNormalize]

private lemma sphere_chart_target (x : S) : (extChartAt SI x).target = univ := by
  rw [extChartAt_target]
  change (stereographic' 4 (-x)).target ∩ range SI = univ
  simp

private lemma sphere_chart_source (x : S) : (extChartAt SI x).source = {-x}ᶜ := by
  rw [extChartAt_source]
  exact stereographic'_source (n := 4) (-x)

private def chartInv (x : S) (y : C4) : E := ((extChartAt SI x).symm y : S)

private def chartFwd (x : S) (z : E) : C4 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-x))).repr (stereoToFun (-x : S).val z)

private lemma chartFwd_coe (x p : S) : chartFwd x (p : E) = extChartAt SI x p := rfl

private lemma chartInv_smooth (x : S) : ContDiff ℝ ∞ (chartInv x) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-x))).repr
  exact ((contDiff_stereoInvFunAux (v := (-x : S).val)).comp
    (ℝ ∙ (-x : S).val)ᗮ.subtypeL.contDiff).comp U.symm.contDiff

private lemma chartInv_mem_source (x : S) (y : C4) :
    (extChartAt SI x).symm y ∈ (extChartAt SI x).source :=
  (extChartAt SI x).map_target (by rw [sphere_chart_target]; trivial)

private lemma chartFwd_chartInv (x : S) (y : C4) : chartFwd x (chartInv x y) = y :=
  (extChartAt SI x).right_inv (by rw [sphere_chart_target]; trivial)

private lemma chartFwd_smoothAt (x p : S) (hp : p ∈ (extChartAt SI x).source) :
    ContDiffAt ℝ ∞ (chartFwd x) (p : E) := by
  have hne : innerSL ℝ (-x : S).val (p : E) ≠ 1 := by
    intro h
    have hh := (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere (-x))
      (norm_eq_of_mem_sphere p)).mp h
    rw [sphere_chart_source] at hp
    exact hp (Subtype.ext hh.symm)
  have ho : IsOpen {z : E | innerSL ℝ (-x : S).val z ≠ 1} :=
    isOpen_ne_fun (innerSL ℝ (-x : S).val).continuous continuous_const
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-x))).repr.contDiff.contDiffAt.comp _ 
      (contDiffOn_stereoToFun.contDiffAt (ho.mem_nhds hne))

private lemma chart_finite_poles (x : S) :
    {y : C4 | heightVec (chartInv x y) = 0}.Finite := by
  classical
  have hi : Injective (extChartAt SI x).symm := by
    intro a b hab
    exact (extChartAt SI x).symm.injOn (by change a ∈ (extChartAt SI x).target; rw [sphere_chart_target]; trivial)
      (by change b ∈ (extChartAt SI x).target; rw [sphere_chart_target]; trivial) hab
  have h := (show ({pole, -pole} : Set S).Finite from by simp).preimage hi.injOn
  convert h using 1
  ext y
  exact (heightVec_zeros ((extChartAt SI x).symm y)).trans (by simp)

private lemma heightField_ae_unit : IsAEUnitField SI roundMetric heightField := by
  intro x
  apply ae_restrict_of_ae
  have h := (chart_finite_poles x).measure_zero (volume : Measure C4)
  filter_upwards [show ∀ᵐ y : C4 ∂volume, heightVec (chartInv x y) ≠ 0 by
    rw [ae_iff]; simpa using h] with y hy
  let p := (extChartAt SI x).symm y
  change ⟪ambientD p (heightField p), ambientD p (heightField p)⟫_ℝ = 1
  rw [ambientD_heightField, real_inner_self_eq_norm_sq]
  simp [unitNormalize, norm_smul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (show ‖heightVec (p : E)‖ ≠ 0 from norm_ne_zero_iff.2 hy)]

private def chartCoeff (x : S) (i : Fin 4) (y : C4) : E →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i : C4 →L[ℝ] ℝ).comp
    (fderiv ℝ (chartFwd x) (chartInv x y))

private lemma chartCoeff_smooth (x : S) (i : Fin 4) :
    ContDiff ℝ 1 (chartCoeff x i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have h := chartFwd_smoothAt x _ (chartInv_mem_source x y)
  exact contDiffAt_const.clm_comp ((h.fderiv_right (by change (↑((1 : ℕ∞) + 1) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).comp y
    ((chartInv_smooth x).of_le (by simp) |>.contDiffAt))

private lemma chartComponent_heightField (x : S) (i : Fin 4) (y : C4) :
    ChartComponent SI heightField x i y =
      chartCoeff x i y (unitNormalize (heightVec (chartInv x y))) := by
  let p := (extChartAt SI x).symm y
  have hp' := chartInv_mem_source x y
  have hp : p ∈ (chartAt C4 x).source := (extChartAt_source SI x) ▸ hp'
  change (sphereTriv x (TotalSpace.mk' C4 p (heightField p))).2 i = _
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ (sphereTriv x) hp,
    TangentBundle.continuousLinearMapAt_trivializationAt hp]
  have hcoe := (contMDiff_coe_sphere (n := 4) (m := 1) p).mdifferentiableAt one_ne_zero
  have hA := (chartFwd_smoothAt x p hp').differentiableAt (by simp)
  have hcomp : chartFwd x ∘ ((↑) : S → E) = extChartAt SI x := rfl
  have hD : mfderiv SI 𝓘(ℝ, E) ((↑) : S → E) p = ambientD p := by
    rw [ambientD, hcoe.mvfderiv, hcoe.mfderiv]
  rw [← hcomp, mfderiv_comp _ hA.mdifferentiableAt hcoe,
    mfderiv_eq_fderiv, hD]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i)
      (fderiv ℝ (chartFwd x) (p : E) (ambientD p (heightField p))) = _
  rw [ambientD_heightField]
  rfl

private lemma inverse_norm_sq_locally_of_bound (f : C4 → ℝ) (hf : Measurable f)
    (a : C4) (C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ y in 𝓝 a, ‖y - a‖ ≤ C * f y) :
    IntegrableAtFilter (fun y => (f y)⁻¹ ^ 2) (𝓝 a) volume := by
  obtain ⟨s, hs, hI⟩ := locally_integrable_inverse_norm_sq a a
  refine ⟨s ∩ {y | ‖y - a‖ ≤ C * f y}, inter_mem hs h, ?_⟩
  apply ((hI.mono_set inter_subset_left).const_mul (C ^ 2)).mono'
    ((hf.inv.pow_const 2).aestronglyMeasurable)
  have hsm : MeasurableSet {y | ‖y - a‖ ≤ C * f y} :=
    measurableSet_le (by fun_prop) (measurable_const.mul hf)
  have hae : ∀ᵐ y : C4 ∂volume, y ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hae,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hsm)] with y hy hby
  change ‖y - a‖ ≤ C * f y at hby
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hfp : 0 < f y := by nlinarith
  have hi : (f y)⁻¹ ≤ C * ‖y - a‖⁻¹ := by
    calc
      _ = ‖y - a‖⁻¹ * (‖y - a‖ / f y) := by field_simp
      _ ≤ ‖y - a‖⁻¹ * C :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hfp).2 hby) (by positivity)
      _ = _ := mul_comm _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (inv_nonneg.2 hfp.le) hi 2

private lemma chartInv_local_dist (x : S) (a : C4) :
    ∃ K : NNReal, ∀ᶠ y in 𝓝 a, ‖y - a‖ ≤ K * ‖chartInv x y - chartInv x a‖ := by
  have hA := (chartFwd_smoothAt x _ (chartInv_mem_source x a)).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨K, t, ht, hK⟩ := hA.exists_lipschitzOnWith
  refine ⟨K, ?_⟩
  have hct : ∀ᶠ y in 𝓝 a, chartInv x y ∈ t :=
    (chartInv_smooth x).continuous.continuousAt ht
  filter_upwards [hct] with y hy
  have hh := hK.dist_le_mul _ hy _ (mem_of_mem_nhds ht)
  change dist (chartFwd x (chartInv x y)) (chartFwd x (chartInv x a)) ≤
    (K : ℝ) * dist (chartInv x y) (chartInv x a) at hh
  simpa only [chartFwd_chartInv, dist_eq_norm] using hh

private lemma heightVec_inverse_locally (x : S) :
    LocallyIntegrable (fun y => ‖heightVec (chartInv x y)‖⁻¹ ^ 2) volume := by
  let f (y : C4) := ‖heightVec (chartInv x y)‖
  have hf : Continuous f := (heightVec_smooth.continuous.comp
    (chartInv_smooth x).continuous).norm
  intro a
  change IntegrableAtFilter (fun y => (f y)⁻¹ ^ 2) (𝓝 a) volume
  obtain ⟨K, hK⟩ := chartInv_local_dist x a
  have hp (hbound : ∀ᶠ y in 𝓝 a, ‖chartInv x y - chartInv x a‖ ≤ 2 * f y) :
      IntegrableAtFilter (fun y => (f y)⁻¹ ^ 2) (𝓝 a) volume := by
    apply inverse_norm_sq_locally_of_bound f hf.measurable a (2 * (K + 1)) (by nlinarith [K.coe_nonneg])
    filter_upwards [hK, hbound] with y hy hy'
    have hh := hy.trans (mul_le_mul_of_nonneg_left hy' K.coe_nonneg)
    nlinarith [norm_nonneg (heightVec (chartInv x y))]
  by_cases ha : f a = 0
  · have hzero : heightVec (chartInv x a) = 0 := norm_eq_zero.mp ha
    rcases (heightVec_zeros ((extChartAt SI x).symm a)).mp hzero with h | h
    · have h' : chartInv x a = (pole : E) := congrArg Subtype.val h
      apply hp
      have hover : ∀ᶠ y in 𝓝 a, 1 < ‖chartInv x y + (pole : E)‖ := by
        exact continuousAt_const.eventually_lt ((chartInv_smooth x).continuous.add continuous_const).norm.continuousAt
          (by rw [h', ← two_smul ℝ, norm_smul, norm_eq_of_mem_sphere pole]; norm_num)
      filter_upwards [hover] with y hy
      unfold f
      rw [show ‖heightVec (chartInv x y)‖ = _ from heightVec_norm ((extChartAt SI x).symm y), h']
      change ‖chartInv x y - (pole : E)‖ ≤ 2 * (‖chartInv x y - (pole : E)‖ * ‖chartInv x y + (pole : E)‖ / 2)
      nlinarith [mul_nonneg (norm_nonneg (chartInv x y - (pole : E))) (sub_nonneg.2 hy.le)]
    · have h' : chartInv x a = -(pole : E) := congrArg Subtype.val h
      apply hp
      have hover : ∀ᶠ y in 𝓝 a, 1 < ‖chartInv x y - (pole : E)‖ :=
        continuousAt_const.eventually_lt ((chartInv_smooth x).continuous.sub continuous_const).norm.continuousAt
          (by rw [h', show -(pole : E) - (pole : E) = -((pole : E) + pole) by abel, norm_neg, ← two_smul ℝ, norm_smul, norm_eq_of_mem_sphere pole]; norm_num)
      filter_upwards [hover] with y hy
      unfold f
      rw [show ‖heightVec (chartInv x y)‖ = _ from heightVec_norm ((extChartAt SI x).symm y), h', sub_neg_eq_add]
      change ‖chartInv x y + (pole : E)‖ ≤ 2 * (‖chartInv x y - (pole : E)‖ * ‖chartInv x y + (pole : E)‖ / 2)
      nlinarith [mul_nonneg (sub_nonneg.2 hy.le) (norm_nonneg (chartInv x y + (pole : E)))]
  · have ha' : 0 < f a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
    apply inverse_norm_sq_locally_of_bound f hf.measurable a (2 / f a) (by positivity)
    have hb : ∀ᶠ y in 𝓝 a, f a / 2 < f y :=
      continuousAt_const.eventually_lt hf.continuousAt (by linarith)
    filter_upwards [ball_mem_nhds a (zero_lt_one : (0 : ℝ) < 1), hb] with y hy hy'
    rw [mem_ball, dist_eq_norm] at hy
    exact hy.le.trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha']
      linarith)

private lemma heightField_sobolev : IsSobolev SI heightField := by
  intro x U hU i
  have hRange : range SI = univ := by simp [SI]
  simp only [hRange, interior_univ, inter_univ]
  rw [show ChartComponent SI heightField x i = _ from funext (chartComponent_heightField x i)]
  exact normalized_components_weak ((heightVec_smooth.comp (chartInv_smooth x)).of_le (by simp))
    (chartCoeff_smooth x i) (chart_finite_poles x) (heightVec_inverse_locally x) hU.1 hU.2.1

universe u v

private abbrev LH := ULift.{u} C4
private abbrev LS := ULift.{v} S

private def LI : ModelWithCorners ℝ C4 LH.{u} :=
  ModelWithCorners.ofTargetUniv ℝ
    (Homeomorph.ulift : LH.{u} ≃ₜ C4).toEquiv.toPartialEquiv
    rfl rfl Homeomorph.ulift.continuous Homeomorph.ulift.symm.continuous

private def liftChart (e : OpenPartialHomeomorph S C4) :
    OpenPartialHomeomorph LS.{v} LH.{u} where
  toFun x := ULift.up (e x.down)
  invFun y := ULift.up (e.symm y.down)
  source := ULift.down ⁻¹' e.source
  target := ULift.down ⁻¹' e.target
  map_source' := fun _ hx => e.map_source hx
  map_target' := fun _ hx => e.map_target hx
  left_inv' := fun x hx => ULift.ext _ _ (e.left_inv hx)
  right_inv' := fun y hy => ULift.ext _ _ (e.right_inv hy)
  open_source := e.open_source.preimage Homeomorph.ulift.continuous
  open_target := e.open_target.preimage Homeomorph.ulift.continuous
  continuousOn_toFun := Homeomorph.ulift.symm.continuous.comp_continuousOn
    (e.continuousOn.comp Homeomorph.ulift.continuous.continuousOn (fun _ h => h))
  continuousOn_invFun := Homeomorph.ulift.symm.continuous.comp_continuousOn
    (e.symm.continuousOn.comp Homeomorph.ulift.continuous.continuousOn (fun _ h => h))

private instance liftCharted : ChartedSpace LH.{u} LS.{v} where
  atlas := range (fun x : S => liftChart.{u,v} (chartAt C4 x))
  chartAt x := liftChart (chartAt C4 x.down)
  mem_chart_source x := mem_chart_source C4 x.down
  chart_mem_atlas x := ⟨x.down, rfl⟩

private lemma LI_range : range (LI.{u}) = univ := by
  change range (ULift.down : LH.{u} → C4) = univ
  exact Set.range_eq_univ.2 fun x => ⟨ULift.up x, rfl⟩

private instance liftManifold : IsManifold LI.{u} ∞ LS.{v} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  have h := (IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas («I» := SI) (n := ∞) a)
    (IsManifold.chart_mem_maximalAtlas («I» := SI) (n := ∞) b)).1
  rw [LI_range, inter_univ]
  change ContDiffOn ℝ ∞ ((chartAt C4 a).symm ≫ₕ chartAt C4 b)
    ((chartAt C4 a).symm ≫ₕ chartAt C4 b).source
  change ContDiffOn ℝ ∞ (SI ∘ ((chartAt C4 a).symm ≫ₕ chartAt C4 b) ∘ SI.symm)
    (SI.symm ⁻¹' ((chartAt C4 a).symm ≫ₕ chartAt C4 b).source ∩ range SI) at h
  rw [show range SI = univ by simp [SI, modelWithCornersSelf_coe], inter_univ] at h
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, preimage_id] using h

private lemma lift_contMDiffAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LS.{v} → F) (x : S) (n : WithTop ℕ∞) :
    ContMDiffAt LI.{u} 𝓘(ℝ, F) n f (ULift.up x) ↔
      ContMDiffAt SI 𝓘(ℝ, F) n (f ∘ ULift.up) x := by
  rw [contMDiffAt_iff, contMDiffAt_iff, LI_range,
    show range SI = univ by simp [SI, modelWithCornersSelf_coe]]
  apply and_congr _ Iff.rfl
  constructor
  · intro h
    have hc : ContinuousAt (ULift.up : S → LS.{v}) x :=
      (Homeomorph.ulift.symm : S ≃ₜ LS.{v}).continuous.continuousAt
    exact h.comp hc
  · intro h
    have hc : ContinuousAt (ULift.down : LS.{v} → S) (ULift.up x) :=
      (Homeomorph.ulift : LS.{v} ≃ₜ S).continuous.continuousAt
    have hh := h.comp (f := (ULift.down : LS.{v} → S)) hc
    exact hh

private lemma liftTriv_apply (x y : S) (w : TangentSpace SI y) :
    (trivializationAt C4 (TangentSpace LI.{u}) (ULift.up x : LS.{v})
      (TotalSpace.mk' C4 (ULift.up y) w)).2 =
    (sphereTriv x (TotalSpace.mk' C4 y w)).2 := by
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply,
    LI_range, show range SI = univ by simp [SI, modelWithCornersSelf_coe]]
  rfl

private lemma metricInCoordinates_apply {H M : Type*} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (J : ModelWithCorners ℝ C4 H)
    [IsManifold J ∞ M] (x y : M)
    (hy : y ∈ (trivializationAt C4 (TangentSpace J) x).baseSet)
    (B : TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (w z : C4) :
    (ContinuousLinearMap.inCoordinates C4 (TangentSpace J)
      (C4 →L[ℝ] ℝ) (fun b => TangentSpace J b →L[ℝ] ℝ) x y x y B) w z =
      B ((trivializationAt C4 (TangentSpace J) x).symmL ℝ y w)
        ((trivializationAt C4 (TangentSpace J) x).symmL ℝ y z) := by
  have hh : y ∈ (trivializationAt (C4 →L[ℝ] ℝ)
      (fun b => TangentSpace J b →L[ℝ] ℝ) x).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hy, by simp⟩
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hh,
    hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ y _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

private def liftMetric : ContMDiffRiemannianMetric LI.{u} ∞ C4
    (TangentSpace LI.{u} : LS.{v} → Type) where
  inner x := roundInner x.down
  symm x := roundMetric.symm x.down
  pos x := roundMetric.pos x.down
  isVonNBounded x := roundMetric.isVonNBounded x.down
  contMDiff := by
    intro x
    apply (contMDiffAt_hom_bundle _).2
    refine ⟨contMDiffAt_id, ?_⟩
    cases x with
    | up x =>
      apply (lift_contMDiffAt _ x ∞).2
      have h := (contMDiffAt_hom_bundle _).1 (roundMetric.contMDiff x)
      apply h.2.congr_of_eventuallyEq
      let e := sphereTriv x
      let e' := trivializationAt C4 (TangentSpace LI.{u}) (ULift.up x : LS.{v})
      filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with y hy
      have hy' : (ULift.up y : LS.{v}) ∈ e'.baseSet := hy
      have hfor (w : C4) : e'.continuousLinearMapAt ℝ (ULift.up y) w =
          e.continuousLinearMapAt ℝ y w := by
        have h₁ := Trivialization.continuousLinearMapAt_apply_of_mem ℝ e' hy'
          (show TangentSpace LI.{u} (ULift.up y : LS.{v}) from w)
        have h₂ := Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy
          (show TangentSpace SI y from w)
        exact h₁.trans ((liftTriv_apply x y w).trans h₂.symm)
      have hback (w : C4) : e'.symmL ℝ (ULift.up y) w = e.symmL ℝ y w := by
        have hh := (hfor (e'.symmL ℝ (ULift.up y) w)).symm.trans
          (e'.continuousLinearMapAt_symmL hy' w)
        exact (e.symmL_continuousLinearMapAt hy _).symm.trans (congrArg (e.symmL ℝ y) hh)
      ext w z : 2
      change (ContinuousLinearMap.inCoordinates C4 (TangentSpace LI.{u})
          (C4 →L[ℝ] ℝ) (fun b => TangentSpace LI.{u} b →L[ℝ] ℝ)
          (ULift.up x : LS.{v}) (ULift.up y) (ULift.up x) (ULift.up y) (roundInner y)) w z =
        (ContinuousLinearMap.inCoordinates C4 (TangentSpace SI)
          (C4 →L[ℝ] ℝ) (fun b => TangentSpace SI b →L[ℝ] ℝ) x y x y (roundInner y)) w z
      refine (metricInCoordinates_apply LI (ULift.up x : LS.{v}) (ULift.up y)
        hy' (roundInner y) w z).trans ?_
      refine Eq.trans ?_ (metricInCoordinates_apply SI x y hy (roundInner y) w z).symm
      exact congrArg₂ (fun a b : C4 => roundInner y a b) (hback w) (hback z)

private def liftField (x : LS.{v}) : TangentSpace LI.{u} x := heightField x.down

set_option maxHeartbeats 700000 in
private lemma liftField_sobolev : IsSobolev LI.{u} (liftField.{u,v}) := by
  rintro ⟨x⟩ U hU i
  have hr : range SI = univ := by simp [SI, modelWithCornersSelf_coe]
  have hpatch : IsChartPatch SI x U := ⟨hU.1, hU.2.1, by rw [sphere_chart_target]; exact subset_univ _⟩
  obtain ⟨d, hd⟩ := heightField_sobolev x U hpatch i
  rw [LI_range, interior_univ, inter_univ]
  rw [hr, interior_univ, inter_univ] at hd
  refine ⟨d, ?_⟩
  convert hd using 1
  ext y
  exact congrArg (fun w : C4 => w i) (liftTriv_apply x ((extChartAt SI x).symm y) _)

private lemma liftChart_target (x : LS.{v}) :
    (extChartAt LI.{u} x).target = univ := by
  rw [extChartAt_target, LI_range, inter_univ]
  change (stereographic' 4 (-x.down)).target = univ
  exact stereographic'_target _

private lemma liftField_unit : IsAEUnitField LI.{u} (liftMetric.{u,v}) (liftField.{u,v}) := by
  rintro ⟨x⟩
  have h := heightField_ae_unit x
  rw [sphere_chart_target] at h
  rw [liftChart_target]
  exact h

private lemma lift_no_smooth
    (w : Field (M := LS.{v}) LI.{u})
    (hu : IsUnitField LI (liftMetric.{u,v}) w)
    (hs : ContMDiff LI (LI.prod 𝓘(ℝ, C4)) ∞ (fun x => TotalSpace.mk' C4 x (w x))) :
    False := by
  let q : Field (M := S) SI := fun x => w (ULift.up x)
  have hq : ContMDiff SI (SI.prod 𝓘(ℝ, C4)) ∞ (fun x => TotalSpace.mk' C4 x (q x)) := by
    intro x
    apply (contMDiffAt_totalSpace).2
    refine ⟨contMDiffAt_id, ?_⟩
    have h := (lift_contMDiffAt _ x ∞).1 ((contMDiffAt_totalSpace).1 (hs (ULift.up x))).2
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (liftTriv_apply x y (q y)).symm)
  apply hairy_ball (fun x => ambientD x (q x)) (ambient_field_smooth _ hq)
    _ (fun x => ambientD_tangent x _)
  intro x
  have hx := hu (ULift.up x)
  change ⟪ambientD x (q x), ambientD x (q x)⟫_ℝ = 1 at hx
  rw [real_inner_self_eq_norm_sq] at hx
  nlinarith [norm_nonneg (ambientD x (q x))]

private instance liftSimplyConnected : SimplyConnectedSpace LS.{v} :=
  Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace_iff.mpr sphere_simply_connected

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418506.main) := by
  intro h
  obtain ⟨w, hw, _⟩ := h 4 LH LS LI liftMetric (Or.inl LI_range)
    liftField liftField_sobolev liftField_unit
  exact lift_no_smooth (w 0) (hw 0).1 (hw 0).2
