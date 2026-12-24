import OMAStatements.S_mo_256728
import Mathlib

/-! The space of concordances of the boundary is homotopy equivalent to the fiber of the
restriction map from homeomorphisms of the manifold to homeomorphisms of its interior.
Ingredients: invariance of domain, the Edwards-Kirby local cut-off, a collar, the Alexander trick. -/

section
/-! Brouwer fixed point theorem and invariance of domain -/

namespace IoD
open Set Metric MeasureTheory Filter Topology Function
open scoped NNReal RealInnerProductSpace BigOperators

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L15-L66 (via LTS Wiki)
theorem determinant_integral_polynomial {m : ℕ}
    (A : Eucl m → Eucl m →L[ℝ] Eucl m) {K s : Set (Eucl m)}
    (hK : IsCompact K) (hsub : s ⊆ K) (hA : ContinuousOn A K) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t =
      ∫ x in s, (ContinuousLinearMap.id ℝ (Eucl m) + t • A x).det := by
  classical
  let B := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let M (x : Eucl m) := LinearMap.toMatrix B B (A x : Eucl m →ₗ[ℝ] Eucl m)
  let P (x : Eucl m) : Polynomial ℝ :=
    (1 + (Polynomial.X : Polynomial ℝ) • (M x).map Polynomial.C).det
  have hcM : ContinuousOn M K := by
    let forget : (Eucl m →L[ℝ] Eucl m) →ₗ[ℝ] (Eucl m →ₗ[ℝ] Eucl m) :=
      { toFun := fun f => (f : Eucl m →ₗ[ℝ] Eucl m)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L : (Eucl m →L[ℝ] Eucl m) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      (LinearMap.toMatrix B B).toLinearMap.comp forget
    exact L.continuous_of_finiteDimensional.comp_continuousOn hA
  have coeff (k : ℕ) : ContinuousOn (fun x => (P x).coeff k) K := by
    simp only [P, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    apply continuousOn_finsetSum
    intro I _
    exact (by fun_prop : Continuous (fun Z : Matrix (Fin m) (Fin m) ℝ =>
      (Z.submatrix (Subtype.val : I → Fin m) (Subtype.val : I → Fin m)).det)).comp_continuousOn hcM
  have degree (x : Eucl m) : (P x).natDegree < m + 1 := by
    apply Nat.lt_succ_of_le
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hempty : (Finset.univ : Finset (Fin m)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hk)
    simp [P, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, hempty]
  have eval (t : ℝ) (x : Eucl m) :
      (P x).eval t = (ContinuousLinearMap.id ℝ (Eucl m) + t • A x).det := by
    rw [← Polynomial.coe_evalRingHom]
    dsimp only [P]
    rw [RingHom.map_det]
    change _ = LinearMap.det (1 + t • (A x : Eucl m →ₗ[ℝ] Eucl m))
    rw [← LinearMap.det_toMatrix B]
    simp only [map_add, map_smul, LinearMap.toMatrix_one]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> exact mul_comm _ _
  refine ⟨∑ k ∈ Finset.range (m + 1),
    Polynomial.C (∫ x in s, (P x).coeff k) * Polynomial.X ^ k, fun t => ?_⟩
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [← eval, Polynomial.eval_eq_sum_range' (degree _) t]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  · intro k _
    apply Integrable.mul_const
    exact (ContinuousOn.integrableOn_compact hK (coeff k)).mono_set hsub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L68-L120 (via LTS Wiki)
theorem extend_zero_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {L : ℝ≥0} (hg : LipschitzOnWith L g (closedBall 0 1))
    (hzero : ∀ x, ‖x‖ = 1 → g x = 0) :
    ∃ f : E → E, LipschitzWith (2 * L) f ∧
      EqOn f g (closedBall 0 1) ∧ ∀ x, x ∉ ball 0 1 → f x = 0 := by
  classical
  let f (x : E) := if x ∈ closedBall (0 : E) 1 then g x else 0
  have same : EqOn f g (closedBall 0 1) := fun x hx => if_pos hx
  have outside : ∀ x, x ∉ ball (0 : E) 1 → f x = 0 := by
    intro x hx
    by_cases h : x ∈ closedBall (0 : E) 1
    · rw [same h]
      apply hzero
      simp only [mem_ball, mem_closedBall, dist_zero_right, not_lt] at *
      exact le_antisymm h hx
    · exact if_neg h
  have cross (x y : E) (hx : x ∈ closedBall (0 : E) 1)
      (hy : y ∉ closedBall (0 : E) 1) :
      dist (f x) (f y) ≤ ((2 * L : ℝ≥0) : ℝ) * dist x y := by
    have hy' : 1 < ‖y‖ := by simpa [not_le] using hy
    have hp : 0 < ‖y‖ := by linarith
    let z : E := ‖y‖⁻¹ • y
    have hz : ‖z‖ = 1 := by
      rw [show z = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hyz : dist y z = ‖y‖ - 1 := by
      rw [dist_eq_norm, show y - z = (1 - ‖y‖⁻¹) • y by simp [z, sub_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy'.le)),
        sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
    have hnormx : ‖x‖ ≤ 1 := by simpa using hx
    have hd : dist y z ≤ dist x y := by
      rw [hyz, dist_comm x y, dist_eq_norm]
      linarith only [norm_sub_norm_le y x, hnormx]
    have hz' : z ∈ closedBall (0 : E) 1 := by simp [hz]
    rw [same hx, show f y = 0 from if_neg hy, ← hzero z hz]
    calc
      _ ≤ (L : ℝ) * dist x z := hg.dist_le_mul x hx z hz'
      _ ≤ _ := by
        push_cast
        rw [mul_comm (2 : ℝ) (L : ℝ), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ L.2
        linarith only [dist_triangle x y z, hd]
  refine ⟨f, LipschitzWith.of_dist_le_mul fun x y => ?_, same, outside⟩
  by_cases hx : x ∈ closedBall (0 : E) 1
  · by_cases hy : y ∈ closedBall (0 : E) 1
    · rw [same hx, same hy]
      exact (hg.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (by push_cast; linarith only [L.2]) dist_nonneg)
    · exact cross x y hx hy
  · by_cases hy : y ∈ closedBall (0 : E) 1
    · simpa only [dist_comm] using cross y x hy hx
    · simp only [f, if_neg hx, if_neg hy, dist_self]
      positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L122-L243 (via LTS Wiki)
set_option maxHeartbeats 1500000 in
/-- N. V. Krylov's change-of-variables argument for the impossibility of a smooth
retraction of the closed unit ball onto its sphere. -/
theorem no_smooth_retraction {m : ℕ} (r : Eucl m → Eucl m)
    (hr : ∀ x ∈ closedBall (0 : Eucl m) 1, ContDiffAt ℝ 1 r x)
    (hnorm : ∀ x ∈ closedBall (0 : Eucl m) 1, ‖r x‖ = 1)
    (hfix : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  let E := Eucl m
  let K := closedBall (0 : E) 1
  let s := ball (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hs : MeasurableSet s := isOpen_ball.measurableSet
  have hsub : s ⊆ K := ball_subset_closedBall
  have zero_mem : (0 : E) ∈ K := by simp [K]
  have : Nontrivial E := nontrivial_of_ne (r 0) 0 (by
    intro he
    simpa [he] using hnorm 0 zero_mem)
  let g (x : E) := r x - x
  have hg (x : E) (hx : x ∈ K) : ContDiffAt ℝ 1 g x :=
    (hr x hx).sub contDiffAt_id
  obtain ⟨L, hL⟩ :=
    ContDiffOn.exists_lipschitzOnWith (fun x hx => (hg x hx).contDiffWithinAt)
      one_ne_zero (convex_closedBall (0 : E) 1) hK
  obtain ⟨f, hf, heq, hzero⟩ := extend_zero_ball hL (fun x hx => by simp [g, hfix x hx])
  let A := fderiv ℝ g
  let J := ContinuousLinearMap.id ℝ E
  have hA (x : E) (hx : x ∈ K) : ContinuousAt A x :=
    (hg x hx).continuousAt_fderiv one_ne_zero
  obtain ⟨p, hp⟩ := determinant_integral_polynomial A hK hsub
    (fun x hx => (hA x hx).continuousWithinAt)
  have hdet : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < (J + t • A x).det := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hc : ContinuousAt (fun z : ℝ × E => (J + z.1 • A z.2).det) (0, x) := by
      exact ContinuousLinearMap.continuous_det.continuousAt.comp
        (continuousAt_const.add (continuousAt_fst.smul ((hA x hx).comp continuousAt_snd)))
    exact continuousAt_const.eventually_lt hc (by simp [J, ContinuousLinearMap.det])
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * ((2 * L : ℝ≥0) : ℝ) < 1 := by
    apply (show ContinuousAt (fun t : ℝ => ‖t‖ * ((2 * L : ℝ≥0) : ℝ)) 0 by fun_prop).eventually_lt
      continuousAt_const
    simp
  have hvolume : ∀ᶠ t : ℝ in 𝓝 0, p.eval t = (volume : Measure E).real s := by
    filter_upwards [hdet, hsmall] with t ht ht'
    let φ (x : E) := x + t • f x
    let C : ℝ≥0 := ‖t‖₊ * (2 * L)
    let e := ContinuousLinearEquiv.refl ℝ E
    have hC : C < 1 := ht'
    have happrox : ApproximatesLinearOn φ (e : E →L[ℝ] E) univ C := by
      intro x _ y _
      change ‖x + t • f x - (y + t • f y) - (x - y)‖ ≤ (C : ℝ) * ‖x - y‖
      rw [show x + t • f x - (y + t • f y) - (x - y) = t • (f x - f y) by rw [smul_sub]; abel,
        norm_smul]
      simpa only [C, NNReal.coe_mul, coe_nnnorm, mul_assoc] using
        mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hf x y) (norm_nonneg t)
    have hthreshold : C < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
      change C < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rwa [ContinuousLinearMap.nnnorm_id, inv_one]
    have hinj : Injective φ := Set.injOn_univ.mp (happrox.injOn (Or.inr hthreshold))
    have hsurj : Surjective φ := happrox.surjective (Or.inr hthreshold)
    have hφout (x : E) (hx : x ∉ s) : φ x = x := by simp [φ, hzero x hx]
    have image : φ '' s = s := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        by_contra hb
        have he : φ x = x := hinj (hφout (φ x) hb)
        exact hb (by rwa [he])
      · intro x hx
        obtain ⟨y, hy⟩ := hsurj x
        refine ⟨y, ?_, hy⟩
        by_contra hb
        rw [hφout y hb] at hy
        exact hb (hy ▸ hx)
    have hder (x : E) (hx : x ∈ s) : HasFDerivWithinAt φ (J + t • A x) s x := by
      apply HasFDerivAt.hasFDerivWithinAt
      apply ((hasFDerivAt_id x).add
        (((hg x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [φ, heq (hsub hy), id_eq, Pi.smul_apply, Pi.add_apply]
    have hchange :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hs hder hinj.injOn
        (fun _ : E => (1 : ℝ))
    rw [image] at hchange
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at hchange
    rw [hp t, hchange]
    exact setIntegral_congr_fun hs fun x hx => (abs_of_pos (ht x (hsub hx))).symm
  obtain ⟨ε, hε, hεvol⟩ := Metric.eventually_nhds_iff_ball.mp hvolume
  -- The change-of-variables identity near zero determines the whole polynomial.
  have poly : p = Polynomial.C ((volume : Measure E).real s) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite hε).mono fun t ht => ?_
    change p.eval t = (Polynomial.C ((volume : Measure E).real s)).eval t
    rw [Polynomial.eval_C]
    exact hεvol t (by simpa [mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2)
  have hsing (x : E) (hx : x ∈ s) : (J + (1 : ℝ) • A x).det = 0 := by
    have dr := ((hr x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hder : J + (1 : ℝ) • A x = fderiv ℝ r x := by
      have h := (dr.sub (hasFDerivAt_id x)).fderiv
      rw [one_smul, show A x = fderiv ℝ r x - J from h]
      abel
    rw [hder]
    have hfconst : (fun _ : E => (1 : ℝ)) =ᶠ[𝓝 x] fun y => ‖r y‖ ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp [hnorm y (hsub hy)]
    have hz := (dr.norm_sq.congr_of_eventuallyEq hfconst).unique
      (hasFDerivAt_const (1 : ℝ) x)
    change LinearMap.det (fderiv ℝ r x : E →ₗ[ℝ] E) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    simp only [ne_eq, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj (r x)
    have he := congrArg (fun l : E →L[ℝ] ℝ => l v) hz
    change (fderiv ℝ r x) v = r x at hv
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hv,
      hnorm x (hsub hx)] at he
  have hzero' : p.eval 1 = 0 := by
    rw [hp]
    calc
      _ = ∫ _ in s, (0 : ℝ) := setIntegral_congr_fun hs hsing
      _ = 0 := integral_zero _ _
  rw [poly, Polynomial.eval_C] at hzero'
  exact (ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume (0 : E) zero_lt_one))
    measure_ball_lt_top.ne).ne' hzero'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L245-L317 (via LTS Wiki)
set_option maxHeartbeats 1500000 in
theorem fixedPoint_unit_ball {m : ℕ} (f : Eucl m → Eucl m) (hf : Continuous f)
    (hbound : ∀ x ∈ closedBall (0 : Eucl m) 1, ‖f x‖ ≤ 1) :
    ∃ x, f x = x := by
  by_contra! hn
  let E := Eucl m
  let K := closedBall (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hnK : K.Nonempty := ⟨0, by simp [K]⟩
  have cd : Continuous (fun x => dist (f x) x) := hf.dist continuous_id
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hnK cd.continuousOn
  let δ := dist (f x₀) x₀
  have hδ : 0 < δ := dist_pos.mpr (hn x₀)
  let ε := min (δ / 4) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε₁ : ε ≤ 1 / 2 := min_le_right _ _
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  let f₀ (x : E) := (1 - ε) • f x
  have hf₀ : Continuous f₀ := by unfold f₀; fun_prop
  obtain ⟨g, hg, hclose, _⟩ := hf₀.exists_contDiff_approx 1
    (ε := fun _ => ε / 2) continuous_const (fun _ => by positivity)
  have hgNorm (x : E) (hx : x ∈ K) : ‖g x‖ ≤ 1 - ε / 2 := by
    have d := (hclose x).le
    rw [dist_eq_norm] at d
    have hfx : ‖f₀ x‖ ≤ 1 - ε := by
      rw [show ‖f₀ x‖ = (1 - ε) * ‖f x‖ by
        simp only [f₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound x hx) (by linarith : 0 ≤ 1 - ε)
    calc
      ‖g x‖ = ‖g x - f₀ x + f₀ x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - f₀ x‖ + ‖f₀ x‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [d, hfx]
  have hgNe (x : E) (hx : x ∈ K) : g x ≠ x := by
    have step : dist (f₀ x) (f x) ≤ ε := by
      rw [dist_eq_norm, show f₀ x - f x = (-ε) • f x by
        change (1 - ε) • f x - f x = (-ε) • f x
        rw [sub_smul, one_smul, neg_smul]
        abel, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hε]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound x hx) hε.le
    have close := dist_triangle (g x) (f₀ x) (f x)
    intro eq
    rw [eq, dist_comm x (f x)] at close
    have hcl := hclose x
    rw [eq] at hcl
    have hle : δ ≤ dist (f x) x := hmin hx
    linarith only [hcl, step, close, hle, hεδ, hδ]
  let bump : ContDiffBump (0 : E) := ⟨1 - ε / 2, 1, by linarith, by linarith⟩
  let v (x : E) := x - bump x • g x
  have hv : ContDiff ℝ 1 v := contDiff_id.sub (bump.contDiff.smul hg)
  have hne (x : E) (hx : x ∈ K) : v x ≠ 0 := by
    by_cases h : x ∈ closedBall (0 : E) bump.rIn
    · change x - bump x • g x ≠ 0
      rw [bump.one_of_mem_closedBall h, one_smul]
      exact sub_ne_zero.mpr (hgNe x hx).symm
    · have hlt : 1 - ε / 2 < ‖x‖ := by simpa [bump, not_le] using h
      have hb : ‖bump x • g x‖ ≤ 1 - ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
        calc
          _ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right bump.le_one (norm_nonneg _)
          _ ≤ _ := by simpa using hgNorm x hx
      exact sub_ne_zero.mpr fun eq => (hlt.not_ge (eq ▸ hb))
  let r (x : E) := ‖v x‖⁻¹ • v x
  apply no_smooth_retraction r
  · intro x hx
    exact (((contDiffAt_norm ℝ (hne x hx)).comp x hv.contDiffAt).inv
      (norm_ne_zero_iff.mpr (hne x hx))).smul hv.contDiffAt
  · intro x hx
    have hp := norm_pos_iff.mpr (hne x hx)
    simp only [r, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  · intro x hx
    have hz : bump x = 0 := bump.zero_of_le_dist (by simp [bump, hx])
    simp [r, v, hz, hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2.R1.lean#L45-L68 (via LTS Wiki)
theorem radial_push {n : ℕ} (c y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hy : y ≠ c) :
    ‖(c + max (ε / ‖y - c‖) 1 • (y - c)) - y‖ ≤ ε ∧
      ((c + max (ε / ‖y - c‖) 1 • (y - c)) = y ∧ ε ≤ ‖y - c‖ ∨
        (c + max (ε / ‖y - c‖) 1 • (y - c)) ∈ sphere c ε) := by
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  by_cases h : ε ≤ ‖y - c‖
  · have hm : max (ε / ‖y - c‖) 1 = 1 := max_eq_right ((div_le_one hn).2 h)
    have e : c + (y - c) = y := by abel
    rw [hm, one_smul, e, sub_self, norm_zero]
    exact ⟨hε.le, Or.inl ⟨rfl, h⟩⟩
  · have h : ‖y - c‖ < ε := not_le.1 h
    have h1 : 1 ≤ ε / ‖y - c‖ := (one_le_div hn).2 h.le
    have hm : max (ε / ‖y - c‖) 1 = ε / ‖y - c‖ := max_eq_left h1
    rw [hm]
    have e1 : c + (ε / ‖y - c‖) • (y - c) - y = (ε / ‖y - c‖ - 1) • (y - c) := by
      rw [sub_smul, one_smul]; abel
    have e2 : c + (ε / ‖y - c‖) • (y - c) - c = (ε / ‖y - c‖) • (y - c) := by abel
    refine ⟨?_, Or.inr ?_⟩
    · rw [e1, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul,
        div_mul_cancel₀ _ hn.ne', one_mul]
      linarith
    · rw [mem_sphere, dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2.R1.lean#L73-L236 (via LTS Wiki)
theorem center_mem_interior {n : ℕ} [NeZero n]
    (hB : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
        ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x)
    (hA : ∀ (K : Set (EuclideanSpace ℝ (Fin n)))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsCompact K → Continuous G → ∀ η : ℝ, 0 < η →
        ∃ G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Differentiable ℝ G' ∧ ∀ y ∈ K, ‖G' y - G y‖ < η)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1)) :
    f 0 ∈ interior (f '' closedBall 0 1) := by
  classical
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
    infer_instance
  have hBc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_closedBall 0 1
  have hSc : IsCompact (f '' closedBall 0 1) := hBc.image_of_continuousOn hf
  -- Step 1: a continuous global extension `G` of the inverse of `f`.
  obtain ⟨G, hG⟩ : ∃ G : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)),
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, G (f x) = x := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.1 hBc
    let e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ (f '' closedBall 0 1) :=
      hinj.bijOn_image.equiv f
    have he : Continuous e := Continuous.subtype_mk hf.domRestrict _
    let h := he.homeoOfEquivCompactToT2
    let inv : C(f '' closedBall 0 1, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun y => ((h.symm y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)), continuous_subtype_val.comp h.symm.continuous⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hSc.isClosed inv
    refine ⟨g, fun x hx => ?_⟩
    have h1 : g (f x) = inv ⟨f x, mem_image_of_mem f hx⟩ := by
      rw [← hg]; rfl
    rw [h1]
    have h2 : h ⟨x, hx⟩ = ⟨f x, mem_image_of_mem f hx⟩ := Subtype.ext rfl
    show ((h.symm ⟨f x, mem_image_of_mem f hx⟩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = x
    rw [← h2, h.symm_apply_apply]
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_closedBall_self zero_le_one
  have hpS : f 0 ∈ f '' closedBall 0 1 := mem_image_of_mem f h0B
  by_contra hint
  -- Step 2: a compact neighbourhood `K` of the image and uniform continuity of `G` on it.
  obtain ⟨R0, hR0⟩ := hSc.isBounded.subset_closedBall (f 0)
  have hR0nn : 0 ≤ R0 := by
    have := hR0 hpS
    rwa [mem_closedBall, dist_self] at this
  have hKc : IsCompact (closedBall (f 0) (R0 + 2)) := isCompact_closedBall _ _
  have hSK : f '' closedBall 0 1 ⊆ closedBall (f 0) (R0 + 2) :=
    hR0.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨δ0, hδ0, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous G.continuous.continuousOn) (1 / 3) (by norm_num)
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ0 ∧ ε ≤ 1 :=
    ⟨min (δ0 / 2) 1, lt_min (by linarith) one_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  -- Step 3: `G` is bounded away from zero on the part of the image away from `f 0`.
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ f '' closedBall 0 1, ε / 2 ≤ dist y (f 0) → δ ≤ ‖G y‖ := by
    have hTc : IsCompact (f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}) :=
      hSc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have hTnz : ∀ y ∈ f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}, 0 < ‖G y‖ := by
      rintro y ⟨⟨x, hx, rfl⟩, hy⟩
      rw [norm_pos_iff, hG x hx]
      rintro rfl
      have hy' : ε / 2 ≤ dist (f 0) (f 0) := hy
      rw [dist_self] at hy'
      linarith
    rcases (f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}).eq_empty_or_nonempty with hT | hT
    · refine ⟨1, one_pos, fun y hy hyp => ?_⟩
      have hmem : y ∈ f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)} := ⟨hy, hyp⟩
      rw [hT] at hmem
      exact absurd hmem (by simp)
    · obtain ⟨y0, hy0, hmin⟩ :=
        hTc.exists_isMinOn hT (continuous_norm.comp G.continuous).continuousOn
      exact ⟨‖G y0‖, hTnz y0 hy0, fun y hy hyp => hmin ⟨hy, hyp⟩⟩
  -- Step 4: a point `c` close to `f 0` that is not in the image.
  obtain ⟨c, hc, hcS⟩ : ∃ c ∈ ball (f 0) (ε / 2), c ∉ f '' closedBall 0 1 := by
    by_contra hcon
    have hsub : ball (f 0) (ε / 2) ⊆ f '' closedBall 0 1 := fun z hz =>
      by_contra fun h => hcon ⟨z, hz, h⟩
    exact hint (mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (ball_mem_nhds _ (half_pos hε)) hsub))
  have hcS' : ∀ y ∈ f '' closedBall 0 1, y ≠ c := fun y hy h => hcS (h ▸ hy)
  have hcd : dist c (f 0) < ε / 2 := hc
  -- Step 5: a differentiable approximation `G1` of `G` and a small shift `a`.
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η ≤ δ ∧ 3 * η ≤ 1 :=
    ⟨min δ 1 / 3, div_pos (lt_min hδ one_pos) (by norm_num),
      by linarith [min_le_left δ 1], by linarith [min_le_right δ 1]⟩
  obtain ⟨G1, hG1d, hG1⟩ := hA _ G hKc G.continuous η hη
  obtain ⟨a, ha, haS⟩ : ∃ a ∈ ball (0 : EuclideanSpace ℝ (Fin n)) η, a ∉ G1 '' sphere c ε := by
    by_contra hcon
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) η ⊆ G1 '' sphere c ε := fun z hz =>
      by_contra fun h => hcon ⟨z, hz, h⟩
    have h0 : volume (G1 '' sphere c ε) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        hG1d.differentiableOn (Measure.addHaar_sphere volume c ε)
    have hpos := measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) hη
    have hle := measure_mono (μ := volume)
      hsub
    rw [h0] at hle
    exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
  have hanorm : ‖a‖ < η := mem_ball_zero_iff.1 ha
  -- Step 6: the radial push-out and the Brouwer map.
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => c + max (ε / ‖y - c‖) 1 • (y - c)
  have hΦc : ContinuousOn Φ {y | y ≠ c} := by
    have hm : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => max (ε / ‖y - c‖) 1)
        {y | y ≠ c} := by
      have hdv : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => ε / ‖y - c‖) {y | y ≠ c} := by
        apply continuousOn_const.div
          (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
        intro y hy
        exact norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
      exact (continuous_id.max continuous_const).comp_continuousOn hdv
    have hs : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => y - c) {y | y ≠ c} :=
      (continuous_id.sub continuous_const).continuousOn
    exact continuousOn_const.add (hm.smul hs)
  have hΦ : ∀ y ∈ f '' closedBall 0 1,
      ‖Φ y - y‖ ≤ ε ∧ (Φ y = y ∧ ε ≤ ‖y - c‖ ∨ Φ y ∈ sphere c ε) :=
    fun y hy => radial_push c y ε hε (hcS' y hy)
  have hΦK : ∀ y ∈ f '' closedBall 0 1, Φ y ∈ closedBall (f 0) (R0 + 2) := by
    intro y hy
    rcases (hΦ y hy).2 with ⟨h1, _⟩ | h1
    · rw [h1]; exact hSK hy
    · rw [mem_closedBall]
      have h2 : dist (Φ y) c = ε := h1
      calc dist (Φ y) (f 0) ≤ dist (Φ y) c + dist c (f 0) := dist_triangle _ _ _
        _ ≤ R0 + 2 := by linarith
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x - (G1 (Φ (f x)) - a)
  have hgc : ContinuousOn g (closedBall 0 1) := by
    apply continuousOn_id.sub
    apply ContinuousOn.sub _ continuousOn_const
    exact hG1d.continuous.comp_continuousOn
      (hΦc.comp hf (fun x hx => hcS' (f x) (mem_image_of_mem f hx)))
  have hgB : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    have hfx : f x ∈ f '' closedBall 0 1 := mem_image_of_mem f hx
    have hd : dist (f x) (Φ (f x)) < δ0 := by
      rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hΦ _ hfx).1 hεδ
    have h1 := hUC (f x) (hSK hfx) (Φ (f x)) (hΦK _ hfx) hd
    rw [hG x hx, dist_eq_norm] at h1
    have h2 := hG1 (Φ (f x)) (hΦK _ hfx)
    have e : g x = (x - G (Φ (f x))) - (G1 (Φ (f x)) - G (Φ (f x))) + a := by
      simp only [g]; abel
    rw [mem_closedBall, dist_zero_right, e]
    have h3 := norm_add_le ((x - G (Φ (f x))) - (G1 (Φ (f x)) - G (Φ (f x)))) a
    have h4 := norm_sub_le (x - G (Φ (f x))) (G1 (Φ (f x)) - G (Φ (f x)))
    linarith
  -- Step 7: Brouwer's fixed point gives a forbidden zero.
  obtain ⟨x0, hx0, hfix⟩ := hB g hgc hgB
  have hw : G1 (Φ (f x0)) - a = 0 := sub_eq_self.1 hfix
  have hzero : G1 (Φ (f x0)) = a := sub_eq_zero.1 hw
  have hfx0 : f x0 ∈ f '' closedBall 0 1 := mem_image_of_mem f hx0
  rcases (hΦ _ hfx0).2 with ⟨h1, h2⟩ | h1
  · rw [h1] at hzero
    have hfar : ε / 2 ≤ dist (f x0) (f 0) := by
      have h3 := dist_triangle (f x0) (f 0) c
      rw [dist_eq_norm (f x0) c, dist_comm (f 0) c] at h3
      linarith
    have hlow := hδG (f x0) hfx0 hfar
    have h4 := hG1 (f x0) (hSK hfx0)
    rw [hzero] at h4
    have h5 := norm_sub_le a (a - G (f x0))
    rw [sub_sub_cancel] at h5
    linarith
  · exact haS ⟨_, h1, hzero⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2.R1.lean#L239-L278 (via LTS Wiki)
theorem invariance_of_domain {n : ℕ} [NeZero n]
    (hB : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
        ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x)
    (hA : ∀ (K : Set (EuclideanSpace ℝ (Fin n)))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsCompact K → Continuous G → ∀ η : ℝ, 0 < η →
        ∃ G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Differentiable ℝ G' ∧ ∀ y ∈ K, ‖G' y - G y‖ < η)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hρ : 0 < r / 2 := half_pos hr
  have hcl : closedBall x (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  let A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => x + (r / 2) • z
  have hAm : MapsTo A (closedBall 0 1) (closedBall x (r / 2)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have e : x + (r / 2) • z - x = (r / 2) • z := by abel
    rw [mem_closedBall, dist_zero_right] at hz
    simp only [A]
    rw [e, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le hz
  have hAc : Continuous A := by fun_prop
  have hf' : ContinuousOn (f ∘ A) (closedBall 0 1) := (hf.mono hcl).comp hAc.continuousOn hAm
  have hinj' : InjOn (f ∘ A) (closedBall 0 1) := by
    intro z hz w hw h
    have h1 : A z = A w := hinj (hcl (hAm hz)) (hcl (hAm hw)) h
    have h2 : (r / 2) • z = (r / 2) • w := add_left_cancel h1
    exact smul_right_injective (EuclideanSpace ℝ (Fin n)) hρ.ne' h2
  have hk := center_mem_interior hB hA (f ∘ A) hf' hinj'
  have hA0 : (f ∘ A) 0 = f x := by simp [A]
  rw [hA0] at hk
  have hsub : (f ∘ A) '' closedBall 0 1 ⊆ f '' U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A z, hcl (hAm hz), rfl⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hk) hsub

/-- Brouwer invariance of domain in `ℝⁿ`. -/
theorem iod {n : ℕ} [NeZero n] (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  refine invariance_of_domain ?_ ?_ U f hU hf hinj
  · intro g hg hm
    have hK : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := isClosed_closedBall
    obtain ⟨g', hg'⟩ := ContinuousMap.exists_restrict_eq hK
      (⟨_, hg.domRestrict⟩ : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, EuclideanSpace ℝ (Fin n)))
    have h1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g' x = g x := fun x hx =>
      DFunLike.congr_fun hg' ⟨x, hx⟩
    let ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => (max 1 ‖x‖)⁻¹ • x
    have hρc : Continuous ρ := by
      refine Continuous.smul (Continuous.inv₀ (continuous_const.max continuous_norm) ?_) continuous_id
      intro x
      exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    have hρm : ∀ x, ρ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro x
      have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
        inv_mul_le_iff₀ hp, mul_one]
      exact le_max_right _ _
    have hρi : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ρ x = x := by
      intro x hx
      have : max 1 ‖x‖ = 1 := max_eq_left (mem_closedBall_zero_iff.1 hx)
      simp only [ρ, this, inv_one, one_smul]
    obtain ⟨x, hx⟩ := fixedPoint_unit_ball (fun x => g' (ρ x)) (g'.continuous.comp hρc) (by
      intro x _
      simp only [h1 _ (hρm x)]
      exact mem_closedBall_zero_iff.1 (hm (hρm x)))
    have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [← hx]
      simp only [h1 _ (hρm x)]
      exact hm (hρm x)
    refine ⟨x, hxB, ?_⟩
    have := hx
    simp only [hρi x hxB, h1 x hxB] at this
    exact this
  · intro K G _ hG η hη
    obtain ⟨g, hg, hclose, _⟩ := hG.exists_contDiff_approx 1
      (ε := fun _ => η) continuous_const (fun _ => hη)
    exact ⟨g, hg.differentiable (by norm_num), fun y _ => by
      rw [← dist_eq_norm]; exact hclose y⟩

end IoD
end

section
/-! The realization of the singular complex preserves homotopy equivalences. -/

namespace RealSing
open CategoryTheory Simplicial Opposite unitInterval

noncomputable def cell {Y : TopCat.{0}} {n : ℕ} (b : C(stdSimplex ℝ (Fin (n+1)), Y)) :
    C(stdSimplex ℝ (Fin (n+1)), SSet.toTop.obj (TopCat.toSSet.obj Y)) :=
  TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((sSetTopAdj.unit.app (TopCat.toSSet.obj Y)).app (op ⦋n⦌)
    ((Y.toSSetObjEquiv (op ⦋n⦌)).symm b))

lemma cell_map {Y : TopCat.{0}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (b : C(stdSimplex ℝ (Fin (n+1)), Y))
    (x : stdSimplex ℝ (Fin (m+1))) :
    cell (b.comp ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩) x = cell b (stdSimplex.map f x) := by
  have h2 := NatTrans.naturality_apply (sSetTopAdj.unit.app (TopCat.toSSet.obj Y)) f.op
    ((Y.toSSetObjEquiv (op ⦋n⦌)).symm b)
  have h3 := TopCat.toSSetObjEquiv_naturality_apply f
    ((sSetTopAdj.unit.app (TopCat.toSSet.obj Y)).app (op ⦋n⦌)
    ((Y.toSSetObjEquiv (op ⦋n⦌)).symm b)) x
  refine Eq.trans ?_ h3
  exact congrArg (fun z => TopCat.toSSetObjEquiv _ (op ⦋m⦌) z x) h2

/-- naturality of cells in the space -/
lemma map_cell {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (b : C(stdSimplex ℝ (Fin (n+1)), X))
    (x : stdSimplex ℝ (Fin (n+1))) :
    (SSet.toTop.map (TopCat.toSSet.map f)).hom (cell b x) = cell (f.hom.comp b) x := by
  have h := NatTrans.congr_app (sSetTopAdj.unit.naturality (TopCat.toSSet.map f)) (op ⦋n⦌)
  have h' := congrArg (fun g => TopCat.toSSetObjEquiv _ (op ⦋n⦌)
    (g ((X.toSSetObjEquiv (op ⦋n⦌)).symm b)) x) h
  exact h'.symm

/-- maps out of the realization from compatible families of cells -/
lemma exists_glue {X : TopCat.{0}} {Z : Type} [TopologicalSpace Z]
    (φ : ∀ n : ℕ, C(stdSimplex ℝ (Fin (n+1)), X) → C(stdSimplex ℝ (Fin (n+1)), Z))
    (hφ : ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (b : C(stdSimplex ℝ (Fin (n+1)), X)) (x),
      φ m (b.comp ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩) x = φ n b (stdSimplex.map f x)) :
    ∃ g : C(SSet.toTop.obj (TopCat.toSSet.obj X), Z), ∀ n b x, g (cell (n := n) b x) = φ n b x := by
  let Z' : TopCat.{0} := TopCat.of Z
  let η : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj Z' :=
    { app := fun k => ↾fun s => (Z'.toSSetObjEquiv k).symm (φ k.unop.len (X.toSSetObjEquiv k s))
      naturality := by
        intro k l f
        ext s
        apply (Z'.toSSetObjEquiv l).injective
        ext x
        obtain ⟨k⟩ := k
        obtain ⟨l⟩ := l
        induction k using SimplexCategory.rec with | _ n => ?_
        induction l using SimplexCategory.rec with | _ m => ?_
        exact hφ m n f.unop (X.toSSetObjEquiv (op ⦋n⦌) s) x }
  refine ⟨((sSetTopAdj.homEquiv _ Z').symm η).hom, fun n b x => ?_⟩
  have h1 : sSetTopAdj.homEquiv _ Z' ((sSetTopAdj.homEquiv _ Z').symm η) = η :=
    Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at h1
  have h2 := congrArg (fun g : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj Z' =>
    TopCat.toSSetObjEquiv Z' (op ⦋n⦌) (g.app (op ⦋n⦌) ((X.toSSetObjEquiv (op ⦋n⦌)).symm b)) x) h1
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rfl

/-- two maps agreeing on cells are equal -/
lemma ext_cell {X : TopCat.{0}} {Z : Type} [TopologicalSpace Z]
    (g g' : C(SSet.toTop.obj (TopCat.toSSet.obj X), Z))
    (h : ∀ (n : ℕ) (b : C(stdSimplex ℝ (Fin (n+1)), X)) x, g (cell b x) = g' (cell b x)) : g = g' := by
  have : TopCat.ofHom (Y := Z) g = TopCat.ofHom g' := by
    apply (sSetTopAdj.homEquiv _ _).injective
    ext ⟨k⟩ s
    induction k using SimplexCategory.rec with | _ n => ?_
    apply (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).injective
    ext x
    exact h n ((X.toSSetObjEquiv (op ⦋n⦌)) s) x
  exact congrArg TopCat.Hom.hom this

/-- the doubled function -/
def dblFun {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (i : Fin (2*m+1+1)) : Fin (2*n+1+1) :=
  if h : i.1 < m + 1 then ⟨(g ⟨i.1, h⟩).1, by have := (g ⟨i.1, h⟩).2; omega⟩
  else ⟨(g ⟨i.1 - (m+1), by omega⟩).1 + (n+1), by have := (g ⟨i.1 - (m+1), by omega⟩).2; omega⟩

lemma dblFun_mono {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (hg : Monotone g) : Monotone (dblFun g) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  unfold dblFun
  split_ifs with h1 h2 h2
  · exact hg (show (⟨i.1, h1⟩ : Fin (m+1)) ≤ ⟨j.1, h2⟩ from hij')
  · have := (g ⟨i.1, h1⟩).2
    rw [Fin.le_def]; dsimp only; omega
  · omega
  · have := hg (show (⟨i.1 - (m+1), by omega⟩ : Fin (m+1)) ≤ ⟨j.1 - (m+1), by omega⟩ from by
      rw [Fin.le_def]; dsimp only; omega)
    rw [Fin.le_def] at this ⊢; dsimp only; omega

def inl {n : ℕ} (i : Fin (n+1)) : Fin (2*n+1+1) := ⟨i.1, by omega⟩
def inr {n : ℕ} (i : Fin (n+1)) : Fin (2*n+1+1) := ⟨i.1 + (n+1), by omega⟩

lemma dbl_inl {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (i : Fin (m+1)) :
    dblFun g (inl i) = inl (g i) := by
  apply Fin.ext
  have h : (inl i).1 < m + 1 := i.2
  unfold dblFun
  rw [dif_pos h]; rfl

lemma dbl_inr {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (i : Fin (m+1)) :
    dblFun g (inr i) = inr (g i) := by
  apply Fin.ext
  have h : ¬ (inr i).1 < m + 1 := by unfold inr; dsimp only; omega
  unfold dblFun
  rw [dif_neg h]
  have : (⟨(inr i).1 - (m+1), by unfold inr; dsimp only; omega⟩ : Fin (m+1)) = i := by
    apply Fin.ext; unfold inr; dsimp only; omega
  simp only [this]; rfl

lemma sum_split {n : ℕ} {A : Type*} [AddCommMonoid A] (w : Fin (2*n+1+1) → A) :
    ∑ i, w i = ∑ i, w (inl i) + ∑ i, w (inr i) := by
  have e : 2*n+1+1 = (n+1)+(n+1) := by omega
  rw [← (finCongr e).symm.sum_comp, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg w (Fin.ext ?_)
  simp [inr]; try omega

variable {n : ℕ}

/-- first plus second half -/
noncomputable def addHalf (w : stdSimplex ℝ (Fin (2*n+1+1))) : stdSimplex ℝ (Fin (n+1)) :=
  ⟨fun i => w (inl i) + w (inr i), fun i => add_nonneg (w.2.1 _) (w.2.1 _), by
    rw [Finset.sum_add_distrib, ← sum_split (fun i => w i)]; exact w.2.2⟩

/-- mass of the second half -/
noncomputable def massR (w : stdSimplex ℝ (Fin (2*n+1+1))) : I :=
  ⟨∑ i, w (inr i), Finset.sum_nonneg fun i _ => w.2.1 _, by
    have h := sum_split (fun i => w i)
    have h1 : ∑ i, w i = 1 := w.2.2
    have h2 : 0 ≤ ∑ i : Fin (n+1), w (inl i) := Finset.sum_nonneg fun i _ => w.2.1 _
    linarith⟩

lemma continuous_coe_apply {ι : Type*} [Fintype ι] (i : ι) :
    Continuous fun w : stdSimplex ℝ ι => w i :=
  (continuous_apply i).comp continuous_subtype_val

lemma continuous_addHalf : Continuous (addHalf (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_coe_apply _).add (continuous_coe_apply _)) _

lemma continuous_massR : Continuous (massR (n := n)) :=
  Continuous.subtype_mk (continuous_finsetSum _ fun i _ => continuous_coe_apply _) _

lemma sum_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (g : ι → κ) (w : stdSimplex ℝ ι) (k : κ) :
    stdSimplex.map g w k = ∑ i, (if g i = k then w i else 0) := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

lemma inl_inj {i j : Fin (n+1)} : inl i = inl j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext; have := congrArg Fin.val h; exact this
  · rintro rfl; rfl
lemma inr_inj {i j : Fin (n+1)} : inr i = inr j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext; have := congrArg Fin.val h; unfold inr at this; dsimp only at this; omega
  · rintro rfl; rfl
lemma inl_ne_inr (i j : Fin (n+1)) : inl i ≠ inr j := by
  intro h; have := congrArg Fin.val h; unfold inl inr at this; dsimp only at this; omega

lemma addHalf_map {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (w : stdSimplex ℝ (Fin (2*m+1+1))) :
    addHalf (stdSimplex.map (dblFun g) w) = stdSimplex.map g (addHalf w) := by
  apply stdSimplex.ext
  ext k
  show stdSimplex.map (dblFun g) w (inl k) + stdSimplex.map (dblFun g) w (inr k) = _
  rw [sum_map, sum_map, sum_map, sum_split, sum_split]
  simp only [dbl_inl, dbl_inr, inl_inj, inr_inj, inl_ne_inr, (inl_ne_inr _ _).symm, if_false,
    Finset.sum_const_zero, add_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · simp

lemma massR_map {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (w : stdSimplex ℝ (Fin (2*m+1+1))) :
    massR (stdSimplex.map (dblFun g) w) = massR w := by
  apply Subtype.ext
  show ∑ k, stdSimplex.map (dblFun g) w (inr k) = ∑ i, w (inr i)
  simp only [sum_map, sum_split (n := m), dbl_inl, dbl_inr, inr_inj, inl_ne_inr, if_false,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- the point `((1-t) x, t x)` of the doubled simplex -/
noncomputable def spread (x : stdSimplex ℝ (Fin (n+1))) (t : I) : stdSimplex ℝ (Fin (2*n+1+1)) :=
  ⟨fun i => if h : i.1 < n + 1 then (1 - t.1) * x ⟨i.1, h⟩ else t.1 * x ⟨i.1 - (n+1), by omega⟩, by
    constructor
    · intro i; dsimp only; split_ifs
      · exact mul_nonneg (by linarith [t.2.2]) (x.2.1 _)
      · exact mul_nonneg t.2.1 (x.2.1 _)
    · rw [sum_split]
      have h1 : ∀ i : Fin (n+1), (inl i).1 < n + 1 := fun i => i.2
      have h2 : ∀ i : Fin (n+1), ¬ (inr i).1 < n + 1 := fun i => by unfold inr; dsimp only; omega
      have h3 : ∀ i : Fin (n+1), (⟨(inr i).1 - (n+1), by unfold inr; dsimp only; omega⟩ : Fin (n+1)) = i :=
        fun i => by apply Fin.ext; unfold inr; dsimp only; omega
      have h4 : ∀ i : Fin (n+1), (⟨(inl i).1, h1 i⟩ : Fin (n+1)) = i := fun i => rfl
      have e : ∑ i, x i = 1 := x.2.2
      simp only [h1, h2, h3, h4, dite_true, dite_false]
      rw [← Finset.mul_sum, ← Finset.mul_sum, e]; ring⟩

lemma spread_inl (x : stdSimplex ℝ (Fin (n+1))) (t : I) (i : Fin (n+1)) :
    spread x t (inl i) = (1 - t.1) * x i := by
  have h1 : (inl i).1 < n + 1 := i.2
  show (if h : (inl i).1 < n + 1 then _ else _) = _
  rw [dif_pos h1]; rfl

lemma spread_inr (x : stdSimplex ℝ (Fin (n+1))) (t : I) (i : Fin (n+1)) :
    spread x t (inr i) = t.1 * x i := by
  have h1 : ¬ (inr i).1 < n + 1 := by unfold inr; dsimp only; omega
  show (if h : (inr i).1 < n + 1 then _ else _) = _
  rw [dif_neg h1]
  congr 2
  apply Fin.ext; unfold inr; dsimp only; omega

lemma continuous_spread : Continuous fun p : stdSimplex ℝ (Fin (n+1)) × I => spread p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  split_ifs
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_coe_apply _).comp continuous_fst)
  · exact (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_coe_apply _).comp continuous_fst)

lemma addHalf_spread (x : stdSimplex ℝ (Fin (n+1))) (t : I) : addHalf (spread x t) = x := by
  apply stdSimplex.ext
  ext k
  show spread x t (inl k) + spread x t (inr k) = _
  rw [spread_inl, spread_inr]; ring

lemma massR_spread (x : stdSimplex ℝ (Fin (n+1))) (t : I) : massR (spread x t) = t := by
  apply Subtype.ext
  show ∑ k, spread x t (inr k) = _
  simp only [spread_inr]
  rw [← Finset.mul_sum, show ∑ i, x i = 1 from x.2.2, mul_one]

lemma eq_inl_or_inr (i : Fin (2*n+1+1)) : (∃ j, i = inl j) ∨ ∃ j, i = inr j := by
  by_cases h : i.1 < n + 1
  · exact Or.inl ⟨⟨i.1, h⟩, rfl⟩
  · refine Or.inr ⟨⟨i.1 - (n+1), by omega⟩, Fin.ext ?_⟩
    unfold inr; dsimp only; omega

lemma map_spread {m n : ℕ} (g : Fin (m+1) → Fin (n+1)) (x : stdSimplex ℝ (Fin (m+1))) (t : I) :
    stdSimplex.map (dblFun g) (spread x t) = spread (stdSimplex.map g x) t := by
  classical
  apply stdSimplex.ext
  ext k
  rcases eq_inl_or_inr k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [spread_inl, sum_map, sum_map, sum_split]
    simp only [dbl_inl, dbl_inr, inl_inj, (inl_ne_inr _ _).symm, if_false,
      Finset.sum_const_zero, add_zero, spread_inl]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  · rw [spread_inr, sum_map, sum_map, sum_split]
    simp only [dbl_inl, dbl_inr, inr_inj, inl_ne_inr, if_false,
      Finset.sum_const_zero, zero_add, spread_inr]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

lemma spread_zero (x : stdSimplex ℝ (Fin (n+1))) : spread x 0 = stdSimplex.map inl x := by
  classical
  apply stdSimplex.ext
  ext k
  rcases eq_inl_or_inr k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [spread_inl, sum_map]; simp [inl_inj]
  · rw [spread_inr, sum_map]; simp [inl_ne_inr]

lemma spread_one (x : stdSimplex ℝ (Fin (n+1))) : spread x 1 = stdSimplex.map inr x := by
  classical
  apply stdSimplex.ext
  ext k
  rcases eq_inl_or_inr k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [spread_inl, sum_map]; simp [(inl_ne_inr _ _).symm]
  · rw [spread_inr, sum_map]; simp [inr_inj]

/-- the doubled simplex of a homotopy -/
noncomputable def dblCell {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (H : C(X × I, Y))
    (s : C(stdSimplex ℝ (Fin (n+1)), X)) : C(stdSimplex ℝ (Fin (2*n+1+1)), Y) :=
  ⟨fun w => H (s (addHalf w), massR w),
    H.continuous.comp ((s.continuous.comp continuous_addHalf).prodMk continuous_massR)⟩

theorem exists_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (H : C(X × I, Y))
    (f0 f1 : C(X, Y)) (h0 : ∀ x, H (x, 0) = f0 x) (h1 : ∀ x, H (x, 1) = f1 x) :
    ContinuousMap.Homotopic
      (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f0))).hom
      (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f1))).hom := by
  let Z := C(I, SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Y)))
  let φ : ∀ n : ℕ, C(stdSimplex ℝ (Fin (n+1)), TopCat.of X) → C(stdSimplex ℝ (Fin (n+1)), Z) :=
    fun n s => ContinuousMap.curry
      ((cell (Y := TopCat.of Y) (dblCell H s)).comp ⟨_, continuous_spread⟩)
  have hφ : ∀ n s x t, φ n s x t = cell (Y := TopCat.of Y) (dblCell H s) (spread x t) :=
    fun n s x t => rfl
  obtain ⟨g, hg⟩ := exists_glue (X := TopCat.of X) (Z := Z) φ (by
    intro m n f s x
    ext t
    rw [hφ, hφ]
    let f2 : ⦋2*m+1⦌ ⟶ ⦋2*n+1⦌ := SimplexCategory.mkHom ⟨dblFun f, dblFun_mono _ f.toOrderHom.monotone⟩
    have e1 : dblCell H (s.comp ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩) =
        (dblCell H s).comp ⟨stdSimplex.map f2, stdSimplex.continuous_map _⟩ := by
      ext w
      show H (s (stdSimplex.map f (addHalf w)), massR w) =
        H (s (addHalf (stdSimplex.map (dblFun f) w)), massR (stdSimplex.map (dblFun f) w))
      rw [addHalf_map, massR_map]
    rw [e1, cell_map (Y := TopCat.of Y) f2]
    congr 1
    exact map_spread f x t)
  let K : C(I × SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of X)),
      SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Y))) :=
    ⟨fun p => g p.2 p.1, by
      exact continuous_eval.comp ((g.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  refine ⟨⟨K, fun x => ?_, fun x => ?_⟩⟩
  · have : (⟨fun y => g y 0, (continuous_eval_const 0).comp g.continuous⟩ : C(_, _)) =
        (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f0))).hom := by
      apply ext_cell (X := TopCat.of X)
      intro n s x
      show g (cell s x) 0 = _
      rw [hg, hφ, map_cell, spread_zero]
      let f2 : ⦋n⦌ ⟶ ⦋2*n+1⦌ := SimplexCategory.mkHom ⟨inl, fun i j h => h⟩
      refine (cell_map (Y := TopCat.of Y) f2 (dblCell H s) x).symm.trans ?_
      congr 1
      congr 1
      ext w
      show H (s (addHalf (stdSimplex.map inl w)), massR (stdSimplex.map inl w)) = f0 (s w)
      rw [← spread_zero, addHalf_spread, massR_spread, h0]
    exact DFunLike.congr_fun this x
  · have : (⟨fun y => g y 1, (continuous_eval_const 1).comp g.continuous⟩ : C(_, _)) =
        (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f1))).hom := by
      apply ext_cell (X := TopCat.of X)
      intro n s x
      show g (cell s x) 1 = _
      rw [hg, hφ, map_cell, spread_one]
      let f2 : ⦋n⦌ ⟶ ⦋2*n+1⦌ := SimplexCategory.mkHom ⟨inr, fun i j h => by
        have h' : i.1 ≤ j.1 := h
        show i.1 + (n+1) ≤ j.1 + (n+1)
        omega⟩
      refine (cell_map (Y := TopCat.of Y) f2 (dblCell H s) x).symm.trans ?_
      congr 1
      congr 1
      ext w
      show H (s (addHalf (stdSimplex.map inr w)), massR (stdSimplex.map inr w)) = f1 (s w)
      rw [← spread_one, addHalf_spread, massR_spread, h1]
    exact DFunLike.congr_fun this x

/-- The realization of the singular complex preserves homotopy equivalences. -/
theorem realized_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of X)))
      (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Y)))) := by
  obtain ⟨f, g, ⟨h1⟩, ⟨h2⟩⟩ := e
  refine ⟨⟨(SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f))).hom,
    (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom g))).hom, ?_, ?_⟩⟩
  · have := exists_homotopy (h1.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩) (g.comp f)
      (ContinuousMap.id X) (fun x => h1.apply_zero x) (fun x => h1.apply_one x)
    rw [TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp] at this
    have e2 : TopCat.ofHom (ContinuousMap.id X) = 𝟙 _ := rfl
    rw [e2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at this
    exact this
  · have := exists_homotopy (h2.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩) (f.comp g)
      (ContinuousMap.id Y) (fun x => h2.apply_zero x) (fun x => h2.apply_one x)
    rw [TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp] at this
    have e2 : TopCat.ofHom (ContinuousMap.id Y) = 𝟙 _ := rfl
    rw [e2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at this
    exact this

end RealSing
end

section
/-! Wrapping one coordinate: elementary part -/

namespace EK
open Set Filter Topology Function

/-- the model push on the line -/
noncomputable def A (c s : ℝ) : ℝ := max s (min (min (3*(s+12)-12) (s+10*c)) (12-(12-s)/3))

lemma A_inv {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℝ) : -A c (-(A c s)) = s := by
  unfold A
  rcases max_cases s (min (min (3*(s+12)-12) (s+10*c)) (12-(12-s)/3)) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases min_cases (min (3*(s+12)-12) (s+10*c)) (12-(12-s)/3) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases min_cases (3*(s+12)-12) (s+10*c) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  simp only [h1, h2, h3] at * <;>
  rw [neg_eq_iff_eq_neg] <;>
  apply le_antisymm <;>
  simp only [max_le_iff, le_max_iff, min_le_iff, le_min_iff] <;>
  first
  | (constructor <;> first | linarith | (left; left; linarith) | (left; right; linarith) | (right; linarith))
  | (left; linarith)
  | (right; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith)

lemma A_inv' {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℝ) : A c (-(A c (-s))) = s := by
  have := A_inv hc hc1 (-s)
  linarith

lemma A_far {c s : ℝ} (hc : 0 ≤ c) (hs : 12 ≤ |s|) : A c s = s := by
  unfold A
  apply max_eq_left
  simp only [min_le_iff]
  rcases le_abs.1 hs with h | h
  · right; linarith
  · left; left; linarith

lemma A_zero (s : ℝ) : A 0 s = s := by
  unfold A
  apply max_eq_left
  simp only [min_le_iff]
  left; right; linarith

lemma A_mid {s : ℝ} (h1 : -7 ≤ s) (h2 : s ≤ -3) : A 1 s = s + 10 := by
  unfold A
  rw [min_eq_right (a := 3*(s+12)-12) (by linarith), min_eq_left (by linarith),
    max_eq_right (by linarith)]; ring

lemma A_bd {c s : ℝ} (hc : 0 ≤ c) (hs : |s| ≤ 12) : |A c s| ≤ 12 := by
  rw [abs_le] at hs ⊢
  unfold A
  constructor
  · exact hs.1.trans (le_max_left _ _)
  · refine max_le hs.2 ((min_le_right _ _).trans ?_)
    linarith [hs.2]

lemma A_lip (c c' s s' : ℝ) : |A c s - A c' s'| ≤ 3 * |s - s'| + 10 * |c - c'| := by
  have h1 := le_abs_self (s - s')
  have h2 := neg_abs_le (s - s')
  have h3 := le_abs_self (c - c')
  have h4 := neg_abs_le (c - c')
  have h5 := abs_nonneg (s - s')
  have h6 := abs_nonneg (c - c')
  unfold A
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_) <;>
    · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

variable {n : ℕ}

/-- slab: coordinates outside `J` are bounded by `r` -/
def Om (J : Finset (Fin n)) (r : ℝ) : Set (Fin n → ℝ) := {x | ∀ l ∉ J, |x l| < r}

lemma isOpen_Om (J : Finset (Fin n)) (r : ℝ) : IsOpen (Om J r) := by
  have : Om J r = ⋂ l : Fin n, {x : Fin n → ℝ | l ∉ J → |x l| < r} := by
    ext x; simp [Om]
  rw [this]
  refine isOpen_iInter_of_finite fun l => ?_
  by_cases h : l ∈ J
  · simp [h]
  · simp only [h, not_false_eq_true, true_imp_iff]
    exact isOpen_lt (continuous_abs.comp (continuous_apply l)) continuous_const

lemma Om_mono (J : Finset (Fin n)) {r r' : ℝ} (h : r ≤ r') : Om J r ⊆ Om J r' :=
  fun _ hx l hl => (hx l hl).trans_le h

lemma coord_le {x y : Fin n → ℝ} {ε : ℝ} (h : ‖x - y‖ ≤ ε) (l : Fin n) : |x l - y l| ≤ ε := by
  have := norm_le_pi_norm (x - y) l
  exact this.trans h

lemma Om_move {J : Finset (Fin n)} {r r' ε : ℝ} {x y : Fin n → ℝ} (hx : x ∈ Om J r)
    (h : ‖y - x‖ ≤ ε) (hr : r + ε ≤ r') : y ∈ Om J r' := by
  intro l hl
  have h1 := coord_le h l
  have h2 := hx l hl
  have h3 := abs_sub_abs_le_abs_sub (y l) (x l)
  linarith

variable (J : Finset (Fin n)) (i : Fin n) (r : ℝ)

/-- translation by `10 k` in the coordinate `i` -/
def sh (k : ℤ) (x : Fin n → ℝ) : Fin n → ℝ := update x i (x i + 10 * k)

lemma sh_same (k : ℤ) (x : Fin n → ℝ) : sh i k x i = x i + 10 * k := by simp [sh]
lemma sh_ne (k : ℤ) (x : Fin n → ℝ) {l : Fin n} (h : l ≠ i) : sh i k x l = x l := by simp [sh, h]
lemma sh_add (k m : ℤ) (x : Fin n → ℝ) : sh i k (sh i m x) = sh i (k + m) x := by
  ext l
  by_cases h : l = i
  · subst h; simp only [sh_same]; push_cast; ring
  · simp only [sh_ne i _ _ h]
lemma sh_zero (x : Fin n → ℝ) : sh i 0 x = x := by simp [sh]
lemma sh_sub (k : ℤ) (x y : Fin n → ℝ) : sh i k x - sh i k y = x - y := by
  ext l
  by_cases h : l = i
  · subst h; simp only [Pi.sub_apply, sh_same]; ring
  · simp only [Pi.sub_apply, sh_ne i _ _ h]
lemma continuous_sh (k : ℤ) : Continuous (sh (n := n) i k) :=
  continuous_id.update i ((continuous_apply i).add continuous_const)
lemma sh_Om {k : ℤ} {x : Fin n → ℝ} {r : ℝ} (hx : x ∈ Om (insert i J) r) :
    sh i k x ∈ Om (insert i J) r := by
  intro l hl
  have h : l ≠ i := fun h => hl (by simp [h])
  rw [sh_ne i _ _ h]; exact hx l hl

lemma Om_of_insert {x : Fin n → ℝ} {r r' : ℝ} (hx : x ∈ Om (insert i J) r) (hr : r ≤ r')
    (hi : |x i| < r') : x ∈ Om J r' := by
  intro l hl
  by_cases h : l = i
  · subst h; exact hi
  · exact (hx l (by simp [h, hl])).trans_le hr

/-- size in the coordinates outside `J` and `i` -/
noncomputable def mm (x : Fin n → ℝ) : ℝ := ‖fun l => if l ∈ insert i J then (0:ℝ) else x l‖

/-- cutoff -/
noncomputable def cc (x : Fin n → ℝ) : ℝ := max 0 (min 1 (2 * (r - 1/4 - mm J i x)))

lemma mm_sub (x y : Fin n → ℝ) : |mm J i x - mm J i y| ≤ ‖x - y‖ := by
  unfold mm
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro l
  simp only [Pi.sub_apply]
  split_ifs
  · simp
  · exact norm_le_pi_norm (x - y) l

lemma mm_le {x : Fin n → ℝ} {s : ℝ} (hs : 0 ≤ s) (hx : x ∈ Om (insert i J) s) : mm J i x ≤ s := by
  unfold mm
  rw [pi_norm_le_iff_of_nonneg hs]
  intro l
  split_ifs with h
  · simpa using hs
  · exact (hx l h).le

lemma le_mm {x : Fin n → ℝ} {l : Fin n} (hl : l ∉ insert i J) : |x l| ≤ mm J i x := by
  have := norm_le_pi_norm (fun l => if l ∈ insert i J then (0:ℝ) else x l) l
  simp only [hl, if_false] at this
  exact this

lemma cc_nonneg (x : Fin n → ℝ) : 0 ≤ cc J i r x := le_max_left _ _
lemma cc_le_one (x : Fin n → ℝ) : cc J i r x ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma cc_lip (x y : Fin n → ℝ) : |cc J i r x - cc J i r y| ≤ 2 * ‖x - y‖ := by
  have h0 := norm_nonneg (x - y)
  unfold cc
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  have := mm_sub J i x y
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

lemma cc_one {x : Fin n → ℝ} (hx : mm J i x ≤ r - 3/4) : cc J i r x = 1 := by
  unfold cc
  rw [min_eq_left (by linarith)]; simp

lemma cc_zero {x : Fin n → ℝ} (hx : r - 1/4 ≤ mm J i x) : cc J i r x = 0 := by
  unfold cc
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

lemma mm_update (x : Fin n → ℝ) (s : ℝ) : mm J i (update x i s) = mm J i x := by
  unfold mm
  congr 1
  ext l
  by_cases h : l = i
  · simp [h]
  · simp [h]

lemma cc_update (x : Fin n → ℝ) (s : ℝ) : cc J i r (update x i s) = cc J i r x := by
  unfold cc; rw [mm_update]

/-- push and its inverse; `σ = true` is the push -/
noncomputable def pu (σ : Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  update x i (if σ then A (cc J i r x) (x i) else -A (cc J i r x) (-x i))

lemma pu_ne (σ : Bool) (x : Fin n → ℝ) {l : Fin n} (h : l ≠ i) : pu J i r σ x l = x l := by
  simp [pu, h]

lemma pu_inv (σ : Bool) (x : Fin n → ℝ) : pu J i r (!σ) (pu J i r σ x) = x := by
  have h0 := cc_nonneg J i r x
  have h1 := cc_le_one J i r x
  unfold pu
  rw [cc_update]
  cases σ
  · simp [A_inv' h0 h1]
  · simp [A_inv h0 h1]

lemma pu_lip (σ : Bool) (x y : Fin n → ℝ) : ‖pu J i r σ x - pu J i r σ y‖ ≤ 23 * ‖x - y‖ := by
  have h0 := norm_nonneg (x - y)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  by_cases h : l = i
  · subst h
    have h1 := cc_lip J l r x y
    have h2 : |x l - y l| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) l
    simp only [Pi.sub_apply, pu, update_self, Real.norm_eq_abs]
    cases σ
    · have := A_lip (cc J l r x) (cc J l r y) (-x l) (-y l)
      rw [show -x l - -y l = -(x l - y l) by ring, abs_neg] at this
      simp only [Bool.false_eq_true, if_false]
      rw [show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring, abs_neg]
      linarith
    · have := A_lip (cc J l r x) (cc J l r y) (x l) (y l)
      simp only [if_true]
      linarith
  · simp only [Pi.sub_apply, pu_ne J i r σ _ h]
    have h2 : |x l - y l| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) l
    rw [Real.norm_eq_abs]; linarith

lemma continuous_pu (σ : Bool) : Continuous (pu J i r σ) := by
  have : LipschitzWith 23 (pu J i r σ) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact pu_lip J i r σ x y
  exact this.continuous

lemma pu_far (σ : Bool) {x : Fin n → ℝ} (h : 12 ≤ |x i|) : pu J i r σ x = x := by
  have h0 := cc_nonneg J i r x
  unfold pu
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    rw [A_far h0 (by rwa [abs_neg])]; simp
  · simp only [if_true]
    rw [A_far h0 h]; simp

lemma pu_cut (σ : Bool) {x : Fin n → ℝ} (h : r - 1/4 ≤ mm J i x) : pu J i r σ x = x := by
  unfold pu
  rw [cc_zero J i r h]
  cases σ
  · simp [A_zero]
  · simp [A_zero]

/-- outside a slab the push is trivial -/
lemma pu_out (σ : Bool) (hr : 13 ≤ r) {x : Fin n → ℝ} (h : x ∉ Om J (r - 1/4)) :
    pu J i r σ x = x := by
  unfold Om at h
  simp only [mem_setOf_eq, not_forall, not_lt] at h
  obtain ⟨l, hl, h⟩ := h
  by_cases hli : l = i
  · subst hli; exact pu_far J l r σ (by linarith)
  · exact pu_cut J i r σ (h.trans (le_mm J i (by simp [hli, hl])))

lemma pu_Om (σ : Bool) (hr : 13 ≤ r) {x : Fin n → ℝ} (h : x ∈ Om J (r - 1/4)) :
    pu J i r σ x ∈ Om J (r - 1/4) := by
  by_cases h12 : 12 ≤ |x i|
  · rwa [pu_far J i r σ h12]
  intro l hl
  by_cases hli : l = i
  · subst hli
    have h0 := cc_nonneg J l r x
    have h3 : |pu J l r σ x l| ≤ 12 := by
      simp only [pu, update_self]
      cases σ
      · simp only [Bool.false_eq_true, if_false, abs_neg]
        exact A_bd h0 (by rw [abs_neg]; linarith)
      · simp only [if_true]
        exact A_bd h0 (by linarith)
    linarith
  · rw [pu_ne J i r σ x hli]; exact h l hl

lemma pu_mid {x : Fin n → ℝ} (h : mm J i x ≤ r - 3/4) (h1 : -7 ≤ x i) (h2 : x i ≤ -3) :
    pu J i r true x = sh i 1 x := by
  unfold pu sh
  rw [cc_one J i r h]; simp only [if_true]
  rw [A_mid h1 h2]; simp

lemma pu_mid' {x : Fin n → ℝ} (h : mm J i x ≤ r - 3/4) (h1 : 3 ≤ x i) (h2 : x i ≤ 7) :
    pu J i r false x = sh i (-1) x := by
  have e : pu J i r true (sh i (-1) x) = x := by
    rw [pu_mid]
    · rw [sh_add]; simp [sh_zero]
    · unfold sh; rwa [mm_update]
    · rw [sh_same]; push_cast; linarith
    · rw [sh_same]; push_cast; linarith
  have := pu_inv J i r true (sh i (-1) x)
  rw [e] at this
  exact this

end EK
end

section
/-! Wrapping one coordinate: one fixed homeomorphism -/

namespace EK
open Set Filter Topology Function

variable {n : ℕ}

/-- a partially defined homeomorphism near the identity -/
structure Nr (J : Finset (Fin n)) (r ε : ℝ) (f f' : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  hr : 14 ≤ r
  he0 : 0 ≤ ε
  he : ε ≤ 1/2000
  d : ∀ x ∈ Om J r, ‖f x - x‖ ≤ ε
  d' : ∀ x ∈ Om J r, ‖f' x - x‖ ≤ ε
  inv : ∀ x ∈ Om J r, f x ∈ Om J r → f' (f x) = x
  inv' : ∀ x ∈ Om J r, f' x ∈ Om J r → f (f' x) = x

variable (J : Finset (Fin n)) (i : Fin n) (r : ℝ) (f f' : (Fin n → ℝ) → Fin n → ℝ)

open Classical in
/-- conjugated push -/
noncomputable def ph (σ : Bool) (w : Fin n → ℝ) : Fin n → ℝ :=
  if w ∈ Om J (r - 1/8) then f (pu J i r σ (f' w)) else w

noncomputable def RR (w : Fin n → ℝ) : Fin n → ℝ := sh i 1 (pu J i r false (ph J i r f f' true w))
noncomputable def RR' (w : Fin n → ℝ) : Fin n → ℝ := ph J i r f f' false (pu J i r true (sh i (-1) w))
noncomputable def Rk (k : ℤ) (w : Fin n → ℝ) : Fin n → ℝ :=
  (RR J i r f f')^[k.toNat] ((RR' J i r f f')^[(-k).toNat] w)

noncomputable def Th (y : Fin n → ℝ) : Fin n → ℝ :=
  Rk J i r f f' (round (y i / 10)) (f (sh i (-round (y i / 10)) y))
noncomputable def Th' (y : Fin n → ℝ) : Fin n → ℝ :=
  sh i (round (y i / 10)) (f' (Rk J i r f f' (-round (y i / 10)) y))

variable {J i r f f'} {ε : ℝ}

lemma pu_Om' (h : Nr J r ε f f') (σ : Bool) {x : Fin n → ℝ} (hx : x ∈ Om J r) :
    pu J i r σ x ∈ Om J r := by
  by_cases h1 : x ∈ Om J (r - 1/4)
  · exact Om_mono J (by linarith) (pu_Om J i r σ (by linarith [h.hr]) h1)
  · rwa [pu_out J i r σ (by linarith [h.hr]) h1]

lemma ph_id (h : Nr J r ε f f') (σ : Bool) {w : Fin n → ℝ} (hw : w ∉ Om J (r - 3/16)) :
    ph J i r f f' σ w = w := by
  have := h.he; have := h.hr; have := h.he0
  unfold ph
  split_ifs with h1
  · have hw0 : w ∈ Om J r := Om_mono J (by linarith) h1
    have h2 := h.d' w hw0
    have h3 : f' w ∉ Om J (r - 1/4) := fun h3 =>
      hw (Om_move h3 ((norm_sub_rev _ _).trans_le h2) (by linarith))
    rw [pu_out J i r σ (by linarith) h3]
    exact h.inv' w hw0 (Om_move h1 h2 (by linarith))
  · rfl

lemma ph_inv (h : Nr J r ε f f') (σ : Bool) (w : Fin n → ℝ) :
    ph J i r f f' (!σ) (ph J i r f f' σ w) = w := by
  have := h.he; have := h.hr; have := h.he0
  by_cases h1 : w ∈ Om J (r - 3/16)
  · have hw0 : w ∈ Om J r := Om_mono J (by linarith) h1
    have hw1 : w ∈ Om J (r - 1/8) := Om_mono J (by linarith) h1
    have h2 := h.d' w hw0
    have h3 : f' w ∈ Om J r := Om_move h1 h2 (by linarith)
    have h4 := h.inv' w hw0 h3
    by_cases h5 : f' w ∈ Om J (r - 1/4)
    · have h6 := pu_Om J i r σ (by linarith) h5
      have h6' : pu J i r σ (f' w) ∈ Om J r := Om_mono J (by linarith) h6
      have h7 : f (pu J i r σ (f' w)) ∈ Om J (r - 1/8) := Om_move h6 (h.d _ h6') (by linarith)
      have h8 := h.inv _ h6' (Om_mono J (by linarith) h7)
      unfold ph
      rw [if_pos hw1, if_pos h7, h8, pu_inv, h4]
    · have h6 : ∀ τ, ph J i r f f' τ w = w := by
        intro τ
        unfold ph
        rw [if_pos hw1, pu_out J i r τ (by linarith) h5, h4]
      rw [h6, h6]
  · rw [ph_id h σ h1, ph_id h _ h1]

lemma RR_inv (h : Nr J r ε f f') (w : Fin n → ℝ) : RR' J i r f f' (RR J i r f f' w) = w := by
  unfold RR RR'
  rw [sh_add, show (-1 : ℤ) + 1 = 0 by norm_num, sh_zero]
  have := pu_inv J i r false (ph J i r f f' true w)
  simp only [Bool.not_false] at this
  rw [this]
  exact ph_inv h true w

lemma RR_inv' (h : Nr J r ε f f') (w : Fin n → ℝ) : RR J i r f f' (RR' J i r f f' w) = w := by
  unfold RR RR'
  have h1 := ph_inv (i := i) h false (pu J i r true (sh i (-1) w))
  simp only [Bool.not_false] at h1
  rw [h1]
  have := pu_inv J i r true (sh i (-1) w)
  simp only [Bool.not_true] at this
  rw [this, sh_add]; simp [sh_zero]

lemma RR_near (h : Nr J r ε f f') (w : Fin n → ℝ) :
    ‖RR J i r f f' w - sh i 1 w‖ ≤ 24 * ε := by
  have := h.he; have := h.hr; have := h.he0
  unfold RR
  rw [sh_sub]
  unfold ph
  split_ifs with h1
  · have hw0 : w ∈ Om J r := Om_mono J (by linarith) h1
    have h2 := h.d' w hw0
    have h3 : f' w ∈ Om J r := Om_move h1 h2 (by linarith)
    have h4 := pu_Om' (i := i) h true h3
    have h5 := h.d _ h4
    have h6 := pu_lip J i r false (f (pu J i r true (f' w))) (pu J i r true (f' w))
    have h7 := pu_inv J i r true (f' w)
    simp only [Bool.not_true] at h7
    rw [h7] at h6
    have h8 := norm_sub_le_norm_sub_add_norm_sub
      (pu J i r false (f (pu J i r true (f' w)))) (f' w) w
    linarith
  · rw [pu_out J i r false (by linarith) (fun h2 => h1 (Om_mono J (by linarith) h2))]
    simp; linarith

lemma RR_far (h : Nr J r ε f f') {w : Fin n → ℝ} (hw : 13 ≤ |w i|) :
    RR J i r f f' w = sh i 1 w := by
  have := h.he; have := h.hr; have := h.he0
  unfold RR
  have hph : ph J i r f f' true w = w := by
    unfold ph
    split_ifs with h1
    · have hw0 : w ∈ Om J r := Om_mono J (by linarith) h1
      have h2 := h.d' w hw0
      have h3 : f' w ∈ Om J r := Om_move h1 h2 (by linarith)
      have h4 := coord_le h2 i
      have h5 := abs_sub_abs_le_abs_sub (w i) (f' w i)
      rw [abs_sub_comm] at h5
      rw [pu_far J i r true (by linarith)]
      exact h.inv' w hw0 h3
    · rfl
  rw [hph, pu_far J i r false (by linarith)]

lemma RR_rel (h : Nr J r ε f f') {z : Fin n → ℝ} (hz : z ∈ Om (insert i J) (r - 7/8))
    (h1 : -6.9 ≤ z i) (h2 : z i ≤ -3.1) : RR J i r f f' (f z) = f (sh i 1 z) := by
  have := h.he; have := h.hr; have := h.he0
  have hz0 : z ∈ Om J (r - 7/8) := Om_of_insert J i hz le_rfl (by rw [abs_lt]; constructor <;> linarith)
  have hz1 : z ∈ Om J r := Om_mono J (by linarith) hz0
  have hf := h.d z hz1
  have hfz : f z ∈ Om J (r - 1/8) := Om_move hz0 hf (by linarith)
  have e1 := h.inv z hz1 (Om_mono J (by linarith) hfz)
  have hs : sh i 1 z ∈ Om (insert i J) (r - 7/8) := sh_Om J i hz
  have hsi : sh i 1 z i = z i + 10 := by rw [sh_same]; push_cast; ring
  have hs0 : sh i 1 z ∈ Om J r := Om_of_insert J i hs (by linarith)
    (by rw [hsi, abs_lt]; constructor <;> linarith)
  have hu := h.d _ hs0
  have hui := abs_le.1 (coord_le hu i)
  rw [hsi] at hui
  have hum : f (sh i 1 z) ∈ Om (insert i J) (r - 3/4) := Om_move hs hu (by linarith)
  unfold RR ph
  rw [if_pos hfz, e1, pu_mid J i r ((mm_le J i (by linarith) hz).trans (by linarith)) (by linarith)
    (by linarith), pu_mid' J i r (mm_le J i (by linarith) hum) (by linarith [hui.1])
    (by linarith [hui.2]), sh_add]
  simp [sh_zero]

lemma Rk_zero (w : Fin n → ℝ) : Rk J i r f f' 0 w = w := by simp [Rk]

lemma Rk_succ (h : Nr J r ε f f') (k : ℤ) (w : Fin n → ℝ) :
    Rk J i r f f' (k+1) w = RR J i r f f' (Rk J i r f f' k w) := by
  unfold Rk
  by_cases hk : 0 ≤ k
  · rw [show (k+1).toNat = k.toNat + 1 by omega, show (-(k+1)).toNat = 0 by omega,
      show (-k).toNat = 0 by omega, iterate_succ_apply']
  · rw [show (k+1).toNat = 0 by omega, show (-k).toNat = (-(k+1)).toNat + 1 by omega,
      show k.toNat = 0 by omega, iterate_succ_apply']
    simp only [iterate_zero, id]
    rw [RR_inv' h]

lemma Rk_succ' (h : Nr J r ε f f') (k : ℤ) (w : Fin n → ℝ) :
    Rk J i r f f' (k+1) w = Rk J i r f f' k (RR J i r f f' w) := by
  unfold Rk
  by_cases hk : 0 ≤ k
  · rw [show (k+1).toNat = k.toNat + 1 by omega, show (-(k+1)).toNat = 0 by omega,
      show (-k).toNat = 0 by omega, iterate_succ_apply]; rfl
  · rw [show (k+1).toNat = 0 by omega, show (-k).toNat = (-(k+1)).toNat + 1 by omega,
      show k.toNat = 0 by omega, iterate_succ_apply]
    simp only [iterate_zero, id]
    rw [RR_inv h]

lemma iter_inv {α : Type*} {g g' : α → α} (h : LeftInverse g' g) (m : ℕ) (x : α) :
    g'^[m] (g^[m] x) = x := h.iterate m x

lemma Rk_neg (h : Nr J r ε f f') (k : ℤ) (w : Fin n → ℝ) :
    Rk J i r f f' (-k) (Rk J i r f f' k w) = w := by
  unfold Rk
  rw [neg_neg]
  by_cases hk : 0 ≤ k
  · rw [show (-k).toNat = 0 by omega]
    exact iter_inv (RR_inv h) _ _
  · rw [show k.toNat = 0 by omega]
    exact iter_inv (RR_inv' h) _ _

lemma Rk_neg' (h : Nr J r ε f f') (k : ℤ) (w : Fin n → ℝ) :
    Rk J i r f f' k (Rk J i r f f' (-k) w) = w := by
  have := Rk_neg (i := i) h (-k) w
  rwa [neg_neg] at this

/-- potential -/
noncomputable def VV (s : ℝ) : ℝ := max 0 (min 4 ((s+13)/9))

lemma VV_mono : Monotone VV := by
  intro a b h
  unfold VV
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

lemma VV_step {s s' : ℝ} (h1 : |s| < 13) (h2 : s + 9 ≤ s') : 1 ≤ VV s' - VV s := by
  rw [abs_lt] at h1
  unfold VV
  rw [min_eq_right (a := 4) (b := (s+13)/9) (by linarith), max_eq_right (b := (s+13)/9) (by linarith)]
  have : (s+13)/9 + 1 ≤ max 0 (min 4 ((s'+13)/9)) :=
    le_max_of_le_right (le_min (by linarith) (by linarith))
  linarith

lemma VV_nonneg (s : ℝ) : 0 ≤ VV s := le_max_left _ _
lemma VV_le (s : ℝ) : VV s ≤ 4 := max_le (by norm_num) (min_le_left _ _)

lemma iter_near (h : Nr J r ε f f') (m : ℕ) (y : Fin n → ℝ) :
    ‖(RR J i r f f')^[m] y - sh i m y‖ ≤ 24 * ε * (VV ((RR J i r f f')^[m] y i) - VV (y i)) := by
  have := h.he; have := h.hr; have he0 := h.he0
  induction m with
  | zero => simp [sh_zero]
  | succ m ih =>
    rw [iterate_succ_apply']
    set u := (RR J i r f f')^[m] y
    have e : sh i ((m+1 : ℕ) : ℤ) y = sh i 1 (sh i m y) := by
      rw [sh_add]; congr 1; push_cast; ring
    have h1 := norm_sub_le_norm_sub_add_norm_sub (RR J i r f f' u) (sh i 1 u) (sh i 1 (sh i m y))
    rw [sh_sub i 1 u] at h1
    rw [e]
    have h3 := RR_near (i := i) h u
    have h4 := abs_le.1 (coord_le h3 i)
    rw [sh_same] at h4
    push_cast at h4
    have h5 : u i + 9 ≤ RR J i r f f' u i := by linarith [h4.1]
    by_cases h2 : 13 ≤ |u i|
    · rw [RR_far h h2] at h1 h5 ⊢
      have := VV_mono (show u i ≤ sh i 1 u i by linarith)
      rw [sub_self, norm_zero] at h1
      nlinarith
    · have := VV_step (not_le.1 h2) h5
      nlinarith

lemma Rk_near (h : Nr J r ε f f') (k : ℤ) (y : Fin n → ℝ) :
    ‖Rk J i r f f' k y - sh i k y‖ ≤ 96 * ε := by
  have he0 := h.he0
  have key : ∀ (m : ℕ) (y : Fin n → ℝ), ‖(RR J i r f f')^[m] y - sh i m y‖ ≤ 96 * ε := by
    intro m y
    have h1 := iter_near (i := i) h m y
    have h2 := VV_le ((RR J i r f f')^[m] y i)
    have h3 := VV_nonneg (y i)
    nlinarith
  by_cases hk : 0 ≤ k
  · have h1 := key k.toNat y
    unfold Rk
    rw [show (-k).toNat = 0 by omega]
    rw [show ((k.toNat : ℕ) : ℤ) = k by omega] at h1
    exact h1
  · set u := (RR' J i r f f')^[(-k).toNat] y with hu
    have h1 := key (-k).toNat u
    have h2 : (RR J i r f f')^[(-k).toNat] u = y := iter_inv (RR_inv' h) _ _
    rw [h2, show (((-k).toNat : ℕ) : ℤ) = -k by omega] at h1
    have h3 : Rk J i r f f' k y = u := by unfold Rk; rw [show k.toNat = 0 by omega]; rfl
    rw [h3, ← sh_sub i (-k), sh_add, neg_add_cancel, sh_zero, norm_sub_rev]
    exact h1

lemma rel1 (h : Nr J r ε f f') (k : ℤ) {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 7/8))
    (h1 : -6.9 ≤ y i - 10 * (k+1)) (h2 : y i - 10 * (k+1) ≤ -3.1) :
    Rk J i r f f' k (f (sh i (-k) y)) = Rk J i r f f' (k+1) (f (sh i (-(k+1)) y)) := by
  have e : sh i (-k) y = sh i 1 (sh i (-(k+1)) y) := by rw [sh_add]; congr 1; ring
  rw [Rk_succ' h, RR_rel h (sh_Om J i hy), ← e]
  · rw [sh_same]; push_cast; linarith
  · rw [sh_same]; push_cast; linarith

lemma round_near (s : ℝ) : |s - 10 * round (s/10)| ≤ 5 := by
  have := abs_sub_round (s/10)
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

lemma int_near {a b : ℤ} (h : |(10:ℝ) * a - 10 * b| < 20) : a = b ∨ a = b + 1 ∨ b = a + 1 := by
  have h1 : |((a - b : ℤ) : ℝ)| < 2 := by
    push_cast
    rw [abs_lt] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h2 : |a - b| < 2 := by exact_mod_cast h1
  rw [abs_lt] at h2
  omega

lemma wd1 (h : Nr J r ε f f') (k : ℤ) {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 7/8))
    (hk : |y i - 10 * k| ≤ 6.5) : Th J i r f f' y = Rk J i r f f' k (f (sh i (-k) y)) := by
  have h0 := round_near (y i)
  unfold Th
  set m := round (y i / 10)
  rw [abs_le] at h0 hk
  have h1 : m = k ∨ m = k + 1 ∨ k = m + 1 := int_near (by rw [abs_lt]; constructor <;> linarith [h0.1, h0.2, hk.1, hk.2])
  rcases h1 with h1 | h1 | h1
  · rw [h1]
  · rw [h1] at h0 ⊢
    push_cast at h0
    exact (rel1 h k hy (by linarith) (by linarith)).symm
  · rw [h1] at hk ⊢
    push_cast at hk
    exact rel1 h m hy (by linarith) (by linarith)

lemma rel2 (h : Nr J r ε f f') (k : ℤ) {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1))
    (h1 : -6.5 ≤ Rk J i r f f' (-(k+1)) y i) (h2 : Rk J i r f f' (-(k+1)) y i ≤ -3.5) :
    sh i k (f' (Rk J i r f f' (-k) y)) = sh i (k+1) (f' (Rk J i r f f' (-(k+1)) y)) := by
  have := h.he; have := h.hr; have := h.he0
  have e : Rk J i r f f' (-k) y = RR J i r f f' (Rk J i r f f' (-(k+1)) y) := by
    rw [← Rk_succ h]; congr 1; ring
  have hu : Rk J i r f f' (-(k+1)) y ∈ Om (insert i J) (r - 15/16) :=
    Om_move (sh_Om J i (k := -(k+1)) hy) (Rk_near h _ y) (by linarith)
  set u := Rk J i r f f' (-(k+1)) y
  have hu0 : u ∈ Om J (r - 15/16) := Om_of_insert J i hu le_rfl (by rw [abs_lt]; constructor <;> linarith)
  have hu1 : u ∈ Om J r := Om_mono J (by linarith) hu0
  have hd := h.d' u hu1
  have hdi := abs_le.1 (coord_le hd i)
  have hz : f' u ∈ Om (insert i J) (r - 7/8) := Om_move hu hd (by linarith)
  have hz1 : f' u ∈ Om J r := Om_move hu0 hd (by linarith)
  have e2 := RR_rel h hz (by linarith [hdi.1]) (by linarith [hdi.2])
  rw [h.inv' u hu1 hz1] at e2
  have hs : sh i 1 (f' u) ∈ Om J (r - 7/8) := Om_of_insert J i (sh_Om J i hz) le_rfl
    (by rw [sh_same]; push_cast; rw [abs_lt]; constructor <;> linarith [hdi.1, hdi.2])
  have hs1 := Om_mono J (show r - 7/8 ≤ r by linarith) hs
  rw [e, e2, h.inv _ hs1 (Om_move hs (h.d _ hs1) (by linarith)), sh_add]

lemma wd2 (h : Nr J r ε f f') (k : ℤ) {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1))
    (hk : |Rk J i r f f' (-k) y i| ≤ 5.6) :
    Th' J i r f f' y = sh i k (f' (Rk J i r f f' (-k) y)) := by
  have := h.he; have := h.hr; have := h.he0
  have h0 := round_near (y i)
  unfold Th'
  set m := round (y i / 10)
  have g : ∀ j : ℤ, |Rk J i r f f' (-j) y i - (y i - 10 * j)| ≤ 1/16 := by
    intro j
    have := coord_le (Rk_near (i := i) h (-j) y) i
    rw [sh_same] at this
    push_cast at this
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have gm := g m
  have gk := g k
  have e1 : y i - 10 * ((k : ℤ) : ℝ) = y i - 10 * k := rfl
  rw [abs_le] at h0 hk gm gk
  have h1 : m = k ∨ m = k + 1 ∨ k = m + 1 := int_near (by
    rw [abs_lt]; constructor <;> linarith [h0.1, h0.2, hk.1, hk.2, gk.1, gk.2])
  rcases h1 with h1 | h1 | h1
  · rw [h1]
  · rw [h1] at h0 gm ⊢
    push_cast at h0 gm
    refine (rel2 h k hy ?_ ?_).symm <;> linarith [h0.1, h0.2, hk.1, hk.2, gk.1, gk.2, gm.1, gm.2]
  · rw [h1] at hk gk ⊢
    push_cast at gk
    refine rel2 h m hy ?_ ?_ <;> linarith [h0.1, h0.2, hk.1, hk.2, gk.1, gk.2, gm.1, gm.2]

/-- base point data for `Th` -/
lemma Th_aux (h : Nr J r ε f f') {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1)) (k : ℤ)
    (hk : |y i - 10 * k| ≤ 7) : sh i (-k) y ∈ Om J (r - 1) := by
  have := h.hr
  refine Om_of_insert J i (sh_Om J i hy) le_rfl ?_
  rw [sh_same]; push_cast
  rw [abs_le] at hk; rw [abs_lt]; constructor <;> linarith [hk.1, hk.2]

lemma Th'_aux (h : Nr J r ε f f') {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1)) (k : ℤ)
    (hk : |Rk J i r f f' (-k) y i| ≤ 7) : Rk J i r f f' (-k) y ∈ Om J (r - 15/16) := by
  have := h.hr; have := h.he
  refine Om_of_insert J i (Om_move (sh_Om J i (k := -k) hy) (Rk_near h _ y) (by linarith)) le_rfl ?_
  linarith

lemma Rk_round (h : Nr J r ε f f') (y : Fin n → ℝ) :
    |Rk J i r f f' (-round (y i / 10)) y i| ≤ 5.1 := by
  have := h.he
  have h0 := round_near (y i)
  set m := round (y i / 10)
  have h1 := coord_le (Rk_near (i := i) h (-m) y) i
  rw [sh_same] at h1
  push_cast at h1
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma Th_near (h : Nr J r ε f f') {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1)) :
    ‖Th J i r f f' y - y‖ ≤ 97 * ε := by
  have h0 := round_near (y i)
  unfold Th
  set m := round (y i / 10)
  have hz := Om_mono J (show r - 1 ≤ r by linarith) (Th_aux h hy m (by linarith))
  have h1 := h.d _ hz
  have h2 := Rk_near (i := i) h m (f (sh i (-m) y))
  have e : sh i m (sh i (-m) y) = y := by rw [sh_add]; simp [sh_zero]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (Rk J i r f f' m (f (sh i (-m) y)))
    (sh i m (f (sh i (-m) y))) (sh i m (sh i (-m) y))
  rw [sh_sub, e] at h3
  linarith

lemma Th'_near (h : Nr J r ε f f') {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1)) :
    ‖Th' J i r f f' y - y‖ ≤ 97 * ε := by
  have h0 := Rk_round (i := i) h y
  unfold Th'
  set m := round (y i / 10)
  have hz := Om_mono J (show r - 15/16 ≤ r by linarith) (Th'_aux h hy m (by linarith))
  have h1 := h.d' _ hz
  have h2 := Rk_near (i := i) h (-m) y
  have e : sh i m (sh i (-m) y) = y := by rw [sh_add]; simp [sh_zero]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f' (Rk J i r f f' (-m) y))
    (Rk J i r f f' (-m) y) (sh i (-m) y)
  have e2 : sh i m (f' (Rk J i r f f' (-m) y)) - y = f' (Rk J i r f f' (-m) y) - sh i (-m) y := by
    rw [← sh_sub i m _ (sh i (-m) y), e]
  rw [e2]
  linarith

lemma Th_inv (h : Nr J r ε f f') {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1))
    (hy' : Th J i r f f' y ∈ Om (insert i J) (r - 1)) :
    Th' J i r f f' (Th J i r f f' y) = y := by
  have := h.he; have := h.hr
  have h0 := round_near (y i)
  have e : Th J i r f f' y = Rk J i r f f' (round (y i / 10)) (f (sh i (-round (y i / 10)) y)) := rfl
  set m := round (y i / 10)
  have hz' := Th_aux h hy m (by linarith)
  have hz := Om_mono J (show r - 1 ≤ r by linarith) hz'
  have h1 := h.d _ hz
  have h2 := coord_le h1 i
  rw [sh_same] at h2
  push_cast at h2
  have e1 : Rk J i r f f' (-m) (Th J i r f f' y) = f (sh i (-m) y) := by rw [e, Rk_neg h]
  rw [wd2 h m hy', e1, h.inv _ hz (Om_move hz' h1 (by linarith)), sh_add]
  · simp [sh_zero]
  · rw [e1]
    rw [abs_le] at h0 h2 ⊢
    constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]

lemma Th_inv' (h : Nr J r ε f f') {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1))
    (hy' : Th' J i r f f' y ∈ Om (insert i J) (r - 1)) :
    Th J i r f f' (Th' J i r f f' y) = y := by
  have := h.he; have := h.hr
  have h0 := Rk_round (i := i) h y
  have e : Th' J i r f f' y = sh i (round (y i / 10)) (f' (Rk J i r f f' (-round (y i / 10)) y)) := rfl
  set m := round (y i / 10)
  have hz' := Th'_aux h hy m (by linarith)
  have hz := Om_mono J (show r - 15/16 ≤ r by linarith) hz'
  have h1 := h.d' _ hz
  have h2 := coord_le h1 i
  have e1 : sh i (-m) (Th' J i r f f' y) = f' (Rk J i r f f' (-m) y) := by
    rw [e, sh_add]; simp [sh_zero]
  rw [wd1 h m (Om_mono _ (by linarith) hy'), e1, h.inv' _ hz (Om_move hz' h1 (by linarith)), Rk_neg' h]
  rw [e, sh_same]
  rw [abs_le] at h0 h2 ⊢
  constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]

lemma Th_eq (h : Nr J r ε f f') {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1))
    (h1 : |y i| ≤ 6.5) : Th J i r f f' y = f y := by
  rw [wd1 h 0 (Om_mono _ (by linarith) hy) (by simpa using h1), Rk_zero]; simp [sh_zero]

lemma Th_fix (h : Nr J r ε f f') {j : Fin n} (hj : j ≠ i) {κ : ℝ}
    (hf : ∀ x ∈ Om J r, κ ≤ |x j| → f x = x)
    {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1)) (hyj : κ ≤ |y j|) :
    Th J i r f f' y = y := by
  have := h.he; have := h.hr
  have hf' : ∀ x ∈ Om J r, κ ≤ |x j| → f' x = x := fun x hx hk => by
    have h1 := hf x hx hk
    have h2 := h.inv x hx (by rwa [h1])
    rwa [h1] at h2
  have hR : ∀ w : Fin n → ℝ, κ ≤ |w j| → RR J i r f f' w = sh i 1 w := by
    intro w hw
    have h1 : ph J i r f f' true w = pu J i r true w := by
      unfold ph
      split_ifs with h2
      · have hw0 : w ∈ Om J r := Om_mono J (by linarith) h2
        rw [hf' w hw0 hw, hf _ (pu_Om' h true hw0) (by rwa [pu_ne J i r _ _ hj])]
      · rw [pu_out J i r true (by linarith) (fun h3 => h2 (Om_mono J (by linarith) h3))]
    unfold RR
    rw [h1]
    have := pu_inv J i r true w
    simp only [Bool.not_true] at this
    rw [this]
  have hR' : ∀ w : Fin n → ℝ, κ ≤ |w j| → RR' J i r f f' w = sh i (-1) w := by
    intro w hw
    have h1 := hR (sh i (-1) w) (by rwa [sh_ne i _ _ hj])
    have h2 := RR_inv (i := i) h (sh i (-1) w)
    rw [h1, sh_add] at h2
    simpa [sh_zero] using h2
  have hI : ∀ (m : ℕ) (w : Fin n → ℝ), κ ≤ |w j| → (RR J i r f f')^[m] w = sh i m w := by
    intro m w hw
    induction m with
    | zero => simp [sh_zero]
    | succ m ih =>
      rw [iterate_succ_apply', ih, hR _ (by rwa [sh_ne i _ _ hj]), sh_add]
      congr 1; push_cast; ring
  have hI' : ∀ (m : ℕ) (w : Fin n → ℝ), κ ≤ |w j| → (RR' J i r f f')^[m] w = sh i (-m) w := by
    intro m w hw
    induction m with
    | zero => simp [sh_zero]
    | succ m ih =>
      rw [iterate_succ_apply', ih, hR' _ (by rwa [sh_ne i _ _ hj]), sh_add]
      congr 1; push_cast; ring
  have h0 := round_near (y i)
  unfold Th
  set m := round (y i / 10)
  have hz := Om_mono J (show r - 1 ≤ r by linarith) (Th_aux h hy m (by linarith))
  rw [hf _ hz (by rwa [sh_ne i _ _ hj])]
  unfold Rk
  rw [hI' _ _ (by rwa [sh_ne i _ _ hj]), hI _ _ (by rwa [sh_ne i _ _ hj, sh_ne i _ _ hj]),
    sh_add, sh_add]
  rw [show (m.toNat : ℤ) + -((-m).toNat : ℤ) + -m = 0 by omega, sh_zero]

end EK
end

section
/-! Wrapping for families -/

namespace EK
open Set Filter Topology Function

variable {n : ℕ} {P : Type} [TopologicalSpace P]

/-- a family of partially defined homeomorphisms converging to the identity -/
structure Gd (p0 : P) (J : Finset (Fin n)) (r : ℝ) (f f' : P → (Fin n → ℝ) → Fin n → ℝ) : Prop where
  near : ∀ ε > 0, ∀ᶠ p in 𝓝 p0, ∀ x ∈ Om J r, ‖f p x - x‖ ≤ ε ∧ ‖f' p x - x‖ ≤ ε
  inv : ∀ᶠ p in 𝓝 p0, ∀ x ∈ Om J r, (f p x ∈ Om J r → f' p (f p x) = x) ∧
    (f' p x ∈ Om J r → f p (f' p x) = x)
  cont : ∀ᶠ p in 𝓝 p0, ∀ x ∈ Om J r, ContinuousAt (fun q : P × (Fin n → ℝ) => f q.1 q.2) (p, x) ∧
    ContinuousAt (fun q : P × (Fin n → ℝ) => f' q.1 q.2) (p, x)

variable {p0 : P} {J : Finset (Fin n)} {i : Fin n} {r : ℝ} {f f' : P → (Fin n → ℝ) → Fin n → ℝ}

lemma Gd.nr (h : Gd p0 J r f f') (hr : 14 ≤ r) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2000) :
    ∀ᶠ p in 𝓝 p0, Nr J r ε (f p) (f' p) := by
  filter_upwards [h.near ε hε, h.inv] with p h1 h2
  exact ⟨hr, hε.le, hε', fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2,
    fun x hx => (h2 x hx).1, fun x hx => (h2 x hx).2⟩

lemma ev_fst {Y : Type*} [TopologicalSpace Y] {p1 : P} {Q : P → Prop} (h : ∀ᶠ p in 𝓝 p1, Q p) (w : Y) :
    ∀ᶠ q : P × Y in 𝓝 (p1, w), Q q.1 :=
  (continuousAt_fst (p := (p1, w))).tendsto.eventually h

section cont
variable {ε : ℝ} {p1 : P}

lemma isClosed_big (J : Finset (Fin n)) (s : ℝ) : IsClosed {x : Fin n → ℝ | ∀ l ∉ J, |x l| ≤ s} := by
  have : {x : Fin n → ℝ | ∀ l ∉ J, |x l| ≤ s} = ⋂ l : Fin n, {x : Fin n → ℝ | l ∉ J → |x l| ≤ s} := by
    ext x; simp
  rw [this]
  refine isClosed_iInter fun l => ?_
  by_cases h : l ∈ J
  · simp [h]
  · simp only [h, not_false_eq_true, true_imp_iff]
    exact isClosed_le (continuous_abs.comp (continuous_apply l)) continuous_const

variable (hn : ∀ᶠ p in 𝓝 p1, Nr J r ε (f p) (f' p))
  (hc : ∀ x ∈ Om J r, ContinuousAt (fun q : P × (Fin n → ℝ) => f q.1 q.2) (p1, x) ∧
    ContinuousAt (fun q : P × (Fin n → ℝ) => f' q.1 q.2) (p1, x))
include hn hc

lemma cont_ph (σ : Bool) (w : Fin n → ℝ) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => ph J i r (f q.1) (f' q.1) σ q.2) (p1, w) := by
  have h := hn.self_of_nhds
  have := h.he; have := h.hr; have := h.he0
  by_cases hw : w ∈ Om J (r - 1/8)
  · have hw0 : w ∈ Om J r := Om_mono J (by linarith) hw
    have h2 := h.d' w hw0
    have h3 : f' p1 w ∈ Om J r := Om_move hw h2 (by linarith)
    have h4 := pu_Om' (i := i) h σ h3
    have c1 := (hc w hw0).2
    have c2 : ContinuousAt (fun q : P × (Fin n → ℝ) => pu J i r σ (f' q.1 q.2)) (p1, w) :=
      (continuous_pu J i r σ).continuousAt.comp c1
    have c3 : ContinuousAt (fun q : P × (Fin n → ℝ) => f q.1 (pu J i r σ (f' q.1 q.2))) (p1, w) :=
      ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => f q.1 q.2)
        (f := fun q : P × (Fin n → ℝ) => (q.1, pu J i r σ (f' q.1 q.2))) (hc _ h4).1
        (continuousAt_fst.prodMk c2)
    refine c3.congr ?_
    have : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, w), q.2 ∈ Om J (r - 1/8) :=
      continuousAt_snd.eventually ((isOpen_Om J _).mem_nhds hw)
    filter_upwards [this] with q hq
    unfold ph; rw [if_pos hq]
  · have h5 : w ∉ {x : Fin n → ℝ | ∀ l ∉ J, |x l| ≤ r - 3/16} := fun h5 =>
      hw fun l hl => (h5 l hl).trans_lt (by linarith)
    have h6 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, w), q.2 ∈ {x : Fin n → ℝ | ∀ l ∉ J, |x l| ≤ r - 3/16}ᶜ :=
      continuousAt_snd.eventually ((isClosed_big J _).isOpen_compl.mem_nhds h5)
    have h7 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, w), Nr J r ε (f q.1) (f' q.1) :=
      by have := ev_fst hn (Y := Fin n → ℝ); exact this _
    refine continuousAt_snd.congr ?_
    filter_upwards [h6, h7] with q h6 h7
    exact (ph_id h7 σ fun h8 => h6 fun l hl => (h8 l hl).le).symm

lemma cont_RR (w : Fin n → ℝ) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => RR J i r (f q.1) (f' q.1) q.2) (p1, w) :=
  ((continuous_sh i 1).comp (continuous_pu J i r false)).continuousAt.comp (cont_ph hn hc true w)

lemma cont_RR' (w : Fin n → ℝ) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => RR' J i r (f q.1) (f' q.1) q.2) (p1, w) :=
  ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => ph J i r (f q.1) (f' q.1) false q.2)
    (f := fun q : P × (Fin n → ℝ) => (q.1, pu J i r true (sh i (-1) q.2))) (cont_ph hn hc false _)
    (continuousAt_fst.prodMk
      ((continuous_pu J i r true).comp ((continuous_sh i (-1)).comp continuous_snd)).continuousAt)

omit hn hc in
lemma cont_iter {g : P → (Fin n → ℝ) → Fin n → ℝ}
    (hg : ∀ w, ContinuousAt (fun q : P × (Fin n → ℝ) => g q.1 q.2) (p1, w)) (m : ℕ) (w : Fin n → ℝ) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => (g q.1)^[m] q.2) (p1, w) := by
  induction m with
  | zero => exact continuousAt_snd
  | succ m ih =>
    simp only [iterate_succ_apply']
    exact ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => g q.1 q.2)
      (f := fun q : P × (Fin n → ℝ) => (q.1, (g q.1)^[m] q.2)) (hg _) (continuousAt_fst.prodMk ih)

lemma cont_Rk (k : ℤ) (w : Fin n → ℝ) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => Rk J i r (f q.1) (f' q.1) k q.2) (p1, w) := by
  unfold Rk
  exact ContinuousAt.comp
    (g := fun q : P × (Fin n → ℝ) => (RR J i r (f q.1) (f' q.1))^[k.toNat] q.2)
    (f := fun q : P × (Fin n → ℝ) => (q.1, (RR' J i r (f q.1) (f' q.1))^[(-k).toNat] q.2))
    (cont_iter (g := fun p => RR J i r (f p) (f' p)) (cont_RR hn hc) _ _)
    (continuousAt_fst.prodMk (cont_iter (g := fun p => RR' J i r (f p) (f' p)) (cont_RR' hn hc) _ _))

lemma cont_Th {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1)) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => Th J i r (f q.1) (f' q.1) q.2) (p1, y) := by
  have h := hn.self_of_nhds
  have h0 := round_near (y i)
  set k := round (y i / 10)
  have hz := Om_mono J (show r - 1 ≤ r by linarith) (Th_aux h hy k (by linarith))
  have c1 : ContinuousAt (fun q : P × (Fin n → ℝ) => f q.1 (sh i (-k) q.2)) (p1, y) :=
    ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => f q.1 q.2)
      (f := fun q : P × (Fin n → ℝ) => (q.1, sh i (-k) q.2)) (hc _ hz).1
      (continuousAt_fst.prodMk ((continuous_sh i (-k)).comp continuous_snd).continuousAt)
  have c2 : ContinuousAt (fun q : P × (Fin n → ℝ) =>
      Rk J i r (f q.1) (f' q.1) k (f q.1 (sh i (-k) q.2))) (p1, y) :=
    ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => Rk J i r (f q.1) (f' q.1) k q.2)
      (f := fun q : P × (Fin n → ℝ) => (q.1, f q.1 (sh i (-k) q.2))) (cont_Rk hn hc k _)
      (continuousAt_fst.prodMk c1)
  refine c2.congr ?_
  have h6 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, y), q.2 ∈ Om (insert i J) (r - 1) :=
    continuousAt_snd.eventually ((isOpen_Om _ _).mem_nhds hy)
  have h7 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, y), Nr J r ε (f q.1) (f' q.1) :=
    by have := ev_fst hn (Y := Fin n → ℝ); exact this _
  have h8 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, y), |q.2 i - 10 * k| < 6.5 := by
    have c : Continuous fun q : P × (Fin n → ℝ) => |q.2 i - 10 * k| :=
      (((continuous_apply i).comp continuous_snd).sub continuous_const).abs
    exact c.continuousAt.eventually_lt_const (by show |y i - 10 * k| < 6.5; linarith)
  filter_upwards [h6, h7, h8] with q h6 h7 h8
  exact (wd1 h7 k (Om_mono _ (by linarith) h6) h8.le).symm

lemma cont_Th' {y : Fin n → ℝ} (hy : y ∈ Om (insert i J) (r - 1)) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => Th' J i r (f q.1) (f' q.1) q.2) (p1, y) := by
  have h := hn.self_of_nhds
  have h0 := Rk_round (i := i) h y
  set k := round (y i / 10)
  have hz := Om_mono J (show r - 15/16 ≤ r by linarith) (Th'_aux h hy k (by linarith))
  have c0 := cont_Rk (i := i) hn hc (-k) y
  have c1 : ContinuousAt (fun q : P × (Fin n → ℝ) =>
      f' q.1 (Rk J i r (f q.1) (f' q.1) (-k) q.2)) (p1, y) :=
    ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => f' q.1 q.2)
      (f := fun q : P × (Fin n → ℝ) => (q.1, Rk J i r (f q.1) (f' q.1) (-k) q.2)) (hc _ hz).2
      (continuousAt_fst.prodMk c0)
  have c2 := (continuous_sh i k).continuousAt.comp c1
  refine c2.congr ?_
  have h6 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, y), q.2 ∈ Om (insert i J) (r - 1) :=
    continuousAt_snd.eventually ((isOpen_Om _ _).mem_nhds hy)
  have h7 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, y), Nr J r ε (f q.1) (f' q.1) :=
    by have := ev_fst hn (Y := Fin n → ℝ); exact this _
  have h8 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, y), |Rk J i r (f q.1) (f' q.1) (-k) q.2 i| < 5.6 := by
    have c : ContinuousAt (fun q : P × (Fin n → ℝ) => |Rk J i r (f q.1) (f' q.1) (-k) q.2 i|) (p1, y) :=
      ((continuous_abs.comp (continuous_apply i)).continuousAt).comp c0
    exact c.eventually_lt_const (by show |Rk J i r (f p1) (f' p1) (-k) y i| < 5.6; linarith)
  filter_upwards [h6, h7, h8] with q h6 h7 h8
  exact (wd2 h7 k h6 h8.le).symm

end cont

lemma Gd.wrap (h : Gd p0 J r f f') (hr : 14 ≤ r) (i : Fin n) :
    Gd p0 (insert i J) (r - 1) (fun p => Th J i r (f p) (f' p)) (fun p => Th' J i r (f p) (f' p)) where
  near := by
    intro ε hε
    have h1 : 0 < min (1/2000) (ε/97) := lt_min (by norm_num) (by positivity)
    filter_upwards [h.nr hr h1 (min_le_left _ _)] with p hp x hx
    have h2 : 97 * min (1/2000) (ε/97) ≤ ε := by
      have := min_le_right (1/2000) (ε/97)
      linarith
    exact ⟨(Th_near hp hx).trans h2, (Th'_near hp hx).trans h2⟩
  inv := by
    filter_upwards [h.nr hr (ε := 1/2000) (by norm_num) le_rfl] with p hp x hx
    exact ⟨Th_inv hp hx, Th_inv' hp hx⟩
  cont := by
    filter_upwards [(h.nr hr (ε := 1/2000) (by norm_num) le_rfl).eventually_nhds, h.cont] with p hp hc x hx
    exact ⟨cont_Th hp hc hx, cont_Th' hp hc hx⟩

/-- wrap several coordinates -/
lemma Gd.wrapAll {S : Finset (Fin n)} (h : Gd p0 S r f f') (T : Finset (Fin n)) (hST : Disjoint T S)
    (hr : 14 + T.card ≤ r) (κ : ℝ) (hf : ∀ᶠ p in 𝓝 p0, ∀ j ∈ S, ∀ x ∈ Om S r, κ ≤ |x j| → f p x = x) :
    ∃ g g', Gd p0 (T ∪ S) (r - T.card) g g' ∧
      (∀ᶠ p in 𝓝 p0, ∀ y ∈ Om (T ∪ S) (r - T.card), (∀ l ∉ S, |y l| ≤ 6) → g p y = f p y) ∧
      (∀ᶠ p in 𝓝 p0, ∀ j ∈ S, ∀ x ∈ Om (T ∪ S) (r - T.card), κ ≤ |x j| → g p x = x) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨f, f', by simpa using h, by simp, by simpa using hf⟩
  | insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hr ⊢
    push_cast at hr ⊢
    rw [Finset.disjoint_insert_left] at hST
    obtain ⟨g, g', h1, h2, h3⟩ := ih hST.2 (by linarith)
    have hr' : 14 ≤ r - T.card := by linarith
    have e : r - (T.card + 1) = r - T.card - 1 := by ring
    rw [e, Finset.insert_union]
    have hnr := h1.nr hr' (ε := 1/2000) (by norm_num) le_rfl
    refine ⟨_, _, h1.wrap hr' i, ?_, ?_⟩
    · filter_upwards [hnr, h2] with p hp h2 y hy hyl
      have h4 := hyl i hST.1
      rw [Th_eq hp hy (by linarith)]
      refine h2 y ?_ hyl
      exact Om_of_insert _ i hy (by linarith) (by linarith)
    · filter_upwards [hnr, h3] with p hp h3 j hj x hx hxj
      exact Th_fix hp (j := j) (by rintro rfl; exact hST.1 hj) (fun x hx h => h3 j hj x hx h) hx hxj

end EK
end

section
/-! Compression of a bounded family into a ball -/

namespace EK
open Set Filter Topology Function

/-- a family of homeomorphisms of `Y` through the identity -/
structure Fam {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (p0 : P)
    (F F' : P → Y → Y) : Prop where
  zero : ∀ x, F p0 x = x
  inv : ∀ᶠ p in 𝓝 p0, LeftInverse (F' p) (F p) ∧ LeftInverse (F p) (F' p)
  cont : ∀ᶠ p in 𝓝 p0, ∀ x, ContinuousAt (fun q : P × Y => F q.1 q.2) (p, x) ∧
    ContinuousAt (fun q : P × Y => F' q.1 q.2) (p, x)

variable {n : ℕ} {P : Type} [TopologicalSpace P]

noncomputable def ca (t : ℝ) : ℝ := (3 - 1/(max t 2 - 1)) / max t 2
noncomputable def cb (s : ℝ) : ℝ := (1 + 1/(3 - max s 2)) / max s 2

lemma ca_small {t : ℝ} (h : t ≤ 2) : ca t = 1 := by
  unfold ca; rw [max_eq_right h]; norm_num
lemma cb_small {t : ℝ} (h : t ≤ 2) : cb t = 1 := by
  unfold cb; rw [max_eq_right h]; norm_num
lemma ca_big {t : ℝ} (h : 2 ≤ t) : ca t = (3 - 1/(t-1)) / t := by
  unfold ca; rw [max_eq_left h]
lemma cb_big {t : ℝ} (h : 2 ≤ t) : cb t = (1 + 1/(3-t)) / t := by
  unfold cb; rw [max_eq_left h]

lemma ca_pos (t : ℝ) : 0 < ca t := by
  unfold ca
  have h : 2 ≤ max t 2 := le_max_right _ _
  have : 1/(max t 2 - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  apply div_pos <;> linarith

lemma cb_one_le {s : ℝ} (hs : s < 3) : 1 ≤ cb s := by
  rcases le_total s 2 with h | h
  · rw [cb_small h]
  · rw [cb_big h, le_div_iff₀ (by linarith)]
    have h3 : 0 < 3 - s := by linarith
    have : s - 1 ≤ 1/(3-s) := by rw [le_div_iff₀ h3]; nlinarith
    linarith

lemma ca_mul {t : ℝ} (ht : 0 ≤ t) : ca t * t < 3 ∧ cb (ca t * t) * ca t = 1 := by
  rcases le_total t 2 with h | h
  · rw [ca_small h, one_mul, cb_small h]; constructor <;> linarith
  · have h1 : 0 < t - 1 := by linarith
    have h2 : 1/(t-1) ≤ 1 := by rw [div_le_one h1]; linarith
    have h3 : 0 < 1/(t-1) := by positivity
    have e : ca t * t = 3 - 1/(t-1) := by rw [ca_big h]; field_simp
    rw [e]
    refine ⟨by linarith, ?_⟩
    have e2 : cb (3 - 1/(t-1)) * (3 - 1/(t-1)) = t := by
      rw [cb_big (by linarith), div_mul_cancel₀ _ (by linarith)]
      rw [sub_sub_cancel, one_div_one_div]; ring
    have e3 : ca t = (3 - 1/(t-1)) / t := ca_big h
    rw [e3, ← mul_div_assoc, e2, div_self (by linarith)]

lemma cb_mul {s : ℝ} (h0 : 0 ≤ s) (hs : s < 3) : ca (cb s * s) * cb s = 1 := by
  rcases le_total s 2 with h | h
  · rw [cb_small h, one_mul, ca_small h]; norm_num
  · have h1 : 0 < 3 - s := by linarith
    have h2 : 1 ≤ 1/(3-s) := by rw [le_div_iff₀ h1]; linarith
    have e : cb s * s = 1 + 1/(3-s) := by rw [cb_big h]; field_simp
    have e2 : ca (1 + 1/(3-s)) * (1 + 1/(3-s)) = s := by
      rw [ca_big (by linarith), div_mul_cancel₀ _ (by linarith)]
      rw [add_sub_cancel_left, one_div_one_div]; ring
    rw [e]
    rw [cb_big h, ← mul_div_assoc, e2, div_self (by linarith)]

noncomputable def rho (y : Fin n → ℝ) : Fin n → ℝ := ca ‖y‖ • y
noncomputable def qq (x : Fin n → ℝ) : Fin n → ℝ := cb ‖x‖ • x

lemma norm_rho (y : Fin n → ℝ) : ‖rho y‖ = ca ‖y‖ * ‖y‖ := by
  unfold rho; rw [norm_smul, Real.norm_of_nonneg (ca_pos _).le]
lemma rho_lt (y : Fin n → ℝ) : ‖rho y‖ < 3 := by rw [norm_rho]; exact (ca_mul (norm_nonneg _)).1
lemma norm_qq {x : Fin n → ℝ} (h : ‖x‖ < 3) : ‖qq x‖ = cb ‖x‖ * ‖x‖ := by
  unfold qq; rw [norm_smul, Real.norm_of_nonneg (by linarith [cb_one_le h])]
lemma qq_rho (y : Fin n → ℝ) : qq (rho y) = y := by
  conv_lhs => unfold qq
  rw [norm_rho]; unfold rho
  rw [smul_smul, (ca_mul (norm_nonneg y)).2, one_smul]
lemma rho_qq {x : Fin n → ℝ} (h : ‖x‖ < 3) : rho (qq x) = x := by
  conv_lhs => unfold rho
  rw [norm_qq h]; unfold qq
  rw [smul_smul, cb_mul (norm_nonneg x) h, one_smul]
lemma rho_small {y : Fin n → ℝ} (h : ‖y‖ ≤ 2) : rho y = y := by
  unfold rho; rw [ca_small h, one_smul]
lemma qq_small {y : Fin n → ℝ} (h : ‖y‖ ≤ 2) : qq y = y := by
  unfold qq; rw [cb_small h, one_smul]

lemma continuous_rho : Continuous (rho (n := n)) := by
  unfold rho ca
  have h : ∀ y : Fin n → ℝ, 2 ≤ max ‖y‖ 2 := fun y => le_max_right _ _
  have hm : Continuous fun y : Fin n → ℝ => max ‖y‖ 2 := continuous_norm.max continuous_const
  refine Continuous.smul (Continuous.div (continuous_const.sub
    (continuous_const.div (hm.sub continuous_const) ?_)) hm ?_) continuous_id
  · intro y; have := h y; simp only [Pi.sub_apply]; linarith
  · intro y; have := h y; linarith

lemma continuousAt_qq {x : Fin n → ℝ} (hx : ‖x‖ < 3) : ContinuousAt (qq (n := n)) x := by
  unfold qq cb
  have h : ∀ y : Fin n → ℝ, 2 ≤ max ‖y‖ 2 := fun y => le_max_right _ _
  have hm : Continuous fun y : Fin n → ℝ => max ‖y‖ 2 := continuous_norm.max continuous_const
  refine ContinuousAt.smul (ContinuousAt.div (continuousAt_const.add
    (continuousAt_const.div (continuousAt_const.sub hm.continuousAt) ?_)) hm.continuousAt ?_) continuousAt_id
  · have : max ‖x‖ 2 < 3 := max_lt hx (by norm_num)
    simp only [Pi.sub_apply]; linarith
  · have := h x; linarith

lemma rho_near {y y' : Fin n → ℝ} (h5 : 5 ≤ ‖y‖) (h : ‖y' - y‖ ≤ 1) :
    ‖rho y' - rho y‖ ≤ 8 * (1/(‖y‖-1)) := by
  set t := ‖y‖ with ht
  set t' := ‖y'‖ with ht'
  have h1 : |t' - t| ≤ 1 := (abs_norm_sub_norm_le y' y).trans h
  rw [abs_le] at h1
  have p1 : 0 < t - 1 := by linarith
  have p2 : 0 < t' := by linarith
  have p3 : 0 < t' - 1 := by linarith
  have p4 : 0 < t := by linarith
  have e : rho y' - rho y = ca t' • (y' - y) + (ca t' - ca t) • y := by
    unfold rho; rw [smul_sub, sub_smul]; abel
  have a1 : ca t' ≤ 3 * (1/(t-1)) := by
    rw [ca_big (by linarith), mul_one_div, div_le_div_iff₀ p2 p1]
    have : 0 < 1/(t'-1) := by positivity
    nlinarith
  have a2 : |ca t' - ca t| * t ≤ 5 * (1/(t-1)) := by
    have e1 : ca t' - ca t = 3*(t - t')/(t*t') - (1/(t'*(t'-1)) - 1/(t*(t-1))) := by
      rw [ca_big (by linarith), ca_big (by linarith)]
      field_simp
      ring
    have b1 : |3*(t - t')/(t*t')| * t ≤ 3 * (1/(t-1)) := by
      rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 3 by norm_num), abs_of_pos (show 0 < t*t' by positivity)]
      have : |t - t'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) p1]
      have h7 : |t - t'| * (t - 1) ≤ 1 * t' := mul_le_mul this (by linarith) p1.le (by norm_num)
      nlinarith
    have b2 : |1/(t'*(t'-1)) - 1/(t*(t-1))| * t ≤ 2 * (1/(t-1)) := by
      have c1 : 0 < 1/(t'*(t'-1)) := by positivity
      have c2 : 0 < 1/(t*(t-1)) := by positivity
      have c3 : 1/(t'*(t'-1)) * t ≤ 2 * (1/(t-1)) := by
        rw [mul_one_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) p1]
        nlinarith
      have c4 : 1/(t*(t-1)) * t ≤ 2 * (1/(t-1)) := by
        rw [mul_one_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) p1]
        nlinarith
      rcases abs_cases (1/(t'*(t'-1)) - 1/(t*(t-1))) with ⟨h8, _⟩ | ⟨h8, _⟩ <;> rw [h8] <;> nlinarith
    rw [e1]
    have := abs_sub (3*(t - t')/(t*t')) (1/(t'*(t'-1)) - 1/(t*(t-1)))
    nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (ca_pos _).le, Real.norm_eq_abs]
  have a3 : ca t' * ‖y' - y‖ ≤ ca t' * 1 := mul_le_mul_of_nonneg_left h (ca_pos _).le
  linarith

/-- compressed map -/
noncomputable def cmp (g : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  if ‖x‖ < 3 then rho (g (qq x)) else x

lemma cmp_big (g : (Fin n → ℝ) → Fin n → ℝ) {x : Fin n → ℝ} (h : 3 ≤ ‖x‖) : cmp g x = x := by
  unfold cmp; rw [if_neg (not_lt.2 h)]

lemma cmp_inv {g g' : (Fin n → ℝ) → Fin n → ℝ} (h : LeftInverse g' g) :
    LeftInverse (cmp g') (cmp g) := by
  intro x
  by_cases hx : ‖x‖ < 3
  · have e : cmp g x = rho (g (qq x)) := by unfold cmp; rw [if_pos hx]
    rw [e]
    unfold cmp
    rw [if_pos (rho_lt _), qq_rho, h, rho_qq hx]
  · rw [cmp_big g (not_lt.1 hx), cmp_big g' (not_lt.1 hx)]

lemma cont_cmp {g : P → (Fin n → ℝ) → Fin n → ℝ} {p1 : P}
    (hb : ∀ᶠ p in 𝓝 p1, ∀ x, ‖g p x - x‖ ≤ 1)
    (hc : ∀ x, ContinuousAt (fun q : P × (Fin n → ℝ) => g q.1 q.2) (p1, x)) (x : Fin n → ℝ) :
    ContinuousAt (fun q : P × (Fin n → ℝ) => cmp (g q.1) q.2) (p1, x) := by
  have cn : Continuous fun q : P × (Fin n → ℝ) => ‖q.2‖ := continuous_norm.comp continuous_snd
  by_cases hx : ‖x‖ < 3
  · have c1 : ContinuousAt (fun q : P × (Fin n → ℝ) => g q.1 (qq q.2)) (p1, x) :=
      ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => g q.1 q.2)
        (f := fun q : P × (Fin n → ℝ) => (q.1, qq q.2)) (hc _)
        (continuousAt_fst.prodMk (ContinuousAt.comp (g := qq) (f := Prod.snd) (continuousAt_qq hx)
          continuousAt_snd))
    refine (continuous_rho.continuousAt.comp c1).congr ?_
    have h1 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, x), ‖q.2‖ < 3 :=
      cn.continuousAt.eventually_lt_const hx
    filter_upwards [h1] with q h1
    simp only [cmp, if_pos h1, comp_apply]
  · have hx' := not_lt.1 hx
    have key : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, x),
        ‖cmp (g q.1) q.2 - q.2‖ ≤ 8 * max 0 (3 - ‖q.2‖) := by
      have h1 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p1, x), 11/4 < ‖q.2‖ :=
        cn.continuousAt.eventually_const_lt (by show 11/4 < ‖x‖; linarith)
      have h2 := ev_fst hb x
      filter_upwards [h1, h2] with q h1 h2
      by_cases h3 : ‖q.2‖ < 3
      · have e : cmp (g q.1) q.2 = rho (g q.1 (qq q.2)) := by unfold cmp; rw [if_pos h3]
        have h4 : 0 < 3 - ‖q.2‖ := by linarith
        have e2 : ‖qq q.2‖ = 1 + 1/(3 - ‖q.2‖) := by
          rw [norm_qq h3, cb_big (by linarith)]; field_simp
        have h5 : 4 ≤ 1/(3 - ‖q.2‖) := by rw [le_div_iff₀ h4]; linarith
        have h6 := rho_near (y := qq q.2) (y' := g q.1 (qq q.2)) (by rw [e2]; linarith) (h2 _)
        rw [rho_qq h3, e2, add_sub_cancel_left, one_div_one_div] at h6
        rw [e, max_eq_right h4.le]
        exact h6
      · rw [cmp_big _ (not_lt.1 h3)]; simp
    have lim : Tendsto (fun q : P × (Fin n → ℝ) => cmp (g q.1) q.2 - q.2) (𝓝 (p1, x)) (𝓝 0) := by
      refine squeeze_zero_norm' key ?_
      have : Continuous fun q : P × (Fin n → ℝ) => 8 * max 0 (3 - ‖q.2‖) :=
        continuous_const.mul (continuous_const.max (continuous_const.sub cn))
      have h2 := this.tendsto (p1, x)
      rw [show 8 * max 0 (3 - ‖x‖) = 0 by rw [max_eq_left (by linarith)]; ring] at h2
      exact h2
    have lim2 := lim.add (continuousAt_snd (p := (p1, x))).tendsto
    unfold ContinuousAt
    simp only []
    rw [cmp_big _ hx']
    simpa using lim2

lemma Gd.compress {p0 : P} {r : ℝ} {g g' : P → (Fin n → ℝ) → Fin n → ℝ}
    (h : Gd p0 Finset.univ r g g') : Fam p0 (fun p => cmp (g p)) (fun p => cmp (g' p)) := by
  have hO : ∀ x : Fin n → ℝ, x ∈ Om Finset.univ r := fun x l hl => absurd (Finset.mem_univ l) hl
  have hz : ∀ x, g p0 x = x := by
    intro x
    have : ‖g p0 x - x‖ ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε hε =>
      ((h.near ε hε).self_of_nhds x (hO x)).1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨fun x => ?_, ?_, ?_⟩
  · by_cases hx : ‖x‖ < 3
    · unfold cmp; rw [if_pos hx, hz, rho_qq hx]
    · exact cmp_big _ (not_lt.1 hx)
  · filter_upwards [h.inv] with p hp
    exact ⟨cmp_inv fun x => (hp x (hO x)).1 (hO _), cmp_inv fun x => (hp x (hO x)).2 (hO _)⟩
  · filter_upwards [(h.near 1 one_pos).eventually_nhds, h.cont] with p hp hc x
    exact ⟨cont_cmp (hp.mono fun p h x => (h x (hO x)).1) (fun x => (hc x (hO x)).1) x,
      cont_cmp (hp.mono fun p h x => (h x (hO x)).2) (fun x => (hc x (hO x)).2) x⟩

lemma cmp_small {g : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} (h : ‖x‖ ≤ 3/2)
    (hg : ‖g x - x‖ ≤ 1/2) : cmp g x = g x := by
  unfold cmp
  rw [if_pos (by linarith), qq_small (by linarith), rho_small]
  have := norm_sub_norm_le (g x) x
  linarith

lemma cmp_fix {g : (Fin n → ℝ) → Fin n → ℝ} {κ : ℝ} {j : Fin n}
    (hg : ∀ x, κ ≤ |x j| → g x = x) {x : Fin n → ℝ} (h : κ ≤ |x j|) : cmp g x = x := by
  unfold cmp
  split_ifs with h3
  · rw [hg, rho_qq h3]
    unfold qq
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith [cb_one_le h3])]
    nlinarith [cb_one_le h3, abs_nonneg (x j)]
  · rfl

end EK
end

section
/-! The handle lemma -/

namespace EK
open Set Filter Topology Function

variable {n : ℕ} {P : Type} [TopologicalSpace P]

lemma ev_ball {ε : ℝ} (hε : 0 < ε) {X : Type} [TopologicalSpace X] {Z : Type}
    [SeminormedAddCommGroup Z] {f g : X → Z} {a : X} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : f a = g a) : ∀ᶠ x in 𝓝 a, ‖f x - g x‖ ≤ ε := by
  have h1 : ContinuousAt (fun x => ‖f x - g x‖) a := (hf.sub hg).norm
  have h2 : ‖f a - g a‖ < ε := by rw [h]; simpa using hε
  filter_upwards [h1.eventually_lt_const h2] with x hx using hx.le

/-- transplant a compactly supported family through a chart -/
lemma transplant {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (psi : OpenPartialHomeomorph Y (Fin n → ℝ)) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKt : K ⊆ psi.target) {p0 : P} {H H' : P → (Fin n → ℝ) → Fin n → ℝ} (hH : Fam p0 H H')
    (hs : ∀ᶠ p in 𝓝 p0, ∀ x ∉ K, H p x = x) :
    ∃ G G' : P → Y → Y, Fam p0 G G' ∧ (∀ᶠ p in 𝓝 p0, ∀ y ∉ psi.symm '' K, G p y = y) ∧
      ∀ p, ∀ x ∈ psi.target, G p (psi.symm x) = psi.symm (H p x) := by
  classical
  have hs' : ∀ᶠ p in 𝓝 p0, ∀ x ∉ K, H' p x = x := by
    filter_upwards [hs, hH.inv] with p h1 h2 x hx
    conv_lhs => rw [← h1 x hx]
    exact h2.1 x
  have hCc : IsCompact (psi.symm '' K) :=
    hK.image_of_continuousOn (psi.continuousOn_symm.mono hKt)
  have hCs : psi.symm '' K ⊆ psi.source := by
    rintro _ ⟨x, hx, rfl⟩; exact psi.map_target (hKt hx)
  have key : ∀ {H H' : P → (Fin n → ℝ) → Fin n → ℝ}, Fam p0 H H' →
      (∀ᶠ p in 𝓝 p0, ∀ x ∉ K, H p x = x) →
      (∀ᶠ p in 𝓝 p0, ∀ x ∈ psi.target, H p x ∈ psi.target) ∧
      (∀ᶠ p in 𝓝 p0, ∀ y ∉ psi.symm '' K,
        (if y ∈ psi.source then psi.symm (H p (psi y)) else y) = y) ∧
      (∀ᶠ p in 𝓝 p0, ∀ y, ContinuousAt (fun q : P × Y =>
        if q.2 ∈ psi.source then psi.symm (H q.1 (psi q.2)) else q.2) (p, y)) := by
    intro H H' hH hs
    have h1 : ∀ᶠ p in 𝓝 p0, ∀ x ∈ psi.target, H p x ∈ psi.target := by
      filter_upwards [hs, hH.inv] with p h1 h2 x hx
      by_cases hxK : H p x ∈ K
      · exact hKt hxK
      · have := h2.1.injective (h1 _ hxK)
        rwa [this]
    have h2 : ∀ᶠ p in 𝓝 p0, ∀ y ∉ psi.symm '' K,
        (if y ∈ psi.source then psi.symm (H p (psi y)) else y) = y := by
      filter_upwards [hs] with p h1 y hy
      split_ifs with h
      · have : psi y ∉ K := fun hh => hy ⟨_, hh, psi.left_inv h⟩
        rw [h1 _ this, psi.left_inv h]
      · rfl
    refine ⟨h1, h2, ?_⟩
    filter_upwards [h1, h2.eventually_nhds, hH.cont] with p h1 h2 h3 y
    by_cases hy : y ∈ psi.source
    · have c1 : ContinuousAt (fun q : P × Y => H q.1 (psi q.2)) (p, y) :=
        ContinuousAt.comp (g := fun q : P × (Fin n → ℝ) => H q.1 q.2)
          (f := fun q : P × Y => (q.1, psi q.2)) (h3 _).1
          (continuousAt_fst.prodMk (ContinuousAt.comp (g := psi) (f := Prod.snd)
            (psi.continuousAt hy) continuousAt_snd))
      have c2 : ContinuousAt (fun q : P × Y => psi.symm (H q.1 (psi q.2))) (p, y) :=
        ContinuousAt.comp (g := psi.symm) (f := fun q : P × Y => H q.1 (psi q.2))
          (psi.continuousAt_symm (h1 _ (psi.map_source hy))) c1
      refine c2.congr ?_
      have : ∀ᶠ q : P × Y in 𝓝 (p, y), q.2 ∈ psi.source :=
        continuousAt_snd (psi.open_source.mem_nhds hy)
      filter_upwards [this] with q hq
      rw [if_pos hq]
    · have hyC : y ∉ psi.symm '' K := fun h => hy (hCs h)
      refine continuousAt_snd.congr ?_
      have e1 : ∀ᶠ q : P × Y in 𝓝 (p, y), q.2 ∈ (psi.symm '' K)ᶜ :=
        continuousAt_snd (hCc.isClosed.isOpen_compl.mem_nhds hyC)
      filter_upwards [e1, ev_fst h2 y] with q hq h4
      exact (h4 _ hq).symm
  have hH' : Fam p0 H' H := by
    refine ⟨fun x => ?_, hH.inv.mono fun p h => ⟨h.2, h.1⟩, hH.cont.mono fun p h x => ⟨(h x).2, (h x).1⟩⟩
    conv_lhs => rw [← hH.zero x]
    exact hH.inv.self_of_nhds.1 x
  obtain ⟨a1, a2, a3⟩ := key hH hs
  obtain ⟨b1, b2, b3⟩ := key hH' hs'
  have inv : ∀ {H H' : P → (Fin n → ℝ) → Fin n → ℝ} {p : P}, (∀ x ∈ psi.target, H p x ∈ psi.target) →
      LeftInverse (H' p) (H p) → LeftInverse
        (fun y => if y ∈ psi.source then psi.symm (H' p (psi y)) else y)
        (fun y => if y ∈ psi.source then psi.symm (H p (psi y)) else y) := by
    intro H H' p h1 h2 y
    by_cases hy : y ∈ psi.source
    · have := h1 _ (psi.map_source hy)
      simp only [if_pos hy, if_pos (psi.map_target this)]
      rw [psi.right_inv this, h2, psi.left_inv hy]
    · simp only [if_neg hy]
  refine ⟨fun p y => if y ∈ psi.source then psi.symm (H p (psi y)) else y,
    fun p y => if y ∈ psi.source then psi.symm (H' p (psi y)) else y, ⟨?_, ?_, ?_⟩, a2, ?_⟩
  · intro y
    split_ifs with h
    · rw [hH.zero, psi.left_inv h]
    · rfl
  · filter_upwards [a1, b1, hH.inv] with p h1 h2 h3
    exact ⟨inv h1 h3.1, inv h2 h3.2⟩
  · filter_upwards [a3, b3] with p h1 h2 y using ⟨h1 y, h2 y⟩
  · intro p x hx
    simp only [if_pos (psi.map_target hx), psi.right_inv hx]

lemma isCompact_box (S : Finset (Fin n)) (a b : ℝ) :
    IsCompact {x : Fin n → ℝ | (∀ j ∈ S, |x j| ≤ a) ∧ ∀ i ∉ S, |x i| ≤ b} := by
  have : {x : Fin n → ℝ | (∀ j ∈ S, |x j| ≤ a) ∧ ∀ i ∉ S, |x i| ≤ b} =
      Set.pi univ fun i => if i ∈ S then Icc (-a) a else Icc (-b) b := by
    ext x
    simp only [mem_setOf_eq, Set.mem_pi, mem_univ, true_implies, abs_le]
    constructor
    · intro h i
      split_ifs with hi
      · exact h.1 i hi
      · exact h.2 i hi
    · intro h
      constructor
      · intro i hi; have := h i; rwa [if_pos hi] at this
      · intro i hi; have := h i; rwa [if_neg hi] at this
  rw [this]
  refine isCompact_univ_pi fun i => ?_
  split_ifs <;> exact isCompact_Icc

open Classical in
/-- chart representative of a family, cut off outside of the cell -/
noncomputable def crep {Y : Type} [TopologicalSpace Y] (psi : OpenPartialHomeomorph Y (Fin n → ℝ))
    (S : Finset (Fin n)) (F : P → Y → Y) (p : P) (x : Fin n → ℝ) : Fin n → ℝ :=
  if ∀ j ∈ S, |x j| < 1 then psi (F p (psi.symm x)) else x

lemma crep_props {Y : Type} [TopologicalSpace Y] (psi : OpenPartialHomeomorph Y (Fin n → ℝ))
    (S : Finset (Fin n)) {κ lam R r : ℝ} (hκ : κ < 1) (hlam : 1 < lam) (hr : r ≤ R)
    (hT : ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ lam) → (∀ i ∉ S, |x i| ≤ R) → x ∈ psi.target)
    {p0 : P} {F F' : P → Y → Y} (hF : Fam p0 F F')
    (hfix : ∀ᶠ p in 𝓝 p0, ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ lam) → (∀ i ∉ S, |x i| ≤ R) →
      (∃ j ∈ S, κ ≤ |x j|) → F p (psi.symm x) = psi.symm x) :
    (∀ ε > 0, ∀ᶠ p in 𝓝 p0, ∀ x ∈ Om S r, ‖crep psi S F p x - x‖ ≤ ε) ∧
    (∀ᶠ p in 𝓝 p0, ∀ x ∈ Om S r, (∀ j ∈ S, |x j| ≤ lam) → F p (psi.symm x) ∈ psi.source) ∧
    (∀ᶠ p in 𝓝 p0, ∀ x ∈ Om S r, crep psi S F p x ∈ Om S r →
      crep psi S F' p (crep psi S F p x) = x) ∧
    (∀ᶠ p in 𝓝 p0, ∀ j ∈ S, ∀ x ∈ Om S r, κ ≤ |x j| → crep psi S F p x = x) ∧
    (∀ᶠ p in 𝓝 p0, ∀ x ∈ Om S r,
      ContinuousAt (fun q : P × (Fin n → ℝ) => crep psi S F q.1 q.2) (p, x)) := by
  have hKc := isCompact_box (n := n) S lam R
  have csym : ∀ p : P, ∀ x ∈ psi.target,
      (∀ y, ContinuousAt (fun q : P × Y => F q.1 q.2) (p, y)) →
      ContinuousAt (fun q : P × (Fin n → ℝ) => F q.1 (psi.symm q.2)) (p, x) := fun p x hx hc =>
    ContinuousAt.comp (g := fun q : P × Y => F q.1 q.2)
      (f := fun q : P × (Fin n → ℝ) => (q.1, psi.symm q.2)) (hc _)
      (continuousAt_fst.prodMk (ContinuousAt.comp (g := psi.symm) (f := Prod.snd)
        (psi.continuousAt_symm hx) continuousAt_snd))
  have hc0 : ∀ y, ContinuousAt (fun q : P × Y => F q.1 q.2) (p0, y) :=
    fun y => (hF.cont.self_of_nhds y).1
  have src : ∀ᶠ p in 𝓝 p0, ∀ x ∈ {x : Fin n → ℝ | (∀ j ∈ S, |x j| ≤ lam) ∧ ∀ i ∉ S, |x i| ≤ R},
      F p (psi.symm x) ∈ psi.source := by
    refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxt := hT x hx.1 hx.2
    refine (csym p0 x hxt hc0) (psi.open_source.mem_nhds ?_)
    simp only [hF.zero]
    exact psi.map_target hxt
  have hOm : ∀ {x}, x ∈ Om S r → ∀ i ∉ S, |x i| ≤ R := fun hx i hi => (hx i hi).le.trans hr
  have near : ∀ ε > 0, ∀ᶠ p in 𝓝 p0, ∀ x ∈ Om S r, ‖crep psi S F p x - x‖ ≤ ε := by
    intro ε hε
    have : ∀ᶠ p in 𝓝 p0, ∀ x ∈ {x : Fin n → ℝ | (∀ j ∈ S, |x j| ≤ lam) ∧ ∀ i ∉ S, |x i| ≤ R},
        ‖psi (F p (psi.symm x)) - x‖ ≤ ε := by
      refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
      have hxt := hT x hx.1 hx.2
      refine ev_ball hε (f := fun q : P × (Fin n → ℝ) => psi (F q.1 (psi.symm q.2)))
        (g := Prod.snd) (a := (p0, x)) ?_ continuousAt_snd ?_
      · refine ContinuousAt.comp (g := psi) (f := fun q : P × (Fin n → ℝ) => F q.1 (psi.symm q.2))
          (psi.continuousAt ?_) (csym p0 x hxt hc0)
        simp only [hF.zero]
        exact psi.map_target hxt
      · simp only [hF.zero]
        exact psi.right_inv hxt
    filter_upwards [this] with p hp x hx
    unfold crep
    split_ifs with h
    · exact hp x ⟨fun j hj => (h j hj).le.trans hlam.le, hOm hx⟩
    · simpa using hε.le
  have fix : ∀ᶠ p in 𝓝 p0, ∀ j ∈ S, ∀ x ∈ Om S r, κ ≤ |x j| → crep psi S F p x = x := by
    filter_upwards [hfix] with p hp j hj x hx hxj
    unfold crep
    split_ifs with h
    · have h1 : ∀ j ∈ S, |x j| ≤ lam := fun j hj => (h j hj).le.trans hlam.le
      rw [hp x h1 (hOm hx) ⟨j, hj, hxj⟩, psi.right_inv (hT x h1 (hOm hx))]
    · rfl
  refine ⟨near, src.mono fun p h x hx h1 => h x ⟨h1, hOm hx⟩, ?_, fix, ?_⟩
  · filter_upwards [near (lam - 1) (by linarith), src, hfix, hF.inv] with p h1 h2 h3 h4 x hx hz
    by_cases h : ∀ j ∈ S, |x j| < 1
    · have hxl : ∀ j ∈ S, |x j| ≤ lam := fun j hj => (h j hj).le.trans hlam.le
      have e : crep psi S F p x = psi (F p (psi.symm x)) := by unfold crep; rw [if_pos h]
      have hs := h2 x ⟨hxl, hOm hx⟩
      have hxt := hT x hxl (hOm hx)
      set z := crep psi S F p x with hzdef
      have hz1 : ∀ j ∈ S, |z j| ≤ lam := by
        intro j hj
        have a1 := coord_le (h1 x hx) j
        have a2 := h j hj
        have a3 : |z j| ≤ |z j - x j| + |x j| := by
          have := abs_add_le (z j - x j) (x j); simpa using this
        linarith
      have ez : psi.symm z = F p (psi.symm x) := by rw [e, psi.left_inv hs]
      have hz2 : ∀ j ∈ S, |z j| < 1 := by
        intro j hj
        by_contra hcon
        have a1 := h3 z hz1 (hOm hz) ⟨j, hj, by linarith [not_lt.1 hcon]⟩
        rw [ez] at a1
        have a2 := h4.1.injective a1
        have a3 : z = x := by rw [e, a2, psi.right_inv hxt]
        rw [a3] at hcon
        exact hcon (h j hj)
      unfold crep
      rw [if_pos hz2, ez, h4.1, psi.right_inv hxt]
    · have e : crep psi S F p x = x := by unfold crep; rw [if_neg h]
      rw [e]; unfold crep; rw [if_neg h]
  · filter_upwards [src, hF.cont, fix.eventually_nhds] with p h1 h2 h3 x hx
    by_cases h : ∀ j ∈ S, |x j| < 1
    · have hxl : ∀ j ∈ S, |x j| ≤ lam := fun j hj => (h j hj).le.trans hlam.le
      have hxt := hT x hxl (hOm hx)
      have c : ContinuousAt (fun q : P × (Fin n → ℝ) => psi (F q.1 (psi.symm q.2))) (p, x) :=
        ContinuousAt.comp (g := psi) (f := fun q : P × (Fin n → ℝ) => F q.1 (psi.symm q.2))
          (psi.continuousAt (h1 x ⟨hxl, hOm hx⟩)) (csym p x hxt fun y => (h2 y).1)
      refine c.congr ?_
      have h5 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p, x), ∀ j ∈ S, |q.2 j| < 1 := by
        rw [Filter.eventually_all_finset]
        intro j hj
        have : Continuous fun q : P × (Fin n → ℝ) => |q.2 j| :=
          ((continuous_apply j).comp continuous_snd).abs
        exact this.continuousAt.eventually_lt_const (h j hj)
      filter_upwards [h5] with q hq
      unfold crep; rw [if_pos hq]
    · push Not at h
      obtain ⟨j, hj, hxj⟩ := h
      refine continuousAt_snd.congr ?_
      have h5 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p, x), κ < |q.2 j| := by
        have : Continuous fun q : P × (Fin n → ℝ) => |q.2 j| :=
          ((continuous_apply j).comp continuous_snd).abs
        exact this.continuousAt.eventually_const_lt (lt_of_lt_of_le hκ hxj)
      have h6 : ∀ᶠ q : P × (Fin n → ℝ) in 𝓝 (p, x), q.2 ∈ Om S r :=
        continuousAt_snd ((isOpen_Om S r).mem_nhds hx)
      filter_upwards [h5, h6, ev_fst h3 x] with q h5 h6 h7
      exact (h7 j hj _ h6 h5.le).symm

lemma Fam.symm {Y : Type} [TopologicalSpace Y] {p0 : P} {F F' : P → Y → Y} (hF : Fam p0 F F') :
    Fam p0 F' F := by
  refine ⟨fun x => ?_, hF.inv.mono fun p h => ⟨h.2, h.1⟩, hF.cont.mono fun p h x => ⟨(h x).2, (h x).1⟩⟩
  conv_lhs => rw [← hF.zero x]
  exact hF.inv.self_of_nhds.1 x

theorem handle {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (psi : OpenPartialHomeomorph Y (Fin n → ℝ))
    (S : Finset (Fin n)) {κ lam R : ℝ} (hκ : κ < 1) (hlam : 1 < lam) (hlam2 : lam ≤ 3/2)
    (hR : 15 + n ≤ R)
    (hT : ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ lam) → (∀ i ∉ S, |x i| ≤ R) → x ∈ psi.target)
    {p0 : P} {F F' : P → Y → Y} (hF : Fam p0 F F')
    (hfix : ∀ᶠ p in 𝓝 p0, ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ lam) → (∀ i ∉ S, |x i| ≤ R) →
      (∃ j ∈ S, κ ≤ |x j|) → F p (psi.symm x) = psi.symm x) :
    ∃ G G' : P → Y → Y, Fam p0 G G' ∧
      (∀ᶠ p in 𝓝 p0, ∀ y ∉ psi.symm '' {x : Fin n → ℝ | (∀ j ∈ S, |x j| ≤ κ) ∧ ∀ i ∉ S, |x i| ≤ 3},
        G p y = y) ∧
      (∀ᶠ p in 𝓝 p0, ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ lam) → (∀ i ∉ S, |x i| ≤ 1) →
        G p (psi.symm x) = F p (psi.symm x)) := by
  classical
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hfix' : ∀ᶠ p in 𝓝 p0, ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ lam) → (∀ i ∉ S, |x i| ≤ R) →
      (∃ j ∈ S, κ ≤ |x j|) → F' p (psi.symm x) = psi.symm x := by
    filter_upwards [hfix, hF.inv] with p h1 h2 x a b c
    conv_lhs => rw [← h1 x a b c]
    exact h2.1 _
  obtain ⟨a1, a2, a3, a4, a5⟩ := crep_props psi S (r := R) hκ hlam le_rfl hT hF hfix
  obtain ⟨b1, b2, b3, b4, b5⟩ := crep_props psi S (r := R) hκ hlam le_rfl hT hF.symm hfix'
  have gd : Gd p0 S R (crep psi S F) (crep psi S F') := by
    refine ⟨fun ε hε => ?_, ?_, ?_⟩
    · filter_upwards [a1 ε hε, b1 ε hε] with p h1 h2 x hx using ⟨h1 x hx, h2 x hx⟩
    · filter_upwards [a3, b3] with p h1 h2 x hx using ⟨h1 x hx, h2 x hx⟩
    · filter_upwards [a5, b5] with p h1 h2 x hx using ⟨h1 x hx, h2 x hx⟩
  have hcard : ((Sᶜ : Finset (Fin n)).card : ℝ) ≤ n := by
    have := Finset.card_le_univ (Sᶜ : Finset (Fin n))
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  obtain ⟨g, g', hg, hg1, hg2⟩ := gd.wrapAll Sᶜ disjoint_compl_left (by linarith) κ a4
  have hu : (Sᶜ : Finset (Fin n)) ∪ S = Finset.univ := by
    rw [Finset.union_comm]; exact Finset.union_compl S
  rw [hu] at hg hg1 hg2
  have hO : ∀ x : Fin n → ℝ, x ∈ Om Finset.univ (R - (Sᶜ : Finset (Fin n)).card) :=
    fun x l hl => absurd (Finset.mem_univ l) hl
  have hc := hg.compress
  have hKsub : {x : Fin n → ℝ | (∀ j ∈ S, |x j| ≤ κ) ∧ ∀ i ∉ S, |x i| ≤ 3} ⊆ psi.target :=
    fun x hx => hT x (fun j hj => (hx.1 j hj).trans (by linarith))
      fun i hi => (hx.2 i hi).trans (by linarith)
  obtain ⟨G, G', hG, hG1, hG2⟩ := transplant psi (isCompact_box S κ 3) hKsub hc (by
    filter_upwards [hg2] with p h1 x hx
    simp only [mem_setOf_eq, not_and_or, not_forall, not_le] at hx
    rcases hx with ⟨j, hj, hx⟩ | ⟨i, hi, hx⟩
    · exact cmp_fix (fun x hx => h1 j hj x (hO x) hx) hx.le
    · exact cmp_big _ (hx.le.trans (norm_le_pi_norm x i)))
  refine ⟨G, G', hG, hG1, ?_⟩
  filter_upwards [hg1, hg.near (1/2) (by norm_num), a2, hfix] with p h1 h2 h3 h4 x hx1 hx2
  have hxR : ∀ i ∉ S, |x i| ≤ R := fun i hi => (hx2 i hi).trans (by linarith)
  have hxt := hT x hx1 hxR
  have hxO : x ∈ Om S R := fun i hi => (hx2 i hi).trans_lt (by linarith)
  have hxn : ‖x‖ ≤ 3/2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : i ∈ S
    · exact (hx1 i hi).trans hlam2
    · exact (hx2 i hi).trans (by norm_num)
  rw [hG2 p x hxt, cmp_small hxn (h2 x (hO x)).1,
    h1 x (hO x) fun l hl => (hx2 l hl).trans (by norm_num)]
  unfold crep
  split_ifs with h
  · rw [psi.left_inv (h3 x hxO hx1)]
  · push Not at h
    obtain ⟨j, hj, h⟩ := h
    rw [h4 x hx1 hxR ⟨j, hj, by linarith⟩]

end EK
end

section
/-! Gluing and the cell lemma -/

namespace EK
open Set Filter Topology Function

variable {n : ℕ} {P : Type} [TopologicalSpace P] {Y : Type} [TopologicalSpace Y]

lemma Fam.comp {p0 : P} {F F' G G' : P → Y → Y} (hF : Fam p0 F F') (hG : Fam p0 G G') :
    Fam p0 (fun p y => F p (G p y)) (fun p y => G' p (F' p y)) := by
  refine ⟨fun x => by simp only [hG.zero, hF.zero], ?_, ?_⟩
  · filter_upwards [hF.inv, hG.inv] with p h1 h2
    exact ⟨fun x => by simp only [h1.1 _, h2.1 _], fun x => by simp only [h1.2 _, h2.2 _]⟩
  · filter_upwards [hF.cont, hG.cont] with p h1 h2 x
    exact ⟨ContinuousAt.comp (g := fun q : P × Y => F q.1 q.2) (f := fun q : P × Y => (q.1, G q.1 q.2))
        (h1 _).1 (continuousAt_fst.prodMk (h2 x).1),
      ContinuousAt.comp (g := fun q : P × Y => G' q.1 q.2) (f := fun q : P × Y => (q.1, F' q.1 q.2))
        (h2 _).2 (continuousAt_fst.prodMk (h1 x).2)⟩

lemma Fam.id (p0 : P) : Fam p0 (fun _ (y : Y) => y) (fun _ y => y) :=
  ⟨fun _ => rfl, Eventually.of_forall fun _ => ⟨fun _ => rfl, fun _ => rfl⟩,
    Eventually.of_forall fun _ _ => ⟨continuousAt_snd, continuousAt_snd⟩⟩

/-- the two families agree near `A` -/
def EqN (p0 : P) (F G : P → Y → Y) (A : Set Y) : Prop :=
  ∃ O, IsOpen O ∧ A ⊆ O ∧ ∀ᶠ p in 𝓝 p0, ∀ y ∈ O, F p y = G p y

lemma EqN.mono {p0 : P} {F G : P → Y → Y} {A B : Set Y} (h : EqN p0 F G B) (hAB : A ⊆ B) :
    EqN p0 F G A := by
  obtain ⟨O, h1, h2, h3⟩ := h
  exact ⟨O, h1, hAB.trans h2, h3⟩

lemma EqN.union {p0 : P} {F G : P → Y → Y} {A B : Set Y} (h : EqN p0 F G A) (h' : EqN p0 F G B) :
    EqN p0 F G (A ∪ B) := by
  obtain ⟨O, h1, h2, h3⟩ := h
  obtain ⟨O', h1', h2', h3'⟩ := h'
  refine ⟨O ∪ O', h1.union h1', union_subset_union h2 h2', ?_⟩
  filter_upwards [h3, h3'] with p a b y hy
  rcases hy with hy | hy
  · exact a y hy
  · exact b y hy

/-- `F` can be cut off: compact support, `F` near `A`, identity near `D` -/
def Sol (p0 : P) (F : P → Y → Y) (D A : Set Y) : Prop :=
  ∃ G G' : P → Y → Y, ∃ K : Set Y, Fam p0 G G' ∧ IsCompact K ∧
    (∀ᶠ p in 𝓝 p0, ∀ y ∉ K, G p y = y) ∧ EqN p0 G F A ∧ EqN p0 G (fun _ y => y) D

lemma Sol.mono {p0 : P} {F : P → Y → Y} {D D' A A' : Set Y} (h : Sol p0 F D' A') (hD : D ⊆ D')
    (hA : A ⊆ A') : Sol p0 F D A := by
  obtain ⟨G, G', K, h1, h2, h3, h4, h5⟩ := h
  exact ⟨G, G', K, h1, h2, h3, h4.mono hA, h5.mono hD⟩

lemma Sol.of_id {p0 : P} {F : P → Y → Y} {D A : Set Y} (h : EqN p0 F (fun _ y => y) A) :
    Sol p0 F D A := by
  refine ⟨_, _, ∅, Fam.id p0, isCompact_empty, Eventually.of_forall fun _ _ _ => rfl, ?_,
    univ, isOpen_univ, subset_univ _, Eventually.of_forall fun _ _ _ => rfl⟩
  obtain ⟨O, h1, h2, h3⟩ := h
  exact ⟨O, h1, h2, h3.mono fun p h y hy => (h y hy).symm⟩

lemma Sol.step {p0 : P} {F F' : P → Y → Y} {D A B : Set Y} (hF : Fam p0 F F')
    (hD : EqN p0 F (fun _ y => y) D)
    (h : Sol p0 F D A)
    (h2 : ∀ F2 F2' : P → Y → Y, Fam p0 F2 F2' → EqN p0 F2 (fun _ y => y) (D ∪ A) →
      Sol p0 F2 (D ∪ A) B) : Sol p0 F D (A ∪ B) := by
  obtain ⟨G, G', K, a1, a2, a3, ⟨O, o1, o2, o3⟩, ⟨U, u1, u2, u3⟩⟩ := h
  obtain ⟨W, w1, w2, w3⟩ := hD
  have hF2 := a1.symm.comp hF
  obtain ⟨H, H', L, b1, b2, b3, ⟨O', o1', o2', o3'⟩, ⟨U', u1', u2', u3'⟩⟩ := h2 _ _ hF2 (by
    refine EqN.union ⟨U ∩ W, u1.inter w1, subset_inter u2 w2, ?_⟩ ⟨O, o1, o2, ?_⟩
    · filter_upwards [u3, w3, a1.inv] with p h1 h2 h3 y hy
      simp only [h2 y hy.2]
      conv_lhs => rw [← h1 y hy.1]
      exact h3.1 y
    · filter_upwards [o3, a1.inv] with p h1 h3 y hy
      simp only [← h1 y hy]
      exact h3.1 y)
  refine ⟨_, _, K ∪ L, a1.comp b1, a2.union b2, ?_, EqN.union ⟨O ∩ U', o1.inter u1',
    subset_inter o2 (subset_union_right.trans u2'), ?_⟩ ⟨O', o1', o2', ?_⟩,
    ⟨U ∩ U', u1.inter u1', subset_inter u2 (subset_union_left.trans u2'), ?_⟩⟩
  · filter_upwards [a3, b3] with p h1 h2 y hy
    simp only [mem_union, not_or] at hy
    simp only [h2 y hy.2, h1 y hy.1]
  · filter_upwards [o3, u3'] with p h1 h2 y hy
    simp only [h2 y hy.2, h1 y hy.1]
  · filter_upwards [o3', a1.inv] with p h1 h2 y hy
    simp only [h1 y hy]
    exact h2.2 _
  · filter_upwards [u3, u3'] with p h1 h2 y hy
    simp only [h2 y hy.2, h1 y hy.1]

lemma rechart (psi : OpenPartialHomeomorph Y (Fin n → ℝ)) (a b : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    ∃ psi' : OpenPartialHomeomorph Y (Fin n → ℝ),
      (∀ x, x ∈ psi'.target ↔ (fun i => a i * x i + b i) ∈ psi.target) ∧
      ∀ x, psi'.symm x = psi.symm (fun i => a i * x i + b i) := by
  let h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toFun := fun z i => (z i - b i) / a i
      invFun := fun x i => a i * x i + b i
      left_inv := fun z => by
        funext i; have := ha i; field_simp; ring
      right_inv := fun x => by
        funext i; have := ha i; field_simp; ring
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        exact ((continuous_apply i).sub continuous_const).div_const _
      continuous_invFun := by
        refine continuous_pi fun i => ?_
        exact (continuous_const.mul (continuous_apply i)).add continuous_const }
  exact ⟨psi.transHomeomorph h, fun x => Iff.rfl, fun x => rfl⟩

lemma cthick {E : Set (Fin n → ℝ)} {x y : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hy : y ∈ E)
    (h : ∀ i, |x i - y i| ≤ δ) : x ∈ Metric.cthickening δ E := by
  refine Metric.mem_cthickening_of_dist_le x y δ E hy ?_
  rw [dist_pi_le_iff hδ]
  intro i; rw [Real.dist_eq]; exact h i

theorem cell [T2Space Y] (psi : OpenPartialHomeomorph Y (Fin n → ℝ)) (S : Finset (Fin n))
    {D : Set Y} (hD : IsClosed D)
    (hT : ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ 1) → (∀ i ∉ S, x i = 0) → x ∈ psi.target)
    (hb : ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ 1) → (∀ i ∉ S, x i = 0) →
      (psi.symm x ∈ D ↔ ∃ j ∈ S, |x j| = 1))
    {p0 : P} {F F' : P → Y → Y} (hF : Fam p0 F F') (hFD : EqN p0 F (fun _ y => y) D) :
    Sol p0 F D (psi.symm '' {x | (∀ j ∈ S, |x j| ≤ 1) ∧ ∀ i ∉ S, x i = 0}) := by
  classical
  obtain ⟨O, o1, o2, o3⟩ := hFD
  have boxc : ∀ a : ℝ, IsCompact {x : Fin n → ℝ | (∀ j ∈ S, |x j| ≤ a) ∧ ∀ i ∉ S, x i = 0} := by
    intro a
    have := isCompact_box S a 0
    simpa only [abs_nonpos_iff] using this
  -- first thickening: the target
  obtain ⟨e1, he1, h1⟩ := (boxc 1).exists_cthickening_subset_open psi.open_target
    (fun x hx => hT x hx.1 hx.2)
  -- second thickening: the boundary
  have bc : IsCompact {x : Fin n → ℝ | ((∀ j ∈ S, |x j| ≤ 1) ∧ ∀ i ∉ S, x i = 0) ∧
      ∃ j ∈ S, |x j| = 1} := by
    refine (boxc 1).inter_right ?_
    have : {x : Fin n → ℝ | ∃ j ∈ S, |x j| = 1} = ⋃ j ∈ S, {x : Fin n → ℝ | |x j| = 1} := by
      ext x; simp
    change IsClosed {x : Fin n → ℝ | ∃ j ∈ S, |x j| = 1}
    rw [this]
    exact S.finite_toSet.isClosed_biUnion fun j _ =>
      isClosed_eq (continuous_apply j).abs continuous_const
  have ho : IsOpen (psi.target ∩ psi.symm ⁻¹' O) := psi.isOpen_inter_preimage_symm o1
  obtain ⟨e2, he2, h2⟩ := bc.exists_cthickening_subset_open ho (by
    rintro x ⟨hx, hj⟩
    exact ⟨hT x hx.1 hx.2, o2 ((hb x hx.1 hx.2).2 hj)⟩)
  set e := min (min e1 e2) (1/2) with he
  have e0 : 0 < e := lt_min (lt_min he1 he2) (by norm_num)
  have ee1 : e ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
  have ee2 : e ≤ e2 := (min_le_left _ _).trans (min_le_right _ _)
  have ee3 : e ≤ 1/2 := min_le_right _ _
  -- third thickening: the core
  have ho' : IsOpen (psi.target ∩ psi.symm ⁻¹' Dᶜ) := psi.isOpen_inter_preimage_symm hD.isOpen_compl
  obtain ⟨e3, he3, h3⟩ := (boxc (1 - e)).exists_cthickening_subset_open ho' (by
    rintro x ⟨hx1, hx2⟩
    have hx1' : ∀ j ∈ S, |x j| ≤ 1 := fun j hj => (hx1 j hj).trans (by linarith)
    refine ⟨hT x hx1' hx2, fun hh => ?_⟩
    obtain ⟨j, hj, h⟩ := (hb x hx1' hx2).1 hh
    have := hx1 j hj
    linarith)
  have hR : (0:ℝ) < 15 + n := by positivity
  set η := min (e / (15 + n)) (e3 / 3) with hη
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have η1 : η * (15 + n) ≤ e := by
    have : η ≤ e / (15 + n) := min_le_left _ _
    rwa [le_div_iff₀ hR] at this
  have η2 : η * 3 ≤ e3 := by
    have : η ≤ e3 / 3 := min_le_right _ _
    linarith
  obtain ⟨psi', t1, t2⟩ := rechart psi (fun i => if i ∈ S then 1 else η) (fun _ => 0) (by
    intro i; split_ifs <;> [norm_num; exact η0.ne'])
  set sc : (Fin n → ℝ) → Fin n → ℝ := fun x i => (if i ∈ S then 1 else η) * x i + 0 with hsc
  have sc1 : ∀ x, ∀ j ∈ S, sc x j = x j := fun x j hj => by simp [hsc, hj]
  have sc2 : ∀ x, ∀ j ∉ S, sc x j = η * x j := fun x j hj => by simp [hsc, hj]
  have clamp : ∀ t : ℝ, |t| ≤ 1 + e → |max (-1) (min t 1)| ≤ 1 ∧ |t - max (-1) (min t 1)| ≤ e := by
    intro t ht
    rw [abs_le] at ht
    rcases le_total t 1 with h | h
    · rw [min_eq_left h]
      rcases le_total (-1) t with h' | h'
      · rw [max_eq_right h']
        exact ⟨abs_le.2 ⟨h', h⟩, by simpa using e0.le⟩
      · rw [max_eq_left h']
        exact ⟨by norm_num, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rw [min_eq_right h, max_eq_right (by norm_num)]
      exact ⟨by norm_num, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hsmall : ∀ x : Fin n → ℝ, (∀ i ∉ S, |x i| ≤ 15 + n) → ∀ i ∉ S, |sc x i - 0| ≤ e := by
    intro x hx i hi
    rw [sc2 x i hi, sub_zero, abs_mul, abs_of_pos η0]
    exact (mul_le_mul_of_nonneg_left (hx i hi) η0.le).trans η1
  have tgt : ∀ x : Fin n → ℝ, (∀ j ∈ S, |x j| ≤ 1 + e) → (∀ i ∉ S, |x i| ≤ 15 + n) →
      sc x ∈ psi.target := by
    intro x hx1 hx2
    apply h1
    refine Metric.cthickening_mono ee1 _ (cthick e0.le
      (y := fun i => if i ∈ S then max (-1) (min (x i) 1) else 0) ⟨?_, ?_⟩ ?_)
    · intro j hj; simp only [if_pos hj]; exact (clamp _ (hx1 j hj)).1
    · intro j hj; simp only [if_neg hj]
    · intro i
      by_cases hi : i ∈ S
      · simp only [if_pos hi]; rw [sc1 x i hi]; exact (clamp _ (hx1 i hi)).2
      · simp only [if_neg hi]; exact hsmall x hx2 i hi
  obtain ⟨G, G', g1, g2, g3⟩ := handle psi' S (κ := 1 - e) (lam := 1 + e) (R := 15 + n)
    (by linarith) (by linarith) (by linarith) le_rfl
    (fun x hx1 hx2 => (t1 x).2 (tgt x hx1 hx2)) hF (by
      filter_upwards [o3] with p hp x hx1 hx2 ⟨j0, hj0, hxj⟩
      rw [t2]
      refine hp _ ?_
      refine (h2 (Metric.cthickening_mono ee2 _ (cthick e0.le
        (y := fun i => if i ∈ S then (if i = j0 then SignType.sign (x i) else
          max (-1) (min (x i) 1)) else 0) ⟨⟨?_, ?_⟩, j0, hj0, ?_⟩ ?_))).2
      · intro j hj; simp only [if_pos hj]
        split_ifs with h
        · subst h
          have : x j ≠ 0 := fun h0 => by rw [h0, abs_zero] at hxj; linarith
          rcases lt_or_gt_of_ne this with h | h <;> simp [h]
        · exact (clamp _ (hx1 j hj)).1
      · intro j hj; simp only [if_neg hj]
      · simp only [if_pos hj0, if_true]
        have : x j0 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hxj; linarith
        rcases lt_or_gt_of_ne this with h | h <;> simp [h]
      · intro i
        by_cases hi : i ∈ S
        · simp only [if_pos hi]
          rw [one_mul, add_zero]
          split_ifs with h
          · subst h
            have h7 := hx1 i hi
            have : x i ≠ 0 := fun h0 => by rw [h0, abs_zero] at hxj; linarith
            rcases lt_or_gt_of_ne this with h | h
            · simp only [sign_neg h, SignType.coe_neg_one]
              rw [abs_of_neg h] at hxj h7
              rw [abs_le]; constructor <;> linarith
            · simp only [sign_pos h, SignType.coe_one]
              rw [abs_of_pos h] at hxj h7
              rw [abs_le]; constructor <;> linarith
          · exact (clamp _ (hx1 i hi)).2
        · simp only [if_neg hi]
          have := hsmall x hx2 i hi
          rw [sc2 x i hi] at this
          simpa using this)
  have Kc : IsCompact (psi'.symm '' {x | (∀ j ∈ S, |x j| ≤ 1 - e) ∧ ∀ i ∉ S, |x i| ≤ 3}) := by
    refine (isCompact_box S (1 - e) 3).image_of_continuousOn (psi'.continuousOn_symm.mono ?_)
    rintro x ⟨hx1, hx2⟩
    refine (t1 x).2 (tgt x (fun j hj => (hx1 j hj).trans (by linarith)) fun i hi =>
      (hx2 i hi).trans (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
  refine ⟨G, G', _, g1, Kc, g2, ⟨psi'.symm '' (psi'.target ∩ {x | (∀ j ∈ S, |x j| < 1 + e) ∧
      ∀ i ∉ S, |x i| < 1}), ?_, ?_, ?_⟩, ⟨_, Kc.isClosed.isOpen_compl, ?_, g2⟩⟩
  · refine psi'.symm.isOpen_image_of_subset_source (psi'.open_target.inter ?_) inter_subset_left
    have : {x : Fin n → ℝ | (∀ j ∈ S, |x j| < 1 + e) ∧ ∀ i ∉ S, |x i| < 1} =
        {x : Fin n → ℝ | ∀ i, |x i| < if i ∈ S then 1 + e else 1} := by
      ext x
      constructor
      · intro h i
        split_ifs with hi
        · exact h.1 i hi
        · exact h.2 i hi
      · intro h
        exact ⟨fun j hj => by have := h j; rwa [if_pos hj] at this,
          fun j hj => by have := h j; rwa [if_neg hj] at this⟩
    rw [this]
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hsx : sc x = x := by
      funext i
      by_cases hi : i ∈ S
      · exact sc1 x i hi
      · rw [sc2 x i hi, hx2 i hi, mul_zero]
    refine ⟨x, ⟨(t1 x).2 ?_, fun j hj => (hx1 j hj).trans_lt (by linarith), fun i hi => by
      rw [hx2 i hi]; simp⟩, ?_⟩
    · change sc x ∈ _
      rw [hsx]; exact hT x hx1 hx2
    · rw [t2]; change psi.symm (sc x) = _; rw [hsx]
  · filter_upwards [g3] with p hp
    rintro _ ⟨x, ⟨_, hx1, hx2⟩, rfl⟩
    exact hp x (fun j hj => (hx1 j hj).le) fun i hi => (hx2 i hi).le
  · rintro y hy ⟨x, ⟨hx1, hx2⟩, rfl⟩
    rw [t2] at hy
    refine (h3 (Metric.cthickening_mono le_rfl _ (cthick (x := sc x) he3.le
      (y := fun i => if i ∈ S then x i else 0) ⟨?_, ?_⟩ ?_))).2 hy
    · intro j hj; simp only [if_pos hj]; exact hx1 j hj
    · intro j hj; simp only [if_neg hj]
    · intro i
      by_cases hi : i ∈ S
      · simp only [if_pos hi]; rw [sc1 x i hi]; simpa using he3.le
      · simp only [if_neg hi]; rw [sc2 x i hi, sub_zero, abs_mul, abs_of_pos η0]
        exact (mul_le_mul_of_nonneg_left (hx2 i hi) η0.le).trans η2

end EK
end

section
/-! The grid -/

namespace EK
open Set Filter Topology Function

variable {n : ℕ} {P : Type} [TopologicalSpace P] {Y : Type} [TopologicalSpace Y]

/-- the cell with index `k`: even coordinates are points, odd ones are unit segments -/
def cl (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i, ((k i / 2 : ℤ) : ℝ) ≤ x i ∧ x i ≤ (((k i + 1) / 2 : ℤ) : ℝ)}

lemma par (m : ℤ) : (∃ l, m = 2 * l ∧ m / 2 = l ∧ (m + 1) / 2 = l) ∨
    (∃ l, m = 2 * l + 1 ∧ m / 2 = l ∧ (m + 1) / 2 = l + 1) := by
  rcases Int.even_or_odd' m with ⟨l, h | h⟩
  · exact Or.inl ⟨l, h, by omega, by omega⟩
  · exact Or.inr ⟨l, h, by omega, by omega⟩

def odds (k : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => k i % 2 = 1

lemma mem_odds {k : Fin n → ℤ} {i : Fin n} : i ∈ odds k ↔ k i % 2 = 1 := by simp [odds]

lemma isCompact_cl (k : Fin n → ℤ) : IsCompact (cl k) := by
  have : cl k = Set.pi univ fun i => Icc ((k i / 2 : ℤ) : ℝ) (((k i + 1) / 2 : ℤ) : ℝ) := by
    ext x; simp only [cl, Set.mem_pi, mem_setOf_eq, mem_univ, true_implies, mem_Icc]
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_Icc

lemma cl_iff (k : Fin n → ℤ) (x : Fin n → ℝ) : (fun i => (1/2:ℝ) * x i + (k i : ℝ) / 2) ∈ cl k ↔
    (∀ j ∈ odds k, |x j| ≤ 1) ∧ ∀ i ∉ odds k, x i = 0 := by
  have key : ∀ i, (((k i / 2 : ℤ) : ℝ) ≤ (1/2:ℝ) * x i + (k i : ℝ) / 2 ∧
      (1/2:ℝ) * x i + (k i : ℝ) / 2 ≤ (((k i + 1) / 2 : ℤ) : ℝ)) ↔
      ((k i % 2 = 1 → |x i| ≤ 1) ∧ (¬ k i % 2 = 1 → x i = 0)) := by
    intro i
    rcases par (k i) with ⟨l, h1, h2, h3⟩ | ⟨l, h1, h2, h3⟩
    · rw [h2, h3]
      have : ¬ k i % 2 = 1 := by omega
      simp only [this, false_implies, true_and, not_false_eq_true, true_implies]
      rw [h1]; push_cast
      constructor
      · intro h; linarith [h.1, h.2]
      · intro h; rw [h]; constructor <;> linarith
    · rw [h2, h3]
      have : k i % 2 = 1 := by omega
      simp only [this, true_implies, not_true_eq_false, false_implies, and_true]
      rw [h1, abs_le]; push_cast
      constructor
      · intro h; constructor <;> linarith [h.1, h.2]
      · intro h; constructor <;> linarith [h.1, h.2]
  simp only [cl, mem_setOf_eq, key, mem_odds]
  exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

lemma cl_sub {k k' : Fin n → ℤ} {x : Fin n → ℝ} (h : (fun i => (1/2:ℝ) * x i + (k i : ℝ) / 2) ∈ cl k)
    (hx : ¬ ∃ j ∈ odds k, |x j| = 1) (h' : (fun i => (1/2:ℝ) * x i + (k i : ℝ) / 2) ∈ cl k') :
    cl k ⊆ cl k' := by
  obtain ⟨h1, h2⟩ := (cl_iff k x).1 h
  intro z hz i
  obtain ⟨a, b⟩ := h' i
  obtain ⟨c, d⟩ := hz i
  simp only [] at a b
  rcases par (k i) with ⟨l, e1, e2, e3⟩ | ⟨l, e1, e2, e3⟩
  · have : i ∉ odds k := by rw [mem_odds]; omega
    rw [h2 i this, e1] at a b
    rw [e2] at c; rw [e3] at d
    push_cast at a b
    have : z i = l := le_antisymm d c
    rw [this]
    constructor <;> linarith
  · have hi : i ∈ odds k := by rw [mem_odds]; omega
    have h3 : |x i| < 1 := lt_of_le_of_ne (h1 i hi) fun h => hx ⟨i, hi, h⟩
    rw [abs_lt] at h3
    rw [e2] at c; rw [e3] at d
    rw [e1] at a b
    push_cast at a b c d
    have a1 : k' i / 2 < l + 1 := by
      have : ((k' i / 2 : ℤ) : ℝ) < ((l + 1 : ℤ) : ℝ) := by push_cast; push_cast at a; linarith
      exact_mod_cast this
    have b1 : l < (k' i + 1) / 2 := by
      have : (l : ℝ) < (((k' i + 1) / 2 : ℤ) : ℝ) := by push_cast; push_cast at b; linarith
      exact_mod_cast this
    have a2 : ((k' i / 2 : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : k' i / 2 ≤ l)
    have b2 : ((l + 1 : ℤ) : ℝ) ≤ (((k' i + 1) / 2 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : l + 1 ≤ (k' i + 1) / 2)
    push_cast at b2
    push_cast
    constructor <;> linarith

/-- a boundary point of a cell lies in a cell of smaller dimension -/
lemma cl_face {k : Fin n → ℤ} {x : Fin n → ℝ} (h : (fun i => (1/2:ℝ) * x i + (k i : ℝ) / 2) ∈ cl k)
    {j : Fin n} (hj : j ∈ odds k) (hx : |x j| = 1) {N : ℕ} (hN : ∀ i, |k i| ≤ 2 * N) :
    ∃ k' : Fin n → ℤ, (∀ i, |k' i| ≤ 2 * N) ∧ (odds k').card < (odds k).card ∧
      (fun i => (1/2:ℝ) * x i + (k i : ℝ) / 2) ∈ cl k' := by
  classical
  have hj' := mem_odds.1 hj
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ x j = s := by
    rcases (abs_eq (by norm_num)).1 hx with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  refine ⟨Function.update k j (k j + s), ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst hi
      have := hN i
      rw [Function.update_self]
      rw [abs_le] at this ⊢
      omega
    · rw [Function.update_of_ne hi]; exact hN i
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j, hj, ?_⟩
      rw [mem_odds, Function.update_self]; omega
    · intro i hi
      by_cases h : i = j
      · rw [h]; exact hj
      · rw [mem_odds, Function.update_of_ne h] at hi; exact mem_odds.2 hi
  · intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      simp only [hsx]
      obtain ⟨l, hl⟩ : ∃ l, k i + s = 2 * l := ⟨(k i + s) / 2, by omega⟩
      have e1 : (k i + s) / 2 = l := by omega
      have e2 : (k i + s + 1) / 2 = l := by omega
      rw [e1, e2]
      have : (k i : ℝ) + s = 2 * l := by exact_mod_cast hl
      constructor <;> linarith
    · rw [Function.update_of_ne hi]; exact h i

theorem grid [T2Space Y] (psi : OpenPartialHomeomorph Y (Fin n → ℝ)) (N : ℕ)
    (hT : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ N) → x ∈ psi.target)
    {D O : Set Y} (hD : IsClosed D) (hO : IsOpen O) (hDO : D ⊆ O)
    (hm : ∀ x y : Fin n → ℝ, (∀ i, |x i| ≤ N) → (∀ i, |y i| ≤ N) → (∀ i, |x i - y i| ≤ 1) →
      psi.symm x ∈ D → psi.symm y ∈ O)
    {p0 : P} {F F' : P → Y → Y} (hF : Fam p0 F F')
    (hFO : ∀ᶠ p in 𝓝 p0, ∀ y ∈ O, F p y = y) :
    Sol p0 F D (psi.symm '' {x | ∀ i, |x i| ≤ N}) := by
  classical
  set R : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(2 * N : ℤ)) (2 * N) with hR
  have memR : ∀ k, k ∈ R ↔ ∀ i, |k i| ≤ 2 * N := by
    intro k; simp only [hR, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have clN : ∀ k ∈ R, ∀ x ∈ cl k, ∀ i, |x i| ≤ N := by
    intro k hk x hx i
    have h1 := (memR k).1 hk i
    rw [abs_le] at h1
    obtain ⟨a, b⟩ := hx i
    have a1 : ((-N : ℤ) : ℝ) ≤ ((k i / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : (-N : ℤ) ≤ k i / 2)
    have b1 : (((k i + 1) / 2 : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (k i + 1) / 2 ≤ (N : ℤ))
    push_cast at a1 b1
    rw [abs_le]
    constructor
    · refine le_trans ?_ a; push_cast; exact a1
    · refine le_trans b ?_; push_cast; exact b1
  have clT : ∀ k ∈ R, cl k ⊆ psi.target := fun k hk x hx => hT x (clN k hk x hx)
  have clC : ∀ s ⊆ R, IsClosed (psi.symm '' ⋃ k ∈ s, cl k) := by
    intro s hs
    have : IsCompact (⋃ k ∈ s, cl k) := s.isCompact_biUnion fun k _ => isCompact_cl k
    refine (this.image_of_continuousOn (psi.continuousOn_symm.mono ?_)).isClosed
    exact iUnion₂_subset fun k hk => clT k (hs hk)
  set H : Finset (Fin n → ℤ) := R.filter fun k => ∃ x ∈ cl k, psi.symm x ∈ D with hH
  have HR : H ⊆ R := Finset.filter_subset _ _
  set D1 : Set Y := D ∪ psi.symm '' ⋃ k ∈ H, cl k with hD1
  have D1O : D1 ⊆ O := by
    rintro y (hy | ⟨y, hy, rfl⟩)
    · exact hDO hy
    · simp only [mem_iUnion] at hy
      obtain ⟨k, hk, hy⟩ := hy
      rw [hH, Finset.mem_filter] at hk
      obtain ⟨hkR, x, hx, hxD⟩ := hk
      refine hm x y (clN k hkR x hx) (clN k hkR y hy) (fun i => ?_) hxD
      obtain ⟨a, b⟩ := hx i
      obtain ⟨c, d⟩ := hy i
      have : (((k i + 1) / 2 : ℤ) : ℝ) ≤ ((k i / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (by omega : (k i + 1) / 2 ≤ k i / 2 + 1)
      rw [abs_le]
      constructor <;> linarith
  have hD1c : IsClosed D1 := hD.union (clC H HR)
  have eD1 : EqN p0 F (fun _ y => y) D1 := ⟨O, hO, D1O, hFO⟩
  have main : ∀ s : Finset (Fin n → ℤ), s ⊆ R →
      (∀ k ∈ s, ∀ k' ∈ R, (odds k').card < (odds k).card → k' ∈ s) →
      Sol p0 F D1 (psi.symm '' ⋃ k ∈ s, cl k) := by
    intro s
    refine Finset.induction_on_max_value (fun k => (odds k).card) s ?_ ?_
    · intro _ _
      refine Sol.of_id ⟨∅, isOpen_empty, by simp, by simp⟩
    · intro a s has hmax ih hsR hdown
      have haR : a ∈ R := hsR (Finset.mem_insert_self _ _)
      have hsR' : s ⊆ R := fun k hk => hsR (Finset.mem_insert_of_mem hk)
      have ih' := ih hsR' (fun k hk k' hk' hlt => by
        rcases Finset.mem_insert.1 (hdown k (Finset.mem_insert_of_mem hk) k' hk' hlt) with h | h
        · subst h; exact absurd (hmax k hk) (by omega)
        · exact h)
      have e : psi.symm '' ⋃ k ∈ insert a s, cl k =
          (psi.symm '' ⋃ k ∈ s, cl k) ∪ psi.symm '' cl a := by
        rw [Finset.set_biUnion_insert, image_union, union_comm]
      rw [e]
      refine ih'.step hF eD1 fun F2 F2' hF2 hF2D => ?_
      by_cases hsub : psi.symm '' cl a ⊆ D1 ∪ psi.symm '' ⋃ k ∈ s, cl k
      · exact Sol.of_id (hF2D.mono hsub)
      obtain ⟨psi', t1, t2⟩ := rechart psi (fun _ => 1/2) (fun i => (a i : ℝ) / 2) (by
        intro i; norm_num)
      have himg : psi'.symm '' {x | (∀ j ∈ odds a, |x j| ≤ 1) ∧ ∀ i ∉ odds a, x i = 0} =
          psi.symm '' cl a := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, (cl_iff a x).2 hx, (t2 x).symm⟩
        · rintro ⟨z, hz, rfl⟩
          have e1 : (fun i => (1/2:ℝ) * (2 * z i - a i) + (a i : ℝ) / 2) = z := by
            funext i; ring
          refine ⟨fun i => 2 * z i - a i, (cl_iff a _).1 ?_, ?_⟩
          · simp only [e1]; exact hz
          · rw [t2]; simp only [e1]
      rw [← himg]
      have hin : ∀ x : Fin n → ℝ, (∀ j ∈ odds a, |x j| ≤ 1) → (∀ i ∉ odds a, x i = 0) →
          (fun i => (1/2:ℝ) * x i + (a i : ℝ) / 2) ∈ cl a := fun x h1 h2 => (cl_iff a x).2 ⟨h1, h2⟩
      refine cell psi' (odds a) (hD1c.union (clC s hsR')) ?_ ?_ hF2 hF2D
      · intro x h1 h2
        exact (t1 x).2 (clT a haR (hin x h1 h2))
      · intro x h1 h2
        have hx := hin x h1 h2
        rw [t2]
        constructor
        · intro hh
          by_contra hcon
          have hk' : ∀ k' ∈ R, ∀ z ∈ cl k',
              psi.symm z = psi.symm (fun i => (1/2:ℝ) * x i + (a i : ℝ) / 2) → cl a ⊆ cl k' := by
            intro k' hk' z hz hzx
            have := psi.symm.injOn (clT k' hk' hz) (clT a haR hx) hzx
            rw [this] at hz
            exact cl_sub hx hcon hz
          apply hsub
          rcases hh with (hh | ⟨z, hz, hzx⟩) | ⟨z, hz, hzx⟩
          · refine Subset.trans ?_ subset_union_left
            refine Subset.trans (image_mono ?_) subset_union_right
            exact subset_biUnion_of_mem (u := fun k => cl k) (show a ∈ (H : Set (Fin n → ℤ)) from
              Finset.mem_filter.2 ⟨haR, _, hx, hh⟩)
          · simp only [mem_iUnion] at hz
            obtain ⟨k', hk's, hz⟩ := hz
            refine Subset.trans ?_ subset_union_left
            refine Subset.trans (image_mono ?_) subset_union_right
            exact (hk' _ (HR hk's) z hz hzx).trans
              (subset_biUnion_of_mem (u := fun k => cl k) (show k' ∈ (H : Set (Fin n → ℤ)) from hk's))
          · simp only [mem_iUnion] at hz
            obtain ⟨k', hk's, hz⟩ := hz
            refine Subset.trans (image_mono ?_) subset_union_right
            exact (hk' _ (hsR' hk's) z hz hzx).trans
              (subset_biUnion_of_mem (u := fun k => cl k) (show k' ∈ (s : Set (Fin n → ℤ)) from hk's))
        · rintro ⟨j, hj, hxj⟩
          obtain ⟨k', c1, c2, c3⟩ := cl_face hx hj hxj ((memR a).1 haR)
          have hk's : k' ∈ s := by
            rcases Finset.mem_insert.1 (hdown a (Finset.mem_insert_self _ _) k' ((memR k').2 c1) c2)
              with h | h
            · subst h; omega
            · exact h
          exact Or.inr ⟨_, mem_biUnion (t := fun k => cl k)
            (show k' ∈ (s : Set (Fin n → ℤ)) from hk's) c3, rfl⟩
  have fin := main R subset_rfl fun k _ k' hk' _ => hk'
  refine fin.mono subset_union_left (image_mono ?_)
  intro x hx
  simp only [mem_iUnion]
  have hx' : ∀ i, -(N:ℝ) ≤ x i ∧ x i ≤ N := fun i => abs_le.1 (hx i)
  refine ⟨fun i => if x i = ⌊x i⌋ then 2 * ⌊x i⌋ else 2 * ⌊x i⌋ + 1, (memR _).2 fun i => ?_, fun i => ?_⟩
  · have h1 : -(N:ℤ) ≤ ⌊x i⌋ := by rw [Int.le_floor]; push_cast; exact (hx' i).1
    have h2 : ⌊x i⌋ ≤ N := by
      have : ((⌊x i⌋ : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := (Int.floor_le _).trans (by push_cast; exact (hx' i).2)
      exact_mod_cast this
    split_ifs with h
    · rw [abs_le]; omega
    · have h3 : ⌊x i⌋ < N := by
        refine lt_of_le_of_ne h2 fun h3 => h ?_
        refine le_antisymm ?_ (Int.floor_le _)
        rw [h3]; push_cast; exact (hx' i).2
      rw [abs_le]; omega
  · simp only []
    split_ifs with h
    · have e1 : 2 * ⌊x i⌋ / 2 = ⌊x i⌋ := by omega
      have e2 : (2 * ⌊x i⌋ + 1) / 2 = ⌊x i⌋ := by omega
      rw [e1, e2]
      exact ⟨h.symm.le, h.le⟩
    · have e1 : (2 * ⌊x i⌋ + 1) / 2 = ⌊x i⌋ := by omega
      have e2 : (2 * ⌊x i⌋ + 1 + 1) / 2 = ⌊x i⌋ + 1 := by omega
      rw [e1, e2]
      push_cast
      exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- local cut-off near a point -/
lemma loc [T2Space Y] {y : Y} (psi : OpenPartialHomeomorph Y (Fin n → ℝ)) (hy : y ∈ psi.source) :
    ∃ A ∈ 𝓝 y, IsCompact A ∧ ∀ {P : Type} [TopologicalSpace P] {p0 : P} {F F' : P → Y → Y} {D : Set Y},
      Fam p0 F F' → IsClosed D → EqN p0 F (fun _ y => y) D → Sol p0 F D A := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 psi.open_target _ (psi.map_source hy)
  obtain ⟨psi1, t1, t2⟩ := rechart psi (fun _ => r/2) (psi y) (by intro i; positivity)
  have b1 : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) → x ∈ psi1.target := by
    intro x hx
    rw [t1]
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (b := r/2) ?_ (by linarith)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [Pi.sub_apply, add_sub_cancel_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos hr)]
    nlinarith [hx i, half_pos hr]
  have cQ : IsCompact {x : Fin n → ℝ | ∀ i, |x i| ≤ 1} := by
    have := isCompact_box (n := n) Finset.univ 1 1
    simpa using this
  refine ⟨psi1.symm '' {x | ∀ i, |x i| ≤ 1}, ?_,
    cQ.image_of_continuousOn (psi1.continuousOn_symm.mono b1), ?_⟩
  · have h0 : (0 : Fin n → ℝ) ∈ psi1.target := b1 0 (by simp)
    have h1 : psi1.symm 0 = y := by rw [t2]; simp [psi.left_inv hy]
    rw [← h1]
    have : {x : Fin n → ℝ | ∀ i, |x i| ≤ 1} ∈ 𝓝 (0 : Fin n → ℝ) := by
      refine mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x hx i => ?_
      rw [mem_ball_zero_iff] at hx
      exact (norm_le_pi_norm x i).trans hx.le
    exact psi1.symm.image_mem_nhds h0 this
  · intro P _ p0 F F' D hF hD hFD
    obtain ⟨O, o1, o2, o3⟩ := hFD
    -- Lebesgue number
    have Dc : IsCompact ({x : Fin n → ℝ | ∀ i, |x i| ≤ 1} ∩ psi1.symm ⁻¹' D) := by
      have : ContinuousOn psi1.symm {x : Fin n → ℝ | ∀ i, |x i| ≤ 1} :=
        psi1.continuousOn_symm.mono b1
      exact cQ.of_isClosed_subset (this.preimage_isClosed_of_isClosed cQ.isClosed hD) inter_subset_left
    obtain ⟨δ, hδ, h2⟩ := Dc.exists_cthickening_subset_open (psi1.isOpen_inter_preimage_symm o1) (by
      rintro x ⟨hx, hxD⟩; exact ⟨b1 x hx, o2 hxD⟩)
    obtain ⟨N, hN⟩ := exists_nat_gt (1/δ)
    have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
    have hNδ : 1 / (N:ℝ) ≤ δ := by
      rw [div_le_iff₀ hN0]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    obtain ⟨psi2, s1, s2⟩ := rechart psi1 (fun _ => 1/(N:ℝ)) (fun _ => 0) (by intro i; positivity)
    have hsc : ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ N) → ∀ i, |1/(N:ℝ) * x i + 0| ≤ 1 := by
      intro x hx i
      rw [add_zero, abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div, div_le_one hN0]
      exact hx i
    have g := grid psi2 N (fun x hx => (s1 x).2 (b1 _ (hsc x hx))) hD o1 o2 (by
      intro x z hx hz hxz hxD
      rw [s2] at hxD ⊢
      refine (h2 (cthick hδ.le (y := fun i => 1/(N:ℝ) * x i + 0) ⟨hsc x hx, hxD⟩ fun i => ?_)).2
      rw [show 1/(N:ℝ) * z i + 0 - (1/(N:ℝ) * x i + 0) = - (1/(N:ℝ) * (x i - z i)) by ring, abs_neg,
        abs_mul, abs_of_pos (by positivity)]
      refine le_trans ?_ hNδ
      exact mul_le_of_le_one_right (by positivity) (hxz i)) hF o3
    refine g.mono subset_rfl ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun i => N * x i, fun i => ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hN0]
      exact mul_le_of_le_one_right hN0.le (hx i)
    · rw [s2]; congr 1; funext i; field_simp; ring

/-- the Edwards-Kirby cut-off for compact subsets of a topological manifold -/
theorem cutoff [T2Space Y] (hloc : ∀ y : Y, ∃ psi : OpenPartialHomeomorph Y (Fin n → ℝ), y ∈ psi.source)
    {A : Set Y} (hA : IsCompact A) {p0 : P} {F F' : P → Y → Y} (hF : Fam p0 F F') :
    ∃ G G' : P → Y → Y, ∃ K : Set Y, Fam p0 G G' ∧ IsCompact K ∧
      (∀ᶠ p in 𝓝 p0, ∀ y ∉ K, G p y = y) ∧ ∀ᶠ p in 𝓝 p0, ∀ y ∈ A, G p y = F p y := by
  have key : ∃ B, IsClosed B ∧ A ⊆ B ∧ ∀ {F F' : P → Y → Y} {D : Set Y},
      Fam p0 F F' → IsClosed D → EqN p0 F (fun _ y => y) D → Sol p0 F D B := by
    refine hA.induction_on (p := fun A => ∃ B, IsClosed B ∧ A ⊆ B ∧ ∀ {F F' : P → Y → Y} {D : Set Y},
      Fam p0 F F' → IsClosed D → EqN p0 F (fun _ y => y) D → Sol p0 F D B) ?_ ?_ ?_ ?_
    · exact ⟨∅, isClosed_empty, subset_rfl, fun _ _ _ =>
        Sol.of_id ⟨∅, isOpen_empty, subset_rfl, by simp⟩⟩
    · rintro s t hst ⟨B, h1, h2, h3⟩
      exact ⟨B, h1, hst.trans h2, h3⟩
    · rintro s t ⟨B, h1, h2, h3⟩ ⟨B', h1', h2', h3'⟩
      refine ⟨B ∪ B', h1.union h1', union_subset_union h2 h2', fun hF hD hFD => ?_⟩
      exact (h3 hF hD hFD).step hF hFD fun F2 F2' hF2 hF2D => h3' hF2 (hD.union h1) hF2D
    · intro y _
      obtain ⟨psi, hy⟩ := hloc y
      obtain ⟨B, hB, hBc, h⟩ := loc psi hy
      exact ⟨B, mem_nhdsWithin_of_mem_nhds hB, B, hBc.isClosed, subset_rfl, h⟩
  obtain ⟨B, _, hAB, h⟩ := key
  obtain ⟨G, G', K, g1, g2, g3, ⟨O, o1, o2, o3⟩, _⟩ := h hF isClosed_empty
    ⟨∅, isOpen_empty, subset_rfl, by simp⟩
  exact ⟨G, G', K, g1, g2, g3, o3.mono fun p hp y hy => hp y (o2 (hAB hy))⟩

end EK
end

section
/-! Homeomorphism spaces -/

namespace HE
open Set Filter Topology Function

/-- pairs of mutually inverse continuous maps -/
abbrev Au (X : Type) [TopologicalSpace X] :=
  {h : C(X, X) × C(X, X) // Function.LeftInverse h.2 h.1 ∧ Function.RightInverse h.2 h.1}

section
variable {X : Type} [TopologicalSpace X] {P : Type} [TopologicalSpace P]

def ap (g : Au X) (x : X) : X := g.1.1 x
def iv (g : Au X) (x : X) : X := g.1.2 x

lemma iv_ap (g : Au X) (x : X) : iv g (ap g x) = x := g.2.1 x
lemma ap_iv (g : Au X) (x : X) : ap g (iv g x) = x := g.2.2 x

lemma ap_inj (g : Au X) {x y : X} (h : ap g x = ap g y) : x = y := by
  rw [← iv_ap g x, h, iv_ap]

lemma au_ext {g g' : Au X} (h : ∀ x, ap g x = ap g' x) : g = g' := by
  apply Subtype.ext
  apply Prod.ext
  · ext x; exact h x
  · ext x
    change iv g x = iv g' x
    apply ap_inj g'
    rw [ap_iv, ← h, ap_iv]

lemma cont_ap [LocallyCompactSpace X] {g : P → Au X} {x : P → X} (hg : Continuous g)
    (hx : Continuous x) : Continuous fun p => ap (g p) (x p) := by
  have h1 : Continuous fun p => (g p).1.1 := (continuous_fst.comp continuous_subtype_val).comp hg
  have : Continuous fun q : C(X, X) × X => q.1 q.2 := ContinuousEval.continuous_eval
  exact this.comp (h1.prodMk hx)

lemma cont_iv [LocallyCompactSpace X] {g : P → Au X} {x : P → X} (hg : Continuous g)
    (hx : Continuous x) : Continuous fun p => iv (g p) (x p) := by
  have h1 : Continuous fun p => (g p).1.2 := (continuous_snd.comp continuous_subtype_val).comp hg
  have : Continuous fun q : C(X, X) × X => q.1 q.2 := ContinuousEval.continuous_eval
  exact this.comp (h1.prodMk hx)

lemma cont_ap1 (g : Au X) : Continuous (ap g) := g.1.1.continuous
lemma cont_iv1 (g : Au X) : Continuous (iv g) := g.1.2.continuous

/-- a jointly continuous family of homeomorphisms -/
def mkA (F F' : P → X → X) (h1 : Continuous fun q : P × X => F q.1 q.2)
    (h2 : Continuous fun q : P × X => F' q.1 q.2) (h3 : ∀ p x, F' p (F p x) = x)
    (h4 : ∀ p x, F p (F' p x) = x) : C(P, Au X) where
  toFun p := ⟨(⟨F p, h1.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨F' p, h2.comp (continuous_const.prodMk continuous_id)⟩), h3 p, h4 p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (ContinuousMap.curry ⟨fun q : P × X => F q.1 q.2, h1⟩).continuous
    · exact (ContinuousMap.curry ⟨fun q : P × X => F' q.1 q.2, h2⟩).continuous

lemma ap_mkA (F F' : P → X → X) (h1 h2 h3 h4) (p : P) (x : X) :
    ap (mkA F F' h1 h2 h3 h4 p) x = F p x := rfl
lemma iv_mkA (F F' : P → X → X) (h1 h2 h3 h4) (p : P) (x : X) :
    iv (mkA F F' h1 h2 h3 h4 p) x = F' p x := rfl

def one : Au X := ⟨(ContinuousMap.id X, ContinuousMap.id X), fun _ => rfl, fun _ => rfl⟩
def mul (g g' : Au X) : Au X := ⟨(g.1.1.comp g'.1.1, g'.1.2.comp g.1.2),
  fun x => by
    change iv g' (iv g (ap g (ap g' x))) = x
    rw [iv_ap, iv_ap],
  fun x => by
    change ap g (ap g' (iv g' (iv g x))) = x
    rw [ap_iv, ap_iv]⟩
def inv (g : Au X) : Au X := ⟨(g.1.2, g.1.1), g.2.2, g.2.1⟩

lemma ap_one (x : X) : ap one x = x := rfl
lemma iv_one (x : X) : iv one x = x := rfl
lemma ap_mul (g g' : Au X) (x : X) : ap (mul g g') x = ap g (ap g' x) := rfl
lemma iv_mul (g g' : Au X) (x : X) : iv (mul g g') x = iv g' (iv g x) := rfl
lemma ap_inv (g : Au X) (x : X) : ap (inv g) x = iv g x := rfl
lemma iv_inv (g : Au X) (x : X) : iv (inv g) x = ap g x := rfl

lemma cont_au {g : P → Au X} (h1 : Continuous fun q : P × X => ap (g q.1) q.2)
    (h2 : Continuous fun q : P × X => iv (g q.1) q.2) : Continuous g :=
  (mkA (fun p => ap (g p)) (fun p => iv (g p)) h1 h2 (fun _ => iv_ap _) fun _ => ap_iv _).continuous

lemma cont_mul [LocallyCompactSpace X] {g g' : P → Au X} (h : Continuous g) (h' : Continuous g') :
    Continuous fun p => mul (g p) (g' p) :=
  have a : Continuous fun q : P × X => ap (g q.1) (ap (g' q.1) q.2) :=
    cont_ap (h.comp continuous_fst) (cont_ap (h'.comp continuous_fst) continuous_snd)
  have b : Continuous fun q : P × X => iv (g' q.1) (iv (g q.1) q.2) :=
    cont_iv (h'.comp continuous_fst) (cont_iv (h.comp continuous_fst) continuous_snd)
  cont_au (g := fun p => mul (g p) (g' p)) a b

lemma cont_inv [LocallyCompactSpace X] {g : P → Au X} (h : Continuous g) :
    Continuous fun p => inv (g p) :=
  have a : Continuous fun q : P × X => iv (g q.1) q.2 := cont_iv (h.comp continuous_fst) continuous_snd
  have b : Continuous fun q : P × X => ap (g q.1) q.2 := cont_ap (h.comp continuous_fst) continuous_snd
  cont_au (g := fun p => inv (g p)) a b

lemma mul_one' (g : Au X) : mul g one = g := au_ext fun _ => rfl
lemma one_mul' (g : Au X) : mul one g = g := au_ext fun _ => rfl
lemma mul_inv' (g : Au X) : mul g (inv g) = one := au_ext fun x => ap_iv g x
lemma inv_mul' (g : Au X) : mul (inv g) g = one := au_ext fun x => iv_ap g x
lemma inv_one' : inv (one : Au X) = one := rfl

end

/-- metrizability -/
lemma metr_C (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [TopologicalSpace.MetrizableSpace Y] : TopologicalSpace.MetrizableSpace C(X, Y) := by
  letI := TopologicalSpace.metrizableSpaceMetric Y
  exact UniformSpace.metrizableSpace

lemma metr_Au (X : Type) [TopologicalSpace X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [TopologicalSpace.MetrizableSpace X] : TopologicalSpace.MetrizableSpace (Au X) := by
  haveI := metr_C X X
  haveI : TopologicalSpace.MetrizableSpace (C(X, X) × C(X, X)) :=
    TopologicalSpace.metrizableSpace_prod
  exact IsEmbedding.subtypeVal.metrizableSpace

end HE
end

section
/-! Collar data and the radial homeomorphisms -/

namespace HE
open Set Filter Topology Function

/-- a collar in coordinates -/
structure Col (M B : Type) [TopologicalSpace M] [TopologicalSpace B] (U : Set M) where
  c : B × ℝ → M
  bb : M → B
  tau : M → ℝ
  C : Set M
  hc : Continuous c
  hbb : ContinuousOn bb C
  htau : Continuous tau
  hC : IsClosed C
  t0 : ∀ x, 0 ≤ tau x
  t1 : ∀ x, tau x ≤ 1
  cC : ∀ b t, 0 ≤ t → t ≤ 1 → c (b, t) ∈ C
  cinv : ∀ x ∈ C, c (bb x, tau x) = x
  tauc : ∀ b t, 0 ≤ t → t ≤ 1 → tau (c (b, t)) = t
  bbc : ∀ b t, 0 ≤ t → t ≤ 1 → bb (c (b, t)) = b
  hV : ∀ x, tau x < 1 → x ∈ C
  hU : ∀ x, x ∈ U ↔ 0 < tau x

noncomputable def ph (a t : ℝ) : ℝ := t / (t + Real.exp (-a) * (1 - t))

lemma ph_den (a : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < t + Real.exp (-a) * (1 - t) := by
  have := Real.exp_pos (-a)
  rcases h0.eq_or_lt with h | h
  · subst h; simpa using this
  · have : 0 ≤ Real.exp (-a) * (1 - t) := mul_nonneg this.le (by linarith)
    linarith

lemma ph_nonneg (a : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ ph a t :=
  div_nonneg h0 (ph_den a h0 h1).le
lemma ph_le (a : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ph a t ≤ 1 := by
  unfold ph
  rw [div_le_one (ph_den a h0 h1)]
  have : 0 ≤ Real.exp (-a) * (1 - t) := mul_nonneg (Real.exp_pos _).le (by linarith)
  linarith
lemma ph_one (a : ℝ) : ph a 1 = 1 := by simp [ph]
lemma ph_half (a : ℝ) {t : ℝ} (h1 : t ≤ 1) (h : Real.exp (-a) ≤ t) : 1/2 ≤ ph a t := by
  have h0 : 0 ≤ t := (Real.exp_pos _).le.trans h
  unfold ph
  rw [div_le_div_iff₀ (by norm_num) (ph_den a h0 h1)]
  have := Real.exp_pos (-a)
  nlinarith
lemma ph_inv (a : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ph (-a) (ph a t) = t := by
  have hd := ph_den a h0 h1
  have he := Real.exp_pos (-a)
  have hd2 := ph_den (-a) (ph_nonneg a h0 h1) (ph_le a h0 h1)
  have e : Real.exp (- -a) = (Real.exp (-a))⁻¹ := by rw [← Real.exp_neg]
  have key : ph a t + Real.exp (- -a) * (1 - ph a t) = (t + Real.exp (-a) * (1 - t))⁻¹ := by
    rw [e]; unfold ph; field_simp; ring
  conv_lhs => unfold ph
  change ph a t / (ph a t + Real.exp (- -a) * (1 - ph a t)) = t
  rw [key]; unfold ph; field_simp

section
variable {M B : Type} [TopologicalSpace M] [TopologicalSpace B] {U : Set M} (K : Col M B U)

include K in
lemma Col.isOpenU : IsOpen U := by
  have : U = {x | 0 < K.tau x} := by ext x; exact K.hU x
  rw [this]; exact isOpen_lt continuous_const K.htau

lemma Col.notC {x : M} (h : x ∉ K.C) : K.tau x = 1 :=
  le_antisymm (K.t1 x) (not_lt.1 fun h' => h (K.hV x h'))

open Classical in
lemma Col.glue {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T] {x : Z → M}
    (hx : Continuous x) {f1 f2 : Z → T} (h1 : ContinuousOn f1 {z | x z ∈ K.C})
    (h2 : ContinuousOn f2 {z | K.tau (x z) = 1})
    (h : ∀ z, x z ∈ K.C → K.tau (x z) = 1 → f1 z = f2 z) :
    Continuous fun z => if x z ∈ K.C then f1 z else f2 z := by
  have c1 : IsClosed {z | x z ∈ K.C} := K.hC.preimage hx
  have c2 : IsClosed {z | K.tau (x z) = 1} := isClosed_eq (K.htau.comp hx) continuous_const
  have e1 : ContinuousOn (fun z => if x z ∈ K.C then f1 z else f2 z) {z | x z ∈ K.C} :=
    h1.congr fun z hz => if_pos hz
  have e2 : ContinuousOn (fun z => if x z ∈ K.C then f1 z else f2 z) {z | K.tau (x z) = 1} := by
    refine h2.congr fun z hz => ?_
    by_cases hC : x z ∈ K.C
    · simp only [if_pos hC]; exact h z hC hz
    · simp only [if_neg hC]
  have := e1.union_of_isClosed e2 c1 c2
  rw [← continuousOn_univ]
  refine this.mono fun z _ => ?_
  by_cases hC : x z ∈ K.C
  · exact Or.inl hC
  · exact Or.inr (K.notC hC)

lemma Col.cont_mv {Z : Type} [TopologicalSpace Z] {S : Set Z} {x : Z → M} {f : Z → ℝ}
    (hx : ContinuousOn x S) (hxC : ∀ z ∈ S, x z ∈ K.C) (hf : ContinuousOn f S) :
    ContinuousOn (fun z => K.c (K.bb (x z), f z)) S :=
  K.hc.comp_continuousOn ((K.hbb.comp hx hxC).prodMk hf)

open Classical in
noncomputable def Col.th (a : ℝ) (x : M) : M :=
  if x ∈ K.C then K.c (K.bb x, ph a (K.tau x)) else x

lemma Col.th_pos (a : ℝ) {x : M} (h : x ∈ K.C) : K.th a x = K.c (K.bb x, ph a (K.tau x)) := by
  unfold Col.th; rw [if_pos h]

lemma Col.tau_th (a : ℝ) (x : M) : K.tau (K.th a x) = ph a (K.tau x) := by
  unfold Col.th
  split_ifs with h
  · exact K.tauc _ _ (ph_nonneg a (K.t0 x) (K.t1 x)) (ph_le a (K.t0 x) (K.t1 x))
  · rw [K.notC h, ph_one]

lemma Col.th_inv (a : ℝ) (x : M) : K.th (-a) (K.th a x) = x := by
  by_cases h : x ∈ K.C
  · have p0 := ph_nonneg a (K.t0 x) (K.t1 x)
    have p1 := ph_le a (K.t0 x) (K.t1 x)
    have e : K.th a x = K.c (K.bb x, ph a (K.tau x)) := by unfold Col.th; rw [if_pos h]
    have hC : K.th a x ∈ K.C := by rw [e]; exact K.cC _ _ p0 p1
    rw [K.th_pos _ hC, K.tau_th, ph_inv a (K.t0 x) (K.t1 x)]
    rw [show K.bb (K.th a x) = K.bb x by rw [e, K.bbc _ _ p0 p1], K.cinv x h]
  · have e : ∀ a, K.th a x = x := fun a => by unfold Col.th; rw [if_neg h]
    rw [e, e]

lemma Col.cont_th : Continuous fun q : ℝ × M => K.th q.1 q.2 := by
  classical
  have hp : Continuous fun q : ℝ × M => ph q.1 (K.tau q.2) := by
    unfold ph
    have ht : Continuous fun q : ℝ × M => K.tau q.2 := K.htau.comp continuous_snd
    refine ht.div (ht.add ((Real.continuous_exp.comp continuous_fst.neg).mul
      (continuous_const.sub ht))) fun q => (ph_den q.1 (K.t0 _) (K.t1 _)).ne'
  have := K.glue (Z := ℝ × M) (x := Prod.snd) continuous_snd
    (f1 := fun q => K.c (K.bb q.2, ph q.1 (K.tau q.2))) (f2 := Prod.snd)
    (K.cont_mv continuous_snd.continuousOn (fun z hz => hz) hp.continuousOn)
    continuous_snd.continuousOn (fun q hq h1 => by
      simp only [h1, ph_one]
      have := K.cinv q.2 hq
      rwa [h1] at this)
  refine this.congr fun q => ?_
  unfold Col.th
  split_ifs <;> rfl

noncomputable def Col.thA : C(ℝ, Au M) :=
  mkA (fun a x => K.th a x) (fun a x => K.th (-a) x) K.cont_th
    (K.cont_th.comp (continuous_fst.neg.prodMk continuous_snd)) (fun a x => K.th_inv a x)
    (fun a x => by have := K.th_inv (-a) x; rwa [neg_neg] at this)

lemma Col.tau_thA (a : ℝ) (x : M) : K.tau (ap (K.thA a) x) = ph a (K.tau x) := K.tau_th a x

end

section res
variable {M : Type} [TopologicalSpace M] {U : Set M} (hinv : ∀ g : Au M, ∀ x ∈ U, ap g x ∈ U)
include hinv

/-- restriction of a homeomorphism to the invariant open subset -/
def res (g : Au M) : Au U :=
  ⟨(⟨fun x => ⟨ap g x, hinv g x x.2⟩, ((cont_ap1 g).comp continuous_subtype_val).subtype_mk _⟩,
    ⟨fun x => ⟨iv g x, hinv (inv g) x x.2⟩, ((cont_iv1 g).comp continuous_subtype_val).subtype_mk _⟩),
    fun x => Subtype.ext (iv_ap g x), fun x => Subtype.ext (ap_iv g x)⟩

lemma ap_res (g : Au M) (x : U) : ((ap (res hinv g) x : U) : M) = ap g x := rfl
lemma iv_res (g : Au M) (x : U) : ((iv (res hinv g) x : U) : M) = iv g x := rfl

lemma cont_res [LocallyCompactSpace M] {P : Type} [TopologicalSpace P] {g : P → Au M}
    (h : Continuous g) : Continuous fun p => res hinv (g p) := by
  refine cont_au ?_ ?_
  · exact (cont_ap (h.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · exact (cont_iv (h.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

lemma res_one : res hinv one = one := rfl
lemma res_mul (g g' : Au M) : res hinv (mul g g') = mul (res hinv g) (res hinv g') := rfl
lemma res_inv (g : Au M) : res hinv (inv g) = inv (res hinv g) := rfl

end res

end HE
end

section
/-! Local cut-offs of homeomorphisms of the interior -/

namespace HE
open Set Filter Topology Function

variable {n : ℕ} {M B : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace B]
  {U : Set M}

open Classical in
/-- extension by the identity -/
noncomputable def ext0 (h : U → U) (x : M) : M := if hx : x ∈ U then (h ⟨x, hx⟩ : M) else x

lemma ext0_coe (h : U → U) (x : U) : ext0 h (x : M) = h x := by
  unfold ext0; rw [dif_pos x.2]
lemma ext0_not (h : U → U) {x : M} (hx : x ∉ U) : ext0 h x = x := by
  unfold ext0; rw [dif_neg hx]
lemma ext0_inv {h h' : U → U} (H : LeftInverse h' h) (x : M) : ext0 h' (ext0 h x) = x := by
  by_cases hx : x ∈ U
  · have e := ext0_coe h ⟨x, hx⟩
    simp only [] at e
    rw [e, ext0_coe, H]
  · rw [ext0_not h hx, ext0_not h' hx]

lemma cont_ext0 (hU : IsOpen U) {P : Type} [TopologicalSpace P] {h : P → U → U} {L : Set U}
    (hL : IsCompact L) (hc : ∀ p x, ContinuousAt (fun q : P × U => h q.1 q.2) (p, x))
    (hid : ∀ p, ∀ x ∉ L, h p x = x) : Continuous fun q : P × M => ext0 (h q.1) q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, x⟩
  by_cases hx : x ∈ U
  · have oe : IsOpenEmbedding (Prod.map id Subtype.val : P × U → P × M) :=
      IsOpenEmbedding.id.prodMap hU.isOpenEmbedding_subtypeVal
    have := (oe.continuousAt_iff (g := fun q : P × M => ext0 (h q.1) q.2) (x := (p, ⟨x, hx⟩))).1 (by
      have h1 : ContinuousAt (fun q : P × U => ((h q.1 q.2 : U) : M)) (p, ⟨x, hx⟩) :=
        continuous_subtype_val.continuousAt.comp (hc p ⟨x, hx⟩)
      refine h1.congr (Eventually.of_forall fun q => ?_)
      exact (ext0_coe (h q.1) q.2).symm)
    exact this
  · have hLc : IsClosed (Subtype.val '' L : Set M) := (hL.image continuous_subtype_val).isClosed
    have hxL : x ∉ (Subtype.val '' L : Set M) := by
      rintro ⟨y, _, rfl⟩; exact hx y.2
    refine (continuousAt_snd (p := (p, x))).congr ?_
    have : ∀ᶠ q : P × M in 𝓝 (p, x), q.2 ∈ (Subtype.val '' L : Set M)ᶜ :=
      continuousAt_snd (hLc.isOpen_compl.mem_nhds hxL)
    filter_upwards [this] with q hq
    by_cases hqU : q.2 ∈ U
    · have := ext0_coe (h q.1) ⟨q.2, hqU⟩
      simp only [] at this
      rw [this, hid q.1 _ fun hh => hq ⟨_, hh, rfl⟩]
    · rw [ext0_not _ hqU]

variable (K : Col M B U) (hloc : ∀ y : U, ∃ psi : OpenPartialHomeomorph U (Fin n → ℝ), y ∈ psi.source)
include K hloc

theorem chi : ∃ N : Set (Au U), IsOpen N ∧ one ∈ N ∧ ∃ X : Au U → Au M, ContinuousOn X N ∧
    X one = one ∧ ∀ g ∈ N, ∀ x : U, 1/2 ≤ K.tau x → ap (X g) x = (ap g x : U) := by
  classical
  have hU := K.isOpenU
  haveI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hA : IsCompact {x : U | 1/2 ≤ K.tau x} := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' {x : U | 1/2 ≤ K.tau x} : Set M) = {x | 1/2 ≤ K.tau x} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hx' : 1/2 ≤ K.tau x := hx
        exact ⟨⟨x, (K.hU x).2 (by linarith)⟩, hx, rfl⟩
    rw [this]
    exact (isClosed_le continuous_const K.htau).isCompact
  have hF : EK.Fam (one : Au U) (fun g x => ap g x) (fun g x => iv g x) := by
    refine ⟨fun _ => rfl, Eventually.of_forall fun g => ⟨iv_ap g, ap_iv g⟩,
      Eventually.of_forall fun g x => ⟨?_, ?_⟩⟩
    · exact (cont_ap continuous_fst continuous_snd).continuousAt
    · exact (cont_iv continuous_fst continuous_snd).continuousAt
  obtain ⟨G, G', L, hG, hL, hGL, hGA⟩ := EK.cutoff hloc hA hF
  obtain ⟨N, hN, hNo, h1N⟩ := mem_nhds_iff.1 (hG.inv.and (hG.cont.and (hGL.and hGA)))
  have hG'L : ∀ g ∈ N, ∀ y ∉ L, G' g y = y := by
    intro g hg y hy
    conv_lhs => rw [← (hN hg).2.2.1 y hy]
    exact (hN hg).1.1 y
  have sub : ∀ {H : Au U → U → U}, (∀ g ∈ N, ∀ x, ContinuousAt (fun q : Au U × U => H q.1 q.2) (g, x)) →
      ∀ (p : N) (x : U), ContinuousAt (fun q : N × U => H q.1 q.2) (p, x) := by
    intro H hH p x
    exact ContinuousAt.comp (g := fun q : Au U × U => H q.1 q.2)
      (f := fun q : N × U => ((q.1 : Au U), q.2)) (hH p p.2 x)
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
  let X0 : C(N, Au M) := mkA (fun g x => ext0 (G g) x) (fun g x => ext0 (G' g) x)
    (cont_ext0 hU hL (h := fun g : N => G g) (sub fun g hg x => ((hN hg).2.1 x).1)
      fun g x hx => (hN g.2).2.2.1 x hx)
    (cont_ext0 hU hL (h := fun g : N => G' g) (sub fun g hg x => ((hN hg).2.1 x).2)
      fun g x hx => hG'L g g.2 x hx)
    (fun g x => ext0_inv (hN g.2).1.1 x) (fun g x => ext0_inv (hN g.2).1.2 x)
  refine ⟨N, hNo, h1N, fun g => if h : g ∈ N then X0 ⟨g, h⟩ else one, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine X0.continuous.congr fun g => ?_
    simp only [restrict_apply, dif_pos g.2]
  · simp only [dif_pos h1N]
    refine au_ext fun x => ?_
    change ext0 (G one) x = x
    by_cases hx : x ∈ U
    · have := ext0_coe (G one) ⟨x, hx⟩
      simp only [] at this
      rw [this, hG.zero]
    · exact ext0_not _ hx
  · intro g hg x hx
    simp only [dif_pos hg]
    change ext0 (G g) x = _
    rw [ext0_coe, (hN hg).2.2.2 x hx]

theorem chi2 (hinv : ∀ g : Au M, ∀ x ∈ U, ap g x ∈ U) :
    ∃ W : Set (ℝ × Au U), IsOpen W ∧ (∀ a, (a, one) ∈ W) ∧ ∃ X : ℝ × Au U → Au M,
      ContinuousOn X W ∧ (∀ a, X (a, one) = one) ∧
      ∀ a g, (a, g) ∈ W → ∀ x : U, Real.exp (-a) ≤ K.tau x → ap (X (a, g)) x = (ap g x : U) := by
  haveI : LocallyCompactSpace U := K.isOpenU.locallyCompactSpace
  obtain ⟨N, hN, h1, X, hX, hX1, hXg⟩ := chi K hloc
  have ct : Continuous fun q : ℝ × Au U => K.thA q.1 := K.thA.continuous.comp continuous_fst
  have cr := cont_res hinv ct
  let T : ℝ × Au U → Au U := fun q => mul (mul (res hinv (K.thA q.1)) q.2) (inv (res hinv (K.thA q.1)))
  have cT : Continuous T := cont_mul (cont_mul cr continuous_snd) (cont_inv cr)
  have T1 : ∀ a, T (a, one) = one := fun a => by
    change mul (mul (res hinv (K.thA a)) one) (inv (res hinv (K.thA a))) = one
    rw [mul_one', mul_inv']
  refine ⟨T ⁻¹' N, hN.preimage cT, fun a => by rw [mem_preimage, T1]; exact h1,
    fun q => mul (mul (inv (K.thA q.1)) (X (T q))) (K.thA q.1), ?_, ?_, ?_⟩
  · have hXT : ContinuousOn (fun q => X (T q)) (T ⁻¹' N) := hX.comp cT.continuousOn fun q hq => hq
    rw [continuousOn_iff_continuous_restrict] at hXT ⊢
    exact cont_mul (cont_mul (cont_inv (ct.comp continuous_subtype_val)) hXT)
      (ct.comp continuous_subtype_val)
  · intro a
    simp only [T1, hX1, mul_one', inv_mul']
  · intro a g hg x hx
    simp only [ap_mul]
    have hx1 : 1/2 ≤ K.tau (ap (K.thA a) x) := by
      rw [K.tau_thA]; exact ph_half a (K.t1 _) hx
    have e := hXg _ hg (ap (res hinv (K.thA a)) x) hx1
    rw [ap_res] at e
    rw [e]
    change iv (K.thA a) ((ap (mul (mul (res hinv (K.thA a)) g) (inv (res hinv (K.thA a))))
      (ap (res hinv (K.thA a)) x) : U) : M) = _
    rw [ap_mul, ap_inv, iv_ap, ap_mul, ap_res, iv_ap]

end HE
end

section
/-! Lifting paths of homeomorphisms of the interior -/

namespace HE
open Set Filter Topology Function

lemma sel {G : Type} [TopologicalSpace G] [TopologicalSpace.MetrizableSpace G] (Q : G → ℝ → Prop)
    (hup : ∀ g r r', r ≤ r' → Q g r → Q g r') (hloc : ∀ g, ∃ r, ∀ᶠ g' in 𝓝 g, Q g' r) :
    ∃ f : C(G, ℝ), ∀ g, Q g (f g) := by
  letI := TopologicalSpace.metrizableSpaceMetric G
  refine exists_continuous_forall_mem_convex_of_local_const (t := fun g => {r | Q g r}) ?_ hloc
  intro g
  have : IsUpperSet {r | Q g r} := fun r r' h hr => hup g r r' h hr
  exact this.ordConnected.convex

lemma small {G : Type} [TopologicalSpace G] {g0 : G} {R : G → ℝ → Prop}
    (h : ∀ᶠ q : G × ℝ in 𝓝 (g0, 0), R q.1 q.2) : ∃ a : ℝ, ∀ᶠ g in 𝓝 g0, R g (Real.exp (-a)) := by
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, hab⟩ := h
  have ht : Tendsto (fun a : ℝ => Real.exp (-a)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨a, ha'⟩ := (ht.eventually hb).exists
  exact ⟨a, ha.mono fun g hg => hab hg ha'⟩

variable {n : ℕ} {M B : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [TopologicalSpace B] {U : Set M}

/-- paths of homeomorphisms ending at the identity -/
abbrev Pa (U : Set M) := {g : C(unitInterval, Au U) // g 1 = one}

lemma metr_Pa (hU : IsOpen U) : TopologicalSpace.MetrizableSpace (Pa U) := by
  haveI : LocallyCompactSpace U := hU.locallyCompactSpace
  haveI := metr_Au U
  haveI := metr_C unitInterval (Au U)
  exact IsEmbedding.subtypeVal.metrizableSpace

lemma cont_ev {Z : Type} [TopologicalSpace Z] {g : Z → Pa U} {t : Z → unitInterval}
    (hg : Continuous g) (ht : Continuous t) : Continuous fun z => (g z).1 (t z) := by
  have h1 : Continuous fun z => (g z).1 := continuous_subtype_val.comp hg
  have : Continuous fun q : C(unitInterval, Au U) × unitInterval => q.1 q.2 :=
    ContinuousEval.continuous_eval
  exact this.comp (h1.prodMk ht)

lemma um_mem (e : ℝ) (he : 0 < e) (j : ℕ) (t : unitInterval) :
    max (t : ℝ) (1 - j * e) ∈ unitInterval := by
  constructor
  · exact le_max_of_le_left t.2.1
  · refine max_le t.2.2 ?_
    have : 0 ≤ (j : ℝ) * e := by positivity
    linarith

/-- the moving time -/
noncomputable def um (r : ℝ) (j : ℕ) (t : unitInterval) : unitInterval :=
  ⟨max (t : ℝ) (1 - j * Real.exp (-r)), um_mem _ (Real.exp_pos _) j t⟩

noncomputable def Ph (X : ℝ × Au U → Au M) (a r : Pa U → ℝ) : ℕ → Pa U × unitInterval → Au M
  | 0, _ => one
  | (j+1), q => mul (X (a q.1, mul (q.1.1 (um (r q.1) (j+1) q.2)) (inv (q.1.1 (um (r q.1) j q.2)))))
      (Ph X a r j q)

lemma um_zero (r : ℝ) (t : unitInterval) : um r 0 t = 1 := by
  apply Subtype.ext
  change max (t : ℝ) (1 - ((0 : ℕ) : ℝ) * Real.exp (-r)) = 1
  simp [t.2.2]

lemma um_one (r : ℝ) (j : ℕ) : um r j 1 = 1 := by
  apply Subtype.ext
  change max (1 : ℝ) (1 - j * Real.exp (-r)) = 1
  apply max_eq_left
  have : 0 ≤ (j : ℝ) * Real.exp (-r) := by positivity
  linarith

lemma um_big {r : ℝ} {j : ℕ} (t : unitInterval) (h : Real.exp r ≤ j) : um r j t = t := by
  apply Subtype.ext
  change max (t : ℝ) (1 - j * Real.exp (-r)) = t
  apply max_eq_left
  have : 1 ≤ (j : ℝ) * Real.exp (-r) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos r)]; exact h
  have := t.2.1
  linarith

lemma um_dist (r : ℝ) (j : ℕ) (t : unitInterval) :
    |((um r j t : unitInterval) : ℝ) - (um r (j+1) t : unitInterval)| ≤ Real.exp (-r) := by
  change |max (t : ℝ) (1 - j * Real.exp (-r)) - max (t : ℝ) (1 - ((j+1 : ℕ) : ℝ) * Real.exp (-r))| ≤ _
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  have := Real.exp_pos (-r)
  rw [sub_self, abs_zero]
  push_cast
  rw [show 1 - (j:ℝ) * Real.exp (-r) - (1 - (j + 1) * Real.exp (-r)) = Real.exp (-r) by ring,
    abs_of_pos this]
  exact max_le this.le le_rfl

variable (K : Col M B U) (hloc : ∀ y : U, ∃ psi : OpenPartialHomeomorph U (Fin n → ℝ), y ∈ psi.source)
include K hloc

theorem lift (hinv : ∀ g : Au M, ∀ x ∈ U, ap g x ∈ U) :
    ∃ Φ : Pa U × unitInterval → Au M, Continuous Φ ∧ (∀ g, Φ (g, 1) = one) ∧
      ∀ g t, ∀ x : U, K.tau x = 1 → ap (Φ (g, t)) x = (ap (g.1 t) x : U) := by
  have hU := K.isOpenU
  haveI : LocallyCompactSpace U := hU.locallyCompactSpace
  haveI := metr_Pa hU
  obtain ⟨W, hW, hW1, X, hX, hX1, hXg⟩ := chi2 K hloc hinv
  have hA : IsCompact {x : U | K.tau x = 1} := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' {x : U | K.tau x = 1} : Set M) = {x | K.tau x = 1} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hx' : K.tau x = 1 := hx
        exact ⟨⟨x, (K.hU x).2 (by linarith)⟩, hx, rfl⟩
    rw [this]
    exact (isClosed_eq K.htau continuous_const).isCompact
  -- first selection
  obtain ⟨a, ha⟩ : ∃ a : C(Pa U, ℝ), ∀ g : Pa U, ∀ t : unitInterval, ∀ x : U, K.tau x = 1 →
      Real.exp (-(a g)) ≤ K.tau (ap (g.1 t) x : U) := by
    refine sel (fun (g : Pa U) a => ∀ t : unitInterval, ∀ x : U, K.tau x = 1 →
      Real.exp (-a) ≤ K.tau (ap (g.1 t) x : U)) ?_ ?_
    · intro g r r' h hr t x hx
      exact (Real.exp_le_exp.2 (by linarith)).trans (hr t x hx)
    · intro g0
      refine small (R := fun (g : Pa U) e => ∀ t : unitInterval, ∀ x : U, K.tau x = 1 →
        e ≤ K.tau (ap (g.1 t) x : U)) ?_
      have : ∀ᶠ q : Pa U × ℝ in 𝓝 (g0, 0), ∀ z ∈ (univ : Set unitInterval) ×ˢ {x : U | K.tau x = 1},
          q.2 < K.tau (ap (q.1.1 z.1) z.2 : U) := by
        refine (isCompact_univ.prod hA).eventually_forall_of_forall_eventually ?_
        rintro ⟨t, x⟩ -
        have c1 : Continuous fun p : (Pa U × ℝ) × (unitInterval × U) =>
            K.tau (ap (p.1.1.1 p.2.1) p.2.2 : U) :=
          K.htau.comp (continuous_subtype_val.comp (cont_ap (cont_ev
            (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))
            (continuous_snd.comp continuous_snd)))
        have c2 : Continuous fun p : (Pa U × ℝ) × (unitInterval × U) => p.1.2 :=
          continuous_snd.comp continuous_fst
        exact c2.continuousAt.eventually_lt c1.continuousAt ((K.hU _).1 (ap (g0.1 t) x).2)
      filter_upwards [this] with q hq t x hx
      exact (hq (t, x) ⟨mem_univ _, hx⟩).le
  -- second selection
  obtain ⟨r, hr⟩ : ∃ r : C(Pa U, ℝ), ∀ g : Pa U, ∀ s t : unitInterval, |(s:ℝ) - t| ≤ Real.exp (-(r g)) →
      (a g, mul (g.1 t) (inv (g.1 s))) ∈ W := by
    refine sel (fun (g : Pa U) r => ∀ s t : unitInterval, |(s:ℝ) - t| ≤ Real.exp (-r) →
      (a g, mul (g.1 t) (inv (g.1 s))) ∈ W) ?_ ?_
    · intro g r r' h hr s t hst
      exact hr s t (hst.trans (Real.exp_le_exp.2 (by linarith)))
    · intro g0
      refine small (R := fun (g : Pa U) e => ∀ s t : unitInterval, |(s:ℝ) - t| ≤ e →
        (a g, mul (g.1 t) (inv (g.1 s))) ∈ W) ?_
      have : ∀ᶠ q : Pa U × ℝ in 𝓝 (g0, 0), ∀ z ∈ (univ : Set (unitInterval × unitInterval)),
          |(z.1:ℝ) - z.2| ≤ q.2 → (a q.1, mul (q.1.1 z.2) (inv (q.1.1 z.1))) ∈ W := by
        refine isCompact_univ.eventually_forall_of_forall_eventually ?_
        rintro ⟨s, t⟩ -
        by_cases hst : s = t
        · subst hst
          have c1 : Continuous fun p : (Pa U × ℝ) × (unitInterval × unitInterval) =>
              (a p.1.1, mul (p.1.1.1 p.2.2) (inv (p.1.1.1 p.2.1))) :=
            (a.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
              (cont_mul (cont_ev (continuous_fst.comp continuous_fst)
                (continuous_snd.comp continuous_snd)) (cont_inv (cont_ev
                (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))))
          have : ∀ᶠ p : (Pa U × ℝ) × (unitInterval × unitInterval) in 𝓝 ((g0, 0), (s, s)),
              (a p.1.1, mul (p.1.1.1 p.2.2) (inv (p.1.1.1 p.2.1))) ∈ W := by
            refine c1.continuousAt (hW.mem_nhds ?_)
            change (a g0, mul (g0.1 s) (inv (g0.1 s))) ∈ W
            rw [mul_inv']; exact hW1 _
          exact this.mono fun p hp _ => hp
        · have c1 : Continuous fun p : (Pa U × ℝ) × (unitInterval × unitInterval) =>
              |(p.2.1 : ℝ) - p.2.2| :=
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
              (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).abs
          have c2 : Continuous fun p : (Pa U × ℝ) × (unitInterval × unitInterval) => p.1.2 :=
            continuous_snd.comp continuous_fst
          have : ∀ᶠ p : (Pa U × ℝ) × (unitInterval × unitInterval) in 𝓝 ((g0, 0), (s, t)),
              p.1.2 < |(p.2.1 : ℝ) - p.2.2| := by
            refine c2.continuousAt.eventually_lt c1.continuousAt ?_
            exact abs_pos.2 (sub_ne_zero.2 fun h => hst (Subtype.ext h))
          exact this.mono fun p hp h => absurd h (not_le.2 hp)
      filter_upwards [this] with q hq s t hst
      exact hq (s, t) (mem_univ _) hst
  have memW : ∀ (j : ℕ) (q : Pa U × unitInterval),
      (a q.1, mul (q.1.1 (um (r q.1) (j+1) q.2)) (inv (q.1.1 (um (r q.1) j q.2)))) ∈ W :=
    fun j q => hr _ _ _ (um_dist _ _ _)
  have cum : ∀ j : ℕ, Continuous fun q : Pa U × unitInterval => um (r q.1) j q.2 := by
    intro j
    unfold um
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_snd).max (continuous_const.sub
      (continuous_const.mul (Real.continuous_exp.comp (r.continuous.comp continuous_fst).neg)))
  have cPh : ∀ j, Continuous (Ph X a r j) := by
    intro j
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      refine cont_mul (g := fun q : Pa U × unitInterval => X (a q.1, mul (q.1.1 (um (r q.1) (j+1) q.2))
        (inv (q.1.1 (um (r q.1) j q.2))))) (hX.comp_continuous ?_ (memW j)) ih
      exact (a.continuous.comp continuous_fst).prodMk (cont_mul (cont_ev continuous_fst (cum _))
        (cont_inv (cont_ev continuous_fst (cum _))))
  have Ph1 : ∀ j g, Ph X a r j (g, 1) = one := by
    intro j g
    induction j with
    | zero => rfl
    | succ j ih =>
      change mul (X (a g, mul (g.1 (um (r g) (j+1) 1)) (inv (g.1 (um (r g) j 1))))) (Ph X a r j (g, 1)) = one
      rw [ih, um_one, um_one, mul_inv', hX1, mul_one']
  have PhA : ∀ j g t, ∀ x : U, K.tau x = 1 → ap (Ph X a r j (g, t)) x = (ap (g.1 (um (r g) j t)) x : U) := by
    intro j g t x hx
    induction j with
    | zero => rw [um_zero, g.2]; rfl
    | succ j ih =>
      change ap (mul (X (a g, mul (g.1 (um (r g) (j+1) t)) (inv (g.1 (um (r g) j t)))))
        (Ph X a r j (g, t))) x = _
      rw [ap_mul, ih, hXg _ _ (memW j (g, t)) _ (ha g _ x hx), ap_mul, ap_inv, iv_ap]
  have PhS : ∀ (j : ℕ) g t, Real.exp (r g) ≤ j → ∀ i : ℕ, Ph X a r (j + i) (g, t) = Ph X a r j (g, t) := by
    intro j g t hj i
    induction i with
    | zero => rfl
    | succ i ih =>
      change mul (X (a g, mul (g.1 (um (r g) (j+i+1) t)) (inv (g.1 (um (r g) (j+i) t)))))
        (Ph X a r (j+i) (g, t)) = _
      have h1 : Real.exp (r g) ≤ ((j + i : ℕ) : ℝ) := hj.trans (by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
      have h2 : Real.exp (r g) ≤ ((j + i + 1 : ℕ) : ℝ) := h1.trans (by push_cast; linarith)
      rw [um_big t h1, um_big t h2, mul_inv', hX1, one_mul', ih]
  refine ⟨fun q => Ph X a r ⌈Real.exp (r q.1)⌉₊ q, ?_, fun g => Ph1 _ g, fun g t x hx => ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨g0, t0⟩
    set J := ⌈Real.exp (r g0) + 1⌉₊ with hJ
    refine (cPh J).continuousAt.congr ?_
    have c1 : Continuous fun q : Pa U × unitInterval => Real.exp (r q.1) :=
      Real.continuous_exp.comp (r.continuous.comp continuous_fst)
    have : ∀ᶠ q : Pa U × unitInterval in 𝓝 (g0, t0), Real.exp (r q.1) < Real.exp (r g0) + 1 :=
      c1.continuousAt.eventually_lt_const (by simp)
    filter_upwards [this] with q hq
    have h1 : ⌈Real.exp (r q.1)⌉₊ ≤ J := Nat.ceil_mono hq.le
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h1
    rw [hi]
    exact PhS _ q.1 q.2 (Nat.le_ceil _) i
  · simp only []
    rw [PhA _ g t x hx, um_big t (Nat.le_ceil _)]

end HE
end

section
/-! The Alexander trick towards the end of the interior -/

namespace HE
open Set Filter Topology Function

variable {M B : Type} [TopologicalSpace M] [TopologicalSpace B] {U : Set M} (K : Col M B U)

/-- homeomorphisms of the interior fixing the core -/
abbrev Fx := {g : Au U // ∀ x : U, K.tau x = 1 → ap g x = x}

lemma Fx_iv (g : Fx K) (x : U) (h : K.tau x = 1) : iv g.1 x = x := by
  conv_lhs => rw [← g.2 x h]
  exact iv_ap _ _

def Fx_inv (g : Fx K) : Fx K := ⟨inv g.1, fun x h => Fx_iv K g x h⟩

lemma Fx_C (g : Fx K) (x : U) (h : (x : M) ∈ K.C) : ((ap g.1 x : U) : M) ∈ K.C := by
  by_contra hcon
  have h1 := g.2 _ (K.notC hcon)
  have h2 := ap_inj _ h1
  rw [h2] at hcon
  exact hcon h

lemma pre_mem {u : ℝ} {x : U} (hx : (x : M) ∈ K.C) (hu : K.tau x ≤ 1 - u) :
    0 < K.tau x / (1 - u) ∧ K.tau x / (1 - u) ≤ 1 ∧ K.c (K.bb x, K.tau x / (1 - u)) ∈ U := by
  have h0 := (K.hU x).1 x.2
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < K.tau x / (1 - u) := div_pos h0 h1
  have h3 : K.tau x / (1 - u) ≤ 1 := by rwa [div_le_one h1]
  refine ⟨h2, h3, ?_⟩
  rw [K.hU, K.tauc _ _ h2.le h3]; exact h2

open Classical in
/-- the unscaled point -/
noncomputable def pre (u : ℝ) (x : U) : U :=
  if h : K.c (K.bb x, K.tau x / (1 - u)) ∈ U then ⟨_, h⟩ else x

lemma pre_eq {u : ℝ} {x : U} (hx : (x : M) ∈ K.C) (hu : K.tau x ≤ 1 - u) :
    (pre K u x : M) = K.c (K.bb x, K.tau x / (1 - u)) := by
  unfold pre; rw [dif_pos (pre_mem K hx hu).2.2]

open Classical in
noncomputable def af (u : ℝ) (g : Fx K) (x : U) : M :=
  if (x : M) ∈ K.C ∧ K.tau x ≤ 1 - u then
    K.c (K.bb (ap g.1 (pre K u x) : U), (1 - u) * K.tau (ap g.1 (pre K u x) : U)) else x

lemma af_eq {u : ℝ} (g : Fx K) {x : U} (h : (x : M) ∈ K.C ∧ K.tau x ≤ 1 - u) :
    af K u g x = K.c (K.bb (ap g.1 (pre K u x) : U), (1 - u) * K.tau (ap g.1 (pre K u x) : U)) := by
  unfold af; rw [if_pos h]

lemma af_pos {u : ℝ} (hu0 : 0 ≤ u) (g : Fx K) {x : U} (hx : (x : M) ∈ K.C) (hu : K.tau x ≤ 1 - u) :
    af K u g x ∈ K.C ∧ K.tau (af K u g x) = (1 - u) * K.tau (ap g.1 (pre K u x) : U) ∧
    K.bb (af K u g x) = K.bb (ap g.1 (pre K u x) : U) ∧ ((ap g.1 (pre K u x) : U) : M) ∈ K.C ∧
    0 < 1 - u := by
  have h0 := (K.hU x).1 x.2
  have h1 : 0 < 1 - u := by linarith
  have a1 := K.t0 (ap g.1 (pre K u x) : U)
  have a2 := K.t1 (ap g.1 (pre K u x) : U)
  have b1 : 0 ≤ (1 - u) * K.tau (ap g.1 (pre K u x) : U) := by positivity
  have b2 : (1 - u) * K.tau (ap g.1 (pre K u x) : U) ≤ 1 := by nlinarith
  have hp : (pre K u x : M) ∈ K.C := by
    rw [pre_eq K hx hu]
    obtain ⟨c1, c2, _⟩ := pre_mem K hx hu
    exact K.cC _ _ c1.le c2
  unfold af
  rw [if_pos ⟨hx, hu⟩]
  exact ⟨K.cC _ _ b1 b2, K.tauc _ _ b1 b2, K.bbc _ _ b1 b2, Fx_C K g _ hp, h1⟩

lemma af_mem {u : ℝ} (hu0 : 0 ≤ u) (g : Fx K) (x : U) : af K u g x ∈ U := by
  by_cases h : (x : M) ∈ K.C ∧ K.tau x ≤ 1 - u
  · obtain ⟨_, h2, _, _, h1⟩ := af_pos K hu0 g h.1 h.2
    rw [K.hU, h2]
    exact mul_pos h1 ((K.hU _).1 (ap g.1 (pre K u x)).2)
  · unfold af; rw [if_neg h]; exact x.2

lemma af_inv {u : ℝ} (hu0 : 0 ≤ u) (g g' : Fx K) (hg : ∀ x, ap g'.1 (ap g.1 x) = x) (x : U) :
    af K u g' ⟨af K u g x, af_mem K hu0 g x⟩ = x := by
  by_cases h : (x : M) ∈ K.C ∧ K.tau x ≤ 1 - u
  · obtain ⟨h3, h2, h4, h5, h1⟩ := af_pos K hu0 g h.1 h.2
    have a2 := K.t1 (ap g.1 (pre K u x) : U)
    have h6 : K.tau (af K u g x) ≤ 1 - u := by rw [h2]; nlinarith
    have e : pre K u ⟨af K u g x, af_mem K hu0 g x⟩ = ap g.1 (pre K u x) := by
      apply Subtype.ext
      rw [pre_eq K (x := ⟨af K u g x, af_mem K hu0 g x⟩) h3 h6]
      simp only []
      rw [h2, h4, mul_div_cancel_left₀ _ h1.ne', K.cinv _ h5]
    rw [af_eq K g' (x := ⟨af K u g x, af_mem K hu0 g x⟩) ⟨h3, h6⟩, e, hg, pre_eq K h.1 h.2]
    obtain ⟨c1, c2, _⟩ := pre_mem K h.1 h.2
    rw [K.bbc _ _ c1.le c2, K.tauc _ _ c1.le c2, mul_div_cancel₀ _ h1.ne', K.cinv _ h.1]
  · have e : af K u g x = x := by unfold af; rw [if_neg h]
    have e2 : (⟨af K u g x, af_mem K hu0 g x⟩ : U) = x := Subtype.ext e
    rw [e2]; unfold af; rw [if_neg h]

lemma cont_af [LocallyCompactSpace U] :
    Continuous fun q : (unitInterval × Fx K) × U => af K (q.1.1 : ℝ) q.1.2 q.2 := by
  classical
  have cx : Continuous fun q : (unitInterval × Fx K) × U => (q.2 : M) :=
    continuous_subtype_val.comp continuous_snd
  have cu : Continuous fun q : (unitInterval × Fx K) × U => (1 - (q.1.1 : ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have ct : Continuous fun q : (unitInterval × Fx K) × U => K.tau q.2 := K.htau.comp cx
  set S1 : Set ((unitInterval × Fx K) × U) := {q | (q.2 : M) ∈ K.C ∧ K.tau q.2 ≤ 1 - (q.1.1 : ℝ)}
  set S2 : Set ((unitInterval × Fx K) × U) := {q | 1 - (q.1.1 : ℝ) ≤ K.tau q.2}
  have c1 : IsClosed S1 := (K.hC.preimage cx).inter (isClosed_le ct cu)
  have c2 : IsClosed S2 := isClosed_le cu ct
  have e1 : ContinuousOn (fun q : (unitInterval × Fx K) × U => af K (q.1.1 : ℝ) q.1.2 q.2) S1 := by
    have p1 : ContinuousOn (fun q : (unitInterval × Fx K) × U => pre K (q.1.1 : ℝ) q.2) S1 := by
      rw [continuousOn_iff_continuous_restrict, IsEmbedding.subtypeVal.continuous_iff]
      have : ContinuousOn (fun q : (unitInterval × Fx K) × U =>
          K.c (K.bb q.2, K.tau q.2 / (1 - (q.1.1 : ℝ)))) S1 := by
        refine K.cont_mv cx.continuousOn (fun z hz => hz.1) (ct.continuousOn.div cu.continuousOn ?_)
        intro q hq
        have := (K.hU q.2).1 q.2.2
        have h2 := hq.2
        linarith
      rw [continuousOn_iff_continuous_restrict] at this
      refine this.congr fun q => ?_
      exact (pre_eq K q.2.1 q.2.2).symm
    have p2 : ContinuousOn (fun q : (unitInterval × Fx K) × U =>
        ((ap q.1.2.1 (pre K (q.1.1 : ℝ) q.2) : U) : M)) S1 := by
      rw [continuousOn_iff_continuous_restrict] at p1 ⊢
      exact continuous_subtype_val.comp (cont_ap (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))) p1)
    have p3 := K.cont_mv p2 (fun q hq => (af_pos K q.1.1.2.1 q.1.2 hq.1 hq.2).2.2.2.1)
      (cu.continuousOn.mul (K.htau.comp_continuousOn p2))
    refine p3.congr fun q hq => ?_
    exact af_eq K q.1.2 ⟨hq.1, hq.2⟩
  have e2 : ContinuousOn (fun q : (unitInterval × Fx K) × U => af K (q.1.1 : ℝ) q.1.2 q.2) S2 := by
    refine cx.continuousOn.congr fun q hq => ?_
    simp only []
    by_cases h : (q.2 : M) ∈ K.C ∧ K.tau q.2 ≤ 1 - (q.1.1 : ℝ)
    · have e : 1 - (q.1.1 : ℝ) = K.tau q.2 := le_antisymm hq h.2
      have h0 := (K.hU q.2).1 q.2.2
      have e3 := pre_eq K h.1 h.2
      rw [e, div_self h0.ne'] at e3
      have e4 : K.tau (pre K (q.1.1 : ℝ) q.2) = 1 := by
        rw [e3, K.tauc _ _ zero_le_one le_rfl]
      unfold af
      rw [if_pos h, q.1.2.2 _ e4, e4, e3, K.bbc _ _ zero_le_one le_rfl, mul_one, e, K.cinv _ h.1]
    · unfold af; rw [if_neg h]
  have := e1.union_of_isClosed e2 c1 c2
  rw [← continuousOn_univ]
  refine this.mono fun q _ => ?_
  by_cases h : (q.2 : M) ∈ K.C
  · rcases le_total (K.tau q.2) (1 - (q.1.1 : ℝ)) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr h'
  · refine Or.inr ?_
    change 1 - (q.1.1 : ℝ) ≤ K.tau q.2
    rw [K.notC h]
    linarith [q.1.1.2.1]

lemma cont_Fx_inv [LocallyCompactSpace U] : Continuous (Fx_inv K) :=
  (cont_inv continuous_subtype_val).subtype_mk _

def Fx_one : Fx K := ⟨one, fun _ _ => rfl⟩

theorem alex [LocallyCompactSpace U] : ∃ A : unitInterval × Fx K → Au U, Continuous A ∧
    (∀ g, A (0, g) = g.1) ∧ (∀ g, A (1, g) = one) ∧ (∀ u, A (u, Fx_one K) = one) ∧
    ∀ q, ∀ x : U, K.tau x = 1 → ap (A q) x = x := by
  classical
  let A : C(unitInterval × Fx K, Au U) := mkA (fun p x => ⟨af K (p.1 : ℝ) p.2 x, af_mem K p.1.2.1 _ _⟩)
    (fun p x => ⟨af K (p.1 : ℝ) (Fx_inv K p.2) x, af_mem K p.1.2.1 _ _⟩)
    ((cont_af K).subtype_mk _)
    (((cont_af K).comp ((((continuous_fst.comp continuous_fst).prodMk ((cont_Fx_inv K).comp
      (continuous_snd.comp continuous_fst)))).prodMk continuous_snd)).subtype_mk _)
    (fun p x => Subtype.ext (af_inv K p.1.2.1 p.2 (Fx_inv K p.2) (fun x => iv_ap _ _) x))
    (fun p x => Subtype.ext (af_inv K p.1.2.1 (Fx_inv K p.2) p.2 (fun x => ap_iv _ _) x))
  have apA : ∀ p x, ((ap (A p) x : U) : M) = af K (p.1 : ℝ) p.2 x := fun p x => rfl
  refine ⟨A, A.continuous, fun g => ?_, fun g => ?_, fun u => ?_, fun q x hx => ?_⟩
  · refine au_ext fun x => Subtype.ext ?_
    rw [apA]
    change af K 0 g x = _
    by_cases h : (x : M) ∈ K.C
    · have h1 : K.tau x ≤ 1 - 0 := by rw [sub_zero]; exact K.t1 _
      have e : pre K 0 x = x := Subtype.ext (by
        rw [pre_eq K h h1, sub_zero, div_one, K.cinv _ h])
      unfold af
      rw [if_pos ⟨h, h1⟩, e, sub_zero, one_mul, K.cinv _ (Fx_C K g x h)]
    · unfold af
      rw [if_neg fun hh => h hh.1, g.2 x (K.notC h)]
  · refine au_ext fun x => Subtype.ext ?_
    rw [apA]
    change af K 1 g x = _
    unfold af
    rw [if_neg]
    · rfl
    · rintro ⟨_, h⟩
      have := (K.hU x).1 x.2
      linarith
  · refine au_ext fun x => Subtype.ext ?_
    rw [apA]
    change af K (u : ℝ) (Fx_one K) x = x
    by_cases h : (x : M) ∈ K.C ∧ K.tau x ≤ 1 - (u : ℝ)
    · obtain ⟨c1, c2, _⟩ := pre_mem K h.1 h.2
      have h0 := (K.hU x).1 x.2
      have e := pre_eq K h.1 h.2
      unfold af
      rw [if_pos h]
      change K.c (K.bb (pre K (u:ℝ) x : U), (1 - (u:ℝ)) * K.tau (pre K (u:ℝ) x : U)) = x
      rw [e, K.bbc _ _ c1.le c2, K.tauc _ _ c1.le c2, mul_div_cancel₀ _ (by linarith), K.cinv _ h.1]
    · unfold af; rw [if_neg h]
  · refine Subtype.ext ?_
    rw [apA]
    by_cases h : (x : M) ∈ K.C ∧ K.tau x ≤ 1 - (q.1 : ℝ)
    · have hu : (q.1 : ℝ) = 0 := by
        have := q.1.2.1
        have h2 := h.2
        rw [hx] at h2
        linarith
      have e : pre K (q.1:ℝ) x = x := Subtype.ext (by
        rw [pre_eq K h.1 h.2, hu, sub_zero, div_one, K.cinv _ h.1])
      unfold af
      rw [if_pos h, e, q.2.2 x hx, hu, sub_zero, one_mul, K.cinv _ h.1]
    · unfold af; rw [if_neg h]

end HE
end

section
/-! The homotopy equivalence -/

namespace HE
open Set Filter Topology Function

/-- the fiber of the restriction map -/
abbrev RF {M : Type} [TopologicalSpace M] (U : Set M) :=
  {z : Au M × C(unitInterval, Au U) //
    (∀ x : U, ((z.2 0).val.1 x).val = z.1.val.1 x.val) ∧ ∀ x : U, (z.2 1).val.1 x = x}

section
variable {M : Type} [TopologicalSpace M] {U : Set M}

lemma RF_ext {z z' : RF U} (h1 : z.1.1 = z'.1.1) (h2 : ∀ t, z.1.2 t = z'.1.2 t) : z = z' :=
  Subtype.ext (Prod.ext h1 (ContinuousMap.ext h2))

variable (hinv : ∀ g : Au M, ∀ x ∈ U, ap g x ∈ U)

lemma RF_zero (z : RF U) : z.1.2 0 = res hinv z.1.1 :=
  au_ext fun x => Subtype.ext (z.2.1 x)
lemma RF_one (z : RF U) : z.1.2 1 = one := au_ext fun x => z.2.2 x

lemma mkRF_mem {Z : Type} [TopologicalSpace Z] (h : Z → Au M)
    (g : Z × unitInterval → Au U) (hg : Continuous g) (h0 : ∀ z, g (z, 0) = res hinv (h z))
    (h1 : ∀ z, g (z, 1) = one) (z : Z) :
    (∀ x : U, ((((ContinuousMap.curry ⟨g, hg⟩) z) 0).val.1 x).val = (h z).val.1 x.val) ∧
      ∀ x : U, (((ContinuousMap.curry ⟨g, hg⟩) z) 1).val.1 x = x := by
  constructor
  · intro x
    change ((ap (g (z, 0)) x : U) : M) = ap (h z) x
    rw [h0]; rfl
  · intro x
    change ap (g (z, 1)) x = x
    rw [h1]; rfl

def mkRF {Z : Type} [TopologicalSpace Z] (h : Z → Au M) (hh : Continuous h)
    (g : Z × unitInterval → Au U) (hg : Continuous g) (h0 : ∀ z, g (z, 0) = res hinv (h z))
    (h1 : ∀ z, g (z, 1) = one) : C(Z, RF U) :=
  ⟨fun z => ⟨(h z, (ContinuousMap.curry ⟨g, hg⟩) z), mkRF_mem hinv h g hg h0 h1 z⟩,
    (hh.prodMk (ContinuousMap.curry ⟨g, hg⟩).continuous).subtype_mk _⟩

def toPa (z : RF U) : Pa U := ⟨z.1.2, RF_one z⟩
lemma cont_toPa : Continuous (toPa (U := U)) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _
end

noncomputable def tm (f : ℝ) (t : unitInterval) : unitInterval :=
  ⟨t * max 0 (min 1 f), by
    have h1 : 0 ≤ max 0 (min 1 f) := le_max_left _ _
    have h2 : max 0 (min 1 f) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨mul_nonneg t.2.1 h1, mul_le_one₀ t.2.2 h1 h2⟩⟩

lemma cont_tm {Z : Type} [TopologicalSpace Z] {f : Z → ℝ} {t : Z → unitInterval}
    (hf : Continuous f) (ht : Continuous t) : Continuous fun z => tm (f z) (t z) := by
  unfold tm
  exact ((continuous_subtype_val.comp ht).mul
    (continuous_const.max (continuous_const.min hf))).subtype_mk _
lemma tm_zero (f : ℝ) : tm f 0 = 0 := Subtype.ext (by simp [tm])
lemma tm_big {f : ℝ} (h : 1 ≤ f) (t : unitInterval) : tm f t = t :=
  Subtype.ext (by simp [tm, min_eq_left h])
lemma tm_small {f : ℝ} (h : f ≤ 0) (t : unitInterval) : tm f t = 0 :=
  Subtype.ext (by simp [tm, min_eq_right (h.trans zero_le_one), max_eq_left h])

variable {n : ℕ} {M B : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [TopologicalSpace B] {U : Set M}

/-- homeomorphisms of `M` fixing the core -/
abbrev Hc (K : Col M B U) := {g : Au M // ∀ x, K.tau x = 1 → ap g x = x}

theorem heq (K : Col M B U)
    (hloc : ∀ y : U, ∃ psi : OpenPartialHomeomorph U (Fin n → ℝ), y ∈ psi.source)
    (hinv : ∀ g : Au M, ∀ x ∈ U, ap g x ∈ U) :
    Nonempty (ContinuousMap.HomotopyEquiv (Hc K) (RF U)) := by
  haveI : LocallyCompactSpace U := K.isOpenU.locallyCompactSpace
  obtain ⟨Φ, cΦ, Φ1, ΦK⟩ := lift K hloc hinv
  obtain ⟨A, cA, A0, A1, Ao, AK⟩ := alex K
  have inU : ∀ x, K.tau x = 1 → x ∈ U := fun x hx => (K.hU x).2 (by rw [hx]; exact one_pos)
  -- alpha
  let rF : Hc K → Fx K := fun g => ⟨res hinv g.1, fun x hx => Subtype.ext (g.2 x hx)⟩
  have crF : Continuous rF := (cont_res hinv continuous_subtype_val).subtype_mk _
  let α : C(Hc K, RF U) := mkRF hinv (fun g => g.1) continuous_subtype_val
    (fun q => A (q.2, rF q.1)) (cA.comp (continuous_snd.prodMk (crF.comp continuous_fst)))
    (fun g => A0 _) (fun g => A1 _)
  have αt : ∀ g t, (toPa (α g)).1 t = A (t, rF g) := fun g t => rfl
  -- beta
  have cβ : Continuous fun z : RF U => mul (inv (Φ (toPa z, 0))) z.1.1 :=
    cont_mul (cont_inv (cΦ.comp (cont_toPa.prodMk continuous_const)))
      (continuous_fst.comp continuous_subtype_val)
  let β : C(RF U, Hc K) := ⟨fun z => ⟨mul (inv (Φ (toPa z, 0))) z.1.1, fun x hx => by
      have h1 := ΦK (toPa z) 0 ⟨x, inU x hx⟩ hx
      have h2 : (toPa z).1 0 = res hinv z.1.1 := RF_zero hinv z
      rw [h2, ap_res] at h1
      simp only [] at h1
      rw [ap_mul, ap_inv, ← h1, iv_ap]⟩, cβ.subtype_mk _⟩
  have βv : ∀ z, (β z).1 = mul (inv (Φ (toPa z, 0))) z.1.1 := fun z => rfl
  -- the left homotopy
  have left : (β.comp α).Homotopic (ContinuousMap.id _) := by
    have c1 : Continuous fun q : unitInterval × Hc K => mul (inv (Φ (toPa (α q.2), q.1))) q.2.1 :=
      cont_mul (cont_inv (cΦ.comp ((cont_toPa.comp (α.continuous.comp continuous_snd)).prodMk
        continuous_fst))) (continuous_subtype_val.comp continuous_snd)
    refine ⟨⟨⟨fun q => ⟨mul (inv (Φ (toPa (α q.2), q.1))) q.2.1, fun x hx => ?_⟩,
      c1.subtype_mk _⟩, fun g => ?_, fun g => ?_⟩⟩
    · have h1 := ΦK (toPa (α q.2)) q.1 ⟨x, inU x hx⟩ hx
      rw [αt, AK _ _ hx] at h1
      simp only [] at h1
      rw [ap_mul, ap_inv, q.2.2 x hx]
      conv_lhs => rw [← h1]
      exact iv_ap _ _
    · exact Subtype.ext rfl
    · refine Subtype.ext ?_
      change mul (inv (Φ (toPa (α g), 1))) g.1 = g.1
      rw [Φ1, inv_one', one_mul']
  -- the family delta
  have cg : Continuous fun q : RF U × unitInterval => (toPa q.1).1 q.2 :=
    cont_ev (cont_toPa.comp continuous_fst) continuous_snd
  have cr : Continuous fun q : RF U × unitInterval => res hinv (Φ (toPa q.1, q.2)) :=
    cont_res hinv (cΦ.comp ((cont_toPa.comp continuous_fst).prodMk continuous_snd))
  let δ : RF U × unitInterval → Fx K := fun q =>
    ⟨mul (inv (res hinv (Φ (toPa q.1, q.2)))) ((toPa q.1).1 q.2), fun x hx => by
      have h1 := ΦK (toPa q.1) q.2 x hx
      have h2 : ap (res hinv (Φ (toPa q.1, q.2))) x = ap ((toPa q.1).1 q.2) x := Subtype.ext h1
      rw [ap_mul, ap_inv, ← h2, iv_ap]⟩
  have cδ : Continuous δ := (cont_mul (cont_inv cr) cg).subtype_mk _
  have δ0 : ∀ z, δ (z, 0) = rF (β z) := fun z => by
    refine Subtype.ext ?_
    change mul (inv (res hinv (Φ (toPa z, 0)))) ((toPa z).1 0) = res hinv (β z).1
    rw [βv, res_mul, res_inv, show (toPa z).1 0 = res hinv z.1.1 from RF_zero hinv z]
  have δ1 : ∀ z, δ (z, 1) = Fx_one K := fun z => by
    refine Subtype.ext ?_
    change mul (inv (res hinv (Φ (toPa z, 1)))) ((toPa z).1 1) = one
    rw [Φ1, res_one, inv_one', one_mul']; exact (toPa z).2
  -- the middle map
  let mid : C(RF U, RF U) := mkRF hinv (fun z => (β z).1) (continuous_subtype_val.comp β.continuous)
    (fun q => (δ q).1) (continuous_subtype_val.comp cδ) (fun z => by rw [δ0]) (fun z => by rw [δ1]; rfl)
  have st1 : mid.Homotopic (ContinuousMap.id _) := by
    have c1 : Continuous fun q : unitInterval × RF U => mul (inv (Φ (toPa q.2, q.1))) q.2.1.1 :=
      cont_mul (cont_inv (cΦ.comp ((cont_toPa.comp continuous_snd).prodMk continuous_fst)))
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have c2 : Continuous fun q : (unitInterval × RF U) × unitInterval =>
        mul (inv (res hinv (Φ (toPa q.1.2, max q.1.1 q.2)))) ((toPa q.1.2).1 q.2) :=
      cont_mul (cont_inv (cr.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).max continuous_snd))))
        (cg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    refine ⟨⟨mkRF hinv _ c1 _ c2 (fun q => ?_) (fun q => ?_), fun z => ?_, fun z => ?_⟩⟩
    · simp only []
      rw [show (toPa q.2).1 0 = res hinv q.2.1.1 from RF_zero hinv q.2, res_mul, res_inv,
        max_eq_left (show (0 : unitInterval) ≤ q.1 from q.1.2.1)]
    · simp only []
      rw [max_eq_right (show q.1 ≤ (1 : unitInterval) from q.1.2.2), Φ1, res_one, inv_one', one_mul']; exact (toPa q.2).2
    · refine RF_ext rfl fun t => ?_
      change mul (inv (res hinv (Φ (toPa z, max 0 t)))) ((toPa z).1 t) = (δ (z, t)).1
      rw [max_eq_right (show (0 : unitInterval) ≤ t from t.2.1)]
    · refine RF_ext ?_ fun t => ?_
      · change mul (inv (Φ (toPa z, 1))) z.1.1 = z.1.1
        rw [Φ1, inv_one', one_mul']
      · change mul (inv (res hinv (Φ (toPa z, max 1 t)))) ((toPa z).1 t) = z.1.2 t
        rw [max_eq_left (show t ≤ (1 : unitInterval) from t.2.2), Φ1, res_one, inv_one', one_mul']; rfl
  have st2 : mid.Homotopic (α.comp β) := by
    have c1 : Continuous fun q : unitInterval × RF U => (β q.2).1 :=
      continuous_subtype_val.comp (β.continuous.comp continuous_snd)
    have cs : Continuous fun q : (unitInterval × RF U) × unitInterval => (q.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have c2 : Continuous fun q : (unitInterval × RF U) × unitInterval =>
        A (tm (2 * (q.1.1 : ℝ)) q.2, δ (q.1.2, tm (2 - 2 * (q.1.1 : ℝ)) q.2)) :=
      cA.comp ((cont_tm (continuous_const.mul cs) continuous_snd).prodMk
        (cδ.comp ((continuous_snd.comp continuous_fst).prodMk
          (cont_tm (continuous_const.sub (continuous_const.mul cs)) continuous_snd))))
    refine ⟨⟨mkRF hinv _ c1 _ c2 (fun q => ?_) (fun q => ?_), fun z => ?_, fun z => ?_⟩⟩
    · simp only []
      rw [tm_zero, tm_zero, A0, δ0]
    · simp only []
      rcases le_total 1 (2 * (q.1 : ℝ)) with h | h
      · rw [tm_big h, A1]
      · rw [tm_big (f := 2 - 2 * (q.1 : ℝ)) (by linarith), δ1, Ao]
    · refine RF_ext rfl fun t => ?_
      change A (tm (2 * ((0 : unitInterval) : ℝ)) t, δ (z, tm (2 - 2 * ((0 : unitInterval) : ℝ)) t)) = (δ (z, t)).1
      rw [tm_small (by simp), tm_big (by simp), A0]
    · refine RF_ext rfl fun t => ?_
      change A (tm (2 * ((1 : unitInterval) : ℝ)) t, δ (z, tm (2 - 2 * ((1 : unitInterval) : ℝ)) t)) =
        A (t, rF (β z))
      rw [tm_big (by simp), tm_small (by simp), δ0]
  exact ⟨⟨α, β, left, st2.symm.trans st1⟩⟩

end HE
end

section
/-! Concordances are the homeomorphisms fixing the core -/

namespace HE
open Set Filter Topology Function

/-- concordances -/
abbrev Con (B : Type) [TopologicalSpace B] := {h : Au (B × unitInterval) // ∀ b : B, h.val.1 (b, 0) = (b, 0)}

variable {M B : Type} [TopologicalSpace M] [TopologicalSpace B] {U : Set M} (K : Col M B U)

def fl (x : M) : B × unitInterval :=
  (K.bb x, ⟨1 - K.tau x, by linarith [K.t1 x], by linarith [K.t0 x]⟩)
def fc (q : B × unitInterval) : M := K.c (q.1, 1 - (q.2 : ℝ))

lemma fc_C (q : B × unitInterval) : fc K q ∈ K.C :=
  K.cC _ _ (by linarith [q.2.2.2]) (by linarith [q.2.2.1])
lemma tau_fc (q : B × unitInterval) : K.tau (fc K q) = 1 - q.2 :=
  K.tauc _ _ (by linarith [q.2.2.2]) (by linarith [q.2.2.1])
lemma fl_fc (q : B × unitInterval) : fl K (fc K q) = q := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · exact K.bbc _ _ (by linarith [q.2.2.2]) (by linarith [q.2.2.1])
  · change 1 - K.tau (fc K q) = q.2
    rw [tau_fc]; ring
lemma fc_fl {x : M} (h : x ∈ K.C) : fc K (fl K x) = x := by
  change K.c (K.bb x, 1 - (1 - K.tau x)) = x
  rw [sub_sub_cancel, K.cinv x h]
lemma cont_fc : Continuous (fc K) :=
  K.hc.comp (continuous_fst.prodMk (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
lemma cont_fl : ContinuousOn (fl K) K.C := by
  refine K.hbb.prodMk (Continuous.continuousOn ?_)
  exact (continuous_const.sub K.htau).subtype_mk _
lemma fl_one {x : M} (h : K.tau x = 1) : fl K x = (K.bb x, 0) :=
  Prod.ext rfl (Subtype.ext (by change 1 - K.tau x = 0; rw [h, sub_self]))
lemma fc_zero (b : B) : K.tau (fc K (b, 0)) = 1 := by rw [tau_fc]; simp

lemma Con_iv (k : Con B) (b : B) : iv k.1 (b, 0) = (b, 0) := by
  conv_lhs => rw [← k.2 b]
  exact iv_ap _ _

open Classical in
noncomputable def ek (k : Au (B × unitInterval)) (x : M) : M :=
  if x ∈ K.C then fc K (ap k (fl K x)) else x

lemma ek_pos (k : Au (B × unitInterval)) {x : M} (h : x ∈ K.C) : ek K k x = fc K (ap k (fl K x)) := by
  unfold ek; rw [if_pos h]
lemma ek_neg (k : Au (B × unitInterval)) {x : M} (h : x ∉ K.C) : ek K k x = x := by
  unfold ek; rw [if_neg h]

lemma ek_inv (k : Au (B × unitInterval)) (x : M) : ek K (inv k) (ek K k x) = x := by
  by_cases h : x ∈ K.C
  · rw [ek_pos K k h, ek_pos K _ (fc_C K _), fl_fc, ap_inv, iv_ap, fc_fl K h]
  · rw [ek_neg K k h, ek_neg K _ h]

lemma ek_one {k : Au (B × unitInterval)} (hk : ∀ b : B, ap k (b, 0) = (b, 0)) {x : M}
    (hx : K.tau x = 1) : ek K k x = x := by
  by_cases h : x ∈ K.C
  · rw [ek_pos K k h, fl_one K hx, hk, ← fl_one K hx, fc_fl K h]
  · exact ek_neg K k h

lemma cont_ek [LocallyCompactSpace B] {P : Type} [TopologicalSpace P] {k : P → Au (B × unitInterval)}
    (hk : Continuous k) (h0 : ∀ p, ∀ b : B, ap (k p) (b, 0) = (b, 0)) :
    Continuous fun q : P × M => ek K (k q.1) q.2 := by
  classical
  have c1 : ContinuousOn (fun q : P × M => fl K q.2) {q | q.2 ∈ K.C} :=
    (cont_fl K).comp continuous_snd.continuousOn fun q hq => hq
  have := K.glue (Z := P × M) (x := Prod.snd) continuous_snd
    (f1 := fun q => fc K (ap (k q.1) (fl K q.2))) (f2 := Prod.snd) (by
      rw [continuousOn_iff_continuous_restrict] at c1 ⊢
      exact (cont_fc K).comp (cont_ap (hk.comp (continuous_fst.comp continuous_subtype_val)) c1))
    continuous_snd.continuousOn (fun q hq h1 => by
      have := ek_one K (h0 q.1) h1
      rwa [ek_pos K _ hq] at this)
  refine this.congr fun q => ?_
  unfold ek
  split_ifs <;> rfl

lemma Hc_C (g : Hc K) {x : M} (h : x ∈ K.C) : ap g.1 x ∈ K.C := by
  by_contra hcon
  have h2 := ap_inj _ (g.2 _ (K.notC hcon))
  rw [h2] at hcon
  exact hcon h

def Hc_inv (g : Hc K) : Hc K := ⟨inv g.1, fun x h => by
  conv_lhs => rw [← g.2 x h]
  exact iv_ap _ _⟩

lemma cont_rk [LocallyCompactSpace M] : Continuous fun q : Hc K × (B × unitInterval) =>
    fl K (ap q.1.1 (fc K q.2)) := by
  have : Continuous fun q : Hc K × (B × unitInterval) => ap q.1.1 (fc K q.2) :=
    cont_ap (continuous_subtype_val.comp continuous_fst) ((cont_fc K).comp continuous_snd)
  exact (cont_fl K).comp_continuous this fun q => Hc_C K _ (fc_C K _)

theorem con_homeo [LocallyCompactSpace M] [LocallyCompactSpace B] : Nonempty (Con B ≃ₜ Hc K) := by
  let E : C(Con B, Au M) := mkA (fun k x => ek K k.1 x) (fun k x => ek K (inv k.1) x)
    (cont_ek K continuous_subtype_val fun k b => k.2 b)
    (cont_ek K (cont_inv continuous_subtype_val) fun k b => Con_iv k b)
    (fun k x => ek_inv K k.1 x) (fun k x => ek_inv K (inv k.1) x)
  have cHi : Continuous (Hc_inv K) := (cont_inv continuous_subtype_val).subtype_mk _
  have rr : ∀ g g' : Hc K, (∀ x, ap g'.1 (ap g.1 x) = x) → ∀ q,
      fl K (ap g'.1 (fc K (fl K (ap g.1 (fc K q))))) = q := by
    intro g g' h q
    rw [fc_fl K (Hc_C K g (fc_C K q)), h, fl_fc]
  let R : C(Hc K, Au (B × unitInterval)) := mkA (fun g q => fl K (ap g.1 (fc K q)))
    (fun g q => fl K (ap (Hc_inv K g).1 (fc K q))) (cont_rk K)
    ((cont_rk K).comp ((cHi.comp continuous_fst).prodMk continuous_snd))
    (fun g q => rr g (Hc_inv K g) (fun x => iv_ap _ _) q)
    (fun g q => rr (Hc_inv K g) g (fun x => ap_iv _ _) q)
  refine ⟨⟨⟨fun k => ⟨E k, fun x hx => ek_one K k.2 hx⟩, fun g => ⟨R g, fun b => ?_⟩, fun k => ?_, fun g => ?_⟩,
    E.continuous.subtype_mk _, R.continuous.subtype_mk _⟩⟩
  · change fl K (ap g.1 (fc K (b, 0))) = (b, 0)
    rw [g.2 _ (fc_zero K b), fl_fc]
  · refine Subtype.ext (au_ext fun q => ?_)
    change fl K (ek K k.1 (fc K q)) = ap k.1 q
    rw [ek_pos K _ (fc_C K q), fl_fc, fl_fc]
  · refine Subtype.ext (au_ext fun x => ?_)
    change ek K (R g) x = ap g.1 x
    by_cases h : x ∈ K.C
    · rw [ek_pos K _ h]
      change fc K (fl K (ap g.1 (fc K (fl K x)))) = _
      rw [fc_fl K h, fc_fl K (Hc_C K g h)]
    · rw [ek_neg K _ h, g.2 x (K.notC h)]

end HE
end

section
/-! Partial collars -/

namespace CO
open Set Filter Topology Function

variable {M : Type} [TopologicalSpace M]

/-- a collar of variable height `L` -/
structure PC (B : Set M) (L : B → ℝ) (K : B × ℝ → M) (H : M → M) : Prop where
  cL : Continuous L
  L0 : ∀ b, 0 ≤ L b
  cK : ContinuousOn K {q | 0 ≤ q.2 ∧ q.2 ≤ L q.1}
  inj : ∀ b t b' t', 0 ≤ t → t ≤ L b → 0 ≤ t' → t' ≤ L b' → K (b, t) = K (b', t') → b = b' ∧ t = t'
  K0 : ∀ b : B, K (b, 0) = b
  cH : Continuous H
  Hinj : Injective H
  ex : ∀ b t y, 0 ≤ t → t < L b → K (b, t) ≠ H y
  cov : ∀ x, (∃ y, H y = x) ∨ ∃ b t, 0 ≤ t ∧ t < L b ∧ K (b, t) = x
  top : ∀ b : B, H b = K (b, L b)

lemma PC.zero (B : Set M) : PC B (fun _ => 0) (fun q => q.1) id where
  cL := continuous_const
  L0 _ := le_rfl
  cK := (continuous_subtype_val.comp continuous_fst).continuousOn
  inj b t b' t' h1 h2 h3 h4 h := ⟨Subtype.ext h, by linarith⟩
  K0 _ := rfl
  cH := continuous_id
  Hinj := injective_id
  ex b t y h1 h2 := absurd h1 (not_le.2 h2)
  cov x := Or.inl ⟨x, rfl⟩
  top _ := rfl

open Classical in
lemma PC.add {B : Set M} {l L : B → ℝ} {k K : B × ℝ → M} {h H : M → M} (p : PC B l k h)
    (P : PC B L K H) : PC B (fun b => l b + L b)
      (fun q => if q.2 ≤ l q.1 then k q else h (K (q.1, q.2 - l q.1))) (h ∘ H) := by
  have le1 : ∀ {b t}, t ≤ l b → (if t ≤ l b then k (b, t) else h (K (b, t - l b))) = k (b, t) :=
    fun h => if_pos h
  have ge1 : ∀ {b t}, l b ≤ t → (if t ≤ l b then k (b, t) else h (K (b, t - l b))) =
      h (K (b, t - l b)) := by
    intro b t ht
    split_ifs with h'
    · have e : t = l b := le_antisymm h' ht
      rw [e, sub_self, P.K0, p.top]
    · rfl
  refine ⟨p.cL.add P.cL, fun b => add_nonneg (p.L0 b) (P.L0 b), ?_, ?_, ?_, p.cH.comp P.cH,
    p.Hinj.comp P.Hinj, ?_, ?_, ?_⟩
  · have cl : Continuous fun q : B × ℝ => l q.1 := p.cL.comp continuous_fst
    have cL : Continuous fun q : B × ℝ => L q.1 := P.cL.comp continuous_fst
    have c0 : IsClosed {q : B × ℝ | 0 ≤ q.2} := isClosed_le continuous_const continuous_snd
    have c1 : IsClosed ({q : B × ℝ | 0 ≤ q.2} ∩ {q | q.2 ≤ l q.1}) :=
      c0.inter (isClosed_le continuous_snd cl)
    have c2 : IsClosed ({q : B × ℝ | l q.1 ≤ q.2} ∩ {q | q.2 ≤ l q.1 + L q.1}) :=
      (isClosed_le cl continuous_snd).inter (isClosed_le continuous_snd (cl.add cL))
    have e1 : ContinuousOn (fun q : B × ℝ => if q.2 ≤ l q.1 then k q else h (K (q.1, q.2 - l q.1)))
        ({q : B × ℝ | 0 ≤ q.2} ∩ {q | q.2 ≤ l q.1}) := by
      refine (p.cK.mono fun q hq => hq).congr fun q hq => le1 (b := q.1) (t := q.2) hq.2
    have e2 : ContinuousOn (fun q : B × ℝ => if q.2 ≤ l q.1 then k q else h (K (q.1, q.2 - l q.1)))
        ({q : B × ℝ | l q.1 ≤ q.2} ∩ {q | q.2 ≤ l q.1 + L q.1}) := by
      have : ContinuousOn (fun q : B × ℝ => h (K (q.1, q.2 - l q.1)))
          ({q : B × ℝ | l q.1 ≤ q.2} ∩ {q | q.2 ≤ l q.1 + L q.1}) := by
        refine p.cH.comp_continuousOn (P.cK.comp
          (continuous_fst.prodMk (continuous_snd.sub cl)).continuousOn ?_)
        rintro q ⟨h1, h2⟩
        have h1' : l q.1 ≤ q.2 := h1
        have h2' : q.2 ≤ l q.1 + L q.1 := h2
        exact ⟨by simp only []; linarith, by simp only []; linarith⟩
      refine this.congr fun q hq => ge1 (b := q.1) (t := q.2) hq.1
    refine (e1.union_of_isClosed e2 c1 c2).mono ?_
    rintro q ⟨h1, h2⟩
    rcases le_total q.2 (l q.1) with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h2⟩
  · intro b t b' t' h1 h2 h3 h4 he
    simp only [] at he
    rcases lt_or_ge t (l b) with a | a <;> rcases lt_or_ge t' (l b') with a' | a'
    · rw [le1 a.le, le1 a'.le] at he
      exact p.inj _ _ _ _ h1 a.le h3 a'.le he
    · rw [le1 a.le, ge1 a'] at he
      exact absurd he (p.ex _ _ _ h1 a)
    · rw [ge1 a, le1 a'.le] at he
      exact absurd he.symm (p.ex _ _ _ h3 a')
    · rw [ge1 a, ge1 a'] at he
      have := P.inj _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (p.Hinj he)
      obtain ⟨rfl, h5⟩ := this
      exact ⟨rfl, by linarith⟩
  · intro b
    simp only []
    rw [le1 (p.L0 b), p.K0]
  · intro b t y h1 h2 he
    simp only [comp_apply] at he
    rcases lt_or_ge t (l b) with a | a
    · rw [le1 a.le] at he
      exact p.ex _ _ _ h1 a he
    · rw [ge1 a] at he
      exact P.ex _ _ _ (by linarith) (by linarith) (p.Hinj he)
  · intro x
    rcases p.cov x with ⟨y, rfl⟩ | ⟨b, t, h1, h2, h3⟩
    · rcases P.cov y with ⟨z, rfl⟩ | ⟨b, t, h1, h2, h3⟩
      · exact Or.inl ⟨z, rfl⟩
      · refine Or.inr ⟨b, l b + t, add_nonneg (p.L0 b) h1, by linarith, ?_⟩
        simp only []
        rw [ge1 (by linarith), add_sub_cancel_left, h3]
    · refine Or.inr ⟨b, t, h1, by linarith [P.L0 b], ?_⟩
      simp only []
      rw [le1 h2.le, h3]
  · intro b
    simp only [comp_apply]
    rw [ge1 (by linarith [P.L0 b]), add_sub_cancel_left, P.top]

section loc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- half space chart data -/
structure Ld (B : Set M) (src : Set M) (G : M → E) (S : E → M) (T : Set E) (z : E →L[ℝ] ℝ) (v p : E)
    (r : ℝ) : Prop where
  os : IsOpen src
  GT : ∀ x ∈ src, G x ∈ T
  Ss : ∀ y ∈ T, S y ∈ src
  SG : ∀ x ∈ src, S (G x) = x
  GS : ∀ y ∈ T, G (S y) = y
  cG : ContinuousOn G src
  cS : ContinuousOn S T
  T0 : ∀ y ∈ T, 0 ≤ z y
  hB : ∀ x ∈ src, x ∈ B ↔ z (G x) = 0
  zv : z v = 1
  nv : ‖v‖ = 1
  r0 : 0 < r
  hr : ∀ y, 0 ≤ z y → ‖y - p‖ ≤ 2 * r → y ∈ T

variable (z : E →L[ℝ] ℝ) (v p : E) (r : ℝ)

noncomputable def bt (y : E) : ℝ := max 0 (r - ‖y - z y • v - p‖)
noncomputable def fi (y : E) : ℝ := max 0 (bt z v p r y - z y) / 2
noncomputable def shf (y : E) : E := y + fi z v p r y • v

lemma cont_bt : Continuous (bt z v p r) := by
  unfold bt
  exact continuous_const.max (continuous_const.sub
    ((continuous_id.sub (z.continuous.smul continuous_const)).sub continuous_const).norm)
lemma cont_fi : Continuous (fi z v p r) := by
  unfold fi
  exact (continuous_const.max ((cont_bt z v p r).sub z.continuous)).div_const _
lemma cont_shf : Continuous (shf z v p r) :=
  continuous_id.add ((cont_fi z v p r).smul continuous_const)

variable {z v p r}

lemma bt_nonneg (y : E) : 0 ≤ bt z v p r y := le_max_left _ _
lemma bt_le (hr : 0 < r) (y : E) : bt z v p r y ≤ r :=
  max_le hr.le (by linarith [norm_nonneg (y - z y • v - p)])
lemma fi_nonneg (y : E) : 0 ≤ fi z v p r y := by
  have : 0 ≤ max 0 (bt z v p r y - z y) := le_max_left _ _
  unfold fi; linarith

lemma base_add (hzv : z v = 1) (y : E) (t : ℝ) : (y + t • v) - z (y + t • v) • v = y - z y • v := by
  rw [map_add, map_smul, hzv, smul_eq_mul, mul_one, add_smul]; abel

lemma bt_add (hzv : z v = 1) (y : E) (t : ℝ) : bt z v p r (y + t • v) = bt z v p r y := by
  unfold bt; rw [base_add hzv]

lemma z_add (hzv : z v = 1) (y : E) (t : ℝ) : z (y + t • v) = z y + t := by
  rw [map_add, map_smul, hzv, smul_eq_mul, mul_one]

/-- points under the bump lie in the ball -/
lemma under (hv : ‖v‖ = 1) (hr : 0 < r) {y : E} (h0 : 0 ≤ z y) (h1 : z y ≤ bt z v p r y)
    (h2 : 0 < bt z v p r y) : ‖y - p‖ ≤ 2 * r := by
  have h3 : ‖y - z y • v - p‖ < r := by
    unfold bt at h2
    rcases lt_max_iff.1 h2 with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have e : y - p = (y - z y • v - p) + z y • v := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg h0]
  linarith [bt_le (z := z) (v := v) (p := p) hr y]

lemma shf_inj (hzv : z v = 1) {y y' : E} (h : shf z v p r y = shf z v p r y') : y = y' := by
  have h1 : z y + fi z v p r y = z y' + fi z v p r y' := by
    rw [← z_add hzv, ← z_add hzv]; exact congrArg z h
  have h2 : bt z v p r y = bt z v p r y' := by
    rw [← bt_add hzv y (fi z v p r y), ← bt_add hzv y' (fi z v p r y')]
    exact congrArg _ h
  have h3 : z y = z y' := by
    unfold fi at h1
    rw [h2] at h1
    rcases max_cases 0 (bt z v p r y' - z y) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
    rcases max_cases 0 (bt z v p r y' - z y') with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
    rw [a, b] at h1 <;> linarith
  have h4 : fi z v p r y = fi z v p r y' := by unfold fi; rw [h2, h3]
  unfold shf at h
  rw [h4] at h
  exact add_right_cancel h

variable {B src : Set M} {G : M → E} {S : E → M} {T : Set E}

lemma Ld.shT (d : Ld B src G S T z v p r) {y : E} (hy : y ∈ T) : shf z v p r y ∈ T := by
  have h0 := d.T0 y hy
  rcases (fi_nonneg (z := z) (v := v) (p := p) (r := r) y).eq_or_lt with h | h
  · unfold shf; rw [← h, zero_smul, add_zero]; exact hy
  · have h1 : 0 < bt z v p r y - z y := by
      unfold fi at h
      rcases max_cases 0 (bt z v p r y - z y) with ⟨a, a'⟩ | ⟨a, a'⟩
      · rw [a] at h; norm_num at h
      · exact a'
    have h2 : fi z v p r y = (bt z v p r y - z y) / 2 := by unfold fi; rw [max_eq_right h1.le]
    have h3 : z (shf z v p r y) = z y + fi z v p r y := z_add d.zv _ _
    have h4 : bt z v p r (shf z v p r y) = bt z v p r y := bt_add d.zv _ _
    refine d.hr _ (by rw [h3]; linarith) (under (z := z) d.nv d.r0 ?_ ?_ ?_)
    · rw [h3]; linarith
    · rw [h3, h4, h2]; linarith
    · rw [h4]; linarith

lemma Ld.closed (d : Ld B src G S T z v p r) [T2Space M] :
    IsClosed (S '' {y | 0 ≤ z y ∧ ‖y - p‖ ≤ 2 * r}) := by
  have c : IsCompact {y | 0 ≤ z y ∧ ‖y - p‖ ≤ 2 * r} := by
    have : {y | 0 ≤ z y ∧ ‖y - p‖ ≤ 2 * r} = Metric.closedBall p (2 * r) ∩ {y | 0 ≤ z y} := by
      ext y; simp [dist_eq_norm, and_comm]
    rw [this]
    exact (isCompact_closedBall p _).inter_right (isClosed_le continuous_const z.continuous)
  exact (c.image_of_continuousOn (d.cS.mono fun y hy => d.hr y hy.1 hy.2)).isClosed

theorem Ld.pc (d : Ld B src G S T z v p r) [T2Space M] :
    ∃ l k h, PC B l k h ∧ ∀ b : B, (b : M) ∈ src → G b = p → 0 < l b := by
  classical
  let h : M → M := fun x => if x ∈ src then S (shf z v p r (G x)) else x
  let l : B → ℝ := fun b => if (b : M) ∈ src then bt z v p r (G b) / 2 else 0
  let k : B × ℝ → M := fun q => if (q.1 : M) ∈ src then S (G q.1 + q.2 • v) else q.1
  have hs : ∀ {x}, x ∈ src → h x = S (shf z v p r (G x)) := fun hx => if_pos hx
  have hn : ∀ {x}, x ∉ src → h x = x := fun hx => if_neg hx
  have ls : ∀ {b : B}, (b : M) ∈ src → l b = bt z v p r (G b) / 2 := fun hx => if_pos hx
  have ln : ∀ {b : B}, (b : M) ∉ src → l b = 0 := fun hx => if_neg hx
  have ks : ∀ {b : B} {t}, (b : M) ∈ src → k (b, t) = S (G b + t • v) := fun hx => if_pos hx
  have kn : ∀ {b : B} {t}, (b : M) ∉ src → k (b, t) = b := fun hx => if_neg hx
  have hss : ∀ {x}, x ∈ src → h x ∈ src := fun hx => by
    rw [hs hx]; exact d.Ss _ (d.shT (d.GT _ hx))
  have zB : ∀ b : B, (b : M) ∈ src → z (G b) = 0 := fun b hb => (d.hB b hb).1 b.2
  have l0 : ∀ b, 0 ≤ l b := by
    intro b
    by_cases hb : (b : M) ∈ src
    · rw [ls hb]; linarith [bt_nonneg (z := z) (v := v) (p := p) (r := r) (G b)]
    · rw [ln hb]
  have kT : ∀ {b : B} {t}, (b : M) ∈ src → 0 ≤ t → t ≤ l b → G b + t • v ∈ T := by
    intro b t hb h0 h1
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2, zero_smul, add_zero]; exact d.GT _ hb
    · rw [ls hb] at h1
      have e1 : z (G b + t • v) = t := by rw [z_add d.zv, zB b hb, zero_add]
      refine d.hr _ (by rw [e1]; exact h0) (under (z := z) d.nv d.r0 (by rw [e1]; exact h0) ?_ ?_)
      · rw [e1, bt_add d.zv]; linarith
      · rw [bt_add d.zv]; linarith
  have kss : ∀ {b : B} {t}, (b : M) ∈ src → 0 ≤ t → t ≤ l b → k (b, t) ∈ src := by
    intro b t hb h0 h1
    rw [ks hb]; exact d.Ss _ (kT hb h0 h1)
  have hC := d.closed
  have notin : ∀ {x}, x ∉ src → x ∉ S '' {y | 0 ≤ z y ∧ ‖y - p‖ ≤ 2 * r} := by
    rintro x hx ⟨y, hy, rfl⟩
    exact hx (d.Ss _ (d.hr y hy.1 hy.2))
  have hC1 : ∀ x ∉ S '' {y | 0 ≤ z y ∧ ‖y - p‖ ≤ 2 * r}, h x = x := by
    intro x hx
    by_cases hxs : x ∈ src
    · rw [hs hxs]
      have e : fi z v p r (G x) = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (fi_nonneg (z := z) (v := v) (p := p) (r := r) (G x)) (Ne.symm hne)
        have h0 := d.T0 _ (d.GT x hxs)
        have h1 : 0 < bt z v p r (G x) - z (G x) := by
          by_contra hcon
          unfold fi at hpos
          rw [max_eq_left (not_lt.1 hcon)] at hpos
          norm_num at hpos
        exact hx ⟨G x, ⟨h0, under (z := z) d.nv d.r0 h0 (by linarith) (by linarith)⟩, d.SG x hxs⟩
      unfold shf
      rw [e, zero_smul, add_zero, d.SG x hxs]
    · exact hn hxs
  have lC : ∀ b : B, (b : M) ∉ S '' {y | 0 ≤ z y ∧ ‖y - p‖ ≤ 2 * r} → l b = 0 := by
    intro b hx
    by_cases hxs : (b : M) ∈ src
    · rw [ls hxs]
      by_contra hne
      have h1 := bt_nonneg (z := z) (v := v) (p := p) (r := r) (G b)
      have h2 : 0 < bt z v p r (G b) := lt_of_le_of_ne h1 fun h => hne (by rw [← h]; norm_num)
      have h0 := zB b hxs
      exact hx ⟨G b, ⟨h0.ge, under (z := z) d.nv d.r0 h0.ge (by linarith) h2⟩, d.SG _ hxs⟩
    · exact ln hxs
  have ch : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ src
    · have c1 : ContinuousOn (fun x => S (shf z v p r (G x))) src :=
        d.cS.comp ((cont_shf z v p r).comp_continuousOn d.cG) fun x hx => d.shT (d.GT x hx)
      refine (c1.continuousAt (d.os.mem_nhds hx)).congr ?_
      filter_upwards [d.os.mem_nhds hx] with y hy using (hs hy).symm
    · refine continuousAt_id.congr ?_
      filter_upwards [hC.isOpen_compl.mem_nhds (notin hx)] with y hy using (hC1 y hy).symm
  have cl : Continuous l := by
    rw [continuous_iff_continuousAt]
    intro b
    by_cases hx : (b : M) ∈ src
    · have c0 : ContinuousAt (fun b : B => G b) b :=
        ContinuousAt.comp (g := G) (f := Subtype.val) (d.cG.continuousAt (d.os.mem_nhds hx))
          continuous_subtype_val.continuousAt
      have c1 : ContinuousAt (fun b : B => bt z v p r (G b) / 2) b :=
        (ContinuousAt.comp (g := bt z v p r) (cont_bt z v p r).continuousAt c0).div_const _
      refine c1.congr ?_
      filter_upwards [(d.os.preimage continuous_subtype_val).mem_nhds hx] with y hy using (ls hy).symm
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [(hC.isOpen_compl.preimage continuous_subtype_val).mem_nhds (notin hx)] with y hy
        using (lC y hy).symm
  refine ⟨l, k, h, ⟨cl, l0, ?_, ?_, ?_, ch, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨b, t⟩ ⟨h0, h1⟩
    by_cases hb : (b : M) ∈ src
    · have cf : ContinuousOn (fun q : B × ℝ => k q) ({q | 0 ≤ q.2 ∧ q.2 ≤ l q.1} ∩ {q | (q.1 : M) ∈ src}) := by
        have c1 : ContinuousOn (fun q : B × ℝ => G q.1 + q.2 • v)
            ({q | 0 ≤ q.2 ∧ q.2 ≤ l q.1} ∩ {q | (q.1 : M) ∈ src}) := by
          refine ContinuousOn.add ?_ (continuous_snd.smul continuous_const).continuousOn
          exact d.cG.comp (continuous_subtype_val.comp continuous_fst).continuousOn fun q hq => hq.2
        refine (d.cS.comp c1 fun q hq => kT hq.2 hq.1.1 hq.1.2).congr fun q hq => ?_
        exact ks (b := q.1) (t := q.2) hq.2
      have h2 := cf (b, t) ⟨⟨h0, h1⟩, hb⟩
      refine (continuousWithinAt_inter ?_).1 h2
      exact (d.os.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds hb
    · have c1 : ContinuousWithinAt (fun q : B × ℝ => (q.1 : M)) {q | 0 ≤ q.2 ∧ q.2 ≤ l q.1} (b, t) :=
        (continuous_subtype_val.comp continuous_fst).continuousWithinAt
      refine c1.congr_of_eventuallyEq ?_ (kn hb)
      have ho : IsOpen {q : B × ℝ | (q.1 : M) ∈ (S '' {y | 0 ≤ z y ∧ ‖y - p‖ ≤ 2 * r})ᶜ} :=
        hC.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (notin hb)), self_mem_nhdsWithin]
        with q hq hq2
      by_cases hqs : (q.1 : M) ∈ src
      · have e : q.2 = 0 := le_antisymm (hq2.2.trans (lC _ hq).le) hq2.1
        change k (q.1, q.2) = q.1
        rw [ks hqs, e, zero_smul, add_zero, d.SG _ hqs]
      · exact kn (b := q.1) (t := q.2) hqs
  · intro b t b' t' h1 h2 h3 h4 he
    by_cases hb : (b : M) ∈ src <;> by_cases hb' : (b' : M) ∈ src
    · rw [ks hb, ks hb'] at he
      have e := congrArg G he
      rw [d.GS _ (kT hb h1 h2), d.GS _ (kT hb' h3 h4)] at e
      have e1 := congrArg z e
      rw [z_add d.zv, z_add d.zv, zB b hb, zB b' hb', zero_add, zero_add] at e1
      rw [e1] at e
      have e2 := add_right_cancel e
      refine ⟨Subtype.ext ?_, e1⟩
      rw [← d.SG _ hb, e2, d.SG _ hb']
    · have := kss hb h1 h2
      rw [he, kn hb'] at this
      exact absurd this hb'
    · have := kss hb' h3 h4
      rw [← he, kn hb] at this
      exact absurd this hb
    · rw [kn hb, kn hb'] at he
      rw [ln hb] at h2; rw [ln hb'] at h4
      exact ⟨Subtype.ext he, by linarith⟩
  · intro b
    by_cases hb : (b : M) ∈ src
    · rw [ks hb, zero_smul, add_zero, d.SG _ hb]
    · exact kn hb
  · intro x x' he
    by_cases hb : x ∈ src <;> by_cases hb' : x' ∈ src
    · rw [hs hb, hs hb'] at he
      have e := congrArg G he
      rw [d.GS _ (d.shT (d.GT _ hb)), d.GS _ (d.shT (d.GT _ hb'))] at e
      rw [← d.SG _ hb, shf_inj d.zv e, d.SG _ hb']
    · have := hss hb
      rw [he, hn hb'] at this
      exact absurd this hb'
    · have := hss hb'
      rw [← he, hn hb] at this
      exact absurd this hb
    · rwa [hn hb, hn hb'] at he
  · intro b t x h0 h1 he
    by_cases hb : (b : M) ∈ src
    · have hx : x ∈ src := by
        by_contra hx
        have := kss hb h0 h1.le
        rw [he, hn hx] at this
        exact hx this
      rw [ks hb, hs hx] at he
      have e := congrArg G he
      rw [d.GS _ (kT hb h0 h1.le), d.GS _ (d.shT (d.GT _ hx))] at e
      have e1 : t = z (G x) + fi z v p r (G x) := by
        have := congrArg z e
        unfold shf at this
        rwa [z_add d.zv, z_add d.zv, zB b hb, zero_add] at this
      have e2 : bt z v p r (G b) = bt z v p r (G x) := by
        have := congrArg (bt z v p r) e
        unfold shf at this
        rwa [bt_add d.zv, bt_add d.zv] at this
      rw [ls hb, e2, e1] at h1
      have h5 := d.T0 _ (d.GT _ hx)
      have h6 : bt z v p r (G x) - z (G x) ≤ max 0 (bt z v p r (G x) - z (G x)) := le_max_right _ _
      unfold fi at h1
      linarith
    · rw [ln hb] at h1; linarith
  · intro x
    by_cases hx : x ∈ src
    · have hT := d.GT _ hx
      have h0 := d.T0 _ hT
      set y := G x with hy
      set β := bt z v p r y with hβ
      have hβ0 : 0 ≤ β := bt_nonneg _
      rcases lt_or_ge (z y) (β / 2) with h1 | h1
      · right
        have e0 : z (y + (- z y) • v) = 0 := by rw [z_add d.zv]; ring
        have e1 : bt z v p r (y + (- z y) • v) = β := bt_add d.zv _ _
        have hT2 : y + (- z y) • v ∈ T := by
          refine d.hr _ e0.ge (under (z := z) d.nv d.r0 e0.ge ?_ ?_)
          · rw [e0, e1]; exact hβ0
          · rw [e1]; linarith
        have hbs := d.Ss _ hT2
        have hbB : S (y + (- z y) • v) ∈ B := by rw [d.hB _ hbs, d.GS _ hT2, e0]
        refine ⟨⟨_, hbB⟩, z y, h0, ?_, ?_⟩
        · rw [ls hbs]; simp only []; rw [d.GS _ hT2, e1]; exact h1
        · rw [ks hbs]; simp only []
          rw [d.GS _ hT2, neg_smul, neg_add_cancel_right, hy, d.SG _ hx]
      · left
        rcases le_or_gt β (z y) with h2 | h2
        · refine ⟨x, ?_⟩
          rw [hs hx]
          have : fi z v p r (G x) = 0 := by
            unfold fi; rw [max_eq_left (by linarith)]; norm_num
          unfold shf
          rw [this, zero_smul, add_zero, d.SG _ hx]
        · have e0 : z (y + (- (β - z y)) • v) = 2 * z y - β := by rw [z_add d.zv]; ring
          have e1 : bt z v p r (y + (- (β - z y)) • v) = β := bt_add d.zv _ _
          have hT2 : y + (- (β - z y)) • v ∈ T := by
            have h3 : 0 ≤ z (y + (- (β - z y)) • v) := by rw [e0]; linarith
            refine d.hr _ h3 (under (z := z) d.nv d.r0 h3 ?_ ?_)
            · rw [e0, e1]; linarith
            · rw [e1]; linarith
          refine ⟨S (y + (- (β - z y)) • v), ?_⟩
          rw [hs (d.Ss _ hT2), d.GS _ hT2]
          have e2 : fi z v p r (y + (- (β - z y)) • v) = β - z y := by
            unfold fi; rw [e0, e1, max_eq_right (by linarith)]; ring
          unfold shf
          rw [e2, neg_smul, neg_add_cancel_right, hy, d.SG _ hx]
    · exact Or.inl ⟨x, hn hx⟩
  · intro b
    by_cases hb : (b : M) ∈ src
    · rw [hs hb, ks hb, ls hb]
      unfold shf fi
      rw [zB b hb, sub_zero, max_eq_right (bt_nonneg _)]
    · rw [hn hb, kn hb]
  · intro b hb hp
    rw [ls hb]
    have h0 := zB b hb
    have : bt z v p r (G b) = r := by
      unfold bt
      rw [h0, hp, zero_smul, sub_zero, sub_self, norm_zero, sub_zero, max_eq_right d.r0.le]
    rw [this]; linarith [d.r0]
end loc

end CO
end

section
/-! The global collar -/

namespace CO
open Set Filter Topology Function

theorem collar {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B U : Set M}
    (hU : IsOpen U) (hBU : B = Uᶜ) (hne : B.Nonempty)
    (hl : ∀ b : B, ∃ l k h, PC B l k h ∧ 0 < l b) : Nonempty (HE.Col M B U) := by
  classical
  have hBc : IsClosed B := by rw [hBU]; exact hU.isClosed_compl
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hBc.isCompact
  have key : ∃ L K H, PC B L K H ∧ ∀ b ∈ (univ : Set B), 0 < L b := by
    refine isCompact_univ.induction_on (p := fun A : Set B => ∃ L K H, PC B L K H ∧ ∀ b ∈ A, 0 < L b)
      ?_ ?_ ?_ ?_
    · exact ⟨_, _, _, PC.zero B, fun b hb => absurd hb (notMem_empty b)⟩
    · rintro s t hst ⟨L, K, H, h1, h2⟩
      exact ⟨L, K, H, h1, fun b hb => h2 b (hst hb)⟩
    · rintro s t ⟨L, K, H, h1, h2⟩ ⟨L', K', H', h1', h2'⟩
      refine ⟨_, _, _, h1.add h1', fun b hb => ?_⟩
      rcases hb with hb | hb
      · exact add_pos_of_pos_of_nonneg (h2 b hb) (h1'.L0 b)
      · exact add_pos_of_nonneg_of_pos (h1.L0 b) (h2' b hb)
    · intro b _
      obtain ⟨l, k, h, h1, h2⟩ := hl b
      exact ⟨{b | 0 < l b}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const h1.cL).mem_nhds h2),
        l, k, h, h1, fun b hb => hb⟩
  obtain ⟨L, K, H, P, hL⟩ := key
  have hL' : ∀ b, 0 < L b := fun b => hL b (mem_univ b)
  let c : B × ℝ → M := fun q => K (q.1, max 0 (min 1 q.2) * L q.1)
  have cl0 : ∀ t : ℝ, 0 ≤ max 0 (min 1 t) := fun t => le_max_left _ _
  have cl1 : ∀ t : ℝ, max 0 (min 1 t) ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have clid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → max 0 (min 1 t) = t := fun t h0 h1 => by
    rw [min_eq_right h1, max_eq_right h0]
  have hc : Continuous c := by
    refine P.cK.comp_continuous (f := fun q : B × ℝ => (q.1, max 0 (min 1 q.2) * L q.1)) ?_ ?_
    · exact continuous_fst.prodMk ((continuous_const.max (continuous_const.min continuous_snd)).mul
        (P.cL.comp continuous_fst))
    · intro q
      exact ⟨mul_nonneg (cl0 _) (P.L0 _), mul_le_of_le_one_left (P.L0 _) (cl1 _)⟩
  have cc : ∀ b t, 0 ≤ t → t ≤ 1 → c (b, t) = K (b, t * L b) := fun b t h0 h1 => by
    change K (b, max 0 (min 1 t) * L b) = _
    rw [clid t h0 h1]
  let j : B × unitInterval → M := fun q => c (q.1, q.2)
  have cj : Continuous j := hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have ij : Injective j := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    change c (b, t) = c (b', t') at h
    rw [cc _ _ t.2.1 t.2.2, cc _ _ t'.2.1 t'.2.2] at h
    obtain ⟨h1, h2⟩ := P.inj _ _ _ _ (mul_nonneg t.2.1 (P.L0 _))
      (mul_le_of_le_one_left (P.L0 _) t.2.2) (mul_nonneg t'.2.1 (P.L0 _))
      (mul_le_of_le_one_left (P.L0 _) t'.2.2) h
    subst h1
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (hL' b).ne' h2))
  have ej : IsClosedEmbedding j := cj.isClosedEmbedding ij
  let e := ej.isEmbedding.toHomeomorph
  let b0 : B := ⟨hne.some, hne.some_mem⟩
  let w : M → B × unitInterval := fun x => if h : x ∈ range j then e.symm ⟨x, h⟩ else (b0, 1)
  have wj : ∀ q, w (j q) = q := by
    intro q
    have h : j q ∈ range j := ⟨q, rfl⟩
    change (if h : j q ∈ range j then e.symm ⟨j q, h⟩ else (b0, 1)) = q
    rw [dif_pos h]
    exact e.symm_apply_apply q
  have cw : ContinuousOn w (range j) := by
    rw [continuousOn_iff_continuous_restrict]
    refine e.symm.continuous.congr fun x => ?_
    simp only [restrict_apply]
    change _ = (if h : (x : M) ∈ range j then e.symm ⟨x, h⟩ else (b0, 1))
    rw [dif_pos x.2]
  have hH : IsClosed (range H) := (isCompact_range P.cH).isClosed
  have w1 : ∀ x ∈ range H, ((w x).2 : ℝ) = 1 := by
    rintro x ⟨y, rfl⟩
    by_cases h : H y ∈ range j
    · obtain ⟨⟨b, t⟩, ht⟩ := h
      rw [← ht, wj]
      change (t : ℝ) = 1
      by_contra hne
      have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 hne
      change c (b, t) = H y at ht
      rw [cc _ _ t.2.1 t.2.2] at ht
      exact P.ex b _ y (mul_nonneg t.2.1 (P.L0 _)) (by have := hL' b; nlinarith) ht
    · change (((if h : H y ∈ range j then e.symm ⟨H y, h⟩ else (b0, 1)).2 : unitInterval) : ℝ) = 1
      rw [dif_neg h]; rfl
  have hcov : ∀ x, x ∈ range j ∨ x ∈ range H := by
    intro x
    rcases P.cov x with ⟨y, hy⟩ | ⟨b, t, h1, h2, h3⟩
    · exact Or.inr ⟨y, hy⟩
    · refine Or.inl ⟨(b, ⟨t / L b, div_nonneg h1 (P.L0 _), (div_le_one (hL' b)).2 h2.le⟩), ?_⟩
      change c (b, t / L b) = x
      rw [cc _ _ (div_nonneg h1 (P.L0 _)) ((div_le_one (hL' b)).2 h2.le),
        div_mul_cancel₀ _ (hL' b).ne', h3]
  have ctau : Continuous fun x => ((w x).2 : ℝ) := by
    have e1 : ContinuousOn (fun x => ((w x).2 : ℝ)) (range j) :=
      (continuous_subtype_val.comp continuous_snd).comp_continuousOn cw
    have e2 : ContinuousOn (fun x => ((w x).2 : ℝ)) (range H) :=
      (continuousOn_const (c := (1:ℝ))).congr fun x hx => w1 x hx
    have := e1.union_of_isClosed e2 ej.isClosed_range hH
    rw [← continuousOn_univ]
    exact this.mono fun x _ => hcov x
  have cinv : ∀ x ∈ range j, c ((w x).1, (w x).2) = x := by
    rintro _ ⟨q, rfl⟩
    rw [wj]
  have wc : ∀ b t, ∀ (h0 : 0 ≤ t) (h1 : t ≤ 1), w (c (b, t)) = (b, ⟨t, h0, h1⟩) :=
    fun b t h0 h1 => wj (b, ⟨t, h0, h1⟩)
  exact ⟨{
    c := c
    bb := fun x => (w x).1
    tau := fun x => (w x).2
    C := range j
    hc := hc
    hbb := continuous_fst.comp_continuousOn cw
    htau := ctau
    hC := ej.isClosed_range
    t0 := fun x => (w x).2.2.1
    t1 := fun x => (w x).2.2.2
    cC := fun b t h0 h1 => ⟨(b, ⟨t, h0, h1⟩), rfl⟩
    cinv := cinv
    tauc := fun b t h0 h1 => by rw [wc b t h0 h1]
    bbc := fun b t h0 h1 => by rw [wc b t h0 h1]
    hV := fun x hx => (hcov x).resolve_right fun h => by rw [w1 x h] at hx; exact lt_irrefl _ hx
    hU := fun x => by
      constructor
      · intro hx
        refine lt_of_le_of_ne (w x).2.2.1 fun h => ?_
        have hj : x ∈ range j := (hcov x).resolve_right fun h' => by
          rw [w1 x h'] at h; norm_num at h
        have h2 := cinv x hj
        rw [← h, cc _ _ le_rfl zero_le_one, zero_mul, P.K0] at h2
        have h3 := (w x).1.2
        rw [h2, hBU] at h3
        exact h3 hx
      · intro hx
        by_contra hxU
        have hxB : x ∈ B := by rw [hBU]; exact hxU
        have h2 : c (⟨x, hxB⟩, 0) = x := by rw [cc _ _ le_rfl zero_le_one, zero_mul, P.K0]
        have h3 := wc ⟨x, hxB⟩ 0 le_rfl zero_le_one
        rw [h2] at h3
        rw [h3] at hx
        exact lt_irrefl _ hx }⟩

end CO
end

section
/-! Topology of manifolds with boundary -/

namespace MB
open Set Filter Topology Function
open scoped Manifold

variable {n : ℕ} [NeZero n]

abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma I_nonneg (x : EuclideanHalfSpace n) : 0 ≤ ((𝓡∂ n) x) 0 := x.2

lemma I_right {y : Eu n} (h : 0 ≤ y 0) : (𝓡∂ n) ((𝓡∂ n).symm y) = y := by
  apply (𝓡∂ n).right_inv
  rw [range_modelWithCornersEuclideanHalfSpace]; exact h

variable {M : Type} [TopologicalSpace M]

/-- charts into the open half space -/
lemma ochart (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M} (hx : x ∈ e.source)
    (h : 0 < ((𝓡∂ n) (e x)) 0) : ∃ psi : OpenPartialHomeomorph M (Eu n), x ∈ psi.source := by
  have c0 : Continuous fun y : Eu n => y 0 := by fun_prop
  let J : OpenPartialHomeomorph (EuclideanHalfSpace n) (Eu n) :=
    { toFun := (𝓡∂ n)
      invFun := (𝓡∂ n).symm
      source := {x | 0 < ((𝓡∂ n) x) 0}
      target := {y | 0 < y 0}
      map_source' := fun x hx => hx
      map_target' := fun y hy => by
        change 0 < ((𝓡∂ n) ((𝓡∂ n).symm y)) 0
        rw [I_right (le_of_lt hy)]; exact hy
      left_inv' := fun x _ => (𝓡∂ n).left_inv x
      right_inv' := fun y hy => I_right (le_of_lt hy)
      open_source := isOpen_lt continuous_const (c0.comp (𝓡∂ n).continuous)
      open_target := isOpen_lt continuous_const c0
      continuousOn_toFun := (𝓡∂ n).continuous.continuousOn
      continuousOn_invFun := (𝓡∂ n).continuous_symm.continuousOn }
  refine ⟨e.trans J, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨hx, h⟩

/-- invariance of the boundary -/
lemma inva (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (psi : OpenPartialHomeomorph M (Eu n))
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ psi.source) : 0 < ((𝓡∂ n) (e x)) 0 := by
  have ho : IsOpen (psi '' (psi.source ∩ e.source)) :=
    psi.isOpen_image_of_subset_source (psi.open_source.inter e.open_source) inter_subset_left
  have hsub : psi '' (psi.source ∩ e.source) ⊆ psi.target := by
    rintro _ ⟨y, hy, rfl⟩; exact psi.map_source hy.1
  have hmem : ∀ y ∈ psi '' (psi.source ∩ e.source), psi.symm y ∈ e.source := by
    rintro _ ⟨y, hy, rfl⟩; rw [psi.left_inv hy.1]; exact hy.2
  have := IoD.iod (psi '' (psi.source ∩ e.source)) (fun y => (𝓡∂ n) (e (psi.symm y))) ho
    ((𝓡∂ n).continuous.comp_continuousOn (e.continuousOn.comp (psi.continuousOn_symm.mono hsub) hmem))
    (by
      intro y hy y' hy' h
      have h1 : e (psi.symm y) = e (psi.symm y') := by
        have := congrArg (𝓡∂ n).symm h
        simpa only [ModelWithCorners.left_inv] using this
      have h2 := e.injOn (hmem y hy) (hmem y' hy') h1
      exact psi.symm.injOn (hsub hy) (hsub hy') h2)
  have hin : (fun y => (𝓡∂ n) (e (psi.symm y))) '' (psi '' (psi.source ∩ e.source)) ⊆
      interior {y : Eu n | 0 ≤ y 0} := by
    refine interior_maximal ?_ this
    rintro _ ⟨y, _, rfl⟩
    exact I_nonneg _
  rw [interior_halfSpace] at hin
  have h := hin ⟨psi x, ⟨x, ⟨hx', hx⟩, rfl⟩, rfl⟩
  simp only [psi.left_inv hx'] at h
  exact h

variable [ChartedSpace (EuclideanHalfSpace n) M]

lemma mem_int (x : M) : x ∈ (𝓡∂ n).interior M ↔ 0 < ((𝓡∂ n) (chartAt (EuclideanHalfSpace n) x x)) 0 := by
  change ((𝓡∂ n) (chartAt (EuclideanHalfSpace n) x x)) ∈ interior (range (𝓡∂ n)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

lemma int_iff (x : M) : x ∈ (𝓡∂ n).interior M ↔ ∃ psi : OpenPartialHomeomorph M (Eu n), x ∈ psi.source := by
  rw [mem_int]
  exact ⟨fun h => ochart _ (mem_chart_source _ x) h, fun ⟨psi, h⟩ => inva _ psi (mem_chart_source _ x) h⟩

lemma int_chart (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M} (hx : x ∈ e.source) :
    x ∈ (𝓡∂ n).interior M ↔ 0 < ((𝓡∂ n) (e x)) 0 := by
  rw [int_iff (n := n)]
  exact ⟨fun ⟨psi, h⟩ => inva e psi hx h, fun h => ochart e hx h⟩

lemma int_open : IsOpen ((𝓡∂ n).interior M) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨psi, h⟩ := (int_iff x).1 hx
  exact mem_of_superset (psi.open_source.mem_nhds h) fun y hy => (int_iff y).2 ⟨psi, hy⟩

lemma int_inv (g : HE.Au M) (x : M) (hx : x ∈ (𝓡∂ n).interior M) : HE.ap g x ∈ (𝓡∂ n).interior M := by
  obtain ⟨psi, h⟩ := (int_iff x).1 hx
  let gh : M ≃ₜ M := ⟨⟨HE.iv g, HE.ap g, HE.ap_iv g, HE.iv_ap g⟩, HE.cont_iv1 g, HE.cont_ap1 g⟩
  refine (int_iff _).2 ⟨gh.toOpenPartialHomeomorph.trans psi, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨mem_univ _, ?_⟩
  change HE.iv g (HE.ap g x) ∈ psi.source
  rw [HE.iv_ap]; exact h

lemma int_loc (y : (𝓡∂ n).interior M) :
    ∃ psi : OpenPartialHomeomorph ((𝓡∂ n).interior M) (Fin n → ℝ), y ∈ psi.source := by
  obtain ⟨psi, h⟩ := (int_iff y.1).1 y.2
  haveI : Nonempty ((𝓡∂ n).interior M) := ⟨y⟩
  let i := (int_open (n := n) (M := M)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  refine ⟨(i.trans psi).trans (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  exact ⟨⟨mem_univ _, h⟩, mem_univ _⟩

lemma bd_compl : (𝓡∂ n).boundary M = ((𝓡∂ n).interior M)ᶜ := by
  rw [← ModelWithCorners.compl_interior]

lemma bd_pc [T2Space M] (b : (𝓡∂ n).boundary M) :
    ∃ l k h, CO.PC ((𝓡∂ n).boundary M) l k h ∧ 0 < l b := by
  set e := chartAt (EuclideanHalfSpace n) (b : M) with he
  have hb : (b : M) ∈ e.source := mem_chart_source _ _
  let z : Eu n →L[ℝ] ℝ := EuclideanSpace.proj 0
  have ho : IsOpen ((𝓡∂ n).symm ⁻¹' e.target) := e.open_target.preimage (𝓡∂ n).continuous_symm
  have hp : (𝓡∂ n) (e b) ∈ (𝓡∂ n).symm ⁻¹' e.target := by
    rw [mem_preimage, ModelWithCorners.left_inv]; exact e.map_source hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho _ hp
  have d : CO.Ld ((𝓡∂ n).boundary M) e.source (fun x => (𝓡∂ n) (e x)) (fun y => e.symm ((𝓡∂ n).symm y))
      {y : Eu n | 0 ≤ y 0 ∧ (𝓡∂ n).symm y ∈ e.target} z (EuclideanSpace.single 0 1) ((𝓡∂ n) (e b)) (r/3) := by
    refine ⟨e.open_source, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_⟩
    · intro x hx
      exact ⟨I_nonneg _, by rw [ModelWithCorners.left_inv]; exact e.map_source hx⟩
    · intro y hy; exact e.map_target hy.2
    · intro x hx
      simp only [ModelWithCorners.left_inv]
      exact e.left_inv hx
    · intro y hy
      change (𝓡∂ n) (e (e.symm ((𝓡∂ n).symm y))) = y
      rw [e.right_inv hy.2, I_right hy.1]
    · exact (𝓡∂ n).continuous.comp_continuousOn e.continuousOn
    · exact e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => hy.2
    · intro y hy; exact hy.1
    · intro x hx
      rw [bd_compl, mem_compl_iff, int_chart e hx]
      change _ ↔ ((𝓡∂ n) (e x)) 0 = 0
      rw [not_lt]
      exact ⟨fun h => le_antisymm h (I_nonneg _), fun h => h.le⟩
    · simp [z]
    · simp
    · intro y h0 h1
      refine ⟨h0, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
  obtain ⟨l, k, h, h1, h2⟩ := d.pc
  exact ⟨l, k, h, h1, h2 b hb rfl⟩

theorem final [T2Space M] [CompactSpace M] (hne : ((𝓡∂ n).boundary M).Nonempty) :
    Nonempty (ContinuousMap.HomotopyEquiv (HE.Con ((𝓡∂ n).boundary M)) (HE.RF ((𝓡∂ n).interior M))) := by
  haveI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : Eu n // 0 ≤ x 0})
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  haveI : CompactSpace ((𝓡∂ n).boundary M) := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    rw [bd_compl]; exact int_open.isClosed_compl
  obtain ⟨K⟩ := CO.collar int_open bd_compl hne bd_pc
  obtain ⟨E⟩ := HE.con_homeo K
  obtain ⟨F⟩ := HE.heq K int_loc int_inv
  exact ⟨E.toHomotopyEquiv.trans F⟩

end MB
end

theorem OMA.solution : type_of% @OMA.S_mo_256728.main := by
  intro n _ _ M _ _ _ _ B U hB
  obtain ⟨e⟩ := MB.final (n := n) (M := M) hB.nonempty
  exact RealSing.realized_equiv e
