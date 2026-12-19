import OMAStatements.S_mo_208336

open Bundle OMA.S_mo_208336
open scoped Manifold

namespace OMA.P_mo_208336

lemma indexRecovery_proof : IndexRecovery.{u, v, w} := by
  intro E _ _ _ H _ I M _ _ _ g g' c c' hpres f X hgrad p hfp hX
  have hXp : X p = 0 := by
    by_contra hne
    have hpos : 0 < g'.inner p (X p) (X p) := g'.pos p (X p) hne
    have hzero : g'.inner p (X p) (X p) = 0 := by
      rw [hgrad p (X p), hfp]
      rfl
    linarith
  have hcc' : c X p = c' X p := by
    have hdiff := IsCovariantDerivativeOn.difference_apply
      c.isCovariantDerivativeOnUniv c'.isCovariantDerivativeOnUniv (x := p) trivial hX
    rw [hXp, map_zero] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  use c X p
  constructor
  · have hsec : ∀ (Y : (q : M) → TangentSpace I q) (z : TangentSpace I p),
        MDiffAt (T% Y) p → g'.inner p (c X p z) (Y p) = secondVariation f p Y z := by
      intro Y z hY
      unfold secondVariation
      have hfun : (fun q ↦ mvfderiv I f q (Y q)) = (fun q ↦ g'.inner q (X q) (Y q)) := by
        funext q
        exact (hgrad q (Y q)).symm
      rw [hfun, hpres p X Y z hX hY, hXp, map_zero, ContinuousLinearMap.zero_apply, add_zero, hcc']
    have hhess : (fun y z ↦ g'.inner p (c X p z) y) = hessian (I := I) f p := by
      funext y z
      unfold hessian
      have h1 := hsec (FiberBundle.extend E y) z (FiberBundle.mdifferentiableAt_extend I E y)
      simpa [FiberBundle.extend_apply_self] using h1
    exact ⟨fun y z ↦ rfl, hsec, hhess, congrArg negativeDimensions hhess⟩
  · intro L hL
    ext z
    by_contra hne
    have hsub_ne : L z - c X p z ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < g.inner p (L z - c X p z) (L z - c X p z) := g.pos p _ hsub_ne
    have h1 := hL.1 (L z - c X p z) z
    unfold mixedForm at h1
    have hzero : g.inner p (L z - c X p z) (L z - c X p z) = 0 := by
      rw [map_sub (g.inner p), ContinuousLinearMap.sub_apply, h1, sub_self]
    linarith

lemma plane_mdiffAt_iff {σ : (x : Plane) → TangentSpace Model x} {x : Plane} :
    MDifferentiableAt Model Model.tangent (T% σ) x ↔ DifferentiableAt ℝ σ x := by
  rw [mdifferentiableAt_section]
  have htriv : (fun b : Plane ↦ (trivializationAt Plane (TangentSpace Model) x ⟨b, σ b⟩).2) =
      (σ : Plane → Plane) := by
    funext b
    simp
    rfl
  rw [htriv]
  exact mdifferentiableAt_iff_differentiableAt (𝕜 := ℝ) (f := (σ : Plane → Plane))

lemma mvfderiv_plane_apply {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (φ : Plane → α) (x v : Plane) :
    mvfderiv Model φ x v = fderiv ℝ φ x v := by
  simp [mvfderiv, mfderiv_eq_fderiv]
  rfl

lemma counterexample_proof : Counterexample := by
  let bilG : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (10 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let bilG' : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Xlin : Plane →L[ℝ] Plane :=
    ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have bilG_apply : ∀ u v : Plane, bilG u v = u.1 * v.1 + 10 * u.2 * v.2 := by
    intro u v
    simp only [bilG, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have bilG'_apply : ∀ u v : Plane,
      bilG' u v = u.1 * v.1 - u.1 * v.2 - u.2 * v.1 + 2 * u.2 * v.2 := by
    intro u v
    simp only [bilG', ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have Xlin_apply : ∀ u : Plane, Xlin u = (4 * u.1 + 2 * u.2, 2 * u.1 + 2 * u.2) := by
    intro u
    ext <;> simp [Xlin]
  let mkConstMetric : (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) →
      (∀ u v, B u v = B v u) →
      (∀ u, u ≠ 0 → 0 < B u u) →
      Bornology.IsVonNBounded ℝ {v : Plane | B v v < 1} →
      ContMDiffRiemannianMetric Model 1 Plane Fiber :=
    fun B hsymm hpos hbound ↦
      { inner := fun _ ↦ B
        symm := fun _ ↦ hsymm
        pos := fun _ ↦ hpos
        isVonNBounded := fun _ ↦ hbound
        contMDiff := by
          intro x
          refine (contMDiffAt_section (E := fun b : Plane ↦ Fiber b →L[ℝ] Fiber b →L[ℝ] ℝ)
            (s := fun _ ↦ B) x).mpr ?_
          refine (contMDiffAt_const (c := B)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun q ↦ ?_)
          refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
          simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
            Trivialization.linearMapAt_apply, chartAt_self_eq]
          rfl }
  have hB_symm : ∀ u v : Plane, bilG u v = bilG v u := fun u v ↦ by
    rw [bilG_apply, bilG_apply]; ring
  have hB_pos : ∀ u : Plane, u ≠ 0 → 0 < bilG u u := by
    intro u hu
    rw [bilG_apply]
    have hne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg u.2]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg u.1]
  have hB_bdd : Bornology.IsVonNBounded ℝ {v : Plane | bilG v v < 1} := by
    rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
    refine ⟨1, fun v hv ↦ ?_⟩
    simp only [Set.mem_setOf_eq, bilG_apply] at hv
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg v.2]
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg v.1]
  have hB'_symm : ∀ u v : Plane, bilG' u v = bilG' v u := fun u v ↦ by
    rw [bilG'_apply, bilG'_apply]; ring
  have hB'_pos : ∀ u : Plane, u ≠ 0 → 0 < bilG' u u := by
    intro u hu
    rw [bilG'_apply]
    have hne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · by_cases h2' : u.2 = 0
      · rw [h2']; nlinarith [sq_pos_of_ne_zero h1]
      · nlinarith [sq_nonneg (u.1 - u.2), sq_pos_of_ne_zero h2']
    · nlinarith [sq_nonneg (u.1 - u.2), sq_pos_of_ne_zero h2]
  have hB'_bdd : Bornology.IsVonNBounded ℝ {v : Plane | bilG' v v < 1} := by
    rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
    refine ⟨2, fun v hv ↦ ?_⟩
    simp only [Set.mem_setOf_eq, bilG'_apply] at hv
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (v.1 - v.2), sq_nonneg (v.1 - 2 * v.2)]
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (v.1 - v.2)]
  let g : ContMDiffRiemannianMetric Model 1 Plane Fiber :=
    mkConstMetric bilG hB_symm hB_pos hB_bdd
  let g' : ContMDiffRiemannianMetric Model 1 Plane Fiber :=
    mkConstMetric bilG' hB'_symm hB'_pos hB'_bdd
  let c : CovariantDerivative Model Plane Fiber :=
    { toFun := fun σ x ↦ fderiv ℝ σ x
      isCovariantDerivativeOnUniv :=
        { add := fun hσ hσ' _ ↦
            fderiv_add (plane_mdiffAt_iff.mp hσ) (plane_mdiffAt_iff.mp hσ')
          leibniz := fun {σ φ x} hσ hφ _ ↦ by
            let σ' : Plane → Plane := σ
            have hσ' : DifferentiableAt ℝ σ' x := plane_mdiffAt_iff.mp hσ
            have hφ' : DifferentiableAt ℝ φ x :=
              mdifferentiableAt_iff_differentiableAt.mp hφ
            ext v
            let v' : Plane := v
            change fderiv ℝ (φ • σ') x v' =
              φ x • fderiv ℝ σ' x v' + (mvfderiv Model φ x v') • σ' x
            rw [fderiv_smul hφ' hσ', mvfderiv_plane_apply]
            simp [add_comm] } }
  let f : Plane → ℝ := fun q ↦ q.1 ^ 2 + q.2 ^ 2
  let X : (q : Plane) → TangentSpace Model q := fun q ↦ Xlin q
  let p : Plane := (0, 0)
  let y : Fiber p := (-2, 1)
  have hf_hasFDeriv : ∀ q : Plane, HasFDerivAt f
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro q
    have h1 : HasFDerivAt (fun x : Plane ↦ x.1 ^ 2)
        ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
      simpa [mul_comm, mul_assoc] using this
    have h2 : HasFDerivAt (fun x : Plane ↦ x.2 ^ 2)
        ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
      simpa [mul_comm, mul_assoc] using this
    exact h1.add h2
  have hf_mvfderiv : ∀ (q : Plane) (v : TangentSpace Model q),
      mvfderiv Model f q v = 2 * q.1 * (v : Plane).1 + 2 * q.2 * (v : Plane).2 := by
    intro q v
    let v' : Plane := v
    change mvfderiv Model f q v' = 2 * q.1 * v'.1 + 2 * q.2 * v'.2
    rw [mvfderiv_plane_apply, (hf_hasFDeriv q).fderiv]
    simp
  have hpres_const : ∀ (B : Plane →L[ℝ] Plane →L[ℝ] ℝ)
      (hsymm : ∀ u v, B u v = B v u)
      (hpos : ∀ u, u ≠ 0 → 0 < B u u)
      (hbdd : Bornology.IsVonNBounded ℝ {v : Plane | B v v < 1}),
      PreservesMetric (mkConstMetric B hsymm hpos hbdd).toRiemannianMetric c := by
    intro B hsymm hpos hbdd q U V z hU hV
    let U' : Plane → Plane := U
    let V' : Plane → Plane := V
    let z' : Plane := z
    have hU' : DifferentiableAt ℝ U' q := plane_mdiffAt_iff.mp hU
    have hV' : DifferentiableAt ℝ V' q := plane_mdiffAt_iff.mp hV
    have hcomp : HasFDerivAt (fun x : Plane ↦ B (U' x) (V' x))
        ((B (U' q)).comp (fderiv ℝ V' q) + (B.comp (fderiv ℝ U' q)).flip (V' q)) q :=
      (B.hasFDerivAt.comp q hU'.hasFDerivAt).clm_apply hV'.hasFDerivAt
    change mvfderiv Model (fun x ↦ B (U' x) (V' x)) q z' =
      B (fderiv ℝ U' q z') (V' q) + B (U' q) (fderiv ℝ V' q z')
    rw [mvfderiv_plane_apply, hcomp.fderiv]
    simp
    ring
  refine ⟨g, g', c, f, X, p, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContDiff ℝ 2 f
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  · -- c.torsion = 0
    rw [CovariantDerivative.torsion_eq_zero_iff]
    intro U V x hU hV
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    let U' : Plane → Plane := U
    let V' : Plane → Plane := V
    change fderiv ℝ V' x (U' x) - fderiv ℝ U' x (V' x) =
      VectorField.lieBracketWithin ℝ U' V' Set.univ x
    rw [VectorField.lieBracketWithin_univ]
    rfl
  · -- PreservesMetric g c
    exact hpres_const bilG hB_symm hB_pos hB_bdd
  · -- PreservesMetric g' c
    exact hpres_const bilG' hB'_symm hB'_pos hB'_bdd
  · -- IsMetricGradient g' f X
    intro q v
    rw [hf_mvfderiv q v]
    let v' : Plane := v
    change bilG' (Xlin q) v' = 2 * q.1 * v'.1 + 2 * q.2 * v'.2
    rw [bilG'_apply, Xlin_apply]
    ring
  · -- mvfderiv Model f p = 0
    ext v
    rw [hf_mvfderiv p v]
    simp [p]
  · -- ∀ q ≠ p, f p < f q
    intro q hq
    have hne : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hq (Prod.ext h.1 h.2)
    simp only [f, p]
    rcases hne with h1 | h2
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg q.2]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg q.1]
  · -- ∀ q, mvfderiv Model f q = 0 → q = p
    intro q hq
    have h1 := congrArg (fun L : TangentSpace Model q →L[ℝ] ℝ ↦ L ((1, 0) : TangentSpace Model q)) hq
    rw [hf_mvfderiv q ((1, 0) : TangentSpace Model q)] at h1
    have h2 := congrArg (fun L : TangentSpace Model q →L[ℝ] ℝ ↦ L ((0, 1) : TangentSpace Model q)) hq
    rw [hf_mvfderiv q ((0, 1) : TangentSpace Model q)] at h2
    simp at h1 h2
    change 2 * q.1 = 0 at h1
    change 2 * q.2 = 0 at h2
    exact Prod.ext (by simp [p]; linarith) (by simp [p]; linarith)
  · -- ∀ v ≠ 0, 0 < hessian f p v v
    intro v hv
    have hXdiff : MDifferentiableAt Model Model.tangent (T% X) p :=
      plane_mdiffAt_iff.mpr Xlin.differentiableAt
    have hXp : X p = 0 := by simp [X, Xlin, p]; rfl
    have hpres' := hpres_const bilG' hB'_symm hB'_pos hB'_bdd p X (FiberBundle.extend Plane v) v
      hXdiff (FiberBundle.mdifferentiableAt_extend Model Plane v)
    let v' : Plane := v
    have hhess_eq : hessian (I := Model) f p v v = bilG' (Xlin v') v' := by
      unfold hessian secondVariation
      have hfun : (fun q ↦ mvfderiv Model f q (FiberBundle.extend Plane v q)) =
          (fun q ↦ g'.toRiemannianMetric.inner q (X q) (FiberBundle.extend Plane v q)) := by
        funext q
        rw [hf_mvfderiv q (FiberBundle.extend Plane v q)]
        let w : Plane := FiberBundle.extend Plane v q
        change 2 * q.1 * w.1 + 2 * q.2 * w.2 = bilG' (Xlin q) w
        rw [bilG'_apply, Xlin_apply]
        ring
      rw [hfun, hpres', hXp, map_zero, ContinuousLinearMap.zero_apply, add_zero,
        FiberBundle.extend_apply_self]
      change bilG' (fderiv ℝ Xlin p v') v' = bilG' (Xlin v') v'
      rw [Xlin.fderiv]
    rw [hhess_eq, bilG'_apply, Xlin_apply]
    have hval : (4 * v'.1 + 2 * v'.2) * v'.1 -
        (4 * v'.1 + 2 * v'.2) * v'.2 -
        (2 * v'.1 + 2 * v'.2) * v'.1 +
        2 * (2 * v'.1 + 2 * v'.2) * v'.2 =
        2 * v'.1 ^ 2 + 2 * v'.2 ^ 2 := by ring
    rw [hval]
    have hne : v'.1 ≠ 0 ∨ v'.2 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg v'.2]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg v'.1]
  · -- mixedForm g c X p y y < 0
    unfold mixedForm
    change bilG (fderiv ℝ Xlin p y) y < 0
    rw [Xlin.fderiv, bilG_apply, Xlin_apply]
    change (4 * (-2 : ℝ) + 2 * 1) * (-2) + 10 * (2 * (-2) + 2 * 1) * 1 < 0
    norm_num

end OMA.P_mo_208336

theorem OMA.solution : type_of% @OMA.S_mo_208336.main :=
  ⟨OMA.P_mo_208336.indexRecovery_proof, OMA.P_mo_208336.counterexample_proof⟩
