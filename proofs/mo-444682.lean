import OMAStatements.S_mo_444682

open OMA.S_mo_444682 MeasureTheory Filter LineDeriv TemperedDistribution
open scoped ContDiff Topology BigOperators

abbrev OT := TemperedDistribution Plane ℂ
abbrev OS := SchwartzMap Plane ℂ
abbrev OTest := TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤
abbrev O3 := L2 × L2 × L2
noncomputable abbrev od := Lp.toTemperedDistributionCLM ℂ (volume : Measure Plane) 2
noncomputable abbrev oL := LineDeriv.laplacianCLM ℂ Plane OT
noncomputable abbrev oB := besselPotential Plane ℂ
noncomputable abbrev oP (a : OS) := SchwartzMap.smulLeftCLM ℂ (a : Plane → ℂ)
noncomputable abbrev oM (a : OS) := TemperedDistribution.smulLeftCLM ℂ (a : Plane → ℂ)
noncomputable abbrev oC (a : OS) (u : L2) : L2 := a.toLp ⊤ volume • u

lemma oC_d (a : OS) (u : L2) : od (oC a u) = oM a (od u) :=
  Lp.toTemperedDistribution_smul_eq a.hasTemperateGrowth (a.memLp ⊤ volume) u
lemma oC_rep (a : OS) (u : L2) : (fun x => oC a u x) =ᵐ[volume] fun x => a x * u x :=
  (Lp.coeFn_lpSMul (r := 2) _ _).trans ((a.coeFn_toLp ⊤ volume).mul EventuallyEq.rfl)
lemma od_inj : Function.Injective od :=
  LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure Plane)) (p := 2))
lemma oBase (u : L2) : MemSobolev 0 2 (od u) := memSobolev_zero_iff.mpr ⟨u,rfl⟩
lemma oLp_prod (a : OS) {T : OT} (h : MemSobolev 0 2 T) : MemSobolev 0 2 (oM a T) := by
  obtain ⟨v, rfl⟩ := memSobolev_zero_iff.mp h
  exact memSobolev_zero_iff.mpr ⟨oC a v, (oC_d a v).symm⟩

lemma oP_app (a b : OS) (x : Plane) : oP a b x = a x * b x :=
  SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth b x
lemma oP_diff (a b : OS) (m : Plane) :
    lineDerivOp m (oP a b) = oP (lineDerivOp m a) b + oP a (lineDerivOp m b) := by
  have h : (oP a b : Plane → ℂ) = (a : Plane → ℂ) * (b : Plane → ℂ) := funext (oP_app a b)
  ext x
  have da : DifferentiableAt ℝ (a : Plane → ℂ) x := (a.smooth 1).differentiable (by decide) x
  have db : DifferentiableAt ℝ (b : Plane → ℂ) x := (b.smooth 1).differentiable (by decide) x
  simp only [SchwartzMap.lineDerivOp_apply, oP_app, add_apply, h, (da.mul db).lineDeriv_eq_fderiv,
    da.lineDeriv_eq_fderiv, db.lineDeriv_eq_fderiv]
  rw [fderiv_mul da db]
  simp [smul_eq_mul] <;> ring
lemma oM_diff (a : OS) (u : OT) (m : Plane) :
    lineDerivOp m (oM a u) = oM (lineDerivOp m a) u + oM a (lineDerivOp m u) := by
  ext ψ
  simp only [TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    add_apply, map_neg, oP_diff, map_add]
  abel
lemma oM_add (a b : OS) : oM (a + b) = oM a + oM b := by
  have h : ((a + b : OS) : Plane → ℂ) = (a : Plane → ℂ) + (b : Plane → ℂ) := rfl
  unfold oM
  rw [h, TemperedDistribution.smulLeftCLM_add a.hasTemperateGrowth b.hasTemperateGrowth]
lemma oM_lap (a : OS) (u : OT) :
    Laplacian.laplacian (oM a u) = oM a (Laplacian.laplacian u) + oM (Laplacian.laplacian a) u +
      (2 : ℂ) • ∑ i : Fin 2, oM (lineDerivOp (EuclideanSpace.basisFun (Fin 2) ℝ i) a)
        (lineDerivOp (EuclideanSpace.basisFun (Fin 2) ℝ i) u) := by
  rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ),
    TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ),
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, oM_diff, oM_add, lineDerivOp_add, two_smul]
  abel

lemma obessel (u : OT) : oB 2 u = u - (((2 : ℝ) * Real.pi)^2)⁻¹ • Laplacian.laplacian u := by
  let w : Plane → ℂ := fun x => ((‖x‖ ^ 2 : ℝ) : ℂ)
  have hw : Function.HasTemperateGrowth w :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq Plane)
  have hc : Function.HasTemperateGrowth (fun _ : Plane => (1 : ℂ)) := Function.HasTemperateGrowth.const _
  have he : oB 2 = fourierMultiplierCLM ℂ ((fun _ : Plane => (1 : ℂ)) + w) := by
    unfold oB besselPotential
    congr 1
    ext x
    simp [w, Pi.add_apply]
  rw [he, laplacian_eq_fourierMultiplierCLM]
  have hc' : ((2 : ℝ) * Real.pi)^2 ≠ 0 := by positivity
  rw [smul_smul, mul_neg, inv_mul_cancel₀ hc', neg_one_smul, sub_neg_eq_add]
  ext ψ
  simp only [fourierMultiplierCLM_apply_apply, add_apply]
  rw [SchwartzMap.smulLeftCLM_add hc hw]
  simp [w]
set_option maxHeartbeats 1200000 in
lemma oH2 {T : OT} (h : MemSobolev 0 2 T) (hL : MemSobolev 0 2 (oL T)) : MemSobolev 2 2 T := by
  have he (c : ℝ) (u : OT) : c • u = (c : ℂ) • u := rfl
  rw [MemSobolev, obessel, ← TemperedDistribution.laplacianCLM_apply, he]
  exact memSobolev_zero_iff.mp (h.sub (hL.smul _))
set_option maxHeartbeats 1200000 in
lemma oCut_l2 (a : OS) (T : OT) (h : MemSobolev 1 2 T)
    (h0 : MemSobolev 0 2 (oM a (oL T))) : MemSobolev 0 2 (oL (oM a T)) := by
  have h' : MemSobolev 0 2 T := h.mono zero_le_one
  have hs (m : Plane) : MemSobolev 0 2 (lineDerivOp m T) := by simpa using h.lineDerivOp (m := m)
  rw [TemperedDistribution.laplacianCLM_apply] at h0
  rw [TemperedDistribution.laplacianCLM_apply, oM_lap, Fin.sum_univ_two]
  exact (h0.add (oLp_prod _ h')).add (((oLp_prod _ (hs _)).add (oLp_prod _ (hs _))).smul 2)

noncomputable def osc (φ : OTest) : OS :=
  (φ.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
lemma osc_apply (φ : OTest) (x : Plane) : osc φ x = (φ x : ℂ) := rfl
lemma osc_lap (φ : OTest) (x : Plane) :
    Laplacian.laplacian (osc φ) x = (Laplacian.laplacian (φ : Plane → ℝ) x : ℂ) := by
  rw [SchwartzMap.laplacian_apply]
  change Laplacian.laplacian (Complex.ofRealCLM ∘ (φ : Plane → ℝ)) x = Complex.ofRealCLM (Laplacian.laplacian (φ : Plane → ℝ) x)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ : Plane → ℝ) b]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left Complex.ofRealCLM φ.contDiff.contDiffAt (by exact WithTop.coe_le_coe.mpr le_top)]
  rfl
lemma oi (f : OS) (u : L2) : Integrable (fun x => f x • u x) volume :=
  memLp_one_iff_integrable.mp ((Lp.memLp u).smul (f.memLp 2 volume))
lemma oloc (φ : OTest) (u : Plane → ℂ) (hu : LocallyIntegrable u volume) :
    Integrable (fun x => φ x • u x) volume :=
  hu.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
lemma ograph_shape (V : Plane → ℝ) (p : L2 × L2)
    (h : LocallyIntegrable (fun x => V x • p.1 x) volume) :
    (∀ φ : OTest, (∫ x : Plane, (-(Laplacian.laplacian (φ : Plane → ℝ) x)) • p.1 x +
      φ x • (V x • p.1 x)) = ∫ x : Plane, φ x • p.2 x) ↔
    ∀ φ : OTest, (∫ x : Plane, φ x • (V x • p.1 x)) = (od p.2 + oL (od p.1)) (osc φ) := by
  have h1 (φ : OTest) : (∫ x : Plane, φ x • p.2 x) = od p.2 (osc φ) := by
    simp [Lp.toTemperedDistribution_apply, osc_apply, Complex.real_smul]
  have h2 (φ : OTest) : (∫ x : Plane, (-(Laplacian.laplacian (φ : Plane → ℝ) x)) • p.1 x) =
      -(oL (od p.1) (osc φ)) := by
    simp [neg_smul, integral_neg, TemperedDistribution.laplacian_apply_apply,
      Lp.toTemperedDistribution_apply, osc_lap, Complex.real_smul]
  have h3 (φ : OTest) : Integrable (fun x : Plane => (-(Laplacian.laplacian (φ : Plane → ℝ) x)) • p.1 x) volume := by
    simpa [osc_lap, ← Complex.real_smul, neg_smul] using (oi (Laplacian.laplacian (osc φ)) p.1).neg
  simp_rw [fun φ => integral_add (h3 φ) (oloc φ _ h), h1, h2, add_apply]
  constructor <;> intro hh φ <;> specialize hh φ <;> linear_combination hh
lemma ograph (V : Plane → ℝ) (p : L2 × L2) : p ∈ schrodingerGraph V ↔
    MemSobolev 1 2 (od p.1) ∧ LocallyIntegrable (fun x => V x • p.1 x) volume ∧
      ∀ φ : OTest, (∫ x : Plane, φ x • (V x • p.1 x)) = (od p.2 + oL (od p.1)) (osc φ) := by
  constructor
  · rintro ⟨h, hl, ht⟩; exact ⟨h, hl, (ograph_shape V p hl).mp ht⟩
  · rintro ⟨h, hl, ht⟩; exact ⟨h, hl, (ograph_shape V p hl).mpr ht⟩
noncomputable def oSub (V : Plane → ℝ) : Submodule ℂ (L2 × L2) where
  carrier := schrodingerGraph V
  zero_mem' := by
    rw [ograph]
    have h : (fun x : Plane => V x • ((0 : L2) x)) =ᵐ[volume] (fun _ => (0 : ℂ)) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
      rw [hx]; simp
    refine ⟨?_, locallyIntegrable_zero.congr h.symm, fun φ => ?_⟩
    · change MemSobolev 1 2 (od 0)
      rw [map_zero]; exact memSobolev_fun_zero _ _ _ _
    · have he : (fun x => φ x • (V x • ((0 : L2) x))) =ᵐ[volume] (fun _ => (0 : ℂ)) := by
        filter_upwards [h] with x hx
        rw [hx]; simp
      change (∫ x, φ x • (V x • ((0 : L2) x))) = (od 0 + oL (od 0)) (osc φ)
      rw [integral_congr_ae he]
      simp only [integral_zero, map_zero, add_zero, zero_apply]
  add_mem' := by
    intro p q hp hq
    rw [ograph] at hp hq ⊢
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    have h : (fun x : Plane => V x • ((p.1 + q.1 : L2) x)) =ᵐ[volume]
        (fun x => V x • p.1 x + V x • q.1 x) := by
      filter_upwards [Lp.coeFn_add p.1 q.1] with x hx
      rw [hx, Pi.add_apply, smul_add]
    refine ⟨hp.1.add hq.1, (hp.2.1.add hq.2.1).congr h.symm, ?_⟩
    intro φ
    have he : (fun x : Plane => φ x • (V x • ((p.1 + q.1 : L2) x))) =ᵐ[volume]
        (fun x => φ x • (V x • p.1 x) + φ x • (V x • q.1 x)) := by
      filter_upwards [h] with x hx
      simp only [hx, smul_add]
    rw [integral_congr_ae he, integral_add (oloc φ _ hp.2.1) (oloc φ _ hq.2.1), hp.2.2, hq.2.2]
    simp only [add_apply]
    abel
  smul_mem' := by
    intro c p hp
    rw [ograph] at hp
    apply (ograph V (c • p)).mpr
    change MemSobolev 1 2 (od (c • p.1)) ∧ LocallyIntegrable (fun x => V x • ((c • p.1 : L2) x)) volume ∧ _
    have h : (fun x : Plane => V x • ((c • p.1 : L2) x)) =ᵐ[volume]
        (fun x => c • (V x • p.1 x)) := by
      filter_upwards [Lp.coeFn_smul c p.1] with x hx
      rw [hx, Pi.smul_apply, smul_comm (V x) c]
    refine ⟨by rw [map_smul]; exact hp.1.smul c, (hp.2.1.smul c).congr h.symm, ?_⟩
    intro φ
    have he : (fun x : Plane => φ x • (V x • ((c • p.1 : L2) x))) =ᵐ[volume]
        (fun x => c • (φ x • (V x • p.1 x))) := by
      filter_upwards [h] with x hx
      simp only [hx, smul_comm (φ x) c]
    change (∫ x : Plane, φ x • (V x • ((c • p.1 : L2) x))) = (od (c • p.2) + oL (od (c • p.1))) (osc φ)
    rw [integral_congr_ae he, integral_smul, hp.2.2]
    simp only [map_smul, ← smul_add, smul_apply]

noncomputable def otest (ψ : OS) (h : HasCompactSupport (ψ : Plane → ℂ))
    (L : ℂ →L[ℝ] ℝ) : OTest where
  toFun := L ∘ (ψ : Plane → ℂ)
  contDiff' := L.contDiff.comp (ψ.smooth ⊤)
  hasCompactSupport' := h.comp_left (map_zero L)
  tsupport_subset' := by simp
lemma ocomplex (a : OS) (hh : HasCompactSupport (a : Plane → ℂ)) (u : Plane → ℂ)
    (hu : LocallyIntegrable u volume) (T : OT)
    (hT : ∀ φ : OTest, T (osc φ) = ∫ x, φ x • u x) : T a = ∫ x, a x • u x := by
  let r := otest a hh Complex.reCLM
  let i := otest a hh Complex.imCLM
  have h : a = osc r + Complex.I • osc i := by
    ext x
    change a x = (↑(a x).re : ℂ) + Complex.I * ↑(a x).im
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  let R : Plane → ℂ := fun x => r x • u x
  let I : Plane → ℂ := fun x => i x • u x
  have he : (fun x => a x • u x) = R + Complex.I • I := by
    funext x
    conv_lhs => rw [h]
    simp [R, I, osc_apply, Complex.real_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [he]
  calc
    T a = (∫ x, R x) + Complex.I • (∫ x, I x) := by rw [h, map_add, map_smul, hT, hT]
    _ = ∫ x, (R + Complex.I • I) x := by
      rw [show (R + Complex.I • I) = fun x => R x + (Complex.I • I) x from rfl,
        integral_add (oloc r _ hu) ((oloc i _ hu).smul Complex.I)]
      change (∫ x, R x) + Complex.I • (∫ x, I x) = (∫ x, R x) + ∫ x, Complex.I • I x
      rw [integral_smul]
lemma oLoc (V W : Plane → ℝ) (a : OS) (ha : HasCompactSupport (a : Plane → ℂ))
    (hW : MemLp W ⊤ volume) (hWa : ∀ x, a x ≠ 0 → W x = V x)
    (p : L2 × L2) (hp : p ∈ schrodingerGraph V) : MemSobolev 2 2 (od (oC a p.1)) := by
  obtain ⟨hs, hl, h⟩ := (ograph V p).mp hp
  let v : L2 := hW.toLp W • p.1
  have he : (fun x => v x) =ᵐ[volume] fun x => W x • p.1 x :=
    (Lp.coeFn_lpSMul (r := 2) _ _).trans (hW.coeFn_toLp.smul EventuallyEq.rfl)
  rw [oC_d]
  apply oH2 (oLp_prod a (oBase _)) (oCut_l2 a _ hs ?_)
  apply memSobolev_zero_iff.mpr
  refine ⟨oC a (v - p.2), ?_⟩
  change oM a (oL (od p.1)) = od (oC a (v - p.2))
  rw [oC_d, map_sub, map_sub, eq_sub_iff_add_eq, add_comm, ← map_add]
  ext ψ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply]
  rw [ocomplex _ ?_ _ hl _ (fun φ => (h φ).symm)]
  · rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [oP_app, hx]
    by_cases hh : a x = 0
    · simp [hh]
    · rw [hWa x hh]
  · refine ha.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx hx'
    exact hx (by simp [oP_app, show a x = 0 from hx'])

noncomputable def oLift (A : L2 →L[ℂ] OT) (hA : ∀ u, ∃ v, A u = od v) : L2 →L[ℂ] L2 := by
  classical
  let t (u : L2) := (hA u).choose
  have ht (u : L2) : od (t u) = A u := (hA u).choose_spec.symm
  let L : L2 →ₗ[ℂ] L2 := {
    toFun := t
    map_add' := fun u v => od_inj (by change od (t (u + v)) = od (t u + t v); rw [map_add, ht, ht, ht, map_add])
    map_smul' := fun c u => od_inj (by change od (t (c • u)) = od (c • t u); rw [map_smul, ht, ht, map_smul]) }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := L) ?_
  intro u x y hx hy
  apply od_inj
  change od y = od (t x)
  rw [ht]
  exact tendsto_nhds_unique ((od.continuous.tendsto y).comp hy |>.congr fun n => ht (u n))
    ((A.continuous.tendsto x).comp hx)
lemma oLift_spec (A : L2 →L[ℂ] OT) (hA : ∀ u, ∃ v, A u = od v) (u : L2) : od (oLift A hA u) = A u := (hA u).choose_spec.symm
lemma oInv (u : L2) : MemSobolev 2 2 (oB (-2) (od u)) := by
  rw [memSobolev_besselPotential_iff, neg_add_cancel]
  exact oBase u
noncomputable def oInvS (ψ : OS) : OS := SchwartzMap.fourierMultiplierCLM ℂ
    (fun x : Plane => (((1 + ‖x‖^2) ^ ((-2 : ℝ)/2) : ℝ) : ℂ)) ψ
lemma oInvS_spec (ψ : OS) : od ((oInvS ψ).toLp 2 volume) = oB (-2) (od (ψ.toLp 2 volume)) := by
  simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_toLp_eq]
  symm
  exact fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane ((-2 : ℝ)/2))) ψ
noncomputable def oPotCL {W : Plane → ℝ} (h : MemLp W ⊤ volume) : L2 →L[ℝ] L2 :=
  (ContinuousLinearMap.holderL (μ := (volume : Measure Plane)) ⊤ 2 2 (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)) (h.toLp W)
lemma oPotCL_rep {W : Plane → ℝ} (h : MemLp W ⊤ volume) (u : L2) :
    (fun x => oPotCL h u x) =ᵐ[volume] (fun x => W x • u x) := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) (r := 2) (h.toLp W) u, h.coeFn_toLp] with x hx hy
  simpa [oPotCL, hy] using hx
lemma oApprox (a : OS) (u : L2) (hu : MemSobolev 2 2 (od u))
    {W : Plane → ℝ} (hW : MemLp W ⊤ volume) (ε : ℝ) (he : 0 < ε) :
    ∃ (s : OS) (d : O3), ‖d‖ < ε ∧ oL (od d.1) = od d.2.1 ∧
      d.1 = oC a (s.toLp 2 volume - u) ∧ d.2.2 = oPotCL hW d.1 := by
  let G₀ := (oM a).comp ((oB (-2)).comp od)
  have hG₀ (v : L2) : ∃ t : L2, G₀ v = od t :=
    memSobolev_zero_iff.mp (oLp_prod a ((oInv v).mono (by norm_num)))
  let G := oLift G₀ hG₀
  have hG (v : L2) : od (G v) = oM a (oB (-2) (od v)) := oLift_spec _ _ _
  let H₀ := oL.comp (od.comp G)
  have hH₀ (v : L2) : ∃ t : L2, H₀ v = od t := by
    change ∃ t : L2, oL (od (G v)) = od t
    rw [hG]
    exact memSobolev_zero_iff.mp (oCut_l2 a _ ((oInv v).mono (by norm_num)) (oLp_prod _ (by simpa using (oInv v).laplacian)))
  let H := oLift H₀ hH₀
  have hH (v : L2) : od (H v) = oL (od (G v)) := oLift_spec _ _ _
  obtain ⟨v, hv⟩ := hu
  have hv' : oB (-2) (od v) = od u := (besselPotential_neg_apply_eq_iff 2 _ _).mpr hv
  let A : L2 → O3 := fun t => (G t, H t, oPotCL hW (G t))
  have hA : Continuous A := G.continuous.prodMk (H.continuous.prodMk ((oPotCL hW).continuous.comp G.continuous))
  have hd : DenseRange (fun ψ : OS => ψ.toLp 2 (volume : Measure Plane)) := SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨ψ, hψ⟩ := hd.exists_mem_open (Metric.isOpen_ball.preimage hA) ⟨v, Metric.mem_ball_self he⟩
  let w : L2 := ψ.toLp 2 volume - v
  refine ⟨oInvS ψ, A w, ?_, (hH w).symm, ?_, rfl⟩
  · have h : A w = A (ψ.toLp 2 volume) - A v := by
      change (G w, H w, oPotCL hW (G w)) = _
      simp only [w, map_sub]
      rfl
    change ‖A w‖ < ε
    rw [h, ← dist_eq_norm]
    exact Metric.mem_ball.mp hψ
  · apply od_inj
    change od (G w) = _
    rw [hG, oC_d]
    congr 1
    simp only [w, map_sub]
    rw [← oInvS_spec, hv']

def oT (V : Plane → ℝ) : Set O3 := {p | oL (od p.1) = od p.2.1 ∧ (fun x => V x • p.1 x) =ᵐ[volume] fun x => p.2.2 x}
lemma oMul_closed (V : Plane → ℝ) : IsClosed {p : L2 × L2 | (fun x => V x • p.1 x) =ᵐ[volume] fun x => p.2 x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro f p hfmem hf
  obtain ⟨n, hn, hc⟩ := (tendstoInMeasure_of_tendsto_Lp (continuous_fst.continuousAt.tendsto.comp hf)).exists_seq_tendsto_ae
  have h2 := (continuous_snd.continuousAt.tendsto.comp hf).comp hn.tendsto_atTop
  obtain ⟨m, hm, hd⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have he : ∀ᵐ x : Plane ∂volume, ∀ k : ℕ, V x • (f k).1 x = (f k).2 x := ae_all_iff.mpr fun k => hfmem k
  filter_upwards [hc, hd, he] with x hx hy hz
  exact tendsto_nhds_unique ((tendsto_const_nhds.smul (hx.comp hm.tendsto_atTop)).congr fun k => hz _) hy
lemma oT_add (V : Plane → ℝ) (u v : O3) (hu : u ∈ oT V) (hv : v ∈ oT V) : u + v ∈ oT V := by
  obtain ⟨hu, hu'⟩ := hu
  obtain ⟨hv, hv'⟩ := hv
  constructor
  · simp only [Prod.fst_add, Prod.snd_add, map_add, hu, hv]
  · filter_upwards [hu', hv', Lp.coeFn_add u.1 v.1, Lp.coeFn_add u.2.2 v.2.2] with x h1 h2 h3 h4
    change V x • ((u.1 + v.1 : L2) x) = (u.2.2 + v.2.2 : L2) x
    rw [h3, h4, Pi.add_apply, Pi.add_apply, smul_add, h1, h2]
lemma oT_sum (V : Plane → ℝ) (d : ℕ → O3) (h : ∀ n, d n ∈ oT V) (hd : Summable d) : (∑' n, d n) ∈ oT V := by
  have hc : IsClosed (oT V) :=
    (isClosed_eq (oL.continuous.comp (od.continuous.comp continuous_fst))
      (od.continuous.comp (continuous_fst.comp continuous_snd))).inter
        ((oMul_closed V).preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  refine hc.mem_of_tendsto hd.hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  induction n with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      constructor
      · change oL (od 0) = od 0; simp only [map_zero]
      · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
        change V x • (0 : L2) x = (0 : L2) x
        rw [hx]; simp
  | succ n ih => rw [Finset.sum_range_succ]; exact oT_add V _ _ ih (h n)
lemma oT_graph (V : Plane → ℝ) (q : O3) (hq : q ∈ oT V) : (q.1, q.2.2 - q.2.1) ∈ schrodingerGraph V := by
  obtain ⟨hl, hv⟩ := hq
  have hloc := ((Lp.memLp q.2.2).locallyIntegrable (by norm_num)).congr hv.symm
  apply (ograph V _).mpr
  refine ⟨(oH2 (oBase _) (memSobolev_zero_iff.mpr ⟨_, hl⟩)).mono (by norm_num), hloc, fun φ => ?_⟩
  change (∫ x, φ x • (V x • q.1 x)) = (od (q.2.2 - q.2.1) + oL (od q.1)) (osc φ)
  rw [map_sub, hl, sub_add_cancel, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx, osc_apply, Complex.real_smul]
  rfl

noncomputable def oK (n : ℕ) : Set Plane := {x | ((n : ℝ) + 1)⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ (n : ℝ) + 1}
noncomputable def oU (n : ℕ) : Set Plane := {x | ((n : ℝ) + 1)⁻¹ < ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1}
lemma oK_closed (n : ℕ) : IsClosed (oK n) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
lemma oU_open (n : ℕ) : IsOpen (oU n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
lemma oK_compact (n : ℕ) : IsCompact (oK n) :=
  (isCompact_closedBall (0 : Plane) (_ + _)).of_isClosed_subset (oK_closed n) (fun x hx => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2)
lemma oK_mono : Monotone oK := by
  intro n m h x hx
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnm : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
  exact ⟨(inv_anti₀ hn hnm).trans hx.1, hx.2.trans hnm⟩
lemma oUK (n : ℕ) : oU n ⊆ oK n := fun _ hx => ⟨hx.1.le, hx.2.le⟩
lemma oCover (x : Plane) (hx : x ≠ 0) : ∃ n, x ∈ oU n := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ ‖x‖⁻¹)
  have h1 : ‖x‖ < (n : ℝ) + 1 := by linarith [le_max_left ‖x‖ ‖x‖⁻¹]
  have h2 : ‖x‖⁻¹ < (n : ℝ) + 1 := by linarith [le_max_right ‖x‖ ‖x‖⁻¹]
  exact ⟨n, by simpa using inv_strictAnti₀ (inv_pos.mpr hp) h2, h1⟩
lemma oMasks : ∃ b : ℕ → OS, (∀ n, tsupport (b n : Plane → ℂ) ⊆ oK (n+1)) ∧
    (∀ n x, x ∈ oK n → b n x = 1) := by
  let c (n : ℕ) : ContDiffBump (0 : Plane) := ⟨(n : ℝ)+1, (n : ℝ)+2, by positivity, by linarith⟩
  let d (n : ℕ) : ContDiffBump (0 : Plane) := ⟨((n : ℝ)+2)⁻¹, ((n : ℝ)+1)⁻¹, by positivity,
    inv_strictAnti₀ (by positivity) (by linarith)⟩
  let g (n : ℕ) (x : Plane) : ℝ := c n x * (1 - d n x)
  have hs (n : ℕ) : Function.support (g n) ⊆ oK (n+1) := by
    intro x hx
    have h1 : ((n : ℝ)+2)⁻¹ ≤ ‖x‖ := by
      by_contra! h
      have hd := (d n).one_of_mem_closedBall (x := x) (by simpa [d, Metric.mem_closedBall, dist_zero_right] using h.le)
      exact hx (by simp [g, hd])
    have h2 : ‖x‖ ≤ (n : ℝ)+2 := by
      by_contra! h
      have hd := (c n).zero_of_le_dist (x := x) (by simpa [c, dist_zero_right] using h.le)
      exact hx (by simp [g, hd])
    simpa [oK, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using And.intro h1 h2
  have hsc (n : ℕ) : Function.support (Complex.ofReal ∘ g n) ⊆ oK (n+1) := fun x hx => hs n
    (fun h => hx (by simp [Function.comp_apply, h]))
  have ht (n : ℕ) : tsupport (Complex.ofReal ∘ g n) ⊆ oK (n+1) := closure_minimal (hsc n) (oK_closed _)
  have hc (n : ℕ) : HasCompactSupport (Complex.ofReal ∘ g n) := (oK_compact (n+1)).of_isClosed_subset isClosed_closure (ht n)
  let b (n : ℕ) := (hc n).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((c n).contDiff.mul (contDiff_const.sub (d n).contDiff)))
  refine ⟨b, ht, ?_⟩
  intro n x hx
  have hc := (c n).one_of_mem_closedBall (x := x) (by simpa [c, Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hd := (d n).zero_of_le_dist (x := x) (by simpa [d, dist_zero_right] using hx.1)
  change (g n x : ℂ) = 1
  simp [g, hc, hd]
noncomputable def oA (b : ℕ → OS) : ℕ → OS
  | 0 => b 0
  | n+1 => b (n+1) - b n
lemma oA_fsum (b : ℕ → OS) (n : ℕ) (x : Plane) : ∑ i ∈ Finset.range (n+1), oA b i x = b n x := by
  induction n with
  | zero => simp [oA]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [oA]
lemma oA_support (b : ℕ → OS) (hb : ∀ n, tsupport (b n : Plane → ℂ) ⊆ oK (n+1))
    (n : ℕ) : tsupport (oA b n : Plane → ℂ) ⊆ oK (n+1) := by
  cases n with
  | zero => exact hb 0
  | succ n =>
      apply closure_minimal _ (oK_closed _)
      intro x hx
      by_contra h
      have h1 : b (n+1) x = 0 := by by_contra h'; exact h (hb _ (subset_closure h'))
      have h2 : b n x = 0 := by by_contra h'; exact h (oK_mono (Nat.le_succ _) (hb _ (subset_closure h')))
      exact hx (by simp [oA, h1, h2])
lemma oA_local (b : ℕ → OS) (hb : ∀ n x, x ∈ oK n → b n x = 1)
    (x : Plane) (hx : x ≠ 0) : ∃ n, ∀ᶠ y in 𝓝 x, ∀ m ≥ n, oA b m y = 0 := by
  obtain ⟨n, hn⟩ := oCover x hx
  refine ⟨n+1, ?_⟩
  filter_upwards [(oU_open n).mem_nhds hn] with y hy m hm
  cases m with
  | zero => omega
  | succ m =>
      have hy' := oUK n hy
      have h1 := hb m y (oK_mono (show n ≤ m by omega) hy')
      have h2 := hb (m+1) y (oK_mono (show n ≤ m+1 by omega) hy')
      simp [oA, h1, h2]
lemma oA_sum (b : ℕ → OS) (hb : ∀ n x, x ∈ oK n → b n x = 1)
    (x : Plane) (hx : x ≠ 0) : ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, oA b i x) = 1 := by
  obtain ⟨n, hn⟩ := oCover x hx
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  cases m with
  | zero => omega
  | succ m => rw [oA_fsum]; exact hb m x (oK_mono (by omega) (oUK n hn))

lemma oAssemble (u : L2) (a s : ℕ → OS) (d : ℕ → O3) (hd : Summable d)
    (hrep : ∀ i, (fun x => (d i).1 x) =ᵐ[volume] fun x => a i x * (s i x - u x))
    (ha : ∀ x : Plane, x ≠ 0 → ∃ n, ∀ᶠ y in 𝓝 x, ∀ m ≥ n, a m y = 0)
    (hA : ∀ x : Plane, x ≠ 0 → ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, a i x) = 1) :
    ∃ g : Plane → ℂ, ContDiffOn ℝ ∞ g (({0} : Set Plane)ᶜ) ∧
      (fun x => (u + (∑' n, d n).1 : L2) x) =ᵐ[volume] g := by
  classical
  let g (x : Plane) := ∑' i, a i x * s i x
  have h0 : ∀ᵐ x : Plane ∂volume, x ≠ 0 := by simp [ae_iff]
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := ha x hx
    have h : (fun y => ∑ i ∈ Finset.range n, a i y * s i y) =ᶠ[𝓝 x] g := by
      filter_upwards [hn] with y hy
      exact (tsum_eq_sum fun i hi => by rw [hy i (Nat.le_of_not_lt (fun hh => hi (Finset.mem_range.mpr hh))), zero_mul]).symm
    have hc : ContDiff ℝ ∞ (fun y => ∑ i ∈ Finset.range n, a i y * s i y) :=
      ContDiff.sum fun i hi => (a i).smooth ⊤ |>.mul ((s i).smooth ⊤)
    exact (hc.contDiffAt.congr_of_eventuallyEq h.symm).contDiffWithinAt
  · let f (n : ℕ) : L2 := u + (∑ i ∈ Finset.range n, d i).1
    have hf : Tendsto f atTop (𝓝 (u + (∑' n, d n).1)) :=
      tendsto_const_nhds.add ((continuous_fst.tendsto _).comp hd.hasSum.tendsto_sum_nat)
    obtain ⟨j, hj, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
    have hm : ∀ᵐ x : Plane ∂volume, ∀ n, f n x = u x + ∑ i ∈ Finset.range n, a i x * (s i x - u x) := by
      rw [ae_all_iff]
      intro n
      have hsum := Lp.coeFn_finsetSum (Finset.range n) (fun i => (d i).1)
      have hfst : (∑ i ∈ Finset.range n, d i).1 = ∑ i ∈ Finset.range n, (d i).1 := map_sum (LinearMap.fst ℂ L2 (L2 × L2)) _ _
      filter_upwards [Lp.coeFn_add u (∑ i ∈ Finset.range n, d i).1, hsum, ae_all_iff.mpr hrep] with x hx hy hz
      unfold f
      rw [hx, hfst, Pi.add_apply, hy, Finset.sum_apply]
      simp_rw [hz]
    filter_upwards [h0,hlim,hm] with x hx hy hz
    apply tendsto_nhds_unique hy
    apply tendsto_const_nhds.congr'
    obtain ⟨n, hn⟩ := ha x hx
    have hn' := hn.self_of_nhds
    have ha' : ∀ᶠ m in atTop, f m x = g x := by
      filter_upwards [hA x hx, eventually_ge_atTop n] with m hm hnm
      have hsum : g x = ∑ i ∈ Finset.range m, a i x * s i x :=
        tsum_eq_sum fun i hi => by rw [hn' i (hnm.trans (Nat.le_of_not_lt (fun hh => hi (Finset.mem_range.mpr hh)))),zero_mul]
      rw [hz, hsum]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]
      abel
    exact EventuallyEq.symm (hj.tendsto_atTop.eventually ha')

lemma oPot (V : Plane → ℝ) (hm : AEMeasurable V (volume : Measure Plane))
    (hb : ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, ∀ x : Plane, ρ ≤ ‖x‖ → |V x| ≤ M)
    (r : ℝ) (hr : 0 < r) : MemLp ({x : Plane | r ≤ ‖x‖}.indicator V) ⊤ volume := by
  have hs : MeasurableSet {x : Plane | r ≤ ‖x‖} := (isClosed_le continuous_const continuous_norm).measurableSet
  obtain ⟨M,hM⟩ := hb r hr
  refine memLp_top_of_bound (hm.aestronglyMeasurable.indicator hs) (max M 0) (Eventually.of_forall ?_)
  intro x
  by_cases h : r ≤ ‖x‖
  · simpa [Set.indicator_of_mem (show x ∈ {x : Plane | r ≤ ‖x‖} from h), Real.norm_eq_abs] using (hM x h).trans (le_max_left M 0)
  · simp [Set.indicator_of_notMem (show x ∉ {x : Plane | r ≤ ‖x‖} from h)]

lemma oPatch (V : Plane → ℝ) (hm : AEMeasurable V (volume : Measure Plane))
    (hb : ∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, ∀ x : Plane, ρ ≤ ‖x‖ → |V x| ≤ M)
    (p : L2 × L2) (hp : p ∈ schrodingerGraph V) (a b : OS) (n : ℕ)
    (ha : tsupport (a : Plane → ℂ) ⊆ oK n) (hbs : tsupport (b : Plane → ℂ) ⊆ oK n)
    (hab : ∀ x, a x ≠ 0 → b x = 1) (ε : ℝ) (he : 0 < ε) :
    ∃ (s : OS) (d : O3), ‖d‖ < ε ∧ d ∈ oT V ∧
      (fun x => d.1 x) =ᵐ[volume] fun x => a x * (s x - p.1 x) := by
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  let W := {x : Plane | r ≤ ‖x‖}.indicator V
  have hw : MemLp W ⊤ volume := oPot V hm hb r (by dsimp [r]; positivity)
  have hWa (x : Plane) (hx : a x ≠ 0) : W x = V x :=
    Set.indicator_of_mem (show x ∈ {y : Plane | r ≤ ‖y‖} from (ha (subset_closure hx)).1) V
  have hWb (x : Plane) (hx : b x ≠ 0) : W x = V x :=
    Set.indicator_of_mem (show x ∈ {y : Plane | r ≤ ‖y‖} from (hbs (subset_closure hx)).1) V
  have h2 := oLoc V W b ((oK_compact n).of_isClosed_subset isClosed_closure hbs) hw hWb p hp
  obtain ⟨s, d, hn, hl, hxd, hyd⟩ := oApprox a (oC b p.1) h2 hw ε he
  have heq : (fun x => d.1 x) =ᵐ[volume] fun x => a x * (s x - p.1 x) := by
    rw [hxd]
    filter_upwards [oC_rep a (s.toLp 2 volume - oC b p.1), oC_rep b p.1, s.coeFn_toLp 2 volume,
      Lp.coeFn_sub (s.toLp 2 volume) (oC b p.1)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, h3, h2]
    by_cases h : a x = 0
    · simp [h]
    · rw [hab x h, one_mul]
  refine ⟨s, d, hn, ⟨hl, ?_⟩, heq⟩
  rw [hyd]
  filter_upwards [oPotCL_rep hw d.1, heq] with x h1 h2
  rw [h1]
  by_cases h : a x = 0
  · simp [h2, h]
  · rw [hWa x h]

noncomputable def oSmooth : Submodule ℂ (L2 × L2) where
  carrier := {p | ∃ g : Plane → ℂ, ContDiffOn ℝ ∞ g (({0} : Set Plane)ᶜ) ∧ (fun x : Plane => p.1 x) =ᵐ[volume] g}
  zero_mem' := ⟨0, contDiff_const.contDiffOn, Lp.coeFn_zero ℂ 2 volume⟩
  add_mem' := by
    rintro p q ⟨g,hg,he⟩ ⟨g',hg',he'⟩
    refine ⟨g + g', hg.add hg', ?_⟩
    exact (Lp.coeFn_add p.1 q.1).trans (he.add he')
  smul_mem' := by
    rintro c p ⟨g,hg,he⟩
    exact ⟨c • g, hg.const_smul c, (Lp.coeFn_smul c p.1).trans (he.const_smul c)⟩

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_444682.main := by
  classical
  intro V hm hc hb hs
  refine ⟨oSub V ⊓ oSmooth, fun p h => h, ?_⟩
  intro p hp ε he
  obtain ⟨b, hbs, hbo⟩ := oMasks
  let a := oA b
  let e (n : ℕ) := ε / 8 * (1 / 2 : ℝ)^n
  have he' (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have ht (n : ℕ) := oPatch V hm hb p hp (a n) (b (n+1)) (n+2)
    ((oA_support b hbs n).trans (oK_mono (Nat.le_succ _))) (hbs (n+1))
    (fun x hx => hbo (n+1) x (oA_support b hbs n (subset_closure hx))) (e n) (he' n)
  choose s d hd hdc hdr using ht
  have hsum : HasSum e (ε / 4) := by
    have hh : HasSum e (ε / 8 * (1 - (1 / 2 : ℝ))⁻¹) :=
      (hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)).mul_left (ε / 8)
    have heq : ε / 8 * (1 - (1 / 2 : ℝ))⁻¹ = ε / 4 := by norm_num <;> ring
    rwa [heq] at hh
  have hda := hsum.summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hd n).le)
  have hds : Summable d := hda.of_norm
  let z : O3 := ∑' n, d n
  have hz : z ∈ oT V := oT_sum V d hdc hds
  have hnorm : ‖z‖ ≤ ε / 4 := (norm_tsum_le_tsum_norm hda).trans ((hda.tsum_le_tsum (fun n => (hd n).le) hsum.summable).trans_eq hsum.tsum_eq)
  let q : L2 × L2 := p + (z.1, z.2.2 - z.2.1)
  have hq : q ∈ schrodingerGraph V := (oSub V).add_mem hp (oT_graph V z hz)
  have hqs : q ∈ oSmooth := oAssemble p.1 a s d hds hdr (oA_local b hbo) (oA_sum b hbo)
  refine ⟨q, ⟨hq,hqs⟩, ?_⟩
  change Real.sqrt (‖p.1 - (p.1 + z.1)‖ ^ 2 + ‖p.2 - (p.2 + (z.2.2 - z.2.1))‖ ^ 2) < ε
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  have hz1 : ‖z.1‖ ≤ ε / 4 := (norm_fst_le z).trans hnorm
  have hz2 : ‖z.2‖ ≤ ε / 4 := (norm_snd_le z).trans hnorm
  have hz3 : ‖z.2.2 - z.2.1‖ ≤ ε / 2 := by
    linarith [norm_sub_le z.2.2 z.2.1, (norm_fst_le z.2).trans hz2, (norm_snd_le z.2).trans hz2]
  apply (Real.sqrt_lt' he).2
  nlinarith [sq_nonneg ε, mul_nonneg (sub_nonneg.mpr hz1) (show 0 ≤ ε / 4 + ‖z.1‖ by positivity),
    mul_nonneg (sub_nonneg.mpr hz3) (show 0 ≤ ε / 2 + ‖z.2.2 - z.2.1‖ by positivity)]
