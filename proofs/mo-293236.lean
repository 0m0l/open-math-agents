import OMAStatements.S_mo_293236

open scoped Manifold ContDiff Topology
open Set Function Topology Bundle Filter
namespace OMA.MO293236
universe u
abbrev Q := Quaternion ℝ
abbrev G := ULift.{u} Qˣ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def ei : Q ≃ₗᵢ[ℝ] E 4 :=
  ((stdOrthonormalBasis ℝ Q).reindex (finCongr Quaternion.finrank_eq_four)).repr
noncomputable def e : Q ≃L[ℝ] E 4 := ei.toContinuousLinearEquiv
noncomputable def j (x : G.{u}) : E 4 := e (x.down : Q)
theorem j_open : IsOpenEmbedding (j : G.{u} → E 4) :=
  e.toHomeomorph.isOpenEmbedding.comp (Units.isOpenEmbedding_val.comp Homeomorph.ulift.isOpenEmbedding)
noncomputable instance : ChartedSpace (E 4) G.{u} := j_open.singletonChartedSpace
instance : IsManifold (𝓡 4) ∞ G.{u} := j_open.isManifold_singleton
instance : SecondCountableTopology G.{u} := j_open.isEmbedding.secondCountableTopology
lemma j_smooth : ContMDiff (𝓡 4) (𝓡 4) ∞ (j : G.{u} → E 4) := contMDiff_isOpenEmbedding j_open
lemma val_smooth : ContMDiff (𝓡 4) 𝓘(ℝ,Q) ∞ (fun x : G.{u} => (x.down : Q)) := by
  simpa [j, Function.comp_def] using e.symm.contDiff.contMDiff.comp j_smooth
noncomputable instance : LieGroup (𝓡 4) ∞ G.{u} where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding j_open
    have hm : ContMDiff 𝓘(ℝ,Q × Q) 𝓘(ℝ,Q) ∞ (fun x : Q × Q => x.1 * x.2) := contDiff_mul.contMDiff
    exact e.contDiff.contMDiff.comp (hm.comp ((val_smooth.comp contMDiff_fst).prodMk_space (val_smooth.comp contMDiff_snd)))
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding j_open
    intro x
    have h : ContMDiffAt (𝓡 4) 𝓘(ℝ,Q) ∞ (Ring.inverse ∘ fun y : G.{u} => (y.down : Q)) x :=
      (contDiffAt_ringInverse _ x.down).contMDiffAt.comp x (val_smooth x)
    simpa [j, Function.comp_def, Ring.inverse_unit] using e.contDiff.contMDiff.contMDiffAt.comp x h

noncomputable def jc : OpenPartialHomeomorph G.{u} (E 4) := j_open.toOpenPartialHomeomorph j
lemma dj (x : G.{u}) : mfderiv (𝓡 4) (𝓡 4) j x = ContinuousLinearMap.id ℝ (E 4) :=
  mfderiv_extChartAt_self (I := 𝓡 4) (x := x)
lemma jc_left (x : G.{u}) : jc.symm (j x) = x := jc.left_inv (show x ∈ (jc : OpenPartialHomeomorph G.{u} (E 4)).source from trivial)
lemma fs {n : ℕ} {f : G.{u} → E n} (hf : ContMDiff (𝓡 4) (𝓡 n) ∞ f) (x : G.{u}) :
    ContDiffAt ℝ ∞ (f ∘ jc.symm) (j x) := by
  have hx : j x ∈ Set.range (j : G.{u} → E 4) := ⟨x,rfl⟩
  have hs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (jc.symm : E 4 → G.{u}) (Set.range (j : G.{u} → E 4)) :=
    contMDiffOn_isOpenEmbedding_symm j_open
  have hh : ContMDiffAt (𝓡 4) (𝓡 n) ∞ (f ∘ jc.symm) (j x) :=
    (hf (jc.symm (j x))).comp (j x) ((hs _ hx).contMDiffAt (j_open.isOpen_range.mem_nhds hx))
  exact contMDiffAt_iff_contDiffAt.mp hh
lemma dF {n : ℕ} {f : G.{u} → E n} (hf : ContMDiff (𝓡 4) (𝓡 n) ∞ f) (x : G.{u}) :
    mfderiv (𝓡 4) (𝓡 n) f x = fderiv ℝ (f ∘ jc.symm) (j x) := by
  have hh : (f ∘ jc.symm) ∘ j = f := funext fun y => congrArg f (jc_left y)
  have h := mfderiv_comp x ((fs hf x).differentiableAt (by norm_num)).mdifferentiableAt
    (j_smooth.mdifferentiable (by norm_num) x)
  rw [hh, dj, mfderiv_eq_fderiv] at h
  exact h.trans (ContinuousLinearMap.comp_id _)
lemma dleft (a x : G.{u}) (v : E 4) :
    mfderiv (𝓡 4) (𝓡 4) (fun y : G.{u} => a * y) x v = e ((a.down : Q) * e.symm v) := by
  let L : E 4 →L[ℝ] E 4 := e.toContinuousLinearMap.comp ((ContinuousLinearMap.mul ℝ Q (a.down : Q)).comp e.symm.toContinuousLinearMap)
  have h : (fun y : G.{u} => j (a * y)) = L ∘ j := by
    funext y
    simp [L, j]
  have h₁ : ContMDiff (𝓡 4) (𝓡 4) ∞ (fun y : G.{u} => a * y) := contMDiff_const.mul contMDiff_id
  have hd := mfderiv_comp x (j_smooth.mdifferentiable (by norm_num) (a * x)) (h₁.mdifferentiable (by norm_num) x)
  change mfderiv (𝓡 4) (𝓡 4) (fun y : G.{u} => j (a * y)) x = _ at hd
  have hd' := mfderiv_comp x (L.differentiableAt (x := j x)).mdifferentiableAt (j_smooth.mdifferentiable (by norm_num) x)
  rw [h, dj] at hd
  rw [dj, mfderiv_eq_fderiv, L.fderiv] at hd'
  exact (congrArg (fun T : E 4 →L[ℝ] E 4 => T v) (hd.symm.trans hd')).trans rfl

lemma j_ne (x : G.{u}) : j x ≠ 0 := fun h => Units.ne_zero x.down (e.injective (by simpa [j] using h))
lemma smnorm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x : G.{u} => (‖j x‖ ^ 2)⁻¹) :=
  ((contDiff_norm_sq ℝ).contMDiff.comp j_smooth).inv₀ (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (j_ne x)))
lemma triv_base (a x : G.{u}) : x ∈ (trivializationAt (E 4) (TangentSpace (𝓡 4)) a).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  trivial
lemma triv_id (a x : G.{u}) : (trivializationAt (E 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ x = ContinuousLinearMap.id ℝ (E 4) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (triv_base a x)]
  exact dj x
lemma triv_symm (a x : G.{u}) (v : E 4) : (trivializationAt (E 4) (TangentSpace (𝓡 4)) a).symm x v = v := by
  have h := (trivializationAt (E 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt_symmL (R := ℝ) (triv_base a x) v
  erw [triv_id a x, Trivialization.symmL_apply _ (triv_base a x)] at h
  exact h

noncomputable def ip : E 4 →L[ℝ] E 4 →L[ℝ] ℝ := innerSL ℝ
noncomputable def ipg (x : G.{u}) : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ := (‖j x‖ ^ 2)⁻¹ • ip
lemma ipg_apply (x : G.{u}) (v w : E 4) : ipg x v w = (‖j x‖ ^ 2)⁻¹ * inner ℝ v w := rfl
noncomputable def metric : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (E 4)
    (fun x : G.{u} => TangentSpace (𝓡 4) x) where
  inner := ipg
  symm x v w := by
    let v' : E 4 := v
    let w' : E 4 := w
    exact (ipg_apply x v' w').trans ((congrArg (fun t : ℝ => (‖j x‖ ^ 2)⁻¹ * t)
      (real_inner_comm w' v')).trans (ipg_apply x w' v').symm)
  pos x v hv := by
    have h : 0 < (‖j x‖ ^ 2)⁻¹ * @inner ℝ (E 4) inferInstance v v :=
      mul_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (j_ne x)) _)) (real_inner_self_pos.mpr (show (show E 4 from v) ≠ 0 from hv))
    exact h
  isVonNBounded x := by
    apply (NormedSpace.isVonNBounded_ball ℝ (E 4) ‖j x‖).subset
    intro v hv
    change ipg x v v < 1 at hv
    have hp : 0 < ‖j x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (j_ne x)) _
    rw [ipg_apply, real_inner_self_eq_norm_sq, ← div_eq_inv_mul, div_lt_iff₀ hp, one_mul] at hv
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg v, norm_nonneg (j x)]
  contMDiff x := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    apply ((smnorm.smul contMDiff_const : ContMDiff (𝓡 4) 𝓘(ℝ, E 4 →L[ℝ] E 4 →L[ℝ] ℝ) ∞
      (fun y : G.{u} => (‖j y‖ ^ 2)⁻¹ • ip)) x).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    change ContinuousLinearMap.inCoordinates (E 4) (TangentSpace (𝓡 4)) (E 4 →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 4) b →L[ℝ] ℝ) x y x y (ipg y) = _
    ext v w
    have h := inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : G.{u} => ℝ) (ϕ := ipg y) (v := v) (w := w)
      (triv_base x y) (triv_base x y) (by simp)
    refine h.trans ?_
    erw [triv_symm x y v, triv_symm x y w]
    have hl : (trivializationAt ℝ (fun _ : G.{u} => ℝ) x).linearMapAt ℝ y = LinearMap.id := by simp
    rw [hl]
    rfl

lemma norm_chart (x : G.{u}) : ‖j x‖ = ‖(x.down : Q)‖ := ei.norm_map _
lemma norm_left (a : G.{u}) (v : E 4) : ‖e ((a.down : Q) * e.symm v)‖ = ‖(a.down : Q)‖ * ‖v‖ := by
  change ‖ei ((a.down : Q) * ei.symm v)‖ = _
  rw [ei.norm_map, norm_mul, ei.symm.norm_map]
lemma metric_inv (a x : G.{u}) (v w : TangentSpace (𝓡 4) x) :
    let L := mfderiv (𝓡 4) (𝓡 4) (fun y : G.{u} => a * y) x
    metric.inner (a * x) (L v) (L w) = metric.inner x v w := by
  dsimp only [metric]
  let L : E 4 →ₗ[ℝ] E 4 := e.toLinearEquiv.toLinearMap.comp ((ContinuousLinearMap.mul ℝ Q (a.down : Q)).toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
  let Ln : E 4 →ₗ[ℝ] E 4 := (‖(a.down : Q)‖)⁻¹ • L
  have ha : ‖(a.down : Q)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
  have hi : ∀ z : E 4, ‖Ln z‖ = ‖z‖ := by
    intro z
    change ‖(‖(a.down : Q)‖)⁻¹ • (e ((a.down : Q) * e.symm z))‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_left,
      ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  let v' : E 4 := v
  let w' : E 4 := w
  have hp := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (f := Ln)).mp hi v' w'
  change inner ℝ ((‖(a.down : Q)‖)⁻¹ • e ((a.down : Q) * e.symm v'))
    ((‖(a.down : Q)‖)⁻¹ • e ((a.down : Q) * e.symm w')) = _ at hp
  rw [real_inner_smul_left, real_inner_smul_right] at hp
  erw [ipg_apply, ipg_apply, dleft, dleft, norm_chart, norm_chart]
  change (‖(a.down : Q) * (x.down : Q)‖ ^ 2)⁻¹ * inner ℝ (e ((a.down : Q) * e.symm v'))
    (e ((a.down : Q) * e.symm w')) = (‖(x.down : Q)‖ ^ 2)⁻¹ * inner ℝ v' w'
  rw [norm_mul, mul_pow, mul_inv, ← hp, ← inv_pow]
  ring

lemma two_infty : (2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
noncomputable def coordVF (a : Q) : E 4 →L[ℝ] E 4 :=
  e.toContinuousLinearMap.comp (((ContinuousLinearMap.mul ℝ Q).flip a).comp e.symm.toContinuousLinearMap)
lemma coordVF_app (a : Q) (v : E 4) : coordVF a v = e (e.symm v * a) := rfl
lemma pull_coord (a : Q) : VectorField.mpullback (𝓡 4) (𝓡 4) (j : G.{u} → E 4) (fun x => coordVF a x) =
    mulInvariantVectorField (I := 𝓡 4) (e a) := by
  funext x
  change (mfderiv (𝓡 4) (𝓡 4) j x).inverse (coordVF a (j x)) = _
  erw [dj, ContinuousLinearMap.inverse_id]
  change coordVF a (j x) = mfderiv (𝓡 4) (𝓡 4) (fun y : G.{u} => x * y) 1 (e a)
  rw [coordVF_app, dleft]
  simp [j]
lemma mb (a b : Q) (x : G.{u}) :
    VectorField.mlieBracket (𝓡 4) (mulInvariantVectorField (I := 𝓡 4) (e a))
      (mulInvariantVectorField (I := 𝓡 4) (e b)) x = e ((x.down : Q) * (a * b - b * a)) := by
  have hmin : minSmoothness ℝ 2 ≤ ∞ := by simpa [minSmoothness] using two_infty
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) G.{u} := IsManifold.of_le hmin
  have hmd (c : Q) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
    (fun y : E 4 => (⟨y, coordVF c y⟩ : TangentBundle (𝓡 4) (E 4))) (j x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by norm_num)
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr (coordVF c).contDiff.contDiffAt
  have h := VectorField.mpullback_mlieBracket (hmd a) (hmd b) (j_smooth x) hmin
  rw [pull_coord, pull_coord] at h
  change (mfderiv (𝓡 4) (𝓡 4) j x).inverse (VectorField.mlieBracket (𝓡 4) (fun y => coordVF a y) (fun y => coordVF b y) (j x)) = _ at h
  erw [dj, ContinuousLinearMap.inverse_id] at h
  have hh : VectorField.mlieBracket (𝓡 4) (fun y => coordVF a y) (fun y => coordVF b y) (j x) =
    VectorField.lieBracket ℝ (coordVF a) (coordVF b) (j x) := by
    erw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ]
  change VectorField.mlieBracket (𝓡 4) (fun y => coordVF a y) (fun y => coordVF b y) (j x) = _ at h
  erw [← h, hh, VectorField.lieBracket, (coordVF a).fderiv, (coordVF b).fderiv]
  change coordVF b (coordVF a (j x)) - coordVF a (coordVF b (j x)) = _
  simp [coordVF_app, j, mul_assoc, mul_sub]
lemma tb (a b : Q) (x : G.{u}) :
    OMA.S_mo_293236.tangentBracket (d := 4) x (e ((x.down : Q) * a)) (e ((x.down : Q) * b)) =
      e ((x.down : Q) * (a * b - b * a)) := by
  have back (c : Q) : mfderiv (𝓡 4) (𝓡 4) (fun y : G.{u} => x⁻¹ * y) x (e ((x.down : Q) * c)) = e c := by
    rw [dleft, e.symm_apply_apply]
    change e ((↑(x.down⁻¹) : Q) * (↑x.down * c)) = _
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  unfold OMA.S_mo_293236.tangentBracket
  dsimp only
  rw [back a, back b, mb]
  change mfderiv (𝓡 4) (𝓡 4) (fun y : G.{u} => x * y) 1 (e (1 * (a * b - b * a))) = _
  rw [one_mul, dleft, e.symm_apply_apply]

def qi : Q := ⟨0,1,0,0⟩
def qj : Q := ⟨0,0,1,0⟩
def qk : Q := ⟨0,0,0,1⟩
lemma qcyc : qi * qj - qj * qi = (2 : ℝ) • qk ∧ qj * qk - qk * qj = (2 : ℝ) • qi ∧ qk * qi - qi * qk = (2 : ℝ) • qj := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Quaternion.ext <;>
    first
    | erw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul, QuaternionAlgebra.re_smul]; norm_num [qi,qj,qk]
    | erw [Quaternion.imI_sub, Quaternion.imI_mul, Quaternion.imI_mul, QuaternionAlgebra.imI_smul]; norm_num [qi,qj,qk]
    | erw [Quaternion.imJ_sub, Quaternion.imJ_mul, Quaternion.imJ_mul, QuaternionAlgebra.imJ_smul]; norm_num [qi,qj,qk]
    | erw [Quaternion.imK_sub, Quaternion.imK_mul, Quaternion.imK_mul, QuaternionAlgebra.imK_smul]; norm_num [qi,qj,qk]
lemma qsquares : qi * qi = -1 ∧ qj * qj = -1 ∧ qk * qk = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Quaternion.ext <;>
    first
    | erw [Quaternion.re_mul, Quaternion.re_neg]; norm_num [qi,qj,qk, Quaternion.re_one]
    | erw [Quaternion.imI_mul, Quaternion.imI_neg]; norm_num [qi,qj,qk, Quaternion.imI_one]
    | erw [Quaternion.imJ_mul, Quaternion.imJ_neg]; norm_num [qi,qj,qk, Quaternion.imJ_one]
    | erw [Quaternion.imK_mul, Quaternion.imK_neg]; norm_num [qi,qj,qk, Quaternion.imK_one]
lemma qnorm (a : Q) (h : a * a = -1) : ‖a‖ = 1 := by
  have h' := congrArg norm h
  rw [norm_mul, norm_neg, norm_one] at h'
  nlinarith [norm_nonneg a]

noncomputable def rightMul (a : Q) : Q →L[ℝ] Q := (ContinuousLinearMap.mul ℝ Q).flip a
noncomputable def D {n : ℕ} (F : Q → E n) (a : Q) (x : Q) := fderiv ℝ F x (x * a)
noncomputable def DD {n : ℕ} (F : Q → E n) (a b : Q) (x : Q) := fderiv ℝ (D F b) x (x * a)
lemma diffD {n : ℕ} {F : Q → E n} {x : Q} (hf : ContDiffAt ℝ ∞ F x) (a : Q) :
    DifferentiableAt ℝ (D F a) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ F) x := hf.fderiv_right (by simpa only [one_add_one_eq_two] using two_infty)
  exact (h.differentiableAt one_ne_zero).clm_apply (rightMul a).differentiableAt
lemma skewDD {n : ℕ} {F : Q → E n} {x : Q} (hf : ContDiffAt ℝ ∞ F x) (a b : Q) :
    DD F a b x - DD F b a x = D F (a * b - b * a) x := by
  have h := VectorField.fderiv_apply_lieBracket hf (show minSmoothness ℝ 2 ≤ ∞ by simpa [minSmoothness] using two_infty)
    (rightMul b).differentiableAt (rightMul a).differentiableAt
  rw [VectorField.lieBracket, (rightMul a).fderiv, (rightMul b).fderiv] at h
  change fderiv ℝ F x (x * a * b - x * b * a) = _ at h
  rw [mul_assoc, mul_assoc, ← mul_sub] at h
  exact h.symm

noncomputable def bc {n : ℕ} (m : E n →ₗ[ℝ] E n →ₗ[ℝ] E n) : E n →L[ℝ] E n →L[ℝ] E n :=
  ((LinearMap.toContinuousLinearMap : (E n →ₗ[ℝ] E n) ≃ₗ[ℝ] (E n →L[ℝ] E n)).toLinearMap.comp (m - m.flip)).toContinuousLinearMap
lemma bc_apply {n : ℕ} (m : E n →ₗ[ℝ] E n →ₗ[ℝ] E n) (x y : E n) :
    bc m x y = m x y - m y x := rfl
lemma bc_swap {n : ℕ} (m : E n →ₗ[ℝ] E n →ₗ[ℝ] E n) (x y : E n) : bc m x y = -(bc m y x) := by
  simp only [bc_apply, neg_sub]
lemma bc_self {n : ℕ} (m : E n →ₗ[ℝ] E n →ₗ[ℝ] E n) (x : E n) : bc m x x = 0 := by
  simp [bc_apply]
lemma bc_sub {n : ℕ} (m : E n →ₗ[ℝ] E n →ₗ[ℝ] E n) (x y z : E n) : bc m (x - y) z = bc m x z - bc m y z := by
  simp only [map_sub, sub_apply]

lemma dd_cyclic {n : ℕ} {F : Q → E n} (hf : ∀ x ≠ 0, ContDiffAt ℝ ∞ F x)
    (m : E n →ₗ[ℝ] E n →ₗ[ℝ] E n)
    (hm : ∀ (x : Q), x ≠ 0 → ∀ a b : Q, bc m (D F a x) (D F b x) = D F (a * b - b * a) x)
    {x : Q} (hx : x ≠ 0) : DD F qi qi x + DD F qj qj x + DD F qk qk x = 0 := by
  have he (a b c v : Q) (hab : a * b - b * a = (2 : ℝ) • c) :
      (2 : ℝ) • DD F v c x = bc m (DD F v a x) (D F b x) + bc m (D F a x) (DD F v b x) := by
    have ha := (diffD (hf x hx) a).hasFDerivAt
    have hb := (diffD (hf x hx) b).hasFDerivAt
    have hd := ((bc m).hasFDerivAt.comp x ha).clm_apply hb
    have hc := (diffD (hf x hx) c).hasFDerivAt.const_smul (2 : ℝ)
    have hev : (fun y => bc m (D F a y) (D F b y)) =ᶠ[𝓝 x] fun y => (2 : ℝ) • D F c y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [hm y hy, hab]
      simp [D]
    have heq := (hc.congr_of_eventuallyEq hev).unique hd
    simpa [DD, add_comm] using congrArg (fun T : Q →L[ℝ] E n => T (x * v)) heq
  have hs (a b c : Q) (hab : a * b - b * a = (2 : ℝ) • c) :
      bc m (DD F a b x) (D F c x) - bc m (DD F b a x) (D F c x) = 0 := by
    rw [← bc_sub, skewDD (hf x hx), hab]
    simp [D, bc_self]
  have e1 := he qj qk qi qi qcyc.2.1
  have e2 := he qk qi qj qj qcyc.2.2
  have e3 := he qi qj qk qk qcyc.1
  rw [bc_swap m (D F qj x)] at e1
  rw [bc_swap m (D F qk x)] at e2
  rw [bc_swap m (D F qi x)] at e3
  have hz : (2 : ℝ) • (DD F qi qi x + DD F qj qj x + DD F qk qk x) = 0 := by
    rw [smul_add, smul_add, e1, e2, e3]
    calc
      _ = (bc m (DD F qi qj x) (D F qk x) - bc m (DD F qj qi x) (D F qk x)) +
          (bc m (DD F qj qk x) (D F qi x) - bc m (DD F qk qj x) (D F qi x)) +
          (bc m (DD F qk qi x) (D F qj x) - bc m (DD F qi qk x) (D F qj x)) := by abel
      _ = 0 := by rw [hs qi qj qk qcyc.1, hs qj qk qi qcyc.2.1, hs qk qi qj qcyc.2.2]; simp
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

noncomputable def rot (x a : Q) (t : ℝ) := x * (Real.cos t • (1 : Q) + Real.sin t • a)
lemma rot_zero (x a : Q) : rot x a 0 = x := by simp [rot]
lemma rot_norm (x a : Q) (h : ‖a‖ = 1) (ha : a.re = 0) (t : ℝ) : ‖rot x a t‖ = ‖x‖ := by
  have hi : inner ℝ (1 : Q) a = 0 := by simp [Quaternion.inner_def, ha]
  have hk : inner ℝ a (1 : Q) = 0 := (real_inner_comm _ _).trans hi
  have hs : ‖Real.cos t • (1 : Q) + Real.sin t • a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hi, hk, mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq, norm_smul, norm_one, h, mul_one,
      Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq t]
  rw [rot, norm_mul]
  have hh : ‖Real.cos t • (1 : Q) + Real.sin t • a‖ = 1 := by
    nlinarith [norm_nonneg (Real.cos t • (1 : Q) + Real.sin t • a)]
  rw [hh, mul_one]
lemma drot (x a : Q) (ha : a * a = -1) (t : ℝ) :
    HasDerivAt (rot x a) (rot x a t * a) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (1 : Q)).add ((Real.hasDerivAt_sin t).smul_const a)
  have hh := (ContinuousLinearMap.mul ℝ Q x).hasFDerivAt.comp_hasDerivAt t h
  have he : x * ((-Real.sin t) • (1 : Q) + Real.cos t • a) = rot x a t * a := by
    rw [rot, mul_assoc]
    congr 1
    simp [add_mul, ha, add_comm]
  change HasDerivAt (rot x a) (x * ((-Real.sin t) • (1 : Q) + Real.cos t • a)) t at hh
  rwa [he] at hh
lemma second_nonpos {g : ℝ → ℝ} {x w : ℝ} (h : IsLocalMax g x) (hc : ContinuousAt g x)
    (hw : HasDerivAt (deriv g) w x) : w ≤ 0 := by
  by_contra! hp
  have hm := isLocalMin_of_deriv_deriv_pos (by rwa [hw.deriv]) h.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 x] (fun _ => g x) := (h.and hm).mono (fun z hz => le_antisymm hz.1 hz.2)
  have hg : deriv g =ᶠ[𝓝 x] deriv (fun _ => g x) := he.deriv
  have ht : w = 0 := by simpa [hw.deriv] using hg.deriv_eq
  linarith

lemma max_inequality {n : ℕ} {F : Q → E n} (hf : ∀ x ≠ 0, ContDiffAt ℝ ∞ F x)
    {x} (hx : ‖x‖ = 1) (hm : IsMaxOn (fun y => ‖F y‖ ^ 2) (Metric.sphere (0 : Q) 1) x)
    (a : Q) (h2 : a.re = 0) (h3 : a * a = -1) :
    inner ℝ (F x) (DD F a a x) + ‖D F a x‖ ^ 2 ≤ 0 := by
  let γ := rot x a
  have hn (t : ℝ) : ‖γ t‖ = 1 := (rot_norm x a (qnorm a h3) h2 t).trans hx
  have hz (t : ℝ) : γ t ≠ 0 := by intro h; simpa [h] using hn t
  have hγ (t : ℝ) : HasDerivAt (F ∘ γ) (D F a (γ t)) t :=
    ((hf _ (hz t)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (drot x a h3 t)
  let g := fun t => ‖F (γ t)‖ ^ 2
  have hg (t : ℝ) : HasDerivAt g (2 * inner ℝ (F (γ t)) (D F a (γ t))) t := (hγ t).norm_sq
  have h0 : γ 0 = x := rot_zero x a
  have hmax : IsLocalMax g 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [show g 0 = ‖F x‖ ^ 2 from congrArg (fun z => ‖F z‖ ^ 2) h0]
    exact hm (by simpa [Metric.mem_sphere, dist_zero_right] using hn t)
  have hD : HasDerivAt (D F a ∘ γ) (DD F a a (γ 0)) 0 :=
    (diffD (hf _ (hz 0)) a).hasFDerivAt.comp_hasDerivAt 0 (drot x a h3 0)
  have hd := ((hγ 0).inner ℝ hD).const_mul 2
  have hfun : deriv g = (fun t => 2 * inner ℝ (F (γ t)) (D F a (γ t))) := funext fun t => (hg t).deriv
  have hh := second_nonpos hmax (hg 0).continuousAt (hfun ▸ hd)
  change 2 * (inner ℝ (F (γ 0)) (DD F a a (γ 0)) + inner ℝ (D F a (γ 0)) (D F a (γ 0))) ≤ 0 at hh
  rw [real_inner_self_eq_norm_sq, h0] at hh
  linarith

lemma noF {n : ℕ} {F : Q → E n} (hf : ∀ x ≠ 0, ContDiffAt ℝ ∞ F x)
    (m : E n →ₗ[ℝ] E n →ₗ[ℝ] E n)
    (hm : ∀ (x : Q), x ≠ 0 → ∀ a b : Q, bc m (D F a x) (D F b x) = D F (a * b - b * a) x)
    (hinj : ∀ x ≠ 0, Injective (fderiv ℝ F x)) : False := by
  let s := Metric.sphere (0 : Q) 1
  have hs (x : Q) : x ∈ s ↔ ‖x‖ = 1 := by simp [s]
  have hne (x : Q) (hx : x ∈ s) : x ≠ 0 := by
    intro h
    simpa [h] using (hs x).mp hx
  have hc : ContinuousOn (fun x : Q => ‖F x‖ ^ 2) s := by
    intro x hx
    exact ((hf x (hne x hx)).continuousAt.norm.pow 2).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : Q) 1).exists_isMaxOn ⟨1, (hs 1).mpr norm_one⟩ hc
  have hi := max_inequality hf ((hs x).mp hx) hmax qi rfl qsquares.1
  have hj := max_inequality hf ((hs x).mp hx) hmax qj rfl qsquares.2.1
  have hk := max_inequality hf ((hs x).mp hx) hmax qk rfl qsquares.2.2
  have hh := congrArg (fun v : E n => inner ℝ (F x) v) (dd_cyclic hf m hm (hne x hx))
  simp only [inner_add_right, inner_zero_right] at hh
  have hz : D F qi x ≠ 0 := by
    intro h
    have ho : x * qi = 0 := hinj x (hne x hx) (h.trans (map_zero _).symm)
    have hq : qi = 0 := (mul_eq_zero.mp ho).resolve_left (hne x hx)
    have hp : (1 : ℝ) = 0 := congrArg (fun q : Q => q.imI) hq
    norm_num at hp
  have hp : 0 < ‖D F qi x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
  linarith [sq_nonneg ‖D F qj x‖, sq_nonneg ‖D F qk x‖]
end OMA.MO293236

open OMA.MO293236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293236.main) := by
  intro h
  obtain ⟨n, m, f, _, hfe, _, hab⟩ := h (d := 4) (G := G) metric metric_inv
  have hf := hfe.contMDiff
  let F : Q → E n := (f ∘ jc.symm) ∘ e
  have hfs (z : Q) (hz : z ≠ 0) : ContDiffAt ℝ ∞ F z := by
    exact (fs hf (ULift.up (Units.mk0 z hz))).comp z e.contDiff.contDiffAt
  have fred (x : G) : fderiv ℝ F (x.down : Q) = (mfderiv (𝓡 4) (𝓡 n) f x : E 4 →L[ℝ] E n).comp e.toContinuousLinearMap := by
    have H := ((fs hf x).differentiableAt (by norm_num)).hasFDerivAt.comp (x.down : Q) e.toContinuousLinearMap.hasFDerivAt
    exact H.fderiv.trans (congrArg (fun T : E 4 →L[ℝ] E n => T.comp e.toContinuousLinearMap) (dF hf x).symm)
  apply noF hfs m
  · intro z hz a b
    let x := ULift.up (Units.mk0 z hz)
    change bc m (D F a (x.down : Q)) (D F b (x.down : Q)) = D F (a * b - b * a) (x.down : Q)
    rw [D, D, D, fred x, bc_apply]
    have he := (hab x).2.2 (e ((x.down : Q) * a)) (e ((x.down : Q) * b))
    erw [tb a b x] at he
    exact he.symm
  · intro z hz
    let x := ULift.up (Units.mk0 z hz)
    change Injective (fderiv ℝ F (x.down : Q))
    rw [fred x]
    exact (hab x).2.1.comp e.injective
