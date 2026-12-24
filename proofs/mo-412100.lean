import OMAStatements.S_mo_412100
open OMA.S_mo_412100 Set MeasureTheory Filter Topology
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace Flat
universe u
abbrev V := ComplexCoordinates 2
abbrev T := AddCircle (1 : ℝ)
abbrev X := ULift.{u} (Fin 2 → T × T)

def q (z : V) : X := ⟨fun i => (↑(z i).re, ↑(z i).im)⟩

lemma qprops : Continuous q.{u} ∧ IsOpenMap q.{u} ∧ Function.Surjective q.{u} := by
  let f : ℝ → T := fun x => ↑x
  have hf : IsLocalHomeomorph f := AddCircle.isLocalHomeomorph_coe 1
  have hs : Function.Surjective f := QuotientAddGroup.mk_surjective
  let g := Prod.map f f ∘ Complex.equivRealProdCLM.toHomeomorph
  have hg : IsOpenMap g := (hf.isOpenMap.prodMap hf.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  have gs : Function.Surjective g :=
    (hs.prodMap hs).comp Complex.equivRealProdCLM.surjective
  refine ⟨?_, ?_, ?_⟩
  · have hc := hf.continuous
    change Continuous (fun z : V => ULift.up.{u} (fun i => (f (z i).re, f (z i).im)))
    exact Homeomorph.ulift.symm.continuous.comp (continuous_pi fun i =>
      (hc.comp (Complex.continuous_re.comp (continuous_apply i))).prodMk
        (hc.comp (Complex.continuous_im.comp (continuous_apply i))))
  · exact Homeomorph.ulift.symm.isOpenMap.comp
      (IsOpenMap.piMap (f := fun _ : Fin 2 => g) (fun _ => hg) (Eventually.of_forall fun _ => gs))
  · intro x
    choose z hz using fun i => gs (x.down i)
    exact ⟨z, ULift.ext _ _ (funext hz)⟩

lemma qsub (z w : V) : (q.{u} (z-w)).down = (q.{u} z).down - (q.{u} w).down := by
  ext i <;> simp [q]

def B (z : V) := Metric.ball z (1/3 : ℝ)

lemma inj (z : V) : InjOn q.{u} (B z) := by
  intro x hx y hy he
  have aux (w : V) (hw : w ∈ B z) (i : Fin 2) :
      (w i).re ∈ Ico ((z i).re - 1/2) ((z i).re - 1/2 + 1) ∧
      (w i).im ∈ Ico ((z i).im - 1/2) ((z i).im - 1/2 + 1) := by
    have d := (dist_le_pi_dist w z i).trans_lt (Metric.mem_ball.mp hw)
    rw [dist_eq_norm] at d
    have a := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt d)
    have b := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt d)
    simp only [Complex.sub_re, Complex.sub_im] at a b
    simp only [mem_Ico]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  funext i
  have H := congrFun (congrArg ULift.down he) i
  exact Complex.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ))
    (aux x hx i).1 (aux y hy i).1).mp (congrArg Prod.fst H))
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ))
    (aux x hx i).2 (aux y hy i).2).mp (congrArg Prod.snd H))

def C (z : V) : OpenPartialHomeomorph X V :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((inj z).toPartialEquiv q (B z)) qprops.1.continuousOn
    (qprops.2.1.comp (IsOpen.isOpenMap_subtype_val Metric.isOpen_ball)) Metric.isOpen_ball).symm

lemma shift (z w x : V) (hx : q.{u} x ∈ (C.{u} w).source) :
    ((C.{u} w) ∘ (C z).symm) =ᶠ[𝓝 x] fun y => y - x + C.{u} w (q x) := by
  have h := (C.{u} w).map_source hx
  have hh : q (C.{u} w (q x)) = q.{u} x := (C.{u} w).left_inv hx
  have hm : ∀ᶠ y in 𝓝 x, y - x + C.{u} w (q x) ∈ (C.{u} w).target :=
    (show Continuous (fun y : V => y - x + C.{u} w (q x)) by fun_prop).continuousAt
      (isOpen_iff_mem_nhds.mp (C.{u} w).open_target _ (by simpa using h))
  filter_upwards [hm] with y hy
  have he : q.{u} (y - x + C.{u} w (q x)) = q.{u} y := by
    apply ULift.ext
    rw [← sub_neg_eq_add, qsub, qsub, show -C.{u} w (q x) = 0 - C.{u} w (q x) by simp,
      qsub, hh, show (q.{u} 0).down = 0 by ext <;> simp [q]]
    abel
  exact (congrArg (C.{u} w) he.symm).trans ((C.{u} w).right_inv hy)

structure Data (k : ℕ) where
  p : Fin k → V
  cov : ∀ x : X.{u}, ∃ i, x ∈ (C (p i)).source

lemma existsData : ∃ k, Nonempty (Data.{u} k) := by
  let U := fun z => (C.{u} z).source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun z => (C z).open_source)
    (by
      intro x _
      obtain ⟨z,rfl⟩ := qprops.2.2 x
      exact mem_iUnion.mpr ⟨z, (C z).map_target (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/3))⟩)
  let e := Fintype.equivFin ↥s
  refine ⟨_, ⟨⟨fun i => (e.symm i).val, ?_⟩⟩⟩
  intro x
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨h,hz⟩ := mem_iUnion.mp hz
  exact ⟨e ⟨z,h⟩, by simpa using hz⟩

variable {k : ℕ} (d : Data.{u} k)

def atlas : ComplexAtlas 2 k X.{u} where
  chart i := C (d.p i)
  covers := d.cov
  holomorphic i j x hx := by
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.congr_of_eventuallyEq _ (shift _ _ _ hx.2)
    fun_prop

def area (x y : V) : ℝ :=
  (x 0).re * (y 0).im - (x 0).im * (y 0).re +
  ((x 1).re * (y 1).im - (x 1).im * (y 1).re)

def omega2 : RealTwoForm 2 where
  toFun v := area (v 0) (v 1)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [area, Function.update] <;> ring
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [area, Function.update] <;> ring
  cont := by unfold area; fun_prop
  map_eq_zero_of_eq' := by
    intro v i j h ne
    fin_cases i <;> fin_cases j <;> simp_all [area] <;> ring

def K : KahlerForm (atlas d) where
  form _ _ := omega2
  smooth _ := contDiffOn_const
  compatible i j x _ hx v := by
    change omega2 v = omega2 (fun a =>
      fderiv ℝ (C.{u} (d.p j) ∘ (C (d.p i)).symm) x (v a))
    erw [(shift (d.p i) (d.p j) x hx).fderiv_eq,
      (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x).add_const _).fderiv]
    rfl
  closed _ x _ := by simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  invariant i x hx v := by
    change area (Complex.I • v 0) (Complex.I • v 1) = area (v 0) (v 1)
    simp [area]
    ring
  positive i x hx v hv := by
    change 0 < area v (Complex.I • v)
    simp [area]
    by_contra! h
    apply hv
    have H (a : Fin 2) : (v a).re = 0 ∧ (v a).im = 0 := by
      fin_cases a <;> simp <;> constructor <;>
        nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im]
    exact funext fun a => Complex.ext (H a).1 (H a).2

def cover : BundleCover (atlas d) k where
  opens i := (C (d.p i)).source
  isOpen_opens _ := (C _).open_source
  covers := d.cov
  parent := id
  subordinate _ := Subset.rfl

open Complex
abbrev M := FrameMatrix 1
def mat (x : ℂ) : M := x • (1 : M)
lemma mat_apply (x : ℂ) (i j : Fin 1) : mat x i j = x := by
  fin_cases i
  fin_cases j
  simp [mat]

def pot (a : ℝ) (z : V) := a * ((z 0).re ^ 2 + (z 1).re ^ 2)
def met (a : ℝ) (z : V) := mat ↑(Real.exp (pot a z))

def phase (a : ℝ) (z w : V) : ℂ :=
  a * (((z 0).re - (w 0).re : ℂ) * z 0 - ((z 0).re - (w 0).re : ℂ)^2 / 2 +
      (((z 1).re - (w 1).re : ℂ) * z 1 - ((z 1).re - (w 1).re : ℂ)^2 / 2))

lemma compat (a : ℝ) (z w : V) :
    met a z = (mat (exp (phase a z w))).conjTranspose * met a w * mat (exp (phase a z w)) := by
  ext i j : 2
  simp only [met, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, mat_apply,
    star_def, ofReal_exp, ← exp_conj, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp only [add_re,add_im,conj_re,conj_im] <;> simp [sq,pot, phase]
  ring

lemma integral_diff {x y : ℝ} (h : (x : T) = ↑y) : ∃ n : ℤ, (n : ℝ) = x-y := by
  simpa using (AddCircle.coe_eq_zero_iff 1 (x := x-y)).mp (by rw [AddCircle.coe_sub, h, sub_self])

def coef (n : ℤ) := (n : ℝ) * (2*Real.pi)
lemma coc (n : ℤ) (x y z : V) (h : q.{u} x = q y) (h' : q.{u} y = q z) :
    mat (exp (phase (coef n) y z)) * mat (exp (phase (coef n) x y)) =
    mat (exp (phase (coef n) x z)) := by
  obtain ⟨a,ha⟩ := integral_diff (congrArg (fun t => (t.down 0).2) h)
  obtain ⟨b,hb⟩ := integral_diff (congrArg (fun t => (t.down 1).2) h)
  obtain ⟨c,hc⟩ := integral_diff (congrArg (fun t => (t.down 0).1) h')
  obtain ⟨e,he⟩ := integral_diff (congrArg (fun t => (t.down 1).1) h')
  ext i j : 2
  simp only [Matrix.mul_apply, Fin.sum_univ_one, mat_apply, ← Complex.exp_add]
  apply exp_eq_exp_iff_exp_sub_eq_one.mpr
  apply exp_eq_one_iff.mpr
  refine ⟨-n * (a*c + b*e), ?_⟩
  apply Complex.ext <;> simp [sq,phase,coef,ha,hb,hc,he] <;> ring

lemma phDiff (a : ℝ) (x w : V) :
    Differentiable ℂ (fun y : V => mat (exp (phase a y (y-x+w)))) := by
  have H (y : V) (i : Fin 2) :
      ((y i).re : ℂ) - ↑(((y-x+w) i).re) = ((x i).re : ℂ) - (w i).re := by
    simp
    ring
  simp only [phase,H,mat]
  fun_prop

def E (n : ℤ) : HermitianBundle (atlas d) 1 k where
  cover := cover d
  changeFrame _ j z := mat (exp (phase (coef n) z (C.{u} (d.p j) (q z))))
  holomorphic i j x hx := by
    apply DifferentiableAt.differentiableWithinAt
    apply (phDiff (coef n) x (C.{u} (d.p j) (q x)) x).congr_of_eventuallyEq
    filter_upwards [shift (d.p i) (d.p j) x hx.2.2] with y hy
    change C.{u} (d.p j) (q y) = _ at hy
    rw [hy]
  identity i x hx := by
    have h : q (C.{u} (d.p i) x) = x := (C _).left_inv hx
    dsimp [BundleCover.chart,cover,atlas]
    rw [h]
    simp [phase,mat]
  cocycle i j l x hi hj hl := by
    have h (t) (ht : x ∈ (cover d).opens t) : q (C.{u} (d.p t) x) = x := (C _).left_inv ht
    dsimp [BundleCover.chart,cover,atlas]
    rw [h j hj, h i hi]
    exact coc n _ _ _ ((h i hi).trans (h j hj).symm) ((h j hj).trans (h l hl).symm)
  metric _ := met (coef n)
  smooth _ := by
    apply ContDiff.contDiffOn
    unfold met mat pot
    change ContDiff ℝ ∞ (fun z : V => ofRealCLM (Real.exp (coef n * ((reCLM (z 0))^2 + (reCLM (z 1))^2))) • (1 : M))
    fun_prop
  positive i z hz := by
    unfold met
    have hp : (0 : ℂ) < ↑(Real.exp (pot (coef n) z)) := by exact_mod_cast Real.exp_pos _
    have hm (r : ℂ) : mat r = Matrix.diagonal (fun _ => r) := by
      ext i j : 2
      fin_cases i
      fin_cases j
      simp [mat_apply]
    rw [hm]
    exact Matrix.PosDef.diagonal (fun _ => hp)
  compatible i j x hi hj := by
    have h : q (C.{u} (d.p i) x) = x := (C _).left_inv hi
    dsimp [BundleCover.chart,cover,atlas]
    rw [h]
    exact compat _ _ _

lemma dm (a : ℝ) (z v : V) :
    fderiv ℝ (met a) z v = mat ((Real.exp (pot a z) : ℂ) *
      ↑(a * (2 * (z 0).re * (v 0).re + 2 * (z 1).re * (v 1).re))) := by
  have H (i : Fin 2) := reCLM.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) i z)
  have D := (((H 0).pow 2).add ((H 1).pow 2)).const_mul a
  have F := (ofRealCLM.hasFDerivAt.comp z D.exp).smul_const (1 : M)
  unfold met mat
  erw [F.fderiv, ContinuousLinearMap.smulRight_apply]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_eq_mul]
  simp [pot]

def lin (a : ℝ) (z v : V) : ℂ :=
  a * (((z 0).re : ℂ) * v 0 + ((z 1).re : ℂ) * v 1)

lemma connection (a : ℝ) (z v : V) :
    chernConnection (met a) z v = mat (lin a z v) := by
  have hn : (Real.exp (pot a z) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero _
  have hi : (met a z)⁻¹ = mat (Real.exp (pot a z) : ℂ)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [met,mat,smul_smul]
  unfold chernConnection
  rw [hi,dm,dm]
  ext i j : 2
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, Matrix.sub_apply,
    mat_apply, smul_eq_mul]
  rw [inv_mul_eq_iff_eq_mul₀ hn]
  apply Complex.ext <;> simp [lin, -ofReal_exp] <;> ring

lemma dc (a : ℝ) (z v w : V) :
    fderiv ℝ (fun y => chernConnection (met a) y w) z v = mat (lin a v w) := by
  have H (i : Fin 2) := (ofRealCLM.hasFDerivAt.comp z
    (reCLM.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) i z))).mul_const (w i)
  have F := (((H 0).add (H 1)).const_mul (a : ℂ)).smul_const (1 : M)
  simp only [connection,lin,mat]
  erw [F.fderiv, ContinuousLinearMap.smulRight_apply]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_eq_mul]
  simp [mul_comm]

lemma curv (a : ℝ) (z v w : V) :
    chernCurvature (met a) z v w = mat (↑(a * area v w) * I) := by
  unfold chernCurvature
  dsimp only
  rw [dc,dc,connection,connection]
  ext i j : 2
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.sub_apply, Matrix.add_apply, mat_apply,
    add_sub_cancel_right, mul_comm (lin a z w) (lin a z v)]
  apply Complex.ext <;> simp [lin,area] <;> ring

abbrev P := Equiv.Perm (Fin 4)
def A (i j : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
  else if (j = 0 ∧ i = 1) ∨ (j = 2 ∧ i = 3) then -1 else 0

def sg (f : Fin 4 → Fin 4) : ℤˣ :=
  ∏ j, ∏ i ∈ Finset.Iio j, if f i < f j then 1 else -1

def term (s : P) : ℤ :=
  (Equiv.Perm.sign s : ℤ) * A (s 0) (s 1) * A (s 2) (s 3)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
lemma good (s : P) : 0 ≤ term s := by
  have H : ∀ a b c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d →
      0 ≤ (sg ![a,b,c,d] : ℤ) * A a b * A c d := by decide +kernel
  have h : ![s 0, s 1, s 2, s 3] = ⇑s := by funext i; fin_cases i <;> rfl
  have t := H (s 0) (s 1) (s 2) (s 3) (by simp)
  rw [h] at t
  unfold term
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  exact t

lemma ar (i j : Fin 4) :
    area (realCoordinateVector (n := 2) i) (realCoordinateVector j) = ↑(A i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [area, realCoordinateVector, complexOfRealCoordinates, Pi.single_apply, A, Fin.ext_iff]

def total : ℝ := ∑ s : P, (term s : ℝ)

lemma total_pos : 0 < total := by
  apply Finset.sum_pos'
  · intro s _
    exact_mod_cast good s
  · exact ⟨1, Finset.mem_univ _, by norm_num [term,A]⟩

lemma wedge (a : ℝ) (z : V) (om : RealTwoForm 2) :
    traceWedgeCoefficient (n := 2) (by decide) om (chernCurvature (met a) z) =
    total * (-a^2) / 4 := by
  unfold traceWedgeCoefficient total
  rw [Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    have hp (i : Fin 2) : ¬ 2 ≤ i.val := by omega
    simp only [hp, if_false, Finset.prod_const_one, mul_one, curv, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply, mat_apply, ar, term]
    change (↑(Equiv.Perm.sign s : ℤ) : ℝ) *
      ((↑(a * ↑(A (s 0) (s 1))) * I) * (↑(a * ↑(A (s 2) (s 3))) * I)).re = _
    simp
    ring
  · norm_num

abbrev R4 := Fin (2*2) → ℝ
def rc (z : V) : R4 := ![(z 0).re, (z 0).im, (z 1).re, (z 1).im]

lemma vol (z : V) : 0 < volume.real (complexOfRealCoordinates ⁻¹' B z) := by
  let S := complexOfRealCoordinates ⁻¹' B z
  have inv : complexOfRealCoordinates (n := 2) (rc z) = z := by
    funext i
    fin_cases i <;> rfl
  have ho : IsOpen S := by
    apply Metric.isOpen_ball.preimage
    unfold complexOfRealCoordinates
    apply continuous_pi
    intro i
    change Continuous (fun x : R4 => Complex.equivRealProdCLM.symm
      (x ⟨2*i.val, by omega⟩, x ⟨2*i.val+1, by omega⟩))
    fun_prop
  have hs : S.Nonempty := ⟨rc z, by
    change complexOfRealCoordinates (rc z) ∈ B z
    rw [inv]
    exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1/3)⟩
  have hb : S ⊆ Metric.closedBall (rc z) (1/3) := by
    intro x hx
    have H (i : Fin 2) := (dist_le_pi_dist (complexOfRealCoordinates x) z i).trans_lt
      (Metric.mem_ball.mp hx)
    simp only [dist_eq_norm] at H
    have h (i : Fin 2) := (Complex.abs_re_le_norm _).trans (H i).le
    have g (i : Fin 2) := (Complex.abs_im_le_norm _).trans (H i).le
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/3)]
    intro i
    rw [Real.dist_eq]
    fin_cases i
    · exact h 0
    · exact g 0
    · exact h 1
    · exact g 1
  exact ENNReal.toReal_pos (ho.measure_ne_zero volume hs)
    ((measure_mono hb).trans_lt measure_closedBall_lt_top).ne

def piece (i : Fin k) : Set R4 := complexOfRealCoordinates ⁻¹'
    ((C.{u} (d.p i)).target ∩ q.{u} ⁻¹' {x | x ∈ (cover d).opens i ∧
      ∀ j < i, x ∉ (cover d).opens j})

lemma firstVol [NeZero k] : 0 < volume.real (piece d 0) := by
  have he : piece d 0 = complexOfRealCoordinates ⁻¹' B (d.p 0) := by
    ext x
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, (C.{u} (d.p 0)).map_target h, fun j hj => False.elim (Fin.not_lt_zero j hj)⟩
  rw [he]
  exact vol _

lemma value (n : ℤ) :
    curvatureIntegral (by decide) (K d) (E d n) =
    ∑ i : Fin k, volume.real (piece d i) * (total * (-(coef n)^2) / 4) := by
  unfold curvatureIntegral
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x in piece d i, traceWedgeCoefficient (by decide) omega2
    (chernCurvature (met (coef n)) (complexOfRealCoordinates x))) = _
  simp_rw [wedge, setIntegral_const, smul_eq_mul]

lemma negValue [NeZero k] : curvatureIntegral (by decide) (K d) (E d 1) < 0 := by
  rw [value]
  have h : total * (-(coef 1)^2) / 4 < 0 := by
    have := total_pos
    unfold coef
    apply div_neg_of_neg_of_pos _ (by norm_num)
    exact mul_neg_of_pos_of_neg total_pos (neg_neg_of_pos (by positivity))
  exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg h.le)
    ⟨0, Finset.mem_univ _, mul_neg_of_pos_of_neg (firstVol d) h⟩

lemma zeroValue : curvatureIntegral (by decide) (K d) (E d 0) = 0 := by
  simp [value,coef]

end Flat

open Flat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412100.main) := by
  intro H
  obtain ⟨k, ⟨d⟩⟩ := existsData
  obtain ⟨i, _⟩ := d.cov (q 0)
  let _ : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  obtain ⟨s, hs⟩ := H 2 (by decide) X k (atlas d) (K d)
  have he := (hs 1 k (E d 1)).trans (hs 1 k (E d 0)).symm
  rw [zeroValue, sign_zero] at he
  exact (negValue d).ne (sign_eq_zero_iff.mp he)
