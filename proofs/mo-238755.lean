import OMAStatements.S_mo_238755

namespace OMA.CE

open MeasureTheory Metric
open scoped ContDiff

noncomputable def q (u : ℝ) : ℝ := -(Real.smoothTransition (32 * u - 1) * Real.sqrt u)

lemma q_contDiff : ContDiff ℝ ∞ q := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge 0 u with hu | hu
  · unfold q
    apply ContDiffAt.neg
    apply ContDiffAt.mul
    · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt
    · exact Real.contDiffAt_sqrt hu.ne'
  · have : q =ᶠ[nhds u] fun _ => 0 := by
      have : Set.Iio (1/32 : ℝ) ∈ nhds u := Iio_mem_nhds (by linarith)
      filter_upwards [this] with v hv
      simp only [Set.mem_Iio] at hv
      unfold q
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
    exact (contDiffAt_const).congr_of_eventuallyEq this

lemma q_eq (u : ℝ) (h : 1/16 ≤ u) : q u = -Real.sqrt u := by
  unfold q
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  simp

noncomputable def φ (z : ℝ) : ℝ := z + q (z ^ 2)

lemma φ_contDiff : ContDiff ℝ ∞ φ := by
  unfold φ
  exact contDiff_id.add (q_contDiff.comp (by fun_prop))

lemma φ_zero (z : ℝ) (h1 : 1/4 < z) (h2 : z < 1/2) : φ z = 0 := by
  unfold φ
  rw [q_eq _ (by nlinarith), Real.sqrt_sq (by linarith)]
  ring

lemma deriv_φ_zero (z : ℝ) (h1 : 1/4 < z) (h2 : z < 1/2) : deriv φ z = 0 := by
  have : φ =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds h1 h2] with v hv
    exact φ_zero v hv.1 hv.2
  rw [this.deriv_eq]
  simp

noncomputable def a (z : ℝ) : ℝ := -(deriv (deriv φ) z) / 2

lemma dφ_contDiff : ContDiff ℝ ∞ (deriv φ) := φ_contDiff.iterate_deriv 1

lemma ddφ_contDiff : ContDiff ℝ ∞ (deriv (deriv φ)) := φ_contDiff.iterate_deriv 2

lemma a_contDiff : ContDiff ℝ ∞ a := by
  unfold a
  exact (ddφ_contDiff.neg).div_const _


abbrev E3 := OMA.S_mo_238755.E 3

lemma line (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E3 → F) (x v : E3)
    (hu : DifferentiableAt ℝ u x) : fderiv ℝ u x v = deriv (fun t : ℝ => u (x + t • v)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt u (fderiv ℝ u x) (x + (0:ℝ) • v) := by simpa using hu.hasFDerivAt
  exact ((h2.comp_hasDerivAt (0:ℝ) h1).deriv).symm

lemma diff_coord (i : Fin 3) : Differentiable ℝ (fun y : E3 => y i) := by fun_prop

lemma cd_coord (i : Fin 3) : ContDiff ℝ ∞ (fun y : E3 => y i) := by fun_prop

noncomputable def e2 : E3 := EuclideanSpace.single (2 : Fin 3) (1:ℝ)

noncomputable def w (y : E3) : E3 := y + (y 0 * y 1 + φ (y 2) - y 2) • e2

lemma w_apply (y : E3) : w y 0 = y 0 ∧ w y 1 = y 1 ∧ w y 2 = y 0 * y 1 + φ (y 2) := by
  simp [w, e2]

open OMA.S_mo_238755 in
lemma pd_coord (i j : Fin 3) (x : E3) :
    partialDeriv i (fun y : E3 => y j) x = if j = i then 1 else 0 := by
  unfold partialDeriv
  have : (fun y : E3 => y j) = fun y => (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) y := rfl
  rw [this, ContinuousLinearMap.fderiv]
  simp

open OMA.S_mo_238755 in
lemma pd_comp2 (i : Fin 3) (G : ℝ → ℝ) (hG : Differentiable ℝ G) (x : E3) :
    partialDeriv i (fun y : E3 => G (y 2)) x = if (2:Fin 3) = i then deriv G (x 2) else 0 := by
  unfold partialDeriv
  have h1 : HasFDerivAt (fun y : E3 => y 2) (EuclideanSpace.proj (2:Fin 3) : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (2:Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 := (hG (x 2)).hasDerivAt.comp_hasFDerivAt x h1
  rw [show (fun y : E3 => G (y 2)) = G ∘ fun y : E3 => y 2 from rfl, h2.fderiv]
  simp

open OMA.S_mo_238755 in
lemma pd_add (i : Fin 3) (u v : E3 → ℝ) (x : E3) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (fun y => u y + v y) x = partialDeriv i u x + partialDeriv i v x := by
  unfold partialDeriv
  rw [show (fun y => u y + v y) = u + v from rfl, (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]
  rfl

open OMA.S_mo_238755 in
lemma pd_mul (i : Fin 3) (u v : E3 → ℝ) (x : E3) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (fun y => u y * v y) x = u x * partialDeriv i v x + v x * partialDeriv i u x := by
  unfold partialDeriv
  rw [show (fun y => u y * v y) = u * v from rfl, (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp

open OMA.S_mo_238755 in
lemma pd_comp2' (i : Fin 3) (u : E3 → ℝ) (G : ℝ → ℝ) (hG : Differentiable ℝ G) (hu : ∀ y, u y = G (y 2)) (x : E3) :
    partialDeriv i u x = if (2:Fin 3) = i then deriv G (x 2) else 0 := by
  rw [show u = fun y => G (y 2) from funext hu]; exact pd_comp2 i G hG x

open OMA.S_mo_238755 in
lemma pdU2 (j : Fin 3) (y : E3) : partialDeriv j (fun y : E3 => y 0 * y 1 + φ (y 2)) y =
    if j = 0 then y 1 else if j = 1 then y 0 else deriv φ (y 2) := by
  have hφ : Differentiable ℝ φ := φ_contDiff.differentiable (by simp)
  rw [pd_add j _ _ y (by fun_prop) (by fun_prop),
    pd_mul j _ _ y (by fun_prop) (by fun_prop), pd_coord, pd_coord, pd_comp2 _ _ hφ]
  fin_cases j <;> simp

open OMA.S_mo_238755 in
@[simp] lemma pd_const (i : Fin 3) (c : ℝ) (x : E3) : partialDeriv i (fun _ : E3 => c) x = 0 := by
  simp [partialDeriv]

def gM (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1 + t^2, -t, 0; -t, 1, 0; 0, 0, 1]
def Hm (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, t, 0; t, 1 + t^2, 0; 0, 0, 1]

noncomputable def gg : Fin 3 → Fin 3 → E3 → ℝ := fun i j y => gM (a (y 2)) i j

open OMA.S_mo_238755 in
lemma mm (y : E3) : metricMatrix gg y = gM (a (y 2)) := by
  ext i j; rfl

lemma det_gM (t : ℝ) : (gM t).det = 1 := by
  simp [Matrix.det_fin_three, gM]; ring

lemma inv_gM (t : ℝ) : (gM t)⁻¹ = Hm t := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gM, Hm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma posDef_gM (t : ℝ) : (gM t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gM]
  · intro x hx
    simp [gM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    by_contra hc
    apply hx
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (t * x 0 - x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by
      rw [h0] at hc; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      rw [h0, h1] at hc; nlinarith [sq_nonneg (x 2)]
    ext i; fin_cases i <;> simp [h0, h1, h2]

lemma a_diff : Differentiable ℝ a := a_contDiff.differentiable (by simp)
lemma φ_diff : Differentiable ℝ φ := φ_contDiff.differentiable (by simp)
lemma dφ_diff : Differentiable ℝ (deriv φ) := dφ_contDiff.differentiable (by simp)

open OMA.S_mo_238755 in
lemma harm (x : E3) (k : Fin 3) : scaledLaplaceBeltrami gg (fun y => w y k) x = 0 := by
  unfold scaledLaplaceBeltrami
  simp only [mm, det_gM, inv_gM, Real.sqrt_one, one_mul]
  have ha := a_diff
  have hφ := φ_diff
  have hdφ := dφ_diff
  fin_cases k
  · have : (fun y => w y 0) = fun y : E3 => y 0 := funext fun y => (w_apply y).1
    simp only [Fin.zero_eta, Fin.isValue, this, pd_coord]
    simp [Fin.sum_univ_three, Hm, pd_comp2 _ _ ha]
  · have : (fun y => w y 1) = fun y : E3 => y 1 := funext fun y => (w_apply y).2.1
    simp only [Fin.mk_one, Fin.isValue, this, pd_coord]
    simp [Fin.sum_univ_three, Hm, pd_comp2 _ _ ha]
    rw [pd_comp2' 1 _ (fun t => 1 + a t ^ 2) (by fun_prop) (fun y => rfl)]
    simp
  · have : (fun y => w y 2) = fun y : E3 => y 0 * y 1 + φ (y 2) := funext fun y => (w_apply y).2.2
    simp only [Fin.reduceFinMk, Fin.isValue, this]
    simp only [pdU2]
    simp [Fin.sum_univ_three, Hm]
    rw [pd_add 0 _ _ x, pd_mul 0 _ _ x, pd_add 1 _ _ x, pd_mul 1 _ _ x, pd_mul 1 _ _ x,
      pd_coord, pd_coord, pd_coord, pd_coord, pd_comp2 _ _ ha, pd_comp2 _ _ ha, pd_comp2 _ _ hdφ,
      pd_comp2' 1 _ (fun t => 1 + a t ^ 2) (by fun_prop) (fun y => rfl)]
    · simp [a]
    all_goals fun_prop

lemma hasFDeriv_shear (k : E3 → ℝ) (y : E3) (hk : DifferentiableAt ℝ k y) :
    HasFDerivAt (fun y => y + k y • e2) (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ k y).smulRight e2) y :=
  (hasFDerivAt_id y).add (hk.hasFDerivAt.smul_const e2)

lemma det_shear (L : E3 →L[ℝ] ℝ) :
    LinearMap.det (((ContinuousLinearMap.id ℝ E3 + L.smulRight e2) : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
      = 1 + L e2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  rw [Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, e2]


noncomputable def kw (y : E3) : ℝ := y 0 * y 1 + φ (y 2) - y 2
noncomputable def kf (y : E3) : ℝ := y 0 * y 1 + q (1 - y 0 ^ 2 - y 1 ^ 2)
noncomputable def f (y : E3) : E3 := y + kf y • e2

lemma kw_cd : ContDiff ℝ ∞ kw := by
  have := φ_contDiff
  unfold kw; fun_prop

lemma kf_cd : ContDiff ℝ ∞ kf := by
  have := q_contDiff
  unfold kf; fun_prop

lemma w_cd : ContDiff ℝ ∞ w := by
  have := kw_cd
  show ContDiff ℝ ∞ (fun y => y + kw y • e2)
  fun_prop

lemma f_cd : ContDiff ℝ ∞ f := by
  have := kf_cd
  unfold f; fun_prop

lemma kw_e2 (y : E3) : fderiv ℝ kw y e2 = deriv φ (y 2) - 1 := by
  have h := pd_add 2 (fun y : E3 => y 0 * y 1 + φ (y 2)) (fun y => - y 2) y
    (by have := φ_diff; fun_prop) (by fun_prop)
  have e : kw = fun y : E3 => (y 0 * y 1 + φ (y 2)) + - y 2 := by
    funext y; unfold kw; ring
  rw [e]
  have h2 : OMA.S_mo_238755.partialDeriv 2 (fun y : E3 => - y 2) y = -1 := by
    rw [pd_comp2' 2 _ (fun t => -t) (by fun_prop) (fun y => rfl)]
    simp
  unfold OMA.S_mo_238755.partialDeriv at h h2
  unfold e2
  rw [h, h2]
  have := pdU2 2 y
  unfold OMA.S_mo_238755.partialDeriv at this
  rw [this]; simp; ring

lemma kf_e2 (y : E3) : fderiv ℝ kf y e2 = 0 := by
  rw [line ℝ kf y e2 (kf_cd.differentiable (by simp) y)]
  have : (fun t : ℝ => kf (y + t • e2)) = fun _ => kf y := by
    funext t; simp [kf, e2]
  rw [this]; simp

lemma sphere_eq (y : E3) (hy : y ∈ sphere (0:E3) 1) : w y = f y := by
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [mem_sphere_zero_iff_norm.mp hy] at h
  simp [Fin.sum_univ_three] at h
  show y + kw y • e2 = y + kf y • e2
  congr 2
  unfold kw kf φ
  rw [show 1 - y 0 ^ 2 - y 1 ^ 2 = y 2 ^ 2 by linarith]
  ring

lemma det_w (y : E3) (h1 : 1/4 < y 2) (h2 : y 2 < 1/2) :
    LinearMap.det ((fderiv ℝ w y : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = 0 := by
  rw [show w = fun y => y + kw y • e2 from rfl, (hasFDeriv_shear kw y (kw_cd.differentiable (by simp) y)).fderiv, det_shear, kw_e2,
    deriv_φ_zero _ h1 h2]
  ring

lemma det_f (y : E3) :
    0 < LinearMap.det ((fderiv ℝ f y : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
  rw [show f = fun y => y + kf y • e2 from rfl, (hasFDeriv_shear kf y (kf_cd.differentiable (by simp) y)).fderiv, det_shear, kf_e2]
  norm_num

lemma gg_cd (i j : Fin 3) : ContDiff ℝ ∞ (gg i j) := by
  have := a_contDiff
  fin_cases i <;> fin_cases j <;> (show ContDiff ℝ ∞ (fun y : E3 => gM (a (y 2)) _ _); simp [gM]; try fun_prop)

lemma gg_symm (i j : Fin 3) (x : E3) : gg i j x = gg j i x := by
  fin_cases i <;> fin_cases j <;> simp [gg, gM]

end OMA.CE

open OMA.CE Metric MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238755.main) := by
  intro h
  have H := h 3 gg f w gg_cd gg_symm (fun x _ => by rw [mm]; exact posDef_gM _) f_cd
    (fun x _ => det_f x) w_cd.continuous.continuousOn (by simpa using contDiffOn_infty.mp (w_cd.contDiffOn (s := ball (0:E3) 1)) 2)
    (fun x _ k => harm x k) (fun x hx => sphere_eq x hx)
  set c : E3 := EuclideanSpace.single 2 (3/8 : ℝ)
  have hsub : ball c (1/16) ⊆ {x : E3 | x ∈ ball (0 : E3) 1 ∧
      LinearMap.det ((fderiv ℝ w x : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = 0} := by
    intro y hy
    rw [mem_ball] at hy
    have hc : ‖c‖ = 3/8 := by simp [c]
    have h2 : |y 2 - 3/8| < 1/16 := by
      have := PiLp.norm_apply_le (y - c) 2
      have e : (y - c) 2 = y 2 - 3/8 := by simp [c]
      rw [e] at this
      rw [dist_eq_norm] at hy
      rw [← Real.norm_eq_abs]; linarith
    rw [abs_lt] at h2
    refine ⟨?_, det_w y (by linarith) (by linarith)⟩
    rw [mem_ball, dist_zero_right]
    have := norm_le_norm_add_norm_sub' y c
    rw [dist_eq_norm] at hy
    linarith
  have hpos := measure_ball_pos (volume : Measure E3) c (by norm_num : (0:ℝ) < 1/16)
  exact hpos.ne' (le_antisymm (H ▸ measure_mono hsub) bot_le)
