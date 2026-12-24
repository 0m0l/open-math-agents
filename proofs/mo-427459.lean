import OMAStatements.S_mo_427459
import Mathlib
-- Credit: @pankajarm

open Complex
open Real (pi pi_pos)

namespace Q

lemma lap_rot (u : ℂ → ℝ) (z e : ℂ) (he : ‖e‖ = 1) :
    Laplacian.laplacian u z = fderiv ℝ (fderiv ℝ u) z e e + fderiv ℝ (fderiv ℝ u) z (I * e) (I * e) := by
  have hc : e ∈ Submonoid.unitSphere ℂ := by
    show e ∈ Metric.sphere (0:ℂ) 1
    simpa using he
  let a : Circle := ⟨e, hc⟩
  have h1 : rotation a 1 = e := by rw [rotation_apply]; simp [a]
  have h2 : rotation a I = I * e := by rw [rotation_apply]; simp [a, mul_comm]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (Complex.orthonormalBasisOneI.map (rotation a))]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, OrthonormalBasis.map_apply]
  simp [h1, h2]

noncomputable def E (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I

lemma E_exp (θ : ℝ) : E θ = Complex.exp (θ * I) := by
  rw [Complex.exp_mul_I, E, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma E_norm (θ : ℝ) : ‖E θ‖ = 1 := by
  rw [E_exp, Complex.norm_exp_ofReal_mul_I]

lemma E_deriv (θ : ℝ) : HasDerivAt E (I * E θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const I
  have h3 : E = fun x => (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := rfl
  rw [h3]
  refine (h1.add h2).congr_deriv ?_
  rw [Complex.ofReal_neg]
  linear_combination (-(↑(Real.sin θ) : ℂ)) * I_sq

lemma E_pi : E Real.pi = E (-Real.pi) := by simp [E]

lemma lin_ofReal (L : ℂ →L[ℝ] ℝ) (r : ℝ) (w : ℂ) : L ((r : ℂ) * w) = r * L w := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

lemma bil_ofReal (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℝ) (w v : ℂ) :
    L ((r : ℂ) * w) v = r * L w v := by
  rw [← Complex.real_smul, map_smul]; rfl

lemma bil_ofReal' (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℝ) (w v : ℂ) :
    L w ((r : ℂ) * v) = r * L w v := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

lemma dcomp {u : ℂ → ℝ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ} (hu : DifferentiableAt ℝ u (γ t))
    (hγ : HasDerivAt γ γ' t) : HasDerivAt (fun s => u (γ s)) (fderiv ℝ u (γ t) γ') t :=
  hu.hasFDerivAt.comp_hasDerivAt t hγ

lemma dcomp2 {u : ℂ → ℝ} {γ c : ℝ → ℂ} {γ' c' : ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) (γ t))
    (hγ : HasDerivAt γ γ' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => fderiv ℝ u (γ s) (c s))
      (fderiv ℝ (fderiv ℝ u) (γ t) γ' (c t) + fderiv ℝ u (γ t) c') t :=
  (hu.hasFDerivAt.comp_hasDerivAt t hγ).clm_apply hc


lemma rad_curve (θ s : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * E θ) (E θ) s := by
  have := ((hasDerivAt_id s).ofReal_comp).mul_const (E θ)
  simpa using this

lemma ang_curve (r φ : ℝ) : HasDerivAt (fun φ : ℝ => (r : ℂ) * E φ) ((r : ℂ) * (I * E φ)) φ :=
  (E_deriv φ).const_mul _

variable (u : ℂ → ℝ)

noncomputable def Gr (r θ : ℝ) : ℝ := 2 * u (r * E θ) * fderiv ℝ u (r * E θ) (E θ)
noncomputable def Grr (r θ : ℝ) : ℝ :=
  2 * (fderiv ℝ u (r * E θ) (E θ)) ^ 2 + 2 * u (r * E θ) * fderiv ℝ (fderiv ℝ u) (r * E θ) (E θ) (E θ)
noncomputable def Gt (r θ : ℝ) : ℝ := 2 * u (r * E θ) * fderiv ℝ u (r * E θ) (r * (I * E θ))
noncomputable def Gtt (r θ : ℝ) : ℝ :=
  2 * (fderiv ℝ u (r * E θ) (r * (I * E θ))) ^ 2 + 2 * u (r * E θ) *
    (fderiv ℝ (fderiv ℝ u) (r * E θ) (r * (I * E θ)) (r * (I * E θ)) +
      fderiv ℝ u (r * E θ) (r * (I * (I * E θ))))

variable {u}

lemma hV_r {r θ : ℝ} (h1 : DifferentiableAt ℝ u (r * E θ)) :
    HasDerivAt (fun s : ℝ => u (s * E θ) ^ 2) (Gr u r θ) r := by
  have := (dcomp (γ := fun s : ℝ => (s : ℂ) * E θ) h1 (rad_curve θ r)).pow 2
  refine this.congr_deriv ?_
  simp only [Gr, Grr, Gt, Gtt, map_zero]; ring

lemma hGr_r {r θ : ℝ} (h1 : DifferentiableAt ℝ u (r * E θ))
    (h2 : DifferentiableAt ℝ (fderiv ℝ u) (r * E θ)) :
    HasDerivAt (fun s : ℝ => Gr u s θ) (Grr u r θ) r := by
  have a := dcomp (γ := fun s : ℝ => (s : ℂ) * E θ) h1 (rad_curve θ r)
  have b := dcomp2 (γ := fun s : ℝ => (s : ℂ) * E θ) (c := fun _ => E θ) h2 (rad_curve θ r)
    (hasDerivAt_const r (E θ))
  have := (a.const_mul 2).mul b
  refine this.congr_deriv ?_
  simp only [Gr, Grr, Gt, Gtt, map_zero]; ring

lemma hV_t {r θ : ℝ} (h1 : DifferentiableAt ℝ u (r * E θ)) :
    HasDerivAt (fun φ : ℝ => u (r * E φ) ^ 2) (Gt u r θ) θ := by
  have := (dcomp (γ := fun φ : ℝ => (r : ℂ) * E φ) h1 (ang_curve r θ)).pow 2
  refine this.congr_deriv ?_
  simp only [Gr, Grr, Gt, Gtt, map_zero]; ring

lemma hGt_t {r θ : ℝ} (h1 : DifferentiableAt ℝ u (r * E θ))
    (h2 : DifferentiableAt ℝ (fderiv ℝ u) (r * E θ)) :
    HasDerivAt (fun φ : ℝ => Gt u r φ) (Gtt u r θ) θ := by
  have a := dcomp (γ := fun φ : ℝ => (r : ℂ) * E φ) h1 (ang_curve r θ)
  have c : HasDerivAt (fun φ : ℝ => (r : ℂ) * (I * E φ)) ((r : ℂ) * (I * (I * E θ))) θ :=
    ((E_deriv θ).const_mul I).const_mul _
  have b := dcomp2 (γ := fun φ : ℝ => (r : ℂ) * E φ) h2 (ang_curve r θ) c
  have := (a.const_mul 2).mul b
  refine this.congr_deriv ?_
  simp only [Gr, Grr, Gt, Gtt, map_zero]; ring

lemma key_id (r θ : ℝ) :
    r ^ 2 * Grr u r θ + r * Gr u r θ + Gtt u r θ =
      2 * ((fderiv ℝ u (r * E θ) (E θ)) ^ 2 * r ^ 2 + (fderiv ℝ u (r * E θ) (r * (I * E θ))) ^ 2) +
      2 * r ^ 2 * (u (r * E θ) * Laplacian.laplacian u (r * E θ)) := by
  rw [lap_rot u (r * E θ) (E θ) (E_norm θ)]
  have e1 : (r : ℂ) * (I * (I * E θ)) = ((-r : ℝ) : ℂ) * E θ := by
    push_cast; ring_nf; rw [I_sq]; ring
  simp only [Grr, Gr, Gtt, e1, bil_ofReal, bil_ofReal', lin_ofReal]
  ring
lemma cont_slice {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) {p : ℝ × ℝ | |p.1| < 1})
    {x : ℝ} (hx : |x| < 1) : Continuous (fun θ => F x θ) := by
  have : Continuous (fun θ : ℝ => ((x, θ) : ℝ × ℝ)) := by continuity
  exact hF.comp_continuous this (fun θ => hx)

lemma deriv_under {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) {p : ℝ × ℝ | |p.1| < 1})
    (hF' : ContinuousOn (Function.uncurry F') {p : ℝ × ℝ | |p.1| < 1})
    (hd : ∀ r θ, |r| < 1 → HasDerivAt (fun s => F s θ) (F' r θ) r) {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun s => ∫ θ in (-pi)..pi, F s θ) (∫ θ in (-pi)..pi, F' r θ) r := by
  set δ := (1 - |r|) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hsub : ∀ x ∈ Metric.closedBall r δ, |x| < 1 := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have := abs_sub_abs_le_abs_sub x r
    linarith
  have hK : IsCompact (Metric.closedBall r δ ×ˢ Set.Icc (-pi) pi) :=
    (isCompact_closedBall r δ).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'.mono (fun p hp => hsub p.1 hp.1))
  have hball : Metric.ball r δ ∈ nhds r := Metric.ball_mem_nhds r hδpos
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) hball ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hball] with x hx
    exact (cont_slice hF (hsub x (Metric.ball_subset_closedBall hx))).aestronglyMeasurable
  · exact (cont_slice hF hr).intervalIntegrable _ _
  · exact (cont_slice hF' hr).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun θ hθ x hx => ?_)
    have hθ' : θ ∈ Set.Icc (-pi) pi := by
      rw [Set.uIoc_of_le (by linarith [pi_pos])] at hθ
      exact ⟨hθ.1.le, hθ.2⟩
    exact hC (x, θ) ⟨Metric.ball_subset_closedBall hx, hθ'⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun θ _ x hx => ?_)
    exact hd x θ (hsub x (Metric.ball_subset_closedBall hx))

end Q

namespace Q
open Complex
open Real (pi pi_pos)

lemma E_cont : Continuous E := by
  have : E = fun θ : ℝ => Complex.exp (θ * I) := funext E_exp
  rw [this]; fun_prop

lemma polar_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * E p.2) := by
  have := E_cont; fun_prop

lemma polar_maps : Set.MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * E p.2) {p : ℝ × ℝ | |p.1| < 1}
    (Metric.ball (0 : ℂ) 1) := by
  intro p hp
  simp only [Metric.mem_ball, dist_zero_right, norm_mul, E_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact hp

lemma polar_contOn {X : Type*} [TopologicalSpace X] {g : ℂ → X}
    (hg : ContinuousOn g (Metric.ball 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) * E p.2)) {p : ℝ × ℝ | |p.1| < 1} :=
  hg.comp polar_cont.continuousOn polar_maps

section
variable {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (Metric.ball 0 1))
include hu

lemma c0 : ContinuousOn u (Metric.ball 0 1) := hu.continuousOn
lemma c1 : ContinuousOn (fderiv ℝ u) (Metric.ball 0 1) :=
  hu.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
lemma c2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (Metric.ball 0 1) :=
  (hu.fderiv_of_isOpen (m := 1) Metric.isOpen_ball (by norm_num)).continuousOn_fderiv_of_isOpen
    Metric.isOpen_ball (by norm_num)
lemma d1 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : DifferentiableAt ℝ u z :=
  (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
lemma d2 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : DifferentiableAt ℝ (fderiv ℝ u) z :=
  ((hu.fderiv_of_isOpen (m := 1) Metric.isOpen_ball (by norm_num)).contDiffAt
    (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)

lemma cV : ContinuousOn (Function.uncurry fun (r θ : ℝ) => u (r * E θ) ^ 2) {p : ℝ × ℝ | |p.1| < 1} :=
  (polar_contOn (c0 hu)).pow 2

lemma cGr : ContinuousOn (Function.uncurry (Gr u)) {p : ℝ × ℝ | |p.1| < 1} := by
  have h1 := (polar_contOn (c1 hu)).clm_apply (E_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).continuousOn
  exact (continuousOn_const.mul (polar_contOn (c0 hu))).mul h1

lemma cGrr : ContinuousOn (Function.uncurry (Grr u)) {p : ℝ × ℝ | |p.1| < 1} := by
  have he := (E_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).continuousOn (s := {p : ℝ × ℝ | |p.1| < 1})
  have h1 := (polar_contOn (c1 hu)).clm_apply he
  have h2 := ((polar_contOn (c2 hu)).clm_apply he).clm_apply he
  exact (continuousOn_const.mul (h1.pow 2)).add ((continuousOn_const.mul (polar_contOn (c0 hu))).mul h2)

lemma cGt : ContinuousOn (Function.uncurry (Gt u)) {p : ℝ × ℝ | |p.1| < 1} := by
  have he : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * (I * E p.2)) {p : ℝ × ℝ | |p.1| < 1} := by
    have := E_cont; exact Continuous.continuousOn (by fun_prop)
  have h1 := (polar_contOn (c1 hu)).clm_apply he
  exact (continuousOn_const.mul (polar_contOn (c0 hu))).mul h1

lemma cGtt : ContinuousOn (Function.uncurry (Gtt u)) {p : ℝ × ℝ | |p.1| < 1} := by
  have he : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * (I * E p.2)) {p : ℝ × ℝ | |p.1| < 1} := by
    have := E_cont; exact Continuous.continuousOn (by fun_prop)
  have he2 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * (I * (I * E p.2))) {p : ℝ × ℝ | |p.1| < 1} := by
    have := E_cont; exact Continuous.continuousOn (by fun_prop)
  have h1 := (polar_contOn (c1 hu)).clm_apply he
  have h3 := (polar_contOn (c1 hu)).clm_apply he2
  have h2 := ((polar_contOn (c2 hu)).clm_apply he).clm_apply he
  exact (continuousOn_const.mul (h1.pow 2)).add
    ((continuousOn_const.mul (polar_contOn (c0 hu))).mul (h2.add h3))

end
end Q

namespace Q
open Complex
open Real (pi pi_pos)

noncomputable def Mf (u : ℂ → ℝ) (r : ℝ) : ℝ := ∫ θ in (-pi)..pi, u (r * E θ) ^ 2
noncomputable def M1 (u : ℂ → ℝ) (r : ℝ) : ℝ := ∫ θ in (-pi)..pi, Gr u r θ
noncomputable def M2 (u : ℂ → ℝ) (r : ℝ) : ℝ := ∫ θ in (-pi)..pi, Grr u r θ

lemma mem_ball_rE {r θ : ℝ} (hr : |r| < 1) : (r : ℂ) * E θ ∈ Metric.ball (0 : ℂ) 1 :=
  polar_maps (x := (r, θ)) hr

section
variable {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (Metric.ball 0 1))
include hu

lemma hasDeriv_M {r : ℝ} (hr : |r| < 1) : HasDerivAt (Mf u) (M1 u r) r :=
  deriv_under (cV hu) (cGr hu) (fun _ _ hr => hV_r (d1 hu (mem_ball_rE hr))) hr

lemma hasDeriv_M1 {r : ℝ} (hr : |r| < 1) : HasDerivAt (M1 u) (M2 u r) r :=
  deriv_under (cGr hu) (cGrr hu)
    (fun _ _ hr => hGr_r (d1 hu (mem_ball_rE hr)) (d2 hu (mem_ball_rE hr))) hr

lemma int_Gtt {r : ℝ} (hr : |r| < 1) : ∫ θ in (-pi)..pi, Gtt u r θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => Gt u r φ)
    (fun θ _ => hGt_t (d1 hu (mem_ball_rE hr)) (d2 hu (mem_ball_rE hr)))
    ((cont_slice (cGtt hu) hr).intervalIntegrable _ _)]
  simp [Gt, E_pi]

lemma comb_nonneg (hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u z * Laplacian.laplacian u z)
    {r : ℝ} (hr : |r| < 1) : 0 ≤ r ^ 2 * M2 u r + r * M1 u r := by
  have i1 := (cont_slice (cGrr hu) hr).intervalIntegrable (μ := MeasureTheory.volume) (-pi) pi
  have i2 := (cont_slice (cGr hu) hr).intervalIntegrable (μ := MeasureTheory.volume) (-pi) pi
  have i3 := (cont_slice (cGtt hu) hr).intervalIntegrable (μ := MeasureTheory.volume) (-pi) pi
  have : r ^ 2 * M2 u r + r * M1 u r =
      ∫ θ in (-pi)..pi, (r ^ 2 * Grr u r θ + r * Gr u r θ + Gtt u r θ) := by
    rw [intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) i3,
      intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), int_Gtt hu hr,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, M1, M2]
    ring
  rw [this]
  apply intervalIntegral.integral_nonneg (by linarith [pi_pos])
  intro θ _
  rw [key_id]
  have := hsub _ (mem_ball_rE (θ := θ) hr)
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) this)

lemma M1_nonneg (hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u z * Laplacian.laplacian u z)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 ≤ M1 u r := by
  have hab : ∀ x ∈ Set.Ico (0 : ℝ) 1, |x| < 1 := fun x hx => by
    rw [abs_of_nonneg hx.1]; exact hx.2
  have hg : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun s => s * M1 u s) (1 * M1 u x + x * M2 u x) x :=
    fun x hx => (hasDerivAt_id x).mul (hasDeriv_M1 hu (hab x hx))
  have hmono : MonotoneOn (fun s => s * M1 u s) (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 * M1 u x + x * M2 u x)
      (convex_Ico 0 1) (fun x hx => (hg x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ico] at hx
      exact (hg x (Set.Ioo_subset_Ico_self hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h := comb_nonneg hu hsub (hab x (Set.Ioo_subset_Ico_self hx))
      have hx0 : 0 < x := hx.1
      have : 0 ≤ x * (1 * M1 u x + x * M2 u x) := by nlinarith
      exact nonneg_of_mul_nonneg_right this hx0
  have := hmono ⟨le_refl 0, by norm_num⟩ ⟨hr0.le, hr1⟩ hr0.le
  simp only [zero_mul] at this
  exact nonneg_of_mul_nonneg_right this hr0

lemma M_mono (hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u z * Laplacian.laplacian u z) :
    MonotoneOn (Mf u) (Set.Ico 0 1) := by
  have hab : ∀ x ∈ Set.Ico (0 : ℝ) 1, |x| < 1 := fun x hx => by
    rw [abs_of_nonneg hx.1]; exact hx.2
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := M1 u)
    (convex_Ico 0 1) (fun x hx => (hasDeriv_M hu (hab x hx)).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ico] at hx
    exact (hasDeriv_M hu (hab x (Set.Ioo_subset_Ico_self hx))).hasDerivWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact M1_nonneg hu hsub hx.1 hx.2

end
end Q

namespace Q
open MeasureTheory Complex
open Real (pi pi_pos)

lemma div_inf {a : ℝ} (ha : a < 1) :
    ∫⁻ r in Set.Ioo a 1, ENNReal.ofReal ((1 - r)⁻¹) = ⊤ := by
  by_contra h
  have hlt : ∫⁻ r in Set.Ioo a 1, ENNReal.ofReal ((1 - r)⁻¹) < ⊤ := lt_top_iff_ne_top.2 h
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo a 1)] fun r : ℝ => (1 - r)⁻¹ := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
    intro r hr; simp only [Pi.zero_apply]; exact inv_nonneg.2 (by linarith [hr.2])
  have hI : IntegrableOn (fun r : ℝ => (1 - r)⁻¹) (Set.Ioo a 1) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 hlt⟩
  have hI2 : IntervalIntegrable (fun r : ℝ => (r - 1)⁻¹) volume a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    refine hI.neg.congr_fun (fun r _ => ?_) measurableSet_Ioo
    simp only [Pi.neg_apply]; rw [← inv_neg, neg_sub]
  rw [intervalIntegrable_sub_inv_iff] at hI2
  rcases hI2 with h1 | h1
  · linarith
  · exact h1 (Set.right_mem_uIcc)

lemma polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = (p.1 : ℂ) * E p.2 := by
  rw [Complex.polarCoord_symm_apply]; rfl

lemma Mf_pos {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hne : u z ≠ 0) : 0 < Mf u ‖z‖ := by
  have hr : |‖z‖| < 1 := by rw [abs_norm]; simpa using hz
  have hc := cont_slice (cV hu) hr
  unfold Mf
  apply intervalIntegral.integral_pos (by linarith [pi_pos]) hc.continuousOn
    (fun x _ => by positivity)
  refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  have : (‖z‖ : ℂ) * E (Complex.arg z) = z := by
    rw [E_exp]; exact Complex.norm_mul_exp_arg_mul_I z
  simp only [this]
  positivity

end Q

namespace Q
open MeasureTheory Complex
open Real (pi pi_pos)

lemma real_ineq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : (1 - r)⁻¹ ≤ 4 / (1 - r ^ 2) ^ 2 := by
  have hp : 0 < 1 - r := by linarith
  have hq : 0 < (1 - r ^ 2) ^ 2 := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  rw [inv_eq_one_div, div_le_div_iff₀ hp hq]
  nlinarith [mul_pos hp hp, mul_pos h0 hp]

lemma zero_of_L2 {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (Metric.ball 0 1))
    (hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ u z * Laplacian.laplacian u z)
    (hint : ∫⁻ z in Metric.ball (0 : ℂ) 1,
      ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) * ENNReal.ofReal (u z ^ 2) ≠ ⊤) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = 0 := by
  intro z0 hz0
  by_contra hne
  have hr0 : ‖z0‖ < 1 := by simpa using hz0
  have ha := Mf_pos hu hz0 hne
  set a := Mf u ‖z0‖ with ha_def
  set b := max ‖z0‖ (1 / 2) with hb_def
  have hb1 : b < 1 := max_lt hr0 (by norm_num)
  have hbpos : 0 < b := lt_max_of_lt_right (by norm_num)
  classical
  let v : ℂ → ℝ := (Metric.ball (0 : ℂ) 1).piecewise u 0
  have hv : Measurable v := (c0 hu).measurable_piecewise continuousOn_const measurableSet_ball
  let g : ℂ → ENNReal := fun z =>
    ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) * ENNReal.ofReal (v z ^ 2)
  have hg : Measurable g := by fun_prop
  let H := (Metric.ball (0 : ℂ) 1).indicator g
  have hH : Measurable H := hg.indicator measurableSet_ball
  have e1 : ∫⁻ z in Metric.ball (0 : ℂ) 1,
      ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) * ENNReal.ofReal (u z ^ 2) = ∫⁻ z, H z := by
    rw [lintegral_indicator measurableSet_ball]
    refine setLIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [g, v, Set.piecewise_eq_of_mem _ _ _ hz]
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod] at hint
  simp_rw [polar_eq] at hint
  apply hint
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • H ((p.1 : ℂ) * E p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hH.comp polar_cont.measurable)
  have inner_bound : ∀ r ∈ Set.Ioo b 1, ENNReal.ofReal ((b * a) * (1 - r)⁻¹) ≤
      ∫⁻ θ in Set.Ioo (-pi) pi, ENNReal.ofReal r • H ((r : ℂ) * E θ) := by
    intro r hr
    have hr0' : 0 < r := hbpos.trans hr.1
    have hr1 : r < 1 := hr.2
    have habs : |r| < 1 := by rw [abs_of_pos hr0']; exact hr1
    have hw : 0 ≤ 4 / (1 - r ^ 2) ^ 2 := by positivity
    have eq1 : ∫⁻ θ in Set.Ioo (-pi) pi, ENNReal.ofReal r • H ((r : ℂ) * E θ) =
        ∫⁻ θ in Set.Ioo (-pi) pi, ENNReal.ofReal (r * (4 / (1 - r ^ 2) ^ 2) * u (r * E θ) ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
      have hm := mem_ball_rE (θ := θ) habs
      simp only [H, Set.indicator_of_mem hm, g, v, Set.piecewise_eq_of_mem _ _ _ hm, norm_mul,
        E_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0', mul_one, smul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr0'.le, mul_assoc]
    rw [eq1, ← ofReal_integral_eq_lintegral_ofReal]
    · apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
      have hmono : a ≤ Mf u r := M_mono hu hsub ⟨norm_nonneg _, hr0⟩ ⟨hr0'.le, hr1⟩
        ((le_max_left _ _).trans hr.1.le)
      have hri := real_ineq hr0' hr1
      change b * a * (1 - r)⁻¹ ≤ r * (4 / (1 - r ^ 2) ^ 2) * Mf u r
      have hbr : b ≤ r := hr.1.le
      have hinv : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
      calc b * a * (1 - r)⁻¹ ≤ r * a * (4 / (1 - r ^ 2) ^ 2) := by gcongr
        _ ≤ r * (4 / (1 - r ^ 2) ^ 2) * Mf u r := by
          rw [mul_right_comm]; gcongr
    · exact ((cont_slice (cV hu) habs).const_mul _).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun θ => by simp only [Pi.zero_apply]; positivity)
  apply eq_top_iff.2
  calc (⊤ : ENNReal) = ∫⁻ r in Set.Ioo b 1, ENNReal.ofReal ((b * a) * (1 - r)⁻¹) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ b * a)]
        rw [lintegral_const_mul _ (by fun_prop), div_inf hb1, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    _ ≤ ∫⁻ r in Set.Ioo b 1, ∫⁻ θ in Set.Ioo (-pi) pi,
          ENNReal.ofReal r • H ((r : ℂ) * E θ) := by
        refine setLIntegral_mono' measurableSet_Ioo (fun r hr => ?_)
        exact inner_bound r hr
    _ = ∫⁻ p in Set.Ioo b 1 ×ˢ Set.Ioo (-pi) pi, ENNReal.ofReal p.1 • H ((p.1 : ℂ) * E p.2)
          ∂(volume.prod volume) :=
        (setLIntegral_prod _ hmeas.aemeasurable).symm
    _ ≤ _ := lintegral_mono_set (Set.prod_mono (fun r hr => (hbpos.trans hr.1 : 0 < r)) le_rfl)

end Q

namespace Q
open Complex

noncomputable def gq (z : ℂ) : ℂ := (1 + z) / (1 - z)
noncomputable def Pq (z : ℂ) : ℝ := (gq z).re

lemma one_sub_ne {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  simp [this] at hz

lemma gq_analytic {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : AnalyticAt ℂ gq z :=
  (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (one_sub_ne hz)

lemma gq_deriv {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt gq (2 / (1 - z) ^ 2) z := by
  have := ((hasDerivAt_id z).const_add 1).div ((hasDerivAt_id z).const_sub 1) (one_sub_ne hz)
  refine this.congr_deriv ?_
  simp only [id]; ring

lemma Pq_hasFDeriv {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasFDerivAt Pq (reCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (2 / (1 - z) ^ 2))).restrictScalars ℝ)) z :=
  reCLM.hasFDerivAt.comp z ((gq_deriv hz).hasFDerivAt.restrictScalars ℝ)

lemma Pq_fderiv_apply {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (v : ℂ) :
    fderiv ℝ Pq z v = (v * (2 / (1 - z) ^ 2)).re := by
  rw [(Pq_hasFDeriv hz).fderiv]; simp

lemma Pq_grad {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (fderiv ℝ Pq z 1) ^ 2 + (fderiv ℝ Pq z I) ^ 2 = ‖2 / (1 - z) ^ 2‖ ^ 2 := by
  rw [Pq_fderiv_apply hz, Pq_fderiv_apply hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

lemma Pq_eq (z : ℂ) : Pq z = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rw [Pq, gq, Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

lemma Pq_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < Pq z := by
  rw [Pq_eq]
  have h1 : ‖z‖ < 1 := by simpa using hz
  have h2 : 0 < ‖1 - z‖ := norm_pos_iff.2 (one_sub_ne hz)
  have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  positivity

lemma Pq_contDiffAt {n : WithTop ℕ∞} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ContDiffAt ℝ n Pq z :=
  reCLM.contDiff.contDiffAt.comp z ((gq_analytic hz).contDiffAt.restrict_scalars ℝ)

lemma Pq_lap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    fderiv ℝ (fderiv ℝ Pq) z 1 1 + fderiv ℝ (fderiv ℝ Pq) z I I = 0 := by
  have h := (gq_analytic hz).harmonicAt_re
  have := h.2.self_of_nhds
  rw [lap_rot _ z 1 (by simp)] at this
  have hP : Pq = fun z => (gq z).re := rfl
  rw [hP]; simpa using this

end Q

namespace Q
open Complex

lemma h_d2 (s : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (fun w => Pq w ^ s)) z v v =
      s * (s - 1) * Pq z ^ (s - 2) * (fderiv ℝ Pq z v) ^ 2 +
        s * Pq z ^ (s - 1) * fderiv ℝ (fderiv ℝ Pq) z v v := by
  set γ : ℝ → ℂ := fun t => z + (t : ℂ) * v with hγdef
  have hγ : ∀ t, HasDerivAt γ v t := fun t => by
    have := (((hasDerivAt_id t).ofReal_comp).mul_const v).const_add z
    refine this.congr_deriv ?_
    simp
  have hγ0 : γ 0 = z := by simp [γ]
  have hcd : ContDiffAt ℝ 2 (fun w => Pq w ^ s) z :=
    (Pq_contDiffAt hz).rpow_const_of_ne (Pq_pos hz).ne'
  have hd2h : DifferentiableAt ℝ (fderiv ℝ (fun w => Pq w ^ s)) (γ 0) := by
    rw [hγ0]; exact (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2P : DifferentiableAt ℝ (fderiv ℝ Pq) (γ 0) := by
    rw [hγ0]
    exact ((Pq_contDiffAt (n := 2) hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hd1P : DifferentiableAt ℝ Pq (γ 0) := by
    rw [hγ0]; exact (Pq_contDiffAt (n := 1) hz).differentiableAt (by norm_num)
  have A := dcomp2 (c := fun _ => v) hd2h (hγ 0) (hasDerivAt_const 0 v)
  have b1 := dcomp hd1P (hγ 0)
  have hne : Pq (γ 0) ≠ 0 := by rw [hγ0]; exact (Pq_pos hz).ne'
  have b2 := b1.rpow_const (p := s - 1) (Or.inl hne)
  have b3 := dcomp2 (c := fun _ => v) hd2P (hγ 0) (hasDerivAt_const 0 v)
  have B := (b2.const_mul s).mul b3
  have heq : (fun t => fderiv ℝ (fun w => Pq w ^ s) (γ t) v) =ᶠ[nhds 0]
      (fun t => s * Pq (γ t) ^ (s - 1) * fderiv ℝ Pq (γ t) v) := by
    have hc : ContinuousAt γ 0 := (hγ 0).continuousAt
    have hmem : Metric.ball (0 : ℂ) 1 ∈ nhds (γ 0) := by
      rw [hγ0]; exact Metric.isOpen_ball.mem_nhds hz
    filter_upwards [hc.preimage_mem_nhds hmem] with t ht
    have hdw := ((Pq_contDiffAt (n := 1) ht).differentiableAt (by norm_num)).hasFDerivAt.rpow_const
      (p := s) (Or.inl (Pq_pos ht).ne')
    rw [hdw.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  have := A.unique (B.congr_of_eventuallyEq heq)
  simp only [map_zero, add_zero, hγ0] at this
  rw [this]
  have e : s - 1 - 1 = s - 2 := by ring
  rw [e]; ring

end Q

namespace Q
open Complex

lemma h_lap (s : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian (fun w => Pq w ^ s) z = s * (s - 1) * Pq z ^ s := by
  rw [lap_rot _ z 1 (by simp), mul_one, h_d2 s hz, h_d2 s hz]
  have hL := Pq_lap hz
  have hG := Pq_grad hz
  have ha : 0 < ‖1 - z‖ := norm_pos_iff.2 (one_sub_ne hz)
  have hn : ‖2 / (1 - z) ^ 2‖ ^ 2 = 4 / ‖1 - z‖ ^ 4 := by
    rw [norm_div, norm_pow]; simp; ring
  have hpos := Pq_pos hz
  have hpow : Pq z ^ (s - 2) = Pq z ^ s / Pq z ^ 2 := by
    rw [Real.rpow_sub hpos, Real.rpow_two]
  have key : (1 - ‖z‖ ^ 2) ^ 2 / 4 * (4 / ‖1 - z‖ ^ 4) * Pq z ^ (s - 2) = Pq z ^ s := by
    have hP := Pq_eq z
    have hb : Pq z ^ 2 = (1 - ‖z‖ ^ 2) ^ 2 / ‖1 - z‖ ^ 4 := by rw [hP]; ring
    rw [hpow, hb]
    have : 0 < 1 - ‖z‖ ^ 2 := by
      have h1 : ‖z‖ < 1 := by simpa using hz
      nlinarith [norm_nonneg z]
    field_simp
  linear_combination (1 - ‖z‖ ^ 2) ^ 2 / 4 * (s * (s - 1)) * Pq z ^ (s - 2) * (hG.trans hn) +
    (1 - ‖z‖ ^ 2) ^ 2 / 4 * s * Pq z ^ (s - 1) * hL + s * (s - 1) * key

end Q
open MeasureTheory
open scoped ContDiff

namespace X118Q

open OMA.S_mo_427459

lemma lin (μ : ℝ) (κ : ℂ → ℝ) (h : ℂ → ℝ) (hh : ContDiffOn ℝ 2 h D)
    (heq : ∀ z ∈ D, hypLap h z = μ ^ 2 * h z) (f : ℂ → ℝ) (hf : ContDiffOn ℝ 2 f D)
    (hfe : ∀ z ∈ D, hypLap f z = μ ^ 2 * f z + κ z) (t : ℝ) (z : ℂ) (hz : z ∈ D) :
    hypLap (fun w => f w + t * h w) z = μ ^ 2 * (f z + t * h z) + κ z := by
  have hD : D ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
  have h1 : ContDiffAt ℝ 2 f z := hf.contDiffAt hD
  have h2 : ContDiffAt ℝ 2 h z := hh.contDiffAt hD
  have e : (fun w => f w + t * h w) = f + t • h := by funext w; simp
  have h3 : ContDiffAt ℝ 2 (t • h) z := h2.const_smul t
  have hA := hfe z hz
  have hB := heq z hz
  simp only [hypLap] at *
  rw [e, h1.laplacian_add h3, InnerProductSpace.laplacian_smul t h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination hA + t * hB

end X118Q

namespace Q
open MeasureTheory OMA.S_mo_427459

theorem uniq (μ : ℝ) (κ : ℂ → ℝ) (f₁ f₂ : ℂ → ℝ) (h1 : ContDiffOn ℝ 2 f₁ D)
    (h2 : ContDiffOn ℝ 2 f₂ D) (m1 : MemLp f₁ 2 hypVol) (m2 : MemLp f₂ 2 hypVol)
    (e1 : ∀ z ∈ D, hypLap f₁ z = μ ^ 2 * f₁ z + κ z)
    (e2 : ∀ z ∈ D, hypLap f₂ z = μ ^ 2 * f₂ z + κ z) : ∀ z ∈ D, f₁ z = f₂ z := by
  have hu : ContDiffOn ℝ 2 (f₁ - f₂) (Metric.ball 0 1) := h1.sub h2
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 ≤ (f₁ - f₂) z * Laplacian.laplacian (f₁ - f₂) z := by
    intro z hz
    have hD : D ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
    have a1 := e1 z hz
    have a2 := e2 z hz
    simp only [hypLap] at a1 a2
    rw [ContDiffAt.laplacian_sub (h1.contDiffAt hD) (h2.contDiffAt hD)]
    simp only [Pi.sub_apply]
    have hn : ‖z‖ < 1 := by simpa using hz
    have hpos : 0 < (1 - ‖z‖ ^ 2) ^ 2 / 4 := by
      have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    have key : (1 - ‖z‖ ^ 2) ^ 2 / 4 * ((f₁ z - f₂ z) *
        (Laplacian.laplacian f₁ z - Laplacian.laplacian f₂ z)) = μ ^ 2 * (f₁ z - f₂ z) ^ 2 := by
      linear_combination (f₁ z - f₂ z) * (a1 - a2)
    have : 0 ≤ (1 - ‖z‖ ^ 2) ^ 2 / 4 * ((f₁ z - f₂ z) *
        (Laplacian.laplacian f₁ z - Laplacian.laplacian f₂ z)) := by rw [key]; positivity
    exact nonneg_of_mul_nonneg_right this hpos
  have hm := m1.sub m2
  have hI := (memLp_two_iff_integrable_sq hm.1).1 hm
  have hfin := hI.2
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => by positivity))] at hfin
  rw [hypVol, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hfin
  have := zero_of_L2 hu hsub hfin.ne
  intro z hz
  exact sub_eq_zero.1 (this z hz)

end Q

namespace Q
open MeasureTheory OMA.S_mo_427459

theorem exist (μ : ℝ) (κ : ℂ → ℝ) :
    ∃ h : ℂ → ℝ, ContDiffOn ℝ ∞ h D ∧ (∃ z ∈ D, h z ≠ 0) ∧ ¬ MemLp h 2 hypVol ∧
      (∀ z ∈ D, hypLap h z = μ ^ 2 * h z) ∧
      ∀ f : ℂ → ℝ, ContDiffOn ℝ 2 f D → (∀ z ∈ D, hypLap f z = μ ^ 2 * f z + κ z) →
        ∀ t : ℝ, ∀ z ∈ D, hypLap (fun w => f w + t * h w) z = μ ^ 2 * (f z + t * h z) + κ z := by
  set s : ℝ := (1 + Real.sqrt (1 + 4 * μ ^ 2)) / 2 with hsdef
  have hs : s * (s - 1) = μ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * μ ^ 2 by positivity)
    rw [hsdef]; linear_combination this / 4
  have h0 : (0 : ℂ) ∈ D := by simp [D]
  have hcont : ContDiffOn ℝ ∞ (fun w => Pq w ^ s) D := fun z hz =>
    ((Pq_contDiffAt hz).rpow_const_of_ne (Pq_pos hz).ne').contDiffWithinAt
  have hcont2 : ContDiffOn ℝ 2 (fun w => Pq w ^ s) D := hcont.of_le (by first | exact WithTop.coe_le_coe.2 le_top | simp | decide)
  have heq : ∀ z ∈ D, hypLap (fun w => Pq w ^ s) z = μ ^ 2 * (fun w => Pq w ^ s) z := by
    intro z hz
    simp only [hypLap]
    rw [h_lap s hz, hs]
  refine ⟨fun w => Pq w ^ s, hcont, ⟨0, h0, (Real.rpow_pos_of_pos (Pq_pos h0) s).ne'⟩, ?_, heq,
    fun f hf hfe t z hz => X118Q.lin μ κ _ hcont2 heq f hf hfe t z hz⟩
  intro hm
  have hz0 : ContDiffOn ℝ 2 (fun _ : ℂ => (0 : ℝ)) D := contDiffOn_const
  have e0 : ∀ z ∈ D, hypLap (fun _ : ℂ => (0 : ℝ)) z = μ ^ 2 * (fun _ : ℂ => (0 : ℝ)) z +
      (fun _ : ℂ => (0 : ℝ)) z := by
    intro z _; simp [hypLap]
  have heq' : ∀ z ∈ D, hypLap (fun w => Pq w ^ s) z = μ ^ 2 * (fun w => Pq w ^ s) z +
      (fun _ : ℂ => (0 : ℝ)) z := fun z hz => by rw [heq z hz, add_zero]
  have := uniq μ (fun _ => 0) _ _ hcont2 hz0 hm (MemLp.zero : MemLp (0 : ℂ → ℝ) 2 hypVol) heq' e0 0 h0
  exact (Real.rpow_pos_of_pos (Pq_pos h0) s).ne' this

end Q

theorem OMA.solution : type_of% @OMA.S_mo_427459.main := by
  intro μ κ
  exact ⟨fun f₁ f₂ h1 h2 m1 m2 e1 e2 => Q.uniq μ κ f₁ f₂ h1 h2 m1 m2 e1 e2, Q.exist μ κ⟩
