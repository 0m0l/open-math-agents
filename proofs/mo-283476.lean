import OMAStatements.S_mo_283476

/-! Coordinate forms and the rotation form of an orthonormal coframe. -/

namespace Plane283476
open OMA.S_mo_283476
noncomputable section

abbrev V := Fin 2 → ℝ
abbrev MetricData := V → Fin 2 → Fin 2 → ℝ
abbrev Form := V → V →L[ℝ] ℝ
abbrev Smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :=
  ContDiff ℝ (⊤ : ℕ∞) f

def e (i : Fin 2) : V := Pi.single i 1

lemma splitV (v : V) : v = v 0 • e 0 + v 1 • e 1 := by
  ext i
  fin_cases i <;> simp [e]

def curl (a : Form) (x : V) : ℝ :=
  fderiv ℝ a x (e 0) (e 1) - fderiv ℝ a x (e 1) (e 0)

def wedge (a b : Form) (x : V) : ℝ :=
  a x (e 0) * b x (e 1) - a x (e 1) * b x (e 0)

lemma smooth_curl {a : Form} (ha : Smooth a) : Smooth (curl a) := by
  have h := (contDiff_infty_iff_fderiv.mp ha).2
  exact ((h.clm_apply contDiff_const).clm_apply contDiff_const).sub
    ((h.clm_apply contDiff_const).clm_apply contDiff_const)

lemma primitive {a : Form} (ha : Smooth a) (hc : ∀ x, curl a x = 0) :
    ∃ f : V → ℝ, Smooth f ∧ ∀ x, HasFDerivAt f (a x) x := by
  have hd := (contDiff_infty_iff_fderiv.mp ha).1
  obtain ⟨f, hf⟩ := (convex_univ (𝕜 := ℝ) (E := V)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ hd.differentiableOn (by
      intro x _ u v
      have h := sub_eq_zero.mp (hc x)
      rw [splitV u, splitV v]
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul, h]
      ring)
  have hh : ∀ x, HasFDerivAt f (a x) x := fun x => hf x trivial
  refine ⟨f, contDiff_infty_iff_fderiv.mpr ⟨fun x => (hh x).differentiableAt, ?_⟩, hh⟩
  rwa [show fderiv ℝ f = a from funext fun x => (hh x).fderiv]

structure Frame (g : MetricData) where
  a : Form
  b : Form
  ha : Smooth a
  hb : Smooth b
  orient : ∀ x, 0 < wedge a b x
  gram : ∀ x i j, g x i j = a x (e i) * a x (e j) + b x (e i) * b x (e j)

variable {g : MetricData}

def dx (i : Fin 2) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma pos_det (h : IsRiemannianMetric g) (x : V) :
    0 < g x 0 0 * g x 1 1 - g x 0 1 * g x 0 1 := by
  simpa only [Matrix.det_fin_two, Matrix.of_apply, h.2.1 x 1 0] using (h.2.2 x).det_pos

def frame (h : IsRiemannianMetric g) : Frame g := by
  let r := fun x => Real.sqrt (g x 0 0)
  let s := fun x => Real.sqrt (g x 0 0 * g x 1 1 - g x 0 1 * g x 0 1)
  have hp : ∀ x, 0 < g x 0 0 := fun x => (h.2.2 x).diag_pos (i := 0)
  have hr : ∀ x, 0 < r x := fun x => Real.sqrt_pos.mpr (hp x)
  have hs : ∀ x, 0 < s x := fun x => Real.sqrt_pos.mpr (pos_det h x)
  have dr : Smooth r := (h.1 0 0).sqrt fun x => (hp x).ne'
  have ds : Smooth s := (((h.1 0 0).mul (h.1 1 1)).sub
    ((h.1 0 1).mul (h.1 0 1))).sqrt fun x => (pos_det h x).ne'
  have hn : ∀ x, r x ≠ 0 := fun x => (hr x).ne'
  refine ⟨fun x => r x • dx 0 + (g x 0 1 / r x) • dx 1,
    fun x => (s x / r x) • dx 1,
    (dr.smul contDiff_const).add (((h.1 0 1).div dr hn).smul contDiff_const),
    (ds.div dr hn).smul contDiff_const, ?_, ?_⟩
  · intro x
    simp [wedge, dx, e]
    exact mul_pos (hr x) (div_pos (hs x) (hr x))
  · intro x i j
    have r2 : r x ^ 2 = g x 0 0 := Real.sq_sqrt (hp x).le
    have s2 : s x ^ 2 = g x 0 0 * g x 1 1 - g x 0 1 * g x 0 1 :=
      Real.sq_sqrt (pos_det h x).le
    have nz := hn x
    fin_cases i <;> fin_cases j <;> simp [dx, e, h.2.1 x 1 0] <;>
      field_simp <;> nlinarith [congrArg (fun z => z * g x 1 1) r2]

def spin (F : Frame g) : Form := fun x =>
  (curl F.a x / wedge F.a F.b x) • F.a x + (curl F.b x / wedge F.a F.b x) • F.b x

lemma smooth_spin (F : Frame g) : Smooth (spin F) := by
  have d : Smooth (wedge F.a F.b) :=
    ((F.ha.clm_apply contDiff_const).mul (F.hb.clm_apply contDiff_const)).sub
      ((F.ha.clm_apply contDiff_const).mul (F.hb.clm_apply contDiff_const))
  have hn := fun x => (F.orient x).ne'
  exact (((smooth_curl F.ha).div d hn).smul F.ha).add
    (((smooth_curl F.hb).div d hn).smul F.hb)

lemma structure_eq (F : Frame g) (x : V) :
    curl F.a x = wedge (spin F) F.b x ∧ curl F.b x = -wedge (spin F) F.a x := by
  have h := (F.orient x).ne'
  simp only [spin, wedge, add_apply, smul_apply,
    smul_eq_mul] at *
  constructor <;> field_simp <;> ring

def curvature (h : IsRiemannianMetric g) (x : V) : ℝ :=
  -curl (spin (frame h)) x / wedge (frame h).a (frame h).b x

end
end Plane283476

/-! Integration of the rotated coframe when the curvature vanishes. -/

namespace Plane283476
open OMA.S_mo_283476 Real
noncomputable section

variable {g : MetricData}

lemma closed_rotation (F : Frame g) {f : V → ℝ} (x : V) (h : HasFDerivAt f (spin F x) x) :
    curl (fun y => cos (f y) • F.a y - sin (f y) • F.b y) x = 0 ∧
    curl (fun y => sin (f y) • F.a y + cos (f y) • F.b y) x = 0 := by
  have da := ((contDiff_infty_iff_fderiv.mp F.ha).1 x).hasFDerivAt
  have db := ((contDiff_infty_iff_fderiv.mp F.hb).1 x).hasFDerivAt
  have ha := ((h.cos.smul da).sub (h.sin.smul db)).fderiv
  have hb := ((h.sin.smul da).add (h.cos.smul db)).fderiv
  obtain ⟨h₁, h₂⟩ := structure_eq F x
  change fderiv ℝ (fun y => cos (f y) • F.a y - sin (f y) • F.b y) x = _ at ha
  change fderiv ℝ (fun y => sin (f y) • F.a y + cos (f y) • F.b y) x = _ at hb
  simp only [curl, wedge, ha, hb, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul] at h₁ h₂ ⊢
  constructor
  · linear_combination cos (f x) * h₁ - sin (f x) * h₂
  · linear_combination sin (f x) * h₁ + cos (f x) * h₂

def dot (v w : V) := v 0 * w 0 + v 1 * w 1

structure Chart (g : MetricData) where
  f : V → V
  smooth : Smooth f
  gram : ∀ x i j, g x i j = dot (fderiv ℝ f x (e i)) (fderiv ℝ f x (e j))

lemma chart_of_flat (h : IsRiemannianMetric g) (hk : ∀ x, curvature h x = 0) :
    Nonempty (Chart g) := by
  let F := frame h
  have hz : ∀ x, curl (spin F) x = 0 := by
    intro x
    have hh := hk x
    unfold curvature at hh
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (F.orient x).ne')
  obtain ⟨f, hf, df⟩ := primitive (smooth_spin F) hz
  let a : Form := fun x => cos (f x) • F.a x - sin (f x) • F.b x
  let b : Form := fun x => sin (f x) • F.a x + cos (f x) • F.b x
  have ha : Smooth a := (hf.cos.smul F.ha).sub (hf.sin.smul F.hb)
  have hb : Smooth b := (hf.sin.smul F.ha).add (hf.cos.smul F.hb)
  obtain ⟨u, hu, du⟩ := primitive ha fun x => (closed_rotation F x (df x)).1
  obtain ⟨v, hv, dv⟩ := primitive hb fun x => (closed_rotation F x (df x)).2
  let p : V → V := fun x => ![u x, v x]
  have hp : Smooth p := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact hu
    · exact hv
  refine ⟨⟨p, hp, ?_⟩⟩
  intro x i j
  have dp : HasFDerivAt p (ContinuousLinearMap.pi ![a x, b x]) x := by
    apply hasFDerivAt_pi.mpr
    intro k
    fin_cases k
    · exact du x
    · exact dv x
  rw [dp.fderiv, F.gram]
  change _ = a x (e i) * a x (e j) + b x (e i) * b x (e j)
  simp only [a, b, sub_apply, add_apply, smul_apply, smul_eq_mul]
  linear_combination -(F.a x (e i) * F.a x (e j) + F.b x (e i) * F.b x (e j)) *
    Real.sin_sq_add_cos_sq (f x)

namespace Chart

variable (P : Chart g)

def D (x : V) := fderiv ℝ P.f x

lemma derivAt (x : V) : HasFDerivAt P.f (P.D x) x :=
  ((contDiff_infty_iff_fderiv.mp P.smooth).1 x).hasFDerivAt

lemma smooth_D : Smooth P.D := (contDiff_infty_iff_fderiv.mp P.smooth).2

lemma gramV (x v w : V) :
    v ⬝ᵥ (Matrix.of (g x)).mulVec w = dot (P.D x v) (P.D x w) := by
  conv_rhs => rw [splitV v, splitV w]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, P.gram,
    dot, D, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma bij_D (h : IsRiemannianMetric g) (x : V) : Function.Bijective (P.D x) := by
  have hi : Function.Injective (P.D x) := by
    intro v w hv
    by_contra hn
    have hp := (h.2.2 x).dotProduct_mulVec_pos (sub_ne_zero.mpr hn)
    rw [star_trivial, P.gramV, map_sub, hv, sub_self] at hp
    simp [dot] at hp
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (P.D x).toLinearMap)).mp hi⟩

lemma local_homeo (h : IsRiemannianMetric g) : IsLocalHomeomorph P.f := by
  apply IsLocalHomeomorph.mk
  intro x
  obtain ⟨hi, hs⟩ := P.bij_D h x
  let L := ContinuousLinearEquiv.ofBijective (P.D x) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have hd : HasFDerivAt P.f (L : V →L[ℝ] V) x := P.derivAt x
  have hx := P.smooth.contDiffAt (x := x)
  refine ⟨_, hx.mem_toOpenPartialHomeomorph_source hd (by simp), ?_⟩
  exact fun _ _ => rfl

end Chart
end
end Plane283476

/-! Coordinate connection, metric compatibility and the geodesic equation. -/

namespace Plane283476
open OMA.S_mo_283476
noncomputable section
variable {g : MetricData} {γ : ℝ → V}

def G (g : MetricData) (x : V) (i j : Fin 2) : V := fun k => christoffel g x k i j

def Γ (g : MetricData) (x v w : V) : V := fun k =>
  ∑ i, ∑ j, G g x i j k * v i * w j

def pairing (g : MetricData) (x v w : V) := v ⬝ᵥ (Matrix.of (g x)).mulVec w

lemma lower (h : IsRiemannianMetric g) (x : V) (i j l : Fin 2) :
    pairing g x (e l) (G g x i j) =
      (dg g x i j l + dg g x j i l - dg g x l i j) / 2 := by
  let A := Matrix.of (g x)
  let b : V := fun r => dg g x i j r + dg g x j i r - dg g x r i j
  have hg : G g x i j = (1 / 2 : ℝ) • A⁻¹.mulVec b := by
    ext k
    rfl
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (h.2.2 x).det_pos.ne'
  change e l ⬝ᵥ A.mulVec (G g x i j) = b l / 2
  rw [hg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, A.mul_nonsing_inv hu,
    Matrix.one_mulVec]
  simp [e, div_eq_mul_inv, mul_comm]

lemma compat (h : IsRiemannianMetric g) (x : V) (i j l : Fin 2) :
    dg g x i j l = pairing g x (e l) (G g x i j) + pairing g x (e j) (G g x i l) := by
  have hs : dg g x i j l = dg g x i l j := by
    unfold dg
    rw [show (fun y => g y j l) = (fun y => g y l j) from funext fun y => h.2.1 y j l]
  rw [lower h, lower h, hs]
  ring

lemma velocity (h : IsGeodesic g γ) (t : ℝ) : HasDerivAt γ (deriv γ t) t :=
  (h.1.differentiable (by norm_num) t).hasDerivAt

lemma velocity_diff (h : IsGeodesic g γ) : Differentiable ℝ (deriv γ) :=
  (h.1.deriv' (n := 1)).differentiable one_ne_zero

lemma velocity_coord (h : IsGeodesic g γ) (i : Fin 2) :
    (fun s => deriv γ s i) = deriv (fun s => γ s i) :=
  funext fun s => (hasDerivAt_pi.mp (velocity h s) i).deriv.symm

lemma acceleration (h : IsGeodesic g γ) (t : ℝ) :
    HasDerivAt (deriv γ) (-Γ g (γ t) (deriv γ t) (deriv γ t)) t := by
  have hd := (velocity_diff h t).hasDerivAt
  suffices deriv (deriv γ) t = -Γ g (γ t) (deriv γ t) (deriv γ t) by rwa [← this]
  ext k
  rw [← (hasDerivAt_pi.mp hd k).deriv, velocity_coord h k]
  have h₁ := h.2 t k
  simp_rw [← velocity_coord h] at h₁
  rw [← velocity_coord h k]
  exact eq_neg_of_add_eq_zero_left h₁

lemma expand_Γ (g : MetricData) (x v w : V) :
    Γ g x v w = (v 0 * w 0) • G g x 0 0 + (v 0 * w 1) • G g x 0 1 +
      ((v 1 * w 0) • G g x 1 0 + (v 1 * w 1) • G g x 1 1) := by
  ext k
  simp only [Γ, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma d_pairing (h : IsRiemannianMetric g) (x v w u : V) :
    fderiv ℝ (fun y => pairing g y v w) x u =
      pairing g x w (Γ g x u v) + pairing g x v (Γ g x u w) := by
  have hd := fun i j => ((contDiff_infty_iff_fderiv.mp (h.1 i j)).1 x).hasFDerivAt
  have df := fun i j => (hd i j).mul_const (w j)
  have hh := (((df 0 0).add (df 0 1)).const_mul (v 0)).add
    (((df 1 0).add (df 1 1)).const_mul (v 1))
  have he : (fun y => pairing g y v w) = fun y =>
      v 0 * (g y 0 0 * w 0 + g y 0 1 * w 1) + v 1 * (g y 1 0 * w 0 + g y 1 1 * w 1) := by
    simp only [pairing, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  simp only [Pi.add_def] at hh
  rw [he, hh.fderiv]
  conv_lhs => rw [splitV u]
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply]
  have hc := compat h x
  unfold dg at hc
  change ∀ i j l, fderiv ℝ (fun y => g y j l) x (e i) = pairing g x (e l) (G g x i j) + pairing g x (e j) (G g x i l) at hc
  simp only [hc]
  simp only [pairing, Γ, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  simp
  ring

end
end Plane283476

/-! Conservation of speed and affine changes of parameter. -/

namespace Plane283476
open OMA.S_mo_283476
noncomputable section
variable {g : MetricData} {γ : ℝ → V}

def energy (g : MetricData) (γ : ℝ → V) (t : ℝ) :=
  pairing g (γ t) (deriv γ t) (deriv γ t)

lemma energy_deriv (h : IsRiemannianMetric g) (hg : IsGeodesic g γ) (t : ℝ) :
    HasDerivAt (energy g γ) 0 t := by
  have dv := hasDerivAt_pi.mp (acceleration hg t)
  have dg' := fun i j => (((contDiff_infty_iff_fderiv.mp (h.1 i j)).1
    (γ t)).hasFDerivAt.comp_hasDerivAt t (velocity hg t))
  have part (i : Fin 2) := (dv i).mul
    (((dg' i 0).mul (dv 0)).add ((dg' i 1).mul (dv 1)))
  have hh := (part 0).add (part 1)
  have he : energy g γ = fun s => deriv γ s 0 *
      (g (γ s) 0 0 * deriv γ s 0 + g (γ s) 0 1 * deriv γ s 1) +
      deriv γ s 1 * (g (γ s) 1 0 * deriv γ s 0 + g (γ s) 1 1 * deriv γ s 1) := by
    funext s
    simp only [energy, pairing, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  rw [he]
  simp only [Function.comp_def, Pi.add_def, Pi.mul_def] at hh
  convert! hh using 1
  have hc (i j : Fin 2) : fderiv ℝ (fun y => g y i j) (γ t) (deriv γ t) =
      deriv γ t 0 * dg g (γ t) 0 i j + deriv γ t 1 * dg g (γ t) 1 i j := by
    conv_lhs => rw [splitV (deriv γ t)]
    rw [map_add, map_smul, map_smul]
    rfl
  simp only [hc, compat h, pairing, Γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Pi.neg_apply]
  simp [e, h.2.1 (γ t) 1 0]
  ring

lemma constant_speed (h : IsRiemannianMetric g) (hg : IsGeodesic g γ) (s t : ℝ) :
    energy g γ s = energy g γ t :=
  is_const_of_deriv_eq_zero (fun r => (energy_deriv h hg r).differentiableAt)
    (fun r => (energy_deriv h hg r).deriv) s t

lemma regular (h : IsRiemannianMetric g) (hg : IsCompleteGeodesic g γ) (t : ℝ) :
    deriv γ t ≠ 0 := by
  have hp := (h.2.2 (γ 0)).dotProduct_mulVec_pos hg.2
  rw [star_trivial] at hp
  change 0 < energy g γ 0 at hp
  rw [constant_speed h hg.1 0 t] at hp
  intro he
  simp [energy, pairing, he] at hp

def affine (γ : ℝ → V) (a b : ℝ) (t : ℝ) := γ (a * t + b)

lemma affine_deriv (hg : IsGeodesic g γ) (a b t : ℝ) :
    deriv (affine γ a b) t = a • deriv γ (a * t + b) := by
  have hh := (velocity hg (a * t + b)).scomp t (((hasDerivAt_id' t).const_mul a).add_const b)
  rw [mul_one] at hh
  exact hh.deriv

lemma affine_geodesic (hg : IsGeodesic g γ) (a b : ℝ) :
    IsGeodesic g (affine γ a b) := by
  have hd : ContDiff ℝ 2 (affine γ a b) := hg.1.comp (by fun_prop : ContDiff ℝ 2
    (fun t : ℝ => a * t + b))
  have coord (i : Fin 2) : deriv (fun s => affine γ a b s i) =
      fun s => a * deriv γ (a * s + b) i := by
    funext s
    have hh := (hd.differentiable (by norm_num) s).hasDerivAt
    rw [affine_deriv hg] at hh
    exact (hasDerivAt_pi.mp hh i).deriv
  refine ⟨hd, fun t k => ?_⟩
  have hh := (hasDerivAt_pi.mp (acceleration hg (a * t + b)) k).comp t
    (((hasDerivAt_id' t).const_mul a).add_const b)
  have he := (hh.const_mul a).deriv
  simp only [Function.comp_def, mul_one] at he
  simp_rw [coord]
  rw [he]
  simp only [affine, Pi.neg_apply, Γ, G, Fin.sum_univ_two]
  ring

lemma affine_complete (h : IsRiemannianMetric g) (hg : IsCompleteGeodesic g γ)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) : IsCompleteGeodesic g (affine γ a b) := by
  refine ⟨affine_geodesic hg.1 a b, ?_⟩
  rw [affine_deriv hg.1]
  exact smul_ne_zero ha (regular h hg _)

lemma affine_range (γ : ℝ → V) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Set.range (affine γ a b) = Set.range γ := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t - b) / a, by unfold affine; rw [mul_div_cancel₀ _ ha, sub_add_cancel]⟩

end
end Plane283476

/-! A complete metric with vanishing curvature has global Euclidean coordinates. -/

namespace Plane283476
open OMA.S_mo_283476
noncomputable section
variable {g : MetricData}

lemma d_dot {a b : V → V} {x : V} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (u : V) :
    fderiv ℝ (fun y => dot (a y) (b y)) x u =
    dot (fderiv ℝ a x u) (b x) + dot (fderiv ℝ b x u) (a x) := by
  have hd := fun i => ((dx i).hasFDerivAt.comp x ha.hasFDerivAt).mul
    ((dx i).hasFDerivAt.comp x hb.hasFDerivAt)
  have hf := ((hd 0).add (hd 1)).fderiv
  change fderiv ℝ (fun y => dot (a y) (b y)) x = _ at hf
  rw [hf]
  simp [dot, dx]
  ring

namespace Chart
variable (P : Chart g)

def H (x u v : V) : V := fderiv ℝ P.D x u v

lemma H_symm (x u v : V) : P.H x u v = P.H x v u := by
  exact (P.smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) u v

lemma metric_deriv (x u v w : V) :
    fderiv ℝ (fun y => pairing g y v w) x u =
    dot (P.H x u v) (P.D x w) + dot (P.H x u w) (P.D x v) := by
  have hd := ((contDiff_infty_iff_fderiv.mp P.smooth_D).1 x).hasFDerivAt
  have hh := fun z : V => hd.clm_apply (hasFDerivAt_const z x (𝕜 := ℝ))
  simp only [pairing, P.gramV]
  rw [d_dot (hh v).differentiableAt (hh w).differentiableAt, (hh v).fderiv, (hh w).fderiv]
  simp [H]

lemma hessian (h : IsRiemannianMetric g) (x u v : V) :
    P.H x u v = P.D x (Γ g x u v) := by
  have hc (a b c : V) := (P.metric_deriv x a b c).symm.trans (d_pairing h x b c a)
  simp only [pairing, P.gramV] at hc
  have sym (a b : V) : Γ g x a b = Γ g x b a := by
    have eq : G g x 0 1 = G g x 1 0 := by
      ext k
      simp only [G, christoffel, Fin.sum_univ_two]
      have hh (i : Fin 2) : dg g x i 0 1 = dg g x i 1 0 := by
        unfold dg
        rw [show (fun y => g y 0 1) = (fun y => g y 1 0) from funext fun y => h.2.1 y 0 1]
      rw [hh, hh]
      ring
    rw [expand_Γ, expand_Γ, eq]
    module
  have orth (z : V) : dot (P.H x u v) z = dot (P.D x (Γ g x u v)) z := by
    obtain ⟨w, rfl⟩ := (P.bij_D h x).2 z
    have h₁ := hc u v w
    have h₂ := hc v u w
    have h₃ := hc w u v
    rw [P.H_symm x v u, sym v u] at h₂
    rw [P.H_symm x w u, P.H_symm x w v, sym w u, sym w v] at h₃
    unfold dot at *
    linear_combination (h₁ + h₂ - h₃) / 2
  ext i
  have hi := orth (e i)
  fin_cases i <;> simpa [dot, e] using hi

lemma straight (h : IsRiemannianMetric g) {γ : ℝ → V} (hg : IsGeodesic g γ) (t : ℝ) :
    P.f (γ t) = P.f (γ 0) + t • P.D (γ 0) (deriv γ 0) := by
  let W := fun s => P.D (γ s) (deriv γ s)
  have hw (s : ℝ) : HasDerivAt W 0 s := by
    have hd := ((contDiff_infty_iff_fderiv.mp P.smooth_D).1 (γ s)).hasFDerivAt
    have hh := (hd.comp_hasDerivAt s (velocity hg s)).clm_apply (acceleration hg s)
    change HasDerivAt W (P.H (γ s) (deriv γ s) (deriv γ s) +
      P.D (γ s) (-Γ g (γ s) (deriv γ s) (deriv γ s))) s at hh
    rwa [P.hessian h, map_neg, add_neg_cancel] at hh
  have eq (s : ℝ) : W s = W 0 := is_const_of_deriv_eq_zero
    (fun y => (hw y).differentiableAt) (fun y => (hw y).deriv) s 0
  have he (s : ℝ) : HasDerivAt (fun r => P.f (γ r) - r • W 0) 0 s := by
    have hh := ((P.derivAt (γ s)).comp_hasDerivAt s (velocity hg s)).sub
      ((hasDerivAt_id' s).smul_const (W 0))
    change HasDerivAt _ (W s - (1 : ℝ) • W 0) s at hh
    rwa [eq s, one_smul, sub_self] at hh
  have ht := is_const_of_deriv_eq_zero (fun y => (he y).differentiableAt)
    (fun y => (he y).deriv) t 0
  simp only [zero_smul, sub_zero] at ht
  exact sub_eq_iff_eq_add.mp ht

lemma global_bijective (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) :
    Function.Bijective P.f := by
  have lift (y : V) : ∃ γ : ℝ → V, Continuous γ ∧ γ 0 = 0 ∧
      ∀ t : ℝ, P.f (γ t) = P.f 0 + t • (y - P.f 0) := by
    obtain ⟨v, hv⟩ := (P.bij_D h 0).2 (y - P.f 0)
    obtain ⟨γ, hg, h₀, hd⟩ := hc 0 v
    exact ⟨γ, hg.1.continuous, h₀, fun t => by rw [P.straight h hg, h₀, hd, hv]⟩
  choose γ hγ h₀ he using lift
  let L : unitInterval × V → V := fun z => γ z.2 z.1
  let F : C(unitInterval × V, V) :=
    ⟨fun z => P.f 0 + (z.1 : ℝ) • (z.2 - P.f 0), by fun_prop⟩
  have hl := P.local_homeo h
  have hs := T2Space.isSeparatedMap P.f
  have cl : Continuous L := by
    apply hl.continuous_lift hs F (funext fun z => he z.2 z.1)
    · change Continuous fun x => γ x 0
      simp only [h₀]
      exact continuous_const
    · intro a
      exact (hγ a).comp continuous_subtype_val
  let q := fun y => γ y 1
  have cq : Continuous q := cl.comp (show Continuous fun y : V => ((1 : unitInterval), y) by fun_prop)
  have right (y : V) : P.f (q y) = y := by simp [q, he]
  have left : q ∘ P.f = id := by
    apply hs.eq_of_comp_eq hl.isLocallyInjective (cq.comp P.smooth.continuous) continuous_id
      (by ext x : 1; exact right (P.f x)) (q 0)
    simp [right]
  exact ⟨Function.LeftInverse.injective (fun x => congrFun left x),
    Function.RightInverse.surjective right⟩

end Chart

theorem euclidean_of_flat (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hk : ∀ x, curvature h x = 0) : IsEuclideanPlane g := by
  obtain ⟨P⟩ := chart_of_flat h hk
  refine ⟨P.f, P.global_bijective h hc, P.smooth, fun x i j => ?_⟩
  rw [Fin.sum_univ_two]
  exact P.gram x i j

end
end Plane283476

/-! Smooth geodesic vector field and uniqueness for complete trajectories. -/

namespace Plane283476
open OMA.S_mo_283476 Set
noncomputable section
variable {g : MetricData} {γ σ : ℝ → V}

lemma smooth_inv (h : IsRiemannianMetric g) (k l : Fin 2) :
    Smooth fun x => (Matrix.of (g x))⁻¹ k l := by
  have hd : Smooth fun x => (Matrix.of (g x)).det := by
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    exact ((h.1 0 0).mul (h.1 1 1)).sub ((h.1 0 1).mul (h.1 1 0))
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  apply (hd.inv fun x => (h.2.2 x).det_pos.ne').mul
  fin_cases k <;> fin_cases l <;> simp [Matrix.adjugate_fin_two]
  all_goals first | exact h.1 _ _ | exact (h.1 _ _).neg

lemma smooth_G (h : IsRiemannianMetric g) (k i j : Fin 2) :
    Smooth fun x => G g x i j k := by
  have d (a b c : Fin 2) : Smooth fun x => dg g x a b c :=
    (contDiff_infty_iff_fderiv.mp (h.1 b c)).2.clm_apply contDiff_const
  have term (l : Fin 2) := (smooth_inv h k l).mul (((d i j l).add (d j i l)).sub (d l i j))
  simp only [G, christoffel, Fin.sum_univ_two]
  exact contDiff_const.mul ((term 0).add (term 1))

def spray (g : MetricData) (z : V × V) := (z.2, -Γ g z.1 z.2 z.2)

lemma smooth_spray (h : IsRiemannianMetric g) : Smooth (spray g) := by
  apply contDiff_snd.prodMk
  apply ContDiff.neg
  apply contDiff_pi.mpr
  intro k
  have hd (i : Fin 2) : Smooth fun z : V × V => z.2 i := (dx i).contDiff.comp contDiff_snd
  have term (i j : Fin 2) := (((smooth_G h k i j).comp
    (contDiff_fst (F := V))).mul (hd i)).mul (hd j)
  simp only [Γ, Fin.sum_univ_two]
  exact ((term 0 0).add (term 0 1)).add ((term 1 0).add (term 1 1))

def state (γ : ℝ → V) (t : ℝ) := (γ t, deriv γ t)

lemma state_deriv (hg : IsGeodesic g γ) (t : ℝ) :
    HasDerivAt (state γ) (spray g (state γ t)) t :=
  (velocity hg t).prodMk (acceleration hg t)

lemma flow_unique (h : IsRiemannianMetric g) {f q : ℝ → V × V}
    (hf : ∀ t, HasDerivAt f (spray g (f t)) t)
    (hq : ∀ t, HasDerivAt q (spray g (q t)) t)
    {t₀ : ℝ} (he : f t₀ = q t₀) : f = q := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have hl := ((smooth_spray h).of_le (ENat.one_le_iff_ne_zero_withTop.mpr
    (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))).locallyLipschitz
  funext t
  let a := min t t₀ - 1
  let b := max t t₀ + 1
  have ha : t ∈ Ioo a b := by unfold a b; constructor <;> grind
  have hb : t₀ ∈ Ioo a b := by unfold a b; constructor <;> grind
  let s := f '' Icc a b ∪ q '' Icc a b
  have hs : IsCompact s := (isCompact_Icc.image cf).union (isCompact_Icc.image cq)
  obtain ⟨K, hk⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => spray g) (s := fun _ => s)
    (fun _ _ => hk) hb
    (fun r hr => ⟨hf r, Or.inl ⟨r, Ioo_subset_Icc_self hr, rfl⟩⟩)
    (fun r hr => ⟨hq r, Or.inr ⟨r, Ioo_subset_Icc_self hr, rfl⟩⟩) he ha

lemma geodesic_unique (h : IsRiemannianMetric g) (hγ : IsGeodesic g γ)
    (hσ : IsGeodesic g σ) {s : ℝ} (hp : γ s = σ s) (hv : deriv γ s = deriv σ s) :
    γ = σ := by
  have eq := flow_unique h (state_deriv hγ) (state_deriv hσ) (t₀ := s) (Prod.ext hp hv)
  exact funext fun t => congrArg Prod.fst (congrFun eq t)

def flow (hc : IsGeodesicallyComplete g) (z : V × V) :=
  state (hc z.1 z.2).choose

lemma flow_zero (hc : IsGeodesicallyComplete g) (z : V × V) : flow hc z 0 = z :=
  Prod.ext (hc z.1 z.2).choose_spec.2.1 (hc z.1 z.2).choose_spec.2.2

lemma flow_deriv (hc : IsGeodesicallyComplete g) (z : V × V) (t : ℝ) :
    HasDerivAt (flow hc z) (spray g (flow hc z t)) t :=
  state_deriv (hc z.1 z.2).choose_spec.1 t

lemma flow_add (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (z : V × V) (t s : ℝ) : flow hc z (t + s) = flow hc (flow hc z t) s := by
  have hd (r : ℝ) : HasDerivAt (fun y => flow hc z (t + y)) (spray g (flow hc z (t + r))) r := by
    have hh := (flow_deriv hc z (t + r)).scomp r ((hasDerivAt_id' r).const_add t)
    rw [one_smul] at hh
    exact hh
  exact congrFun (flow_unique h hd (flow_deriv hc (flow hc z t)) (t₀ := 0)
    (by simp [flow_zero])) s

end
end Plane283476

/-! Joint continuity of the global geodesic flow. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric
open scoped Topology
noncomputable section

variable {g : MetricData}

abbrev Phase := V × V

def evolve (hc : IsGeodesicallyComplete g) (p : Phase × ℝ) := flow hc p.1 p.2

lemma spray_C1 (h : IsRiemannianMetric g) : ContDiff ℝ 1 (spray g) :=
  (smooth_spray h).of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp))

lemma flow_agrees (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {y : Phase} {f : ℝ → Phase} {a b : ℝ} (h₀ : (0 : ℝ) ∈ Ioo a b)
    (hf : f 0 = y) (hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt f (spray g (f t)) (Icc a b) t) :
    EqOn (flow hc y) f (Ioo a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have cy : Continuous (flow hc y) :=
    continuous_iff_continuousAt.mpr fun t => (flow_deriv hc y t).continuousAt
  let s := flow hc y '' Icc a b ∪ f '' Icc a b
  have hs : IsCompact s := (isCompact_Icc.image cy).union (isCompact_Icc.image_of_continuousOn cf)
  obtain ⟨K, hk⟩ := (spray_C1 h).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  apply ODE_solution_unique_of_mem_Ioo (v := fun _ => spray g) (s := fun _ => s)
    (fun _ _ => hk) h₀
  · exact fun t ht => ⟨flow_deriv hc y t, Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩
  · intro t ht
    exact ⟨(hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
      Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩
  · rw [flow_zero, hf]

lemma small_flow (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContinuousAt (evolve hc) p := by
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one ((spray_C1 h).contDiffAt (x := x))
  obtain ⟨f, hf, cf⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let U := ball x (r : ℝ) ×ˢ Ioo (0 - ε) (0 + ε)
  have ho : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have h₀ : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := by simp [hε]
  have hu : (x, (0 : ℝ)) ∈ U := ⟨mem_ball_self (by exact_mod_cast hr), h₀⟩
  have he : EqOn (evolve hc) f U := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain ⟨hi, hd⟩ := hf y (ball_subset_closedBall hy)
    exact flow_agrees h hc h₀ hi hd ht
  have cc : ContinuousOn f U := cf.mono
    (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  exact (ho.eventually_mem hu).mono fun _ hp => (cc.congr he).continuousAt (ho.mem_nhds hp)

lemma flow_propagate (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (s t : ℝ) (hs : ContinuousAt (evolve hc) (x, s))
    (ht : ContinuousAt (evolve hc) (flow hc x s, t - s)) :
    ContinuousAt (evolve hc) (x, t) := by
  let u := fun p : Phase × ℝ => (p.1, s)
  let v := fun p : Phase × ℝ => p.2 - s
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  have hh : ContinuousAt (fun p => (evolve hc (u p), v p)) (x, t) :=
    by
      have ch : ContinuousAt (evolve hc) (u (x, t)) := hs
      exact (ch.comp cu.continuousAt).prodMk cv.continuousAt
  have he : evolve hc = evolve hc ∘ (fun p => (evolve hc (u p), v p)) := by
    funext p
    simp only [Function.comp_apply, u, v, evolve, ← flow_add h, add_sub_cancel]
  have hcomp : ContinuousAt (evolve hc) ((fun p => (evolve hc (u p), v p)) (x,t)) := ht
  exact (continuousAt_congr (Filter.EventuallyEq.of_eq he)).mpr (hcomp.comp (f := fun p => (evolve hc (u p), v p)) (x := (x,t)) hh)

theorem flow_continuous (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) :
    Continuous (evolve hc) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, t⟩
  let S := {s : ℝ | ContinuousAt (evolve hc) (x, s)}
  have local_eq (s : ℝ) : ∀ᶠ r in 𝓝 s, r ∈ S ↔ s ∈ S := by
    have cf : Continuous (flow hc x) :=
      continuous_iff_continuousAt.mpr fun y => (flow_deriv hc x y).continuousAt
    have h₁ : Tendsto (fun r => (flow hc x s, r - s)) (𝓝 s) (𝓝 (flow hc x s, (0 : ℝ))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h₂ : Tendsto (fun r => (flow hc x r, s - r)) (𝓝 s) (𝓝 (flow hc x s, (0 : ℝ))) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h₁.eventually (small_flow h hc _), h₂.eventually (small_flow h hc _)]
      with r hr hs
    exact ⟨fun h' => flow_propagate h hc x r s h' hs,
      fun h' => flow_propagate h hc x s r h' hr⟩
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs =>
    (local_eq s).mono fun _ he => he.mpr hs
  have hc' : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs =>
    (local_eq s).mono fun _ he => mt he.mp hs)
  have hall : S = univ := IsClopen.eq_univ ⟨hc', ho⟩ ⟨0, (small_flow h hc x).self_of_nhds⟩
  exact (show t ∈ S by rw [hall]; trivial)

end
end Plane283476

/-! Parallel classes of complete geodesics as sets of points. -/

namespace Plane283476
open OMA.S_mo_283476 Set
noncomputable section
variable {g : MetricData} {A B C : Set V} {p : V}

def Line (g : MetricData) (A : Set V) : Prop :=
  ∃ γ : ℝ → V, IsCompleteGeodesic g γ ∧ range γ = A

def Parallel (A B : Set V) : Prop := A = B ∨ Disjoint A B

lemma Parallel.symm (h : Parallel A B) : Parallel B A :=
  h.elim (fun e => Or.inl e.symm) (fun d => Or.inr d.symm)

lemma Line.at_point (h : IsRiemannianMetric g) (hA : Line g A) (hp : p ∈ A) :
    ∃ γ : ℝ → V, IsCompleteGeodesic g γ ∧ γ 0 = p ∧ range γ = A := by
  obtain ⟨γ, hg, rfl⟩ := hA
  obtain ⟨s, rfl⟩ := hp
  exact ⟨affine γ 1 s, affine_complete h hg one_ne_zero s,
    by simp [affine], affine_range γ one_ne_zero s⟩

lemma line_unique (h : IsRiemannianMetric g) (hf : FifthPostulate g) (hA : Line g A)
    (hp : p ∉ A) : ∃! B, Line g B ∧ p ∈ B ∧ Disjoint B A := by
  obtain ⟨γ, hγ, rfl⟩ := hA
  obtain ⟨σ, hσ, hs, hd, hu⟩ := hf γ hγ p hp
  refine ⟨range σ, ⟨⟨σ, hσ, rfl⟩, ⟨0, hs⟩, hd⟩, ?_⟩
  rintro B ⟨hB, hpB, hdB⟩
  obtain ⟨τ, ht, h₀, rfl⟩ := hB.at_point h hpB
  obtain ⟨a, ha, he⟩ := hu τ ht h₀ hdB
  have eq : τ = affine σ a 0 := funext fun t => by simp [affine, he t]
  rw [eq, affine_range σ ha]

lemma parallel_unique (h : IsRiemannianMetric g) (hf : FifthPostulate g) (hA : Line g A)
    (p : V) : ∃! B, Line g B ∧ p ∈ B ∧ Parallel B A := by
  by_cases hp : p ∈ A
  · refine ⟨A, ⟨hA, hp, Or.inl rfl⟩, ?_⟩
    rintro B ⟨_, hpB, he | hd⟩
    · exact he
    · exact (disjoint_left.mp hd hpB hp).elim
  obtain ⟨B, ⟨hB, hb, hd⟩, hu⟩ := line_unique h hf hA hp
  refine ⟨B, ⟨hB, hb, Or.inr hd⟩, ?_⟩
  rintro C ⟨hC, hc, he | hd'⟩
  · exact (hp (he ▸ hc)).elim
  · exact hu C ⟨hC, hc, hd'⟩

lemma parallel_trans (h : IsRiemannianMetric g) (hf : FifthPostulate g)
    (hA : Line g A) (hB : Line g B) (hC : Line g C)
    (hab : Parallel A B) (hbc : Parallel B C) : Parallel A C := by
  by_cases hd : Disjoint A C
  · exact Or.inr hd
  obtain ⟨x, ha, hc⟩ := not_disjoint_iff.mp hd
  exact Or.inl ((parallel_unique h hf hB x).unique ⟨hA, ha, hab⟩ ⟨hC, hc, hbc.symm⟩)

def leaf (h : IsRiemannianMetric g) (hf : FifthPostulate g) (hA : Line g A) (p : V) :=
  (parallel_unique h hf hA p).exists.choose

lemma leaf_spec (h : IsRiemannianMetric g) (hf : FifthPostulate g) (hA : Line g A) (p : V) :
    Line g (leaf h hf hA p) ∧ p ∈ leaf h hf hA p ∧ Parallel (leaf h hf hA p) A :=
  (parallel_unique h hf hA p).exists.choose_spec

lemma leaf_eq (h : IsRiemannianMetric g) (hf : FifthPostulate g) (hA : Line g A) (p q : V) :
    q ∈ leaf h hf hA p ↔ leaf h hf hA q = leaf h hf hA p := by
  have hp := leaf_spec h hf hA p
  have hq := leaf_spec h hf hA q
  constructor
  · exact fun hmem => (parallel_unique h hf hA q).unique hq ⟨hp.1, hmem, hp.2.2⟩
  · intro he
    rw [← he]
    exact hq.2.1

lemma transverse_leaves (h : IsRiemannianMetric g) (hf : FifthPostulate g)
    (hA : Line g A) (hB : Line g B) (hab : ¬ Parallel A B) (p q : V) :
    ¬ Parallel (leaf h hf hA p) (leaf h hf hB q) := by
  have hp := leaf_spec h hf hA p
  have hq := leaf_spec h hf hB q
  intro he
  exact hab (parallel_trans h hf hA hq.1 hB
    (parallel_trans h hf hA hp.1 hq.1 hp.2.2.symm he) hq.2.2)

lemma transverse_meet (h : IsRiemannianMetric g) (hf : FifthPostulate g)
    (hA : Line g A) (hB : Line g B) (hab : ¬ Parallel A B) (p q : V) :
    ∃ x, x ∈ leaf h hf hA p ∧ x ∈ leaf h hf hB q :=
  not_disjoint_iff.mp fun d => transverse_leaves h hf hA hB hab p q (Or.inr d)

lemma transverse_velocity (h : IsRiemannianMetric g) {γ σ : ℝ → V}
    (hγ : IsCompleteGeodesic g γ) (hσ : IsCompleteGeodesic g σ)
    (hne : range γ ≠ range σ) {s t : ℝ} (hp : γ s = σ t) (a : ℝ) :
    deriv γ s ≠ a • deriv σ t := by
  intro hv
  have ha : a ≠ 0 := by
    rintro rfl
    exact regular h hγ s (by simpa using hv)
  have eq : affine γ 1 s = affine σ a t := by
    apply geodesic_unique h (affine_geodesic hγ.1 1 s) (affine_geodesic hσ.1 a t) (s := 0)
    · simpa [affine] using hp
    · simpa only [affine_deriv hγ.1, affine_deriv hσ.1, mul_zero, zero_add, one_smul] using hv
  exact hne (by rw [← affine_range γ one_ne_zero s, eq, affine_range σ ha])

end
end Plane283476

/-! A limit of geodesics avoiding a regular curve cannot cross it transversely. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter
open scoped Topology
noncomputable section

variable {g : MetricData}

/-- A simple zero persists under continuous perturbation. -/
lemma persists {F : Phase × ℝ → ℝ} {x : Phase} {d : ℝ}
    (hc : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContinuousAt F p)
    (hf : F (x, 0) = 0) (hd : HasDerivAt (fun t => F (x, t)) d 0)
    (hn : d ≠ 0) {U : Set (Phase × ℝ)} (hu : U ∈ 𝓝 (x, (0 : ℝ))) :
    ∀ᶠ y in 𝓝 x, ∃ t, (y, t) ∈ U ∧ F (y, t) = 0 := by
  obtain ⟨s, hs, v, hv, hsub⟩ := mem_nhds_prod_iff.mp (inter_mem hu hc)
  obtain ⟨a, b, h₀, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  have hv' : Ioo a b ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h₀
  have neg : ∃ t ∈ Ioo a b, F (x, t) < 0 := by
    by_contra! h
    apply hn
    apply IsLocalMin.hasDerivAt_eq_zero _ hd
    exact eventually_of_mem hv' fun t ht => hf.trans_le (h t ht)
  have pos : ∃ t ∈ Ioo a b, 0 < F (x, t) := by
    by_contra! h
    apply hn
    apply IsLocalMax.hasDerivAt_eq_zero _ hd
    exact eventually_of_mem hv' fun t ht => (h t ht).trans_eq hf.symm
  obtain ⟨l, hl, hneg⟩ := neg
  obtain ⟨r, hr, hpos⟩ := pos
  have ch (t : ℝ) (ht : t ∈ Ioo a b) : ContinuousAt (fun y => F (y, t)) x := by
    have cp : ContinuousAt F (x, t) := (hsub (mk_mem_prod (mem_of_mem_nhds hs) (hi ht))).2
    exact cp.comp (f := fun y => (y, t)) (by fun_prop)
  filter_upwards [hs, (ch l hl).eventually (gt_mem_nhds hneg),
    (ch r hr).eventually (lt_mem_nhds hpos)] with y hy h₁ h₂
  have cy : ContinuousOn (fun t => F (y, t)) (Ioo a b) := by
    intro t ht
    have cp : ContinuousAt F (y, t) := (hsub (mk_mem_prod hy (hi ht))).2
    exact (cp.comp (f := fun u => (y, u)) (x := t) (by fun_prop)).continuousWithinAt
  obtain ⟨t, ht, he⟩ := isPreconnected_Ioo.intermediate_value hl hr cy
    (show (0 : ℝ) ∈ Icc (F (y, l)) (F (y, r)) from ⟨le_of_lt h₁, le_of_lt h₂⟩)
  exact ⟨t, (hsub (mk_mem_prod hy (hi ht))).1, he⟩

end
end Plane283476

/-! Tangency and limits of disjoint geodesics. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter
open scoped Topology
noncomputable section
variable {g : MetricData}

def ray (hc : IsGeodesicallyComplete g) (z : Phase) (t : ℝ) : V := (flow hc z t).1

def avoiding (hc : IsGeodesicallyComplete g) (A : Set V) :=
  {z : Phase | Disjoint (range (ray hc z)) A}

lemma ray_initial (hc : IsGeodesicallyComplete g) (z : Phase) :
    ray hc z 0 = z.1 ∧ HasDerivAt (ray hc z) z.2 0 :=
  ⟨congrArg Prod.fst (flow_zero hc z),
    by
      change HasDerivAt (hc z.1 z.2).choose z.2 0
      have ht := velocity (hc z.1 z.2).choose_spec.1 0
      rw [(hc z.1 z.2).choose_spec.2.2] at ht
      exact ht⟩

lemma limit_tangent (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {γ : ℝ → V} (hg : IsCompleteGeodesic g γ) {s : ℝ} {v : V}
    (hz : (γ s, v) ∈ closure (avoiding hc (range γ))) :
    ∃ a : ℝ, v = a • deriv γ s := by
  obtain ⟨i, hi⟩ : ∃ i, deriv γ s i ≠ 0 := Function.ne_iff.mp (regular h hg s)
  let f := fun t => γ t i
  have cf : ContDiff ℝ 2 f := contDiff_pi.mp hg.1.1 i
  have df : HasStrictDerivAt f (deriv γ s i) s := by
    have he : deriv f s = deriv γ s i := (hasDerivAt_pi.mp (velocity hg.1 s) i).deriv
    rw [← he]
    exact cf.contDiffAt.hasStrictDerivAt (by norm_num)
  let u := df.localInverse f _ _ hi
  have hu : u (f s) = s := (df.eventually_left_inverse hi).self_of_nhds
  have du : HasDerivAt u (deriv γ s i)⁻¹ (f s) := (df.to_localInverse hi).hasDerivAt
  have cu : ∀ᶠ r in 𝓝 (f s), ContinuousAt u r := by
    let e' := (df.hasStrictFDerivAt_equiv hi).toOpenPartialHomeomorph f
    have ht : f s ∈ e'.target := (df.hasStrictFDerivAt_equiv hi).image_mem_toOpenPartialHomeomorph_target
    exact (e'.open_target.eventually_mem ht).mono fun _ hr => e'.symm.continuousAt hr
  let z : Phase := (γ s, v)
  let X := fun p : Phase × ℝ => (evolve hc p).1
  have cx : Continuous X := (flow_continuous h hc).fst
  have h₀ : X (z, 0) = γ s := (ray_initial hc z).1
  have dx₀ : HasDerivAt (fun t => X (z,t)) v 0 := (ray_initial hc z).2
  have ci : Continuous fun p => X p i := (continuous_apply i).comp cx
  have ti : Tendsto (fun p => X p i) (𝓝 (z,(0 : ℝ))) (𝓝 (f s)) :=
    ci.tendsto' _ _ (by rw [h₀])
  refine ⟨(deriv γ s i)⁻¹ * v i, ?_⟩
  ext j
  by_cases hij : j = i
  · subst j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  let F := fun p : Phase × ℝ => X p j - γ (u (X p i)) j
  have cF : ∀ᶠ p in 𝓝 (z, (0 : ℝ)), ContinuousAt F p := by
    filter_upwards [ti.eventually cu] with p hp
    have cj : Continuous fun t => γ t j := (continuous_apply j).comp hg.1.1.continuous
    exact ((continuous_apply j).comp cx).continuousAt.sub
      (cj.continuousAt.comp (hp.comp (f := fun q => X q i) (x := p) ci.continuousAt))
  have h₁ : u (X (z,0) i) = s := by rw [h₀]; exact hu
  have hF : F (z,0) = 0 := sub_eq_zero.mpr (by rw [h₁, h₀])
  have hdu : HasDerivAt u (deriv γ s i)⁻¹ (X (z,0) i) := by rw [h₀]; exact du
  have hdj : HasDerivAt (fun t => γ t j) (deriv γ s j) (u (X (z,0) i)) := by
    rw [h₁]
    exact hasDerivAt_pi.mp (velocity hg.1 s) j
  have dF : HasDerivAt (fun t => F (z,t))
      (v j - deriv γ s j * ((deriv γ s i)⁻¹ * v i)) 0 :=
    (hasDerivAt_pi.mp dx₀ j).sub (hdj.comp (h := fun t => u (X (z,t) i)) 0 (hdu.comp (h := fun t => X (z,t) i) 0 (hasDerivAt_pi.mp dx₀ i)))
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_comm _ (deriv γ s j)]
  by_contra hn
  have hh := persists cF hF dF (sub_ne_zero.mpr hn) (ti.eventually (df.eventually_right_inverse hi))
  obtain ⟨y, ⟨t, ht, he⟩, hy⟩ := mem_closure_iff_nhds.mp hz _ hh
  apply disjoint_range_iff.mp hy t (u (X (y,t) i))
  ext k
  have hk : k = i ∨ k = j := by omega
  rcases hk with rfl | rfl
  · exact Eq.symm ht
  · exact sub_eq_zero.mp he

end
end Plane283476

/-! The parallel class of a line is determined by the closure of its disjoint trajectories. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric
open scoped Topology
noncomputable section

variable {g : MetricData} {γ : ℝ → V} {A : Set V}

lemma ray_geodesic (hc : IsGeodesicallyComplete g) (z : Phase) : IsGeodesic g (ray hc z) :=
  (hc z.1 z.2).choose_spec.1

lemma ray_eq (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hg : IsGeodesic g γ) (z : Phase) (hp : γ 0 = z.1) (hv : deriv γ 0 = z.2) :
    ray hc z = γ :=
  geodesic_unique h (ray_geodesic hc z) hg ((ray_initial hc z).1.trans hp.symm)
    ((ray_initial hc z).2.deriv.trans hv.symm)

lemma ray_rescale (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) {a : ℝ} (ha : a ≠ 0) :
    range (ray hc (p, a • v)) = range (ray hc (p, v)) := by
  have hg := ray_geodesic hc (p,v)
  rw [ray_eq h hc (affine_geodesic hg a 0) _ (by
      simp only [affine, mul_zero, add_zero]
      exact (ray_initial hc (p,v)).1) (by
      rw [affine_deriv hg, mul_zero, add_zero, (ray_initial hc (p,v)).2.deriv]),
    affine_range _ ha]

lemma avoiding_limit (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (p : V) :
    ∃ v : V, v ≠ 0 ∧ (p,v) ∈ closure (avoiding hc (range γ)) := by
  have hd : Dense (range γ)ᶜ :=
    (hg.1.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).dense_compl_range_of_finrank_lt_finrank
      (by simp)
  obtain ⟨x, hx, hp⟩ := mem_closure_iff_seq_limit.mp (hd p)
  have step (n : ℕ) : ∃ v : V, v ∈ sphere (0 : V) 1 ∧ (x n, v) ∈ avoiding hc (range γ) := by
    obtain ⟨σ, hs, he, hd', _⟩ := hf γ hg (x n) (hx n)
    have hn := norm_ne_zero_iff.mpr hs.2
    refine ⟨‖deriv σ 0‖⁻¹ • deriv σ 0, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · change Disjoint (range (ray hc _)) _
      rw [ray_rescale h hc _ _ (inv_ne_zero hn), ray_eq h hc hs.1 _ he rfl]
      exact hd'
  choose v hv ha using step
  obtain ⟨w, hw, φ, hm, hw'⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hv
  refine ⟨w, norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).trans_ne one_ne_zero), ?_⟩
  exact mem_closure_of_tendsto ((hp.comp hm.tendsto_atTop).prodMk_nhds hw')
    (Eventually.of_forall fun n => ha (φ n))

lemma state_approximable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (s : ℝ) :
    state γ s ∈ closure (avoiding hc (range γ)) := by
  obtain ⟨w, hw, hw'⟩ := avoiding_limit h hc hf hg (γ s)
  obtain ⟨a, ha⟩ := limit_tangent h hc hg hw'
  have hn : a ≠ 0 := by
    rintro rfl
    exact hw (by simpa using ha)
  let R := fun z : Phase => (z.1, a⁻¹ • z.2)
  have cr : Continuous R := by unfold R; fun_prop
  have hm : MapsTo R (avoiding hc (range γ)) (avoiding hc (range γ)) := by
    rintro ⟨p,v⟩ hv
    change Disjoint (range (ray hc (p, a⁻¹ • v))) (range γ)
    rw [ray_rescale h hc p v (inv_ne_zero hn)]
    exact hv
  have eq : R (γ s, w) = state γ s := by simp only [R, state, ha, inv_smul_smul₀ hn]
  rw [← eq]
  exact hm.closure cr hw'

theorem no_transverse_return (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) {s t : ℝ} (he : γ s = γ t) :
    ∃ a : ℝ, deriv γ s = a • deriv γ t := by
  have hh := state_approximable h hc hf hg s
  unfold state at hh
  rw [he] at hh
  exact limit_tangent h hc hg hh

lemma avoiding_shift (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (A : Set V) (s : ℝ) : MapsTo (fun z => flow hc z s) (avoiding hc A) (avoiding hc A) := by
  intro z hz
  apply Disjoint.mono_left _ (show Disjoint (range (ray hc z)) A from hz)
  rintro _ ⟨t, rfl⟩
  exact ⟨s + t, by simp only [ray, flow_add h]⟩

theorem closure_parallel (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hg : IsCompleteGeodesic g γ) {z : Phase} (hn : z.2 ≠ 0)
    (hz : z ∈ closure (avoiding hc (range γ))) :
    Parallel (range (ray hc z)) (range γ) := by
  by_cases hd : Disjoint (range (ray hc z)) (range γ)
  · exact Or.inr hd
  have he := mt disjoint_range_iff.mpr hd
  push Not at he
  obtain ⟨t, s, he⟩ := he
  have hp : ray hc z t = γ s := he
  have hs : IsCompleteGeodesic g (ray hc z) :=
    ⟨ray_geodesic hc z, by rw [(ray_initial hc z).2.deriv]; exact hn⟩
  have cf : Continuous (fun y => flow hc y t) :=
    (flow_continuous h hc).comp (show Continuous (fun y : Phase => (y,t)) by fun_prop)
  have hh := (avoiding_shift h hc (range γ) t).closure cf hz
  change (ray hc z t, deriv (ray hc z) t) ∈ closure (avoiding hc (range γ)) at hh
  rw [hp] at hh
  obtain ⟨a, ha⟩ := limit_tangent h hc hg hh
  exact Or.inl (Classical.byContradiction fun ne => transverse_velocity h hs hg ne hp a ha)

lemma ray_complete (hc : IsGeodesicallyComplete g) {z : Phase} (hn : z.2 ≠ 0) :
    IsCompleteGeodesic g (ray hc z) :=
  ⟨ray_geodesic hc z, by rw [(ray_initial hc z).2.deriv]; exact hn⟩

theorem parallel_iff_closure (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) {z : Phase} (hn : z.2 ≠ 0) :
    Parallel (range (ray hc z)) (range γ) ↔ z ∈ closure (avoiding hc (range γ)) := by
  refine ⟨?_, closure_parallel h hc hg hn⟩
  rintro (he | hd)
  · have hs := state_approximable h hc hf (ray_complete hc hn) 0
    unfold state at hs
    rw [he, (ray_initial hc z).1, (ray_initial hc z).2.deriv] at hs
    exact hs
  · exact subset_closure (show z ∈ avoiding hc (range γ) from hd)

theorem parallel_velocity_unique (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) {x v w : V}
    (hv : v ≠ 0) (hw : w ≠ 0)
    (pv : Parallel (range (ray hc (x,v))) (range γ))
    (pw : Parallel (range (ray hc (x,w))) (range γ)) :
    ∃ a : ℝ, v = a • w := by
  have gv := ray_complete hc (z := (x,v)) hv
  have gw := ray_complete hc (z := (x,w)) hw
  have eq : range (ray hc (x,v)) = range (ray hc (x,w)) :=
    (parallel_unique h hf (show Line g (range γ) from ⟨γ, hg, rfl⟩) x).unique
      ⟨⟨_, gv, rfl⟩, ⟨0, (ray_initial hc (x,v)).1⟩, pv⟩
      ⟨⟨_, gw, rfl⟩, ⟨0, (ray_initial hc (x,w)).1⟩, pw⟩
  have hz := state_approximable h hc hf gv 0
  unfold state at hz
  rw [eq, (ray_initial hc (x,v)).1, (ray_initial hc (x,v)).2.deriv] at hz
  have ht : (ray hc (x,w) 0, v) ∈ closure (avoiding hc (range (ray hc (x,w)))) := by
    rw [(ray_initial hc (x,w)).1]
    exact hz
  have result := limit_tangent h hc gw ht
  rw [(ray_initial hc (x,w)).2.deriv] at result
  exact result

end
end Plane283476

/-! Scalar Jacobi comparison and the equality case of the Riccati energy estimate. -/

namespace Plane283476
open OMA.S_mo_283476 MeasureTheory
noncomputable section

def Jacobi (K j : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt j (deriv j t) t ∧ HasDerivAt (deriv j) (-K t * j t) t

variable {K j k : ℝ → ℝ}

def W (j k : ℝ → ℝ) (t : ℝ) := deriv j t * k t - j t * deriv k t

lemma wronskian_constant (hj : Jacobi K j) (hk : Jacobi K k) (s t : ℝ) :
    W j k s = W j k t := by
  have hd (x : ℝ) : HasDerivAt (W j k) 0 x := by
    have h := ((hj x).2.mul (hk x).1).sub ((hj x).1.mul (hk x).2)
    convert! h using 1
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s t

theorem disconjugacy (hj : Jacobi K j) (hk : Jacobi K k) (hp : ∀ t, 0 < k t)
    {a b : ℝ} (hab : a < b) (ha : j a = 0) (hb : j b = 0) : j = 0 := by
  have hd (t : ℝ) : HasDerivAt (j / k) (W j k t / k t ^ 2) t :=
    (hj t).1.div (hk t).1 (hp t).ne'
  have hc : Continuous (j / k) := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_zero (f' := fun t => W j k t / k t ^ 2)
    hab hc.continuousOn (by simp [ha, hb]) (fun t _ => hd t)
  have hw := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero 2 (hp c).ne')
  have hz (x : ℝ) : deriv (j / k) x = 0 := by
    rw [(hd x).deriv, wronskian_constant hj hk x c, hw, zero_div]
  funext x
  have heq := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) hz x a
  simp only [Pi.div_apply, ha, zero_div] at heq
  exact (div_eq_zero_iff.mp heq).resolve_right (hp x).ne'

lemma logarithmic_deriv (hj : Jacobi K j) (hp : ∀ t, 0 < j t) (t : ℝ) :
    HasDerivAt (deriv j / j) (-((deriv j t / j t) ^ 2) - K t) t := by
  convert! (hj t).2.div (hj t).1 (hp t).ne' using 1
  have hn := (hp t).ne'
  field_simp
  ring

variable {g : MetricData}

lemma smooth_curvature (h : IsRiemannianMetric g) : Smooth (curvature h) := by
  let F := frame h
  have d : Smooth (wedge F.a F.b) :=
    ((F.ha.clm_apply contDiff_const).mul (F.hb.clm_apply contDiff_const)).sub
      ((F.ha.clm_apply contDiff_const).mul (F.hb.clm_apply contDiff_const))
  exact (smooth_curl (smooth_spin F)).neg.div d (fun x => (F.orient x).ne')

/-- A Riccati solution defined along almost every complete orbit. The measure may
be supported on the unit tangent bundle inside the full phase space. -/
def Riccati (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (μ : Measure Phase) (U : Phase → ℝ) : Prop :=
  ∀ᵐ z ∂μ, ∀ t : ℝ, HasDerivAt (fun s => U (flow hc z s))
    (-(U (flow hc z t) ^ 2) - curvature h (flow hc z t).1) t

lemma zero_on_orbits (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {μ : Measure Phase} {U : Phase → ℝ} (hu : Riccati h hc μ U)
    (hinv : ∀ t, MeasurePreserving (fun z => flow hc z t) μ μ)
    (hz : ∀ᵐ z ∂μ, U z = 0) : ∀ᵐ z ∂μ, curvature h z.1 = 0 := by
  have hq : ∀ᵐ z ∂μ, ∀ q : ℚ, U (flow hc z q) = 0 :=
    ae_all_iff.mpr fun q => (hinv q).quasiMeasurePreserving.ae hz
  filter_upwards [hq, hu] with z hqz hdz
  have c : Continuous (fun s => U (flow hc z s)) :=
    continuous_iff_continuousAt.mpr fun t => (hdz t).continuousAt
  have he : (fun s => U (flow hc z s)) = fun _ => (0 : ℝ) :=
    Rat.denseRange_cast.equalizer c continuous_const (funext hqz)
  have hd := hdz 0
  have h₀ : U (flow hc z 0) = 0 := congrFun he 0
  rw [he, h₀, flow_zero] at hd
  simpa using hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem euclidean_of_zero_energy (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {μ : Measure Phase} [Measure.IsOpenPosMeasure (μ.map Prod.fst)]
    {U : Phase → ℝ} (hu : Riccati h hc μ U)
    (hinv : ∀ t, MeasurePreserving (fun z => flow hc z t) μ μ)
    (hi : Integrable (fun z => U z ^ 2) μ) (he : ∫ z, U z ^ 2 ∂μ = 0) :
    IsEuclideanPlane g := by
  have hz : ∀ᵐ z ∂μ, U z = 0 := by
    have hz' := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (U z)) hi).mp he
    filter_upwards [hz'] with z hz
    exact sq_eq_zero_iff.mp hz
  have hk := (smooth_curvature h).continuous
  have hm : ∀ᵐ x ∂μ.map Prod.fst, curvature h x = 0 :=
    (ae_map_iff measurable_fst.aemeasurable (isClosed_eq hk continuous_const).measurableSet).mpr
      (zero_on_orbits h hc hu hinv hz)
  have hall : curvature h = fun _ => (0 : ℝ) :=
    Measure.eq_of_ae_eq (μ := μ.map Prod.fst) hm hk continuous_const
  exact euclidean_of_flat h hc (congrFun hall)

/-- An upper bound by the Euclidean area ratio suffices if the integrated
Riccati estimate holds for the same ratio. -/
theorem euclidean_of_area_bound (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {μ : Measure Phase} [Measure.IsOpenPosMeasure (μ.map Prod.fst)]
    {U : Phase → ℝ} (hu : Riccati h hc μ U)
    (hinv : ∀ t, MeasurePreserving (fun z => flow hc z t) μ μ)
    (hi : Integrable (fun z => U z ^ 2) μ) {ratio : ℝ}
    (bound : (∫ z, U z ^ 2 ∂μ) ≤ 2 * (ratio - Real.pi))
    (small : ratio ≤ Real.pi) : IsEuclideanPlane g := by
  apply euclidean_of_zero_energy h hc hu hinv hi
  exact le_antisymm (bound.trans (by linarith)) (integral_nonneg fun z => sq_nonneg (U z))

lemma curvature_continuous_along (h : IsRiemannianMetric g)
    (hc : IsGeodesicallyComplete g) :
    Continuous (fun p : Phase × ℝ => curvature h (flow hc p.1 p.2).1) :=
  (smooth_curvature h).continuous.comp (flow_continuous h hc).fst

lemma jacobi_ratio_constant (hj : Jacobi K j) (hk : Jacobi K k)
    (hp : ∀ t, 0 < k t) (h₀ : W j k 0 = 0) (x : ℝ) :
    j x / k x = j 0 / k 0 := by
  have hd (t : ℝ) : HasDerivAt (j / k) 0 t := by
    have hc : HasDerivAt (j / k) (W j k t / k t ^ 2) t :=
      (hj t).1.div (hk t).1 (hp t).ne'
    rwa [wronskian_constant hj hk t 0, h₀, zero_div] at hc
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0

end
end Plane283476

/-! Uniform first variation on short intervals, using a maximum norm estimate. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

abbrev TangentMap := Phase →L[ℝ] Phase

lemma short_bound {u v : ℝ → Phase} {d K b : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hk : 0 ≤ K) (hs : K * d ≤ 1/2) (hb : 0 ≤ b)
    (hu : ∀ t ∈ Icc (-d) d, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Icc (-d) d, ‖v t‖ ≤ K * ‖u t‖ + b) {s : ℝ} (ht : s ∈ Icc (-d) d) :
    ‖u s‖ ≤ 2 * (‖u 0‖ + b) := by
  have h₀ : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have cu : ContinuousOn u (Icc (-d) d) := fun t h => (hu t h).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h₀⟩ cu.norm
  have he := (convex_Icc (-d) d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (hu t h).hasDerivWithinAt)
    (fun t h => (hv t h).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show ‖u t‖ ≤ ‖u r‖ from hm h) hk) b)) h₀ hr
  rw [sub_zero, Real.norm_eq_abs] at he
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hr) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hs (norm_nonneg (u r))
  have h₃ := mul_le_mul_of_nonneg_left hd' hb
  have h₄ := norm_le_norm_sub_add (u r) (u 0)
  exact (show ‖u s‖ ≤ ‖u r‖ from hm ht).trans (by nlinarith)

def remainder (g : MetricData) (x y z : Phase) :=
  spray g y - spray g z - fderiv ℝ (spray g) x (y - z)

lemma spray_estimate (h : IsRiemannianMetric g) (x : Phase) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ p : Phase × Phase × Phase in 𝓝 (x,x,x),
      ‖remainder g p.1 p.2.1 p.2.2‖ ≤ δ * ‖p.2.1 - p.2.2‖ := by
  have hD := (spray_C1 h).continuous_fderiv one_ne_zero
  have h₁ := ((spray_C1 h).contDiffAt (x := x)).hasStrictFDerivAt one_ne_zero
  have h₂ := h₁.isLittleO.def (half_pos hp)
  have h₃ := hD.continuousAt (x := x) |>.tendsto
  filter_upwards [(continuous_snd.tendsto (x,x,x)).eventually h₂,
    (h₃.comp (continuous_fst.tendsto (x,x,x))).eventually
      (ball_mem_nhds _ (half_pos hp))] with p ha hb
  obtain ⟨w,y,z⟩ := p
  let A := fderiv ℝ (spray g)
  have hc : ‖A x - A w‖ ≤ δ / 2 := by rw [← dist_eq_norm, dist_comm]; exact le_of_lt hb
  have he : remainder g w y z = remainder g x y z + (A x - A w) (y-z) := by
    simp only [remainder, A, sub_apply]
    abel
  change ‖remainder g w y z‖ ≤ δ * ‖y-z‖
  rw [he]
  apply (norm_add_le _ _).trans
  have hh := ((A x - A w).le_opNorm (y-z)).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  exact (add_le_add ha hh).trans (by dsimp only; linarith)

lemma compact_eventually {X : Type} [TopologicalSpace X] {x : X} {s : Set ℝ}
    (hs : IsCompact s) {P : X × ℝ → Prop}
    (hp : ∀ t ∈ s, ∀ᶠ p in 𝓝 (x,t), P p) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ s, P (y,t) := by
  have hsub : {x} ×ˢ s ⊆ interior {p | P p} := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change y = x at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (hp t ht)
  obtain ⟨U,W,ho,_,hu,hv,he⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hsub
  exact (ho.eventually_mem (hu rfl)).mono fun y hy t ht =>
    interior_subset (s := {p | P p}) (he (show (y,t) ∈ U ×ˢ W from ⟨hy,hv ht⟩))

lemma flow_estimate (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (d : ℝ) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ p : Phase × Phase in 𝓝 (x,x), ∀ t ∈ Icc (-d) d,
      ‖remainder g (flow hc x t) (flow hc p.1 t) (flow hc p.2 t)‖ ≤
        δ * ‖flow hc p.1 t - flow hc p.2 t‖ := by
  let F := fun p : (Phase × Phase) × ℝ =>
    (flow hc x p.2, flow hc p.1.1 p.2, flow hc p.1.2 p.2)
  have cf : Continuous F := by
    have c := flow_continuous h hc
    exact (c.comp (continuous_const.prodMk continuous_snd)).prodMk
      ((c.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
        (c.comp (continuous_fst.snd.prodMk continuous_snd)))
  let P := fun p : Phase × Phase × Phase =>
    ‖remainder g p.1 p.2.1 p.2.2‖ ≤ δ * ‖p.2.1 - p.2.2‖
  apply compact_eventually (P := P ∘ F) isCompact_Icc
  intro t _
  have hh : ∀ᶠ p in 𝓝 (F ((x,x),t)), P p := spray_estimate h (flow hc x t) hp
  exact (cf.tendsto ((x,x),t)).eventually hh

lemma variation_strict (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (L : ℝ → TangentMap) (h₀ : L 0 = ContinuousLinearMap.id ℝ Phase)
    {d K : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hk : 0 ≤ K) (hs : K * d ≤ 1/2)
    (hb : ∀ t ∈ Icc (-d) d, ‖fderiv ℝ (spray g) (flow hc x t)‖ + 1 ≤ K)
    (hl : ∀ t ∈ Icc (-d) d, HasDerivAt L
      ((fderiv ℝ (spray g) (flow hc x t)).comp (L t)) t)
    {s : ℝ} (ht : s ∈ Icc (-d) d) :
    HasStrictFDerivAt (fun y => flow hc y s) (L s) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hp
  let δ := min 1 (c/4)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [flow_estimate h hc x d hδ] with p he
  let u := fun t => flow hc p.1 t - flow hc p.2 t
  let v := fun t => spray g (flow hc p.1 t) - spray g (flow hc p.2 t)
  let A := fun t => fderiv ℝ (spray g) (flow hc x t)
  have du (t : ℝ) : HasDerivAt u (v t) t := (flow_deriv hc _ t).sub (flow_deriv hc _ t)
  have hu : u 0 = p.1 - p.2 := by simp only [u, flow_zero]
  have herr (t) (h' : t ∈ Icc (-d) d) : ‖v t - A t (u t)‖ ≤ δ * ‖u t‖ := he t h'
  have hA (t) (h' : t ∈ Icc (-d) d) (w : Phase) :
      ‖A t w‖ ≤ (K-1) * ‖w‖ :=
    ((A t).le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (hb t h'))
      (norm_nonneg _))
  have hv (t) (h' : t ∈ Icc (-d) d) : ‖v t‖ ≤ K * ‖u t‖ + 0 := by
    have hh := (norm_le_norm_sub_add (v t) (A t (u t))).trans
      (add_le_add (herr t h') (hA t h' _))
    nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_left _ _) (norm_nonneg (u t))]
  let w := p.1 - p.2
  have hsize (t) (h' : t ∈ Icc (-d) d) : ‖u t‖ ≤ 2 * ‖w‖ := by
    simpa only [hu, add_zero] using short_bound hd hd' hk hs le_rfl (fun r _ => du r) hv h'
  let R := fun t => u t - L t w
  let S := fun t => v t - A t (L t w)
  have dr (t) (h' : t ∈ Icc (-d) d) : HasDerivAt R (S t) t := by
    have hh := (du t).sub ((hl t h').clm_apply (hasDerivAt_const t w))
    simp only [map_zero, add_zero] at hh
    exact hh
  have ds (t) (h' : t ∈ Icc (-d) d) : ‖S t‖ ≤ K * ‖R t‖ + δ * (2 * ‖w‖) := by
    have eq : S t = A t (R t) + (v t - A t (u t)) := by
      simp only [R,S,map_sub]
      abel
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add ((hA t h' _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      ((herr t h').trans (mul_le_mul_of_nonneg_left (hsize t h') hδ.le)))
  have hR : R 0 = 0 := by simp [R,h₀,hu,w]
  have hh := short_bound hd hd' hk hs (by positivity) dr ds ht
  rw [hR, norm_zero] at hh
  change ‖R s‖ ≤ c * ‖w‖
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ c/4 from min_le_right _ _) (norm_nonneg w)])

end
end Plane283476

/-! Strict differentiation of the geodesic flow and its variational equation. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def tangentSpray (g : MetricData) (p : Phase × TangentMap) :=
  (spray g p.1, (fderiv ℝ (spray g) p.1).comp p.2)

def linFlow (hc : IsGeodesicallyComplete g) (x : Phase) (t : ℝ) :=
  fderiv ℝ (fun y => flow hc y t) x

lemma tangent_smooth (h : IsRiemannianMetric g) : ContDiff ℝ 1 (tangentSpray g) := by
  have hd := (contDiff_infty_iff_fderiv.mp (smooth_spray h)).2
  have hd' : ContDiff ℝ 1 (fderiv ℝ (spray g)) :=
    hd.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp))
  exact ((spray_C1 h).comp contDiff_fst).prodMk
    ((hd'.comp contDiff_fst).clm_comp contDiff_snd)

lemma local_variation (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) : ∃ d > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∃ L : ℝ → TangentMap,
      L 0 = ContinuousLinearMap.id ℝ Phase ∧ ∀ t ∈ Icc (-d) d,
        HasStrictFDerivAt (fun z => flow hc z t) (L t) y ∧
        HasDerivAt L ((fderiv ℝ (spray g) (flow hc y t)).comp (L t)) t := by
  let I := ContinuousLinearMap.id ℝ Phase
  obtain ⟨r,hr,ε,hε,H⟩ := ((tangent_smooth h).contDiffAt (x := (x,I))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  let f := fun p : Phase × ℝ => ‖fderiv ℝ (spray g) (evolve hc p)‖ + 1
  have cf : Continuous f := (((spray_C1 h).continuous_fderiv one_ne_zero).comp
    (flow_continuous h hc)).norm.add continuous_const
  let K := f (x,0) + 1
  have hk : 0 < K := by unfold K f; positivity
  obtain ⟨U,hU,W,hW,hsub⟩ := mem_nhds_prod_iff.mp
    (cf.continuousAt (x := (x,0)) |>.eventually (gt_mem_nhds (show f (x,0) < K by
      unfold K; linarith)))
  obtain ⟨a,ha,hW'⟩ := Metric.mem_nhds_iff.mp hW
  let d := min (min (a/2) (ε/2)) (min 1 ((1/2)/K))
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d < a := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    (half_lt_self ha)
  have hd₂ : d < ε := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    (half_lt_self hε)
  have hd₃ : d ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd₄ : K * d ≤ 1/2 := by
    rw [mul_comm, ← le_div_iff₀ hk]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨d,hd,?_⟩
  have ci : Continuous (fun z : Phase => (z,I)) := by fun_prop
  filter_upwards [hU, (ci.tendsto x).eventually (closedBall_mem_nhds _ hr)] with y hy hy'
  obtain ⟨q,hq,dq⟩ := H (y,I) hy'
  let u := fun t => (q t).1
  let L := fun t => (q t).2
  have du (t) (ht : t ∈ Ioo (0-ε) (0+ε)) : HasDerivAt u (spray g (u t)) t :=
    (ContinuousLinearMap.fst ℝ Phase TangentMap).hasFDerivAt.comp_hasDerivAt t (dq t ht)
  have sub (t) (ht : t ∈ Icc (-d) d) : t ∈ Ioo (0-ε) (0+ε) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have eq : EqOn (flow hc y) u (Icc (-d) d) := by
    let b := (d+ε)/2
    have hi' : (0 : ℝ) ∈ Ioo (-b) b := by unfold b; constructor <;> linarith
    have he := flow_agrees h hc hi' (show u 0 = y by simp [u,hq])
      (fun t ht => (du t (by unfold b at ht; constructor <;> linarith [ht.1,ht.2])).hasDerivWithinAt)
    exact he.mono fun t ht => by unfold b; constructor <;> linarith [ht.1,ht.2]
  have dl (t) (ht : t ∈ Icc (-d) d) :
      HasDerivAt L ((fderiv ℝ (spray g) (flow hc y t)).comp (L t)) t := by
    rw [eq ht]
    exact (ContinuousLinearMap.snd ℝ Phase TangentMap).hasFDerivAt.comp_hasDerivAt t (dq t (sub t ht))
  have hb (t) (ht : t ∈ Icc (-d) d) : ‖fderiv ℝ (spray g) (flow hc y t)‖ + 1 ≤ K := by
    have ht' : t ∈ ball (0 : ℝ) a := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact lt_of_le_of_lt (abs_le.mpr ht) hd₁
    exact le_of_lt (show f (y,t) < K from hsub (mk_mem_prod hy (hW' ht')))
  have l₀ : L 0 = I := by simp only [L,hq]
  exact ⟨L,l₀,fun t ht => ⟨variation_strict h hc y L l₀ hd hd₃ hk.le hd₄ hb dl ht,dl t ht⟩⟩

lemma strict_step (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (s t : ℝ)
    (hs : HasStrictFDerivAt (fun y => flow hc y s) (linFlow hc x s) x)
    {A : TangentMap}
    (ht : HasStrictFDerivAt (fun y => flow hc y (t-s)) A (flow hc x s)) :
    HasStrictFDerivAt (fun y => flow hc y t) (A.comp (linFlow hc x s)) x := by
  have hh := ht.comp x hs
  simpa only [← flow_add h, add_sub_cancel] using hh

theorem flow_strict (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (t : ℝ) :
    HasStrictFDerivAt (fun y => flow hc y t) (linFlow hc x t) x := by
  let S := {s : ℝ | HasStrictFDerivAt (fun y => flow hc y s) (linFlow hc x s) x}
  have local_eq (s : ℝ) : ∀ᶠ r in 𝓝 s, r ∈ S ↔ s ∈ S := by
    obtain ⟨d,hd,H⟩ := local_variation h hc (flow hc x s)
    have cf : Continuous (flow hc x) :=
      continuous_iff_continuousAt.mpr fun y => (flow_deriv hc x y).continuousAt
    have step (a b : ℝ) (ha : a ∈ S) (hb : b-a ∈ Icc (-d) d)
        (hv : ∃ L : ℝ → TangentMap, L 0 = ContinuousLinearMap.id ℝ Phase ∧
          ∀ u ∈ Icc (-d) d, HasStrictFDerivAt (fun z => flow hc z u) (L u) (flow hc x a) ∧
          HasDerivAt L ((fderiv ℝ (spray g) (flow hc (flow hc x a) u)).comp (L u)) u) :
        b ∈ S := by
      obtain ⟨L,_,hl⟩ := hv
      have he := strict_step h hc x a b ha (hl _ hb).1
      change HasStrictFDerivAt (fun y => flow hc y b) (fderiv ℝ (fun y => flow hc y b) x) x
      rw [he.hasFDerivAt.fderiv]
      exact he
    filter_upwards [(cf.tendsto s).eventually H, Icc_mem_nhds
      (show s-d < s by linarith) (show s < s+d by linarith)] with r hr h'
    exact ⟨fun hh => step r s hh (by constructor <;> linarith [h'.1,h'.2]) hr,
      fun hh => step s r hh (by constructor <;> linarith [h'.1,h'.2]) H.self_of_nhds⟩
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs =>
    (local_eq s).mono fun _ he => he.mpr hs
  have hcl : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs =>
    (local_eq s).mono fun _ he => mt he.mp hs)
  have h₀ : (0 : ℝ) ∈ S := by
    change HasStrictFDerivAt (fun y => flow hc y 0) (linFlow hc x 0) x
    simp only [linFlow, flow_zero, fderiv_fun_id]
    exact hasStrictFDerivAt_id x
  have hall : S = univ := IsClopen.eq_univ ⟨hcl, ho⟩ ⟨0,h₀⟩
  exact (show t ∈ S by rw [hall]; trivial)

lemma linFlow_zero (hc : IsGeodesicallyComplete g) (x : Phase) :
    linFlow hc x 0 = ContinuousLinearMap.id ℝ Phase := by
  simp only [linFlow, flow_zero, fderiv_fun_id]

theorem linFlow_deriv (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x w : Phase) (s : ℝ) : HasDerivAt (fun t => linFlow hc x t w)
      (fderiv ℝ (spray g) (flow hc x s) (linFlow hc x s w)) s := by
  obtain ⟨d,hd,H⟩ := local_variation h hc (flow hc x s)
  obtain ⟨L,h₀,hl⟩ := H.self_of_nhds
  have dL := (hl 0 ⟨by linarith,hd.le⟩).2
  have dt := (hasDerivAt_id' s).sub_const s
  have hh := (dL.clm_apply (hasDerivAt_const (0 : ℝ) (linFlow hc x s w)))
  rw [flow_zero,h₀, map_zero,add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] at hh
  have ds : HasDerivAt (fun t => t - s) 1 s := dt
  have hs : s-s = 0 := sub_self s
  have ht := (show HasDerivAt (fun t => L t (linFlow hc x s w))
    (fderiv ℝ (spray g) (flow hc x s) (linFlow hc x s w)) (s-s) by rw [hs]; exact hh).scomp (h := fun t => t - s) s ds
  rw [one_smul] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (show s-d < s by linarith)
    (show s < s+d by linarith)] with r hr
  have he := strict_step h hc x s r (flow_strict h hc x s)
    (hl (r-s) (by constructor <;> linarith [hr.1,hr.2])).1
  exact DFunLike.congr_fun he.hasFDerivAt.fderiv w

end
end Plane283476

/-! The connection in the moving coframe. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def detV (u v : V) := u 0 * v 1 - u 1 * v 0

lemma wedge_eval (a b : Form) (x u v : V) :
    a x u * b x v - b x u * a x v = wedge a b x * detV u v := by
  conv_lhs => rw [splitV u, splitV v]
  simp only [wedge,detV,map_add,map_smul,smul_eq_mul]
  ring

lemma curl_eval (a : Form) (x u v : V) :
    fderiv ℝ a x u v - fderiv ℝ a x v u = curl a x * detV u v := by
  conv_lhs => rw [splitV u, splitV v]
  simp only [curl,detV,map_add,map_smul,smul_eq_mul,add_apply,smul_apply]
  ring

lemma gamma_symm (h : IsRiemannianMetric g) (x u v : V) :
    Γ g x u v = Γ g x v u := by
  have eq : G g x 0 1 = G g x 1 0 := by
    ext k
    simp only [G, christoffel, Fin.sum_univ_two]
    have hh (i : Fin 2) : dg g x i 0 1 = dg g x i 1 0 := by
      unfold dg
      rw [show (fun y => g y 0 1) = (fun y => g y 1 0) from funext fun y => h.2.1 y 0 1]
    rw [hh, hh]
    ring
  rw [expand_Γ, expand_Γ, eq]
  module

namespace Frame
variable (F : Frame g)

lemma gram_all (x u v : V) :
    pairing g x u v = F.a x u * F.a x v + F.b x u * F.b x v := by
  conv_rhs => rw [splitV u, splitV v]
  simp only [pairing,dotProduct,Matrix.mulVec,Matrix.of_apply,Fin.sum_univ_two,F.gram,
    map_add,map_smul,smul_eq_mul]
  ring

lemma separate (x : V) {A B : ℝ} (he : ∀ w : V, A * F.a x w + B * F.b x w = 0) :
    A = 0 ∧ B = 0 := by
  have hd := (F.orient x).ne'
  constructor
  · apply (mul_eq_zero.mp (show A * wedge F.a F.b x = 0 by
      unfold wedge
      linear_combination F.b x (e 1) * he (e 0) - F.b x (e 0) * he (e 1))).resolve_right hd
  · apply (mul_eq_zero.mp (show B * wedge F.a F.b x = 0 by
      unfold wedge
      linear_combination F.a x (e 0) * he (e 1) - F.a x (e 1) * he (e 0))).resolve_right hd

def defect (x u v w : V) :=
  (fderiv ℝ F.a x u v - F.a x (Γ g x u v) - spin F x u * F.b x v) * F.a x w +
  (fderiv ℝ F.b x u v - F.b x (Γ g x u v) + spin F x u * F.a x v) * F.b x w

lemma defect_symm (h : IsRiemannianMetric g) (x u v w : V) :
    F.defect x u v w = F.defect x v u w := by
  have h₁ := curl_eval F.a x u v
  have h₂ := curl_eval F.b x u v
  rw [(structure_eq F x).1, ← wedge_eval] at h₁
  rw [(structure_eq F x).2, neg_mul, ← wedge_eval] at h₂
  unfold defect
  rw [gamma_symm h x v u]
  linear_combination F.a x w * h₁ + F.b x w * h₂

lemma defect_skew (h : IsRiemannianMetric g) (x u v w : V) :
    F.defect x u v w + F.defect x u w v = 0 := by
  have da (z : V) := ((contDiff_infty_iff_fderiv.mp F.ha).1 x).hasFDerivAt.clm_apply
    (hasFDerivAt_const z x (𝕜 := ℝ))
  have db (z : V) := ((contDiff_infty_iff_fderiv.mp F.hb).1 x).hasFDerivAt.clm_apply
    (hasFDerivAt_const z x (𝕜 := ℝ))
  have hd := (((da v).mul (da w)).add ((db v).mul (db w))).fderiv
  change fderiv ℝ (fun y => F.a y v * F.a y w + F.b y v * F.b y w) x = _ at hd
  have he := d_pairing h x v w u
  simp only [F.gram_all, hd] at he
  simp at he
  unfold defect
  linear_combination he

lemma connection (h : IsRiemannianMetric g) (x u v : V) :
    fderiv ℝ F.a x u v - F.a x (Γ g x u v) = spin F x u * F.b x v ∧
    fderiv ℝ F.b x u v - F.b x (Γ g x u v) = -(spin F x u * F.a x v) := by
  rw [← sub_eq_zero, eq_neg_iff_add_eq_zero]
  apply F.separate x
  intro w
  change F.defect x u v w = 0
  linarith only [F.defect_skew h x u v w, F.defect_skew h x v w u,
    F.defect_skew h x w u v, F.defect_symm h x u v w, F.defect_symm h x w v u,
    F.defect_symm h x u w v]

end Frame

def readForm (a : Form) (z : Phase) := a z.1 z.2

lemma smooth_readForm {a : Form} (ha : Smooth a) : Smooth (readForm a) :=
  (ha.comp contDiff_fst).clm_apply contDiff_snd

lemma d_readForm {a : Form} (ha : Smooth a) (z w : Phase) :
    fderiv ℝ (readForm a) z w = fderiv ℝ a z.1 w.1 z.2 + a z.1 w.2 := by
  have hd := (((contDiff_infty_iff_fderiv.mp ha).1 z.1).hasFDerivAt.comp z
    hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  change HasFDerivAt (readForm a) _ z at hd
  rw [hd.fderiv, add_comm (fderiv ℝ a z.1 w.1 z.2)]
  rfl

lemma spray_frame (h : IsRiemannianMetric g) (F : Frame g) (z : Phase) :
    fderiv ℝ (readForm F.a) z (spray g z) = readForm (spin F) z * readForm F.b z ∧
    fderiv ℝ (readForm F.b) z (spray g z) = -(readForm (spin F) z * readForm F.a z) := by
  rw [d_readForm F.ha, d_readForm F.hb]
  simp only [spray, map_neg, ← sub_eq_add_neg]
  exact F.connection h z.1 z.2 z.2

lemma spray_fst (h : IsRiemannianMetric g) (z w : Phase) :
    (fderiv ℝ (spray g) z w).1 = w.2 := by
  have hd := ((spray_C1 h).differentiable one_ne_zero z).hasFDerivAt.fst
  have he := hd.unique (hasFDerivAt_snd (p := z))
  exact DFunLike.congr_fun he w

end
end Plane283476

/-! Scalar projection of the first variation in an oriented coframe. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

structure Variation (g : MetricData) where
  z : ℝ → Phase
  w : ℝ → Phase
  dz : ∀ t, HasDerivAt z (spray g (z t)) t
  dw : ∀ t, HasDerivAt w (fderiv ℝ (spray g) (z t) (w t)) t

def vary (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x v : Phase) : Variation g :=
  ⟨flow hc x, fun t => linFlow hc x t v, flow_deriv hc x, linFlow_deriv h hc x v⟩

namespace Variation
variable (C : Variation g)

def vel (a : Form) (t : ℝ) := readForm a (C.z t)
def pos (a : Form) (t : ℝ) := a (C.z t).1 (C.w t).1
def changeVel (a : Form) (t : ℝ) := fderiv ℝ (readForm a) (C.z t) (C.w t)

lemma d_vel {a : Form} (ha : Smooth a) (t : ℝ) :
    HasDerivAt (C.vel a) (fderiv ℝ (readForm a) (C.z t) (spray g (C.z t))) t :=
  ((contDiff_infty_iff_fderiv.mp (smooth_readForm ha)).1 _).hasFDerivAt.comp_hasDerivAt t (C.dz t)

lemma d_pos (h : IsRiemannianMetric g) {a : Form} (ha : Smooth a) (t : ℝ) :
    HasDerivAt (C.pos a) (C.changeVel a t +
      curl a (C.z t).1 * detV (C.z t).2 (C.w t).1) t := by
  have dz : HasDerivAt (fun r => (C.z r).1) (C.z t).2 t :=
    (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (C.dz t)
  have dw : HasDerivAt (fun r => (C.w r).1) (C.w t).2 t := by
    rw [← spray_fst h (C.z t) (C.w t)]
    exact (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (C.dw t)
  have hd := (((contDiff_infty_iff_fderiv.mp ha).1 _).hasFDerivAt.comp_hasDerivAt t dz).clm_apply dw
  unfold changeVel
  rw [d_readForm ha, ← curl_eval]
  convert! hd using 1
  simp only [Function.comp_apply]
  ring

lemma d_change (h : IsRiemannianMetric g) {a : Form} (ha : Smooth a) (t : ℝ) :
    HasDerivAt (C.changeVel a)
      (fderiv ℝ (fun z => fderiv ℝ (readForm a) z (spray g z)) (C.z t) (C.w t)) t := by
  have hf := smooth_readForm ha
  have dd := ((contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hf).2).1
    (C.z t)).hasFDerivAt
  have hd := (dd.comp_hasDerivAt t (C.dz t)).clm_apply (C.dw t)
  have hs := (hf.contDiffAt (x := C.z t)).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [(dd.clm_apply ((spray_C1 h).differentiable one_ne_zero _).hasFDerivAt).fderiv]
  change HasDerivAt _ (fderiv ℝ (readForm a) (C.z t) (fderiv ℝ (spray g) (C.z t) (C.w t)) +
    fderiv ℝ (fderiv ℝ (readForm a)) (C.z t) (C.w t) (spray g (C.z t))) t
  rw [add_comm, hs (C.w t) (spray g (C.z t))]
  exact hd

lemma frame_velocity (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    HasDerivAt (C.vel F.a) (C.vel (spin F) t * C.vel F.b t) t ∧
    HasDerivAt (C.vel F.b) (-(C.vel (spin F) t * C.vel F.a t)) t := by
  have da := C.d_vel F.ha t
  have db := C.d_vel F.hb t
  rw [(spray_frame h F _).1] at da
  rw [(spray_frame h F _).2] at db
  exact ⟨da,db⟩

lemma frame_position (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    HasDerivAt (C.pos F.a) (C.changeVel F.a t +
      (C.vel (spin F) t * C.pos F.b t - C.vel F.b t * C.pos (spin F) t)) t ∧
    HasDerivAt (C.pos F.b) (C.changeVel F.b t -
      (C.vel (spin F) t * C.pos F.a t - C.vel F.a t * C.pos (spin F) t)) t := by
  have da := C.d_pos h F.ha t
  have db := C.d_pos h F.hb t
  rw [(structure_eq F _).1, ← wedge_eval] at da
  rw [(structure_eq F _).2, neg_mul, ← wedge_eval, ← sub_eq_add_neg] at db
  exact ⟨da,db⟩

lemma frame_change (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    HasDerivAt (C.changeVel F.a)
      (C.vel (spin F) t * C.changeVel F.b t + C.vel F.b t * C.changeVel (spin F) t) t ∧
    HasDerivAt (C.changeVel F.b)
      (-(C.vel (spin F) t * C.changeVel F.a t + C.vel F.a t * C.changeVel (spin F) t)) t := by
  have da := C.d_change h F.ha t
  have db := C.d_change h F.hb t
  have hd {a : Form} (ha : Smooth a) :=
    ((contDiff_infty_iff_fderiv.mp (smooth_readForm ha)).1 (C.z t)).hasFDerivAt
  have ds := hd (smooth_spin F)
  have ea : (fun z => fderiv ℝ (readForm F.a) z (spray g z)) =
      readForm (spin F) * readForm F.b := funext fun z => (spray_frame h F z).1
  have eb : (fun z => fderiv ℝ (readForm F.b) z (spray g z)) =
      -(readForm (spin F) * readForm F.a) := funext fun z => (spray_frame h F z).2
  rw [ea, (ds.mul (hd F.hb)).fderiv] at da
  rw [eb, (ds.mul (hd F.ha)).neg.fderiv] at db
  exact ⟨da,db⟩

def normal (F : Frame g) (t : ℝ) :=
  C.vel F.a t * C.pos F.b t - C.vel F.b t * C.pos F.a t

def speedSq (F : Frame g) (t : ℝ) := C.vel F.a t ^ 2 + C.vel F.b t ^ 2

def slopeNormal (F : Frame g) (t : ℝ) :=
  C.vel F.a t * C.changeVel F.b t - C.vel F.b t * C.changeVel F.a t +
  C.speedSq F t * C.pos (spin F) t

lemma d_normal (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    HasDerivAt (C.normal F) (C.slopeNormal F t) t := by
  obtain ⟨da,db⟩ := C.frame_velocity h F t
  obtain ⟨du,dv⟩ := C.frame_position h F t
  convert! (da.mul dv).sub (db.mul du) using 1
  unfold slopeNormal speedSq
  ring

lemma d_speed (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    HasDerivAt (C.speedSq F) 0 t := by
  obtain ⟨da,db⟩ := C.frame_velocity h F t
  convert! (da.pow 2).add (db.pow 2) using 1
  ring

lemma normal_eq (F : Frame g) (t : ℝ) :
    C.normal F t = wedge F.a F.b (C.z t).1 * detV (C.z t).2 (C.w t).1 :=
  wedge_eval F.a F.b _ _ _

theorem normal_jacobi (h : IsRiemannianMetric g) :
    Jacobi (fun t => C.speedSq (frame h) 0 * curvature h (C.z t).1)
      (C.normal (frame h)) := by
  let F := frame h
  have de : deriv (C.normal F) = C.slopeNormal F :=
    funext fun t => (C.d_normal h F t).deriv
  intro t
  have he := is_const_of_deriv_eq_zero (fun r => (C.d_speed h F r).differentiableAt)
    (fun r => (C.d_speed h F r).deriv) 0 t
  change HasDerivAt (C.normal F) (deriv (C.normal F) t) t ∧
    HasDerivAt (deriv (C.normal F)) (-(C.speedSq F 0 * curvature h (C.z t).1) * C.normal F t) t
  rw [de, he, C.normal_eq]
  refine ⟨C.d_normal h F t,?_⟩
  obtain ⟨da,db⟩ := C.frame_velocity h F t
  obtain ⟨du,dv⟩ := C.frame_change h F t
  have ds := C.d_pos h (smooth_spin F) t
  convert! ((da.mul dv).sub (db.mul du)).add ((C.d_speed h F t).mul ds) using 1
  have hn := (F.orient (C.z t).1).ne'
  change -(C.speedSq F t * (-curl (spin F) (C.z t).1 / wedge F.a F.b (C.z t).1)) * _ = _
  unfold speedSq
  field_simp
  ring

end Variation

end
end Plane283476

/-! A transverse sequence of disjoint orbits with normalized limiting direction. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def direction (x y : Phase) := ‖y - x‖⁻¹ • (y - x)

lemma direction_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x w : Phase} {y : ℕ → Phase} (hy : Tendsto y atTop (𝓝 x))
    (hw : Tendsto (fun n => direction x (y n)) atTop (𝓝 w))
    {f : Phase → E} {A : Phase →L[ℝ] E} (hf : HasFDerivAt f A x) :
    Tendsto (fun n => ‖y n - x‖⁻¹ • (f (y n) - f x)) atTop (𝓝 (A w)) := by
  have he := (hasFDerivAt_iff_tendsto.mp hf).comp hy
  have hz : Tendsto (fun n => ‖y n - x‖⁻¹ • (f (y n) - f x - A (y n - x)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_smul, norm_inv, norm_norm]
    exact he
  have ht := hz.add ((A.continuous.tendsto w).comp hw)
  simp only [Function.comp_def, direction, map_smul, zero_add] at ht
  simpa only [smul_sub, sub_add_cancel] using ht

def slice (x : Phase) (i : Fin 2) := {y : Phase | y.1 i = x.1 i ∧ y.2 i = x.2 i}

lemma closure_slice (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {x : Phase} {A : Set V} (hx : x ∈ closure (avoiding hc A))
    {i : Fin 2} (hi : x.2 i ≠ 0) :
    x ∈ closure (avoiding hc A ∩ slice x i) := by
  let F := fun p : Phase × ℝ => (evolve hc p).1 i - x.1 i
  have cf : Continuous F := ((continuous_apply i).comp
    (flow_continuous h hc).fst).sub continuous_const
  have h₀ : F (x,0) = 0 := by simp [F, evolve, flow_zero]
  have hd : HasDerivAt (fun t => F (x,t)) (x.2 i) 0 :=
    (hasDerivAt_pi.mp (ray_initial hc x).2 i).sub_const _
  let a := fun p : Phase × ℝ => x.2 i / (evolve hc p).2 i
  let R := fun p : Phase × ℝ => ((evolve hc p).1, a p • (evolve hc p).2)
  have hne : (evolve hc (x,0)).2 i ≠ 0 := by simpa [evolve,flow_zero] using hi
  have cc := flow_continuous h hc
  have cv : Continuous (fun p => (evolve hc p).2 i) := (continuous_apply i).comp cc.snd
  have ca : ContinuousAt a (x,0) := continuousAt_const.div cv.continuousAt hne
  have cr : ContinuousAt R (x,0) := cc.fst.continuousAt.prodMk (ca.smul cc.snd.continuousAt)
  have hr : R (x,0) = x := by simp [R,a,evolve,flow_zero,div_self hi]
  apply mem_closure_iff_nhds.mpr
  intro U hu
  have hh : ∀ᶠ p in 𝓝 (x,(0 : ℝ)), R p ∈ U ∧ (evolve hc p).2 i ≠ 0 :=
    (cr.eventually (show ∀ᶠ z in 𝓝 (R (x,0)), z ∈ U by rw [hr]; exact hu)).and
      (cv.continuousAt.eventually_ne hne)
  have hp := persists (Eventually.of_forall fun _ => cf.continuousAt) h₀ hd hi hh
  obtain ⟨y,⟨t,⟨hy,hn⟩,he⟩,hy'⟩ := mem_closure_iff_nhds.mp hx _ hp
  refine ⟨R (y,t),hy,?_,sub_eq_zero.mp he,?_⟩
  · have ha : a (y,t) ≠ 0 := div_ne_zero hi hn
    change Disjoint (range (ray hc ((evolve hc (y,t)).1, a (y,t) • (evolve hc (y,t)).2))) A
    rw [ray_rescale h hc _ _ ha]
    exact avoiding_shift h hc A t hy'
  · change x.2 i / (evolve hc (y,t)).2 i * (evolve hc (y,t)).2 i = _
    exact div_mul_cancel₀ _ hn

structure Transverse (hc : IsGeodesicallyComplete g) (x w : Phase) : Prop where
  nonzero : w ≠ 0
  coords : ∃ i : Fin 2, x.2 i ≠ 0 ∧ w.1 i = 0 ∧ w.2 i = 0
  approx : ∃ y : ℕ → Phase, Tendsto y atTop (𝓝 x) ∧
    Tendsto (fun n => direction x (y n)) atTop (𝓝 w) ∧
    ∀ n, y n ∈ avoiding hc (range (ray hc x))

lemma transverse_exists (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) :
    ∃ w, Transverse hc x w := by
  obtain ⟨i, hi⟩ : ∃ i, x.2 i ≠ 0 := Function.ne_iff.mp hx
  have hg := ray_complete hc (z := x) hx
  have hp := (parallel_iff_closure h hc hf hg (z := x) hx).mp (Or.inl rfl)
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp (closure_slice h hc hp hi)
  have hu (n : ℕ) : direction x (y n) ∈ sphere (0 : Phase) 1 := by
    have hn : y n ≠ x := by
      intro he
      exact disjoint_range_iff.mp (hy n).1 0 0 (by rw [he])
    rw [mem_sphere_zero_iff_norm, direction, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))]
  obtain ⟨w,hw,φ,hm,hd⟩ := (isCompact_sphere (0 : Phase) 1).tendsto_subseq hu
  refine ⟨w,norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).trans_ne one_ne_zero),
    ⟨i,hi,?_⟩,⟨y ∘ φ,ht.comp hm.tendsto_atTop,hd,fun n => (hy (φ n)).1⟩⟩
  have hs : IsClosed {z : Phase | z.1 i = 0 ∧ z.2 i = 0} :=
    (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)
  apply hs.mem_of_tendsto hd
  filter_upwards with n
  obtain ⟨h₁,h₂⟩ := (hy (φ n)).2
  simp [direction, h₁, h₂]

lemma no_simple_zero {F : Phase × ℝ → ℝ} {x : Phase} {s : ℝ} {j : ℝ → ℝ}
    {y : ℕ → Phase} (hy : Tendsto y atTop (𝓝 x))
    (hc : ∀ᶠ p in 𝓝 (x,s), ContinuousAt F p ∧ (F p = 0 → ∀ n, p.1 ≠ y n))
    (hl : ∀ᶠ t in 𝓝 s, Tendsto (fun n => ‖y n - x‖⁻¹ * F (y n,t)) atTop (𝓝 (j t)))
    (hz : j s = 0) : deriv j s = 0 := by
  by_contra hn
  obtain ⟨U,hu,W,hw,hs⟩ := mem_nhds_prod_iff.mp hc
  obtain ⟨a,b,h₀,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hw hl)
  have hv : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds h₀
  have neg : ∃ t ∈ Ioo a b, j t < 0 := by
    by_contra! h
    exact hn (IsLocalMin.deriv_eq_zero (f := j) (a := s)
      (eventually_of_mem hv fun t ht => hz.trans_le (h t ht)))
  have pos : ∃ t ∈ Ioo a b, 0 < j t := by
    by_contra! h
    exact hn (IsLocalMax.deriv_eq_zero (f := j) (a := s)
      (eventually_of_mem hv fun t ht => (h t ht).trans_eq hz.symm))
  obtain ⟨l,h₁,hn₁⟩ := neg
  obtain ⟨r,h₂,hp₂⟩ := pos
  have ht (t) (h : t ∈ Ioo a b) :
      Tendsto (fun n => ‖y n - x‖⁻¹ * F (y n,t)) atTop (𝓝 (j t)) := (hi h).2
  obtain ⟨n,hy',hn',hp'⟩ := ((hy.eventually hu).and (((ht l h₁).eventually
    (gt_mem_nhds hn₁)).and ((ht r h₂).eventually (lt_mem_nhds hp₂)))).exists
  have cf : ContinuousOn (fun t => F (y n,t)) (Ioo a b) := by
    intro t h
    have cp : ContinuousAt F (y n,t) := (hs (mk_mem_prod hy' (hi h).1)).1
    exact (cp.comp (f := fun u => (y n,u)) (x := t) (by fun_prop)).continuousWithinAt
  have hneg : F (y n,l) ≤ 0 := le_of_not_gt fun h => not_lt_of_ge
    (mul_nonneg (by positivity) h.le) hn'
  have hpos : 0 ≤ F (y n,r) := le_of_not_gt fun h => not_lt_of_ge
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le) hp'
  obtain ⟨t,ht',he⟩ := isPreconnected_Ioo.intermediate_value h₁ h₂ cf
    (show (0 : ℝ) ∈ Icc (F (y n,l)) (F (y n,r)) from ⟨hneg,hpos⟩)
  exact (hs (mk_mem_prod hy' (hi ht').1)).2 he n rfl

end
end Plane283476

/-! A simple zero of the normal variation would produce a crossing in a local graph. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

lemma detV_zero {v w : V} {i : Fin 2} (hv : v i ≠ 0) (hw : w i = 0)
    (hd : detV v w = 0) : w = 0 := by
  ext j
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · simp [detV,hw,hv] at hd
    fin_cases j
    · exact hw
    · exact hd
  · simp [detV,hw,hv] at hd
    fin_cases j
    · exact hd
    · exact hw

def crossForm (v : V) : V →L[ℝ] ℝ := v 0 • dx 1 - v 1 • dx 0

lemma crossForm_apply (v w : V) : crossForm v w = detV v w := rfl

lemma local_parameter {γ : ℝ → V} (hg : IsGeodesic g γ) {s : ℝ} {i : Fin 2}
    (hi : deriv γ s i ≠ 0) :
    ∃ u : ℝ → ℝ, (∀ᶠ r in 𝓝 (γ s i), ContinuousAt u r ∧ γ (u r) i = r) ∧
      ∀ᶠ t in 𝓝 s, u (γ t i) = t ∧ HasDerivAt u (deriv γ t i)⁻¹ (γ t i) := by
  let f := fun t => γ t i
  have cf : ContDiff ℝ 2 f := contDiff_pi.mp hg.1 i
  have df (t : ℝ) : HasStrictDerivAt f (deriv γ t i) t := by
    have he : deriv f t = deriv γ t i := (hasDerivAt_pi.mp (velocity hg t) i).deriv
    rw [← he]
    exact cf.contDiffAt.hasStrictDerivAt (by norm_num)
  let u := (df s).localInverse f _ _ hi
  have hu : ∀ᶠ t in 𝓝 s, u (f t) = t := (df s).eventually_left_inverse hi
  have cu : ∀ᶠ r in 𝓝 (f s), ContinuousAt u r := by
    let e' := ((df s).hasStrictFDerivAt_equiv hi).toOpenPartialHomeomorph f
    have ht : f s ∈ e'.target := ((df s).hasStrictFDerivAt_equiv hi).image_mem_toOpenPartialHomeomorph_target
    exact (e'.open_target.eventually_mem ht).mono fun _ hr => e'.symm.continuousAt hr
  have cv : Continuous (fun t => deriv γ t i) :=
    (continuous_apply i).comp (velocity_diff hg).continuous
  refine ⟨u,cu.and ((df s).eventually_right_inverse hi),?_⟩
  filter_upwards [hu, hu.eventually_nhds, cv.continuousAt.eventually_ne hi] with t ht hh hn
  exact ⟨ht,((df t).to_local_left_inverse hn hh).hasDerivAt⟩

def graphHeight (γ : ℝ → V) (u : ℝ → ℝ) (i : Fin 2) (t : ℝ) (q : V) :=
  detV (deriv γ t) (q - γ (u (q i)))

lemma graph_deriv {γ : ℝ → V} (hg : IsGeodesic g γ) {u : ℝ → ℝ} {i : Fin 2}
    {t : ℝ} (ht : u (γ t i) = t) (hu : HasDerivAt u (deriv γ t i)⁻¹ (γ t i)) :
    HasFDerivAt (graphHeight γ u i t) (crossForm (deriv γ t)) (γ t) := by
  have hd := hu.comp_hasFDerivAt (f := dx i) (γ t) (dx i).hasFDerivAt
  have hv : HasDerivAt γ (deriv γ t) ((u ∘ dx i) (γ t)) := by
    change HasDerivAt γ (deriv γ t) (u (γ t i))
    rw [ht]
    exact velocity hg t
  have hh := (hasFDerivAt_id (𝕜 := ℝ) (γ t)).sub (hv.hasFDerivAt.comp (γ t) hd)
  have he := (crossForm (deriv γ t)).hasFDerivAt.comp (γ t) hh
  convert! he using 1
  ext v
  simp [crossForm,dx]
  ring

lemma graph_continuity (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {x : Phase} {s : ℝ} {i : Fin 2} {u : ℝ → ℝ}
    (hi : deriv (ray hc x) s i ≠ 0)
    (hu : ∀ᶠ r in 𝓝 (ray hc x s i), ContinuousAt u r ∧ ray hc x (u r) i = r) :
    ∀ᶠ p : Phase × ℝ in 𝓝 (x,s),
      ContinuousAt (fun q : Phase × ℝ => graphHeight (ray hc x) u i q.2 (ray hc q.1 q.2)) p ∧
      (graphHeight (ray hc x) u i p.2 (ray hc p.1 p.2) = 0 →
        ray hc p.1 p.2 ∈ range (ray hc x)) := by
  let γ := ray hc x
  let X := fun p : Phase × ℝ => ray hc p.1 p.2
  have cx : Continuous X := (flow_continuous h hc).fst
  have cv : Continuous (fun p : Phase × ℝ => deriv γ p.2) :=
    (velocity_diff (ray_geodesic hc x)).continuous.comp continuous_snd
  have ci := (continuous_apply i).comp cx
  have hn := ((continuous_apply i).comp cv).continuousAt (x := (x,s)) |>.eventually_ne hi
  filter_upwards [(ci.tendsto (x,s)).eventually hu,hn] with p hp hv
  have cu : ContinuousAt (fun q => u (X q i)) p := hp.1.comp
    (f := fun q => X q i) ci.continuousAt
  have cg : Continuous γ := (ray_geodesic hc x).1.continuous
  have cw : ContinuousAt (fun q => X q - γ (u (X q i))) p :=
    cx.continuousAt.sub (cg.continuousAt.comp cu)
  constructor
  · have dd : Continuous (fun q : V × V => detV q.1 q.2) := by unfold detV; fun_prop
    exact dd.continuousAt.comp (f := fun q => (deriv γ q.2, X q - γ (u (X q i))))
      (cv.continuousAt.prodMk cw)
  · intro he
    have hw : (X p - γ (u (X p i))) i = 0 := sub_eq_zero.mpr hp.2.symm
    exact ⟨u (X p i), (sub_eq_zero.mp (detV_zero hv hw he)).symm⟩

lemma transverse_zero (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {x w : Phase} (hw : Transverse hc x w) (F : Frame g) {s : ℝ}
    (hz : (vary h hc x w).normal F s = 0) :
    deriv ((vary h hc x w).normal F) s = 0 := by
  let γ := ray hc x
  obtain ⟨i₀,hi₀,_⟩ := hw.coords
  have hx : x.2 ≠ 0 := fun he => hi₀ (by rw [he]; rfl)
  have hg : IsCompleteGeodesic g γ := ray_complete hc hx
  obtain ⟨i,hi⟩ : ∃ i, deriv γ s i ≠ 0 := Function.ne_iff.mp (regular h hg s)
  obtain ⟨u,hu,hd⟩ := local_parameter hg.1 hi
  obtain ⟨y,hy,ht,ha⟩ := hw.approx
  let m := fun t => wedge F.a F.b (γ t)
  have cm : Continuous m := by
    have ca := F.ha.continuous
    have cb := F.hb.continuous
    have cg := hg.1.1.continuous
    have a (i : Fin 2) : Continuous (fun t => F.a (γ t) (e i)) :=
      (ca.comp cg).clm_apply continuous_const
    have b (i : Fin 2) : Continuous (fun t => F.b (γ t) (e i)) :=
      (cb.comp cg).clm_apply continuous_const
    exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))
  let H := fun p : Phase × ℝ => m p.2 * graphHeight γ u i p.2 (ray hc p.1 p.2)
  refine no_simple_zero (F := H) hy ?_ ?_ hz
  · filter_upwards [graph_continuity h hc (x := x) hi hu] with p hp
    refine ⟨(cm.comp continuous_snd).continuousAt.mul hp.1,?_⟩
    intro he n hne
    have hg' := hp.2 ((mul_eq_zero.mp he).resolve_left (F.orient _).ne')
    rw [hne] at hg'
    exact Set.disjoint_left.mp (ha n) (mem_range_self p.2) hg'
  filter_upwards [hd] with t ht'
  have dR : HasFDerivAt (fun z => ray hc z t)
      ((ContinuousLinearMap.fst ℝ V V).comp (linFlow hc x t)) x :=
    (flow_strict h hc x t).hasFDerivAt.fst
  have dg := (graph_deriv hg.1 ht'.1 ht'.2).comp x dR
  have dl := direction_limit hy ht (dg.const_mul (m t))
  have he : graphHeight γ u i t (ray hc x t) = 0 := by
    change detV (deriv γ t) (γ t - γ (u (γ t i))) = 0
    rw [ht'.1, sub_self]
    simp [detV]
  simp only [Function.comp_apply, he, mul_zero, sub_zero, smul_eq_mul] at dl
  rw [Variation.normal_eq]
  exact dl

end
end Plane283476

/-! The parallel postulate gives a positive scalar Jacobi field on every regular orbit. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

lemma jacobi_zero {k j : ℝ → ℝ} (hk : Continuous k) (hj : Jacobi k j)
    {s : ℝ} (hs : j s = 0) (hd : deriv j s = 0) : j = 0 := by
  let B := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)
  let D := (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let A := fun t => B + (-k t) • D
  let f := fun t => (j t, deriv j t)
  have df (t) : HasDerivAt f (A t (f t)) t := by
    have he : A t (f t) = (deriv j t, -k t * j t) := by
      ext <;> simp [A,B,D,f]
    rw [he]
    exact (hj t).1.prodMk (hj t).2
  have ca : Continuous A := by unfold A; fun_prop
  funext t
  let a := min s t - 1
  let b := max s t + 1
  have ha : s ∈ Ioo a b := by unfold a b; constructor <;> grind
  have hb : t ∈ Ioo a b := by unfold a b; constructor <;> grind
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn ca.continuousOn
  have hl (r) (hr : r ∈ Ioo a b) : LipschitzOnWith M.toNNReal (A r) univ := by
    apply (A r).lipschitz.lipschitzOnWith.weaken
    apply NNReal.coe_le_coe.mp
    exact (hM r (Ioo_subset_Icc_self hr)).trans (Real.le_coe_toNNReal _)
  have dz (r : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (A r 0) r := by
    rw [map_zero]
    exact hasDerivAt_const r _
  have he := ODE_solution_unique_of_mem_Ioo (v := fun r => A r) (s := fun _ => univ) hl ha
    (fun r _ => ⟨df r,trivial⟩) (fun r _ => ⟨dz r,trivial⟩)
    (show f s = 0 from Prod.ext hs hd) hb
  exact congrArg Prod.fst he

def jacobiCoeff (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (t : ℝ) :=
  pairing g x.1 x.2 x.2 * curvature h (ray hc x t)

lemma scalar_variation (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x w : Phase) :
    Jacobi (jacobiCoeff h hc x) ((vary h hc x w).normal (frame h)) := by
  have he : (vary h hc x w).speedSq (frame h) 0 = pairing g x.1 x.2 x.2 := by
    simp only [Variation.speedSq, Variation.vel, vary, readForm, flow_zero, (frame h).gram_all, sq]
  have hj := (vary h hc x w).normal_jacobi h
  rw [he] at hj
  exact hj

lemma normal_initial (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x w : Phase) (F : Frame g) :
    (vary h hc x w).normal F 0 = wedge F.a F.b x.1 * detV x.2 w.1 := by
  rw [Variation.normal_eq]
  simp only [vary,flow_zero,linFlow_zero,ContinuousLinearMap.id_apply]

lemma slope_vertical (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x w : Phase) (F : Frame g) (hw : w.1 = 0) :
    deriv ((vary h hc x w).normal F) 0 = wedge F.a F.b x.1 * detV x.2 w.2 := by
  rw [((vary h hc x w).d_normal h F 0).deriv, ← wedge_eval]
  simp only [Variation.slopeNormal, Variation.vel, Variation.changeVel, Variation.pos, vary,
    flow_zero,linFlow_zero,ContinuousLinearMap.id_apply,d_readForm F.ha,d_readForm F.hb,hw,
    map_zero,zero_apply,zero_add,mul_zero,add_zero]
  rfl

theorem transverse_nonvanishing (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {x w : Phase} (hw : Transverse hc x w) (t : ℝ) :
    (vary h hc x w).normal (frame h) t ≠ 0 := by
  intro ht
  have hk : Continuous (jacobiCoeff h hc x) :=
    continuous_const.mul ((smooth_curvature h).continuous.comp (ray_geodesic hc x).1.continuous)
  have he := jacobi_zero hk (scalar_variation h hc x w) ht (transverse_zero h hc hw _ ht)
  obtain ⟨i,hi,h₁,h₂⟩ := hw.coords
  have hn := ((frame h).orient x.1).ne'
  have hp := normal_initial h hc x w (frame h)
  rw [he,Pi.zero_apply] at hp
  have hw₁ := detV_zero hi h₁ ((mul_eq_zero.mp hp.symm).resolve_left hn)
  have hv := slope_vertical h hc x w (frame h) hw₁
  rw [he,deriv_zero] at hv
  exact hw.nonzero (Prod.ext hw₁ (detV_zero hi h₂ ((mul_eq_zero.mp hv.symm).resolve_left hn)))

lemma jacobi_positive {k j : ℝ → ℝ} (hj : Jacobi k j) (hn : ∀ t, j t ≠ 0) :
    ∃ u, Jacobi k u ∧ ∀ t, 0 < u t := by
  have hc : Continuous j := continuous_iff_continuousAt.mpr fun t => (hj t).1.continuousAt
  have no (s t : ℝ) (hs : j s ≤ 0) (ht : 0 ≤ j t) : False := by
    obtain ⟨r,_,he⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ t)
      hc.continuousOn (show (0 : ℝ) ∈ Icc (j s) (j t) from ⟨hs,ht⟩)
    exact hn r he
  rcases (hn 0).lt_or_gt with h | h
  · refine ⟨-j,?_,fun t => neg_pos.mpr (lt_of_not_ge (no 0 t h.le))⟩
    have he : deriv (-j) = -deriv j := funext fun t => (hj t).1.neg.deriv
    intro t
    rw [he]
    refine ⟨(hj t).1.neg,?_⟩
    simpa only [Pi.neg_apply, mul_neg] using (hj t).2.neg
  · exact ⟨j,hj,fun t => lt_of_not_ge fun ht => no t 0 ht h.le⟩

theorem positive_field (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) :
    ∃ j, Jacobi (jacobiCoeff h hc x) j ∧ ∀ t, 0 < j t := by
  obtain ⟨w,hw⟩ := transverse_exists h hc hf hx
  exact jacobi_positive (scalar_variation h hc x w) (transverse_nonvanishing h hc hw)

theorem no_conjugate_points (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0)
    {j : ℝ → ℝ} (hj : Jacobi (jacobiCoeff h hc x) j) {a b : ℝ}
    (hab : a < b) (ha : j a = 0) (hb : j b = 0) : j = 0 := by
  obtain ⟨k,hk,hp⟩ := positive_field h hc hf hx
  exact disconjugacy hj hk hp hab ha hb

theorem unit_positive_field (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1) :
    ∃ j, Jacobi (fun t => curvature h (ray hc x t)) j ∧ ∀ t, 0 < j t := by
  have hn : x.2 ≠ 0 := by
    intro he
    simp [pairing,he] at hx
  have he : jacobiCoeff h hc x = fun t => curvature h (ray hc x t) := by
    funext t
    rw [jacobiCoeff,hx,one_mul]
  rw [← he]
  exact positive_field h hc hf hn

end
end Plane283476

/-! The exponential map has invertible strict derivative. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def expAt (hc : IsGeodesicallyComplete g) (p v : V) := ray hc (p,v) 1

lemma exp_radial (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) (t : ℝ) : expAt hc p (t • v) = ray hc (p,v) t := by
  have hg := ray_geodesic hc (p,v)
  unfold expAt
  rw [ray_eq h hc (affine_geodesic hg t 0) _ (by
      simp only [affine,mul_zero,add_zero]
      exact (ray_initial hc (p,v)).1) (by
      rw [affine_deriv hg,mul_zero,add_zero,(ray_initial hc (p,v)).2.deriv])]
  simp only [affine,mul_one,add_zero]

lemma exp_zero (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) :
    expAt hc p 0 = p := by
  simpa only [zero_smul] using (exp_radial h hc p 0 0).trans (ray_initial hc (p,0)).1

def dExp (hc : IsGeodesicallyComplete g) (p v : V) :=
  (ContinuousLinearMap.fst ℝ V V).comp
    ((linFlow hc (p,v) 1).comp ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)))

lemma exp_strict (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) : HasStrictFDerivAt (expAt hc p) (dExp hc p v) v := by
  have hd := (hasStrictFDerivAt_const (𝕜 := ℝ) p v).prodMk (hasStrictFDerivAt_id v)
  exact ((flow_strict h hc (p,v) 1).comp v hd).fst

lemma dExp_radial (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) (t : ℝ) : dExp hc p (t • v) v = deriv (ray hc (p,v)) t := by
  have ht : HasDerivAt (fun r : ℝ => r • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hd := (exp_strict h hc p (t • v)).hasFDerivAt.comp_hasDerivAt t ht
  simp only [Function.comp_def,exp_radial h hc] at hd
  exact hd.deriv.symm

lemma dExp_zero (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) : dExp hc p 0 v = v := by
  simpa only [zero_smul] using (dExp_radial h hc p v 0).trans (ray_initial hc (p,v)).2.deriv

lemma dExp_kernel (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p v w : V) (he : dExp hc p v w = 0) : w = 0 := by
  by_cases hv : v = 0
  · rw [hv, dExp_zero h] at he
    exact he
  let F := frame h
  let C := vary h hc (p,v) (0,w)
  have h₀ : C.normal F 0 = 0 := by
    unfold C
    rw [normal_initial]
    simp [detV]
  have h₁ : C.normal F 1 = 0 := by
    have hz : (C.w 1).1 = 0 := he
    rw [C.normal_eq,hz]
    simp [detV]
  have hj := no_conjugate_points h hc hf (x := (p,v)) hv
    (scalar_variation h hc (p,v) (0,w)) zero_lt_one h₀ h₁
  have hs := slope_vertical h hc (p,v) (0,w) (frame h) rfl
  rw [hj, deriv_zero,Pi.zero_apply] at hs
  have hd : detV v w = 0 := (mul_eq_zero.mp hs.symm).resolve_left (F.orient p).ne'
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let a := w i / v i
  have hw : w = a • v := by
    apply sub_eq_zero.mp
    apply detV_zero hi
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,a,div_mul_cancel₀ _ hi,sub_self]
    · simp only [detV,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      unfold detV at hd
      linear_combination hd
  have hr := dExp_radial h hc p v 1
  rw [one_smul] at hr
  rw [hw,map_smul,hr] at he
  have hn := regular h (ray_complete hc (z := (p,v)) hv) 1
  rw [hw,(smul_eq_zero.mp he).resolve_right hn,zero_smul]

lemma dExp_bijective (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p v : V) : Function.Bijective (dExp hc p v) := by
  have hi : Function.Injective (dExp hc p v) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply dExp_kernel h hc hf p v
    rw [map_sub,hab,sub_self]
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (dExp hc p v).toLinearMap)).mp hi⟩

lemma exp_equiv_deriv (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p v : V) :
    ∃ L : V ≃L[ℝ] V, HasStrictFDerivAt (expAt hc p) (L : V →L[ℝ] V) v := by
  obtain ⟨hi,hs⟩ := dExp_bijective h hc hf p v
  exact ⟨ContinuousLinearEquiv.ofBijective (dExp hc p v) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), exp_strict h hc p v⟩

theorem exp_local_homeo (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) : IsLocalHomeomorph (expAt hc p) := by
  apply IsLocalHomeomorph.mk
  intro v
  obtain ⟨L,hd⟩ := exp_equiv_deriv h hc hf p v
  exact ⟨_,hd.mem_toOpenPartialHomeomorph_source,fun _ _ => rfl⟩

lemma exp_continuous (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) :
    Continuous (expAt hc p) :=
  continuous_iff_continuousAt.mpr fun v => (exp_strict h hc p v).continuousAt

lemma exp_deriv_lift (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {q : ℝ → V} {t : ℝ} {u : V}
    (cq : ContinuousAt q t) (hd : HasDerivAt (expAt hc p ∘ q) u t) :
    ∃ w, HasDerivAt q w t ∧ dExp hc p (q t) w = u := by
  obtain ⟨L,hl⟩ := exp_equiv_deriv h hc hf p (q t)
  have he := hl.to_localInverse.hasFDerivAt.comp_hasDerivAt t hd
  have dq : HasDerivAt q (L.symm u) t := he.congr_of_eventuallyEq
    ((cq.tendsto.eventually hl.eventually_left_inverse).mono fun _ hh => hh.symm)
  exact ⟨_,dq,((exp_strict h hc p _).hasFDerivAt.comp_hasDerivAt t dq).unique hd⟩

end
end Plane283476

/-! Tangential first variation and the radial metric identity. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

namespace Variation
variable (C : Variation g)

def longitudinal (F : Frame g) (t : ℝ) :=
  C.vel F.a t * C.pos F.a t + C.vel F.b t * C.pos F.b t

def slopeLong (F : Frame g) (t : ℝ) :=
  C.vel F.a t * C.changeVel F.a t + C.vel F.b t * C.changeVel F.b t

lemma d_longitudinal (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    HasDerivAt (C.longitudinal F) (C.slopeLong F t) t := by
  obtain ⟨da,db⟩ := C.frame_velocity h F t
  obtain ⟨du,dv⟩ := C.frame_position h F t
  convert! (da.mul du).add (db.mul dv) using 1
  unfold slopeLong
  ring

lemma d_long_slope (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    HasDerivAt (C.slopeLong F) 0 t := by
  obtain ⟨da,db⟩ := C.frame_velocity h F t
  obtain ⟨du,dv⟩ := C.frame_change h F t
  convert! (da.mul du).add (db.mul dv) using 1
  ring

lemma longitudinal_eq (h : IsRiemannianMetric g) (F : Frame g) (t : ℝ) :
    C.longitudinal F t = C.longitudinal F 0 + t * C.slopeLong F 0 := by
  have hs := is_const_of_deriv_eq_zero (fun r => (C.d_long_slope h F r).differentiableAt)
    (fun r => (C.d_long_slope h F r).deriv)
  let f := fun s => C.longitudinal F s - s * C.slopeLong F 0
  have hd (s) : HasDerivAt f 0 s := by
    have he := (C.d_longitudinal h F s).sub ((hasDerivAt_id' s).mul_const (C.slopeLong F 0))
    rwa [one_mul,hs s 0,sub_self] at he
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  simp only [f,zero_mul,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

end Variation

theorem gauss_lemma (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v w : V) :
    pairing g (expAt hc p v) (deriv (ray hc (p,v)) 1) (dExp hc p v w) =
      pairing g p v w := by
  let C := vary h hc (p,v) (0,w)
  let F := frame h
  have he : pairing g (expAt hc p v) (deriv (ray hc (p,v)) 1) (dExp hc p v w) =
      C.longitudinal F 1 := by
    rw [F.gram_all]
    rfl
  have h₀ : C.longitudinal F 0 = 0 := by
    simp [Variation.longitudinal, Variation.pos, C, vary, linFlow_zero]
  have hs : C.slopeLong F 0 = pairing g p v w := by
    rw [F.gram_all]
    simp only [Variation.slopeLong,Variation.vel,Variation.changeVel,C,vary,flow_zero,
      linFlow_zero,ContinuousLinearMap.id_apply,d_readForm F.ha,d_readForm F.hb,map_zero,
      zero_apply,zero_add]
    rfl
  rw [he,C.longitudinal_eq h,h₀,hs,one_mul,zero_add]

lemma radial_energy (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) :
    pairing g (expAt hc p v) (deriv (ray hc (p,v)) 1) (deriv (ray hc (p,v)) 1) =
      pairing g p v v := by
  have he := constant_speed h (ray_geodesic hc (p,v)) 1 0
  unfold energy at he
  rw [(ray_initial hc (p,v)).1,(ray_initial hc (p,v)).2.deriv] at he
  exact he

lemma radial_cauchy (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v w : V) :
    pairing g p v w ^ 2 ≤ pairing g p v v *
      pairing g (expAt hc p v) (dExp hc p v w) (dExp hc p v w) := by
  rw [← gauss_lemma h hc p v w,← radial_energy h hc p v]
  let F := frame h
  let x := expAt hc p v
  let u := deriv (ray hc (p,v)) 1
  let y := dExp hc p v w
  simp only [F.gram_all]
  have hn := sq_nonneg (F.a x u * F.b x y - F.b x u * F.a x y)
  linear_combination hn

lemma pairing_nonneg (h : IsRiemannianMetric g) (p v : V) : 0 ≤ pairing g p v v := by
  rw [(frame h).gram_all]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma pairing_continuous (h : IsRiemannianMetric g) :
    Continuous (fun z : Phase => pairing g z.1 z.2 z.2) := by
  simp only [(frame h).gram_all]
  have ca := (smooth_readForm (frame h).ha).continuous
  have cb := (smooth_readForm (frame h).hb).continuous
  exact (ca.mul ca).add (cb.mul cb)

lemma pairing_path_deriv (h : IsRiemannianMetric g) {q : ℝ → V} {t : ℝ} {w : V}
    (p : V) (hq : HasDerivAt q w t) :
    HasDerivAt (fun r => pairing g p (q r) (q r)) (2 * pairing g p (q t) w) t := by
  let F := frame h
  have da := (F.a p).hasFDerivAt.comp_hasDerivAt t hq
  have db := (F.b p).hasFDerivAt.comp_hasDerivAt t hq
  simp only [F.gram_all]
  convert! (da.mul da).add (db.mul db) using 1
  simp only [Function.comp_apply]
  ring

def pathSpeed (g : MetricData) (γ : ℝ → V) (t : ℝ) := Real.sqrt (energy g γ t)

lemma continuous_speed (h : IsRiemannianMetric g) {γ : ℝ → V} (hg : ContDiff ℝ 1 γ) :
    Continuous (pathSpeed g γ) :=
  ((pairing_continuous h).comp (hg.continuous.prodMk
    hg.continuous_deriv_one)).sqrt

end
end Plane283476

/-! Radial distance bounds for local lifts of smooth paths. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def arc (g : MetricData) (γ : ℝ → V) (a b : ℝ) := ∫ t in a..b, pathSpeed g γ t

lemma arc_deriv (h : IsRiemannianMetric g) {γ : ℝ → V} (hg : ContDiff ℝ 1 γ) (a t : ℝ) :
    HasDerivAt (arc g γ a) (pathSpeed g γ t) t := by
  have hc := continuous_speed h hg
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def radius (g : MetricData) (p v : V) := Real.sqrt (pairing g p v v)

lemma radial_deriv_bound (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v w : V) {δ : ℝ} (hδ : 0 < δ) :
    2 * pairing g p v w / (2 * Real.sqrt (pairing g p v v + δ)) ≤
      radius g (expAt hc p v) (dExp hc p v w) := by
  have hp := pairing_nonneg h p v
  have hq := pairing_nonneg h (expAt hc p v) (dExp hc p v w)
  have hs : 0 < pairing g p v v + δ := by positivity
  unfold radius
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hs.le]
  nlinarith [radial_cauchy h hc p v w,mul_nonneg hq hδ.le]

lemma lifted_arc_bound (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {γ q : ℝ → V} (hg : ContDiff ℝ 1 γ)
    {a b : ℝ} (hab : a ≤ b) (cq : ContinuousOn q (Icc a b))
    (he : EqOn (expAt hc p ∘ q) γ (Icc a b)) :
    radius g p (q b) - radius g p (q a) ≤ arc g γ a b := by
  let E := fun t => pairing g p (q t) (q t)
  have ce : ContinuousOn E (Icc a b) :=
    (pairing_continuous h).comp_continuousOn (continuousOn_const.prodMk cq)
  have bound (δ : ℝ) (hδ : 0 < δ) :
      Real.sqrt (E b + δ) - Real.sqrt (E a + δ) ≤ arc g γ a b := by
    let f := fun t => Real.sqrt (E t + δ) - arc g γ a t
    have ca : Continuous (arc g γ a) :=
      continuous_iff_continuousAt.mpr fun t => (arc_deriv h hg a t).continuousAt
    have cf : ContinuousOn f (Icc a b) :=
      (ce.add continuousOn_const).sqrt.sub ca.continuousOn
    have df (t) (ht : t ∈ interior (Icc a b)) :
        DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
      have hu := mem_interior_iff_mem_nhds.mp ht
      have dc := (hg.differentiable one_ne_zero t).hasDerivAt
      have dg : HasDerivAt (expAt hc p ∘ q) (deriv γ t) t :=
        dc.congr_of_eventuallyEq (eventually_of_mem hu fun _ hr => he hr)
      obtain ⟨w,hw,hw'⟩ := exp_deriv_lift h hc hf p (cq.continuousAt hu) dg
      have dp := pairing_path_deriv h p hw
      have hp : E t + δ ≠ 0 := (add_pos_of_nonneg_of_pos (pairing_nonneg h _ _) hδ).ne'
      have ds := ((dp.add_const δ).sqrt hp).sub (arc_deriv h hg a t)
      refine ⟨ds.differentiableAt,ds.deriv.trans_le (sub_nonpos.mpr ?_)⟩
      have hh := radial_deriv_bound h hc p (q t) w hδ
      have eq : expAt hc p (q t) = γ t := he (interior_subset ht)
      rw [eq,hw'] at hh
      exact hh
    have hm := antitoneOn_of_deriv_nonpos (convex_Icc a b) cf
      (fun t ht => (df t ht).1.differentiableWithinAt) (fun t ht => (df t ht).2)
    have hi := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have ha : arc g γ a a = 0 := by simp [arc]
    simp only [f,ha,sub_zero] at hi
    linarith
  have ct : Continuous (fun δ => Real.sqrt (E b + δ) - Real.sqrt (E a + δ)) := by fun_prop
  have hh := le_of_tendsto (ct.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono fun δ h' => bound δ h')
  simp only [add_zero] at hh
  exact hh

lemma compact_radius (h : IsRiemannianMetric g) (p : V) (R : ℝ) :
    IsCompact {v | radius g p v ≤ R} := by
  let F := frame h
  let A := ((F.a p).prod (F.b p)).toLinearMap
  have hk : LinearMap.ker A = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have hp := (h.2.2 p).dotProduct_mulVec_pos hn
    rw [star_trivial] at hp
    change 0 < pairing g p v v at hp
    rw [F.gram_all,show F.a p v = 0 from congrArg Prod.fst hv,
      show F.b p v = 0 from congrArg Prod.snd hv] at hp
    simp at hp
  have cc := (LinearMap.isClosedEmbedding_of_injective hk).isCompact_preimage
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))
  have cr : Continuous (radius g p) :=
    ((pairing_continuous h).comp (continuous_const.prodMk continuous_id)).sqrt
  apply cc.of_isClosed_subset (isClosed_le cr continuous_const)
  intro v hv
  have hp := Real.sq_sqrt (pairing_nonneg h p v)
  change radius g p v ^ 2 = _ at hp
  rw [F.gram_all] at hp
  have ha := abs_le_of_sq_le_sq (show F.a p v ^ 2 ≤ radius g p v ^ 2 by
    nlinarith [sq_nonneg (F.b p v)]) (Real.sqrt_nonneg _)
  have hb := abs_le_of_sq_le_sq (show F.b p v ^ 2 ≤ radius g p v ^ 2 by
    nlinarith [sq_nonneg (F.a p v)]) (Real.sqrt_nonneg _)
  exact ⟨abs_le.mp (ha.trans hv),abs_le.mp (hb.trans hv)⟩

lemma compact_lift_bound (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {γ : ℝ → V} (hg : ContDiff ℝ 1 γ) :
    ∃ K : Set V, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℝ → V,
      ContinuousOn q (Icc 0 t) → q 0 = 0 → EqOn (expAt hc p ∘ q) γ (Icc 0 t) → q t ∈ K := by
  have ca : Continuous (arc g γ 0) :=
    continuous_iff_continuousAt.mpr fun t => (arc_deriv h hg 0 t).continuousAt
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ca.continuousOn
  refine ⟨_,compact_radius h p R,?_⟩
  intro t ht q cq hq he
  have hh := lifted_arc_bound h hc hf p hg ht.1 cq he
  have hz : radius g p (q 0) = 0 := by simp [hq,radius,pairing]
  rw [hz,sub_zero] at hh
  exact hh.trans ((le_abs_self _).trans (hR t ht))

end
end Plane283476

/-! Continuation of inverse branches of the exponential map along paths. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def LiftsTo (f : V → V) (γ : ℝ → V) (t : ℝ) :=
  ∃ q : ℝ → V, ContinuousOn q (Icc 0 t) ∧ q 0 = 0 ∧ EqOn (f ∘ q) γ (Icc 0 t)

lemma extend_inverse {f : V → V} {γ q : ℝ → V} (cg : Continuous γ)
    {a b : ℝ} (ha : 0 ≤ a) (cq : ContinuousOn q (Icc 0 a))
    (hq : q 0 = 0) (he : EqOn (f ∘ q) γ (Icc 0 a))
    (e : OpenPartialHomeomorph V V) (ef : f = e) (hs : q a ∈ e.source)
    (htar : MapsTo γ (Icc a b) e.target) : LiftsTo f γ b := by
  let v := fun t => e.symm (γ t)
  have hv : ContinuousOn v (Icc a b) := e.symm.continuousOn.comp cg.continuousOn htar
  have ha' : q a = v a := by
    unfold v
    rw [← he (right_mem_Icc.mpr ha),Function.comp_apply,ef,e.left_inv hs]
  refine ⟨fun t => if t ≤ a then q t else v t,?_,by simp [ha,hq],?_⟩
  · apply ContinuousOn.if
    · intro t ht
      have heq : t = a := frontier_le_subset_eq continuous_id continuous_const ht.2
      exact heq.symm ▸ ha'
    · apply cq.mono
      intro t ht
      have hle : t ≤ a := closure_minimal (Subset.rfl : {r | r ≤ a} ⊆ Iic a) isClosed_Iic ht.2
      exact ⟨ht.1.1,hle⟩
    · apply hv.mono
      intro t ht
      have hle : a ≤ t := closure_minimal (show {r | ¬r ≤ a} ⊆ Ici a from
        fun _ h => (lt_of_not_ge h).le) isClosed_Ici ht.2
      exact ⟨hle,ht.1.2⟩
  · intro t ht
    rw [Function.comp_apply]
    split_ifs with h
    · exact he ⟨ht.1,h⟩
    · rw [ef]
      exact e.right_inv (htar ⟨(lt_of_not_ge h).le,ht.2⟩)

lemma continue_inverse {f : V → V} (hf : IsLocalHomeomorph f)
    {γ : ℝ → V} (cg : Continuous γ) (h₀ : γ 0 = f 0)
    {K : Set V} (hk : IsCompact K) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℝ → V,
      ContinuousOn q (Icc 0 t) → q 0 = 0 → EqOn (f ∘ q) γ (Icc 0 t) → q t ∈ K) :
    LiftsTo f γ 1 := by
  let S := {t ∈ Icc (0 : ℝ) 1 | LiftsTo f γ t}
  have hS : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl,zero_le_one⟩,fun _ => 0,continuousOn_const,rfl,?_⟩
    intro t ht
    have ht' := le_antisymm ht.2 ht.1
    subst t
    exact h₀.symm
  have hB : BddAbove S := ⟨1,fun _ h => h.1.2⟩
  let T := sSup S
  have hT : T ≤ 1 := csSup_le ⟨0,hS⟩ (fun _ h => h.1.2)
  obtain ⟨t,_,ht,hs⟩ := exists_seq_tendsto_sSup ⟨0,hS⟩ hB
  choose q cq hq he using fun n => (hs n).2
  obtain ⟨v,_,φ,hm,hv⟩ := hk.tendsto_subseq
    (fun n => hb (t n) (hs n).1 (q n) (cq n) (hq n) (he n))
  have hd : f v = γ T := by
    have h₁ := (hf.continuous.tendsto v).comp hv
    have h₂ := (cg.tendsto T).comp (ht.comp hm.tendsto_atTop)
    have h₃ : Tendsto (fun n => γ (t (φ n))) atTop (𝓝 (f v)) :=
      h₁.congr' (Eventually.of_forall fun n => he (φ n) (right_mem_Icc.mpr (hs (φ n)).1.1))
    exact tendsto_nhds_unique h₃ h₂
  obtain ⟨e,hv',ef⟩ := hf v
  have htar : γ T ∈ e.target := by rw [← hd,ef]; exact e.map_source hv'
  obtain ⟨a,b,hab,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((cg.tendsto T).eventually (e.open_target.eventually_mem htar))
  obtain ⟨n,hn,hn'⟩ := ((hv.eventually (e.open_source.eventually_mem hv')).and
    ((ht.comp hm.tendsto_atTop).eventually (lt_mem_nhds hab.1))).exists
  let r := min 1 ((T+b)/2)
  have hr : T ≤ r := le_min hT (by linarith [hab.2])
  have hr' : r < b := lt_of_le_of_lt (min_le_right _ _) (by linarith [hab.2])
  have hq' := extend_inverse (b := r) cg (hs (φ n)).1.1 (cq (φ n)) (hq (φ n))
    (he (φ n)) e ef hn (fun _ hu => hi ⟨lt_of_lt_of_le hn' hu.1,lt_of_le_of_lt hu.2 hr'⟩)
  have hrS : r ∈ S := ⟨⟨le_trans (le_csSup hB hS) hr,min_le_left _ _⟩,hq'⟩
  have hrT : r ≤ T := le_csSup hB hrS
  have h1 : r = 1 := by
    rcases le_total 1 ((T+b)/2) with h | h
    · exact min_eq_left h
    · have h' : r = (T+b)/2 := min_eq_right h
      linarith [hab.2]
  rwa [← h1]

lemma exp_lifts (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {γ : ℝ → V} (hg : ContDiff ℝ 1 γ) (he : γ 0 = p) :
    LiftsTo (expAt hc p) γ 1 := by
  obtain ⟨_,hk,hb⟩ := compact_lift_bound h hc hf p hg
  exact continue_inverse (exp_local_homeo h hc hf p) hg.continuous
    (he.trans (exp_zero h hc p).symm) hk hb

theorem exp_bijective (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) : Function.Bijective (expAt hc p) := by
  let γ := fun y : V => fun t : ℝ => p + t • (y-p)
  have hl (y : V) : LiftsTo (expAt hc p) (γ y) 1 :=
    exp_lifts h hc hf p (by unfold γ; fun_prop) (by simp [γ])
  choose q cq hq he using hl
  let L := fun z : unitInterval × V => q z.2 z.1
  let F : C(unitInterval × V, V) := ⟨fun z => γ z.2 z.1, by unfold γ; fun_prop⟩
  have homeo := exp_local_homeo h hc hf p
  have sep := T2Space.isSeparatedMap (expAt hc p)
  have cl : Continuous L := by
    apply homeo.continuous_lift sep F (funext fun z => he z.2 z.1.2)
    · change Continuous fun y => q y 0
      simp only [hq]
      exact continuous_const
    · intro y
      exact (cq y).comp_continuous continuous_subtype_val (fun t => t.2)
  let Q := fun y => q y 1
  have cQ : Continuous Q := cl.comp (show Continuous fun y : V => ((1 : unitInterval),y) by fun_prop)
  have right (y) : expAt hc p (Q y) = y := by
    have hh := he y (right_mem_Icc.mpr zero_le_one)
    simpa only [Function.comp_apply,γ,one_smul,add_sub_cancel] using hh
  have left : Q ∘ expAt hc p = id := by
    apply sep.eq_of_comp_eq homeo.isLocallyInjective (cQ.comp homeo.continuous) continuous_id
      (by ext x : 1; exact right (expAt hc p x)) (Q 0)
    simp [right]
  exact ⟨Function.LeftInverse.injective (fun v => congrFun left v),
    Function.RightInverse.surjective right⟩

end
end Plane283476

/-! Global exponential coordinates and incidence of complete geodesics. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def expHomeo (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) : V ≃ₜ V :=
  (exp_local_homeo h hc hf p).toHomeomorphOfBijective (exp_bijective h hc hf p)

lemma expHomeo_apply (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p v : V) :
    expHomeo h hc hf p v = expAt hc p v := rfl

lemma log_strict (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p y : V) :
    ∃ L : V ≃L[ℝ] V, HasStrictFDerivAt (expHomeo h hc hf p).symm (L : V →L[ℝ] V) y := by
  let E := expHomeo h hc hf p
  obtain ⟨L,hl⟩ := exp_equiv_deriv h hc hf p (E.symm y)
  exact ⟨L.symm,hl.of_local_left_inverse E.symm.continuous.continuousAt
    (Eventually.of_forall E.apply_symm_apply)⟩

variable {γ : ℝ → V}

lemma exp_geodesic (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hg : IsGeodesic g γ) (s t : ℝ) :
    expAt hc (γ s) ((t-s) • deriv γ s) = γ t := by
  rw [exp_radial h, ray_eq h hc (affine_geodesic hg 1 s) _ (by simp [affine])
    (by simp [affine_deriv hg])]
  simp [affine]

lemma log_geodesic (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsGeodesic g γ) (s t : ℝ) :
    (expHomeo h hc hf (γ s)).symm (γ t) = (t-s) • deriv γ s :=
  (expHomeo h hc hf (γ s)).symm_apply_eq.mpr (exp_geodesic h hc hg s t).symm

theorem geodesic_embedding (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) : Topology.IsClosedEmbedding γ := by
  have he : γ = (expHomeo h hc hf (γ 0)) ∘ (fun t : ℝ => t • deriv γ 0) := by
    funext t
    simpa only [sub_zero, Function.comp_apply, expHomeo_apply] using (exp_geodesic h hc hg.1 0 t).symm
  rw [he]
  exact (expHomeo h hc hf (γ 0)).isClosedEmbedding.comp (isClosedEmbedding_smul_left hg.2)

theorem geodesic_proper (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) : IsProperMap γ :=
  (geodesic_embedding h hc hf hg).isProperMap

lemma exp_line (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hg : IsGeodesic g γ) {p : V} (hp : γ 0 = p) :
    range γ = range (fun t : ℝ => expAt hc p (t • deriv γ 0)) := by
  subst p
  apply congrArg range
  funext t
  simpa only [sub_zero] using (exp_geodesic h hc hg 0 t).symm

theorem join_unique (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {p q : V} (hpq : p ≠ q) :
    ∃! A, Line g A ∧ p ∈ A ∧ q ∈ A := by
  let E := expHomeo h hc hf p
  let v := E.symm q
  have hv : expAt hc p v = q := E.apply_symm_apply q
  have hn : v ≠ 0 := by
    intro he
    rw [he,exp_zero h] at hv
    exact hpq hv
  have hg := ray_complete hc (z := (p,v)) hn
  refine ⟨range (ray hc (p,v)),⟨⟨_,hg,rfl⟩,⟨0,(ray_initial hc _).1⟩,⟨1,hv⟩⟩,?_⟩
  rintro B ⟨hb,hp,hq⟩
  obtain ⟨σ,hs,h₀,rfl⟩ := hb.at_point h hp
  obtain ⟨t,rfl⟩ := hq
  have ht : t ≠ 0 := by rintro rfl; exact hpq h₀.symm
  have hv' : v = t • deriv σ 0 := by
    apply (exp_bijective h hc hf p).1
    rw [hv]
    simpa only [h₀, sub_zero] using (exp_geodesic h hc hs.1 0 t).symm
  rw [show (p,v) = (p,t • deriv σ 0) by rw [hv'], ray_rescale h hc _ _ ht,
    ray_eq h hc hs.1 _ h₀ rfl]

theorem lines_meet_once (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {A B : Set V} (ha : Line g A) (hb : Line g B)
    (hn : ¬ Parallel A B) : ∃! p, p ∈ A ∧ p ∈ B := by
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp (show ¬ Disjoint A B from fun d => hn (Or.inr d))
  refine ⟨p,⟨hp,hp'⟩,?_⟩
  rintro q ⟨hq,hq'⟩
  by_contra he
  exact hn (Or.inl ((join_unique h hc hf he).unique ⟨ha,hq,hp⟩ ⟨hb,hq',hp'⟩))

def geoDist (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p q : V) := radius g p ((expHomeo h hc hf p).symm q)

theorem distance_le_length (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : ContDiff ℝ 1 γ) {a b : ℝ} (hab : a ≤ b) :
    geoDist h hc hf (γ a) (γ b) ≤ arc g γ a b := by
  let E := expHomeo h hc hf (γ a)
  let q := E.symm ∘ γ
  have cq : Continuous q := E.symm.continuous.comp hg.continuous
  have h₀ : q a = 0 := E.injective ((E.apply_symm_apply _).trans (exp_zero h hc _).symm)
  have hh := lifted_arc_bound h hc hf (γ a) hg hab cq.continuousOn
    (fun t _ => E.apply_symm_apply (γ t))
  rw [h₀,show radius g (γ a) 0 = 0 by simp [radius,pairing],sub_zero] at hh
  exact hh

theorem geodesic_distance (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsGeodesic g γ) (a b : ℝ) :
    geoDist h hc hf (γ a) (γ b) = |b-a| * pathSpeed g γ 0 := by
  unfold geoDist radius pathSpeed
  rw [log_geodesic h hc hf hg,constant_speed h hg 0 a]
  have he : pairing g (γ a) ((b-a) • deriv γ a) ((b-a) • deriv γ a) =
      (b-a)^2 * energy g γ a := by
    simp only [energy,(frame h).gram_all,map_smul,smul_eq_mul]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem minimizing (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsGeodesic g γ) {a b : ℝ} (hab : a ≤ b) :
    geoDist h hc hf (γ a) (γ b) = arc g γ a b := by
  have he : pathSpeed g γ = fun _ => pathSpeed g γ 0 :=
    funext fun t => congrArg Real.sqrt (constant_speed h hg t 0)
  rw [geodesic_distance h hc hf hg,arc, he,intervalIntegral.integral_const,
    smul_eq_mul,abs_of_nonneg (sub_nonneg.mpr hab)]

end
end Plane283476

/-! The intrinsic distance and separation into open half-planes. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

lemma radial_triangle (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {γ : ℝ → V} (hg : IsGeodesic g γ) :
    geoDist h hc hf p (γ 1) ≤ geoDist h hc hf p (γ 0) + geoDist h hc hf (γ 0) (γ 1) := by
  let E := expHomeo h hc hf p
  let q := E.symm ∘ γ
  have cq : Continuous q := E.symm.continuous.comp hg.1.continuous
  have hh := lifted_arc_bound h hc hf p (hg.1.of_le (by norm_num)) zero_le_one cq.continuousOn
    (fun t _ => E.apply_symm_apply (γ t))
  rw [← minimizing h hc hf hg zero_le_one] at hh
  exact sub_le_iff_le_add'.mp hh

lemma joining_geodesic (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p q : V) : ∃ γ, IsGeodesic g γ ∧ γ 0 = p ∧ γ 1 = q := by
  obtain ⟨v,hv⟩ := (exp_bijective h hc hf p).2 q
  exact ⟨_,ray_geodesic hc (p,v),(ray_initial hc (p,v)).1,hv⟩

lemma geoDist_triangle (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p q r : V) :
    geoDist h hc hf p r ≤ geoDist h hc hf p q + geoDist h hc hf q r := by
  obtain ⟨γ,hg,rfl,rfl⟩ := joining_geodesic h hc hf q r
  exact radial_triangle h hc hf p hg

lemma geoDist_symm (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p q : V) : geoDist h hc hf p q = geoDist h hc hf q p := by
  obtain ⟨γ,hg,rfl,rfl⟩ := joining_geodesic h hc hf p q
  rw [geodesic_distance h hc hf hg,geodesic_distance h hc hf hg,abs_sub_comm]

lemma geoDist_zero (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p q : V) : geoDist h hc hf p q = 0 ↔ p = q := by
  let E := expHomeo h hc hf p
  have he : E 0 = p := exp_zero h hc p
  change radius g p (E.symm q) = 0 ↔ p = q
  constructor
  · intro hz
    have hv : E.symm q = 0 := by
      by_contra hn
      have hp := (h.2.2 p).dotProduct_mulVec_pos hn
      rw [star_trivial] at hp
      exact (Real.sqrt_pos.mpr hp).ne' hz
    exact he.symm.trans ((congrArg E hv.symm).trans (E.apply_symm_apply q))
  · intro hp
    have hz : E.symm q = 0 := E.injective ((E.apply_symm_apply q).trans (he.trans hp).symm)
    simp [radius,hz,pairing]

lemma detV_collinear {v w : V} (hv : v ≠ 0) :
    detV v w = 0 ↔ ∃ a : ℝ, w = a • v := by
  constructor
  · intro hd
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    refine ⟨w i / v i,sub_eq_zero.mp (detV_zero hi ?_ ?_)⟩
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi,sub_self]
    · simp only [detV,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      unfold detV at hd
      linear_combination hd
  · rintro ⟨a,rfl⟩
    simp only [detV,Pi.smul_apply,smul_eq_mul]
    ring

lemma cross_positive {v : V} (hv : v ≠ 0) : ∃ w, 0 < crossForm v w := by
  refine ⟨![-v 1,v 0],?_⟩
  rw [crossForm_apply]
  simp [detV]
  have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! he
    apply hv
    ext i
    fin_cases i
    · exact he.1
    · exact he.2
  rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h]

theorem line_separates (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {A : Set V} (ha : Line g A) :
    ∃ U W : Set V, IsOpen U ∧ IsOpen W ∧ IsConnected U ∧ IsConnected W ∧
      Disjoint U W ∧ Aᶜ = U ∪ W := by
  obtain ⟨γ,hg,rfl⟩ := ha
  let E := expHomeo h hc hf (γ 0)
  let f := crossForm (deriv γ 0)
  have he (x : V) : x ∈ range γ ↔ f (E.symm x) = 0 := by
    rw [show f (E.symm x) = detV (deriv γ 0) (E.symm x) from rfl,detV_collinear hg.2]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t-0,log_geodesic h hc hf hg.1 0 t⟩
    · rintro ⟨t,ht⟩
      refine ⟨t,?_⟩
      apply E.symm.injective
      rw [ht]
      simpa only [sub_zero] using log_geodesic h hc hf hg.1 0 t
  let U := {v | 0 < f v}
  let W := {v | f v < 0}
  have hu : IsOpen U := isOpen_lt continuous_const f.continuous
  have hw : IsOpen W := isOpen_lt f.continuous continuous_const
  obtain ⟨v,hv⟩ := cross_positive hg.2
  have cu : IsConnected U := (convex_halfSpace_gt f.toLinearMap.isLinear 0).isConnected ⟨v,hv⟩
  have cw : IsConnected W := (convex_halfSpace_lt f.toLinearMap.isLinear 0).isConnected
    ⟨-v,show f (-v) < 0 by rw [map_neg]; exact neg_lt_zero.mpr hv⟩
  refine ⟨E '' U,E '' W,E.isOpenMap _ hu,E.isOpenMap _ hw,cu.image _ E.continuous.continuousOn,
    cw.image _ E.continuous.continuousOn,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨u,hu',rfl⟩ ⟨w,hw',he'⟩
    have heq : w = u := E.injective he'
    subst w
    exact lt_asymm (show 0 < f u from hu') (show f u < 0 from hw')
  · ext x
    have hm (S : Set V) : x ∈ E '' S ↔ E.symm x ∈ S := by
      constructor
      · rintro ⟨u,h',rfl⟩
        rwa [E.symm_apply_apply]
      · exact fun h' => ⟨_,h',E.apply_symm_apply x⟩
    rw [mem_compl_iff,he,mem_union,hm,hm]
    exact ne_iff_lt_or_gt.trans or_comm

end
end Plane283476

/-! The forward limit of scalar Jacobi fields with a prescribed terminal zero. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

variable {K j k : ℝ → ℝ}

def logSlope (j : ℝ → ℝ) (t : ℝ) := deriv j t / j t

lemma Jacobi.scale (hj : Jacobi K j) (a : ℝ) : Jacobi K (fun t => a * j t) := by
  have he : deriv (fun t => a * j t) = fun t => a * deriv j t :=
    funext fun t => ((hj t).1.const_mul a).deriv
  intro t
  rw [he]
  refine ⟨(hj t).1.const_mul a,?_⟩
  convert! (hj t).2.const_mul a using 1
  ring

lemma Jacobi.sub (hj : Jacobi K j) (hk : Jacobi K k) : Jacobi K (fun t => j t - k t) := by
  have he : deriv (fun t => j t - k t) = fun t => deriv j t - deriv k t :=
    funext fun t => ((hj t).1.sub (hk t).1).deriv
  intro t
  rw [he]
  refine ⟨(hj t).1.sub (hk t).1,?_⟩
  convert! (hj t).2.sub (hk t).2 using 1
  ring

structure Fundamental (K j k : ℝ → ℝ) : Prop where
  first : Jacobi K j
  second : Jacobi K k
  pos : ∀ t, 0 < j t
  init : j 0 = 1
  zero : k 0 = 0
  slope : deriv k 0 = 1

lemma fundamental_exists (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) :
    ∃ j k, Fundamental (jacobiCoeff h hc x) j k := by
  obtain ⟨j,hj,hp⟩ := positive_field h hc hf hx
  obtain ⟨v,hv⟩ := cross_positive hx
  let k := (vary h hc x (0,v)).normal (frame h)
  have hk := scalar_variation h hc x (0,v)
  have h₀ : k 0 = 0 := by unfold k; rw [normal_initial]; simp [detV]
  have h₁ : 0 < deriv k 0 := by
    unfold k
    rw [slope_vertical h hc x (0,v) _ rfl]
    exact mul_pos ((frame h).orient _) hv
  refine ⟨_,_,hj.scale (j 0)⁻¹,hk.scale (deriv k 0)⁻¹,fun t => mul_pos (inv_pos.mpr (hp 0))
    (hp t),inv_mul_cancel₀ (hp 0).ne',?_,?_⟩
  · change (deriv k 0)⁻¹ * k 0 = 0
    rw [h₀,mul_zero]
  · exact ((hk 0).1.const_mul (deriv k 0)⁻¹).deriv.trans (inv_mul_cancel₀ h₁.ne')

def terminalField (j k : ℝ → ℝ) (T t : ℝ) := j t - (j T / k T) * k t

def LeastSlope (K u : ℝ → ℝ) : Prop :=
  Jacobi K u ∧ (∀ t, 0 < u t) ∧
    ∀ v, Jacobi K v → (∀ t, 0 < v t) → logSlope u 0 ≤ logSlope v 0

namespace Fundamental
variable (H : Fundamental K j k)
include H

lemma ratio_mono : StrictMono (k / j) := by
  apply strictMono_of_deriv_pos
  intro t
  have hd : HasDerivAt (k / j) (W k j t / j t ^ 2) t :=
    (H.second t).1.div (H.first t).1 (H.pos t).ne'
  rw [hd.deriv,wronskian_constant H.second H.first t 0]
  have he : W k j 0 = 1 := by simp [W,H.slope,H.init,H.zero]
  rw [he]
  exact div_pos one_pos (pow_pos (H.pos t) _)

lemma positive {t : ℝ} (ht : 0 < t) : 0 < k t := by
  have he := H.ratio_mono ht
  rw [Pi.div_apply,Pi.div_apply,H.zero,zero_div] at he
  exact (div_pos_iff_of_pos_right (H.pos t)).mp he

lemma decreasing {s t : ℝ} (hs : 0 < s) (ht : s < t) : j t / k t < j s / k s := by
  have hh := (div_lt_div_iff₀ (H.pos s) (H.pos t)).mp (H.ratio_mono ht)
  rw [div_lt_div_iff₀ (H.positive (hs.trans ht)) (H.positive hs)]
  simpa only [mul_comm] using hh

lemma ratio_limit :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun t => j t / k t) atTop (𝓝 a) ∧
      ∀ t, 0 < j t - a * k t := by
  let f := fun t : ℝ => j (max t 1) / k (max t 1)
  have hp (t : ℝ) : 0 < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm : Antitone f := by
    intro s t h
    rcases (max_le_max h (le_refl (1 : ℝ))).lt_or_eq with ht | ht
    · exact (H.decreasing (hp s) ht).le
    · unfold f
      rw [ht]
  have hb : ∀ t, 0 ≤ f t := fun t => (div_pos (H.pos _) (H.positive (hp t))).le
  have hl (t : ℝ) := ciInf_le (show BddBelow (range f) from
    ⟨0,by rintro _ ⟨u,rfl⟩; exact hb u⟩) t
  have ha : 0 ≤ iInf f := le_ciInf hb
  refine ⟨iInf f,ha,?_,?_⟩
  · have ht := tendsto_atTop_ciInf hm (show BddBelow (range f) from
      ⟨0,by rintro _ ⟨u,rfl⟩; exact hb u⟩)
    exact ht.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t h; simp [f,h])
  intro t
  apply sub_pos.mpr
  by_cases ht : 0 < t
  · apply (lt_div_iff₀ (H.positive ht)).mp
    exact (hl (t+1)).trans_lt (H.decreasing ht
      (lt_of_lt_of_le (by linarith : t < t+1) (le_max_left _ _)))
  · have he := H.ratio_mono.monotone (le_of_not_gt ht)
    rw [Pi.div_apply,Pi.div_apply,H.zero,zero_div] at he
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha
      (by simpa using (div_le_iff₀ (H.pos t)).mp he)) (H.pos t)

lemma expand {v : ℝ → ℝ} (hv : Jacobi K v) (t : ℝ) :
    v t = j t * v 0 - k t * (deriv j 0 * v 0 - deriv v 0) := by
  have h₁ := wronskian_constant H.second H.first t 0
  have h₂ := wronskian_constant H.first hv t 0
  have h₃ := wronskian_constant H.second hv t 0
  simp only [W,H.slope,H.zero,H.init,one_mul,zero_mul,sub_zero] at h₁ h₂ h₃
  linear_combination j t * h₃ - k t * h₂ - v t * h₁

lemma least_limit :
    ∃ u, LeastSlope K u ∧ u 0 = 1 ∧
      (∀ T > 0, Jacobi K (terminalField j k T) ∧ terminalField j k T 0 = 1 ∧
        terminalField j k T T = 0) ∧
      ∀ t, Tendsto (fun T => terminalField j k T t) atTop (𝓝 (u t)) ∧
        Tendsto (fun T => deriv (terminalField j k T) t) atTop (𝓝 (deriv u t)) := by
  obtain ⟨a,_,ha,hp⟩ := H.ratio_limit
  let u := fun t => j t - a * k t
  have hu : Jacobi K u := H.first.sub (H.second.scale a)
  have du (t) : deriv u t = deriv j t - a * deriv k t :=
    ((H.first t).1.sub ((H.second t).1.const_mul a)).deriv
  have hz : u 0 = 1 := by simp [u,H.init,H.zero]
  refine ⟨u,⟨hu,hp,?_⟩,hz,?_,?_⟩
  · intro v hv hvp
    have hl := (ha.mul_const (v 0)).sub_const (deriv j 0 * v 0 - deriv v 0)
    have hh : 0 ≤ a * v 0 - (deriv j 0 * v 0 - deriv v 0) := by
      apply ge_of_tendsto hl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hn := (H.positive ht).ne'
      have he : j t / k t * v 0 - (deriv j 0 * v 0 - deriv v 0) = v t / k t := by
        rw [H.expand hv t]
        field_simp
      rw [he]
      exact (div_pos (hvp t) (H.positive ht)).le
    rw [logSlope,logSlope,hz,du,H.slope,div_one,mul_one,le_div_iff₀ (hvp 0)]
    linarith
  · intro T hT
    exact ⟨H.first.sub (H.second.scale _),by simp [terminalField,H.init,H.zero],
      by simp [terminalField,div_mul_cancel₀ _ (H.positive hT).ne']⟩
  · intro t
    have dT (T) : deriv (terminalField j k T) t = deriv j t - (j T / k T) * deriv k t :=
      ((H.first t).1.sub ((H.second t).1.const_mul _)).deriv
    simp only [dT,du]
    exact ⟨tendsto_const_nhds.sub (ha.mul_const _),tendsto_const_nhds.sub (ha.mul_const _)⟩

end Fundamental

end
end Plane283476

/-! Extremal logarithmic derivatives on complete regular orbits. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

variable {K j k : ℝ → ℝ}

lemma Jacobi.translate (hj : Jacobi K j) (s : ℝ) :
    Jacobi (fun t => K (s+t)) (fun t => j (s+t)) := by
  have he (t) : HasDerivAt (fun r => j (s+r)) (deriv j (s+t)) t := by
    simpa only [Function.comp_def,mul_one] using (hj (s+t)).1.comp (h := fun r => s+r) t
      ((hasDerivAt_id' t).const_add s)
  have hd : deriv (fun r => j (s+r)) = fun t => deriv j (s+t) := funext fun t => (he t).deriv
  intro t
  rw [hd]
  refine ⟨he t,?_⟩
  simpa only [Function.comp_def,mul_one] using (hj (s+t)).2.comp (h := fun r => s+r) t
    ((hasDerivAt_id' t).const_add s)

lemma slope_compare (hj : Jacobi K j) (hk : Jacobi K k)
    (hp : ∀ t, 0 < j t) (hq : ∀ t, 0 < k t) (s t : ℝ)
    (hs : logSlope j s ≤ logSlope k s) : logSlope j t ≤ logSlope k t := by
  rw [logSlope,logSlope,div_le_div_iff₀ (hp s) (hq s)] at hs
  rw [logSlope,logSlope,div_le_div_iff₀ (hp t) (hq t)]
  have he := wronskian_constant hj hk s t
  unfold W at he
  linarith

lemma logSlope_translate (hj : Jacobi K j) (s t : ℝ) :
    logSlope (fun r => j (s+r)) t = logSlope j (s+t) := by
  have hd := (hj (s+t)).1.comp (h := fun r => s+r) t ((hasDerivAt_id' t).const_add s)
  simp only [Function.comp_def,mul_one] at hd
  rw [logSlope,logSlope,hd.deriv]

lemma LeastSlope.translate (hj : LeastSlope K j) (s : ℝ) :
    LeastSlope (fun t => K (s+t)) (fun t => j (s+t)) := by
  refine ⟨hj.1.translate s,fun t => hj.2.1 _,?_⟩
  intro v hv hp
  have hv' : Jacobi K (fun t => v (-s+t)) := by
    simpa only [add_neg_cancel_left] using hv.translate (-s)
  have he := hj.2.2 _ hv' (fun _ => hp _)
  have ht := slope_compare hj.1 hv' hj.2.1 (fun _ => hp _) 0 s he
  rw [logSlope_translate hv,neg_add_cancel] at ht
  rwa [logSlope_translate hj.1,add_zero]

lemma least_exists (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) :
    ∃ u, LeastSlope (jacobiCoeff h hc x) u := by
  obtain ⟨_,_,H⟩ := fundamental_exists h hc hf hx
  obtain ⟨u,hu,_⟩ := H.least_limit
  exact ⟨u,hu⟩

def forward (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (x : Phase) : ℝ := by
  classical
  exact if hx : x.2 ≠ 0 then logSlope (least_exists h hc hf hx).choose 0 else 0

lemma forward_eq (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0)
    (hj : LeastSlope (jacobiCoeff h hc x) j) : forward h hc hf x = logSlope j 0 := by
  rw [forward,dif_pos hx]
  have hk := (least_exists h hc hf hx).choose_spec
  exact le_antisymm (hk.2.2 j hj.1 hj.2.1) (hj.2.2 _ hk.1 hk.2.1)

lemma flow_energy (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (t : ℝ) :
    pairing g (flow hc x t).1 (flow hc x t).2 (flow hc x t).2 = pairing g x.1 x.2 x.2 := by
  have he := constant_speed h (ray_geodesic hc x) t 0
  unfold energy at he
  rw [(ray_initial hc x).1,(ray_initial hc x).2.deriv] at he
  exact he

lemma coeff_shift (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (s : ℝ) :
    jacobiCoeff h hc (flow hc x s) = fun t => jacobiCoeff h hc x (s+t) := by
  funext t
  simp only [jacobiCoeff,ray,flow_add h,flow_energy h]

lemma forward_orbit (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0)
    (hj : LeastSlope (jacobiCoeff h hc x) j) :
    (fun t => forward h hc hf (flow hc x t)) = logSlope j := by
  funext t
  have hn : (flow hc x t).2 ≠ 0 := regular h (ray_complete hc hx) t
  have ht : LeastSlope (jacobiCoeff h hc (flow hc x t)) (fun s => j (t+s)) := by
    rw [coeff_shift h hc]
    exact hj.translate t
  rw [forward_eq h hc hf hn ht,logSlope_translate hj.1,add_zero]

theorem forward_riccati (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => forward h hc hf (flow hc x s))
      (-(forward h hc hf (flow hc x t) ^ 2) - jacobiCoeff h hc x t) t := by
  obtain ⟨j,hj⟩ := least_exists h hc hf hx
  have he := forward_orbit h hc hf hx hj
  rw [he,congrFun he t]
  exact logarithmic_deriv hj.1 hj.2.1 t

theorem forward_unit (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {μ : MeasureTheory.Measure Phase}
    (hu : ∀ᵐ x ∂μ, pairing g x.1 x.2 x.2 = 1) :
    Riccati h hc μ (forward h hc hf) := by
  filter_upwards [hu] with x hx
  have hn : x.2 ≠ 0 := by
    intro he
    simp [pairing,he] at hx
  intro t
  simpa only [jacobiCoeff, hx,one_mul,ray] using forward_riccati h hc hf hn t

open MeasureTheory in
theorem flat_of_forward_energy (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {μ : Measure Phase} [Measure.IsOpenPosMeasure (μ.map Prod.fst)]
    (hu : ∀ᵐ x ∂μ, pairing g x.1 x.2 x.2 = 1)
    (hinv : ∀ t, MeasurePreserving (fun z => flow hc z t) μ μ)
    (hi : Integrable (fun z => forward h hc hf z ^ 2) μ)
    (he : ∫ z, forward h hc hf z ^ 2 ∂μ = 0) :
    IsEuclideanPlane g :=
  euclidean_of_zero_energy h hc (forward_unit h hc hf hu) hinv hi he

end
end Plane283476

/-! Time reversal and the two extremal Riccati solutions. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def flipState (x : Phase) : Phase := (x.1,-x.2)

lemma reverse_ray (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) : ray hc (flipState x) = fun t => ray hc x (-t) := by
  have hg := ray_geodesic hc x
  rw [ray_eq h hc (affine_geodesic hg (-1) 0) _ (by
    simpa [affine,flipState] using (ray_initial hc x).1) (by
    simp [affine_deriv hg,(ray_initial hc x).2.deriv,flipState])]
  funext t
  simp [affine]

lemma reverse_coeff (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) : jacobiCoeff h hc (flipState x) = fun t => jacobiCoeff h hc x (-t) := by
  funext t
  rw [jacobiCoeff,jacobiCoeff,reverse_ray h]
  simp only [flipState,(frame h).gram_all,map_neg,neg_mul_neg]

lemma reverse_flow (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (t : ℝ) : flow hc (flipState x) (-t) = flipState (flow hc x t) := by
  have hh := (velocity (ray_geodesic hc x) (-(-t))).scomp
    (h := fun r => -r) (-t) (hasDerivAt_neg' (-t))
  simp only [Function.comp_def,neg_neg,neg_one_smul] at hh
  change (ray hc (flipState x) (-t),deriv (ray hc (flipState x)) (-t)) =
    (ray hc x t,-deriv (ray hc x) t)
  simp only [reverse_ray h,hh.deriv,neg_neg]

def backward (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (x : Phase) := -forward h hc hf (flipState x)

lemma mirror_deriv {K j : ℝ → ℝ} (hj : Jacobi K j) (t : ℝ) :
    deriv (fun r => j (-r)) t = -deriv j (-t) := by
  have he := (hj (-t)).1.comp (h := fun r => -r) t (hasDerivAt_neg' t)
  simp only [Function.comp_def,mul_neg_one] at he
  exact he.deriv

lemma mirror_jacobi {K j : ℝ → ℝ} (hj : Jacobi K j) :
    Jacobi (fun t => K (-t)) (fun t => j (-t)) := by
  intro t
  rw [show deriv (fun r => j (-r)) = fun r => -deriv j (-r) from funext (mirror_deriv hj)]
  have hd := (hj (-t)).1.comp (h := fun r => -r) t (hasDerivAt_neg' t)
  have hh := ((hj (-t)).2.comp (h := fun r => -r) t (hasDerivAt_neg' t)).neg
  simp only [Function.comp_def,mul_neg_one,neg_neg] at hd hh
  exact ⟨hd,hh⟩

lemma backward_field (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) :
    ∃ j, Jacobi (jacobiCoeff h hc x) j ∧ (∀ t, 0 < j t) ∧
      ∀ t, backward h hc hf (flow hc x t) = logSlope j t := by
  have hn : (flipState x).2 ≠ 0 := neg_ne_zero.mpr hx
  obtain ⟨j,hj⟩ := least_exists h hc hf hn
  have he := mirror_jacobi hj.1
  simp only [reverse_coeff h hc,neg_neg] at he
  refine ⟨_,he,fun t => hj.2.1 _,?_⟩
  intro t
  rw [backward,← reverse_flow h,congrFun (forward_orbit h hc hf hn hj) (-t),
    logSlope,logSlope,mirror_deriv hj.1,neg_div]

theorem backward_riccati (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => backward h hc hf (flow hc x s))
      (-(backward h hc hf (flow hc x t) ^ 2) - jacobiCoeff h hc x t) t := by
  obtain ⟨j,hj,hp,he⟩ := backward_field h hc hf hx
  simp only [he]
  exact logarithmic_deriv hj hp t

theorem forward_le_backward (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (x : Phase) :
    forward h hc hf x ≤ backward h hc hf x := by
  by_cases hx : x.2 = 0
  · simp [backward,forward,flipState,hx]
  obtain ⟨j,hj⟩ := least_exists h hc hf hx
  obtain ⟨k,hk,hp,he⟩ := backward_field h hc hf hx
  have hh := he 0
  rw [flow_zero] at hh
  rw [forward_eq h hc hf hx hj,hh]
  exact hj.2.2 k hk hp

theorem backward_limit (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) :
    ∃ u : ℝ → ℝ, Jacobi (jacobiCoeff h hc x) u ∧ u 0 = 1 ∧ (∀ t, 0 < u t) ∧
      deriv u 0 = backward h hc hf x ∧ ∃ J : ℝ → ℝ → ℝ,
        (∀ T > 0, Jacobi (jacobiCoeff h hc x) (J T) ∧ J T 0 = 1 ∧ J T (-T) = 0) ∧
        ∀ t, Tendsto (fun T => J T t) atTop (𝓝 (u t)) ∧
          Tendsto (fun T => deriv (J T) t) atTop (𝓝 (deriv u t)) := by
  have hn : (flipState x).2 ≠ 0 := neg_ne_zero.mpr hx
  obtain ⟨j,k,H⟩ := fundamental_exists h hc hf hn
  obtain ⟨u,hu,h₀,hJ,ht⟩ := H.least_limit
  have rev {v} (hv : Jacobi (jacobiCoeff h hc (flipState x)) v) :
      Jacobi (jacobiCoeff h hc x) (fun t => v (-t)) := by
    simpa only [reverse_coeff h hc,neg_neg] using mirror_jacobi hv
  refine ⟨_,rev hu.1,by rw [neg_zero,h₀],fun _ => hu.2.1 _,?_,
    fun T t => terminalField j k T (-t),?_,?_⟩
  · rw [mirror_deriv hu.1,neg_zero,backward,forward_eq h hc hf hn hu,logSlope,h₀,div_one]
  · intro T hT
    obtain ⟨hv,hi,he⟩ := hJ T hT
    exact ⟨rev hv,by simp only [neg_zero,hi],by simp only [neg_neg,he]⟩
  · intro t
    have hv (T : ℝ) : Jacobi (jacobiCoeff h hc (flipState x)) (terminalField j k T) :=
      H.first.sub (H.second.scale _)
    refine ⟨(ht (-t)).1,?_⟩
    simp only [mirror_deriv hu.1,mirror_deriv (hv _)]
    exact (ht (-t)).2.neg

theorem backward_unit (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {μ : MeasureTheory.Measure Phase}
    (hu : ∀ᵐ x ∂μ, pairing g x.1 x.2 x.2 = 1) :
    Riccati h hc μ (backward h hc hf) := by
  filter_upwards [hu] with x hx
  have hn : x.2 ≠ 0 := by
    intro he
    simp [pairing,he] at hx
  intro t
  simpa only [jacobiCoeff, hx,one_mul,ray] using backward_riccati h hc hf hn t

end
end Plane283476

/-! Coordinates for a tangent vector to phase space, in two scalar position and slope pairs. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def phaseForm (a : Form) (x : Phase) : Phase →L[ℝ] ℝ :=
  (a x.1).comp (ContinuousLinearMap.fst ℝ V V)

def phaseFrame (F : Frame g) (x : Phase) : TangentMap :=
  let a := readForm F.a x
  let b := readForm F.b x
  let A := phaseForm F.a x
  let B := phaseForm F.b x
  let U := fderiv ℝ (readForm F.a) x
  let W := fderiv ℝ (readForm F.b) x
  let S := phaseForm (spin F) x
  (ContinuousLinearMap.pi ![a • A + b • B,a • U + b • W]).prod
    (ContinuousLinearMap.pi ![a • B - b • A,a • W - b • U + (a^2+b^2) • S])

lemma phaseFrame_continuous (F : Frame g) : Continuous (phaseFrame F) := by
  have ha := (smooth_readForm F.ha).continuous
  have hb := (smooth_readForm F.hb).continuous
  have hA := (contDiff_infty_iff_fderiv.mp (smooth_readForm F.ha)).2.continuous
  have hB := (contDiff_infty_iff_fderiv.mp (smooth_readForm F.hb)).2.continuous
  have cp {a : Form} (h : Smooth a) : Continuous (phaseForm a) :=
    (h.continuous.comp continuous_fst).clm_comp continuous_const
  have cA := cp F.ha
  have cB := cp F.hb
  have cs := cp (smooth_spin F)
  apply continuous_clm_apply.mpr
  intro w
  have ha' := cA.clm_apply (continuous_const (y := w))
  have hb' := cB.clm_apply (continuous_const (y := w))
  have hu := hA.clm_apply (continuous_const (y := w))
  have hv := hB.clm_apply (continuous_const (y := w))
  have hs := cs.clm_apply (continuous_const (y := w))
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i
    · exact (ha.mul ha').add (hb.mul hb')
    · exact (ha.mul hu).add (hb.mul hv)
  · apply continuous_pi
    intro i
    fin_cases i
    · exact (ha.mul hb').sub (hb.mul ha')
    · exact ((ha.mul hv).sub (hb.mul hu)).add (((ha.pow 2).add (hb.pow 2)).mul hs)

lemma frame_nonzero (h : IsRiemannianMetric g) (F : Frame g) (p : V)
    {v : V} (hv : v ≠ 0) : 0 < F.a p v ^ 2 + F.b p v ^ 2 := by
  have hp := (h.2.2 p).dotProduct_mulVec_pos hv
  rw [star_trivial] at hp
  change 0 < pairing g p v v at hp
  rw [F.gram_all] at hp
  simpa only [sq] using hp

lemma frame_kernel (h : IsRiemannianMetric g) (F : Frame g) (p : V)
    {v : V} (hv : v ≠ 0) (u : V)
    (ha : F.a p v * F.a p u + F.b p v * F.b p u = 0)
    (hb : F.a p v * F.b p u - F.b p v * F.a p u = 0) : u = 0 := by
  have hn := (frame_nonzero h F p hv).ne'
  have h₁ : F.a p u = 0 := by
    apply (mul_eq_zero.mp (show (F.a p v ^ 2 + F.b p v ^ 2) * F.a p u = 0 by
      linear_combination F.a p v * ha - F.b p v * hb)).resolve_left hn
  have h₂ : F.b p u = 0 := by
    apply (mul_eq_zero.mp (show (F.a p v ^ 2 + F.b p v ^ 2) * F.b p u = 0 by
      linear_combination F.b p v * ha + F.a p v * hb)).resolve_left hn
  by_contra hu
  have hh := frame_nonzero h F p hu
  simp [h₁,h₂] at hh

lemma phaseFrame_bijective (h : IsRiemannianMetric g) (F : Frame g) {x : Phase}
    (hx : x.2 ≠ 0) : Function.Bijective (phaseFrame F x) := by
  have ker (w : Phase) (hw : phaseFrame F x w = 0) : w = 0 := by
    have h₁ := congrArg (fun z : Phase => z.1 0) hw
    have h₂ := congrArg (fun z : Phase => z.2 0) hw
    have hp := frame_kernel h F x.1 hx w.1 h₁ h₂
    have da : fderiv ℝ (readForm F.a) x w = F.a x.1 w.2 := by
      simp [d_readForm F.ha,hp]
    have db : fderiv ℝ (readForm F.b) x w = F.b x.1 w.2 := by
      simp [d_readForm F.hb,hp]
    have ds : phaseForm (spin F) x w = 0 := by simp [phaseForm,hp]
    have h₃ : readForm F.a x * fderiv ℝ (readForm F.a) x w +
        readForm F.b x * fderiv ℝ (readForm F.b) x w = 0 :=
      congrArg (fun z : Phase => z.1 1) hw
    have h₄ : readForm F.a x * fderiv ℝ (readForm F.b) x w -
        readForm F.b x * fderiv ℝ (readForm F.a) x w +
        (readForm F.a x ^ 2 + readForm F.b x ^ 2) * phaseForm (spin F) x w = 0 :=
      congrArg (fun z : Phase => z.2 1) hw
    rw [da,db] at h₃
    rw [da,db,ds,mul_zero,add_zero] at h₄
    exact Prod.ext hp (frame_kernel h F x.1 hx w.2 h₃ h₄)
  have hi : Function.Injective (phaseFrame F x) := fun u v he =>
    sub_eq_zero.mp (ker (u-v) (by rw [map_sub,he,sub_self]))
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := (phaseFrame F x).toLinearMap)).mp hi⟩

def density (F : Frame g) (x : Phase) := |(phaseFrame F x).det|

lemma density_continuous (F : Frame g) : Continuous (density F) :=
  (ContinuousLinearMap.continuous_det.comp (phaseFrame_continuous F)).abs

lemma density_pos (h : IsRiemannianMetric g) (F : Frame g) {x : Phase}
    (hx : x.2 ≠ 0) : 0 < density F x := by
  apply abs_pos.mpr
  intro he
  have hn := LinearMap.bot_lt_ker_of_det_eq_zero (f := (phaseFrame F x).toLinearMap) he
  exact hn.ne' (LinearMap.ker_eq_bot.mpr (phaseFrame_bijective h F hx).1)

lemma phaseFrame_flow (F : Frame g) (C : Variation g) (t : ℝ) :
    phaseFrame F (C.z t) (C.w t) =
      (![C.longitudinal F t,C.slopeLong F t],![C.normal F t,C.slopeNormal F t]) := by
  apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

end
end Plane283476

/-! Preservation of the two scalar Wronskians implies the volume identity. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

lemma detV_separates (v : V) (h : ∀ w, detV v w = 0) : v = 0 := by
  by_contra hn
  obtain ⟨w,hw⟩ := cross_positive hn
  exact hw.ne' (h w)

lemma det_one_plane (f : V →ₗ[ℝ] V) (hf : ∀ u v, detV (f u) (f v) = detV u v) :
    f.det = 1 := by
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_two]
  rw [mul_comm (LinearMap.toMatrix' f 0 1)]
  change detV (f (e 0)) (f (e 1)) = 1
  rw [hf]
  simp [detV,e]

lemma det_one_blocks (B : Phase →ₗ[ℝ] Phase) (hs : Function.Surjective B)
    (h₁ : ∀ u v, detV (B u).1 (B v).1 = detV u.1 v.1)
    (h₂ : ∀ u v, detV (B u).2 (B v).2 = detV u.2 v.2) :
    B.det = 1 := by
  have hz (u : V) : (B (0,u)).1 = 0 := by
    apply detV_separates
    intro w
    obtain ⟨v,hv⟩ := hs (w,0)
    have hh := h₁ (0,u) v
    rw [hv] at hh
    simpa [detV] using hh
  have hz' (u : V) : (B (u,0)).2 = 0 := by
    apply detV_separates
    intro w
    obtain ⟨v,hv⟩ := hs (0,w)
    have hh := h₂ (u,0) v
    rw [hv] at hh
    simpa [detV] using hh
  let U := (LinearMap.fst ℝ V V).comp (B.comp (LinearMap.inl ℝ V V))
  let W := (LinearMap.snd ℝ V V).comp (B.comp (LinearMap.inr ℝ V V))
  have he : B = U.prodMap W := by
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change B (u,v) = ((B (u,0)).1,(B (0,v)).2)
    have ha : B (u,v) = B (u,0) + B (0,v) := by rw [← map_add]; simp
    rw [ha]
    exact Prod.ext (by simp [hz]) (by simp [hz'])
  rw [he,LinearMap.det_prodMap,det_one_plane U (fun u v => h₁ (u,0) (v,0)),
    det_one_plane W (fun u v => h₂ (0,u) (0,v)),one_mul]

lemma phase_det_eq (A B : TangentMap) (ha : Function.Bijective A)
    (hb : Function.Bijective B)
    (h₁ : ∀ u v, detV (B u).1 (B v).1 = detV (A u).1 (A v).1)
    (h₂ : ∀ u v, detV (B u).2 (B v).2 = detV (A u).2 (A v).2) :
    B.det = A.det := by
  let E := LinearEquiv.ofBijective A.toLinearMap ha
  let D := B.toLinearMap.comp E.symm.toLinearMap
  have he (u) : A (E.symm u) = u := E.apply_symm_apply u
  have hd : D.det = 1 := by
    apply det_one_blocks D (hb.2.comp E.symm.surjective)
    · intro u v
      simpa only [he] using! h₁ (E.symm u) (E.symm v)
    · intro u v
      simpa only [he] using! h₂ (E.symm u) (E.symm v)
  have hh : B.toLinearMap = D.comp A.toLinearMap := by
    apply LinearMap.ext
    intro u
    exact congrArg B (E.symm_apply_apply u).symm
  change B.toLinearMap.det = A.toLinearMap.det
  rw [hh,LinearMap.det_comp,hd,one_mul]

lemma linFlow_bijective (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (t : ℝ) : Function.Bijective (linFlow hc x t) := by
  have he := strict_step h hc x t 0 (flow_strict h hc x t)
    (flow_strict h hc (flow hc x t) (0-t))
  have hd : linFlow hc x 0 = _ := he.hasFDerivAt.fderiv
  rw [linFlow_zero] at hd
  have hi : Function.Injective (linFlow hc x t) :=
    Function.LeftInverse.injective (g := linFlow hc (flow hc x t) (0-t))
      (fun u => DFunLike.congr_fun hd.symm u)
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := (linFlow hc x t).toLinearMap)).mp hi⟩

lemma volume_identity (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {x : Phase} (hx : x.2 ≠ 0) (t : ℝ) :
    density (frame h) (flow hc x t) * |(linFlow hc x t).det| = density (frame h) x := by
  let F := frame h
  let C := fun w => vary h hc x w
  let B := (phaseFrame F (flow hc x t)).comp (linFlow hc x t)
  have hn : (flow hc x t).2 ≠ 0 := regular h (ray_complete hc hx) t
  have hb : Function.Bijective B :=
    (phaseFrame_bijective h F hn).comp (linFlow_bijective h hc x t)
  have he (w) : B w =
      (![(C w).longitudinal F t,(C w).slopeLong F t],
        ![(C w).normal F t,(C w).slopeNormal F t]) := phaseFrame_flow F (C w) t
  have h₀ (w) : phaseFrame F x w =
      (![(C w).longitudinal F 0,(C w).slopeLong F 0],
        ![(C w).normal F 0,(C w).slopeNormal F 0]) := by
    have hh := phaseFrame_flow F (C w) 0
    simpa only [C,vary,flow_zero,linFlow_zero,ContinuousLinearMap.id_apply] using hh
  have hdet : B.det = (phaseFrame F x).det := by
    apply phase_det_eq _ _ (phaseFrame_bijective h F hx) hb
    · intro u v
      have hs (w) := is_const_of_deriv_eq_zero
        (fun r => ((C w).d_long_slope h F r).differentiableAt)
        (fun r => ((C w).d_long_slope h F r).deriv) t 0
      rw [he,he,h₀,h₀]
      simp only [detV,Matrix.cons_val_zero,Matrix.cons_val_one,hs,
        (C u).longitudinal_eq h F t,(C v).longitudinal_eq h F t]
      ring
    · intro u v
      have hh := wronskian_constant (scalar_variation h hc x u) (scalar_variation h hc x v) t 0
      change W ((C u).normal F) ((C v).normal F) t = W ((C u).normal F) ((C v).normal F) 0 at hh
      have hd (w r) := ((C w).d_normal h F r).deriv
      rw [he,he,h₀,h₀]
      simp only [W,hd] at hh
      simp only [detV,Matrix.cons_val_zero,Matrix.cons_val_one]
      linarith
  change ((phaseFrame F (flow hc x t)).toLinearMap.comp (linFlow hc x t).toLinearMap).det =
    (phaseFrame F x).toLinearMap.det at hdet
  rw [LinearMap.det_comp] at hdet
  exact (abs_mul _ _).symm.trans (congrArg abs hdet)

end
end Plane283476

/-! An invariant measure on the punctured open unit disk bundle. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

open MeasureTheory

def disk (g : MetricData) := {x : Phase | pairing g x.1 x.2 x.2 ∈ Ioo (0 : ℝ) 1}

lemma disk_open (h : IsRiemannianMetric g) : IsOpen (disk g) :=
  isOpen_Ioo.preimage (pairing_continuous h)

lemma disk_regular {x : Phase} (hx : x ∈ disk g) : x.2 ≠ 0 := by
  intro he
  have hp : 0 < pairing g x.1 x.2 x.2 := hx.1
  simp [he,pairing] at hp

lemma disk_orbit (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (t : ℝ) : flow hc x t ∈ disk g ↔ x ∈ disk g := by
  simp only [disk,mem_ofPred_eq,flow_energy h]

abbrev phaseVolume : Measure Phase := (volume : Measure V).prod (volume : Measure V)

def diskMeasure (h : IsRiemannianMetric g) : Measure Phase :=
  (phaseVolume.withDensity fun x => ENNReal.ofReal (6 * density (frame h) x)).restrict (disk g)

lemma disk_sigma (h : IsRiemannianMetric g) : SigmaFinite (diskMeasure h) := by
  unfold diskMeasure
  infer_instance

lemma disk_ae (h : IsRiemannianMetric g) : ∀ᵐ x ∂diskMeasure h, x ∈ disk g :=
  ae_restrict_mem (disk_open h).measurableSet

lemma disk_apply (h : IsRiemannianMetric g) {s : Set Phase} (hs : MeasurableSet s) :
    diskMeasure h s = ∫⁻ x in s ∩ disk g, ENNReal.ofReal (6 * density (frame h) x) ∂phaseVolume := by
  rw [diskMeasure,Measure.restrict_apply hs,withDensity_apply _ (hs.inter (disk_open h).measurableSet)]

lemma disk_positive (h : IsRiemannianMetric g) {s : Set Phase}
    (hs : IsOpen s) (hn : (s ∩ disk g).Nonempty) : diskMeasure h s ≠ 0 := by
  have hm : Measurable (fun x => ENNReal.ofReal (6 * density (frame h) x)) :=
    (continuous_const.mul (density_continuous _)).measurable.ennreal_ofReal
  rw [diskMeasure,Measure.restrict_apply hs.measurableSet,ne_eq,withDensity_apply_eq_zero hm]
  have he : {x | ENNReal.ofReal (6 * density (frame h) x) ≠ 0} ∩ (s ∩ disk g) = s ∩ disk g := by
    refine inter_eq_self_of_subset_right fun x hx => ?_
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (density_pos h _ (disk_regular hx.2)))).ne'
  rw [he]
  exact (hs.inter (disk_open h)).measure_ne_zero _ hn

lemma flow_bijective (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (t : ℝ) : Function.Bijective (fun x => flow hc x t) := by
  have hi : Function.LeftInverse (fun x => flow hc x (-t)) (fun x => flow hc x t) :=
    fun x => by simp only [← flow_add h,add_neg_cancel,flow_zero]
  have hs : Function.RightInverse (fun x => flow hc x (-t)) (fun x => flow hc x t) :=
    fun x => by simp only [← flow_add h,neg_add_cancel,flow_zero]
  exact ⟨hi.injective,hs.surjective⟩

lemma time_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (t : ℝ) :
    Measurable (fun x => flow hc x t) :=
  ((flow_continuous h hc).comp (continuous_id.prodMk (continuous_const (y := t)))).measurable

theorem disk_invariant (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (t : ℝ) :
    MeasurePreserving (fun z => flow hc z t) (diskMeasure h) (diskMeasure h) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure V) := isAddHaarMeasure_volume_pi (Fin 2)
  let _ : Measure.IsAddHaarMeasure phaseVolume :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure V)
  let f := fun x => flow hc x t
  have hm : Measurable f := time_measurable h hc t
  obtain ⟨hi,hb⟩ := flow_bijective h hc t
  refine ⟨hm,?_⟩
  ext s hs
  let A := f ⁻¹' s ∩ disk g
  have ha : MeasurableSet A := (hm hs).inter (disk_open h).measurableSet
  have he : f '' A = s ∩ disk g := by
    ext y
    obtain ⟨x,rfl⟩ := hb y
    constructor
    · rintro ⟨u,hu,he⟩
      have eq : u = x := hi he
      subst u
      exact ⟨hu.1,(disk_orbit h hc x t).mpr hu.2⟩
    · intro hx
      exact ⟨x,⟨hx.1,(disk_orbit h hc x t).mp hx.2⟩,rfl⟩
  have hd (x) (_ : x ∈ A) : HasFDerivWithinAt f (linFlow hc x t) A x :=
    (flow_strict h hc x t).hasFDerivAt.hasFDerivWithinAt
  rw [Measure.map_apply hm hs,disk_apply h (hm hs),disk_apply h hs,← he,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul phaseVolume ha hd hi.injOn]
  apply setLIntegral_congr_fun ha
  intro x hx
  have hv := volume_identity h hc (disk_regular hx.2) t
  have eq : 6 * density (frame h) x =
      |(linFlow hc x t).det| * (6 * density (frame h) (f x)) := by
    rw [← hv]
    unfold f
    ring
  dsimp only
  rw [eq,ENNReal.ofReal_mul (abs_nonneg _)]

def unitState (g : MetricData) (x : Phase) :=
  (x.1, (radius g x.1 x.2)⁻¹ • x.2)

lemma unit_measurable (h : IsRiemannianMetric g) : Measurable (unitState g) :=
  measurable_fst.prodMk ((pairing_continuous h).sqrt.measurable.inv.smul measurable_snd)

lemma unit_energy (h : IsRiemannianMetric g) {x : Phase} (hx : x ∈ disk g) :
    pairing g (unitState g x).1 (unitState g x).2 (unitState g x).2 = 1 := by
  have hp : 0 < pairing g x.1 x.2 x.2 := hx.1
  have hn := (Real.sqrt_pos.mpr hp).ne'
  simp only [unitState,radius]
  rw [(frame h).gram_all]
  simp only [map_smul,smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hp.le,(frame h).gram_all]
  ring

lemma radius_smul (h : IsRiemannianMetric g) (p v : V) (a : ℝ) :
    radius g p (a • v) = |a| * radius g p v := by
  have he : pairing g p (a • v) (a • v) = a^2 * pairing g p v v := by
    simp only [(frame h).gram_all,map_smul,smul_eq_mul]
    ring
  rw [radius,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

end
end Plane283476

/-! A measurable time shift constant on each orbit preserves the invariant measure. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

open MeasureTheory
open scoped ENNReal

def window : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1

lemma measurable_window : Measurable window := measurable_const.indicator measurableSet_Icc

lemma window_mass (c : ℝ≥0∞) (a : ℝ) :
    (∫⁻ r : ℝ, c * window (r-a)) = c := by
  have he : (fun r => c * window r) = (Icc (0 : ℝ) 1).indicator (fun _ => c) := by
    funext r
    by_cases h : r ∈ Icc (0 : ℝ) 1 <;> simp [window,h]
  simp only [sub_eq_add_neg]
  rw [lintegral_add_right_eq_self (fun r => c * window r) (-a)]
  change (∫⁻ r : ℝ, (fun u => c * window u) r) = c
  rw [he,lintegral_indicator_const measurableSet_Icc]
  simp

lemma orbit_integral (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {μ : Measure Phase} [SigmaFinite μ] (hinv : ∀ r, MeasurePreserving (fun z => flow hc z r) μ μ)
    {f : Phase → ℝ≥0∞} (mf : Measurable f) {a : Phase → ℝ} (ma : Measurable a)
    (ha : ∀ z t, a (flow hc z t) = a z) :
    (∫⁻ z, f z ∂μ) =
      ∫⁻ z, ∫⁻ r : ℝ, f (flow hc z r) * window (r-a z) ∂volume ∂μ := by
  let G := fun z : Phase => fun r : ℝ => f z * window (r-a z)
  let H := fun r : ℝ => fun z : Phase => f (flow hc z r) * window (r-a z)
  have mg : Measurable (Function.uncurry G) :=
    (mf.comp measurable_fst).mul (measurable_window.comp
      (measurable_snd.sub (ma.comp measurable_fst)))
  have mh : Measurable (Function.uncurry H) :=
    (mf.comp ((flow_continuous h hc).measurable.comp measurable_swap)).mul
      (measurable_window.comp (measurable_fst.sub (ma.comp measurable_snd)))
  calc
    _ = ∫⁻ z, ∫⁻ r : ℝ, G z r ∂volume ∂μ := by
      simp only [G,window_mass]
    _ = ∫⁻ r : ℝ, ∫⁻ z, G z r ∂μ ∂volume := lintegral_lintegral_swap mg.aemeasurable
    _ = ∫⁻ r : ℝ, ∫⁻ z, H r z ∂μ ∂volume := by
      apply lintegral_congr
      intro r
      have mm : Measurable (fun z => G z r) :=
        mf.mul (measurable_window.comp (measurable_const.sub ma))
      have he := (hinv r).lintegral_comp mm
      simpa only [H,G,ha] using he.symm
    _ = _ := lintegral_lintegral_swap mh.aemeasurable

lemma variable_time_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {a : Phase → ℝ} (ma : Measurable a) : Measurable (fun z => flow hc z (a z)) :=
  (flow_continuous h hc).measurable.comp (measurable_id.prodMk ma)

theorem invariant_time_shift (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {μ : Measure Phase} [SigmaFinite μ] (hinv : ∀ r, MeasurePreserving (fun z => flow hc z r) μ μ)
    {a : Phase → ℝ} (ma : Measurable a) (ha : ∀ z t, a (flow hc z t) = a z) :
    MeasurePreserving (fun z => flow hc z (a z)) μ μ := by
  have hm := variable_time_measurable h hc ma
  refine ⟨hm,?_⟩
  ext s hs
  let f : Phase → ℝ≥0∞ := s.indicator 1
  have mf : Measurable f := measurable_const.indicator hs
  have hl : Measurable (fun z => f (flow hc z (a z))) := mf.comp hm
  change (μ.map (fun z => flow hc z (a z))) s = μ s
  have eq (ν : Measure Phase) : ν s = ∫⁻ z, f z ∂ν := (lintegral_indicator_one hs).symm
  rw [eq _,eq μ,lintegral_map mf hm]
  rw [orbit_integral h hc hinv hl (measurable_const (a := (0 : ℝ))) (fun _ _ => rfl),
    orbit_integral h hc hinv mf ma ha]
  apply lintegral_congr
  intro z
  have hh := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun r => f (flow hc z r) * window (r - a z)) (a z)
  simpa only [sub_zero,ha,← flow_add h,add_sub_cancel_right] using hh

def scaledTime (g : MetricData) (t : ℝ) (x : Phase) := (radius g x.1 x.2)⁻¹ * t

lemma scaled_invariant (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (t : ℝ) :
    MeasurePreserving (fun z => flow hc z (scaledTime g t z)) (diskMeasure h) (diskMeasure h) := by
  let _ := disk_sigma h
  apply invariant_time_shift h hc (disk_invariant h hc)
  · exact (pairing_continuous h).sqrt.measurable.inv.mul measurable_const
  · intro z s
    simp only [scaledTime,radius,flow_energy h]

lemma unit_flow (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) (t : ℝ) :
    unitState g (flow hc x (scaledTime g t x)) = flow hc (unitState g x) t := by
  let a := (radius g x.1 x.2)⁻¹
  have hg := ray_geodesic hc x
  have he : ray hc (unitState g x) = affine (ray hc x) a 0 :=
    ray_eq h hc (affine_geodesic hg a 0) _ (by
      simp only [affine,mul_zero,add_zero]
      exact (ray_initial hc x).1) (by
      rw [affine_deriv hg,mul_zero,add_zero,(ray_initial hc x).2.deriv]
      rfl)
  have hr (s) : radius g (flow hc x s).1 (flow hc x s).2 = radius g x.1 x.2 := by
    rw [radius,radius,flow_energy h]
  change unitState g (flow hc x (a*t)) =
    (ray hc (unitState g x) t, deriv (ray hc (unitState g x)) t)
  rw [he,affine_deriv hg,affine,add_zero]
  unfold unitState
  rw [hr]
  rfl

lemma scaled_map (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (t : ℝ) :
    (diskMeasure h).map (fun z => flow hc (unitState g z) t) =
      (diskMeasure h).map (unitState g) := by
  have hi := scaled_invariant h hc t
  have he : (fun z => flow hc (unitState g z) t) =
      unitState g ∘ (fun z => flow hc z (scaledTime g t z)) :=
    funext fun x => (unit_flow h hc x t).symm
  rw [he,← Measure.map_map (unit_measurable h) hi.measurable,hi.map_eq]

end
end Plane283476

/-! Finite endpoint slopes are measurable and converge to the forward Riccati solution. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

lemma terminal_slope {K j k a b : ℝ → ℝ} (H : Fundamental K j k)
    (ha : Jacobi K a) (hb : Jacobi K b) (h₀ : b 0 = 0)
    (h₁ : deriv b 0 = a 0) (hn : a 0 ≠ 0) {T : ℝ} (hT : 0 < T) :
    deriv (terminalField j k T) 0 = deriv a 0 / a 0 - a T / b T := by
  have hd : deriv (terminalField j k T) 0 = deriv j 0 - (j T / k T) * deriv k 0 :=
    ((H.first 0).1.sub ((H.second 0).1.const_mul _)).deriv
  have hk := (H.positive hT).ne'
  have he : b T = k T * a 0 := by
    rw [H.expand hb T,h₀,h₁]
    ring
  rw [hd,H.slope,H.expand ha T,he]
  field_simp
  ring

def quarter (v : V) : V := ![-v 1,v 0]

lemma quarter_pos {v : V} (hn : v ≠ 0) : 0 < detV v (quarter v) := by
  have hh : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! he
    apply hn
    ext i
    fin_cases i
    · exact he.1
    · exact he.2
  simp [detV,quarter]
  rcases hh with h | h <;> nlinarith [sq_pos_of_ne_zero h]

def horiz (x : Phase) : Phase := (quarter x.2,0)
def vert (x : Phase) : Phase := (0,quarter x.2)

def endpointSlope (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (T : ℝ) (x : Phase) :=
  let a := (vary h hc x (horiz x)).normal (frame h)
  let b := (vary h hc x (vert x)).normal (frame h)
  deriv a 0 / a 0 - a T / b T

lemma endpoint_limit (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0) :
    Tendsto (fun T => endpointSlope h hc T x) atTop (𝓝 (forward h hc hf x)) := by
  obtain ⟨j,k,H⟩ := fundamental_exists h hc hf hx
  obtain ⟨u,hu,h₀,_,ht⟩ := H.least_limit
  rw [forward_eq h hc hf hx hu,logSlope,h₀,div_one]
  apply (ht 0).2.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  apply terminal_slope H (scalar_variation h hc x (horiz x)) (scalar_variation h hc x (vert x))
    _ _ _ hT
  · rw [normal_initial]
    simp [vert,detV]
  · rw [slope_vertical h hc _ _ _ rfl,normal_initial]
    rfl
  · rw [normal_initial]
    exact (mul_pos ((frame h).orient _) (quarter_pos hx)).ne'

lemma normal_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {v : Phase → Phase} (hv : Measurable v) (t : ℝ) (i : Fin 2) :
    Measurable (fun x => (phaseFrame (frame h) (flow hc x t) (linFlow hc x t (v x))).2 i) := by
  have ml : Measurable (fun x => linFlow hc x t) :=
    measurable_fderiv ℝ (fun y => flow hc y t)
  have mw : Measurable (fun x => linFlow hc x t (v x)) :=
    ContinuousLinearMap.measurable_apply₂.comp (ml.prodMk hv)
  have ma := (phaseFrame_continuous (frame h)).measurable.comp (time_measurable h hc t)
  exact (measurable_pi_apply i).comp
    (ContinuousLinearMap.measurable_apply₂.comp (ma.prodMk mw)).snd

lemma endpoint_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (T : ℝ) : Measurable (endpointSlope h hc T) := by
  have cq : Continuous quarter := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0
  have mh : Measurable horiz := (cq.measurable.comp measurable_snd).prodMk measurable_const
  have mv : Measurable vert := measurable_const.prodMk (cq.measurable.comp measurable_snd)
  have mp : Measurable (fun x => deriv ((vary h hc x (horiz x)).normal (frame h)) 0) := by
    simp only [fun x => ((vary h hc x (horiz x)).d_normal h (frame h) 0).deriv]
    exact normal_measurable h hc mh 0 1
  exact (mp.div (normal_measurable h hc mh 0 0)).sub
    ((normal_measurable h hc mh T 0).div (normal_measurable h hc mv T 0))

theorem forward_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) : Measurable (forward h hc hf) := by
  let S := {x : Phase | x.2 ≠ 0}
  have hs : MeasurableSet S := (isClosed_eq continuous_snd continuous_const).isOpen_compl.measurableSet
  apply measurable_of_tendsto_metrizable' (f := fun T => S.indicator (endpointSlope h hc T))
    atTop (fun T => (endpoint_measurable h hc T).indicator hs)
  apply tendsto_pi_nhds.mpr
  intro x
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx]
    exact endpoint_limit h hc hf hx
  · simp only [indicator_of_notMem hx]
    have he : x.2 = 0 := not_ne_iff.mp hx
    simp only [forward,he,ne_eq,not_true_eq_false]
    exact tendsto_const_nhds

theorem backward_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) : Measurable (backward h hc hf) := by
  have hm : Measurable flipState := measurable_fst.prodMk measurable_snd.neg
  exact ((forward_measurable h hc hf).comp hm).neg

lemma logSlope_bounds (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x : Phase} (hx : x.2 ≠ 0)
    {u : ℝ → ℝ} (hu : Jacobi (jacobiCoeff h hc x) u) (hp : ∀ t, 0 < u t) :
    forward h hc hf x ≤ logSlope u 0 ∧ logSlope u 0 ≤ backward h hc hf x := by
  obtain ⟨j,hj⟩ := least_exists h hc hf hx
  have hn : (flipState x).2 ≠ 0 := neg_ne_zero.mpr hx
  obtain ⟨k,hk⟩ := least_exists h hc hf hn
  have hr : Jacobi (jacobiCoeff h hc (flipState x)) (fun t => u (-t)) := by
    rw [reverse_coeff h]
    exact mirror_jacobi hu
  have he := hk.2.2 _ hr (fun _ => hp _)
  simp only [logSlope,mirror_deriv hu,neg_zero,neg_div] at he
  rw [forward_eq h hc hf hx hj,backward,forward_eq h hc hf hn hk]
  exact ⟨hj.2.2 _ hu hp,by unfold logSlope; linarith⟩

end
end Plane283476

/-! The flow-invariant unit bundle measure and the remaining energy criterion. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

open MeasureTheory

def liouville (h : IsRiemannianMetric g) := (diskMeasure h).map (unitState g)

lemma liouville_unit (h : IsRiemannianMetric g) :
    ∀ᵐ x ∂liouville h, pairing g x.1 x.2 x.2 = 1 := by
  apply (ae_map_iff (unit_measurable h).aemeasurable
    (isClosed_eq (pairing_continuous h) continuous_const).measurableSet).mpr
  filter_upwards [disk_ae h] with x hx
  exact unit_energy h hx

lemma liouville_projection (h : IsRiemannianMetric g) :
    (liouville h).map Prod.fst = (diskMeasure h).map Prod.fst := by
  rw [liouville,Measure.map_map measurable_fst (unit_measurable h)]
  rfl

lemma liouville_open (h : IsRiemannianMetric g) :
    Measure.IsOpenPosMeasure ((liouville h).map Prod.fst) := by
  rw [liouville_projection]
  constructor
  intro U hu hn
  rw [Measure.map_apply measurable_fst hu.measurableSet]
  apply disk_positive h (hu.preimage continuous_fst)
  obtain ⟨p,hp⟩ := hn
  have he : e 0 ≠ 0 := by simp [e]
  have hv := (h.2.2 p).dotProduct_mulVec_pos he
  rw [star_trivial] at hv
  change 0 < pairing g p (e 0) (e 0) at hv
  let r := radius g p (e 0)
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  let v := (1/2/r) • e 0
  have hs : radius g p v = 1/2 := by
    unfold v
    rw [radius_smul h,abs_of_pos (by positivity)]
    exact div_mul_cancel₀ _ hr.ne'
  have hz : pairing g p v v = 1/4 := by
    have hh : radius g p v ^ 2 = pairing g p v v := Real.sq_sqrt (pairing_nonneg h p v)
    rw [hs] at hh
    linarith
  refine ⟨(p,v),hp,?_⟩
  change pairing g p v v ∈ Ioo (0 : ℝ) 1
  rw [hz]
  constructor <;> norm_num

theorem liouville_invariant (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (t : ℝ) : MeasurePreserving (fun x => flow hc x t) (liouville h) (liouville h) := by
  have hm := time_measurable h hc t
  refine ⟨hm,?_⟩
  rw [liouville,Measure.map_map hm (unit_measurable h)]
  exact scaled_map h hc t

lemma unit_fixed (h : IsRiemannianMetric g) {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1) :
    unitState g (x.1,(1/2 : ℝ) • x.2) = x := by
  have hr : radius g x.1 x.2 = 1 := by simp [radius,hx]
  simp only [unitState,radius_smul h,hr,smul_smul]
  norm_num

lemma liouville_support (h : IsRiemannianMetric g) {U : Set Phase} (hu : IsOpen U)
    {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1) (hx' : x ∈ U) : liouville h U ≠ 0 := by
  let y : Phase := (x.1,(1/2 : ℝ) • x.2)
  have hr : radius g x.1 x.2 = 1 := by simp [radius,hx]
  have hy : radius g y.1 y.2 = 1/2 := by simp [y,radius_smul h,hr]
  have he : pairing g y.1 y.2 y.2 = 1/4 := by
    have hh : radius g y.1 y.2 ^ 2 = pairing g y.1 y.2 y.2 := Real.sq_sqrt (pairing_nonneg h _ _)
    rw [hy] at hh
    linarith
  have hd : y ∈ disk g := by
    change pairing g y.1 y.2 y.2 ∈ Ioo (0 : ℝ) 1
    rw [he]
    constructor <;> norm_num
  have cy : ContinuousAt (unitState g) y := continuous_fst.continuousAt.prodMk
    (((pairing_continuous h).sqrt.continuousAt.inv₀
      (show radius g y.1 y.2 ≠ 0 by rw [hy]; norm_num)).smul continuous_snd.continuousAt)
  have hym : unitState g y ∈ U := (unit_fixed h hx).symm ▸ hx'
  have hn : y ∈ interior (unitState g ⁻¹' U) :=
    mem_interior_iff_mem_nhds.mpr (cy.preimage_mem_nhds (hu.mem_nhds hym))
  rw [liouville,Measure.map_apply (unit_measurable h) hu.measurableSet]
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr
    (disk_positive h isOpen_interior ⟨y,hn,hd⟩)) (measure_mono interior_subset))

theorem liouville_riccati (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) :
    Riccati h hc (liouville h) (forward h hc hf) ∧
    Riccati h hc (liouville h) (backward h hc hf) :=
  ⟨forward_unit h hc hf (liouville_unit h),backward_unit h hc hf (liouville_unit h)⟩

theorem euclidean_of_forward_ae_zero (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hz : ∀ᵐ x ∂liouville h, forward h hc hf x = 0) :
    IsEuclideanPlane g := by
  let _ := liouville_open h
  have he : (fun x => forward h hc hf x ^ 2) =ᵐ[liouville h] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz] with x hx
    simp [hx]
  exact flat_of_forward_energy h hc hf (liouville_unit h) (liouville_invariant h hc)
    ((integrable_zero _ _ _).congr he.symm) ((integral_congr_ae he).trans (integral_zero _ _))

theorem euclidean_of_forward_lintegral (h : IsRiemannianMetric g)
    (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)
    (hz : ∫⁻ x, ENNReal.ofReal (forward h hc hf x ^ 2) ∂liouville h = 0) :
    IsEuclideanPlane g := by
  have hm : AEMeasurable (forward h hc hf) (liouville h) :=
    (forward_measurable h hc hf).aemeasurable
  apply euclidean_of_forward_ae_zero h hc hf
  have he := (lintegral_eq_zero_iff' (hm.pow_const 2).ennreal_ofReal).mp hz
  filter_upwards [he] with x hx
  have hn := ENNReal.ofReal_eq_zero.mp hx
  exact sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))

end
end Plane283476

/-! Null parallel classes and almost sure unique intersection of independent trajectories. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

open MeasureTheory

lemma exceptional_fiber (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {γ : ℝ → V} (hg : IsCompleteGeodesic g γ) (p : V) :
    (volume : Measure V) (Prod.mk p ⁻¹' closure (avoiding hc (range γ))) = 0 := by
  have ha : Line g (range γ) := ⟨_,hg,rfl⟩
  obtain ⟨B,hb,hp,hpar⟩ := (parallel_unique h hf ha p).exists
  obtain ⟨σ,hs,h₀,rfl⟩ := hb.at_point h hp
  let v := deriv σ 0
  have hv : v ≠ 0 := hs.2
  have hq : Parallel (range (ray hc (p,v))) (range γ) := by
    rw [ray_eq h hc hs.1 _ h₀ rfl]
    exact hpar
  let S := LinearMap.ker (crossForm v).toLinearMap
  have hn : S ≠ ⊤ := by
    obtain ⟨w,hw⟩ := cross_positive hv
    intro he
    have hh : w ∈ S := by rw [he]; trivial
    exact hw.ne' hh
  let _ : Measure.IsAddHaarMeasure (volume : Measure V) := isAddHaarMeasure_volume_pi (Fin 2)
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume S hn)
  intro w hw
  by_cases hz : w = 0
  · rw [hz]
    exact S.zero_mem
  have hw' := closure_parallel h hc hg (z := (p,w)) hz hw
  exact (detV_collinear hv).mpr (parallel_velocity_unique h hc hf hg hz hv hw' hq)

lemma parallel_class_null (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {γ : ℝ → V} (hg : IsCompleteGeodesic g γ) :
    liouville h (closure (avoiding hc (range γ))) = 0 := by
  let A := closure (avoiding hc (range γ))
  have hz : phaseVolume A = 0 := Measure.measure_prod_null_of_ae_null
    isClosed_closure.measurableSet (Eventually.of_forall (exceptional_fiber h hc hf hg))
  have hsub : unitState g ⁻¹' A ∩ disk g ⊆ A := by
    intro x hx
    have hn := disk_regular hx.2
    have hp : 0 < radius g x.1 x.2 := Real.sqrt_pos.mpr hx.2.1
    have hu : (unitState g x).2 ≠ 0 := smul_ne_zero (inv_ne_zero hp.ne') hn
    have hh := closure_parallel h hc hg hu hx.1
    unfold unitState at hh
    rw [ray_rescale h hc _ _ (inv_ne_zero hp.ne')] at hh
    exact (parallel_iff_closure h hc hf hg hn).mp hh
  rw [liouville,Measure.map_apply (unit_measurable h) isClosed_closure.measurableSet,
    diskMeasure,Measure.restrict_apply ((unit_measurable h) isClosed_closure.measurableSet)]
  exact withDensity_absolutelyContinuous _ _ (measure_mono_null hsub hz)

lemma regular_ae (h : IsRiemannianMetric g) : ∀ᵐ x ∂liouville h, x.2 ≠ 0 := by
  filter_upwards [liouville_unit h] with x hx
  intro he
  simp [he,pairing] at hx

lemma nonparallel_ae (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {γ : ℝ → V} (hg : IsCompleteGeodesic g γ) :
    ∀ᵐ x ∂liouville h, ¬ Parallel (range (ray hc x)) (range γ) := by
  have hn : ∀ᵐ x ∂liouville h, x ∉ closure (avoiding hc (range γ)) :=
    ae_iff.mpr (by simpa using parallel_class_null h hc hf hg)
  filter_upwards [hn,regular_ae h] with x hx hv
  exact mt (parallel_iff_closure h hc hf hg hv).mp hx

def crossing (hc : IsGeodesicallyComplete g) (p : Phase × Phase) :=
  ∃ s t, ray hc p.1 s = ray hc p.2 t ∧ detV (flow hc p.1 s).2 (flow hc p.2 t).2 ≠ 0

lemma crossing_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) :
    MeasurableSet {p | crossing hc p} := by
  let A := fun q : (Phase × Phase) × ℝ × ℝ × ℝ => flow hc q.1.1 q.2.1
  let B := fun q : (Phase × Phase) × ℝ × ℝ × ℝ => flow hc q.1.2 q.2.2.1
  have ca : Continuous A := (flow_continuous h hc).comp
    (continuous_fst.fst.prodMk continuous_snd.fst)
  have cb : Continuous B := (flow_continuous h hc).comp
    (continuous_fst.snd.prodMk continuous_snd.snd.fst)
  let S := {q | (A q).1 = (B q).1 ∧ detV (A q).2 (B q).2 * q.2.2.2 = 1}
  have cd : Continuous (fun q => detV (A q).2 (B q).2) := by unfold detV; fun_prop
  have cs : IsClosed S := (isClosed_eq ca.fst cb.fst).inter
    (isClosed_eq (cd.mul continuous_snd.snd.snd) continuous_const)
  have he : {p | crossing hc p} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨s,t,hp,hn⟩
      exact ⟨(p,s,t,(detV (flow hc p.1 s).2 (flow hc p.2 t).2)⁻¹),
        ⟨hp,mul_inv_cancel₀ hn⟩,rfl⟩
    · rintro ⟨⟨p,s,t,r⟩,⟨hp,he⟩,rfl⟩
      exact ⟨s,t,hp,left_ne_zero_of_mul_eq_one he⟩
  have hs : IsSigmaCompact S := isSigmaCompact_univ.of_isClosed_subset cs (subset_univ _)
  obtain ⟨K,hK,hK'⟩ := hs.image continuous_fst
  rw [he,← hK']
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

lemma crossing_iff (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) {x y : Phase} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    crossing hc (x,y) ↔ ¬ Parallel (range (ray hc x)) (range (ray hc y)) := by
  have hg := ray_complete hc (z := x) hx
  have hk := ray_complete hc (z := y) hy
  constructor
  · rintro ⟨s,t,he,hn⟩ (heq | hd)
    · have hh := state_approximable h hc hf hk t
      change ray hc x s = ray hc y t at he
      unfold state at hh
      rw [← heq,← he] at hh
      exact hn ((detV_collinear (regular h hg s)).mpr (limit_tangent h hc hg hh))
    · exact disjoint_range_iff.mp hd s t he
  · intro hp
    have hd : ¬ Disjoint (range (ray hc x)) (range (ray hc y)) := fun d => hp (Or.inr d)
    obtain ⟨_,⟨s,rfl⟩,⟨t,he⟩⟩ := not_disjoint_iff.mp hd
    refine ⟨s,t,he.symm,?_⟩
    intro hz
    obtain ⟨a,ha⟩ := (detV_collinear (regular h hg s)).mp hz
    exact transverse_velocity h hk hg (fun e => hp (Or.inl e.symm)) he a ha

theorem pairs_intersect_once (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) :
    ∀ᵐ p ∂(liouville h).prod (liouville h),
      ∃! q, q ∈ range (ray hc p.1) ∧ q ∈ range (ray hc p.2) := by
  let _ := disk_sigma h
  let _ : SFinite (liouville h) := by unfold liouville; infer_instance
  have ha : ∀ᵐ p ∂(liouville h).prod (liouville h), crossing hc p := by
    apply (Measure.ae_prod_iff_ae_ae (crossing_measurable h hc)).mpr
    filter_upwards [regular_ae h] with x hx
    filter_upwards [regular_ae h,nonparallel_ae h hc hf (ray_complete hc hx)] with y hy hp
    exact (crossing_iff h hc hf hx hy).mpr fun he => hp he.symm
  have hr : ∀ᵐ p ∂(liouville h).prod (liouville h), p.1.2 ≠ 0 ∧ p.2.2 ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae ((isClosed_eq continuous_fst.snd continuous_const).isOpen_compl.inter
      (isClosed_eq continuous_snd.snd continuous_const).isOpen_compl).measurableSet).mpr
        ((regular_ae h).mono fun _ hx => (regular_ae h).mono fun _ hy => ⟨hx,hy⟩)
  filter_upwards [ha,hr] with p hp hv
  exact lines_meet_once h hc hf ⟨_,ray_complete hc hv.1,rfl⟩ ⟨_,ray_complete hc hv.2,rfl⟩
    ((crossing_iff h hc hf hv.1 hv.2).mp hp)

end
end Plane283476

/-! Determinants in position and velocity coordinates. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

lemma phase_block_det (L : TangentMap) (hz : ∀ v, (L (0,v)).1 = 0) :
    L.det = detV (L (e 0,0)).1 (L (e 1,0)).1 *
      detV (L (0,e 0)).2 (L (0,e 1)).2 := by
  let b := Pi.basisFun ℝ (Fin 2)
  let A := (LinearMap.fst ℝ V V).comp (L.toLinearMap.comp (LinearMap.inl ℝ V V))
  let B := (LinearMap.snd ℝ V V).comp (L.toLinearMap.comp (LinearMap.inl ℝ V V))
  let D := (LinearMap.snd ℝ V V).comp (L.toLinearMap.comp (LinearMap.inr ℝ V V))
  have hl (i) : b.prod b (Sum.inl i) = (b i,0) := by ext <;> simp
  have hr (i) : b.prod b (Sum.inr i) = (0,b i) := by ext <;> simp
  have he : LinearMap.toMatrix (b.prod b) (b.prod b) L.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b b B)
        (LinearMap.toMatrix b b D) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply,hl,hr,A,B,D,hz]
  have hdet (M : V →ₗ[ℝ] V) : M.det = detV (M (e 0)) (M (e 1)) := by
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_two,mul_comm (LinearMap.toMatrix' M 0 1)]
    rfl
  change L.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix (b.prod b),he,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,hdet A,hdet D]
  rfl

def regroup : TangentMap :=
  let p := ContinuousLinearMap.fst ℝ V V
  let q := ContinuousLinearMap.snd ℝ V V
  (ContinuousLinearMap.pi ![(dx 0).comp p,(dx 0).comp q]).prod
    (ContinuousLinearMap.pi ![(dx 1).comp p,(dx 1).comp q])

lemma regroup_apply (x : Phase) :
    regroup x = (![x.1 0,x.2 0],![x.1 1,x.2 1]) := by
  apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

lemma abs_det_regroup : |regroup.det| = 1 := by
  have he : regroup.toLinearMap.comp regroup.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change regroup (regroup x) = x
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  have hh := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hh
  have hs : |regroup.det| ^ 2 = 1 := by rw [sq_abs,sq]; exact hh
  nlinarith [abs_nonneg regroup.det]

def tangentPair (F : Frame g) (x : Phase) (v : V) : V :=
  ![F.a x.1 x.2 * F.a x.1 v + F.b x.1 x.2 * F.b x.1 v,
    F.a x.1 x.2 * F.b x.1 v - F.b x.1 x.2 * F.a x.1 v]

lemma regroup_first (F : Frame g) (x w : Phase) :
    (regroup (phaseFrame F x w)).1 = tangentPair F x w.1 := by
  ext i
  fin_cases i <;> rfl

lemma regroup_second (F : Frame g) (x : Phase) (v : V) :
    (regroup (phaseFrame F x (0,v))).2 = tangentPair F x v := by
  have hf {a : Form} (ha : Smooth a) :
      fderiv ℝ (readForm a) x (0,v) = a x.1 v := by simp [d_readForm ha]
  have hs : phaseForm (spin F) x (0,v) = 0 := by simp [phaseForm]
  ext i
  fin_cases i
  · change readForm F.a x * fderiv ℝ (readForm F.a) x (0,v) +
      readForm F.b x * fderiv ℝ (readForm F.b) x (0,v) = _
    rw [hf F.ha,hf F.hb]
    rfl
  · change readForm F.a x * fderiv ℝ (readForm F.b) x (0,v) -
      readForm F.b x * fderiv ℝ (readForm F.a) x (0,v) +
      (readForm F.a x ^ 2 + readForm F.b x ^ 2) * phaseForm (spin F) x (0,v) = _
    rw [hf F.ha,hf F.hb,hs,mul_zero,add_zero]
    rfl

lemma tangentPair_det (F : Frame g) (x : Phase) :
    detV (tangentPair F x (e 0)) (tangentPair F x (e 1)) =
      pairing g x.1 x.2 x.2 * wedge F.a F.b x.1 := by
  simp [detV,tangentPair,wedge,F.gram_all]
  ring

theorem density_formula (F : Frame g) (x : Phase) :
    density F x = pairing g x.1 x.2 x.2 ^ 2 * wedge F.a F.b x.1 ^ 2 := by
  let L := regroup.comp (phaseFrame F x)
  have hz (v) : (L (0,v)).1 = 0 := by
    change (regroup (phaseFrame F x (0,v))).1 = 0
    rw [regroup_first]
    ext i
    fin_cases i <;> simp [tangentPair]
  have hd := phase_block_det L hz
  have ht : L.det = (pairing g x.1 x.2 x.2 * wedge F.a F.b x.1) ^ 2 := by
    rw [hd]
    simp only [L,ContinuousLinearMap.comp_apply,regroup_first,regroup_second,tangentPair_det,sq]
  have ha : |L.det| = density F x := by
    change |(regroup.toLinearMap.comp (phaseFrame F x).toLinearMap).det| = _
    rw [LinearMap.det_comp,abs_mul]
    change |regroup.det| * density F x = _
    rw [abs_det_regroup,one_mul]
  rw [← ha,ht,abs_of_nonneg (sq_nonneg _),mul_pow]

lemma density_homogeneous (F : Frame g) (p v : V) (a : ℝ) :
    density F (p,a • v) = a ^ 4 * density F (p,v) := by
  simp only [density_formula,F.gram_all,map_smul,smul_eq_mul]
  ring

lemma density_unit (F : Frame g) {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1) :
    density F x = wedge F.a F.b x.1 ^ 2 := by
  simp only [density_formula,hx,one_pow,one_mul]

lemma density_at_rest (F : Frame g) (p : V) : density F (p,0) = 0 := by
  simp [density_formula,pairing]

lemma density_nonneg (F : Frame g) (x : Phase) : 0 ≤ density F x :=
  abs_nonneg _

end
end Plane283476

/-! Flow coordinates based on a transverse segment and their Jacobian. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

def evolveLinear (g : MetricData) (x : Phase) : Phase × ℝ →L[ℝ] Phase :=
  ContinuousLinearMap.fst ℝ Phase ℝ +
    (ContinuousLinearMap.snd ℝ Phase ℝ).smulRight (spray g x)

lemma evolve_zero_deriv (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (x : Phase) : HasFDerivAt (evolve hc) (evolveLinear g x) (x,0) := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro c hp
  have cs := (spray_C1 h).continuous.comp (flow_continuous h hc)
  have ht := cs.tendsto' (x,0) (spray g x) (by simp [evolve,flow_zero])
  obtain ⟨U,hU,W,hW,ha⟩ := mem_nhds_prod_iff.mp (ht.eventually (ball_mem_nhds _ hp))
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp hW
  have hb' (y : Phase) (hy : y ∈ U) (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      dist (spray g (flow hc y s)) (spray g x) < c := by
    have hmem : (y,s) ∈ U ×ˢ W := ⟨hy,hw hs⟩
    have hh := ha hmem
    change spray g (flow hc y s) ∈ ball (spray g x) c at hh
    exact mem_ball.mp hh
  filter_upwards [prod_mem_nhds hU (ball_mem_nhds (0 : ℝ) hr)] with p h'
  obtain ⟨y,t⟩ := p
  let f := fun s => flow hc y s - s • spray g x
  have df (s : ℝ) : HasDerivAt f (spray g (flow hc y s) - spray g x) s := by
    have he := (flow_deriv hc y s).sub ((hasDerivAt_id' s).smul_const (spray g x))
    rwa [one_smul] at he
  have hb (s) (hs : s ∈ ball (0 : ℝ) r) : ‖spray g (flow hc y s) - spray g x‖ ≤ c := by
    rw [← dist_eq_norm]
    exact (hb' y h'.1 s hs).le
  have hh := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (df s).hasDerivWithinAt) hb (mem_ball_self hr) h'.2
  have he : evolve hc (y,t) - evolve hc (x,0) - evolveLinear g x ((y,t)-(x,0)) = f t - f 0 := by
    simp [evolve,evolveLinear,f,flow_zero]
    abel
  change ‖evolve hc (y,t) - evolve hc (x,0) - evolveLinear g x ((y,t)-(x,0))‖ ≤ c * ‖(y,t)-(x,0)‖
  rw [he]
  exact hh.trans (mul_le_mul_of_nonneg_left (norm_snd_le ((y,t)-(x,0))) hp.le)

def foot (γ : ℝ → V) (p : Phase) : Phase := (γ (p.1 0),p.2)
def sweep (hc : IsGeodesicallyComplete g) (γ : ℝ → V) (p : Phase) :=
  flow hc (foot γ p) (p.1 1)

def timeCoord (i : Fin 2) : Phase →L[ℝ] ℝ :=
  (dx i).comp (ContinuousLinearMap.fst ℝ V V)

def footLinear (γ : ℝ → V) (p : Phase) : TangentMap :=
  ((timeCoord 0).smulRight (deriv γ (p.1 0))).prod (ContinuousLinearMap.snd ℝ V V)

def startLinear (g : MetricData) (γ : ℝ → V) (p : Phase) : TangentMap :=
  footLinear γ p + (timeCoord 1).smulRight (spray g (foot γ p))

def sweepLinear (hc : IsGeodesicallyComplete g) (γ : ℝ → V) (p : Phase) : TangentMap :=
  (linFlow hc (foot γ p) (p.1 1)).comp (startLinear g γ p)

variable {γ : ℝ → V}

lemma foot_deriv (hg : IsGeodesic g γ) (p : Phase) :
    HasFDerivAt (foot γ) (footLinear γ p) p := by
  have hv := (velocity hg (p.1 0)).hasFDerivAt.comp p (timeCoord 0).hasFDerivAt
  exact hv.prodMk (ContinuousLinearMap.snd ℝ V V).hasFDerivAt

lemma sweep_deriv (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hg : IsGeodesic g γ) (p : Phase) :
    HasFDerivAt (sweep hc γ) (sweepLinear hc γ p) p := by
  let t := p.1 1
  let R := fun q => (foot γ q,q.1 1 - t)
  have he : R p = (foot γ p,0) := Prod.ext rfl (sub_self t)
  have dc : HasFDerivAt R ((footLinear γ p).prod (timeCoord 1)) p :=
    (foot_deriv hg p).prodMk ((timeCoord 1).hasFDerivAt.sub_const t)
  have hd : HasFDerivAt (evolve hc) (evolveLinear g (foot γ p)) (R p) := by
    rw [he]
    exact evolve_zero_deriv h hc _
  have dd : HasFDerivAt (evolve hc ∘ R) (startLinear g γ p) p := hd.comp p dc
  have hz : evolve hc (R p) = foot γ p := by rw [he]; exact flow_zero _ _
  have hh := (flow_strict h hc (evolve hc (R p)) t).hasFDerivAt.comp p dd
  rw [hz] at hh
  have eq : (fun z => flow hc z t) ∘ (evolve hc ∘ R) = sweep hc γ := by
    funext q
    simp only [Function.comp_apply,R,evolve,sweep,← flow_add h,sub_add_cancel]
  rw [eq] at hh
  exact hh

def flux (γ : ℝ → V) (p : Phase) := detV (deriv γ (p.1 0)) p.2

lemma start_det (g : MetricData) (γ : ℝ → V) (p : Phase) :
    (startLinear g γ p).det = flux γ p := by
  have he (u v : V) : startLinear g γ p (u,v) =
      (u 0 • deriv γ (p.1 0) + u 1 • p.2, v + u 1 • (spray g (foot γ p)).2) := rfl
  rw [phase_block_det _ (by intro v; simp [he])]
  simp [he,e,detV,flux]

lemma sweep_density (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (γ : ℝ → V) {p : Phase} (hp : p.2 ≠ 0) :
    density (frame h) (sweep hc γ p) * |(sweepLinear hc γ p).det| =
      density (frame h) (foot γ p) * |flux γ p| := by
  have he : (sweepLinear hc γ p).det = (linFlow hc (foot γ p) (p.1 1)).det *
      (startLinear g γ p).det := LinearMap.det_comp _ _
  rw [he,start_det,abs_mul,← mul_assoc,sweep,volume_identity h hc (x := foot γ p) hp]

lemma sweep_continuous (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hg : IsGeodesic g γ) : Continuous (sweep hc γ) :=
  continuous_iff_continuousAt.mpr fun p => (sweep_deriv h hc hg p).continuousAt

lemma flux_continuous (hg : IsGeodesic g γ) : Continuous (flux γ) := by
  have cd := (velocity_diff hg).continuous
  unfold flux detV
  fun_prop

lemma foot_continuous (hg : IsGeodesic g γ) : Continuous (foot γ) :=
  continuous_iff_continuousAt.mpr fun p => (foot_deriv hg p).continuousAt

end
end Plane283476

/-! Santaló integration along a complete geodesic, in disk velocity coordinates. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
variable {g : MetricData}

open MeasureTheory
open scoped ENNReal
variable {γ : ℝ → V}

def sectionDomain (g : MetricData) (γ : ℝ → V) :=
  {p : Phase | flux γ p ≠ 0 ∧ foot γ p ∈ disk g}

lemma section_open (h : IsRiemannianMetric g) (hg : IsGeodesic g γ) :
    IsOpen (sectionDomain g γ) :=
  (isClosed_eq (flux_continuous hg) continuous_const).isOpen_compl.inter
    ((disk_open h).preimage (foot_continuous hg))

lemma foot_crossing (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) {p : Phase}
    (hp : p ∈ sectionDomain g γ) :
    ¬ Parallel (range γ) (range (ray hc (foot γ p))) := by
  intro he
  have ha := (parallel_iff_closure h hc hf hg (disk_regular hp.2)).mp he.symm
  have hh := limit_tangent h hc hg (s := p.1 0) (v := p.2) ha
  exact hp.1 ((detV_collinear (regular h hg _)).mpr hh)

lemma sweep_inj (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) :
    InjOn (sweep hc γ) (sectionDomain g γ) := by
  intro p hp q _ he
  have hr := ray_complete hc (disk_regular hp.2)
  have hu := lines_meet_once h hc hf ⟨_,hg,rfl⟩ ⟨_,hr,rfl⟩ (foot_crossing h hc hf hg hp)
  unfold sweep at he
  have eq : flow hc (foot γ p) (p.1 1 - q.1 1) = foot γ q := by
    rw [sub_eq_add_neg, flow_add h,he, ←flow_add h,add_neg_cancel,flow_zero]
  have ha : (foot γ p).1 = (foot γ q).1 :=
    hu.unique ⟨mem_range_self (p.1 0),⟨0,(ray_initial hc _).1⟩⟩
      ⟨mem_range_self (q.1 0),⟨_,congrArg Prod.fst eq⟩⟩
  have hs : p.1 0 = q.1 0 := (geodesic_embedding h hc hf hg).injective ha
  have ht : p.1 1 = q.1 1 := sub_eq_zero.mp ((geodesic_embedding h hc hf hr).injective
    (show ray hc (foot γ p) (p.1 1 - q.1 1) = ray hc (foot γ p) 0 from
      (congrArg Prod.fst eq).trans (ha.symm.trans (ray_initial hc _).1.symm)))
  rw [ht,sub_self,flow_zero] at eq
  have heq := congrArg Prod.snd eq
  exact Prod.ext (by ext i; fin_cases i; exact hs; exact ht) heq

lemma sweep_full (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) :
    ∀ᵐ x ∂diskMeasure h, x ∈ sweep hc γ '' sectionDomain g γ := by
  let A := closure (avoiding hc (range γ))
  have hz : phaseVolume A = 0 := Measure.measure_prod_null_of_ae_null
    isClosed_closure.measurableSet (Eventually.of_forall (exceptional_fiber h hc hf hg))
  have hn : diskMeasure h A = 0 :=
    Measure.restrict_le_self.absolutelyContinuous (withDensity_absolutelyContinuous _ _ hz)
  have ha : ∀ᵐ x ∂diskMeasure h, x ∉ A := ae_iff.mpr (by simpa using hn)
  filter_upwards [disk_ae h,ha] with x hx he
  have hw := disk_regular hx
  have hp := mt (parallel_iff_closure h hc hf hg hw).mp he
  have hd : ¬ Disjoint (range (ray hc x)) (range γ) := fun d => hp (Or.inr d)
  obtain ⟨_,⟨t,rfl⟩,⟨s,hs⟩⟩ := not_disjoint_iff.mp hd
  let p : Phase := (![s,-t],(flow hc x t).2)
  have eq : foot γ p = flow hc x t := Prod.ext hs rfl
  have hfl : flux γ p ≠ 0 := by
    intro hv
    obtain ⟨a,ha⟩ := (detV_collinear (regular h hg s)).mp hv
    exact transverse_velocity h (ray_complete hc hw) hg (fun e => hp (Or.inl e)) hs.symm a ha
  refine ⟨p,⟨hfl,by rw [eq]; exact (disk_orbit h hc _ _).mpr hx⟩,?_⟩
  change flow hc (foot γ p) (-t) = x
  rw [eq,←flow_add h,add_neg_cancel,flow_zero]

lemma flux_factor (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (γ : ℝ → V) (p : Phase) (ha : foot γ p ∈ disk g) :
    6 * density (frame h) (foot γ p) * |flux γ p| =
      |(sweepLinear hc γ p).det| * (6 * density (frame h) (sweep hc γ p)) := by
  have hv := disk_regular (x := foot γ p) ha
  have he := sweep_density h hc γ (p := p) hv
  rw [mul_assoc,← he]
  ring

theorem santalo_restrict (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ)
    {A : Set Phase} (hs : MeasurableSet A) (ha : A ⊆ sectionDomain g γ)
    {f : Phase → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x in sweep hc γ '' A, f x ∂diskMeasure h =
      ∫⁻ p in A, ENNReal.ofReal (6 * density (frame h) (foot γ p) * |flux γ p|) *
        f (sweep hc γ p) ∂phaseVolume := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure V) := isAddHaarMeasure_volume_pi (Fin 2)
  let _ : Measure.IsAddHaarMeasure phaseVolume :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure V)
  have hi := (sweep_inj h hc hf hg).mono ha
  have hm := hs.image_of_continuousOn_injOn (sweep_continuous h hc hg.1).continuousOn hi
  have hdisk : sweep hc γ '' A ⊆ disk g := by
    rintro _ ⟨p,hp,rfl⟩
    exact (disk_orbit h hc _ _).mpr (ha hp).2
  have mw : Measurable (fun x => ENNReal.ofReal (6 * density (frame h) x)) :=
    (continuous_const.mul (density_continuous _)).measurable.ennreal_ofReal
  have hd (p) (_ : p ∈ A) : HasFDerivWithinAt (sweep hc γ) (sweepLinear hc γ p) A p :=
    (sweep_deriv h hc hg.1 p).hasFDerivWithinAt
  rw [diskMeasure,Measure.restrict_restrict_of_subset hdisk,
    setLIntegral_withDensity_eq_setLIntegral_mul phaseVolume mw mf hm,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul phaseVolume hs hd hi]
  apply setLIntegral_congr_fun hs
  intro p hp
  have he := flux_factor h hc γ p (ha hp).2
  simp only [Pi.mul_apply,he,ENNReal.ofReal_mul (abs_nonneg _),mul_assoc]

theorem santalo (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ)
    {f : Phase → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x, f x ∂liouville h =
      ∫⁻ p in sectionDomain g γ, ENNReal.ofReal (6 * density (frame h) (foot γ p) * |flux γ p|) *
        f (unitState g (sweep hc γ p)) ∂phaseVolume := by
  have he := santalo_restrict h hc hf hg (section_open h hg.1).measurableSet
    (Subset.rfl) (mf.comp (unit_measurable h))
  rw [Measure.restrict_eq_self_of_ae_mem (sweep_full h hc hf hg)] at he
  rw [liouville,lintegral_map mf (unit_measurable h)]
  exact he


end
end Plane283476

/-! Polar integration in any positively oriented orthonormal frame. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def areaFactor (h : IsRiemannianMetric g) := wedge (frame h).a (frame h).b

def axes (h : IsRiemannianMetric g) (p : V) (a b : ℝ) : V →L[ℝ] V :=
  let F := frame h
  ContinuousLinearMap.pi ![a • F.a p + b • F.b p,a • F.b p - b • F.a p]

lemma plane_det (L : V →L[ℝ] V) : L.det = detV (L (e 0)) (L (e 1)) := by
  change L.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two,mul_comm (LinearMap.toMatrix' _ 0 1)]
  rfl

lemma axes_det (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1) :
    (axes h p a b).det = areaFactor h p := by
  rw [plane_det]
  simp only [axes,detV,ContinuousLinearMap.pi_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    add_apply,sub_apply,smul_apply,
    smul_eq_mul,areaFactor,wedge]
  linear_combination ((frame h).a p (e 0) * (frame h).b p (e 1) - (frame h).a p (e 1) * (frame h).b p (e 0)) * hu

def coords (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1) :
    V ≃L[ℝ] V := by
  have hk : (axes h p a b).toLinearMap.ker = ⊥ := by
    by_contra hn
    have hd : (axes h p a b).det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn
    rw [axes_det h p hu] at hd
    exact (frame h).orient p |>.ne' <| hd
  exact ContinuousLinearEquiv.ofBijective _ hk (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)))

def heading (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1) (θ : ℝ) :=
  (coords h p hu).symm ![cos θ,sin θ]

lemma axes_heading (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1)
    (θ : ℝ) : axes h p a b (heading h p hu θ) = ![cos θ,sin θ] :=
  (coords h p hu).apply_symm_apply _

lemma heading_energy (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1)
    (θ : ℝ) : pairing g p (heading h p hu θ) (heading h p hu θ) = 1 := by
  let v := heading h p hu θ
  have hh : (axes h p a b v 0)^2 + (axes h p a b v 1)^2 = 1 := by
    rw [show axes h p a b v = _ from axes_heading h p hu θ]
    exact cos_sq_add_sin_sq θ
  simp only [axes,ContinuousLinearMap.pi_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    add_apply,sub_apply,smul_apply,
    smul_eq_mul] at hh
  change pairing g p v v = 1
  rw [(frame h).gram_all]
  linear_combination hh - ((frame h).a p v ^ 2 + (frame h).b p v ^ 2) * hu

lemma heading_continuous (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1) :
    Continuous (heading h p hu) := by
  apply (coords h p hu).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_cos
  · exact continuous_sin

lemma heading_radius (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1)
    (θ : ℝ) : radius g p (heading h p hu θ) = 1 := by
  rw [radius,heading_energy,sqrt_one]

lemma heading_ne (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1)
    (θ : ℝ) : heading h p hu θ ≠ 0 := by
  intro he
  have hh := heading_energy h p hu θ
  simp [he,pairing] at hh

abbrev angles := Ioo (-π) π

lemma split_plane (f : V → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ v, f v) = ∫⁻ s : ℝ, ∫⁻ t : ℝ, f ![s,t] := by
  have hm := MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ)
  rw [← hm.lintegral_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding f,
    Measure.volume_eq_prod,lintegral_prod (fun z => f (MeasurableEquiv.finTwoArrow.symm z))
      (mf.comp hm.measurable).aemeasurable]
  rfl

theorem polar_frame (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1)
    (f : V → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ v, ENNReal.ofReal (areaFactor h p) * f v) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in angles,
        ENNReal.ofReal r * f (r • heading h p hu θ) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure V) := isAddHaarMeasure_volume_pi (Fin 2)
  let L := coords h p hu
  let G := fun v => f (L.symm v)
  have hd (x : V) (_ : x ∈ (univ : Set V)) :
      HasFDerivWithinAt L (axes h p a b) univ x := (axes h p a b).hasFDerivAt.hasFDerivWithinAt
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ hd
    L.injective.injOn G
  have hp : 0 < areaFactor h p := (frame h).orient p
  rw [image_univ,L.surjective.range_eq,axes_det h p hu,abs_of_pos hp] at he
  simp only [G,L.symm_apply_apply,setLIntegral_univ] at he
  let E := (@MeasurableEquiv.finTwoArrow ℝ _).symm
  have hm := MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ)
  rw [← he,← hm.lintegral_comp_emb E.measurableEmbedding G,
    ← lintegral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict]
  have eq (z : ℝ × ℝ) : G (E (polarCoord.symm z)) = f (z.1 • heading h p hu z.2) := by
    unfold G heading
    rw [← map_smul]
    apply congrArg f
    apply congrArg L.symm
    ext i
    fin_cases i <;> rfl
  change (∫⁻ z : ℝ × ℝ, ENNReal.ofReal z.1 * G (E (polarCoord.symm z))
    ∂(volume.restrict (Ioi 0)).prod (volume.restrict angles)) = _
  simp_rw [eq]
  apply lintegral_prod
  exact (measurable_fst.ennreal_ofReal.mul (mf.comp (measurable_fst.smul
    ((heading_continuous h p hu).measurable.comp measurable_snd)))).aemeasurable

end
end Plane283476

/-! The radial normalization and disintegration of the unit state measure. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

lemma radial_mass :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (6 * r^5) = 1 := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hi : IntegrableOn (fun r : ℝ => 6 * r^5) (Ioc 0 1) :=
    (by fun_prop : Continuous (fun r : ℝ => 6 * r^5)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun r : ℝ => 6 * r^5) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (by norm_num) (pow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,integral_pow]
  norm_num

def radialWeight (g : MetricData) (x : Phase) :=
  (disk g).indicator (fun y => ENNReal.ofReal (6 * pairing g y.1 y.2 y.2 ^ 2)) x

lemma radial_measurable (h : IsRiemannianMetric g) : Measurable (radialWeight g) :=
  (measurable_const.mul ((pairing_continuous h).measurable.pow_const 2)).ennreal_ofReal.indicator
    (disk_open h).measurableSet

lemma radial_weight (h : IsRiemannianMetric g) (p v : V)
    (hv : pairing g p v v = 1) {r : ℝ} (hr : 0 < r) (f : V → ℝ≥0∞) :
    ENNReal.ofReal r * (radialWeight g (p,r • v) * f (unitState g (p,r • v)).2) =
      (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (6 * s^5)) r * f v := by
  have he : radius g p (r • v) = r := by
    rw [radius_smul h,abs_of_pos hr,radius,hv,sqrt_one,mul_one]
  have ht : pairing g p (r • v) (r • v) = r^2 := by
    exact (Real.sq_sqrt (pairing_nonneg h p (r • v))).symm.trans (congrArg (· ^ 2) he)
  have hd : (p,r • v) ∈ disk g ↔ r ∈ Ioo (0 : ℝ) 1 := by
    change pairing g p (r • v) (r • v) ∈ Ioo (0 : ℝ) 1 ↔ _
    rw [ht]
    simp only [mem_Ioo]
    constructor <;> intro hh <;> constructor <;> nlinarith [hh.1,hh.2]
  by_cases hm : r ∈ Ioo (0 : ℝ) 1
  · rw [radialWeight,indicator_of_mem (hd.mpr hm),indicator_of_mem hm]
    simp only [unitState,he,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,ht]
    rw [← mul_assoc,← ENNReal.ofReal_mul hr.le]
    ring_nf
  · simp [radialWeight,indicator_of_notMem (mt hd.mp hm),hm]

theorem disk_angles (h : IsRiemannianMetric g) (p : V) {a b : ℝ} (hu : a^2 + b^2 = 1)
    (f : V → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ v, ENNReal.ofReal (areaFactor h p) *
      (radialWeight g (p,v) * f (unitState g (p,v)).2)) =
      ∫⁻ θ in angles, f (heading h p hu θ) := by
  have mm : Measurable (fun v : V => (p,v)) := measurable_const.prodMk measurable_id
  rw [polar_frame h p hu (fun v => radialWeight g (p,v) * f (unitState g (p,v)).2) (((radial_measurable h).comp mm).mul
    (mf.comp ((unit_measurable h).comp mm).snd))]
  let w := (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (6 * s^5))
  have mw : Measurable w := (by fun_prop : Measurable (fun s : ℝ =>
    ENNReal.ofReal (6 * s^5))).indicator measurableSet_Ioo
  have hw : ∫⁻ r in Ioi (0 : ℝ), w r = 1 := by
    unfold w
    rw [lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset
      Ioo_subset_Ioi_self,radial_mass]
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), w r * ∫⁻ θ in angles, f (heading h p hu θ) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [← lintegral_const_mul _ (show Measurable (fun θ => f (heading h p hu θ)) from
        mf.comp (heading_continuous h p hu).measurable)]
      exact lintegral_congr fun θ => radial_weight h p _ (heading_energy h p hu θ) hr f
    _ = _ := by rw [lintegral_mul_const _ mw,hw,one_mul]

lemma weight_density (h : IsRiemannianMetric g) (x : Phase) :
    (disk g).indicator (fun y => ENNReal.ofReal (6 * density (frame h) y)) x =
    ENNReal.ofReal (areaFactor h x.1) *
      (ENNReal.ofReal (areaFactor h x.1) * radialWeight g x) := by
  by_cases hx : x ∈ disk g
  · rw [indicator_of_mem hx,radialWeight,indicator_of_mem hx,density_formula,areaFactor,
      ← ENNReal.ofReal_mul ((frame h).orient _).le,← ENNReal.ofReal_mul ((frame h).orient _).le]
    ring_nf
  · simp [hx,radialWeight]

lemma heading_flux (h : IsRiemannianMetric g) (p u : V)
    (hu : (frame h).a p u ^ 2 + (frame h).b p u ^ 2 = 1) (θ : ℝ) :
    areaFactor h p * detV u (heading h p hu θ) = sin θ := by
  rw [areaFactor,← wedge_eval]
  exact congrFun (axes_heading h p hu θ) 1

lemma axes_unit (h : IsRiemannianMetric g) {p u : V} (hu : pairing g p u u = 1) :
    (frame h).a p u ^ 2 + (frame h).b p u ^ 2 = 1 := by
  simpa only [(frame h).gram_all,sq] using hu

lemma standardAxis : (1 : ℝ)^2 + 0^2 = 1 := by norm_num

theorem liouville_angles (h : IsRiemannianMetric g) {f : Phase → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f x ∂liouville h) = ∫⁻ p : V, ENNReal.ofReal (areaFactor h p) *
      ∫⁻ θ in angles, f (p,heading h p standardAxis θ) := by
  have mw : Measurable (fun x => ENNReal.ofReal (6 * density (frame h) x)) :=
    (continuous_const.mul (density_continuous _)).measurable.ennreal_ofReal
  have mm : Measurable (fun x => f (unitState g x)) := mf.comp (unit_measurable h)
  have md := (disk_open h).measurableSet
  rw [liouville,lintegral_map mf (unit_measurable h),diskMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul phaseVolume mw mm md,← lintegral_indicator md]
  rw [lintegral_prod]
  case hf => exact ((mw.mul mm).indicator md).aemeasurable
  apply lintegral_congr
  intro p
  rw [← disk_angles h p standardAxis (fun v => f (p,v)) (mf.comp (measurable_const.prodMk
    measurable_id)),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  change (disk g).indicator (fun y => ENNReal.ofReal (6 * density (frame h) y) *
    f (unitState g y)) (p,v) = _
  rw [indicator_mul_left,weight_density]
  simp only [mul_assoc]
  rfl

end
end Plane283476

/-! Unit travel time and the time integral along a flow orbit. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def travel (hc : IsGeodesicallyComplete g) (f : Phase → ℝ≥0∞) (x : Phase) :=
  ∫⁻ t : ℝ, f (flow hc x t)

lemma travel_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {f : Phase → ℝ≥0∞} (mf : Measurable f) : Measurable (travel hc f) :=
  Measurable.lintegral_prod_right (f := fun x t => f (flow hc x t))
    (mf.comp (flow_continuous h hc).measurable)

lemma travel_shift (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (f : Phase → ℝ≥0∞) (x : Phase) (s : ℝ) : travel hc f (flow hc x s) = travel hc f x := by
  simp only [travel,← flow_add h]
  exact lintegral_add_left_eq_self (fun r => f (flow hc x r)) s

lemma travel_scaled (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {f : Phase → ℝ≥0∞} (mf : Measurable f) {x : Phase} (hx : x ∈ disk g) :
    (∫⁻ t : ℝ, f (unitState g (flow hc x t))) =
      ENNReal.ofReal (radius g x.1 x.2)⁻¹ * travel hc f (unitState g x) := by
  let r := radius g x.1 x.2
  have hp : 0 < r := sqrt_pos.mpr hx.1
  let F := fun t => f (flow hc (unitState g x) t)
  have mm : Measurable F := mf.comp ((flow_continuous h hc).measurable.comp
    (measurable_const.prodMk measurable_id))
  have he (t : ℝ) : unitState g (flow hc x t) = flow hc (unitState g x) (r • t) := by
    rw [← unit_flow h]
    have hh : scaledTime g (r • t) x = t := inv_mul_cancel_left₀ hp.ne' t
    rw [hh]
  simp_rw [he]
  change (∫⁻ t : ℝ, F (r • t)) = ENNReal.ofReal r⁻¹ * ∫⁻ t, F t
  rw [← lintegral_map mm (show Measurable (fun t : ℝ => r • t) from (continuous_const (y := r) |>.mul (continuous_id (X := ℝ))).measurable),
    Measure.map_addHaar_smul volume hp.ne',lintegral_smul_measure]
  simp [abs_of_pos hp]

lemma split_phase {f : Phase → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f x ∂phaseVolume) = ∫⁻ s : ℝ, ∫⁻ v : V, ∫⁻ t : ℝ, f (![s,t],v) := by
  rw [lintegral_prod f mf.aemeasurable,split_plane _
    (Measurable.lintegral_prod_right (f := fun x v => f (x,v)) mf)]
  apply lintegral_congr
  intro s
  apply lintegral_lintegral_swap
  have mc : Continuous (fun p : ℝ × V => (![s,p.1],p.2)) := by
    apply Continuous.prodMk _ continuous_snd
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
  exact (mf.comp mc.measurable).aemeasurable

lemma travel_product (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    {w f : Phase → ℝ≥0∞} (mw : Measurable w)
    (hi : ∀ x t, f (flow hc x t) = f x) (x : Phase) :
    travel hc (fun y => w y * f y) x = travel hc w x * f x := by
  simp only [travel,hi]
  exact lintegral_mul_const _ (mw.comp ((flow_continuous h hc).measurable.comp
    (measurable_const.prodMk measurable_id)))

def sweepWeight (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (γ : ℝ → V) (f : Phase → ℝ≥0∞) (x : Phase) :=
  (sectionDomain g γ).indicator (fun p =>
    ENNReal.ofReal (6 * density (frame h) (foot γ p) * |flux γ p|) *
      f (unitState g (sweep hc γ p))) x

variable {γ : ℝ → V} {f : Phase → ℝ≥0∞}

lemma sweepWeight_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hg : IsGeodesic g γ) (mf : Measurable f) : Measurable (sweepWeight h hc γ f) := by
  have mw : Continuous (fun p => 6 * density (frame h) (foot γ p) * |flux γ p|) :=
    (continuous_const.mul ((density_continuous _).comp (foot_continuous hg))).mul
      (flux_continuous hg).abs
  exact (mw.measurable.ennreal_ofReal.mul (mf.comp ((unit_measurable h).comp
    (sweep_continuous h hc hg).measurable))).indicator (section_open h hg).measurableSet

lemma sweepWeight_time (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (mf : Measurable f) (s : ℝ) (v : V) (hx : (γ s,v) ∈ disk g) :
    (∫⁻ t : ℝ, sweepWeight h hc γ f (![s,t],v)) =
    ENNReal.ofReal (6 * density (frame h) (γ s,v) * |detV (deriv γ s) v|) *
      (ENNReal.ofReal (radius g (γ s) v)⁻¹ * travel hc f (unitState g (γ s,v))) := by
  rw [← travel_scaled h hc mf hx,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  by_cases hz : detV (deriv γ s) v = 0
  · have hn : (![s,t],v) ∉ sectionDomain g γ := fun he => he.1 hz
    simp [sweepWeight,hn,hz]
  · rw [sweepWeight,indicator_of_mem (show (![s,t],v) ∈ sectionDomain g γ from ⟨hz,hx⟩)]
    rfl

lemma sweepWeight_outside (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (s : ℝ) (v : V) (hx : (γ s,v) ∉ disk g) :
    (∫⁻ t : ℝ, sweepWeight h hc γ f (![s,t],v)) = 0 := by
  have he (t : ℝ) : (![s,t],v) ∉ sectionDomain g γ := fun ha => hx ha.2
  simp [sweepWeight,he]

theorem santalo_split (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (mf : Measurable f) :
    (∫⁻ x, f x ∂liouville h) =
      ∫⁻ s : ℝ, ∫⁻ v : V, ∫⁻ t : ℝ, sweepWeight h hc γ f (![s,t],v) := by
  rw [santalo h hc hf hg mf,← lintegral_indicator (section_open h hg.1).measurableSet]
  exact split_phase (sweepWeight_measurable h hc hg.1 mf)

end
end Plane283476

/-! Santaló with angular measure and unit speed time. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable {γ : ℝ → V} {f : Phase → ℝ≥0∞}

def crossingCost (h : IsRiemannianMetric g) (p u v : V) :=
  ENNReal.ofReal |areaFactor h p * detV u v|

lemma crossingCost_measurable (h : IsRiemannianMetric g) (p u : V) :
    Measurable (crossingCost h p u) := by
  unfold crossingCost detV
  fun_prop

lemma crossingCost_unit (h : IsRiemannianMetric g) (p u v : V) :
    crossingCost h p u (unitState g (p,v)).2 =
      ENNReal.ofReal (areaFactor h p) *
        (ENNReal.ofReal |detV u v| * ENNReal.ofReal (radius g p v)⁻¹) := by
  have he : detV u (unitState g (p,v)).2 = detV u v * (radius g p v)⁻¹ := by
    simp [unitState,detV]
    ring
  have hp : 0 < areaFactor h p := (frame h).orient _
  have hr : 0 ≤ radius g p v := sqrt_nonneg _
  rw [crossingCost,he,abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg (inv_nonneg.mpr hr),
    ENNReal.ofReal_mul hp.le,ENNReal.ofReal_mul (abs_nonneg _)]

lemma cost_time (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (mf : Measurable f) (s : ℝ) (v : V) :
    (∫⁻ t : ℝ, sweepWeight h hc γ f (![s,t],v)) =
      ENNReal.ofReal (areaFactor h (γ s)) * (radialWeight g (γ s,v) *
        (crossingCost h (γ s) (deriv γ s) (unitState g (γ s,v)).2 *
          travel hc f (unitState g (γ s,v)))) := by
  by_cases hx : (γ s,v) ∈ disk g
  · have hw := weight_density h (γ s,v)
    rw [indicator_of_mem hx] at hw
    rw [sweepWeight_time h hc mf s v hx,ENNReal.ofReal_mul
      (mul_nonneg (by norm_num) (density_nonneg _ _)),hw,crossingCost_unit]
    ring
  · rw [sweepWeight_outside h hc s v hx]
    simp [radialWeight,hx]

def crossingState (h : IsRiemannianMetric g) (hu : ∀ s, energy g γ s = 1) (s θ : ℝ) :
    Phase := (γ s,heading h (γ s) (axes_unit h (p := γ s) (u := deriv γ s) (hu s)) θ)

lemma crossingState_unit (h : IsRiemannianMetric g) (hu : ∀ s, energy g γ s = 1) (s θ : ℝ) :
    pairing g (γ s) (crossingState h hu s θ).2 (crossingState h hu s θ).2 = 1 :=
  heading_energy h _ _ _

lemma crossingState_det (h : IsRiemannianMetric g) (hu : ∀ s, energy g γ s = 1) (s θ : ℝ) :
    areaFactor h (γ s) * detV (deriv γ s) (crossingState h hu s θ).2 = sin θ :=
  heading_flux h _ _ _ _

theorem angular_santalo (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    (mf : Measurable f) :
    (∫⁻ x, f x ∂liouville h) = ∫⁻ s : ℝ, ∫⁻ θ in angles,
      ENNReal.ofReal |sin θ| * travel hc f (crossingState h hu s θ) := by
  rw [santalo_split h hc hf hg mf]
  apply lintegral_congr
  intro s
  let F := fun v => crossingCost h (γ s) (deriv γ s) v * travel hc f (γ s,v)
  have mm : Measurable F := (crossingCost_measurable h _ _).mul
    ((travel_measurable h hc mf).comp (measurable_const.prodMk measurable_id))
  have hd := disk_angles h (γ s) (axes_unit h (p := γ s) (u := deriv γ s) (hu s)) F mm
  refine Eq.trans (lintegral_congr fun v => cost_time h hc mf s v) (hd.trans ?_)
  apply lintegral_congr
  intro θ
  rw [← crossingState_det h hu s θ]
  rfl

lemma sine_mass :
    ∫⁻ θ in angles, ENNReal.ofReal |sin θ| = 4 := by
  have hi : Continuous (fun θ => |sin θ|) := continuous_sin.abs
  have hp := pi_pos.le
  have hn : -π ≤ 0 := neg_nonpos.mpr hp
  have ha : ∫ θ in (-π)..0, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (-π)..0, -sin θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le hn] at hθ
        exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1)
      _ = _ := by rw [intervalIntegral.integral_neg,integral_sin]; simp; norm_num
  have hb : ∫ θ in (0 : ℝ)..π, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (0 : ℝ)..π, sin θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le hp] at hθ
        exact abs_of_nonneg (sin_nonneg_of_mem_Icc hθ)
      _ = _ := by rw [integral_sin]; simp; norm_num
  have hh : ∫ θ in (-π)..π, |sin θ| = 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (-π) 0) (hi.intervalIntegrable 0 π),ha,hb]
    norm_num
  have hm : IntegrableOn (fun θ => |sin θ|) (Ioc (-π) π) :=
    hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [angles,restrict_Ioo_eq_restrict_Ioc,← ofReal_integral_eq_lintegral_ofReal hm
    (Eventually.of_forall fun _ => abs_nonneg _),← intervalIntegral.integral_of_le (hn.trans hp),hh]
  norm_num

end
end Plane283476

/-! Measurable crossing sets and unit time windows. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable {γ : ℝ → V}

lemma transverse_inj (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) :
    InjOn (sweep hc γ) {p | flux γ p ≠ 0} := by
  intro p hp q _ he
  have hv : (foot γ p).2 ≠ 0 := by
    intro hz
    change p.2 = 0 at hz
    exact hp (by simp [flux,hz,detV])
  have hr := ray_complete hc hv
  have hn : ¬ Parallel (range γ) (range (ray hc (foot γ p))) := by
    intro hh
    have ha := (parallel_iff_closure h hc hf hg hv).mp hh.symm
    exact hp ((detV_collinear (regular h hg _)).mpr
      (limit_tangent h hc hg (s := p.1 0) (v := p.2) ha))
  have hu := lines_meet_once h hc hf ⟨_,hg,rfl⟩ ⟨_,hr,rfl⟩ hn
  unfold sweep at he
  have eq : flow hc (foot γ p) (p.1 1 - q.1 1) = foot γ q := by
    rw [sub_eq_add_neg,flow_add h,he,← flow_add h,add_neg_cancel,flow_zero]
  have ha : (foot γ p).1 = (foot γ q).1 :=
    hu.unique ⟨mem_range_self (p.1 0),⟨0,(ray_initial hc _).1⟩⟩
      ⟨mem_range_self (q.1 0),⟨_,congrArg Prod.fst eq⟩⟩
  have hs : p.1 0 = q.1 0 := (geodesic_embedding h hc hf hg).injective ha
  have ht : p.1 1 = q.1 1 := sub_eq_zero.mp ((geodesic_embedding h hc hf hr).injective
    (show ray hc (foot γ p) (p.1 1 - q.1 1) = ray hc (foot γ p) 0 from
      (congrArg Prod.fst eq).trans (ha.symm.trans (ray_initial hc _).1.symm)))
  rw [ht,sub_self,flow_zero] at eq
  have hev := congrArg Prod.snd eq
  exact Prod.ext (by ext i; fin_cases i; exact hs; exact ht) hev

def tube (hc : IsGeodesicallyComplete g) (γ : ℝ → V) (A I : Set ℝ) :=
  sweep hc γ '' {p | flux γ p ≠ 0 ∧ p.1 0 ∈ A ∧ p.1 1 ∈ I}

abbrev hits (hc : IsGeodesicallyComplete g) (γ : ℝ → V) (A : Set ℝ) := tube hc γ A univ

lemma tube_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ)
    {A I : Set ℝ} (ha : MeasurableSet A) (hi : MeasurableSet I) :
    MeasurableSet (tube hc γ A I) := by
  have hm : MeasurableSet {p | flux γ p ≠ 0} :=
    (isClosed_eq (flux_continuous hg.1) continuous_const).isOpen_compl.measurableSet
  have hs : MeasurableSet {p : Phase | p.1 0 ∈ A} :=
    ((measurable_pi_apply 0).comp measurable_fst) ha
  have ht : MeasurableSet {p : Phase | p.1 1 ∈ I} :=
    ((measurable_pi_apply 1).comp measurable_fst) hi
  exact (hm.inter (hs.inter ht)).image_of_continuousOn_injOn
    (sweep_continuous h hc hg.1).continuousOn
    ((transverse_inj h hc hf hg).mono fun _ hx => hx.1)

lemma tube_iff (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ)
    {s : ℝ} {v : V} (hv : detV (deriv γ s) v ≠ 0) (t : ℝ) (A I : Set ℝ) :
    flow hc (γ s,v) t ∈ tube hc γ A I ↔ s ∈ A ∧ t ∈ I := by
  constructor
  · rintro ⟨q,hq,he⟩
    have heq : q = (![s,t],v) := transverse_inj h hc hf hg hq.1 hv he
    subst q
    exact hq.2
  · exact fun hh => ⟨(![s,t],v),⟨hv,hh⟩,rfl⟩

lemma hits_shift (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (γ : ℝ → V) (A : Set ℝ) (x : Phase) (t : ℝ) :
    flow hc x t ∈ hits hc γ A ↔ x ∈ hits hc γ A := by
  have step (y : Phase) (r : ℝ) (hy : y ∈ hits hc γ A) : flow hc y r ∈ hits hc γ A := by
    obtain ⟨p,hp,rfl⟩ := hy
    exact ⟨(![p.1 0,p.1 1+r],p.2),⟨hp.1,hp.2.1,trivial⟩,flow_add h hc _ _ _⟩
  refine ⟨fun hh => ?_,step x t⟩
  simpa only [← flow_add h,add_neg_cancel,flow_zero] using step _ (-t) hh

lemma hits_full (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) :
    ∀ᵐ x ∂liouville h, x ∈ hits hc γ univ := by
  filter_upwards [nonparallel_ae h hc hf hg,regular_ae h] with x hx hv
  obtain ⟨_,⟨t,rfl⟩,⟨s,hs⟩⟩ := not_disjoint_iff.mp
    (show ¬ Disjoint (range (ray hc x)) (range γ) from fun d => hx (Or.inr d))
  apply (hits_shift h hc γ univ x t).mp
  have hn : detV (deriv γ s) (flow hc x t).2 ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := (detV_collinear (regular h hg s)).mp he
    exact transverse_velocity h (ray_complete hc hv) hg (fun e => hx (Or.inl e)) hs.symm a ha
  refine ⟨(![s,0],(flow hc x t).2),⟨hn,trivial,trivial⟩,?_⟩
  change flow hc (γ s,(flow hc x t).2) 0 = _
  rw [flow_zero]
  exact Prod.ext hs rfl

def clockWeight (hc : IsGeodesicallyComplete g) (γ : ℝ → V) : Phase → ℝ≥0∞ :=
  (tube hc γ univ (Icc 0 1)).indicator 1

lemma clock_travel (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) {x : Phase}
    (hx : x ∈ hits hc γ univ) : travel hc (clockWeight hc γ) x = 1 := by
  obtain ⟨p,hp,rfl⟩ := hx
  rw [sweep,travel_shift h,travel,← window_mass 1 0]
  apply lintegral_congr
  intro t
  have he : flow hc (foot γ p) t ∈ tube hc γ univ (Icc 0 1) ↔ t ∈ Icc (0 : ℝ) 1 :=
    (tube_iff h hc hf hg (s := p.1 0) (v := p.2) hp.1 t _ _).trans (and_iff_right trivial)
  by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [clockWeight,window,he,ht]

end
end Plane283476

/-! Oriented geodesic measure represented by a section, with the segment formula. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable {γ σ : ℝ → V} {f : Phase → ℝ≥0∞}

def transverse (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (γ : ℝ → V) := (liouville h).withDensity (clockWeight hc γ)

lemma clock_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) : Measurable (clockWeight hc γ) :=
  measurable_const.indicator (tube_measurable h hc hf hg MeasurableSet.univ measurableSet_Icc)

lemma transverse_integral (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (mf : Measurable f) :
    (∫⁻ x, f x ∂transverse h hc γ) = ∫⁻ x, clockWeight hc γ x * f x ∂liouville h :=
  lintegral_withDensity_eq_lintegral_mul _ (clock_measurable h hc hf hg) mf

lemma state_hits (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    (s θ : ℝ) (ht : sin θ ≠ 0) (A : Set ℝ) :
    crossingState h hu s θ ∈ hits hc γ A ↔ s ∈ A := by
  have hn : detV (deriv γ s) (crossingState h hu s θ).2 ≠ 0 :=
    right_ne_zero_of_mul (by rwa [crossingState_det])
  have he := tube_iff h hc hf hg hn 0 A univ
  rw [flow_zero,and_iff_left (mem_univ (0 : ℝ))] at he
  exact he

theorem transverse_angles (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    (mf : Measurable f) (hi : ∀ x t, f (flow hc x t) = f x) :
    (∫⁻ x, f x ∂transverse h hc γ) = ∫⁻ s : ℝ, ∫⁻ θ in angles,
      ENNReal.ofReal |sin θ| * f (crossingState h hu s θ) := by
  rw [transverse_integral h hc hf hg mf,angular_santalo h hc hf hg hu
    (show Measurable (fun x => clockWeight hc γ x * f x) from
      (clock_measurable h hc hf hg).mul mf)]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro θ
  by_cases ht : sin θ = 0
  · simp [ht]
  have hm := (state_hits h hc hf hg hu s θ ht univ).mpr trivial
  rw [travel_product h hc (clock_measurable h hc hf hg) hi,clock_travel h hc hf hg hm,one_mul]

theorem transverse_disintegration (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    (mf : Measurable f) :
    (∫⁻ x, f x ∂liouville h) = ∫⁻ x, travel hc f x ∂transverse h hc γ := by
  rw [angular_santalo h hc hf hg hu mf,transverse_angles h hc hf hg hu
    (travel_measurable h hc mf) (travel_shift h hc f)]

theorem section_independent (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    (hs : IsCompleteGeodesic g σ) (mf : Measurable f)
    (hi : ∀ x t, f (flow hc x t) = f x) :
    (∫⁻ x, f x ∂transverse h hc γ) = ∫⁻ x, f x ∂transverse h hc σ := by
  have mw := clock_measurable h hc hf hs
  rw [transverse_integral h hc hf hs mf,transverse_disintegration h hc hf hg hu
    (show Measurable (fun x => clockWeight hc σ x * f x) from mw.mul mf)]
  have ha : transverse h hc γ ≪ liouville h := withDensity_absolutelyContinuous _ _
  apply lintegral_congr_ae
  filter_upwards [ha.ae_le (hits_full h hc hf hs)] with x hx
  rw [travel_product h hc mw hi,clock_travel h hc hf hs hx,one_mul]

theorem crofton (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ)
    (hs : IsCompleteGeodesic g σ) (hu : ∀ s, energy g σ s = 1)
    {A : Set ℝ} (ha : MeasurableSet A) :
    transverse h hc γ (hits hc σ A) = 4 * volume A := by
  let F : Phase → ℝ≥0∞ := (hits hc σ A).indicator 1
  have hm := tube_measurable h hc hf hs ha MeasurableSet.univ
  have mf : Measurable F := measurable_const.indicator hm
  have hi (x t) : F (flow hc x t) = F x := by
    by_cases hx : x ∈ hits hc σ A
    · rw [show F _ = _ from indicator_of_mem ((hits_shift h hc σ A x t).mpr hx) (1 : Phase → ℝ≥0∞)]
      simp [F,hx]
    · simp [F,hx,mt (hits_shift h hc σ A x t).mp hx]
  rw [← lintegral_indicator_one hm,← section_independent h hc hf hs hu hg mf hi,
    transverse_angles h hc hf hs hu mf hi,← lintegral_indicator_const ha]
  apply lintegral_congr
  intro s
  by_cases ha' : s ∈ A
  · rw [indicator_of_mem ha',← sine_mass]
    apply lintegral_congr
    intro θ
    by_cases ht : sin θ = 0
    · simp [ht]
    simp [F,(state_hits h hc hf hs hu s θ ht A).mpr ha']
  · rw [indicator_of_notMem ha']
    rw [← lintegral_zero (μ := volume.restrict angles)]
    apply lintegral_congr
    intro θ
    by_cases ht : sin θ = 0
    · simp [ht]
    simp [F,mt (state_hits h hc hf hs hu s θ ht A).mp ha']

theorem crofton_segment (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (hg : IsCompleteGeodesic g γ)
    (hs : IsCompleteGeodesic g σ) (hu : ∀ s, energy g σ s = 1) (a b : ℝ) :
    transverse h hc γ (hits hc σ (Icc a b)) = 4 * ENNReal.ofReal (b-a) := by
  rw [crofton h hc hf hg hs hu measurableSet_Icc,Real.volume_Icc]

end
end Plane283476

/-! The scalar radial Jacobi field equals the signed polar area density. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

lemma detV_map (L : V →L[ℝ] V) (v w : V) :
    detV (L v) (L w) = L.det * detV v w := by
  rw [plane_det]
  conv_lhs => rw [splitV v,splitV w]
  simp only [detV,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma polar_variation (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v w : V) (t : ℝ) :
    (linFlow hc (p,v) t (0,w)).1 = dExp hc p (t • v) (t • w) := by
  have ha := (flow_strict h hc (p,v) t).hasFDerivAt.comp v
    ((hasFDerivAt_const p v (𝕜 := ℝ)).prodMk (hasFDerivAt_id v))
  have hb := (exp_strict h hc p (t • v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul t)
  have he : (expAt hc p ∘ fun y : V => t • y) = fun y => (flow hc (p,y) t).1 :=
    funext fun y => exp_radial h hc p y t
  change HasFDerivAt (expAt hc p ∘ fun y : V => t • y) _ v at hb
  rw [he] at hb
  have hh := DFunLike.congr_fun (ha.fst.unique hb) w
  exact hh

def jacRad (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) (r : ℝ) :=
  r * ((dExp hc p (r • v)).det * areaFactor h (expAt hc p (r • v)) / areaFactor h p)

lemma normal_radial (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v w : V) (r : ℝ) :
    (vary h hc (p,v) (0,w)).normal (frame h) r =
      jacRad h hc p v r * (areaFactor h p * detV v w) := by
  rw [Variation.normal_eq]
  change areaFactor h (ray hc (p,v) r) *
    detV (deriv (ray hc (p,v)) r) (linFlow hc (p,v) r (0,w)).1 = _
  rw [polar_variation h,← dExp_radial h,detV_map,jacRad,exp_radial h]
  have hn : areaFactor h p ≠ 0 := ((frame h).orient p).ne'
  have he : detV v (r • w) = r * detV v w := by simp [detV]; ring
  rw [he]
  field_simp

lemma jacRad_zero (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p v : V) : jacRad h hc p v 0 = 0 := by simp [jacRad]

lemma jacRad_data (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p : V) {v : V} (hv : v ≠ 0) :
    Jacobi (jacobiCoeff h hc (p,v)) (jacRad h hc p v) ∧ deriv (jacRad h hc p v) 0 = 1 := by
  obtain ⟨w,hw⟩ := cross_positive hv
  let c := areaFactor h p * detV v w
  have hn : c ≠ 0 := (mul_pos ((frame h).orient p) hw).ne'
  let j := (vary h hc (p,v) (0,w)).normal (frame h)
  have hj : Jacobi (jacobiCoeff h hc (p,v)) j := scalar_variation h hc _ _
  have hd : deriv j 0 = c := slope_vertical h hc _ _ _ rfl
  have he : jacRad h hc p v = fun r => c⁻¹ * j r := by
    funext r
    unfold j
    rw [normal_radial]
    change _ = c⁻¹ * (_ * c)
    field_simp
  rw [he]
  exact ⟨hj.scale _,((hj 0).1.const_mul c⁻¹).deriv.trans (by rw [hd,inv_mul_cancel₀ hn])⟩

lemma jacRad_positive (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {v : V} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < jacRad h hc p v r := by
  obtain ⟨j,k,H⟩ := fundamental_exists h hc hf (x := (p,v)) hv
  obtain ⟨hj,hd⟩ := jacRad_data h hc p hv
  rw [H.expand hj r,jacRad_zero,hd]
  simpa using H.positive hr

lemma polar_det (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {v : V} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    r * (|(dExp hc p (r • v)).det| * areaFactor h (expAt hc p (r • v)) / areaFactor h p) =
      jacRad h hc p v r := by
  have hh := abs_of_pos (jacRad_positive h hc hf p hv hr)
  unfold jacRad at hh
  have hp (x) : 0 < areaFactor h x := (frame h).orient _
  rwa [abs_mul,abs_of_pos hr,abs_div,abs_mul,abs_of_pos (hp _),abs_of_pos (hp _)] at hh

lemma areaFactor_continuous (h : IsRiemannianMetric g) : Continuous (areaFactor h) := by
  have ha := (frame h).ha.continuous
  have hb := (frame h).hb.continuous
  exact ((ha.clm_apply continuous_const).mul (hb.clm_apply continuous_const)).sub
    ((ha.clm_apply continuous_const).mul (hb.clm_apply continuous_const))

lemma dExp_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) :
    Measurable (dExp hc p) := by
  have he : dExp hc p = fderiv ℝ (expAt hc p) :=
    funext fun v => (exp_strict h hc p v).hasFDerivAt.fderiv.symm
  rw [he]
  exact measurable_fderiv _ _

def spoke (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) (θ : ℝ) :=
  ray hc (p,heading h p standardAxis θ)

def jac (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) (θ : ℝ) :=
  jacRad h hc p (heading h p standardAxis θ)

lemma spoke_jacobi (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (p : V) (θ : ℝ) :
    Jacobi (fun r => curvature h (spoke h hc p θ r)) (jac h hc p θ) ∧
      jac h hc p θ 0 = 0 ∧ deriv (jac h hc p θ) 0 = 1 := by
  obtain ⟨hj,hd⟩ := jacRad_data h hc p (heading_ne h p standardAxis θ)
  unfold jacobiCoeff at hj
  simp only [heading_energy,one_mul] at hj
  exact ⟨hj,jacRad_zero _ _ _ _,hd⟩

lemma spoke_distance (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    geoDist h hc hf p (spoke h hc p θ r) = r := by
  unfold geoDist spoke
  rw [← exp_radial h,← expHomeo_apply h hc hf,Homeomorph.symm_apply_apply,
    radius_smul h,heading_radius,abs_of_nonneg hr,mul_one]

end
end Plane283476

/-! Polar area coordinates on the plane and their pushforward measure. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def areaMeasure (h : IsRiemannianMetric g) : Measure V :=
  volume.withDensity (fun p => ENNReal.ofReal (areaFactor h p))

def radialVolume : Measure (ℝ × ℝ) :=
  (volume.restrict angles).prod (volume.restrict (Ioi 0))

def polarMap (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) (z : ℝ × ℝ) :=
  spoke h hc p z.1 z.2

def polarWeight (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V)
    (z : ℝ × ℝ) := ENNReal.ofReal (jac h hc p z.1 z.2)

lemma polarMap_continuous (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) :
    Continuous (polarMap h hc p) :=
  ((flow_continuous h hc).comp ((continuous_const.prodMk
    ((heading_continuous h p standardAxis).comp continuous_fst)).prodMk continuous_snd)).fst

lemma polarWeight_measurable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (p : V) :
    Measurable (polarWeight h hc p) := by
  have mm : Measurable (fun z : ℝ × ℝ => z.2 • heading h p standardAxis z.1) :=
    measurable_snd.smul ((heading_continuous h p standardAxis).measurable.comp measurable_fst)
  have me : Continuous (expAt hc p) := continuous_iff_continuousAt.mpr
    fun v => (exp_strict h hc p v).continuousAt
  have md := ContinuousLinearMap.continuous_det.measurable.comp ((dExp_measurable h hc p).comp mm)
  exact (measurable_snd.mul ((md.mul ((areaFactor_continuous h).measurable.comp
    (me.measurable.comp mm))).div_const _)).ennreal_ofReal

lemma lintegral_exp (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {f : V → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f x ∂areaMeasure h) =
      ∫⁻ v, ENNReal.ofReal (areaFactor h p) *
        (ENNReal.ofReal (|(dExp hc p v).det| * areaFactor h (expAt hc p v) / areaFactor h p) *
          f (expAt hc p v)) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure V) := isAddHaarMeasure_volume_pi (Fin 2)
  have hd (v) (_ : v ∈ (univ : Set V)) := (exp_strict h hc p v).hasFDerivAt.hasFDerivWithinAt
    (s := univ)
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ hd
    (exp_bijective h hc hf p).1.injOn (fun x => ENNReal.ofReal (areaFactor h x) * f x)
  rw [image_univ,(exp_bijective h hc hf p).2.range_eq,setLIntegral_univ,setLIntegral_univ] at he
  rw [areaMeasure,lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun x => ENNReal.ofReal (areaFactor h x)) from
      (areaFactor_continuous h).measurable.ennreal_ofReal) mf]
  refine he.trans (lintegral_congr fun v => ?_)
  have hp : 0 < areaFactor h p := (frame h).orient _
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul hp.le,
    mul_div_cancel₀ _ hp.ne']

theorem polar_lintegral (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {f : V → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f x ∂areaMeasure h) =
      ∫⁻ z, polarWeight h hc p z * f (polarMap h hc p z) ∂radialVolume := by
  have me : Measurable (expAt hc p) :=
    (expHomeo h hc hf p).continuous.measurable
  have md := ContinuousLinearMap.continuous_det.measurable.comp (dExp_measurable h hc p)
  let F := fun v => ENNReal.ofReal (|(dExp hc p v).det| * areaFactor h (expAt hc p v) /
    areaFactor h p) * f (expAt hc p v)
  have mm : Measurable F := ((md.abs.mul ((areaFactor_continuous h).measurable.comp me)).div_const
    _).ennreal_ofReal.mul (mf.comp me)
  have mh : Measurable (fun z => polarWeight h hc p z * f (polarMap h hc p z)) :=
    (polarWeight_measurable h hc p).mul (mf.comp (polarMap_continuous h hc p).measurable)
  rw [lintegral_exp h hc hf p mf,polar_frame h p standardAxis F mm,
    radialVolume,lintegral_prod_symm _ mh.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  apply lintegral_congr
  intro θ
  have hp : 0 < r := hr
  unfold F
  rw [← mul_assoc,← ENNReal.ofReal_mul hp.le,
    polar_det h hc hf p (heading_ne h p standardAxis θ) hp,exp_radial h]
  rfl

theorem polar_measure (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) :
    (radialVolume.withDensity (polarWeight h hc p)).map (polarMap h hc p) = areaMeasure h := by
  ext s hs
  have mf : Measurable (s.indicator (1 : V → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,lintegral_map mf (polarMap_continuous h hc p).measurable,
    lintegral_withDensity_eq_lintegral_mul _ (polarWeight_measurable h hc p)
      (show Measurable (fun z => s.indicator (1 : V → ℝ≥0∞) (polarMap h hc p z)) from
        mf.comp (polarMap_continuous h hc p).measurable)]
  exact (polar_lintegral h hc hf p mf).symm.trans (lintegral_indicator_one hs)

lemma radial_positive : ∀ᵐ z ∂radialVolume, 0 < z.2 := by
  rw [radialVolume,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with z hz
  exact hz.2

lemma weight_real (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) :
    ∀ᵐ z ∂radialVolume, (polarWeight h hc p z).toReal = jac h hc p z.1 z.2 := by
  filter_upwards [radial_positive] with z hz
  exact ENNReal.toReal_ofReal
    (jacRad_positive h hc hf p (heading_ne h p standardAxis z.1) hz).le

end
end Plane283476

/-! Signed polar integration on closed geodesic balls. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def geoBall (p : V) (R : ℝ) := {x | geoDist h hc hf p x ≤ R}

lemma distance_continuous (p : V) : Continuous (geoDist h hc hf p) :=
  ((pairing_continuous h).comp (continuous_const.prodMk
    (expHomeo h hc hf p).symm.continuous)).sqrt

lemma ball_compact (p : V) (R : ℝ) : IsCompact (geoBall h hc hf p R) := by
  have he : geoBall h hc hf p R = expHomeo h hc hf p '' {v | radius g p v ≤ R} := by
    ext x
    rw [Homeomorph.image_eq_preimage_symm]
    rfl
  rw [he]
  exact (compact_radius h p R).image (expHomeo h hc hf p).continuous

lemma ball_measurable (p : V) (R : ℝ) : MeasurableSet (geoBall h hc hf p R) :=
  (ball_compact h hc hf p R).isClosed.measurableSet

lemma ball_integrable (p : V) (R : ℝ) {f : V → ℝ} (cf : Continuous f) :
    IntegrableOn f (geoBall h hc hf p R) (areaMeasure h) := by
  rw [IntegrableOn,areaMeasure,restrict_withDensity (ball_measurable h hc hf p R),
    integrable_withDensity_iff_integrable_smul' (areaFactor_continuous h).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [fun x => ENNReal.toReal_ofReal (show 0 ≤ areaFactor h x from
    ((frame h).orient _).le),smul_eq_mul]
  exact ((areaFactor_continuous h).mul cf).continuousOn.integrableOn_compact
    (ball_compact h hc hf p R)

def polarIntegrand (p : V) (f : V → ℝ) (z : ℝ × ℝ) :=
  jac h hc p z.1 z.2 * f (polarMap h hc p z)

include hf in
lemma polar_signed (p : V) {f : V → ℝ} (mf : Measurable f) (hi : Integrable f (areaMeasure h)) :
    Integrable (polarIntegrand h hc p f) radialVolume ∧
    (∫ x, f x ∂areaMeasure h) = ∫ z, polarIntegrand h hc p f z ∂radialVolume := by
  have mm := (polarMap_continuous h hc p).measurable
  have mw := polarWeight_measurable h hc p
  have ht : ∀ᵐ z ∂radialVolume, polarWeight h hc p z < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => (polarWeight h hc p z).toReal • (f ∘ polarMap h hc p) z)
      =ᵐ[radialVolume] polarIntegrand h hc p f := by
    filter_upwards [weight_real h hc hf p] with z hz
    simp only [polarIntegrand,hz,smul_eq_mul,Function.comp_apply]
  rw [← polar_measure h hc hf p,integrable_map_measure mf.aestronglyMeasurable mm.aemeasurable,
    integrable_withDensity_iff_integrable_smul' mw ht] at hi
  refine ⟨hi.congr he,?_⟩
  rw [← polar_measure h hc hf p,integral_map mm.aemeasurable mf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul mw ht]
  exact integral_congr_ae he

abbrev ballVolume (R : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict angles).prod (volume.restrict (Ioc 0 R))

theorem polar_ball (p : V) (R : ℝ) {f : V → ℝ} (cf : Continuous f) :
    Integrable (polarIntegrand h hc p f) (ballVolume R) ∧
    (∫ x in geoBall h hc hf p R, f x ∂areaMeasure h) =
      ∫ z, polarIntegrand h hc p f z ∂ballVolume R := by
  let B := geoBall h hc hf p R
  let S : Set (ℝ × ℝ) := univ ×ˢ Ioc 0 R
  have ms : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioc
  have mb := ball_measurable h hc hf p R
  have hv : radialVolume.restrict S = ballVolume R := by
    unfold S
    rw [radialVolume,← Measure.prod_restrict,Measure.restrict_univ,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  have he : polarIntegrand h hc p (B.indicator f) =ᵐ[radialVolume]
      S.indicator (polarIntegrand h hc p f) := by
    filter_upwards [radial_positive] with z hz
    have hh : polarMap h hc p z ∈ B ↔ z ∈ S := by
      change geoDist h hc hf p (spoke h hc p z.1 z.2) ≤ R ↔ z ∈ univ ×ˢ Ioc 0 R
      rw [spoke_distance h hc hf p z.1 hz.le]
      simp [hz]
    by_cases ha : z ∈ S
    · rw [indicator_of_mem ha,polarIntegrand,indicator_of_mem (hh.mpr ha)]
      rfl
    · simp [polarIntegrand,indicator_of_notMem ha,indicator_of_notMem (mt hh.mp ha)]
  obtain ⟨hi,ha⟩ := polar_signed h hc hf p (cf.measurable.indicator mb)
    ((ball_integrable h hc hf p R cf).integrable_indicator mb)
  have hh := hi.congr he
  rw [integrable_indicator_iff ms,IntegrableOn,hv] at hh
  rw [integral_indicator mb,integral_congr_ae he,integral_indicator ms,hv] at ha
  exact ⟨hh,ha⟩

def ballArea (p : V) (R : ℝ) := ∫ _ in geoBall h hc hf p R, (1 : ℝ) ∂areaMeasure h

def perimeter (p : V) (R : ℝ) := ∫ θ in angles, jac h hc p θ R

theorem area_perimeter (p : V) {R : ℝ} (hr : 0 ≤ R) :
    ballArea h hc hf p R = ∫ r in (0 : ℝ)..R, perimeter h hc p r := by
  obtain ⟨hi,he⟩ := polar_ball h hc hf p R (continuous_const (y := (1 : ℝ)))
  rw [integral_prod_symm _ hi] at he
  rw [intervalIntegral.integral_of_le hr]
  simpa only [polarIntegrand,mul_one,ballArea,perimeter] using he

theorem area_spokes (p : V) (R : ℝ) :
    ballArea h hc hf p R = ∫ θ in angles, ∫ r in Ioc (0 : ℝ) R, jac h hc p θ r := by
  obtain ⟨hi,he⟩ := polar_ball h hc hf p R (continuous_const (y := (1 : ℝ)))
  rw [integral_prod _ hi] at he
  simpa only [polarIntegrand,mul_one,ballArea] using he

lemma area_real (p : V) (R : ℝ) :
    ballArea h hc hf p R = (areaMeasure h).real (geoBall h hc hf p R) := by
  simp [ballArea]

lemma area_finite (p : V) (R : ℝ) : areaMeasure h (geoBall h hc hf p R) < ∞ :=
  ((integrableOn_const_iff (by simp)).mp
    (ball_integrable h hc hf p R (continuous_const (y := (1 : ℝ))))).resolve_left (by simp)

end
end Plane283476

/-! Curvature integrals by radial integration of the Jacobi equation. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

lemma jac_continuous (p : V) (θ : ℝ) : Continuous (jac h hc p θ) :=
  continuous_iff_continuousAt.mpr fun r => ((spoke_jacobi h hc p θ).1 r).1.continuousAt

lemma spoke_continuous (p : V) (θ : ℝ) : Continuous (spoke h hc p θ) :=
  (ray_geodesic hc _).1.continuous

lemma angular_total (c : ℝ) : ∫ _ in angles, c = 2 * π * c := by
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by linarith [pi_pos] : -π ≤ π)]
  ring

lemma integrated_jacobi (p : V) (θ : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    (∫ r in Ioc (0 : ℝ) R, jac h hc p θ r * curvature h (spoke h hc p θ r)) =
      1 - deriv (jac h hc p θ) R := by
  obtain ⟨hj,_,hd⟩ := spoke_jacobi h hc p θ
  have hd' (r) : HasDerivAt (fun t => -deriv (jac h hc p θ) t)
      (jac h hc p θ r * curvature h (spoke h hc p θ r)) r := by
    convert! (hj r).2.neg using 1
    ring
  have ci := (jac_continuous h hc p θ).mul
    ((smooth_curvature h).continuous.comp (spoke_continuous h hc p θ))
  rw [← intervalIntegral.integral_of_le hr,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd' r) (ci.intervalIntegrable _ _),hd]
  ring

theorem polar_gauss_bonnet (p : V) {R : ℝ} (hr : 0 ≤ R) :
    (∫ x in geoBall h hc hf p R, curvature h x ∂areaMeasure h) =
      2 * π - ∫ θ in angles, deriv (jac h hc p θ) R := by
  obtain ⟨hi,he⟩ := polar_ball h hc hf p R (smooth_curvature h).continuous
  have hj (θ) : (∫ r in Ioc (0 : ℝ) R, polarIntegrand h hc p (curvature h) (θ,r)) =
      1 - deriv (jac h hc p θ) R := integrated_jacobi h hc p θ hr
  have hm := hi.integral_prod_left
  have ht : Integrable (fun θ => 1 - deriv (jac h hc p θ) R) (volume.restrict angles) :=
    hm.congr (Eventually.of_forall hj)
  have hc1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict angles) := integrable_const _
  have hd : Integrable (fun θ => deriv (jac h hc p θ) R) (volume.restrict angles) := by
    simpa [Pi.sub_def] using hc1.sub ht
  rw [he,integral_prod _ hi]
  simp_rw [hj]
  rw [integral_sub hc1 hd,angular_total,mul_one]

lemma weighted_spoke (p : V) (θ : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    (∫ r in Ioc (0 : ℝ) R, jac h hc p θ r *
      ((R-r)^2 * curvature h (spoke h hc p θ r) + 2)) = R^2 := by
  let j := jac h hc p θ
  obtain ⟨hj,hz,hd⟩ := spoke_jacobi h hc p θ
  let F := fun r => -((R-r)^2 * deriv j r + 2 * (R-r) * j r)
  have dF (r) : HasDerivAt F (j r * ((R-r)^2 * curvature h (spoke h hc p θ r) + 2)) r := by
    have hx := (hasDerivAt_id' r).const_sub R
    unfold F j
    convert! ((((hx.pow 2).mul (hj r).2).add ((hx.const_mul 2).mul (hj r).1))).neg using 1
    simp only [Pi.pow_apply]
    ring
  have ci : Continuous (fun r => j r * ((R-r)^2 * curvature h (spoke h hc p θ r) + 2)) :=
    (jac_continuous h hc p θ).mul ((((continuous_const.sub continuous_id).pow 2).mul
      ((smooth_curvature h).continuous.comp (spoke_continuous h hc p θ))).add continuous_const)
  rw [← intervalIntegral.integral_of_le hr,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => dF r) (ci.intervalIntegrable _ _)]
  simp [F,j,hd,hz]

theorem weighted_gauss_bonnet (p : V) {R : ℝ} (hr : 0 ≤ R) :
    (∫ x in geoBall h hc hf p R, (R-geoDist h hc hf p x)^2 * curvature h x ∂areaMeasure h) =
      2 * π * R^2 - 2 * ballArea h hc hf p R := by
  let f := fun x => (R-geoDist h hc hf p x)^2 * curvature h x
  have cf : Continuous f :=
    ((continuous_const.sub (distance_continuous h hc hf p)).pow 2).mul
      (smooth_curvature h).continuous
  obtain ⟨hi,he⟩ := polar_ball h hc hf p R (cf.add (continuous_const (y := (2 : ℝ))))
  have hh (θ) : (∫ r in Ioc (0 : ℝ) R,
      polarIntegrand h hc p (fun x => f x + 2) (θ,r)) = R^2 := by
    refine Eq.trans ?_ (weighted_spoke h hc p θ hr)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r ht
    simp only [polarIntegrand,polarMap,f,spoke_distance h hc hf p θ ht.1.le]
  rw [integral_prod _ hi] at he
  change (∫ x in geoBall h hc hf p R, f x + 2 ∂areaMeasure h) =
    (∫ θ in angles, ∫ r in Ioc (0 : ℝ) R, polarIntegrand h hc p (fun x => f x + 2) (θ,r)) at he
  simp_rw [hh] at he
  rw [angular_total,integral_add (ball_integrable h hc hf p R cf)
    (ball_integrable h hc hf p R continuous_const),setIntegral_const,smul_eq_mul] at he
  rw [area_real]
  change (∫ x in geoBall h hc hf p R, f x ∂areaMeasure h) = _
  linarith

include hf in
lemma angle_slope_integrable (p : V) {R : ℝ} (hr : 0 ≤ R) :
    Integrable (fun θ => deriv (jac h hc p θ) R) (volume.restrict angles) := by
  have hi := (polar_ball h hc hf p R (smooth_curvature h).continuous).1
  have ht : Integrable (fun θ => 1 - deriv (jac h hc p θ) R) (volume.restrict angles) :=
    hi.integral_prod_left.congr (Eventually.of_forall fun θ => integrated_jacobi h hc p θ hr)
  have ho : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict angles) := integrable_const _
  simpa [Pi.sub_def] using ho.sub ht

end
end Plane283476

/-! The derivative of the radial perimeter and the second derivative of area. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def slopeMajorant (p : V) (R θ : ℝ) :=
  1 + ∫ r in Ioc (0 : ℝ) R, ‖polarIntegrand h hc p (curvature h) (θ,r)‖

include hf in
lemma slopeMajorant_integrable (p : V) (R : ℝ) :
    Integrable (slopeMajorant h hc p R) (volume.restrict angles) := by
  have hi := (polar_ball h hc hf p R (smooth_curvature h).continuous).1
  exact (integrable_const _).add hi.norm.integral_prod_left

lemma slope_bound (p : V) {R r : ℝ} (hr : r ∈ Icc 0 R) (θ : ℝ) :
    ‖deriv (jac h hc p θ) r‖ ≤ slopeMajorant h hc p R θ := by
  let f := fun t => jac h hc p θ t * curvature h (spoke h hc p θ t)
  have cf : Continuous f := (jac_continuous h hc p θ).mul
    ((smooth_curvature h).continuous.comp (spoke_continuous h hc p θ))
  have hh : deriv (jac h hc p θ) r = 1 - ∫ t in Ioc (0 : ℝ) r, f t := by
    unfold f
    rw [integrated_jacobi h hc p θ hr.1]
    ring
  rw [hh]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  refine add_le_add le_rfl ((norm_integral_le_integral_norm _).trans ?_)
  exact setIntegral_mono_set (cf.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx =>
      ⟨hx.1,hx.2.trans hr.2⟩)

include hf in
lemma angular_jac_measurable (p : V) {r : ℝ} (hr : 0 < r) :
    Measurable (fun θ => jac h hc p θ r) := by
  have he : (fun θ => jac h hc p θ r) =
      fun θ => (polarWeight h hc p (θ,r)).toReal := by
    funext θ
    exact (ENNReal.toReal_ofReal (jacRad_positive h hc hf p
      (heading_ne h p standardAxis θ) hr).le).symm
  rw [he]
  exact ((polarWeight_measurable h hc p).comp
    (measurable_id.prodMk measurable_const)).ennreal_toReal

include hf in
lemma angular_jac_integrable (p : V) {R : ℝ} (hr : 0 < R) :
    Integrable (fun θ => jac h hc p θ R) (volume.restrict angles) := by
  refine ((slopeMajorant_integrable h hc hf p R).mul_const R).mono'
    (angular_jac_measurable h hc hf p hr).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro θ
  obtain ⟨hj,hz,_⟩ := spoke_jacobi h hc p θ
  have hh := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hj t).1.hasDerivWithinAt) (fun t ht => slope_bound h hc p ht θ)
    (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
  simpa only [hz,sub_zero,Real.norm_eq_abs,abs_of_pos hr] using hh

include hf in
theorem perimeter_deriv (p : V) {R : ℝ} (hr : 0 < R) :
    HasDerivAt (perimeter h hc p) (∫ θ in angles, deriv (jac h hc p θ) R) R := by
  let F := fun r θ => jac h hc p θ r
  let D := fun r θ => deriv (jac h hc p θ) r
  have hs := Ioo_mem_nhds hr (lt_add_one R)
  have hm : ∀ᶠ r in 𝓝 R, AEStronglyMeasurable (F r) (volume.restrict angles) := by
    filter_upwards [hs] with r hR
    exact (angular_jac_measurable h hc hf p hR.1).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hs hm (angular_jac_integrable h hc hf p hr)
    (angle_slope_integrable h hc hf p hr.le).1
    (Eventually.of_forall fun θ _ hx => slope_bound h hc p (Ioo_subset_Icc_self hx) θ)
    (slopeMajorant_integrable h hc hf p (R+1))
    (Eventually.of_forall fun θ r _ => ((spoke_jacobi h hc p θ).1 r).1)).2

theorem area_deriv (p : V) {R : ℝ} (hr : 0 < R) :
    HasDerivAt (ballArea h hc hf p) (perimeter h hc p R) R := by
  have ci := (polar_ball h hc hf p R (continuous_const (y := (1 : ℝ)))).1.integral_prod_right
  have hi : IntervalIntegrable (perimeter h hc p) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    simp only [polarIntegrand,mul_one] at ci
    exact ci
  have co : ContinuousOn (perimeter h hc p) (Ioi 0) :=
    fun _ hx => (perimeter_deriv h hc hf p hx).continuousAt.continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (show StronglyMeasurableAtFilter (perimeter h hc p) (𝓝 R) volume from
      ⟨Ioi 0,Ioi_mem_nhds hr,co.aestronglyMeasurable measurableSet_Ioi⟩)
    (perimeter_deriv h hc hf p hr).continuousAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact area_perimeter h hc hf p (le_of_lt hs)

theorem area_second (p : V) {R : ℝ} (hr : 0 < R) :
    HasDerivAt (deriv (ballArea h hc hf p))
      (2 * π - ∫ x in geoBall h hc hf p R, curvature h x ∂areaMeasure h) R := by
  rw [polar_gauss_bonnet h hc hf p hr.le,sub_sub_cancel]
  apply (perimeter_deriv h hc hf p hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (area_deriv h hc hf p hs).deriv

end
end Plane283476

/-! Lipschitz radial cutoffs have bounded support on each complete line. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)
variable {γ : ℝ → V}

lemma radial_increase (p : V) (hg : IsGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    {a b : ℝ} (hab : a ≤ b) :
    geoDist h hc hf p (γ b) - geoDist h hc hf p (γ a) ≤ b - a := by
  let E := expHomeo h hc hf p
  have he := lifted_arc_bound h hc hf p (hg.1.of_le (by norm_num))
    hab (E.symm.continuous.comp hg.1.continuous).continuousOn
    (fun t _ => E.apply_symm_apply (γ t))
  have hs : pathSpeed g γ = fun _ => 1 := funext fun t => by rw [pathSpeed,hu,sqrt_one]
  rw [arc,hs,intervalIntegral.integral_const,smul_eq_mul,mul_one] at he
  exact he

lemma radial_change (p : V) (hg : IsGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    {a b : ℝ} (hab : a ≤ b) :
    |geoDist h hc hf p (γ b) - geoDist h hc hf p (γ a)| ≤ b - a := by
  refine abs_le.mpr ⟨?_,radial_increase h hc hf p hg hu hab⟩
  have hs (t) : energy g (affine γ (-1) 0) t = 1 := by
    rw [energy,affine_deriv hg]
    simp only [affine,neg_one_smul,(frame h).gram_all,map_neg,neg_mul_neg]
    simpa only [energy,(frame h).gram_all] using hu (-1*t+0)
  have he := radial_increase h hc hf p (affine_geodesic hg (-1) 0) hs (neg_le_neg hab)
  simp only [affine,neg_one_mul,neg_neg,add_zero] at he
  linarith

def tent (p : V) (R : ℝ) (x : V) := max (R - geoDist h hc hf p x) 0

lemma tent_continuous (p : V) (R : ℝ) : Continuous (tent h hc hf p R) :=
  (continuous_const.sub (distance_continuous h hc hf p)).max continuous_const

lemma tent_bound (p : V) {R : ℝ} (hr : 0 ≤ R) (x : V) : tent h hc hf p R x ≤ R :=
  max_le (sub_le_self _ (sqrt_nonneg _)) hr

lemma tent_nonneg (p : V) (R : ℝ) (x : V) : 0 ≤ tent h hc hf p R x := le_max_right _ _

lemma tent_outside (p : V) {R : ℝ} {x : V} (hx : x ∉ geoBall h hc hf p R) :
    tent h hc hf p R x = 0 :=
  max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))

lemma tent_change (p : V) (R : ℝ) (hg : IsGeodesic g γ) (hu : ∀ s, energy g γ s = 1)
    (a b : ℝ) (hab : a < b) :
    |tent h hc hf p R (γ b) - tent h hc hf p R (γ a)| ≤ b - a := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact radial_change h hc hf p hg hu hab.le

lemma tent_support (p : V) (R : ℝ) (hg : IsCompleteGeodesic g γ) :
    ∃ a b, a ≤ b ∧ ∀ x, x ≤ a ∨ b ≤ x → tent h hc hf p R (γ x) = 0 := by
  have hcpt := (geodesic_proper h hc hf hg).isCompact_preimage (ball_compact h hc hf p R)
  obtain ⟨M,hM⟩ := hcpt.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  refine ⟨-(|M|+1),|M|+1,by linarith [abs_nonneg M],?_⟩
  intro x hx
  apply tent_outside
  intro he
  have hh : |x| ≤ M := hM _ he
  rcases hx with ht|ht
  · linarith [(abs_le.mp hh).1,le_abs_self M]
  · linarith [(abs_le.mp hh).2,le_abs_self M]

include h in
lemma unit_geodesic {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1) :
    IsCompleteGeodesic g (ray hc x) ∧ ∀ s, energy g (ray hc x) s = 1 := by
  have hv : x.2 ≠ 0 := by intro he; simp [he,pairing] at hx
  exact ⟨ray_complete hc hv,fun s => (flow_energy h hc x s).trans hx⟩

include hf in
lemma angular_mono {F G : Phase → ℝ≥0∞} (mF : Measurable F) (mG : Measurable G)
    (hl : ∀ x : Phase, pairing g x.1 x.2 x.2 = 1 → travel hc F x ≤ travel hc G x) :
    (∫⁻ x, F x ∂liouville h) ≤ ∫⁻ x, G x ∂liouville h := by
  let v := heading h 0 standardAxis 0
  obtain ⟨hg,hu⟩ := unit_geodesic h hc (x := (0,v)) (heading_energy h 0 standardAxis 0)
  rw [angular_santalo h hc hf hg hu mF,angular_santalo h hc hf hg hu mG]
  exact lintegral_mono fun s => lintegral_mono fun θ =>
    mul_le_mul_right (hl _ (crossingState_unit h hu s θ)) _

end
end Plane283476

/-! An integrated Riccati estimate with a Lipschitz cutoff on one orbit. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable {u k w : ℝ → ℝ}

lemma cutoff_slope {x y : ℝ} (hxy : x < y) (hp : ∀ s, 0 ≤ w s)
    (hl : |w y - w x| ≤ y-x) :
    slope (fun t => w t ^ 2 * u t) x y ≤
      w y ^ 2 * slope u x y + (w y + w x) * |u x| := by
  rw [slope_def_field,slope_def_field,div_le_iff₀ (sub_pos.mpr hxy)]
  have hn := (sub_pos.mpr hxy).ne'
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn]
  have hh : (w y - w x) * u x ≤ (y - x) * |u x| := by
    calc
      _ ≤ |(w y - w x) * u x| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  have hy := hp y
  have hx := hp x
  linear_combination (w y + w x) * hh

lemma cutoff_liminf (cw : Continuous w) (hp : ∀ s, 0 ≤ w s)
    (hl : ∀ x y, x < y → |w y - w x| ≤ y-x) (x : ℝ) {a : ℝ} (hd : HasDerivAt u a x)
    (r : ℝ) (hr : w x ^ 2 * a + 2 * w x * |u x| < r) :
    ∃ᶠ y in 𝓝[>] x, slope (fun t => w t ^ 2 * u t) x y < r := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hw : Tendsto w (𝓝[>] x) (𝓝 (w x)) := cw.continuousWithinAt
  have hb := ((hw.pow 2).mul ht).add ((hw.add_const (w x)).mul_const |u x|)
  rw [← two_mul] at hb
  apply Eventually.frequently
  filter_upwards [hb.eventually (gt_mem_nhds hr),self_mem_nhdsWithin] with y hy hxy
  exact lt_of_le_of_lt (cutoff_slope hxy hp (hl x y hxy)) hy

def hopfError (w u k : ℝ → ℝ) (x : ℝ) :=
  w x ^ 2 * (-(u x ^ 2) - k x) + 2 * w x * |u x|

theorem hopf_line (cw : Continuous w) (hp : ∀ s, 0 ≤ w s)
    (hl : ∀ x y, x < y → |w y - w x| ≤ y-x) (ck : Continuous k)
    (hd : ∀ x, HasDerivAt u (-(u x ^ 2) - k x) x)
    {a b : ℝ} (hab : a ≤ b) (ha : w a = 0) (hb : w b = 0) :
    0 ≤ ∫ t in Ioc a b, hopfError w u k t := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ce : Continuous (hopfError w u k) := by unfold hopfError; fun_prop
  let B := fun x => ∫ t in a..x, hopfError w u k t
  have db (x) : HasDerivAt B (hopfError w u k x) x :=
    intervalIntegral.integral_hasDerivAt_right (ce.intervalIntegrable _ _)
      ce.aestronglyMeasurable.stronglyMeasurableAtFilter ce.continuousAt
  have cb : Continuous B := continuous_iff_continuousAt.mpr fun x => (db x).continuousAt
  have he := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun t => w t ^ 2 * u t) (a := a) (b := b) (B := B) (B' := hopfError w u k)
    ((cw.pow 2).mul cu).continuousOn (by simp [ha,B]) cb.continuousOn
    (fun x _ => (db x).hasDerivWithinAt) (fun x _ => cutoff_liminf cw hp hl x (hd x))
    (right_mem_Icc.mpr hab)
  simpa [hb,B,intervalIntegral.integral_of_le hab] using he

def hopfLeft (w u k : ℝ → ℝ) (x : ℝ) :=
  w x ^ 2 * (u x ^ 2 + max (k x) 0)

def hopfRight (w u k : ℝ → ℝ) (x : ℝ) :=
  w x ^ 2 * max (-k x) 0 + 2 * w x * |u x|

lemma hopf_split (w u k : ℝ → ℝ) :
    hopfError w u k = fun x => hopfRight w u k x - hopfLeft w u k x := by
  funext x
  unfold hopfError hopfRight hopfLeft
  rcases le_total (k x) 0 with h | h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

theorem hopf_line_positive (cw : Continuous w) (hp : ∀ s, 0 ≤ w s)
    (hl : ∀ x y, x < y → |w y - w x| ≤ y-x) (ck : Continuous k)
    (hd : ∀ x, HasDerivAt u (-(u x ^ 2) - k x) x)
    {a b : ℝ} (hab : a ≤ b) (hs : ∀ x, x ≤ a ∨ b ≤ x → w x = 0) :
    (∫⁻ t, ENNReal.ofReal (hopfLeft w u k t)) ≤ ∫⁻ t, ENNReal.ofReal (hopfRight w u k t) := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi : IntegrableOn (hopfLeft w u k) (Ioc a b) :=
    (by unfold hopfLeft; fun_prop : Continuous (hopfLeft w u k)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hj : IntegrableOn (hopfRight w u k) (Ioc a b) :=
    (by unfold hopfRight; fun_prop : Continuous (hopfRight w u k)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have he := hopf_line cw hp hl ck hd hab (hs _ (.inl le_rfl)) (hs _ (.inr le_rfl))
  rw [hopf_split,integral_sub hj hi,sub_nonneg] at he
  have hh : (fun t => ENNReal.ofReal (hopfLeft w u k t)) =
      (Ioc a b).indicator (fun t => ENNReal.ofReal (hopfLeft w u k t)) := by
    funext t
    by_cases ht : t ∈ Ioc a b
    · rw [indicator_of_mem ht]
    have hw := hs t (by simp only [mem_Ioc,not_and_or,not_lt,not_le] at ht; grind)
    simp [ht,hopfLeft,hw]
  rw [hh,lintegral_indicator measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _)
      (le_max_right _ _)))]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun t =>
    add_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))
      (mul_nonneg (mul_nonneg (by norm_num) (hp t)) (abs_nonneg _)))]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end
end Plane283476

/-! Weak Hopf inequality in nonnegative integrals. Cancellation is done before averaging. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

lemma line_compare {w u k : ℝ → ℝ} (cw : Continuous w) (hp : ∀ s, 0 ≤ w s)
    (hl : ∀ x y, x < y → |w y - w x| ≤ y-x) (ck : Continuous k)
    (hd : ∀ x, HasDerivAt u (-(u x ^ 2) - k x) x)
    {a b : ℝ} (hab : a ≤ b) (hs : ∀ x, x ≤ a ∨ b ≤ x → w x = 0)
    (P Q : ℝ → ℝ≥0∞) (hle : ∀ t, P t + ENNReal.ofReal (hopfRight w u k t) ≤
      Q t + ENNReal.ofReal (hopfLeft w u k t)) : (∫⁻ t, P t) ≤ ∫⁻ t, Q t := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have cl : Continuous (hopfLeft w u k) := by unfold hopfLeft; fun_prop
  have cr : Continuous (hopfRight w u k) := by unfold hopfRight; fun_prop
  have hi : Integrable (hopfLeft w u k) := by
    have hh : (Icc a b).indicator (hopfLeft w u k) = hopfLeft w u k := by
      funext t
      by_cases ht : t ∈ Icc a b
      · rw [indicator_of_mem ht]
      have hw := hs t (by simp only [mem_Icc,not_and_or,not_le] at ht; grind)
      simp [hopfLeft,hw,ht]
    exact hh ▸ ((cl.integrableOn_Icc (a := a) (b := b)).integrable_indicator measurableSet_Icc)
  have hn : (∫⁻ t, ENNReal.ofReal (hopfLeft w u k t)) ≠ ∞ := 
    (lt_of_le_of_lt (lintegral_mono fun t => Real.ofReal_le_enorm _) hi.2).ne
  apply (ENNReal.add_le_add_iff_right hn).mp
  refine (add_le_add le_rfl (hopf_line_positive cw hp hl ck hd hab hs)).trans ?_
  rw [← lintegral_add_right P cr.measurable.ennreal_ofReal,
    ← lintegral_add_right Q cl.measurable.ennreal_ofReal]
  exact lintegral_mono hle

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def cutoffK (p : V) (R : ℝ) (x : Phase) :=
  tent h hc hf p R x.1 ^ 2 * curvature h x.1

lemma cutoffK_continuous (p : V) (R : ℝ) : Continuous (cutoffK h hc hf p R) :=
  (((tent_continuous h hc hf p R).pow 2).mul (smooth_curvature h).continuous).comp continuous_fst

lemma hopf_compare_real (w u k P Q : ℝ) (hw : 0 ≤ w) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : P + 2*w*|u| ≤ Q + w^2*u^2) :
    ENNReal.ofReal P + ENNReal.ofReal (w^2*k) +
      ENNReal.ofReal (w^2 * max (-k) 0 + 2*w*|u|) ≤
    ENNReal.ofReal Q + ENNReal.ofReal (-(w^2*k)) +
      ENNReal.ofReal (w^2 * (u^2 + max k 0)) := by
  have ha (z : ℝ) : ENNReal.ofReal z = ENNReal.ofReal (max z 0) := by
    rcases le_total z 0 with hz|hz
    · rw [max_eq_right hz,ENNReal.ofReal_zero,ENNReal.ofReal_of_nonpos hz]
    rw [max_eq_left hz]
  rw [ha (w^2*k),ha (-(w^2*k)),← ENNReal.ofReal_add hp (le_max_right _ _),
    ← ENNReal.ofReal_add hq (le_max_right _ _),
    ← ENNReal.ofReal_add (add_nonneg hp (le_max_right _ _)) (by positivity),
    ← ENNReal.ofReal_add (add_nonneg hq (le_max_right _ _)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total 0 k with hk|hk
  · have hn := mul_nonneg (sq_nonneg w) hk
    rw [max_eq_left hn,max_eq_right (neg_nonpos.mpr hn),max_eq_left hk,
      max_eq_right (neg_nonpos.mpr hk)]
    linarith
  · have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) hk
    rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),max_eq_right hk,
      max_eq_left (neg_nonneg.mpr hk)]
    linarith

theorem hopf_integral (p : V) (R : ℝ) {P Q : Phase → ℝ}
    (mp : Measurable P) (mq : Measurable Q) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (he : ∀ x, P x + 2 * tent h hc hf p R x.1 * |forward h hc hf x| ≤
      Q x + tent h hc hf p R x.1 ^ 2 * forward h hc hf x ^ 2) :
    (∫⁻ x, ENNReal.ofReal (P x) ∂liouville h) +
      (∫⁻ x, ENNReal.ofReal (cutoffK h hc hf p R x) ∂liouville h) ≤
    (∫⁻ x, ENNReal.ofReal (Q x) ∂liouville h) +
      (∫⁻ x, ENNReal.ofReal (-cutoffK h hc hf p R x) ∂liouville h) := by
  have mk := (cutoffK_continuous h hc hf p R).measurable
  rw [← lintegral_add_left mp.ennreal_ofReal,← lintegral_add_left mq.ennreal_ofReal]
  apply angular_mono h hc hf _ _
  · intro x hx
    obtain ⟨hg,hu⟩ := unit_geodesic h hc hx
    obtain ⟨a,b,hab,hs⟩ := tent_support h hc hf p R hg
    let w := tent h hc hf p R ∘ ray hc x
    let u := fun t => forward h hc hf (flow hc x t)
    let k := curvature h ∘ ray hc x
    have hd (t) : HasDerivAt u (-(u t ^ 2) - k t) t := by
      have hn : x.2 ≠ 0 := by intro hz; simp [hz,pairing] at hx
      simpa only [u,k,Function.comp_apply,jacobiCoeff,hx,one_mul] using forward_riccati h hc hf hn t
    have cw : Continuous w := (tent_continuous h hc hf p R).comp hg.1.1.continuous
    have ck : Continuous k := (smooth_curvature h).continuous.comp hg.1.1.continuous
    apply line_compare cw (fun t => tent_nonneg h hc hf p R _) (tent_change h hc hf p R hg.1 hu)
      ck hd hab hs
    intro t
    exact hopf_compare_real (w t) (u t) (k t) _ _ (tent_nonneg h hc hf p R _)
      (hp (flow hc x t)) (hq (flow hc x t)) (he (flow hc x t))
  · exact mp.ennreal_ofReal.add mk.ennreal_ofReal
  · exact mq.ennreal_ofReal.add mk.neg.ennreal_ofReal

lemma finite_part {μ : Measure Phase} {f : Phase → ℝ} (hi : Integrable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ :=
  (lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm (f x)) hi.2).ne

lemma real_compare {μ : Measure Phase} {P Q K : Phase → ℝ} (mp : Measurable P)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) (iq : Integrable Q μ) (ik : Integrable K μ)
    (he : (∫⁻ x, ENNReal.ofReal (P x) ∂μ) + (∫⁻ x, ENNReal.ofReal (K x) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (Q x) ∂μ) + (∫⁻ x, ENNReal.ofReal (-K x) ∂μ)) :
    Integrable P μ ∧ (∫ x, P x ∂μ) + (∫ x, K x ∂μ) ≤ ∫ x, Q x ∂μ := by
  have hn := ENNReal.add_ne_top.mpr ⟨finite_part iq,finite_part ik.neg⟩
  have ht := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top hn he)
  have ip := (lintegral_ofReal_ne_top_iff_integrable mp.aestronglyMeasurable
    (Eventually.of_forall hp)).mp ht.1
  have hl := ENNReal.toReal_mono hn he
  rw [ENNReal.toReal_add ht.1 ht.2, ENNReal.toReal_add (finite_part iq) (finite_part ik.neg)] at hl
  refine ⟨ip,?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ik,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) ip.1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hq) iq.1]
  simp only [Pi.neg_apply] at hl
  linarith

end
end Plane283476

/-! The Liouville integral of a function of the base point. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

lemma base_lintegral {f : V → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f x.1 ∂liouville h) = ENNReal.ofReal (2*π) * ∫⁻ y, f y ∂areaMeasure h := by
  have mm : Measurable (fun x : Phase => f x.1) := mf.comp measurable_fst
  rw [liouville_angles h mm,areaMeasure,lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun x => ENNReal.ofReal (areaFactor h x)) from
      (areaFactor_continuous h).measurable.ennreal_ofReal) mf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro p
  have hh : volume angles = ENNReal.ofReal (2 * π) := by
    rw [angles,Real.volume_Ioo]
    ring_nf
  simp only [Pi.mul_apply]
  rw [lintegral_const,Measure.restrict_apply_univ,hh]
  ring

theorem base_projection :
    (liouville h).map Prod.fst = ENNReal.ofReal (2 * π) • areaMeasure h := by
  ext s hs
  have mm : Measurable (s.indicator (1 : V → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,lintegral_map mm measurable_fst,base_lintegral h mm,
    lintegral_indicator_one hs,Measure.smul_apply]
  rfl

theorem lift_integral {f : V → ℝ} (mf : Measurable f) (hi : Integrable f (areaMeasure h)) :
    Integrable (fun x : Phase => f x.1) (liouville h) ∧
      (∫ x, f x.1 ∂liouville h) = 2 * π * ∫ y, f y ∂areaMeasure h := by
  constructor
  · apply (integrable_map_measure mf.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [base_projection]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  · rw [← integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable,base_projection,
      integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

def ballFlag (p : V) (R : ℝ) (x : Phase) :=
  (geoBall h hc hf p R).indicator (fun _ => (1 : ℝ)) x.1

lemma flag_measurable (p : V) (R : ℝ) : Measurable (ballFlag h hc hf p R) :=
  (measurable_const.indicator (ball_measurable h hc hf p R)).comp measurable_fst

lemma flag_nonneg (p : V) (R : ℝ) (x : Phase) : 0 ≤ ballFlag h hc hf p R x := by
  unfold ballFlag
  exact indicator_nonneg (fun _ _ => zero_le_one) _

lemma flag_integral (p : V) (R : ℝ) :
    Integrable (ballFlag h hc hf p R) (liouville h) ∧
      (∫ x, ballFlag h hc hf p R x ∂liouville h) = 2 * π * ballArea h hc hf p R := by
  have hm := ball_measurable h hc hf p R
  have hi := ball_integrable h hc hf p R (continuous_const (y := (1 : ℝ)))
  obtain ⟨hi,he⟩ := lift_integral h (measurable_const.indicator hm) (hi.integrable_indicator hm)
  rw [integral_indicator hm] at he
  exact ⟨hi,he⟩

lemma flag_inside (p : V) {R : ℝ} {x : Phase} (hx : geoDist h hc hf p x.1 ≤ R) :
    ballFlag h hc hf p R x = 1 :=
  indicator_of_mem (show x.1 ∈ geoBall h hc hf p R from hx) _

lemma flag_outside (p : V) {R : ℝ} {x : Phase} (hx : R < geoDist h hc hf p x.1) :
    ballFlag h hc hf p R x = 0 :=
  indicator_of_notMem (show x.1 ∉ geoBall h hc hf p R from not_le.mpr hx) _

def ballEnergyDensity (p : V) (R : ℝ) (x : Phase) :=
  ballFlag h hc hf p R x * forward h hc hf x ^ 2

def ballEnergy (p : V) (R : ℝ) := ∫ x, ballEnergyDensity h hc hf p R x ∂liouville h

lemma ed_measurable (p : V) (R : ℝ) : Measurable (ballEnergyDensity h hc hf p R) :=
  (flag_measurable h hc hf p R).mul ((forward_measurable h hc hf).pow_const _)

lemma ed_nonneg (p : V) (R : ℝ) (x : Phase) : 0 ≤ ballEnergyDensity h hc hf p R x :=
  mul_nonneg (flag_nonneg h hc hf p R x) (sq_nonneg _)

lemma ed_mono (p : V) {r R : ℝ} (hr : r ≤ R) (x : Phase) :
    ballEnergyDensity h hc hf p r x ≤ ballEnergyDensity h hc hf p R x := by
  by_cases hx : geoDist h hc hf p x.1 ≤ r
  · simp only [ballEnergyDensity,flag_inside h hc hf p (x := x) hx,
      flag_inside h hc hf p (x := x) (hx.trans hr),le_rfl]
  · have he : ballEnergyDensity h hc hf p r x = 0 := by
      rw [ballEnergyDensity,flag_outside h hc hf p (x := x) (lt_of_not_ge hx),zero_mul]
    rw [he]
    exact ed_nonneg h hc hf p R x

lemma ed_full (p : V) {R : ℝ} {x : Phase} (hx : geoDist h hc hf p x.1 ≤ R) :
    ballEnergyDensity h hc hf p R x = forward h hc hf x ^ 2 := by
  rw [ballEnergyDensity,flag_inside h hc hf p hx,one_mul]

lemma ed_zero (p : V) {R : ℝ} {x : Phase} (hx : R < geoDist h hc hf p x.1) :
    ballEnergyDensity h hc hf p R x = 0 := by
  rw [ballEnergyDensity,flag_outside h hc hf p hx,zero_mul]

end
end Plane283476

/-! A quadratic cutoff in the weak Hopf inequality bounds the energy on smaller balls. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

lemma cutoff_integral (p : V) {R : ℝ} (hr : 0 ≤ R) :
    Integrable (cutoffK h hc hf p R) (liouville h) ∧
    (∫ x, cutoffK h hc hf p R x ∂liouville h) =
      2 * π * (2 * π * R^2 - 2 * ballArea h hc hf p R) := by
  let f := fun x => (R - geoDist h hc hf p x)^2 * curvature h x
  have cf : Continuous f :=
    ((continuous_const.sub (distance_continuous h hc hf p)).pow 2).mul
      (smooth_curvature h).continuous
  have hm := ball_measurable h hc hf p R
  obtain ⟨hi,he⟩ := lift_integral h (cf.measurable.indicator hm)
    ((ball_integrable h hc hf p R cf).integrable_indicator hm)
  have hh : (fun x : Phase => (geoBall h hc hf p R).indicator f x.1) = cutoffK h hc hf p R := by
    funext x
    by_cases hx : x.1 ∈ geoBall h hc hf p R
    · have hh : geoDist h hc hf p x.1 ≤ R := hx
      rw [indicator_of_mem hx,cutoffK,tent,max_eq_left (sub_nonneg.mpr hh)]
    · rw [indicator_of_notMem hx,cutoffK,tent_outside h hc hf p hx]
      ring
  rw [hh] at hi
  rw [hh,integral_indicator hm,weighted_gauss_bonnet h hc hf p hr] at he
  exact ⟨hi,he⟩

lemma absorb (w u : ℝ) : 2*w*|u| ≤ w^2*u^2/2 + 2 := by
  nlinarith only [sq_nonneg (w*|u|-2),show (w*|u|)^2 = w^2*u^2 by rw [mul_pow,sq_abs]]

lemma localized_energy (p : V) {r R : ℝ} (hr : r ≤ R) (x : Phase) :
    (R-r)^2/2 * ballEnergyDensity h hc hf p r x ≤
      tent h hc hf p R x.1 ^ 2 * forward h hc hf x ^ 2 / 2 := by
  by_cases hx : geoDist h hc hf p x.1 ≤ r
  · have hh : R-r ≤ tent h hc hf p R x.1 :=
      (sub_le_sub_left hx R).trans (le_max_left _ _)
    rw [ed_full h hc hf p hx,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hr) hh 2) (sq_nonneg _)) (by norm_num)
  · rw [ed_zero h hc hf p (lt_of_not_ge hx),mul_zero]
    positivity

theorem hopf_bound (p : V) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {Q : Phase → ℝ}
    (mq : Measurable Q) (iq : Integrable Q (liouville h)) (hq : ∀ x, 0 ≤ Q x)
    (he : ∀ x, 2 * tent h hc hf p R x.1 * |forward h hc hf x| ≤
      tent h hc hf p R x.1 ^ 2 * forward h hc hf x ^ 2 / 2 + Q x) :
    Integrable (ballEnergyDensity h hc hf p r) (liouville h) ∧
    (R-r)^2/2 * ballEnergy h hc hf p r ≤
      4 * π * (ballArea h hc hf p R - π * R^2) + ∫ x, Q x ∂liouville h := by
  let c := (R-r)^2/2
  have hc' : 0 < c := div_pos (pow_pos (sub_pos.mpr hrR) _) (by norm_num)
  let P := fun x => c * ballEnergyDensity h hc hf p r x
  have hp (x) : 0 ≤ P x := mul_nonneg hc'.le (ed_nonneg h hc hf p r x)
  have mp : Measurable P := measurable_const.mul (ed_measurable h hc hf p r)
  have hh := hopf_integral h hc hf p R mp mq hp hq (by
    intro x
    unfold P c
    linarith only [he x,localized_energy h hc hf p hrR.le x])
  obtain ⟨ik,hk⟩ := cutoff_integral h hc hf p (hr.trans hrR.le)
  obtain ⟨ip,hl⟩ := real_compare mp hp hq iq ik hh
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc'.ne') _).mp ip,?_⟩
  unfold P c at hl
  rw [integral_const_mul,hk] at hl
  unfold ballEnergy
  linarith

theorem energy_bound (p : V) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    Integrable (ballEnergyDensity h hc hf p r) (liouville h) ∧
    (R-r)^2/2 * ballEnergy h hc hf p r ≤ 8 * π * ballArea h hc hf p R := by
  let Q := fun x => 2 * ballFlag h hc hf p R x
  have mq : Measurable Q := measurable_const.mul (flag_measurable h hc hf p R)
  obtain ⟨hi,he⟩ := flag_integral h hc hf p R
  have hq (x) : 0 ≤ Q x := mul_nonneg (by norm_num) (flag_nonneg h hc hf p R x)
  obtain ⟨ip,hl⟩ := hopf_bound h hc hf p hr hrR mq (hi.const_mul 2) hq (by
    intro x
    by_cases hx : x.1 ∈ geoBall h hc hf p R
    · unfold Q
      rw [ballFlag,indicator_of_mem hx,mul_one]
      exact absorb _ _
    · rw [tent_outside h hc hf p hx]
      simpa using hq x)
  refine ⟨ip,?_⟩
  unfold Q at hl
  rw [integral_const_mul,he] at hl
  linarith only [hl,sq_nonneg (π*R)]

lemma energy_integrable (p : V) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (ballEnergyDensity h hc hf p r) (liouville h) :=
  (energy_bound h hc hf p hr (lt_add_one r)).1

end
end Plane283476

/-! Scalar consequences of the two localized Hopf inequalities. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def AreaScales (A : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ R, M < R ∧ A R ≤ (π+ε)*R^2

def CoarseHopf (A E : ℝ → ℝ) :=
  ∀ r R : ℝ, 0 ≤ r → r < R → (R-r)^2/2 * E r ≤ 8*π*A R

def TailHopf (A E : ℝ → ℝ) :=
  ∀ r R δ : ℝ, 0 ≤ r → r < R → 0 < δ →
    (R-r)^2/2 * E r ≤ 4*π*(A R - π*R^2) +
      (2*(2*π*A r) + δ*(2*π*A R) + R^2/δ*(E R-E r))

lemma half_scale {r R e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (hR : 2*r < R) :
    R^2 * (e/8) ≤ (R-r)^2/2 * e := by
  have hh : R^2/8 ≤ (R-r)^2/2 := by
    nlinarith [sq_nonneg (R-2*r),mul_nonneg hr (sub_nonneg.mpr hR.le)]
  linarith only [mul_le_mul_of_nonneg_right hh he]

lemma bounded_energy {A E : ℝ → ℝ} (he : ∀ r, 0 ≤ E r) (hc : CoarseHopf A E)
    {C : ℝ} (ha : ∀ M, ∃ R, M < R ∧ A R ≤ C*R^2) {r : ℝ} (hr : 0 ≤ r) :
    E r ≤ 64*π*C := by
  obtain ⟨R,hR,hA⟩ := ha (2*r)
  have hp : 0 < R := by linarith
  have hh := (half_scale hr (he r) hR).trans ((hc r R hr (by linarith)).trans
    (mul_le_mul_of_nonneg_left hA (by positivity)))
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hh]

lemma small_tail {E : ℝ → ℝ} {C a δ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ)
    (he : ∀ r, 0 ≤ r → E r ≤ C) :
    ∃ r, a ≤ r ∧ ∀ R, r ≤ R → E R - E r ≤ δ^2 := by
  let S := E '' Ici a
  have hs : S.Nonempty := ⟨E a,a,mem_Ici.mpr le_rfl,rfl⟩
  have hb : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact he r (ha.trans hr)
  obtain ⟨_,⟨r,hr,rfl⟩,hx⟩ := exists_lt_of_lt_csSup hs
    (sub_lt_self (sSup S) (pow_pos hd 2))
  refine ⟨r,hr,fun R hR => ?_⟩
  have hm := le_csSup hb (show E R ∈ S from ⟨R,le_trans hr hR,rfl⟩)
  linarith

lemma scale_estimate {A E : ℝ → ℝ} (ht : TailHopf A E)
    {r R δ : ℝ} (hr : 0 ≤ r) (he : 0 ≤ E r) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hR : 2*r < R) (hs : A R ≤ (π+δ)*R^2) (hb : 4*π*A r ≤ δ*R^2)
    (hl : E R - E r ≤ δ^2) :
    E r ≤ 8 * (4*π + 2 + 2*π*(π+1))*δ := by
  have hp : 0 < R := by linarith
  have hx := (half_scale hr he hR).trans (ht r R δ hr (by linarith) hd)
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*π by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl hd') (sq_nonneg R))) (show 0 ≤ δ*(2*π) by positivity)
  have h₃ : R^2/δ*(E R - E r) ≤ R^2*δ := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ R^2/δ)).trans ?_
    exact le_of_eq (by field_simp)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hx,h₁,h₂,h₃,hb]

theorem scales_rigidity {A E : ℝ → ℝ} (ha : AreaScales A)
    (he : ∀ r, 0 ≤ E r) (hm : MonotoneOn E (Ici 0))
    (hc : CoarseHopf A E) (ht : TailHopf A E) {a : ℝ} (h₀ : 0 ≤ a) : E a = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (he a) (Ne.symm hn)
  let C := 8 * (4*π + 2 + 2*π*(π+1))
  have hc' : 0 < C := by unfold C; positivity
  let δ := min 1 (E a / (2*C))
  have hd : 0 < δ := by unfold δ; positivity
  have hb (r : ℝ) (hr : 0 ≤ r) := bounded_energy he hc (ha 1 one_pos) hr
  obtain ⟨r,hr,hl⟩ := small_tail h₀ hd hb
  have hr' := h₀.trans hr
  obtain ⟨R,hR,hs⟩ := ha δ hd (max (2*r) (max 1 (4*π*A r/δ)))
  obtain ⟨hx,hy,hz⟩ := show 2*r < R ∧ 1 < R ∧ 4*π*A r/δ < R by
    simpa only [max_lt_iff] using hR
  have hb' : 4*π*A r ≤ δ*R^2 := by
    have hq := (div_lt_iff₀ hd).mp hz
    linarith only [hq,mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) hd.le]
  have hu : E a ≤ C*δ := (hm h₀ hr' hr).trans
    (scale_estimate ht hr' (he r) hd (min_le_left _ _) hx hs hb' (hl R (by linarith)))
  have hv := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (show δ ≤ E a/(2*C) from min_le_right _ _)
  linarith only [hu,hv,hp]

end
end Plane283476

/-! Bounded normalized areas imply finite total energy. Sharp scales imply flatness. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

lemma absorb_tail {w u δ R : ℝ} (hw : 0 ≤ w) (hr : w ≤ R) (hd : 0 < δ) :
    2*w*|u| ≤ δ + R^2/δ*u^2 := by
  have hq := pow_le_pow_left₀ hw hr 2
  have ht := mul_le_mul_of_nonneg_right hq (sq_nonneg u)
  apply le_of_mul_le_mul_right _ hd
  have he : R^2/δ*u^2*δ = R^2*u^2 := by field_simp
  nlinarith only [sq_nonneg (w*|u|-δ),show (w*|u|)^2 = w^2*u^2 by rw [mul_pow,sq_abs],ht,he]

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

lemma energy_nonneg (p : V) (r : ℝ) : 0 ≤ ballEnergy h hc hf p r :=
  integral_nonneg (ed_nonneg h hc hf p r)

lemma energy_monotone (p : V) : MonotoneOn (ballEnergy h hc hf p) (Ici 0) :=
  fun _ ha _ hb hab => integral_mono (energy_integrable h hc hf p ha)
    (energy_integrable h hc hf p hb) (ed_mono h hc hf p hab)

lemma coarse_estimate (p : V) : CoarseHopf (ballArea h hc hf p) (ballEnergy h hc hf p) :=
  fun _ _ ha hb => (energy_bound h hc hf p ha hb).2

theorem tail_estimate (p : V) : TailHopf (ballArea h hc hf p) (ballEnergy h hc hf p) := by
  intro r R δ hr hrR hd
  let B := ballFlag h hc hf p
  let E := ballEnergyDensity h hc hf p
  let Q := fun x => 2 * B r x + δ * B R x + R^2/δ * (E R x - E r x)
  have mb (t) : Measurable (B t) := flag_measurable h hc hf p t
  have me (t) : Measurable (E t) := ed_measurable h hc hf p t
  have mq : Measurable Q := ((measurable_const.mul (mb r)).add
    (measurable_const.mul (mb R))).add (measurable_const.mul ((me R).sub (me r)))
  obtain ⟨ir,er⟩ := flag_integral h hc hf p r
  obtain ⟨iR,eR⟩ := flag_integral h hc hf p R
  have iu := energy_integrable h hc hf p hr
  have iv := energy_integrable h hc hf p (hr.trans hrR.le)
  have i₁ := (ir.const_mul 2).add (iR.const_mul δ)
  have i₂ := (iv.sub iu).const_mul (R^2/δ)
  have iq : Integrable Q (liouville h) := i₁.add i₂
  have hq (x) : 0 ≤ Q x :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (flag_nonneg h hc hf p r x))
      (mul_nonneg hd.le (flag_nonneg h hc hf p R x)))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (ed_mono h hc hf p hrR.le x)))
  have hh := (hopf_bound h hc hf p hr hrR mq iq hq (by
    intro x
    by_cases hx : geoDist h hc hf p x.1 ≤ r
    · have h₂ : 2 ≤ Q x := by
        unfold Q B E
        rw [flag_inside h hc hf p hx,flag_inside h hc hf p (hx.trans hrR.le),
          ed_full h hc hf p hx,ed_full h hc hf p (hx.trans hrR.le)]
        linarith
      exact (absorb _ _).trans (add_le_add le_rfl h₂)
    by_cases hy : geoDist h hc hf p x.1 ≤ R
    · have h₂ := absorb_tail (u := forward h hc hf x) (tent_nonneg h hc hf p R x.1)
        (tent_bound h hc hf p (hr.trans hrR.le) x.1) hd
      unfold Q B E
      rw [flag_outside h hc hf p (lt_of_not_ge hx),flag_inside h hc hf p hy,
        ed_zero h hc hf p (lt_of_not_ge hx),ed_full h hc hf p hy]
      simp only [mul_zero,zero_add,mul_one,sub_zero]
      exact h₂.trans (le_add_of_nonneg_left (by positivity))
    · rw [tent_outside h hc hf p hy]
      simpa using hq x)).2
  have he : (∫ x, Q x ∂liouville h) = 2*(2*π*ballArea h hc hf p r) +
      δ*(2*π*ballArea h hc hf p R) + R^2/δ*(ballEnergy h hc hf p R - ballEnergy h hc hf p r) := by
    change (∫ x, ((fun z => 2 * ballFlag h hc hf p r z) +
      (fun z => δ * ballFlag h hc hf p R z)) x + R^2/δ *
      (ballEnergyDensity h hc hf p R - ballEnergyDensity h hc hf p r) x ∂liouville h) = _
    rw [integral_add i₁ i₂,integral_add' (ir.const_mul 2) (iR.const_mul δ),
      integral_const_mul,integral_const_mul,integral_const_mul,integral_sub' iv iu,er,eR]
    rfl
  rwa [he] at hh

theorem energy_exhaustion (p : V) :
    (∫⁻ x, ENNReal.ofReal (forward h hc hf x ^ 2) ∂liouville h) =
      ⨆ n : ℕ, ENNReal.ofReal (ballEnergy h hc hf p n) := by
  let F := fun (n : ℕ) (x : Phase) => ENNReal.ofReal (ballEnergyDensity h hc hf p n x)
  have mm (n) : Measurable (F n) := (ed_measurable h hc hf p n).ennreal_ofReal
  have hm : Monotone F := fun _ _ hab x =>
    ENNReal.ofReal_le_ofReal (ed_mono h hc hf p (Nat.cast_le.mpr hab) x)
  have hh (x) : ENNReal.ofReal (forward h hc hf x ^ 2) = ⨆ n, F n x := by
    obtain ⟨n,hn⟩ := exists_nat_gt (geoDist h hc hf p x.1)
    apply le_antisymm
    · exact le_iSup_of_le n (by simp [F,ed_full h hc hf p (x := x) hn.le])
    apply iSup_le
    intro m
    refine (hm (le_max_left m n) x).trans ?_
    have hx := hn.le.trans (Nat.cast_le.mpr (le_max_right m n))
    simp only [F,ed_full h hc hf p (x := x) hx,le_refl]
  simp_rw [hh]
  rw [lintegral_iSup mm hm]
  apply iSup_congr
  intro n
  exact (ofReal_integral_eq_lintegral_ofReal (energy_integrable h hc hf p
    (Nat.cast_nonneg n)) (Eventually.of_forall (ed_nonneg h hc hf p n))).symm

theorem finite_energy_of_scales (p : V) {C : ℝ}
    (ha : ∀ M, ∃ R, M < R ∧ ballArea h hc hf p R ≤ C*R^2) :
    (∫⁻ x, ENNReal.ofReal (forward h hc hf x ^ 2) ∂liouville h) < ∞ := by
  rw [energy_exhaustion h hc hf p]
  exact lt_of_le_of_lt (iSup_le fun n => ENNReal.ofReal_le_ofReal
    (bounded_energy (energy_nonneg h hc hf p) (coarse_estimate h hc hf p) ha
      (Nat.cast_nonneg n))) ENNReal.ofReal_lt_top

theorem bangert_emmerich (p : V) (ha : AreaScales (ballArea h hc hf p)) : IsEuclideanPlane g := by
  apply euclidean_of_forward_lintegral h hc hf
  rw [energy_exhaustion h hc hf p]
  have he (n : ℕ) := scales_rigidity ha (energy_nonneg h hc hf p) (energy_monotone h hc hf p)
    (coarse_estimate h hc hf p) (tail_estimate h hc hf p) (Nat.cast_nonneg n)
  simp [he]

end
end Plane283476

/-! Sharp area growth from a weighted incidence estimate on finite windows. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def incidenceExcess (A m : ℝ → ℝ) (r : ℝ) :=
  2/r^3 * (m r ^ 2 + 16*π*A r) - 16*π/r^2 * m r

def IncidenceEstimate (A m : ℝ → ℝ) :=
  ∀ a R : ℝ, 0 < a → a < R →
    IntervalIntegrable (incidenceExcess A m) volume a R ∧
    (∫ r in a..R, incidenceExcess A m r) +
      (m R ^ 2 + 16*π*A R)/R^2 ≤ 16*π*m R/R

lemma incidence_square (A m : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    incidenceExcess A m r =
    2/r^3 * (m r - 4*π*r)^2 + 32*π/r^3 * (A r - π*r^2) := by
  unfold incidenceExcess
  field_simp
  ring

lemma incidence_lower (A m : ℝ → ℝ) {ε r : ℝ} (hr : 0 < r)
    (he : (π+ε)*r^2 ≤ A r) : (32*π*ε)*r⁻¹ ≤ incidenceExcess A m r := by
  rw [incidence_square A m hr]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hh : ε*r^2 ≤ A r - π*r^2 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 32*π/r^3))
  exact le_of_eq (by field_simp)

lemma incidence_endpoint {A m R : ℝ} (hR : 0 < R) (ha : 0 ≤ A) :
    16*π*m/R - (m^2 + 16*π*A)/R^2 ≤ 64*π^2 := by
  field_simp
  linarith only [sq_nonneg (m - 8*π*R),mul_nonneg pi_pos.le ha]

theorem incidence_area_scales {A m : ℝ → ℝ} (hn : ∀ r, 0 ≤ A r)
    (hi : IncidenceEstimate A m) : AreaScales A := by
  intro ε he M
  by_contra! hb
  let a := max 1 (M+1)
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm : M < a := (lt_add_one M).trans_le (le_max_right _ _)
  let R := a * exp (3*π/ε)
  have hr : a < R := lt_mul_of_one_lt_right ha (one_lt_exp_iff.mpr (by positivity))
  have hp := ha.trans hr
  obtain ⟨hj,hu⟩ := hi a R ha hr
  have hc : ContinuousOn (fun r : ℝ => (32*π*ε)*r⁻¹) (uIcc a R) := by
    rw [uIcc_of_le hr.le]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun r hr => (ha.trans_le hr.1).ne')
  have hl := intervalIntegral.integral_mono_on hr.le hc.intervalIntegrable hj
    (fun r hs => incidence_lower A m (ha.trans_le hs.1) (hb r (hm.trans_le hs.1)).le)
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha hp] at hl
  have hlog : log (R/a) = 3*π/ε := by
    rw [show R/a = exp (3*π/ε) by unfold R; field_simp,log_exp]
  rw [hlog,show 32*π*ε*(3*π/ε) = 96*π^2 by field_simp; ring] at hl
  linarith only [hl,hu,incidence_endpoint (m := m R) hp (hn R),sq_pos_of_pos pi_pos]

def radialCost (c s : ℝ) := 1 / (max c s)^2

lemma calibration_square {q v z : ℝ} (hz : z ≤ 1 - q^2) :
    1 - v^2 + z ≤ 2 * (1 - q*v) := by
  linarith only [hz,sq_nonneg (v-q)]

def calibrationSlope (c s : ℝ) :=
  sqrt (1 - c^2 / (max c s)^2)

lemma calibration_identity {c : ℝ} (hc : 0 < c) (s : ℝ) :
    c^2 * radialCost c s = 1 - calibrationSlope c s ^ 2 := by
  have hp : 0 < max c s := hc.trans_le (le_max_left _ _)
  have hq : c^2 / (max c s)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hc.le (le_max_left _ _) _)
  rw [calibrationSlope,sq_sqrt (sub_nonneg.mpr hq),radialCost]
  ring

lemma calibration_clamp {a b s : ℝ} (hs : b ≤ s) :
    radialCost a s = radialCost (max a b) s := by
  rw [radialCost,radialCost,max_assoc,max_eq_right hs]

lemma calibration_bound {a b s : ℝ} (ha : 0 < a) (hs : b ≤ s) (v : ℝ) :
    (1 - v^2)/(max a b)^2 + radialCost a s ≤
      2 * (1 - calibrationSlope (max a b) s * v)/(max a b)^2 := by
  have hp : 0 < max a b := ha.trans_le (le_max_left _ _)
  have hh := calibration_square (v := v) (calibration_identity hp s).le
  rw [calibration_clamp (a := a) hs]
  field_simp
  linarith

lemma calibration_endpoints {c T u v Fu Fv : ℝ} (hs : 2*T ≤ u+v)
    (hu : u-π*c/2 ≤ Fu) (hv : v-π*c/2 ≤ Fv) :
    4*T - 2*Fu - 2*Fv ≤ 2*π*c := by
  linarith

end
end Plane283476

/-! Radial comparison primitive and the conditional rigidity criterion. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def calibration (c s : ℝ) := ∫ t in c..s, calibrationSlope c t

lemma slope_continuous {c : ℝ} (hc : 0 < c) : Continuous (calibrationSlope c) := by
  have hp (s : ℝ) : max c s ≠ 0 := (hc.trans_le (le_max_left _ _)).ne'
  exact (continuous_const.sub (continuous_const.div
    ((continuous_const.max continuous_id).pow 2) (fun s => pow_ne_zero _ (hp s)))).sqrt

lemma calibration_deriv {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (calibration c) (calibrationSlope c s) s := by
  have hq := slope_continuous hc
  exact intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

lemma calibration_zero {c s : ℝ} (hc : 0 < c) (hs : s ≤ c) : calibration c s = 0 := by
  unfold calibration
  have hh : EqOn (calibrationSlope c) (fun _ => (0 : ℝ)) (uIcc c s) := by
    rw [uIcc_comm,uIcc_of_le hs]
    intro t ht
    simp [calibrationSlope,max_eq_left ht.2,hc.ne']
  rw [intervalIntegral.integral_congr hh]
  simp

def modelPrimitive (c s : ℝ) :=
  s * sqrt (1-(c/s)^2) + c * arcsin (c/s)

lemma model_deriv {c s : ℝ} (hc : 0 < c) (hs : c < s) :
    HasDerivAt (modelPrimitive c) (calibrationSlope c s) s := by
  have hp := hc.trans hs
  have h₀ : 0 < c/s := div_pos hc hp
  have h₁ : c/s < 1 := (div_lt_one hp).mpr hs
  have h₂ : 0 < 1-(c/s)^2 := by nlinarith
  have hd := (hasDerivAt_const s c).div (hasDerivAt_id' s) hp.ne'
  have ha := (hasDerivAt_arcsin (by linarith : c/s ≠ -1) h₁.ne).comp s hd
  have hb := ((hd.pow 2).const_sub 1).sqrt h₂.ne'
  unfold modelPrimitive
  convert! ((hasDerivAt_id' s).mul hb).add (ha.const_mul c) using 1
  simp only [calibrationSlope,max_eq_right hs.le,← div_pow,Pi.pow_apply,Pi.div_apply]
  have hn := (sqrt_pos.mpr h₂).ne'
  generalize sqrt (1 - (c / s)^2) = z at hn ⊢
  norm_num
  field_simp
  ring

lemma calibration_formula {c s : ℝ} (hc : 0 < c) (hs : c ≤ s) :
    calibration c s = modelPrimitive c s - c*(π/2) := by
  have hd : ContinuousOn (fun x => c/x) (Icc c s) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hc.trans_le hx.1).ne')
  have hm : ContinuousOn (modelPrimitive c) (Icc c s) :=
    (continuousOn_id.mul (continuousOn_const.sub (hd.pow 2)).sqrt).add
      (continuousOn_const.mul (continuous_arcsin.comp_continuousOn hd))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hm
    (fun _ hx => model_deriv hc hx.1) ((slope_continuous hc).intervalIntegrable _ _)
  have hz : modelPrimitive c c = c*(π/2) := by simp [modelPrimitive,hc.ne']
  rw [hz] at he
  exact he

lemma calibration_lower {c : ℝ} (hc : 0 < c) (s : ℝ) :
    s - π*c/2 ≤ calibration c s := by
  by_cases hs : s ≤ c
  · rw [calibration_zero hc hs]
    nlinarith [pi_gt_three]
  have hh := le_of_not_ge hs
  have hp := hc.trans_le hh
  have hx : 0 ≤ c/s := (div_pos hc hp).le
  have hy : c/s ≤ 1 := (div_le_one hp).mpr hh
  have ha : c/s ≤ arcsin (c/s) := by
    have ht := sin_le (arcsin_nonneg.mpr hx)
    rwa [sin_arcsin (by linarith : -1 ≤ c/s) hy] at ht
  have hb : 1-(c/s)^2 ≤ sqrt (1-(c/s)^2) := by
    have hz : 0 ≤ 1-(c/s)^2 := by nlinarith
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hz]
    nlinarith [mul_nonneg hz (sq_nonneg (c/s))]
  rw [calibration_formula hc hh,modelPrimitive]
  have ht : s*(1-(c/s)^2) + c*(c/s) = s := by field_simp; ring
  linarith only [ht,mul_le_mul_of_nonneg_left ha hc.le,mul_le_mul_of_nonneg_left hb hp.le]

lemma calibration_segment {a b x y : ℝ} (ha : 0 < a) (hxy : x ≤ y)
    {d v : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (v t) t) (hv : Continuous v)
    (hb : ∀ t, b ≤ d t) :
    (∫ t in x..y, (1-v t ^ 2)/(max a b)^2 + radialCost a (d t)) ≤
      2 * (y-x - (calibration (max a b) (d y) - calibration (max a b) (d x))) / (max a b)^2 := by
  let c := max a b
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let G := fun t => 2 * (t - calibration c (d t)) / c^2
  have hG (t) : HasDerivAt G (2 * (1 - calibrationSlope c (d t) * v t)/c^2) t :=
    (((hasDerivAt_id' t).sub ((calibration_deriv hc (d t)).comp t (hd t))).const_mul 2).div_const _
  have cm : Continuous (fun t => radialCost a (d t)) :=
    continuous_const.div ((continuous_const.max cd).pow 2)
      (fun t => pow_ne_zero _ (ha.trans_le (le_max_left _ _)).ne')
  have c₁ : Continuous (fun t => (1-v t ^ 2)/c^2 + radialCost a (d t)) := ((continuous_const.sub (hv.pow 2)).div_const (c^2)).add cm
  have c₂ : Continuous (fun t => 2 * (1 - calibrationSlope c (d t) * v t)/c^2) :=
    (continuous_const.mul (continuous_const.sub (((slope_continuous hc).comp cd).mul hv))).div_const _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (c₂.intervalIntegrable x y)
  refine (intervalIntegral.integral_mono_on hxy (c₁.intervalIntegrable _ _)
    (c₂.intervalIntegrable _ _) (fun t _ => calibration_bound ha (hb t) _)).trans ?_
  rw [he]
  unfold G c
  exact le_of_eq (by ring)

theorem euclidean_of_incidence (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g)
    (hf : FifthPostulate g) (p : V) {m : ℝ → ℝ}
    (hi : IncidenceEstimate (ballArea h hc hf p) m) : IsEuclideanPlane g := by
  apply bangert_emmerich h hc hf p
  apply incidence_area_scales _ hi
  intro r
  rw [area_real]
  exact measureReal_nonneg

end
end Plane283476

/-! Measurable families of lines meeting closed balls and finiteness of their transverse mass. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def orbitRadius (p : V) (x : Phase) := ⨅ t : ℝ, geoDist h hc hf p (ray hc x t)

lemma orbitRadius_nonneg (p : V) (x : Phase) : 0 ≤ orbitRadius h hc hf p x :=
  le_ciInf fun _ => sqrt_nonneg _

lemma orbitRadius_le (p : V) (x : Phase) (t : ℝ) :
    orbitRadius h hc hf p x ≤ geoDist h hc hf p (ray hc x t) :=
  ciInf_le (show BddBelow (range fun t => geoDist h hc hf p (ray hc x t)) from
    ⟨0,by rintro _ ⟨_,rfl⟩; exact sqrt_nonneg _⟩) t

lemma orbitRadius_measurable (p : V) : Measurable (orbitRadius h hc hf p) := by
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_ciInf (f := fun t x => geoDist h hc hf p (ray hc x t))
  · intro x
    exact ⟨0,by rintro _ ⟨_,rfl⟩; exact sqrt_nonneg _⟩
  intro t
  exact ((distance_continuous h hc hf p).comp
    ((flow_continuous h hc).comp (continuous_id.prodMk continuous_const)).fst).upperSemicontinuous

lemma orbitRadius_shift (p : V) (x : Phase) (s : ℝ) :
    orbitRadius h hc hf p (flow hc x s) = orbitRadius h hc hf p x := by
  apply le_antisymm
  · apply le_ciInf
    intro t
    have he := orbitRadius_le h hc hf p (flow hc x s) (t-s)
    simpa only [ray,← flow_add h,add_sub_cancel] using he
  · apply le_ciInf
    intro t
    simpa only [ray,flow_add h] using orbitRadius_le h hc hf p x (s+t)

lemma orbit_minimum (p : V) {x : Phase} (hx : x.2 ≠ 0) :
    ∃ t, geoDist h hc hf p (ray hc x t) = orbitRadius h hc hf p x := by
  let d := fun s => geoDist h hc hf p (ray hc x s)
  have hg := ray_complete hc hx
  have cd : Continuous d := (distance_continuous h hc hf p).comp hg.1.1.continuous
  have ck := (geodesic_proper h hc hf hg).isCompact_preimage (ball_compact h hc hf p (d 0))
  obtain ⟨t,ht,hm⟩ := ck.exists_isMinOn ⟨0,show d 0 ≤ d 0 from le_rfl⟩ cd.continuousOn
  refine ⟨t,le_antisymm (le_ciInf fun s => ?_) (orbitRadius_le h hc hf p x t)⟩
  by_cases hs : d s ≤ d 0
  · exact hm hs
  · exact le_trans (show d t ≤ d 0 from ht) (le_of_not_ge hs)

def ballLines (p : V) (r : ℝ) := {x | orbitRadius h hc hf p x ≤ r}

lemma ballLines_measurable (p : V) (r : ℝ) : MeasurableSet (ballLines h hc hf p r) :=
  measurableSet_le (orbitRadius_measurable h hc hf p) measurable_const

lemma ballLines_shift (p : V) (r : ℝ) (x : Phase) (s : ℝ) :
    flow hc x s ∈ ballLines h hc hf p r ↔ x ∈ ballLines h hc hf p r := by
  simp only [ballLines,mem_ofPred_eq,orbitRadius_shift]

lemma ballLines_window (p : V) (r : ℝ) {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1)
    (hh : x ∈ ballLines h hc hf p r) :
    1 ≤ travel hc ((Prod.fst ⁻¹' geoBall h hc hf p (r+1)).indicator 1) x := by
  have hn : x.2 ≠ 0 := by intro he; simp [he,pairing] at hx
  obtain ⟨t,ht⟩ := orbit_minimum h hc hf p hn
  obtain ⟨hg,hu⟩ := unit_geodesic h hc hx
  have hm : Icc t (t+1) ⊆ (fun s => (flow hc x s).1) ⁻¹' geoBall h hc hf p (r+1) := by
    intro s hs
    have he := radial_increase h hc hf p hg.1 hu hs.1
    change geoDist h hc hf p (ray hc x s) ≤ r + 1
    change orbitRadius h hc hf p x ≤ r at hh
    linarith [hs.2]
  have he : (∫⁻ s, (Icc t (t+1)).indicator (1 : ℝ → ℝ≥0∞) s) = 1 := by
    rw [lintegral_indicator_one measurableSet_Icc,Real.volume_Icc]
    simp
  rw [← he,travel]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Icc t (t+1)
  · have hy : flow hc x s ∈ Prod.fst ⁻¹' geoBall h hc hf p (r+1) := hm hs
    simp [hs,hy]
  · simp [hs]

variable {γ : ℝ → V}

lemma ballLines_finite (p : V) (r : ℝ) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) :
    transverse h hc γ (ballLines h hc hf p r) < ∞ := by
  let B := geoBall h hc hf p (r+1)
  have mb := ball_measurable h hc hf p (r+1)
  have mf : Measurable ((Prod.fst ⁻¹' B).indicator (1 : Phase → ℝ≥0∞)) :=
    measurable_const.indicator (measurable_fst mb)
  have hd := transverse_disintegration h hc hf hg hu mf
  rw [lintegral_indicator_one (measurable_fst mb),← Measure.map_apply measurable_fst mb,
    base_projection,Measure.smul_apply] at hd
  have ht : (∫⁻ x, travel hc ((Prod.fst ⁻¹' B).indicator 1) x ∂transverse h hc γ) < ∞ := by
    rw [← hd]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (area_finite h hc hf p (r+1))
  rw [← lintegral_indicator_one (ballLines_measurable h hc hf p r)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ht
  have ha : transverse h hc γ ≪ liouville h := withDensity_absolutelyContinuous _ _
  filter_upwards [ha.ae_le (liouville_unit h)] with x hx
  by_cases hh : x ∈ ballLines h hc hf p r
  · rw [indicator_of_mem hh]
    exact ballLines_window h hc hf p r hx hh
  · rw [indicator_of_notMem hh]
    exact bot_le

def lineMass (p : V) (γ : ℝ → V) (r : ℝ) :=
  (transverse h hc γ).real (ballLines h hc hf p r)

lemma lineMass_mono (p : V) (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1) :
    Monotone (lineMass h hc hf p γ) := by
  intro a b hab
  apply ENNReal.toReal_mono (ballLines_finite h hc hf p b hg hu).ne
  exact measure_mono fun _ hx => le_trans hx hab

lemma mass_of_section (p : V) (r : ℝ) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) {σ : ℝ → V} (hs : IsCompleteGeodesic g σ)
    (hv : ∀ s, energy g σ s = 1) :
    ENNReal.ofReal (lineMass h hc hf p γ r) =
      ∫⁻ s : ℝ, ∫⁻ θ in angles, ENNReal.ofReal |sin θ| *
        (ballLines h hc hf p r).indicator 1 (crossingState h hv s θ) := by
  let H := ballLines h hc hf p r
  let F : Phase → ℝ≥0∞ := H.indicator 1
  have hm := ballLines_measurable h hc hf p r
  have mf : Measurable F := measurable_const.indicator hm
  have hi (x t) : F (flow hc x t) = F x := by
    have he : flow hc x t ∈ H ↔ x ∈ H := ballLines_shift h hc hf p r x t
    by_cases hx : x ∈ H
    · simp [F,hx,he.mpr hx]
    · simp [F,hx,mt he.mp hx]
  rw [lineMass,Measure.real,ENNReal.ofReal_toReal (ballLines_finite h hc hf p r hg hu).ne,
    ← lintegral_indicator_one hm,section_independent h hc hf hg hu hs mf hi]
  exact transverse_angles h hc hf hs hv mf hi

end
end Plane283476

/-! Ordered pair counts as a fiber integral of the sine kernel. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def fiberMean (p : V) (f : V → ℝ≥0∞) :=
  ∫⁻ v, ENNReal.ofReal (areaFactor h p) *
      (radialWeight g (p,v) * f (unitState g (p,v)).2)

lemma fiber_angles (p : V) {a b : ℝ} (hu : a^2+b^2 = 1) {f : V → ℝ≥0∞} (mf : Measurable f) :
    fiberMean h p f = ∫⁻ θ in angles, f (heading h p hu θ) := disk_angles h p hu f mf

lemma liouville_fiber {f : Phase → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, f x ∂liouville h) = ∫⁻ p : V, ENNReal.ofReal (areaFactor h p) *
      fiberMean h p (fun v => f (p,v)) := by
  rw [liouville_angles h mf]
  apply lintegral_congr
  intro p
  rw [fiber_angles h p standardAxis (show Measurable (fun v => f (p,v)) from
    mf.comp (measurable_const.prodMk measurable_id))]

def crossingRate (H : Set Phase) (x : Phase) :=
  fiberMean h x.1 (fun v => crossingCost h x.1 x.2 v * H.indicator 1 (x.1,v))

lemma rate_measurable {H : Set Phase} (mh : MeasurableSet H) :
    Measurable (crossingRate h H) := by
  let Y := fun z : Phase × V => (z.1.1,z.2)
  let Z := fun z => unitState g (Y z)
  have my : Measurable Y := measurable_fst.fst.prodMk measurable_snd
  have mz : Measurable Z := (unit_measurable h).comp my
  have ma : Measurable (fun z : Phase × V => areaFactor h z.1.1) :=
    (areaFactor_continuous h).measurable.comp measurable_fst.fst
  have md : Measurable (fun z : Phase × V => detV z.1.2 (Z z).2) :=
    (((measurable_pi_apply 0).comp measurable_fst.snd).mul
      ((measurable_pi_apply 1).comp mz.snd)).sub
    (((measurable_pi_apply 1).comp measurable_fst.snd).mul
      ((measurable_pi_apply 0).comp mz.snd))
  have mi : Measurable (H.indicator (1 : Phase → ℝ≥0∞)) := measurable_const.indicator mh
  unfold crossingRate fiberMean
  apply Measurable.lintegral_prod_right
  exact ma.ennreal_ofReal.mul (((radial_measurable h).comp my).mul
    ((ma.mul md).abs.ennreal_ofReal.mul (mi.comp mz)))

lemma rate_angles {H : Set Phase} (mh : MeasurableSet H)
    {σ : ℝ → V} (hv : ∀ s, energy g σ s = 1) (s : ℝ) :
    crossingRate h H (state σ s) = ∫⁻ θ in angles, ENNReal.ofReal |sin θ| *
      H.indicator 1 (crossingState h hv s θ) := by
  let F := fun v => crossingCost h (σ s) (deriv σ s) v * H.indicator 1 (σ s,v)
  have mm : Measurable F := (crossingCost_measurable h _ _).mul
    ((measurable_const.indicator mh).comp (measurable_const.prodMk measurable_id))
  refine (fiber_angles h (σ s) (axes_unit h (p := σ s) (u := deriv σ s) (hv s)) mm).trans ?_
  apply lintegral_congr
  intro θ
  rw [← crossingState_det h hv s θ]
  rfl

variable {γ : ℝ → V}

lemma integrated_rate (p : V) (r : ℝ) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1) :
    travel hc (crossingRate h (ballLines h hc hf p r)) x =
      ENNReal.ofReal (lineMass h hc hf p γ r) := by
  obtain ⟨hs,hv⟩ := unit_geodesic h hc hx
  rw [mass_of_section h hc hf p r hg hu hs hv]
  exact lintegral_congr fun s => rate_angles h (ballLines_measurable h hc hf p r) hv s

theorem pair_integral (p : V) (r : ℝ) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) :
    ENNReal.ofReal (lineMass h hc hf p γ r) ^ 2 =
      ∫⁻ x, (ballLines h hc hf p r).indicator 1 x *
        crossingRate h (ballLines h hc hf p r) x ∂liouville h := by
  let H := ballLines h hc hf p r
  let F := H.indicator (1 : Phase → ℝ≥0∞)
  have mh := ballLines_measurable h hc hf p r
  have mf : Measurable F := measurable_const.indicator mh
  have hi (x t) : F (flow hc x t) = F x := by
    have he : flow hc x t ∈ H ↔ x ∈ H := ballLines_shift h hc hf p r x t
    by_cases hx : x ∈ H
    · simp [F,hx,he.mpr hx]
    · simp [F,hx,mt he.mp hx]
  let m := ENNReal.ofReal (lineMass h hc hf p γ r)
  have mm : m = ∫⁻ x, F x ∂transverse h hc γ := by
    rw [lintegral_indicator_one mh]
    exact ENNReal.ofReal_toReal (ballLines_finite h hc hf p r hg hu).ne
  have me : Measurable (fun x => F x * crossingRate h H x) :=
    mf.mul (rate_measurable h mh)
  change m^2 = _
  rw [transverse_disintegration h hc hf hg hu me,sq]
  conv_lhs => lhs; rw [mm]
  rw [← lintegral_mul_const m mf]
  have ha : transverse h hc γ ≪ liouville h := withDensity_absolutelyContinuous _ _
  apply lintegral_congr_ae
  filter_upwards [ha.ae_le (liouville_unit h)] with x hx
  have hr : travel hc (crossingRate h H) x = m := integrated_rate h hc hf p r hg hu hx
  rw [← hr]
  simp only [travel,hi]
  exact (lintegral_const_mul _ (show Measurable (fun t => crossingRate h H (flow hc x t))
    from (rate_measurable h mh).comp ((flow_continuous h hc).measurable.comp
      (measurable_const.prodMk measurable_id)))).symm

lemma cost_angles (p : V) {a b : ℝ} (hu : a^2+b^2 = 1) (θ φ : ℝ) :
    crossingCost h p (heading h p hu θ) (heading h p hu φ) =
      ENNReal.ofReal |sin (φ-θ)| := by
  have he := detV_map (axes h p a b) (heading h p hu θ) (heading h p hu φ)
  rw [axes_heading,axes_heading,axes_det h p hu] at he
  rw [crossingCost,← he,sin_sub]
  simp [detV,mul_comm]

theorem pair_fiber (p : V) (r : ℝ) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) :
    ENNReal.ofReal (lineMass h hc hf p γ r) ^ 2 =
      ∫⁻ y : V, ENNReal.ofReal (areaFactor h y) * fiberMean h y
        (fun v => (ballLines h hc hf p r).indicator 1 (y,v) *
          crossingRate h (ballLines h hc hf p r) (y,v)) := by
  rw [pair_integral h hc hf p r hg hu]
  apply liouville_fiber
  have hm := ballLines_measurable h hc hf p r
  exact (measurable_const.indicator hm).mul (rate_measurable h hm)

end
end Plane283476

/-! A sharp angular cap integral by reflection and change of variables. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def shallow (θ φ : ℝ) := |sin φ| ≤ |sin θ|

def capKernel (θ φ : ℝ) := {t | shallow θ t}.indicator
  (fun t => ENNReal.ofReal |sin (t-θ)|) φ

lemma cap_measurable (θ : ℝ) : Measurable (capKernel θ) :=
  (continuous_sin.comp (continuous_id.sub continuous_const)).abs.measurable.ennreal_ofReal.indicator
    (measurableSet_le continuous_sin.abs.measurable measurable_const)

lemma shallow_compare {θ φ : ℝ} (h : shallow θ φ) :
    |sin (φ-θ)| + |sin (-φ-θ)| = 2 * |sin θ| * |cos φ| := by
  have he : |sin φ * cos θ| ≤ |cos φ * sin θ| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs,mul_pow,mul_pow,cos_sq',cos_sq']
    have hh := pow_le_pow_left₀ (abs_nonneg _) (show |sin φ| ≤ |sin θ| from h) 2
    rw [sq_abs,sq_abs] at hh
    linarith
  rw [sin_sub,sin_sub,sin_neg,cos_neg,neg_mul,mul_assoc,mul_comm |sin θ|,← abs_mul]
  rcases le_total 0 (cos φ * sin θ) with hb|hb
  · rw [abs_of_nonneg hb] at he ⊢
    obtain ⟨ha,hc⟩ := abs_le.mp he
    rw [abs_of_nonpos (by linarith : sin φ * cos θ - cos φ * sin θ ≤ 0),
      abs_of_nonpos (by linarith : -(sin φ * cos θ) - cos φ * sin θ ≤ 0)]
    ring
  · rw [abs_of_nonpos hb] at he ⊢
    obtain ⟨ha,hc⟩ := abs_le.mp he
    rw [abs_of_nonneg (by linarith : 0 ≤ sin φ * cos θ - cos φ * sin θ),
      abs_of_nonneg (by linarith : 0 ≤ -(sin φ * cos θ) - cos φ * sin θ)]
    ring

lemma reflect_interval (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc (-π) 0, f t) = ∫⁻ t in Icc (0 : ℝ) π, f (-t) := by
  have he : (fun t : ℝ => -t) '' Icc 0 π = Icc (-π) 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨neg_le_neg hy.2,neg_nonpos.mpr hy.1⟩
    · intro hx
      exact ⟨-x,⟨neg_nonneg.mpr hx.2,by linarith [hx.1]⟩,neg_neg _⟩
  rw [← he,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun t _ => (hasDerivAt_neg' t).hasDerivWithinAt) neg_injective.injOn]
  simp

lemma cap_half (θ : ℝ) {S : Set ℝ} (hs : MeasurableSet S) (hi : InjOn sin S)
    (hp : S ⊆ Icc (0 : ℝ) π) :
    (∫⁻ t in S, capKernel θ t + capKernel θ (-t)) ≤
      ENNReal.ofReal (2 * |sin θ|) * ENNReal.ofReal |sin θ| := by
  let U := S ∩ {t | shallow θ t}
  have hm : MeasurableSet U := hs.inter
    (measurableSet_le continuous_sin.abs.measurable measurable_const)
  have hu : sin '' U ⊆ Icc 0 |sin θ| := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨sin_nonneg_of_mem_Icc (hp hx.1),(le_abs_self _).trans hx.2⟩
  have hv : (∫⁻ t in U, ENNReal.ofReal |cos t|) ≤ ENNReal.ofReal |sin θ| := by
    have he := lintegral_image_eq_lintegral_abs_deriv_mul hm
      (fun t _ => (hasDerivAt_sin t).hasDerivWithinAt) (hi.mono inter_subset_left) (fun _ => 1)
    simp only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] at he
    rw [← he]
    simpa using (measure_mono hu (μ := volume))
  refine le_trans ?_ (mul_le_mul_right hv _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hw : U = {t | shallow θ t} ∩ S := inter_comm _ _
  have ms : MeasurableSet {t | shallow θ t} :=
    measurableSet_le continuous_sin.abs.measurable measurable_const
  rw [hw,← Measure.restrict_restrict ms,← lintegral_indicator ms]
  apply le_of_eq
  apply lintegral_congr
  intro t
  have hn : shallow θ (-t) ↔ shallow θ t := by simp [shallow]
  by_cases ht : shallow θ t
  · simp only [capKernel,indicator_of_mem (show t ∈ {u | shallow θ u} from ht),
      indicator_of_mem (show -t ∈ {u | shallow θ u} from hn.mpr ht)]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),shallow_compare ht,
      ENNReal.ofReal_mul (by positivity)]
  · simp [capKernel,indicator,hn,ht]

theorem cap_bound (θ : ℝ) :
    (∫⁻ φ in angles, capKernel θ φ) ≤ ENNReal.ofReal (4 * sin θ ^ 2) := by
  have hp := pi_pos.le
  have h₁ : Icc (0 : ℝ) (π/2) ⊆ Icc 0 π := Icc_subset_Icc le_rfl (by linarith)
  have h₂ : Icc (π/2) π ⊆ Icc 0 π := Icc_subset_Icc (by linarith) le_rfl
  have hi : InjOn sin (Icc (π/2) π) := by
    intro x hx y hy hxy
    have hh : sin (π-x) = sin (π-y) := by rw [sin_pi_sub,sin_pi_sub,hxy]
    have hm {t : ℝ} (ht : t ∈ Icc (π/2) π) : π-t ∈ Icc (-(π/2)) (π/2) :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    linarith only [injOn_sin (hm hx) (hm hy) hh]
  have he : angles ⊆ Icc (-π) 0 ∪ Icc 0 π := by
    rw [Icc_union_Icc_eq_Icc (by linarith) hp]
    exact Ioo_subset_Icc_self
  refine (lintegral_mono_set he).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [reflect_interval,add_comm,← lintegral_add_left (cap_measurable θ),
    ← Icc_union_Icc_eq_Icc (by linarith : 0 ≤ π/2) (by linarith : π/2 ≤ π)]
  have hl := cap_half θ measurableSet_Icc
    (injOn_sin.mono (Icc_subset_Icc (by linarith) le_rfl)) h₁
  refine (lintegral_union_le _ _ _).trans ((add_le_add hl
    (cap_half θ measurableSet_Icc hi h₂)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_abs (sin θ)]

lemma cap_joint : Measurable (fun z : ℝ × ℝ => capKernel z.1 z.2) := by
  let S := {z : ℝ × ℝ | shallow z.1 z.2}
  have hs : MeasurableSet S := measurableSet_le
    (continuous_sin.abs.comp continuous_snd).measurable
    (continuous_sin.abs.comp continuous_fst).measurable
  have mm := ((continuous_sin.comp (continuous_snd.sub continuous_fst)).abs.measurable.ennreal_ofReal).indicator hs
  change Measurable (fun z : ℝ × ℝ => capKernel z.1 z.2)
  convert! mm using 1

lemma angular_majorant (I : ℝ → ℝ≥0∞) (hi : ∀ θ, I θ ≤ 1) (θ φ : ℝ) :
    I θ * (ENNReal.ofReal |sin (φ-θ)| * I φ) ≤
      I θ * capKernel θ φ + I φ * capKernel φ θ := by
  rcases le_total |sin φ| |sin θ| with hh|hh
  · have ha : φ ∈ {t | shallow θ t} := hh
    refine le_add_right ?_
    rw [capKernel,indicator_of_mem ha]
    exact mul_le_mul_right (mul_le_of_le_one_right' (hi φ)) _
  · have ha : θ ∈ {t | shallow φ t} := hh
    refine le_add_left ?_
    rw [capKernel,indicator_of_mem ha,show |sin (θ-φ)| = |sin (φ-θ)| by
      rw [← neg_sub φ θ,sin_neg,abs_neg],mul_comm (ENNReal.ofReal _) (I φ)]
    exact mul_le_of_le_one_left' (hi θ)

lemma angular_pair_bound {I : ℝ → ℝ≥0∞} (mi : Measurable I) (hi : ∀ θ, I θ ≤ 1) :
    (∫⁻ θ in angles, I θ * ∫⁻ φ in angles, ENNReal.ofReal |sin (φ-θ)| * I φ) ≤
      8 * ∫⁻ θ in angles, I θ * ENNReal.ofReal (sin θ ^ 2) := by
  let F := fun θ φ => I θ * capKernel θ φ
  have mf : Measurable (Function.uncurry F) := (mi.comp measurable_fst).mul cap_joint
  have mr : Measurable (Function.uncurry (fun θ φ => F φ θ)) := mf.comp measurable_swap
  have mm : Measurable (fun θ => ∫⁻ φ in angles, F θ φ) := mf.lintegral_prod_right
  have hd : (∫⁻ θ in angles, ∫⁻ φ in angles, F θ φ) ≤
      4 * ∫⁻ θ in angles, I θ * ENNReal.ofReal (sin θ ^ 2) := by
    rw [← lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ∞)]
    apply lintegral_mono
    intro θ
    unfold F
    dsimp only
    rw [lintegral_const_mul _ (cap_measurable θ)]
    refine (mul_le_mul_right (cap_bound θ) _).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
    exact le_of_eq (by ring)
  calc
    _ ≤ ∫⁻ θ in angles, ∫⁻ φ in angles, F θ φ + F φ θ := by
      apply lintegral_mono
      intro θ
      dsimp only
      rw [← lintegral_const_mul _ (show Measurable (fun φ => ENNReal.ofReal |sin (φ-θ)| * I φ) from
        (continuous_sin.comp (continuous_id.sub continuous_const)).abs.measurable.ennreal_ofReal.mul mi)]
      exact lintegral_mono (angular_majorant I hi θ)
    _ = (∫⁻ θ in angles, ∫⁻ φ in angles, F θ φ) +
        (∫⁻ θ in angles, ∫⁻ φ in angles, F φ θ) := by
      rw [← lintegral_add_left mm]
      apply lintegral_congr
      intro θ
      exact lintegral_add_left (show Measurable (F θ) from
        measurable_const.mul (cap_measurable θ)) _
    _ ≤ _ := by
      rw [lintegral_lintegral_swap mr.aemeasurable]
      exact (add_le_add hd hd).trans (le_of_eq (by ring))


end
end Plane283476

/-! The sharp angular incidence inequality for arbitrary measurable unit vector fields. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def angularLoss (X : V → V) (x : Phase) :=
  ENNReal.ofReal (1 - pairing g x.1 (X x.1) x.2 ^ 2)

include h in
lemma loss_measurable {X : V → V} (mx : Measurable X) :
    Measurable (angularLoss (g := g) X) := by
  have mm : Measurable (fun z : Phase => (z.1,X z.1)) :=
    measurable_fst.prodMk (mx.comp measurable_fst)
  have ma := (smooth_readForm (frame h).ha).continuous.measurable
  have mb := (smooth_readForm (frame h).hb).continuous.measurable
  unfold angularLoss
  simp only [(frame h).gram_all]
  exact (measurable_const.sub ((((ma.comp mm).mul ma).add
    ((mb.comp mm).mul mb)).pow_const _)).ennreal_ofReal

lemma loss_angle {X : V → V} (hx : ∀ p, pairing g p (X p) (X p) = 1) (p : V) (θ : ℝ) :
    angularLoss (g := g) X (p,heading h p (axes_unit h (hx p)) θ) =
      ENNReal.ofReal (sin θ ^ 2) := by
  have he : pairing g p (X p) (heading h p (axes_unit h (hx p)) θ) = cos θ := by
    rw [(frame h).gram_all]
    exact congrFun (axes_heading h p (axes_unit h (hx p)) θ) 0
  simp only [angularLoss,he,cos_sq',sub_sub_cancel]

lemma fiber_pair_bound {H : Set Phase} (mh : MeasurableSet H)
    {X : V → V} (mx : Measurable X) (hx : ∀ p, pairing g p (X p) (X p) = 1) (p : V) :
    fiberMean h p (fun v => H.indicator 1 (p,v) * crossingRate h H (p,v)) ≤
      8 * fiberMean h p (fun v => H.indicator 1 (p,v) * angularLoss (g := g) X (p,v)) := by
  have hu := axes_unit h (hx p)
  let I := fun θ => H.indicator (1 : Phase → ℝ≥0∞) (p,heading h p hu θ)
  have mi : Measurable (H.indicator (1 : Phase → ℝ≥0∞)) := measurable_const.indicator mh
  have mm : Measurable I := mi.comp (measurable_const.prodMk (heading_continuous h p hu).measurable)
  have hi (θ) : I θ ≤ 1 := by
    unfold I
    by_cases ht : (p,heading h p hu θ) ∈ H <;> simp [ht]
  have mp : Measurable (fun v : V => (p,v)) := measurable_const.prodMk measurable_id
  rw [fiber_angles h p hu (show Measurable (fun v => H.indicator 1 (p,v) * crossingRate h H (p,v))
    from (mi.comp mp).mul ((rate_measurable h mh).comp mp)),fiber_angles h p hu
    (show Measurable (fun v => H.indicator 1 (p,v) * angularLoss (g := g) X (p,v)) from
      (mi.comp mp).mul ((loss_measurable h mx).comp mp))]
  have he (θ) : crossingRate h H (p,heading h p hu θ) =
      ∫⁻ φ in angles, ENNReal.ofReal |sin (φ-θ)| * I φ := by
    let G := fun v => crossingCost h p (heading h p hu θ) v * H.indicator 1 (p,v)
    have mg : Measurable G := (crossingCost_measurable h _ _).mul (mi.comp mp)
    refine (fiber_angles h p hu mg).trans (lintegral_congr fun φ => ?_)
    unfold G
    rw [cost_angles]
  simp_rw [he,loss_angle h hx p]
  exact angular_pair_bound mm hi

theorem sharp_incidence (p : V) (r : ℝ) {γ : ℝ → V} (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) {X : V → V} (mx : Measurable X)
    (hx : ∀ y, pairing g y (X y) (X y) = 1) :
    ENNReal.ofReal (lineMass h hc hf p γ r) ^ 2 ≤ 8 *
      ∫⁻ x in ballLines h hc hf p r, angularLoss (g := g) X x ∂liouville h := by
  have mh := ballLines_measurable h hc hf p r
  have mm := loss_measurable h mx
  rw [pair_fiber h hc hf p r hg hu,← lintegral_indicator mh,liouville_fiber h (mm.indicator mh),
    ← lintegral_const_mul' _ _ (by norm_num : (8 : ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono
  intro y
  dsimp only
  rw [mul_left_comm (8 : ℝ≥0∞)]
  refine mul_le_mul_right ((fiber_pair_bound h mh mx hx y).trans ?_) _
  refine mul_le_mul_right (le_of_eq ?_) _
  apply congrArg (fiberMean h y)
  funext v
  by_cases hv : (y,v) ∈ ballLines h hc hf p r <;> simp [hv]

def radialField (p y : V) :=
  if y = p then heading h p standardAxis 0 else
    (unitState g (flow hc (p,(expHomeo h hc hf p).symm y) 1)).2

lemma radialField_measurable (p : V) : Measurable (radialField h hc hf p) := by
  have me := (expHomeo h hc hf p).symm.continuous.measurable
  exact measurable_const.ite (measurableSet_singleton p)
    (((unit_measurable h).comp ((time_measurable h hc 1).comp
      (measurable_const.prodMk me))).snd)

lemma radialField_unit (p y : V) : pairing g y (radialField h hc hf p y)
    (radialField h hc hf p y) = 1 := by
  by_cases he : y = p
  · subst y
    simpa [radialField] using heading_energy h p standardAxis 0
  let v := (expHomeo h hc hf p).symm y
  let z := flow hc (p,v) 1
  have hy : z.1 = y := (expHomeo h hc hf p).apply_symm_apply _
  have hv : v ≠ 0 := by
    intro hh
    change expAt hc p v = y at hy
    rw [hh,exp_zero h] at hy
    exact he hy.symm
  have hn : z.2 ≠ 0 := regular h (ray_complete hc (z := (p,v)) hv) 1
  have hp : 0 < pairing g z.1 z.2 z.2 := by
    rw [(frame h).gram_all]
    simpa only [sq] using frame_nonzero h (frame h) z.1 hn
  rw [radialField,if_neg he]
  change pairing g y (unitState g z).2 (unitState g z).2 = 1
  rw [← hy,unitState,(frame h).gram_all]
  simp only [map_smul,smul_eq_mul,radius]
  have hh := (sqrt_pos.mpr hp).ne'
  field_simp
  rw [sq_sqrt hp.le,(frame h).gram_all]
  ring

end
end Plane283476

/-! Two-sided integration of the radial comparison inequality. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

lemma continuous_cost {a : ℝ} (ha : 0 < a) : Continuous (radialCost a) :=
  continuous_const.div ((continuous_const.max continuous_id).pow 2)
    (fun _ => pow_ne_zero _ (ha.trans_le (le_max_left _ _)).ne')

def orbitCost (a b : ℝ) (d v : ℝ → ℝ) (t : ℝ) :=
  (1-v t ^ 2)/(max a b)^2 + radialCost a (d t)

lemma orbitCost_continuous {a : ℝ} (ha : 0 < a) (b : ℝ) {d v : ℝ → ℝ}
    (cd : Continuous d) (cv : Continuous v) : Continuous (orbitCost a b d v) :=
  ((continuous_const.sub (cv.pow 2)).div_const _).add ((continuous_cost ha).comp cd)

lemma orbitCost_nonneg (a b : ℝ) (d v : ℝ → ℝ) (hv : ∀ t, v t ^ 2 ≤ 1) (t : ℝ) :
    0 ≤ orbitCost a b d v t :=
  add_nonneg (div_nonneg (sub_nonneg.mpr (hv _)) (sq_nonneg _))
    (div_nonneg zero_le_one (sq_nonneg _))

lemma orbit_interval {a b t x y : ℝ} (ha : 0 < a) (hx : x ≤ t) (hy : t ≤ y)
    {d v : ℝ → ℝ} (hd : ∀ s, HasDerivAt d (v s) s) (hv : Continuous v)
    (hb : ∀ s, b ≤ d s) (ht : d t = b) (he : y-x ≤ d x + d y) :
    (∫ s in x..y, orbitCost a b d v s) ≤ 2*π/(max a b) := by
  let c := max a b
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have ci := orbitCost_continuous ha b cd hv
  have hd' (s : ℝ) : HasDerivAt (fun u => d (-u)) (-v (-s)) s := by
    simpa only [Function.comp_def,mul_neg_one] using (hd (-s)).comp s (hasDerivAt_neg' s)
  have h₁ := calibration_segment ha hy hd hv hb
  have h₂ := calibration_segment ha (neg_le_neg hx) hd'
    (hv.comp continuous_id.neg).neg (fun s => hb (-s))
  simp only [neg_sq,neg_neg] at h₂
  have hh : (∫ s in -t..-x, orbitCost a b d v (-s)) =
      ∫ s in x..t, orbitCost a b d v s := by
    rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg]
  unfold orbitCost at hh
  rw [hh] at h₂
  have hz : calibration (max a b) (d t) = 0 :=
    calibration_zero hc (ht.trans_le (le_max_right _ _))
  rw [hz] at h₁ h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ci.intervalIntegrable x t) (ci.intervalIntegrable t y)]
  refine (add_le_add h₂ h₁).trans ?_
  change _ / c^2 + _ / c^2 ≤ 2*π/c
  rw [← add_div,show 2*π/c = (2*π*c)/c^2 by field_simp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold c at *
  linarith only [he,calibration_lower hc (d x),calibration_lower hc (d y)]

theorem orbit_total {a b t : ℝ} (ha : 0 < a)
    {d v : ℝ → ℝ} (hd : ∀ s, HasDerivAt d (v s) s) (hv : Continuous v)
    (hn : ∀ s, v s ^ 2 ≤ 1) (hb : ∀ s, b ≤ d s) (ht : d t = b)
    (he : ∀ x y, x ≤ y → y-x ≤ d x + d y) :
    (∫⁻ s, ENNReal.ofReal (orbitCost a b d v s)) ≤ ENNReal.ofReal (2*π/(max a b)) := by
  let B := fun n : ℕ => Ioc (t-n) (t+n)
  let F := fun s => ENNReal.ofReal (orbitCost a b d v s)
  let G := fun n : ℕ => (B n).indicator F
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have ci := orbitCost_continuous ha b cd hv
  have hm (n) : Measurable (G n) := ci.measurable.ennreal_ofReal.indicator measurableSet_Ioc
  have hg : Monotone G := by
    intro n m hnm
    apply indicator_le_indicator_of_subset
    exact Ioc_subset_Ioc (sub_le_sub_left (Nat.cast_le.mpr hnm) _)
      (add_le_add le_rfl (Nat.cast_le.mpr hnm))
    exact fun _ => bot_le
  have hh : F = fun s => ⨆ n, G n s := by
    funext s
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_gt |s-t|
      have hs : s ∈ B n := ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
      exact le_iSup_of_le n (by simp [G,hs])
    apply iSup_le
    intro n
    by_cases hs : s ∈ B n <;> simp [G,hs]
  change (∫⁻ s, F s) ≤ _
  rw [hh,lintegral_iSup hm hg]
  apply iSup_le
  intro n
  have hx : t-n ≤ t := sub_le_self _ (Nat.cast_nonneg n)
  have hy : t ≤ t+n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hi : IntegrableOn (orbitCost a b d v) (B n) := ci.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold G F
  rw [lintegral_indicator measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (orbitCost_nonneg a b d v hn))]
  unfold B
  rw [← intervalIntegral.integral_of_le (hx.trans hy)]
  exact ENNReal.ofReal_le_ofReal (orbit_interval ha hx hy hd hv hb ht (he _ _ (hx.trans hy)))

lemma orbit_total_split {a b t : ℝ} (ha : 0 < a)
    {d v : ℝ → ℝ} (hd : ∀ s, HasDerivAt d (v s) s) (hv : Continuous v)
    (hn : ∀ s, v s ^ 2 ≤ 1) (hb : ∀ s, b ≤ d s) (ht : d t = b)
    (he : ∀ x y, x ≤ y → y-x ≤ d x + d y) :
    ENNReal.ofReal (radialCost a b) * (∫⁻ s, ENNReal.ofReal (1-v s ^ 2)) +
      (∫⁻ s, ENNReal.ofReal (radialCost a (d s))) ≤
      ENNReal.ofReal (2*π/(max a b)) := by
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have mm : Measurable (fun s => ENNReal.ofReal (radialCost a (d s))) :=
    ((continuous_cost ha).comp cd).measurable.ennreal_ofReal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ mm]
  refine le_trans (lintegral_mono ?_) (orbit_total ha hd hv hn hb ht he)
  intro s
  dsimp only
  rw [← ENNReal.ofReal_mul (show 0 ≤ radialCost a b from div_nonneg zero_le_one (sq_nonneg _)),
    ← ENNReal.ofReal_add (mul_nonneg (show 0 ≤ radialCost a b from div_nonneg zero_le_one (sq_nonneg _))
      (sub_nonneg.mpr (hn s))) (show 0 ≤ radialCost a (d s) from div_nonneg zero_le_one (sq_nonneg _))]
  unfold orbitCost radialCost
  exact le_of_eq (by ring_nf)

end
end Plane283476

/-! First variation of distance on a line missing the center. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def component (p : V) (x : Phase) :=
  pairing g x.1 (radialField h hc hf p x.1) x.2

lemma component_sq (p : V) {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1) :
    component h hc hf p x ^ 2 ≤ 1 := by
  let v := radialField h hc hf p x.1
  have hv : pairing g x.1 v v = 1 := radialField_unit h hc hf p _
  change pairing g x.1 v x.2 ^ 2 ≤ 1
  conv_rhs => rw [show (1 : ℝ) = pairing g x.1 v v * pairing g x.1 x.2 x.2 by rw [hv,hx,mul_one]]
  simp only [(frame h).gram_all]
  have he := sq_nonneg ((frame h).a x.1 v * (frame h).b x.1 x.2 -
    (frame h).b x.1 v * (frame h).a x.1 x.2)
  linear_combination he

lemma distance_deriv (p : V) {x : Phase} {t : ℝ} (hp : ray hc x t ≠ p) :
    HasDerivAt (fun s => geoDist h hc hf p (ray hc x s))
      (component h hc hf p (flow hc x t)) t := by
  let E := expHomeo h hc hf p
  let q := E.symm ∘ ray hc x
  have cq : Continuous q := E.symm.continuous.comp (ray_geodesic hc x).1.continuous
  have eq (s) : expAt hc p (q s) = ray hc x s := E.apply_symm_apply _
  have hd : HasDerivAt (expAt hc p ∘ q) (deriv (ray hc x) t) t := by
    rw [show expAt hc p ∘ q = ray hc x from funext eq]
    exact velocity (ray_geodesic hc x) t
  obtain ⟨w,hw,he⟩ := exp_deriv_lift h hc hf p cq.continuousAt hd
  have hn : q t ≠ 0 := by
    intro hz
    have hy := eq t
    rw [hz,exp_zero h] at hy
    exact hp hy.symm
  have hq : 0 < pairing g p (q t) (q t) := by
    rw [(frame h).gram_all]
    simpa only [sq] using frame_nonzero h (frame h) p hn
  have hg := gauss_lemma h hc p (q t) w
  rw [he,eq] at hg
  have hh := (pairing_path_deriv h p hw).sqrt hq.ne'
  have hc' : component h hc hf p (flow hc x t) =
      (sqrt (pairing g p (q t) (q t)))⁻¹ * pairing g p (q t) w := by
    change pairing g (ray hc x t) (radialField h hc hf p (ray hc x t))
      (deriv (ray hc x) t) = _
    rw [radialField,if_neg hp,← hg]
    change pairing g (ray hc x t) ((sqrt (pairing g (expAt hc p (q t))
      (deriv (ray hc (p,q t)) 1) (deriv (ray hc (p,q t)) 1)))⁻¹ • deriv (ray hc (p,q t)) 1)
      (deriv (ray hc x) t) = _
    rw [radial_energy h]
    simp only [(frame h).gram_all,map_smul,smul_eq_mul]
    ring
  rw [hc']
  convert! hh using 1
  ring

lemma radialField_continuousAt (p : V) {y : V} (hy : y ≠ p) :
    ContinuousAt (radialField h hc hf p) y := by
  let z := fun q => flow hc (p,(expHomeo h hc hf p).symm q) 1
  have cz : Continuous z := (flow_continuous h hc).comp
    ((continuous_const.prodMk (expHomeo h hc hf p).symm.continuous).prodMk continuous_const)
  have hn : radius g (z y).1 (z y).2 ≠ 0 := by
    unfold z radius
    rw [flow_energy h]
    exact mt (geoDist_zero h hc hf p y).mp (Ne.symm hy)
  have hu : ContinuousAt (fun q => (unitState g (z q)).2) y :=
    (((pairing_continuous h).comp cz).sqrt.continuousAt.inv₀ hn).smul cz.snd.continuousAt
  apply hu.congr
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hy] with q hq
  exact (if_neg (show q ≠ p from hq)).symm

lemma component_continuous (p : V) {x : Phase} (ha : ∀ t, ray hc x t ≠ p) :
    Continuous (fun t => component h hc hf p (flow hc x t)) := by
  have cz : Continuous (flow hc x) := continuous_iff_continuousAt.mpr fun t =>
    (flow_deriv hc x t).continuousAt
  have cr : Continuous (fun t => radialField h hc hf p (flow hc x t).1) :=
    continuous_iff_continuousAt.mpr fun t =>
      (radialField_continuousAt h hc hf p (ha t)).comp cz.fst.continuousAt
  have ca := (smooth_readForm (frame h).ha).continuous
  have cb := (smooth_readForm (frame h).hb).continuous
  unfold component
  simp only [(frame h).gram_all]
  exact ((ca.comp (cz.fst.prodMk cr)).mul (ca.comp cz)).add
    ((cb.comp (cz.fst.prodMk cr)).mul (cb.comp cz))

lemma orbit_spread (p : V) {x : Phase} (hx : pairing g x.1 x.2 x.2 = 1)
    (a b : ℝ) (hab : a ≤ b) :
    b-a ≤ geoDist h hc hf p (ray hc x a) + geoDist h hc hf p (ray hc x b) := by
  obtain ⟨hg,hu⟩ := unit_geodesic h hc hx
  have hh := geoDist_triangle h hc hf (ray hc x a) p (ray hc x b)
  rwa [geodesic_distance h hc hf hg.1,pathSpeed,hu,sqrt_one,mul_one,
    abs_of_nonneg (sub_nonneg.mpr hab),geoDist_symm h hc hf _ p] at hh

include hf in
lemma misses_center {γ : ℝ → V} (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) :
    ∀ᵐ x ∂transverse h hc γ, ∀ t, ray hc x t ≠ γ 0 := by
  have hn : transverse h hc γ (hits hc γ (Icc 0 0)) = 0 := by
    rw [crofton_segment h hc hf hg hg hu]
    simp
  have ha : transverse h hc γ ≪ liouville h := withDensity_absolutelyContinuous _ _
  have he : ∀ᵐ x ∂transverse h hc γ, x ∉ hits hc γ (Icc 0 0) :=
    ae_iff.mpr (by simpa using hn)
  filter_upwards [ha.ae_le (nonparallel_ae h hc hf hg),ha.ae_le (regular_ae h),he] with x hx hv hz
  intro t ht
  apply hz
  apply (hits_shift h hc γ _ x t).mp
  have hd : detV (deriv γ 0) (flow hc x t).2 ≠ 0 := by
    intro hh
    obtain ⟨a,ha⟩ := (detV_collinear (regular h hg 0)).mp hh
    exact transverse_velocity h (ray_complete hc hv) hg (fun e => hx (Or.inl e)) ht a ha
  rw [show flow hc x t = (γ 0,(flow hc x t).2) from Prod.ext ht rfl]
  refine ⟨(![0,0],(flow hc x t).2),⟨hd,left_mem_Icc.mpr le_rfl,trivial⟩,?_⟩
  exact flow_zero hc _

end
end Plane283476

/-! Tonelli integration over a range of scales with an endpoint atom. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

def scaleDensity (n : ℕ) (r : ℝ) := (n : ℝ) / r^(n+1)

def scales (n : ℕ) (a R : ℝ) : Measure ℝ :=
  (volume.restrict (Icc a R)).withDensity (fun r => ENNReal.ofReal (scaleDensity n r)) +
    ENNReal.ofReal (1/R^n) • Measure.dirac R

lemma density_measurable (n : ℕ) : Measurable (scaleDensity n) := by
  unfold scaleDensity
  fun_prop

lemma density_cont (n : ℕ) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ContinuousOn (scaleDensity n) (Icc a R) :=
  continuousOn_const.div (continuousOn_id.pow _) fun _ hx => pow_ne_zero _ (ha.trans_le hx.1).ne'

lemma density_derivative (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => -(1/s^n)) (scaleDensity n r) r := by
  cases n with
  | zero => simpa [scaleDensity] using (hasDerivAt_const r (-1 : ℝ))
  | succ n =>
    convert! ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_id' r).pow (n+1))
      (pow_ne_zero _ hr.ne')).neg using 1
    simp only [scaleDensity,Nat.add_sub_cancel,Pi.pow_apply]
    field_simp
    ring

lemma scale_interval (n : ℕ) {a R : ℝ} (ha : 0 < a) (hr : a ≤ R) :
    (∫⁻ s in Icc a R, ENNReal.ofReal (scaleDensity n s)) =
      ENNReal.ofReal (1/a^n - 1/R^n) := by
  have hi : IntegrableOn (scaleDensity n) (Icc a R) volume := (density_cont n ha R).integrableOn_Icc
  have hp : 0 ≤ᵐ[volume.restrict (Icc a R)] scaleDensity n := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha.le.trans hs.1) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le hr,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => density_derivative n (ha.trans_le
        (show s ∈ Icc a R by rwa [uIcc_of_le hr] at hs).1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (hi.mono_set Ioc_subset_Icc_self))]
  ring_nf

lemma scale_tail (n : ℕ) {a R : ℝ} (ha : 0 < a) (hr : a ≤ R) (b : ℝ) :
    scales n a R (Ici b) = (Iic R).indicator (fun s => ENNReal.ofReal (1/(max a s)^n)) b := by
  have hp := ha.trans_le hr
  rw [scales,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,
    withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have he : Ici b ∩ Icc a R = Icc (max a b) R := by ext; simp; tauto
  rw [he]
  by_cases hb : b ≤ R
  · have hm := max_le hr hb
    have hn := ha.trans_le (le_max_left a b)
    rw [scale_interval n hn hm,indicator_of_mem (show R ∈ Ici b from hb),
      indicator_of_mem (show b ∈ Iic R from hb),smul_eq_mul,Pi.one_apply,mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hn _)
        (pow_le_pow_left₀ hn.le hm _))) (by positivity),sub_add_cancel]
  · simp [hb]

lemma scale_support (n : ℕ) (a R : ℝ) (hr : a ≤ R) :
    ∀ᵐ s ∂scales n a R, s ∈ Icc a R := by
  rw [scales,ae_add_measure_iff]
  exact ⟨(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc),
    Measure.smul_absolutelyContinuous.ae_le
      ((ae_dirac_iff measurableSet_Icc).mpr (right_mem_Icc.mpr hr))⟩

theorem scale_layers {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {b : α → ℝ} (mb : Measurable b) {f : α → ℝ≥0∞} (mf : Measurable f)
    (n : ℕ) {a R : ℝ} (ha : 0 < a) (hr : a ≤ R) :
    (∫⁻ s, ∫⁻ x in {x | b x ≤ s}, f x ∂μ ∂scales n a R) =
      ∫⁻ x in {x | b x ≤ R}, ENNReal.ofReal (1/(max a (b x))^n) * f x ∂μ := by
  let G := fun s x => {y | b y ≤ s}.indicator f x
  have ms (s : ℝ) := measurableSet_le mb (measurable_const (a := s))
  have mg : Measurable (Function.uncurry G) :=
    (mf.comp measurable_snd).indicator (measurableSet_le (mb.comp measurable_snd) measurable_fst)
  let _ : SFinite (scales n a R) := by unfold scales; infer_instance
  simp_rw [← lintegral_indicator (ms _)]
  change (∫⁻ s, ∫⁻ x, G s x ∂μ ∂scales n a R) = _
  rw [lintegral_lintegral_swap mg.aemeasurable]
  apply lintegral_congr
  intro x
  have he : (fun s => G s x) = (Ici (b x)).indicator (fun _ => f x) := rfl
  rw [he,lintegral_indicator_const measurableSet_Ici,scale_tail n ha hr]
  by_cases hx : b x ≤ R <;> simp [hx,mul_comm]

lemma scale_expand (n : ℕ) (a R : ℝ) {F : ℝ → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ s, F s ∂scales n a R) =
      (∫⁻ s in Ioc a R, ENNReal.ofReal (scaleDensity n s) * F s) +
      ENNReal.ofReal (1/R^n) * F R := by
  rw [scales,lintegral_add_measure,lintegral_withDensity_eq_lintegral_mul _
    (density_measurable n).ennreal_ofReal mf,lintegral_smul_measure,lintegral_dirac,
    ← restrict_Ioc_eq_restrict_Icc]
  rfl

lemma scale_real (n : ℕ) {a R : ℝ} (ha : 0 < a) (hr : a ≤ R)
    {F : ℝ → ℝ} (mf : Measurable F) (hp : ∀ s, 0 ≤ F s)
    (hi : IntervalIntegrable (fun s => scaleDensity n s * F s) volume a R) :
    (∫⁻ s, ENNReal.ofReal (F s) ∂scales n a R) =
    ENNReal.ofReal ((∫ s in a..R, scaleDensity n s * F s) + 1/R^n * F R) := by
  have hh (s) (hs : s ∈ Ioc a R) : 0 ≤ scaleDensity n s :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha.trans hs.1).le _)
  have ht := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp hi
  have hm : 0 ≤ᵐ[volume.restrict (Ioc a R)] (fun s => scaleDensity n s * F s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (hh s hs) (hp s)
  have hn := ha.trans_le hr
  rw [scale_expand _ _ _ mf.ennreal_ofReal,intervalIntegral.integral_of_le hr,
    ENNReal.ofReal_add (integral_nonneg_of_ae hm) (mul_nonneg (by positivity) (hp R)),
    ofReal_integral_eq_lintegral_ofReal ht hm, ENNReal.ofReal_mul (by positivity : 0 ≤ 1/R^n)]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact (ENNReal.ofReal_mul (hh s hs)).symm

end
end Plane283476

/-! Integrate the calibrated orbit inequality on the lines meeting a ball. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

def loss (p : V) := angularLoss (g := g) (radialField h hc hf p)

def baseCost (p : V) (a : ℝ) (x : Phase) :=
  ENNReal.ofReal (radialCost a (geoDist h hc hf p x.1))

lemma loss_borel (p : V) : Measurable (loss h hc hf p) :=
  loss_measurable h (radialField_measurable h hc hf p)

lemma baseCost_borel (p : V) {a : ℝ} (ha : 0 < a) :
    Measurable (baseCost h hc hf p a) :=
  ((continuous_cost ha).comp ((distance_continuous h hc hf p).comp continuous_fst)).measurable.ennreal_ofReal

lemma orbit_weighted (p : V) {a : ℝ} (ha : 0 < a) {x : Phase}
    (hx : pairing g x.1 x.2 x.2 = 1) (hm : ∀ t, ray hc x t ≠ p) :
    ENNReal.ofReal (radialCost a (orbitRadius h hc hf p x)) * travel hc (loss h hc hf p) x +
      travel hc (baseCost h hc hf p a) x ≤ ENNReal.ofReal (2*π) *
        (ENNReal.ofReal (1/(max a (orbitRadius h hc hf p x))^1) * 1) := by
  have hn : x.2 ≠ 0 := by intro hz; simp [hz,pairing] at hx
  obtain ⟨t,ht⟩ := orbit_minimum h hc hf p hn
  rw [mul_one,pow_one,← ENNReal.ofReal_mul (by positivity),← mul_div_assoc,mul_one]
  exact orbit_total_split ha (fun s => distance_deriv h hc hf p (hm s))
    (component_continuous h hc hf p hm)
    (fun s => component_sq h hc hf p ((flow_energy h hc x s).trans hx))
    (orbitRadius_le h hc hf p x) ht (orbit_spread h hc hf p hx)

variable {γ : ℝ → V}

lemma travel_restrict (p : V) (R : ℝ) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) {f : Phase → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x in ballLines h hc hf p R, f x ∂liouville h) =
      ∫⁻ x in ballLines h hc hf p R, travel hc f x ∂transverse h hc γ := by
  have mh := ballLines_measurable h hc hf p R
  rw [← lintegral_indicator mh,transverse_disintegration h hc hf hg hu (mf.indicator mh),
    ← lintegral_indicator mh]
  apply lintegral_congr
  intro x
  have hs (s) := ballLines_shift h hc hf p R x s
  by_cases hx : x ∈ ballLines h hc hf p R
  · rw [indicator_of_mem hx]
    exact lintegral_congr fun s => indicator_of_mem ((hs s).mpr hx) _
  · rw [indicator_of_notMem hx]
    unfold travel
    simp only [fun s => indicator_of_notMem (mt (hs s).mp hx) f,lintegral_zero]

theorem weighted_lines {a : ℝ} (ha : 0 < a) (R : ℝ) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) :
    (∫⁻ x in ballLines h hc hf (γ 0) R,
      ENNReal.ofReal (radialCost a (orbitRadius h hc hf (γ 0) x)) *
        travel hc (loss h hc hf (γ 0)) x ∂transverse h hc γ) +
    (∫⁻ x in ballLines h hc hf (γ 0) R, baseCost h hc hf (γ 0) a x ∂liouville h) ≤
    ENNReal.ofReal (2*π) * ∫⁻ x in ballLines h hc hf (γ 0) R,
      ENNReal.ofReal (1/(max a (orbitRadius h hc hf (γ 0) x))^1) * 1 ∂transverse h hc γ := by
  have mb := baseCost_borel h hc hf (γ 0) ha
  rw [travel_restrict h hc hf _ R hg hu mb,← lintegral_add_right _ (travel_measurable h hc mb),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hn : transverse h hc γ ≪ liouville h := withDensity_absolutelyContinuous _ _
  filter_upwards [ae_restrict_of_ae (hn.ae_le (liouville_unit h)),
    ae_restrict_of_ae (misses_center h hc hf hg hu)] with x hx he
  exact orbit_weighted h hc hf _ ha hx he

lemma base_cost_lower (p : V) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ENNReal.ofReal (2*π) * (∫⁻ y in geoBall h hc hf p R,
      ENNReal.ofReal (1/(max a (geoDist h hc hf p y))^2) * 1 ∂areaMeasure h) ≤
      ∫⁻ x in ballLines h hc hf p R, baseCost h hc hf p a x ∂liouville h := by
  let f := fun y => ENNReal.ofReal (radialCost a (geoDist h hc hf p y))
  let B := geoBall h hc hf p R
  have mf : Measurable f := ((continuous_cost ha).comp
    (distance_continuous h hc hf p)).measurable.ennreal_ofReal
  have mb := ball_measurable h hc hf p R
  have he := base_lintegral h (mf.indicator mb)
  rw [lintegral_indicator mb] at he
  simp only [mul_one]
  change ENNReal.ofReal (2*π) * (∫⁻ y in B, f y ∂areaMeasure h) ≤ _
  rw [← he,← lintegral_indicator (ballLines_measurable h hc hf p R)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x.1 ∈ B
  · have hm : x ∈ ballLines h hc hf p R := by
      have hh := orbitRadius_le h hc hf p x 0
      rw [(ray_initial hc x).1] at hh
      exact hh.trans hx
    rw [indicator_of_mem hx,indicator_of_mem hm]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact bot_le

lemma area_monotone (p : V) : Monotone (ballArea h hc hf p) := by
  intro a b hab
  rw [area_real,area_real]
  apply ENNReal.toReal_mono (area_finite h hc hf p b).ne
  exact measure_mono fun _ hx => le_trans hx hab

lemma area_nonnegative (p : V) (r : ℝ) : 0 ≤ ballArea h hc hf p r := by
  rw [area_real]
  exact measureReal_nonneg

lemma area_enn (p : V) (r : ℝ) :
    ENNReal.ofReal (ballArea h hc hf p r) = areaMeasure h (geoBall h hc hf p r) := by
  rw [area_real,Measure.real,ENNReal.ofReal_toReal (area_finite h hc hf p r).ne]

lemma area_sfinite : SFinite (areaMeasure h) := by
  unfold areaMeasure
  infer_instance

end
end Plane283476

/-! Integration of the ordered pair estimate over scales. -/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

lemma area_layers (p : V) {a R : ℝ} (ha : 0 < a) (hr : a ≤ R) :
    ENNReal.ofReal (2*π) * (∫⁻ r, ENNReal.ofReal (ballArea h hc hf p r) ∂scales 2 a R) ≤
      ∫⁻ x in ballLines h hc hf p R, baseCost h hc hf p a x ∂liouville h := by
  let _ := area_sfinite h
  have he := scale_layers (μ := areaMeasure h) (distance_continuous h hc hf p).measurable
    (measurable_const (a := (1 : ℝ≥0∞))) 2 ha hr
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul] at he
  simp_rw [area_enn]
  exact (mul_le_mul_right he.le _).trans (base_cost_lower h hc hf p ha R)

variable {γ : ℝ → V}

lemma mass_enn (p : V) (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1) (r : ℝ) :
    ENNReal.ofReal (lineMass h hc hf p γ r) = transverse h hc γ (ballLines h hc hf p r) :=
  ENNReal.ofReal_toReal (ballLines_finite h hc hf p r hg hu).ne

lemma transverse_sfinite (γ : ℝ → V) : SFinite (transverse h hc γ) := by
  let _ := disk_sigma h
  unfold transverse liouville
  infer_instance

lemma mass_layers (p : V) {a R : ℝ} (ha : 0 < a) (hr : a ≤ R)
    (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1) :
    (∫⁻ r, ENNReal.ofReal (lineMass h hc hf p γ r) ∂scales 1 a R) =
      ∫⁻ x in ballLines h hc hf p R, ENNReal.ofReal (1/(max a (orbitRadius h hc hf p x))^1) *
        1 ∂transverse h hc γ := by
  let _ := transverse_sfinite h hc γ
  have he := scale_layers (μ := transverse h hc γ) (orbitRadius_measurable h hc hf p)
    (measurable_const (a := (1 : ℝ≥0∞))) 1 ha hr
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul] at he
  simp_rw [mass_enn h hc hf p hg hu]
  exact he

lemma pair_layers (p : V) {a R : ℝ} (ha : 0 < a) (hr : a ≤ R)
    (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1) :
    (∫⁻ r, ENNReal.ofReal (lineMass h hc hf p γ r) ^ 2 ∂scales 2 a R) ≤
      8 * ∫⁻ x in ballLines h hc hf p R, ENNReal.ofReal (radialCost a (orbitRadius h hc hf p x)) *
        travel hc (loss h hc hf p) x ∂transverse h hc γ := by
  let _ := transverse_sfinite h hc γ
  have ml := loss_borel h hc hf p
  have he := scale_layers (μ := transverse h hc γ) (orbitRadius_measurable h hc hf p)
    (travel_measurable h hc ml) 2 ha hr
  refine le_trans ?_ (mul_le_mul_right he.le _)
  rw [← lintegral_const_mul' _ _ (by norm_num : (8 : ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono
  intro r
  have hh := sharp_incidence h hc hf p r hg hu (radialField_measurable h hc hf p)
    (radialField_unit h hc hf p)
  exact hh.trans (mul_le_mul_right (travel_restrict h hc hf p r hg hu ml).le _)

def aggregate (A m : ℝ → ℝ) (r : ℝ) := m r ^ 2 + 16 * π * A r

lemma aggregate_nonneg {A : ℝ → ℝ} (m : ℝ → ℝ) (ha : ∀ r, 0 ≤ A r) (r : ℝ) :
    0 ≤ aggregate A m r :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (ha r))

lemma aggregate_mono {A m : ℝ → ℝ} (ha : Monotone A) (hm : Monotone m) (hp : ∀ r, 0 ≤ m r) :
    Monotone (aggregate A m) :=
  fun _ _ hle => add_le_add (pow_le_pow_left₀ (hp _) (hm hle) _)
    (mul_le_mul_of_nonneg_left (ha hle) (by positivity))

def ScaleInequality (A m : ℝ → ℝ) :=
  ∀ a R : ℝ, 0 < a → a < R →
    (∫⁻ r, ENNReal.ofReal (aggregate A m r) ∂scales 2 a R) ≤
    ENNReal.ofReal (16*π) * ∫⁻ r, ENNReal.ofReal (m r) ∂scales 1 a R

theorem integrated_incidence (hg : IsCompleteGeodesic g γ) (hu : ∀ s, energy g γ s = 1) :
    ScaleInequality (ballArea h hc hf (γ 0)) (lineMass h hc hf (γ 0) γ) := by
  intro a R ha hr
  let A := ballArea h hc hf (γ 0)
  let m := lineMass h hc hf (γ 0) γ
  have hm : Monotone m := lineMass_mono h hc hf (γ 0) hg hu
  have hn (r) : 0 ≤ m r := measureReal_nonneg
  have hs (r) : ENNReal.ofReal (aggregate A m r) =
      ENNReal.ofReal (m r)^2 + 8 * (ENNReal.ofReal (2*π) * ENNReal.ofReal (A r)) := by
    have hp : 0 ≤ A r := area_nonnegative h hc hf _ _
    rw [aggregate,ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ENNReal.ofReal_pow (hn r),ENNReal.ofReal_mul (by positivity : 0 ≤ 16*π),
      show 16*π = 8*(2*π) by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num [mul_assoc]
  change (∫⁻ r, ENNReal.ofReal (aggregate A m r) ∂scales 2 a R) ≤ _
  simp_rw [hs]
  have mm : Measurable (fun r => ENNReal.ofReal (m r) ^ 2) :=
    hm.measurable.ennreal_ofReal.pow_const _
  rw [lintegral_add_left mm,lintegral_const_mul' _ _ (by norm_num : (8 : ℝ≥0∞) ≠ ∞),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mass_layers h hc hf _ ha hr.le hg hu,
    show 16*π = 8*(2*π) by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    show ENNReal.ofReal 8 = 8 by norm_num,mul_assoc]
  have hx := weighted_lines h hc hf ha R hg hu
  have hb := add_le_add (pair_layers h hc hf (γ 0) ha hr.le hg hu)
    (mul_le_mul_right (area_layers h hc hf (γ 0) ha hr.le) (8 : ℝ≥0∞))
  rw [← mul_add] at hb
  exact hb.trans (mul_le_mul_right hx 8)

lemma lineMass_nonnegative (p : V) (γ : ℝ → V) (r : ℝ) :
    0 ≤ lineMass h hc hf p γ r := measureReal_nonneg

lemma lineMass_measurable (p : V) (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) :
    Measurable (lineMass h hc hf p γ) :=
  (lineMass_mono h hc hf p hg hu).measurable

lemma ballArea_measurable (p : V) : Measurable (ballArea h hc hf p) :=
  (area_monotone h hc hf p).measurable

end
end Plane283476

/-!
## From the finite scale estimate to rigidity

The incidence method comes from Chen and Ge, arXiv 2611.27197, section 2.
The comparison here uses a sharp angular bound and a weighted integral over radii.
The radial Jacobi equation and a squared distance cutoff give the energy
criterion in the spirit of Bangert and Emmerich.

Write $m(r)$ for the mass of oriented lines meeting a closed ball of radius $r$.
Integrate over $[a,R]$ against $n r^{-n-1} dr$ with an atom of mass $R^{-n}$
at $R$. A line at minimum distance $b$ contributes $\max(a,b)^{-n}$ if $b ≤ R$.
The exponent is two for ordered pairs and one for individual lines.

The integrated comparison bounds the integral of $m^2+16π A$ for exponent two
by the integral of $16π m$ for exponent one. The two terms involving $m$
complete a square. If the area ratio stays above $π$ by a fixed positive amount,
the excess grows at least logarithmically. The endpoint atom bounds it uniformly.

The resulting sequence of scales first bounds the total Riccati energy.
The energy outside a sufficiently large fixed ball then controls the error in
the cutoff inequality. This forces zero energy on every ball.
-/

namespace Plane283476
open OMA.S_mo_283476 Set Filter Metric Asymptotics MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
variable {g : MetricData}

lemma scale_integrable {f : ℝ → ℝ} (hm : Monotone f) (n : ℕ)
    {a R : ℝ} (ha : 0 < a) (hr : a < R) :
    IntervalIntegrable (fun r => scaleDensity n r * f r) volume a R := by
  apply hm.intervalIntegrable.continuousOn_mul
  rw [uIcc_of_le hr.le]
  exact density_cont n ha R

def windowValue (n : ℕ) (a R : ℝ) (f : ℝ → ℝ) :=
  (∫ r in a..R, scaleDensity n r * f r) + 1/R^n * f R

lemma window_nonneg {f : ℝ → ℝ} (hp : ∀ r, 0 ≤ f r) (n : ℕ)
    {a R : ℝ} (ha : 0 < a) (hr : a < R) : 0 ≤ windowValue n a R f := by
  have hn := ha.trans hr
  apply add_nonneg _ (mul_nonneg (by positivity) (hp R))
  apply intervalIntegral.integral_nonneg hr.le
  intro r hs
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha.le.trans hs.1) _)) (hp r)

lemma scale_order {A m : ℝ → ℝ} (ha : Monotone A) (hm : Monotone m)
    (hn : ∀ r, 0 ≤ A r) (hp : ∀ r, 0 ≤ m r) (hi : ScaleInequality A m)
    {a R : ℝ} (h₀ : 0 < a) (hr : a < R) :
    windowValue 2 a R (aggregate A m) ≤ 16*π * windowValue 1 a R m := by
  have hs := hi a R h₀ hr
  have hf := aggregate_mono ha hm hp
  rw [scale_real 2 h₀ hr.le hf.measurable (aggregate_nonneg m hn)
      (scale_integrable hf 2 h₀ hr),
    scale_real 1 h₀ hr.le hm.measurable hp (scale_integrable hm 1 h₀ hr),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16*π)] at hs
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity : 0 ≤ 16*π) (window_nonneg hp 1 h₀ hr))).mp hs

lemma excess_eq (A m : ℝ → ℝ) : incidenceExcess A m =
    fun r => scaleDensity 2 r * aggregate A m r - 16*π*(scaleDensity 1 r * m r) := by
  funext r
  unfold incidenceExcess scaleDensity aggregate
  norm_num
  ring

theorem scales_to_incidence {A m : ℝ → ℝ} (ha : Monotone A) (hm : Monotone m)
    (hn : ∀ r, 0 ≤ A r) (hp : ∀ r, 0 ≤ m r) (hi : ScaleInequality A m) :
    IncidenceEstimate A m := by
  intro a R h₀ hr
  have hf := scale_integrable (aggregate_mono ha hm hp) 2 h₀ hr
  have hg := (scale_integrable hm 1 h₀ hr).const_mul (16*π)
  have hs := scale_order ha hm hn hp hi h₀ hr
  rw [excess_eq]
  refine ⟨hf.sub hg,?_⟩
  rw [intervalIntegral.integral_sub hf hg,intervalIntegral.integral_const_mul]
  unfold windowValue at hs
  rw [pow_one] at hs
  change _ + aggregate A m R / R^2 ≤ _
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs]

variable (h : IsRiemannianMetric g) (hc : IsGeodesicallyComplete g) (hf : FifthPostulate g)

theorem incidence_on_section {γ : ℝ → V} (hg : IsCompleteGeodesic g γ)
    (hu : ∀ s, energy g γ s = 1) :
    IncidenceEstimate (ballArea h hc hf (γ 0)) (lineMass h hc hf (γ 0) γ) :=
  scales_to_incidence (area_monotone h hc hf _) (lineMass_mono h hc hf _ hg hu)
    (area_nonnegative h hc hf _) (fun _ => measureReal_nonneg)
    (integrated_incidence h hc hf hg hu)

theorem sharp_area_growth (p : V) : AreaScales (ballArea h hc hf p) := by
  let v := heading h p standardAxis 0
  obtain ⟨hg,hu⟩ := unit_geodesic h hc (x := (p,v)) (heading_energy h p standardAxis 0)
  have hi := incidence_on_section h hc hf hg hu
  have he : ray hc (p,v) 0 = p := (ray_initial hc _).1
  rw [he] at hi
  exact incidence_area_scales (area_nonnegative h hc hf p) hi

theorem zero_ball_energy (p : V) {r : ℝ} (hr : 0 ≤ r) : ballEnergy h hc hf p r = 0 :=
  scales_rigidity (sharp_area_growth h hc hf p) (energy_nonneg h hc hf p)
    (energy_monotone h hc hf p) (coarse_estimate h hc hf p) (tail_estimate h hc hf p) hr

theorem forward_energy_zero :
    (∫⁻ x, ENNReal.ofReal (forward h hc hf x ^ 2) ∂liouville h) = 0 := by
  rw [energy_exhaustion h hc hf (0 : V)]
  have hz (n : ℕ) := zero_ball_energy h hc hf (0 : V) (Nat.cast_nonneg n)
  simp [hz]

include h hc hf in
theorem rigidity : IsEuclideanPlane g :=
  euclidean_of_forward_lintegral h hc hf (forward_energy_zero h hc hf)

end
end Plane283476

theorem OMA.solution : type_of% @OMA.S_mo_283476.main := by
  intro g h hc hf
  exact Plane283476.rigidity h hc hf
