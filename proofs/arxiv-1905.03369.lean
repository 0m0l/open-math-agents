import OMAStatements.S_arxiv_1905_03369

open OMA.S_arxiv_1905_03369
open scoped ContDiff

section Helpers

private lemma dx_eq_fderiv {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x t : ℝ) :
    dx f x t = fderiv ℝ (Function.uncurry f) (x, t) (1, 0) := by
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, t)) (x, t) :=
    ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hin : HasDerivAt (fun y : ℝ => (y, t)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact (hF.comp_hasDerivAt x hin).deriv

private lemma dt_eq_fderiv {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x t : ℝ) :
    dt f x t = fderiv ℝ (Function.uncurry f) (x, t) (0, 1) := by
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, t)) (x, t) :=
    ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hin : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hF.comp_hasDerivAt t hin).deriv

private lemma contDiff_dx {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (dx f)) := by
  have h_eq : Function.uncurry (dx f) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨x, t⟩
    exact dx_eq_fderiv hf x t
  rw [h_eq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_dt {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (dt f)) := by
  have h_eq : Function.uncurry (dt f) =
      fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨x, t⟩
    exact dt_eq_fderiv hf x t
  rw [h_eq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma dx_dt_comm {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x t : ℝ) :
    dx (dt f) x t = dt (dx f) x t := by
  have h1 : Function.uncurry (dt f) = fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨a, b⟩
    exact dt_eq_fderiv hf a b
  have h2 : Function.uncurry (dx f) = fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨a, b⟩
    exact dx_eq_fderiv hf a b
  have hg : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, t) :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hfderiv1 : HasFDerivAt (Function.uncurry (dt f))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t)).flip ((0 : ℝ), (1 : ℝ))) (x, t) := by
    rw [h1]
    have hc := (hg.hasFDerivAt).clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (x, t))
    simpa using hc
  have hfderiv2 : HasFDerivAt (Function.uncurry (dx f))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t)).flip ((1 : ℝ), (0 : ℝ))) (x, t) := by
    rw [h2]
    have hc := (hg.hasFDerivAt).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x, t))
    simpa using hc
  rw [dx_eq_fderiv (contDiff_dt hf) x t, dt_eq_fderiv (contDiff_dx hf) x t,
    hfderiv1.fderiv, hfderiv2.fderiv]
  simp only [ContinuousLinearMap.flip_apply]
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry f) (x, t) := by
    have h_le : ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    rw [WithTop.coe_add, WithTop.coe_one, one_add_one_eq_two] at h_le
    exact (hf.contDiffAt).isSymmSndFDerivAt (by simpa [minSmoothness] using h_le)
  exact hsymm.eq (1, 0) (0, 1)

private lemma dxxx_eq {f : ℝ → ℝ → ℝ} (x t : ℝ) :
    dxxx f x t = dx (dx (dx f)) x t := by
  dsimp [dxxx, dx]
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

private lemma diff_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x t : ℝ) :
    DifferentiableAt ℝ (fun y => f y t) x :=
  ((hf.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const t))).differentiableAt

private lemma diff_t {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x t : ℝ) :
    DifferentiableAt ℝ (fun s => f x s) t :=
  ((hf.differentiable (by simp)).comp ((differentiable_const x).prodMk differentiable_id)).differentiableAt

private lemma dx_add {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x t : ℝ) :
    dx (fun a b => f a b + g a b) x t = dx f x t + dx g x t :=
  deriv_add (diff_x hf x t) (diff_x hg x t)

private lemma dx_sub {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x t : ℝ) :
    dx (fun a b => f a b - g a b) x t = dx f x t - dx g x t :=
  deriv_sub (diff_x hf x t) (diff_x hg x t)

private lemma dx_const_mul {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (c x t : ℝ) :
    dx (fun a b => c * f a b) x t = c * dx f x t :=
  deriv_const_mul c (diff_x hf x t)

private lemma dx_mul {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x t : ℝ) :
    dx (fun a b => f a b * g a b) x t = dx f x t * g x t + f x t * dx g x t :=
  deriv_mul (diff_x hf x t) (diff_x hg x t)

private lemma dx_sq {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x t : ℝ) :
    dx (fun a b => f a b ^ 2) x t = 2 * f x t * dx f x t := by
  have h : (fun a b => f a b ^ 2) = (fun a b => f a b * f a b) := by ext a b; ring
  rw [h, dx_mul hf hf x t]
  ring

private lemma dt_add {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x t : ℝ) :
    dt (fun a b => f a b + g a b) x t = dt f x t + dt g x t :=
  deriv_add (diff_t hf x t) (diff_t hg x t)

private lemma dt_const_mul {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (c x t : ℝ) :
    dt (fun a b => c * f a b) x t = c * dt f x t :=
  deriv_const_mul c (diff_t hf x t)

private lemma dt_mul {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x t : ℝ) :
    dt (fun a b => f a b * g a b) x t = dt f x t * g x t + f x t * dt g x t :=
  deriv_mul (diff_t hf x t) (diff_t hg x t)

private lemma dt_sq {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x t : ℝ) :
    dt (fun a b => f a b ^ 2) x t = 2 * f x t * dt f x t := by
  have h : (fun a b => f a b ^ 2) = (fun a b => f a b * f a b) := by ext a b; ring
  rw [h, dt_mul hf hf x t]
  ring

private lemma miura_general (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) (hm : IsMKdV q) (ε : ℝ) (hε : ε ^ 2 = 1) :
    IsKdV (fun x t => q x t ^ 2 + ε * dx q x t) := by
  have hqx := contDiff_dx hq
  have hqxx := contDiff_dx hqx
  have hqxxx := contDiff_dx hqxx
  have hqt := contDiff_dt hq
  have hq2 : ContDiff ℝ ∞ (Function.uncurry (fun a b => q a b ^ 2)) := hq.pow 2
  have hqx2 : ContDiff ℝ ∞ (Function.uncurry (fun a b => dx q a b ^ 2)) := hqx.pow 2
  have h_2q : ContDiff ℝ ∞ (Function.uncurry (fun a b => 2 * q a b)) := contDiff_const.mul hq
  have h_6q2 : ContDiff ℝ ∞ (Function.uncurry (fun a b => 6 * q a b ^ 2)) := contDiff_const.mul hq2
  have hq2qx : ContDiff ℝ ∞ (Function.uncurry (fun a b => 6 * q a b ^ 2 * dx q a b)) :=
    h_6q2.mul hqx
  have h_epsqx : ContDiff ℝ ∞ (Function.uncurry (fun a b => ε * dx q a b)) :=
    contDiff_const.mul hqx
  have h_epsqxx : ContDiff ℝ ∞ (Function.uncurry (fun a b => ε * dx (dx q) a b)) :=
    contDiff_const.mul hqxx
  have h_epsqxxx : ContDiff ℝ ∞ (Function.uncurry (fun a b => ε * dx (dx (dx q)) a b)) :=
    contDiff_const.mul hqxxx
  have h_2qx2 : ContDiff ℝ ∞ (Function.uncurry (fun a b => 2 * dx q a b ^ 2)) :=
    contDiff_const.mul hqx2
  have h_2qqx : ContDiff ℝ ∞ (Function.uncurry (fun a b => 2 * q a b * dx q a b)) :=
    h_2q.mul hqx
  have h_2qqxx : ContDiff ℝ ∞ (Function.uncurry (fun a b => 2 * q a b * dx (dx q) a b)) :=
    h_2q.mul hqxx
  have h_term12 : ContDiff ℝ ∞
      (Function.uncurry (fun a b => 2 * dx q a b ^ 2 + 2 * q a b * dx (dx q) a b)) :=
    h_2qx2.add h_2qqxx
  have h_qt_sub : ContDiff ℝ ∞
      (Function.uncurry (fun a b => dt q a b - 6 * q a b ^ 2 * dx q a b)) :=
    hqt.sub hq2qx
  intro x t
  let u : ℝ → ℝ → ℝ := fun a b => q a b ^ 2 + ε * dx q a b
  have hu_t : dt u x t = 2 * q x t * dt q x t + ε * dt (dx q) x t := by
    change dt (fun a b => q a b ^ 2 + ε * dx q a b) x t = _
    rw [dt_add hq2 h_epsqx, dt_sq hq, dt_const_mul hqx]
  have hu_x : dx u x t = 2 * q x t * dx q x t + ε * dx (dx q) x t := by
    change dx (fun a b => q a b ^ 2 + ε * dx q a b) x t = _
    rw [dx_add hq2 h_epsqx, dx_sq hq, dx_const_mul hqx]
  have hu_xxx : dxxx u x t =
      6 * dx q x t * dx (dx q) x t + 2 * q x t * dx (dx (dx q)) x t +
        ε * dx (dx (dx (dx q))) x t := by
    rw [dxxx_eq]
    have h_eq : dx (dx u) =
        fun a b => 2 * dx q a b ^ 2 + 2 * q a b * dx (dx q) a b + ε * dx (dx (dx q)) a b := by
      ext a b
      have h_eq1 : dx u = fun c d => 2 * q c d * dx q c d + ε * dx (dx q) c d := by
        ext c d
        change dx (fun a b => q a b ^ 2 + ε * dx q a b) c d = _
        rw [dx_add hq2 h_epsqx, dx_sq hq, dx_const_mul hqx]
      rw [h_eq1, dx_add h_2qqx h_epsqxx, dx_mul h_2q hqx, dx_const_mul hq, dx_const_mul hqxx]
      ring
    rw [h_eq, dx_add h_term12 h_epsqxxx, dx_add h_2qx2 h_2qqxx,
      dx_const_mul hqx2, dx_sq hqx, dx_mul h_2q hqxx, dx_const_mul hq, dx_const_mul hqxxx]
    ring
  have hmkdv_pt : dt q x t - 6 * q x t ^ 2 * dx q x t + dx (dx (dx q)) x t = 0 := by
    have := hm x t
    rwa [dxxx_eq] at this
  have hmkdv_zero : (fun a b => dt q a b - 6 * q a b ^ 2 * dx q a b + dx (dx (dx q)) a b) =
      fun _ _ => 0 := by
    ext a b
    have := hm a b
    rwa [dxxx_eq] at this
  have hdx_mkdv : dx (dt q) x t - (12 * q x t * dx q x t ^ 2 + 6 * q x t ^ 2 * dx (dx q) x t) +
      dx (dx (dx (dx q))) x t = 0 := by
    have h0 : dx (fun a b => dt q a b - 6 * q a b ^ 2 * dx q a b + dx (dx (dx q)) a b) x t = 0 := by
      rw [hmkdv_zero]
      simp [dx]
    rw [dx_add h_qt_sub hqxxx, dx_sub hqt hq2qx,
      dx_mul h_6q2 hqx, dx_const_mul hq2, dx_sq hq] at h0
    linarith
  have hcomm : dt (dx q) x t = dx (dt q) x t := (dx_dt_comm hq x t).symm
  dsimp [u] at hu_t hu_x hu_xxx ⊢
  rw [hu_t, hu_x, hu_xxx, hcomm]
  linear_combination 2 * q x t * hmkdv_pt + ε * hdx_mkdv - 6 * dx q x t * dx (dx q) x t * hε

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hm
  constructor
  · have h := miura_general q hq hm (-1) (by norm_num)
    simpa [sub_eq_add_neg, neg_one_mul] using h
  · have h := miura_general q hq hm 1 (by norm_num)
    simpa [one_mul] using h
