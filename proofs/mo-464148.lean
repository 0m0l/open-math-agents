import OMAStatements.S_mo_464148

open scoped RealInnerProductSpace ContDiff
open Set Filter Topology

namespace OMA.S_mo_464148.Aux

noncomputable def e0 : Plane := EuclideanSpace.single 0 1
noncomputable def e1 : Plane := EuclideanSpace.single 1 1
noncomputable def mk (x y : ℝ) : Plane := x • e0 + y • e1

@[simp] lemma mk0 (x y : ℝ) : mk x y 0 = x := by simp [mk, e0, e1]
@[simp] lemma mk1 (x y : ℝ) : mk x y 1 = y := by simp [mk, e0, e1]

lemma inner_eq (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

lemma ext2 {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma hasDerivAt_mk {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => mk (x s) (y s)) (mk x' y') t := by
  unfold mk
  exact (hx.smul_const e0).add (hy.smul_const e1)

lemma contDiff_mk {x y : ℝ → ℝ} {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun s => mk (x s) (y s)) := by
  unfold mk
  exact (hx.smul contDiff_const).add (hy.smul contDiff_const)

/-- 2D reflection lemma. -/
lemma refl2 {u R w : Plane} (hu : ‖u‖ = 1) (hR : ‖R‖ = 1) (huR : u ≠ R) (hw : w ≠ 0)
    (h : ⟪w, u - R⟫ = 0) : (2 * ⟪u, w⟫ / ‖w‖ ^ 2) • w - u = R := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := by positivity
  set z := (2 * ⟪u, w⟫ / ‖w‖ ^ 2) • w - u - R with hz
  have hzw : ⟪z, w⟫ = 0 := by
    rw [hz, inner_sub_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    rw [inner_sub_right] at h
    simp only [conj_trivial]
    field_simp
    have := real_inner_comm u w; have := real_inner_comm R w
    linarith
  have hzd : ⟪z, u - R⟫ = 0 := by
    have h1 : ⟪u + R, u - R⟫ = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hu, hR, real_inner_comm u R]; ring
    have : z = (2 * ⟪u, w⟫ / ‖w‖ ^ 2) • w - (u + R) := by rw [hz]; abel
    rw [this, inner_sub_left, inner_smul_left, h, h1]; simp
  have hd : u - R ≠ 0 := sub_ne_zero.mpr huR
  rw [inner_eq] at hzw hzd h
  have hw' : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by rw [← norm_sq_eq]; exact hw2
  have hd' : (u - R) 0 ^ 2 + (u - R) 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  set d0 := (u - R) 0; set d1 := (u - R) 1
  have hdet : w 0 * d1 - w 1 * d0 ≠ 0 := by
    intro h0
    apply mul_ne_zero hw' hd'
    linear_combination (w 0 * d0 + w 1 * d1) * h + (w 0 * d1 - w 1 * d0) * h0
  have hz0 : z 0 = 0 := by
    have : z 0 * (w 0 * d1 - w 1 * d0) = 0 := by linear_combination d1 * hzw - w 1 * hzd
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hdet
  have hz1 : z 1 = 0 := by
    have : z 1 * (w 0 * d1 - w 1 * d0) = 0 := by linear_combination -d0 * hzw + w 0 * hzd
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hdet
  have : z = 0 := ext2 (by simpa using hz0) (by simpa using hz1)
  rw [hz] at this
  exact sub_eq_zero.mp this


section Core
variable (P R : ℝ → Plane) (ρ T lam : ℝ → ℝ) (U : Set ℝ)

structure CoreHyp : Prop where
  isOpen : IsOpen U
  hP : ∀ t ∈ U, HasDerivAt P (ρ t • R t) t
  hT : ∀ t ∈ U, HasDerivAt T (ρ t) t
  hR : ∀ t ∈ U, DifferentiableAt ℝ R t
  hlam : ∀ t ∈ U, DifferentiableAt ℝ lam t
  hRn : ∀ t ∈ U, ‖R t‖ = 1
  hnorm : ∀ t ∈ U, ‖P t - lam t • R t‖ = T t - lam t
  hpos : ∀ t ∈ U, 0 < T t - lam t
  hlpos : ∀ t ∈ U, 0 < lam t
  hne : ∀ t ∈ U, P t ≠ T t • R t
  hcont : ∀ t ∈ U, ContinuousAt (deriv (fun s => P s - lam s • R s)) t

variable {P R ρ T lam U}

lemma CoreHyp.hasDerivAt_m (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s => P s - lam s • R s)
      (ρ t • R t - (lam t • deriv R t + deriv lam t • R t)) t :=
  (h.hP t ht).sub ((h.hlam t ht).hasDerivAt.smul (h.hR t ht).hasDerivAt)

lemma CoreHyp.inner_R_R' (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U) :
    ⟪R t, deriv R t⟫ = 0 := by
  have h1 : HasDerivAt (fun s => ⟪R s, R s⟫) (⟪R t, deriv R t⟫ + ⟪deriv R t, R t⟫) t :=
    (h.hR t ht).hasDerivAt.inner ℝ (h.hR t ht).hasDerivAt
  have h2 : HasDerivAt (fun s => ⟪R s, R s⟫) 0 t := by
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [h.isOpen.mem_nhds ht] with s hs
    rw [real_inner_self_eq_norm_sq, h.hRn s hs]; norm_num
  have := h1.unique h2
  have e := real_inner_comm (R t) (deriv R t)
  linarith

lemma CoreHyp.inner_m_m' (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U) :
    ⟪P t - lam t • R t, ρ t • R t - (lam t • deriv R t + deriv lam t • R t)⟫
      = (T t - lam t) * (ρ t - deriv lam t) := by
  have hm := h.hasDerivAt_m ht
  have h1 := hm.inner ℝ hm
  have h2 : HasDerivAt (fun s => ⟪P s - lam s • R s, P s - lam s • R s⟫)
      ((ρ t - deriv lam t) * (T t - lam t) + (T t - lam t) * (ρ t - deriv lam t)) t := by
    have hd := (h.hT t ht).sub (h.hlam t ht).hasDerivAt
    apply (hd.mul hd).congr_of_eventuallyEq
    filter_upwards [h.isOpen.mem_nhds ht] with s hs
    rw [real_inner_self_eq_norm_sq, h.hnorm s hs, sq]; rfl
  have := h1.unique h2
  have e := real_inner_comm (P t - lam t • R t) (ρ t • R t - (lam t • deriv R t + deriv lam t • R t))
  linarith

lemma CoreHyp.inner_m'_R (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U) :
    ⟪ρ t • R t - (lam t • deriv R t + deriv lam t • R t), R t⟫ = ρ t - deriv lam t := by
  have h1 := h.inner_R_R' ht
  have h2 : ⟪R t, R t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.hRn t ht]; norm_num
  have h1' : ⟪deriv R t, R t⟫ = 0 := by rw [real_inner_comm]; exact h1
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h1', h2]
  ring

lemma CoreHyp.key (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U) :
    ⟪ρ t • R t - (lam t • deriv R t + deriv lam t • R t),
      P t - lam t • R t - (T t - lam t) • R t⟫ = 0 := by
  rw [inner_sub_right, inner_smul_right, h.inner_m'_R ht, real_inner_comm, h.inner_m_m' ht]
  ring

lemma CoreHyp.reflDir_eq (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U)
    (hd : deriv (fun s => P s - lam s • R s) t ≠ 0) :
    reflDir (fun s => P s - lam s • R s) 0 t = R t := by
  have hm := h.hasDerivAt_m ht
  rw [hm.deriv] at hd
  unfold reflDir
  rw [hm.deriv]
  simp only [sub_zero]
  have hMn := h.hnorm t ht
  have key := h.key ht
  have hne := h.hne t ht
  have hPe : P t = (P t - lam t • R t) + lam t • R t := by abel
  generalize P t - lam t • R t = M at hMn key hd hPe ⊢
  generalize ρ t • R t - (lam t • deriv R t + deriv lam t • R t) = W at key hd ⊢
  have hmn : ‖M‖ ≠ 0 := by rw [hMn]; exact (h.hpos t ht).ne'
  apply refl2
  · rw [norm_smul, norm_inv, norm_norm]; field_simp
  · exact h.hRn t ht
  · intro heq
    apply hne
    have : M = (T t - lam t) • R t := by
      rw [← hMn, ← heq, smul_smul, mul_inv_cancel₀ hmn, one_smul]
    rw [hPe, this, ← add_smul, sub_add_cancel]
  · exact hd
  · rw [← hMn] at key
    have e : ‖M‖⁻¹ • M - R t = ‖M‖⁻¹ • (M - ‖M‖ • R t) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hmn, one_smul]
    rw [e, inner_smul_right, key, mul_zero]

lemma CoreHyp.deriv_R_ne (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U)
    (hd : deriv (fun s => P s - lam s • R s) t ≠ 0) : deriv R t ≠ 0 := by
  intro h0
  have hm := h.hasDerivAt_m ht
  rw [hm.deriv] at hd
  have k := h.key ht
  rw [h0] at hd k
  simp only [smul_zero, zero_add] at hd k
  rw [← sub_smul] at hd k
  rw [inner_smul_left, inner_sub_right, inner_smul_right] at k
  simp only [conj_trivial] at k
  have hR1 : ⟪R t, R t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.hRn t ht]; norm_num
  rw [hR1] at k
  have hc : ρ t - deriv lam t ≠ 0 := by
    intro hc; apply hd; rw [hc, zero_smul]
  have k2 : ⟪R t, P t - lam t • R t⟫ = ‖R t‖ * ‖P t - lam t • R t‖ := by
    rw [h.hRn t ht, h.hnorm t ht, one_mul]
    have := (mul_eq_zero.mp k).resolve_left hc
    linarith
  rw [inner_eq_norm_mul_iff_real, h.hRn t ht, one_smul, h.hnorm t ht] at k2
  apply h.hne t ht
  calc P t = (P t - lam t • R t) + lam t • R t := by abel
    _ = T t • R t := by rw [← k2, ← add_smul, sub_add_cancel]

lemma CoreHyp.reflDir_hasDerivAt (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U)
    (hd : deriv (fun s => P s - lam s • R s) t ≠ 0) :
    HasDerivAt (reflDir (fun s => P s - lam s • R s) 0) (deriv R t) t := by
  apply (h.hR t ht).hasDerivAt.congr_of_eventuallyEq
  have h1 : ∀ᶠ s in 𝓝 t, deriv (fun s => P s - lam s • R s) s ≠ 0 :=
    (h.hcont t ht).eventually_ne hd
  filter_upwards [h1, h.isOpen.mem_nhds ht] with s hs1 hs2
  exact h.reflDir_eq hs2 hs1

lemma CoreHyp.isChar (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U)
    (hd : deriv (fun s => P s - lam s • R s) t ≠ 0) :
    IsCharPoint (fun s => P s - lam s • R s) 0 t (lam t) (P t) := by
  refine ⟨?_, deriv R t, h.reflDir_hasDerivAt ht hd, ρ t - deriv lam t, ?_⟩
  · rw [h.reflDir_eq ht hd]; show P t = (P t - lam t • R t) + lam t • R t; abel
  · rw [(h.hasDerivAt_m ht).deriv, h.reflDir_eq ht hd]; module

lemma CoreHyp.isChar_unique (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U)
    (hd : deriv (fun s => P s - lam s • R s) t ≠ 0) {α : ℝ} {p : Plane}
    (hc : IsCharPoint (fun s => P s - lam s • R s) 0 t α p) : p = P t := by
  obtain ⟨hp, r', hr', β, hβ⟩ := hc
  have e1 := hr'.unique (h.reflDir_hasDerivAt ht hd)
  subst e1
  rw [h.reflDir_eq ht hd] at hp hβ
  rw [(h.hasDerivAt_m ht).deriv] at hβ
  have hRR := h.inner_R_R' ht
  have hR'ne := h.deriv_R_ne ht hd
  have k := congrArg (fun z => ⟪z, deriv R t⟫) hβ
  simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, hRR,
    real_inner_self_eq_norm_sq] at k
  have hRR' : ⟪deriv R t, R t⟫ = 0 := by rw [real_inner_comm]; exact hRR
  have hn : ‖deriv R t‖ ^ 2 ≠ 0 := by positivity
  have hα : α = lam t := by
    have : (α - lam t) * ‖deriv R t‖ ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hn
    linarith
  rw [hp, hα]; show (P t - lam t • R t) + lam t • R t = P t; abel

lemma CoreHyp.deriv_zero (h : CoreHyp P R ρ T lam U) {t : ℝ} (ht : t ∈ U)
    (hd : deriv (fun s => P s - lam s • R s) t = 0) : deriv R t = 0 := by
  rw [(h.hasDerivAt_m ht).deriv] at hd
  have k := congrArg (fun z => ⟪z, deriv R t⟫) hd
  have hRR := h.inner_R_R' ht
  have hRR' : ⟪deriv R t, R t⟫ = 0 := by rw [real_inner_comm]; exact hRR
  simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, inner_zero_left,
    real_inner_self_eq_norm_sq] at k
  rw [hRR] at k
  have : lam t * ‖deriv R t‖ ^ 2 = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left (h.hlpos t ht).ne'
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

end Core

section Heart
variable (v : ℝ)

noncomputable def wf (θ : ℝ) : ℝ := v * Real.sin θ ^ 2
noncomputable def Qf (θ : ℝ) : ℝ := 4 * wf v θ ^ 2 + (4 * v - 1) * wf v θ + (4 * v ^ 2 - v)
noncomputable def gf (θ : ℝ) : ℝ := √(v * Qf v θ)
noncomputable def Xf (θ : ℝ) : ℝ := (√v * Real.sin θ) ^ 3
noncomputable def Yf (θ : ℝ) : ℝ := (wf v θ + Real.cos θ * gf v θ) / 2
noncomputable def V1 (θ : ℝ) : ℝ := 3 * √v ^ 3 * Real.sin θ * Real.cos θ
noncomputable def V2 (θ : ℝ) : ℝ :=
  (2 * v * Real.cos θ - gf v θ + v ^ 2 * (8 * wf v θ + 4 * v - 1) * Real.cos θ ^ 2 / gf v θ) / 2
noncomputable def Nf (θ : ℝ) : ℝ := √(V1 v θ ^ 2 + V2 v θ ^ 2)
noncomputable def Pf (θ : ℝ) : Plane := mk (Xf v θ) (Yf v θ)
noncomputable def Rf (θ : ℝ) : Plane := mk (V1 v θ / Nf v θ) (V2 v θ / Nf v θ)
noncomputable def ρf (θ : ℝ) : ℝ := Real.sin θ * Nf v θ

variable {v}

lemma wf_nonneg (hv : 1 < v) (θ : ℝ) : 0 ≤ wf v θ := by unfold wf; positivity

lemma Qf_pos (hv : 1 < v) (θ : ℝ) : 0 < Qf v θ := by
  unfold Qf
  have := wf_nonneg hv θ
  have h1 : 0 < 4 * v ^ 2 - v := by nlinarith
  have h2 : 0 ≤ (4 * v - 1) * wf v θ := mul_nonneg (by linarith) this
  positivity

lemma gf_pos (hv : 1 < v) (θ : ℝ) : 0 < gf v θ := by
  unfold gf; apply Real.sqrt_pos.mpr; have := Qf_pos hv θ; positivity

lemma gf_sq (hv : 1 < v) (θ : ℝ) : gf v θ ^ 2 = v * Qf v θ := by
  unfold gf; rw [Real.sq_sqrt]; have := Qf_pos hv θ; positivity

lemma Pf_heart (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) : Pf v θ ∈ heartCurve := by
  simp only [heartCurve, Pf, mk0, mk1, Set.mem_ofPred_eq]
  have hg := gf_sq hv θ
  have hsc := Real.sin_sq_add_cos_sq θ
  have hsv : √v ^ 2 = v := Real.sq_sqrt (by linarith)
  have hX : Xf v θ ^ 2 = wf v θ ^ 3 := by
    unfold Xf wf
    calc ((√v * Real.sin θ) ^ 3) ^ 2 = (√v ^ 2) ^ 3 * Real.sin θ ^ 6 := by ring
      _ = _ := by rw [hsv]; ring
  have hY : Xf v θ ^ 2 + Yf v θ ^ 2 - 1 = wf v θ * Yf v θ := by
    rw [hX]; unfold Yf
    have hc : Real.cos θ ^ 2 * gf v θ ^ 2 = (v - wf v θ) * Qf v θ := by
      rw [hg]; unfold wf; linear_combination (v * Qf v θ) * hsc
    have hQ : (v - wf v θ) * Qf v θ = -4 * wf v θ ^ 3 + wf v θ ^ 2 + 4 := by
      unfold Qf; linear_combination hv3
    linear_combination hc / 4 + hQ / 4
  rw [hY, mul_pow, hX]

lemma hasDerivAt_wf (θ : ℝ) :
    HasDerivAt (wf v) (2 * v * Real.sin θ * Real.cos θ) θ := by
  have := ((Real.hasDerivAt_sin θ).pow 2).const_mul v
  exact this.congr_deriv (by ring)

lemma hasDerivAt_Xf (θ : ℝ) : HasDerivAt (Xf v) (Real.sin θ * V1 v θ) θ := by
  have := (((Real.hasDerivAt_sin θ).const_mul (√v)).pow 3)
  exact this.congr_deriv (by unfold V1; ring)

lemma hasDerivAt_gf (hv : 1 < v) (θ : ℝ) :
    HasDerivAt (gf v) (v ^ 2 * (8 * wf v θ + 4 * v - 1) * Real.sin θ * Real.cos θ / gf v θ) θ := by
  have hw := hasDerivAt_wf (v := v) θ
  have hQ : HasDerivAt (fun θ => v * Qf v θ)
      (v * ((8 * wf v θ + 4 * v - 1) * (2 * v * Real.sin θ * Real.cos θ))) θ := by
    have := (((hw.pow 2).const_mul 4).add (hw.const_mul (4 * v - 1))).add_const (4 * v ^ 2 - v)
    have := this.const_mul v
    exact this.congr_deriv (by ring)
  have := hQ.sqrt (by have := Qf_pos hv θ; positivity)
  refine this.congr_deriv ?_
  have hg := gf_pos hv θ
  unfold gf at hg ⊢
  field_simp

lemma hasDerivAt_Yf (hv : 1 < v) (θ : ℝ) : HasDerivAt (Yf v) (Real.sin θ * V2 v θ) θ := by
  have := (((hasDerivAt_wf (v := v) θ).add ((Real.hasDerivAt_cos θ).mul (hasDerivAt_gf hv θ))).div_const 2)
  refine this.congr_deriv ?_
  have hg := (gf_pos hv θ).ne'
  unfold V2
  field_simp; ring

end Heart

lemma an_sqrt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (h : 0 < f x) :
    AnalyticAt ℝ (fun y => √(f y)) x := by
  have h1 : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y) / 2)) x := by
    have := hf.log h
    fun_prop
  apply h1.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf

lemma cube_root (x : ℝ) : ∃ r : ℝ, r ^ 3 = x := by
  rcases le_total 0 x with hx | hx
  · exact ⟨x ^ ((3:ℕ)⁻¹ : ℝ), Real.rpow_inv_natCast_pow hx (by norm_num)⟩
  · refine ⟨-((-x) ^ ((3:ℕ)⁻¹ : ℝ)), ?_⟩
    rw [neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]; ring

section Heart2
variable {v : ℝ}

lemma V_pos (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) : 0 < V1 v θ ^ 2 + V2 v θ ^ 2 := by
  have hsv : 0 < √v := Real.sqrt_pos.mpr (by linarith)
  by_cases hsc : Real.sin θ * Real.cos θ = 0
  · have hg := gf_pos hv θ
    rcases mul_eq_zero.mp hsc with hs | hc
    · have hc2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      have hw : wf v θ = 0 := by unfold wf; rw [hs]; ring
      have hg2 : gf v θ = 2 := by
        have := gf_sq hv θ
        unfold Qf at this; rw [hw] at this
        have h4 : gf v θ ^ 2 = 2 ^ 2 := by linear_combination this + hv3
        have h5 : (gf v θ - 2) * (gf v θ + 2) = 0 := by linear_combination h4
        rcases mul_eq_zero.mp h5 with h | h <;> linarith
      have : V2 v θ = v * Real.cos θ := by
        unfold V2; rw [hw, hg2, hc2]; linear_combination hv3 / 4
      have hcne : Real.cos θ ≠ 0 := by intro h; rw [h] at hc2; norm_num at hc2
      have : V2 v θ ≠ 0 := by rw [this]; exact mul_ne_zero (by linarith) hcne
      positivity
    · have : V2 v θ = - gf v θ / 2 := by unfold V2; rw [hc]; ring
      have : V2 v θ ≠ 0 := by rw [this]; linarith
      positivity
  · have : V1 v θ ≠ 0 := by
      unfold V1; rw [mul_assoc]; exact mul_ne_zero (by positivity) hsc
    positivity

lemma Nf_pos (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) : 0 < Nf v θ :=
  Real.sqrt_pos.mpr (V_pos hv hv3 θ)

lemma Nf_sq (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) :
    Nf v θ ^ 2 = V1 v θ ^ 2 + V2 v θ ^ 2 := Real.sq_sqrt (V_pos hv hv3 θ).le

lemma Rf_norm (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) : ‖Rf v θ‖ = 1 := by
  unfold Rf
  have h := norm_sq_eq (mk (V1 v θ / Nf v θ) (V2 v θ / Nf v θ))
  have hN := Nf_pos hv hv3 θ
  simp only [mk0, mk1] at h
  rw [div_pow, div_pow, ← add_div, ← Nf_sq hv hv3, div_self (by positivity)] at h
  have := norm_nonneg (mk (V1 v θ / Nf v θ) (V2 v θ / Nf v θ))
  nlinarith

lemma hasDerivAt_Pf (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) :
    HasDerivAt (Pf v) (ρf v θ • Rf v θ) θ := by
  refine (hasDerivAt_mk (hasDerivAt_Xf θ) (hasDerivAt_Yf hv θ)).congr_deriv ?_
  have hN := (Nf_pos hv hv3 θ).ne'
  apply ext2 <;> simp [Rf, ρf] <;> field_simp

lemma an_gf (hv : 1 < v) (θ : ℝ) : AnalyticAt ℝ (gf v) θ := by
  have := an_sqrt (f := fun θ => v * Qf v θ) (x := θ) (by unfold Qf wf; fun_prop)
    (by have := Qf_pos hv θ; positivity)
  exact this

lemma an_V1 (θ : ℝ) : AnalyticAt ℝ (V1 v) θ := by unfold V1; fun_prop

lemma an_V2 (hv : 1 < v) (θ : ℝ) : AnalyticAt ℝ (V2 v) θ := by
  have h1 := an_gf hv θ
  have h2 := (gf_pos hv θ).ne'
  have h3 : AnalyticAt ℝ (wf v) θ := by unfold wf; fun_prop
  unfold V2
  fun_prop (disch := assumption)

lemma an_Nf (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) : AnalyticAt ℝ (Nf v) θ := by
  have h1 := an_V1 (v := v) θ
  have h2 := an_V2 hv θ
  exact an_sqrt (f := fun θ => V1 v θ ^ 2 + V2 v θ ^ 2) (by fun_prop) (V_pos hv hv3 θ)

lemma an_R1 (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) :
    AnalyticAt ℝ (fun θ => V1 v θ / Nf v θ) θ := by
  have h1 := an_V1 (v := v) θ
  have h2 := an_Nf hv hv3 θ
  have h3 := (Nf_pos hv hv3 θ).ne'
  fun_prop (disch := assumption)

lemma an_R2 (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (θ : ℝ) :
    AnalyticAt ℝ (fun θ => V2 v θ / Nf v θ) θ := by
  have h1 := an_V2 hv θ
  have h2 := an_Nf hv hv3 θ
  have h3 := (Nf_pos hv hv3 θ).ne'
  fun_prop (disch := assumption)

end Heart2

lemma eq_of_sq_eq_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 = B ^ 2) : A = B := by
  rw [← Real.sqrt_sq hA, ← Real.sqrt_sq hB, h]

lemma Pf_surj {v : ℝ} (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) (p : Plane) (hp : p ∈ heartCurve) :
    ∃ θ ∈ Icc (-(Real.pi / 2)) (3 * Real.pi / 2), Pf v θ = p := by
  simp only [heartCurve, Set.mem_ofPred_eq] at hp
  set x := p 0 with hx
  set y := p 1 with hy
  obtain ⟨u, hu⟩ := cube_root x
  have h1 : x ^ 2 + y ^ 2 - 1 = u ^ 2 * y := by
    apply (Odd.pow_injective (n := 3) (R := ℝ) (by decide))
    simp only
    rw [hp, ← hu]; ring
  set w := u ^ 2 with hw
  have hx2 : x ^ 2 = w ^ 3 := by rw [← hu, hw]; ring
  have hsq : (2 * y - w) ^ 2 = (v - w) * (4 * w ^ 2 + (4 * v - 1) * w + (4 * v ^ 2 - v)) := by
    linear_combination 4 * h1 - 4 * hx2 - hv3
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hQ : 0 < 4 * w ^ 2 + (4 * v - 1) * w + (4 * v ^ 2 - v) := by
    have : 0 ≤ (4 * v - 1) * w := mul_nonneg (by linarith) hw0
    nlinarith
  have hwv : w ≤ v := by
    by_contra hc
    rw [not_le] at hc
    have : (v - w) * (4 * w ^ 2 + (4 * v - 1) * w + (4 * v ^ 2 - v)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hQ
    nlinarith [sq_nonneg (2 * y - w)]
  have hsv : 0 < √v := Real.sqrt_pos.mpr (by linarith)
  have hsv2 : √v ^ 2 = v := Real.sq_sqrt (by linarith)
  set s0 := u / √v with hs0
  have hs02 : s0 ^ 2 * v = w := by rw [hs0, div_pow, hsv2, hw]; field_simp
  have hs0le : s0 ^ 2 ≤ 1 := by
    by_contra hc; rw [not_le] at hc; nlinarith
  have hs0abs : -1 ≤ s0 ∧ s0 ≤ 1 := abs_le.mp (by
    have := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith : s0 * s0 ≤ 1); exact this)
  -- generic: for θ with sin θ = s0
  have gen : ∀ θ, Real.sin θ = s0 → Real.cos θ * gf v θ = 2 * y - w → Pf v θ = p := by
    intro θ hs hcg
    have hwf : wf v θ = w := by unfold wf; rw [hs, ← hs02]; ring
    apply ext2
    · simp only [Pf, mk0, Xf]; rw [hs, hs0, mul_div_cancel₀ _ hsv.ne', hu]
    · simp only [Pf, mk1, Yf]; rw [hwf, hcg]; ring
  have hcsq : ∀ θ, Real.sin θ = s0 → (Real.cos θ * gf v θ) ^ 2 = (2 * y - w) ^ 2 := by
    intro θ hs
    have hwf : wf v θ = w := by unfold wf; rw [hs, ← hs02]; ring
    rw [mul_pow, gf_sq hv, hsq, Real.cos_sq', hs]
    unfold Qf; rw [hwf, ← hs02]; ring
  set θ0 := Real.arcsin s0 with hθ0
  have hsin0 : Real.sin θ0 = s0 := Real.sin_arcsin hs0abs.1 hs0abs.2
  have hcos0 : 0 ≤ Real.cos θ0 := Real.cos_arcsin_nonneg s0
  have hlo := Real.neg_pi_div_two_le_arcsin s0
  have hhi := Real.arcsin_le_pi_div_two s0
  have hg0 := gf_pos hv θ0
  rcases le_total 0 (2 * y - w) with hpos | hneg
  · refine ⟨θ0, ⟨hlo, by linarith [Real.pi_pos]⟩, gen θ0 hsin0 ?_⟩
    exact eq_of_sq_eq_nonneg (by positivity) hpos (hcsq θ0 hsin0)
  · have hs1 : Real.sin (Real.pi - θ0) = s0 := by rw [Real.sin_pi_sub, hsin0]
    refine ⟨Real.pi - θ0, ⟨by linarith, by linarith⟩, gen _ hs1 ?_⟩
    have hc1 : Real.cos (Real.pi - θ0) = - Real.cos θ0 := Real.cos_pi_sub θ0
    have hg1 : gf v (Real.pi - θ0) = gf v θ0 := by
      unfold gf Qf wf; rw [hs1, hsin0]
    have := eq_of_sq_eq_nonneg (A := Real.cos θ0 * gf v θ0) (B := -(2 * y - w)) (by positivity)
      (by linarith) (by rw [neg_sq, ← hcsq θ0 hsin0])
    rw [hc1, hg1]; linarith

lemma alg {P R : Plane} {T lam : ℝ} (hR : ‖R‖ = 1) (hT : ‖P‖ < T)
    (hlam : lam = (T ^ 2 - ⟪P, P⟫) / (2 * (T - ⟪R, P⟫))) :
    0 < T - ⟪R, P⟫ ∧ 0 < lam ∧ 0 < T - lam ∧ ‖P - lam • R‖ = T - lam ∧ P ≠ T • R := by
  have hPP : ⟪P, P⟫ = ‖P‖ ^ 2 := real_inner_self_eq_norm_sq P
  have hRP : ⟪R, P⟫ ≤ ‖P‖ := by have := real_inner_le_norm R P; rw [hR, one_mul] at this; exact this
  have hP0 := norm_nonneg P
  have hD : 0 < T - ⟪R, P⟫ := by linarith
  have hnum : 0 < T ^ 2 - ⟪P, P⟫ := by rw [hPP]; nlinarith
  have hl : lam * (2 * (T - ⟪R, P⟫)) = T ^ 2 - ⟪P, P⟫ := by rw [hlam]; field_simp
  have hlpos : 0 < lam := by rw [hlam]; positivity
  have hTl : 0 < T - lam := by
    have h2 : 2 * (T - ⟪R, P⟫) * (T - lam) = T ^ 2 - 2 * T * ⟪R, P⟫ + ‖P‖ ^ 2 := by
      rw [← hPP]; linear_combination -hl
    have h3 : 0 < T ^ 2 - 2 * T * ⟪R, P⟫ + ‖P‖ ^ 2 := by nlinarith
    rw [← h2] at h3
    exact pos_of_mul_pos_right h3 (by linarith)
  refine ⟨hD, hlpos, hTl, ?_, ?_⟩
  · apply eq_of_sq_eq_nonneg (norm_nonneg _) hTl.le
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, hR, Real.norm_eq_abs, abs_of_pos hlpos,
      real_inner_comm, ← hPP]
    linear_combination hl
  · intro h
    have := congrArg norm h
    rw [norm_smul, hR, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith

lemma Xf_an {v : ℝ} (θ : ℝ) : AnalyticAt ℝ (Xf v) θ := by unfold Xf; fun_prop

lemma Yf_an {v : ℝ} (hv : 1 < v) (θ : ℝ) : AnalyticAt ℝ (Yf v) θ := by
  have := an_gf hv θ
  have h3 : AnalyticAt ℝ (wf v) θ := by unfold wf; fun_prop
  unfold Yf; fun_prop

lemma finite_R1 {v : ℝ} (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) :
    {θ ∈ Icc (-2:ℝ) 5 | deriv (fun θ => V1 v θ / Nf v θ) θ = 0}.Finite := by
  set f := fun θ => V1 v θ / Nf v θ with hf
  have han : AnalyticOnNhd ℝ f univ := fun θ _ => an_R1 hv hv3 θ
  by_contra hinf
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (fun x hx => hx.1)
  rw [accPt_iff_frequently] at hz
  have hfr : ∃ᶠ y in 𝓝[≠] z, deriv f y = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact hz.mono fun y hy => ⟨hy.2.2, hy.1⟩
  have h0 := han.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z) hfr
  have hconst := is_const_of_deriv_eq_zero (fun θ => (han θ (mem_univ θ)).differentiableAt)
    (fun θ => h0 (mem_univ θ)) (Real.pi / 2) (Real.pi / 4)
  simp only [hf, V1, Real.cos_pi_div_two, mul_zero, zero_div] at hconst
  have hs : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have hsv : 0 < √v := Real.sqrt_pos.mpr (by linarith)
  have hN := Nf_pos hv hv3 (Real.pi / 4)
  have : 0 < 3 * √v ^ 3 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) / Nf v (Real.pi / 4) := by
    positivity
  linarith

theorem main_aux {v : ℝ} (hv : 1 < v) (hv3 : 4 * v ^ 3 - v ^ 2 = 4) :
    ∃ (m : ℝ → Plane) (a b : ℝ) (L : Plane), IsPlaneCurve m a b ∧
      catacaustic m L a b (Set.Ici 0) = heartCurve ∧ catacaustic m L a b Set.univ = heartCurve := by
  have hPc : ContDiff ℝ ∞ (Pf v) := by
    unfold Pf
    exact contDiff_mk (AnalyticOnNhd.contDiff fun θ _ => Xf_an θ)
      (AnalyticOnNhd.contDiff fun θ _ => Yf_an hv θ)
  have hR1c : ContDiff ℝ ∞ (fun θ => V1 v θ / Nf v θ) :=
    AnalyticOnNhd.contDiff fun θ _ => an_R1 hv hv3 θ
  have hR2c : ContDiff ℝ ∞ (fun θ => V2 v θ / Nf v θ) :=
    AnalyticOnNhd.contDiff fun θ _ => an_R2 hv hv3 θ
  have hRc : ContDiff ℝ ∞ (Rf v) := by
    unfold Rf; exact contDiff_mk hR1c hR2c
  have hρc : ContDiff ℝ ∞ (ρf v) := by
    unfold ρf
    exact AnalyticOnNhd.contDiff fun θ _ => by have := an_Nf hv hv3 θ; fun_prop
  set S : ℝ → ℝ := fun θ => ∫ x in (0:ℝ)..θ, ρf v x with hSdef
  have hS : ∀ θ, HasDerivAt S (ρf v θ) θ := fun θ =>
    (hρc.continuous.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hSc : ContDiff ℝ ∞ S := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun θ => (hS θ).differentiableAt, ?_⟩
    rw [show deriv S = ρf v from funext fun θ => (hS θ).deriv]
    exact hρc
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 5)).exists_bound_of_continuousOn
    hPc.continuous.continuousOn
  obtain ⟨B', hB'⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 5)).exists_bound_of_continuousOn
    hSc.continuous.continuousOn
  set T : ℝ → ℝ := fun θ => B + B' + 1 + S θ with hTdef
  have hTc : ContDiff ℝ ∞ T := contDiff_const.add hSc
  set lam : ℝ → ℝ := fun θ => (T θ ^ 2 - ⟪Pf v θ, Pf v θ⟫) / (2 * (T θ - ⟪Rf v θ, Pf v θ⟫))
    with hlamdef
  have hTP : ∀ θ ∈ Icc (-2:ℝ) 5, ‖Pf v θ‖ < T θ := by
    intro θ hθ
    have h1 := hB θ hθ
    have h2 := hB' θ hθ
    rw [Real.norm_eq_abs] at h2
    have := neg_abs_le (S θ)
    simp only [hTdef]; linarith
  have halg : ∀ θ ∈ Icc (-2:ℝ) 5, 0 < T θ - ⟪Rf v θ, Pf v θ⟫ ∧ 0 < lam θ ∧ 0 < T θ - lam θ ∧
      ‖Pf v θ - lam θ • Rf v θ‖ = T θ - lam θ ∧ Pf v θ ≠ T θ • Rf v θ :=
    fun θ hθ => alg (Rf_norm hv hv3 θ) (hTP θ hθ) rfl
  have hlamC : ContDiffOn ℝ ∞ lam (Icc (-2:ℝ) 5) := by
    apply ContDiffOn.div
    · exact ((hTc.pow 2).sub (hPc.inner ℝ hPc)).contDiffOn
    · exact (contDiff_const.mul (hTc.sub (hRc.inner ℝ hPc))).contDiffOn
    · intro θ hθ; have := (halg θ hθ).1; positivity
  set m : ℝ → Plane := fun s => Pf v s - lam s • Rf v s with hmdef
  have hmC : ContDiffOn ℝ ∞ m (Icc (-2:ℝ) 5) :=
    hPc.contDiffOn.sub (hlamC.smul hRc.contDiffOn)
  have hIoo : ∀ t ∈ Ioo (-2:ℝ) 5, Icc (-2:ℝ) 5 ∈ 𝓝 t := fun t ht => Icc_mem_nhds ht.1 ht.2
  have hcore : CoreHyp (Pf v) (Rf v) (ρf v) T lam (Ioo (-2:ℝ) 5) := by
    refine ⟨isOpen_Ioo, fun t _ => hasDerivAt_Pf hv hv3 t, fun t _ => (hS t).const_add _,
      fun t _ => hRc.differentiable (by simp) t,
      fun t ht => ((hlamC.contDiffAt (hIoo t ht)).differentiableAt (by simp)),
      fun t _ => Rf_norm hv hv3 t,
      fun t ht => (halg t (Ioo_subset_Icc_self ht)).2.2.2.1,
      fun t ht => (halg t (Ioo_subset_Icc_self ht)).2.2.1,
      fun t ht => (halg t (Ioo_subset_Icc_self ht)).2.1,
      fun t ht => (halg t (Ioo_subset_Icc_self ht)).2.2.2.2, ?_⟩
    intro t ht
    have := (hmC.contDiffAt (hIoo t ht)).continuousAt_fderiv (by simp)
    exact this.clm_apply continuousAt_const
  -- singular parameters
  have hZ : {t ∈ Ioo (-2:ℝ) 5 | deriv m t = 0}.Finite := by
    apply (finite_R1 hv hv3).subset
    rintro t ⟨ht, hd⟩
    refine ⟨Ioo_subset_Icc_self ht, ?_⟩
    have h1 := hcore.deriv_zero ht hd
    have h2 : HasDerivAt (Rf v) (mk (deriv (fun θ => V1 v θ / Nf v θ) t)
        (deriv (fun θ => V2 v θ / Nf v θ) t)) t :=
      hasDerivAt_mk (hR1c.differentiable (by simp) t).hasDerivAt
        (hR2c.differentiable (by simp) t).hasDerivAt
    rw [h2.deriv] at h1
    simpa using congrArg (fun p : Plane => p 0) h1
  have hcl : ∀ A : Set ℝ, (∀ t ∈ Ioo (-2:ℝ) 5, lam t ∈ A) →
      catacaustic m 0 (-2) 5 A = heartCurve := by
    intro A hA
    unfold catacaustic
    apply Subset.antisymm
    · apply closure_minimal
      · rintro p ⟨t, ht, hd, -, α, -, hc⟩
        rw [hcore.isChar_unique ht hd hc]
        exact Pf_heart hv hv3 t
      · have : heartCurve = {p : Plane | (p 0 ^ 2 + p 1 ^ 2 - 1) ^ 3 = p 0 ^ 2 * p 1 ^ 3} := rfl
        rw [this]
        apply isClosed_eq <;> fun_prop
    · intro p hp
      obtain ⟨θ, hθ, rfl⟩ := Pf_surj hv hv3 p hp
      have hθ' : θ ∈ Ioo (-2:ℝ) 5 := ⟨by linarith [hθ.1, Real.pi_lt_d2],
        by linarith [hθ.2, Real.pi_lt_d2]⟩
      have hd : Dense ({t ∈ Ioo (-2:ℝ) 5 | deriv m t = 0})ᶜ := hZ.countable.dense_compl ℝ
      have h1 := hd.open_subset_closure_inter isOpen_Ioo hθ'
      have h2 := (hPc.continuous.continuousWithinAt).mem_closure_image h1
      refine closure_mono ?_ h2
      rintro _ ⟨t, ⟨ht, htZ⟩, rfl⟩
      have hd' : deriv m t ≠ 0 := fun h => htZ ⟨ht, h⟩
      refine ⟨t, ht, hd', ?_, lam t, hA t ht, hcore.isChar ht hd'⟩
      have := (halg t (Ioo_subset_Icc_self ht)).2.2
      intro h0
      have h3 : ‖m t‖ = 0 := by rw [h0, norm_zero]
      simp only [hmdef] at h3
      rw [this.2.1] at h3
      linarith [this.1]
  refine ⟨m, -2, 5, 0, ⟨by norm_num, hmC, hZ⟩, hcl _ ?_, hcl _ fun _ _ => mem_univ _⟩
  intro t ht
  exact le_of_lt (halg t (Ioo_subset_Icc_self ht)).2.1

end OMA.S_mo_464148.Aux

theorem OMA.solution : type_of% @OMA.S_mo_464148.main := by
  obtain ⟨v, hv, hv3⟩ : ∃ v ∈ Icc (1:ℝ) 2, 4 * v ^ 3 - v ^ 2 = 4 := by
    have := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
      (f := fun v : ℝ => 4 * v ^ 3 - v ^ 2) (by fun_prop)
    exact this ⟨by norm_num, by norm_num⟩
  have hv1 : 1 < v := by
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h] at hv3; norm_num at hv3
    · exact h
  exact OMA.S_mo_464148.Aux.main_aux hv1 hv3
