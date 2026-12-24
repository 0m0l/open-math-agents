import OMAStatements.S_mo_390272

open scoped ContDiff
open Set MeasureTheory

namespace OMA.X390272

abbrev E := OMA.S_mo_390272.E
abbrev Alt (k : ℕ) := OMA.S_mo_390272.Alt k

/-- one-form f dg -/
noncomputable def eta (f g : E → ℝ) (p : E) : Alt 1 :=
  f p • ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
    (fderiv ℝ g p)

lemma eta_apply (f g : E → ℝ) (p : E) (v : Fin 1 → E) :
    eta f g p v = f p * fderiv ℝ g p (v 0) := by
  simp [eta, ContinuousAlternatingMap.ofSubsingletonLIE]

lemma eta_contDiff {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (eta f g) := by
  unfold eta
  refine hf.smul ?_
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).contDiff.comp
    (hg.fderiv_right (m := ∞) (by simp))

lemma extDeriv_eta {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p v w : E) :
    extDeriv (eta f g) p ![v, w] =
      fderiv ℝ f p v * fderiv ℝ g p w - fderiv ℝ f p w * fderiv ℝ g p v := by
  have h1 : DifferentiableAt ℝ (eta f g) p :=
    (eta_contDiff hf hg).differentiable (by simp) p
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) (by simp)
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) p := hg'.differentiable (by simp) p
  have hfd : DifferentiableAt ℝ f p := hf.differentiable (by simp) p
  have hs : IsSymmSndFDerivAt ℝ g p :=
    hg.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)
  have key : ∀ a b : E, fderiv ℝ (fun y => f y * fderiv ℝ g y a) p b =
      fderiv ℝ f p b * fderiv ℝ g p a + f p * fderiv ℝ (fderiv ℝ g) p b a := by
    intro a b
    have h2 : HasFDerivAt (fun y => fderiv ℝ g y a)
        ((ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp p hgd.hasFDerivAt
    have h3 := (hfd.hasFDerivAt.mul h2).fderiv
    have h4 : (f * fun y => fderiv ℝ g y a) = fun y => f y * fderiv ℝ g y a := rfl
    rw [h4] at h3
    rw [h3]
    simp
    ring
  rw [extDeriv_apply h1]
  simp only [eta_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  have e0 : ((0 : Fin 2).removeNth ![v, w] : Fin 1 → E) 0 = w := by simp [Fin.removeNth]
  have e1 : ((1 : Fin 2).removeNth ![v, w] : Fin 1 → E) 0 = v := by simp [Fin.removeNth]
  have e1' : ((Fin.succ 0 : Fin 2).removeNth ![v, w] : Fin 1 → E) 0 = v := e1
  rw [e0, e1', key, key]
  have := hs v w
  simp
  rw [this]
  ring


/-! ### Explicit functions -/

noncomputable def th (ε t : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition (ε * t)
noncomputable def sg (r : ℝ) : ℝ := Real.pi * (1 - Real.smoothTransition (r - 1))
noncomputable def ch (r : ℝ) : ℝ := 1 - Real.smoothTransition (4 * r - 2)
noncomputable def rho (p : E) : ℝ := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

noncomputable def RS (c n A B s x y : ℝ) : ℝ := c * s + n * B * y + (1 - c) * (A * s + B * x) * A
noncomputable def RX (c n A B s x y : ℝ) : ℝ := c * x - n * A * y + (1 - c) * (A * s + B * x) * B
noncomputable def RY (c n A B s x y : ℝ) : ℝ := c * y + n * (A * x - B * s)

noncomputable def f0 (p : E) : ℝ := p 0
noncomputable def f1 (p : E) : ℝ := p 1
noncomputable def fS (ε : ℝ) (p : E) : ℝ :=
  RS (Real.cos (th ε (p 0))) (Real.sin (th ε (p 0))) (Real.cos (sg (rho p)))
    (Real.sin (sg (rho p))) (p 1) (p 2) (p 3)
    - deriv (th ε) (p 0) * ch (rho p) * (p 2 ^ 2 + p 3 ^ 2)
noncomputable def fX (ε : ℝ) (p : E) : ℝ :=
  RX (Real.cos (th ε (p 0))) (Real.sin (th ε (p 0))) (Real.cos (sg (rho p)))
    (Real.sin (sg (rho p))) (p 1) (p 2) (p 3)
noncomputable def fY (ε : ℝ) (p : E) : ℝ :=
  RY (Real.cos (th ε (p 0))) (Real.sin (th ε (p 0))) (Real.cos (sg (rho p)))
    (Real.sin (sg (rho p))) (p 1) (p 2) (p 3)
noncomputable def hX (ε : ℝ) (p : E) : ℝ :=
  Real.cos (th ε (p 0)) * p 2 - Real.sin (th ε (p 0)) * p 3
noncomputable def hY (ε : ℝ) (p : E) : ℝ :=
  Real.cos (th ε (p 0)) * p 3 + Real.sin (th ε (p 0)) * p 2

lemma coord_contDiff (i : Fin 4) : ContDiff ℝ ∞ (fun p : E => p i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff

lemma sT_contDiff : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff

lemma th_contDiff (ε : ℝ) : ContDiff ℝ ∞ (th ε) := by
  unfold th
  exact contDiff_const.mul (sT_contDiff.comp (contDiff_const.mul contDiff_id))

lemma dth_contDiff (ε : ℝ) : ContDiff ℝ ∞ (deriv (th ε)) := by
  have := th_contDiff ε
  exact (contDiff_infty_iff_deriv.1 this).2

lemma sg_contDiff : ContDiff ℝ ∞ sg := by
  unfold sg
  exact contDiff_const.mul (contDiff_const.sub (sT_contDiff.comp (contDiff_id.sub contDiff_const)))

lemma ch_contDiff : ContDiff ℝ ∞ ch := by
  unfold ch
  exact contDiff_const.sub (sT_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma rho_contDiff : ContDiff ℝ ∞ rho := by
  unfold rho
  exact (((coord_contDiff 1).pow 2).add ((coord_contDiff 2).pow 2)).add ((coord_contDiff 3).pow 2)

lemma cth_contDiff (ε : ℝ) : ContDiff ℝ ∞ (fun p : E => Real.cos (th ε (p 0))) :=
  Real.contDiff_cos.comp ((th_contDiff ε).comp (coord_contDiff 0))
lemma nth_contDiff (ε : ℝ) : ContDiff ℝ ∞ (fun p : E => Real.sin (th ε (p 0))) :=
  Real.contDiff_sin.comp ((th_contDiff ε).comp (coord_contDiff 0))
lemma csg_contDiff : ContDiff ℝ ∞ (fun p : E => Real.cos (sg (rho p))) :=
  Real.contDiff_cos.comp (sg_contDiff.comp rho_contDiff)
lemma nsg_contDiff : ContDiff ℝ ∞ (fun p : E => Real.sin (sg (rho p))) :=
  Real.contDiff_sin.comp (sg_contDiff.comp rho_contDiff)

lemma f0_contDiff : ContDiff ℝ ∞ f0 := coord_contDiff 0
lemma f1_contDiff : ContDiff ℝ ∞ f1 := coord_contDiff 1

lemma fS_contDiff (ε : ℝ) : ContDiff ℝ ∞ (fS ε) := by
  have a1 := cth_contDiff ε
  have a2 := nth_contDiff ε
  have a3 := csg_contDiff
  have a4 := nsg_contDiff
  have b1 := coord_contDiff 1
  have b2 := coord_contDiff 2
  have b3 := coord_contDiff 3
  have d : ContDiff ℝ ∞ (fun p : E => deriv (th ε) (p 0)) := (dth_contDiff ε).comp (coord_contDiff 0)
  have e : ContDiff ℝ ∞ (fun p : E => ch (rho p)) := ch_contDiff.comp rho_contDiff
  unfold fS RS
  exact (((a1.mul b1).add ((a2.mul a4).mul b3)).add
    (((contDiff_const.sub a1).mul ((a3.mul b1).add (a4.mul b2))).mul a3)).sub
    ((d.mul e).mul ((b2.pow 2).add (b3.pow 2)))

lemma fX_contDiff (ε : ℝ) : ContDiff ℝ ∞ (fX ε) := by
  have a1 := cth_contDiff ε
  have a2 := nth_contDiff ε
  have a3 := csg_contDiff
  have a4 := nsg_contDiff
  have b1 := coord_contDiff 1
  have b2 := coord_contDiff 2
  have b3 := coord_contDiff 3
  unfold fX RX
  exact ((a1.mul b2).sub ((a2.mul a3).mul b3)).add
    (((contDiff_const.sub a1).mul ((a3.mul b1).add (a4.mul b2))).mul a4)

lemma fY_contDiff (ε : ℝ) : ContDiff ℝ ∞ (fY ε) := by
  have a1 := cth_contDiff ε
  have a2 := nth_contDiff ε
  have a3 := csg_contDiff
  have a4 := nsg_contDiff
  have b1 := coord_contDiff 1
  have b2 := coord_contDiff 2
  have b3 := coord_contDiff 3
  unfold fY RY
  exact (a1.mul b3).add (a2.mul ((a3.mul b2).sub (a4.mul b1)))

lemma hX_contDiff (ε : ℝ) : ContDiff ℝ ∞ (hX ε) :=
  ((cth_contDiff ε).mul (coord_contDiff 2)).sub ((nth_contDiff ε).mul (coord_contDiff 3))
lemma hY_contDiff (ε : ℝ) : ContDiff ℝ ∞ (hY ε) :=
  ((cth_contDiff ε).mul (coord_contDiff 3)).add ((nth_contDiff ε).mul (coord_contDiff 2))

/-! ### Forms -/

noncomputable def prim (a b c d : E → ℝ) (p : E) : Alt 1 := eta a b p + eta c d p

lemma prim_contDiff {a b c d : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (prim a b c d) :=
  (eta_contDiff ha hb).add (eta_contDiff hc hd)

lemma extDeriv_contDiff {α : E → Alt 1} (h : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (extDeriv α) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ α) := h.fderiv_right (m := ∞) (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp h1

lemma extDeriv_prim {a b c d : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (p v w : E) :
    extDeriv (prim a b c d) p ![v, w] =
      (fderiv ℝ a p v * fderiv ℝ b p w - fderiv ℝ a p w * fderiv ℝ b p v) +
      (fderiv ℝ c p v * fderiv ℝ d p w - fderiv ℝ c p w * fderiv ℝ d p v) := by
  have h1 : DifferentiableAt ℝ (eta a b) p := (eta_contDiff ha hb).differentiable (by simp) p
  have h2 : DifferentiableAt ℝ (eta c d) p := (eta_contDiff hc hd).differentiable (by simp) p
  have h3 : extDeriv (prim a b c d) p = extDeriv (eta a b) p + extDeriv (eta c d) p :=
    extDeriv_fun_add h1 h2
  rw [h3, ContinuousAlternatingMap.add_apply, extDeriv_eta ha hb, extDeriv_eta hc hd]

noncomputable def om0 (ε : ℝ) : E → Alt 2 := extDeriv (prim f0 (fS ε) (fX ε) (fY ε))
noncomputable def om1 (ε : ℝ) : E → Alt 2 := extDeriv (prim f0 f1 (hX ε) (hY ε))

lemma nondeg_of_inj (a b c d : E →L[ℝ] ℝ)
    (hinj : ∀ v, a v = 0 → b v = 0 → c v = 0 → d v = 0 → v = 0) (v : E)
    (h : ∀ w, (a v * b w - a w * b v) + (c v * d w - c w * d v) = 0) : v = 0 := by
  let L : E →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi ![a.toLinearMap, b.toLinearMap, c.toLinearMap, d.toLinearMap]
  have L0 : ∀ w, L w 0 = a w := fun w => rfl
  have L1 : ∀ w, L w 1 = b w := fun w => rfl
  have L2 : ∀ w, L w 2 = c w := fun w => rfl
  have L3 : ∀ w, L w 3 = d w := fun w => rfl
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact hinj w (by rw [← L0, hw]; rfl) (by rw [← L1, hw]; rfl) (by rw [← L2, hw]; rfl)
      (by rw [← L3, hw]; rfl)
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi
  obtain ⟨w, hw⟩ := hs ![- b v, a v, - d v, c v]
  have h1 := h w
  rw [← L0 w, ← L1 w, ← L2 w, ← L3 w, hw] at h1
  simp at h1
  have ha : a v = 0 := by nlinarith [sq_nonneg (a v), sq_nonneg (b v), sq_nonneg (c v), sq_nonneg (d v)]
  have hb : b v = 0 := by nlinarith [sq_nonneg (a v), sq_nonneg (b v), sq_nonneg (c v), sq_nonneg (d v)]
  have hc : c v = 0 := by nlinarith [sq_nonneg (a v), sq_nonneg (b v), sq_nonneg (c v), sq_nonneg (d v)]
  have hd : d v = 0 := by nlinarith [sq_nonneg (a v), sq_nonneg (b v), sq_nonneg (c v), sq_nonneg (d v)]
  exact hinj v ha hb hc hd

/-! ### Directional derivatives -/

lemma fderiv_line {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {p v : E} {d : ℝ}
    (h : HasDerivAt (fun τ : ℝ => f (p + τ • v)) d 0) : fderiv ℝ f p v = d := by
  have h1 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa using (hf.differentiable (by simp) p).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  exact (h1.comp_hasDerivAt (0 : ℝ) h2).unique h

lemma coord_line (p v : E) (i : Fin 4) : HasDerivAt (fun τ : ℝ => (p + τ • v) i) (v i) 0 := by
  have : HasDerivAt (fun τ : ℝ => p i + τ * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  simpa using this

lemma hcomp {h u : ℝ → ℝ} {h' u' a : ℝ} (hh : HasDerivAt h h' a) (hu : HasDerivAt u u' 0)
    (ha : u 0 = a) : HasDerivAt (fun τ => h (u τ)) (h' * u') 0 := by
  subst ha
  exact hh.comp 0 hu

lemma rho_line (p v : E) : HasDerivAt (fun τ : ℝ => rho (p + τ • v))
    (2 * (p 1 * v 1 + p 2 * v 2 + p 3 * v 3)) 0 := by
  have h1 := (coord_line p v 1).pow 2
  have h2 := (coord_line p v 2).pow 2
  have h3 := (coord_line p v 3).pow 2
  have := (h1.add h2).add h3
  refine this.congr_deriv ?_
  simp
  ring

lemma th_line (ε : ℝ) (p v : E) : HasDerivAt (fun τ : ℝ => th ε ((p + τ • v) 0))
    (deriv (th ε) (p 0) * v 0) 0 :=
  hcomp ((th_contDiff ε).differentiable (by simp) (p 0)).hasDerivAt (coord_line p v 0) (by simp)

lemma sg_line (p v : E) : HasDerivAt (fun τ : ℝ => sg (rho (p + τ • v)))
    (deriv sg (rho p) * (2 * (p 1 * v 1 + p 2 * v 2 + p 3 * v 3))) 0 :=
  hcomp (sg_contDiff.differentiable (by simp) (rho p)).hasDerivAt (rho_line p v) (by simp)

lemma ch_line (p v : E) : HasDerivAt (fun τ : ℝ => ch (rho (p + τ • v)))
    (deriv ch (rho p) * (2 * (p 1 * v 1 + p 2 * v 2 + p 3 * v 3))) 0 :=
  hcomp (ch_contDiff.differentiable (by simp) (rho p)).hasDerivAt (rho_line p v) (by simp)

lemma dth_line (ε : ℝ) (p v : E) : HasDerivAt (fun τ : ℝ => deriv (th ε) ((p + τ • v) 0))
    (deriv (deriv (th ε)) (p 0) * v 0) 0 :=
  hcomp ((dth_contDiff ε).differentiable (by simp) (p 0)).hasDerivAt (coord_line p v 0) (by simp)

lemma fS_line (ε : ℝ) (p v : E) {c n A B dt ds dth ddth h dh m : ℝ}
    (hc : c = Real.cos (th ε (p 0))) (hn : n = Real.sin (th ε (p 0)))
    (hA : A = Real.cos (sg (rho p))) (hB : B = Real.sin (sg (rho p)))
    (hdth : dth = deriv (th ε) (p 0)) (hddth : ddth = deriv (deriv (th ε)) (p 0))
    (hm : m = 2 * (p 1 * v 1 + p 2 * v 2 + p 3 * v 3))
    (hh : h = ch (rho p)) (hdh : dh = deriv ch (rho p) * m)
    (hdt : dt = dth * v 0) (hds : ds = deriv sg (rho p) * m) :
    fderiv ℝ (fS ε) p v =
      (-n * dt) * p 1 + c * v 1 + (c * dt * B + n * (A * ds)) * p 3 + n * B * v 3
      + ((n * dt) * (A * p 1 + B * p 2)
          + (1 - c) * ((-B * ds) * p 1 + A * v 1 + (A * ds) * p 2 + B * v 2)) * A
      + (1 - c) * (A * p 1 + B * p 2) * (-B * ds)
      - ((ddth * v 0 * h + dth * dh) * (p 2 ^ 2 + p 3 ^ 2)
          + dth * h * (2 * p 2 * v 2 + 2 * p 3 * v 3)) := by
  subst hc hn hA hB hdt hds hdh hh hdth hddth hm
  apply fderiv_line (fS_contDiff ε)
  have t1 := (th_line ε p v).cos
  have t2 := (th_line ε p v).sin
  have t3 := (sg_line p v).cos
  have t4 := (sg_line p v).sin
  have b1 := coord_line p v 1
  have b2 := coord_line p v 2
  have b3 := coord_line p v 3
  have d := dth_line ε p v
  have e := ch_line p v
  have := (((t1.mul b1).add ((t2.mul t4).mul b3)).add
    (((t1.const_sub 1).mul ((t3.mul b1).add (t4.mul b2))).mul t3)).sub
    ((d.mul e).mul ((b2.pow 2).add (b3.pow 2)))
  refine this.congr_deriv ?_
  simp
  ring

lemma fX_line (ε : ℝ) (p v : E) {c n A B dt ds m : ℝ}
    (hc : c = Real.cos (th ε (p 0))) (hn : n = Real.sin (th ε (p 0)))
    (hA : A = Real.cos (sg (rho p))) (hB : B = Real.sin (sg (rho p)))
    (hm : m = 2 * (p 1 * v 1 + p 2 * v 2 + p 3 * v 3))
    (hdt : dt = deriv (th ε) (p 0) * v 0) (hds : ds = deriv sg (rho p) * m) :
    fderiv ℝ (fX ε) p v =
      (-n * dt) * p 2 + c * v 2 - (c * dt * A + n * (-B * ds)) * p 3 - n * A * v 3
      + ((n * dt) * (A * p 1 + B * p 2)
          + (1 - c) * ((-B * ds) * p 1 + A * v 1 + (A * ds) * p 2 + B * v 2)) * B
      + (1 - c) * (A * p 1 + B * p 2) * (A * ds) := by
  subst hc hn hA hB hdt hds hm
  apply fderiv_line (fX_contDiff ε)
  have t1 := (th_line ε p v).cos
  have t2 := (th_line ε p v).sin
  have t3 := (sg_line p v).cos
  have t4 := (sg_line p v).sin
  have b1 := coord_line p v 1
  have b2 := coord_line p v 2
  have b3 := coord_line p v 3
  have := ((t1.mul b2).sub ((t2.mul t3).mul b3)).add
    (((t1.const_sub 1).mul ((t3.mul b1).add (t4.mul b2))).mul t4)
  refine this.congr_deriv ?_
  simp
  ring

lemma fY_line (ε : ℝ) (p v : E) {c n A B dt ds m : ℝ}
    (hc : c = Real.cos (th ε (p 0))) (hn : n = Real.sin (th ε (p 0)))
    (hA : A = Real.cos (sg (rho p))) (hB : B = Real.sin (sg (rho p)))
    (hm : m = 2 * (p 1 * v 1 + p 2 * v 2 + p 3 * v 3))
    (hdt : dt = deriv (th ε) (p 0) * v 0) (hds : ds = deriv sg (rho p) * m) :
    fderiv ℝ (fY ε) p v =
      (-n * dt) * p 3 + c * v 3 + (c * dt) * (A * p 2 - B * p 1)
      + n * ((-B * ds) * p 2 + A * v 2 - (A * ds) * p 1 - B * v 1) := by
  subst hc hn hA hB hdt hds hm
  apply fderiv_line (fY_contDiff ε)
  have t1 := (th_line ε p v).cos
  have t2 := (th_line ε p v).sin
  have t3 := (sg_line p v).cos
  have t4 := (sg_line p v).sin
  have b1 := coord_line p v 1
  have b2 := coord_line p v 2
  have b3 := coord_line p v 3
  have := (t1.mul b3).add (t2.mul ((t3.mul b2).sub (t4.mul b1)))
  refine this.congr_deriv ?_
  simp
  ring

lemma f0_line (p v : E) : fderiv ℝ f0 p v = v 0 := fderiv_line f0_contDiff (coord_line p v 0)
lemma f1_line (p v : E) : fderiv ℝ f1 p v = v 1 := fderiv_line f1_contDiff (coord_line p v 1)

lemma hX_line (ε : ℝ) (p v : E) {c n dt : ℝ}
    (hc : c = Real.cos (th ε (p 0))) (hn : n = Real.sin (th ε (p 0)))
    (hdt : dt = deriv (th ε) (p 0) * v 0) :
    fderiv ℝ (hX ε) p v = (-n * dt) * p 2 + c * v 2 - (c * dt * p 3 + n * v 3) := by
  subst hc hn hdt
  apply fderiv_line (hX_contDiff ε)
  have := ((th_line ε p v).cos.mul (coord_line p v 2)).sub
    ((th_line ε p v).sin.mul (coord_line p v 3))
  refine this.congr_deriv ?_
  simp

lemma hY_line (ε : ℝ) (p v : E) {c n dt : ℝ}
    (hc : c = Real.cos (th ε (p 0))) (hn : n = Real.sin (th ε (p 0)))
    (hdt : dt = deriv (th ε) (p 0) * v 0) :
    fderiv ℝ (hY ε) p v = (-n * dt) * p 3 + c * v 3 + (c * dt * p 2 + n * v 2) := by
  subst hc hn hdt
  apply fderiv_line (hY_contDiff ε)
  have := ((th_line ε p v).cos.mul (coord_line p v 3)).add
    ((th_line ε p v).sin.mul (coord_line p v 2))
  refine this.congr_deriv ?_
  simp


/-! ### Values of the cut-off functions -/

lemma sg_small {r : ℝ} (h : r ≤ 1) : sg r = Real.pi := by
  unfold sg
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring
lemma sg_big {r : ℝ} (h : 2 ≤ r) : sg r = 0 := by
  unfold sg
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring
lemma ch_small {r : ℝ} (h : r ≤ 1 / 2) : ch r = 1 := by
  unfold ch
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring
lemma ch_big {r : ℝ} (h : 3 / 4 ≤ r) : ch r = 0 := by
  unfold ch
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring
lemma th_small {ε t : ℝ} (h : ε * t ≤ 0) : th ε t = 0 := by
  unfold th
  rw [Real.smoothTransition.zero_of_nonpos h]
  ring
lemma th_big {ε t : ℝ} (h : 1 ≤ ε * t) : th ε t = 2 * Real.pi := by
  unfold th
  rw [Real.smoothTransition.one_of_one_le h]
  ring

lemma deriv_const_of {f : ℝ → ℝ} {c x : ℝ} {s : Set ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (h : ∀ y ∈ s, f y = c) : deriv f x = 0 := by
  have : f =ᶠ[nhds x] fun _ => c := by
    filter_upwards [hs.mem_nhds hx] with y hy using h y hy
  rw [this.deriv_eq]
  simp

lemma dsg_small {r : ℝ} (h : r < 1) : deriv sg r = 0 :=
  deriv_const_of isOpen_Iio h (fun _ hy => sg_small (le_of_lt hy))
lemma dsg_big {r : ℝ} (h : 2 < r) : deriv sg r = 0 :=
  deriv_const_of isOpen_Ioi h (fun _ hy => sg_big (le_of_lt hy))
lemma dch_small {r : ℝ} (h : r < 1 / 2) : deriv ch r = 0 :=
  deriv_const_of isOpen_Iio h (fun _ hy => ch_small (le_of_lt hy))
lemma dch_big {r : ℝ} (h : 3 / 4 < r) : deriv ch r = 0 :=
  deriv_const_of isOpen_Ioi h (fun _ hy => ch_big (le_of_lt hy))
lemma dth_small {ε t : ℝ} (h : ε * t < 0) : deriv (th ε) t = 0 :=
  deriv_const_of (s := {t | ε * t < 0}) (isOpen_lt (by fun_prop) (by fun_prop)) h
    (fun _ hy => th_small (le_of_lt hy))
lemma dth_big {ε t : ℝ} (h : 1 < ε * t) : deriv (th ε) t = 0 :=
  deriv_const_of (s := {t | 1 < ε * t}) (isOpen_lt (by fun_prop) (by fun_prop)) h
    (fun _ hy => th_big (le_of_lt hy))

lemma dT_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : ContinuousOn (deriv Real.smoothTransition) (Icc 0 1) :=
    ((contDiff_infty_iff_deriv.1 sT_contDiff).2.continuous).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases h0 : x < 0
  · rw [deriv_const_of (c := 0) isOpen_Iio h0
      (fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy))]
    simp
  by_cases h1 : 1 < x
  · rw [deriv_const_of (c := 1) isOpen_Ioi h1
      (fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy))]
    simp
  exact (hC x ⟨not_lt.1 h0, not_lt.1 h1⟩).trans (le_max_left _ _)

lemma dth_eq (ε t : ℝ) :
    deriv (th ε) t = 2 * Real.pi * (deriv Real.smoothTransition (ε * t) * ε) := by
  have h1 : HasDerivAt (fun t : ℝ => ε * t) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  have h2 := (sT_contDiff.differentiable (by simp) (ε * t)).hasDerivAt
  exact ((h2.comp t h1).const_mul (2 * Real.pi)).deriv

lemma dch_eq (r : ℝ) : deriv ch r = -(deriv Real.smoothTransition (4 * r - 2) * 4) := by
  have h1 : HasDerivAt (fun r : ℝ => 4 * r - 2) 4 r := by
    simpa using ((hasDerivAt_id r).const_mul 4).sub_const 2
  have h2 := (sT_contDiff.differentiable (by simp) (4 * r - 2)).hasDerivAt
  exact ((h2.comp r h1).const_sub 1).deriv

lemma dsg_eq (r : ℝ) : deriv sg r = -(Real.pi * deriv Real.smoothTransition (r - 1)) := by
  have h1 : HasDerivAt (fun r : ℝ => r - 1) 1 r := by
    simpa using (hasDerivAt_id r).sub_const 1
  have h2 := (sT_contDiff.differentiable (by simp) (r - 1)).hasDerivAt
  have := (((h2.comp r h1).const_sub 1).const_mul Real.pi).deriv
  rw [show deriv sg r = _ from this]
  ring

lemma exists_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ t r, |deriv (th ε) t * deriv ch r| < 1 / 2 := by
  obtain ⟨C, hC0, hC⟩ := dT_bound
  have hpi := Real.pi_pos
  have hD : 0 < 16 * Real.pi * C ^ 2 + 1 := by positivity
  refine ⟨1 / (16 * Real.pi * C ^ 2 + 1), by positivity, fun t r => ?_⟩
  rw [dth_eq, dch_eq]
  set ε := 1 / (16 * Real.pi * C ^ 2 + 1) with hε
  have hε0 : 0 < ε := by positivity
  have e1 := hC (ε * t)
  have e2 := hC (4 * r - 2)
  have h1 : |2 * Real.pi * (deriv Real.smoothTransition (ε * t) * ε) *
      -(deriv Real.smoothTransition (4 * r - 2) * 4)| =
      8 * Real.pi * ε * (|deriv Real.smoothTransition (ε * t)| *
        |deriv Real.smoothTransition (4 * r - 2)|) := by
    simp only [abs_mul, abs_neg, abs_of_pos hpi, abs_of_pos hε0, abs_two]
    norm_num
    ring
  rw [h1]
  have h2 : |deriv Real.smoothTransition (ε * t)| * |deriv Real.smoothTransition (4 * r - 2)|
      ≤ C * C := mul_le_mul e1 e2 (abs_nonneg _) hC0
  calc _ ≤ 8 * Real.pi * ε * (C * C) := by gcongr
    _ < 1 / 2 := by
      rw [hε]
      field_simp
      nlinarith

/-! ### Rotation algebra -/

lemma R_norm {c n A B : ℝ} (h1 : c ^ 2 + n ^ 2 = 1) (h2 : A ^ 2 + B ^ 2 = 1) (s x y : ℝ) :
    RS c n A B s x y ^ 2 + RX c n A B s x y ^ 2 + RY c n A B s x y ^ 2 = s ^ 2 + x ^ 2 + y ^ 2 := by
  unfold RS RX RY
  linear_combination (A^2*x^2 + A^2*y^2 - 2*A*B*s*x + B^2*s^2 + B^2*y^2) * h1 +
    (A^2*c^2*s^2 - 2*A^2*c*s^2 + A^2*s^2 + 2*A*B*c^2*s*x - 4*A*B*c*s*x + 2*A*B*s*x + B^2*c^2*x^2
      - 2*B^2*c*x^2 + B^2*x^2 - c^2*s^2 - c^2*x^2 - c^2*y^2 + s^2 + x^2 + y^2) * h2

lemma R_inj {c n A B : ℝ} (h1 : c ^ 2 + n ^ 2 = 1) (h2 : A ^ 2 + B ^ 2 = 1) {s x y : ℝ}
    (hS : RS c n A B s x y = 0) (hX : RX c n A B s x y = 0) (hY : RY c n A B s x y = 0) :
    s = 0 ∧ x = 0 ∧ y = 0 := by
  have := R_norm h1 h2 s x y
  rw [hS, hX, hY] at this
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg s, sq_nonneg x, sq_nonneg y]

lemma R_polar {c n A B ds s x y v1 v2 v3 : ℝ} (h1 : c ^ 2 + n ^ 2 = 1) (h2 : A ^ 2 + B ^ 2 = 1)
    (hS : c*v1+n*(A*ds)*y+n*B*v3+(1-c)*((-B*ds)*s+A*v1+(A*ds)*x+B*v2)*A+(1-c)*(A*s+B*x)*(-B*ds) = 0)
    (hX : c*v2-n*(-B*ds)*y-n*A*v3+(1-c)*((-B*ds)*s+A*v1+(A*ds)*x+B*v2)*B+(1-c)*(A*s+B*x)*(A*ds) = 0)
    (hY : c*v3+n*((-B*ds)*x+A*v2-(A*ds)*s-B*v1) = 0) : s * v1 + x * v2 + y * v3 = 0 := by
  have e1 : RS c n A B s x y = RS c n A B s x y := rfl
  linear_combination (exp := 1) (c * s + n * B * y + (1 - c) * (A * s + B * x) * A) * hS +
    (c * x - n * A * y + (1 - c) * (A * s + B * x) * B) * hX +
    (c * y + n * (A * x - B * s)) * hY -
    (-A^2*ds*s*x + A^2*v2*x + A^2*v3*y + A*B*ds*s^2 - A*B*ds*x^2 - A*B*s*v2 - A*B*v1*x + B^2*ds*s*x + B^2*s*v1 + B^2*v3*y) * h1 -
    (A^2*c^2*ds*s*x + A^2*c^2*s*v1 - 2*A^2*c*ds*s*x - 2*A^2*c*s*v1 + A^2*ds*s*x + A^2*s*v1 - A*B*c^2*ds*s^2 + A*B*c^2*ds*x^2 + A*B*c^2*s*v2 + A*B*c^2*v1*x + 2*A*B*c*ds*s^2 - 2*A*B*c*ds*x^2 - 2*A*B*c*s*v2 - 2*A*B*c*v1*x - A*B*ds*s^2 + A*B*ds*x^2 + A*B*s*v2 + A*B*v1*x - B^2*c^2*ds*s*x + B^2*c^2*v2*x + 2*B^2*c*ds*s*x - 2*B^2*c*v2*x - B^2*ds*s*x + B^2*v2*x - c^2*s*v1 - c^2*v2*x - c^2*v3*y + s*v1 + v2*x + v3*y) * h2

/-! ### Non-degeneracy -/

lemma vec_zero {v : E} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) (h3 : v 3 = 0) : v = 0 := by
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

lemma cs_sq (a : ℝ) : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq a

lemma small_alg {c n k d h s x y v1 v2 v3 : ℝ} (hcn : c ^ 2 + n ^ 2 = 1) (hb : |k * d| < 1 / 2)
    (hrho : s ^ 2 + x ^ 2 + y ^ 2 < 1) (hX' : c * v2 + n * v3 = 0) (hY' : c * v3 - n * v2 = 0)
    (hS : v1 - k * (d * (2 * (s * v1 + x * v2 + y * v3))) * (x ^ 2 + y ^ 2)
      - k * h * (2 * x * v2 + 2 * y * v3) = 0) : v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by
  have v2 : v2 = 0 := by linear_combination c * hX' - n * hY' - v2 * hcn
  have v3 : v3 = 0 := by linear_combination n * hX' + c * hY' - v3 * hcn
  rw [v2, v3] at hS
  have hS' : v1 * (1 - (k * d) * (2 * s * (x ^ 2 + y ^ 2))) = 0 := by
    linear_combination hS
  have hq : |2 * s * (x ^ 2 + y ^ 2)| ≤ 2 := by
    rw [abs_le]
    have g1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x, sq_nonneg y])
    obtain ⟨g2, g3⟩ := abs_le.1 g1
    have g4 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have g5 : x ^ 2 + y ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    constructor <;> nlinarith
  have hne : 1 - (k * d) * (2 * s * (x ^ 2 + y ^ 2)) ≠ 0 := by
    have h1 : |(k * d) * (2 * s * (x ^ 2 + y ^ 2))| < 1 := by
      rw [abs_mul]
      calc _ ≤ |k * d| * 2 := by gcongr
        _ < 1 := by linarith
    have := (abs_lt.1 h1).2
    linarith
  exact ⟨(mul_eq_zero.1 hS').resolve_right hne, v2, v3⟩

lemma big_alg {c n A B D s x y v1 v2 v3 : ℝ} (h1 : c ^ 2 + n ^ 2 = 1) (h2 : A ^ 2 + B ^ 2 = 1)
    (hS : ∀ ds, ds = D * (2 * (s * v1 + x * v2 + y * v3)) →
      c*v1+n*(A*ds)*y+n*B*v3+(1-c)*((-B*ds)*s+A*v1+(A*ds)*x+B*v2)*A+(1-c)*(A*s+B*x)*(-B*ds) = 0)
    (hX : ∀ ds, ds = D * (2 * (s * v1 + x * v2 + y * v3)) →
      c*v2-n*(-B*ds)*y-n*A*v3+(1-c)*((-B*ds)*s+A*v1+(A*ds)*x+B*v2)*B+(1-c)*(A*s+B*x)*(A*ds) = 0)
    (hY : ∀ ds, ds = D * (2 * (s * v1 + x * v2 + y * v3)) →
      c*v3+n*((-B*ds)*x+A*v2-(A*ds)*s-B*v1) = 0) : v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by
  have hm := R_polar h1 h2 (hS _ rfl) (hX _ rfl) (hY _ rfl)
  have h0 : (0 : ℝ) = D * (2 * (s * v1 + x * v2 + y * v3)) := by rw [hm]; ring
  have hS := hS 0 h0
  have hX := hX 0 h0
  have hY := hY 0 h0
  exact R_inj h1 h2 (by unfold RS; linear_combination hS) (by unfold RX; linear_combination hX)
    (by unfold RY; linear_combination hY)

lemma dPsi0_inj {ε : ℝ} (hε : ∀ t r, |deriv (th ε) t * deriv ch r| < 1 / 2) (p v : E)
    (h0 : fderiv ℝ f0 p v = 0) (hS : fderiv ℝ (fS ε) p v = 0) (hX : fderiv ℝ (fX ε) p v = 0)
    (hY : fderiv ℝ (fY ε) p v = 0) : v = 0 := by
  rw [f0_line] at h0
  have hcn := cs_sq (th ε (p 0))
  have hAB := cs_sq (sg (rho p))
  rw [fS_line ε p v rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h0] at hS
  rw [fX_line ε p v rfl rfl rfl rfl rfl rfl rfl, h0] at hX
  rw [fY_line ε p v rfl rfl rfl rfl rfl rfl rfl, h0] at hY
  by_cases hr : rho p < 1
  · rw [dsg_small hr, sg_small hr.le, Real.cos_pi, Real.sin_pi] at hS
    rw [dsg_small hr, sg_small hr.le, Real.cos_pi, Real.sin_pi] at hX
    rw [dsg_small hr, sg_small hr.le, Real.cos_pi, Real.sin_pi] at hY
    obtain ⟨v1, v2, v3⟩ := small_alg (h := ch (rho p)) (s := p 1) (x := p 2) (y := p 3)
      (v1 := v 1) (v2 := v 2) (v3 := v 3) hcn (hε (p 0) (rho p)) hr
      (by linear_combination hX) (by linear_combination hY) (by linear_combination hS)
    exact vec_zero h0 v1 v2 v3
  · have hr' : 3 / 4 < rho p := by linarith [not_lt.1 hr]
    rw [dch_big hr', ch_big hr'.le] at hS
    obtain ⟨v1, v2, v3⟩ := big_alg (D := deriv sg (rho p)) (s := p 1) (x := p 2) (y := p 3)
      (v1 := v 1) (v2 := v 2) (v3 := v 3) hcn hAB
      (by intro ds hds; rw [← hds] at hS; linear_combination hS)
      (by intro ds hds; rw [← hds] at hX; linear_combination hX)
      (by intro ds hds; rw [← hds] at hY; linear_combination hY)
    exact vec_zero h0 v1 v2 v3
lemma dPsi1_inj (ε : ℝ) (p v : E)
    (h0 : fderiv ℝ f0 p v = 0) (hS : fderiv ℝ f1 p v = 0) (hX : fderiv ℝ (hX ε) p v = 0)
    (hY : fderiv ℝ (hY ε) p v = 0) : v = 0 := by
  rw [f0_line] at h0
  rw [f1_line] at hS
  have hcn := cs_sq (th ε (p 0))
  rw [hX_line ε p v rfl rfl rfl, h0] at hX
  rw [hY_line ε p v rfl rfl rfl, h0] at hY
  set c := Real.cos (th ε (p 0))
  set n := Real.sin (th ε (p 0))
  have hX' : c * v 2 - n * v 3 = 0 := by linear_combination hX
  have hY' : c * v 3 + n * v 2 = 0 := by linear_combination hY
  exact vec_zero h0 hS (by linear_combination c * hX' + n * hY' - v 2 * hcn)
    (by linear_combination c * hY' - n * hX' - v 3 * hcn)

lemma om0_apply (ε : ℝ) (p v w : E) : om0 ε p ![v, w] =
    (fderiv ℝ f0 p v * fderiv ℝ (fS ε) p w - fderiv ℝ f0 p w * fderiv ℝ (fS ε) p v) +
    (fderiv ℝ (fX ε) p v * fderiv ℝ (fY ε) p w - fderiv ℝ (fX ε) p w * fderiv ℝ (fY ε) p v) :=
  extDeriv_prim f0_contDiff (fS_contDiff ε) (fX_contDiff ε) (fY_contDiff ε) p v w

lemma om1_apply (ε : ℝ) (p v w : E) : om1 ε p ![v, w] =
    (fderiv ℝ f0 p v * fderiv ℝ f1 p w - fderiv ℝ f0 p w * fderiv ℝ f1 p v) +
    (fderiv ℝ (hX ε) p v * fderiv ℝ (hY ε) p w - fderiv ℝ (hX ε) p w * fderiv ℝ (hY ε) p v) :=
  extDeriv_prim f0_contDiff f1_contDiff (hX_contDiff ε) (hY_contDiff ε) p v w

lemma om0_nondeg {ε : ℝ} (hε : ∀ t r, |deriv (th ε) t * deriv ch r| < 1 / 2) (p v : E)
    (h : ∀ w, om0 ε p ![v, w] = 0) : v = 0 :=
  nondeg_of_inj _ _ _ _ (dPsi0_inj hε p) v (fun w => by rw [← om0_apply]; exact h w)

lemma om1_nondeg (ε : ℝ) (p v : E) (h : ∀ w, om1 ε p ![v, w] = 0) : v = 0 :=
  nondeg_of_inj _ _ _ _ (dPsi1_inj ε p) v (fun w => by rw [← om1_apply]; exact h w)

lemma om0_contDiff (ε : ℝ) : ContDiff ℝ ∞ (om0 ε) :=
  extDeriv_contDiff (prim_contDiff f0_contDiff (fS_contDiff ε) (fX_contDiff ε) (fY_contDiff ε))
lemma om1_contDiff (ε : ℝ) : ContDiff ℝ ∞ (om1 ε) :=
  extDeriv_contDiff (prim_contDiff f0_contDiff f1_contDiff (hX_contDiff ε) (hY_contDiff ε))

lemma two_le_inf : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  simp
  exact WithTop.coe_le_coe.2 le_top

lemma om0_closed (ε : ℝ) (p : E) : extDeriv (om0 ε) p = 0 := by
  have := extDeriv_extDeriv
    (prim_contDiff f0_contDiff (fS_contDiff ε) (fX_contDiff ε) (fY_contDiff ε)) two_le_inf
  exact congrFun this p
lemma om1_closed (ε : ℝ) (p : E) : extDeriv (om1 ε) p = 0 := by
  have := extDeriv_extDeriv
    (prim_contDiff f0_contDiff f1_contDiff (hX_contDiff ε) (hY_contDiff ε)) two_le_inf
  exact congrFun this p

/-- the difference of primitives -/
noncomputable def dif (ε : ℝ) (p : E) : Alt 1 :=
  prim f0 f1 (hX ε) (hY ε) p - prim f0 (fS ε) (fX ε) (fY ε) p

lemma dif_contDiff (ε : ℝ) : ContDiff ℝ ∞ (dif ε) :=
  (prim_contDiff f0_contDiff f1_contDiff (hX_contDiff ε) (hY_contDiff ε)).sub
    (prim_contDiff f0_contDiff (fS_contDiff ε) (fX_contDiff ε) (fY_contDiff ε))

lemma om_cohom (ε : ℝ) (p : E) : om1 ε p - om0 ε p = extDeriv (dif ε) p := by
  have h1 := (prim_contDiff f0_contDiff f1_contDiff (hX_contDiff ε) (hY_contDiff ε)).differentiable
    (by simp) p
  have h0 := (prim_contDiff f0_contDiff (fS_contDiff ε) (fX_contDiff ε)
    (fY_contDiff ε)).differentiable (by simp) p
  unfold dif om0 om1 extDeriv
  rw [fderiv_fun_sub h1 h0]
  exact (map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) _ _).symm

/-! ### Agreement -/

lemma om_agree {ε : ℝ} (p : E)
    (hp : ε * p 0 < 0 ∨ 1 < ε * p 0 ∨ 2 < rho p ∨ rho p < 1 / 2) : om0 ε p = om1 ε p := by
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, om0_apply, om1_apply]
  generalize v 0 = a
  generalize v 1 = b
  have hcn := cs_sq (th ε (p 0))
  have hAB := cs_sq (sg (rho p))
  simp only [f0_line, f1_line, hX_line ε p _ rfl rfl rfl, hY_line ε p _ rfl rfl rfl,
    fS_line ε p _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    fX_line ε p _ rfl rfl rfl rfl rfl rfl rfl, fY_line ε p _ rfl rfl rfl rfl rfl rfl rfl]
  rcases hp with h | h | h | h
  · obtain ⟨hc, hn⟩ : Real.cos (th ε (p 0)) = 1 ∧ Real.sin (th ε (p 0)) = 0 := by
      rw [th_small h.le]; simp
    have hdd : deriv (deriv (th ε)) (p 0) = 0 :=
      deriv_const_of (s := {t | ε * t < 0}) (isOpen_lt (by fun_prop) (by fun_prop)) h
        (fun _ hy => dth_small hy)
    rw [hc, hn, dth_small h, hdd]
    ring
  · obtain ⟨hc, hn⟩ : Real.cos (th ε (p 0)) = 1 ∧ Real.sin (th ε (p 0)) = 0 := by
      rw [th_big h.le]; simp
    have hdd : deriv (deriv (th ε)) (p 0) = 0 :=
      deriv_const_of (s := {t | 1 < ε * t}) (isOpen_lt (by fun_prop) (by fun_prop)) h
        (fun _ hy => dth_big hy)
    rw [hc, hn, dth_big h, hdd]
    ring
  · rw [dsg_big h, sg_big h.le, ch_big (by linarith), dch_big (by linarith)]
    simp only [Real.cos_zero, Real.sin_zero]
    ring
  · rw [dsg_small (by linarith), sg_small (by linarith), ch_small h.le, dch_small h]
    simp only [Real.cos_pi, Real.sin_pi]
    linear_combination (2 * a 0 * deriv (th ε) (p 0) * (p 2 * b 2 + p 3 * b 3)
      - 2 * b 0 * deriv (th ε) (p 0) * (p 2 * a 2 + p 3 * a 3)) * hcn



/-! ### Degree integral and its homotopy invariance -/

def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

noncomputable def pd {n : ℕ} (j : Fin n) (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  fderiv ℝ f z (Pi.single j 1)

noncomputable def Nn {n : ℕ} (G : Fin 3 → (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  G 0 z ^ 2 + G 1 z ^ 2 + G 2 z ^ 2

noncomputable def flux {n : ℕ} (G : Fin 3 → (Fin n → ℝ) → ℝ) (j k : Fin n) (z : Fin n → ℝ) : ℝ :=
  (Real.sqrt (Nn G z))⁻¹ ^ 3 * det3 (G 0 z) (G 1 z) (G 2 z)
    (pd j (G 0) z) (pd j (G 1) z) (pd j (G 2) z) (pd k (G 0) z) (pd k (G 1) z) (pd k (G 2) z)

lemma line_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} (hf : DifferentiableAt ℝ f z)
    (e : Fin n → ℝ) : HasDerivAt (fun τ : ℝ => f (z + τ • e)) (fderiv ℝ f z e) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • e) := by
    simpa using hf.hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => z + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  exact h1.comp_hasDerivAt (0 : ℝ) h2

lemma pd_contDiffAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} (hf : ContDiffAt ℝ ∞ f z)
    (j : Fin n) : ContDiffAt ℝ ∞ (pd j f) z := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin n → ℝ)).contDiff.contDiffAt.comp z h

lemma flux_contDiffAt {n : ℕ} {G : Fin 3 → (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hG : ∀ a, ContDiffAt ℝ ∞ (G a) z) (h0 : 0 < Nn G z) (j k : Fin n) :
    ContDiffAt ℝ ∞ (flux G j k) z := by
  have hN : ContDiffAt ℝ ∞ (Nn G) z := (((hG 0).pow 2).add ((hG 1).pow 2)).add ((hG 2).pow 2)
  have hs : ContDiffAt ℝ ∞ (fun z => (Real.sqrt (Nn G z))⁻¹) z :=
    (hN.sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne'
  have p := fun a => pd_contDiffAt (hG a) j
  have q := fun a => pd_contDiffAt (hG a) k
  unfold flux det3
  exact (hs.pow 3).mul
    ((((hG 0).mul (((p 1).mul (q 2)).sub ((p 2).mul (q 1)))).sub
      ((hG 1).mul (((p 0).mul (q 2)).sub ((p 2).mul (q 0))))).add
      ((hG 2).mul (((p 0).mul (q 1)).sub ((p 1).mul (q 0)))))

lemma flux_deriv {n : ℕ} {G : Fin 3 → (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hG : ∀ a, ContDiffAt ℝ ∞ (G a) z) (h0 : 0 < Nn G z) (j k : Fin n) (i : Fin n) {κ : ℝ}
    (hκ : κ = (Real.sqrt (Nn G z))⁻¹) :
    pd i (flux G j k) z =
      -3 * κ ^ 5 * (G 0 z * pd i (G 0) z + G 1 z * pd i (G 1) z + G 2 z * pd i (G 2) z) *
        det3 (G 0 z) (G 1 z) (G 2 z)
          (pd j (G 0) z) (pd j (G 1) z) (pd j (G 2) z) (pd k (G 0) z) (pd k (G 1) z) (pd k (G 2) z)
      + κ ^ 3 * (det3 (pd i (G 0) z) (pd i (G 1) z) (pd i (G 2) z)
          (pd j (G 0) z) (pd j (G 1) z) (pd j (G 2) z) (pd k (G 0) z) (pd k (G 1) z) (pd k (G 2) z)
        + det3 (G 0 z) (G 1 z) (G 2 z)
          (pd i (pd j (G 0)) z) (pd i (pd j (G 1)) z) (pd i (pd j (G 2)) z)
          (pd k (G 0) z) (pd k (G 1) z) (pd k (G 2) z)
        + det3 (G 0 z) (G 1 z) (G 2 z)
          (pd j (G 0) z) (pd j (G 1) z) (pd j (G 2) z)
          (pd i (pd k (G 0)) z) (pd i (pd k (G 1)) z) (pd i (pd k (G 2)) z)) := by
  have g := fun a => line_hasDerivAt ((hG a).differentiableAt (by simp)) (Pi.single i 1)
  have p := fun a => line_hasDerivAt ((pd_contDiffAt (hG a) j).differentiableAt (by simp))
    (Pi.single i 1)
  have q := fun a => line_hasDerivAt ((pd_contDiffAt (hG a) k).differentiableAt (by simp))
    (Pi.single i 1)
  have hf := line_hasDerivAt ((flux_contDiffAt hG h0 j k).differentiableAt (by simp))
    (Pi.single i 1)
  have hN := (((g 0).pow 2).add ((g 1).pow 2)).add ((g 2).pow 2)
  have hs0 : Real.sqrt (Nn G z) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hN' : HasDerivAt (fun τ : ℝ => Nn G (z + τ • Pi.single i 1))
      (2 * (G 0 z * pd i (G 0) z + G 1 z * pd i (G 1) z + G 2 z * pd i (G 2) z)) 0 := by
    refine hN.congr_deriv ?_
    simp [pd]
    ring
  have hK := ((hN'.sqrt (by simpa using h0.ne')).inv (by simpa using hs0)).pow 3
  have hD := ((((g 0).mul (((p 1).mul (q 2)).sub ((p 2).mul (q 1)))).sub
      ((g 1).mul (((p 0).mul (q 2)).sub ((p 2).mul (q 0))))).add
      ((g 2).mul (((p 0).mul (q 1)).sub ((p 1).mul (q 0)))))
  have := hf.unique (hK.mul hD)
  unfold pd at this ⊢
  rw [this]
  simp only [zero_smul, add_zero, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply,
    Pi.inv_apply]
  subst hκ
  unfold det3
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have e2 : (3 - 1 : ℕ) = 2 := rfl
  rw [e3, e2]
  generalize Real.sqrt (Nn G z) = w at hs0 ⊢
  have e4 : ∀ X : ℝ, -(2 * X / (2 * w)) / w ^ 2 = - X * w⁻¹ ^ 3 := by
    intro X
    field_simp
  rw [e4]
  ring


lemma pd_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} (hf : ContDiffAt ℝ ∞ f z)
    (i j : Fin n) : pd i (pd j f) z = pd j (pd i f) z := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (m := ∞) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := h.differentiableAt (by simp)
  have key : ∀ i j : Fin n, pd i (pd j f) z =
      fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have h2 : HasFDerivAt (pd j f)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin n → ℝ)).comp
          (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin n → ℝ)).hasFDerivAt.comp z
        hd.hasFDerivAt
    unfold pd at h2 ⊢
    rw [h2.fderiv]
    simp
  have hs : IsSymmSndFDerivAt ℝ f z :=
    hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)
  rw [key, key]
  exact hs _ _

lemma flux_div {G : Fin 3 → (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hG : ∀ a, ContDiffAt ℝ ∞ (G a) z) (h0 : 0 < Nn G z) :
    pd 0 (flux G 1 2) z + pd 1 (flux G 2 0) z + pd 2 (flux G 0 1) z = 0 := by
  have hw : Real.sqrt (Nn G z) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hsq : (Real.sqrt (Nn G z))⁻¹ ^ 2 * (G 0 z ^ 2 + G 1 z ^ 2 + G 2 z ^ 2) = 1 := by
    have : Real.sqrt (Nn G z) ^ 2 = Nn G z := Real.sq_sqrt h0.le
    change (Real.sqrt (Nn G z))⁻¹ ^ 2 * Nn G z = 1
    rw [inv_pow, this]
    exact inv_mul_cancel₀ h0.ne'
  rw [flux_deriv hG h0 1 2 0 rfl, flux_deriv hG h0 2 0 1 rfl, flux_deriv hG h0 0 1 2 rfl]
  rw [pd_comm (hG 0) 1 0, pd_comm (hG 1) 1 0, pd_comm (hG 2) 1 0,
    pd_comm (hG 0) 2 0, pd_comm (hG 1) 2 0, pd_comm (hG 2) 2 0,
    pd_comm (hG 0) 2 1, pd_comm (hG 1) 2 1, pd_comm (hG 2) 2 1]
  generalize (Real.sqrt (Nn G z))⁻¹ = κ at hsq ⊢
  unfold det3
  generalize pd 0 (pd 1 (G 0)) z = a1
  generalize pd 0 (pd 1 (G 1)) z = a2
  generalize pd 0 (pd 1 (G 2)) z = a3
  generalize pd 0 (pd 2 (G 0)) z = b1
  generalize pd 0 (pd 2 (G 1)) z = b2
  generalize pd 0 (pd 2 (G 2)) z = b3
  generalize pd 1 (pd 2 (G 0)) z = c1
  generalize pd 1 (pd 2 (G 1)) z = c2
  generalize pd 1 (pd 2 (G 2)) z = c3
  generalize pd 0 (G 0) z = u1
  generalize pd 0 (G 1) z = u2
  generalize pd 0 (G 2) z = u3
  generalize pd 1 (G 0) z = v1
  generalize pd 1 (G 1) z = v2
  generalize pd 1 (G 2) z = v3
  generalize pd 2 (G 0) z = w1
  generalize pd 2 (G 1) z = w2
  generalize pd 2 (G 2) z = w3
  generalize G 0 z = g1 at hsq ⊢
  generalize G 1 z = g2 at hsq ⊢
  generalize G 2 z = g3 at hsq ⊢
  linear_combination (-3 * κ ^ 3 * (u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1)
    + u3 * (v1 * w2 - v2 * w1))) * hsq

lemma cube {G : Fin 3 → (Fin 3 → ℝ) → ℝ} {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (hG : ∀ z ∈ Icc a b, ∀ k, ContDiffAt ℝ ∞ (G k) z) (h0 : ∀ z ∈ Icc a b, 0 < Nn G z) :
    ∑ i : Fin 3, ((∫ x in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        (![flux G 1 2, flux G 2 0, flux G 0 1] : Fin 3 → (Fin 3 → ℝ) → ℝ) i
          (Fin.insertNth (α := fun _ => ℝ) i (b i) x)) -
      ∫ x in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        (![flux G 1 2, flux G 2 0, flux G 0 1] : Fin 3 → (Fin 3 → ℝ) → ℝ) i
          (Fin.insertNth (α := fun _ => ℝ) i (a i) x)) = 0 := by
  have hF : ∀ i, ∀ z ∈ Icc a b, ContDiffAt ℝ ∞
      ((![flux G 1 2, flux G 2 0, flux G 0 1] : Fin 3 → (Fin 3 → ℝ) → ℝ) i) z := by
    intro i z hz
    fin_cases i
    · exact flux_contDiffAt (hG z hz) (h0 z hz) 1 2
    · exact flux_contDiffAt (hG z hz) (h0 z hz) 2 0
    · exact flux_contDiffAt (hG z hz) (h0 z hz) 0 1
  have hsub : ∀ z ∈ (Set.pi univ fun i => Ioo (a i) (b i)), z ∈ Icc a b := by
    intro z hz
    exact ⟨fun i => (hz i trivial).1.le, fun i => (hz i trivial).2.le⟩
  have hz0 : ∀ z ∈ Icc a b, ∑ i : Fin 3, fderiv ℝ
      ((![flux G 1 2, flux G 2 0, flux G 0 1] : Fin 3 → (Fin 3 → ℝ) → ℝ) i) z (Pi.single i 1)
        = 0 := by
    intro z hz
    rw [Fin.sum_univ_three]
    exact flux_div (hG z hz) (h0 z hz)
  have := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (![flux G 1 2, flux G 2 0, flux G 0 1] : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (fun i z => fderiv ℝ ((![flux G 1 2, flux G 2 0, flux G 0 1] : Fin 3 → (Fin 3 → ℝ) → ℝ) i) z)
    ∅ countable_empty (fun i z hz => (hF i z hz).continuousAt.continuousWithinAt)
    (fun z hz i => ((hF i z (hsub z hz.1)).differentiableAt (by simp)).hasFDerivAt)
    ((integrableOn_zero).congr_fun (fun z hz => (hz0 z hz).symm) measurableSet_Icc)
  rw [← this, setIntegral_congr_fun measurableSet_Icc hz0]
  simp

/-- straight-line homotopy -/
noncomputable def hom (g g' : Fin 3 → (Fin 2 → ℝ) → ℝ) (k : Fin 3) (z : Fin 3 → ℝ) : ℝ :=
  (1 - z 0) * g k (fun i => z i.succ) + z 0 * g' k (fun i => z i.succ)

lemma tail_contDiff : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ => fun i : Fin 2 => z i.succ) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ

lemma hom_contDiffAt {g g' : Fin 3 → (Fin 2 → ℝ) → ℝ} {z : Fin 3 → ℝ} (k : Fin 3)
    (hg : ContDiffAt ℝ ∞ (g k) (fun i => z i.succ))
    (hg' : ContDiffAt ℝ ∞ (g' k) (fun i => z i.succ)) : ContDiffAt ℝ ∞ (hom g g' k) z := by
  have h0 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => z 0) z := (contDiff_apply ℝ ℝ 0).contDiffAt
  exact ((contDiffAt_const.sub h0).mul (hg.comp z tail_contDiff.contDiffAt)).add
    (h0.mul (hg'.comp z tail_contDiff.contDiffAt))

lemma hom_pd {g g' : Fin 3 → (Fin 2 → ℝ) → ℝ} {z : Fin 3 → ℝ} (k : Fin 3)
    (hg : ContDiffAt ℝ ∞ (g k) (fun i => z i.succ))
    (hg' : ContDiffAt ℝ ∞ (g' k) (fun i => z i.succ)) :
    pd 0 (hom g g' k) z = g' k (fun i => z i.succ) - g k (fun i => z i.succ) ∧
    ∀ j : Fin 2, pd j.succ (hom g g' k) z =
      (1 - z 0) * pd j (g k) (fun i => z i.succ) + z 0 * pd j (g' k) (fun i => z i.succ) := by
  have hz : HasFDerivAt (fun z : Fin 3 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i.succ
  have hL : HasFDerivAt (fun z : Fin 3 → ℝ => fun i : Fin 2 => z i.succ) L z := L.hasFDerivAt
  have h1 := (hg.differentiableAt (by simp)).hasFDerivAt.comp z hL
  have h2 := (hg'.differentiableAt (by simp)).hasFDerivAt.comp z hL
  have h := ((hz.const_sub 1).mul h1).add (hz.mul h2)
  have h' : fderiv ℝ (hom g g' k) z = _ := h.fderiv
  have L0 : L (Pi.single 0 1) = 0 := by
    ext i
    simp [L]
  have Ls : ∀ j : Fin 2, L (Pi.single j.succ 1) = Pi.single j 1 := by
    intro j
    ext i
    simp [L, Pi.single_apply]
  constructor
  · unfold pd
    rw [h']
    simp [L0]
    ring
  · intro j
    unfold pd
    rw [h']
    simp [Ls]

lemma homotopy_step {g g' : Fin 3 → (Fin 2 → ℝ) → ℝ} {a b : Fin 2 → ℝ} (hab : a ≤ b)
    (hg : ∀ y ∈ Icc a b, ∀ k, ContDiffAt ℝ ∞ (g k) y)
    (hg' : ∀ y ∈ Icc a b, ∀ k, ContDiffAt ℝ ∞ (g' k) y)
    (hdot : ∀ y ∈ Icc a b, 0 < g 0 y * g' 0 y + g 1 y * g' 1 y + g 2 y * g' 2 y)
    (hedge : ∀ y ∈ Icc a b, (y 0 = a 0 ∨ y 0 = b 0 ∨ y 1 = a 1 ∨ y 1 = b 1) →
      ∀ k, g k y = g' k y) :
    ∫ y in Icc a b, flux g 0 1 y = ∫ y in Icc a b, flux g' 0 1 y := by
  set A : Fin 3 → ℝ := Fin.cons 0 a with hA
  set B : Fin 3 → ℝ := Fin.cons 1 b with hB
  have hAB : A ≤ B := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hA, hB]
    · simpa [hA, hB] using hab j
  have htail : ∀ z ∈ Icc A B, (fun i : Fin 2 => z i.succ) ∈ Icc a b := by
    intro z hz
    exact ⟨fun i => by simpa [hA] using hz.1 i.succ, fun i => by simpa [hB] using hz.2 i.succ⟩
  have hz01 : ∀ z ∈ Icc A B, 0 ≤ z 0 ∧ z 0 ≤ 1 := by
    intro z hz
    exact ⟨by simpa [hA] using hz.1 0, by simpa [hB] using hz.2 0⟩
  have hG : ∀ z ∈ Icc A B, ∀ k, ContDiffAt ℝ ∞ (hom g g' k) z := fun z hz k =>
    hom_contDiffAt k (hg _ (htail z hz) k) (hg' _ (htail z hz) k)
  have hN : ∀ z ∈ Icc A B, 0 < Nn (hom g g') z := by
    intro z hz
    have h1 := hdot _ (htail z hz)
    obtain ⟨h2, h3⟩ := hz01 z hz
    unfold Nn hom
    set r := z 0
    generalize g 0 (fun i => z i.succ) = x1 at *
    generalize g 1 (fun i => z i.succ) = x2 at *
    generalize g 2 (fun i => z i.succ) = x3 at *
    generalize g' 0 (fun i => z i.succ) = y1 at *
    generalize g' 1 (fun i => z i.succ) = y2 at *
    generalize g' 2 (fun i => z i.succ) = y3 at *
    have hx : 0 < x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
      by_contra hc
      have h4 : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 0 := le_antisymm (not_lt.1 hc) (by positivity)
      have e1 : x1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
      have e2 : x2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
      have e3 : x3 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
      rw [e1, e2, e3] at h1
      simp at h1
    have e : ((1 - r) * x1 + r * y1) ^ 2 + ((1 - r) * x2 + r * y2) ^ 2 + ((1 - r) * x3 + r * y3) ^ 2
        = (1 - r) ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) + 2 * (r * (1 - r)) * (x1 * y1 + x2 * y2 + x3 * y3)
          + r ^ 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by ring
    rw [e]
    rcases eq_or_lt_of_le h3 with h | h
    · rw [h]
      have : 0 < y1 ^ 2 + y2 ^ 2 + y3 ^ 2 := by
        by_contra hc
        have h4 : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 0 := le_antisymm (not_lt.1 hc) (by positivity)
        have e1 : y1 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
        have e2 : y2 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
        have e3 : y3 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
        rw [e1, e2, e3] at h1
        simp at h1
      nlinarith
    · have h5 : 0 < 1 - r := by linarith
      have h6 : 0 < (1 - r) ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by positivity
      have h7 : 0 ≤ 2 * (r * (1 - r)) * (x1 * y1 + x2 * y2 + x3 * y3) := by positivity
      have h8 : 0 ≤ r ^ 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by positivity
      linarith
  have hc := cube hAB hG hN
  rw [Fin.sum_univ_three] at hc
  have face1 : ∀ v, (v = a 0 ∨ v = b 0) → A 1 ≤ v → v ≤ B 1 →
      ∫ x in Icc (A ∘ Fin.succAbove 1) (B ∘ Fin.succAbove 1),
        flux (hom g g') 2 0 (Fin.insertNth (α := fun _ => ℝ) 1 v x) = 0 := by
    intro v hv h1 h2
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc ?_).trans (by simp)
    intro x hx
    have hz : Fin.insertNth (α := fun _ => ℝ) 1 v x ∈ Icc A B :=
      ⟨Fin.le_insertNth_iff.2 ⟨h1, hx.1⟩, Fin.insertNth_le_iff.2 ⟨h2, hx.2⟩⟩
    set z := Fin.insertNth (α := fun _ => ℝ) 1 v x with hzdef
    have hzv : z 1 = v := by simp [hzdef]
    have ht := htail z hz
    have he := hedge _ ht (by
      change z 1 = a 0 ∨ z 1 = b 0 ∨ _
      rw [hzv]; tauto)
    have hp : ∀ k, pd 0 (hom g g' k) z = 0 := fun k => by
      rw [(hom_pd k (hg _ ht k) (hg' _ ht k)).1, he k, sub_self]
    change flux (hom g g') 2 0 z = 0
    unfold flux
    rw [hp, hp, hp]
    unfold det3
    ring
  have face2 : ∀ v, (v = a 1 ∨ v = b 1) → A 2 ≤ v → v ≤ B 2 →
      ∫ x in Icc (A ∘ Fin.succAbove 2) (B ∘ Fin.succAbove 2),
        flux (hom g g') 0 1 (Fin.insertNth (α := fun _ => ℝ) 2 v x) = 0 := by
    intro v hv h1 h2
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc ?_).trans (by simp)
    intro x hx
    have hz : Fin.insertNth (α := fun _ => ℝ) 2 v x ∈ Icc A B :=
      ⟨Fin.le_insertNth_iff.2 ⟨h1, hx.1⟩, Fin.insertNth_le_iff.2 ⟨h2, hx.2⟩⟩
    set z := Fin.insertNth (α := fun _ => ℝ) 2 v x with hzdef
    have hzv : z 2 = v := by simp [hzdef]
    have ht := htail z hz
    have he := hedge _ ht (by
      change _ ∨ _ ∨ z 2 = a 1 ∨ z 2 = b 1
      rw [hzv]; tauto)
    have hp : ∀ k, pd 0 (hom g g' k) z = 0 := fun k => by
      rw [(hom_pd k (hg _ ht k) (hg' _ ht k)).1, he k, sub_self]
    change flux (hom g g') 0 1 z = 0
    unfold flux
    rw [hp, hp, hp]
    unfold det3
    ring
  have hAa : A ∘ Fin.succAbove 0 = a := by ext i; simp [hA]
  have hBb : B ∘ Fin.succAbove 0 = b := by ext i; simp [hB]
  have face0 : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ x ∈ Icc a b,
      (∀ k, hom g g' k (Fin.insertNth (α := fun _ => ℝ) 0 v x) = (1 - v) * g k x + v * g' k x) ∧
      ∀ k (j : Fin 2), pd j.succ (hom g g' k) (Fin.insertNth (α := fun _ => ℝ) 0 v x) =
        (1 - v) * pd j (g k) x + v * pd j (g' k) x := by
    intro v _ _ x hx
    have h1 : (fun i : Fin 2 => (Fin.insertNth (α := fun _ => ℝ) 0 v x : Fin 3 → ℝ) i.succ) = x := by
      ext i; simp
    have h2 : (Fin.insertNth (α := fun _ => ℝ) 0 v x : Fin 3 → ℝ) 0 = v := by simp
    refine ⟨fun k => ?_, fun k j => ?_⟩
    · unfold hom
      rw [h1, h2]
    · rw [(hom_pd k (by rw [h1]; exact hg x hx k) (by rw [h1]; exact hg' x hx k)).2 j, h1, h2]
  have f0 : ∫ x in Icc (A ∘ Fin.succAbove 0) (B ∘ Fin.succAbove 0),
      flux (hom g g') 1 2 (Fin.insertNth (α := fun _ => ℝ) 0 0 x) =
      ∫ y in Icc a b, flux g 0 1 y := by
    rw [hAa, hBb]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    obtain ⟨h1, h2⟩ := face0 0 le_rfl zero_le_one x hx
    have h3 := fun k => h2 k 0
    have h4 := fun k => h2 k 1
    change ∀ k, pd 1 _ _ = _ at h3
    change ∀ k, pd 2 _ _ = _ at h4
    simp only [flux, Nn, h1, h3, h4]
    simp
  have f1 : ∫ x in Icc (A ∘ Fin.succAbove 0) (B ∘ Fin.succAbove 0),
      flux (hom g g') 1 2 (Fin.insertNth (α := fun _ => ℝ) 0 1 x) =
      ∫ y in Icc a b, flux g' 0 1 y := by
    rw [hAa, hBb]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    obtain ⟨h1, h2⟩ := face0 1 zero_le_one le_rfl x hx
    have h3 := fun k => h2 k 0
    have h4 := fun k => h2 k 1
    change ∀ k, pd 1 _ _ = _ at h3
    change ∀ k, pd 2 _ _ = _ at h4
    simp only [flux, Nn, h1, h3, h4]
    simp
  have A1 : A 1 = a 0 := rfl
  have B1 : B 1 = b 0 := rfl
  have A2 : A 2 = a 1 := rfl
  have B2 : B 2 = b 1 := rfl
  have A0 : A 0 = 0 := rfl
  have B0 : B 0 = 1 := rfl
  have e1 := face1 (B 1) (Or.inr B1) (hAB 1) le_rfl
  have e2 := face1 (A 1) (Or.inl A1) le_rfl (hAB 1)
  have e3 := face2 (B 2) (Or.inr B2) (hAB 2) le_rfl
  have e4 := face2 (A 2) (Or.inl A2) le_rfl (hAB 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val] at hc
  rw [e1, e2, e3, e4, A0, B0, f0, f1] at hc
  linarith




/-! ### Topology of the complement of a line -/

def U : Set E := {p | ¬ (p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0)}

lemma coord_cont (i : Fin 4) : Continuous (fun p : E => p i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous

lemma U_open : IsOpen U := by
  have : IsClosed {p : E | p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0} :=
    (isClosed_eq (coord_cont 1) continuous_const).inter
      ((isClosed_eq (coord_cont 2) continuous_const).inter
        (isClosed_eq (coord_cont 3) continuous_const))
  exact this.isOpen_compl

noncomputable def mk4 (a b c d : ℝ) : E := !₂[a, b, c, d]

@[simp] lemma mk4_0 (a b c d : ℝ) : mk4 a b c d 0 = a := rfl
@[simp] lemma mk4_1 (a b c d : ℝ) : mk4 a b c d 1 = b := rfl
@[simp] lemma mk4_2 (a b c d : ℝ) : mk4 a b c d 2 = c := rfl
@[simp] lemma mk4_3 (a b c d : ℝ) : mk4 a b c d 3 = d := rfl

lemma U_noncompact : NoncompactSpace U := by
  rw [← not_compactSpace_iff]
  intro h
  have hc : Continuous (fun p : U => p.1 1) := (coord_cont 1).comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
  have hp : mk4 0 (|M| + 1) 0 0 ∈ U := by
    intro h
    have h1 : |M| + 1 = 0 := h.1
    have := abs_nonneg M
    linarith
  have h1 : |M| + 1 ≤ M := hM ⟨⟨_, hp⟩, rfl⟩
  have := le_abs_self M
  linarith

noncomputable def tl : E →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p 1, p 2, p 3]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

lemma U_eq : U = ((LinearMap.ker tl : Submodule ℝ E) : Set E)ᶜ := by
  ext p
  simp only [U, mem_setOf_eq, mem_compl_iff, SetLike.mem_coe, LinearMap.mem_ker, not_iff_not]
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext i
    fin_cases i <;> simp [tl, h1, h2, h3]
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

lemma U_pathConnected : IsPathConnected U := by
  rw [U_eq]
  apply isPathConnected_compl_of_one_lt_codim
  have hs : Function.Surjective tl := by
    intro v
    refine ⟨mk4 0 (v 0) (v 1) (v 2), ?_⟩
    ext i
    fin_cases i <;> rfl
  rw [(LinearMap.quotKerEquivOfSurjective tl hs).rank_eq]
  simp

/-- complement of a closed ray of planes -/
def Vw (w : Fin 3 → ℝ) : Set E := {p | ∀ l : ℝ, 0 ≤ l → tl p ≠ -(l • w)}

lemma Vw_sub (w : Fin 3 → ℝ) : Vw w ⊆ U := by
  intro p hp h
  refine hp 0 le_rfl ?_
  ext i
  fin_cases i <;> simp [tl, h.1, h.2.1, h.2.2]

lemma Vw_star {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    mk4 0 (w 0) (w 1) (w 2) ∈ Vw w ∧ StarConvex ℝ (mk4 0 (w 0) (w 1) (w 2)) (Vw w) := by
  have ht : tl (mk4 0 (w 0) (w 1) (w 2)) = w := by
    ext i
    fin_cases i <;> rfl
  have key : ∀ a l : ℝ, 0 < a → 0 ≤ l → a • w ≠ -(l • w) := by
    intro a l ha hl h
    have h1 : (a + l) • w = 0 := by rw [add_smul, h]; simp
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact hw h2
  refine ⟨fun l hl h => key 1 l one_pos hl (by rw [one_smul, ← h, ht]), ?_⟩
  intro p hp a b ha hb hab l hl h
  rw [map_add, map_smul, map_smul, ht] at h
  rcases eq_or_lt_of_le hb with h0 | h0
  · have ha1 : a = 1 := by linarith
    rw [← h0, zero_smul, add_zero] at h
    exact key a l (by linarith) hl h
  · refine hp ((l + a) / b) (by positivity) ?_
    have h2 : b • tl p = -((l + a) • w) := by
      rw [add_smul, neg_add, ← h]
      abel_nf
    calc tl p = b⁻¹ • (b • tl p) := by rw [smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul]; congr 2; field_simp

lemma loop_null (x : U) (γ : Path x x) : Path.Homotopic γ (Path.refl x) := by
  have hγc : ∀ i : Fin 4, Continuous (fun t : unitInterval => (γ t).1 i) := fun i =>
    (coord_cont i).comp (continuous_subtype_val.comp γ.continuous)
  -- lower bound
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t : unitInterval,
      m ≤ max (|(γ t).1 1|) (max (|(γ t).1 2|) (|(γ t).1 3|)) := by
    have hc : Continuous fun t : unitInterval =>
        max (|(γ t).1 1|) (max (|(γ t).1 2|) (|(γ t).1 3|)) :=
      (hγc 1).abs.max ((hγc 2).abs.max (hγc 3).abs)
    obtain ⟨t0, -, ht0⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    refine ⟨_, ?_, fun t => ht0 (mem_univ t)⟩
    by_contra hneg
    have h := not_lt.1 hneg
    have h1 := (le_max_left _ _).trans h
    have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans h
    have h3 := ((le_max_right _ _).trans (le_max_right _ _)).trans h
    exact (γ t0).2 ⟨abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2, abs_nonpos_iff.1 h3⟩
  have inU : ∀ (t : unitInterval) (p : E), (∀ i, |p i - (γ t).1 i| ≤ m / 2) → p ∈ U := by
    intro t p hp h
    have e : ∀ i, p i = 0 → |(γ t).1 i| < m := by
      intro i hi
      have := hp i
      rw [hi, zero_sub, abs_neg] at this
      linarith
    exact absurd (hm t) (not_le.2 (max_lt (e 1 h.1) (max_lt (e 2 h.2.1) (e 3 h.2.2))))
  -- polynomial approximation
  have hq : ∀ i : Fin 4, ∃ q : Polynomial ℝ, ∀ t : unitInterval,
      |q.eval (t : ℝ) - (γ t).1 i| < m / 4 := by
    intro i
    have hc : ContinuousOn (fun s : ℝ => (γ (projIcc 0 1 zero_le_one s)).1 i) (Icc 0 1) :=
      ((hγc i).comp continuous_projIcc).continuousOn
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc (m / 4) (by positivity)
    refine ⟨q, fun t => ?_⟩
    have := hq t t.2
    simpa using this
  choose q hq using hq
  let c : Fin 4 → ℝ → ℝ := fun i s =>
    (q i).eval s + (1 - s) * (x.1 i - (q i).eval 0) + s * (x.1 i - (q i).eval 1)
  have hcs : ∀ i, ContDiff ℝ 1 (c i) := by
    intro i
    have h1 : ContDiff ℝ 1 (fun s : ℝ => (q i).eval s) := by
      simpa using (Polynomial.contDiff_aeval (q i) 1 : ContDiff ℝ 1 fun s : ℝ => _)
    exact (h1.add ((contDiff_const.sub contDiff_id).mul contDiff_const)).add
      (contDiff_id.mul contDiff_const)
  have hc0 : ∀ i, c i 0 = x.1 i := by intro i; simp [c]
  have hc1 : ∀ i, c i 1 = x.1 i := by intro i; simp [c]
  have hcg : ∀ i (t : unitInterval), |c i t - (γ t).1 i| ≤ m / 2 := by
    intro i t
    have e0 := hq i 0
    have e1 := hq i 1
    have e := hq i t
    have g0 : (γ 0).1 i = x.1 i := by rw [γ.source]
    have g1 : (γ 1).1 i = x.1 i := by rw [γ.target]
    rw [g0] at e0
    rw [g1] at e1
    have t0 := t.2.1
    have t1 := t.2.2
    have z0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    have z1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [z0] at e0
    rw [z1] at e1
    rw [abs_lt] at e0 e1 e
    rw [abs_le]
    simp only [c]
    have t1' : 0 ≤ 1 - (t : ℝ) := by linarith
    have a1 := mul_le_mul_of_nonneg_left e0.1.le t1'
    have a2 := mul_le_mul_of_nonneg_left e0.2.le t1'
    have a3 := mul_le_mul_of_nonneg_left e1.1.le t0
    have a4 := mul_le_mul_of_nonneg_left e1.2.le t0
    constructor <;> nlinarith
  let C : ℝ → E := fun s => mk4 (c 0 s) (c 1 s) (c 2 s) (c 3 s)
  have hCi : ∀ s i, C s i = c i s := by
    intro s i
    fin_cases i <;> rfl
  have hCc : Continuous C := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hcs 0).continuous
    · exact (hcs 1).continuous
    · exact (hcs 2).continuous
    · exact (hcs 3).continuous
  have hC0 : C 0 = x.1 := by ext i; rw [hCi, hc0]
  have hC1 : C 1 = x.1 := by ext i; rw [hCi, hc1]
  have hCU : ∀ t : unitInterval, C t ∈ U := fun t => inU t _ fun i => by
    rw [hCi]; exact hcg i t
  let δ : Path x x :=
    { toFun := fun t => ⟨C t, hCU t⟩
      continuous_toFun := (hCc.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using hC0)
      target' := Subtype.ext (by simpa using hC1) }
  -- homotopy from γ to δ
  have h1 : Path.Homotopic γ δ := by
    have hmem : ∀ p : unitInterval × unitInterval,
        (1 - (p.1 : ℝ)) • (γ p.2).1 + (p.1 : ℝ) • C p.2 ∈ U := by
      intro p
      refine inU p.2 _ fun i => ?_
      have h := hcg i p.2
      have s0 := p.1.2.1
      have s1 := p.1.2.2
      have e : ((1 - (p.1 : ℝ)) • (γ p.2).1 + (p.1 : ℝ) • C p.2) i - (γ p.2).1 i =
          (p.1 : ℝ) * (c i p.2 - (γ p.2).1 i) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCi]
        ring
      rw [e, abs_mul, abs_of_nonneg s0]
      calc _ ≤ 1 * |c i p.2 - (γ p.2).1 i| := by gcongr
        _ ≤ m / 2 := by rw [one_mul]; exact h
    refine ⟨{ toFun := fun p => ⟨_, hmem p⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · refine Continuous.subtype_mk ?_ _
      have a1 : Continuous fun p : unitInterval × unitInterval => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have a2 : Continuous fun p : unitInterval × unitInterval => (γ p.2).1 :=
        continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
      have a3 : Continuous fun p : unitInterval × unitInterval => C p.2 :=
        hCc.comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub a1).smul a2).add (a1.smul a3)
    · intro t
      apply Subtype.ext
      simp
    · intro t
      apply Subtype.ext
      simp [δ]
    · intro s t ht
      apply Subtype.ext
      rcases ht with rfl | ht
      · simp [hC0, ← add_smul]
      · rw [mem_singleton_iff] at ht
        subst ht
        simp [hC1, ← add_smul]
  -- choice of the ray
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w ∉ range (fun u : ℝ × ℝ =>
      (![u.2 * c 1 u.1, u.2 * c 2 u.1, u.2 * c 3 u.1] : Fin 3 → ℝ)) := by
    have hsm : ContDiff ℝ 1 (fun u : ℝ × ℝ =>
        (![u.2 * c 1 u.1, u.2 * c 2 u.1, u.2 * c 3 u.1] : Fin 3 → ℝ)) := by
      refine contDiff_pi.2 fun i => ?_
      fin_cases i
      · exact contDiff_snd.mul ((hcs 1).comp contDiff_fst)
      · exact contDiff_snd.mul ((hcs 2).comp contDiff_fst)
      · exact contDiff_snd.mul ((hcs 3).comp contDiff_fst)
    exact (hsm.dense_compl_range_of_finrank_lt_finrank (by simp)).nonempty
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw ⟨(0, 0), by ext i; fin_cases i <;> simp⟩
  have hCV : ∀ t : unitInterval, C t ∈ Vw w := by
    intro t l hl h
    rcases eq_or_lt_of_le hl with h0 | h0
    · rw [← h0, zero_smul, neg_zero] at h
      exact hCU t ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · refine hw ⟨((t : ℝ), -l⁻¹), ?_⟩
      have e : ∀ i, w i = -l⁻¹ * tl (C t) i := by
        intro i
        rw [h]
        simp
        field_simp
      ext i
      rw [e i]
      fin_cases i <;> rfl
  obtain ⟨hs1, hs2⟩ := Vw_star hw0
  haveI : ContractibleSpace (Vw w) := hs2.contractibleSpace ⟨_, hs1⟩
  have hxV : x.1 ∈ Vw w := by
    have := hCV 0
    simpa [hC0] using this
  let δ' : Path (⟨x.1, hxV⟩ : Vw w) ⟨x.1, hxV⟩ :=
    { toFun := fun t => ⟨C t, hCV t⟩
      continuous_toFun := (hCc.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using hC0)
      target' := Subtype.ext (by simpa using hC1) }
  have h2 : Path.Homotopic δ' (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  let inc : C(Vw w, U) := ⟨fun p => ⟨p.1, Vw_sub w p.2⟩, by fun_prop⟩
  have h3 := h2.map inc
  refine h1.trans ?_
  exact h3

lemma U_simply : SimplyConnectedSpace U := by
  rw [simply_connected_iff_loops_nullhomotopic]
  exact ⟨isPathConnected_iff_pathConnectedSpace.1 U_pathConnected, loop_null⟩


/-! ### Self-dual part -/

noncomputable def ee (i : Fin 4) : E := EuclideanSpace.single i 1

lemma ee_apply (i j : Fin 4) : ee i j = if j = i then 1 else 0 := by
  simp [ee]

lemma alt_antisymm (w : Alt 2) (v v' : E) : w ![v, v'] = - w ![v', v] := by
  have h := w.map_swap ![v', v] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![v, v'] = (![v', v] ∘ Equiv.swap (0 : Fin 2) 1) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h

lemma alt_left (w : Alt 2) (v v' : E) : w ![v, v'] =
    v 0 * w ![ee 0, v'] + v 1 * w ![ee 1, v'] + v 2 * w ![ee 2, v'] + v 3 * w ![ee 3, v'] := by
  have hv : v = v 0 • ee 0 + v 1 • ee 1 + v 2 • ee 2 + v 3 • ee 3 := by
    ext i
    fin_cases i <;> simp [ee_apply]
  conv_lhs => rw [hv]
  have ha : ∀ a b : E, w ![a + b, v'] = w ![a, v'] + w ![b, v'] := fun a b =>
    w.vecCons_add ![v'] a b
  have hs : ∀ (r : ℝ) (a : E), w ![r • a, v'] = r * w ![a, v'] := fun r a =>
    w.vecCons_smul ![v'] r a
  rw [ha, ha, ha, hs, hs, hs, hs]

noncomputable def pf (w : Alt 2) : ℝ :=
  w ![ee 0, ee 1] * w ![ee 2, ee 3] - w ![ee 0, ee 2] * w ![ee 1, ee 3]
    + w ![ee 0, ee 3] * w ![ee 1, ee 2]

noncomputable def sd (w : Alt 2) : Fin 3 → ℝ :=
  ![w ![ee 0, ee 1] + w ![ee 2, ee 3], w ![ee 0, ee 2] - w ![ee 1, ee 3],
    w ![ee 0, ee 3] + w ![ee 1, ee 2]]

lemma sd_pos {w : Alt 2} (h : 0 < pf w) : 0 < sd w 0 ^ 2 + sd w 1 ^ 2 + sd w 2 ^ 2 := by
  by_contra hc
  have h4 : sd w 0 ^ 2 + sd w 1 ^ 2 + sd w 2 ^ 2 = 0 := le_antisymm (not_lt.1 hc) (by positivity)
  have e0 : sd w 0 = 0 := by nlinarith [sq_nonneg (sd w 0), sq_nonneg (sd w 1), sq_nonneg (sd w 2)]
  have e1 : sd w 1 = 0 := by nlinarith [sq_nonneg (sd w 0), sq_nonneg (sd w 1), sq_nonneg (sd w 2)]
  have e2 : sd w 2 = 0 := by nlinarith [sq_nonneg (sd w 0), sq_nonneg (sd w 1), sq_nonneg (sd w 2)]
  change w ![ee 0, ee 1] + w ![ee 2, ee 3] = 0 at e0
  change w ![ee 0, ee 2] - w ![ee 1, ee 3] = 0 at e1
  change w ![ee 0, ee 3] + w ![ee 1, ee 2] = 0 at e2
  unfold pf at h
  rw [eq_neg_of_add_eq_zero_left e0, sub_eq_zero.1 e1, eq_neg_of_add_eq_zero_left e2] at h
  nlinarith [sq_nonneg (w ![ee 2, ee 3]), sq_nonneg (w ![ee 1, ee 3]), sq_nonneg (w ![ee 1, ee 2])]

lemma pf_ne {w : Alt 2} (h : ∀ v : E, (∀ v' : E, w ![v, v'] = 0) → v = 0) : pf w ≠ 0 := by
  intro h0
  have diag : ∀ i, w ![ee i, ee i] = 0 := fun i => by
    have := alt_antisymm w (ee i) (ee i)
    linarith
  have a10 := alt_antisymm w (ee 1) (ee 0)
  have a20 := alt_antisymm w (ee 2) (ee 0)
  have a30 := alt_antisymm w (ee 3) (ee 0)
  have a21 := alt_antisymm w (ee 2) (ee 1)
  have a31 := alt_antisymm w (ee 3) (ee 1)
  have a32 := alt_antisymm w (ee 3) (ee 2)
  have ker : ∀ v : E, (∀ j, w ![v, ee j] = 0) → v = 0 := by
    intro v hv
    refine h v fun v' => ?_
    rw [alt_antisymm, alt_left, alt_antisymm w (ee 0) v, alt_antisymm w (ee 1) v,
      alt_antisymm w (ee 2) v, alt_antisymm w (ee 3) v, hv, hv, hv, hv]
    simp
  unfold pf at h0
  have k0 : mk4 0 (w ![ee 2, ee 3]) (-w ![ee 1, ee 3]) (w ![ee 1, ee 2]) = 0 := by
    apply ker
    intro j
    rw [alt_left]
    simp only [mk4_0, mk4_1, mk4_2, mk4_3]
    fin_cases j
    · simp only [Fin.zero_eta]; rw [a10, a20, a30]; linear_combination -h0
    · simp only [Fin.mk_one]; rw [diag, a21, a31]; ring
    · change _ * w ![ee 0, ee 2] + _ * w ![ee 1, ee 2] + _ * w ![ee 2, ee 2] + _ * w ![ee 3, ee 2] = 0
      rw [diag, a32]; ring
    · change _ * w ![ee 0, ee 3] + _ * w ![ee 1, ee 3] + _ * w ![ee 2, ee 3] + _ * w ![ee 3, ee 3] = 0
      rw [diag]; ring
  have b23 : w ![ee 2, ee 3] = 0 := by simpa using congrArg (fun p : E => p 1) k0
  have b13 : w ![ee 1, ee 3] = 0 := by simpa using congrArg (fun p : E => p 2) k0
  have b12 : w ![ee 1, ee 2] = 0 := by simpa using congrArg (fun p : E => p 3) k0
  have k1 : mk4 0 0 (-w ![ee 0, ee 3]) (w ![ee 0, ee 2]) = 0 := by
    apply ker
    intro j
    rw [alt_left]
    simp only [mk4_0, mk4_1, mk4_2, mk4_3]
    fin_cases j
    · simp only [Fin.zero_eta]; rw [a20, a30]; ring
    · simp only [Fin.mk_one]; rw [a21, a31, b12, b13]; ring
    · change _ * w ![ee 0, ee 2] + _ * w ![ee 1, ee 2] + _ * w ![ee 2, ee 2] + _ * w ![ee 3, ee 2] = 0
      rw [diag, a32, b23]; ring
    · change _ * w ![ee 0, ee 3] + _ * w ![ee 1, ee 3] + _ * w ![ee 2, ee 3] + _ * w ![ee 3, ee 3] = 0
      rw [diag, b23]; ring
  have b03 : w ![ee 0, ee 3] = 0 := by simpa using congrArg (fun p : E => p 2) k1
  have b02 : w ![ee 0, ee 2] = 0 := by simpa using congrArg (fun p : E => p 3) k1
  have k2 : ee 2 = 0 := by
    apply ker
    intro j
    fin_cases j
    · simp only [Fin.zero_eta]; rw [a20, b02]; ring
    · simp only [Fin.mk_one]; rw [a21, b12]; ring
    · exact diag 2
    · exact b23
  have := congrArg (fun p : E => p 2) k2
  simp [ee_apply] at this

/-! ### Values on the half-plane -/

noncomputable def QQ (y : Fin 2 → ℝ) : E := mk4 (y 0) (y 1) 0 0

lemma QQ_contDiff : ContDiff ℝ ∞ QQ := by
  have h : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => (![y 0, y 1, 0, 0] : Fin 4 → ℝ)) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_apply ℝ ℝ 1
    · exact contDiff_const
    · exact contDiff_const
  exact (PiLp.contDiff_toLp).comp h

lemma rho_QQ (y : Fin 2 → ℝ) : rho (QQ y) = y 1 ^ 2 := by
  simp [rho, QQ]

lemma om1_QQ (ε : ℝ) (y : Fin 2 → ℝ) : sd (om1 ε (QQ y)) = ![2, 0, 0] ∧ pf (om1 ε (QQ y)) = 1 := by
  have hcn := cs_sq (th ε (y 0))
  have h : ∀ i j : Fin 4, om1 ε (QQ y) ![ee i, ee j] = _ := fun i j => om1_apply ε (QQ y) (ee i) (ee j)
  simp only [f0_line, f1_line, hX_line ε (QQ y) _ rfl rfl rfl, hY_line ε (QQ y) _ rfl rfl rfl] at h
  simp only [QQ, mk4_0, mk4_2, mk4_3, ee_apply] at h
  constructor
  · unfold sd QQ
    rw [h 0 1, h 2 3, h 0 2, h 1 3, h 0 3, h 1 2]
    ext i
    fin_cases i
    · simp
      linear_combination hcn
    · simp
    · simp
  · unfold pf QQ
    rw [h 0 1, h 2 3, h 0 2, h 1 3, h 0 3, h 1 2]
    simp
    linear_combination hcn

/-- model map to the sphere, doubled -/
noncomputable def uu (ε : ℝ) (k : Fin 3) (y : Fin 2 → ℝ) : ℝ :=
  (![2 * (Real.cos (sg (y 1 ^ 2)) ^ 2 + Real.sin (sg (y 1 ^ 2)) ^ 2 * Real.cos (th ε (y 0))),
    2 * (Real.cos (sg (y 1 ^ 2)) * Real.sin (sg (y 1 ^ 2)) * (1 - Real.cos (th ε (y 0)))),
    2 * (Real.sin (sg (y 1 ^ 2)) * Real.sin (th ε (y 0)))] : Fin 3 → ℝ) k

lemma dot_alg {c n A B s k d : ℝ} (h1 : c ^ 2 + n ^ 2 = 1) (h2 : A ^ 2 + B ^ 2 = 1) :
    ((c+(1-c)*((-B*d)*s+A)*A+(1-c)*(A*s)*(-B*d))
        + ((n*k)*(A*s)*B*(n*(-(A*d)*s-B)) - ((1-c)*((-B*d)*s+A)*B+(1-c)*(A*s)*(A*d))*(c*k*(-B*s)))
        + ((c+(1-c)*B*B)*c - (-n*A)*(n*A))) * (A^2+B^2*c)
      + ((1-c)*B*A + ((n*k)*(A*s)*B*(n*A) - (c+(1-c)*B*B)*(c*k*(-B*s)))
        - (((1-c)*((-B*d)*s+A)*B+(1-c)*(A*s)*(A*d))*c - (-n*A)*(n*(-(A*d)*s-B)))) * (A*B*(1-c))
      + (n*B + ((n*k)*(A*s)*B*c - (-n*A)*(c*k*(-B*s)))
        + (((1-c)*((-B*d)*s+A)*B+(1-c)*(A*s)*(A*d))*(n*A) - (c+(1-c)*B*B)*(n*(-(A*d)*s-B)))) * (B*n)
    = 2 - k * d * s ^ 2 * B * (1 - c) * (A^2+B^2*c)^2 := by
  linear_combination (-A^4*B*d*k*s^2 + A^4 - A^3*B^2*c*k*s - 2*A^3*B*c*d*s + 2*A^3*B*d*s - A^2*B^3*c*d*k*s^2 - A^2*B^2*c + 2*A^2*B^2 - A*B^4*c*k*s + A*B*c*d*s - B^4*c + B^4 + B^2*c + B^2) * h1
    + (-A^2*c^2 - A^2*c + 2*A^2 + A*B^2*c^3*k*s - A*B^2*c^2*k*s + A*B*c^3*d*s - A*B*c*d*s - B^2*c + B^2 + 2) * h2

lemma dth_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ deriv (th ε) t := by
  rw [dth_eq]
  have := Real.smoothTransition.monotone.deriv_nonneg (x := ε * t)
  have := Real.pi_pos
  positivity

lemma dsg_nonpos (r : ℝ) : deriv sg r ≤ 0 := by
  rw [dsg_eq]
  have := Real.smoothTransition.monotone.deriv_nonneg (x := r - 1)
  have := Real.pi_pos
  have : 0 ≤ Real.pi * deriv Real.smoothTransition (r - 1) := by positivity
  linarith

lemma sin_sg_nonneg (r : ℝ) : 0 ≤ Real.sin (sg r) := by
  have h0 := Real.smoothTransition.nonneg (r - 1)
  have h1 := Real.smoothTransition.le_one (r - 1)
  have := Real.pi_pos
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · unfold sg
    exact mul_nonneg this.le (by linarith)
  · unfold sg
    nlinarith

lemma om0_dot {ε : ℝ} (hε : 0 < ε) (y : Fin 2 → ℝ) (hy : 0 < y 1) :
    0 < sd (om0 ε (QQ y)) 0 * uu ε 0 y + sd (om0 ε (QQ y)) 1 * uu ε 1 y
      + sd (om0 ε (QQ y)) 2 * uu ε 2 y := by
  have hcn := cs_sq (th ε (y 0))
  have hAB := cs_sq (sg (y 1 ^ 2))
  have h : ∀ i j : Fin 4, om0 ε (QQ y) ![ee i, ee j] = _ := fun i j => om0_apply ε (QQ y) (ee i) (ee j)
  simp only [f0_line, fS_line ε (QQ y) _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    fX_line ε (QQ y) _ rfl rfl rfl rfl rfl rfl rfl,
    fY_line ε (QQ y) _ rfl rfl rfl rfl rfl rfl rfl, rho_QQ] at h
  have q0 : QQ y 0 = y 0 := rfl
  have q1 : QQ y 1 = y 1 := rfl
  have q2 : QQ y 2 = 0 := rfl
  have q3 : QQ y 3 = 0 := rfl
  simp only [q0, q1, q2, q3, ee_apply] at h
  have h01 := h 0 1
  have h23 := h 2 3
  have h02 := h 0 2
  have h13 := h 1 3
  have h03 := h 0 3
  have h12 := h 1 2
  clear h
  have hk := dth_nonneg hε (y 0)
  have hd := dsg_nonpos (y 1 ^ 2)
  have hB := sin_sg_nonneg (y 1 ^ 2)
  have hc := Real.cos_le_one (th ε (y 0))
  have g0 : sd (om0 ε (QQ y)) 0 = om0 ε (QQ y) ![ee 0, ee 1] + om0 ε (QQ y) ![ee 2, ee 3] := rfl
  have g1 : sd (om0 ε (QQ y)) 1 = om0 ε (QQ y) ![ee 0, ee 2] - om0 ε (QQ y) ![ee 1, ee 3] := rfl
  have g2 : sd (om0 ε (QQ y)) 2 = om0 ε (QQ y) ![ee 0, ee 3] + om0 ε (QQ y) ![ee 1, ee 2] := rfl
  have u0 : uu ε 0 y = 2 * (Real.cos (sg (y 1 ^ 2)) ^ 2 +
    Real.sin (sg (y 1 ^ 2)) ^ 2 * Real.cos (th ε (y 0))) := rfl
  have u1 : uu ε 1 y = 2 * (Real.cos (sg (y 1 ^ 2)) * Real.sin (sg (y 1 ^ 2)) *
    (1 - Real.cos (th ε (y 0)))) := rfl
  have u2 : uu ε 2 y = 2 * (Real.sin (sg (y 1 ^ 2)) * Real.sin (th ε (y 0))) := rfl
  rw [g0, g1, g2, u0, u1, u2, h01, h23, h02, h13, h03, h12]
  clear h01 h23 h02 h13 h03 h12 g0 g1 g2 u0 u1 u2
  have key := dot_alg (s := y 1) (k := deriv (th ε) (y 0)) (d := deriv sg (y 1 ^ 2) * (2 * y 1)) hcn hAB
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, sub_zero, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ite_true, ite_false]
  generalize Real.cos (th ε (y 0)) = c at *
  generalize Real.sin (th ε (y 0)) = n at *
  generalize Real.cos (sg (y 1 ^ 2)) = A at *
  generalize Real.sin (sg (y 1 ^ 2)) = B at *
  generalize deriv (th ε) (y 0) = k at *
  generalize deriv sg (y 1 ^ 2) = D at *
  generalize y 1 = s at *
  have hneg : 0 ≤ -(k * (D * (2 * s)) * s ^ 2 * B * (1 - c) * (A ^ 2 + B ^ 2 * c) ^ 2) := by
    have e : -(k * (D * (2 * s)) * s ^ 2 * B * (1 - c) * (A ^ 2 + B ^ 2 * c) ^ 2) =
      k * (-D) * (2 * s) * s ^ 2 * B * (1 - c) * (A ^ 2 + B ^ 2 * c) ^ 2 := by ring
    have h1 : 0 ≤ -D := by linarith
    have h2 : 0 ≤ 1 - c := by linarith
    rw [e]
    positivity
  have hpos : 0 < 2 * (2 - k * (D * (2 * s)) * s ^ 2 * B * (1 - c) * (A ^ 2 + B ^ 2 * c) ^ 2) := by
    linarith
  rw [← key] at hpos
  refine lt_of_lt_of_eq hpos ?_
  ring

/-! ### The model integral -/

lemma pd_eq {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {j : Fin n} {y : Fin n → ℝ} {d : ℝ}
    (h : HasDerivAt (fun τ : ℝ => f (y + τ • Pi.single j 1)) d 0) : pd j f y = d :=
  (line_hasDerivAt (hf.differentiable (by simp) y) (Pi.single j 1)).unique h

lemma uu_contDiff (ε : ℝ) (k : Fin 3) : ContDiff ℝ ∞ (uu ε k) := by
  have y0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 0) := contDiff_apply ℝ ℝ 0
  have y1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 1) := contDiff_apply ℝ ℝ 1
  have a1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => Real.cos (th ε (y 0))) :=
    Real.contDiff_cos.comp ((th_contDiff ε).comp y0)
  have a2 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => Real.sin (th ε (y 0))) :=
    Real.contDiff_sin.comp ((th_contDiff ε).comp y0)
  have a3 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => Real.cos (sg (y 1 ^ 2))) :=
    Real.contDiff_cos.comp (sg_contDiff.comp (y1.pow 2))
  have a4 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => Real.sin (sg (y 1 ^ 2))) :=
    Real.contDiff_sin.comp (sg_contDiff.comp (y1.pow 2))
  fin_cases k
  · exact contDiff_const.mul ((a3.pow 2).add ((a4.pow 2).mul a1))
  · exact contDiff_const.mul ((a3.mul a4).mul (contDiff_const.sub a1))
  · exact contDiff_const.mul (a4.mul a2)

lemma shift00 (y : Fin 2 → ℝ) (τ : ℝ) :
    (y + τ • (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) 0 = y 0 + τ := by simp

lemma shift01 (y : Fin 2 → ℝ) (τ : ℝ) :
    (y + τ • (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) 1 = y 1 := by simp

lemma shift10 (y : Fin 2 → ℝ) (τ : ℝ) :
    (y + τ • (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) 0 = y 0 := by simp

lemma shift11 (y : Fin 2 → ℝ) (τ : ℝ) :
    (y + τ • (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) 1 = y 1 + τ := by simp

lemma uu_0 (ε : ℝ) (y : Fin 2 → ℝ) : uu ε 0 y = 2 * (Real.cos (sg (y 1 ^ 2)) ^ 2 +
    Real.sin (sg (y 1 ^ 2)) ^ 2 * Real.cos (th ε (y 0))) := rfl

lemma uu_1 (ε : ℝ) (y : Fin 2 → ℝ) : uu ε 1 y = 2 * (Real.cos (sg (y 1 ^ 2)) *
    Real.sin (sg (y 1 ^ 2)) * (1 - Real.cos (th ε (y 0)))) := rfl

lemma uu_2 (ε : ℝ) (y : Fin 2 → ℝ) : uu ε 2 y = 2 * (Real.sin (sg (y 1 ^ 2)) *
    Real.sin (th ε (y 0))) := rfl

lemma thq_line (ε : ℝ) (y : Fin 2 → ℝ) :
    HasDerivAt (fun τ : ℝ => th ε (y 0 + τ)) (deriv (th ε) (y 0)) 0 := by
  have h := hcomp ((th_contDiff ε).differentiable (by simp) (y 0)).hasDerivAt
    ((hasDerivAt_id (0 : ℝ)).const_add (y 0)) (by simp)
  exact h.congr_deriv (by ring)

lemma sgq_line (y : Fin 2 → ℝ) :
    HasDerivAt (fun τ : ℝ => sg ((y 1 + τ) ^ 2)) (deriv sg (y 1 ^ 2) * (2 * y 1)) 0 := by
  have h2 : HasDerivAt (fun τ : ℝ => (y 1 + τ) ^ 2) (2 * y 1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).pow 2
    exact h.congr_deriv (by simp)
  exact hcomp (sg_contDiff.differentiable (by simp) (y 1 ^ 2)).hasDerivAt h2 (by simp)

lemma uu_pd00 (ε : ℝ) (y : Fin 2 → ℝ) : pd 0 (uu ε 0) y =
    deriv (th ε) (y 0) * (2 * (-Real.sin (sg (y 1 ^ 2)) ^ 2 * Real.sin (th ε (y 0)))) := by
  apply pd_eq (uu_contDiff ε 0)
  simp only [uu_0, shift00, shift01]
  refine ((((thq_line ε y).cos.const_mul _).const_add _).const_mul 2).congr_deriv ?_
  rw [add_zero]; ring

lemma uu_pd01 (ε : ℝ) (y : Fin 2 → ℝ) : pd 0 (uu ε 1) y =
    deriv (th ε) (y 0) * (2 * (Real.cos (sg (y 1 ^ 2)) * Real.sin (sg (y 1 ^ 2)) *
      Real.sin (th ε (y 0)))) := by
  apply pd_eq (uu_contDiff ε 1)
  simp only [uu_1, shift00, shift01]
  refine ((((thq_line ε y).cos.const_sub 1).const_mul _).const_mul 2).congr_deriv ?_
  rw [add_zero]; ring

lemma uu_pd02 (ε : ℝ) (y : Fin 2 → ℝ) : pd 0 (uu ε 2) y =
    deriv (th ε) (y 0) * (2 * (Real.sin (sg (y 1 ^ 2)) * Real.cos (th ε (y 0)))) := by
  apply pd_eq (uu_contDiff ε 2)
  simp only [uu_2, shift00, shift01]
  refine (((thq_line ε y).sin.const_mul _).const_mul 2).congr_deriv ?_
  rw [add_zero]; ring

lemma uu_pd10 (ε : ℝ) (y : Fin 2 → ℝ) : pd 1 (uu ε 0) y =
    (deriv sg (y 1 ^ 2) * (2 * y 1)) * (2 * (-2 * Real.cos (sg (y 1 ^ 2)) *
      Real.sin (sg (y 1 ^ 2)) + 2 * Real.cos (sg (y 1 ^ 2)) * Real.sin (sg (y 1 ^ 2)) *
      Real.cos (th ε (y 0)))) := by
  apply pd_eq (uu_contDiff ε 0)
  simp only [uu_0, shift10, shift11]
  refine ((((sgq_line y).cos.pow 2).add (((sgq_line y).sin.pow 2).mul_const _)).const_mul
    2).congr_deriv ?_
  simp only [add_zero]
  norm_num
  ring

lemma uu_pd11 (ε : ℝ) (y : Fin 2 → ℝ) : pd 1 (uu ε 1) y =
    (deriv sg (y 1 ^ 2) * (2 * y 1)) * (2 * ((Real.cos (sg (y 1 ^ 2)) * Real.cos (sg (y 1 ^ 2)) -
      Real.sin (sg (y 1 ^ 2)) * Real.sin (sg (y 1 ^ 2))) * (1 - Real.cos (th ε (y 0))))) := by
  apply pd_eq (uu_contDiff ε 1)
  simp only [uu_1, shift10, shift11]
  refine ((((sgq_line y).cos.mul (sgq_line y).sin).mul_const _).const_mul 2).congr_deriv ?_
  simp only [add_zero]
  ring

lemma uu_pd12 (ε : ℝ) (y : Fin 2 → ℝ) : pd 1 (uu ε 2) y =
    (deriv sg (y 1 ^ 2) * (2 * y 1)) * (2 * (Real.cos (sg (y 1 ^ 2)) *
      Real.sin (th ε (y 0)))) := by
  apply pd_eq (uu_contDiff ε 2)
  simp only [uu_2, shift10, shift11]
  refine (((sgq_line y).sin.mul_const _).const_mul 2).congr_deriv ?_
  simp only [add_zero]
  ring
lemma flux_uu (ε : ℝ) (y : Fin 2 → ℝ) : flux (uu ε) 0 1 y =
    deriv (th ε) (y 0) * (deriv sg (y 1 ^ 2) * (2 * y 1)) *
      ((1 - Real.cos (th ε (y 0))) * Real.sin (sg (y 1 ^ 2))) := by
  have hcn := cs_sq (th ε (y 0))
  have hAB := cs_sq (sg (y 1 ^ 2))
  unfold flux Nn
  rw [uu_pd00, uu_pd01, uu_pd02, uu_pd10, uu_pd11, uu_pd12, uu_0, uu_1, uu_2]
  generalize Real.cos (th ε (y 0)) = c at *
  generalize Real.sin (th ε (y 0)) = n at *
  generalize Real.cos (sg (y 1 ^ 2)) = A at *
  generalize Real.sin (sg (y 1 ^ 2)) = B at *
  generalize deriv (th ε) (y 0) = k at *
  generalize deriv sg (y 1 ^ 2) * (2 * y 1) = D at *
  have hN : (2 * (A ^ 2 + B ^ 2 * c)) ^ 2 + (2 * (A * B * (1 - c))) ^ 2 + (2 * (B * n)) ^ 2 = 2 ^ 2 := by
    linear_combination 4 * B ^ 2 * hcn + 4 * (A^2 + B^2*c^2 + 1) * hAB
  rw [hN, Real.sqrt_sq (by norm_num)]
  unfold det3
  linear_combination k * D * (A^4*B - A^2*B^3*c + 2*A^2*B^3 - B^5*c + B^5) * hcn
    + k * D * (-A^2*B*c + A^2*B - B^3*c + B^3 - B*c + B) * hAB

lemma exists_star : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 0 < deriv Real.smoothTransition x := by
  obtain ⟨x, hx, h⟩ := exists_deriv_eq_slope Real.smoothTransition (zero_lt_one' ℝ)
    Real.smoothTransition.continuous.continuousOn
    (sT_contDiff.differentiable (by simp)).differentiableOn
  refine ⟨x, hx.1, hx.2, ?_⟩
  rw [h, Real.smoothTransition.one, Real.smoothTransition.zero]
  norm_num

lemma flux_uu_int {ε : ℝ} (hε : 0 < ε) {a b : Fin 2 → ℝ} (ha0 : a 0 < 0) (hb0 : 1 < ε * b 0)
    (ha1 : 0 < a 1) (ha1' : a 1 ≤ 1 / 2) (hb1 : 2 ≤ b 1) :
    ∫ y in Icc a b, flux (uu ε) 0 1 y < 0 := by
  have hcont : Continuous (fun y : Fin 2 → ℝ => -flux (uu ε) 0 1 y) := by
    have y0 : Continuous (fun y : Fin 2 → ℝ => y 0) := continuous_apply 0
    have y1 : Continuous (fun y : Fin 2 → ℝ => y 1) := continuous_apply 1
    have c1 := (dth_contDiff ε).continuous
    have c2 := ((contDiff_infty_iff_deriv.1 sg_contDiff).2).continuous
    have c3 := (th_contDiff ε).continuous
    have c4 := sg_contDiff.continuous
    simp only [flux_uu]
    exact (((c1.comp y0).mul ((c2.comp (y1.pow 2)).mul (continuous_const.mul y1))).mul
      ((continuous_const.sub (Real.continuous_cos.comp (c3.comp y0))).mul
        (Real.continuous_sin.comp (c4.comp (y1.pow 2))))).neg
  have hnn : ∀ y ∈ Icc a b, 0 ≤ -flux (uu ε) 0 1 y := by
    intro y hy
    have h1 : 0 < y 1 := ha1.trans_le (hy.1 1)
    have h2 := dth_nonneg hε (y 0)
    have h3 := dsg_nonpos (y 1 ^ 2)
    have h4 := sin_sg_nonneg (y 1 ^ 2)
    have h5 : 0 ≤ 1 - Real.cos (th ε (y 0)) := by linarith [Real.cos_le_one (th ε (y 0))]
    have h6 : 0 ≤ -deriv sg (y 1 ^ 2) := by linarith
    rw [flux_uu]
    have : 0 ≤ deriv (th ε) (y 0) * (-deriv sg (y 1 ^ 2) * (2 * y 1)) *
      ((1 - Real.cos (th ε (y 0))) * Real.sin (sg (y 1 ^ 2))) := by positivity
    linarith
  obtain ⟨x, hx0, hx1, hx⟩ := exists_star
  have hpi := Real.pi_pos
  have hT0 := Real.smoothTransition.pos_of_pos hx0
  have hT1 := Real.smoothTransition.lt_one_of_lt_one hx1
  let ys : Fin 2 → ℝ := ![x / ε, Real.sqrt (1 + x)]
  have ys0 : ε * ys 0 = x := by
    change ε * (x / ε) = x
    field_simp
  have ys1 : ys 1 ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have ys1p : 0 < ys 1 := Real.sqrt_pos.2 (by linarith)
  have hstar : 0 < -flux (uu ε) 0 1 ys := by
    rw [flux_uu, dth_eq, dsg_eq, ys0, ys1]
    have e1 : th ε (ys 0) = 2 * Real.pi * Real.smoothTransition x := by unfold th; rw [ys0]
    have e2 : sg (1 + x) = Real.pi * (1 - Real.smoothTransition x) := by
      unfold sg; rw [add_sub_cancel_left]
    have h1 : 0 < 1 - Real.cos (th ε (ys 0)) := by
      have h2 : Real.cos (th ε (ys 0)) ≠ 1 := by
        rw [e1]
        intro h
        rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)] at h
        have : 0 < 2 * Real.pi * Real.smoothTransition x := by positivity
        linarith
      have := lt_of_le_of_ne (Real.cos_le_one _) h2
      linarith
    have h2 : 0 < Real.sin (sg (1 + x)) := by
      rw [e2]
      have : 0 < 1 - Real.smoothTransition x := by linarith
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [add_sub_cancel_left]
    have : 0 < 2 * Real.pi * (deriv Real.smoothTransition x * ε) *
      ((Real.pi * deriv Real.smoothTransition x) * (2 * ys 1)) *
      ((1 - Real.cos (th ε (ys 0))) * Real.sin (sg (1 + x))) := by positivity
    linarith
  have hint : IntegrableOn (fun y => -flux (uu ε) 0 1 y) (Icc a b) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hpos : 0 < ∫ y in Icc a b, -flux (uu ε) 0 1 y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc hnn) hint]
    have hW : IsOpen ({y | 0 < -flux (uu ε) 0 1 y} ∩ (Set.pi univ fun i => Ioo (a i) (b i))) :=
      (isOpen_lt continuous_const hcont).inter
        (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
    have hne : ({y | 0 < -flux (uu ε) 0 1 y} ∩ (Set.pi univ fun i => Ioo (a i) (b i))).Nonempty := by
      refine ⟨ys, hstar, fun i _ => ?_⟩
      fin_cases i
      · constructor
        · change a 0 < ys 0
          have : 0 < ys 0 := by change 0 < x / ε; positivity
          linarith
        · change ys 0 < b 0
          by_contra hc
          have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hε.le
          linarith
      · constructor
        · change a 1 < ys 1
          nlinarith
        · change ys 1 < b 1
          nlinarith
    refine (hW.measure_pos volume hne).trans_le (measure_mono ?_)
    rintro y ⟨h1, h2⟩
    exact ⟨(ne_of_gt h1 : _ ≠ _), ⟨fun i => (h2 i trivial).1.le, fun i => (h2 i trivial).2.le⟩⟩
  rw [integral_neg] at hpos
  linarith

/-! ### Constancy along a path -/

lemma path_const {g : unitInterval → Fin 3 → (Fin 2 → ℝ) → ℝ} {a b : Fin 2 → ℝ} (hab : a ≤ b)
    (hg : ∀ τ, ∀ y ∈ Icc a b, ∀ k, ContDiffAt ℝ ∞ (g τ k) y)
    (hc : ∀ k, ContinuousOn (fun z : unitInterval × (Fin 2 → ℝ) => g z.1 k z.2) (univ ×ˢ Icc a b))
    (hN : ∀ τ, ∀ y ∈ Icc a b, 0 < g τ 0 y ^ 2 + g τ 1 y ^ 2 + g τ 2 y ^ 2)
    (hedge : ∀ τ, ∀ y ∈ Icc a b, (y 0 = a 0 ∨ y 0 = b 0 ∨ y 1 = a 1 ∨ y 1 = b 1) →
      ∀ k, g τ k y = g 0 k y) :
    ∫ y in Icc a b, flux (g 0) 0 1 y = ∫ y in Icc a b, flux (g 1) 0 1 y := by
  have hloc : IsLocallyConstant (fun τ => ∫ y in Icc a b, flux (g τ) 0 1 y) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro τ0
    have hev : ∀ᶠ τ in nhds τ0, ∀ y ∈ Icc a b, y ∈ Icc a b →
        0 < g τ 0 y * g τ0 0 y + g τ 1 y * g τ0 1 y + g τ 2 y * g τ0 2 y := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually (fun y hy => ?_)
      have hd : ContinuousOn (fun z : unitInterval × (Fin 2 → ℝ) =>
          g z.1 0 z.2 * g τ0 0 z.2 + g z.1 1 z.2 * g τ0 1 z.2 + g z.1 2 z.2 * g τ0 2 z.2)
          (univ ×ˢ Icc a b) := by
        have h1 : ∀ k, ContinuousOn (fun z : unitInterval × (Fin 2 → ℝ) => g τ0 k z.2)
            (univ ×ˢ Icc a b) := fun k =>
          (hc k).comp (f := fun z : unitInterval × (Fin 2 → ℝ) => (τ0, z.2))
            (by fun_prop) (fun z hz => ⟨trivial, hz.2⟩)
        exact (((hc 0).mul (h1 0)).add ((hc 1).mul (h1 1))).add ((hc 2).mul (h1 2))
      have h2 := hd (τ0, y) ⟨trivial, hy⟩
      have h3 : 0 < g τ0 0 y * g τ0 0 y + g τ0 1 y * g τ0 1 y + g τ0 2 y * g τ0 2 y := by
        have := hN τ0 y hy
        nlinarith
      have h4 := h2.eventually (lt_mem_nhds h3)
      rw [eventually_nhdsWithin_iff] at h4
      filter_upwards [h4] with z hz hz2
      exact hz ⟨trivial, hz2⟩
    filter_upwards [hev] with τ hτ
    exact homotopy_step hab (hg τ) (hg τ0) (fun y hy => hτ y hy hy)
      (fun y hy he k => by rw [hedge τ y hy he k, hedge τ0 y hy he k])
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

/-! ### No path -/

noncomputable def sdL (k : Fin 3) : Alt 2 →L[ℝ] ℝ :=
  (![ContinuousAlternatingMap.apply ℝ E ℝ ![ee 0, ee 1] + ContinuousAlternatingMap.apply ℝ E ℝ ![ee 2, ee 3],
    ContinuousAlternatingMap.apply ℝ E ℝ ![ee 0, ee 2] - ContinuousAlternatingMap.apply ℝ E ℝ ![ee 1, ee 3],
    ContinuousAlternatingMap.apply ℝ E ℝ ![ee 0, ee 3] + ContinuousAlternatingMap.apply ℝ E ℝ ![ee 1, ee 2]] :
    Fin 3 → (Alt 2 →L[ℝ] ℝ)) k

lemma sdL_apply (k : Fin 3) (w : Alt 2) : sdL k w = sd w k := by
  fin_cases k <;> rfl

lemma pf_cont : Continuous pf := by
  have h : ∀ i j, Continuous (fun w : Alt 2 => w ![ee i, ee j]) := fun i j =>
    (ContinuousAlternatingMap.apply ℝ E ℝ ![ee i, ee j]).continuous
  exact (((h 0 1).mul (h 2 3)).sub ((h 0 2).mul (h 1 3))).add ((h 0 3).mul (h 1 2))

lemma no_path {ε : ℝ} (hε : 0 < ε) (f : unitInterval → E → Alt 2)
    (hsm : ∀ τ, ContDiffOn ℝ ∞ (f τ) U)
    (hcont : ContinuousOn (fun z : unitInterval × E => f z.1 z.2) (univ ×ˢ U))
    (hnd : ∀ τ, ∀ p ∈ U, ∀ v : E, (∀ w : E, f τ p ![v, w] = 0) → v = 0)
    (h0 : ∀ p ∈ U, f 0 p = om0 ε p) (h1 : ∀ p ∈ U, f 1 p = om1 ε p)
    (L : Set E) (hL : IsCompact L) (hLU : L ⊆ U)
    (hL0 : ∀ τ, ∀ p ∈ U, p ∉ L → f τ p = om0 ε p) : False := by
  -- the box
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ L, |p 0| ≤ R ∧ |p 1| ≤ R := by
    obtain ⟨R0, h0⟩ := hL.exists_bound_of_continuousOn (coord_cont 0).continuousOn
    obtain ⟨R1, h1⟩ := hL.exists_bound_of_continuousOn (coord_cont 1).continuousOn
    refine ⟨max (max R0 R1) 0, le_max_right _ _, fun p hp => ⟨?_, ?_⟩⟩
    · exact (h0 p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (h1 p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ L, m ≤ rho p := by
    refine hL.exists_forall_le' rho_contDiff.continuous.continuousOn (fun p hp => ?_)
    have h := hLU hp
    by_contra hc
    have h4 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 0 := not_lt.1 hc
    refine h ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  set δ := min (1 / 2) (m / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ m / 2 := min_le_right _ _
  set a : Fin 2 → ℝ := ![-(R + 1), δ] with ha
  set b : Fin 2 → ℝ := ![R + 1 + 1 / ε, R + 2] with hb
  have a0 : a 0 = -(R + 1) := rfl
  have a1 : a 1 = δ := rfl
  have b0 : b 0 = R + 1 + 1 / ε := rfl
  have b1 : b 1 = R + 2 := rfl
  have hεi : 0 < 1 / ε := by positivity
  have hb0 : 1 < ε * b 0 := by
    rw [b0, mul_add, mul_one_div_cancel hε.ne']
    have : 0 < ε * (R + 1) := by positivity
    linarith
  have hab : a ≤ b := by
    intro i
    fin_cases i
    · change a 0 ≤ b 0
      rw [a0, b0]; linarith
    · change a 1 ≤ b 1
      rw [a1, b1]; linarith
  have hy1 : ∀ y ∈ Icc a b, 0 < y 1 := fun y hy => hδ0.trans_le (hy.1 1)
  have hQU : ∀ y ∈ Icc a b, QQ y ∈ U := by
    intro y hy h
    have : y 1 = 0 := h.1
    linarith [hy1 y hy]
  -- edges
  have hedge : ∀ y ∈ Icc a b, (y 0 = a 0 ∨ y 0 = b 0 ∨ y 1 = a 1 ∨ y 1 = b 1) →
      QQ y ∉ L ∧ om0 ε (QQ y) = om1 ε (QQ y) ∧ ∀ k, uu ε k y = (![2, 0, 0] : Fin 3 → ℝ) k := by
    intro y hy he
    have q0 : QQ y 0 = y 0 := rfl
    have q1 : QQ y 1 = y 1 := rfl
    have hthe : Real.cos (th ε (y 0)) = 1 → Real.sin (th ε (y 0)) = 0 →
        ∀ k, uu ε k y = (![2, 0, 0] : Fin 3 → ℝ) k := by
      intro hc hn k
      have hAB := cs_sq (sg (y 1 ^ 2))
      fin_cases k
      · change 2 * _ = (2 : ℝ)
        rw [hc, mul_one, hAB, mul_one]
      · change 2 * _ = (0 : ℝ)
        rw [hc]; ring
      · change 2 * _ = (0 : ℝ)
        rw [hn]; ring
    have hsge : Real.cos (sg (y 1 ^ 2)) ^ 2 = 1 → Real.sin (sg (y 1 ^ 2)) = 0 →
        ∀ k, uu ε k y = (![2, 0, 0] : Fin 3 → ℝ) k := by
      intro hA hB k
      fin_cases k
      · change 2 * _ = (2 : ℝ)
        rw [hA, hB]; ring
      · change 2 * _ = (0 : ℝ)
        rw [hB]; ring
      · change 2 * _ = (0 : ℝ)
        rw [hB]; ring
    rcases he with h | h | h | h
    · have hneg : ε * y 0 < 0 := by rw [h, a0]; nlinarith
      refine ⟨fun hL' => ?_, om_agree _ (Or.inl hneg), hthe ?_ ?_⟩
      · have := (abs_le.1 (hR _ hL').1).1
        rw [q0, h, a0] at this
        linarith
      · rw [th_small hneg.le, Real.cos_zero]
      · rw [th_small hneg.le, Real.sin_zero]
    · have hbig : 1 < ε * y 0 := by rw [h]; exact hb0
      refine ⟨fun hL' => ?_, om_agree _ (Or.inr (Or.inl hbig)), hthe ?_ ?_⟩
      · have := (abs_le.1 (hR _ hL').1).2
        rw [q0, h, b0] at this
        linarith
      · rw [th_big hbig.le, Real.cos_two_pi]
      · rw [th_big hbig.le, Real.sin_two_pi]
    · have hs : y 1 ^ 2 < 1 / 2 := by rw [h, a1]; nlinarith
      refine ⟨fun hL' => ?_, om_agree _ (Or.inr (Or.inr (Or.inr (by rw [rho_QQ]; exact hs)))),
        hsge ?_ ?_⟩
      · have := hm _ hL'
        rw [rho_QQ, h, a1] at this
        nlinarith
      · rw [sg_small (by linarith), Real.cos_pi]; norm_num
      · rw [sg_small (by linarith), Real.sin_pi]
    · have hs : 2 < y 1 ^ 2 := by rw [h, b1]; nlinarith
      refine ⟨fun hL' => ?_, om_agree _ (Or.inr (Or.inr (Or.inl (by rw [rho_QQ]; exact hs)))),
        hsge ?_ ?_⟩
      · have := (abs_le.1 (hR _ hL').2).2
        rw [q1, h, b1] at this
        linarith
      · rw [sg_big hs.le, Real.cos_zero]; norm_num
      · rw [sg_big hs.le, Real.sin_zero]
  -- the maps
  let g : unitInterval → Fin 3 → (Fin 2 → ℝ) → ℝ := fun τ k y => sdL k (f τ (QQ y))
  have hgs : ∀ τ, ∀ y ∈ Icc a b, ∀ k, ContDiffAt ℝ ∞ (g τ k) y := by
    intro τ y hy k
    have h2 : ContDiffAt ℝ ∞ (f τ) (QQ y) := (hsm τ).contDiffAt (U_open.mem_nhds (hQU y hy))
    exact (sdL k).contDiff.contDiffAt.comp y (h2.comp y QQ_contDiff.contDiffAt)
  have hQc : ContinuousOn (fun z : unitInterval × (Fin 2 → ℝ) => f z.1 (QQ z.2)) (univ ×ˢ Icc a b) :=
    hcont.comp (f := fun z : unitInterval × (Fin 2 → ℝ) => (z.1, QQ z.2))
      ((continuous_fst.prodMk (QQ_contDiff.continuous.comp continuous_snd)).continuousOn)
      (fun z hz => ⟨trivial, hQU _ hz.2⟩)
  have hgc : ∀ k, ContinuousOn (fun z : unitInterval × (Fin 2 → ℝ) => g z.1 k z.2)
      (univ ×ˢ Icc a b) := fun k => (sdL k).continuous.comp_continuousOn hQc
  have hpf : ∀ τ, ∀ y ∈ Icc a b, 0 < pf (f τ (QQ y)) := by
    intro τ y hy
    have hc : Continuous (fun τ => pf (f τ (QQ y))) := by
      rw [← continuousOn_univ]
      exact pf_cont.comp_continuousOn (hQc.comp (f := fun τ : unitInterval => (τ, y))
        (by fun_prop) (fun τ _ => ⟨trivial, hy⟩))
    by_contra hneg
    have h1' : 0 < pf (f 1 (QQ y)) := by
      rw [h1 _ (hQU y hy), (om1_QQ ε y).2]; exact one_pos
    obtain ⟨τ', hτ'⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨τ, not_lt.1 hneg⟩ ⟨1, h1'.le⟩
    exact pf_ne (hnd τ' _ (hQU y hy)) hτ'
  have hN : ∀ τ, ∀ y ∈ Icc a b, 0 < g τ 0 y ^ 2 + g τ 1 y ^ 2 + g τ 2 y ^ 2 := by
    intro τ y hy
    have := sd_pos (hpf τ y hy)
    simpa only [g, sdL_apply] using this
  have hI := path_const hab hgs hgc hN (fun τ y hy he k => by
    have h2 := (hedge y hy he).1
    simp only [g]
    rw [hL0 τ _ (hQU y hy) h2, hL0 0 _ (hQU y hy) h2])
  -- the end at time one
  have hI1 : ∫ y in Icc a b, flux (g 1) 0 1 y = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc ?_).trans (by simp)
    intro y hy
    have hpd : ∀ (k : Fin 3) (j : Fin 2), pd j (g 1 k) y = 0 := by
      intro k j
      have hev : g 1 k =ᶠ[nhds y] fun _ => (![2, 0, 0] : Fin 3 → ℝ) k := by
        have hop : IsOpen {y : Fin 2 → ℝ | 0 < y 1} := isOpen_lt continuous_const (continuous_apply 1)
        filter_upwards [hop.mem_nhds (hy1 y hy)] with z hz
        have hzU : QQ z ∈ U := by
          intro h
          have : z 1 = 0 := h.1
          have hz' : 0 < z 1 := hz
          linarith
        simp only [g]
        rw [sdL_apply, h1 _ hzU, (om1_QQ ε z).1]
      unfold pd
      rw [hev.fderiv_eq]
      simp
    change flux (g 1) 0 1 y = 0
    unfold flux
    rw [hpd, hpd, hpd, hpd, hpd, hpd]
    unfold det3
    ring
  -- the end at time zero
  have hI0 : ∫ y in Icc a b, flux (g 0) 0 1 y = ∫ y in Icc a b, flux (uu ε) 0 1 y := by
    refine homotopy_step hab (hgs 0) (fun y _ k => (uu_contDiff ε k).contDiffAt) ?_ ?_
    · intro y hy
      have := om0_dot hε y (hy1 y hy)
      simp only [g, sdL_apply]
      rw [h0 _ (hQU y hy)]
      exact this
    · intro y hy he k
      obtain ⟨-, h2, h3⟩ := hedge y hy he
      simp only [g, sdL_apply]
      rw [h0 _ (hQU y hy), h2, (om1_QQ ε y).1, h3 k]
  have hneg := flux_uu_int hε (a := a) (b := b) (by rw [a0]; linarith) hb0 hδ0 hδ1
    (by rw [b1]; linarith)
  rw [← hI0, hI, hI1] at hneg
  exact lt_irrefl _ hneg

/-! ### Assembly -/

instance U_nonempty : Nonempty U := ⟨⟨mk4 0 1 0 0, by intro h; have := h.1; simp at this⟩⟩

noncomputable instance U_charted : ChartedSpace E U :=
  U_open.isOpenEmbedding_subtypeVal.singletonChartedSpace

instance U_manifold : IsManifold (modelWithCornersSelf ℝ E) ∞ U :=
  U_open.isOpenEmbedding_subtypeVal.isManifold_singleton

lemma chart_coe (a x : U) : chartAt E a x = x.1 := rfl

lemma chart_target (a : U) : (chartAt E a).target = U := by
  have h : (chartAt E a).target = range (Subtype.val : U → E) :=
    U_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target
  rw [h, Subtype.range_val]

lemma chart_source (a : U) : (chartAt E a).source = univ :=
  U_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source

lemma smooth_const {k : ℕ} (w : E → Alt k) (hw : ContDiff ℝ ∞ w) :
    OMA.S_mo_390272.SmoothForm (M := U) (fun _ => w) := by
  refine ⟨fun a => hw.contDiffOn, ?_⟩
  intro a b x _ _ transition
  have hx : x.1 ∈ U := x.2
  have hev : transition =ᶠ[nhds (chartAt E a x)] id := by
    filter_upwards [U_open.mem_nhds hx] with u hu
    have hu' : u ∈ (chartAt E a).target := by rw [chart_target]; exact hu
    exact (chartAt E a).right_inv hu'
  rw [hev.fderiv_eq, fderiv_id]
  ext v
  rfl

lemma symplectic_const (w : E → Alt 2) (hw : ContDiff ℝ ∞ w)
    (hnd : ∀ p v : E, (∀ z, w p ![v, z] = 0) → v = 0) (hcl : ∀ p, extDeriv w p = 0) :
    OMA.S_mo_390272.Symplectic (M := U) (fun _ => w) :=
  ⟨⟨smooth_const w hw, fun _ u _ v h => hnd u v h⟩, fun _ u _ => hcl u⟩

lemma core_compact {ε : ℝ} (hε : 0 < ε) :
    IsCompact {p : E | 0 ≤ ε * p 0 ∧ ε * p 0 ≤ 1 ∧ 1 / 2 ≤ rho p ∧ rho p ≤ 2} := by
  have h0 := coord_cont 0
  have hr : Continuous rho := rho_contDiff.continuous
  have hcl : IsClosed {p : E | 0 ≤ ε * p 0 ∧ ε * p 0 ≤ 1 ∧ 1 / 2 ≤ rho p ∧ rho p ≤ 2} :=
    (isClosed_le continuous_const (continuous_const.mul h0)).inter
      ((isClosed_le (continuous_const.mul h0) continuous_const).inter
        ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const)))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1 / ε + 2)).subset ?_
  rintro p ⟨h1, h2, -, h4⟩
  rw [mem_closedBall_zero_iff]
  have hi : 0 < 1 / ε := by positivity
  have hp0 : 0 ≤ p 0 := by
    by_contra hc
    nlinarith [not_le.1 hc]
  have hp1 : p 0 ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  have h5 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ 2 := h4
  nlinarith

lemma main_false : ¬ (type_of% @OMA.S_mo_390272.main) := by
  intro H
  obtain ⟨ε, hε, hsmall⟩ := exists_eps
  haveI := U_noncompact
  haveI := U_simply
  have hs0 := symplectic_const (om0 ε) (om0_contDiff ε) (om0_nondeg hsmall) (om0_closed ε)
  have hs1 := symplectic_const (om1 ε) (om1_contDiff ε) (om1_nondeg ε) (om1_closed ε)
  have hK := core_compact hε
  set K0 : Set E := {p : E | 0 ≤ ε * p 0 ∧ ε * p 0 ≤ 1 ∧ 1 / 2 ≤ rho p ∧ rho p ≤ 2} with hK0
  have hKU : K0 ⊆ U := by
    rintro p ⟨-, -, h3, -⟩ ⟨h4, h5, h6⟩
    have h7 : 1 / 2 ≤ p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := h3
    rw [h4, h5, h6] at h7
    norm_num at h7
  obtain ⟨F, L, hL, hF0, hF1, hpath, hF⟩ := H U (fun _ => om0 ε) (fun _ => om1 ε) hs0 hs1
    ⟨fun _ => dif ε, smooth_const _ (dif_contDiff ε), fun _ u _ => om_cohom ε u⟩
    ⟨Subtype.val ⁻¹' K0, U_open.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      hK (by rw [Subtype.range_val]; exact hKU), by
      intro a x _ hx
      change om0 ε x.1 = om1 ε x.1
      apply om_agree
      have hx' : x.1 ∉ K0 := hx
      by_contra hc
      push Not at hc
      exact hx' ⟨hc.1, hc.2.1, hc.2.2.2, hc.2.2.1⟩⟩
  let a0 : U := Classical.arbitrary U
  have hsrc : ∀ x : U, x ∈ (chartAt E a0).source := fun x => by rw [chart_source]; trivial
  refine no_path hε (fun τ => F τ a0) ?_ ?_ ?_ ?_ ?_ (Subtype.val '' L)
    (hL.image continuous_subtype_val) ?_ ?_
  · intro τ
    have := (hF τ).1.1.1 a0
    rwa [chart_target] at this
  · have h := hpath a0 0
    rw [chart_target] at h
    have h2 := (continuousMultilinearCurryFin0 ℝ E (Alt 2)).continuous.comp_continuousOn h
    refine h2.congr (fun z _ => ?_)
    simp [iteratedFDeriv_zero_eq_comp]
  · intro τ p hp v hv
    exact (hF τ).1.2 a0 p (by rw [chart_target]; exact hp) v hv
  · intro p hp
    exact hF0 a0 ⟨p, hp⟩ (hsrc _) trivial
  · intro p hp
    exact hF1 a0 ⟨p, hp⟩ (hsrc _) trivial
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro τ p hp hpL
    exact (hF τ).2 a0 ⟨p, hp⟩ (hsrc _) (fun h => hpL ⟨_, h, rfl⟩)

end OMA.X390272

/-- The answer is negative: a simply connected open four-manifold, the complement of a line in
four-space, carries two cohomologous symplectic forms, equal off a compact set, which no path of
nondegenerate forms fixed off a compact set can join. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390272.main) := by
  exact OMA.X390272.main_false
