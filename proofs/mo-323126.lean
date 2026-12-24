import OMAStatements.S_mo_323126

/-!
# Proof of MO 323126: Weakly geodesible vector fields on the punctured plane

We prove all three questions affirmatively via explicit smooth Riemannian metrics $g$ and smooth
functions $u$ on $\mathbb{R}^2 \setminus \{0\}$:

1. **General constant-matrix conformal metrics** $g(x, y) = e^{2\phi(x, y)}(a\,dx^2 + 2b\,dx\,dy + c\,dy^2)$
   with constant $a > 0, \Delta_0 = ac - b^2 > 0$: we compute all Levi-Civita Christoffel symbols,
   the signed geodesic curvature times speed, and the Gaussian curvature
   $K_g = -e^{-2\phi}(c\phi_{xx} - 2b\phi_{xy} + a\phi_{yy})/\Delta_0$.

2. **Questions 1 & 2 (Van der Pol $V(x, y) = (y - x^3 + x, -x)$ with BOTH $K_g < 0$ and $K_g > 0$):**
   Under $T(x, y) = (X, Y) = (x + \frac{1}{2}y, \frac{\sqrt{3}}{2}y)$, $R^2 = X^2 + Y^2 = x^2 + xy + y^2$,
   and $M = \bigl(\begin{smallmatrix} 1 & 1/2 \\ 1/2 & 1 \end{smallmatrix}\bigr)$ ($\Delta_0 = 3/4$),
   the Dulac function $\lambda = R^{-5/2}$ satisfies $-\operatorname{div}_{X,Y}(\lambda\tilde V) > 0$
   everywhere on $\mathbb{R}^2 \setminus \{0\}$. Explicit 5-term algebraic solutions $(\tilde\phi, \tilde u)$
   of $\Delta_{X,Y}\tilde\phi = -\operatorname{div}_{X,Y}(\lambda\tilde V)$ and
   $\nabla\tilde u = J(\nabla\tilde\phi + \lambda\tilde V)$ combine with the flat cylinder metric
   $\phi_0 = -\log R$ and global smooth argument $u_0 = \operatorname{Im}\operatorname{Log}(-Z_T)$
   to give $V \cdot u_\sigma = \kappa_{g_\sigma}|V|_{g_\sigma}$ with $K_{g_{+1}} < 0$ and $K_{g_{-1}} > 0$.

3. **Question 3 (Degree-5 non-geodesible polynomial system $Y$ from MO #274981):**
   On the flat cylinder metric $g_0 = (x^2 + y^2)^{-1}(dx^2 + dy^2)$, writing
   $Y(x, y) = (A(r)x - B(r)y, A(r)y + B(r)x)$ with $A(r) = (1 - r^2)(r^2 - 3)$ and $B(r) = 2 - r^2$,
   we have $A(r) + iB(r) \notin (-\infty, 0]$ everywhere, so
   $u_Y(x, y) = \operatorname{Im}\operatorname{Log}(A(r) + iB(r))$ is globally $C^\infty$ on
   $\mathbb{R}^2 \setminus \{0\}$ and satisfies $Y \cdot u_Y = \kappa_{g_0}|Y|_{g_0}$.
-/

open Set Filter Topology
open OMA.S_mo_323126

namespace OMA.P_mo_323126

/-! ## Section 1: First-Order Gradient Calculus (`HasGradAt`) & `Complex.log` Helpers -/

lemma isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

lemma sq_add_sq_pos {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra h
  push Not at h
  have h1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  exact hp (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

/-- The continuous linear functional `(x, y) ↦ a * x + b * y` on `ℝ × ℝ`. -/
noncomputable def lin2 (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma lin2_apply (a b : ℝ) (v : ℝ × ℝ) : lin2 a b v = a * v.1 + b * v.2 := by
  simp [lin2]

/-- Predicate asserting that `f : ℝ × ℝ → ℝ` has Fréchet derivative `(fx, fy)` at `p`. -/
def HasGradAt (f : ℝ × ℝ → ℝ) (fx fy : ℝ) (p : ℝ × ℝ) : Prop :=
  HasFDerivAt f (lin2 fx fy) p

lemma HasGradAt.partialX {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) : partialX f p = fx := by
  simp [S_mo_323126.partialX, hf.fderiv]

lemma HasGradAt.partialY {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) : partialY f p = fy := by
  simp [S_mo_323126.partialY, hf.fderiv]

lemma HasGradAt.congr_val {f : ℝ × ℝ → ℝ} {fx fy fx' fy' : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hx : fx = fx') (hy : fy = fy') : HasGradAt f fx' fy' p := by
  subst hx; subst hy; exact hf

lemma HasGradAt.congr_eq {f g : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hfg : g =ᶠ[𝓝 p] f) : HasGradAt g fx fy p :=
  HasFDerivAt.congr_of_eventuallyEq hf hfg

lemma hasGradAt_fst (p : ℝ × ℝ) : HasGradAt Prod.fst 1 0 p := by
  unfold HasGradAt
  have h : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hlin : ContinuousLinearMap.fst ℝ ℝ ℝ = lin2 1 0 := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp
  rwa [hlin] at h

lemma hasGradAt_snd (p : ℝ × ℝ) : HasGradAt Prod.snd 0 1 p := by
  unfold HasGradAt
  have h : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hlin : ContinuousLinearMap.snd ℝ ℝ ℝ = lin2 0 1 := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp
  rwa [hlin] at h

lemma hasGradAt_const (c : ℝ) (p : ℝ × ℝ) : HasGradAt (fun _ : ℝ × ℝ => c) 0 0 p := by
  unfold HasGradAt
  have h : HasFDerivAt (fun _ : ℝ × ℝ => c) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p := hasFDerivAt_const c p
  have hlin : (0 : (ℝ × ℝ) →L[ℝ] ℝ) = lin2 0 0 := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp
  rwa [hlin] at h

lemma HasGradAt.add {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hg : HasGradAt g gx gy p) :
    HasGradAt (fun q => f q + g q) (fx + gx) (fy + gy) p := by
  unfold HasGradAt at hf hg ⊢
  have h : HasFDerivAt (fun q => f q + g q) (lin2 fx fy + lin2 gx gy) p := HasFDerivAt.add hf hg
  have hlin : lin2 fx fy + lin2 gx gy = lin2 (fx + gx) (fy + gy) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  rwa [hlin] at h

lemma HasGradAt.sub {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hg : HasGradAt g gx gy p) :
    HasGradAt (fun q => f q - g q) (fx - gx) (fy - gy) p := by
  unfold HasGradAt at hf hg ⊢
  have h : HasFDerivAt (fun q => f q - g q) (lin2 fx fy - lin2 gx gy) p := HasFDerivAt.sub hf hg
  have hlin : lin2 fx fy - lin2 gx gy = lin2 (fx - gx) (fy - gy) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  rwa [hlin] at h

lemma HasGradAt.neg {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) : HasGradAt (fun q => -f q) (-fx) (-fy) p := by
  unfold HasGradAt at hf ⊢
  have h : HasFDerivAt (fun q => -f q) (-lin2 fx fy) p := HasFDerivAt.neg hf
  have hlin : -lin2 fx fy = lin2 (-fx) (-fy) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  rwa [hlin] at h

lemma HasGradAt.const_mul {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (c : ℝ) :
    HasGradAt (fun q => c * f q) (c * fx) (c * fy) p := by
  unfold HasGradAt at hf ⊢
  have h : HasFDerivAt (fun q => c * f q) (c • lin2 fx fy) p := HasFDerivAt.const_mul hf c
  have hlin : c • lin2 fx fy = lin2 (c * fx) (c * fy) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  rwa [hlin] at h

lemma HasGradAt.mul {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hg : HasGradAt g gx gy p) :
    HasGradAt (fun q => f q * g q) (fx * g p + f p * gx) (fy * g p + f p * gy) p := by
  unfold HasGradAt at hf hg ⊢
  have h : HasFDerivAt (fun q => f q * g q) (f p • lin2 gx gy + g p • lin2 fx fy) p :=
    HasFDerivAt.mul hf hg
  have hlin : f p • lin2 gx gy + g p • lin2 fx fy =
      lin2 (fx * g p + f p * gx) (fy * g p + f p * gy) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  rwa [hlin] at h

lemma HasGradAt.inv {g : ℝ × ℝ → ℝ} {gx gy : ℝ} {p : ℝ × ℝ}
    (hg : HasGradAt g gx gy p) (hgn : g p ≠ 0) :
    HasGradAt (fun q => (g q)⁻¹) (-(gx / g p ^ 2)) (-(gy / g p ^ 2)) p := by
  unfold HasGradAt at hg ⊢
  have h := (hasDerivAt_inv hgn).comp_hasFDerivAt p hg
  have hlin : (-(g p ^ 2)⁻¹) • lin2 gx gy = lin2 (-(gx / g p ^ 2)) (-(gy / g p ^ 2)) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp [div_eq_mul_inv]; ring
  rwa [hlin] at h

lemma HasGradAt.div {f g : ℝ × ℝ → ℝ} {fx fy gx gy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hg : HasGradAt g gx gy p) (hgn : g p ≠ 0) :
    HasGradAt (fun q => f q / g q)
      ((fx * g p - f p * gx) / g p ^ 2) ((fy * g p - f p * gy) / g p ^ 2) p := by
  have h : HasGradAt (fun q => f q * (g q)⁻¹)
      ((fx * g p - f p * gx) / g p ^ 2) ((fy * g p - f p * gy) / g p ^ 2) p :=
    (hf.mul (hg.inv hgn)).congr_val (by field_simp [hgn]; ring) (by field_simp [hgn]; ring)
  exact h.congr_eq (Filter.Eventually.of_forall fun q => div_eq_mul_inv (f q) (g q))

lemma HasGradAt.pow {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (n : ℕ) :
    HasGradAt (fun q => f q ^ n)
      ((n : ℝ) * f p ^ (n - 1) * fx) ((n : ℝ) * f p ^ (n - 1) * fy) p := by
  unfold HasGradAt at hf ⊢
  have hd : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * f p ^ (n - 1)) (f p) := by
    simpa using hasDerivAt_pow n (f p)
  have h := hd.comp_hasFDerivAt p hf
  have hlin : ((n : ℝ) * f p ^ (n - 1)) • lin2 fx fy =
      lin2 ((n : ℝ) * f p ^ (n - 1) * fx) ((n : ℝ) * f p ^ (n - 1) * fy) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  rwa [hlin] at h

lemma HasGradAt.exp {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) :
    HasGradAt (fun q => Real.exp (f q)) (Real.exp (f p) * fx) (Real.exp (f p) * fy) p := by
  unfold HasGradAt at hf ⊢
  have h := (Real.hasDerivAt_exp (f p)).comp_hasFDerivAt p hf
  have hlin : Real.exp (f p) • lin2 fx fy = lin2 (Real.exp (f p) * fx) (Real.exp (f p) * fy) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  rwa [hlin] at h

lemma HasGradAt.log {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hfn : f p ≠ 0) :
    HasGradAt (fun q => Real.log (f q)) (fx / f p) (fy / f p) p := by
  unfold HasGradAt at hf ⊢
  have h := (Real.hasDerivAt_log hfn).comp_hasFDerivAt p hf
  have hlin : (f p)⁻¹ • lin2 fx fy = lin2 (fx / f p) (fy / f p) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp [div_eq_mul_inv]; ring
  rwa [hlin] at h

lemma HasGradAt.sqrt {f : ℝ × ℝ → ℝ} {fx fy : ℝ} {p : ℝ × ℝ}
    (hf : HasGradAt f fx fy p) (hfn : f p ≠ 0) :
    HasGradAt (fun q => Real.sqrt (f q))
      (fx / (2 * Real.sqrt (f p))) (fy / (2 * Real.sqrt (f p))) p := by
  unfold HasGradAt at hf ⊢
  have h := (Real.hasDerivAt_sqrt hfn).comp_hasFDerivAt p hf
  have hlin : (1 / (2 * Real.sqrt (f p))) • lin2 fx fy =
      lin2 (fx / (2 * Real.sqrt (f p))) (fy / (2 * Real.sqrt (f p))) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp [div_eq_mul_inv]; ring
  rwa [hlin] at h

/-- Smoothness and gradient of `q ↦ (Complex.log ⟨a q, b q⟩).im` on the slit plane. -/
noncomputable def imClog (a b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (Complex.log ⟨a q, b q⟩).im

lemma contDiffOn_imClog {a b : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a puncturedPlane)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b puncturedPlane)
    (hslit : ∀ p ∈ puncturedPlane, (⟨a p, b p⟩ : ℂ) ∈ Complex.slitPlane) :
    ContDiffOn ℝ (⊤ : ℕ∞) (imClog a b) puncturedPlane := by
  intro p hp
  have hmap : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (⟨a q, b q⟩ : ℂ)) p := by
    have ha' : ContDiffAt ℝ (⊤ : ℕ∞) a p := ha.contDiffAt (isOpen_puncturedPlane.mem_nhds hp)
    have hb' : ContDiffAt ℝ (⊤ : ℕ∞) b p := hb.contDiffAt (isOpen_puncturedPlane.mem_nhds hp)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => (a q : ℂ) + (b q : ℂ) * Complex.I) p :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p ha').add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hb').mul contDiffAt_const)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    apply Complex.ext <;> simp
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) Complex.log ⟨a p, b p⟩ :=
    ((analyticAt_clog (hslit p hp)).restrictScalars (𝕜 := ℝ)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact (Complex.imCLM.contDiff.contDiffAt.comp p (hlog.comp p hmap)).contDiffWithinAt

lemma hasGradAt_imClog {a b : ℝ × ℝ → ℝ} {ax ay bx by_ : ℝ} {p : ℝ × ℝ}
    (ha : HasGradAt a ax ay p) (hb : HasGradAt b bx by_ p)
    (hslit : (⟨a p, b p⟩ : ℂ) ∈ Complex.slitPlane) :
    HasGradAt (imClog a b)
      ((a p * bx - b p * ax) / (a p ^ 2 + b p ^ 2))
      ((a p * by_ - b p * ay) / (a p ^ 2 + b p ^ 2)) p := by
  let z : ℂ := ⟨a p, b p⟩
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hden : a p ^ 2 + b p ^ 2 ≠ 0 := by
    intro h0
    apply hz_ne
    have h1 : a p = 0 := by nlinarith [sq_nonneg (a p), sq_nonneg (b p)]
    have h2 : b p = 0 := by nlinarith [sq_nonneg (a p), sq_nonneg (b p)]
    exact Complex.ext h1 h2
  have hmap : HasFDerivAt (fun q : ℝ × ℝ => (⟨a q, b q⟩ : ℂ))
      (Complex.ofRealCLM.comp (lin2 ax ay) +
        ContinuousLinearMap.smulRight (lin2 bx by_) Complex.I) p := by
    have haC : HasFDerivAt (fun q => (a q : ℂ)) (Complex.ofRealCLM.comp (lin2 ax ay)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p ha
    have hbC : HasFDerivAt (fun q => (b q : ℂ) * Complex.I)
        (ContinuousLinearMap.smulRight (lin2 bx by_) Complex.I) p :=
      (HasFDerivAt.smul_const hb Complex.I).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => (Complex.real_smul (x := b q) (z := Complex.I)).symm)
    exact (haC.add hbC).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      apply Complex.ext <;> simp)
  have hlog : HasFDerivAt Complex.log (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹) z :=
    (Complex.hasDerivAt_log hslit).hasFDerivAt
  have hlogR : HasFDerivAt Complex.log
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ) z :=
    hlog.restrictScalars ℝ
  have hcomp := Complex.imCLM.hasFDerivAt.comp p (hlogR.comp p hmap)
  have hlin :
      Complex.imCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ).comp
        (Complex.ofRealCLM.comp (lin2 ax ay) + ContinuousLinearMap.smulRight (lin2 bx by_) Complex.I)) =
      lin2 ((a p * bx - b p * ax) / (a p ^ 2 + b p ^ 2))
           ((a p * by_ - b p * ay) / (a p ^ 2 + b p ^ 2)) := by
    apply ContinuousLinearMap.ext
    intro ⟨vx, vy⟩
    have hns : Complex.normSq z = a p ^ 2 + b p ^ 2 := by
      simp [z, Complex.normSq_apply, sq]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      Complex.imCLM_apply, Complex.ofRealCLM_apply, lin2_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul, Complex.I_re, Complex.I_im,
      hns, z]
    field_simp [hden]
    ring
  unfold HasGradAt
  rwa [hlin] at hcomp

/-! ## Section 2: General Constant-Matrix Conformal Metrics on $\mathbb{R}^2 \setminus \{0\}$ -/

/-- The Riemannian metric $g(p) = e^{2\phi(p)} (a\,dx^2 + 2b\,dx\,dy + c\,dy^2)$ on
$\mathbb{R}^2 \setminus \{0\}$ for constant $a > 0, ac - b^2 > 0$. -/
noncomputable def conformalMetric (a b c : ℝ) (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ puncturedPlane) : Metric2D where
  E := fun p => Real.exp (2 * φ p) * a
  F := fun p => Real.exp (2 * φ p) * b
  G := fun p => Real.exp (2 * φ p) * c
  smooth_E := ((contDiffOn_const.mul hφ).exp).mul contDiffOn_const
  smooth_F := ((contDiffOn_const.mul hφ).exp).mul contDiffOn_const
  smooth_G := ((contDiffOn_const.mul hφ).exp).mul contDiffOn_const
  pos_E := fun p _ => mul_pos (Real.exp_pos _) ha
  pos_det := fun p _ => by
    have : (Real.exp (2 * φ p) * a) * (Real.exp (2 * φ p) * c) - (Real.exp (2 * φ p) * b) ^ 2 =
        Real.exp (2 * φ p) ^ 2 * (a * c - b ^ 2) := by ring
    rw [this]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) hΔ

lemma conformalMetric_det {a b c : ℝ} {ha : 0 < a} {hΔ : 0 < a * c - b ^ 2}
    {φ : ℝ × ℝ → ℝ} {hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ puncturedPlane} (p : ℝ × ℝ) :
    (conformalMetric a b c ha hΔ φ hφ).det p = Real.exp (2 * φ p) ^ 2 * (a * c - b ^ 2) := by
  simp only [Metric2D.det, conformalMetric]
  ring

lemma christoffel_conformal {a b c : ℝ} {ha : 0 < a} {hΔ : 0 < a * c - b ^ 2}
    {φ : ℝ × ℝ → ℝ} {hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ puncturedPlane}
    {φx φy : ℝ} {p : ℝ × ℝ} (hd : HasGradAt φ φx φy p) :
    let g := conformalMetric a b c ha hΔ φ hφ
    let Δ := a * c - b ^ 2
    let gx := (c * φx - b * φy) / Δ
    let gy := (-b * φx + a * φy) / Δ
    christoffel g 0 0 0 p = 2 * φx - a * gx ∧
    christoffel g 0 0 1 p = φy - b * gx ∧
    christoffel g 0 1 0 p = φy - b * gx ∧
    christoffel g 0 1 1 p = -(c * gx) ∧
    christoffel g 1 0 0 p = -(a * gy) ∧
    christoffel g 1 0 1 p = φx - b * gy ∧
    christoffel g 1 1 0 p = φx - b * gy ∧
    christoffel g 1 1 1 p = 2 * φy - c * gy := by
  intro g Δ gx gy
  have hΔne : Δ ≠ 0 := hΔ.ne'
  have he_ne : Real.exp (2 * φ p) ≠ 0 := (Real.exp_pos _).ne'
  have h2φ := (hd.const_mul 2).exp
  have hE : HasGradAt (fun q => Real.exp (2 * φ q) * a)
      (a * (Real.exp (2 * φ p) * (2 * φx))) (a * (Real.exp (2 * φ p) * (2 * φy))) p :=
    (h2φ.const_mul a).congr_eq (Filter.Eventually.of_forall fun q => mul_comm _ _)
  have hF : HasGradAt (fun q => Real.exp (2 * φ q) * b)
      (b * (Real.exp (2 * φ p) * (2 * φx))) (b * (Real.exp (2 * φ p) * (2 * φy))) p :=
    (h2φ.const_mul b).congr_eq (Filter.Eventually.of_forall fun q => mul_comm _ _)
  have hG : HasGradAt (fun q => Real.exp (2 * φ q) * c)
      (c * (Real.exp (2 * φ p) * (2 * φx))) (c * (Real.exp (2 * φ p) * (2 * φy))) p :=
    (h2φ.const_mul c).congr_eq (Filter.Eventually.of_forall fun q => mul_comm _ _)
  have hEx := hE.partialX
  have hEy := hE.partialY
  have hFx := hF.partialX
  have hFy := hF.partialY
  have hGx := hG.partialX
  have hGy := hG.partialY
  have hc00 : g.comp 0 0 = fun q => Real.exp (2 * φ q) * a := by ext q; rfl
  have hc01 : g.comp 0 1 = fun q => Real.exp (2 * φ q) * b := by ext q; rfl
  have hc10 : g.comp 1 0 = fun q => Real.exp (2 * φ q) * b := by ext q; rfl
  have hc11 : g.comp 1 1 = fun q => Real.exp (2 * φ q) * c := by ext q; rfl
  have hdet : g.det p = Real.exp (2 * φ p) ^ 2 * Δ := conformalMetric_det p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    simp only [christoffel, Fin.sum_univ_two, partialDir, Metric2D.invComp,
      Fin.isValue, ↓reduceIte, one_ne_zero, hdet, hc00, hc01, hc10, hc11]
    simp only [g, conformalMetric, hEx, hEy, hFx, hFy, hGx, hGy]
    dsimp only [gx, gy, Δ] at hΔne ⊢
    have hΔne' : c * a - b ^ 2 ≠ 0 := by convert hΔne using 1; ring
    field_simp [hΔne, hΔne', he_ne]
    ring
  }

lemma geodesicCurvSpeed_conformal {a b c : ℝ} {ha : 0 < a} {hΔ : 0 < a * c - b ^ 2}
    {φ : ℝ × ℝ → ℝ} {hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ puncturedPlane}
    {φx φy : ℝ} {X : ℝ × ℝ → ℝ × ℝ} {Px Py Qx Qy : ℝ} {p : ℝ × ℝ}
    (hdφ : HasGradAt φ φx φy p)
    (hdX1 : HasGradAt (fun q => (X q).1) Px Py p)
    (hdX2 : HasGradAt (fun q => (X q).2) Qx Qy p)
    (hXne : X p ≠ (0, 0)) :
    let g := conformalMetric a b c ha hΔ φ hφ
    let Δ := a * c - b ^ 2
    let P := (X p).1
    let Q := (X p).2
    geodesicCurvSpeed g X p =
      Real.sqrt Δ / (a * P ^ 2 + 2 * b * P * Q + c * Q ^ 2) *
        (P * (P * Qx + Q * Qy) - Q * (P * Px + Q * Py)) +
      ((b * P + c * Q) * φx - (a * P + b * Q) * φy) / Real.sqrt Δ := by
  intro g Δ P Q
  have hΔpos : 0 < Δ := hΔ
  have hΔne : Δ ≠ 0 := hΔpos.ne'
  have hsΔpos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔpos
  have hsΔne : Real.sqrt Δ ≠ 0 := hsΔpos.ne'
  have hsΔ2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔpos.le
  have he_pos : 0 < Real.exp (2 * φ p) := Real.exp_pos _
  have he_ne : Real.exp (2 * φ p) ≠ 0 := he_pos.ne'
  have hquad_pos : 0 < a * P ^ 2 + 2 * b * P * Q + c * Q ^ 2 := by
    have hq : a * (a * P ^ 2 + 2 * b * P * Q + c * Q ^ 2) = (a * P + b * Q) ^ 2 + Δ * Q ^ 2 := by
      dsimp only [Δ]; ring
    by_contra hle
    push Not at hle
    have h0 : (a * P + b * Q) ^ 2 + Δ * Q ^ 2 ≤ 0 := by nlinarith
    have hQ0 : Q = 0 := by
      have : Δ * Q ^ 2 ≤ 0 := by nlinarith [sq_nonneg (a * P + b * Q)]
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg Q])
    have hP0 : P = 0 := by
      have h1 : a * P + b * Q = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a * P + b * Q), sq_nonneg Q])
      rw [hQ0] at h1; nlinarith
    exact hXne (Prod.ext hP0 hQ0)
  have hquad_ne : a * P ^ 2 + 2 * b * P * Q + c * Q ^ 2 ≠ 0 := hquad_pos.ne'
  obtain ⟨h000, h001, _, h011, h100, h101, _, h111⟩ := christoffel_conformal (hφ := hφ) hdφ
  have hdet : g.det p = Real.exp (2 * φ p) ^ 2 * Δ := conformalMetric_det p
  have hsqrt : Real.sqrt (g.det p) = Real.exp (2 * φ p) * Real.sqrt Δ := by
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he_pos.le]
  dsimp only [geodesicCurvSpeed]
  rw [hsqrt, hdX1.partialX, hdX1.partialY, hdX2.partialX, hdX2.partialY,
    h000, h001, h011, h100, h101, h111]
  have hden : g.E p * P ^ 2 + 2 * g.F p * P * Q + g.G p * Q ^ 2 =
      Real.exp (2 * φ p) * (a * P ^ 2 + 2 * b * P * Q + c * Q ^ 2) := by
    simp only [g, conformalMetric]; ring
  rw [hden]
  have hq_pos : 0 < a * (X p).1 ^ 2 + 2 * b * (X p).1 * (X p).2 + c * (X p).2 ^ 2 := hquad_pos
  have hq_ne : a * (X p).1 ^ 2 + 2 * b * (X p).1 * (X p).2 + c * (X p).2 ^ 2 ≠ 0 := hq_pos.ne'
  set Dq : ℝ := a * (X p).1 ^ 2 + 2 * b * (X p).1 * (X p).2 + c * (X p).2 ^ 2 with hDq_def
  set D0 : ℝ := a * c - b ^ 2 with hD0_def
  have hD0_ne : D0 ≠ 0 := hΔ.ne'
  have hsD0_ne : Real.sqrt D0 ≠ 0 := Real.sqrt_pos.mpr hΔ |>.ne'
  have hsD0_2 : Real.sqrt D0 ^ 2 = D0 := Real.sq_sqrt hΔ.le
  change Real.exp (2 * φ p) * Real.sqrt D0 / (Real.exp (2 * φ p) * Dq) * _ =
    Real.sqrt D0 / Dq * _ + _ / Real.sqrt D0
  field_simp [he_ne, hq_ne, hD0_ne, hsD0_ne]
  rw [hsD0_2, hDq_def, hD0_def]
  ring

lemma gaussianCurvature_conformal {a b c : ℝ} {ha : 0 < a} {hΔ : 0 < a * c - b ^ 2}
    {φ φxFn φyFn : ℝ × ℝ → ℝ} {hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ puncturedPlane}
    {φxx φxy φyy : ℝ} {p : ℝ × ℝ} (hp : p ∈ puncturedPlane)
    (hdφ : ∀ q ∈ puncturedPlane, HasGradAt φ (φxFn q) (φyFn q) q)
    (hdφx : HasGradAt φxFn φxx φxy p)
    (hdφy : HasGradAt φyFn φxy φyy p) :
    let g := conformalMetric a b c ha hΔ φ hφ
    let Δ := a * c - b ^ 2
    gaussianCurvature g p = -(Real.exp (-(2 * φ p))) * (c * φxx - 2 * b * φxy + a * φyy) / Δ := by
  intro g Δ
  have hΔne : Δ ≠ 0 := hΔ.ne'
  have he_ne : Real.exp (2 * φ p) ≠ 0 := (Real.exp_pos _).ne'
  have hgx : HasGradAt (fun q => (c * φxFn q - b * φyFn q) / Δ)
      ((c * φxx - b * φxy) / Δ) ((c * φxy - b * φyy) / Δ) p :=
    (((hdφx.const_mul c).sub (hdφy.const_mul b)).const_mul Δ⁻¹).congr_eq
      (Filter.Eventually.of_forall fun q => by ring) |>.congr_val (by ring) (by ring)
  have hgy : HasGradAt (fun q => (-b * φxFn q + a * φyFn q) / Δ)
      ((-b * φxx + a * φxy) / Δ) ((-b * φxy + a * φyy) / Δ) p :=
    (((hdφx.const_mul (-b)).add (hdφy.const_mul a)).const_mul Δ⁻¹).congr_eq
      (Filter.Eventually.of_forall fun q => by ring) |>.congr_val (by ring) (by ring)
  have hU := isOpen_puncturedPlane.mem_nhds hp
  have h011_x : partialX (christoffel g 0 1 1) p = -(c * ((c * φxx - b * φxy) / Δ)) :=
    ((hgx.const_mul c).neg.congr_eq
      (Filter.eventually_of_mem hU fun q hq => (christoffel_conformal (hφ := hφ) (hdφ q hq)).2.2.2.1)).partialX
  have h001_y : partialY (christoffel g 0 0 1) p = φyy - b * ((c * φxy - b * φyy) / Δ) :=
    ((hdφy.sub (hgx.const_mul b)).congr_eq
      (Filter.eventually_of_mem hU fun q hq => (christoffel_conformal (hφ := hφ) (hdφ q hq)).2.1)).partialY
  have h111_x : partialX (christoffel g 1 1 1) p = 2 * φxy - c * ((-b * φxx + a * φxy) / Δ) :=
    (((hdφy.const_mul 2).sub (hgy.const_mul c)).congr_eq
      (Filter.eventually_of_mem hU fun q hq =>
        (christoffel_conformal (hφ := hφ) (hdφ q hq)).2.2.2.2.2.2.2)).partialX
  have h101_y : partialY (christoffel g 1 0 1) p = φxy - b * ((-b * φxy + a * φyy) / Δ) :=
    ((hdφx.sub (hgy.const_mul b)).congr_eq
      (Filter.eventually_of_mem hU fun q hq =>
        (christoffel_conformal (hφ := hφ) (hdφ q hq)).2.2.2.2.2.1)).partialY
  obtain ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩ := christoffel_conformal (hφ := hφ) (hdφ p hp)
  have hdet : g.det p = Real.exp (2 * φ p) ^ 2 * Δ := conformalMetric_det p
  simp only [gaussianCurvature, riemann, Fin.sum_univ_two, partialDir, Fin.isValue,
    ↓reduceIte, one_ne_zero]
  rw [hdet, h011_x, h001_y, h111_x, h101_y, h000, h001, h010, h011, h100, h101, h110, h111]
  simp only [g, conformalMetric, Real.exp_neg]
  field_simp [hΔne, he_ne]
  dsimp only [Δ]
  ring

/-! ## Section 3: Question 3 — The Degree-5 Non-Geodesible System Is WG -/

private lemma question3_isWG : IsWG nonGeodesibleDeg5 := by
  let φ : ℝ × ℝ → ℝ := fun p => -(1 / 2 : ℝ) * Real.log (p.1 ^ 2 + p.2 ^ 2)
  have hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ puncturedPlane := by
    have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) puncturedPlane :=
      (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
    exact contDiffOn_const.mul (hr2.log (fun p hp => (sq_add_sq_pos hp).ne'))
  let g := conformalMetric 1 0 1 (by norm_num) (by norm_num) φ hφ_smooth
  let A : ℝ × ℝ → ℝ := fun p => (1 - (p.1 ^ 2 + p.2 ^ 2)) * ((p.1 ^ 2 + p.2 ^ 2) - 3)
  let B : ℝ × ℝ → ℝ := fun p => 2 - (p.1 ^ 2 + p.2 ^ 2)
  have hA_sm : ContDiffOn ℝ (⊤ : ℕ∞) A puncturedPlane := by
    have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) puncturedPlane :=
      (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
    exact (contDiffOn_const.sub hr2).mul (hr2.sub contDiffOn_const)
  have hB_sm : ContDiffOn ℝ (⊤ : ℕ∞) B puncturedPlane := by
    have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) puncturedPlane :=
      (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
    exact contDiffOn_const.sub hr2
  have hslit : ∀ p ∈ puncturedPlane, (⟨A p, B p⟩ : ℂ) ∈ Complex.slitPlane := by
    intro p _
    rw [Complex.mem_slitPlane_iff]
    by_cases hB0 : B p = 0
    · left; dsimp only [A, B] at hB0 ⊢; nlinarith
    · right; exact hB0
  refine ⟨g, imClog A B, contDiffOn_imClog hA_sm hB_sm hslit, fun p hp => ?_⟩
  have hr2_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := sq_add_sq_pos hp
  have hr2_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := hr2_pos.ne'
  have hAB_pos : 0 < A p ^ 2 + B p ^ 2 := by
    have hne := Complex.slitPlane_ne_zero (hslit p hp)
    by_contra hle
    push Not at hle
    exact hne (Complex.ext (by nlinarith [sq_nonneg (A p), sq_nonneg (B p)])
      (by nlinarith [sq_nonneg (A p), sq_nonneg (B p)]))
  have hAB_ne : A p ^ 2 + B p ^ 2 ≠ 0 := hAB_pos.ne'
  have hYne : nonGeodesibleDeg5 p ≠ (0, 0) := by
    intro h0
    have h1 : (nonGeodesibleDeg5 p).1 = 0 := congrArg Prod.fst h0
    have h2 : (nonGeodesibleDeg5 p).2 = 0 := congrArg Prod.snd h0
    have hsq : (nonGeodesibleDeg5 p).1 ^ 2 + (nonGeodesibleDeg5 p).2 ^ 2 =
        (p.1 ^ 2 + p.2 ^ 2) * (A p ^ 2 + B p ^ 2) := by
      dsimp only [nonGeodesibleDeg5, A, B]; ring
    rw [h1, h2] at hsq
    nlinarith [mul_pos hr2_pos hAB_pos]
  have hdr2 : HasGradAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (2 * p.1) (2 * p.2) p :=
    (((hasGradAt_fst p).pow 2).add ((hasGradAt_snd p).pow 2)).congr_val (by ring) (by ring)
  have hdφ : HasGradAt φ (-(p.1 / (p.1 ^ 2 + p.2 ^ 2))) (-(p.2 / (p.1 ^ 2 + p.2 ^ 2))) p :=
    ((hdr2.log hr2_ne).const_mul (-(1 / 2 : ℝ))).congr_val (by ring) (by ring)
  have hdA : HasGradAt A
      ((4 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.1))
      ((4 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.2)) p :=
    (((hasGradAt_const 1 p).sub hdr2).mul (hdr2.sub (hasGradAt_const 3 p))).congr_val
      (by ring) (by ring)
  have hdB : HasGradAt B (-(2 * p.1)) (-(2 * p.2)) p :=
    ((hasGradAt_const 2 p).sub hdr2).congr_val (by ring) (by ring)
  have hdu := hasGradAt_imClog hdA hdB (hslit p hp)
  have hdY1 : HasGradAt (fun q => (nonGeodesibleDeg5 q).1)
      (A p + p.1 * ((4 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.1)) - p.2 * (-(2 * p.1)))
      (p.1 * ((4 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.2)) - B p - p.2 * (-(2 * p.2))) p :=
    (((hasGradAt_fst p).mul hdA).sub ((hasGradAt_snd p).mul hdB)).congr_eq
      (Filter.Eventually.of_forall fun q => by dsimp only [nonGeodesibleDeg5, A, B]; ring)
      |>.congr_val (by ring) (by ring)
  have hdY2 : HasGradAt (fun q => (nonGeodesibleDeg5 q).2)
      (p.2 * ((4 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.1)) + B p + p.1 * (-(2 * p.1)))
      (A p + p.2 * ((4 - 2 * (p.1 ^ 2 + p.2 ^ 2)) * (2 * p.2)) + p.1 * (-(2 * p.2))) p :=
    (((hasGradAt_snd p).mul hdA).add ((hasGradAt_fst p).mul hdB)).congr_eq
      (Filter.Eventually.of_forall fun q => by dsimp only [nonGeodesibleDeg5, A, B]; ring)
      |>.congr_val (by ring) (by ring)
  have hkg := geodesicCurvSpeed_conformal (a := 1) (b := 0) (c := 1) (ha := by norm_num)
    (hΔ := by norm_num) (hφ := hφ_smooth) hdφ hdY1 hdY2 hYne
  rw [hkg]
  dsimp only [vecDeriv]
  rw [hdu.partialX, hdu.partialY]
  have hsqrt1 : Real.sqrt ((1 : ℝ) * 1 - 0 ^ 2) = 1 := by norm_num
  rw [hsqrt1]
  have hden_eq : 1 * (nonGeodesibleDeg5 p).1 ^ 2 +
      2 * 0 * (nonGeodesibleDeg5 p).1 * (nonGeodesibleDeg5 p).2 +
      1 * (nonGeodesibleDeg5 p).2 ^ 2 = (p.1 ^ 2 + p.2 ^ 2) * (A p ^ 2 + B p ^ 2) := by
    dsimp only [nonGeodesibleDeg5, A, B]; ring
  rw [hden_eq]
  have hprod_ne : (p.1 ^ 2 + p.2 ^ 2) * (A p ^ 2 + B p ^ 2) ≠ 0 := mul_ne_zero hr2_ne hAB_ne
  have hY1 : (nonGeodesibleDeg5 p).1 = p.1 * A p - p.2 * B p := by
    dsimp only [nonGeodesibleDeg5, A, B]; ring
  have hY2 : (nonGeodesibleDeg5 p).2 = p.2 * A p + p.1 * B p := by
    dsimp only [nonGeodesibleDeg5, A, B]; ring
  rw [hY1, hY2]
  field_simp [hprod_ne, hr2_ne, hAB_ne]
  ring

/-! ## Section 4: Questions 1 & 2 — Van der Pol with Both Negative and Positive Curvature -/

/-- Affine coordinates $T(x, y) = (x + \frac{1}{2}y,\; \frac{\sqrt{3}}{2}y)$ making
$X^2 + Y^2 = x^2 + x y + y^2$. -/
noncomputable def Tmap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (1 / 2 : ℝ) * p.2, (Real.sqrt 3 / 2) * p.2)

lemma Tmap_r2 (p : ℝ × ℝ) : (Tmap p).1 ^ 2 + (Tmap p).2 ^ 2 = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  dsimp only [Tmap]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

lemma Tmap_r2_pos {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) : 0 < (Tmap p).1 ^ 2 + (Tmap p).2 ^ 2 := by
  rw [Tmap_r2]
  have h0 := sq_add_sq_pos hp
  nlinarith [sq_nonneg (p.1 + p.2)]

lemma Tmap_mem_punctured {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) : Tmap p ∈ puncturedPlane := by
  intro h0
  have hpos := Tmap_r2_pos hp
  rw [h0] at hpos
  norm_num at hpos

lemma HasGradAt.comp_Tmap {F : ℝ × ℝ → ℝ} {FX FY : ℝ} {p : ℝ × ℝ}
    (hF : HasGradAt F FX FY (Tmap p)) :
    HasGradAt (fun w => F (Tmap w)) FX ((1 / 2 : ℝ) * FX + (Real.sqrt 3 / 2) * FY) p := by
  have h1 : HasGradAt (fun w : ℝ × ℝ => w.1 + (1 / 2 : ℝ) * w.2) 1 (1 / 2) p :=
    ((hasGradAt_fst p).add ((hasGradAt_snd p).const_mul (1 / 2))).congr_val (by ring) (by ring)
  have h2 : HasGradAt (fun w : ℝ × ℝ => (Real.sqrt 3 / 2) * w.2) 0 (Real.sqrt 3 / 2) p :=
    ((hasGradAt_snd p).const_mul (Real.sqrt 3 / 2)).congr_val (by ring) (by ring)
  have hT : HasFDerivAt Tmap ((lin2 1 (1 / 2)).prod (lin2 0 (Real.sqrt 3 / 2))) p := h1.prodMk h2
  have hcomp := HasFDerivAt.comp p hF hT
  have hlin : (lin2 FX FY).comp ((lin2 1 (1 / 2)).prod (lin2 0 (Real.sqrt 3 / 2))) =
      lin2 FX ((1 / 2 : ℝ) * FX + (Real.sqrt 3 / 2) * FY) := by
    apply ContinuousLinearMap.ext; intro ⟨x, y⟩; simp; ring
  unfold HasGradAt
  rwa [hlin] at hcomp

/-- Fourth root $s(X, Y) = (X^2 + Y^2)^{1/4}$ so $s^4 = X^2 + Y^2$. -/
noncomputable def radS (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))

lemma radS_pos {q : ℝ × ℝ} (hq : q ∈ puncturedPlane) : 0 < radS q :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sq_add_sq_pos hq))

lemma radS_pow4 {q : ℝ × ℝ} (hq : q ∈ puncturedPlane) : radS q ^ 4 = q.1 ^ 2 + q.2 ^ 2 := by
  have hnn : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := (sq_add_sq_pos hq).le
  have h1 : radS q ^ 2 = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  calc radS q ^ 4 = (radS q ^ 2) ^ 2 := by ring
    _ = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2 := by rw [h1]
    _ = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hnn

lemma contDiffOn_radS : ContDiffOn ℝ (⊤ : ℕ∞) radS puncturedPlane := by
  have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) puncturedPlane :=
    (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) puncturedPlane :=
    hr2.sqrt (fun q hq => (sq_add_sq_pos hq).ne')
  exact hr.sqrt (fun q hq => (Real.sqrt_pos.mpr (sq_add_sq_pos hq)).ne')

lemma hasGradAt_radS {q : ℝ × ℝ} (hq : q ∈ puncturedPlane) :
    HasGradAt radS
      (q.1 * radS q / (2 * (q.1 ^ 2 + q.2 ^ 2)))
      (q.2 * radS q / (2 * (q.1 ^ 2 + q.2 ^ 2))) q := by
  have hr2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := sq_add_sq_pos hq
  have hr_pos : 0 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_pos.mpr hr2_pos
  have hs_pos : 0 < radS q := radS_pos hq
  have hs4 : radS q ^ 4 = q.1 ^ 2 + q.2 ^ 2 := radS_pow4 hq
  have hs2 : radS q ^ 2 = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hdr2 : HasGradAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) (2 * q.1) (2 * q.2) q :=
    (((hasGradAt_fst q).pow 2).add ((hasGradAt_snd q).pow 2)).congr_val (by ring) (by ring)
  have hds := (hdr2.sqrt hr2_pos.ne').sqrt hr_pos.ne'
  refine hds.congr_val ?_ ?_ <;> {
    have hrad : Real.sqrt (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) = radS q := rfl
    rw [hrad, ← hs2]
    field_simp [hr2_pos.ne', hs_pos.ne']
    rw [hs4]
  }

lemma hasGradAt_div_r2_0_radS {N : ℝ × ℝ → ℝ} {Nx Ny : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ puncturedPlane) (hdN : HasGradAt N Nx Ny q) :
    HasGradAt (fun w => N w / radS w)
      ((Nx * (q.1 ^ 2 + q.2 ^ 2) - (1 / 2 : ℝ) * q.1 * N q) / ((q.1 ^ 2 + q.2 ^ 2) * radS q))
      ((Ny * (q.1 ^ 2 + q.2 ^ 2) - (1 / 2 : ℝ) * q.2 * N q) / ((q.1 ^ 2 + q.2 ^ 2) * radS q)) q := by
  have hr2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := sq_add_sq_pos hq
  have hs_pos : 0 < radS q := radS_pos hq
  refine (hdN.div (hasGradAt_radS hq) hs_pos.ne').congr_val ?_ ?_ <;>
    { field_simp [hr2_pos.ne', hs_pos.ne']; try ring }

lemma hasGradAt_div_r2_1_radS {N : ℝ × ℝ → ℝ} {Nx Ny : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ puncturedPlane) (hdN : HasGradAt N Nx Ny q) :
    HasGradAt (fun w => N w / ((w.1 ^ 2 + w.2 ^ 2) * radS w))
      ((Nx * (q.1 ^ 2 + q.2 ^ 2) - (5 / 2 : ℝ) * q.1 * N q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 2 * radS q))
      ((Ny * (q.1 ^ 2 + q.2 ^ 2) - (5 / 2 : ℝ) * q.2 * N q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 2 * radS q)) q := by
  have hr2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := sq_add_sq_pos hq
  have hs_pos : 0 < radS q := radS_pos hq
  have hdr2 : HasGradAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) (2 * q.1) (2 * q.2) q :=
    (((hasGradAt_fst q).pow 2).add ((hasGradAt_snd q).pow 2)).congr_val (by ring) (by ring)
  have hden := hdr2.mul (hasGradAt_radS hq)
  refine (hdN.div hden (mul_ne_zero hr2_pos.ne' hs_pos.ne')).congr_val ?_ ?_ <;>
    { field_simp [hr2_pos.ne', hs_pos.ne']; ring }

lemma hasGradAt_div_r2_2_radS {N : ℝ × ℝ → ℝ} {Nx Ny : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ puncturedPlane) (hdN : HasGradAt N Nx Ny q) :
    HasGradAt (fun w => N w / ((w.1 ^ 2 + w.2 ^ 2) ^ 2 * radS w))
      ((Nx * (q.1 ^ 2 + q.2 ^ 2) - (9 / 2 : ℝ) * q.1 * N q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 3 * radS q))
      ((Ny * (q.1 ^ 2 + q.2 ^ 2) - (9 / 2 : ℝ) * q.2 * N q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 3 * radS q)) q := by
  have hr2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := sq_add_sq_pos hq
  have hs_pos : 0 < radS q := radS_pos hq
  have hdr2 : HasGradAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) (2 * q.1) (2 * q.2) q :=
    (((hasGradAt_fst q).pow 2).add ((hasGradAt_snd q).pow 2)).congr_val (by ring) (by ring)
  have hden := (hdr2.pow 2).mul (hasGradAt_radS hq)
  refine (hdN.div hden (mul_ne_zero (pow_ne_zero 2 hr2_pos.ne') hs_pos.ne')).congr_val ?_ ?_ <;>
    { field_simp [hr2_pos.ne', hs_pos.ne']; ring }

/-- Degree-4 homogeneous polynomial `Q4(X, Y)` for the explicit Poisson potential `φ_tilde`. -/
noncomputable def Q4 (q : ℝ × ℝ) : ℝ :=
  (10 / 21 : ℝ) * q.1 ^ 4 + (62 * Real.sqrt 3 / 231) * q.1 ^ 3 * q.2 +
    (2 / 3 : ℝ) * q.1 ^ 2 * q.2 ^ 2 + (298 * Real.sqrt 3 / 693) * q.1 * q.2 ^ 3 +
    (4 / 21 : ℝ) * q.2 ^ 4

noncomputable def Q4X (q : ℝ × ℝ) : ℝ :=
  (40 / 21 : ℝ) * q.1 ^ 3 + (62 * Real.sqrt 3 / 77) * q.1 ^ 2 * q.2 +
    (4 / 3 : ℝ) * q.1 * q.2 ^ 2 + (298 * Real.sqrt 3 / 693) * q.2 ^ 3

noncomputable def Q4Y (q : ℝ × ℝ) : ℝ :=
  (62 * Real.sqrt 3 / 231) * q.1 ^ 3 + (4 / 3 : ℝ) * q.1 ^ 2 * q.2 +
    (298 * Real.sqrt 3 / 231) * q.1 * q.2 ^ 2 + (16 / 21 : ℝ) * q.2 ^ 3

noncomputable def Q4XX (q : ℝ × ℝ) : ℝ :=
  (40 / 7 : ℝ) * q.1 ^ 2 + (124 * Real.sqrt 3 / 77) * q.1 * q.2 + (4 / 3 : ℝ) * q.2 ^ 2

noncomputable def Q4XY (q : ℝ × ℝ) : ℝ :=
  (62 * Real.sqrt 3 / 77) * q.1 ^ 2 + (8 / 3 : ℝ) * q.1 * q.2 + (298 * Real.sqrt 3 / 231) * q.2 ^ 2

noncomputable def Q4YY (q : ℝ × ℝ) : ℝ :=
  (4 / 3 : ℝ) * q.1 ^ 2 + (596 * Real.sqrt 3 / 231) * q.1 * q.2 + (16 / 7 : ℝ) * q.2 ^ 2

/-- Degree-4 homogeneous polynomial `U4(X, Y)` for the explicit conjugate function `u_tilde`. -/
noncomputable def U4 (q : ℝ × ℝ) : ℝ :=
  (-(124 * Real.sqrt 3 / 693)) * q.1 ^ 4 + (-(2 / 7 : ℝ)) * q.1 ^ 3 * q.2 +
    (34 * Real.sqrt 3 / 99) * q.1 ^ 2 * q.2 ^ 2 + (-(2 / 7 : ℝ)) * q.1 * q.2 ^ 3 +
    (250 * Real.sqrt 3 / 693) * q.2 ^ 4

noncomputable def U4X (q : ℝ × ℝ) : ℝ :=
  (-(496 * Real.sqrt 3 / 693)) * q.1 ^ 3 + (-(6 / 7 : ℝ)) * q.1 ^ 2 * q.2 +
    (68 * Real.sqrt 3 / 99) * q.1 * q.2 ^ 2 + (-(2 / 7 : ℝ)) * q.2 ^ 3

noncomputable def U4Y (q : ℝ × ℝ) : ℝ :=
  (-(2 / 7 : ℝ)) * q.1 ^ 3 + (68 * Real.sqrt 3 / 99) * q.1 ^ 2 * q.2 +
    (-(6 / 7 : ℝ)) * q.1 * q.2 ^ 2 + (1000 * Real.sqrt 3 / 693) * q.2 ^ 3

lemma hasGradAt_poly4 (c4 c3 c2 c1 c0 : ℝ) (q : ℝ × ℝ) :
    HasGradAt
      (fun w : ℝ × ℝ => c4 * w.1 ^ 4 + c3 * w.1 ^ 3 * w.2 + c2 * w.1 ^ 2 * w.2 ^ 2 +
        c1 * w.1 * w.2 ^ 3 + c0 * w.2 ^ 4)
      (4 * c4 * q.1 ^ 3 + 3 * c3 * q.1 ^ 2 * q.2 + 2 * c2 * q.1 * q.2 ^ 2 + c1 * q.2 ^ 3)
      (c3 * q.1 ^ 3 + 2 * c2 * q.1 ^ 2 * q.2 + 3 * c1 * q.1 * q.2 ^ 2 + 4 * c0 * q.2 ^ 3) q := by
  have hx := hasGradAt_fst q
  have hy := hasGradAt_snd q
  have h := (((((hx.pow 4).const_mul c4).add (((hx.pow 3).const_mul c3).mul hy)).add
    (((hx.pow 2).const_mul c2).mul (hy.pow 2))).add
    ((hx.const_mul c1).mul (hy.pow 3))).add ((hy.pow 4).const_mul c0)
  exact h.congr_val (by ring) (by ring)

lemma hasGradAt_poly3 (d3 d2 d1 d0 : ℝ) (q : ℝ × ℝ) :
    HasGradAt
      (fun w : ℝ × ℝ => d3 * w.1 ^ 3 + d2 * w.1 ^ 2 * w.2 + d1 * w.1 * w.2 ^ 2 + d0 * w.2 ^ 3)
      (3 * d3 * q.1 ^ 2 + 2 * d2 * q.1 * q.2 + d1 * q.2 ^ 2)
      (d2 * q.1 ^ 2 + 2 * d1 * q.1 * q.2 + 3 * d0 * q.2 ^ 2) q := by
  have hx := hasGradAt_fst q
  have hy := hasGradAt_snd q
  have h := ((((hx.pow 3).const_mul d3).add (((hx.pow 2).const_mul d2).mul hy)).add
    ((hx.const_mul d1).mul (hy.pow 2))).add ((hy.pow 3).const_mul d0)
  exact h.congr_val (by ring) (by ring)

lemma hasGradAt_Q4 (q : ℝ × ℝ) : HasGradAt Q4 (Q4X q) (Q4Y q) q :=
  (hasGradAt_poly4 (10 / 21) (62 * Real.sqrt 3 / 231) (2 / 3) (298 * Real.sqrt 3 / 693) (4 / 21) q).congr_val
    (by dsimp only [Q4X]; ring) (by dsimp only [Q4Y]; ring)

lemma hasGradAt_Q4X (q : ℝ × ℝ) : HasGradAt Q4X (Q4XX q) (Q4XY q) q :=
  (hasGradAt_poly3 (40 / 21) (62 * Real.sqrt 3 / 77) (4 / 3) (298 * Real.sqrt 3 / 693) q).congr_val
    (by dsimp only [Q4XX]; ring) (by dsimp only [Q4XY]; ring)

lemma hasGradAt_Q4Y (q : ℝ × ℝ) : HasGradAt Q4Y (Q4XY q) (Q4YY q) q :=
  (hasGradAt_poly3 (62 * Real.sqrt 3 / 231) (4 / 3) (298 * Real.sqrt 3 / 231) (16 / 21) q).congr_val
    (by dsimp only [Q4XY]; ring) (by dsimp only [Q4YY]; ring)

lemma hasGradAt_U4 (q : ℝ × ℝ) : HasGradAt U4 (U4X q) (U4Y q) q :=
  (hasGradAt_poly4 (-(124 * Real.sqrt 3 / 693)) (-(2 / 7)) (34 * Real.sqrt 3 / 99)
    (-(2 / 7)) (250 * Real.sqrt 3 / 693) q).congr_val
    (by dsimp only [U4X]; ring) (by dsimp only [U4Y]; ring)

/-- The explicit Poisson potential `φ_tilde(X, Y) = R^(-1/2) + R^(-5/2) Q4(X, Y)`. -/
noncomputable def phiTilde (q : ℝ × ℝ) : ℝ :=
  1 / radS q + Q4 q / ((q.1 ^ 2 + q.2 ^ 2) * radS q)

noncomputable def N1 (q : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * q.1 * (q.1 ^ 2 + q.2 ^ 2) + Q4X q * (q.1 ^ 2 + q.2 ^ 2) - (5 / 2 : ℝ) * q.1 * Q4 q

noncomputable def N2 (q : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * q.2 * (q.1 ^ 2 + q.2 ^ 2) + Q4Y q * (q.1 ^ 2 + q.2 ^ 2) - (5 / 2 : ℝ) * q.2 * Q4 q

noncomputable def phiTildeX (q : ℝ × ℝ) : ℝ := N1 q / ((q.1 ^ 2 + q.2 ^ 2) ^ 2 * radS q)
noncomputable def phiTildeY (q : ℝ × ℝ) : ℝ := N2 q / ((q.1 ^ 2 + q.2 ^ 2) ^ 2 * radS q)

/-- The explicit conjugate function `u_tilde(X, Y) = -√3 R^(-1/2) + R^(-5/2) U4(X, Y)`. -/
noncomputable def uTilde (q : ℝ × ℝ) : ℝ :=
  -(Real.sqrt 3) / radS q + U4 q / ((q.1 ^ 2 + q.2 ^ 2) * radS q)

/-- Pushed-forward Van der Pol vector field `V_tilde(X, Y) = T_* V(T^{-1}(X, Y))`. -/
noncomputable def Vt1 (q : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * q.1 + (Real.sqrt 3 / 2) * q.2 - (q.1 - q.2 / Real.sqrt 3) ^ 3

noncomputable def Vt2 (q : ℝ × ℝ) : ℝ :=
  -(Real.sqrt 3 / 2) * q.1 + (1 / 2 : ℝ) * q.2

lemma contDiffOn_phiTilde : ContDiffOn ℝ (⊤ : ℕ∞) phiTilde puncturedPlane := by
  have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) puncturedPlane :=
    (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
  have hQ4 : ContDiffOn ℝ (⊤ : ℕ∞) Q4 puncturedPlane := by unfold Q4; fun_prop
  exact (contDiffOn_const.div contDiffOn_radS (fun q hq => (radS_pos hq).ne')).add
    (hQ4.div (hr2.mul contDiffOn_radS) (fun q hq => mul_ne_zero (sq_add_sq_pos hq).ne' (radS_pos hq).ne'))

lemma contDiffOn_uTilde : ContDiffOn ℝ (⊤ : ℕ∞) uTilde puncturedPlane := by
  have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) puncturedPlane :=
    (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
  have hU4 : ContDiffOn ℝ (⊤ : ℕ∞) U4 puncturedPlane := by unfold U4; fun_prop
  exact (contDiffOn_const.div contDiffOn_radS (fun q hq => (radS_pos hq).ne')).add
    (hU4.div (hr2.mul contDiffOn_radS) (fun q hq => mul_ne_zero (sq_add_sq_pos hq).ne' (radS_pos hq).ne'))

lemma hasGradAt_phiTilde {q : ℝ × ℝ} (hq : q ∈ puncturedPlane) :
    HasGradAt phiTilde (phiTildeX q) (phiTildeY q) q := by
  have h1 := hasGradAt_div_r2_0_radS hq (hasGradAt_const 1 q)
  have h2 := hasGradAt_div_r2_1_radS hq (hasGradAt_Q4 q)
  have hr2_ne : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := (sq_add_sq_pos hq).ne'
  have hs_ne : radS q ≠ 0 := (radS_pos hq).ne'
  refine (h1.add h2).congr_val ?_ ?_ <;> {
    dsimp only [phiTildeX, phiTildeY, N1, N2]
    field_simp [hr2_ne, hs_ne]
    ring
  }

lemma hasGradAt_uTilde {q : ℝ × ℝ} (hq : q ∈ puncturedPlane) :
    HasGradAt uTilde
      (-(phiTildeY q + Vt2 q / ((q.1 ^ 2 + q.2 ^ 2) * radS q)))
      (phiTildeX q + Vt1 q / ((q.1 ^ 2 + q.2 ^ 2) * radS q)) q := by
  have h1 := hasGradAt_div_r2_0_radS hq (hasGradAt_const (-(Real.sqrt 3)) q)
  have h2 := hasGradAt_div_r2_1_radS hq (hasGradAt_U4 q)
  have hr2_ne : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := (sq_add_sq_pos hq).ne'
  have hs_ne : radS q ≠ 0 := (radS_pos hq).ne'
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [h3]; norm_num
  refine (h1.add h2).congr_val ?_ ?_
  · dsimp only [phiTildeY, N2, Vt2, Q4, Q4Y, U4, U4X]
    field_simp [hr2_ne, hs_ne, hs3_ne]
    ring_nf
  · dsimp only [phiTildeX, N1, Vt1, Q4, Q4X, U4, U4Y]
    field_simp [hr2_ne, hs_ne, hs3_ne]
    ring_nf
    simp only [h3, h3_3, h3_4]
    ring

/-- Second partial derivatives of `phiTilde` and strict positivity of `Δ_{X,Y} phiTilde`. -/
lemma phiTilde_hessian_and_laplacian {q : ℝ × ℝ} (hq : q ∈ puncturedPlane) :
    ∃ pXX pXY pYY : ℝ,
      HasGradAt phiTildeX pXX pXY q ∧
      HasGradAt phiTildeY pXY pYY q ∧
      0 < pXX + pYY := by
  have hr2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := sq_add_sq_pos hq
  have hs_pos : 0 < radS q := radS_pos hq
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdr2 : HasGradAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) (2 * q.1) (2 * q.2) q :=
    (((hasGradAt_fst q).pow 2).add ((hasGradAt_snd q).pow 2)).congr_val (by ring) (by ring)
  have hdN1 : HasGradAt N1
      (-(1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2 + 2 * q.1 ^ 2) + Q4XX q * (q.1 ^ 2 + q.2 ^ 2) -
        (1 / 2 : ℝ) * q.1 * Q4X q - (5 / 2 : ℝ) * Q4 q)
      (-(q.1 * q.2) + Q4XY q * (q.1 ^ 2 + q.2 ^ 2) + 2 * q.2 * Q4X q -
        (5 / 2 : ℝ) * q.1 * Q4Y q) q :=
    ((((((hasGradAt_fst q).const_mul (-(1 / 2 : ℝ))).mul hdr2).add ((hasGradAt_Q4X q).mul hdr2)).sub
      (((hasGradAt_fst q).const_mul (5 / 2 : ℝ)).mul (hasGradAt_Q4 q))).congr_eq
      (Filter.Eventually.of_forall fun w => by dsimp only [N1])).congr_val (by ring) (by ring)
  have hdN2 : HasGradAt N2
      (-(q.1 * q.2) + Q4XY q * (q.1 ^ 2 + q.2 ^ 2) + 2 * q.1 * Q4Y q -
        (5 / 2 : ℝ) * q.2 * Q4X q)
      (-(1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2 + 2 * q.2 ^ 2) + Q4YY q * (q.1 ^ 2 + q.2 ^ 2) -
        (1 / 2 : ℝ) * q.2 * Q4Y q - (5 / 2 : ℝ) * Q4 q) q :=
    ((((((hasGradAt_snd q).const_mul (-(1 / 2 : ℝ))).mul hdr2).add ((hasGradAt_Q4Y q).mul hdr2)).sub
      (((hasGradAt_snd q).const_mul (5 / 2 : ℝ)).mul (hasGradAt_Q4 q))).congr_eq
      (Filter.Eventually.of_forall fun w => by dsimp only [N2])).congr_val (by ring) (by ring)
  have hdpX := hasGradAt_div_r2_2_radS hq hdN1
  have hdpY := hasGradAt_div_r2_2_radS hq hdN2
  have hmix :
      ((-(q.1 * q.2) + Q4XY q * (q.1 ^ 2 + q.2 ^ 2) + 2 * q.2 * Q4X q - (5 / 2 : ℝ) * q.1 * Q4Y q) *
        (q.1 ^ 2 + q.2 ^ 2) - (9 / 2 : ℝ) * q.2 * N1 q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 3 * radS q) =
      ((-(q.1 * q.2) + Q4XY q * (q.1 ^ 2 + q.2 ^ 2) + 2 * q.1 * Q4Y q - (5 / 2 : ℝ) * q.2 * Q4X q) *
        (q.1 ^ 2 + q.2 ^ 2) - (9 / 2 : ℝ) * q.1 * N2 q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 3 * radS q) := by
    dsimp only [N1, N2]
    field_simp [hr2_pos.ne', hs_pos.ne']
    ring
  rw [← hmix] at hdpY
  refine ⟨_, _, _, hdpX, hdpY, ?_⟩
  let x : ℝ := q.1 - q.2 / Real.sqrt 3
  let y : ℝ := 2 * q.2 / Real.sqrt 3
  have hlap_eq :
      ((-(1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2 + 2 * q.1 ^ 2) + Q4XX q * (q.1 ^ 2 + q.2 ^ 2) -
          (1 / 2 : ℝ) * q.1 * Q4X q - (5 / 2 : ℝ) * Q4 q) * (q.1 ^ 2 + q.2 ^ 2) -
          (9 / 2 : ℝ) * q.1 * N1 q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 3 * radS q) +
      ((-(1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2 + 2 * q.2 ^ 2) + Q4YY q * (q.1 ^ 2 + q.2 ^ 2) -
          (1 / 2 : ℝ) * q.2 * Q4Y q - (5 / 2 : ℝ) * Q4 q) * (q.1 ^ 2 + q.2 ^ 2) -
          (9 / 2 : ℝ) * q.2 * N2 q) / ((q.1 ^ 2 + q.2 ^ 2) ^ 3 * radS q) =
      ((1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) +
        x ^ 2 * ((1 / 2 : ℝ) * (x + (7 / 4 : ℝ) * y) ^ 2 + (47 / 32 : ℝ) * y ^ 2)) /
        ((q.1 ^ 2 + q.2 ^ 2) ^ 2 * radS q) := by
    dsimp only [N1, N2, Q4, Q4X, Q4Y, Q4XX, Q4YY, x, y]
    have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [h3]
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [h3]; norm_num
    have h3_5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 5 = Real.sqrt 3 ^ 4 * Real.sqrt 3 := by ring
        _ = 9 * Real.sqrt 3 := by rw [h3_4]
    field_simp [hr2_pos.ne', hs_pos.ne', hs3_pos.ne']
    ring_nf
    simp only [h3, h3_3, h3_4, h3_5]
    ring
  rw [hlap_eq]
  apply div_pos _ (mul_pos (sq_pos_of_pos hr2_pos) hs_pos)
  have hW4_nn : 0 ≤ x ^ 2 * ((1 / 2 : ℝ) * (x + (7 / 4 : ℝ) * y) ^ 2 + (47 / 32 : ℝ) * y ^ 2) :=
    mul_nonneg (sq_nonneg x) (by positivity)
  linarith

/-- Unified construction of the Van der Pol metric `g σ` and smooth function `u σ`:
`σ = 1` gives `K < 0`, `σ = -1` gives `K > 0`. -/
private lemma vanDerPol_family (σ : ℝ) :
    ∃ g : Metric2D,
      IsWGWithMetric vanDerPol g ∧
      (∀ p ∈ puncturedPlane, (0 < σ → gaussianCurvature g p < 0) ∧
        (σ < 0 → 0 < gaussianCurvature g p)) := by
  have hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) Tmap puncturedPlane := by unfold Tmap; fun_prop
  have hT_maps : MapsTo Tmap puncturedPlane puncturedPlane := fun p hp => Tmap_mem_punctured hp
  let φ0 : ℝ × ℝ → ℝ := fun q => -(1 / 2 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2)
  let ψ : ℝ × ℝ → ℝ := fun q => φ0 q + σ * phiTilde q
  let φ : ℝ × ℝ → ℝ := fun p => ψ (Tmap p)
  have hφ0_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ0 puncturedPlane := by
    have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) puncturedPlane :=
      (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
    exact contDiffOn_const.mul (hr2.log (fun q hq => (sq_add_sq_pos hq).ne'))
  have hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψ puncturedPlane :=
    hφ0_sm.add (contDiffOn_const.mul contDiffOn_phiTilde)
  have hφ_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ puncturedPlane := hψ_sm.comp hT_sm hT_maps
  let g := conformalMetric 1 (1 / 2) 1 (by norm_num) (by norm_num) φ hφ_sm
  let reNegZ : ℝ × ℝ → ℝ := fun p => -((Tmap p).1 * Vt1 (Tmap p) + (Tmap p).2 * Vt2 (Tmap p))
  let imNegZ : ℝ × ℝ → ℝ := fun p => -((Tmap p).1 * Vt2 (Tmap p) - (Tmap p).2 * Vt1 (Tmap p))
  have hreNegZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) reNegZ puncturedPlane := by
    unfold reNegZ Tmap Vt1 Vt2; fun_prop
  have himNegZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) imNegZ puncturedPlane := by
    unfold imNegZ Tmap Vt1 Vt2; fun_prop
  have hslit : ∀ p ∈ puncturedPlane, (⟨reNegZ p, imNegZ p⟩ : ℂ) ∈ Complex.slitPlane := by
    intro p hp
    rw [Complex.mem_slitPlane_iff]
    by_cases him0 : imNegZ p = 0
    · left
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hr2_pos : 0 < (Tmap p).1 ^ 2 + (Tmap p).2 ^ 2 := Tmap_r2_pos hp
      have hid : reNegZ p + imNegZ p / Real.sqrt 3 = p.1 ^ 4 := by
        dsimp only [reNegZ, imNegZ, Tmap, Vt1, Vt2]
        field_simp [hs3_pos.ne']
        ring_nf
      rw [him0, zero_div, add_zero] at hid
      by_cases hx0 : p.1 = 0
      · have him_val : imNegZ p = (Real.sqrt 3 / 2) * ((Tmap p).1 ^ 2 + (Tmap p).2 ^ 2) := by
          dsimp only [imNegZ, Tmap, Vt1, Vt2]
          rw [hx0]
          field_simp [hs3_pos.ne']
          ring_nf
        rw [him0] at him_val
        nlinarith [mul_pos (div_pos hs3_pos two_pos) hr2_pos]
      · rw [hid]
        have : 0 < (p.1 ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_ne_zero hx0)
        linarith [show p.1 ^ 4 = (p.1 ^ 2) ^ 2 by ring]
    · right; exact him0
  let u : ℝ × ℝ → ℝ := fun p => imClog reNegZ imNegZ p + σ * uTilde (Tmap p)
  have hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) u puncturedPlane :=
    (contDiffOn_imClog hreNegZ_sm himNegZ_sm hslit).add
      (contDiffOn_const.mul (contDiffOn_uTilde.comp hT_sm hT_maps))
  let ψX : ℝ × ℝ → ℝ := fun q => -(q.1 / (q.1 ^ 2 + q.2 ^ 2)) + σ * phiTildeX q
  let ψY : ℝ × ℝ → ℝ := fun q => -(q.2 / (q.1 ^ 2 + q.2 ^ 2)) + σ * phiTildeY q
  have hdψ : ∀ q ∈ puncturedPlane, HasGradAt ψ (ψX q) (ψY q) q := by
    intro q hq
    have hr2_ne : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := (sq_add_sq_pos hq).ne'
    have hdr2 : HasGradAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) (2 * q.1) (2 * q.2) q :=
      (((hasGradAt_fst q).pow 2).add ((hasGradAt_snd q).pow 2)).congr_val (by ring) (by ring)
    have hdφ0 : HasGradAt φ0 (-(q.1 / (q.1 ^ 2 + q.2 ^ 2))) (-(q.2 / (q.1 ^ 2 + q.2 ^ 2))) q :=
      ((hdr2.log hr2_ne).const_mul (-(1 / 2 : ℝ))).congr_val (by ring) (by ring)
    exact hdφ0.add ((hasGradAt_phiTilde hq).const_mul σ)
  let φxFn : ℝ × ℝ → ℝ := fun p => ψX (Tmap p)
  let φyFn : ℝ × ℝ → ℝ := fun p => (1 / 2 : ℝ) * ψX (Tmap p) + (Real.sqrt 3 / 2) * ψY (Tmap p)
  have hdφ : ∀ p ∈ puncturedPlane, HasGradAt φ (φxFn p) (φyFn p) p :=
    fun p hp => (hdψ (Tmap p) (Tmap_mem_punctured hp)).comp_Tmap
  refine ⟨g, ⟨u, hu_sm, ?_⟩, ?_⟩
  · -- Part 1: Verify `vecDeriv vanDerPol u p = geodesicCurvSpeed g vanDerPol p` everywhere!
    intro p hp
    have hq := Tmap_mem_punctured hp
    have hr2_pos : 0 < (Tmap p).1 ^ 2 + (Tmap p).2 ^ 2 := sq_add_sq_pos hq
    have hs_pos : 0 < radS (Tmap p) := radS_pos hq
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hVne : vanDerPol p ≠ (0, 0) := by
      intro h0
      have h1 : (vanDerPol p).1 = 0 := congrArg Prod.fst h0
      have h2 : (vanDerPol p).2 = 0 := congrArg Prod.snd h0
      dsimp only [vanDerPol] at h1 h2
      have hp1 : p.1 = 0 := by linarith
      have hp2 : p.2 = 0 := by rw [hp1] at h1; linarith
      exact hp (Prod.ext hp1 hp2)
    have hdV1 : HasGradAt (fun w => (vanDerPol w).1) (1 - 3 * p.1 ^ 2) 1 p :=
      ((hasGradAt_snd p).sub (((hasGradAt_fst p).pow 3).sub (hasGradAt_fst p))).congr_val
        (by ring) (by ring)
    have hdV2 : HasGradAt (fun w => (vanDerPol w).2) (-1) 0 p :=
      (hasGradAt_fst p).neg.congr_val (by ring) (by ring)
    have hkg := geodesicCurvSpeed_conformal (a := 1) (b := 1 / 2) (c := 1) (ha := by norm_num)
      (hΔ := by norm_num) (hφ := hφ_sm) (hdφ p hp) hdV1 hdV2 hVne
    let q := Tmap p
    have hdVt1 : HasGradAt Vt1
        ((1 / 2 : ℝ) - 3 * q.1 ^ 2 + 6 * q.1 * q.2 / Real.sqrt 3 - q.2 ^ 2)
        (Real.sqrt 3 / 2 + 3 * q.1 ^ 2 / Real.sqrt 3 - 2 * q.1 * q.2 + q.2 ^ 2 / Real.sqrt 3) q := by
      have hx := hasGradAt_fst q
      have hy := hasGradAt_snd q
      have hlin : HasGradAt (fun w : ℝ × ℝ => w.1 - w.2 / Real.sqrt 3) 1 (-(1 / Real.sqrt 3)) q :=
        (hx.sub (hy.const_mul (Real.sqrt 3)⁻¹)).congr_eq
          (Filter.Eventually.of_forall fun w => by ring) |>.congr_val (by ring) (by ring)
      have h := (((hx.const_mul (1 / 2)).add (hy.const_mul (Real.sqrt 3 / 2))).sub (hlin.pow 3))
      have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
        calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [h3]
      refine h.congr_val ?_ ?_ <;> {
        norm_num
        field_simp [hs3_pos.ne']
        ring_nf
        simp only [h3, h3_3]
        ring
      }
    have hdVt2 : HasGradAt Vt2 (-(Real.sqrt 3 / 2)) (1 / 2) q :=
      (((hasGradAt_fst q).const_mul (-(Real.sqrt 3 / 2))).add
        ((hasGradAt_snd q).const_mul (1 / 2))).congr_val (by ring) (by ring)
    have hdre_q := (((hasGradAt_fst q).mul hdVt1).add ((hasGradAt_snd q).mul hdVt2)).neg
    have hdim_q := (((hasGradAt_fst q).mul hdVt2).sub ((hasGradAt_snd q).mul hdVt1)).neg
    have hdu0 := hasGradAt_imClog hdre_q.comp_Tmap hdim_q.comp_Tmap (hslit p hp)
    have hduT := ((hasGradAt_uTilde hq).comp_Tmap).const_mul σ
    have hdu := hdu0.add hduT
    rw [hkg]
    dsimp only [vecDeriv]
    rw [hdu.partialX, hdu.partialY]
    have hsqrt34 : Real.sqrt ((1 : ℝ) * 1 - (1 / 2) ^ 2) = Real.sqrt 3 / 2 := by
      have : (1 : ℝ) * 1 - (1 / 2) ^ 2 = 3 / 4 := by norm_num
      rw [this, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [hsqrt34]
    have hVMV : (1 : ℝ) * (vanDerPol p).1 ^ 2 + 2 * (1 / 2) * (vanDerPol p).1 * (vanDerPol p).2 +
        1 * (vanDerPol p).2 ^ 2 = Vt1 q ^ 2 + Vt2 q ^ 2 := by
      dsimp only [q, Tmap, vanDerPol, Vt1, Vt2]
      have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
        calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
          _ = 9 := by rw [h3]; norm_num
      field_simp [hs3_pos.ne']
      ring_nf; simp only [h3, h3_4]; ring
    have hZsq : reNegZ p ^ 2 + imNegZ p ^ 2 = (q.1 ^ 2 + q.2 ^ 2) * (Vt1 q ^ 2 + Vt2 q ^ 2) := by
      dsimp only [reNegZ, imNegZ, q]; ring
    have hVt_pos : 0 < Vt1 q ^ 2 + Vt2 q ^ 2 := by
      rw [← hVMV]
      have h0 : 0 < (vanDerPol p).1 ^ 2 + (vanDerPol p).2 ^ 2 := sq_add_sq_pos hVne
      nlinarith [sq_nonneg ((vanDerPol p).1 + (vanDerPol p).2)]
    rw [hZsq, hVMV]
    set R2 : ℝ := q.1 ^ 2 + q.2 ^ 2 with hR2_def
    set V2 : ℝ := Vt1 q ^ 2 + Vt2 q ^ 2 with hV2_def
    have hR2_ne : R2 ≠ 0 := hr2_pos.ne'
    have hV2_ne : V2 ≠ 0 := hVt_pos.ne'
    have hPt_eq : (vanDerPol p).1 + (1 / 2 : ℝ) * (vanDerPol p).2 = Vt1 q := by
      dsimp only [q, Tmap, vanDerPol, Vt1]
      field_simp [hs3_pos.ne']; ring_nf; rw [h3]; ring
    have hQt_eq : (Real.sqrt 3 / 2) * (vanDerPol p).2 = Vt2 q := by
      dsimp only [q, Tmap, vanDerPol, Vt2]
      field_simp [hs3_pos.ne']; ring_nf
    -- First cancel the `σ` terms algebraically without expanding `Vt1, Vt2, phiTildeX, phiTildeY`!
    have hσ_eq :
        (vanDerPol p).1 * (σ * -(phiTildeY q + Vt2 q / (R2 * radS q))) +
        (vanDerPol p).2 * (σ * ((1 / 2 : ℝ) * -(phiTildeY q + Vt2 q / (R2 * radS q)) +
          Real.sqrt 3 / 2 * (phiTildeX q + Vt1 q / (R2 * radS q)))) =
        (((1 / 2 : ℝ) * (vanDerPol p).1 + 1 * (vanDerPol p).2) * (σ * phiTildeX q) -
          (1 * (vanDerPol p).1 + (1 / 2 : ℝ) * (vanDerPol p).2) *
            ((1 / 2 : ℝ) * (σ * phiTildeX q) + Real.sqrt 3 / 2 * (σ * phiTildeY q))) /
          (Real.sqrt 3 / 2) := by
      have hLHS :
          (vanDerPol p).1 * (σ * -(phiTildeY q + Vt2 q / (R2 * radS q))) +
          (vanDerPol p).2 * (σ * ((1 / 2 : ℝ) * -(phiTildeY q + Vt2 q / (R2 * radS q)) +
            Real.sqrt 3 / 2 * (phiTildeX q + Vt1 q / (R2 * radS q)))) =
          σ * (Vt2 q * phiTildeX q - Vt1 q * phiTildeY q) := by
        rw [← hPt_eq, ← hQt_eq]
        field_simp [hR2_ne, hs_pos.ne']
        ring
      have hRHS :
          (((1 / 2 : ℝ) * (vanDerPol p).1 + 1 * (vanDerPol p).2) * (σ * phiTildeX q) -
            (1 * (vanDerPol p).1 + (1 / 2 : ℝ) * (vanDerPol p).2) *
              ((1 / 2 : ℝ) * (σ * phiTildeX q) + Real.sqrt 3 / 2 * (σ * phiTildeY q))) /
            (Real.sqrt 3 / 2) =
          σ * (Vt2 q * phiTildeX q - Vt1 q * phiTildeY q) := by
        rw [← hPt_eq, ← hQt_eq]
        field_simp [hs3_pos.ne']
        ring_nf
        rw [h3]
      rw [hLHS, hRHS]
    -- Now cancel the `σ = 0` (flat cylinder + `u0`) part with `R2, V2` atomic during `field_simp`!
    have h0_eq :
        (vanDerPol p).1 * ((reNegZ p * (-(q.1 * -(Real.sqrt 3 / 2) + Vt2 q -
            (q.2 * (1 / 2 - 3 * q.1 ^ 2 + 6 * q.1 * q.2 / Real.sqrt 3 - q.2 ^ 2) + 0 * Vt1 q))) -
          imNegZ p * (-(q.1 * (1 / 2 - 3 * q.1 ^ 2 + 6 * q.1 * q.2 / Real.sqrt 3 - q.2 ^ 2) +
            1 * Vt1 q + (q.2 * -(Real.sqrt 3 / 2) + 0 * Vt2 q)))) / (R2 * V2)) +
        (vanDerPol p).2 * ((reNegZ p * ((1 / 2 : ℝ) * -(q.1 * -(Real.sqrt 3 / 2) + Vt2 q -
            (q.2 * (1 / 2 - 3 * q.1 ^ 2 + 6 * q.1 * q.2 / Real.sqrt 3 - q.2 ^ 2) + 0 * Vt1 q)) +
            Real.sqrt 3 / 2 * -(q.1 * (1 / 2) + 0 * Vt2 q -
              (q.2 * (Real.sqrt 3 / 2 + 3 * q.1 ^ 2 / Real.sqrt 3 - 2 * q.1 * q.2 +
                q.2 ^ 2 / Real.sqrt 3) + 1 * Vt1 q))) -
          imNegZ p * ((1 / 2 : ℝ) * -(q.1 * (1 / 2 - 3 * q.1 ^ 2 + 6 * q.1 * q.2 / Real.sqrt 3 - q.2 ^ 2) +
              1 * Vt1 q + (q.2 * -(Real.sqrt 3 / 2) + 0 * Vt2 q)) +
            Real.sqrt 3 / 2 * -(q.1 * (Real.sqrt 3 / 2 + 3 * q.1 ^ 2 / Real.sqrt 3 - 2 * q.1 * q.2 +
              q.2 ^ 2 / Real.sqrt 3) + 0 * Vt1 q + (q.2 * (1 / 2) + 1 * Vt2 q)))) / (R2 * V2)) =
        Real.sqrt 3 / 2 / V2 *
          ((vanDerPol p).1 * ((vanDerPol p).1 * -1 + (vanDerPol p).2 * 0) -
            (vanDerPol p).2 * ((vanDerPol p).1 * (1 - 3 * p.1 ^ 2) + (vanDerPol p).2 * 1)) +
        (((1 / 2 : ℝ) * (vanDerPol p).1 + 1 * (vanDerPol p).2) * -(q.1 / R2) -
          (1 * (vanDerPol p).1 + (1 / 2 : ℝ) * (vanDerPol p).2) *
            ((1 / 2 : ℝ) * -(q.1 / R2) + Real.sqrt 3 / 2 * -(q.2 / R2))) / (Real.sqrt 3 / 2) := by
      field_simp [hR2_ne, hV2_ne, hs3_pos.ne']
      rw [hR2_def, hV2_def]
      dsimp only [reNegZ, imNegZ, q, Tmap, vanDerPol, Vt1, Vt2]
      field_simp [hs3_pos.ne']
      have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
        calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
          _ = 9 := by rw [h3]; norm_num
      have h3_6 : Real.sqrt 3 ^ 6 = 27 := by
        calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
          _ = 27 := by rw [h3]; norm_num
      ring_nf
      simp only [h3, h3_4, h3_6]
      ring
    dsimp only [φxFn, φyFn, ψX, ψY]
    change _ = _
    linear_combination h0_eq + hσ_eq
  · -- Part 2: Verify strict curvature sign `K_g = -exp(-2φ) * σ * Δ_{X,Y} phiTilde`!
    intro p hp
    have hq := Tmap_mem_punctured hp
    have hr2_pos : 0 < (Tmap p).1 ^ 2 + (Tmap p).2 ^ 2 := sq_add_sq_pos hq
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    obtain ⟨pXX, pXY, pYY, hdpX, hdpY, hlap_pos⟩ := phiTilde_hessian_and_laplacian hq
    let q := Tmap p
    have hdr2 : HasGradAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) (2 * q.1) (2 * q.2) q :=
      (((hasGradAt_fst q).pow 2).add ((hasGradAt_snd q).pow 2)).congr_val (by ring) (by ring)
    have hdφ0X : HasGradAt (fun w : ℝ × ℝ => -(w.1 / (w.1 ^ 2 + w.2 ^ 2)))
        ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2)
        ((2 * q.1 * q.2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2) q :=
      ((hasGradAt_fst q).div hdr2 hr2_pos.ne').neg.congr_val
        (by field_simp [hr2_pos.ne']; ring) (by field_simp [hr2_pos.ne']; ring)
    have hdφ0Y : HasGradAt (fun w : ℝ × ℝ => -(w.2 / (w.1 ^ 2 + w.2 ^ 2)))
        ((2 * q.1 * q.2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2)
        ((q.2 ^ 2 - q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2) q :=
      ((hasGradAt_snd q).div hdr2 hr2_pos.ne').neg.congr_val
        (by field_simp [hr2_pos.ne']; ring) (by field_simp [hr2_pos.ne']; ring)
    have hdψX : HasGradAt ψX
        ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pXX)
        ((2 * q.1 * q.2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pXY) q :=
      hdφ0X.add (hdpX.const_mul σ)
    have hdψY : HasGradAt ψY
        ((2 * q.1 * q.2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pXY)
        ((q.2 ^ 2 - q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pYY) q :=
      hdφ0Y.add (hdpY.const_mul σ)
    have hdφx := hdψX.comp_Tmap
    have hdφy : HasGradAt φyFn
        ((1 / 2 : ℝ) * ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pXX) +
          (Real.sqrt 3 / 2) * ((2 * q.1 * q.2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pXY))
        ((1 / 4 : ℝ) * ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pXX) +
          (Real.sqrt 3 / 2) * ((2 * q.1 * q.2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pXY) +
          (3 / 4 : ℝ) * ((q.2 ^ 2 - q.1 ^ 2) / (q.1 ^ 2 + q.2 ^ 2) ^ 2 + σ * pYY)) p :=
      ((hdψX.comp_Tmap.const_mul (1 / 2)).add
        (hdψY.comp_Tmap.const_mul (Real.sqrt 3 / 2))).congr_val (by ring)
        (by ring_nf; rw [h3]; ring)
    have hK := gaussianCurvature_conformal (a := 1) (b := 1 / 2) (c := 1)
      (ha := by norm_num) (hΔ := by norm_num) (hφ := hφ_sm) hp hdφ hdφx hdφy
    have hK_simp : gaussianCurvature g p = -(Real.exp (-(2 * φ p))) * σ * (pXX + pYY) := by
      rw [hK]
      field_simp [hr2_pos.ne']
      ring
    rw [hK_simp]
    have hexp_pos : 0 < Real.exp (-(2 * φ p)) := Real.exp_pos _
    constructor
    · intro hσ; nlinarith [mul_pos (mul_pos hexp_pos hσ) hlap_pos]
    · intro hσ; nlinarith [mul_pos (mul_pos hexp_pos (neg_pos.mpr hσ)) hlap_pos]

theorem main_proof : type_of% @OMA.S_mo_323126.main := by
  obtain ⟨g_neg, hwg_neg, hK_neg⟩ := vanDerPol_family 1
  obtain ⟨g_pos, hwg_pos, hK_pos⟩ := vanDerPol_family (-1)
  refine ⟨⟨g_neg, hwg_neg⟩, ⟨g_neg, fun p hp => (hK_neg p hp).1 one_pos, hwg_neg⟩,
    ⟨g_pos, fun p hp => (hK_pos p hp).2 (by norm_num), hwg_pos⟩, question3_isWG⟩

end OMA.P_mo_323126

theorem OMA.solution : type_of% @OMA.S_mo_323126.main :=
  OMA.P_mo_323126.main_proof
