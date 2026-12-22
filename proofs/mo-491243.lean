import OMAStatements.S_mo_491243

open OMA.S_mo_491243
open scoped ContDiff

namespace OMA.P491243

abbrev W (n : ℕ) := (Fin n → ℝ) × ℝ × (Fin n → ℝ)

/-- directional derivative as a function -/
noncomputable def dv {n : ℕ} (F : W n → ℝ) (v : W n) : W n → ℝ := fun w => fderiv ℝ F w v

lemma dv_smooth {n : ℕ} {F : W n → ℝ} (hF : ContDiff ℝ ∞ F) (v : W n) :
    ContDiff ℝ ∞ (dv F v) := by
  have h := hF.fderiv_right (m := ∞) (by simp)
  exact h.clm_apply contDiff_const

lemma dv_sym {n : ℕ} {F : W n → ℝ} (hF : ContDiff ℝ ∞ F) (v v' : W n) (w : W n) :
    dv (dv F v) v' w = dv (dv F v') v w := by
  have hs : IsSymmSndFDerivAt ℝ F w :=
    (hF.contDiffAt).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (by exact_mod_cast le_top))
  have h1 : ∀ a b : W n, dv (dv F a) b w = fderiv ℝ (fderiv ℝ F) w b a := by
    intro a b
    show fderiv ℝ (fun w => fderiv ℝ F w a) w b = _
    have hd : DifferentiableAt ℝ (fderiv ℝ F) w :=
      ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) w
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [h1, h1]
  exact hs v' v

lemma pd_smooth {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    ContDiff ℝ ∞ (pd i g) := by
  have h := hg.fderiv_right (m := ∞) (by simp)
  exact h.clm_apply contDiff_const


/-- The jet map `y ↦ (y, u y, ∇u y)`. -/
noncomputable def jet {n : ℕ} (u : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : W n :=
  (y, u y, fun j => pd j u y)

lemma jet_hasFDerivAt {n : ℕ} {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (x : Fin n → ℝ) :
    HasFDerivAt (jet u)
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod
        ((fderiv ℝ u x).prod
          (ContinuousLinearMap.pi fun j => fderiv ℝ (pd j u) x))) x := by
  have h1 : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => fun j => pd j u y)
      (ContinuousLinearMap.pi fun j => fderiv ℝ (pd j u) x) x := by
    rw [hasFDerivAt_pi']
    intro j
    exact (((pd_smooth hu j).differentiable (by simp)) x).hasFDerivAt
  exact (hasFDerivAt_id x).prodMk (h1.prodMk h2)

lemma chain_pd {n : ℕ} {F : W n → ℝ} (hF : ContDiff ℝ ∞ F) {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : Fin n → ℝ) (i : Fin n) :
    pd i (fun y => F (jet u y)) x
      = fderiv ℝ F (jet u x) (Pi.single i 1, pd i u x, fun j => pd i (pd j u) x) := by
  have hF' : HasFDerivAt F (fderiv ℝ F (jet u x)) (jet u x) :=
    ((hF.differentiable (by simp)) _).hasFDerivAt
  have := hF'.comp x (jet_hasFDerivAt hu x)
  unfold pd
  rw [show (fun y => F (jet u y)) = F ∘ jet u from rfl, this.fderiv]
  rfl


/-- unit vector in the `z` slot -/
def z0 (n : ℕ) : W n := (0, 1, 0)
/-- unit vector in the `p_i` slot -/
def pv {n : ℕ} (i : Fin n) : W n := (0, 0, Pi.single i 1)
/-- unit vector in the `x_i` slot -/
def xv {n : ℕ} (i : Fin n) : W n := (Pi.single i 1, 0, 0)

lemma vec_decomp {n : ℕ} (i : Fin n) (a : ℝ) (c : Fin n → ℝ) :
    ((Pi.single i 1, a, c) : W n) = xv i + a • z0 n + ∑ j, c j • pv j := by
  ext k
  · simp [xv, z0, pv, Prod.fst_sum]
  · simp [xv, z0, pv, Prod.fst_sum, Prod.snd_sum]
  · simp [xv, z0, pv, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma EL_expand {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : Fin n → ℝ) :
    eulerLagrange L u x = dv L (z0 n) (jet u x)
      - ∑ i, (dv (dv L (pv i)) (xv i) (jet u x)
          + pd i u x * dv (dv L (pv i)) (z0 n) (jet u x)
          + ∑ j, pd i (pd j u) x * dv (dv L (pv i)) (pv j) (jet u x)) := by
  unfold eulerLagrange
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := chain_pd (dv_smooth hL (pv i)) hu x i
  have e : (fun y => fderiv ℝ L (y, u y, fun j => pd j u y) (0, 0, Pi.single i 1))
      = fun y => dv L (pv i) (jet u y) := rfl
  rw [e, h, vec_decomp]
  simp only [map_add, map_smul, map_sum, smul_eq_mul]
  rfl


/-- linear form `y ↦ ∑ aᵢ yᵢ` -/
noncomputable def lin {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

lemma lin_apply {n : ℕ} (a y : Fin n → ℝ) : lin a y = ∑ i, a i * y i := by
  simp [lin]

lemma lin_single {n : ℕ} (a : Fin n → ℝ) (j : Fin n) : lin a (Pi.single j 1) = a j := by
  simp [lin_apply, Pi.single_apply]

/-- quadratic test function with prescribed 2-jet at `x0` -/
noncomputable def qf {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) : (Fin n → ℝ) → ℝ :=
  fun y => c + lin p (y - x0) + 1 / 2 * (lin a (y - x0) * lin b (y - x0))

lemma qf_smooth {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) :
    ContDiff ℝ ∞ (qf x0 c p a b) := by
  unfold qf
  fun_prop

lemma qf_at {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) : qf x0 c p a b x0 = c := by
  simp [qf]

lemma qf_hasFDerivAt {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (qf x0 c p a b)
      (lin p + (1 / 2 : ℝ) • (lin a (y - x0) • lin b + lin b (y - x0) • lin a)) y := by
  unfold qf
  have hs : HasFDerivAt (fun y : Fin n → ℝ => y - x0) (ContinuousLinearMap.id ℝ _) y :=
    (hasFDerivAt_id y).sub_const x0
  have hp := (lin p).hasFDerivAt.comp y hs
  have ha := (lin a).hasFDerivAt.comp y hs
  have hb := (lin b).hasFDerivAt.comp y hs
  have h := (((hasFDerivAt_const c y).add hp).add ((ha.mul hb).const_mul (1 / 2 : ℝ)))
  have h2 : HasFDerivAt (fun y => c + lin p (y - x0) + 1 / 2 * (lin a (y - x0) * lin b (y - x0)))
      (0 + lin p ∘L ContinuousLinearMap.id ℝ (Fin n → ℝ) + (1 / 2 : ℝ) •
        (lin a (y - x0) • lin b ∘L ContinuousLinearMap.id ℝ (Fin n → ℝ)
          + lin b (y - x0) • lin a ∘L ContinuousLinearMap.id ℝ (Fin n → ℝ))) y := h
  refine h2.congr_fderiv ?_
  ext v
  simp

lemma pd_qf {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) (j : Fin n) :
    pd j (qf x0 c p a b)
      = fun y => p j + 1 / 2 * (a j * lin b (y - x0) + lin a (y - x0) * b j) := by
  funext y
  unfold pd
  rw [(qf_hasFDerivAt x0 c p a b y).fderiv]
  simp [lin_single]
  ring

lemma pd_pd_qf {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) (i j : Fin n) :
    pd i (pd j (qf x0 c p a b)) x0 = 1 / 2 * (a j * b i + a i * b j) := by
  rw [pd_qf]
  unfold pd
  have hs : HasFDerivAt (fun y : Fin n → ℝ => y - x0) (ContinuousLinearMap.id ℝ _) x0 :=
    (hasFDerivAt_id x0).sub_const x0
  have ha := (lin a).hasFDerivAt.comp x0 hs
  have hb := (lin b).hasFDerivAt.comp x0 hs
  have h := ((hasFDerivAt_const (p j) x0).add
    ((((hb.const_mul (a j)).add (ha.mul_const (b j))).const_mul (1 / 2 : ℝ))))
  have h2 : HasFDerivAt (fun y => p j + 1 / 2 * (a j * lin b (y - x0) + lin a (y - x0) * b j))
      (0 + (1 / 2 : ℝ) • (a j • lin b ∘L ContinuousLinearMap.id ℝ (Fin n → ℝ)
        + b j • lin a ∘L ContinuousLinearMap.id ℝ (Fin n → ℝ))) x0 := h
  rw [h2.fderiv]
  simp [lin_single]
  ring


lemma coord_hasFDerivAt {n : ℕ} (i : Fin n) (w : W n) :
    HasFDerivAt (fun w : W n => w.2.2 i)
      ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ))))) w := by
  have h1 := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ))).hasFDerivAt (x := w)
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).hasFDerivAt.comp w h1
  have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp w h2
  exact h3

/-- the zeroth-order part `G` of the Euler-Lagrange expression -/
noncomputable def Gf {n : ℕ} (L : W n → ℝ) : W n → ℝ := fun w =>
  dv L (z0 n) w - ∑ i, (dv (dv L (pv i)) (xv i) w + w.2.2 i * dv (dv L (pv i)) (z0 n) w)

lemma Gf_fderiv {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) (w v : W n) :
    fderiv ℝ (Gf L) w v = dv (dv L (z0 n)) v w
      - ∑ i, (dv (dv (dv L (pv i)) (xv i)) v w
          + (v.2.2 i * dv (dv L (pv i)) (z0 n) w + w.2.2 i * dv (dv (dv L (pv i)) (z0 n)) v w)) := by
  have hd : ∀ (F : W n → ℝ), ContDiff ℝ ∞ F → HasFDerivAt F (fderiv ℝ F w) w :=
    fun F hF => ((hF.differentiable (by simp)) w).hasFDerivAt
  have h1 := hd _ (dv_smooth hL (z0 n))
  have h2 : ∀ i : Fin n, HasFDerivAt (dv (dv L (pv i)) (xv i))
      (fderiv ℝ (dv (dv L (pv i)) (xv i)) w) w :=
    fun i => hd _ (dv_smooth (dv_smooth hL _) _)
  have h3 : ∀ i : Fin n, HasFDerivAt (fun w : W n => w.2.2 i * dv (dv L (pv i)) (z0 n) w)
      (w.2.2 i • fderiv ℝ (dv (dv L (pv i)) (z0 n)) w
        + dv (dv L (pv i)) (z0 n) w • ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (ℝ × (Fin n → ℝ)))))) w :=
    fun i => (coord_hasFDerivAt i w).mul (hd _ (dv_smooth (dv_smooth hL _) _))
  have h4 := h1.sub (HasFDerivAt.sum (u := Finset.univ) (fun i _ => (h2 i).add (h3 i)))
  have e : Gf L = dv L (z0 n) - ∑ i, (dv (dv L (pv i)) (xv i)
      + fun w : W n => w.2.2 i * dv (dv L (pv i)) (z0 n) w) := by
    funext w'
    simp [Gf, Finset.sum_apply]
  rw [e, h4.fderiv]
  simp [dv, pv]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring


lemma pd_qf_at {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) (j : Fin n) :
    pd j (qf x0 c p a b) x0 = p j := by
  rw [pd_qf]
  simp

lemma jet_qf {n : ℕ} (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) :
    jet (qf x0 c p a b) x0 = (x0, c, p) := by
  simp [jet, qf_at, pd_qf_at]

lemma quad_eq {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) {μ : (Fin n → ℝ) → ℝ}
    {θ : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (H : ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ x,
          eulerLagrange L u x = μ x * (lap u x + ∑ i, θ x i * pd i u x - f x))
    (x0 : Fin n → ℝ) (c : ℝ) (p a b : Fin n → ℝ) :
    dv L (z0 n) (x0, c, p)
      - ∑ i, (dv (dv L (pv i)) (xv i) (x0, c, p)
          + p i * dv (dv L (pv i)) (z0 n) (x0, c, p)
          + ∑ j, (1 / 2 * (a j * b i + a i * b j)) * dv (dv L (pv i)) (pv j) (x0, c, p))
      = μ x0 * (∑ i, a i * b i + ∑ i, θ x0 i * p i - f x0) := by
  have h := H (qf x0 c p a b) (qf_smooth x0 c p a b) x0
  rw [EL_expand hL (qf_smooth x0 c p a b), jet_qf] at h
  have hl : lap (qf x0 c p a b) x0 = ∑ i, a i * b i := by
    unfold lap
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pd_pd_qf]
    ring
  rw [hl] at h
  simp only [pd_qf_at, pd_pd_qf] at h
  exact h


lemma Gf_eq {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) {μ : (Fin n → ℝ) → ℝ}
    {θ : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (H : ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ x,
          eulerLagrange L u x = μ x * (lap u x + ∑ i, θ x i * pd i u x - f x))
    (w : W n) :
    Gf L w = μ w.1 * (∑ i, θ w.1 i * w.2.2 i - f w.1) := by
  have h := quad_eq hL H w.1 w.2.1 w.2.2 0 0
  simp only [Gf]
  simpa using h

lemma sum_single_pair {n : ℕ} (X : Fin n → Fin n → ℝ) (k l : Fin n) :
    ∑ i, ∑ j, (1 / 2 * ((Pi.single k 1 : Fin n → ℝ) j * (Pi.single l 1 : Fin n → ℝ) i
        + (Pi.single k 1 : Fin n → ℝ) i * (Pi.single l 1 : Fin n → ℝ) j)) * X i j
      = 1 / 2 * (X l k + X k l) := by
  simp [Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite]

lemma X_eq {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) {μ : (Fin n → ℝ) → ℝ}
    {θ : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (H : ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ x,
          eulerLagrange L u x = μ x * (lap u x + ∑ i, θ x i * pd i u x - f x))
    (k l : Fin n) (w : W n) :
    dv (dv L (pv k)) (pv l) w = - μ w.1 * (if k = l then 1 else 0) := by
  obtain ⟨x0, c, p⟩ := w
  have h1 := quad_eq hL H x0 c p (Pi.single k 1) (Pi.single l 1)
  have h0 := quad_eq hL H x0 c p 0 0
  have hs : dv (dv L (pv l)) (pv k) (x0, c, p) = dv (dv L (pv k)) (pv l) (x0, c, p) :=
    dv_sym hL _ _ _
  have e1 := sum_single_pair (fun i j => dv (dv L (pv i)) (pv j) (x0, c, p)) k l
  simp only [Finset.sum_add_distrib] at h1 h0
  have e2 : ∑ i : Fin n, (Pi.single k 1 : Fin n → ℝ) i * (Pi.single l 1 : Fin n → ℝ) i
      = if k = l then 1 else 0 := by
    simp [Pi.single_apply, eq_comm]
  simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, zero_add] at h0
  rw [e1, e2] at h1
  show _ = -μ x0 * _
  linarith


lemma Gf_smooth {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (Gf L) := by
  unfold Gf
  refine (dv_smooth hL _).sub (ContDiff.sum fun i _ => ?_)
  exact (dv_smooth (dv_smooth hL _) _).add
    ((((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd))).mul
      (dv_smooth (dv_smooth hL _) _))

lemma Gf_pderiv {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) {μ : (Fin n → ℝ) → ℝ}
    {θ : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (H : ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ x,
          eulerLagrange L u x = μ x * (lap u x + ∑ i, θ x i * pd i u x - f x))
    (w : W n) (j : Fin n) :
    fderiv ℝ (Gf L) w (pv j) = μ w.1 * θ w.1 j := by
  have hG : HasFDerivAt (Gf L) (fderiv ℝ (Gf L) w) w :=
    (((Gf_smooth hL).differentiable (by simp)) w).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ => w + t • pv j) (pv j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (pv j)).const_add w
  have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hG) hg
  have hfun : (Gf L ∘ fun t : ℝ => w + t • pv j)
      = fun t : ℝ => μ w.1 * (∑ i, θ w.1 i * w.2.2 i + t * θ w.1 j - f w.1) := by
    funext t
    simp only [Function.comp]
    rw [Gf_eq hL H]
    simp only [pv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp [Pi.single_apply]
    left
    ring
  rw [hfun] at hc
  have hd : HasDerivAt (fun t : ℝ => μ w.1 * (∑ i, θ w.1 i * w.2.2 i + t * θ w.1 j - f w.1))
      (μ w.1 * θ w.1 j) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (θ w.1 j)).const_add (∑ i, θ w.1 i * w.2.2 i)).sub_const
      (f w.1)
    simpa using this.const_mul (μ w.1)
  exact hc.unique hd


lemma fderiv_mu_fst {n : ℕ} {μ : (Fin n → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ) (c : ℝ) (w v : W n) :
    fderiv ℝ (fun w : W n => - μ w.1 * c) w v = - (fderiv ℝ μ w.1 v.1) * c := by
  have h1 : HasFDerivAt μ (fderiv ℝ μ w.1) w.1 := ((hμ.differentiable (by simp)) _).hasFDerivAt
  have h2 := h1.comp w (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ × (Fin n → ℝ)) (p := w))
  have h3 := (h2.neg).mul_const c
  have h4 : HasFDerivAt (fun w : W n => - μ w.1 * c) _ w := h3
  rw [h4.fderiv]
  simp
  ring

lemma ode_mu {n : ℕ} {L : W n → ℝ} (hL : ContDiff ℝ ∞ L) {μ : (Fin n → ℝ) → ℝ}
    (hμ : ContDiff ℝ ∞ μ)
    {θ : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (H : ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ x,
          eulerLagrange L u x = μ x * (lap u x + ∑ i, θ x i * pd i u x - f x))
    (x : Fin n → ℝ) (j : Fin n) :
    pd j μ x = μ x * θ x j := by
  have hX : ∀ i k : Fin n, dv (dv L (pv i)) (pv k) = fun w => - μ w.1 * (if i = k then 1 else 0) :=
    fun i k => funext (X_eq hL H i k)
  set w : W n := (x, 0, 0) with hw
  have h := Gf_pderiv hL H w j
  rw [Gf_fderiv hL] at h
  have t1 : dv (dv L (z0 n)) (pv j) w = dv (dv L (pv j)) (z0 n) w := dv_sym hL _ _ w
  have t2 : ∀ i, dv (dv (dv L (pv i)) (xv i)) (pv j) w
      = - (pd i μ x) * (if i = j then 1 else 0) := by
    intro i
    rw [dv_sym (dv_smooth hL _) _ _ w, hX]
    show fderiv ℝ (fun w : W n => - μ w.1 * (if i = j then (1 : ℝ) else 0)) w (xv i) = _
    rw [fderiv_mu_fst hμ]
    simp [xv, pd, hw]
  have t4 : ∀ i, dv (dv (dv L (pv i)) (z0 n)) (pv j) w = 0 := by
    intro i
    rw [dv_sym (dv_smooth hL _) _ _ w, hX]
    show fderiv ℝ (fun w : W n => - μ w.1 * (if i = j then (1 : ℝ) else 0)) w (z0 n) = _
    rw [fderiv_mu_fst hμ]
    simp [z0]
  simp only [t2, t4, mul_zero, add_zero, t1] at h
  have h3 : ∑ i : Fin n, (-(pd i μ x) * (if i = j then (1 : ℝ) else 0)
      + (pv j).2.2 i * dv (dv L (pv i)) (z0 n) w) = -(pd j μ x) + dv (dv L (pv j)) (z0 n) w := by
    have hpv : ∀ i, (pv j).2.2 i = if i = j then 1 else 0 := by
      intro i
      simp [pv, Pi.single_apply]
    simp only [hpv, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h3] at h
  have h5 : pd j μ x = μ x * θ x j := by
    have : μ w.1 = μ x := rfl
    have : θ w.1 j = θ x j := rfl
    linarith
  exact h5


lemma fderiv_via_curve {n : ℕ} {F : W n → ℝ} (hF : ContDiff ℝ ∞ F) (w v : W n) (d : ℝ)
    (h : HasDerivAt (fun t : ℝ => F (w + t • v)) d 0) : fderiv ℝ F w v = d := by
  have hG : HasFDerivAt F (fderiv ℝ F w) w := ((hF.differentiable (by simp)) w).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hG) hg
  exact hc.unique h

/-- the Lagrangian for the sufficiency direction -/
noncomputable def Lag {n : ℕ} (φ f : (Fin n → ℝ) → ℝ) : W n → ℝ := fun w =>
  Real.exp (φ w.1) * (-(1 / 2 : ℝ) * ∑ i, w.2.2 i ^ 2 - f w.1 * w.2.1)

lemma Lag_smooth {n : ℕ} {φ f : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Lag φ f) := by
  unfold Lag
  have h1 : ContDiff ℝ ∞ (fun w : W n => w.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun w : W n => w.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ∀ i : Fin n, ContDiff ℝ ∞ (fun w : W n => w.2.2 i) :=
    fun i => (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)
  refine (Real.contDiff_exp.comp (hφ.comp h1)).mul ?_
  refine ContDiff.sub (contDiff_const.mul (ContDiff.sum fun i _ => (h3 i).pow 2)) ?_
  exact (hf.comp h1).mul h2

lemma Lag_z {n : ℕ} {φ f : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (w : W n) : dv (Lag φ f) (z0 n) w = Real.exp (φ w.1) * (- f w.1) := by
  apply fderiv_via_curve (Lag_smooth hφ hf)
  have : (fun t : ℝ => Lag φ f (w + t • z0 n))
      = fun t : ℝ => Real.exp (φ w.1) * (-(1 / 2 : ℝ) * ∑ i, w.2.2 i ^ 2 - f w.1 * (w.2.1 + t)) := by
    funext t
    simp [Lag, z0]
  rw [this]
  have := ((((hasDerivAt_id (0 : ℝ)).const_add w.2.1).const_mul (f w.1)).const_sub
    (-(1 / 2 : ℝ) * ∑ i, w.2.2 i ^ 2)).const_mul (Real.exp (φ w.1))
  simpa using this

lemma sum_sq_single {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ k, (p k + t * (Pi.single i 1 : Fin n → ℝ) k) ^ 2 = ∑ k, p k ^ 2 + 2 * t * p i + t ^ 2 := by
  have : ∀ k : Fin n, (p k + t * (Pi.single i 1 : Fin n → ℝ) k) ^ 2
      = p k ^ 2 + (if k = i then 2 * t * p i + t ^ 2 else 0) := by
    intro k
    by_cases h : k = i
    · subst h
      simp
      ring
    · simp [h]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib]
  simp [add_assoc]

lemma Lag_p {n : ℕ} {φ f : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (w : W n) (i : Fin n) : dv (Lag φ f) (pv i) w = Real.exp (φ w.1) * (- w.2.2 i) := by
  apply fderiv_via_curve (Lag_smooth hφ hf)
  have : (fun t : ℝ => Lag φ f (w + t • pv i))
      = fun t : ℝ => Real.exp (φ w.1) * (-(1 / 2 : ℝ) * (∑ k, w.2.2 k ^ 2 + 2 * t * w.2.2 i + t ^ 2)
          - f w.1 * w.2.1) := by
    funext t
    simp only [Lag, pv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
      add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero]
    rw [sum_sq_single]
  rw [this]
  have hA : HasDerivAt (fun t : ℝ => 2 * t * w.2.2 i) (2 * w.2.2 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (w.2.2 i)
  have hB : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hC := hA.const_add (∑ k, w.2.2 k ^ 2)
  have hC' := hC.add hB
  have hD := ((hC'.const_mul (-(1 / 2 : ℝ))).sub_const (f w.1 * w.2.1)).const_mul
    (Real.exp (φ w.1))
  exact hD.congr_deriv (by ring)


lemma pd_exp_mul {n : ℕ} {φ g : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (x : Fin n → ℝ) (i : Fin n) :
    pd i (fun y => Real.exp (φ y) * (- g y)) x
      = Real.exp (φ x) * (pd i φ x * (- g x) + (- pd i g x)) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := ((hφ.differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt g (fderiv ℝ g x) x := ((hg.differentiable (by simp)) x).hasFDerivAt
  have h3 := h1.exp.mul h2.neg
  unfold pd
  rw [show fderiv ℝ (fun y => Real.exp (φ y) * (- g y)) x = _ from h3.fderiv]
  simp
  ring

lemma suff_dir {n : ℕ} {φ f : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    {θ : (Fin n → ℝ) → (Fin n → ℝ)} (hθ : ∀ x i, pd i φ x = θ x i)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (x : Fin n → ℝ) :
    eulerLagrange (Lag φ f) u x
      = Real.exp (φ x) * (lap u x + ∑ i, θ x i * pd i u x - f x) := by
  unfold eulerLagrange
  have e1 : fderiv ℝ (Lag φ f) (x, u x, fun j => pd j u x) (0, 1, 0)
      = Real.exp (φ x) * (- f x) := Lag_z hφ hf (jet u x)
  have e2 : ∀ i : Fin n, pd i (fun y => fderiv ℝ (Lag φ f) (y, u y, fun j => pd j u y)
      (0, 0, Pi.single i 1)) x
      = Real.exp (φ x) * (θ x i * (- pd i u x) + (- pd i (pd i u) x)) := by
    intro i
    have e3 : (fun y => fderiv ℝ (Lag φ f) (y, u y, fun j => pd j u y) (0, 0, Pi.single i 1))
        = fun y => Real.exp (φ y) * (- pd i u y) := by
      funext y
      exact Lag_p hφ hf (jet u y) i
    rw [e3, pd_exp_mul hφ (pd_smooth hu i), hθ]
  rw [e1]
  simp only [e2]
  unfold lap
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib,
    mul_sub]
  ring_nf

end OMA.P491243

open OMA.P491243 in
theorem OMA.solution : type_of% @OMA.S_mo_491243.main := by
  intro n θ f hf
  constructor
  · rintro ⟨L, μ, hL, hμ, hpos, H⟩
    refine ⟨fun x => Real.log (μ x), hμ.log (fun x => (hpos x).ne'), ?_⟩
    intro x i
    have h := ode_mu hL hμ H x i
    have h1 : HasFDerivAt μ (fderiv ℝ μ x) x := ((hμ.differentiable (by simp)) x).hasFDerivAt
    have h2 := h1.log (hpos x).ne'
    unfold pd at h ⊢
    rw [show fderiv ℝ (fun x => Real.log (μ x)) x = _ from h2.fderiv]
    simp only [smul_apply, smul_eq_mul]
    rw [h]
    have := (hpos x).ne'
    field_simp
  · rintro ⟨φ, hφ, hθ⟩
    exact ⟨Lag φ f, fun x => Real.exp (φ x), Lag_smooth hφ hf, Real.contDiff_exp.comp hφ,
      fun x => Real.exp_pos _, fun u hu x => suff_dir hφ hf hθ hu x⟩
