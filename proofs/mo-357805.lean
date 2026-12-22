import OMAStatements.S_mo_357805
open OMA.S_mo_357805 Filter Topology Set
open scoped ContDiff
noncomputable section
namespace OMA_Helpers
variable {n : ℕ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
def B (b : E n →ₗ[ℝ] E n →ₗ[ℝ] F) : E n →L[ℝ] E n →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

lemma bs {b : E n → E n →ₗ[ℝ] E n →ₗ[ℝ] F}
    (h : ∀ u v, ContDiff ℝ ∞ fun x => b x u v) :
    ContDiff ℝ ∞ fun x => B (b x) :=
  contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr (h u)

def flow (M : Spacetime n) (x : E n × E n) := (x.2, -M.Γ x.1 x.2 x.2)
lemma fs (M : Spacetime n) : ContDiff ℝ 1 (flow M) :=
  (contDiff_snd.prodMk ((((bs M.smoothΓ).comp contDiff_fst).clm_apply contDiff_snd).clm_apply
    contDiff_snd).neg).of_le (by simp)

lemma scale (M : Spacetime n) {p v q : E n} {t a : ℝ} (ha : 0 < a)
    (h : reaches M p v (a*t) q) : reaches M p (a • v) t q := by
  obtain ⟨g,V,hg,hv,hq,d⟩ := h
  refine ⟨fun s => g (a*s), fun s => a • V (a*s), by simpa, by simp [hv], hq, ?_⟩
  intro s hs
  obtain ⟨dg,dv⟩ := d (a*s) ⟨mul_nonneg ha.le hs.1, mul_le_mul_of_nonneg_left hs.2 ha.le⟩
  have da : HasDerivAt (fun z : ℝ => a*z) a s := by simpa using (hasDerivAt_id' s).const_mul a
  exact ⟨dg.scomp s da, by simp only [map_smul, LinearMap.smul_apply, ← smul_neg]; exact (dv.scomp s da).const_smul a⟩

lemma ns (M : Spacetime n) (p T v : E n) (a : ℝ) :
    normSq M p T (a • v) = a^2 * normSq M p T v := by
  simp [normSq, map_smul]
  ring

lemma pos (M : Spacetime n) (p T : E n) (ho : observer M p T)
    (v : E n) (hv : v ≠ 0) : 0 < normSq M p T v := by
  let a := -(M.g p (M.future p) v) / M.g p (M.future p) T
  have he : M.g p (M.future p) (v + a • T) = 0 := by
    simp [map_smul, a, div_mul_cancel₀ _ ho.2.ne]
  have hh : M.g p (v + a • T) (v + a • T) =
      M.g p v v + 2*a*M.g p T v - a^2 := by
    simp [map_smul, M.symmetric p v T, ho.1]
    ring
  unfold normSq
  by_cases h : v + a • T = 0
  · have ha : a ≠ 0 := fun e => hv (by simpa [e] using h)
    have ht := congrArg (M.g p T) h
    simp [map_smul, ho.1] at ht
    rw [h, map_zero] at hh
    nlinarith [sq_pos_of_ne_zero ha]
  · nlinarith [M.spatial p _ h he, sq_nonneg (a - M.g p T v), sq_nonneg (M.g p T v)]

lemma localGeo (M : Spacetime n) (p : E n) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E n, ‖v‖ ≤ r → ∃ q, reaches M p v 1 q := by
  obtain ⟨r,hr,t,ht,h⟩ := (fs M).contDiffAt (x := (p,0))
    |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  let a := t/2
  have ha : 0 < a := half_pos ht
  refine ⟨a*r, mul_pos ha hr, fun v hv => ?_⟩
  have he : (p,a⁻¹ • v) ∈ Metric.closedBall (p,(0 : E n)) r := by
    simp [Metric.mem_closedBall, Prod.dist_eq, hr.le, norm_smul, abs_of_pos ha,
      inv_mul_le_iff₀ ha, hv]
  obtain ⟨g,hg,d⟩ := h _ he
  suffices hh : reaches M p (a⁻¹ • v) (a*1) (g a).1 from
    ⟨_, by simpa [smul_smul, ha.ne'] using scale M ha hh⟩
  refine ⟨fun s => (g s).1, fun s => (g s).2, by simp [hg], by simp [hg], by simp, ?_⟩
  intro s hs
  have dd := d s ⟨by linarith [hs.1], by dsimp [a] at *; linarith [hs.2]⟩
  exact ⟨(ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt s dd,
    (ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt s dd⟩

lemma radius (M : Spacetime n) (p T : E n) (ho : observer M p T) :
    ∃ r : ℝ, 0 < r ∧ admissible M p T r := by
  obtain ⟨r,hr,h⟩ := localGeo M p
  have hc : Continuous (normSq M p T) := by
    change Continuous fun v => B (M.g p) v v + 2 * B (M.g p) T v ^ 2
    fun_prop
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0 : E n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hp := pos M p T ho w (by rintro rfl; simp at hw)
  refine ⟨r * Real.sqrt (normSq M p T w), by positivity, fun v hv => h v ?_⟩
  by_contra! hrv
  have hn := hr.trans hrv
  have hi := hm (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E n) 1 by
    rw [Metric.mem_sphere, dist_zero_right]; exact norm_smul_inv_norm (norm_pos_iff.mp hn))
  change normSq M p T w ≤ normSq M p T (‖v‖⁻¹ • v) at hi
  rw [ns, inv_pow, le_inv_mul_iff₀ (by positivity)] at hi
  rw [mul_pow, Real.sq_sqrt hp.le] at hv
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrv.le 2) hp.le).trans hi)) hv

lemma iffGeo (M : Spacetime n) (p T : E n) (ho : observer M p T) (r : ℝ) (hr : 0 < r) :
    admissible M p T r ↔ ∀ u, normSq M p T u = 1 → ∀ t : ℝ, 0 < t → t < r →
          ∃ q, reaches M p u t q := by
  constructor
  · intro h u hu t ht htr
    obtain ⟨q,hq⟩ := h (t • u) (by rw [ns,hu,mul_one]; nlinarith)
    rw [← inv_mul_cancel₀ ht.ne'] at hq
    exact ⟨q, by simpa [smul_smul,ht.ne'] using scale M (inv_pos.mpr ht) hq⟩
  intro h v hv
  by_cases e : v = 0
  · subst v
    exact ⟨p,fun _ => p,fun _ => 0,rfl,rfl,rfl,fun s _ =>
      ⟨hasDerivAt_const _ _,by simp; exact hasDerivAt_const _ _⟩⟩
  let t := Real.sqrt (normSq M p T v)
  have hp := pos M p T ho v e
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  have he : t^2 = normSq M p T v := Real.sq_sqrt hp.le
  obtain ⟨q,hq⟩ := h (t⁻¹ • v) (by rw [ns,inv_pow,he,inv_mul_cancel₀ hp.ne']) t ht (by nlinarith)
  exact ⟨q, by simpa [smul_smul,ht.ne'] using scale M (t := 1) ht (by simpa using hq : reaches M p (t⁻¹ • v) (t*1) q)⟩

lemma uniq (M : Spacetime n) (p v q r : E n) (a : reaches M p v 1 q) (b : reaches M p v 1 r) :
    q = r := by
  obtain ⟨g,V,hg,hv,hq,d⟩ := a
  obtain ⟨f,W,hf,hw,hr,e⟩ := b
  let G := fun t => (g t,V t)
  let F := fun t => (f t,W t)
  have dg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt G (flow M (G t)) t :=
    fun t ht => (d t ht).1.prodMk (d t ht).2
  have df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (flow M (F t)) t :=
    fun t ht => (e t ht).1.prodMk (e t ht).2
  have cg : ContinuousOn G (Icc 0 1) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  have cf : ContinuousOn F (Icc 0 1) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn cg).union (isCompact_Icc.image_of_continuousOn cf)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (fs M).locallyLipschitz.locallyLipschitzOn
  have he := ODE_solution_unique_of_mem_Icc_right (v := fun _ => flow M)
    (s := fun _ => G '' Icc 0 1 ∪ F '' Icc 0 1) (fun _ _ => hK)
    cg (fun t ht => (dg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    cf (fun t ht => (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) (by simp [F,G,hg,hf,hv,hw])
  exact hq.symm.trans ((congrArg Prod.fst (he (right_mem_Icc.mpr zero_le_one))).trans hr)

def cut (x : ℝ) := x * expNegInvGlue x
lemma cs : ContDiff ℝ ∞ cut := contDiff_id.mul expNegInvGlue.contDiff
lemma cb (x : ℝ) : x - cut x ≤ 1 ∧ deriv cut x < 1 := by
  by_cases hx : 0 < x
  · have hh : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [expNegInvGlue,not_le.mpr hy]
    have h := ((((hasDerivAt_id' x).inv hx.ne').neg).exp).congr_of_eventuallyEq hh
    have hd := ((hasDerivAt_id' x).mul h).deriv
    change deriv cut x = _ at hd
    rw [hd,cut,hh.eq_of_nhds]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x⁻¹)) hx.le, mul_inv_cancel₀ hx.ne']
    · simp only [Pi.neg_apply, Pi.inv_apply, Real.exp_neg]
      have hp := Real.add_one_lt_exp (inv_ne_zero hx.ne')
      field_simp
      field_simp at hp
      nlinarith
  · have h : deriv cut x = 0 := by
      rcases (not_lt.mp hx).eq_or_lt with he|hl
      · subst x
        have hd := ((hasDerivAt_id' (0:ℝ)).mul
          (((show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).differentiable (by simp)) 0).hasDerivAt).deriv
        change deriv cut 0 = _ at hd
        simpa [expNegInvGlue.zero_of_nonpos le_rfl] using hd
      · have he : cut =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [gt_mem_nhds hl] with y hy
          simp [cut,expNegInvGlue.zero_of_nonpos hy.le]
        rw [he.deriv_eq]; simp
    rw [h,cut,expNegInvGlue.zero_of_nonpos (not_lt.mp hx)]
    constructor <;> linarith

structure Change (n : ℕ) where
  f : E n → E n
  J : E n → E n →ₗ[ℝ] E n
  K : E n → E n →ₗ[ℝ] E n
  H : E n → E n →ₗ[ℝ] E n →ₗ[ℝ] E n
  sf : ContDiff ℝ ∞ f
  sj : ∀ v, ContDiff ℝ ∞ fun x => J x v
  sk : ∀ v, ContDiff ℝ ∞ fun x => K x v
  sh : ∀ v w, ContDiff ℝ ∞ fun x => H x v w
  jk : ∀ x v, J x (K x v) = v
  inj : ∀ x, Function.Injective (J x)
  df : ∀ x u, direction f x u = J x u
  dj : ∀ x u v, direction (fun y => J y v) x u = H x u v
  sy : ∀ x u v, H x u v = H x v u
  dh : ∀ x u v w, direction (fun y => H y v w) x u = direction (fun y => H y u w) x v

variable (C : Change n) (M : Spacetime n)
lemma sm {b : E n → E n →ₗ[ℝ] F} (h : ∀ u, ContDiff ℝ ∞ fun x => b x u) :
    ContDiff ℝ ∞ fun x => (b x).toContinuousLinearMap :=
  contDiff_clm_apply_iff.mpr h

def met (x : E n) : E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => M.g (C.f x) (C.J x u) (C.J x v))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
def con (x : E n) : E n →ₗ[ℝ] E n →ₗ[ℝ] E n :=
  LinearMap.mk₂ ℝ (fun u v => C.K x (C.H x u v + M.Γ (C.f x) (C.J x u) (C.J x v)))
    (by intros; simp; abel) (by intros; simp [smul_add]) (by intros; simp; abel)
    (by intros; simp [smul_add])
lemma scon (u v : E n) : ContDiff ℝ ∞ fun x => con C M x u v :=
  (sm C.sk).clm_apply ((C.sh u v).add ((((bs M.smoothΓ).comp C.sf).clm_apply
    (C.sj u)).clm_apply (C.sj v)))
lemma jc (x u v : E n) : C.J x (con C M x u v) =
    C.H x u v + M.Γ (C.f x) (C.J x u) (C.J x v) := C.jk _ _

lemma db {b : E n → E n →ₗ[ℝ] E n →ₗ[ℝ] F}
    (h : ∀ u v, ContDiff ℝ ∞ fun x => b x u v) (x u v w : E n) :
    direction (fun y => b (C.f y) (C.J y v) (C.J y w)) x u =
    direction (fun y => b y (C.J x v) (C.J x w)) (C.f x) (C.J x u) +
    b (C.f x) (C.H x u v) (C.J x w) + b (C.f x) (C.J x v) (C.H x u w) := by
  have D := ((bs h).differentiable (by simp) (C.f x)).hasFDerivAt
  have L := ((D.comp x (C.sf.differentiable (by simp) x).hasFDerivAt).clm_apply
    ((C.sj v).differentiable (by simp) x).hasFDerivAt).clm_apply
    ((C.sj w).differentiable (by simp) x).hasFDerivAt
  have R := (D.clm_apply (hasFDerivAt_const (C.J x v) (C.f x))).clm_apply
    (hasFDerivAt_const (C.J x w) (C.f x))
  rw [← C.dj, ← C.dj, ← C.df x u]
  unfold direction
  rw [show (fun y => b (C.f y) (C.J y v) (C.J y w)) =
    (fun y => B (b (C.f y)) (C.J y v) (C.J y w)) from rfl]
  simp only [Function.comp_def] at L
  rw [L.fderiv]
  have e : fderiv ℝ (fun y => b y (C.J x v) (C.J x w)) (C.f x) = _ := R.fderiv
  rw [e]
  simp [B]
  abel

def pull : Spacetime n where
  g := met C M
  smooth u v := (((bs M.smooth).comp C.sf).clm_apply (C.sj u)).clm_apply (C.sj v)
  symmetric x u v := M.symmetric _ _ _
  future x := C.K x (M.future (C.f x))
  regular := (sm C.sk).clm_apply (M.regular.comp C.sf)
  unitTime x := by
    change M.g _ (C.J x (C.K x _)) (C.J x (C.K x _)) = _
    rw [C.jk,M.unitTime]
  spatial x v hv h := by
    apply M.spatial (C.f x) (C.J x v) (fun e => hv (C.inj x (e.trans (map_zero _).symm)))
    change M.g _ (C.J x (C.K x _)) (C.J x v) = 0 at h
    rwa [C.jk] at h
  Γ := con C M
  smoothΓ := scon C M
  koszul x u v w := by
    simp only [met, LinearMap.mk₂_apply, jc, map_add, LinearMap.add_apply, db C M.smooth,
      C.sy x v u, C.sy x w u, C.sy x w v,
      M.symmetric (C.f x) (C.J x v) (C.H x u w),
      M.symmetric (C.f x) (C.J x u) (C.H x v w)]
    linarith [M.koszul (C.f x) (C.J x u) (C.J x v) (C.J x w)]

lemma djv {g : E n → E n} (hg : ContDiff ℝ ∞ g) (x u : E n) :
    direction (fun y => C.J y (g y)) x u =
    C.J x (direction g x u) + C.H x u (g x) := by
  have D := ((sm C.sj).differentiable (by simp) x).hasFDerivAt
  have L := D.clm_apply (hg.differentiable (by simp) x).hasFDerivAt
  have R := D.clm_apply (hasFDerivAt_const (g x) x)
  rw [← C.dj]
  unfold direction
  have l : fderiv ℝ (fun y => C.J y (g y)) x = _ := L.fderiv
  have r : fderiv ℝ (fun y => C.J y (g x)) x = _ := R.fderiv
  rw [l,r]
  simp

lemma dc (x u v w : E n) :
    C.J x (direction (fun y => con C M y v w) x u) =
    direction (fun y => C.H y v w) x u +
    (direction (fun y => M.Γ y (C.J x v) (C.J x w)) (C.f x) (C.J x u) +
    M.Γ (C.f x) (C.H x u v) (C.J x w) + M.Γ (C.f x) (C.J x v) (C.H x u w)) -
    C.H x u (con C M x v w) := by
  rw [← db C M.smoothΓ, eq_sub_iff_add_eq, ← djv C (scon C M v w)]
  simp only [jc,direction]
  erw [fderiv_fun_add ((C.sh v w).differentiable (by simp) x)
    (((((bs M.smoothΓ).comp C.sf).clm_apply (C.sj v)).clm_apply (C.sj w)).differentiable (by simp) x)]
  rfl

lemma fp (hf : flat M) : flat (pull C M) := by
  intro x u v w
  apply C.inj x
  change C.J x (direction (fun y => con C M y v w) x u -
    direction (fun y => con C M y u w) x v +
    con C M x u (con C M x v w) - con C M x v (con C M x u w)) = _
  rw [map_zero,map_sub,map_add,map_sub,dc,dc,jc,jc,jc,jc,C.sy x v u,C.dh x u v w]
  simp only [map_add]
  have h := hf (C.f x) (C.J x u) (C.J x v) (C.J x w)
  unfold curvature at h
  rw [← h]
  abel

lemma transmit {p v q : E n} (hp : C.f p = p) (hj : ∀ u, C.J p u = u)
    (a : reaches (pull C M) p v 1 q) : reaches M p v 1 (C.f q) := by
  obtain ⟨g,V,hg,hv,hq,d⟩ := a
  refine ⟨C.f ∘ g,fun s => C.J (g s) (V s), by simp [hg,hp], by simp [hg,hv,hj],
    by simp [hq], ?_⟩
  intro s hs
  obtain ⟨dg,dv⟩ := d s hs
  constructor
  · dsimp only
    rw [← C.df]
    exact (C.sf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s dg
  · have D := ((sm C.sj).differentiable (by simp) (g s)).hasFDerivAt
    have l := (D.comp_hasDerivAt s dg).clm_apply dv
    have R := D.clm_apply (hasFDerivAt_const (V s) (g s))
    have r : fderiv ℝ (fun y => C.J y (V s)) (g s) = _ := R.fderiv
    have e := C.dj (g s) (V s) (V s)
    unfold direction at e
    rw [r] at e
    simp at e
    change HasDerivAt _ (_ + C.J (g s) (-con C M (g s) (V s) (V s))) s at l
    rw [e,map_neg,jc,neg_add,← add_assoc,add_neg_cancel,zero_add] at l
    exact l

variable (p e : E n) (L : E n →L[ℝ] ℝ)
def z (x : E n) := L (x-p) - 1
lemma zs : ContDiff ℝ ∞ (z p L) :=
  (L.contDiff.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
lemma zd (x : E n) : HasFDerivAt (z p L) L x := by
  simpa only [ContinuousLinearMap.comp_id] using!
    (L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)).sub_const 1
lemma ds {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  contDiffOn_univ.mp ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_univ).mp hf.contDiffOn).2

def J0 (x : E n) : E n →ₗ[ℝ] E n :=
  LinearMap.id - L.toLinearMap.smulRight (deriv cut (z p L x) • e)
def K0 (x : E n) : E n →ₗ[ℝ] E n :=
  LinearMap.id + L.toLinearMap.smulRight
    ((deriv cut (z p L x) / (1 - deriv cut (z p L x))) • e)
def H0 (x : E n) : E n →ₗ[ℝ] E n →ₗ[ℝ] E n :=
  L.toLinearMap.smulRight (L.toLinearMap.smulRight (-(deriv (deriv cut) (z p L x)) • e))

lemma jki (h : L e = 1) (x v : E n) : J0 p e L x (K0 p e L x v) = v := by
  have hn := (sub_pos.mpr (cb (z p L x)).2).ne'
  simp [J0,K0,map_smul,h,smul_smul]
  rw [add_sub_assoc,sub_eq_zero.mpr (by congr 1; field_simp; ring),add_zero]

def squeeze (h : L e = 1) : Change n where
  f x := x - cut (z p L x) • e
  J := J0 p e L
  K := K0 p e L
  H := H0 p e L
  sf := contDiff_id.sub ((cs.comp (zs p L)).smul contDiff_const)
  sj v := contDiff_const.sub ((contDiff_const (c := L v)).smul (((ds cs).comp (zs p L)).smul (contDiff_const (c := e))))
  sk v := by
    have d := (ds cs).comp (zs p L)
    exact contDiff_const.add ((contDiff_const (c := L v)).smul ((d.div (contDiff_const.sub d)
      (fun x => (sub_pos.mpr (cb (z p L x)).2).ne')).smul (contDiff_const (c := e))))
  sh v w := (contDiff_const (c := L v)).smul ((contDiff_const (c := L w)).smul
    (((ds (ds cs)).comp (zs p L)).neg.smul (contDiff_const (c := e))))
  jk := jki p e L h
  inj x := LinearMap.injective_iff_surjective.mpr (fun v => ⟨_, jki p e L h x v⟩)
  df x u := by
    have D := ((cs.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x (zd p L x))
    have R := (hasFDerivAt_id (𝕜 := ℝ) x).sub (D.smul_const e)
    unfold direction
    erw [R.fderiv]
    simp [J0,smul_smul,mul_comm]
  dj x u v := by
    have D := (((ds cs).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x (zd p L x))
    have R := (hasFDerivAt_const v x).sub ((D.smul_const e).const_smul (L v))
    unfold direction
    erw [R.fderiv]
    simp [H0,smul_smul,mul_comm,mul_left_comm]
  sy x u v := by simp [H0,smul_comm (L u) (L v)]
  dh x u v w := by
    have D := (((ds (ds cs)).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x (zd p L x))
    have R := fun a : E n => ((D.neg.smul_const e).const_smul (L w)).const_smul (L a)
    unfold direction
    erw [(R v).fderiv,(R u).fderiv]
    simp [smul_smul,mul_comm,mul_left_comm]

lemma germ (hf : C.f =ᶠ[𝓝 p] id) :
    (∀ v, C.J p v = v) ∧ (pull C M).future p = M.future p ∧ sameData M (pull C M) p := by
  have hj : ∀ᶠ x in 𝓝 p, ∀ v, C.J x v = v := by
    filter_upwards [eventually_eventually_nhds.mpr hf] with x hx v
    rw [← C.df,direction,Filter.EventuallyEq.fderiv_eq (show C.f =ᶠ[𝓝 x] id from hx),fderiv_id]
    rfl
  have he : M.Γ =ᶠ[𝓝 p] (pull C M).Γ := by
    filter_upwards [hf,hj,eventually_eventually_nhds.mpr hj] with x hx j jn
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have d : C.H x u v = 0 := by
      have hh : (fun y => C.J y v) =ᶠ[𝓝 x] fun _ => v := jn.mono fun y hy => hy v
      rw [← C.dj,direction,hh.fderiv_eq,(hasFDerivAt_const v x (𝕜 := ℝ)).fderiv]; rfl
    change M.Γ x u v = con C M x u v
    apply C.inj x
    rw [jc,d,hx,j,j,j,zero_add]; rfl
  refine ⟨hj.self_of_nhds,?_,?_,?_⟩
  · change C.K p (M.future (C.f p)) = _
    apply C.inj p
    rw [C.jk,hf.eq_of_nhds,hj.self_of_nhds]; rfl
  · filter_upwards [hf,hj] with x hx j
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change M.g x u v = M.g (C.f x) (C.J x u) (C.J x v)
    rw [hx,j,j]; rfl
  · filter_upwards [he,eventually_eventually_nhds.mpr he] with x hx hn
    funext u v w
    have d (a b : E n) : (fun y => M.Γ y a b) =ᶠ[𝓝 x] fun y => (pull C M).Γ y a b :=
      hn.mono fun y hy => by dsimp; rw [hy]
    unfold curvature direction
    rw [(d v w).fderiv_eq,(d u w).fderiv_eq,hx]

lemma away (T : E n) (ho : observer M p T) (b : ℝ) (hb : 0 < b) :
    ∃ v q, normSq M p T v < b^2 ∧ reaches M p v 1 q ∧ q ≠ p := by
  obtain ⟨r,hr,h⟩ := radius M p T ho
  have hn : normSq M p T T = 1 := by unfold normSq; rw [ho.1]; norm_num
  let a := min r b / 2
  have ha : 0 < a := by unfold a; positivity
  have ar : a < r := by unfold a; linarith [min_le_left r b]
  have ab : a < b := by unfold a; linarith [min_le_right r b]
  obtain ⟨q,g,V,hg,hv,hq,d⟩ := (iffGeo M p T ho r hr).mp h T hn a ha ar
  have ex : ∃ t ∈ Icc 0 a, g t ≠ p := by
    by_contra! h0
    have D := (d 0 (left_mem_Icc.mpr ha.le)).1.hasDerivWithinAt (s := Icc 0 a)
    have E0 : HasDerivWithinAt (fun _ => p) (V 0) (Icc 0 a) 0 :=
      D.congr (fun t ht => (h0 t ht).symm) hg.symm
    have hu := (uniqueDiffOn_Icc ha) 0 (left_mem_Icc.mpr ha.le)
    have e0 := (E0.derivWithin hu).symm.trans
      ((hasDerivAt_const (0:ℝ) p).hasDerivWithinAt.derivWithin hu)
    rw [hv] at e0
    have := ho.1
    simp [e0] at this
  obtain ⟨t,ht,ne⟩ := ex
  have tp : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact ne hg)
  refine ⟨t • T,g t,?_,scale M tp ?_,ne⟩
  · rw [ns,hn,mul_one]; nlinarith [ht.2]
  · rw [mul_one]
    exact ⟨g,V,hg,hv,rfl,fun s hs => d s ⟨hs.1,hs.2.trans ht.2⟩⟩

lemma avoid (q : E n) (hq : q ≠ p) :
    ∃ C : Change n, C.f =ᶠ[𝓝 p] id ∧ ∀ x, C.f x ≠ q := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  let L : E n →L[ℝ] ℝ := (3 / (q i - p i)) • ContinuousLinearMap.proj i
  have hl : L (q-p) = 3 := by
    simp [L,div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
  let e := (3:ℝ)⁻¹ • (q-p)
  have he : L e = 1 := by simp [e,hl]
  refine ⟨squeeze p e L he,?_,?_⟩
  · have hz : z p L p < 0 := by simp [z]
    filter_upwards [(zs p L).continuous.continuousAt.eventually (gt_mem_nhds hz)] with x hx
    change x - cut (z p L x) • e = x
    simp [cut,expNegInvGlue.zero_of_nonpos (le_of_lt hx)]
  · intro x hx
    change x - cut (z p L x) • e = q at hx
    rw [← hx] at hl
    have h := (cb (z p L x)).1
    rw [map_sub,map_sub,map_smul,he,smul_eq_mul] at hl
    unfold z at *
    rw [map_sub] at *
    linarith

end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_357805.main := by
  intro n p T M ho
  refine ⟨radius M p T ho,iffGeo M p T ho,?_⟩
  intro bound hb hpos
  obtain ⟨v,q,hv,hq,hn⟩ := away M p T ho _ hpos
  obtain ⟨C,hf,havoid⟩ := avoid p q hn
  obtain ⟨hj,ht,hd⟩ := germ C M p hf
  have he := hd.1.eq_of_nhds
  have hobs : observer (pull C M) p T := by
    unfold observer
    rw [ht,← he]
    exact ho
  refine ⟨pull C M,hobs,hd,fp C M,?_⟩
  intro ha
  rw [hb _ hobs hd] at ha
  obtain ⟨r,hr⟩ := ha v (by unfold normSq; rw [← he]; exact hv)
  exact havoid r (uniq M p v _ _ (transmit C M hf.eq_of_nhds hj hr) hq)
