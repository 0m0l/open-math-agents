import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R1
import Mathlib

/-! Smooth periodic uniqueness without imposing a gauge on either pressure.
The energy estimates below adapt my proof for the other branch, where both
pressures were required to vanish at the origin.
Source: https://github.com/lefttosolve2/open-math-agents/pull/298700 (Deldor14).
-/

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry Filter Topology MeasureTheory
open scoped Laplacian RealInnerProductSpace
noncomputable section
namespace PeriodicUnique
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev P := Fin 3 → ℝ
abbrev e := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
abbrev K := Icc (0 : P) 1

lemma cube (F : Fin 3 → V → ℝ) (hf : ∀ i, ContDiff ℝ 1 (F i))
    (hp : ∀ i x, F i (x + e i) = F i x) :
    (∫ x in K, ∑ i, fderiv ℝ (F i) (L x) (e i)) = 0 := by
  let G := fun i x => F i (L x)
  let D := fun i x => (fderiv ℝ (F i) (L x)).comp L.toContinuousLinearMap
  have hd (x : P) (i : Fin 3) : HasFDerivAt (G i) (D i x) x :=
    (((hf i).differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp x L.hasFDerivAt
  have he (i : Fin 3) : L (Pi.single i (1 : ℝ)) = e i := by
    ext j; simp [L,e, eq_comm]
  have hi : Continuous (fun x => ∑ i, D i x (Pi.single i (1 : ℝ))) := by
    apply continuous_finsetSum
    intro i _
    exact ((hf i).continuous_fderiv one_ne_zero |>.comp L.continuous).clm_apply continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (0 : P) 1 (fun _ => zero_le_one) G D ∅ countable_empty
    (fun i => ((hf i).continuous.comp L.continuous).continuousOn)
    (fun x _ => hd x) (hi.continuousOn.integrableOn_Icc)
  have heq : (fun x => ∑ i, D i x (Pi.single i (1 : ℝ))) =
      fun x => ∑ i, fderiv ℝ (F i) (L x) (e i) := by
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he]
  rw [← heq, h]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  change F i (L (i.insertNth 1 x)) = F i (L (i.insertNth 0 x))
  have heq2 : (i.insertNth 1 x : P) = (i.insertNth 0 x : P) + Pi.single i 1 := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [Fin.succAbove_ne]
  rw [heq2, map_add, he, hp]

abbrev J (u : V → V) := fderiv ℝ u
def flux (u v : V → V) (p : V → ℝ) (i : Fin 3) (x : V) :=
  ⟪u x, J u x (e i)⟫ - ⟪e i,v x⟫ * ⟪u x,u x⟫ * (2:ℝ)⁻¹ - p x * ⟪e i,u x⟫

lemma pp (u : V → V) (hu : ContDiff ℝ ∞ u) (hp : IsOnePeriodic u)
    (x : V) (i : Fin 3) : J u (x + e i) = J u x := by
  have eq : (fun z => u (z + e i)) = u := funext fun z => by simpa [e] using hp z i
  have h := ((hu.differentiable (by simp) (x + e i)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (e i))
  change HasFDerivAt (fun z => u (z + e i)) _ x at h
  rw [eq] at h
  simpa [J] using h.fderiv.symm

set_option maxHeartbeats 900000 in
lemma dflux {u v : V → V} {p : V → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ContDiff ℝ ∞ p) (x : V) (i : Fin 3) :
    fderiv ℝ (flux u v p i) x (e i) =
    ⟪u x, fderiv ℝ (J u) x (e i) (e i)⟫ + ‖J u x (e i)‖ ^ 2 -
      ⟪e i,v x⟫ * ⟪u x, J u x (e i)⟫ - ⟪e i, J v x (e i)⟫ * (⟪u x,u x⟫ / 2) -
      ⟪e i,u x⟫ * fderiv ℝ p x (e i) - p x * ⟪e i,J u x (e i)⟫ := by
  have U := (hu.differentiable (by simp) x).hasFDerivAt
  have V' := (hv.differentiable (by simp) x).hasFDerivAt
  have P' := (hp.differentiable (by simp) x).hasFDerivAt
  have C := hasFDerivAt_const (𝕜 := ℝ) (e i) x
  have D := ((hu.fderiv_right (m := 1) (by norm_num; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).differentiable one_ne_zero x).hasFDerivAt
  have H := ((U.inner ℝ (D.clm_apply C)).fun_sub
    (((C.inner ℝ V').fun_mul (U.inner ℝ U)).mul_const (2:ℝ)⁻¹)).fun_sub (P'.fun_mul (C.inner ℝ U))
  unfold flux J
  rw [H.fderiv]
  simp [fderivInnerCLM_apply, real_inner_comm _ (u x)]
  ring

lemma repr (v : V) : ∑ i, ⟪e i, v⟫ • e i = v := by
  simpa only [OrthonormalBasis.repr_apply_apply] using e.sum_repr v

lemma divergence_eq (v : V → V) (x : V) :
    ∑ i, ⟪e i, J v x (e i)⟫ = ∇⬝ v x := by
  exact (LinearMap.trace_eq_sum_inner (J v x).toLinearMap e).symm
set_option maxHeartbeats 800000 in
lemma point {u v : V → V} {p : V → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ContDiff ℝ ∞ p) (x : V) (du : ∇⬝ u x = 0) (dv : ∇⬝ v x = 0) :
    ⟪u x, Δ u x - J u x (v x) - gradient p x⟫ ≤ ∑ i, fderiv ℝ (flux u v p i) x (e i) := by
  have h1 : (∑ i, ⟪e i,v x⟫ * ⟪u x,J u x (e i)⟫) = ⟪u x, J u x (v x)⟫ := by
    have z := congrArg (fun y => ⟪u x, J u x y⟫) (repr (v x))
    simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right] using z
  have h2 : (∑ i, ⟪e i,u x⟫ * fderiv ℝ p x (e i)) = ⟪u x, gradient p x⟫ := by
    rw [real_inner_comm, inner_gradient_left]
    conv => rhs; arg 2; rw [← repr (u x)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h3 : ⟪u x, Δ u x⟫ = ∑ i, ⟪u x, fderiv ℝ (J u) x (e i) (e i)⟫ := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u e, inner_sum]
    simp [J,iteratedFDeriv_two_apply]
  simp only [dflux hu hv hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, divergence_eq, du, dv, h1, h2, inner_sub_right, h3]
  have hn : 0 ≤ ∑ i, ‖J u x (e i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith
lemma flux0 {u v : V → V} {p : V → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ContDiff ℝ ∞ p) (pu : IsOnePeriodic u) (pv : IsOnePeriodic v) (pr : IsOnePeriodic p) :
    (∫ x in K, ∑ i, fderiv ℝ (flux u v p i) (L x) (e i)) = 0 ∧
    Continuous (fun x => ∑ i, fderiv ℝ (flux u v p i) (L x) (e i)) := by
  have hf (i : Fin 3) : ContDiff ℝ 1 (flux u v p i) := by
    have d : ContDiff ℝ ∞ (J u) := hu.fderiv_right (by simp)
    unfold flux
    suffices h : ContDiff ℝ ∞ (fun x => ⟪u x, J u x (e i)⟫ -
        ⟪e i,v x⟫ * ⟪u x,u x⟫ * (2:ℝ)⁻¹ - p x * ⟪e i,u x⟫) from h.of_le (by simp)
    exact ((hu.inner ℝ (d.clm_apply contDiff_const)).sub (((contDiff_const.inner ℝ hv).mul (hu.inner ℝ hu)).mul contDiff_const)).sub (hp.mul (contDiff_const.inner ℝ hu))
  constructor
  · apply cube _ hf
    intro i x
    unfold flux
    rw [pp _ hu pu]
    simp only [e, EuclideanSpace.basisFun_apply, pu x i, pv x i, pr x i]
  · apply continuous_finsetSum
    intro i _
    exact (((hf i).continuous_fderiv one_ne_zero).comp L.continuous).clm_apply continuous_const

-- Adapted from the spatial slice argument of the merged periodic
-- R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 reduction, allowing any start time.
variable {a b c : ℝ} {u v w : V → ℝ → V} {p q : V → ℝ → ℝ}

lemma spatial {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → ℝ → W}
    (h : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    ContDiff ℝ ∞ (f · t) := by
  rw [← contDiffOn_univ]
  exact h.comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
    (fun x _ => ⟨mem_univ _, ht⟩)

def clockD (u : V → ℝ → V) (x : V) (t : ℝ) :=
  fderiv ℝ (↿u) (x,t) (0,1)

lemma clock_has (h : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ico a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (x : V) : HasDerivAt (u x) (clockD u x t) t := by
  have hh : univ ×ˢ Ico a b ∈ 𝓝 (x,t) :=
    prod_mem_nhds univ_mem (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
  have hd := (h.differentiableOn (by simp)).differentiableAt hh
  exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
theorem hasFDerivAt_slice {a T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico a T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Ico a T) :
    HasFDerivAt (v · t)
      ((fderivWithin ℝ (↿v) (univ ×ˢ Ico a T) (x, t)).comp
        (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) x := by
  have hd : HasFDerivWithinAt (↿v) (fderivWithin ℝ (↿v) (univ ×ˢ Ico a T) (x, t))
      (univ ×ˢ Ico a T) (x, t) :=
    ((hv.differentiableOn (by simp)) (x, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have hg : HasFDerivAt (fun y : ℝ³ => (y, t)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) x :=
    hasFDerivAt_prodMk_left x t
  have hmaps : MapsTo (fun y : ℝ³ => (y, t)) univ (univ ×ˢ Ico a T) :=
    fun y _ => ⟨mem_univ y, ht⟩
  have := hd.comp x hg.hasFDerivWithinAt hmaps
  rw [hasFDerivWithinAt_univ] at this
  exact this

theorem continuousOn_fderiv_slice {a T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico a T)) :
    ContinuousOn (fun q : ℝ³ × ℝ => fderiv ℝ (v · q.2) q.1) (univ ×ˢ Ico a T) := by
  have hc := hv.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Ico a T))
    (by simp)
  have heq : EqOn (fun q : ℝ³ × ℝ => fderiv ℝ (v · q.2) q.1)
      (fun q => (fderivWithin ℝ (↿v) (univ ×ˢ Ico a T) q).comp
        (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) (univ ×ˢ Ico a T) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    exact (hasFDerivAt_slice hv ht).fderiv
  exact (hc.clm_comp continuousOn_const).congr heq

def energy (u : V → ℝ → V) (t : ℝ) := ∫ x in K, ‖u (L x) t‖ ^ 2
def rate (u : V → ℝ → V) (t : ℝ) (x : P) := 2 * ⟪u (L x) t,clockD u (L x) t⟫

lemma enCont (h : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ico a b))
    {d : ℝ} (hd : d ∈ Ico a b) : ContinuousOn (energy u) (Icc a d) := by
  have hc : Continuous (fun z : ℝ × P => u (L z.2) (projIcc a d hd.1 z.1)) := by
    refine h.continuousOn.comp_continuous
      ((L.continuous.comp continuous_snd).prodMk
       (continuous_subtype_val.comp ((continuous_projIcc (h := hd.1)).comp continuous_fst))) ?_
    intro z
    exact ⟨mem_univ _, (projIcc a d hd.1 z.1).2.1, (projIcc a d hd.1 z.1).2.2.trans_lt hd.2⟩
  have H := continuous_parametric_integral_of_continuous
    (f := fun t x => ‖u (L x) (projIcc a d hd.1 t)‖ ^ 2) (μ := volume)
    (by exact hc.norm.pow 2) (show IsCompact K from isCompact_Icc)
  refine H.continuousOn.congr ?_
  intro t ht
  simp only [energy,projIcc_of_mem hd.1 ht]

set_option maxHeartbeats 800000 in
lemma enDiff (h : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ico a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    IntegrableOn (rate u t) K ∧ HasDerivAt (energy u) (∫ x in K, rate u t x) t := by
  have hc : ContinuousOn (fun z : P × ℝ => rate u z.2 z.1) (univ ×ˢ Ioo a b) := by
    have H := h.mono (prod_mono (Subset.refl _) Ioo_subset_Ico_self)
    have D := H.continuousOn_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioo) (by simp)
    exact (continuousOn_const.mul (H.continuousOn.inner
      (D.clm_apply continuousOn_const))).comp
        ((L.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun z hz => ⟨mem_univ _, hz.2⟩)
  let l := (a+t)/2
  let r := (t+b)/2
  have hl : a < l ∧ l < t := by unfold l; constructor <;> linarith [ht.1]
  have hr : t < r ∧ r < b := by unfold r; constructor <;> linarith [ht.2]
  have hs : Icc l r ⊆ Ioo a b := Icc_subset_Ioo hl.1 hr.2
  obtain ⟨B,hB⟩ := ((show IsCompact K from isCompact_Icc).prod (isCompact_Icc (a := l) (b := r))).bddAbove_image
    (hc.norm.mono (prod_mono (subset_univ K) hs))
  have hi (s) (hS : s ∈ Ioo a b) : IntegrableOn (fun x => ‖u (L x) s‖ ^ 2) K :=
    (((spatial h (Ioo_subset_Ico_self hS)).continuous.comp L.continuous).norm.pow 2).continuousOn.integrableOn_Icc
  have hi' : Continuous (rate u t) := hc.comp_continuous
    (continuous_id.prodMk continuous_const) (fun x => ⟨mem_univ _, ht⟩)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (bound := fun _ => B) (F' := rate u)
    (F := fun s x => ‖u (L x) s‖ ^ 2) (Icc_mem_nhds hl.2 hr.1)
    ?_ (hi t ht) hi'.aestronglyMeasurable ?_ (integrableOn_const measure_Icc_lt_top.ne) ?_
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hS using (hi s hS).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet K from measurableSet_Icc)] with x hx
    exact fun s hS => hB ⟨(x,s),⟨hx,hS⟩,rfl⟩
  · filter_upwards with x
    intro s hS
    simpa [rate,real_inner_comm] using (clock_has h (hs hS) (L x)).norm_sq

lemma zero_en (hu : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ico a b))
    (h0 : ∀ x, u x a = 0) {d B : ℝ} (hd : d ∈ Ico a b)
    (h : ∀ t ∈ Ioo a d, (∫ x in K, rate u t x) ≤ B * energy u t) :
    energy u d = 0 := by
  let Z := fun t => Real.exp (-B * t) * energy u t
  have ha : AntitoneOn Z (Icc a d) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a d)
      (ContinuousOn.mul (by fun_prop) (enCont hu hd))
      (f' := fun t => Real.exp (-B*t)*(-B) * energy u t +
        Real.exp (-B*t) * ∫ x in K, rate u t x)
    · intro t ht
      rw [interior_Icc] at ht ⊢
      have hx := (enDiff hu (show t ∈ Ioo a b from ⟨ht.1,ht.2.trans hd.2⟩)).2
      simpa only [mul_one] using ((((hasDerivAt_id' t).const_mul (-B)).exp).mul hx).hasDerivWithinAt (s := Ioo a d)
    · intro t ht
      rw [interior_Icc] at ht
      linarith [mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos (-B*t)).le]
  have hz := ha (left_mem_Icc.mpr hd.1) (right_mem_Icc.mpr hd.1) hd.1
  have hza : energy u a = 0 := by simp [energy,h0]
  unfold Z at hz
  rw [hza,mul_zero] at hz
  exact le_antisymm (nonpos_of_mul_nonpos_right hz (Real.exp_pos _))
    (integral_nonneg (fun _ => sq_nonneg _))

lemma recover {f : V → V} (hf : Continuous f) (hp : IsOnePeriodic f)
    (hz : (∫ x in K, ‖f (L x)‖ ^ 2) = 0) (x : V) : f x = 0 := by
  have hc : Continuous (fun x => ‖f (L x)‖ ^ 2) := ((hf.comp L.continuous).norm.pow 2)
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => sq_nonneg _)) hc.continuousOn.integrableOn_Icc).mp hz
  have hi : (interior K).Nonempty := by
    refine ⟨fun _ => 1/2, mem_interior_iff_mem_nhds.mpr ?_⟩
    have H := isOpen_set_pi (Set.finite_univ (α := Fin 3))
      (fun i _ => (isOpen_Ioo : IsOpen (Ioo (0:ℝ) 1)))
    exact mem_of_superset (H.mem_nhds (fun i _ => by norm_num))
      (fun y hy => ⟨fun i => (hy i trivial).1.le,fun i => (hy i trivial).2.le⟩)
  have hs : K ⊆ closure (interior K) := by
    rw [(show Convex ℝ K from convex_Icc _ _).closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  have H := Measure.eqOn_of_ae_eq he hc.continuousOn continuousOn_const hs
  -- Use the coordinate fractional parts as in initial_bound in the parent reduction.
  let E := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  have per (i : Fin 3) : Function.Periodic f (E i) := fun z => hp z i
  let y := fun i : Fin 3 => Int.fract (x i)
  have hy : y ∈ K := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have hy' : L y = x - ⌊x 0⌋ • E 0 - ⌊x 1⌋ • E 1 - ⌊x 2⌋ • E 2 := by
    ext i
    fin_cases i <;> simp [y, E, L]
  have h : ‖f (L y)‖ ^ 2 = 0 := H hy
  rw [hy', (per 2).sub_zsmul_eq, (per 1).sub_zsmul_eq, (per 0).sub_zsmul_eq] at h
  simpa using h
def Flow (a b : ℝ) (v : V → ℝ → V) (p : V → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ Ico a b, derivWithin (v x ·) (Ici a) t + J (v · t) x (v x t) =
    Δ (v · t) x - gradient (p · t) x) ∧
  (∀ x, ∀ t ∈ Ico a b, ∇⬝ (v · t) x = 0) ∧
  ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico a b) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico a b) ∧
  (∀ t ∈ Ico a b, IsOnePeriodic (v · t)) ∧ ∀ t ∈ Ico a b, IsOnePeriodic (p · t)

lemma eqn (hv : Flow a b v p) {t : ℝ} (ht : t ∈ Ioo a b) (x : V) :
    deriv (v x) t + J (v · t) x (v x t) = Δ (v · t) x - gradient (p · t) x := by
  have H := hv.1 x t (Ioo_subset_Ico_self ht)
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at H

lemma subgrad {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V) :
    gradient (f - g) x = gradient f x - gradient g x := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_sub_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
    fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma subper {W : Type} [Sub W] {f g : V → W} (hf : IsOnePeriodic f) (hg : IsOnePeriodic g) :
    IsOnePeriodic (f-g) := by
  intro x i
  simp only [Pi.sub_apply,hf x i,hg x i]

lemma two {f : V → V} (hf : ContDiff ℝ ∞ f) (x : V) : ContDiffAt ℝ 2 f x :=
  (hf.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).contDiffAt

lemma subDiv {f g : V → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V)
    (df : ∇⬝ f x = 0) (dg : ∇⬝ g x = 0) : ∇⬝ (f-g) x = 0 := by
  rw [← divergence_eq] at *
  simp only [J, fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    sub_apply, inner_sub_right, Finset.sum_sub_distrib] at *
  rw [df,dg,sub_zero]

lemma subSmooth (ha : a ∈ Ico 0 b) (hv : Flow 0 b v p) (hw : Flow a c w q) :
    ContDiffOn ℝ ∞ (↿(v-w)) (univ ×ˢ Ico a (min b c)) :=
  (hv.2.2.1.mono (prod_mono (Subset.refl _) (Ico_subset_Ico ha.1 (min_le_left _ _)))).sub
    (hw.2.2.1.mono (prod_mono (Subset.refl _) (Ico_subset_Ico le_rfl (min_le_right _ _))))
set_option maxHeartbeats 1300000 in
lemma rateLe (ha : a ∈ Ico 0 b) (hv : Flow 0 b v p) (hw : Flow a c w q)
    {t B : ℝ} (ht : t ∈ Ioo a (min b c)) (z : P) (hB : ‖J (w · t) (L z)‖ ≤ B) :
    rate (v-w) t z ≤
      2 * (∑ i, fderiv ℝ (flux ((v · t) - (w · t)) (v · t) ((p · t) - (q · t)) i) (L z) (e i))
      + 2 * B * ‖(v-w) (L z) t‖^2 := by
  let x := L z
  have ht1 : t ∈ Ioo 0 b := ⟨ha.1.trans_lt ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht2 : t ∈ Ioo a c := ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have tv := Ioo_subset_Ico_self ht1
  have tw := Ioo_subset_Ico_self ht2
  have V1 := spatial hv.2.2.1 tv
  have V2 := spatial hw.2.2.1 tw
  have P1 := spatial hv.2.2.2.1 tv
  have P2 := spatial hw.2.2.2.1 tw
  let U := (v · t) - (w · t)
  let R := (p · t) - (q · t)
  have su : ContDiff ℝ ∞ U := V1.sub V2
  have sr : ContDiff ℝ ∞ R := P1.sub P2
  have du := subDiv V1 V2 x (hv.2.1 x t tv) (hw.2.1 x t tw)
  have h := point su V1 sr x du (hv.2.1 x t tv)
  have hD : clockD (v-w) x t = deriv (v x) t - deriv (w x) t := by
    have H := clock_has (subSmooth ha hv hw) ht x
    have h1 := clock_has hv.2.2.1 ht1 x
    have h2 := clock_has hw.2.2.1 ht2 x
    rw [h1.deriv,h2.deriv]
    exact H.unique (h1.sub h2)
  have he : Δ U x - J U x (v x t) - gradient R x =
      clockD (v-w) x t + J (w · t) x (U x) := by
    unfold U R J
    rw [hD,(two V1 x).laplacian_sub (two V2 x), subgrad P1 P2,
      fderiv_sub (V1.differentiable (by simp) x) (V2.differentiable (by simp) x),
      sub_apply, Pi.sub_apply, map_sub,
      eq_sub_of_add_eq (eqn hv ht1 x), eq_sub_of_add_eq (eqn hw ht2 x)]
    unfold J
    abel
  rw [he,inner_add_right] at h
  have hb : -⟪U x, J (w · t) x (U x)⟫ ≤ B * ‖U x‖^2 := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    calc
      _ ≤ ‖U x‖ * (B * ‖U x‖) := mul_le_mul_of_nonneg_left
        (((J (w · t) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  change 2 * ⟪U x, clockD (v-w) x t⟫ ≤
    2 * (∑ i, fderiv ℝ (flux U (v · t) R i) x (e i)) + 2 * B * ‖U x‖^2
  linarith
set_option maxHeartbeats 1100000 in
lemma rateInt (ha : a ∈ Ico 0 b) (hv : Flow 0 b v p) (hw : Flow a c w q)
    {t B : ℝ} (ht : t ∈ Ioo a (min b c)) (hB : ∀ z ∈ K, ‖J (w · t) (L z)‖ ≤ B) :
    (∫ x in K, rate (v-w) t x) ≤ 2 * B * energy (v-w) t := by
  have tv : t ∈ Ico 0 b := ⟨ha.1.trans ht.1.le,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have tw : t ∈ Ico a c := ⟨ht.1.le,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  let U := (v · t) - (w · t)
  let R := (p · t) - (q · t)
  have V1 := spatial hv.2.2.1 tv
  have su : ContDiff ℝ ∞ U := V1.sub (spatial hw.2.2.1 tw)
  have sr : ContDiff ℝ ∞ R := (spatial hv.2.2.2.1 tv).sub (spatial hw.2.2.2.1 tw)
  have pu := subper (hv.2.2.2.2.1 t tv) (hw.2.2.2.2.1 t tw)
  have pr := subper (hv.2.2.2.2.2 t tv) (hw.2.2.2.2.2 t tw)
  obtain ⟨hz,hc⟩ := flux0 su V1 sr pu (hv.2.2.2.2.1 t tv) pr
  let Z := fun x => ∑ i, fderiv ℝ (flux U (v · t) R i) (L x) (e i)
  have hi : IntegrableOn Z K := hc.continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun x => ‖U (L x)‖^2) K :=
    ((su.continuous.comp L.continuous).norm.pow 2).continuousOn.integrableOn_Icc
  calc
    _ ≤ ∫ x in K, 2 * Z x + 2 * B * ‖U (L x)‖ ^ 2 := by
      apply integral_mono_ae (enDiff (subSmooth ha hv hw) ht).1
        ((hi.const_mul 2).add (hj.const_mul (2 * B)))
      filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet K from measurableSet_Icc)] with x hx
      exact rateLe ha hv hw ht x (hB x hx)
    _ = _ := by
      rw [integral_add (hi.const_mul 2) (hj.const_mul (2 * B)), integral_const_mul,
        integral_const_mul, show (∫ x in K, Z x) = 0 from hz, mul_zero,zero_add]
      rfl
set_option maxHeartbeats 1500000 in
lemma vel (ha : a ∈ Ico 0 b) (hv : Flow 0 b v p) (hw : Flow a c w q)
    (ini : ∀ x, v x a = w x a) (d : ℝ) (hd : d ∈ Ico a (min b c)) (x : V) :
    v x d = w x d := by
  have hh := subSmooth ha hv hw
  have hc : ContinuousOn (fun z : P × ℝ => ‖J (w · z.2) (L z.1)‖) (K ×ˢ Icc a d) := by
    have hm : MapsTo (fun z : P × ℝ => (L z.1,z.2)) (K ×ˢ Icc a d) (univ ×ˢ Ico a c) :=
      fun z hz => ⟨mem_univ _, hz.2.1,hz.2.2.trans_lt (lt_of_lt_of_le hd.2 (min_le_right _ _))⟩
    have Hc : Continuous (fun z : P × ℝ => (L z.1,z.2)) :=
      (L.continuous.comp continuous_fst).prodMk continuous_snd
    exact ((continuousOn_fderiv_slice (v := w) hw.2.2.1).comp Hc.continuousOn hm).norm
  obtain ⟨B,hB⟩ := ((show IsCompact K from isCompact_Icc).prod isCompact_Icc).bddAbove_image hc
  have hz : energy (v-w) d = 0 := by
    apply zero_en hh (fun y => sub_eq_zero.mpr (ini y)) hd (B := 2*B)
    intro t ht
    apply rateInt ha hv hw ⟨ht.1,ht.2.trans hd.2⟩
    exact fun z hz => hB ⟨(z,t),⟨hz,ht.1.le,ht.2.le⟩,rfl⟩
  have tv : d ∈ Ico 0 b := ⟨ha.1.trans hd.1,lt_of_lt_of_le hd.2 (min_le_left _ _)⟩
  have tw : d ∈ Ico a c := ⟨hd.1,lt_of_lt_of_le hd.2 (min_le_right _ _)⟩
  exact sub_eq_zero.mp (recover (spatial hh hd).continuous
    (subper (hv.2.2.2.2.1 d tv) (hw.2.2.2.2.1 d tw)) hz x)
set_option maxHeartbeats 850000 in
lemma pressure (ha : a ∈ Ico 0 b) (hv : Flow 0 b v p) (hw : Flow a c w q)
    (ini : ∀ x, v x a = w x a) (x : V) {t : ℝ} (ht : t ∈ Ioo a (min b c)) :
    p x t - q x t = p 0 t - q 0 t := by
  have ht1 : t ∈ Ioo 0 b := ⟨ha.1.trans_lt ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht2 : t ∈ Ioo a c := ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have tv := Ioo_subset_Ico_self ht1
  have tw := Ioo_subset_Ico_self ht2
  have H := vel ha hv hw ini
  have he : (v · t) = (w · t) := funext (H t (Ioo_subset_Ico_self ht))
  have hg (y : V) : gradient (p · t) y = gradient (q · t) y := by
    have ht' : v y =ᶠ[𝓝 t] w y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using H r (Ioo_subset_Ico_self hr) y
    have h1 := eqn hv ht1 y
    rw [ht'.deriv_eq, he, H t (Ioo_subset_Ico_self ht) y, eqn hw ht2 y] at h1
    exact (sub_right_inj.mp h1).symm
  let R := (p · t) - (q · t)
  have hp := spatial hv.2.2.2.1 tv
  have hq := spatial hw.2.2.2.1 tw
  have hd : Differentiable ℝ R := (hp.sub hq).differentiable (by simp)
  have hzero (y : V) (_ : y ∈ (univ : Set V)) : fderivWithin ℝ R univ y = 0 := by
    rw [fderivWithin_univ]
    ext z
    rw [← inner_gradient_left, show gradient R y = 0 from (subgrad hp hq y).trans (sub_eq_zero.mpr (hg y))]
    simp
  have eq := convex_univ.is_const_of_fderivWithin_eq_zero hd.differentiableOn hzero
    (mem_univ x) (mem_univ (0 : V))
  exact eq

end PeriodicUnique
end

open PeriodicUnique

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R1.H3 := by
  intro u _ b c v w p q hv hw x t ht hb hc
  obtain ⟨ev,dv,iv,sv,sp,pv,pp⟩ := hv
  obtain ⟨ew,dw,iw,sw,sq,pw,pq⟩ := hw
  have V1 : Flow 0 b v p := ⟨ev,dv,sv,sp,pv,pp⟩
  have V2 : Flow 0 c w q := ⟨ew,dw,sw,sq,pw,pq⟩
  have h0 : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl, ht.trans_lt hb⟩
  have same (z : V) : v z 0 = w z 0 := (iv z).trans (iw z).symm
  have htime : t ∈ Ico 0 (min b c) := ⟨ht,lt_min hb hc⟩
  refine ⟨vel h0 V1 V2 same t htime x, ?_⟩
  let D := Ico 0 (min b c)
  have diff (z : V) : ContinuousOn (fun s => p z s - q z s) D := by
    exact (sp.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => ⟨mem_univ z,hr.1,lt_of_lt_of_le hr.2 (min_le_left _ _)⟩)).sub
      (sq.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => ⟨mem_univ z,hr.1,lt_of_lt_of_le hr.2 (min_le_right _ _)⟩))
  have hcl : D ⊆ closure (Ioo 0 (min b c)) := by
    rw [closure_Ioo (ht.trans_lt htime.2).ne]
    exact Ico_subset_Icc_self
  have H : EqOn (fun s => p x s - q x s) (fun s => p 0 s - q 0 s) (Ioo 0 (min b c)) :=
    fun _ hs => pressure h0 V1 V2 same x hs
  have he : p x t - q x t = p 0 t - q 0 t :=
    H.of_subset_closure (diff x) (diff 0) Ioo_subset_Ico_self hcl htime
  linear_combination he
