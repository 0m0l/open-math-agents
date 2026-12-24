import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R2
import Mathlib

/-! Forward uniqueness for smooth periodic Navier–Stokes solutions via the energy of their difference. -/

-- Credit: @longvvy

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry Filter Topology MeasureTheory
open scoped Laplacian RealInnerProductSpace

noncomputable section

namespace PeriodicUniqueness

private abbrev X := EuclideanSpace ℝ (Fin 3)
private abbrev Y := Fin 3 → ℝ
private abbrev V := X → ℝ → X
private abbrev P := X → ℝ → ℝ
private abbrev e (i : Fin 3) : X := EuclideanSpace.single i 1
private abbrev L : Y ≃L[ℝ] X := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

private abbrev cube (z : Y) := Icc (z - fun _ => (1/2 : ℝ)) (z + fun _ => (1/2 : ℝ))

/-- The flux through opposite faces of a translated unit cube cancels. -/
private theorem zero_flux (z : Y) (F : Fin 3 → X → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (F i)) (hp : ∀ i x, F i (x + e i) = F i x) :
    (∫ y in cube z, ∑ i, fderiv ℝ (F i) (L y) (e i)) = 0 := by
  let a : Y := z - fun _ => 1/2
  let b : Y := z + fun _ => 1/2
  have hab : a ≤ b := fun i => by change z i - 1/2 ≤ z i + 1/2; linarith
  let f := fun i => F i ∘ L
  let d := fun i (y : Y) => (fderiv ℝ (F i) (L y)).comp L.toContinuousLinearMap
  have hd (y : Y) (i : Fin 3) : HasFDerivAt (f i) (d i y) y :=
    (((hs i).differentiable (by simp) _).hasFDerivAt).comp y L.hasFDerivAt
  have hc : Continuous (fun y => ∑ i, d i y (Pi.single i 1)) :=
    continuous_finsetSum _ fun i _ =>
      (((hs i).continuous_fderiv (by simp)).comp L.continuous).clm_apply continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) a b hab f d ∅
    countable_empty (fun i => ((hs i).continuous.comp L.continuous).continuousOn)
    (fun y _ i => hd y i) (hc.continuousOn.integrableOn_compact isCompact_Icc)
  have hface (i : Fin 3) (y : Fin 2 → ℝ) :
      f i (i.insertNth (b i) y) = f i (i.insertNth (a i) y) := by
    have hxy : L (i.insertNth (b i) y) = L (i.insertNth (a i) y) + e i := by
      ext j
      change (i.insertNth (b i) y : Y) j = (i.insertNth (a i) y : Y) j + (e i) j
      by_cases hj : j = i
      · subst j
        simp [a, b, e]
        ring
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e, Fin.succAbove_ne]
    exact (congrArg (F i) hxy).trans (hp i _)
  have le (i : Fin 3) : L (Pi.single i 1) = e i := by
    ext j
    change (Pi.single i (1 : ℝ) : Y) j = (e i) j
    simp [Pi.single_apply, e]
  simp only [hface, sub_self, Finset.sum_const_zero] at h
  simpa only [d, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, le] using h

private abbrev B := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem expand (w : X) : (∑ i, ⟪e i, w⟫ • e i) = w := by
  simpa only [OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply] using
    B.sum_repr w

private theorem transport {u : X → X} {f : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f) (x : X) (hdiv : divergence u x = 0) :
    (∑ i, fderiv ℝ (fun y => f y * ⟪e i, u y⟫) x (e i)) = fderiv ℝ f x (u x) := by
  have htrace : (∑ i, ⟪e i, fderiv ℝ u x (e i)⟫) = 0 := by
    rw [divergence] at hdiv
    change LinearMap.trace ℝ X (fderiv ℝ u x).toLinearMap = 0 at hdiv
    rw [LinearMap.trace_eq_sum_inner _ B] at hdiv
    simpa only [B, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] using hdiv
  have h (i : Fin 3) :
      fderiv ℝ (fun y => f y * ⟪e i, u y⟫) x (e i) =
        f x * ⟪e i, fderiv ℝ u x (e i)⟫ + ⟪e i, u x⟫ * fderiv ℝ f x (e i) := by
    have hi := (hasFDerivAt_const (𝕜 := ℝ) (e i) x).inner ℝ
      ((hu.differentiable (by simp) x).hasFDerivAt)
    rw [((hf.differentiable (by simp) x).hasFDerivAt.fun_mul hi).fderiv]
    simp [fderivInnerCLM_apply]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htrace, mul_zero, zero_add]
  conv => rhs; rw [← expand (u x), map_sum]
  simp [map_smul]

private def flux (u w : X → X) (r : X → ℝ) (i : Fin 3) (x : X) : ℝ :=
  ⟪fderiv ℝ u x (e i), u x⟫ - ‖u x‖ ^ 2 / 2 * ⟪e i, w x⟫ - r x * ⟪e i, u x⟫

private theorem flux_smooth {u w : X → X} {r : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hr : ContDiff ℝ ∞ r)
    (i : Fin 3) : ContDiff ℝ ∞ (flux u w r i) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact ((((hd.clm_apply contDiff_const).inner ℝ hu).sub
    (((hu.norm_sq ℝ).div_const _).mul (contDiff_const.inner ℝ hw))).sub
    (hr.mul (contDiff_const.inner ℝ hu)))

private theorem flux_per {u w : X → X} {r : X → ℝ}
    (hu : IsOnePeriodic u) (hw : IsOnePeriodic w) (hr : IsOnePeriodic r)
    (i : Fin 3) (x : X) : flux u w r i (x + e i) = flux u w r i x := by
  have h : (fun y => u (y + e i)) = u := funext fun y => hu y i
  unfold flux
  rw [← fderiv_comp_add_right, h, hu x i, hw x i, hr x i]

private theorem diffusion {u : X → X} (hu : ContDiff ℝ ∞ u) (x : X) :
    (∑ i, fderiv ℝ (fun y => ⟪fderiv ℝ u y (e i), u y⟫) x (e i)) =
      ⟪Δ u x, u x⟫ + ∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u B]
  simp only [sum_inner, ← Finset.sum_add_distrib, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, B, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := ((hd.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (e i) x)).inner ℝ ((hu.differentiable (by simp) x).hasFDerivAt)
  rw [hi.fderiv]
  simp [fderivInnerCLM_apply, add_comm, e]

/-- The divergence of the energy flux includes the nonnegative dissipation. -/
private theorem balance {u w : X → X} {r : X → ℝ} (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (hr : ContDiff ℝ ∞ r) (x : X)
    (du : divergence u x = 0) (dw : divergence w x = 0) :
    (∑ i, fderiv ℝ (flux u w r i) x (e i)) =
      ⟪Δ u x, u x⟫ + (∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) -
      ⟪fderiv ℝ u x (w x), u x⟫ - fderiv ℝ r x (u x) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have he : ContDiff ℝ ∞ (fun y => ‖u y‖ ^ 2 / 2) := (hu.norm_sq ℝ).div_const _
  have hE : fderiv ℝ (fun y => ‖u y‖ ^ 2 / 2) x (w x) = ⟪fderiv ℝ u x (w x), u x⟫ := by
    simp only [div_eq_mul_inv]
    rw [((hu.differentiable (by simp) x).hasFDerivAt.norm_sq.fun_mul
      (hasFDerivAt_const (𝕜 := ℝ) (2 : ℝ)⁻¹ x)).fderiv]
    simp [real_inner_comm (u x), two_smul]
    ring
  rw [← hE, ← transport hw he x dw, ← transport hu hr x du, ← diffusion hu x,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : ContDiff ℝ ∞ (fun y => ⟪fderiv ℝ u y (e i), u y⟫) :=
    (hd.clm_apply contDiff_const).inner ℝ hu
  have h₂ : ContDiff ℝ ∞ (fun y => ‖u y‖ ^ 2 / 2 * ⟪e i, w y⟫) :=
    he.mul (contDiff_const.inner ℝ hw)
  have h₃ : ContDiff ℝ ∞ (fun y => r y * ⟪e i, u y⟫) :=
    hr.mul (contDiff_const.inner ℝ hu)
  have d₁ := h₁.differentiable (by simp) x
  have d₂ := h₂.differentiable (by simp) x
  have d₃ := h₃.differentiable (by simp) x
  unfold flux
  rw [fderiv_fun_sub (d₁.fun_sub d₂) d₃, fderiv_fun_sub d₁ d₂]
  rfl

private theorem estimate {v w : X → X} {p q : X → ℝ} (x A : X) (M : ℝ)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (dv : divergence v x = 0) (dw : divergence w x = 0)
    (hA : A = (Δ v x - gradient p x - fderiv ℝ v x (v x)) -
      (Δ w x - gradient q x - fderiv ℝ w x (w x)))
    (hb : ‖fderiv ℝ v x (v x - w x)‖ ≤ M * ‖v x - w x‖) :
    ⟪v x - w x, A⟫ ≤
      (∑ i, fderiv ℝ (flux (v - w) w (p - q) i) x (e i)) + M * ‖v x - w x‖ ^ 2 := by
  have hdf := fderiv_sub (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)
  have du : divergence (v - w) x = 0 := by
    unfold divergence at *
    rw [hdf]
    change LinearMap.trace ℝ X ((fderiv ℝ v x).toLinearMap - (fderiv ℝ w x).toLinearMap) = 0
    rw [map_sub, dv, dw, sub_self]
  have ht : (2 : ℕ∞ω) ≤ ∞ := by
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hΔ := (hv.contDiffAt (x := x) |>.of_le ht).laplacian_sub (hw.contDiffAt.of_le ht)
  have hnonneg : 0 ≤ ∑ i, ‖fderiv ℝ (v - w) x (e i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk : -⟪fderiv ℝ v x (v x - w x), v x - w x⟫ ≤ M * ‖v x - w x‖ ^ 2 := by
    calc
      _ ≤ |⟪fderiv ℝ v x (v x - w x), v x - w x⟫| := neg_le_abs _
      _ ≤ _ := (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring))
  rw [balance (u := v - w) (r := p - q) (hv.sub hw) hw (hp.sub hq) x du dw, hΔ, Pi.sub_apply,
    fderiv_sub (hp.differentiable (by simp) x) (hq.differentiable (by simp) x),
    hA]
  conv => lhs; rw [real_inner_comm]
  rw [hdf] at hnonneg ⊢
  rw [map_sub] at hk
  simp only [sub_apply, inner_sub_left, inner_gradient_left] at hk hnonneg ⊢
  linarith

private theorem slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → ℝ → E} {D : Set ℝ} (hu : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ D))
    {t : ℝ} (ht : t ∈ D) : ContDiff ℝ ∞ (u · t) :=
  hu.comp_contDiff (f := fun x => (x,t)) (contDiff_id.prodMk contDiff_const)
    (fun _ => ⟨mem_univ _, ht⟩)

private abbrev slab (a T : ℝ) : Set (X × ℝ) := univ ×ˢ Icc a T

private def jet (u : V) (a T : ℝ) := fderivWithin ℝ (↿u) (slab a T)

private theorem jet_cont {a T : ℝ} (ha : a < T) {u : V}
    (hu : ContDiffOn ℝ ∞ (↿u) (slab a T)) : ContinuousOn (jet u a T) (slab a T) :=
  hu.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc ha)) (by simp)

private theorem jet_has {a T t : ℝ} {u : V} (hu : ContDiffOn ℝ ∞ (↿u) (slab a T))
    (ht : t ∈ Ioo a T) (x : X) : HasFDerivAt (↿u) (jet u a T (x, t)) (x, t) := by
  have hn : slab a T ∈ 𝓝 (x,t) := prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)
  exact (hu.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).hasFDerivWithinAt.hasFDerivAt hn

private theorem spatial_bound {a T : ℝ} (ha : a < T) {v : V}
    (hv : ContDiffOn ℝ ∞ (↿v) (slab a T)) (z : Y) :
    ∃ M : ℝ, ∀ t ∈ Ioo a T, ∀ y ∈ cube z, ∀ h : X,
      ‖fderiv ℝ (v · t) (L y) h‖ ≤ M * ‖h‖ := by
  have hc : IsCompact ((L '' cube z) ×ˢ Icc a T) :=
    (isCompact_Icc.image L.continuous).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn
    ((jet_cont ha hv).mono (fun _ hx => ⟨mem_univ _, hx.2⟩))
  refine ⟨M, fun t ht y hy h => ?_⟩
  have he : fderiv ℝ (v · t) (L y) =
      (jet v a T (L y,t)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
    ((jet_has (u := v) hv ht (L y)).comp (g := ↿v) (L y) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (L y) t)).fderiv
  rw [he]
  change ‖jet v a T (L y,t) (h,0)‖ ≤ _
  apply ((jet v a T (L y,t)).le_opNorm (h,0)).trans
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (hM _ ⟨⟨y,hy,rfl⟩, ht.1.le, ht.2.le⟩) (norm_nonneg _)

private def rate (u : V) (a T t : ℝ) (y : Y) : ℝ :=
  2 * ⟪u (L y) t, jet u a T (L y,t) (0,1)⟫

private def energy (u : V) (z : Y) (t : ℝ) : ℝ :=
  ∫ y in cube z, ‖u (L y) t‖ ^ 2

/-- Integrate a continuous family over a fixed compact cube. -/
private theorem int_cont {a T : ℝ} {g : ℝ → Y → ℝ} (z : Y)
    (hg : ContinuousOn (fun p : Y × ℝ => g p.2 p.1) (cube z ×ˢ Icc a T)) :
    ContinuousOn (fun t => ∫ y in cube z, g t y) (Icc a T) := by
  have hk : IsCompact (cube z) := isCompact_Icc
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hg
  refine continuousOn_of_dominated (bound := fun _ => C) (fun t ht => ?_)
    (fun t ht => ae_restrict_of_forall_mem measurableSet_Icc fun y hy => hC (y,t) ⟨hy,ht⟩)
    (integrableOn_const hk.measure_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Icc ?_)
  · have h : ContinuousOn (g t) (cube z) :=
      hg.comp (f := fun y => (y,t)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ hy => ⟨hy,ht⟩)
    exact (h.integrableOn_compact hk).aestronglyMeasurable
  · intro y hy
    exact hg.comp (f := fun t => (y,t)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hy,ht⟩)

private theorem energy_cont {a T : ℝ} {u : V}
    (hu : ContDiffOn ℝ ∞ (↿u) (slab a T)) (z : Y) :
    ContinuousOn (energy u z) (Icc a T) := by
  apply int_cont (g := fun t y => ‖u (L y) t‖ ^ 2)
  exact ((hu.continuousOn.comp (f := fun p : Y × ℝ => (L p.1, p.2))
    ((L.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ h => ⟨mem_univ _, h.2⟩)).norm).pow 2

private theorem energy_deriv {a T t : ℝ} {u : V}
    (hu : ContDiffOn ℝ ∞ (↿u) (slab a T)) (z : Y) (ht : t ∈ Ioo a T) :
    IntegrableOn (rate u a T t) (cube z) ∧
    HasDerivAt (energy u z) (∫ y in cube z, rate u a T t y) t := by
  have hk : IsCompact (cube z) := isCompact_Icc
  have hc : ContinuousOn (fun p : Y × ℝ => rate u a T p.2 p.1) (cube z ×ˢ Icc a T) := by
    have h : ContinuousOn (fun p : X × ℝ => 2 * ⟪u p.1 p.2, jet u a T p (0,1)⟫)
        (slab a T) := continuousOn_const.mul (hu.continuousOn.inner (𝕜 := ℝ)
      ((jet_cont (ht.1.trans ht.2) hu).clm_apply continuousOn_const))
    exact h.comp (f := fun p : Y × ℝ => (L p.1,p.2))
      ((L.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ h => ⟨mem_univ _,h.2⟩)
  have hr : ContinuousOn (rate u a T t) (cube z) :=
    hc.comp (f := fun y => (y,t)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ hy => ⟨hy, ht.1.le, ht.2.le⟩)
  have he (s : ℝ) (hs : s ∈ Ioo a T) :
      IntegrableOn (fun y => ‖u (L y) s‖ ^ 2) (cube z) :=
    ((((slice hu ⟨hs.1.le, hs.2.le⟩).continuous.comp L.continuous).norm.pow 2).continuousOn
      ).integrableOn_compact hk
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hn := Ioo_mem_nhds ht.1 ht.2
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (cube z)) (F := fun s y => ‖u (L y) s‖ ^ 2)
    (F' := rate u a T) (bound := fun _ => C) hn
    (eventually_of_mem hn fun s hs => (he s hs).aestronglyMeasurable)
    (he t ht) (hr.integrableOn_compact hk).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy s hs =>
      hC (y,s) ⟨hy,hs.1.le,hs.2.le⟩)
    (integrableOn_const hk.measure_lt_top.ne) (Eventually.of_forall fun y s hs => ?_)
  exact ((jet_has hu hs (L y)).comp s (hasFDerivAt_prodMk_right (𝕜 := ℝ) (L y) s)).hasDerivAt.norm_sq

private theorem zero_of_growth {E : ℝ → ℝ} {M a T : ℝ} (ha : a < T)
    (hc : ContinuousOn E (Icc a T)) (h0 : E a = 0) (hn : 0 ≤ E T)
    (hd : ∀ t ∈ Ioo a T, ∃ r, HasDerivAt E r t ∧ r ≤ M * E t) : E T = 0 := by
  let g := fun s => Real.exp (-M * s) * E s
  have hg : ContinuousOn g (Icc a T) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hc
  have h (t : ℝ) (ht : t ∈ interior (Icc a T)) : DifferentiableAt ℝ g t ∧ deriv g t ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨r,hr,hle⟩ := hd t ht
    have hder : HasDerivAt g (Real.exp (-M*t) * (r - M * E t)) t := by
      have hD := ((hasDerivAt_id' t).const_mul (-M)).exp.mul hr
      rw [show Real.exp (-M*t) * (r - M * E t) =
          Real.exp (-M*t) * (-M * 1) * E t + Real.exp (-M*t) * r by ring]
      exact hD
    exact ⟨hder.differentiableAt, hder.deriv.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle))⟩
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a T) hg
    (fun t ht => (h t ht).1.differentiableWithinAt) (fun t ht => (h t ht).2)
  have hle := hanti (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha.le
  simp only [g, h0, mul_zero] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) hn

private theorem center_zero {z : Y} {f : Y → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (h : (∫ y in cube z, f y) = 0) : f z = 0 := by
  have hsub : Metric.ball z (1/2) ⊆ cube z := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hh (i : Fin 3) : |y i - z i| ≤ 1/2 := by
      simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mp
        hy.le i
    exact ⟨fun i => by change z i - 1/2 ≤ y i; linarith [(abs_le.mp (hh i)).1],
      fun i => by change y i ≤ z i + 1/2; linarith [(abs_le.mp (hh i)).2]⟩
  have hae : f =ᵐ[volume.restrict (cube z)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn)
      (hc.continuousOn.integrableOn_compact isCompact_Icc)).mp h
  have he : f =ᵐ[volume.restrict (Metric.ball z (1/2))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  exact Measure.eqOn_of_ae_eq he hc.continuousOn continuous_const.continuousOn
    (by rw [Metric.isOpen_ball.interior_eq]; exact subset_closure)
    (Metric.mem_ball_self (by norm_num))

private theorem integrated {u w : X → X} {r : X → ℝ} {z : Y} {M : ℝ} {g : Y → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hr : ContDiff ℝ ∞ r)
    (pu : IsOnePeriodic u) (pw : IsOnePeriodic w) (pr : IsOnePeriodic r)
    (hg : IntegrableOn g (cube z))
    (h : ∀ y ∈ cube z, g y ≤ 2 * ((∑ i, fderiv ℝ (flux u w r i) (L y) (e i)) +
      M * ‖u (L y)‖ ^ 2)) :
    (∫ y in cube z, g y) ≤ 2 * M * ∫ y in cube z, ‖u (L y)‖ ^ 2 := by
  let F := flux u w r
  let d := fun y : Y => ∑ i, fderiv ℝ (F i) (L y) (e i)
  have hd : Continuous d := continuous_finsetSum _ fun i _ =>
    (((flux_smooth hu hw hr i).continuous_fderiv (by simp)).comp L.continuous).clm_apply
      continuous_const
  have hdi : IntegrableOn d (cube z) := hd.continuousOn.integrableOn_compact isCompact_Icc
  have hei : IntegrableOn (fun y => M * ‖u (L y)‖ ^ 2) (cube z) :=
    (continuous_const.mul ((hu.continuous.comp L.continuous).norm.pow 2)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hzero : (∫ y in cube z, d y) = 0 :=
    zero_flux z F (flux_smooth hu hw hr) (flux_per pu pw pr)
  calc
    _ ≤ ∫ y in cube z, 2 * (d y + M * ‖u (L y)‖ ^ 2) :=
      setIntegral_mono_on hg
        (ContinuousOn.integrableOn_compact isCompact_Icc
          (continuous_const.mul (hd.add (continuous_const.mul
            ((hu.continuous.comp L.continuous).norm.pow 2)))).continuousOn)
        measurableSet_Icc h
    _ = _ := by
      rw [integral_const_mul, integral_add hdi hei, hzero, zero_add, integral_const_mul, mul_assoc]

private def Flow (a b : ℝ) (v : V) (p : P) : Prop :=
  (∀ x, ∀ t ∈ Ico a b, derivWithin (v x) (Ici a) t + fderiv ℝ (v · t) x (v x t) =
    Δ (v · t) x - gradient (p · t) x) ∧
  (∀ x, ∀ t ∈ Ico a b, divergence (v · t) x = 0) ∧
  ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico a b) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico a b) ∧
  (∀ t ∈ Ico a b, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico a b, IsOnePeriodic (p · t)) ∧
  ∀ t ∈ Ico a b, p 0 t = 0

private theorem Flow.dt {a b t : ℝ} {v : V} {p : P}
    (h : Flow a b v p) (ht : t ∈ Ioo a b) (x : X) :
    HasDerivAt (v x) (Δ (v · t) x - gradient (p · t) x -
      fderiv ℝ (v · t) x (v x t)) t := by
  have hn : univ ×ˢ Ico a b ∈ 𝓝 (x,t) := prod_mem_nhds univ_mem (Ico_mem_nhds ht.1 ht.2)
  have hd := (h.2.2.1.differentiableOn (by simp) (x,t) (mem_of_mem_nhds hn)).differentiableAt hn
  have hdx : DifferentiableAt ℝ (v x) t :=
    hd.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).differentiableAt
  have hEq := h.1 x t ⟨ht.1.le,ht.2⟩
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at hEq
  rw [← hEq, add_sub_cancel_right]
  exact hdx.hasDerivAt

/-- The integrated differential inequality for the velocity difference. -/
private theorem velocity {a b c : ℝ} {v w : V} {p q : P}
    (ha : 0 ≤ a) (hv : Flow 0 b v p) (hw : Flow a c w q)
    (hi : ∀ x, v x a = w x a) (T : ℝ) (hT : T ∈ Ico a (min b c)) (x : X) :
    v x T = w x T := by
  rcases hT.1.eq_or_lt with rfl | haT
  · exact hi x
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hT.2
  let u : V := fun y s => v y s - w y s
  let z := L.symm x
  have hv' : ContDiffOn ℝ ∞ (↿v) (slab a T) :=
    hv.2.2.1.mono fun _ h => ⟨h.1,ha.trans h.2.1,h.2.2.trans_lt hb⟩
  have hw' : ContDiffOn ℝ ∞ (↿w) (slab a T) :=
    hw.2.2.1.mono fun _ h => ⟨h.1,h.2.1,h.2.2.trans_lt hc⟩
  have hu : ContDiffOn ℝ ∞ (↿u) (slab a T) := hv'.sub hw'
  obtain ⟨M,hM⟩ := spatial_bound haT hv' z
  have hzero : energy u z T = 0 := by
    apply zero_of_growth (M := 2 * M) haT (energy_cont hu z)
    · simp [energy, u, hi]
    · exact integral_nonneg fun _ => sq_nonneg _
    intro t ht
    have htv : t ∈ Ioo 0 b := ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
    have htw : t ∈ Ioo a c := ⟨ht.1, ht.2.trans hc⟩
    have tv : t ∈ Ico 0 b := ⟨htv.1.le,htv.2⟩
    have tw : t ∈ Ico a c := ⟨htw.1.le,htw.2⟩
    obtain ⟨hg,hder⟩ := energy_deriv hu z ht
    refine ⟨_, hder, ?_⟩
    have pu : IsOnePeriodic ((v · t) - (w · t)) := fun y i => by
      simp only [Pi.sub_apply, hv.2.2.2.2.1 t tv y i, hw.2.2.2.2.1 t tw y i]
    have pr : IsOnePeriodic ((p · t) - (q · t)) := fun y i => by
      simp only [Pi.sub_apply, hv.2.2.2.2.2.1 t tv y i, hw.2.2.2.2.2.1 t tw y i]
    refine integrated (M := M) (u := (v · t) - (w · t)) (w := (w · t))
      (r := (p · t) - (q · t)) (slice hu ⟨ht.1.le,ht.2.le⟩) (slice hw.2.2.1 tw)
      ((slice hv.2.2.2.1 tv).sub (slice hw.2.2.2.1 tw))
      pu (hw.2.2.2.2.1 t tw) pr hg ?_
    intro y hy
    have hjet : HasDerivAt (u (L y)) (jet u a T (L y,t) (0,1)) t :=
      ((jet_has hu ht (L y)).comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) (L y) t)).hasDerivAt
    exact mul_le_mul_of_nonneg_left (estimate (v := (v · t)) (w := (w · t))
      (p := (p · t)) (q := (q · t)) (L y) _ M
      (slice hv.2.2.1 tv) (slice hw.2.2.1 tw) (slice hv.2.2.2.1 tv) (slice hw.2.2.2.1 tw)
      (hv.2.1 _ t tv) (hw.2.1 _ t tw)
      (hjet.unique ((hv.dt htv (L y)).sub (hw.dt htw (L y)))) (hM t ht y hy _)) (by norm_num)
  have hcent := center_zero (z := z) (f := fun y => ‖u (L y) T‖ ^ 2)
    (((slice hu (right_mem_Icc.mpr haT.le)).continuous.comp L.continuous).norm.pow 2)
    (fun _ => sq_nonneg _) hzero
  simpa [z, u, sub_eq_zero] using hcent

/-- Compare the forward derivatives even at the restart time. -/
private theorem pressure {a b c : ℝ} {v w : V} {p q : P}
    (ha : 0 ≤ a) (hv : Flow 0 b v p) (hw : Flow a c w q)
    (he : ∀ t ∈ Ico a (min b c), ∀ x, v x t = w x t)
    (t : ℝ) (ht : t ∈ Ico a (min b c)) (x : X) : p x t = q x t := by
  have tv : t ∈ Ico 0 b := ⟨ha.trans ht.1, (lt_min_iff.mp ht.2).1⟩
  have tw : t ∈ Ico a c := ⟨ht.1, (lt_min_iff.mp ht.2).2⟩
  have eq : (v · t) = (w · t) := funext (he t ht)
  have gr (y : X) : gradient (p · t) y = gradient (q · t) y := by
    have hn : Ico a (min b c) ∈ 𝓝[Ici a] t :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2))
    have hev : v y =ᶠ[𝓝[Ici a] t] w y := eventually_of_mem hn fun s hs => he s hs y
    have hd : derivWithin (v y) (Ici 0) t = derivWithin (v y) (Ici a) t := by
      rcases ha.eq_or_lt with rfl | h
      · rfl
      have ht' : t ∈ Ioo 0 b := ⟨h.trans_le ht.1,tv.2⟩
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht'.1),
        (hv.dt ht' y).differentiableAt.derivWithin (uniqueDiffOn_Ici a t ht.1)]
    have h1 := hv.1 y t tv
    rw [hd, hev.derivWithin_eq (he t ht y), eq, he t ht y, hw.1 y t tw] at h1
    exact (sub_right_inj.mp h1).symm
  have dp := (slice hv.2.2.2.1 tv).differentiable (by simp)
  have dq := (slice hw.2.2.2.1 tw).differentiable (by simp)
  have hz : ∀ y, fderiv ℝ ((p · t) - (q · t)) y = 0 := by
    intro y
    rw [fderiv_sub (dp y) (dq y), sub_eq_zero]
    ext v
    rw [← inner_gradient_left, ← inner_gradient_left, gr]
  have h := is_const_of_fderiv_eq_zero (dp.sub dq) hz x 0
  simpa only [Pi.sub_apply, hv.2.2.2.2.2.2 t tv, hw.2.2.2.2.2.2 t tw,
    sub_self, sub_eq_zero] using h

end PeriodicUniqueness

open PeriodicUniqueness in
theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H1_R2.H2 := by
  change ∀ a b c : ℝ, a ∈ Ico 0 b → a < c → ∀ v p w q, Flow 0 b v p → Flow a c w q →
    (∀ x, v x a = w x a) → ∀ t ∈ Ico a (min b c), ∀ x, v x t = w x t ∧ p x t = q x t
  intro a b c ha _ v p w q hv hw hi
  have he := velocity ha.1 hv hw hi
  exact fun t ht x => ⟨he t ht x, pressure ha.1 hv hw he t ht x⟩
