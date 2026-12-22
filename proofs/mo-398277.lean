import OMAStatements.S_mo_398277

open OMA.S_mo_398277 Set Filter Topology MeasureTheory Module
open scoped ContDiff

noncomputable section

namespace SurfacePerturbation

abbrev Cov (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma dim_cov : finrank ℝ (Cov X) = finrank ℝ X := by
  rw [← (LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Cov X).finrank_eq]
  exact Module.finrank_linearMap_self _ _ _

-- Complete a surjective differential by coordinates on its kernel.
private lemma complete_map (A : X × P →L[ℝ] Y) (ha : Function.Surjective A)
    (hd : finrank ℝ X = finrank ℝ Y) :
    ∃ L : X × P →L[ℝ] P, ∃ e : (X × P) ≃L[ℝ] (Y × P), A.prod L = e.toContinuousLinearMap := by
  let K := LinearMap.ker A.toLinearMap
  have hk : finrank ℝ K = finrank ℝ P := by
    have h := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, finrank_prod, hd] at h
    exact Nat.add_left_cancel h
  let j : K ≃ₗ[ℝ] P := LinearEquiv.ofFinrankEq _ _ hk
  obtain ⟨l, hl⟩ := j.toLinearMap.exists_extend
  let L := l.toContinuousLinearMap
  have hi : Function.Injective (A.prod L).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change (A v, l v) = (0, 0) at hv
    let k : K := ⟨v, congrArg Prod.fst hv⟩
    have he : j k = 0 := by
      change j.toLinearMap k = 0
      rw [← hl]
      exact congrArg Prod.snd hv
    exact congrArg Subtype.val (j.injective (he.trans (map_zero j).symm))
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod, finrank_prod, hd]) (f := (A.prod L).toLinearMap)).mp hi
  exact ⟨L, (LinearEquiv.ofBijective _ ⟨hi, hb⟩).toContinuousLinearEquiv, rfl⟩

variable [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]

-- In a level-set chart, a missing tangent direction forces the parameter
-- projection to have zero determinant. Apply the equal-dimensional Sard lemma.
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private lemma critical_image (G : X × P → Y) (s : Set (X × P))
    (hg : ∀ z ∈ s, DifferentiableAt ℝ G z)
    (hb : ∀ z ∈ s, ∃ b : P, ∀ v : X, fderiv ℝ G z (v, b) ≠ 0)
    (r : P → X × P) (t : Set P) (ht : ∀ p ∈ t, r p ∈ s ∧
      DifferentiableAt ℝ r p ∧ (∀ᶠ q in 𝓝 p, G (r q) = 0)) :
    μ ((Prod.snd ∘ r) '' t) = 0 := by
  let B := ContinuousLinearMap.snd ℝ X P
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fun p => B.comp (fderiv ℝ r p)) ?_ ?_
  · intro p hp
    exact (B.hasFDerivAt.comp p (ht p hp).2.1.hasFDerivAt).hasFDerivWithinAt
  intro p hp
  obtain ⟨hs, hr, he⟩ := ht p hp
  have hz := ((hg _ hs).hasFDerivAt.comp p hr.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : Y) p).congr_of_eventuallyEq he)
  obtain ⟨b, h⟩ := hb _ hs
  by_contra hn
  let T := (B.comp (fderiv ℝ r p)).toLinearMap
  have hu : IsUnit T := (LinearMap.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff T).mp hu).2 b
  change (fderiv ℝ r p w).2 = b at hw
  apply h (fderiv ℝ r p w).1
  rw [← hw, Prod.mk.eta]
  exact DFunLike.congr_fun hz w

private lemma local_null (G : X × P → Y) (s : Set (X × P))
    (hd : finrank ℝ X = finrank ℝ Y)
    (hg : ∀ z ∈ s, ContDiffAt ℝ 1 G z)
    (hz : ∀ z ∈ s, G z = 0)
    (ha : ∀ z ∈ s, Function.Surjective (fderiv ℝ G z))
    (hb : ∀ z ∈ s, ∃ b : P, ∀ v : X, fderiv ℝ G z (v, b) ≠ 0)
    (z : X × P) (h : z ∈ s) :
    ∃ u ∈ 𝓝 z, μ (Prod.snd '' (s ∩ u)) = 0 := by
  let := FiniteDimensional.complete ℝ (X × P)
  obtain ⟨L, e, he⟩ := complete_map _ (ha z h) hd
  let H : X × P → Y × P := fun x => (G x, L x)
  have hH : ContDiffAt ℝ 1 H z := (hg z h).prodMk L.contDiff.contDiffAt
  have hD : HasFDerivAt H (e : X × P →L[ℝ] Y × P) z := by
    rw [← he]
    exact ((hg z h).differentiableAt one_ne_zero).hasFDerivAt.prodMk L.hasFDerivAt
  have hs := hH.hasStrictFDerivAt' hD one_ne_zero
  let r : P → X × P := fun p => hs.localInverse H e z (0, p)
  have heq : H z = (0, L z) := Prod.ext (hz z h) rfl
  have hc : ContinuousAt (fun p : P => ((0 : Y), p)) (L z) := by fun_prop
  have hr : ContDiffAt ℝ 1 r (L z) := by
    have hI := hH.to_localInverse hD one_ne_zero
    rw [heq] at hI
    exact hI.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hzero : ∀ᶠ p in 𝓝 (L z), G (r p) = 0 := by
    have hR := hs.eventually_right_inverse
    rw [heq] at hR
    exact (hc.eventually hR).mono fun _ hp => congrArg Prod.fst hp
  have hev : ∀ᶠ x in 𝓝 z, (x ∈ s → r (L x) = x) ∧ DifferentiableAt ℝ r (L x) ∧
      (∀ᶠ q in 𝓝 (L x), G (r q) = 0) := by
    filter_upwards [hs.eventually_left_inverse, L.continuous.continuousAt.eventually
      ((hr.eventually (by simp)).and hzero.eventually_nhds)] with x hx hx'
    refine ⟨fun hxs => ?_, hx'.1.differentiableAt one_ne_zero, hx'.2⟩
    unfold r
    rw [show (0, L x) = H x from Prod.ext (hz x hxs).symm rfl]
    exact hx
  obtain ⟨u, hu, hmem⟩ := eventually_iff_exists_mem.mp hev
  refine ⟨u, hu, measure_mono_null ?_ (critical_image μ G s
    (fun x hx => (hg x hx).differentiableAt one_ne_zero) hb r (L '' (s ∩ u)) ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨L x, mem_image_of_mem _ hx, congrArg Prod.snd ((hmem x hx.2).1 hx.1)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by rw [(hmem x hx.2).1 hx.1]; exact hx.1, (hmem x hx.2).2⟩

private lemma projection_null (G : X × P → Y) (s : Set (X × P))
    (hd : finrank ℝ X = finrank ℝ Y)
    (hg : ∀ z ∈ s, ContDiffAt ℝ 1 G z)
    (hz : ∀ z ∈ s, G z = 0)
    (ha : ∀ z ∈ s, Function.Surjective (fderiv ℝ G z))
    (hb : ∀ z ∈ s, ∃ b : P, ∀ v : X, fderiv ℝ G z (v, b) ≠ 0) :
    μ (Prod.snd '' s) = 0 := by
  let := FiniteDimensional.proper ℝ (X × P)
  choose U hu hμ using fun z : s => local_null μ G s hd hg hz ha hb z z.property
  obtain ⟨a, hac, hcov⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
    (fun z => interior (U z)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hu ⟨x, hx⟩)⟩)
  refine measure_mono_null (t := ⋃ i ∈ a, Prod.snd '' (s ∩ U i)) ?_
    ((measure_biUnion_null_iff hac).mpr fun i _ => hμ i)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion₂.mpr ⟨i, hi, x, ⟨hx, interior_subset hxi⟩, rfl⟩

-- A family of covectors spanning every direction fills the dual space.
omit [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P] in
private lemma onto_cov (A : P →L[ℝ] Cov X)
    (h : ∀ w : X, (∀ b, A b w = 0) → w = 0) : Function.Surjective A := by
  let R := LinearMap.range A.toLinearMap
  let J : X →L[ℝ] Cov R := (R.subtypeL : R →L[ℝ] Cov X).flip
  have hi : Function.Injective J.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    exact h w fun b => DFunLike.congr_fun hw (⟨A b, b, rfl⟩ : R)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [dim_cov] at hd
  apply (LinearMap.range_eq_top (f := A.toLinearMap)).mp
  exact Submodule.eq_top_of_finrank_eq (le_antisymm R.finrank_le (dim_cov.trans_le hd))

abbrev Param := (Ambient →L[ℝ] Ambient) × Ambient

def lin (a : Param) : Ambient →L[ℝ] Ambient := ContinuousLinearMap.id ℝ Ambient + a.1
def move (a : Param) (y : Ambient) : Ambient := lin a y + a.2

private lemma lin_inj {a : Param} (ha : ‖a‖ < 1) : Function.Injective (lin a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  by_contra hn
  have he : a.1 y = -y := eq_neg_of_add_eq_zero_right hy
  have h := a.1.le_opNorm y
  rw [he, norm_neg] at h
  exact (not_lt.mpr h) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn)
    ((norm_fst_le a).trans_lt ha))

private lemma move_deriv (a : Param) (y : Ambient) :
    HasFDerivAt (move a) (lin a) y := (lin a).hasFDerivAt.add_const _

def grad (e : Coordinates → Ambient) (h : Ambient → ℝ)
    (z : Coordinates × Param) : Cov Coordinates :=
  (fderiv ℝ h (move z.2 (e z.1))).comp ((lin z.2).comp (fderiv ℝ e z.1))

private lemma two_le_inf : (1 : ℕ∞ω) + 1 ≤ ∞ :=
  add_le_add (show (1 : ℕ∞ω) ≤ ∞ by simp) (le_refl 1)

private lemma grad_smooth {e : Coordinates → Ambient} {h : Ambient → ℝ}
    (hh : AmbientMorse h) (z : Coordinates × Param) (he : ContDiffAt ℝ ∞ e z.1) :
    ContDiffAt ℝ 1 (grad e h) z := by
  have hL : ContDiffAt ℝ 1 (fun x : Coordinates × Param => lin x.2) z := by
    unfold lin
    fun_prop
  have hy : ContDiffAt ℝ 1 (fun x : Coordinates × Param => move x.2 (e x.1)) z :=
    (hL.clm_apply ((he.of_le (by simp)).comp z contDiffAt_fst)).add
      (contDiffAt_snd.comp z contDiffAt_snd)
  exact ((hh.1.contDiffAt.fderiv_right (m := 1) two_le_inf).comp z hy).clm_comp
    (hL.clm_comp ((he.fderiv_right (m := 1) two_le_inf).comp z contDiffAt_fst))

-- Vary the affine map while holding the chart point fixed.
private lemma grad_param {e : Coordinates → Ambient} {h : Ambient → ℝ}
    (hh : AmbientMorse h) (x : Coordinates) (he : ContDiffAt ℝ ∞ e x)
    (a b : Param) (w : Coordinates) :
    fderiv ℝ (grad e h) (x, a) (0, b) w =
      fderiv ℝ h (move a (e x)) (b.1 (fderiv ℝ e x w)) +
      fderiv ℝ (fderiv ℝ h) (move a (e x)) (b.1 (e x) + b.2)
        (lin a (fderiv ℝ e x w)) := by
  let B : Ambient → Param →L[ℝ] Ambient := fun y =>
    (ContinuousLinearMap.apply ℝ Ambient y).comp
      (ContinuousLinearMap.fst ℝ (Ambient →L[ℝ] Ambient) Ambient)
  have hL (v : Ambient) : HasFDerivAt (fun p : Param => lin p v) (B v) a :=
    (B v).hasFDerivAt.const_add v
  have hy := (hL (e x)).add (hasFDerivAt_snd (𝕜 := ℝ) (p := a))
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) (move a (e x)) :=
    (hh.1.contDiffAt.fderiv_right (m := 1) two_le_inf).differentiableAt one_ne_zero
  have h₁ := (hdh.hasFDerivAt.comp a hy).clm_apply (hL (fderiv ℝ e x w))
  have h₂ := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp a
    (((grad_smooth hh (x, a) he).differentiableAt one_ne_zero).hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x a))
  exact DFunLike.congr_fun (h₂.unique h₁) b

private lemma grad_onto {e : Coordinates → Ambient} {h : Ambient → ℝ}
    (hh : AmbientMorse h) (x : Coordinates) (he : ContDiffAt ℝ ∞ e x)
    (hi : Function.Injective (fderiv ℝ e x)) (a : Param) (ha : ‖a‖ < 1) :
    Function.Surjective ((fderiv ℝ (grad e h) (x, a)).comp
      (ContinuousLinearMap.inr ℝ Coordinates Param)) := by
  apply onto_cov
  intro w hw
  have hvar (b : Param) := (grad_param hh x he a b w).symm.trans (hw b)
  apply hi
  rw [map_zero]
  by_cases hc : fderiv ℝ h (move a (e x)) = 0
  · apply lin_inj ha
    rw [map_zero]
    apply hh.2 _ hc
    intro v
    simpa [hc] using hvar (0, v)
  by_contra hn
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hn
  apply hc
  ext v
  let B := φ.smulRight v
  simpa [B, hφ] using hvar (B, -B (e x))

private lemma grad_eq {e : Coordinates → Ambient} {h : Ambient → ℝ}
    (hh : AmbientMorse h) (x : Coordinates) (he : ContDiffAt ℝ ∞ e x) (a : Param) :
    fderiv ℝ (h ∘ move a ∘ e) x = grad e h (x, a) :=
  (((hh.1.differentiable (by simp)) _).hasFDerivAt.comp x
    ((move_deriv a _).comp x (he.differentiableAt (by simp)).hasFDerivAt)).fderiv

def bad (e : Coordinates → Ambient) (h : Ambient → ℝ) (U : Set Coordinates) :
    Set (Coordinates × Param) :=
  {z | z.1 ∈ U ∧ ‖z.2‖ < 1 ∧ ¬ MorseAt (h ∘ move z.2 ∘ e) z.1}

private lemma chart_null (ν : Measure Param) [ν.IsAddHaarMeasure]
    {e : Coordinates → Ambient} {h : Ambient → ℝ} {U : Set Coordinates}
    (ho : IsOpen U) (he : ContDiffOn ℝ ∞ e U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ e x)) (hh : AmbientMorse h) :
    ν (Prod.snd '' bad e h U) = 0 := by
  have hs (x) (hx : x ∈ U) := he.contDiffAt (ho.mem_nhds hx)
  refine projection_null ν (grad e h) _ dim_cov.symm ?_ ?_ ?_ ?_
  · rintro ⟨x, a⟩ hx
    exact grad_smooth hh _ (hs x hx.1)
  · rintro ⟨x, a⟩ ⟨hx, _, hm⟩
    rw [← grad_eq hh x (hs x hx)]
    exact of_not_not fun hn => hm (fun hzero => (hn hzero).elim)
  · rintro ⟨x, a⟩ ⟨hx, ha, _⟩ y
    obtain ⟨b, hb⟩ := grad_onto hh x (hs x hx) (hi x hx) a ha y
    exact ⟨(0, b), hb⟩
  rintro ⟨x, a⟩ ⟨hx, ha, hm⟩
  change ¬ MorseAt (h ∘ move a ∘ e) x at hm
  unfold MorseAt at hm
  push Not at hm
  obtain ⟨_, w, hw, hn⟩ := hm
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hn
  obtain ⟨b, hb⟩ := grad_onto hh x (hs x hx) (hi x hx) a ha φ
  have hder := ((grad_smooth hh (x, a) (hs x hx)).differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x a)
  have hd := (hder.congr_of_eventuallyEq (f₁ := fderiv ℝ (h ∘ move a ∘ e))
    ((ho.eventually_mem hx).mono fun y hy => grad_eq hh y (hs y hy) a)).fderiv
  refine ⟨b, fun v hv => hφ ?_⟩
  have hvw := hw v
  rw [hd] at hvw
  let D := fderiv ℝ (grad e h) (x, a)
  change D (v, 0) w = 0 at hvw
  change D (0, b) = φ at hb
  change D (v, b) = 0 at hv
  rw [show (v, b) = (v, (0 : Param)) + (0, b) by simp, map_add, hb] at hv
  have hval := DFunLike.congr_fun hv w
  simpa [hvw] using hval

end SurfacePerturbation

open SurfacePerturbation

theorem OMA.solution : type_of% @OMA.S_mo_398277.main := by
  intro M _ _ _ _ e he h hh
  let ν : Measure Param := Measure.addHaar
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun q : M => (chartAt Coordinates q).source) (fun q => (chartAt Coordinates q).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source Coordinates x⟩)
  let B (q : M) := Prod.snd '' bad (e ∘ (chartAt Coordinates q).symm) h
    (chartAt Coordinates q).target
  have hB : ν (⋃ q ∈ (t : Set M), B q) = 0 :=
    (measure_biUnion_null_iff t.countable_toSet).mpr fun q _ =>
      chart_null ν (chartAt Coordinates q).open_target (he.2.1 q) (he.2.2 q) hh
  obtain ⟨a, ha, hex⟩ : ∃ a : Param, ‖a‖ < 1 ∧ a ∉ ⋃ q ∈ (t : Set M), B q := by
    by_contra! hsub
    have hs : Metric.ball (0 : Param) 1 ⊆ ⋃ q ∈ (t : Set M), B q :=
      fun p hp => hsub p (by simpa using hp)
    exact (Metric.measure_ball_pos ν (0 : Param) one_pos).ne' (measure_mono_null hs hB)
  let F : ℝ → M → Ambient := fun r => move (r • a) ∘ e
  have hemb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : SurfaceEmbedding (F r) := by
    have har : ‖r • a‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg a) hr.2).trans_lt ha
    have hm : ContDiff ℝ ∞ (move (r • a)) := (lin (r • a)).contDiff.add contDiff_const
    refine ⟨((hm.continuous.comp he.1.continuous).isClosedEmbedding ?_).isEmbedding,
      fun q => hm.comp_contDiffOn (he.2.1 q), ?_⟩
    · intro x y hxy
      exact he.1.injective (lin_inj har (add_right_cancel hxy))
    · intro q x hx
      have hd := ((he.2.1 q).contDiffAt ((chartAt Coordinates q).open_target.mem_nhds hx))
        |>.differentiableAt (by simp)
      rw [show F r ∘ (chartAt Coordinates q).symm =
        move (r • a) ∘ (e ∘ (chartAt Coordinates q).symm) from rfl,
        ((move_deriv (r • a) _).comp x hd.hasFDerivAt).fderiv]
      exact (lin_inj har).comp (he.2.2 q x hx)
  refine ⟨F, ⟨?_, hemb, ?_⟩, fun q => hh.1.comp_contDiffOn
    ((hemb 1 (right_mem_Icc.mpr zero_le_one)).2.1 q), ?_⟩
  · ext x i
    simp [F, move, lin]
  · intro q
    have hy : ContDiffOn ℝ ∞ (fun z : ℝ × Coordinates =>
        e ((chartAt Coordinates q).symm z.2)) (Icc (0 : ℝ) 1 ×ˢ (chartAt Coordinates q).target) :=
      (he.2.1 q).comp contDiffOn_snd (fun _ hx => hx.2)
    have hl : ContDiff ℝ ∞ (fun z : ℝ × Coordinates => lin (z.1 • a)) := by
      unfold lin
      fun_prop
    exact (hl.contDiffOn.clm_apply hy).add
      (show ContDiff ℝ ∞ (fun z : ℝ × Coordinates => (z.1 • a).2) by fun_prop).contDiffOn
  · intro p
    obtain ⟨q, hq, hp⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    refine ⟨q, hp, ?_⟩
    have hF : F 1 = move a ∘ e := by simp [F]
    rw [hF]
    intro hzero w hw
    by_contra hn
    apply hex
    exact mem_iUnion₂.mpr ⟨q, hq, (chartAt Coordinates q p, a),
      ⟨(chartAt Coordinates q).map_source hp, ha, fun hmor => hn (hmor hzero w hw)⟩, rfl⟩
