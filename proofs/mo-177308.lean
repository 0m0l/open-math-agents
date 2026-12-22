import OMAStatements.S_mo_177308

open Set Filter OMA.S_mo_177308
open scoped Manifold ContDiff Topology
noncomputable section
namespace Counter

abbrev E := Model 4
abbrev B := ↥(Metric.closedBall (0 : E) 2)

def retract (x : E) : B :=
  ⟨(2 / max 2 ‖x‖ : ℝ) • x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)⟩

lemma retract_eq {x : E} (hx : x ∈ Metric.closedBall (0 : E) 2) :
    (retract x : E) = x := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  simp [retract, max_eq_left hx]

def J : ModelWithCorners ℝ E B :=
  ModelWithCorners.ofConvexRange
    { toFun := Subtype.val
      invFun := retract
      source := univ
      target := Metric.closedBall 0 2
      map_source' := fun x _ => x.property
      map_target' := fun _ _ => trivial
      left_inv' := fun x _ => Subtype.ext (retract_eq x.property)
      right_inv' := fun _ h => retract_eq h }
    rfl (convex_closedBall _ _) continuous_subtype_val
    (by change Continuous retract
        unfold retract
        apply Continuous.subtype_mk
        exact (continuous_const.div (continuous_const.max continuous_norm)
          (fun x => ne_of_gt (by positivity))).smul continuous_id)
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (by norm_num))⟩

lemma no_iso {g : E → Target 3} (hg : ContDiffAt ℝ ∞ g 0)
    (hs : Function.Surjective (fderiv ℝ g 0))
    (hi : ∀ᶠ x in 𝓝 (0 : E), g x = g 0 → x = 0) : False := by
  let L := fderiv ℝ g 0
  have hn : ¬ Function.Injective L := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) h
    norm_num [E, Model, Target] at this
  obtain ⟨v, hv, hne⟩ : ∃ v, L v = 0 ∧ v ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
  obtain ⟨l, _, hl⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hne)
  have hd := (hg.hasStrictFDerivAt (by simp)).prodMk l.hasStrictFDerivAt
  have hr : (L.prod l).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := hs y
    change L x = y at hx
    refine ⟨x + ((t - l x) / ‖v‖) • v, Prod.ext ?_ ?_⟩
    · change L _ = y
      simp [hx, hv]
    · change l _ = t
      simp [hl, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
  have he : ∀ᶠ p in 𝓝 (g 0, l 0), p.1 = g 0 → p.2 = 0 := by
    rw [← hd.map_nhds_eq_of_surj hr]
    exact Filter.eventually_map.mpr (hi.mono fun x h hx => by simp [h hx])
  have ht : Tendsto (fun t : ℝ => (g 0, t)) (𝓝[≠] 0) (𝓝 (g 0, l 0)) := by
    rw [map_zero]
    exact tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨t, h, ht'⟩ := ((ht.eventually he).and self_mem_nhdsWithin).exists
  exact ht' (h rfl)

def A (i : Fin 4) : E × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E ℝ)

def T := ContinuousLinearMap.snd ℝ E ℝ

def P (p : E × ℝ) : Target 4 := fun i =>
  if i = 0 then A 0 p * (A 0 p - 1) + (1 - T p) else A i p

lemma smooth : ContDiff ℝ ∞ P := by
  apply contDiff_pi.mpr
  intro i
  unfold P
  by_cases h : i = 0 <;> simp only [h, if_true, if_false] <;> fun_prop

def D (p : E × ℝ) : E × ℝ →L[ℝ] Target 4 :=
  ContinuousLinearMap.pi fun i => if i = 0 then
    (A 0 p • (A 0 - 0) + (A 0 p - 1) • A 0) + (0 - T) else A i

lemma derivP (p : E × ℝ) : HasFDerivAt P (D p) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases h : i = 0
  · simp only [h, if_true]
    have ha := (A 0).hasFDerivAt (x := p)
    have hc := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p
    exact (ha.fun_mul (ha.sub hc)).add (hc.sub T.hasFDerivAt)
  · simp only [P, if_neg h]
    exact (A i).hasFDerivAt

lemma calcD (p v : E × ℝ) (i : Fin 4) :
    D p v i = if i = 0 then (2 * p.1 0 - 1) * v.1 0 - v.2 else v.1 i := by
  by_cases h : i = 0 <;> simp [D, A, T, h] <;> ring

lemma onto (p : E × ℝ) : Function.Surjective (D p) := by
  intro y
  refine ⟨(WithLp.toLp 2 (fun i => if i = 0 then 0 else y i), -y 0), ?_⟩
  funext i
  rw [calcD]
  by_cases h : i = 0 <;> simp [h]

lemma ontoSlice (x : E) (t : ℝ) (hx : 2 * x 0 - 1 ≠ 0) :
    Function.Surjective (fderiv ℝ (fun z => P (z, t)) x) := by
  have hd := (derivP (x,t)).comp x ((hasFDerivAt_id x).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) t x))
  rw [show (fun z => P (z, t)) = P ∘ (fun z => (id z, t)) from rfl, hd.fderiv]
  intro y
  refine ⟨WithLp.toLp 2 (fun i => if i = 0 then y 0 / (2 * x 0 - 1) else y i), ?_⟩
  funext i
  rw [ContinuousLinearMap.comp_apply, calcD]
  by_cases h : i = 0 <;> simp [h, mul_div_cancel₀ _ hx]

lemma pull {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] (I : ModelWithCorners ℝ V H) (f : V → Target 4)
    (x : H) (hf : DifferentiableAt ℝ f (I x))
    (hs : Function.Surjective (fderiv ℝ f (I x))) :
    Function.Surjective (mfderiv I 𝓘(ℝ, Target 4) (f ∘ I) x) := by
  rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hf)
    I.hasMFDerivAt.mdifferentiableAt, I.hasMFDerivAt.mfderiv, mfderiv_eq_fderiv]
  exact hs

def F (p : B × ℝ) := P (J p.1, p.2)
def W : Set (B × ℝ) := {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ F p = 0}

lemma eqs {x : E} {t : ℝ} (h : P (x,t) = 0) :
    x 0 * (x 0 - 1) + (1 - t) = 0 ∧ x = EuclideanSpace.single 0 (x 0) := by
  constructor
  · simpa [P, A, T] using congrFun h 0
  · ext i
    by_cases hi : i = 0
    · simp [hi]
    · simpa [P, A, T, hi, EuclideanSpace.single_apply, Ne.symm hi] using congrFun h i

lemma inside {x : E} (h : ‖x‖ < 2) : range J ∈ 𝓝 x := by
  change range (@Subtype.val E (· ∈ Metric.closedBall (0 : E) 2)) ∈ 𝓝 x
  rw [Subtype.range_val]
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds
    (show x ∈ Metric.ball (0 : E) 2 by simpa using h)) Metric.ball_subset_closedBall

lemma compSmooth {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ (E × ℝ) H) :
    ContMDiff I 𝓘(ℝ, Target 4) ∞ (P ∘ I) :=
  (contMDiff_iff_contDiff.mpr smooth).comp I.contMDiff

lemma framed : FramedCobordism J 1 W := by
  have sm : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ, Target 4) ∞ F := by
    rw [chartedSpaceSelf_prod]
    exact compSmooth (J.prod 𝓘(ℝ))
  refine ⟨?_, ?_, univ, F, isOpen_univ, sm.contMDiffOn, ?_, ?_, ?_⟩
  · exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_snd).inter (isClosed_singleton.preimage sm.continuous))
      (fun p hp => ⟨mem_univ _, hp.1⟩)
  · rintro ⟨x,t⟩ ⟨ht,h⟩
    refine ⟨?_,ht⟩
    obtain ⟨he, hx⟩ := eqs (x := J x) (t := t) h
    have ht₂ : t ≤ 1 := ht.2
    have hu : ‖J x‖ < 2 := by
      conv_lhs => rw [hx]
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_lt]
      constructor <;> nlinarith
    apply ModelWithCorners.isInteriorPoint_iff.mpr
    rw [extChartAt_target, extChartAt_self_apply]
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (show (univ : Set E) ∈ 𝓝 (J x) from univ_mem) (inside hu)
  · ext p
    simp [W]
  · intro p _
    rw [chartedSpaceSelf_prod]
    apply pull (J.prod 𝓘(ℝ)) P p (smooth.differentiable (by simp) _)
    rw [(derivP _).fderiv]
    exact onto _
  · intro t x hx ht
    have he := (eqs (x := J x) (t := t) hx.2).1
    have hn : 2 * J x 0 - 1 ≠ 0 := by
      rcases ht with rfl | rfl <;> intro h <;> nlinarith
    apply pull J (fun z => P (z,t)) x _ (ontoSlice _ _ hn)
    exact (smooth.differentiable (by simp) _).comp _ (by fun_prop)

lemma bottom : IsRegularZeroSet J 3 (slice W 0) := by
  have he : slice W 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have := (eqs (x := J x) (t := 0) hx.2).1
    nlinarith [sq_nonneg (2 * J x 0 - 1)]
  rw [he]
  refine ⟨fun _ => 1, contMDiff_const, ?_, by simp⟩
  ext
  simp

lemma top : ¬ IsRegularZeroSet J 3 (slice W 1) := by
  rintro ⟨f, hf, he, hs⟩
  have hr : range J ∈ 𝓝 (0 : E) := inside (by simp)
  have hz : J (J.symm 0) = 0 := J.right_inv (mem_of_mem_nhds hr)
  have hm : J.symm 0 ∈ slice W 1 := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    unfold F
    simp only [hz]
    funext i
    simp [P, A, T]
  have h0 : f (J.symm 0) = 0 := by rwa [he] at hm
  have hd : ContMDiffAt 𝓘(ℝ, E) J ∞ J.symm 0 :=
    (J.contMDiffOn_symm _ (mem_of_mem_nhds hr)).contMDiffAt hr
  apply no_iso (g := f ∘ J.symm)
    (contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp 0 hd))
  · rw [← mfderiv_eq_fderiv, mfderiv_comp 0 (hf.mdifferentiable (by simp) _)
      (hd.mdifferentiableAt (by simp)),
      ((J.hasMFDerivWithinAt_symm (mem_of_mem_nhds hr)).hasMFDerivAt hr).mfderiv]
    exact hs _ hm
  · filter_upwards [hr, Metric.ball_mem_nhds (0 : E) (show (0 : ℝ) < 1 by norm_num)]
      with x hx hb h
    have hm' : J.symm x ∈ slice W 1 := by
      rw [he]
      exact h.trans h0
    obtain ⟨ha, ha'⟩ := eqs (x := J (J.symm x)) (t := 1) hm'.2
    rw [J.right_inv hx] at ha ha'
    simp only [sub_self, add_zero, mul_eq_zero, sub_eq_zero] at ha
    rw [ha']
    rcases ha with ha | ha
    · simp [ha]
    · rw [Metric.mem_ball, dist_zero_right, ha', EuclideanSpace.norm_single, ha] at hb
      simp at hb

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177308.main) := by
  intro h
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact top (h 4 1 B B J (by decide) W framed bottom)
