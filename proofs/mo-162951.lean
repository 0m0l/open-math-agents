import OMAStatements.S_mo_162951

open MeasureTheory InnerProductSpace OMA.S_mo_162951
open scoped ENNReal

namespace OMA.Taub
section
variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsFiniteMeasure μ]

lemma cint {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma int_smul_orbit (f : Lp ℂ 1 μ) (r : G → E) (hc : Continuous r)
    (C : ℝ) (hb : ∀ x, ‖r x‖ ≤ C) : Integrable (fun x => f x • r x) μ := by
  apply ((L1.integrable_coeFn f).norm.mul_const C).mono
    ((L1.integrable_coeFn f).aestronglyMeasurable.smul (cint (μ := μ) hc).aestronglyMeasurable)
  filter_upwards with x
  change ‖f x • r x‖ ≤ |‖f x‖ * C|
  rw [norm_smul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg _) (hb x)))]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

lemma orbit_bound (f : Lp ℂ 1 μ) (r : G → E) (hc : Continuous r)
    (C : ℝ) (hb : ∀ x, ‖r x‖ ≤ C) : ‖∫ x, f x • r x ∂μ‖ ≤ C * ‖f‖ := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ x, ‖f x • r x‖ ∂μ) ≤ ∫ x, ‖f x‖ * C ∂μ := by
      apply integral_mono (int_smul_orbit f r hc C hb).norm ((L1.integrable_coeFn f).norm.mul_const C)
      intro x
      change ‖f x • r x‖ ≤ ‖f x‖ * C
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    _ = C * ‖f‖ := by rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]

variable [CompleteSpace E]
noncomputable def orbitIntegral (r : G → E) (hc : Continuous r) (C : ℝ) (hb : ∀ x, ‖r x‖ ≤ C) :
    Lp ℂ 1 μ →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x • r x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (int_smul_orbit f r hc C hb) (int_smul_orbit g r hc C hb)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        exact congrArg (fun z : ℂ => z • r x) hx |>.trans (add_smul _ _ _)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        exact congrArg (fun z : ℂ => z • r x) hx |>.trans (mul_smul _ _ _) } C
    (fun f => orbit_bound f r hc C hb)

noncomputable def avgV (f : Lp ℂ 1 μ) (T : G → E →ₗᵢ[ℂ] E)
    (hc : ∀ v, Continuous (fun x => T x v)) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, f x • T x v ∂μ
      map_add' := fun v w => by
        rw [← integral_add (int_smul_orbit f _ (hc v) ‖v‖ (fun x => ((T x).norm_map v).le))
          (int_smul_orbit f _ (hc w) ‖w‖ (fun x => ((T x).norm_map w).le))]
        simp only [map_add, smul_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        filter_upwards with x
        change f x • T x (c • v) = c • f x • T x v
        rw [map_smul, smul_comm] } ‖f‖ (by
    intro v
    rw [mul_comm]
    exact orbit_bound f _ (hc v) ‖v‖ (fun x => ((T x).norm_map v).le))
end

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
lemma mpL [μ.IsMulLeftInvariant] (g : G) : MeasurePreserving (fun x : G => g⁻¹ * x) μ μ :=
  ⟨(continuous_const.mul continuous_id).measurable, map_mul_left_eq_self μ _⟩
lemma mpR [μ.IsMulRightInvariant] (g : G) : MeasurePreserving (fun x : G => x * g) μ μ :=
  ⟨(continuous_id.mul continuous_const).measurable, map_mul_right_eq_self μ _⟩
noncomputable def lt [μ.IsMulLeftInvariant] (g : G) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (mpL (μ := μ) g)
noncomputable def rt [μ.IsMulRightInvariant] (g : G) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (mpR (μ := μ) g)

lemma rt_mul [μ.IsMulRightInvariant] (g h : G) (f : Lp ℂ p μ) : rt (g*h) f = rt g (rt h f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (mpR (μ := μ) (g*h)),
    Lp.coeFn_compMeasurePreserving (rt h f) (mpR (μ := μ) g),
    (mpR (μ := μ) g).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (mpR (μ := μ) h))] with x h₁ h₂ h₃
  change rt (g*h) f x = rt g (rt h f) x
  rw [show rt (g*h) f x = f (x*(g*h)) from h₁, show rt g (rt h f) x = rt h f (x*g) from h₂]
  exact (congrArg f (by group)).trans h₃.symm
lemma rt_one [μ.IsMulRightInvariant] (f : Lp ℂ p μ) : rt (1 : G) f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (mpR (μ := μ) (1 : G))] with x hx
  change rt (1 : G) f x = f x
  exact (show rt (1 : G) f x = f (x * 1) from hx).trans (congrArg f (mul_one x))
noncomputable def rr [μ.IsMulRightInvariant] : Representation ℂ G (Lp ℂ p μ) where
  toFun g := (rt g).toLinearMap
  map_one' := LinearMap.ext rt_one
  map_mul' g h := LinearMap.ext (rt_mul g h)

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
lemma lt_cont [μ.IsMulLeftInvariant] (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    Continuous (fun g : G => lt g f) := by
  let F : G → C(G, G) := fun g => ⟨fun x => g⁻¹ * x, continuous_const.mul continuous_id⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.inv.mul continuous_snd)
  exact continuous_const.compMeasurePreservingLp hF (fun g => mpL (μ := μ) g) hp
lemma rt_cont [μ.IsMulRightInvariant] (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    Continuous (fun g : G => rt g f) := by
  let F : G → C(G, G) := fun g => ⟨fun x => x * g, continuous_id.mul continuous_const⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.mul continuous_fst)
  exact continuous_const.compMeasurePreservingLp hF (fun g => mpR (μ := μ) g) hp
end

section
variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsFiniteMeasure μ]
variable [Group G] [IsTopologicalGroup G] [T2Space G]

-- The two Bochner integral formulas for convolution agree in L¹.
set_option maxHeartbeats 800000 in
lemma convol_eq [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    [μ.WeaklyRegular] [μ.InnerRegularCompactLTTop] (f h : Lp ℂ 1 μ) :
    (∫ x, f x • rt x⁻¹ h ∂μ) = ∫ x, h x • lt x f ∂μ := by
  have h1 : (1 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hcL : ∀ v : Lp ℂ 1 μ, Continuous (fun x : G => lt x v) := lt_cont h1
  have hcR : ∀ v : Lp ℂ 1 μ, Continuous (fun x : G => rt x⁻¹ v) := fun v => (rt_cont h1 v).comp continuous_inv
  have hd := ContinuousMap.toLp_denseRange ℂ μ (p := 1) ℂ h1
  refine hd.induction_on f ?_ (fun f' => ?_)
  · exact isClosed_eq (orbitIntegral _ (hcR h) ‖h‖ (fun x => ((rt x⁻¹).norm_map h).le)).continuous
      (avgV h lt hcL).continuous
  refine hd.induction_on h ?_ (fun h' => ?_)
  · exact isClosed_eq (avgV ((ContinuousMap.toLp 1 μ ℂ) f') (fun x => rt x⁻¹) hcR).continuous
      (orbitIntegral _ (hcL _) ‖(ContinuousMap.toLp 1 μ ℂ) f'‖ (fun x => ((lt x).norm_map _).le)).continuous
  let B : G → C(G, ℂ) := fun x => f' x • h'.comp ⟨fun y => y*x⁻¹, continuous_id.mul continuous_const⟩
  let D : G → C(G, ℂ) := fun x => h' x • f'.comp ⟨fun y => x⁻¹*y, continuous_const.mul continuous_id⟩
  have hb : Continuous B := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun q : G × G => f' q.1 • h' (q.2 * q.1⁻¹))
    exact (f'.continuous.comp continuous_fst).smul (h'.continuous.comp (continuous_snd.mul continuous_fst.inv)))
  have hd' : Continuous D := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun q : G × G => h' q.1 • f' (q.1⁻¹ * q.2))
    exact (h'.continuous.comp continuous_fst).smul (f'.continuous.comp (continuous_fst.inv.mul continuous_snd)))
  let J : C(G, ℂ) →L[ℂ] Lp ℂ 1 μ := ContinuousMap.toLp 1 μ ℂ
  have hb' : (∫ x, J f' x • rt x⁻¹ (J h') ∂μ) = J (∫ x, B x ∂μ) := by
    rw [← J.integral_comp_comm (cint hb)]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f'] with x hx
    change J f' x • rt x⁻¹ (J h') = J (f' x • h'.comp ⟨fun y => y * x⁻¹, continuous_id.mul continuous_const⟩)
    rw [show J f' x = f' x from hx, map_smul]
    congr 1
  have hd'' : (∫ x, J h' x • lt x (J f') ∂μ) = J (∫ x, D x ∂μ) := by
    rw [← J.integral_comp_comm (cint hd')]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ h'] with x hx
    change J h' x • lt x (J f') = J (h' x • f'.comp ⟨fun y => x⁻¹ * y, continuous_const.mul continuous_id⟩)
    rw [show J h' x = h' x from hx, map_smul]
    congr 1
  rw [hb', hd'']
  congr 1
  ext y
  change ContinuousMap.evalCLM ℂ y (∫ x, B x ∂μ) = ContinuousMap.evalCLM ℂ y (∫ x, D x ∂μ)
  rw [← (ContinuousMap.evalCLM ℂ y).integral_comp_comm (cint hb), ← (ContinuousMap.evalCLM ℂ y).integral_comp_comm (cint hd')]
  change (∫ x, f' x * h' (y*x⁻¹) ∂μ) = ∫ x, h' x * f' (x⁻¹*y) ∂μ
  calc
    _ = ∫ x, f' x⁻¹ * h' (y*x) ∂μ := by
      simpa using (integral_inv_eq_self (fun x => f' x * h' (y*x⁻¹)) μ).symm
    _ = ∫ x, f' (y⁻¹*x)⁻¹ * h' (y*(y⁻¹*x)) ∂μ := (integral_mul_left_eq_self _ y⁻¹).symm
    _ = _ := by simp [mul_inv_rev, mul_comm, ← mul_assoc]
end

lemma re_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  have hz := congrArg Complex.re (Complex.mul_conj' z)
  simpa only [starRingEnd_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using hz

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasure μ]
lemma translate_transform [μ.IsMulLeftInvariant] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ρ : Representation ℂ G E) (hu : ∀ x v, ‖ρ x v‖ = ‖v‖)
    (hc : ∀ v, Continuous (fun x => ρ x v)) (v : E) (f : Lp ℂ 1 μ) (g : G) :
    (∫ x, leftTranslate g f x • ρ x v ∂μ) = ρ g (∫ x, f x • ρ x v ∂μ) := by
  let T : E →L[ℂ] E := (ρ g).mkContinuous 1 (by intro w; simp [hu])
  calc
    _ = ∫ x, f (g⁻¹ * x) • ρ x v ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving f (mpL (μ := μ) g)] with x hx
      exact congrArg (fun z : ℂ => z • ρ x v) hx
    _ = ∫ x, f x • ρ (g * x) v ∂μ := by
      simpa [← mul_assoc] using
        (integral_mul_left_eq_self (μ := μ) (fun x => f x • ρ (g * x) v) g⁻¹)
    _ = _ := by
      change _ = T _
      rw [← T.integral_comp_comm (int_smul_orbit f _ (hc v) ‖v‖ (fun x => (hu x v).le))]
      congr 1
      funext x
      simp [T, map_mul]

lemma dense_kernel {I : Type*} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (f : I → Lp ℂ 1 μ)
    (hd : Dense (↑(Submodule.span ℂ (Set.range (fun p : G × I => leftTranslate p.1 (f p.2)))) : Set (Lp ℂ 1 μ)))
    (n : ℕ) (ρ : Representation ℂ G (EuclideanSpace ℂ (Fin n)))
    (hc : ∀ v, Continuous (fun x => ρ x v)) (hu : ∀ x v, ‖ρ x v‖ = ‖v‖)
    (v : EuclideanSpace ℂ (Fin n)) (hv : ∀ i, gelfandApply ρ (f i) v = 0) : v = 0 := by
  let L := orbitIntegral (μ := μ) (fun x => ρ x v) (hc v) ‖v‖ (fun x => (hu x v).le)
  have hs : Submodule.span ℂ (Set.range (fun p : G × I => leftTranslate p.1 (f p.2))) ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    change (∫ x, leftTranslate g (f i) x • ρ x v ∂μ) = 0
    rw [translate_transform ρ hu hc, ← gelfandApply, hv, map_zero]
  by_contra hn
  let k : C(G, ℂ) := ⟨fun x => star (inner ℂ v (ρ x v)), continuous_star.comp ((innerSL ℂ v).continuous.comp (hc v))⟩
  have hz : L ((ContinuousMap.toLp 1 μ ℂ) k) = 0 :=
    (closure_minimal hs (isClosed_eq L.continuous continuous_const)) (hd _)
  have ha : Integrable (fun x => k x • ρ x v) μ := cint (k.continuous.smul (hc v))
  have hz' : (∫ x, k x • ρ x v ∂μ) = 0 := by
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ k] with x hx
    exact congrArg (fun z : ℂ => z • ρ x v) hx.symm
  have hj : (∫ x, ‖inner ℂ v (ρ x v)‖ ^ 2 ∂μ) = 0 := by
    let P := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    have hh := P.integral_comp_comm ha
    rw [hz', map_zero] at hh
    refine (integral_congr_ae ?_).trans hh
    filter_upwards with x
    change _ = Complex.re (inner ℂ v (k x • ρ x v))
    rw [inner_smul_right]
    change _ = (star (inner ℂ v (ρ x v)) * inner ℂ v (ρ x v)).re
    rw [mul_comm, re_mul_star]
  have hpos : 0 < (∫ x, ‖inner ℂ v (ρ x v)‖ ^ 2 ∂μ) := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G))
    · exact ((innerSL ℂ v).continuous.comp (hc v)).norm.pow 2
    · exact HasCompactSupport.of_compactSpace _
    · intro x; positivity
    · have h : 0 < ‖v‖ := norm_pos_iff.mpr hn
      simp [inner_self_eq_norm_sq_to_K, h.ne']
  exact hpos.ne' hj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
lemma compact_rank (a : H) : IsCompactOperator (rankOne ℂ a a : H →L[ℂ] H) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ a)).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ a)

-- Average a rank-one operator and use a nonzero eigenspace of the average.
set_option maxHeartbeats 600000 in
lemma exists_visible [CompleteSpace H] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (ρ : Representation ℂ G H) (hc : ∀ v, Continuous (fun g => ρ g v)) (hu : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (w : H) (hw : w ≠ 0) : ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
      (∀ g (v : H), v ∈ V → ρ g v ∈ V) ∧ ∃ v : H, v ∈ V ∧ inner ℂ w v ≠ 0 := by
  let A : G → H →L[ℂ] H := fun g => rankOne ℂ (ρ g w) (ρ g w)
  have hA : Continuous A := by
    simp only [A, rankOne_def', ← ContinuousLinearMap.toSpanSingletonLIE_apply]
    exact ((ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous.comp (hc w)).clm_comp
      ((innerSL ℂ).continuous.comp (hc w))
  let T := ∫ g, A g ∂μ
  have Ta (v : H) : T v = ∫ g, inner ℂ (ρ g w) v • ρ g w ∂μ :=
    ((ContinuousLinearMap.apply ℂ H v).integral_comp_comm (cint hA)).symm
  have hT : IsCompactOperator (T : H → H) := by
    let K := compactOperator (RingHom.id ℂ) H H
    have hk : IsClosed (K : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
    let F : G → K := fun g => ⟨A g, compact_rank (ρ g w)⟩
    have hf : Continuous F := hA.subtype_mk _
    let : CompleteSpace K := hk.completeSpace_coe
    have he := K.subtypeL.integral_comp_comm (cint (μ := μ) hf)
    change T = ((∫ g, F g ∂μ) : K).val at he
    exact he.symm ▸ (∫ g, F g ∂μ : K).property
  have hr (v : H) : Continuous (fun g => inner ℂ (ρ g w) v • ρ g w) :=
    ((hc w).inner continuous_const).smul (hc w)
  have hTs : T.toLinearMap.IsSymmetric := by
    intro v z
    let P : H →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ z).restrictScalars ℝ)
    have h1 := ((innerSL ℂ v).integral_comp_comm (cint (μ := μ) (hr z)))
    have h2 := (P.integral_comp_comm (cint (μ := μ) (hr v)))
    change inner ℂ (T v) z = inner ℂ v (T z)
    rw [Ta, Ta]
    have hp (u : H) : P u = inner ℂ u z := inner_conj_symm _ _
    rw [← hp]
    refine h2.symm.trans (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)) h1)
    change P (inner ℂ (ρ g w) v • ρ g w) = inner ℂ v (inner ℂ (ρ g w) z • ρ g w)
    rw [hp, inner_smul_left, inner_smul_right, inner_conj_symm]
    exact mul_comm _ _
  have hinner (g : G) (a b : H) : inner ℂ (ρ g a) (ρ g b) = inner ℂ a b :=
    (show H →ₗᵢ[ℂ] H from ⟨ρ g, hu g⟩).inner_map_map a b
  have hcomm (g : G) (v : H) : T (ρ g v) = ρ g (T v) := by
    let L : H →L[ℂ] H := (ρ g).mkContinuous 1 (by intro v; simp [hu])
    change T (ρ g v) = L (T v)
    rw [Ta, Ta, ← L.integral_comp_comm (cint (hr v))]
    rw [← integral_mul_left_eq_self (fun x => inner ℂ (ρ x w) (ρ g v) • ρ x w) g]
    apply integral_congr_ae
    filter_upwards with x
    change inner ℂ (ρ (g*x) w) (ρ g v) • ρ (g*x) w = L (inner ℂ (ρ x w) v • ρ x w)
    simp [L, map_mul, hinner]
  have hT0 : T ≠ 0 := by
    intro hz
    let P := Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
    have he := P.integral_comp_comm (cint (μ := μ) (hr w))
    rw [← Ta, hz, zero_apply, map_zero] at he
    have hpos : 0 < (∫ x, ‖inner ℂ (ρ x w) w‖ ^ 2 ∂μ) := by
      apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G))
      · exact ((hc w).inner continuous_const).norm.pow 2
      · exact HasCompactSupport.of_compactSpace _
      · intro x; positivity
      · have hh := norm_pos_iff.mpr hw
        simp [inner_self_eq_norm_sq_to_K, hh.ne']
    apply hpos.ne'
    refine (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)).trans he
    change _ = Complex.re (inner ℂ w (inner ℂ (ρ g w) w • ρ g w))
    rw [inner_smul_right, show inner ℂ w (ρ g w) = star (inner ℂ (ρ g w) w) from (inner_conj_symm _ _).symm, re_mul_star]
  classical
  have hex : ∃ c : ℂ, c ≠ 0 ∧ ∃ v : H, v ≠ 0 ∧ T v = c • v := by
    by_contra! nh
    let S := ⨆ c : ℂ, Module.End.eigenspace T.toLinearMap c
    have hle : S ≤ LinearMap.ker T.toLinearMap := by
      apply iSup_le
      intro c v hv
      change T v = 0
      have he := Module.End.mem_eigenspace_iff.mp hv
      by_cases h : c = 0
      · simpa [h] using he
      · have hz : v = 0 := by by_contra vn; exact nh c h v vn he
        simp [hz]
    have horth := T.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTs
    have hbot : (LinearMap.ker T.toLinearMap)ᗮ = ⊥ :=
      bot_unique ((Submodule.orthogonal_le hle).trans_eq horth)
    have hclosed : IsClosed (LinearMap.ker T.toLinearMap : Set H) := isClosed_eq T.continuous continuous_const
    have htop : LinearMap.ker T.toLinearMap = ⊤ := by
      have he := Submodule.orthogonal_orthogonal_eq_closure (LinearMap.ker T.toLinearMap)
      rw [hbot, Submodule.bot_orthogonal_eq_top] at he
      have hh := congrArg (fun K : Submodule ℂ H => (K : Set H)) he
      change Set.univ = closure (LinearMap.ker T.toLinearMap : Set H) at hh
      rw [hclosed.closure_eq] at hh
      exact SetLike.coe_injective hh.symm
    exact hT0 (ContinuousLinearMap.ext fun v => by
      have hm : v ∈ LinearMap.ker T.toLinearMap := htop ▸ Submodule.mem_top
      exact hm)
  obtain ⟨c,hc0,v,hv,he⟩ := hex
  let V := Module.End.eigenspace T.toLinearMap c
  have hV (g : G) (v : H) (hm : v ∈ V) : ρ g v ∈ V := by
    apply Module.End.mem_eigenspace_iff.mpr
    change T (ρ g v) = c • ρ g v
    rw [hcomm, show T v = c • v from Module.End.mem_eigenspace_iff.mp hm, map_smul]
  refine ⟨V,T.finite_dimensional_eigenspace hT c hc0,hV,?_⟩
  have h : ∃ g, inner ℂ (ρ g w) v ≠ 0 := by
    by_contra! nh
    have hz : T v = 0 := by simp [Ta, nh]
    exact (smul_ne_zero hc0 hv) (he.symm.trans hz)
  obtain ⟨g,hg⟩ := h
  refine ⟨ρ g⁻¹ v, hV _ _ (Module.End.mem_eigenspace_iff.mpr he), ?_⟩
  simpa only [← hinner g w (ρ g⁻¹ v), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] using hg
end

section
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
lemma repr_inner (ρ : Representation ℂ G H) (hu : ∀ g v, ‖ρ g v‖ = ‖v‖) (g : G) (a b : H) :
    inner ℂ a (ρ g b) = inner ℂ (ρ g⁻¹ a) b := by
  have hi := (show H →ₗᵢ[ℂ] H from ⟨ρ g, hu g⟩).inner_map_map (ρ g⁻¹ a) b
  change inner ℂ (ρ g (ρ g⁻¹ a)) (ρ g b) = _ at hi
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] using hi

set_option maxHeartbeats 800000 in
lemma visible_irred [TopologicalSpace G] (ρ : Representation ℂ G H) (hc : ∀ v, Continuous (fun g => ρ g v))
    (hu : ∀ g v, ‖ρ g v‖ = ‖v‖) (w : H)
    (hex : ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
      (∀ g (v : H), v ∈ V → ρ g v ∈ V) ∧ ∃ v : H, v ∈ V ∧ inner ℂ w v ≠ 0) :
    ∃ (n : ℕ) (σ : Representation ℂ G (EuclideanSpace ℂ (Fin n)))
      (J : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H), σ.IsIrreducible ∧
      (∀ v, Continuous (fun g => σ g v)) ∧
      (∀ g v, ‖σ g v‖ = ‖v‖) ∧
      (∀ g v, J (σ g v) = ρ g (J v)) ∧ ∃ v, inner ℂ w (J v) ≠ 0 := by
  classical
  let P (V : Submodule ℂ H) := FiniteDimensional ℂ V ∧
      (∀ g (v : H), v ∈ V → ρ g v ∈ V) ∧ ∃ v : H, v ∈ V ∧ inner ℂ w v ≠ 0
  let Q (d : ℕ) := ∃ V : Submodule ℂ H, P V ∧ Module.finrank ℂ V = d
  have he : ∃ d, Q d := by
    obtain ⟨V,hV⟩ := hex
    exact ⟨_, V,hV,rfl⟩
  obtain ⟨V,⟨hfd,hV,v,hv,hvv⟩,hd⟩ := Nat.find_spec he
  let : FiniteDimensional ℂ V := hfd
  let n := Module.finrank ℂ V
  let e : V ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := (stdOrthonormalBasis ℂ V).repr
  let J : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H := V.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let R := ρ.subrepresentation V hV
  let σ : Representation ℂ G (EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun g => e.toLinearEquiv.toLinearMap.comp ((R g).comp e.symm.toLinearEquiv.toLinearMap)
      map_one' := by ext z; simp
      map_mul' := fun g h => by ext z; simp [map_mul, Module.End.mul_apply] }
  have hJ (g : G) (z : EuclideanSpace ℂ (Fin n)) : J (σ g z) = ρ g (J z) := by
    change ((e.symm (e (R g (e.symm z))) : V) : H) = _
    rw [e.symm_apply_apply]
    rfl
  have hcσ (z : EuclideanSpace ℂ (Fin n)) : Continuous (fun g => σ g z) :=
    J.isometry.isEmbedding.continuous_iff.mpr (by simpa only [Function.comp_def, hJ] using hc (J z))
  have huσ (g : G) (z : EuclideanSpace ℂ (Fin n)) : ‖σ g z‖ = ‖z‖ := by
    rw [← J.norm_map, hJ, hu, J.norm_map]
  have htest : ∃ z, inner ℂ w (J z) ≠ 0 := ⟨e ⟨v,hv⟩, by simpa [J] using hvv⟩
  refine ⟨n,σ,J,?_,hcσ,huσ,hJ,htest⟩
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    obtain ⟨z,hz⟩ := htest
    exact ⟨⟨z,0,fun h => hz (by simp [h])⟩⟩
  have : Nontrivial (Subrepresentation σ) := by
    obtain ⟨z,hz⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin n))
    refine ⟨⟨⊥,⊤,fun h => hz ?_⟩⟩
    have hz' : z ∈ (⊤ : Subrepresentation σ) := Submodule.mem_top
    have hzb : z ∈ (⊥ : Subrepresentation σ) := h.symm ▸ hz'
    change z ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) at hzb
    simpa using hzb
  constructor
  intro S
  by_contra! hS
  let U := S.toSubmodule
  have hu0 : U ≠ ⊥ := fun h => hS.1 (Subrepresentation.toSubmodule_injective h)
  have hu1 : U ≠ ⊤ := fun h => hS.2 (Subrepresentation.toSubmodule_injective h)
  have hsU : ∀ g (z : EuclideanSpace ℂ (Fin n)), z ∈ U → σ g z ∈ U :=
    fun g _ hz => S.apply_mem_toSubmodule g hz
  have hsO : ∀ g (z : EuclideanSpace ℂ (Fin n)), z ∈ Uᗮ → σ g z ∈ Uᗮ := by
    intro g z hz
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    rw [repr_inner σ huσ]
    exact (Submodule.mem_orthogonal _ _).mp hz _ (hsU _ _ hx)
  have small (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hW : W ≠ ⊤)
      (hsW : ∀ g z, z ∈ W → σ g z ∈ W) (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ W) :
      inner ℂ w (J z) = 0 := by
    by_contra hn
    let W' := W.map J.toLinearMap
    let j := Submodule.equivMapOfInjective J.toLinearMap J.injective W
    have hm : Module.finrank ℂ W' = Module.finrank ℂ W := j.finrank_eq.symm
    have hlt : Module.finrank ℂ W < n := by
      have hh := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
      simpa using hh
    have hwP : P W' := by
      refine ⟨FiniteDimensional.of_injective j.symm.toLinearMap j.symm.injective,?_,J z,Submodule.mem_map_of_mem hz,hn⟩
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨σ g x,hsW _ _ hx,hJ _ _⟩
    exact (not_lt_of_ge (Nat.find_min' he ⟨W',hwP,rfl⟩)) (by simpa only [hm, ← hd] using hlt)
  have hO : Uᗮ ≠ ⊤ := fun h => hu0 ((Submodule.orthogonal_eq_top_iff (K := U)).mp h)
  obtain ⟨z,hz⟩ := htest
  have hs : z ∈ U ⊔ Uᗮ := (U.isCompl_orthogonal.sup_eq_top).symm ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hs
  apply hz
  rw [←hab, map_add, inner_add_right, small U hu1 hsU _ ha, small Uᗮ hO hsO _ hb, add_zero]
end

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
lemma right_inv (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsMulRightInvariant := by
  constructor
  intro g
  let ν := μ.map (fun x => x*g)
  have : IsProbabilityMeasure ν := ⟨by
    change μ.map (fun x => x*g) Set.univ = 1
    rw [Measure.map_apply (show Measurable (fun x : G => x*g) from (continuous_id.mul continuous_const).measurable) MeasurableSet.univ]
    simp⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ
lemma inv_inv (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  constructor
  have : IsProbabilityMeasure μ.inv := ⟨by simp [Measure.inv, Measure.map_apply continuous_inv.measurable MeasurableSet.univ]⟩
  have : μ.inv.IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ.inv μ
end

section
variable {G : Type*} [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
noncomputable def incl : Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f.val, Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
    intro f
    rw [one_mul]
    change (eLpNorm f 1 μ).toReal ≤ (eLpNorm f 2 μ).toReal
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)))
variable [TopologicalSpace G] [BorelSpace G] [CompactSpace G]
lemma incl_toLp (c : C(G, ℂ)) : incl ((ContinuousMap.toLp 2 μ ℂ) c) = (ContinuousMap.toLp 1 μ ℂ) c := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ c).trans (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ c).symm
lemma incl_dense [T2Space G] [μ.WeaklyRegular] : DenseRange (incl (μ := μ)) := by
  intro x
  apply closure_mono _ (ContinuousMap.toLp_denseRange ℂ μ (p := 1) ℂ (by norm_num) x)
  rintro _ ⟨c,rfl⟩
  exact ⟨_, incl_toLp c⟩
end

lemma separ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Submodule ℂ E} (hc : IsClosed (M : Set E)) (ht : M ≠ ⊤) :
    ∃ L : E →L[ℂ] ℂ, (∀ x ∈ M, L x = 0) ∧ L ≠ 0 := by
  let : Fact (IsClosed (M : Set E)) := ⟨hc⟩
  obtain ⟨x,hx⟩ : ∃ x, x ∉ M := by
    by_contra! hn
    exact ht (eq_top_iff.mpr fun x _ => hn x)
  have hx' : M.mkQL x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero M).mp hx
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx'
  refine ⟨L.comp M.mkQL,fun x hx => ?_,fun he => hL (DFunLike.congr_fun he x)⟩
  change L (M.mkQ x) = 0
  rw [show M.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero]

noncomputable def cstar : ℂ →L⋆[ℂ] ℂ :=
  { toLinearMap := { toFun := star, map_add' := map_add (starRingEnd ℂ), map_smul' := fun c x => map_mul (starRingEnd ℂ) c x }
    cont := continuous_star }
lemma cstarLp_inv {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    (cstar.compLpL p μ) ((cstar.compLpL p μ) f) = f := by
  apply Lp.ext
  filter_upwards [cstar.coeFn_compLpL f, cstar.coeFn_compLpL ((cstar.compLpL p μ) f)] with x h1 h2
  change (cstar.compLpL p μ) ((cstar.compLpL p μ) f) x = f x
  rw [h2, h1]
  exact star_star _

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
lemma cstar_lt [μ.IsMulLeftInvariant] (g : G) (f : Lp ℂ 1 μ) :
    cstar.compLpL 1 μ (lt g f) = lt g (cstar.compLpL 1 μ f) := by
  apply Lp.ext
  filter_upwards [cstar.coeFn_compLpL (lt g f), Lp.coeFn_compMeasurePreserving f (mpL (μ := μ) g),
    Lp.coeFn_compMeasurePreserving (cstar.compLpL 1 μ f) (mpL (μ := μ) g),
    (mpL (μ := μ) g).quasiMeasurePreserving.ae (cstar.coeFn_compLpL f)] with x h₁ h₂ h₃ h₄
  change cstar.compLpL 1 μ (lt g f) x = lt g (cstar.compLpL 1 μ f) x
  rw [h₁, show lt g f x = f (g⁻¹*x) from h₂,
    show lt g (cstar.compLpL 1 μ f) x = cstar.compLpL 1 μ f (g⁻¹*x) from h₃]
  exact h₄.symm
end

lemma rep_kernel {G I H : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (ρ : Representation ℂ G H) (σ : Representation ℂ G (EuclideanSpace ℂ (Fin n)))
    (J : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) (hJ : ∀ g v, J (σ g v) = ρ g (J v))
    (hu : ∀ g v, ‖σ g v‖ = ‖v‖)
    (w : H) (hvis : ∃ z, inner ℂ w (J z) ≠ 0) (f : I → Lp ℂ 1 μ)
    (hint : ∀ i v, Integrable (fun x => f i x • σ x v) μ)
    (hint' : ∀ i v, Integrable (fun x => (cstar.compLpL 1 μ (f i)) x * inner ℂ w (ρ x⁻¹ v)) μ)
    (hz : ∀ i (v : H), (∫ x, (cstar.compLpL 1 μ (f i)) x * inner ℂ w (ρ x⁻¹ v) ∂μ) = 0) :
    ∃ v, v ≠ 0 ∧ ∀ i, gelfandApply σ (f i) v = 0 := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := (innerSL ℂ w).comp J.toContinuousLinearMap
  let v := (toDual ℂ _).symm L
  have hv (z : EuclideanSpace ℂ (Fin n)) : inner ℂ v z = inner ℂ w (J z) := toDual_symm_apply
  have hv0 : v ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := hvis
    exact hz (by simpa [h] using (hv z).symm)
  refine ⟨v,hv0,fun i => ?_⟩
  let a := gelfandApply σ (f i) v
  suffices inner ℂ a a = 0 by exact inner_self_eq_zero.mp this
  change (innerSL ℂ a) (∫ x, f i x • σ x v ∂μ) = 0
  rw [← (innerSL ℂ a).integral_comp_comm (hint i v)]
  let C := Complex.conjCLE.toContinuousLinearMap
  have he := C.integral_comp_comm (hint' i (J a))
  rw [hz, map_zero] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [cstar.coeFn_compLpL (f i)] with x hx
  change inner ℂ a (f i x • σ x v) = star ((cstar.compLpL 1 μ (f i)) x * inner ℂ w (ρ x⁻¹ (J a)))
  rw [hx, inner_smul_right, ← hJ, ← hv, star_mul, repr_inner σ hu]
  change f i x * inner ℂ (σ x⁻¹ a) v = star (inner ℂ v (σ x⁻¹ a)) * star (star (f i x))
  rw [star_star, show star (inner ℂ v (σ x⁻¹ a)) = inner ℂ (σ x⁻¹ a) v from inner_conj_symm _ _, mul_comm]

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
set_option maxHeartbeats 1000000 in
lemma nondense_kernel {I : Type*} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    [μ.IsOpenPosMeasure] [IsProbabilityMeasure μ] [μ.WeaklyRegular] [μ.InnerRegularCompactLTTop]
    (f : I → Lp ℂ 1 μ)
    (hd : ¬ Dense (↑(Submodule.span ℂ (Set.range (fun p : G × I => leftTranslate p.1 (f p.2)))) : Set (Lp ℂ 1 μ))) :
    ∃ (n : ℕ) (σ : Representation ℂ G (EuclideanSpace ℂ (Fin n))),
      (∀ v, Continuous (fun g => σ g v)) ∧ (∀ g v, ‖σ g v‖ = ‖v‖) ∧ σ.IsIrreducible ∧
      ∃ v, v ≠ 0 ∧ ∀ i, gelfandApply σ (f i) v = 0 := by
  let S := Submodule.span ℂ (Set.range (fun p : G × I => leftTranslate p.1 (f p.2)))
  let M := S.topologicalClosure
  have hM : M ≠ ⊤ := by
    intro H
    apply hd
    intro x
    change x ∈ M
    rw [H]
    exact Submodule.mem_top
  obtain ⟨L,hL,hL0⟩ := separ S.isClosed_topologicalClosure hM
  let c := cstar.compLpL 1 μ
  let K : Lp ℂ 1 μ →L[ℂ] ℂ := cstar.comp (L.comp c)
  have hK (g : G) (i : I) : K (lt g (c (f i))) = 0 := by
    change cstar (L (c (lt g (c (f i))))) = 0
    rw [cstar_lt, cstarLp_inv]
    have hm : (lt g (f i)) ∈ M := S.le_topologicalClosure (Submodule.subset_span ⟨(g,i),rfl⟩)
    rw [hL _ hm, map_zero]
  have hK0 : K ≠ 0 := by
    intro hz
    apply hL0
    ext h
    have he := DFunLike.congr_fun hz (c h)
    change cstar (L (c (c h))) = 0 at he
    rw [cstarLp_inv] at he
    exact (map_eq_zero_iff cstar Complex.isometry_conj.injective).mp he
  let B := K.comp incl
  have hB0 : B ≠ 0 := by
    intro hz
    apply hK0
    ext q
    exact (incl_dense (μ := μ)).induction_on q (isClosed_eq K.continuous continuous_const)
      (fun h => DFunLike.congr_fun hz h)
  let H := Lp ℂ 2 μ
  let w : H := (toDual ℂ H).symm B
  have hw (v : H) : inner ℂ w v = B v := toDual_symm_apply
  have hw0 : w ≠ 0 := by
    intro hz
    apply hB0
    ext v
    change B v = 0
    rw [← hw, hz, inner_zero_left]
  let ρ : Representation ℂ G H := rr
  have hc : ∀ v : H, Continuous (fun g => ρ g v) := rt_cont (by norm_num)
  have hu (g : G) (v : H) : ‖ρ g v‖ = ‖v‖ := (rt g).norm_map v
  obtain ⟨n,σ,J,hi,hcσ,huσ,hJ,hvis⟩ := visible_irred ρ hc hu w (exists_visible (μ := μ) ρ hc hu w hw0)
  have hcr (v : H) : Continuous (fun x : G => rt x⁻¹ (incl v)) := (rt_cont (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (incl v)).comp continuous_inv
  have hr (i : I) (v : H) : Integrable (fun x => c (f i) x • rt x⁻¹ (incl v)) μ :=
    int_smul_orbit _ _ (hcr v) ‖incl v‖ (fun x => ((rt x⁻¹).norm_map _).le)
  have he (g : G) (v : H) : incl (ρ g v) = rt g (incl v) := rfl
  have hco (g : G) (v : H) : K (rt g (incl v)) = inner ℂ w (ρ g v) := by
    rw [← he, hw]
    rfl
  have hai (i : I) (v : H) : Integrable (fun x => c (f i) x * inner ℂ w (ρ x⁻¹ v)) μ := by
    have hh := K.integrable_comp (hr i v)
    simpa only [Function.comp_def, map_smul, smul_eq_mul, hco] using hh
  have haz (i : I) (v : H) : (∫ x, c (f i) x * inner ℂ w (ρ x⁻¹ v) ∂μ) = 0 := by
    have hh := K.integral_comp_comm (hr i v)
    rw [convol_eq] at hh
    have hl : Integrable (fun x : G => incl v x • lt x (c (f i))) μ :=
      int_smul_orbit _ _ (lt_cont (by norm_num) _) ‖c (f i)‖ (fun x => ((lt x).norm_map _).le)
    rw [← K.integral_comp_comm hl] at hh
    simp only [map_smul, hK, smul_zero, integral_zero] at hh
    simpa only [smul_eq_mul, hco] using hh
  obtain ⟨v,hv,hzero⟩ := rep_kernel ρ σ J hJ huσ w hvis f
    (fun i v => int_smul_orbit (f i) _ (hcσ v) ‖v‖ (fun x => (huσ x v).le)) hai haz
  exact ⟨n,σ,hcσ,huσ,hi,v,hv,hzero⟩
end
end OMA.Taub

open OMA.Taub

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_162951.main := by
  intro G I _ _ _ _ _ _ _ hG f
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G)))⟩
  have : μ.IsMulRightInvariant := right_inv μ
  have : μ.IsInvInvariant := inv_inv μ
  constructor
  · intro h
    by_contra hd
    obtain ⟨n,σ,hc,hu,hi,v,hv,hz⟩ := nondense_kernel (μ := μ) f hd
    exact hv (h n σ hc hu hi v hz)
  · intro h n ρ hc hu hi v hv
    exact dense_kernel f h n ρ hc hu v hv
