import OMAReductions.R_wp_weinstein_conjecture_R1
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @longvvy

/-!
The map v ↦ dα(v, ·) + α(v)α is invertible in each chart. Inverting it against α
gives C¹ regularity of the specified field. Local ODE solutions and compactness then
give a global continuous flow F. For a compatible metric d, the distance used below is

  D(x,y) = sup_{s ≥ 0} exp(-s) min(d(F s x, F s y), 1).

Shifting both orbits forward by t ≥ 0 multiplies this bound by at most exp(t).
-/

open OMA.S_wp_weinstein_conjecture OMA.R_wp_weinstein_conjecture_R1
open Manifold Set Function Filter Metric
open scoped ContDiff Topology Manifold
noncomputable section
namespace ReebFlow

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def skew (A : E → E →L[ℝ] ℝ) (z v w : E) : ℝ :=
  fderiv ℝ A z v w - fderiv ℝ A z w v

/-- The Hessian of a change of coordinates cancels after antisymmetrizing. -/
private lemma skew_pull {A B : E → E →L[ℝ] ℝ} {g : E → E} {z : E}
    (ha : ContDiffAt ℝ ∞ A (g z)) (hg : ContDiffAt ℝ ∞ g z)
    (he : B =ᶠ[𝓝 z] fun u => (A (g u)).comp (fderiv ℝ g u)) (v w : E) :
    skew B z v w = skew A (g z) (fderiv ℝ g z v) (fderiv ℝ g z w) := by
  have hg' := hg.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr (le_top (a := (1+1 : ℕ∞))))
  have hd := ((ha.differentiableAt (by simp)).hasFDerivAt.comp z
    (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp
      (hg'.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hg.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
  unfold skew
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  change A (g z) (fderiv ℝ (fderiv ℝ g) z v w) +
      fderiv ℝ A (g z) (fderiv ℝ g z v) (fderiv ℝ g z w) -
      (A (g z) (fderiv ℝ (fderiv ℝ g) z w v) +
       fderiv ℝ A (g z) (fderiv ℝ g z w) (fderiv ℝ g z v)) = _
  rw [hs v w, add_sub_add_left_eq_sub]

private def systemMap (A : E → E →L[ℝ] ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ A z - (fderiv ℝ A z).flip + (A z).smulRight (A z)

private lemma system_apply (A : E → E →L[ℝ] ℝ) (z v w : E) :
    systemMap A z v w = skew A z v w + A z v * A z w := rfl

variable [FiniteDimensional ℝ E]

private lemma system_inv (A : E → E →L[ℝ] ℝ) (z : E)
    (h : ∀ v, A z v = 0 → (∀ w, A z w = 0 → skew A z v w = 0) → v = 0) :
    (systemMap A z).IsInvertible := by
  let L := (systemMap A z).toLinearMap
  have hi : Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro v hv
    have hh (w) : skew A z v w + A z v * A z w = 0 :=
      (system_apply A z v w).symm.trans (DFunLike.congr_fun hv w)
    have hz : A z v = 0 := by simpa [skew] using hh v
    exact h v hz (fun w _ => by simpa [hz] using hh w)
  have he : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  exact ⟨(LinearEquiv.ofBijective L ⟨hi, hb⟩).toContinuousLinearEquiv, rfl⟩

set_option maxHeartbeats 600000 in
private lemma coord_regular {A : E → E →L[ℝ] ℝ} {z : E} {V : E → E}
    (ha : ContDiffAt ℝ ∞ A z)
    (hi : ∀ᶠ u in 𝓝 z, (systemMap A u).IsInvertible)
    (he : ∀ᶠ u in 𝓝 z, systemMap A u (V u) = A u) :
    ContDiffAt ℝ 1 V z := by
  have hd := ha.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr (le_top (a := (1+1 : ℕ∞))))
  have ha' : ContDiffAt ℝ 1 A z := ha.of_le (by simp)
  have hL : ContDiffAt ℝ 1 (systemMap A) z := by
    have flipCont : ContDiff ℝ 1 (fun B : E →L[ℝ] E →L[ℝ] ℝ => B.flip) := by
      apply contDiff_clm_apply_iff.mpr
      intro x
      apply contDiff_clm_apply_iff.mpr
      intro y
      exact (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
    exact (hd.sub (flipCont.contDiffAt.comp z hd)).add (ha'.smulRight ha')
  have hcont := (hi.self_of_nhds.contDiffAt_map_inverse.comp z hL).clm_apply ha'
  apply hcont.congr_of_eventuallyEq
  filter_upwards [he, hi] with u hu h
  exact ((ContinuousLinearMap.IsInvertible.inverse_apply_eq h).mpr hu.symm).symm

end Linear

section Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]


private def coord (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (p : M) (z : E) : E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) ((extChartAt 𝓘(ℝ, E) p).symm z)
    (X ((extChartAt 𝓘(ℝ, E) p).symm z))

omit [CompleteSpace E] in
private lemma coord_smooth (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (hv : ∀ p, ContDiffAt ℝ 1 (coord X p) (extChartAt 𝓘(ℝ, E) p p)) :
    ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 1
      (fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  intro p
  rw [Bundle.contMDiffAt_section]
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (coord X p ∘ extChartAt 𝓘(ℝ, E) p) p :=
    (contMDiffAt_iff_contDiffAt.mpr (hv p)).comp p (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))
  apply h.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p] with y hy
  simp only [comp_apply, coord]
  refine Eq.trans ?_ (congrArg (fun q => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) q) (X q))
    ((extChartAt 𝓘(ℝ, E) p).left_inv hy).symm)
  change tangentCoordChange 𝓘(ℝ, E) y p y (X y) = _
  rw [extChartAt_source] at hy
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy]
  rfl

/-- Local flow with initial condition as a parameter. -/
private lemma localFlow (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (hv : ∀ p, ContDiffAt ℝ 1 (coord X p) (extChartAt 𝓘(ℝ, E) p p)) (p : M) :
    ∃ (f : M × ℝ → M) (ε : ℝ), 0 < ε ∧ ∀ᶠ x in 𝓝 p,
      f (x, 0) = x ∧ IsMIntegralCurveOn (fun t => f (x,t)) X (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε, ContinuousAt f (x,t) := by
  obtain ⟨δ, hδ, a, r, L, K, hr, h⟩ := IsPicardLindelof.of_contDiffAt_one (hv p)
  obtain ⟨g, hg, hc⟩ := (h 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hg hc
  let e := extChartAt 𝓘(ℝ, E) p
  let T : M × ℝ → E × ℝ := fun q => (e q.1, q.2)
  let U := closedBall (e p) (r : ℝ) ×ˢ Icc (-δ) δ
  have hp : U ∈ 𝓝 (T (p,0)) := prod_mem_nhds
    (closedBall_mem_nhds _ (by exact_mod_cast hr)) (Icc_mem_nhds (neg_neg_of_pos hδ) hδ)
  have hT : ∀ᶠ q in 𝓝 (p,(0:ℝ)), ContinuousAt T q ∧ q.1 ∈ e.source := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p)]
      with q hq
    exact ⟨((continuousAt_extChartAt' hq).comp continuousAt_fst).prodMk_nhds continuousAt_snd, hq⟩
  have hg0 : g (T (p,0)) = e p := (hg _ (mem_of_mem_nhds hp).1).1
  have ht := hT.self_of_nhds.1
  have htgt : ∀ᶠ q in 𝓝 (p,(0:ℝ)), g (T q) ∈ e.target :=
    ((hc.continuousAt hp).comp ht).eventually (by
      rw [comp_apply, hg0]
      exact extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) p)
  have hall := hT.and ((ht.eventually (eventually_mem_nhds_iff.mpr hp)).and htgt)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall
  obtain ⟨s, hs, v, hv', hall⟩ := hall
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.mp (show {t | v t} ∈ 𝓝 (0:ℝ) from hv')
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hεv
  refine ⟨e.symm ∘ g ∘ T, ε, hε, ?_⟩
  filter_upwards [hs] with x hx
  have h₀ := hall hx (y := 0) (hεv ⟨neg_neg_of_pos hε,hε⟩)
  have hx' : e x ∈ closedBall (e p) (r : ℝ) := (mem_of_mem_nhds h₀.2.1).1
  refine ⟨congrArg e.symm (hg _ hx').1 |>.trans (e.left_inv h₀.1.2), ?_, ?_⟩
  · intro t ht'
    obtain ⟨_, hu, he⟩ := hall hx (y := t) (hεv ht')
    have hi : Icc (-δ) δ ∈ 𝓝 t :=
      by
        apply mem_of_superset (isOpenMap_snd.image_mem_nhds (show U ∈ 𝓝 (e x,t) from hu))
        rintro _ ⟨q,hq,rfl⟩
        exact hq.2
    have hg' := ((hg _ hx').2 t (mem_of_mem_nhds hi)).hasDerivAt hi
    have hd := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds he)).mdifferentiableAt one_ne_zero
    have hh := hd.hasMFDerivAt.comp t hg'.hasFDerivAt.hasMFDerivAt
    have inv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := p) he
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at inv
    apply HasMFDerivAt.hasMFDerivWithinAt
    have heq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (g (T (x,t)))).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (coord X p (g (e x,t))) : ℝ →L[ℝ] E) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (X (e.symm (g (e x,t)))) := by
      apply ContinuousLinearMap.ext
      intro u
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (g (T (x,t))) (u • coord X p (g (e x,t))) =
        u • X (e.symm (g (e x,t)))
      refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (g (T (x,t)))) u
        (coord X p (g (e x,t)))).trans ?_
      exact congrArg (u • ·) (DFunLike.congr_fun inv (X (e.symm (g (e x, t)))))
    exact (congrArg (HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (e.symm ∘ (fun s => g (e x,s))) t) heq).mp hh
  · intro t ht'
    obtain ⟨hT', hu, he⟩ := hall hx (y := t) (hεv ht')
    exact ContinuousAt.comp (f := g ∘ T) (continuousAt_extChartAt_symm'' he)
      ((hc.continuousAt hu).comp hT'.1)

variable [T2Space M] [CompactSpace M]

/-- A tube about the zero-time slice gives a common existence interval. -/
private lemma flow (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (hv : ∀ p, ContDiffAt ℝ 1 (coord X p) (extChartAt 𝓘(ℝ, E) p p)) :
    ∃ F : ℝ → M → M, (∀ p, F 0 p = p) ∧ (∀ s t p, F (s+t) p = F s (F t p)) ∧
      (∀ p, IsMIntegralCurve (fun t => F t p) X) ∧ Continuous (uncurry F) := by
  have hs := coord_smooth X hv
  let good := fun (f : M × ℝ → M) (ε : ℝ) (x : M) =>
    f (x,0) = x ∧ IsMIntegralCurveOn (fun t => f (x,t)) X (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε, ContinuousAt f (x,t)
  let U : Set (M × ℝ) := {q | ∃ f ε, q.2 ∈ Ioo (-ε) ε ∧ ∀ᶠ x in 𝓝 q.1, good f ε x}
  have hc : (univ : Set M) ×ˢ ({0} : Set ℝ) ⊆ interior U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    obtain ⟨f, ε, hε, h⟩ := localFlow X hv x
    rw [mem_interior_iff_mem_nhds]
    have hg : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, good f ε z := eventually_eventually_nhds.mpr h
    have hI : Ioo (-ε) ε ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) hε
    filter_upwards [prod_mem_nhds hg hI] with q hq
    exact ⟨f,ε,hq.2,hq.1⟩
  obtain ⟨u,v,_,ho,hu,hv',hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior hc
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hv' (mem_singleton (0:ℝ))))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hd
  have hu' (x : M) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (x,t) ∈ U :=
    interior_subset (hsub ⟨hu (mem_univ x),hd ht⟩)
  have short (x : M) : ∃ γ, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ioo (-δ/2) (δ/2)) := by
    obtain ⟨f, ε, ht, hf⟩ := hu' x (δ/2) ⟨by linarith, by linarith⟩
    have hr : δ/2 < ε := ht.2
    have hg := hf.self_of_nhds
    exact ⟨fun t => f (x,t),hg.1,hg.2.1.mono (Ioo_subset_Ioo (by linarith) hr.le)⟩
  simp only [neg_div] at short
  choose γ hγ hi using exists_isMIntegralCurve_of_isMIntegralCurveOn hs (half_pos hδ) short
  let F (t : ℝ) (x : M) := γ x t
  have add (s t : ℝ) (x : M) : F (s+t) x = F s (F t x) := by
    have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hs
      ((hi x).comp_add t) (hi (F t x)) (by simp [F, hγ])
    exact congrFun h s
  refine ⟨F,hγ,add,hi,?_⟩
  have cont (x : M) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      ContinuousAt (uncurry F) (t,x) := by
    obtain ⟨f, ε, ht', hf⟩ := hu' x t ht
    have hp : 0 < ε := by have := ht'.1; have := ht'.2; linarith
    have hloc := (hf.self_of_nhds.2.2 t ht').comp (f := Prod.swap)
      (continuous_swap.continuousAt (x := (t,x)))
    apply hloc.congr_of_eventuallyEq
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht') hf] with q hq
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (show (0:ℝ) ∈ Ioo (-ε) ε from ⟨by linarith,hp⟩) hs
      ((hi q.2).isMIntegralCurveOn _) hq.2.2.1 ((hγ _).trans hq.2.1.symm) hq.1
  have slices (t : ℝ) : Continuous (F t) := by
    obtain ⟨n,hn⟩ := (((tendsto_const_nhds (x := t)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ) |>.and (eventually_gt_atTop 0)).exists
    let d := t / (n : ℝ)
    have hd' : Continuous (F d) := continuous_iff_continuousAt.mpr fun x =>
      (cont x d hn.1).comp (f := fun y => (d,y)) (continuousAt_const.prodMk continuousAt_id)
    have hmul (m : ℕ) : Continuous (F (m*d)) := by
      induction m with
      | zero => simpa [show F 0 = id from funext hγ] using (continuous_id : Continuous (id : M → M))
      | succ m ih =>
        push_cast
        rw [add_mul,one_mul,show F (m*d+d) = F (m*d) ∘ F d from funext (add _ _)]
        exact ih.comp hd'
    have hnd : (n:ℝ)*d = t := mul_div_cancel₀ _ (by exact_mod_cast hn.2.ne')
    exact hnd ▸ hmul n
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  let g : ℝ × M → ℝ × M := fun q => (q.1-t,F t q.2)
  have hg : Continuous g := (continuous_fst.sub continuous_const).prodMk
    ((slices t).comp continuous_snd)
  have h0 : ContinuousAt (uncurry F) (g (t,x)) := by
    simp only [g,sub_self]
    exact cont _ _ ⟨by linarith,hδ⟩
  have he : uncurry F ∘ g = uncurry F := by
    funext q
    simp [uncurry,g,← add]
  exact he ▸ (h0.comp (f := g) hg.continuousAt)

end Flow

section Distance
variable {P : Type} [MetricSpace P]

/-- Future displacement with discount u = exp(-time). At u = 0 the bounded
distance forces continuity even if the orbits have no limits. -/
private def cost (F : ℝ → P → P) (p : P × P) (u : ℝ) : ℝ :=
  u * min (dist (F (-Real.log u) p.1) (F (-Real.log u) p.2)) 1

private lemma contCost (F : ℝ → P → P) (hc : Continuous (uncurry F)) :
    Continuous (uncurry (cost F)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨x,y⟩,u⟩
  by_cases hu : u = 0
  · subst u
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (f := fun p : (P × P) × ℝ =>
      dist (uncurry (cost F) p) (uncurry (cost F) ((x,y),0))) (g := fun p => |p.2|) ?_ ?_
    · intro p
      simp only [uncurry, cost, zero_mul, dist_zero_right, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_of_nonneg (le_min dist_nonneg zero_le_one)]
        exact min_le_right ..)
    · simpa using (continuous_snd.abs.continuousAt
        (x := ((x,y),(0:ℝ)))).tendsto
  · have ht : ContinuousAt (fun p : (P × P) × ℝ => -Real.log p.2) ((x,y),u) :=
      (continuousAt_snd.log hu).neg
    exact continuousAt_snd.mul (((hc.continuousAt.comp
      (ht.prodMk_nhds continuousAt_fst.fst)).dist (hc.continuousAt.comp
      (ht.prodMk_nhds continuousAt_fst.snd))).min continuousAt_const)

private lemma adapted (F : ℝ → P → P) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s t x, F (s+t) x = F s (F t x)) (hc : Continuous (uncurry F)) :
    ∃ D : P → P → ℝ,
      Continuous (fun v : ℝ × P => D (F v.1 v.2) v.2) ∧
      (∀ p, D p p = 0) ∧ (∀ x y, D x y ≤ 0 → x = y) ∧
      (∀ x y z, D x z ≤ D x y + D y z) ∧
      (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
        ∀ x y, D (F t x) (F t y) ≤ C * D x y) := by
  let K := Icc (0 : ℝ) 1
  let D (x y : P) := sSup (cost F (x,y) '' K)
  have h1 : (1:ℝ) ∈ K := ⟨zero_le_one, le_rfl⟩
  have leD (x y : P) {u} (hu : u ∈ K) : cost F (x,y) u ≤ D x y := by
    apply le_csSup _ (mem_image_of_mem _ hu)
    refine ⟨1, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (mul_le_of_le_one_right hv.1 (min_le_right ..)).trans hv.2
  have Dle (x y : P) (a : ℝ) (ha : ∀ u ∈ K, cost F (x,y) u ≤ a) : D x y ≤ a := by
    apply csSup_le ⟨_,mem_image_of_mem _ h1⟩
    rintro _ ⟨v,hv,rfl⟩
    exact ha v hv
  refine ⟨D, (isCompact_Icc.continuous_sSup (f := cost F) (contCost F hc)).comp
    (hc.prodMk continuous_snd), ?_, ?_, ?_, ?_⟩
  · intro x
    exact le_antisymm (Dle x x 0 (by simp [cost])) (by simpa [cost] using leD x x h1)
  · intro x y h
    have hh := (leD x y h1).trans h
    simpa [cost, h0, min_le_iff, not_le.mpr (zero_lt_one : (0:ℝ) < 1)] using hh
  · intro x y z
    apply Dle
    intro u hu
    refine le_trans ?_ (add_le_add (leD x y hu) (leD y z hu))
    unfold cost
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hu.1
    have tri := dist_triangle (F (-Real.log u) x) (F (-Real.log u) y) (F (-Real.log u) z)
    dsimp only
    have hxy := dist_nonneg (x := F (-Real.log u) x) (y := F (-Real.log u) y)
    have hyz := dist_nonneg (x := F (-Real.log u) y) (y := F (-Real.log u) z)
    rw [min_def, min_def, min_def]
    split_ifs <;> linarith
  · intro B _
    refine ⟨Real.exp B, Real.exp_pos _, ?_⟩
    intro t ht htB x y
    have hn : 0 ≤ D x y := by simpa [cost] using leD x y (show (0:ℝ) ∈ K from ⟨le_rfl,zero_le_one⟩)
    apply Dle
    intro u hu
    by_cases h : u = 0
    · simpa [cost, h] using mul_nonneg (Real.exp_pos B).le hn
    have hv : u * Real.exp (-t) ∈ K :=
      ⟨mul_nonneg hu.1 (Real.exp_pos _).le,
       (mul_le_of_le_one_right hu.1 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hu.2⟩
    calc
      _ = Real.exp t * cost F (x,y) (u * Real.exp (-t)) := by
        simp only [cost, Real.log_mul h (Real.exp_pos _).ne', Real.log_exp, neg_add,
          neg_neg, hadd]
        simp only [← mul_assoc, mul_right_comm (Real.exp t) u, Real.exp_neg,
          mul_inv_cancel₀ (Real.exp_pos t).ne', one_mul]
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr htB) (leD x y hv)
        (mul_nonneg hv.1 (le_min dist_nonneg zero_le_one)) (Real.exp_pos _).le

end Distance

section Contact
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M]


private lemma invSmooth (p : M) {z : Model n} (hz : z ∈ (extChartAt 𝓘(ℝ, Model n) p).target) :
    ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ (extChartAt 𝓘(ℝ, Model n) p).symm z :=
  (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)

private lemma fwdSmooth (p : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, Model n) p).source) :
    ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ (extChartAt 𝓘(ℝ, Model n) p) y :=
  contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)

private lemma eval_form (α : OneForm n M) (p : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, Model n) p).source)
    (v : TangentSpace 𝓘(ℝ, Model n) y) :
    formInChart α p (extChartAt 𝓘(ℝ, Model n) p y)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) y v) = α y v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  refine Eq.trans (congrArg (α ((extChartAt 𝓘(ℝ, Model n) p).symm (extChartAt 𝓘(ℝ, Model n) p y)))
    (DFunLike.congr_fun h v)) ?_
  exact congrArg (fun a => α a v) ((extChartAt 𝓘(ℝ, Model n) p).left_inv hy)

private lemma trans_deriv (p y : M) {z : Model n} (hz : z ∈ (extChartAt 𝓘(ℝ, Model n) y).target)
    (h : (extChartAt 𝓘(ℝ, Model n) y).symm z ∈ (extChartAt 𝓘(ℝ, Model n) p).source) :
    fderiv ℝ (extChartAt 𝓘(ℝ, Model n) p ∘ (extChartAt 𝓘(ℝ, Model n) y).symm) z =
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p)
        ((extChartAt 𝓘(ℝ, Model n) y).symm z)).comp
        (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) y).symm z) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp z ((fwdSmooth _ h).mdifferentiableAt (by simp))
    ((invSmooth _ hz).mdifferentiableAt (by simp))

private lemma transition (α : OneForm n M) (p y : M) (hy : y ∈ (extChartAt 𝓘(ℝ, Model n) p).source) :
    formInChart α y =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Model n) y y)] fun z =>
      (formInChart α p ((extChartAt 𝓘(ℝ, Model n) p ∘ (extChartAt 𝓘(ℝ, Model n) y).symm) z)).comp
        (fderiv ℝ (extChartAt 𝓘(ℝ, Model n) p ∘ (extChartAt 𝓘(ℝ, Model n) y).symm) z) := by
  have hm : (extChartAt 𝓘(ℝ, Model n) y).symm (extChartAt 𝓘(ℝ, Model n) y y) = y :=
    (extChartAt 𝓘(ℝ, Model n) y).left_inv (mem_extChartAt_source y)
  have hn : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, Model n) y y),
      (extChartAt 𝓘(ℝ, Model n) y).symm z ∈ (extChartAt 𝓘(ℝ, Model n) p).source :=
    (invSmooth y ((extChartAt 𝓘(ℝ, Model n) y).map_source (mem_extChartAt_source y))).continuousAt.eventually
      ((isOpen_extChartAt_source p).mem_nhds (hm.symm ▸ hy))
  filter_upwards [hn, extChartAt_target_mem_nhds (I := 𝓘(ℝ, Model n)) y] with z h hz
  rw [trans_deriv p y hz h]
  apply ContinuousLinearMap.ext
  intro v
  exact (eval_form α p h (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) y).symm z v)).symm

private lemma eval_skew (α : OneForm n M) (ha : IsContactForm α)
    (p y : M) (hy : y ∈ (extChartAt 𝓘(ℝ, Model n) p).source) (v w : TangentSpace 𝓘(ℝ, Model n) y) :
    skew (formInChart α p) (extChartAt 𝓘(ℝ, Model n) p y)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) y v)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) y w) =
      exteriorDerivative α y v w := by
  let g : Model n → Model n := extChartAt 𝓘(ℝ, Model n) p ∘ (extChartAt 𝓘(ℝ, Model n) y).symm
  have hz := (extChartAt 𝓘(ℝ, Model n) y).map_source (mem_extChartAt_source y)
  have he := (extChartAt 𝓘(ℝ, Model n) y).left_inv (mem_extChartAt_source y)
  have h : (extChartAt 𝓘(ℝ, Model n) y).symm (extChartAt 𝓘(ℝ, Model n) y y) ∈
      (extChartAt 𝓘(ℝ, Model n) p).source := by rwa [he]
  have hg : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, Model n) y y) :=
    contMDiffAt_iff_contDiffAt.mp ((fwdSmooth p h).comp _ (invSmooth y hz))
  have hgp : g (extChartAt 𝓘(ℝ, Model n) y y) = extChartAt 𝓘(ℝ, Model n) p y :=
    congrArg (extChartAt 𝓘(ℝ, Model n) p) he
  have hf : ContDiffAt ℝ ∞ (formInChart α p) (g (extChartAt 𝓘(ℝ, Model n) y y)) := by
    rw [hgp]
    exact (ha.1 p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ((extChartAt 𝓘(ℝ, Model n) p).map_source hy))
  have hd (u : TangentSpace 𝓘(ℝ, Model n) y) :
      fderiv ℝ g (extChartAt 𝓘(ℝ, Model n) y y) u =
        mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) y u := by
    have hi := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, Model n)) (x := y)
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hi
    unfold g
    rw [trans_deriv p y hz h]
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p)
      ((extChartAt 𝓘(ℝ, Model n) y).symm (extChartAt 𝓘(ℝ, Model n) y y)))
      (DFunLike.congr_fun hi u)) ?_
    exact congrArg (fun a => mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) a u) he
  have eq := skew_pull hf hg (transition α p y hy) v w
  rw [hgp, hd, hd] at eq
  unfold exteriorDerivative
  simp only [mfderiv_extChartAt_self]
  exact eq.symm

/-- In each chart the contact equations form a nonsingular linear
system. Its solution agrees with the given pointwise Reeb field. -/
private lemma reeb_coord (α : OneForm n M) (ha : IsContactForm α)
    (X : (x : M) → TangentSpace 𝓘(ℝ, Model n) x)
    (hx : ∀ p, α p (X p) = 1 ∧ ∀ v, exteriorDerivative α p (X p) v = 0)
    (p : M) : ContDiffAt ℝ 1 (coord X p) (extChartAt 𝓘(ℝ, Model n) p p) := by
  have facts : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, Model n) p p),
      (systemMap (formInChart α p) z).IsInvertible ∧
      systemMap (formInChart α p) z (coord X p z) = formInChart α p z := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, Model n)) p] with z hz
    obtain ⟨y,hy,rfl⟩ := (extChartAt 𝓘(ℝ, Model n) p).surjOn hz
    have sur : Surjective (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) y) := by
      obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt hy
      rw [← he]
      exact e.surjective
    constructor
    · apply system_inv
      intro v hv hw
      obtain ⟨a,rfl⟩ := sur v
      rw [eval_form α p hy] at hv
      have hh := (ha.2 y).2 a hv (by
        intro b hb
        rw [← eval_skew α ha p y hy]
        exact hw _ ((eval_form α p hy b).trans hb))
      exact (congrArg (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) y) hh).trans
        (map_zero _)
    · apply ContinuousLinearMap.ext
      intro w
      obtain ⟨b,rfl⟩ := sur w
      have hf : coord X p (extChartAt 𝓘(ℝ, Model n) p y) =
          mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) y (X y) :=
        congrArg (fun a => mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) p) a (X a))
          ((extChartAt 𝓘(ℝ, Model n) p).left_inv hy)
      erw [hf, system_apply, eval_skew α ha p y hy, eval_form α p hy, (hx y).1,
        (hx y).2, zero_add, one_mul]
  exact coord_regular ((ha.1 p).contDiffAt (extChartAt_target_mem_nhds p))
    (facts.mono fun _ h => h.1) (facts.mono fun _ h => h.2)

end Contact
end ReebFlow

theorem OMA.solution : OMA.R_wp_weinstein_conjecture_R1.H1 := by
  intro n M _ _ _ _ _ _ _ α ha X hx
  obtain ⟨F,h0,hadd,hγ,hc⟩ := ReebFlow.flow X (ReebFlow.reeb_coord α ha X hx)
  let := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  let := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨D,hD⟩ := ReebFlow.adapted F h0 hadd hc
  exact ⟨F,D,h0,hadd,hγ,hD⟩

end
