import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1
import Mathlib

-- Proof by @chenran818 for the identical H1 in the general Hilbert–Smith reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cea971a3e767e25d446ee718be1317ee812ee6d0/proofs/Hilbert5.hilbert_smith_conjecture.R1.H1.lean
-- Port to the dimension-three reduction by @wholien. Only the import and target change.

section
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R1
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
    ¬ AdmitsLieGroupStructure G →
      ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
        ∃ K : Subgroup G, K ≠ ⊥ ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ V
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (x : G),
    x ≠ 1 →
    IsCompact (closure (Subgroup.zpowers x : Set G)) →
    (∀ y ∈ closure (Subgroup.zpowers x : Set G), y ≠ 1 → ¬ IsOfFinOrder y) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (f : ℤ_[p] → G),
        (∀ a b, f (a + b) = f a * f b) ∧ Continuous f ∧ Function.Injective f
theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1.H1 := by
  intro h1 h2 G _ _ _ _ _ hLie
  by_cases hsmall : ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
      ∃ F : Subgroup G, F ≠ ⊥ ∧ Finite F ∧ (F : Set G) ⊆ V
  · exact Or.inl hsmall
  · right
    push Not at hsmall
    obtain ⟨V, hVo, hV1, hV⟩ := hsmall
    obtain ⟨K, hK, hKc, hKV⟩ := h1 G hLie V hVo hV1
    obtain ⟨⟨x, hxK⟩, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hK
    have hx1' : x ≠ 1 := fun h => hx1 (Subtype.ext h)
    have hsub : closure (Subgroup.zpowers x : Set G) ⊆ K :=
      closure_minimal (Subgroup.zpowers_le.2 hxK) hKc.isClosed
    have hcpt : IsCompact (closure (Subgroup.zpowers x : Set G)) :=
      hKc.of_isClosed_subset isClosed_closure hsub
    refine h2 G x hx1' hcpt ?_
    intro y hy hy1 hfin
    have hyK : y ∈ K := hsub hy
    have hfinite : Finite (Subgroup.zpowers y) := hfin.finite_zpowers.to_subtype
    have hne : Subgroup.zpowers y ≠ ⊥ := by
      intro h
      exact hy1 (Subgroup.zpowers_eq_bot.1 h)
    exact hV (Subgroup.zpowers y) hne hfinite
      (fun z hz => hKV (Subgroup.zpowers_le.2 hyK hz))
end OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R1
end
section
section
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
variable {T E F : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
private def pointwiseM {n : ℕ} (p : E [×n]→L[ℝ] F) :
    MultilinearMap ℝ (fun _ : Fin n => C(T,E)) C(T,F) where
  toFun v := ⟨fun t => p (fun i => v i t),
    p.cont.comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i x y := by
    ext t
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_add v i x y
  map_update_smul' v i c x := by
    ext t
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_smul v i c x
private theorem pointwise_bound {n : ℕ} (p : E [×n]→L[ℝ] F) (v : Fin n → C(T,E)) :
    ‖pointwiseM p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm t))
    (norm_nonneg _))
private def pointwiseP (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(T,E) C(T,F) := fun n =>
  (pointwiseM (T := T) (p n)).mkContinuous ‖p n‖ (pointwise_bound (T := T) (p n))
set_option maxHeartbeats 1500000 in
theorem exists_analytic_superposition [CompleteSpace F] {f : E → F} (ha : AnalyticAt ℝ f 0) :
    ∃ S : C(T,E) → C(T,F), AnalyticAt ℝ S 0 ∧
      ∀ᶠ u in 𝓝 (0 : C(T,E)), ∀ t, S u t = f (u t) := by
  obtain ⟨p,r,hp⟩ := ha
  let q : FormalMultilinearSeries ℝ C(T,E) C(T,F) := pointwiseP p
  have hr : r ≤ q.radius := hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le
    (fun n => (pointwiseM (T := T) (p n)).mkContinuous_norm_le (norm_nonneg _) (pointwise_bound _)))
  refine ⟨q.sum, ⟨q, q.radius, q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hr)⟩, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : C(T,E)) hp.r_pos] with u hu t
  have ht : u t ∈ Metric.eball (0 : E) r := by
    simp only [Metric.mem_eball, edist_zero_right] at hu ⊢
    exact (enorm_le_iff_norm_le.mpr (u.norm_coe_le_norm t)).trans_lt hu
  have H := (ContinuousMap.evalCLM ℝ t : C(T,F) →L[ℝ] F).hasSum
    (q.hasSum (Metric.eball_subset_eball hr hu))
  change HasSum (fun n => (p n) (fun _ => u t)) (q.sum u t) at H
  exact H.unique (by simpa only [zero_add] using hp.hasSum ht)
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
open scoped ContDiff
variable {T E : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem analytic_path_fixed_point {f : E → E} (h0 : f 0 = 0)
    (ha : AnalyticAt ℝ f 0) (hd : HasFDerivAt f (0 : E →L[ℝ] E) 0)
    (J : C(T,E) →L[ℝ] C(T,E)) :
    ∃ R : C(T,E) → C(T,E), AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧
      (∀ᶠ b in 𝓝 0, ∃ d : C(T,E), (∀ t, d t = f (R b t)) ∧ R b = b + J d) ∧
      (∀ᶠ u in 𝓝 0, ∀ d : C(T,E), (∀ t, d t = f (u t)) → R (u - J d) = u) := by
  obtain ⟨S,hS,hp⟩ := exists_analytic_superposition (T := T) ha
  have s0 : S 0 = 0 := by ext t; simpa [h0] using hp.self_of_nhds t
  have ds := hS.differentiableAt.hasFDerivAt
  have ds0 : fderiv ℝ S 0 = 0 := by
    ext u t
    let e : C(T,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t
    have h₁ := e.hasFDerivAt.comp (0 : C(T,E)) ds
    have h₂ : HasFDerivAt (f ∘ e) (0 : C(T,E) →L[ℝ] E) 0 := by
      simpa using hd.comp (0 : C(T,E)) e.hasFDerivAt
    have eq : e ∘ S =ᶠ[𝓝 0] f ∘ e := hp.mono fun v hv => hv t
    have h := (h₁.congr_of_eventuallyEq eq.symm).unique h₂
    exact congrArg (fun L : C(T,E) →L[ℝ] E => L u) h
  rw [ds0] at ds
  let F : C(T,E) → C(T,E) := fun u => u - J (S u)
  let D := ContinuousLinearEquiv.refl ℝ C(T,E)
  have F0 : F 0 = 0 := by simp [F, s0]
  have a : ContDiffAt ℝ ω F 0 := contDiffAt_id.sub (J.contDiff.contDiffAt.comp _ hS.contDiffAt)
  have d : HasFDerivAt F (D : C(T,E) →L[ℝ] C(T,E)) 0 := by
    apply ((hasFDerivAt_id (𝕜 := ℝ) (0 : C(T,E))).sub (J.hasFDerivAt.comp _ ds)).congr_fderiv
    ext u t
    simp [D]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let I := a.toOpenPartialHomeomorph F d hn
  let R : C(T,E) → C(T,E) := I.symm
  have m : (0 : C(T,E)) ∈ I.source := a.mem_toOpenPartialHomeomorph_source d hn
  have R0 : R 0 = 0 := (congrArg R F0.symm).trans (I.left_inv m)
  have ar : ContDiffAt ℝ ω R 0 := F0 ▸ a.to_localInverse d hn
  have right : ∀ᶠ b in 𝓝 0, F (R b) = b := F0 ▸ I.eventually_right_inverse' m
  have left : ∀ᶠ u in 𝓝 0, R (F u) = u := I.eventually_left_inverse m
  refine ⟨R, ar.analyticAt, R0, ?_, ?_⟩
  · have tr : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [R0] using ar.continuousAt.tendsto
    filter_upwards [right, tr.eventually hp] with b hb h
    exact ⟨S (R b), h, (sub_eq_iff_eq_add).mp hb⟩
  · filter_upwards [left, hp] with u hu h
    intro d hd
    have eq : d = S u := ContinuousMap.ext fun t => (hd t).trans (h t).symm
    simpa only [eq] using hu
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set MeasureTheory
abbrev Time := Set.Icc (0 : ℝ) 1
def clip (t : ℝ) : Time := Set.projIcc 0 1 zero_le_one t
theorem continuous_clip : Continuous clip := continuous_projIcc (h := zero_le_one)
@[simp] theorem clip_coe (t : Time) : clip (t : ℝ) = t := by simp [clip]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def volterra : C(Time,E) →L[ℝ] C(Time,E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => ∫ s in 0..(t:ℝ), u (clip s),
        (continuous_iff_continuousAt.mpr fun t =>
          ((u.continuous.comp continuous_clip).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt).comp
          continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext t
        exact intervalIntegral.integral_add
          ((u.continuous.comp continuous_clip).intervalIntegrable _ _)
          ((v.continuous.comp continuous_clip).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 (by
      intro u
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
        (f := fun s => u (clip s)) (C := ‖u‖) (fun s _ => u.norm_coe_le_norm _)
      exact h.trans (by simpa [abs_of_nonneg t.property.1] using
        (mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg u))))
theorem volterra_apply (u : C(Time,E)) (t : Time) :
    volterra u t = ∫ s in 0..(t:ℝ), u (clip s) := rfl
def ramp : E →L[ℝ] C(Time,E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => (t:ℝ) • x, continuous_subtype_val.smul continuous_const⟩
      map_add' := by intro x y; ext t; exact smul_add _ _ _
      map_smul' := by intro a x; ext t; exact smul_comm _ _ _ }
    1 (by
      intro x
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      change ‖(t : ℝ) • x‖ ≤ 1 * ‖x‖
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
      exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _))
@[simp] theorem ramp_apply (x : E) (t : Time) : ramp x t = (t:ℝ) • x := rfl
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
open scoped ContDiff
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
private theorem volterra_eq_of_derivative (u d : C(Time,E)) (x y : E)
    (hx : u (clip 0) = x)
    (h : ∀ t : Time, HasDerivWithinAt (fun s => u (clip s)) (d t + y)
      (Icc 0 1) (t:ℝ)) :
    u - volterra d = (ContinuousLinearMap.const ℝ Time) x + ramp y := by
  ext t
  let g (s : ℝ) := u (clip s) - s • y
  have cg : Continuous g := (u.continuous.comp continuous_clip).sub
    (continuous_id.smul continuous_const)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (t:ℝ)) : HasDerivAt g (d (clip s)) s := by
    have hsin : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans_le t.property.2⟩
    have he : (clip s : ℝ) = s := by simp [clip, Set.coe_projIcc, max_eq_right hsin.1.le, min_eq_right hsin.2.le]
    have h' := h (clip s)
    rw [he] at h'
    have dh := h'.hasDerivAt (Icc_mem_nhds hsin.1 hsin.2)
    simpa [g] using! dh.sub ((hasDerivAt_id' s).smul_const y)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1 cg.continuousOn hd
    ((d.continuous.comp continuous_clip).intervalIntegrable _ _)
  change u t - (∫ s in 0..(t:ℝ), d (clip s)) = x + (t:ℝ) • y
  rw [H]
  simp [g,hx]
  abel
theorem analytic_paths_of_flat_ode {f : E → E} (ha : AnalyticAt ℝ f 0)
    (h0 : f 0 = 0) (hd : HasFDerivAt f (0 : E →L[ℝ] E) 0)
    {a b : P → E} (aa : AnalyticAt ℝ a 0) (ab : AnalyticAt ℝ b 0)
    (a0 : a 0 = 0) (b0 : b 0 = 0) {U : P → C(Time,E)} (u0 : U 0 = 0)
    (hc : ContinuousAt U 0) (hi : ∀ᶠ p in 𝓝 0, U p (clip 0) = a p)
    (hode : ∀ᶠ p in 𝓝 0, ∀ t : Time,
      HasDerivWithinAt (fun s => U p (clip s)) (f (U p t) + b p) (Icc 0 1) (t:ℝ)) :
    AnalyticAt ℝ U 0 := by
  obtain ⟨R,hr,_,_,hun⟩ := analytic_path_fixed_point h0 ha hd (volterra (E := E))
  obtain ⟨S,_,hs⟩ := exists_analytic_superposition (T := Time) ha
  let B (p : P) := (ContinuousLinearMap.const ℝ Time) (a p) + ramp (b p)
  have B0 : B 0 = 0 := by simp [B,a0,b0]
  have hB : AnalyticAt ℝ B 0 := (((ContinuousLinearMap.const ℝ Time).analyticAt _).comp aa).add
    ((ramp.analyticAt _).comp ab)
  have hR : AnalyticAt ℝ R (B 0) := B0.symm ▸ hr
  apply (hR.comp hB).congr
  have ht : Tendsto U (𝓝 0) (𝓝 0) := by simpa only [u0] using hc.tendsto
  filter_upwards [ht.eventually hun, ht.eventually hs, hi, hode] with p huni hS hi' h'O
  have hv := volterra_eq_of_derivative (U p) (S (U p)) (a p) (b p) hi'
    (fun t => by simpa [hS t] using h'O t)
  exact (congrArg R hv.symm).trans (huni (S (U p)) hS)
variable [CompleteSpace P]
theorem analytic_time_one_logarithmic_ode {A : E → P →L[ℝ] E}
    (hA : AnalyticAt ℝ A 0) {u : E × P → C(Time,E)}
    (h0 : u 0 = 0) (hc : ContinuousAt u 0)
    (hi : ∀ᶠ z in 𝓝 0, u z (clip 0) = z.1)
    (hode : ∀ᶠ z in 𝓝 0, ∀ t : Time, HasDerivWithinAt (fun s => u z (clip s))
      (A (u z t) z.2) (Icc 0 1) (t:ℝ)) :
    AnalyticAt ℝ (fun z => u z (clip 1)) 0 := by
  let X := E × P
  let l := ContinuousLinearMap.inl ℝ E P
  let r := ContinuousLinearMap.inr ℝ E P
  let a := ContinuousLinearMap.fst ℝ E P
  let b := ContinuousLinearMap.snd ℝ E P
  let F (z : X) := l ((A z.1 - A 0) z.2)
  let L : X →L[ℝ] X := l ∘L A 0 ∘L b
  have f0 : F 0 = 0 := by simp [F]
  have dA : ContDiffAt ℝ ω (fun z : X => A z.1 - A 0) 0 :=
    (hA.contDiffAt.comp (0:X) contDiffAt_fst).sub contDiffAt_const
  have af : AnalyticAt ℝ F 0 := (l.contDiff.contDiffAt.comp _ (dA.clm_apply contDiffAt_snd)).analyticAt
  have df : HasFDerivAt F (0 : X →L[ℝ] X) 0 := by
    apply (l.hasFDerivAt.comp (0:X)
      ((dA.differentiableAt (by simp)).hasFDerivAt.clm_apply b.hasFDerivAt)).congr_fderiv
    ext z <;> simp [b]
  let U (z : X) : C(Time,X) :=
    l.compLeftContinuous ℝ Time (u z) + (ContinuousLinearMap.const ℝ Time) (r z.2)
  have hU (z : X) (t : Time) : U z t = (u z t, z.2) := by simp [U,l,r]
  have U0 : U 0 = 0 := by ext t <;> simp [hU,h0]
  have cU : ContinuousAt U 0 :=
    ((l.compLeftContinuous ℝ Time).continuous.continuousAt.comp hc).add
      ((ContinuousLinearMap.const ℝ Time).continuous.continuousAt.comp (r.continuous.continuousAt.comp continuousAt_snd))
  have iU : ∀ᶠ z in 𝓝 (0:X), U z (clip 0) = z :=
    hi.mono fun z hz => by rw [hU,hz]
  have oU : ∀ᶠ z in 𝓝 (0:X), ∀ t : Time, HasDerivWithinAt (fun s => U z (clip s))
      (F (U z t) + L z) (Icc 0 1) (t:ℝ) := by
    filter_upwards [hode] with z hz t
    simp only [hU]
    have D := HasDerivWithinAt.prodMk (hz t) (hasDerivWithinAt_const (t:ℝ) (Icc 0 1) z.2)
    apply D.congr_deriv
    apply Prod.ext
    · change _ = (A (u z t) - A 0) z.2 + A 0 z.2
      simp
    · change (0:P) = 0 + 0
      simp
  have au := analytic_paths_of_flat_ode af f0 df (analyticAt_id) (L.analyticAt _) rfl (map_zero L)
    U0 cU iU oU
  let ev : C(Time,X) →L[ℝ] E := a ∘L ContinuousMap.evalCLM ℝ (clip 1)
  apply ((ev.analyticAt _).comp au).congr
  exact Eventually.of_forall fun z => congrArg Prod.fst (hU z (clip 1))
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem eventually_scaled {S : E × E → Prop} (h : ∀ᶠ z in 𝓝 0, S z) :
    ∀ᶠ z in 𝓝 (0 : E × E), ∀ t : Time, S (z.1,(t:ℝ) • z.2) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:E×E) hε] with z hz t
  apply he
  simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hz ⊢
  refine ⟨hz.1, ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hz.2
theorem analyticAt_of_radial_ode {μ : E × E → E} {A : E → E →L[ℝ] E}
    (aA : AnalyticAt ℝ A 0) (hm0 : μ 0 = 0) (hc : ContinuousAt μ 0)
    (hi : ∀ᶠ x in 𝓝 (0:E), μ (x,0) = x)
    (hd : ∀ᶠ z in 𝓝 (0:E×E), ∀ t : Time,
      HasDerivAt (fun s : ℝ => μ (z.1,s • z.2)) (A (μ (z.1,(t:ℝ) • z.2)) z.2) (t:ℝ)) :
    AnalyticAt ℝ μ 0 := by
  let path (z : E × E) (t : Time) := μ (z.1,(t:ℝ) • z.2)
  have cc : ∀ᶠ z in 𝓝 (0:E×E), Continuous (path z) := by
    filter_upwards [hd] with z hz
    exact continuous_iff_continuousAt.mpr fun t =>
      (hz t).continuousAt.comp continuous_subtype_val.continuousAt
  classical
  let u (z : E × E) : C(Time,E) := if h : Continuous (path z) then ⟨path z,h⟩ else 0
  have hhU : ∀ᶠ z in 𝓝 (0:E×E), ∀ t, u z t = μ (z.1,(t:ℝ) • z.2) :=
    cc.mono fun z hz t => by simp [u,hz,path]
  have u0 : u 0 = 0 := by
    ext t
    simpa [show μ (0,0) = 0 from hm0] using hhU.self_of_nhds t
  have cu : ContinuousAt u 0 := by
    rw [ContinuousAt,u0,Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ p in 𝓝 (0:E×E), ‖μ p‖ < ε / 2 := by
      simpa [hm0] using (Metric.tendsto_nhds.mp hc.tendsto (ε/2) (half_pos hε))
    filter_upwards [hhU,eventually_scaled hsmall] with z he hz
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => by rw [he]; exact (hz t).le
  have init : ∀ᶠ z in 𝓝 (0:E×E), u z (clip 0) = z.1 := by
    filter_upwards [hhU, continuous_fst.continuousAt.tendsto.eventually hi] with z he hz
    simpa [he,clip,Set.coe_projIcc] using hz
  have ode : ∀ᶠ z in 𝓝 (0:E×E), ∀ t : Time,
      HasDerivWithinAt (fun s => u z (clip s)) (A (u z t) z.2) (Icc 0 1) (t:ℝ) := by
    filter_upwards [hhU,hd] with z he hz t
    rw [he t]
    apply (hz t).hasDerivWithinAt.congr_of_mem _ t.property
    intro s hs
    rw [he]
    simp [clip, Set.coe_projIcc, max_eq_right hs.1, min_eq_right hs.2]
  apply (analytic_time_one_logarithmic_ode aA u0 cu init ode).congr
  filter_upwards [hhU] with z he
  simpa [clip, Set.coe_projIcc] using he (clip 1)
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology NormedSpace
open scoped ContDiff
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def dexp (B : A) : A := ∫ t : ℝ in 0..1, exp ((-t) • B)
@[simp] theorem dexp_zero : dexp (0 : A) = 1 := by simp [dexp]
theorem analyticAt_dexp_zero : AnalyticAt ℝ (dexp : A → A) 0 := by
  obtain ⟨S,hS,he⟩ := exists_analytic_superposition (T := Time) (exp_analytic (𝕂 := ℝ) (0:A))
  let l : A →L[ℝ] C(Time,A) := -ramp
  let J : C(Time,A) →L[ℝ] A := (ContinuousMap.evalCLM ℝ (clip 1)) ∘L volterra
  have hl : AnalyticAt ℝ S (l 0) := by simpa using hS
  have H := (J.analyticAt _).comp (hl.comp (l.analyticAt 0))
  apply H.congr
  have tl : Tendsto l (𝓝 0) (𝓝 0) := by simpa using l.continuous.continuousAt.tendsto (x := 0)
  filter_upwards [tl.eventually he] with B hB
  change (∫ s in 0..(clip 1 : ℝ), S (l B) (clip s)) = _
  have e1 : (clip 1 : ℝ) = 1 := by norm_num [clip, Set.coe_projIcc]
  rw [e1]
  apply intervalIntegral.integral_congr
  intro t ht
  have h : t ∈ Icc (0:ℝ) 1 := by simpa using ht
  change S (l B) (clip t) = exp ((-t) • B)
  rw [hB (clip t)]
  simp [l, clip, Set.coe_projIcc, max_eq_right h.1, min_eq_right h.2, neg_smul]
theorem analyticAt_inverse_dexp_zero : AnalyticAt ℝ (fun x : A => Ring.inverse (dexp x)) 0 := by
  have h : ContDiffAt ℝ ω (Ring.inverse : A → A) (dexp 0) := by
    rw [dexp_zero]
    exact contDiffAt_ringInverse ℝ (1 : Aˣ)
  exact (h.comp 0 analyticAt_dexp_zero.contDiffAt).analyticAt
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
variable {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem analyticAt_product_of_identity_derivative (p : E → G) (q : G → E)
    (p0 : p 0 = 1) (q1 : q 1 = 0) (cp : ContinuousAt p 0) (cq : ContinuousAt q 1)
    (pq : ∀ᶠ g in 𝓝 1, p (q g) = g) (qp : ∀ᶠ v in 𝓝 0, q (p v) = v)
    (line : ∀ (v : E) (s t : ℝ), p ((s+t) • v) = p (s • v) * p (t • v))
    (A : E → E →L[ℝ] E) (hA : AnalyticAt ℝ A 0)
    (hd : ∀ᶠ x in 𝓝 (0:E), HasFDerivAt (fun v => q (p x * p v)) (A x) 0) :
    AnalyticAt ℝ (fun z : E × E => q (p z.1 * p z.2)) 0 := by
  let m (z : E × E) := p z.1 * p z.2
  let μ (z : E × E) := q (m z)
  have m0 : m 0 = 1 := by simp [m,p0]
  have μ0 : μ 0 = 0 := by simp [μ,m0,q1]
  have cm : ContinuousAt m 0 := (ContinuousAt.comp (f := @Prod.fst E E) cp continuousAt_fst).mul
      (ContinuousAt.comp (f := @Prod.snd E E) cp continuousAt_snd)
  have cμ : ContinuousAt μ 0 := (show ContinuousAt q (m 0) by rw [m0]; exact cq).comp cm
  have hi : ∀ᶠ x in 𝓝 (0:E), μ (x,0) = x := qp.mono fun x hx => by simpa [μ,m,p0] using hx
  apply analyticAt_of_radial_ode hA μ0 cμ hi
  have tm : Tendsto m (𝓝 0) (𝓝 1) := by simpa only [m0] using cm.tendsto
  have tμ : Tendsto μ (𝓝 0) (𝓝 0) := by simpa only [μ0] using cμ.tendsto
  have good := eventually_scaled ((tm.eventually pq).and (tμ.eventually hd))
  filter_upwards [good] with z hz t
  let w := μ (z.1,(t:ℝ) • z.2)
  have hw : p w = m (z.1,(t:ℝ) • z.2) := (hz t).1
  have dw : HasFDerivAt (fun v => q (p w * p v)) (A w) (((t:ℝ) - t) • z.2) := by
    simpa using (hz t).2
  have ds := dw.comp_hasDerivAt (t:ℝ) (((hasDerivAt_id' (t:ℝ)).sub_const (t:ℝ)).smul_const z.2)
  have eq : (fun s : ℝ => q (p w * p ((s-t) • z.2))) = fun s => μ (z.1,s • z.2) := by
    funext s
    rw [hw]
    change q ((p z.1 * p ((t:ℝ) • z.2)) * _) = q (p z.1 * p (s • z.2))
    rw [mul_assoc, ← line]
    congr 4
    abel
  simpa only [Function.comp_def, one_smul, eq] using! ds
theorem analyticAt_product_of_logarithmic_derivative (p : E → G) (q : G → E)
    (p0 : p 0 = 1) (q1 : q 1 = 0) (cp : ContinuousAt p 0) (cq : ContinuousAt q 1)
    (pq : ∀ᶠ g in 𝓝 1, p (q g) = g) (qp : ∀ᶠ v in 𝓝 0, q (p v) = v)
    (line : ∀ (v : E) (s t : ℝ), p ((s+t) • v) = p (s • v) * p (t • v))
    (ad : E →L[ℝ] (E →L[ℝ] E))
    (hd : ∀ᶠ x in 𝓝 (0:E), HasFDerivAt (fun v => q (p x * p v)) (Ring.inverse (dexp (ad x))) 0) :
    AnalyticAt ℝ (fun z : E × E => q (p z.1 * p z.2)) 0 :=
  analyticAt_product_of_identity_derivative p q p0 q1 cp cq pq qp line _
    (analyticAt_inverse_dexp_zero.comp_of_eq (ad.analyticAt 0) (map_zero ad)) hd
end AlmostConnected.Recognition
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
open scoped Pointwise ContDiff Manifold
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable {n : ℕ}
theorem admits_of_local_analytic (a : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin n)))
    (hs : 1 ∈ a.source) (h0 : a 1 = 0)
    (hmul : ContDiffAt ℝ ω (fun z : (EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n)) => a (a.symm z.1 * a.symm z.2)) (0,0))
    (hinv : ContDiffAt ℝ ω (fun z : (EuclideanSpace ℝ (Fin n)) => a (a.symm z)⁻¹) 0)
    (hconj : ∀ g : G, ContDiffAt ℝ ω (fun z : (EuclideanSpace ℝ (Fin n)) => a (g * a.symm z * g⁻¹)) 0) :
    AdmitsLieGroupStructure G := by
  let E := EuclideanSpace ℝ (Fin n)
  have a0 : a.symm 0 = 1 := h0 ▸ a.left_inv hs
  have ca : ContinuousAt a.symm 0 := a.continuousAt_symm (h0 ▸ a.map_source hs)
  let M := fun z : E × E => a (a.symm z.1 * a.symm z.2)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hmul.eventually (by simp))
  let B := a.source ∩ a ⁻¹' (U ∩ V)
  have b1 : B ∈ 𝓝 (1:G) := inter_mem (a.open_source.mem_nhds hs) <|
    (a.continuousAt hs).preimage_mem_nhds (h0 ▸ inter_mem hU hV)
  obtain ⟨W,hw,_,wins,wW⟩ := exists_closed_nhds_one_inv_eq_mul_subset b1
  have w1 := mem_of_mem_nhds hw
  have wB : W ⊆ B := fun z hz => wW ⟨z,hz,1,w1,mul_one _⟩
  have invW {z : G} (hz : z ∈ W) : z⁻¹ ∈ W := by
    rw [← wins]
    exact Set.inv_mem_inv.mpr hz
  let b := a.restrOpen (interior W) isOpen_interior
  let ch (g : G) := ((Homeomorph.mulLeft g).symm.toOpenPartialHomeomorph).trans b
  have cf (g h : G) : ch g h = a (g⁻¹*h) := rfl
  have ci (g : G) (v : E) : (ch g).symm v = g*a.symm v := rfl
  have csrc {g h : G} (hh : h ∈ (ch g).source) : g⁻¹*h ∈ W := interior_subset hh.2.2
  have center (g : G) : ch g g = 0 := by simp [cf,h0]
  let inst : ChartedSpace E G :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := fun g => ⟨mem_univ _, by
        change g⁻¹*g ∈ a.source ∩ interior W
        simpa using And.intro hs (mem_interior_iff_mem_nhds.mpr hw)⟩
      chart_mem_atlas := fun g => mem_range_self g }
  have man : IsManifold (𝓡 n) ω G := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩ u hu
    have hgt : u ∈ (ch g).target := hu.1.1
    have hu₂ : a.symm u ∈ W := by simpa [ci] using csrc ((ch g).map_target hgt)
    have hu₁ : h⁻¹*(g*a.symm u) ∈ W := by simpa [ci] using csrc hu.1.2
    have hshift : h⁻¹*g ∈ B := wW ⟨_,hu₁,_,invW hu₂,by group⟩
    have aur : a (a.symm u) = u := by simpa [cf,ci] using (ch g).right_inv hgt
    have hVu : u ∈ V := aur ▸ (wB hu₂).2.2
    have hd : ContDiffAt ℝ ω M (a (h⁻¹*g),u) := hUV ⟨hshift.2.1,hVu⟩
    have sd := hd.comp u
      (show ContDiffAt ℝ ω (fun z : E => (a (h⁻¹*g), z)) u from
        contDiffAt_const.prodMk contDiffAt_id)
    change ContDiffWithinAt ℝ ω (fun v => ch h ((ch g).symm v)) _ u
    simpa [M,cf,ci,Function.comp_def,a.left_inv hshift.1,mul_assoc] using sd.contDiffWithinAt
  have lig : LieGroup (𝓡 n) ω G := {
    contMDiff_mul := by
      intro x
      apply contMDiffAt_iff.mpr
      refine ⟨continuous_mul.continuousAt,?_⟩
      change ContDiffWithinAt ℝ ω
        (fun z : E × E => ch (x.1*x.2) ((ch x.1).symm z.1 * (ch x.2).symm z.2)) _
        (ch x.1 x.1,ch x.2 x.2)
      rw [center,center]
      let c (v : E) := x.2⁻¹ * a.symm v * x.2
      have ce : c 0 = 1 := by simp [c,a0]
      have cc : ContinuousAt c 0 := (continuousAt_const.mul ca).mul continuousAt_const
      have hsc : ContDiffAt ℝ ω (a ∘ c) 0 := by simpa [c,Function.comp_def] using hconj x.2⁻¹
      let P (z : E × E) := (a (c z.1), z.2)
      have hp : ContDiffAt ℝ ω P (0,0) :=
        (hsc.comp (0,0) contDiffAt_fst).prodMk contDiffAt_snd
      have hp0 : P (0,0) = (0,0) := by simp [P,ce,h0]
      have hm : ContDiffAt ℝ ω (M ∘ P) (0,0) := (hp0.symm ▸ hmul).comp (0,0) hp
      apply ContDiffAt.contDiffWithinAt
      apply hm.congr_of_eventuallyEq
      have ev0 : ∀ᶠ u in 𝓝 (0:E), c u ∈ a.source :=
        cc.preimage_mem_nhds (ce.symm ▸ a.open_source.mem_nhds hs)
      have proj : Tendsto (Prod.fst : E × E → E) (𝓝 ((0:E), (0:E))) (𝓝 (0:E)) :=
        continuousAt_fst
      have ev := proj.eventually ev0
      filter_upwards [ev] with z hz
      simp only [cf,ci,Function.comp_apply,M,P,a.left_inv hz]
      congr 1
      dsimp [c]
      group
    contMDiff_inv := by
      intro x
      apply contMDiffAt_iff.mpr
      refine ⟨continuous_inv.continuousAt,?_⟩
      change ContDiffWithinAt ℝ ω (fun z : E => ch x⁻¹ (((ch x).symm z)⁻¹)) _ (ch x x)
      rw [center]
      let j (z : E) := a (a.symm z)⁻¹
      have hj : j 0 = 0 := by simp [j,a0,h0]
      have h := (hj.symm ▸ hconj x).comp 0 hinv
      apply ContDiffAt.contDiffWithinAt
      apply h.congr_of_eventuallyEq
      have ev : ∀ᶠ z in 𝓝 (0:E), (a.symm z)⁻¹ ∈ a.source :=
        ca.inv.preimage_mem_nhds (by simpa [a0] using a.open_source.mem_nhds hs)
      filter_upwards [ev] with z hz
      simp [cf,ci,j,a.left_inv hz,mul_assoc] }
  exact admitsLieGroupStructure_of_lieGroup (n := n)
theorem admits_of_exponential_germ (a : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin n)))
    (hs : 1 ∈ a.source) (h0 : a 1 = 0)
    (hmul : AnalyticAt ℝ (fun z : (EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n)) => a (a.symm z.1 * a.symm z.2)) (0,0))
    (hinv : ∀ᶠ u in 𝓝 (0:(EuclideanSpace ℝ (Fin n))), a.symm (-u) = (a.symm u)⁻¹)
    (hconj : ∀ g : G, ∃ A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)),
      ∀ᶠ u in 𝓝 (0:(EuclideanSpace ℝ (Fin n))), a.symm (A u) = g * a.symm u * g⁻¹) :
    AdmitsLieGroupStructure G := by
  let E := EuclideanSpace ℝ (Fin n)
  have zero_mem : (0:E) ∈ a.target := h0 ▸ a.map_source hs
  have ht := a.open_target.mem_nhds zero_mem
  apply admits_of_local_analytic a hs h0 hmul.contDiffAt
  · apply (contDiffAt_id.neg : ContDiffAt ℝ ω (fun u : E => -u) 0).congr_of_eventuallyEq
    have hneg : ∀ᶠ u : E in 𝓝 0, -u ∈ a.target :=
      (continuous_neg.continuousAt (x := (0:E))).preimage_mem_nhds (by simpa using ht)
    filter_upwards [hinv,hneg] with u hu htu
    exact hu ▸ a.right_inv htu
  · intro g
    obtain ⟨A,hA⟩ := hconj g
    apply A.contDiff.contDiffAt.congr_of_eventuallyEq
    have hAt : ∀ᶠ u in 𝓝 (0:E), A u ∈ a.target :=
      A.continuous.continuousAt.preimage_mem_nhds (by simpa using ht)
    filter_upwards [hA,hAt] with u hu htu
    exact hu ▸ a.right_inv htu
end AlmostConnected.Recognition
end
end
section
open Topology
namespace HSFormal
def NoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ W ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ W → S = ⊥
end HSFormal
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped ContDiff
structure WeakGleasonNorm (G : Type*) [Group G] [TopologicalSpace G] where
  N : G → ℝ
  C : ℝ
  two_le_C : 2 ≤ C
  map_one : N 1 = 0
  map_inv : ∀ g, N g⁻¹ = N g
  mul_le : ∀ g h, N (g * h) ≤ N g + N h
  eq_one : ∀ g, N g = 0 → g = 1
  continuous : Continuous N
  small_subset : ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, {g | N g < r} ⊆ U
  escape : ∀ (g : G) (n : ℕ), (n : ℝ) * N g ≤ C⁻¹ → (n : ℝ) * N g ≤ C * N (g ^ n)
structure GleasonNorm (G : Type*) [Group G] [TopologicalSpace G] extends WeakGleasonNorm G where
  commutator : ∀ g h, N g ≤ C⁻¹ → N h ≤ C⁻¹ → N (g⁻¹ * h⁻¹ * g * h) ≤ C * N g * N h
namespace WeakGleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G)
theorem nonneg (g : G) : 0 ≤ 𝒩.N g := by
  have h := 𝒩.mul_le g g⁻¹
  rw [mul_inv_cancel, 𝒩.map_one, 𝒩.map_inv] at h
  linarith
theorem C_pos : 0 < 𝒩.C := by linarith [𝒩.two_le_C]
theorem one_le_C : 1 ≤ 𝒩.C := by linarith [𝒩.two_le_C]
theorem C_inv_pos : 0 < 𝒩.C⁻¹ := inv_pos.2 𝒩.C_pos
theorem C_inv_le_half : 𝒩.C⁻¹ ≤ 1 / 2 := by
  rw [one_div]; exact inv_anti₀ (by norm_num) 𝒩.two_le_C
theorem C_inv_le_one : 𝒩.C⁻¹ ≤ 1 := 𝒩.C_inv_le_half.trans (by norm_num)
@[simp] theorem N_one : 𝒩.N 1 = 0 := 𝒩.map_one
@[simp] theorem N_inv (g : G) : 𝒩.N g⁻¹ = 𝒩.N g := 𝒩.map_inv g
theorem N_eq_zero {g : G} : 𝒩.N g = 0 ↔ g = 1 :=
  ⟨𝒩.eq_one g, fun h => h ▸ 𝒩.map_one⟩
theorem N_pos {g : G} (hg : g ≠ 1) : 0 < 𝒩.N g :=
  (𝒩.nonneg g).lt_of_ne (fun h => hg (𝒩.eq_one g h.symm))
theorem N_mul_le (g h : G) : 𝒩.N (g * h) ≤ 𝒩.N g + 𝒩.N h := 𝒩.mul_le g h
theorem N_pow_le (g : G) (n : ℕ) : 𝒩.N (g ^ n) ≤ n * 𝒩.N g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc 𝒩.N (g ^ n * g) ≤ 𝒩.N (g ^ n) + 𝒩.N g := 𝒩.mul_le _ _
      _ ≤ n * 𝒩.N g + 𝒩.N g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * 𝒩.N g := by push_cast; ring
theorem N_zpow_le (g : G) (n : ℤ) : 𝒩.N (g ^ n) ≤ |(n : ℝ)| * 𝒩.N g := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using 𝒩.N_pow_le g m
  · simpa using 𝒩.N_pow_le g m
theorem N_list_prod_le (l : List G) : 𝒩.N l.prod ≤ (l.map 𝒩.N).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    linarith [𝒩.mul_le a l.prod]
theorem abs_sub_le (g h : G) : |𝒩.N g - 𝒩.N h| ≤ 𝒩.N (g⁻¹ * h) := by
  have h1 := 𝒩.mul_le g (g⁻¹ * h)
  have h2 := 𝒩.mul_le h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : 𝒩.N (h⁻¹ * g) = 𝒩.N (g⁻¹ * h) := by rw [← 𝒩.map_inv]; group
  rw [abs_le]; constructor <;> linarith
theorem escape' {g : G} {n : ℕ} (h : (n : ℝ) * 𝒩.N g ≤ 𝒩.C⁻¹) :
    (n : ℝ) * 𝒩.N g / 𝒩.C ≤ 𝒩.N (g ^ n) := by
  rw [div_le_iff₀ 𝒩.C_pos, mul_comm (𝒩.N _)]; exact 𝒩.escape g n h
def d (g h : G) : ℝ := 𝒩.N (g⁻¹ * h)
theorem d_def (g h : G) : 𝒩.d g h = 𝒩.N (g⁻¹ * h) := rfl
theorem d_nonneg (g h : G) : 0 ≤ 𝒩.d g h := 𝒩.nonneg _
@[simp] theorem d_self (g : G) : 𝒩.d g g = 0 := by simp [d]
theorem d_comm (g h : G) : 𝒩.d g h = 𝒩.d h g := by
  rw [d, d, ← 𝒩.map_inv]; group
theorem d_triangle (g h k : G) : 𝒩.d g k ≤ 𝒩.d g h + 𝒩.d h k := by
  have := 𝒩.mul_le (g⁻¹ * h) (h⁻¹ * k)
  rwa [show g⁻¹ * h * (h⁻¹ * k) = g⁻¹ * k by group] at this
@[simp] theorem d_mul_left (k g h : G) : 𝒩.d (k * g) (k * h) = 𝒩.d g h := by
  rw [d, d]; congr 1; group
@[simp] theorem d_one_left (g : G) : 𝒩.d 1 g = 𝒩.N g := by simp [d]
@[simp] theorem d_one_right (g : G) : 𝒩.d g 1 = 𝒩.N g := by simp [d]
@[simp] theorem d_self_mul (g h : G) : 𝒩.d g (g * h) = 𝒩.N h := by simp [d]
@[simp] theorem d_mul_self (g h : G) : 𝒩.d (g * h) g = 𝒩.N h := by
  rw [d_comm]; simp [d]
theorem d_eq_zero {g h : G} : 𝒩.d g h = 0 ↔ g = h := by
  rw [d, 𝒩.N_eq_zero, inv_mul_eq_one]
theorem d_le_sum (P : ℕ → G) (n : ℕ) :
    𝒩.d (P 0) (P n) ≤ ∑ i ∈ Finset.range n, 𝒩.d (P i) (P (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (𝒩.d_triangle _ (P n) _).trans (by linarith)
theorem isOpen_setOf_lt (r : ℝ) : IsOpen {g | 𝒩.N g < r} :=
  isOpen_lt 𝒩.continuous continuous_const
theorem isClosed_setOf_le (r : ℝ) : IsClosed {g | 𝒩.N g ≤ r} :=
  isClosed_le 𝒩.continuous continuous_const
theorem setOf_lt_mem_nhds {r : ℝ} (hr : 0 < r) : {g | 𝒩.N g < r} ∈ 𝓝 (1 : G) :=
  (𝒩.isOpen_setOf_lt r).mem_nhds (by simpa using hr)
theorem setOf_le_mem_nhds {r : ℝ} (hr : 0 < r) : {g | 𝒩.N g ≤ r} ∈ 𝓝 (1 : G) :=
  Filter.mem_of_superset (𝒩.setOf_lt_mem_nhds hr) fun x (hx : 𝒩.N x < r) => (hx.le : 𝒩.N x ≤ r)
theorem hasBasis_nhds_one :
    (𝓝 (1 : G)).HasBasis (fun r : ℝ => 0 < r) (fun r => {g | 𝒩.N g < r}) :=
  ⟨fun U => ⟨fun hU => 𝒩.small_subset U hU,
    fun ⟨_, hr, h⟩ => Filter.mem_of_superset (𝒩.setOf_lt_mem_nhds hr) h⟩⟩
theorem tendsto_nhds_one_iff {α : Type*} {l : Filter α} {f : α → G} :
    Tendsto f l (𝓝 1) ↔ Tendsto (fun x => 𝒩.N (f x)) l (𝓝 0) := by
  rw [𝒩.hasBasis_nhds_one.tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun r _ => ?_
  simp [abs_of_nonneg (𝒩.nonneg _)]
theorem hasBasis_nhds [IsTopologicalGroup G] (g : G) :
    (𝓝 g).HasBasis (fun r : ℝ => 0 < r) (fun r => {h | 𝒩.d g h < r}) := by
  rw [← map_mul_left_nhds_one g]
  refine (𝒩.hasBasis_nhds_one.map _).to_hasBasis (fun r hr => ⟨r, hr, ?_⟩)
    (fun r hr => ⟨r, hr, ?_⟩)
  · intro h hh; exact ⟨g⁻¹ * h, by simpa [d] using hh, by simp⟩
  · rintro _ ⟨k, hk, rfl⟩; simpa [d] using hk
theorem tendsto_nhds_iff [IsTopologicalGroup G] {α : Type*} {l : Filter α} {f : α → G} {y : G} :
    Tendsto f l (𝓝 y) ↔ Tendsto (fun x => 𝒩.d y (f x)) l (𝓝 0) := by
  rw [(𝒩.hasBasis_nhds y).tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun r _ => ?_
  simp [abs_of_nonneg (𝒩.d_nonneg _ _)]
theorem exists_isCompact_le [LocallyCompactSpace G] : ∃ r₀ > 0, IsCompact {g | 𝒩.N g ≤ r₀} := by
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨r, hr, hsub⟩ := 𝒩.small_subset K hK
  refine ⟨r / 2, half_pos hr, hKc.of_isClosed_subset (𝒩.isClosed_setOf_le _) ?_⟩
  intro g hg
  exact hsub (show 𝒩.N g < r by have hg' : 𝒩.N g ≤ r / 2 := hg; linarith)
theorem isCompact_setOf_le_of_le {r₀ r : ℝ} (h₀ : IsCompact {g | 𝒩.N g ≤ r₀}) (hr : r ≤ r₀) :
    IsCompact {g | 𝒩.N g ≤ r} :=
  h₀.of_isClosed_subset (𝒩.isClosed_setOf_le r) fun _ hg => le_trans hg hr
theorem N_le_of_pow_le {x : G} {n : ℕ} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hn : 1 ≤ n)
    (hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (x ^ k) ≤ δ) : 𝒩.N x ≤ 𝒩.C * δ / n := by
  have hC := 𝒩.two_le_C
  have hCpos : 0 < 𝒩.C := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 𝒩.N x ≤ δ := by simpa using hx 1 le_rfl hn
  have ha0 := 𝒩.nonneg x
  have hδ0 : 0 ≤ δ := ha0.trans ha
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  set a := 𝒩.N x with ha_def
  set C := 𝒩.C with hC_def
  have hCa0 : 0 < C * a := mul_pos hCpos hpos
  have h2C : 2 * C * δ ≤ C⁻¹ := by
    calc 2 * C * δ ≤ 2 * C * (2 * C ^ 2)⁻¹ := by gcongr
      _ = C⁻¹ := by field_simp
  have hCa : C * a ≤ 1 / 2 := by
    have : C * a ≤ C * δ := by gcongr
    have h1 : C * δ ≤ C⁻¹ / 2 := by linarith
    have h2 : C⁻¹ / 2 ≤ 1 / 4 := by linarith [𝒩.C_inv_le_half]
    linarith
  set q := ⌊(C * a)⁻¹⌋₊ with hq_def
  have hq1 : 1 ≤ q := by
    rw [Nat.one_le_floor_iff]
    rw [le_inv_comm₀ one_pos hCa0]; linarith
  have hqa : (q : ℝ) * a ≤ C⁻¹ := by
    have := Nat.floor_le (inv_nonneg.2 hCa0.le)
    calc (q : ℝ) * a ≤ (C * a)⁻¹ * a := by gcongr
      _ = C⁻¹ := by field_simp
  rcases le_or_gt n q with hnq | hqn
  · have h1 : (n : ℝ) * a ≤ C⁻¹ :=
      le_trans (by gcongr) hqa
    have h2 := 𝒩.escape x n h1
    have h3 := hx n hn le_rfl
    rw [le_div_iff₀ hn']
    nlinarith
  · exfalso
    have h2 := 𝒩.escape x q hqa
    have h3 := hx q hq1 hqn.le
    have h4 : (C * a)⁻¹ < q + 1 := Nat.lt_floor_add_one _
    have h5 : C⁻¹ < (q + 1) * a := by
      calc C⁻¹ = (C * a)⁻¹ * a := by field_simp
        _ < (q + 1) * a := by gcongr
    have h6 : (q : ℝ) * a ≤ C * δ := h2.trans (by gcongr)
    have h7 : δ ≤ C * δ := le_mul_of_one_le_left hδ0 (by linarith)
    nlinarith
theorem N_pow_le_of_pow_le {x : G} {n j : ℕ} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hn : 1 ≤ n)
    (hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (x ^ k) ≤ δ) : 𝒩.N (x ^ j) ≤ j * (𝒩.C * δ / n) :=
  (𝒩.N_pow_le x j).trans (by gcongr; exact 𝒩.N_le_of_pow_le hδ hn hx)
theorem eq_one_of_forall_pow_le {x : G} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hx : ∀ k : ℕ, 𝒩.N (x ^ k) ≤ δ) : x = 1 := by
  by_contra hne
  have hpos := 𝒩.N_pos hne
  obtain ⟨n, hn⟩ := exists_nat_gt (𝒩.C * δ / 𝒩.N x)
  have hn1 : 1 ≤ n := by
    have : 0 ≤ 𝒩.C * δ / 𝒩.N x :=
      div_nonneg (mul_nonneg 𝒩.C_pos.le ((𝒩.nonneg x).trans (by simpa using hx 1))) hpos.le
    exact_mod_cast (show (1 : ℝ) ≤ n by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp only [Nat.cast_zero] at hn; linarith
      · exact_mod_cast h)
  have h := 𝒩.N_le_of_pow_le hδ hn1 (fun k _ _ => hx k)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn'] at h
  linarith
theorem noSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G) :
    NoSmallSubgroups G := by
  have hδ : (0 : ℝ) < (2 * 𝒩.C ^ 2)⁻¹ := by have := 𝒩.C_pos; positivity
  refine ⟨{g | 𝒩.N g < (2 * 𝒩.C ^ 2)⁻¹}, 𝒩.setOf_lt_mem_nhds hδ, fun S hS => ?_⟩
  rw [eq_bot_iff]
  intro x hx
  exact 𝒩.eq_one_of_forall_pow_le le_rfl fun k => (hS (S.pow_mem hx k)).le
def ofLE (C' : ℝ) (hC' : 𝒩.C ≤ C') : WeakGleasonNorm G where
  N := 𝒩.N
  C := C'
  two_le_C := 𝒩.two_le_C.trans hC'
  map_one := 𝒩.map_one
  map_inv := 𝒩.map_inv
  mul_le := 𝒩.mul_le
  eq_one := 𝒩.eq_one
  continuous := 𝒩.continuous
  small_subset := 𝒩.small_subset
  escape g n h := by
    have h' : (n : ℝ) * 𝒩.N g ≤ 𝒩.C⁻¹ := h.trans (inv_anti₀ 𝒩.C_pos hC')
    exact (𝒩.escape g n h').trans (by gcongr; exact 𝒩.nonneg _)
@[simp] theorem ofLE_N (C' : ℝ) (hC' : 𝒩.C ≤ C') : (𝒩.ofLE C' hC').N = 𝒩.N := rfl
@[simp] theorem ofLE_C (C' : ℝ) (hC' : 𝒩.C ≤ C') : (𝒩.ofLE C' hC').C = C' := rfl
def toGleasonNorm {K c : ℝ} (hc : 0 < c)
    (hcomm : ∀ g h, 𝒩.N g ≤ c → 𝒩.N h ≤ c → 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h) :
    GleasonNorm G where
  toWeakGleasonNorm := 𝒩.ofLE (max 𝒩.C (max K c⁻¹)) (le_max_left _ _)
  commutator g h hg hh := by
    simp only [ofLE_N, ofLE_C] at hg hh ⊢
    have hCpos : 0 < max 𝒩.C (max K c⁻¹) := lt_of_lt_of_le 𝒩.C_pos (le_max_left _ _)
    have hcC : (max 𝒩.C (max K c⁻¹))⁻¹ ≤ c := by
      rw [inv_le_comm₀ hCpos hc]; exact (le_max_right _ _).trans' (le_max_right _ _)
    refine (hcomm g h (hg.trans hcC) (hh.trans hcC)).trans ?_
    have hK : K ≤ max 𝒩.C (max K c⁻¹) := (le_max_left _ _).trans (le_max_right _ _)
    have := mul_nonneg (𝒩.nonneg g) (𝒩.nonneg h)
    rw [mul_assoc, mul_assoc]; gcongr
@[simp] theorem toGleasonNorm_N {K c : ℝ} (hc : 0 < c)
    (hcomm : ∀ g h, 𝒩.N g ≤ c → 𝒩.N h ≤ c → 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h) :
    (𝒩.toGleasonNorm hc hcomm).N = 𝒩.N := rfl
theorem continuous_of_mul_le [IsTopologicalGroup G] {N : G → ℝ} (map_inv : ∀ g, N g⁻¹ = N g)
    (mul_le : ∀ g h, N (g * h) ≤ N g + N h) (hN : ∀ r > 0, {g | N g < r} ∈ 𝓝 (1 : G)) :
    Continuous N := by
  refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hlim : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    exact Continuous.tendsto' (by fun_prop) g 1 (inv_mul_cancel g)
  filter_upwards [hlim (hN ε hε)] with h hh
  have h1 := mul_le g (g⁻¹ * h)
  have h2 := mul_le h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : N (h⁻¹ * g) = N (g⁻¹ * h) := by rw [← map_inv]; group
  have hh' : N (g⁻¹ * h) < ε := hh
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
end WeakGleasonNorm
structure OneParam (G : Type*) [Group G] [TopologicalSpace G] where
  toFun : ℝ → G
  map_add' : ∀ s t, toFun (s + t) = toFun s * toFun t
  continuous' : Continuous toFun
namespace OneParam
variable {G : Type*} [Group G] [TopologicalSpace G]
instance : FunLike (OneParam G) ℝ G where
  coe := OneParam.toFun
  coe_injective X Y h := by cases X; cases Y; congr
@[simp] theorem toFun_eq_coe (X : OneParam G) : X.toFun = ⇑X := rfl
@[simp] theorem coe_mk (f : ℝ → G) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : OneParam G) = f := rfl
theorem ext {X Y : OneParam G} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h
variable (X : OneParam G)
theorem map_add (s t : ℝ) : X (s + t) = X s * X t := X.map_add' s t
theorem continuous : Continuous X := X.continuous'
@[simp] theorem map_zero : X 0 = 1 := by
  have h := X.map_add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)
@[simp] theorem map_neg (t : ℝ) : X (-t) = (X t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← X.map_add, neg_add_cancel, map_zero]
theorem map_sub (s t : ℝ) : X (s - t) = X s * (X t)⁻¹ := by
  rw [sub_eq_add_neg, map_add, map_neg]
theorem map_natCast_mul (n : ℕ) (t : ℝ) : X (n * t) = X t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, map_add, ih, pow_succ]
theorem map_intCast_mul (n : ℤ) (t : ℝ) : X (n * t) = X t ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using X.map_natCast_mul m t
  · rw [Int.cast_neg, neg_mul, map_neg, Int.cast_natCast, map_natCast_mul, zpow_neg, zpow_natCast]
theorem commute (s t : ℝ) : Commute (X s) (X t) := by
  rw [Commute, SemiconjBy, ← map_add, ← map_add, add_comm]
theorem ext_of_eqOn {X Y : OneParam G} {T : ℝ} (hT : 0 < T) (h : Set.EqOn X Y (Set.Icc (-T) T)) :
    X = Y := by
  apply HSFormal.GY.OneParam.ext
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT.le) hk
  have hmem : t / k ∈ Set.Icc (-T) T := by
    rw [Set.mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT] at hk; linarith
  have ht : t = (k : ℝ) * (t / k) := by field_simp
  rw [ht, map_natCast_mul, map_natCast_mul, h hmem]
end OneParam
structure LocalExpStructure (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  exp : E → G
  continuous_exp : Continuous exp
  exp_add_smul : ∀ (X : E) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  chart : OpenPartialHomeomorph E G
  chart_coe : ⇑chart = exp
  zero_mem_source : (0 : E) ∈ chart.source
  c11 : ∃ δ > 0, ∃ K : ℝ, ∀ X Y : E, ‖X‖ < δ → ‖Y‖ < δ →
    exp X * exp Y ∈ chart.target ∧ ‖chart.symm (exp X * exp Y) - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖
  conj : ∀ g : G, ∃ A : E →L[ℝ] E, ∀ X : E, g * exp X * g⁻¹ = exp (A X)
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
@[simp] theorem exp_zero : S.exp 0 = 1 := by
  have h := S.exp_add_smul 0 0 0
  simp only [add_zero, smul_zero] at h
  exact mul_eq_left.1 h.symm
theorem exp_smul_add (X : E) (s t : ℝ) : S.exp ((s + t) • X) = S.exp (s • X) * S.exp (t • X) :=
  S.exp_add_smul X s t
@[simp] theorem exp_neg (X : E) : S.exp (-X) = (S.exp X)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := S.exp_add_smul X (-1) 1
  simp only [neg_add_cancel, zero_smul, neg_smul, one_smul, exp_zero] at h
  exact h.symm
theorem exp_natCast_smul (n : ℕ) (X : E) : S.exp ((n : ℝ) • X) = S.exp X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, S.exp_add_smul, ih, one_smul, pow_succ]
theorem exp_nsmul (n : ℕ) (X : E) : S.exp (n • X) = S.exp X ^ n := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, exp_natCast_smul]
theorem exp_intCast_smul (n : ℤ) (X : E) : S.exp ((n : ℝ) • X) = S.exp X ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using S.exp_natCast_smul m X
  · rw [Int.cast_neg, neg_smul, exp_neg, Int.cast_natCast, exp_natCast_smul, zpow_neg,
      zpow_natCast]
theorem commute_exp_smul (X : E) (s t : ℝ) : Commute (S.exp (s • X)) (S.exp (t • X)) := by
  rw [Commute, SemiconjBy, ← S.exp_add_smul, ← S.exp_add_smul, add_comm]
def toOneParam (X : E) : OneParam G where
  toFun t := S.exp (t • X)
  map_add' s t := S.exp_add_smul X s t
  continuous' := S.continuous_exp.comp (continuous_id.smul continuous_const)
@[simp] theorem toOneParam_apply (X : E) (t : ℝ) : S.toOneParam X t = S.exp (t • X) := rfl
theorem exp_mem_target {X : E} (hX : X ∈ S.chart.source) : S.exp X ∈ S.chart.target := by
  rw [← S.chart_coe]; exact S.chart.map_source hX
theorem symm_exp {X : E} (hX : X ∈ S.chart.source) : S.chart.symm (S.exp X) = X := by
  rw [← S.chart_coe]; exact S.chart.left_inv hX
theorem exp_symm {y : G} (hy : y ∈ S.chart.target) : S.exp (S.chart.symm y) = y := by
  rw [← S.chart_coe]; exact S.chart.right_inv hy
theorem symm_mem_source {y : G} (hy : y ∈ S.chart.target) : S.chart.symm y ∈ S.chart.source :=
  S.chart.map_target hy
theorem one_mem_target : (1 : G) ∈ S.chart.target := by
  simpa using S.exp_mem_target S.zero_mem_source
@[simp] theorem symm_one : S.chart.symm 1 = 0 := by
  simpa using S.symm_exp S.zero_mem_source
theorem injOn_exp : Set.InjOn S.exp S.chart.source := by
  rw [← S.chart_coe]; exact S.chart.injOn
theorem source_mem_nhds : S.chart.source ∈ 𝓝 (0 : E) :=
  S.chart.open_source.mem_nhds S.zero_mem_source
theorem target_mem_nhds : S.chart.target ∈ 𝓝 (1 : G) :=
  S.chart.open_target.mem_nhds S.one_mem_target
theorem clm_ext {A B : E →L[ℝ] E} (h : ∀ X, S.exp (A X) = S.exp (B X)) : A = B := by
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
  have hU : {X : E | A X ∈ S.chart.source ∧ B X ∈ S.chart.source} ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (hA S.source_mem_nhds) (hB S.source_mem_nhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  ext X
  set c : ℝ := ε / (2 * (‖X‖ + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hcX : c • X ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    calc c * ‖X‖ < c * (‖X‖ + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hc_def]; field_simp
      _ < ε := half_lt_self hε
  obtain ⟨h1, h2⟩ := hball hcX
  have := S.injOn_exp h1 h2 (h _)
  rw [map_smul, map_smul] at this
  exact smul_right_injective E hc.ne' this
theorem symm_exp_of_forall_mem_target {W : E}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.exp (s • W) ∈ S.chart.target) :
    S.chart.symm (S.exp W) = W := by
  set T : Set ℝ := {s | S.chart.symm (S.exp (s • W)) = s • W} with hT
  have hray : Continuous fun s : ℝ => s • W := continuous_id.smul continuous_const
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have hc : ContinuousOn (fun s : ℝ => (S.chart.symm (S.exp (s • W)), s • W))
          (Set.Icc 0 1) :=
        (S.chart.continuousOn_symm.comp (S.continuous_exp.comp hray).continuousOn
          fun s hs => h s hs).prodMk hray.continuousOn
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
      convert this using 1
      ext s
      simp only [hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff, Set.mem_ofPred_eq]
      exact and_comm
    · simp [hT]
    · rintro x ⟨hxT, hx⟩
      have hxs : x • W ∈ S.chart.source := by
        have hx' : S.chart.symm (S.exp (x • W)) = x • W := hxT
        rw [← hx']; exact S.symm_mem_source (h x (Set.Ico_subset_Icc_self hx))
      have hev : ∀ᶠ s in 𝓝 x, s • W ∈ S.chart.source :=
        hray.continuousAt.preimage_mem_nhds (S.chart.open_source.mem_nhds hxs)
      exact nhdsWithin_le_nhds (hev.mono fun s hs => S.symm_exp hs)
  have h1 : S.chart.symm (S.exp ((1 : ℝ) • W)) = (1 : ℝ) • W := hsub ⟨zero_le_one, le_rfl⟩
  simpa using h1
theorem mem_source_of_forall_mem_target {W : E}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.exp (s • W) ∈ S.chart.target) : W ∈ S.chart.source := by
  rw [← S.symm_exp_of_forall_mem_target h]
  exact S.symm_mem_source (by simpa using h 1 ⟨zero_le_one, le_rfl⟩)
def mu (X Y : E) : E := S.chart.symm (S.exp X * S.exp Y)
theorem mu_def (X Y : E) : S.mu X Y = S.chart.symm (S.exp X * S.exp Y) := rfl
theorem exp_mu {X Y : E} (h : S.exp X * S.exp Y ∈ S.chart.target) :
    S.exp (S.mu X Y) = S.exp X * S.exp Y :=
  S.exp_symm h
def ContDiffMu : Prop :=
  ∃ ρ > 0, ContDiffOn ℝ ∞ (fun p : E × E => S.mu p.1 p.2) (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) ∧
    ∀ X Y : E, ‖X‖ < ρ → ‖Y‖ < ρ → S.exp X * S.exp Y ∈ S.chart.target
theorem trotter (X Y : E) :
    Tendsto (fun n : ℕ => (S.exp ((n : ℝ)⁻¹ • X) * S.exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (S.exp (X + Y))) := by
  obtain ⟨δ, hδ, K, hK⟩ := S.c11
  have h0 : ∀ Z : E, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • Z) atTop (𝓝 0) := fun Z => by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const Z
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • X‖ < δ ∧ ‖(n : ℝ)⁻¹ • Y‖ < δ :=
    ((h0 X).norm.eventually (gt_mem_nhds (by simpa using hδ))).and
      ((h0 Y).norm.eventually (gt_mem_nhds (by simpa using hδ)))
  set Z : ℕ → E := fun n => S.mu ((n : ℝ)⁻¹ • X) ((n : ℝ)⁻¹ • Y) with hZ
  have heq : ∀ᶠ n : ℕ in atTop,
      S.exp ((n : ℝ) • Z n) = (S.exp ((n : ℝ)⁻¹ • X) * S.exp ((n : ℝ)⁻¹ • Y)) ^ n := by
    filter_upwards [hsmall] with n hn
    rw [exp_natCast_smul, hZ, S.exp_mu (hK _ _ hn.1 hn.2).1]
  have hbound : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ) • Z n - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖ * (n : ℝ)⁻¹ := by
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 := (hK _ _ hn.1 hn.2).2
    have h2 : (n : ℝ) • Z n - (X + Y) =
        (n : ℝ) • (Z n - ((n : ℝ)⁻¹ • X + (n : ℝ)⁻¹ • Y)) := by
      rw [smul_sub, smul_add, smul_inv_smul₀ hn0.ne', smul_inv_smul₀ hn0.ne']
    rw [h2, norm_smul, Real.norm_of_nonneg hn0.le]
    calc (n : ℝ) * ‖Z n - ((n : ℝ)⁻¹ • X + (n : ℝ)⁻¹ • Y)‖
        ≤ n * (K * ‖(n : ℝ)⁻¹ • X‖ * ‖(n : ℝ)⁻¹ • Y‖) := by gcongr; exact h1
      _ = K * ‖X‖ * ‖Y‖ * (n : ℝ)⁻¹ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn0.le)]
        field_simp
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) • Z n) atTop (𝓝 (X + Y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound ?_
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K * ‖X‖ * ‖Y‖)
  exact ((S.continuous_exp.tendsto _).comp hlim).congr' heq
def chartOfInjOn (exp : E → G) (hexp : Continuous exp) {U : Set E} (hU : IsOpen U)
    (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    OpenPartialHomeomorph E G :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv exp U) hexp.continuousOn
    (by
      show IsOpenMap (U.domRestrict exp)
      intro W hW
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
      have : U.domRestrict exp '' (Subtype.val ⁻¹' V) = exp '' (V ∩ U) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.domRestrict,
          Set.mem_inter_iff]
        constructor
        · rintro ⟨x, hxU, hxV, rfl⟩; exact ⟨x, ⟨hxV, hxU⟩, rfl⟩
        · rintro ⟨x, ⟨hxV, hxU⟩, rfl⟩; exact ⟨x, hxU, hxV, rfl⟩
      rw [this]
      exact hopen _ Set.inter_subset_right (hV.inter hU))
    hU
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem coe_chartOfInjOn (exp : E → G) (hexp : Continuous exp) {U : Set E} (hU : IsOpen U)
    (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    ⇑(chartOfInjOn exp hexp hU hinj hopen) = exp := rfl
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem chartOfInjOn_source (exp : E → G) (hexp : Continuous exp) {U : Set E}
    (hU : IsOpen U) (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    (chartOfInjOn exp hexp hU hinj hopen).source = U := rfl
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem chartOfInjOn_target (exp : E → G) (hexp : Continuous exp) {U : Set E}
    (hU : IsOpen U) (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    (chartOfInjOn exp hexp hU hinj hopen).target = exp '' U := rfl
def transport {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') :
    LocalExpStructure G E' where
  exp X := S.exp (e.symm X)
  continuous_exp := S.continuous_exp.comp e.symm.continuous
  exp_add_smul X s t := by simp only [map_smul]; exact S.exp_add_smul _ s t
  chart := e.symm.toHomeomorph.transOpenPartialHomeomorph S.chart
  chart_coe := by ext X; simp [S.chart_coe]
  zero_mem_source := by simpa using S.zero_mem_source
  c11 := by
    obtain ⟨δ, hδ, K, hK⟩ := S.c11
    set a := ‖(e.symm : E' →L[ℝ] E)‖ + 1 with ha
    have ha0 : 0 < a := by positivity
    have hsmall : ∀ X : E', ‖X‖ < δ / a → ‖e.symm X‖ ≤ a * ‖X‖ ∧ ‖e.symm X‖ < δ := fun X hX => by
      have h1 : ‖e.symm X‖ ≤ a * ‖X‖ :=
        ((e.symm : E' →L[ℝ] E).le_opNorm X).trans (by gcongr; linarith)
      refine ⟨h1, h1.trans_lt ?_⟩
      rwa [lt_div_iff₀ ha0, mul_comm] at hX
    refine ⟨δ / a, by positivity, ‖(e : E →L[ℝ] E')‖ * |K| * a ^ 2, fun X Y hX hY => ?_⟩
    obtain ⟨hX1, hX2⟩ := hsmall X hX
    obtain ⟨hY1, hY2⟩ := hsmall Y hY
    obtain ⟨h1, h2⟩ := hK _ _ hX2 hY2
    refine ⟨by simpa using h1, ?_⟩
    have heq : e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y))) - (X + Y) =
        e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y)) := by
      simp
    change ‖e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y))) - (X + Y)‖ ≤ _
    rw [heq]
    calc ‖e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y))‖
        ≤ ‖(e : E →L[ℝ] E')‖ *
            ‖S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y)‖ :=
          (e : E →L[ℝ] E').le_opNorm _
      _ ≤ ‖(e : E →L[ℝ] E')‖ * (|K| * (a * ‖X‖) * (a * ‖Y‖)) := by
          gcongr
          refine h2.trans ?_
          gcongr
          · exact le_abs_self K
      _ = ‖(e : E →L[ℝ] E')‖ * |K| * a ^ 2 * ‖X‖ * ‖Y‖ := by ring
  conj g := by
    obtain ⟨A, hA⟩ := S.conj g
    exact ⟨(e : E →L[ℝ] E').comp (A.comp (e.symm : E' →L[ℝ] E)), fun X => by simp [hA]⟩
@[simp] theorem transport_exp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃L[ℝ] E') (X : E') : (S.transport e).exp X = S.exp (e.symm X) := rfl
end LocalExpStructure
end HSFormal.GY
end
end
section
open Set Filter Topology
open scoped ContDiff
namespace AlmostConnected.Recognition
theorem admits_of_analytic_mu {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {n : ℕ}
    (S : HSFormal.GY.LocalExpStructure G (EuclideanSpace ℝ (Fin n)))
    (hm : AnalyticAt ℝ S.mu.uncurry (0,0)) : AdmitsLieGroupStructure G := by
  have zero_mem := S.zero_mem_source
  have hs : (1:G) ∈ S.chart.target := S.exp_zero ▸ S.exp_mem_target zero_mem
  have h0 : S.chart.symm 1 = 0 := S.exp_zero ▸ S.symm_exp zero_mem
  apply admits_of_exponential_germ S.chart.symm hs h0
  · simpa only [OpenPartialHomeomorph.symm_symm,S.chart_coe,Function.uncurry_def,HSFormal.GY.LocalExpStructure.mu_def] using hm
  · exact .of_forall fun x => by simpa only [OpenPartialHomeomorph.symm_symm,S.chart_coe] using S.exp_neg x
  · intro g
    obtain ⟨A,hA⟩ := S.conj g
    exact ⟨A,.of_forall fun x => by simpa only [OpenPartialHomeomorph.symm_symm,S.chart_coe] using (hA x).symm⟩
end AlmostConnected.Recognition
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology Manifold
open scoped ContDiff Manifold
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
def AdAux (g : G) : E →L[ℝ] E := Classical.choose (S.conj g)
theorem AdAux_spec (g : G) (X : E) : g * S.exp X * g⁻¹ = S.exp (S.AdAux g X) :=
  Classical.choose_spec (S.conj g) X
theorem AdAux_eq {g : G} {A : E →L[ℝ] E} (hA : ∀ X, g * S.exp X * g⁻¹ = S.exp (A X)) :
    S.AdAux g = A :=
  S.clm_ext fun X => by rw [← AdAux_spec, hA]
theorem AdAux_one : S.AdAux 1 = 1 :=
  S.AdAux_eq fun X => by simp
theorem AdAux_mul (g h : G) : S.AdAux (g * h) = S.AdAux g * S.AdAux h :=
  S.AdAux_eq fun X => by
    rw [mul_apply_eq_comp, ← AdAux_spec, ← AdAux_spec]
    group
def AdHom : G →* (E →L[ℝ] E) where
  toFun := S.AdAux
  map_one' := S.AdAux_one
  map_mul' := S.AdAux_mul
def Ad : G →* (E →L[ℝ] E)ˣ := S.AdHom.toHomUnits
@[simp] theorem coe_Ad (g : G) : (S.Ad g : E →L[ℝ] E) = S.AdAux g := rfl
theorem coe_Ad_inv (g : G) : ((S.Ad g)⁻¹ : (E →L[ℝ] E)ˣ) = S.Ad g⁻¹ := (map_inv S.Ad g).symm
theorem Ad_spec (g : G) (X : E) : g * S.exp X * g⁻¹ = S.exp ((S.Ad g : E →L[ℝ] E) X) :=
  S.AdAux_spec g X
theorem Ad_eq {g : G} {A : E →L[ℝ] E} (hA : ∀ X, g * S.exp X * g⁻¹ = S.exp (A X)) :
    (S.Ad g : E →L[ℝ] E) = A :=
  S.AdAux_eq hA
theorem Ad_mul_apply (g h : G) (X : E) :
    (S.Ad (g * h) : E →L[ℝ] E) X = (S.Ad g : E →L[ℝ] E) ((S.Ad h : E →L[ℝ] E) X) := by
  rw [map_mul, Units.val_mul, mul_apply_eq_comp]
section Continuity
variable [IsTopologicalGroup G]
theorem tendsto_Ad_apply_of_forall_mem_source {Y : E}
    (hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • Y ∈ S.chart.source) :
    Tendsto (fun g => (S.Ad g : E →L[ℝ] E) Y) (𝓝 1) (𝓝 Y) := by
  have hcont : Continuous fun p : G × ℝ => p.1 * S.exp (p.2 • Y) * p.1⁻¹ := by
    have : Continuous fun p : G × ℝ => S.exp (p.2 • Y) :=
      S.continuous_exp.comp (continuous_snd.smul continuous_const)
    exact (continuous_fst.mul this).mul continuous_fst.inv
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g * S.exp (s • Y) * g⁻¹ ∈ S.chart.target := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hmem : (1 : G) * S.exp (s • Y) * (1 : G)⁻¹ ∈ S.chart.target := by
      simpa using S.exp_mem_target (hY s hs)
    exact hcont.continuousAt.preimage_mem_nhds (S.chart.open_target.mem_nhds hmem)
  have heq : ∀ᶠ g in 𝓝 (1 : G),
      S.chart.symm (g * S.exp Y * g⁻¹) = (S.Ad g : E →L[ℝ] E) Y := by
    filter_upwards [hev] with g hg
    rw [Ad_spec]
    refine S.symm_exp_of_forall_mem_target fun s hs => ?_
    rw [← map_smul, ← Ad_spec]
    exact hg s hs
  have hY1 : S.exp Y ∈ S.chart.target :=
    S.exp_mem_target (by simpa using hY 1 ⟨zero_le_one, le_rfl⟩)
  have hlim : Tendsto (fun g : G => g * S.exp Y * g⁻¹) (𝓝 1) (𝓝 (S.exp Y)) := by
    have : Continuous fun g : G => g * S.exp Y * g⁻¹ := by fun_prop
    simpa using this.tendsto (1 : G)
  have h2 := (S.chart.continuousAt_symm hY1).tendsto.comp hlim
  rw [S.symm_exp (by simpa using hY 1 ⟨zero_le_one, le_rfl⟩)] at h2
  exact h2.congr' heq
theorem tendsto_Ad_apply_one (X : E) :
    Tendsto (fun g => (S.Ad g : E →L[ℝ] E) X) (𝓝 1) (𝓝 X) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 S.source_mem_nhds
  set c : ℝ := r / (2 * (‖X‖ + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hcX : ‖c • X‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    calc c * ‖X‖ < c * (‖X‖ + 1) := by gcongr; linarith
      _ = r / 2 := by rw [hc_def]; field_simp
      _ < r := half_lt_self hr
  have hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • (c • X) ∈ S.chart.source := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖c • X‖ ≤ 1 * ‖c • X‖ := by gcongr; exact hs.2
      _ < r := by rwa [one_mul]
  have h := (S.tendsto_Ad_apply_of_forall_mem_source hY).const_smul c⁻¹
  simp only [map_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  exact h
theorem continuous_Ad_apply (X : E) : Continuous fun g => (S.Ad g : E →L[ℝ] E) X := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have h1 : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have : Continuous fun g : G => g₀⁻¹ * g := by fun_prop
    simpa using this.tendsto g₀
  have h2 := ((S.Ad g₀ : E →L[ℝ] E).continuous.tendsto X).comp
    ((S.tendsto_Ad_apply_one X).comp h1)
  refine h2.congr fun g => ?_
  simp only [Function.comp_apply]
  rw [← Ad_mul_apply, mul_inv_cancel_left]
variable [FiniteDimensional ℝ E]
theorem continuous_Ad : Continuous fun g => (S.Ad g : E →L[ℝ] E) :=
  continuous_clm_apply.2 S.continuous_Ad_apply
theorem continuous_Ad_units : Continuous S.Ad := by
  refine Units.continuous_iff.2 ⟨S.continuous_Ad, ?_⟩
  have : (fun g => ((S.Ad g)⁻¹ : (E →L[ℝ] E)ˣ).val) = fun g => (S.Ad g⁻¹ : E →L[ℝ] E) := by
    funext g; rw [coe_Ad_inv]
  rw [this]
  exact S.continuous_Ad.comp continuous_inv
end Continuity
section Hadamard
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance completeSpaceOfFD : CompleteSpace E := FiniteDimensional.complete ℝ E
def AdLine (X : E) : ContinuousMonoidHom (Multiplicative ℝ) (E →L[ℝ] E)ˣ where
  toFun t := S.Ad (S.exp (Multiplicative.toAdd t • X))
  map_one' := by simp
  map_mul' s t := by simp only [toAdd_mul, S.exp_add_smul, map_mul]
  continuous_toFun :=
    S.continuous_Ad_units.comp (S.continuous_exp.comp (continuous_toAdd.smul continuous_const))
end Hadamard
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology NormedSpace MeasureTheory
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem exists_generator (f : ℝ → A) (hf : Continuous f) (f0 : f 0 = 1)
    (hm : ∀ s t, f (s+t) = f s * f t) :
    ∃ a : A, ∀ t : ℝ, f t = exp (t • a) := by
  let g (t : ℝ) := ∫ u in 0..t, f u
  have hg (t : ℝ) : HasDerivAt g (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have tau : Tendsto (fun r : ℝ => r⁻¹ • g r) (𝓝[≠] 0) (𝓝 1) := by
    simpa [g,f0] using (hg 0).tendsto_slope_zero
  obtain ⟨r,hr⟩ := (tau.eventually (Units.isOpen.mem_nhds (isUnit_one : IsUnit (1:A)))).exists
  let w := hr.unit
  have hw : (w:A) = r⁻¹ • g r := hr.unit_spec
  have identity (t : ℝ) : f t * (w:A) = r⁻¹ • (g (t+r) - g t) := by
    rw [hw, mul_smul_comm]
    congr 1
    have h := (ContinuousLinearMap.mul ℝ A (f t)).intervalIntegral_comp_comm (μ := volume) (hf.intervalIntegrable 0 r)
    change (∫ x in 0..r, f t * f x) = f t * g r at h
    rw [← h]
    simp_rw [← hm]
    change _ = (∫ x in 0..(t+r), f x) - ∫ x in 0..t, f x
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    simpa [add_comm t] using intervalIntegral.integral_comp_add_right (a := 0) (b := r) f t
  have ident (t : ℝ) : f t = (r⁻¹ • (g (t+r) - g t)) * (↑w⁻¹ : A) := by
    rw [← identity, mul_assoc, Units.mul_inv, mul_one]
  have dif : Differentiable ℝ f := by
    intro t
    have h := (((hg (t+r)).scomp (h := fun s : ℝ => s+r) t ((hasDerivAt_id' t).add_const r)).sub (hg t))
    have h' := (h.const_smul r⁻¹).mul_const (↑w⁻¹ : A)
    exact h'.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall (fun s => ident s))
  let a := deriv f 0
  have d0 : HasDerivAt f a 0 := (dif 0).hasDerivAt
  have da (t : ℝ) : HasDerivAt f (f t * a) t := by
    have d : HasDerivAt f a (t-t) := by simpa using d0
    have h := ((d.scomp (h := fun s : ℝ => s-t) t ((hasDerivAt_id' t).sub_const t)).const_mul (f t))
    apply (show HasDerivAt (fun s => f t * f (s-t)) (f t * a) t from by simpa using! h).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by change f s = f t * f (s-t); rw [← hm]; congr 1; abel
  let k (t : ℝ) := f t * exp (t • (-a))
  have dk (t : ℝ) : HasDerivAt k 0 t := by
    have d := (da t).mul (hasDerivAt_exp_smul_const' (-a) t)
    simpa [k,mul_assoc, Pi.mul_def] using! d
  have one (t : ℝ) : k t = 1 := by
    simpa [k,f0] using is_const_of_deriv_eq_zero (fun s => (dk s).differentiableAt)
      (fun s => (dk s).deriv) t 0
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  refine ⟨a, fun t => ?_⟩
  have h := congrArg (fun z : A => z * exp (t • a)) (one t)
  change f t * exp (t • -a) * exp (t • a) = 1 * exp (t • a) at h
  simpa only [smul_neg, mul_assoc, ← exp_add_of_commute (Commute.refl (t • a)).neg_left,
    neg_add_cancel, exp_zero, mul_one, one_mul] using h
theorem generator_unique {a b : A} (h : ∀ t : ℝ, exp (t • a) = exp (t • b)) : a = b := by
  have d := (hasDerivAt_exp_smul_const a (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (h t).symm)
  simpa using d.unique (hasDerivAt_exp_smul_const b (0:ℝ))
end AlmostConnected.Recognition
end
end
section
open Filter Topology NormedSpace
namespace AlmostConnected.Recognition
theorem banach_trotter {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
    [CompleteSpace A] (a b : A) (t : ℝ) :
    Tendsto (fun n : ℕ => (exp ((t / n) • a) * exp ((t / n) • b))^n)
      atTop (𝓝 (exp (t • (a+b)))) := by
  let e := ContinuousLinearEquiv.refl ℝ A
  have he : HasStrictFDerivAt exp (e : A →L[ℝ] A) (0:A) := hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp e 0
  have l1 : L (1:A) = 0 := by simpa [L] using he.localInverse_apply_image
  have ld : HasFDerivAt L (ContinuousLinearMap.id ℝ A) (1:A) := by
    simpa [L,e] using he.to_localInverse.hasFDerivAt
  have right : ∀ᶠ z : A in 𝓝 1, exp (L z) = z := by simpa [L] using he.eventually_right_inverse
  let g (s : ℝ) := exp (s • (t • a)) * exp (s • (t • b))
  have g0 : g 0 = 1 := by simp [g]
  have dg : HasDerivAt g (t • (a+b)) 0 := by
    simpa [g,smul_add,add_comm,Pi.mul_def] using ((hasDerivAt_exp_smul_const (t • a) (0:ℝ)).mul
      (hasDerivAt_exp_smul_const (t • b) (0:ℝ)))
  have dlog : HasDerivAt (fun s => L (g s)) (t • (a+b)) 0 := by
    have d : HasFDerivAt L (ContinuousLinearMap.id ℝ A) (g 0) := g0.symm ▸ ld
    simpa [Function.comp_def] using d.comp_hasDerivAt 0 dg
  have tau : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [hn.ne']
  have scale : Tendsto (fun n : ℕ => (n:ℝ) • L (g (n:ℝ)⁻¹)) atTop (𝓝 (t • (a+b))) := by
    simpa [Function.comp_def,g0,l1] using dlog.tendsto_slope_zero.comp tau
  have eqs := (dg.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin tau)).eventually
    (g0.symm ▸ right)
  apply (exp_continuous.continuousAt.tendsto.comp scale).congr'
  filter_upwards [eqs] with n hn
  change exp ((n:ℝ) • L (g (n:ℝ)⁻¹)) = _
  rw [Nat.cast_smul_eq_nsmul ℝ, exp_nsmul]
  rw [show exp (L (g (n:ℝ)⁻¹)) = g (n:ℝ)⁻¹ from hn]
  simp [g,smul_smul,div_eq_mul_inv,mul_comm]
end AlmostConnected.Recognition
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : LocalExpStructure G E)
section Hadamard
local instance completeSpaceAdjoint : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
theorem exists_Ad_exp_smul (X : E) :
    ∃ a : E →L[ℝ] E, ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a) := by
  let f (t : ℝ) : E →L[ℝ] E := S.Ad (S.exp (t • X))
  apply AlmostConnected.Recognition.exists_generator f
  · exact S.continuous_Ad.comp (S.continuous_exp.comp (continuous_id.smul continuous_const))
  · simpa [f] using S.AdAux_one
  · intro s t; simpa [f,S.exp_add_smul] using S.AdAux_mul (S.exp (s • X)) (S.exp (t • X))
def adFun (X : E) : E →L[ℝ] E := Classical.choose (S.exists_Ad_exp_smul X)
theorem Ad_exp_smul_adFun (X : E) (t : ℝ) :
    (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • S.adFun X) :=
  Classical.choose_spec (S.exists_Ad_exp_smul X) t
theorem adFun_eq {X : E} {a : E →L[ℝ] E}
    (ha : ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a)) :
    S.adFun X = a :=
  AlmostConnected.Recognition.generator_unique fun t => by rw [← Ad_exp_smul_adFun, ha]
theorem adFun_smul (c : ℝ) (X : E) : S.adFun (c • X) = c • S.adFun X :=
  S.adFun_eq fun t => by rw [smul_smul, Ad_exp_smul_adFun, smul_smul]
theorem adFun_add (X Y : E) : S.adFun (X + Y) = S.adFun X + S.adFun Y := by
  refine S.adFun_eq fun t => ?_
  have h1 := (S.continuous_Ad.tendsto _).comp (S.trotter (t • X) (t • Y))
  have h2 := AlmostConnected.Recognition.banach_trotter (S.adFun X) (S.adFun Y) t
  have heq : (fun n : ℕ => (NormedSpace.exp ((t / n) • S.adFun X) *
      NormedSpace.exp ((t / n) • S.adFun Y)) ^ n) =
      (fun g : G => (S.Ad g : E →L[ℝ] E)) ∘ fun n : ℕ =>
        (S.exp ((n : ℝ)⁻¹ • t • X) * S.exp ((n : ℝ)⁻¹ • t • Y)) ^ n := by
    funext n
    simp only [Function.comp_apply, map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul,
      smul_smul, Ad_exp_smul_adFun]
    rw [div_eq_inv_mul]
  rw [heq] at h2
  simpa only [smul_add] using tendsto_nhds_unique h1 h2
def ad : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := S.adFun
      map_add' := S.adFun_add
      map_smul' := S.adFun_smul }
theorem ad_apply (X : E) : S.ad X = S.adFun X := rfl
theorem Ad_exp_smul (X : E) (t : ℝ) :
    (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • S.ad X) :=
  S.Ad_exp_smul_adFun X t
theorem Ad_exp (X : E) : (S.Ad (S.exp X) : E →L[ℝ] E) = NormedSpace.exp (S.ad X) := by
  simpa using S.Ad_exp_smul X 1
theorem ad_eq {X : E} {a : E →L[ℝ] E}
    (ha : ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a)) : S.ad X = a :=
  S.adFun_eq ha
theorem exp_mul_exp_mul_exp_neg (X Y : E) :
    S.exp X * S.exp Y * S.exp (-X) = S.exp (NormedSpace.exp (S.ad X) Y) := by
  rw [exp_neg, Ad_spec, Ad_exp]
end Hadamard
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology MeasureTheory
open scoped ContDiff
theorem tendsto_riemannSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : ℝ → V} (hF : Continuous F) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, F (j / n)) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, F t)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le ((inv_pos.2 hη).trans hN) hNn
  have h1n : (n : ℝ)⁻¹ < η := by
    rw [inv_lt_comm₀ hn0 hη]; exact lt_of_lt_of_le hN hNn
  set a : ℕ → ℝ := fun j => j / n with ha_def
  have hint : ∀ k < n, IntervalIntegrable F volume (a k) (a (k + 1)) :=
    fun k _ => hF.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, div_self hn0.ne']
  rw [ha0, han] at hsum
  rw [← hsum, dist_eq_norm, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hlen : ∀ j : ℕ, a (j + 1) - a j = (n : ℝ)⁻¹ := fun j => by
    simp only [a]; push_cast; field_simp; ring
  calc ‖∑ j ∈ Finset.range n, ((n : ℝ)⁻¹ • F (j / n) - ∫ x in a j..a (j + 1), F x)‖
      ≤ ∑ j ∈ Finset.range n, ‖(n : ℝ)⁻¹ • F (j / n) - ∫ x in a j..a (j + 1), F x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, ε / 2 * (n : ℝ)⁻¹ := by
        gcongr with j hj
        have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
        have hconst : (n : ℝ)⁻¹ • F (j / n) = ∫ _ in a j..a (j + 1), F (j / n) := by
          rw [intervalIntegral.integral_const, hlen]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hF.intervalIntegrable _ _)]
        have hle : a j ≤ a (j + 1) := by linarith [hlen j, inv_pos.2 hn0]
        calc _ ≤ ε / 2 * |a (j + 1) - a j| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
              rw [Set.uIoc_of_le hle] at hx
              obtain ⟨hx1, hx2⟩ := hx
              have hx1' : (j : ℝ) / n < x := hx1
              have hx2' : x ≤ ((j + 1 : ℕ) : ℝ) / n := hx2
              have hj0 : (0 : ℝ) ≤ j / n := by positivity
              have hjx : x - j / n ≤ (n : ℝ)⁻¹ := by
                have := hlen j; simp only [a] at this; linarith
              have hx1n : x ≤ 1 := by
                refine hx2'.trans ?_
                rw [div_le_one hn0]; push_cast; exact hj'
              rw [← dist_eq_norm]
              refine (hunif (j / n) ⟨hj0, ?_⟩ x ⟨by linarith, hx1n⟩ ?_).le
              · linarith
              · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ = ε / 2 * (n : ℝ)⁻¹ := by rw [hlen, abs_of_pos (inv_pos.2 hn0)]
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := half_lt_self hε
theorem inv_pow_mul_mul_pow {M : Type*} [Group M] (a b : M) (n : ℕ) :
    a⁻¹ ^ n * (a * b) ^ n = ((List.range n).reverse.map fun j => a⁻¹ ^ j * b * a ^ j).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ← ih, pow_succ, pow_succ' (a * b)]
    generalize (a * b) ^ n = c
    rw [inv_pow]
    group
theorem norm_list_sum_le' {V : Type*} [SeminormedAddCommGroup V] (l : List V) :
    ‖l.sum‖ ≤ (l.map (‖·‖)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (by linarith)
theorem list_sum_map_range {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) :
    ((List.range n).reverse.map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [List.map_reverse, List.sum_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
theorem prod_estimate : ∃ ε > 0, ∃ A ≥ 0, ∀ l : List E, (l.map (‖·‖)).sum ≤ ε →
    (l.map S.exp).prod ∈ S.chart.target ∧
      ‖S.chart.symm (l.map S.exp).prod - l.sum‖ ≤ A * (l.map (‖·‖)).sum ^ 2 := by
  obtain ⟨δ, hδ, K, hK⟩ := S.c11
  set A : ℝ := 2 * (|K| + 1) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (δ / 4) A⁻¹, by positivity, A, hA0.le, fun l => ?_⟩
  induction l with
  | nil => intro _; simp [S.one_mem_target]
  | cons Z l ih =>
    intro hσ
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hσ ⊢
    set σ' := (l.map (‖·‖)).sum with hσ'_def
    have hσ'0 : 0 ≤ σ' := List.sum_nonneg (by simp)
    have hZ0 := norm_nonneg Z
    have hσ' : σ' ≤ min (δ / 4) A⁻¹ := by linarith
    have hσ'δ : σ' ≤ δ / 4 := hσ'.trans (min_le_left _ _)
    have hσ'A : A * σ' ≤ 1 :=
      calc A * σ' ≤ A * A⁻¹ := by gcongr; exact hσ'.trans (min_le_right _ _)
        _ = 1 := mul_inv_cancel₀ hA0.ne'
    obtain ⟨hmem, hbd⟩ := ih hσ'
    set S' := S.chart.symm (l.map S.exp).prod with hS'_def
    have hS' : ‖S'‖ ≤ 2 * σ' := by
      have h1 : ‖S'‖ ≤ ‖S' - l.sum‖ + ‖l.sum‖ := by
        simpa using norm_add_le (S' - l.sum) l.sum
      have h2 := norm_list_sum_le' l
      have h3 : A * σ' ^ 2 ≤ σ' := by nlinarith
      linarith
    have hexpS' : S.exp S' = (l.map S.exp).prod := S.exp_symm hmem
    have hZδ : ‖Z‖ < δ := by
      have : ‖Z‖ ≤ δ / 4 := by linarith [min_le_left (δ / 4) A⁻¹]
      linarith
    have hS'δ : ‖S'‖ < δ := by linarith
    obtain ⟨h1, h2⟩ := hK Z S' hZδ hS'δ
    rw [← hexpS']
    refine ⟨h1, ?_⟩
    have h3 : ‖S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum)‖ ≤
        ‖S.chart.symm (S.exp Z * S.exp S') - (Z + S')‖ + ‖S' - l.sum‖ := by
      rw [show S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum) =
        (S.chart.symm (S.exp Z * S.exp S') - (Z + S')) + (S' - l.sum) by abel]
      exact norm_add_le _ _
    have h4 : K * ‖Z‖ * ‖S'‖ ≤ (|K| + 1) * ‖Z‖ * (2 * σ') := by
      have := le_abs_self K
      have := mul_nonneg hZ0 (norm_nonneg S')
      calc K * ‖Z‖ * ‖S'‖ ≤ (|K| + 1) * ‖Z‖ * ‖S'‖ := by
            rw [mul_assoc, mul_assoc]; gcongr; linarith
        _ ≤ (|K| + 1) * ‖Z‖ * (2 * σ') := by gcongr
    calc ‖S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum)‖
        ≤ (|K| + 1) * ‖Z‖ * (2 * σ') + A * σ' ^ 2 := by linarith
      _ ≤ A * (‖Z‖ + σ') ^ 2 := by
          have hc : 0 ≤ |K| + 1 := by positivity
          rw [hA]
          nlinarith [mul_nonneg hc (mul_nonneg hZ0 hZ0), mul_nonneg hc (mul_nonneg hZ0 hσ'0)]
theorem mu_neg_self (W : E) : S.mu (-W) W = 0 := by
  rw [mu_def, exp_neg, inv_mul_cancel, symm_one]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
local instance completeSpaceOfFD' : CompleteSpace E := FiniteDimensional.complete ℝ E
def Gop (W : E) : E →L[ℝ] E := ∫ t in Set.Icc (0 : ℝ) 1, NormedSpace.exp ((-t) • S.ad W)
theorem continuous_exp_neg_smul_ad (W : E) :
    Continuous fun t : ℝ => NormedSpace.exp ((-t) • S.ad W) :=
  NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
section Analytic
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
theorem Gop_eq_dexp (T : LocalExpStructure G F) (W : F) :
    T.Gop W = AlmostConnected.Recognition.dexp (T.ad W) := by
  rw [Gop,AlmostConnected.Recognition.dexp,intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]
theorem analyticAt_Gop_zero (T : LocalExpStructure G F) : AnalyticAt ℝ T.Gop 0 := by
  have e : T.Gop = AlmostConnected.Recognition.dexp ∘ T.ad := funext T.Gop_eq_dexp
  rw [e]
  exact
    (show AnalyticAt ℝ AlmostConnected.Recognition.dexp (T.ad 0) by simpa using
      (AlmostConnected.Recognition.analyticAt_dexp_zero (A := F →L[ℝ] F))).comp (T.ad.analyticAt 0)
end Analytic
theorem Gop_zero : S.Gop 0 = 1 := by
  simp [Gop]
theorem exists_norm_mu_neg_add_sub_le : ∃ ρ > 0, ∀ W : E, ‖W‖ < ρ → ∃ κ > 0, ∃ C : ℝ,
    ∀ K : E, ‖K‖ < κ → ‖S.mu (-W) (W + K) - S.Gop W K‖ ≤ C * ‖K‖ ^ 2 := by
  obtain ⟨δ, hδ, K₁, hK₁⟩ := S.c11
  obtain ⟨ε, hε, A, hA0, hA⟩ := S.prod_estimate
  refine ⟨δ, hδ, fun W hW => ?_⟩
  set F : ℝ → E →L[ℝ] E := fun s => NormedSpace.exp ((-s) • S.ad W) with hF_def
  have hF : Continuous F := S.continuous_exp_neg_smul_ad W
  obtain ⟨α, hα⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  set α' := max α 1 with hα'_def
  have hα'0 : 0 < α' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hκ0 : 0 < min (ε / α') (δ - ‖W‖) := lt_min (div_pos hε hα'0) (by linarith)
  refine ⟨min (ε / α') (δ - ‖W‖), hκ0, A * α' ^ 2, fun K hK => ?_⟩
  have hKε : α' * ‖K‖ ≤ ε := by
    have := hK.le.trans (min_le_left _ _)
    rw [le_div_iff₀ hα'0] at this; linarith
  have hKδ : ‖W + K‖ < δ := by
    have := hK.trans_le (min_le_right _ _)
    linarith [norm_add_le W K]
  set Z : ℕ → ℕ → E := fun m j => (m : ℝ)⁻¹ • F (j / m) K with hZ_def
  set P : ℕ → G := fun m =>
    S.exp (-W) * (S.exp ((m : ℝ)⁻¹ • W) * S.exp ((m : ℝ)⁻¹ • K)) ^ m with hP_def
  have hP : ∀ m : ℕ, 1 ≤ m → P m = (((List.range m).reverse.map (Z m)).map S.exp).prod := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    set a := S.exp ((m : ℝ)⁻¹ • W)
    set b := S.exp ((m : ℝ)⁻¹ • K)
    have hainv : ∀ j : ℕ, a⁻¹ ^ j = S.exp ((-((j : ℝ) / m)) • W) := fun j => by
      rw [← exp_neg, ← exp_natCast_smul, smul_neg, smul_smul, neg_smul, div_eq_mul_inv]
    have hW' : S.exp (-W) = a⁻¹ ^ m := by
      rw [hainv, div_self hm0, neg_smul, one_smul]
    have hterm : (fun j : ℕ => a⁻¹ ^ j * b * a ^ j) = S.exp ∘ Z m := by
      funext j
      rw [Function.comp_apply, ← inv_inv (a ^ j), ← inv_pow, hainv, Ad_spec, Ad_exp_smul]
      simp only [hZ_def, hF_def, map_smul]
    simp only [hP_def]
    rw [hW', inv_pow_mul_mul_pow, hterm, List.map_map]
  have hσ : ∀ m : ℕ, 1 ≤ m → (((List.range m).reverse.map (Z m)).map (‖·‖)).sum ≤ α' * ‖K‖ := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hbound : ∀ x ∈ ((List.range m).reverse.map (Z m)).map (‖·‖),
        x ≤ (m : ℝ)⁻¹ * (α' * ‖K‖) := by
      intro x hx
      simp only [List.map_map, List.mem_map, List.mem_reverse, List.mem_range,
        Function.comp_apply] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hjm : (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hm0]; exact_mod_cast hj.le⟩
      rw [hZ_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm0.le)]
      gcongr
      calc ‖F (j / m) K‖ ≤ ‖F (j / m)‖ * ‖K‖ := (F (j / m)).le_opNorm K
        _ ≤ α' * ‖K‖ := by gcongr; exact (hα _ hjm).trans (le_max_left _ _)
    have := List.sum_le_card_nsmul _ _ hbound
    rw [List.length_map, List.length_map, List.length_reverse, List.length_range,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at this
    exact this
  have hsum : ∀ m : ℕ, ((List.range m).reverse.map (Z m)).sum =
      (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, F (j / m) K := by
    intro m
    rw [list_sum_map_range, Finset.smul_sum]
  have hQ : S.exp (-W) * S.exp (W + K) ∈ S.chart.target :=
    (hK₁ (-W) (W + K) (by simpa using hW) hKδ).1
  have hPlim : Tendsto P atTop (𝓝 (S.exp (-W) * S.exp (W + K))) :=
    ((show Continuous fun g : G => S.exp (-W) * g by fun_prop).tendsto _).comp (S.trotter W K)
  have hlogP : Tendsto (fun m => S.chart.symm (P m)) atTop (𝓝 (S.mu (-W) (W + K))) :=
    (S.chart.continuousAt_symm hQ).tendsto.comp hPlim
  have hR : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, F (j / m) K) atTop
      (𝓝 (S.Gop W K)) := by
    have h := tendsto_riemannSum (hF.clm_apply continuous_const : Continuous fun s => F s K)
    rwa [← ContinuousLinearMap.integral_apply (hF.integrableOn_Icc) K] at h
  have hlim := (hlogP.sub hR).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨-, hbd⟩ := hA _ ((hσ m hm).trans hKε)
  rw [← hP m hm, hsum] at hbd
  calc _ ≤ A * ((((List.range m).reverse.map (Z m)).map (‖·‖)).sum) ^ 2 := hbd
    _ ≤ A * (α' * ‖K‖) ^ 2 := by
        gcongr
        · exact List.sum_nonneg (by simp)
        · exact hσ m hm
    _ = A * α' ^ 2 * ‖K‖ ^ 2 := by ring
theorem hasFDerivAt_mu_neg_add : ∃ ρ > 0, ∀ W : E, ‖W‖ < ρ →
    HasFDerivAt (fun K => S.mu (-W) (W + K)) (S.Gop W) 0 := by
  obtain ⟨ρ, hρ, h⟩ := S.exists_norm_mu_neg_add_sub_le
  refine ⟨ρ, hρ, fun W hW => ?_⟩
  obtain ⟨κ, hκ, C, hC⟩ := h W hW
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, add_zero, S.mu_neg_self, sub_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun K : E => ‖K‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hκ] with K hK
  rw [mem_ball_zero_iff] at hK
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC K hK
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology Metric
open scoped ContDiff
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
theorem continuousAt_mu [IsTopologicalGroup G] {p : E × E}
    (hp : S.exp p.1 * S.exp p.2 ∈ S.chart.target) :
    ContinuousAt (fun q : E × E => S.mu q.1 q.2) p := by
  have hc : Continuous fun q : E × E => S.exp q.1 * S.exp q.2 :=
    (S.continuous_exp.comp continuous_fst).mul (S.continuous_exp.comp continuous_snd)
  show ContinuousAt (fun q : E × E => S.chart.symm (S.exp q.1 * S.exp q.2)) p
  exact ContinuousAt.comp (f := fun q : E × E => S.exp q.1 * S.exp q.2)
    (S.chart.continuousAt_symm hp) hc.continuousAt
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance completeSpaceOfFD'' : CompleteSpace E := FiniteDimensional.complete ℝ E
def Gam (Z : E) : E →L[ℝ] E := Ring.inverse (S.Gop Z)
theorem exists_isUnit_Gop : ∃ r > 0, ∀ Z : E, ‖Z‖ < r → IsUnit (S.Gop Z) := by
  have h : S.Gop ⁻¹' {x | IsUnit x} ∈ 𝓝 (0 : E) := by
    refine S.analyticAt_Gop_zero.continuousAt.preimage_mem_nhds ?_
    rw [S.Gop_zero]
    exact Units.isOpen.mem_nhds isUnit_one
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨r, hr, fun Z hZ => hball (mem_ball_zero_iff.2 hZ)⟩
theorem exists_hasFDerivAt_mu_zero : ∃ ρ₅ > 0, ball (0 : E) ρ₅ ⊆ S.chart.source ∧
    ∀ Z : E, ‖Z‖ < ρ₅ → HasFDerivAt (S.mu Z) (S.Gam Z) 0 := by
  obtain ⟨δ, hδ, K₁, hK₁⟩ := S.c11
  obtain ⟨ρ₂, hρ₂, hG⟩ := S.hasFDerivAt_mu_neg_add
  obtain ⟨ru, hru, hunit⟩ := S.exists_isUnit_Gop
  obtain ⟨rs, hrs, hsrc⟩ := Metric.mem_nhds_iff.1 S.source_mem_nhds
  set r := min (min ρ₂ ru) (min δ rs) with hr_def
  have hr : 0 < r := lt_min (lt_min hρ₂ hru) (lt_min hδ hrs)
  have hrρ₂ : r ≤ ρ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hrru : r ≤ ru := (min_le_left _ _).trans (min_le_right _ _)
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hrrs : r ≤ rs := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ball (0 : E) r ⊆ S.chart.source := (ball_subset_ball hrrs).trans hsrc
  refine ⟨r, hr, hsub, fun Z hZ => ?_⟩
  have hZsrc : Z ∈ S.chart.source := hsub (mem_ball_zero_iff.2 hZ)
  set u := (hunit Z (hZ.trans_le hrru)).unit with hu
  have hu' : (u : E →L[ℝ] E) = S.Gop Z := (hunit Z (hZ.trans_le hrru)).unit_spec
  set f' : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have hf' : (f' : E →L[ℝ] E) = S.Gop Z := by rw [← hu']; ext x; rfl
  have hf'symm : (f'.symm : E →L[ℝ] E) = S.Gam Z := by
    rw [Gam, ← hu', Ring.inverse_unit]; ext x; rfl
  set g : E → E := fun L => S.mu Z L - Z with hg_def
  have hg0 : g 0 = 0 := by simp [hg_def, mu_def, S.symm_exp hZsrc]
  have hgc : ContinuousAt g 0 := by
    have hmem : S.exp Z * S.exp 0 ∈ S.chart.target := by
      simpa using S.exp_mem_target hZsrc
    have h1 : ContinuousAt (fun L : E => S.mu Z L) 0 :=
      (S.continuousAt_mu (p := (Z, 0)) hmem).comp (continuousAt_const.prodMk continuousAt_id)
    exact h1.sub continuousAt_const
  have hf : HasFDerivAt (fun K => S.mu (-Z) (Z + K)) (f' : E →L[ℝ] E) (g 0) := by
    rw [hg0, hf']; exact hG Z (hZ.trans_le hrρ₂)
  have hfg : ∀ᶠ L in 𝓝 (0 : E), (fun K => S.mu (-Z) (Z + K)) (g L) = L := by
    filter_upwards [ball_mem_nhds (0 : E) (lt_min hδ hrs)] with L hL
    rw [mem_ball_zero_iff] at hL
    have hLδ : ‖L‖ < δ := hL.trans_le (min_le_left _ _)
    have hLsrc : L ∈ S.chart.source := hsrc (mem_ball_zero_iff.2 (hL.trans_le (min_le_right _ _)))
    have hmem := (hK₁ Z L (hZ.trans_le hrδ) hLδ).1
    simp only [hg_def, add_sub_cancel]
    rw [mu_def, S.exp_mu hmem, exp_neg, inv_mul_cancel_left, S.symm_exp hLsrc]
  have hg := HasFDerivAt.of_local_left_inverse hgc hf hfg
  rw [hf'symm] at hg
  have := hg.add_const Z
  simpa [hg_def] using this
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped Pointwise
section EscNorm
variable {G : Type*} [Group G]
open Classical in
def escNorm (U : Set G) (g : G) : ℝ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U then ((Nat.find h : ℕ) : ℝ)⁻¹ else 0
variable {U V : Set G} {g : G}
theorem escNorm_cases (U : Set G) (g : G) :
    (escNorm U g = 0 ∧ ∀ n : ℕ, 1 ≤ n → g ^ n ∈ U) ∨
      ∃ m : ℕ, 1 ≤ m ∧ g ^ m ∉ U ∧ (∀ i : ℕ, 1 ≤ i → i < m → g ^ i ∈ U) ∧
        escNorm U g = (m : ℝ)⁻¹ := by
  classical
  by_cases h : ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U
  · right
    obtain ⟨h1, h2⟩ := Nat.find_spec h
    refine ⟨Nat.find h, h1, h2, fun i hi hlt => ?_, ?_⟩
    · by_contra hi'
      exact Nat.find_min h hlt ⟨hi, hi'⟩
    · simp only [escNorm, h, ↓reduceDIte]
  · left
    push Not at h
    have h' : ¬ ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U := by push Not; exact h
    refine ⟨?_, h⟩
    simp only [escNorm, h', ↓reduceDIte]
theorem escNorm_nonneg (U : Set G) (g : G) : 0 ≤ escNorm U g := by
  rcases escNorm_cases U g with ⟨h, -⟩ | ⟨m, -, -, -, h⟩
  · rw [h]
  · rw [h]; positivity
theorem escNorm_le_one (U : Set G) (g : G) : escNorm U g ≤ 1 := by
  rcases escNorm_cases U g with ⟨h, -⟩ | ⟨m, hm, -, -, h⟩
  · rw [h]; exact zero_le_one
  · rw [h]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)
theorem escNorm_le_iff {c : ℝ} (hc : 0 ≤ c) :
    escNorm U g ≤ c ↔ ∀ i : ℕ, 1 ≤ i → (i : ℝ) * c < 1 → g ^ i ∈ U := by
  rcases escNorm_cases U g with ⟨h, hall⟩ | ⟨m, hm, hgm, hlt, h⟩
  · rw [h]
    exact ⟨fun _ i hi _ => hall i hi, fun _ => hc⟩
  · rw [h]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    constructor
    · intro hle i hi hic
      refine hlt i hi ?_
      by_contra hmi
      push Not at hmi
      have h1 : (1 : ℝ) ≤ m * c := by
        rw [inv_le_iff_one_le_mul₀' hm'] at hle; exact hle
      have h2 : (m : ℝ) * c ≤ i * c := by gcongr
      linarith
    · intro hall
      by_contra hlt'
      push Not at hlt'
      apply hgm
      refine hall m hm ?_
      rw [← one_div, lt_div_iff₀ hm'] at hlt'
      linarith [mul_comm c (m : ℝ)]
theorem escNorm_le_inv_iff (n : ℕ) :
    escNorm U g ≤ ((n : ℝ) + 1)⁻¹ ↔ ∀ i ∈ Finset.Icc 1 n, g ^ i ∈ U := by
  rw [escNorm_le_iff (by positivity)]
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, ← div_eq_mul_inv, div_lt_one hn]
  constructor
  · rintro h ⟨hi, hin⟩; exact h hi (by exact_mod_cast Nat.lt_succ_of_le hin)
  · rintro h hi hin
    exact h ⟨hi, Nat.le_of_lt_succ (by exact_mod_cast hin)⟩
theorem pow_mem_of_mul_escNorm_lt {i : ℕ} (hi : 1 ≤ i) (h : (i : ℝ) * escNorm U g < 1) :
    g ^ i ∈ U :=
  (escNorm_le_iff (escNorm_nonneg U g)).1 le_rfl i hi h
theorem inv_le_escNorm_of_pow_notMem {q : ℕ} (hq : 1 ≤ q) (h : g ^ q ∉ U) :
    (q : ℝ)⁻¹ ≤ escNorm U g := by
  by_contra hlt
  push Not at hlt
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply h
  refine pow_mem_of_mul_escNorm_lt hq ?_
  rw [← one_div, lt_div_iff₀ hq'] at hlt
  linarith [mul_comm (escNorm U g) (q : ℝ)]
theorem escNorm_eq_one_of_notMem (h : g ∉ U) : escNorm U g = 1 :=
  le_antisymm (escNorm_le_one U g) (by
    simpa using inv_le_escNorm_of_pow_notMem (q := 1) le_rfl (by simpa using h))
theorem mem_of_escNorm_lt_one (h : escNorm U g < 1) : g ∈ U := by
  simpa using pow_mem_of_mul_escNorm_lt (U := U) (g := g) (i := 1) le_rfl (by simpa using h)
theorem escNorm_of_forall_pow_mem (h : ∀ n : ℕ, 1 ≤ n → g ^ n ∈ U) : escNorm U g = 0 :=
  le_antisymm ((escNorm_le_iff le_rfl).2 fun i hi _ => h i hi) (escNorm_nonneg U g)
theorem escNorm_one (h : (1 : G) ∈ U) : escNorm U (1 : G) = 0 :=
  escNorm_of_forall_pow_mem fun n _ => by simpa using h
theorem escNorm_anti (h : U ⊆ V) (g : G) : escNorm V g ≤ escNorm U g :=
  (escNorm_le_iff (escNorm_nonneg U g)).2 fun _ hi hic => h (pow_mem_of_mul_escNorm_lt hi hic)
theorem escNorm_inv_le (hU : U⁻¹ = U) (g : G) : escNorm U g⁻¹ ≤ escNorm U g := by
  refine (escNorm_le_iff (escNorm_nonneg U g)).2 fun i hi hic => ?_
  have h := pow_mem_of_mul_escNorm_lt hi hic
  rw [inv_pow, ← Set.mem_inv, hU]
  simpa using h
theorem escNorm_inv (hU : U⁻¹ = U) (g : G) : escNorm U g⁻¹ = escNorm U g :=
  le_antisymm (escNorm_inv_le hU g) (by simpa using escNorm_inv_le hU g⁻¹)
theorem le_mul_escNorm_add {f A c : ℝ} (hA : 0 ≤ A)
    (h : ∀ n : ℕ, 1 ≤ n → (∀ i : ℕ, 1 ≤ i → i < n → g ^ i ∈ U) → f ≤ A / n + c) :
    f ≤ A * escNorm U g + c := by
  rcases escNorm_cases U g with ⟨he, hall⟩ | ⟨m, hm, -, hlt, he⟩
  · rw [he, mul_zero, zero_add]
    by_contra hfc
    push Not at hfc
    obtain ⟨n, hn⟩ := exists_nat_gt (A / (f - c))
    have hfc' : 0 < f - c := by linarith
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hA hfc'.le) hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have h1 := h n hn1 fun i hi _ => hall i hi
    rw [div_lt_iff₀ hfc'] at hn
    have h2 : A / n < f - c := by rw [div_lt_iff₀ hn0]; linarith
    linarith
  · rw [he, ← div_eq_mul_inv]
    exact h m hm hlt
theorem escNorm_lt_iff {c : ℝ} (hc : 0 < c) :
    escNorm U g < c ↔ ∀ i : ℕ, 1 ≤ i → (i : ℝ) * c ≤ 1 → g ^ i ∈ U := by
  rcases escNorm_cases U g with ⟨h, hall⟩ | ⟨m, hm, hgm, hlt, h⟩
  · rw [h]
    exact ⟨fun _ i hi _ => hall i hi, fun _ => hc⟩
  · rw [h]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [inv_lt_iff_one_lt_mul₀' hm']
    constructor
    · intro hlt1 i hi hic
      refine hlt i hi ?_
      by_contra hmi
      push Not at hmi
      have h2 : (m : ℝ) * c ≤ i * c := by gcongr
      linarith
    · intro hall
      by_contra hle
      push Not at hle
      exact hgm (hall m hm hle)
section Topology
variable [TopologicalSpace G] [ContinuousMul G]
theorem setOf_escNorm_le_mem_nhds (hU : U ∈ 𝓝 (1 : G)) {c : ℝ} (hc : 0 < c) :
    {g : G | escNorm U g ≤ c} ∈ 𝓝 (1 : G) := by
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ i ∈ Finset.range (⌊c⁻¹⌋₊ + 1), g ^ i ∈ U := by
    rw [Finset.eventually_all]
    intro i _
    have ht : Tendsto (fun g : G => g ^ i) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_pow i).tendsto (1 : G)
    exact ht hU
  filter_upwards [hev] with g hg
  show escNorm U g ≤ c
  rw [escNorm_le_iff hc.le]
  intro i _ hic
  refine hg i (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
  rw [Nat.le_floor_iff (inv_nonneg.2 hc.le), ← one_div, le_div_iff₀ hc]
  exact hic.le
end Topology
end EscNorm
structure NSSBase (G : Type*) [Group G] [TopologicalSpace G] where
  Ub : Set G
  isOpen : IsOpen Ub
  one_mem : (1 : G) ∈ Ub
  inv_eq : Ub⁻¹ = Ub
  isCompact_closure : IsCompact (closure Ub)
  pow_closed : ∀ g : G, (∀ n : ℕ, g ^ n ∈ closure Ub) → g = 1
theorem exists_nssBase {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (h : NoSmallSubgroups G) : Nonempty (NSSBase G) := by
  obtain ⟨W, hW, hWS⟩ := h
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  set V : Set G := interior K ∩ (interior K)⁻¹ with hV
  have hVo : IsOpen V := isOpen_interior.inter isOpen_interior.inv
  have h1K : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  have h1 : (1 : G) ∈ V := ⟨h1K, by simpa using h1K⟩
  have hVinv : V⁻¹ = V := by
    rw [hV, Set.inter_inv, inv_inv, Set.inter_comm]
  have hVK : closure V ⊆ K :=
    closure_minimal (Set.inter_subset_left.trans interior_subset) hKc.isClosed
  refine ⟨⟨V, hVo, h1, hVinv, hKc.of_isClosed_subset isClosed_closure hVK, fun g hg => ?_⟩⟩
  have hsub : (Subgroup.zpowers g : Set G) ⊆ W := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    apply hKW
    apply hVK
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hg n
    · have h' : (g ^ n)⁻¹ ∈ (closure V)⁻¹ := by simpa using hg n
      rw [inv_closure, hVinv] at h'
      simpa using h'
  exact Subgroup.zpowers_eq_bot.1 (hWS _ hsub)
namespace NSSBase
variable {G : Type*} [Group G] [TopologicalSpace G] (B : NSSBase G)
theorem one_mem_closure : (1 : G) ∈ closure B.Ub := subset_closure B.one_mem
theorem mem_nhds : B.Ub ∈ 𝓝 (1 : G) := B.isOpen.mem_nhds B.one_mem
theorem eq_one_of_escNorm_eq_zero {U : Set G} (hU : U ⊆ B.Ub) {g : G} (h : escNorm U g = 0) :
    g = 1 := by
  apply B.pow_closed
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using B.one_mem_closure
  · exact subset_closure (hU (pow_mem_of_mul_escNorm_lt hn (by rw [h]; simp)))
theorem escNorm_pos {U : Set G} (hU : U ⊆ B.Ub) {g : G} (hg : g ≠ 1) : 0 < escNorm U g :=
  (escNorm_nonneg U g).lt_of_ne fun h => hg (B.eq_one_of_escNorm_eq_zero hU h.symm)
variable [IsTopologicalGroup G]
theorem exists_pow_mem {U V : Set G} (hU : U ⊆ B.Ub) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ m : ℕ, ∀ g : G, (∀ i : ℕ, 1 ≤ i → i ≤ m → g ^ i ∈ U) → g ∈ V := by
  by_contra hcon
  push Not at hcon
  choose x hxU hxV using hcon
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hatTop : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  have hle : (↑(𝒰.map x) : Filter G) ≤ 𝓟 (closure B.Ub) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hatTop (eventually_ge_atTop 1)] with m hm
    exact subset_closure (hU (by simpa using hxU m 1 le_rfl hm))
  obtain ⟨y, -, hy⟩ := B.isCompact_closure.ultrafilter_le_nhds _ hle
  have hy' : Tendsto x 𝒰 (𝓝 y) := by rwa [Ultrafilter.coe_map] at hy
  have hpow : ∀ n : ℕ, y ^ n ∈ closure B.Ub := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using B.one_mem_closure
    · refine closure_mono hU (mem_closure_of_tendsto (hy'.pow n) ?_)
      filter_upwards [hatTop (eventually_ge_atTop n)] with m hm using hxU m n hn hm
  have hy1 : y = 1 := B.pow_closed y hpow
  have hyV : y ∈ closure (interior V)ᶜ :=
    mem_closure_of_tendsto hy' (Eventually.of_forall fun m h => hxV m (interior_subset h))
  rw [isOpen_interior.isClosed_compl.closure_eq, hy1] at hyV
  exact hyV (mem_interior_iff_mem_nhds.2 hV)
theorem exists_pow_mem' {U V : Set G} (hU : U ⊆ B.Ub) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ m : ℕ, ∀ g : G, (∀ i ∈ Finset.Icc 1 m, g ^ i ∈ U) → g ∈ V := by
  obtain ⟨m, hm⟩ := B.exists_pow_mem hU hV
  exact ⟨m, fun g hg => hm g fun i hi him => hg i (Finset.mem_Icc.2 ⟨hi, him⟩)⟩
theorem escNorm_le {U U' : Set G} (hU : U ⊆ B.Ub) (hU' : U' ∈ 𝓝 (1 : G)) :
    ∃ c ≥ (1 : ℝ), ∀ g : G, escNorm U' g ≤ c * escNorm U g := by
  obtain ⟨m, hm⟩ := B.exists_pow_mem hU hU'
  refine ⟨(m : ℝ) + 1, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], fun g => ?_⟩
  have he := escNorm_nonneg U g
  rw [escNorm_le_iff (by positivity)]
  intro j hj hjc
  apply hm
  intro i hi him
  rw [← pow_mul]
  refine pow_mem_of_mul_escNorm_lt (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
  have hi' : (i : ℝ) ≤ m + 1 := by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith
  calc ((j * i : ℕ) : ℝ) * escNorm U g = j * (i * escNorm U g) := by push_cast; ring
    _ ≤ j * ((m + 1) * escNorm U g) := by gcongr
    _ = j * ((m + 1) * escNorm U g) := rfl
    _ < 1 := by linarith
end NSSBase
end HSFormal.GY
end
end
section
namespace HSFormal.GY
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise
section Generic
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
theorem abs_integral_le_mul_measure {F : α → ℝ} {S : Set α} {c : ℝ} (hμS : μ S ≠ ∞)
    (hF : ∀ y ∈ S, |F y| ≤ c) (h0 : ∀ y ∉ S, F y = 0) :
    |∫ y, F y ∂μ| ≤ c * (μ S).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hμS.lt_top fun y hy => by
    rw [Real.norm_eq_abs]; exact hF y hy
theorem integrable_of_bdd_of_notMem_eq_zero {f : α → ℝ} {S : Set α} {a : ℝ}
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ a) (hμS : μ S ≠ ∞) (h0 : ∀ y ∉ S, f y = 0) :
    Integrable f μ :=
  (Measure.integrableOn_of_bounded (M := a) hμS hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
    ).integrable_of_forall_notMem_eq_zero h0
end Generic
section Diff
variable {G : Type*} [Group G]
def ldiff (g : G) (f : G → ℝ) : G → ℝ := fun x => f x - f (g⁻¹ * x)
@[simp] theorem ldiff_apply (g : G) (f : G → ℝ) (x : G) : ldiff g f x = f x - f (g⁻¹ * x) := rfl
@[simp] theorem ldiff_one (f : G → ℝ) : ldiff 1 f = 0 := by
  ext x; simp [ldiff]
theorem ldiff_eq_zero_of_notMem {f : G → ℝ} {S : Set G} (hS : ∀ y ∉ S, f y = 0) {g y : G}
    (h1 : y ∉ S) (h2 : y ∉ g • S) : ldiff g f y = 0 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at h2
  simp [hS y h1, hS _ h2]
theorem ldiff_mul_apply (g h : G) (f : G → ℝ) (x : G) :
    ldiff (g * h) f x = ldiff g f x + ldiff h f (g⁻¹ * x) := by
  simp only [ldiff, mul_inv_rev, mul_assoc]; ring
theorem ldiff_inv_apply (g : G) (f : G → ℝ) (x : G) :
    ldiff g⁻¹ f x = -ldiff g f (g * x) := by
  simp [ldiff]
theorem ldiff_sub (g : G) (f₁ f₂ : G → ℝ) : ldiff g (f₁ - f₂) = ldiff g f₁ - ldiff g f₂ := by
  ext x; simp [ldiff]; ring
theorem ldiff_pow_apply_eq_sum (g : G) (f : G → ℝ) (n : ℕ) (x : G) :
    ldiff (g ^ n) f x = ∑ i ∈ Finset.range n, ldiff g f ((g ^ i)⁻¹ * x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ldiff_mul_apply, ih, Finset.sum_range_succ]
theorem ldiff_pow_apply (g : G) (f : G → ℝ) (n : ℕ) (x : G) :
    ldiff (g ^ n) f x
      = n * ldiff g f x - ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g f) x := by
  have h1 : ∑ i ∈ Finset.range n, ldiff (g ^ i) (ldiff g f) x
      = ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g f) x := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]; simp
  rw [← h1, ldiff_pow_apply_eq_sum]
  simp only [ldiff_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring
theorem ldiff_commutator_apply (g h : G) (f : G → ℝ) (x : G) :
    ldiff (g⁻¹ * h⁻¹ * g * h) f (g⁻¹ * h⁻¹ * x)
      = ldiff h (ldiff g f) x - ldiff g (ldiff h f) x := by
  have e1 : (g⁻¹ * h⁻¹ * g * h)⁻¹ * (g⁻¹ * h⁻¹ * x) = h⁻¹ * g⁻¹ * x := by group
  rw [ldiff_apply, e1]
  simp only [ldiff_apply, mul_assoc]
  ring
end Diff
section TNorm
variable {G : Type*} [Group G]
noncomputable def tnorm (φ : G → ℝ) (g : G) : ℝ := ⨆ x, |ldiff g φ x|
variable {φ : G → ℝ} {B : ℝ}
theorem tnorm_def (φ : G → ℝ) (g : G) : tnorm φ g = ⨆ x, |ldiff g φ x| := rfl
theorem abs_ldiff_le (hB : ∀ x, |φ x| ≤ B) (g x : G) : |ldiff g φ x| ≤ 2 * B := by
  rw [ldiff_apply]
  linarith [abs_sub (φ x) (φ (g⁻¹ * x)), hB x, hB (g⁻¹ * x)]
theorem bddAbove_ldiff (hB : ∀ x, |φ x| ≤ B) (g : G) :
    BddAbove (range fun x => |ldiff g φ x|) :=
  ⟨2 * B, by rintro _ ⟨x, rfl⟩; exact abs_ldiff_le hB g x⟩
theorem abs_ldiff_le_tnorm (hB : ∀ x, |φ x| ≤ B) (g x : G) : |ldiff g φ x| ≤ tnorm φ g :=
  le_ciSup (bddAbove_ldiff hB g) x
theorem tnorm_le {g : G} {c : ℝ} (h : ∀ x, |ldiff g φ x| ≤ c) : tnorm φ g ≤ c :=
  ciSup_le h
theorem tnorm_nonneg (φ : G → ℝ) (g : G) : 0 ≤ tnorm φ g :=
  Real.iSup_nonneg fun _ => abs_nonneg _
@[simp] theorem tnorm_one (φ : G → ℝ) : tnorm φ 1 = 0 :=
  le_antisymm (tnorm_le fun x => by simp) (tnorm_nonneg φ 1)
theorem tnorm_le_two_mul (hB : ∀ x, |φ x| ≤ B) (g : G) : tnorm φ g ≤ 2 * B :=
  tnorm_le (abs_ldiff_le hB g)
theorem tnorm_mul_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    tnorm φ (g * h) ≤ tnorm φ g + tnorm φ h :=
  tnorm_le fun x => by
    rw [ldiff_mul_apply]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_ldiff_le_tnorm hB g x) (abs_ldiff_le_tnorm hB h _))
theorem tnorm_le_of_nonneg_of_le (h0 : ∀ x, 0 ≤ φ x) (hB : ∀ x, φ x ≤ B) (g : G) :
    tnorm φ g ≤ B :=
  tnorm_le fun x => by
    rw [ldiff_apply, abs_le]
    constructor <;> linarith [h0 x, hB x, h0 (g⁻¹ * x), hB (g⁻¹ * x)]
theorem tnorm_list_prod_le (hB : ∀ x, |φ x| ≤ B) (l : List G) :
    tnorm φ l.prod ≤ (l.map (tnorm φ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (tnorm_mul_le hB a l.prod).trans (add_le_add le_rfl ih)
theorem tnorm_inv (hB : ∀ x, |φ x| ≤ B) (g : G) : tnorm φ g⁻¹ = tnorm φ g := by
  apply le_antisymm
  · exact tnorm_le fun x => by
      rw [ldiff_inv_apply, abs_neg]; exact abs_ldiff_le_tnorm hB g _
  · exact tnorm_le fun x => by
      have := ldiff_inv_apply g⁻¹ φ x
      rw [inv_inv] at this
      rw [this, abs_neg]; exact abs_ldiff_le_tnorm hB g⁻¹ _
theorem tnorm_pow_le (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) :
    tnorm φ (g ^ n) ≤ n * tnorm φ g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc tnorm φ (g ^ n * g) ≤ tnorm φ (g ^ n) + tnorm φ g := tnorm_mul_le hB _ _
      _ ≤ n * tnorm φ g + tnorm φ g := by linarith
      _ = (n + 1 : ℕ) * tnorm φ g := by push_cast; ring
theorem abs_ldiff_ldiff_le_tnorm (hB : ∀ x, |φ x| ≤ B) (g k x : G) :
    |ldiff k (ldiff g φ) x| ≤ tnorm (ldiff g φ) k :=
  abs_ldiff_le_tnorm (abs_ldiff_le hB g) k x
theorem tnorm_pow_ge (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) :
    n * tnorm φ g ≤ tnorm φ (g ^ n) + ∑ i ∈ Finset.Ico 1 n, tnorm (ldiff g φ) (g ^ i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← le_div_iff₀' hn']
  refine tnorm_le fun x => ?_
  rw [le_div_iff₀' hn', ← abs_of_pos hn', ← abs_mul]
  have key := ldiff_pow_apply g φ n x
  have : (n : ℝ) * ldiff g φ x
      = ldiff (g ^ n) φ x + ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g φ) x := by
    linarith
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add (abs_ldiff_le_tnorm hB _ x) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_ldiff_ldiff_le_tnorm hB g _ x
theorem tnorm_pow_ge_of_le (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) {c : ℝ}
    (hc : ∀ i ∈ Finset.Ico 1 n, ∀ x, |ldiff (g ^ i) (ldiff g φ) x| ≤ c) :
    n * tnorm φ g ≤ tnorm φ (g ^ n) + ((n - 1 : ℕ) : ℝ) * c := by
  refine (tnorm_pow_ge hB g n).trans (add_le_add le_rfl ?_)
  have := Finset.sum_le_card_nsmul (Finset.Ico 1 n) (fun i => tnorm (ldiff g φ) (g ^ i)) c
    fun i hi => tnorm_le (hc i hi)
  simpa [Nat.card_Ico, nsmul_eq_mul] using this
theorem tnorm_commutator_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    tnorm φ (g⁻¹ * h⁻¹ * g * h) ≤ tnorm (ldiff g φ) h + tnorm (ldiff h φ) g :=
  tnorm_le fun z => by
    have := ldiff_commutator_apply g h φ (h * g * z)
    have e : g⁻¹ * h⁻¹ * (h * g * z) = z := by group
    rw [e] at this
    rw [this]
    exact (abs_sub _ _).trans
      (add_le_add (abs_ldiff_ldiff_le_tnorm hB g h _) (abs_ldiff_ldiff_le_tnorm hB h g _))
theorem abs_tnorm_sub_tnorm_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    |tnorm φ g - tnorm φ h| ≤ tnorm φ (g⁻¹ * h) := by
  have h1 := tnorm_mul_le hB g (g⁻¹ * h)
  have h2 := tnorm_mul_le hB h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : tnorm φ (h⁻¹ * g) = tnorm φ (g⁻¹ * h) := by
    rw [← tnorm_inv hB (g⁻¹ * h), mul_inv_rev, inv_inv]
  rw [abs_le]; constructor <;> linarith
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem continuous_of_tendsto_tnorm (hB : ∀ x, |φ x| ≤ B)
    (h1 : Tendsto (tnorm φ) (𝓝 1) (𝓝 0)) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have ht : Tendsto (fun x => x₀ * x⁻¹) (𝓝 x₀) (𝓝 1) := by
    have := (continuous_const.mul continuous_inv).tendsto x₀ (f := fun x : G => x₀ * x⁻¹)
    simpa using this
  have h2 := h1.comp ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h2
  have := abs_ldiff_le_tnorm hB (x₀ * x⁻¹) x₀
  rw [ldiff_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at this
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact this
theorem tendsto_tnorm_nhds_one (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (tnorm φ) (𝓝 1) (𝓝 0) := by
  set K := tsupport φ
  have key : ∀ ε > 0, ∀ᶠ g in 𝓝 (1 : G), ∀ x, |ldiff g φ x| < ε := by
    intro ε hε
    have P1 : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K, |φ (g⁻¹ * y) - φ y| < ε := by
      refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hcont : Continuous fun z : G × G => |φ (z.1⁻¹ * z.2) - φ z.2| := by fun_prop
      exact (hcont.tendsto (1, y)).eventually_lt_const (by simpa using hε)
    have P2 : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K, |φ (g * y) - φ y| < ε := by
      refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hcont : Continuous fun z : G × G => |φ (z.1 * z.2) - φ z.2| := by fun_prop
      exact (hcont.tendsto (1, y)).eventually_lt_const (by simpa using hε)
    filter_upwards [P1, P2] with g h1 h2 x
    rw [ldiff_apply]
    by_cases hx : x ∈ K
    · rw [abs_sub_comm]; exact h1 x hx
    by_cases hy : g⁻¹ * x ∈ K
    · have := h2 _ hy
      rwa [mul_inv_cancel_left] at this
    rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]
    simpa using hε
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [key (ε / 2) (half_pos hε)] with g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tnorm_nonneg φ g)]
  exact (tnorm_le fun x => (hg x).le).trans_lt (half_lt_self hε)
end TNorm
section Conv
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} {ψ η : G → ℝ}
noncomputable def conv (μ : Measure G) (ψ η : G → ℝ) (x : G) : ℝ := ∫ y, ψ y * η (y⁻¹ * x) ∂μ
theorem conv_apply (μ : Measure G) (ψ η : G → ℝ) (x : G) :
    conv μ ψ η x = ∫ y, ψ y * η (y⁻¹ * x) ∂μ := rfl
theorem conv_mul_right (μ : Measure G) (ψ η : G → ℝ) (x h : G) :
    conv μ ψ η (x * h) = conv μ ψ (fun z => η (z * h)) x := by
  simp only [conv_apply, mul_assoc]
theorem exists_ne_zero_of_conv_ne_zero {x : G} (h : conv μ ψ η x ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ η (y⁻¹ * x) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  rw [conv_apply]
  have : (fun y => ψ y * η (y⁻¹ * x)) = fun _ => 0 := by
    ext y
    by_cases hy : ψ y = 0
    · simp [hy]
    · simp [hne y hy]
  rw [this, integral_zero]
theorem support_conv_subset : support (conv μ ψ η) ⊆ support ψ * support η := by
  intro x hx
  obtain ⟨y, hy, hy'⟩ := exists_ne_zero_of_conv_ne_zero hx
  exact ⟨y, hy, y⁻¹ * x, hy', mul_inv_cancel_left y x⟩
theorem mem_mul_of_conv_ne_zero {S T : Set G} (hS : support ψ ⊆ S) (hT : support η ⊆ T)
    {x : G} (h : conv μ ψ η x ≠ 0) : x ∈ S * T :=
  mul_subset_mul hS hT (support_conv_subset h)
theorem conv_nonneg (hψ : ∀ y, 0 ≤ ψ y) (hη : ∀ z, 0 ≤ η z) (x : G) : 0 ≤ conv μ ψ η x :=
  integral_nonneg fun y => mul_nonneg (hψ y) (hη _)
theorem abs_conv_le {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞) (hψ : ∀ y ∈ S, |ψ y| ≤ a)
    (hψS : ∀ y ∉ S, ψ y = 0) (hη : ∀ z, |η z| ≤ b) (x : G) :
    |conv μ ψ η x| ≤ a * b * (μ S).toReal := by
  refine abs_integral_le_mul_measure hμS (fun y hy => ?_) (fun y hy => by simp [hψS y hy])
  rw [abs_mul]
  exact mul_le_mul (hψ y hy) (hη _) (abs_nonneg _) ((abs_nonneg _).trans (hψ y hy))
theorem conv_le {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞) (hψ : ∀ y ∈ S, |ψ y| ≤ a)
    (hψS : ∀ y ∉ S, ψ y = 0) (hη : ∀ z, |η z| ≤ b) (x : G) :
    conv μ ψ η x ≤ a * b * (μ S).toReal :=
  (le_abs_self _).trans (abs_conv_le hμS hψ hψS hη x)
theorem abs_conv_le_integral {b : ℝ} (hψ : Integrable ψ μ) (hη : ∀ z, |η z| ≤ b) (x : G) :
    |conv μ ψ η x| ≤ (∫ y, |ψ y| ∂μ) * b := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hψ.abs.mul_const b) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hη _) (abs_nonneg _)
variable [MeasurableMul G]
theorem integrable_ldiff [μ.IsMulLeftInvariant] (hψ : Integrable ψ μ) (g : G) :
    Integrable (ldiff g ψ) μ :=
  hψ.sub (hψ.comp_mul_left g⁻¹)
theorem measurable_ldiff {f : G → ℝ} (hf : Measurable f) (g : G) : Measurable (ldiff g f) :=
  hf.sub (hf.comp (measurable_const_mul g⁻¹))
theorem measure_smul_set [μ.IsMulLeftInvariant] (g : G) (S : Set G) : μ (g • S) = μ S := by
  rw [← Set.preimage_smul_inv, ← measure_preimage_mul μ g⁻¹ S]
  rfl
theorem conv_comp_mul_left [μ.IsMulLeftInvariant] (g x : G) :
    conv μ (fun y => ψ (g * y)) η x = conv μ ψ η (g * x) := by
  rw [conv_apply, conv_apply,
    ← integral_mul_left_eq_self (fun y => ψ y * η (y⁻¹ * (g * x))) g]
  congr 1; ext y
  congr 2; group
variable [MeasurableInv G]
theorem integrable_conv_integrand {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (x : G) : Integrable (fun y => ψ y * η (y⁻¹ * x)) μ :=
  hψ.mul_bdd (hη.comp (measurable_inv.mul_const x)).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hηb _)
theorem le_conv {U : Set G} {b c : ℝ} (hU : MeasurableSet U) (hψ : Integrable ψ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (hψ0 : ∀ y, 0 ≤ ψ y) (hη0 : ∀ z, 0 ≤ η z)
    {x : G} (hc : ∀ y ∈ U, c ≤ ψ y * η (y⁻¹ * x)) : c * (μ U).toReal ≤ conv μ ψ η x := by
  by_cases hμU : μ U = ∞
  · simpa [hμU] using conv_nonneg hψ0 hη0 x
  have hi := integrable_conv_integrand hψ hη hηb x
  calc c * (μ U).toReal ≤ ∫ y in U, ψ y * η (y⁻¹ * x) ∂μ :=
        setIntegral_ge_of_const_le_real hU hμU hc hi.integrableOn
    _ ≤ conv μ ψ η x :=
        setIntegral_le_integral hi (Eventually.of_forall fun y => mul_nonneg (hψ0 y) (hη0 _))
theorem conv_sub_left {b : ℝ} {ψ₁ ψ₂ : G → ℝ} (hψ₁ : Integrable ψ₁ μ) (hψ₂ : Integrable ψ₂ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (x : G) :
    conv μ (ψ₁ - ψ₂) η x = conv μ ψ₁ η x - conv μ ψ₂ η x := by
  simp only [conv_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_conv_integrand hψ₁ hη hηb x)
    (integrable_conv_integrand hψ₂ hη hηb x)
theorem conv_sub_right {b₁ b₂ : ℝ} {η₁ η₂ : G → ℝ} (hψ : Integrable ψ μ)
    (hη₁ : Measurable η₁) (hη₁b : ∀ z, |η₁ z| ≤ b₁) (hη₂ : Measurable η₂)
    (hη₂b : ∀ z, |η₂ z| ≤ b₂) (x : G) :
    conv μ ψ (η₁ - η₂) x = conv μ ψ η₁ x - conv μ ψ η₂ x := by
  simp only [conv_apply, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_conv_integrand hψ hη₁ hη₁b x)
    (integrable_conv_integrand hψ hη₂ hη₂b x)
theorem ldiff_conv [μ.IsMulLeftInvariant] {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (g : G) : ldiff g (conv μ ψ η) = conv μ (ldiff g ψ) η := by
  ext x
  have h := conv_sub_left hψ (hψ.comp_mul_left g⁻¹) hη hηb x
  rw [conv_comp_mul_left] at h
  rw [ldiff_apply, ← h]
  rfl
theorem ldiff_ldiff_conv [μ.IsMulLeftInvariant] {b : ℝ} (hψ : Integrable ψ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (g k x : G) :
    ldiff k (ldiff g (conv μ ψ η)) x
      = ∫ y, ldiff g ψ y * ldiff (y⁻¹ * k * y) η (y⁻¹ * x) ∂μ := by
  rw [ldiff_conv hψ hη hηb g, ldiff_apply, conv_apply, conv_apply,
    ← integral_sub (integrable_conv_integrand (integrable_ldiff hψ g) hη hηb x)
      (integrable_conv_integrand (integrable_ldiff hψ g) hη hηb (k⁻¹ * x))]
  congr 1; ext y
  have e : (y⁻¹ * k * y)⁻¹ * (y⁻¹ * x) = y⁻¹ * (k⁻¹ * x) := by group
  simp only [ldiff_apply]
  rw [e, mul_sub]
theorem tnorm_conv_le [μ.IsMulLeftInvariant] {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞)
    (hψ : Measurable ψ) (hψb : ∀ y, |ψ y| ≤ a) (hψS : ∀ y ∉ S, ψ y = 0)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (g : G) :
    tnorm (conv μ ψ η) g ≤ 2 * (μ S).toReal * b * tnorm ψ g := by
  have hψi : Integrable ψ μ := integrable_of_bdd_of_notMem_eq_zero hψ hψb hμS hψS
  set S' : Set G := S ∪ (fun y => g⁻¹ * y) ⁻¹' S
  have hS'le : μ S' ≤ μ S + μ S :=
    (measure_union_le _ _).trans (by rw [measure_preimage_mul])
  have hμS' : μ S' ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hμS, hμS⟩) hS'le
  have hS'real : (μ S').toReal ≤ 2 * (μ S).toReal := by
    rw [two_mul, ← ENNReal.toReal_add hμS hμS]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hμS, hμS⟩) hS'le
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hηb 1)
  refine tnorm_le fun x => ?_
  rw [ldiff_conv hψi hη hηb g]
  refine (abs_conv_le hμS' (fun y _ => abs_ldiff_le_tnorm hψb g y) (fun y hy => ?_) hηb x).trans ?_
  · simp only [S', mem_union, mem_preimage, not_or] at hy
    simp [hψS _ hy.1, hψS _ hy.2]
  · have := mul_le_mul_of_nonneg_left hS'real (mul_nonneg (tnorm_nonneg ψ g) hb0)
    linarith
theorem abs_conv_mul_right_sub_le {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (x h : G) :
    |conv μ ψ η (x * h) - conv μ ψ η x|
      ≤ (∫ y, |ψ y| ∂μ) * tnorm (fun z => η z⁻¹) h := by
  have hη' : ∀ z, |(fun z => η z⁻¹) z| ≤ b := fun z => hηb _
  rw [conv_mul_right, ← conv_sub_right (η₁ := fun z => η (z * h)) hψ
    (hη.comp (measurable_mul_const h)) (fun z => hηb _) hη hηb x]
  refine abs_conv_le_integral hψ (fun z => ?_) x
  have := abs_ldiff_le_tnorm hη' h z⁻¹
  simp only [ldiff_apply, inv_inv, mul_inv_rev] at this
  rw [Pi.sub_apply, abs_sub_comm]
  exact this
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
theorem tendsto_tnorm_conv [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {b : ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) : Tendsto (tnorm (conv μ ψ η)) (𝓝 1) (𝓝 0) := by
  obtain ⟨a, ha⟩ := hψc.exists_bound_of_continuous hψ
  have hμS : μ (tsupport ψ) ≠ ∞ := hψc.measure_lt_top.ne
  have h0 : ∀ y ∉ tsupport ψ, ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hle := tnorm_conv_le (μ := μ) hμS hψ.measurable (fun y => ha y) h0 hη hηb
  have ht := (tendsto_tnorm_nhds_one hψ hψc).const_mul (2 * (μ (tsupport ψ)).toReal * b)
  rw [mul_zero] at ht
  exact squeeze_zero (fun g => tnorm_nonneg _ g) hle ht
end Conv
end HSFormal.GY
end
section
noncomputable section
namespace HSFormal.GY
open MeasureTheory Filter Topology Set
open scoped Pointwise ENNReal
namespace GleasonAux
section ListAux
variable {G : Type*}
theorem sum_map_nonneg {ν : G → ℝ} (hν : ∀ g, 0 ≤ ν g) (l : List G) : 0 ≤ (l.map ν).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact hν a
theorem le_sum_map_of_mem {ν : G → ℝ} (hν : ∀ g, 0 ≤ ν g) {l : List G} {a : G} (ha : a ∈ l) :
    ν a ≤ (l.map ν).sum :=
  List.single_le_sum (fun x hx => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact hν b) _
    (List.mem_map_of_mem ha)
theorem length_mul_le_sum_map {ν : G → ℝ} {c : ℝ} (hν : ∀ g, c ≤ ν g) (l : List G) :
    (l.length : ℝ) * c ≤ (l.map ν).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith [hν a]
theorem sum_map_add_const (ν : G → ℝ) (ε : ℝ) (l : List G) :
    (l.map fun g => ν g + ε).sum = (l.map ν).sum + l.length * ε := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring
theorem exists_nhds_list_prod_mem [Monoid G] [TopologicalSpace G] [ContinuousMul G] (L : ℕ)
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ W ∈ 𝓝 (1 : G), ∀ l : List G, (∀ h ∈ l, h ∈ W) → l.length ≤ L → l.prod ∈ V := by
  induction L generalizing V with
  | zero =>
    refine ⟨V, hV, fun l _ hl => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), List.prod_nil]
    exact mem_of_mem_nhds hV
  | succ L ih =>
    obtain ⟨V', hV'o, hV'1, hV'⟩ := exists_open_nhds_one_mul_subset hV
    obtain ⟨W, hW, hWl⟩ := ih (hV'o.mem_nhds hV'1)
    refine ⟨W ∩ V', inter_mem hW (hV'o.mem_nhds hV'1), fun l hl hlen => ?_⟩
    cases l with
    | nil => simpa using mem_of_mem_nhds hV
    | cons a l =>
      rw [List.prod_cons]
      apply hV'
      refine Set.mul_mem_mul (hl a (List.mem_cons.2 (Or.inl rfl))).2 ?_
      refine hWl l (fun h hh => (hl h (List.mem_cons.2 (Or.inr hh))).1) ?_
      simpa using hlen
end ListAux
section Bump
variable {G : Type*} [Group G]
def chainDist (ν : G → ℝ) (U : Set G) (x : G) : ℝ :=
  ⨅ l : {l : List G // l.prod⁻¹ * x ∈ U}, (l.1.map ν).sum
def bump (M : ℝ) (ν : G → ℝ) (U : Set G) (x : G) : ℝ := max (1 - M * chainDist ν U x) 0
variable {ν : G → ℝ} {U : Set G} {M : ℝ}
theorem chainDist_nonneg (hν : ∀ g, 0 ≤ ν g) (x : G) : 0 ≤ chainDist ν U x :=
  Real.iInf_nonneg fun l => sum_map_nonneg hν l.1
theorem bddBelow_chainDist (hν : ∀ g, 0 ≤ ν g) (x : G) :
    BddBelow (range fun l : {l : List G // l.prod⁻¹ * x ∈ U} => (l.1.map ν).sum) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact sum_map_nonneg hν l.1⟩
theorem chainDist_le (hν : ∀ g, 0 ≤ ν g) {x : G} (l : List G) (hl : l.prod⁻¹ * x ∈ U) :
    chainDist ν U x ≤ (l.map ν).sum :=
  ciInf_le (bddBelow_chainDist hν x) ⟨l, hl⟩
theorem chainDist_eq_zero (hν : ∀ g, 0 ≤ ν g) {x : G} (hx : x ∈ U) : chainDist ν U x = 0 :=
  le_antisymm (by simpa using chainDist_le hν (U := U) [] (by simpa using hx))
    (chainDist_nonneg hν x)
theorem nonempty_chain (h1 : (1 : G) ∈ U) (x : G) :
    Nonempty {l : List G // l.prod⁻¹ * x ∈ U} :=
  ⟨⟨[x], by simpa using h1⟩⟩
theorem chainDist_lt_iff (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) {x : G} {c : ℝ} :
    chainDist ν U x < c ↔ ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ (l.map ν).sum < c := by
  have := nonempty_chain h1 x
  rw [chainDist, ciInf_lt_iff (bddBelow_chainDist hν x)]
  constructor
  · rintro ⟨l, hl⟩; exact ⟨l.1, l.2, hl⟩
  · rintro ⟨l, hl, hc⟩; exact ⟨⟨l, hl⟩, hc⟩
theorem chainDist_mul_le (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (h x : G) :
    chainDist ν U (h * x) ≤ ν h + chainDist ν U x := by
  have := nonempty_chain h1 x
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun l => ?_
  rw [sub_le_iff_le_add']
  have hmem : (h :: l.1).prod⁻¹ * (h * x) ∈ U := by
    simpa [List.prod_cons, mul_inv_rev, mul_assoc] using l.2
  simpa using chainDist_le hν (h :: l.1) hmem
theorem abs_chainDist_sub_le (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g)
    (h1 : (1 : G) ∈ U) (g x : G) :
    |chainDist ν U x - chainDist ν U (g⁻¹ * x)| ≤ ν g := by
  have a := chainDist_mul_le hν h1 g⁻¹ x
  have b := chainDist_mul_le hν h1 g (g⁻¹ * x)
  rw [mul_inv_cancel_left] at b
  rw [hsymm] at a
  rw [abs_le]; constructor <;> linarith
theorem bump_nonneg (x : G) : 0 ≤ bump M ν U x := le_max_right _ _
theorem bump_le_one (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (x : G) : bump M ν U x ≤ 1 :=
  max_le (by nlinarith [chainDist_nonneg hν (U := U) x]) zero_le_one
theorem abs_bump_le (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (x : G) : |bump M ν U x| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one hM hν x
theorem bump_eq_one (hν : ∀ g, 0 ≤ ν g) {x : G} (hx : x ∈ U) : bump M ν U x = 1 := by
  simp [bump, chainDist_eq_zero hν hx]
theorem abs_ldiff_bump_le (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g)
    (h1 : (1 : G) ∈ U) (g x : G) : |ldiff g (bump M ν U) x| ≤ M * ν g := by
  rw [ldiff_apply, bump, bump]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - M * chainDist ν U x - (1 - M * chainDist ν U (g⁻¹ * x))
      = -(M * (chainDist ν U x - chainDist ν U (g⁻¹ * x))) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (abs_chainDist_sub_le hν hsymm h1 g x) hM
theorem exists_of_bump_ne_zero (hM : 0 < M) (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) {x : G}
    (hx : bump M ν U x ≠ 0) : ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ M * (l.map ν).sum < 1 := by
  have h : M * chainDist ν U x < 1 := by
    by_contra h
    push Not at h
    exact hx (max_eq_right (by linarith))
  have h' : chainDist ν U x < 1 / M := by rw [lt_div_iff₀ hM]; linarith
  obtain ⟨l, hl, hs⟩ := (chainDist_lt_iff hν h1).1 h'
  exact ⟨l, hl, by rw [lt_div_iff₀ hM] at hs; linarith⟩
variable [TopologicalSpace G] [ContinuousMul G]
theorem isOpen_setOf_chainDist_lt (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (hU : IsOpen U)
    (c : ℝ) : IsOpen {x | chainDist ν U x < c} := by
  have : {x | chainDist ν U x < c}
      = ⋃ l ∈ {l : List G | (l.map ν).sum < c}, (fun x => l.prod⁻¹ * x) ⁻¹' U := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop,
      chainDist_lt_iff hν h1]
    exact ⟨fun ⟨l, h, h'⟩ => ⟨l, h', h⟩, fun ⟨l, h, h'⟩ => ⟨l, h', h⟩⟩
  rw [this]
  exact isOpen_biUnion fun l _ => hU.preimage (continuous_const_mul _)
theorem measurable_bump [MeasurableSpace G] [OpensMeasurableSpace G] (hM : 0 < M)
    (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (hU : IsOpen U) : Measurable (bump M ν U) := by
  refine measurable_of_Ioi fun t => IsOpen.measurableSet ?_
  rcases lt_or_ge t 0 with ht | ht
  · convert isOpen_univ
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact ht.trans_le (bump_nonneg x)
  · have : bump M ν U ⁻¹' Set.Ioi t = {x | chainDist ν U x < (1 - t) / M} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, bump, lt_max_iff,
        lt_div_iff₀ hM]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h; left; linarith
    rw [this]
    exact isOpen_setOf_chainDist_lt hν h1 hU _
end Bump
end GleasonAux
open GleasonAux
structure GleasonData (G : Type*) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) where
  B : NSSBase G
  U₀ : Set G
  U₁ : Set G
  U₂ : Set G
  L : ℕ
  m₄ : ℝ
  c₂ : ℝ
  isOpen_U₀ : IsOpen U₀
  one_mem_U₀ : (1 : G) ∈ U₀
  inv_U₀ : U₀⁻¹ = U₀
  S₄_sub : U₀ * U₀ * (U₀ * U₀) ⊆ B.Ub
  L_pos : 0 < L
  inv_U₁ : U₁⁻¹ = U₁
  prod_mem : ∀ l : List G, (∀ h ∈ l, h ∈ U₁) → l.length ≤ L → l.prod ∈ U₀
  U₂_sub : U₂ ⊆ U₀
  conj_mem : ∀ k ∈ U₂, ∀ y ∈ U₀ * (U₀ * U₀), y⁻¹ * k * y ∈ U₁
  m₄_nonneg : 0 ≤ m₄
  escNorm_le_m₄ : ∀ g, escNorm U₀ g ≤ m₄ * escNorm (U₀ * U₀ * (U₀ * U₀)) g
  c₂_nonneg : 0 ≤ c₂
  escNorm_le_c₂ : ∀ g, escNorm U₂ g ≤ c₂ * escNorm U₀ g
  L_large : m₄ / (μ U₀).toReal * (μ (U₀ * (U₀ * U₀))).toReal / L ≤ 1 / 2
namespace GleasonData
section Defs
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  (D : GleasonData G μ)
def ν (ε : ℝ) (g : G) : ℝ := escNorm D.U₀ g + ε
open Classical in
def ν₁ (g : G) : ℝ := if g ∈ D.U₁ then (D.L : ℝ)⁻¹ else 1
def ψ (M ε : ℝ) : G → ℝ := bump M (D.ν ε) D.U₀
def η : G → ℝ := bump 1 D.ν₁ D.U₀
def φ (M ε : ℝ) : G → ℝ := conv μ (D.ψ M ε) D.η
def a₀ : ℝ := (μ D.U₀).toReal
def b₃ : ℝ := (μ (D.U₀ * (D.U₀ * D.U₀))).toReal
def B₀ : ℝ := (μ (D.U₀ * D.U₀)).toReal
def Bc : ℝ := D.m₄ / D.a₀ * D.B₀ * D.c₂
def H13 (M ε : ℝ) : Prop := ∀ l : List G, escNorm D.U₀ l.prod ≤ M * (l.map (D.ν ε)).sum
theorem a₀_nonneg : 0 ≤ D.a₀ := ENNReal.toReal_nonneg
theorem b₃_nonneg : 0 ≤ D.b₃ := ENNReal.toReal_nonneg
theorem B₀_nonneg : 0 ≤ D.B₀ := ENNReal.toReal_nonneg
theorem Bc_nonneg : 0 ≤ D.Bc := by
  have := D.m₄_nonneg; have := D.a₀_nonneg; have := D.B₀_nonneg; have := D.c₂_nonneg
  unfold Bc; positivity
theorem L_large' : D.m₄ / D.a₀ * D.b₃ / D.L ≤ 1 / 2 := D.L_large
theorem one_mem_S₂ : (1 : G) ∈ D.U₀ * D.U₀ := ⟨1, D.one_mem_U₀, 1, D.one_mem_U₀, one_mul 1⟩
theorem S₂_sub_S₃ : D.U₀ * D.U₀ ⊆ D.U₀ * (D.U₀ * D.U₀) :=
  fun y hy => ⟨1, D.one_mem_U₀, y, hy, one_mul y⟩
theorem U₀_sub_S₂ : D.U₀ ⊆ D.U₀ * D.U₀ := fun y hy => ⟨1, D.one_mem_U₀, y, hy, one_mul y⟩
theorem S₃_sub_S₄ : D.U₀ * (D.U₀ * D.U₀) ⊆ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  Set.mul_subset_mul D.U₀_sub_S₂ subset_rfl
theorem S₂_sub_S₄ : D.U₀ * D.U₀ ⊆ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  D.S₂_sub_S₃.trans D.S₃_sub_S₄
theorem U₀_sub_Ub : D.U₀ ⊆ D.B.Ub := (D.U₀_sub_S₂.trans D.S₂_sub_S₄).trans D.S₄_sub
theorem ν_nonneg {ε : ℝ} (hε : 0 ≤ ε) (g : G) : 0 ≤ D.ν ε g :=
  add_nonneg (escNorm_nonneg _ _) hε
theorem ν_inv (ε : ℝ) (g : G) : D.ν ε g⁻¹ = D.ν ε g := by
  simp only [ν, escNorm_inv D.inv_U₀]
theorem escNorm_le_ν {ε : ℝ} (hε : 0 ≤ ε) (g : G) : escNorm D.U₀ g ≤ D.ν ε g :=
  le_add_of_nonneg_right hε
theorem L_pos' : (0 : ℝ) < D.L := by exact_mod_cast D.L_pos
theorem ν₁_nonneg (g : G) : 0 ≤ D.ν₁ g := by
  unfold ν₁; split_ifs
  · exact inv_nonneg.2 D.L_pos'.le
  · exact zero_le_one
theorem inv_L_le_ν₁ (g : G) : (D.L : ℝ)⁻¹ ≤ D.ν₁ g := by
  unfold ν₁; split_ifs
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast D.L_pos)
theorem ν₁_of_mem {g : G} (hg : g ∈ D.U₁) : D.ν₁ g = (D.L : ℝ)⁻¹ := by simp [ν₁, hg]
theorem ν₁_of_notMem {g : G} (hg : g ∉ D.U₁) : D.ν₁ g = 1 := by simp [ν₁, hg]
theorem ν₁_inv (g : G) : D.ν₁ g⁻¹ = D.ν₁ g := by
  have : g⁻¹ ∈ D.U₁ ↔ g ∈ D.U₁ := by
    rw [← Set.mem_inv, D.inv_U₁]
  by_cases hg : g ∈ D.U₁
  · rw [D.ν₁_of_mem hg, D.ν₁_of_mem (this.2 hg)]
  · rw [D.ν₁_of_notMem hg, D.ν₁_of_notMem (fun h => hg (this.1 h))]
theorem H13_mono {M M' ε : ℝ} (h : D.H13 M ε) (hMM : M ≤ M') (hε : 0 ≤ ε) : D.H13 M' ε :=
  fun l => (h l).trans (mul_le_mul_of_nonneg_right hMM (sum_map_nonneg (D.ν_nonneg hε) l))
theorem H13_init {ε : ℝ} (hε : 0 < ε) : D.H13 ε⁻¹ ε := by
  intro l
  cases l with
  | nil => simp [escNorm_one D.one_mem_U₀]
  | cons a l =>
    have h1 : ε ≤ ((a :: l).map (D.ν ε)).sum := by
      have := le_sum_map_of_mem (D.ν_nonneg hε.le) (List.mem_cons.2 (Or.inl rfl) : a ∈ a :: l)
      have h3 : ε ≤ D.ν ε a := le_add_of_nonneg_left (escNorm_nonneg _ _)
      linarith
    calc escNorm D.U₀ (a :: l).prod ≤ 1 := escNorm_le_one _ _
      _ = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ ε⁻¹ * ((a :: l).map (D.ν ε)).sum := by gcongr
theorem mem_S₂_of_ψ_ne_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : D.ψ M ε x ≠ 0) : x ∈ D.U₀ * D.U₀ := by
  obtain ⟨l, hl, hs⟩ := exists_of_bump_ne_zero hM (D.ν_nonneg hε) D.one_mem_U₀ hx
  have hp := mem_of_escNorm_lt_one ((h13 l).trans_lt hs)
  have e : x = l.prod * (l.prod⁻¹ * x) := by group
  rw [e]
  exact Set.mul_mem_mul hp hl
theorem mem_S₂_of_η_ne_zero {x : G} (hx : D.η x ≠ 0) : x ∈ D.U₀ * D.U₀ := by
  obtain ⟨l, hl, hs⟩ := exists_of_bump_ne_zero one_pos D.ν₁_nonneg D.one_mem_U₀ hx
  rw [one_mul] at hs
  have hall : ∀ h ∈ l, h ∈ D.U₁ := by
    intro h hh
    by_contra hn
    have := le_sum_map_of_mem D.ν₁_nonneg hh
    rw [D.ν₁_of_notMem hn] at this
    linarith
  have hlen : l.length ≤ D.L := by
    have h1 := length_mul_le_sum_map D.inv_L_le_ν₁ l
    have h2 : (l.length : ℝ) * (D.L : ℝ)⁻¹ < 1 := h1.trans_lt hs
    rw [← div_eq_mul_inv, div_lt_one D.L_pos'] at h2
    exact_mod_cast h2.le
  have hp := D.prod_mem l hall hlen
  have e : x = l.prod * (l.prod⁻¹ * x) := by group
  rw [e]
  exact Set.mul_mem_mul hp hl
theorem ψ_eq_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : x ∉ D.U₀ * D.U₀) : D.ψ M ε x = 0 := by
  by_contra h; exact hx (D.mem_S₂_of_ψ_ne_zero hM hε h13 h)
theorem η_eq_zero {x : G} (hx : x ∉ D.U₀ * D.U₀) : D.η x = 0 := by
  by_contra h; exact hx (D.mem_S₂_of_η_ne_zero h)
theorem ψ_nonneg (M ε : ℝ) (x : G) : 0 ≤ D.ψ M ε x := bump_nonneg x
theorem η_nonneg (x : G) : 0 ≤ D.η x := bump_nonneg x
theorem abs_ψ_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (x : G) : |D.ψ M ε x| ≤ 1 :=
  abs_bump_le hM (D.ν_nonneg hε) x
theorem abs_η_le (x : G) : |D.η x| ≤ 1 := abs_bump_le zero_le_one D.ν₁_nonneg x
theorem ψ_eq_one (M : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {x : G} (hx : x ∈ D.U₀) : D.ψ M ε x = 1 :=
  bump_eq_one (D.ν_nonneg hε) hx
theorem η_eq_one {x : G} (hx : x ∈ D.U₀) : D.η x = 1 := bump_eq_one D.ν₁_nonneg hx
theorem abs_ldiff_ψ_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (g x : G) :
    |ldiff g (D.ψ M ε) x| ≤ M * D.ν ε g :=
  abs_ldiff_bump_le hM (D.ν_nonneg hε) (D.ν_inv ε) D.one_mem_U₀ g x
theorem abs_ldiff_η_le {k : G} (hk : k ∈ D.U₁) (x : G) : |ldiff k D.η x| ≤ (D.L : ℝ)⁻¹ := by
  have := abs_ldiff_bump_le zero_le_one D.ν₁_nonneg D.ν₁_inv D.one_mem_U₀ k x
  rwa [one_mul, D.ν₁_of_mem hk] at this
end Defs
section Conv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] (D : GleasonData G μ)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_ne_top {S : Set G} (hS : S ⊆ D.B.Ub) : μ S ≠ ∞ :=
  ((measure_mono (hS.trans subset_closure)).trans_lt
    D.B.isCompact_closure.measure_lt_top).ne
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem a₀_pos : 0 < D.a₀ :=
  ENNReal.toReal_pos (D.isOpen_U₀.measure_pos μ ⟨1, D.one_mem_U₀⟩).ne'
    (D.measure_ne_top D.U₀_sub_Ub)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_S₂_ne_top : μ (D.U₀ * D.U₀) ≠ ∞ := D.measure_ne_top (D.S₂_sub_S₄.trans D.S₄_sub)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_S₃_ne_top : μ (D.U₀ * (D.U₀ * D.U₀)) ≠ ∞ :=
  D.measure_ne_top (D.S₃_sub_S₄.trans D.S₄_sub)
omit [μ.IsHaarMeasure] in
theorem measurable_ψ {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) : Measurable (D.ψ M ε) :=
  measurable_bump hM (D.ν_nonneg hε) D.one_mem_U₀ D.isOpen_U₀
omit [μ.IsHaarMeasure] in
theorem measurable_η : Measurable D.η :=
  measurable_bump one_pos D.ν₁_nonneg D.one_mem_U₀ D.isOpen_U₀
theorem integrable_ψ {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    Integrable (D.ψ M ε) μ :=
  integrable_of_bdd_of_notMem_eq_zero (D.measurable_ψ hM hε) (D.abs_ψ_le hM.le hε)
    D.measure_S₂_ne_top fun _ hy => D.ψ_eq_zero hM hε h13 hy
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem φ_nonneg (M ε : ℝ) (x : G) : 0 ≤ D.φ M ε x :=
  conv_nonneg (D.ψ_nonneg M ε) D.η_nonneg x
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem abs_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (x : G) :
    |D.φ M ε x| ≤ D.B₀ := by
  have := abs_conv_le (μ := μ) (S := D.U₀ * D.U₀) D.measure_S₂_ne_top
    (fun y _ => D.abs_ψ_le hM.le hε y) (fun _ hy => D.ψ_eq_zero hM hε h13 hy) D.abs_η_le x
  rw [one_mul, one_mul] at this
  exact this
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem mem_S₄_of_φ_ne_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : D.φ M ε x ≠ 0) : x ∈ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  mem_mul_of_conv_ne_zero (fun _ hy => D.mem_S₂_of_ψ_ne_zero hM hε h13 hy)
    (fun _ hy => D.mem_S₂_of_η_ne_zero hy) hx
theorem a₀_le_φ_one {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    D.a₀ ≤ D.φ M ε 1 := by
  have := le_conv (μ := μ) (U := D.U₀) (c := 1) D.isOpen_U₀.measurableSet
    (D.integrable_ψ hM hε h13) D.measurable_η D.abs_η_le (D.ψ_nonneg M ε) D.η_nonneg
    (x := 1) fun y hy => by
      have hy' : y⁻¹ ∈ D.U₀ := by rw [← Set.mem_inv, D.inv_U₀]; exact hy
      rw [D.ψ_eq_one M hε hy, mul_one, D.η_eq_one hy', mul_one]
  rw [one_mul] at this
  exact this
theorem escNorm_le_tnorm {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (g : G) :
    escNorm D.U₀ g ≤ D.m₄ / D.a₀ * tnorm (D.φ M ε) g := by
  have hB := D.abs_φ_le hM hε h13
  have ha₀ := D.a₀_pos
  have hs := tnorm_nonneg (D.φ M ε) g
  have key : escNorm (D.U₀ * D.U₀ * (D.U₀ * D.U₀)) g ≤ tnorm (D.φ M ε) g / D.a₀ := by
    rw [escNorm_le_iff (div_nonneg hs ha₀.le)]
    intro i hi hic
    have his : (i : ℝ) * tnorm (D.φ M ε) g < D.a₀ := by
      rw [mul_div_assoc', div_lt_one ha₀] at hic; exact hic
    have h1 : |ldiff (g⁻¹ ^ i) (D.φ M ε) 1| ≤ tnorm (D.φ M ε) (g⁻¹ ^ i) :=
      abs_ldiff_le_tnorm hB _ 1
    have h2 : tnorm (D.φ M ε) (g⁻¹ ^ i) ≤ i * tnorm (D.φ M ε) g⁻¹ := tnorm_pow_le hB _ _
    rw [tnorm_inv hB] at h2
    have h3 : ldiff (g⁻¹ ^ i) (D.φ M ε) 1 = D.φ M ε 1 - D.φ M ε (g ^ i) := by
      simp [ldiff_apply, inv_pow]
    have h4 := D.a₀_le_φ_one hM hε h13
    refine D.mem_S₄_of_φ_ne_zero hM hε h13 fun h0 => ?_
    rw [h3, h0, sub_zero, abs_of_nonneg (D.φ_nonneg M ε 1)] at h1
    linarith
  calc escNorm D.U₀ g ≤ D.m₄ * escNorm (D.U₀ * D.U₀ * (D.U₀ * D.U₀)) g := D.escNorm_le_m₄ g
    _ ≤ D.m₄ * (tnorm (D.φ M ε) g / D.a₀) := by gcongr; exact D.m₄_nonneg
    _ = D.m₄ / D.a₀ * tnorm (D.φ M ε) g := by ring
theorem abs_ldiff_ldiff_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {g k : G}
    (hg : g ∈ D.U₀) (hk : k ∈ D.U₂) (x : G) :
    |ldiff k (ldiff g (D.φ M ε)) x| ≤ M * D.ν ε g * (D.L : ℝ)⁻¹ * D.b₃ := by
  have hψi := D.integrable_ψ hM hε h13
  rw [φ, ldiff_ldiff_conv hψi D.measurable_η D.abs_η_le g k x]
  refine abs_integral_le_mul_measure (S := D.U₀ * (D.U₀ * D.U₀)) D.measure_S₃_ne_top
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [abs_mul]
    have := D.ν_nonneg hε g
    exact mul_le_mul (D.abs_ldiff_ψ_le hM.le hε g y) (D.abs_ldiff_η_le (D.conj_mem k hk y hy) _)
      (abs_nonneg _) (by positivity)
  · have h1 : D.ψ M ε y = 0 := D.ψ_eq_zero hM hε h13 fun h => hy (D.S₂_sub_S₃ h)
    have h2 : D.ψ M ε (g⁻¹ * y) = 0 := D.ψ_eq_zero hM hε h13 fun h =>
      hy ⟨g, hg, g⁻¹ * y, h, mul_inv_cancel_left g y⟩
    rw [ldiff_apply, h1, h2, sub_zero, zero_mul]
theorem tnorm_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (g : G) :
    tnorm (D.φ M ε) g ≤ (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g := by
  have hB := D.abs_φ_le hM hε h13
  set c := M * D.ν ε g * (D.L : ℝ)⁻¹ * D.b₃ with hc
  have hc0 : 0 ≤ c := by
    have := D.ν_nonneg hε g; have := D.b₃_nonneg; have := D.L_pos'
    positivity
  have step : tnorm (D.φ M ε) g ≤ D.B₀ * escNorm D.U₂ g + c := by
    refine le_mul_escNorm_add D.B₀_nonneg fun n hn hpow => ?_
    have h := tnorm_pow_ge_of_le hB g n (c := c) fun i hi x => by
      obtain ⟨hi1, hin⟩ := Finset.mem_Ico.1 hi
      have hg1 : g ∈ D.U₂ := by simpa using hpow 1 le_rfl (lt_of_le_of_lt hi1 hin)
      exact D.abs_ldiff_ldiff_φ_le hM hε h13 (D.U₂_sub hg1) (hpow i hi1 hin) x
    have hgn : tnorm (D.φ M ε) (g ^ n) ≤ D.B₀ :=
      tnorm_le_of_nonneg_of_le (D.φ_nonneg M ε) (fun x => (le_abs_self _).trans (hB x)) _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hcn := mul_le_mul_of_nonneg_right hcast hc0
    rw [div_add' _ _ _ hn0.ne', le_div_iff₀ hn0]
    linarith
  have h2 := D.escNorm_le_c₂ g
  have h3 := D.escNorm_le_ν hε g
  have hB₀ := D.B₀_nonneg
  have hc₂ := D.c₂_nonneg
  calc tnorm (D.φ M ε) g ≤ D.B₀ * escNorm D.U₂ g + c := step
    _ ≤ D.B₀ * (D.c₂ * D.ν ε g) + c := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hc₂)
    _ = (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g := by rw [hc]; ring
theorem bootstrap {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    D.H13 (D.Bc + M / 2) ε := by
  intro l
  have hB := D.abs_φ_le hM hε h13
  have hK : 0 ≤ D.m₄ / D.a₀ := div_nonneg D.m₄_nonneg D.a₀_nonneg
  have hS := sum_map_nonneg (D.ν_nonneg hε) l
  have hcoef : D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L) ≤ D.Bc + M / 2 := by
    have e : D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L)
        = D.Bc + M * (D.m₄ / D.a₀ * D.b₃ / D.L) := by unfold Bc; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left D.L_large' hM.le
    linarith
  calc escNorm D.U₀ l.prod ≤ D.m₄ / D.a₀ * tnorm (D.φ M ε) l.prod :=
        D.escNorm_le_tnorm hM hε h13 _
    _ ≤ D.m₄ / D.a₀ * (l.map (tnorm (D.φ M ε))).sum := by
        gcongr; exact tnorm_list_prod_le hB l
    _ ≤ D.m₄ / D.a₀ * (l.map fun g => (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g).sum := by
        gcongr; exact List.sum_le_sum fun g _ => D.tnorm_φ_le hM hε h13 g
    _ = D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L) * (l.map (D.ν ε)).sum := by
        rw [List.sum_map_mul_left]; ring
    _ ≤ (D.Bc + M / 2) * (l.map (D.ν ε)).sum := by gcongr
theorem H13_iter {ε : ℝ} (hε : 0 < ε) (k : ℕ) : D.H13 (2 * D.Bc + ε⁻¹ / 2 ^ k) ε := by
  induction k with
  | zero =>
    refine D.H13_mono (D.H13_init hε) ?_ hε.le
    simp only [pow_zero, div_one]
    linarith [D.Bc_nonneg]
  | succ k ih =>
    have hM : 0 < 2 * D.Bc + ε⁻¹ / 2 ^ k := by have := D.Bc_nonneg; positivity
    have h := D.bootstrap hM hε.le ih
    have e : D.Bc + (2 * D.Bc + ε⁻¹ / 2 ^ k) / 2 = 2 * D.Bc + ε⁻¹ / 2 ^ (k + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [e] at h
    exact h
theorem H13_final {ε : ℝ} (hε : 0 < ε) : D.H13 (2 * D.Bc + 1) ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ε⁻¹ (one_lt_two : (1 : ℝ) < 2)
  refine D.H13_mono (D.H13_iter hε k) ?_ hε.le
  have : ε⁻¹ / 2 ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hk.le
  linarith
theorem escNorm_prod_le (l : List G) :
    escNorm D.U₀ l.prod ≤ (2 * D.Bc + 1) * (l.map (escNorm D.U₀)).sum := by
  set K := 2 * D.Bc + 1 with hK
  have hK1 : 1 ≤ K := by linarith [D.Bc_nonneg]
  have hS := sum_map_nonneg (escNorm_nonneg D.U₀) l
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hlen : (0 : ℝ) < l.length + 1 := by positivity
  set ε := δ / (K * (l.length + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have h := D.H13_final hε0 l
  have e : (l.map (D.ν ε)).sum = (l.map (escNorm D.U₀)).sum + l.length * ε :=
    sum_map_add_const (escNorm D.U₀) ε l
  rw [e] at h
  have h2 : K * (l.length * ε) ≤ δ := by
    rw [hε]
    have hKpos : 0 < K := by linarith
    rw [show K * (l.length * (δ / (K * (l.length + 1)))) = δ * (l.length / (l.length + 1)) by
      field_simp]
    have : (l.length : ℝ) / (l.length + 1) ≤ 1 := by
      rw [div_le_one hlen]; linarith
    nlinarith
  nlinarith
end Conv
end GleasonData
section Main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem NSSBase.exists_gleasonData [MeasurableSpace G] [BorelSpace G] (B : NSSBase G)
    (μ : Measure G) [μ.IsHaarMeasure] : ∃ D : GleasonData G μ, D.B = B := by
  obtain ⟨V₁, hV₁o, hV₁1, hV₁⟩ := exists_open_nhds_one_mul_subset B.mem_nhds
  obtain ⟨V₂, hV₂o, hV₂1, hV₂⟩ := exists_open_nhds_one_mul_subset (hV₁o.mem_nhds hV₁1)
  set U₀ : Set G := V₂ ∩ V₂⁻¹ with hU₀
  have hU₀o : IsOpen U₀ := hV₂o.inter hV₂o.inv
  have h1 : (1 : G) ∈ U₀ := ⟨hV₂1, by simpa using hV₂1⟩
  have hinv : U₀⁻¹ = U₀ := by rw [hU₀, Set.inter_inv, inv_inv, Set.inter_comm]
  have hU₀V₂ : U₀ ⊆ V₂ := Set.inter_subset_left
  have hS₂ : U₀ * U₀ ⊆ V₁ := (Set.mul_subset_mul hU₀V₂ hU₀V₂).trans hV₂
  have hS₄ : U₀ * U₀ * (U₀ * U₀) ⊆ B.Ub := (Set.mul_subset_mul hS₂ hS₂).trans hV₁
  have hU₀S₂ : U₀ ⊆ U₀ * U₀ := fun y hy => ⟨1, h1, y, hy, one_mul y⟩
  have h1S₂ : (1 : G) ∈ U₀ * U₀ := ⟨1, h1, 1, h1, one_mul 1⟩
  have hS₂S₄ : U₀ * U₀ ⊆ U₀ * U₀ * (U₀ * U₀) := fun y hy => ⟨1, h1S₂, y, hy, one_mul y⟩
  have hU₀Ub : U₀ ⊆ B.Ub := (hU₀S₂.trans hS₂S₄).trans hS₄
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds h1
  obtain ⟨m₄, hm₄1, hm₄⟩ := B.escNorm_le hS₄ hU₀n
  set a₀ := (μ U₀).toReal with ha₀
  set b₃ := (μ (U₀ * (U₀ * U₀))).toReal with hb₃
  have hb₃0 : 0 ≤ b₃ := ENNReal.toReal_nonneg
  have ha₀0 : 0 ≤ a₀ := ENNReal.toReal_nonneg
  set L : ℕ := ⌈2 * (m₄ / a₀ * b₃)⌉₊ + 1 with hL
  have hLpos : 0 < L := Nat.succ_pos _
  have hLlarge : m₄ / a₀ * b₃ / L ≤ 1 / 2 := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
    have : 2 * (m₄ / a₀ * b₃) ≤ L := (Nat.le_ceil _).trans (by rw [hL]; push_cast; linarith)
    rw [div_le_iff₀ hL0]
    linarith
  obtain ⟨W, hW, hWprod⟩ := exists_nhds_list_prod_mem L hU₀n
  set U₁ : Set G := W ∩ W⁻¹ with hU₁
  have hU₁n : U₁ ∈ 𝓝 (1 : G) := inter_mem hW (inv_mem_nhds_one G hW)
  have hU₁inv : U₁⁻¹ = U₁ := by rw [hU₁, Set.inter_inv, inv_inv, Set.inter_comm]
  have hev : ∀ᶠ k in 𝓝 (1 : G), ∀ y ∈ closure B.Ub, y⁻¹ * k * y ∈ U₁ := by
    refine B.isCompact_closure.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 := by fun_prop
    have ht : Tendsto (fun z : G × G => z.2⁻¹ * z.1 * z.2) (𝓝 (1, y)) (𝓝 1) := by
      simpa using hc.tendsto (1, y)
    exact ht hU₁n
  set U₂ : Set G := {k | ∀ y ∈ closure B.Ub, y⁻¹ * k * y ∈ U₁} ∩ U₀ with hU₂
  have hU₂n : U₂ ∈ 𝓝 (1 : G) := inter_mem hev hU₀n
  obtain ⟨c₂, hc₂1, hc₂⟩ := B.escNorm_le hU₀Ub hU₂n
  have hS₃Ub : U₀ * (U₀ * U₀) ⊆ B.Ub :=
    (Set.mul_subset_mul hU₀S₂ subset_rfl).trans hS₄
  exact ⟨{
    B := B
    U₀ := U₀
    U₁ := U₁
    U₂ := U₂
    L := L
    m₄ := m₄
    c₂ := c₂
    isOpen_U₀ := hU₀o
    one_mem_U₀ := h1
    inv_U₀ := hinv
    S₄_sub := hS₄
    L_pos := hLpos
    inv_U₁ := hU₁inv
    prod_mem := fun l hl hlen => hWprod l (fun h hh => (hl h hh).1) hlen
    U₂_sub := Set.inter_subset_right
    conj_mem := fun k hk y hy => hk.1 y (subset_closure (hS₃Ub hy))
    m₄_nonneg := by linarith
    escNorm_le_m₄ := hm₄
    c₂_nonneg := by linarith
    escNorm_le_c₂ := hc₂
    L_large := hLlarge }, rfl⟩
theorem NSSBase.exists_escNorm_prod_le [LocallyCompactSpace G] (B : NSSBase G) :
    ∃ U₀ : Set G, IsOpen U₀ ∧ (1 : G) ∈ U₀ ∧ U₀⁻¹ = U₀ ∧ U₀ ^ 4 ⊆ B.Ub ∧
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ l : List G, escNorm U₀ l.prod ≤ K₀ * (l.map (escNorm U₀)).sum := by
  borelize G
  obtain ⟨D, rfl⟩ := B.exists_gleasonData (Measure.haar : Measure G)
  refine ⟨D.U₀, D.isOpen_U₀, D.one_mem_U₀, D.inv_U₀, ?_, 2 * D.Bc + 1,
    by linarith [D.Bc_nonneg], D.escNorm_prod_le⟩
  have : D.U₀ ^ 4 = D.U₀ * D.U₀ * (D.U₀ * D.U₀) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [this]
  exact D.S₄_sub
end Main
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped Pointwise
namespace GleasonAux
section ProdInf
variable {G : Type*} [Group G]
def prodInf (ν : G → ℝ) (g : G) : ℝ := ⨅ l : {l : List G // l.prod = g}, (l.1.map ν).sum
variable {ν : G → ℝ}
instance nonempty_factorisation (g : G) : Nonempty {l : List G // l.prod = g} :=
  ⟨⟨[g], by simp⟩⟩
theorem bddBelow_prodInf (hν : ∀ g, 0 ≤ ν g) (g : G) :
    BddBelow (Set.range fun l : {l : List G // l.prod = g} => (l.1.map ν).sum) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact sum_map_nonneg hν l.1⟩
theorem prodInf_nonneg (hν : ∀ g, 0 ≤ ν g) (g : G) : 0 ≤ prodInf ν g :=
  Real.iInf_nonneg fun l => sum_map_nonneg hν l.1
theorem prodInf_le (hν : ∀ g, 0 ≤ ν g) {g : G} (l : List G) (hl : l.prod = g) :
    prodInf ν g ≤ (l.map ν).sum :=
  ciInf_le (bddBelow_prodInf hν g) ⟨l, hl⟩
theorem prodInf_le_self (hν : ∀ g, 0 ≤ ν g) (g : G) : prodInf ν g ≤ ν g := by
  simpa using prodInf_le hν [g] (by simp)
theorem prodInf_one (hν : ∀ g, 0 ≤ ν g) : prodInf ν (1 : G) = 0 :=
  le_antisymm (by simpa using prodInf_le hν (g := (1 : G)) [] rfl) (prodInf_nonneg hν 1)
theorem prodInf_mul_le (hν : ∀ g, 0 ≤ ν g) (g h : G) :
    prodInf ν (g * h) ≤ prodInf ν g + prodInf ν h := by
  have key : ∀ (l₁ : {l : List G // l.prod = g}) (l₂ : {l : List G // l.prod = h}),
      prodInf ν (g * h) ≤ (l₁.1.map ν).sum + (l₂.1.map ν).sum := by
    intro l₁ l₂
    have := prodInf_le hν (l₁.1 ++ l₂.1) (by rw [List.prod_append, l₁.2, l₂.2])
    simpa [List.map_append, List.sum_append] using this
  have h1 : ∀ l₁ : {l : List G // l.prod = g},
      prodInf ν (g * h) - (l₁.1.map ν).sum ≤ prodInf ν h :=
    fun l₁ => le_ciInf fun l₂ => by linarith [key l₁ l₂]
  have h2 : prodInf ν (g * h) - prodInf ν h ≤ prodInf ν g :=
    le_ciInf fun l₁ => by linarith [h1 l₁]
  linarith
theorem prodInf_inv_le (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g) (g : G) :
    prodInf ν g⁻¹ ≤ prodInf ν g := by
  refine le_ciInf fun l => ?_
  have hl : ((l.1.map fun x => x⁻¹).reverse).prod = g⁻¹ := by
    rw [← List.prod_inv_reverse, l.2]
  refine (prodInf_le hν _ hl).trans (le_of_eq ?_)
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 2
  funext x
  simp [hsymm]
theorem prodInf_inv (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g) (g : G) :
    prodInf ν g⁻¹ = prodInf ν g :=
  le_antisymm (prodInf_inv_le hν hsymm g) (by simpa using prodInf_inv_le hν hsymm g⁻¹)
theorem prodInf_pow_le (hν : ∀ g, 0 ≤ ν g) (g : G) (n : ℕ) :
    prodInf ν (g ^ n) ≤ n * prodInf ν g := by
  induction n with
  | zero => simp [prodInf_one hν]
  | succ n ih =>
    rw [pow_succ]
    calc prodInf ν (g ^ n * g) ≤ prodInf ν (g ^ n) + prodInf ν g := prodInf_mul_le hν _ _
      _ ≤ n * prodInf ν g + prodInf ν g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * prodInf ν g := by push_cast; ring
theorem le_mul_prodInf {K : ℝ} (hK : 0 < K)
    (h : ∀ l : List G, ν l.prod ≤ K * (l.map ν).sum) (g : G) : ν g ≤ K * prodInf ν g := by
  have : ν g / K ≤ prodInf ν g := le_ciInf fun l => by
    rw [div_le_iff₀ hK]
    have := h l.1
    rw [l.2] at this
    linarith
  rwa [div_le_iff₀ hK, mul_comm] at this
end ProdInf
end GleasonAux
open GleasonAux
section Main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem NSSBase.nonempty_weakGleasonNorm_of_prod_le (B : NSSBase G) {U₀ : Set G}
    (hU₀o : IsOpen U₀) (h1 : (1 : G) ∈ U₀) (hinv : U₀⁻¹ = U₀) (hU₀B : U₀ ⊆ B.Ub) {K₀ : ℝ}
    (hK₀ : 1 ≤ K₀) (hK : ∀ l : List G, escNorm U₀ l.prod ≤ K₀ * (l.map (escNorm U₀)).sum) :
    Nonempty (WeakGleasonNorm G) := by
  set N : G → ℝ := prodInf (escNorm U₀) with hNdef
  have hν : ∀ g, 0 ≤ escNorm U₀ g := escNorm_nonneg U₀
  have hsymm : ∀ g, escNorm U₀ g⁻¹ = escNorm U₀ g := escNorm_inv hinv
  have hK₀pos : 0 < K₀ := by linarith
  have hN0 : ∀ g, 0 ≤ N g := prodInf_nonneg hν
  have hNle : ∀ g, N g ≤ escNorm U₀ g := prodInf_le_self hν
  have hleN : ∀ g, escNorm U₀ g ≤ K₀ * N g := le_mul_prodInf hK₀pos hK
  have hN1 : N 1 = 0 := prodInf_one hν
  have hNinv : ∀ g, N g⁻¹ = N g := prodInf_inv hν hsymm
  have hNmul : ∀ g h, N (g * h) ≤ N g + N h := prodInf_mul_le hν
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds h1
  have hsmall : ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, {g | N g < r} ⊆ U := by
    intro U hU
    obtain ⟨m, hm⟩ := B.exists_pow_mem hU₀B hU
    refine ⟨(K₀ * (m + 1))⁻¹, by positivity, fun g hg => hm g fun i hi him => ?_⟩
    apply pow_mem_of_mul_escNorm_lt hi
    have hg' : N g < (K₀ * (m + 1))⁻¹ := hg
    have h3 : escNorm U₀ g < ((m : ℝ) + 1)⁻¹ := by
      calc escNorm U₀ g ≤ K₀ * N g := hleN g
        _ < K₀ * (K₀ * (m + 1))⁻¹ := by gcongr
        _ = ((m : ℝ) + 1)⁻¹ := by field_simp
    have h4 : (i : ℝ) ≤ m := by exact_mod_cast him
    have h5 := hν g
    calc (i : ℝ) * escNorm U₀ g ≤ m * escNorm U₀ g := by gcongr
      _ ≤ m * ((m : ℝ) + 1)⁻¹ := by gcongr
      _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        linarith
  have hnhds : ∀ r > 0, {g | N g < r} ∈ 𝓝 (1 : G) := by
    intro r hr
    filter_upwards [setOf_escNorm_le_mem_nhds hU₀n (half_pos hr)] with g hg
    exact (hNle g).trans_lt (lt_of_le_of_lt hg (half_lt_self hr))
  obtain ⟨V, hVo, hV1, hVV⟩ := exists_open_nhds_one_mul_subset hU₀n
  set U₁ : Set G := V ∩ V⁻¹ with hU₁
  have hU₁n : U₁ ∈ 𝓝 (1 : G) :=
    inter_mem (hVo.mem_nhds hV1) (inv_mem_nhds_one G (hVo.mem_nhds hV1))
  have hU₁inv : U₁⁻¹ = U₁ := by rw [hU₁, Set.inter_inv, inv_inv, Set.inter_comm]
  have hU₁U₀ : U₁ * U₁ ⊆ U₀ :=
    (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_left).trans hVV
  have h1U₁ : (1 : G) ∈ U₁ := mem_of_mem_nhds hU₁n
  have hU₁sub : U₁ ⊆ U₀ := fun x hx => hU₁U₀ ⟨x, hx, 1, h1U₁, mul_one x⟩
  obtain ⟨c₁, hc₁, hc₁le⟩ := B.escNorm_le hU₀B hU₁n
  obtain ⟨r₁, hr₁, hr₁sub⟩ := hsmall U₁ hU₁n
  set C : ℝ := max 2 (max (2 * K₀ * c₁) (2 / r₁)) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have hCK : 2 * K₀ * c₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCr : 2 / r₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCinv : C⁻¹ < r₁ := by
    rw [inv_lt_comm₀ hC0 hr₁]
    calc r₁⁻¹ < 2 / r₁ := by
          rw [div_eq_mul_inv]; linarith [inv_pos.2 hr₁]
      _ ≤ C := hCr
  have hescape : ∀ (g : G) (n : ℕ), (n : ℝ) * N g ≤ C⁻¹ → (n : ℝ) * N g ≤ C * N (g ^ n) := by
    intro g n hgn
    rcases eq_or_ne g 1 with rfl | hg
    · rw [hN1, mul_zero]; exact mul_nonneg hC0.le (hN0 _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_mul]; exact mul_nonneg hC0.le (hN0 _)
    have hpow : ∀ i : ℕ, 1 ≤ i → i ≤ n → g ^ i ∈ U₁ := by
      intro i _ hin
      refine hr₁sub ?_
      show N (g ^ i) < r₁
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hin
      calc N (g ^ i) ≤ i * N g := prodInf_pow_le hν g i
        _ ≤ n * N g := by gcongr; exact hN0 g
        _ ≤ C⁻¹ := hgn
        _ < r₁ := hCinv
    rcases escNorm_cases U₀ g with ⟨he, -⟩ | ⟨m, hm, hgm, -, he⟩
    · exact absurd (B.eq_one_of_escNorm_eq_zero hU₀B he) hg
    have hnm : n < m := by
      by_contra hmn
      push Not at hmn
      exact hgm (hU₁sub (hpow m hm hmn))
    set q := m / n + 1 with hq
    have hqn_gt : m < q * n := by rw [hq, add_mul, one_mul]; exact Nat.lt_div_mul_add hn
    have hqn_le : q * n ≤ m + n := by
      rw [hq, add_mul, one_mul]; have := Nat.div_mul_le_self m n; omega
    have hq1 : 1 ≤ q := Nat.le_add_left 1 _
    have hnot : (g ^ n) ^ q ∉ U₁ := by
      intro hmem
      have hi1 : 1 ≤ q * n - m := by omega
      have hin : q * n - m ≤ n := by omega
      have e : g ^ m = g ^ (n * q) * (g ^ (q * n - m))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← pow_add]
        congr 1
        rw [mul_comm n q]
        omega
      have hi : g ^ (q * n - m) ∈ U₁⁻¹ := by rw [hU₁inv]; exact hpow _ hi1 hin
      apply hgm
      rw [e]
      refine hU₁U₀ (Set.mul_mem_mul ?_ (Set.mem_inv.1 hi))
      rwa [pow_mul]
    have hesc : (q : ℝ)⁻¹ ≤ escNorm U₁ (g ^ n) := inv_le_escNorm_of_pow_notMem hq1 hnot
    have hqm : (q : ℝ) * n ≤ 2 * m := by exact_mod_cast (by omega : q * n ≤ 2 * m)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    calc (n : ℝ) * N g ≤ n * escNorm U₀ g := by gcongr; exact hNle g
      _ = n / m := by rw [he, div_eq_mul_inv]
      _ ≤ 2 / q := by rw [div_le_div_iff₀ hm0 hq0]; linarith
      _ ≤ 2 * escNorm U₁ (g ^ n) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ 2 * (c₁ * escNorm U₀ (g ^ n)) := by gcongr; exact hc₁le _
      _ ≤ 2 * (c₁ * (K₀ * N (g ^ n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hleN _) (by linarith))
            (by norm_num)
      _ = 2 * K₀ * c₁ * N (g ^ n) := by ring
      _ ≤ C * N (g ^ n) := by gcongr; exact hN0 _
  exact ⟨{
    N := N
    C := C
    two_le_C := hC2
    map_one := hN1
    map_inv := hNinv
    mul_le := hNmul
    eq_one := fun g hg => B.eq_one_of_escNorm_eq_zero hU₀B
      (le_antisymm (by simpa [hg] using hleN g) (hν g))
    continuous := WeakGleasonNorm.continuous_of_mul_le hNinv hNmul hnhds
    small_subset := hsmall
    escape := hescape }⟩
theorem nonempty_weakGleasonNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (h : NoSmallSubgroups G) :
    Nonempty (WeakGleasonNorm G) := by
  obtain ⟨B⟩ := exists_nssBase h
  obtain ⟨U₀, hU₀o, h1, hinv, hU₀4, K₀, hK₀, hK⟩ := B.exists_escNorm_prod_le
  have hU₀B : U₀ ⊆ B.Ub := by
    refine subset_trans ?_ hU₀4
    have h3 : (1 : G) ∈ U₀ ^ 3 := by simpa using Set.pow_mem_pow (n := 3) h1
    intro x hx
    rw [pow_succ]
    exact ⟨1, h3, x, hx, one_mul x⟩
  exact B.nonempty_weakGleasonNorm_of_prod_le hU₀o h1 hinv hU₀B hK₀ hK
end Main
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open MeasureTheory Filter Topology Set
open scoped Pointwise ENNReal
namespace WeakGleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G)
theorem N_le_of_pow_le_mul {x : G} {δ a : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hδ0 : 0 ≤ δ)
    (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * a ≤ 1 → 𝒩.N (x ^ m) ≤ δ) :
    𝒩.N x ≤ 2 * 𝒩.C * δ * a := by
  rcases ha.eq_or_lt with rfl | hapos
  · have : x = 1 := 𝒩.eq_one_of_forall_pow_le hδ fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hδ0
      · exact hx m hm (by simp)
    simp [this]
  · set n := ⌊a⁻¹⌋₊ with hn
    have hinv2 : 2 ≤ a⁻¹ := by
      rw [le_inv_comm₀ two_pos hapos]; linarith
    have hn1 : 1 ≤ n := by rw [hn, Nat.one_le_floor_iff]; linarith
    have hnle : (n : ℝ) ≤ a⁻¹ := Nat.floor_le (by positivity)
    have hnlt : a⁻¹ < n + 1 := Nat.lt_floor_add_one _
    have h := 𝒩.N_le_of_pow_le hδ hn1 fun m hm hmn => hx m hm (by
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      calc (m : ℝ) * a ≤ n * a := by gcongr
        _ ≤ a⁻¹ * a := by gcongr
        _ = 1 := inv_mul_cancel₀ hapos.ne')
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : 1 < a * (n + 1) := (inv_lt_iff_one_lt_mul₀' hapos).1 hnlt
    have h2 : 1 ≤ 2 * a * n := by nlinarith
    have hCδ : 0 ≤ 𝒩.C * δ := mul_nonneg 𝒩.C_pos.le hδ0
    calc 𝒩.N x ≤ 𝒩.C * δ / n := h
      _ ≤ 2 * 𝒩.C * δ * a := by
        rw [div_le_iff₀ hn0]
        nlinarith [mul_le_mul_of_nonneg_left h2 hCδ]
theorem N_conj_le_of_le {ε : ℝ} (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹) {y k : G}
    (hy : 𝒩.N y ≤ 2 * ε) (hk : 𝒩.N k ≤ ε / 2) : 𝒩.N (y⁻¹ * k * y) ≤ 10 * 𝒩.C * 𝒩.N k := by
  have h := 𝒩.N_le_of_pow_le_mul (x := y⁻¹ * k * y) (a := 𝒩.N k / ε) hε5 (by linarith)
    (div_nonneg (𝒩.nonneg k) hε.le) (by rw [div_le_iff₀ hε]; linarith) fun m _ hma => by
      have hmk : (m : ℝ) * 𝒩.N k ≤ ε := by
        rwa [mul_div_assoc', div_le_one hε] at hma
      have e : (y⁻¹ * k * y) ^ m = y⁻¹ * k ^ m * y := by
        simpa using conj_pow (i := m) (a := y⁻¹) (b := k)
      rw [e]
      have h1 := 𝒩.mul_le (y⁻¹ * k ^ m) y
      have h2 := 𝒩.mul_le y⁻¹ (k ^ m)
      have h3 := 𝒩.N_pow_le k m
      rw [𝒩.N_inv] at h2
      linarith
  calc 𝒩.N (y⁻¹ * k * y) ≤ 2 * 𝒩.C * (5 * ε) * (𝒩.N k / ε) := h
    _ = 10 * 𝒩.C * 𝒩.N k := by field_simp; ring
def bumpN (ε : ℝ) (x : G) : ℝ := max (1 - 𝒩.N x / ε) 0
variable {ε : ℝ}
theorem bumpN_nonneg (x : G) : 0 ≤ 𝒩.bumpN ε x := le_max_right _ _
theorem abs_bumpN_le (hε : 0 < ε) (x : G) : |𝒩.bumpN ε x| ≤ 1 := by
  rw [abs_of_nonneg (𝒩.bumpN_nonneg x)]
  refine max_le ?_ zero_le_one
  have := div_nonneg (𝒩.nonneg x) hε.le
  linarith
theorem bumpN_eq_zero (hε : 0 < ε) {x : G} (hx : ε ≤ 𝒩.N x) : 𝒩.bumpN ε x = 0 := by
  refine max_eq_right ?_
  have : 1 ≤ 𝒩.N x / ε := by rw [le_div_iff₀ hε]; linarith
  linarith
theorem N_lt_of_bumpN_ne_zero (hε : 0 < ε) {x : G} (hx : 𝒩.bumpN ε x ≠ 0) : 𝒩.N x < ε := by
  by_contra h
  exact hx (𝒩.bumpN_eq_zero hε (not_lt.1 h))
theorem half_le_bumpN (hε : 0 < ε) {x : G} (hx : 𝒩.N x ≤ ε / 2) : 1 / 2 ≤ 𝒩.bumpN ε x := by
  refine le_max_of_le_left ?_
  have : 𝒩.N x / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
  linarith
theorem abs_N_sub_N_inv_mul_le (g x : G) : |𝒩.N x - 𝒩.N (g⁻¹ * x)| ≤ 𝒩.N g := by
  have h1 := 𝒩.mul_le g (g⁻¹ * x)
  have h2 := 𝒩.mul_le g⁻¹ x
  rw [mul_inv_cancel_left] at h1
  rw [𝒩.N_inv] at h2
  rw [abs_le]; constructor <;> linarith
theorem abs_ldiff_bumpN_le (hε : 0 < ε) (g x : G) :
    |ldiff g (𝒩.bumpN ε) x| ≤ 𝒩.N g / ε := by
  rw [ldiff_apply, bumpN, bumpN]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - 𝒩.N x / ε - (1 - 𝒩.N (g⁻¹ * x) / ε) = -((𝒩.N x - 𝒩.N (g⁻¹ * x)) / ε) := by
    ring
  rw [e, abs_neg, abs_div, abs_of_pos hε]
  exact div_le_div_of_nonneg_right (𝒩.abs_N_sub_N_inv_mul_le g x) hε.le
theorem continuous_bumpN (ε : ℝ) : Continuous (𝒩.bumpN ε) :=
  ((continuous_const.sub (𝒩.continuous.div_const ε)).max continuous_const)
section Haar
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure]
omit [IsTopologicalGroup G] in
theorem measurable_bumpN (ε : ℝ) : Measurable (𝒩.bumpN ε) :=
  (𝒩.continuous_bumpN ε).measurable
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_lt_ne_top (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    μ {g | 𝒩.N g < ε} ≠ ∞ :=
  ((measure_mono fun g (hg : 𝒩.N g < ε) => (show 𝒩.N g ≤ 2 * ε by linarith)).trans_lt
    hK.measure_lt_top).ne
omit [IsTopologicalGroup G] in
theorem integrable_bumpN (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    Integrable (𝒩.bumpN ε) μ :=
  integrable_of_bdd_of_notMem_eq_zero (𝒩.measurable_bumpN ε) (𝒩.abs_bumpN_le hε)
    (𝒩.measure_lt_ne_top μ hε hK) fun _ hy => 𝒩.bumpN_eq_zero hε (not_lt.1 hy)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem abs_conv_bumpN_le (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) (x : G) :
    |conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) x| ≤ (μ {g | 𝒩.N g < ε}).toReal := by
  have := abs_conv_le (μ := μ) (S := {g | 𝒩.N g < ε}) (𝒩.measure_lt_ne_top μ hε hK)
    (fun y _ => 𝒩.abs_bumpN_le hε y) (fun _ hy => 𝒩.bumpN_eq_zero hε (not_lt.1 hy))
    (𝒩.abs_bumpN_le hε) x
  rwa [one_mul, one_mul] at this
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem N_lt_of_conv_bumpN_ne_zero (hε : 0 < ε) {x : G}
    (hx : conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) x ≠ 0) : 𝒩.N x < 2 * ε := by
  have hsupp : Function.support (𝒩.bumpN ε) ⊆ {g | 𝒩.N g < ε} :=
    fun y hy => 𝒩.N_lt_of_bumpN_ne_zero hε hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_of_conv_ne_zero hsupp hsupp hx
  have ha' : 𝒩.N a < ε := ha
  have hb' : 𝒩.N b < ε := hb
  linarith [𝒩.mul_le a b]
theorem conv_bumpN_one_pos (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    0 < conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1 := by
  set U : Set G := {g | 𝒩.N g < ε / 2}
  have hUo : IsOpen U := 𝒩.isOpen_setOf_lt _
  have hU1 : (1 : G) ∈ U := by
    show 𝒩.N 1 < ε / 2
    rw [𝒩.N_one]; linarith
  have hUfin : μ U ≠ ∞ :=
    ((measure_mono fun g (hg : 𝒩.N g < ε / 2) => (show 𝒩.N g ≤ 2 * ε by linarith)).trans_lt
      hK.measure_lt_top).ne
  have hUpos : 0 < (μ U).toReal := ENNReal.toReal_pos (hUo.measure_pos μ ⟨1, hU1⟩).ne' hUfin
  have h := le_conv (μ := μ) (U := U) (c := 1 / 4) hUo.measurableSet (𝒩.integrable_bumpN μ hε hK)
    (𝒩.measurable_bumpN ε) (𝒩.abs_bumpN_le hε) 𝒩.bumpN_nonneg 𝒩.bumpN_nonneg (x := 1)
    fun y hy => by
      have hy' : 𝒩.N y ≤ ε / 2 := (show 𝒩.N y < ε / 2 from hy).le
      have h1 := 𝒩.half_le_bumpN hε hy'
      have h2 := 𝒩.half_le_bumpN hε (x := y⁻¹ * 1) (by rw [mul_one, 𝒩.N_inv]; exact hy')
      nlinarith
  have : 0 < 1 / 4 * (μ U).toReal := by positivity
  linarith
theorem abs_ldiff_ldiff_conv_le (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {g k : G} (hg : 𝒩.N g ≤ ε) (hk : 𝒩.N k ≤ ε / 2)
    (x : G) :
    |ldiff k (ldiff g (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε))) x|
      ≤ 10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2 * 𝒩.N g * 𝒩.N k := by
  rw [ldiff_ldiff_conv (𝒩.integrable_bumpN μ hε hK) (𝒩.measurable_bumpN ε)
    (𝒩.abs_bumpN_le hε) g k x]
  have hC := 𝒩.C_pos
  have hNg := 𝒩.nonneg g
  have hNk := 𝒩.nonneg k
  refine (abs_integral_le_mul_measure (S := {y | 𝒩.N y ≤ 2 * ε}) hK.measure_lt_top.ne
    (c := 𝒩.N g / ε * (10 * 𝒩.C * 𝒩.N k / ε)) (fun y hy => ?_) (fun y hy => ?_)).trans
    (le_of_eq ?_)
  · rw [abs_mul]
    have hy' : 𝒩.N y ≤ 2 * ε := hy
    have h1 := 𝒩.abs_ldiff_bumpN_le hε g y
    have h2 := 𝒩.abs_ldiff_bumpN_le hε (y⁻¹ * k * y) (y⁻¹ * x)
    have h3 := 𝒩.N_conj_le_of_le hε hε5 hy' hk
    refine mul_le_mul h1 (h2.trans ?_) (abs_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right h3 hε.le
  · have hy' : 2 * ε < 𝒩.N y := lt_of_not_ge hy
    have h1 : 𝒩.bumpN ε y = 0 := 𝒩.bumpN_eq_zero hε (by linarith)
    have h2 : 𝒩.bumpN ε (g⁻¹ * y) = 0 := 𝒩.bumpN_eq_zero hε (by
      have := 𝒩.mul_le g (g⁻¹ * y)
      rw [mul_inv_cancel_left] at this
      linarith)
    rw [ldiff_apply, h1, h2, sub_zero, zero_mul]
  · field_simp
theorem tnorm_conv_commutator_le (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {g h : G} (hg : 𝒩.N g ≤ ε / 2) (hh : 𝒩.N h ≤ ε / 2) :
    tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) (g⁻¹ * h⁻¹ * g * h)
      ≤ 2 * (10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2) * 𝒩.N g * 𝒩.N h := by
  have hB := 𝒩.abs_conv_bumpN_le μ hε hK
  have hg' : 𝒩.N g ≤ ε := by linarith
  have hh' : 𝒩.N h ≤ ε := by linarith
  have a := tnorm_le fun x => 𝒩.abs_ldiff_ldiff_conv_le μ hε hε5 hK hg' hh x
  have b := tnorm_le fun x => 𝒩.abs_ldiff_ldiff_conv_le μ hε hε5 hK hh' hg x
  refine (tnorm_commutator_le hB g h).trans ?_
  linarith
theorem N_le_tnorm (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {x : G}
    (hx : tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) x
      ≤ conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1 / 4) :
    𝒩.N x ≤ 8 * 𝒩.C * ε / conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1
      * tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) x := by
  have hB := 𝒩.abs_conv_bumpN_le μ hε hK
  have hp0 := 𝒩.conv_bumpN_one_pos μ hε hK
  have hsupp := fun y => 𝒩.N_lt_of_conv_bumpN_ne_zero μ hε (x := y)
  generalize conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) = φ at hB hp0 hsupp hx ⊢
  have hs0 : 0 ≤ tnorm φ x := tnorm_nonneg φ x
  have h2ε : 2 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹ := by linarith
  have h := 𝒩.N_le_of_pow_le_mul (x := x) (a := 2 * tnorm φ x / φ 1) h2ε (by linarith)
    (by positivity) (by rw [div_le_iff₀ hp0]; linarith) fun m _ hma => by
      have hms : (m : ℝ) * tnorm φ x ≤ φ 1 / 2 := by
        rw [mul_div_assoc', div_le_one hp0] at hma; linarith
      have h1 : |ldiff (x⁻¹ ^ m) φ 1| ≤ tnorm φ (x⁻¹ ^ m) := abs_ldiff_le_tnorm hB _ 1
      have h2 : tnorm φ (x⁻¹ ^ m) ≤ m * tnorm φ x⁻¹ := tnorm_pow_le hB _ _
      rw [tnorm_inv hB] at h2
      have h3 : ldiff (x⁻¹ ^ m) φ 1 = φ 1 - φ (x ^ m) := by
        simp [ldiff_apply, inv_pow]
      refine (hsupp _ fun h0 => ?_).le
      rw [h3, h0, sub_zero, abs_of_pos hp0] at h1
      linarith
  calc 𝒩.N x ≤ 2 * 𝒩.C * (2 * ε) * (2 * tnorm φ x / φ 1) := h
    _ = 8 * 𝒩.C * ε / φ 1 * tnorm φ x := by ring
include μ in
theorem exists_commutator_le_of_haar (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    ∃ K c : ℝ, 0 < c ∧ ∀ g h : G, 𝒩.N g ≤ c → 𝒩.N h ≤ c →
      𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h := by
  set φ := conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) with hφ
  set p := φ 1 with hp
  set K₈ := 10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2 with hK₈
  have hp0 : 0 < p := 𝒩.conv_bumpN_one_pos μ hε hK
  have hK₈0 : 0 ≤ K₈ := by have := 𝒩.C_pos; positivity
  set c := min (ε / 2) (min 1 (p / (8 * K₈ + 1))) with hc
  have hc0 : 0 < c := by positivity
  have hcε : c ≤ ε / 2 := min_le_left _ _
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcp : c ≤ p / (8 * K₈ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨8 * 𝒩.C * ε / p * (2 * K₈), c, hc0, fun g h hg hh => ?_⟩
  have hNg := 𝒩.nonneg g
  have hNh := 𝒩.nonneg h
  have hcomm := 𝒩.tnorm_conv_commutator_le μ hε hε5 hK (hg.trans hcε) (hh.trans hcε)
  rw [← hφ, ← hK₈] at hcomm
  have hsmall : 2 * K₈ * 𝒩.N g * 𝒩.N h ≤ p / 4 := by
    have e1 : 2 * K₈ * 𝒩.N g * 𝒩.N h ≤ 2 * K₈ * c * c := by gcongr
    have e2 : 2 * K₈ * c * c ≤ 2 * K₈ * c := by
      have := mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ 2 * K₈ * c)
      linarith
    have e3 : 2 * K₈ * c ≤ 2 * K₈ * (p / (8 * K₈ + 1)) := by gcongr
    have e4 : 2 * K₈ * (p / (8 * K₈ + 1)) ≤ p / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h1 := 𝒩.N_le_tnorm μ hε hε5 hK (x := g⁻¹ * h⁻¹ * g * h) (by
    rw [← hφ, ← hp]; linarith)
  rw [← hφ, ← hp] at h1
  have hcoef : 0 ≤ 8 * 𝒩.C * ε / p := by have := 𝒩.C_pos; positivity
  calc 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ 8 * 𝒩.C * ε / p * tnorm φ (g⁻¹ * h⁻¹ * g * h) := h1
    _ ≤ 8 * 𝒩.C * ε / p * (2 * K₈ * 𝒩.N g * 𝒩.N h) := by gcongr
    _ = 8 * 𝒩.C * ε / p * (2 * K₈) * 𝒩.N g * 𝒩.N h := by ring
end Haar
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
theorem exists_commutator_le :
    ∃ K c : ℝ, 0 < c ∧ ∀ g h : G, 𝒩.N g ≤ c → 𝒩.N h ≤ c →
      𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h := by
  borelize G
  obtain ⟨r₀, hr₀, hK₀⟩ := 𝒩.exists_isCompact_le
  have hδ : 0 < (2 * 𝒩.C ^ 2)⁻¹ := by have := 𝒩.C_pos; positivity
  set ε := min (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5) with hε
  have hε0 : 0 < ε := by positivity
  have hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹ := by
    have := min_le_right (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5); linarith
  have hεr : 2 * ε ≤ r₀ := by
    have := min_le_left (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5); linarith
  exact 𝒩.exists_commutator_le_of_haar (Measure.haar : Measure G) hε0 hε5
    (𝒩.isCompact_setOf_le_of_le hK₀ hεr)
include 𝒩 in
theorem exists_gleasonNorm_N_eq : ∃ 𝒢 : GleasonNorm G, 𝒢.N = 𝒩.N := by
  obtain ⟨K, c, hc, h⟩ := 𝒩.exists_commutator_le
  exact ⟨𝒩.toGleasonNorm hc h, rfl⟩
include 𝒩 in
theorem nonempty_gleasonNorm : Nonempty (GleasonNorm G) :=
  let ⟨𝒢, _⟩ := 𝒩.exists_gleasonNorm_N_eq
  ⟨𝒢⟩
end WeakGleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
namespace GleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒢 : GleasonNorm G)
theorem N_conj_le {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.N (h * g * h⁻¹) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N g := by
  have h1 := 𝒢.commutator g h⁻¹ hg (by rwa [𝒢.N_inv])
  have h2 := 𝒢.mul_le g (g⁻¹ * h⁻¹⁻¹ * g * h⁻¹)
  rw [show g * (g⁻¹ * h⁻¹⁻¹ * g * h⁻¹) = h * g * h⁻¹ by group] at h2
  rw [𝒢.N_inv] at h1
  nlinarith
theorem N_conj_le' {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.N (h⁻¹ * g * h) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N g := by
  have := 𝒢.N_conj_le hg (h := h⁻¹) (by rwa [𝒢.N_inv])
  rwa [inv_inv, 𝒢.N_inv] at this
theorem d_mul_right_le {a b k : G} (hab : 𝒢.d a b ≤ 𝒢.C⁻¹) (hk : 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (a * k) (b * k) ≤ (1 + 𝒢.C * 𝒢.N k) * 𝒢.d a b := by
  have := 𝒢.N_conj_le' hab hk
  simp only [WeakGleasonNorm.d_def] at this ⊢
  rwa [show (a * k)⁻¹ * (b * k) = k⁻¹ * (a⁻¹ * b) * k by group]
theorem d_conj_le {a b k : G} (hab : 𝒢.d a b ≤ 𝒢.C⁻¹) (hk : 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (k * a * k⁻¹) (k * b * k⁻¹) ≤ (1 + 𝒢.C * 𝒢.N k) * 𝒢.d a b := by
  have := 𝒢.N_conj_le hab hk
  simp only [WeakGleasonNorm.d_def] at this ⊢
  rwa [show (k * a * k⁻¹)⁻¹ * (k * b * k⁻¹) = k * (a⁻¹ * b) * k⁻¹ by group]
theorem d_mul_comm_le {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g * h) (h * g) ≤ 𝒢.C * 𝒢.N g * 𝒢.N h := by
  have := 𝒢.commutator h g hh hg
  rw [WeakGleasonNorm.d_def, show (g * h)⁻¹ * (h * g) = h⁻¹ * g⁻¹ * h * g by group]
  linarith
theorem d_step_le {g h : G} {n : ℕ} (hg : ((n : ℝ) + 1) * 𝒢.N g ≤ 𝒢.C⁻¹)
    (hh : ((n : ℝ) + 1) * 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n) ≤ 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h := by
  have hC := 𝒢.C_pos
  have hx := 𝒢.nonneg g
  have hy := 𝒢.nonneg h
  have hgn := 𝒢.N_pow_le g n
  have hhn := 𝒢.N_pow_le h n
  have hgn0 := 𝒢.nonneg (g ^ n)
  have hhn0 := 𝒢.nonneg (h ^ n)
  have hgnC : 𝒢.N (g ^ n) ≤ 𝒢.C⁻¹ := hgn.trans (by nlinarith)
  have hhnC : 𝒢.N (h ^ n) ≤ 𝒢.C⁻¹ := hhn.trans (by nlinarith)
  have hhC : 𝒢.N h ≤ 𝒢.C⁻¹ := le_trans (by nlinarith) hh
  have hcomm := 𝒢.d_mul_comm_le hgnC hhC
  have hCinv : 𝒢.C * 𝒢.C⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
  have hd : 𝒢.d (g ^ n * h) (h * g ^ n) ≤ 𝒢.C⁻¹ := by
    refine hcomm.trans ?_
    calc 𝒢.C * 𝒢.N (g ^ n) * 𝒢.N h ≤ 𝒢.C * 𝒢.C⁻¹ * 𝒢.C⁻¹ := by gcongr
      _ = 𝒢.C⁻¹ := by rw [hCinv, one_mul]
  have hstep := 𝒢.d_mul_right_le hd hhnC
  have h1 : 1 + 𝒢.C * 𝒢.N (h ^ n) ≤ 2 := by
    have : 𝒢.C * 𝒢.N (h ^ n) ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
    linarith
  have h2 : 𝒢.C * 𝒢.N (g ^ n) * 𝒢.N h ≤ 𝒢.C * (n * 𝒢.N g) * 𝒢.N h := by gcongr
  calc 𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n)
      ≤ (1 + 𝒢.C * 𝒢.N (h ^ n)) * 𝒢.d (g ^ n * h) (h * g ^ n) := hstep
    _ ≤ 2 * (𝒢.C * (n * 𝒢.N g) * 𝒢.N h) := by
        gcongr
        · exact 𝒢.d_nonneg _ _
        · exact hcomm.trans h2
    _ = 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h := by ring
theorem d_pow_mul_pow_le {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ 𝒢.C⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g ^ n * h ^ n) ((g * h) ^ n) ≤ 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := 𝒢.nonneg g
    have hy := 𝒢.nonneg h
    have hC := 𝒢.C_pos
    push_cast at hg hh ⊢
    have ih' := ih (by nlinarith) (by nlinarith)
    have hstep := 𝒢.d_step_le hg hh
    have e1 : g ^ (n + 1) * h ^ (n + 1) = g * (g ^ n * h * h ^ n) := by
      rw [pow_succ', pow_succ']; group
    have e2 : g * h * (g ^ n * h ^ n) = g * (h * g ^ n * h ^ n) := by group
    have e3 : (g * h) ^ (n + 1) = g * h * (g * h) ^ n := pow_succ' _ _
    have hmid1 : 𝒢.d (g * (g ^ n * h * h ^ n)) (g * (h * g ^ n * h ^ n)) =
        𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n) := 𝒢.d_mul_left _ _ _
    have hmid2 : 𝒢.d (g * (h * g ^ n * h ^ n)) (g * h * (g * h) ^ n) =
        𝒢.d (g ^ n * h ^ n) ((g * h) ^ n) := by
      rw [← e2]; exact 𝒢.d_mul_left _ _ _
    have t1 := 𝒢.d_triangle (g * (g ^ n * h * h ^ n)) (g * (h * g ^ n * h ^ n))
      (g * h * (g * h) ^ n)
    rw [e1, e3]
    have hsq : 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h + 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h ≤
        2 * 𝒢.C * ((n : ℝ) + 1) ^ 2 * 𝒢.N g * 𝒢.N h := by
      have : 0 ≤ 2 * 𝒢.C * 𝒢.N g * 𝒢.N h := by positivity
      nlinarith
    linarith
theorem d_pow_mul_pow_le_pow {a b : G} {n : ℕ} (ha : (n : ℝ) * 𝒢.N a ≤ 𝒢.C⁻¹)
    (hb : (n : ℝ) * 𝒢.N b ≤ 𝒢.C⁻¹) :
    𝒢.d (a ^ n * b ^ n) ((a * b) ^ n) ≤ 2 * 𝒢.C ^ 3 * 𝒢.N (a ^ n) * 𝒢.N (b ^ n) := by
  have hC := 𝒢.C_pos
  have h1 := 𝒢.escape a n ha
  have h2 := 𝒢.escape b n hb
  have hna : 0 ≤ (n : ℝ) * 𝒢.N a := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg a)
  have hnb : 0 ≤ (n : ℝ) * 𝒢.N b := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg b)
  refine (𝒢.d_pow_mul_pow_le ha hb).trans ?_
  calc 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N a * 𝒢.N b = 2 * 𝒢.C * ((n : ℝ) * 𝒢.N a) * ((n : ℝ) * 𝒢.N b) := by
        ring
    _ ≤ 2 * 𝒢.C * (𝒢.C * 𝒢.N (a ^ n)) * (𝒢.C * 𝒢.N (b ^ n)) := by
        have := 𝒢.nonneg (a ^ n)
        gcongr
    _ = 2 * 𝒢.C ^ 3 * 𝒢.N (a ^ n) * 𝒢.N (b ^ n) := by ring
private theorem d_pow_aux {h k : G} {n : ℕ} (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hk : (n : ℝ) * 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (h ^ n * k ^ n) ((h * k) ^ n) ≤ (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hx := 𝒢.nonneg h
  have hy := 𝒢.nonneg k
  have h4 : (4 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have ha := 𝒢.d_pow_mul_pow_le (hh.trans h4) hk
  refine ha.trans ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N h * 𝒢.N k = 2 * 𝒢.C * (n * 𝒢.N h) * (n * 𝒢.N k) := by
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hnk : 0 ≤ (n : ℝ) * 𝒢.N k := by positivity
  calc 2 * 𝒢.C * (n * 𝒢.N h) * (n * 𝒢.N k) * (2 * 𝒢.C)
      ≤ 2 * 𝒢.C * (4 * 𝒢.C ^ 2)⁻¹ * (n * 𝒢.N k) * (2 * 𝒢.C) := by gcongr
    _ = n * 𝒢.N k := by field_simp; ring
private theorem small_aux {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) : (n : ℝ) * 𝒢.N (h⁻¹ * g) ≤ 𝒢.C⁻¹ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk := 𝒢.mul_le h⁻¹ g
  rw [𝒢.N_inv] at hk
  have h2 : 2 * (4 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hC]
    nlinarith
  calc (n : ℝ) * 𝒢.N (h⁻¹ * g) ≤ n * (𝒢.N h + 𝒢.N g) := by gcongr
    _ ≤ 2 * (4 * 𝒢.C ^ 2)⁻¹ := by linarith
    _ ≤ 𝒢.C⁻¹ := h2
theorem mul_d_le_d_pow {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) :
    (n : ℝ) * 𝒢.d g h ≤ 2 * 𝒢.C * 𝒢.d (g ^ n) (h ^ n) := by
  have hC := 𝒢.C_pos
  have hsmall := 𝒢.small_aux hg hh
  obtain ⟨k, rfl⟩ : ∃ k, g = h * k := ⟨h⁻¹ * g, by group⟩
  rw [inv_mul_cancel_left] at hsmall
  have haux := 𝒢.d_pow_aux hh hsmall
  have hesc := 𝒢.escape' hsmall
  have t := 𝒢.d_triangle (h ^ n) ((h * k) ^ n) (h ^ n * k ^ n)
  rw [𝒢.d_self_mul, 𝒢.d_comm ((h * k) ^ n)] at t
  rw [𝒢.d_mul_self, 𝒢.d_comm ((h * k) ^ n)]
  have h1 : (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) ≤ 𝒢.d (h ^ n) ((h * k) ^ n) := by
    have : (n : ℝ) * 𝒢.N k / 𝒢.C = 2 * ((n : ℝ) * 𝒢.N k / (2 * 𝒢.C)) := by
      field_simp
    linarith
  rwa [div_le_iff₀ (by positivity), mul_comm (𝒢.d _ _)] at h1
theorem d_pow_le_mul_d {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) :
    𝒢.d (g ^ n) (h ^ n) ≤ 2 * n * 𝒢.d g h := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hsmall := 𝒢.small_aux hg hh
  obtain ⟨k, rfl⟩ : ∃ k, g = h * k := ⟨h⁻¹ * g, by group⟩
  rw [inv_mul_cancel_left] at hsmall
  have haux := 𝒢.d_pow_aux hh hsmall
  have hkn := 𝒢.N_pow_le k n
  have t := 𝒢.d_triangle (h ^ n) (h ^ n * k ^ n) ((h * k) ^ n)
  rw [𝒢.d_self_mul] at t
  rw [𝒢.d_mul_self, 𝒢.d_comm]
  have hnk : 0 ≤ (n : ℝ) * 𝒢.N k := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg k)
  have h3 : (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) ≤ (n : ℝ) * 𝒢.N k := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith
theorem d_pow_pow_mul_pow_le {g h : G} {m n : ℕ}
    (hg : ((m : ℝ) * n) * 𝒢.N g ≤ (8 * 𝒢.C ^ 2)⁻¹) (hh : ((m : ℝ) * n) * 𝒢.N h ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    𝒢.d ((g ^ m * h ^ m) ^ n) ((g * h) ^ (m * n)) ≤
      4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hx := 𝒢.nonneg g
  have hy := 𝒢.nonneg h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8 : (8 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have h84 : 2 * (8 * 𝒢.C ^ 2)⁻¹ = (4 * 𝒢.C ^ 2)⁻¹ := by field_simp; norm_num
  have hgm : (m : ℝ) * 𝒢.N g ≤ 𝒢.C⁻¹ :=
    le_trans (by nlinarith [mul_nonneg hm0 hx]) (hg.trans h8)
  have hhm : (m : ℝ) * 𝒢.N h ≤ 𝒢.C⁻¹ :=
    le_trans (by nlinarith [mul_nonneg hm0 hy]) (hh.trans h8)
  have hin := 𝒢.d_pow_mul_pow_le hgm hhm
  have ha : (n : ℝ) * 𝒢.N (g ^ m * h ^ m) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have := 𝒢.mul_le (g ^ m) (h ^ m)
    have := 𝒢.N_pow_le g m
    have := 𝒢.N_pow_le h m
    calc (n : ℝ) * 𝒢.N (g ^ m * h ^ m) ≤ n * (m * 𝒢.N g + m * 𝒢.N h) := by
          gcongr; linarith
      _ = (m * n) * 𝒢.N g + (m * n) * 𝒢.N h := by ring
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by linarith
  have hb : (n : ℝ) * 𝒢.N ((g * h) ^ m) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have := 𝒢.mul_le g h
    have := 𝒢.N_pow_le (g * h) m
    calc (n : ℝ) * 𝒢.N ((g * h) ^ m) ≤ n * (m * (𝒢.N g + 𝒢.N h)) := by
          gcongr; nlinarith
      _ = (m * n) * 𝒢.N g + (m * n) * 𝒢.N h := by ring
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by linarith
  have hout := 𝒢.d_pow_le_mul_d ha hb
  rw [pow_mul]
  calc 𝒢.d ((g ^ m * h ^ m) ^ n) (((g * h) ^ m) ^ n)
      ≤ 2 * n * 𝒢.d (g ^ m * h ^ m) ((g * h) ^ m) := hout
    _ ≤ 2 * n * (2 * 𝒢.C * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h) := by gcongr
    _ = 4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by ring
end GleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
section Extend
variable {Φ : ℝ → G} {T : ℝ}
omit [TopologicalSpace G] in
private theorem lh_zero (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t) : Φ 0 = 1 := by
  have h := hadd 0 0 (by simp [hT.le]) (by simp [hT.le]) (by simp [hT.le])
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm
omit [TopologicalSpace G] in
private theorem lh_pow (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {a : ℝ} (ha : |a| ≤ T) (k : ℕ) (hk : |(k : ℝ) * a| ≤ T) : Φ (k * a) = Φ a ^ k := by
  induction k with
  | zero => simpa using lh_zero hT hadd
  | succ k ih =>
    have hk' : |(k : ℝ) * a| ≤ T := by
      refine le_trans ?_ hk
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      gcongr; linarith
    rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ hk' ha (by simpa [add_mul] using hk), ih hk',
      pow_succ]
omit [TopologicalSpace G] in
private theorem lh_root (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {t : ℝ} {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') (ht : |t| ≤ m * T) (ht' : |t| ≤ m' * T) :
    Φ (t / m) ^ m = Φ (t / m') ^ m' := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0' : (0 : ℝ) < m' := by exact_mod_cast hm'
  have key : ∀ {p q : ℕ} (hp : (0 : ℝ) < p) (hq : (0 : ℝ) < q), |t| ≤ p * T →
      Φ (t / p) = Φ (t / (p * q)) ^ q := by
    intro p q hp hq htp
    have h1 : |t / p| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hp]; linarith
    have h2 : |t / (p * q)| ≤ T := by
      refine le_trans ?_ h1
      rw [abs_div, abs_div, Nat.abs_cast, abs_mul, Nat.abs_cast, Nat.abs_cast]
      apply div_le_div_of_nonneg_left (abs_nonneg t) hp
      have : (1 : ℝ) ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; simp at hq
        · exact_mod_cast h
      nlinarith
    have h3 : (q : ℝ) * (t / (p * q)) = t / p := by field_simp
    rw [← lh_pow hT hadd h2 q (by rwa [h3]), h3]
  rw [key hm0 hm0' ht, key hm0' hm0 ht', ← pow_mul, ← pow_mul, mul_comm (m : ℝ), mul_comm m']
omit [TopologicalSpace G] in
def extendFun (Φ : ℝ → G) (T : ℝ) (t : ℝ) : G :=
  Φ (t / (⌈|t| / T⌉₊ + 1 : ℕ)) ^ (⌈|t| / T⌉₊ + 1)
private theorem le_extend_index (hT : 0 < T) (t : ℝ) : |t| ≤ ((⌈|t| / T⌉₊ + 1 : ℕ) : ℝ) * T := by
  have := Nat.le_ceil (|t| / T)
  rw [div_le_iff₀ hT] at this
  push_cast
  nlinarith
omit [TopologicalSpace G] in
private theorem extendFun_eq (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {t : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : |t| ≤ m * T) : extendFun Φ T t = Φ (t / m) ^ m :=
  lh_root hT hadd (Nat.le_add_left 1 _) hm (le_extend_index hT t) ht
theorem exists_extend [ContinuousMul G] (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    (hc : ContinuousOn Φ (Set.Icc (-T) T)) : ∃ X : OneParam G, Set.EqOn X Φ (Set.Icc (-T) T) := by
  have hmap : ∀ s t, extendFun Φ T (s + t) = extendFun Φ T s * extendFun Φ T t := by
    intro s t
    set m : ℕ := ⌈(|s| + |t|) / T⌉₊ + 1 with hm_def
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hst : |s| + |t| ≤ m * T := by
      have := Nat.le_ceil ((|s| + |t|) / T)
      rw [div_le_iff₀ hT] at this
      rw [hm_def]; push_cast; nlinarith
    have hs : |s| ≤ m * T := by linarith [abs_nonneg t]
    have ht : |t| ≤ m * T := by linarith [abs_nonneg s]
    have hst' : |s + t| ≤ m * T := (abs_add_le s t).trans hst
    have hsm : |s / m| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have htm : |t / m| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have hstm : |s / m + t / m| ≤ T := by
      rw [← add_div, abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have hcomm : Commute (Φ (s / m)) (Φ (t / m)) := by
      rw [Commute, SemiconjBy, ← hadd _ _ hsm htm hstm, ← hadd _ _ htm hsm (by rwa [add_comm]),
        add_comm]
    rw [extendFun_eq hT hadd hm1 hst', extendFun_eq hT hadd hm1 hs, extendFun_eq hT hadd hm1 ht,
      add_div, hadd _ _ hsm htm hstm, hcomm.mul_pow]
  have hcont : Continuous (extendFun Φ T) := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    set k : ℕ := ⌈|t₀| / T⌉₊ + 1 with hk_def
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have ht₀ : |t₀| < k * T := by
      have := Nat.le_ceil (|t₀| / T)
      rw [div_le_iff₀ hT] at this
      rw [hk_def]; push_cast; nlinarith
    have hev : ∀ᶠ t in 𝓝 t₀, extendFun Φ T t = Φ (t / k) ^ k := by
      have hopen : IsOpen {t : ℝ | |t| < k * T} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds ht₀] with t ht
      exact extendFun_eq hT hadd hk1 ht.le
    have hin : t₀ / k ∈ Set.Ioo (-T) T := by
      rw [Set.mem_Ioo, ← abs_lt, abs_div, Nat.abs_cast, div_lt_iff₀ hk0]; linarith
    have hΦ : ContinuousAt Φ (t₀ / k) :=
      hc.continuousAt (Icc_mem_nhds hin.1 hin.2)
    have hdiv : ContinuousAt (fun t : ℝ => t / k) t₀ := (continuous_id.div_const _).continuousAt
    exact ((ContinuousAt.comp (g := Φ) (f := fun t : ℝ => t / (k : ℝ)) (x := t₀) hΦ hdiv).pow
      k).congr (hev.mono fun _ h => h.symm)
  refine ⟨⟨extendFun Φ T, hmap, hcont⟩, fun t ht => ?_⟩
  have ht' : |t| ≤ ((1 : ℕ) : ℝ) * T := by rw [Nat.cast_one, one_mul, abs_le]; exact ht
  simp only [coe_mk]
  rw [extendFun_eq hT hadd le_rfl ht']
  simp
end Extend
end OneParam
namespace WeakGleasonNorm
variable (𝒩 : WeakGleasonNorm G)
theorem oneParam_lipschitz (X : OneParam G) :
    ∃ T > 0, ∃ L ≥ 0, ∀ t, |t| ≤ T → 𝒩.N (X t) ≤ L * |t| := by
  set δ : ℝ := (2 * 𝒩.C ^ 2)⁻¹ with hδ_def
  have hC := 𝒩.C_pos
  have hδ : 0 < δ := by positivity
  have hcont : Continuous fun t => 𝒩.N (X t) := 𝒩.continuous.comp X.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt δ hδ
  refine ⟨ρ / 2, half_pos hρ, 2 * 𝒩.C * δ / (ρ / 2), by positivity, fun t ht => ?_⟩
  have hsmall : ∀ s : ℝ, |s| ≤ ρ / 2 → 𝒩.N (X s) ≤ δ := fun s hs => by
    have := hball (x := s) (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq, OneParam.map_zero, 𝒩.N_one, sub_zero, abs_of_nonneg (𝒩.nonneg _)] at this
    exact this.le
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hta : 0 < |t| := abs_pos.2 ht0
  set n : ℕ := ⌊(ρ / 2) / |t|⌋₊ with hn_def
  have hn1 : 1 ≤ n := by
    rw [hn_def, Nat.one_le_floor_iff, le_div_iff₀ hta]; linarith
  have hnt : (n : ℝ) * |t| ≤ ρ / 2 := by
    have := Nat.floor_le (div_nonneg (half_pos hρ).le hta.le : 0 ≤ (ρ / 2) / |t|)
    rw [← hn_def, le_div_iff₀ hta] at this; exact this
  have hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (X t ^ k) ≤ δ := fun k _ hk => by
    rw [← OneParam.map_natCast_mul]
    refine hsmall _ ?_
    rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hnt
  have hesc := 𝒩.N_le_of_pow_le le_rfl hn1 hx
  have hlt : (ρ / 2) / |t| < n + 1 := Nat.lt_floor_add_one _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hta] at hlt
  refine hesc.trans ?_
  rw [div_le_iff₀ hn0]
  have hCδ : 0 ≤ 𝒩.C * δ := by positivity
  have key : ρ / 2 ≤ 2 * |t| * n := by nlinarith
  calc 𝒩.C * δ = 𝒩.C * δ / (ρ / 2) * (ρ / 2) := by field_simp
    _ ≤ 𝒩.C * δ / (ρ / 2) * (2 * |t| * n) := by gcongr
    _ = 2 * 𝒩.C * δ / (ρ / 2) * |t| * n := by ring
theorem _root_.HSFormal.GY.exists_tendsto_ultrafilter_of_isCompact {X : Type*}
    [TopologicalSpace X] {ι : Type*} (𝒰 : Ultrafilter ι) {K : Set X} (hK : IsCompact K)
    {f : ι → X} (hf : ∀ᶠ i in (𝒰 : Filter ι), f i ∈ K) :
    ∃ y ∈ K, Tendsto f 𝒰 (𝓝 y) := by
  obtain ⟨y, hyK, hy⟩ := hK.ultrafilter_le_nhds (𝒰.map f)
    (by rw [Ultrafilter.coe_map, Filter.le_principal_iff]; exact hf)
  exact ⟨y, hyK, by rwa [Ultrafilter.coe_map] at hy⟩
private theorem N_zpow_le_of_natAbs_le {x : G} {M : ℕ} {δ : ℝ}
    (hx : ∀ j ≤ M, 𝒩.N (x ^ j) ≤ δ) {j : ℤ} (hj : j.natAbs ≤ M) : 𝒩.N (x ^ j) ≤ δ := by
  rcases Int.natAbs_eq j with h | h
  · rw [h, zpow_natCast]; exact hx _ hj
  · rw [h, zpow_neg, zpow_natCast, 𝒩.N_inv]; exact hx _ hj
private theorem natAbs_floor_mul_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (M : ℕ) :
    (⌊t * M⌋).natAbs ≤ M := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : -(M : ℝ) ≤ t * M := by nlinarith [ht.1]
  have h2 : t * M ≤ (M : ℝ) := by nlinarith [ht.2]
  have h3 : -(M : ℤ) ≤ ⌊t * M⌋ := Int.le_floor.2 (by push_cast; exact h1)
  have h4 : ⌊t * M⌋ ≤ (M : ℤ) := by
    have := Int.floor_le (t * M)
    exact_mod_cast this.trans h2
  omega
private theorem abs_floor_sub_floor_le (a b : ℝ) : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ |a - b| + 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  push_cast
  rw [abs_le]
  constructor
  · have : -(|a - b|) ≤ a - b := neg_abs_le _
    linarith
  · have : a - b ≤ |a - b| := le_abs_self _
    linarith
private theorem floor_add_sub_mem (a b : ℝ) :
    ⌊a + b⌋ - ⌊a⌋ - ⌊b⌋ = 0 ∨ ⌊a + b⌋ - ⌊a⌋ - ⌊b⌋ = 1 := by
  have h1 : ⌊a⌋ + ⌊b⌋ ≤ ⌊a + b⌋ := Int.le_floor_add a b
  have h2 : ⌊a + b⌋ ≤ ⌊a⌋ + ⌊b⌋ + 1 := by
    have ha' := Int.lt_floor_add_one a
    have hb' := Int.lt_floor_add_one b
    have hab := Int.floor_le (a + b)
    have : (⌊a + b⌋ : ℝ) < ⌊a⌋ + ⌊b⌋ + 2 := by linarith
    have : ⌊a + b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := by exact_mod_cast this
    omega
  omega
theorem exists_ultralimit [IsTopologicalGroup G] [T2Space G] {ι : Type*} (𝒰 : Ultrafilter ι)
    (x : ι → G) (M : ι → ℕ) {δ : ℝ} (hM : Tendsto M 𝒰 atTop) (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ δ}) (hx : ∀ i, ∀ j ≤ M i, 𝒩.N (x i ^ j) ≤ δ) :
    ∃ X : OneParam G,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, Tendsto (fun i => x i ^ ⌊t * M i⌋) 𝒰 (𝓝 (X t))) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, 𝒩.N (X t) ≤ 𝒩.C * δ * |t| := by
  have hC := 𝒩.C_pos
  obtain ⟨i₀⟩ : Nonempty ι := (𝒰 : Filter ι).nonempty_of_neBot
  have hδ0 : 0 ≤ δ := by simpa using hx i₀ 0 (Nat.zero_le _)
  set f : ℝ → ι → G := fun t i => x i ^ ⌊t * M i⌋ with hf_def
  have hM1 : ∀ᶠ i in (𝒰 : Filter ι), 1 ≤ M i := hM.eventually (eventually_ge_atTop 1)
  have hxi : ∀ᶠ i in (𝒰 : Filter ι), 𝒩.N (x i) ≤ 𝒩.C * δ / M i := by
    filter_upwards [hM1] with i hi
    exact 𝒩.N_le_of_pow_le hδ hi fun k _ hk => hx i k hk
  have hMr : Tendsto (fun i => (M i : ℝ)) 𝒰 atTop := tendsto_natCast_atTop_atTop.comp hM
  have hε : Tendsto (fun i => 𝒩.C * δ / M i) 𝒰 (𝓝 0) := hMr.const_div_atTop _
  have hx1 : Tendsto x 𝒰 (𝓝 1) := by
    rw [𝒩.tendsto_nhds_one_iff]
    refine squeeze_zero' (Eventually.of_forall fun i => 𝒩.nonneg _) hxi hε
  have hmemK : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, f t i ∈ {g | 𝒩.N g ≤ δ} := fun t ht i =>
    𝒩.N_zpow_le_of_natAbs_le (hx i) (natAbs_floor_mul_le ht (M i))
  have hex : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ y, Tendsto (f t) 𝒰 (𝓝 y) := fun t ht => by
    obtain ⟨y, -, hy⟩ := exists_tendsto_ultrafilter_of_isCompact 𝒰 hK
      (Eventually.of_forall (hmemK t ht))
    exact ⟨y, hy⟩
  set Φ : ℝ → G := fun t => @limUnder _ _ _ ⟨1⟩ (𝒰 : Filter ι) (f t) with hΦ_def
  have hlim : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Tendsto (f t) 𝒰 (𝓝 (Φ t)) := fun t ht => by
    obtain ⟨y, hy⟩ := hex t ht
    rw [hΦ_def]; simp only; rw [hy.limUnder_eq]; exact hy
  have hΦ0 : Φ 0 = 1 := by
    have : Tendsto (f 0) 𝒰 (𝓝 1) := by simp [hf_def]
    exact tendsto_nhds_unique (hlim 0 ⟨by norm_num, by norm_num⟩) this
  have hlip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      𝒩.N ((Φ s)⁻¹ * Φ t) ≤ 𝒩.C * δ * |t - s| := by
    intro s hs t ht
    have hT : Tendsto (fun i => 𝒩.N ((f s i)⁻¹ * f t i)) 𝒰 (𝓝 (𝒩.N ((Φ s)⁻¹ * Φ t))) :=
      (𝒩.continuous.tendsto _).comp ((hlim s hs).inv.mul (hlim t ht))
    have hB : Tendsto (fun i => 𝒩.C * δ * |t - s| + 𝒩.C * δ / M i) 𝒰
        (𝓝 (𝒩.C * δ * |t - s| + 0)) := tendsto_const_nhds.add hε
    rw [add_zero] at hB
    refine le_of_tendsto_of_tendsto hT hB ?_
    filter_upwards [hxi, hM1] with i hi hi1
    have hMi : (0 : ℝ) < M i := by exact_mod_cast hi1
    have e : (f s i)⁻¹ * f t i = x i ^ (⌊t * M i⌋ - ⌊s * M i⌋) := by
      simp only [hf_def]; rw [← zpow_neg, ← zpow_add, neg_add_eq_sub]
    rw [e]
    refine (𝒩.N_zpow_le _ _).trans ?_
    have h1 := abs_floor_sub_floor_le (t * M i) (s * M i)
    rw [← sub_mul, abs_mul, Nat.abs_cast] at h1
    calc |((⌊t * M i⌋ - ⌊s * M i⌋ : ℤ) : ℝ)| * 𝒩.N (x i)
        ≤ (|t - s| * M i + 1) * (𝒩.C * δ / M i) := by
          gcongr
          exact 𝒩.nonneg _
      _ = 𝒩.C * δ * |t - s| + 𝒩.C * δ / M i := by field_simp
  have hadd : ∀ s t, |s| ≤ 1 → |t| ≤ 1 → |s + t| ≤ 1 → Φ (s + t) = Φ s * Φ t := by
    intro s t hs ht hst
    replace hs : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hs
    replace ht : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 ht
    replace hst : s + t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hst
    have he : ∀ i, f (s + t) i = f s i * f t i * x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ -
        ⌊t * M i⌋) := fun i => by
      simp only [hf_def, add_mul]
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    have hsmall : Tendsto (fun i => x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ - ⌊t * M i⌋)) 𝒰
        (𝓝 1) := by
      have hNx : Tendsto (fun i => 𝒩.N (x i)) 𝒰 (𝓝 0) := 𝒩.tendsto_nhds_one_iff.1 hx1
      rw [𝒩.tendsto_nhds_one_iff]
      refine squeeze_zero (fun i => 𝒩.nonneg _) (fun i => ?_) hNx
      rcases floor_add_sub_mem (s * M i) (t * M i) with h | h
      · rw [h, zpow_zero, 𝒩.N_one]; exact 𝒩.nonneg _
      · rw [h, zpow_one]
    have h1 : Tendsto (f (s + t)) 𝒰 (𝓝 (Φ s * Φ t * 1)) := by
      have hfun : f (s + t) = fun i => f s i * f t i * x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ -
          ⌊t * M i⌋) := funext he
      rw [hfun]
      exact ((hlim s hs).mul (hlim t ht)).mul hsmall
    rw [mul_one] at h1
    exact tendsto_nhds_unique (hlim (s + t) hst) h1
  have hcont : ContinuousOn Φ (Set.Icc (-1) 1) := by
    intro s hs
    have h1 : Tendsto (fun t => (Φ s)⁻¹ * Φ t) (𝓝[Set.Icc (-1) 1] s) (𝓝 1) := by
      rw [𝒩.tendsto_nhds_one_iff]
      have hz : Tendsto (fun t => 𝒩.C * δ * |t - s|) (𝓝[Set.Icc (-1) 1] s) (𝓝 0) := by
        have : Tendsto (fun t => 𝒩.C * δ * |t - s|) (𝓝 s) (𝓝 (𝒩.C * δ * |s - s|)) :=
          ((continuous_id.sub continuous_const).abs.const_mul _).tendsto s
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun t => 𝒩.nonneg _) ?_ hz
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hlip s hs t ht
    have h2 := (tendsto_const_nhds (x := Φ s)).mul h1
    simp only [mul_inv_cancel_left, mul_one] at h2
    exact h2
  obtain ⟨X, hX⟩ := OneParam.exists_extend one_pos hadd hcont
  refine ⟨X, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hX ht]; exact hlim t ht
  · rw [hX ht]
    simpa [hΦ0] using hlip 0 ⟨by norm_num, by norm_num⟩ t ht
theorem exists_ultralimit_oneParam [IsTopologicalGroup G] [T2Space G] {ι : Type*}
    (𝒰 : Ultrafilter ι) (X : ι → OneParam G) {T L : ℝ} (hT : 0 < T)
    (hK : IsCompact {g | 𝒩.N g ≤ L * T}) (hX : ∀ i t, |t| ≤ T → 𝒩.N (X i t) ≤ L * |t|) :
    ∃ Y : OneParam G, (∀ t ∈ Set.Icc (-T) T, Tendsto (fun i => X i t) 𝒰 (𝓝 (Y t))) ∧
      ∀ t ∈ Set.Icc (-T) T, 𝒩.N (Y t) ≤ L * |t| := by
  obtain ⟨i₀⟩ : Nonempty ι := (𝒰 : Filter ι).nonempty_of_neBot
  have hL : 0 ≤ L := by
    have h := hX i₀ T (by rw [abs_of_pos hT])
    rw [abs_of_pos hT] at h
    exact nonneg_of_mul_nonneg_left ((𝒩.nonneg _).trans h) hT
  have hex : ∀ t ∈ Set.Icc (-T) T, ∃ y, Tendsto (fun i => X i t) 𝒰 (𝓝 y) := fun t ht => by
    have ht' : |t| ≤ T := abs_le.2 ht
    obtain ⟨y, -, hy⟩ := exists_tendsto_ultrafilter_of_isCompact 𝒰 hK
      (Eventually.of_forall fun i => show 𝒩.N (X i t) ≤ L * T from
        (hX i t ht').trans (by gcongr))
    exact ⟨y, hy⟩
  set Φ : ℝ → G := fun t => @limUnder _ _ _ ⟨1⟩ (𝒰 : Filter ι) (fun i => X i t) with hΦ_def
  have hlim : ∀ t ∈ Set.Icc (-T) T, Tendsto (fun i => X i t) 𝒰 (𝓝 (Φ t)) := fun t ht => by
    obtain ⟨y, hy⟩ := hex t ht
    rw [hΦ_def]; simp only; rw [hy.limUnder_eq]; exact hy
  have hbound : ∀ t ∈ Set.Icc (-T) T, 𝒩.N (Φ t) ≤ L * |t| := fun t ht =>
    le_of_tendsto ((𝒩.continuous.tendsto _).comp (hlim t ht))
      (Eventually.of_forall fun i => hX i t (abs_le.2 ht))
  have hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t := by
    intro s t hs ht hst
    rw [abs_le] at hs ht hst
    have h1 : Tendsto (fun i => X i (s + t)) 𝒰 (𝓝 (Φ s * Φ t)) := by
      simp only [OneParam.map_add]; exact (hlim s hs).mul (hlim t ht)
    exact tendsto_nhds_unique (hlim (s + t) hst) h1
  have hcont : ContinuousOn Φ (Set.Icc (-T) T) := by
    intro s hs
    have hdiff : ∀ t ∈ Set.Icc (-T) T, |t - s| ≤ T → 𝒩.N ((Φ s)⁻¹ * Φ t) ≤ L * |t - s| := by
      intro t ht hts
      have hT' : Tendsto (fun i => 𝒩.N ((X i s)⁻¹ * X i t)) 𝒰 (𝓝 (𝒩.N ((Φ s)⁻¹ * Φ t))) :=
        (𝒩.continuous.tendsto _).comp ((hlim s hs).inv.mul (hlim t ht))
      refine le_of_tendsto hT' (Eventually.of_forall fun i => ?_)
      rw [← OneParam.map_neg, ← OneParam.map_add, neg_add_eq_sub]
      exact hX i _ hts
    have h1 : Tendsto (fun t => (Φ s)⁻¹ * Φ t) (𝓝[Set.Icc (-T) T] s) (𝓝 1) := by
      rw [𝒩.tendsto_nhds_one_iff]
      have hz : Tendsto (fun t => L * |t - s|) (𝓝[Set.Icc (-T) T] s) (𝓝 0) := by
        have : Tendsto (fun t => L * |t - s|) (𝓝 s) (𝓝 (L * |s - s|)) :=
          ((continuous_id.sub continuous_const).abs.const_mul _).tendsto s
        simpa using this.mono_left nhdsWithin_le_nhds
      have hnear : ∀ᶠ t in 𝓝[Set.Icc (-T) T] s, |t - s| ≤ T := by
        have : ∀ᶠ t in 𝓝 s, |t - s| < T := by
          have hc : Continuous fun t : ℝ => |t - s| := (continuous_id.sub continuous_const).abs
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hT))
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
      refine squeeze_zero' (Eventually.of_forall fun t => 𝒩.nonneg _) ?_ hz
      filter_upwards [self_mem_nhdsWithin, hnear] with t ht hts
      exact hdiff t ht hts
    have h2 := (tendsto_const_nhds (x := Φ s)).mul h1
    simp only [mul_inv_cancel_left, mul_one] at h2
    exact h2
  obtain ⟨Y, hY⟩ := OneParam.exists_extend hT hadd hcont
  exact ⟨Y, fun t ht => by rw [hY ht]; exact hlim t ht,
    fun t ht => by rw [hY ht]; exact hbound t ht⟩
end WeakGleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
def one : OneParam G where
  toFun _ := 1
  map_add' _ _ := (mul_one 1).symm
  continuous' := continuous_const
@[simp] theorem one_apply (t : ℝ) : (one : OneParam G) t = 1 := rfl
def rescale (c : ℝ) (X : OneParam G) : OneParam G where
  toFun t := X (c * t)
  map_add' s t := by rw [mul_add, map_add]
  continuous' := X.continuous.comp (continuous_const.mul continuous_id)
@[simp] theorem rescale_apply (c : ℝ) (X : OneParam G) (t : ℝ) : rescale c X t = X (c * t) := rfl
def conj [ContinuousMul G] (g : G) (X : OneParam G) : OneParam G where
  toFun t := g * X t * g⁻¹
  map_add' s t := by rw [map_add]; group
  continuous' := (continuous_const.mul X.continuous).mul continuous_const
@[simp] theorem conj_apply [ContinuousMul G] (g : G) (X : OneParam G) (t : ℝ) :
    conj g X t = g * X t * g⁻¹ := rfl
def trotterSeq (X Y : OneParam G) (n : ℕ) (t : ℝ) : G := (X (t / n) * Y (t / n)) ^ n
theorem trotterSeq_def (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq X Y n t = (X (t / n) * Y (t / n)) ^ n := rfl
@[simp] theorem trotterSeq_one (X Y : OneParam G) (t : ℝ) : trotterSeq X Y 1 t = X t * Y t := by
  simp [trotterSeq]
@[simp] theorem trotterSeq_zero_time (X Y : OneParam G) (n : ℕ) : trotterSeq X Y n 0 = 1 := by
  simp [trotterSeq]
theorem trotterSeq_mul (X Y : OneParam G) (k n : ℕ) (t : ℝ) :
    trotterSeq X Y (k * n) t = trotterSeq X Y n (t / k) ^ k := by
  simp only [trotterSeq, ← pow_mul, Nat.cast_mul, div_div]
  rw [mul_comm n k]
theorem trotterSeq_rescale (c : ℝ) (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq (rescale c X) (rescale c Y) n t = trotterSeq X Y n (c * t) := by
  simp only [trotterSeq, rescale_apply, mul_div_assoc]
theorem trotterSeq_neg (X Y : OneParam G) (n : ℕ) (u : ℝ) :
    trotterSeq X Y n (-u) = ((X (u / n))⁻¹ * trotterSeq X Y n u * X (u / n))⁻¹ := by
  rw [trotterSeq_def, trotterSeq_def, neg_div, OneParam.map_neg, OneParam.map_neg]
  have h := conj_pow (a := (X (u / n))⁻¹) (b := X (u / n) * Y (u / n)) (i := n)
  rw [inv_inv] at h
  rw [← h, show (X (u / n))⁻¹ * (X (u / n) * Y (u / n)) * X (u / n) = Y (u / n) * X (u / n) by
    group, ← inv_pow, mul_inv_rev]
theorem continuous_trotterSeq [ContinuousMul G] (X Y : OneParam G) (n : ℕ) :
    Continuous (trotterSeq X Y n) :=
  ((X.continuous.comp (continuous_id.div_const _)).mul
    (Y.continuous.comp (continuous_id.div_const _))).pow n
def IsTrotterSum (X Y Z : OneParam G) : Prop :=
  ∃ T > 0, ∀ t ∈ Set.Icc (-T) T, Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t))
theorem IsTrotterSum.unique [T2Space G] {X Y Z Z' : OneParam G} (h : IsTrotterSum X Y Z)
    (h' : IsTrotterSum X Y Z') : Z = Z' := by
  obtain ⟨T, hT, hZ⟩ := h
  obtain ⟨T', hT', hZ'⟩ := h'
  refine ext_of_eqOn (lt_min hT hT') fun t ht => ?_
  have h1 : t ∈ Set.Icc (-T) T :=
    ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1, ht.2.trans (min_le_left _ _)⟩
  have h2 : t ∈ Set.Icc (-T') T' :=
    ⟨le_trans (neg_le_neg (min_le_right _ _)) ht.1, ht.2.trans (min_le_right _ _)⟩
  exact tendsto_nhds_unique (hZ t h1) (hZ' t h2)
def add (X Y : OneParam G) : OneParam G := by
  classical
  exact if h : ∃ Z, IsTrotterSum X Y Z then h.choose else X
theorem isTrotterSum_add {X Y : OneParam G} (h : ∃ Z, IsTrotterSum X Y Z) :
    IsTrotterSum X Y (add X Y) := by
  classical
  simp only [add, h, ↓reduceDIte]
  exact h.choose_spec
theorem add_eq_of_isTrotterSum [T2Space G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) :
    add X Y = Z :=
  (isTrotterSum_add ⟨Z, h⟩).unique h
theorem IsTrotterSum.rescale {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) {c : ℝ} (hc : c ≠ 0) :
    IsTrotterSum (rescale c X) (rescale c Y) (rescale c Z) := by
  obtain ⟨T, hT, hZ⟩ := h
  have hc' : 0 < |c| := abs_pos.2 hc
  refine ⟨T / |c|, div_pos hT hc', fun t ht => ?_⟩
  have hct : c * t ∈ Set.Icc (-T) T := by
    rw [Set.mem_Icc, ← abs_le] at ht ⊢
    rw [abs_mul]
    rwa [le_div_iff₀ hc', mul_comm] at ht
  simpa only [trotterSeq_rescale, rescale_apply] using hZ _ hct
end OneParam
namespace GleasonNorm
open OneParam
variable (𝒢 : GleasonNorm G)
private theorem inv8_le_inv : (8 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := by
  have := 𝒢.one_le_C
  exact inv_anti₀ 𝒢.C_pos (by nlinarith)
private theorem two_mul_inv8 : 2 * (8 * 𝒢.C ^ 2)⁻¹ = (4 * 𝒢.C ^ 2)⁻¹ := by
  have := 𝒢.C_pos
  field_simp
  norm_num
variable {X Y : OneParam G} {T L : ℝ}
theorem d_trotterSeq_mul_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    𝒢.d (trotterSeq X Y n t) (trotterSeq X Y (n * m) t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC := 𝒢.C_pos
  set s : ℝ := t / ((n * m : ℕ) : ℝ) with hs_def
  have hs_eq : s = t / (n * m) := by rw [hs_def]; push_cast; ring
  have habs : |s| = |t| / (n * m) := by rw [hs_eq, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
  have hsT : |s| ≤ T := by
    rw [habs]; exact (div_le_self (abs_nonneg t) (by nlinarith)).trans ht
  have hg := hX s hsT
  have hh := hY s hsT
  rw [habs] at hg hh
  have hLt : L * |t| ≤ (8 * 𝒢.C ^ 2)⁻¹ := le_trans (by gcongr) hLT
  have hmn : (m : ℝ) * n * (L * (|t| / (n * m))) = L * |t| := by field_simp
  have hg' : ((m : ℝ) * n) * 𝒢.N (X s) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    calc ((m : ℝ) * n) * 𝒢.N (X s) ≤ (m * n) * (L * (|t| / (n * m))) := by gcongr
      _ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [hmn]; exact hLt
  have hh' : ((m : ℝ) * n) * 𝒢.N (Y s) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    calc ((m : ℝ) * n) * 𝒢.N (Y s) ≤ (m * n) * (L * (|t| / (n * m))) := by gcongr
      _ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [hmn]; exact hLt
  have key := 𝒢.d_pow_pow_mul_pow_le hg' hh'
  have e1 : X s ^ m = X (t / n) := by
    rw [← map_natCast_mul, hs_eq]; congr 1; field_simp
  have e2 : Y s ^ m = Y (t / n) := by
    rw [← map_natCast_mul, hs_eq]; congr 1; field_simp
  have e3 : (X s * Y s) ^ (m * n) = trotterSeq X Y (n * m) t := by
    rw [trotterSeq, mul_comm m n]
  rw [e1, e2, e3] at key
  refine key.trans ?_
  have hX0 := 𝒢.nonneg (X s)
  have hY0 := 𝒢.nonneg (Y s)
  calc 4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N (X s) * 𝒢.N (Y s)
      ≤ 4 * 𝒢.C * n * (m : ℝ) ^ 2 * (L * (|t| / (n * m))) * (L * (|t| / (n * m))) := by
        gcongr
    _ = 4 * 𝒢.C * L ^ 2 * |t| ^ 2 / n := by field_simp
    _ = 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [sq_abs]
theorem d_trotterSeq_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    𝒢.d (trotterSeq X Y n t) (trotterSeq X Y m t) ≤
      4 * 𝒢.C * L ^ 2 * t ^ 2 / n + 4 * 𝒢.C * L ^ 2 * t ^ 2 / m := by
  have h1 := 𝒢.d_trotterSeq_mul_le hL hX hY hLT ht hn hm
  have h2 := 𝒢.d_trotterSeq_mul_le hL hX hY hLT ht hm hn
  rw [mul_comm m n, 𝒢.d_comm] at h2
  linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (n * m) t) (trotterSeq X Y m t)]
theorem d_trotterSeq_time_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {p : ℕ}
    (hp : 1 ≤ p) {u u' : ℝ} (hu : |u| ≤ T) (hu' : |u'| ≤ T) (huu : |u - u'| ≤ T) :
    𝒢.d (trotterSeq X Y p u) (trotterSeq X Y p u') ≤ 6 * L * |u - u'| := by
  have hC := 𝒢.C_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h8 := 𝒢.inv8_le_inv
  set a := X (u / p)
  set b := Y (u / p)
  set a' := X (u' / p)
  set b' := Y (u' / p)
  have hsmall : ∀ w : ℝ, |w| ≤ T → |w / p| ≤ T ∧ |w / p| = |w| / p := fun w hw => by
    rw [abs_div, Nat.abs_cast]; exact ⟨(div_le_self (abs_nonneg w) hp1).trans hw, rfl⟩
  have hdiff : ∀ Z : OneParam G, (∀ s, |s| ≤ T → 𝒢.N (Z s) ≤ L * |s|) →
      𝒢.d (Z (u / p)) (Z (u' / p)) ≤ L * |u - u'| / p := fun Z hZ => by
    have e : (Z (u / p))⁻¹ * Z (u' / p) = Z ((u' - u) / p) := by
      rw [← OneParam.map_neg, ← OneParam.map_add]; congr 1; ring
    rw [WeakGleasonNorm.d_def, e]
    have hw : |u' - u| ≤ T := by rwa [abs_sub_comm]
    obtain ⟨h1, h2⟩ := hsmall _ hw
    refine (hZ _ h1).trans (le_of_eq ?_)
    rw [h2, abs_sub_comm]; ring
  have hda := hdiff X hX
  have hdb := hdiff Y hY
  have hLuu : L * |u - u'| / p ≤ L * T := by
    rw [div_le_iff₀ hp0]
    calc L * |u - u'| ≤ L * T := by gcongr
      _ ≤ L * T * p := le_mul_of_one_le_right (mul_nonneg hL ((abs_nonneg u).trans hu)) hp1
  have hb : 𝒢.N b ≤ L * (|u| / p) := by
    have := hY _ (hsmall u hu).1; rwa [(hsmall u hu).2] at this
  have hbC : 𝒢.N b ≤ 𝒢.C⁻¹ := by
    refine hb.trans (le_trans ?_ (hLT.trans h8))
    gcongr
    exact (div_le_self (abs_nonneg u) hp1).trans hu
  have hdaC : 𝒢.d a a' ≤ 𝒢.C⁻¹ := hda.trans (hLuu.trans (hLT.trans h8))
  have hstep1 := 𝒢.d_mul_right_le hdaC hbC
  have hCb : 1 + 𝒢.C * 𝒢.N b ≤ 2 := by
    have : 𝒢.C * 𝒢.N b ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
    rw [mul_inv_cancel₀ hC.ne'] at this; linarith
  have hstep2 : 𝒢.d (a' * b) (a' * b') = 𝒢.d b b' := 𝒢.d_mul_left _ _ _
  have hprod : 𝒢.d (a * b) (a' * b') ≤ 3 * (L * |u - u'| / p) := by
    have t1 := 𝒢.d_triangle (a * b) (a' * b) (a' * b')
    have : (1 + 𝒢.C * 𝒢.N b) * 𝒢.d a a' ≤ 2 * (L * |u - u'| / p) := by
      have := 𝒢.d_nonneg a a'
      calc (1 + 𝒢.C * 𝒢.N b) * 𝒢.d a a' ≤ 2 * 𝒢.d a a' := by gcongr
        _ ≤ 2 * (L * |u - u'| / p) := by gcongr
    linarith
  have hNab : ∀ w : ℝ, |w| ≤ T → (p : ℝ) * 𝒢.N (X (w / p) * Y (w / p)) ≤ (4 * 𝒢.C ^ 2)⁻¹ :=
    fun w hw => by
      obtain ⟨h1, h2⟩ := hsmall w hw
      have hx := hX _ h1
      have hy := hY _ h1
      rw [h2] at hx hy
      have hm := 𝒢.mul_le (X (w / p)) (Y (w / p))
      calc (p : ℝ) * 𝒢.N (X (w / p) * Y (w / p)) ≤ p * (L * (|w| / p) + L * (|w| / p)) := by
            gcongr; linarith
        _ = 2 * (L * |w|) := by field_simp; ring
        _ ≤ 2 * (L * T) := by gcongr
        _ ≤ 2 * (8 * 𝒢.C ^ 2)⁻¹ := by gcongr
        _ = (4 * 𝒢.C ^ 2)⁻¹ := 𝒢.two_mul_inv8
  have hout := 𝒢.d_pow_le_mul_d (hNab u hu) (hNab u' hu')
  rw [trotterSeq_def, trotterSeq_def]
  calc 𝒢.d ((a * b) ^ p) ((a' * b') ^ p) ≤ 2 * p * 𝒢.d (a * b) (a' * b') := hout
    _ ≤ 2 * p * (3 * (L * |u - u'| / p)) := by gcongr
    _ = 6 * L * |u - u'| := by field_simp; ring
theorem tendsto_of_tendsto_d [IsTopologicalGroup G] {ι : Type*} {l : Filter ι} {a b : ι → G}
    {z : G} (ha : Tendsto a l (𝓝 z)) (hd : Tendsto (fun i => 𝒢.d (a i) (b i)) l (𝓝 0)) :
    Tendsto b l (𝓝 z) := by
  have h1 : Tendsto (fun i => (a i)⁻¹ * b i) l (𝓝 1) := 𝒢.tendsto_nhds_one_iff.2 hd
  simpa using ha.mul h1
theorem continuous_d_left [IsTopologicalGroup G] (y : G) : Continuous fun x => 𝒢.d x y :=
  𝒢.continuous.comp (continuous_inv.mul continuous_const)
theorem continuous_d_right [IsTopologicalGroup G] (x : G) : Continuous fun y => 𝒢.d x y :=
  𝒢.continuous.comp (continuous_const.mul continuous_id)
theorem N_oneParam_le_of_le {X : OneParam G} {T δ : ℝ} (hT : 0 < T)
    (hδ : δ ≤ (2 * 𝒢.C ^ 2)⁻¹) (hX : ∀ t, |t| ≤ T → 𝒢.N (X t) ≤ δ) :
    ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ 2 * 𝒢.C * δ / T * |s| := by
  have hC := 𝒢.C_pos
  have hδ0 : 0 ≤ δ := by simpa using hX 0 (by simp [hT.le])
  intro s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hsa : 0 < |s| := abs_pos.2 hs0
  set n : ℕ := ⌊T / |s|⌋₊ with hn_def
  have hn1 : 1 ≤ n := by rw [hn_def, Nat.one_le_floor_iff, le_div_iff₀ hsa]; linarith
  have hns : (n : ℝ) * |s| ≤ T := by
    have := Nat.floor_le (div_nonneg hT.le hsa.le : 0 ≤ T / |s|)
    rw [← hn_def, le_div_iff₀ hsa] at this; exact this
  have hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒢.N (X s ^ k) ≤ δ := fun k _ hk => by
    rw [← OneParam.map_natCast_mul]
    refine hX _ ?_
    rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hns
  have hesc := 𝒢.N_le_of_pow_le hδ hn1 hx
  have hlt : T / |s| < n + 1 := Nat.lt_floor_add_one _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hsa] at hlt
  refine hesc.trans ?_
  rw [div_le_iff₀ hn0]
  have key : T ≤ 2 * |s| * n := by nlinarith
  have hCδ : 0 ≤ 𝒢.C * δ := by positivity
  calc 𝒢.C * δ = 𝒢.C * δ / T * T := by field_simp
    _ ≤ 𝒢.C * δ / T * (2 * |s| * n) := by gcongr
    _ = 2 * 𝒢.C * δ / T * |s| * n := by ring
theorem exists_trotter_of_small [IsTopologicalGroup G] [T2Space G] {X Y : OneParam G} {L : ℝ}
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ 1 → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ 1 → 𝒢.N (Y s) ≤ L * |s|) (hL8 : 2 * L ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒢.N g ≤ 2 * L}) :
    ∃ Z : OneParam G, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t)) := by
  have hC := 𝒢.C_pos
  have hLT : L * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by linarith
  set v : ℕ → G := fun N => X (1 / N) * Y (1 / N) with hv
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hM : Tendsto (fun N : ℕ => N) (𝒰 : Filter ℕ) atTop :=
    (hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le
  have hδ : 2 * L ≤ (2 * 𝒢.C ^ 2)⁻¹ :=
    hL8.trans (inv_anti₀ (by positivity) (by nlinarith))
  have hx : ∀ N : ℕ, ∀ j ≤ N, 𝒢.N (v N ^ j) ≤ 2 * L := by
    intro N j hj
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Nat.le_zero.1 hj, pow_zero, 𝒢.N_one]; linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : |(1 : ℝ) / N| ≤ 1 := by
      rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hN1 hN0.le
    have h2 : |(1 : ℝ) / N| = 1 / N := by rw [abs_div, abs_one, Nat.abs_cast]
    have hxN := hX _ h1
    have hyN := hY _ h1
    rw [h2] at hxN hyN
    have hm := 𝒢.mul_le (X (1 / N)) (Y (1 / N))
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    calc 𝒢.N (v N ^ j) ≤ j * 𝒢.N (v N) := 𝒢.N_pow_le _ _
      _ ≤ N * (L * (1 / N) + L * (1 / N)) := by
          have := 𝒢.nonneg (v N)
          gcongr
          simp only [hv]; linarith
      _ = 2 * L := by field_simp; ring
  obtain ⟨Z, hZlim, -⟩ := 𝒢.exists_ultralimit 𝒰 v (fun N => N) hM hδ hK hx
  have hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t)) := by
    rintro t ⟨ht0, ht1⟩
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
    have htT : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    set K : ℝ := 4 * 𝒢.C * L ^ 2 * t ^ 2 with hK_def
    set p : ℕ → ℕ := fun N => ⌊t * N⌋₊ with hp_def
    have hpTop : Tendsto p (𝒰 : Filter ℕ) atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop ht0)
    have hp1 : ∀ᶠ N in (𝒰 : Filter ℕ), 1 ≤ p N := hpTop.eventually (eventually_ge_atTop 1)
    have hN1 : ∀ᶠ N in (𝒰 : Filter ℕ), 1 ≤ N := hM.eventually (eventually_ge_atTop 1)
    have hident : ∀ᶠ N in (𝒰 : Filter ℕ),
        v N ^ ⌊t * (N : ℝ)⌋ = trotterSeq X Y (p N) ((p N : ℝ) / N) := by
      filter_upwards [hp1] with N hN
      have hpN0 : ((p N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p N ≠ 0 by omega)
      rw [← Int.natCast_floor_eq_floor (by positivity), zpow_natCast, trotterSeq_def]
      simp only [hv]
      congr 3 <;> field_simp
    have h1 : Tendsto (fun N => trotterSeq X Y (p N) ((p N : ℝ) / N)) (𝒰 : Filter ℕ)
        (𝓝 (Z t)) := (hZlim t htI).congr' hident
    have h2 : Tendsto (fun N => 𝒢.d (trotterSeq X Y (p N) ((p N : ℝ) / N))
        (trotterSeq X Y (p N) t)) (𝒰 : Filter ℕ) (𝓝 0) := by
      have hlim : Tendsto (fun N : ℕ => 6 * L / (N : ℝ)) (𝒰 : Filter ℕ) (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp hM).const_div_atTop _
      refine squeeze_zero' (Eventually.of_forall fun N => 𝒢.d_nonneg _ _) ?_ hlim
      filter_upwards [hp1, hN1] with N hpN hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hfl := Nat.floor_le (by positivity : 0 ≤ t * N)
      have hfl' := Nat.lt_floor_add_one (t * N)
      have hpN' : ((p N : ℕ) : ℝ) ≤ t * N := hfl
      have hpN'' : t * N < (p N : ℝ) + 1 := hfl'
      have hp0 : (0 : ℝ) ≤ p N := Nat.cast_nonneg _
      have hu : |(p N : ℝ) / N| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one hN0]; nlinarith
      have hdiff : |(p N : ℝ) / N - t| ≤ 1 / N := by
        rw [abs_le]; constructor
        · rw [← sub_nonneg]
          have : (p N : ℝ) / N - t + 1 / N = ((p N : ℝ) + 1 - t * N) / N := by field_simp; ring
          rw [show (p N : ℝ) / N - t - -(1 / N) = (p N : ℝ) / N - t + 1 / N by ring, this]
          exact div_nonneg (by linarith) hN0.le
        · rw [← sub_nonneg]
          have : 1 / N - ((p N : ℝ) / N - t) = (1 + (t * N - p N)) / N := by field_simp; ring
          rw [this]; exact div_nonneg (by linarith) hN0.le
      have hdiff1 : |(p N : ℝ) / N - t| ≤ 1 :=
        hdiff.trans (div_le_one_of_le₀ (by exact_mod_cast hN) hN0.le)
      calc 𝒢.d (trotterSeq X Y (p N) ((p N : ℝ) / N)) (trotterSeq X Y (p N) t)
          ≤ 6 * L * |(p N : ℝ) / N - t| :=
            𝒢.d_trotterSeq_time_le hL hX hY hLT hpN hu htT hdiff1
        _ ≤ 6 * L * (1 / N) := by gcongr
        _ = 6 * L / N := by ring
    have h3 : Tendsto (fun N => trotterSeq X Y (p N) t) (𝒰 : Filter ℕ) (𝓝 (Z t)) :=
      𝒢.tendsto_of_tendsto_d h1 h2
    have hbound : ∀ n : ℕ, 1 ≤ n → 𝒢.d (trotterSeq X Y n t) (Z t) ≤ K / n := by
      intro n hn
      have hR : Tendsto (fun N => K / n + K / (p N : ℝ) + 𝒢.d (trotterSeq X Y (p N) t) (Z t))
          (𝒰 : Filter ℕ) (𝓝 (K / n + 0 + 𝒢.d (Z t) (Z t))) :=
        (tendsto_const_nhds.add ((tendsto_natCast_atTop_atTop.comp hpTop).const_div_atTop K)).add
          ((𝒢.continuous_d_left (Z t)).continuousAt.tendsto.comp h3)
      rw [𝒢.d_self, add_zero, add_zero] at hR
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hR ?_
      filter_upwards [hp1] with N hpN
      have hc := 𝒢.d_trotterSeq_le hL hX hY hLT htT hn hpN
      linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (p N) t) (Z t)]
    rw [𝒢.tendsto_nhds_iff]
    refine squeeze_zero' (Eventually.of_forall fun n => 𝒢.d_nonneg _ _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [𝒢.d_comm]; exact hbound n hn
  refine ⟨Z, fun t ht => ?_⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos'
  ·
    obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, (neg_neg t).symm⟩
    have hu0 : 0 < u := by linarith
    have hlim := hpos u ⟨hu0, by linarith [ht.1]⟩
    have hXn : Tendsto (fun n : ℕ => X (u / n)) atTop (𝓝 1) := by
      have h0 := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat u)
      rw [OneParam.map_zero] at h0
      exact h0
    have hconj : Tendsto (fun n : ℕ => ((X (u / n))⁻¹ * trotterSeq X Y n u * X (u / n))⁻¹)
        atTop (𝓝 ((1⁻¹ * Z u * 1)⁻¹)) := ((hXn.inv.mul hlim).mul hXn).inv
    rw [inv_one, one_mul, mul_one, ← OneParam.map_neg] at hconj
    exact hconj.congr fun n => (trotterSeq_neg X Y n u).symm
  · simp
  · exact hpos t ⟨hpos', ht.2⟩
include 𝒢 in
theorem exists_isTrotterSum [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (X Y : OneParam G) : ∃ Z, IsTrotterSum X Y Z := by
  have hC := 𝒢.C_pos
  obtain ⟨T₁, hT₁, L₁, hL₁, h₁⟩ := 𝒢.oneParam_lipschitz X
  obtain ⟨T₂, hT₂, L₂, hL₂, h₂⟩ := 𝒢.oneParam_lipschitz Y
  obtain ⟨r₀, hr₀, hK⟩ := 𝒢.exists_isCompact_le
  set L := max L₁ L₂ with hL_def
  have hL0 : 0 ≤ L := le_max_of_le_left hL₁
  set ε : ℝ := min (16 * 𝒢.C ^ 2)⁻¹ (r₀ / 2) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (half_pos hr₀)
  set c : ℝ := min (min T₁ T₂) (ε / (L + 1)) with hc_def
  have hc : 0 < c := lt_min (lt_min hT₁ hT₂) (by positivity)
  have hLc : L * c ≤ ε := by
    calc L * c ≤ L * (ε / (L + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hlip : ∀ Z : OneParam G, ∀ T' L', 0 < T' → c ≤ T' → L' ≤ L →
      (∀ s, |s| ≤ T' → 𝒢.N (Z s) ≤ L' * |s|) →
      ∀ s, |s| ≤ 1 → 𝒢.N (OneParam.rescale c Z s) ≤ (L * c) * |s| := by
    intro Z T' L' _ hcT hL' hZ s hs
    have hcs : |c * s| ≤ T' := by
      rw [abs_mul, abs_of_pos hc]
      calc c * |s| ≤ c * 1 := by gcongr
        _ ≤ T' := by linarith
    rw [OneParam.rescale_apply]
    refine (hZ _ hcs).trans ?_
    rw [abs_mul, abs_of_pos hc]
    have := abs_nonneg s
    calc L' * (c * |s|) ≤ L * (c * |s|) := by gcongr
      _ = L * c * |s| := by ring
  have hX' := hlip X T₁ L₁ hT₁ ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) h₁
  have hY' := hlip Y T₂ L₂ hT₂ ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _) h₂
  have h8 : 2 * (L * c) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    have : ε ≤ (16 * 𝒢.C ^ 2)⁻¹ := min_le_left _ _
    have e : 2 * (16 * 𝒢.C ^ 2)⁻¹ = (8 * 𝒢.C ^ 2)⁻¹ := by field_simp; norm_num
    linarith
  have hr : 2 * (L * c) ≤ r₀ := by
    have : ε ≤ r₀ / 2 := min_le_right _ _
    linarith
  obtain ⟨Z', hZ'⟩ := 𝒢.exists_trotter_of_small (mul_nonneg hL0 hc.le) hX' hY' h8
    (𝒢.isCompact_setOf_le_of_le hK hr)
  refine ⟨OneParam.rescale c⁻¹ Z', c, hc, fun t ht => ?_⟩
  have htI : c⁻¹ * t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le] at ht ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]; exact ht
  have := hZ' _ htI
  simp only [trotterSeq_rescale, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  simpa using this
theorem d_trotterSeq_add_le [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    𝒢.d (trotterSeq X Y n t) (OneParam.add X Y t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
  obtain ⟨T₀, hT₀, hW⟩ := isTrotterSum_add (𝒢.exists_isTrotterSum X Y)
  set W := OneParam.add X Y
  set K : ℝ := 4 * 𝒢.C * L ^ 2 * t ^ 2
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T₀)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT₀.le) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have htk : t / k ∈ Set.Icc (-T₀) T₀ := by
    rw [Set.mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT₀] at hk; linarith
  have hsub : Tendsto (fun n' : ℕ => trotterSeq X Y (k * n') t) atTop (𝓝 (W t)) := by
    have := (hW _ htk).pow k
    rw [← OneParam.map_natCast_mul, mul_div_cancel₀ _ hk0.ne'] at this
    simpa only [trotterSeq_mul] using this
  have hR : Tendsto (fun n' : ℕ => K / n + K / ((k * n' : ℕ) : ℝ) +
      𝒢.d (trotterSeq X Y (k * n') t) (W t)) atTop (𝓝 (K / n + 0 + 𝒢.d (W t) (W t))) := by
    refine (tendsto_const_nhds.add ?_).add
      ((𝒢.continuous_d_left (W t)).continuousAt.tendsto.comp hsub)
    exact (tendsto_natCast_atTop_atTop.comp
      (tendsto_id.const_mul_atTop' (by omega : 0 < k))).const_div_atTop K
  rw [𝒢.d_self, add_zero, add_zero] at hR
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hR ?_
  filter_upwards [eventually_ge_atTop 1] with n' hn'
  have hkn : 1 ≤ k * n' := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hc := 𝒢.d_trotterSeq_le hL hX hY hLT ht hn hkn
  linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (k * n') t) (W t)]
theorem tendsto_trotter [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) :
    Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (OneParam.add X Y t)) := by
  rw [𝒢.tendsto_nhds_iff]
  refine squeeze_zero' (Eventually.of_forall fun n => 𝒢.d_nonneg _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (4 * 𝒢.C * L ^ 2 * t ^ 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [𝒢.d_comm]; exact 𝒢.d_trotterSeq_add_le hL hX hY hLT ht hn
theorem d_mul_add_le_sq [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) : 𝒢.d (X t * Y t) (OneParam.add X Y t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 := by
  have := 𝒢.d_trotterSeq_add_le hL hX hY hLT ht le_rfl
  simpa using this
theorem dist_mul_add_le [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    ∃ δ > 0, ∃ A, ∀ X Y : OneParam G,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 𝒢.N (X t) ≤ δ ∧ 𝒢.N (Y t) ≤ δ) →
      𝒢.d (X 1 * Y 1) (OneParam.add X Y 1) ≤ A * 𝒢.N (X 1) * 𝒢.N (Y 1) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  refine ⟨(16 * 𝒢.C ^ 3)⁻¹, by positivity, 2 * 𝒢.C ^ 3, fun X Y hXY => ?_⟩
  set δ : ℝ := (16 * 𝒢.C ^ 3)⁻¹ with hδ_def
  have hδ2 : δ ≤ (2 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  set L : ℝ := 2 * 𝒢.C * δ / 1 with hL_def
  have hLval : L = (8 * 𝒢.C ^ 2)⁻¹ := by rw [hL_def, hδ_def]; field_simp; ring
  have hL0 : 0 ≤ L := by rw [hLval]; positivity
  have hX := 𝒢.N_oneParam_le_of_le one_pos hδ2 fun t ht => (hXY t (abs_le.1 ht)).1
  have hY := 𝒢.N_oneParam_le_of_le one_pos hδ2 fun t ht => (hXY t (abs_le.1 ht)).2
  have hLT : L * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one, hLval]
  have hlim := 𝒢.tendsto_trotter hL0 hX hY hLT (t := 1) (by simp)
  have hR : Tendsto (fun n : ℕ => 𝒢.d (X 1 * Y 1) (trotterSeq X Y n 1)) atTop
      (𝓝 (𝒢.d (X 1 * Y 1) (OneParam.add X Y 1))) :=
    (𝒢.continuous_d_right _).continuousAt.tendsto.comp hlim
  refine le_of_tendsto hR ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1n : |(1 : ℝ) / n| ≤ 1 := by
    rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hn1 hn0.le
  have hsmall : ∀ Z : OneParam G, (∀ s, |s| ≤ 1 → 𝒢.N (Z s) ≤ L * |s|) →
      (n : ℝ) * 𝒢.N (Z (1 / n)) ≤ 𝒢.C⁻¹ := fun Z hZ => by
    have := hZ _ h1n
    rw [abs_div, abs_one, Nat.abs_cast] at this
    calc (n : ℝ) * 𝒢.N (Z (1 / n)) ≤ n * (L * (1 / n)) := by gcongr
      _ = L := by field_simp
      _ ≤ 𝒢.C⁻¹ := by rw [hLval]; exact 𝒢.inv8_le_inv
  have key := 𝒢.d_pow_mul_pow_le_pow (hsmall X hX) (hsmall Y hY)
  have e : ∀ Z : OneParam G, Z (1 / n) ^ n = Z 1 := fun Z => by
    rw [← OneParam.map_natCast_mul, mul_one_div_cancel hn0.ne']
  rw [e X, e Y] at key
  simpa [trotterSeq_def] using key
end GleasonNorm
def LieAlg (_𝒢 : GleasonNorm G) : Type _ := OneParam G
namespace LieAlg
variable {𝒢 : GleasonNorm G}
instance : FunLike (LieAlg 𝒢) ℝ G := inferInstanceAs (FunLike (OneParam G) ℝ G)
def ofOneParam (X : OneParam G) : LieAlg 𝒢 := X
def toOneParam (X : LieAlg 𝒢) : OneParam G := X
@[simp] theorem coe_toOneParam (X : LieAlg 𝒢) : ⇑(toOneParam X) = ⇑X := rfl
@[simp] theorem coe_ofOneParam (X : OneParam G) : ⇑(ofOneParam X : LieAlg 𝒢) = ⇑X := rfl
theorem ext {X Y : LieAlg 𝒢} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h
theorem map_add (X : LieAlg 𝒢) (s t : ℝ) : X (s + t) = X s * X t := OneParam.map_add X s t
@[simp] theorem map_zero (X : LieAlg 𝒢) : X 0 = 1 := OneParam.map_zero X
theorem continuous (X : LieAlg 𝒢) : Continuous X := OneParam.continuous X
instance : Zero (LieAlg 𝒢) := ⟨ofOneParam OneParam.one⟩
instance : Neg (LieAlg 𝒢) := ⟨fun X => ofOneParam (OneParam.rescale (-1) (toOneParam X))⟩
instance : SMul ℝ (LieAlg 𝒢) := ⟨fun c X => ofOneParam (OneParam.rescale c (toOneParam X))⟩
instance : Add (LieAlg 𝒢) :=
  ⟨fun X Y => ofOneParam (OneParam.add (toOneParam X) (toOneParam Y))⟩
@[simp] theorem zero_apply (t : ℝ) : (0 : LieAlg 𝒢) t = 1 := rfl
@[simp] theorem neg_apply (X : LieAlg 𝒢) (t : ℝ) : (-X) t = X (-t) := by
  change X (-1 * t) = X (-t); rw [neg_one_mul]
@[simp] theorem smul_apply (c : ℝ) (X : LieAlg 𝒢) (t : ℝ) : (c • X) t = X (c * t) := rfl
theorem add_def (X Y : LieAlg 𝒢) :
    X + Y = ofOneParam (OneParam.add (toOneParam X) (toOneParam Y)) := rfl
theorem add_apply (X Y : LieAlg 𝒢) (t : ℝ) :
    (X + Y) t = OneParam.add (toOneParam X) (toOneParam Y) t := rfl
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
theorem tendsto_apply_div_nhds_one (X : OneParam G) (t : ℝ) :
    Tendsto (fun n : ℕ => X (t / n)) atTop (𝓝 1) := by
  have h0 := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat t)
  rw [OneParam.map_zero] at h0
  exact h0
theorem pow_apply_div (X : OneParam G) {n : ℕ} (hn : n ≠ 0) (t : ℝ) : X (t / n) ^ n = X t := by
  rw [← map_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
theorem isTrotterSum_of_eventually {X Y Z : OneParam G}
    (h : ∀ t, ∀ n : ℕ, n ≠ 0 → trotterSeq X Y n t = Z t) : IsTrotterSum X Y Z :=
  ⟨1, one_pos, fun t _ => tendsto_const_nhds.congr'
    ((eventually_ne_atTop 0).mono fun n hn => (h t n hn).symm)⟩
theorem isTrotterSum_one_left (X : OneParam G) : IsTrotterSum one X X :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, one_apply, one_mul, pow_apply_div X hn]
theorem isTrotterSum_one_right (X : OneParam G) : IsTrotterSum X one X :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, one_apply, mul_one, pow_apply_div X hn]
theorem isTrotterSum_neg_left (X : OneParam G) : IsTrotterSum (rescale (-1) X) X one :=
  isTrotterSum_of_eventually fun t n _ => by
    rw [trotterSeq_def, rescale_apply, neg_one_mul, OneParam.map_neg, inv_mul_cancel, one_pow,
      one_apply]
theorem isTrotterSum_rescale_add (X : OneParam G) (a b : ℝ) :
    IsTrotterSum (rescale a X) (rescale b X) (rescale (a + b) X) :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, rescale_apply, rescale_apply, ← OneParam.map_add, ← add_mul,
      rescale_apply, mul_div_assoc', pow_apply_div X hn]
theorem rescale_zero (X : OneParam G) : rescale 0 X = one := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp
theorem rescale_one (X : OneParam G) : rescale 1 X = X := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp
theorem rescale_rescale (a b : ℝ) (X : OneParam G) :
    rescale a (rescale b X) = rescale (b * a) X := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp [mul_assoc]
theorem trotterSeq_swap (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq Y X n t = (X (t / n))⁻¹ * trotterSeq X Y n t * X (t / n) := by
  rw [trotterSeq_def, trotterSeq_def]
  have h := conj_pow (a := (X (t / n))⁻¹) (b := X (t / n) * Y (t / n)) (i := n)
  rw [inv_inv] at h
  rw [← h]
  congr 1
  group
theorem IsTrotterSum.swap [IsTopologicalGroup G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) :
    IsTrotterSum Y X Z := by
  obtain ⟨T, hT, hZ⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  have hX := X.tendsto_apply_div_nhds_one t
  have := ((hX.inv.mul (hZ t ht)).mul hX)
  rw [inv_one, one_mul, mul_one] at this
  exact this.congr fun n => (trotterSeq_swap X Y n t).symm
theorem trotterSeq_conj [ContinuousMul G] (g : G) (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq (conj g X) (conj g Y) n t = g * trotterSeq X Y n t * g⁻¹ := by
  rw [trotterSeq_def, trotterSeq_def, conj_apply, conj_apply, ← conj_pow]
  congr 1
  group
theorem IsTrotterSum.conj [IsTopologicalGroup G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z)
    (g : G) : IsTrotterSum (conj g X) (conj g Y) (conj g Z) := by
  obtain ⟨T, hT, hZ⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  have := (tendsto_const_nhds (x := g)).mul (hZ t ht) |>.mul (tendsto_const_nhds (x := g⁻¹))
  exact this.congr fun n => (trotterSeq_conj g X Y n t).symm
variable [T2Space G]
theorem one_add (X : OneParam G) : add one X = X :=
  add_eq_of_isTrotterSum (isTrotterSum_one_left X)
theorem add_one (X : OneParam G) : add X one = X :=
  add_eq_of_isTrotterSum (isTrotterSum_one_right X)
theorem neg_add_cancel (X : OneParam G) : add (rescale (-1) X) X = one :=
  add_eq_of_isTrotterSum (isTrotterSum_neg_left X)
theorem rescale_add_rescale (X : OneParam G) (a b : ℝ) :
    add (rescale a X) (rescale b X) = rescale (a + b) X :=
  add_eq_of_isTrotterSum (isTrotterSum_rescale_add X a b)
theorem add_comm_of_exists [IsTopologicalGroup G] {X Y : OneParam G}
    (h : ∃ Z, IsTrotterSum X Y Z) : add Y X = add X Y :=
  add_eq_of_isTrotterSum (isTrotterSum_add h).swap
theorem rescale_add_of_exists {X Y : OneParam G} (h : ∃ Z, IsTrotterSum X Y Z) (c : ℝ) :
    add (rescale c X) (rescale c Y) = rescale c (add X Y) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [rescale_zero, rescale_zero, rescale_zero, one_add]
  · exact add_eq_of_isTrotterSum ((isTrotterSum_add h).rescale hc)
theorem conj_add_of_exists [IsTopologicalGroup G] {X Y : OneParam G}
    (h : ∃ Z, IsTrotterSum X Y Z) (g : G) : add (conj g X) (conj g Y) = conj g (add X Y) :=
  add_eq_of_isTrotterSum ((isTrotterSum_add h).conj g)
end OneParam
namespace GleasonNorm
open OneParam
variable {𝒢 : GleasonNorm G}
def IsLip (𝒢 : GleasonNorm G) (X : OneParam G) (T L : ℝ) : Prop :=
  ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|
theorem IsLip.mono {X : OneParam G} {T L T' L' : ℝ} (h : 𝒢.IsLip X T L) (hT : T' ≤ T)
    (hL : L ≤ L') : 𝒢.IsLip X T' L' := fun s hs =>
  (h s (hs.trans hT)).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg s))
theorem exists_isLip_list (𝒢 : GleasonNorm G) (l : List (OneParam G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∃ L ≥ 0, L * T ≤ ε ∧ ∀ X ∈ l, 𝒢.IsLip X T L := by
  induction l with
  | nil => exact ⟨1, one_pos, 0, le_rfl, by simp [hε.le], by simp⟩
  | cons X l ih =>
    obtain ⟨T₁, hT₁, L₁, hL₁, h₁⟩ := 𝒢.oneParam_lipschitz X
    obtain ⟨T₂, hT₂, L₂, hL₂, -, h₂⟩ := ih
    set L := max L₁ L₂
    have hL : 0 ≤ L := le_max_of_le_left hL₁
    refine ⟨min (min T₁ T₂) (ε / (L + 1)), lt_min (lt_min hT₁ hT₂) (by positivity), L, hL, ?_, ?_⟩
    · calc L * min (min T₁ T₂) (ε / (L + 1)) ≤ L * (ε / (L + 1)) := by
            gcongr; exact min_le_right _ _
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    · intro Y hY
      rcases List.mem_cons.1 hY with rfl | hY
      · exact IsLip.mono h₁ ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _)
      · exact (h₂ Y hY).mono ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _)
private theorem tendsto_zero_of_le_div {f : ℕ → ℝ} (K : ℝ) (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ n : ℕ, 1 ≤ n → f n ≤ K / n) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall h0) ((eventually_ge_atTop 1).mono h)
    (tendsto_const_div_atTop_nhds_zero_nat K)
private theorem small_facts (𝒢 : GleasonNorm G) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (16 * 𝒢.C ^ 2)⁻¹) :
    x ≤ 𝒢.C⁻¹ ∧ 4 * 𝒢.C * x ^ 2 ≤ 𝒢.C⁻¹ ∧ 3 * x ≤ (4 * 𝒢.C ^ 2)⁻¹ ∧
      x ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hCx : 𝒢.C * x ≤ 1 / 16 := by
    have : 𝒢.C * x ≤ 𝒢.C * (16 * 𝒢.C ^ 2)⁻¹ := by gcongr
    have e : 𝒢.C * (16 * 𝒢.C ^ 2)⁻¹ = (16 * 𝒢.C)⁻¹ := by field_simp
    rw [e] at this
    exact this.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith))
  have h16 : (16 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have h1 : x ≤ 𝒢.C⁻¹ := hx.trans h16
  refine ⟨h1, ?_, ?_, hx.trans (inv_anti₀ (by positivity) (by nlinarith))⟩
  · calc 4 * 𝒢.C * x ^ 2 = 4 * (𝒢.C * x) * x := by ring
      _ ≤ 4 * (1 / 16) * x := by gcongr
      _ ≤ 𝒢.C⁻¹ := by linarith
  · have e : 3 * (16 * 𝒢.C ^ 2)⁻¹ = 3 / 4 * (4 * 𝒢.C ^ 2)⁻¹ := by field_simp; ring
    have : 0 ≤ (4 * 𝒢.C ^ 2)⁻¹ := by positivity
    linarith
theorem add_assoc' [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (𝒢 : GleasonNorm G)
    (X Y Z : OneParam G) : add (add X Y) Z = add X (add Y Z) := by
  have hC := 𝒢.C_pos
  set W := add X Y with hW_def
  set V := add Y Z with hV_def
  obtain ⟨T, hT, L, hL, hLT, hlip⟩ :=
    𝒢.exists_isLip_list [X, Y, Z, W, V] (ε := (16 * 𝒢.C ^ 2)⁻¹) (by positivity)
  have hX : 𝒢.IsLip X T L := hlip X (by simp)
  have hY : 𝒢.IsLip Y T L := hlip Y (by simp)
  have hZ : 𝒢.IsLip Z T L := hlip Z (by simp)
  have hW : 𝒢.IsLip W T L := hlip W (by simp)
  have hV : 𝒢.IsLip V T L := hlip V (by simp)
  obtain ⟨-, -, hL3, hL8⟩ := small_facts 𝒢 (mul_nonneg hL hT.le) hLT
  have key : ∀ t, |t| ≤ T → ∀ n : ℕ, 1 ≤ n →
      𝒢.d (trotterSeq W Z n t) ((X (t / n) * Y (t / n) * Z (t / n)) ^ n) ≤
        16 * 𝒢.C * L ^ 2 * t ^ 2 / n ∧
      𝒢.d (trotterSeq X V n t) ((X (t / n) * Y (t / n) * Z (t / n)) ^ n) ≤
        8 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
    intro t ht n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set s := t / n with hs_def
    have hs_abs : |s| = |t| / n := by rw [hs_def, abs_div, Nat.abs_cast]
    have hsT : |s| ≤ T := by rw [hs_abs]; exact (div_le_self (abs_nonneg t) hn1).trans ht
    have hLs : L * |s| ≤ (16 * 𝒢.C ^ 2)⁻¹ := le_trans (by gcongr) hLT
    obtain ⟨hLsC, hLs2, -, -⟩ := small_facts 𝒢 (mul_nonneg hL (abs_nonneg s)) hLs
    have nX := hX s hsT
    have nY := hY s hsT
    have nZ := hZ s hsT
    have nW := hW s hsT
    have nV := hV s hsT
    have hnLs : (n : ℝ) * (L * |s|) = L * |t| := by rw [hs_abs]; field_simp
    have hLt : L * |t| ≤ L * T := by gcongr
    have hsq : 4 * 𝒢.C * L ^ 2 * s ^ 2 = 4 * 𝒢.C * (L * |s|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    have p22W : 𝒢.d (X s * Y s) (W s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 :=
      𝒢.d_mul_add_le_sq hL hX hY hL8 hsT
    have p22V : 𝒢.d (Y s * Z s) (V s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 :=
      𝒢.d_mul_add_le_sq hL hY hZ hL8 hsT
    have hd1 : 𝒢.d (W s * Z s) (X s * Y s * Z s) ≤ 2 * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by
      have hWXY : 𝒢.d (W s) (X s * Y s) ≤ 𝒢.C⁻¹ := by
        rw [𝒢.d_comm]; exact p22W.trans (hsq ▸ hLs2)
      have h1 := 𝒢.d_mul_right_le hWXY (nZ.trans hLsC)
      have hCZ : 1 + 𝒢.C * 𝒢.N (Z s) ≤ 2 := by
        have : 𝒢.C * 𝒢.N (Z s) ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr; exact nZ.trans hLsC
        rw [mul_inv_cancel₀ hC.ne'] at this; linarith
      have h0 := 𝒢.d_nonneg (X s * Y s) (W s)
      calc 𝒢.d (W s * Z s) (X s * Y s * Z s)
          ≤ (1 + 𝒢.C * 𝒢.N (Z s)) * 𝒢.d (W s) (X s * Y s) := h1
        _ ≤ 2 * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by
            rw [𝒢.d_comm (W s)]; gcongr
    have hd2 : 𝒢.d (X s * V s) (X s * Y s * Z s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 := by
      rw [mul_assoc (X s), 𝒢.d_mul_left, 𝒢.d_comm]; exact p22V
    have hNb : (n : ℝ) * 𝒢.N (X s * Y s * Z s) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      have := 𝒢.mul_le (X s * Y s) (Z s)
      have := 𝒢.mul_le (X s) (Y s)
      calc (n : ℝ) * 𝒢.N (X s * Y s * Z s) ≤ n * (3 * (L * |s|)) := by gcongr; linarith
        _ = 3 * (L * |t|) := by rw [← hnLs]; ring
        _ ≤ 3 * (L * T) := by gcongr
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hL3
    have hNa : ∀ A : OneParam G, 𝒢.N (A s) ≤ L * |s| → ∀ B : OneParam G,
        𝒢.N (B s) ≤ L * |s| → (n : ℝ) * 𝒢.N (A s * B s) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      intro A hA B hB
      have := 𝒢.mul_le (A s) (B s)
      have h3 : 0 ≤ L * |t| := mul_nonneg hL (abs_nonneg t)
      calc (n : ℝ) * 𝒢.N (A s * B s) ≤ n * (2 * (L * |s|)) := by gcongr; linarith
        _ = 2 * (L * |t|) := by rw [← hnLs]; ring
        _ ≤ 3 * (L * T) := by linarith
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hL3
    have hp1 := 𝒢.d_pow_le_mul_d (hNa W nW Z nZ) hNb
    have hp2 := 𝒢.d_pow_le_mul_d (hNa X nX V nV) hNb
    have hs2 : (n : ℝ) * s ^ 2 = t ^ 2 / n := by rw [hs_def]; field_simp
    constructor
    · rw [trotterSeq_def]
      calc 𝒢.d ((W s * Z s) ^ n) ((X s * Y s * Z s) ^ n)
          ≤ 2 * n * 𝒢.d (W s * Z s) (X s * Y s * Z s) := hp1
        _ ≤ 2 * n * (2 * (4 * 𝒢.C * L ^ 2 * s ^ 2)) := by gcongr
        _ = 16 * 𝒢.C * L ^ 2 * (n * s ^ 2) := by ring
        _ = 16 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [hs2]; ring
    · rw [trotterSeq_def]
      calc 𝒢.d ((X s * V s) ^ n) ((X s * Y s * Z s) ^ n)
          ≤ 2 * n * 𝒢.d (X s * V s) (X s * Y s * Z s) := hp2
        _ ≤ 2 * n * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by gcongr
        _ = 8 * 𝒢.C * L ^ 2 * (n * s ^ 2) := by ring
        _ = 8 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [hs2]; ring
  obtain ⟨TS, hTS, hS⟩ := isTrotterSum_add (𝒢.exists_isTrotterSum W Z)
  symm
  refine add_eq_of_isTrotterSum ⟨min T TS, lt_min hT hTS, fun t ht => ?_⟩
  have htT : |t| ≤ T := abs_le.2 ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1,
    ht.2.trans (min_le_left _ _)⟩
  have htS : t ∈ Set.Icc (-TS) TS :=
    ⟨le_trans (neg_le_neg (min_le_right _ _)) ht.1, ht.2.trans (min_le_right _ _)⟩
  have h1 : Tendsto (fun n : ℕ => (X (t / n) * Y (t / n) * Z (t / n)) ^ n) atTop
      (𝓝 (add W Z t)) :=
    𝒢.tendsto_of_tendsto_d (hS t htS) (tendsto_zero_of_le_div _ (fun n => 𝒢.d_nonneg _ _)
      fun n hn => (key t htT n hn).1)
  exact 𝒢.tendsto_of_tendsto_d h1 (tendsto_zero_of_le_div _ (fun n => 𝒢.d_nonneg _ _)
    fun n hn => by rw [𝒢.d_comm]; exact (key t htT n hn).2)
end GleasonNorm
namespace LieAlg
open OneParam
section Basic
variable {𝒢 : GleasonNorm G}
@[simp] theorem map_neg (X : LieAlg 𝒢) (t : ℝ) : X (-t) = (X t)⁻¹ := OneParam.map_neg X t
theorem map_sub (X : LieAlg 𝒢) (s t : ℝ) : X (s - t) = X s * (X t)⁻¹ := OneParam.map_sub X s t
theorem map_natCast_mul (X : LieAlg 𝒢) (n : ℕ) (t : ℝ) : X (n * t) = X t ^ n :=
  OneParam.map_natCast_mul X n t
theorem map_intCast_mul (X : LieAlg 𝒢) (n : ℤ) (t : ℝ) : X (n * t) = X t ^ n :=
  OneParam.map_intCast_mul X n t
theorem commute (X : LieAlg 𝒢) (s t : ℝ) : Commute (X s) (X t) := OneParam.commute X s t
@[simp] theorem toOneParam_apply (X : LieAlg 𝒢) (t : ℝ) : toOneParam X t = X t := rfl
end Basic
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {𝒢 : GleasonNorm G}
theorem isTrotterSum_add (X Y : LieAlg 𝒢) :
    IsTrotterSum (toOneParam X) (toOneParam Y) (toOneParam (X + Y)) :=
  OneParam.isTrotterSum_add (𝒢.exists_isTrotterSum _ _)
instance : AddCommGroup (LieAlg 𝒢) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc X Y Z := 𝒢.add_assoc' (toOneParam X) (toOneParam Y) (toOneParam Z)
  zero_add X := OneParam.one_add (toOneParam X)
  add_zero X := OneParam.add_one (toOneParam X)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := OneParam.neg_add_cancel (toOneParam X)
  add_comm X Y := OneParam.add_comm_of_exists (𝒢.exists_isTrotterSum (toOneParam Y) (toOneParam X))
instance : Module ℝ (LieAlg 𝒢) where
  smul := (· • ·)
  one_smul X := LieAlg.ext fun t => by simp
  mul_smul a b X := LieAlg.ext fun t => by simp only [smul_apply]; ring_nf
  smul_zero c := LieAlg.ext fun t => by simp
  smul_add c X Y :=
    (OneParam.rescale_add_of_exists (𝒢.exists_isTrotterSum (toOneParam X) (toOneParam Y)) c).symm
  add_smul a b X := (OneParam.rescale_add_rescale (toOneParam X) a b).symm
  zero_smul X := LieAlg.ext fun t => by simp
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem natCast_smul_apply (n : ℕ) (X : LieAlg 𝒢) (t : ℝ) : ((n : ℝ) • X) t = X t ^ n := by
  rw [smul_apply]; exact OneParam.map_natCast_mul (toOneParam X) n t
def conj (g : G) : LieAlg 𝒢 →ₗ[ℝ] LieAlg 𝒢 where
  toFun X := ofOneParam (OneParam.conj g (toOneParam X))
  map_add' X Y :=
    (OneParam.conj_add_of_exists (𝒢.exists_isTrotterSum (toOneParam X) (toOneParam Y)) g).symm
  map_smul' _ _ := LieAlg.ext fun _ => rfl
@[simp] theorem conj_apply (g : G) (X : LieAlg 𝒢) (t : ℝ) : conj g X t = g * X t * g⁻¹ := rfl
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace WeakGleasonNorm
variable (𝒩 : WeakGleasonNorm G)
theorem N_le_of_isLip {X : OneParam G} {T L : ℝ} (hT : 0 < T)
    (hX : ∀ s, |s| ≤ T → 𝒩.N (X s) ≤ L * |s|) (t : ℝ) : 𝒩.N (X t) ≤ L * |t| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT.le) hk
  have hs : |t / k| ≤ T := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT] at hk; linarith
  have e : X t = X (t / k) ^ k := by rw [← OneParam.map_natCast_mul, mul_div_cancel₀ _ hk0.ne']
  rw [e]
  calc 𝒩.N (X (t / k) ^ k) ≤ k * 𝒩.N (X (t / k)) := 𝒩.N_pow_le _ _
    _ ≤ k * (L * |t / k|) := by gcongr; exact hX _ hs
    _ = L * |t| := by rw [abs_div, Nat.abs_cast]; field_simp
theorem exists_N_le_mul_abs (X : OneParam G) : ∃ L ≥ 0, ∀ t, 𝒩.N (X t) ≤ L * |t| := by
  obtain ⟨T, hT, L, hL, h⟩ := 𝒩.oneParam_lipschitz X
  exact ⟨L, hL, 𝒩.N_le_of_isLip hT h⟩
def oneParamNorm (X : OneParam G) : ℝ := ⨆ t : Set.Ioi (0 : ℝ), 𝒩.N (X t) / t
instance : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
theorem bddAbove_oneParamNorm (X : OneParam G) :
    BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) => 𝒩.N (X t) / t) := by
  obtain ⟨L, -, h⟩ := 𝒩.exists_N_le_mul_abs X
  refine ⟨L, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have h1 := h t
  have ht' : (0 : ℝ) < t := ht
  rw [abs_of_pos ht'] at h1
  show 𝒩.N (X t) / t ≤ L
  rwa [div_le_iff₀ ht']
theorem N_le_oneParamNorm_mul (X : OneParam G) (t : ℝ) :
    𝒩.N (X t) ≤ 𝒩.oneParamNorm X * |t| := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h' : (0 : ℝ) < -t := neg_pos.2 h
    have := le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨-t, h'⟩
    simp only at this
    rw [div_le_iff₀ h', OneParam.map_neg, 𝒩.N_inv] at this
    rwa [abs_of_neg h]
  · simp
  · have := le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨t, h⟩
    simp only at this
    rw [div_le_iff₀ h] at this
    rwa [abs_of_pos h]
theorem oneParamNorm_le {X : OneParam G} {L : ℝ} (h : ∀ t, 0 < t → 𝒩.N (X t) ≤ L * t) :
    𝒩.oneParamNorm X ≤ L :=
  ciSup_le fun ⟨t, ht⟩ => by
    have ht' : (0 : ℝ) < t := ht
    show 𝒩.N (X t) / t ≤ L
    rw [div_le_iff₀ ht']; exact h t ht'
theorem oneParamNorm_nonneg (X : OneParam G) : 0 ≤ 𝒩.oneParamNorm X :=
  le_trans (by simpa using 𝒩.nonneg (X 1))
    (le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨1, Set.mem_Ioi.2 one_pos⟩)
end WeakGleasonNorm
namespace LieAlg
open OneParam
variable {𝒢 : GleasonNorm G}
instance : Norm (LieAlg 𝒢) := ⟨fun X => 𝒢.oneParamNorm (toOneParam X)⟩
theorem norm_def (X : LieAlg 𝒢) : ‖X‖ = 𝒢.oneParamNorm (toOneParam X) := rfl
theorem N_apply_le (X : LieAlg 𝒢) (t : ℝ) : 𝒢.N (X t) ≤ ‖X‖ * |t| :=
  𝒢.N_le_oneParamNorm_mul (toOneParam X) t
theorem norm_le_of_forall {X : LieAlg 𝒢} {L : ℝ} (h : ∀ t, 0 < t → 𝒢.N (X t) ≤ L * t) :
    ‖X‖ ≤ L :=
  𝒢.oneParamNorm_le h
theorem norm_le_of_forall_abs {X : LieAlg 𝒢} {L : ℝ} (h : ∀ t, 𝒢.N (X t) ≤ L * |t|) : ‖X‖ ≤ L :=
  norm_le_of_forall fun t ht => by simpa [abs_of_pos ht] using h t
theorem norm_nonneg' (X : LieAlg 𝒢) : 0 ≤ ‖X‖ := 𝒢.oneParamNorm_nonneg (toOneParam X)
theorem norm_zero' : ‖(0 : LieAlg 𝒢)‖ = 0 :=
  le_antisymm (norm_le_of_forall fun t _ => by simp) (norm_nonneg' _)
theorem norm_smul_le' (c : ℝ) (X : LieAlg 𝒢) : ‖c • X‖ ≤ |c| * ‖X‖ :=
  norm_le_of_forall fun t ht => by
    rw [smul_apply]
    refine (N_apply_le X (c * t)).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos ht]; ring
theorem norm_smul' (c : ℝ) (X : LieAlg 𝒢) : ‖c • X‖ = |c| * ‖X‖ := by
  refine le_antisymm (norm_smul_le' c X) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [norm_nonneg']
  have e : c⁻¹ • c • X = X := LieAlg.ext fun t => by
    rw [smul_apply, smul_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have h := norm_smul_le' c⁻¹ (c • X)
  rw [e, abs_inv] at h
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [inv_mul_eq_div, le_div_iff₀ hc'] at h
  linarith
theorem eq_zero_of_norm_eq_zero {X : LieAlg 𝒢} (h : ‖X‖ = 0) : X = 0 :=
  LieAlg.ext fun t => by
    have := N_apply_le X t
    rw [h, zero_mul] at this
    rw [zero_apply]
    exact 𝒢.eq_one _ (le_antisymm this (𝒢.nonneg _))
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
theorem N_add_apply_le (X Y : LieAlg 𝒢) (t : ℝ) : 𝒢.N ((X + Y) t) ≤ (‖X‖ + ‖Y‖) * |t| := by
  obtain ⟨T, hT, hS⟩ := isTrotterSum_add X Y
  refine 𝒢.N_le_of_isLip hT (fun s hs => ?_) t
  have hlim := hS s (abs_le.1 hs)
  refine le_of_tendsto ((𝒢.continuous.tendsto _).comp hlim) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  show 𝒢.N (trotterSeq (toOneParam X) (toOneParam Y) n s) ≤ (‖X‖ + ‖Y‖) * |s|
  rw [trotterSeq_def]
  have h1 := 𝒢.N_pow_le (X (s / n) * Y (s / n)) n
  have h2 := 𝒢.mul_le (X (s / n)) (Y (s / n))
  have h3 := N_apply_le X (s / n)
  have h4 := N_apply_le Y (s / n)
  rw [abs_div, Nat.abs_cast] at h3 h4
  calc 𝒢.N ((X (s / n) * Y (s / n)) ^ n) ≤ n * (‖X‖ * (|s| / n) + ‖Y‖ * (|s| / n)) := by
        refine h1.trans ?_; gcongr; linarith
    _ = (‖X‖ + ‖Y‖) * |s| := by field_simp
theorem norm_add_le' (X Y : LieAlg 𝒢) : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ :=
  norm_le_of_forall_abs (N_add_apply_le X Y)
theorem normedSpaceCore : NormedSpace.Core ℝ (LieAlg 𝒢) where
  norm_nonneg := norm_nonneg'
  norm_smul c X := by rw [norm_smul', Real.norm_eq_abs]
  norm_triangle := norm_add_le'
  norm_eq_zero_iff X := ⟨eq_zero_of_norm_eq_zero, fun h => h ▸ norm_zero'⟩
instance : NormedAddCommGroup (LieAlg 𝒢) := NormedAddCommGroup.ofCore normedSpaceCore
instance : NormedSpace ℝ (LieAlg 𝒢) := NormedSpace.ofCore normedSpaceCore
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
@[simp] theorem norm_neg_apply_le (X : LieAlg 𝒢) (t : ℝ) : 𝒢.N ((-X) t) ≤ ‖X‖ * |t| := by
  rw [neg_apply, map_neg, 𝒢.N_inv]; exact N_apply_le X t
theorem norm_sub_le_d {X Y : LieAlg 𝒢} (hX : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hY : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹) : ‖X - Y‖ ≤ 4 * 𝒢.C * 𝒢.d (X 1) (Y 1) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set r₀ : ℝ := (8 * 𝒢.C ^ 2)⁻¹ with hr₀_def
  set D := 𝒢.d (X 1) (Y 1) with hD_def
  have hD : 0 ≤ D := 𝒢.d_nonneg _ _
  have hr0 : 0 ≤ r₀ := by positivity
  have hr4 : r₀ ≤ (4 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hrC : 2 * r₀ ≤ 𝒢.C⁻¹ := by
    have e : 2 * r₀ = (4 * 𝒢.C ^ 2)⁻¹ := by rw [hr₀_def]; field_simp; norm_num
    rw [e]; exact inv_anti₀ hC (by nlinarith)
  have lipX : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam X s) ≤ r₀ * |s| := fun s _ =>
    (N_apply_le X s).trans (by gcongr)
  have lipY' : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam (-Y) s) ≤ r₀ * |s| := fun s _ =>
    (norm_neg_apply_le Y s).trans (by gcongr)
  have hr8 : r₀ * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one]
  have step : ∀ m : ℕ, 1 ≤ m → 𝒢.N ((X - Y) (1 / m)) ≤ 4 * 𝒢.C * D / m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1m : |(1 : ℝ) / m| ≤ 1 := by
      rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hm1 hm0.le
    have hlim := 𝒢.tendsto_trotter hr0 lipX lipY' hr8 h1m
    have e : OneParam.add (toOneParam X) (toOneParam (-Y)) (1 / m) = (X - Y) (1 / m) := by
      rw [sub_eq_add_neg]; rfl
    rw [e] at hlim
    refine le_of_tendsto ((𝒢.continuous.tendsto _).comp hlim) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hmn0 : (0 : ℝ) < m * n := by positivity
    have hs : (1 : ℝ) / m / n = 1 / (m * n) := by rw [div_div]
    set g := X (1 / (m * n)) with hg_def
    set h := Y (1 / (m * n)) with hh_def
    have eg : toOneParam X ((1 : ℝ) / m / n) = g := by rw [hs]; rfl
    have eh : toOneParam (-Y) ((1 : ℝ) / m / n) = h⁻¹ := by
      show (-Y) _ = _; rw [neg_apply, map_neg, hs]
    show 𝒢.N (trotterSeq (toOneParam X) (toOneParam (-Y)) n (1 / m)) ≤ 4 * 𝒢.C * D / m
    rw [trotterSeq_def, eg, eh]
    have habs : |(1 : ℝ) / (m * n)| = 1 / (m * n) := abs_of_pos (by positivity)
    have hNg : 𝒢.N g ≤ r₀ * (1 / (m * n)) := by
      have := N_apply_le X (1 / (m * n)); rw [habs] at this; exact this.trans (by gcongr)
    have hNh : 𝒢.N h ≤ r₀ * (1 / (m * n)) := by
      have := N_apply_le Y (1 / (m * n)); rw [habs] at this; exact this.trans (by gcongr)
    have hsmall : r₀ * (1 / (m * n)) ≤ r₀ := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [mul_one_div]; exact div_le_self hr0 (one_le_mul_of_one_le_of_one_le hm1 hn1)
    have hconj : 𝒢.N (g * h⁻¹) ≤ 2 * 𝒢.d g h := by
      have e1 : g * h⁻¹ = h * (h⁻¹ * g) * h⁻¹ := by group
      have hNhC : 𝒢.N h ≤ 𝒢.C⁻¹ := by linarith
      have hdhg : 𝒢.N (h⁻¹ * g) ≤ 𝒢.C⁻¹ := by
        have := 𝒢.mul_le h⁻¹ g; rw [𝒢.N_inv] at this; linarith
      have := 𝒢.N_conj_le hdhg hNhC
      rw [← e1] at this
      have hCh : 1 + 𝒢.C * 𝒢.N h ≤ 2 := by
        have : 𝒢.C * 𝒢.N h ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
        rw [mul_inv_cancel₀ hC.ne'] at this; linarith
      have hdd : 𝒢.N (h⁻¹ * g) = 𝒢.d g h := by rw [𝒢.d_comm]; rfl
      calc 𝒢.N (g * h⁻¹) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N (h⁻¹ * g) := this
        _ ≤ 2 * 𝒢.N (h⁻¹ * g) := by gcongr; exact 𝒢.nonneg _
        _ = 2 * 𝒢.d g h := by rw [hdd]
    have hgmn : ((m * n : ℕ) : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      push_cast
      calc (m : ℝ) * n * 𝒢.N g ≤ m * n * (r₀ * (1 / (m * n))) := by gcongr
        _ = r₀ := by field_simp
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have hhmn : ((m * n : ℕ) : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      push_cast
      calc (m : ℝ) * n * 𝒢.N h ≤ m * n * (r₀ * (1 / (m * n))) := by gcongr
        _ = r₀ := by field_simp
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have h16 := 𝒢.mul_d_le_d_pow hgmn hhmn
    have egp : g ^ (m * n) = X 1 := by
      rw [hg_def, ← map_natCast_mul]; congr 1; push_cast; field_simp
    have ehp : h ^ (m * n) = Y 1 := by
      rw [hh_def, ← map_natCast_mul]; congr 1; push_cast; field_simp
    rw [egp, ehp] at h16
    push_cast at h16
    have hdgh : 𝒢.d g h ≤ 2 * 𝒢.C * D / (m * n) := by rw [le_div_iff₀ hmn0]; linarith
    calc 𝒢.N ((g * h⁻¹) ^ n) ≤ n * 𝒢.N (g * h⁻¹) := 𝒢.N_pow_le _ _
      _ ≤ n * (2 * (2 * 𝒢.C * D / (m * n))) := by gcongr; linarith
      _ = 4 * 𝒢.C * D / m := by field_simp; ring
  have hall : ∀ t, 0 < t → 𝒢.N ((X - Y) t) ≤ 4 * 𝒢.C * D * t := by
    intro t ht
    have hq : Tendsto (fun m : ℕ => (⌊t * m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
    have hcont : Tendsto (fun m : ℕ => 𝒢.N ((X - Y) ((⌊t * m⌋₊ : ℝ) / m))) atTop
        (𝓝 (𝒢.N ((X - Y) t))) :=
      (𝒢.continuous.tendsto _).comp (((X - Y).continuous.tendsto t).comp hq)
    refine le_of_tendsto_of_tendsto hcont (hq.const_mul (4 * 𝒢.C * D)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e : (X - Y) ((⌊t * m⌋₊ : ℝ) / m) = (X - Y) (1 / m) ^ ⌊t * m⌋₊ := by
      rw [← map_natCast_mul]; congr 1; ring
    rw [e]
    calc 𝒢.N ((X - Y) (1 / m) ^ ⌊t * m⌋₊) ≤ ⌊t * m⌋₊ * 𝒢.N ((X - Y) (1 / m)) := 𝒢.N_pow_le _ _
      _ ≤ ⌊t * m⌋₊ * (4 * 𝒢.C * D / m) := by gcongr; exact step m hm
      _ = 4 * 𝒢.C * D * ((⌊t * m⌋₊ : ℝ) / m) := by ring
  exact norm_le_of_forall fun t ht => by
    have := hall t ht; linarith
theorem d_le_norm_sub {X Y : LieAlg 𝒢} (hX : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hY : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹) : 𝒢.d (X 1) (Y 1) ≤ 2 * ‖X - Y‖ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set r₀ : ℝ := (8 * 𝒢.C ^ 2)⁻¹ with hr₀_def
  have hr0 : 0 ≤ r₀ := by positivity
  have hr4 : r₀ ≤ (4 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have lipX' : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam (-X) s) ≤ r₀ * |s| := fun s _ =>
    (norm_neg_apply_le X s).trans (by gcongr)
  have lipY : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam Y s) ≤ r₀ * |s| := fun s _ =>
    (N_apply_le Y s).trans (by gcongr)
  have hr8 : r₀ * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      𝒢.d (X 1) (Y 1) ≤ 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set s : ℝ := 1 / n with hs_def
    have hs_abs : |s| = 1 / n := abs_of_pos (by positivity)
    have hs1 : |s| ≤ 1 := by rw [hs_abs]; exact div_le_one_of_le₀ hn1 hn0.le
    have e1 : ∀ Z : LieAlg 𝒢, Z s ^ n = Z 1 := fun Z => by
      rw [← map_natCast_mul, hs_def, mul_one_div_cancel hn0.ne']
    have hsmall : ∀ Z : LieAlg 𝒢, ‖Z‖ ≤ r₀ → (n : ℝ) * 𝒢.N (Z s) ≤ (4 * 𝒢.C ^ 2)⁻¹ :=
      fun Z hZ => by
        have := N_apply_le Z s
        rw [hs_abs] at this
        calc (n : ℝ) * 𝒢.N (Z s) ≤ n * (r₀ * (1 / n)) := by gcongr; exact this.trans (by gcongr)
          _ = r₀ := by field_simp
          _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have hb := 𝒢.d_pow_le_mul_d (hsmall X hX) (hsmall Y hY)
    rw [e1, e1] at hb
    have p22 := 𝒢.d_mul_add_le_sq hr0 lipX' lipY hr8 hs1
    have e2 : OneParam.add (toOneParam (-X)) (toOneParam Y) s = (-X + Y) s := rfl
    rw [e2] at p22
    have e3 : 𝒢.d (X s) (Y s) = 𝒢.N ((-X) s * Y s) := by
      rw [WeakGleasonNorm.d_def, neg_apply, map_neg]
    have hnorm : ‖-X + Y‖ = ‖X - Y‖ := by rw [neg_add_eq_sub, norm_sub_rev]
    have hN := N_apply_le (-X + Y) s
    rw [hnorm, hs_abs] at hN
    have htri := 𝒢.d_triangle 1 ((-X + Y) s) ((-X) s * Y s)
    rw [𝒢.d_one_left, 𝒢.d_one_left, 𝒢.d_comm] at htri
    have hds : 𝒢.d (X s) (Y s) ≤ ‖X - Y‖ * (1 / n) + 4 * 𝒢.C * r₀ ^ 2 * s ^ 2 := by
      show 𝒢.d (toOneParam X s) (toOneParam Y s) ≤ _
      rw [show toOneParam X s = X s from rfl, show toOneParam Y s = Y s from rfl, e3]
      have : 𝒢.d (toOneParam (-X) s * toOneParam Y s) ((-X + Y) s) ≤ 4 * 𝒢.C * r₀ ^ 2 * s ^ 2 :=
        p22
      change 𝒢.d ((-X) s * Y s) ((-X + Y) s) ≤ _ at this
      linarith
    calc 𝒢.d (X 1) (Y 1) ≤ 2 * n * 𝒢.d (X s) (Y s) := hb
      _ ≤ 2 * n * (‖X - Y‖ * (1 / n) + 4 * 𝒢.C * r₀ ^ 2 * s ^ 2) := by gcongr
      _ = 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n := by rw [hs_def]; field_simp; ring
  have hR : Tendsto (fun n : ℕ => 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n) atTop
      (𝓝 (2 * ‖X - Y‖ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hR
  exact ge_of_tendsto hR ((eventually_ge_atTop 1).mono hbound)
theorem isCompact_closedBall_of_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒢.N g ≤ r}) : IsCompact (Metric.closedBall (0 : LieAlg 𝒢) r) := by
  classical
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro 𝒰 hball
  set F : LieAlg 𝒢 → OneParam G := fun i => if ‖i‖ ≤ r then toOneParam i else OneParam.one
    with hF_def
  have hF : ∀ i t, |t| ≤ 1 → 𝒢.N (F i t) ≤ r * |t| := by
    intro i t _
    by_cases hi : ‖i‖ ≤ r
    · simp only [hF_def, hi, ↓reduceIte]
      exact (N_apply_le i t).trans (by gcongr)
    · simp only [hF_def, hi, ↓reduceIte, OneParam.one_apply, 𝒢.N_one]
      exact mul_nonneg hr0 (abs_nonneg t)
  have hK' : IsCompact {g | 𝒢.N g ≤ r * 1} := by simpa using hK
  obtain ⟨Y, hYlim, hYb⟩ := 𝒢.exists_ultralimit_oneParam 𝒰 F one_pos hK' hF
  set φ : LieAlg 𝒢 := ofOneParam Y with hφ_def
  have hφ : ‖φ‖ ≤ r := norm_le_of_forall_abs fun t =>
    𝒢.N_le_of_isLip one_pos (fun s hs => hYb s (abs_le.1 hs)) t
  refine ⟨φ, mem_closedBall_zero_iff.2 hφ, ?_⟩
  have hd : Tendsto (fun i => 𝒢.d (F i 1) (Y 1)) (𝒰 : Filter (LieAlg 𝒢)) (𝓝 0) := by
    have h := (𝒢.continuous_d_left (Y 1)).continuousAt.tendsto.comp
      (hYlim 1 ⟨by norm_num, le_rfl⟩)
    rw [𝒢.d_self] at h
    exact h
  have hnorm : Tendsto (fun i => ‖i - φ‖) (𝒰 : Filter (LieAlg 𝒢)) (𝓝 0) := by
    have hd' := hd.const_mul (4 * 𝒢.C)
    rw [mul_zero] at hd'
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hd'
    filter_upwards [hball] with i hi
    have hi' : ‖i‖ ≤ r := mem_closedBall_zero_iff.1 hi
    have hFi : F i = toOneParam i := by simp only [hF_def, hi', ↓reduceIte]
    rw [hFi]
    exact norm_sub_le_d (hi'.trans hr) (hφ.trans hr)
  exact Filter.tendsto_id'.1 (tendsto_iff_norm_sub_tendsto_zero.2 hnorm)
theorem exists_isCompact_closedBall :
    ∃ r > 0, IsCompact (Metric.closedBall (0 : LieAlg 𝒢) r) := by
  obtain ⟨r₀, hr₀, hK⟩ := 𝒢.exists_isCompact_le
  have hC := 𝒢.C_pos
  set r := min r₀ (8 * 𝒢.C ^ 2)⁻¹
  exact ⟨r, lt_min hr₀ (by positivity), isCompact_closedBall_of_le
    (le_min hr₀.le (by positivity)) (min_le_right _ _)
    (𝒢.isCompact_setOf_le_of_le hK (min_le_left _ _))⟩
instance : FiniteDimensional ℝ (LieAlg 𝒢) := by
  obtain ⟨r, hr, h⟩ := exists_isCompact_closedBall (𝒢 := 𝒢)
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ hr h
theorem continuousAt_exp_of_norm_lt {X₀ : LieAlg 𝒢} (h : ‖X₀‖ < (8 * 𝒢.C ^ 2)⁻¹) :
    ContinuousAt (fun X : LieAlg 𝒢 => X 1) X₀ := by
  rw [ContinuousAt, 𝒢.tendsto_nhds_iff]
  have hball : ∀ᶠ X in 𝓝 X₀, ‖X‖ < (8 * 𝒢.C ^ 2)⁻¹ :=
    (continuous_norm.tendsto X₀).eventually (gt_mem_nhds h)
  have hlim : Tendsto (fun X : LieAlg 𝒢 => 2 * ‖X₀ - X‖) (𝓝 X₀) (𝓝 0) := by
    have h2 : Continuous fun X : LieAlg 𝒢 => ‖X₀ - X‖ := (continuous_const.sub continuous_id).norm
    have := (h2.tendsto X₀).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun X => 𝒢.d_nonneg _ _) ?_ hlim
  filter_upwards [hball] with X hX
  exact d_le_norm_sub h.le hX.le
theorem continuous_exp : Continuous fun X : LieAlg 𝒢 => X 1 := by
  have hC := 𝒢.C_pos
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (‖X₀‖ / (8 * 𝒢.C ^ 2)⁻¹)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (norm_nonneg _) (by positivity)) hk
  have e : (fun X : LieAlg 𝒢 => X 1) = fun X => ((k : ℝ)⁻¹ • X) 1 ^ k := funext fun X => by
    rw [smul_apply, mul_one, ← map_natCast_mul, mul_inv_cancel₀ hk0.ne']
  rw [e]
  have h1 : ‖(k : ℝ)⁻¹ • X₀‖ < (8 * 𝒢.C ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_lt_iff₀ hk0]
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  exact ((continuousAt_exp_of_norm_lt h1).comp (continuous_const_smul _).continuousAt).pow k
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace LieAlg
open OneParam
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {𝒢 : GleasonNorm G}
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem N_apply_one_le (X : LieAlg 𝒢) : 𝒢.N (X 1) ≤ ‖X‖ := by
  simpa using N_apply_le X 1
private theorem image_closedBall_mem_nhds_aux {r : ℝ} (hr : 0 < r)
    (hr₀ : r ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 r ∈ 𝓝 (1 : G) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set e : LieAlg 𝒢 → G := fun X => X 1 with he_def
  set K := Metric.closedBall (0 : LieAlg 𝒢) r with hK_def
  have he0 : e 0 = 1 := rfl
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ g : G, 𝒢.N g < 1 / ((n : ℝ) + 1) ∧ g ∉ e '' K := by
    intro n
    by_contra h
    push Not at h
    exact hnot (Filter.mem_of_superset (𝒢.setOf_lt_mem_nhds (by positivity)) fun g hg => h g hg)
  choose g hgN hgK using hseq
  have hKc : IsCompact K := isCompact_closedBall 0 r
  have hmin : ∀ n, ∃ ψ ∈ K, IsMinOn (fun X => 𝒢.d (g n) (e X)) K ψ := fun n =>
    hKc.exists_isMinOn ⟨0, Metric.mem_closedBall_self hr.le⟩
      ((𝒢.continuous_d_right _).comp continuous_exp).continuousOn
  choose ψ hψK hψmin using hmin
  set h : ℕ → G := fun n => e (ψ n) with hh_def
  set k : ℕ → G := fun n => (h n)⁻¹ * g n with hk_def
  have hgk : ∀ n, g n = h n * k n := fun n => by simp [hk_def]
  have hkd : ∀ n, 𝒢.N (k n) = 𝒢.d (g n) (h n) := fun n => by
    rw [𝒢.d_comm]; rfl
  have hkg : ∀ n, 𝒢.N (k n) ≤ 𝒢.N (g n) := fun n => by
    rw [hkd]
    have := (isMinOn_iff.1 (hψmin n)) 0 (Metric.mem_closedBall_self hr.le)
    simpa [he0] using this
  have hkpos : ∀ n, 0 < 𝒢.N (k n) := fun n => by
    refine 𝒢.N_pos fun h1 => hgK n ⟨ψ n, hψK n, ?_⟩
    have : g n = h n := by rw [hgk n, h1, mul_one]
    exact this.symm
  have hhg : ∀ n, 𝒢.N (h n) ≤ 2 * 𝒢.N (g n) := fun n => by
    have := 𝒢.d_triangle 1 (g n) (h n)
    rw [𝒢.d_one_left, 𝒢.d_one_left, ← hkd] at this
    linarith [hkg n]
  have hψh : ∀ n, ‖ψ n‖ ≤ 4 * 𝒢.C * 𝒢.N (h n) := fun n => by
    have hψr : ‖ψ n‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 (hψK n)).trans hr₀
    have := norm_sub_le_d hψr (by rw [norm_zero']; positivity)
    rwa [sub_zero, zero_apply, 𝒢.d_one_right] at this
  have hg0 : Tendsto (fun n => 𝒢.N (g n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => 𝒢.nonneg _) (fun n => (hgN n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hk0 : Tendsto (fun n => 𝒢.N (k n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => 𝒢.nonneg _) hkg hg0
  have hh0 : Tendsto (fun n => 𝒢.N (h n)) atTop (𝓝 0) := by
    have := hg0.const_mul 2; rw [mul_zero] at this
    exact squeeze_zero (fun n => 𝒢.nonneg _) hhg this
  have hψ0 : Tendsto (fun n => ‖ψ n‖) atTop (𝓝 0) := by
    have := hh0.const_mul (4 * 𝒢.C); rw [mul_zero] at this
    exact squeeze_zero (fun n => norm_nonneg _) hψh this
  obtain ⟨rK, hrK, hKK⟩ := 𝒢.exists_isCompact_le
  set ε₁ : ℝ := min rK (4 * 𝒢.C ^ 3)⁻¹ with hε₁_def
  have hε₁ : 0 < ε₁ := lt_min hrK (by positivity)
  have hε₁C : 𝒢.C * ε₁ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    calc 𝒢.C * ε₁ ≤ 𝒢.C * (4 * 𝒢.C ^ 3)⁻¹ := by gcongr; exact min_le_right _ _
      _ = (4 * 𝒢.C ^ 2)⁻¹ := by field_simp
  have hε₁4 : ε₁ ≤ (4 * 𝒢.C ^ 2)⁻¹ := le_trans (le_mul_of_one_le_left hε₁.le hC1) hε₁C
  have hε₁2 : ε₁ ≤ (2 * 𝒢.C ^ 2)⁻¹ := hε₁4.trans (inv_anti₀ (by positivity) (by nlinarith))
  set M : ℕ → ℕ := fun n => ⌊ε₁ / 𝒢.N (k n)⌋₊ with hM_def
  have hMtop : Tendsto M atTop atTop := by
    have h1 : Tendsto (fun n => 𝒢.N (k n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hk0, Eventually.of_forall hkpos⟩
    have h2 := (h1.inv_tendsto_nhdsGT_zero).const_mul_atTop hε₁
    refine tendsto_nat_floor_atTop.comp (h2.congr fun n => ?_)
    simp [div_eq_mul_inv]
  have hx : ∀ n, ∀ j ≤ M n, 𝒢.N (k n ^ j) ≤ ε₁ := fun n j hj => by
    have hfl := Nat.floor_le (div_nonneg hε₁.le (hkpos n).le : 0 ≤ ε₁ / 𝒢.N (k n))
    have hj' : (j : ℝ) ≤ M n := by exact_mod_cast hj
    calc 𝒢.N (k n ^ j) ≤ j * 𝒢.N (k n) := 𝒢.N_pow_le _ _
      _ ≤ (ε₁ / 𝒢.N (k n)) * 𝒢.N (k n) :=
          mul_le_mul_of_nonneg_right (hj'.trans hfl) (𝒢.nonneg _)
      _ = ε₁ := by field_simp [(hkpos n).ne']
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  obtain ⟨φ, hφlim, hφN⟩ := 𝒢.exists_ultralimit 𝒰 k M (hMtop.mono_left hU) hε₁2
    (𝒢.isCompact_setOf_le_of_le hKK (min_le_left _ _)) hx
  set Φ : LieAlg 𝒢 := ofOneParam φ with hΦ_def
  have hΦ : ‖Φ‖ ≤ 𝒢.C * ε₁ := norm_le_of_forall_abs fun t =>
    𝒢.N_le_of_isLip one_pos (fun s hs => hφN s (abs_le.1 hs)) t
  have hφ1 : Tendsto (fun n => k n ^ M n) (𝒰 : Filter ℕ) (𝓝 (φ 1)) := by
    have := hφlim 1 ⟨by norm_num, le_rfl⟩
    simpa only [one_mul, Int.floor_natCast, zpow_natCast] using this
  obtain ⟨δ, hδ, A, hA⟩ := 𝒢.dist_mul_add_le
  set A' := max A 0
  have hev1 : ∀ᶠ n in (𝒰 : Filter ℕ), 1 ≤ M n :=
    (hMtop.mono_left hU).eventually (eventually_ge_atTop 1)
  have hMr : Tendsto (fun n => 𝒢.C * ε₁ / (M n : ℝ)) (𝒰 : Filter ℕ) (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (hMtop.mono_left hU)).const_div_atTop _
  have hev2 : ∀ᶠ n in (𝒰 : Filter ℕ), ‖ψ n‖ < min (r / 2) δ :=
    (hψ0.mono_left hU).eventually (gt_mem_nhds (lt_min (half_pos hr) hδ))
  have hev3 : ∀ᶠ n in (𝒰 : Filter ℕ), 𝒢.C * ε₁ / (M n : ℝ) < min (r / 2) δ :=
    hMr.eventually (gt_mem_nhds (lt_min (half_pos hr) hδ))
  have hbr : Tendsto (fun n => 2 * 𝒢.C * 𝒢.d (k n ^ M n) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁))
      (𝒰 : Filter ℕ) (𝓝 (2 * 𝒢.C * 𝒢.d (φ 1) (φ 1) + A' * 0 * (𝒢.C * ε₁))) :=
    (((𝒢.continuous_d_left (φ 1)).continuousAt.tendsto.comp hφ1).const_mul _).add
      (((hh0.mono_left hU).const_mul A').mul_const _)
  simp only [𝒢.d_self, mul_zero, zero_mul, add_zero] at hbr
  have hev4 : ∀ᶠ n in (𝒰 : Filter ℕ),
      2 * 𝒢.C * 𝒢.d (k n ^ M n) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁) < ε₁ / 2 :=
    hbr.eventually (gt_mem_nhds (half_pos hε₁))
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  set m : ℕ := M n with hm_def
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hn1
  set Φm : LieAlg 𝒢 := (m : ℝ)⁻¹ • Φ with hΦm_def
  have hΦm : ‖Φm‖ ≤ 𝒢.C * ε₁ / m := by
    rw [hΦm_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div]
    gcongr
  set W : LieAlg 𝒢 := ψ n + Φm with hW_def
  have hWK : W ∈ K := by
    rw [hK_def, mem_closedBall_zero_iff]
    calc ‖W‖ ≤ ‖ψ n‖ + ‖Φm‖ := norm_add_le _ _
      _ ≤ r / 2 + r / 2 := by
          gcongr
          · exact hn2.le.trans (min_le_left _ _)
          · exact hΦm.trans (hn3.le.trans (min_le_left _ _))
      _ = r := by ring
  have hmin' := (isMinOn_iff.1 (hψmin n)) W hWK
  have hi : 𝒢.d (g n) (h n * e Φm) = 𝒢.d (k n) (e Φm) := by rw [hgk n, 𝒢.d_mul_left]
  have heΦm : e Φm = φ (m : ℝ)⁻¹ := by
    show φ ((m : ℝ)⁻¹ * 1) = _; rw [mul_one]
  have hNeΦm : 𝒢.N (e Φm) ≤ 𝒢.C * ε₁ / m := (N_apply_one_le Φm).trans hΦm
  have hpow : e Φm ^ m = φ 1 := by
    rw [heΦm, ← OneParam.map_natCast_mul, mul_inv_cancel₀ hm0.ne']
  have hkm : (m : ℝ) * 𝒢.N (k n) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have hfl := Nat.floor_le (div_nonneg hε₁.le (hkpos n).le : 0 ≤ ε₁ / 𝒢.N (k n))
    calc (m : ℝ) * 𝒢.N (k n) ≤ (ε₁ / 𝒢.N (k n)) * 𝒢.N (k n) :=
          mul_le_mul_of_nonneg_right hfl (𝒢.nonneg _)
      _ = ε₁ := by field_simp [(hkpos n).ne']
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hε₁4
  have hΦmm : (m : ℝ) * 𝒢.N (e Φm) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    calc (m : ℝ) * 𝒢.N (e Φm) ≤ m * (𝒢.C * ε₁ / m) := by gcongr
      _ = 𝒢.C * ε₁ := by field_simp
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hε₁C
  have h16 := 𝒢.mul_d_le_d_pow hkm hΦmm
  rw [hpow] at h16
  have h22 := hA (toOneParam (ψ n)) (toOneParam Φm) fun t ht =>
    ⟨(N_apply_le (ψ n) t).trans (by
        have : |t| ≤ 1 := abs_le.2 ht
        calc ‖ψ n‖ * |t| ≤ ‖ψ n‖ * 1 := by gcongr
          _ ≤ δ := by rw [mul_one]; exact hn2.le.trans (min_le_right _ _)),
     (N_apply_le Φm t).trans (by
        have : |t| ≤ 1 := abs_le.2 ht
        calc ‖Φm‖ * |t| ≤ ‖Φm‖ * 1 := by gcongr
          _ ≤ δ := by rw [mul_one]; exact hΦm.trans (hn3.le.trans (min_le_right _ _)))⟩
  change 𝒢.d (h n * e Φm) (e W) ≤ A * 𝒢.N (h n) * 𝒢.N (e Φm) at h22
  have h22' : 𝒢.d (h n * e Φm) (e W) ≤ A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := by
    refine h22.trans ?_
    have h0 := 𝒢.nonneg (h n)
    have h0' := 𝒢.nonneg (e Φm)
    have hA' : 0 ≤ A' * 𝒢.N (h n) := mul_nonneg (le_max_right _ _) h0
    calc A * 𝒢.N (h n) * 𝒢.N (e Φm) ≤ A' * 𝒢.N (h n) * 𝒢.N (e Φm) := by
          gcongr; exact le_max_left _ _
      _ ≤ A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := mul_le_mul_of_nonneg_left hNeΦm hA'
  have hupper : 𝒢.d (g n) (e W) < ε₁ / (2 * m) := by
    have t := 𝒢.d_triangle (g n) (h n * e Φm) (e W)
    rw [hi] at t
    have hd : 𝒢.d (k n) (e Φm) ≤ 2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) / m := by
      rw [le_div_iff₀ hm0]; linarith
    have : 𝒢.d (g n) (e W) ≤
        (2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁)) / m := by
      have e1 : (2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁)) / m =
          2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) / m + A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := by ring
      rw [e1]; linarith
    calc 𝒢.d (g n) (e W) ≤ _ := this
      _ < (ε₁ / 2) / m := by gcongr
      _ = ε₁ / (2 * m) := by ring
  have hlower : ε₁ / (2 * m) ≤ 𝒢.d (g n) (e (ψ n)) := by
    rw [← hkd n]
    have hlt : ε₁ / 𝒢.N (k n) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hn1
    rw [div_lt_iff₀ (hkpos n)] at hlt
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hkpos n]
  linarith
theorem image_closedBall_mem_nhds {r : ℝ} (hr : 0 < r) :
    (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 r ∈ 𝓝 (1 : G) := by
  have hC := 𝒢.C_pos
  refine Filter.mem_of_superset (image_closedBall_mem_nhds_aux (lt_min hr (by positivity))
    (min_le_right r (8 * 𝒢.C ^ 2)⁻¹)) ?_
  exact Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
theorem injOn_exp {r : ℝ} (hr : r ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    Set.InjOn (fun X : LieAlg 𝒢 => X 1) (Metric.closedBall 0 r) := by
  intro X hX Y hY hXY
  have hX' : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 hX).trans hr
  have hY' : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 hY).trans hr
  have := norm_sub_le_d hX' hY'
  simp only at hXY
  rw [hXY, 𝒢.d_self, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem exists_chart_radius : ∃ r₁ > 0, ∃ ρ₀ > 0, 2 * r₁ ≤ ρ₀ ∧ 2 * r₁ ≤ (8 * 𝒢.C ^ 2)⁻¹ ∧
    {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹ := by
  have hC := 𝒢.C_pos
  obtain ⟨ρ₀, hρ₀, hsub⟩ := 𝒢.small_subset _ (image_closedBall_mem_nhds (𝒢 := 𝒢)
    (by positivity : (0 : ℝ) < (8 * 𝒢.C ^ 2)⁻¹))
  refine ⟨min ρ₀ (8 * 𝒢.C ^ 2)⁻¹ / 2, by positivity, ρ₀, hρ₀, ?_, ?_, hsub⟩
  · linarith [min_le_left ρ₀ (8 * 𝒢.C ^ 2)⁻¹]
  · linarith [min_le_right ρ₀ (8 * 𝒢.C ^ 2)⁻¹]
theorem isOpen_image_exp {r₁ ρ₀ : ℝ} (h2ρ : 2 * r₁ ≤ ρ₀) (h2r : 2 * r₁ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hρ : {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹)
    {V : Set (LieAlg 𝒢)} (hV : V ⊆ Metric.ball 0 r₁) (hVo : IsOpen V) :
    IsOpen ((fun X : LieAlg 𝒢 => X 1) '' V) := by
  have hC := 𝒢.C_pos
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨X₀, hX₀V, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo X₀ hX₀V
  have hX₀ : ‖X₀‖ < r₁ := mem_ball_zero_iff.1 (hV hX₀V)
  have hr₁ : 0 < r₁ := lt_of_le_of_lt (norm_nonneg _) hX₀
  set σ : ℝ := min (ε / (8 * 𝒢.C)) (r₁ / 2) with hσ_def
  have hσ : 0 < σ := lt_min (by positivity) (half_pos hr₁)
  have hnb : (fun z => X₀ 1 * z) '' ((fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 σ) ∈
      𝓝 (X₀ 1) := by
    rw [← map_mul_left_nhds_one]
    exact image_mem_map (image_closedBall_mem_nhds hσ)
  refine Filter.mem_of_superset hnb ?_
  rintro _ ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
  have hZσ : ‖Z‖ ≤ σ := mem_closedBall_zero_iff.1 hZ
  have hNg : 𝒢.N (X₀ 1 * Z 1) < ρ₀ := by
    have h1 := 𝒢.mul_le (X₀ 1) (Z 1)
    have h2 := N_apply_one_le X₀
    have h3 := N_apply_one_le Z
    have h4 : σ ≤ r₁ / 2 := min_le_right _ _
    linarith
  obtain ⟨W, hW, hWg⟩ := hρ hNg
  refine ⟨W, hball ?_, hWg⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hW' : ‖W‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := mem_closedBall_zero_iff.1 hW
  have hX₀' : ‖X₀‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by linarith
  have := norm_sub_le_d hW' hX₀'
  simp only at hWg
  rw [hWg, 𝒢.d_mul_self] at this
  have h3 := N_apply_one_le Z
  have h5 : σ ≤ ε / (8 * 𝒢.C) := min_le_left _ _
  calc ‖W - X₀‖ ≤ 4 * 𝒢.C * 𝒢.N (Z 1) := this
    _ ≤ 4 * 𝒢.C * (ε / (8 * 𝒢.C)) := by gcongr; linarith
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε
variable (𝒢) in
def chartRadius : ℝ := Classical.choose (exists_chart_radius (𝒢 := 𝒢))
theorem chartRadius_spec : 0 < chartRadius 𝒢 ∧ ∃ ρ₀ > 0, 2 * chartRadius 𝒢 ≤ ρ₀ ∧
    2 * chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ ∧
    {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹ :=
  Classical.choose_spec (exists_chart_radius (𝒢 := 𝒢))
theorem chartRadius_pos : 0 < chartRadius 𝒢 := chartRadius_spec.1
theorem two_mul_chartRadius_le : 2 * chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ :=
  chartRadius_spec.2.choose_spec.2.2.1
theorem chartRadius_le : chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
  linarith [two_mul_chartRadius_le (𝒢 := 𝒢), chartRadius_pos (𝒢 := 𝒢)]
variable (𝒢) in
def expChart : OpenPartialHomeomorph (LieAlg 𝒢) G :=
  LocalExpStructure.chartOfInjOn (fun X : LieAlg 𝒢 => X 1) continuous_exp Metric.isOpen_ball
    ((injOn_exp chartRadius_le).mono Metric.ball_subset_closedBall)
    fun _ hV hVo => by
      obtain ⟨-, ρ₀, -, h2ρ, h2r, hρ⟩ := chartRadius_spec (𝒢 := 𝒢)
      exact isOpen_image_exp h2ρ h2r hρ hV hVo
@[simp] theorem coe_expChart : ⇑(expChart 𝒢) = fun X : LieAlg 𝒢 => X 1 := rfl
@[simp] theorem expChart_source : (expChart 𝒢).source = Metric.ball 0 (chartRadius 𝒢) := rfl
@[simp] theorem expChart_target :
    (expChart 𝒢).target = (fun X : LieAlg 𝒢 => X 1) '' Metric.ball 0 (chartRadius 𝒢) := rfl
theorem exp_c11 : ∃ δ > 0, ∃ K : ℝ, ∀ X Y : LieAlg 𝒢, ‖X‖ < δ → ‖Y‖ < δ →
    X 1 * Y 1 ∈ (expChart 𝒢).target ∧
      ‖(expChart 𝒢).symm (X 1 * Y 1) - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖ := by
  have hC := 𝒢.C_pos
  have hr₁ := chartRadius_pos (𝒢 := 𝒢)
  have hr₁8 := chartRadius_le (𝒢 := 𝒢)
  obtain ⟨δ₂₂, hδ₂₂, A, hA⟩ := 𝒢.dist_mul_add_le
  set A' := max A 0
  have htarget : (expChart 𝒢).target ∈ 𝓝 (1 : G) := by
    refine (expChart 𝒢).open_target.mem_nhds ?_
    exact ⟨0, Metric.mem_ball_self hr₁, rfl⟩
  obtain ⟨ρ₁, hρ₁, hsub⟩ := 𝒢.small_subset _ htarget
  set δ : ℝ := min (chartRadius 𝒢 / 2) (min (ρ₁ / 2) δ₂₂) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hr₁) (lt_min (half_pos hρ₁) hδ₂₂)
  have hδ1 : δ ≤ chartRadius 𝒢 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₂₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, 4 * 𝒢.C * A', fun X Y hX hY => ?_⟩
  have hmem : X 1 * Y 1 ∈ (expChart 𝒢).target := by
    refine hsub ?_
    show 𝒢.N (X 1 * Y 1) < ρ₁
    have := 𝒢.mul_le (X 1) (Y 1)
    linarith [N_apply_one_le X, N_apply_one_le Y]
  refine ⟨hmem, ?_⟩
  set W := (expChart 𝒢).symm (X 1 * Y 1) with hW_def
  have hWs : W ∈ (expChart 𝒢).source := (expChart 𝒢).map_target hmem
  have hWe : W 1 = X 1 * Y 1 := (expChart 𝒢).right_inv hmem
  have hW8 : ‖W‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ :=
    (mem_ball_zero_iff.1 hWs).le.trans hr₁8
  have hXY8 : ‖X + Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    have := norm_add_le X Y; linarith
  have hb := norm_sub_le_d hW8 hXY8
  rw [hWe] at hb
  have h22 := hA (toOneParam X) (toOneParam Y) fun t ht =>
    ⟨(N_apply_le X t).trans (by
        calc ‖X‖ * |t| ≤ ‖X‖ * 1 := by gcongr; exact abs_le.2 ht
          _ ≤ δ₂₂ := by linarith),
     (N_apply_le Y t).trans (by
        calc ‖Y‖ * |t| ≤ ‖Y‖ * 1 := by gcongr; exact abs_le.2 ht
          _ ≤ δ₂₂ := by linarith)⟩
  change 𝒢.d (X 1 * Y 1) ((X + Y) 1) ≤ A * 𝒢.N (X 1) * 𝒢.N (Y 1) at h22
  have h22' : 𝒢.d (X 1 * Y 1) ((X + Y) 1) ≤ A' * ‖X‖ * ‖Y‖ := by
    refine h22.trans ?_
    have h0 := 𝒢.nonneg (X 1)
    have h0' := 𝒢.nonneg (Y 1)
    calc A * 𝒢.N (X 1) * 𝒢.N (Y 1) ≤ A' * 𝒢.N (X 1) * 𝒢.N (Y 1) := by
          gcongr; exact le_max_left _ _
      _ ≤ A' * ‖X‖ * ‖Y‖ := by
          have hA' : 0 ≤ A' := le_max_right _ _
          gcongr
          · exact N_apply_one_le X
          · exact N_apply_one_le Y
  calc ‖W - (X + Y)‖ ≤ 4 * 𝒢.C * 𝒢.d (X 1 * Y 1) ((X + Y) 1) := hb
    _ ≤ 4 * 𝒢.C * (A' * ‖X‖ * ‖Y‖) := by gcongr
    _ = 4 * 𝒢.C * A' * ‖X‖ * ‖Y‖ := by ring
variable (𝒢) in
def localExpStructure : LocalExpStructure G (LieAlg 𝒢) where
  exp X := X 1
  continuous_exp := continuous_exp
  exp_add_smul X s t := by
    simp only [smul_apply, mul_one]
    exact LieAlg.map_add X s t
  chart := expChart 𝒢
  chart_coe := rfl
  zero_mem_source := Metric.mem_ball_self chartRadius_pos
  c11 := exp_c11
  conj g := ⟨LinearMap.toContinuousLinearMap (conj g), fun X => by
    simp [conj_apply]⟩
@[simp] theorem localExpStructure_exp (X : LieAlg 𝒢) : (localExpStructure 𝒢).exp X = X 1 := rfl
end LieAlg
namespace GleasonNorm
theorem exists_localExpStructure [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (𝒢 : GleasonNorm G) : ∃ d : ℕ, Nonempty (LocalExpStructure G (EuclideanSpace ℝ (Fin d))) :=
  ⟨Module.finrank ℝ (LieAlg 𝒢), ⟨(LieAlg.localExpStructure 𝒢).transport
    (ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm)⟩⟩
end GleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology
theorem analytic_mu {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : ℕ} (S : HSFormal.GY.LocalExpStructure G (EuclideanSpace ℝ (Fin n))) :
    AnalyticAt ℝ S.mu.uncurry (0,0) := by
  have pq : ∀ᶠ g in 𝓝 (1:G), S.exp (S.chart.symm g) = g := by
    filter_upwards [S.chart.open_target.mem_nhds S.one_mem_target] with g hg
    exact S.exp_symm hg
  have qp : ∀ᶠ v in 𝓝 0, S.chart.symm (S.exp v) = v := by
    filter_upwards [S.source_mem_nhds] with v hv
    exact S.symm_exp hv
  obtain ⟨ρ,hρ,_,hd⟩ := S.exists_hasFDerivAt_mu_zero
  apply analyticAt_product_of_logarithmic_derivative S.exp S.chart.symm S.exp_zero S.symm_one
    S.continuous_exp.continuousAt (S.chart.continuousAt_symm S.one_mem_target) pq qp S.exp_add_smul S.ad
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hρ] with x hx
  have d := hd x (mem_ball_zero_iff.mp hx)
  simpa only [HSFormal.GY.LocalExpStructure.mu, HSFormal.GY.LocalExpStructure.Gam, S.Gop_eq_dexp] using! d
theorem admits_of_noSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (h : HSFormal.NoSmallSubgroups G) :
    AdmitsLieGroupStructure G := by
  obtain ⟨w⟩ := HSFormal.GY.nonempty_weakGleasonNorm h
  obtain ⟨g⟩ := w.nonempty_gleasonNorm
  obtain ⟨n,⟨S⟩⟩ := g.exists_localExpStructure
  exact admits_of_analytic_mu S (analytic_mu S)
end AlmostConnected.Recognition
end
end
end
theorem sub_H1 : OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R1.H1 := by
  intro G _ _ _ _ _ hnotLie V hVo h1V
  obtain ⟨C, hCnhds, hCV, hCc⟩ := local_compact_nhds (hVo.mem_nhds h1V)
  have hsmall : ¬ (∀ K : Subgroup G, (K : Set G) ⊆ C → K = ⊥) := by
    intro hall
    exact hnotLie (AlmostConnected.Recognition.admits_of_noSmallSubgroups ⟨C, hCnhds, hall⟩)
  push Not at hsmall
  obtain ⟨K₀, hK₀C, hK₀ne⟩ := hsmall
  refine ⟨K₀.topologicalClosure, ?_, ?_, ?_⟩
  · intro hbot
    apply hK₀ne
    exact le_antisymm (hbot ▸ K₀.le_topologicalClosure) bot_le
  · have hclC : (K₀.topologicalClosure : Set G) ⊆ C := by
      rw [Subgroup.topologicalClosure_coe]
      exact closure_minimal hK₀C hCc.isClosed
    exact hCc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure K₀) hclC
  · have hclC : (K₀.topologicalClosure : Set G) ⊆ C := by
      rw [Subgroup.topologicalClosure_coe]
      exact closure_minimal hK₀C hCc.isClosed
    exact hclC.trans hCV
end
section
noncomputable section
namespace CompactPadic
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
section
variable {K : Type} [CommGroup K] [TopologicalSpace K]
private theorem detect {A : Type} [CStarAlgebra A] (U : K → A)
    (h1 : U 1 = 1) (hm : ∀ a b, U (a * b) = U a * U b)
    (hs : ∀ a, star (U a) = U a⁻¹) (B : A) (hB : star B = B)
    (hc : ∀ a, U a * B = B * U a) (ht : Continuous fun a => U a * B)
    (x : K) (hx : U x * B ≠ B) :
    ∃ χ : K →* Circle, Continuous χ ∧ χ x ≠ 1 := by
  let s := insert B (Set.range U)
  have comm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro a (rfl | ⟨a, rfl⟩) b (rfl | ⟨b, rfl⟩)
    · rfl
    · exact (hc b).symm
    · exact hc a
    · rw [← hm, ← hm, mul_comm]
  have stable : ∀ a ∈ s, star a ∈ s := by
    rintro a (rfl | ⟨a, rfl⟩)
    · rw [hB]; exact mem_insert _ _
    · rw [hs]; exact mem_insert_of_mem _ (mem_range_self _)
  let D := StarAlgebra.adjoin ℂ s
  have : IsMulCommutative D :=
    StarAlgebra.isMulCommutative_adjoin ℂ comm fun a ha b hb => comm a ha _ (stable b hb)
  let S := D.topologicalClosure
  have hS : IsClosed (S : Set A) := D.isClosed_topologicalClosure
  let _ : CommRing S := D.commRingTopologicalClosure
    (fun a b => IsMulCommutative.is_comm.comm a b)
  let _ : CommCStarAlgebra S := { }
  have sub (a : A) (ha : a ∈ s) : a ∈ S :=
    D.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ s ha)
  let u : K → S := fun a => ⟨U a, sub _ (mem_insert_of_mem _ (mem_range_self a))⟩
  let b : S := ⟨B, sub _ (mem_insert _ _)⟩
  have hne : WeakDual.gelfandTransform ℂ S (u x * b) ≠ WeakDual.gelfandTransform ℂ S b :=
    fun e => hx (congrArg Subtype.val ((gelfandTransform_isometry S).injective e))
  obtain ⟨φ, hφ⟩ := Function.ne_iff.mp (fun e => hne (DFunLike.coe_injective e))
  let L := WeakDual.CharacterSpace.toAlgHom φ
  change L (u x * b) ≠ L b at hφ
  rw [map_mul] at hφ
  have nz : L b ≠ 0 := by intro e; simp [e] at hφ
  have mul (a c : K) : u (a * c) = u a * u c := Subtype.ext (hm _ _)
  have one : u 1 = 1 := Subtype.ext h1
  have unit (a : K) : ‖L (u a)‖ = 1 := by
    have st : star (L (u a)) = L (u a⁻¹) := by
      have e := DFunLike.congr_fun (gelfandTransform_map_star (A := S) (u a)) φ
      change L (star (u a)) = star (L (u a)) at e
      rw [← e, show star (u a) = u a⁻¹ from Subtype.ext (hs a)]
    have h : L (u a) * conj (L (u a)) = 1 := by
      rw [show conj (L (u a)) = L (u a⁻¹) from st, ← map_mul, ← mul, mul_inv_cancel, one,
        map_one]
    rw [Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (L (u a))]
  let χ : K →* Circle :=
    { toFun := fun a => ⟨L (u a), by change L (u a) ∈ Metric.sphere _ _; simpa using unit a⟩
      map_one' := Subtype.ext (by change L (u 1) = 1; rw [one, map_one])
      map_mul' := fun a c => Subtype.ext (by
        change L (u (a * c)) = L (u a) * L (u c)
        rw [mul, map_mul]) }
  refine ⟨χ, ?_, fun e => hφ ?_⟩
  · have ct : Continuous (fun a => u a * b) := continuous_induced_rng.mpr ht
    have cl : Continuous (fun a => L (u a * b)) :=
      (WeakDual.CharacterSpace.toCLM φ).continuous.comp ct
    have ct' : Continuous (fun a => L (u a)) := by
      simpa only [map_mul, mul_div_cancel_right₀ _ nz] using cl.div_const (L b)
    exact ct'.subtype_mk _
  · have h : L (u x) = 1 := congrArg (fun z : Circle => (z : ℂ)) e
    rw [h, one_mul]
end
section
open InnerProductSpace ContinuousLinearMap
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
private theorem crk {X : Type} [TopologicalSpace X] {v w : X → E}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun a => rankOne ℂ (v a) (w a)) := by
  change Continuous (fun a => smulRightL ℂ E E (innerSL ℂ (w a)) (v a))
  exact ((smulRightL ℂ E E).continuous.comp ((innerSL ℂ).continuous.comp hw)).clm_apply hv
omit [CommGroup K] [IsTopologicalGroup K] in
private theorem cavg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure K) [IsFiniteMeasure μ] {f : K → K → F}
    (h : Continuous (fun z : K × K => f z.1 z.2)) :
    Continuous (fun a => ∫ t, f t a ∂μ) := by
  let b : C(K, C(K, F)) := ContinuousMap.curry ⟨_, h⟩
  have hb : Integrable b μ :=
    b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  convert (∫ t, b t ∂μ).continuous using 1
  funext a
  exact (ContinuousMap.integral_apply hb a).symm
private theorem orbit_character (μ : Measure K) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsMulLeftInvariant] (U : K → E →L[ℂ] E)
    (h1 : U 1 = 1) (hm : ∀ a b, U (a * b) = U a * U b)
    (hs : ∀ a, star (U a) = U a⁻¹)
    (v : E) (hv : Continuous fun a => U a v) (x : K) (hx : U x v ≠ v) :
    ∃ χ : K →* Circle, Continuous χ ∧ χ x ≠ 1 := by
  have mm (P Q : E →L[ℂ] E) (u : E) : (P * Q) u = P (Q u) := rfl
  have oo (u : E) : (1 : E →L[ℂ] E) u = u := rfl
  let R := fun t => rankOne ℂ (U t v) (U t v)
  have hR : Continuous R := crk hv hv
  have int : Integrable R μ :=
    hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B := ∫ t, R t ∂μ
  have app (w : E) : B w = ∫ t, R t w ∂μ := integral_apply int w
  have int' (w : E) : Integrable (fun t => R t w) μ :=
    (hR.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have starB : star B = B := by
    rw [star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_left ℂ
    intro z
    rw [adjoint_inner_right, app, app, ← integral_inner (int' w), ← inner_conj_symm,
      ← integral_inner (int' z), ← integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    rw [inner_conj_symm, ← adjoint_inner_right]
    simp [R]
  have cB (a : K) : U a * B = B * U a := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [mm, app]
    rw [← integral_comp_comm _ (int' w), ← integral_mul_left_eq_self
      (fun t => R t (U a w)) a]
    apply integral_congr_ae
    filter_upwards with t
    have un : ⟪U a (U t v), U a w⟫_ℂ = ⟪U t v, w⟫_ℂ := by
      rw [← adjoint_inner_right, ← star_eq_adjoint, hs, ← mm, ← hm, inv_mul_cancel,
        h1, oo]
    simp only [R, rankOne_apply, map_smul, hm, mm, un]
  have ct : Continuous fun a => U a * B := by
    have joint : Continuous (fun z : K × K => rankOne ℂ (U (z.2 * z.1) v) (U z.1 v)) :=
      crk (hv.comp (continuous_snd.mul continuous_fst)) (hv.comp continuous_fst)
    refine Continuous.congr (cavg μ (f := fun t a => rankOne ℂ (U (a*t) v) (U t v)) joint) ?_
    intro a
    symm
    let L := ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (U a)
    change L (∫ t, R t ∂μ) = _
    rw [← integral_comp_comm L int]
    apply integral_congr_ae
    filter_upwards with t
    apply ContinuousLinearMap.ext
    intro w
    change U a (R t w) = _
    simp only [R, rankOne_apply, map_smul, hm, mm]
  apply detect U h1 hm hs B starB cB ct x
  intro eq
  let w := star (U x) v - v
  have hn : ⟪v, w⟫_ℂ ≠ 0 := by
    intro h
    have h' : ⟪U x v, v⟫_ℂ = ⟪v, v⟫_ℂ := by
      simpa only [w, inner_sub_right, star_eq_adjoint, adjoint_inner_right, sub_eq_zero] using h
    have hu : ⟪U x v, U x v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← adjoint_inner_right, ← star_eq_adjoint, hs, ← mm, ← hm, inv_mul_cancel,
        h1, oo]
    have h'' : ⟪v, U x v⟫_ℂ = ⟪v, v⟫_ℂ := by rw [← inner_conj_symm, h', inner_conj_symm]
    apply hx
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      inner_sub_right, hu, h', h'', sub_self]
  have hz : ⟪w, B w⟫_ℂ = 0 := by
    change ⟪star (U x) v - v, B w⟫_ℂ = 0
    rw [inner_sub_left, star_eq_adjoint, adjoint_inner_left, ← mm, eq, sub_self]
  rw [app, ← integral_inner (int' w)] at hz
  have pos : 0 < ∫ t, ‖⟪U t v, w⟫_ℂ‖ ^ 2 ∂μ := by
    have c : Continuous fun t => ‖⟪U t v, w⟫_ℂ‖ ^ 2 := (hv.inner continuous_const).norm.pow 2
    apply integral_pos_of_integrable_nonneg_nonzero (x := 1) c
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun t => sq_nonneg _)
    simpa [h1] using hn
  have aux (t : K) : ⟪w, R t w⟫_ℂ = ((‖⟪U t v, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [R, rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm w (U t v), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [aux] at hz
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  exact pos.ne' hz
end
section
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]
private theorem separates {x : K} (hx : x ≠ 1) :
    ∃ χ : K →* Circle, Continuous χ ∧ χ x ≠ 1 := by
  let := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haar (G := K)
  let E := Lp ℂ 2 μ
  let V : K → E →ₗᵢ[ℂ] E := fun a =>
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ a)
  let U : K → E →L[ℂ] E := fun a => (V a).toContinuousLinearMap
  have hm (a b : K) : U (a * b) = U a * U b := by
    apply ContinuousLinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (a*b)) f =
      Lp.compMeasurePreserving _ (measurePreserving_mul_left μ a)
        (Lp.compMeasurePreserving _ (measurePreserving_mul_left μ b) f)
    rw [← Lp.compMeasurePreserving_comp_apply, mul_comm a b]
    simp only [Function.comp_def, mul_assoc]
  have h1 : U 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ 1) f = f
    simp only [one_mul]
    exact Lp.compMeasurePreserving_id_apply f
  have hs (a : K) : star (U a) = U a⁻¹ := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h : U a (U a⁻¹ f) = f := by
      change (U a * U a⁻¹) f = f
      rw [← hm, mul_inv_cancel, h1]
      rfl
    exact (congrArg (fun z => ⟪U a g, z⟫_ℂ) h.symm).trans ((V a).inner_map_map g (U a⁻¹ f))
  obtain ⟨f, hx0, h11, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := (1 : K)))
    (Set.disjoint_singleton.mpr hx)
  let F : C(K, ℂ) := ⟨fun t => f t, by fun_prop⟩
  let J := ContinuousMap.toLp (α := K) (E := ℂ) 2 μ ℂ
  let shift : C(K, C(K, ℂ)) :=
    ContinuousMap.curry ⟨fun z => F (z.1 * z.2), by fun_prop⟩
  have act (a : K) : U a (J F) = J (shift a) := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (J F) (measurePreserving_mul_left μ a)).trans
      (((measurePreserving_mul_left μ a).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ F)).trans
        (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (shift a)).symm)
  apply orbit_character μ U h1 hm hs (J F) _ x
  · rw [act]
    intro h
    have e := DFunLike.congr_fun (ContinuousMap.toLp_injective μ h) 1
    change (f (x * 1) : ℂ) = f 1 at e
    have a : f x = 0 := hx0 (mem_singleton _)
    have b : f 1 = 1 := h11 (mem_singleton _)
    simp [a, b] at e
  · simp_rw [act]
    exact J.continuous.comp shift.continuous
end
section
open scoped Pointwise
set_option maxHeartbeats 800000 in
private theorem dense_tests {X I : Type} [TopologicalSpace X] [CompactSpace X]
    [CommGroup I] (F : I → C(X, ℂ))
    (h1 : F 1 = 1) (hm : ∀ a b, F (a*b) = F a * F b)
    (hs : ∀ a, star (F a) = F a⁻¹)
    (hsep : ∀ x y, x ≠ y → ∃ a, F a x ≠ F a y)
    (L R : C(X, ℂ) →L[ℂ] ℂ) (h : ∀ a, L (F a) = R (F a)) :
    ∀ f, L f = R f := by
  let S : Submonoid C(X, ℂ) :=
    { carrier := range F
      one_mem' := ⟨1, h1⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a*b, hm _ _⟩ }
  have st : star (S : Set C(X, ℂ)) ⊆ (S : Set C(X, ℂ)) := by
    intro f hf
    obtain ⟨a, ha⟩ : ∃ a, F a = star f := hf
    exact ⟨a⁻¹, by rw [← hs, ha, star_star]⟩
  let A := StarAlgebra.adjoin ℂ (S : Set C(X, ℂ))
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := hsep x y hxy
    exact ⟨F a, ⟨F a, StarAlgebra.subset_adjoin ℂ _ (show F a ∈ S from ⟨a, rfl⟩), rfl⟩, ha⟩
  have sub : (A : Set C(X, ℂ)) ⊆ {f | L f = R f} := by
    intro f hf
    change f ∈ A.toSubalgebra.toSubmodule at hf
    dsimp only [A] at hf
    rw [StarAlgebra.adjoin_eq_span, union_eq_self_of_subset_right st, Submonoid.closure_eq] at hf
    change L f = R f
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨a, rfl⟩ := hf; exact h a
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  intro f
  refine closure_minimal sub (isClosed_eq L.continuous R.continuous) (show f ∈ closure (A : Set C(X, ℂ)) from ?_)
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
  trivial
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]
private abbrev Dual (K : Type) [CommGroup K] [TopologicalSpace K] := K →ₜ* Circle
private theorem dual_ext {x y : K} (h : ∀ χ : Dual K, χ x = χ y) : x = y := by
  by_contra hxy
  obtain ⟨χ, hc, hn⟩ := separates (div_ne_one.mpr hxy)
  apply hn
  rw [map_div, div_eq_one]
  exact h ⟨χ, hc⟩
omit [CommGroup K] [IsTopologicalGroup K] [T2Space K] in
private theorem intmap [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] :
    ∃ L : C(K, ℂ) →L[ℂ] ℂ, ∀ f, L f = ∫ x, f x ∂μ := by
  let J := ContinuousMap.toLp (α := K) (E := ℂ) 1 μ ℂ
  refine ⟨(L1.integralCLM' ℂ).comp J, fun f => ?_⟩
  change L1.integralCLM' ℂ (J f) = _
  rw [← L1.integral_eq']
  exact (L1.integral_eq_integral (J f)).trans
    (integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 1) μ f))
private theorem realize (u : Dual K →* Circle) :
    ∃ x : K, ∀ χ : Dual K, χ x = u χ := by
  by_contra hn
  let F (χ : Dual K) : C(K ⊕ K, ℂ) :=
    ⟨Sum.elim (fun x => (χ x : ℂ)) (fun y => (u χ : ℂ) * (χ y : ℂ)),
      continuous_sum_dom.mpr ⟨χ.continuous.subtype_val,
        continuous_const.mul χ.continuous.subtype_val⟩⟩
  have h1 : F 1 = 1 := by apply ContinuousMap.ext; rintro (x | y) <;> simp [F]
  have hm (a b : Dual K) : F (a*b) = F a * F b := by
    apply ContinuousMap.ext
    rintro (x | y) <;> simp [F]
    ring
  have hs (a : Dual K) : star (F a) = F a⁻¹ := by
    apply ContinuousMap.ext
    rintro (x | y)
    · change conj (a x : ℂ) = (((a x)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_inv_eq_conj]
    · change conj ((u a : ℂ) * (a y : ℂ)) = (u a⁻¹ : ℂ) * (((a y)⁻¹ : Circle) : ℂ)
      rw [map_inv, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, map_mul]
  have hcross (x y : K) : ∃ a, F a (.inl x) ≠ F a (.inr y) := by
    by_contra! e
    apply hn
    refine ⟨x / y, fun χ => ?_⟩
    rw [map_div, div_eq_iff_eq_mul]
    apply Circle.coe_injective
    rw [Circle.coe_mul]
    exact e χ
  have hsep : ∀ x y, x ≠ y → ∃ a, F a x ≠ F a y := by
    rintro (x | x) (y | y) h
    · by_contra! e
      exact h (congrArg Sum.inl (dual_ext fun χ => Circle.coe_injective (e χ)))
    · exact hcross x y
    · obtain ⟨a, ha⟩ := hcross y x
      exact ⟨a, Ne.symm ha⟩
    · by_contra! e
      apply h
      apply congrArg Sum.inr
      apply dual_ext
      intro χ
      apply mul_left_cancel (a := u χ)
      apply Circle.coe_injective
      rw [Circle.coe_mul, Circle.coe_mul]
      exact e χ
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haar (G := K)
  obtain ⟨J, hJ⟩ := intmap μ
  let l : C(K, K ⊕ K) := ⟨Sum.inl, continuous_inl⟩
  let r : C(K, K ⊕ K) := ⟨Sum.inr, continuous_inr⟩
  have eq : ∀ f : C(K ⊕ K, ℂ), J (f.comp l) = J (f.comp r) := by
    apply dense_tests F h1 hm hs hsep (J.comp (ContinuousMap.compCLM ℂ ℂ l))
      (J.comp (ContinuousMap.compCLM ℂ ℂ r))
    intro χ
    change J ((F χ).comp l) = J ((F χ).comp r)
    rw [hJ, hJ]
    change (∫ x, (χ x : ℂ) ∂μ) = ∫ x, (u χ : ℂ) * (χ x : ℂ) ∂μ
    rw [integral_const_mul]
    by_cases hc : χ = 1
    · simp [hc]
    obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
      by_contra! e
      exact hc (ContinuousMonoidHom.ext e)
    have e := integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) a
    simp only [map_mul, Circle.coe_mul, integral_const_mul] at e
    have hne : (χ a : ℂ) ≠ 1 := fun h => ha (Circle.coe_injective h)
    have hz : (∫ x, (χ x : ℂ) ∂μ) = 0 :=
      (mul_eq_zero.mp (by rw [sub_mul, e, one_mul, sub_self] :
        ((χ a : ℂ) - 1) * (∫ x, (χ x : ℂ) ∂μ) = 0)).resolve_left (sub_ne_zero.mpr hne)
    rw [hz, mul_zero]
  let f : C(K ⊕ K, ℂ) := ⟨Sum.elim (fun _ => 0) (fun _ => 1),
    continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩⟩
  have e := eq f
  rw [hJ, hJ] at e
  change (∫ _ : K, (0 : ℂ) ∂μ) = ∫ _ : K, (1 : ℂ) ∂μ at e
  have p : 0 < μ.real univ := ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top _ _)
  simp at e
  exact p.ne (by simpa using congrArg Complex.re e)
end
private abbrev Tor := AddCircle (1 : ℚ)
private def phaseR : Tor →+ AddCircle (1 : ℝ) := by
  let j : ℚ →+ AddCircle (1 : ℝ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom
  apply QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) j
  intro q h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [← hn]
  change j (n • (1 : ℚ)) = 0
  rw [map_zsmul]
  have e : j 1 = 0 := by
    change ((↑(1 : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0
    simp
  rw [e, smul_zero]
private def phase (q : Tor) := AddCircle.toCircle (phaseR q)
private theorem phase_ne {q : Tor} (hq : q ≠ 0) : phase q ≠ 1 := by
  intro e
  have h := AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    (show (phaseR q).toCircle = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) by
      rw [AddCircle.toCircle_zero]; exact e)
  apply hq
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  change ((r : ℝ) : AddCircle (1 : ℝ)) = 0 at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  change (r : AddCircle (1 : ℚ)) = 0
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn ⊢
  exact_mod_cast hn
section
variable (p : ℕ) [Fact p.Prime]
private abbrev PQuot := ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup
private abbrev projectP : ℚ_[p] →+ PQuot p := QuotientAddGroup.mk' _
private theorem smallP {r : ℚ_[p]} : projectP p r = 0 ↔ ‖r‖ ≤ 1 :=
  QuotientAddGroup.eq_zero_iff r
private def scale (z : ℤ_[p]) : Tor →+ PQuot p := by
  let j : ℚ →+ PQuot p := (projectP p).comp
    ((AddMonoidHom.mulLeft (z : ℚ_[p])).comp (Rat.castHom ℚ_[p]).toAddMonoidHom)
  apply QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) j
  intro q h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [← hn]
  change j (n • (1 : ℚ)) = 0
  rw [map_zsmul]
  have e : j 1 = 0 := by
    change projectP p ((z : ℚ_[p]) * ((1 : ℚ) : ℚ_[p])) = 0
    rw [Rat.cast_one, mul_one, smallP]
    exact z.property
  rw [e, smul_zero]
private theorem scale_coe (z : ℤ_[p]) (r : ℚ) :
    scale p z (r : Tor) = projectP p ((z : ℚ_[p]) * (r : ℚ_[p])) := rfl
private theorem scale_add (z w : ℤ_[p]) (q : Tor) :
    scale p (z+w) q = scale p z q + scale p w q := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  simp only [QuotientAddGroup.mk'_apply, scale_coe, PadicInt.coe_add, add_mul, map_add]
private theorem scale_cont (q : Tor) (f : PQuot p → Circle) :
    Continuous (fun z => f (scale p z q)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  change Continuous (fun z : ℤ_[p] => f (projectP p ((z : ℚ_[p]) * (r : ℚ_[p]))))
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : Continuous fun w : ℤ_[p] => (w : ℚ_[p]) * (r : ℚ_[p]) :=
    PadicInt.isOpenEmbedding_coe.continuous.mul continuous_const
  apply continuousAt_const.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt (x := z) (Metric.ball_mem_nhds _ zero_lt_one)] with w hw
  change dist ((w : ℚ_[p]) * (r : ℚ_[p])) ((z : ℚ_[p]) * (r : ℚ_[p])) < 1 at hw
  rw [dist_eq_norm] at hw
  exact congrArg f (sub_eq_zero.mp (by rw [← map_sub, smallP]; exact hw.le))
end
private theorem find_scale {q : Tor} (hq : q ≠ 0) :
    ∃ (p : ℕ) (_ : Fact p.Prime), scale p 1 q ≠ 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) q
  have hden : r.den ≠ 1 := by
    intro h
    apply hq
    change (r : AddCircle (1 : ℚ)) = 0
    apply (AddCircle.coe_eq_zero_iff _).mpr
    refine ⟨r.num, ?_⟩
    simpa [h] using (Rat.mul_den_eq_num r).symm
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hden
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ‹Fact p.Prime›, ?_⟩
  intro e
  change projectP p ((↑(1 : ℤ_[p]) : ℚ_[p]) * (r : ℚ_[p])) = 0 at e
  rw [PadicInt.coe_one, one_mul, smallP] at e
  have unit := (PadicInt.isUnit_den r e).map (PadicInt.toZMod (p := p))
  rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hpr] at unit
  exact not_isUnit_zero unit
section
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]
omit [IsTopologicalGroup K] [CompactSpace K] in
private theorem faithful {p : ℕ} [hp : Fact p.Prime] (f : ℤ_[p] → K)
    (h : ∀ a b, f (a + b) = f a * f b) (ct : Continuous f)
    (hinf : ¬ IsOfFinOrder (f 1)) : Function.Injective f := by
  have h0 : f 0 = 1 := by simpa using (h 0 0).symm
  have nat (z : ℤ_[p]) (n : ℕ) : f (n * z) = f z ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih, pow_succ]
  intro a b eq
  by_contra ne
  let z := a - b
  have hn : z ≠ 0 := sub_ne_zero.mpr ne
  have hz : f z = 1 := by
    have e := h z b
    rw [show z + b = a by simp [z], eq] at e
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)
  have allz (t : ℤ_[p]) : f (t*z) = 1 := by
    apply PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => f (t*z) = 1) t
    · exact isClosed_eq (ct.comp (continuous_id.mul continuous_const)) continuous_const
    · intro n
      rw [nat, hz, one_pow]
  apply hinf
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨p ^ z.valuation, pow_pos hp.out.pos _, ?_⟩
  have e : (↑(PadicInt.unitCoeff hn)⁻¹ : ℤ_[p]) * z = (p : ℤ_[p]) ^ z.valuation := by
    calc
      _ = (↑(PadicInt.unitCoeff hn)⁻¹ : ℤ_[p]) *
          ((PadicInt.unitCoeff hn : ℤ_[p]) * (p : ℤ_[p]) ^ z.valuation) :=
        congrArg _ (PadicInt.unitCoeff_spec hn)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [← nat, mul_one, Nat.cast_pow, ← e, allz]
private theorem embed (x : K) (hx : x ≠ 1)
    (ht : ∀ y : K, y ≠ 1 → ¬ IsOfFinOrder y) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : ℤ_[p] → K),
      (∀ a b, f (a + b) = f a * f b) ∧ Continuous f ∧ Function.Injective f := by
  obtain ⟨χ, hc, hn⟩ := separates hx
  let a : Dual K := ⟨χ, hc⟩
  have ha : Additive.ofMul a ≠ 0 := by
    intro h
    have he : a = 1 := congrArg Additive.toMul h
    exact hn (DFunLike.congr_fun he x)
  obtain ⟨d, hd⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  obtain ⟨p, hp, hscale⟩ := find_scale hd
  obtain ⟨e, he⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hscale
  let φ (z : ℤ_[p]) (b : Dual K) := phase (e (scale p z (d (Additive.ofMul b))))
  let ψ (z : ℤ_[p]) : Dual K →* Circle :=
    { toFun := φ z
      map_one' := by
        change phase (e (scale p z (d 0))) = 1
        simp [phase]
      map_mul' := by
        intro b c
        change phase (e (scale p z (d (Additive.ofMul b + Additive.ofMul c)))) = _
        simp only [map_add, phase, AddCircle.toCircle_add]
        rfl }
  choose f hf using fun z => realize (ψ z)
  have eq (z : ℤ_[p]) (b : Dual K) : b (f z) = φ z b := hf z b
  have add (z w : ℤ_[p]) : f (z+w) = f z * f w := by
    apply dual_ext
    intro b
    rw [map_mul, eq, eq, eq]
    simp only [φ, phase, scale_add, map_add, AddCircle.toCircle_add]
  have ct : Continuous f := by
    let ι := fun y : K => fun b : Dual K => b y
    have ci : Continuous ι := continuous_pi fun b => b.continuous
    have inj : Function.Injective ι := fun _ _ h => dual_ext (congrFun h)
    apply (ci.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro b
    change Continuous (fun z => b (f z))
    simp_rw [eq]
    exact scale_cont p (d (Additive.ofMul b)) (fun y => phase (e y))
  refine ⟨p, hp, f, add, ct, faithful f add ct (ht _ ?_)⟩
  intro h
  have h' := eq 1 a
  rw [h, map_one] at h'
  exact phase_ne he h'.symm
end
end CompactPadic
end
theorem sub_H2 : OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R1.H2 := by
  intro G _ _ _ _ x hx hc ht
  let H := Subgroup.zpowers x
  let K := H.topologicalClosure
  let _ : CommGroup K := H.commGroupTopologicalClosure (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact Subtype.ext (by change x ^ m * x ^ n = x ^ n * x ^ m; rw [← zpow_add, ← zpow_add, add_comm]))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let y : K := ⟨x, H.le_topologicalClosure (Subgroup.mem_zpowers x)⟩
  have hy : y ≠ 1 := fun h => hx (congrArg Subtype.val h)
  have inf (z : K) (hz : z ≠ 1) : ¬ IsOfFinOrder z := by
    intro h
    apply ht z z.property (fun e => hz (Subtype.ext e))
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val he⟩
  obtain ⟨p, hp, f, hadd, hcont, hinj⟩ := CompactPadic.embed y hy inf
  exact ⟨p, hp, fun a => (f a : G), fun a b => congrArg Subtype.val (hadd a b),
    continuous_subtype_val.comp hcont, Subtype.val_injective.comp hinj⟩
end
theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1.H1 :=
  OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R1.main sub_H1 sub_H2
