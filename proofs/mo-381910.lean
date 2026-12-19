import OMAStatements.S_mo_381910

open Set Filter MeasureTheory Real
open scoped Topology ContDiff

namespace OMA.S_mo_381910

section

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def liftMap (f : E → F) (h : Continuous f) (u : C(K,E)) : C(K,F) :=
  ⟨fun t => f (u t),h.comp u.continuous⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma lift_cont (f : E → F) (h : Continuous f) :
    Continuous (liftMap f h (K := K)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(K,E) × K => f (z.1 z.2))
  fun_prop

noncomputable def act (K E F : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous₂ (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    { toFun := fun L =>
        { toFun := fun u => ⟨fun t => L t (u t),by fun_prop⟩
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    1 (by
      intro L u
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      exact (L t).le_of_opNorm_le ((L.norm_coe_le_norm t)) (u t) |>.trans
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (norm_nonneg _)))

lemma act_eval (L : C(K,E →L[ℝ] F)) (u : C(K,E)) (t : K) :
    act K E F L u t = L t (u t) := rfl

end

section

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def fixed (K E : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] C(K,E) :=
  { toFun := fun x => ContinuousMap.const _ x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_fst }

lemma fixed_le (x : E) : ‖fixed K E x‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl

omit [NormedSpace ℝ F] in
lemma lift_uniform (u : C(K,E)) (f : E → F) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ t : K, ∀ z ∈ Metric.ball (u t) δ, ‖f z - f (u t)‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff (a := u)).mp
    (lift_cont f hf (K := K)).continuousAt ε hε
  refine ⟨δ,hδ,fun t z hz => ?_⟩
  let v := u + fixed K E (z-u t)
  have he : v t = z := by
    change u t + (z-u t) = z
    abel
  have hd : dist v u < δ := by
    rw [dist_eq_norm,show v-u = fixed K E (z-u t) by unfold v; abel]
    apply (fixed_le _).trans_lt
    rw [← dist_eq_norm]
    exact hz
  have hs := h hd
  rw [dist_eq_norm] at hs
  have hh := ((liftMap f hf v-liftMap f hf u).norm_coe_le_norm t).trans hs.le
  change ‖f (v t) - f (u t)‖ ≤ ε at hh
  rwa [he] at hh

lemma lift_deriv (f : E → F) (hf : Differentiable ℝ f)
    (hc : Continuous (fderiv ℝ f)) (u : C(K,E)) :
    HasFDerivAt (liftMap f hf.continuous) (act K E F (liftMap (fderiv ℝ f) hc u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := lift_uniform u _ hc hε
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have ht : v t ∈ Metric.ball (u t) δ := by
    rw [Metric.mem_ball,dist_eq_norm]
    rw [Metric.mem_ball,dist_eq_norm] at hv
    exact ((v-u).norm_coe_le_norm t).trans_lt hv
  let L := fderiv ℝ f (u t)
  have hl := (convex_ball (u t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => f z - L z) (f' := fun z => fderiv ℝ f z - L)
    (fun z _ => ((hf z).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt)
    (h t) (Metric.mem_ball_self hδ) ht
  change ‖f (v t)-f (u t)-L (v t-u t)‖ ≤ ε*‖v-u‖
  rw [map_sub,show f (v t)-f (u t)-(L (v t)-L (u t)) =
    f (v t)-L (v t)-(f (u t)-L (u t)) by abel]
  exact hl.trans (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm t) hε.le)

end

section

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma lift_smooth (k : ℕ) (f : E → F) (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (liftMap f hf.continuous (K := K)) := by
  induction k generalizing F with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact lift_cont _ _
  | succ k ih =>
    have hf' : ContDiff ℝ (k:ℕ∞ω) (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hd : Differentiable ℝ f := hf.differentiable (by simp)
    have hh := lift_deriv (K := K) f hd hf'.continuous
    have he : fderiv ℝ (liftMap f hf.continuous (K := K)) =
        (act K E F) ∘ liftMap (fderiv ℝ f) hf'.continuous := funext fun u => (hh u).fderiv
    simp only [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (hh u).differentiableAt,by simp,?_⟩
    rw [he]
    exact (act K E F).contDiff.comp (ih _ hf')

noncomputable def pair (K E F : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    E × C(K,F) →L[ℝ] C(K,E × F) :=
  { toFun := fun p => (ContinuousMap.const _ p.1).prodMk p.2
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (E × C(K,F)) × K => (z.1.1,z.1.2 z.2))
      fun_prop }

lemma pair_eval (p : E × C(K,F)) (t : K) : pair K E F p t = (p.1,p.2 t) := rfl

end

section

abbrev UnitTime := Icc (0:ℝ) 1
abbrev Curve (E : Type) [TopologicalSpace E] := C(UnitTime,E)
abbrev Parameter (V E : Type) := ℝ × V × E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def extendCurve (u : Curve E) (s : ℝ) := u (projIcc 0 1 zero_le_one s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma extend_cont (u : Curve E) : Continuous (extendCurve u) :=
  u.continuous.comp continuous_projIcc

noncomputable def primitive (u : Curve E) : Curve E :=
  ⟨fun s => ∫ t in (0:ℝ)..(s:ℝ), extendCurve u t,by
    have hc : Continuous (fun x : ℝ => ∫ t in (0:ℝ)..x, extendCurve u t) :=
      continuous_iff_continuousAt.mpr fun x =>
        (intervalIntegral.integral_hasDerivAt_right ((extend_cont u).intervalIntegrable _ _)
          (extend_cont u).stronglyMeasurable.stronglyMeasurableAtFilter
          (extend_cont u).continuousAt).continuousAt
    exact hc.comp continuous_subtype_val⟩

noncomputable def integrate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Curve E →L[ℝ] Curve E :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := by
        intro u v
        ext s
        exact intervalIntegral.integral_add ((extend_cont u).intervalIntegrable _ _)
          ((extend_cont v).intervalIntegrable _ _)
      map_smul' := by
        intro r u
        ext s
        exact intervalIntegral.integral_smul r (extendCurve u) }
    1 (by
      intro u
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro t
      change ‖∫ x in (0:ℝ)..(t:ℝ), extendCurve u x‖ ≤ ‖u‖
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
        (fun _ _ => u.norm_coe_le_norm _)).trans
      rw [sub_zero,abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg _) t.property.2)

lemma integrate_eval (u : Curve E) (s : UnitTime) :
    integrate E u s = ∫ t in (0:ℝ)..(s:ℝ), extendCurve u t := rfl

end

section

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k : ℕ} {b : V × E → E} {g : ℝ → V × E → E}

noncomputable def equation (b : V × E → E) (hb : Continuous b)
    (z : Parameter V E × Curve E) :=
  z.2 - fixed UnitTime E z.1.2.2 -
    z.1.1 • integrate E (liftMap b hb (pair UnitTime V E (z.1.2.1,z.2)))

lemma equation_smooth (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (equation b hb.continuous) := by
  have hf := lift_smooth (K := UnitTime) k b hb
  unfold equation
  fun_prop

lemma path_invertible (hk : 1 ≤ k) (hb : ContDiff ℝ k b) (z : V × E) (u : Curve E) :
    (fderiv ℝ (equation b hb.continuous) ((0,z),u) ∘L
      ContinuousLinearMap.inr ℝ (Parameter V E) (Curve E)).IsInvertible := by
  have h := (equation_smooth hb).differentiable
    (show (k:ℕ∞ω) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hk)) ((0,z),u)
  have hd := h.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (0,z) u)
  have he : (equation b hb.continuous) ∘ (fun v : Curve E => (((0:ℝ),z),v)) =
      fun v => v - fixed UnitTime E z.2 := by
    ext v
    simp [equation]
  rw [he] at hd
  have hid := (hasFDerivAt_id (𝕜 := ℝ) u).sub_const (fixed UnitTime E z.2)
  have heq := hd.unique hid
  rw [heq]
  exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩

end

section

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k : ℕ} {b : V × E → E} {g : ℝ → V × E → E}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] in
lemma Flow.time_cont (hg : Flow b g) (z : V × E) : Continuous (fun t => g t z) :=
  continuous_iff_continuousAt.mpr fun t => (hg.2.2 z t).continuousAt

noncomputable def Flow.trace (hg : Flow b g) (p : Parameter V E) : Curve E :=
  ⟨fun s => g (p.1 * (s:ℝ)) p.2,(hg.time_cont _).comp
    (continuous_const.mul continuous_subtype_val)⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] in
lemma Flow.time_deriv (hg : Flow b g) (p : Parameter V E) (s : ℝ) :
    HasDerivAt (fun r => g (p.1 * r) p.2)
      (p.1 • b (p.2.1,g (p.1 * s) p.2)) s := by
  have h := (hg.2.2 p.2 (p.1*s)).scomp s ((hasDerivAt_id' s).const_mul p.1)
  rwa [mul_one] at h

lemma Flow.eq (hg : Flow b g) (hb : Continuous b) (p : Parameter V E) :
    equation b hb (p,hg.trace p) = 0 := by
  let v := liftMap b hb (pair UnitTime V E (p.2.1,hg.trace p))
  ext s
  change g (p.1*s) p.2 - p.2.2 - p.1 • integrate E v s = 0
  rw [sub_eq_zero,integrate_eval,← intervalIntegral.integral_smul]
  have hc : Continuous (fun r : ℝ => p.1 • extendCurve v r) :=
    continuous_const.smul (extend_cont v)
  have he : ∀ r ∈ uIcc (0:ℝ) (s:ℝ),
      HasDerivAt (fun r => g (p.1*r) p.2) (p.1 • extendCurve v r) r := by
    rw [uIcc_of_le s.property.1]
    intro r hr
    rw [extendCurve,projIcc_of_mem zero_le_one (show r ∈ UnitTime from
      ⟨hr.1,hr.2.trans s.property.2⟩)]
    exact hg.time_deriv p r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he (hc.intervalIntegrable _ _),
    mul_zero,hg.1]

end

section

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {b : V × E → E} {g : ℝ → V × E → E}

lemma short_path {f f' : ℝ → E} (hd : ∀ t, HasDerivAt f (f' t) t)
    {x : E} {r : ℝ} (hr : 0 < r) (hi : dist (f 0) x < r/2)
    (h : ∀ t, dist (f t) x < r → ‖f' t‖ ≤ r/2) :
    ∀ t ∈ UnitTime, dist (f t) x < r := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  let A := {t : ℝ | r ≤ dist (f t) x}
  have ha : IsClosed A := isClosed_le continuous_const (hc.dist continuous_const)
  intro t ht
  by_contra! he
  obtain ⟨s,h₁,h₂⟩ := (isCompact_Icc.inter_right ha).exists_isLeast
    (show (UnitTime ∩ A).Nonempty from ⟨t,ht,he⟩)
  have hb (u : ℝ) (hu : u ∈ Ico 0 s) : ‖f' u‖ ≤ r/2 := by
    apply h
    exact lt_of_not_ge fun hu' => hu.2.not_ge
      (h₂ (show u ∈ UnitTime ∩ A from ⟨⟨hu.1,hu.2.le.trans h₁.1.2⟩,hu'⟩))
  have hl := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (hd u).hasDerivWithinAt) hb s ⟨h₁.1.1,le_rfl⟩
  rw [← dist_eq_norm,sub_zero] at hl
  have hh := mul_le_of_le_one_right (show 0 ≤ r/2 by linarith) h₁.1.2
  linarith [show r ≤ dist (f s) x from h₁.2,dist_triangle (f s) (f 0) x]

omit [NormedSpace ℝ V] in
lemma Flow.trace_cont (hg : Flow b g) (hb : Continuous b) (z : V × E) :
    ContinuousAt hg.trace (0,z) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff (a := z)).mp hb.continuousAt 1 zero_lt_one
  let r := min δ (ε/2)
  have hr : 0 < r := lt_min hδ (by positivity)
  let B := ‖b z‖+1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min (r/2) (r/2/B),by positivity,?_⟩
  intro p hp
  rw [Prod.dist_eq,Prod.dist_eq] at hp
  simp only [lt_min_iff,max_lt_iff,Real.dist_eq,sub_zero] at hp
  have hs : ∀ t ∈ UnitTime, dist (g (p.1*t) p.2) z.2 < r := by
    refine short_path (hg.time_deriv p) hr ?_ ?_
    · rw [mul_zero,hg.1]
      exact hp.1.2.2
    intro t ht
    have hd : dist (p.2.1,g (p.1*t) p.2) z < δ := by
      rw [Prod.dist_eq]
      exact (max_lt (by linarith [hp.1.2.1]) ht).trans_le (min_le_left _ _)
    have hu : ‖b (p.2.1,g (p.1*t) p.2)‖ ≤ B := by
      have he := h hd
      rw [dist_eq_norm] at he
      unfold B
      linarith [norm_le_norm_sub_add (b (p.2.1,g (p.1*t) p.2)) (b z)]
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ((lt_div_iff₀ hB).mp hp.2.1).le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ hr.le).mpr ?_) ?_
  · intro s
    change ‖g (p.1*(s:ℝ)) p.2 - g (0*s) z‖ ≤ r
    rw [zero_mul,hg.1,← dist_eq_norm]
    exact (hs _ s.property).le
  exact (min_le_right _ _).trans_lt (by linarith)

end

section

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k : ℕ} {b : V × E → E} {g : ℝ → V × E → E}
variable [CompleteSpace V]

lemma Flow.path_smooth (hg : Flow b g) (hk : 1 ≤ k) (hb : ContDiff ℝ k b) (z : V × E) :
    ContDiffAt ℝ k hg.trace (0,z) := by
  have hs := (equation_smooth hb).contDiffAt (x := ((0,z),hg.trace (0,z)))
  have hn : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hi := path_invertible hk hb z (hg.trace (0,z))
  have hj := hs.contDiffAt_implicitFunction hn hi
  have h : ContinuousAt (fun p => (p,hg.trace p)) (0,z) :=
    continuousAt_id.prodMk (hg.trace_cont hb.continuous z)
  have he := h.tendsto.eventually (hs.eventually_apply_eq_iff_implicitFunction hn hi)
  apply hj.congr_of_eventuallyEq
  filter_upwards [he] with p hp
  exact (hp.mp ((hg.eq hb.continuous p).trans (hg.eq hb.continuous (0,z)).symm)).symm

lemma Flow.near_zero (hg : Flow b g) (hk : 1 ≤ k) (hb : ContDiff ℝ k b) (z : V × E) :
    ContDiffAt ℝ k (Function.uncurry g) (0,z) := by
  let e : Curve E →L[ℝ] E := ContinuousMap.evalCLM ℝ (⟨1,zero_le_one,le_rfl⟩ : UnitTime)
  have he : e ∘ hg.trace = Function.uncurry g := by
    ext p
    change g (p.1*1) p.2 = _
    rw [mul_one]
    rfl
  rw [← he]
  exact e.contDiff.contDiffAt.comp _ (hg.path_smooth hk hb z)

lemma Flow.around (hg : Flow b g) (hk : 1 ≤ k) (hb : ContDiff ℝ k b) (z : V × E) :
    ∀ᶠ p : Parameter V E in 𝓝 ((0:ℝ),z), ContDiffAt ℝ k (g p.1) p.2 := by
  have hn : (k : ℕ∞ω) ≠ ∞ := by simp
  filter_upwards [(hg.near_zero hk hb z).eventually hn] with p hp
  have ht : ContDiffAt ℝ k (fun z : V × E => (p.1,z)) p.2 := by fun_prop
  exact hp.comp (f := fun z : V × E => (p.1,z)) (g := Function.uncurry g) p.2 ht

end

section

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k : ℕ} {b : V × E → E} {g : ℝ → V × E → E}

omit [CompleteSpace E] in
lemma Flow.advance (hg : Flow b g) {z : V × E} {t s : ℝ} (ht : ContDiffAt ℝ k (g t) z)
    (hs : ContDiffAt ℝ k (g (s-t)) (z.1,g t z)) : ContDiffAt ℝ k (g s) z := by
  have he : g s = g (s-t) ∘ (fun w : V × E => (w.1,g t w)) := by
    ext w
    exact (congrArg (fun r => g r w) (sub_add_cancel s t).symm).trans (hg.2.1 _ _ w)
  rw [he]
  exact hs.comp z (contDiffAt_fst.prodMk ht)

variable [CompleteSpace V]

lemma Flow.local_iff (hg : Flow b g) (hk : 1 ≤ k) (hb : ContDiff ℝ k b)
    (z : V × E) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ContDiffAt ℝ k (g t) z ↔ ContDiffAt ℝ k (g s) z := by
  have h₁ : Tendsto (fun s : ℝ => (s-t,(z.1,g t z))) (𝓝 t) (𝓝 (0,z.1,g t z)) := by
    simpa only [sub_self] using
      (show ContinuousAt (fun s : ℝ => (s-t,(z.1,g t z))) t by fun_prop).tendsto
  have h₂ : Tendsto (fun s : ℝ => (t-s,(z.1,g s z))) (𝓝 t) (𝓝 (0,z.1,g t z)) := by
    have hc := hg.time_cont z
    have he : ContinuousAt (fun s : ℝ => (t-s,(z.1,g s z))) t :=
      (continuousAt_const.sub continuousAt_id).prodMk
        (continuousAt_const.prodMk hc.continuousAt)
    simpa only [sub_self] using he.tendsto
  have h := hg.around hk hb (z.1,g t z)
  filter_upwards [h₁.eventually h,h₂.eventually h] with s hs ht
  exact ⟨fun he => hg.advance he hs,fun he => hg.advance he ht⟩

lemma Flow.smooth (hg : Flow b g) (hk : 1 ≤ k) (hb : ContDiff ℝ k b) (t : ℝ) :
    ContDiff ℝ k (g t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let A := {s | ContDiffAt ℝ k (g s) z}
  have h₁ : IsOpen A := isOpen_iff_mem_nhds.mpr fun s hs =>
    (hg.local_iff hk hb z s).mono fun _ he => he.mp hs
  have h₂ : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun s hs =>
    (hg.local_iff hk hb z s).mono fun _ he h => hs (he.mpr h)
  have hc : IsClopen A := ⟨isOpen_compl_iff.mp h₂,h₁⟩
  have h₀ : (0:ℝ) ∈ A := by
    change ContDiffAt ℝ k (g 0) z
    rw [show g 0 = Prod.snd from funext hg.1]
    exact contDiffAt_snd
  exact show t ∈ A by rw [hc.eq_univ ⟨_,h₀⟩]; trivial

end

section

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {b : V × E → E} {g : ℝ → V × E → E}

lemma spatial_jet {j : ℕ} (hj : j ≤ k) (hb : ContDiff ℝ k b) (p : V) (x : E) :
    iteratedFDeriv ℝ j (fun y => b (p,y)) x =
      (iteratedFDeriv ℝ j b (p,x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ V E) := by
  let L := ContinuousLinearMap.inr ℝ V E
  let z := (p,(0:E))
  have ht : ContDiff ℝ k (fun w => b (z+w)) := hb.comp (contDiff_const.add contDiff_id)
  have he := L.iteratedFDeriv_comp_right ht x (show (j:ℕ∞ω) ≤ k by exact_mod_cast hj)
  rw [iteratedFDeriv_comp_add_left] at he
  have eq : (fun w => b (z+w)) ∘ L = fun y => b (p,y) := by
    ext y
    simp [z,L]
  rw [eq,show z+L x = (p,x) by simp [z,L]] at he
  exact he

lemma spatial_cont {j : ℕ} (hj : j ≤ k) (hb : ContDiff ℝ k b) :
    Continuous (fun z : V × E => iteratedFDeriv ℝ j (fun y => b (z.1,y)) z.2) := by
  simp_rw [spatial_jet hj hb]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := E)
    (fun _ : Fin j => ContinuousLinearMap.inr ℝ V E)).continuous.comp
    (hb.continuous_iteratedFDeriv (by exact_mod_cast hj))

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
lemma uniform_parameter {A : Type} [NormedAddCommGroup A] (f : V × E → A)
    (hf : Continuous f) {K : Set E} (hK : IsCompact K) (p : V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ‖f (q,x) - f (p,x)‖ < ε := by
  let := isCompact_iff_compactSpace.mp hK
  let F : V → C(K,A) := fun v => ⟨fun x => f (v,x),by fun_prop⟩
  have hc : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : V × K => f (z.1,z.2))
    fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F p) hε)]
    with q hq
  intro x hx
  have hd : dist (F q) (F p) < ε := hq
  rw [dist_eq_norm] at hd
  exact ((F q-F p).norm_coe_le_norm ⟨x,hx⟩).trans_lt hd

lemma spatial_uniform (hb : ContDiff ℝ k b) (K : Set E) (hK : IsCompact K) (p : V)
    (ε : ℝ) (hε : 0 < ε) : ∃ δ > (0:ℝ), ∀ q : V, ‖q-p‖ < δ → ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => b (q,y)) x - iteratedFDeriv ℝ j (fun y => b (p,y)) x‖ < ε := by
  have he : ∀ᶠ q in 𝓝 p, ∀ j ∈ Iic k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => b (q,y)) x - iteratedFDeriv ℝ j (fun y => b (p,y)) x‖ < ε :=
    (eventually_all_finite (finite_Iic k)).mpr
      (fun j hj => uniform_parameter _ (spatial_cont hj hb) hK p hε)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨δ,hδ,fun q hq => hs (show q ∈ Metric.ball p δ by rwa [Metric.mem_ball,dist_eq_norm])⟩

end

section

variable {u : ℝ → ℝ}

lemma rise_periodic (hp : Function.Periodic u (2*π)) (a t : ℝ) :
    Function.Periodic (rise a u t) (2*π) := by
  intro x
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show x + 2*π + a*s = (x + a*s) + 2*π by ring]
  exact hp _

lemma rise_add (hc : Continuous u) (a x s t : ℝ) :
    rise a u (s+t) x = rise a u t x + rise a u s (x+a*t) := by
  let f := fun r => u (x+a*r)
  have hf : Continuous f := by unfold f; fun_prop
  have he : rise a u s (x+a*t) = ∫ r in t..s+t, f r := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := s) f t
    rw [zero_add] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro r _
    change u _ = u (x+a*(r+t))
    congr 1
    ring
  rw [he]
  exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

lemma shear (a : ℝ) (u : ℝ → ℝ) (hc : Continuous u) :
    Flow (fun z : Unit × (ℝ × ℝ) => (a,u z.2.1))
      (fun t z => (z.2.1+a*t,z.2.2+rise a u t z.2.1)) := by
  refine ⟨fun z => by simp [rise],?_,?_⟩
  · intro t s z
    dsimp only
    rw [rise_add hc]
    ext <;> ring
  intro z t
  have hf : Continuous (fun r => u (z.2.1+a*r)) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have ht := (((hasDerivAt_id' t).const_mul a).const_add z.2.1)
  rw [mul_one] at ht
  exact ht.prodMk (hd.const_add z.2.2)

lemma still (u : ℝ → ℝ) : rise 0 u 1 = u := by
  ext x
  simp [rise,intervalIntegral.integral_const]

lemma flat (a : ℝ) : rise a 0 1 = 0 := by ext x; simp [rise]

end

section

noncomputable def wave (k n : ℕ) (r x : ℝ) :=
  r/(n:ℝ)^k * cos ((n:ℝ)*x - k*π/2)

lemma wave_periodic (k n : ℕ) (r : ℝ) : Function.Periodic (wave k n r) (2*π) := by
  intro x
  unfold wave
  rw [show (n:ℝ)*(x+2*π) - k*π/2 = (n*x-k*π/2) + n*(2*π) by ring,cos_add_nat_mul_two_pi]

lemma wave_jet (k n : ℕ) (r : ℝ) (j : ℕ) :
    iteratedDeriv j (wave k n r) =
      fun x => r/(n:ℝ)^k * n^j * cos (n*x - k*π/2 + j*π/2) := by
  induction j with
  | zero => ext x; simp [wave]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    ext x
    have hd := (((((hasDerivAt_id' x).const_mul (n:ℝ)).sub_const (k*π/2)).add_const
      (j*π/2)).cos.const_mul (r/(n:ℝ)^k * n^j))
    rw [hd.deriv,Nat.cast_succ,pow_succ,show n*x - k*π/2 + (j+1:ℝ)*π/2 =
      (n*x - k*π/2 + j*π/2) + π/2 by ring,cos_add_pi_div_two]
    ring

lemma wave_small (k n : ℕ) {a r : ℝ} (hr : 0 < r) (ha : |a| ≤ r) (hn : 0 < n) :
    Small k r a (wave k n r) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨ha,wave_periodic _ _ _,by unfold wave; fun_prop,fun j hj x => ?_⟩
  rw [wave_jet,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r/(n:ℝ)^k * n^j)]
  apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hj)
    (by positivity : 0 ≤ r/(n:ℝ)^k)).trans (le_of_eq (div_mul_cancel₀ _ (by positivity)))

lemma wave_at_zero (k n : ℕ) (r : ℝ) (hn : 0 < n) :
    observe k 0 (wave k n r) = r := by
  rw [observe,still,wave_jet]
  simp [div_mul_cancel₀ r (show (n:ℝ)^k ≠ 0 by positivity)]

lemma jets_zero (k : ℕ) : iteratedDeriv k (0 : ℝ → ℝ) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih]; simp

end

section

lemma full_turn (q : ℝ) : (∫ t in (0:ℝ)..1, cos (q+2*π*t)) = 0 := by
  have h (t : ℝ) : HasDerivAt (fun s => sin (q+2*π*s)/(2*π)) (cos (q+2*π*t)) t := by
    convert! (((hasDerivAt_id' t).const_mul (2*π)).const_add q).sin.div_const (2*π) using 1
    have hπ := pi_pos
    field_simp
  have hc : Continuous (fun t => cos (q+2*π*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable _ _)]
  simp

lemma wave_killed (k n : ℕ) (r : ℝ) (hn : 0 < n) :
    observe k (2*π/n) (wave k n r) = 0 := by
  have he : rise (2*π/n) (wave k n r) 1 = 0 := by
    ext x
    unfold rise wave
    have eq (s : ℝ) : n*(x+2*π/n*s) - k*π/2 = (n*x-k*π/2)+2*π*s := by
      field_simp
      ring
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,full_turn,mul_zero]
    rfl
  rw [observe,he,jets_zero]
  rfl

lemma oscillation (k : ℕ) (r : ℝ) (hr : 0 < r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ a ∈ Ioo (0:ℝ) δ, ∃ u,
      Small k r a u ∧ |observe k a u - observe k 0 u| ≥ r := by
  have hm := lt_min hr hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (2*π/min r δ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hp : 0 < n := Nat.cast_pos.mp hn'
  have h : 2*π/n < min r δ := by
    rw [div_lt_iff₀ hn',mul_comm (min r δ)]
    exact (div_lt_iff₀ hm).mp hn
  obtain ⟨har,had⟩ := lt_min_iff.mp h
  refine ⟨_,⟨by positivity,had⟩,_,wave_small k n hr (by rw [abs_of_pos (by positivity)]; exact har.le) hp,?_⟩
  rw [wave_killed _ _ _ hp,wave_at_zero _ _ _ hp]
  simp [abs_of_pos hr]

lemma no_linear (k : ℕ) : ¬ FirstOrder k := by
  rintro ⟨L,hL,h⟩
  obtain ⟨δ,hδ,hd⟩ := h (1/4) (by norm_num)
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have hl := hd r ⟨hr,by unfold r; linarith⟩
  obtain ⟨a,_,u,hu,he⟩ := oscillation k r hr 1 zero_lt_one
  have h₁ := abs_le.mp (hl a u hu)
  have h₂ := abs_le.mp (hl 0 u ⟨by simp [hr.le],hu.2⟩)
  have hz : Small k r a 0 := by
    refine ⟨hu.1,fun _ => rfl,contDiff_const,fun j _ x => ?_⟩
    rw [jets_zero]
    simpa using hr.le
  have h₃ := abs_le.mp (hl a 0 hz)
  rw [observe,flat,jets_zero] at h₃
  change -(1/4*r) ≤ 0 - L a 0 ∧ 0 - L a 0 ≤ 1/4*r at h₃
  rw [hL] at h₁
  rcases le_abs.mp he with h | h <;> linarith

end

end OMA.S_mo_381910

open OMA.S_mo_381910

theorem OMA.solution : type_of% @OMA.S_mo_381910.main := by
  intro k hk
  refine ⟨?_,fun a u hc hp => ⟨shear a u hc,rise_periodic hp a⟩,
    oscillation k,no_linear k⟩
  intro V E _ _ _ _ _ _ b g hb hg t
  have h := hg.smooth hk hb t
  exact ⟨h,spatial_uniform h⟩
