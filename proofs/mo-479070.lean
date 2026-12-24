import OMAStatements.S_mo_479070

open OMA.S_mo_479070
open scoped ContDiff
open Set Filter Topology

/-! Two notions which do not occur in `main`; they are used only for the extra results on diagrams. -/

namespace OMA.S_mo_479070

/-- Orientability: there is a continuous family of alternating two-forms along the surface whose
restriction to every tangent plane is nonzero. -/
def EmbeddedCobordism.Orientable (S : EmbeddedCobordism) : Prop :=
  ∃ om : E → E [⋀^Fin 2]→L[ℝ] ℝ, ContinuousOn om S.carrier ∧
    ∀ x ∈ S.carrier, ∃ a ∈ S.tangent x, ∃ b ∈ S.tangent x, om x ![a, b] ≠ 0

/-- The framing is inherited from a diagram: for some plane `P = e^⊥ ⊂ ℝ³` the framing sits in
`P × ℝ` and the projection of the surface along `e` to `P × [0,1]` (the diagram) is an immersion, i.e.
`e` is nowhere tangent. The framing vector is orthogonal to the surface and to `e`, hence it is
normal to the projected surface in `P × ℝ`. -/
def FramedCobordism.IsDiagramFramed (A : FramedCobordism) : Prop :=
  ∃ e : R3, e ≠ 0 ∧ ∀ x ∈ A.surface.carrier,
    inner ℝ e (A.framing.field x).1 = 0 ∧ ((e, 0) : E) ∉ A.surface.tangent x

end OMA.S_mo_479070

namespace OMA.Aux

abbrev I01 : Type := Icc (0:ℝ) 1

section Superposition
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- pointwise application of a family of operators -/
noncomputable def opB {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(I01, G →L[ℝ] F) →L[ℝ] C(I01, G) →L[ℝ] C(I01, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(I01, G →L[ℝ] F)) (h : C(I01, G)) =>
        (⟨fun s => A s (h s), by fun_prop⟩ : C(I01, F)))
      (by intro a b c; ext s; simp) (by intro a b c; ext s; simp)
      (by intro a b c; ext s; simp) (by intro a b c; ext s; simp)) 1
    (by
      intro A h
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk, one_mul]
      exact (A s).le_opNorm_of_le (h.norm_coe_le_norm s) |>.trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm s) (norm_nonneg _)))

theorem opB_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : C(I01, G →L[ℝ] F)) (h : C(I01, G)) (s : I01) : opB A h s = A s (h s) := rfl

noncomputable def spos {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : G → F)
    (hg : Continuous g) (α : C(I01, G)) : C(I01, F) := ⟨fun s => g (α s), by fun_prop⟩

theorem spos_hasFDerivAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : G → F)
    (hg : ContDiff ℝ 1 g) (α : C(I01, G)) :
    HasFDerivAt (spos g hg.continuous)
      (opB (spos (fderiv ℝ g) (hg.continuous_fderiv one_ne_zero) α)) α := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hK : IsCompact (range α) := isCompact_range α.continuous
  have hu := hK.uniformContinuousAt_of_continuousAt (fderiv ℝ g)
    (fun a _ => (hg.continuous_fderiv one_ne_zero).continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδ2⟩ := Metric.mem_uniformity_dist.1 hu
  filter_upwards [Metric.ball_mem_nhds α hδ] with β hβ
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro s
  have hs : ‖β s - α s‖ ≤ ‖β - α‖ := (β - α).norm_coe_le_norm s
  have hd : ‖β - α‖ < δ := by simpa [dist_eq_norm] using hβ
  have key := (convex_ball (α s) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g)
    (f' := fun x => fderiv ℝ g x) (φ := fderiv ℝ g (α s)) (C := ε) (x := α s) (y := β s)
    (fun x _ => ((hg.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => by
      have := @hδ2 (α s) x (by rw [dist_comm]; exact hx) (mem_range_self s)
      rw [← dist_eq_norm, dist_comm]; exact le_of_lt this)
    (Metric.mem_ball_self hδ) (by rw [Metric.mem_ball, dist_eq_norm]; exact hs.trans_lt hd)
  exact key.trans (mul_le_mul_of_nonneg_left hs hε.le)

theorem spos_contDiff (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : G → F)
    (hg : ContDiff ℝ ∞ g), ContDiff ℝ n (spos g hg.continuous) := by
  induction n with
  | zero =>
    intro F _ _ g hg
    have : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun α =>
      (spos_hasFDerivAt g this α).continuousAt)
  | succ n ih =>
    intro F _ _ g hg
    have h1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun α => (spos_hasFDerivAt g h1 α).differentiableAt, by simp, ?_⟩
    have : fderiv ℝ (spos g hg.continuous) = fun α => opB (spos (fderiv ℝ g) hg'.continuous α) :=
      funext fun α => (spos_hasFDerivAt g h1 α).fderiv
    rw [this]
    exact (ContinuousLinearMap.contDiff (E := C(I01, G →L[ℝ] F))
      (F := C(I01, G) →L[ℝ] C(I01, F)) opB).comp (ih (fderiv ℝ g) hg')

variable [CompleteSpace G]

noncomputable def intOp : C(I01, G) →L[ℝ] C(I01, G) :=
  LinearMap.mkContinuous
    { toFun := fun α => ⟨fun s => ∫ τ in (0:ℝ)..s, α (projIcc 0 1 zero_le_one τ), by
        have hc : Continuous fun τ : ℝ => α (projIcc 0 1 zero_le_one τ) :=
          α.continuous.comp continuous_projIcc
        exact (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := by
        intro α β; ext s
        have h : ∀ γ : C(I01, G), Continuous fun τ : ℝ => γ (projIcc 0 1 zero_le_one τ) :=
          fun γ => γ.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add ((h α).intervalIntegrable _ _)
          ((h β).intervalIntegrable _ _)
      map_smul' := by
        intro c α; ext s
        exact intervalIntegral.integral_smul c _ } 1
    (by
      intro α
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := s)
        (f := fun τ : ℝ => α (projIcc 0 1 zero_le_one τ)) (C := ‖α‖)
        (fun τ _ => α.norm_coe_le_norm _)
      refine this.trans ?_
      rw [sub_zero, abs_of_nonneg s.2.1, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) s.2.2)

omit [CompleteSpace G] in
theorem intOp_apply (α : C(I01, G)) (s : I01) :
    intOp α s = ∫ τ in (0:ℝ)..s, α (projIcc 0 1 zero_le_one τ) := rfl

/-- smoothness of a flow with bounded velocity near time zero -/
theorem flow_smooth_near_zero {V : G → G} (hV : ContDiff ℝ ∞ V) {L : ℝ} (hL : ∀ x, ‖V x‖ ≤ L)
    {φ : ℝ → G → G} (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x t, HasDerivAt (fun t => φ t x) (V (φ t x)) t)
    (n : ℕ) (y : G) : ContDiffAt ℝ n (fun p : ℝ × G => φ p.1 p.2) (0, y) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL y)
  -- the constant embedding
  let cst : G →L[ℝ] C(I01, G) := ContinuousLinearMap.const ℝ I01
  let f : (ℝ × G) × C(I01, G) → C(I01, G) :=
    fun p => p.2 - cst p.1.2 - p.1.1 • intOp (spos V hV.continuous p.2)
  have hf : ContDiff ℝ (n+1 : ℕ) f := by
    have := (spos_contDiff (n+1) V hV)
    have h2 : ContDiff ℝ (n+1 : ℕ) fun p : (ℝ × G) × C(I01, G) =>
      intOp (spos V hV.continuous p.2) := intOp.contDiff.comp (this.comp contDiff_snd)
    exact (contDiff_snd.sub (cst.contDiff.comp (contDiff_snd.comp contDiff_fst))).sub
      ((contDiff_fst.comp contDiff_fst).smul h2)
  let u : (ℝ × G) × C(I01, G) := ((0, y), cst y)
  have hne : ((n+1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfu : HasFDerivAt f (fderiv ℝ f u) u := (hf.differentiable hne u).hasFDerivAt
  have hinr : fderiv ℝ f u ∘L .inr ℝ (ℝ × G) C(I01, G) = ContinuousLinearMap.id ℝ _ := by
    have h1 : HasFDerivAt (fun α => f ((0, y), α))
        (fderiv ℝ f u ∘L .inr ℝ (ℝ × G) C(I01, G)) (cst y) :=
      HasFDerivAt.comp (cst y) (g := f) hfu (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0, y) (cst y))
    have h2 : HasFDerivAt (fun α => f ((0, y), α)) (ContinuousLinearMap.id ℝ _) (cst y) := by
      have : (fun α => f ((0, y), α)) = fun α => α - cst y := by
        funext α; simp [f]
      rw [this]; exact (hasFDerivAt_id _).sub_const _
    exact h1.unique h2
  have hinv : (fderiv ℝ f u ∘L .inr ℝ (ℝ × G) C(I01, G)).IsInvertible := by
    rw [hinr]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hψ := (hf.contDiffAt (x := u)).contDiffAt_implicitFunction hne hinv
  have hiff := (hf.contDiffAt (x := u)).eventually_apply_eq_iff_implicitFunction hne hinv
  set ψ := (hf.contDiffAt (x := u)).implicitFunction hne hinv
  have hc : ∀ x, Continuous fun t => φ t x := fun x =>
    continuous_iff_continuousAt.2 fun t => (hφ x t).continuousAt
  let crv : ℝ × G → C(I01, G) := fun p => ⟨fun s => φ (p.1 * s) p.2, by
    exact (hc p.2).comp (by fun_prop)⟩
  have hbd : ∀ x t, ‖φ t x - x‖ ≤ L * |t| := by
    intro x t
    have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun t => φ t x) (f' := fun t => V (φ t x)) (C := L) (x := 0) (y := t)
      (fun s _ => (hφ x s).hasDerivWithinAt) (fun s _ => hL _) (mem_univ _) (mem_univ _)
    simpa [h0] using this
  have hcrv : Tendsto (fun p => (p, crv p)) (𝓝 ((0 : ℝ), y)) (𝓝 u) := by
    refine tendsto_id.prodMk_nhds ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun p : ℝ × G => L * |p.1| + ‖p.2 - y‖) (𝓝 ((0:ℝ), y)) (𝓝 0) := by
      have : Continuous fun p : ℝ × G => L * |p.1| + ‖p.2 - y‖ := by fun_prop
      simpa using this.tendsto ((0:ℝ), y)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hlim
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro s
    have e1 : (crv p - cst y) s = (φ (p.1 * s) p.2 - p.2) + (p.2 - y) := by
      simp [crv, cst]
    rw [e1]
    have h5 : L * |p.1 * s| ≤ L * |p.1| := by
      rw [abs_mul, abs_of_nonneg s.2.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) s.2.2) hL0
    linarith [norm_add_le (φ (p.1 * s) p.2 - p.2) (p.2 - y), hbd p.2 (p.1 * s)]
  have hsolves : ∀ p, f (p, crv p) = f u := by
    intro p
    have hu0 : f u = 0 := by simp [f, u]
    rw [hu0]
    ext s
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ => φ (p.1 * τ) p.2) (p.1 • V (φ (p.1 * τ) p.2)) τ := by
      intro τ
      have h1 : HasDerivAt (fun τ : ℝ => p.1 * τ) p.1 τ := by
        simpa using (hasDerivAt_id τ).const_mul p.1
      exact (hφ p.2 (p.1 * τ)).scomp τ h1
    have hcV : Continuous fun τ : ℝ => p.1 • V (φ (p.1 * τ) p.2) :=
      ((hV.continuous.comp ((hc p.2).comp (continuous_const.mul continuous_id)))).const_smul p.1
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := s)
      (fun τ _ => hd τ) (hcV.intervalIntegrable _ _)
    have h3 : p.1 • ∫ τ in (0:ℝ)..s, V (φ (p.1 * (projIcc 0 1 zero_le_one τ : I01)) p.2)
        = φ (p.1 * s) p.2 - φ (p.1 * 0) p.2 := by
      rw [← hint, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le s.2.1] at hτ
      have : ((projIcc 0 1 zero_le_one τ : I01) : ℝ) = τ := by
        rw [projIcc_of_mem zero_le_one ⟨hτ.1, hτ.2.trans s.2.2⟩]
      simp only [this]
    change φ (p.1 * s) p.2 - p.2 - p.1 • ∫ τ in (0:ℝ)..s,
      V (φ (p.1 * (projIcc 0 1 zero_le_one τ : I01)) p.2) = 0
    rw [h3, mul_zero, h0]; simp
  have heq : ∀ᶠ p in 𝓝 ((0 : ℝ), y), ψ p = crv p := by
    filter_upwards [hcrv.eventually hiff] with p hp
    exact hp.1 (hsolves p)
  have hfin : ContDiffAt ℝ (n+1 : ℕ) (fun p => (ContinuousMap.evalCLM ℝ (1 : I01)) (ψ p)) ((0:ℝ), y) :=
    ((ContinuousMap.evalCLM ℝ (1 : I01) : C(I01, G) →L[ℝ] G).contDiff.contDiffAt
      (x := ψ ((0:ℝ), y))).comp ((0:ℝ), y) hψ
  refine (hfin.of_le (by exact_mod_cast Nat.le_succ n)).congr_of_eventuallyEq ?_
  filter_upwards [heq] with p hp
  rw [hp]; simp [crv]

end Superposition


section Flow
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem exists_global_curve {V : G → G} {L K : NNReal} (hL : ∀ x, ‖V x‖ ≤ L)
    (hK : LipschitzWith K V) (x : G) :
    ∃ α : ℝ → G, α 0 = x ∧ ∀ t, HasDerivAt α (V (α t)) t := by
  have key : ∀ n : ℕ, ∃ α : ℝ → G, α 0 = x ∧
      ∀ t ∈ Ioo (-(n+1:ℝ)) (n+1), HasDerivAt α (V (α t)) t := by
    intro n
    have hn : (0:ℝ) < n + 1 := by positivity
    have hP : IsPicardLindelof (fun _ : ℝ => V)
        (⟨0, by constructor <;> linarith⟩ : Icc (-(n+1:ℝ)) (n+1)) x (L * (n+1)) 0 L K := by
      refine IsPicardLindelof.of_time_independent (fun y _ => hL y) hK.lipschitzOnWith ?_
      simp
    obtain ⟨α, h0, hα⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hα using key
  have huniq : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Ioo (-(m+1:ℝ)) (m+1), α m t = α n t := by
    intro m n hmn t ht
    have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := K)
      (t₀ := 0) (a := -(m+1:ℝ)) (b := m+1)
      (fun t _ => hK.lipschitzOnWith) ⟨neg_lt_zero.2 (by positivity), by positivity⟩
      (fun t ht => ⟨hα m t ht, trivial⟩)
      (fun t ht => ⟨hα n t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩)
      ((h0 m).trans (h0 n).symm) ht
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simp [h0], fun t => ?_⟩
  set N := ⌈|t|⌉₊ + 1
  have hNt : |t| + 1 ≤ N := by
    have := Nat.le_ceil |t|
    simp only [N]; push_cast; linarith
  have hev : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α N := by
    have : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with s hs
    have h1 : ⌈|s|⌉₊ ≤ N := Nat.ceil_le.2 (by linarith)
    have h2 := Nat.le_ceil |s|
    exact huniq _ _ h1 s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have ht : t ∈ Ioo (-(N+1:ℝ)) (N+1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have := (hα N t ht).congr_of_eventuallyEq hev
  rwa [← hev.eq_of_nhds] at this

theorem exists_flow {V : G → G} (hV : ContDiff ℝ ∞ V) {L K : NNReal} (hL : ∀ x, ‖V x‖ ≤ L)
    (hK : LipschitzWith K V) :
    ∃ φ : ℝ → G → G, (∀ x, φ 0 x = x) ∧ (∀ x t, HasDerivAt (fun t => φ t x) (V (φ t x)) t) ∧
      (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧ ContDiff ℝ ∞ (fun p : ℝ × G => φ p.1 p.2) := by
  choose φ' h0 hφ using exists_global_curve hL hK
  let φ : ℝ → G → G := fun t x => φ' x t
  have hadd : ∀ s t x, φ (s + t) x = φ s (φ t x) := by
    intro s t x
    have : (fun s => φ (s + t) x) = fun s => φ s (φ t x) := by
      refine ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
        (fun _ => hK.lipschitzOnWith) (fun s => ⟨?_, trivial⟩)
        (fun s => ⟨hφ (φ t x) s, trivial⟩) ?_
      · exact (hφ x (s + t)).comp_add_const s t
      · simp only [φ, zero_add, h0]
    exact congrFun this s
  refine ⟨φ, h0, hφ, hadd, ?_⟩
  rw [contDiff_infty]
  intro n
  rw [contDiff_iff_contDiffAt]
  rintro ⟨T, x⟩
  have hnear := fun y => flow_smooth_near_zero hV hL (φ := φ) h0 hφ n y
  have hct : Continuous fun t => φ t x :=
    continuous_iff_continuousAt.2 fun t => (hφ x t).continuousAt
  let S : Set ℝ := {t | ContDiffAt ℝ n (fun p : ℝ × G => φ p.1 p.2) (t, x)}
  -- local propagation
  have hprop : ∀ t₀ : ℝ, ∃ τ > 0, ∀ t s : ℝ, |t - t₀| < τ → |s - t₀| < τ → t ∈ S → s ∈ S := by
    intro t₀
    have h1 : ∀ᶠ p in 𝓝 ((0:ℝ), φ t₀ x), ContDiffAt ℝ n (fun p : ℝ × G => φ p.1 p.2) p :=
      (hnear (φ t₀ x)).eventually (by simp)
    have h2 : Tendsto (fun q : ℝ × ℝ => (q.2 - q.1, φ q.1 x)) (𝓝 (t₀, t₀))
        (𝓝 ((0:ℝ), φ t₀ x)) := by
      have : Continuous fun q : ℝ × ℝ => (q.2 - q.1, φ q.1 x) :=
        (continuous_snd.sub continuous_fst).prodMk (hct.comp continuous_fst)
      simpa using this.tendsto (t₀, t₀)
    obtain ⟨τ, hτ, hb⟩ := Metric.eventually_nhds_iff.1 (h2.eventually h1)
    refine ⟨τ, hτ, fun t s ht hs hS => ?_⟩
    have h3 := @hb (t, s) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt ht hs)
    have h4 : ContDiffAt ℝ n (fun p : ℝ × G => (p.1 - t, φ t p.2)) (s, x) := by
      have h5 : ContDiffAt ℝ n (fun p : ℝ × G => φ t p.2) (s, x) :=
        ContDiffAt.comp (s, x) (g := fun p : ℝ × G => φ p.1 p.2) (f := fun p : ℝ × G => (t, p.2))
          hS (contDiffAt_const.prodMk contDiffAt_snd)
      exact (contDiffAt_fst.sub contDiffAt_const).prodMk h5
    have h6 := ContDiffAt.comp (s, x) (g := fun p : ℝ × G => φ p.1 p.2)
      (f := fun p : ℝ × G => (p.1 - t, φ t p.2)) h3 h4
    refine h6.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    simp only [Function.comp]
    rw [← hadd]; simp
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨τ, hτ, h⟩ := hprop t₀
    exact ⟨τ, hτ, fun s hs => h t₀ s (by simpa using hτ) (by simpa [Real.dist_eq] using hs) ht₀⟩
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨τ, hτ, h⟩ := hprop t₀
    exact ⟨τ, hτ, fun s hs hsS => ht₀
      (h s t₀ (by simpa [Real.dist_eq] using hs) (by simpa using hτ) hsS)⟩
  have : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hnear x⟩
  exact (Set.ext_iff.1 this T).2 trivial

end Flow

section Dimension

theorem dimH_regular_local {G T Q : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {S : Set G} {g : G → T} {F : G → Q} {p : G} {d : ℕ}
    (hd : Module.finrank ℝ G ≤ d + Module.finrank ℝ Q)
    (hF : ContDiffAt ℝ 1 F p) (hs : Function.Surjective (fderiv ℝ F p))
    (hS : ∀ᶠ y in 𝓝 p, y ∈ S → F y = F p) (hg : ContDiffAt ℝ 1 g p) :
    ∃ U ∈ 𝓝 p, dimH (g '' (S ∩ U)) ≤ d := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  let D := fderiv ℝ F p
  let N : Submodule ℝ G := LinearMap.ker D.toLinearMap
  obtain ⟨π, hπ⟩ : ∃ π : G →L[ℝ] N, ∀ x : N, π x = x :=
    Submodule.ClosedComplemented.of_finiteDimensional N
  have hrank : Module.finrank ℝ Q + Module.finrank ℝ N = Module.finrank ℝ G := by
    have h1 := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    have h2 : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hs
    rw [h2, finrank_top] at h1
    exact h1
  let Φ : G → Q × N := fun x => (F x, π x)
  let D' : G →L[ℝ] Q × N := D.prod π
  have hinj : Function.Injective D' := by
    refine (injective_iff_map_eq_zero D').2 fun u hu => ?_
    have h1 : D u = 0 := congrArg Prod.fst hu
    have h2 : π u = 0 := congrArg Prod.snd hu
    have h3 := hπ ⟨u, h1⟩
    have h4 : (⟨u, h1⟩ : N) = 0 := h3.symm.trans h2
    exact congrArg Subtype.val h4
  have hsurj : Function.Surjective D' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D'.toLinearMap)
      (by rw [Module.finrank_prod, hrank])).1 hinj
  let eD : G ≃L[ℝ] Q × N := ContinuousLinearEquiv.ofBijective D'
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  have hΦ : ContDiffAt ℝ 1 Φ p := hF.prodMk π.contDiff.contDiffAt
  have hΦ' : HasFDerivAt Φ (eD : G →L[ℝ] Q × N) p := by
    have : (eD : G →L[ℝ] Q × N) = D' := by ext x <;> rfl
    rw [this]
    exact (hF.differentiableAt one_ne_zero).hasFDerivAt.prodMk π.hasFDerivAt
  let H := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hHp : p ∈ H.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hinv : ContDiffAt ℝ 1 H.symm (Φ p) := hΦ.to_localInverse hΦ' one_ne_zero
  have hinvp : H.symm (Φ p) = p := H.left_inv hHp
  let h : N → T := fun k => g (H.symm (F p, k))
  have hh : ContDiffAt ℝ 1 h (π p) := by
    have h1 : ContDiffAt ℝ 1 (fun k : N => H.symm (F p, k)) (π p) :=
      ContDiffAt.comp (π p) (g := H.symm) (f := fun k : N => (F p, k)) hinv
        (contDiffAt_const.prodMk contDiffAt_id)
    exact ContDiffAt.comp (π p) (g := g) (f := fun k : N => H.symm (F p, k))
      (by change ContDiffAt ℝ 1 g (H.symm (Φ p)); rw [hinvp]; exact hg) h1
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ContDiffOn ℝ 1 h (Metric.ball (π p) r) := by
    obtain ⟨u, hu, hcu⟩ := hh.contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
    exact ⟨r, hr, (hcu.mono hru)⟩
  refine ⟨{y | y ∈ H.source ∧ (y ∈ S → F y = F p) ∧ π y ∈ Metric.ball (π p) r}, ?_, ?_⟩
  · filter_upwards [H.open_source.mem_nhds hHp, hS,
      π.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hr)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · have hsub : g '' (S ∩ {y | y ∈ H.source ∧ (y ∈ S → F y = F p) ∧
        π y ∈ Metric.ball (π p) r}) ⊆ h '' Metric.ball (π p) r := by
      rintro _ ⟨y, ⟨hyS, hy1, hy2, hy3⟩, rfl⟩
      refine ⟨π y, hy3, ?_⟩
      have h1 : H.symm (Φ y) = y := H.left_inv hy1
      change g (H.symm (F p, π y)) = g y
      rw [← hy2 hyS]; exact congrArg g h1
    refine (dimH_mono hsub).trans ((hball.dimH_image_le (convex_ball _ _) Subset.rfl).trans ?_)
    refine (dimH_mono (subset_univ _)).trans ?_
    rw [Real.dimH_univ_eq_finrank]
    exact_mod_cast (by omega : Module.finrank ℝ N ≤ d)

theorem dimH_regular {G T Q : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {S : Set G} {g : G → T} {d : ℕ}
    (hd : Module.finrank ℝ G ≤ d + Module.finrank ℝ Q)
    (hloc : ∀ p ∈ S, ∃ (F : G → Q) (g' : G → T), ContDiffAt ℝ 1 F p ∧
      Function.Surjective (fderiv ℝ F p) ∧ (∀ᶠ y in 𝓝 p, y ∈ S → F y = F p) ∧
      ContDiffAt ℝ 1 g' p ∧ (∀ᶠ y in 𝓝 p, y ∈ S → g y = g' y)) :
    dimH (g '' S) ≤ d := by
  have h1 : ∀ p : G, ∃ U : Set G, p ∈ S → U ∈ 𝓝 p ∧ dimH (g '' (S ∩ U)) ≤ d := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨F, g', hF, hs, hS, hg, hgg⟩ := hloc p hp
      obtain ⟨U, hU, hdim⟩ := dimH_regular_local (S := S) hd hF hs hS hg
      refine ⟨U ∩ {y | y ∈ S → g y = g' y}, fun _ => ⟨inter_mem hU hgg, ?_⟩⟩
      refine (dimH_mono ?_).trans hdim
      rintro _ ⟨y, ⟨hy, hyU, hy2⟩, rfl⟩
      exact ⟨y, ⟨hy, hyU⟩, (hy2 hy).symm⟩
    · exact ⟨univ, fun h => absurd h hp⟩
  choose U hU using h1
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := U) (s := S) (fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx).1)
  have hsub : g '' S ⊆ ⋃ x ∈ t, g '' (S ∩ U x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨x, hx, y, ⟨hy, hxy⟩, rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_bUnion htc]
  exact iSup₂_le fun x hx => (hU x (htS hx)).2

end Dimension

section LinAlg

abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

theorem finrank_E : Module.finrank ℝ E = 4 := by
  simp [E, R3, Module.finrank_prod]

noncomputable def b4 : Module.Basis (Fin 4) ℝ E := Module.finBasisOfFinrankEq ℝ E finrank_E

noncomputable def D4 (a b c u : E) : ℝ := b4.det ![a, b, c, u]

theorem D4_continuous : Continuous fun p : E × E × E × E => D4 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold D4
  simp only [Module.Basis.det_apply]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : ∀ i : Fin 4, Continuous fun x : E => b4.repr x i := fun i =>
    (((LinearMap.proj i).comp b4.equivFun.toLinearMap : E →ₗ[ℝ] ℝ)).continuous_of_finiteDimensional
  simp only [Module.Basis.toMatrix_apply]
  fin_cases j
  · exact (h i).comp continuous_fst
  · exact (h i).comp (continuous_fst.comp continuous_snd)
  · exact (h i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact (h i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- `D4` as a linear map in the last variable -/
noncomputable def D4u (a b c : E) : E →ₗ[ℝ] ℝ where
  toFun u := D4 a b c u
  map_add' u w := by
    have h := b4.det.map_update_add ![a, b, c, 0] 3 u w
    have e : ∀ z : E, Function.update ![a, b, c, 0] 3 z = ![a, b, c, z] := by
      intro z; funext i; fin_cases i <;> rfl
    simp only [e] at h; exact h
  map_smul' r u := by
    have h := b4.det.map_update_smul ![a, b, c, 0] 3 r u
    have e : ∀ z : E, Function.update ![a, b, c, 0] 3 z = ![a, b, c, z] := by
      intro z; funext i; fin_cases i <;> rfl
    simp only [e] at h; exact h

theorem D4u_apply (a b c u : E) : D4u a b c u = D4 a b c u := rfl

/-- `D4` as a bilinear map in the first two variables -/
noncomputable def D4ab (c u : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => D4 a b c u)
    (fun a a' b => by
      have h := b4.det.map_update_add ![0, b, c, u] 0 a a'
      have e : ∀ z : E, Function.update ![0, b, c, u] 0 z = ![z, b, c, u] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)
    (fun r a b => by
      have h := b4.det.map_update_smul ![0, b, c, u] 0 r a
      have e : ∀ z : E, Function.update ![0, b, c, u] 0 z = ![z, b, c, u] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)
    (fun a b b' => by
      have h := b4.det.map_update_add ![a, 0, c, u] 1 b b'
      have e : ∀ z : E, Function.update ![a, 0, c, u] 1 z = ![a, z, c, u] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)
    (fun r a b => by
      have h := b4.det.map_update_smul ![a, 0, c, u] 1 r b
      have e : ∀ z : E, Function.update ![a, 0, c, u] 1 z = ![a, z, c, u] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)

theorem D4_eq_zero {a b c u : E} {i j : Fin 4} (hij : i ≠ j)
    (h : ![a, b, c, u] i = ![a, b, c, u] j) : D4 a b c u = 0 :=
  b4.det.map_eq_zero_of_eq _ h hij

/-- two-forms as bilinear maps -/
noncomputable def omB (f : E [⋀^Fin 2]→L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => f ![a, b])
    (fun a a' b => by
      have h := f.toAlternatingMap.map_update_add ![0, b] 0 a a'
      have e : ∀ z : E, Function.update ![0, b] 0 z = ![z, b] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)
    (fun r a b => by
      have h := f.toAlternatingMap.map_update_smul ![0, b] 0 r a
      have e : ∀ z : E, Function.update ![0, b] 0 z = ![z, b] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)
    (fun a b b' => by
      have h := f.toAlternatingMap.map_update_add ![a, 0] 1 b b'
      have e : ∀ z : E, Function.update ![a, 0] 1 z = ![a, z] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)
    (fun r a b => by
      have h := f.toAlternatingMap.map_update_smul ![a, 0] 1 r b
      have e : ∀ z : E, Function.update ![a, 0] 1 z = ![a, z] := by
        intro z; funext i; fin_cases i <;> rfl
      simp only [e] at h; exact h)

theorem omB_self (f : E [⋀^Fin 2]→L[ℝ] ℝ) (a : E) : omB f a a = 0 :=
  f.toAlternatingMap.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)

theorem D4ab_self (c u a : E) : D4ab c u a a = 0 :=
  D4_eq_zero (i := 0) (j := 1) (by decide) rfl

theorem alt_swap {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (h : ∀ a, B a a = 0) (a b : E) : B b a = - B a b := by
  have := h (a + b)
  simp only [map_add, LinearMap.add_apply, h] at this
  linarith

theorem alt_comb {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (h : ∀ a, B a a = 0) (a b : E) (α β γ δ : ℝ) :
    B (α • a + β • b) (γ • a + δ • b) = (α * δ - β * γ) * B a b := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h, alt_swap h a b,
    smul_eq_mul]
  ring

theorem mem_pair {N : Submodule ℝ E} (hN : Module.finrank ℝ N = 2) {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (h : ∀ a, B a a = 0) {a₀ b₀ : E} (ha : a₀ ∈ N) (hb : b₀ ∈ N) (h0 : B a₀ b₀ ≠ 0) {a : E}
    (haN : a ∈ N) : ∃ α β : ℝ, a = α • a₀ + β • b₀ := by
  have hli : LinearIndependent ℝ ![a₀, b₀] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : B (s • a₀ + t • b₀) (0 • a₀ + (1:ℝ) • b₀) = s * B a₀ b₀ := by
      have := alt_comb h a₀ b₀ s t 0 1
      simpa using this
    have h2 : B ((1:ℝ) • a₀ + (0:ℝ) • b₀) (s • a₀ + t • b₀) = t * B a₀ b₀ := by
      have := alt_comb h a₀ b₀ 1 0 s t
      simpa using this
    rw [hst] at h1 h2
    simp only [map_zero, LinearMap.zero_apply] at h1 h2
    exact ⟨by simpa [h0] using h1.symm, by simpa [h0] using h2.symm⟩
  have hle : Submodule.span ℝ (range ![a₀, b₀]) ≤ N := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact hb
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hN]; simp)
  rw [← heq] at haN
  have : range ![a₀, b₀] = {a₀, b₀} := by simp [Matrix.range_cons, Set.pair_comm]
  rw [this, Submodule.mem_span_pair] at haN
  obtain ⟨α, β, h⟩ := haN
  exact ⟨α, β, h.symm⟩

def Pset (T : Submodule ℝ E) (om : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) : Set E :=
  {u | ∀ a ∈ T, ∀ b ∈ T, 0 < om ![a, b] → 0 < D4 a b v u}

theorem mem_Pset_of {T : Submodule ℝ E} (hT : Module.finrank ℝ T = 2)
    {om : E [⋀^Fin 2]→L[ℝ] ℝ} {v u a₀ b₀ : E} (ha : a₀ ∈ T) (hb : b₀ ∈ T)
    (h0 : 0 < om ![a₀, b₀]) (hD : 0 < D4 a₀ b₀ v u) : u ∈ Pset T om v := by
  intro a haT b hbT hab
  have h0' : omB om a₀ b₀ ≠ 0 := ne_of_gt h0
  obtain ⟨α, β, rfl⟩ := mem_pair hT (omB_self om) ha hb h0' haT
  obtain ⟨γ, δ, rfl⟩ := mem_pair hT (omB_self om) ha hb h0' hbT
  have h1 : 0 < (α * δ - β * γ) * om ![a₀, b₀] := by
    have := alt_comb (omB_self om) a₀ b₀ α β γ δ
    change om ![_, _] = _ * om ![_, _] at this
    rwa [this] at hab
  have h2 : 0 < α * δ - β * γ := (pos_iff_pos_of_mul_pos h1).2 h0
  have := alt_comb (D4ab_self v u) a₀ b₀ α β γ δ
  change D4 _ _ _ _ = _ * D4 _ _ _ _ at this
  rw [this]; exact mul_pos h2 hD

theorem Pset_convex (T : Submodule ℝ E) (om : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) :
    Convex ℝ (Pset T om v) := by
  intro x hx y hy s t hs ht hst a ha b hb hab
  have h1 := hx a ha b hb hab
  have h2 := hy a ha b hb hab
  rw [← D4u_apply] at *
  rw [map_add, map_smul, map_smul]
  exact (convex_Ioi (0:ℝ)) h1 h2 hs ht hst

theorem exists_pos_frame {T : Submodule ℝ E} {om : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∃ a ∈ T, ∃ b ∈ T, om ![a, b] ≠ 0) : ∃ a ∈ T, ∃ b ∈ T, 0 < om ![a, b] := by
  obtain ⟨a, ha, b, hb, h0⟩ := h
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · refine ⟨b, hb, a, ha, ?_⟩
    have := alt_swap (omB_self om) a b
    change om ![b, a] = - om ![a, b] at this
    rw [this]; linarith
  · exact ⟨a, ha, b, hb, h1⟩

/-- the functional `D4 a b v` is nonzero when `a, b, v` are independent -/
theorem exists_D4_pos {T : Submodule ℝ E} {om : E [⋀^Fin 2]→L[ℝ] ℝ} {v a₀ b₀ : E}
    (ha : a₀ ∈ T) (hb : b₀ ∈ T) (h0 : 0 < om ![a₀, b₀]) (hv : v ∉ T) :
    ∃ u, 0 < D4 a₀ b₀ v u := by
  have hli2 : LinearIndependent ℝ ![a₀, b₀] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := omB_self om
    have h1 := alt_comb h a₀ b₀ s t 0 1
    have h2 := alt_comb h a₀ b₀ 1 0 s t
    rw [hst] at h1 h2
    simp only [map_zero, LinearMap.zero_apply] at h1 h2
    have h0' : omB om a₀ b₀ ≠ 0 := ne_of_gt h0
    constructor
    · simpa [h0'] using h1.symm
    · simpa [h0'] using h2.symm
  have hli3 : LinearIndependent ℝ ![a₀, b₀, v] := by
    have := hli2.finSnoc (x := v) (by
      intro hmem
      have : range ![a₀, b₀] ⊆ (T : Set E) := by
        rintro _ ⟨i, rfl⟩; fin_cases i
        · exact ha
        · exact hb
      exact hv (Submodule.span_le.2 this hmem))
    have e : ![a₀, b₀, v] = Fin.snoc (α := fun _ => E) ![a₀, b₀] v := by
      funext i; fin_cases i <;> rfl
    rw [e]; exact this
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Submodule.span ℝ (range ![a₀, b₀, v]) := by
    by_contra hcon
    push Not at hcon
    have h1 : Submodule.span ℝ (range ![a₀, b₀, v]) = ⊤ := by
      rw [Submodule.eq_top_iff']; exact hcon
    have h2 := finrank_span_eq_card hli3
    rw [h1, finrank_top, finrank_E] at h2
    simp at h2
  have hli4 : LinearIndependent ℝ ![a₀, b₀, v, u] := by
    have := hli3.finSnoc hu
    have e : ![a₀, b₀, v, u] = Fin.snoc (α := fun _ => E) ![a₀, b₀, v] u := by
      funext i; fin_cases i <;> rfl
    rw [e]; exact this
  have hne : D4 a₀ b₀ v u ≠ 0 := by
    have hsp : ⊤ ≤ Submodule.span ℝ (range ![a₀, b₀, v, u]) := by
      rw [hli4.span_eq_top_of_card_eq_finrank (by simp)]
    have := (Module.Basis.is_basis_iff_det b4).1 ⟨hli4, top_le_iff.1 hsp⟩
    exact this.ne_zero
  rcases lt_or_gt_of_ne hne with h1 | h1
  · refine ⟨-u, ?_⟩
    rw [← D4u_apply, map_neg, D4u_apply]; linarith
  · exact ⟨u, h1⟩

end LinAlg

section Frames
variable {G : Type} [NormedAddCommGroup G]
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- vectors in the kernel at `p` extend to continuous local sections of the kernels, and
surjectivity is an open condition -/
theorem local_frame {A : G → (E →L[ℝ] Q)} {p : G}
    (hA : ContinuousAt A p) (hs : Function.Surjective (A p)) :
    (∀ᶠ y in 𝓝 p, Function.Surjective (A y)) ∧
    ∀ c, A p c = 0 → ∃ f : G → E, ContinuousAt f p ∧ f p = c ∧ ∀ᶠ y in 𝓝 p, A y (f y) = 0 := by
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  obtain ⟨R₀, hR₀⟩ := (A p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hs)
  let R : Q →L[ℝ] E := LinearMap.toContinuousLinearMap R₀
  let M : G → (Q →L[ℝ] Q) := fun y => (A y).comp R
  have hM : ContinuousAt M p := hA.clm_comp continuousAt_const
  have hMp : M p = 1 := by
    ext q
    exact LinearMap.congr_fun hR₀ q
  have hu : ∀ᶠ y in 𝓝 p, IsUnit (M y) := by
    have : {m : Q →L[ℝ] Q | IsUnit m} ∈ 𝓝 (M p) := by
      rw [hMp]; exact Units.isOpen.mem_nhds isUnit_one
    exact hM.eventually this
  have hright : ∀ᶠ y in 𝓝 p, ∀ q, A y (R (Ring.inverse (M y) q)) = q := by
    filter_upwards [hu] with y hy q
    exact congrArg (fun m : Q →L[ℝ] Q => m q) (Ring.mul_inverse_cancel (M y) hy)
  refine ⟨?_, fun c hc => ⟨fun y => c - R (Ring.inverse (M y) (A y c)), ?_, ?_, ?_⟩⟩
  · filter_upwards [hright] with y hy q
    exact ⟨_, hy q⟩
  · have h1 : ContinuousAt (fun y => Ring.inverse (M y)) p := by
      have h2 : ContinuousAt (Ring.inverse : (Q →L[ℝ] Q) → _) (M p) := by
        rw [hMp]; exact NormedRing.inverse_continuousAt (1 : (Q →L[ℝ] Q)ˣ)
      exact h2.comp hM
    exact continuousAt_const.sub (R.continuous.continuousAt.comp
      (h1.clm_apply (hA.clm_apply continuousAt_const)))
  · simp [hc]
  · filter_upwards [hright] with y hy
    rw [map_sub, hy, sub_self]

end Frames

section Generic

/-- the linear functional with coefficient vector `z` -/
noncomputable def ell (z : E) : E →L[ℝ] ℝ :=
  (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ R3 ℝ) + z.2 • ContinuousLinearMap.snd ℝ R3 ℝ

theorem ell_apply (z u : E) : ell z u = inner ℝ z.1 u.1 + z.2 * u.2 := rfl

noncomputable def vec (m : E →L[ℝ] ℝ) : E :=
  (∑ i, m (EuclideanSpace.single i 1, 0) • EuclideanSpace.single i (1:ℝ), m (0, 1))

theorem vec_ell (z : E) : vec (ell z) = z := by
  refine Prod.ext ?_ ?_
  · ext j
    simp [vec, ell_apply, EuclideanSpace.inner_single_right, Fin.sum_univ_three]
    fin_cases j <;> simp
  · simp [vec, ell_apply]

theorem vec_smul (r : ℝ) (m : E →L[ℝ] ℝ) : vec (r • m) = r • vec m := by
  simp [vec, Finset.smul_sum, smul_smul]

theorem vec_add (l m : E →L[ℝ] ℝ) : vec (l + m) = vec l + vec m := by
  simp [vec, Finset.sum_add_distrib, add_smul]

theorem vec_contDiff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω}
    {m : G → (E →L[ℝ] ℝ)} (hm : ContDiff ℝ n m) : ContDiff ℝ n fun y => vec (m y) := by
  unfold vec
  refine ContDiff.prodMk (ContDiff.sum fun i _ => ?_) (hm.clm_apply contDiff_const)
  exact (hm.clm_apply contDiff_const).smul contDiff_const

/-- the covector `u ↦ det (D v, D u)` -/
noncomputable def Mc (D : E →L[ℝ] R2) (v : E) : E →L[ℝ] ℝ :=
  (D v 0) • ((EuclideanSpace.proj 1 : R2 →L[ℝ] ℝ).comp D) -
  (D v 1) • ((EuclideanSpace.proj 0 : R2 →L[ℝ] ℝ).comp D)

theorem Mc_apply (D : E →L[ℝ] R2) (v u : E) : Mc D v u = D v 0 * D u 1 - D v 1 * D u 0 := rfl

theorem Mc_contDiff {n : ℕ∞ω} {D : E → (E →L[ℝ] R2)} {v : E → E} (hD : ContDiff ℝ n D)
    (hv : ContDiff ℝ n v) : ContDiff ℝ n fun y => Mc (D y) (v y) := by
  have h : ∀ i : Fin 2, ContDiff ℝ n fun y => D y (v y) i := fun i =>
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp (hD.clm_apply hv)
  exact ((h 0).smul (contDiff_const.clm_comp hD)).sub ((h 1).smul (contDiff_const.clm_comp hD))

theorem R2_ne_zero {q : R2} (hq : q ≠ 0) : 0 < q 0 ^ 2 + q 1 ^ 2 := by
  by_contra h
  have h0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  exact hq (by ext i; fin_cases i <;> simpa)

theorem covector_unique {D : E →L[ℝ] R2} (hs : Function.Surjective D) {v : E} (hv : D v ≠ 0)
    {l : E →L[ℝ] ℝ} (hl : ∀ u, D u = 0 → l u = 0) (hlv : l v = 0) : ∃ r : ℝ, l = r • Mc D v := by
  have hN := R2_ne_zero hv
  set N := D v 0 ^ 2 + D v 1 ^ 2 with hNdef
  obtain ⟨w, hw⟩ := hs (!₂[-(D v 1) / N, (D v 0) / N])
  have hw0 : D w 0 = -(D v 1) / N := by rw [hw]; rfl
  have hw1 : D w 1 = (D v 0) / N := by rw [hw]; rfl
  refine ⟨l w, ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  have h1 := hl (u - ((D v 0 * D u 0 + D v 1 * D u 1) / N) • v - (Mc D v u) • w) (by
    ext i
    fin_cases i
    · simp only [map_sub, map_smul, Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, hw0, Mc_apply]
      field_simp
      rw [hNdef]; ring
    · simp only [map_sub, map_smul, Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, hw1, Mc_apply]
      field_simp
      rw [hNdef]; ring)
  rw [map_sub, map_sub, map_smul, map_smul, hlv] at h1
  simp only [smul_eq_mul, mul_zero, sub_zero] at h1
  simp only [_root_.smul_apply, smul_eq_mul]
  linarith

theorem dim_cover {Q W : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S : Set E} {B : E → Set E} {d : ℕ}
    (hd : 4 + Module.finrank ℝ W ≤ d + Module.finrank ℝ Q)
    (hloc : ∀ p ∈ S, ∃ (F : E → Q) (g : E × W → E), ContDiff ℝ 1 F ∧ ContDiff ℝ 1 g ∧
      Function.Surjective (fderiv ℝ F p) ∧
      ∀ᶠ y in 𝓝 p, y ∈ S → F y = F p ∧ ∀ z ∈ B y, ∃ w, g (y, w) = z) :
    dimH (⋃ y ∈ S, B y) ≤ d := by
  have h1 : ∀ p : E, ∃ U : Set E, p ∈ S → U ∈ 𝓝 p ∧ dimH (⋃ y ∈ S ∩ U, B y) ≤ d := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨F, g, hF, hg, hs, hev⟩ := hloc p hp
      have hs' := (local_frame (A := fderiv ℝ F)
        (hF.continuous_fderiv one_ne_zero).continuousAt hs).1
      refine ⟨{y | Function.Surjective (fderiv ℝ F y) ∧
        (y ∈ S → F y = F p ∧ ∀ z ∈ B y, ∃ w, g (y, w) = z)}, fun _ => ⟨hs'.and hev, ?_⟩⟩
      set U := {y | Function.Surjective (fderiv ℝ F y) ∧
        (y ∈ S → F y = F p ∧ ∀ z ∈ B y, ∃ w, g (y, w) = z)}
      have hsub : (⋃ y ∈ S ∩ U, B y) ⊆ g '' ((S ∩ U) ×ˢ univ) := by
        intro z hz
        obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
        obtain ⟨w, hw⟩ := (hy.2.2 hy.1).2 z hzy
        exact ⟨(y, w), ⟨hy, trivial⟩, hw⟩
      refine (dimH_mono hsub).trans (dimH_regular (Q := Q) ?_ ?_)
      · rw [Module.finrank_prod, finrank_E]; exact hd
      · rintro ⟨y, w⟩ ⟨hy, -⟩
        refine ⟨fun q => F q.1, g, (hF.comp contDiff_fst).contDiffAt, ?_, ?_, hg.contDiffAt,
          Eventually.of_forall fun _ _ => rfl⟩
        · have hfd : HasFDerivAt (fun q : E × W => F q.1)
              ((fderiv ℝ F y).comp (ContinuousLinearMap.fst ℝ E W)) (y, w) :=
            HasFDerivAt.comp (y, w) (g := F) (f := Prod.fst)
              ((hF.differentiable one_ne_zero) y).hasFDerivAt hasFDerivAt_fst
          rw [hfd.fderiv]
          intro q
          obtain ⟨u, hu⟩ := hy.2.1 q
          exact ⟨(u, 0), hu⟩
        · refine Eventually.of_forall ?_
          rintro ⟨y', w'⟩ ⟨hy', -⟩
          exact (hy'.2.2 hy'.1).1.trans (hy.2.2 hy.1).1.symm
    · exact ⟨univ, fun h => absurd h hp⟩
  choose U hU using h1
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := U) (s := S) (fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx).1)
  have hsub : (⋃ y ∈ S, B y) ⊆ ⋃ x ∈ t, ⋃ y ∈ S ∩ U x, B y := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2 ⟨y, ⟨hy, hxy⟩, hzy⟩⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_bUnion htc]
  exact iSup₂_le fun x hx => (hU x (htS hx)).2

theorem reg (S : EmbeddedCobordism) {p : E} (hp : p ∈ S.carrier) :
    ∃ F : E → R2, ContDiff ℝ ∞ F ∧ Function.Surjective (fderiv ℝ F p) ∧
      S.tangent p = LinearMap.ker (fderiv ℝ F p).toLinearMap ∧
      ∀ᶠ y in 𝓝 p, Function.Surjective (fderiv ℝ F y) ∧
        (y ∈ S.carrier → F y = 0 ∧ S.tangent y = LinearMap.ker (fderiv ℝ F y).toLinearMap) := by
  obtain ⟨F, hF, hs, h1, h2, -⟩ := S.regular p hp
  have hs' := (local_frame (A := fderiv ℝ F)
    (hF.continuous_fderiv (by simp)).continuousAt hs).1
  refine ⟨F, hF, hs, h2.self_of_nhds hp, ?_⟩
  filter_upwards [hs', h1, h2] with y a b c
  exact ⟨a, fun hy => ⟨(b.1 hy).1, c hy⟩⟩

theorem finrank_tangent (S : EmbeddedCobordism) {p : E} (hp : p ∈ S.carrier) :
    Module.finrank ℝ (S.tangent p) = 2 := by
  obtain ⟨F, hF, hs, hT, -⟩ := reg S hp
  rw [hT]
  have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F p).toLinearMap
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_E] at h1
  have h2 : Module.finrank ℝ R2 = 2 := by simp
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := h2
  omega

end Generic

section Glue

theorem glue {K : Set E} (hK : IsCompact K) {C : E → Set (E →L[ℝ] ℝ)} (hC : ∀ y, Convex ℝ (C y))
    (hloc : ∀ p ∈ K, ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ ∃ h : E → ℝ, ContDiffOn ℝ ∞ h U ∧
      ∀ y ∈ K, y ∈ U → h y = 0 ∧ fderiv ℝ h y ∈ C y) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ ∀ y ∈ K, h y = 0 ∧ fderiv ℝ h y ∈ C y := by
  classical
  choose! U hUo hpU h hh hhC using hloc
  let U' : E → Set E := fun p => U p ∩ Metric.ball p 1
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover U' (fun p hp =>
    inter_mem ((hUo p hp).mem_nhds (hpU p hp)) (Metric.ball_mem_nhds p one_pos))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ E)
    hK.isClosed (fun i : t => U' i)
    (fun i => (hUo i (htK i i.2)).inter Metric.isOpen_ball)
    (fun x hx => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩)
  have hρs : ∀ i, ContDiff ℝ ∞ (ρ i : E → ℝ) := fun i => (ρ i).contMDiff.contDiff
  let H : t → E → ℝ := fun i y => ρ i y * h i y
  have hout : ∀ i y, y ∉ tsupport (ρ i) → (fun _ => (0:ℝ)) =ᶠ[𝓝 y] H i := by
    intro i y hy
    filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hy] with w hw
    have : ρ i w = 0 := image_eq_zero_of_notMem_tsupport hw
    simp [H, this]
  have hHs : ∀ i, ContDiff ℝ ∞ (H i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (ρ i)
    · exact (hρs i).contDiffAt.mul
        ((hh i (htK i i.2)).contDiffAt ((hUo i (htK i i.2)).mem_nhds (hρ i hy).1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout i y hy).symm
  refine ⟨fun y => ∑ i, H i y, ContDiff.sum fun i _ => hHs i, ?_, fun y hy => ?_⟩
  · refine HasCompactSupport.intro (K := ⋃ i : t, Metric.closedBall (i : E) 1)
      (isCompact_iUnion fun i => isCompact_closedBall _ _) fun x hx => ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x ∉ tsupport (ρ i) := fun hxt =>
      hx (mem_iUnion.2 ⟨i, Metric.ball_subset_closedBall (hρ i hxt).2⟩)
    exact (hout i x this).eq_of_nhds.symm
  · have hz : ∀ i, y ∈ tsupport (ρ i) → h i y = 0 ∧ fderiv ℝ (h i) y ∈ C y := fun i hi =>
      hhC i (htK i i.2) y hy (hρ i hi).1
    have hd : ∀ i, HasFDerivAt (H i) (ρ i y • fderiv ℝ (h i) y) y := by
      intro i
      by_cases hi : y ∈ tsupport (ρ i)
      · have h1 : HasFDerivAt (ρ i) (fderiv ℝ (ρ i) y) y :=
          ((hρs i).differentiable (by simp) y).hasFDerivAt
        have h2 : HasFDerivAt (h i) (fderiv ℝ (h i) y) y :=
          (((hh i (htK i i.2)).contDiffAt ((hUo i (htK i i.2)).mem_nhds
            (hρ i hi).1)).differentiableAt (by simp)).hasFDerivAt
        have h3 := h1.mul h2
        rw [(hz i hi).1, zero_smul, add_zero] at h3
        exact h3
      · have : ρ i y = 0 := image_eq_zero_of_notMem_tsupport hi
        rw [this, zero_smul]
        exact (hasFDerivAt_const (0:ℝ) y).congr_of_eventuallyEq (hout i y hi).symm
    refine ⟨Finset.sum_eq_zero fun i _ => ?_, ?_⟩
    · by_cases hi : y ∈ tsupport (ρ i)
      · simp [H, (hz i hi).1]
      · exact (hout i y hi).eq_of_nhds.symm
    · have hsum : HasFDerivAt (fun y => ∑ i, H i y) (∑ i, ρ i y • fderiv ℝ (h i) y) y :=
        HasFDerivAt.fun_sum fun i _ => hd i
      rw [hsum.fderiv, ← finsum_eq_sum_of_fintype]
      refine (hC y).finsum_mem (fun i => ρ.nonneg i y) (ρ.sum_eq_one hy) fun i hi => ?_
      exact (hz i (subset_closure hi)).2

theorem exists_shear (S : EmbeddedCobordism) {v V : E → E} {κ : E → ℝ} (hv : ContDiff ℝ ∞ v)
    (hV : ContDiff ℝ ∞ V) (hκ : ContDiff ℝ ∞ κ) (hvn : ∀ x ∈ S.carrier, v x ∉ S.tangent x)
    (hVn : ∀ x ∈ S.carrier, V x ∉ S.tangent x ⊔ Submodule.span ℝ {v x}) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ ∀ y ∈ S.carrier, h y = 0 ∧
      (∀ u ∈ S.tangent y, fderiv ℝ h y u = 0) ∧ fderiv ℝ h y (V y) = 0 ∧
      fderiv ℝ h y (v y) = κ y := by
  let C : E → Set (E →L[ℝ] ℝ) := fun y =>
    {β | (∀ u ∈ S.tangent y, β u = 0) ∧ β (V y) = 0 ∧ β (v y) = κ y}
  refine glue S.isCompact (C := C) ?_ ?_
  · intro y β hβ γ hγ s t hs ht hst
    refine ⟨fun u hu => ?_, ?_, ?_⟩
    · simp [hβ.1 u hu, hγ.1 u hu]
    · simp [hβ.2.1, hγ.2.1]
    · have : s * κ y + t * κ y = κ y := by rw [← add_mul, hst, one_mul]
      simpa [hβ.2.2, hγ.2.2] using this
  · intro p hp
    obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp
    have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
    let den : E → ℝ := fun y => Mc (fderiv ℝ F y) (v y) (V y)
    have hden : ContDiff ℝ ∞ den := (Mc_contDiff hF' hv).clm_apply hV
    have hdenp : den p ≠ 0 := by
      intro h0
      have hvp : fderiv ℝ F p (v p) ≠ 0 := fun h => hvn p hp (by rw [hT]; exact h)
      have hN := R2_ne_zero hvp
      set q := fderiv ℝ F p (v p) with hq
      set r := fderiv ℝ F p (V p) with hr
      have h0' : q 0 * r 1 - q 1 * r 0 = 0 := h0
      let c := (q 0 * r 0 + q 1 * r 1) / (q 0 ^ 2 + q 1 ^ 2)
      have h1 : r = c • q := by
        ext i
        fin_cases i
        · change r 0 = c * q 0
          simp only [c]; field_simp; linear_combination (-(q 1)) * h0'
        · change r 1 = c * q 1
          simp only [c]; field_simp; linear_combination (q 0) * h0'
      refine hVn p hp ?_
      have h2 : V p - c • v p ∈ S.tangent p := by
        rw [hT]; change fderiv ℝ F p (V p - c • v p) = 0
        rw [map_sub, map_smul, ← hq, ← hr, h1, sub_self]
      have h3 : V p = (V p - c • v p) + c • v p := by abel
      rw [h3]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h2)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    obtain ⟨U₁, hU₁, hU₁o, hpU₁⟩ := eventually_nhds_iff.1 hev
    refine ⟨U₁ ∩ {y | den y ≠ 0}, hU₁o.inter (isOpen_ne_fun hden.continuous continuous_const),
      ⟨hpU₁, hdenp⟩, ?_⟩
    have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun y => fderiv ℝ F y (V y) i := fun i =>
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp (hF'.clm_apply hV)
    have hFc : ∀ i : Fin 2, ContDiff ℝ ∞ fun y => F y i := fun i =>
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp hF
    let a : Fin 2 → E → ℝ := fun i y => κ y * fderiv ℝ F y (V y) i / den y
    have ha : ∀ i, ContDiffOn ℝ ∞ (a i) (U₁ ∩ {y | den y ≠ 0}) := fun i =>
      (hκ.mul (hc i)).contDiffOn.div hden.contDiffOn fun y hy => hy.2
    refine ⟨fun y => F y 0 * a 1 y - F y 1 * a 0 y,
      ((hFc 0).contDiffOn.mul (ha 1)).sub ((hFc 1).contDiffOn.mul (ha 0)), ?_⟩
    intro y hyK hyU
    obtain ⟨hF0, hTy⟩ := (hU₁ y hyU.1).2 hyK
    have hf0 : ∀ i : Fin 2, F y i = 0 := fun i => by rw [hF0]; rfl
    refine ⟨by simp [hf0], ?_⟩
    have hdF : ∀ i : Fin 2, HasFDerivAt (fun y => F y i)
        ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).comp (fderiv ℝ F y)) y := fun i =>
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp y
        ((hF.differentiable (by simp)) y).hasFDerivAt
    have hda : ∀ i, HasFDerivAt (a i) (fderiv ℝ (a i) y) y := fun i =>
      (((ha i).contDiffAt ((hU₁o.inter (isOpen_ne_fun hden.continuous
        continuous_const)).mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
    have hd := ((hdF 0).mul (hda 1)).sub ((hdF 1).mul (hda 0))
    have hdd : ∀ u, fderiv ℝ (fun y => F y 0 * a 1 y - F y 1 * a 0 y) y u =
        a 1 y * fderiv ℝ F y u 0 - a 0 y * fderiv ℝ F y u 1 := by
      intro u
      have := congrArg (fun L : E →L[ℝ] ℝ => L u) hd.fderiv
      refine this.trans ?_
      simp [hf0]
    have hdy : den y ≠ 0 := hyU.2
    refine ⟨fun u hu => ?_, ?_, ?_⟩
    · have : fderiv ℝ F y u = 0 := by rw [hTy] at hu; exact hu
      rw [hdd, this]; simp
    · rw [hdd]; simp only [a]; ring
    · rw [hdd]; simp only [a]
      have h5 : den y = fderiv ℝ F y (v y) 0 * fderiv ℝ F y (V y) 1 -
        fderiv ℝ F y (v y) 1 * fderiv ℝ F y (V y) 0 := rfl
      have h6 : κ y * (fderiv ℝ F y (V y)) 1 / den y * (fderiv ℝ F y (v y)) 0 -
          κ y * (fderiv ℝ F y (V y)) 0 / den y * (fderiv ℝ F y (v y)) 1 = κ y * (den y / den y) := by
        rw [h5]; ring
      rw [h6, div_self hdy, mul_one]

end Glue

section FlowProps

/-- smooth bounded Lipschitz fields tangent to the two slices -/
structure GoodField (V : E → E) : Prop where
  smooth : ContDiff ℝ ∞ V
  bdd : ∃ L : NNReal, ∀ x, ‖V x‖ ≤ L
  lip : ∃ K : NNReal, LipschitzWith K V
  slice : ∀ x : E, (x.2 = 0 ∨ x.2 = 1) → (V x).2 = 0

/-- flow of a good field -/
structure IsFlow (V : E → E) (φ : ℝ → E → E) : Prop where
  zero : ∀ x, φ 0 x = x
  deriv : ∀ x t, HasDerivAt (fun t => φ t x) (V (φ t x)) t
  add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  smooth : ContDiff ℝ ∞ (fun p : ℝ × E => φ p.1 p.2)

theorem GoodField.exists_flow {V : E → E} (hV : GoodField V) : ∃ φ, IsFlow V φ := by
  obtain ⟨L, hL⟩ := hV.bdd
  obtain ⟨K, hK⟩ := hV.lip
  obtain ⟨φ, h1, h2, h3, h4⟩ := OMA.Aux.exists_flow hV.smooth hL hK
  exact ⟨φ, h1, h2, h3, h4⟩

variable {V : E → E} {φ : ℝ → E → E}

theorem IsFlow.neg_left (h : IsFlow V φ) (s : ℝ) (x : E) : φ (-s) (φ s x) = x := by
  rw [← h.add, neg_add_cancel, h.zero]

theorem IsFlow.neg_right (h : IsFlow V φ) (s : ℝ) (x : E) : φ s (φ (-s) x) = x := by
  rw [← h.add, add_neg_cancel, h.zero]

theorem IsFlow.slice_of (h : IsFlow V φ) (hV : GoodField V) {c : ℝ} (hc : c = 0 ∨ c = 1)
    {x : E} (hx : x.2 = c) (s : ℝ) : (φ s x).2 = c := by
  obtain ⟨L, hL⟩ := hV.bdd
  obtain ⟨K, hK⟩ := hV.lip
  let V' : R3 → R3 := fun y => (V (y, c)).1
  have hK' : LipschitzWith K V' := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := hK.dist_le_mul (a, c) (b, c)
    have h2 : dist (V (a, c)).1 (V (b, c)).1 ≤ dist (V (a, c)) (V (b, c)) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have h3 : dist ((a, c) : E) (b, c) = dist a b := by
      rw [Prod.dist_eq]; simp
    rw [h3] at h1
    exact h2.trans h1
  obtain ⟨β, hβ0, hβ⟩ := exists_global_curve (V := V') (L := L) (K := K)
    (fun y => (norm_fst_le _).trans (hL _)) hK' x.1
  have heq : (fun s => φ s x) = fun s => ((β s, c) : E) := by
    refine ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ => hK.lipschitzOnWith) (fun s => ⟨h.deriv x s, trivial⟩) (fun s => ⟨?_, trivial⟩) ?_
    · have h1 : HasDerivAt (fun s => ((β s, c) : E)) (V' (β s), 0) s :=
        (hβ s).prodMk (hasDerivAt_const s c)
      have h2 : V (β s, c) = (V' (β s), 0) := Prod.ext rfl (hV.slice _ hc)
      rw [h2]; exact h1
    · simp only [h.zero, hβ0]; exact Prod.ext rfl hx
  exact congrArg Prod.snd (congrFun heq s)

theorem IsFlow.slice_iff (h : IsFlow V φ) (hV : GoodField V) {c : ℝ} (hc : c = 0 ∨ c = 1)
    (x : E) (s : ℝ) : (φ s x).2 = c ↔ x.2 = c := by
  refine ⟨fun hx => ?_, fun hx => h.slice_of hV hc hx s⟩
  have := h.slice_of hV hc hx (-s)
  rwa [h.neg_left] at this

theorem IsFlow.slab_of (h : IsFlow V φ) (hV : GoodField V) {x : E} (hx : x ∈ slab) (s : ℝ) :
    φ s x ∈ slab := by
  have hcont : Continuous fun s => (φ s x).2 :=
    continuous_snd.comp (continuous_iff_continuousAt.2 fun t => (h.deriv x t).continuousAt)
  have hpre : IsPreconnected (range fun s => (φ s x).2) := isPreconnected_range hcont
  have h0 : x.2 ∈ range fun s => (φ s x).2 := ⟨0, by simp [h.zero]⟩
  have hs : (φ s x).2 ∈ range fun s => (φ s x).2 := ⟨s, rfl⟩
  constructor
  · by_contra hcon
    push Not at hcon
    obtain ⟨r, hr⟩ := hpre.Icc_subset hs h0 ⟨hcon.le, hx.1⟩
    have h1 := (h.slice_iff hV (Or.inl rfl) x r).1 hr
    exact hcon.ne ((h.slice_iff hV (Or.inl rfl) x s).2 h1)
  · by_contra hcon
    push Not at hcon
    obtain ⟨r, hr⟩ := hpre.Icc_subset h0 hs ⟨hx.2, hcon.le⟩
    have h1 := (h.slice_iff hV (Or.inr rfl) x r).1 hr
    exact hcon.ne' ((h.slice_iff hV (Or.inr rfl) x s).2 h1)

theorem IsFlow.slab_iff (h : IsFlow V φ) (hV : GoodField V) (x : E) (s : ℝ) :
    φ s x ∈ slab ↔ x ∈ slab := by
  refine ⟨fun hx => ?_, fun hx => h.slab_of hV hx s⟩
  have := h.slab_of hV hx (-s)
  rwa [h.neg_left] at this

theorem IsFlow.smooth_at (h : IsFlow V φ) (s : ℝ) : ContDiff ℝ ∞ (φ s) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem IsFlow.hasFDerivAt (h : IsFlow V φ) (s : ℝ) (x : E) :
    HasFDerivAt (φ s) (fderiv ℝ (φ s) x) x :=
  ((h.smooth_at s).differentiable (by simp) x).hasFDerivAt

/-- the differential of the flow preserves the field -/
theorem IsFlow.map_field (h : IsFlow V φ) (s : ℝ) (x : E) :
    fderiv ℝ (φ s) x (V x) = V (φ s x) := by
  have h1 : HasDerivAt (fun t => φ s (φ t x)) (fderiv ℝ (φ s) x (V x)) 0 := by
    have h2 := h.deriv x 0
    rw [h.zero] at h2
    have h3 : HasFDerivAt (φ s) (fderiv ℝ (φ s) x) (φ 0 x) := by
      rw [h.zero]; exact h.hasFDerivAt s x
    exact h3.comp_hasDerivAt (0:ℝ) h2
  have h4 : HasDerivAt (fun t => φ s (φ t x)) (V (φ s x)) 0 := by
    have h5 : (fun t => φ s (φ t x)) = fun t => φ t (φ s x) := by
      funext t; rw [← h.add, ← h.add, add_comm]
    rw [h5]
    have := h.deriv (φ s x) 0
    rwa [h.zero] at this
  exact h1.unique h4

/-- the variational equation -/
theorem IsFlow.variational (h : IsFlow V φ) (hV : ContDiff ℝ ∞ V) (x u : E) (s : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (φ s) x u)
      (fderiv ℝ V (φ s x) (fderiv ℝ (φ s) x u)) s := by
  let f : ℝ × E → E := fun p => φ p.1 p.2
  have hf : ContDiff ℝ ∞ f := h.smooth
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hfd : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p =>
    (hf.differentiable (by simp) p).hasFDerivAt
  have hfd' : ∀ p, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := fun p =>
    (hf'.differentiable (by simp) p).hasFDerivAt
  have hsp : ∀ s z w, fderiv ℝ (φ s) z w = fderiv ℝ f (s, z) (0, w) := by
    intro s z w
    have h1 : HasFDerivAt (φ s) ((fderiv ℝ f (s, z)).comp (.inr ℝ ℝ E)) z :=
      HasFDerivAt.comp z (g := f) (hfd (s, z)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) s z)
    rw [h1.fderiv]; rfl
  have htm : ∀ s z, fderiv ℝ f (s, z) (1, 0) = V (φ s z) := by
    intro s z
    have h0 : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    have h1 : HasDerivAt (fun s => f (s, z)) (fderiv ℝ f (s, z) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, z)) s (hfd (s, z)) h0
    exact h1.unique (h.deriv z s)
  have hsym : fderiv ℝ (fderiv ℝ f) (s, x) (1, 0) (0, u) =
      fderiv ℝ (fderiv ℝ f) (s, x) (0, u) (1, 0) :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) (1, 0) (0, u)
  have h1 : HasDerivAt (fun s => fderiv ℝ f (s, x) (0, u))
      (fderiv ℝ (fderiv ℝ f) (s, x) (1, 0) (0, u)) s := by
    have h2 : HasDerivAt (fun s => fderiv ℝ f (s, x)) (fderiv ℝ (fderiv ℝ f) (s, x) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) s (hfd' (s, x))
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    simpa using h2.clm_apply (hasDerivAt_const s ((0, u) : ℝ × E))
  have h3 : fderiv ℝ (fderiv ℝ f) (s, x) (0, u) (1, 0) =
      fderiv ℝ V (φ s x) (fderiv ℝ (φ s) x u) := by
    have h4 : HasFDerivAt (fun z => fderiv ℝ f (s, z) (1, 0))
        (((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × E)).comp
          (fderiv ℝ (fderiv ℝ f) (s, x))).comp (.inr ℝ ℝ E)) x :=
      HasFDerivAt.comp x (g := fun p => fderiv ℝ f p (1, 0))
        ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × E)).hasFDerivAt.comp (s, x) (hfd' (s, x)))
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
    have h5 : HasFDerivAt (fun z => fderiv ℝ f (s, z) (1, 0))
        ((fderiv ℝ V (φ s x)).comp (fderiv ℝ (φ s) x)) x := by
      have : (fun z => fderiv ℝ f (s, z) (1, 0)) = fun z => V (φ s z) := funext fun z => htm s z
      rw [this]
      exact ((hV.differentiable (by simp) (φ s x)).hasFDerivAt).comp x (h.hasFDerivAt s x)
    exact congrArg (fun L : E →L[ℝ] E => L u) (h4.unique h5)
  rw [← h3, ← hsym]
  have : (fun s => fderiv ℝ (φ s) x u) = fun s => fderiv ℝ f (s, x) (0, u) :=
    funext fun s => hsp s x u
  rw [this]; exact h1

/-- the flow of `h • V` at a zero of `h` where `dh V = 0` -/
theorem shear_flow {V : E → E} {h : E → ℝ} (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    {θ : ℝ → E → E} (hX : GoodField fun x => h x • V x) (hθ : IsFlow (fun x => h x • V x) θ)
    {y : E} (h0 : h y = 0) (h1 : fderiv ℝ h y (V y) = 0) (s : ℝ) :
    θ s y = y ∧ ∀ u, fderiv ℝ (θ s) y u = u + (s * fderiv ℝ h y u) • V y := by
  obtain ⟨K, hK⟩ := hX.lip
  have hfix : ∀ s, θ s y = y := by
    have : (fun s => θ s y) = fun _ => y := by
      refine ODE_solution_unique_univ (v := fun _ => fun x => h x • V x) (s := fun _ => univ)
        (K := K) (t₀ := 0) (fun _ => hK.lipschitzOnWith) (fun s => ⟨hθ.deriv y s, trivial⟩)
        (fun s => ⟨?_, trivial⟩) (hθ.zero y)
      simp only [h0, zero_smul]; exact hasDerivAt_const s y
    exact fun s => congrFun this s
  refine ⟨hfix s, fun u => ?_⟩
  have hD : ∀ w, fderiv ℝ (fun x => h x • V x) y w = (fderiv ℝ h y w) • V y := by
    intro w
    have := ((hh.differentiable (by simp) y).hasFDerivAt).smul
      ((hV.differentiable (by simp) y).hasFDerivAt)
    have h2 := congrArg (fun L : E →L[ℝ] E => L w) this.fderiv
    refine h2.trans ?_
    simp [h0]
  let D := fderiv ℝ (fun x => h x • V x) y
  have : (fun s => fderiv ℝ (θ s) y u) = fun s => u + (s * fderiv ℝ h y u) • V y := by
    refine ODE_solution_unique_univ (v := fun _ => D) (s := fun _ => univ)
      (K := ‖D‖₊) (t₀ := 0) (fun _ => D.lipschitz.lipschitzOnWith)
      (fun s => ⟨?_, trivial⟩) (fun s => ⟨?_, trivial⟩) ?_
    · have := hθ.variational hX.smooth y u s
      rwa [hfix s] at this
    · have h3 : D (u + (s * fderiv ℝ h y u) • V y) = (fderiv ℝ h y u) • V y := by
        rw [map_add, map_smul, hD, hD, h1]; simp
      rw [h3]
      have h4 : HasDerivAt (fun s : ℝ => s * fderiv ℝ h y u) (fderiv ℝ h y u) s := by
        simpa using (hasDerivAt_id s).mul_const (fderiv ℝ h y u)
      exact (h4.smul_const (V y)).const_add u
    · have h5 : θ 0 = id := funext hθ.zero
      simp [h5]
  exact congrFun this s

end FlowProps

section Assembly

theorem goodField_of {V : E → E} (hV : ContDiff ℝ ∞ V) (c : E)
    (hc : HasCompactSupport fun x => V x - c)
    (hs : ∀ x : E, (x.2 = 0 ∨ x.2 = 1) → (V x).2 = 0) : GoodField V := by
  have hW : ContDiff ℝ ∞ fun x => V x - c := hV.sub contDiff_const
  refine ⟨hV, ?_, ?_, hs⟩
  · obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hW.continuous
    refine ⟨(max C 0 + ‖c‖).toNNReal, fun x => ?_⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 : V x = (V x - c) + c := by abel
    calc ‖V x‖ = ‖(V x - c) + c‖ := by rw [← h1]
      _ ≤ ‖V x - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ max C 0 + ‖c‖ := by gcongr; exact (hC x).trans (le_max_left _ _)
  · obtain ⟨K, hK⟩ := hW.lipschitzWith_of_hasCompactSupport hc (by simp)
    refine ⟨K, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have := hK.dist_le_mul a b
    simpa [dist_eq_norm] using this

/-- after a long time the flow has left the ball -/
theorem escape {V : E → E} (hV : ContDiff ℝ ∞ V) {φ : ℝ → E → E} (hφ : IsFlow V φ) {z c : E}
    {R : ℝ} (hR : 0 < R) (hc : ∀ x, R ≤ ‖x‖ → V x = c) (hpos : ∀ x, 0 < ell z (V x)) :
    ∃ T : ℝ, ∀ x, ‖x‖ < R → V (φ T x) = c := by
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > 0, ∀ x, δ ≤ ell z (V x) := by
    have hcont : Continuous fun x => ell z (V x) := (ell z).continuous.comp hV.continuous
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_isMinOn
      ⟨0, by simp; positivity⟩ hcont.continuousOn
    refine ⟨min (ell z (V x₀)) (ell z c), lt_min (hpos _) ?_, fun x => ?_⟩
    · obtain ⟨y, hy⟩ : ∃ y : E, R ≤ ‖y‖ :=
        ⟨(0, R), by rw [Prod.norm_def]; exact (le_abs_self R).trans (le_max_right _ _)⟩
      rw [← hc y hy]; exact hpos y
    · rcases le_or_gt R ‖x‖ with h | h
      · rw [hc x h]; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hx₀ (by simp; linarith))
  have hn : 0 < ‖ell z‖ := by
    rw [norm_pos_iff]; intro h
    have := hpos 0
    rw [h] at this; simp at this
  refine ⟨2 * ‖ell z‖ * R / δ, fun x hx => ?_⟩
  set T := 2 * ‖ell z‖ * R / δ with hT
  have hT0 : 0 ≤ T := by positivity
  have hmono : Monotone fun t => ell z (φ t x) - δ * t := by
    have hd : ∀ t, HasDerivAt (fun t => ell z (φ t x) - δ * t) (ell z (V (φ t x)) - δ) t := by
      intro t
      have h1 : HasDerivAt (fun t => ell z (φ t x)) (ell z (V (φ t x))) t :=
        (ell z).hasFDerivAt.comp_hasDerivAt t (hφ.deriv x t)
      have h2 : HasDerivAt (fun t : ℝ => δ * t) δ t := by
        simpa using (hasDerivAt_id t).const_mul δ
      exact h1.sub h2
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]; linarith [hδV (φ t x)]
  have h1 := hmono hT0
  simp only [hφ.zero, mul_zero, sub_zero] at h1
  have h2 : δ * T = 2 * ‖ell z‖ * R := by rw [hT]; field_simp
  refine hc _ ?_
  by_contra hcon
  push Not at hcon
  have h3 : ell z (φ T x) ≤ ‖ell z‖ * ‖φ T x‖ := (le_abs_self _).trans ((ell z).le_opNorm _)
  have h4 : -(‖ell z‖ * ‖x‖) ≤ ell z x := by
    have := (ell z).le_opNorm x
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (ell z x)]
  have h5 : ‖ell z‖ * ‖φ T x‖ < ‖ell z‖ * R := mul_lt_mul_of_pos_left hcon hn
  have h6 : ‖ell z‖ * ‖x‖ < ‖ell z‖ * R := mul_lt_mul_of_pos_left hx hn
  linarith

end Assembly

section Tools

theorem ell_comm (a b : E) : ell a b = ell b a := by
  rw [ell_apply, ell_apply, real_inner_comm, mul_comm]

theorem ell_self_pos {a : E} (h : a ≠ 0) : 0 < ell a a := by
  rw [ell_apply, real_inner_self_eq_norm_sq]
  by_cases h1 : a.1 = 0
  · have h2 : a.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
    have := mul_self_pos.2 h2
    positivity
  · have := norm_pos_iff.2 h1
    have := mul_self_nonneg a.2
    positivity

theorem ell_vec (m : E →L[ℝ] ℝ) : ell (vec m) = m := by
  refine ContinuousLinearMap.ext fun u => ?_
  have hu : u = ∑ i, u.1 i • ((EuclideanSpace.single i (1:ℝ), 0) : E) + u.2 • ((0, 1) : E) := by
    refine Prod.ext ?_ ?_
    · ext j
      simp [Fin.sum_univ_three]
      fin_cases j <;> simp
    · simp [Fin.sum_univ_three]
  have h1 : m u = ∑ i, u.1 i * m (EuclideanSpace.single i (1:ℝ), 0) + u.2 * m (0, 1) := by
    conv_lhs => rw [hu]
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul]
  rw [h1, ell_apply]
  simp only [vec, Fin.sum_univ_three, inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

theorem ell_contDiff {n : ℕ∞ω} {a b : E → E} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n fun y => ell (a y) (b y) := by
  simp only [ell_apply]
  exact ((contDiff_fst.comp ha).inner ℝ (contDiff_fst.comp hb)).add
    ((contDiff_snd.comp ha).mul (contDiff_snd.comp hb))

theorem ellL_contDiff {n : ℕ∞ω} {a : E → E} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n fun y => ell (a y) := by
  unfold ell
  exact (((innerSL ℝ).contDiff.comp (contDiff_fst.comp ha)).clm_comp contDiff_const).add
    ((contDiff_snd.comp ha).smul contDiff_const)

/-- gluing local smooth solutions of convex conditions -/
theorem exists_smooth_convex {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {t : E → Set G} (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x, ∃ g : E → G, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ g y ∈ t y) :
    ∃ g : E → G, ContDiff ℝ ∞ g ∧ ∀ x, g x ∈ t x := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ E) ht (fun x => by
      obtain ⟨g, hg⟩ := hloc x
      exact ⟨_, hg, g, fun y hy => hy.1.contMDiffAt.contMDiffWithinAt, fun y hy => hy.2⟩)
  exact ⟨g, g.contMDiff.contDiff, hg⟩

/-- smooth reciprocals on a closed set -/
theorem exists_recip {K : Set E} (hK : IsClosed K) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x ∈ K, f x ≠ 0) : ∃ σ : E → ℝ, ContDiff ℝ ∞ σ ∧ ∀ x ∈ K, σ x * f x = 1 := by
  obtain ⟨g, hg, hgt⟩ := exists_smooth_convex (t := fun x => {c : ℝ | x ∈ K → c * f x = 1})
    (fun x a ha b hb s r hs hr hsr hx => by
      have h1 := ha hx
      have h2 := hb hx
      simp only [smul_eq_mul]
      linear_combination s * h1 + r * h2 + hsr) (fun x => by
      by_cases hx : x ∈ K
      · refine ⟨fun y => (f y)⁻¹, ?_⟩
        filter_upwards [hf.continuous.continuousAt.eventually_ne (h0 x hx)] with y hy
        exact ⟨hf.contDiffAt.inv hy, fun _ => inv_mul_cancel₀ hy⟩
      · refine ⟨fun _ => 0, ?_⟩
        filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
        exact ⟨contDiffAt_const, fun h => absurd h hy⟩)
  exact ⟨g, hg, fun x hx => hgt x hx⟩

/-- a nonzero vector orthogonal to a subspace is not in it -/
theorem framing_not_tangent (A : FramedCobordism) :
    ∀ x ∈ A.surface.carrier, A.framing.field x ∉ A.surface.tangent x := fun x hx h =>
  (ell_self_pos (A.framing.ne_zero x hx)).ne' (A.framing.normal x hx _ h)

theorem fderiv_inv_apply {f g : E → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : ∀ x, g (f x) = x) (x u : E) : fderiv ℝ g (f x) (fderiv ℝ f x u) = u := by
  have h1 : HasFDerivAt (fun x => g (f x)) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    ((hg.differentiable (by simp) (f x)).hasFDerivAt).comp x
      (hf.differentiable (by simp) x).hasFDerivAt
  have h2 : (fun x => g (f x)) = id := funext hgf
  rw [h2] at h1
  exact congrArg (fun L : E →L[ℝ] E => L u) (h1.unique (hasFDerivAt_id x))

end Tools

section NormalField

/-- a generic vector is nowhere a multiple of the framing vector (not even horizontally, along the
boundary); no orientation is needed -/
theorem exists_generic' (A : FramedCobordism) : ∃ z : E, z.1 ≠ 0 ∧
    (∀ x ∈ A.surface.carrier, ∀ c : ℝ, z ≠ c • A.framing.field x) ∧
    (∀ x ∈ A.surface.carrier, (x.2 = 0 ∨ x.2 = 1) →
      ∀ c : ℝ, z.1 ≠ c • (A.framing.field x).1) := by
  set S := A.surface
  set v := A.framing.field
  have hv : ContDiff ℝ 1 v := A.framing.smooth.of_le (by exact_mod_cast le_top)
  let B1 : E → Set E := fun y => {z | ∃ c : ℝ, c • v y = z}
  let B2 : E → Set E := fun y => {z | ∃ c : ℝ, c • (v y).1 = z.1}
  let S2 : Set E := {x | x ∈ S.carrier ∧ (x.2 = 0 ∨ x.2 = 1)}
  have hd1 : dimH (⋃ y ∈ S.carrier, B1 y) ≤ (3 : ℕ) := by
    refine dim_cover (Q := R2) (W := ℝ) (by simp) fun p hp => ?_
    obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp
    refine ⟨F, fun q => q.2 • v q.1, hF.of_le (by exact_mod_cast le_top),
      contDiff_snd.smul (hv.comp contDiff_fst), hs, ?_⟩
    have hFp : F p = 0 := (hev.self_of_nhds.2 hp).1
    filter_upwards [hev] with y hy hyS
    exact ⟨(hy.2 hyS).1.trans hFp.symm, fun z hz => hz⟩
  have hd2 : dimH (⋃ y ∈ S2, B2 y) ≤ (3 : ℕ) := by
    refine dim_cover (Q := R2 × ℝ) (W := ℝ × ℝ) (by simp [Module.finrank_prod]) fun p hp => ?_
    obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp.1
    obtain ⟨-, -, -, -, -, htr⟩ := S.regular p hp.1
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
    obtain ⟨t₀, ht₀, ht₀'⟩ := htr hp.2
    refine ⟨fun y => (F y, y.2), fun q => (q.2.1 • (v q.1).1, q.2.2),
      hF1.prodMk contDiff_snd, ?_, ?_, ?_⟩
    · exact ((contDiff_fst.comp contDiff_snd).smul
        (contDiff_fst.comp (hv.comp contDiff_fst))).prodMk (contDiff_snd.comp contDiff_snd)
    · have hfd : HasFDerivAt (fun y : E => (F y, y.2))
          ((fderiv ℝ F p).prod (ContinuousLinearMap.snd ℝ R3 ℝ)) p :=
        ((hF1.differentiable one_ne_zero) p).hasFDerivAt.prodMk hasFDerivAt_snd
      rw [hfd.fderiv]
      rintro ⟨q, s⟩
      obtain ⟨u, hu⟩ := hs q
      have hz : fderiv ℝ F p t₀ = 0 := by
        rw [hT] at ht₀; exact ht₀
      refine ⟨u + ((s - u.2) / t₀.2) • t₀, Prod.ext ?_ ?_⟩
      · change fderiv ℝ F p _ = q
        rw [map_add, map_smul, hz, hu]; simp
      · change (u + ((s - u.2) / t₀.2) • t₀).2 = s
        simp [ht₀']
    · have hFp : F p = 0 := (hev.self_of_nhds.2 hp.1).1
      have hnear : ∀ᶠ y : E in 𝓝 p, |y.2 - p.2| < 1 := by
        have : Continuous fun y : E => |y.2 - p.2| := by fun_prop
        exact this.continuousAt.eventually (gt_mem_nhds (by simp))
      filter_upwards [hev, hnear] with y hy hyn hyS
      have h2 : y.2 = p.2 := by
        rcases hyS.2 with h | h <;> rcases hp.2 with h' | h' <;> rw [h, h'] at hyn ⊢ <;>
          norm_num at hyn
      refine ⟨by rw [(hy.2 hyS.1).1, hFp, h2], ?_⟩
      rintro z ⟨c, hc⟩
      exact ⟨(c, z.2), Prod.ext hc rfl⟩
  have hd3 : dimH (range fun a : ℝ => ((0, a) : E)) ≤ (1 : ℕ) := by
    have : ContDiff ℝ 1 fun a : ℝ => ((0, a) : E) := contDiff_const.prodMk contDiff_id
    simpa using this.dimH_range_le
  have hdense : Dense (((⋃ y ∈ S.carrier, B1 y) ∪ (⋃ y ∈ S2, B2 y)) ∪
      (range fun a : ℝ => ((0, a) : E)))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_union, dimH_union, finrank_E]
    refine max_lt (max_lt (hd1.trans_lt ?_) (hd2.trans_lt ?_)) (hd3.trans_lt ?_) <;> norm_num
  obtain ⟨z, hz⟩ := hdense.nonempty
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists] at hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  exact ⟨z, fun h => h3 ⟨z.2, Prod.ext h.symm rfl⟩, fun x hx c hc => h1 x hx ⟨c, hc.symm⟩,
    fun x hx hx2 c hc => h2 x ⟨hx, hx2⟩ ⟨c, hc.symm⟩⟩

/-- a field orthogonal to the framing along the surface, increasing the height `ell z`, tangent to
the slices, and constant and horizontal far away -/
theorem exists_field' (S : EmbeddedCobordism) {n : E → E} (hn : ContDiff ℝ ∞ n)
    (hn0 : ∀ x ∈ S.carrier, n x ≠ 0) (hnT : ∀ x ∈ S.carrier, ∀ u ∈ S.tangent x, ell (n x) u = 0)
    {z : E} (hz : z.1 ≠ 0) (h1 : ∀ x ∈ S.carrier, ∀ c : ℝ, z ≠ c • n x)
    (h2 : ∀ x ∈ S.carrier, (x.2 = 0 ∨ x.2 = 1) → ∀ c : ℝ, z.1 ≠ c • (n x).1) :
    ∃ (V : E → E) (R : ℝ), ContDiff ℝ ∞ V ∧ 0 < R ∧ (∀ x ∈ S.carrier, ‖x‖ < R) ∧
      (∀ x, R ≤ ‖x‖ → V x = (z.1, 0)) ∧ (∀ x, 0 < ell z (V x)) ∧
      (∀ x ∈ S.carrier, ell (n x) (V x) = 0) ∧
      (∀ x, (x.2 = 0 ∨ x.2 = 1) → (V x).2 = 0) := by
  obtain ⟨R₀, hR₀⟩ := S.isCompact.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0 + 1
  have hRpos : 0 < R := by positivity
  have hR : ∀ x ∈ S.carrier, ‖x‖ < R := fun x hx =>
    lt_of_le_of_lt ((hR₀ x hx).trans (le_max_left _ _)) (lt_add_one _)
  let e0 : E := (z.1, 0)
  have hle : 0 < ell z e0 := by
    simp only [ell_apply, e0, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hz) 2
  let t : E → Set E := fun x => {W | 0 < ell z W ∧ (x ∈ S.carrier → ell (n x) W = 0) ∧
    (R ≤ ‖x‖ → W = e0) ∧ ((x.2 = 0 ∨ x.2 = 1) → W.2 = 0)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x W hW W' hW' s r hs hr hsr
    refine ⟨?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · rw [map_add, map_smul, map_smul]
      exact (convex_Ioi (0:ℝ)) hW.1 hW'.1 hs hr hsr
    · rw [map_add, map_smul, map_smul, hW.2.1 hx, hW'.2.1 hx]; simp
    · rw [hW.2.2.1 hx, hW'.2.2.1 hx, ← add_smul, hsr, one_smul]
    · simp [hW.2.2.2 hx, hW'.2.2.2 hx]
  obtain ⟨V, hV, hVt⟩ := exists_smooth_convex ht (fun p => by
    by_cases hp : p ∈ S.carrier
    · have c3 : ∀ᶠ y in 𝓝 p, ‖y‖ < R := continuous_norm.continuousAt.eventually
        (gt_mem_nhds (hR p hp))
      by_cases hb : p.2 = 0 ∨ p.2 = 1
      · -- boundary points: project inside the slice
        have hn1 : (n p).1 ≠ 0 := by
          intro h0
          obtain ⟨-, -, -, -, -, htr⟩ := S.regular p hp
          obtain ⟨τ, hτ, hτ2⟩ := htr hb
          have h3 := hnT p hp τ hτ
          rw [ell_apply, h0, inner_zero_left, zero_add] at h3
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact hn0 p hp (Prod.ext h0 h4)
          · exact hτ2 h4
        have hns : ContDiff ℝ ∞ fun y => (n y).1 := contDiff_fst.comp hn
        have hq : ContDiff ℝ ∞ fun y => inner ℝ (n y).1 (n y).1 := hns.inner ℝ hns
        have hr : ContDiff ℝ ∞ fun y => inner ℝ (n y).1 z.1 := hns.inner ℝ contDiff_const
        let g : E → E := fun y =>
          (z.1 - (inner ℝ (n y).1 z.1 / inner ℝ (n y).1 (n y).1) • (n y).1, 0)
        have c1 : ∀ᶠ y in 𝓝 p, (n y).1 ≠ 0 := hns.continuous.continuousAt.eventually_ne hn1
        have hgs : ∀ y, (n y).1 ≠ 0 → ContDiffAt ℝ ∞ g y := fun y hy =>
          (contDiffAt_const.sub ((hr.contDiffAt.div hq.contDiffAt
            (inner_self_ne_zero.2 hy)).smul hns.contDiffAt)).prodMk contDiffAt_const
        have horth : ∀ y, (n y).1 ≠ 0 → inner ℝ (n y).1 (g y).1 = 0 := fun y hy => by
          have : inner ℝ (n y).1 (n y).1 ≠ (0:ℝ) := inner_self_ne_zero.2 hy
          simp only [g, inner_sub_right, inner_smul_right]
          rw [div_mul_cancel₀ _ this, sub_self]
        have hpos : 0 < ell z (g p) := by
          have hu : (g p).1 ≠ 0 := fun h => h2 p hp hb _ (sub_eq_zero.1 h)
          have h3 : z.1 = (g p).1 +
              (inner ℝ (n p).1 z.1 / inner ℝ (n p).1 (n p).1) • (n p).1 := by simp [g]
          have h4 : ell z (g p) = inner ℝ (g p).1 (g p).1 := by
            rw [ell_apply]
            conv_lhs => rw [h3]
            rw [inner_add_left, real_inner_smul_left, horth p hn1]; simp [g]
          rw [h4, real_inner_self_eq_norm_sq]
          exact pow_pos (norm_pos_iff.2 hu) 2
        have c2 : ∀ᶠ y in 𝓝 p, 0 < ell z (g y) :=
          ((ell z).continuous.continuousAt.comp (hgs p hn1).continuousAt).eventually
            (lt_mem_nhds hpos)
        refine ⟨g, ?_⟩
        filter_upwards [c1, c2, c3] with y d1 d2 d3
        refine ⟨hgs y d1, d2, fun _ => ?_, fun h => absurd d3 (not_lt.2 h), fun _ => rfl⟩
        rw [ell_apply, horth y d1]; simp [g]
      · -- interior points: project orthogonally
        have hq : ContDiff ℝ ∞ fun y => ell (n y) (n y) := ell_contDiff hn hn
        have hr : ContDiff ℝ ∞ fun y => ell (n y) z := ell_contDiff hn contDiff_const
        let g : E → E := fun y => z - (ell (n y) z / ell (n y) (n y)) • n y
        have c1 : ∀ᶠ y in 𝓝 p, n y ≠ 0 := hn.continuous.continuousAt.eventually_ne (hn0 p hp)
        have hgs : ∀ y, n y ≠ 0 → ContDiffAt ℝ ∞ g y := fun y hy =>
          contDiffAt_const.sub ((hr.contDiffAt.div hq.contDiffAt
            (ell_self_pos hy).ne').smul hn.contDiffAt)
        have horth : ∀ y, n y ≠ 0 → ell (n y) (g y) = 0 := fun y hy => by
          simp only [g, map_sub, map_smul, smul_eq_mul]
          rw [div_mul_cancel₀ _ (ell_self_pos hy).ne', sub_self]
        have hpos : 0 < ell z (g p) := by
          have hu : g p ≠ 0 := fun h => h1 p hp _ (sub_eq_zero.1 h)
          have h3 : z = g p + (ell (n p) z / ell (n p) (n p)) • n p := by simp [g]
          have h4 : ell z (g p) = ell (g p) (g p) := by
            rw [ell_comm]
            conv_lhs => rw [h3]
            rw [map_add, map_smul, ell_comm (g p) (n p), horth p (hn0 p hp)]; simp
          rw [h4]; exact ell_self_pos hu
        have c2 : ∀ᶠ y in 𝓝 p, 0 < ell z (g y) :=
          ((ell z).continuous.continuousAt.comp (hgs p (hn0 p hp)).continuousAt).eventually
            (lt_mem_nhds hpos)
        have c4 : ∀ᶠ y : E in 𝓝 p, ¬ (y.2 = 0 ∨ y.2 = 1) := by
          push Not at hb
          filter_upwards [continuous_snd.continuousAt.eventually_ne hb.1,
            continuous_snd.continuousAt.eventually_ne hb.2] with y d1 d2 h
          exact h.elim d1 d2
        refine ⟨g, ?_⟩
        filter_upwards [c1, c2, c3, c4] with y d1 d2 d3 d4
        exact ⟨hgs y d1, d2, fun _ => horth y d1, fun h => absurd d3 (not_lt.2 h),
          fun h => absurd h d4⟩
    · refine ⟨fun _ => e0, ?_⟩
      filter_upwards [S.isCompact.isClosed.isOpen_compl.mem_nhds hp] with y hy
      exact ⟨contDiffAt_const, hle, fun h => absurd h hy, fun _ => rfl, fun _ => rfl⟩)
  exact ⟨V, R, hV, hRpos, hR, fun x hx => (hVt x).2.2.1 hx, fun x => (hVt x).1,
    fun x hx => (hVt x).2.1 hx, fun x hx => (hVt x).2.2.2 hx⟩

end NormalField

section Corrections

/-- smooth right inverses of a surjective differential -/
theorem smooth_rinv {F : E → R2} (hF : ContDiff ℝ ∞ F) {p : E}
    (hs : Function.Surjective (fderiv ℝ F p)) :
    ∃ R : E → (R2 →L[ℝ] E), ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ R y ∧
      ∀ q, fderiv ℝ F y (R y q) = q := by
  obtain ⟨R₀, hR₀⟩ := (fderiv ℝ F p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hs)
  let R : R2 →L[ℝ] E := LinearMap.toContinuousLinearMap R₀
  let M : E → (R2 →L[ℝ] R2) := fun y => (fderiv ℝ F y).comp R
  have hM : ContDiff ℝ ∞ M := (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have hMp : M p = 1 := ContinuousLinearMap.ext fun q => LinearMap.congr_fun hR₀ q
  have hu : ∀ᶠ y in 𝓝 p, IsUnit (M y) := by
    have : {m : R2 →L[ℝ] R2 | IsUnit m} ∈ 𝓝 (M p) := by
      rw [hMp]; exact Units.isOpen.mem_nhds isUnit_one
    exact hM.continuous.continuousAt.eventually this
  refine ⟨fun y => R.comp (Ring.inverse (M y)), ?_⟩
  filter_upwards [hu] with y hy
  refine ⟨contDiffAt_const.clm_comp ?_, fun q => ?_⟩
  · obtain ⟨u, hu⟩ := hy
    have h2 : ContDiffAt ℝ ∞ (Ring.inverse : (R2 →L[ℝ] R2) → _) (M y) := by
      rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact h2.comp y hM.contDiffAt
  · exact congrArg (fun m : R2 →L[ℝ] R2 => m q) (Ring.mul_inverse_cancel (M y) hy)

/-- a function vanishing on the surface with prescribed conormal differential -/
theorem exists_normal_fun (S : EmbeddedCobordism) {n : E → E} (hn : ContDiff ℝ ∞ n)
    (hnT : ∀ x ∈ S.carrier, ∀ u ∈ S.tangent x, ell (n x) u = 0) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      ∀ y ∈ S.carrier, h y = 0 ∧ fderiv ℝ h y = ell (n y) := by
  refine glue S.isCompact (C := fun y => {ell (n y)}) (fun y => convex_singleton _) fun p hp => ?_
  obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp
  obtain ⟨R, hR⟩ := smooth_rinv hF hs
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hev.and hR)
  have hG : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun y => R y (F y)) y := fun y hy =>
    (hU y hy).2.1.clm_apply hF.contDiffAt
  have hh : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun y => ell (n y) (R y (F y))) y := fun y hy =>
    (ellL_contDiff hn).contDiffAt.clm_apply (hG y hy)
  refine ⟨U, hUo, hpU, fun y => ell (n y) (R y (F y)), fun y hy => (hh y hy).contDiffWithinAt,
    fun y hy hyU => ?_⟩
  obtain ⟨⟨-, h2⟩, h3, h4⟩ := hU y hyU
  obtain ⟨hF0, hTy⟩ := h2 hy
  refine ⟨by simp [hF0], ?_⟩
  have hd1 : HasFDerivAt (fun y => R y (F y)) ((R y).comp (fderiv ℝ F y)) y := by
    have := (h3.differentiableAt (by simp)).hasFDerivAt.clm_apply
      ((hF.differentiable (by simp)) y).hasFDerivAt
    rw [hF0, map_zero, add_zero] at this
    exact this
  have hd2 : HasFDerivAt (fun y => ell (n y) (R y (F y)))
      ((ell (n y)).comp ((R y).comp (fderiv ℝ F y))) y := by
    have := ((ellL_contDiff hn).differentiable (by simp) y).hasFDerivAt.clm_apply hd1
    rw [hF0, map_zero, map_zero, add_zero] at this
    exact this
  refine mem_singleton_iff.2 ?_
  rw [hd2.fderiv]
  refine ContinuousLinearMap.ext fun u => ?_
  have h5 : u - R y (fderiv ℝ F y u) ∈ S.tangent y := by
    rw [hTy]; change fderiv ℝ F y _ = 0; rw [map_sub, h4, sub_self]
  have h6 := hnT y hy _ h5
  rw [map_sub] at h6
  change ell (n y) (R y (fderiv ℝ F y u)) = ell (n y) u
  linarith

/-- a field can be made tangent to the slices by adding vectors tangent to the surface -/
theorem exists_correction (S : EmbeddedCobordism) {M0 : E → E} (hM0 : ContDiff ℝ ∞ M0) :
    ∃ M : E → E, ContDiff ℝ ∞ M ∧ (∀ x ∈ S.carrier, M x - M0 x ∈ S.tangent x) ∧
      ∀ x, (x.2 = 0 ∨ x.2 = 1) → (M x).2 = 0 := by
  obtain ⟨M, hM, hMt⟩ := exists_smooth_convex
    (t := fun x => {m : E | (x ∈ S.carrier → m - M0 x ∈ S.tangent x) ∧
      ((x.2 = 0 ∨ x.2 = 1) → m.2 = 0)}) (fun x a ha b hb s r hs hr hsr => by
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have h1 : s • a + r • b - M0 x = s • (a - M0 x) + r • (b - M0 x) := by
          have : M0 x = (s + r) • M0 x := by rw [hsr, one_smul]
          conv_lhs => rw [this]
          module
        rw [h1]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ha.1 hx))
          (Submodule.smul_mem _ _ (hb.1 hx))
      · simp [ha.2 hx, hb.2 hx]) (fun p => by
    by_cases hp : p ∈ S.carrier
    · by_cases hb : p.2 = 0 ∨ p.2 = 1
      · obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp
        obtain ⟨-, -, -, -, -, htr⟩ := S.regular p hp
        obtain ⟨t₀, ht₀, ht₀'⟩ := htr hb
        obtain ⟨R, hR⟩ := smooth_rinv hF hs
        let τ : E → E := fun y => t₀ - R y (fderiv ℝ F y t₀)
        have hτs : ∀ y, ContDiffAt ℝ ∞ R y → ContDiffAt ℝ ∞ τ y := fun y hy =>
          contDiffAt_const.sub (hy.clm_apply
            ((hF.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply contDiffAt_const))
        have hτp : τ p = t₀ := by
          have : fderiv ℝ F p t₀ = 0 := by rw [hT] at ht₀; exact ht₀
          simp [τ, this]
        have c1 : ∀ᶠ y in 𝓝 p, (τ y).2 ≠ 0 :=
          (continuous_snd.continuousAt.comp (hτs p hR.self_of_nhds.1).continuousAt).eventually_ne
            (by change (τ p).2 ≠ 0; rw [hτp]; exact ht₀')
        refine ⟨fun y => M0 y - ((M0 y).2 / (τ y).2) • τ y, ?_⟩
        filter_upwards [hev, hR, c1] with y d1 d2 d3
        have hτy := hτs y d2.1
        refine ⟨hM0.contDiffAt.sub (((contDiff_snd.contDiffAt.comp y hM0.contDiffAt).div
          (contDiff_snd.contDiffAt.comp y hτy) d3).smul hτy), fun hy => ?_, fun _ => ?_⟩
        · have h1 : τ y ∈ S.tangent y := by
            rw [(d1.2 hy).2]; change fderiv ℝ F y _ = 0
            rw [map_sub, d2.2, sub_self]
          rw [sub_sub_cancel_left]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ h1)
        · simp [d3]
      · have c4 : ∀ᶠ y : E in 𝓝 p, ¬ (y.2 = 0 ∨ y.2 = 1) := by
          push Not at hb
          filter_upwards [continuous_snd.continuousAt.eventually_ne hb.1,
            continuous_snd.continuousAt.eventually_ne hb.2] with y d1 d2 h
          exact h.elim d1 d2
        refine ⟨M0, ?_⟩
        filter_upwards [c4] with y d4
        exact ⟨hM0.contDiffAt, fun _ => by rw [sub_self]; exact Submodule.zero_mem _,
          fun h => absurd h d4⟩
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [S.isCompact.isClosed.isOpen_compl.mem_nhds hp] with y hy
      exact ⟨contDiffAt_const, fun h => absurd h hy, fun _ => rfl⟩)
  exact ⟨M, hM, fun x hx => (hMt x).1 hx, fun x hx => (hMt x).2 hx⟩

end Corrections

section Moved

theorem exists_moved_surface (S : EmbeddedCobordism) (H : AmbientIsotopy) :
    ∃ S' : EmbeddedCobordism, S'.carrier = H.toFun 1 '' S.carrier ∧
      ∀ y, S'.tangent y = (S.tangent (H.invFun 1 y)).map
        (fderiv ℝ (H.toFun 1) (H.invFun 1 y)).toLinearMap := by
  let f := H.toFun 1
  let g := H.invFun 1
  have hf : ContDiff ℝ ∞ f := H.smooth_toFun.comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ g := H.smooth_invFun.comp (contDiff_const.prodMk contDiff_id)
  have hgf : ∀ x, g (f x) = x := H.left_inv 1
  have hfg : ∀ x, f (g x) = x := H.right_inv 1
  have hfd : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x =>
    (hf.differentiable (by simp) x).hasFDerivAt
  have hgd : ∀ x, HasFDerivAt g (fderiv ℝ g x) x := fun x =>
    (hg.differentiable (by simp) x).hasFDerivAt
  have hLL : ∀ y w, fderiv ℝ f (g y) (fderiv ℝ g y w) = w := by
    intro y w
    have h1 : HasFDerivAt (fun y => f (g y)) ((fderiv ℝ f (g y)).comp (fderiv ℝ g y)) y :=
      (hfd (g y)).comp y (hgd y)
    have h2 : (fun y => f (g y)) = id := funext hfg
    rw [h2] at h1
    exact congrArg (fun L : E →L[ℝ] E => L w) (h1.unique (hasFDerivAt_id y))
  have hLL' : ∀ y w, fderiv ℝ g y (fderiv ℝ f (g y) w) = w := by
    intro y w
    have h0 : HasFDerivAt g (fderiv ℝ g y) (f (g y)) := by rw [hfg]; exact hgd y
    have h1 : HasFDerivAt (fun x => g (f x)) ((fderiv ℝ g y).comp (fderiv ℝ f (g y))) (g y) :=
      h0.comp (g y) (hfd (g y))
    have h2 : (fun y => g (f y)) = id := funext hgf
    rw [h2] at h1
    exact congrArg (fun L : E →L[ℝ] E => L w) (h1.unique (hasFDerivAt_id (g y)))
  have hmem : ∀ y, y ∈ f '' S.carrier ↔ g y ∈ S.carrier := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hgf]; exact hx
    · exact fun h => ⟨g y, h, hfg y⟩
  have hslab : ∀ y, g y ∈ slab ↔ y ∈ slab := by
    intro y
    have h1 := H.slab_iff 1 (g y)
    have h2 : H.toFun 1 (g y) = y := hfg y
    rw [h2] at h1; exact h1.symm
  let S' : EmbeddedCobordism :=
    { carrier := f '' S.carrier
      isCompact := S.isCompact.image hf.continuous
      subset_slab := by
        intro y hy
        exact (hslab y).1 (S.subset_slab ((hmem y).1 hy))
      tangent := fun y => (S.tangent (g y)).map (fderiv ℝ f (g y)).toLinearMap
      regular := by
        rintro y hy
        obtain ⟨F, hF, hs, h1, h2, h3⟩ := S.regular (g y) ((hmem y).1 hy)
        have hcomp : ∀ y', fderiv ℝ (fun y => F (g y)) y' =
            (fderiv ℝ F (g y')).comp (fderiv ℝ g y') := fun y' =>
          (((hF.differentiable (by simp) (g y')).hasFDerivAt).comp y' (hgd y')).fderiv
        have htend : Tendsto g (𝓝 y) (𝓝 (g y)) := hg.continuous.continuousAt
        refine ⟨fun y => F (g y), hF.comp hg, ?_, ?_, ?_, ?_⟩
        · rw [hcomp]
          intro q
          obtain ⟨u, hu⟩ := hs q
          exact ⟨fderiv ℝ f (g y) u, by
            change fderiv ℝ F (g y) (fderiv ℝ g y (fderiv ℝ f (g y) u)) = q
            rw [hLL', hu]⟩
        · filter_upwards [htend.eventually h1] with y' hy'
          rw [hmem, hy', hslab]
        · filter_upwards [htend.eventually h2] with y' hy' hyS
          rw [hy' ((hmem y').1 hyS), hcomp]
          ext w
          simp only [Submodule.mem_map, LinearMap.mem_ker]
          constructor
          · rintro ⟨u, hu, rfl⟩
            change fderiv ℝ F (g y') (fderiv ℝ g y' (fderiv ℝ f (g y') u)) = 0
            rw [hLL']; exact hu
          · intro hw
            exact ⟨fderiv ℝ g y' w, hw, hLL y' w⟩
        · intro hb
          have hsl : ∀ c : ℝ, (c = 0 ∨ c = 1) → ∀ q : E, q.2 = c → (g q).2 = c := by
            intro c hc q hq
            have h2 : H.toFun 1 (g q) = q := hfg q
            rcases hc with rfl | rfl
            · exact (H.bottom_iff 1 (g q)).1 (by rw [h2]; exact hq)
            · exact (H.top_iff 1 (g q)).1 (by rw [h2]; exact hq)
          have hb' : (g y).2 = 0 ∨ (g y).2 = 1 := by
            rcases hb with h | h
            · exact Or.inl (hsl 0 (Or.inl rfl) y h)
            · exact Or.inr (hsl 1 (Or.inr rfl) y h)
          obtain ⟨u, hu, hu2⟩ := h3 hb'
          refine ⟨fderiv ℝ f (g y) u, ⟨u, hu, rfl⟩, fun h0 => hu2 ?_⟩
          set w := fderiv ℝ f (g y) u with hw
          have hline : ∀ s : ℝ, (g (y + s • w)).2 = (g y).2 := by
            intro s
            have h5 : (y + s • w).2 = y.2 := by simp [h0]
            rcases hb with h | h
            · rw [hsl 0 (Or.inl rfl) y h]; exact hsl 0 (Or.inl rfl) _ (h5.trans h)
            · rw [hsl 1 (Or.inr rfl) y h]; exact hsl 1 (Or.inr rfl) _ (h5.trans h)
          have hd1 : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
            simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
          have hgd0 : HasFDerivAt g (fderiv ℝ g y) (y + (0:ℝ) • w) := by
            simpa using hgd y
          have hd2 : HasDerivAt (fun s : ℝ => g (y + s • w)) (fderiv ℝ g y w) 0 :=
            hgd0.comp_hasDerivAt (0:ℝ) hd1
          have hd3 : HasDerivAt (fun s : ℝ => (g (y + s • w)).2) (fderiv ℝ g y w).2 0 :=
            HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => g (y + s • w)) (0:ℝ)
              (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ R3 ℝ)) hd2
          have hd4 : HasDerivAt (fun s : ℝ => (g (y + s • w)).2) 0 0 := by
            rw [funext hline]; exact hasDerivAt_const _ _
          have h6 := hd3.unique hd4
          rw [hw, hLL'] at h6
          exact h6 }
  exact ⟨S', rfl, fun _ => rfl⟩

end Moved

section Orientability

theorem det_continuous : Continuous fun v : Fin 4 → E => b4.det v := by
  simp only [Module.Basis.det_apply]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : Continuous fun x : E => b4.repr x i :=
    (((LinearMap.proj i).comp b4.equivFun.toLinearMap : E →ₗ[ℝ] ℝ)).continuous_of_finiteDimensional
  simp only [Module.Basis.toMatrix_apply]
  exact h.comp (continuous_apply j)

/-- the determinant as a continuous alternating form -/
noncomputable def W4 : E [⋀^Fin 4]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap := ⟨b4.det.toMultilinearMap, det_continuous⟩
    map_eq_zero_of_eq' := b4.det.map_eq_zero_of_eq' }

theorem W4_apply (v : Fin 4 → E) : W4 v = b4.det v := rfl

/-- a surface framed by an immersed diagram is orientable -/
theorem orientable_of_diagram {B : FramedCobordism} (h : B.IsDiagramFramed) :
    B.surface.Orientable := by
  obtain ⟨e, he, hB⟩ := h
  set S := B.surface
  set n := B.framing.field with hn
  let e0 : E := (e, 0)
  refine ⟨fun y => (W4.curryLeft (n y)).curryLeft e0, ?_, fun y hy => ?_⟩
  · have h1 : Continuous fun y => W4.curryLeft (n y) :=
      W4.curryLeft.continuous.comp B.framing.smooth.continuous
    have h2 : Continuous fun y => (W4.curryLeft (n y)).curryLeft :=
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 2)).continuous.comp h1
    exact (h2.clm_apply continuous_const).continuousOn
  · obtain ⟨hne, heT⟩ := hB y hy
    have hrk := finrank_tangent S hy
    let bs : Module.Basis (Fin 2) ℝ (S.tangent y) := Module.finBasisOfFinrankEq ℝ _ hrk
    refine ⟨bs 0, (bs 0).2, bs 1, (bs 1).2, ?_⟩
    change W4 ![n y, e0, bs 0, bs 1] ≠ 0
    have hli2 : LinearIndependent ℝ ![(bs 0 : E), (bs 1 : E)] := by
      have h1 := bs.linearIndependent.map' (S.tangent y).subtype (Submodule.ker_subtype _)
      have h2 : ![(bs 0 : E), (bs 1 : E)] = (S.tangent y).subtype ∘ bs := by
        funext i; fin_cases i <;> rfl
      rw [h2]; exact h1
    have hspan : Submodule.span ℝ (range ![(bs 0 : E), (bs 1 : E)]) ≤ S.tangent y := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (bs 0).2
      · exact (bs 1).2
    have hli3 : LinearIndependent ℝ ![e0, (bs 0 : E), (bs 1 : E)] :=
      hli2.finCons fun hmem => heT (hspan hmem)
    have hle : Submodule.span ℝ (range ![e0, (bs 0 : E), (bs 1 : E)]) ≤
        LinearMap.ker (ell (n y)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change ell (n y) _ = 0
      fin_cases i
      · change ell (n y) e0 = 0
        rw [ell_apply, real_inner_comm]
        simpa [e0] using hne
      · exact B.framing.normal y hy _ (bs 0).2
      · exact B.framing.normal y hy _ (bs 1).2
    have hli4 : LinearIndependent ℝ ![n y, e0, (bs 0 : E), (bs 1 : E)] :=
      hli3.finCons fun hmem =>
        (ell_self_pos (B.framing.ne_zero y hy)).ne' (hle hmem)
    rw [W4_apply]
    exact ((Module.Basis.is_basis_iff_det b4).1
      ⟨hli4, hli4.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero

/-- orientability is invariant under isotopy -/
theorem orientable_of_isotopic {A B : FramedCobordism} (h : A.Isotopic B)
    (hB : B.surface.Orientable) : A.surface.Orientable := by
  obtain ⟨H, hc, hH⟩ := h
  obtain ⟨om, hom, hne⟩ := hB
  have hf : ContDiff ℝ ∞ (H.toFun 1) := H.smooth_toFun.comp (contDiff_const.prodMk contDiff_id)
  have hmem : ∀ x ∈ A.surface.carrier, H.toFun 1 x ∈ B.surface.carrier := fun x hx => by
    rw [← hc]; exact ⟨x, hx, rfl⟩
  refine ⟨fun x => (om (H.toFun 1 x)).compContinuousLinearMap (fderiv ℝ (H.toFun 1) x), ?_,
    fun x hx => ?_⟩
  · have h1 : ContinuousOn (fun x => om (H.toFun 1 x)) A.surface.carrier :=
      hom.comp hf.continuous.continuousOn hmem
    have h2 : Continuous fun x => ContinuousAlternatingMap.compContinuousLinearMapCLM
        (𝕜 := ℝ) (F := ℝ) (ι := Fin 2) (fderiv ℝ (H.toFun 1) x) :=
      ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
        (hf.continuous_fderiv (by simp))
    exact h2.continuousOn.clm_apply h1
  · obtain ⟨a, ha, b, hb, hab⟩ := hne _ (hmem x hx)
    rw [(hH x hx).1] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    refine ⟨a', ha', b', hb', ?_⟩
    have h3 : (fderiv ℝ (H.toFun 1) x : E → E) ∘ ![a', b'] =
        ![(fderiv ℝ (H.toFun 1) x).toLinearMap a', (fderiv ℝ (H.toFun 1) x).toLinearMap b'] := by
      funext i; fin_cases i <;> rfl
    change om (H.toFun 1 x) ((fderiv ℝ (H.toFun 1) x : E → E) ∘ ![a', b']) ≠ 0
    rw [h3]; exact hab

end Orientability

section Oriented

theorem exists_generic (A : FramedCobordism) : ∃ z : E, z.1 ≠ 0 ∧
    (∀ x ∈ A.surface.carrier,
      ∃ w ∈ A.surface.tangent x ⊔ Submodule.span ℝ {A.framing.field x}, ell z w ≠ 0) ∧
    (∀ x ∈ A.surface.carrier, (x.2 = 0 ∨ x.2 = 1) →
      ∃ w ∈ A.surface.tangent x ⊔ Submodule.span ℝ {A.framing.field x},
        w.2 = 0 ∧ ell z w ≠ 0) := by
  set S := A.surface
  set v := A.framing.field
  have hv : ContDiff ℝ ∞ v := A.framing.smooth
  let B1 : E → Set E := fun y => {z | ∀ w ∈ S.tangent y ⊔ Submodule.span ℝ {v y}, ell z w = 0}
  let B2 : E → Set E := fun y =>
    {z | ∀ w ∈ S.tangent y ⊔ Submodule.span ℝ {v y}, w.2 = 0 → ell z w = 0}
  let S2 : Set E := {x | x ∈ S.carrier ∧ (x.2 = 0 ∨ x.2 = 1)}
  have hd1 : dimH (⋃ y ∈ S.carrier, B1 y) ≤ (3 : ℕ) := by
    refine dim_cover (Q := R2) (W := ℝ) (by simp) fun p hp => ?_
    obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp
    have hF' : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_cast)
    refine ⟨F, fun q => q.2 • vec (Mc (fderiv ℝ F q.1) (v q.1)),
      hF.of_le (by exact_mod_cast le_top), ?_, hs, ?_⟩
    · exact contDiff_snd.smul ((vec_contDiff (Mc_contDiff hF'
        (hv.of_le (by exact_mod_cast le_top)))).comp contDiff_fst)
    · have hFp : F p = 0 := (hev.self_of_nhds.2 hp).1
      filter_upwards [hev] with y hy hyS
      obtain ⟨h0, hTy⟩ := hy.2 hyS
      refine ⟨h0.trans hFp.symm, fun z hz => ?_⟩
      have hvy : fderiv ℝ F y (v y) ≠ 0 := fun h => framing_not_tangent A y hyS (by
        change v y ∈ S.tangent y
        rw [hTy]; exact h)
      obtain ⟨r, hr⟩ := covector_unique hy.1 hvy (l := ell z)
        (fun u hu => hz u (Submodule.mem_sup_left (by rw [hTy]; exact hu)))
        (hz _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      exact ⟨r, by rw [← vec_smul, ← hr, vec_ell]⟩
  have hd2 : dimH (⋃ y ∈ S2, B2 y) ≤ (3 : ℕ) := by
    refine dim_cover (Q := R2 × ℝ) (W := ℝ × ℝ) (by simp [Module.finrank_prod]) fun p hp => ?_
    obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp.1
    obtain ⟨-, -, -, -, -, htr⟩ := S.regular p hp.1
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
    have hF' : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_cast)
    obtain ⟨t₀, ht₀, ht₀'⟩ := htr hp.2
    refine ⟨fun y => (F y, y.2), fun q => q.2.1 • vec (Mc (fderiv ℝ F q.1) (v q.1)) + (0, q.2.2),
      hF1.prodMk contDiff_snd, ?_, ?_, ?_⟩
    · exact ((contDiff_fst.comp contDiff_snd).smul ((vec_contDiff (Mc_contDiff hF'
        (hv.of_le (by exact_mod_cast le_top)))).comp contDiff_fst)).add
        (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
    · have hfd : HasFDerivAt (fun y : E => (F y, y.2))
          ((fderiv ℝ F p).prod (ContinuousLinearMap.snd ℝ R3 ℝ)) p :=
        ((hF1.differentiable one_ne_zero) p).hasFDerivAt.prodMk hasFDerivAt_snd
      rw [hfd.fderiv]
      rintro ⟨q, s⟩
      obtain ⟨u, hu⟩ := hs q
      have hz : fderiv ℝ F p t₀ = 0 := by
        rw [hT] at ht₀; exact ht₀
      refine ⟨u + ((s - u.2) / t₀.2) • t₀, Prod.ext ?_ ?_⟩
      · change fderiv ℝ F p _ = q
        rw [map_add, map_smul, hz, hu]; simp
      · change (u + ((s - u.2) / t₀.2) • t₀).2 = s
        simp [ht₀']
    · have hFp : F p = 0 := (hev.self_of_nhds.2 hp.1).1
      have hnear : ∀ᶠ y : E in 𝓝 p, |y.2 - p.2| < 1 := by
        have : Continuous fun y : E => |y.2 - p.2| := by fun_prop
        exact this.continuousAt.eventually (gt_mem_nhds (by simp))
      -- transversality persists
      have htr' : ∀ y ∈ S2, ∃ t ∈ S.tangent y, t.2 ≠ 0 := fun y hy => by
        obtain ⟨-, -, -, -, -, h⟩ := S.regular y hy.1
        exact h hy.2
      filter_upwards [hev, hnear] with y hy hyn hyS
      obtain ⟨h0, hTy⟩ := hy.2 hyS.1
      have h2 : y.2 = p.2 := by
        rcases hyS.2 with h | h <;> rcases hp.2 with h' | h' <;> rw [h, h'] at hyn ⊢ <;>
          norm_num at hyn
      refine ⟨by rw [h0, hFp, h2], fun z hz => ?_⟩
      have hvy : fderiv ℝ F y (v y) ≠ 0 := fun h => framing_not_tangent A y hyS.1 (by
        change v y ∈ S.tangent y
        rw [hTy]; exact h)
      obtain ⟨t, ht, ht2⟩ := htr' y hyS
      let a : ℝ := ell z t / t.2
      have key : ∀ w ∈ S.tangent y ⊔ Submodule.span ℝ {v y}, ell (z - (0, a)) w = 0 := by
        intro w hw
        have h3 := hz (w - (w.2 / t.2) • t)
          (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (Submodule.mem_sup_left ht)))
          (by simp [ht2])
        rw [map_sub, map_smul, smul_eq_mul] at h3
        have h4 : ell (z - (0, a)) w = ell z w - a * w.2 := by
          simp [ell_apply]; ring
        rw [h4]; simp only [a]
        have : ell z t / t.2 * w.2 = w.2 / t.2 * ell z t := by ring
        rw [this]; exact h3
      obtain ⟨r, hr⟩ := covector_unique hy.1 hvy (l := ell (z - (0, a)))
        (fun u hu => key u (Submodule.mem_sup_left (by rw [hTy]; exact hu)))
        (key _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      refine ⟨(r, a), ?_⟩
      change r • vec (Mc (fderiv ℝ F y) (v y)) + (0, a) = z
      rw [← vec_smul, ← hr, vec_ell]; simp
  have hd3 : dimH (range fun a : ℝ => ((0, a) : E)) ≤ (1 : ℕ) := by
    have : ContDiff ℝ 1 fun a : ℝ => ((0, a) : E) := contDiff_const.prodMk contDiff_id
    simpa using this.dimH_range_le
  have hdense : Dense (((⋃ y ∈ S.carrier, B1 y) ∪ (⋃ y ∈ S2, B2 y)) ∪
      (range fun a : ℝ => ((0, a) : E)))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_union, dimH_union, finrank_E]
    refine max_lt (max_lt (hd1.trans_lt ?_) (hd2.trans_lt ?_)) (hd3.trans_lt ?_) <;> norm_num
  obtain ⟨z, hz⟩ := hdense.nonempty
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists] at hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  refine ⟨z, fun h => h3 ⟨z.2, Prod.ext h.symm rfl⟩, fun x hx => ?_, fun x hx hx2 => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact h1 x hx hcon
  · by_contra hcon
    push Not at hcon
    exact h2 x ⟨hx, hx2⟩ hcon

theorem Pset_open (S : EmbeddedCobordism) {om : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hom : ContinuousOn om S.carrier)
    (hne : ∀ x ∈ S.carrier, ∃ a ∈ S.tangent x, ∃ b ∈ S.tangent x, om x ![a, b] ≠ 0)
    {v u : E → E} {p : E} (hv : ContinuousAt v p) (hu : ContinuousAt u p) (hp : p ∈ S.carrier)
    (hup : u p ∈ Pset (S.tangent p) (om p) (v p)) :
    ∀ᶠ y in 𝓝 p, y ∈ S.carrier → u y ∈ Pset (S.tangent y) (om y) (v y) := by
  obtain ⟨F, hF, hs, hT, hev⟩ := reg S hp
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := exists_pos_frame (hne p hp)
  have hframe := (local_frame (A := fderiv ℝ F)
    (hF.continuous_fderiv (by simp)).continuousAt hs).2
  obtain ⟨a, hac, hap, haker⟩ := hframe a₀ (by rw [hT] at ha₀; exact ha₀)
  obtain ⟨b, hbc, hbp, hbker⟩ := hframe b₀ (by rw [hT] at hb₀; exact hb₀)
  have h1 : ∀ᶠ y in 𝓝[S.carrier] p, 0 < om y ![a y, b y] := by
    have hvec : ContinuousAt (fun y => ![a y, b y]) p := by
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact hac
      · exact hbc
    have hc : ContinuousWithinAt (fun y => om y ![a y, b y]) S.carrier p := by
      have h2 : Continuous fun q : (E [⋀^Fin 2]→L[ℝ] ℝ) × (Fin 2 → E) => q.1 q.2 := by
        fun_prop
      exact h2.continuousAt.comp_continuousWithinAt
        ((hom p hp).prodMk hvec.continuousWithinAt)
    refine hc.eventually (lt_mem_nhds ?_)
    change 0 < om p ![a p, b p]
    rw [hap, hbp]; exact hab
  have h2 : ∀ᶠ y in 𝓝 p, 0 < D4 (a y) (b y) (v y) (u y) := by
    have hc : ContinuousAt (fun y => D4 (a y) (b y) (v y) (u y)) p :=
      D4_continuous.continuousAt.comp (f := fun y => (a y, b y, v y, u y))
        (hac.prodMk (hbc.prodMk (hv.prodMk hu)))
    refine hc.eventually (lt_mem_nhds ?_)
    change 0 < D4 (a p) (b p) (v p) (u p)
    rw [hap, hbp]; exact hup a₀ ha₀ b₀ hb₀ hab
  filter_upwards [hev, eventually_nhdsWithin_iff.1 h1, h2, haker, hbker] with y q1 q2 q3 q4 q5 hyS
  have hTy := (q1.2 hyS).2
  exact mem_Pset_of (finrank_tangent S hyS) (by rw [hTy]; exact q4) (by rw [hTy]; exact q5)
    (q2 hyS) q3

/-- pointwise existence of a good direction -/
theorem exists_direction (S : EmbeddedCobordism) {om : E [⋀^Fin 2]→L[ℝ] ℝ} {v x z : E}
    (hx : x ∈ S.carrier) (hne : ∃ a ∈ S.tangent x, ∃ b ∈ S.tangent x, om ![a, b] ≠ 0)
    (hv : v ∉ S.tangent x)
    (h1 : ∃ w ∈ S.tangent x ⊔ Submodule.span ℝ {v}, ell z w ≠ 0)
    (h2 : (x.2 = 0 ∨ x.2 = 1) →
      ∃ w ∈ S.tangent x ⊔ Submodule.span ℝ {v}, w.2 = 0 ∧ ell z w ≠ 0) :
    ∃ u ∈ Pset (S.tangent x) om v, 0 < ell z u ∧ ((x.2 = 0 ∨ x.2 = 1) → u.2 = 0) := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := exists_pos_frame hne
  obtain ⟨u₁, hu₁⟩ := exists_D4_pos ha₀ hb₀ hab hv
  have hrk := finrank_tangent S hx
  have hkT : ∀ w ∈ S.tangent x, D4u a₀ b₀ v w = 0 := by
    intro w hw
    obtain ⟨α, β, rfl⟩ := mem_pair hrk (omB_self om) ha₀ hb₀ (ne_of_gt hab) hw
    have e1 : D4 a₀ b₀ v a₀ = 0 := D4_eq_zero (i := 0) (j := 3) (by decide) rfl
    have e2 : D4 a₀ b₀ v b₀ = 0 := D4_eq_zero (i := 1) (j := 3) (by decide) rfl
    rw [map_add, map_smul, map_smul, D4u_apply, D4u_apply, e1, e2]; simp
  have hkill : ∀ w ∈ S.tangent x ⊔ Submodule.span ℝ {v}, D4u a₀ b₀ v w = 0 := by
    intro w hw
    obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
    have e3 : D4 a₀ b₀ v v = 0 := D4_eq_zero (i := 2) (j := 3) (by decide) rfl
    rw [map_add, map_smul, hkT t ht, D4u_apply, e3]; simp
  -- a first direction, tangent to the slices when needed
  obtain ⟨u₂, hu₂, hu₂'⟩ : ∃ u, 0 < D4u a₀ b₀ v u ∧ ((x.2 = 0 ∨ x.2 = 1) → u.2 = 0) := by
    by_cases hb : x.2 = 0 ∨ x.2 = 1
    · obtain ⟨-, -, -, -, -, htr⟩ := S.regular x hx
      obtain ⟨t, ht, ht2⟩ := htr hb
      refine ⟨u₁ - (u₁.2 / t.2) • t, ?_, fun _ => by simp [ht2]⟩
      rw [map_sub, map_smul, hkT t ht]; simpa [D4u_apply] using hu₁
    · exact ⟨u₁, hu₁, fun h => absurd h hb⟩
  obtain ⟨w, hw, hw2, hwz⟩ : ∃ w ∈ S.tangent x ⊔ Submodule.span ℝ {v},
      ((x.2 = 0 ∨ x.2 = 1) → w.2 = 0) ∧ ell z w ≠ 0 := by
    by_cases hb : x.2 = 0 ∨ x.2 = 1
    · obtain ⟨w, hw, h3, h4⟩ := h2 hb
      exact ⟨w, hw, fun _ => h3, h4⟩
    · obtain ⟨w, hw, h4⟩ := h1
      exact ⟨w, hw, fun h => absurd h hb, h4⟩
  refine ⟨u₂ + ((1 - ell z u₂) / ell z w) • w, ?_, ?_, fun hb => ?_⟩
  · refine mem_Pset_of hrk ha₀ hb₀ hab ?_
    rw [← D4u_apply, map_add, map_smul, hkill w hw]; simpa using hu₂
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwz]; norm_num
  · simp [hu₂' hb, hw2 hb]

def VW (x W : E) : E := (W.1, (x.2 * (1 - x.2)) * W.2)

theorem VW_comb (x W W' : E) (s t : ℝ) : VW x (s • W + t • W') = s • VW x W + t • VW x W' := by
  refine Prod.ext rfl ?_
  simp only [VW, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

theorem VW_continuous (W : E) : Continuous fun x => VW x W := by unfold VW; fun_prop

theorem exists_field (S : EmbeddedCobordism) {om : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hom : ContinuousOn om S.carrier)
    (hne : ∀ x ∈ S.carrier, ∃ a ∈ S.tangent x, ∃ b ∈ S.tangent x, om x ![a, b] ≠ 0)
    {v : E → E} (hv : Continuous v) (hvn : ∀ x ∈ S.carrier, v x ∉ S.tangent x) {z : E}
    (hz : z.1 ≠ 0)
    (h1 : ∀ x ∈ S.carrier, ∃ w ∈ S.tangent x ⊔ Submodule.span ℝ {v x}, ell z w ≠ 0)
    (h2 : ∀ x ∈ S.carrier, (x.2 = 0 ∨ x.2 = 1) →
      ∃ w ∈ S.tangent x ⊔ Submodule.span ℝ {v x}, w.2 = 0 ∧ ell z w ≠ 0) :
    ∃ (V : E → E) (R : ℝ), ContDiff ℝ ∞ V ∧ 0 < R ∧ (∀ x ∈ S.carrier, ‖x‖ < R) ∧
      (∀ x, R ≤ ‖x‖ → V x = (z.1, 0)) ∧ (∀ x, 0 < ell z (V x)) ∧
      (∀ x ∈ S.carrier, V x ∈ Pset (S.tangent x) (om x) (v x)) ∧
      (∀ x, (x.2 = 0 ∨ x.2 = 1) → (V x).2 = 0) := by
  obtain ⟨R₀, hR₀⟩ := S.isCompact.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0 + 1
  have hRpos : 0 < R := by positivity
  have hR : ∀ x ∈ S.carrier, ‖x‖ < R := fun x hx =>
    lt_of_le_of_lt ((hR₀ x hx).trans (le_max_left _ _)) (lt_add_one _)
  let e0 : E := (z.1, 0)
  have hVe : ∀ x, VW x e0 = e0 := fun x => by simp [VW, e0]
  have hle : 0 < ell z e0 := by
    simp only [ell_apply, e0, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hz) 2
  let t : E → Set E := fun x => {W | 0 < ell z (VW x W) ∧
    (x ∈ S.carrier → VW x W ∈ Pset (S.tangent x) (om x) (v x)) ∧ (R ≤ ‖x‖ → W = e0)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x W hW W' hW' s r hs hr hsr
    refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
    · rw [VW_comb, map_add, map_smul, map_smul]
      exact (convex_Ioi (0:ℝ)) hW.1 hW'.1 hs hr hsr
    · rw [VW_comb]
      exact Pset_convex _ _ _ (hW.2.1 hx) (hW'.2.1 hx) hs hr hsr
    · rw [hW.2.2 hx, hW'.2.2 hx, ← add_smul, hsr, one_smul]
  have hloc : ∀ x, ∃ c : E, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro p
    by_cases hp : p ∈ S.carrier
    · obtain ⟨u, hu, huz, hu2⟩ := exists_direction S hp (hne p hp) (hvn p hp) (h1 p hp) (h2 p hp)
      obtain ⟨W, hW⟩ : ∃ W, VW p W = u := by
        by_cases hb : p.2 = 0 ∨ p.2 = 1
        · exact ⟨u, Prod.ext rfl (by
            have hu0 := hu2 hb
            rcases hb with h | h <;> simp [VW, h, hu0])⟩
        · push Not at hb
          refine ⟨(u.1, u.2 / (p.2 * (1 - p.2))), Prod.ext rfl ?_⟩
          have : p.2 * (1 - p.2) ≠ 0 := mul_ne_zero hb.1 (sub_ne_zero.2 (Ne.symm hb.2))
          exact mul_div_cancel₀ _ this
      refine ⟨W, ?_⟩
      have c1 : ∀ᶠ y in 𝓝 p, 0 < ell z (VW y W) :=
        ((ell z).continuous.comp (VW_continuous W)).continuousAt.eventually
          (lt_mem_nhds (by change 0 < ell z (VW p W); rw [hW]; exact huz))
      have c2 := Pset_open S hom hne (v := v) (u := fun y => VW y W) hv.continuousAt
        (VW_continuous W).continuousAt hp (by rw [hW]; exact hu)
      have c3 : ∀ᶠ y in 𝓝 p, ‖y‖ < R := continuous_norm.continuousAt.eventually
        (gt_mem_nhds (hR p hp))
      filter_upwards [c1, c2, c3] with y d1 d2 d3
      exact ⟨d1, d2, fun h => absurd d3 (not_lt.2 h)⟩
    · refine ⟨e0, ?_⟩
      filter_upwards [S.isCompact.isClosed.isOpen_compl.mem_nhds hp] with y hy
      exact ⟨by rw [hVe]; exact hle, fun h => absurd h hy, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ E) ht hloc
  have hgs : ContDiff ℝ ∞ (g : E → E) := g.contMDiff.contDiff
  refine ⟨fun x => VW x (g x), R, ?_, hRpos, hR, fun x hx => ?_, fun x => (hg x).1,
    fun x hx => (hg x).2.1 hx, fun x hx => ?_⟩
  · unfold VW
    exact (contDiff_fst.comp hgs).prodMk
      ((contDiff_snd.mul (contDiff_const.sub contDiff_snd)).mul (contDiff_snd.comp hgs))
  · change VW x (g x) = e0
    rw [(hg x).2.2 hx, hVe]
  · rcases hx with h | h <;> simp [VW, h]

theorem Pset_not_mem (S : EmbeddedCobordism) {om : E [⋀^Fin 2]→L[ℝ] ℝ} {v x V : E}
    (hx : x ∈ S.carrier) (hne : ∃ a ∈ S.tangent x, ∃ b ∈ S.tangent x, om ![a, b] ≠ 0)
    (hV : V ∈ Pset (S.tangent x) om v) : V ∉ S.tangent x ⊔ Submodule.span ℝ {v} := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := exists_pos_frame hne
  have hpos := hV a₀ ha₀ b₀ hb₀ hab
  intro hw
  obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
  obtain ⟨α, β, rfl⟩ := mem_pair (finrank_tangent S hx) (omB_self om) ha₀ hb₀ (ne_of_gt hab) ht
  have e1 : D4 a₀ b₀ v a₀ = 0 := D4_eq_zero (i := 0) (j := 3) (by decide) rfl
  have e2 : D4 a₀ b₀ v b₀ = 0 := D4_eq_zero (i := 1) (j := 3) (by decide) rfl
  have e3 : D4 a₀ b₀ v v = 0 := D4_eq_zero (i := 2) (j := 3) (by decide) rfl
  rw [← D4u_apply, map_add, map_add, map_smul, map_smul, map_smul, D4u_apply, D4u_apply,
    D4u_apply, e1, e2, e3] at hpos
  simp at hpos

end Oriented

section Finish

/-- Final step. Along the flow of `V` the conormal covector `dh` (which kills the surface and `V`) is
transported; its dual vector is a normal field orthogonal to the image of `V`, i.e. to `(z.1, 0)`.
A shear along `h` followed by the flow realises this normal field as the moved framing. -/
theorem finish (A : FramedCobordism) {z : E} {V : E → E} (hVg : GoodField V)
    {φ : ℝ → E → E} (hφ : IsFlow V φ) {T : ℝ}
    (hT : ∀ x ∈ A.surface.carrier, V (φ T x) = (z.1, 0)) {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hhS : ∀ y ∈ A.surface.carrier, h y = 0 ∧
      (∀ u ∈ A.surface.tangent y, fderiv ℝ h y u = 0) ∧ fderiv ℝ h y (V y) = 0 ∧
      fderiv ℝ h y (A.framing.field y) = 1) :
    ∃ B : FramedCobordism, A.Isotopic B ∧ ∀ y ∈ B.surface.carrier,
      inner ℝ z.1 (B.framing.field y).1 = 0 ∧
      (((z.1, 0) : E) ∈ B.surface.tangent y →
        ∃ x ∈ A.surface.carrier, V x ∈ A.surface.tangent x) := by
  set S := A.surface with hS
  set n := A.framing.field with hn
  have hns : ContDiff ℝ ∞ n := A.framing.smooth
  have hf : ContDiff ℝ ∞ (φ T) := hφ.smooth_at T
  have hg : ContDiff ℝ ∞ (φ (-T)) := hφ.smooth_at (-T)
  have hgf : ∀ x, φ (-T) (φ T x) = x := hφ.neg_left T
  have hfg : ∀ x, φ T (φ (-T) x) = x := hφ.neg_right T
  let D : E → (E →L[ℝ] E) := fun x => fderiv ℝ (φ T) x
  let Di : E → (E →L[ℝ] E) := fun x => fderiv ℝ (φ (-T)) (φ T x)
  have hDiD : ∀ x u, Di x (D x u) = u := fderiv_inv_apply hf hg hgf
  have hDDi : ∀ x u, D x (Di x u) = u := by
    intro x u
    have := fderiv_inv_apply hg hf hfg (φ T x) u
    rw [hgf] at this
    exact this
  have hDis : ContDiff ℝ ∞ Di := (hg.fderiv_right (m := ∞) (by simp)).comp hf
  -- the transported conormal vector
  let b : E → E := fun x => vec ((fderiv ℝ h x).comp (Di x))
  have hbs : ContDiff ℝ ∞ b :=
    vec_contDiff ((hh.fderiv_right (m := ∞) (by simp)).clm_comp hDis)
  have hb : ∀ x u, ell (b x) u = fderiv ℝ h x (Di x u) := fun x u => by
    simp only [b, ell_vec]; rfl
  have hell0 : ∀ u, ell 0 u = 0 := fun u => by simp [ell_apply]
  have hb0 : ∀ x ∈ S.carrier, b x ≠ 0 := by
    intro x hx h0
    have h1 := hb x (D x (n x))
    rw [hDiD, (hhS x hx).2.2.2, h0, hell0] at h1
    exact zero_ne_one h1
  obtain ⟨σ, hσ, hσS⟩ := exists_recip S.isCompact.isClosed (ell_contDiff hbs hbs)
    (fun x hx => (ell_self_pos (hb0 x hx)).ne')
  let N : E → E := fun x => σ x • b x
  have hNs : ContDiff ℝ ∞ N := hσ.smul hbs
  have hN : ∀ x u, ell (N x) (D x u) = σ x * fderiv ℝ h x u := by
    intro x u
    have h1 : ell (N x) (D x u) = σ x * ell (b x) (D x u) := by
      rw [ell_comm, map_smul, smul_eq_mul, ell_comm]
    rw [h1, hb, hDiD]
  obtain ⟨M, hM, hMS, hMsl⟩ := exists_correction S (M0 := fun x => Di x (N x) - n x)
    ((hDis.clm_apply hNs).sub hns)
  have hkM : ∀ x ∈ S.carrier, fderiv ℝ h x (M x) = 0 := by
    intro x hx
    obtain ⟨-, kT, -, kn⟩ := hhS x hx
    have h1 := kT _ (hMS x hx)
    have h2 : fderiv ℝ h x (Di x (N x)) = 1 := by
      rw [← hb, map_smul, smul_eq_mul]; exact hσS x hx
    rw [map_sub, map_sub, h2, kn] at h1
    linarith
  have hXg : GoodField fun x => h x • M x := by
    refine goodField_of (hh.smul hM) 0 ?_ fun x hx => ?_
    · have h1 : (fun x => h x • M x - 0) = h • M := by funext x; simp
      rw [h1]; exact hhc.smul_right
    · simp [hMsl x hx]
  obtain ⟨θ, hθ⟩ := hXg.exists_flow
  let H : AmbientIsotopy :=
    { toFun := fun s x => φ (s * T) (θ s x)
      invFun := fun s x => θ (-s) (φ (-(s * T)) x)
      smooth_toFun := hφ.smooth.comp ((contDiff_fst.mul contDiff_const).prodMk hθ.smooth)
      smooth_invFun := hθ.smooth.comp (contDiff_fst.neg.prodMk
        (hφ.smooth.comp ((contDiff_fst.mul contDiff_const).neg.prodMk contDiff_snd)))
      left_inv := fun s x => by simp only [hφ.neg_left, hθ.neg_left]
      right_inv := fun s x => by simp only [hφ.neg_right, hθ.neg_right]
      zero := fun x => by simp only [zero_mul, hφ.zero, hθ.zero]
      slab_iff := fun s x => (hφ.slab_iff hVg _ _).trans (hθ.slab_iff hXg _ _)
      bottom_iff := fun s x =>
        (hφ.slice_iff hVg (Or.inl rfl) _ _).trans (hθ.slice_iff hXg (Or.inl rfl) _ _)
      top_iff := fun s x =>
        (hφ.slice_iff hVg (Or.inr rfl) _ _).trans (hθ.slice_iff hXg (Or.inr rfl) _ _) }
  have key : ∀ x ∈ S.carrier, ∀ u,
      fderiv ℝ (H.toFun 1) x u = D x u + fderiv ℝ h x u • D x (M x) := by
    intro x hx u
    obtain ⟨hfix, hdθ⟩ := shear_flow hM hh hXg hθ (hhS x hx).1 (hkM x hx) 1
    have hH1 : H.toFun 1 = fun x => φ T (θ 1 x) := by
      funext x; change φ (1 * T) (θ 1 x) = _; rw [one_mul]
    have h1 : HasFDerivAt (φ T) (D x) (θ 1 x) := by
      rw [hfix]; exact hφ.hasFDerivAt T x
    have h2 : HasFDerivAt (H.toFun 1) ((D x).comp (fderiv ℝ (θ 1) x)) x := by
      rw [hH1]; exact h1.comp x (hθ.hasFDerivAt 1 x)
    rw [h2.fderiv]
    change D x (fderiv ℝ (θ 1) x u) = _
    rw [hdθ u, map_add, map_smul, one_mul]
  obtain ⟨S', hS'c, hS't⟩ := exists_moved_surface S H
  have hinv : ∀ x, H.invFun 1 (H.toFun 1 x) = x := H.left_inv 1
  have htan : ∀ x ∈ S.carrier, ∀ w,
      w ∈ S'.tangent (H.toFun 1 x) ↔ ∃ u ∈ S.tangent x, D x u = w := by
    intro x hx w
    have h1 : ∀ u ∈ S.tangent x, fderiv ℝ (H.toFun 1) x u = D x u := fun u hu => by
      rw [key x hx, (hhS x hx).2.1 u hu, zero_smul, add_zero]
    rw [hS't, hinv]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (h1 u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, h1 u hu⟩
  have hHis : ContDiff ℝ ∞ (H.invFun 1) :=
    H.smooth_invFun.comp (contDiff_const.prodMk contDiff_id)
  let fr : S'.Framing :=
    { field := fun y => N (H.invFun 1 y)
      smooth := hNs.comp hHis
      ne_zero := by
        rw [hS'c]
        rintro _ ⟨x, hx, rfl⟩ h0
        rw [hinv] at h0
        have h1 := hN x (n x)
        rw [h0, (hhS x hx).2.2.2, mul_one, hell0] at h1
        have h2 := hσS x hx
        rw [← h1, zero_mul] at h2
        exact zero_ne_one h2
      normal := by
        rw [hS'c]
        rintro _ ⟨x, hx, rfl⟩ w hw
        obtain ⟨u, hu, rfl⟩ := (htan x hx w).1 hw
        rw [hinv]
        change ell (N x) (D x u) = 0
        rw [hN, (hhS x hx).2.1 u hu, mul_zero] }
  refine ⟨⟨S', fr⟩, ⟨H, hS'c.symm, fun x hx => ⟨?_, ?_⟩⟩, ?_⟩
  · change S'.tangent _ = _
    rw [hS't, hinv]
  · change N (H.invFun 1 (H.toFun 1 x)) - fderiv ℝ (H.toFun 1) x (n x) ∈
      S'.tangent (H.toFun 1 x)
    rw [hinv, key x hx, (hhS x hx).2.2.2, one_smul, htan x hx]
    refine ⟨-(M x - (Di x (N x) - n x)), Submodule.neg_mem _ (hMS x hx), ?_⟩
    rw [map_neg, map_sub, map_sub, hDDi]; abel
  · change ∀ y ∈ S'.carrier, inner ℝ z.1 (N (H.invFun 1 y)).1 = 0 ∧
      (((z.1, 0) : E) ∈ S'.tangent y → _)
    rw [hS'c]
    rintro _ ⟨x, hx, rfl⟩
    have hVx : D x (V x) = (z.1, 0) := by
      change fderiv ℝ (φ T) x (V x) = _
      rw [hφ.map_field, hT x hx]
    refine ⟨?_, fun hmem => ⟨x, hx, ?_⟩⟩
    · rw [hinv]
      have h1 := hN x (V x)
      rw [hVx, (hhS x hx).2.2.1, mul_zero, ell_apply] at h1
      rw [real_inner_comm]; simpa using h1
    · obtain ⟨u, hu, hu2⟩ := (htan x hx _).1 hmem
      have h1 : u = V x := by rw [← hDiD x u, hu2, ← hVx, hDiD]
      rwa [← h1]

end Finish

section Main

/-- the flow of a field as produced above moves the surface to where the field is constant -/
theorem exists_escape {S : EmbeddedCobordism} {V : E → E} {R : ℝ} {z : E} (hV : ContDiff ℝ ∞ V)
    (hR : 0 < R) (hSR : ∀ x ∈ S.carrier, ‖x‖ < R) (hVR : ∀ x, R ≤ ‖x‖ → V x = (z.1, 0))
    (hVpos : ∀ x, 0 < ell z (V x)) (hVsl : ∀ x, (x.2 = 0 ∨ x.2 = 1) → (V x).2 = 0) :
    GoodField V ∧ ∃ φ, IsFlow V φ ∧ ∃ T : ℝ, ∀ x ∈ S.carrier, V (φ T x) = (z.1, 0) := by
  have hVg : GoodField V := by
    refine goodField_of hV (z.1, 0) ?_ hVsl
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx => ?_
    have : R ≤ ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    rw [hVR x this, sub_self]
  obtain ⟨φ, hφ⟩ := hVg.exists_flow
  obtain ⟨T, hT⟩ := escape hV hφ hR hVR hVpos
  exact ⟨hVg, φ, hφ, T, fun x hx => hT x (hSR x hx)⟩

/-- all surfaces, orientable or not -/
theorem blackboard (A : FramedCobordism) :
    ∃ B : FramedCobordism, A.Isotopic B ∧ B.IsBlackboard := by
  obtain ⟨z, hz, hz1, hz2⟩ := exists_generic' A
  have hns : ContDiff ℝ ∞ A.framing.field := A.framing.smooth
  have hnT : ∀ x ∈ A.surface.carrier, ∀ u ∈ A.surface.tangent x,
      ell (A.framing.field x) u = 0 := A.framing.normal
  obtain ⟨V, R, hV, hR, hSR, hVR, hVpos, hVn, hVsl⟩ :=
    exists_field' A.surface hns A.framing.ne_zero hnT hz hz1 hz2
  obtain ⟨hVg, φ, hφ, T, hT⟩ := exists_escape hV hR hSR hVR hVpos hVsl
  obtain ⟨σ, hσ, hσS⟩ := exists_recip A.surface.isCompact.isClosed (ell_contDiff hns hns)
    (fun x hx => (ell_self_pos (A.framing.ne_zero x hx)).ne')
  have hσn : ∀ x u, ell (σ x • A.framing.field x) u = σ x * ell (A.framing.field x) u := by
    intro x u
    rw [ell_comm, map_smul, smul_eq_mul, ell_comm]
  obtain ⟨h, hh, hhc, hhS⟩ := exists_normal_fun A.surface
    (n := fun x => σ x • A.framing.field x) (hσ.smul hns) (fun x hx u hu => by rw [hσn, hnT x hx u hu, mul_zero])
  obtain ⟨B, hAB, hB⟩ := finish A hVg hφ hT hh hhc (fun y hy => by
    obtain ⟨h0, h1⟩ := hhS y hy
    refine ⟨h0, fun u hu => ?_, ?_, ?_⟩
    · rw [h1, hσn, hnT y hy u hu, mul_zero]
    · rw [h1, hσn, hVn y hy, mul_zero]
    · rw [h1, hσn]; exact hσS y hy)
  exact ⟨B, hAB, z.1, hz, fun y hy => (hB y hy).1⟩

/-- orientable surfaces: the framing can be inherited from an immersed diagram -/
theorem diagram (A : FramedCobordism) (hA : A.surface.Orientable) :
    ∃ B : FramedCobordism, A.Isotopic B ∧ B.IsDiagramFramed := by
  obtain ⟨om, hom, hne⟩ := hA
  obtain ⟨z, hz, hz1, hz2⟩ := exists_generic A
  have hvn := framing_not_tangent A
  obtain ⟨V, R, hV, hR, hSR, hVR, hVpos, hVP, hVsl⟩ :=
    exists_field A.surface hom hne A.framing.smooth.continuous hvn hz hz1 hz2
  have hVn : ∀ x ∈ A.surface.carrier,
      V x ∉ A.surface.tangent x ⊔ Submodule.span ℝ {A.framing.field x} := fun x hx =>
    Pset_not_mem A.surface hx (hne x hx) (hVP x hx)
  obtain ⟨hVg, φ, hφ, T, hT⟩ := exists_escape hV hR hSR hVR hVpos hVsl
  obtain ⟨h, hh, hhc, hhS⟩ := exists_shear A.surface A.framing.smooth hV
    (contDiff_const (c := (1:ℝ))) hvn hVn
  obtain ⟨B, hAB, hB⟩ := finish A hVg hφ hT hh hhc hhS
  refine ⟨B, hAB, z.1, hz, fun y hy => ⟨(hB y hy).1, fun hmem => ?_⟩⟩
  obtain ⟨x, hx, hxT⟩ := (hB y hy).2 hmem
  exact hVn x hx (Submodule.mem_sup_left hxT)

/-- Extra result, not part of `main`: the blackboard framing can be inherited from an immersed diagram
exactly when the surface is orientable. -/
private theorem diagram_iff (A : FramedCobordism) :
    A.surface.Orientable ↔ ∃ B : FramedCobordism, A.Isotopic B ∧ B.IsDiagramFramed :=
  ⟨diagram A, fun ⟨_, hAB, hB⟩ => orientable_of_isotopic hAB (orientable_of_diagram hB)⟩

/-- a diagram framing is a blackboard framing -/
private theorem isBlackboard_of_diagram {B : FramedCobordism} (h : B.IsDiagramFramed) :
    B.IsBlackboard := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, fun x hx => (h x hx).1⟩

end Main

section Boundary

/-! Checks of the boundary conditions in the definition of `EmbeddedCobordism`; not used in `main`. -/

/-- The surface is a regular zero set without boundary near its points in the open slab, and near a point
of a boundary slice its intersection with the slice is a regular zero set in the slice (a link). -/
private theorem neat (S : EmbeddedCobordism) {x : E} (hx : x ∈ S.carrier) :
    (x.2 ≠ 0 → x.2 ≠ 1 → ∃ F : E → R2, ContDiff ℝ ∞ F ∧ Function.Surjective (fderiv ℝ F x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S.carrier ↔ F y = 0) ∧
    ((x.2 = 0 ∨ x.2 = 1) → ∃ F : E → R2, ContDiff ℝ ∞ F ∧
      Function.Surjective (fun u : E => (fderiv ℝ F x u, u.2)) ∧
      ∀ᶠ y in 𝓝 x, y.2 = x.2 → (y ∈ S.carrier ↔ F y = 0)) := by
  obtain ⟨F, hF, hs, hc, ht, hb⟩ := S.regular x hx
  have hsl := S.subset_slab hx
  refine ⟨fun h0 h1 => ⟨F, hF, hs, ?_⟩, fun h => ⟨F, hF, ?_, ?_⟩⟩
  · have c0 : ∀ᶠ y : E in 𝓝 x, 0 < y.2 := continuous_snd.continuousAt.eventually
      (lt_mem_nhds (lt_of_le_of_ne hsl.1 (Ne.symm h0)))
    have c1 : ∀ᶠ y : E in 𝓝 x, y.2 < 1 := continuous_snd.continuousAt.eventually
      (gt_mem_nhds (lt_of_le_of_ne hsl.2 h1))
    filter_upwards [hc, c0, c1] with y hy h0 h1
    rw [hy]
    exact ⟨fun h => h.1, fun h => ⟨h, h0.le, h1.le⟩⟩
  · rintro ⟨q, r⟩
    obtain ⟨u, hu, hu2⟩ := hb h
    rw [ht.self_of_nhds hx] at hu
    have hu' : fderiv ℝ F x u = 0 := hu
    obtain ⟨a, ha⟩ := hs q
    refine ⟨a + ((r - a.2) / u.2) • u, Prod.ext ?_ ?_⟩
    · change fderiv ℝ F x (a + ((r - a.2) / u.2) • u) = q
      rw [map_add, map_smul, hu', smul_zero, add_zero, ha]
    · change a.2 + (r - a.2) / u.2 * u.2 = r
      rw [div_mul_cancel₀ _ hu2]; ring
  · filter_upwards [hc] with y hy hy2
    rw [hy]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    change 0 ≤ y.2 ∧ y.2 ≤ 1
    rw [hy2]; exact hsl

/-- At the boundary the horizontal part of the framing is nonzero and normal to the link, so the framing
of the surface restricts to a framing of the boundary links. -/
private theorem boundary_framing (A : FramedCobordism) {x : E} (hx : x ∈ A.surface.carrier)
    (hb : x.2 = 0 ∨ x.2 = 1) : (A.framing.field x).1 ≠ 0 ∧
      ∀ u ∈ A.surface.tangent x, u.2 = 0 → inner ℝ (A.framing.field x).1 u.1 = 0 := by
  obtain ⟨F, -, -, -, -, ht⟩ := A.surface.regular x hx
  obtain ⟨u, hu, hu2⟩ := ht hb
  refine ⟨fun h => A.framing.ne_zero x hx (Prod.ext h ?_), fun w hw hw2 => ?_⟩
  · have h1 := A.framing.normal x hx u hu
    rw [dot, h, inner_zero_left, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_right hu2
  · have h1 := A.framing.normal x hx w hw
    rwa [dot, hw2, mul_zero, add_zero] at h1

end Boundary

section Disk

/-! The disk version of the question: the disk `{(x, y, 0, t) | t = (1 + x² + y²) / 2 ≤ 1}`, a
cobordism from the empty link to an unknot, with an arbitrary framing. -/

noncomputable def prj (i : Fin 3) : E →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ R3 ℝ)

theorem prj_apply (i : Fin 3) (x : E) : prj i x = x.1 i := rfl

noncomputable def dskF (x : E) : R2 :=
  x.1 2 • EuclideanSpace.single 0 (1:ℝ) +
    (x.2 - (1 + (x.1 0 * x.1 0 + x.1 1 * x.1 1)) * (1 / 2)) • EuclideanSpace.single 1 (1:ℝ)

noncomputable def dskD (x : E) : E →L[ℝ] R2 :=
  (prj 2).smulRight (EuclideanSpace.single 0 (1:ℝ)) +
    (ContinuousLinearMap.snd ℝ R3 ℝ - (x.1 0 • prj 0 + x.1 1 • prj 1)).smulRight
      (EuclideanSpace.single 1 (1:ℝ))

theorem dskF_zero (x : E) : dskF x = 0 ↔
    x.1 2 = 0 ∧ x.2 = (1 + (x.1 0 * x.1 0 + x.1 1 * x.1 1)) * (1 / 2) := by
  constructor
  · intro h
    have h0 := congrArg (fun q : R2 => q 0) h
    have h1 := congrArg (fun q : R2 => q 1) h
    simp [dskF] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    simp only [dskF, h0, ← h1, sub_self, zero_smul, add_zero]

theorem dskD_zero (x u : E) : dskD x u = 0 ↔
    u.1 2 = 0 ∧ u.2 = x.1 0 * u.1 0 + x.1 1 * u.1 1 := by
  have e : dskD x u = u.1 2 • EuclideanSpace.single 0 (1:ℝ) +
      (u.2 - (x.1 0 * u.1 0 + x.1 1 * u.1 1)) • EuclideanSpace.single 1 (1:ℝ) := rfl
  rw [e]
  constructor
  · intro h
    have h0 := congrArg (fun q : R2 => q 0) h
    have h1 := congrArg (fun q : R2 => q 1) h
    simp at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    simp only [h0, ← h1, sub_self, zero_smul, add_zero]

theorem dskF_hasFDerivAt (x : E) : HasFDerivAt dskF (dskD x) x := by
  have h : ∀ i, HasFDerivAt (fun x : E => x.1 i) (prj i) x := fun i => (prj i).hasFDerivAt
  have h3 : HasFDerivAt (fun x : E => x.2) (ContinuousLinearMap.snd ℝ R3 ℝ) x :=
    (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt
  have h4 := h3.sub (((((h 0).mul (h 0)).add ((h 1).mul (h 1))).const_add 1).mul_const (1 / 2))
  have h5 := ((h 2).smul_const (EuclideanSpace.single 0 (1:ℝ) : R2)).add
    ((h4.congr_fderiv (g' := ContinuousLinearMap.snd ℝ R3 ℝ - (x.1 0 • prj 0 + x.1 1 • prj 1))
      (by
        refine ContinuousLinearMap.ext fun u => ?_
        simp [prj_apply]; ring)).smul_const (EuclideanSpace.single 1 (1:ℝ) : R2))
  exact h5

theorem dskF_contDiff : ContDiff ℝ ∞ dskF := by
  have h : ∀ i, ContDiff ℝ ∞ fun x : E => x.1 i := fun i => (prj i).contDiff
  exact ((h 2).smul contDiff_const).add ((contDiff_snd.sub ((contDiff_const.add
    (((h 0).mul (h 0)).add ((h 1).mul (h 1)))).mul contDiff_const)).smul contDiff_const)

/-- the neat disk -/
noncomputable def disk : EmbeddedCobordism where
  carrier := {x | dskF x = 0 ∧ x.2 ≤ 1}
  isCompact := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq dskF_contDiff.continuous continuous_const).inter
        (isClosed_le continuous_snd continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset ?_
    rintro x ⟨hx, hx1⟩
    obtain ⟨h0, h1⟩ := (dskF_zero x).1 hx
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h0]
      nlinarith
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [mul_self_nonneg (x.1 0), mul_self_nonneg (x.1 1)]
  subset_slab := by
    rintro x ⟨hx, hx1⟩
    obtain ⟨h0, h1⟩ := (dskF_zero x).1 hx
    exact ⟨by nlinarith [mul_self_nonneg (x.1 0), mul_self_nonneg (x.1 1)], hx1⟩
  tangent := fun x => LinearMap.ker (dskD x).toLinearMap
  regular := by
    rintro x ⟨hx, hx1⟩
    obtain ⟨h0, h1⟩ := (dskF_zero x).1 hx
    refine ⟨dskF, dskF_contDiff, ?_, Eventually.of_forall fun y => ?_,
      Eventually.of_forall fun y _ => by rw [(dskF_hasFDerivAt y).fderiv], fun hb => ?_⟩
    · rw [(dskF_hasFDerivAt x).fderiv]
      intro q
      refine ⟨(q 0 • EuclideanSpace.single 2 (1:ℝ), q 1), ?_⟩
      ext i
      fin_cases i <;> simp [dskD, prj_apply]
    · refine ⟨fun hy => ⟨hy.1, ?_, hy.2⟩, fun hy => ⟨hy.1, hy.2.2⟩⟩
      obtain ⟨-, h3⟩ := (dskF_zero y).1 hy.1
      nlinarith [mul_self_nonneg (y.1 0), mul_self_nonneg (y.1 1)]
    · have h2 : x.1 0 * x.1 0 + x.1 1 * x.1 1 = 1 := by
        rcases hb with h | h
        · nlinarith [mul_self_nonneg (x.1 0), mul_self_nonneg (x.1 1)]
        · linarith
      refine ⟨(x.1, 1), (dskD_zero x _).2 ⟨h0, h2.symm⟩, one_ne_zero⟩

/-- the graph framing of the disk, used to orient it -/
noncomputable def diskGraphFraming : disk.Framing where
  field := fun x => (-(x.1 0 • EuclideanSpace.single 0 (1:ℝ) + x.1 1 • EuclideanSpace.single 1 (1:ℝ)), 1)
  smooth := by
    have h : ∀ i, ContDiff ℝ ∞ fun x : E => x.1 i := fun i => (prj i).contDiff
    exact (((h 0).smul contDiff_const).add ((h 1).smul contDiff_const)).neg.prodMk contDiff_const
  ne_zero := fun x _ h => one_ne_zero (congrArg Prod.snd h)
  normal := by
    intro x _ u hu
    obtain ⟨h0, h1⟩ := (dskD_zero x u).1 hu
    simp only [dot, inner_neg_left, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, h1]
    ring

theorem disk_orientable : disk.Orientable := by
  refine orientable_of_diagram (B := ⟨disk, diskGraphFraming⟩)
    ⟨EuclideanSpace.single 2 (1:ℝ), ?_, fun x hx => ⟨?_, fun hmem => ?_⟩⟩
  · intro h
    simpa using congrArg (fun q : R3 => q 2) h
  · change inner ℝ (EuclideanSpace.single 2 (1:ℝ)) (-(x.1 0 • EuclideanSpace.single 0 (1:ℝ) +
      x.1 1 • EuclideanSpace.single 1 (1:ℝ)) : R3) = 0
    simp [EuclideanSpace.inner_single_left]
  · have h := ((dskD_zero x _).1 hmem).1
    simp at h

/-- the disk version: every framing of the disk can be made a blackboard framing coming from an
immersed diagram -/
theorem disk_version (fr : disk.Framing) : ∃ B : FramedCobordism,
    (⟨disk, fr⟩ : FramedCobordism).Isotopic B ∧ B.IsBlackboard ∧ B.IsDiagramFramed := by
  obtain ⟨B, h1, h2⟩ := diagram ⟨disk, fr⟩ disk_orientable
  exact ⟨B, h1, isBlackboard_of_diagram h2, h2⟩

/-- A framing of the disk modelled on the picture in the question: in the normal plane it turns by the
angle `π r²`, from the graph normal at the centre to its opposite at the edge. -/
private noncomputable def twistFraming : disk.Framing where
  field := fun x =>
    (Real.sin (Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1)) • EuclideanSpace.single 2 (1:ℝ) -
      Real.cos (Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1)) •
        (x.1 0 • EuclideanSpace.single 0 (1:ℝ) + x.1 1 • EuclideanSpace.single 1 (1:ℝ)),
      Real.cos (Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1)))
  smooth := by
    have h : ∀ i, ContDiff ℝ ∞ fun x : E => x.1 i := fun i => (prj i).contDiff
    have hr : ContDiff ℝ ∞ fun x : E => Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1) :=
      contDiff_const.mul (((h 0).mul (h 0)).add ((h 1).mul (h 1)))
    exact ((hr.sin.smul contDiff_const).sub (hr.cos.smul
      (((h 0).smul contDiff_const).add ((h 1).smul contDiff_const)))).prodMk hr.cos
  ne_zero := by
    intro x _ h
    have h2 : Real.cos (Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1)) = 0 := congrArg Prod.snd h
    have h1 := congrArg (fun q : E => q.1 2) h
    simp only [h2] at h1
    simp at h1
    have := Real.sin_sq_add_cos_sq (Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1))
    rw [h1, h2] at this
    norm_num at this
  normal := by
    intro x _ u hu
    obtain ⟨h0, h1⟩ := (dskD_zero x u).1 hu
    simp only [dot, inner_sub_left, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, h0, h1]
    ring

/-- The projection of `twistFraming` to `ℝ² × ℝ` (forget the third coordinate) vanishes exactly along the
circle `r² = 1/2`: the black circle of the picture. -/
private theorem twist_black_circle {x : E} (hx : x ∈ disk.carrier) :
    ((twistFraming.field x).1 0 = 0 ∧ (twistFraming.field x).1 1 = 0 ∧
      (twistFraming.field x).2 = 0) ↔ x.1 0 * x.1 0 + x.1 1 * x.1 1 = 1 / 2 := by
  have hr0 : 0 ≤ x.1 0 * x.1 0 + x.1 1 * x.1 1 :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hr1 : x.1 0 * x.1 0 + x.1 1 * x.1 1 ≤ 1 := by
    have h1 := ((dskF_zero x).1 hx.1).2
    have h2 : x.2 ≤ 1 := hx.2
    linarith
  have e2 : (twistFraming.field x).2 =
      Real.cos (Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1)) := rfl
  constructor
  · rintro ⟨-, -, h⟩
    rw [e2] at h
    have hpi := Real.pi_pos
    have := Real.injOn_cos (x₁ := Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1)) (x₂ := Real.pi / 2)
      ⟨mul_nonneg hpi.le hr0, mul_le_of_le_one_right hpi.le hr1⟩
      ⟨by linarith, by linarith⟩ (by rw [h, Real.cos_pi_div_two])
    have h3 : Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1 - 1 / 2) = 0 := by linarith
    have := (mul_eq_zero.1 h3).resolve_left hpi.ne'
    linarith
  · intro h
    have hc : Real.cos (Real.pi * (x.1 0 * x.1 0 + x.1 1 * x.1 1)) = 0 := by
      rw [h, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    refine ⟨?_, ?_, by rw [e2, hc]⟩ <;> simp [twistFraming, hc]

/-- the framed disk modelled on the picture is isotopic to a blackboard framed one -/
private theorem twist_version : ∃ B : FramedCobordism,
    (⟨disk, twistFraming⟩ : FramedCobordism).Isotopic B ∧ B.IsBlackboard :=
  let ⟨B, h1, h2, _⟩ := disk_version twistFraming
  ⟨B, h1, h2⟩

end Disk

section OpenDisk

/-! The rotated OPEN disk of the addendum: the part of height `t < 1` of the neat disk above. It is not
compact, hence not an instance of `main`. The isotopy of the closed disk restricts to it, because an ambient
isotopy preserves the slab and its top slice. Covered are all framings of the open disk which extend
smoothly, without zeros, to the closed disk; nothing is claimed about other framings. -/

/-- the open disk: the part of the neat disk of height `< 1` -/
def openDisk : Set E := {x | x ∈ disk.carrier ∧ x.2 < 1}

/-- In coordinates: `z = 0`, `t = (1 + r²) / 2` and `r² < 1`. -/
private theorem mem_openDisk (x : E) : x ∈ openDisk ↔
    x.1 2 = 0 ∧ x.2 = (1 + (x.1 0 * x.1 0 + x.1 1 * x.1 1)) * (1 / 2) ∧
      x.1 0 * x.1 0 + x.1 1 * x.1 1 < 1 := by
  constructor
  · rintro ⟨hx, h1⟩
    obtain ⟨h0, h2⟩ := (dskF_zero x).1 hx.1
    exact ⟨h0, h2, by linarith⟩
  · rintro ⟨h0, h2, h3⟩
    exact ⟨⟨(dskF_zero x).2 ⟨h0, h2⟩, by linarith⟩, by linarith⟩

/-- The open disk is a surface without boundary in the open slab: near each of its points it is a regular
zero set, with tangent planes those of `disk`. -/
private theorem openDisk_local {x : E} (hx : x ∈ openDisk) : (0 < x.2 ∧ x.2 < 1) ∧
    ContDiff ℝ ∞ dskF ∧ Function.Surjective (fderiv ℝ dskF x) ∧
    (∀ᶠ y in 𝓝 x, y ∈ openDisk ↔ dskF y = 0) ∧
    disk.tangent x = LinearMap.ker (fderiv ℝ dskF x).toLinearMap := by
  obtain ⟨h0, h2, h3⟩ := (mem_openDisk x).1 hx
  refine ⟨⟨by nlinarith [mul_self_nonneg (x.1 0), mul_self_nonneg (x.1 1)], hx.2⟩, dskF_contDiff, ?_,
    ?_, by rw [(dskF_hasFDerivAt x).fderiv]; rfl⟩
  · rw [(dskF_hasFDerivAt x).fderiv]
    intro q
    refine ⟨(q 0 • EuclideanSpace.single 2 (1:ℝ), q 1), ?_⟩
    ext i
    fin_cases i <;> simp [dskD, prj_apply]
  · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hx.2)] with y hy
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hy.le⟩, hy⟩⟩

/-- The open disk is not compact, so it is not the carrier of a cobordism and `main` does not apply. -/
private theorem openDisk_not_compact : ¬ IsCompact openDisk := by
  intro h
  have hne : (((0 : R3), (1 / 2 : ℝ)) : E) ∈ openDisk := (mem_openDisk _).2 (by simp)
  obtain ⟨x, hx, hmax⟩ := h.exists_isMaxOn ⟨_, hne⟩ continuous_snd.continuousOn
  have hx0 := (openDisk_local hx).1.1
  have hs : √x.2 * √x.2 = x.2 := Real.mul_self_sqrt hx0.le
  have hy : (((√x.2 • EuclideanSpace.single 0 (1:ℝ) : R3), (1 + x.2) * (1 / 2)) : E) ∈ openDisk :=
    (mem_openDisk _).2 (by simp [hs, hx.2])
  have h1 : (1 + x.2) * (1 / 2) ≤ x.2 := hmax hy
  linarith [hx.2]

/-- Framings of the open disk which extend to the closed disk: `v` is normal along the open disk and
agrees there with a smooth field which has no zeros on the closed disk. -/
def ExtendibleFraming (v : E → E) : Prop :=
  (∀ x ∈ openDisk, ∀ u ∈ disk.tangent x, dot (v x) u = 0) ∧
    ∃ w : E → E, ContDiff ℝ ∞ w ∧ (∀ x ∈ openDisk, v x = w x) ∧ ∀ x ∈ disk.carrier, w x ≠ 0

/-- These are exactly the restrictions of framings of the closed disk: the extension is automatically
normal at the edge, by continuity. -/
private theorem extendible_iff (v : E → E) : ExtendibleFraming v ↔
    ∃ fr : disk.Framing, ∀ x ∈ openDisk, v x = fr.field x := by
  constructor
  · rintro ⟨hn, w, hw, hvw, hw0⟩
    refine ⟨⟨w, hw, hw0, fun x hx u hu => ?_⟩, hvw⟩
    obtain ⟨h0, h2⟩ := (dskF_zero x).1 hx.1
    obtain ⟨hu0, hu1⟩ := (dskD_zero x u).1 hu
    have hr : x.1 0 * x.1 0 + x.1 1 * x.1 1 ≤ 1 := by
      have h1 : x.2 ≤ 1 := hx.2
      linarith
    have hr0 : 0 ≤ x.1 0 * x.1 0 + x.1 1 * x.1 1 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    -- a radial path in the disk ending at `x`, and tangent vectors along it ending at `u`
    let c : ℝ → E := fun s =>
      (s • x.1, (1 + (s * x.1 0 * (s * x.1 0) + s * x.1 1 * (s * x.1 1))) * (1 / 2))
    let d : ℝ → E := fun s => (u.1, s * x.1 0 * u.1 0 + s * x.1 1 * u.1 1)
    have hc : Continuous c := by fun_prop
    have hd : Continuous d := by fun_prop
    have hwc : Continuous fun s => w (c s) := hw.continuous.comp hc
    have hf : Continuous fun s => dot (w (c s)) (d s) :=
      (hwc.fst.inner hd.fst).add (hwc.snd.mul hd.snd)
    have hcl : closure (Ico (0:ℝ) 1) ⊆ {s | dot (w (c s)) (d s) = 0} := by
      refine closure_minimal (fun s hs => ?_) (isClosed_eq hf continuous_const)
      have hcs : c s ∈ openDisk := by
        refine (mem_openDisk _).2 ⟨by simp [c, h0], by simp [c], ?_⟩
        have e : (c s).1 0 * (c s).1 0 + (c s).1 1 * (c s).1 1 =
            s * s * (x.1 0 * x.1 0 + x.1 1 * x.1 1) := by simp [c]; ring
        rw [e]
        have hs1 : s * s < 1 := by nlinarith [hs.1, hs.2]
        nlinarith [mul_self_nonneg s]
      have h3 := hn _ hcs (d s) ((dskD_zero _ _).2 ⟨hu0, by simp [c, d]⟩)
      rwa [hvw _ hcs] at h3
    have h1 : dot (w (c 1)) (d 1) = 0 := hcl (by
      rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
    have e1 : c 1 = x := Prod.ext (by simp [c]) (by simp only [c, one_mul]; exact h2.symm)
    have e2 : d 1 = u := Prod.ext rfl (by simp only [d, one_mul]; exact hu1.symm)
    rwa [e1, e2] at h1
  · rintro ⟨fr, h⟩
    exact ⟨fun x hx u hu => by rw [h x hx]; exact fr.normal x hx.1 u hu, fr.field, fr.smooth, h,
      fr.ne_zero⟩

/-- Extra result, not part of `main`: the open disk with any framing `v` extending to the closed disk.
There are an ambient isotopy `H` and a framed cobordism `B` such that `H` keeps the open disk in the open
slab, `H₁` maps it exactly onto the part of `B` of height `< 1`, carries tangent planes to tangent planes
and `v` to the framing of `B` (up to tangent vectors, as in `Isotopic`), and on this image the framing
sits in `P × ℝ` with `P = e^⊥` (blackboard) while `e` is nowhere tangent (immersed diagram). -/
private theorem openDisk_version (v : E → E) (hv : ExtendibleFraming v) :
    ∃ (B : FramedCobordism) (H : AmbientIsotopy),
      (∀ s, ∀ x ∈ openDisk, 0 < (H.toFun s x).2 ∧ (H.toFun s x).2 < 1) ∧
      H.toFun 1 '' openDisk = {y | y ∈ B.surface.carrier ∧ y.2 < 1} ∧
      (∀ x ∈ openDisk,
        B.surface.tangent (H.toFun 1 x) =
          (disk.tangent x).map (fderiv ℝ (H.toFun 1) x).toLinearMap ∧
        B.framing.field (H.toFun 1 x) - fderiv ℝ (H.toFun 1) x (v x) ∈
          B.surface.tangent (H.toFun 1 x)) ∧
      ∃ e : R3, e ≠ 0 ∧ ∀ y ∈ H.toFun 1 '' openDisk,
        inner ℝ e (B.framing.field y).1 = 0 ∧ ((e, 0) : E) ∉ B.surface.tangent y := by
  obtain ⟨fr, hfr⟩ := (extendible_iff v).1 hv
  obtain ⟨B, ⟨H, himg, hT⟩, -, e, he, hd⟩ := disk_version fr
  have hlt : ∀ s, ∀ x ∈ slab, (H.toFun s x).2 < 1 ↔ x.2 < 1 := fun s x hx =>
    ⟨fun h => lt_of_le_of_ne hx.2 fun h' => h.ne ((H.top_iff s x).2 h'),
      fun h => lt_of_le_of_ne ((H.slab_iff s x).2 hx).2 fun h' => h.ne ((H.top_iff s x).1 h')⟩
  have himg' : H.toFun 1 '' openDisk = {y | y ∈ B.surface.carrier ∧ y.2 < 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨himg ▸ mem_image_of_mem _ hx.1, (hlt 1 x (disk.subset_slab hx.1)).2 hx.2⟩
    · rintro ⟨hy, hy1⟩
      rw [← himg] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨hx, (hlt 1 x (disk.subset_slab hx)).1 hy1⟩, rfl⟩
  refine ⟨B, H, fun s x hx => ⟨?_, (hlt s x (disk.subset_slab hx.1)).2 hx.2⟩, himg', fun x hx => ?_,
    e, he, fun y hy => ?_⟩
  · refine lt_of_le_of_ne ((H.slab_iff s x).2 (disk.subset_slab hx.1)).1 fun h => ?_
    exact (openDisk_local hx).1.1.ne' ((H.bottom_iff s x).1 h.symm)
  · rw [hfr x hx]
    exact hT x hx.1
  · rw [himg'] at hy
    exact hd y hy.1

/-- The black circle of `twistFraming` lies in the open disk: it is the circle `r² = 1/2` at height `3/4`,
and the projection of the framing vanishes at no other point of the open disk. -/
private theorem twist_black_circle_open :
    {x | x ∈ openDisk ∧ (twistFraming.field x).1 0 = 0 ∧ (twistFraming.field x).1 1 = 0 ∧
      (twistFraming.field x).2 = 0} =
    {x : E | x.1 2 = 0 ∧ x.2 = 3 / 4 ∧ x.1 0 * x.1 0 + x.1 1 * x.1 1 = 1 / 2} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    have hr := (twist_black_circle hx.1).1 h
    obtain ⟨h0, h2, -⟩ := (mem_openDisk x).1 hx
    exact ⟨h0, by rw [h2, hr]; norm_num, hr⟩
  · rintro ⟨h0, h2, hr⟩
    have hx : x ∈ openDisk := (mem_openDisk x).2 ⟨h0, by rw [h2, hr]; norm_num, by rw [hr]; norm_num⟩
    exact ⟨hx, (twist_black_circle hx.1).2 hr⟩

/-- The weaker question in the addendum, for the open disk with the framing modelled on the picture. -/
private theorem twist_openDisk_version :
    ∃ (B : FramedCobordism) (H : AmbientIsotopy),
      (∀ s, ∀ x ∈ openDisk, 0 < (H.toFun s x).2 ∧ (H.toFun s x).2 < 1) ∧
      H.toFun 1 '' openDisk = {y | y ∈ B.surface.carrier ∧ y.2 < 1} ∧
      (∀ x ∈ openDisk,
        B.surface.tangent (H.toFun 1 x) =
          (disk.tangent x).map (fderiv ℝ (H.toFun 1) x).toLinearMap ∧
        B.framing.field (H.toFun 1 x) - fderiv ℝ (H.toFun 1) x (twistFraming.field x) ∈
          B.surface.tangent (H.toFun 1 x)) ∧
      ∃ e : R3, e ≠ 0 ∧ ∀ y ∈ H.toFun 1 '' openDisk,
        inner ℝ e (B.framing.field y).1 = 0 ∧ ((e, 0) : E) ∉ B.surface.tangent y :=
  openDisk_version twistFraming.field ((extendible_iff _).2 ⟨twistFraming, fun _ _ => rfl⟩)

end OpenDisk

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_479070.main :=
  OMA.Aux.blackboard
