import OMAReductions.R_mo_238034_R1

-- Problem: mo-238034.R1.H3
-- Credit: @qadmium

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59e7b76cdc7c911437eb29a9ac23798f416351a1/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R2.lean#L1660-L1698 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59e7b76cdc7c911437eb29a9ac23798f416351a1/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean#L143-L243 (via LTS Wiki)
-- Credit: Abdul Jaleel Kavungal, PR 6293.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.lean#L267-L352 (via LTS Wiki)

section

open Metric Set Function Topology

open scoped ContinuousMap

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3

theorem homeomorph_of_same_fibres {X M S : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace M] [T2Space M]
    [TopologicalSpace S] [T2Space S]
    (f : ContinuousMap X M) (g : ContinuousMap X S)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfg : ∀ x y : X, f x = f y ↔ g x = g y) :
    Nonempty (M ≃ₜ S) := by
  have qf : Topology.IsQuotientMap f := .of_surjective_continuous hf f.continuous
  have qg : Topology.IsQuotientMap g := .of_surjective_continuous hg g.continuous
  have hker : Setoid.ker f = Setoid.ker g := Setoid.ext hfg
  have e : Quotient (Setoid.ker f) ≃ₜ S := by
    rw [hker]
    exact qg.homeomorph
  exact ⟨qf.homeomorph.symm.trans e⟩

theorem homeomorph_of_two_pieces {A B M S : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [CompactSpace B]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace S] [T2Space S]
    (f₀ : A → M) (f₁ : B → M) (g₀ : A → S) (g₁ : B → S)
    (cf₀ : Continuous f₀) (cf₁ : Continuous f₁)
    (cg₀ : Continuous g₀) (cg₁ : Continuous g₁)
    (if₀ : Function.Injective f₀) (if₁ : Function.Injective f₁)
    (ig₀ : Function.Injective g₀) (ig₁ : Function.Injective g₁)
    (hf : Function.Surjective (Sum.elim f₀ f₁))
    (hg : Function.Surjective (Sum.elim g₀ g₁))
    (hcross : ∀ a b, f₀ a = f₁ b ↔ g₀ a = g₁ b) :
    Nonempty (M ≃ₜ S) := by
  apply homeomorph_of_same_fibres
    (⟨Sum.elim f₀ f₁, cf₀.sumElim cf₁⟩ : ContinuousMap (A ⊕ B) M)
    (⟨Sum.elim g₀ g₁, cg₀.sumElim cg₁⟩ : ContinuousMap (A ⊕ B) S) hf hg
  rintro (a | b) (a' | b')
  · exact if₀.eq_iff.trans ig₀.eq_iff.symm
  · exact hcross a b'
  · exact ⟨fun h => ((hcross a' b).mp h.symm).symm,
      fun h => ((hcross a' b).mpr h.symm).symm⟩
  · exact if₁.eq_iff.trans ig₁.eq_iff.symm

theorem extend_sphere_to_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1) :
    ∃ b : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1,
      (∀ x, ‖(b x : E)‖ = ‖(x : E)‖) ∧
      ∀ y : Metric.sphere (0 : E) 1,
        (b ⟨y.val, Metric.sphere_subset_closedBall y.prop⟩ : E) = (e y : E) := by
  classical
  let X := (({0} : Set E)ᶜ : Set E)
  let polar := homeomorphUnitSphereProd E
  let g : X ≃ₜ X :=
    (polar.trans (e.prodCongr (Homeomorph.refl (Set.Ioi (0 : ℝ))))).trans polar.symm
  have polar_radius (x : X) : ((polar x).2 : ℝ) = ‖(x : E)‖ := by
    simp only [polar, homeomorphUnitSphereProd_apply_snd_coe]
  have norm_g (x : X) : ‖(g x : E)‖ = ‖(x : E)‖ := by
    rw [← polar_radius (g x), ← polar_radius x]
    change ((polar (polar.symm (e (polar x).1, (polar x).2))).2 : ℝ) = _
    rw [polar.apply_symm_apply]
  have norm_g_inv (x : X) : ‖(g.symm x : E)‖ = ‖(x : E)‖ := by
    simpa only [g.apply_symm_apply] using (norm_g (g.symm x)).symm
  let extend (h : X ≃ₜ X) (x : E) : E :=
    if hx : x = 0 then 0 else (h ⟨x, hx⟩ : E)
  have on_zero (h : X ≃ₜ X) : extend h 0 = 0 := by simp [extend]
  have on_nz (h : X ≃ₜ X) (x : X) : extend h x.val = (h x : E) := by
    have hx : x.val ≠ 0 := x.prop
    simp [extend, hx]
  have extend_inverse (h : X ≃ₜ X) : Function.LeftInverse (extend h.symm) (extend h) := by
    intro x
    by_cases hx : x = 0
    · simp only [hx, on_zero]
    · let z : X := ⟨x, hx⟩
      change extend h.symm (extend h z.val) = z.val
      rw [on_nz, on_nz, h.symm_apply_apply]
  have extend_norm (h : X ≃ₜ X) (hn : ∀ z : X, ‖(h z : E)‖ = ‖(z : E)‖) (x : E) :
      ‖extend h x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp only [hx, on_zero]
    · let z : X := ⟨x, hx⟩
      change ‖extend h z.val‖ = ‖z.val‖
      rw [on_nz, hn]
  have extend_cont (h : X ≃ₜ X) (hn : ∀ z : X, ‖(h z : E)‖ = ‖(z : E)‖) :
      Continuous (extend h) := by
    have hU : ContinuousOn (extend h) X := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun z : X => extend h z.val)
      simpa only [on_nz, Function.comp_def] using
        (continuous_subtype_val.comp h.continuous : Continuous (Subtype.val ∘ h))
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨ε, hε, ?_⟩
      intro y hy
      simpa only [on_zero, dist_zero_right, extend_norm h hn] using hy
    · exact (hU x hx).continuousAt (isOpen_compl_singleton.mem_nhds hx)
  let G : E ≃ₜ E := {
    toFun := extend g
    invFun := extend g.symm
    left_inv := extend_inverse g
    right_inv := fun x => by simpa only [Homeomorph.symm_symm] using extend_inverse g.symm x
    continuous_toFun := extend_cont g norm_g
    continuous_invFun := extend_cont g.symm norm_g_inv }
  have hG (x : E) : ‖G x‖ = ‖x‖ := extend_norm g norm_g x
  let b : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1 :=
    G.subtype (fun x => by
      simp only [mem_closedBall_zero_iff, hG])
  refine ⟨b, fun x => hG x.val, ?_⟩
  intro y
  have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.prop
  let z : X := ⟨y.val, ne_zero_of_mem_unit_sphere y⟩
  have hdir : (polar z).1 = y := by
    apply Subtype.ext
    simp only [polar, homeomorphUnitSphereProd_apply_fst_coe, z, hy, inv_one, one_smul]
  have hr : ((polar z).2 : ℝ) = 1 := (polar_radius z).trans hy
  change extend g z.val = (e y : E)
  rw [on_nz]
  change ((homeomorphUnitSphereProd E).symm (e (polar z).1, (polar z).2) : E) = _
  rw [homeomorphUnitSphereProd_symm_apply_coe, hdir, hr, one_smul]

open Metric

theorem hemisphereModel (n : ℕ) :
    ∃ u v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Continuous u ∧ Continuous v ∧ Function.Injective u ∧ Function.Injective v ∧
        (∀ x y, u x = v y ↔ x = y ∧ ‖x.val‖ = 1) ∧
        (∀ z, (∃ x, u x = z) ∨ (∃ y, v y = z)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let D := closedBall (0 : E) 1
  let S := sphere (0 : F) 1
  let put (t : ℝ) (x : E) : F := WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t (fun i => x i))
  let tail (v : F) : E := WithLp.toLp 2 (fun i => v i.succ)
  have head_put (t : ℝ) (x : E) : (put t x) 0 = t := by
    exact Fin.cons_zero (α := fun _ : Fin (n + 1) => ℝ) t (fun i => x i)
  have tail_put (t : ℝ) (x : E) : tail (put t x) = x := by
    apply PiLp.ext
    intro i
    exact Fin.cons_succ (α := fun _ : Fin (n + 1) => ℝ) t (fun j => x j) i
  have reconstruct (v : F) : put (v 0) (tail v) = v := by
    apply PiLp.ext
    refine Fin.cases ?_ (fun i => ?_)
    · exact head_put _ _
    · exact Fin.cons_succ (α := fun _ : Fin (n + 1) => ℝ) (v 0) (fun j => v j.succ) i
  have sq_put (t : ℝ) (x : E) : ‖put t x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
    change (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t (fun i => x i) 0) ^ 2 +
      (∑ i : Fin n, (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t (fun j => x j) i.succ) ^ 2) = _
    simp only [Fin.cons_zero, Fin.cons_succ]
  let height (x : D) := Real.sqrt (1 - ‖x.val‖ ^ 2)
  have height_sq (x : D) : (height x)^2 = 1 - ‖x.val‖ ^ 2 := by
    apply Real.sq_sqrt
    have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
    nlinarith [norm_nonneg x.val]
  have ch : Continuous height := Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_subtype_val.norm.pow 2))
  let hem (c : ℝ) (hc : c^2 = 1) (x : D) : S :=
    ⟨put (c * height x) x.val, mem_sphere_zero_iff_norm.mpr (by
      have h := sq_put (c * height x) x.val
      rw [mul_pow, hc, one_mul, height_sq] at h
      nlinarith [norm_nonneg (put (c * height x) x.val)])⟩
  have continuous_hem (c : ℝ) (hc : c^2 = 1) : Continuous (hem c hc) := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
    apply continuous_pi
    refine Fin.cases ?_ (fun i => ?_)
    · change Continuous (fun x : D => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (c * height x) (fun i => x.val i) 0)
      simp only [Fin.cons_zero]
      exact ch.const_mul c
    · change Continuous (fun x : D => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (c * height x) (fun j => x.val j) i.succ)
      simp only [Fin.cons_succ]
      exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
        (continuous_subtype_val : Continuous (fun x : D => (x.val : EuclideanSpace ℝ (Fin n))))
  have same_tail {c d : ℝ} {hc : c^2 = 1} {hd : d^2 = 1} {x y : D}
      (h : hem c hc x = hem d hd y) : x = y := by
    apply Subtype.ext
    simpa only [hem, tail_put] using congrArg (fun z : S => tail z.val) h
  let u := hem 1 (by norm_num)
  let v := hem (-1) (by norm_num)
  have hup : (1 : ℝ)^2 = 1 := by norm_num
  have hdn : (-1 : ℝ)^2 = 1 := by norm_num
  refine ⟨u, v, continuous_hem 1 hup, continuous_hem (-1) hdn, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact same_tail (c := 1) (d := 1) (hc := hup) (hd := hup) (x := x) (y := y) h
  · intro x y h
    exact same_tail (c := -1) (d := -1) (hc := hdn) (hd := hdn) (x := x) (y := y) h
  · intro x y
    constructor
    · intro h
      have hxy : x = y := same_tail (c := 1) (d := -1) (hc := hup) (hd := hdn) (x := x) (y := y) h
      subst y
      have hh := congrArg (fun z : S => z.val 0) h
      change (put (1 * height x) x.val) 0 = (put (-1 * height x) x.val) 0 at hh
      rw [head_put, head_put] at hh
      have hzero : height x = 0 := by linarith
      have hs := height_sq x
      rw [hzero] at hs
      exact ⟨rfl, by nlinarith [norm_nonneg x.val]⟩
    · rintro ⟨hxy, hx⟩
      subst y
      apply Subtype.ext
      have hz : height x = 0 := by simp [height, hx]
      change put (1 * height x) x.val = put (-1 * height x) x.val
      simp [hz]
  · intro z
    have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hs := sq_put (z.val 0) (tail z.val)
    rw [reconstruct, hz] at hs
    have hb : ‖tail z.val‖ ≤ 1 := by nlinarith [sq_nonneg (z.val 0)]
    let x : D := ⟨tail z.val, mem_closedBall_zero_iff.mpr hb⟩
    have ht : height x = |z.val 0| := by
      change Real.sqrt (1 - ‖tail z.val‖ ^ 2) = |z.val 0|
      rw [show 1 - ‖tail z.val‖ ^ 2 = (z.val 0)^2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hpos : 0 ≤ z.val 0
    · left
      refine ⟨x, Subtype.ext ?_⟩
      change put (1 * height x) (tail z.val) = z.val
      simpa [ht, abs_of_nonneg hpos] using reconstruct z.val
    · right
      refine ⟨x, Subtype.ext ?_⟩
      change put (-1 * height x) (tail z.val) = z.val
      simpa [ht, abs_of_neg (lt_of_not_ge hpos)] using reconstruct z.val

theorem exists_centered_chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (p : M) :
    ∃ χ : E → M, Topology.IsOpenEmbedding χ ∧ χ 0 = p := by
  let c := chartAt E p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds E p)
  let u : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (c p) r
  have hs : u.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : u.target = Metric.ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  refine ⟨u.trans c.symm, (u.trans c.symm).isOpenEmbedding ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ u.source := hs.symm ▸ Set.mem_univ x
    exact ⟨hx, hball (ht ▸ u.map_source hx)⟩
  · change c.symm (u 0) = p
    rw [show u 0 = c p from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact c.left_inv (mem_chart_source E p)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3

end

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2

open Set Metric Topology MeasureTheory

open scoped ContinuousMap

lemma paste_closed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) {f g : X → Y}
    (hf : ContinuousOn f s) (hg : ContinuousOn g t) (he : EqOn f g (s ∩ t)) :
    ∃ h, ContinuousOn h (s ∪ t) ∧ EqOn h f s ∧ EqOn h g t := by
  classical
  let h := s.piecewise f g
  have h₁ : EqOn h f s := s.piecewise_eqOn f g
  have h₂ : EqOn h g t := by
    intro x hx
    by_cases xs : x ∈ s
    · exact (h₁ xs).trans (he ⟨xs, hx⟩)
    · exact Set.piecewise_eq_of_notMem _ _ _ xs
  exact ⟨h, (hf.congr h₁).union_of_isClosed (hg.congr h₂) hs ht, h₁, h₂⟩

lemma chart_extend {X Y E : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E] [Nonempty E] [TietzeExtension.{0,0} E]
    (χ : E → Y) (hχ : IsOpenEmbedding χ) (s : Set X) (hs : IsClosed s)
    (f : X → Y) (hf : ContinuousOn f s) (hm : MapsTo f s (range χ)) :
    ∃ g, Continuous g ∧ EqOn g f s := by
  let e := hχ.toOpenPartialHomeomorph χ
  have ht : e.target = range χ := hχ.toOpenPartialHomeomorph_target χ
  have hc : ContinuousOn (e.symm ∘ f) s :=
    e.continuousOn_symm.comp hf (by rw [ht]; exact hm)
  let v : C(s, E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨u, hu⟩ := v.exists_restrict_eq hs
  refine ⟨χ ∘ u, hχ.continuous.comp u.continuous, ?_⟩
  intro x hx
  have hv : u x = e.symm (f x) := DFunLike.congr_fun hu ⟨x, hx⟩
  change χ (u x) = f x
  rw [hv]
  exact e.right_inv (by rw [ht]; exact hm hx)

lemma expand_one {X Y E : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E] [Nonempty E] [TietzeExtension.{0,0} E]
    (χ : E → Y) (hχ : IsOpenEmbedding χ) (s t : Set X) (hs : IsClosed s)
    (ht : IsClosed t) (f : X → Y) (hf : ContinuousOn f s)
    (hm : MapsTo f t (range χ)) :
    ∃ (u : Set X) (g : X → Y), IsClosed u ∧ s ⊆ u ∧ t ⊆ interior u ∧
      ContinuousOn g u ∧ EqOn g f s := by
  have hc := hf.preimage_isClosed_of_isClosed hs hχ.isOpen_range.isClosed_compl
  obtain ⟨v, hv, hv₁, hv₂⟩ := normal_exists_closure_subset ht hc.isOpen_compl
    (show t ⊆ (s ∩ f ⁻¹' (range χ)ᶜ)ᶜ from fun _ hx h => h.2 (hm hx))
  obtain ⟨g, cg, hg⟩ := chart_extend χ hχ (s ∩ closure v) (hs.inter isClosed_closure)
    f (hf.mono inter_subset_left) (by
      intro x hx
      by_contra h
      exact hv₂ hx.2 ⟨hx.1, h⟩)
  obtain ⟨r, cr, hr, _⟩ := paste_closed hs isClosed_closure hf cg.continuousOn hg.symm
  exact ⟨s ∪ closure v, r, hs.union isClosed_closure, subset_union_left,
    hv₁.trans (interior_maximal (subset_closure.trans subset_union_right) hv), cr, hr⟩

lemma extend_near {X Y E : Type} [TopologicalSpace X] [T4Space X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (K : Set X) (hk : IsCompact K) (f : X → Y) (hf : ContinuousOn f K) :
    ∃ (u : Set X) (g : X → Y), IsClosed u ∧ K ⊆ interior u ∧ ContinuousOn g u ∧ EqOn g f K := by
  let P := fun t : Set X => ∀ s : Set X, IsClosed s → K ⊆ s →
    ∀ v : X → Y, ContinuousOn v s → EqOn v f K →
    ∃ (u : Set X) (g : X → Y), IsClosed u ∧ s ⊆ u ∧ t ⊆ interior u ∧
      ContinuousOn g u ∧ EqOn g v s
  have hp : P K := by
    refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro s hs _ v hv _
      exact ⟨s, v, hs, Subset.rfl, empty_subset _, hv, fun _ _ => rfl⟩
    · intro t t' h ht' s hs hks v hv eq
      obtain ⟨u, g, hu, hsu, hi, cg, hg⟩ := ht' s hs hks v hv eq
      exact ⟨u, g, hu, hsu, h.trans hi, cg, hg⟩
    · intro t t' ht ht' s hs hks v hv eq
      obtain ⟨u, g, hu, hsu, hi, cg, hg⟩ := ht s hs hks v hv eq
      obtain ⟨w, r, hw, huw, hi', cr, hr⟩ := ht' u hu (hks.trans hsu) g cg
        ((hg.mono hks).trans eq)
      exact ⟨w, r, hw, hsu.trans huw, union_subset (hi.trans (interior_mono huw)) hi',
        cr, (hr.mono hsu).trans hg⟩
    · intro x hx
      obtain ⟨χ, hχ, h₀⟩ :=
        OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart
          E (f x)
      have hc := hf.preimage_isClosed_of_isClosed hk.isClosed hχ.isOpen_range.isClosed_compl
      obtain ⟨w, hw, hw₁, hw₂⟩ := normal_exists_closure_subset
        (isClosed_singleton (x := x)) hc.isOpen_compl
        (singleton_subset_iff.mpr fun h => h.2 ⟨0, h₀⟩)
      refine ⟨K ∩ closure w, inter_mem_nhdsWithin _ (Filter.mem_of_superset
        (hw.mem_nhds (hw₁ (mem_singleton x))) subset_closure), ?_⟩
      intro s hs hks v hv eq
      refine expand_one χ hχ s _ hs (hk.isClosed.inter isClosed_closure)
        v hv ?_
      intro y hy
      rw [eq hy.1]
      by_contra h
      exact hw₂ hy.2 ⟨hy.1, h⟩
  obtain ⟨u, g, hu, _, hi, cg, hg⟩ := hp K hk.isClosed Subset.rfl f hf (fun _ _ => rfl)
  exact ⟨u, g, hu, hi, cg, hg⟩

lemma axes_mono {ι : Type} [Fintype ι] (a b c d : ι → ℝ) (h₁ : a ≤ c) (h₂ : d ≤ b) :
    (Finset.univ.filter fun i => c i < d i) ⊆ (Finset.univ.filter fun i => a i < b i) := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_lt (h₁ i) (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (h₂ i))⟩

lemma axes_lt {ι : Type} [Fintype ι] (a b c d : ι → ℝ) (h₁ : a ≤ c) (h₂ : d ≤ b)
    (i : ι) (hi : a i < b i) (he : c i = d i) :
    (Finset.univ.filter fun j => c j < d j).card <
      (Finset.univ.filter fun j => a j < b j).card := by
  apply Finset.card_lt_card
  refine ⟨axes_mono a b c d h₁ h₂, fun hs => ?_⟩
  have h := (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))).2
  exact (ne_of_lt h) he

lemma coord_closed {ι : Type} [Fintype ι] (a b : ι → ℝ) :
    IsClosed {x : ι → ℝ | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)} := by
  have h : {x : ι → ℝ | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)} =
      ⋃ i, {x : ι → ℝ | a i < b i ∧ (x i = a i ∨ x i = b i)} := by ext; simp
  rw [h]
  apply isClosed_iUnion_of_finite
  intro i
  by_cases hi : a i < b i
  · simpa only [hi, true_and, ofPred_or] using
      ((isClosed_eq (continuous_apply i) (continuous_const (y := a i))).union
        (isClosed_eq (continuous_apply i) (continuous_const (y := b i))))
  · simp [hi]

lemma small_box {ι : Type} [Fintype ι] (a b x y : ι → ℝ) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ j, b j - a j ≤ δ) :
    y ∈ closedBall x δ := by
  rw [mem_closedBall, dist_pi_le_iff hδ.le]
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1 i, hx.2 i, hy.1 i, hy.2 i, hsmall i]

lemma cut_weight {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (i : ι) (δ : ℝ) (hδ : 0 < δ) (hi : δ < b i - a i) :
    let c := a i + δ
    let w := fun x y : ι → ℝ => ∑ j, ⌈(y j - x j) / δ⌉₊
    w a (Function.update b i c) < w a b ∧ w (Function.update a i c) b < w a b := by
  let c := a i + δ
  have hm : 1 < ⌈(b i - a i) / δ⌉₊ := by
    by_contra! hn
    have h := Nat.ceil_le.mp hn
    norm_num at h
    exact (not_le.mpr hi) ((div_le_iff₀ hδ).mp h |>.trans (by simp))
  have hr : ⌈(b i - c) / δ⌉₊ < ⌈(b i - a i) / δ⌉₊ := by
    have he : (b i - a i) / δ = (b i - c) / δ + 1 := by
      dsimp [c]
      field_simp
      ring
    rw [he, Nat.ceil_add_one (div_nonneg (by dsimp [c]; linarith) hδ.le)]
    exact Nat.lt_succ_self _
  have hl : ⌈(c - a i) / δ⌉₊ < ⌈(b i - a i) / δ⌉₊ := by
    simpa [c, div_self hδ.ne'] using hm
  dsimp only
  constructor
  · apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j; simpa [c] using hl.le
      · simp [Function.update_of_ne hj]
    · exact ⟨i, Finset.mem_univ _, by simpa [c] using hl⟩
  · apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j; simpa [c] using hr.le
      · simp [Function.update_of_ne hj]
    · exact ⟨i, Finset.mem_univ _, by simpa [c] using hr⟩

lemma cut_geometry {ι : Type} [DecidableEq ι] (a b : ι → ℝ) (h : a ≤ b) (i : ι)
    (c : ℝ) (h₁ : a i < c) (h₂ : c < b i) :
    let u := Function.update b i c
    let v := Function.update a i c
    let R := fun l r : ι → ℝ => {x : ι → ℝ | ∃ j, l j < r j ∧ (x j = l j ∨ x j = r j)}
    a ≤ u ∧ u ≤ b ∧ a ≤ v ∧ v ≤ b ∧ Icc a b = Icc a u ∪ Icc v b ∧
    Icc a u ∩ Icc v b ⊆ R a u ∩ R v b ∧
    (Icc a u ∩ R a b ⊆ R a u) ∧ (Icc v b ∩ R a b ⊆ R v b) := by
  let u := Function.update b i c
  let v := Function.update a i c
  have hu : a ≤ u := le_update_iff.mpr ⟨h₁.le, fun j _ => h j⟩
  have hu' : u ≤ b := update_le_iff.mpr ⟨h₂.le, fun j _ => le_rfl⟩
  have hv : a ≤ v := le_update_iff.mpr ⟨h₁.le, fun j _ => le_rfl⟩
  have hv' : v ≤ b := update_le_iff.mpr ⟨h₂.le, fun j _ => h j⟩
  have hu₀ : u i = c := by simp [u]
  have hv₀ : v i = c := by simp [v]
  refine ⟨hu, hu', hv, hv', ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ (union_subset (Icc_subset_Icc le_rfl hu') (Icc_subset_Icc hv le_rfl))
    intro x hx
    rcases le_total (x i) c with hxi | hxi
    · exact Or.inl ⟨hx.1, le_update_iff.mpr ⟨hxi, fun j _ => hx.2 j⟩⟩
    · exact Or.inr ⟨update_le_iff.mpr ⟨hxi, fun j _ => hx.1 j⟩, hx.2⟩
  · intro x hx
    have he : x i = c :=
      le_antisymm ((hx.1.2 i).trans_eq hu₀) (hv₀.symm.trans_le (hx.2.1 i))
    exact ⟨⟨i, h₁.trans_eq hu₀.symm, Or.inr (he.trans hu₀.symm)⟩,
      ⟨i, hv₀.trans_lt h₂, Or.inl (he.trans hv₀.symm)⟩⟩
  · rintro x ⟨hx, j, hj, he⟩
    by_cases hji : j = i
    · subst j
      have hxc := (hx.2 i).trans_eq hu₀
      exact ⟨i, h₁.trans_eq hu₀.symm, Or.inl (he.resolve_right (ne_of_lt (hxc.trans_lt h₂)))⟩
    · exact ⟨j, by simpa [Function.update_of_ne hji] using hj,
        by simpa [Function.update_of_ne hji] using he⟩
  · rintro x ⟨hx, j, hj, he⟩
    by_cases hji : j = i
    · subst j
      have hcx := hv₀.symm.trans_le (hx.1 i)
      exact ⟨i, hv₀.trans_lt h₂, Or.inr (he.resolve_left (ne_of_gt (h₁.trans_le hcx)))⟩
    · exact ⟨j, by simpa [Function.update_of_ne hji] using hj,
        by simpa [Function.update_of_ne hji] using he⟩

lemma buffered_fill {ι Y : Type} [Fintype ι] [TopologicalSpace Y] (L U : ι → ℝ)
    (hLU : L ≤ U) (δ : ℝ) (hδ : 0 < δ)
    (partialFill : ∀ a b : ι → ℝ, L ≤ a → b ≤ U → a ≤ b →
      ∀ s : Set (ι → ℝ), IsClosed s → s ⊆ Icc a b →
      s ⊆ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)} →
      ∀ f : (ι → ℝ) → Y, ContinuousOn f s → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f s)
    (A : Set (ι → ℝ)) (hA : IsClosed A) (f₀ : (ι → ℝ) → Y) (hf₀ : ContinuousOn f₀ A) :
    ∃ g, ContinuousOn g (Icc L U) ∧
      ∀ x ∈ Icc L U, closedBall x δ ⊆ A → g x = f₀ x := by
  classical
  let R := fun a b : ι → ℝ => {x : ι → ℝ | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
  let w := fun a b : ι → ℝ => ∑ j, ⌈(b j - a j) / δ⌉₊
  let P := fun a b : ι → ℝ => ∀ s : Set (ι → ℝ), IsClosed s →
    ∀ f : (ι → ℝ) → Y, ContinuousOn f s →
    ∃ g, ContinuousOn g (Icc a b) ∧
      ∀ x ∈ Icc a b, x ∈ s → (x ∈ R a b ∨ closedBall x δ ⊆ s) → g x = f x
  have step : ∀ k : ℕ, ∀ a b, L ≤ a → b ≤ U → a ≤ b → w a b = k → P a b := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b ha hb hab hw s hs f hf
      by_cases small : ∀ j, b j - a j ≤ δ
      · by_cases h : Icc a b ⊆ s
        · exact ⟨f, hf.mono h, fun _ _ _ _ => rfl⟩
        obtain ⟨g, cg, hg⟩ := partialFill a b ha hb hab (s ∩ Icc a b ∩ R a b)
          ((hs.inter isClosed_Icc).inter (coord_closed a b))
          (inter_subset_left.trans inter_subset_right) inter_subset_right f
          (hf.mono (inter_subset_left.trans inter_subset_left))
        refine ⟨g, cg, fun x hx hxs hx' => hg ⟨⟨hxs, hx⟩, hx'.resolve_right ?_⟩⟩
        exact fun hz => h fun y hy => hz (small_box a b x y hx hy hδ small)
      push Not at small
      obtain ⟨i, hi⟩ := small
      let c := a i + δ
      let u := Function.update b i c
      let v := Function.update a i c
      let T := Icc a u ∩ Icc v b
      obtain ⟨hau, hub, hav, hvb, cover, edge, carry₁, carry₂⟩ :=
        cut_geometry a b hab i c (by dsimp [c]; linarith) (by dsimp [c]; linarith)
      have ct : IsClosed T := isClosed_Icc.inter isClosed_Icc
      obtain ⟨m, cm, hm⟩ := partialFill a u ha (hub.trans hb) hau (s ∩ T)
        (hs.inter ct) (inter_subset_right.trans inter_subset_left)
        (fun _ hx => (edge hx.2).1) f (hf.mono inter_subset_left)
      obtain ⟨f', cf', hfs, _⟩ := paste_closed hs ct hf (cm.mono inter_subset_left) hm.symm
      obtain ⟨hw₁, hw₂⟩ := cut_weight a b i δ hδ hi
      obtain ⟨g, cg, eg⟩ := ih (w a u) (hw₁.trans_eq hw) a u ha (hub.trans hb) hau rfl
        (s ∪ T) (hs.union ct) f' cf'
      obtain ⟨r, cr, er⟩ := ih (w v b) (hw₂.trans_eq hw) v b (ha.trans hav) hb hvb rfl
        (s ∪ T) (hs.union ct) f' cf'
      have share : EqOn g r T := by
        intro x hx
        exact (eg x hx.1 (.inr hx) (.inl (edge hx).1)).trans
          (er x hx.2 (.inr hx) (.inl (edge hx).2)).symm
      obtain ⟨z, cz, ez₁, ez₂⟩ := paste_closed isClosed_Icc isClosed_Icc cg cr share
      refine ⟨z, cover.symm ▸ cz, ?_⟩
      intro x hx hxs hy
      rw [cover] at hx
      rcases hx with hl | hr
      · rw [ez₁ hl, eg x hl (.inl hxs) (hy.imp (fun h => carry₁ ⟨hl, h⟩)
          (fun h => h.trans subset_union_left)), hfs hxs]
      · rw [ez₂ hr, er x hr (.inl hxs) (hy.imp (fun h => carry₂ ⟨hr, h⟩)
          (fun h => h.trans subset_union_left)), hfs hxs]
  obtain ⟨g, cg, hg⟩ := step (w L U) L U le_rfl le_rfl hLU rfl A hA f₀ hf₀
  exact ⟨g, cg, fun x hx hy => hg x hx (hy (mem_closedBall_self hδ.le)) (Or.inr hy)⟩

lemma fill_faces {ι Y : Type} [Fintype ι] [TopologicalSpace Y]
    (a b : ι → ℝ) (hab : a ≤ b)
    (lower : ∀ c d : ι → ℝ, c ≤ d →
      (Finset.univ.filter fun j => c j < d j).card <
        (Finset.univ.filter fun j => a j < b j).card →
      ∀ s : Set (ι → ℝ), IsClosed s → s ⊆ Icc c d →
      ∀ f : (ι → ℝ) → Y, ContinuousOn f s → ∃ g, ContinuousOn g (Icc c d) ∧ EqOn g f s)
    (whole : ∀ f : (ι → ℝ) → Y,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (s : Set (ι → ℝ)) (hs : IsClosed s) (hsb : s ⊆ Icc a b)
    (hr : s ⊆ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)})
    (f : (ι → ℝ) → Y) (hf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f s := by
  classical
  let J := Finset.univ.filter fun i => a i < b i
  let face := fun i r => Icc (Function.update a i r) (Function.update b i r)
  have addFace (i : ι) (hi : i ∈ J) (r : ℝ) (hr₁ : a i ≤ r) (hr₂ : r ≤ b i)
      (t : Set (ι → ℝ)) (ht : IsClosed t) (v : (ι → ℝ) → Y) (cv : ContinuousOn v t) :
      ∃ g, ContinuousOn g (t ∪ face i r) ∧ EqOn g v t := by
    have h₁ : a ≤ Function.update a i r := le_update_iff.mpr ⟨hr₁, fun j _ => le_rfl⟩
    have h₂ : Function.update b i r ≤ b := update_le_iff.mpr ⟨hr₂, fun j _ => le_rfl⟩
    have h₃ : Function.update a i r ≤ Function.update b i r := by
      intro j
      by_cases he : j = i
      · simp [he]
      · simpa [Function.update_of_ne he] using hab j
    have hd := axes_lt a b _ _ h₁ h₂ i (Finset.mem_filter.mp hi).2 (by simp)
    obtain ⟨g, cg, hg⟩ := lower _ _ h₃ hd (t ∩ face i r)
      (ht.inter isClosed_Icc) inter_subset_right v (cv.mono inter_subset_left)
    obtain ⟨w, cw, hw, _⟩ := paste_closed ht isClosed_Icc cv cg hg.symm
    exact ⟨w, cw, hw⟩
  have stage (I : Finset ι) (hi : I ⊆ J) :
      ∃ (t : Set (ι → ℝ)) (v : (ι → ℝ) → Y), IsClosed t ∧ s ⊆ t ∧
        ContinuousOn v t ∧ EqOn v f s ∧
        ∀ i ∈ I, face i (a i) ⊆ t ∧ face i (b i) ⊆ t := by
    induction I using Finset.induction_on with
    | empty => exact ⟨s, f, hs, Subset.rfl, hf, fun _ _ => rfl, by simp⟩
    | @insert i I _ ih =>
      obtain ⟨hi', hI⟩ := Finset.insert_subset_iff.mp hi
      obtain ⟨t, v, ht, hst, cv, hv, hfaces⟩ := ih hI
      obtain ⟨w, cw, hw⟩ := addFace i hi' (a i) le_rfl (hab i) t ht v cv
      obtain ⟨z, cz, hz⟩ := addFace i hi' (b i) (hab i) le_rfl _
        (ht.union isClosed_Icc) w cw
      refine ⟨_, z, (ht.union isClosed_Icc).union isClosed_Icc,
        hst.trans (subset_union_left.trans subset_union_left), cz,
        (hz.mono (hst.trans subset_union_left)).trans ((hw.mono hst).trans hv), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact ⟨subset_union_right.trans subset_union_left, subset_union_right⟩
      · exact ⟨(hfaces j hj').1.trans (subset_union_left.trans subset_union_left),
          (hfaces j hj').2.trans (subset_union_left.trans subset_union_left)⟩
  obtain ⟨t, v, _, _, cv, hv, hfaces⟩ := stage J (Finset.Subset.refl _)
  have memFace (x : ι → ℝ) (hx : x ∈ Icc a b) (i : ι) :
      x ∈ face i (x i) :=
    ⟨update_le_iff.mpr ⟨le_rfl, fun j _ => hx.1 j⟩, le_update_iff.mpr ⟨le_rfl, fun j _ => hx.2 j⟩⟩
  obtain ⟨g, cg, eg⟩ := whole v (cv.mono (by
    rintro x ⟨hx, i, hi, he⟩
    have hi' : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hm := memFace x hx i
    rcases he with he | he
    · rw [he] at hm
      exact (hfaces i hi').1 hm
    · rw [he] at hm
      exact (hfaces i hi').2 hm))
  exact ⟨g, cg, (eg.mono (subset_inter hsb hr)).trans hv⟩

lemma fill_closed {ι Y E : Type} [Fintype ι] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (whole : ∀ a b : ι → ℝ, a ≤ b → ∀ f : (ι → ℝ) → Y,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (a b : ι → ℝ) (hab : a ≤ b)
    (s : Set (ι → ℝ)) (hs : IsClosed s) (hsb : s ⊆ Icc a b)
    (f : (ι → ℝ) → Y) (hf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f s := by
  let dim := fun l r : ι → ℝ => (Finset.univ.filter fun j => l j < r j).card
  suffices step : ∀ k : ℕ, ∀ l r : ι → ℝ, l ≤ r → dim l r = k →
      ∀ A : Set (ι → ℝ), IsClosed A → A ⊆ Icc l r →
      ∀ v : (ι → ℝ) → Y, ContinuousOn v A → ∃ g, ContinuousOn g (Icc l r) ∧ EqOn g v A from
    step _ a b hab rfl s hs hsb f hf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l r hlr he A hA hAr v cv
    have hk : IsCompact A := isCompact_Icc.of_isClosed_subset hA hAr
    obtain ⟨u, w, hu, hin, cw, ew⟩ := extend_near (E := E) A hk v cv
    obtain ⟨δ, hδ, hbuf⟩ := hk.exists_cthickening_subset_open isOpen_interior hin
    have hboxes : ∀ x y : ι → ℝ, l ≤ x → y ≤ r → x ≤ y →
        ∀ t : Set (ι → ℝ), IsClosed t → t ⊆ Icc x y →
        t ⊆ {z | ∃ i, x i < y i ∧ (z i = x i ∨ z i = y i)} →
        ∀ q : (ι → ℝ) → Y, ContinuousOn q t → ∃ g, ContinuousOn g (Icc x y) ∧ EqOn g q t := by
      intro x y hl hr hxy
      apply fill_faces x y hxy _ (whole x y hxy)
      intro c d hcd hlt
      have hdim : dim x y ≤ k :=
        (Finset.card_le_card (axes_mono l r x y hl hr)).trans_eq he
      exact ih _ (lt_of_lt_of_le hlt hdim) c d hcd rfl
    obtain ⟨g, cg, eg⟩ := buffered_fill l r hlr δ hδ hboxes u hu w cw
    exact ⟨g, cg, fun x hx => (eg x (hAr hx)
      ((closedBall_subset_cthickening hx δ).trans (hbuf.trans interior_subset))).trans (ew hx)⟩

lemma fill_compact {ι Y E : Type} [Fintype ι] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (whole : ∀ a b : ι → ℝ, a ≤ b → ∀ f : (ι → ℝ) → Y,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (K : Set (ι → ℝ)) (hk : IsCompact K) (f : (ι → ℝ) → Y) (hf : ContinuousOn f K) :
    ∃ g, Continuous g ∧ EqOn g f K := by
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall 0
  let R := max r 0
  have hr₀ : 0 ≤ R := le_max_right _ _
  let a := fun _ : ι => -R
  let b := fun _ : ι => R
  have hab : a ≤ b := fun _ => neg_le_self hr₀
  have hK : K ⊆ Icc a b := by
    intro x hx
    have hd := (dist_pi_le_iff hr₀).mp ((mem_closedBall.mp (hr hx)).trans (le_max_left _ _))
    have he (i : ι) : -R ≤ x i ∧ x i ≤ R := by
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] using hd i
    exact ⟨fun i => (he i).1, fun i => (he i).2⟩
  obtain ⟨g, cg, eg⟩ := fill_closed (E := E) whole a b hab K hk.isClosed hK f hf
  let p := fun x : ι → ℝ => fun i => max (a i) (min (b i) (x i))
  have cp : Continuous p := by unfold p; fun_prop
  have hp (x : ι → ℝ) : p x ∈ Icc a b :=
    ⟨fun i => le_max_left _ _, fun i => max_le (hab i) (min_le_left _ _)⟩
  refine ⟨g ∘ p, cg.comp_continuous cp hp, ?_⟩
  intro x hx
  have hx' := hK hx
  have pe : p x = x := by
    ext i
    exact (congrArg (max (a i)) (min_eq_right (hx'.2 i))).trans (max_eq_right (hx'.1 i))
  exact (congrArg g pe).trans (eg hx)

lemma transfer_patch {X D Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace D] [T2Space D] [TopologicalSpace Y] [Nonempty Y]
    (he : ∀ K : Set D, IsCompact K → ∀ f : D → Y, ContinuousOn f K →
      ∃ g, Continuous g ∧ EqOn g f K)
    (W : Set X) (hw : IsCompact W) (q : X → D)
    (cq : ContinuousOn q W) (iq : InjOn q W)
    (s : Set X) (hs : IsClosed s) (f : X → Y) (cf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (s ∪ W) ∧ EqOn g f s := by
  classical
  let T := s ∩ W
  have : CompactSpace T := isCompact_iff_compactSpace.mp (hw.inter_left hs)
  let e := T.domRestrict q
  have ce : Continuous e :=
    continuousOn_iff_continuous_domRestrict.mp (cq.mono inter_subset_right)
  have ie : Function.Injective e :=
    fun x y h => Subtype.ext (iq x.property.2 y.property.2 h)
  have emb := ce.isClosedEmbedding ie
  let F := Function.extend e (T.domRestrict f) (fun _ => Classical.arbitrary Y)
  have fe : F ∘ e = T.domRestrict f := funext (ie.extend_apply (T.domRestrict f) (fun _ => Classical.arbitrary Y))
  have cF : ContinuousOn F (range e) := by
    rw [← Set.image_univ, emb.isEmbedding.isInducing.continuousOn_image_iff, fe, continuousOn_univ]
    exact continuousOn_iff_continuous_domRestrict.mp (cf.mono inter_subset_left)
  obtain ⟨g, cg, eg⟩ := he _ (isCompact_range ce) _ cF
  have eq : EqOn f (g ∘ q) (s ∩ W) := by
    intro x hx
    let t : T := ⟨x, hx⟩
    exact ((eg (show e t ∈ range e from ⟨t, rfl⟩)).trans (congrFun fe t)).symm
  obtain ⟨v, cv, ev, _⟩ := paste_closed hs hw.isClosed cf (cg.comp_continuousOn cq) eq
  exact ⟨v, cv, ev⟩

lemma cover_patches {X D Y : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    [TopologicalSpace D] [T2Space D] [TopologicalSpace Y] [Nonempty Y]
    (he : ∀ K : Set D, IsCompact K → ∀ f : D → Y, ContinuousOn f K →
      ∃ g, Continuous g ∧ EqOn g f K)
    (charts : ∀ x : X, ∃ u ∈ 𝓝 x, ∃ q : X → D, ContinuousOn q u ∧ InjOn q u)
    (K : Set X) (hk : IsCompact K) (s : Set X) (hs : IsClosed s)
    (f : X → Y) (cf : ContinuousOn f s) :
    ∃ g, ContinuousOn g (s ∪ K) ∧ EqOn g f s := by
  let P := fun A : Set X => ∀ t : Set X, IsClosed t → ∀ v : X → Y, ContinuousOn v t →
    ∃ (w : Set X) (g : X → Y), IsClosed w ∧ t ⊆ w ∧ A ⊆ w ∧ ContinuousOn g w ∧ EqOn g v t
  have p : P K := by
    refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro t ht v cv
      exact ⟨t, v, ht, Subset.rfl, empty_subset _, cv, fun _ _ => rfl⟩
    · intro A B hab hB t ht v cv
      obtain ⟨w, g, hw, htw, hbw, cg, eg⟩ := hB t ht v cv
      exact ⟨w, g, hw, htw, hab.trans hbw, cg, eg⟩
    · intro A B hA hB t ht v cv
      obtain ⟨u, z, hu, htu, hau, cz, ez⟩ := hA t ht v cv
      obtain ⟨w, g, hw, huw, hbw, cg, eg⟩ := hB u hu z cz
      exact ⟨w, g, hw, htu.trans huw, union_subset (hau.trans huw) hbw, cg,
        (eg.mono htu).trans ez⟩
    · intro x _
      obtain ⟨u, hux, q, cq, iq⟩ := charts x
      obtain ⟨b, hbx, hb, hbu⟩ := exists_mem_nhds_isClosed_subset hux
      refine ⟨K ∩ b, inter_mem_nhdsWithin _ hbx, ?_⟩
      intro t ht v cv
      have hsub : K ∩ b ⊆ u := inter_subset_right.trans hbu
      obtain ⟨g, cg, eg⟩ := transfer_patch he _ (hk.inter_right hb) q
        (cq.mono hsub) (iq.mono hsub) t ht v cv
      exact ⟨t ∪ (K ∩ b), g, ht.union (hk.isClosed.inter hb),
        subset_union_left, subset_union_right, cg, eg⟩
  obtain ⟨w, g, _, hsw, hkw, cg, eg⟩ := p s hs f cf
  exact ⟨g, cg.mono (union_subset hsw hkw), eg⟩

lemma avoid_zero {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ D < Module.finrank ℝ E) (K : Set D) (hk : IsCompact K)
    (f : D → E) (cf : Continuous f) (hf : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : D → E, Continuous g ∧ (∀ x, g x ≠ 0) ∧ EqOn g f K := by
  have h0 : (0 : E) ∉ f '' K := by
    rintro ⟨x, hx, he⟩
    exact hf x hx he
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp
    ((hk.image cf).isClosed.isOpen_compl.mem_nhds h0)
  have hr' : 0 < r/4 := by linarith
  obtain ⟨v, cv, hv, _⟩ := cf.exists_contDiff_approx 1 (ε := fun _ => r/4)
    continuous_const (fun _ => hr')
  have hdense := ContDiff.dense_compl_range_of_finrank_lt_finrank
    (show ContDiff ℝ 1 v from cv) hd
  obtain ⟨z, hz, hzn⟩ := hdense.exists_dist_lt 0 hr'
  rw [dist_zero_left] at hzn
  have hdisj : Disjoint K {x | ‖f x‖ ≤ r/2} := by
    refine Set.disjoint_left.mpr fun x hx he => ?_
    change ‖f x‖ ≤ r/2 at he
    exact hrK (show f x ∈ ball 0 r by rw [mem_ball, dist_zero_right]; linarith)
      ⟨x, hx, rfl⟩
  obtain ⟨u, u₀, u₁, hu⟩ := exists_continuous_zero_one_of_isClosed hk.isClosed
    (isClosed_le cf.norm continuous_const) hdisj
  let d := fun x => v x - f x - z
  refine ⟨fun x => f x + u x • d x, cf.add (u.continuous.smul
    ((cv.continuous.sub cf).sub continuous_const)), ?_, ?_⟩
  · intro x he
    change f x + u x • d x = 0 at he
    by_cases h : ‖f x‖ ≤ r/2
    · have hx : u x = 1 := u₁ h
      rw [hx, one_smul] at he
      apply hz
      refine ⟨x, sub_eq_zero.mp ?_⟩
      dsimp [d] at he
      rwa [show v x - z = f x + (v x - f x - z) by abel]
    · have h₁ := hv x
      rw [dist_eq_norm] at h₁
      have hd' : ‖d x‖ < r/2 :=
        (norm_sub_le (v x - f x) z).trans_lt (by linarith)
      have he' : f x = -(u x • d x) := eq_neg_of_add_eq_zero_left he
      apply h
      calc
        ‖f x‖ = ‖u x‖ * ‖d x‖ := by rw [he', norm_neg, norm_smul]
        _ ≤ 1 * ‖d x‖ := mul_le_mul_of_nonneg_right
          (by rw [Real.norm_of_nonneg (hu x).1]; exact (hu x).2) (norm_nonneg _)
        _ ≤ r/2 := by rw [one_mul]; exact hd'.le
  · intro x hx
    have hu' : u x = 0 := u₀ hx
    change f x + u x • d x = f x
    rw [hu', zero_smul, add_zero]

lemma zero_free_extension {X D E : Type} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < Module.finrank ℝ E)
    (K : Set X) (hk : IsCompact K) (f : X → E) (cf : ContinuousOn f K)
    (hf : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : X → E, Continuous g ∧ (∀ x, g x ≠ 0) ∧ EqOn g f K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let e := K.domRestrict q
  have ce : Continuous e := cq.comp continuous_subtype_val
  let v : C(K, E) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp cf⟩
  obtain ⟨F, hF⟩ := v.exists_extension' (ce.isClosedEmbedding
    (show Function.Injective e from fun _ _ h => Subtype.ext (iq h)))
  have he (x : X) (hx : x ∈ K) : F (q x) = f x := congrFun hF ⟨x,hx⟩
  obtain ⟨G, cG, nz, eG⟩ := avoid_zero hd _ (hk.image cq) F F.continuous (by
    rintro _ ⟨x, hx, rfl⟩
    rw [he x hx]
    exact hf x hx)
  exact ⟨G ∘ q, cG.comp cq, fun x => nz (q x),
    fun x hx => (eG (mem_image_of_mem q hx)).trans (he x hx)⟩

lemma sphere_extension {X D E : Type} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < Module.finrank ℝ E)
    (K : Set X) (hk : IsCompact K) (f : X → sphere (0 : E) 1) (cf : ContinuousOn f K) :
    ∃ g, Continuous g ∧ EqOn g f K := by
  have hu (x : X) : ‖(f x).val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using (f x).property
  obtain ⟨v, cv, nz, ev⟩ := zero_free_extension q cq iq hd K hk
    (fun x => (f x).val) (continuous_subtype_val.comp_continuousOn cf) (by
      intro x _ h
      have he := hu x
      rw [h, norm_zero] at he
      exact zero_ne_one he)
  have cn : Continuous (fun x => NormedSpace.normalize (v x)) :=
    (cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv
  have hmem (x : X) : NormedSpace.normalize (v x) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize (nz x)
  refine ⟨_, cn.subtype_mk hmem, ?_⟩
  intro x hx
  apply Subtype.ext
  change NormedSpace.normalize (v x) = (f x).val
  rw [ev hx]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (hu x)

lemma pull_extension {X Y Z E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TietzeExtension.{0,0} E] [ChartedSpace E Y]
    (e : Y ≃ₕ Z) (K : Set X) (hk : IsCompact K) (f : X → Y) (cf : ContinuousOn f K)
    (g : X → Z) (cg : Continuous g) (eg : EqOn g (e ∘ f) K) :
    ∃ v, Continuous v ∧ EqOn v f K := by
  obtain ⟨H⟩ := e.left_inv
  let A := ({0} : Set unitInterval) ×ˢ (univ : Set X)
  let B := (univ : Set unitInterval) ×ˢ K
  have ca : IsClosed A := isClosed_singleton.prod isClosed_univ
  have cb : IsClosed B := isClosed_univ.prod hk.isClosed
  let v := fun z : unitInterval × X => e.invFun (g z.2)
  let w := fun z : unitInterval × X => H (z.1, f z.2)
  have cv : Continuous v := e.invFun.continuous.comp (cg.comp continuous_snd)
  have cw : ContinuousOn w B := H.continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (cf.comp continuous_snd.continuousOn (fun _ h => h.2)))
  have vw : EqOn v w (A ∩ B) := by
    rintro ⟨t,x⟩ ⟨⟨ht,_⟩, _, hx⟩
    change t = 0 at ht
    change e.invFun (g x) = H (t, f x)
    rw [ht, H.apply_zero, eg hx]
    rfl
  obtain ⟨j, cj, ej₁, ej₂⟩ := paste_closed ca cb cv.continuousOn cw vw
  obtain ⟨u, h, _, hA, ch, eh⟩ := extend_near (E := E) _
    ((ca.union cb).isCompact) j cj
  obtain ⟨a,b,_,hb,ha',hb',hu⟩ := generalized_tube_lemma
    (isCompact_univ (X := unitInterval)) hk isOpen_interior (subset_union_right.trans hA)
  obtain ⟨p, ep₀, ep₁, hp⟩ := exists_continuous_zero_one_of_isClosed hb.isClosed_compl hk.isClosed
    (Set.disjoint_left.mpr fun _ hnot hx => hnot (hb' hx))
  let t := fun x => (⟨p x, hp x⟩ : unitInterval)
  let l := fun x => (t x, x)
  have cl : Continuous l := (p.continuous.subtype_mk hp).prodMk continuous_id
  have hl (x : X) : l x ∈ u := by
    by_cases hx : x ∈ b
    · exact interior_subset (hu ⟨ha' (mem_univ _), hx⟩)
    · have he : t x = 0 := Subtype.ext (ep₀ hx)
      exact interior_subset (hA (Or.inl ⟨he, mem_univ _⟩))
  refine ⟨h ∘ l, ch.comp_continuous cl hl, ?_⟩
  intro x hx
  have he : t x = 1 := Subtype.ext (ep₁ hx)
  have hm : l x ∈ B := ⟨mem_univ _, hx⟩
  refine (eh (Or.inr hm)).trans ((ej₂ hm).trans ?_)
  change H (t x, f x) = f x
  rw [he, H.apply_one]
  rfl

lemma avoid_point {X D E M : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < Module.finrank ℝ E)
    (p : M) (K : Set X) (hk : IsCompact K) (f : X → M)
    (cf : Continuous f) (hf : ∀ x ∈ K, f x ≠ p) :
    ∃ g : X → M, Continuous g ∧ (∀ x, g x ≠ p) ∧ EqOn g f K := by
  obtain ⟨χ, hχ, h₀⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart
      E p
  have hs : f ⁻¹' {p} ⊆ (f ⁻¹' range χ) ∩ Kᶜ := by
    intro x hx
    change f x = p at hx
    exact ⟨⟨0, h₀.trans hx.symm⟩, fun h => hf x h hx⟩
  obtain ⟨W, hw, hzw, hwc⟩ := normal_exists_closure_subset
    (isClosed_singleton.preimage cf)
    ((hχ.isOpen_range.preimage cf).inter hk.isClosed.isOpen_compl) hs
  let A := Wᶜ ∩ closure W
  let e := hχ.toOpenPartialHomeomorph χ
  have hmap : MapsTo f A e.target := by
    rw [show e.target = range χ from hχ.toOpenPartialHomeomorph_target χ]
    exact fun _ h => (hwc h.2).1
  have cr : ContinuousOn (e.symm ∘ f) A :=
    e.continuousOn_symm.comp cf.continuousOn hmap
  have nz (x : X) (hx : x ∈ A) : (e.symm ∘ f) x ≠ 0 := by
    intro he
    have eq : f x = p := (e.right_inv (hmap hx)).symm.trans ((congrArg χ he).trans h₀)
    exact hx.1 (hzw eq)
  have ca : IsCompact A := (hw.isClosed_compl.inter isClosed_closure).isCompact
  obtain ⟨v, cv, nv, ev⟩ := zero_free_extension q cq iq hd A ca _ cr nz
  have ee : EqOn f (χ ∘ v) A := by
    intro x hx
    exact (e.right_inv (hmap hx)).symm.trans (congrArg χ (ev hx).symm)
  obtain ⟨g, cg, eg₁, eg₂⟩ := paste_closed hw.isClosed_compl isClosed_closure
    cf.continuousOn (hχ.continuous.comp cv).continuousOn ee
  have hh : Wᶜ ∪ closure W = univ := eq_univ_of_forall fun x =>
    or_iff_not_imp_left.mpr fun hx => subset_closure (not_not.mp hx)
  rw [hh, continuousOn_univ] at cg
  refine ⟨g, cg, ?_, eg₁.mono ?_⟩
  · intro x he
    by_cases hx : x ∈ W
    · have hv : χ (v x) = χ 0 := (eg₂ (subset_closure hx)).symm.trans (he.trans h₀.symm)
      exact nv x (hχ.injective hv)
    · exact hx (hzw ((eg₁ hx).symm.trans he))
  · exact fun _ hx hxw => (hwc (subset_closure hxw)).2 hx

lemma extend_low {X D M : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (n : ℕ) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (q : X → D) (cq : Continuous q) (iq : Function.Injective q)
    (hd : Module.finrank ℝ D < n)
    (p : M) (K : Set X) (hk : IsCompact K) (f : X → ↥(({p} : Set M)ᶜ))
    (cf : ContinuousOn f K) :
    ∃ g, Continuous g ∧ EqOn g f K := by
  have : TietzeExtension.{0,0} (EuclideanSpace ℝ (Fin n)) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have : TietzeExtension.{0,0} (EuclideanSpace ℝ (Fin (n+1))) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin (n+1)) ℝ).toHomeomorph
  let j := fun x => (f x).val
  have cj : ContinuousOn j K := continuous_subtype_val.comp_continuousOn cf
  obtain ⟨v, cv, ev⟩ := sphere_extension q cq iq
    (E := EuclideanSpace ℝ (Fin (n+1))) (by rw [finrank_euclideanSpace_fin]; omega)
    K hk (e ∘ j) (e.continuous.comp_continuousOn cj)
  obtain ⟨w, cw, ew⟩ := pull_extension (E := EuclideanSpace ℝ (Fin n)) e K hk j cj v cv ev
  obtain ⟨g, cg, ng, eg⟩ := avoid_point q cq iq
    (E := EuclideanSpace ℝ (Fin n)) (by rwa [finrank_euclideanSpace_fin])
    p K hk w cw (fun x hx => by rw [ew hx]; exact (f x).property)
  have hg (x : X) : g x ∈ ({p} : Set M)ᶜ := ng x
  exact ⟨_, cg.subtype_mk hg, fun x hx => Subtype.ext ((eg hx).trans (ew hx))⟩

lemma extend_low_box {ι M : Type} [Fintype ι] (n : ℕ) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) (p : M)
    (a b : ι → ℝ) (hd : (Finset.univ.filter fun i => a i < b i).card < n)
    (K : Set (ι → ℝ)) (hk : IsClosed K) (hK : K ⊆ Icc a b)
    (f : (ι → ℝ) → ↥(({p} : Set M)ᶜ)) (cf : ContinuousOn f K) :
    ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f K := by
  classical
  let J := Finset.univ.filter fun i => a i < b i
  let q := fun x : Icc a b => fun i : J => x.val i.val
  have cq : Continuous q := continuous_pi fun i =>
    (continuous_apply i.val).comp continuous_subtype_val
  have iq : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    ext i
    by_cases hi : a i < b i
    · exact congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    · exact le_antisymm ((x.property.2 i).trans ((not_lt.mp hi).trans (y.property.1 i)))
        ((y.property.2 i).trans ((not_lt.mp hi).trans (x.property.1 i)))
  have hj : Module.finrank ℝ (J → ℝ) < n := by
    rw [Module.finrank_pi, Fintype.card_coe]
    exact hd
  let v : Icc a b → ι → ℝ := Subtype.val
  obtain ⟨r, cr, er⟩ := extend_low n e q cq iq hj p (v ⁻¹' K)
    (hk.preimage continuous_subtype_val).isCompact (f ∘ v)
    (cf.comp continuous_subtype_val.continuousOn (fun _ h => h))
  let g := Function.extend v r f
  have hg (x : Icc a b) : g (v x) = r x := Subtype.val_injective.extend_apply r f x
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr (cr.congr (fun x => (hg x).symm)), ?_⟩
  intro x hx
  exact (hg ⟨x, hK hx⟩).trans (er (show (⟨x,hK hx⟩ : Icc a b) ∈ v ⁻¹' K from hx))

lemma extend_manifold (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (p : M) [Nonempty ↥(({p} : Set M)ᶜ)]
    (top : ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
      ∀ f : (Fin n → ℝ) → ↥(({p} : Set M)ᶜ),
      let B := Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i}
      ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B)
    (A : Set M) (ha : IsClosed A) (f : M → ↥(({p} : Set M)ᶜ)) (cf : ContinuousOn f A) :
    ∃ g, Continuous g ∧ EqOn g f A := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let U : TopologicalSpace.Opens M := ⟨({p} : Set M)ᶜ, isClosed_singleton.isOpen_compl⟩
  have : TietzeExtension.{0,0} E :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have full : ∀ a b : Fin n → ℝ, a ≤ b → ∀ v : (Fin n → ℝ) → U,
      let B := Icc a b ∩ {x | ∃ i, a i < b i ∧ (x i = a i ∨ x i = b i)}
      ContinuousOn v B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g v B := by
    intro a b _ v
    dsimp only
    by_cases h : ∀ i, a i < b i
    · simpa only [h, true_and] using! top a b h v
    · have hd : (Finset.univ.filter fun i => a i < b i).card < n := by
        apply lt_of_lt_of_eq _ (show (Finset.univ : Finset (Fin n)).card = n by simp)
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun he => h fun i => ?_⟩
        exact (Finset.mem_filter.mp (he (Finset.mem_univ i))).2
      intro cv
      exact extend_low_box n e p a b hd _ (isClosed_Icc.inter (coord_closed a b))
        inter_subset_left v cv
  have charts : ∀ x : M, ∃ u ∈ 𝓝 x, ∃ q : M → (Fin n → ℝ), ContinuousOn q u ∧ InjOn q u := by
    intro x
    let c := chartAt E x
    let L := EuclideanSpace.equiv (Fin n) ℝ
    exact ⟨c.source, c.open_source.mem_nhds (mem_chart_source _ x), L ∘ c,
      L.continuous.comp_continuousOn c.continuousOn,
      fun _ ha' _ hb' h => c.injOn ha' hb' (L.injective h)⟩
  obtain ⟨g, cg, hg⟩ := cover_patches (fill_compact (E := E) full) charts
    univ isCompact_univ A ha f cf
  rw [union_univ, continuousOn_univ] at cg
  exact ⟨g, cg, hg⟩

lemma cone_fill {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [ProperSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : ContinuousOn f (sphere 0 1))
    (hnull : ∀ v : C(sphere (0 : E) 1,Y), v.Nullhomotopic) :
    ∃ g, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  classical
  let S := sphere (0 : E) 1
  let D := closedBall (0 : E) 1
  let v : C(S,Y) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨y, hy⟩ := hnull v
  obtain ⟨H⟩ := hy.symm
  have hu (x : S) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hn (t : unitInterval) (x : S) : ‖t.val • x.val‖ = t.val := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1, hu, mul_one]
  let q : C(unitInterval × S, D) :=
    ⟨fun z => ⟨z.1.val • z.2.val, mem_closedBall_zero_iff.mpr
      ((hn _ _).trans_le z.1.property.2)⟩, by fun_prop⟩
  have sur : Function.Surjective q := by
    intro z
    by_cases hz : z.val = 0
    · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
      refine ⟨(0,⟨x,hx⟩), Subtype.ext ?_⟩
      change (0 : ℝ) • x = z.val
      rw [zero_smul,hz]
    · exact ⟨(⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩,
        ⟨NormedSpace.normalize z.val, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩),
        Subtype.ext (NormedSpace.norm_smul_normalize _)⟩
  have hq : IsQuotientMap q := .of_surjective_continuous sur q.continuous
  have factors : Function.FactorsThrough H.toContinuousMap q := by
    rintro ⟨t,x⟩ ⟨s,z⟩ h
    have e : t.val • x.val = s.val • z.val := congrArg Subtype.val h
    have e' := congrArg norm e
    rw [hn, hn] at e'
    have eq : t = s := Subtype.ext e'
    subst s
    by_cases ht : t.val = 0
    · have he : t = 0 := Subtype.ext ht
      change H (t,x) = H (t,z)
      rw [he, H.apply_zero, H.apply_zero]
      rfl
    · have hz : x = z := Subtype.ext ((smul_right_inj ht).mp e)
      rw [hz]
  let w := hq.lift H.toContinuousMap factors
  let g := Function.extend (Subtype.val : D → E) w f
  have hg (x : D) : g x.val = w x := Subtype.val_injective.extend_apply w f x
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr
    (w.continuous.congr (fun x => (hg x).symm)), ?_⟩
  intro x hx
  let z : S := ⟨x,hx⟩
  have he : g (q (1,z)).val = f x := (hg _).trans
    ((DFunLike.congr_fun (hq.lift_comp H.toContinuousMap factors) (1,z)).trans (H.apply_one z))
  change g ((1 : ℝ) • x) = f x at he
  rwa [one_smul] at he

lemma coordinate_frontier {ι : Type} [Fintype ι] (a b : ι → ℝ) (h : ∀ i, a i < b i) :
    (interior (Icc a b)).Nonempty ∧
      frontier (Icc a b) = Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i} := by
  have hi : interior (Icc a b) = {x | ∀ i, a i < x i ∧ x i < b i} := by
    rw [← pi_univ_Icc, interior_pi_set (finite_univ)]
    ext; simp [mem_pi, interior_Icc]
  constructor
  · rw [hi]
    exact ⟨fun i => (a i + b i)/2, fun i => by dsimp; constructor <;> linarith [h i]⟩
  · rw [← closure_sdiff_interior, isClosed_Icc.closure_eq, hi]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨hx, ?_⟩
      by_contra! hh
      exact hx' (fun i => ⟨lt_of_le_of_ne (hx.1 i) (hh i).1.symm, lt_of_le_of_ne (hx.2 i) (hh i).2⟩)
    · rintro ⟨hx, i, he⟩
      exact ⟨hx, fun hh => he.elim (ne_of_gt (hh i).1) (ne_of_lt (hh i).2)⟩

lemma box_sphere (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    ∃ L : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n),
      L '' Icc a b = closedBall 0 1 ∧
      L '' (Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i}) = sphere 0 1 := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let h := e.toHomeomorph
  obtain ⟨hi, hf⟩ := coordinate_frontier a b hab
  have hc : Convex ℝ (h '' Icc a b) := (convex_Icc a b).linear_image e.toLinearEquiv.toLinearMap
  have hn : (interior (h '' Icc a b)).Nonempty := by
    rw [← h.image_interior]
    exact hi.image _
  have hk := (isCompact_Icc (a := a) (b := b)).image h.continuous
  obtain ⟨v, _, h₁, h₂⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hk.isBounded
  refine ⟨h.trans v, ?_, ?_⟩
  · rw [hk.isClosed.closure_eq] at h₁
    exact (image_image v h _).symm.trans h₁
  · rw [← hf]
    exact (image_image v h _).symm.trans (by rw [h.image_frontier]; exact h₂)

lemma top_fill (n : ℕ) [NeZero n] {Y : Type} [TopologicalSpace Y]
    (hnull : ∀ v : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,Y), v.Nullhomotopic)
    (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) (f : (Fin n → ℝ) → Y) :
    let B := Icc a b ∩ {x | ∃ i, x i = a i ∨ x i = b i}
    ContinuousOn f B → ∃ g, ContinuousOn g (Icc a b) ∧ EqOn g f B := by
  intro B cf
  obtain ⟨L, hd, hs⟩ := box_sphere n a b hab
  have hm : MapsTo L.symm (sphere 0 1) B := by
    rw [← hs]
    rintro _ ⟨x, hx, rfl⟩
    rwa [L.symm_apply_apply]
  obtain ⟨g, cg, eg⟩ := cone_fill (f ∘ L.symm)
    (cf.comp L.symm.continuous.continuousOn hm) hnull
  refine ⟨g ∘ L, cg.comp L.continuous.continuousOn ?_, ?_⟩
  · intro x hx
    rw [← hd]
    exact mem_image_of_mem L hx
  · intro x hx
    have h : L x ∈ sphere 0 1 := by rw [← hs]; exact mem_image_of_mem L hx
    exact (eg h).trans (congrArg f (L.symm_apply_apply x))

lemma small_regular_value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : ContDiff ℝ 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z : E, ‖z‖ < ε ∧ ∀ x, f x = z → (fderiv ℝ f x).det ≠ 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let S := {x | (fderiv ℝ f x).det = 0}
  have hμ : (Measure.addHaar : Measure E) (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (f' := fderiv ℝ f)
      (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ h => h)
  have hball : ¬ball (0 : E) ε ⊆ f '' S := by
    intro h
    exact (IsOpen.measure_pos Measure.addHaar isOpen_ball
      (nonempty_ball.mpr hε)).ne' (measure_mono_null h hμ)
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hball
  rw [mem_ball, dist_zero_right] at hz
  exact ⟨z, hz, fun x he hn => hz' ⟨x, hn, he⟩⟩

lemma finite_regular_fiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : ContDiff ℝ 1 f)
    (z : E) (hz : ∀ x, f x = z → (fderiv ℝ f x).det ≠ 0)
    (K : Set E) (hk : IsCompact K) :
    (K ∩ f ⁻¹' {z}).Finite := by
  have hc := hk.inter_right ((isClosed_singleton (x := z)).preimage hf.continuous)
  refine hc.induction_on (p := fun s => s.Finite) finite_empty
    (fun _ _ h hfin => hfin.subset h) (fun _ _ => Set.Finite.union) ?_
  intro x hx
  let L := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero (hz x hx.2)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (L : E →L[ℝ] E) x := hf.hasStrictFDerivAt one_ne_zero
  let e := hs.toOpenPartialHomeomorph f
  refine ⟨_, inter_mem_nhdsWithin _ (e.open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source), Set.Subsingleton.finite ?_⟩
  intro a ha b hb
  exact e.injOn ha.2 hb.2 ((show f a = z from ha.1.2).trans (show f b = z from hb.1.2).symm)

lemma approximate_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → E, Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      ∀ K : Set E, IsCompact K → (K ∩ g ⁻¹' {0}).Finite := by
  obtain ⟨v, hv, hv', _⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => ε/2)
    continuous_const (fun _ => half_pos hε)
  obtain ⟨z, hz, hr⟩ := small_regular_value v hv _ (half_pos hε)
  refine ⟨fun x => v x - z, hv.continuous.sub continuous_const, ?_, ?_⟩
  · intro x
    have hh := hv' x
    rw [dist_eq_norm] at hh
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · intro K hk
    apply (finite_regular_fiber v hv z hr K hk).subset
    exact fun _ h => ⟨h.1, sub_eq_zero.mp h.2⟩

lemma shrink_set {M : Type} [TopologicalSpace M] [NormalSpace M]
    {A B : Set M} (ha : IsClosed A) (hb : IsOpen B) (hab : A ⊆ B) :
    ∃ C, IsClosed C ∧ A ⊆ interior C ∧ C ⊆ B := by
  obtain ⟨u, hu, h₁, h₂⟩ := normal_exists_closure_subset ha hb hab
  exact ⟨closure u, isClosed_closure, h₁.trans (interior_maximal subset_closure hu), h₂⟩

lemma modify_chart {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (D : Set M) (hd : IsClosed D) (hdχ : D ⊆ range χ)
    (f : M → E) (cf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → E, Continuous g ∧ (∀ x ∈ D, ‖g x - f x‖ < ε) ∧
      (D ∩ g ⁻¹' {0}).Finite := by
  let e := hχ.toOpenPartialHomeomorph χ
  have ce : ContinuousOn e.symm D :=
    e.continuousOn_symm.mono (by rw [show e.target = range χ from
      hχ.toOpenPartialHomeomorph_target χ]; exact hdχ)
  let u : C(D,E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp ce⟩
  obtain ⟨v, hv⟩ := u.exists_restrict_eq hd
  have ev (x : M) (hx : x ∈ D) : χ (v x) = x := by
    have ht : v x = e.symm x := DFunLike.congr_fun hv ⟨x,hx⟩
    rw [ht]
    exact hχ.toOpenPartialHomeomorph_right_inv χ (hdχ hx)
  obtain ⟨w, cw, hw, fw⟩ := approximate_finite (f ∘ χ) (cf.comp hχ.continuous) ε hε
  refine ⟨w ∘ v, cw.comp v.continuous, ?_, ?_⟩
  · intro x hx
    have h := hw (v x)
    simpa only [Function.comp_apply, ev x hx] using h
  · have fin := fw _ (hd.isCompact.image v.continuous)
    apply Set.Finite.of_finite_image (f := v)
    · exact fin.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨mem_image_of_mem _ hx.1, hx.2⟩)
    · intro x hx y hy h
      exact (ev x hx.1).symm.trans ((congrArg χ h).trans (ev y hy.1))

lemma chart_blend {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ) (D : Set M) (hd : IsClosed D) (hdχ : D ⊆ range χ)
    (P N : Set M) (hp : IsClosed P) (hn : IsClosed N) (hnD : N ⊆ interior D)
    (hpn : Disjoint P N) (f : M → E) (cf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : M → E, Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧ EqOn g f P ∧
      (N ∩ g ⁻¹' {0}).Finite := by
  have he : Disjoint (P ∪ (interior D)ᶜ) N := by
    refine Set.disjoint_left.mpr ?_
    rintro x (h | h) hx
    · exact Set.disjoint_left.mp hpn h hx
    · exact h (hnD hx)
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed
    (hp.union isOpen_interior.isClosed_compl) hn he
  obtain ⟨v, cv, hv, fv⟩ := modify_chart χ hχ D hd hdχ f cf ε hε
  let g := fun x => f x + u x • (v x - f x)
  have eg (x : M) (hx : x ∈ P ∪ (interior D)ᶜ) : g x = f x := by
    have hz : u x = 0 := hu₀ hx
    simp only [g, hz, zero_smul, add_zero]
  refine ⟨g, cf.add (u.continuous.smul (cv.sub cf)), ?_, fun _ h => eg _ (.inl h), ?_⟩
  · intro x
    by_cases hx : x ∈ interior D
    · rw [show g x - f x = u x • (v x - f x) by unfold g; abel, norm_smul,
        Real.norm_of_nonneg (hu x).1]
      exact ((mul_le_mul_of_nonneg_right (hu x).2 (norm_nonneg _)).trans_eq
        (one_mul _)).trans_lt (hv x (interior_subset hx))
    · rw [eg x (.inr hx), sub_self, norm_zero]
      exact hε
  · apply fv.subset
    intro x hx
    have hu' : u x = 1 := hu₁ hx.1
    have h : g x = 0 := hx.2
    have he' : g x = v x := by unfold g; rw [hu', one_smul]; abel
    exact ⟨interior_subset (hnD hx.1), he'.symm.trans h⟩

lemma extend_good_region {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (C D : Set M) (hc : IsClosed C) (hd : IsClosed D) (hcd : C ⊆ interior D) (hdχ : D ⊆ range χ)
    (B U : Set M) (hb : IsClosed B) (hu : IsOpen U) (hbu : B ⊆ U)
    (f : M → E) (cf : Continuous f) (fin : (U ∩ f ⁻¹' {0}).Finite)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : M → E) (V : Set M), Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      IsOpen V ∧ B ∪ C ⊆ V ∧ (V ∩ g ⁻¹' {0}).Finite := by
  let Z := (U ∩ f ⁻¹' {0}) \ B
  have hZ : IsClosed Z := (fin.subset (show Z ⊆ U ∩ f ⁻¹' {0} from sdiff_subset)).isClosed
  obtain ⟨L, hl, hbl, hlu⟩ := shrink_set hb (hu.inter hZ.isOpen_compl)
    (show B ⊆ U ∩ Zᶜ from fun _ h => ⟨hbu h, fun hz => hz.2 h⟩)
  obtain ⟨P, hp, hbp, hpl⟩ := shrink_set hb isOpen_interior hbl
  obtain ⟨N, hn, hcn, hnd⟩ := shrink_set (hc.inter isOpen_interior.isClosed_compl)
    (isOpen_interior.inter hp.isOpen_compl)
    (show C ∩ (interior L)ᶜ ⊆ interior D ∩ Pᶜ from
      fun _ h => ⟨hcd h.1, fun hx => h.2 (hpl hx)⟩)
  have hpn : Disjoint P N := Set.disjoint_left.mpr fun _ hx hy => (hnd hy).2 hx
  let T := L ∩ (interior P)ᶜ
  have h0 : (0 : E) ∉ f '' T := by
    rintro ⟨x, hx, hz⟩
    have hv := hlu hx.1
    exact hv.2 ⟨⟨hv.1, hz⟩, fun h => hx.2 (hbp h)⟩
  have ht : IsCompact T := (hl.inter isOpen_interior.isClosed_compl).isCompact
  obtain ⟨δ, hδ, hsep⟩ := Metric.mem_nhds_iff.mp
    ((ht.image cf).isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨g, cg, hg, eg, fg⟩ := chart_blend χ hχ D hd hdχ P N hp hn
    (hnd.trans inter_subset_left) hpn f cf (min ε δ) (lt_min hε hδ)
  let V := interior P ∪ interior N ∪ (g ⁻¹' {0})ᶜ
  refine ⟨g, V, cg, fun x => (hg x).trans_le (min_le_left _ _),
    (isOpen_interior.union isOpen_interior).union (isClosed_singleton.preimage cg).isOpen_compl,
    ?_, ?_⟩
  · rintro x (h | h)
    · exact Or.inl (Or.inl (hbp h))
    by_cases hx : x ∈ interior P
    · exact Or.inl (Or.inl hx)
    by_cases hx' : x ∈ interior L
    · right
      intro hz
      change g x = 0 at hz
      have hd' := (hg x).trans_le (min_le_right _ _)
      rw [hz, zero_sub, norm_neg] at hd'
      exact hsep (show f x ∈ ball 0 δ by rw [mem_ball, dist_zero_right]; exact hd')
        ⟨x, ⟨interior_subset hx', hx⟩, rfl⟩
    · exact Or.inl (Or.inr (hcn ⟨h, hx'⟩))
  · apply (fin.union fg).subset
    rintro x ⟨((hx | hx) | hx), hz⟩
    · have hxp := interior_subset hx
      exact Or.inl ⟨(hlu (interior_subset (hpl hxp))).1, (eg hxp).symm.trans hz⟩
    · exact Or.inr ⟨interior_subset hx, hz⟩
    · exact (hx hz).elim

lemma finite_approximation {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TietzeExtension.{0,0} E]
    [ChartedSpace E M] (f₀ : M → E) (cf₀ : Continuous f₀) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ g : M → E, Continuous g ∧ (∀ x, ‖g x - f₀ x‖ < ε₀) ∧ (g ⁻¹' {0}).Finite := by
  let P := fun s : Set M => ∀ B U : Set M, IsClosed B → IsOpen U → B ⊆ U →
    ∀ f : M → E, Continuous f → (U ∩ f ⁻¹' {0}).Finite → ∀ ε : ℝ, 0 < ε →
    ∃ (g : M → E) (V : Set M), Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      IsOpen V ∧ B ∪ closure s ⊆ V ∧ (V ∩ g ⁻¹' {0}).Finite
  have all : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · intro B U _ hu hB f cf fin ε hε
      exact ⟨f, U, cf, by intro x; simpa using hε, hu, by simpa using hB, fin⟩
    · intro s t h ht B U hb hu hbu f cf fin ε hε
      obtain ⟨g, V, cg, hg, hv, hV, fg⟩ := ht B U hb hu hbu f cf fin ε hε
      exact ⟨g, V, cg, hg, hv, (union_subset_union_right _ (closure_mono h)).trans hV, fg⟩
    · intro s t hs ht B U hb hu hbu f cf fin ε hε
      obtain ⟨g, V, cg, hg, hv, hV, fg⟩ := hs B U hb hu hbu f cf fin _ (half_pos hε)
      obtain ⟨w, W, cw, hw, ho, hW, fw⟩ := ht _ V (hb.union isClosed_closure) hv hV
        g cg fg _ (half_pos hε)
      refine ⟨w, W, cw, ?_, ho, ?_, fw⟩
      · intro x
        exact (norm_sub_le_norm_sub_add_norm_sub (w x) (g x) (f x)).trans_lt
          (by linarith [hg x, hw x])
      · rw [closure_union, ← union_assoc]
        exact hW
    · intro x _
      obtain ⟨χ, hχ, h₀⟩ :=
        OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E x
      obtain ⟨D, hd, hxd, hdχ⟩ := shrink_set (isClosed_singleton (x := x)) hχ.isOpen_range
        (singleton_subset_iff.mpr ⟨0, h₀⟩)
      obtain ⟨C, hc, hxc, hcd⟩ := shrink_set isClosed_singleton isOpen_interior hxd
      refine ⟨C, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
        (hxc (mem_singleton x))), ?_⟩
      intro B U hb hu hbu f cf fin ε hε
      rw [hc.closure_eq]
      exact extend_good_region χ hχ C D hc hd hcd hdχ B U hb hu hbu f cf fin ε hε
  obtain ⟨g, V, cg, hg, _, hV, fg⟩ := all ∅ ∅ isClosed_empty isOpen_empty Subset.rfl
    f₀ cf₀ (by simp) ε₀ hε₀
  have hv : V = univ := eq_univ_of_forall fun x => hV (.inr (subset_closure (mem_univ x)))
  exact ⟨g, cg, hg, by simpa [hv] using fg⟩

lemma shift_spherical {M E : Type} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(M, sphere (0 : E) 1)) (d : M → E) (cd : Continuous d)
    (hd : ∀ x, ‖d x‖ < 1) :
    ∃ g : C(M, sphere (0 : E) 1), f.Homotopic g ∧
      ∀ x, (g x).val = NormedSpace.normalize ((f x).val + d x) := by
  let v := fun p : unitInterval × M => (f p.2).val + p.1.val • d p.2
  have cv : Continuous v :=
    (continuous_subtype_val.comp (f.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (cd.comp continuous_snd))
  have hu (x : M) : ‖(f x).val‖ = 1 := mem_sphere_zero_iff_norm.mp (f x).property
  have nz (p : unitInterval × M) : v p ≠ 0 := by
    intro he
    have h : (f p.2).val = -(p.1.val • d p.2) := eq_neg_of_add_eq_zero_left he
    have small : ‖(f p.2).val‖ < 1 := by
      rw [h, norm_neg, norm_smul, Real.norm_of_nonneg p.1.property.1]
      exact ((mul_le_mul_of_nonneg_right p.1.property.2 (norm_nonneg _)).trans_eq
        (one_mul _)).trans_lt (hd p.2)
    exact (ne_of_lt small) (hu p.2)
  have cn : Continuous (fun p => NormedSpace.normalize (v p)) :=
    (cv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (nz p))).smul cv
  let h := fun p => (⟨NormedSpace.normalize (v p),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (nz p))⟩ : sphere (0 : E) 1)
  have ch : Continuous h := cn.subtype_mk _
  let g : C(M, sphere (0 : E) 1) :=
    ⟨fun x => h (1,x), ch.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ⟨⟨⟨h, ch⟩, ?_, fun _ => rfl⟩⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change NormedSpace.normalize ((f x).val + (0 : ℝ) • d x) = (f x).val
    rw [zero_smul, add_zero, NormedSpace.normalize_eq_self_of_norm_eq_one (hu x)]
  · intro x
    change NormedSpace.normalize ((f x).val + (1 : ℝ) • d x) = _
    rw [one_smul]

lemma finite_pole (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : C(M, sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    ∃ (g : C(M, sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
      (p : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      f.Homotopic g ∧ (g ⁻¹' {p}).Finite := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin (n+1))
  have : TietzeExtension.{0,0} E :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  let pad : E → F := fun x => WithLp.toLp 2
    (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 (fun i => x i))
  have pad_tail (x : E) (i : Fin n) : pad x i.succ = x i :=
    Fin.cons_succ (α := fun _ : Fin (n+1) => ℝ) 0 (fun i => x i) i
  have cp : Continuous pad := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
    apply continuous_pi
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cons_zero]
      exact continuous_const
    · simp only [Fin.cons_succ]
      exact (EuclideanSpace.proj i).continuous
  have hp : pad 0 = 0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.cons_zero (α := fun _ : Fin (n+1) => ℝ) 0 (fun j => (0 : E) j)
    · exact pad_tail 0 j
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp (cp.continuousAt (x := 0)) 1 zero_lt_one
  let tail := fun x : M => (WithLp.toLp 2 (fun i : Fin n => (f x).val i.succ) : E)
  have ct : Continuous tail := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    exact continuous_pi fun i => (EuclideanSpace.proj i.succ).continuous.comp
      (continuous_subtype_val.comp f.continuous)
  obtain ⟨u, cu, hu, hfin⟩ := finite_approximation tail ct ε hε
  let d := fun x => pad (u x - tail x)
  have hd (x : M) : ‖d x‖ < 1 := by
    have hv := he (show dist (u x - tail x) 0 < ε by rw [dist_zero_right]; exact hu x)
    simpa only [hp, dist_zero_right] using hv
  obtain ⟨g, hg, eg⟩ := shift_spherical f d (cp.comp (cu.sub ct)) hd
  let p : sphere (0 : F) 1 := ⟨EuclideanSpace.single (0 : Fin (n+1)) (1 : ℝ), by simp [F]⟩
  refine ⟨g, p, hg, hfin.subset ?_⟩
  intro x hx
  change g x = p at hx
  change u x = 0
  have heq := eg x
  rw [hx] at heq
  have mul := NormedSpace.norm_smul_normalize ((f x).val + d x)
  rw [← heq] at mul
  ext i
  have hh := congrArg (fun y : F => y i.succ) mul
  have hp₀ : p.val i.succ = 0 := by simp [p]
  change ‖(f x).val + d x‖ * p.val i.succ = (f x).val i.succ + pad (u x - tail x) i.succ at hh
  rw [hp₀, mul_zero, pad_tail] at hh
  change 0 = (f x).val i.succ + (u x i - (f x).val i.succ) at hh
  change u x i = 0
  linarith

lemma sphere_connected {n : ℕ} (hn : 5 ≤ n) {M : Type} [TopologicalSpace M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) : ConnectedSpace M := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n+1))) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr _ zero_le_one)
  have pc : PathConnectedSpace M := by
    rw [pathConnectedSpace_iff]
    obtain ⟨H⟩ := e.left_inv
    have h (x : M) : Joined (e.invFun (e x)) x := ⟨H.evalAt x⟩
    refine ⟨⟨e.invFun (Classical.arbitrary _)⟩, fun x y => ?_⟩
    exact (h x).symm.trans (((PathConnectedSpace.joined (e x) (e y)).map
      e.invFun.continuous).trans (h y))
  infer_instance

lemma dense_away {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [TopologicalSpace M] [ChartedSpace E M] {S : Set M} (hs : S.Finite) : Dense Sᶜ := by
  intro x
  obtain ⟨χ, hχ, h₀⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E x
  have hd : Dense (χ ⁻¹' S)ᶜ := (hs.preimage hχ.injective.injOn).countable.dense_compl ℝ
  have hm : χ '' (χ ⁻¹' S)ᶜ ⊆ Sᶜ := by rintro _ ⟨y, hy, rfl⟩; exact hy
  exact closure_mono hm (image_closure_subset_closure_image hχ.continuous ⟨0, hd 0, h₀⟩)

lemma finite_complement_connected {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [PreconnectedSpace M]
    (hr : 1 < Module.rank ℝ E) {S : Set M} (hs : S.Finite) : IsPreconnected Sᶜ := by
  have hd := dense_away (E := E) hs
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdisj
  let U := Sᶜ ∩ u
  let V := Sᶜ ∩ v
  have ou : IsOpen U := hs.isClosed.isOpen_compl.inter hu
  have ov : IsOpen V := hs.isClosed.isOpen_compl.inter hv
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ Sᶜ ∩ (u ∩ v) := ⟨hx.1, hx.2, hy.2⟩
    rw [hdisj] at hx'
    exact hx'
  have cov : Sᶜ ⊆ U ∪ V := by
    intro x hx
    exact (huv hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  have op : IsOpen (closure U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨χ, hχ, h₀⟩ :=
      OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart E x
    have xr : x ∈ range χ := ⟨0,h₀⟩
    have he : IsPreconnected (range χ ∩ Sᶜ) := by
      have hp := (hs.preimage hχ.injective.injOn).countable.isPathConnected_compl_of_one_lt_rank hr
      have eq : χ '' (χ ⁻¹' S)ᶜ = range χ ∩ Sᶜ := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, rfl⟩,hy⟩
        · rintro ⟨⟨y,rfl⟩,hy⟩
          exact ⟨y,hy,rfl⟩
      rw [← eq]
      exact hp.isConnected.isPreconnected.image _ hχ.continuous.continuousOn
    have hn : range χ ∩ Sᶜ ⊆ U := by
      rcases he.subset_or_subset ou ov dis (inter_subset_right.trans cov) with h | h
      · exact h
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx _ hχ.isOpen_range xr
      exact (Set.disjoint_left.mp dis hy' (h ⟨hy,hy'.1⟩)).elim
    have hc : range χ ⊆ closure U :=
      (hd.open_subset_closure_inter hχ.isOpen_range).trans (closure_mono (by
        exact hn))
    exact Filter.mem_of_superset (hχ.isOpen_range.mem_nhds xr) hc
  rcases isClopen_iff.mp (show IsClopen (closure U) from ⟨isClosed_closure, op⟩) with h | h
  · right
    intro x hx
    rcases cov hx with hu' | hv'
    · have h' := subset_closure hu'
      rw [h] at h'
      exact h'.elim
    · exact hv'.2
  · left
    intro x hx
    rcases cov hx with hu' | hv'
    · exact hu'.2
    have hc : x ∈ closure U := by rw [h]; exact mem_univ _
    obtain ⟨_, h₁, h₂⟩ := mem_closure_iff.mp hc _ ov hv'
    exact (Set.disjoint_left.mp dis h₂ h₁).elim

lemma translate_in_chart {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (χ : E → M) (hχ : IsOpenEmbedding χ)
    (a b : E) (ha : a ∈ ball 0 (1/4)) (hb : b ∈ ball 0 (1/4)) :
    ∃ g : C(M,M), (ContinuousMap.id M).Homotopic g ∧
      (∀ z, g z = χ b → z = χ a) ∧ ∀ z, g z = z ∨ g z ∈ range χ := by
  let A := χ '' closedBall 0 1
  let C := χ '' closedBall 0 2
  let U := χ '' ball 0 2
  have ca : IsClosed A := ((isCompact_closedBall _ _).image hχ.continuous).isClosed
  have cc : IsClosed C := ((isCompact_closedBall _ _).image hχ.continuous).isClosed
  have ou : IsOpen U := hχ.isOpenMap _ isOpen_ball
  have auc : U ⊆ C := image_mono ball_subset_closedBall
  have au : A ⊆ U := image_mono (closedBall_subset_ball (by norm_num))
  obtain ⟨u, u₀, u₁, hu⟩ := exists_continuous_zero_one_of_isClosed ou.isClosed_compl ca
    (Set.disjoint_left.mpr fun _ hx hy => hx (au hy))
  let e := hχ.toOpenPartialHomeomorph χ
  have hct : C ⊆ e.target := by
    rw [show e.target = range χ from hχ.toOpenPartialHomeomorph_target χ]
    exact image_subset_range _ _
  let p := fun z : unitInterval × M => z.2
  let t := fun z : unitInterval × M => z.1.val
  have cp : Continuous p := continuous_snd
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  let w := fun z => χ (e.symm (p z) + (t z * u (p z)) • (b - a))
  have cw : ContinuousOn w (p ⁻¹' C) := by
    refine hχ.continuous.comp_continuousOn (ContinuousOn.add ?_ ?_)
    · exact e.continuousOn_symm.comp cp.continuousOn (fun _ h => hct h)
    · exact ((ct.mul (u.continuous.comp cp)).smul continuous_const).continuousOn
  have wp : EqOn w p ((p ⁻¹' C) ∩ (p ⁻¹' Uᶜ)) := by
    intro z hz
    have h : u (p z) = 0 := u₀ hz.2
    unfold w
    rw [h, mul_zero, zero_smul, add_zero]
    exact e.right_inv (hct hz.1)
  obtain ⟨H, ch, hw, hp⟩ := paste_closed (cc.preimage cp) (ou.isClosed_compl.preimage cp)
    cw cp.continuousOn wp
  have he : (p ⁻¹' C) ∪ (p ⁻¹' Uᶜ) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : p z ∈ U
    · exact Or.inl (auc h)
    · exact Or.inr h
  rw [he, continuousOn_univ] at ch
  let g : C(M,M) := ⟨fun x => H (1,x), ch.comp (continuous_const.prodMk continuous_id)⟩
  have h₀ (x : M) : H (0,x) = x := by
    by_cases hx : x ∈ U
    · rw [hw (show (0,x) ∈ p ⁻¹' C from auc hx)]
      change χ (e.symm x + ((0 : ℝ) * u x) • (b-a)) = x
      rw [zero_mul, zero_smul, add_zero]
      exact e.right_inv (hct (auc hx))
    · exact hp (show (0,x) ∈ p ⁻¹' Uᶜ from hx)
  have h₁ (x : M) (hx : x ∈ U) : g x = χ (e.symm x + u x • (b-a)) := by
    change H (1,x) = _
    rw [hw (show (1,x) ∈ p ⁻¹' C from auc hx)]
    change χ (e.symm x + ((1 : ℝ) * u x) • (b-a)) = _
    rw [one_mul]
  refine ⟨g, ⟨⟨⟨H,ch⟩, h₀, fun _ => rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    have hxu : x ∈ U := by
      by_contra hn
      have hfixed : g x = x := hp (show (1,x) ∈ p ⁻¹' Uᶜ from hn)
      exact hn ⟨b, ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 2) hb, hx.symm.trans hfixed⟩
    have hit := hχ.injective ((h₁ x hxu).symm.trans hx)
    have back : χ (e.symm x) = x := e.right_inv (hct (auc hxu))
    have bound : ‖e.symm x‖ ≤ 1 := by
      have hba : ‖b - a‖ < 1/2 := by
        rw [mem_ball, dist_zero_right] at ha hb
        exact (norm_sub_le _ _).trans_lt (by linarith)
      have normu : ‖u x • (b-a)‖ ≤ ‖b-a‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hu x).1]
        exact (mul_le_mul_of_nonneg_right (hu x).2 (norm_nonneg _)).trans_eq (one_mul _)
      rw [mem_ball, dist_zero_right] at hb
      rw [show e.symm x = b - u x • (b-a) from eq_sub_of_add_eq hit]
      exact (norm_sub_le _ _).trans (by linarith)
    have hxA : x ∈ A := ⟨e.symm x, mem_closedBall_zero_iff.mpr bound, back⟩
    rw [show u x = 1 from u₁ hxA, one_smul] at hit
    have hh : e.symm x = a := by
      rw [eq_sub_of_add_eq hit]
      abel
    exact back.symm.trans (congrArg χ hh)
  · intro x
    by_cases hx : x ∈ U
    · exact Or.inr ⟨_, (h₁ x hx).symm⟩
    · exact Or.inl (hp (show (1,x) ∈ p ⁻¹' Uᶜ from hx))

lemma chart_off_set {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {S : Set M} (hs : IsClosed S) {x : M} (hx : x ∉ S) :
    ∃ χ : E → M, IsOpenEmbedding χ ∧ χ 0 = x ∧ range χ ⊆ Sᶜ := by
  let U : TopologicalSpace.Opens M := ⟨Sᶜ, hs.isOpen_compl⟩
  obtain ⟨v, hv, h₀⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart
      E (⟨x,hx⟩ : U)
  exact ⟨Subtype.val ∘ v, U.isOpenEmbedding'.comp hv, congrArg Subtype.val h₀,
    by rintro _ ⟨y,rfl⟩; exact (v y).property⟩

lemma push_another {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Nontrivial E] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [PreconnectedSpace M] (hr : 1 < Module.rank ℝ E)
    (K : Set M) (S : Set M) (hs : S.Finite)
    (seed : ∃ y ∈ Sᶜ, ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧
      ∀ z ∈ K, f z ∉ S ∧ f z ≠ y)
    (x : M) (hx : x ∉ S) :
    ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧ ∀ z ∈ K, f z ∉ S ∧ f z ≠ x := by
  let P := fun y => ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧
    ∀ z ∈ K, f z ∉ S ∧ f z ≠ y
  let A := {y | y ∉ S ∧ P y}
  let B := {y | y ∉ S ∧ ¬ P y}
  have localMove (y : M) (hy : y ∉ S) :
      ∃ U ∈ 𝓝 y, U ⊆ Sᶜ ∧ ∀ v ∈ U, ∀ w ∈ U, P v → P w := by
    obtain ⟨χ, hχ, h₀, hsub⟩ := chart_off_set (E := E) hs.isClosed hy
    refine ⟨χ '' ball 0 (1/4), (hχ.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self (by norm_num), h₀⟩, (image_subset_range _ _).trans hsub, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨f, hf, hfk⟩
    obtain ⟨g, hg, hpre, hfix⟩ := translate_in_chart χ hχ a b ha hb
    refine ⟨g.comp f, hg.comp hf, ?_⟩
    intro z hz
    obtain ⟨hz', hza⟩ := hfk z hz
    refine ⟨?_, fun h => hza (hpre (f z) h)⟩
    change g (f z) ∉ S
    rcases hfix (f z) with h | h
    · rwa [h]
    · exact hsub h
  have oa : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy, py⟩
    obtain ⟨U, hu, hsub, hm⟩ := localMove y hy
    exact Filter.mem_of_superset hu fun z hz =>
      ⟨hsub hz, hm y (mem_of_mem_nhds hu) z hz py⟩
  have ob : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy, py⟩
    obtain ⟨U, hu, hsub, hm⟩ := localMove y hy
    exact Filter.mem_of_superset hu fun z hz =>
      ⟨hsub hz, fun pz => py (hm z hz y (mem_of_mem_nhds hu) pz)⟩
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have cov : Sᶜ ⊆ A ∪ B := fun y hy =>
    (Classical.em (P y)).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩)
  rcases (finite_complement_connected hr hs).subset_or_subset oa ob dis cov with ha | hb
  · exact (ha hx).2
  · obtain ⟨y,hy,py⟩ := seed
    exact ((hb hy).2 py).elim

lemma push_finite {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Nontrivial E] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [PreconnectedSpace M] (hr : 1 < Module.rank ℝ E)
    (K : Set M) (hk : IsCompact K) (hproper : Kᶜ.Nonempty) (S : Set M) (hs : S.Finite) :
    ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧
      (∀ z ∈ K, f z ∉ S) ∧ (f '' K)ᶜ.Nonempty := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨ContinuousMap.id M, .refl _, by simp, ?_⟩
    simpa using hproper
  | @insert x S hx hs ih =>
    obtain ⟨g, hg, eg, hmiss⟩ := ih
    obtain ⟨y, hy, hy'⟩ := (dense_away (E := E) hs).exists_mem_open
      (hk.image g.continuous).isClosed.isOpen_compl hmiss
    obtain ⟨f, hf, ef⟩ := push_another hr K S hs
      ⟨y, hy, g, hg, fun z hz => ⟨eg z hz, fun h => hy' ⟨z,hz,h⟩⟩⟩ x hx
    refine ⟨f, hf, ?_, x, ?_⟩
    · intro z hz
      exact fun h => (mem_insert_iff.mp h).elim (ef z hz).2 (ef z hz).1
    · rintro ⟨z, hz, h⟩
      exact (ef z hz).2 h

lemma missing_point_null {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : C(X, sphere (0 : E) 1)) (p : sphere (0 : E) 1) (hp : ∀ x, g x ≠ p) :
    g.Nullhomotopic := by
  have hu : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  let e := stereographic hu
  have hs (x : X) : g x ∈ e.source := by
    rw [show e.source = {p}ᶜ from stereographic_source hu]
    exact hp x
  have ht : Continuous e.symm := by
    apply continuousOn_univ.mp
    rw [← show e.target = univ from stereographic_target hu]
    exact e.continuousOn_symm
  let v : C(X, _) := ⟨e ∘ g, e.continuousOn.comp_continuous g.continuous hs⟩
  let w : C(_, sphere (0 : E) 1) := ⟨e.symm, ht⟩
  have he : w.comp v = g := ContinuousMap.ext fun x => e.left_inv (hs x)
  rw [← he]
  exact ((id_nullhomotopic _).comp_left v).comp_right w

lemma proper_compact_null (n : ℕ) (hn : 5 ≤ n) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (K : Set M) (hk : IsCompact K) (hp : Kᶜ.Nonempty) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K,M)).Nullhomotopic := by
  have : ConnectedSpace M := sphere_connected hn e
  have : NeZero n := ⟨by omega⟩
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨g, p, hg, hfin⟩ := finite_pole n M e.toFun
  obtain ⟨r, hr', er, _⟩ := push_finite hr K hk hp _ hfin
  let i : C(K,M) := ⟨Subtype.val, continuous_subtype_val⟩
  have him : (e.toFun.comp i).Homotopic (g.comp (r.comp i)) :=
    hg.comp (hr'.comp (.refl i))
  obtain ⟨z, hz⟩ := missing_point_null (g.comp (r.comp i)) p (fun x => er x.val x.property)
  exact ⟨e.invFun z, (e.left_inv.symm.comp (.refl i)).trans
    ((ContinuousMap.Homotopic.refl e.invFun).comp (him.trans hz))⟩

lemma radial_retraction {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace M] [T2Space M] (χ : E → M) (hχ : IsOpenEmbedding χ) :
    ∃ ret : C(↥(({χ 0} : Set M)ᶜ), ↥((χ '' ball 0 1)ᶜ)),
      ∀ y, y.val ∈ (χ '' ball 0 1)ᶜ → (ret y).val = y.val := by
  classical
  let P : Set M := ({χ 0} : Set M)ᶜ
  let K : Set M := (χ '' ball 0 1)ᶜ
  let C : Set M := χ '' closedBall 0 1
  have Cclosed : IsClosed C := ((isCompact_closedBall (0 : E) 1).image hχ.continuous).isClosed
  let e := hχ.toOpenPartialHomeomorph χ
  have right_inv {y : M} (hy : y ∈ Set.range χ) : χ (e.symm y) = y :=
    hχ.toOpenPartialHomeomorph_right_inv χ hy
  let rad (z : E) : E := max 1 ‖z‖⁻¹ • z
  have rad_id {z : E} (hz : 1 ≤ ‖z‖) : rad z = z := by
    simp only [rad, max_eq_left (inv_le_one_of_one_le₀ hz), one_smul]
  have rad_norm {z : E} (hn : z ≠ 0) : 1 ≤ ‖rad z‖ := by
    by_cases hz : 1 ≤ ‖z‖
    · simpa only [rad_id hz] using hz
    · have hpos := norm_pos_iff.mpr hn
      have hi := (one_le_inv₀ hpos).mpr (le_of_not_ge hz)
      change 1 ≤ ‖max 1 ‖z‖⁻¹ • z‖
      rw [max_eq_right hi, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
  have rad_cont {z : E} (hn : z ≠ 0) : ContinuousAt rad z :=
    (continuousAt_const.sup (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hn))).smul
      continuousAt_id
  let r (y : P) : M :=
    if y.val ∈ Set.range χ then χ (rad (e.symm y.val)) else y.val
  have outside_fixed (y : P) (hy : y.val ∈ K) : r y = y.val := by
    by_cases h : y.val ∈ Set.range χ
    · have hb : 1 ≤ ‖e.symm y.val‖ := by
        apply le_of_not_gt
        intro hz
        exact hy ⟨_, mem_ball_zero_iff.mpr hz, right_inv h⟩
      simp only [r, if_pos h, rad_id hb, right_inv h]
    · simp only [r, if_neg h]
  have nz (y : P) (hy : y.val ∈ Set.range χ) : e.symm y.val ≠ 0 := by
    intro hz
    have hn : y.val ≠ χ 0 := y.prop
    exact hn ((right_inv hy).symm.trans (congrArg χ hz))
  have r_mem (y : P) : r y ∈ K := by
    by_cases h : y.val ∈ Set.range χ
    · rintro ⟨z, hz, heq⟩
      have hrad : z = rad (e.symm y.val) := hχ.injective (by simpa only [r, if_pos h] using heq)
      rw [hrad] at hz
      exact (not_lt_of_ge (rad_norm (nz y h))) (mem_ball_zero_iff.mp hz)
    · rintro ⟨z, _, heq⟩
      exact h ⟨z, by simpa only [r, if_neg h] using heq⟩
  have ball_sub_C : χ '' ball 0 1 ⊆ C := Set.image_mono ball_subset_closedBall
  have r_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y.val ∈ Set.range χ
    · have he : y.val ∈ e.symm.source := by
        change y.val ∈ (hχ.toOpenPartialHomeomorph χ).target
        rwa [hχ.toOpenPartialHomeomorph_target]
      have hc : ContinuousAt (fun x : P => χ (rad (e.symm x.val))) y :=
        hχ.continuous.continuousAt.comp (f := fun x : P => rad (e.symm x.val)) (x := y)
          ((rad_cont (nz y hy)).comp (f := fun x : P => e.symm x.val) (x := y)
            ((e.symm.continuousAt he).comp (f := fun x : P => x.val) (x := y)
              continuous_subtype_val.continuousAt))
      apply hc.congr_of_eventuallyEq
      filter_upwards [(hχ.isOpen_range.preimage continuous_subtype_val).mem_nhds hy] with x hx
      exact if_pos hx
    · have hyC : y.val ∈ Cᶜ := fun ⟨z, _, heq⟩ => hy ⟨z, heq⟩
      apply (continuous_subtype_val.continuousAt : ContinuousAt ((↑) : P → M) y).congr_of_eventuallyEq
      filter_upwards [(Cclosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hyC] with x hx
      exact outside_fixed x (fun hin => hx (ball_sub_C hin))
  exact ⟨⟨fun y => ⟨r y, r_mem y⟩, r_cont.subtype_mk _⟩, outside_fixed⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2


namespace OMA.H3mo

open Set Metric Topology Filter

section Adm

variable {E F G E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Continuous positively homogeneous maps which vanish only at the origin. They are the same
thing as maps of punctured vector spaces up to homotopy. -/
structure Adm (f : E → F) : Prop where
  cont : Continuous f
  hom : ∀ r : ℝ, 0 ≤ r → ∀ x, f (r • x) = r • f x
  nz : ∀ x, f x = 0 → x = 0

lemma Adm.zero {f : E → F} (hf : Adm f) : f 0 = 0 := by
  have := hf.hom 0 le_rfl 0
  simpa using this

/-- Homotopy through such maps. -/
def Sim (f g : E → F) : Prop :=
  ∃ H : ℝ × E → F, Continuous H ∧ (∀ s, Adm fun x => H (s, x)) ∧ (∀ x, H (0, x) = f x) ∧
    ∀ x, H (1, x) = g x

lemma adm_id : Adm (id : E → E) := ⟨continuous_id, fun _ _ _ => rfl, fun _ h => h⟩

lemma Adm.comp {g : F → G} {f : E → F} (hg : Adm g) (hf : Adm f) : Adm (g ∘ f) :=
  ⟨hg.cont.comp hf.cont, fun r hr x => by simp [hf.hom r hr, hg.hom r hr],
    fun x h => hf.nz x (hg.nz _ h)⟩

lemma adm_equiv (L : E ≃L[ℝ] F) : Adm (L : E → F) :=
  ⟨L.continuous, fun r _ x => map_smul L r x, fun x h => by simpa using h⟩

lemma Sim.refl {f : E → F} (hf : Adm f) : Sim f f :=
  ⟨fun p => f p.2, hf.cont.comp continuous_snd, fun _ => hf, fun _ => rfl, fun _ => rfl⟩

lemma Sim.left {f g : E → F} (h : Sim f g) : Adm f := by
  obtain ⟨H, -, hA, h0, -⟩ := h
  have : (fun x => H (0, x)) = f := funext h0
  exact this ▸ hA 0

lemma Sim.symm {f g : E → F} (h : Sim f g) : Sim g f := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  refine ⟨fun p => H (1 - p.1, p.2), hH.comp (by fun_prop), fun s => hA (1 - s), fun x => ?_,
    fun x => ?_⟩
  · simpa using h1 x
  · simpa using h0 x

lemma Sim.right {f g : E → F} (h : Sim f g) : Adm g := h.symm.left

lemma Sim.trans {f g k : E → F} (h : Sim f g) (h' : Sim g k) : Sim f k := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  obtain ⟨H', hH', hA', h0', h1'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else H' (2 * p.1 - 1, p.2), ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hH.comp (by fun_prop)) (hH'.comp (by fun_prop)) continuous_fst
      continuous_const ?_
    rintro ⟨s, x⟩ hs
    have hs' : s = 1 / 2 := hs
    subst hs'
    show H (2 * (1 / 2), x) = H' (2 * (1 / 2) - 1, x)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1, sub_self, h0']
  · intro s
    by_cases hs : s ≤ 1 / 2
    · simpa only [if_pos hs] using hA (2 * s)
    · simpa only [if_neg hs] using hA' (2 * s - 1)
  · intro x
    show (if (0 : ℝ) ≤ 1 / 2 then H (2 * 0, x) else H' (2 * 0 - 1, x)) = f x
    rw [if_pos (by norm_num), mul_zero, h0]
  · intro x
    show (if (1 : ℝ) ≤ 1 / 2 then H (2 * 1, x) else H' (2 * 1 - 1, x)) = k x
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, h1']

lemma Sim.comp {g g' : F → G} {f f' : E → F} (hg : Sim g g') (hf : Sim f f') :
    Sim (g ∘ f) (g' ∘ f') := by
  obtain ⟨H, hH, hA, h0, h1⟩ := hg
  obtain ⟨H', hH', hA', h0', h1'⟩ := hf
  refine ⟨fun p => H (p.1, H' p), hH.comp (continuous_fst.prodMk hH'),
    fun s => (hA s).comp (hA' s), fun x => ?_, fun x => ?_⟩
  · show H (0, H' (0, x)) = _
    rw [h0, h0']; rfl
  · show H (1, H' (1, x)) = _
    rw [h1, h1']; rfl

/-- The suspension. -/
def Sus (f : E → F) : E × ℝ → F × ℝ := fun p => (f p.1, p.2)

lemma Adm.sus {f : E → F} (hf : Adm f) : Adm (Sus f) :=
  ⟨(hf.cont.comp continuous_fst).prodMk continuous_snd, fun r hr x => by
    simp [Sus, hf.hom r hr], fun x h => by
    have h1 : f x.1 = 0 := congrArg Prod.fst h
    have h2 : x.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (hf.nz _ h1) h2⟩

lemma Sim.sus {f g : E → F} (h : Sim f g) : Sim (Sus f) (Sus g) := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  refine ⟨fun p => (H (p.1, p.2.1), p.2.2), (hH.comp (by fun_prop)).prodMk (by fun_prop),
    fun s => (hA s).sus, fun x => ?_, fun x => ?_⟩
  · show (H (0, x.1), x.2) = (f x.1, x.2)
    rw [h0]
  · show (H (1, x.1), x.2) = (g x.1, x.2)
    rw [h1]

lemma sus_comp (g : F → G) (f : E → F) : Sus (g ∘ f) = Sus g ∘ Sus f := rfl

lemma sus_id : Sus (id : E → E) = id := rfl

lemma clamp_mem (s : ℝ) : max 0 (min s 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Straight line homotopies. -/
lemma sim_line {f g : E → F} (hf : Adm f) (hg : Adm g)
    (h : ∀ x, x ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • f x + s • g x ≠ 0) : Sim f g := by
  refine ⟨fun p => (1 - max 0 (min p.1 1)) • f p.2 + (max 0 (min p.1 1)) • g p.2, ?_, fun s => ?_,
    fun x => ?_, fun x => ?_⟩
  · have := hf.cont
    have := hg.cont
    fun_prop
  · refine ⟨?_, fun r hr x => ?_, fun x hx => ?_⟩
    · have := hf.cont
      have := hg.cont
      fun_prop
    · show _ • f (r • x) + _ • g (r • x) = r • _
      rw [hf.hom r hr, hg.hom r hr, smul_add, smul_comm r, smul_comm r]
    · by_contra hx0
      exact h x hx0 _ (clamp_mem s) hx
  · simp
  · simp

/-- Homogeneous extension from the unit sphere, with parameters. -/
lemma exists_hom_ext {Z : Type} [TopologicalSpace Z] (φ : Z × E → F)
    (hφ : ContinuousOn φ (univ ×ˢ sphere 0 1)) {C : ℝ}
    (hC : ∀ z, ∀ x ∈ sphere (0 : E) 1, ‖φ (z, x)‖ ≤ C) :
    ∃ Φ : Z × E → F, Continuous Φ ∧ (∀ z, ∀ r : ℝ, 0 ≤ r → ∀ x, Φ (z, r • x) = r • Φ (z, x)) ∧
      (∀ z, ∀ x ∈ sphere (0 : E) 1, Φ (z, x) = φ (z, x)) ∧
      ∀ z x, Φ (z, x) = ‖x‖ • φ (z, ‖x‖⁻¹ • x) := by
  have hsph : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨fun p => ‖p.2‖ • φ (p.1, ‖p.2‖⁻¹ • p.2), ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨z, x⟩
    by_cases hx : x = 0
    · subst hx
      have h0 : ‖((z, (0 : E)) : Z × E).2‖ • φ (z, ‖((z, (0 : E)) : Z × E).2‖⁻¹ • (0 : E)) = 0 := by
        simp
      rw [ContinuousAt]
      show Tendsto _ _ (𝓝 (‖(0 : E)‖ • φ (z, ‖(0 : E)‖⁻¹ • (0 : E))))
      rw [norm_zero, zero_smul]
      have hb : ∀ p : Z × E, ‖‖p.2‖ • φ (p.1, ‖p.2‖⁻¹ • p.2)‖ ≤ ‖p.2‖ * |C| := by
        intro p
        by_cases hp : p.2 = 0
        · rw [hp]; simp
        · rw [norm_smul, norm_norm]
          exact mul_le_mul_of_nonneg_left ((hC p.1 _ (hsph _ hp)).trans (le_abs_self C))
            (norm_nonneg _)
      refine squeeze_zero_norm hb ?_
      have : Continuous fun p : Z × E => ‖p.2‖ * |C| := by fun_prop
      have h1 := this.tendsto (z, (0 : E))
      simpa using h1
    · have hopen : IsOpen {p : Z × E | p.2 ≠ 0} :=
        isOpen_ne_fun continuous_snd continuous_const
      have h1 : ContinuousOn (fun p : Z × E => ‖p.2‖ • φ (p.1, ‖p.2‖⁻¹ • p.2))
          {p : Z × E | p.2 ≠ 0} := by
        refine continuous_snd.norm.continuousOn.smul (hφ.comp ?_ fun p hp =>
          ⟨mem_univ _, hsph _ hp⟩)
        exact continuous_fst.continuousOn.prodMk ((continuous_snd.norm.continuousOn.inv₀
          fun p hp => norm_ne_zero_iff.mpr hp).smul continuous_snd.continuousOn)
      exact h1.continuousAt (hopen.mem_nhds hx)
  · intro z r hr x
    show ‖r • x‖ • φ (z, ‖r • x‖⁻¹ • r • x) = r • ‖x‖ • φ (z, ‖x‖⁻¹ • x)
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [norm_smul, Real.norm_of_nonneg hr, smul_smul r ‖x‖]
      congr 3
      rw [smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
  · intro z x hx
    rw [mem_sphere_zero_iff_norm] at hx
    show ‖x‖ • φ (z, ‖x‖⁻¹ • x) = _
    rw [hx]; simp

lemma adm_of_ext {Φ : E → F} (hc : Continuous Φ)
    (hh : ∀ r : ℝ, 0 ≤ r → ∀ x, Φ (r • x) = r • Φ x)
    (hn : ∀ x ∈ sphere (0 : E) 1, Φ x ≠ 0) : Adm Φ := by
  refine ⟨hc, hh, fun x hx => ?_⟩
  by_contra h0
  have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine hn (‖x‖⁻¹ • x) ?_ ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
  · rw [hh _ (by positivity), hx, smul_zero]

lemma adm_ext_eq {f g : E → F} (hf : ∀ r : ℝ, 0 ≤ r → ∀ x, f (r • x) = r • f x)
    (hg : ∀ r : ℝ, 0 ≤ r → ∀ x, g (r • x) = r • g x)
    (h : ∀ x ∈ sphere (0 : E) 1, f x = g x) : f = g := by
  funext x
  by_cases h0 : x = 0
  · have h1 := hf 0 le_rfl 0
    have h2 := hg 0 le_rfl 0
    rw [zero_smul, zero_smul] at h1 h2
    rw [h0, h1, h2]
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h2 : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
    rw [h2, hf _ (norm_nonneg _), hg _ (norm_nonneg _), h]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]

/-- A homotopy on the unit sphere gives a homotopy of admissible maps. -/
lemma sim_of_sphere [ProperSpace E] {f g : E → F} (hf : Adm f) (hg : Adm g) (H : ℝ × E → F)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ sphere 0 1))
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E) 1, H (s, x) ≠ 0)
    (h0 : ∀ x ∈ sphere (0 : E) 1, H (0, x) = f x) (h1 : ∀ x ∈ sphere (0 : E) 1, H (1, x) = g x) :
    Sim f g := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hH
  have hc : ContinuousOn (fun p : ℝ × E => H (max 0 (min p.1 1), p.2)) (univ ×ˢ sphere 0 1) :=
    hH.comp (by fun_prop) fun p hp => ⟨clamp_mem _, hp.2⟩
  obtain ⟨Φ, hΦ, hΦh, hΦs, -⟩ := exists_hom_ext (fun p : ℝ × E => H (max 0 (min p.1 1), p.2)) hc
    (C := C) fun z x hx => hC _ ⟨clamp_mem _, hx⟩
  have hA : ∀ s, Adm fun x => Φ (s, x) := fun s =>
    adm_of_ext (hΦ.comp (by fun_prop)) (hΦh s) fun x hx => by
      rw [hΦs s x hx]
      exact hn _ (clamp_mem s) x hx
  refine ⟨Φ, hΦ, hA, fun x => ?_, fun x => ?_⟩
  · refine congrFun (adm_ext_eq (f := fun x => Φ (0, x)) (hΦh 0) hf.hom fun x hx => ?_) x
    show Φ (0, x) = f x
    rw [hΦs 0 x hx, ← h0 x hx]; simp
  · refine congrFun (adm_ext_eq (f := fun x => Φ (1, x)) (hΦh 1) hg.hom fun x hx => ?_) x
    show Φ (1, x) = g x
    rw [hΦs 1 x hx, ← h1 x hx]; simp

/-- Lower bound for an admissible map. -/
lemma Adm.exists_lower [ProperSpace E] {f : E → F} (hf : Adm f) :
    ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖f x‖ := by
  obtain ⟨c, hc, hcf⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' (f := fun x => ‖f x‖)
    (a := 0) hf.cont.norm.continuousOn (by
      intro x hx
      refine norm_pos_iff.mpr fun h => ?_
      rw [hf.nz x h, mem_sphere_zero_iff_norm, norm_zero] at hx
      exact zero_ne_one hx)
  refine ⟨c, hc, fun x => ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hf.zero]; simp
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h2 := hcf (‖x‖⁻¹ • x) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1])
    rw [hf.hom _ (by positivity), norm_smul, norm_inv, norm_norm] at h2
    have h3 : 0 < ‖x‖ := norm_pos_iff.mpr h0
    calc c * ‖x‖ ≤ ‖x‖⁻¹ * ‖f x‖ * ‖x‖ := mul_le_mul_of_nonneg_right h2 h3.le
      _ = ‖f x‖ := by field_simp

end Adm

end OMA.H3mo


namespace OMA.H3mo

open Set Metric Topology Filter

section Suspension

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Homogeneous extension of a map defined on the unit sphere. -/
lemma exists_hom_ext_sphere (g : sphere (0 : E) 1 → F) (hg : Continuous g) :
    ∃ Φ : E → F, Continuous Φ ∧ (∀ r : ℝ, 0 ≤ r → ∀ x, Φ (r • x) = r • Φ x) ∧
      ∀ s : sphere (0 : E) 1, Φ s = g s := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let φ : Unit × E → F := fun p => Function.extend Subtype.val g 0 p.2
  have hφs : ∀ z, ∀ s : sphere (0 : E) 1, φ (z, s) = g s := fun z s =>
    Subtype.val_injective.extend_apply g 0 s
  have hc1 : ContinuousOn (Function.extend Subtype.val g 0) (sphere (0 : E) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hg.congr fun s => ?_
    exact (hφs () s).symm
  have hc : ContinuousOn φ (univ ×ˢ sphere 0 1) := hc1.comp continuousOn_snd fun p hp => hp.2
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc1
  obtain ⟨Φ, h1, h2, h3, -⟩ := exists_hom_ext φ hc (C := C) fun z x hx => hC x hx
  exact ⟨fun x => Φ ((), x), h1.comp (by fun_prop), h2 (), fun s =>
    (h3 () s s.2).trans (hφs () s)⟩

/-- A homogeneous map which lowers the dimension by one can be perturbed so that it vanishes on
finitely many rays only. -/
lemma exists_finite_rays {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = Module.finrank ℝ F + 1) {u : V → F}
    (hu : Continuous u) (hh : ∀ r : ℝ, 0 ≤ r → ∀ x, u (r • x) = r • u x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u' : V → F) (A : Set V), Continuous u' ∧
      (∀ r : ℝ, 0 ≤ r → ∀ x, u' (r • x) = r • u' x) ∧ (∀ x, ‖u' x - u x‖ ≤ ε * ‖x‖) ∧
      A.Finite ∧ (∀ a ∈ A, a ≠ 0) ∧
      ∀ x, x ≠ 0 → u' x = 0 → ∃ a ∈ A, ∃ r : ℝ, 0 < r ∧ x = r • a := by
  set n := Module.finrank ℝ F with hn
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hd])
  let L' : F ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let f₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n) :=
    fun s => L' (u (L s))
  have hf₀ : Continuous f₀ :=
    L'.continuous.comp (hu.comp (L.continuous.comp continuous_subtype_val))
  set a₁ := ‖(L.symm : V →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖ with ha₁
  set a₂ := ‖(L'.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] F)‖ with ha₂
  have ha₁0 : 0 ≤ a₁ := norm_nonneg _
  have ha₂0 : 0 ≤ a₂ := norm_nonneg _
  have hden : 0 < a₁ * a₂ + 1 := by positivity
  obtain ⟨g, hg, hgf, hfin⟩ := OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.finite_approximation
    f₀ hf₀ (ε / (a₁ * a₂ + 1)) (by positivity)
  obtain ⟨Φ, hΦ, hΦh, hΦs⟩ := exists_hom_ext_sphere g hg
  have hunit : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 →
      ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    intro y hy
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hback : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 → y = ‖y‖ • (‖y‖⁻¹ • y) := by
    intro y hy
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  refine ⟨fun x => L'.symm (Φ (L.symm x)),
    (fun s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => L s) '' (g ⁻¹' {0}),
    L'.symm.continuous.comp (hΦ.comp L.symm.continuous), fun r hr x => ?_, fun x => ?_,
    hfin.image _, ?_, ?_⟩
  · simp [hΦh r hr]
  · show ‖L'.symm (Φ (L.symm x)) - u x‖ ≤ ε * ‖x‖
    by_cases hx : x = 0
    · have h1 := hh 0 le_rfl 0
      have h2 := hΦh 0 le_rfl 0
      rw [zero_smul, zero_smul] at h1 h2
      rw [hx]; simp [h1, h2]
    · have hy : L.symm x ≠ 0 := by simpa using hx
      set y := L.symm x with hydef
      set s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨‖y‖⁻¹ • y, hunit y hy⟩ with hs
      have h1 : Φ y = ‖y‖ • g s := by
        conv_lhs => rw [hback y hy]
        rw [hΦh _ (norm_nonneg _)]
        congr 1
        exact hΦs s
      have h2 : u x = ‖y‖ • L'.symm (f₀ s) := by
        have h3 : x = ‖y‖ • L (s : EuclideanSpace ℝ (Fin (n + 1))) := by
          have h4 : x = L y := by simp [hydef]
          conv_lhs => rw [h4, hback y hy]
          rw [map_smul]
        conv_lhs => rw [h3]
        rw [hh _ (norm_nonneg _)]
        simp [f₀]
      have h5 : L'.symm (Φ y) - u x = ‖y‖ • L'.symm (g s - f₀ s) := by
        rw [h1, h2, map_smul, ← smul_sub, map_sub]
      rw [h5, norm_smul, norm_norm]
      have h6 : ‖y‖ ≤ a₁ * ‖x‖ :=
        (L.symm : V →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).le_opNorm x
      have h7 : ‖L'.symm (g s - f₀ s)‖ ≤ a₂ * (ε / (a₁ * a₂ + 1)) :=
        ((L'.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] F).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hgf s).le ha₂0)
      calc ‖y‖ * ‖L'.symm (g s - f₀ s)‖ ≤ (a₁ * ‖x‖) * (a₂ * (ε / (a₁ * a₂ + 1))) :=
            mul_le_mul h6 h7 (norm_nonneg _) (by positivity)
        _ = ((a₁ * a₂) / (a₁ * a₂ + 1)) * (ε * ‖x‖) := by ring
        _ ≤ 1 * (ε * ‖x‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hden]; linarith
        _ = ε * ‖x‖ := one_mul _
  · rintro _ ⟨s, -, rfl⟩ h
    have h1 : (s : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by simpa using h
    have h2 := s.2
    rw [h1, mem_sphere_zero_iff_norm, norm_zero] at h2
    exact zero_ne_one h2
  · intro x hx h
    have hy : L.symm x ≠ 0 := by simpa using hx
    have h1 : Φ (L.symm x) = 0 := by simpa using h
    refine ⟨L (‖L.symm x‖⁻¹ • L.symm x), ⟨⟨_, hunit _ hy⟩, ?_, rfl⟩, ‖L.symm x‖,
      norm_pos_iff.mpr hy, ?_⟩
    · show g _ = 0
      rw [← hΦs]
      show Φ (‖L.symm x‖⁻¹ • L.symm x) = 0
      rw [hΦh _ (by positivity), h1, smul_zero]
    · rw [← map_smul, ← hback _ hy]; simp

/-- Interpolation by homogeneous functions. -/
lemma exists_interp {V : Type} {A : Set V} (hA : A.Finite) (b : V → E) (c : V → ℝ)
    (hb : ∀ a ∈ A, b a ≠ 0)
    (hc : ∀ a ∈ A, ∀ a' ∈ A, ∀ r : ℝ, 0 < r → b a = r • b a' → c a = r * c a') :
    ∃ τ : E → ℝ, Continuous τ ∧ (∀ r : ℝ, 0 ≤ r → ∀ x, τ (r • x) = r * τ x) ∧
      ∀ a ∈ A, τ (b a) = c a := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ => 0, continuous_const, fun r _ x => (mul_zero r).symm,
      fun a => (hV.false a).elim⟩
  let D : Set E := (fun a => ‖b a‖⁻¹ • b a) '' A
  have hD : D.Finite := hA.image _
  have : Finite D := hD
  choose! pick hpick1 hpick2 using fun d (hd : d ∈ D) => hd
  let g : C(D, ℝ) := ⟨fun d => ‖b (pick d)‖⁻¹ * c (pick d), continuous_of_discreteTopology⟩
  obtain ⟨G, hG⟩ := g.exists_restrict_eq hD.isClosed
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    G.continuous.continuousOn
  obtain ⟨Φ, h1, h2, h3, -⟩ := exists_hom_ext (fun p : Unit × E => G p.2)
    (G.continuous.comp continuous_snd).continuousOn (C := C) fun z x hx => hC x hx
  refine ⟨fun x => Φ ((), x), h1.comp (by fun_prop), h2 (), fun a ha => ?_⟩
  have hn : 0 < ‖b a‖ := norm_pos_iff.mpr (hb a ha)
  have hd : ‖b a‖⁻¹ • b a ∈ D := ⟨a, ha, rfl⟩
  have h4 : Φ ((), ‖b a‖⁻¹ • b a) = ‖b (pick (‖b a‖⁻¹ • b a))‖⁻¹ * c (pick (‖b a‖⁻¹ • b a)) := by
    rw [h3 () _ (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne'])]
    exact DFunLike.congr_fun hG ⟨_, hd⟩
  set a' := pick (‖b a‖⁻¹ • b a) with ha'
  have ha'A : a' ∈ A := hpick1 _ hd
  have h5 : ‖b a'‖⁻¹ • b a' = ‖b a‖⁻¹ • b a := hpick2 _ hd
  have hn' : 0 < ‖b a'‖ := norm_pos_iff.mpr (hb a' ha'A)
  have h6 : b a = (‖b a‖ * ‖b a'‖⁻¹) • b a' := by
    rw [mul_smul, h5, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have h7 := hc a ha a' ha'A _ (by positivity) h6
  have h8 : b a = ‖b a‖ • (‖b a‖⁻¹ • b a) := by
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  show Φ ((), b a) = c a
  conv_lhs => rw [h8]
  rw [h2 () _ hn.le, h4, h7, smul_eq_mul]
  ring

/-- A generic direction. -/
lemma exists_generic {A : Set (E × ℝ)} (hA : A.Finite) (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ e : E, ∀ a ∈ A, ∀ a' ∈ A, ((e, (1 : ℝ)) : E × ℝ) ∉ Submodule.span ℝ {a, a'} := by
  classical
  have : Finite A := hA
  let p : Option (A × A) → Subspace ℝ (E × ℝ) := fun i =>
    i.elim (LinearMap.ker (LinearMap.snd ℝ E ℝ)) fun q => Submodule.span ℝ {q.1.1, q.2.1}
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | ⟨a, a'⟩) h
    · have h1 : ((0 : E), (1 : ℝ)) ∈ p none := by rw [h]; trivial
      have h2 : (1 : ℝ) = 0 := h1
      exact one_ne_zero h2
    · have h1 : Module.finrank ℝ (p (some (a, a'))) ≤ 2 := by
        have h2 := finrank_span_finset_le_card (R := ℝ) ({a.1, a'.1} : Finset (E × ℝ))
        have h3 : ({a.1, a'.1} : Finset (E × ℝ)).card ≤ 2 := Finset.card_le_two
        have h4 : p (some (a, a')) = Submodule.span ℝ (({a.1, a'.1} : Finset (E × ℝ)) : Set (E × ℝ)) := by
          simp [p]
        rw [h4]
        exact h2.trans h3
      rw [h, finrank_top, Module.finrank_prod, Module.finrank_self] at h1
      omega
  have hne : ⋃ i, (p i : Set (E × ℝ)) ≠ univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact hp i hi
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp hne
  rw [mem_iUnion, not_exists] at hx
  have hx2 : x.2 ≠ 0 := fun h => hx none h
  refine ⟨x.2⁻¹ • x.1, fun a ha a' ha' h => hx (some (⟨a, ha⟩, ⟨a', ha'⟩)) ?_⟩
  have h1 : x = x.2 • ((x.2⁻¹ • x.1, (1 : ℝ)) : E × ℝ) := by
    refine Prod.ext ?_ ?_
    · show x.1 = x.2 • x.2⁻¹ • x.1
      rw [smul_smul, mul_inv_cancel₀ hx2, one_smul]
    · show x.2 = x.2 * 1
      rw [mul_one]
  show x ∈ Submodule.span ℝ {a, a'}
  rw [h1]
  exact Submodule.smul_mem _ _ h

/-- Every self map of a sphere of dimension at least two is homotopic to a suspension. -/
lemma exists_sus (hd : Module.finrank ℝ E = Module.finrank ℝ F) (hd2 : 2 ≤ Module.finrank ℝ E)
    {f : E × ℝ → F × ℝ} (hf : Adm f) : ∃ w : E → F, Adm w ∧ Sim f (Sus w) := by
  have : ProperSpace (E × ℝ) := FiniteDimensional.proper ℝ (E × ℝ)
  obtain ⟨c, hc, hcf⟩ := hf.exists_lower
  obtain ⟨u, A, hu, huh, huε, hA, hA0, hAu⟩ := exists_finite_rays (V := E × ℝ) (F := F)
    (by rw [Module.finrank_prod, Module.finrank_self, hd]) (u := fun x => (f x).1)
    (continuous_fst.comp hf.cont) (fun r hr x => by simp [hf.hom r hr]) (half_pos hc)
  let v : E × ℝ → ℝ := fun x => (f x).2
  have hv : Continuous v := continuous_snd.comp hf.cont
  have hvh : ∀ r : ℝ, 0 ≤ r → ∀ x, v (r • x) = r * v x := fun r hr x => by
    show (f (r • x)).2 = r * (f x).2
    rw [hf.hom r hr]; rfl
  have hest : ∀ x, x ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • f x + s • ((u x, v x) : F × ℝ) ≠ 0 := by
    intro x hx s hs h
    have h1 : (1 - s) • f x + s • ((u x, v x) : F × ℝ) = f x + s • ((u x - (f x).1, 0) : F × ℝ) := by
      refine Prod.ext ?_ ?_
      · show (1 - s) • (f x).1 + s • u x = (f x).1 + s • (u x - (f x).1)
        rw [smul_sub, sub_smul, one_smul]; abel
      · show (1 - s) * (f x).2 + s * (f x).2 = (f x).2 + s * 0
        ring
    rw [h1] at h
    have h2 : f x = -(s • ((u x - (f x).1, 0) : F × ℝ)) := eq_neg_of_add_eq_zero_left h
    have h3 : ‖f x‖ ≤ c / 2 * ‖x‖ := by
      rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
      have h4 : ‖((u x - (f x).1, 0) : F × ℝ)‖ = ‖u x - (f x).1‖ := by
        rw [Prod.norm_def]; simp
      rw [h4]
      calc s * ‖u x - (f x).1‖ ≤ 1 * ‖u x - (f x).1‖ :=
            mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ c / 2 * ‖x‖ := by rw [one_mul]; exact huε x
    have h5 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    nlinarith [hcf x]
  have hf' : Adm (fun x => ((u x, v x) : F × ℝ)) := by
    refine ⟨hu.prodMk hv, fun r hr x => ?_, fun x hx => ?_⟩
    · show (u (r • x), v (r • x)) = r • ((u x, v x) : F × ℝ)
      rw [huh r hr, hvh r hr]; rfl
    · by_contra h0
      refine hest x h0 1 ⟨zero_le_one, le_rfl⟩ ?_
      show (1 - (1 : ℝ)) • f x + (1 : ℝ) • ((u x, v x) : F × ℝ) = 0
      rw [show ((u x, v x) : F × ℝ) = 0 from hx]; simp
  have hsim1 : Sim f (fun x => ((u x, v x) : F × ℝ)) := sim_line hf hf' hest
  -- the shear
  obtain ⟨e, he⟩ := exists_generic hA hd2
  have hdec : ∀ a : E × ℝ, a = ((a.1 - a.2 • e, 0) : E × ℝ) + a.2 • ((e, (1 : ℝ)) : E × ℝ) := by
    intro a
    refine Prod.ext ?_ ?_
    · show a.1 = a.1 - a.2 • e + a.2 • e
      abel
    · show a.2 = 0 + a.2 * 1
      ring
  obtain ⟨τ, hτ, hτh, hτA⟩ := exists_interp hA (fun a => a.1 - a.2 • e) (fun a => a.2 - v a)
    (by
      intro a ha h
      have h1 := hdec a
      have h1' : a = a.2 • ((e, (1 : ℝ)) : E × ℝ) := by
        conv_lhs => rw [h1, show a.1 - a.2 • e = 0 from h]
        simp
      have h2 : a.2 ≠ 0 := fun h2 => hA0 a ha (by rw [h1', h2, zero_smul])
      refine he a ha a ha ?_
      have h3 : ((e, (1 : ℝ)) : E × ℝ) = a.2⁻¹ • a := by
        conv_rhs => rw [h1']
        rw [smul_smul]
        simp [inv_mul_cancel₀ h2]
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (by
      intro a ha a' ha' r hr h
      have h1 : a - r • a' = (a.2 - r * a'.2) • ((e, (1 : ℝ)) : E × ℝ) := by
        refine Prod.ext ?_ ?_
        · show a.1 - r • a'.1 = (a.2 - r * a'.2) • e
          have h2 : a.1 - a.2 • e = r • (a'.1 - a'.2 • e) := h
          rw [smul_sub, smul_smul] at h2
          rw [sub_smul]
          have h3 : a.1 = r • a'.1 - (r * a'.2) • e + a.2 • e := by rw [← h2]; abel
          rw [h3]; abel
        · show a.2 - r * a'.2 = (a.2 - r * a'.2) * 1
          ring
      have h2 : a.2 - r * a'.2 = 0 := by
        by_contra h3
        refine he a ha a' ha' ?_
        have h4 : ((e, (1 : ℝ)) : E × ℝ) = (a.2 - r * a'.2)⁻¹ • (a - r • a') := by
          rw [h1, smul_smul, inv_mul_cancel₀ h3, one_smul]
        rw [h4]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      rw [h2, zero_smul, sub_eq_zero] at h1
      show a.2 - v a = r * (a'.2 - v a')
      rw [h1, hvh r hr.le]
      show r * a'.2 - r * v a' = _
      ring)
  let Φ : ℝ × (E × ℝ) → E × ℝ := fun p =>
    (p.2.1 + (p.2.2 + p.1 * τ p.2.1) • (p.1 • e), p.2.2 + p.1 * τ p.2.1)
  have hΦA : ∀ s, Adm fun x => Φ (s, x) := by
    intro s
    refine ⟨by fun_prop, fun r hr x => ?_, fun x hx => ?_⟩
    · refine Prod.ext ?_ ?_
      · show r • x.1 + (r * x.2 + s * τ (r • x.1)) • (s • e) =
          r • (x.1 + (x.2 + s * τ x.1) • (s • e))
        rw [hτh r hr, smul_add, smul_smul r]
        congr 2
        ring
      · show r * x.2 + s * τ (r • x.1) = r * (x.2 + s * τ x.1)
        rw [hτh r hr]; ring
    · have h1 : x.2 + s * τ x.1 = 0 := congrArg Prod.snd hx
      have h2 : x.1 + (x.2 + s * τ x.1) • (s • e) = 0 := congrArg Prod.fst hx
      rw [h1, zero_smul, add_zero] at h2
      have h3 : τ (0 : E) = 0 := by simpa using hτh 0 le_rfl 0
      rw [h2, h3, mul_zero, add_zero] at h1
      exact Prod.ext h2 h1
  have hsim2 : Sim (id : E × ℝ → E × ℝ) (fun x => Φ (1, x)) :=
    ⟨Φ, by fun_prop, hΦA, fun x => by simp [Φ], fun _ => rfl⟩
  have hsim3 := (Sim.refl hf').comp hsim2
  have hA3 := hsim3.right
  -- zeros of the first component after the shear
  have hkey : ∀ x : E × ℝ, u (Φ (1, x)) = 0 → v (Φ (1, x)) = x.2 := by
    intro x hx
    by_cases h0 : Φ (1, x) = 0
    · have h1 : x = 0 := (hΦA 1).nz x h0
      rw [h0, h1]
      simpa using hvh 0 le_rfl 0
    · obtain ⟨a, ha, r, hr, hra⟩ := hAu _ h0 hx
      have h1 : x.2 + 1 * τ x.1 = r * a.2 := congrArg Prod.snd hra
      have h2 : x.1 + (x.2 + 1 * τ x.1) • ((1 : ℝ) • e) = r • a.1 := congrArg Prod.fst hra
      have h3 : x.1 = r • (a.1 - a.2 • e) := by
        rw [h1, one_smul] at h2
        rw [smul_sub, ← h2, smul_smul]; abel
      have h4 : τ x.1 = r * (a.2 - v a) := by rw [h3, hτh r hr.le, hτA a ha]
      rw [hra, hvh r hr.le]
      rw [h4] at h1
      linarith
  let w₁ : E × ℝ → F := fun x => u (Φ (1, x))
  have hw₁ : Continuous w₁ := hu.comp (by fun_prop)
  have hw₁h : ∀ r : ℝ, 0 ≤ r → ∀ x, w₁ (r • x) = r • w₁ x := fun r hr x => by
    show u (Φ (1, r • x)) = r • u (Φ (1, x))
    rw [(hΦA 1).hom r hr, huh r hr]
  have hw₁0 : ∀ x : E, w₁ (x, 0) = 0 → x = 0 := by
    intro x hx
    have h1 := hkey (x, 0) hx
    have h2 : ((x, (0 : ℝ)) : E × ℝ) = 0 := hA3.nz (x, 0) (Prod.ext hx h1)
    exact congrArg Prod.fst h2
  have hsim4 : Sim ((fun x => ((u x, v x) : F × ℝ)) ∘ fun x => Φ (1, x))
      (fun x => ((w₁ x, x.2) : F × ℝ)) := by
    refine sim_line hA3 ⟨hw₁.prodMk continuous_snd, fun r hr x => ?_, fun x hx => ?_⟩ ?_
    · show (w₁ (r • x), r * x.2) = r • ((w₁ x, x.2) : F × ℝ)
      rw [hw₁h r hr]; rfl
    · have h1 : w₁ x = 0 := congrArg Prod.fst hx
      have h2 : x.2 = 0 := congrArg Prod.snd hx
      have h3 : x = (x.1, 0) := Prod.ext rfl h2
      rw [h3] at h1
      exact Prod.ext (hw₁0 _ h1) h2
    · intro x hx s hs h
      have h1 : (1 - s) • u (Φ (1, x)) + s • u (Φ (1, x)) = 0 := congrArg Prod.fst h
      have h2 : (1 - s) * v (Φ (1, x)) + s * x.2 = 0 := congrArg Prod.snd h
      rw [← add_smul, sub_add_cancel, one_smul] at h1
      have h3 := hkey x h1
      rw [h3] at h2
      have h4 : x.2 = 0 := by linarith
      exact hx (hA3.nz x (Prod.ext h1 (h3.trans h4)))
  refine ⟨fun x => w₁ (x, 0), ⟨hw₁.comp (by fun_prop), fun r hr x => ?_, hw₁0⟩,
    hsim1.trans (hsim3.trans (hsim4.trans ?_))⟩
  · have h1 := hw₁h r hr (x, 0)
    have h2 : r • ((x, (0 : ℝ)) : E × ℝ) = (r • x, 0) := by
      refine Prod.ext rfl ?_
      show r * 0 = 0
      ring
    rwa [h2] at h1
  · refine ⟨fun p => (w₁ (p.2.1, (1 - p.1) * p.2.2), p.2.2),
      (hw₁.comp (by fun_prop)).prodMk (by fun_prop), fun s => ⟨(hw₁.comp (by fun_prop)).prodMk
        (by fun_prop), fun r hr x => ?_, fun x hx => ?_⟩, fun x => ?_, fun x => ?_⟩
    · have h1 := hw₁h r hr (x.1, (1 - s) * x.2)
      have h2 : r • ((x.1, (1 - s) * x.2) : E × ℝ) = (r • x.1, (1 - s) * (r * x.2)) := by
        refine Prod.ext rfl ?_
        show r * ((1 - s) * x.2) = (1 - s) * (r * x.2)
        ring
      rw [h2] at h1
      exact Prod.ext h1 rfl
    · have h1 : w₁ (x.1, (1 - s) * x.2) = 0 := congrArg Prod.fst hx
      have h2 : x.2 = 0 := congrArg Prod.snd hx
      rw [h2, mul_zero] at h1
      exact Prod.ext (hw₁0 _ h1) h2
    · show (w₁ (x.1, (1 - 0) * x.2), x.2) = (w₁ x, x.2)
      rw [sub_zero, one_mul]
    · show (w₁ (x.1, (1 - 1) * x.2), x.2) = (w₁ (x.1, 0), x.2)
      rw [sub_self, zero_mul]

end Suspension

end OMA.H3mo


namespace OMA.H3mo

open Set Metric Topology Filter

section Commutative

lemma exists_circle_pow (k : ℤ) :
    ∃ p : ℂ → ℂ, Adm p ∧ ∀ z ∈ sphere (0 : ℂ) 1, p z = z ^ k := by
  have h0 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := by
    intro z hz h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  have hc : ContinuousOn (fun q : Unit × ℂ => q.2 ^ k) (univ ×ˢ sphere 0 1) :=
    continuousOn_snd.zpow₀ k fun q hq => Or.inl (h0 _ hq.2)
  obtain ⟨Φ, h1, h2, h3, -⟩ := exists_hom_ext (fun q : Unit × ℂ => q.2 ^ k) hc (C := 1) (by
    intro z x hx
    rw [mem_sphere_zero_iff_norm] at hx
    simp [norm_zpow, hx])
  refine ⟨fun x => Φ ((), x), adm_of_ext (h1.comp (by fun_prop)) (h2 ()) fun x hx => ?_, h3 ()⟩
  rw [h3 () x hx]
  exact zpow_ne_zero _ (h0 x hx)

lemma sim_circle_pow {f : ℂ → ℂ} (hf : Adm f) :
    ∃ k : ℤ, ∀ p : ℂ → ℂ, Adm p → (∀ z ∈ sphere (0 : ℂ) 1, p z = z ^ k) → Sim f p := by
  have hexp0 : ∀ θ : ℝ, (Circle.exp θ : ℂ) ≠ 0 := fun θ => Circle.coe_ne_zero _
  have hfe : ∀ θ : ℝ, f (Circle.exp θ) ≠ 0 := fun θ h => hexp0 θ (hf.nz _ h)
  let f' : C(ℝ, ℂ) := ⟨fun θ => f (Circle.exp θ), hf.cont.comp (by fun_prop)⟩
  obtain ⟨ℓ, ⟨hℓ0, hℓ⟩, huniq⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f'
    (a₀ := 0) (e₀ := Complex.log (f' 0)) (Complex.exp_log (hfe 0)) (fun θ => hfe θ)
  have hℓe : ∀ θ : ℝ, Complex.exp (ℓ θ) = f (Circle.exp θ) := fun θ => congrFun hℓ θ
  have hper : ∀ θ : ℝ, (Circle.exp (θ + 2 * Real.pi) : ℂ) = Circle.exp θ := fun θ => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ℓ (2 * Real.pi) = ℓ 0 + k * (2 * Real.pi * Complex.I) := by
    rw [← Complex.exp_eq_exp_iff_exists_int, hℓe, hℓe]
    have := hper 0
    rw [zero_add] at this
    rw [this]
  have hshift : ∀ θ : ℝ, ℓ (θ + 2 * Real.pi) = ℓ θ + k * (2 * Real.pi * Complex.I) := by
    let ℓ₂ : C(ℝ, ℂ) := ⟨fun θ => ℓ (θ + 2 * Real.pi) - k * (2 * Real.pi * Complex.I), by fun_prop⟩
    have h1 : ℓ₂ = ℓ := by
      refine huniq ℓ₂ ⟨?_, ?_⟩
      · show ℓ (0 + 2 * Real.pi) - k * (2 * Real.pi * Complex.I) = _
        rw [zero_add, hk, add_sub_cancel_right, hℓ0]
      · funext θ
        show Complex.exp (ℓ (θ + 2 * Real.pi) - k * (2 * Real.pi * Complex.I)) = f (Circle.exp θ)
        rw [Complex.exp_sub, hℓe, hper, Complex.exp_int_mul_two_pi_mul_I, div_one]
    intro θ
    have h2 : ℓ (θ + 2 * Real.pi) - k * (2 * Real.pi * Complex.I) = ℓ θ := DFunLike.congr_fun h1 θ
    rw [← h2]; ring
  let g : ℝ → ℂ := fun θ => ℓ θ - k * (θ * Complex.I)
  have hg : Continuous g := by fun_prop
  have hgper : Function.Periodic g (2 * Real.pi) := by
    intro θ
    show ℓ (θ + 2 * Real.pi) - k * (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = _
    rw [hshift]
    push_cast
    show _ = ℓ θ - k * (θ * Complex.I)
    ring
  let G : Circle → ℂ := fun z => g (Complex.arg z)
  have hGg : ∀ θ, G (Circle.exp θ) = g θ := by
    intro θ
    have h1 : Circle.exp (Complex.arg (Circle.exp θ)) = Circle.exp θ := Circle.exp_arg _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    show g (Complex.arg (Circle.exp θ)) = g θ
    rw [hm]
    exact hgper.int_mul m θ
  have hsurj : Function.Surjective Circle.exp := fun z => ⟨_, Circle.exp_arg z⟩
  have hG : Continuous G := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap hsurj).continuous_iff]
    exact hg.congr fun θ => (hGg θ).symm
  have hGf : ∀ z : Circle, Complex.exp (G z) * (z : ℂ) ^ k = f z := by
    intro z
    obtain ⟨θ, rfl⟩ := hsurj z
    rw [hGg, ← hℓe, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    show ℓ θ - k * (θ * Complex.I) + k * (θ * Complex.I) = ℓ θ
    ring
  refine ⟨k, fun p hp hpk => ?_⟩
  classical
  let G' : ℂ → ℂ := Function.extend Subtype.val (fun s : sphere (0 : ℂ) 1 => G ⟨s, s.2⟩) 0
  have hG's : ∀ s : sphere (0 : ℂ) 1, G' s = G ⟨s, s.2⟩ := fun s =>
    Subtype.val_injective.extend_apply _ _ s
  have hG'c : ContinuousOn G' (sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun s : sphere (0 : ℂ) 1 => G ⟨s, s.2⟩ := hG.comp (by
      exact continuous_induced_rng.mpr continuous_subtype_val)
    exact h1.congr fun s => (hG's s).symm
  have hz0 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := by
    intro z hz h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  refine sim_of_sphere hf hp (fun q => Complex.exp ((1 - q.1 : ℝ) * G' q.2) * q.2 ^ k) ?_ ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ (continuousOn_snd.zpow₀ k fun q hq => Or.inl (hz0 _ hq.2))
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ ?_)
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    · exact hG'c.comp continuousOn_snd fun q hq => hq.2
  · intro s _ z hz
    exact mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (hz0 z hz))
  · intro z hz
    show Complex.exp ((1 - 0 : ℝ) * G' z) * z ^ k = f z
    rw [sub_zero, Complex.ofReal_one, one_mul, hG's ⟨z, hz⟩]
    exact hGf ⟨z, hz⟩
  · intro z hz
    show Complex.exp ((1 - 1 : ℝ) * G' z) * z ^ k = p z
    rw [sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, hpk z hz]

/-- Composition of self maps is commutative up to homotopy. -/
def Comm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ f g : E → E, Adm f → Adm g → Sim (f ∘ g) (g ∘ f)

lemma comm_complex : Comm ℂ := by
  intro f g hf hg
  obtain ⟨k, hk⟩ := sim_circle_pow hf
  obtain ⟨l, hl⟩ := sim_circle_pow hg
  obtain ⟨p, hp, hpk⟩ := exists_circle_pow k
  obtain ⟨q, hq, hql⟩ := exists_circle_pow l
  have hs : ∀ m : ℤ, ∀ z ∈ sphere (0 : ℂ) 1, z ^ m ∈ sphere (0 : ℂ) 1 := by
    intro m z hz
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_zpow, hz, one_zpow]
  have h1 : p ∘ q = q ∘ p := by
    refine adm_ext_eq (hp.comp hq).hom (hq.comp hp).hom fun z hz => ?_
    show p (q z) = q (p z)
    rw [hql z hz, hpk z hz, hpk _ (hs l z hz), hql _ (hs k z hz), ← zpow_mul, ← zpow_mul, mul_comm]
  have h2 := (hk p hp hpk).comp (hl q hq hql)
  have h3 := (hl q hq hql).comp (hk p hp hpk)
  rw [h1] at h2
  exact h2.trans h3.symm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Comm.sus [FiniteDimensional ℝ E] (h : Comm E) (hd : 2 ≤ Module.finrank ℝ E) :
    Comm (E × ℝ) := by
  intro f g hf hg
  obtain ⟨w, hw, hfw⟩ := exists_sus rfl hd hf
  obtain ⟨w', hw', hgw⟩ := exists_sus rfl hd hg
  exact (hfw.comp hgw).trans ((h w w' hw hw').sus.trans (hgw.comp hfw).symm)

lemma Comm.equiv (h : Comm E) (L : E ≃L[ℝ] F) : Comm F := by
  intro f g hf hg
  have h1 := h (L.symm ∘ f ∘ L) (L.symm ∘ g ∘ L) ((adm_equiv L.symm).comp (hf.comp (adm_equiv L)))
    ((adm_equiv L.symm).comp (hg.comp (adm_equiv L)))
  have h2 := (Sim.refl (adm_equiv L)).comp (h1.comp (Sim.refl (adm_equiv L.symm)))
  have h3 : ∀ a b : F → F, (L : E → F) ∘ (((L.symm : F → E) ∘ a ∘ (L : E → F)) ∘
      ((L.symm : F → E) ∘ b ∘ (L : E → F))) ∘ (L.symm : F → E) = a ∘ b := by
    intro a b
    funext x
    simp
  rw [h3, h3] at h2
  exact h2

lemma comm_four [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4) : Comm E := by
  have h1 : Module.finrank ℝ (ℂ × ℝ) = 3 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  have h2 : Comm (ℂ × ℝ) := comm_complex.sus (by rw [Complex.finrank_real_complex])
  have h3 : Comm ((ℂ × ℝ) × ℝ) := h2.sus (by rw [h1]; norm_num)
  exact h3.equiv (ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, h1, Module.finrank_self, hd]))

end Commutative

end OMA.H3mo


namespace OMA.H3mo
open Set Metric Topology Filter

section Quat

/-- The Clifford action on pairs of quaternions. -/
noncomputable def cl (p : Quaternion ℝ × ℝ) (v : Quaternion ℝ × Quaternion ℝ) : Quaternion ℝ × Quaternion ℝ :=
  (-(p.2 • v.1) + star p.1 * v.2, p.1 * v.1 + p.2 • v.2)

noncomputable def nn (p : Quaternion ℝ × ℝ) : ℝ := √(‖p.1‖ ^ 2 + p.2 ^ 2)

lemma nn_nonneg (p : Quaternion ℝ × ℝ) : 0 ≤ nn p := Real.sqrt_nonneg _

lemma nn_sq (p : Quaternion ℝ × ℝ) : nn p ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma nn_pos {p : Quaternion ℝ × ℝ} (hp : p ≠ 0) : 0 < nn p := by
  refine lt_of_le_of_ne (nn_nonneg p) fun h => hp ?_
  have h1 := nn_sq p
  rw [← h] at h1
  have h2 : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2]
  have h3 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2]
  exact Prod.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
    (pow_eq_zero_iff two_ne_zero |>.mp h3)

lemma continuous_nn : Continuous nn := by
  unfold nn
  fun_prop

lemma star_mul_self_q (u : Quaternion ℝ) : star u * u = (‖u‖ ^ 2) • (1 : Quaternion ℝ) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  exact (Algebra.algebraMap_eq_smul_one (A := Quaternion ℝ) (‖u‖ ^ 2))

lemma self_mul_star_q (u : Quaternion ℝ) : u * star u = (‖u‖ ^ 2) • (1 : Quaternion ℝ) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  exact (Algebra.algebraMap_eq_smul_one (A := Quaternion ℝ) (‖u‖ ^ 2))

lemma cl_cl (p : Quaternion ℝ × ℝ) (v : Quaternion ℝ × Quaternion ℝ) :
    cl p (cl p v) = (nn p ^ 2) • v := by
  rw [nn_sq]
  obtain ⟨u, t⟩ := p
  obtain ⟨a, b⟩ := v
  have h1 : star u * (u * a) = (‖u‖ ^ 2) • a := by
    rw [← mul_assoc, star_mul_self_q, smul_mul_assoc, one_mul]
  have h2 : u * (star u * b) = (‖u‖ ^ 2) • b := by
    rw [← mul_assoc, self_mul_star_q, smul_mul_assoc, one_mul]
  refine Prod.ext ?_ ?_
  · show -(t • (-(t • a) + star u * b)) + star u * (u * a + t • b) = (‖u‖ ^ 2 + t ^ 2) • a
    rw [mul_add, h1, mul_smul_comm]
    module
  · show u * (-(t • a) + star u * b) + t • (u * a + t • b) = (‖u‖ ^ 2 + t ^ 2) • b
    rw [mul_add, h2, mul_neg, mul_smul_comm]
    module

lemma cl_add (p p' : Quaternion ℝ × ℝ) (r : ℝ) (v : Quaternion ℝ × Quaternion ℝ) :
    cl (p + r • p') v = cl p v + r • cl p' v := by
  obtain ⟨u, t⟩ := p
  obtain ⟨u', t'⟩ := p'
  obtain ⟨a, b⟩ := v
  refine Prod.ext ?_ ?_
  · show -((t + r * t') • a) + star (u + r • u') * b =
      -(t • a) + star u * b + r • (-(t' • a) + star u' * b)
    rw [star_add, Quaternion.star_smul, add_mul, smul_mul_assoc]
    module
  · show (u + r • u') * a + (t + r * t') • b = u * a + t • b + r • (u' * a + t' • b)
    rw [add_mul, smul_mul_assoc]
    module

lemma cl_vadd (p : Quaternion ℝ × ℝ) (v w : Quaternion ℝ × Quaternion ℝ) :
    cl p (v + w) = cl p v + cl p w := by
  obtain ⟨u, t⟩ := p
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := w
  refine Prod.ext ?_ ?_
  · show -(t • (a + a')) + star u * (b + b') = -(t • a) + star u * b + (-(t • a') + star u * b')
    rw [mul_add]; module
  · show u * (a + a') + t • (b + b') = u * a + t • b + (u * a' + t • b')
    rw [mul_add]; module

lemma cl_vsmul (p : Quaternion ℝ × ℝ) (r : ℝ) (v : Quaternion ℝ × Quaternion ℝ) :
    cl p (r • v) = r • cl p v := by
  obtain ⟨u, t⟩ := p
  obtain ⟨a, b⟩ := v
  refine Prod.ext ?_ ?_
  · show -(t • (r • a)) + star u * (r • b) = r • (-(t • a) + star u * b)
    rw [mul_smul_comm]; module
  · show u * (r • a) + t • (r • b) = r • (u * a + t • b)
    rw [mul_smul_comm]; module

lemma cl_mul (p : Quaternion ℝ × ℝ) (v : Quaternion ℝ × Quaternion ℝ) (c : Quaternion ℝ) :
    cl p (v.1 * c, v.2 * c) = ((cl p v).1 * c, (cl p v).2 * c) := by
  refine Prod.ext ?_ ?_
  · show -(p.2 • (v.1 * c)) + star p.1 * (v.2 * c) = (-(p.2 • v.1) + star p.1 * v.2) * c
    rw [add_mul, neg_mul, smul_mul_assoc, mul_assoc]
  · show p.1 * (v.1 * c) + p.2 • (v.2 * c) = (p.1 * v.1 + p.2 • v.2) * c
    rw [add_mul, smul_mul_assoc, mul_assoc]

lemma continuous_cl {Z : Type*} [TopologicalSpace Z] {p : Z → Quaternion ℝ × ℝ}
    {v : Z → Quaternion ℝ × Quaternion ℝ} (hp : Continuous p) (hv : Continuous v) :
    Continuous fun z => cl (p z) (v z) := by
  have h1 : Continuous fun z => star (p z).1 := continuous_star.comp hp.fst
  exact (((hp.snd.smul hv.fst).neg).add (h1.mul hv.snd)).prodMk
    ((hp.fst.mul hv.fst).add (hp.snd.smul hv.snd))

/-- Transport of quaternionic lines. -/
def Tr (f g : Quaternion ℝ × ℝ → Quaternion ℝ × ℝ) : Prop :=
  ∃ T : (Quaternion ℝ × ℝ) × (Quaternion ℝ × Quaternion ℝ) → Quaternion ℝ × Quaternion ℝ,
    Continuous T ∧
    (∀ x v c, T (x, (v.1 * c, v.2 * c)) = ((T (x, v)).1 * c, (T (x, v)).2 * c)) ∧
    ∀ x, x ≠ 0 → ∀ v, v ≠ 0 → cl (f x) v = nn (f x) • v →
      cl (g x) (T (x, v)) = nn (g x) • T (x, v) ∧ T (x, v) ≠ 0

lemma Tr.trans {f g k : Quaternion ℝ × ℝ → Quaternion ℝ × ℝ} (h : Tr f g) (h' : Tr g k) :
    Tr f k := by
  obtain ⟨T, hT, hTc, hTp⟩ := h
  obtain ⟨T', hT', hTc', hTp'⟩ := h'
  refine ⟨fun z => T' (z.1, T z), hT'.comp (continuous_fst.prodMk hT), ?_, ?_⟩
  · intro x v c
    show T' (x, T (x, (v.1 * c, v.2 * c))) = _
    rw [hTc, hTc']
  · intro x hx v hv hfv
    obtain ⟨h1, h2⟩ := hTp x hx v hv hfv
    exact hTp' x hx _ h2 h1

lemma tr_close {f g : Quaternion ℝ × ℝ → Quaternion ℝ × ℝ} (hg : Continuous g)
    (hf0 : ∀ x, x ≠ 0 → f x ≠ 0) (hg0 : ∀ x, x ≠ 0 → g x ≠ 0)
    (h : ∀ x, x ≠ 0 → ∀ r : ℝ, 0 < r → f x + r • g x ≠ 0) : Tr f g := by
  refine ⟨fun z => nn (g z.1) • z.2 + cl (g z.1) z.2, ?_, ?_, ?_⟩
  · exact ((continuous_nn.comp (hg.comp continuous_fst)).smul continuous_snd).add
      (continuous_cl (hg.comp continuous_fst) continuous_snd)
  · intro x v c
    show nn (g x) • ((v.1 * c, v.2 * c) : Quaternion ℝ × Quaternion ℝ) + cl (g x) (v.1 * c, v.2 * c) = _
    rw [cl_mul]
    refine Prod.ext ?_ ?_
    · show nn (g x) • (v.1 * c) + (cl (g x) v).1 * c = (nn (g x) • v.1 + (cl (g x) v).1) * c
      rw [add_mul, smul_mul_assoc]
    · show nn (g x) • (v.2 * c) + (cl (g x) v).2 * c = (nn (g x) • v.2 + (cl (g x) v).2) * c
      rw [add_mul, smul_mul_assoc]
  · intro x hx v hv hfv
    constructor
    · show cl (g x) (nn (g x) • v + cl (g x) v) = nn (g x) • (nn (g x) • v + cl (g x) v)
      rw [cl_vadd, cl_vsmul, cl_cl, smul_add, smul_smul, ← sq, add_comm]
    · intro h0
      have h1 : cl (g x) v = -(nn (g x) • v) := by
        have h0' : nn (g x) • v + cl (g x) v = 0 := h0
        exact (neg_eq_of_add_eq_zero_right h0').symm
      have hfp := nn_pos (hf0 x hx)
      have hgp := nn_pos (hg0 x hx)
      set r := nn (f x) / nn (g x) with hr
      have hrp : 0 < r := div_pos hfp hgp
      have h2 : cl (f x + r • g x) v = 0 := by
        rw [cl_add, hfv, h1, smul_neg, smul_smul, hr, div_mul_cancel₀ _ hgp.ne', add_neg_cancel]
      have h3 := cl_cl (f x + r • g x) v
      rw [h2] at h3
      have h4 : cl (f x + r • g x) 0 = 0 := by
        have := cl_vsmul (f x + r • g x) 0 0
        simpa using this
      rw [h4] at h3
      have h5 := nn_pos (h x hx r hrp)
      rcases smul_eq_zero.mp h3.symm with h6 | h6
      · exact (pow_pos h5 2).ne' h6
      · exact hv h6

lemma Sim.tr {f g : Quaternion ℝ × ℝ → Quaternion ℝ × ℝ} (h : Sim f g) : Tr f g := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  have key : Tr (fun x => H (0, x)) (fun x => H (1, x)) ∧
      Tr (fun x => H (1, x)) (fun x => H (0, x)) := by
    refine (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂
      (fun s t => Tr (fun x => H (s, x)) (fun x => H (t, x)) ∧
        Tr (fun x => H (t, x)) (fun x => H (s, x)))
      ?_ ?_ ?_ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · intro s _
      obtain ⟨c, hc, hcl⟩ := (hA s).exists_lower
      have h2 : ∀ᶠ t in 𝓝 s, ∀ x ∈ sphere (0 : Quaternion ℝ × ℝ) 1, ‖H (t, x) - H (s, x)‖ < c := by
        refine (isCompact_sphere (0 : Quaternion ℝ × ℝ) 1).eventually_forall_of_forall_eventually ?_
        intro x _
        have h3 : ContinuousAt (fun z : ℝ × (Quaternion ℝ × ℝ) => ‖H (z.1, z.2) - H (s, z.2)‖)
            (s, x) := by
          have h4 : Continuous fun z : ℝ × (Quaternion ℝ × ℝ) => ‖H (z.1, z.2) - H (s, z.2)‖ :=
            ((hH.comp (continuous_fst.prodMk continuous_snd)).sub
              (hH.comp (continuous_const.prodMk continuous_snd))).norm
          exact h4.continuousAt
        refine h3.eventually (gt_mem_nhds ?_)
        show ‖H (s, x) - H (s, x)‖ < c
        rw [sub_self, norm_zero]
        exact hc
      refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [h2] with t ht
      have h3 : ∀ x : Quaternion ℝ × ℝ, x ≠ 0 → ‖H (t, x) - H (s, x)‖ < ‖H (s, x)‖ := by
        intro x hx
        have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have h4 := ht (‖x‖⁻¹ • x) (by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxp.ne'])
        have h5 : ∀ r, H (r, ‖x‖⁻¹ • x) = ‖x‖⁻¹ • H (r, x) := fun r =>
          (hA r).hom _ (inv_nonneg.mpr hxp.le) x
        rw [h5, h5, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hxp] at h4
        have h6 := hcl x
        linarith
      have h4 : ∀ r, ∀ x, x ≠ 0 → H (r, x) ≠ 0 := fun r x hx h => hx ((hA r).nz x h)
      constructor
      · refine tr_close (hA t).cont (h4 s) (h4 t) fun x hx r hr h5 => ?_
        have h6 : H (s, x) = -(r • H (t, x)) := eq_neg_of_add_eq_zero_left h5
        have h7 : H (t, x) - H (s, x) = -((1 + r⁻¹) • H (s, x)) := by
          have h8 : H (t, x) = -(r⁻¹ • H (s, x)) := by
            rw [h6, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          rw [h8]; module
        have h9 := h3 x hx
        rw [h7, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)] at h9
        have h10 : 0 < r⁻¹ := inv_pos.mpr hr
        nlinarith [norm_nonneg (H (s, x))]
      · refine tr_close (hA s).cont (h4 t) (h4 s) fun x hx r hr h5 => ?_
        have h6 : H (t, x) = -(r • H (s, x)) := eq_neg_of_add_eq_zero_left h5
        have h7 : H (t, x) - H (s, x) = -((1 + r) • H (s, x)) := by
          rw [h6]; module
        have h9 := h3 x hx
        rw [h7, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)] at h9
        nlinarith [norm_nonneg (H (s, x))]
    · rintro s t r - - - ⟨h2, h3⟩ ⟨h4, h5⟩
      exact ⟨h2.trans h4, h5.trans h3⟩
    · rintro s t - - ⟨h2, h3⟩
      exact ⟨h3, h2⟩
  have h2 : (fun x => H (0, x)) = f := funext h0
  have h3 : (fun x => H (1, x)) = g := funext h1
  rw [h2, h3] at key
  exact key.1

/-- Multiplication by nonzero quaternions is homotopic to the identity. -/
lemma sim_mul {a b : Quaternion ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Sim (fun u : Quaternion ℝ => b * u * a) id := by
  have hr : 1 < Module.rank ℝ (Quaternion ℝ) := by
    rw [Quaternion.rank_eq_four]; norm_num
  have hc := isPathConnected_compl_singleton_of_one_lt_rank hr (0 : Quaternion ℝ)
  have h1 : (1 : Quaternion ℝ) ∈ ({0}ᶜ : Set (Quaternion ℝ)) := one_ne_zero
  obtain ⟨γ, hγ⟩ := hc.joinedIn b hb 1 h1
  obtain ⟨δ, hδ⟩ := hc.joinedIn a ha 1 h1
  have hγ' : ∀ s, γ.extend s ≠ 0 := fun s => hγ (projIcc 0 1 zero_le_one s)
  have hδ' : ∀ s, δ.extend s ≠ 0 := fun s => hδ (projIcc 0 1 zero_le_one s)
  refine ⟨fun z => γ.extend z.1 * z.2 * δ.extend z.1, ?_, ?_, ?_, ?_⟩
  · exact ((γ.continuous_extend.comp continuous_fst).mul continuous_snd).mul
      (δ.continuous_extend.comp continuous_fst)
  · intro s
    refine ⟨by fun_prop, fun r _ x => ?_, fun x hx => ?_⟩
    · show γ.extend s * (r • x) * δ.extend s = r • (γ.extend s * x * δ.extend s)
      rw [mul_smul_comm, smul_mul_assoc]
    · rcases mul_eq_zero.mp hx with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 (hγ' s)
        · exact h3
      · exact absurd h2 (hδ' s)
  · intro x
    show γ.extend 0 * x * δ.extend 0 = b * x * a
    rw [γ.extend_zero, δ.extend_zero]
  · intro x
    show γ.extend 1 * x * δ.extend 1 = x
    rw [γ.extend_one, δ.extend_one, one_mul, mul_one]

/-- Desuspension for quaternions. -/
lemma quat_desusp {α : Quaternion ℝ → Quaternion ℝ} (hα : Adm α) (h : Sim id (Sus α)) :
    Sim α id := by
  obtain ⟨T, hT, hTc, hTp⟩ := h.tr
  let s₀ : Quaternion ℝ × ℝ → Quaternion ℝ × Quaternion ℝ :=
    fun x => ((nn x - x.2) • (1 : Quaternion ℝ), x.1)
  let s₁ : Quaternion ℝ × ℝ → Quaternion ℝ × Quaternion ℝ :=
    fun x => (star x.1, (nn x + x.2) • (1 : Quaternion ℝ))
  have hs₀c : Continuous s₀ :=
    ((continuous_nn.sub continuous_snd).smul continuous_const).prodMk continuous_fst
  have hs₁c : Continuous s₁ :=
    (continuous_star.comp continuous_fst).prodMk
      ((continuous_nn.add continuous_snd).smul continuous_const)
  have hs₀ : ∀ x, cl x (s₀ x) = nn x • s₀ x := by
    intro x
    have h1 := nn_sq x
    refine Prod.ext ?_ ?_
    · show -(x.2 • ((nn x - x.2) • (1 : Quaternion ℝ))) + star x.1 * x.1 =
        nn x • ((nn x - x.2) • (1 : Quaternion ℝ))
      rw [star_mul_self_q, smul_smul, smul_smul, ← neg_smul, ← add_smul]
      congr 1
      nlinarith
    · show x.1 * ((nn x - x.2) • (1 : Quaternion ℝ)) + x.2 • x.1 = nn x • x.1
      rw [mul_smul_comm, mul_one]; module
  have hs₁ : ∀ x, cl x (s₁ x) = nn x • s₁ x := by
    intro x
    have h1 := nn_sq x
    refine Prod.ext ?_ ?_
    · show -(x.2 • star x.1) + star x.1 * ((nn x + x.2) • (1 : Quaternion ℝ)) = nn x • star x.1
      rw [mul_smul_comm, mul_one]; module
    · show x.1 * star x.1 + x.2 • ((nn x + x.2) • (1 : Quaternion ℝ)) =
        nn x • ((nn x + x.2) • (1 : Quaternion ℝ))
      rw [self_mul_star_q, smul_smul, smul_smul, ← add_smul]
      congr 1
      nlinarith
  let a : Quaternion ℝ × ℝ → Quaternion ℝ := fun x => (T (x, s₀ x)).1
  let b : Quaternion ℝ × ℝ → Quaternion ℝ := fun x => (T (x, s₁ x)).2
  have hac : Continuous a := (hT.comp (continuous_id.prodMk hs₀c)).fst
  have hbc : Continuous b := (hT.comp (continuous_id.prodMk hs₁c)).snd
  have ha0 : ∀ x : Quaternion ℝ × ℝ, x ≠ 0 → x.2 ≤ 0 → a x ≠ 0 := by
    intro x hx ht h1
    have hn := nn_pos hx
    have h2 : s₀ x ≠ 0 := by
      intro h3
      have h4 : (nn x - x.2) • (1 : Quaternion ℝ) = 0 := congrArg Prod.fst h3
      rcases smul_eq_zero.mp h4 with h5 | h5
      · linarith
      · exact one_ne_zero h5
    obtain ⟨h3, h4⟩ := hTp x hx (s₀ x) h2 (hs₀ x)
    have h5 : -(x.2 • a x) + star (α x.1) * (T (x, s₀ x)).2 = nn (Sus α x) • a x :=
      congrArg Prod.fst h3
    have h6 : α x.1 * a x + x.2 • (T (x, s₀ x)).2 = nn (Sus α x) • (T (x, s₀ x)).2 :=
      congrArg Prod.snd h3
    have h7 : (T (x, s₀ x)).2 ≠ 0 := fun h8 => h4 (Prod.ext h1 h8)
    have h8 : Sus α x ≠ 0 := fun h9 => hx (hα.sus.nz x h9)
    have h9 := nn_pos h8
    rw [h1, mul_zero, zero_add] at h6
    have h10 : (x.2 - nn (Sus α x)) • (T (x, s₀ x)).2 = 0 := by rw [sub_smul, h6, sub_self]
    rcases smul_eq_zero.mp h10 with h11 | h11
    · linarith
    · exact h7 h11
  have hb0 : ∀ x : Quaternion ℝ × ℝ, x ≠ 0 → 0 ≤ x.2 → b x ≠ 0 := by
    intro x hx ht h1
    have hn := nn_pos hx
    have h2 : s₁ x ≠ 0 := by
      intro h3
      have h4 : (nn x + x.2) • (1 : Quaternion ℝ) = 0 := congrArg Prod.snd h3
      rcases smul_eq_zero.mp h4 with h5 | h5
      · linarith
      · exact one_ne_zero h5
    obtain ⟨h3, h4⟩ := hTp x hx (s₁ x) h2 (hs₁ x)
    have h5 : -(x.2 • (T (x, s₁ x)).1) + star (α x.1) * b x = nn (Sus α x) • (T (x, s₁ x)).1 :=
      congrArg Prod.fst h3
    have h7 : (T (x, s₁ x)).1 ≠ 0 := fun h8 => h4 (Prod.ext h8 h1)
    have h8 : Sus α x ≠ 0 := fun h9 => hx (hα.sus.nz x h9)
    have h9 := nn_pos h8
    rw [h1, mul_zero, add_zero] at h5
    have h10 : (nn (Sus α x) + x.2) • (T (x, s₁ x)).1 = 0 := by
      rw [add_smul, ← h5]; module
    rcases smul_eq_zero.mp h10 with h11 | h11
    · linarith
    · exact h7 h11
  have hpt : ∀ u : Quaternion ℝ, ‖u‖ = 1 → ∀ r t : ℝ, (r ≠ 0 ∨ t ≠ 0) →
      ((r • u, t) : Quaternion ℝ × ℝ) ≠ 0 := by
    intro u hu r t hrt h1
    have h2 : r • u = 0 := congrArg Prod.fst h1
    have h3 : t = 0 := congrArg Prod.snd h1
    rcases hrt with h4 | h4
    · rcases smul_eq_zero.mp h2 with h5 | h5
      · exact h4 h5
      · rw [h5, norm_zero] at hu; exact zero_ne_one hu
    · exact h4 h3
  have hformula : ∀ u : Quaternion ℝ, ‖u‖ = 1 → α u = ‖α u‖ • (b (u, 0) * u * (a (u, 0))⁻¹) := by
    intro u hu
    have hu1 : star u * u = 1 := by rw [star_mul_self_q, hu]; simp
    have hu2 : u * star u = 1 := by rw [self_mul_star_q, hu]; simp
    have hx : ((u, 0) : Quaternion ℝ × ℝ) ≠ 0 := by
      have := hpt u hu 1 0 (Or.inl one_ne_zero)
      rwa [one_smul] at this
    have hnu : ∀ w : Quaternion ℝ, nn (w, 0) = ‖w‖ := by
      intro w
      show √(‖w‖ ^ 2 + (0 : ℝ) ^ 2) = ‖w‖
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg w)]
    have h1 : s₀ (u, 0) = (1, u) := by
      show ((nn (u, 0) - 0) • (1 : Quaternion ℝ), u) = (1, u)
      rw [hnu, hu, sub_zero, one_smul]
    have h2 : s₁ (u, 0) = ((s₀ (u, 0)).1 * star u, (s₀ (u, 0)).2 * star u) := by
      rw [h1]
      show (star u, (nn (u, 0) + 0) • (1 : Quaternion ℝ)) = (1 * star u, u * star u)
      rw [hnu, hu, hu2, add_zero, one_smul, one_mul]
    have h3 : b (u, 0) = (T ((u, 0), s₀ (u, 0))).2 * star u := by
      show (T ((u, 0), s₁ (u, 0))).2 = _
      rw [h2, hTc]
    have h4 : s₀ (u, 0) ≠ 0 := by
      rw [h1]; intro h5; exact one_ne_zero (congrArg Prod.fst h5)
    obtain ⟨h5, -⟩ := hTp (u, 0) hx (s₀ (u, 0)) h4 (hs₀ (u, 0))
    have h6 : α u * a (u, 0) + (0 : ℝ) • (T ((u, 0), s₀ (u, 0))).2 =
      nn (α u, 0) • (T ((u, 0), s₀ (u, 0))).2 := congrArg Prod.snd h5
    rw [zero_smul, add_zero, hnu] at h6
    have h7 : (T ((u, 0), s₀ (u, 0))).2 = b (u, 0) * u := by
      rw [h3, mul_assoc, hu1, mul_one]
    rw [h7] at h6
    have h8 := ha0 (u, 0) hx le_rfl
    rw [← smul_mul_assoc, ← h6, mul_assoc, mul_inv_cancel₀ h8, mul_one]
  have ha1 : a (0, -1) ≠ 0 := ha0 (0, -1) (by
    intro h1
    have h2 : (-1 : ℝ) = 0 := congrArg Prod.snd h1
    norm_num at h2) (by norm_num)
  have hb1 : b (0, 1) ≠ 0 := hb0 (0, 1) (by
    intro h1
    have h2 : (1 : ℝ) = 0 := congrArg Prod.snd h1
    norm_num at h2) (by norm_num)
  have hlast := sim_mul (inv_ne_zero ha1) hb1
  refine Sim.trans ?_ hlast
  refine sim_of_sphere hα hlast.left
    (fun z => ((1 - z.1) * ‖α z.2‖ + z.1) •
      (b ((1 - z.1) • z.2, z.1) * z.2 * (a ((1 - z.1) • z.2, -z.1))⁻¹)) ?_ ?_ ?_ ?_
  · have h1 : Continuous fun z : ℝ × Quaternion ℝ => b ((1 - z.1) • z.2, z.1) :=
      hbc.comp (((continuous_const.sub continuous_fst).smul continuous_snd).prodMk continuous_fst)
    have h2 : Continuous fun z : ℝ × Quaternion ℝ => a ((1 - z.1) • z.2, -z.1) :=
      hac.comp (((continuous_const.sub continuous_fst).smul continuous_snd).prodMk
        continuous_fst.neg)
    have h3 : Continuous fun z : ℝ × Quaternion ℝ => (1 - z.1) * ‖α z.2‖ + z.1 :=
      ((continuous_const.sub continuous_fst).mul (hα.cont.comp continuous_snd).norm).add
        continuous_fst
    refine h3.continuousOn.smul ((h1.mul continuous_snd).continuousOn.mul
      (h2.continuousOn.inv₀ ?_))
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    have hu' : ‖u‖ = 1 := by simpa using hu
    refine ha0 _ (hpt u hu' _ _ ?_) (by simpa using hs.1)
    by_cases h4 : s = 0
    · left; rw [h4]; norm_num
    · right; exact neg_ne_zero.mpr h4
  · intro s hs u hu
    have hu' : ‖u‖ = 1 := by simpa using hu
    have hu0 : u ≠ 0 := by
      intro h1; rw [h1, norm_zero] at hu'; exact zero_ne_one hu'
    have h1 : 0 < ‖α u‖ := norm_pos_iff.mpr fun h => hu0 (hα.nz u h)
    have h2 : 0 < (1 - s) * ‖α u‖ + s := by
      rcases eq_or_lt_of_le hs.1 with h3 | h3
      · rw [← h3]; linarith
      · have := mul_nonneg (sub_nonneg.mpr hs.2) h1.le
        linarith
    have h5 : (1 - s) ≠ 0 ∨ s ≠ 0 := by
      by_cases h4 : s = 0
      · left; rw [h4]; norm_num
      · right; exact h4
    have h6 : (1 - s) ≠ 0 ∨ -s ≠ 0 := h5.imp id neg_ne_zero.mpr
    exact smul_ne_zero h2.ne' (mul_ne_zero (mul_ne_zero (hb0 _ (hpt u hu' _ _ h5) hs.1) hu0)
      (inv_ne_zero (ha0 _ (hpt u hu' _ _ h6) (by simpa using hs.1))))
  · intro u hu
    have hu' : ‖u‖ = 1 := by simpa using hu
    show ((1 - 0) * ‖α u‖ + 0) • (b ((1 - (0 : ℝ)) • u, 0) * u * (a ((1 - (0 : ℝ)) • u, -0))⁻¹) = α u
    rw [sub_zero, one_mul, add_zero, one_smul, neg_zero]
    exact (hformula u hu').symm
  · intro u hu
    show ((1 - 1) * ‖α u‖ + 1) • (b ((1 - (1 : ℝ)) • u, 1) * u * (a ((1 - (1 : ℝ)) • u, -1))⁻¹) =
      b (0, 1) * u * (a (0, -1))⁻¹
    rw [sub_self, zero_mul, zero_add, one_smul, zero_smul]

end Quat

/-- Desuspension in dimension four. -/
lemma desusp_four {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 4) {α : E → E} (hα : Adm α) (h : Sim id (Sus α)) : Sim α id := by
  let L : E ≃L[ℝ] Quaternion ℝ := ContinuousLinearEquiv.ofFinrankEq
    (hd.trans Quaternion.finrank_eq_four.symm)
  have hL := adm_equiv L
  have hL' := adm_equiv L.symm
  have h1 : Adm ((L : E → Quaternion ℝ) ∘ α ∘ (L.symm : Quaternion ℝ → E)) := hL.comp (hα.comp hL')
  have h2 : Sim id (Sus ((L : E → Quaternion ℝ) ∘ α ∘ (L.symm : Quaternion ℝ → E))) := by
    have h3 := (Sim.refl hL.sus).comp (h.comp (Sim.refl hL'.sus))
    have h4 : Sus (L : E → Quaternion ℝ) ∘ id ∘ Sus (L.symm : Quaternion ℝ → E) = id := by
      rw [Function.id_comp, ← sus_comp, L.self_comp_symm, sus_id]
    rw [h4] at h3
    rwa [sus_comp, sus_comp]
  have h3 := (Sim.refl hL').comp ((quat_desusp h1 h2).comp (Sim.refl hL))
  have h4 : (L.symm : Quaternion ℝ → E) ∘ ((L : E → Quaternion ℝ) ∘ α ∘ (L.symm : Quaternion ℝ → E)) ∘
      (L : E → Quaternion ℝ) = α := by
    funext x; simp
  have h5 : (L.symm : Quaternion ℝ → E) ∘ id ∘ (L : E → Quaternion ℝ) = id := by
    funext x; simp
  rwa [h4, h5] at h3

end OMA.H3mo

namespace OMA.H3mo
open Set Metric Topology Filter

section HtySec

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ F] in
/-- Homotopy of nowhere zero maps. -/
def Hty (f g : Z → F) : Prop :=
  ∃ H : ℝ × Z → F, Continuous H ∧ (∀ s z, H (s, z) ≠ 0) ∧ (∀ z, H (0, z) = f z) ∧
    ∀ z, H (1, z) = g z

omit [NormedSpace ℝ F] in
lemma Hty.symm {f g : Z → F} (h : Hty f g) : Hty g f := by
  obtain ⟨H, hH, hn, h0, h1⟩ := h
  refine ⟨fun p => H (1 - p.1, p.2), hH.comp (by fun_prop), fun s z => hn _ _, fun z => ?_,
    fun z => ?_⟩
  · show H (1 - 0, z) = g z
    rw [sub_zero, h1]
  · show H (1 - 1, z) = f z
    rw [sub_self, h0]

omit [NormedSpace ℝ F] in
lemma Hty.trans {f g k : Z → F} (h : Hty f g) (h' : Hty g k) : Hty f k := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  obtain ⟨H', hH', hA', h0', h1'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else H' (2 * p.1 - 1, p.2), ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hH.comp (by fun_prop)) (hH'.comp (by fun_prop)) continuous_fst
      continuous_const ?_
    rintro ⟨s, x⟩ hs
    have hs' : s = 1 / 2 := hs
    subst hs'
    show H (2 * (1 / 2), x) = H' (2 * (1 / 2) - 1, x)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, h1, sub_self, h0']
  · intro s z
    by_cases hs : s ≤ 1 / 2
    · simpa only [if_pos hs] using hA (2 * s) z
    · simpa only [if_neg hs] using hA' (2 * s - 1) z
  · intro x
    show (if (0 : ℝ) ≤ 1 / 2 then H (2 * 0, x) else H' (2 * 0 - 1, x)) = f x
    rw [if_pos (by norm_num), mul_zero, h0]
  · intro x
    show (if (1 : ℝ) ≤ 1 / 2 then H (2 * 1, x) else H' (2 * 1 - 1, x)) = k x
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, h1']

omit [NormedSpace ℝ F] in
lemma Hty.comp_right {f g : Z → F} (h : Hty f g) {φ : Z' → Z} (hφ : Continuous φ) :
    Hty (f ∘ φ) (g ∘ φ) := by
  obtain ⟨H, hH, hn, h0, h1⟩ := h
  exact ⟨fun p => H (p.1, φ p.2), hH.comp (by fun_prop), fun s z => hn _ _, fun z => h0 _,
    fun z => h1 _⟩

lemma Hty.comp_left {φ : F → G} (hφ : Adm φ) {f g : Z → F} (h : Hty f g) :
    Hty (φ ∘ f) (φ ∘ g) := by
  obtain ⟨H, hH, hn, h0, h1⟩ := h
  refine ⟨fun p => φ (H p), hφ.cont.comp hH, fun s z h2 => hn s z (hφ.nz _ h2), fun z => ?_,
    fun z => ?_⟩
  · show φ (H (0, z)) = φ (f z)
    rw [h0]
  · show φ (H (1, z)) = φ (g z)
    rw [h1]

lemma Sim.hty {φ ψ : F → G} (h : Sim φ ψ) {f : Z → F} (hf : Continuous f) (hn : ∀ z, f z ≠ 0) :
    Hty (φ ∘ f) (ψ ∘ f) := by
  obtain ⟨H, hH, hA, h0, h1⟩ := h
  exact ⟨fun p => H (p.1, f p.2), hH.comp (by fun_prop), fun s z h2 => hn z ((hA s).nz _ h2),
    fun z => h0 _, fun z => h1 _⟩

lemma hty_line {f g : Z → F} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • f z + s • g z ≠ 0) : Hty f g := by
  refine ⟨fun p => (1 - max 0 (min p.1 1)) • f p.2 + max 0 (min p.1 1) • g p.2, by fun_prop,
    fun s z => h z _ (clamp_mem s), fun z => ?_, fun z => ?_⟩
  · show (1 - max 0 (min (0 : ℝ) 1)) • f z + max 0 (min (0 : ℝ) 1) • g z = f z
    simp
  · show (1 - max 0 (min (1 : ℝ) 1)) • f z + max 0 (min (1 : ℝ) 1) • g z = g z
    simp

omit [NormedSpace ℝ F] in
lemma homotopic_hty {Y : Type} [TopologicalSpace Y] {h h' : C(Z, Y)} (hh : h.Homotopic h')
    {φ : Y → F} (hφ : Continuous φ) (hn : ∀ y, φ y ≠ 0) :
    Hty (fun z => φ (h z)) (fun z => φ (h' z)) := by
  obtain ⟨H⟩ := hh
  refine ⟨fun p => φ (H (projIcc 0 1 zero_le_one p.1, p.2)), ?_, fun s z => hn _, fun z => ?_,
    fun z => ?_⟩
  · exact hφ.comp (H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      continuous_snd))
  · show φ (H (projIcc 0 1 zero_le_one 0, z)) = φ (h z)
    rw [projIcc_left]
    exact congrArg φ (H.apply_zero z)
  · show φ (H (projIcc 0 1 zero_le_one 1, z)) = φ (h' z)
    rw [projIcc_right]
    exact congrArg φ (H.apply_one z)

end HtySec

section Stereo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inverse stereographic projection. -/
noncomputable def st (y : E) : E × ℝ := (1 + ‖y‖ ^ 2)⁻¹ • ((2 : ℝ) • y, 1 - ‖y‖ ^ 2)

lemma continuous_st : Continuous (st : E → E × ℝ) := by
  unfold st
  have h : Continuous fun y : E => (1 + ‖y‖ ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun y : E => 1 + ‖y‖ ^ 2).inv₀ fun y => by positivity
  exact h.smul (by fun_prop)

lemma st_ne_zero (y : E) : st y ≠ 0 := by
  intro h
  have h1 : (1 + ‖y‖ ^ 2)⁻¹ ≠ 0 := by positivity
  rcases smul_eq_zero.mp h with h2 | h2
  · exact h1 h2
  · have h3 : (2 : ℝ) • y = 0 := congrArg Prod.fst h2
    have h4 : 1 - ‖y‖ ^ 2 = 0 := congrArg Prod.snd h2
    have h5 : y = 0 := (smul_eq_zero.mp h3).resolve_left two_ne_zero
    rw [h5, norm_zero] at h4
    norm_num at h4

lemma st_snd (y : E) : (st y).2 = (1 + ‖y‖ ^ 2)⁻¹ * (1 - ‖y‖ ^ 2) := rfl

lemma st_fst (y : E) : (st y).1 = ((1 + ‖y‖ ^ 2)⁻¹ * 2) • y := by
  show (1 + ‖y‖ ^ 2)⁻¹ • ((2 : ℝ) • y) = _
  rw [smul_smul]

lemma st_far {y : E} (hy : 0 < ‖y‖) : ‖st y - ((0 : E), (-1 : ℝ))‖ ≤ 2 / ‖y‖ := by
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  rw [Prod.norm_def, max_le_iff]
  constructor
  · show ‖(st y).1 - 0‖ ≤ _
    rw [sub_zero, st_fst, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_le_iff₀ h0, mul_div_assoc', le_div_iff₀ hy]
    nlinarith
  · show ‖(st y).2 - (-1)‖ ≤ _
    have h1 : (st y).2 - (-1) = (1 + ‖y‖ ^ 2)⁻¹ * 2 := by
      rw [st_snd]; field_simp; ring
    rw [h1, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h0, mul_div_assoc',
      le_div_iff₀ hy]
    nlinarith [sq_nonneg (‖y‖ - 1)]

/-- Extension of a proper map to the one point compactification. -/
lemma ext_continuous {Z : Type} [TopologicalSpace Z] {U : Set Z} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) {φ : Z → E}
    (hφ : ContinuousOn φ U) (hcl : ∀ R : ℝ, IsClosed {z | z ∈ U ∧ ‖φ z‖ ≤ R}) :
    Continuous fun z => if z ∈ U then st (φ z) else ((0 : E), (-1 : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ U
  · have h1 : ContinuousAt (fun z => st (φ z)) z :=
      continuous_st.continuousAt.comp (hφ.continuousAt (hU.mem_nhds hz))
    refine h1.congr ?_
    filter_upwards [hU.mem_nhds hz] with z' hz'
    rw [if_pos hz']
  · rw [Metric.continuousAt_iff']
    intro ε hε
    have h1 : z ∉ {z | z ∈ U ∧ ‖φ z‖ ≤ 2 / ε + 1} := fun h => hz h.1
    filter_upwards [(hcl (2 / ε + 1)).isOpen_compl.mem_nhds h1] with z' hz'
    rw [if_neg hz]
    by_cases h2 : z' ∈ U
    · rw [if_pos h2, dist_eq_norm]
      have h3 : 2 / ε + 1 < ‖φ z'‖ := by
        by_contra hlt
        exact hz' ⟨h2, not_lt.mp hlt⟩
      have h4 : 0 < 2 / ε := by positivity
      have h5 : 0 < ‖φ z'‖ := by linarith
      refine (st_far h5).trans_lt ?_
      rw [div_lt_iff₀ h5]
      have h6 : 2 / ε * ε = 2 := div_mul_cancel₀ _ hε.ne'
      nlinarith
    · rw [if_neg h2, dist_self]
      exact hε

/-- The collapse of a chart ball. -/
lemma exists_collapse {M : Type} [TopologicalSpace M] [T2Space M] [ProperSpace E] (χ : E → M)
    (hχ : IsOpenEmbedding χ) : ∃ c : M → E × ℝ, Continuous c ∧ (∀ m, c m ≠ 0) ∧
      (∀ y, c (χ y) = st y) ∧ ∀ m, m ∉ range χ → c m = ((0 : E), (-1 : ℝ)) := by
  classical
  let e := hχ.toOpenPartialHomeomorph χ
  have hinv : ∀ y, e.symm (χ y) = y := fun y => hχ.toOpenPartialHomeomorph_left_inv χ
  have hcont : ContinuousOn e.symm (range χ) := by
    have h1 : e.target = range χ := hχ.toOpenPartialHomeomorph_target χ
    rw [← h1]
    exact e.continuousOn_symm
  refine ⟨fun m => if m ∈ range χ then st (e.symm m) else ((0 : E), (-1 : ℝ)),
    ext_continuous hχ.isOpen_range hcont fun R => ?_, fun m => ?_, fun y => ?_, fun m hm => ?_⟩
  · have h1 : {z | z ∈ range χ ∧ ‖e.symm z‖ ≤ R} = χ '' closedBall 0 R := by
      ext z
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        rw [hinv] at hy
        exact ⟨y, by simpa using hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨mem_range_self y, by rw [hinv]; simpa using hy⟩
    rw [h1]
    exact ((isCompact_closedBall (0 : E) R).image hχ.continuous).isClosed
  · show (if m ∈ range χ then st (e.symm m) else ((0 : E), (-1 : ℝ))) ≠ 0
    split_ifs
    · exact st_ne_zero _
    · intro h
      have h1 : (-1 : ℝ) = 0 := congrArg Prod.snd h
      norm_num at h1
  · show (if χ y ∈ range χ then st (e.symm (χ y)) else ((0 : E), (-1 : ℝ))) = st y
    rw [if_pos (mem_range_self y), hinv]
  · exact if_neg hm

/-- Stereographic projection on the upper half. -/
noncomputable def kp (x : E × ℝ) : E := (√(‖x.1‖ ^ 2 + x.2 ^ 2) + |x.2|)⁻¹ • x.1

omit [NormedSpace ℝ E] in
lemma kp_den {x : E × ℝ} (hx : x ≠ 0) : 0 < √(‖x.1‖ ^ 2 + x.2 ^ 2) + |x.2| := by
  by_cases h : x.2 = 0
  · have h1 : x.1 ≠ 0 := fun h1 => hx (Prod.ext h1 h)
    have h2 : 0 < ‖x.1‖ := norm_pos_iff.mpr h1
    have h3 : 0 < √(‖x.1‖ ^ 2 + x.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have := abs_nonneg x.2
    linarith
  · have h1 : 0 < |x.2| := abs_pos.mpr h
    have := Real.sqrt_nonneg (‖x.1‖ ^ 2 + x.2 ^ 2)
    linarith

lemma kp_smul {r : ℝ} (hr : 0 < r) (x : E × ℝ) : kp (r • x) = kp x := by
  unfold kp
  have h1 : √(‖(r • x).1‖ ^ 2 + (r • x).2 ^ 2) = r * √(‖x.1‖ ^ 2 + x.2 ^ 2) := by
    show √(‖r • x.1‖ ^ 2 + (r * x.2) ^ 2) = _
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_pow, ← mul_add,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have h2 : |(r • x).2| = r * |x.2| := by
    show |r * x.2| = _
    rw [abs_mul, abs_of_pos hr]
  rw [h1, h2, ← mul_add, mul_inv]
  show (r⁻¹ * _) • (r • x.1) = _
  rw [smul_smul]
  congr 1
  field_simp

lemma kp_st {y : E} (hy : ‖y‖ ≤ 1) : kp (st y) = y := by
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  unfold st
  rw [kp_smul (inv_pos.mpr h0)]
  unfold kp
  have h2 : √(‖(2 : ℝ) • y‖ ^ 2 + (1 - ‖y‖ ^ 2) ^ 2) = 1 + ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two,
      show (2 * ‖y‖) ^ 2 + (1 - ‖y‖ ^ 2) ^ 2 = (1 + ‖y‖ ^ 2) ^ 2 by ring, Real.sqrt_sq h0.le]
  show (√(‖(2 : ℝ) • y‖ ^ 2 + (1 - ‖y‖ ^ 2) ^ 2) + |1 - ‖y‖ ^ 2|)⁻¹ • ((2 : ℝ) • y) = y
  rw [h2, abs_of_nonneg h1, smul_smul, show (1 + ‖y‖ ^ 2 + (1 - ‖y‖ ^ 2) : ℝ) = 2 by ring,
    inv_mul_cancel₀ two_ne_zero, one_smul]

lemma continuousOn_kp : ContinuousOn (kp : E × ℝ → E) {0}ᶜ := by
  unfold kp
  refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun x hx => (kp_den hx).ne')
    continuousOn_fst

lemma norm_kp_of_zero {x : E × ℝ} (hx : x ≠ 0) (h : x.2 = 0) : ‖kp x‖ = 1 := by
  have h1 : x.1 ≠ 0 := fun h1 => hx (Prod.ext h1 h)
  have h2 : 0 < ‖x.1‖ := norm_pos_iff.mpr h1
  unfold kp
  rw [h, abs_zero, add_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h2.le, norm_smul,
    norm_inv, norm_norm, inv_mul_cancel₀ h2.ne']

end Stereo

/-- A map to the sphere is a suspension after the collapse of a chart ball. -/
lemma exists_sus_collapse {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [PreconnectedSpace M]
    (h : C(M, sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1))
    (L : EuclideanSpace ℝ (Fin (4 + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) × ℝ)
    (χ : EuclideanSpace ℝ (Fin 4) → M) (hχ : IsOpenEmbedding χ)
    {c : M → EuclideanSpace ℝ (Fin 4) × ℝ} (hc : Continuous c) (hcn : ∀ m, c m ≠ 0)
    (hc1 : ∀ y, c (χ y) = st y) (hc2 : ∀ m, m ∉ range χ → c m = (0, (-1 : ℝ))) :
    ∃ θ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), Adm θ ∧
      Hty (fun m => L (h m)) (Sus θ ∘ c) := by
  classical
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  set K : Set M := (χ '' ball 0 1)ᶜ with hK
  have hKo : IsOpen (χ '' ball 0 1) := hχ.isOpenMap _ isOpen_ball
  have hKc : IsCompact K := hKo.isClosed_compl.isCompact
  have hKp : Kᶜ.Nonempty := ⟨χ 0, by
    rw [hK, compl_compl]; exact ⟨0, by simp, rfl⟩⟩
  obtain ⟨g, p, hg, hfin⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.finite_pole
      4 M h
  obtain ⟨r, hr1, hr2, -⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.push_finite
      hr K hKc hKp _ hfin
  let h₁ : C(M, sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) := g.comp r
  have hh₁ : h.Homotopic h₁ := hg.trans (by
    have := (ContinuousMap.Homotopic.refl g).comp hr1
    rwa [ContinuousMap.comp_id] at this)
  have hnz : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1, y.1 ≠ 0 := by
    intro y hy
    have h1 := y.2
    rw [hy, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  have hLp : L p.1 ≠ 0 := fun h1 => hnz p ((map_eq_zero_iff L L.injective).mp h1)
  have hN : ((0 : EuclideanSpace ℝ (Fin 4)), (1 : ℝ)) ≠ 0 := by
    intro h1
    exact one_ne_zero (congrArg Prod.snd h1)
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hLp hN
  -- the map in coordinates with the pole at the north
  let F₁ : M → EuclideanSpace ℝ (Fin 4) × ℝ := fun m => A (L (h₁ m).1)
  have hF₁c : Continuous F₁ := A.continuous.comp (L.continuous.comp
    (continuous_subtype_val.comp h₁.continuous))
  have hF₁n : ∀ m, F₁ m ≠ 0 := fun m h1 => hnz (h₁ m)
    ((map_eq_zero_iff L L.injective).mp ((map_eq_zero_iff A A.injective).mp h1))
  have hF₁N : ∀ m, ∀ t : ℝ, 0 < t → F₁ m = (0, t) → h₁ m = p := by
    intro m t ht h1
    have h2 : A (L (h₁ m).1) = A (L (t • p.1)) := by
      rw [map_smul, map_smul, hA]
      refine h1.trans ?_
      refine Prod.ext ?_ ?_
      · show (0 : EuclideanSpace ℝ (Fin 4)) = t • 0
        rw [smul_zero]
      · show t = t * 1
        rw [mul_one]
    have h3 : (h₁ m).1 = t • p.1 := L.injective (A.injective h2)
    have h4 : ‖(h₁ m).1‖ = 1 := by simpa using (h₁ m).2
    have h5 : ‖p.1‖ = 1 := by simpa using p.2
    rw [h3, norm_smul, h5, mul_one, Real.norm_of_nonneg ht.le] at h4
    apply Subtype.ext
    rw [h3, h4, one_smul]
  have hcl1 : IsClosed (h₁ ⁻¹' {p}) := isClosed_singleton.preimage h₁.continuous
  have hdisj : Disjoint (h₁ ⁻¹' {p}) K := by
    rw [Set.disjoint_left]
    intro m hm hmK
    exact hr2 m hmK hm
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed hcl1 hKc.isClosed hdisj
  let h₂ : M → EuclideanSpace ℝ (Fin 4) × ℝ := fun m =>
    (1 - lam m) • F₁ m + lam m • ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ))
  have hh₂c : Continuous h₂ := by
    have := lam.continuous
    fun_prop
  have hh₂K : ∀ m ∈ K, h₂ m = (0, -1) := by
    intro m hm
    have h1 : lam m = 1 := hlam1 hm
    show (1 - lam m) • F₁ m + lam m • _ = _
    rw [h1, sub_self, zero_smul, zero_add, one_smul]
  have hmix : ∀ m, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → (μ ≠ 0 → lam m ≠ 0) →
      (1 - μ) • F₁ m + μ • ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ)) ≠ 0 := by
    intro m μ h0 h1 h2 h3
    rcases eq_or_lt_of_le h0 with h4 | h4
    · rw [← h4, sub_zero, one_smul, zero_smul, add_zero] at h3
      exact hF₁n m h3
    · have h5 : lam m ≠ 0 := h2 h4.ne'
      have h6 : m ∉ h₁ ⁻¹' {p} := fun h7 => h5 (hlam0 h7)
      have h7 : (1 - μ) • (F₁ m).1 = 0 := by
        have := congrArg Prod.fst h3
        simpa using this
      have h8 : (1 - μ) * (F₁ m).2 = μ := by
        have h9 : (1 - μ) * (F₁ m).2 + μ * (-1) = 0 := congrArg Prod.snd h3
        linarith
      have h9 : 0 < 1 - μ := by
        rcases eq_or_lt_of_le h1 with h10 | h10
        · rw [h10, sub_self, zero_mul] at h8
          exact absurd h8 zero_ne_one
        · linarith
      have h10 : (F₁ m).1 = 0 := (smul_eq_zero.mp h7).resolve_left h9.ne'
      have h11 : 0 < (F₁ m).2 := by
        by_contra hlt
        have := mul_nonneg h9.le (neg_nonneg.mpr (not_lt.mp hlt))
        nlinarith
      exact h6 (hF₁N m _ h11 (Prod.ext h10 rfl))
  have hh₂n : ∀ m, h₂ m ≠ 0 := fun m => hmix m _ (hlam m).1 (hlam m).2 id
  have hF₁h₂ : Hty F₁ h₂ := by
    refine hty_line hF₁c hh₂c fun m s hs => ?_
    have h1 : (1 - s) • F₁ m + s • h₂ m = (1 - s * lam m) • F₁ m +
        (s * lam m) • ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ)) := by
      show (1 - s) • F₁ m + s • ((1 - lam m) • F₁ m + lam m • _) = _
      module
    rw [h1]
    refine hmix m _ (mul_nonneg hs.1 (hlam m).1) (mul_le_one₀ hs.2 (hlam m).1 (hlam m).2) ?_
    intro h2 h3
    exact h2 (by rw [h3, mul_zero])
  -- factorisation through the collapse
  let f : EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ :=
    fun x => if 0 ≤ x.2 then h₂ (χ (kp x)) else (0, -1)
  have hfn : ∀ x, f x ≠ 0 := by
    intro x
    show (if 0 ≤ x.2 then h₂ (χ (kp x)) else ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ))) ≠ 0
    split_ifs
    · exact hh₂n _
    · intro h1
      have h2 : (-1 : ℝ) = 0 := congrArg Prod.snd h1
      norm_num at h2
  have hfs : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = f x := by
    intro t ht x
    show (if 0 ≤ t * x.2 then h₂ (χ (kp (t • x))) else ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ))) =
      if 0 ≤ x.2 then h₂ (χ (kp x)) else (0, -1)
    rw [kp_smul ht]
    simp only [mul_nonneg_iff_of_pos_left ht]
  have hsn : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1, x.1 ≠ 0 := by
    intro y hy
    have h1 := y.2
    rw [hy, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  have hfc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => f x.1 := by
    refine Continuous.if_le ?_ continuous_const continuous_const
      (continuous_snd.comp continuous_subtype_val) ?_
    · exact hh₂c.comp (hχ.continuous.comp (continuousOn_kp.comp_continuous continuous_subtype_val
        fun x => hsn x))
    · intro x hx
      refine hh₂K _ ?_
      rintro ⟨y, hy, hyx⟩
      have h1 : ‖kp x.1‖ = 1 := norm_kp_of_zero (hsn x) hx.symm
      rw [← hχ.injective hyx] at h1
      simp [h1] at hy
  obtain ⟨Φ, hΦ, hΦh, hΦs⟩ := exists_hom_ext_sphere _ hfc
  have hΦA : Adm Φ := adm_of_ext hΦ hΦh fun x hx => by
    rw [hΦs ⟨x, hx⟩]; exact hfn _
  have hΦf : ∀ x, x ≠ 0 → Φ x = ‖x‖ • f x := by
    intro x hx
    have h1 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h2 : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
    have h3 : Φ (‖x‖⁻¹ • x) = f (‖x‖⁻¹ • x) := hΦs ⟨_, h2⟩
    rw [hfs _ (inv_pos.mpr h1)] at h3
    rw [← h3, ← hΦh _ h1.le, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  have hfch : ∀ m, f (c m) = h₂ m := by
    intro m
    by_cases hm : m ∈ range χ
    · obtain ⟨y, rfl⟩ := hm
      rw [hc1]
      show (if 0 ≤ (st y).2 then h₂ (χ (kp (st y))) else _) = _
      have h0 : (0 : ℝ) < (1 + ‖y‖ ^ 2)⁻¹ := by positivity
      by_cases hy : ‖y‖ ≤ 1
      · rw [if_pos, kp_st hy]
        rw [st_snd]
        exact mul_nonneg h0.le (by nlinarith [norm_nonneg y])
      · rw [if_neg]
        · refine (hh₂K _ ?_).symm
          rintro ⟨y', hy', hyy'⟩
          rw [hχ.injective hyy'] at hy'
          exact hy (by simpa using (mem_ball_zero_iff.mp hy').le)
        · rw [st_snd, not_le]
          have h1 : 1 < ‖y‖ := not_le.mp hy
          exact mul_neg_of_pos_of_neg h0 (by nlinarith)
    · rw [hc2 m hm]
      show (if (0 : ℝ) ≤ -1 then h₂ _ else ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ))) = _
      rw [if_neg (by norm_num)]
      refine (hh₂K _ ?_).symm
      rintro ⟨y', -, hyy'⟩
      exact hm ⟨y', hyy'⟩
  have hh₂Φ : Hty h₂ (Φ ∘ c) := by
    refine hty_line hh₂c (hΦ.comp hc) fun m s hs => ?_
    have h1 : Φ (c m) = ‖c m‖ • h₂ m := by rw [hΦf _ (hcn m), hfch]
    show (1 - s) • h₂ m + s • Φ (c m) ≠ 0
    rw [h1, smul_smul, ← add_smul]
    have h2 : 0 < ‖c m‖ := norm_pos_iff.mpr (hcn m)
    refine smul_ne_zero ?_ (hh₂n m)
    have h3 : 0 < (1 - s) + s * ‖c m‖ := by
      rcases eq_or_lt_of_le hs.1 with h4 | h4
      · rw [← h4]; norm_num
      · have := mul_pos h4 h2
        linarith [hs.2]
    exact h3.ne'
  have hB := adm_equiv A.symm
  obtain ⟨θ, hθ, hθs⟩ := exists_sus (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 4)) rfl
    (by rw [finrank_euclideanSpace_fin]; norm_num) (hB.comp hΦA)
  refine ⟨θ, hθ, ?_⟩
  have e1 : Hty (fun m => L (h m).1) (fun m => L (h₁ m).1) :=
    homotopic_hty hh₁ (φ := fun y => L y.1) (L.continuous.comp continuous_subtype_val)
      fun y h1 => hnz y ((map_eq_zero_iff L L.injective).mp h1)
  have e2 : (fun m => L (h₁ m).1) = (A.symm : _ → _) ∘ F₁ := by
    funext m
    exact (A.symm_apply_apply _).symm
  rw [e2] at e1
  have e3 := (hF₁h₂.trans hh₂Φ).comp_left hB
  have e4 := hθs.hty hc hcn
  exact e1.trans (e3.trans e4)

end OMA.H3mo

namespace OMA.H3mo
open Set Metric Topology Filter

/-- Translations inside a chart. -/
lemma exists_translation {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace M] [T2Space M] (χ : E → M) (hχ : IsOpenEmbedding χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : E × M → M, Continuous T ∧
      (∀ v y, T (v, χ y) = χ (y + max 0 (min 1 (2 - 2 * ‖y‖ / ε)) • v)) ∧
      ∀ v m, m ∉ χ '' closedBall 0 ε → T (v, m) = m := by
  classical
  let e := hχ.toOpenPartialHomeomorph χ
  have hinv : ∀ y, e.symm (χ y) = y := fun y => hχ.toOpenPartialHomeomorph_left_inv χ
  have hcont : ContinuousOn e.symm (range χ) := by
    have h1 : e.target = range χ := hχ.toOpenPartialHomeomorph_target χ
    rw [← h1]
    exact e.continuousOn_symm
  let μ : E → ℝ := fun y => max 0 (min 1 (2 - 2 * ‖y‖ / ε))
  have hμ : Continuous μ := by fun_prop
  have hμ0 : ∀ y, ε ≤ ‖y‖ → μ y = 0 := by
    intro y hy
    have h1 : 2 - 2 * ‖y‖ / ε ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hε]
      linarith
    exact max_eq_left ((min_le_right _ _).trans h1)
  let T : E × M → M := fun p =>
    if p.2 ∈ χ '' closedBall 0 ε then χ (e.symm p.2 + μ (e.symm p.2) • p.1) else p.2
  have hT1 : ∀ v y, T (v, χ y) = χ (y + μ y • v) := by
    intro v y
    show (if χ y ∈ χ '' closedBall 0 ε then χ (e.symm (χ y) + μ (e.symm (χ y)) • v) else χ y) = _
    rw [hinv]
    split_ifs with h
    · rfl
    · have h1 : ε ≤ ‖y‖ := by
        by_contra hlt
        exact h ⟨y, by simpa using (not_le.mp hlt).le, rfl⟩
      rw [hμ0 y h1, zero_smul, add_zero]
  have hT2 : ∀ v m, m ∉ χ '' closedBall 0 ε → T (v, m) = m := fun v m hm => if_neg hm
  refine ⟨T, ?_, hT1, hT2⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨v, m⟩
  by_cases hm : m ∈ range χ
  · have h1 : ContinuousAt (fun p : E × M => χ (e.symm p.2 + μ (e.symm p.2) • p.1)) (v, m) := by
      have h2 : ContinuousAt (fun p : E × M => e.symm p.2) (v, m) :=
        (hcont.continuousAt (hχ.isOpen_range.mem_nhds hm)).comp continuousAt_snd
      exact hχ.continuous.continuousAt.comp
        (h2.add ((hμ.continuousAt.comp h2).smul continuousAt_fst))
    refine h1.congr ?_
    have h3 : ∀ᶠ p : E × M in 𝓝 (v, m), p.2 ∈ range χ :=
      continuousAt_snd.eventually (hχ.isOpen_range.mem_nhds hm)
    filter_upwards [h3] with p hp
    obtain ⟨y, hy⟩ := hp
    have h4 : T p = T (p.1, χ y) := by rw [hy]
    rw [h4, hT1, ← hy, hinv]
  · have h1 : m ∉ χ '' closedBall 0 ε := fun h => hm (image_subset_range _ _ h)
    have hcl : IsClosed (χ '' closedBall 0 ε) :=
      ((isCompact_closedBall (0 : E) ε).image hχ.continuous).isClosed
    refine (continuousAt_snd (p := (v, m))).congr ?_
    have h3 : ∀ᶠ p : E × M in 𝓝 (v, m), p.2 ∈ (χ '' closedBall 0 ε)ᶜ :=
      continuousAt_snd.eventually (hcl.isOpen_compl.mem_nhds h1)
    filter_upwards [h3] with p hp
    exact (hT2 p.1 p.2 hp).symm

/-- Finite preimage of a point. -/
lemma exists_finite_preimage {Z M : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Z] [TopologicalSpace M] [T2Space M]
    (χ : EuclideanSpace ℝ (Fin 4) → M) (hχ : IsOpenEmbedding χ) (k : C(Z, M)) {D : Set Z}
    (hD : IsCompact D) (hkD : ∀ z ∈ D, k z ≠ χ 0) :
    ∃ k' : C(Z, M), k.Homotopic k' ∧ (k' ⁻¹' {χ 0}).Finite ∧ ∀ z ∈ D, k' z ≠ χ 0 := by
  have : TietzeExtension.{0,0} (EuclideanSpace ℝ (Fin 4)) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  have hW : IsOpen (χ ⁻¹' (k '' D)ᶜ) :=
    ((hD.image k.continuous).isClosed.isOpen_compl).preimage hχ.continuous
  have hW0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ χ ⁻¹' (k '' D)ᶜ := by
    rintro ⟨z, hz, h⟩
    exact hkD z hz h
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hW 0 hW0
  set ε := min (ε₀ / 2) 1 with hε
  have hεp : 0 < ε := lt_min (half_pos hε₀) one_pos
  have hεW : ∀ z ∈ D, k z ∉ χ '' closedBall 0 ε := by
    rintro z hz ⟨y, hy, hyz⟩
    have h1 : y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) ε₀ := by
      have h2 : ‖y‖ ≤ ε := by simpa using hy
      have h3 : ε ≤ ε₀ / 2 := min_le_left _ _
      rw [mem_ball_zero_iff]; linarith
    exact hball h1 ⟨z, hz, hyz.symm⟩
  obtain ⟨c, hc, hcn, hc1, -⟩ := exists_collapse χ hχ
  let f₀ : Z → EuclideanSpace ℝ (Fin 4) := fun z => kp (c (k z))
  have hf₀ : Continuous f₀ :=
    continuousOn_kp.comp_continuous (hc.comp k.continuous) fun z => hcn _
  obtain ⟨g, hg, hgε, hgfin⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.finite_approximation
      f₀ hf₀ (ε / 2) (half_pos hεp)
  obtain ⟨T, hT, hT1, hT2⟩ := exists_translation χ hχ hεp
  have hT0 : ∀ m, T (0, m) = m := by
    intro m
    by_cases hm : m ∈ range χ
    · obtain ⟨y, rfl⟩ := hm
      rw [hT1, smul_zero, add_zero]
    · exact hT2 0 m fun h => hm (image_subset_range _ _ h)
  let k' : C(Z, M) := ⟨fun z => T (g z - f₀ z, k z),
    hT.comp ((hg.sub hf₀).prodMk k.continuous)⟩
  refine ⟨k', ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun p => T ((p.1 : ℝ) • (g p.2 - f₀ p.2), k p.2), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · exact hT.comp (((continuous_subtype_val.comp continuous_fst).smul
        ((hg.comp continuous_snd).sub (hf₀.comp continuous_snd))).prodMk
        (k.continuous.comp continuous_snd))
    · show T (((0 : unitInterval) : ℝ) • (g z - f₀ z), k z) = k z
      rw [Set.Icc.coe_zero, zero_smul, hT0]
    · show T (((1 : unitInterval) : ℝ) • (g z - f₀ z), k z) = T (g z - f₀ z, k z)
      rw [Set.Icc.coe_one, one_smul]
  · refine hgfin.subset fun z hz => ?_
    have hz' : T (g z - f₀ z, k z) = χ 0 := hz
    by_cases hm : k z ∈ χ '' closedBall 0 ε
    · obtain ⟨y, hy, hyz⟩ := hm
      have hy' : ‖y‖ ≤ ε := by simpa using hy
      have h1 : f₀ z = y := by
        show kp (c (k z)) = y
        rw [← hyz, hc1, kp_st (hy'.trans (min_le_right _ _))]
      rw [← hyz, hT1] at hz'
      have h2 := hχ.injective hz'
      rw [h1] at h2
      have h3 := hgε z
      rw [h1] at h3
      show g z = 0
      by_cases h4 : ‖y‖ ≤ ε / 2
      · have h5 : (1 : ℝ) ≤ 2 - 2 * ‖y‖ / ε := by
          have h6 : 2 * ‖y‖ / ε ≤ 1 := by
            rw [div_le_one hεp]; linarith
          linarith
        rw [min_eq_left h5, max_eq_right zero_le_one, one_smul, add_sub_cancel] at h2
        exact h2
      · exfalso
        have h5 : ‖y‖ ≤ ‖g z - y‖ := by
          have h6 : y = -(max 0 (min 1 (2 - 2 * ‖y‖ / ε)) • (g z - y)) :=
            eq_neg_of_add_eq_zero_left h2
          have h7 : max 0 (min 1 (2 - 2 * ‖y‖ / ε)) ≤ (1 : ℝ) :=
            max_le zero_le_one (min_le_left _ _)
          have h8 : (0 : ℝ) ≤ max 0 (min 1 (2 - 2 * ‖y‖ / ε)) := le_max_left _ _
          calc ‖y‖ = ‖max 0 (min 1 (2 - 2 * ‖y‖ / ε)) • (g z - y)‖ := by
                conv_lhs => rw [h6, norm_neg]
            _ = max 0 (min 1 (2 - 2 * ‖y‖ / ε)) * ‖g z - y‖ := by
                rw [norm_smul, Real.norm_of_nonneg h8]
            _ ≤ 1 * ‖g z - y‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
            _ = ‖g z - y‖ := one_mul _
        linarith
    · rw [hT2 _ _ hm] at hz'
      exact absurd ⟨0, by simpa using hεp.le, hz'.symm⟩ hm
  · intro z hz h
    have h1 : T (g z - f₀ z, k z) = χ 0 := h
    rw [hT2 _ _ (hεW z hz)] at h1
    exact hkD z hz h1

/-- All preimages of the centre of a chart can be joined by an arc which is mapped to the chart. -/
lemma exists_merge {Z M : Type} [MetricSpace Z] [CompactSpace Z] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (e : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1))
    (χ : EuclideanSpace ℝ (Fin 4) → M) (hχ : IsOpenEmbedding χ) (k : C(Z, M))
    (γ : ℝ → Z) (hγ : Continuous γ) (hγi : InjOn γ (Icc (-1) 1))
    (hγk : ∀ z, k z = χ 0 → z ∈ γ '' Icc (-1) 1) :
    ∃ k' : C(Z, M), k.Homotopic k' ∧ (∀ z, k' z = χ 0 → k z = χ 0) ∧
      ∀ σ ∈ Icc (-1 : ℝ) 1, k' (γ σ) ∈ range χ := by
  classical
  have : TietzeExtension.{0,0} (EuclideanSpace ℝ (Fin 4)) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  set q := χ 0 with hq
  let Qo : TopologicalSpace.Opens M := ⟨({q} : Set M)ᶜ, isClosed_singleton.isOpen_compl⟩
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ↥(({q} : Set M)ᶜ) :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 4)) Qo)
  let T : Set Z := k ⁻¹' {q}
  have hTc : IsCompact T := (isClosed_singleton.preimage k.continuous).isCompact
  have hVo : IsOpen (k ⁻¹' range χ) := hχ.isOpen_range.preimage k.continuous
  have hTV : T ⊆ k ⁻¹' range χ := fun z hz => ⟨0, (show k z = q from hz).symm⟩
  obtain ⟨N₂, hN₂, hTN₂, hN₂V⟩ := exists_compact_between hTc hVo hTV
  obtain ⟨N₁, hN₁, hTN₁, hN₁N₂⟩ := exists_compact_between hTc isOpen_interior hTN₂
  let Z₀ : Set Z := (interior N₁)ᶜ
  have hZ₀ : IsClosed Z₀ := isOpen_interior.isClosed_compl
  have hZ₀q : ∀ z ∈ Z₀, k z ≠ q := fun z hz h => hz (hTN₁ h)
  have hcov : ∀ z, z ∈ Z₀ ∨ z ∈ N₂ := by
    intro z
    by_cases hz : z ∈ interior N₁
    · exact Or.inr (interior_subset (hN₁N₂ (interior_subset hz)))
    · exact Or.inl hz
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  let d : ↥(({q} : Set M)ᶜ) := ⟨χ v₀, fun h => hv₀ (hχ.injective h)⟩
  let k₀ : Z → ↥(({q} : Set M)ᶜ) := fun z => if h : k z ≠ q then ⟨k z, h⟩ else d
  have hk₀ : ∀ z ∈ Z₀, (k₀ z : M) = k z := by
    intro z hz
    have h1 : k₀ z = ⟨k z, hZ₀q z hz⟩ := dif_pos (hZ₀q z hz)
    rw [h1]
  have hk₀c : ContinuousOn k₀ Z₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact k.continuous.continuousOn.congr hk₀
  let inv := (hχ.toOpenPartialHomeomorph χ).symm
  have hinv : ∀ y, inv (χ y) = y := fun y => hχ.toOpenPartialHomeomorph_left_inv χ
  have hinvc : ContinuousOn inv (range χ) := by
    have h1 : (hχ.toOpenPartialHomeomorph χ).target = range χ := hχ.toOpenPartialHomeomorph_target χ
    rw [← h1]
    exact (hχ.toOpenPartialHomeomorph χ).continuousOn_symm
  -- the path on the overlaps
  let P : Set ℝ := Icc (-1) 1 ∩ γ ⁻¹' (N₂ ∩ Z₀)
  have hP : IsCompact P := isCompact_Icc.inter_right ((hN₂.isClosed.inter hZ₀).preimage hγ)
  have hPr : ∀ σ ∈ P, k (γ σ) ∈ range χ := fun σ hσ => hN₂V hσ.2.1
  obtain ⟨G₁, hG₁c, hG₁0, hG₁P⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.zero_free_extension
      (D := ℝ) (E := EuclideanSpace ℝ (Fin 4)) (id : ℝ → ℝ) continuous_id Function.injective_id
      (by rw [Module.finrank_self, finrank_euclideanSpace_fin]; norm_num) P hP
      (fun σ => inv (k (γ σ)))
      (hinvc.comp (k.continuous.comp hγ).continuousOn hPr) (by
        intro σ hσ h
        obtain ⟨y, hy⟩ := hPr σ hσ
        have h1 : inv (k (γ σ)) = 0 := h
        rw [← hy, hinv] at h1
        refine hZ₀q _ hσ.2.2 ?_
        rw [← hy, h1])
  have hG₁k : ∀ σ ∈ P, χ (G₁ σ) = k (γ σ) := by
    intro σ hσ
    obtain ⟨y, hy⟩ := hPr σ hσ
    have h1 : G₁ σ = inv (k (γ σ)) := hG₁P hσ
    rw [h1, ← hy, hinv]
  -- the square
  let X := ↥(Icc (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1)
  let K₁ : Set X := {x | x.1.1 = 1 ∧ γ x.2.1 ∈ Z₀}
  let K₂ : Set X := {x | (x.1.1 = 0 ∧ γ x.2.1 ∈ Z₀) ∨ γ x.2.1 ∈ N₂ ∩ Z₀}
  have hγ2 : Continuous fun x : X => γ x.2.1 :=
    hγ.comp (continuous_subtype_val.comp continuous_snd)
  have h1c : Continuous fun x : X => x.1.1 := continuous_subtype_val.comp continuous_fst
  have hK₁ : IsClosed K₁ :=
    (isClosed_eq h1c continuous_const).inter (hZ₀.preimage hγ2)
  have hK₂ : IsClosed K₂ :=
    ((isClosed_eq h1c continuous_const).inter (hZ₀.preimage hγ2)).union
      ((hN₂.isClosed.inter hZ₀).preimage hγ2)
  have hK₂Z : ∀ x ∈ K₂, γ x.2.1 ∈ Z₀ := by
    rintro x (h | h)
    · exact h.2
    · exact h.2
  have hG₁q : ∀ σ, χ (G₁ σ) ∈ (({q} : Set M)ᶜ) := fun σ h => hG₁0 σ (hχ.injective h)
  obtain ⟨f, hf, hf1, hf2⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.paste_closed
      hK₁ hK₂ (f := fun x : X => (⟨χ (G₁ x.2.1), hG₁q _⟩ : ↥(({q} : Set M)ᶜ)))
      (g := fun x : X => k₀ (γ x.2.1))
      (Continuous.continuousOn ((hχ.continuous.comp (hG₁c.comp
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
      (hk₀c.comp hγ2.continuousOn hK₂Z) (by
        rintro x ⟨hx1, hx2⟩
        apply Subtype.ext
        show χ (G₁ x.2.1) = (k₀ (γ x.2.1) : M)
        rw [hk₀ _ hx1.2]
        rcases hx2 with h | h
        · exact absurd (hx1.1.symm.trans h.1) one_ne_zero
        · exact hG₁k _ ⟨x.2.2, h⟩)
  obtain ⟨G, hG, hGf⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.extend_low
      (D := ℝ × ℝ) 4 e (fun x : X => ((x.1.1, x.2.1) : ℝ × ℝ))
      (h1c.prodMk (continuous_subtype_val.comp continuous_snd)) (by
        rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
        have h1 : x1.1 = y1.1 := congrArg Prod.fst h
        have h2 : x2.1 = y2.1 := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      (by rw [Module.finrank_prod, Module.finrank_self]; norm_num) q (K₁ ∪ K₂)
      (hK₁.union hK₂).isCompact f hf
  -- the parameter of the arc
  let γI : ↥(Icc (-1 : ℝ) 1) → Z := fun σ => γ σ.1
  have hγI : IsClosedEmbedding γI :=
    (hγ.comp continuous_subtype_val).isClosedEmbedding fun a b h => Subtype.ext (hγi a.2 b.2 h)
  obtain ⟨δ, hδ⟩ := ContinuousMap.exists_extension' hγI
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Icc (-1 : ℝ) 1), ℝ))
  have hδγ : ∀ σ ∈ Icc (-1 : ℝ) 1, δ (γ σ) = σ := fun σ hσ => congrFun hδ ⟨σ, hσ⟩
  let J : Set Z := γ '' Icc (-1) 1
  have hJ : IsCompact J := isCompact_Icc.image hγ
  let G' : ℝ × Z → ↥(({q} : Set M)ᶜ) := fun p =>
    G (projIcc 0 1 zero_le_one p.1, projIcc (-1) 1 (by norm_num) (δ p.2))
  have hG' : Continuous G' := hG.comp ((continuous_projIcc.comp continuous_fst).prodMk
    (continuous_projIcc.comp (δ.continuous.comp continuous_snd)))
  have hG'v : ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ, ∀ hσ : σ ∈ Icc (-1 : ℝ) 1, ∀ hs : s ∈ Icc (0 : ℝ) 1,
      G' (s, γ σ) = G (⟨s, hs⟩, ⟨σ, hσ⟩) := by
    intro s _ σ hσ hs
    show G (projIcc 0 1 zero_le_one s, projIcc (-1) 1 (by norm_num) (δ (γ σ))) = _
    rw [hδγ σ hσ, projIcc_of_mem _ hs, projIcc_of_mem _ hσ]
  -- the partial homotopy
  let F₁ : Set (ℝ × Z) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Z₀ ∧ (p.1 = 0 ∨ p.2 ∈ N₂)}
  let F₂ : Set (ℝ × Z) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Z₀ ∧ p.2 ∈ J}
  have hF₁ : IsClosed F₁ := (isClosed_Icc.preimage continuous_fst).inter
    ((hZ₀.preimage continuous_snd).inter ((isClosed_eq continuous_fst continuous_const).union
      (hN₂.isClosed.preimage continuous_snd)))
  have hF₂ : IsClosed F₂ := (isClosed_Icc.preimage continuous_fst).inter
    ((hZ₀.preimage continuous_snd).inter (hJ.isClosed.preimage continuous_snd))
  obtain ⟨fh, hfh, hfh1, hfh2⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.paste_closed
      hF₁ hF₂ (f := fun p : ℝ × Z => k₀ p.2) (g := G')
      (hk₀c.comp continuousOn_snd fun p hp => hp.2.1) hG'.continuousOn (by
        rintro ⟨s, z⟩ ⟨⟨hs, hz, hsz⟩, ⟨-, -, hzJ⟩⟩
        obtain ⟨σ, hσ, hσz⟩ := hzJ
        have hσz' : γ σ = z := hσz
        subst hσz'
        show k₀ (γ σ) = G' (s, γ σ)
        rw [hG'v s hs σ hσ hs]
        have h2 : ((⟨s, hs⟩, ⟨σ, hσ⟩) : X) ∈ K₂ := by
          rcases hsz with h | h
          · exact Or.inl ⟨h, hz⟩
          · exact Or.inr ⟨h, hz⟩
        rw [hGf (Or.inr h2)]
        exact (hf2 h2).symm)
  have hFc : IsCompact (F₁ ∪ F₂) := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_univ (X := Z))).of_isClosed_subset
      (hF₁.union hF₂) ?_
    rintro p (hp | hp)
    · exact ⟨hp.1, mem_univ _⟩
    · exact ⟨hp.1, mem_univ _⟩
  obtain ⟨u, g, hu, hFu, hgu, hgf⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.extend_near
      (E := EuclideanSpace ℝ (Fin 4)) (F₁ ∪ F₂) hFc fh hfh
  -- the cut off function
  let bad : Set Z := Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ Z₀) \ interior u)
  have hbad : IsClosed bad := by
    refine IsCompact.isClosed (IsCompact.image ?_ continuous_snd)
    exact (isCompact_Icc.prod hZ₀.isCompact).diff isOpen_interior
  have hdisj : Disjoint bad (J ∪ N₂) := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨s, z'⟩, ⟨⟨hs, hz'⟩, hsu⟩, rfl⟩ hz
    refine hsu (hFu ?_)
    rcases hz with h | h
    · exact Or.inr ⟨hs, hz', h⟩
    · exact Or.inl ⟨hs, hz', Or.inr h⟩
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed hbad
    (hJ.isClosed.union hN₂.isClosed) hdisj
  have hclamp : ∀ s z, max 0 (min s 1) * lam z ∈ Icc (0 : ℝ) 1 := fun s z =>
    ⟨mul_nonneg (clamp_mem s).1 (hlam z).1, mul_le_one₀ (clamp_mem s).2 (hlam z).1 (hlam z).2⟩
  have hmaps : ∀ s, ∀ z ∈ Z₀, ((max 0 (min s 1) * lam z, z) : ℝ × Z) ∈ u := by
    intro s z hz
    by_cases h0 : lam z = 0
    · rw [h0, mul_zero]
      exact interior_subset (hFu (Or.inl ⟨⟨le_rfl, zero_le_one⟩, hz, Or.inl rfl⟩))
    · by_contra h1
      exact h0 (hlam0 ⟨(_, z), ⟨⟨hclamp s z, hz⟩, fun h2 => h1 (interior_subset h2)⟩, rfl⟩)
  obtain ⟨K, hK, hK1, hK2⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.paste_closed
      (hZ₀.preimage (continuous_snd (X := ℝ))) (hN₂.isClosed.preimage (continuous_snd (X := ℝ)))
      (f := fun p : ℝ × Z => (g (max 0 (min p.1 1) * lam p.2, p.2) : M))
      (g := fun p : ℝ × Z => k p.2)
      (continuous_subtype_val.comp_continuousOn (hgu.comp (Continuous.continuousOn (by
        have := lam.continuous
        fun_prop)) fun p hp => hmaps p.1 p.2 hp))
      (k.continuous.comp continuous_snd).continuousOn (by
        rintro ⟨s, z⟩ ⟨hz, hz2⟩
        have hz' : z ∈ Z₀ := hz
        have hz2' : z ∈ N₂ := hz2
        show (g (max 0 (min s 1) * lam z, z) : M) = k z
        have h1 : ((max 0 (min s 1) * lam z, z) : ℝ × Z) ∈ F₁ := ⟨hclamp s z, hz', Or.inr hz2'⟩
        rw [hgf (Or.inl h1), hfh1 h1]
        exact hk₀ z hz')
  have hKc : Continuous K := by
    have h1 : (Prod.snd ⁻¹' Z₀ ∪ Prod.snd ⁻¹' N₂ : Set (ℝ × Z)) = univ := by
      ext p
      simpa using hcov p.2
    rw [h1] at hK
    exact continuousOn_univ.mp hK
  let k' : C(Z, M) := ⟨fun z => K (1, z), hKc.comp (by fun_prop)⟩
  refine ⟨k', ⟨⟨⟨fun p => K (p.1.1, p.2), hKc.comp (by fun_prop)⟩, fun z => ?_, fun z => rfl⟩⟩,
    fun z hz => ?_, fun σ hσ => ?_⟩
  · show K (0, z) = k z
    rcases hcov z with h | h
    · rw [hK1 (show ((0 : ℝ), z) ∈ Prod.snd ⁻¹' Z₀ from h)]
      show (g (max 0 (min (0 : ℝ) 1) * lam z, z) : M) = k z
      have h1 : max 0 (min (0 : ℝ) 1) * lam z = 0 := by simp
      rw [h1]
      have h2 : (((0 : ℝ), z) : ℝ × Z) ∈ F₁ := ⟨⟨le_rfl, zero_le_one⟩, h, Or.inl rfl⟩
      rw [hgf (Or.inl h2), hfh1 h2]
      exact hk₀ z h
    · exact hK2 (show ((0 : ℝ), z) ∈ Prod.snd ⁻¹' N₂ from h)
  · have hz' : K (1, z) = q := hz
    rcases hcov z with h | h
    · rw [hK1 (show ((1 : ℝ), z) ∈ Prod.snd ⁻¹' Z₀ from h)] at hz'
      exact absurd hz' (g _).2
    · rwa [hK2 (show ((1 : ℝ), z) ∈ Prod.snd ⁻¹' N₂ from h)] at hz'
  · show K (1, γ σ) ∈ range χ
    rcases hcov (γ σ) with h | h
    · rw [hK1 (show ((1 : ℝ), γ σ) ∈ Prod.snd ⁻¹' Z₀ from h)]
      show (g (max 0 (min (1 : ℝ) 1) * lam (γ σ), γ σ) : M) ∈ range χ
      have h1 : lam (γ σ) = 1 := hlam1 (Or.inl ⟨σ, hσ, rfl⟩)
      have h2 : max 0 (min (1 : ℝ) 1) * lam (γ σ) = 1 := by rw [h1]; simp
      rw [h2]
      have h3 : (((1 : ℝ), γ σ) : ℝ × Z) ∈ F₂ := ⟨⟨zero_le_one, le_rfl⟩, h, ⟨σ, hσ, rfl⟩⟩
      rw [hgf (Or.inr h3), hfh2 h3, hG'v 1 ⟨zero_le_one, le_rfl⟩ σ hσ ⟨zero_le_one, le_rfl⟩]
      have h4 : ((⟨1, ⟨zero_le_one, le_rfl⟩⟩, ⟨σ, hσ⟩) : X) ∈ K₁ := ⟨rfl, h⟩
      rw [hGf (Or.inl h4), hf1 h4]
      exact ⟨G₁ σ, rfl⟩
    · rw [hK2 (show ((1 : ℝ), γ σ) ∈ Prod.snd ⁻¹' N₂ from h)]
      exact hN₂V h

/-- Position of finitely many points along a line. -/
lemma exists_spine {A : Set (EuclideanSpace ℝ (Fin 4))} (hA : A.Finite) (hA1 : ∀ a ∈ A, ‖a‖ < 1) :
    ∃ (v : EuclideanSpace ℝ (Fin 4)) (τ : ℝ → EuclideanSpace ℝ (Fin 4)) (B : ℝ), ‖v‖ = 1 ∧
      Continuous τ ∧ (∀ s, inner ℝ (τ s) v = 0) ∧ (∀ s, ‖τ s‖ ≤ B) ∧
      ∀ a ∈ A, a = inner ℝ a v • v + τ (inner ℝ a v) := by
  classical
  have : TietzeExtension.{0,0} (EuclideanSpace ℝ (Fin 4)) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  have : Finite A := hA
  let p : Option {x : A × A // x.1 ≠ x.2} → Subspace ℝ (EuclideanSpace ℝ (Fin 4)) := fun i =>
    i.elim ⊥ fun x => LinearMap.ker (innerSL ℝ (x.1.1.1 - x.1.2.1)).toLinearMap
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | ⟨⟨a, a'⟩, haa'⟩) h
    · exact bot_ne_top h
    · have h1 : a.1 - a'.1 ∈ p (some ⟨(a, a'), haa'⟩) := by rw [h]; trivial
      have h2 : inner ℝ (a.1 - a'.1) (a.1 - a'.1) = 0 := h1
      exact haa' (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp h2)))
  have hne : ⋃ i, (p i : Set (EuclideanSpace ℝ (Fin 4))) ≠ univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact hp i hi
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp hne
  rw [mem_iUnion, not_exists] at hx
  have hx0 : x ≠ 0 := fun h => hx none (by rw [h]; exact Submodule.zero_mem _)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set v := ‖x‖⁻¹ • x with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hinj : ∀ a ∈ A, ∀ a' ∈ A, inner ℝ a v = inner ℝ a' v → a = a' := by
    intro a ha a' ha' h
    by_contra hne'
    refine hx (some ⟨(⟨a, ha⟩, ⟨a', ha'⟩), fun h1 => hne' (congrArg Subtype.val h1)⟩) ?_
    show inner ℝ (a - a') x = 0
    rw [hv, inner_smul_right, inner_smul_right] at h
    rw [inner_sub_left, sub_eq_zero]
    exact mul_left_cancel₀ (inv_ne_zero hxn.ne') h
  let D : Set ℝ := (fun a => inner ℝ a v) '' A
  have hD : D.Finite := hA.image _
  have : Finite D := hD
  choose! pick hpick1 hpick2 using fun d (hd : d ∈ D) => hd
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hD.isClosed
    (⟨fun d : D => pick d.1, continuous_of_discreteTopology⟩ : C(D, EuclideanSpace ℝ (Fin 4)))
  have hgD : ∀ d, ∀ hd : d ∈ D, g d = pick d := fun d hd =>
    congrArg (fun f : C(D, EuclideanSpace ℝ (Fin 4)) => f ⟨d, hd⟩) hg
  let g' : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => g (max (-1) (min s 1))
  have hg' : Continuous g' := g.continuous.comp (by fun_prop)
  let τ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => g' s - inner ℝ (g' s) v • v
  have hτ : Continuous τ := by
    have h1 : Continuous fun s => (inner ℝ (g' s) v : ℝ) := hg'.inner continuous_const
    have h2 : Continuous fun s => (inner ℝ (g' s) v : ℝ) • v := h1.smul continuous_const
    exact hg'.sub h2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv1, one_pow]
  refine ⟨v, τ, C + C, hv1, hτ, fun s => ?_, fun s => ?_, fun a ha => ?_⟩
  · show inner ℝ (g' s - inner ℝ (g' s) v • v) v = 0
    rw [inner_sub_left, inner_smul_left, hvv]; simp
  · have h1 : ‖g' s‖ ≤ C := hC _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    have h2 : ‖inner ℝ (g' s) v • v‖ ≤ C := by
      rw [norm_smul, hv1, mul_one]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hv1, mul_one]; exact h1
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · have h1 : |inner ℝ a v| ≤ 1 := by
      have h2 := abs_real_inner_le_norm a v
      rw [hv1, mul_one] at h2
      exact h2.trans (hA1 a ha).le
    have h2 : inner ℝ a v ∈ D := ⟨a, ha, rfl⟩
    have h3 : g' (inner ℝ a v) = a := by
      show g (max (-1) (min (inner ℝ a v) 1)) = a
      rw [min_eq_left (abs_le.mp h1).2, max_eq_right (abs_le.mp h1).1, hgD _ h2]
      exact hinj _ (hpick1 _ h2) a ha (hpick2 _ h2)
    show a = inner ℝ a v • v + (g' (inner ℝ a v) - inner ℝ (g' (inner ℝ a v)) v • v)
    rw [h3]; abel

end OMA.H3mo

namespace OMA.H3mo
open Set Metric Topology Filter

section Ks
variable {E : Type} [NormedAddCommGroup E]

/-- The Euclidean norm on the product. -/
noncomputable def nu (x : E × ℝ) : ℝ := √(‖x.1‖ ^ 2 + x.2 ^ 2)

lemma continuous_nu : Continuous (nu : E × ℝ → ℝ) := by
  unfold nu; fun_prop

lemma nu_sq (x : E × ℝ) : nu x ^ 2 = ‖x.1‖ ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)

lemma nu_nonneg (x : E × ℝ) : 0 ≤ nu x := Real.sqrt_nonneg _

lemma abs_le_nu (x : E × ℝ) : |x.2| ≤ nu x :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖x.1‖])

lemma nu_pos {x : E × ℝ} (hx : x ≠ 0) : 0 < nu x := by
  rcases eq_or_lt_of_le (nu_nonneg x) with h | h
  · exfalso
    have h1 := nu_sq x
    rw [← h, zero_pow two_ne_zero] at h1
    have h2 : ‖x.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg x.2]
    have h3 : x.2 ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg x.2]
    exact hx (Prod.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
      (pow_eq_zero_iff two_ne_zero |>.mp h3))
  · exact h

variable [NormedSpace ℝ E]

/-- The stereographic projection from the south pole. -/
noncomputable def ks (x : E × ℝ) : E := (nu x + x.2)⁻¹ • x.1

lemma continuousOn_ks : ContinuousOn (ks : E × ℝ → E) {x | 0 < nu x + x.2} := by
  unfold ks
  exact ContinuousOn.smul (ContinuousOn.inv₀ (continuous_nu.add continuous_snd).continuousOn
    fun x hx => ne_of_gt hx) continuousOn_fst

lemma norm_ks_sq {x : E × ℝ} (hx : 0 < nu x + x.2) :
    ‖ks x‖ ^ 2 * (nu x + x.2) = nu x - x.2 := by
  have h1 : ‖x.1‖ ^ 2 = (nu x - x.2) * (nu x + x.2) := by nlinarith [nu_sq x]
  unfold ks
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hx.le, mul_pow, h1]
  field_simp

lemma norm_ks_le {x : E × ℝ} (hx : 0 < nu x + x.2) (h : 0 ≤ x.2) : ‖ks x‖ ≤ 1 := by
  have h1 := norm_ks_sq hx
  by_contra h2
  have h3 : 1 < ‖ks x‖ := not_le.mp h2
  have h4 : 1 < ‖ks x‖ ^ 2 := by nlinarith
  nlinarith

lemma norm_ks_lt {x : E × ℝ} (hx : 0 < nu x + x.2) (h : 0 < x.2) : ‖ks x‖ < 1 := by
  have h1 := norm_ks_sq hx
  by_contra h2
  have h3 : 1 ≤ ‖ks x‖ := not_lt.mp h2
  have h4 : 1 ≤ ‖ks x‖ ^ 2 := by nlinarith
  nlinarith

lemma one_le_norm_ks {x : E × ℝ} (hx : 0 < nu x + x.2) (h : x.2 ≤ 0) : 1 ≤ ‖ks x‖ := by
  have h1 := norm_ks_sq hx
  by_contra h2
  have h3 : ‖ks x‖ < 1 := not_le.mp h2
  have h4 : ‖ks x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (ks x)]
  nlinarith

lemma st_ks {x : E × ℝ} (hx : 0 < nu x + x.2) : st (ks x) = (nu x)⁻¹ • x := by
  have h1 := norm_ks_sq hx
  have hN : 0 < nu x := by
    have h2 := abs_le_nu x
    have h3 := le_abs_self x.2
    by_contra h
    linarith [not_lt.mp h]
  have h0 : (0 : ℝ) < 1 + ‖ks x‖ ^ 2 := by positivity
  have h2 : (1 + ‖ks x‖ ^ 2) * (nu x + x.2) = 2 * nu x := by linarith
  have h3 : (1 - ‖ks x‖ ^ 2) * (nu x + x.2) = 2 * x.2 := by linarith
  refine Prod.ext ?_ ?_
  · rw [st_fst]
    show ((1 + ‖ks x‖ ^ 2)⁻¹ * 2) • ((nu x + x.2)⁻¹ • x.1) = (nu x)⁻¹ • x.1
    rw [smul_smul]
    congr 1
    rw [eq_comm, inv_eq_iff_eq_inv, mul_inv, mul_inv, inv_inv, inv_inv]
    linarith
  · rw [st_snd]
    show (1 + ‖ks x‖ ^ 2)⁻¹ * (1 - ‖ks x‖ ^ 2) = (nu x)⁻¹ * x.2
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff h0.ne' hN.ne']
    have h4 : (nu x + x.2) * ((1 - ‖ks x‖ ^ 2) * nu x) =
        (nu x + x.2) * (x.2 * (1 + ‖ks x‖ ^ 2)) := by
      linear_combination nu x * h3 - x.2 * h2
    exact mul_left_cancel₀ hx.ne' h4

lemma nu_st (y : E) : nu (st y) = 1 := by
  unfold nu
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  rw [st_snd, st_fst, norm_smul, Real.norm_of_nonneg (by positivity),
    show ((1 + ‖y‖ ^ 2)⁻¹ * 2 * ‖y‖) ^ 2 + ((1 + ‖y‖ ^ 2)⁻¹ * (1 - ‖y‖ ^ 2)) ^ 2 = 1 by
      field_simp; ring, Real.sqrt_one]

lemma st_den (y : E) : nu (st y) + (st y).2 = (1 + ‖y‖ ^ 2)⁻¹ * 2 := by
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  rw [nu_st, st_snd]
  field_simp
  ring

lemma ks_st (y : E) : ks (st y) = y := by
  unfold ks
  rw [st_den, st_fst, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma nu_smul {r : ℝ} (hr : 0 < r) (x : E × ℝ) : nu (r • x) = r * nu x := by
  unfold nu
  show √(‖r • x.1‖ ^ 2 + (r * x.2) ^ 2) = _
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]

lemma den_smul {r : ℝ} (hr : 0 < r) (x : E × ℝ) :
    nu (r • x) + (r • x).2 = r * (nu x + x.2) := by
  rw [nu_smul hr, mul_add]; rfl

lemma ks_smul {r : ℝ} (hr : 0 < r) (x : E × ℝ) : ks (r • x) = ks x := by
  unfold ks
  rw [den_smul hr, mul_inv]
  show (r⁻¹ * _) • (r • x.1) = _
  rw [smul_smul]
  congr 1
  field_simp

/-- The stereographic parametrisation of the unit sphere of the product. -/
noncomputable def sts (y : E) : sphere (0 : E × ℝ) 1 :=
  ⟨‖st y‖⁻¹ • st y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (st_ne_zero y))]⟩

lemma continuous_sts : Continuous (sts : E → sphere (0 : E × ℝ) 1) :=
  Continuous.subtype_mk ((continuous_st.norm.inv₀ fun y =>
    norm_ne_zero_iff.mpr (st_ne_zero y)).smul continuous_st) _

lemma inv_norm_st_pos (y : E) : 0 < ‖st y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (st_ne_zero y))

lemma ks_sts (y : E) : ks (sts y).1 = y := (ks_smul (inv_norm_st_pos y) _).trans (ks_st y)

lemma sts_den (y : E) : 0 < nu (sts y).1 + (sts y).1.2 := by
  have h1 : nu (sts y).1 + (sts y).1.2 = _ := den_smul (inv_norm_st_pos y) (st y)
  rw [h1, st_den]
  have := inv_norm_st_pos y
  positivity

lemma sphere_ne (x : sphere (0 : E × ℝ) 1) : x.1 ≠ 0 := by
  intro hy
  have h1 := x.2
  rw [hy, mem_sphere_zero_iff_norm, norm_zero] at h1
  exact zero_ne_one h1

lemma sts_ks {x : sphere (0 : E × ℝ) 1} (hx : 0 < nu x.1 + x.1.2) : sts (ks x.1) = x := by
  apply Subtype.ext
  show ‖st (ks x.1)‖⁻¹ • st (ks x.1) = x.1
  have hN := nu_pos (sphere_ne x)
  have h1 : ‖x.1‖ = 1 := by simpa using x.2
  rw [st_ks hx, norm_smul, h1, mul_one, norm_inv, Real.norm_of_nonneg hN.le, inv_inv, smul_smul,
    mul_inv_cancel₀ hN.ne', one_smul]

lemma south_of_den {x : sphere (0 : E × ℝ) 1} (hx : ¬ 0 < nu x.1 + x.1.2) :
    x.1 = ((0 : E), (-1 : ℝ)) := by
  have h1 := abs_le_nu x.1
  have h2 := neg_abs_le x.1.2
  have h3 : nu x.1 = -x.1.2 := by linarith [not_lt.mp hx]
  have h4 := nu_sq x.1
  rw [h3] at h4
  have h5 : ‖x.1.1‖ ^ 2 = 0 := by linarith [neg_sq x.1.2]
  have h6 : x.1.1 = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5)
  have h7 : ‖x.1‖ = 1 := by simpa using x.2
  rw [Prod.norm_def, h6, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs] at h7
  have h8 := nu_nonneg x.1
  rw [abs_of_nonpos (by linarith)] at h7
  exact Prod.ext h6 (by show x.1.2 = -1; linarith)

end Ks

/-- Compression of the sphere towards a neighbourhood of an arc. -/
lemma exists_compression {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [TopologicalSpace M]
    (k : C(sphere (0 : E × ℝ) 1, M)) {V : Set M} (hV : IsOpen V) {q : M}
    {v : E} {τ : ℝ → E} {B : ℝ} (hv : ‖v‖ = 1) (hτ : Continuous τ)
    (hτv : ∀ s, inner ℝ (τ s) v = 0) (hB : ∀ s, ‖τ s‖ ≤ B)
    (hq : ∀ x, k x = q → ∃ σ : ℝ, |σ| < 1 ∧ x = sts (σ • v + τ σ))
    (harc : ∀ σ ∈ Icc (-1 : ℝ) 1, k (sts (σ • v + τ σ)) ∈ V)
    (hlow : ∀ x, x.1.2 ≤ 0 → k x ≠ q) :
    ∃ k' : C(sphere (0 : E × ℝ) 1, M), k.Homotopic k' ∧ (∀ x, 0 ≤ x.1.2 → k' x ∈ V) ∧
      ∀ x, x.1.2 ≤ 0 → k' x ≠ q := by
  classical
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- thickness of the tube
  let arc : ℝ → E := fun σ => σ • v + τ σ
  have harcc : Continuous arc := (continuous_id.smul continuous_const).add hτ
  have hJ : IsCompact (arc '' Icc (-1) 1) := isCompact_Icc.image harcc
  have hO : IsOpen {y : E | k (sts y) ∈ V} := hV.preimage (k.continuous.comp continuous_sts)
  obtain ⟨δ₁, hδ₁, hth⟩ := hJ.exists_thickening_subset_open hO (by
    rintro _ ⟨σ, hσ, rfl⟩; exact harc σ hσ)
  set δ₀ := min 1 (δ₁ / 4) with hδ₀
  have hδ₀p : 0 < δ₀ := lt_min one_pos (by positivity)
  have hδ₀1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀δ : δ₀ ≤ δ₁ / 4 := min_le_right _ _
  let δ : ℝ → ℝ := fun r => δ₀ + (1 - δ₀) * max 0 (min (r - 1) 1)
  have hδc : Continuous δ := by fun_prop
  have hδp : ∀ r, 0 < δ r := fun r => by
    have h1 : 0 ≤ (1 - δ₀) * max 0 (min (r - 1) 1) :=
      mul_nonneg (by linarith) (le_max_left _ _)
    show 0 < δ₀ + (1 - δ₀) * max 0 (min (r - 1) 1)
    linarith
  have hδ2 : ∀ r, 2 ≤ r → δ r = 1 := fun r hr => by
    show δ₀ + (1 - δ₀) * max 0 (min (r - 1) 1) = 1
    rw [min_eq_right (by linarith), max_eq_right zero_le_one]; ring
  have hδ1 : ∀ r, r ≤ 1 → δ r = δ₀ := fun r hr => by
    show δ₀ + (1 - δ₀) * max 0 (min (r - 1) 1) = δ₀
    rw [max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero, add_zero]
  let Λ : ℝ × E → E := fun p => inner ℝ p.2 v • v +
    (1 - p.1 + p.1 * δ ‖p.2‖) • (p.2 - inner ℝ p.2 v • v) + p.1 • τ (inner ℝ p.2 v)
  have hΛc : Continuous Λ := by
    have h1 : Continuous fun p : ℝ × E => (inner ℝ p.2 v : ℝ) := continuous_snd.inner continuous_const
    have h2 : Continuous fun p : ℝ × E => (inner ℝ p.2 v : ℝ) • v := h1.smul continuous_const
    have h3 : Continuous fun p : ℝ × E => (1 - p.1 + p.1 * δ ‖p.2‖) :=
      (continuous_const.sub continuous_fst).add
        (continuous_fst.mul (hδc.comp continuous_snd.norm))
    exact (h2.add (h3.smul (continuous_snd.sub h2))).add (continuous_fst.smul (hτ.comp h1))
  have hΛ0 : ∀ y, Λ (0, y) = y := by
    intro y
    show inner ℝ y v • v + (1 - 0 + 0 * δ ‖y‖) • (y - inner ℝ y v • v) +
      (0 : ℝ) • τ (inner ℝ y v) = y
    rw [zero_mul, sub_zero, add_zero, one_smul, zero_smul, add_zero]
    abel
  have hΛv : ∀ s y, inner ℝ (Λ (s, y)) v = (inner ℝ y v : ℝ) := by
    intro s y
    show inner ℝ (inner ℝ y v • v + (1 - s + s * δ ‖y‖) • (y - inner ℝ y v • v) +
      s • τ (inner ℝ y v)) v = (inner ℝ y v : ℝ)
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_sub_left, inner_smul_left, hvv, hτv]
    simp
  have hΛfar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 2 ≤ ‖y‖ → ‖y‖ ≤ ‖Λ (s, y)‖ + B := by
    intro s hs y hy
    have h1 : y = Λ (s, y) - s • τ (inner ℝ y v) := by
      show y = inner ℝ y v • v + (1 - s + s * δ ‖y‖) • (y - inner ℝ y v • v) +
        s • τ (inner ℝ y v) - s • τ (inner ℝ y v)
      rw [hδ2 _ hy, mul_one, sub_add_cancel, one_smul]
      abel
    have h2 : ‖s • τ (inner ℝ y v)‖ ≤ B := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖τ (inner ℝ y v)‖ ≤ 1 * ‖τ (inner ℝ y v)‖ :=
            mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hB _
    calc ‖y‖ = ‖Λ (s, y) - s • τ (inner ℝ y v)‖ := by rw [← h1]
      _ ≤ ‖Λ (s, y)‖ + ‖s • τ (inner ℝ y v)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  let U : Set (unitInterval × sphere (0 : E × ℝ) 1) := {p | 0 < nu p.2.1 + p.2.1.2}
  have hv2 : Continuous fun p : unitInterval × sphere (0 : E × ℝ) 1 => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hU : IsOpen U := isOpen_lt continuous_const
    ((continuous_nu.comp hv2).add (continuous_snd.comp hv2))
  let φ : unitInterval × sphere (0 : E × ℝ) 1 → E := fun p => Λ (p.1.1, ks p.2.1)
  have hφ : ContinuousOn φ U := by
    refine hΛc.comp_continuousOn (ContinuousOn.prodMk
      (continuous_subtype_val.comp continuous_fst).continuousOn ?_)
    exact continuousOn_ks.comp hv2.continuousOn fun p hp => hp
  have hcl : ∀ R : ℝ, IsClosed {z | z ∈ U ∧ ‖φ z‖ ≤ R} := by
    intro R
    set R' := max 2 (R + B) with hR'
    have hC : IsClosed (sts '' closedBall (0 : E) R') :=
      ((isCompact_closedBall (0 : E) R').image continuous_sts).isClosed
    have h1 : {z | z ∈ U ∧ ‖φ z‖ ≤ R} =
        (Prod.snd ⁻¹' (sts '' closedBall (0 : E) R')) ∩ φ ⁻¹' closedBall 0 R := by
      ext z
      constructor
      · rintro ⟨hzU, hz⟩
        refine ⟨⟨ks z.2.1, ?_, sts_ks hzU⟩, by simpa using hz⟩
        rw [mem_closedBall_zero_iff]
        by_cases h2 : 2 ≤ ‖ks z.2.1‖
        · have h3 := hΛfar z.1.1 z.1.2 _ h2
          have h4 : ‖Λ (z.1.1, ks z.2.1)‖ ≤ R := hz
          exact le_max_of_le_right (by linarith)
        · exact le_max_of_le_left (not_le.mp h2).le
      · rintro ⟨⟨y, -, hy⟩, hz⟩
        refine ⟨?_, by simpa using hz⟩
        show 0 < nu z.2.1 + z.2.1.2
        rw [← hy]
        exact sts_den y
    rw [h1]
    refine ContinuousOn.preimage_isClosed_of_isClosed (hφ.mono ?_)
      (hC.preimage continuous_snd) isClosed_closedBall
    rintro z ⟨y, -, hy⟩
    show 0 < nu z.2.1 + z.2.1.2
    rw [← hy]
    exact sts_den y
  let F : unitInterval × sphere (0 : E × ℝ) 1 → E × ℝ :=
    fun z => if z ∈ U then st (φ z) else ((0 : E), (-1 : ℝ))
  have hFc : Continuous F := ext_continuous hU hφ hcl
  have hFn : ∀ z, F z ≠ 0 := by
    intro z
    show (if z ∈ U then st (φ z) else ((0 : E), (-1 : ℝ))) ≠ 0
    split_ifs
    · exact st_ne_zero _
    · intro h
      have h1 : (-1 : ℝ) = 0 := congrArg Prod.snd h
      norm_num at h1
  let G : unitInterval × sphere (0 : E × ℝ) 1 → sphere (0 : E × ℝ) 1 := fun z =>
    ⟨‖F z‖⁻¹ • F z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hFn z))]⟩
  have hGc : Continuous G := Continuous.subtype_mk ((hFc.norm.inv₀ fun z =>
    norm_ne_zero_iff.mpr (hFn z)).smul hFc) _
  have hGU : ∀ z ∈ U, G z = sts (φ z) := by
    intro z hz
    apply Subtype.ext
    show ‖F z‖⁻¹ • F z = ‖st (φ z)‖⁻¹ • st (φ z)
    have h1 : F z = st (φ z) := if_pos hz
    rw [h1]
  have hGn : ∀ z, z ∉ U → G z = z.2 := by
    intro z hz
    apply Subtype.ext
    show ‖F z‖⁻¹ • F z = z.2.1
    have h1 : F z = z.2.1 := by
      rw [south_of_den (x := z.2) hz]
      exact if_neg hz
    have h2 : ‖z.2.1‖ = 1 := by simpa using z.2.2
    rw [h1, h2, inv_one, one_smul]
  have hUx : ∀ x : sphere (0 : E × ℝ) 1, 0 ≤ x.1.2 → 0 < nu x.1 + x.1.2 := fun x hx => by
    have := nu_pos (sphere_ne x)
    linarith
  refine ⟨⟨fun x => k (G (1, x)), k.continuous.comp (hGc.comp (by fun_prop))⟩,
    ⟨⟨⟨fun p => k (G p), k.continuous.comp hGc⟩, fun x => ?_, fun x => rfl⟩⟩, ?_, ?_⟩
  · show k (G (0, x)) = k x
    congr 1
    by_cases h : ((0 : unitInterval), x) ∈ U
    · rw [hGU _ h]
      show sts (Λ (((0 : unitInterval) : ℝ), ks x.1)) = x
      rw [Set.Icc.coe_zero, hΛ0, sts_ks h]
    · exact hGn _ h
  · intro x hx
    show k (G (1, x)) ∈ V
    have h1 : ((1 : unitInterval), x) ∈ U := hUx x hx
    rw [hGU _ h1]
    have h2 : ‖ks x.1‖ ≤ 1 := norm_ks_le (hUx x hx) hx
    have h3 : |(inner ℝ (ks x.1) v : ℝ)| ≤ 1 := by
      have h4 := abs_real_inner_le_norm (ks x.1) v
      rw [hv, mul_one] at h4
      exact h4.trans h2
    have h4 : Λ (((1 : unitInterval) : ℝ), ks x.1) ∈ {y : E | k (sts y) ∈ V} := by
      apply hth
      rw [mem_thickening_iff]
      refine ⟨arc (inner ℝ (ks x.1) v), ⟨_, abs_le.mp h3, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have h5 : Λ (((1 : unitInterval) : ℝ), ks x.1) - arc (inner ℝ (ks x.1) v) =
          δ₀ • (ks x.1 - inner ℝ (ks x.1) v • v) := by
        show inner ℝ (ks x.1) v • v + (1 - ((1 : unitInterval) : ℝ) +
          ((1 : unitInterval) : ℝ) * δ ‖ks x.1‖) • (ks x.1 - inner ℝ (ks x.1) v • v) +
          ((1 : unitInterval) : ℝ) • τ (inner ℝ (ks x.1) v) -
          (inner ℝ (ks x.1) v • v + τ (inner ℝ (ks x.1) v)) = _
        rw [Set.Icc.coe_one, hδ1 _ h2, sub_self, zero_add, one_mul, one_smul]
        abel
      have h6 : ‖ks x.1 - inner ℝ (ks x.1) v • v‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
        linarith
      rw [h5, norm_smul, Real.norm_of_nonneg hδ₀p.le]
      calc δ₀ * ‖ks x.1 - inner ℝ (ks x.1) v • v‖ ≤ δ₀ * 2 :=
            mul_le_mul_of_nonneg_left h6 hδ₀p.le
        _ < δ₁ := by linarith
    exact h4
  · intro x hx h
    have h' : k (G (1, x)) = q := h
    by_cases h1 : ((1 : unitInterval), x) ∈ U
    · rw [hGU _ h1] at h'
      obtain ⟨σ, hσ, hσ'⟩ := hq _ h'
      have h2 : Λ (((1 : unitInterval) : ℝ), ks x.1) = σ • v + τ σ := by
        have h3 := congrArg (fun z : sphere (0 : E × ℝ) 1 => ks z.1) hσ'
        rwa [ks_sts, ks_sts] at h3
      have h3 : (inner ℝ (ks x.1) v : ℝ) = σ := by
        rw [← hΛv ((1 : unitInterval) : ℝ) (ks x.1), h2, inner_add_left, inner_smul_left, hvv, hτv]
        simp
      have h4 : δ ‖ks x.1‖ • (ks x.1 - σ • v) = 0 := by
        have h5 : inner ℝ (ks x.1) v • v + (1 - ((1 : unitInterval) : ℝ) +
          ((1 : unitInterval) : ℝ) * δ ‖ks x.1‖) • (ks x.1 - inner ℝ (ks x.1) v • v) +
          ((1 : unitInterval) : ℝ) • τ (inner ℝ (ks x.1) v) = σ • v + τ σ := h2
        rw [Set.Icc.coe_one, h3, sub_self, zero_add, one_mul, one_smul, add_right_comm] at h5
        exact left_eq_add.mp h5.symm
      have h5 : ks x.1 = σ • v :=
        sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left (hδp _).ne')
      have h6 := one_le_norm_ks h1 hx
      rw [h5, norm_smul, hv, mul_one, Real.norm_eq_abs] at h6
      linarith
    · rw [hGn _ h1] at h'
      exact hlow x hx h'

end OMA.H3mo

namespace OMA.H3mo
open Set Metric Topology Filter

/-- A map which sends the upper half to a chart can be made conical there. -/
lemma exists_cone {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] (χ : E → M) (hχ : IsOpenEmbedding χ)
    (k : C(sphere (0 : E × ℝ) 1, M)) (h1 : ∀ x, 0 ≤ x.1.2 → k x ∈ range χ)
    (h2 : ∀ x, x.1.2 ≤ 0 → k x ≠ χ 0) :
    ∃ (k' : C(sphere (0 : E × ℝ) 1, M)) (χ' : E → M) (w : E → E), k.Homotopic k' ∧
      IsOpenEmbedding χ' ∧ χ' 0 = χ 0 ∧ Adm w ∧ (∀ x, 0 ≤ x.1.2 → k' x = χ' (w x.1.1)) ∧
      ∀ x, x.1.2 ≤ 0 → ∀ y, ‖y‖ ≤ 1 → k' x ≠ χ' y := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let inv := (hχ.toOpenPartialHomeomorph χ).symm
  have hinv : ∀ y, inv (χ y) = y := fun y => hχ.toOpenPartialHomeomorph_left_inv χ
  have hinvr : ∀ m ∈ range χ, χ (inv m) = m := by
    rintro _ ⟨y, rfl⟩
    rw [hinv]
  have hinvc : ContinuousOn inv (range χ) := by
    have h1 : (hχ.toOpenPartialHomeomorph χ).target = range χ := hχ.toOpenPartialHomeomorph_target χ
    rw [← h1]
    exact (hχ.toOpenPartialHomeomorph χ).continuousOn_symm
  -- the equator
  let eq : sphere (0 : E) 1 → sphere (0 : E × ℝ) 1 := fun u => ⟨(u.1, 0), by
    have h3 : ‖u.1‖ = 1 := by simpa using u.2
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, h3, norm_zero, max_eq_left zero_le_one]⟩
  have heq : Continuous eq := Continuous.subtype_mk (by fun_prop) _
  have heq1 : ∀ x : sphere (0 : E × ℝ) 1, ∀ h : x.1.2 = 0, ∃ h' : x.1.1 ∈ sphere (0 : E) 1,
      eq ⟨x.1.1, h'⟩ = x := by
    intro x h
    have h3 : ‖x.1‖ = 1 := by simpa using x.2
    rw [Prod.norm_def, h, norm_zero, max_eq_left (norm_nonneg _)] at h3
    exact ⟨by simpa using h3, Subtype.ext (Prod.ext rfl h.symm)⟩
  let g : sphere (0 : E) 1 → E := fun u => inv (k (eq u))
  have hg : Continuous g := hinvc.comp_continuous (k.continuous.comp heq) fun u => h1 _ le_rfl
  have hgn : ∀ u, g u ≠ 0 := by
    intro u hu
    refine h2 (eq u) le_rfl ?_
    have h3 : χ (inv (k (eq u))) = k (eq u) := hinvr _ (h1 _ le_rfl)
    have h4 : inv (k (eq u)) = 0 := hu
    rw [← h3, h4]
  obtain ⟨w, hw, hwh, hwg⟩ := exists_hom_ext_sphere g hg
  have hwA : Adm w := adm_of_ext hw hwh fun x hx => by
    rw [hwg ⟨x, hx⟩]; exact hgn _
  have hwe : ∀ x : sphere (0 : E × ℝ) 1, x.1.2 = 0 → w x.1.1 = inv (k x) := by
    intro x hx
    obtain ⟨h3, h4⟩ := heq1 x hx
    have h5 : w x.1.1 = inv (k (eq ⟨x.1.1, h3⟩)) := hwg ⟨x.1.1, h3⟩
    rw [h5, h4]
  -- the homotopy
  have hv2 : Continuous fun p : unitInterval × sphere (0 : E × ℝ) 1 => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  let Z₁ : Set (unitInterval × sphere (0 : E × ℝ) 1) := {p | 0 ≤ p.2.1.2}
  let Z₂ : Set (unitInterval × sphere (0 : E × ℝ) 1) := {p | p.2.1.2 ≤ 0}
  have hZ₁ : IsClosed Z₁ := isClosed_le continuous_const (continuous_snd.comp hv2)
  have hZ₂ : IsClosed Z₂ := isClosed_le (continuous_snd.comp hv2) continuous_const
  have hs1 : Continuous fun p : unitInterval × sphere (0 : E × ℝ) 1 => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨H, hH, hH1, hH2⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.paste_closed
      hZ₁ hZ₂ (f := fun p => χ ((1 - (p.1 : ℝ)) • inv (k p.2) + (p.1 : ℝ) • w p.2.1.1))
      (g := fun p => k p.2) (by
        refine hχ.continuous.comp_continuousOn (ContinuousOn.add (ContinuousOn.smul
          (continuous_const.sub hs1).continuousOn ?_) ?_)
        · exact hinvc.comp (k.continuous.comp continuous_snd).continuousOn fun p hp => h1 _ hp
        · exact (hs1.smul (hw.comp (continuous_fst.comp hv2))).continuousOn)
      (k.continuous.comp continuous_snd).continuousOn (by
        rintro ⟨s, x⟩ ⟨hx, hx'⟩
        have h3 : x.1.2 = 0 := le_antisymm hx' hx
        show χ ((1 - (s : ℝ)) • inv (k x) + (s : ℝ) • w x.1.1) = k x
        rw [hwe x h3, ← add_smul, sub_add_cancel, one_smul]
        exact hinvr _ (h1 _ hx))
  have hHc : Continuous H := by
    have h3 : Z₁ ∪ Z₂ = univ := eq_univ_of_forall fun p => le_total 0 p.2.1.2
    rw [h3] at hH
    exact continuousOn_univ.mp hH
  let k' : C(sphere (0 : E × ℝ) 1, M) := ⟨fun x => H (1, x), hHc.comp (by fun_prop)⟩
  have hk'1 : ∀ x, 0 ≤ x.1.2 → k' x = χ (w x.1.1) := by
    intro x hx
    have h3 : H (1, x) = χ ((1 - ((1 : unitInterval) : ℝ)) • inv (k x) +
      ((1 : unitInterval) : ℝ) • w x.1.1) := hH1 (show ((1 : unitInterval), x) ∈ Z₁ from hx)
    show H (1, x) = _
    rw [h3, Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
  have hk'2 : ∀ x, x.1.2 ≤ 0 → k' x = k x := fun x hx =>
    hH2 (show ((1 : unitInterval), x) ∈ Z₂ from hx)
  have hkk' : k.Homotopic k' := by
    refine ⟨⟨⟨H, hHc⟩, fun x => ?_, fun x => rfl⟩⟩
    show H (0, x) = k x
    rcases le_total 0 x.1.2 with hx | hx
    · have h3 : H (0, x) = χ ((1 - ((0 : unitInterval) : ℝ)) • inv (k x) +
        ((0 : unitInterval) : ℝ) • w x.1.1) := hH1 (show ((0 : unitInterval), x) ∈ Z₁ from hx)
      rw [h3, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hinvr _ (h1 _ hx)
    · exact hH2 (show ((0 : unitInterval), x) ∈ Z₂ from hx)
  -- shrink the chart
  have hDc : IsCompact (k '' {x | x.1.2 ≤ 0}) := by
    refine IsCompact.image (IsClosed.isCompact ?_) k.continuous
    exact isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const
  have hW : IsOpen (χ ⁻¹' (k '' {x | x.1.2 ≤ 0})ᶜ) :=
    hDc.isClosed.isOpen_compl.preimage hχ.continuous
  have hW0 : (0 : E) ∈ χ ⁻¹' (k '' {x | x.1.2 ≤ 0})ᶜ := by
    rintro ⟨x, hx, h⟩
    exact h2 x hx h
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hW 0 hW0
  have hε : 0 < ε₀ / 2 := half_pos hε₀
  refine ⟨k', fun y => χ ((ε₀ / 2) • y), fun y => (ε₀ / 2)⁻¹ • w y, hkk',
    hχ.comp (Homeomorph.smulOfNeZero (ε₀ / 2) hε.ne').isOpenEmbedding, ?_, ?_, ?_, ?_⟩
  · show χ ((ε₀ / 2) • (0 : E)) = χ 0
    rw [smul_zero]
  · refine ⟨hwA.cont.const_smul _, fun r hr x => ?_, fun x hx => ?_⟩
    · show (ε₀ / 2)⁻¹ • w (r • x) = r • ((ε₀ / 2)⁻¹ • w x)
      rw [hwA.hom r hr, smul_comm]
    · exact hwA.nz x ((smul_eq_zero.mp hx).resolve_left (inv_ne_zero hε.ne'))
  · intro x hx
    show k' x = χ ((ε₀ / 2) • ((ε₀ / 2)⁻¹ • w x.1.1))
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    exact hk'1 x hx
  · intro x hx y hy h3
    have h4 : k' x = χ ((ε₀ / 2) • y) := h3
    rw [hk'2 x hx] at h4
    have h5 : (ε₀ / 2) • y ∈ ball (0 : E) ε₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith
    exact hball h5 ⟨x, hx, h4⟩

/-- Conical form of a map from the four dimensional sphere. -/
lemma exists_cone_form {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (e : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1))
    (L : EuclideanSpace ℝ (Fin (4 + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) × ℝ)
    (k₀ : C(sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1, M)) (q : M)
    (ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1))
    (hρ : ∀ x, ∃ r : ℝ, 0 < r ∧ L (ρ x).1 = r • x.1) :
    ∃ (k : C(sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1, M)) (χ : EuclideanSpace ℝ (Fin 4) → M)
      (w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)), (k₀.comp ρ).Homotopic k ∧
      IsOpenEmbedding χ ∧ χ 0 = q ∧ Adm w ∧ (∀ x, 0 ≤ x.1.2 → k x = χ (w x.1.1)) ∧
      ∀ x, x.1.2 ≤ 0 → ∀ y, ‖y‖ ≤ 1 → k x ≠ χ y := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hr5 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hr5 _ _)
  obtain ⟨χ, hχ, hχ0⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3.exists_centered_chart
      (EuclideanSpace ℝ (Fin 4)) q
  -- finite preimage, disjoint from the lower half
  obtain ⟨k₁, hk₁, hk₁f, -⟩ := exists_finite_preimage χ hχ k₀ (D := ∅) isCompact_empty
    fun z hz => absurd hz (notMem_empty z)
  let K : Set (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) := {z | (L z.1).2 ≤ 0}
  have hK : IsCompact K := (isClosed_le (continuous_snd.comp (L.continuous.comp
    continuous_subtype_val)) continuous_const).isCompact
  have hnp : (((0 : EuclideanSpace ℝ (Fin 4)), (1 : ℝ)) : EuclideanSpace ℝ (Fin 4) × ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
  have hKp : Kᶜ.Nonempty := by
    obtain ⟨r, hr0, hr1⟩ := hρ ⟨_, hnp⟩
    refine ⟨ρ ⟨_, hnp⟩, fun h => ?_⟩
    have h1 : (L (ρ ⟨_, hnp⟩).1).2 ≤ 0 := h
    rw [hr1] at h1
    have h2 : r * 1 ≤ 0 := h1
    linarith
  obtain ⟨p, hp1, hp2, -⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.push_finite
      hr K hK hKp _ hk₁f
  let k₂ := k₁.comp p
  have hk₂ : k₁.Homotopic k₂ := by
    have h1 := (ContinuousMap.Homotopic.refl k₁).comp hp1
    rwa [ContinuousMap.comp_id] at h1
  obtain ⟨k₃, hk₃, hk₃f, hk₃K⟩ := exists_finite_preimage χ hχ k₂ hK fun z hz h => hp2 z hz h
  -- transfer to the unit sphere of the product
  have hρi : Function.Injective ρ := by
    intro x y hxy
    obtain ⟨r, hr0, hr1⟩ := hρ x
    obtain ⟨r', hr0', hr1'⟩ := hρ y
    rw [hxy, hr1'] at hr1
    have hx : ‖x.1‖ = 1 := by simpa using x.2
    have hy : ‖y.1‖ = 1 := by simpa using y.2
    have h1 := congrArg norm hr1
    rw [norm_smul, norm_smul, hx, hy, mul_one, mul_one, Real.norm_of_nonneg hr0.le,
      Real.norm_of_nonneg hr0'.le] at h1
    rw [h1] at hr1
    exact Subtype.ext (smul_right_injective _ hr0.ne' hr1).symm
  let k₄ := k₃.comp ρ
  have hk₄f : (k₄ ⁻¹' {χ 0}).Finite := by
    have h1 : k₄ ⁻¹' {χ 0} = ρ ⁻¹' (k₃ ⁻¹' {χ 0}) := rfl
    rw [h1]
    exact hk₃f.preimage hρi.injOn
  have hk₄l : ∀ x, x.1.2 ≤ 0 → k₄ x ≠ χ 0 := by
    intro x hx
    refine hk₃K (ρ x) ?_
    obtain ⟨r, hr0, hr1⟩ := hρ x
    show (L (ρ x).1).2 ≤ 0
    rw [hr1]
    exact mul_nonpos_of_nonneg_of_nonpos hr0.le hx
  have hk₄u : ∀ x, k₄ x = χ 0 → 0 < x.1.2 := fun x hx => by
    by_contra h
    exact hk₄l x (not_lt.mp h) hx
  -- the arc through the preimages
  obtain ⟨v, τ, B, hv, hτ, hτv, hτB, hA⟩ := exists_spine
    (A := (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => ks x.1) '' (k₄ ⁻¹' {χ 0}))
    (hk₄f.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hk₄u x hx
      exact norm_ks_lt (by linarith [nu_nonneg x.1]) h1)
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hpre : ∀ x, k₄ x = χ 0 → ∃ σ : ℝ, |σ| < 1 ∧ x = sts (σ • v + τ σ) := by
    intro x hx
    have h1 := hk₄u x hx
    have h2 : 0 < nu x.1 + x.1.2 := by linarith [nu_nonneg x.1]
    refine ⟨inner ℝ (ks x.1) v, ?_, ?_⟩
    · have h3 := abs_real_inner_le_norm (ks x.1) v
      rw [hv, mul_one] at h3
      exact h3.trans_lt (norm_ks_lt h2 h1)
    · rw [← hA _ ⟨x, hx, rfl⟩, sts_ks h2]
  have harcc : Continuous fun σ : ℝ => σ • v + τ σ :=
    (continuous_id.smul continuous_const).add hτ
  obtain ⟨k₅, hk₅, hk₅q, hk₅a⟩ := exists_merge e χ hχ k₄ (fun σ => sts (σ • v + τ σ))
    (continuous_sts.comp harcc) (by
      intro σ _ σ' _ h
      have h1 : ks (sts (σ • v + τ σ)).1 = ks (sts (σ' • v + τ σ')).1 := by
        rw [show sts (σ • v + τ σ) = sts (σ' • v + τ σ') from h]
      rw [ks_sts, ks_sts] at h1
      have h2 := congrArg (fun y => (inner ℝ y v : ℝ)) h1
      simp only [inner_add_left, inner_smul_left, hvv, hτv] at h2
      simpa using h2) (by
      intro x hx
      obtain ⟨σ, hσ, hσ'⟩ := hpre x hx
      exact ⟨σ, abs_le.mp hσ.le, hσ'.symm⟩)
  obtain ⟨k₆, hk₆, hk₆u, hk₆l⟩ := exists_compression k₅ hχ.isOpen_range (q := χ 0) hv hτ hτv hτB
    (fun x hx => hpre x (hk₅q x hx)) hk₅a (fun x hx h => hk₄l x hx (hk₅q x h))
  obtain ⟨k₇, χ', w, hk₇, hχ', hχ'0, hw, h1, h2⟩ := exists_cone χ hχ k₆ hk₆u hk₆l
  refine ⟨k₇, χ', w, ?_, hχ', hχ'0.trans hχ0, hw, h1, h2⟩
  have h3 : (k₀.comp ρ).Homotopic k₄ :=
    ((hk₁.trans hk₂).trans hk₃).comp (ContinuousMap.Homotopic.refl ρ)
  exact ((h3.trans hk₅).trans hk₆).trans hk₇

end OMA.H3mo

namespace OMA.H3mo
open Set Metric Topology Filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59e7b76cdc7c911437eb29a9ac23798f416351a1/reductions/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R2.lean (via LTS Wiki), lemma cone_fill
/-- Extension of a null homotopic map from the sphere to the ball. -/
lemma cone_fill_of {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [ProperSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : ContinuousOn f (sphere 0 1))
    (hnull : ∀ v : C(sphere (0 : E) 1,Y), (∀ x, v x = f x) → v.Nullhomotopic) :
    ∃ g, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  classical
  let S := sphere (0 : E) 1
  let D := closedBall (0 : E) 1
  let v : C(S,Y) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨y, hy⟩ := hnull v fun _ => rfl
  obtain ⟨H⟩ := hy.symm
  have hu (x : S) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hn (t : unitInterval) (x : S) : ‖t.val • x.val‖ = t.val := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1, hu, mul_one]
  let q : C(unitInterval × S, D) :=
    ⟨fun z => ⟨z.1.val • z.2.val, mem_closedBall_zero_iff.mpr
      ((hn _ _).trans_le z.1.property.2)⟩, by fun_prop⟩
  have sur : Function.Surjective q := by
    intro z
    by_cases hz : z.val = 0
    · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
      refine ⟨(0,⟨x,hx⟩), Subtype.ext ?_⟩
      change (0 : ℝ) • x = z.val
      rw [zero_smul,hz]
    · exact ⟨(⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩,
        ⟨NormedSpace.normalize z.val, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩),
        Subtype.ext (NormedSpace.norm_smul_normalize _)⟩
  have hq : IsQuotientMap q := .of_surjective_continuous sur q.continuous
  have factors : Function.FactorsThrough H.toContinuousMap q := by
    rintro ⟨t,x⟩ ⟨s,z⟩ h
    have e : t.val • x.val = s.val • z.val := congrArg Subtype.val h
    have e' := congrArg norm e
    rw [hn, hn] at e'
    have eq : t = s := Subtype.ext e'
    subst s
    by_cases ht : t.val = 0
    · have he : t = 0 := Subtype.ext ht
      change H (t,x) = H (t,z)
      rw [he, H.apply_zero, H.apply_zero]
      rfl
    · have hz : x = z := Subtype.ext ((smul_right_inj ht).mp e)
      rw [hz]
  let w := hq.lift H.toContinuousMap factors
  let g := Function.extend (Subtype.val : D → E) w f
  have hg (x : D) : g x.val = w x := Subtype.val_injective.extend_apply w f x
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr
    (w.continuous.congr (fun x => (hg x).symm)), ?_⟩
  intro x hx
  let z : S := ⟨x,hx⟩
  have he : g (q (1,z)).val = f x := (hg _).trans
    ((DFunLike.congr_fun (hq.lift_comp H.toContinuousMap factors) (1,z)).trans (H.apply_one z))
  change g ((1 : ℝ) • x) = f x at he
  rwa [one_smul] at he

/-- Homotopic maps on the unit sphere have homotopic homogeneous extensions. -/
lemma sim_of_hty {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ProperSpace E] {f g : E → F} (hf : Adm f) (hg : Adm g)
    (h : Hty (fun x : sphere (0 : E) 1 => f x.1) (fun x : sphere (0 : E) 1 => g x.1)) :
    Sim f g := by
  classical
  obtain ⟨H, hH, hn, h0, h1⟩ := h
  let H' : ℝ × E → F := fun p =>
    if h : p.2 ∈ sphere (0 : E) 1 then H (p.1, ⟨p.2, h⟩) else 0
  have hH' : ∀ s, ∀ x, ∀ hx : x ∈ sphere (0 : E) 1, H' (s, x) = H (s, ⟨x, hx⟩) :=
    fun s x hx => dif_pos hx
  refine sim_of_sphere hf hg H' ?_ ?_ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1) =>
        H (z.1.1, ⟨z.1.2, z.2.2⟩) :=
      hH.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    refine h2.congr fun z => ?_
    exact (hH' z.1.1 z.1.2 z.2.2).symm
  · intro s _ x hx
    rw [hH' s x hx]
    exact hn _ _
  · intro x hx
    rw [hH' 0 x hx]
    exact h0 _
  · intro x hx
    rw [hH' 1 x hx]
    exact h1 _

lemma connected_of_sphere {M : Type} [TopologicalSpace M]
    (e : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)) :
    PathConnectedSpace M := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr _ zero_le_one)
  rw [pathConnectedSpace_iff]
  obtain ⟨H⟩ := e.left_inv
  have h (x : M) : Joined (e.invFun (e x)) x := ⟨H.evalAt x⟩
  refine ⟨⟨e.invFun (Classical.arbitrary _)⟩, fun x y => ?_⟩
  exact (h x).symm.trans (((PathConnectedSpace.joined (e x) (e y)).map
    e.invFun.continuous).trans (h y))

/-- The boundary of a chart ball is null homotopic in the punctured manifold. -/
lemma exists_null_sphere {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (e : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)) (q : M) :
    ∃ χ : EuclideanSpace ℝ (Fin 4) → M, IsOpenEmbedding χ ∧ χ 0 = q ∧
      ∀ j : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ↥(({q} : Set M)ᶜ)),
        (∀ u, (j u).1 = χ u.1) → j.Nullhomotopic := by
  classical
  have : PathConnectedSpace M := connected_of_sphere e
  let L : EuclideanSpace ℝ (Fin (4 + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        Module.finrank_self])
  have hLn : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1, L.symm x.1 ≠ 0 := fun x h =>
    sphere_ne x ((map_eq_zero_iff L.symm L.symm.injective).mp h)
  let ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
    ⟨fun x => ⟨‖L.symm x.1‖⁻¹ • L.symm x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hLn x))]⟩, by
      have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => L.symm x.1 :=
        L.symm.continuous.comp continuous_subtype_val
      exact Continuous.subtype_mk ((h1.norm.inv₀ fun x =>
        norm_ne_zero_iff.mpr (hLn x)).smul h1) _⟩
  have hρ : ∀ x, ∃ r : ℝ, 0 < r ∧ L (ρ x).1 = r • x.1 := fun x =>
    ⟨‖L.symm x.1‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr (hLn x)), by
      show L (‖L.symm x.1‖⁻¹ • L.symm x.1) = _
      rw [map_smul, L.apply_symm_apply]⟩
  obtain ⟨k, χ, w, hk, hχ, hχ0, hw, hku, hkl⟩ := exists_cone_form e L e.invFun q ρ hρ
  refine ⟨χ, hχ, hχ0, fun j hj => ?_⟩
  obtain ⟨c, hc, hcn, hc1, hc2⟩ := exists_collapse χ hχ
  obtain ⟨θ, hθ, hθh⟩ := exists_sus_collapse e.toFun L χ hχ hc hcn hc1 hc2
  -- the composition with the collapse
  have hck : Hty (c ∘ k)
      (Sus w ∘ fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => x.1) := by
    refine hty_line (hc.comp k.continuous) (hw.sus.cont.comp continuous_subtype_val)
      fun x s hs h => ?_
    have h1 : (1 - s) • (c (k x)).1 + s • w x.1.1 = 0 := congrArg Prod.fst h
    have h2 : (1 - s) * (c (k x)).2 + s * x.1.2 = 0 := congrArg Prod.snd h
    rcases le_total 0 x.1.2 with hx | hx
    · rw [hku x hx, hc1, st_fst, smul_smul, ← add_smul] at h1
      have h3 : 0 < (1 - s) * ((1 + ‖w x.1.1‖ ^ 2)⁻¹ * 2) + s := by
        have h4 : 0 < (1 + ‖w x.1.1‖ ^ 2)⁻¹ * 2 := by positivity
        rcases eq_or_lt_of_le hs.1 with h5 | h5
        · rw [← h5, sub_zero, one_mul, add_zero]; exact h4
        · have := mul_nonneg (sub_nonneg.mpr hs.2) h4.le
          linarith
      have h4 : w x.1.1 = 0 := (smul_eq_zero.mp h1).resolve_left h3.ne'
      have h5 : x.1.1 = 0 := hw.nz _ h4
      rw [hku x hx, hc1, st_snd, h4, norm_zero] at h2
      have h6 : x.1.2 ≠ 0 := fun h6 => sphere_ne x (Prod.ext h5 h6)
      have h7 : 0 < x.1.2 := lt_of_le_of_ne hx h6.symm
      have h8 : (1 - s) + s * x.1.2 = 0 := by
        have h9 : ((1 : ℝ) + 0 ^ 2)⁻¹ * (1 - 0 ^ 2) = 1 := by norm_num
        rwa [h9, mul_one] at h2
      rcases eq_or_lt_of_le hs.1 with h9 | h9
      · rw [← h9] at h8; norm_num at h8
      · have := mul_pos h9 h7
        linarith [hs.2]
    · have h3 : (c (k x)).2 < 0 := by
        by_cases hm : k x ∈ range χ
        · obtain ⟨y, hy⟩ := hm
          have h4 : 1 < ‖y‖ := by
            by_contra h5
            exact hkl x hx y (not_lt.mp h5) hy.symm
          rw [← hy, hc1, st_snd]
          exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)
        · rw [hc2 _ hm]
          show (-1 : ℝ) < 0
          norm_num
      have h4 : s = 1 := by
        by_contra h5
        have h6 : 0 < 1 - s := by
          have := lt_of_le_of_ne hs.2 h5
          linarith
        have h7 := mul_neg_of_pos_of_neg h6 h3
        have h8 := mul_nonpos_of_nonneg_of_nonpos hs.1 hx
        linarith
      rw [h4, sub_self, zero_smul, zero_add, one_smul] at h1
      rw [h4, sub_self, zero_mul, zero_add, one_mul] at h2
      exact sphere_ne x (Prod.ext (hw.nz _ h1) h2)
  -- the chain of homotopies on the sphere
  have hnz : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1, L y.1 ≠ 0 := by
    intro y hy
    have h1 := y.2
    rw [(map_eq_zero_iff L L.injective).mp hy, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  have hφc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1 => L y.1 :=
    L.continuous.comp continuous_subtype_val
  have hchain : Hty (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => x.1)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => Sus (θ ∘ w) x.1) := by
    have a1 : Hty (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => x.1)
        (fun x => L (ρ x).1) := by
      refine hty_line continuous_subtype_val (hφc.comp ρ.continuous) fun x s hs => ?_
      obtain ⟨r, hr0, hr1⟩ := hρ x
      show (1 - s) • x.1 + s • L (ρ x).1 ≠ 0
      rw [hr1, smul_smul, ← add_smul]
      refine smul_ne_zero ?_ (sphere_ne x)
      have h3 : 0 < 1 - s + s * r := by
        rcases eq_or_lt_of_le hs.1 with h9 | h9
        · rw [← h9]; norm_num
        · have := mul_pos h9 hr0
          linarith [hs.2]
      exact h3.ne'
    have a2 : Hty (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => L (ρ x).1)
        (fun x => L (e.toFun (e.invFun (ρ x))).1) := by
      have h1 : ((ContinuousMap.id _).comp ρ).Homotopic ((e.toFun.comp e.invFun).comp ρ) :=
        e.right_inv.symm.comp (ContinuousMap.Homotopic.refl ρ)
      exact homotopic_hty h1 hφc hnz
    have a3 : Hty (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 =>
        L (e.toFun (e.invFun (ρ x))).1) (fun x => L (e.toFun (k x)).1) := by
      have h1 : (e.toFun.comp (e.invFun.comp ρ)).Homotopic (e.toFun.comp k) :=
        (ContinuousMap.Homotopic.refl _).comp hk
      exact homotopic_hty h1 hφc hnz
    have a4 : Hty (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 =>
        L (e.toFun (k x)).1) ((Sus θ ∘ c) ∘ k) := hθh.comp_right k.continuous
    have a5 : Hty (Sus θ ∘ (c ∘ k))
        (Sus θ ∘ (Sus w ∘ fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => x.1)) :=
      hck.comp_left hθ.sus
    have a6 : (Sus θ ∘ (Sus w ∘ fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => x.1)) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 => Sus (θ ∘ w) x.1 := by
      rw [sus_comp]; rfl
    rw [← a6]
    exact (((a1.trans a2).trans a3).trans a4).trans a5
  have hsim1 : Sim id (Sus (θ ∘ w)) := sim_of_hty adm_id (hθ.comp hw).sus hchain
  have hsim2 : Sim (θ ∘ w) id := desusp_four finrank_euclideanSpace_fin (hθ.comp hw) hsim1
  have hsim3 : Sim (w ∘ θ) id := (comm_four finrank_euclideanSpace_fin w θ hw hθ).trans hsim2
  obtain ⟨H, hH, hHA, hH0, hH1⟩ := hsim3.symm
  -- the null homotopy
  have hX : ∀ y, y ≠ 0 → χ y ∈ (({q} : Set M)ᶜ) := fun y hy h =>
    hy (hχ.injective (h.trans hχ0.symm))
  have hun : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u.1 ≠ 0 := by
    intro u hu
    have h1 := u.2
    rw [hu, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  have hθu : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, 0 < ‖θ u.1‖ := fun u =>
    norm_pos_iff.mpr fun h => hun u (hθ.nz _ h)
  have hθc : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => θ u.1 :=
    hθ.cont.comp continuous_subtype_val
  have hθi : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ‖θ u.1‖⁻¹ :=
    hθc.norm.inv₀ fun u => (hθu u).ne'
  have hwθ : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, w (θ u.1) ≠ 0 := fun u h =>
    hun u (hθ.nz _ (hw.nz _ h))
  let j₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ↥(({q} : Set M)ᶜ)) :=
    ⟨fun u => ⟨χ (w (θ u.1)), hX _ (hwθ u)⟩,
      (hχ.continuous.comp (hw.cont.comp hθc)).subtype_mk _⟩
  have b1 : j.Homotopic j₁ := by
    refine ⟨⟨⟨fun p => ⟨χ (H ((p.1 : ℝ), p.2.1)), hX _ fun h => hun p.2 ((hHA _).nz _ h)⟩, ?_⟩,
      fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
    · exact (hχ.continuous.comp (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
    · show χ (H (((0 : unitInterval) : ℝ), u.1)) = (j u).1
      rw [Set.Icc.coe_zero, hH0, hj]; rfl
    · show χ (H (((1 : unitInterval) : ℝ), u.1)) = χ (w (θ u.1))
      rw [Set.Icc.coe_one, hH1]; rfl
  let j₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ↥(({q} : Set M)ᶜ)) :=
    ⟨fun u => ⟨χ (‖θ u.1‖⁻¹ • w (θ u.1)),
      hX _ (smul_ne_zero (inv_ne_zero (hθu u).ne') (hwθ u))⟩,
      (hχ.continuous.comp (hθi.smul (hw.cont.comp hθc))).subtype_mk _⟩
  have b2 : j₁.Homotopic j₂ := by
    refine ⟨⟨⟨fun p => ⟨χ ((1 - (p.1 : ℝ) + (p.1 : ℝ) * ‖θ p.2.1‖⁻¹) • w (θ p.2.1)),
      hX _ (smul_ne_zero ?_ (hwθ p.2))⟩, ?_⟩, fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
    · have h1 := inv_pos.mpr (hθu p.2)
      rcases eq_or_lt_of_le p.1.2.1 with h2 | h2
      · rw [← h2]; norm_num
      · have h3 := mul_pos h2 h1
        have h4 := p.1.2.2
        exact ne_of_gt (by linarith)
    · have h1 : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      exact (hχ.continuous.comp (((continuous_const.sub h1).add
        (h1.mul (hθi.comp continuous_snd))).smul
        ((hw.cont.comp hθc).comp continuous_snd))).subtype_mk _
    · show χ ((1 - ((0 : unitInterval) : ℝ) + ((0 : unitInterval) : ℝ) * ‖θ u.1‖⁻¹) •
        w (θ u.1)) = χ (w (θ u.1))
      rw [Set.Icc.coe_zero, zero_mul, add_zero, sub_zero, one_smul]
    · show χ ((1 - ((1 : unitInterval) : ℝ) + ((1 : unitInterval) : ℝ) * ‖θ u.1‖⁻¹) •
        w (θ u.1)) = χ (‖θ u.1‖⁻¹ • w (θ u.1))
      rw [Set.Icc.coe_one, one_mul, sub_self, zero_add]
  -- push across the lower half
  let pt : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4) × ℝ := fun p =>
    ((1 - (p.1 : ℝ)) • (‖θ p.2.1‖⁻¹ • θ p.2.1), -(p.1 : ℝ))
  have hptc : Continuous pt := by
    have h1 : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).smul ((hθi.comp continuous_snd).smul
      (hθc.comp continuous_snd))).prodMk h1.neg
  have hptn : ∀ p, pt p ≠ 0 := by
    intro p h
    have h1 : (1 - (p.1 : ℝ)) • (‖θ p.2.1‖⁻¹ • θ p.2.1) = 0 := congrArg Prod.fst h
    have h2 : -(p.1 : ℝ) = 0 := congrArg Prod.snd h
    rw [neg_eq_zero.mp h2, sub_zero, one_smul] at h1
    exact smul_ne_zero (inv_ne_zero (hθu p.2).ne') (norm_pos_iff.mp (hθu p.2)) h1
  let N : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 := fun p =>
    ⟨‖pt p‖⁻¹ • pt p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hptn p))]⟩
  have hNc : Continuous N := Continuous.subtype_mk ((hptc.norm.inv₀ fun p =>
    norm_ne_zero_iff.mpr (hptn p)).smul hptc) _
  have hNl : ∀ p, (N p).1.2 ≤ 0 := by
    intro p
    show ‖pt p‖⁻¹ * -(p.1 : ℝ) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
      (neg_nonpos.mpr p.1.2.1)
  have hkN : ∀ p, k (N p) ∈ (({q} : Set M)ᶜ) := fun p h =>
    hkl _ (hNl p) 0 (by rw [norm_zero]; exact zero_le_one) (h.trans hχ0.symm)
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))).mpr
    zero_le_one
  refine ⟨⟨k (N (1, ⟨u₀, hu₀⟩)), hkN _⟩, (b1.trans b2).trans ?_⟩
  refine ⟨⟨⟨fun p => ⟨k (N p), hkN p⟩, (k.continuous.comp hNc).subtype_mk _⟩,
    fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
  · show k (N (0, u)) = χ (‖θ u.1‖⁻¹ • w (θ u.1))
    have h1 : pt (0, u) = (‖θ u.1‖⁻¹ • θ u.1, 0) := by
      show ((1 - ((0 : unitInterval) : ℝ)) • (‖θ u.1‖⁻¹ • θ u.1), -((0 : unitInterval) : ℝ)) = _
      rw [Set.Icc.coe_zero, sub_zero, one_smul, neg_zero]
    have h2 : ‖pt (0, u)‖ = 1 := by
      rw [h1, Prod.norm_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hθu u).ne', norm_zero,
        max_eq_left zero_le_one]
    have h3 : (N (0, u)).1 = (‖θ u.1‖⁻¹ • θ u.1, 0) := by
      show ‖pt (0, u)‖⁻¹ • pt (0, u) = _
      rw [h2, inv_one, one_smul, h1]
    rw [hku _ (by rw [h3]), h3]
    show χ (w (‖θ u.1‖⁻¹ • θ u.1)) = _
    rw [hw.hom _ (inv_nonneg.mpr (norm_nonneg _))]
  · show k (N (1, u)) = k (N (1, ⟨u₀, hu₀⟩))
    have h1 : ∀ u, pt (1, u) = (0, -1) := by
      intro u
      show ((1 - ((1 : unitInterval) : ℝ)) • (‖θ u.1‖⁻¹ • θ u.1), -((1 : unitInterval) : ℝ)) = _
      rw [Set.Icc.coe_one, sub_self, zero_smul]
    congr 1
    apply Subtype.ext
    show ‖pt (1, u)‖⁻¹ • pt (1, u) = ‖pt (1, ⟨u₀, hu₀⟩)‖⁻¹ • pt (1, ⟨u₀, hu₀⟩)
    rw [h1, h1]

end OMA.H3mo

namespace OMA.H3mo
open Set Metric Topology Filter

/-- Proper compact subsets of a homotopy four sphere are null homotopic. -/
lemma compact_null {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (e : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1))
    (K : Set M) (hk : IsCompact K) (hp : Kᶜ.Nonempty) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K, M)).Nullhomotopic := by
  have : PathConnectedSpace M := connected_of_sphere e
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨g, p, hg, hfin⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.finite_pole
      4 M e.toFun
  obtain ⟨r, hr', er, -⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.push_finite
      hr K hk hp _ hfin
  let i : C(K, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have him : (e.toFun.comp i).Homotopic (g.comp (r.comp i)) :=
    hg.comp (hr'.comp (.refl i))
  obtain ⟨z, hz⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.missing_point_null
      (g.comp (r.comp i)) p (fun x => er x.val x.property)
  exact ⟨e.invFun z, (e.left_inv.symm.comp (.refl i)).trans
    ((ContinuousMap.Homotopic.refl e.invFun).comp (him.trans hz))⟩

/-- A punctured homotopy four sphere is contractible. -/
theorem contractible_puncture {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (e : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)) (q : M) :
    ContractibleSpace ↥(({q} : Set M)ᶜ) := by
  classical
  obtain ⟨χ, hχ, hχ0, hnull⟩ := exists_null_sphere e q
  have hX : ∀ y, y ≠ 0 → χ y ∈ (({q} : Set M)ᶜ) := fun y hy h =>
    hy (hχ.injective (h.trans hχ0.symm))
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  let d : ↥(({q} : Set M)ᶜ) := ⟨χ v₀, hX v₀ hv₀⟩
  let inv := (hχ.toOpenPartialHomeomorph χ).symm
  have hinv : ∀ y, inv (χ y) = y := fun y => hχ.toOpenPartialHomeomorph_left_inv χ
  have hinvc : ContinuousOn inv (range χ) := by
    have h1 : (hχ.toOpenPartialHomeomorph χ).target = range χ := hχ.toOpenPartialHomeomorph_target χ
    rw [← h1]
    exact (hχ.toOpenPartialHomeomorph χ).continuousOn_symm
  set K : Set M := (χ '' ball 0 1)ᶜ with hK
  have hKc : IsCompact K := (hχ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hKq : ∀ m ∈ K, m ∈ (({q} : Set M)ᶜ) := fun m hm h =>
    hm ⟨0, by simp, hχ0.trans (show m = q from h).symm⟩
  have hKp : Kᶜ.Nonempty := ⟨χ 0, by rw [hK, compl_compl]; exact ⟨0, by simp, rfl⟩⟩
  set D : Set M := χ '' closedBall 0 1 with hD
  have hDc : IsClosed D :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).image hχ.continuous).isClosed
  have hDr : D ⊆ range χ := image_subset_range _ _
  have hDinv : ∀ m ∈ D, ‖inv m‖ ≤ 1 ∧ χ (inv m) = m := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hinv]
    exact ⟨by simpa using hy, rfl⟩
  have hDK : ∀ m ∈ D, m ∈ K → ‖inv m‖ = 1 := by
    rintro _ ⟨y, hy, rfl⟩ hm
    rw [hinv]
    refine le_antisymm (by simpa using hy) ?_
    by_contra h
    exact hm ⟨y, by simpa using not_le.mp h, rfl⟩
  have hcov : ∀ m, m ∈ D ∨ m ∈ K := by
    intro m
    by_cases hm : m ∈ χ '' ball 0 1
    · exact Or.inl (image_mono ball_subset_closedBall hm)
    · exact Or.inr hm
  -- the retraction to the punctured manifold which fixes the complement of the ball
  let f : EuclideanSpace ℝ (Fin 4) → ↥(({q} : Set M)ᶜ) := fun y =>
    if h : y ≠ 0 then ⟨χ y, hX y h⟩ else d
  have hfs : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (f y).1 = χ y := by
    intro y hy
    have h1 : y ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hy
      exact zero_ne_one hy
    have h2 : f y = ⟨χ y, hX y h1⟩ := dif_pos h1
    rw [h2]
  have hfc : ContinuousOn f (sphere 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hχ.continuous.continuousOn.congr hfs
  obtain ⟨g, hg, hgf⟩ := cone_fill_of f hfc fun v hv => hnull v fun u => by
    rw [hv u]; exact hfs u.1 u.2
  let f₂ : M → ↥(({q} : Set M)ᶜ) := fun m => if h : m ∈ (({q} : Set M)ᶜ) then ⟨m, h⟩ else d
  have hf₂ : ∀ m ∈ K, (f₂ m).1 = m := by
    intro m hm
    have h2 : f₂ m = ⟨m, hKq m hm⟩ := dif_pos (hKq m hm)
    rw [h2]
  obtain ⟨R, hR, hR1, hR2⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.paste_closed
      hDc hKc.isClosed (f := fun m => g (inv m)) (g := f₂)
      (hg.comp (hinvc.mono hDr) fun m hm => by simpa using (hDinv m hm).1)
      (by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        exact continuousOn_id.congr hf₂) (by
        rintro m ⟨hm, hm'⟩
        have h1 : inv m ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
          simpa using hDK m hm hm'
        apply Subtype.ext
        show (g (inv m)).1 = (f₂ m).1
        rw [hgf h1, hfs _ h1, hf₂ m hm', (hDinv m hm).2])
  have hRc : Continuous R := by
    have h1 : D ∪ K = univ := eq_univ_of_forall hcov
    rw [h1] at hR
    exact continuousOn_univ.mp hR
  have hRK : ∀ m ∈ K, (R m).1 = m := fun m hm => by rw [hR2 hm, hf₂ m hm]
  -- the radial homotopy
  have hsv : Continuous fun p : unitInterval × ↥(({q} : Set M)ᶜ) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hss : Continuous fun p : unitInterval × ↥(({q} : Set M)ᶜ) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hinvn : ∀ m ∈ D, m ∈ (({q} : Set M)ᶜ) → inv m ≠ 0 := by
    intro m hm hmq h
    apply hmq
    show m = q
    rw [← (hDinv m hm).2, h, hχ0]
  obtain ⟨G, hG, hG1, hG2⟩ :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R2.paste_closed
      (hDc.preimage hsv) (hKc.isClosed.preimage hsv)
      (f := fun p => χ ((1 - (p.1 : ℝ) + (p.1 : ℝ) * max 1 ‖inv p.2.1‖⁻¹) • inv p.2.1))
      (g := fun p => p.2.1) (by
        have h1 : ContinuousOn (fun p : unitInterval × ↥(({q} : Set M)ᶜ) => inv p.2.1)
            ((fun p : unitInterval × ↥(({q} : Set M)ᶜ) => p.2.1) ⁻¹' D) :=
          hinvc.comp hsv.continuousOn fun p hp => hDr hp
        have h2 : ContinuousOn (fun p : unitInterval × ↥(({q} : Set M)ᶜ) => ‖inv p.2.1‖⁻¹)
            ((fun p : unitInterval × ↥(({q} : Set M)ᶜ) => p.2.1) ⁻¹' D) :=
          h1.norm.inv₀ fun p hp => norm_ne_zero_iff.mpr (hinvn _ hp p.2.2)
        exact hχ.continuous.comp_continuousOn (((continuous_const.sub hss).continuousOn.add
          (hss.continuousOn.mul (continuousOn_const.sup h2))).smul h1))
      hsv.continuousOn (by
        rintro p ⟨hp, hp'⟩
        have h1 : ‖inv p.2.1‖ = 1 := hDK _ hp hp'
        show χ ((1 - (p.1 : ℝ) + (p.1 : ℝ) * max 1 ‖inv p.2.1‖⁻¹) • inv p.2.1) = p.2.1
        rw [h1, inv_one, max_self, mul_one, sub_add_cancel, one_smul]
        exact (hDinv _ hp).2)
  have hGc : Continuous G := by
    have h1 : ((fun p : unitInterval × ↥(({q} : Set M)ᶜ) => p.2.1) ⁻¹' D ∪
        (fun p : unitInterval × ↥(({q} : Set M)ᶜ) => p.2.1) ⁻¹' K) = univ :=
      eq_univ_of_forall fun p => hcov p.2.1
    rw [h1] at hG
    exact continuousOn_univ.mp hG
  have hcoef : ∀ (s : unitInterval) (r : ℝ), 0 < 1 - (s : ℝ) + (s : ℝ) * max 1 r := by
    intro s r
    have h1 : (s : ℝ) * 1 ≤ (s : ℝ) * max 1 r :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) s.2.1
    linarith
  have hGq : ∀ p, G p ∈ (({q} : Set M)ᶜ) := by
    intro p
    rcases hcov p.2.1 with h | h
    · have h1 : G p = χ ((1 - (p.1 : ℝ) + (p.1 : ℝ) * max 1 ‖inv p.2.1‖⁻¹) • inv p.2.1) := hG1 h
      rw [h1]
      exact hX _ (smul_ne_zero (hcoef _ _).ne' (hinvn _ h p.2.2))
    · have h1 : G p = p.2.1 := hG2 h
      rw [h1]
      exact p.2.2
  have hG0 : ∀ m : ↥(({q} : Set M)ᶜ), G (0, m) = m.1 := by
    intro m
    rcases hcov m.1 with h | h
    · have h1 : G (0, m) = χ ((1 - ((0 : unitInterval) : ℝ) +
        ((0 : unitInterval) : ℝ) * max 1 ‖inv m.1‖⁻¹) • inv m.1) :=
        hG1 (show ((0 : unitInterval), m) ∈ _ from h)
      rw [h1, Set.Icc.coe_zero, zero_mul, add_zero, sub_zero, one_smul]
      exact (hDinv _ h).2
    · exact hG2 (show ((0 : unitInterval), m) ∈ _ from h)
  have hG1K : ∀ m : ↥(({q} : Set M)ᶜ), G (1, m) ∈ K := by
    intro m
    by_cases h' : m.1 ∈ K
    · have h1 : G (1, m) = m.1 := hG2 (show ((1 : unitInterval), m) ∈ _ from h')
      rw [h1]; exact h'
    · have h := (hcov m.1).resolve_right h'
      have h1 : G (1, m) = χ ((1 - ((1 : unitInterval) : ℝ) +
        ((1 : unitInterval) : ℝ) * max 1 ‖inv m.1‖⁻¹) • inv m.1) :=
        hG1 (show ((1 : unitInterval), m) ∈ _ from h)
      rw [h1, Set.Icc.coe_one, sub_self, zero_add, one_mul]
      rintro ⟨y, hy, hyx⟩
      have h2 := hχ.injective hyx
      have h3 : 0 < ‖inv m.1‖ := norm_pos_iff.mpr (hinvn _ h m.2)
      have h4 : 1 ≤ ‖inv m.1‖⁻¹ := (one_le_inv₀ h3).mpr (hDinv _ h).1
      rw [h2, max_eq_right h4, mem_ball_zero_iff, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ h3.ne'] at hy
      exact lt_irrefl _ hy
  -- the identity is null homotopic
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨m₀, hm₀⟩ := compact_null e K hKc hKp
  let r : C(↥(({q} : Set M)ᶜ), K) := ⟨fun m => ⟨G (1, m), hG1K m⟩,
    (hGc.comp (by fun_prop)).subtype_mk _⟩
  let R' : C(M, ↥(({q} : Set M)ᶜ)) := ⟨R, hRc⟩
  let i : C(K, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have h1 : (ContinuousMap.id ↥(({q} : Set M)ᶜ)).Homotopic (R'.comp (i.comp r)) := by
    refine ⟨⟨⟨fun p => ⟨G p, hGq p⟩, hGc.subtype_mk _⟩, fun m => Subtype.ext (hG0 m),
      fun m => Subtype.ext ?_⟩⟩
    show G (1, m) = (R (G (1, m))).1
    rw [hRK _ (hG1K m)]
  have h2 : (R'.comp (i.comp r)).Homotopic (R'.comp ((ContinuousMap.const K m₀).comp r)) :=
    (ContinuousMap.Homotopic.refl R').comp (hm₀.comp (ContinuousMap.Homotopic.refl r))
  exact ⟨R m₀, h1.trans h2⟩

end OMA.H3mo

open scoped ContDiff Manifold in
/-- A closed smooth homotopy four sphere without a point is contractible. -/
theorem OMA.solution : OMA.R_mo_238034_R1.H3 := by
  intro M _ _ _ _ _ _ he q
  obtain ⟨e⟩ := he
  exact OMA.H3mo.contractible_puncture e q
