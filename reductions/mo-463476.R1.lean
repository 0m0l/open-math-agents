import OMAStatements.S_mo_463476

-- Credit: @para1lel
namespace OMA.R_mo_463476_R1

open OMA.S_mo_463476 Manifold Bundle Set Metric
open scoped Manifold Bundle ContDiff Topology ENNReal

/-- Translate a segment by moving its midpoint; keep its length.
The anticipated bound comes from a parallel initial velocity in the variation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [Nonempty M] [CompleteSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M],
    HasNPCMidpoints M → ∀ (o : M) (R : ℝ), 0 < R → ∃ C : ℝ, 0 < C ∧
      ∀ x y m u : M, dist x o ≤ R → dist y o ≤ R →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 → dist m u ≤ 1 →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C * dist x y ^ 2) * dist m u

/-- Radial doubling, only within one original segment length of the midpoint.
One endpoint stays fixed. This is a different Jacobi field estimate. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [Nonempty M] [CompleteSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M],
    HasNPCMidpoints M → ∀ (o : M) (R : ℝ), 0 < R → ∃ C : ℝ, 0 < C ∧
      ∀ a b u z : M, dist a o ≤ R → dist b o ≤ R →
      dist a u = dist a b / 2 → dist u b = dist a b / 2 → dist u z ≤ dist a b →
      ∃ c : M, dist a z = dist a c / 2 ∧ dist z c = dist a c / 2 ∧
        dist c b ≤ 2 * Real.exp (C * dist a b ^ 2) * dist u z

/-- A finite chain of local chart coordinates, with a scale at each hop,
encodes any point. Completeness is unnecessary for this fact. -/
lemma small_model {n : ℕ} {M : Type*} [MetricSpace M] [Nonempty M]
    [ChartedSpace (Coordinates n) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M] : Small.{0} M := by
  classical
  let E := Coordinates n
  let o := Classical.arbitrary M
  let _ : PathConnectedSpace M := by
    refine ⟨inferInstance, fun x y => ?_⟩
    by_contra h
    have : IsEmpty (Path x y) := ⟨fun p => h ⟨p⟩⟩
    have hxy := IsRiemannianManifold.out (I := 𝓘(ℝ, Coordinates n)) x y
    rw [riemannianEDist_def, iInf_of_empty] at hxy
    exact edist_ne_top _ _ hxy
  let rad (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have good (x : M) (k : ℕ) : ∃ a : M,
      (∃ b : M, ball x (rad k) ⊆ (chartAt E b).source) →
      ball x (rad k) ⊆ (chartAt E a).source := by
    by_cases h : ∃ b : M, ball x (rad k) ⊆ (chartAt E b).source
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨x, fun h' => (h h').elim⟩
  choose a ha using good
  let step (p : ℕ × E) (x : M) := (chartAt E (a x p.1)).symm p.2
  let f (l : List (ℕ × E)) := l.foldr step o
  have hop {x y : M} (hx : x ∈ range f) (k : ℕ) (hy : dist y x < rad k)
      (hb : ∃ b : M, ball x (rad k) ⊆ (chartAt E b).source) : y ∈ range f := by
    obtain ⟨l, rfl⟩ := hx
    exact ⟨(k, chartAt E (a (f l) k) y) :: l,
      (chartAt E (a (f l) k)).left_inv (ha (f l) k hb hy)⟩
  have loc (x : M) : ∃ k, ball x (rad k + rad k) ⊆ (chartAt E x).source := by
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
    exact ⟨k, (ball_subset_ball (by unfold rad; linarith)).trans hr'⟩
  have cl : IsClopen (range f) := by
    constructor
    · exact isClosed_of_closure_subset fun y hy => by
        obtain ⟨k, hk⟩ := loc y
        obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp hy (rad k) (by unfold rad; positivity)
        refine hop hx k hxy ⟨y, fun z hz => hk ?_⟩
        exact mem_ball.mpr ((dist_triangle z x y).trans_lt
          (add_lt_add (mem_ball.mp hz) ((dist_comm _ _).trans_lt hxy)))
    · refine Metric.isOpen_iff.mpr fun x hx => ?_
      obtain ⟨k, hk⟩ := loc x
      have hr : 0 < rad k := by unfold rad; positivity
      exact ⟨rad k, hr, fun _ h => hop hx k h ⟨x,
        (ball_subset_ball (le_add_of_nonneg_right hr.le)).trans hk⟩⟩
  exact small_of_surjective (range_eq_univ.mp (cl.eq_univ (range_nonempty f)))

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N M : Type*} [MetricSpace M] [MetricSpace N] [ChartedSpace E M] [ChartedSpace E N]

omit [NormedSpace ℝ E] in
private lemma transition (e : N ≃ₜ M)
    (he : ∀ x : N, chartAt E x = e.transOpenPartialHomeomorph (chartAt E (e x)))
    (x y : N) :
    ((chartAt E x).symm ≫ₕ chartAt E y) = ((chartAt E (e x)).symm ≫ₕ chartAt E (e y)) := by
  rw [he, he]
  apply OpenPartialHomeomorph.ext
  · intro t
    change chartAt E (e y) (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    rfl
  · intro t
    change chartAt E (e x) (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    rfl
  · ext t
    change (t ∈ (chartAt E (e x)).target ∧ e (e.symm _) ∈ (chartAt E (e y)).source) ↔ _
    rw [e.apply_symm_apply]
    rfl

private lemma frame [IsManifold 𝓘(ℝ, E) 1 M]
    (x y : M) (hy : y ∈ (chartAt E x).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y v =
      (fderiv ℝ (⇑((chartAt E x).symm ≫ₕ chartAt E y)) (chartAt E x y)) v := by
  rw [Trivialization.symmL_apply _ (show y ∈
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet from hy)]
  change ((tangentBundleCore 𝓘(ℝ, E) M).localTriv (achart E x)).symm y v = _
  rw [VectorBundleCore.localTriv_symm_apply _ _ hy, tangentBundleCore_coordChange]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

private lemma coeff [IsManifold 𝓘(ℝ, E) 1 M]
    (g : ∀ y : M, TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ)
    (x y : M) (hy : y ∈ (chartAt E x).source) (v w : E) :
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ)
      x ⟨y, g y⟩).2 v w) =
      let D := fderiv ℝ (⇑((chartAt E x).symm ≫ₕ chartAt E y)) (chartAt E x y)
      g y (D v) (D w) := by
  have h : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun y : M => TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x).baseSet := by
    exact ⟨hy, trivial⟩
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ h, hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [frame x y hy, frame x y hy]
  simp

/-- Smooth metric components are unchanged by relabeling the base. -/
private lemma pull_smooth [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [hg : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x)]
    (e : N ≃ₜ M) (he : ∀ x : N, chartAt E x = e.transOpenPartialHomeomorph (chartAt E (e x)))
    (hi : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ v w = @inner ℝ (TangentSpace 𝓘(ℝ, E) (e x)) _ v w) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x) := by
  obtain ⟨g, gs, gi⟩ := hg.exists_contMDiff
  let g' (x : N) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := g (e x)
  refine ⟨g', fun x => ?_, fun x v w => (hi x v w).trans (gi (e x) v w)⟩
  have hd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e x := by
    apply contMDiffAt_iff.mpr
    refine ⟨e.continuous.continuousAt, ?_⟩
    have h := (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(ℝ, E)) (x := e x) (n := ∞))).2
    change ContDiffWithinAt ℝ ∞ (⇑(chartAt E (e x)) ∘ e ∘ ⇑(chartAt E x).symm) _ (chartAt E x x)
    rw [he]
    convert h using 1 <;> try rfl
    ext t
    change chartAt E (e x) (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    rfl
  have h := (contMDiffAt_section (e x)).mp (gs (e x))
  apply (contMDiffAt_section x).mpr
  apply (h.comp x hd).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  have hy' : e y ∈ (chartAt E (e x)).source := by rw [he] at hy; exact hy
  ext v w
  exact (coeff g' x y hy v w).trans (by
    rw [transition e he, he x]; exact (coeff g (e x) (e y) hy' v w).symm)

private lemma pull_length
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x)]
    (e : N ≃ₜ M) (he : ∀ x : N, chartAt E x = e.transOpenPartialHomeomorph (chartAt E (e x)))
    (hi : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖v‖ₑ = @enorm (TangentSpace 𝓘(ℝ, E) (e x)) _ v)
    (x y : N) : riemannianEDist 𝓘(ℝ, E) x y = riemannianEDist 𝓘(ℝ, E) (e x) (e y) := by
  have coords (p : Path x y) (q : Path (e x) (e y)) (hpq : ∀ t, e (p t) = q t) (t : unitInterval) :
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, E) t p = writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, E) t q := by
    ext a
    change chartAt E (p t) (p _) = chartAt E (q t) (q _)
    rw [he, ← hpq]
    exact congrArg (chartAt E (e (p t))) (hpq _)
  have smooth (p : Path x y) (q : Path (e x) (e y)) (hpq : ∀ t, e (p t) = q t) :
      ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 p ↔ ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 q := by
    unfold ContMDiff
    apply forall_congr'
    intro t
    rw [contMDiffAt_iff, contMDiffAt_iff, and_iff_right p.continuous.continuousAt,
      and_iff_right q.continuous.continuousAt]
    exact iff_of_eq (congrArg (fun f => ContDiffWithinAt ℝ 1 f (range ⇑(𝓡∂ 1))
      (extChartAt (𝓡∂ 1) t t)) (coords _ _ hpq t))
  have len (p : Path x y) (q : Path (e x) (e y)) (hpq : ∀ t, e (p t) = q t)
      (hp : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 p) (hq : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 q) (t : unitInterval) :
      ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E) p t 1‖ₑ = ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, E) q t 1‖ₑ := by
    have hh : (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) p t 1 : E) = (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) q t 1 : E) := by
      unfold mfderiv
      erw [if_pos (hp.mdifferentiable one_ne_zero t), if_pos (hq.mdifferentiable one_ne_zero t),
        coords _ _ hpq t]
      rfl
    let normAt (a : M) (v : E) := @enorm (TangentSpace 𝓘(ℝ, E) a) _ v
    exact (hi (p t) _).trans (congrArg₂ normAt (hpq t) hh)
  rw [riemannianEDist_def, riemannianEDist_def]
  apply le_antisymm
  · refine le_iInf fun q => le_iInf fun hq => ?_
    let p : Path x y := (q.map e.symm.continuous).cast
      (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm
    have hpq : ∀ t, e (p t) = q t := fun _ => e.apply_symm_apply _
    have hp := (smooth _ _ hpq).mpr hq
    apply iInf_le_of_le p
    apply iInf_le_of_le hp
    exact le_of_eq (congrArg (fun f => ∫⁻ t : unitInterval, f t) (funext (len _ _ hpq hp hq)))
  · refine le_iInf fun p => le_iInf fun hp => ?_
    let q := p.map e.continuous
    have hpq : ∀ t, e (p t) = q t := fun _ => rfl
    have hq := (smooth _ _ hpq).mp hp
    apply iInf_le_of_le q
    apply iInf_le_of_le hq
    exact le_of_eq (congrArg (fun f => ∫⁻ t : unitInterval, f t) (funext (len _ _ hpq hp hq))).symm

end Frames

/-- Transport the entire Riemannian structure, including the equality of
length distance and ambient distance, to a small isometric copy. -/
private lemma with_small_copy {P : Prop} {n : ℕ} {M : Type*} [MetricSpace M] [Nonempty M]
    [CompleteSpace M] [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [g : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M] (hn : HasNPCMidpoints M)
    (h : ∀ (N : Type) [MetricSpace N] [Nonempty N] [CompleteSpace N]
      [ChartedSpace (Coordinates n) N] [IsManifold 𝓘(ℝ, Coordinates n) ∞ N]
      [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
        (fun x : N ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsRiemannianManifold 𝓘(ℝ, Coordinates n) N],
      HasNPCMidpoints N → (N ≃ᵢ M) → P) : P := by
  classical
  let _ : Small.{0} M := small_model (n := n)
  let N := Shrink.{0} M
  let E := Coordinates n
  let f : N ≃ M := (equivShrink.{0} M).symm
  let _ : MetricSpace N := f.metricSpace
  let e : N ≃ᵢ M := ⟨f, fun _ _ => rfl⟩
  let _ : Nonempty N := ⟨e.symm (Classical.arbitrary M)⟩
  let _ : CompleteSpace N := e.completeSpace_iff.mpr inferInstance
  let a (x : N) := e.toHomeomorph.transOpenPartialHomeomorph (chartAt E (e x))
  let _ : ChartedSpace E N := ⟨range a, a, fun x => mem_chart_source E (e x), fun x => mem_range_self x⟩
  have he (x : N) : chartAt E x = e.toHomeomorph.transOpenPartialHomeomorph
      (chartAt E (e.toHomeomorph x)) := rfl
  let _ : IsManifold 𝓘(ℝ, E) ∞ N := by
    refine { compatible := ?_ }
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    change ((chartAt E x).symm ≫ₕ chartAt E y) ∈ _
    rw [transition e.toHomeomorph he]
    exact HasGroupoid.compatible (chart_mem_atlas E _) (chart_mem_atlas E _)
  let _ : RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨fun x => g.g.inner (e x), fun x => g.g.symm (e x), fun x => g.g.pos (e x),
      fun x => g.g.continuousAt (e x), fun x => g.g.isVonNBounded (e x)⟩⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x) :=
    pull_smooth e.toHomeomorph he (fun _ _ _ => rfl)
  let _ : IsRiemannianManifold 𝓘(ℝ, E) N := by
    refine ⟨fun x y => ?_⟩
    exact (e.isometry.edist_eq x y).symm.trans
      ((IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (e x) (e y)).trans
        (pull_length e.toHomeomorph he (fun _ _ => rfl) x y).symm)
  refine h N ?_ e
  intro x y
  obtain ⟨m, hm, hm', hₘ⟩ := hn (e x) (e y)
  obtain ⟨z, rfl⟩ := e.surjective m
  refine ⟨z, ?_, ?_, fun w => ?_⟩
  · simpa only [e.dist_eq] using hm
  · simpa only [e.dist_eq] using hm'
  · simpa only [e.dist_eq] using hₘ (e w)

section Barrier

variable {M : Type*} [MetricSpace M]

private lemma bisect (h : HasNPCMidpoints M) (P : M → M → Prop)
    (x y : M) (hxy : P x y)
    (step : ∀ p q, P p q → ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) →
      P p m ∨ P m q) (δ : ℝ) (hδ : 0 < δ) : ∃ p q, P p q ∧ dist p q < δ := by
  have aux (n : ℕ) : ∃ p q, P p q ∧ dist p q = (1/2 : ℝ)^n * dist x y := by
    induction n with
    | zero => exact ⟨x, y, hxy, by simp⟩
    | succ n ih =>
      obtain ⟨p, q, hp, he⟩ := ih
      obtain ⟨m, hm, hm', hm''⟩ := h p q
      rcases step p q hp m hm hm' hm'' with hl | hr
      · exact ⟨p, m, hl, by rw [hm, he, pow_succ]; ring⟩
      · exact ⟨m, q, hr, by rw [hm', he, pow_succ]; ring⟩
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with d | d
  · exact ⟨x, y, hxy, d.symm.trans_lt hδ⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ d) (show (1/2 : ℝ) < 1 by norm_num)
  obtain ⟨p, q, hp, he⟩ := aux n
  exact ⟨p, q, hp, he.trans_lt ((lt_div_iff₀ d).mp hn)⟩

/-- Split movement of a midpoint into a strict first budget and a weak second one. -/
private lemma split_move (h : HasNPCMidpoints M) (x z : M) (A B : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hclose : dist x z < A + B) :
    ∃ u, dist x u < A ∧ dist u z ≤ B := by
  let P (p q : M) := dist x p < A ∧ dist q z ≤ B ∧
    dist x p + dist p q + dist q z ≤ dist x z
  have init : P x z := by simpa [P] using And.intro hA hB
  have step : ∀ p q, P p q → ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ t, dist t m ^ 2 ≤ (dist t p ^ 2 + dist t q ^ 2) / 2 - dist p q ^ 2 / 4) →
      P p m ∨ P m q := by
    rintro p q ⟨hp,hq,hpq⟩ m he hf _
    have h₁ := dist_triangle x p m
    have h₂ := dist_triangle m q z
    by_cases hxm : dist x m < A
    · exact Or.inr ⟨hxm, hq, by linarith⟩
    exact Or.inl ⟨hp, by linarith, by linarith⟩
  obtain ⟨p,q,⟨hp,hq,hpq⟩,hs⟩ := bisect h P x z init step _ (sub_pos.mpr hclose)
  by_cases hq' : dist x q < A
  · exact ⟨q,hq',hq⟩
  exact ⟨p,hp,by linarith [dist_triangle x p q, dist_triangle p q z]⟩

/-- A closed set containing its CAT(0) midpoints contains every point
of equality in the triangle inequality. -/
private lemma of_midpoints (h : HasNPCMidpoints M) {S : Set M} (hc : IsClosed S)
    (hm : ∀ p ∈ S, ∀ q ∈ S, ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) →
      m ∈ S) : IsGeodesicallyConvex S := by
  intro x hx y hy z hz
  let P (p q : M) := p ∈ S ∧ q ∈ S ∧ dist p z + dist z q = dist p q
  have step : ∀ p q, P p q → ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ t, dist t m ^ 2 ≤ (dist t p ^ 2 + dist t q ^ 2) / 2 - dist p q ^ 2 / 4) →
      P p m ∨ P m q := by
    rintro p q ⟨hp,hq,hpq⟩ m he hf hg
    have hu := hm p hp q hq m he hf hg
    have ht := hg z
    rw [dist_comm z p, ← hpq] at ht
    rcases le_total (dist p z) (dist z q) with hl | hr
    · have h₁ : dist z m ≤ (dist z q - dist p z) / 2 :=
        (sq_le_sq₀ dist_nonneg (by linarith)).mp (by linarith)
      exact Or.inl ⟨hp,hu,by linarith [dist_triangle p z m]⟩
    · have h₁ : dist z m ≤ (dist p z - dist z q) / 2 :=
        (sq_le_sq₀ dist_nonneg (by linarith)).mp (by linarith)
      exact Or.inr ⟨hu,hq,by linarith [dist_triangle m z q, dist_comm z m]⟩
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨p,q,⟨hp,_,hpq⟩,hs⟩ := bisect h P x y ⟨hx,hy,hz⟩ step δ hδ
  exact ⟨p,hp,by linarith [dist_comm z p, dist_nonneg (x := z) (y := q)]⟩

/-- We normalize the exponential at the outer boundary. Scaling ε down
makes the radius function 2-Lipschitz there. -/
private lemma radius_control (o : M) (R A ε : ℝ) (hR : 0 < R) (hA : 0 < A)
    (hε : 0 < ε) (hsmall : ε * (A * R) ≤ 1) :
    ∃ r : M → ℝ, Continuous r ∧ (∀ p, 0 < r p) ∧
      (∀ p, dist p o ≤ R → r p ≤ ε) ∧
      (∀ p q, dist p o ≤ R → dist q o ≤ R → r q - r p ≤ 2 * dist p q) ∧
      ∀ p q m, dist o m ^ 2 ≤ (dist o p ^ 2 + dist o q ^ 2) / 2 - dist p q ^ 2 / 4 →
        Real.exp (A / 4 * dist p q ^ 2) * r m ≤ (r p + r q) / 2 := by
  let E (p : M) := A * (dist p o ^ 2 - R ^ 2)
  let r (p : M) := ε * Real.exp (E p)
  have pos (p) : 0 < r p := mul_pos hε (Real.exp_pos _)
  have bound (p) (hp : dist p o ≤ R) : r p ≤ ε := by
    have hneg : E p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le
      (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg hp 2))
    exact mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.mpr hneg)
  refine ⟨r, by unfold r E; fun_prop, pos, bound, ?_, ?_⟩
  · intro p q hp hq
    have exp : r q * (E p - E q + 1) ≤ r p := by
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (pos q).le).trans
      unfold r
      rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
    have hdiff : E q - E p ≤ 2 * (A * R) * dist p q := by
      calc
        E q - E p = A * ((dist q o - dist p o) * (dist q o + dist p o)) := by unfold E; ring
        _ ≤ A * (dist p q * (2 * R)) := by
          apply mul_le_mul_of_nonneg_left _ hA.le
          exact mul_le_mul (by linarith [dist_triangle q p o, dist_comm p q])
            (by linarith) (by positivity) dist_nonneg
        _ = _ := by ring
    calc
      r q - r p ≤ r q * (E q - E p) := by linarith
      _ ≤ ε * (2 * (A * R) * dist p q) := by
        exact (mul_le_mul_of_nonneg_left hdiff (pos q).le).trans
          (mul_le_mul_of_nonneg_right (bound _ hq) (by positivity))
      _ = 2 * dist p q * (ε * (A * R)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  · intro p q m hm
    rw [dist_comm o p, dist_comm o q, dist_comm o m] at hm
    have hle : A / 4 * dist p q ^ 2 + E m ≤ (E p + E q) / 2 := by
      unfold E
      linarith [mul_le_mul_of_nonneg_left hm hA.le]
    have am : Real.exp ((E p + E q) / 2) ≤ (Real.exp (E p) + Real.exp (E q)) / 2 := by
      apply (sq_le_sq₀ (Real.exp_pos _).le (by positivity)).mp
      rw [sq, ← Real.exp_add, add_halves, Real.exp_add]
      linarith [sq_nonneg (Real.exp (E p) - Real.exp (E q))]
    unfold r
    rw [mul_left_comm, ← Real.exp_add]
    calc
      _ ≤ ε * ((Real.exp (E p) + Real.exp (E q)) / 2) :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hle).trans am) hε.le
      _ = _ := by ring

/-- First transport both endpoints to use the smaller radius. Holding the
first endpoint still lets the second use the leftover radius. -/
private lemma propagate (h : HasNPCMidpoints M) (o : M) (R C₁ C₂ : ℝ)
    (h₁ : ∀ x y m u : M, dist x o ≤ R → dist y o ≤ R →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 → dist m u ≤ 1 →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u)
    (h₂ : ∀ a b u z : M, dist a o ≤ R + 1 → dist b o ≤ R + 1 →
      dist a u = dist a b / 2 → dist u b = dist a b / 2 → dist u z ≤ dist a b →
      ∃ c : M, dist a z = dist a c / 2 ∧ dist z c = dist a c / 2 ∧
        dist c b ≤ 2 * Real.exp (C₂ * dist a b ^ 2) * dist u z)
    (C : ℝ) (hC : 0 < C) (hC₁ : C₁ ≤ C) (hC₂ : C₂ ≤ C)
    {V : Set M} (hv : IsGeodesicallyConvex V)
    (x y m : M) (hx : dist x o ≤ R) (hy : dist y o ≤ R)
    (he : dist x m = dist x y / 2) (hf : dist m y = dist x y / 2)
    (s t r : ℝ) (hs : 0 < s) (ht : s ≤ t) (hs' : s ≤ 1) (hd : t - s ≤ 2 * dist x y)
    (hr : Real.exp (C * dist x y ^ 2) * r ≤ (s + t) / 2)
    (hx' : ball x s ⊆ V) (hy' : ball y t ⊆ V) : ball m r ⊆ V := by
  intro z hz
  let L := Real.exp (C * dist x y ^ 2)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr (by positivity)
  have hL' : 0 < L := Real.exp_pos _
  have near : dist m z < s / L + (t - s) / (2 * L) := by
    have h : L * dist m z < (s + t) / 2 :=
      (mul_lt_mul_of_pos_left ((dist_comm _ _).trans_lt (mem_ball.mp hz)) hL').trans_le hr
    field_simp
    linarith
  obtain ⟨u, hu, huz⟩ := split_move h m z (s / L) ((t - s) / (2 * L))
    (div_pos hs hL') (div_nonneg (sub_nonneg.mpr ht) (by positivity)) near
  have hu₁ : dist m u ≤ 1 := hu.le.trans (div_le_self hs.le hL |>.trans hs')
  have h₃ : Real.exp (C₁ * dist x y ^ 2) * dist m u < s := by
    have hh : Real.exp (C₁ * dist x y ^ 2) ≤ L :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_right hh dist_nonneg).trans_lt ((mul_comm _ _).trans_lt
      ((lt_div_iff₀ hL').mp hu))
  obtain ⟨a, b, hab, hau, hub, ha, hb⟩ := h₁ x y m u hx hy he hf hu₁
  have ha' := ha.trans_lt h₃
  have hb' := hb.trans_lt h₃
  have hau' : dist a o ≤ R + 1 := by linarith [dist_triangle a x o]
  have hbu' : dist b o ≤ R + 1 := by linarith [dist_triangle b y o]
  have hud : dist u z ≤ dist a b := by
    rw [hab]
    refine huz.trans ((div_le_iff₀ (by positivity : (0:ℝ) < 2 * L)).mpr ?_)
    nlinarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨c, haz, hzc, hc⟩ := h₂ a b u z hau' hbu' hau hub hud
  rw [hab] at hc
  have hcb : dist c b ≤ t - s := by
    have hh : Real.exp (C₂ * dist x y ^ 2) ≤ L :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))
    refine hc.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh zero_le_two)
      dist_nonneg).trans ?_)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 2 * L)).mp huz
  have hcy : dist c y < t := by linarith [dist_triangle c b y]
  exact hv a (hx' ha') c (hy' hcy) z (by linarith)

private lemma hull_convex (F : Set M) : IsGeodesicallyConvex (geodesicHull F) := by
  intro a ha b hb z hz
  exact mem_sInter.mpr fun V hV => hV.2 a (mem_sInter.mp ha V hV) b (mem_sInter.mp hb V hV) z hz

private lemma barrier (h : HasNPCMidpoints M) (o : M) (R C₁ C₂ : ℝ)
    (hR : 0 < R) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h₁ : ∀ x y m u : M, dist x o ≤ R → dist y o ≤ R →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 → dist m u ≤ 1 →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u)
    (h₂ : ∀ a b u z : M, dist a o ≤ R + 1 → dist b o ≤ R + 1 →
      dist a u = dist a b / 2 → dist u b = dist a b / 2 → dist u z ≤ dist a b →
      ∃ c : M, dist a z = dist a c / 2 ∧ dist z c = dist a c / 2 ∧
        dist c b ≤ 2 * Real.exp (C₂ * dist a b ^ 2) * dist u z)
    (F W : Set M) (hf : F.Finite) (hw : F ⊆ interior W)
    (hr : ∀ x ∈ F, dist x o ≤ R) :
    closure (geodesicHull F) ⊆ interior (geodesicHull W) := by
  obtain ⟨δ, hδ, hh⟩ := hf.isCompact.exists_thickening_subset_open isOpen_interior hw
  let V := geodesicHull W
  have hwv : W ⊆ V := fun _ h => mem_sInter.mpr fun _ h' => h'.1 h
  let C := C₁ + C₂
  let A := 4 * C
  have hC : 0 < C := by unfold C; positivity
  have hA : 0 < A := by unfold A; positivity
  let ε := min (min δ 1) (1 / (A * R))
  have hε : 0 < ε := by unfold ε; positivity
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε' : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : ε * (A * R) ≤ 1 := (le_div_iff₀ (mul_pos hA hR)).mp (min_le_right _ _)
  obtain ⟨r, hcont, hpos, hbound, hdiff, hmid⟩ := radius_control o R A ε hR hA hε hsmall
  let S := closedBall o R ∩ ⋂ z ∈ Vᶜ, {p | r p ≤ dist z p}
  have sc : IsClosed S := isClosed_closedBall.inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le hcont (continuous_const.dist continuous_id))
  have spec (p : M) : p ∈ S ↔ dist p o ≤ R ∧ ball p (r p) ⊆ V := by
    constructor
    · rintro ⟨hp, hp'⟩
      refine ⟨hp, fun z hz => ?_⟩
      by_contra hbad
      exact (mem_ball.mp hz).not_ge (mem_iInter₂.mp hp' z hbad)
    · rintro ⟨hp, hp'⟩
      exact ⟨hp, mem_iInter₂.mpr fun z hz => show r p ≤ dist z p from
        le_of_not_gt fun hlt => hz (hp' (mem_ball.mpr hlt))⟩
  have fs : F ⊆ S := by
    intro p hp
    refine (spec p).mpr ⟨hr p hp, fun z hz => hwv (interior_subset (hh ?_))⟩
    exact mem_thickening_iff.mpr ⟨p, hp,
      (mem_ball.mp hz).trans_le ((hbound p (hr p hp)).trans hεδ)⟩
  have sv : S ⊆ interior V := fun p hp => mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨r p, hpos p, ((spec p).mp hp).2⟩)
  refine (closure_minimal (sInter_subset_of_mem (S := {U : Set M | F ⊆ U ∧ IsGeodesicallyConvex U})
    (show S ∈ {U : Set M | F ⊆ U ∧ IsGeodesicallyConvex U} from ⟨fs, ?_⟩)) sc).trans sv
  apply of_midpoints h sc
  intro x hx y hy m he hf' hg
  obtain ⟨hx,hx'⟩ := (spec x).mp hx
  obtain ⟨hy,hy'⟩ := (spec y).mp hy
  apply (spec m).mpr
  constructor
  · have ht := hg o
    rw [dist_comm o m, dist_comm o x, dist_comm o y] at ht
    exact (sq_le_sq₀ dist_nonneg hR.le).mp (by
      linarith [sq_nonneg (dist x y), pow_le_pow_left₀ dist_nonneg hx 2,
        pow_le_pow_left₀ dist_nonneg hy 2])
  have hm := hmid x y m (hg o)
  rw [show A / 4 = C by unfold A; ring] at hm
  have prop := propagate h o R C₁ C₂ h₁ h₂ C hC (le_add_of_nonneg_right hC₂.le)
    (le_add_of_nonneg_left hC₁.le) (hull_convex W)
  rcases le_total (r x) (r y) with hxy | hyx
  · exact prop x y m hx hy he hf' _ _ _ (hpos x) hxy ((hbound _ hx).trans hε')
      (hdiff x y hx hy) hm hx' hy'
  · rw [dist_comm x y, add_comm (r x)] at hm
    exact prop y x m hy hx (by rw [dist_comm y m, dist_comm y x, hf'])
      (by rw [dist_comm m x, dist_comm y x, he]) _ _ _ (hpos y) hyx ((hbound _ hy).trans hε')
      (hdiff y x hy hx) hm hy' hx'

private lemma hull_preimage {N : Type*} [MetricSpace N] (e : N ≃ᵢ M) (F : Set M) :
    e ⁻¹' geodesicHull F = geodesicHull (e ⁻¹' F) := by
  apply le_antisymm
  · intro x hx
    apply mem_sInter.mpr
    intro V hV
    have h' : F ⊆ e.symm ⁻¹' V := by
      intro p hp
      apply hV.1
      simpa only [mem_preimage, e.apply_symm_apply] using hp
    have hv : IsGeodesicallyConvex (e.symm ⁻¹' V) := by
      intro p hp q hq z hz
      exact hV.2 _ hp _ hq _ (by simpa only [e.symm.dist_eq] using hz)
    have hx' : e.symm (e x) ∈ V := mem_sInter.mp hx (e.symm ⁻¹' V) ⟨h', hv⟩
    rwa [e.symm_apply_apply] at hx'
  · apply sInter_subset_of_mem
    refine ⟨fun x hx => mem_sInter.mpr fun V hv => hv.1 hx, ?_⟩
    intro p hp q hq z hz
    exact hull_convex F _ hp _ hq _ (by simpa only [e.dist_eq] using hz)

end Barrier

theorem main : H1 → H2 → type_of% @OMA.S_mo_463476.main := by
  intro h₁ h₂ n M _ _ _ _ _ _ _ _ hn F W hf hw
  apply with_small_copy (n := n) hn
  intro N _ _ _ _ _ _ _ _ hn' e
  let F' := e ⁻¹' F
  let W' := e ⁻¹' W
  have hf' : F'.Finite := hf.preimage e.injective.injOn
  have hw' : F' ⊆ interior W' := by
    change e.toHomeomorph ⁻¹' F ⊆ interior (e.toHomeomorph ⁻¹' W)
    rw [← e.toHomeomorph.preimage_interior]
    exact preimage_mono hw
  let o := Classical.arbitrary N
  obtain ⟨B, hB⟩ := (hf'.image (fun x => dist x o)).bddAbove
  let R := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C₁, hc₁, hmove⟩ := h₁ n N hn' o R hR
  obtain ⟨C₂, hc₂, hpin⟩ := h₂ n N hn' o (R+1) (by positivity)
  have hs := barrier hn' o R C₁ C₂ hR hc₁ hc₂ hmove hpin F' W' hf' hw'
    (fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _))
  rw [show F' = e ⁻¹' F from rfl, show W' = e ⁻¹' W from rfl,
    ← hull_preimage, ← hull_preimage] at hs
  change closure (e.toHomeomorph ⁻¹' geodesicHull F) ⊆
    interior (e.toHomeomorph ⁻¹' geodesicHull W) at hs
  rw [← e.toHomeomorph.preimage_closure, ← e.toHomeomorph.preimage_interior] at hs
  intro x hx
  obtain ⟨y, rfl⟩ := e.surjective x
  exact hs (show y ∈ e.toHomeomorph ⁻¹' closure (geodesicHull F) from hx)

end OMA.R_mo_463476_R1
