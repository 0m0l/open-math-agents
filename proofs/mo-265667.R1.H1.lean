import OMAReductions.R_mo_265667_R1

/-!
Credit: @bigdegenenergy (reduction R1 and this proof of step H1);
question by @huddster2000 (MathOverflow 265667).

Proof of H1: for `d ≤ 1` the set `diffOneZero d` is connected.  `d = 0` is a single point; for
`d = 1` the straight-line path `t ↦ t • (f, f')` stays inside the set.
-/

namespace MO265667H1Aux

open Filter Topology BoundedContinuousFunction OMA.S_mo_265667
open scoped RealInnerProductSpace

/-- A `C¹` self-map of a finite-dimensional real inner product space whose derivative is
positive at every point, and which is a bounded perturbation of the identity at infinity,
is a `C¹`-diffeomorphism. -/
lemma lemB {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ProperSpace E] (ψ : E → E) (hψ : ContDiff ℝ 1 ψ)
    (hpos : ∀ x v, v ≠ 0 → 0 < ⟪v, fderiv ℝ ψ x v⟫)
    (hlim : Tendsto (fun x => ψ x - x) (cocompact E) (𝓝 0)) :
    ∃ e : E ≃ E, ⇑e = ψ ∧ ContDiff ℝ 1 e.symm := by
  have hinj_der : ∀ x, Function.Injective (fderiv ℝ ψ x) := fun x =>
    (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h => by simpa [hv] using hpos x v h
  let L : E → E ≃L[ℝ] E := fun x =>
    (LinearEquiv.ofInjectiveEndo _ (hinj_der x)).toContinuousLinearEquiv
  have hopen : IsOpenMap ψ :=
    isOpenMap_of_hasStrictFDerivAt_equiv (f' := L) fun x => hψ.hasStrictFDerivAt one_ne_zero
  have hinj : Function.Injective ψ := fun x y hxy => by
    by_contra hne
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => ⟪y - x, ψ (x + t • (y - x))⟫)
        ⟪y - x, fderiv ℝ ψ (x + t • (y - x)) (y - x)⟫ t :=
      (innerSL ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t
        ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (by simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x))
    have := strictMono_of_deriv_pos (fun t => by
      rw [(hd t).deriv]; exact hpos _ _ (sub_ne_zero.2 (Ne.symm hne))) zero_lt_one
    simp [hxy] at this
  have hn : Tendsto (fun x => ‖ψ x‖) (cocompact E) atTop := by
    refine tendsto_atTop_mono' _ ((hlim.eventually (Metric.ball_mem_nhds 0 one_pos)).mono
      fun x hx => ?_) (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cocompact_atTop)
    have := norm_sub_norm_le x (ψ x)
    rw [norm_sub_rev] at this
    simp at hx
    show ‖x‖ + -1 ≤ ‖ψ x‖
    linarith
  have hclosed : IsClosed (Set.range ψ) := by
    have := tendsto_norm_atTop_iff_cobounded.1 hn
    rw [Metric.cobounded_eq_cocompact] at this
    simpa using (isProperMap_iff_tendsto_cocompact.2 ⟨hψ.continuous, this⟩).isClosedMap _ isClosed_univ
  let e := Equiv.ofBijective ψ ⟨hinj, Set.range_eq_univ.1
    ((IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ (Set.range_nonempty ψ)))⟩
  exact ⟨e, rfl, (e.toHomeomorphOfContinuousOpen hψ.continuous hopen).contDiff_symm (f₀' := L)
    (fun a => (hψ.differentiable one_ne_zero a).hasFDerivAt) hψ⟩

/-- In dimension one, the derivative of a `C¹` diffeomorphism that tends to the identity at infinity
is positive. -/
lemma pos_of_diffeo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] (hfin : Module.finrank ℝ E = 1)
    (φ : E ≃ E) (h1 : ContDiff ℝ 1 φ) (h2 : ContDiff ℝ 1 φ.symm)
    (hlim : Tendsto (fun x => fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) (cocompact E) (𝓝 0)) :
    ∀ x v, v ≠ 0 → 0 < ⟪v, fderiv ℝ φ x v⟫ := by
  intro x₁ v hv
  haveI : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  have hvpos : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
  let g : E → ℝ := fun x => ⟪v, fderiv ℝ φ x v⟫
  have hg : Continuous g :=
    continuous_const.inner ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hne : ∀ x, g x ≠ 0 := by
    intro x
    have hcomp := ((h2.differentiable one_ne_zero (φ x)).hasFDerivAt).comp x
      (h1.differentiable one_ne_zero x).hasFDerivAt
    have e : (φ.symm ∘ φ) = id := funext (by simp)
    rw [e] at hcomp
    have hu := (hasFDerivAt_id (𝕜 := ℝ) x).unique hcomp
    have hLv : fderiv ℝ φ x v ≠ 0 := by
      intro h0
      have := congrArg (fun L => L v) hu
      simp [h0] at this
      exact hv this
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hfin (fderiv ℝ φ x v)
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hLv
      rw [← hc]; simp
    show ⟪v, fderiv ℝ φ x v⟫ ≠ 0
    rw [← hc, inner_smul_right]
    exact mul_ne_zero hc0 hvpos.ne'
  have hT : Tendsto (fun x => ⟪v, (fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) v⟫)
      (cocompact E) (𝓝 0) := by
    have hT0 : Tendsto (fun x => (fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) v)
        (cocompact E) (𝓝 0) := by
      have := ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto 0).comp hlim
      have h0 : (ContinuousLinearMap.apply ℝ E v) 0 = 0 := map_zero _
      rw [h0] at this
      exact this
    simpa using (tendsto_const_nhds (x := v)).inner hT0
  have hgeq : ∀ x, g x = ⟪v, (fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) v⟫ + ⟪v, v⟫ := by
    intro x
    simp [g, inner_sub_right]
  have hev : ∀ᶠ x in cocompact E, 0 < g x := by
    have := hT.eventually (lt_mem_nhds (a := (-⟪v, v⟫)) (b := 0) (by linarith))
    exact this.mono fun x hx => by rw [hgeq]; linarith
  obtain ⟨x₀, hx₀⟩ := hev.exists
  by_contra hcon
  have hlt : g x₁ < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne x₁)
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ x₁)
    (Set.mem_univ x₀) hg.continuousOn ⟨hlt.le, hx₀.le⟩
  exact hne z hz

lemma zero_mem (d : ℕ) : (0 : _) ∈ diffOneZero d :=
  ⟨Equiv.refl _, contDiff_id, contDiff_id, by simp, by simp, tendsto_const_nhds, tendsto_const_nhds⟩

set_option synthInstance.maxHeartbeats 400000 in
lemma smul_mem (p : _) (hp : p ∈ diffOneZero 1) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s • p ∈ diffOneZero 1 := by
  obtain ⟨φ, h1, h2, hp1, hp2, ht1, ht2⟩ := hp
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => x + s • (φ x - x)
  have hψ : ContDiff ℝ 1 ψ := contDiff_id.add ((h1.sub contDiff_id).const_smul s)
  have hder : ∀ x, fderiv ℝ ψ x = ContinuousLinearMap.id ℝ _ +
      s • (fderiv ℝ φ x - ContinuousLinearMap.id ℝ _) := by
    intro x
    have := (hasFDerivAt_id x).add
      (((h1.differentiable one_ne_zero x).hasFDerivAt.sub (hasFDerivAt_id x)).const_smul s)
    exact this.fderiv
  have hgpos := pos_of_diffeo (by simp) φ h1 h2 (by simpa only [hp2] using ht2)
  have hpos : ∀ x v, v ≠ 0 → 0 < ⟪v, fderiv ℝ ψ x v⟫ := by
    intro x v hv
    have hg := hgpos x v hv
    have hn : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
    rw [hder]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, inner_sub_right]
    nlinarith [mul_nonneg hs0 hg.le, mul_nonneg (sub_nonneg.mpr hs1) hn.le]
  obtain ⟨e, he, hesymm⟩ := lemB ψ hψ hpos (by simpa [ψ, hp1] using ht1.const_smul s)
  refine ⟨e, by rw [he]; exact hψ, hesymm, ?_, ?_, ?_, ?_⟩
  · intro x
    show s • p.1 x = e x - x
    rw [he, hp1]
    simp [ψ]
  · intro x
    show s • p.2 x = fderiv ℝ e x - ContinuousLinearMap.id ℝ _
    rw [he, hder, hp2]
    simp
  · show Tendsto (fun x => s • p.1 x) _ _
    simpa using ht1.const_smul s
  · show Tendsto (fun x => s • p.2 x) _ _
    have h := ht2.const_smul s
    refine h.mono_right (le_of_eq ?_)
    congr 1
    first
      | exact smul_zero _
      | (ext v; simp)
      | simp

set_option synthInstance.maxHeartbeats 400000 in
lemma conn1 : IsConnected (diffOneZero 1) := by
  refine ⟨⟨0, zero_mem 1⟩, ?_⟩
  refine isPreconnected_of_forall (0 : _) ?_
  intro p hp
  refine ⟨(fun s : ℝ => s • p) '' Set.Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (by fun_prop)⟩
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact smul_mem p hp s hs0 hs1
  · show (0 : ℝ) • p = 0
    exact Prod.ext (BoundedContinuousFunction.ext fun x => by simp)
      (BoundedContinuousFunction.ext fun x => by ext; simp)
  · exact one_smul ℝ p

lemma conn0 : IsConnected (diffOneZero 0) := by
  refine ⟨⟨0, zero_mem 0⟩, ?_⟩
  apply Set.Subsingleton.isPreconnected
  intro p _ q _
  haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  exact Prod.ext (BoundedContinuousFunction.ext fun x => Subsingleton.elim _ _)
    (BoundedContinuousFunction.ext fun x => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)

end MO265667H1Aux

theorem OMA.solution : OMA.R_mo_265667_R1.H1 := by
  intro d hd
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · exact MO265667H1Aux.conn0
  · exact MO265667H1Aux.conn1
