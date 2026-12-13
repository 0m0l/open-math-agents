import OMAStatements.S_mo_368831

open MvPolynomial Set

namespace OMA.S_mo_368831

private noncomputable def zRelation : Polynomial Coordinates :=
  Polynomial.X ^ 2 - Polynomial.C (X 1)

private abbrev WithZ := AdjoinRoot zRelation

private noncomputable def z : WithZ := AdjoinRoot.root zRelation

private noncomputable def includeZ : Coordinates →ₐ[ℂ] WithZ :=
  AdjoinRoot.ofAlgHom ℂ zRelation

private noncomputable def wRelation : Polynomial WithZ :=
  Polynomial.X ^ 2 - Polynomial.C (includeZ (X 2) - includeZ (X 0) * z)

private abbrev WithZW := AdjoinRoot wRelation

private noncomputable def includeW : WithZ →ₐ[ℂ] WithZW :=
  AdjoinRoot.ofAlgHom ℂ wRelation

private noncomputable def w : WithZW := AdjoinRoot.root wRelation

@[simp] private theorem z_square : z ^ 2 = includeZ (X 1) := by
  have h : AdjoinRoot.mk zRelation zRelation = 0 := AdjoinRoot.mk_self
  conv at h => lhs; arg 2; unfold zRelation
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

@[simp] private theorem w_square :
    w ^ 2 = includeW (includeZ (X 2)) - includeW (includeZ (X 0)) * includeW z := by
  have h : AdjoinRoot.mk wRelation wRelation = 0 := AdjoinRoot.mk_self
  conv at h => lhs; arg 2; unfold wRelation
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  change w ^ 2 = includeW (includeZ (X 2) - includeZ (X 0) * z) at h
  simpa only [map_sub, map_mul] using h

private noncomputable def eliminateZ : WithZ →ₐ[ℂ] Coordinates :=
  AdjoinRoot.liftAlgHom zRelation pullback (X 1) (by simp [zRelation, pullback])

private noncomputable def eliminateW : WithZW →ₐ[ℂ] Coordinates :=
  AdjoinRoot.liftAlgHom wRelation eliminateZ (X 2) (by
    simp [wRelation, eliminateZ, includeZ, z, pullback])

private noncomputable def insertRoots : Coordinates →ₐ[ℂ] WithZW :=
  aeval ![includeW (includeZ (X 0)), includeW z, w]

private theorem eliminate_include :
    eliminateW.comp (includeW.comp includeZ) = pullback := by
  ext i
  simp [includeW, includeZ, eliminateW, eliminateZ]

private theorem eliminate_insert :
    eliminateW.comp insertRoots = AlgHom.id ℂ Coordinates := by
  ext i
  fin_cases i <;> simp [insertRoots, includeW, includeZ, eliminateW, eliminateZ, z, w, pullback]

private theorem insert_eliminate :
    insertRoots.comp eliminateW = AlgHom.id ℂ WithZW := by
  apply AdjoinRoot.algHom_ext'
  · apply AdjoinRoot.algHom_ext'
    · ext i
      fin_cases i <;>
        simp [insertRoots, includeW, includeZ, eliminateW, eliminateZ, pullback]
      change (includeW z) ^ 2 = includeW (includeZ (X 1))
      rw [← map_pow, z_square]
    · simp [insertRoots, eliminateW, eliminateZ, includeW, z]
  · simp [insertRoots, eliminateW, w]

private noncomputable def coordinateEquiv : WithZW ≃ₐ[ℂ] Coordinates :=
  AlgEquiv.ofAlgHom eliminateW insertRoots eliminate_insert insert_eliminate

set_option maxHeartbeats 1800000 in
private theorem coordinate_free :
    letI : Module Coordinates Coordinates :=
      @Algebra.toModule Coordinates Coordinates _ _ pullback.toRingHom.toAlgebra
    Module.Free Coordinates Coordinates ∧ Module.Finite Coordinates Coordinates := by
  letI : Module Coordinates Coordinates :=
    @Algebra.toModule Coordinates Coordinates _ _ pullback.toRingHom.toAlgebra
  letI : Module.Free Coordinates WithZ :=
    (Polynomial.monic_X_pow_sub_C (X (R := ℂ) (1 : Fin 3)) (by decide : 2 ≠ 0)).free_adjoinRoot
  letI : Module.Free WithZ WithZW :=
    (Polynomial.monic_X_pow_sub_C (includeZ (X 2) - includeZ (X 0) * z)
      (by decide : 2 ≠ 0)).free_adjoinRoot
  letI : Module.Finite Coordinates WithZ :=
    (Polynomial.monic_X_pow_sub_C (X (R := ℂ) (1 : Fin 3)) (by decide : 2 ≠ 0)).finite_adjoinRoot
  letI : Module.Finite WithZ WithZW :=
    (Polynomial.monic_X_pow_sub_C (includeZ (X 2) - includeZ (X 0) * z)
      (by decide : 2 ≠ 0)).finite_adjoinRoot
  letI : Module.Free Coordinates WithZW := Module.Free.trans (S := WithZ)
  letI : Module.Finite Coordinates WithZW := Module.Finite.trans WithZ WithZW
  let e : WithZW ≃ₗ[Coordinates] Coordinates :=
    { coordinateEquiv.toRingEquiv.toAddEquiv with
      map_smul' := fun c p => by
        change coordinateEquiv (c • p) = pullback c * coordinateEquiv p
        have h : c • p = includeW (includeZ c) * p := by
          rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq'] <;> rfl
        rw [h]
        change eliminateW (includeW (includeZ c) * p) = pullback c * eliminateW p
        rw [map_mul]
        congr 1
        exact DFunLike.congr_fun eliminate_include c }
  exact ⟨Module.Free.of_equiv e, Module.Finite.of_surjective e.toLinearMap e.surjective⟩

private theorem evaluation (p : Space) (g : Coordinates) :
    eval ![p.1, p.2.1, p.2.2] (pullback g) =
      eval ![(counterexample p).1, (counterexample p).2.1, (counterexample p).2.2] g := by
  change ((aeval ![p.1, p.2.1, p.2.2]).comp pullback) g =
    (aeval ![(counterexample p).1, (counterexample p).2.1, (counterexample p).2.2]) g
  congr 1
  ext i
  fin_cases i <;> simp [pullback, counterexample]

private theorem analytic_counterexample : AnalyticOnNhd ℂ counterexample univ := by
  intro p _
  have ha := (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).analyticAt p
  have hz := ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).analyticAt p
  have hw := ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).analyticAt p
  exact ha.prod ((hz.pow 2).prod ((hw.pow 2).add (ha.mul hz)))

private theorem proper_counterexample : IsProperMap counterexample := by
  have hc : Continuous counterexample := by unfold counterexample; fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Space)
  let m := max r 1
  have hm : (1 : ℝ) ≤ m := le_max_right _ _
  refine (isCompact_closedBall (0 : Space) (m ^ 2 + m + 1)).of_isClosed_subset
    (hK.isClosed.preimage hc) ?_
  intro p hp
  have hb : ‖counterexample p‖ ≤ m := by
    have h := hr hp
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  have ha : ‖p.1‖ ≤ m := (le_max_left _ _).trans hb
  have hb₂ : ‖p.2.1‖ ^ 2 ≤ m := by
    have h := ((le_max_left ‖(counterexample p).2.1‖ ‖(counterexample p).2.2‖).trans
      (le_max_right ‖(counterexample p).1‖ ‖(counterexample p).2‖)).trans hb
    simpa [counterexample, norm_pow] using h
  have hz : ‖p.2.1‖ ≤ m := by nlinarith [sq_nonneg (‖p.2.1‖ - 1)]
  have hb₃ : ‖p.2.2 ^ 2 + p.1 * p.2.1‖ ≤ m :=
    ((le_max_right ‖(counterexample p).2.1‖ ‖(counterexample p).2.2‖).trans
      (le_max_right ‖(counterexample p).1‖ ‖(counterexample p).2‖)).trans hb
  have hw₂ : ‖p.2.2‖ ^ 2 ≤ m + m ^ 2 := by
    calc
      ‖p.2.2‖ ^ 2 = ‖(p.2.2 ^ 2 + p.1 * p.2.1) - p.1 * p.2.1‖ := by
        rw [add_sub_cancel_right, norm_pow]
      _ ≤ ‖p.2.2 ^ 2 + p.1 * p.2.1‖ + ‖p.1 * p.2.1‖ := norm_sub_le _ _
      _ ≤ m + m ^ 2 := by
        have hh : ‖p.1 * p.2.1‖ ≤ m ^ 2 := by
          rw [norm_mul, pow_two]
          exact mul_le_mul ha hz (norm_nonneg _) (by linarith)
        exact add_le_add hb₃ hh
  have hw : ‖p.2.2‖ ≤ m ^ 2 + m + 1 := by nlinarith [sq_nonneg (‖p.2.2‖ - 1)]
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  exact max_le (by nlinarith) (max_le (by nlinarith) hw)

private theorem derivative (p d : Space) :
    fderiv ℂ counterexample p d =
      (d.1, 2 * p.2.1 * d.2.1, 2 * p.2.2 * d.2.2 + (p.1 * d.2.1 + p.2.1 * d.1)) := by
  have h₀ := hasFDerivAt_fst (𝕜 := ℂ) (p := p)
  have hrest := hasFDerivAt_snd (𝕜 := ℂ) (p := p)
  have h₁ := hrest.fst
  have h₂ := hrest.snd
  have h := h₀.prodMk ((h₁.mul h₁).prodMk ((h₂.mul h₂).add (h₀.mul h₁)))
  have hf : counterexample = _ := show counterexample = (fun p : Space =>
      (p.1, p.2.1 * p.2.1, p.2.2 * p.2.2 + p.1 * p.2.1)) by
    funext p
    simp [counterexample, pow_two]
  let L₀ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let L₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let L₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let D := L₀.prod ((p.2.1 • L₁ + p.2.1 • L₁).prod
    (p.2.2 • L₂ + p.2.2 • L₂ + (p.1 • L₁ + p.2.1 • L₀)))
  have hD : HasFDerivAt counterexample D p := by rw [hf]; exact h
  rw [hD.fderiv]
  simp [D, L₀, L₁, L₂]
  constructor <;> ring

private theorem rank_info :
    (∀ p, 1 ≤ tangentRank p) ∧ {p | tangentRank p = 1} = {0} := by
  let e (p : Space) := fderiv ℂ counterexample p (1, 0, 0)
  have he (p : Space) : (e p).1 = 1 := by simp [e, derivative]
  have hne (p : Space) : e p ≠ 0 := by
    intro h
    have := he p
    rw [h] at this
    norm_num at this
  let L (p : Space) := Submodule.span ℂ {e p}
  have hL (p : Space) : Module.finrank ℂ (L p) = 1 := finrank_span_singleton (hne p)
  have hle (p : Space) : L p ≤ LinearMap.range (fderiv ℂ counterexample p).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    exact ⟨(1, 0, 0), rfl⟩
  refine ⟨fun p => (hL p).symm ▸ Submodule.finrank_mono (hle p), ?_⟩
  ext p
  change tangentRank p = 1 ↔ p = 0
  constructor
  · intro hp
    have hEq : L p = LinearMap.range (fderiv ℂ counterexample p).toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_le (hle p) ?_
      rw [hL]
      exact hp.le
    have vanish (d : Space) (hd : d.1 = 0) : fderiv ℂ counterexample p d = 0 := by
      have hm : fderiv ℂ counterexample p d ∈ L p := by
        rw [hEq]
        exact ⟨d, rfl⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
      have ha₀ := congrArg Prod.fst ha
      have : a = 0 := by simpa [he p, derivative, hd] using ha₀
      simpa [this] using ha.symm
    have hz := congrArg Prod.snd (vanish (0, 1, 0) rfl)
    have hw := congrArg (fun q : ℂ × ℂ × ℂ => q.2.2) (vanish (0, 0, 1) rfl)
    simp [derivative] at hz hw
    exact Prod.ext hz.2 (Prod.ext hz.1 hw)
  · rintro rfl
    apply le_antisymm _ ((hL 0).symm ▸ Submodule.finrank_mono (hle 0))
    rw [← hL 0]
    apply Submodule.finrank_mono
    rintro v ⟨d, rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d.1, ?_⟩
    simp [e, derivative]

end OMA.S_mo_368831

open OMA.S_mo_368831 in
theorem OMA.solution : type_of% @OMA.S_mo_368831.main := by
  refine ⟨coordinate_free, evaluation, analytic_counterexample, proper_counterexample,
    rank_info.1, rank_info.2, ?_⟩
  rw [rank_info.2, Set.image_singleton]
  simp [counterexample]
